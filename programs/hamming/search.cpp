// Optional exhaustive search; see proof.html for the bounds and the argument.
// g++ -O3 -std=c++17 search.cpp -o search && ./search
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <type_traits>
#include <vector>
using namespace std;

#ifdef CONTROL
#define RULES 5
#define WORK 3
#define SIDE 3
#define DEGREE 4
#endif
#ifndef RULES
#define RULES 5
#endif
#ifndef SIDE
#define SIDE 2
#endif
#ifndef DEGREE
#define DEGREE (2*SIDE)
#endif
#ifndef WORK
#define WORK ((RULES-1)*SIDE)
#endif
#ifndef STEPS
#define STEPS 256
#endif
#ifndef INPUTS
#define INPUTS 16
#endif
#ifndef COEFF
#define COEFF 2
#endif
constexpr int inputs = INPUTS;
constexpr int dims = 2 + WORK; // first 2, then 13, then scratch primes
using State = conditional_t<(dims <= 5), uint64_t, unsigned __int128>;
constexpr int width = 8*sizeof(State), bits = width/dims;
constexpr State unit(int i) { return State(1) << (bits*i); }
constexpr State x = unit(0), y = unit(1);
constexpr State ones = (State(-1) >> (width-bits*dims)) / (unit(1)-1);
constexpr State high = ones << (bits-1);
static_assert(bits >= 4 && inputs >= 1 && STEPS >= 1 && SIDE >= 1);
static_assert(inputs + SIDE*STEPS < (unit(1)>>1));
int digit(State z, int i) { return (z / unit(i)) % unit(1); }
State target(int n) { return __builtin_popcount(n)*y; }

// Each exponent occupies the low bits of its lane. A borrow sets a high
// bit. An enabled reduced rule can be applied by one unsigned addition.
bool enabled(State z, State den) { return !((z-den) & high); }
struct Rule { State den, delta; };
using Program = array<Rule, RULES>;
struct Choice { Rule rule; State made; int dim; };
struct Guard { State den, used; vector<Choice> choices[dims+1]; };
vector<Guard> guards;
int guard_count[dims+1];
struct Product { State value, support; int degree, dim; };
vector<Product> products;
void generate(int i, Product t) {
    if (i == dims) { products.push_back(t); return; }
    generate(i+1, t);
    t.support |= unit(i);
    t.dim = i+1;
    while (t.degree < SIDE) {
        ++t.degree;
        t.value += unit(i);
        generate(i+1, t);
    }
}

// New primes enter consecutively, in decreasing order of multiplicity.
// There is no ordering restriction on primes already seen.
bool canonical(Product p, int known) {
    for (int i = known+1; i < p.dim; ++i)
        if (digit(p.value,i) > digit(p.value,i-1)) return false;
    return true;
}
void init() {
    generate(0, {});
    for (int d = 2; d <= dims; ++d) {
        for (auto den : products) {
            if (max(2,den.dim) != d || !(den.support & ~y)) continue;
            guards.push_back({den.value,den.support,{}});
            for (int e = d; e <= dims; ++e) for (auto num : products) {
                if ((den.support & num.support) || den.degree+num.degree > DEGREE) continue;
                if (!canonical(num,e)) continue;
#ifdef CONTROL
                // Positive control: try all usable orders/subsets of the five rules.
                State q=unit(2), a=unit(3), b=unit(4), n=num.value, m=den.value;
                if (!((m==q+2*a && n==0) || (m==x+a && n==b) || (m==b && n==q+a) ||
                      (m==q && n==x+2*a) || (m==x && n==q+y))) continue;
#endif
                Rule r{den.value,num.value-den.value};
                guards.back().choices[e].push_back({r,num.support,max(e,num.dim)});
            }
        }
        guard_count[d] = guards.size();
    }
}

// Cycle or translated cycle: the end dominates the start and every growing
// lane was already >= SIDE throughout. Thus *all* possible guards repeat.
struct Cycle {
    State start, low = 0;
    bool repeats(State z, State next, int t) {
        low |= (z - SIDE*ones) & high;
        if (enabled(next,start) && !(low & ((next-start)+(high-ones)))) return true;
        if (!(t & (t-1))) { start = next; low = 0; }
        return false;
    }
};

// Search for a linear form with bounded coefficients that never decreases
// and already exceeds its value at the required terminal state.
bool separated(const Program &p, int d, State z, State goal) {
    int delta[RULES+1][dims] = {};
    for (int j = 0; j < dims; ++j) {
        for (int i = 0; i < RULES; ++i)
            delta[i][j] = digit(p[i].den+p[i].delta,j) - digit(p[i].den,j);
        delta[RULES][j] = digit(z,j) - digit(goal,j);
    }
    int w[dims] = {};
    for (;;) {
        int i = 0;
        for (; i <= RULES; ++i) {
            int dot = 0;
            for (int j = 0; j < dims; ++j) dot += w[j]*delta[i][j];
            if (dot < (i==RULES)) break;
        }
        if (i > RULES) return true;
        int j = 0;
        while (j < d) {
            w[j] = w[j]>0 ? -w[j] : 1-w[j]; // 0, 1, -1, 2, -2
            if (w[j] <= COEFF) break;
            w[j++] = 0;
        }
        if (j == d) return false;
    }
}

// Overapproximate reachability from *all* seeds. A clipped exponent at
// cap represents [cap,infinity); after a subtraction it can split.
bool missing_output(const Program &p, int d) {
    constexpr int cap = max(3,SIDE);
    vector<State> todo;
    set<State> seen;
    for (int i = 0; i <= cap; ++i) { todo.push_back(i*x); seen.insert(i*x); }
    for (size_t i = 0; i < todo.size(); ++i) {
        State z = todo[i];
        if (z == cap*y) return false;
        for (auto r : p) if (enabled(z,r.den)) {
            State next = z+r.delta;
            vector<State> choices(1,0);
            for (int j = 0; j < d; ++j) {
                int lo = min(cap,digit(next,j));
                int hi = digit(z,j)==cap ? cap : lo;
                size_t count = choices.size();
                for (int k = lo+1; k <= hi; ++k)
                    for (size_t h = 0; h < count; ++h) choices.push_back(choices[h]+unit(j)*k);
                for (size_t h = 0; h < count; ++h) choices[h] += unit(j)*lo;
            }
            for (auto q : choices) if (seen.insert(q).second) todo.push_back(q);
            break;
        }
    }
    return true;
}

// A step limit is NOT evidence of failure. For a full listing we can
// still try a certificate at the current state or a different input.
uint64_t linear, other_input, clipped;
bool refute(const Program &p, int d, int n, State z) {
    if (separated(p,d,z,target(n))) { ++linear; return true; }
    for (++n; n <= inputs; ++n) {
        z = n*x;
        Cycle cycle{z};
        for (int t = 1; t <= STEPS; ++t) {
            int i = 0;
            while (i < RULES && !enabled(z,p[i].den)) ++i;
            if (i == RULES && z == target(n)) break;
            if (i == RULES || cycle.repeats(z,z+p[i].delta,t)) { ++other_input; return true; }
            z += p[i].delta;
        }
    }
    if (missing_output(p,d)) { ++clipped; return true; }
    return false;
}

using Bounds = array<uint8_t,256>;
uint64_t nodes[RULES+1], unresolved[RULES+1], passed[inputs+1];

void report(const char *status, const Program &p, int size, int d) {
    cout << status << " (signed exponents):";
    for (int k = 0; k < size; ++k) {
        cout << " [";
        auto r = p[k];
        for (int h = 0; h < d; ++h)
            cout << (h ? "," : "") << digit(r.den+r.delta,h)-digit(r.den,h);
        cout << ']';
    }
    cout << '\n';
}

// For each unseen denominator, lower[g] is the earliest insertion index
// consistent with every previous winner. Explore each possible first use,
// then continue the old run without inserting anything on this step.
template<int K>
void search(const Program &p, const Bounds &parent, int d, State made, State used,
            bool finish, int n, int t, State z) {
    ++nodes[K];
    Bounds lower = parent;
    Cycle cycle{z};
    for (;;) {
        int i = 0;
        while (i < K && !enabled(z,p[i].den)) ++i;
        if constexpr (K < RULES) {
            if (t == STEPS && z != digit(z,1)*y) { ++unresolved[K]; return; }
            for (int g = 0; g < guard_count[d]; ++g) {
                const auto &guard = guards[g];
                if (lower[g] > i || !enabled(z,guard.den)) continue;
                State consumed = used | guard.used;
                if (K+1 == RULES && (made & ~(consumed|x|y))) continue;
                for (const auto &v : guard.choices[d]) {
                    State produced = made | v.made;
                    bool terminal = finish || !(v.made & ~y);
                    if (K+1 == RULES && (!terminal || v.dim>d || !(produced & y))) continue;
                    for (int j = lower[g]; j <= i; ++j) {
                        Program r = p;
                        for (int k = K; k > j; --k) r[k] = r[k-1];
                        r[j] = v.rule;
                        Bounds child = lower;
                        if constexpr (K+1 < RULES) {
                            for (int h = 0; h < guard_count[d]; ++h) {
                                if (child[h] > j) ++child[h]; // old winner shifted right
                                if (enabled(z,guards[h].den) && child[h] <= j) child[h] = j+1;
                            }
                        }
                        search<K+1>(r,child,v.dim,produced,consumed,terminal,n,t+1,z+v.rule.delta);
                    }
                }
            }
            for (int g = 0; g < guard_count[d]; ++g)
                if (enabled(z,guards[g].den) && lower[g] <= i) lower[g] = i+1;
        }
        if (i == K) {
            if (z != target(n)) return;
            ++passed[n];
            if (n == inputs) {
                report("Survivor",p,K,d);
                return;
            }
            z = ++n*x;
            t = 0;
            cycle = {z};
        } else {
            if (t == STEPS) {
                if (K != RULES || !refute(p,d,n,z)) {
                    if (++unresolved[K] <= 3) report("Unresolved",p,K,d);
                }
                return;
            }
            if (cycle.repeats(z,z+p[i].delta,++t)) return;
            z += p[i].delta;
        }
    }
}

int main() {
    init();
    if (guards.size() > Bounds{}.size()) return 2;
    search<0>({}, {}, 2, 0, 0, false, 1, 0, x);
    for (int i = 0; i <= RULES; ++i)
        cout << i << " rules: " << nodes[i] << " nodes, " << unresolved[i] << " unresolved\n";
    cout << "Step-limit refutations: " << linear << " linear, " << other_input
         << " other input, " << clipped << " clipped\n";
    cout << "Prefixes passing through each n:";
    for (int n = 1; n <= inputs; ++n) cout << ' ' << passed[n];
    cout << '\n';
}
