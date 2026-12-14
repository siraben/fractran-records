// Five-rule synthesis by firing counts. See README.md for scope and proof.
// g++ -O3 -std=c++17 synthesize.cpp -o synthesize && ./synthesize
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;
using Row = array<int, 5>;   // columns are rule indices, not necessarily priority order
using Rows = vector<Row>;
constexpr int last = 16;
#ifdef WIDE
constexpr int slope = 4, entry = 6, scratch = 4;
#else
constexpr int slope = 5, entry = 3, scratch = 3;
#endif
constexpr int io = 2;

int dot(const Row &a, const Row &b) {
    return inner_product(a.begin(), a.end(), b.begin(), 0);
}
Row increment(Row a, int i) { ++a[i]; return a; }
Row u, v, x, y;
Row counts(int n) {
    int h = 0;
    for (int k = n; k; k >>= 1) h += k & 1;
    Row r;
    for (int i = 0; i < 5; ++i) r[i] = (n-h)*u[i] + h*v[i];
    return r;
}

// The largest set of scratch rows consistent with all chosen winners
// also gives us the best chance of blocking a rival. Shrink it only when
// necessary. The zero row does nothing and scaling a row has no effect.
bool forced(const Rows &rows, const Row &prefix) {
    for (const Row &r : rows) if (dot(r, prefix) < 0) return false;
    return true;
}
struct Step { Row prefix; int available, winner; };
vector<Step> history;
struct Order {
    Row below{};  // transitive closure: bit j in below[i] means i must precede j
    bool constrain(const Rows &rows, const Step &s) {
        int i = s.winner;
        for (int j = 0; j < 5; ++j) {
            if (i == j || !((s.available & ~below[i]) & (1 << j))) continue;
            if (!forced(rows, increment(s.prefix,j))) continue;
            if (below[j] & (1 << i)) return false;
            below[i] |= below[j] | (1 << j);
            for (int k = 0; k < 5; ++k)
                if (below[k] & (1 << i)) below[k] |= below[i];
        }
        return true;
    }
};

// A reduced denominator must contain either 2 or a scratch prime, since
// the specification forces every pure power of 13 to be terminal.
bool consistent(const Rows &rows, Order &order) {
    for (int i = 0; i < 5; ++i)
        if (x[i] >= 0 && forced(rows, increment({},i))) return false;
    for (const Step &s : history) if (!order.constrain(rows,s)) return false;
    return true;
}
void print(const Row &r) {
    for (int a : r) cout << ' ' << a;
    cout << '\n';
}
void report(Rows rows, const Order &order) {
    // Greedy simplification for display only. Keep the same priority constraints.
    auto norm = [](const Row &r) {
        int t = 0;
        for (int a : r) t += abs(a);
        return t;
    };
    stable_sort(rows.begin(), rows.end(), [&](Row a, Row b) { return norm(a) < norm(b); });
    for (int i = int(rows.size())-1; i >= 0; --i) {
        Rows test = rows;
        test.erase(test.begin()+i);
        Order check = order;
        if (consistent(test,check) && check.below == order.below) rows.swap(test);
    }
    cout << "Surviving trace: u, v, priority masks, 2, 13, scratch rows\n";
    for (Row r : {u,v,order.below,x,y}) print(r);
    for (Row r : rows) print(r);
}

uint64_t starts, nodes[last+1], passed[last+1];
void search(int n, int a, int b, Row prefix, Row left, const Rows &rows, Order order) {
    ++nodes[n];
    if (left == Row{}) {
        ++passed[n];
        if (n == last) report(rows,order);
        else search(n+1,n+1,0,{},counts(n+1),rows,order);
        return;
    }
    int available = 0;
    for (int i = 0; i < 5; ++i)
        if (a+x[i] >= 0 && b+y[i] >= 0) available |= 1 << i;
    for (int i = 0; i < 5; ++i) {
        if (!left[i] || !(available & (1 << i))) continue;
        Step step{prefix,available,i};
        Order branch = order;
        if (!branch.constrain(rows,step)) continue;
        Row next = increment(prefix,i), rem = left;
        --rem[i];
        Rows smaller;
        const Rows *keep = &rows;
        if (!forced(rows,next)) {
            bool positive = false;
            for (const Row &r : rows) {
                int amount = dot(r,next);
                if (amount >= 0) smaller.push_back(r);
                if (amount > 0) positive = true;
            }
            // A discarded row was negative. If all retained rows vanish,
            // their span is now strictly below three dimensions.
            if (!positive || !branch.constrain(smaller,step) || !consistent(smaller,branch)) continue;
            keep = &smaller;
        }
        history.push_back(step);
        search(n,a+x[i],b+y[i],next,rem,*keep,branch);
        history.pop_back();
    }
}

template<class F> void box(int bound, F visit) {
    Row r;
    r.fill(-bound);
    for (;;) {
        visit(r);
        int i = 0;
        while (i < 5 && r[i] == bound) r[i++] = -bound;
        if (i == 5) return;
        ++r[i];
    }
}
void try_counts() {
    Rows xs, ys, rows;
    box(io,[&](Row r) {
        int a = dot(r,u), b = dot(r,v);
        if (a == -1 && b == -1) xs.push_back(r);
        if (a == 0 && b == 1) ys.push_back(r);
    });
    if (xs.empty() || ys.empty()) return;
    box(scratch,[&](Row r) {
        if (dot(r,u) || dot(r,v)) return;
        int g = 0;
        for (int a : r) g = gcd(g,a);
        if (g == 1) rows.push_back(r);
    });
    for (Row xx : xs) for (Row yy : ys) {
        x = xx; y = yy;
        bool begin = false, end = false;
        for (int j = 0; j < 5; ++j) if (v[j]) {
            if (x[j] == -1 && y[j] >= 0) begin = true;
            if (x[j] <= 0 && y[j] <= 1) end = true;
        }
        Order order;
        if (!begin || !end || !consistent(rows,order)) continue;
        ++starts;
        search(1,1,0,{},v,rows,order);
    }
}
// Sort (u_i,v_i) lexicographically by renaming rule indices, not priorities.
void enumerate(int i, int a, int b) {
    if (i == 5) { try_counts(); return; }
    for (int p = i ? u[i-1] : 0; p*(5-i) <= a; ++p) {
        for (int q = i && p == u[i-1] ? v[i-1] : 0; q <= b; ++q) {
            if (p+q == 0) continue;
            u[i] = p; v[i] = q;
            enumerate(i+1,a-p,b-q);
        }
    }
}
int main() {
    enumerate(0,slope,entry);
    cout << starts << " starts\nn  prefix nodes  completed traces\n";
    for (int n = 1; n <= last; ++n)
        cout << n << ' ' << nodes[n] << ' ' << passed[n] << '\n';
}
