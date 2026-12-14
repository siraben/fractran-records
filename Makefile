ROCQ ?= rocq
COMPILE = $(ROCQ) compile -Q proof Fractran
.PHONY: all check test research clean regen
RESEARCH_MODULES = gcd/Linear fibonacci/Faster hamming/Proof rootgame/Digits primegame/Odd interpreter/Biased interpreter/Runtime
RESEARCH_VO = $(RESEARCH_MODULES:%=research/runtime/%.vo)
ENTRIES = $(patsubst programs/%/program.json,%,$(wildcard programs/*/program.json))
all: proof/SharedTheorem.vo $(ENTRIES:%=programs/%/Proof.vo) $(RESEARCH_VO)

regen:
	python3 proof/generate.py > proof/SharedMachine.v.tmp && mv proof/SharedMachine.v.tmp proof/SharedMachine.v
	python3 gallery.py

programs/%/Proof.vo: programs/%/Proof.v proof/Timed.vo proof/Monomial.vo
	$(COMPILE) -Q $(@D) Gallery.$* $<
research/runtime/interpreter/Biased.vo: proof/Scan.vo
research/runtime/interpreter/Runtime.vo: research/runtime/interpreter/Biased.vo proof/SharedScan.vo
research/runtime/%.vo: research/runtime/%.v proof/Timed.vo proof/Monomial.vo
	$(COMPILE) -Q research/runtime Research $<
proof/%.vo: proof/%.v
	$(COMPILE) $<
proof/Monomial.vo proof/Raw.vo proof/Simulation.vo proof/SharedMachine.vo: proof/Semantics.vo
proof/Timed.vo: proof/Simulation.vo
proof/Integer.vo: proof/Raw.vo
proof/Product.vo: proof/Integer.vo
proof/Arithmetic.vo: proof/Product.vo
proof/UnaryLink.vo: proof/Arithmetic.vo proof/Timed.vo
proof/UnaryTape.vo: proof/Simulation.vo
proof/Loops.vo: proof/UnaryTape.vo proof/Timed.vo
proof/Scan.vo: proof/Loops.vo
proof/SharedPaths.vo: proof/SharedMachine.vo proof/Loops.vo
proof/SharedScan.vo: proof/SharedPaths.vo proof/Scan.vo
proof/SharedTheorem.vo: proof/SharedScan.vo proof/UnaryLink.vo

test:
	python3 proof/generate.py | diff -u proof/SharedMachine.v -
	python3 gallery.py --check
	python3 -m unittest -v
	set -e; for slug in $(ENTRIES); do python3 programs/$$slug/test.py; done
	python3 programs/prime-search/eight.py
	node test_evaluator.cjs
	node test_gallery.cjs
	node test_timeline.cjs
	node test_accelerate.cjs
research:
	set -e; for slug in hamming fibonacci primegame rootgame pigame; do python3 research/runtime/$$slug/check.py; done
	python3 research/runtime/gcd/compare.py
	python3 research/runtime/interpreter/check.py --article
	python3 research/runtime/pigame/bounds.py
	node research/runtime/rootgame/zero.cjs
	node research/runtime/pigame/third.cjs
check: test all
	rocqchk -silent -Q proof Fractran Fractran.SharedTheorem
	set -e; for slug in $(ENTRIES); do rocqchk -silent -Q proof Fractran -Q programs/$$slug Gallery.$$slug Gallery.$$slug.Proof; done
	rocqchk -silent -Q proof Fractran -Q research/runtime Research $(addprefix Research.,$(subst /,.,$(RESEARCH_MODULES)))
clean:
	rm -f research/runtime/*/*.vo research/runtime/*/*.glob research/runtime/*/*.vos research/runtime/*/*.vok research/runtime/*/.*.aux
	rm -f programs/*/*.vo programs/*/*.glob programs/*/*.vos programs/*/*.vok programs/*/.*.aux
	rm -f proof/*Machine.v.tmp proof/*.vo proof/*.glob proof/*.vos proof/*.vok proof/.*.aux .lia.cache .nia.cache
