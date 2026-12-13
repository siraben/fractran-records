ROCQ ?= rocq
COMPILE = $(ROCQ) compile -Q proof Fractran
.PHONY: all check test clean regen
all: proof/DirectTheorem.vo proof/SharedTheorem.vo

regen:
	python3 proof/generate.py --shared > proof/SharedMachine.v.tmp && mv proof/SharedMachine.v.tmp proof/SharedMachine.v
	python3 proof/generate.py > proof/DirectMachine.v.tmp && mv proof/DirectMachine.v.tmp proof/DirectMachine.v

proof/%.vo: proof/%.v
	$(COMPILE) $<
proof/Raw.vo proof/Simulation.vo proof/DirectMachine.vo: proof/Semantics.vo
proof/Integer.vo: proof/Raw.vo
proof/Product.vo: proof/Integer.vo
proof/Arithmetic.vo: proof/Product.vo
proof/UnaryLink.vo: proof/Arithmetic.vo proof/Simulation.vo
proof/UnaryTape.vo: proof/Simulation.vo
proof/Loops.vo: proof/UnaryTape.vo
proof/Scan.vo: proof/Loops.vo
proof/DirectPaths.vo: proof/DirectMachine.vo proof/Loops.vo
proof/DirectScan.vo: proof/DirectPaths.vo proof/Scan.vo
proof/DirectTheorem.vo: proof/DirectScan.vo proof/UnaryLink.vo

proof/SharedMachine.vo: proof/Semantics.vo
proof/SharedPaths.vo: proof/SharedMachine.vo proof/Loops.vo
proof/SharedScan.vo: proof/SharedPaths.vo proof/Scan.vo
proof/SharedTheorem.vo: proof/SharedScan.vo proof/UnaryLink.vo

test:
	python3 proof/generate.py --shared | diff -u proof/SharedMachine.v -
	python3 sixteen.py
	python3 proof/generate.py | diff -u proof/DirectMachine.v -
	python3 -m unittest -v
	node test_evaluator.cjs
check: test all
	rocqchk -silent -Q proof Fractran Fractran.DirectTheorem Fractran.SharedTheorem
clean:
	rm -f proof/*Machine.v.tmp proof/*.vo proof/*.glob proof/*.vos proof/*.vok proof/.*.aux .lia.cache .nia.cache
