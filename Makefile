ROCQ ?= rocq
COMPILE = $(ROCQ) compile -Q proof Fractran
.PHONY: all check test clean regen
all: proof/Theorem.vo proof/UnaryTheorem.vo proof/DirectTheorem.vo

regen:
	python3 proof/generate.py > proof/Machine.v.tmp && mv proof/Machine.v.tmp proof/Machine.v
	python3 proof/generate.py --unary > proof/UnaryMachine.v.tmp && mv proof/UnaryMachine.v.tmp proof/UnaryMachine.v
	python3 proof/generate.py --direct > proof/DirectMachine.v.tmp && mv proof/DirectMachine.v.tmp proof/DirectMachine.v
proof/Machine.vo: proof/Machine.v
	$(COMPILE) $<
proof/Paths.vo: proof/Paths.v proof/Machine.vo
	$(COMPILE) $<
proof/Fields.vo: proof/Fields.v proof/Paths.vo
	$(COMPILE) $<
proof/Restart.vo: proof/Restart.v proof/Fields.vo
	$(COMPILE) $<
proof/Correct.vo: proof/Correct.v proof/Restart.vo
	$(COMPILE) $<
proof/Raw.vo: proof/Raw.v proof/Machine.vo
	$(COMPILE) $<
proof/Interpreter.vo: proof/Interpreter.v proof/Correct.vo proof/Raw.vo
	$(COMPILE) $<
proof/Integer.vo: proof/Integer.v proof/Interpreter.vo
	$(COMPILE) $<
proof/Product.vo: proof/Product.v proof/Integer.vo
	$(COMPILE) $<
proof/Theorem.vo: proof/Theorem.v proof/Product.vo
	$(COMPILE) $<

proof/%.vo: proof/%.v
	$(COMPILE) $<
proof/Simulation.vo: proof/Correct.vo
proof/UnaryLink.vo: proof/Theorem.vo proof/Simulation.vo
proof/UnaryTape.vo: proof/Simulation.vo
proof/UnaryMachine.vo proof/DirectMachine.vo: proof/Machine.vo
proof/UnaryPaths.vo: proof/UnaryMachine.vo proof/UnaryTape.vo
proof/UnaryFields.vo: proof/UnaryPaths.vo
proof/UnaryScan.vo: proof/UnaryFields.vo
proof/UnaryTheorem.vo: proof/UnaryScan.vo proof/UnaryLink.vo
proof/DirectPaths.vo: proof/DirectMachine.vo proof/UnaryTape.vo
proof/DirectScan.vo: proof/DirectPaths.vo
proof/DirectTheorem.vo: proof/DirectScan.vo proof/UnaryLink.vo

test:
	python3 proof/generate.py | diff -u proof/Machine.v -
	python3 proof/generate.py --unary | diff -u proof/UnaryMachine.v -
	python3 proof/generate.py --direct | diff -u proof/DirectMachine.v -
	python3 verify.py
	python3 -m unittest -v
	node test_evaluator.cjs
check: test all
	rocqchk -silent -Q proof Fractran Fractran.Theorem Fractran.UnaryTheorem Fractran.DirectTheorem
clean:
	rm -f proof/*Machine.v.tmp proof/*.vo proof/*.glob proof/*.vos proof/*.vok proof/.*.aux .lia.cache .nia.cache
