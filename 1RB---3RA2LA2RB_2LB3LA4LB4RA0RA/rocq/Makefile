# Build with Rocq 9 and its Stdlib: `make`, or `make ROCQ=/path/to/rocq`.
ROCQ ?= rocq
FILES = Machine Rules Add Engine Tape Agree Halt Blank

all: $(FILES:=.vo)

%.vo: %.v
	$(ROCQ) c -Q . BB25 $<

Rules.vo Tape.vo Agree.vo: Machine.vo
Add.vo: Rules.vo
Engine.vo: Add.vo
Halt.vo: Engine.vo Tape.vo
Blank.vo: Halt.vo

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux

.PHONY: all clean
