
run: checker
	./checker results/run3423data
	./checker results/run3426data
	./checker results/run3433data
	./checker results/run3443data

checker_new.o: checker_new.c densemat.h
	gcc -c -O2 -DCHECK_AGAINST_REF checker_new.c

densemat.o: densemat.c densemat.h alloc.h
	gcc -c -O2 densemat.c

alloc.o: alloc.c alloc.h
	gcc -c -O2 alloc.c

checker: checker_new.o densemat.o alloc.o
	gcc checker_new.o densemat.o alloc.o -o checker -lm

LAPROOF= $(OPAM_SWITCH_PREFIX)/lib/coq/user-contrib/LAProof/C

densemat.c: $(LAPROOF)/src/densemat.c
	cp $< $@

alloc.c: $(LAPROOF)/src/alloc.c
	cp $< $@

densemat.h: $(LAPROOF)/include/densemat.h alloc.h
	cp $< $@

alloc.h: $(LAPROOF)/include/alloc.h
	cp $< $@

clean:
	rm -f checker checker_new.o densemat.o alloc.o
