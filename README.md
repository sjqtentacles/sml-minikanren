# sml-minikanren

[![CI](https://github.com/sjqtentacles/sml-minikanren/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqtentacles/sml-minikanren/actions/workflows/ci.yml)

**miniKanren** — relational / logic programming — in pure Standard ML.

A faithful, compact implementation: the
[microKanren](http://webyrd.net/scheme-2013/papers/HemannMuKanren2013.pdf) core
(Hemann & Friedman 2013) with the miniKanren surface (`fresh`, `conde`, `==`,
`=/=`), `run`/`run*` drivers with reification, and the
`symbolo` / `numbero` / `absento` constraints. Goals search over the lazy,
**fairly-interleaving** streams of
[`sml-stream`](https://github.com/sjqtentacles/sml-stream): disjunction is the
fair `interleave` (microKanren's `mplus`) and conjunction is the fair `bind`, so
the search is *complete* — every answer of every branch shows up in a finite
prefix even when branches are infinite.

No FFI, threads, clock, or randomness: the same query yields the same answers,
byte-for-byte, on **MLton** and **Poly/ML**.

## Terms

```sml
datatype term =
    Var  of int            (* a logic variable, by integer id *)
  | Atom of string         (* an opaque constant              *)
  | Sym  of string         (* a symbol  (target of symbolo)   *)
  | Num  of int            (* an integer (target of numbero)  *)
  | Nil                    (* the empty list  ()              *)
  | Pair of term * term    (* a cons cell  (a . d)            *)

val fromList : term list -> term   (* (t0 ... tn) as nested Pairs ending in Nil *)
val toString : term -> string      (* s-expression rendering *)
```

`fromList [Num 1, Num 2, Num 3]` is the proper list `(1 2 3)` — i.e.
`Pair (Num 1, Pair (Num 2, Pair (Num 3, Nil)))`.

## Goals

A `goal` is a function `state -> state Stream.stream`. You rarely build states
by hand; you combine goals and hand them to a driver.

```sml
val == : term * term -> goal     (* unify two terms                       *)
val =/= : term * term -> goal    (* disequality: the two must stay unequal *)
val succeed : goal               (* always true                            *)
val fail    : goal               (* always false                           *)
val conj  : goal list -> goal    (* conjunction (n-ary, fair bind)         *)
val disj  : goal list -> goal    (* disjunction (n-ary, fair interleave)   *)
val conde : goal list list -> goal   (* disjunction of conjunctions        *)
val fresh : (term -> goal) -> goal   (* introduce a fresh logic variable   *)
```

`==` and `=/=` are symbolic identifiers; declare them infix where you use them:

```sml
open MiniKanren
infix 4 == =/=
```

`conde` is the workhorse: the outer list is a disjunction of clauses, each clause
an inner list that is a conjunction. Introduce variables with nested `fresh`.

**Unification uses the occurs-check**, so circular terms are rejected: the goal
`x == (x . y)` simply fails (no infinite term is ever constructed).

## Drivers & reification

```sml
val run     : int -> (term -> goal) -> term list   (* first n answers *)
val runStar : (term -> goal) -> term list          (* all answers     *)
val reify   : term -> state -> term
```

The driver passes a fresh query variable `q` to your function and **reifies**
each answer into a ground `term`. Logic variables still unbound in an answer are
reified, in first-occurrence order, to the symbols `_.0`, `_.1`, ... (as
`Sym "_.0"`, `Sym "_.1"`, ...), exactly as in *The Reasoned Schemer*. (Residual
constraints are not printed.)

`run*` is named `runStar` (SML identifiers cannot contain `*`).

```sml
open MiniKanren
infix 4 == =/=

(* run* q. (== q 5)  ->  (5) *)
runStar (fn q => q == Num 5);                       (* [Num 5] *)

(* a fresh, unconstrained variable reifies to _.0 *)
runStar (fn _ => succeed);                          (* [Sym "_.0"] *)

(* conde preserves clause order for simple disjunctions *)
runStar (fn q => conde [ [q == Num 1], [q == Num 2], [q == Num 3] ]);
(* [Num 1, Num 2, Num 3] *)
```

## Relations

Write a relation as `fun rel args = fn st => body st`. The trailing `fn st =>`
defers the body until a state arrives, which is what makes recursive relations
terminate at *construction* time (SML is eager):

```sml
(* (appendo l s out): out is l followed by s *)
fun appendo (l, s, out) = fn st =>
  conde [
    [ l == Nil, s == out ],
    [ fresh (fn a => fresh (fn d => fresh (fn res =>
        conj [ Pair (a, d)   == l,
               Pair (a, res) == out,
               appendo (d, s, res) ]))) ]
  ] st
```

Because everything is relational, `appendo` runs in every direction:

```sml
(* forwards: concatenate (1 2) and (3) *)
runStar (fn q => appendo (fromList [Num 1, Num 2], fromList [Num 3], q));
(* [ (1 2 3) ] *)

(* backwards: every way to split (1 2 3) into (prefix suffix) *)
runStar (fn q =>
  fresh (fn a => fresh (fn b =>
    conj [ q == fromList [a, b], appendo (a, b, fromList [Num 1, Num 2, Num 3]) ])));
(* [ (() (1 2 3)), ((1) (2 3)), ((1 2) (3)), ((1 2 3) ()) ] *)
```

Fair search means infinite answer streams stay productive — `run n` always
terminates:

```sml
run 3 (fn q =>
  fresh (fn a => fresh (fn b => fresh (fn c =>
    conj [ q == Pair (a, Pair (b, c)), appendo (a, b, c) ]))));  (* 3 answers *)
```

## Constraints

```sml
val =/=     : term * term -> goal   (* disequality                          *)
val symbolo : term -> goal          (* the term must be a Sym               *)
val numbero : term -> goal          (* the term must be a Num               *)
val absento : term * term -> goal   (* the first must be absent from the 2nd *)
```

Constraints live in the state and are re-checked on every unification, pruning
the search as variables become ground.

```sml
(* =/= prunes a branch *)
runStar (fn q => conj [ conde [ [q == Num 5], [q == Num 6] ], q =/= Num 5 ]);
(* [Num 6] *)

(* numbero / symbolo filter by shape; conflicting constraints fail *)
runStar (fn q => conj [ numbero q, q == Num 7 ]);     (* [Num 7] *)
runStar (fn q => conj [ symbolo q, q == Num 7 ]);     (* []      *)
runStar (fn q => conj [ numbero q, symbolo q ]);      (* []      *)

(* absento forbids occurrence anywhere inside a term *)
runStar (fn q => conj [ absento (Sym "tea", q), q == fromList [Sym "cup", Sym "tea"] ]);
(* [] *)
```

## Example

[`examples/demo.sml`](examples/demo.sml) solves `appendo` forwards and backwards,
runs `membero`, and answers a tiny constraint puzzle. Run it with `make example`:

```
sml-minikanren demo
===================
appendo (1 2) (3) forwards     : [(1 2 3)]
appendo splits of (1 2 3):
  (() (1 2 3))
  ((1) (2 3))
  ((1 2) (3))
  ((1 2 3) ())
membero of (1 2 3)             : [1, 2, 3]
symbol drinks that are not tea : [coffee, cocoa]
```

## Build & test

Requires [MLton](http://mlton.org/) and/or [Poly/ML](https://polyml.org/).

```sh
make test        # build + run the suite under MLton
make test-poly   # run the suite under Poly/ML
make all-tests   # both
make example     # build + run the demo
make clean
```

## Installing with smlpkg

```sh
smlpkg add github.com/sjqtentacles/sml-minikanren
smlpkg sync
```

Reference `src/minikanren.mlb` from your own `.mlb` (MLton / MLKit); it loads the
vendored `sml-stream` substrate first. For Poly/ML, feed `test/sources.mlb` (or
your own basis) to `tools/polybuild`.

## Layout

```
sml.pkg                                      smlpkg manifest (requires sml-stream)
Makefile                                     MLton + Poly/ML targets
.github/workflows/ci.yml                     CI: MLton + Poly/ML
src/
  minikanren.sig   MINIKANREN signature
  minikanren.sml   microKanren core + miniKanren surface + constraints
  minikanren.mlb   library basis (loads vendored sml-stream first)
lib/github.com/sjqtentacles/sml-stream/      vendored substrate (byte-identical)
examples/
  demo.sml         appendo (both directions), membero, a constraint puzzle
test/
  harness.sml      shared assertion harness
  test.sml         38-check suite (canonical miniKanren results)
  entry.sml / main.sml
tools/polybuild    Poly/ML build wrapper
```

## How it works

- **Substitution** is an association list `int -> term`; `walk` follows variable
  chains and `walkStar` resolves a term deeply.
- **Unification** is the standard structural algorithm with the **occurs-check**
  folded into substitution extension, so circular terms can never form.
- **Search** is microKanren: a goal returns a stream of states. `disj`/`conde`
  use `Stream.interleave` (fair `mplus`) and `conj` uses `Stream.bind` (fair
  monadic bind) from `sml-stream`, giving a complete, breadth-first-ish search.
- **Disequality** stores the binding-set that would make two terms equal and
  fails only if that set ever becomes entailed; `symbolo`/`numbero`/`absento`
  store shape/occurrence constraints re-checked on every unification.
- **Reification** deep-walks the query variable, then renames the remaining
  fresh variables to `_.0`, `_.1`, ... in first-occurrence order.

## Tests

38 deterministic checks anchored on canonical miniKanren / *Reasoned Schemer*
results: unification and the occurs-check (`x = (x . y)` rejected); `run*`/
`fresh`/reification (`_.0`, `_.1`); `conde` interleaving order; relational
`appendo` (all splits of `(1 2 3)`, deterministic forward concat, productivity
over an infinite answer stream) and `membero`; fairness between looping and
answering branches; disequality (`=/=`) pruning;
`symbolo`/`numbero` filtering plus their conflict; and `absento` occurrence
checks. `make all-tests` verifies identical output under both compilers.

## License

MIT. See [LICENSE](LICENSE).
