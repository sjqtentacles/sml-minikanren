(* minikanren.sig

   A pure Standard ML implementation of miniKanren: relational / logic
   programming over the lazy, fairly-interleaving streams of `sml-stream`.

   The core is microKanren (Hemann & Friedman 2013): a `goal` is a function
   from a search `state` to a stream of states, disjunction is the fair stream
   `interleave` (microKanren's `mplus`) and conjunction is the fair stream
   `bind`. On top sits the miniKanren surface (`fresh`, `conde`, `==`, `=/=`)
   plus the `run`/`runStar` drivers with reification, and three constraints
   (`symbolo`, `numbero`, `absento`).

   TERM SYNTAX
     Var n          a logic variable, identified by an integer
     Atom s         an opaque constant (e.g. boolean/keyword)
     Sym s          a symbol  (the target type of `symbolo`)
     Num n          an integer (the target type of `numbero`)
     Nil            the empty list  ()
     Pair (a, d)    a cons cell  (a . d)
   `fromList [t0,...,tn]` builds the proper list `(t0 ... tn)`.

   UNIFICATION is with the OCCURS-CHECK, so circular terms such as
   `x = (x . y)` are rejected (no infinite term is ever built).

   REIFICATION turns an answer into a ground `term`; logic variables that
   remain unbound are reified, in first-occurrence order, to the symbols
   `_.0`, `_.1`, ... (represented as `Sym "_.0"`, `Sym "_.1"`, ...), exactly
   as in The Reasoned Schemer. Residual constraints are not printed.

   Deterministic and effect-free: no FFI, threads, clock, or randomness; the
   same query yields the same answers, byte-for-byte, on MLton and Poly/ML. *)

signature MINIKANREN =
sig
  (* ---- terms ---- *)
  datatype term =
      Var  of int
    | Atom of string
    | Sym  of string
    | Num  of int
    | Nil
    | Pair of term * term

  val fromList : term list -> term      (* proper list from elements         *)
  val toString : term -> string         (* s-expression rendering            *)

  (* ---- substitution & unification (exposed for reuse / testing) ---- *)
  type subst = (int * term) list        (* association list: var id -> term  *)

  val emptySubst : subst
  val walk     : term -> subst -> term  (* shallow: follow the var chain     *)
  val walkStar : term -> subst -> term  (* deep: resolve recursively         *)
  val unify    : term -> term -> subst -> subst option  (* with occurs-check *)

  (* ---- goals ---- *)
  type state
  type goal = state -> state Stream.stream

  val == : term * term -> goal          (* unify                             *)
  val =/= : term * term -> goal         (* disequality constraint            *)

  val succeed : goal                    (* the always-true goal              *)
  val fail    : goal                    (* the always-false goal             *)

  val conj  : goal list -> goal         (* n-ary conjunction (fair bind)     *)
  val disj  : goal list -> goal         (* n-ary disjunction (fair interleave)*)
  val conde : goal list list -> goal    (* disjunction of conjunctions       *)
  val fresh : (term -> goal) -> goal    (* introduce one fresh logic var     *)

  (* ---- constraints ---- *)
  val symbolo : term -> goal            (* term must be a Sym                *)
  val numbero : term -> goal            (* term must be a Num                *)
  val absento : term * term -> goal     (* first must be absent from second  *)

  (* ---- drivers ---- *)
  val reify   : term -> state -> term            (* reify a term in a state  *)
  val run     : int -> (term -> goal) -> term list (* first n answers        *)
  val runStar : (term -> goal) -> term list        (* all answers            *)
end
