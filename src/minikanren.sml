(* minikanren.sml

   A microKanren core with a miniKanren surface and three constraints, built on
   the lazy, fairly-interleaving streams of `Stream` (the vendored sml-stream).

   The search state carries:
     sub    the substitution (assoc list var-id -> term),
     ctr    the next fresh variable id,
     diseq  the disequality store: a list of "forbidden" binding-sets; each
            set is satisfied (stays disequal) as long as it is NOT entailed by
            the current substitution,
     symC   variables/terms constrained to be symbols (`symbolo`),
     numC   variables/terms constrained to be numbers (`numbero`),
     absC   `absento` pairs: the first term must not appear inside the second.

   A `goal` maps a state to a stream of states. Disjunction is the fair stream
   `interleave` (microKanren's `mplus`); conjunction is the fair stream `bind`.
   This keeps the search complete: every answer of every branch appears within
   a finite prefix even when branches are infinite. *)

structure MiniKanren :> MINIKANREN =
struct
  datatype term =
      Var  of int
    | Atom of string
    | Sym  of string
    | Num  of int
    | Nil
    | Pair of term * term

  type subst = (int * term) list
  val emptySubst : subst = []

  (* ---- list helpers / rendering ---- *)

  fun fromList []        = Nil
    | fromList (x :: xs) = Pair (x, fromList xs)

  fun toString t =
    let
      fun atom (Var n)        = "_" ^ Int.toString n
        | atom (Atom s)       = s
        | atom (Sym s)        = s
        | atom (Num n)        = Int.toString n
        | atom Nil            = "()"
        | atom (p as Pair _)  = "(" ^ plist p ^ ")"
      and plist (Pair (a, Nil))          = atom a
        | plist (Pair (a, d as Pair _))  = atom a ^ " " ^ plist d
        | plist (Pair (a, d))            = atom a ^ " . " ^ atom d
        | plist t                        = atom t
    in atom t end

  (* ---- substitution: walk, occurs-check, unify ---- *)

  fun walk t s =
    case t of
        Var n =>
          (case List.find (fn (k, _) => k = n) s of
              SOME (_, t') => walk t' s
            | NONE         => t)
      | _ => t

  fun walkStar t s =
    case walk t s of
        Pair (a, d) => Pair (walkStar a s, walkStar d s)
      | t'          => t'

  fun occurs x t s =
    case walk t s of
        Var n       => n = x
      | Pair (a, d) => occurs x a s orelse occurs x d s
      | _           => false

  (* extend the substitution, rejecting circular terms (occurs-check). *)
  fun extend x t s =
    if occurs x t s then NONE else SOME ((x, t) :: s)

  fun unify u v s =
    let val u = walk u s and v = walk v s
    in
      case (u, v) of
          (Var a, Var b) => if a = b then SOME s else extend a v s
        | (Var a, _)     => extend a v s
        | (_, Var b)     => extend b u s
        | (Pair (a1, d1), Pair (a2, d2)) =>
            (case unify a1 a2 s of
                SOME s' => unify d1 d2 s'
              | NONE    => NONE)
        | (Atom a, Atom b) => if a = b then SOME s else NONE
        | (Sym a,  Sym b)  => if a = b then SOME s else NONE
        | (Num a,  Num b)  => if a = b then SOME s else NONE
        | (Nil, Nil)       => SOME s
        | _ => NONE
    end

  (* The bindings present in [s'] but not in its tail [s]. Because [unify] only
     ever conses new bindings onto the front, the extension is the prefix. *)
  fun prefixDiff (s', s) = List.take (s', List.length s' - List.length s)

  (* ---- state ---- *)

  type diseq = subst list
  type state = { sub   : subst,
                 ctr   : int,
                 diseq : diseq,
                 symC  : term list,
                 numC  : term list,
                 absC  : (term * term) list }

  type goal = state -> state Stream.stream

  val initState : state =
    { sub = [], ctr = 1, diseq = [], symC = [], numC = [], absC = [] }

  (* ---- constraint validation ---- *)

  (* Re-unify a stored binding-set against the substitution. *)
  fun unifyAll [] s = SOME s
    | unifyAll ((x, t) :: rest) s =
        (case unify (Var x) t s of
            SOME s' => unifyAll rest s'
          | NONE    => NONE)

  (* Walk the disequality store: a constraint whose binding-set can no longer
     unify is permanently satisfied (dropped); one that is fully entailed
     (empty extension) is VIOLATED (whole state fails); otherwise it is kept,
     simplified to its current extension. *)
  fun reapDiseq s diseqs =
    let
      fun go [] acc = SOME acc
        | go (d :: ds) acc =
            (case unifyAll d s of
                NONE     => go ds acc
              | SOME s'  =>
                  let val pre = prefixDiff (s', s)
                  in if null pre then NONE else go ds (pre :: acc) end)
    in go diseqs [] end

  fun groundTerm t =
    case t of
        Var _       => false
      | Pair (a, d) => groundTerm a andalso groundTerm d
      | _           => true

  fun varId (Var n) = SOME n | varId _ = NONE

  (* symbolo / numbero: each constrained term is satisfied once it walks to the
     right shape, kept (as its current variable) while still unbound, and fails
     if it walks to an incompatible shape. *)
  fun valTyped pred s ts =
    let
      fun go [] acc = SOME acc
        | go (t :: rest) acc =
            (case walk t s of
                (v as Var _) => go rest (v :: acc)
              | other        => if pred other then go rest acc else NONE)
    in go ts [] end

  fun isSym (Sym _) = true | isSym _ = false
  fun isNum (Num _) = true | isNum _ = false

  (* a term must not appear as a sub-term of another (both already resolved). *)
  fun subterm a t =
    a = t orelse (case t of Pair (x, y) => subterm a x orelse subterm a y
                          | _ => false)

  fun valAbsento s pairs =
    let
      fun go [] acc = SOME acc
        | go ((a0, t0) :: rest) acc =
            let val a = walkStar a0 s
                val t = walkStar t0 s
            in
              if subterm a t then NONE
              else if groundTerm a andalso groundTerm t then go rest acc
              else go rest ((a0, t0) :: acc)
            end
    in go pairs [] end

  (* Re-validate every constraint against the (possibly extended) substitution,
     returning a state with simplified stores, or NONE if any is violated. *)
  fun validate ({ sub, ctr, diseq, symC, numC, absC } : state) =
    case reapDiseq sub diseq of
        NONE => NONE
      | SOME diseq' =>
          (case valTyped isSym sub symC of
              NONE => NONE
            | SOME symC' =>
                (case valTyped isNum sub numC of
                    NONE => NONE
                  | SOME numC' =>
                      (* a variable cannot be both a symbol and a number *)
                      let
                        val symIds = List.mapPartial varId symC'
                        val clash  = List.exists
                                       (fn t => case varId t of
                                                   SOME i => List.exists (fn j => j = i) symIds
                                                 | NONE => false)
                                       numC'
                      in
                        if clash then NONE
                        else case valAbsento sub absC of
                                NONE => NONE
                              | SOME absC' =>
                                  SOME { sub = sub, ctr = ctr, diseq = diseq',
                                         symC = symC', numC = numC', absC = absC' }
                      end))

  (* ---- core goal combinators ---- *)

  val succeed : goal = fn st => Stream.singleton st
  val fail    : goal = fn _  => Stream.empty

  (* The body is suspended, so a relation that recurs under [fresh] gives the
     other branches of a [disj] their turn before it goes on. *)
  fun fresh (f : term -> goal) : goal =
    fn ({ sub, ctr, diseq, symC, numC, absC } : state) =>
      Stream.delay (fn () =>
        f (Var ctr) { sub = sub, ctr = ctr + 1, diseq = diseq,
                      symC = symC, numC = numC, absC = absC })

  fun conj [] = succeed
    | conj [g] = g
    | conj (g :: gs) = (fn st => Stream.bind (g st) (conj gs))

  fun disj gs =
    fn st =>
      let
        fun go []          = Stream.empty
          | go (g :: rest) =
              Stream.interleave (Stream.delay (fn () => g st)) (go rest)
      in go gs end

  fun conde clauses = disj (List.map conj clauses)

  (* ---- equality / disequality goals ---- *)

  fun setSub ({ ctr, diseq, symC, numC, absC, ... } : state) sub' =
    { sub = sub', ctr = ctr, diseq = diseq, symC = symC, numC = numC, absC = absC }

  fun op == (u, v) : goal =
    fn (st as { sub, ... } : state) =>
      (case unify u v sub of
          NONE    => Stream.empty
        | SOME s' =>
            (case validate (setSub st s') of
                NONE     => Stream.empty
              | SOME st' => Stream.singleton st'))

  fun op =/= (u, v) : goal =
    fn (st as { sub, diseq, ctr, symC, numC, absC } : state) =>
      (case unify u v sub of
          NONE    => Stream.singleton st                 (* can never be equal *)
        | SOME s' =>
            let val pre = prefixDiff (s', sub)
            in
              if null pre then Stream.empty              (* already equal *)
              else
                let val st' = { sub = sub, ctr = ctr, diseq = pre :: diseq,
                                symC = symC, numC = numC, absC = absC }
                in case validate st' of
                       NONE      => Stream.empty
                     | SOME st'' => Stream.singleton st''
                end
            end)

  (* ---- constraint goals ---- *)

  fun withSym ({ sub, ctr, diseq, symC, numC, absC } : state) t =
    { sub = sub, ctr = ctr, diseq = diseq,
      symC = t :: symC, numC = numC, absC = absC }
  fun withNum ({ sub, ctr, diseq, symC, numC, absC } : state) t =
    { sub = sub, ctr = ctr, diseq = diseq,
      symC = symC, numC = t :: numC, absC = absC }
  fun withAbs ({ sub, ctr, diseq, symC, numC, absC } : state) p =
    { sub = sub, ctr = ctr, diseq = diseq,
      symC = symC, numC = numC, absC = p :: absC }

  fun symbolo t : goal =
    fn st => (case validate (withSym st t) of
                 NONE => Stream.empty | SOME st' => Stream.singleton st')
  fun numbero t : goal =
    fn st => (case validate (withNum st t) of
                 NONE => Stream.empty | SOME st' => Stream.singleton st')
  fun absento (a, t) : goal =
    fn st => (case validate (withAbs st (a, t)) of
                 NONE => Stream.empty | SOME st' => Stream.singleton st')

  (* ---- reification ---- *)

  fun reifyName n = Sym ("_." ^ Int.toString n)

  (* Build a naming substitution mapping each still-unbound variable, in
     first-occurrence order, to _.0, _.1, ... *)
  fun reifyS t s =
    case walk t s of
        Var n        => (n, reifyName (List.length s)) :: s
      | Pair (a, d)  => reifyS d (reifyS a s)
      | _            => s

  fun reify t ({ sub, ... } : state) =
    let val v = walkStar t sub
    in walkStar v (reifyS v []) end

  (* ---- drivers ---- *)

  fun run n (f : term -> goal) =
    List.map (reify (Var 0)) (Stream.take n (f (Var 0) initState))

  fun runStar (f : term -> goal) =
    List.map (reify (Var 0)) (Stream.toList (f (Var 0) initState))
end
