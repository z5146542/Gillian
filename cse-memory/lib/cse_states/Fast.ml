(** A test whose guard the path condition holds, or holds the negation of, as
    one of its facts, skips the solver questions that fact answers by itself,
    and keeps the rest: a branch on a guard whose negation is held takes the
    else side; a branch on a held guard asks only whether the guard is
    satisfiable, not whether its negation is; an entailment of a held guard
    holds; a satisfiability check of a guard whose negation is held fails. Every
    other test goes to the monad as before. A guard is looked up as it is and as
    the monad reduces it before it records a fact, since the path condition
    holds facts in that form; a guard that reduces to [true] or [false], which
    the monad answers from the literal, and a guard the path holds both ways go
    to the monad. *)

open Gil_syntax
module Base = Monadic.Delayed
module Pc = Monadic.Pc
module Gillian_result = Gillian.Utils.Gillian_result

let holds (pc : Pc.t) f =
  Expr.Set.mem f pc.Pc.learned || Pc.Pure_context.mem pc.Pc.pfs f

let negation = function
  | Expr.UnOp (Not, h) -> h
  | g -> Expr.UnOp (Not, g)

type decided = Holds | Fails | Open

(* The forms the path condition may hold [g] in: as written, and as [Pc.extend]
   records it. *)
let forms (pc : Pc.t) g =
  let reduced =
    try
      Some
        (Engine.Reduction.reduce_lexpr ~matching:pc.Pc.matching ~pfs:pc.Pc.pfs
           ~gamma:pc.Pc.gamma g)
    with _ -> None
  in
  match reduced with
  | Some r when not (Expr.equal r g) -> [ g; r ]
  | _ -> [ g ]

let is_literal = function
  | Expr.Lit (Bool _) -> true
  | _ -> false

let decide pc = function
  | Expr.Lit (Bool _) -> Open
  | g -> (
      let yes = forms pc g in
      if List.exists is_literal yes then Open
      else
        let no = forms pc (negation g) in
        if List.exists is_literal no then Open
        else
          match (List.exists (holds pc) yes, List.exists (holds pc) no) with
          | true, false -> Holds
          | false, true -> Fails
          | _ -> Open)

module Delayed = struct
  include Base

  let branch_on g ~then_ ~else_ =
    of_resolver (fun ~curr_pc ->
        match decide curr_pc g with
        | Fails -> (
            try resolve ~curr_pc (else_ ())
            with Smt.SMT_unknown ->
              Fmt.pr "TIMED OUT ON: %a" Expr.pp g;
              [])
        | Holds -> (
            try
              if Monadic.FOSolver.sat ~pc:curr_pc g then
                resolve ~curr_pc:(Pc.extend curr_pc [ g ]) (then_ ())
              else resolve ~curr_pc (else_ ())
            with Smt.SMT_unknown ->
              Fmt.pr "TIMED OUT ON: %a" Expr.pp g;
              [])
        | Open -> resolve ~curr_pc (Base.branch_on g ~then_ ~else_))

  let if_sure g ~then_ ~else_ =
    of_resolver (fun ~curr_pc ->
        match decide curr_pc g with
        | Holds -> resolve ~curr_pc:(Pc.extend curr_pc [ g ]) (then_ ())
        | Fails | Open -> resolve ~curr_pc (Base.if_sure g ~then_ ~else_))

  let check_sat g =
    of_resolver (fun ~curr_pc ->
        match decide curr_pc g with
        | Fails -> resolve ~curr_pc (return false)
        | Holds | Open -> resolve ~curr_pc (Base.check_sat g))

  (** Whether the path admits [g], as it may where the solver cannot decide. *)
  let may_hold g =
    of_resolver (fun ~curr_pc ->
        try resolve ~curr_pc (check_sat g)
        with
        | Smt.SMT_unknown
        | Gillian_result.Exc.Gillian_error
            (InternalError { msg = "SMT returned unknown"; _ })
        ->
          resolve ~curr_pc (return true))
end

module Ppx_sat_runtime = struct
  include Ppx_sat_runtime

  let if_then_else guard ~then_branch ~else_branch =
    Delayed.branch_on guard ~then_:then_branch ~else_:else_branch

  let if_sure_then_else guard ~then_branch ~else_branch =
    Delayed.if_sure guard ~then_:then_branch ~else_:else_branch
end
