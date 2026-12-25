open Gillian.Gil_syntax
open Gillian.General

(** JSIL external procedure calls *)
module M
    (Val : Val.S)
    (ESubst : ESubst.S with type vt = Val.t and type t = Val.et)
    (Store : Store.S with type vt = Val.t)
    (State :
      State.S
        with type vt = Val.t
         and type st = ESubst.t
         and type store_t = Store.t)
    (Call_stack : Call_stack.S with type vt = Val.t and type store_t = Store.t) =
struct
  let execute_printf _prog state cs i x v_args _j =
    let store = State.get_store state in
    let _ = Store.put store x (Val.from_literal Null) in
    let end_state = State.set_store state store in
    let () =
      Gillian.Logging.verbose (fun m ->
          m "C PRINTF WITH: %a" (Fmt.Dump.list Val.full_pp) v_args)
    in
    [ (end_state, cs, i, i + 1) ]

  let pow2 n = Z.shift_left Z.one n

  (** The representative of [s] modulo [m] in [\[-h, m - h)], for an integer [s]
      with [s + k >= 0] and [k] congruent to [h] modulo [m]: the runtime's
      two's-complement wrap of a C integer (CompCert's [Int.repr] read through
      [Int.signed], or through [Int.unsigned] when [h = 0]). It is [s] itself
      when the path entails [-h <= s < m - h], and [((s + k) mod m) - h]
      otherwise. The dividend [s + k] is non-negative, so the concrete
      truncating [mod] and the solver's Euclidean one agree on it. *)
  let wrap state s ~m ~h ~k =
    match s with
    | Expr.Lit (Int z) -> Expr.int_z (Z.sub (Z.erem (Z.add z k) m) h)
    | _ ->
        let open Expr.Infix in
        let in_range =
          Expr.int_z (Z.neg h) <= s && s < Expr.int_z (Z.sub m h)
        in
        let may_leave =
          match Val.from_expr (not in_range) with
          | Some f -> State.sat_check state f
          | None -> true
        in
        if may_leave then
          Expr.imod (s + Expr.int_z k) (Expr.int_z m) - Expr.int_z h
        else s

  let int_arg name v =
    match Val.to_literal v with
    | Some (Literal.Int z) -> z
    | _ -> Fmt.failwith "%s: a literal integer argument was expected" name

  let string_arg name v =
    match Val.to_literal v with
    | Some (Literal.String str) -> str
    | _ -> Fmt.failwith "%s: a literal string argument was expected" name

  let return_value state cs i x e =
    let v =
      match Val.from_expr e with
      | Some v -> v
      | None -> Fmt.failwith "%a is not a value" Expr.pp e
    in
    let store = State.get_store state in
    let () = Store.put store x v in
    [ (State.set_store state store, cs, i, i + 1) ]

  (** The result of a procedure that may decline an operand it cannot express:
      [{{ "ok", v }}], or [{{ "unsupported" }}]. A list of literals is built as
      a literal ([Expr.list]), since a concrete run's values are literals only.
  *)
  let ok e = Expr.list [ Expr.string "ok"; e ]

  let unsupported = Expr.list [ Expr.string "unsupported" ]

  (** [EXTERN_wrap(s, m, h, k)]: [wrap]. *)
  let execute_wrap _prog state cs i x v_args _j =
    match v_args with
    | [ s; m; h; k ] ->
        let arg = int_arg "EXTERN_wrap" in
        return_value state cs i x
          (wrap state (Val.to_expr s) ~m:(arg m) ~h:(arg h) ~k:(arg k))
    | _ -> failwith "EXTERN_wrap expects four arguments"

  (** [EXTERN_wrap_offset(s)]: a moved pointer's offset, [s] modulo 2^64 in
      [\[0, 2^64)], for [s + 2^64 >= 0]. With [--assume-no-wrap] in bi-abduction
      ([Cuts.no_wrap]), a value that can lie in the range is taken to, as where
      it crosses the memory's boundary ([CseMemory.wrap]). *)
  let execute_wrap_offset _prog state cs i x v_args _j =
    match v_args with
    | [ s ] ->
        let s = Val.to_expr s and m = pow2 64 in
        let state =
          if Cse_states.Cuts.(active no_wrap) then
            let inside = Expr.Infix.(Expr.zero_i <= s && s < Expr.int_z m) in
            Option.value (State.assume_a state [ inside ]) ~default:state
          else state
        in
        return_value state cs i x (wrap state s ~m ~h:Z.zero ~k:m)
    | _ -> failwith "EXTERN_wrap_offset expects one argument"

  (** [EXTERN_shift(op, x, n, bits)]: [x] shifted by [n] at a width of [bits],
      for an amount the caller has checked to lie in [\[0, bits)] (CompCert's
      [Int.shl], [Int.shr], [Int.shru] and their [Int64] forms):
      - ["shl"]: [x * 2^n], wrapped;
      - ["shr"]: the floor of [x / 2^n], written over the non-negative dividend
        [x + 2^(bits - 1)];
      - ["shru"]: the unsigned reading of [x] divided by [2^n], wrapped back. A
        symbolic amount is [unsupported]. *)
  let execute_shift _prog state cs i x v_args _j =
    let name = "EXTERN_shift" in
    match v_args with
    | [ op; v; n; bits ] -> (
        let op = string_arg name op and bits = Z.to_int (int_arg name bits) in
        let v = Val.to_expr v and h = pow2 (bits - 1) and m = pow2 bits in
        match Val.to_literal n with
        | Some (Literal.Int n) ->
            let n = Z.to_int n in
            let shl_k = Z.add h (pow2 (bits + n)) in
            let shr_shift = Z.neg (pow2 (bits - 1 - n)) in
            let open Expr.Infix in
            let result =
              match op with
              | "shl" -> wrap state (v * Expr.int_z (pow2 n)) ~m ~h ~k:shl_k
              | "shr" ->
                  Expr.int_z shr_shift
                  + ((v + Expr.int_z h) / Expr.int_z (pow2 n))
              | "shru" ->
                  let u = wrap state v ~m ~h:Z.zero ~k:m in
                  let q = u / Expr.int_z (pow2 n) in
                  if n = 0 then wrap state q ~m ~h ~k:h else q
              | _ -> Fmt.failwith "%s: unknown shift %s" name op
            in
            return_value state cs i x (ok result)
        | _ -> return_value state cs i x unsupported)
    | _ -> Fmt.failwith "%s expects four arguments" name

  (** [EXTERN_bitwise(op, x, y, bits)]: ["and"], ["or"] or ["xor"] of two
      [bits]-bit signed representatives (CompCert's [Int.and] etc.; on
      two's-complement representatives the bitwise operations of [Z] give the
      representative of the result). Two literals are computed. An ["and"] with
      a literal mask [-1], [0] or [2^j - 1] is [x], [0] or [x] modulo [2^j].
      Anything else is [unsupported]. *)
  let execute_bitwise _prog state cs i x v_args _j =
    let name = "EXTERN_bitwise" in
    match v_args with
    | [ op; a; b; bits ] -> (
        let op = string_arg name op and bits = Z.to_int (int_arg name bits) in
        let a = Val.to_expr a and b = Val.to_expr b in
        let mask_and v mask =
          if Z.equal mask Z.minus_one then Some v
          else if Z.equal mask Z.zero then Some Expr.zero_i
          else
            let j = Z.numbits mask in
            if Z.sign mask > 0 && Z.equal (Z.succ mask) (pow2 j) && j < bits
            then Some (wrap state v ~m:(pow2 j) ~h:Z.zero ~k:(pow2 bits))
            else None
        in
        let result =
          match (op, a, b) with
          | "and", Expr.Lit (Int p), Expr.Lit (Int q) ->
              Some (Expr.int_z (Z.logand p q))
          | "or", Expr.Lit (Int p), Expr.Lit (Int q) ->
              Some (Expr.int_z (Z.logor p q))
          | "xor", Expr.Lit (Int p), Expr.Lit (Int q) ->
              Some (Expr.int_z (Z.logxor p q))
          | "and", v, Expr.Lit (Int mask) | "and", Expr.Lit (Int mask), v ->
              mask_and v mask
          | ("and" | "or" | "xor"), _, _ -> None
          | _ -> Fmt.failwith "%s: unknown operator %s" name op
        in
        match result with
        | Some e -> return_value state cs i x (ok e)
        | None -> return_value state cs i x unsupported)
    | _ -> Fmt.failwith "%s expects four arguments" name

  (** [EXTERN_ftoi(f)]: [{{ "ok", t }}] for a literal float [f], with [t] its
      truncation toward zero; [{{ "symbolic" }}] otherwise. The caller has
      checked that [f] is a number in the range of the target type. *)
  let execute_ftoi _prog state cs i x v_args _j =
    match v_args with
    | [ f ] -> (
        match Val.to_literal f with
        | Some (Literal.Num f) ->
            return_value state cs i x (ok (Expr.int_z (Z.of_float f)))
        | _ -> return_value state cs i x (Expr.list [ Expr.string "symbolic" ]))
    | _ -> failwith "EXTERN_ftoi expects one argument"

  (** General External Procedure Treatment
      @param prog GIL program
      @param state Current state
      @param cs Current call stack
      @param i Current index
      @param x Variable that stores the result
      @param pid Procedure identifier
      @param v_args Parameters
      @param j Optional error index
      @return Resulting configuration *)
  let execute
      (prog : ('a, int) Prog.t)
      (state : State.t)
      (cs : Call_stack.t)
      (i : int)
      (x : string)
      (pid : string)
      (v_args : Val.t list)
      (j : int option) =
    match pid with
    | "EXTERN_printf" -> execute_printf prog state cs i x v_args j
    | "EXTERN_wrap" -> execute_wrap prog state cs i x v_args j
    | "EXTERN_wrap_offset" -> execute_wrap_offset prog state cs i x v_args j
    | "EXTERN_shift" -> execute_shift prog state cs i x v_args j
    | "EXTERN_bitwise" -> execute_bitwise prog state cs i x v_args j
    | "EXTERN_ftoi" -> execute_ftoi prog state cs i x v_args j
    | _ -> raise (Failure ("Unsupported external procedure call: " ^ pid))
end
