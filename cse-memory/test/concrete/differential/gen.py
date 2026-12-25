#!/usr/bin/env python3
"""The differential sample of test/concrete: random action sequences on the
whole memory, run by the port's concrete memory (differential.ml) and by the
Rocq it follows (bot_theories/ShapedMemory.v, [Shaped_Memory_F CC_UX]'s
[step], computed with vm_compute), whose results are kept in expected.txt.

sequences.txt and expected.txt hold seed 20261202, 60 sequences. To
regenerate them from a CSE checkout whose bot_theories is built (dune build
bot_theories/ShapedMemory.vo), in this directory:

    python3 gen.py sequences 20261202 60 .
    coqc -R $CSE/_build/default/theories CSE -R $CSE/_build/default/bot_theories BoT \
         Differential.v > Differential.out
    python3 gen.py expect Differential.out > expected.txt

With --capabilities, the sample is of the whole capability stack
(bot_theories/Stacks/Cheri/CheriMemory16.v, [step]): calls of the checked
actions through capabilities, moves of windows that cut capabilities, stores
of zeros over them, permissions dropped, and the permission level of a block
lowered. Gillian-CHERI/test/differential holds seed 20261224, 180 sequences. Rocq
prints each result by the functions of the preamble, as the port does
(Gillian-CHERI/test/differential.ml). To regenerate them, build
bot_theories/Stacks/Cheri/CheriMemory16.vo and proceed as above, with the
option, and with the commit of that checkout as the last argument of expect.

usage: gen.py [--capabilities] sequences SEED N OUTDIR
                   writes OUTDIR/sequences.txt and OUTDIR/Differential.v
       gen.py expect COQC_OUTPUT
       gen.py --capabilities expect COQC_OUTPUT COMMIT
                   prints Rocq's results, one per line
"""
import random
import re
import sys

CHUNKS = [("int8signed", 1), ("int8unsigned", 1), ("int16signed", 2),
          ("int16unsigned", 2), ("int32", 4), ("int64", 8)]
INTS = [0, 1, -1, 127, 128, 255, 256, 300, -129, 32767, 32768, 65535, 65536,
        2**31 - 1, 2**31, -2**31, 2**32 + 5, 2**63 - 1, -2**63, 2**64 + 3,
        16909060, 0x0102030405060708, -2, 42]


# a value is a tagged tuple, printed twice; a capability is ("cap", block,
# offset, base, length, lacks), where lacks names its tag ("t") if it is off,
# and by its place in the record each permission that it does not have
def rz(z):
    return f"({z})" if z < 0 else str(z)


def rocq_val(v):
    t = v[0]
    if t == "ptr":
        return f"VPtr {v[1]} {rz(v[2])}"
    if t == "int":
        return f"VInt {rz(v[1])}"
    if t == "nat":
        return f"VNat {v[1]}"
    if t == "bool":
        return f"VBool {'true' if v[1] else 'false'}"
    if t == "str":
        return f'VString "{v[1]}"'
    if t == "undef":
        return "VUndef"
    if t == "null":
        return "VNull"
    if t == "cap":
        return f"VCap ({rocq_cap(v)})"
    if t == "frag":
        return f"VList [VInt {v[1]}; VCap ({rocq_cap(v[2])})]"
    raise ValueError(t)


def rocq_cap(c):
    _, b, o, base, length, lacks = c
    bits = ["false" if x in lacks else "true" for x in "t012345"]
    return f"mkCapability {bits[0]} {b} {rz(o)} {rz(base)} {rz(length)} {' '.join(bits[1:])}"


def offset(size, width):
    r = rnd.random()
    if r < 0.80:  # aligned, inside
        slots = max(1, size // width)
        return rnd.randrange(slots) * width
    if r < 0.90:  # anywhere up to one past the end
        return rnd.randrange(size + 2)
    return rnd.randrange(size + 1)


def sequence():
    sizes = {1: rnd.choice([8, 16, 12, 16]), 2: rnd.choice([4, 8, 16])}
    acts = [("alloc", [("int", sizes[1])]), ("alloc", [("int", sizes[2])])]
    for _ in range(rnd.randrange(8, 15)):
        b = rnd.choice([1, 1, 2])
        r = rnd.random()
        if r < 0.33:
            ch, w = rnd.choice(CHUNKS)
            acts.append(("store", [("ptr", b, offset(sizes[b], w)),
                                   ("int", rnd.choice(INTS)), ("str", ch)]))
        elif r < 0.41:
            ch, w = rnd.choice([("int64", 8), ("int64", 8), ("int32", 4)])
            tb = rnd.choice([1, 2])
            acts.append(("store", [("ptr", b, offset(sizes[b], w)),
                                   ("ptr", tb, rnd.randrange(0, 9)), ("str", ch)]))
        elif r < 0.46:
            ch, w = rnd.choice(CHUNKS)
            acts.append(("store", [("ptr", b, offset(sizes[b], w)),
                                   rnd.choice([("undef",), ("null",)]), ("str", ch)]))
        elif r < 0.72:
            ch, w = rnd.choice(CHUNKS)
            acts.append(("load", [("ptr", b, offset(sizes[b], w)), ("str", ch)]))
        elif r < 0.90:
            sb = rnd.choice([1, 2])
            sz = rnd.choice([0, 1, 2, 3, 4, 5, 6, 8, 8, 12, 16])
            do = rnd.randrange(0, max(1, sizes[b] - sz + 1)) if rnd.random() < 0.85 \
                else rnd.randrange(sizes[b] + 1)
            so = rnd.randrange(0, max(1, sizes[sb] - sz + 1)) if rnd.random() < 0.85 \
                else rnd.randrange(sizes[sb] + 1)
            acts.append(("move", [("ptr", b, do), ("ptr", sb, so), ("int", sz)]))
        elif r < 0.95:
            acts.append(("valid", [("ptr", b, rnd.randrange(sizes[b] + 2)),
                                   ("bool", rnd.random() < 0.5)]))
        elif r < 0.98:
            acts.append(("drop", [("ptr", b, 0), ("nat", rnd.randrange(0, 5))]))
        else:
            acts.append(("free", [("ptr", b, rnd.choice([0, 0, 4]))]))
    return acts




def seq_val(v):
    t = v[0]
    if t == "ptr":
        return f"ptr:{v[1]}:{v[2]}"
    if t in ("int", "nat"):
        return f"{t}:{v[1]}"
    if t == "bool":
        return f"bool:{'true' if v[1] else 'false'}"
    if t == "str":
        return f"str:{v[1]}"
    if t in ("undef", "null"):
        return t
    if t == "cap":
        return ":".join(["cap"] + [str(x) for x in v[1:]])
    if t == "frag":
        return f"frag:{v[1]}:" + seq_val(v[2])[4:]
    raise ValueError(t)


# The capability stack's sequences: two or three blocks, and calls that may fail
def capability_sequence():
    sizes = [rnd.choice([32, 48, 48, 64, 40]) for _ in range(rnd.choice([2, 2, 3]))]
    acts = [("alloc", [("int", n)]) for n in sizes]

    def some(p):
        return rnd.random() < p

    def block():
        return rnd.randrange(len(sizes)) + 1

    # the capability of an access at o of the block b: now and then one that
    # does not allow it, by a permission of uses, its tag, or its bounds. It
    # lacks the permissions of less in any case.
    def through(b, o, uses, less=""):
        lacks = "".join(sorted(set(less) | {p for p in uses if some(0.05)}))
        base, length = 0, sizes[b - 1]
        if some(0.02):
            lacks = "t" + lacks
        if some(0.03):
            base, length = rnd.choice([(16, 16), (0, 16), (8, 24)])
        return ("cap", b, o, base, length, lacks)

    # a capability to keep in memory
    def kept():
        b = block()
        lacks = ("t" if some(0.12) else "") + ("5" if some(0.3) else "")
        return ("cap", b, rnd.choice([0, 0, 4, 16]), 0, sizes[b - 1], lacks)

    def place(b):
        return 16 * rnd.randrange(max(1, sizes[b - 1] // 16))

    def anywhere(b):
        return rnd.randrange(sizes[b - 1] + (2 if some(0.1) else 0))

    def byte_chunk():
        return ("str", rnd.choice(["int8unsigned", "int8unsigned", "int8signed"]))

    steps = rnd.randrange(9, 15)
    for step in range(steps):
        b = block()
        r = rnd.random() if step > 1 else 0  # two capabilities to begin with
        if r < 0.24:
            o = anywhere(b) if some(0.06) else place(b)
            v = ("undef",) if some(0.08) else ("int", rnd.choice([0, 0, 1])) if some(0.08) else kept()
            acts.append(("store", [through(b, o, "2345"), v, ("str", "cap16")]))
        elif r < 0.31:
            i = rnd.randrange(16)
            o = anywhere(b) if some(0.4) else place(b) + i
            acts.append(("store", [through(b, o, "2"), ("frag", i, kept()), byte_chunk()]))
        elif r < 0.42:
            ch, _w = rnd.choice(CHUNKS)
            v = ("undef",) if some(0.08) else ("int", rnd.choice(INTS))
            acts.append(("store", [through(b, anywhere(b), "2"), v, ("str", ch)]))
        elif r < 0.50:
            acts.append(("load", [through(b, place(b), "01"), ("str", "cap16")]))
        elif r < 0.56:
            acts.append(("load", [through(b, anywhere(b), "0"), byte_chunk()]))
        elif r < 0.60:
            ch, _w = rnd.choice(CHUNKS)
            acts.append(("load", [through(b, anywhere(b), "0"), ("str", ch)]))
        elif r < 0.66:
            n = rnd.choice([0, 1, 4, 8, 15, 16, 16, 17, 24, 32, 48])
            o = rnd.randrange(max(1, sizes[b - 1] - n + 1)) if some(0.9) else anywhere(b)
            acts.append(("store_zeros", [through(b, o, "2"), ("int", -1 if some(0.02) else n)]))
        elif r < 0.94:
            s = block()
            n = rnd.choice([0, 1, 4, 8, 12, 15, 16, 16, 16, 17, 20, 24, 28, 32, 32, 40, 48])
            to, of = max(1, sizes[b - 1] - n + 1), max(1, sizes[s - 1] - n + 1)
            if some(0.75):  # equal remainders, half of them 0
                k = 0 if some(0.5) else rnd.randrange(16)
                do = k + 16 * rnd.randrange(max(1, (to - k + 15) // 16))
                so = k + 16 * rnd.randrange(max(1, (of - k + 15) // 16))
            else:
                do, so = rnd.randrange(to), rnd.randrange(of)
            # which of the four moves the permissions choose
            src, dst = rnd.choices([("", ""), ("1", ""), ("", "3"), ("", "4")], [8, 3, 5, 5])[0]
            acts.append(("move", [through(b, do, "2", dst), through(s, so, "0", src), ("int", n)]))
        elif r < 0.97:
            acts.append(("drop", [("ptr", b, 0), ("nat", rnd.randrange(0, 5))]))
        else:
            v = ("int", 0) if some(0.2) else through(b, 4 if some(0.1) else 0, "")
            acts.append(("free", [v]))
    return acts


PREAMBLE = r'''(* The differential sample's sequences on the shaped memory's step, generated by
   cse-memory/test/concrete/differential/gen.py; not part of any build. *)
From stdpp Require Import base gmap.
From CSE Require Import Basics MemoryModel ConcreteMemoryModel.
From CSE.Combinators Require Import Common Sum.
From BoT Require Import OwnedNode TreeNode BlockTree CanonicalTree CC_NodeInstantiation BoT_EBO_Sim ShapedTree ShapedMemory.

Module SM := Shaped_Memory_F CC_UX.

Definition alloc : SM.action_t := SM.VA.act_map act_new.
Definition tree_act (β : CC_BTC.action_t) : SM.action_t :=
  SM.VA.act_map (act_subaction' (act_subaction (SM.PL.pa_tree β))).
Definition load := tree_act CC_BTC.act_lookup.
Definition store := tree_act CC_BTC.act_mutate.
Definition free : SM.action_t := SM.VA.act_map (act_subaction' act_free).
Definition drop : SM.action_t := SM.VA.act_map (act_subaction' (act_subaction SM.PL.pa_drop_perm)).
Definition valid : SM.action_t := SM.VA.act_valid.
Definition move : SM.action_t := SM.VA.act_move.

Fixpoint run_all (μ : SM.t) (acts : list (SM.action_t * list val)) (acc : list (option (coutcome * list val)))
  : list (option (coutcome * list val)) * SM.free_t * SM.free_t :=
  match acts with
  | [] => (rev acc, SM.get_entry 0 μ, SM.get_entry 1 μ)
  | (α, vs) :: rest =>
      match SM.step μ α vs with
      | Some (co, μ', outs) => run_all μ' rest (Some (co, outs) :: acc)
      | None => (rev (None :: acc), SM.get_entry 0 μ, SM.get_entry 1 μ)
      end
  end.

'''


# Each result as one string: the answers, then the entries of the first three
# blocks, trees whole. In an array, the bytes of one capability that follow each
# other are written as one run, and so are equal values.
CAPABILITY_PREAMBLE = r'''(* The differential sample's sequences on the capability stack's step, generated by
   cse-memory/test/concrete/differential/gen.py; not part of any build. *)
From Stdlib Require Import String ZArith.
From stdpp Require Import base gmap pretty.
From CSE Require Import Basics MemoryModel ConcreteMemoryModel.
From CSE Require Import Instantiation.Common.
From CSE.Combinators Require Import Sum.
From BoT Require Import TreeNode CapValue FragmentSingle ValueTranslation AddedStoreZeros.
From BoT.Stacks.Cheri Require Import CheriShapedMemory CapSingle.
From BoT.Stacks.Cheri Require CheriMemory16.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.

Module M := CheriMemory16.Keeping.
Module N := C16.RE.ME.P.N.

Definition action : Type := with_store_zeros mem_action_t.
Definition alloc : action := act_plain (memact_basic act_new).
Definition load : action := act_plain (memact_basic act_lookup).
Definition store : action := act_plain (memact_basic act_mutate).
Definition free : action := act_plain (memact_basic act_free).
Definition move : action := act_plain memact_move.
Definition store_zeros : action := act_store_zeros.
Definition drop : action := act_plain memact_drop_perm.

Definition all (ss : list string) : string := String.concat "" ss.
Definition listed (ss : list string) : string := all ["["; String.concat "; " ss; "]"].

Definition cap (c : capability) : string :=
  let off (b : bool) (s : string) := if b then "" else s in
  let lacks := all [off (cap_tag c) "t"; off (cap_perm_load c) "0"; off (cap_perm_cap_load c) "1";
    off (cap_perm_store c) "2"; off (cap_perm_cap_store c) "3"; off (cap_perm_cap_store_local c) "4";
    off (cap_perm_global c) "5"] in
  all [pretty (Z.pos (cap_block c)); "+"; pretty (cap_ofs c); "["; pretty (cap_base c); ","; pretty (cap_length c); "]";
    lacks].

Fixpoint preval_text (v : preval) : string :=
  match v with
  | pVNull => "null"
  | pVUndef => "undef"
  | pVBool b => if b then "true" else "false"
  | pVNat n => all ["n"; pretty n]
  | pVInt i => all ["i"; pretty i]
  | pVPtr b o => all ["p"; pretty (Z.pos b); "+"; pretty o]
  | pVString s => s
  | pVCap c => all ["c"; cap c]
  | pVList vs => listed (map preval_text vs)
  | _ => "?"
  end.
Definition value (v : val) : string := preval_text (proj1_sig v).

Definition chunk (ch : N.NC.chunk) : string :=
  all [if fst ch then "s" else "u"; pretty (N.NC.chunk_size ch)].

Definition uniform (u : N.U.uniform) : string :=
  match u with N.U.UInner _ => "zeros" | N.U.UUndef => "undef" end.

Inductive item : Type := run (first last : Z) (c : string) | other (s : string) (n : nat).

Definition put (s : string) (rest : list item) : list item :=
  match rest with
  | other s' n :: rest' => if String.eqb s s' then other s (S n) :: rest' else other s 1 :: rest
  | _ => other s 1 :: rest
  end.

Fixpoint items (vs : list N.U.value) : list item :=
  match vs with
  | [] => []
  | v :: vs =>
      let rest := items vs in
      match v with
      | N.U.VInner (N.S.Outer (CapByte x)) =>
          match fragment_of x with
          | Some (i, c) =>
              match rest with
              | run j k c' :: rest' =>
                  if (Z.eqb j (i + 1) && String.eqb (cap c) c')%bool then run i k c' :: rest' else run i i (cap c) :: rest
              | _ => run i i (cap c) :: rest
              end
          | None => put (value x) rest
          end
      | N.U.VInner (N.S.Inner x) => put (all ["i"; pretty x]) rest
      | N.U.VUndefined => put "undef" rest
      end
  end.

Definition show_item (i : item) : string :=
  match i with run i j c => all ["f"; pretty i; "-"; pretty j; " "; c] 
  | other s n => if Nat.eqb n 1 then s else all [s; " x"; pretty n] end.

Definition node (n : N.BTC.tnode) : string :=
  match n with
  | Owned (N.NA.FromArray (N.ALayer.AN.single_node (v, ch))) => all [chunk ch; " "; String.concat "" (map show_item (items [v]))]
  | Owned (N.NA.FromArray (N.ALayer.AN.array_node (vs, ch))) => all [chunk ch; " "; listed (map show_item (items vs))]
  | Owned (N.NA.Compact u k) => all [uniform u; " "; pretty k]
  | NotOwned NotOwnedTotally => "none"
  | NotOwned NotOwnedPartially => "part"
  end.

Fixpoint tree (t : N.BTC.tree) : string :=
  match t with
  | N.BTC.Leaf n lo hi => all ["("; pretty lo; "-"; pretty hi; " "; node n; ")"]
  | N.BTC.Branch n lo hi l r => all ["("; pretty lo; "-"; pretty hi; " "; node n; " "; tree l; " "; tree r; ")"]
  end.

Definition entry (e : M.free_t) : string :=
  match e with
  | SL (level, (t, bound)) =>
      all [match level with Some n => all ["level "; pretty n] | None => "no level" end; ", ";
        match bound with Some n => all ["bound "; pretty n] | None => "no bound" end; ", ";
        match t with Some t => tree t | None => "no tree" end]
  | SR _ => "freed"
  | SZERO => "none"
  end.

Definition answer (co : coutcome) (outs : list val) : string :=
  all [match co with cout_ok => "ok " | cout_err => "err " | cout_miss => "miss " end; listed (map value outs)].

Fixpoint run_all (μ : M.t) (acts : list (action * list val)) (acc : list string) : string :=
  let line acc := String.concat " | " (rev acc ++ map (fun a => entry (M.get_entry a μ)) [0; 1; 2]%nat) in
  match acts with
  | [] => line acc
  | (α, vs) :: rest =>
      match CheriMemory16.step μ α vs with
      | Some (co, μ', outs) => run_all μ' rest (answer co outs :: acc)
      | None => line ("undefined" :: acc)
      end
  end.

'''


def write_sequences(seed, n, out, sequence, preamble):
    global rnd
    rnd = random.Random(seed)
    seqs = [sequence() for _ in range(n)]
    with open(f"{out}/sequences.txt", "w") as f:
        for s in seqs:
            f.write(" | ".join(" ".join([a] + [seq_val(v) for v in vs]) for a, vs in s) + "\n")
    with open(f"{out}/Differential.v", "w") as f:
        f.write(preamble)
        for s in seqs:
            body = "; ".join(f"({a}, [{'; '.join(rocq_val(v) for v in vs)}])" for a, vs in s)
            f.write(f"Eval vm_compute in run_all \u2205 [{body}] [].\n")
    print(f"{n} sequences, {sum(len(s) for s in seqs)} steps", file=sys.stderr)


def canon(s):
    s = re.sub(r"\s+", " ", s).strip()
    s = re.sub(r"([\(\[]) ", r"\1", s)
    s = re.sub(r" ([\)\];,])", r"\1", s)
    return s


def rocq_blocks(text):
    """Each result coqc prints, on one line, without module qualifiers and
    with a value's proof term dropped."""
    blocks, cur = [], None
    for line in text.splitlines():
        if line.startswith("     = "):
            cur = [line[7:]]
        elif line.startswith("     : "):
            if cur is not None:
                blocks.append(" ".join(cur))
            cur = None
        elif cur is not None:
            cur.append(line)
    out = []
    for b in blocks:
        b = re.sub(r"\s+", " ", b)
        b = re.sub(r'(?<![A-Za-z0-9_"])(?:[A-Z][A-Za-z0-9_]*\.)+', "", b)
        b = re.sub(r"p(V[A-Za-z]+)((?:(?!\u21be).)*?) \u21be \1_obligation_\d+\2", r"\1\2", b)
        b = b.replace("%Z", "")
        out.append(canon(b))
    return out


def rocq_strings(text):
    """Each string coqc prints, on one line."""
    return re.findall(r'= "([^"]*)"\s*: \w+\n', text)


args = sys.argv[1:]
capabilities = args[:1] == ["--capabilities"]
if capabilities:
    args = args[1:]
if args[:1] == ["sequences"]:
    seed, n, out = int(args[1]), int(args[2]), args[3]
    if capabilities:
        write_sequences(seed, n, out, capability_sequence, CAPABILITY_PREAMBLE)
    else:
        write_sequences(seed, n, out, sequence, PREAMBLE)
elif args[:1] == ["expect"]:
    text = open(args[1]).read()
    if capabilities:
        print(f"# computed by the Rocq of CSE's commit {args[2]}")
    for b in rocq_strings(text) if capabilities else rocq_blocks(text):
        print(b)
else:
    sys.exit(__doc__)
