/-!
Open Problem CS-F-CPLX-0374:
Is Group Isomorphism, for groups given by Cayley tables, in AC^0?

Primary sources:
- Grochow, Kardeş, and Levet, "Group Isomorphism and the Polylogarithmic-Time Hierarchy:
  Depth-2½ Circuits and Lower Bounds" (arXiv:2608.26257v1, August 2026; ECCC TR26-165,
  Revision #1, 28 October 2026).
- Barrington, Immerman, and Straubing, "On Uniformity within NC^1" (JCSS 41(3), 1990).

Faithful Lean 4 v4.36.0 formalization of the default DLOGTIME-uniform AC^0 formulation
using Lean 4 core.
-/

namespace Boundless.Curated.CS_F_CPLX_0374

/-- A finite group of order `N ≥ 1` specified explicitly by its Cayley (multiplication) table
    on `Fin N`. -/
structure CayleyGroup (N : Nat) where
  hPos : 1 ≤ N
  mul : Fin N -> Fin N -> Fin N
  one : Fin N
  inv : Fin N -> Fin N
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- Two Cayley-table groups of order `N` are isomorphic iff there is a bijection on `Fin N`
    preserving multiplication. -/
def areIso {N : Nat} (G1 G2 : CayleyGroup N) : Prop :=
  ∃ (f : Fin N -> Fin N) (g : Fin N -> Fin N),
    (∀ x, g (f x) = x) ∧
    (∀ y, f (g y) = y) ∧
    (∀ x y, f (G1.mul x y) = G2.mul (f x) (f y))

/-- Standard `N^3`-bit one-hot encoding of a Cayley table on `Fin N`: bit `(a * N + b) * N + c`
    is `true` iff `G.mul a b = c`. -/
def encodeCayleyTable {N : Nat} (G : CayleyGroup N) : List Bool :=
  (List.finRange N).flatMap (fun a =>
    (List.finRange N).flatMap (fun b =>
      (List.finRange N).map (fun c => decide (G.mul a b = c))))

/-- `2 * N^3`-bit encoding of an ordered pair of Cayley-table groups of order `N`. -/
def encodePair {N : Nat} (G1 G2 : CayleyGroup N) : List Bool :=
  encodeCayleyTable G1 ++ encodeCayleyTable G2

/-- Gate types in an unbounded fan-in Boolean circuit with negations pushed to inputs
    (equivalent to arbitrary NOT gates up to constant depth overhead). -/
inductive GateKind where
  | input (idx : Nat)
  | negInput (idx : Nat)
  | andGate
  | orGate
  | constFalse
  | constTrue
  deriving DecidableEq

/-- A layered unbounded fan-in Boolean circuit of depth `depth` and per-layer width `width`
    (`1 ≤ width`). Layer `0` contains input/constant leaves; each layer `l + 1` reads wires
    from layer `l`; the circuit output is gate `0` of layer `depth`. -/
structure LayeredCircuit (depth width : Nat) where
  hWidth : 1 ≤ width
  gateKind : Fin (depth + 1) -> Fin width -> GateKind
  wire : Fin depth -> Fin width -> Fin width -> Bool

/-- Evaluate all gates at layer `l` of circuit `C` on bitstring input `x`. -/
def evalLayer {depth width : Nat} (C : LayeredCircuit depth width) (x : List Bool) :
    (l : Nat) -> l ≤ depth -> Fin width -> Bool
  | 0, _, i =>
      match C.gateKind ⟨0, by omega⟩ i with
      | GateKind.input idx => x.getD idx false
      | GateKind.negInput idx => !(x.getD idx false)
      | GateKind.constTrue => true
      | GateKind.constFalse => false
      | GateKind.andGate => true
      | GateKind.orGate => false
  | l + 1, hl, i =>
      let prev := evalLayer C x l (by omega)
      match C.gateKind ⟨l + 1, by omega⟩ i with
      | GateKind.input idx => x.getD idx false
      | GateKind.negInput idx => !(x.getD idx false)
      | GateKind.constTrue => true
      | GateKind.constFalse => false
      | GateKind.andGate =>
          (List.finRange width).all (fun j =>
            if C.wire ⟨l, by omega⟩ i j then prev j else true)
      | GateKind.orGate =>
          (List.finRange width).any (fun j =>
            C.wire ⟨l, by omega⟩ i j && prev j)

/-- Output bit of circuit `C` on input `x` (gate `0` at the top layer `depth`). -/
def evalCircuit {depth width : Nat} (C : LayeredCircuit depth width) (x : List Bool) : Bool :=
  evalLayer C x depth (Nat.le_refl depth) ⟨0, C.hWidth⟩

/-- Little-endian binary encoding of a natural number `n` into a list of bits (at least 1 bit). -/
def natToBitsFuel : Nat -> Nat -> List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (n % 2 == 1) :: natToBitsFuel fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  if n = 0 then [false] else natToBitsFuel (n + 1) n

/-- Self-delimiting binary encoding of a list of natural numbers using 2-bit symbols
    (`00` = bit 0, `01` = bit 1, `10` = separator) so a multi-tape Turing machine can
    parse tuples `(tag, N, l, i, j)` of total length `O(log N)` in `O(log N)` steps. -/
def encodeNatList (xs : List Nat) : List Bool :=
  xs.flatMap (fun n =>
    (natToBits n).flatMap (fun b => [false, b]) ++ [true, false])

/-- Encode a `GateKind` as a natural-number tag + argument pair for DLOGTIME gate-type queries. -/
def gateKindCode : GateKind -> Nat × Nat
  | GateKind.constFalse => (0, 0)
  | GateKind.constTrue => (1, 0)
  | GateKind.andGate => (2, 0)
  | GateKind.orGate => (3, 0)
  | GateKind.input idx => (4, idx)
  | GateKind.negInput idx => (5, idx)

/-- Tape head movement directions. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- A deterministic 3-tape Turing machine (tape 0 holds the binary query input, tapes 1 and 2
    are work tapes) over alphabet `Fin tapeAlpha` (`0` = blank, `1` = `false`, `2` = `true`).
    Using 3 tapes allows linear-time (`O(log N)`) parsing, copying, and integer comparison
    on `O(log N)`-bit circuit-description queries, matching DLOGTIME-uniformity. -/
structure DetTM3 where
  numStates : Nat
  tapeAlpha : Nat
  hAlpha : 3 ≤ tapeAlpha
  startState : Fin numStates
  acceptState : Fin numStates
  rejectState : Fin numStates
  hDistinct : acceptState ≠ rejectState
  delta :
    Fin numStates ->
    Fin tapeAlpha -> Fin tapeAlpha -> Fin tapeAlpha ->
    Fin numStates ×
    (Fin tapeAlpha × Move) × (Fin tapeAlpha × Move) × (Fin tapeAlpha × Move)

/-- Configuration of a deterministic 3-tape Turing machine. -/
structure TM3Config (M : DetTM3) where
  state : Fin M.numStates
  head0 : Int
  head1 : Int
  head2 : Int
  tape0 : Int -> Fin M.tapeAlpha
  tape1 : Int -> Fin M.tapeAlpha
  tape2 : Int -> Fin M.tapeAlpha

/-- Initial configuration of `M` with bitstring `x` on tape 0 and blank work tapes 1, 2. -/
def initConfig3 (M : DetTM3) (x : List Bool) : TM3Config M :=
  have _ := M.hAlpha
  let blank : Fin M.tapeAlpha := ⟨0, by omega⟩
  { state := M.startState
    head0 := 0
    head1 := 0
    head2 := 0
    tape0 := fun pos =>
      if h0 : 0 ≤ pos then
        let idx := pos.toNat
        if h1 : idx < x.length then
          if x[idx] then ⟨2, by omega⟩ else ⟨1, by omega⟩
        else
          blank
      else
        blank
    tape1 := fun _ => blank
    tape2 := fun _ => blank }

def moveHead (h : Int) : Move -> Int
  | Move.left => h - 1
  | Move.stay => h
  | Move.right => h + 1

/-- One execution step of a deterministic 3-tape Turing machine. -/
def stepTM3 (M : DetTM3) (cfg : TM3Config M) : TM3Config M :=
  if cfg.state = M.acceptState ∨ cfg.state = M.rejectState then
    cfg
  else
    let s0 := cfg.tape0 cfg.head0
    let s1 := cfg.tape1 cfg.head1
    let s2 := cfg.tape2 cfg.head2
    let (ns, (w0, m0), (w1, m1), (w2, m2)) := M.delta cfg.state s0 s1 s2
    { state := ns
      head0 := moveHead cfg.head0 m0
      head1 := moveHead cfg.head1 m1
      head2 := moveHead cfg.head2 m2
      tape0 := fun p => if p = cfg.head0 then w0 else cfg.tape0 p
      tape1 := fun p => if p = cfg.head1 then w1 else cfg.tape1 p
      tape2 := fun p => if p = cfg.head2 then w2 else cfg.tape2 p }

/-- Run 3-tape deterministic Turing machine `M` for `t` steps. -/
def runTM3 (M : DetTM3) : Nat -> TM3Config M -> TM3Config M
  | 0, cfg => cfg
  | t + 1, cfg => runTM3 M t (stepTM3 M cfg)

/-- `M` halts on input `x` within `t` steps. -/
def DetTM3.haltsIn (M : DetTM3) (x : List Bool) (t : Nat) : Prop :=
  let finalCfg := runTM3 M t (initConfig3 M x)
  finalCfg.state = M.acceptState ∨ finalCfg.state = M.rejectState

/-- `M` accepts input `x` within `t` steps. -/
def DetTM3.acceptsIn (M : DetTM3) (x : List Bool) (t : Nat) : Prop :=
  (runTM3 M t (initConfig3 M x)).state = M.acceptState

/-- DLOGTIME-uniformity (Barrington–Immerman–Straubing direct connection language) for a
    family of layered circuits `C N` of constant depth `depth` and polynomial width
    `width N` operating on `2 * N^3`-bit inputs: every input literal references a valid
    input index `< 2 * N^3`, and a single deterministic 3-tape Turing machine decides both
    gate-type queries `(0, N, l, i, tag, arg)` (with `tag < 6`, `arg < 2 * N^3`) and
    direct wire-connection queries `(1, N, l, i, j)` in `O(log(N + 1))` steps. -/
def isDlogtimeUniform (depth : Nat) (width : Nat -> Nat)
    (C : (N : Nat) -> LayeredCircuit depth (width N)) : Prop :=
  ∃ (U : DetTM3) (cu : Nat),
    ∀ (N : Nat), 1 ≤ N ->
      let budget := cu * (Nat.log2 (N + 1) + 1)
      let inputLen := 2 * N ^ 3
      (∀ (l : Fin (depth + 1)) (i : Fin (width N)),
        (gateKindCode ((C N).gateKind l i)).2 < inputLen) ∧
      (∀ (l : Fin (depth + 1)) (i : Fin (width N)) (tag arg : Nat),
        tag < 6 -> arg < inputLen ->
        let q := encodeNatList [0, N, inputLen, l.val, i.val, tag, arg]
        U.haltsIn q budget ∧
        (U.acceptsIn q budget ↔ gateKindCode ((C N).gateKind l i) = (tag, arg))) ∧
      (∀ (l : Fin depth) (i j : Fin (width N)),
        let q := encodeNatList [1, N, inputLen, l.val, i.val, j.val]
        U.haltsIn q budget ∧
        (U.acceptsIn q budget ↔ (C N).wire l i j = true))

/-- Open Problem CS-F-CPLX-0374:
    Group Isomorphism for finite groups of order `N ≥ 1` given by Cayley tables is in
    DLOGTIME-uniform `AC^0`: there exist constants `depth`, `c`, `k` and a DLOGTIME-uniform
    family of unbounded fan-in layered circuits of depth `depth` and width
    `c * (N + 1)^k + 1` deciding isomorphism of every pair of order-`N` Cayley-table groups. -/
def OpenProblem : Prop :=
  ∃ (depth c k : Nat)
    (C : (N : Nat) -> LayeredCircuit depth (c * (N + 1) ^ k + 1)),
    isDlogtimeUniform depth (fun N => c * (N + 1) ^ k + 1) C ∧
    ∀ (N : Nat) (G1 G2 : CayleyGroup N),
      evalCircuit (C N) (encodePair G1 G2) = true ↔ areIso G1 G2

end Boundless.Curated.CS_F_CPLX_0374

