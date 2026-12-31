/-!
# TC1221 — Completeness of Nested k-Cut Equivalence for the Equality-Counting Hierarchy

Primary source:
  Sebastian Ben Daniel (2026),
  "Causal distance: comparing randomized computations that must be matched in time",
  arXiv:2612.12703v1 [cs.CC] (December 2026),
  Section 3.3-3.4, Section 5.4, and Section 7 ("Open problems"), Conjecture 7.1 (`conj:cuts`).

Verbatim quote (`causal_distance_overview.tex` L655-657):
  "Conjecture 7.1. For circuits, equivalence under a nested family of k cuts is
   E_k-complete under polynomial-time many-one reductions."
Immediately following sentences (`causal_distance_overview.tex` L659):
  "The levels are those of Section 3.4, defined by iterating C_=P, not PP. For k=1 the
   conjecture says that single-cut equivalence, the subtree-weight case of Problem 7.2, is
   C_=P-complete; by Theorem 5.4(c) this requires a non-relativizing proof. We state it to
   make the target precise; nothing in this paper depends on it."

Formalization notes:
  - Zero-import core Lean 4 `v4.36.0` formalization.
  - Boolean circuits `Circuit` are indexed DAGs over `{and, or, not, const}` with acyclicity
    enforced via `Circuit.isWellFormed`.
  - Nested `k`-cut equivalence (`k ≥ 1`) for `0 < c_1 < ... < c_k < N` follows Section 3.3
    (`causal_distance_overview.tex` L320) recursively via injective prefix-extension maps on
    `Fin (2^d)`, terminating at equality of accepting-suffix counts `countCircuitOnes`.
    (`k ≥ 1` is required since 0-cut equivalence is `C_=P`-complete, not `E_0 = P`-complete.)
  - The equality-counting hierarchy is defined exactly per Section 3.4 (`L334`):
    `E_0 = P` and `E_{k+1} = C_=P^{E_k}`, using single-tape polynomial-time oracle counting
    machines that pay 1 step per query bit pushed and per oracle invocation.
  - Sanity witnesses verify 1-cut equivalence of `x_0` and `¬x_0` and non-equivalence of
    `x_0` and `x_0 ∧ x_1`.
-/

namespace DriveCurated.Batch241.TC1221

/-- Language of binary strings. -/
abbrev Language := List Bool → Prop

/-- Extract bit `i` (LSB-first) of natural number `n`. -/
def natToBit (n i : Nat) : Bool :=
  (n / 2 ^ i) % 2 == 1

/-- Sum Boolean evaluations `f j` over `0 ≤ j < n`. -/
def countAcceptsFrom (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => (if f n then 1 else 0) + countAcceptsFrom f n

/-- Boolean circuit gate reading wires strictly preceding the current gate index. -/
inductive Gate where
  | and (a b : Nat)
  | or (a b : Nat)
  | not (a : Nat)
  | const (b : Bool)
  deriving DecidableEq, Repr

/-- Acyclic Boolean circuit with `numInputs` input wires, `gates`, and output wire `out`. -/
structure Circuit where
  numInputs : Nat
  gates : List Gate
  out : Nat
  deriving DecidableEq, Repr

/-- Gate inputs stay strictly below `bound`. -/
def Gate.bounded (bound : Nat) : Gate → Bool
  | .and a b => a < bound && b < bound
  | .or a b => a < bound && b < bound
  | .not a => a < bound
  | .const _ => true

/-- Every gate only reads input wires or previously defined gates. -/
def gatesWellFormed : Nat → List Gate → Bool
  | _, [] => true
  | bound, g :: gs => g.bounded bound && gatesWellFormed (bound + 1) gs

/-- Well-formed acyclic circuit check (`out` is a valid wire). -/
def Circuit.isWellFormed (c : Circuit) : Bool :=
  gatesWellFormed c.numInputs c.gates && c.out < c.numInputs + c.gates.length

/-- Sequential evaluation of gates extending wire assignment `init : Nat → Bool`. -/
def evalGates (init : Nat → Bool) (base : Nat) : List Gate → (Nat → Bool)
  | [] => init
  | g :: gs =>
    let val : Bool :=
      match g with
      | .and i j => init i && init j
      | .or i j => init i || init j
      | .not i => !(init i)
      | .const b => b
    let next : Nat → Bool := fun k => if k == base then val else init k
    evalGates next (base + 1) gs

/-- Output bit of Boolean circuit `c` on input assignment `x : Nat → Bool`. -/
def evalCircuit (c : Circuit) (x : Nat → Bool) : Bool :=
  let init : Nat → Bool := fun k => if k < c.numInputs then x k else false
  (evalGates init c.numInputs c.gates) c.out

/-- Extend a length-`a` prefix `p : Nat → Bool` by the binary block `u` starting at offset `a`. -/
def extendPrefix (p : Nat → Bool) (a u : Nat) : Nat → Bool :=
  fun i => if i < a then p i else natToBit u (i - a)

/-- Number of accepting suffixes of length `c.numInputs - a` extending prefix `p`. -/
def countCircuitOnes (c : Circuit) (a : Nat) (p : Nat → Bool) : Nat :=
  countAcceptsFrom (fun s => evalCircuit c (extendPrefix p a s)) (2 ^ (c.numInputs - a))

/-- Strictly increasing cut list `prev < c_1 < ... < c_k < n`. -/
def validCutsFrom (n prev : Nat) : List Nat → Bool
  | [] => true
  | c :: cs => prev < c && c < n && validCutsFrom n c cs

/-- Recursive `C`-type equivalence (`causal_distance_overview.tex` §3.3, L320) for two
`N`-input Boolean circuits over nested cut sequence `cuts` from prefix length `a`. -/
def CutEq (N : Nat) (c1 c2 : Circuit) : List Nat → Nat → (Nat → Bool) → (Nat → Bool) → Prop
  | [], a, p1, p2 => countCircuitOnes c1 a p1 = countCircuitOnes c2 a p2
  | cut :: rest, a, p1, p2 =>
    let d := cut - a
    ∃ σ : Fin (2 ^ d) → Fin (2 ^ d),
      (∀ u v : Fin (2 ^ d), σ u = σ v → u = v) ∧
      ∀ u : Fin (2 ^ d),
        CutEq N c1 c2 rest cut (extendPrefix p1 a u.val) (extendPrefix p2 a (σ u).val)

/-- Self-delimiting pairing for injective binary encodings. -/
def pairBits (a b : List Bool) : List Bool :=
  a.flatMap (fun bit => [true, bit]) ++ [false] ++ b

/-- Helper binary encoder for positive natural numbers with structural fuel. -/
def encodeNatAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (n % 2 == 1) :: encodeNatAux fuel (n / 2)

/-- Standard binary encoding of `n : Nat`. -/
def encodeNatBin : Nat → List Bool
  | 0 => [false]
  | n + 1 => encodeNatAux (n + 2) (n + 1)

/-- Binary encoding of a gate. -/
def encodeGate : Gate → List Bool
  | .and a b => [false, false] ++ pairBits (encodeNatBin a) (encodeNatBin b)
  | .or a b => [false, true] ++ pairBits (encodeNatBin a) (encodeNatBin b)
  | .not a => [true, false] ++ encodeNatBin a
  | .const b => [true, true, b]

/-- Binary encoding of a list of gates. -/
def encodeGates : List Gate → List Bool
  | [] => [false]
  | g :: gs => true :: pairBits (encodeGate g) (encodeGates gs)

/-- Binary encoding of a Boolean circuit. -/
def encodeCircuit (c : Circuit) : List Bool :=
  pairBits (encodeNatBin c.numInputs) (pairBits (encodeGates c.gates) (encodeNatBin c.out))

/-- Binary encoding of a cut list. -/
def encodeCuts : List Nat → List Bool
  | [] => [false]
  | c :: cs => true :: pairBits (encodeNatBin c) (encodeCuts cs)

/-- Full binary encoding of an instance `(c1, c2, cuts)`. -/
def encodeNestedCutInstance (c1 c2 : Circuit) (cuts : List Nat) : List Bool :=
  pairBits (encodeCircuit c1) (pairBits (encodeCircuit c2) (encodeCuts cuts))

/-- Decision language of nested `k`-cut equivalence (`k ≥ 1`) for well-formed circuits. -/
def NestedCutEquivLang (k : Nat) : Language :=
  fun x =>
    ∃ (c1 c2 : Circuit) (cuts : List Nat),
      c1.isWellFormed = true ∧
      c2.isWellFormed = true ∧
      c1.numInputs = c2.numInputs ∧
      cuts.length = k ∧
      validCutsFrom c1.numInputs 0 cuts = true ∧
      x = encodeNestedCutInstance c1 c2 cuts ∧
      CutEq c1.numInputs c1 c2 cuts 0 (fun _ => false) (fun _ => false)

/-- Tape cell (`none` represents blank). -/
abbrev Cell := Option Bool

/-- Tape head movement direction. -/
inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

/-- Bidirectional unbounded tape around the active head cell. -/
structure Tape where
  left : List Cell
  head : Cell
  right : List Cell
  deriving DecidableEq, Repr

/-- Initialize tape with binary string `x` starting under the head. -/
def Tape.init : List Bool → Tape
  | [] => { left := [], head := none, right := [] }
  | b :: bs => { left := [], head := some b, right := bs.map some }

/-- Move tape head after writing cell `wr`. -/
def Tape.move (t : Tape) (wr : Cell) : Dir → Tape
  | .stay => { t with head := wr }
  | .left =>
    match t.left with
    | [] => { left := [], head := none, right := wr :: t.right }
    | c :: cs => { left := cs, head := c, right := wr :: t.right }
  | .right =>
    match t.right with
    | [] => { left := wr :: t.left, head := none, right := [] }
    | c :: cs => { left := wr :: t.left, head := c, right := cs }

/-- Read contiguous non-blank bits from `t.head` rightward. -/
def readCells : List Cell → List Bool
  | [] => []
  | none :: _ => []
  | some b :: cs => b :: readCells cs

/-- Output string extracted from tape `t`. -/
def Tape.readOutput (t : Tape) : List Bool :=
  readCells (t.head :: t.right)

/-- Deterministic single-tape Turing machine action over finite state space `Fin (q + 1)`. -/
inductive DetAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir)
  | halt (acc : Bool)
  deriving DecidableEq, Repr

/-- Deterministic single-tape Turing machine with `q + 1` states. -/
structure DetTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetAction q

/-- Run deterministic TM `M` for at most `steps` steps and return Boolean verdict. -/
def runDet {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : Bool :=
    match k with
    | 0 => false
    | k' + 1 =>
      match M.step st t.head with
      | .halt acc => acc
      | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

/-- Run deterministic TM `M` as a string transducer for at most `steps` steps. -/
def runDetTape {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : List Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : List Bool :=
    match k with
    | 0 => []
    | k' + 1 =>
      match M.step st t.head with
      | .halt _ => t.readOutput
      | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

/-- Class `P` of languages decidable in deterministic polynomial time. -/
def InP (L : Language) : Prop :=
  ∃ (q : Nat) (M : DetTM q) (c d : Nat),
    ∀ x : List Bool, L x ↔ runDet M x (c * (x.length + 1) ^ d + 1) = true

/-- Polynomial-time many-one (Karp) reduction from `L1` to `L2`. -/
def KarpReduces (L1 L2 : Language) : Prop :=
  ∃ (q : Nat) (M : DetTM q) (c d : Nat),
    ∀ x : List Bool, L1 x ↔ L2 (runDetTape M x (c * (x.length + 1) ^ d + 1))

/-- Oracle counting Turing machine action over finite state space `Fin (q + 1)`
(query bits are pushed one per step). -/
inductive OracleAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir)
  | pushQ (next : Fin (q + 1)) (qb : Bool)
  | query (sTrue sFalse : Fin (q + 1))
  | halt (acc : Bool)
  deriving DecidableEq, Repr

/-- Nondeterministic oracle Turing machine with `q + 1` states reading `(state, head, witnessBit)`. -/
structure OracleTM (q : Nat) where
  step : Fin (q + 1) → Cell → Bool → OracleAction q

/-- Run oracle counting TM `M` with oracle `oracle` on `x` and `steps`-bit `witness`. -/
def runOracle {q : Nat} (oracle : List Bool → Bool) (M : OracleTM q) (x : List Bool)
    (steps witness : Nat) : Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) (qry : List Bool) (idx : Nat) : Bool :=
    match k with
    | 0 => false
    | k' + 1 =>
      let wb := natToBit witness idx
      match M.step st t.head wb with
      | .halt acc => acc
      | .step next wr d => loop k' next (t.move wr d) qry (idx + 1)
      | .pushQ next qb => loop k' next t (qb :: qry) (idx + 1)
      | .query sT sF =>
        loop k' (if oracle qry.reverse then sT else sF) t [] (idx + 1)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x) [] 0

/-- Exact-counting class `C_=P^A`: accepting and rejecting paths balance (`2 * #accept = 2^steps`). -/
def InCeqPO (A L : Language) : Prop :=
  ∃ (oracle : List Bool → Bool),
    (∀ qry : List Bool, oracle qry = true ↔ A qry) ∧
    ∃ (q : Nat) (M : OracleTM q) (c d : Nat),
      ∀ x : List Bool,
        let steps := c * (x.length + 1) ^ d + 1
        (L x ↔ 2 * countAcceptsFrom (fun w => runOracle oracle M x steps w) (2 ^ steps) = 2 ^ steps)

/-- Equality-counting hierarchy (`causal_distance_overview.tex` §3.4, L334):
`E_0 = P`, `E_{k+1} = C_=P^{E_k}`. -/
def InEk : Nat → Language → Prop
  | 0, L => InP L
  | k + 1, L => ∃ A : Language, InEk k A ∧ InCeqPO A L

/--
**TC1221 (Daniel, `arXiv:2612.12703v1`, Section 7, Conjecture 7.1):**
For every `k ≥ 1`, nested `k`-cut equivalence of Boolean circuits is `E_k`-complete
under polynomial-time many-one reductions.
-/
def NestedCutEquivEkComplete : Prop :=
  ∀ k : Nat, 1 ≤ k →
    InEk k (NestedCutEquivLang k) ∧
    ∀ L : Language, InEk k L → KarpReduces L (NestedCutEquivLang k)

private def cId0 : Circuit := ⟨2, [], 0⟩
private def cNot0 : Circuit := ⟨2, [.not 0], 2⟩
private def cAnd : Circuit := ⟨2, [.and 0 1], 2⟩

/-- Sanity check: `cId0`, `cNot0`, and `cAnd` are well-formed; `cId0` (`x_0`) and
`cNot0` (`¬x_0`) are 1-cut equivalent at cut `[1]`, whereas `cId0` and `cAnd` (`x_0 ∧ x_1`)
are not 1-cut equivalent at `[1]`. -/
theorem tc1221_sanity_witness :
    cId0.isWellFormed = true ∧
    cNot0.isWellFormed = true ∧
    cAnd.isWellFormed = true ∧
    validCutsFrom 2 0 [1] = true ∧
    CutEq 2 cId0 cNot0 [1] 0 (fun _ => false) (fun _ => false) ∧
    ¬ CutEq 2 cId0 cAnd [1] 0 (fun _ => false) (fun _ => false) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · refine ⟨fun u => ⟨1 - u.val, by have := u.isLt; omega⟩, ?_, ?_⟩
    · intro u v huv
      rcases u with ⟨uv, hu⟩
      rcases v with ⟨vv, hv⟩
      simp only [Fin.mk.injEq] at huv ⊢
      omega
    · intro u
      rcases u with ⟨uv, hu⟩
      have h01 : uv = 0 ∨ uv = 1 := by omega
      rcases h01 with rfl | rfl <;>
        · dsimp [CutEq]
          decide
  · rintro ⟨σ, _, hEq⟩
    have hu := hEq ⟨1, by omega⟩
    rcases hσ : σ ⟨1, by omega⟩ with ⟨v, hv⟩
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl
    · rw [hσ] at hu
      dsimp [CutEq] at hu
      exact absurd hu (by decide)
    · rw [hσ] at hu
      dsimp [CutEq] at hu
      exact absurd hu (by decide)

end DriveCurated.Batch241.TC1221
