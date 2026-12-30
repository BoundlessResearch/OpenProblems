/-!
# TC1206: Pseudopolynomial-Time Stackelberg Vertex Cover on Bounded-Treewidth Non-Bipartite Graphs

Primary source:
  Dominik Scheder and Johannes Tantow,
  "Solving Stackelberg Vertex Cover on trees using split and join",
  arXiv:2607.16078v2 [cs.DS] (October 5, 2026), Section 2 ("Definitions and Tools")
  and Section 6 ("Conclusion").
  URL: https://arxiv.org/abs/2607.16078

Verbatim open quote (arXiv:2607.16078v2, `main.tex` L933):
  "Indeed, it is an open question whether there is a pseudopolymial algorithm for
   non-bipartite graphs of small treewidth."
Immediately following sentence (`main.tex` L933):
  "As the example from Figure 4 shows, a potential combination step has to be more involved,
   since the optimal revenue before the split is greater than after, in stark contrast to
   the bipartite case."

Formalization notes:
  - Self-contained formalization in core Lean 4 (no local batch imports; embeds the
    standard one-tape Turing machine complexity class `P` from `MachineModel`).
  - Re-formalized faithfully against `arXiv:2607.16078v2`, fixing three defects in Batch 237
    `Domain6_TheoryCS.lean`:
    1. `TreeDecomp` is parameterized by `adj` (`TreeDecomp adj w`) rather than universally
       quantifying over all adjacency matrices `∀ adj'`, which previously restricted instances
       to `n ≤ w + 1` and made `P` hold vacuously.
    2. `TreeDecomp` enforces the running-intersection property (`running_intersection`: for
       every vertex `v`, the bags containing `v` induce a connected nonempty subtree of the
       bag tree).
    3. Leader pricing `p : Fin n → Option QVal` supports `+∞` (`none`, unsold priceable
       vertices per Definition 1, `main.tex` L315-327) and `encodeSVCUnary` encodes vertex
       weights in unary while encoding `targetRev` in binary (`encodeNatBin`) so large
       target revenues cannot inflate input size.
-/

namespace DriveCurated.Batch237.TC1206

/-! ### Deterministic One-Tape Polynomial Time `P` -/

/-- Languages over the binary alphabet. -/
abbrev Language := List Bool → Prop

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells to the left of the head (nearest first) and from head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

/-- Halt (accept or reject) or write, change state and move. -/
inductive Instruction (q : Nat) where
  | accept | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Deterministic one-tape transition table (`choice = false`). -/
abbrev Table (q : Nat) := Fin (q + 1) → Cell → Bool → Instruction q

/-- Run with fuel `fuel`. -/
def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

/-- Initial tape holding the input bits. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Deterministic time recognition within `T |x|` steps. -/
def TimeRecognizedDet (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ run m (fun _ => false) (T x.length) 0 (initTape x) = true

/-- Polynomial bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Complexity class `P`. -/
def P (L : Language) : Prop := ∃ c k, TimeRecognizedDet (polyBound c k) L

/-- Prefix-free pairing `1^|x| 0 x y`. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary prefix-free encoding `1^k 0`. -/
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

/-- Little-endian binary encoding of a natural number, wrapped in `encodeNat` length prefix. -/
def binaryBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | fuel + 1, n =>
      if n = 0 then [] else decide (n % 2 = 1) :: binaryBitsAux fuel (n / 2)

def encodeNatBin (k : Nat) : List Bool :=
  let bits := if k = 0 then [false] else binaryBitsAux (k + 1) k
  pair bits []

/-! ### Exact Rational Arithmetic -/

/-- Exact rational number `num / den` with positive denominator `den > 0`. -/
structure QVal where
  num : Int
  den : Nat
  den_pos : den > 0

def QVal.zero : QVal := ⟨0, 1, by omega⟩
def QVal.ofNat (n : Nat) : QVal := ⟨(n : Int), 1, by omega⟩

def QVal.add (a b : QVal) : QVal :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

def QVal.le (a b : QVal) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def qFinSum : {S : Nat} → (Fin S → QVal) → QVal
  | 0, _ => QVal.zero
  | S + 1, f =>
      QVal.add (f ⟨0, by omega⟩) (qFinSum (fun (i : Fin S) => f ⟨i.val + 1, by omega⟩))

/-! ### Stackelberg Vertex Cover and Tree Decomposition -/

/-- Stackelberg Vertex Cover (SVC) instance on `n` vertices:
undirected simple graph `adj`, partition into priceable vertices (`isPriceable v = true`)
and fixed vertices (`isPriceable v = false`) with nonnegative integer weights `weight`,
and a nonnegative rational target revenue `targetRev`. -/
structure SVCInstance (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false
  isPriceable : Fin n → Bool
  weight : Fin n → Nat
  targetRev : QVal
  targetRev_nonneg : QVal.le QVal.zero targetRev

/-- Tree decomposition of width `≤ w` for a fixed graph `adj` on `n` vertices:
a rooted bag tree (`parent_lt` enforces acyclicity) where every bag has size `≤ w + 1`,
every vertex appears in some bag, every edge of `adj` is covered by some bag, and for
every vertex `v` the set `{b | inBag b v = true}` forms a connected nonempty subtree
(running-intersection property). -/
structure TreeDecomp {n : Nat} (adj : Fin n → Fin n → Bool) (w : Nat) where
  numBags : Nat
  numBags_pos : numBags ≥ 1
  parent : Fin numBags → Option (Fin numBags)
  parent_lt : ∀ i p, parent i = some p → p.val < i.val
  inBag : Fin numBags → Fin n → Bool
  bag_size : ∀ b : Fin numBags, (List.finRange n).countP (fun v => inBag b v) ≤ w + 1
  vertex_covered : ∀ v : Fin n, ∃ b : Fin numBags, inBag b v = true
  edge_covered : ∀ u v : Fin n, adj u v = true →
    ∃ b : Fin numBags, inBag b u = true ∧ inBag b v = true
  running_intersection : ∀ v : Fin n, ∃ r : Fin numBags,
    inBag r v = true ∧
    ∀ b : Fin numBags, b ≠ r → inBag b v = true →
      ∃ p : Fin numBags, parent b = some p ∧ inBag p v = true

/-- A vertex subset `X : Fin n → Bool` is a vertex cover of `I`. -/
def SVCInstance.IsVertexCover {n : Nat} (I : SVCInstance n) (X : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, I.adj u v = true → X u = true ∨ X v = true

/-- True when vertex cover `X` picks a priceable vertex priced at `+∞` (`none`). -/
def SVCInstance.usesInfinity {n : Nat} (I : SVCInstance n) (p : Fin n → Option QVal)
    (X : Fin n → Bool) : Bool :=
  (List.finRange n).any (fun v => X v && I.isPriceable v && (p v).isNone)

/-- Finite part of follower cost `(w + p)(X)` under leader pricing `p : Fin n → Option QVal`
(valid whenever `usesInfinity I p X = false`). -/
def SVCInstance.finiteFollowerCost {n : Nat} (I : SVCInstance n) (p : Fin n → Option QVal)
    (X : Fin n → Bool) : QVal :=
  qFinSum (fun v =>
    if X v = true then
      if I.isPriceable v = true then (p v).getD QVal.zero else QVal.ofNat (I.weight v)
    else QVal.zero)

/-- Leader revenue `∑_{u ∈ P : p(u) < ∞} p(u)` (Definition 1, `main.tex` L315-327). -/
def SVCInstance.leaderRev {n : Nat} (I : SVCInstance n) (p : Fin n → Option QVal)
    (X : Fin n → Bool) : QVal :=
  qFinSum (fun v =>
    if X v = true ∧ I.isPriceable v = true then (p v).getD QVal.zero else QVal.zero)

/-- Optimistic Stackelberg Vertex Cover feasibility (Definition 1, `main.tex` L315-332):
there exist a pricing scheme `p : P → ℚ≥0 ∪ {∞}` and a minimum-weight vertex cover `X`
under `w + p` buying every finitely priced vertex in `P` and yielding revenue `≥ targetRev`. -/
def SVCInstance.HasRevenue {n : Nat} (I : SVCInstance n) : Prop :=
  ∃ (p : Fin n → Option QVal) (X : Fin n → Bool),
    (∀ v q, p v = some q → QVal.le QVal.zero q) ∧
    I.IsVertexCover X ∧
    I.usesInfinity p X = false ∧
    (∀ v, I.isPriceable v = true → (p v).isSome → X v = true) ∧
    (∀ X' : Fin n → Bool, I.IsVertexCover X' →
      I.usesInfinity p X' = false →
      QVal.le (I.finiteFollowerCost p X) (I.finiteFollowerCost p X')) ∧
    QVal.le I.targetRev (I.leaderRev p X)

/-- Unary-weight encoding of an SVC instance (`weight` in unary, `targetRev` in binary)
so deterministic polynomial time in `|encodeSVCUnary I|` is pseudopolynomial in `(n, ∑ w)`. -/
def encodeSVCUnary {n : Nat} (I : SVCInstance n) : List Bool :=
  let adjBits := (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => I.adj u v))
  let pBits := (List.finRange n).map (fun v => I.isPriceable v)
  let wBits := (List.finRange n).flatMap (fun v => encodeNat (I.weight v))
  let tBits := pair (encodeNatBin I.targetRev.num.natAbs) (encodeNatBin I.targetRev.den)
  pair (encodeNat n) (pair adjBits (pair pBits (pair wBits tBits)))

/-- Decision language of bounded-treewidth SVC instances (possibly non-bipartite)
admitting revenue at least `targetRev` under unary weight encoding. -/
def SVCTreewidthLang (w : Nat) : Language :=
  fun x => ∃ (n : Nat) (I : SVCInstance n),
    Nonempty (TreeDecomp I.adj w) ∧ x = encodeSVCUnary I ∧ I.HasRevenue

/-- TC1206 Open Question (Scheder and Tantow, `arXiv:2607.16078v2`, Section 6):
For every fixed treewidth bound `w ≥ 2`, do Stackelberg Vertex Cover instances on graphs
(not necessarily bipartite) of treewidth `≤ w` have a pseudopolynomial-time algorithm? -/
def StackelbergVCBoundedTreewidthPseudopoly : Prop :=
  ∀ w : Nat, w ≥ 2 → P (SVCTreewidthLang w)

/-- Sanity witness 1: a 2-vertex edge with fixed vertex `0` of weight `2` and priceable
vertex `1` has feasible revenue `2` (pricing `1` at `some 2`, buying `X = {1}`). -/
theorem tc1206_sanity_witness :
    ∃ (I : SVCInstance 2), I.HasRevenue := by
  let I : SVCInstance 2 :=
    ⟨fun u v => decide (u ≠ v),
     fun u v => by cases u with | mk uv uh => cases v with | mk vv vh =>
       simp only [decide_eq_decide]; omega,
     fun u => by simp,
     fun v => decide (v.val = 1),
     fun v => if v.val = 0 then 2 else 0,
     QVal.ofNat 2,
     by simp [QVal.ofNat, QVal.le, QVal.zero]⟩
  let p : Fin 2 → Option QVal := fun v => if v.val = 1 then some (QVal.ofNat 2) else none
  let X : Fin 2 → Bool := fun v => decide (v.val = 1)
  refine ⟨I, p, X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v q hv
    cases v with | mk vv vh =>
      have hv01 : vv = 0 ∨ vv = 1 := by omega
      rcases hv01 with rfl | rfl
      · simp [p] at hv
      · simp [p] at hv; subst hv; simp [QVal.ofNat, QVal.le, QVal.zero]
  · intro u v huv
    cases u with | mk uv uh => cases v with | mk vv vh =>
      simp only [I, decide_eq_true_eq, ne_eq, Fin.mk.injEq] at huv
      simp only [X, decide_eq_true_eq]
      omega
  · rfl
  · intro v hp hs
    cases v with | mk vv vh =>
      have hv01 : vv = 0 ∨ vv = 1 := by omega
      rcases hv01 with rfl | rfl
      · simp [I] at hp
      · simp [X]
  · intro X' hX' _
    have hcov : X' 0 = true ∨ X' 1 = true := hX' 0 1 (by decide)
    cases h0 : X' 0 <;> cases h1 : X' 1
    · simp [h0, h1] at hcov
    · simp [SVCInstance.finiteFollowerCost, I, p, X, qFinSum, h0, h1, Option.getD,
            QVal.add, QVal.ofNat, QVal.zero, QVal.le]
    · simp [SVCInstance.finiteFollowerCost, I, p, X, qFinSum, h0, h1, Option.getD,
            QVal.add, QVal.ofNat, QVal.zero, QVal.le]
    · simp [SVCInstance.finiteFollowerCost, I, p, X, qFinSum, h0, h1, Option.getD,
            QVal.add, QVal.ofNat, QVal.zero, QVal.le]
  · simp [SVCInstance.leaderRev, I, p, X, qFinSum, Option.getD,
          QVal.add, QVal.ofNat, QVal.zero, QVal.le]

/-- Sanity witness 2: non-bipartite `K_3` admits a valid width-2 `TreeDecomp`. -/
theorem tc1206_tree_decomp_k3_witness :
    Nonempty (TreeDecomp (fun u v : Fin 3 => decide (u ≠ v)) 2) := by
  refine ⟨⟨1, by omega, fun _ => none, (fun _ _ h => by cases h),
           fun _ _ => true, ?_, ?_, ?_, ?_⟩⟩
  · intro b
    simp [List.finRange]
  · intro v
    exact ⟨⟨0, by omega⟩, rfl⟩
  · intro u v _
    exact ⟨⟨0, by omega⟩, rfl, rfl⟩
  · intro v
    refine ⟨⟨0, by omega⟩, rfl, fun b hb _ => ?_⟩
    exfalso
    apply hb
    cases b with | mk bv bh =>
      have : bv = 0 := by omega
      subst this
      rfl

end DriveCurated.Batch237.TC1206
