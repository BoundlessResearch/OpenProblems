import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Statistical-Computational Gap for Finding Large Independent Sets in Sparse Random r-Uniform Hypergraphs

Formalization of Conjecture 1 of Dhawan and Wang (`arXiv:2404.03842`, *SIAM J. Discrete Math.*
40(1), 2026) on the statistical-computational gap for independent sets in sparse Erdős–Rényi
`r`-uniform hypergraphs `H(n, r, p)` with average degree `d = p * Nat.choose (n - 1) (r - 1)`.

Reference quote from Section 1.5 of *The Low-Degree Hardness of Finding Large Independent Sets in
Sparse Random Hypergraphs* (`arXiv:2404.03842`, *SIAM J. Discrete Math.* 40(1), 374–419, 2026):
> "In both problems, our results indicate a statistical--computational gap of a multiplicative
> factor of $r^{1/(r-1)}$, that is, the low-degree threshold depends on $r$ for $r$-uniform
> hypergraphs."
-/

namespace DriveCurated.Batch204.TC1073

/-- Boolean-string language. -/
abbrev Language := List Bool → Prop

/-- Tape cell alphabet (`none` represents blank). -/
abbrev Cell := Option Bool

/-- One-tape deterministic Turing machine tape configuration. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Single head move and write on a one-tape Turing machine. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

/-- Transition instruction for a Turing machine with states `Fin (q + 1)`. -/
inductive Instruction (q : Nat) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- State-transition table indexed by state, scanned cell, and choice bit. -/
abbrev Table (q : Nat) :=
  Fin (q + 1) → Cell → Bool → Instruction q

/-- Bounded-fuel simulation of a Turing machine. -/
def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

/-- Initial tape holding input `x : List Bool`. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Time-bounded recognition predicate (`branching = false` for deterministic machines). -/
def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) 0 (initTape x) = true

/-- Polynomial time/length bound `c * (n + 1) ^ k`. -/
def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Deterministic polynomial-time decidable languages. -/
def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L

/-- Prefix-free pairing of two Boolean lists. -/
def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

/-- Unary prefix-free encoding of a natural number. -/
def encodeNat (k : Nat) : List Bool := List.replicate k true ++ [false]

/-- Binary representation of a natural number (LSB-first). -/
def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- Output-length language used to characterize `FP`. -/
def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

/-- Individual output-bit language used to characterize `FP`. -/
def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

/-- Polynomial output-length growth bound. -/
def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

/-- Deterministic polynomial-time computable string functions. -/
def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

/-- All `r`-element hyperedges over `n` vertices `Fin n`. -/
def allREdges (n r : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard r

/-- `S` is an independent set in the hypergraph with edge set `E` if it contains no edge. -/
def IsHyperIndep {n : ℕ} (E : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ E, ¬ (e ⊆ S)

/-- Canonical list of all strictly increasing `k`-tuples in `Fin n`. -/
def allIncTuples : ℕ → (n : ℕ) → List (List (Fin n))
  | 0, _ => [[]]
  | k + 1, n =>
      (allIncTuples k n).flatMap fun tup =>
        match tup.getLast? with
        | none => (List.finRange n).map fun v => [v]
        | some v₀ => ((List.finRange n).filter fun v => decide (v₀ < v)).map fun v => tup ++ [v]

/-- Canonical Boolean encoding of `(n, r, E)` for an `r`-uniform hypergraph on `Fin n`. -/
def encodeRHyperInst (n r : ℕ) (E : Finset (Finset (Fin n))) : List Bool :=
  pair (encodeNat n) (encodeNat r) ++
    ((allIncTuples r n).map fun tup => decide (tup.toFinset ∈ E))

/-- Decode an algorithm's output bitstring into a subset of `Fin n`. -/
def decodeVertexSubset (n : ℕ) (bits : List Bool) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun v => bits.getD v.val false = true)

/-- Probability mass of edge set `E` in the Erdős–Rényi `r`-uniform hypergraph `H(n, r, p)`. -/
noncomputable def erdosRenyiHyperProb (n r : ℕ) (p : ℝ) (E : Finset (Finset (Fin n))) : ℝ :=
  p ^ E.card * (1 - p) ^ (Nat.choose n r - E.card)

/-- Edge probability `p = d / Nat.choose (n - 1) (r - 1)` yielding expected vertex degree `d`. -/
noncomputable def edgeProb (n r d : ℕ) : ℝ :=
  (d : ℝ) / (Nat.choose (n - 1) (r - 1) : ℝ)

/-- Algorithmic threshold density `((log d) / ((r - 1) * d)) ^ (1 / (r - 1))`. -/
noncomputable def algThreshold (r d : ℕ) : ℝ :=
  (Real.log (d : ℝ) / (((r - 1 : ℕ) : ℝ) * (d : ℝ))) ^ ((1 : ℝ) / ((r - 1 : ℕ) : ℝ))

section
open Classical

/-- Success probability of randomized polynomial-time algorithm `alg` using `F` random coins
in outputting an independent set of size at least `(1 + ε) * algThreshold r d * n` on `H(n, r, p)`. -/
noncomputable def randAlgSuccessProb
    (alg : List Bool → List Bool) (F n r d : ℕ) (ε : ℝ) : ℝ :=
  ∑ E ∈ (allREdges n r).powerset,
    erdosRenyiHyperProb n r (edgeProb n r d) E *
      ∑ coins : Fin F → Bool,
        ((1 / 2 : ℝ) ^ F) *
          if (let S := decodeVertexSubset n
                (alg (pair (encodeRHyperInst n r E) ((List.finRange F).map coins)));
              IsHyperIndep E S ∧ (1 + ε) * algThreshold r d * (n : ℝ) ≤ (S.card : ℝ))
          then (1 : ℝ) else 0

end

/-- Dhawan–Wang (2024/2026) Conjecture 1: for every `ε > 0` and uniformity `r ≥ 2`, for all
sufficiently large constant expected degrees `d`, no randomized polynomial-time algorithm finds an
independent set of size `(1 + ε) * (log d / ((r - 1) * d))^(1/(r-1)) * n` with probability
`1 - δ` on `H(n, r, p)`. -/
def HypergraphIndepSetStatCompGapConjecture : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∀ (r : ℕ), 2 ≤ r →
      ∃ d₀ : ℕ, 3 ≤ d₀ ∧
        ∀ d ≥ d₀,
          ∀ (alg : List Bool → List Bool) (cR kR : ℕ), FP alg →
            ¬ (∀ δ : ℝ, 0 < δ →
              ∃ n₀ : ℕ, ∀ n ≥ n₀, r ≤ n → d ≤ Nat.choose (n - 1) (r - 1) →
                1 - δ ≤ randAlgSuccessProb alg (polyBound cR kR n) n r d ε)

theorem allREdges_card (n r : ℕ) : (allREdges n r).card = Nat.choose n r := by
  rw [allREdges, Finset.card_powersetCard, Finset.card_fin]

theorem isHyperIndep_empty {n : ℕ} (E : Finset (Finset (Fin n))) (hEmpty : ∅ ∉ E) :
    IsHyperIndep E (∅ : Finset (Fin n)) := by
  intro e he hsub
  rw [Finset.subset_empty] at hsub
  subst hsub
  exact hEmpty he

theorem isHyperIndep_subset {n : ℕ} (E : Finset (Finset (Fin n)))
    {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) (hIndep : IsHyperIndep E S₂) :
    IsHyperIndep E S₁ := by
  intro e he h1
  exact hIndep e he (Finset.Subset.trans h1 hsub)

end DriveCurated.Batch204.TC1073
