import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# TC1212 — Randomized Communication Complexity Lower Bound for XOR Compositions of Dual Subspace Designs

Source: Arkadev Chattopadhyay, Ankit Garg, and Suhail Sherif (2020),
"Towards Stronger Counterexamples to the Log-Approximate-Rank Conjecture"
(arXiv:2009.02717v1), Abstract & Section 6 ("Open Problems").

Verbatim quote (Abstract):
  "We leave open the problem of proving a randomized communication complexity lower bound
  for XOR compositions of our examples."
-/

namespace DriveCurated.Batch238.TC1212

/-- All-zero vector in `𝔽_2^n`. -/
def zeroVec (n : Nat) : Fin n → Bool := fun _ => false

/-- Componentwise XOR in `𝔽_2^n`. -/
def xorVec {n : Nat} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (y i)

/-- Linear combination in `𝔽_2^n` of a basis indexed by `Fin d`. -/
def xorCombo {n : Nat} : (d : Nat) → (Fin d → (Fin n → Bool)) → (Fin d → Bool) → (Fin n → Bool)
  | 0, _, _ => zeroVec n
  | _ + 1, basis, mask =>
      let rest := xorCombo _ (fun j => basis j.succ) (fun j => mask j.succ)
      if mask 0 then xorVec (basis 0) rest else rest

/-- A `dim`-dimensional linear subspace of `𝔽_2^n` equipped with a decidable membership predicate
and an explicit linearly independent basis spanning it. -/
structure F2Subspace (n : Nat) where
  dim : Nat
  mem : (Fin n → Bool) → Bool
  basis : Fin dim → (Fin n → Bool)
  basis_indep : ∀ mask : Fin dim → Bool,
    xorCombo dim basis mask = zeroVec n → ∀ j, mask j = false
  mem_of_combo : ∀ mask : Fin dim → Bool, mem (xorCombo dim basis mask) = true
  combo_of_mem : ∀ v : Fin n → Bool, mem v = true → ∃ mask : Fin dim → Bool,
    xorCombo dim basis mask = v

/-- Indicator function `1_{⋃ V_i}` of a family of subspaces `V : Fin m → F2Subspace n`. -/
def unionSubspaceIndicator {m n : Nat} (V : Fin m → F2Subspace n) (x : Fin n → Bool) : Bool :=
  (List.finRange m).any fun i => (V i).mem x

/-- An affine subspace `shift ⊕ U` in `𝔽_2^n` is disjoint from subspace `V` iff no point in
`shift ⊕ U` lies in `V`. -/
def DisjointAffine {n : Nat} (shift : Fin n → Bool) (U V : F2Subspace n) : Prop :=
  ∀ mask : Fin U.dim → Bool, V.mem (xorVec shift (xorCombo U.dim U.basis mask)) = false

/-- `V` is an `(s, A)`-dual subspace design in `𝔽_2^n` iff for every linear subspace `U` of
codimension at most `s` (`dim ≥ n - s`), at most `A` subspaces `V_i` fail to be independent
from `U` (equivalently, fail to intersect some coset `shift ⊕ U`, matching `clm:subspace_design_ind`). -/
def IsDualSubspaceDesign {m n : Nat} (V : Fin m → F2Subspace n) (s A : Nat) : Prop :=
  ∀ U : F2Subspace n,
    n - s ≤ U.dim →
    ((List.finRange m).filter (fun i =>
      @decide (∃ shift : Fin n → Bool, DisjointAffine shift U (V i)) (Classical.propDecidable _))).length ≤ A

/-- Every pair of distinct subspaces in `V` intersects only at `0`. -/
def PairwiseTrivialInter {m n : Nat} (V : Fin m → F2Subspace n) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ v, (V i).mem v = true → (V j).mem v = true → v = zeroVec n

/-- Deterministic two-party communication protocol tree over inputs in `𝔽_2^n × 𝔽_2^n`. -/
inductive CommProtocol (n : Nat) where
  | leaf (out : Bool) : CommProtocol n
  | alice (bit : (Fin n → Bool) → Bool) (onFalse onTrue : CommProtocol n) : CommProtocol n
  | bob (bit : (Fin n → Bool) → Bool) (onFalse onTrue : CommProtocol n) : CommProtocol n

/-- Maximum number of bits communicated (tree height). -/
def CommProtocol.depth {n : Nat} : CommProtocol n → Nat
  | .leaf _ => 0
  | .alice _ l r => max l.depth r.depth + 1
  | .bob _ l r => max l.depth r.depth + 1

/-- Output of a deterministic protocol on `(x, y)`. -/
def CommProtocol.eval {n : Nat} (P : CommProtocol n) (x y : Fin n → Bool) : Bool :=
  match P with
  | .leaf b => b
  | .alice f l r => if f x then r.eval x y else l.eval x y
  | .bob g l r => if g y then r.eval x y else l.eval x y

/-- Sum of weights of a protocol distribution. -/
def sumWeights {n : Nat} : List (ℚ × CommProtocol n) → ℚ
  | [] => 0
  | (w, _) :: rest => w + sumWeights rest

/-- Maximum tree depth over a finite protocol distribution. -/
def maxDepth {n : Nat} : List (ℚ × CommProtocol n) → Nat
  | [] => 0
  | (_, P) :: rest => max P.depth (maxDepth rest)

/-- Public-coin randomized communication protocol as a finite distribution of deterministic trees. -/
structure RandCommProtocol (n : Nat) where
  dist : List (ℚ × CommProtocol n)
  nonneg : ∀ p ∈ dist, 0 ≤ p.1
  sum_one : sumWeights dist = 1

/-- Worst-case communication cost (number of bits) of a randomized protocol. -/
def RandCommProtocol.cost {n : Nat} (R : RandCommProtocol n) : Nat :=
  maxDepth R.dist

/-- Probability weight with which `R` outputs `F x y` on input `(x, y)`. -/
def correctWeight {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (x y : Fin n → Bool) : List (ℚ × CommProtocol n) → ℚ
  | [] => 0
  | (w, P) :: rest => (if P.eval x y == F x y then w else 0) + correctWeight F x y rest

/-- `R` computes `F` with worst-case error at most `err`. -/
def ComputesWithError {n : Nat} (R : RandCommProtocol n)
    (F : (Fin n → Bool) → (Fin n → Bool) → Bool) (err : ℚ) : Prop :=
  ∀ x y : Fin n → Bool, 1 - err ≤ correctWeight F x y R.dist

/--
**Chattopadhyay–Garg–Sherif Open Problem (`arXiv:2009.02717v1`, Abstract & Sec. 6):**
Do XOR compositions `f ∘ XOR` (`(x, y) ↦ f(x ⊕ y)`) of the Chattopadhyay–Garg–Sherif
union-of-subspaces examples `f = 1_{⋃_{i=1}^{100n} V_i}` (where `V_1, ..., V_{100n}` are
`(n/5, 10n)`-dual subspace designs of dimension `2n/5` with pairwise trivial intersections)
have linear (`Ω(n)`) `(1/10)`-error randomized communication complexity?
-/
def XORCubicSparsityLinearRandCC : Prop :=
  ∃ (cNum cDen n0 : Nat), 1 ≤ cNum ∧ 1 ≤ cDen ∧
    ∀ n : Nat, n0 ≤ n →
      ∀ V : Fin (100 * n) → F2Subspace n,
        (∀ i, (V i).dim = 2 * n / 5) →
        IsDualSubspaceDesign V (n / 5) (10 * n) →
        PairwiseTrivialInter V →
        let f : (Fin n → Bool) → Bool := unionSubspaceIndicator V
        let F : (Fin n → Bool) → (Fin n → Bool) → Bool := fun x y => f (xorVec x y)
        ∀ R : RandCommProtocol n,
          ComputesWithError R F (1 / 10) →
          cNum * n ≤ cDen * R.cost

private theorem depth_zero_dist_bound (F : (Fin 1 → Bool) → (Fin 1 → Bool) → Bool)
    (z0 z1 : Fin 1 → Bool) (hz0 : F z0 z0 = true) (hz1 : F z0 z1 = false) :
    ∀ dist : List (ℚ × CommProtocol 1),
      (∀ p ∈ dist, 0 ≤ p.1 ∧ p.2.depth = 0) →
      correctWeight F z0 z0 dist + correctWeight F z0 z1 dist ≤ sumWeights dist := by
  intro dist hdist
  induction dist with
  | nil => simp [correctWeight, sumWeights]
  | cons p rest ih =>
      rcases p with ⟨w, P⟩
      have hp := hdist (w, P) (List.mem_cons.mpr (Or.inl rfl))
      have hrest : ∀ q ∈ rest, 0 ≤ q.1 ∧ q.2.depth = 0 :=
        fun q hq => hdist q (List.mem_cons_of_mem _ hq)
      have hih := ih hrest
      have hw0 : 0 ≤ w := hp.1
      have hdep : P.depth = 0 := hp.2
      cases P with
      | leaf b =>
          simp only [correctWeight, CommProtocol.eval, sumWeights, hz0, hz1]
          cases b <;> simp <;> linarith
      | alice f l r =>
          simp [CommProtocol.depth] at hdep
      | bob g l r =>
          simp [CommProtocol.depth] at hdep

private theorem maxDepth_zero_all {n : Nat} :
    ∀ dist : List (ℚ × CommProtocol n),
      maxDepth dist = 0 → ∀ p ∈ dist, p.2.depth = 0 := by
  intro dist hmax p hp
  induction dist with
  | nil => simp at hp
  | cons q rest ih =>
      simp only [maxDepth] at hmax
      have hq : q.2.depth = 0 := by omega
      have hrest : maxDepth rest = 0 := by omega
      rw [List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact hq
      · exact ih hrest hmem

private def zeroSubspace1 : F2Subspace 1 where
  dim := 0
  mem x := !(x 0)
  basis i := False.elim (Nat.not_lt_zero i.val i.isLt)
  basis_indep _ _ j := False.elim (Nat.not_lt_zero j.val j.isLt)
  mem_of_combo _ := rfl
  combo_of_mem v hv := by
    refine ⟨fun i => False.elim (Nat.not_lt_zero i.val i.isLt), ?_⟩
    funext i
    have hi : i = 0 := by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => rfl
      | _ + 1 => exfalso; omega
    subst hi
    dsimp [xorCombo, zeroVec]
    cases h : v 0
    · rfl
    · simp [h] at hv

/-- Sanity check: for `n = 1` and `V = {0}`, computing `1_V(x ⊕ y)` (`x = y`) to error
`≤ 1/10` requires at least `1` bit of randomized communication. -/
theorem tc1212_sanity_witness :
    let F : (Fin 1 → Bool) → (Fin 1 → Bool) → Bool := fun x y => zeroSubspace1.mem (xorVec x y)
    ∀ R : RandCommProtocol 1, ComputesWithError R F (1 / 10) → 1 ≤ R.cost := by
  intro F R hcomp
  by_contra hlt
  have hzero : R.cost = 0 := by omega
  have hall : ∀ p ∈ R.dist, 0 ≤ p.1 ∧ p.2.depth = 0 :=
    fun p hp => ⟨R.nonneg p hp, maxDepth_zero_all R.dist hzero p hp⟩
  let z0 : Fin 1 → Bool := fun _ => false
  let z1 : Fin 1 → Bool := fun _ => true
  have hz0 : F z0 z0 = true := rfl
  have hz1 : F z0 z1 = false := rfl
  have hsum := depth_zero_dist_bound F z0 z1 hz0 hz1 R.dist hall
  have hc0 := hcomp z0 z0
  have hc1 := hcomp z0 z1
  rw [R.sum_one] at hsum
  linarith

end DriveCurated.Batch238.TC1212
