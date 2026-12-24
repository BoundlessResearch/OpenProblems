/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B156ai-AS1290): does the
hard-core Glauber dynamics mix rapidly on random `Δ`-regular graphs for every activity below the
tree reconstruction threshold `λ_r(Δ)`?

Source: Göbel, Jenssen, Michelen, Pappik, Perkins, Schiller, "A simple proof of rapid mixing on
random regular graphs beyond uniqueness" (arXiv:2606.27545v1), Section 1: "It is conjectured that the
Glauber dynamics mixes rapidly on random Δ-regular graphs all the way up to the reconstruction
threshold λ_r(Δ) = log^{2+o(1)}(Δ) ≫ λ_c(Δ) [5, 3]" ([5] Brightwell–Winkler 2004,
[3] Bhatnagar–Sly–Tetali 2016). Chen–Chen–Chen–Yin–Zhang (arXiv:2504.03406) reach
`λ = O(1/√Δ)`.

What `Goal` states: for every `Δ ≥ 3` and every activity `λ > 0` lying strictly below the
reconstruction threshold (see below) there are constants `C > 0` and `deg` such that, for every
`ε > 0` and all large `n` (with a `Δ`-regular graph on `n` vertices existing), at least a `1 - ε`
fraction of the simple `Δ`-regular graphs on vertex set `Fin n` have hard-core Glauber mixing time
at most `C·n^deg`. "Rapidly" is read as "in polynomial time"; the uniform labelled random
`Δ`-regular graph is the usual model.

Reconstruction threshold (the fix of the supplied statement): reconstruction is defined, as in
Brightwell–Winkler, through the translation-invariant (fixed-point) hard-core measure on the
`Δ`-regular tree, not through free-boundary finite trees (for `λ > λ_c` those follow the
period-2 orbit, that is, the extremal semi-translation-invariant measures). Let `d = Δ - 1` and let
`R* > 0` be the unique solution of `R (1 + R)^d = λ` (the fixed point of `R ↦ λ / (1 + R)^d`). On
the rooted `d`-ary tree `T_k` of depth `k` take the hard-core measure with activity `R*` at the
leaves, `λ / (1 + R*)` at the root and `λ` elsewhere. This is exactly the depth-`k` broadcast chain
with the fixed-point kernel: root occupied with its stationary probability `R*/(1 + 2R*)`; an
occupied parent forces an unoccupied child; an unoccupied parent gives an occupied child with
probability `R*/(1 + R*)`; equivalently, the restriction of the simple invariant Gibbs measure of the
`Δ`-regular tree to a branch. Non-reconstruction at `λ` means
`E |P(root ∈ I | I ∩ L_k) - P(root ∈ I)| → 0` as `k → ∞`. Instead of `λ_r = inf {λ : reconstruction}`
(an `sInf` of a set that need not be known nonempty), "`λ < λ_r`" is written as "non-reconstruction
holds at every activity in `(0, λ']` for some `λ' > λ`", which is the same condition when the set
is nonempty and stays meaningful otherwise. Non-reconstruction is required for every positive
solution `R*` (there is exactly one), so the hypothesis cannot become vacuous.

Modelling choices:
* Graphs on `Fin n` are Boolean adjacency matrices that are irreflexive and symmetric.
* Glauber dynamics: pick a uniform vertex and resample it from the conditional Gibbs law (heat bath),
  i.e. move from `σ` to `τ = σ △ {v}` with probability `(1/n)·μ(τ)/(μ(σ) + μ(τ))`.
* Mixing time `≤ T` means: from every start, total variation distance below `1/4` at some
  `t ≤ T` (the TV distance to stationarity is non-increasing in `t`).
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

noncomputable section

open scoped Classical

namespace Boundless.Problems.Curated.HardCoreGlauberReconstructionRandomRegular

/-! ### Random regular graphs and hard-core Glauber dynamics -/

/-- A Boolean adjacency matrix on `Fin n` is a simple graph: irreflexive and symmetric. -/
def IsSimpleGraph (n : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  (∀ u : Fin n, A u u = false) ∧ (∀ u v : Fin n, A u v = A v u)

/-- A simple `Δ`-regular graph on `Fin n`. -/
def IsRegularSimpleGraph (n Δ : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  IsSimpleGraph n A ∧
    ∀ u : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun v => A u v = true)).card = Δ

/-- All simple `Δ`-regular graphs on `Fin n`. -/
def regularGraphs (n Δ : ℕ) : Finset (Fin n → Fin n → Bool) :=
  (Finset.univ : Finset (Fin n → Fin n → Bool)).filter (fun A => IsRegularSimpleGraph n Δ A)

/-- Independent sets of `A`. -/
def IsIndepSet {n : ℕ} (A : Fin n → Fin n → Bool) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, A u v = false

/-- The finite set of independent sets of `A`. -/
def indepSets {n : ℕ} (A : Fin n → Fin n → Bool) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).filter (fun I => IsIndepSet A I)

/-- Hard-core partition function `Z_A(λ) = ∑_{I} λ^{|I|}`. -/
def partitionFn {n : ℕ} (A : Fin n → Fin n → Bool) (lam : ℝ) : ℝ :=
  ∑ I ∈ indepSets A, lam ^ I.card

/-- Hard-core Gibbs probability `μ_{A,λ}(I) = λ^{|I|} / Z_A(λ)` (zero off independent sets). -/
def hardCoreProb {n : ℕ} (A : Fin n → Fin n → Bool) (lam : ℝ) (I : Finset (Fin n)) : ℝ :=
  if I ∈ indepSets A then lam ^ I.card / partitionFn A lam else 0

/-- State space of the Glauber dynamics: independent sets of `A`. -/
abbrev IndepState {n : ℕ} (A : Fin n → Fin n → Bool) : Type :=
  {I : Finset (Fin n) // I ∈ indepSets A}

/-- `I` and `J` differ in exactly one vertex. -/
def DiffersAtOne {n : ℕ} (I J : Finset (Fin n)) : Prop :=
  ∃ v : Fin n, (v ∉ I ∧ J = insert v I) ∨ (v ∈ I ∧ J = I.erase v)

/-- Off-diagonal transition probability of heat-bath Glauber dynamics. -/
def glauberOffDiag {n : ℕ} (A : Fin n → Fin n → Bool) (lam : ℝ)
    (σ τ : IndepState A) : ℝ :=
  if DiffersAtOne σ.1 τ.1 then
    (1 / (n : ℝ)) *
      (hardCoreProb A lam τ.1 / (hardCoreProb A lam σ.1 + hardCoreProb A lam τ.1))
  else 0

/-- Transition matrix of hard-core Glauber dynamics. -/
def glauberMatrix {n : ℕ} (A : Fin n → Fin n → Bool) (lam : ℝ) :
    Matrix (IndepState A) (IndepState A) ℝ :=
  Matrix.of fun σ τ =>
    if σ = τ then 1 - ∑ ρ : IndepState A, glauberOffDiag A lam σ ρ
    else glauberOffDiag A lam σ τ

/-- Total variation distance between `P^t(σ, ·)` and the hard-core measure. -/
def tvDist {n : ℕ} (A : Fin n → Fin n → Bool) (lam : ℝ) (t : ℕ) (σ : IndepState A) : ℝ :=
  (1 / 2 : ℝ) * ∑ τ : IndepState A, |((glauberMatrix A lam) ^ t) σ τ - hardCoreProb A lam τ.1|

/-- Mixing time at most `T`. -/
def MixingTimeLe {n : ℕ} (A : Fin n → Fin n → Bool) (lam : ℝ) (T : ℕ) : Prop :=
  ∀ σ : IndepState A, ∃ t : ℕ, t ≤ T ∧ tvDist A lam t σ < (1 / 4 : ℝ)

/-! ### The rooted `d`-ary tree and the fixed-point reconstruction problem -/

/-- Vertices of the rooted `d`-ary tree `T_k` of depth `k`: a depth `j ≤ k` and a path in `Fin d`
of length `j`. -/
abbrev TreeNode (d k : ℕ) : Type :=
  Σ j : Fin (k + 1), (Fin j.1 → Fin d)

/-- The root of `T_k`. -/
def treeRoot (d k : ℕ) : TreeNode d k :=
  ⟨⟨0, Nat.zero_lt_succ k⟩, Fin.elim0⟩

/-- `u` is the parent of `v`. -/
def IsParent {d k : ℕ} (u v : TreeNode d k) : Prop :=
  ∃ h : u.1.1 + 1 = v.1.1,
    ∀ i : Fin u.1.1, u.2 i = v.2 ⟨i.1, h ▸ Nat.lt_succ_of_lt i.2⟩

/-- Adjacency in `T_k`. -/
def TreeAdj {d k : ℕ} (u v : TreeNode d k) : Prop :=
  IsParent u v ∨ IsParent v u

/-- Independent sets of `T_k`. -/
def treeIndepSets (d k : ℕ) : Finset (Finset (TreeNode d k)) :=
  (Finset.univ : Finset (Finset (TreeNode d k))).filter
    (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ TreeAdj u v)

/-- Leaves of `T_k` (depth `k`). -/
def treeLeaves (d k : ℕ) : Finset (TreeNode d k) :=
  (Finset.univ : Finset (TreeNode d k)).filter (fun u => u.1.1 = k)

/-- `R` is the positive fixed point of the tree recursion `R ↦ λ / (1 + R)^d`. -/
def IsFixedPoint (d : ℕ) (lam R : ℝ) : Prop :=
  0 < R ∧ R * (1 + R) ^ d = lam

/-- Vertex activities realising the fixed-point broadcast measure on `T_k`: `R` at the leaves,
`λ / (1 + R)` at the root (one neighbour of the `Δ`-regular tree is missing) and `λ` elsewhere. -/
def activity {d k : ℕ} (lam R : ℝ) (v : TreeNode d k) : ℝ :=
  if v.1.1 = k then R else if v.1.1 = 0 then lam / (1 + R) else lam

/-- Weight `∏_{v ∈ I} activity v` of an independent set. -/
def weight {d k : ℕ} (lam R : ℝ) (I : Finset (TreeNode d k)) : ℝ :=
  ∏ v ∈ I, activity lam R v

/-- Total partition function on `T_k`. -/
def treeZ (d k : ℕ) (lam R : ℝ) : ℝ :=
  ∑ I ∈ treeIndepSets d k, weight lam R I

/-- Partition function restricted to sets containing the root. -/
def treeZPlus (d k : ℕ) (lam R : ℝ) : ℝ :=
  ∑ I ∈ (treeIndepSets d k).filter (fun I => treeRoot d k ∈ I), weight lam R I

/-- Partition function restricted to leaf configuration `η`. -/
def treeZLeaf (d k : ℕ) (lam R : ℝ) (η : Finset (TreeNode d k)) : ℝ :=
  ∑ I ∈ (treeIndepSets d k).filter (fun I => I ∩ treeLeaves d k = η), weight lam R I

/-- Partition function restricted to leaf configuration `η` and root occupied. -/
def treeZLeafPlus (d k : ℕ) (lam R : ℝ) (η : Finset (TreeNode d k)) : ℝ :=
  ∑ I ∈ (treeIndepSets d k).filter (fun I => I ∩ treeLeaves d k = η ∧ treeRoot d k ∈ I),
    weight lam R I

/-- Root–leaf reconstruction quantity at depth `k` for the fixed-point broadcast measure:
`E_η |P(root ∈ I | I ∩ L_k = η) - P(root ∈ I)|`, written as
`(1/Z) ∑_{η ⊆ L_k} |Z^+(η) - (Z^+/Z) Z(η)|`. -/
def reconCorr (d k : ℕ) (lam R : ℝ) : ℝ :=
  (1 / treeZ d k lam R) *
    ∑ η ∈ (treeLeaves d k).powerset,
      |treeZLeafPlus d k lam R η - (treeZPlus d k lam R / treeZ d k lam R) * treeZLeaf d k lam R η|

/-- Non-reconstruction for the hard-core model on the `Δ`-regular tree at activity `λ`: for the
fixed point `R*`, the root–leaf reconstruction quantity tends to `0`. -/
def NonReconstruction (Δ : ℕ) (lam : ℝ) : Prop :=
  ∀ R : ℝ, IsFixedPoint (Δ - 1) lam R →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → reconCorr (Δ - 1) k lam R < ε

/-- `λ < λ_r(Δ)`: non-reconstruction holds on `(0, λ']` for some `λ' > λ`. -/
def BelowReconstruction (Δ : ℕ) (lam : ℝ) : Prop :=
  ∃ lam' : ℝ, lam < lam' ∧ ∀ μ : ℝ, 0 < μ → μ ≤ lam' → NonReconstruction Δ μ

/-- Conjecture (Brightwell–Winkler; Bhatnagar–Sly–Tetali; arXiv:2606.27545 §1): below the
reconstruction threshold, hard-core Glauber dynamics mixes in polynomial time on a uniformly random
`Δ`-regular graph with probability `1 - o(1)`. -/
def Goal : Prop :=
  ∀ Δ : ℕ, 3 ≤ Δ →
    ∀ lam : ℝ, 0 < lam → BelowReconstruction Δ lam →
      ∃ C deg : ℕ, 0 < C ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (regularGraphs n Δ).Nonempty →
            1 - ε ≤ (((regularGraphs n Δ).filter
                (fun A => MixingTimeLe A lam (C * n ^ deg))).card : ℝ) /
                  ((regularGraphs n Δ).card : ℝ)

end Boundless.Problems.Curated.HardCoreGlauberReconstructionRandomRegular
