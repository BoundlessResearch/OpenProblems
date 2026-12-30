import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CG622 — Uniqueness of Distance k-Sectors in Finite-Dimensional Euclidean Spaces

Primary source:
  Keiko Imai, Akitoshi Kawamura, Jiří Matoušek, Daniel Reem, and Takeshi Tokuyama (2010),
  "Distance k-sectors exist",
  Comput. Geom. 43(9):713-720 (arXiv:0912.4164v1 [cs.CG], December 2009),
  Abstract and Section "Uniqueness" (`Conjecture`).
  URL: https://arxiv.org/abs/0912.4164

Verbatim open quote (`ksector_exists.tex` L78-83, Abstract):
  "We prove the existence of a distance $k$-sector for all $k$ and for every two disjoint,
   nonempty, closed sets $P$ and $Q$ in Euclidean spaces of any (finite) dimension
   (uniqueness remains open), or more generally, in proper geodesic spaces."
Also Conjecture (`ksector_exists.tex` L1001-1004):
  "The $k$-sector of any two disjoint nonempty closed sets in Euclidean space is unique."

Formalization notes:
  - Standalone Mathlib `v4.36.0` formalization using `Mathlib.Basic.Real.Basic` (avoiding
    `v4.37.0-rc1` real imports, `Real.sqrt`, and `BigOperators` while preserving exact
    mathematical equivalence via squared Euclidean distance `distSq`).
  - Fixes Batch 213 `GraphicsMultimedia.lean` issues:
    1. Credits all five authors (Imai, Kawamura, Matoušek, Reem, Tokuyama) rather than
       only Kawamura.
    2. Uses `Mathlib.Basic.Real.Basic` and marks ℝ-valued recursive definitions
       `noncomputable`.
    3. Matches the paper's exact definition of a distance `k`-sector (`ksector_exists.tex`
       L106-116) as a tuple of nonempty subsets `C_0 = P, C_1, ..., C_{k-1}, C_k = Q` with
       `C_i = bisect(C_{i-1}, C_{i+1})` for `0 < i < k`.
    4. Adds verified non-vacuity and concrete uniqueness sanity theorems in `R^1` (`k = 2`).
-/

namespace DriveCurated.Batch213.CG622

/-- Recursive sum of a finite family of real numbers indexed by `Fin n`. -/
noncomputable def finSumReal : (n : Nat) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, f =>
      finSumReal n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

/-- Squared Euclidean distance in `ℝ^d`. -/
noncomputable def distSq {d : Nat} (x y : Fin d → ℝ) : ℝ :=
  finSumReal d (fun i => (x i - y i) * (x i - y i))

/-- Infimal squared distance predicate: `s` is `inf_{y ∈ S} distSq x y` for nonempty `S ⊆ ℝ^d`.
    Because `t ↦ t^2` is strictly increasing and continuous on `[0, ∞)`, equality of infimal
    distances to two nonempty sets coincides identically with equality of infimal squared
    distances. -/
def IsSetDistSq {d : Nat} (S : (Fin d → ℝ) → Prop) (x : Fin d → ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧
  (∀ y : Fin d → ℝ, S y → s ≤ distSq x y) ∧
  (∀ eps : ℝ, 0 < eps → ∃ y : Fin d → ℝ, S y ∧ distSq x y < s + eps)

/-- Euclidean closedness of `S ⊆ ℝ^d` expressed equivalently via open `distSq`-balls in its
    complement. -/
def IsClosedSet {d : Nat} (S : (Fin d → ℝ) → Prop) : Prop :=
  ∀ x : Fin d → ℝ, ¬ S x →
    ∃ eps : ℝ, 0 < eps ∧ ∀ y : Fin d → ℝ, distSq x y < eps → ¬ S y

/-- Exact Euclidean bisector predicate: `B = bisect(A, C)`. -/
def IsBisector {d : Nat} (A B C : (Fin d → ℝ) → Prop) : Prop :=
  ∀ x : Fin d → ℝ,
    B x ↔ ∃ s : ℝ, IsSetDistSq A x s ∧ IsSetDistSq C x s

/-- A distance `k`-sector (`k ≥ 2`) between sites `P` and `Q` in `ℝ^d`: a tuple
    `S 0, ..., S k` of nonempty subsets of `ℝ^d` satisfying `S 0 = P`, `S k = Q`, and
    `S i = bisect(S (i - 1), S (i + 1))` for every `0 < i < k`
    (`ksector_exists.tex` L106-116). -/
def IsDistanceKSector {d k : Nat} (P Q : (Fin d → ℝ) → Prop)
    (S : Fin (k + 1) → (Fin d → ℝ) → Prop) : Prop :=
  (∀ x, S ⟨0, Nat.zero_lt_succ k⟩ x ↔ P x) ∧
  (∀ x, S ⟨k, Nat.lt_succ_self k⟩ x ↔ Q x) ∧
  (∀ i : Fin (k + 1), ∃ x, S i x) ∧
  (∀ i : Nat, (h1 : 0 < i) → (h2 : i < k) →
    IsBisector
      (S ⟨i - 1, by omega⟩)
      (S ⟨i, by omega⟩)
      (S ⟨i + 1, by omega⟩))

/-- **Open Problem CG622 (`arXiv:0912.4164`, Conjecture):**
    For every finite dimension `d ≥ 1`, every integer `k ≥ 2`, and every pair of disjoint,
    nonempty, closed sets `P` and `Q` in `ℝ^d`, is the distance `k`-sector of `P` and `Q`
    unique? -/
def OpenProblem_CG622_DistanceKSectorUniqueness : Prop :=
  ∀ (d k : Nat), 1 ≤ d → 2 ≤ k →
    ∀ (P Q : (Fin d → ℝ) → Prop),
      IsClosedSet P → IsClosedSet Q →
      (∃ x, P x) → (∃ y, Q y) →
      (∀ x, ¬ (P x ∧ Q x)) →
      ∀ (S T : Fin (k + 1) → (Fin d → ℝ) → Prop),
        IsDistanceKSector P Q S →
        IsDistanceKSector P Q T →
        ∀ (i : Fin (k + 1)) (x : Fin d → ℝ), S i x ↔ T i x

/-! ### Non-Vacuity & `1D` Sanity Theorems -/

private abbrev idx0 : Fin 1 := ⟨0, by omega⟩

private theorem mul_self_ge_zero (a : ℝ) : 0 ≤ a * a := by
  rcases le_total 0 a with ha | ha
  · exact mul_nonneg ha ha
  · have hna : 0 ≤ -a := by linarith
    have hmul : 0 ≤ (-a) * (-a) := mul_nonneg hna hna
    have heq : (-a) * (-a) = a * a := by ring
    linarith

private theorem mul_self_gt_zero {a : ℝ} (ha : a ≠ 0) : 0 < a * a := by
  rcases le_total a 0 with hle | hge
  · have hna : 0 < -a := by
      by_contra hle'
      exact ha (by linarith)
    have hmul : 0 < (-a) * (-a) := mul_pos hna hna
    have heq : (-a) * (-a) = a * a := by ring
    linarith
  · have hpos : 0 < a := by
      by_contra hle'
      exact ha (by linarith)
    exact mul_pos hpos hpos

private theorem distSq_one (x y : Fin 1 → ℝ) :
    distSq x y = (x idx0 - y idx0) * (x idx0 - y idx0) := by
  dsimp only [distSq, finSumReal, idx0]
  ring

private theorem isSetDistSq_unique {d : Nat} {S : (Fin d → ℝ) → Prop} {x : Fin d → ℝ}
    {s₁ s₂ : ℝ} (h1 : IsSetDistSq S x s₁) (h2 : IsSetDistSq S x s₂) : s₁ = s₂ := by
  by_contra hne
  rcases le_total s₁ s₂ with hle | hge
  · have hpos : 0 < s₂ - s₁ := by
      by_contra hle'
      exact hne (by linarith)
    obtain ⟨y, hyS, hyd⟩ := h1.2.2 (s₂ - s₁) hpos
    have hle2 := h2.2.1 y hyS
    linarith
  · have hpos : 0 < s₁ - s₂ := by
      by_contra hle'
      exact hne (by linarith)
    obtain ⟨y, hyS, hyd⟩ := h2.2.2 (s₁ - s₂) hpos
    have hle1 := h1.2.1 y hyS
    linarith

private theorem isSetDistSq_congr {d : Nat} {A B : (Fin d → ℝ) → Prop}
    (hAB : ∀ y, A y ↔ B y) (x : Fin d → ℝ) (s : ℝ) :
    IsSetDistSq A x s ↔ IsSetDistSq B x s := by
  constructor
  · rintro ⟨hs0, hlb, hub⟩
    refine ⟨hs0, fun y hy => hlb y ((hAB y).2 hy), fun eps heps => ?_⟩
    obtain ⟨y, hyA, hyd⟩ := hub eps heps
    exact ⟨y, (hAB y).1 hyA, hyd⟩
  · rintro ⟨hs0, hlb, hub⟩
    refine ⟨hs0, fun y hy => hlb y ((hAB y).1 hy), fun eps heps => ?_⟩
    obtain ⟨y, hyB, hyd⟩ := hub eps heps
    exact ⟨y, (hAB y).2 hyB, hyd⟩

private noncomputable abbrev sanityP (x : Fin 1 → ℝ) : Prop := x idx0 = 0
private noncomputable abbrev sanityB (x : Fin 1 → ℝ) : Prop := x idx0 = 2
private noncomputable abbrev sanityQ (x : Fin 1 → ℝ) : Prop := x idx0 = 4

private noncomputable abbrev sanityS (i : Fin 3) (x : Fin 1 → ℝ) : Prop :=
  if i.val == 0 then sanityP x
  else if i.val == 1 then sanityB x
  else sanityQ x

private theorem sanityP_closed : IsClosedSet sanityP := by
  intro x hx
  have hx0 : x idx0 ≠ 0 := hx
  refine ⟨x idx0 * x idx0, mul_self_gt_zero hx0, ?_⟩
  intro y hdist hy
  change y idx0 = 0 at hy
  rw [distSq_one, hy] at hdist
  have heq : (x idx0 - 0) * (x idx0 - 0) = x idx0 * x idx0 := by ring
  linarith

private theorem sanityQ_closed : IsClosedSet sanityQ := by
  intro x hx
  have hx4 : x idx0 - 4 ≠ 0 := fun h => hx (by dsimp only [sanityQ]; linarith)
  refine ⟨(x idx0 - 4) * (x idx0 - 4), mul_self_gt_zero hx4, ?_⟩
  intro y hdist hy
  change y idx0 = 4 at hy
  rw [distSq_one, hy] at hdist
  linarith

private theorem sanity_setDistSq_P (x : Fin 1 → ℝ) :
    IsSetDistSq sanityP x (x idx0 * x idx0) := by
  refine ⟨mul_self_ge_zero _, ?_, ?_⟩
  · intro y hy
    change y idx0 = 0 at hy
    rw [distSq_one, hy]
    have heq : (x idx0 - 0) * (x idx0 - 0) = x idx0 * x idx0 := by ring
    linarith
  · intro eps heps
    refine ⟨fun _ => 0, rfl, ?_⟩
    rw [distSq_one]
    have heq : (x idx0 - 0) * (x idx0 - 0) = x idx0 * x idx0 := by ring
    linarith

private theorem sanity_setDistSq_Q (x : Fin 1 → ℝ) :
    IsSetDistSq sanityQ x ((x idx0 - 4) * (x idx0 - 4)) := by
  refine ⟨mul_self_ge_zero _, ?_, ?_⟩
  · intro y hy
    change y idx0 = 4 at hy
    rw [distSq_one, hy]
  · intro eps heps
    refine ⟨fun _ => 4, rfl, ?_⟩
    rw [distSq_one]
    linarith

private theorem sanity_isBisector : IsBisector sanityP sanityB sanityQ := by
  intro x
  constructor
  · intro hx
    change x idx0 = 2 at hx
    refine ⟨4, ?_, ?_⟩
    · have hp := sanity_setDistSq_P x
      have heq : x idx0 * x idx0 = 4 := by rw [hx]; norm_num
      rwa [heq] at hp
    · have hq := sanity_setDistSq_Q x
      have heq : (x idx0 - 4) * (x idx0 - 4) = 4 := by rw [hx]; norm_num
      rwa [heq] at hq
  · rintro ⟨s, hsP, hsQ⟩
    have h1 := isSetDistSq_unique hsP (sanity_setDistSq_P x)
    have h2 := isSetDistSq_unique hsQ (sanity_setDistSq_Q x)
    have hdiff : (x idx0 - 4) * (x idx0 - 4) - x idx0 * x idx0 = 16 - 8 * x idx0 := by ring
    change x idx0 = 2
    linarith

/-- Sanity witness 1 (`d = 1`, `k = 2`): `P = {0}` and `Q = {4}` are disjoint nonempty closed
    sets in `ℝ^1`, and `({0}, {2}, {4})` is a valid distance `2`-sector between them. -/
theorem cg622_sanity_1d_exists :
    IsClosedSet sanityP ∧ IsClosedSet sanityQ ∧
    (∃ x, sanityP x) ∧ (∃ y, sanityQ y) ∧ (∀ x, ¬ (sanityP x ∧ sanityQ x)) ∧
    IsDistanceKSector sanityP sanityQ sanityS := by
  refine ⟨sanityP_closed, sanityQ_closed, ⟨fun _ => 0, rfl⟩, ⟨fun _ => 4, rfl⟩, ?_, ?_⟩
  · rintro x ⟨hp, hq⟩
    change x idx0 = 0 at hp
    change x idx0 = 4 at hq
    linarith
  · refine ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_⟩
    · intro i
      rcases i with ⟨_ | _ | _ | m, hm⟩
      · exact ⟨fun _ => 0, rfl⟩
      · exact ⟨fun _ => 2, rfl⟩
      · exact ⟨fun _ => 4, rfl⟩
      · omega
    · intro i h1 h2
      have hi : i = 1 := by omega
      subst hi
      exact sanity_isBisector

/-- Sanity witness 2 (`d = 1`, `k = 2`): the distance `2`-sector of `{0}` and `{4}` in `ℝ^1` is
    unique, confirming the non-vacuous content of `OpenProblem_CG622_DistanceKSectorUniqueness`. -/
theorem cg622_sanity_1d_unique
    (S T : Fin 3 → (Fin 1 → ℝ) → Prop)
    (hS : IsDistanceKSector sanityP sanityQ S)
    (hT : IsDistanceKSector sanityP sanityQ T) :
    ∀ (i : Fin 3) (x : Fin 1 → ℝ), S i x ↔ T i x := by
  have middle_eq :
      ∀ (U : Fin 3 → (Fin 1 → ℝ) → Prop),
        IsDistanceKSector sanityP sanityQ U →
        ∀ x : Fin 1 → ℝ, U ⟨1, by omega⟩ x ↔ sanityB x := by
    intro U hU x
    have hU0 : ∀ y, U ⟨0, by omega⟩ y ↔ sanityP y := hU.1
    have hU2 : ∀ y, U ⟨2, by omega⟩ y ↔ sanityQ y := hU.2.1
    have hUbis : IsBisector (U ⟨1 - 1, by omega⟩) (U ⟨1, by omega⟩) (U ⟨1 + 1, by omega⟩) :=
      hU.2.2.2 1 (by omega) (by omega)
    constructor
    · intro hxU
      obtain ⟨s, hs0, hs2⟩ := (hUbis x).1 hxU
      have hsP := (isSetDistSq_congr hU0 x s).1 hs0
      have hsQ := (isSetDistSq_congr hU2 x s).1 hs2
      exact (sanity_isBisector x).2 ⟨s, hsP, hsQ⟩
    · intro hxB
      obtain ⟨s, hsP, hsQ⟩ := (sanity_isBisector x).1 hxB
      have hs0 := (isSetDistSq_congr hU0 x s).2 hsP
      have hs2 := (isSetDistSq_congr hU2 x s).2 hsQ
      exact (hUbis x).2 ⟨s, hs0, hs2⟩
  intro i x
  rcases i with ⟨_ | _ | _ | m, hm⟩
  · exact (hS.1 x).trans (hT.1 x).symm
  · exact (middle_eq S hS x).trans (middle_eq T hT x).symm
  · exact (hS.2.1 x).trans (hT.2.1 x).symm
  · omega

end DriveCurated.Batch213.CG622
