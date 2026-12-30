/-
Copyright (c) 2026 Boundless. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Finset.Card

/-!
# TC1135: Projective 7-Holes in the Real Projective Plane (`ℝP²`)

Formalization of Conjecture 1 from Martin Balko, Manfred Scheucher, and Pavel Valtr,
*Erdős–Szekeres-type problems in the real projective plane* (*SoCG 2022*,
`arXiv:2203.07518v2`, Section 1.2 Definitions 1–2 and Section 3 Conjecture 1):
does there exist an integer `N₀` such that every finite set of `N ≥ N₀` points in
general position in `ℝP²` contains a projective `7`-hole?

We represent points of `ℝP²` via homogeneous coordinate representatives `Fin 3 → ℝ`
with nonvanishing `3 × 3` determinants `det3` for general position, and formalize
affine charts `ρ_w = ℝP² \ {⟨w, ·⟩ = 0}` via the normalization
`affineProj w v = (dot3 w v)⁻¹ • v` into the hyperplane `{x | dot3 w x = 1}`.
-/

namespace DriveCurated.Batch219.TC1135

/-- Standard Euclidean dot product on `ℝ³` (`Fin 3 → ℝ`). -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Determinant of the `3 × 3` matrix with columns `a, b, c : Fin 3 → ℝ`.
Vanishes if and only if the three vectors are linearly dependent, i.e., `[a], [b], [c]`
are collinear in `ℝP²` (or fail to represent three distinct projective points). -/
def det3 (a b c : Fin 3 → ℝ) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
    a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

/-- General position for `N` points in `ℝP²` represented in homogeneous coordinates:
every point has a nonzero representative vector, and no three distinct indices are
collinear (which in particular forbids repeated projective points). -/
def InGeneralPositionRP2 {N : ℕ} (P : Fin N → (Fin 3 → ℝ)) : Prop :=
  (∀ i, P i ≠ 0) ∧
    (∀ i j l : Fin N, i ≠ j → j ≠ l → i ≠ l → det3 (P i) (P j) (P l) ≠ 0)

/-- Projective-to-affine chart embedding `φ_w([v]) = (⟨w, v⟩)⁻¹ • v` into the affine
plane `{x : Fin 3 → ℝ | dot3 w x = 1}`, invariant under nonzero scaling of `v`. -/
noncomputable def affineProj (w v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (dot3 w v)⁻¹ • v

/-- `G : Finset (Fin N)` is a **projective `k`-hole** in `P` (Balko–Scheucher–Valtr,
Definition 2) if `G.card = k` and there exists a linear functional `w ≠ 0` (defining an
affine chart `ρ_w = ℝP² \ {⟨w, ·⟩ = 0}` containing `G`) such that in `ρ_w`:
1. `G` is in strictly convex position (`φ_w(g) ∉ conv(φ_w(G \ {g}))` for every `g ∈ G`), and
2. `conv(φ_w(G))` contains no other point `φ_w(p)` with `p ∈ P \ G` and `p ∈ ρ_w`. -/
def IsProjectiveKHole {N : ℕ} (P : Fin N → (Fin 3 → ℝ)) (k : ℕ) (G : Finset (Fin N)) : Prop :=
  G.card = k ∧
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
      (∀ i ∈ G, dot3 w (P i) ≠ 0) ∧
      (∀ g ∈ G, affineProj w (P g) ∉
        convexHull ℝ ((fun h => affineProj w (P h)) '' ((G.erase g : Finset (Fin N)) : Set (Fin N)))) ∧
      (∀ p : Fin N, p ∉ G → dot3 w (P p) ≠ 0 →
        affineProj w (P p) ∉
          convexHull ℝ ((fun g => affineProj w (P g)) '' (G : Set (Fin N))))

/-- **Projective 7-Hole Conjecture (TC1135 / arXiv:2203.07518v2, Conjecture 1)**:
There exists a threshold `N₀` such that every finite set of `N ≥ N₀` points in general
position in `ℝP²` contains a projective `7`-hole. -/
def ProjectiveSevenHoleConjecture : Prop :=
  ∃ N0 : ℕ, ∀ (N : ℕ), N0 ≤ N →
    ∀ (P : Fin N → (Fin 3 → ℝ)), InGeneralPositionRP2 P →
      ∃ G : Finset (Fin N), IsProjectiveKHole P 7 G

/-- Standard basis triangle in homogeneous coordinates:
`stdTri 0 = (1, 0, 0)`, `stdTri 1 = (0, 1, 0)`, `stdTri 2 = (0, 0, 1)`. -/
def stdTri (i j : Fin 3) : ℝ :=
  if i = j then 1 else 0

theorem det3_basis : det3 (stdTri 0) (stdTri 1) (stdTri 2) = 1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [det3, stdTri, h01, h02, h12, h01.symm, h02.symm, h12.symm]

theorem det3_swap_12 (a b c : Fin 3 → ℝ) : det3 a c b = -det3 a b c := by
  unfold det3
  ring

theorem det3_swap_01 (a b c : Fin 3 → ℝ) : det3 b a c = -det3 a b c := by
  unfold det3
  ring

theorem det3_self_left (a c : Fin 3 → ℝ) : det3 a a c = 0 := by
  unfold det3
  ring

theorem det3_smul_left (t : ℝ) (a b c : Fin 3 → ℝ) :
    det3 (t • a) b c = t * det3 a b c := by
  unfold det3
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem dot3_smul_right (t : ℝ) (w v : Fin 3 → ℝ) :
    dot3 w (t • v) = t * dot3 w v := by
  unfold dot3
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Projective invariance of the affine chart embedding `affineProj`: scaling `v` by any
nonzero real `c` yields the exact same affine point. -/
theorem affineProj_smul {c : ℝ} (hc : c ≠ 0) {w v : Fin 3 → ℝ} (hwv : dot3 w v ≠ 0) :
    affineProj w (c • v) = affineProj w v := by
  unfold affineProj
  rw [dot3_smul_right, smul_smul]
  have hcd : c * dot3 w v ≠ 0 := mul_ne_zero hc hwv
  have hcoeff : (c * dot3 w v)⁻¹ * c = (dot3 w v)⁻¹ := by
    apply mul_left_cancel₀ hcd
    calc (c * dot3 w v) * ((c * dot3 w v)⁻¹ * c)
        = ((c * dot3 w v) * (c * dot3 w v)⁻¹) * c := by ring
      _ = 1 * c := by rw [mul_inv_cancel₀ hcd]
      _ = c := one_mul c
      _ = c * 1 := (mul_one c).symm
      _ = c * (dot3 w v * (dot3 w v)⁻¹) := by rw [mul_inv_cancel₀ hwv]
      _ = (c * dot3 w v) * (dot3 w v)⁻¹ := by ring
  rw [hcoeff]

private theorem exists_third_fin {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) :
    ∃ l : Fin N, l ≠ i ∧ l ≠ j := by
  let x0 : Fin N := ⟨0, by omega⟩
  let x1 : Fin N := ⟨1, by omega⟩
  let x2 : Fin N := ⟨2, by omega⟩
  by_cases h0i : x0 = i
  · by_cases h1j : x1 = j
    · refine ⟨x2, ?_, ?_⟩
      · intro h
        rw [← h0i] at h
        have hv := congrArg Fin.val h
        simp [x0, x2] at hv
      · intro h
        rw [← h1j] at h
        have hv := congrArg Fin.val h
        simp [x1, x2] at hv
    · refine ⟨x1, ?_, h1j⟩
      intro h
      rw [← h0i] at h
      have hv := congrArg Fin.val h
      simp [x0, x1] at hv
  · by_cases h0j : x0 = j
    · by_cases h1i : x1 = i
      · refine ⟨x2, ?_, ?_⟩
        · intro h
          rw [← h1i] at h
          have hv := congrArg Fin.val h
          simp [x1, x2] at hv
        · intro h
          rw [← h0j] at h
          have hv := congrArg Fin.val h
          simp [x0, x2] at hv
      · refine ⟨x1, h1i, ?_⟩
        intro h
        rw [← h0j] at h
        have hv := congrArg Fin.val h
        simp [x0, x1] at hv
    · exact ⟨x0, h0i, h0j⟩

/-- For `N ≥ 3`, general position forbids any two distinct indices from representing the
same projective point (`P i = c • P j`). -/
theorem inGeneralPositionRP2_not_parallel {N : ℕ} (hN : 3 ≤ N)
    {P : Fin N → (Fin 3 → ℝ)} (hP : InGeneralPositionRP2 P)
    {i j : Fin N} (hij : i ≠ j) (c : ℝ) : P i ≠ c • P j := by
  intro hEq
  rcases exists_third_fin hN i j with ⟨l, hli, hlj⟩
  have hdet := hP.2 i j l hij hlj.symm hli.symm
  apply hdet
  rw [hEq, det3_smul_left, det3_self_left, mul_zero]

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl
  · left; rfl
  · right; left; rfl
  · right; right; rfl

/-- The standard basis triangle `stdTri` is in general position in `ℝP²`. -/
theorem stdTri_inGeneralPosition : InGeneralPositionRP2 stdTri := by
  refine ⟨?_, ?_⟩
  · intro i h
    have hi := congrFun h i
    simp [stdTri] at hi
  · intro i j l hij hjl hil
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    rcases fin3_cases i with rfl | rfl | rfl <;>
      rcases fin3_cases j with rfl | rfl | rfl <;>
      rcases fin3_cases l with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hjl
      | exact absurd rfl hil
      | simp [det3, stdTri, h01, h02, h12, h01.symm, h02.symm, h12.symm]

/-- The 3-point standard basis triangle `stdTri` is a projective `3`-hole. -/
theorem stdTri_isProjectiveThreeHole :
    IsProjectiveKHole stdTri 3 ({0, 1, 2} : Finset (Fin 3)) := by
  refine ⟨by decide, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro h
    exact one_ne_zero (congrFun h 0)
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    intro i _
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp [dot3, stdTri, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have hdot : ∀ i : Fin 3, dot3 (fun _ => 1) (stdTri i) = 1 := by
      intro i
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp [dot3, stdTri, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    have hproj : ∀ i : Fin 3, affineProj (fun _ => 1) (stdTri i) = stdTri i := by
      intro i
      simp [affineProj, hdot i]
    intro g _ hg
    have hconv : Convex ℝ { x : Fin 3 → ℝ | x g = 0 } := by
      rw [convex_iff_add_mem]
      intro x hx y hy a b _ _ _
      change (a • x + b • y) g = 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      rw [hx, hy, mul_zero, mul_zero, add_zero]
    have hsub :
        ((fun h => affineProj (fun _ => 1) (stdTri h)) ''
            ((({0, 1, 2} : Finset (Fin 3)).erase g : Finset (Fin 3)) : Set (Fin 3))) ⊆
          { x : Fin 3 → ℝ | x g = 0 } := by
      rintro y ⟨h, hh, rfl⟩
      have hne : h ≠ g := (Finset.mem_erase.mp hh).1
      change affineProj (fun _ => 1) (stdTri h) g = 0
      rw [hproj h]
      simp [stdTri, hne]
    have hmem : affineProj (fun _ => 1) (stdTri g) ∈ { x : Fin 3 → ℝ | x g = 0 } :=
      convexHull_min hsub hconv hg
    change affineProj (fun _ => 1) (stdTri g) g = 0 at hmem
    rw [hproj g] at hmem
    simp [stdTri] at hmem
  · intro p hp
    rcases fin3_cases p with rfl | rfl | rfl <;> simp at hp

end DriveCurated.Batch219.TC1135
