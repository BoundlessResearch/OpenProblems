import Boundless.Problems.Curated.OddDimensionQuantumLCS
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# CS-F-QC-0105: an LCS over `ℤ/3ℤ` with a 3-dimensional quantum solution and no classical solution

Arrangement of 43 rays and 31 orthogonal contexts in `ℂ³` with coordinates in `ℤ[√-2]` from
M. Frembs, "A complete classification of the existence of finite-dimensional quantum solutions to
inconsistent linear constraint systems", arXiv:2609.16490. Each context `{u, v, w}` gives the
equation `x_u + x_v + x_w = 1` over `ℤ/3ℤ`. Quantum solution: `U_v = 1 + (ω - 1) P_v` with `P_v`
the orthogonal projector onto `v`. No classical solution: a weighted sum of the equations
(weights `±1`) reads `0 = 1` in `ℤ/3ℤ`.
-/

namespace BR.QC0105

open Matrix Boundless.Problems.Curated.OddDimensionQuantumLCS


/-- The 43 rays (coordinates in `ℤ√(-2)`, `⟨a, b⟩ = a + b·√-2`). -/
def ray : Fin 43 → Fin 3 → ℤ√(-2) := ![
  ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩],
  ![⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩],
  ![⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩],
  ![⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩],
  ![⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 0⟩],
  ![⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩],
  ![⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩],
  ![⟨1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩],
  ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩],
  ![⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩],
  ![⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩],
  ![⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩],
  ![⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩],
  ![⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩],
  ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩],
  ![⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩],
  ![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩],
  ![⟨0, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩],
  ![⟨1, 0⟩, ⟨1, -1⟩, ⟨0, 1⟩],
  ![⟨1, 0⟩, ⟨1, -1⟩, ⟨0, -1⟩],
  ![⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩],
  ![⟨1, 0⟩, ⟨-1, 1⟩, ⟨0, -1⟩],
  ![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, -1⟩],
  ![⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩],
  ![⟨1, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩],
  ![⟨1, 0⟩, ⟨0, -1⟩, ⟨-1, 1⟩],
  ![⟨1, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩],
  ![⟨1, -1⟩, ⟨1, 0⟩, ⟨0, -1⟩],
  ![⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, 1⟩],
  ![⟨1, -1⟩, ⟨-1, 0⟩, ⟨0, -1⟩],
  ![⟨1, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩],
  ![⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩],
  ![⟨1, -1⟩, ⟨0, -1⟩, ⟨1, 0⟩],
  ![⟨1, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩],
  ![⟨0, 1⟩, ⟨1, 0⟩, ⟨1, -1⟩],
  ![⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩],
  ![⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩],
  ![⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩],
  ![⟨0, 1⟩, ⟨1, -1⟩, ⟨1, 0⟩],
  ![⟨0, 1⟩, ⟨1, -1⟩, ⟨-1, 0⟩],
  ![⟨0, 1⟩, ⟨-1, 1⟩, ⟨1, 0⟩],
  ![⟨0, 1⟩, ⟨-1, 1⟩, ⟨-1, 0⟩]]

/-- The 31 contexts (orthogonal triples of rays). -/
def ctx : Fin 31 → Fin 3 → Fin 43 := ![
  ![0, 1, 2],
  ![0, 15, 17],
  ![0, 16, 18],
  ![1, 9, 13],
  ![1, 10, 14],
  ![2, 7, 11],
  ![2, 8, 12],
  ![3, 26, 32],
  ![4, 25, 31],
  ![5, 24, 34],
  ![6, 23, 33],
  ![3, 22, 29],
  ![4, 21, 30],
  ![5, 20, 27],
  ![6, 19, 28],
  ![3, 37, 40],
  ![4, 38, 39],
  ![5, 35, 42],
  ![6, 36, 41],
  ![7, 35, 36],
  ![8, 37, 38],
  ![9, 39, 41],
  ![10, 40, 42],
  ![11, 23, 24],
  ![12, 25, 26],
  ![13, 19, 21],
  ![14, 20, 22],
  ![15, 31, 34],
  ![16, 32, 33],
  ![17, 27, 30],
  ![18, 28, 29]]

/-- Hermitian form on `ℤ√(-2)`-vectors. -/
def rdot (u v : Fin 3 → ℤ√(-2)) : ℤ√(-2) :=
  star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2

theorem ctx_orth : ∀ i : Fin 31, ∀ a b : Fin 3, a ≠ b →
    rdot (ray (ctx i a)) (ray (ctx i b)) = 0 := by decide +kernel

theorem ctx_inj : ∀ i : Fin 31, ∀ a b : Fin 3, ctx i a = ctx i b → a = b := by decide +kernel

theorem ray_norm : ∀ j : Fin 43, rdot (ray j) (ray j) ≠ 0 := by decide +kernel

theorem no_classical (x : Fin 43 → ZMod 3)
    (h : ∀ i : Fin 31, x (ctx i 0) + x (ctx i 1) + x (ctx i 2) = 1) : False := by
  have e0 : x 0 + x 1 + x 2 = 1 := h 0
  have e1 : x 0 + x 15 + x 17 = 1 := h 1
  have e2 : x 0 + x 16 + x 18 = 1 := h 2
  have e3 : x 1 + x 9 + x 13 = 1 := h 3
  have e4 : x 1 + x 10 + x 14 = 1 := h 4
  have e5 : x 2 + x 7 + x 11 = 1 := h 5
  have e6 : x 2 + x 8 + x 12 = 1 := h 6
  have e7 : x 3 + x 26 + x 32 = 1 := h 7
  have e8 : x 4 + x 25 + x 31 = 1 := h 8
  have e9 : x 5 + x 24 + x 34 = 1 := h 9
  have e10 : x 6 + x 23 + x 33 = 1 := h 10
  have e11 : x 3 + x 22 + x 29 = 1 := h 11
  have e12 : x 4 + x 21 + x 30 = 1 := h 12
  have e13 : x 5 + x 20 + x 27 = 1 := h 13
  have e14 : x 6 + x 19 + x 28 = 1 := h 14
  have e15 : x 3 + x 37 + x 40 = 1 := h 15
  have e16 : x 4 + x 38 + x 39 = 1 := h 16
  have e17 : x 5 + x 35 + x 42 = 1 := h 17
  have e18 : x 6 + x 36 + x 41 = 1 := h 18
  have e19 : x 7 + x 35 + x 36 = 1 := h 19
  have e20 : x 8 + x 37 + x 38 = 1 := h 20
  have e21 : x 9 + x 39 + x 41 = 1 := h 21
  have e22 : x 10 + x 40 + x 42 = 1 := h 22
  have e23 : x 11 + x 23 + x 24 = 1 := h 23
  have e24 : x 12 + x 25 + x 26 = 1 := h 24
  have e25 : x 13 + x 19 + x 21 = 1 := h 25
  have e26 : x 14 + x 20 + x 22 = 1 := h 26
  have e27 : x 15 + x 31 + x 34 = 1 := h 27
  have e28 : x 16 + x 32 + x 33 = 1 := h 28
  have e29 : x 17 + x 27 + x 30 = 1 := h 29
  have e30 : x 18 + x 28 + x 29 = 1 := h 30
  have hz : (3 : ZMod 3) = 0 := by decide
  have : (1 : ZMod 3) = 0 := by
    linear_combination - e0 - e1 - e2 - e3 - e4 - e5 - e6 - e7 - e8 - e9 - e10 - e11 - e12 - e13 - e14 - e15 - e16 - e17 - e18 + e19 + e20 + e21 + e22 + e23 + e24 + e25 + e26 + e27 + e28 + e29 + e30 + 1 * x 0 * hz + 1 * x 1 * hz + 1 * x 2 * hz + 1 * x 3 * hz + 1 * x 4 * hz + 1 * x 5 * hz + 1 * x 6 * hz - 2 * hz
  exact absurd this (by decide)




/-- Hermitian inner product `⟨u, v⟩ = ∑ conj(u k) v k`. -/
def cdot (u v : Fin 3 → ℂ) : ℂ := star u ⬝ᵥ v

/-- Rank-one orthogonal projector onto `v`. -/
noncomputable def proj (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (cdot v v)⁻¹ • vecMulVec v (star v)

theorem vmv_mul (u v w x : Fin 3 → ℂ) :
    vecMulVec u v * vecMulVec w x = (v ⬝ᵥ w) • vecMulVec u x := by
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

theorem proj_mul_proj (v w : Fin 3 → ℂ) :
    proj v * proj w = ((cdot v v)⁻¹ * (cdot w w)⁻¹ * cdot v w) • vecMulVec v (star w) := by
  unfold proj
  rw [smul_mul_smul_comm, vmv_mul, smul_smul]
  rfl

theorem proj_orth {v w : Fin 3 → ℂ} (h : cdot v w = 0) : proj v * proj w = 0 := by
  rw [proj_mul_proj, h, mul_zero, zero_smul]

theorem proj_idem {v : Fin 3 → ℂ} (h : cdot v v ≠ 0) : proj v * proj v = proj v := by
  rw [proj_mul_proj, mul_assoc, inv_mul_cancel₀ h, mul_one]
  rfl

theorem star_cdot (u v : Fin 3 → ℂ) : star (cdot u v) = cdot v u := by
  unfold cdot
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, star_add, star_mul', star_star]
  ring

theorem proj_herm (v : Fin 3 → ℂ) : (proj v)ᴴ = proj v := by
  unfold proj
  rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_inv₀, star_cdot]

theorem proj_mulVec (v w : Fin 3 → ℂ) : proj v *ᵥ w = ((cdot v v)⁻¹ * cdot v w) • v := by
  ext i
  simp only [proj, mulVec, dotProduct, cdot, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, Fin.sum_univ_three]
  ring

theorem proj_mulVec_self {v : Fin 3 → ℂ} (h : cdot v v ≠ 0) : proj v *ᵥ v = v := by
  rw [proj_mulVec, inv_mul_cancel₀ h, one_smul]

theorem proj_mulVec_orth {v w : Fin 3 → ℂ} (h : cdot v w = 0) : proj v *ᵥ w = 0 := by
  rw [proj_mulVec, h, mul_zero, zero_smul]

/-- Three pairwise orthogonal nonzero vectors give a resolution of the identity. -/
theorem proj_complete (u v w : Fin 3 → ℂ) (hu : cdot u u ≠ 0) (hv : cdot v v ≠ 0)
    (hw : cdot w w ≠ 0) (huv : cdot u v = 0) (huw : cdot u w = 0) (hvw : cdot v w = 0) :
    proj u + proj v + proj w = 1 := by
  have hvu : cdot v u = 0 := by rw [← star_cdot, huv, star_zero]
  have hwu : cdot w u = 0 := by rw [← star_cdot, huw, star_zero]
  have hwv : cdot w v = 0 := by rw [← star_cdot, hvw, star_zero]
  set M := proj u + proj v + proj w
  let col : Fin 3 → (Fin 3 → ℂ) := ![u, v, w]
  let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i k => col k i
  let L : Matrix (Fin 3) (Fin 3) ℂ :=
    diagonal ![(cdot u u)⁻¹, (cdot v v)⁻¹, (cdot w w)⁻¹] * Vᴴ
  have key : ∀ a b, (Vᴴ * V) a b = cdot (col a) (col b) := by
    intro a b
    simp [V, Matrix.mul_apply, cdot, dotProduct]
  have hVV : Vᴴ * V = diagonal ![cdot u u, cdot v v, cdot w w] := by
    ext a b
    rw [key]
    fin_cases a <;> fin_cases b <;> simp [col, huv, huw, hvw, hvu, hwu, hwv]
  have hLV : L * V = 1 := by
    simp only [L]
    rw [Matrix.mul_assoc, hVV, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext k
    fin_cases k <;> simp [hu, hv, hw]
  have hVL : V * L = 1 := mul_eq_one_comm.mp hLV
  have hMV : M * V = V := by
    have hc : ∀ k, M *ᵥ col k = col k := by
      intro k
      fin_cases k <;>
        simp [M, col, add_mulVec, proj_mulVec_self, proj_mulVec_orth, hu, hv, hw, huv, huw, hvw,
          hvu, hwu, hwv]
    ext i k
    have := congrFun (hc k) i
    simpa [V, Matrix.mul_apply, mulVec, dotProduct] using this
  calc M = M * (V * L) := by rw [hVL, Matrix.mul_one]
    _ = V * L := by rw [← Matrix.mul_assoc, hMV]
    _ = 1 := hVL




noncomputable def om : ℂ := rootOfUnity 3

theorem om_eq : om = ⟨-1/2, √3/2⟩ := by
  unfold om rootOfUnity
  rw [show 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by push_cast; ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  norm_num

theorem om_cube : om ^ 3 = 1 := by
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [om_eq]
  apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im]
  · linear_combination (3/8 : ℝ) * hs
  · linear_combination (-(√3 : ℝ)/8) * hs

theorem om_star : star om * om = 1 := by
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [om_eq]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  · linear_combination (1/4 : ℝ) * hs
  · ring

theorem sqrtm2_sq : (Complex.I * (√2 : ℝ)) * (Complex.I * (√2 : ℝ)) = (((-2 : ℤ)) : ℂ) := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  push_cast
  linear_combination (((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ)) * Complex.I_mul_I - h2

/-- The embedding `ℤ√(-2) → ℂ`, `√-2 ↦ i√2`. -/
noncomputable def phi : ℤ√(-2) →+* ℂ := Zsqrtd.lift ⟨Complex.I * (√2 : ℝ), sqrtm2_sq⟩

theorem phi_mk (a b : ℤ) : phi ⟨a, b⟩ = (a : ℂ) + (b : ℂ) * (Complex.I * (√2 : ℝ)) := by
  simp [phi]

theorem phi_star (z : ℤ√(-2)) : phi (star z) = star (phi z) := by
  obtain ⟨a, b⟩ := z
  rw [Zsqrtd.star_mk, phi_mk, phi_mk]
  apply Complex.ext <;> simp

theorem phi_ne_zero {z : ℤ√(-2)} (h : z ≠ 0) : phi z ≠ 0 := by
  obtain ⟨a, b⟩ := z
  intro h0
  rw [phi_mk] at h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp at hre him
  apply h
  rw [hre, him]; rfl

theorem one_add_smul_mul {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P * P = P) (a b : ℂ) :
    (1 + a • P) * (1 + b • P) = 1 + (a + b + a * b) • P := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, hP]
  simp only [add_smul]
  abel

theorem one_add_smul_mul_orth {P Q : Matrix (Fin 3) (Fin 3) ℂ} (h : P * Q = 0) (a b : ℂ) :
    (1 + a • P) * (1 + b • Q) = 1 + a • P + b • Q := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, h, smul_zero,
    add_zero]
  abel

theorem mul_list_sum_zero (P : Matrix (Fin 3) (Fin 3) ℂ) :
    ∀ L : List (Matrix (Fin 3) (Fin 3) ℂ), (∀ Q ∈ L, P * Q = 0) → P * L.sum = 0
  | [], _ => by simp
  | Q :: L, h => by
    rw [List.sum_cons, mul_add, h Q (List.mem_cons.2 (Or.inl rfl)),
      mul_list_sum_zero P L (fun R hR => h R (List.mem_cons_of_mem _ hR)), add_zero]

theorem listprod (c : ℂ) : ∀ L : List (Matrix (Fin 3) (Fin 3) ℂ),
    L.Pairwise (fun P Q => P * Q = 0) →
    matListProd (L.map fun P => 1 + c • P) = 1 + c • L.sum
  | [], _ => by simp [matListProd]
  | P :: L, h => by
    rw [List.pairwise_cons] at h
    simp only [List.map_cons, matListProd, List.sum_cons]
    rw [listprod c L h.2, one_add_smul_mul_orth (mul_list_sum_zero P L h.1), smul_add]
    abel

/-! ### Assembly -/

/-- Complex coordinates of ray `j`. -/
noncomputable def vec (j : Fin 43) : Fin 3 → ℂ := fun k => phi (ray j k)

theorem cdot_vec (j k : Fin 43) : cdot (vec j) (vec k) = phi (rdot (ray j) (ray k)) := by
  simp only [cdot, vec, rdot, dotProduct, Fin.sum_univ_three, Pi.star_apply, map_add, map_mul,
    phi_star]

theorem vec_norm (j : Fin 43) : cdot (vec j) (vec j) ≠ 0 := by
  rw [cdot_vec]; exact phi_ne_zero (ray_norm j)

theorem vec_orth (i : Fin 31) (a b : Fin 3) (h : a ≠ b) :
    cdot (vec (ctx i a)) (vec (ctx i b)) = 0 := by
  rw [cdot_vec, ctx_orth i a b h, map_zero]

/-- Membership of ray `j` in context `i`. -/
def mem (i : Fin 31) (j : Fin 43) : Prop := ∃ a, ctx i a = j

instance (i : Fin 31) (j : Fin 43) : Decidable (mem i j) := by unfold mem; infer_instance

theorem sum_mem {M : Type*} [AddCommMonoid M] (i : Fin 31) (f : Fin 43 → M) :
    (∑ j, if mem i j then f j else 0) = f (ctx i 0) + f (ctx i 1) + f (ctx i 2) := by
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (mem i) = Finset.univ.image (ctx i) := by
    ext j; simp [mem]
  rw [hf, Finset.sum_image (fun a _ b _ h => ctx_inj i a b h), Fin.sum_univ_three]

/-- The linear constraint system: one equation `x_u + x_v + x_w = 1` per context. -/
def S : LinearConstraintSystem 3 where
  m := 31
  n := 43
  hm := by norm_num
  hn := by norm_num
  A := fun i j => if mem i j then 1 else 0
  b := fun _ => 1

theorem classical_aux (x : Fin 43 → ZMod 3)
    (hx : ∀ i : Fin 31, (∑ j : Fin 43, (if mem i j then (1 : ZMod 3) else 0) * x j) = 1) :
    False := by
  apply no_classical x
  intro i
  have h := hx i
  simp only [ite_mul, one_mul, zero_mul] at h
  rw [sum_mem] at h
  exact h

theorem classical : ¬ HasClassicalLCSSol S := by
  rintro ⟨x, hx⟩
  exact classical_aux x hx

noncomputable def c : ℂ := om - 1

noncomputable def U (j : Fin 43) : Matrix (Fin 3) (Fin 3) ℂ := 1 + c • proj (vec j)

theorem U_pow (j : Fin 43) : U j ^ 3 = 1 := by
  have hP := proj_idem (vec_norm j)
  have hc : c + c + c * c + c + (c + c + c * c) * c = 0 := by
    unfold c; linear_combination om_cube
  rw [pow_three', U, one_add_smul_mul hP, one_add_smul_mul hP, hc, zero_smul, add_zero]

theorem U_unitary (j : Fin 43) : IsUnitaryMat 3 (U j) := by
  have hP := proj_idem (vec_norm j)
  have hc : star c + c + star c * c = 0 := by
    unfold c; rw [star_sub, star_one]; linear_combination om_star
  unfold IsUnitaryMat U
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, proj_herm, one_add_smul_mul hP,
    hc, zero_smul, add_zero]

theorem proj_ctx_orth (i : Fin 31) (j k : Fin 43) (hj : mem i j) (hk : mem i k) (hjk : j ≠ k) :
    proj (vec j) * proj (vec k) = 0 := by
  obtain ⟨a, rfl⟩ := hj
  obtain ⟨b, rfl⟩ := hk
  exact proj_orth (vec_orth i a b (fun h => hjk (h ▸ rfl)))

theorem U_comm (i : Fin 31) (j k : Fin 43) (hj : mem i j) (hk : mem i k) :
    U j * U k = U k * U j := by
  by_cases hjk : j = k
  · rw [hjk]
  · unfold U
    rw [one_add_smul_mul_orth (proj_ctx_orth i j k hj hk hjk),
      one_add_smul_mul_orth (proj_ctx_orth i k j hk hj (Ne.symm hjk))]
    abel

/-- `Q i j = P_j` if ray `j` lies in context `i`, else `0`. -/
noncomputable def Q (i : Fin 31) (j : Fin 43) : Matrix (Fin 3) (Fin 3) ℂ :=
  if mem i j then proj (vec j) else 0

theorem Q_orth (i : Fin 31) (j k : Fin 43) (hjk : j ≠ k) : Q i j * Q i k = 0 := by
  unfold Q
  by_cases hj : mem i j
  · by_cases hk : mem i k
    · simp only [hj, hk, ↓reduceIte]; exact proj_ctx_orth i j k hj hk hjk
    · simp only [hk, ↓reduceIte, Matrix.mul_zero]
  · simp only [hj, ↓reduceIte, Matrix.zero_mul]

theorem U_pow_A (i : Fin 31) (j : Fin 43) : U j ^ (S.A i j).val = 1 + c • Q i j := by
  unfold Q
  by_cases hj : mem i j
  · simp only [S, hj, ↓reduceIte]
    rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]; rfl
  · simp only [S, hj, ↓reduceIte]
    rw [show (0 : ZMod 3).val = 0 from rfl, pow_zero, smul_zero, add_zero]

theorem prod_eq (i : Fin 31) :
    matListProd ((List.finRange 43).map fun j => U j ^ (S.A i j).val) =
      (om ^ (S.b i).val) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hmap : ((List.finRange 43).map fun j => U j ^ (S.A i j).val) =
      ((List.finRange 43).map (Q i)).map (fun P => 1 + c • P) := by
    rw [List.map_map]
    exact List.map_congr_left (fun j _ => U_pow_A i j)
  have hpw : ((List.finRange 43).map (Q i)).Pairwise (fun P Q => P * Q = 0) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange 43).imp (fun h => Q_orth i _ _ h)
  have hsum : ((List.finRange 43).map (Q i)).sum = 1 := by
    rw [← Fin.sum_univ_def]
    unfold Q
    rw [sum_mem]
    exact proj_complete _ _ _ (vec_norm _) (vec_norm _) (vec_norm _)
      (vec_orth i 0 1 (by decide)) (vec_orth i 0 2 (by decide)) (vec_orth i 1 2 (by decide))
  rw [hmap, listprod c _ hpw, hsum, show (S.b i).val = 1 from rfl, pow_one]
  unfold c
  rw [sub_smul, one_smul]
  abel

theorem comm_A (i : Fin 31) (j k : Fin 43) (hj : S.A i j ≠ 0) (hk : S.A i k ≠ 0) :
    U j * U k = U k * U j := by
  have hj' : mem i j := by
    by_contra h; exact hj (by simp only [S, h, ↓reduceIte])
  have hk' : mem i k := by
    by_contra h; exact hk (by simp only [S, h, ↓reduceIte])
  exact U_comm i j k hj' hk'

theorem quantum : HasFinDimQuantumLCSSol (le_refl 3) S :=
  ⟨3, by norm_num, fun j => U j, U_unitary, U_pow, comm_A, prod_eq⟩

end BR.QC0105

open Boundless.Problems.Curated.OddDimensionQuantumLCS in
theorem BR.solution : Goal :=
  ⟨3, le_refl 3, BR.QC0105.S, ⟨1, rfl⟩, BR.QC0105.quantum, BR.QC0105.classical⟩
