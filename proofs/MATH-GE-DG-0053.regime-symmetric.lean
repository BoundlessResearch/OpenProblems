import Boundless.Problems.Curated.AffinePlank
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Convex.Combination

open scoped Matrix BigOperators RealInnerProductSpace
open Boundless.Problems.Curated.AffinePlank

namespace Wave12AffinePlankSymmetric

private lemma bang_symmetric_lemma {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hsym : H.IsSymm) (hdiag : ∀ i, H i i = 1) (θ μ : Fin N → ℝ) (hθ : ∀ i, 0 ≤ θ i) :
    ∃ ε : Fin N → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i, θ i ≤ |∑ j, H i j * (ε j * θ j) - μ i| := by
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  let Φ : (Fin N → Bool) → ℝ := fun s =>
    (∑ i, ∑ j, H i j * (sgn (s i) * θ i) * (sgn (s j) * θ j)) -
      2 * ∑ i, (sgn (s i) * θ i) * μ i
  obtain ⟨s, -, hsmax⟩ := Finset.exists_max_image Finset.univ Φ Finset.univ_nonempty
  refine ⟨fun i => sgn (s i), fun i => by cases h : s i <;> simp [sgn, h], fun k => ?_⟩
  let s' : Fin N → Bool := Function.update s k (!s k)
  have hle : Φ s' ≤ Φ s := hsmax s' (Finset.mem_univ s')
  let a : Fin N → ℝ := fun i => sgn (s i) * θ i
  let a' : Fin N → ℝ := fun i => sgn (s' i) * θ i
  have ha'_k : a' k = -a k := by
    dsimp [a, a', s', sgn]
    simp only [Function.update_self]
    cases s k <;> simp
  have ha'_ne : ∀ i, i ≠ k → a' i = a i := by
    intro i hi
    dsimp [a, a', s']
    simp [Function.update_of_ne hi]
  have hquad_diff :
      (∑ i, ∑ j, H i j * a i * a j) - (∑ i, ∑ j, H i j * a' i * a' j) =
        4 * a k * ∑ j ∈ Finset.univ.erase k, H k j * a j := by
    have hsplit : ∀ f : Fin N → ℝ,
        (∑ i, ∑ j, H i j * f i * f j) =
          H k k * f k * f k +
          2 * f k * (∑ j ∈ Finset.univ.erase k, H k j * f j) +
          ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, H i j * f i * f j := by
      intro f
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hinner : ∀ i ∈ Finset.univ.erase k,
          (∑ j, H i j * f i * f j) =
            H i k * f i * f k + ∑ j ∈ Finset.univ.erase k, H i j * f i * f j :=
        fun i _ => (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hrow : ∑ j ∈ Finset.univ.erase k, H k j * f k * f j =
          f k * ∑ j ∈ Finset.univ.erase k, H k j * f j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hcol : ∑ i ∈ Finset.univ.erase k, H i k * f i * f k =
          f k * ∑ j ∈ Finset.univ.erase k, H k j * f j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hki : H i k = H k i := by simpa using (congrFun (congrFun hsym i) k).symm
        rw [hki]; ring
      rw [hrow, hcol]
      ring
    rw [hsplit a, hsplit a']
    have hsum1 : ∑ j ∈ Finset.univ.erase k, H k j * a' j =
        ∑ j ∈ Finset.univ.erase k, H k j * a j :=
      Finset.sum_congr rfl fun j hj => by rw [ha'_ne j (Finset.ne_of_mem_erase hj)]
    have hsum2 :
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, H i j * a' i * a' j =
        ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, H i j * a i * a j := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [ha'_ne i (Finset.ne_of_mem_erase hi), ha'_ne j (Finset.ne_of_mem_erase hj)]
    rw [hsum1, hsum2, ha'_k]
    ring
  have hlin_diff :
      (∑ i, a i * μ i) - (∑ i, a' i * μ i) = 2 * a k * μ k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have heq : ∑ i ∈ Finset.univ.erase k, a' i * μ i =
        ∑ i ∈ Finset.univ.erase k, a i * μ i :=
      Finset.sum_congr rfl fun i hi => by rw [ha'_ne i (Finset.ne_of_mem_erase hi)]
    rw [heq, ha'_k]
    ring
  have hdiff : Φ s - Φ s' =
      4 * a k * ((∑ j ∈ Finset.univ.erase k, H k j * a j) - μ k) := by
    change ((∑ i, ∑ j, H i j * a i * a j) - 2 * ∑ i, a i * μ i) -
      ((∑ i, ∑ j, H i j * a' i * a' j) - 2 * ∑ i, a' i * μ i) = _
    linarith [hquad_diff, hlin_diff]
  let S : ℝ := ∑ j, H k j * a j - μ k
  have hS : (∑ j ∈ Finset.univ.erase k, H k j * a j) - μ k = S - a k := by
    dsimp [S]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hdiag k, one_mul]
    ring
  have h0 : 0 ≤ 4 * a k * (S - a k) := by
    rw [← hS, ← hdiff]
    linarith
  have hsq : a k * a k ≤ a k * S := by nlinarith
  have habs_a : |a k| = θ k := by
    dsimp [a, sgn]
    rw [abs_mul, abs_of_nonneg (hθ k)]
    cases s k <;> simp
  have ha_sq : a k * a k = θ k * θ k := by
    have : a k * a k = |a k| * |a k| := by rw [← sq, ← sq, sq_abs]
    rw [this, habs_a]
  by_cases hθ0 : θ k = 0
  · rw [hθ0]; exact abs_nonneg _
  · have hpos : 0 < θ k := lt_of_le_of_ne (hθ k) (Ne.symm hθ0)
    have hmul : θ k * θ k ≤ θ k * |S| := by
      calc θ k * θ k = a k * a k := ha_sq.symm
        _ ≤ a k * S := hsq
        _ ≤ |a k * S| := le_abs_self _
        _ = |a k| * |S| := abs_mul _ _
        _ = θ k * |S| := by rw [habs_a]
    exact le_of_mul_le_mul_left hmul hpos

private def IsOrth {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  Uᵀ * U = 1

private lemma isOrth_one {N : ℕ} : IsOrth (1 : Matrix (Fin N) (Fin N) ℝ) := by
  simp [IsOrth]

private lemma IsOrth.mul_transpose {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ} (hU : IsOrth U) :
    U * Uᵀ = 1 := by
  have hdet : U.det ≠ 0 := by
    intro h0
    have h1 : (Uᵀ * U).det = 1 := by rw [hU, Matrix.det_one]
    rw [Matrix.det_mul, h0, mul_zero] at h1
    norm_num at h1
  have hinv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hdet)
  have hUt : Uᵀ = U⁻¹ := by
    calc Uᵀ = Uᵀ * (U * U⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (Uᵀ * U) * U⁻¹ := by rw [Matrix.mul_assoc]
      _ = U⁻¹ := by rw [hU, Matrix.one_mul]
  rw [hUt, hinv]

private lemma IsOrth.transpose {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ} (hU : IsOrth U) :
    IsOrth Uᵀ := by
  simpa [IsOrth] using hU.mul_transpose

private lemma IsOrth.mul {N : ℕ} {U V : Matrix (Fin N) (Fin N) ℝ}
    (hU : IsOrth U) (hV : IsOrth V) : IsOrth (U * V) := by
  dsimp [IsOrth] at hU hV ⊢
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U V, hU,
    Matrix.one_mul, hV]

private lemma isOrth_eigenvectorUnitary {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) : IsOrth (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) := by
  have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  simpa [IsOrth, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma spectral_real {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

private lemma isSymm_of_isHermitian {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) : A.IsSymm := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hA

private lemma transpose_mul_self_posSemidef {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (Aᵀ * A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  · have h1 : star x ⬝ᵥ (Aᵀ * A).mulVec x = (A.mulVec x) ⬝ᵥ (A.mulVec x) := by
      simp only [star_trivial]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private lemma posSemidef_smul_real {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosSemidef) {c : ℝ} (hc : 0 ≤ c) : (c • H).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hH ⊢
  refine ⟨?_, fun x => ?_⟩
  · have hh : Hᵀ = H := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_smul, hh]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (hH.2 x)

private lemma mul_transpose_posSemidef {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    (B * Bᵀ).PosSemidef := by
  simpa using transpose_mul_self_posSemidef Bᵀ

private noncomputable def sqrtPSD {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (hS : S.PosSemidef) : Matrix (Fin N) (Fin N) ℝ :=
  (hS.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
    Matrix.diagonal (fun i => Real.sqrt (hS.isHermitian.eigenvalues i)) *
    (hS.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ

private lemma sqrtPSD_transpose {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (hS : S.PosSemidef) :
    (sqrtPSD S hS)ᵀ = sqrtPSD S hS := by
  dsimp [sqrtPSD]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma sqrtPSD_mul_self {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (hS : S.PosSemidef) :
    sqrtPSD S hS * sqrtPSD S hS = S := by
  let U : Matrix (Fin N) (Fin N) ℝ := hS.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => Real.sqrt (hS.isHermitian.eigenvalues i))
  have hU : Uᵀ * U = 1 := isOrth_eigenvectorUnitary hS.isHermitian
  calc sqrtPSD S hS * sqrtPSD S hS
      = U * D * (Uᵀ * U) * D * Uᵀ := by simp [sqrtPSD, U, D, Matrix.mul_assoc]
    _ = U * (D * D) * Uᵀ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal hS.isHermitian.eigenvalues * Uᵀ := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        exact Real.mul_self_sqrt (hS.eigenvalues_nonneg i)
    _ = S := (spectral_real hS.isHermitian).symm

private lemma sqrtPSD_posSemidef {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (hS : S.PosSemidef) :
    (sqrtPSD S hS).PosSemidef := by
  let U : Matrix (Fin N) (Fin N) ℝ := hS.isHermitian.eigenvectorUnitary
  let R := Matrix.diagonal (fun i => Real.sqrt (Real.sqrt (hS.isHermitian.eigenvalues i))) * Uᵀ
  have hR : Rᵀ * R = sqrtPSD S hS := by
    dsimp [R, sqrtPSD]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc]
    congr 2
    congr 1; ext i
    exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
  rw [← hR]
  exact transpose_mul_self_posSemidef R

private lemma sqrtPSD_trace {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (hS : S.PosSemidef) :
    (sqrtPSD S hS).trace = ∑ i, Real.sqrt (hS.isHermitian.eigenvalues i) := by
  dsimp only [sqrtPSD]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    isOrth_eigenvectorUnitary hS.isHermitian, Matrix.one_mul, Matrix.trace_diagonal]

private lemma inner_eq_sum_ofLp {N : ℕ} (x y : E N) :
    ⟪x, y⟫ = ∑ i, x.ofLp i * y.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

private lemma sqrtPSD_mulVec_eigenvectorBasis {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (hS : S.PosSemidef) (k : Fin N) :
    (sqrtPSD S hS).mulVec (hS.isHermitian.eigenvectorBasis k).ofLp =
      Real.sqrt (hS.isHermitian.eigenvalues k) • (hS.isHermitian.eigenvectorBasis k).ofLp := by
  let U : Matrix (Fin N) (Fin N) ℝ := hS.isHermitian.eigenvectorUnitary
  let u := hS.isHermitian.eigenvectorBasis
  have hUtu : Uᵀ.mulVec (u k).ofLp = fun i => if i = k then 1 else 0 := by
    ext i
    have horth := u.orthonormal
    have hinner : ⟪u i, u k⟫ = if i = k then 1 else 0 := by
      by_cases hik : i = k
      · subst hik; simp [horth.1 i]
      · simp [hik, horth.2 hik]
    rw [← hinner, inner_eq_sum_ofLp]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [U]
    rw [Matrix.IsHermitian.eigenvectorUnitary_apply]
  dsimp only [sqrtPSD]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hstep : (hS.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ.mulVec
      (hS.isHermitian.eigenvectorBasis k).ofLp = fun i => if i = k then 1 else 0 := hUtu
  rw [hstep]
  ext r
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [Matrix.IsHermitian.eigenvectorUnitary_apply, mul_comm]
  · intro b _ hbk; simp [hbk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma frob_cs {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℝ) :
    (∑ i, ∑ j, X i j * Y i j) ^ 2 ≤
      (∑ i, ∑ j, (X i j) ^ 2) * (∑ i, ∑ j, (Y i j) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
    (fun p => X p.1 p.2) (fun p => Y p.1 p.2)
  simpa [Fintype.sum_prod_type] using h

private lemma sum_sq_eq_trace_mul_transpose {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) :
    (∑ i, ∑ j, (X i j) ^ 2) = (X * Xᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma polar_decomp {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    ∃ U : Matrix (Fin N) (Fin N) ℝ,
      IsOrth U ∧ B * U = sqrtPSD (B * Bᵀ) (mul_transpose_posSemidef B) := by
  classical
  let S := B * Bᵀ
  have hS : S.PosSemidef := mul_transpose_posSemidef B
  let u := hS.isHermitian.eigenvectorBasis
  let lam := hS.isHermitian.eigenvalues
  let P : Finset (Fin N) := Finset.univ.filter (fun i => 0 < lam i)
  let v0 : Fin N → E N := fun i =>
    WithLp.toLp 2 ((Real.sqrt (lam i))⁻¹ • (Bᵀ.mulVec (u i).ofLp))
  have hv0_inner : ∀ i ∈ P, ∀ j ∈ P, ⟪v0 i, v0 j⟫ = if i = j then 1 else 0 := by
    intro i hi j hj
    have hli : 0 < lam i := (Finset.mem_filter.mp hi).2
    have hlj : 0 < lam j := (Finset.mem_filter.mp hj).2
    rw [inner_eq_sum_ofLp]
    have hdot : ∑ r, (Bᵀ.mulVec (u i).ofLp r) * (Bᵀ.mulVec (u j).ofLp r) =
        lam j * (if i = j then 1 else 0) := by
      have h1 : (Bᵀ.mulVec (u i).ofLp) ⬝ᵥ (Bᵀ.mulVec (u j).ofLp) =
          (u i).ofLp ⬝ᵥ (S.mulVec (u j).ofLp) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
          Matrix.mulVec_mulVec, dotProduct_comm]
      have h2 : S.mulVec (u j).ofLp = lam j • (u j).ofLp :=
        hS.isHermitian.mulVec_eigenvectorBasis j
      have horth := u.orthonormal
      have h3 : ⟪u i, u j⟫ = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · subst hij; simp [horth.1 i]
        · simp [hij, horth.2 hij]
      rw [← h3, inner_eq_sum_ofLp]
      change (Bᵀ.mulVec (u i).ofLp) ⬝ᵥ (Bᵀ.mulVec (u j).ofLp) = _
      rw [h1, h2, dotProduct_smul, smul_eq_mul]
      rfl
    have hfactor : ∑ r, (v0 i).ofLp r * (v0 j).ofLp r =
        (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam j))⁻¹ *
          ∑ r, (Bᵀ.mulVec (u i).ofLp r) * (Bᵀ.mulVec (u j).ofLp r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [v0]; ring
    rw [hfactor, hdot]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hsq : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
        Real.mul_self_sqrt (le_of_lt hli)
      have hne : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hli)
      field_simp [hne]
      linarith
    · simp [hij]
  have hv0_inj : Set.InjOn v0 (P : Set (Fin N)) := by
    intro i hi j hj heq
    by_contra hne
    have h1 := hv0_inner i hi i hi
    have h2 := hv0_inner i hi j hj
    simp only [↓reduceIte] at h1
    simp only [hne, ↓reduceIte] at h2
    rw [heq] at h1 h2
    linarith
  let Sv : Set (E N) := v0 '' (P : Set (Fin N))
  have hSv_orth : Orthonormal ℝ (Subtype.val : Sv → E N) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, ⟨i, hi, rfl⟩⟩ ⟨_, ⟨j, hj, rfl⟩⟩
    have h := hv0_inner i hi j hj
    by_cases hij : i = j
    · subst hij; simpa using h
    · have hne : (⟨v0 i, ⟨i, hi, rfl⟩⟩ : Sv) ≠ ⟨v0 j, ⟨j, hj, rfl⟩⟩ := fun e =>
        hij (hv0_inj hi hj (congrArg Subtype.val e))
      simpa [hij, hne] using h
  obtain ⟨uset, b, hSv_sub, hb_val⟩ := hSv_orth.exists_orthonormalBasis_extension
  have hus_card : uset.card = N := by
    have h1 := Module.finrank_eq_card_basis b.toBasis
    have h2 : Module.finrank ℝ (E N) = N := by simp
    rw [h2, Fintype.card_coe] at h1
    exact h1.symm
  have hsub_fin : P.image v0 ⊆ uset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact hSv_sub ⟨i, hi, rfl⟩
  have hcard_img : (P.image v0).card = P.card := Finset.card_image_of_injOn hv0_inj
  have hcard_rem : (Finset.univ \ P).card = (uset \ P.image v0).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P)
    have h2 := Finset.card_sdiff_add_card_eq_card hsub_fin
    rw [Finset.card_fin] at h1
    rw [hus_card, hcard_img] at h2
    omega
  let erem : (Finset.univ \ P : Finset (Fin N)) ≃ (uset \ P.image v0 : Finset (E N)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard_rem)
  let w : Fin N → E N := fun i =>
    if hi : i ∈ P then v0 i else (erem ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).1
  have hw_mem : ∀ i, w i ∈ uset := by
    intro i
    by_cases hi : i ∈ P
    · simp only [w, hi, ↓reduceDIte]
      exact hsub_fin (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    · simp only [w, hi, ↓reduceDIte]
      exact (Finset.mem_sdiff.mp (erem ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).1
  have hw_inj : Function.Injective w := by
    intro i j hij
    by_cases hi : i ∈ P <;> by_cases hj : j ∈ P
    · simp only [w, hi, hj, ↓reduceDIte] at hij
      exact hv0_inj hi hj hij
    · exfalso
      simp only [w, hi, hj, ↓reduceDIte] at hij
      have hnot := (Finset.mem_sdiff.mp
        (erem ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩).2).2
      exact hnot (hij ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    · exfalso
      simp only [w, hi, hj, ↓reduceDIte] at hij
      have hnot := (Finset.mem_sdiff.mp
        (erem ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩).2).2
      exact hnot (hij.symm ▸ Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    · simp only [w, hi, hj, ↓reduceDIte] at hij
      have := erem.injective (Subtype.ext hij)
      exact congrArg Subtype.val this
  have hw_orth : ∀ i j, ⟪w i, w j⟫ = if i = j then 1 else 0 := by
    intro i j
    have hb_eq : ∀ k, b ⟨w k, hw_mem k⟩ = w k := fun k => by
      have := congrFun hb_val ⟨w k, hw_mem k⟩
      simpa using this
    rw [← hb_eq i, ← hb_eq j]
    have horth := b.orthonormal
    by_cases hij : i = j
    · subst hij; simp [horth.1]
    · have hne : (⟨w i, hw_mem i⟩ : uset) ≠ ⟨w j, hw_mem j⟩ := fun e =>
        hij (hw_inj (congrArg Subtype.val e))
      simp [hij, horth.2 hne]
  let U : Matrix (Fin N) (Fin N) ℝ := fun r s => ∑ i, (w i).ofLp r * (u i).ofLp s
  have hU_orth : IsOrth U := by
    ext a b
    have hE := (isOrth_eigenvectorUnitary hS.isHermitian).mul_transpose
    have hEab : ∑ i, (u i).ofLp a * (u i).ofLp b = (1 : Matrix (Fin N) (Fin N) ℝ) a b := by
      have h := congrFun (congrFun hE a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply] using h
    rw [← hEab]
    change ∑ r, (∑ i, (w i).ofLp r * (u i).ofLp a) * (∑ j, (w j).ofLp r * (u j).ofLp b) = _
    calc ∑ r, (∑ i, (w i).ofLp r * (u i).ofLp a) * (∑ j, (w j).ofLp r * (u j).ofLp b)
        = ∑ r, ∑ i, ∑ j, (w i).ofLp r * (w j).ofLp r * ((u i).ofLp a * (u j).ofLp b) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, (∑ r, (w i).ofLp r * (w j).ofLp r) * ((u i).ofLp a * (u j).ofLp b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ((u i).ofLp a * (u j).ofLp b) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← inner_eq_sum_ofLp, hw_orth i j]
      _ = ∑ i, (u i).ofLp a * (u i).ofLp b := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
  have hU_mulVec : ∀ k, U.mulVec (u k).ofLp = (w k).ofLp := by
    intro k
    ext r
    simp only [Matrix.mulVec, dotProduct, U]
    have horth := u.orthonormal
    calc ∑ s, (∑ i, (w i).ofLp r * (u i).ofLp s) * (u k).ofLp s
        = ∑ i, (w i).ofLp r * ∑ s, (u i).ofLp s * (u k).ofLp s := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
      _ = ∑ i, (w i).ofLp r * (if i = k then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← inner_eq_sum_ofLp]
          by_cases hik : i = k
          · subst hik; simp [horth.1 i]
          · simp [hik, horth.2 hik]
      _ = (w k).ofLp r := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [hik]
          · intro hk; exact absurd (Finset.mem_univ k) hk
  have hBU_mulVec : ∀ k, (B * U).mulVec (u k).ofLp =
      (sqrtPSD S hS).mulVec (u k).ofLp := by
    intro k
    rw [sqrtPSD_mulVec_eigenvectorBasis S hS k, ← Matrix.mulVec_mulVec, hU_mulVec k]
    by_cases hk : k ∈ P
    · have hlk : 0 < lam k := (Finset.mem_filter.mp hk).2
      have hwk : w k = v0 k := by simp [w, hk]
      rw [hwk]
      change B.mulVec ((Real.sqrt (lam k))⁻¹ • (Bᵀ.mulVec (u k).ofLp)) = _
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      have hS_uk : (B * Bᵀ).mulVec (u k).ofLp = lam k • (u k).ofLp :=
        hS.isHermitian.mulVec_eigenvectorBasis k
      rw [hS_uk, smul_smul]
      congr 1
      have hsq : Real.sqrt (lam k) * Real.sqrt (lam k) = lam k :=
        Real.mul_self_sqrt (le_of_lt hlk)
      have hne : Real.sqrt (lam k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlk)
      field_simp [hne]
      linarith
    · have hlk0 : lam k = 0 := le_antisymm
        (not_lt.mp (fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)))
        (hS.eigenvalues_nonneg k)
      change B.mulVec (w k).ofLp = Real.sqrt (lam k) • (u k).ofLp
      rw [hlk0, Real.sqrt_zero, zero_smul]
      let z : E N := WithLp.toLp 2 (B.mulVec (w k).ofLp)
      have hz_orth : ∀ i, ⟪u i, z⟫ = 0 := by
        intro i
        rw [inner_eq_sum_ofLp]
        change (u i).ofLp ⬝ᵥ (B.mulVec (w k).ofLp) = 0
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        by_cases hi : i ∈ P
        · have hli : 0 < lam i := (Finset.mem_filter.mp hi).2
          have hwi : w i = v0 i := by simp [w, hi]
          have hne : i ≠ k := fun h => hk (h ▸ hi)
          have h1 : Bᵀ.mulVec (u i).ofLp = Real.sqrt (lam i) • (v0 i).ofLp := by
            ext r; simp [v0]
            have hpos : Real.sqrt (lam i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hli)
            field_simp [hpos]
          rw [h1, smul_dotProduct, smul_eq_mul]
          have h2 : (v0 i).ofLp ⬝ᵥ (w k).ofLp = ⟪w i, w k⟫ := by
            rw [hwi, inner_eq_sum_ofLp]; rfl
          rw [h2, hw_orth i k]
          simp [hne]
        · have hli0 : lam i = 0 := le_antisymm
            (not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
            (hS.eigenvalues_nonneg i)
          have hnorm : ∑ r, (Bᵀ.mulVec (u i).ofLp r) ^ 2 = 0 := by
            have h1 : (Bᵀ.mulVec (u i).ofLp) ⬝ᵥ (Bᵀ.mulVec (u i).ofLp) =
                (u i).ofLp ⬝ᵥ (S.mulVec (u i).ofLp) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
                Matrix.mulVec_mulVec, dotProduct_comm]
            have h2 : S.mulVec (u i).ofLp = 0 := by
              rw [hS.isHermitian.mulVec_eigenvectorBasis i]
              change lam i • (u i).ofLp = 0
              rw [hli0, zero_smul]
            have h3 : (Bᵀ.mulVec (u i).ofLp) ⬝ᵥ (Bᵀ.mulVec (u i).ofLp) = 0 := by
              rw [h1, h2, dotProduct_zero]
            simpa [dotProduct, sq] using h3
          have hzero : ∀ r, Bᵀ.mulVec (u i).ofLp r = 0 := by
            intro r
            have hsq0 : (Bᵀ.mulVec (u i).ofLp r) ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).mp hnorm r
                (Finset.mem_univ r)
            exact sq_eq_zero_iff.mp hsq0
          simp [dotProduct, hzero]
      have hz0 : z = 0 := by
        rw [← u.sum_repr z]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [u.repr_apply_apply, hz_orth i, zero_smul]
      ext r
      simpa [z] using congrArg (fun x : E N => x.ofLp r) hz0
  refine ⟨U, hU_orth, ?_⟩
  let E_u : Matrix (Fin N) (Fin N) ℝ := hS.isHermitian.eigenvectorUnitary
  have hmul_eq : (B * U) * E_u = sqrtPSD S hS * E_u := by
    ext r k
    have h := congrFun (hBU_mulVec k) r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, E_u,
      Matrix.IsHermitian.eigenvectorUnitary_apply] using h
  have hE_orth := (isOrth_eigenvectorUnitary hS.isHermitian).mul_transpose
  calc B * U = (B * U) * (E_u * E_uᵀ) := by rw [hE_orth, Matrix.mul_one]
    _ = ((B * U) * E_u) * E_uᵀ := by rw [← Matrix.mul_assoc]
    _ = (sqrtPSD S hS * E_u) * E_uᵀ := by rw [hmul_eq]
    _ = sqrtPSD S hS * (E_u * E_uᵀ) := by rw [Matrix.mul_assoc]
    _ = sqrtPSD S hS := by rw [hE_orth, Matrix.mul_one]

private noncomputable def nucNorm {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (sqrtPSD (B * Bᵀ) (mul_transpose_posSemidef B)).trace

private lemma nucNorm_nonneg {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ nucNorm B := by
  dsimp [nucNorm]
  rw [sqrtPSD_trace]
  exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

private lemma trace_posSemidef_mul_orth_le {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosSemidef) {V : Matrix (Fin N) (Fin N) ℝ} (hV : IsOrth V) :
    (H * V).trace ≤ H.trace := by
  let T := sqrtPSD H hH
  have hT_sym : Tᵀ = T := sqrtPSD_transpose H hH
  have hT_sq : T * T = H := sqrtPSD_mul_self H hH
  have htr : (H * V).trace = ∑ i, ∑ j, T i j * (T * V)ᵀ i j := by
    rw [← hT_sq, Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hX : ∑ i, ∑ j, (T i j) ^ 2 = H.trace := by
    rw [sum_sq_eq_trace_mul_transpose, hT_sym, hT_sq]
  have hY : ∑ i, ∑ j, ((T * V)ᵀ i j) ^ 2 = H.trace := by
    calc ∑ i, ∑ j, ((T * V)ᵀ i j) ^ 2
        = ∑ j, ∑ i, ((T * V) j i) ^ 2 := by rw [Finset.sum_comm]; rfl
      _ = ((T * V) * (T * V)ᵀ).trace := sum_sq_eq_trace_mul_transpose (T * V)
      _ = (T * (V * Vᵀ) * Tᵀ).trace := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = H.trace := by rw [hV.mul_transpose, Matrix.mul_one, hT_sym, hT_sq]
  have hcs := frob_cs T (T * V)ᵀ
  rw [← htr, hX, hY] at hcs
  have htr_nonneg : 0 ≤ H.trace := by
    rw [← hX]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  nlinarith [sq_nonneg ((H * V).trace - H.trace)]

private lemma trace_mul_orth_le_nucNorm {N : ℕ} (B V : Matrix (Fin N) (Fin N) ℝ)
    (hV : IsOrth V) : (B * V).trace ≤ nucNorm B := by
  obtain ⟨U, hU, hBU⟩ := polar_decomp B
  let H := sqrtPSD (B * Bᵀ) (mul_transpose_posSemidef B)
  have hB : B = H * Uᵀ := by
    calc B = B * (U * Uᵀ) := by rw [hU.mul_transpose, Matrix.mul_one]
      _ = (B * U) * Uᵀ := by rw [Matrix.mul_assoc]
      _ = H * Uᵀ := by rw [hBU]
  have hBV : B * V = H * (Uᵀ * V) := by rw [hB, Matrix.mul_assoc]
  rw [hBV]
  exact trace_posSemidef_mul_orth_le (sqrtPSD_posSemidef _ _) (hU.transpose.mul hV)

private lemma nucNorm_eq_trace_of_posSemidef {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosSemidef) : nucNorm H = H.trace := by
  apply le_antisymm
  · obtain ⟨U, hU, hHU⟩ := polar_decomp H
    have h1 : nucNorm H = (H * U).trace := by dsimp [nucNorm]; rw [hHU]
    rw [h1]
    exact trace_posSemidef_mul_orth_le hH hU
  · have h := trace_mul_orth_le_nucNorm H 1 isOrth_one
    simpa using h

private lemma nucNorm_add_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    nucNorm (A + B) ≤ nucNorm A + nucNorm B := by
  obtain ⟨U, hU, hUeq⟩ := polar_decomp (A + B)
  have h1 : nucNorm (A + B) = ((A + B) * U).trace := by dsimp [nucNorm]; rw [hUeq]
  rw [h1, Matrix.add_mul, Matrix.trace_add]
  exact add_le_add (trace_mul_orth_le_nucNorm A U hU) (trace_mul_orth_le_nucNorm B U hU)

private lemma nucNorm_smul {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (B : Matrix (Fin N) (Fin N) ℝ) :
    nucNorm (c • B) = c * nucNorm B := by
  apply le_antisymm
  · obtain ⟨U, hU, hUeq⟩ := polar_decomp (c • B)
    have h1 : nucNorm (c • B) = ((c • B) * U).trace := by
      unfold nucNorm; rw [← hUeq]
    rw [h1, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (trace_mul_orth_le_nucNorm B U hU) hc
  · obtain ⟨U, hU, hUeq⟩ := polar_decomp B
    have h1 : c * nucNorm B = ((c • B) * U).trace := by
      unfold nucNorm
      rw [← hUeq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [h1]
    exact trace_mul_orth_le_nucNorm (c • B) U hU

private lemma nucNorm_mul_orth {N : ℕ} (B U : Matrix (Fin N) (Fin N) ℝ) (hU : IsOrth U) :
    nucNorm (B * U) = nucNorm B := by
  apply le_antisymm
  · obtain ⟨V, hV, hVeq⟩ := polar_decomp (B * U)
    have h1 : nucNorm (B * U) = (B * (U * V)).trace := by
      unfold nucNorm; rw [← Matrix.mul_assoc, hVeq]
    rw [h1]
    exact trace_mul_orth_le_nucNorm B (U * V) (hU.mul hV)
  · obtain ⟨V, hV, hVeq⟩ := polar_decomp B
    have h1 : nucNorm B = ((B * U) * (Uᵀ * V)).trace := by
      unfold nucNorm
      rw [Matrix.mul_assoc B U (Uᵀ * V), ← Matrix.mul_assoc U Uᵀ V, hU.mul_transpose,
        Matrix.one_mul, hVeq]
    rw [h1]
    exact trace_mul_orth_le_nucNorm (B * U) (Uᵀ * V) (hU.transpose.mul hV)

private lemma nucNorm_neg {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    nucNorm (-B) = nucNorm B := by
  have hneg1 : IsOrth (-(1 : Matrix (Fin N) (Fin N) ℝ)) := by simp [IsOrth]
  have hmul : -B = B * -(1 : Matrix (Fin N) (Fin N) ℝ) := by simp
  rw [hmul, nucNorm_mul_orth B _ hneg1]

private lemma nucNorm_le_frob {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) :
    nucNorm B ≤ Real.sqrt N * Real.sqrt (∑ i, ∑ j, (B i j) ^ 2) := by
  obtain ⟨U, hU, hUeq⟩ := polar_decomp B
  have h1 : nucNorm B = ∑ i, ∑ j, B i j * Uᵀ i j := by
    dsimp [nucNorm]; rw [← hUeq]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hU_sq : ∑ i, ∑ j, (Uᵀ i j) ^ 2 = (N : ℝ) := by
    rw [sum_sq_eq_trace_mul_transpose, Matrix.transpose_transpose, hU]
    simp [Matrix.trace]
  have hcs := frob_cs B Uᵀ
  rw [← h1, hU_sq] at hcs
  have h2 : (nucNorm B) ^ 2 ≤ (N : ℝ) * ∑ i, ∑ j, (B i j) ^ 2 := by linarith
  rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
  exact Real.le_sqrt_of_sq_le h2

private lemma abs_nucNorm_sub_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    |nucNorm A - nucNorm B| ≤ Real.sqrt N * Real.sqrt (∑ i, ∑ j, (A i j - B i j) ^ 2) := by
  have h1 : nucNorm A - nucNorm B ≤ nucNorm (A - B) := by
    have := nucNorm_add_le (A - B) B
    rw [sub_add_cancel] at this
    linarith
  have h2 : nucNorm B - nucNorm A ≤ nucNorm (A - B) := by
    have := nucNorm_add_le (B - A) A
    rw [sub_add_cancel] at this
    have hneg : nucNorm (B - A) = nucNorm (A - B) := by
      rw [← nucNorm_neg (B - A)]; congr 1; exact neg_sub B A
    linarith
  have habs : |nucNorm A - nucNorm B| ≤ nucNorm (A - B) := abs_sub_le_iff.mpr ⟨h1, h2⟩
  exact habs.trans (nucNorm_le_frob (A - B))

private lemma continuous_nucNorm_comp {N : ℕ} {α : Type*} [TopologicalSpace α]
    {g : α → Matrix (Fin N) (Fin N) ℝ} (hg : ∀ i j, Continuous (fun a => g a i j)) :
    Continuous (fun a => nucNorm (g a)) := by
  rw [continuous_iff_continuousAt]
  intro a0
  rw [Metric.continuousAt_iff']
  intro ε hε
  let M : ℝ := Real.sqrt N * (N : ℝ) + 1
  have hMpos : 0 < M := by positivity
  let U : Set α := ⋂ i : Fin N, ⋂ j : Fin N, {a | |g a i j - g a0 i j| < ε / M}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt ((hg i j).sub continuous_const).abs continuous_const
  have ha0_mem : a0 ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
    intro _ _; exact div_pos hε hMpos
  filter_upwards [hU_open.mem_nhds ha0_mem] with a ha
  rw [Real.dist_eq]
  have hentry : ∀ i j, |g a i j - g a0 i j| < ε / M := by
    intro i j
    have := Set.mem_iInter.mp (Set.mem_iInter.mp ha i) j
    exact this
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (g a i j - g a0 i j) ^ 2 ≤
      ((N : ℝ) * (ε / M)) ^ 2 := by
    have hterm : ∀ i j : Fin N, (g a i j - g a0 i j) ^ 2 ≤ (ε / M) ^ 2 := by
      intro i j
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (g a i j - g a0 i j), hentry i j])
        (le_of_lt (hentry i j))
    calc ∑ i : Fin N, ∑ j : Fin N, (g a i j - g a0 i j) ^ 2
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, (ε / M) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = ((N : ℝ) * (ε / M)) ^ 2 := by simp; ring
  have hsqrt : Real.sqrt (∑ i, ∑ j, (g a i j - g a0 i j) ^ 2) ≤ (N : ℝ) * (ε / M) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (N : ℝ) * (ε / M))]
    exact Real.sqrt_le_sqrt hsum
  calc |nucNorm (g a) - nucNorm (g a0)|
      ≤ Real.sqrt N * Real.sqrt (∑ i, ∑ j, (g a i j - g a0 i j) ^ 2) :=
        abs_nucNorm_sub_le (g a) (g a0)
    _ ≤ Real.sqrt N * ((N : ℝ) * (ε / M)) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = (Real.sqrt N * (N : ℝ)) / M * ε := by ring
    _ < 1 * ε := by
        apply mul_lt_mul_of_pos_right _ hε
        rw [div_lt_one hMpos]
        dsimp [M]; linarith
    _ = ε := one_mul ε

private lemma abs_diag_le_nucNorm {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    |B i i| ≤ nucNorm B := by
  let s : Fin N → ℝ := fun j => if 0 ≤ B j j then 1 else -1
  let D := Matrix.diagonal s
  have hD : IsOrth D := by
    dsimp [IsOrth, D]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [s]; split_ifs <;> norm_num
    · simp [hab]
  have htr : (B * D).trace = ∑ j, |B j j| := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, s]
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  calc |B i i| ≤ ∑ j, |B j j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (B j j)) (Finset.mem_univ i)
    _ = (B * D).trace := htr.symm
    _ ≤ nucNorm B := trace_mul_orth_le_nucNorm B D hD

private lemma ball_lemma5 {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosSemidef) (hdiag : ∀ i, 0 < H i i)
    {U : Matrix (Fin N) (Fin N) ℝ} (hU : IsOrth U) :
    ∑ i, ((H * U) i i) ^ 2 / H i i ≤ ∑ i, H i i := by
  let T := sqrtPSD H hH
  have hT_sym : Tᵀ = T := sqrtPSD_transpose H hH
  have hT_sq : T * T = H := sqrtPSD_mul_self H hH
  let c : Fin N → ℝ := fun i => (H * U) i i / H i i
  let X : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal c * T
  let Y : Matrix (Fin N) (Fin N) ℝ := (T * U)ᵀ
  let S : ℝ := ∑ i, ((H * U) i i) ^ 2 / H i i
  have hXY : ∑ i, ∑ j, X i j * Y i j = S := by
    dsimp [X, Y, S]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow : ∑ j, (Matrix.diagonal c * T) i j * (T * U) j i =
        c i * (T * (T * U)) i i := by
      simp_rw [Matrix.diagonal_mul]
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    change ∑ j, (Matrix.diagonal c * T) i j * (T * U) j i = _
    rw [hrow, ← Matrix.mul_assoc, hT_sq]
    dsimp [c]; ring
  have hXsq : ∑ i, ∑ j, (X i j) ^ 2 = S := by
    dsimp [X, S]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow : ∑ j, ((Matrix.diagonal c * T) i j) ^ 2 = (c i) ^ 2 * (T * Tᵀ) i i := by
      simp_rw [Matrix.diagonal_mul]
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.transpose_apply]; ring
    rw [hrow, hT_sym, hT_sq]
    dsimp [c]
    have hne : H i i ≠ 0 := ne_of_gt (hdiag i)
    field_simp [hne]
  have hYsq : ∑ i, ∑ j, (Y i j) ^ 2 = ∑ i, H i i := by
    calc ∑ i, ∑ j, (Y i j) ^ 2
        = ∑ j, ∑ i, ((T * U) j i) ^ 2 := by rw [Finset.sum_comm]; rfl
      _ = ((T * U) * (T * U)ᵀ).trace := sum_sq_eq_trace_mul_transpose (T * U)
      _ = (T * (U * Uᵀ) * Tᵀ).trace := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = H.trace := by rw [hU.mul_transpose, Matrix.mul_one, hT_sym, hT_sq]
      _ = ∑ i, H i i := rfl
  have hcs := frob_cs X Y
  rw [hXY, hXsq, hYsq] at hcs
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hdiag i))
  change S ≤ ∑ i, H i i
  by_cases hS0 : S = 0
  · rw [hS0]; exact Finset.sum_nonneg fun i _ => le_of_lt (hdiag i)
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have hmul : S * S ≤ S * ∑ i, H i i := by simpa [sq] using hcs
    exact le_of_mul_le_mul_left hmul hSpos

private lemma ball_lemma6 {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosSemidef) (hdiag : ∀ i, 0 < H i i) :
    nucNorm (Matrix.diagonal (fun i => (Real.sqrt (H i i))⁻¹) * H) ≤
      Real.sqrt N * Real.sqrt (∑ i, H i i) := by
  let D := Matrix.diagonal (fun i => (Real.sqrt (H i i))⁻¹)
  obtain ⟨U, hU, hUeq⟩ := polar_decomp (D * H)
  have h1 : nucNorm (D * H) = ∑ i, (1 : ℝ) * ((Real.sqrt (H i i))⁻¹ * (H * U) i i) := by
    dsimp [nucNorm]
    rw [← hUeq, Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul, one_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ => (1 : ℝ)) (fun i => (Real.sqrt (H i i))⁻¹ * (H * U) i i)
  rw [← h1] at hcs
  have hsq : ∑ i, ((Real.sqrt (H i i))⁻¹ * (H * U) i i) ^ 2 =
      ∑ i, ((H * U) i i) ^ 2 / H i i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt (hdiag i)), div_eq_inv_mul]
  have hones : ∑ _i : Fin N, (1 : ℝ) ^ 2 = (N : ℝ) := by simp
  rw [hones, hsq] at hcs
  have h5 := ball_lemma5 hH hdiag hU
  have hbound : (nucNorm (D * H)) ^ 2 ≤ (N : ℝ) * ∑ i, H i i :=
    hcs.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg N))
  rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
  exact Real.le_sqrt_of_sq_le hbound

private lemma ball_lemma4_symmetrize {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (hdiag : ∀ i, A i i = 1) :
    ∃ (θ : Fin N → ℝ) (U : Matrix (Fin N) (Fin N) ℝ),
      (∀ i, 0 < θ i) ∧ IsOrth U ∧
      (Matrix.diagonal θ * A * U).PosSemidef ∧
      ∀ i, (Matrix.diagonal θ * A * U) i i = 1 := by
  let M : ℝ := nucNorm A
  have hM1 : 1 ≤ M := by
    have h0 := abs_diag_le_nucNorm A ⟨0, hN⟩
    rw [hdiag ⟨0, hN⟩, abs_one] at h0
    exact h0
  let K : Set (Fin N → ℝ) := {θ | (∀ i, 0 ≤ θ i) ∧ (∀ i, θ i ≤ M) ∧ ∏ i, θ i = 1}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {θ : Fin N → ℝ | ∀ i, 0 ≤ θ i} := by
      have : {θ : Fin N → ℝ | ∀ i, 0 ≤ θ i} = ⋂ i, {θ : Fin N → ℝ | 0 ≤ θ i} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {θ : Fin N → ℝ | ∀ i, θ i ≤ M} := by
      have : {θ : Fin N → ℝ | ∀ i, θ i ≤ M} = ⋂ i, {θ : Fin N → ℝ | θ i ≤ M} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const
    have hprod_cont : Continuous (fun θ : Fin N → ℝ => ∏ i : Fin N, θ i) := by
      classical
      have hgen : ∀ s : Finset (Fin N), Continuous (fun θ : Fin N → ℝ => ∏ i ∈ s, θ i) := by
        intro s
        refine Finset.induction_on s continuous_const ?_
        intro a s ha ih
        simp_rw [Finset.prod_insert ha]
        exact (continuous_apply a).mul ih
      exact hgen Finset.univ
    have h3 : IsClosed {θ : Fin N → ℝ | ∏ i, θ i = 1} :=
      isClosed_eq hprod_cont continuous_const
    exact h1.inter (h2.inter h3)
  have hK_sub : K ⊆ Set.univ.pi (fun _ : Fin N => Set.Icc (0 : ℝ) M) := by
    intro θ ⟨h0, hM, _⟩ i _
    exact ⟨h0 i, hM i⟩
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have h1_mem : (fun _ : Fin N => (1 : ℝ)) ∈ K :=
    ⟨fun _ => zero_le_one, fun _ => hM1, by simp⟩
  let f : (Fin N → ℝ) → ℝ := fun θ => nucNorm (Matrix.diagonal θ * A)
  have hf_cont : Continuous f := by
    refine continuous_nucNorm_comp fun i j => ?_
    have : (fun θ : Fin N → ℝ => (Matrix.diagonal θ * A) i j) = fun θ => θ i * A i j := by
      ext θ; simp [Matrix.diagonal_mul]
    rw [this]
    exact (continuous_apply i).mul continuous_const
  obtain ⟨θ0, hθ0_mem, hθ0_min⟩ := hK_compact.exists_isMinOn ⟨_, h1_mem⟩ hf_cont.continuousOn
  have hglob : ∀ θ : Fin N → ℝ, (∀ i, 0 ≤ θ i) → (∏ i, θ i = 1) → f θ0 ≤ f θ := by
    intro θ hnn hprod
    by_cases hle : f θ ≤ M
    · apply hθ0_min
      refine ⟨hnn, fun i => ?_, hprod⟩
      have hd := abs_diag_le_nucNorm (Matrix.diagonal θ * A) i
      rw [Matrix.diagonal_mul, hdiag i, mul_one, abs_of_nonneg (hnn i)] at hd
      exact hd.trans hle
    · have h1le : f θ0 ≤ M := by
        have h := hθ0_min h1_mem
        simpa [f, M, Matrix.diagonal_one] using h
      linarith
  have hθ0_pos : ∀ i, 0 < θ0 i := by
    intro i
    by_contra hle
    have h0 : θ0 i = 0 := le_antisymm (not_lt.mp hle) (hθ0_mem.1 i)
    have hprod0 : ∏ j, θ0 j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith [hθ0_mem.2.2]
  let B0 := Matrix.diagonal θ0 * A
  obtain ⟨U, hU, hHU⟩ := polar_decomp B0
  let H0 := B0 * U
  have hH0_psd : H0.PosSemidef := by
    dsimp [H0]; rw [hHU]; exact sqrtPSD_posSemidef _ _
  have hH0_tr : H0.trace = f θ0 := by
    dsimp [H0, f, nucNorm]; rw [hHU]
  have hH0_diag_pos : ∀ i, 0 < H0 i i := by
    intro i
    let T := sqrtPSD H0 hH0_psd
    have hT_sym : Tᵀ = T := sqrtPSD_transpose H0 hH0_psd
    have hT_sq : T * T = H0 := sqrtPSD_mul_self H0 hH0_psd
    have hsum : H0 i i = ∑ k, (T i k) ^ 2 := by
      rw [← hT_sq]
      simp [Matrix.mul_apply, sq]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := congrFun (congrFun hT_sym k) i
      simp only [Matrix.transpose_apply] at this
      rw [this]
    have hnn : 0 ≤ H0 i i := by
      rw [hsum]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
    by_contra hle
    have h0 : H0 i i = 0 := le_antisymm (not_lt.mp hle) hnn
    rw [h0] at hsum
    have hT0 : ∀ k, T i k = 0 := by
      intro k
      have hsq0 : (T i k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).mp hsum.symm k
          (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp hsq0
    have hH0_row : ∀ j, H0 i j = 0 := by
      intro j
      rw [← hT_sq]
      simp [Matrix.mul_apply, hT0]
    have hB0_ii : B0 i i = 0 := by
      have hBU : B0 = H0 * Uᵀ := by
        dsimp [H0]; rw [Matrix.mul_assoc, hU.mul_transpose, Matrix.mul_one]
      rw [hBU]
      simp [Matrix.mul_apply, hH0_row]
    have hB0_pos : 0 < B0 i i := by
      dsimp [B0]; rw [Matrix.diagonal_mul, hdiag i, mul_one]; exact hθ0_pos i
    linarith
  let P : ℝ := ∏ k : Fin N, H0 k k
  have hP_pos : 0 < P := Finset.prod_pos fun k _ => hH0_diag_pos k
  let c : ℝ := P ^ ((1 : ℝ) / (2 * (N : ℝ)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hP_pos _
  let ψ : Fin N → ℝ := fun i => c * (Real.sqrt (H0 i i))⁻¹ * θ0 i
  have hψ_nn : ∀ i, 0 ≤ ψ i := fun i =>
    mul_nonneg (mul_nonneg (le_of_lt hc_pos) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (le_of_lt (hθ0_pos i))
  have hψ_prod : ∏ i, ψ i = 1 := by
    have h1 : ∏ i : Fin N, ψ i =
        (∏ _i : Fin N, c) * (∏ i : Fin N, (Real.sqrt (H0 i i))⁻¹) * (∏ i : Fin N, θ0 i) := by
      simp only [ψ, Finset.prod_mul_distrib]
    rw [h1, hθ0_mem.2.2, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcN : c ^ N = Real.sqrt P := by
      dsimp [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hP_pos), Real.sqrt_eq_rpow]
      congr 1
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
      field_simp [hNne]
    have hsqrt_prod : ∏ i : Fin N, (Real.sqrt (H0 i i))⁻¹ = (Real.sqrt P)⁻¹ := by
      rw [Finset.prod_inv_distrib]
      congr 1
      have hsq : (∏ i : Fin N, Real.sqrt (H0 i i)) ^ 2 = P := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt (le_of_lt (hH0_diag_pos i))
      have hnn : 0 ≤ ∏ i : Fin N, Real.sqrt (H0 i i) :=
        Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
      rw [← hsq, Real.sqrt_sq hnn]
    rw [hcN, hsqrt_prod, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hP_pos))]
  have hmin_ψ : f θ0 ≤ f ψ := hglob ψ hψ_nn hψ_prod
  have hdiag_ψ : Matrix.diagonal ψ * A =
      c • (Matrix.diagonal (fun i => (Real.sqrt (H0 i i))⁻¹) * H0 * Uᵀ) := by
    ext i j
    have hB0_eq : B0 = H0 * Uᵀ := by
      dsimp [H0]; rw [Matrix.mul_assoc, hU.mul_transpose, Matrix.mul_one]
    have hmul : (Matrix.diagonal (fun k => (Real.sqrt (H0 k k))⁻¹) * H0 * Uᵀ) i j =
        (Real.sqrt (H0 i i))⁻¹ * B0 i j := by
      rw [Matrix.mul_assoc, ← hB0_eq, Matrix.diagonal_mul]
    rw [Matrix.smul_apply, smul_eq_mul, hmul]
    simp only [Matrix.diagonal_mul, B0, ψ]
    ring
  have hfψ_eq : f ψ = c * nucNorm (Matrix.diagonal (fun i => (Real.sqrt (H0 i i))⁻¹) * H0) := by
    dsimp [f]
    rw [hdiag_ψ, nucNorm_smul (le_of_lt hc_pos), nucNorm_mul_orth _ _ hU.transpose]
  have h6 := ball_lemma6 hH0_psd hH0_diag_pos
  have hsum_pos : 0 < ∑ i, H0 i i :=
    Finset.sum_pos (fun i _ => hH0_diag_pos i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hineq1 : ∑ i, H0 i i ≤ c * (Real.sqrt N * Real.sqrt (∑ i, H0 i i)) := by
    calc ∑ i, H0 i i = f θ0 := hH0_tr
      _ ≤ f ψ := hmin_ψ
      _ = c * nucNorm (Matrix.diagonal (fun i => (Real.sqrt (H0 i i))⁻¹) * H0) := hfψ_eq
      _ ≤ c * (Real.sqrt N * Real.sqrt (∑ i, H0 i i)) :=
          mul_le_mul_of_nonneg_left h6 (le_of_lt hc_pos)
  have hsqrt_le : Real.sqrt (∑ i, H0 i i) ≤ c * Real.sqrt N := by
    have hpos : 0 < Real.sqrt (∑ i, H0 i i) := Real.sqrt_pos.mpr hsum_pos
    have hmul : Real.sqrt (∑ i, H0 i i) * Real.sqrt (∑ i, H0 i i) ≤
        (c * Real.sqrt N) * Real.sqrt (∑ i, H0 i i) := by
      rw [Real.mul_self_sqrt (le_of_lt hsum_pos)]
      linarith
    exact le_of_mul_le_mul_right hmul hpos
  have ham_le_gm : (∑ i, H0 i i) / (N : ℝ) ≤ P ^ ((1 : ℝ) / (N : ℝ)) := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsq : ∑ i, H0 i i ≤ (c * Real.sqrt N) ^ 2 := by
      rw [← Real.sq_sqrt (le_of_lt hsum_pos)]
      exact sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ i, H0 i i)]) hsqrt_le
    rw [mul_pow, Real.sq_sqrt (le_of_lt hNpos)] at hsq
    have hc2 : c ^ 2 = P ^ ((1 : ℝ) / (N : ℝ)) := by
      dsimp [c]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hP_pos)]
      congr 1
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
      push_cast
      field_simp [hNne]
    rw [hc2] at hsq
    exact (div_le_iff₀ hNpos).mpr (by linarith)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤ (N : ℝ)⁻¹ :=
    fun _ _ => inv_nonneg.mpr (le_of_lt hNpos)
  have hw_sum : ∑ _i : Fin N, (N : ℝ)⁻¹ = 1 := by
    simp [mul_inv_cancel₀ hNne]
  have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ H0 i i :=
    fun i _ => le_of_lt (hH0_diag_pos i)
  have hgm_eq_P : ∏ i : Fin N, (H0 i i) ^ ((N : ℝ)⁻¹) = P ^ ((1 : ℝ) / (N : ℝ)) := by
    classical
    have hprod_rpow : ∀ s : Finset (Fin N),
        (∏ i ∈ s, (H0 i i) ^ ((N : ℝ)⁻¹)) = (∏ i ∈ s, H0 i i) ^ ((N : ℝ)⁻¹) := by
      intro s
      refine Finset.induction_on s (by simp) ?_
      intro a s ha ih
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
        ← Real.mul_rpow (le_of_lt (hH0_diag_pos a))
          (Finset.prod_nonneg fun i _ => le_of_lt (hH0_diag_pos i))]
    rw [one_div]
    exact hprod_rpow Finset.univ
  have ham_eq : ∑ i : Fin N, (N : ℝ)⁻¹ * H0 i i = (∑ i, H0 i i) / (N : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  have hgm_le_am := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ => (N : ℝ)⁻¹) (fun i => H0 i i) hw_nn hw_sum hz_nn
  have hgm_eq_am : ∏ i : Fin N, (H0 i i) ^ ((N : ℝ)⁻¹) =
      ∑ i : Fin N, (N : ℝ)⁻¹ * H0 i i :=
    le_antisymm hgm_le_am (by rw [hgm_eq_P, ham_eq]; exact ham_le_gm)
  have hall_eq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' Finset.univ
    (fun _ => (N : ℝ)⁻¹) (fun i => H0 i i) hw_nn hw_sum hz_nn).mp hgm_eq_am
  let s : ℝ := ∑ i : Fin N, (N : ℝ)⁻¹ * H0 i i
  have hs_pos : 0 < s := by dsimp [s]; rw [ham_eq]; exact div_pos hsum_pos hNpos
  have hH0_eq_s : ∀ i, H0 i i = s := fun i =>
    hall_eq i (Finset.mem_univ i) (inv_ne_zero hNne)
  let θ : Fin N → ℝ := fun i => s⁻¹ * θ0 i
  have hH_eq : Matrix.diagonal θ * A * U = s⁻¹ • H0 := by
    have hdiag_sc : Matrix.diagonal θ = s⁻¹ • Matrix.diagonal θ0 := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp [θ]
      · simp [hab]
    rw [hdiag_sc, Matrix.smul_mul, Matrix.smul_mul]
  refine ⟨θ, U, fun i => mul_pos (inv_pos.mpr hs_pos) (hθ0_pos i), hU, ?_, ?_⟩
  · rw [hH_eq]
    exact posSemidef_smul_real hH0_psd (le_of_lt (inv_pos.mpr hs_pos))
  · intro i
    rw [hH_eq, Matrix.smul_apply, smul_eq_mul, hH0_eq_s i, inv_mul_cancel₀ (ne_of_gt hs_pos)]

private lemma ball_thm2_prime {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (hdiag : ∀ i, A i i = 1) (m : Fin N → ℝ) :
    ∃ lam : Fin N → ℝ, (∑ k, (lam k) ^ 2) ≤ 1 / (N : ℝ) ∧
      ∀ i, 1 / (N : ℝ) ≤ |∑ k, A i k * lam k - m i| := by
  obtain ⟨θ, U, hθ_pos, hU, hH_psd, hH_diag⟩ := ball_lemma4_symmetrize hN A hdiag
  let H := Matrix.diagonal θ * A * U
  have hHU_diag : ∀ i, (H * Uᵀ) i i = θ i := by
    intro i
    have h1 : H * Uᵀ = Matrix.diagonal θ * A := by
      dsimp [H]; rw [Matrix.mul_assoc, hU.mul_transpose, Matrix.mul_one]
    rw [h1, Matrix.diagonal_mul, hdiag i, mul_one]
  have hθ_sq : ∑ i, (θ i) ^ 2 ≤ (N : ℝ) := by
    have h5 := ball_lemma5 hH_psd (fun i => by rw [hH_diag i]; exact zero_lt_one) hU.transpose
    have h1 : ∑ i, ((H * Uᵀ) i i) ^ 2 / H i i = ∑ i, (θ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => by
        rw [hHU_diag i]; dsimp only [H]; rw [hH_diag i, div_one]
    have h2 : ∑ i, H i i = (N : ℝ) := by dsimp only [H]; simp [hH_diag]
    change ∑ i, ((H * Uᵀ) i i) ^ 2 / H i i ≤ ∑ i, H i i at h5
    linarith
  obtain ⟨ε, hε, hbang⟩ := bang_symmetric_lemma H (isSymm_of_isHermitian hH_psd.isHermitian)
    hH_diag θ (fun i => (N : ℝ) * θ i * m i) (fun i => le_of_lt (hθ_pos i))
  let v : Fin N → ℝ := fun j => ε j * θ j
  let lam : Fin N → ℝ := fun k => (N : ℝ)⁻¹ * (U.mulVec v k)
  refine ⟨lam, ?_, ?_⟩
  · have hUv_sq : ∑ k, (U.mulVec v k) ^ 2 = ∑ j, (θ j) ^ 2 := by
      have h1 : (U.mulVec v) ⬝ᵥ (U.mulVec v) = v ⬝ᵥ ((Uᵀ * U).mulVec v) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          dotProduct_comm]
      rw [hU, Matrix.one_mulVec] at h1
      have h2 : v ⬝ᵥ v = ∑ j, (θ j) ^ 2 := by
        dsimp [dotProduct, v]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases hε j with h | h <;> simp [h, sq]
      simpa [dotProduct, sq] using h1.trans h2
    have hsum_lam : ∑ k, (lam k) ^ 2 = ((N : ℝ)⁻¹) ^ 2 * ∑ j, (θ j) ^ 2 := by
      rw [← hUv_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp [lam]; ring
    rw [hsum_lam]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc ((N : ℝ)⁻¹) ^ 2 * ∑ j, (θ j) ^ 2
        ≤ ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hθ_sq (sq_nonneg _)
      _ = 1 / (N : ℝ) := by field_simp [ne_of_gt hNpos]
  · intro i
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hident : (N : ℝ) * θ i * (∑ k, A i k * lam k - m i) =
        ∑ j, H i j * v j - (N : ℝ) * θ i * m i := by
      have hsum : (N : ℝ) * θ i * ∑ k, A i k * lam k = ∑ j, H i j * v j := by
        calc (N : ℝ) * θ i * ∑ k, A i k * lam k
            = ∑ k, θ i * A i k * ((N : ℝ) * lam k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k, θ i * A i k * ∑ j, U k j * v j := by
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              simp only [lam, Matrix.mulVec, dotProduct]
              rw [← mul_assoc, mul_inv_cancel₀ hNne, one_mul]
          _ = ∑ j, (∑ k, θ i * A i k * U k j) * v j := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ j, H i j * v j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              congr 1
              dsimp only [H]
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun k _ => by rw [Matrix.diagonal_mul]
      linarith
    have hbi := hbang i
    change θ i ≤ |∑ j, H i j * v j - (N : ℝ) * θ i * m i| at hbi
    rw [← hident, abs_mul, abs_of_pos (mul_pos hNpos (hθ_pos i))] at hbi
    have hpos : 0 < (N : ℝ) * θ i := mul_pos hNpos (hθ_pos i)
    rw [div_le_iff₀ hNpos]
    have h1 : θ i * 1 ≤ θ i * (|∑ k, A i k * lam k - m i| * (N : ℝ)) := by linarith
    have := le_of_mul_le_mul_left h1 (hθ_pos i)
    linarith

private lemma width_translate {d : ℕ} (K : Set (E d)) (hKne : K.Nonempty) (hKc : IsCompact K)
    (c v : E d) :
    width ((fun x => x - c) '' K) v = width K v := by
  let f : E d → ℝ := fun x => ⟪v, x⟫
  have hf : Continuous f := continuous_const.inner continuous_id
  have hS_ne : (f '' K).Nonempty := hKne.image f
  have hS_bddA : BddAbove (f '' K) := (hKc.image hf).bddAbove
  have hS_bddB : BddBelow (f '' K) := (hKc.image hf).bddBelow
  have himg : f '' ((fun x => x - c) '' K) = (fun t => t + (-⟪v, c⟫)) '' (f '' K) := by
    ext t
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟪v, x⟫, ⟨x, hx, rfl⟩, by dsimp [f]; rw [inner_sub_right]; ring⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x - c, ⟨x, hx, rfl⟩, by dsimp [f]; rw [inner_sub_right]; ring⟩
  dsimp [width]
  change sSup (f '' ((fun x => x - c) '' K)) - sInf (f '' ((fun x => x - c) '' K)) =
    sSup (f '' K) - sInf (f '' K)
  rw [himg]
  have hsup_add : ∀ (S : Set ℝ) (b : ℝ), S.Nonempty → BddAbove S →
      sSup ((fun t => t + b) '' S) = sSup S + b := by
    intro S b hne hbdd
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [le_csSup hbdd ht]
    · have hbdd' : BddAbove ((fun t => t + b) '' S) := by
        rcases hbdd with ⟨M, hM⟩
        refine ⟨M + b, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        linarith [hM ht]
      have : sSup S ≤ sSup ((fun t => t + b) '' S) - b := by
        refine csSup_le hne fun t ht => ?_
        have hle := le_csSup hbdd' ⟨t, ht, rfl⟩
        linarith
      linarith
  have hinf_add : ∀ (S : Set ℝ) (b : ℝ), S.Nonempty → BddBelow S →
      sInf ((fun t => t + b) '' S) = sInf S + b := by
    intro S b hne hbdd
    apply le_antisymm
    · have hbdd' : BddBelow ((fun t => t + b) '' S) := by
        rcases hbdd with ⟨M, hM⟩
        refine ⟨M + b, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        linarith [hM ht]
      have : sInf ((fun t => t + b) '' S) - b ≤ sInf S := by
        refine le_csInf hne fun t ht => ?_
        have hle := csInf_le hbdd' ⟨t, ht, rfl⟩
        linarith
      linarith
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [csInf_le hbdd ht]
  have hsup : sSup ((fun t => t + (-⟪v, c⟫)) '' (f '' K)) = sSup (f '' K) + (-⟪v, c⟫) :=
    hsup_add (f '' K) (-⟪v, c⟫) hS_ne hS_bddA
  have hinf : sInf ((fun t => t + (-⟪v, c⟫)) '' (f '' K)) = sInf (f '' K) + (-⟪v, c⟫) :=
    hinf_add (f '' K) (-⟪v, c⟫) hS_ne hS_bddB
  rw [hsup, hinf]; ring

private lemma symmetric_body_extremum {d : ℕ} {K0 : Set (E d)}
    (hcomp : IsCompact K0) (hint : (interior K0).Nonempty)
    (hsym : ∀ x ∈ K0, -x ∈ K0) {v : E d} (hv : v ≠ 0) :
    0 < width K0 v ∧ ∃ x ∈ K0, ⟪v, x⟫ = width K0 v / 2 ∧
      ∀ y ∈ K0, |⟪v, y⟫| ≤ width K0 v / 2 := by
  obtain ⟨p, hp⟩ := hint
  have hpK : p ∈ K0 := interior_subset hp
  have hKne : K0.Nonempty := ⟨p, hpK⟩
  let f : E d → ℝ := fun x => ⟪v, x⟫
  have hf : Continuous f := continuous_const.inner continuous_id
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := hcomp.exists_isMaxOn hKne hf.continuousOn
  have hsup : sSup (f '' K0) = f xmax := by
    apply le_antisymm
    · exact csSup_le (hKne.image f) (by rintro _ ⟨y, hy, rfl⟩; exact hxmax hy)
    · exact le_csSup (hcomp.image hf).bddAbove ⟨xmax, hxmax_mem, rfl⟩
  have hinf : sInf (f '' K0) = -f xmax := by
    apply le_antisymm
    · exact csInf_le (hcomp.image hf).bddBelow
        ⟨-xmax, hsym xmax hxmax_mem, by simp [f, inner_neg_right]⟩
    · refine le_csInf (hKne.image f) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h : f (-y) ≤ f xmax := hxmax (hsym y hy)
      simp only [f, inner_neg_right] at h
      change -⟪v, xmax⟫ ≤ ⟪v, y⟫
      linarith
  have hwid : width K0 v = 2 * f xmax := by
    dsimp [width]
    change sSup (f '' K0) - sInf (f '' K0) = 2 * f xmax
    rw [hsup, hinf]; ring
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let δ : ℝ := r / (2 * ‖v‖)
  have hδ_pos : 0 < δ := by positivity
  let y1 : E d := p + δ • v
  let y2 : E d := p - δ • v
  have hy1 : y1 ∈ K0 := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have : y1 - p = δ • v := by simp [y1]
    rw [this, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
    dsimp [δ]
    have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [ne_of_gt hv_norm]
    linarith))
  have hy2 : y2 ∈ K0 := interior_subset (hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have : y2 - p = -(δ • v) := by simp [y2]
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
    dsimp [δ]
    have : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [ne_of_gt hv_norm]
    linarith))
  have hdiff : f y1 - f y2 = r * ‖v‖ := by
    dsimp [f, y1, y2]
    rw [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [δ]
    field_simp [ne_of_gt hv_norm]
    ring
  have hfxmax_pos : 0 < f xmax := by
    have h1 : f y1 ≤ f xmax := hxmax hy1
    have h2 : -f xmax ≤ f y2 := by
      have h : f (-y2) ≤ f xmax := hxmax (hsym y2 hy2)
      simp only [f, inner_neg_right] at h
      change -⟪v, xmax⟫ ≤ ⟪v, y2⟫
      linarith
    have : 0 < r * ‖v‖ := mul_pos hr_pos hv_norm
    linarith
  refine ⟨by linarith, xmax, hxmax_mem, by linarith, fun y hy => ?_⟩
  rw [abs_le]
  have h1 : f y ≤ f xmax := hxmax hy
  have h2 : f (-y) ≤ f xmax := hxmax (hsym y hy)
  simp only [f, inner_neg_right] at h2
  constructor <;> linarith

private lemma interval_tile_cover {s mid t : ℝ} {k : ℕ} (hk : 1 ≤ k) (ht : 0 ≤ t)
    (hs : |s - mid| ≤ t) :
    ∃ q : Fin k, |s - (mid - t + (2 * (q.1 : ℝ) + 1) * (t / (k : ℝ)))| ≤ t / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  by_cases ht0 : t = 0
  · subst ht0
    have hsm : s = mid := by
      have : |s - mid| = 0 := le_antisymm hs (abs_nonneg _)
      linarith [abs_eq_zero.mp this]
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp [hsm]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let h : ℝ := t / (k : ℝ)
    have hh_pos : 0 < h := div_pos ht_pos hk_pos
    have h2h_pos : 0 < 2 * h := by positivity
    let u : ℝ := s - (mid - t)
    have hu_lo : 0 ≤ u := by linarith [(abs_le.mp hs).1]
    have hu_hi : u ≤ 2 * (k : ℝ) * h := by
      have hkh : (k : ℝ) * h = t := mul_div_cancel₀ t (ne_of_gt hk_pos)
      linarith [(abs_le.mp hs).2]
    let n : ℕ := ⌊u / (2 * h)⌋₊
    let q0 : ℕ := min (k - 1) n
    have hq0_lt : q0 < k := by omega
    refine ⟨⟨q0, hq0_lt⟩, ?_⟩
    have hlo : 2 * (q0 : ℝ) * h ≤ u := by
      have h1 : (q0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      have h2 : (n : ℝ) ≤ u / (2 * h) := Nat.floor_le (div_nonneg hu_lo (le_of_lt h2h_pos))
      have h3 : (q0 : ℝ) ≤ u / (2 * h) := h1.trans h2
      have h4 := (le_div_iff₀ h2h_pos).mp h3
      linarith
    have hhi : u ≤ 2 * ((q0 : ℝ) + 1) * h := by
      by_cases hle : n ≤ k - 1
      · have hq0_eq : q0 = n := min_eq_right hle
        have hlt : u / (2 * h) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 := (div_lt_iff₀ h2h_pos).mp hlt
        rw [hq0_eq]; linarith
      · have hq0_eq : q0 = k - 1 := min_eq_left (by omega)
        have hcast : ((q0 : ℝ) + 1) = (k : ℝ) := by
          rw [hq0_eq]
          have : (k - 1 : ℕ) + 1 = k := by omega
          exact_mod_cast this
        rw [hcast]; exact hu_hi
    have hrew : s - (mid - t + (2 * (q0 : ℝ) + 1) * h) = u - (2 * (q0 : ℝ) + 1) * h := by
      dsimp [u]; ring
    rw [hrew, abs_le]
    constructor <;> linarith

private lemma symmetric_convex_comb {d N : ℕ} {K0 : Set (E d)}
    (hconv : Convex ℝ K0) (h0 : (0 : E d) ∈ K0) (hsym : ∀ x ∈ K0, -x ∈ K0)
    (x : Fin N → E d) (hx : ∀ b, x b ∈ K0) (lam : Fin N → ℝ)
    (hsum : ∑ b, |lam b| ≤ 1) :
    (∑ b, lam b • x b) ∈ K0 := by
  let wt : Option (Fin N) → ℝ
    | none => 1 - ∑ b, |lam b|
    | some b => |lam b|
  let pt : Option (Fin N) → E d
    | none => 0
    | some b => if 0 ≤ lam b then x b else -x b
  have hwt_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))), 0 ≤ wt o := by
    rintro (_ | b) _
    · dsimp [wt]; linarith
    · exact abs_nonneg _
  have hwt_sum : ∑ o : Option (Fin N), wt o = 1 := by
    rw [Fintype.sum_option]
    dsimp [wt]; ring
  have hpt_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))), pt o ∈ K0 := by
    rintro (_ | b) _
    · exact h0
    · dsimp [pt]; split_ifs
      · exact hx b
      · exact hsym (x b) (hx b)
  have hmem := hconv.sum_mem hwt_nn hwt_sum hpt_mem
  have heq : ∑ o : Option (Fin N), wt o • pt o = ∑ b, lam b • x b := by
    rw [Fintype.sum_option]
    simp only [wt, pt, smul_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h), smul_neg, neg_smul, neg_neg]
  rw [← heq]
  exact hmem

end Wave12AffinePlankSymmetric

theorem BR.solution : Boundless.Problems.Curated.AffinePlank.Symmetric := by
  intro d K hK hsym m v a w hv hw hcov
  rcases hK with ⟨hconv, hcomp, hint⟩
  rcases hsym with ⟨c, hc⟩
  obtain ⟨p, hp⟩ := hint
  have hKne : K.Nonempty := ⟨p, interior_subset hp⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hmem := hcov (interior_subset hp)
    simp at hmem
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let K0 : Set (E d) := (fun x => x - c) '' K
  have hK0_conv : Convex ℝ K0 := by
    intro x1 hx1 x2 hx2 t1 t2 ht1 ht2 htsum
    rcases hx1 with ⟨y1, hy1, rfl⟩
    rcases hx2 with ⟨y2, hy2, rfl⟩
    refine ⟨t1 • y1 + t2 • y2, hconv hy1 hy2 ht1 ht2 htsum, ?_⟩
    have hc_eq : c = (t1 + t2) • c := by rw [htsum, one_smul]
    rw [add_smul] at hc_eq
    calc t1 • y1 + t2 • y2 - c
        = (t1 • y1 + t2 • y2) - (t1 • c + t2 • c) := by rw [← hc_eq]
      _ = t1 • (y1 - c) + t2 • (y2 - c) := by module
  have hK0_comp : IsCompact K0 := hcomp.image (continuous_id.sub continuous_const)
  have hK0_int : (interior K0).Nonempty := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    refine ⟨p - c, mem_interior.mpr ⟨Metric.ball (p - c) r, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩⟩
    intro y hy
    have hpc : y + c ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have : y + c - p = y - (p - c) := by module
      rw [this]; exact hy
    exact ⟨y + c, interior_subset (hball hpc), add_sub_cancel_right y c⟩
  have hK0_sym : ∀ y ∈ K0, -y ∈ K0 := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(2 : ℝ) • c - x, hc x hx, ?_⟩
    module
  have hK0_zero : (0 : E d) ∈ K0 := by
    have hq : p - c ∈ K0 := ⟨p, interior_subset hp, rfl⟩
    have hnq : -(p - c) ∈ K0 := hK0_sym _ hq
    have h := hK0_conv hq hnq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h0eq : (1 / 2 : ℝ) • (p - c) + (1 / 2 : ℝ) • -(p - c) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rw [← h0eq]; exact h
  have hwid_eq : ∀ i, width K0 (v i) = width K (v i) :=
    fun i => Wave12AffinePlankSymmetric.width_translate K hKne hcomp c (v i)
  have hextr : ∀ i, 0 < width K0 (v i) ∧ ∃ x ∈ K0, ⟪v i, x⟫ = width K0 (v i) / 2 ∧
      ∀ y ∈ K0, |⟪v i, y⟫| ≤ width K0 (v i) / 2 :=
    fun i => Wave12AffinePlankSymmetric.symmetric_body_extremum hK0_comp hK0_int
      hK0_sym (hv i)
  choose x hx_mem hx_val _ using fun i => (hextr i).2
  let r : Fin m → ℝ := fun i => width K0 (v i) / 2
  have hr_pos : ∀ i, 0 < r i := fun i => half_pos (hextr i).1
  let t : Fin m → ℝ := fun i => w i / width K (v i)
  have ht_nn : ∀ i, 0 ≤ t i := fun i =>
    div_nonneg (hw i) (le_of_lt (by rw [← hwid_eq i]; exact (hextr i).1))
  let mid : Fin m → ℝ := fun i => (a i - ⟪v i, c⟫ + w i / 2) / r i
  by_contra hlt_one
  push Not at hlt_one
  let δ : ℝ := 1 - ∑ i, t i
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((m : ℝ) / δ)
  have hM_mul : (m : ℝ) < δ * (M : ℝ) := by linarith [(div_lt_iff₀ hδ_pos).mp hM_gt]
  have hM_pos : 0 < (M : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) / δ := div_pos (Nat.cast_pos.mpr hm_pos) hδ_pos
    linarith
  let k : Fin m → ℕ := fun i => ⌊t i * (M : ℝ)⌋₊ + 1
  have hk_ge1 : ∀ i, 1 ≤ k i := fun i => Nat.le_add_left 1 _
  let N : ℕ := ∑ i : Fin m, k i
  have hN_pos : 0 < N := by
    have h0 : 1 ≤ k ⟨0, hm_pos⟩ := hk_ge1 ⟨0, hm_pos⟩
    have hle : k ⟨0, hm_pos⟩ ≤ N :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  have hN_lt_M : (N : ℝ) < (M : ℝ) := by
    have hNcast : (N : ℝ) = ∑ i : Fin m, ((⌊t i * (M : ℝ)⌋₊ : ℝ) + 1) := by
      dsimp [N, k]
      push_cast
      rfl
    rw [hNcast]
    have hle : ∑ i : Fin m, ((⌊t i * (M : ℝ)⌋₊ : ℝ) + 1) ≤
        ∑ i : Fin m, (t i * (M : ℝ) + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have := Nat.floor_le (mul_nonneg (ht_nn i) (le_of_lt hM_pos))
      linarith
    have hsum_eq : ∑ i : Fin m, (t i * (M : ℝ) + 1) =
        (∑ i, t i) * (M : ℝ) + (m : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp
    dsimp [δ] at hM_mul
    linarith
  have hstep_lt : ∀ i, t i / (k i : ℝ) < 1 / (N : ℝ) := by
    intro i
    have hk_pos : (0 : ℝ) < k i := Nat.cast_pos.mpr (by have := hk_ge1 i; omega)
    have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have h1 : t i * (M : ℝ) < (k i : ℝ) := by
      dsimp [k]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : t i / (k i : ℝ) < 1 / (M : ℝ) := by
      rw [div_lt_div_iff₀ hk_pos hM_pos, one_mul]
      exact h1
    have h3 : 1 / (M : ℝ) < 1 / (N : ℝ) := one_div_lt_one_div_of_lt hN_rpos hN_lt_M
    exact h2.trans h3
  let idx : Fin N ≃ (i : Fin m) × Fin (k i) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, N])).symm
  let grp : Fin N → Fin m := fun b => (idx b).1
  let off : Fin N → ℕ := fun b => (idx b).2.1
  let A : Matrix (Fin N) (Fin N) ℝ := fun p q => ⟪v (grp p), x (grp q)⟫ / r (grp p)
  have hA_diag : ∀ p, A p p = 1 := by
    intro p
    dsimp [A]
    rw [hx_val (grp p)]
    exact div_self (ne_of_gt (hr_pos (grp p)))
  let msub : Fin N → ℝ := fun p =>
    mid (grp p) - t (grp p) + (2 * (off p : ℝ) + 1) * (t (grp p) / (k (grp p) : ℝ))
  obtain ⟨lam, hlam_sq, hlam_sep⟩ :=
    Wave12AffinePlankSymmetric.ball_thm2_prime hN_pos A hA_diag msub
  have hlam_l1 : ∑ b, |lam b| ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ => (1 : ℝ)) (fun b => |lam b|)
    have h1 : (∑ b, |lam b|) ^ 2 ≤ (N : ℝ) * ∑ b, (lam b) ^ 2 := by
      simpa [sq_abs] using hcs
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have h2 : (∑ b, |lam b|) ^ 2 ≤ 1 := by
      calc (∑ b, |lam b|) ^ 2 ≤ (N : ℝ) * (1 / (N : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_left hlam_sq (le_of_lt hNpos))
        _ = 1 := mul_one_div_cancel (ne_of_gt hNpos)
    nlinarith [Finset.sum_nonneg fun b (_ : b ∈ Finset.univ) => abs_nonneg (lam b)]
  let y : E d := ∑ b, lam b • x (grp b)
  have hy_mem : y ∈ K0 :=
    Wave12AffinePlankSymmetric.symmetric_convex_comb hK0_conv hK0_zero hK0_sym
      (fun b => x (grp b)) (fun b => hx_mem (grp b)) lam hlam_l1
  have hyc_mem : y + c ∈ K := by
    rcases hy_mem with ⟨z, hz, hzc⟩
    have : y + c = z := by rw [← hzc]; exact sub_add_cancel z c
    rw [this]; exact hz
  have hcov_y := hcov hyc_mem
  rw [Set.mem_iUnion] at hcov_y
  obtain ⟨i, hi_plank⟩ := hcov_y
  dsimp [plank] at hi_plank
  have hinner_add : ⟪v i, y + c⟫ = ⟪v i, y⟫ + ⟪v i, c⟫ := inner_add_right _ _ _
  rw [hinner_add] at hi_plank
  let s : ℝ := ⟪v i, y⟫ / r i
  have hs_in : |s - mid i| ≤ t i := by
    have hwi : width K (v i) = 2 * r i := by rw [← hwid_eq i]; dsimp [r]; ring
    have ht_eq : t i = (w i / 2) / r i := by
      dsimp [t]; rw [hwi]; field_simp [ne_of_gt (hr_pos i)]
    rw [ht_eq, abs_le]
    dsimp [s, mid]
    have hrp := hr_pos i
    constructor
    · rw [← sub_div, le_div_iff₀ hrp]
      have hmul : -((w i / 2) / r i) * r i = -(w i / 2) := by
        rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hrp)]
      linarith [hi_plank.1, hmul]
    · rw [← sub_div, div_le_div_iff_of_pos_right hrp]
      linarith [hi_plank.2]
  obtain ⟨q, hq⟩ := Wave12AffinePlankSymmetric.interval_tile_cover (hk_ge1 i) (ht_nn i) hs_in
  let p0 : Fin N := idx.symm ⟨i, q⟩
  have hgrp : grp p0 = i := by simp [grp, p0]
  have hoff : off p0 = q.1 := by dsimp [off, p0]; rw [Equiv.apply_symm_apply]
  have hAx : ∑ b, A p0 b * lam b = s := by
    dsimp [A, s, y]
    rw [hgrp, inner_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [inner_smul_right]; ring
  have hsep := hlam_sep p0
  rw [hAx] at hsep
  have hmsub : msub p0 = mid i - t i + (2 * (q.1 : ℝ) + 1) * (t i / (k i : ℝ)) := by
    dsimp [msub]; rw [hgrp, hoff]
  rw [hmsub] at hsep
  linarith [hstep_lt i]
