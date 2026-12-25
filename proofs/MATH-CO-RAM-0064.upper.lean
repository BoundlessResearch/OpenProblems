import Boundless.Problems.Curated.ShortMonochromaticOddCycles
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

open Boundless.Problems.Curated.ShortMonochromaticOddCycles
open scoped Matrix

namespace ShortMonoOddCyclesProof

noncomputable section

lemma posSemidef_one {N : ℕ} : (1 : Matrix (Fin N) (Fin N) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun x => ?_
  simp only [star_trivial, Matrix.one_mulVec, dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma posSemidef_smul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
    have hAT : Aᵀ = A := by
      simpa [Matrix.IsHermitian,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    rw [hAT]
  · intro x
    simp only [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hc (by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg x)

lemma continuous_finset_sum' {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

def matOfFun {N : ℕ} (f : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun u v => f (u, v)

def onesMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ => 1

lemma onesMat_hadamard {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    onesMat N ⊙ A = A := by
  ext u v
  simp [onesMat, Matrix.hadamard_apply]

lemma hadamard_onesMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    A ⊙ onesMat N = A := by
  ext u v
  simp [onesMat, Matrix.hadamard_apply]

lemma onesMat_hadamard_onesMat {N : ℕ} :
    onesMat N ⊙ onesMat N = onesMat N := by
  ext u v
  simp [onesMat, Matrix.hadamard_apply]

lemma posSemidef_hadamard {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊙ B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_hadamard]
    have hAT : Aᵀ = A := by
      simpa [Matrix.IsHermitian,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have hBT : Bᵀ = B := by
      simpa [Matrix.IsHermitian,
          Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
    rw [hAT, hBT]
  · intro x
    have hspec := hA.isHermitian.spectral_theorem
    set U : Matrix (Fin N) (Fin N) ℝ :=
        (hA.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    set μ : Fin N → ℝ := hA.isHermitian.eigenvalues
    have hμ : ∀ r, 0 ≤ μ r := fun r => hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hA r
    have hA_eq : ∀ u v : Fin N, A u v = ∑ r : Fin N, μ r * U u r * U v r := by
      intro u v
      have huv := congr_fun (congr_fun hspec u) v
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.star_apply, star_trivial,
        U, μ] at huv ⊢
      rw [huv]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hquad : star x ⬝ᵥ ((A ⊙ B) *ᵥ x) =
        ∑ r : Fin N, μ r * (star (fun u => x u * U u r) ⬝ᵥ (B *ᵥ (fun u => x u * U u r))) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.hadamard_apply,
        Finset.mul_sum]
      simp_rw [hA_eq, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2
        ext u
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : ∀ u v : Fin N,
          x u * (μ r * U u r * U v r * B u v * x v) =
          μ r * (x u * U u r * (B u v * (x v * U v r))) := fun _ _ => by ring
      simp_rw [h1]
    rw [hquad]
    refine Finset.sum_nonneg fun r _ => ?_
    exact mul_nonneg (hμ r) (hB.dotProduct_mulVec_nonneg _)

def hadList {N : ℕ} : List (Matrix (Fin N) (Fin N) ℝ) → Matrix (Fin N) (Fin N) ℝ
  | [] => onesMat N
  | Q :: Qs => Q ⊙ hadList Qs

lemma hadList_entry {N : ℕ} :
    ∀ (Qs : List (Matrix (Fin N) (Fin N) ℝ)) (u v : Fin N),
      hadList Qs u v = (Qs.map fun Q => Q u v).prod
  | [], _, _ => by simp [hadList, onesMat]
  | Q :: Qs, u, v => by
    simp only [hadList, Matrix.hadamard_apply, List.map_cons, List.prod_cons]
    rw [hadList_entry Qs u v]

lemma hadList_posSemidef_sub {N : ℕ} (α : ℝ) (hα : 0 ≤ α) :
    ∀ (Qs : List (Matrix (Fin N) (Fin N) ℝ)),
      (∀ Q ∈ Qs, (Q - α • onesMat N).PosSemidef) →
      (hadList Qs - α ^ Qs.length • onesMat N).PosSemidef
  | [], _ => by
    simp only [hadList, List.length_nil, pow_zero, one_smul, sub_self]
    exact Matrix.PosSemidef.zero
  | Q :: Qs, hQs => by
    have hQ : (Q - α • onesMat N).PosSemidef := hQs Q List.mem_cons_self
    have htail : (hadList Qs - α ^ Qs.length • onesMat N).PosSemidef :=
      hadList_posSemidef_sub α hα Qs (fun M hM => hQs M (List.mem_cons_of_mem _ hM))
    set R1 : Matrix (Fin N) (Fin N) ℝ := Q - α • onesMat N
    set R2 : Matrix (Fin N) (Fin N) ℝ := hadList Qs - α ^ Qs.length • onesMat N
    have h_decomp : hadList (Q :: Qs) - α ^ (Q :: Qs).length • onesMat N =
        R1 ⊙ R2 + α • R2 + α ^ Qs.length • R1 := by
      ext u v
      simp only [R1, R2, hadList, List.length_cons, pow_succ', Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply, onesMat,
        Matrix.of_apply, smul_eq_mul]
      ring
    rw [h_decomp]
    refine Matrix.PosSemidef.add (Matrix.PosSemidef.add ?_ ?_) ?_
    · exact posSemidef_hadamard hQ htail
    · exact posSemidef_smul htail hα
    · exact posSemidef_smul hQ (pow_nonneg hα _)

lemma chebyshev_parity :
    ∀ n : ℕ,
      (Even n → ∀ d : ℕ, Odd d → (Polynomial.Chebyshev.T ℝ n).coeff d = 0) ∧
      (Odd n → ∀ d : ℕ, Even d → (Polynomial.Chebyshev.T ℝ n).coeff d = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · constructor
      · intro _ d hd
        rw [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.coeff_one]
        rcases eq_or_ne d 0 with rfl | hne
        · exact absurd hd (by decide)
        · exact ite_eq_right hne
      · intro hodd
        exact absurd hodd (by decide)
    · constructor
      · intro heven
        exact absurd heven (by decide)
      · intro _ d hd
        rw [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.coeff_X]
        rcases eq_or_ne 1 d with rfl | hne
        · exact absurd hd (by decide)
        · exact ite_eq_right hne
    · have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      have hrec : Polynomial.Chebyshev.T ℝ ↑(n + 2) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ↑(n + 1) - Polynomial.Chebyshev.T ℝ ↑n := by
        push_cast
        exact Polynomial.Chebyshev.T_add_two ℝ n
      rw [hrec]
      constructor
      · intro heven d hd
        have heven_n : Even n := by rcases heven with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        have hodd_np1 : Odd (n + 1) := by
          rcases heven_n with ⟨m, rfl⟩
          exact ⟨m, by ring⟩
        rw [Polynomial.coeff_sub, ih0.1 heven_n d hd, sub_zero, mul_assoc,
          Polynomial.coeff_ofNat_mul]
        rcases d with _ | d
        · exact absurd hd (by decide)
        · rw [Polynomial.coeff_X_mul]
          have hd_even : Even d := by
            rcases hd with ⟨m, hm⟩
            exact ⟨m, by omega⟩
          rw [ih1.2 hodd_np1 d hd_even, mul_zero]
      · intro hodd d hd
        have hodd_n : Odd n := by
          rcases hodd with ⟨k, hk⟩
          exact ⟨k - 1, by omega⟩
        have heven_np1 : Even (n + 1) := by
          rcases hodd_n with ⟨m, rfl⟩
          exact ⟨m + 1, by ring⟩
        rw [Polynomial.coeff_sub, ih0.2 hodd_n d hd, sub_zero, mul_assoc,
          Polynomial.coeff_ofNat_mul]
        rcases d with _ | d
        · rw [Polynomial.coeff_X_mul_zero, mul_zero]
        · rw [Polynomial.coeff_X_mul]
          have hd_odd : Odd d := by
            rcases hd with ⟨m, hm⟩
            exact ⟨m - 1, by omega⟩
          rw [ih1.1 heven_np1 d hd_odd, mul_zero]

lemma chebyshev_natDegree_le :
    ∀ n : ℕ, (Polynomial.Chebyshev.T ℝ n).natDegree ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · have hrec : Polynomial.Chebyshev.T ℝ ↑(n + 2) =
          2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ↑(n + 1) - Polynomial.Chebyshev.T ℝ ↑n := by
        push_cast
        exact Polynomial.Chebyshev.T_add_two ℝ n
      rw [hrec]
      refine le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le ?_ (le_trans (ih n (by omega)) (by omega)))
      refine le_trans (Polynomial.natDegree_mul_le) ?_
      have h2x : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by simp
      exact le_trans (Nat.add_le_add h2x (ih (n + 1) (by omega))) (by omega)

lemma matrix_pow_nonzero_walk {s : ℕ} (B : Matrix (Fin s) (Fin s) ℝ) :
    ∀ (d : ℕ) (a b : Fin s), (B ^ d) a b ≠ 0 →
      ∃ w : Fin (d + 1) → Fin s,
        w 0 = a ∧ w ⟨d, Nat.lt_succ_self d⟩ = b ∧
        ∀ j : Fin d, B (w ⟨j.val, by omega⟩) (w ⟨j.val + 1, by omega⟩) ≠ 0
  | 0, a, b, h => by
    simp only [pow_zero, Matrix.one_apply] at h
    have hab : a = b := by
      by_contra hne
      exact h (ite_eq_right hne)
    subst hab
    exact ⟨fun _ => a, rfl, rfl, fun j => Fin.elim0 j⟩
  | d + 1, a, b, h => by
    rw [pow_succ, Matrix.mul_apply] at h
    have hex : ∃ c : Fin s, (B ^ d) a c * B c b ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h (Finset.sum_eq_zero fun c _ => hall c)
    rcases hex with ⟨c, hc⟩
    have hc1 : (B ^ d) a c ≠ 0 := left_ne_zero_of_mul hc
    have hc2 : B c b ≠ 0 := right_ne_zero_of_mul hc
    rcases matrix_pow_nonzero_walk B d a c hc1 with ⟨w, hw0, hwd, hwstep⟩
    let w' : Fin (d + 2) → Fin s := fun t =>
      if ht : t.val ≤ d then w ⟨t.val, by omega⟩ else b
    refine ⟨w', ?_, ?_, ?_⟩
    · simp [w', hw0]
    · simp [w']
    · intro j
      dsimp only [w']
      by_cases hj : j.val + 1 ≤ d
      · have hj0 : j.val ≤ d := by omega
        rw [dite_eq_left hj0, dite_eq_left hj]
        exact hwstep ⟨j.val, by omega⟩
      · have hjd : j.val = d := by omega
        have hj0 : j.val ≤ d := by omega
        rw [dite_eq_left hj0, dite_eq_right hj]
        have heq : (⟨j.val, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
          Fin.ext hjd
        rw [heq, hwd]
        exact hc2

lemma trace_matrix_pow_eq_zero_of_walk_free {N k : ℕ} {c : Fin N → Fin N → Fin k}
    {m : ℝ} (hno : ¬ HasShortMonoOddCycle N k c m) (i : Fin k)
    {s : ℕ} (emb : Fin s → Fin N) (B : Matrix (Fin s) (Fin s) ℝ)
    (hB_supp : ∀ a b : Fin s, B a b ≠ 0 → emb a ≠ emb b ∧ c (emb a) (emb b) = i)
    {d : ℕ} (hd_odd : Odd d) (hd_le : (d : ℝ) ≤ m) :
    (B ^ d).trace = 0 := by
  have hd_pos : 0 < d := by
    rcases hd_odd with ⟨r, rfl⟩
    omega
  refine Finset.sum_eq_zero fun a _ => ?_
  by_contra hne
  rcases matrix_pow_nonzero_walk B d a a hne with ⟨w, hw0, hwd, hwstep⟩
  apply hno
  refine ⟨d, hd_pos, hd_odd, hd_le, i, fun j => emb (w ⟨j.val, by omega⟩), fun j => ?_⟩
  have hstep := hwstep j
  have hcond := hB_supp _ _ hstep
  by_cases hjlast : j.val + 1 < d
  · have hmod : (j.val + 1) % d = j.val + 1 := Nat.mod_eq_of_lt hjlast
    have hidx : (⟨(j.val + 1) % d, by omega⟩ : Fin (d + 1)) = ⟨j.val + 1, by omega⟩ :=
      Fin.ext hmod
    simpa [hidx] using hcond
  · have hj_eq : j.val + 1 = d := by omega
    have hmod : (j.val + 1) % d = 0 := by rw [hj_eq, Nat.mod_self]
    have hidx0 : (⟨(j.val + 1) % d, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext hmod
    have hidx_d : (⟨j.val + 1, by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
      Fin.ext hj_eq
    rw [hidx_d, hwd, ← hw0] at hcond
    simpa [hidx0] using hcond

lemma psd_entry_zero_of_diag_zero {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosSemidef) {u v : Fin N} (hvv : M v v = 0) : M u v = 0 := by
  by_contra huv
  by_cases heq : u = v
  · subst heq; exact huv hvv
  let t : ℝ := -(M u u + 1) / (2 * M u v)
  let x : Fin N → ℝ := fun w => if w = u then 1 else if w = v then t else 0
  have hnn := hM.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at hnn
  have hvu : M v u = M u v := by simpa using (congr_fun (congr_fun hM.isHermitian.eq v) u).symm
  have hx_eq : x ⬝ᵥ (M *ᵥ x) = M u u + 2 * t * M u v + t ^ 2 * M v v := by
    simp only [dotProduct, Matrix.mulVec, x]
    have hsum1 : ∀ a : Fin N, ∑ b : Fin N,
        M a b * (if b = u then (1 : ℝ) else if b = v then t else 0) =
        M a u + t * M a v := by
      intro a
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      have hmem_v : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ hmem_v]
      have hrest : ∑ b ∈ (Finset.univ.erase u).erase v,
          M a b * (if b = u then (1 : ℝ) else if b = v then t else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbu : b ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        have hbv : b ≠ v := (Finset.mem_erase.mp hb).1
        simp [hbu, hbv]
      rw [hrest, add_zero]
      simp [Ne.symm heq, mul_comm]
    simp_rw [hsum1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    have hmem_v : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ hmem_v]
    have hrest2 : ∑ a ∈ (Finset.univ.erase u).erase v,
        (if a = u then (1 : ℝ) else if a = v then t else 0) * (M a u + t * M a v) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      have hav : a ≠ v := (Finset.mem_erase.mp ha).1
      simp [hau, hav]
    rw [hrest2, add_zero]
    simp [Ne.symm heq, hvu]
    ring
  rw [hx_eq, hvv, mul_zero, add_zero] at hnn
  have ht_eval : 2 * t * M u v = -(M u u + 1) := by
    dsimp only [t]
    field_simp [huv]
  linarith

lemma symm_quad_bound_by_max_eig {s : ℕ} (hs : 0 < s) {B : Matrix (Fin s) (Fin s) ℝ}
    (hB : B.IsHermitian) (d : Fin s → ℝ) (hd : d ⬝ᵥ d = 1) :
    ∃ r0 : Fin s, (∀ r : Fin s, hB.eigenvalues r ≤ hB.eigenvalues r0) ∧
      d ⬝ᵥ (B *ᵥ d) ≤ hB.eigenvalues r0 := by
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨r0, _, hr0⟩ := Finset.exists_max_image Finset.univ hB.eigenvalues Finset.univ_nonempty
  refine ⟨r0, fun r => hr0 r (Finset.mem_univ r), ?_⟩
  set U : Matrix (Fin s) (Fin s) ℝ := (hB.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℝ)
  set μ : Fin s → ℝ := hB.eigenvalues
  set z : Fin s → ℝ := Uᵀ *ᵥ d
  have hspec := hB.spectral_theorem
  have hUTU : U * Uᵀ = 1 := by
    have hu := Unitary.coe_mul_star_self hB.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hz_norm : z ⬝ᵥ z = 1 := by
    calc z ⬝ᵥ z = (Uᵀ *ᵥ d) ⬝ᵥ (Uᵀ *ᵥ d) := rfl
      _ = d ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ d)) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      _ = d ⬝ᵥ ((U * Uᵀ) *ᵥ d) := by rw [Matrix.mulVec_mulVec]
      _ = d ⬝ᵥ d := by rw [hUTU, Matrix.one_mulVec]
      _ = 1 := hd
  have hquad : d ⬝ᵥ (B *ᵥ d) = ∑ r : Fin s, μ r * z r ^ 2 := by
    have hB_eq : B = U * Matrix.diagonal μ * Uᵀ := by
      simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec
    rw [hB_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change d ⬝ᵥ (U *ᵥ (Matrix.diagonal μ *ᵥ z)) = _
    have hz_eq : d ᵥ* U = z := by
      rw [← Matrix.mulVec_transpose]
    rw [Matrix.dotProduct_mulVec, hz_eq]
    change z ⬝ᵥ (Matrix.diagonal μ *ᵥ z) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hquad]
  calc ∑ r : Fin s, μ r * z r ^ 2
      ≤ ∑ r : Fin s, μ r0 * z r ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        exact mul_le_mul_of_nonneg_right (hr0 r (Finset.mem_univ r)) (sq_nonneg _)
    _ = μ r0 * (z ⬝ᵥ z) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = μ r0 := by rw [hz_norm, mul_one]

lemma hermitian_pow_trace {s : ℕ} {B : Matrix (Fin s) (Fin s) ℝ} (hB : B.IsHermitian) :
    ∀ d : ℕ, (B ^ d).trace = ∑ r : Fin s, hB.eigenvalues r ^ d := by
  intro d
  set U : Matrix (Fin s) (Fin s) ℝ := (hB.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℝ)
  set μ : Fin s → ℝ := hB.eigenvalues
  have hspec := hB.spectral_theorem
  have hUTU : Uᵀ * U = 1 := by
    have hu := Unitary.coe_star_mul_self hB.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hB_pow : ∀ e : ℕ, B ^ e = U * Matrix.diagonal (fun r => μ r ^ e) * Uᵀ := by
    intro e
    induction e with
    | zero =>
      have hUUT : U * Uᵀ = 1 := by
        have hu := Unitary.coe_mul_star_self hB.eigenvectorUnitary
        simpa [U, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_eq_transpose_of_trivial] using hu
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUUT]
    | succ e ih =>
      have hB1 : B = U * Matrix.diagonal μ * Uᵀ := by
        simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec
      rw [pow_succ, ih, hB1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hUTU, Matrix.one_mul,
          ← Matrix.mul_assoc (Matrix.diagonal fun r => μ r ^ e),
        Matrix.diagonal_mul_diagonal]
      refine congr_arg (fun D => U * (D * Uᵀ)) (congr_arg Matrix.diagonal (funext fun r => ?_))
      rw [pow_succ]
  rw [hB_pow d, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul, Matrix.trace_diagonal]

lemma cosh_le_one_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cosh x ≤ 1 + x ^ 2 := by
  have hx_abs : |x| ≤ 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hnx_abs : |(-x)| ≤ 1 := by rw [abs_neg]; exact hx_abs
  have h1 := Real.abs_exp_sub_one_sub_id_le hx_abs
  have h2 := Real.abs_exp_sub_one_sub_id_le hnx_abs
  have h1' : Real.exp x - 1 - x ≤ x ^ 2 := (abs_le.mp h1).2
  have h2' : Real.exp (-x) - 1 - (-x) ≤ (-x) ^ 2 := (abs_le.mp h2).2
  rw [Real.cosh_eq]
  linarith

lemma chebyshev_psd_bound {N k g : ℕ} {c : Fin N → Fin N → Fin k} {m : ℝ}
    (hN : N = 2 ^ k + 1)
    (hno : ¬ HasShortMonoOddCycle N k c m)
    (hg_odd : Odd g) (hg_le : (g : ℝ) ≤ m)
    (hdelta_le1 : Real.log (2 * (N : ℝ)) / (g : ℝ) ≤ 1)
    (i : Fin k) {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef) (htr : M.trace = 1)
    (hsupp : ∀ u v : Fin N, u ≠ v → c u v ≠ i → M u v = 0) :
    (∑ u : Fin N, ∑ v : Fin N, M u v) ≤
      2 + (Real.log (2 * (N : ℝ)) / (g : ℝ)) ^ 2 := by
  let S : Finset (Fin N) := Finset.univ.filter fun v : Fin N => 0 < M v v
  have hdiag_zero : ∀ v : Fin N, v ∉ S → M v v = 0 := by
    intro v hv
    have hv_le : M v v ≤ 0 := by
      simpa [S, Finset.mem_filter, not_lt] using hv
    exact le_antisymm hv_le (hM.diag_nonneg)
  have htr_S : ∑ v ∈ S, M v v = 1 := by
    have hfull : ∑ v ∈ Finset.univ, M v v = 1 := htr
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Fin N => 0 < M v v)] at hfull
    have hrest : ∑ v ∈ Finset.univ.filter (fun v : Fin N => ¬ 0 < M v v), M v v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      apply hdiag_zero v
      simpa [S] using hv
    rw [hrest, add_zero] at hfull
    exact hfull
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at htr_S
    norm_num at htr_S
  let s : ℕ := S.card
  have hs_pos : 0 < s := Finset.card_pos.mpr hS_ne
  have hs_le_N : s ≤ N := by simpa [s] using Finset.card_le_univ S
  let eqv : S ≃ Fin s := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let emb : Fin s → Fin N := fun a => (eqv.symm a).1
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    exact eqv.symm.injective (Subtype.ext hab)
  have hemb_pos : ∀ a : Fin s, 0 < M (emb a) (emb a) := by
    intro a
    exact (Finset.mem_filter.mp (eqv.symm a).2).2
  have hzero_outside : ∀ u v : Fin N, u ∉ S ∨ v ∉ S → M u v = 0 := by
    intro u v huv
    rcases huv with hu | hv
    · have hMvu : M v u = 0 := psd_entry_zero_of_diag_zero hM (hdiag_zero u hu)
      simpa using (congr_fun (congr_fun hM.isHermitian.eq v) u).trans hMvu
    · exact psd_entry_zero_of_diag_zero hM (hdiag_zero v hv)
  have hsum_reduce : (∑ u : Fin N, ∑ v : Fin N, M u v) =
      ∑ a : Fin s, ∑ b : Fin s, M (emb a) (emb b) := by
    have hsplit_outer : (∑ u : Fin N, ∑ v : Fin N, M u v) =
        ∑ u ∈ S, ∑ v ∈ S, M u v := by
      have h1 : (∑ u : Fin N, ∑ v : Fin N, M u v) = ∑ u ∈ S, ∑ v : Fin N, M u v := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => u ∈ S)]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hz : ∑ u ∈ Finset.univ.filter (fun u => u ∉ S), ∑ v : Fin N, M u v = 0 := by
          refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v _ => ?_
          exact hzero_outside u v (Or.inl (Finset.mem_filter.mp hu).2)
        rw [hz, add_zero]
      rw [h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ S)]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hz : ∑ v ∈ Finset.univ.filter (fun v => v ∉ S), M u v = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        exact hzero_outside u v (Or.inr (Finset.mem_filter.mp hv).2)
      rw [hz, add_zero]
    rw [hsplit_outer]
    have hbij : ∀ (g : Fin N → ℝ), ∑ v ∈ S, g v = ∑ b : Fin s, g (emb b) := by
      intro g
      rw [← Finset.sum_coe_sort S]
      refine Fintype.sum_equiv eqv (fun x : S => g x.1) (fun b => g (emb b)) fun x => ?_
      dsimp only [emb]
      rw [Equiv.symm_apply_apply]
    rw [hbij]
    refine Finset.sum_congr rfl fun a _ => hbij _
  have htrace_reduce : (∑ a : Fin s, M (emb a) (emb a)) = 1 := by
    rw [← htr_S, ← Finset.sum_coe_sort S]
    symm
    refine Fintype.sum_equiv eqv (fun x : S => M x.1 x.1) (fun a => M (emb a) (emb a)) fun x => ?_
    dsimp only [emb]
    rw [Equiv.symm_apply_apply]
  let d : Fin s → ℝ := fun a => Real.sqrt (M (emb a) (emb a))
  have hd_pos : ∀ a : Fin s, 0 < d a := fun a => Real.sqrt_pos.mpr (hemb_pos a)
  have hd_sq : ∀ a : Fin s, d a ^ 2 = M (emb a) (emb a) :=
    fun a => Real.sq_sqrt (le_of_lt (hemb_pos a))
  have hd_norm : d ⬝ᵥ d = 1 := by
    simp only [dotProduct]
    have : ∑ a : Fin s, d a * d a = ∑ a : Fin s, M (emb a) (emb a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sq, hd_sq a]
    rw [this, htrace_reduce]
  let B : Matrix (Fin s) (Fin s) ℝ :=
    Matrix.of fun a b => if a = b then 0 else M (emb a) (emb b) / (d a * d b)
  have hB_symm : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [B]
    · have hba : b ≠ a := Ne.symm hab
      have hMab := congr_fun (congr_fun hM.isHermitian.eq (emb a)) (emb b)
      simp only [Matrix.conjTranspose_apply, star_trivial] at hMab
      simp only [B, Matrix.of_apply, Matrix.transpose_apply, hba, hab, ↓reduceIte]
      rw [hMab, mul_comm (d a) (d b)]
  have hB_supp : ∀ a b : Fin s, B a b ≠ 0 → emb a ≠ emb b ∧ c (emb a) (emb b) = i := by
    intro a b hab
    have hne : a ≠ b := by
      intro heq
      subst heq
      simp [B] at hab
    have hemb_ne : emb a ≠ emb b := fun h => hne (hemb_inj h)
    refine ⟨hemb_ne, ?_⟩
    by_contra hc
    have hMz := hsupp (emb a) (emb b) hemb_ne hc
    simp [B, hne, hMz] at hab
  have h1B_psd : (1 + B).PosSemidef := by
    have hsubM := hM.submatrix emb
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
        Matrix.transpose_one]
      have hBT : Bᵀ = B := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB_symm.eq
      rw [hBT]
    · intro x
      let y : Fin s → ℝ := fun a => x a / d a
      have hy_nonneg := hsubM.dotProduct_mulVec_nonneg y
      simp only [star_trivial] at hy_nonneg ⊢
      have heq_qf : x ⬝ᵥ ((1 + B) *ᵥ x) = y ⬝ᵥ ((M.submatrix emb emb) *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
          B, y, Matrix.submatrix_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hda : d a ≠ 0 := ne_of_gt (hd_pos a)
        have hdb : d b ≠ 0 := ne_of_gt (hd_pos b)
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, add_zero, one_mul]
          rw [← hd_sq a]
          field_simp [hda]
        · simp only [hab, ↓reduceIte, zero_add]
          field_simp [hda, hdb]
      rw [heq_qf]
      exact hy_nonneg
  have heig_ge : ∀ r : Fin s, -1 ≤ hB_symm.eigenvalues r := by
    intro r
    set U : Matrix (Fin s) (Fin s) ℝ := (hB_symm.eigenvectorUnitary : Matrix (Fin s) (Fin s) ℝ)
    let u : Fin s → ℝ := fun a => U a r
    have h1B_nn := h1B_psd.dotProduct_mulVec_nonneg u
    simp only [star_trivial] at h1B_nn
    have hUTU : Uᵀ * U = 1 := by
      have hu := Unitary.coe_star_mul_self hB_symm.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hu
    have hu_norm : u ⬝ᵥ u = 1 := by
      have hrr := congr_fun (congr_fun hUTU r) r
      simpa [dotProduct, U, u, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hrr
    have hspec := hB_symm.spectral_theorem
    have hBu : B *ᵥ u = hB_symm.eigenvalues r • u := by
      have hB_eq : B = U * Matrix.diagonal hB_symm.eigenvalues * Uᵀ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hspec
      ext a
      have hu_col : (Uᵀ *ᵥ u) = fun t => if t = r then (1 : ℝ) else 0 := by
        ext t
        have htr := congr_fun (congr_fun hUTU t) r
        by_cases htr_eq : t = r
        · subst htr_eq
          simpa [u, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.one_apply] using htr
        · simpa [u, htr_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Matrix.one_apply] using htr
      conv_lhs => rw [hB_eq]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu_col]
      rw [show (Matrix.diagonal hB_symm.eigenvalues *ᵥ fun t => if t = r then (1 : ℝ) else 0) =
          fun t => if t = r then hB_symm.eigenvalues t else 0 from by
        ext t
        simp [Matrix.mulVec_diagonal]]
      have hsum : (U *ᵥ fun t => if t = r then hB_symm.eigenvalues t else 0) a =
          hB_symm.eigenvalues r * U a r := by
        simp [Matrix.mulVec, dotProduct]; ring
      rw [hsum]
      rfl
    have hval : u ⬝ᵥ ((1 + B) *ᵥ u) = 1 + hB_symm.eigenvalues r := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hBu, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hu_norm, mul_one]
    linarith
  have hsum_dBd : (∑ a : Fin s, ∑ b : Fin s, M (emb a) (emb b)) = 1 + d ⬝ᵥ (B *ᵥ d) := by
    rw [← htrace_reduce]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, B, Finset.mul_sum]
    have hdiag_split : ∑ a : Fin s, ∑ b : Fin s, M (emb a) (emb b) =
        (∑ a : Fin s, M (emb a) (emb a)) +
        ∑ a : Fin s, ∑ b : Fin s, (if a = b then 0 else M (emb a) (emb b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : M (emb a) (emb a) = ∑ b : Fin s, (if a = b then M (emb a) (emb b) else 0) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a = b <;> simp [hab]
    rw [hdiag_split]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    · have hda : d a ≠ 0 := ne_of_gt (hd_pos a)
      have hdb : d b ≠ 0 := ne_of_gt (hd_pos b)
      simp only [hab, ↓reduceIte]
      field_simp [hda, hdb]
  rw [hsum_reduce, hsum_dBd]
  obtain ⟨r0, _, hquad_le⟩ := symm_quad_bound_by_max_eig hs_pos hB_symm d hd_norm
  set μ0 : ℝ := hB_symm.eigenvalues r0
  by_cases hμ1 : μ0 ≤ 1
  · have hnn : 0 ≤ (Real.log (2 * (N : ℝ)) / (g : ℝ)) ^ 2 := sq_nonneg _
    linarith
  · push Not at hμ1
    have hg_pos : 0 < g := by rcases hg_odd with ⟨r, rfl⟩; omega
    have hT_tr : (∑ r : Fin s, (Polynomial.Chebyshev.T ℝ g).eval (hB_symm.eigenvalues r)) = 0 := by
      have hdeg_lt : (Polynomial.Chebyshev.T ℝ g).natDegree < g + 1 :=
        Nat.lt_succ_of_le (chebyshev_natDegree_le g)
      have hpoly_eq : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ g).eval x =
          ∑ d ∈ Finset.range (g + 1), (Polynomial.Chebyshev.T ℝ g).coeff d * x ^ d := by
        intro x
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ hdeg_lt]
        have hsum_eval : ∀ (t : Finset ℕ) (f : ℕ → Polynomial ℝ),
            (∑ m ∈ t, f m).eval x = ∑ m ∈ t, (f m).eval x := by
          intro t f
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih => simp [Finset.sum_insert ha, ih]
        rw [hsum_eval]
        refine Finset.sum_congr rfl fun d _ => by simp
      simp_rw [hpoly_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [← Finset.mul_sum]
      by_cases hd_even : Even d
      · rw [(chebyshev_parity g).2 hg_odd d hd_even, zero_mul]
      · have hd_odd : Odd d := Nat.not_even_iff_odd.mp hd_even
        have hd_le_g : (d : ℝ) ≤ m := by
          have hd_nat : d ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          exact le_trans (Nat.cast_le.mpr hd_nat) hg_le
        have htr0 := trace_matrix_pow_eq_zero_of_walk_free hno i emb B hB_supp hd_odd hd_le_g
        rw [hermitian_pow_trace hB_symm d] at htr0
        rw [htr0, mul_zero]
    have hT_ge : ∀ r : Fin s, -1 ≤ (Polynomial.Chebyshev.T ℝ g).eval (hB_symm.eigenvalues r) := by
      intro r
      by_cases hr1 : hB_symm.eigenvalues r ≤ 1
      · exact (Polynomial.Chebyshev.eval_T_real_mem_Icc g ⟨heig_ge r, hr1⟩).1
      · have h1 := Polynomial.Chebyshev.one_le_eval_T_real g (le_of_not_ge hr1)
        linarith
    have hT_r0_le : (Polynomial.Chebyshev.T ℝ g).eval μ0 ≤ (N : ℝ) - 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun r : Fin s => (Polynomial.Chebyshev.T ℝ g).eval (hB_symm.eigenvalues r))
        (Finset.mem_univ r0)
      rw [hT_tr] at hsplit
      have hrest : ∑ r ∈ Finset.univ.erase r0,
          (Polynomial.Chebyshev.T ℝ g).eval (hB_symm.eigenvalues r) ≥ -((s : ℝ) - 1) := by
        have h1 : (Finset.univ.erase r0).card = s - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_fin]
        calc ∑ r ∈ Finset.univ.erase r0,
              (Polynomial.Chebyshev.T ℝ g).eval (hB_symm.eigenvalues r)
            ≥ ∑ _r ∈ Finset.univ.erase r0, (-1 : ℝ) :=
              Finset.sum_le_sum fun r _ => hT_ge r
          _ = -((s : ℝ) - 1) := by
              rw [Finset.sum_const, h1, nsmul_eq_mul, Nat.cast_sub (Nat.succ_le_of_lt hs_pos)]
              ring
      have hsN_real : (s : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hs_le_N
      dsimp only [μ0]
      linarith
    set θ : ℝ := Real.arcosh μ0
    have hθ_pos : 0 < θ := Real.arcosh_pos hμ1
    have hμ0_eq : μ0 = Real.cosh θ := (Real.cosh_arcosh (le_of_lt hμ1)).symm
    have hT_cosh : (Polynomial.Chebyshev.T ℝ g).eval μ0 = Real.cosh ((g : ℝ) * θ) := by
      rw [hμ0_eq]
      exact Polynomial.Chebyshev.T_real_cosh θ g
    have hexp_le : Real.exp ((g : ℝ) * θ) ≤ 2 * (N : ℝ) := by
      have hc : Real.exp ((g : ℝ) * θ) / 2 ≤ Real.cosh ((g : ℝ) * θ) := by
        rw [Real.cosh_eq]
        have hepos : 0 < Real.exp (-((g : ℝ) * θ)) := Real.exp_pos _
        linarith
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
        have : 1 ≤ N := by rw [hN]; exact Nat.succ_pos _
        exact Nat.one_le_cast.mpr this
      linarith
    have hθ_le : θ ≤ Real.log (2 * (N : ℝ)) / (g : ℝ) := by
      have hN_pos : 0 < N := by rw [hN]; exact Nat.succ_pos _
      have h2N_pos : 0 < 2 * (N : ℝ) := by positivity
      have hlog : (g : ℝ) * θ ≤ Real.log (2 * (N : ℝ)) := by
        rw [← Real.log_exp ((g : ℝ) * θ)]
        exact Real.log_le_log (Real.exp_pos _) hexp_le
      have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
      exact (le_div_iff₀ hgR).mpr (by linarith)
    have hμ_le_cosh : μ0 ≤ Real.cosh (Real.log (2 * (N : ℝ)) / (g : ℝ)) := by
      rw [hμ0_eq]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg (le_of_lt hθ_pos), abs_of_nonneg (le_trans (le_of_lt hθ_pos) hθ_le)]
        exact hθ_le)
    have hδ0 : 0 ≤ Real.log (2 * (N : ℝ)) / (g : ℝ) := le_trans (le_of_lt hθ_pos) hθ_le
    have hcosh_le := cosh_le_one_add_sq hδ0 hdelta_le1
    linarith

lemma opt_linear_ineq (A : ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hquad : ∀ t : ℝ, 0 < t → t < 1 → 2 * t * A ≤ t ^ 2 * B) :
    A ≤ 0 := by
  by_contra hA
  push Not at hA
  let t : ℝ := min (1 / 2) (A / (B + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hA (by linarith))
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1 := hquad t ht_pos ht_lt1
  have h2 : 2 * A ≤ t * B := by
    have ht_pos2 : 0 < 2 * t := by linarith
    have : t * (2 * A) ≤ t * (t * B) := by linarith
    exact le_of_mul_le_mul_left this ht_pos
  have ht_le : t ≤ A / (B + 1) := min_le_right _ _
  have h3 : t * B ≤ A * B / (B + 1) := by
    have hmul := mul_le_mul_of_nonneg_right ht_le hB
    rw [div_mul_eq_mul_div] at hmul
    exact hmul
  have h4 : A * B / (B + 1) < A := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith

lemma color_dual_matrix {N k g : ℕ} {c : Fin N → Fin N → Fin k} {m : ℝ}
    (hN : N = 2 ^ k + 1)
    (hno : ¬ HasShortMonoOddCycle N k c m)
    (hc : IsColouring N k c)
    (hg_odd : Odd g) (hg_le : (g : ℝ) ≤ m)
    (hdelta_le1 : Real.log (2 * (N : ℝ)) / (g : ℝ) ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (i : Fin k) :
    let t : ℝ := 2 + (Real.log (2 * (N : ℝ)) / (g : ℝ)) ^ 2 + ε
    ∃ Q : Matrix (Fin N) (Fin N) ℝ,
      (Q - (1 / t) • onesMat N).PosSemidef ∧
      (∀ v : Fin N, Q v v = 1) ∧
      (∀ u v : Fin N, u ≠ v → c u v = i → Q u v = 0) := by
  intro t
  have hN_pos : 0 < N := by rw [hN]; exact Nat.succ_pos _
  have ht_pos : 0 < t := by
    have : 0 ≤ (Real.log (2 * (N : ℝ)) / (g : ℝ)) ^ 2 := sq_nonneg _
    dsimp only [t]
    linarith
  have ht_gt2 : 2 < t := by
    have : 0 ≤ (Real.log (2 * (N : ℝ)) / (g : ℝ)) ^ 2 := sq_nonneg _
    dsimp only [t]
    linarith
  let S_vec : Set (Fin N × Fin N → ℝ) :=
    { f | (matOfFun f).PosSemidef ∧ (matOfFun f).trace = 1 }
  have hS_box : S_vec ⊆ Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1 := by
    intro f hf p _
    rcases hf with ⟨hM, htr⟩
    have hdiag_nn : ∀ u : Fin N, 0 ≤ f (u, u) := fun u => hM.diag_nonneg
    have hdiag_le1 : ∀ u : Fin N, f (u, u) ≤ 1 := by
      intro u
      have hu := Finset.single_le_sum (fun w _ => hdiag_nn w) (Finset.mem_univ u)
      exact le_trans hu htr.le
    rcases p with ⟨u, v⟩
    by_cases heq : u = v
    · subst heq
      exact ⟨by linarith [hdiag_nn u], hdiag_le1 u⟩
    · have hMvu : f (v, u) = f (u, v) := by
        simpa [matOfFun] using (congr_fun (congr_fun hM.isHermitian.eq v) u).symm
      let x1 : Fin N → ℝ := fun w => if w = u then 1 else if w = v then 1 else 0
      let x2 : Fin N → ℝ := fun w => if w = u then 1 else if w = v then -1 else 0
      have hcalc : ∀ α : ℝ,
          let x : Fin N → ℝ := fun w => if w = u then 1 else if w = v then α else 0
          x ⬝ᵥ ((matOfFun f) *ᵥ x) = f (u, u) + 2 * α * f (u, v) + α ^ 2 * f (v, v) := by
        intro α x
        simp only [dotProduct, Matrix.mulVec, matOfFun, Matrix.of_apply, x]
        have hsum1 : ∀ a : Fin N, ∑ b : Fin N,
            f (a, b) * (if b = u then (1 : ℝ) else if b = v then α else 0) =
            f (a, u) + α * f (a, v) := by
          intro a
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
          have hmv : v ∈ Finset.univ.erase u :=
              Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ v⟩
          rw [← Finset.add_sum_erase _ _ hmv]
          have hr : ∑ b ∈ (Finset.univ.erase u).erase v,
              f (a, b) * (if b = u then (1 : ℝ) else if b = v then α else 0) = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            have hbu : b ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
            have hbv : b ≠ v := (Finset.mem_erase.mp hb).1
            simp [hbu, hbv]
          rw [hr, add_zero]
          simp [Ne.symm heq, mul_comm]
        simp_rw [hsum1]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        have hmv : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase _ _ hmv]
        have hr2 : ∑ a ∈ (Finset.univ.erase u).erase v,
            (if a = u then (1 : ℝ) else if a = v then α else 0) *
                (f (a, u) + α * f (a, v)) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          have hav : a ≠ v := (Finset.mem_erase.mp ha).1
          simp [hau, hav]
        rw [hr2, add_zero]
        simp [Ne.symm heq, hMvu]
        ring
      have hp1 : 0 ≤ f (u, u) + 2 * 1 * f (u, v) + 1 ^ 2 * f (v, v) := by
        simpa [hcalc 1] using hM.dotProduct_mulVec_nonneg
            (fun w => if w = u then 1 else if w = v then 1 else 0)
      have hp2 : 0 ≤ f (u, u) + 2 * (-1) * f (u, v) + (-1) ^ 2 * f (v, v) := by
        simpa [hcalc (-1)] using hM.dotProduct_mulVec_nonneg
            (fun w => if w = u then 1 else if w = v then -1 else 0)
      exact ⟨by linarith [hdiag_le1 u, hdiag_le1 v], by linarith [hdiag_le1 u, hdiag_le1 v]⟩
  have hS_closed : IsClosed S_vec := by
    have h1 : IsClosed { f : Fin N × Fin N → ℝ | (matOfFun f).IsHermitian } := by
      have heq : { f : Fin N × Fin N → ℝ | (matOfFun f).IsHermitian } =
          ⋂ u : Fin N, ⋂ v : Fin N, { f : Fin N × Fin N → ℝ | f (v, u) = f (u, v) } := by
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsHermitian,
          Matrix.conjTranspose_eq_transpose_of_trivial]
        constructor
        · intro h u v
          have huv := congr_fun (congr_fun h u) v
          simpa [matOfFun] using huv
        · intro h
          ext u v
          exact h u v
      rw [heq]
      refine isClosed_iInter fun u => isClosed_iInter fun v => ?_
      exact isClosed_eq (continuous_apply (v, u)) (continuous_apply (u, v))
    have h2 : IsClosed { f : Fin N × Fin N → ℝ | ∀ x : Fin N → ℝ,
        0 ≤ ∑ u : Fin N, ∑ v : Fin N, x u * f (u, v) * x v } := by
      have heq : { f : Fin N × Fin N → ℝ | ∀ x : Fin N → ℝ,
          0 ≤ ∑ u : Fin N, ∑ v : Fin N, x u * f (u, v) * x v } =
          ⋂ x : Fin N → ℝ, { f : Fin N × Fin N → ℝ |
            0 ≤ ∑ u : Fin N, ∑ v : Fin N, x u * f (u, v) * x v } := by
        ext f; simp
      rw [heq]
      refine isClosed_iInter fun x => isClosed_le continuous_const ?_
      exact continuous_finset_sum' Finset.univ fun u _ =>
        continuous_finset_sum' Finset.univ fun v _ =>
          ((continuous_const.mul (continuous_apply (u, v))).mul continuous_const)
    have h3 : IsClosed { f : Fin N × Fin N → ℝ | (matOfFun f).trace = 1 } :=
      isClosed_eq (continuous_finset_sum' Finset.univ fun v _ => continuous_apply (v, v))
          continuous_const
    have hS_eq : S_vec =
        ({ f | (matOfFun f).IsHermitian } ∩
         { f | ∀ x : Fin N → ℝ, 0 ≤ ∑ u : Fin N, ∑ v : Fin N, x u * f (u, v) * x v }) ∩
        { f | (matOfFun f).trace = 1 } := by
      ext f
      simp only [S_vec, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Matrix.posSemidef_iff_dotProduct_mulVec, star_trivial]
      constructor
      · rintro ⟨⟨hH, hqf⟩, htr⟩
        refine ⟨⟨hH, fun x => ?_⟩, htr⟩
        simpa [dotProduct, Matrix.mulVec, matOfFun, Finset.mul_sum, mul_assoc] using hqf x
      · rintro ⟨⟨hH, hqf⟩, htr⟩
        refine ⟨⟨hH, fun x => ?_⟩, htr⟩
        simpa [dotProduct, Matrix.mulVec, matOfFun, Finset.mul_sum, mul_assoc] using hqf x
    rw [hS_eq]
    exact (h1.inter h2).inter h3
  have hS_compact : IsCompact S_vec :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hS_closed hS_box
  let mask : Fin N × Fin N → Bool := fun p => decide (p.1 ≠ p.2 ∧ c p.1 p.2 ≠ i)
  let ψ : (Fin N × Fin N → ℝ) × ℝ → ℝ × (Fin N × Fin N → ℝ) := fun q =>
    (q.2 * ∑ p : Fin N × Fin N, q.1 p, fun p => if mask p then q.1 p else 0)
  have hψ_cont : Continuous ψ := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_snd.mul
        (continuous_finset_sum' Finset.univ fun p _ => (continuous_apply p).comp continuous_fst)
    · refine continuous_pi fun p => ?_
      by_cases hp : mask p
      · simp only [hp]
        exact (continuous_apply p).comp continuous_fst
      · simp only [hp]
        exact continuous_const
  let F_down : Set (ℝ × (Fin N × Fin N → ℝ)) := ψ '' (S_vec ×ˢ Set.Icc (0 : ℝ) 1)
  have hF_compact : IsCompact F_down := (hS_compact.prod isCompact_Icc).image hψ_cont
  let f_id : Fin N × Fin N → ℝ := fun p => if p.1 = p.2 then (1 : ℝ) / N else 0
  have hf_id_mem : f_id ∈ S_vec := by
    have hM_id : matOfFun f_id = ((1 : ℝ) / N) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext u v
      by_cases h : u = v <;> simp [matOfFun, f_id, h]
    refine ⟨?_, ?_⟩
    · rw [hM_id]
      exact posSemidef_smul posSemidef_one (by positivity)
    · rw [hM_id, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
      field_simp [hNR]
  have h10_mem : (1, 0) ∈ F_down := by
    refine ⟨(f_id, 1), ⟨hf_id_mem, by norm_num, le_rfl⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [ψ, one_mul]
      have : ∑ p : Fin N × Fin N, f_id p = ∑ u : Fin N, ∑ v : Fin N, f_id (u, v) :=
        Fintype.sum_prod_type f_id
      rw [this]
      have hrow : ∀ u : Fin N, ∑ v : Fin N, f_id (u, v) = (1 : ℝ) / N := by
        intro u
        rw [Finset.sum_eq_single u]
        · simp [f_id]
        · intro v _ hv; simp [f_id, Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ u) h
      simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
      field_simp [hNR]
    · ext p
      by_cases hp : p.1 ≠ p.2 ∧ c p.1 p.2 ≠ i
      · simp [ψ, mask, hp, f_id]
      · simp [ψ, mask, hp]
  have hF_ne : F_down.Nonempty := ⟨(1, 0), h10_mem⟩
  let distSq : ℝ × (Fin N × Fin N → ℝ) → ℝ :=
    fun q => (t - q.1) ^ 2 + ∑ p : Fin N × Fin N, (q.2 p) ^ 2
  have hdist_cont : Continuous distSq :=
    ((continuous_const.sub continuous_fst).pow 2).add
      (continuous_finset_sum' Finset.univ fun p _ =>
          ((continuous_apply p).comp continuous_snd).pow 2)
  obtain ⟨⟨r0, z0⟩, hz0_mem, hz0_min⟩ := hF_compact.exists_isMinOn hF_ne hdist_cont.continuousOn
  have hr0_le_t : r0 ≤ t := by
    by_contra hgt
    push Not at hgt
    rcases hz0_mem with ⟨⟨f0, θ0⟩, ⟨hf0_mem, hθ0_0, hθ0_1⟩, hψ_eq⟩
    have hr0_eq : θ0 * ∑ p, f0 p = r0 := congr_arg Prod.fst hψ_eq
    have hz0_eq : (fun p => if mask p then f0 p else 0) = z0 := congr_arg Prod.snd hψ_eq
    have hsum_pos : 0 < ∑ p, f0 p := by
      have hM0_sum : 0 ≤ ∑ p, f0 p := by
        have := hf0_mem.1.dotProduct_mulVec_nonneg (fun _ => 1)
        simpa [star_trivial, dotProduct, Matrix.mulVec, matOfFun, Fintype.sum_prod_type] using this
      nlinarith
    let θ' : ℝ := t / ∑ p, f0 p
    have hθ'_0 : 0 ≤ θ' := div_nonneg (le_of_lt ht_pos) (le_of_lt hsum_pos)
    have hθ'_1 : θ' ≤ 1 := by
      rw [div_le_one hsum_pos]
      have hθ_sum : θ0 * ∑ p, f0 p ≤ 1 * ∑ p, f0 p :=
          mul_le_mul_of_nonneg_right hθ0_1 (le_of_lt hsum_pos)
      linarith
    have htz0_mem : (t, z0) ∈ F_down := by
      refine ⟨(f0, θ'), ⟨hf0_mem, hθ'_0, hθ'_1⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · simp [ψ, θ', ne_of_gt hsum_pos]
      · exact hz0_eq
    have hle : distSq (r0, z0) ≤ distSq (t, z0) := hz0_min htz0_mem
    have hlt : distSq (t, z0) < distSq (r0, z0) := by
      dsimp only [distSq]
      have hsq_pos : 0 < (t - r0) ^ 2 := sq_pos_of_ne_zero (by linarith)
      linarith
    linarith
  have ht0_not_mem : (t, 0) ∉ F_down := by
    rintro ⟨⟨f, θ⟩, ⟨hf_mem, hθ0, hθ1⟩, hψ_eq⟩
    have hf_supp : ∀ u v : Fin N, u ≠ v → c u v ≠ i → f (u, v) = 0 := by
      intro u v huv hcuv
      have hp : mask (u, v) = true := by simp [mask, huv, hcuv]
      have hcomp := congr_fun (congr_arg Prod.snd hψ_eq) (u, v)
      simpa [ψ, hp] using hcomp
    have hbd := chebyshev_psd_bound hN hno hg_odd hg_le hdelta_le1 i
      hf_mem.1 hf_mem.2 hf_supp
    have hf_sum_le : ∑ p : Fin N × Fin N, f p ≤ 2 + (Real.log (2 * (N : ℝ)) / (g : ℝ)) ^ 2 := by
      simpa [matOfFun, Fintype.sum_prod_type] using hbd
    have hf_sum_nn : 0 ≤ ∑ p : Fin N × Fin N, f p := by
      have := hf_mem.1.dotProduct_mulVec_nonneg (fun _ => 1)
      simpa [star_trivial, dotProduct, Matrix.mulVec, matOfFun, Fintype.sum_prod_type] using this
    have ht_eq : θ * ∑ p : Fin N × Fin N, f p = t := congr_arg Prod.fst hψ_eq
    have h1 : θ * ∑ p : Fin N × Fin N, f p ≤ 1 * ∑ p : Fin N × Fin N, f p :=
      mul_le_mul_of_nonneg_right hθ1 hf_sum_nn
    linarith
  have hF_convex : ∀ (q1 q2 : ℝ × (Fin N × Fin N → ℝ)), q1 ∈ F_down → q2 ∈ F_down →
      ∀ α : ℝ, 0 < α → α < 1 → ((1 - α) * q1.1 + α * q2.1, (1 - α) • q1.2 + α • q2.2) ∈ F_down := by
    rintro q1 q2 ⟨⟨f1, θ1⟩, ⟨hf1, hθ1_0, hθ1_1⟩, rfl⟩ ⟨⟨f2, θ2⟩, ⟨hf2, hθ2_0, hθ2_1⟩, rfl⟩ α hα0 hα1
    let f : Fin N × Fin N → ℝ := (1 - α) • f1 + α • f2
    have hmat_f : matOfFun f = (1 - α) • matOfFun f1 + α • matOfFun f2 := by
      ext u v; simp [matOfFun, f]
    have hf_mem : f ∈ S_vec := by
      refine ⟨?_, ?_⟩
      · rw [hmat_f]
        exact (posSemidef_smul hf1.1 (by linarith)).add (posSemidef_smul hf2.1 (le_of_lt hα0))
      · rw [hmat_f, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hf1.2, hf2.2,
          smul_eq_mul, smul_eq_mul]
        ring
    have hsum_nn1 : 0 ≤ ∑ p, f1 p := by
      have := hf1.1.dotProduct_mulVec_nonneg (fun _ => 1)
      simpa [star_trivial, dotProduct, Matrix.mulVec, matOfFun, Fintype.sum_prod_type] using this
    have hsum_nn2 : 0 ≤ ∑ p, f2 p := by
      have := hf2.1.dotProduct_mulVec_nonneg (fun _ => 1)
      simpa [star_trivial, dotProduct, Matrix.mulVec, matOfFun, Fintype.sum_prod_type] using this
    have hsum_eq : ∑ p, f p = (1 - α) * ∑ p, f1 p + α * ∑ p, f2 p := by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
    have hnum_nn : 0 ≤ (1 - α) * (θ1 * ∑ p, f1 p) + α * (θ2 * ∑ p, f2 p) := by
      exact add_nonneg (mul_nonneg (by linarith) (mul_nonneg hθ1_0 hsum_nn1))
        (mul_nonneg (le_of_lt hα0) (mul_nonneg hθ2_0 hsum_nn2))
    have hnum_le : (1 - α) * (θ1 * ∑ p, f1 p) + α * (θ2 * ∑ p, f2 p) ≤ ∑ p, f p := by
      rw [hsum_eq]
      have h1 :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ1_1 hsum_nn1)
          (by linarith : 0 ≤ 1 - α)
      have h2 :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ2_1 hsum_nn2) (le_of_lt hα0)
      linarith
    by_cases hsum0 : ∑ p, f p = 0
    · refine ⟨(f, 0), ⟨hf_mem, le_rfl, by norm_num⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · simp only [ψ, zero_mul]
        linarith
      · ext p
        simp only [ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f]
        by_cases hp : mask p <;> simp [hp]
    · have hsum_pos : 0 < ∑ p, f p := lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
      let θ := ((1 - α) * (θ1 * ∑ p, f1 p) + α * (θ2 * ∑ p, f2 p)) / ∑ p, f p
      refine ⟨(f, θ), ⟨hf_mem, div_nonneg hnum_nn (le_of_lt hsum_pos),
          (div_le_one hsum_pos).mpr hnum_le⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · simp [ψ, θ, ne_of_gt hsum_pos]
      · ext p
        simp only [ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f]
        by_cases hp : mask p <;> simp [hp]
  have hvar : ∀ q ∈ F_down, (t - r0) * (q.1 - r0) + ∑ p, (-z0 p) * (q.2 p - z0 p) ≤ 0 := by
    intro q hq
    refine opt_linear_ineq _ ((q.1 - r0) ^ 2 + ∑ p, (q.2 p - z0 p) ^ 2)
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) fun α hα0 hα1 => ?_
    have hq_conv := hF_convex (r0, z0) q hz0_mem hq α hα0 hα1
    have hmin : distSq (r0, z0) ≤ distSq ((1 - α) * r0 + α * q.1, (1 - α) • z0 + α • q.2) :=
      hz0_min hq_conv
    dsimp only [distSq] at hmin
    have hexpand1 : (t - ((1 - α) * r0 + α * q.1)) ^ 2 =
        (t - r0) ^ 2 - 2 * α * ((t - r0) * (q.1 - r0)) + α ^ 2 * (q.1 - r0) ^ 2 := by ring
    have hexpand2 : ∀ p, (((1 - α) • z0 + α • q.2) p) ^ 2 =
        (z0 p) ^ 2 - 2 * α * ((-z0 p) * (q.2 p - z0 p)) + α ^ 2 * (q.2 p - z0 p) ^ 2 := by
      intro p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexpand1] at hmin
    simp_rw [hexpand2] at hmin
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hmin
    linarith
  have hwr_pos : 0 < t - r0 := by
    refine lt_of_le_of_ne (sub_nonneg.mpr hr0_le_t) (fun h => ?_)
    have hr0_eq_t : r0 = t := by linarith
    have hv := hvar (1, 0) h10_mem
    simp only [hr0_eq_t, sub_self, zero_mul, zero_add, Pi.zero_apply, zero_sub,
      neg_sq, ← sq] at hv
    have hz0_zero : z0 = 0 := by
      ext p
      have hp_nn : 0 ≤ (z0 p) ^ 2 := sq_nonneg _
      have hp_le : (z0 p) ^ 2 ≤ ∑ q, (z0 q) ^ 2 :=
        Finset.single_le_sum (fun q _ => sq_nonneg (z0 q)) (Finset.mem_univ p)
      exact sq_eq_zero_iff.mp (le_antisymm (le_trans hp_le hv) hp_nn)
    rw [hr0_eq_t, hz0_zero] at hz0_mem
    exact ht0_not_mem hz0_mem
  have hdual_ineq : ∀ f ∈ S_vec,
      (t - r0) * (∑ p, f p) + ∑ p, (-z0 p) * (if mask p then f p else 0) ≤ (t - r0) * t := by
    intro f hf
    have hq_mem : ψ (f, 1) ∈ F_down := ⟨(f, 1), ⟨hf, by norm_num, le_rfl⟩, rfl⟩
    have hv := hvar (ψ (f, 1)) hq_mem
    change (t - r0) * (1 * ∑ p, f p - r0) + ∑ p, -z0 p *
        ((if mask p then f p else 0) - z0 p) ≤ 0 at hv
    have hdist_pos : 0 ≤ (t - r0) ^ 2 + ∑ p, (z0 p) ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsum_id : (t - r0) * (∑ p, f p) + ∑ p, (-z0 p) * (if mask p then f p else 0) -
        (t - r0) * t =
        ((t - r0) * ((∑ p, f p) - r0) + ∑ p, (-z0 p) * ((if mask p then f p else 0) - z0 p)) -
          ((t - r0) ^ 2 + ∑ p, (z0 p) ^ 2) := by
      have h1 : (∑ p, (-z0 p) * (if mask p then f p else 0)) -
          (∑ p, (-z0 p) * ((if mask p then f p else 0) - z0 p) - ∑ p, (z0 p) ^ 2) = 0 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun p _ => by ring
      linarith
    linarith
  let w_r := t - r0
  let Y : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u v =>
    if u ≠ v ∧ c u v ≠ i then (z0 (u, v) + z0 (v, u)) / (2 * w_r) else 0
  let Q : Matrix (Fin N) (Fin N) ℝ := 1 + (1 / t) • Y
  refine ⟨Q, ?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_smul]
      have hYT : Yᵀ = Y := by
        ext u v
        by_cases h : u ≠ v ∧ c u v ≠ i
        · have h' : v ≠ u ∧ c v u ≠ i := ⟨h.1.symm, by simpa [hc u v] using h.2⟩
          simp [Y, h, h', add_comm]
        · have h' : ¬(v ≠ u ∧ c v u ≠ i) := by
            intro hc'
            exact h ⟨hc'.1.symm, by simpa [hc v u] using hc'.2⟩
          simp [Y, h, h']
      have hJT : (onesMat N)ᵀ = onesMat N := by ext u v; rfl
      rw [hYT, hJT]
    · intro x
      by_cases hx0 : x = 0
      · subst hx0; simp
      have hxx_pos : 0 < x ⬝ᵥ x := by
        obtain ⟨u, hu⟩ := Function.ne_iff.mp hx0
        have hu_pos : 0 < x u * x u := mul_self_pos.mpr hu
        have hsum := Finset.single_le_sum (fun v _ => mul_self_nonneg (x v)) (Finset.mem_univ u)
        exact lt_of_lt_of_le hu_pos hsum
      let f_x : Fin N × Fin N → ℝ := fun p => x p.1 * x p.2 / (x ⬝ᵥ x)
      have hf_x_mem : f_x ∈ S_vec := by
        refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_, ?_⟩
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          ext u v; simp [matOfFun, f_x, mul_comm]
        · intro y
          have heq : star y ⬝ᵥ ((matOfFun f_x) *ᵥ y) = (y ⬝ᵥ x) ^ 2 / (x ⬝ᵥ x) := by
            change ∑ u : Fin N, y u * ∑ v : Fin N, (x u * x v / (x ⬝ᵥ x)) * y v =
              (y ⬝ᵥ x) ^ 2 / (x ⬝ᵥ x)
            have h1 : ∀ u, y u * ∑ v, (x u * x v / (x ⬝ᵥ x)) * y v =
                y u * (x u * (y ⬝ᵥ x)) / (x ⬝ᵥ x) := by
              intro u
              simp only [dotProduct, Finset.mul_sum, Finset.sum_div]
              refine Finset.sum_congr rfl fun v _ => by ring
            simp_rw [h1]
            rw [← Finset.sum_div]
            have h2 : ∑ u, y u * (x u * (y ⬝ᵥ x)) = (y ⬝ᵥ x) ^ 2 := by
              simp_rw [← mul_assoc]
              rw [← Finset.sum_mul]
              change (y ⬝ᵥ x) * (y ⬝ᵥ x) = _
              rw [sq]
            rw [h2]
          rw [heq]
          exact div_nonneg (sq_nonneg _) (le_of_lt hxx_pos)
        · simp only [Matrix.trace, Matrix.diag_apply, matOfFun, Matrix.of_apply, f_x]
          rw [← Finset.sum_div]
          have : ∑ v : Fin N, x v * x v = x ⬝ᵥ x := rfl
          rw [this, div_self (ne_of_gt hxx_pos)]
      have hineq := hdual_ineq f_x hf_x_mem
      have hsum_fx : ∑ p : Fin N × Fin N, f_x p = (x ⬝ᵥ ((onesMat N) *ᵥ x)) / (x ⬝ᵥ x) := by
        rw [Fintype.sum_prod_type]
        simp only [f_x, dotProduct, Matrix.mulVec, onesMat, Matrix.of_apply, one_mul,
            Finset.mul_sum,
          ← Finset.sum_div]
      have hmask_fx : ∑ p : Fin N × Fin N, (-z0 p) * (if mask p then f_x p else 0) =
          -(t - r0) * ((x ⬝ᵥ (Y *ᵥ x)) / (x ⬝ᵥ x)) := by
        rw [Fintype.sum_prod_type]
        have hY_qf : x ⬝ᵥ (Y *ᵥ x) =
            ∑ u : Fin N, ∑ v : Fin N,
                (if mask (u, v) then (z0 (u, v) + z0 (v, u)) / (2 * w_r) else 0) * (x u * x v) := by
          simp only [dotProduct, Matrix.mulVec, Y, Matrix.of_apply, mask, decide_eq_true_eq,
              Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases h : u ≠ v ∧ c u v ≠ i <;> simp [h]; ring
        have hswap_z0 : ∑ u : Fin N, ∑ v : Fin N,
            (if mask (u, v) then z0 (v, u) else 0) * (x u * x v) =
            ∑ u : Fin N, ∑ v : Fin N,
              (if mask (u, v) then z0 (u, v) else 0) * (x u * x v) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          have hm : mask (v, u) = mask (u, v) := by
            simp only [mask]
            congr 1
            exact propext ⟨fun h => ⟨h.1.symm, by simpa [hc v u] using h.2⟩,
              fun h => ⟨h.1.symm, by simpa [hc u v] using h.2⟩⟩
          rw [hm]
          ring
        have hsplit_Y : x ⬝ᵥ (Y *ᵥ x) =
            (∑ u : Fin N, ∑ v : Fin N, (if mask (u, v) then z0 (u, v) else 0) *
                (x u * x v)) / w_r := by
          rw [hY_qf]
          have hadd_uv : ∑ u : Fin N, ∑ v : Fin N,
              (if mask (u, v) then (z0 (u, v) + z0 (v, u)) / (2 * w_r) else 0) * (x u * x v) =
              ((∑ u : Fin N, ∑ v : Fin N, (if mask (u, v) then z0 (u, v) else 0) * (x u * x v)) +
               (∑ u : Fin N, ∑ v : Fin N, (if mask (u, v) then z0 (v, u) else 0) * (x u * x v))) /
                   (2 * w_r) := by
            rw [add_div]
            simp_rw [Finset.sum_div]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases h : mask (u, v)
            · simp [h]; ring
            · simp [h]
          rw [hadd_uv, hswap_z0]
          have hw_ne : w_r ≠ 0 := ne_of_gt hwr_pos
          field_simp [hw_ne]
          ring
        rw [hsplit_Y]
        have hw_ne : w_r ≠ 0 := ne_of_gt hwr_pos
        dsimp only [w_r] at hw_ne ⊢
        simp only [f_x]
        rw [show -(t - r0) *
            ((∑ u : Fin N, ∑ v : Fin N, (if mask (u, v) then z0 (u, v) else 0) * (x u * x v)) /
              (t - r0) / (x ⬝ᵥ x)) =
            -(∑ u : Fin N, ∑ v : Fin N, (if mask (u, v) then z0 (u, v) else 0) * (x u * x v)) /
              (x ⬝ᵥ x) from by field_simp [hw_ne]]
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : mask (u, v)
        · simp [h]; ring
        · simp [h]
      rw [hsum_fx, hmask_fx] at hineq
      have hdiv : (x ⬝ᵥ ((onesMat N) *ᵥ x)) / (x ⬝ᵥ x) - (x ⬝ᵥ (Y *ᵥ x)) / (x ⬝ᵥ x) ≤ t := by
        have h1 : (t - r0) * ((x ⬝ᵥ ((onesMat N) *ᵥ x)) / (x ⬝ᵥ x) - (x ⬝ᵥ (Y *ᵥ x)) / (x ⬝ᵥ x)) ≤
            (t - r0) * t := by linarith
        exact le_of_mul_le_mul_left h1 hwr_pos
      have hscaled : (1 / t) * ((x ⬝ᵥ ((onesMat N) *ᵥ x)) - (x ⬝ᵥ (Y *ᵥ x))) ≤ x ⬝ᵥ x := by
        have h2 : (x ⬝ᵥ ((onesMat N) *ᵥ x)) - (x ⬝ᵥ (Y *ᵥ x)) ≤ t * (x ⬝ᵥ x) := by
          rw [← div_le_iff₀ hxx_pos]
          linarith [sub_div (x ⬝ᵥ ((onesMat N) *ᵥ x)) (x ⬝ᵥ (Y *ᵥ x)) (x ⬝ᵥ x)]
        have ht_inv : 0 < 1 / t := one_div_pos.mpr ht_pos
        calc (1 / t) * ((x ⬝ᵥ ((onesMat N) *ᵥ x)) - (x ⬝ᵥ (Y *ᵥ x)))
            ≤ (1 / t) * (t * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h2 (le_of_lt ht_inv)
          _ = x ⬝ᵥ x := by field_simp [ne_of_gt ht_pos]
      have hqf : star x ⬝ᵥ ((Q - (1 / t) • onesMat N) *ᵥ x) =
          x ⬝ᵥ x + (1 / t) * (x ⬝ᵥ (Y *ᵥ x)) - (1 / t) * (x ⬝ᵥ ((onesMat N) *ᵥ x)) := by
        simp only [star_trivial, Q, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [hqf]
      linarith
  · intro v
    simp [Q, Y, Matrix.add_apply]
  · intro u v huv hcuv
    simp [Q, Y, Matrix.add_apply, huv, hcuv]

end

end ShortMonoOddCyclesProof

theorem BR.solution : Boundless.Problems.Curated.ShortMonochromaticOddCycles.Upper := by
  refine ⟨10, 16, fun k hk c hc => ?_⟩
  by_contra hno
  let N : ℕ := 2 ^ k + 1
  have hk_pos : 0 < k := by omega
  have hN_pos : 0 < N := Nat.succ_pos _
  set m : ℝ := 10 * (k : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ ((k : ℝ) / 2)
  have hm_sq : m ^ 2 = 100 * (k : ℝ) ^ 3 * (2 : ℝ) ^ k := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h2_nn : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
    have h1 : ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (k : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_nn]
      norm_num
    have h2 : ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ (2 : ℕ) = (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2_nn]
      have hexp : ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    calc m ^ 2 = 100 * ((k : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 * ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ 2 := by
          dsimp only [m]; ring
      _ = 100 * (k : ℝ) ^ 3 * (2 : ℝ) ^ k := by rw [h1, h2]
  have hm_ge4 : 4 ≤ m := by
    have hm_nn : 0 ≤ m := by positivity
    have hsq : (4 : ℝ) ^ 2 ≤ m ^ 2 := by
      rw [hm_sq]
      have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    nlinarith
  let M_nat : ℕ := Nat.floor m
  have hM_ge4 : 4 ≤ M_nat := Nat.le_floor hm_ge4
  have hM_le : (M_nat : ℝ) ≤ m := Nat.floor_le (by linarith)
  have hm_lt : m < (M_nat : ℝ) + 1 := Nat.lt_floor_add_one m
  let g : ℕ := if Odd M_nat then M_nat else M_nat - 1
  have hg_odd : Odd g := by
    by_cases ho : Odd M_nat
    · simp [g, ho]
    · have hev : Even M_nat := Nat.not_odd_iff_even.mp ho
      rcases hev with ⟨r, hr⟩
      have hr1 : 1 ≤ r := by omega
      simp only [g, ho, ↓reduceIte]
      refine ⟨r - 1, by omega⟩
  have hg_le : (g : ℝ) ≤ m := by
    have hg_nat : g ≤ M_nat := by
      by_cases ho : Odd M_nat
      · simp [g, ho]
      · simp [g, ho]
    exact le_trans (Nat.cast_le.mpr hg_nat) hM_le
  have hm_div2_le_g : m / 2 ≤ (g : ℝ) := by
    have hM_sub : (M_nat : ℝ) - 1 ≤ (g : ℝ) := by
      by_cases ho : Odd M_nat
      · simp only [g, ho, ↓reduceIte]; linarith
      · simp only [g, ho, ↓reduceIte]
        have : (M_nat - 1 : ℕ) = (M_nat : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [this]
    linarith
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hg_sq_ge : 25 * (k : ℝ) ^ 3 * (2 : ℝ) ^ k ≤ (g : ℝ) ^ 2 := by
    have hm_nn : 0 ≤ m / 2 := by linarith
    have hsq := mul_self_le_mul_self hm_nn hm_div2_le_g
    rw [← sq, ← sq] at hsq
    have hdiv : (m / 2) ^ 2 = 25 * (k : ℝ) ^ 3 * (2 : ℝ) ^ k := by
      rw [div_pow, hm_sq]; ring
    linarith
  have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * (k : ℝ) := by
    have h2N_le : 2 * (N : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
      have hN_pow : N ≤ 2 ^ (k + 1) := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [pow_succ']
        omega
      have : 2 * N ≤ 2 ^ (k + 2) := by
        rw [pow_succ']
        omega
      exact_mod_cast this
    have h2N_pos : 0 < 2 * (N : ℝ) := by positivity
    have h1 := Real.log_le_log h2N_pos h2N_le
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)
      linarith
    have hk2_nn : (0 : ℝ) ≤ (k + 2 : ℕ) := Nat.cast_nonneg _
    have h2 : ((k + 2 : ℕ) : ℝ) * Real.log 2 ≤ ((k + 2 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 hk2_nn
    have hk16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast at h1 h2
    linarith
  have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) := by
    refine Real.log_nonneg ?_
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN_pos
    linarith
  have hdelta_sq_le : (Real.log (2 * (N : ℝ)) / (g : ℝ)) ^ 2 ≤
      (4 / 25 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ k) := by
    have hk_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hk2_pos : (0 : ℝ) < (k : ℝ) * (2 : ℝ) ^ k := by positivity
    have hnum : (Real.log (2 * (N : ℝ))) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
      nlinarith
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_ne_zero (ne_of_gt hg_pos)) hk2_pos]
    have h1 : (Real.log (2 * (N : ℝ))) ^ 2 * ((k : ℝ) * (2 : ℝ) ^ k) ≤
        4 * (k : ℝ) ^ 2 * ((k : ℝ) * (2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right hnum (le_of_lt hk2_pos)
    have h2 : (4 / 25 : ℝ) * (g : ℝ) ^ 2 ≥ (4 / 25 : ℝ) * (25 * (k : ℝ) ^ 3 * (2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hg_sq_ge (by norm_num)
    linarith
  have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ k := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hdelta_le1 : Real.log (2 * (N : ℝ)) / (g : ℝ) ≤ 1 := by
    have hsq1 : (Real.log (2 * (N : ℝ)) / (g : ℝ)) ^ 2 ≤ 1 := by
      refine le_trans hdelta_sq_le ?_
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  let ε : ℝ := (1 / 25 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ k)
  have hε : 0 < ε := by positivity
  let t : ℝ := 2 + (Real.log (2 * (N : ℝ)) / (g : ℝ)) ^ 2 + ε
  have ht_le : t ≤ 2 + (1 / 5 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ k) := by
    dsimp only [t, ε]
    have : (4 / 25 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ k) + (1 / 25 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ k) =
        (1 / 5 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ k) := by ring
    linarith
  have ht_pos : 0 < t := by
    have : 0 ≤ (Real.log (2 * (N : ℝ)) / (g : ℝ)) ^ 2 := sq_nonneg _
    dsimp only [t]
    linarith
  have hdual : ∀ i : Fin k, ∃ Q : Matrix (Fin N) (Fin N) ℝ,
      (Q - (1 / t) • ShortMonoOddCyclesProof.onesMat N).PosSemidef ∧
      (∀ v : Fin N, Q v v = 1) ∧
      (∀ u v : Fin N, u ≠ v → c u v = i → Q u v = 0) :=
    fun i =>
        ShortMonoOddCyclesProof.color_dual_matrix (N := N) rfl hno hc hg_odd hg_le hdelta_le1 ε hε i
  choose Q hQ_psd hQ_diag hQ_off using hdual
  let Qlist : List (Matrix (Fin N) (Fin N) ℝ) := List.ofFn Q
  have hprod_psd :=
      ShortMonoOddCyclesProof.hadList_posSemidef_sub (1 / t) (one_div_nonneg.mpr (le_of_lt ht_pos))
    Qlist (fun M hM => by
      rw [List.mem_ofFn] at hM
      rcases hM with ⟨i, rfl⟩
      exact hQ_psd i)
  have hlen_eq : Qlist.length = k := List.length_ofFn
  have hhad_eq_one : ShortMonoOddCyclesProof.hadList Qlist = 1 := by
    ext u v
    rw [ShortMonoOddCyclesProof.hadList_entry]
    simp only [Qlist, List.map_ofFn, Function.comp_def, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have hconst : (List.ofFn fun i : Fin k => Q i u u) = List.replicate k 1 := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp [hQ_diag ⟨idx, by simpa using h1⟩ u]
      rw [hconst, List.prod_replicate, one_pow]
    · simp only [huv, ↓reduceIte]
      let i0 : Fin k := c u v
      have h0_mem : (0 : ℝ) ∈ List.ofFn (fun i : Fin k => Q i u v) := by
        rw [List.mem_ofFn]
        exact ⟨i0, hQ_off i0 u v huv rfl⟩
      exact List.prod_eq_zero h0_mem
  rw [hhad_eq_one, hlen_eq] at hprod_psd
  have hones_qf := hprod_psd.dotProduct_mulVec_nonneg (fun _ : Fin N => (1 : ℝ))
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hones_qf
  have hd_one : (fun _ : Fin N => (1 : ℝ)) ⬝ᵥ (fun _ : Fin N => (1 : ℝ)) = (N : ℝ) := by
    simp [dotProduct]
  have hd_ones : (fun _ : Fin N => (1 : ℝ)) ⬝ᵥ
      (ShortMonoOddCyclesProof.onesMat N *ᵥ (fun _ : Fin N => (1 : ℝ))) =
      (N : ℝ) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, ShortMonoOddCyclesProof.onesMat, Finset.sum_const, sq]
  rw [hd_one, hd_ones] at hones_qf
  have hN_le_tk : (N : ℝ) ≤ t ^ k := by
    have hpow_pos : 0 < t ^ k := pow_pos ht_pos k
    have hdiv_pow : (1 / t) ^ k = 1 / t ^ k := one_div_pow t k
    rw [hdiv_pow] at hones_qf
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have h1 : (N : ℝ) ^ 2 / t ^ k ≤ (N : ℝ) := by
      have hdiv_eq : (1 / t ^ k) * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 / t ^ k := by ring
      linarith
    have h2 : (N : ℝ) ^ 2 ≤ (N : ℝ) * t ^ k := (div_le_iff₀ hpow_pos).mp h1
    nlinarith
  have htk_lt_N : t ^ k < (N : ℝ) := by
    let y : ℝ := (1 / 10 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ k)
    have hy_nn : 0 ≤ y := by positivity
    have ht_eq_mul : t ≤ 2 * (1 + y) := by
      have hmul2 : (1 / 5 : ℝ) / ((k : ℝ) * (2 : ℝ) ^ k) = 2 * y := by
        dsimp only [y]; ring
      linarith [ht_le]
    have hpow1 : t ^ k ≤ (2 : ℝ) ^ k * (1 + y) ^ k := by
      have := pow_le_pow_left₀ (le_of_lt ht_pos) ht_eq_mul k
      rwa [mul_pow] at this
    have h1y_exp : (1 + y) ^ k ≤ Real.exp (k * y) := by
      have hadd := add_comm (1 : ℝ) y ▸ Real.add_one_le_exp y
      calc (1 + y) ^ k ≤ (Real.exp y) ^ k := pow_le_pow_left₀ (by linarith) hadd k
        _ = Real.exp ((k : ℕ) * y) := by rw [← Real.exp_nat_mul]
    have hky : (k : ℝ) * y = (1 / 10 : ℝ) / (2 : ℝ) ^ k := by
      dsimp only [y]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
      field_simp [hk_ne]
    have hz_abs : |(1 / 10 : ℝ) / (2 : ℝ) ^ k| ≤ 1 := by
      have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
    have hexp_bound : Real.exp ((1 / 10 : ℝ) / (2 : ℝ) ^ k) ≤ 1 + (1 / 5 : ℝ) / (2 : ℝ) ^ k := by
      have h_abs := Real.abs_exp_sub_one_le hz_abs
      have h1 := (abs_le.mp h_abs).2
      rw [abs_of_nonneg (by positivity)] at h1
      have h2 : 2 * ((1 / 10 : ℝ) / (2 : ℝ) ^ k) = (1 / 5 : ℝ) / (2 : ℝ) ^ k := by ring
      linarith
    have hfinal : t ^ k ≤ (2 : ℝ) ^ k * (1 + (1 / 5 : ℝ) / (2 : ℝ) ^ k) := by
      have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
      calc t ^ k ≤ (2 : ℝ) ^ k * (1 + y) ^ k := hpow1
        _ ≤ (2 : ℝ) ^ k * Real.exp ((k : ℝ) * y) := mul_le_mul_of_nonneg_left h1y_exp h2k_nn
        _ = (2 : ℝ) ^ k * Real.exp ((1 / 10 : ℝ) / (2 : ℝ) ^ k) := by rw [hky]
        _ ≤ (2 : ℝ) ^ k * (1 + (1 / 5 : ℝ) / (2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hexp_bound h2k_nn
    have hmul_eq : (2 : ℝ) ^ k * (1 + (1 / 5 : ℝ) / (2 : ℝ) ^ k) = (2 : ℝ) ^ k + 1 / 5 := by
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k_ne]
    have hN_cast : (N : ℝ) = (2 : ℝ) ^ k + 1 := by
      dsimp only [N]
      push_cast
      ring
    linarith
  linarith
