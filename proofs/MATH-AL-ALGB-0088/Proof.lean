import Boundless.Problems.Curated.NonOrientableRepresentationSpheres
import Mathlib

/-!
Proof of Miller's conjecture (Goal): non-orientability is detected by parities of fixed-point
dimensions of solvable subgroups.

Step A: if `g` normalizes `H` and acts on `V^H` with determinant `-1`, then `dim V^{H<g>}` and
`dim V^{H<g^2>}` have different parity (a finite-order real operator of determinant `-1` has an
odd-dimensional `(-1)`-eigenspace).

Step B: if `dim V^E` has constant parity `c` on solvable subgroups `E`, then so does every
subgroup (a 2-local form of Solomon's induction theorem, via permutation characters of
cyclic-by-2-group subgroups and a 2-adic argument with algebraic-integer character values).
-/

open Boundless.Problems.Curated.NonOrientableRepresentationSpheres

namespace MAL88

section Helpers
lemma end_one_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (v : M) :
    (1 : Module.End R M) v = v := rfl

lemma end_mul_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (S T : Module.End R M) (v : M) : (S * T) v = S (T v) := rfl

end Helpers

section CharSec
variable {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℝ)

noncomputable def rep (M : Subgroup G) : Representation ℝ M (Fin d → ℝ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) ℝ ≃ₐ[ℝ] Module.End ℝ (Fin d → ℝ)).toMonoidHom.comp
    (ρ.comp M.subtype)

lemma rep_apply (M : Subgroup G) (s : M) : rep ρ M s = Matrix.toLin' (ρ s) := rfl

lemma invariants_rep (M : Subgroup G) : (rep ρ M).invariants = fixed ρ M := by
  ext v
  simp only [Representation.mem_invariants, rep_apply, fixed, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, Subtype.forall]

lemma character_rep (M : Subgroup G) (s : M) : (rep ρ M).character s = (ρ s).trace := by
  simp [Representation.character, rep_apply]

lemma finrank_fixed_eq (M : Subgroup G) [Fintype M] :
    (Fintype.card M : ℝ)⁻¹ * ∑ s : M, (ρ s).trace = Module.finrank ℝ (fixed ρ M) := by
  have : Invertible (Nat.card M : ℝ) := invertibleOfNonzero (by
    rw [Nat.cast_ne_zero]; exact Nat.card_pos.ne')
  have := Representation.card_inv_mul_sum_char_eq_finrank (rep ρ M)
  rw [invariants_rep, ← Fintype.card_eq_nat_card] at this
  simpa [character_rep] using this

lemma isIntegral_trace [Finite G] (g : G) : IsIntegral ℤ (ρ g).trace := by
  have := Representation.isIntegral_character (rep ρ ⊤) ⟨g, Subgroup.mem_top g⟩
  rwa [character_rep] at this

end CharSec

section ArithSec
/-- `u` odd implies `u ^ (2 ^ k) ≡ 1 [mod 2 ^ (k + 1)]`. -/
lemma two_pow_dvd_pow_two_pow_sub_one (u : ℤ) (hu : Odd u) (k : ℕ) :
    (2 : ℤ) ^ (k + 1) ∣ u ^ (2 ^ k) - 1 := by
  induction k with
  | zero =>
    obtain ⟨r, rfl⟩ := hu
    exact ⟨r, by ring⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    have h1 : u ^ (2 ^ (k + 1)) = (u ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
    refine ⟨t * (2 ^ k * t + 1), ?_⟩
    rw [h1, show u ^ (2 ^ k) = 2 ^ (k + 1) * t + 1 by linarith]
    ring

/-- A rational algebraic integer real number is an integer. -/
lemma exists_int_of_isIntegral_of_eq_rat (B : ℝ) (hB : IsIntegral ℤ B) (q : ℚ) (hq : B = q) :
    ∃ z : ℤ, B = z := by
  subst hq
  have h' : IsIntegral ℤ (algebraMap ℚ ℝ q) := by simpa using hB
  have : IsIntegral ℤ q := isIntegral_algebraMap_iff.mp h'
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact ⟨z, by rw [← hz]; simp⟩

/-- The final 2-adic step. -/
lemma even_of_identity (a o k : ℕ) (ho : Odd o) (hak : a ≤ k) (x A B : ℤ)
    (h : (2 ^ a * o : ℤ) * x = 2 * (2 ^ a * o) * A - 2 ^ (k + 1) * B) : Even x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hak
  have h2 : (2 : ℤ) ^ a * (o * x) = 2 ^ a * (2 * o * A - 2 ^ (j + 1) * B) := by
    rw [show (2:ℤ) ^ (a + j + 1) = 2 ^ a * 2 ^ (j + 1) by ring] at h; linarith
  have h3 := mul_left_cancel₀ (pow_ne_zero a (two_ne_zero)) h2
  have hev : Even ((o : ℤ) * x) := by
    rw [h3]; exact ⟨o * A - 2 ^ j * B, by ring⟩
  rcases Int.even_mul.mp hev with h | h
  · exact absurd h (Int.not_even_iff_odd.mpr (by exact_mod_cast ho))
  · exact h

end ArithSec

section OrbitSec
open Finset MulAction
lemma card_stabilizer_smul {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X) :
    Nat.card (stabilizer G (g • x)) = Nat.card (stabilizer G x) := by
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  exact Subgroup.card_map_of_injective (MulAut.conj g).injective

/-- Weighted orbit counting: `|G|` divides `Σ_x |Stab x| w(x)` for `G`-invariant `w`. -/
lemma card_dvd_sum_card_stabilizer_mul {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    [Fintype X] (w : X → ℤ) (hw : ∀ (g : G) x, w (g • x) = w x) :
    (Nat.card G : ℤ) ∣ ∑ x, (Nat.card (stabilizer G x) : ℤ) * w x := by
  classical
  rw [← (selfEquivSigmaOrbits G X).symm.sum_comp, Fintype.sum_sigma]
  apply Finset.dvd_sum
  intro ω _
  have hconst : ∀ y : orbit G ω.out,
      (Nat.card (stabilizer G ((selfEquivSigmaOrbits G X).symm ⟨ω, y⟩)) : ℤ) *
        w ((selfEquivSigmaOrbits G X).symm ⟨ω, y⟩) =
      (Nat.card (stabilizer G ω.out) : ℤ) * w ω.out := by
    rintro ⟨y, g, rfl⟩
    have : ((selfEquivSigmaOrbits G X).symm ⟨ω, ⟨g • ω.out, g, rfl⟩⟩) = g • ω.out := rfl
    rw [this, card_stabilizer_smul, hw]
  rw [Finset.sum_congr rfl (fun y _ => hconst y), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := card_orbit_mul_card_stabilizer_eq_card_group G ω.out
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at h
  refine ⟨w ω.out, ?_⟩
  rw [← h, Fintype.card_eq_nat_card]; push_cast; ring

end OrbitSec

section KerSqSec
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- `dim ker (T² - 1) = dim ker (T - 1) + dim ker (T + 1)` over `ℝ`. -/
lemma finrank_ker_sq_sub_one (T : W →ₗ[ℝ] W) :
    Module.finrank ℝ (LinearMap.ker (T * T - 1)) =
      Module.finrank ℝ (LinearMap.ker (T - 1)) + Module.finrank ℝ (LinearMap.ker (T + 1)) := by
  have hdisj : Disjoint (LinearMap.ker (T - 1)) (LinearMap.ker (T + 1)) := by
    rw [Submodule.disjoint_def]
    intro v h1 h2
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, end_one_apply,
      sub_eq_zero] at h1 h2
    rw [h1] at h2
    have : (2 : ℝ) • v = 0 := by rw [two_smul]; exact h2
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have hsup : LinearMap.ker (T - 1) ⊔ LinearMap.ker (T + 1) = LinearMap.ker (T * T - 1) := by
    apply le_antisymm
    · apply sup_le
      · intro v hv
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, end_one_apply, sub_eq_zero,
          end_mul_apply] at hv ⊢
        rw [hv, hv]
      · intro v hv
        simp only [LinearMap.mem_ker, LinearMap.add_apply, end_one_apply,
          LinearMap.sub_apply, end_mul_apply, sub_eq_zero] at hv ⊢
        have : T v = -v := eq_neg_of_add_eq_zero_left hv
        rw [this, map_neg, this, neg_neg]
    · intro v hv
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, end_one_apply, sub_eq_zero,
        end_mul_apply] at hv
      have hv' : v = (2⁻¹ : ℝ) • (v + T v) + (2⁻¹ : ℝ) • (v - T v) := by module
      rw [hv']
      apply Submodule.add_mem_sup
      · rw [LinearMap.mem_ker, LinearMap.sub_apply, map_smul, map_add, hv, end_one_apply]
        module
      · rw [LinearMap.mem_ker, LinearMap.add_apply, map_smul, map_sub, hv, end_one_apply]
        module
  rw [← hsup, ← Submodule.finrank_sup_add_finrank_inf_eq, hdisj.eq_bot, finrank_bot, add_zero]

end KerSqSec

section DetSec
open Module
variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

omit [FiniteDimensional ℝ U] in
lemma end_mul_apply' (S T : Module.End ℝ U) (v : U) : (S * T) v = S (T v) := rfl

omit [FiniteDimensional ℝ U] in
lemma pow_apply_of_eigen (S : Module.End ℝ U) (v : U) (c : ℝ) (h : S v = c • v) (n : ℕ) :
    (S ^ n) v = c ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', end_mul_apply', ih, map_smul, h, smul_smul, pow_succ]

/-- A finite-order operator without eigenvalue `-1` has positive determinant. -/
lemma det_pos_of_pow_eq_one (S : Module.End ℝ U) (N : ℕ) (hN : N ≠ 0) (hS : S ^ N = 1)
    (hneg : ∀ v, S v = -v → v = 0) : 0 < LinearMap.det S := by
  classical
  let b := Module.finBasis ℝ U
  let M := LinearMap.toMatrix b b S
  let h : ℝ → ℝ := fun s => ((1 - s) • (1 : Matrix (Fin (finrank ℝ U)) (Fin (finrank ℝ U)) ℝ)
    + s • M).det
  have hcont : Continuous h := by
    apply Continuous.matrix_det
    fun_prop
  have h0 : h 0 = 1 := by simp [h]
  have h1 : h 1 = LinearMap.det S := by simp [h, M, LinearMap.det_toMatrix]
  have hne : ∀ s ∈ Set.Icc (0:ℝ) 1, h s ≠ 0 := by
    intro s hs hzero
    set f : Module.End ℝ U := (1 - s) • (1 : Module.End ℝ U) + s • S with hf
    have hdet : LinearMap.det f = 0 := by
      rw [← LinearMap.det_toMatrix b]
      have : LinearMap.toMatrix b b f = (1 - s) • (1 : Matrix _ _ ℝ) + s • M := by
        simp [f, M, map_add, map_smul, LinearMap.toMatrix_one]
      rw [this]; exact hzero
    have hker : LinearMap.ker f ≠ ⊥ := by
      intro hk
      have hu := (LinearMap.isUnit_iff_ker_eq_bot f).mpr hk
      exact ((LinearMap.isUnit_iff_isUnit_det f).mp hu).ne_zero hdet
    obtain ⟨v, hvk, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    rw [LinearMap.mem_ker] at hvk
    have hv : (1 - s) • v + s • S v = 0 := by
      simpa [f, LinearMap.add_apply, LinearMap.smul_apply] using hvk
    have hs0 : s ≠ 0 := by
      rintro rfl; simp at hv; exact hv0 hv
    have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    set c : ℝ := -(1 - s) / s with hc
    have hSv : S v = c • v := by
      have : s • S v = s • (c • v) := by
        rw [smul_smul, hc, mul_div_cancel₀ _ hs0]
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hv
      exact smul_right_injective U hs0 this
    have hcN : c ^ N = 1 := by
      have h1 := pow_apply_of_eigen S v c hSv N
      rw [hS, end_one_apply] at h1
      have : (c ^ N - 1) • v = 0 := by rw [sub_smul, ← h1, one_smul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv0)
    have hcabs : |c| = 1 := by
      have : |c| ^ N = 1 := by rw [pow_abs, hcN, abs_one]
      exact (pow_eq_one_iff_of_nonneg (abs_nonneg c) hN).mp this
    have hcle : c ≤ 0 := by
      rw [hc]; apply div_nonpos_of_nonpos_of_nonneg <;> linarith [hs.2]
    have hcm : c = -1 := by
      rw [abs_of_nonpos hcle] at hcabs; linarith
    exact hv0 (hneg v (by rw [hSv, hcm, neg_one_smul]))
  by_contra hle
  replace hle := not_lt.mp hle
  have hmem : (0:ℝ) ∈ Set.Icc (h 1) (h 0) := ⟨by rw [h1]; exact hle, by rw [h0]; norm_num⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (zero_le_one) hcont.continuousOn hmem
  exact hne s hs hs0

omit [FiniteDimensional ℝ U] in
/-- `ker (S+1)` and `range (S+1)` are disjoint for `S` of finite order. -/
lemma disjoint_ker_range (S : Module.End ℝ U) (N : ℕ) (hN : N ≠ 0) (hS : S ^ N = 1) :
    Disjoint (LinearMap.ker (S + 1)) (LinearMap.range (S + 1)) := by
  rw [Submodule.disjoint_def]
  intro v hvk hvr
  obtain ⟨w, rfl⟩ := hvr
  set v := (S + 1) w with hvdef
  have hSv : S v = -v := by
    rw [LinearMap.mem_ker, LinearMap.add_apply, end_one_apply] at hvk
    exact eq_neg_of_add_eq_zero_left hvk
  have hSw : S w = -w + v := by
    rw [hvdef, LinearMap.add_apply, end_one_apply]; abel
  have key : ∀ j : ℕ, (S ^ j) w = (-1 : ℝ) ^ j • (w - (j : ℝ) • v) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', end_mul_apply', ih, map_smul, map_sub, map_smul, hSw, hSv]
      push_cast
      module
  have h2 := key (2 * N)
  rw [pow_mul', hS, one_pow, end_one_apply] at h2
  have hm1 : ((-1 : ℝ)) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
  rw [hm1, one_smul] at h2
  have h4 : ((2 * N : ℕ) : ℝ) • v = w - (w - ((2 * N : ℕ) : ℝ) • v) := by abel
  rw [← h2, sub_self] at h4
  have hne : ((2 * N : ℕ) : ℝ) ≠ 0 := by positivity
  exact (smul_eq_zero.mp h4).resolve_left hne

lemma isCompl_ker_range (S : Module.End ℝ U) (N : ℕ) (hN : N ≠ 0) (hS : S ^ N = 1) :
    IsCompl (LinearMap.ker (S + 1)) (LinearMap.range (S + 1)) := by
  rw [Submodule.isCompl_iff_disjoint]
  · exact disjoint_ker_range S N hN hS
  · have := LinearMap.finrank_range_add_finrank_ker (S + 1)
    omega

/-- Determinant parity: `det S = -1` and `S ^ N = 1` force `dim ker (S + 1)` odd. -/
lemma odd_finrank_ker_add_one (S : Module.End ℝ U) (N : ℕ) (hN : N ≠ 0) (hS : S ^ N = 1)
    (hdet : LinearMap.det S = -1) : Odd (finrank ℝ (LinearMap.ker (S + 1))) := by
  classical
  set E := LinearMap.ker (S + 1) with hEdef
  set K := LinearMap.range (S + 1) with hKdef
  have hc : IsCompl E K := isCompl_ker_range S N hN hS
  have hE : ∀ x ∈ E, S x ∈ E := by
    intro x hx
    rw [hEdef, LinearMap.mem_ker] at hx ⊢
    rw [LinearMap.add_apply, end_one_apply] at hx ⊢
    rw [← map_add, hx, map_zero]
  have hK : ∀ x ∈ K, S x ∈ K := by
    rintro x ⟨y, rfl⟩
    refine ⟨S y, ?_⟩
    simp only [LinearMap.add_apply, end_one_apply, map_add]
  let SE : Module.End ℝ E := S.restrict hE
  let SK : Module.End ℝ K := S.restrict hK
  have hconj : ((Submodule.prodEquivOfIsCompl E K hc).symm : U →ₗ[ℝ] (E × K)) ∘ₗ S ∘ₗ
      ((Submodule.prodEquivOfIsCompl E K hc) : (E × K) →ₗ[ℝ] U) = LinearMap.prodMap SE SK := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply (Submodule.prodEquivOfIsCompl E K hc).injective
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply, Submodule.coe_prodEquivOfIsCompl',
      map_add]
    rfl
  have hdetS : LinearMap.det S = LinearMap.det SE * LinearMap.det SK := by
    have := LinearMap.det_conj S (Submodule.prodEquivOfIsCompl E K hc).symm
    rw [LinearEquiv.symm_symm, hconj, LinearMap.det_prodMap] at this
    exact this.symm
  have hSE : SE = (-1 : ℝ) • (1 : Module.End ℝ E) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hx : (S + 1) (x : U) = 0 := x.2
    rw [LinearMap.add_apply, end_one_apply] at hx
    simp only [SE, LinearMap.restrict_apply, LinearMap.smul_apply, end_one_apply,
      neg_one_smul]
    exact eq_neg_of_add_eq_zero_left hx
  have hdetSE : LinearMap.det SE = (-1) ^ finrank ℝ E := by
    rw [hSE, LinearMap.det_smul, map_one, mul_one]
  have hpowK : ∀ n (x : K), (((SK ^ n) x : K) : U) = (S ^ n) (x : U) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', end_mul_apply', pow_succ', end_mul_apply']
      simp only [SK, LinearMap.restrict_apply]
      rw [← ih x]
  have hSK : SK ^ N = 1 := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    rw [hpowK, hS, end_one_apply, end_one_apply]
  have hnegK : ∀ x : K, SK x = -x → x = 0 := by
    intro x hx
    have hx' : S (x : U) = -(x : U) := by
      have := congrArg Subtype.val hx
      simpa [SK, LinearMap.restrict_apply] using this
    have hxE : (x : U) ∈ E := by
      rw [hEdef, LinearMap.mem_ker, LinearMap.add_apply, end_one_apply, hx', neg_add_cancel]
    have := Submodule.disjoint_def.mp hc.disjoint _ hxE x.2
    exact Subtype.ext this
  have hpos := det_pos_of_pow_eq_one SK N hN hSK hnegK
  rcases Nat.even_or_odd (finrank ℝ E) with he | ho
  · exfalso
    rw [hdetS, hdetSE, he.neg_one_pow, one_mul] at hdet
    linarith
  · exact ho

end DetSec

section ThetaSec
open MulAction
lemma mem_of_two_pow_mem_of_pow_odd {G : Type*} [Group G] (C : Subgroup G) (z : G) (n o : ℕ)
    (ho : Odd o) (hz : z ^ (2 ^ n) ∈ C) (hzo : z ^ o = 1) : z ∈ C := by
  have hcop : Nat.Coprime (2 ^ n) o := Nat.Coprime.pow_left n (Nat.coprime_two_left.mpr ho)
  have hg : ((2 ^ n : ℕ) : ℤ) * Nat.gcdA (2 ^ n) o + (o : ℤ) * Nat.gcdB (2 ^ n) o = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop]; simp
  have : z = (z ^ (2 ^ n)) ^ (Nat.gcdA (2 ^ n) o) * (z ^ o) ^ (Nat.gcdB (2 ^ n) o) := by
    rw [← zpow_natCast, ← zpow_natCast z o, ← zpow_mul, ← zpow_mul, ← zpow_add, hg, zpow_one]
  rw [this, hzo, one_zpow, mul_one]
  exact C.zpow_mem hz _

variable {Γ : Type*} [Group Γ] [Finite Γ]

lemma mem_normalizer_of_conj_mem (x g : Γ) (h : g⁻¹ * x * g ∈ Subgroup.zpowers x) :
    g ∈ Subgroup.normalizer ((Subgroup.zpowers x : Subgroup Γ) : Set Γ) := by
  rw [Subgroup.mem_normalizer_iff'']
  have fwd : ∀ h ∈ Subgroup.zpowers x, g⁻¹ * h * g ∈ Subgroup.zpowers x := by
    intro h hh
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    have : g⁻¹ * x ^ k * g = (g⁻¹ * x * g⁻¹⁻¹) ^ k := by rw [conj_zpow, inv_inv]
    rw [this, inv_inv]
    exact Subgroup.zpow_mem _ h k
  intro h
  refine ⟨fwd h, fun hh => ?_⟩
  let φ : Subgroup.zpowers x → Subgroup.zpowers x := fun c => ⟨g⁻¹ * c * g, fwd c c.2⟩
  have hinj : Function.Injective φ := by
    intro c₁ c₂ hc
    have := congrArg Subtype.val hc
    simp only [φ, mul_left_inj, mul_right_inj] at this
    exact Subtype.ext this
  obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨_, hh⟩
  have := congrArg Subtype.val hc
  simp only [φ, mul_left_inj, mul_right_inj] at this
  rw [← this]; exact c.2

/-- For every `s`, some solvable (cyclic-by-2-group) subgroup `E` has an odd number of
`s`-fixed cosets. -/
theorem exists_solvable_odd_fix (s : Γ) :
    ∃ E : Subgroup Γ, Group.IsSolvable E ∧ Odd (Nat.card (fixedBy (Γ ⧸ E) s)) := by
  classical
  have hn : orderOf s ≠ 0 := (orderOf_pos s).ne'
  obtain ⟨a, o, ho, hno⟩ := Nat.exists_eq_two_pow_mul_odd hn
  set x := s ^ (2 ^ a) with hx
  set y := s ^ o with hy
  have hxo : x ^ o = 1 := by rw [hx, ← pow_mul, ← hno, pow_orderOf_eq_one]
  have hy2 : y ^ (2 ^ a) = 1 := by rw [hy, ← pow_mul, mul_comm, ← hno, pow_orderOf_eq_one]
  have hcop : Nat.Coprime (2 ^ a) o := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr ho)
  have hs : s = x ^ (Nat.gcdA (2 ^ a) o) * y ^ (Nat.gcdB (2 ^ a) o) := by
    have hg : ((2 ^ a : ℕ) : ℤ) * Nat.gcdA (2 ^ a) o + (o : ℤ) * Nat.gcdB (2 ^ a) o = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hcop]; simp
    rw [hx, hy, ← zpow_natCast, ← zpow_natCast s o, ← zpow_mul, ← zpow_mul, ← zpow_add, hg,
      zpow_one]
  set C := Subgroup.zpowers x with hC
  set Nm := Subgroup.normalizer (C : Set Γ) with hNm
  have hCNm : C ≤ Nm := Subgroup.le_normalizer
  have : (C.subgroupOf Nm).Normal := Subgroup.normal_in_normalizer
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Nm := default
  let π := QuotientGroup.mk' (C.subgroupOf Nm)
  let E' : Subgroup Nm := ((P : Subgroup Nm).map π).comap π
  let E : Subgroup Γ := E'.map Nm.subtype
  have hPp : IsPGroup 2 ((P : Subgroup Nm).map π) := P.isPGroup.map π
  have hPE' : (P : Subgroup Nm) ≤ E' := fun z hz => ⟨z, hz, rfl⟩
  -- membership facts
  have hCE' : ∀ c (hc : c ∈ C), (⟨c, hCNm hc⟩ : Nm) ∈ E' := by
    intro c hc
    show π ⟨c, hCNm hc⟩ ∈ (P : Subgroup Nm).map π
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr hc)]
    exact Subgroup.one_mem _
  have hCE : ∀ c ∈ C, c ∈ E := fun c hc => ⟨⟨c, hCNm hc⟩, hCE' c hc, rfl⟩
  have hEodd : ∀ z ∈ E, z ^ o = 1 → z ∈ C := by
    rintro z ⟨z', hz', rfl⟩ hzo
    obtain ⟨k, hk⟩ := hPp ⟨π z', hz'⟩
    have hk' : π (z' ^ (2 ^ k)) = 1 := by
      rw [map_pow]; exact congrArg Subtype.val hk
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hk'
    have hz'o : z' ^ o = 1 := Subtype.ext (by simpa using hzo)
    have := mem_of_two_pow_mem_of_pow_odd (C.subgroupOf Nm) z' k o ho hk' hz'o
    exact Subgroup.mem_subgroupOf.mp this
  have hNm_iff : ∀ g : Γ, g⁻¹ * x * g ∈ E ↔ g ∈ Nm := by
    intro g
    constructor
    · intro hg
      apply mem_normalizer_of_conj_mem
      apply hEodd _ hg
      have : g⁻¹ * x * g = g⁻¹ * x * g⁻¹⁻¹ := by rw [inv_inv]
      rw [this, conj_pow, hxo, mul_one, mul_inv_cancel]
    · intro hg
      exact hCE _ ((Subgroup.mem_normalizer_iff''.mp hg x).mp (Subgroup.mem_zpowers x))
  have hfix_iff : ∀ g : Γ, x • (g : Γ ⧸ E) = g ↔ g ∈ Nm := by
    intro g
    rw [← hNm_iff, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, mul_inv_rev,
      ← inv_mem_iff]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  refine ⟨E, ?_, ?_⟩
  · -- solvability
    have : Group.IsSolvable ((P : Subgroup Nm).map π) := by
      have := hPp.isNilpotent; infer_instance
    have : Group.IsSolvable C := Group.isSolvable_of_comm (fun c d => by
      apply Subtype.ext
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp c.2
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp d.2
      simp only [Subgroup.coe_mul]
      rw [← hi, ← hj]
      exact ((Commute.refl x).zpow_zpow i j).eq)
    let f : C →* E' := (Subgroup.inclusion hCNm).codRestrict E' (fun c => hCE' c c.2)
    let g : E' →* (P : Subgroup Nm).map π :=
      (π.comp E'.subtype).codRestrict _ (fun z => z.2)
    have hfg : g.ker ≤ f.range := by
      intro z hz
      rw [MonoidHom.mem_ker] at hz
      have h1 : π (z : Nm) = 1 := congrArg Subtype.val hz
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
      exact ⟨⟨_, h1⟩, Subtype.ext (Subtype.ext rfl)⟩
    have : Group.IsSolvable E' := Group.isSolvable_of_ker_le_range f g hfg
    exact Group.isSolvable_of_surjective
      (f := (Subgroup.equivMapOfInjective E' Nm.subtype Nm.subtype_injective).toMonoidHom)
      (MulEquiv.surjective _)
  · -- odd number of fixed points
    have hwd : ∀ g₁ g₂ : Nm, g₁⁻¹ * g₂ ∈ E' ↔ ((g₁ : Γ) : Γ ⧸ E) = ((g₂ : Γ) : Γ ⧸ E) := by
      intro g₁ g₂
      rw [QuotientGroup.eq]
      constructor
      · intro h; exact ⟨_, h, by simp⟩
      · rintro ⟨z, hz, hzeq⟩
        have : z = g₁⁻¹ * g₂ := Subtype.ext (by simpa using hzeq)
        rw [← this]; exact hz
    let Fx := fixedBy (Γ ⧸ E) x
    let ψ : Nm ⧸ E' → Fx := fun q => Quotient.liftOn' q
      (fun g => (⟨((g : Γ) : Γ ⧸ E), (hfix_iff g).mpr g.2⟩ : Fx))
      (fun g₁ g₂ h => Subtype.ext ((hwd g₁ g₂).mp (QuotientGroup.leftRel_apply.mp h)))
    have hinj : Function.Injective ψ := by
      intro q₁ q₂ h
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have h' := congrArg Subtype.val h
      exact QuotientGroup.eq.mpr ((hwd g₁ g₂).mpr h')
    have hsurj : Function.Surjective ψ := by
      rintro ⟨q, hq⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨((⟨g, (hfix_iff g).mp hq⟩ : Nm) : Nm ⧸ E'), rfl⟩
    have hcardFx : Nat.card Fx = E'.index := by
      rw [Subgroup.index]; exact (Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩)).symm
    have hFxodd : Nat.card Fx % 2 = 1 := by
      have h1 : E'.index ∣ (P : Subgroup Nm).index := Subgroup.index_dvd_of_le hPE'
      have h2 : ¬ 2 ∣ (P : Subgroup Nm).index := P.not_dvd_index
      rw [hcardFx, ← Nat.two_dvd_ne_zero]
      exact fun h => h2 (h.trans h1)
    have hcomm : ∀ d ∈ Subgroup.zpowers y, d * x = x * d := by
      intro d hd
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hd
      exact ((Commute.pow_pow_self s o (2 ^ a)).zpow_left k).eq
    let _inst : MulAction (Subgroup.zpowers y) Fx :=
      { smul := fun d q => ⟨(d : Γ) • (q : Γ ⧸ E), by
          show x • ((d : Γ) • (q : Γ ⧸ E)) = (d : Γ) • (q : Γ ⧸ E)
          rw [smul_smul, ← hcomm d d.2, mul_smul, MulAction.mem_fixedBy.mp q.2]⟩
        one_smul := fun q => Subtype.ext (one_smul Γ (q : Γ ⧸ E))
        mul_smul := fun d₁ d₂ q => Subtype.ext (mul_smul (d₁ : Γ) (d₂ : Γ) (q : Γ ⧸ E)) }
    have hp : IsPGroup 2 (Subgroup.zpowers y) := by
      rintro ⟨d, hd⟩
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hd
      refine ⟨a, Subtype.ext ?_⟩
      simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy2, one_zpow]
    have hmod := hp.card_modEq_card_fixedPoints Fx
    have hstab : ∀ r : Γ ⧸ E, s • r = r → x • r = r ∧ y • r = r := by
      intro r hr
      have hsr : s ∈ stabilizer Γ r := mem_stabilizer_iff.mpr hr
      exact ⟨mem_stabilizer_iff.mp (Subgroup.pow_mem _ hsr _),
        mem_stabilizer_iff.mp (Subgroup.pow_mem _ hsr _)⟩
    have hback : ∀ r : Γ ⧸ E, x • r = r → y • r = r → s • r = r := by
      intro r hxr hyr
      have hx' : x ∈ stabilizer Γ r := mem_stabilizer_iff.mpr hxr
      have hy' : y ∈ stabilizer Γ r := mem_stabilizer_iff.mpr hyr
      have : s ∈ stabilizer Γ r := by
        rw [hs]; exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hx' _) (Subgroup.zpow_mem _ hy' _)
      exact mem_stabilizer_iff.mp this
    let e : fixedPoints (Subgroup.zpowers y) Fx ≃ fixedBy (Γ ⧸ E) s :=
      { toFun := fun q => ⟨((q.1 : Fx) : Γ ⧸ E), hback _ (MulAction.mem_fixedBy.mp q.1.2)
            (congrArg Subtype.val (q.2 ⟨y, Subgroup.mem_zpowers y⟩))⟩
        invFun := fun r => ⟨⟨r.1, (hstab r.1 r.2).1⟩, fun d => by
            apply Subtype.ext
            have hy' : y ∈ stabilizer Γ r.1 := mem_stabilizer_iff.mpr (hstab r.1 r.2).2
            have hd : (d : Γ) ∈ stabilizer Γ r.1 := (Subgroup.zpowers_le.mpr hy') d.2
            exact mem_stabilizer_iff.mp hd⟩
        left_inv := fun q => rfl
        right_inv := fun r => rfl }
    rw [Nat.odd_iff, ← Nat.card_congr e]
    rw [← hFxodd]
    exact hmod.symm

end ThetaSec

section StepASec
open Module
variable {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℝ)

lemma mem_fixed_iff (K : Subgroup G) (v : Fin d → ℝ) :
    v ∈ fixed ρ K ↔ ∀ h ∈ K, (ρ h).mulVec v = v := by
  simp [fixed, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero, Matrix.toLin'_apply]

def stabV (v : Fin d → ℝ) : Subgroup G where
  carrier := {x | (ρ x).mulVec v = v}
  one_mem' := by
    change (ρ 1).mulVec v = v
    simp
  mul_mem' := by
    intro a b ha hb
    change (ρ a).mulVec v = v at ha
    change (ρ b).mulVec v = v at hb
    change (ρ (a * b)).mulVec v = v
    rw [map_mul, ← Matrix.mulVec_mulVec, hb, ha]
  inv_mem' := by
    intro a ha
    change (ρ a).mulVec v = v at ha
    change (ρ a⁻¹).mulVec v = v
    calc (ρ a⁻¹).mulVec v = (ρ a⁻¹).mulVec ((ρ a).mulVec v) := by rw [ha]
      _ = v := by rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

lemma mem_fixed_iff_le (K : Subgroup G) (v : Fin d → ℝ) : v ∈ fixed ρ K ↔ K ≤ stabV ρ v := by
  rw [mem_fixed_iff]; rfl

lemma mem_fixed_sup_zpowers (H : Subgroup G) (x : G) (v : Fin d → ℝ) :
    v ∈ fixed ρ (H ⊔ Subgroup.zpowers x) ↔ v ∈ fixed ρ H ∧ (ρ x).mulVec v = v := by
  rw [mem_fixed_iff_le, mem_fixed_iff_le, sup_le_iff, Subgroup.zpowers_le]; rfl

theorem stepA [Fintype G] (h : NonOrientable ρ) :
    ∃ K₁ K₂ : Subgroup G, finrank ℝ (fixed ρ K₁) % 2 ≠ finrank ℝ (fixed ρ K₂) % 2 := by
  classical
  obtain ⟨H, g, hg, k, b, A, hbW, hli, hspan, hA, hdet⟩ := h
  set W := fixed ρ H with hWdef
  have hinv : ∀ v ∈ W, (Matrix.toLin' (ρ g)) v ∈ W := by
    intro v hv
    rw [hWdef, mem_fixed_iff] at hv ⊢
    intro h hh
    have hh' : g⁻¹ * h * g ∈ H := (Subgroup.mem_set_normalizer_iff''.mp hg h).mp hh
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← map_mul]
    have : h * g = g * (g⁻¹ * h * g) := by group
    rw [this, map_mul, ← Matrix.mulVec_mulVec, hv _ hh']
  let T : Module.End ℝ W := (Matrix.toLin' (ρ g)).restrict hinv
  have hT : ∀ w : W, ((T w : W) : Fin d → ℝ) = (ρ g).mulVec w := fun w => rfl
  have hTpow : ∀ n (w : W), (((T ^ n) w : W) : Fin d → ℝ) = (ρ (g ^ n)).mulVec w := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ, end_mul_apply, ih, hT, pow_succ, map_mul, Matrix.mulVec_mulVec]
  set N := orderOf g
  have hN : N ≠ 0 := (orderOf_pos g).ne'
  have hTN : T ^ N = 1 := by
    apply LinearMap.ext; intro w; apply Subtype.ext
    rw [hTpow, pow_orderOf_eq_one, map_one, Matrix.one_mulVec, end_one_apply]
  -- the basis of W and det T = det A
  let f : Fin k → W := fun i => ⟨b i, hbW i⟩
  have hlif : LinearIndependent ℝ f := LinearIndependent.of_comp W.subtype (show LinearIndependent ℝ (W.subtype ∘ f) from hli)
  have hfin : finrank ℝ W = k := by
    have := finrank_span_eq_card hli
    rw [hspan, Fintype.card_fin] at this
    exact this
  let bW : Basis (Fin k) ℝ W :=
    basisOfLinearIndependentOfCardEqFinrank' f hlif (by rw [Fintype.card_fin, hfin])
  have hbWapp : ∀ i, bW i = f i := fun i => by
    simp [bW]
  have hTb : ∀ j, T (bW j) = ∑ i, A i j • bW i := by
    intro j
    apply Subtype.ext
    rw [hT, hbWapp, Submodule.coe_sum]
    simp only [Submodule.coe_smul, hbWapp, f]
    exact hA j
  have hmat : LinearMap.toMatrix bW bW T = A := by
    ext i j
    rw [LinearMap.toMatrix_apply, hTb, Basis.repr_sum_self]
  have hdetT : LinearMap.det T = -1 := by
    rw [← LinearMap.det_toMatrix bW, hmat, hdet]
  have hodd := odd_finrank_ker_add_one T N hN hTN hdetT
  have hsq := finrank_ker_sq_sub_one T
  have h1 : fixed ρ (H ⊔ Subgroup.zpowers g) = (LinearMap.ker (T - 1)).map W.subtype := by
    ext v
    rw [mem_fixed_sup_zpowers]
    constructor
    · rintro ⟨hvW, hv⟩
      refine ⟨⟨v, hvW⟩, ?_, rfl⟩
      show (T - 1) ⟨v, hvW⟩ = 0
      rw [LinearMap.sub_apply, end_one_apply, sub_eq_zero]
      exact Subtype.ext hv
    · rintro ⟨w, hw, rfl⟩
      have hw' : (T - 1) w = 0 := hw
      rw [LinearMap.sub_apply, end_one_apply, sub_eq_zero] at hw'
      exact ⟨w.2, congrArg Subtype.val hw'⟩
  have h2 : fixed ρ (H ⊔ Subgroup.zpowers (g ^ 2)) = (LinearMap.ker (T * T - 1)).map W.subtype := by
    ext v
    rw [mem_fixed_sup_zpowers]
    have key : ∀ w : W, (((T * T) w : W) : Fin d → ℝ) = (ρ (g ^ 2)).mulVec w := by
      intro w
      rw [← pow_two, hTpow]
    constructor
    · rintro ⟨hvW, hv⟩
      refine ⟨⟨v, hvW⟩, ?_, rfl⟩
      show (T * T - 1) ⟨v, hvW⟩ = 0
      rw [LinearMap.sub_apply, end_one_apply, sub_eq_zero]
      apply Subtype.ext
      rw [key]; exact hv
    · rintro ⟨w, hw, rfl⟩
      have hw' : (T * T - 1) w = 0 := hw
      rw [LinearMap.sub_apply, end_one_apply, sub_eq_zero] at hw'
      refine ⟨w.2, ?_⟩
      have := congrArg Subtype.val hw'
      rw [key] at this
      exact this
  refine ⟨H ⊔ Subgroup.zpowers g, H ⊔ Subgroup.zpowers (g ^ 2), ?_⟩
  rw [h1, h2, Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq, hsq]
  obtain ⟨t, ht⟩ := hodd
  omega

end StepASec

section StepBSec
open Module MulAction
section B

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ} (σ : Γ →* Matrix (Fin d) (Fin d) ℝ)

omit [Fintype Γ] in
lemma sum_trace_eq (M : Subgroup Γ) [Fintype M] :
    ∑ s : M, (σ s).trace = (Fintype.card M : ℝ) * finrank ℝ (fixed σ M) := by
  rw [← finrank_fixed_eq σ M, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

lemma finrank_fixed_conj (K : Subgroup Γ) (g : Γ) :
    finrank ℝ (fixed σ (K.map (MulAut.conj g).toMonoidHom)) = finrank ℝ (fixed σ K) := by
  classical
  let e := Subgroup.equivMapOfInjective K (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  have h1 := finrank_fixed_eq σ K
  have h2 := finrank_fixed_eq σ (K.map (MulAut.conj g).toMonoidHom)
  have hcard : Fintype.card (K.map (MulAut.conj g).toMonoidHom) = Fintype.card K :=
    (Fintype.card_congr e.toEquiv).symm
  have hsum : ∑ s : K.map (MulAut.conj g).toMonoidHom, (σ s).trace = ∑ s : K, (σ s).trace := by
    rw [← e.toEquiv.sum_comp]
    apply Finset.sum_congr rfl
    intro s _
    have : ((e.toEquiv s : K.map (MulAut.conj g).toMonoidHom) : Γ) = g * s * g⁻¹ := rfl
    rw [this, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one,
      Matrix.one_mul]
  have : (finrank ℝ (fixed σ (K.map (MulAut.conj g).toMonoidHom)) : ℝ) = finrank ℝ (fixed σ K) := by
    rw [← h1, ← h2, hcard, hsum]
  exact_mod_cast this

/-- integer fixed-point count -/
noncomputable def fixc (Y : Type) [MulAction Γ Y] (s : Γ) : ℤ := Nat.card (fixedBy Y s)

omit [Fintype Γ] in
lemma fixc_eq_sum (Y : Type) [Fintype Y] [MulAction Γ Y] (s : Γ) [DecidableEq Y] :
    (fixc Y s : ℝ) = ∑ y : Y, if s • y = y then (1 : ℝ) else 0 := by
  classical
  rw [fixc, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rfl

omit [Fintype Γ] in
lemma fixc_prod (Z Y : Type) [Finite Z] [Finite Y] [MulAction Γ Z] [MulAction Γ Y] (s : Γ) :
    fixc (Z × Y) s = fixc Z s * fixc Y s := by
  unfold fixc
  let e : fixedBy (Z × Y) s ≃ fixedBy Z s × fixedBy Y s :=
    { toFun := fun p => (⟨p.1.1, congrArg Prod.fst (mem_fixedBy.mp p.2)⟩,
          ⟨p.1.2, congrArg Prod.snd (mem_fixedBy.mp p.2)⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), Prod.ext (mem_fixedBy.mp q.1.2) (mem_fixedBy.mp q.2.2)⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl }
  rw [Nat.card_congr e, Nat.card_prod]
  push_cast; rfl

/-- The key identity. -/
lemma sum_char_fixc (c : ℝ) (Y : Type) [Fintype Y] [MulAction Γ Y] :
    ∑ s : Γ, ((σ s).trace - c) * (fixc Y s : ℝ) =
      ∑ y : Y, (Nat.card (stabilizer Γ y) : ℝ) *
        ((finrank ℝ (fixed σ (stabilizer Γ y)) : ℝ) - c) := by
  classical
  simp_rw [fixc_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  have h := sum_trace_eq σ (stabilizer Γ y)
  have hsub : ∑ s : Γ, ((σ s).trace - c) * (if s • y = y then (1 : ℝ) else 0) =
      ∑ s : stabilizer Γ y, ((σ s).trace - c) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_subtype
    intro s; simp [mem_stabilizer_iff]
  rw [hsub, Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  ring

/-- The divisibility property. -/
def PP (c : ℕ) (ψ : Γ → ℤ) : Prop :=
  ∀ (Y : Type) [Fintype Y] [MulAction Γ Y], ∃ z : ℤ,
    ∑ s : Γ, ((σ s).trace - c) * (ψ s : ℝ) * (fixc Y s : ℝ) = 2 * Fintype.card Γ * z

variable {σ}

lemma PP_add {c : ℕ} {ψ₁ ψ₂ : Γ → ℤ} (h₁ : PP σ c ψ₁) (h₂ : PP σ c ψ₂) : PP σ c (ψ₁ + ψ₂) := by
  intro Y _ _
  obtain ⟨z₁, hz₁⟩ := h₁ Y
  obtain ⟨z₂, hz₂⟩ := h₂ Y
  refine ⟨z₁ + z₂, ?_⟩
  simp only [Pi.add_apply, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib, hz₁, hz₂]

lemma PP_neg {c : ℕ} {ψ : Γ → ℤ} (h : PP σ c ψ) : PP σ c (-ψ) := by
  intro Y _ _
  obtain ⟨z, hz⟩ := h Y
  refine ⟨-z, ?_⟩
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul, Finset.sum_neg_distrib, hz]

lemma PP_zero (c : ℕ) : PP σ c 0 := by
  intro Y _ _
  exact ⟨0, by simp⟩

lemma PP_mul_fixc {c : ℕ} {ψ : Γ → ℤ} (h : PP σ c ψ) (Z : Type) [Fintype Z] [MulAction Γ Z] :
    PP σ c (ψ * fun s => fixc Z s) := by
  intro Y _ _
  obtain ⟨z, hz⟩ := h (Z × Y)
  refine ⟨z, ?_⟩
  rw [← hz]
  apply Finset.sum_congr rfl
  intro s _
  rw [fixc_prod]
  simp only [Pi.mul_apply, Int.cast_mul]
  ring

/-- The `Γ`-functions `a` with `PP ψ → PP (ψ * a)`. -/
def Sring (c : ℕ) : Subring (Γ → ℤ) where
  carrier := {a | ∀ ψ, PP σ c ψ → PP σ c (ψ * a)}
  one_mem' := fun ψ h => by simpa using h
  mul_mem' := fun ha hb ψ h => by rw [← mul_assoc]; exact hb _ (ha _ h)
  zero_mem' := fun _ψ _ => by simpa using PP_zero c
  add_mem' := fun ha hb ψ h => by rw [mul_add]; exact PP_add (ha _ h) (hb _ h)
  neg_mem' := fun ha ψ h => by rw [mul_neg]; exact PP_neg (ha _ h)

lemma fixc_mem_Sring (c : ℕ) (Z : Type) [Fintype Z] [MulAction Γ Z] :
    (fun s => fixc Z s) ∈ Sring (σ := σ) c := fun _ψ h => PP_mul_fixc h Z

variable (σ)

lemma PP_fixc_of_solvable (c : ℕ)
    (hc : ∀ E : Subgroup Γ, Group.IsSolvable E → finrank ℝ (fixed σ E) % 2 = c)
    (Z : Type) [Fintype Z] [MulAction Γ Z] (hZ : ∀ z : Z, Group.IsSolvable (stabilizer Γ z)) :
    PP σ c (fun s => fixc Z s) := by
  classical
  intro Y _ _
  have hid := sum_char_fixc σ c (Z × Y)
  have hsolv : ∀ t : Z × Y, finrank ℝ (fixed σ (stabilizer Γ t)) % 2 = c := by
    intro t
    have hle : stabilizer Γ t ≤ stabilizer Γ t.1 := fun g hg =>
      mem_stabilizer_iff.mpr (congrArg Prod.fst (mem_stabilizer_iff.mp hg))
    have := hZ t.1
    have : Group.IsSolvable (stabilizer Γ t) :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)
    exact hc _ this
  let w : Z × Y → ℤ := fun t => (finrank ℝ (fixed σ (stabilizer Γ t)) / 2 : ℕ)
  have hw : ∀ (g : Γ) t, w (g • t) = w t := by
    intro g t
    have hst := stabilizer_smul_eq_stabilizer_map_conj (G := Γ) g t
    show ((finrank ℝ (fixed σ (stabilizer Γ (g • t))) / 2 : ℕ) : ℤ) = _
    rw [hst, finrank_fixed_conj]
  obtain ⟨q, hq⟩ := card_dvd_sum_card_stabilizer_mul w hw
  refine ⟨q, ?_⟩
  have hterm : ∀ t : Z × Y, (Nat.card (stabilizer Γ t) : ℝ) *
      ((finrank ℝ (fixed σ (stabilizer Γ t)) : ℝ) - c) =
      2 * ((Nat.card (stabilizer Γ t) : ℤ) * w t : ℤ) := by
    intro t
    have h2 := Nat.div_add_mod (finrank ℝ (fixed σ (stabilizer Γ t))) 2
    rw [hsolv t] at h2
    have hm : ((finrank ℝ (fixed σ (stabilizer Γ t)) : ℕ) : ℝ) =
        2 * ((finrank ℝ (fixed σ (stabilizer Γ t)) / 2 : ℕ) : ℝ) + c := by exact_mod_cast h2.symm
    simp only [w]
    rw [hm, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    ring
  have : ∑ s : Γ, ((σ s).trace - c) * (fixc Z s : ℝ) * (fixc Y s : ℝ) =
      ∑ s : Γ, ((σ s).trace - c) * (fixc (Z × Y) s : ℝ) := by
    apply Finset.sum_congr rfl; intro s _; rw [fixc_prod]; push_cast; ring
  rw [this, hid, Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.mul_sum]
  have hq' : (∑ t : Z × Y, ((Nat.card (stabilizer Γ t) : ℤ) * w t : ℤ) : ℝ) =
      (Nat.card Γ : ℝ) * q := by exact_mod_cast hq
  push_cast at hq' ⊢
  rw [hq', Nat.card_eq_fintype_card]
  ring

end B


section Top

variable {Γ : Type} [Group Γ] [Fintype Γ] {d : ℕ} (σ : Γ →* Matrix (Fin d) (Fin d) ℝ)

lemma isIntegral_int (n : ℤ) : IsIntegral ℤ (n : ℝ) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := n))

theorem stepB_top (c : ℕ)
    (hc : ∀ E : Subgroup Γ, Group.IsSolvable E → finrank ℝ (fixed σ E) % 2 = c) :
    finrank ℝ (fixed σ ⊤) % 2 = c := by
  classical
  have hc2 : c < 2 := by rw [← hc ⊥ inferInstance]; exact Nat.mod_lt _ two_pos
  choose E hEsolv hEodd using fun s : Γ => exists_solvable_odd_fix s
  have hstabsolv : ∀ s (q : Γ ⧸ E s), Group.IsSolvable (stabilizer Γ q) := by
    intro s q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have : ((g : Γ) : Γ ⧸ E s) = g • ((1 : Γ) : Γ ⧸ E s) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    rw [this, stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]
    have := hEsolv s
    exact Group.isSolvable_of_surjective
      (f := (Subgroup.equivMapOfInjective (E s) (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).toMonoidHom) (MulEquiv.surjective _)
  let θ : Γ → Γ → ℤ := fun s t => fixc (Γ ⧸ E s) t
  have hPθ : ∀ s, PP σ c (θ s) := fun s => by
    have := Fintype.ofFinite (Γ ⧸ E s)
    exact PP_fixc_of_solvable σ c hc _ (hstabsolv s)
  have hθS : ∀ s, θ s ∈ Sring (σ := σ) c := fun s => by
    have := Fintype.ofFinite (Γ ⧸ E s)
    exact fixc_mem_Sring c _
  have hprodS : ∀ F : Finset Γ, (∏ s ∈ F, (1 - θ s)) ∈ Sring (σ := σ) c := fun F =>
    Subring.prod_mem _ (fun s _ => Subring.sub_mem _ (Subring.one_mem _) (hθS s))
  have hPF : ∀ F : Finset Γ, PP σ c (1 - ∏ s ∈ F, (1 - θ s)) := by
    intro F
    induction F using Finset.induction_on with
    | empty => rw [Finset.prod_empty, sub_self]; exact PP_zero c
    | insert t F ht ih =>
      rw [Finset.prod_insert ht]
      have : (1 : Γ → ℤ) - (1 - θ t) * ∏ s ∈ F, (1 - θ s) =
          (1 - ∏ s ∈ F, (1 - θ s)) + θ t * ∏ s ∈ F, (1 - θ s) := by ring
      rw [this]
      exact PP_add ih (hprodS F (θ t) (hPθ t))
  let u : Γ → ℤ := 1 - ∏ s : Γ, (1 - θ s)
  have hPu : PP σ c u := hPF Finset.univ
  have huS : u ∈ Sring (σ := σ) c := Subring.sub_mem _ (Subring.one_mem _) (hprodS _)
  have huodd : ∀ t, Odd (u t) := by
    intro t
    have hθt : Odd (θ t t) := by
      simp only [θ, fixc]; exact Int.odd_natCast _ |>.mpr (hEodd t)
    have hev : Even (1 - θ t t) := Odd.sub_odd odd_one hθt
    have hdvd : (2 : ℤ) ∣ ∏ s : Γ, (1 - θ s t) :=
      hev.two_dvd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ t))
    obtain ⟨r, hr⟩ := hdvd
    have : u t = 1 - ∏ s : Γ, (1 - θ s t) := by
      simp [u, Finset.prod_apply]
    rw [this, hr]
    exact ⟨-r, by ring⟩
  set k := Fintype.card Γ with hkdef
  have hPuM : PP σ c (u ^ (2 ^ k)) := by
    have h1 : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    rw [h1, pow_succ']
    exact Subring.pow_mem _ huS _ u hPu
  obtain ⟨z, hz⟩ := hPuM Unit
  have hfix1 : ∀ s : Γ, (fixc Unit s : ℝ) = 1 := by
    intro s
    have : fixedBy Unit s = Set.univ := Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
    simp [fixc, this]
  choose e he using fun s => two_pow_dvd_pow_two_pow_sub_one (u s) (huodd s) k
  set m := finrank ℝ (fixed σ ⊤) with hm
  let B : ℝ := ∑ s : Γ, ((σ s).trace - c) * (e s : ℝ)
  have hSig : ∑ s : Γ, ((σ s).trace - c) = (k : ℝ) * ((m : ℝ) - c) := by
    have h1 := sum_trace_eq σ ⊤
    have e2 : ∑ s : (⊤ : Subgroup Γ), (σ s).trace = ∑ s : Γ, (σ s).trace :=
      Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ => rfl)
    have hc' : Fintype.card (⊤ : Subgroup Γ) = k := Fintype.card_congr Subgroup.topEquiv.toEquiv
    rw [Finset.sum_sub_distrib, ← e2, h1, hc', Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← hkdef]
    ring
  have hmain : (k : ℝ) * ((m : ℝ) - c) + 2 ^ (k + 1) * B = 2 * k * z := by
    rw [← hSig, ← hz]
    simp only [hfix1, mul_one, B, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    have hs : ((u ^ (2 ^ k)) s : ℝ) = 1 + 2 ^ (k + 1) * (e s : ℝ) := by
      have := he s
      rw [Pi.pow_apply]
      have h' : (u s) ^ (2 ^ k) = 1 + 2 ^ (k + 1) * e s := by linarith
      rw [h']; push_cast; ring
    rw [hs]; ring
  have hBint : IsIntegral ℤ B := by
    apply IsIntegral.sum
    intro s _
    exact ((isIntegral_trace σ s).sub (by simpa using isIntegral_int (c : ℤ))).mul (isIntegral_int _)
  have hkpos : (0 : ℝ) < k := by rw [hkdef]; exact_mod_cast Fintype.card_pos
  obtain ⟨Bz, hBz⟩ := exists_int_of_isIntegral_of_eq_rat B hBint
    ((2 * k * z - k * ((m : ℚ) - c)) / 2 ^ (k + 1)) (by
      push_cast
      rw [eq_div_iff (by positivity)]
      linarith)
  have hint : (k : ℤ) * ((m : ℤ) - c) = 2 * k * z - 2 ^ (k + 1) * Bz := by
    rw [hBz] at hmain
    have : ((k : ℤ) * ((m : ℤ) - c) : ℝ) = ((2 * k * z - 2 ^ (k + 1) * Bz : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨a, o, ho, hko⟩ := Nat.exists_eq_two_pow_mul_odd (Fintype.card_ne_zero (α := Γ))
  have hak : a ≤ k := by
    have h1 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ k := by
      rw [hkdef, hko]; exact Nat.le_mul_of_pos_right _ ho.pos
    omega
  have hev := even_of_identity a o k ho hak ((m : ℤ) - c) z Bz (by
    have : ((2 ^ a * o : ℕ) : ℤ) = k := by rw [hkdef, hko]
    push_cast at this
    rw [this]; exact hint)
  obtain ⟨r, hr⟩ := hev
  omega

end Top

section Final

theorem stepB {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℝ)
    (c : ℕ) (hc : ∀ E : Subgroup G, Group.IsSolvable E → Module.finrank ℝ (fixed ρ E) % 2 = c)
    (S : Subgroup G) : Module.finrank ℝ (fixed ρ S) % 2 = c := by
  classical
  let σ : S →* Matrix (Fin d) (Fin d) ℝ := ρ.comp S.subtype
  have hfix : ∀ E : Subgroup S, fixed σ E = fixed ρ (E.map S.subtype) := by
    intro E; ext v; rw [mem_fixed_iff, mem_fixed_iff]
    constructor
    · rintro h _ ⟨x, hx, rfl⟩; exact h x hx
    · intro h x hx; exact h _ ⟨x, hx, rfl⟩
  have htop : fixed ρ S = fixed σ ⊤ := by
    rw [hfix, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [htop]
  apply stepB_top σ c
  intro E hE
  rw [hfix]
  apply hc
  exact Group.isSolvable_of_surjective
    (f := (Subgroup.equivMapOfInjective E S.subtype S.subtype_injective).toMonoidHom)
    (MulEquiv.surjective _)

end Final

end StepBSec

end MAL88

theorem BR.solution : Boundless.Problems.Curated.NonOrientableRepresentationSpheres.Goal := by
  intro G _ _ d ρ hN
  by_contra hcon
  have hc : ∀ E : Subgroup G, Group.IsSolvable E →
      Module.finrank ℝ (fixed ρ E) % 2 = Module.finrank ℝ (fixed ρ ⊥) % 2 := by
    intro E hE
    by_contra hne
    exact hcon ⟨E, ⊥, hE, inferInstance, hne⟩
  obtain ⟨K₁, K₂, hK⟩ := MAL88.stepA ρ hN
  exact hK ((MAL88.stepB ρ _ hc K₁).trans (MAL88.stepB ρ _ hc K₂).symm)
