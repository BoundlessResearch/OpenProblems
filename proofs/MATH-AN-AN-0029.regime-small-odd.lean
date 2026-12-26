import Boundless.Problems.Curated.OddPolygonDistanceProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

namespace MathAnAn0029SmallOdd

open Boundless.Problems.Curated.OddPolygonDistanceProduct
open Finset

/-!
Proof of `OddPolygonDistanceProduct.SmallOdd` (`n ∈ {3, 5}`), following
S. Cambie, A. Decadt, Y. Dong, T. Hu, and Q. Tang (arXiv:2603.07088, Prop. 15)
and Reinhardt (1922) / Datta (1997) for the pentagon perimeter bound. The case `n = 5` was first
proved, with the same argument, by Z. Ibragimov and T. Le, "The n-diameter of planar sets of
constant width", Involve 5 (2012), 327-338, Theorem 3.1.
-/

private lemma prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (mem_insert_of_mem hi)
    have hfa : 0 ≤ f a := hf a (mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (mem_insert_self a s))
    exact mul_le_mul (hfg a (mem_insert_self a s)) (ih hfs hfgs) (prod_nonneg hfs) hga

private lemma continuous_finset_prod' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

private lemma sum_shift_eq (n : ℕ) (g : ℕ → ℝ) (hg : g n = g 0) :
    ∑ m : Fin n, g m.val = ∑ m : Fin n, g (m.val + 1) := by
  have hdiff : ∀ k : ℕ, ∑ m : Fin k, (g (m.val + 1) - g m.val) = g k - g 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring
  have h0 : ∑ m : Fin n, (g (m.val + 1) - g m.val) = 0 := by
    rw [hdiff n, hg, sub_self]
  rw [sum_sub_distrib] at h0
  linarith

private lemma sum_telescope (n : ℕ) (f : ℕ → ℝ) :
    ∑ m : Fin n, (f (m.val + 1) - f m.val) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  by_contra hle
  push Not at hle
  have hneg : 0 ≤ -z.arg := by linarith
  have hpi : -z.arg ≤ Real.pi := by linarith [Complex.neg_pi_lt_arg z]
  have hsin_nonpos : Real.sin z.arg ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi hneg hpi
    rw [Real.sin_neg] at this
    linarith
  have him : z.im = ‖z‖ * Real.sin z.arg := by
    have hpol := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
    rw [← hpol]
    simp
  nlinarith [norm_nonneg z]

private lemma distProd_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ distProd z := by
  unfold distProd
  exact prod_nonneg fun i _ => prod_nonneg fun j _ => norm_nonneg _

private lemma distProd_translate {n : ℕ} (z : Fin n → ℂ) (c : ℂ) :
    distProd (fun i => z i - c) = distProd z := by
  unfold distProd
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  have h : (z i - c) - (z j - c) = z i - z j := by ring
  rw [h]

private lemma distProd_rotate {n : ℕ} (z : Fin n → ℂ) (θ : ℝ) :
    distProd (fun i => Complex.exp (θ * Complex.I) * z i) = distProd z := by
  unfold distProd
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma distProd_reindex {n : ℕ} (z : Fin n → ℂ) (e : Fin n ≃ Fin n) :
    distProd (z ∘ e) = distProd z := by
  unfold distProd
  symm
  rw [← Equiv.prod_comp e]
  refine prod_congr rfl fun i _ => ?_
  have hmap : (univ.erase (e i) : Finset (Fin n)) = (univ.erase i).map e.toEmbedding := by
    ext x
    simp only [mem_erase, mem_univ, and_true, mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      intro heq
      apply hx
      rw [← heq, e.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      exact fun h => hy (e.injective h)
  rw [hmap, prod_map]
  rfl

private lemma boundAt_three : BoundAt 3 := by
  intro z hz
  have hprod : distProd z ≤ (2 : ℝ) ^ 6 := by
    unfold distProd
    have h1 : ∀ i : Fin 3, ∏ j ∈ univ.erase i, ‖z i - z j‖ ≤ (2 : ℝ) ^ 2 := by
      intro i
      calc ∏ j ∈ univ.erase i, ‖z i - z j‖
          ≤ ∏ _j ∈ univ.erase i, (2 : ℝ) :=
            prod_le_prod_nn _ _ _ (fun j _ => norm_nonneg _) (fun j _ => hz i j)
        _ = (2 : ℝ) ^ (univ.erase i).card := by rw [prod_const]
        _ = (2 : ℝ) ^ 2 := by simp
    calc ∏ i : Fin 3, ∏ j ∈ univ.erase i, ‖z i - z j‖
        ≤ ∏ _i : Fin 3, (2 : ℝ) ^ 2 :=
          prod_le_prod_nn _ _ _ (fun i _ => prod_nonneg fun j _ => norm_nonneg _) (fun i _ => h1 i)
      _ = ((2 : ℝ) ^ 2) ^ 3 := by simp
      _ = (2 : ℝ) ^ 6 := by norm_num
  have hreg : regularValue 3 = (2 : ℝ) ^ 6 := by
    unfold regularValue
    have harg : Real.pi / (2 * (3 : ℕ)) = Real.pi / 6 := by push_cast; ring
    rw [harg, Real.cos_pi_div_six]
    have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have h6 : (Real.sqrt 3 / 2) ^ (3 * (3 - 1)) = 27 / 64 := by
      have : (Real.sqrt 3 / 2) ^ 6 = ((Real.sqrt 3 / 2) ^ 2) ^ 3 := by ring
      simpa [this, hsq] using (by norm_num : (3 / 4 : ℝ) ^ 3 = 27 / 64)
    rw [h6]
    norm_num
  linarith

/-! ### Trigonometric and AM-GM helpers for `n = 5` -/

private lemma sin_pi_div_ten : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
  have hsin_nn : 0 ≤ Real.sin (Real.pi / 10) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : Real.cos (Real.pi / 5) = 1 - 2 * Real.sin (Real.pi / 10) ^ 2 := by
    have h2 : Real.pi / 5 = 2 * (Real.pi / 10) := by ring
    rw [h2, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (Real.pi / 10)
    linarith
  rw [Real.cos_pi_div_five] at hcos
  have hsq : Real.sin (Real.pi / 10) ^ 2 = ((Real.sqrt 5 - 1) / 4) ^ 2 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hrhs_nn : 0 ≤ (Real.sqrt 5 - 1) / 4 := by
    have : (1 : ℝ) ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  nlinarith

private lemma regularValue_five :
    regularValue 5 = (2 : ℝ) ^ 10 * (Real.sqrt 5 - 1) ^ 10 := by
  unfold regularValue
  have harg : Real.pi / (2 * (5 : ℕ)) = Real.pi / 10 := by push_cast; ring
  rw [harg]
  have hcos_sq : Real.cos (Real.pi / 10) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 10)
    rw [sin_pi_div_ten] at h1
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hcos_pos : 0 < (5 + Real.sqrt 5) / 8 := by positivity
  have hpow : Real.cos (Real.pi / 10) ^ (5 * (5 - 1)) = ((5 + Real.sqrt 5) / 8) ^ 10 := by
    have : 5 * (5 - 1) = 2 * 10 := by norm_num
    rw [this, pow_mul, hcos_sq]
  rw [hpow]
  have hne : ((5 + Real.sqrt 5) / 8) ^ 10 ≠ 0 := pow_ne_zero 10 (ne_of_gt hcos_pos)
  rw [div_eq_iff hne]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hbase : (2 : ℝ) * (Real.sqrt 5 - 1) ^ 2 * ((5 + Real.sqrt 5) / 8) ^ 2 = 5 / 2 := by
    nlinarith [sq_nonneg (Real.sqrt 5)]
  have hbase2 : (2 : ℝ) ^ 2 * (Real.sqrt 5 - 1) ^ 2 * ((5 + Real.sqrt 5) / 8) ^ 2 = 5 := by
    linarith
  calc ((5 : ℕ) : ℝ) ^ 5 = (5 : ℝ) ^ 5 := by norm_num
    _ = ((2 : ℝ) ^ 2 * (Real.sqrt 5 - 1) ^ 2 * ((5 + Real.sqrt 5) / 8) ^ 2) ^ 5 := by
        rw [hbase2]
    _ = (2 : ℝ) ^ 10 * (Real.sqrt 5 - 1) ^ 10 * ((5 + Real.sqrt 5) / 8) ^ 10 := by ring

private lemma sin_tangent_bound {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi)
    (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi) :
    Real.sin x ≤ Real.sin a + Real.cos a * (x - a) := by
  let g : ℝ → ℝ := fun t => Real.sin a + Real.cos a * (t - a) - Real.sin t
  have hderiv : ∀ t, HasDerivAt g (Real.cos a - Real.cos t) t := fun t => by
    have h1 : HasDerivAt (fun s => Real.sin a + Real.cos a * (s - a)) (Real.cos a) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul (Real.cos a) |>.const_add (Real.sin a)
    exact h1.sub (Real.hasDerivAt_sin t)
  have hdiff : Differentiable ℝ g := fun t => (hderiv t).differentiableAt
  have hg : ∀ t, deriv g t = Real.cos a - Real.cos t := fun t => (hderiv t).deriv
  have hga : g a = 0 := by simp [g]
  have hge : 0 ≤ g x := by
    rcases le_total x a with hxa | hax
    · have hanti : AntitoneOn g (Set.Icc 0 a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a)
          hdiff.continuous.continuousOn hdiff.differentiableOn ?_
        intro t ht
        rw [interior_Icc] at ht
        rw [hg]
        have ht' : t ∈ Set.Icc 0 Real.pi := ⟨le_of_lt ht.1, le_trans (le_of_lt ht.2) ha1⟩
        have ha' : a ∈ Set.Icc 0 Real.pi := ⟨ha0, ha1⟩
        have hcos : Real.cos a ≤ Real.cos t :=
          Real.strictAntiOn_cos.antitoneOn ht' ha' (le_of_lt ht.2)
        linarith
      rw [← hga]
      exact hanti ⟨hx0, hxa⟩ ⟨ha0, le_refl a⟩ hxa
    · have hmono : MonotoneOn g (Set.Icc a Real.pi) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc a Real.pi)
          hdiff.continuous.continuousOn hdiff.differentiableOn ?_
        intro t ht
        rw [interior_Icc] at ht
        rw [hg]
        have ht' : t ∈ Set.Icc 0 Real.pi := ⟨le_trans ha0 (le_of_lt ht.1), le_of_lt ht.2⟩
        have ha' : a ∈ Set.Icc 0 Real.pi := ⟨ha0, ha1⟩
        have hcos : Real.cos t ≤ Real.cos a :=
          Real.strictAntiOn_cos.antitoneOn ha' ht' (le_of_lt ht.1)
        linarith
      rw [← hga]
      exact hmono ⟨le_refl a, ha1⟩ ⟨hax, hx1⟩ hax
  dsimp [g] at hge
  linarith

private lemma am_gm_fin5 (s : Fin 5 → ℝ) (hs : ∀ i, 0 ≤ s i) :
    ∏ i : Fin 5, s i ≤ ((∑ i : Fin 5, s i) / 5) ^ 5 := by
  set μ : ℝ := (∑ i : Fin 5, s i) / 5
  by_cases hμ : μ = 0
  · have hsum0 : ∑ i : Fin 5, s i = 0 := by dsimp [μ] at hμ; linarith
    have h0 : s 0 = 0 := by
      have := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hs i) |>.mp hsum0 0 (mem_univ 0)
      exact this
    have hprod0 : ∏ i : Fin 5, s i = 0 :=
      Finset.prod_eq_zero (mem_univ (0 : Fin 5)) h0
    rw [hprod0, hμ]
    norm_num
  · have hμ_pos : 0 < μ := by
      have hnn : 0 ≤ μ := div_nonneg (sum_nonneg fun i _ => hs i) (by norm_num)
      exact lt_of_le_of_ne hnn (Ne.symm hμ)
    have hterm : ∀ i : Fin 5, s i / μ ≤ Real.exp (s i / μ - 1) := fun i => by
      linarith [Real.add_one_le_exp (s i / μ - 1)]
    have hprod : ∏ i : Fin 5, (s i / μ) ≤ ∏ i : Fin 5, Real.exp (s i / μ - 1) :=
      prod_le_prod_nn _ _ _ (fun i _ => div_nonneg (hs i) (le_of_lt hμ_pos)) (fun i _ => hterm i)
    rw [← Real.exp_sum] at hprod
    have hsum_zero : ∑ i : Fin 5, (s i / μ - 1) = 0 := by
      rw [sum_sub_distrib, ← sum_div]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hsum_ne : ∑ i : Fin 5, s i ≠ 0 := by
        intro h0; apply hμ; dsimp [μ]; rw [h0]; norm_num
      dsimp [μ]
      field_simp [hsum_ne]
      ring
    rw [hsum_zero, Real.exp_zero] at hprod
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin] at hprod
    exact (div_le_one (pow_pos hμ_pos 5)).mp hprod

/-! ### Step 1: Compactness and existence of a maximizer -/

private lemma exists_maximizer :
    ∃ w : Fin 5 → ℂ, w 0 = 0 ∧ (∀ i j, ‖w i - w j‖ ≤ 2) ∧
      ∀ z : Fin 5 → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) → distProd z ≤ distProd w := by
  let S : Set (Fin 5 → ℂ) :=
    {z | z 0 = 0 ∧ ∀ i j, ‖z i - z j‖ ≤ 2}
  let B : Set (Fin 5 → ℂ) := Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 2
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall 0 2
  have hSB : S ⊆ B := by
    intro z hz i _
    simp only [Metric.mem_closedBall, dist_zero_right]
    simpa [hz.1] using hz.2 i 0
  have hS_closed : IsClosed S := by
    have h0 : IsClosed {z : Fin 5 → ℂ | z 0 = 0} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {z : Fin 5 → ℂ | ∀ i j, ‖z i - z j‖ ≤ 2} := by
      have : {z : Fin 5 → ℂ | ∀ i j, ‖z i - z j‖ ≤ 2} =
          ⋂ i : Fin 5, ⋂ j : Fin 5, {z : Fin 5 → ℂ | ‖z i - z j‖ ≤ 2} := by
        ext z; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le ((continuous_apply i).sub (continuous_apply j)).norm continuous_const
    exact h0.inter h1
  have hS_comp : IsCompact S := hB_comp.of_isClosed_subset hS_closed hSB
  have hS_ne : S.Nonempty := ⟨fun _ => 0, rfl, fun _ _ => by simp⟩
  have hcont : Continuous (distProd : (Fin 5 → ℂ) → ℝ) := by
    unfold distProd
    exact continuous_finset_prod' _ _ fun i _ =>
      continuous_finset_prod' _ _ fun j _ =>
        ((continuous_apply i).sub (continuous_apply j)).norm
  obtain ⟨w, hwS, hwMax⟩ := hS_comp.exists_isMaxOn hS_ne hcont.continuousOn
  refine ⟨w, hwS.1, hwS.2, fun z hz => ?_⟩
  let z' : Fin 5 → ℂ := fun i => z i - z 0
  have hz'S : z' ∈ S := by
    refine ⟨sub_self _, fun i j => ?_⟩
    have hsub : z' i - z' j = z i - z j := by dsimp [z']; ring
    rw [hsub]
    exact hz i j
  calc distProd z = distProd z' := (distProd_translate z (z 0)).symm
    _ ≤ distProd w := hwMax hz'S

private lemma maximizer_pos {w : Fin 5 → ℂ}
    (hwMax : ∀ z : Fin 5 → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) → distProd z ≤ distProd w) :
    0 < distProd w := by
  let z0 : Fin 5 → ℂ := fun i => (((i.val : ℝ) / 5 : ℝ) : ℂ)
  have hz0_diam : ∀ i j : Fin 5, ‖z0 i - z0 j‖ ≤ 2 := by
    intro i j
    dsimp [z0]
    have hsub : (((i.val : ℝ) / 5 : ℝ) : ℂ) - (((j.val : ℝ) / 5 : ℝ) : ℂ) =
        ((((i.val : ℝ) - (j.val : ℝ)) / 5 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, sub_div]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hi : (i.val : ℝ) < 5 := Nat.cast_lt.mpr i.isLt
    have hj : (j.val : ℝ) < 5 := Nat.cast_lt.mpr j.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5), abs_le]
    constructor <;> linarith
  have hz0_pos : 0 < distProd z0 := by
    unfold distProd
    refine prod_pos fun i _ => prod_pos fun j hj => ?_
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hne : j ≠ i := ne_of_mem_erase hj
    dsimp [z0] at heq
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re] at hre
    have hval : i.val = j.val := Nat.cast_injective (by linarith : (i.val : ℝ) = (j.val : ℝ))
    exact hne (Fin.ext hval.symm)
  exact lt_of_lt_of_le hz0_pos (hwMax z0 hz0_diam)

private lemma maximizer_injective {w : Fin 5 → ℂ} (hpos : 0 < distProd w) :
    Function.Injective w := by
  intro i j hij
  by_contra hne
  have hzero : distProd w = 0 := by
    unfold distProd
    refine prod_eq_zero (mem_univ i) ?_
    refine prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, mem_univ j⟩) ?_
    simp [hij]
  linarith

/-! ### Step 2: Every vertex of a maximizer lies on a diameter of length 2 -/

private lemma distProd_update_eq (w : Fin 5 → ℂ) (i : Fin 5) (x : ℂ) :
    distProd (Function.update w i x) =
      (∏ a ∈ univ.erase i, ∏ b ∈ (univ.erase i).erase a, ‖w a - w b‖) *
        (∏ j ∈ univ.erase i, ‖x - w j‖) ^ 2 := by
  let w' := Function.update w i x
  unfold distProd
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have h_i : ∏ j ∈ univ.erase i, ‖w' i - w' j‖ = ∏ j ∈ univ.erase i, ‖x - w j‖ := by
    refine prod_congr rfl fun j hj => ?_
    have hne : j ≠ i := ne_of_mem_erase hj
    simp [w', hne]
  have h_other : ∏ a ∈ univ.erase i, ∏ b ∈ univ.erase a, ‖w' a - w' b‖ =
      (∏ a ∈ univ.erase i, ‖w a - x‖) *
        ∏ a ∈ univ.erase i, ∏ b ∈ (univ.erase i).erase a, ‖w a - w b‖ := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun a ha => ?_
    have hai : a ≠ i := ne_of_mem_erase ha
    have hi_mem : i ∈ univ.erase a := mem_erase.mpr ⟨hai.symm, mem_univ i⟩
    rw [← mul_prod_erase (univ.erase a) _ hi_mem]
    congr 1
    · simp [w', hai]
    · have herase : (univ.erase a).erase i = (univ.erase i).erase a := by
        ext b; simp [and_comm]
      rw [herase]
      refine prod_congr rfl fun b hb => ?_
      have hba : b ≠ a := ne_of_mem_erase hb
      have hbi : b ≠ i := ne_of_mem_erase (mem_of_mem_erase hb)
      simp [w', hai, hbi]
  have hsymm : ∏ a ∈ univ.erase i, ‖w a - x‖ = ∏ j ∈ univ.erase i, ‖x - w j‖ :=
    prod_congr rfl fun j _ => norm_sub_rev (w j) x
  rw [h_i, h_other, hsymm]
  ring

private lemma exists_poly_increase_step (a0 : ℂ) (ha0 : a0 ≠ 0) (δ : ℝ) (hδ : 0 < δ)
    (k k' : ℕ) (hk : 1 ≤ k) (hk' : k' = k + 1) (c : ℂ) (hc : c ≠ 0) (rem : ℂ → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hrem : ∀ h : ℂ, ‖h‖ ≤ 1 → ‖rem h‖ ≤ M * ‖h‖ ^ k') :
    ∃ h : ℂ, ‖h‖ ≤ δ ∧ ‖a0‖ < ‖a0 + c * h ^ k + rem h‖ := by
  subst hk'
  have hnorm0 : 0 < ‖a0‖ := norm_pos_iff.mpr ha0
  have hnormc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  let z0 : ℂ := (a0 / (‖a0‖ : ℂ)) * ((‖c‖ : ℂ) / c)
  have hz0_norm : ‖z0‖ = 1 := by
    dsimp [z0]
    rw [norm_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg a0), Real.norm_of_nonneg (norm_nonneg c),
      div_self (ne_of_gt hnorm0), div_self (ne_of_gt hnormc), mul_one]
  let u : ℂ := Complex.exp (((z0.arg / (k : ℝ) : ℝ) : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have huk : u ^ k = z0 := by
    dsimp [u]
    rw [← Complex.exp_nat_mul]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (k : ℂ) * (((z0.arg / (k : ℝ) : ℝ) : ℂ) * Complex.I) =
        (z0.arg : ℂ) * Complex.I := by
      have hkr : (k : ℝ) * (z0.arg / (k : ℝ)) = z0.arg := mul_div_cancel₀ _ hk0
      rw [← mul_assoc]
      congr 1
      exact_mod_cast hkr
    rw [hmul]
    simpa [hz0_norm] using Complex.norm_mul_exp_arg_mul_I z0
  have hcu : c * u ^ k = ((‖c‖ / ‖a0‖ : ℝ) : ℂ) * a0 := by
    rw [huk]
    dsimp [z0]
    push_cast
    calc c * (a0 / (‖a0‖ : ℂ) * ((‖c‖ : ℂ) / c))
        = (a0 / (‖a0‖ : ℂ)) * (c * ((‖c‖ : ℂ) / c)) := by ring
      _ = (a0 / (‖a0‖ : ℂ)) * (‖c‖ : ℂ) := by rw [mul_div_cancel₀ _ hc]
      _ = (‖c‖ : ℂ) / (‖a0‖ : ℂ) * a0 := by ring
  let t : ℝ := min (min δ 1) (‖c‖ / (2 * (M + 1)))
  have ht_pos : 0 < t := lt_min (lt_min hδ zero_lt_one) (div_pos hnormc (by linarith))
  have ht_le_δ : t ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have ht_le_1 : t ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have ht_le_M : t ≤ ‖c‖ / (2 * (M + 1)) := min_le_right _ _
  refine ⟨(t : ℂ) * u, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos), hu_norm, mul_one]
    exact ht_le_δ
  · have hnorm_h : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos), hu_norm, mul_one]
    have hmain : a0 + c * ((t : ℂ) * u) ^ k =
        ((1 + (‖c‖ / ‖a0‖) * t ^ k : ℝ) : ℂ) * a0 := by
      rw [mul_pow, mul_left_comm, hcu]
      push_cast
      ring
    have hscale_pos : 0 ≤ 1 + (‖c‖ / ‖a0‖) * t ^ k := by positivity
    have hmain_norm : ‖a0 + c * ((t : ℂ) * u) ^ k‖ = ‖a0‖ + ‖c‖ * t ^ k := by
      rw [hmain, norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale_pos,
        add_mul, one_mul, mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hnorm0)]
    have hrem_bd : ‖rem ((t : ℂ) * u)‖ ≤ M * t ^ (k + 1) := by
      have h1 := hrem ((t : ℂ) * u) (by rw [hnorm_h]; exact ht_le_1)
      rwa [hnorm_h] at h1
    have htri : ‖a0 + c * ((t : ℂ) * u) ^ k‖ - ‖rem ((t : ℂ) * u)‖ ≤
        ‖a0 + c * ((t : ℂ) * u) ^ k + rem ((t : ℂ) * u)‖ := by
      have hadd := norm_add_le (a0 + c * ((t : ℂ) * u) ^ k + rem ((t : ℂ) * u))
        (-rem ((t : ℂ) * u))
      rw [add_neg_cancel_right, norm_neg] at hadd
      linarith
    have hMt : M * t < ‖c‖ := by
      have h1 : t * (2 * (M + 1)) ≤ ‖c‖ := (le_div_iff₀ (by linarith)).mp ht_le_M
      nlinarith
    have htk_pos : 0 < t ^ k := pow_pos ht_pos k
    have hstrict : M * t ^ (k + 1) < ‖c‖ * t ^ k := by
      rw [pow_succ]
      have : M * (t ^ k * t) = (M * t) * t ^ k := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right hMt htk_pos
    linarith

private lemma exists_poly_increase (a0 a1 a2 a3 : ℂ) (ha0 : a0 ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ h : ℂ, ‖h‖ ≤ δ ∧
      ‖a0‖ < ‖a0 + a1 * h + a2 * h ^ 2 + a3 * h ^ 3 + h ^ 4‖ := by
  by_cases h1 : a1 ≠ 0
  · have hM1 : 0 ≤ ‖a2‖ + ‖a3‖ + 1 := by positivity
    have hrem1 : ∀ h : ℂ, ‖h‖ ≤ 1 →
        ‖a2 * h ^ 2 + a3 * h ^ 3 + h ^ 4‖ ≤ (‖a2‖ + ‖a3‖ + 1) * ‖h‖ ^ 2 := by
      intro h hh1
      have h2 : ‖h‖ ^ 3 ≤ ‖h‖ ^ 2 := by
        calc ‖h‖ ^ 3 = ‖h‖ ^ 2 * ‖h‖ := by ring
          _ ≤ ‖h‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hh1 (sq_nonneg _)
          _ = ‖h‖ ^ 2 := mul_one _
      have h3 : ‖h‖ ^ 4 ≤ ‖h‖ ^ 2 := by
        calc ‖h‖ ^ 4 = ‖h‖ ^ 3 * ‖h‖ := by ring
          _ ≤ ‖h‖ ^ 2 * 1 := mul_le_mul h2 hh1 (norm_nonneg h) (sq_nonneg _)
          _ = ‖h‖ ^ 2 := mul_one _
      have t1 := norm_add_le (a2 * h ^ 2 + a3 * h ^ 3) (h ^ 4)
      have t2 := norm_add_le (a2 * h ^ 2) (a3 * h ^ 3)
      have hn2 : ‖a2 * h ^ 2‖ = ‖a2‖ * ‖h‖ ^ 2 := by rw [norm_mul, norm_pow]
      have hn3 : ‖a3 * h ^ 3‖ = ‖a3‖ * ‖h‖ ^ 3 := by rw [norm_mul, norm_pow]
      have hn4 : ‖h ^ 4‖ = ‖h‖ ^ 4 := norm_pow h 4
      have h3m : ‖a3‖ * ‖h‖ ^ 3 ≤ ‖a3‖ * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg a3)
      linarith
    obtain ⟨h, hh, hlt⟩ := exists_poly_increase_step a0 ha0 δ hδ 1 2 (by omega) rfl a1 h1
      (fun h => a2 * h ^ 2 + a3 * h ^ 3 + h ^ 4) (‖a2‖ + ‖a3‖ + 1) hM1 hrem1
    refine ⟨h, hh, ?_⟩
    convert hlt using 2
    ring
  · push Not at h1
    by_cases h2 : a2 ≠ 0
    · have hM2 : 0 ≤ ‖a3‖ + 1 := by positivity
      have hrem2 : ∀ h : ℂ, ‖h‖ ≤ 1 →
          ‖a3 * h ^ 3 + h ^ 4‖ ≤ (‖a3‖ + 1) * ‖h‖ ^ 3 := by
        intro h hh1
        have h3 : ‖h‖ ^ 4 ≤ ‖h‖ ^ 3 := by
          calc ‖h‖ ^ 4 = ‖h‖ ^ 3 * ‖h‖ := by ring
            _ ≤ ‖h‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hh1 (pow_nonneg (norm_nonneg h) 3)
            _ = ‖h‖ ^ 3 := mul_one _
        have t1 := norm_add_le (a3 * h ^ 3) (h ^ 4)
        have hn3 : ‖a3 * h ^ 3‖ = ‖a3‖ * ‖h‖ ^ 3 := by rw [norm_mul, norm_pow]
        have hn4 : ‖h ^ 4‖ = ‖h‖ ^ 4 := norm_pow h 4
        linarith
      obtain ⟨h, hh, hlt⟩ := exists_poly_increase_step a0 ha0 δ hδ 2 3 (by omega) rfl a2 h2
        (fun h => a3 * h ^ 3 + h ^ 4) (‖a3‖ + 1) hM2 hrem2
      refine ⟨h, hh, ?_⟩
      convert hlt using 2
      rw [h1]; ring
    · push Not at h2
      by_cases h3 : a3 ≠ 0
      · obtain ⟨h, hh, hlt⟩ := exists_poly_increase_step a0 ha0 δ hδ 3 4 (by omega) rfl a3 h3
          (fun h => h ^ 4) 1 (by norm_num)
          (fun h _ => by simp [norm_pow])
        refine ⟨h, hh, ?_⟩
        convert hlt using 2
        rw [h1, h2]; ring
      · push Not at h3
        obtain ⟨h, hh, hlt⟩ := exists_poly_increase_step a0 ha0 δ hδ 4 5 (by omega) rfl 1
          one_ne_zero (fun _ => 0) 0 (by norm_num) (fun _ _ => by simp)
        refine ⟨h, hh, ?_⟩
        convert hlt using 2
        rw [h1, h2, h3]; ring

private lemma maximizer_has_diameter {w : Fin 5 → ℂ}
    (hw_diam : ∀ i j, ‖w i - w j‖ ≤ 2)
    (hwMax : ∀ z : Fin 5 → ℂ, (∀ i j, ‖z i - z j‖ ≤ 2) → distProd z ≤ distProd w)
    (i : Fin 5) :
    ∃ j : Fin 5, j ≠ i ∧ ‖w i - w j‖ = 2 := by
  by_contra hnone
  push Not at hnone
  have hlt : ∀ j ∈ univ.erase i, ‖w i - w j‖ < 2 := fun j hj =>
    lt_of_le_of_ne (hw_diam i j) (hnone j (ne_of_mem_erase hj))
  have hne_erase : (univ.erase i : Finset (Fin 5)).Nonempty := by
    have : 1 < (univ : Finset (Fin 5)).card := by simp
    exact card_pos.mp (by rw [card_erase_of_mem (mem_univ i)]; simp)
  let δ : ℝ := (univ.erase i).inf' hne_erase (fun j => 2 - ‖w i - w j‖)
  have hδ_pos : 0 < δ := (lt_inf'_iff hne_erase).mpr fun j hj => sub_pos.mpr (hlt j hj)
  -- Enumerate the 4 elements of univ.erase i
  have hcard4 : (univ.erase i).card = 4 := by simp
  let e : ↥(univ.erase i) ≃ Fin 4 := (univ.erase i).equivFinOfCardEq hcard4
  let d : Fin 4 → ℂ := fun k => w i - w (e.symm k).1
  have hpoly : ∀ h : ℂ, ∏ j ∈ univ.erase i, (w i + h - w j) =
      ∏ k : Fin 4, (d k + h) := by
    intro h
    rw [← prod_coe_sort (univ.erase i), ← Equiv.prod_comp e.symm]
    refine prod_congr rfl fun k _ => ?_
    dsimp [d]; ring
  have hexpand : ∀ h : ℂ, ∏ k : Fin 4, (d k + h) =
      (d 0 * d 1 * d 2 * d 3) +
      (d 1 * d 2 * d 3 + d 0 * d 2 * d 3 + d 0 * d 1 * d 3 + d 0 * d 1 * d 2) * h +
      (d 0 * d 1 + d 0 * d 2 + d 0 * d 3 + d 1 * d 2 + d 1 * d 3 + d 2 * d 3) * h ^ 2 +
      (d 0 + d 1 + d 2 + d 3) * h ^ 3 + h ^ 4 := by
    intro h
    rw [Fin.prod_univ_four]
    ring
  have hpos := maximizer_pos hwMax
  have hinj := maximizer_injective hpos
  have ha0_ne : d 0 * d 1 * d 2 * d 3 ≠ 0 := by
    have hd_ne : ∀ k : Fin 4, d k ≠ 0 := fun k heq => by
      dsimp [d] at heq
      exact (ne_of_mem_erase (e.symm k).2) (hinj (sub_eq_zero.mp heq).symm)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hd_ne 0) (hd_ne 1)) (hd_ne 2)) (hd_ne 3)
  obtain ⟨h, hh_le, hnorm_lt⟩ := exists_poly_increase
    (d 0 * d 1 * d 2 * d 3)
    (d 1 * d 2 * d 3 + d 0 * d 2 * d 3 + d 0 * d 1 * d 3 + d 0 * d 1 * d 2)
    (d 0 * d 1 + d 0 * d 2 + d 0 * d 3 + d 1 * d 2 + d 1 * d 3 + d 2 * d 3)
    (d 0 + d 1 + d 2 + d 3)
    ha0_ne δ hδ_pos
  let w' := Function.update w i (w i + h)
  have hw'_diam : ∀ a b : Fin 5, ‖w' a - w' b‖ ≤ 2 := by
    intro a b
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb; simp [w']
    · subst ha
      have hmem : b ∈ univ.erase a := mem_erase.mpr ⟨hb, mem_univ b⟩
      have hδb : δ ≤ 2 - ‖w a - w b‖ := inf'_le _ hmem
      simp only [w', Function.update_self, Function.update_of_ne hb]
      calc ‖w a + h - w b‖ = ‖(w a - w b) + h‖ := by ring_nf
        _ ≤ ‖w a - w b‖ + ‖h‖ := norm_add_le _ _
        _ ≤ ‖w a - w b‖ + δ := by linarith
        _ ≤ 2 := by linarith
    · subst hb
      have hmem : a ∈ univ.erase b := mem_erase.mpr ⟨ha, mem_univ a⟩
      have hδa : δ ≤ 2 - ‖w b - w a‖ := inf'_le _ hmem
      simp only [w', Function.update_self, Function.update_of_ne ha]
      rw [norm_sub_rev]
      calc ‖w b + h - w a‖ = ‖(w b - w a) + h‖ := by ring_nf
        _ ≤ ‖w b - w a‖ + ‖h‖ := norm_add_le _ _
        _ ≤ ‖w b - w a‖ + δ := by linarith
        _ ≤ 2 := by linarith
    · simp only [w', Function.update_of_ne ha, Function.update_of_ne hb]
      exact hw_diam a b
  have hprod_lt : ∏ j ∈ univ.erase i, ‖w i - w j‖ < ∏ j ∈ univ.erase i, ‖w i + h - w j‖ := by
    rw [← norm_prod, ← norm_prod]
    have h0 : ∏ j ∈ univ.erase i, (w i - w j) = d 0 * d 1 * d 2 * d 3 := by
      have := hpoly 0
      simp only [add_zero] at this
      rw [this, Fin.prod_univ_four]
    rw [h0, hpoly h, hexpand h]
    exact hnorm_lt
  have hbase_pos : 0 < ∏ a ∈ univ.erase i, ∏ b ∈ (univ.erase i).erase a, ‖w a - w b‖ := by
    refine prod_pos fun a ha => prod_pos fun b hb => ?_
    rw [norm_pos_iff, sub_ne_zero]
    exact fun heq => (ne_of_mem_erase hb) (hinj heq.symm)
  have hdist_lt : distProd w < distProd w' := by
    have h1 := distProd_update_eq w i (w i)
    rw [Function.update_eq_self] at h1
    have h2 := distProd_update_eq w i (w i + h)
    rw [h1, h2]
    have hnn : 0 ≤ ∏ j ∈ univ.erase i, ‖w i - w j‖ :=
      prod_nonneg fun j _ => norm_nonneg _
    have hsq_lt : (∏ j ∈ univ.erase i, ‖w i - w j‖) ^ 2 <
        (∏ j ∈ univ.erase i, ‖w i + h - w j‖) ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left hsq_lt hbase_pos
  linarith [hwMax w' hw'_diam]

/-! ### Step 3: Bias-variance extreme-point property -/

private lemma norm_sq_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma not_convex_comb_others {w : Fin 5 → ℂ}
    (hw_diam : ∀ i j, ‖w i - w j‖ ≤ 2)
    (hinj : Function.Injective w)
    (hdiam : ∀ i, ∃ j, j ≠ i ∧ ‖w i - w j‖ = 2)
    (i : Fin 5) (α : Fin 5 → ℝ)
    (hα_nn : ∀ k, 0 ≤ α k) (hα_i : α i = 0) (hα_sum : ∑ k : Fin 5, α k = 1)
    (hcomb : ∑ k : Fin 5, (α k : ℂ) * w k = w i) : False := by
  obtain ⟨j, _, hj2⟩ := hdiam i
  have hre_comb : ∑ k : Fin 5, α k * (w k - w j).re = (w i - w j).re := by
    have h1 : ∑ k : Fin 5, (α k : ℂ) * (w k - w j) = w i - w j := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [hcomb]
      have hsumC : (∑ k : Fin 5, (α k : ℂ)) = 1 := by exact_mod_cast hα_sum
      rw [hsumC, one_mul]
    have hre := congrArg Complex.re h1
    simpa [Complex.mul_re] using hre
  have him_comb : ∑ k : Fin 5, α k * (w k - w j).im = (w i - w j).im := by
    have h1 : ∑ k : Fin 5, (α k : ℂ) * (w k - w j) = w i - w j := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [hcomb]
      have hsumC : (∑ k : Fin 5, (α k : ℂ)) = 1 := by exact_mod_cast hα_sum
      rw [hsumC, one_mul]
    have him := congrArg Complex.im h1
    simpa [Complex.mul_im] using him
  have hbv : ∑ k : Fin 5, α k * ‖w k - w i‖ ^ 2 =
      (∑ k : Fin 5, α k * ‖w k - w j‖ ^ 2) - ‖w i - w j‖ ^ 2 := by
    simp_rw [norm_sq_complex]
    have hre_id : ∑ k : Fin 5, α k * (w k - w i).re ^ 2 =
        (∑ k : Fin 5, α k * (w k - w j).re ^ 2) - (w i - w j).re ^ 2 := by
      have hsplit : ∀ k : Fin 5,
          α k * (w k - w i).re ^ 2 =
          α k * (w k - w j).re ^ 2 - 2 * (w i - w j).re * (α k * (w k - w j).re) +
            α k * (w i - w j).re ^ 2 := fun k => by
        have : (w k - w i).re = (w k - w j).re - (w i - w j).re := by simp
        rw [this]; ring
      simp_rw [hsplit, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
      rw [hre_comb, hα_sum]
      ring
    have him_id : ∑ k : Fin 5, α k * (w k - w i).im ^ 2 =
        (∑ k : Fin 5, α k * (w k - w j).im ^ 2) - (w i - w j).im ^ 2 := by
      have hsplit : ∀ k : Fin 5,
          α k * (w k - w i).im ^ 2 =
          α k * (w k - w j).im ^ 2 - 2 * (w i - w j).im * (α k * (w k - w j).im) +
            α k * (w i - w j).im ^ 2 := fun k => by
        have : (w k - w i).im = (w k - w j).im - (w i - w j).im := by simp
        rw [this]; ring
      simp_rw [hsplit, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
      rw [him_comb, hα_sum]
      ring
    simp_rw [mul_add, sum_add_distrib]
    linarith
  have hle0 : ∑ k : Fin 5, α k * ‖w k - w i‖ ^ 2 ≤ 0 := by
    rw [hbv, hj2]
    have hsum_le : ∑ k : Fin 5, α k * ‖w k - w j‖ ^ 2 ≤ ∑ k : Fin 5, α k * 4 := by
      refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hα_nn k)
      nlinarith [hw_diam k j, norm_nonneg (w k - w j)]
    rw [← sum_mul, hα_sum, one_mul] at hsum_le
    linarith
  have hex_pos : ∃ k : Fin 5, 0 < α k := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k : Fin 5, α k ≤ 0 := sum_nonpos fun k _ => hall k
    linarith
  obtain ⟨k0, hk0⟩ := hex_pos
  have hk0_ne : k0 ≠ i := fun h => by rw [h, hα_i] at hk0; linarith
  have hterm_pos : 0 < α k0 * ‖w k0 - w i‖ ^ 2 := by
    have hn : 0 < ‖w k0 - w i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hk0_ne (hinj h))
    positivity
  have hsum_pos : 0 < ∑ k : Fin 5, α k * ‖w k - w i‖ ^ 2 := by
    have hle : α k0 * ‖w k0 - w i‖ ^ 2 ≤ ∑ k : Fin 5, α k * ‖w k - w i‖ ^ 2 :=
      single_le_sum (fun k _ => mul_nonneg (hα_nn k) (sq_nonneg _)) (mem_univ k0)
    linarith
  linarith

/-! ### Step 4: Cyclic ordering around centroid and CCW edge angles -/

private def detC (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma detC_self (u : ℂ) : detC u u = 0 := by simp [detC]; ring

private lemma detC_anticomm (u v : ℂ) : detC v u = -detC u v := by simp [detC]; ring

private lemma detC_sub_left (u v w : ℂ) : detC (u - v) w = detC u w - detC v w := by
  simp [detC]; ring

private lemma detC_sub_right (u v w : ℂ) : detC u (v - w) = detC u v - detC u w := by
  simp [detC]; ring

private lemma detC_add_left (u v w : ℂ) : detC (u + v) w = detC u w + detC v w := by
  simp [detC]; ring

private lemma detC_exp_mul (r1 r2 θ1 θ2 : ℝ) :
    detC ((r1 : ℂ) * Complex.exp (θ1 * Complex.I))
      ((r2 : ℂ) * Complex.exp (θ2 * Complex.I)) =
      r1 * r2 * Real.sin (θ2 - θ1) := by
  simp only [detC, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_sub]
  ring

/-- The lifted edge angles increase, and all five lie within one full turn. This is the end of
`cyclic_ccw_angles`, stated with the facts it uses as hypotheses. As a part of that proof it made
two of the kernels of `lake comparator --paranoid` check the earlier steps many times over. -/
private lemma edge_angles_increasing (z : Fin 5 → ℂ) (θ β : Fin 5 → ℝ) :
    let θL : ℕ → ℝ := fun m => if h : m < 5 then θ ⟨m, h⟩ else θ 0 + 2 * Real.pi
    let α : Fin 5 → ℝ := fun k => θ k + β k
    (∀ m : Fin 5, θL m.val < θL (m.val + 1)) →
    (∀ m : Fin 5, θL (m.val + 1) - θL m.val < Real.pi) →
    (∀ k : Fin 5, 0 < detC (z (k + 1) - z k) (z (k + 2) - z (k + 1))) →
    (∀ k : Fin 5, z (k + 1) - z k ≠ 0) →
    (∀ k : Fin 5, 0 < β k ∧ β k < Real.pi) →
    (∀ k : Fin 5,
      z (k + 1) - z k = (‖z (k + 1) - z k‖ : ℂ) * Complex.exp ((α k : ℂ) * Complex.I)) →
    α 0 < α 1 ∧ α 1 < α 2 ∧ α 2 < α 3 ∧ α 3 < α 4 ∧ α 4 < α 0 + 2 * Real.pi := by
  intro θL α hθL_lt hgap_lt_pi hdet_turn hv_ne hβ_range hα_polar
  have hα_step : ∀ k : Fin 5,
      let α_next := if h : k.val + 1 < 5 then α ⟨k.val + 1, h⟩ else α 0 + 2 * Real.pi
      0 < α_next - α k ∧ α_next - α k < Real.pi := by
    intro k
    dsimp only
    let α_next := if h : k.val + 1 < 5 then α ⟨k.val + 1, h⟩ else α 0 + 2 * Real.pi
    have hsin_pos : 0 < Real.sin (α_next - α k) := by
      have hdet := hdet_turn k
      have hk2 : (k + 1 : Fin 5) + 1 = k + 2 := by fin_cases k <;> decide
      rw [← hk2] at hdet
      rw [hα_polar k, hα_polar (k + 1), detC_exp_mul] at hdet
      have hsin_eq : Real.sin (α (k + 1) - α k) = Real.sin (α_next - α k) := by
        fin_cases k
        · rfl
        · rfl
        · rfl
        · rfl
        · show Real.sin (α 0 - α 4) = Real.sin (α 0 + 2 * Real.pi - α 4)
          have h : α 0 + 2 * Real.pi - α 4 = (α 0 - α 4) + 2 * Real.pi := by ring
          rw [h, Real.sin_add_two_pi]
      rw [hsin_eq] at hdet
      have hn1 : 0 < ‖z (k + 1) - z k‖ := norm_pos_iff.mpr (hv_ne k)
      have hn2 : 0 < ‖z ((k + 1) + 1) - z (k + 1)‖ := norm_pos_iff.mpr (hv_ne (k + 1))
      have hmul_pos : 0 < ‖z (k + 1) - z k‖ * ‖z ((k + 1) + 1) - z (k + 1)‖ := mul_pos hn1 hn2
      exact pos_of_mul_pos_right hdet (le_of_lt hmul_pos)
    have hdiff_eq : α_next - α k = (θL (k.val + 1) - θL k.val) + (β (k + 1) - β k) := by
      fin_cases k <;> simp [α_next, α, θL] <;> ring
    have hlo : -Real.pi < α_next - α k := by
      rw [hdiff_eq]
      linarith [hθL_lt k, (hβ_range (k + 1)).1, (hβ_range k).2]
    have hhi : α_next - α k < 2 * Real.pi := by
      rw [hdiff_eq]
      linarith [hgap_lt_pi k, (hβ_range (k + 1)).2, (hβ_range k).1]
    constructor
    · by_contra hle; push Not at hle
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(α_next - α k))
        (by linarith : -(α_next - α k) ≤ Real.pi)
      rw [Real.sin_neg] at this
      linarith
    · by_contra hge; push Not at hge
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ (α_next - α k) - Real.pi)
        (by linarith : (α_next - α k) - Real.pi ≤ Real.pi)
      rw [Real.sin_sub_pi] at this
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := (hα_step 0).1; simpa using this
  · have := (hα_step 1).1; simpa using this
  · have := (hα_step 2).1; simpa using this
  · have := (hα_step 3).1; simpa using this
  · have := (hα_step 4).1; simpa using this

private lemma cyclic_ccw_angles {w : Fin 5 → ℂ}
    (hw_diam : ∀ i j, ‖w i - w j‖ ≤ 2)
    (hinj : Function.Injective w)
    (hdiam : ∀ i, ∃ j, j ≠ i ∧ ‖w i - w j‖ = 2) :
    ∃ (e : Fin 5 ≃ Fin 5) (α : Fin 5 → ℝ),
      let z := w ∘ e
      (∀ k : Fin 5, z (k + 1) - z k ≠ 0) ∧
      (∀ k : Fin 5, z (k + 1) - z k =
        (‖z (k + 1) - z k‖ : ℂ) * Complex.exp ((α k : ℂ) * Complex.I)) ∧
      α 0 < α 1 ∧ α 1 < α 2 ∧ α 2 < α 3 ∧ α 3 < α 4 ∧ α 4 < α 0 + 2 * Real.pi := by
  let g : ℂ := (∑ i : Fin 5, w i) / 5
  have hg_sum : ∑ i : Fin 5, (w i - g) = 0 := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, g]
    ring
  have hg_ne : ∀ i : Fin 5, w i - g ≠ 0 := by
    intro i hi
    have hwi : w i = g := sub_eq_zero.mp hi
    let α : Fin 5 → ℝ := fun k => if k = i then 0 else 1 / 4
    apply not_convex_comb_others hw_diam hinj hdiam i α
    · intro k; dsimp [α]; split_ifs <;> norm_num
    · simp [α]
    · have : ∑ k : Fin 5, α k = ∑ k ∈ univ.erase i, (1 / 4 : ℝ) := by
        rw [← add_sum_erase univ α (mem_univ i)]
        simp only [α, ite_true, zero_add]
        refine sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := ne_of_mem_erase hk
        simp [hki]
      rw [this, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
      norm_num
    · have h1 : (5 : ℂ) * w i = ∑ k : Fin 5, w k := by
        rw [hwi]; dsimp [g]; ring
      have h2 : ∑ k : Fin 5, (α k : ℂ) * w k = (∑ k ∈ univ.erase i, w k) / 4 := by
        rw [← add_sum_erase univ _ (mem_univ i)]
        simp only [α, ite_true, Complex.ofReal_zero, zero_mul, zero_add]
        rw [sum_div]
        refine sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := ne_of_mem_erase hk
        simp [hki, div_eq_inv_mul]
      rw [h2]
      have h3 : w i + ∑ k ∈ univ.erase i, w k = ∑ k : Fin 5, w k :=
        add_sum_erase univ w (mem_univ i)
      have h4 : ∑ k ∈ univ.erase i, w k = 4 * w i := by
        linear_combination h3 - h1
      rw [h4]
      ring
  have harg_inj : Function.Injective (fun i : Fin 5 => (w i - g).arg) := by
    intro i j hij
    by_contra hne
    have hpolar_i := Complex.norm_mul_exp_arg_mul_I (w i - g)
    have hpolar_j := Complex.norm_mul_exp_arg_mul_I (w j - g)
    have hri : 0 < ‖w i - g‖ := norm_pos_iff.mpr (hg_ne i)
    have hrj : 0 < ‖w j - g‖ := norm_pos_iff.mpr (hg_ne j)
    have hprop : ∀ a b : Fin 5, a ≠ b → (w a - g).arg = (w b - g).arg →
        ‖w a - g‖ ≤ ‖w b - g‖ → False := by
      intro a b hab heq hle
      have hpi := Complex.norm_mul_exp_arg_mul_I (w a - g)
      have hpj := Complex.norm_mul_exp_arg_mul_I (w b - g)
      have hra : 0 < ‖w a - g‖ := norm_pos_iff.mpr (hg_ne a)
      have hrb : 0 < ‖w b - g‖ := norm_pos_iff.mpr (hg_ne b)
      let t : ℝ := ‖w a - g‖ / ‖w b - g‖
      have ht0 : 0 < t := div_pos hra hrb
      have ht1 : t ≤ 1 := (div_le_one hrb).mpr hle
      have hrel : w a - g = (t : ℂ) * (w b - g) := by
        rw [← hpi, ← hpj, heq]
        dsimp [t]
        push_cast
        have hrbC : (‖w b - g‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrb)
        field_simp [hrbC]
      -- w a = t * w b + (1 - t) * g; solve for w a as convex combination of others
      have hdenom : 0 < 4 + t := by linarith
      let α : Fin 5 → ℝ := fun k =>
        if k = a then 0 else if k = b then (1 + 4 * t) / (4 + t) else (1 - t) / (4 + t)
      apply not_convex_comb_others hw_diam hinj hdiam a α
      · intro k
        dsimp [α]
        split_ifs
        · norm_num
        · exact div_nonneg (by linarith) (le_of_lt hdenom)
        · exact div_nonneg (by linarith) (le_of_lt hdenom)
      · simp [α]
      · have hsum : ∑ k : Fin 5, α k =
            (1 + 4 * t) / (4 + t) + 3 * ((1 - t) / (4 + t)) := by
          rw [← add_sum_erase univ α (mem_univ a)]
          simp only [α, ite_true, zero_add]
          have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
          rw [← add_sum_erase (univ.erase a) _ hb_mem]
          simp only [hab.symm, ite_false, ite_true]
          have hrest : ∑ k ∈ (univ.erase a).erase b,
              (if k = a then 0 else if k = b then (1 + 4 * t) / (4 + t)
                else (1 - t) / (4 + t)) =
              ∑ _k ∈ (univ.erase a).erase b, (1 - t) / (4 + t) := by
            refine sum_congr rfl fun k hk => ?_
            have hkb : k ≠ b := ne_of_mem_erase hk
            have hka : k ≠ a := ne_of_mem_erase (mem_of_mem_erase hk)
            simp [hka, hkb]
          rw [hrest, sum_const, card_erase_of_mem hb_mem, card_erase_of_mem (mem_univ a),
            card_univ, Fintype.card_fin]
          norm_num
        rw [hsum]
        field_simp [ne_of_gt hdenom]
        ring
      · have hsum_w : (5 : ℂ) * g = ∑ k : Fin 5, w k := by dsimp [g]; ring
        have hwa : w a = (t : ℂ) * w b + (1 - (t : ℂ)) * g := by
          linear_combination hrel
        have h5 : (5 : ℂ) * w a = 5 * (t : ℂ) * w b + (1 - (t : ℂ)) * ∑ k : Fin 5, w k := by
          rw [← hsum_w]; linear_combination 5 * hwa
        have hsplit : ∑ k : Fin 5, w k =
            w a + w b + ∑ k ∈ (univ.erase a).erase b, w k := by
          rw [← add_sum_erase univ w (mem_univ a)]
          have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
          rw [← add_sum_erase (univ.erase a) w hb_mem]
          ring
        have hcomb_eq : ((4 + t : ℝ) : ℂ) * w a =
            ((1 + 4 * t : ℝ) : ℂ) * w b +
            ((1 - t : ℝ) : ℂ) * ∑ k ∈ (univ.erase a).erase b, w k := by
          push_cast
          linear_combination h5 + (1 - (t : ℂ)) * hsplit
        have hdenC : ((4 : ℂ) + (t : ℂ)) ≠ 0 := by
          have : ((4 + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdenom)
          simpa using this
        rw [← add_sum_erase univ _ (mem_univ a)]
        simp only [α, ite_true, Complex.ofReal_zero, zero_mul, zero_add]
        have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
        rw [← add_sum_erase (univ.erase a) _ hb_mem]
        simp only [hab.symm, ite_false, ite_true]
        have hrest : ∑ k ∈ (univ.erase a).erase b,
            ((if k = a then 0 else if k = b then (1 + 4 * t) / (4 + t)
              else (1 - t) / (4 + t) : ℝ) : ℂ) * w k =
            (((1 - t) / (4 + t) : ℝ) : ℂ) * ∑ k ∈ (univ.erase a).erase b, w k := by
          rw [mul_sum]
          refine sum_congr rfl fun k hk => ?_
          have hkb : k ≠ b := ne_of_mem_erase hk
          have hka : k ≠ a := ne_of_mem_erase (mem_of_mem_erase hk)
          simp [hka, hkb]
        rw [hrest]
        apply mul_left_cancel₀ hdenC
        push_cast at hcomb_eq ⊢
        have hmul : ((4 : ℂ) + (t : ℂ)) *
            (((1 : ℂ) + 4 * (t : ℂ)) / ((4 : ℂ) + (t : ℂ)) * w b +
              ((1 : ℂ) - (t : ℂ)) / ((4 : ℂ) + (t : ℂ)) *
                ∑ k ∈ (univ.erase a).erase b, w k) =
            ((1 : ℂ) + 4 * (t : ℂ)) * w b +
              ((1 : ℂ) - (t : ℂ)) * ∑ k ∈ (univ.erase a).erase b, w k := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hdenC, mul_div_cancel₀ _ hdenC]
        rw [hmul, hcomb_eq]
    rcases le_total ‖w i - g‖ ‖w j - g‖ with hle | hle
    · exact hprop i j hne hij hle
    · exact hprop j i (Ne.symm hne) hij.symm hle
  -- Sort Fin 5 by increasing arg (w i - g)
  let s_img : Finset ℝ := univ.image (fun i : Fin 5 => (w i - g).arg)
  have hcard5 : s_img.card = 5 := by
    rw [card_image_of_injective _ harg_inj, card_univ, Fintype.card_fin]
  let ordIso := s_img.orderIsoOfFin hcard5
  have hmem_img : ∀ k : Fin 5, ∃ i : Fin 5, (w i - g).arg = (ordIso k).1 := fun k =>
    mem_image.mp (ordIso k).2 |> fun ⟨i, _, hi⟩ => ⟨i, hi⟩
  let eFun : Fin 5 → Fin 5 := fun k => Classical.choose (hmem_img k)
  have heFun_arg : ∀ k : Fin 5, (w (eFun k) - g).arg = (ordIso k).1 :=
    fun k => Classical.choose_spec (hmem_img k)
  have heFun_inj : Function.Injective eFun := by
    intro a b hab
    have h1 : (ordIso a).1 = (ordIso b).1 := by rw [← heFun_arg a, ← heFun_arg b, hab]
    exact ordIso.injective (Subtype.ext h1)
  let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective eFun (Finite.injective_iff_bijective.mp heFun_inj)
  let z : Fin 5 → ℂ := w ∘ e
  let θ : Fin 5 → ℝ := fun k => (z k - g).arg
  have hθ_strict : StrictMono θ := by
    intro a b hab
    dsimp [θ, z, e]
    rw [heFun_arg a, heFun_arg b]
    exact ordIso.strictMono hab
  have hθ_bounds : ∀ k : Fin 5, -Real.pi < θ k ∧ θ k ≤ Real.pi :=
    fun k => ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hzg_sum : ∑ k : Fin 5, (z k - g) = 0 := by
    dsimp [z]
    rw [Equiv.sum_comp e (fun i => w i - g)]
    exact hg_sum
  have hzg_ne : ∀ k : Fin 5, z k - g ≠ 0 := fun k => hg_ne (e k)
  have hz_inj : Function.Injective z := hinj.comp e.injective
  -- Lifted angles θL : Fin 6 → ℝ with θL 5 = θL 0 + 2π
  let θL : ℕ → ℝ := fun m => if h : m < 5 then θ ⟨m, h⟩ else θ 0 + 2 * Real.pi
  have hθL_lt : ∀ m : Fin 5, θL m.val < θL (m.val + 1) := by
    intro m
    fin_cases m <;> simp only [θL]
    · exact hθ_strict (by decide)
    · exact hθ_strict (by decide)
    · exact hθ_strict (by decide)
    · exact hθ_strict (by decide)
    · have h0 := (hθ_bounds 0).1
      have h4 := (hθ_bounds 4).2
      dsimp
      linarith
  -- Consecutive angle gaps are strictly less than π
  have hgap_lt_pi : ∀ m : Fin 5, θL (m.val + 1) - θL m.val < Real.pi := by
    intro m
    by_contra hge
    push Not at hge
    -- The open arc (θL m.val, θL (m.val + 1)) contains no θ k (mod 2π).
    -- Since its length is ≥ π, every z k - g lies in the closed half-plane detC ≤ 0.
    have hdet_nonpos : ∀ k : Fin 5,
        detC (Complex.exp ((θL m.val : ℂ) * Complex.I)) (z k - g) ≤ 0 := by
      intro k
      have hpol := Complex.norm_mul_exp_arg_mul_I (z k - g)
      rw [← hpol]
      have h1 : detC ((1 : ℝ) * Complex.exp ((θL m.val : ℂ) * Complex.I))
          ((‖z k - g‖ : ℂ) * Complex.exp (((z k - g).arg : ℂ) * Complex.I)) =
          1 * ‖z k - g‖ * Real.sin ((z k - g).arg - θL m.val) :=
        detC_exp_mul 1 ‖z k - g‖ (θL m.val) (z k - g).arg
      simp only [Complex.ofReal_one, one_mul] at h1
      rw [h1]
      refine mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ?_
      -- Show sin(θ k - θL m.val) ≤ 0 from gap length ≥ π
      have harg_k : (z k - g).arg = θ k := rfl
      rw [harg_k]
      have hcases : (θ k - θL m.val ∈ Set.Icc (-Real.pi) 0) ∨
          (θ k - θL m.val ∈ Set.Icc Real.pi (2 * Real.pi)) := by
        have hm0 : θL m.val = θ m := by simp [θL, m.isLt]
        rw [hm0] at hge ⊢
        rcases le_or_gt k m with hkm | hmk
        · left
          have h1' : θ k ≤ θ m := hθ_strict.monotone hkm
          have h2' : -Real.pi ≤ θ k - θ m := by
            by_cases hm4 : m.val = 4
            · have hm_eq : m = 4 := Fin.ext hm4
              subst hm_eq
              have h0le : θ 0 ≤ θ k := hθ_strict.monotone (Fin.zero_le k)
              have hge' : θ 0 + 2 * Real.pi - θ 4 ≥ Real.pi := by simpa [θL] using hge
              linarith
            · have hmp : m.val + 1 < 5 := by omega
              have hge' : θ ⟨m.val + 1, hmp⟩ - θ m ≥ Real.pi := by simpa [θL, hmp] using hge
              have hlt' : θ ⟨m.val + 1, hmp⟩ ≤ Real.pi := (hθ_bounds _).2
              have hkt : -Real.pi < θ k := (hθ_bounds k).1
              linarith
          exact ⟨h2', sub_nonpos.mpr h1'⟩
        · right
          have hm4 : m.val < 4 := by
            have := m.isLt; have := k.isLt; omega
          have hmp : m.val + 1 < 5 := by omega
          have hge' : θ ⟨m.val + 1, hmp⟩ - θ m ≥ Real.pi := by simpa [θL, hmp] using hge
          have hle_k : θ ⟨m.val + 1, hmp⟩ ≤ θ k :=
            hθ_strict.monotone (Fin.mk_le_mk.mpr (by omega))
          have h1' : Real.pi ≤ θ k - θ m := by linarith
          have h2' : θ k - θ m ≤ 2 * Real.pi := by
            linarith [(hθ_bounds k).2, (hθ_bounds m).1]
          exact ⟨h1', h2'⟩
      rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -(θ k - θL m.val))
          (by linarith : -(θ k - θL m.val) ≤ Real.pi)
        rw [Real.sin_neg] at this
        linarith
      · have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ (θ k - θL m.val) - Real.pi)
          (by linarith : (θ k - θL m.val) - Real.pi ≤ Real.pi)
        rw [Real.sin_sub_pi] at this
        linarith
    -- Sum of detC is 0, so EVERY detC = 0!
    have hsum_det : ∑ k : Fin 5, detC (Complex.exp ((θL m.val : ℂ) * Complex.I)) (z k - g) = 0 := by
      have hlin : ∀ s : Finset (Fin 5),
          ∑ k ∈ s, detC (Complex.exp ((θL m.val : ℂ) * Complex.I)) (z k - g) =
          detC (Complex.exp ((θL m.val : ℂ) * Complex.I)) (∑ k ∈ s, (z k - g)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [detC]
        | insert a s ha ih =>
          rw [sum_insert ha, sum_insert ha, ih]
          simp [detC]; ring
      rw [hlin, hzg_sum]
      simp [detC]
    have hall_zero : ∀ k : Fin 5,
        detC (Complex.exp ((θL m.val : ℂ) * Complex.I)) (z k - g) = 0 := by
      intro k
      have hneg := Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hdet_nonpos j) |>.mp hsum_det
      exact hneg k (mem_univ k)
    -- Then sin(θ k - θ m) = 0 for all k, so every θ k ∈ {θ m, θ m ± π} (at most 2 values!),
    -- impossible for 5 strictly increasing values!
    have hsin0 : ∀ k : Fin 5, Real.sin (θ k - θL m.val) = 0 := by
      intro k
      have hz0 := hall_zero k
      have hpol := Complex.norm_mul_exp_arg_mul_I (z k - g)
      rw [← hpol] at hz0
      have h1 := detC_exp_mul 1 ‖z k - g‖ (θL m.val) (z k - g).arg
      simp only [Complex.ofReal_one, one_mul] at h1
      rw [h1] at hz0
      have hnorm : ‖z k - g‖ ≠ 0 := norm_ne_zero_iff.mpr (hzg_ne k)
      exact (mul_eq_zero.mp hz0).resolve_left hnorm
    -- In (-2π, 2π), sin(x) = 0 implies x ∈ {-π, 0, π}; at most 2 of those lie in (-π, π] + (-θ m)!
    have hval3 : ∀ k : Fin 5, θ k = θ m ∨ θ k = θ m + Real.pi ∨ θ k = θ m - Real.pi := by
      intro k
      have hs := hsin0 k
      have hm0 : θL m.val = θ m := by simp [θL, m.isLt]
      rw [hm0] at hs
      rw [Real.sin_eq_zero_iff] at hs
      obtain ⟨n, hn⟩ := hs
      have hlo : -2 * Real.pi < θ k - θ m := by linarith [(hθ_bounds k).1, (hθ_bounds m).2]
      have hhi : θ k - θ m < 2 * Real.pi := by linarith [(hθ_bounds k).2, (hθ_bounds m).1]
      have hn_lo : (-2 : ℤ) < n := by
        by_contra h; push Not at h
        have : (n : ℝ) ≤ -2 := by exact_mod_cast h
        nlinarith [Real.pi_pos]
      have hn_hi : n < (2 : ℤ) := by
        by_contra h; push Not at h
        have : (2 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith [Real.pi_pos]
      have hn_cases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
      rcases hn_cases with rfl | rfl | rfl
      · right; right; push_cast at hn; linarith
      · left; push_cast at hn; linarith
      · right; left; push_cast at hn; linarith
    -- Only 3 possible values for 5 strictly increasing reals θ 0 < θ 1 < θ 2 < θ 3 < θ 4!
    have h01 := hθ_strict (show (0 : Fin 5) < 1 by decide)
    have h12 := hθ_strict (show (1 : Fin 5) < 2 by decide)
    have h23 := hθ_strict (show (2 : Fin 5) < 3 by decide)
    have h34 := hθ_strict (show (3 : Fin 5) < 4 by decide)
    rcases hval3 0 with h0 | h0 | h0 <;> rcases hval3 1 with h1 | h1 | h1 <;>
      rcases hval3 2 with h2 | h2 | h2 <;> rcases hval3 3 with h3 | h3 | h3 <;>
      linarith [Real.pi_pos]
  -- Consecutive radial vectors satisfy detC(z k - g, z (k+1) - g) > 0
  have hdet_rad : ∀ k : Fin 5, 0 < detC (z k - g) (z (k + 1) - g) := by
    intro k
    have hpk := Complex.norm_mul_exp_arg_mul_I (z k - g)
    have hp1 := Complex.norm_mul_exp_arg_mul_I (z (k + 1) - g)
    rw [← hpk, ← hp1, detC_exp_mul]
    have hgap_pos : 0 < θL (k.val + 1) - θL k.val := sub_pos.mpr (hθL_lt k)
    have hgap_lt : θL (k.val + 1) - θL k.val < Real.pi := hgap_lt_pi k
    have hsin_eq : Real.sin ((z (k + 1) - g).arg - (z k - g).arg) =
        Real.sin (θL (k.val + 1) - θL k.val) := by
      fin_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · show Real.sin (θ 0 - θ 4) = Real.sin (θ 0 + 2 * Real.pi - θ 4)
        have h : θ 0 + 2 * Real.pi - θ 4 = (θ 0 - θ 4) + 2 * Real.pi := by ring
        rw [h, Real.sin_add_two_pi]
    rw [hsin_eq]
    have hsin_pos : 0 < Real.sin (θL (k.val + 1) - θL k.val) :=
      Real.sin_pos_of_pos_of_lt_pi hgap_pos hgap_lt
    have hn1 : 0 < ‖z k - g‖ := norm_pos_iff.mpr (hzg_ne k)
    have hn2 : 0 < ‖z (k + 1) - g‖ := norm_pos_iff.mpr (hzg_ne (k + 1))
    positivity
  -- Strict CCW turns: detC (z (k+1) - z k) (z (k+2) - z (k+1)) > 0
  have hdet_turn : ∀ k : Fin 5, 0 < detC (z (k + 1) - z k) (z (k + 2) - z (k + 1)) := by
    intro k
    set u0 := z k - g
    set u1 := z (k + 1) - g
    set u2 := z (k + 2) - g
    have hident : detC (z (k + 1) - z k) (z (k + 2) - z (k + 1)) =
        detC u0 u1 + detC u1 u2 + detC u2 u0 := by
      have e1 : z (k + 1) - z k = u1 - u0 := by dsimp [u0, u1]; ring
      have e2 : z (k + 2) - z (k + 1) = u2 - u1 := by dsimp [u1, u2]; ring
      rw [e1, e2]
      simp [detC]; ring
    have hd01 : 0 < detC u0 u1 := hdet_rad k
    have hd12 : 0 < detC u1 u2 := by
      have := hdet_rad (k + 1)
      have hk2 : (k + 1 : Fin 5) + 1 = k + 2 := by fin_cases k <;> decide
      rwa [hk2] at this
    by_contra hle
    push Not at hle
    have hd20_neg : detC u2 u0 < 0 := by linarith
    have hd02_pos : 0 < detC u0 u2 := by linarith [detC_anticomm u0 u2]
    -- Cramer's rule: u1 = a * u0 + b * u2 with a > 0, b > 0, a + b ≤ 1
    let a : ℝ := detC u1 u2 / detC u0 u2
    let b : ℝ := detC u0 u1 / detC u0 u2
    have ha_pos : 0 < a := div_pos hd12 hd02_pos
    have hb_pos : 0 < b := div_pos hd01 hd02_pos
    have hab_le : a + b ≤ 1 := by
      dsimp [a, b]
      rw [← add_div, div_le_one hd02_pos]
      linarith [detC_anticomm u0 u2]
    have hcramer : u1 = (a : ℂ) * u0 + (b : ℂ) * u2 := by
      have hne : detC u0 u2 ≠ 0 := ne_of_gt hd02_pos
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        apply mul_right_cancel₀ hne
        dsimp [a, b]
        rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hne, mul_right_comm, div_mul_cancel₀ _ hne]
        simp only [detC]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
        apply mul_right_cancel₀ hne
        dsimp [a, b]
        rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hne, mul_right_comm, div_mul_cancel₀ _ hne]
        simp only [detC]; ring
    -- Express w (e (k+1)) as a convex combination of the other 4 points!
    let c : ℝ := 1 - a - b
    have hc_nn : 0 ≤ c := by linarith
    have hdenom : 0 < 5 - c := by linarith
    have hk_ne1 : e k ≠ e (k + 1) := fun h => by
      have := e.injective h; fin_cases k <;> simp at this
    have hk2_ne1 : e (k + 2) ≠ e (k + 1) := fun h => by
      have := e.injective h; fin_cases k <;> simp at this
    have hk_ne2 : e k ≠ e (k + 2) := fun h => by
      have := e.injective h; fin_cases k <;> simp at this
    let wt : Fin 5 → ℝ := fun j =>
      if j = e (k + 1) then 0
      else if j = e k then (5 * a + c) / (5 - c)
      else if j = e (k + 2) then (5 * b + c) / (5 - c)
      else c / (5 - c)
    apply not_convex_comb_others hw_diam hinj hdiam (e (k + 1)) wt
    · intro j; dsimp [wt]
      split_ifs
      · norm_num
      · exact div_nonneg (by linarith) (le_of_lt hdenom)
      · exact div_nonneg (by linarith) (le_of_lt hdenom)
      · exact div_nonneg hc_nn (le_of_lt hdenom)
    · simp [wt]
    · have hsum_wt : ∑ j : Fin 5, wt j =
          (5 * a + c) / (5 - c) + (5 * b + c) / (5 - c) + 2 * (c / (5 - c)) := by
        rw [← add_sum_erase univ wt (mem_univ (e (k + 1)))]
        simp only [wt, ite_true, zero_add]
        have h1m : e k ∈ univ.erase (e (k + 1)) := mem_erase.mpr ⟨hk_ne1, mem_univ _⟩
        rw [← add_sum_erase _ _ h1m]
        simp only [hk_ne1, ite_false, ite_true]
        have h2m : e (k + 2) ∈ (univ.erase (e (k + 1))).erase (e k) :=
          mem_erase.mpr ⟨hk_ne2.symm, mem_erase.mpr ⟨hk2_ne1, mem_univ _⟩⟩
        rw [← add_sum_erase _ _ h2m]
        simp only [hk2_ne1, hk_ne2.symm, ite_false, ite_true]
        have hrest : ∑ j ∈ ((univ.erase (e (k + 1))).erase (e k)).erase (e (k + 2)),
            (if j = e (k + 1) then 0
             else if j = e k then (5 * a + c) / (5 - c)
             else if j = e (k + 2) then (5 * b + c) / (5 - c)
             else c / (5 - c)) =
            ∑ _j ∈ ((univ.erase (e (k + 1))).erase (e k)).erase (e (k + 2)), c / (5 - c) := by
          refine sum_congr rfl fun j hj => ?_
          have hj3 : j ≠ e (k + 2) := ne_of_mem_erase hj
          have hj2 : j ≠ e k := ne_of_mem_erase (mem_of_mem_erase hj)
          have hj1 : j ≠ e (k + 1) := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hj))
          simp [hj1, hj2, hj3]
        rw [hrest, sum_const, card_erase_of_mem h2m, card_erase_of_mem h1m,
          card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
        norm_num
        ring
      rw [hsum_wt]
      field_simp [ne_of_gt hdenom]
      dsimp [c]; ring
    · have hzw : z (k + 1) = (a : ℂ) * z k + (b : ℂ) * z (k + 2) + (c : ℂ) * g := by
        dsimp [c, u0, u1, u2] at hcramer ⊢
        push_cast
        linear_combination hcramer
      have h5g : (5 : ℂ) * g = ∑ j : Fin 5, w j := by dsimp [g]; ring
      have h5z : (5 : ℂ) * w (e (k + 1)) =
          5 * (a : ℂ) * w (e k) + 5 * (b : ℂ) * w (e (k + 2)) + (c : ℂ) * ∑ j : Fin 5, w j := by
        rw [← h5g]
        change (5 : ℂ) * z (k + 1) =
          5 * (a : ℂ) * z k + 5 * (b : ℂ) * z (k + 2) + (c : ℂ) * (5 * g)
        linear_combination 5 * hzw
      have hsplit : ∑ j : Fin 5, w j =
          w (e (k + 1)) + w (e k) + w (e (k + 2)) +
          ∑ j ∈ ((univ.erase (e (k + 1))).erase (e k)).erase (e (k + 2)), w j := by
        rw [← add_sum_erase univ w (mem_univ (e (k + 1)))]
        have h1m : e k ∈ univ.erase (e (k + 1)) := mem_erase.mpr ⟨hk_ne1, mem_univ _⟩
        rw [← add_sum_erase _ w h1m]
        have h2m : e (k + 2) ∈ (univ.erase (e (k + 1))).erase (e k) :=
          mem_erase.mpr ⟨hk_ne2.symm, mem_erase.mpr ⟨hk2_ne1, mem_univ _⟩⟩
        rw [← add_sum_erase _ w h2m]
        ring
      have hcomb_eq : ((5 - c : ℝ) : ℂ) * w (e (k + 1)) =
          ((5 * a + c : ℝ) : ℂ) * w (e k) + ((5 * b + c : ℝ) : ℂ) * w (e (k + 2)) +
          (c : ℂ) * ∑ j ∈ ((univ.erase (e (k + 1))).erase (e k)).erase (e (k + 2)), w j := by
        push_cast
        linear_combination h5z + (c : ℂ) * hsplit
      have hdenC : ((5 : ℂ) - (c : ℂ)) ≠ 0 := by
        have : ((5 - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdenom)
        simpa using this
      rw [← add_sum_erase univ _ (mem_univ (e (k + 1)))]
      simp only [wt, ite_true, Complex.ofReal_zero, zero_mul, zero_add]
      have h1m : e k ∈ univ.erase (e (k + 1)) := mem_erase.mpr ⟨hk_ne1, mem_univ _⟩
      rw [← add_sum_erase _ _ h1m]
      simp only [hk_ne1, ite_false, ite_true]
      have h2m : e (k + 2) ∈ (univ.erase (e (k + 1))).erase (e k) :=
        mem_erase.mpr ⟨hk_ne2.symm, mem_erase.mpr ⟨hk2_ne1, mem_univ _⟩⟩
      rw [← add_sum_erase _ _ h2m]
      simp only [hk2_ne1, hk_ne2.symm, ite_false, ite_true]
      have hrest : ∑ j ∈ ((univ.erase (e (k + 1))).erase (e k)).erase (e (k + 2)),
          ((if j = e (k + 1) then 0
            else if j = e k then (5 * a + c) / (5 - c)
            else if j = e (k + 2) then (5 * b + c) / (5 - c)
            else c / (5 - c) : ℝ) : ℂ) * w j =
          ((c / (5 - c) : ℝ) : ℂ) *
            ∑ j ∈ ((univ.erase (e (k + 1))).erase (e k)).erase (e (k + 2)), w j := by
        rw [mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hj3 : j ≠ e (k + 2) := ne_of_mem_erase hj
        have hj2 : j ≠ e k := ne_of_mem_erase (mem_of_mem_erase hj)
        have hj1 : j ≠ e (k + 1) := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hj))
        simp [hj1, hj2, hj3]
      rw [hrest]
      apply mul_left_cancel₀ hdenC
      push_cast at hcomb_eq ⊢
      have hmul : ((5 : ℂ) - (c : ℂ)) *
          (((5 * (a : ℂ) + (c : ℂ)) / ((5 : ℂ) - (c : ℂ))) * w (e k) +
            (((5 * (b : ℂ) + (c : ℂ)) / ((5 : ℂ) - (c : ℂ))) * w (e (k + 2)) +
              ((c : ℂ) / ((5 : ℂ) - (c : ℂ))) *
                ∑ j ∈ ((univ.erase (e (k + 1))).erase (e k)).erase (e (k + 2)), w j)) =
          (5 * (a : ℂ) + (c : ℂ)) * w (e k) + (5 * (b : ℂ) + (c : ℂ)) * w (e (k + 2)) +
            (c : ℂ) * ∑ j ∈ ((univ.erase (e (k + 1))).erase (e k)).erase (e (k + 2)), w j := by
        rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          mul_div_cancel₀ _ hdenC, mul_div_cancel₀ _ hdenC, mul_div_cancel₀ _ hdenC]
        ring
      rw [hmul, hcomb_eq]
  -- Define lifted edge angles α k := θ k + β k where β k = arg((z(k+1) - z k) / (z k - g)) ∈ (0, π)
  have hv_ne : ∀ k : Fin 5, z (k + 1) - z k ≠ 0 := fun k h => by
    have := hz_inj (sub_eq_zero.mp h); fin_cases k <;> simp at this
  let q : Fin 5 → ℂ := fun k => (z (k + 1) - z k) / (z k - g)
  have hq_im : ∀ k : Fin 5, 0 < (q k).im := by
    intro k
    dsimp [q]
    rw [Complex.div_im, ← sub_div]
    have hnum : (z (k + 1) - z k).im * (z k - g).re - (z (k + 1) - z k).re * (z k - g).im =
        detC (z k - g) (z (k + 1) - g) := by
      have : z (k + 1) - z k = (z (k + 1) - g) - (z k - g) := by ring
      rw [this]; simp [detC]; ring
    rw [hnum]
    exact div_pos (hdet_rad k) (Complex.normSq_pos.mpr (hzg_ne k))
  let β : Fin 5 → ℝ := fun k => (q k).arg
  have hβ_range : ∀ k : Fin 5, 0 < β k ∧ β k < Real.pi := fun k => by
    have him := hq_im k
    exact ⟨arg_pos_of_im_pos him,
      lt_of_le_of_ne (Complex.arg_le_pi _) fun h => by
        dsimp [β] at h
        have hpol := Complex.norm_mul_exp_arg_mul_I (q k)
        rw [h, Complex.exp_pi_mul_I] at hpol
        have him0 := congrArg Complex.im hpol
        simp at him0
        linarith⟩
  let α : Fin 5 → ℝ := fun k => θ k + β k
  have hα_polar : ∀ k : Fin 5,
      z (k + 1) - z k = (‖z (k + 1) - z k‖ : ℂ) * Complex.exp ((α k : ℂ) * Complex.I) := by
    intro k
    have hmul : z (k + 1) - z k = q k * (z k - g) := by
      dsimp [q]; exact (div_mul_cancel₀ _ (hzg_ne k)).symm
    calc z (k + 1) - z k
        = q k * (z k - g) := hmul
      _ = ((‖q k‖ : ℂ) * Complex.exp ((β k : ℂ) * Complex.I)) *
            ((‖z k - g‖ : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I (q k), Complex.norm_mul_exp_arg_mul_I (z k - g)]
      _ = ((‖q k‖ * ‖z k - g‖ : ℝ) : ℂ) *
            Complex.exp (((θ k + β k : ℝ) : ℂ) * Complex.I) := by
          push_cast; rw [add_mul, Complex.exp_add]; ring
      _ = (‖z (k + 1) - z k‖ : ℂ) * Complex.exp ((α k : ℂ) * Complex.I) := by
          rw [hmul, norm_mul]
  exact ⟨e, α, hv_ne, hα_polar,
    edge_angles_increasing z θ β hθL_lt hgap_lt_pi hdet_turn hv_ne hβ_range hα_polar⟩

/-! ### Step 5: Merged 10-angle summation-by-parts proof of Reinhardt's pentagon bound -/

private noncomputable def mergeTagged :
    List (ℝ × Bool × Fin 5) → List (ℝ × Bool × Fin 5) → List (ℝ × Bool × Fin 5)
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs =>
    if a.1 ≤ b.1 then a :: mergeTagged as (b :: bs)
    else b :: mergeTagged (a :: as) bs

private lemma mergeTagged_length (as bs : List (ℝ × Bool × Fin 5)) :
    (mergeTagged as bs).length = as.length + bs.length := by
  induction as generalizing bs with
  | nil => simp [mergeTagged]
  | cons a as iha =>
    induction bs with
    | nil => simp [mergeTagged]
    | cons b bs ihb =>
      simp only [mergeTagged]
      split_ifs
      · simp [iha]; omega
      · simp [ihb]; omega

private lemma mergeTagged_mem_iff (as bs : List (ℝ × Bool × Fin 5)) (z : ℝ × Bool × Fin 5) :
    z ∈ mergeTagged as bs ↔ z ∈ as ∨ z ∈ bs := by
  induction as generalizing bs with
  | nil => simp [mergeTagged]
  | cons a as iha =>
    induction bs with
    | nil => simp [mergeTagged]
    | cons b bs ihb =>
      simp only [mergeTagged]
      split_ifs
      · simp [iha, or_assoc]
      · simp [ihb, or_left_comm, or_assoc]

private lemma mergeTagged_pairwise (as bs : List (ℝ × Bool × Fin 5))
    (ha : as.Pairwise (fun x y => x.1 ≤ y.1))
    (hb : bs.Pairwise (fun x y => x.1 ≤ y.1)) :
    (mergeTagged as bs).Pairwise (fun x y => x.1 ≤ y.1) := by
  induction as generalizing bs with
  | nil => simpa [mergeTagged] using hb
  | cons a as iha =>
    induction bs with
    | nil => simpa [mergeTagged] using ha
    | cons b bs ihb =>
      simp only [mergeTagged]
      have ha' := List.pairwise_cons.mp ha
      have hb' := List.pairwise_cons.mp hb
      split_ifs with hle
      · rw [List.pairwise_cons]
        refine ⟨?_, iha (b :: bs) ha'.2 hb⟩
        intro y hy
        rcases (mergeTagged_mem_iff as (b :: bs) y).mp hy with hya | hyb
        · exact ha'.1 y hya
        · rcases List.mem_cons.mp hyb with rfl | hyb'
          · exact hle
          · exact le_trans hle (hb'.1 y hyb')
      · push Not at hle
        rw [List.pairwise_cons]
        refine ⟨?_, ihb hb'.2⟩
        intro y hy
        rcases (mergeTagged_mem_iff (a :: as) bs y).mp hy with hya | hyb
        · rcases List.mem_cons.mp hya with rfl | hya'
          · exact le_of_lt hle
          · exact le_trans (le_of_lt hle) (ha'.1 y hya')
        · exact hb'.1 y hyb

private lemma mergeTagged_filter_true (as bs : List (ℝ × Bool × Fin 5))
    (ha : ∀ x ∈ as, x.2.1 = true) (hb : ∀ x ∈ bs, x.2.1 = false) :
    (mergeTagged as bs).filter (fun x => x.2.1) = as := by
  induction as generalizing bs with
  | nil =>
    simp only [mergeTagged]
    exact List.filter_eq_nil_iff.mpr fun x hx => by simp [hb x hx]
  | cons a as iha =>
    induction bs with
    | nil =>
      simp only [mergeTagged]
      exact List.filter_eq_self.mpr fun x hx => by simp [ha x hx]
    | cons b bs ihb =>
      simp only [mergeTagged]
      split_ifs
      · simp only [List.filter_cons, ha a List.mem_cons_self, ite_true]
        congr 1
        exact iha (b :: bs) (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hb
      · simp only [List.filter_cons, hb b List.mem_cons_self]
        exact ihb (fun x hx => hb x (List.mem_cons_of_mem _ hx))

private lemma mergeTagged_filter_false (as bs : List (ℝ × Bool × Fin 5))
    (ha : ∀ x ∈ as, x.2.1 = true) (hb : ∀ x ∈ bs, x.2.1 = false) :
    (mergeTagged as bs).filter (fun x => !x.2.1) = bs := by
  induction as generalizing bs with
  | nil =>
    simp only [mergeTagged]
    exact List.filter_eq_self.mpr fun x hx => by simp [hb x hx]
  | cons a as iha =>
    induction bs with
    | nil =>
      simp only [mergeTagged]
      exact List.filter_eq_nil_iff.mpr fun x hx => by simp [ha x hx]
    | cons b bs ihb =>
      simp only [mergeTagged]
      split_ifs
      · simp only [List.filter_cons, ha a List.mem_cons_self, Bool.not_true]
        exact iha (b :: bs) (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hb
      · simp only [List.filter_cons, hb b List.mem_cons_self, Bool.not_false, ite_true]
        congr 1
        exact ihb (fun x hx => hb x (List.mem_cons_of_mem _ hx))

private lemma mergeTagged_perm (as bs : List (ℝ × Bool × Fin 5)) :
    (mergeTagged as bs).Perm (as ++ bs) := by
  induction as generalizing bs with
  | nil => simp [mergeTagged]
  | cons x xs ihx =>
    induction bs with
    | nil => simp [mergeTagged]
    | cons y ys ihy =>
      simp only [mergeTagged]
      split_ifs
      · exact List.Perm.cons x (ihx (y :: ys))
      · exact (List.Perm.cons y ihy).trans
          (List.perm_middle (l₁ := x :: xs) (l₂ := ys) (a := y)).symm

private lemma norm_exp_sub_exp_eq (φ ψ : ℝ) (h0 : 0 ≤ ψ - φ) (hpi : ψ - φ ≤ Real.pi) :
    ‖Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((ψ : ℂ) * Complex.I)‖ =
      2 * Real.sin ((ψ - φ) / 2) := by
  have hsq : ‖Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((ψ : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin ((ψ - φ) / 2)) ^ 2 := by
    rw [norm_sq_complex]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have hcos_sub := Real.cos_sub ψ φ
    have h1 := Real.sin_sq_add_cos_sq φ
    have h2 := Real.sin_sq_add_cos_sq ψ
    have hhalf : Real.cos (ψ - φ) = 1 - 2 * Real.sin ((ψ - φ) / 2) ^ 2 := by
      have hcos2 : Real.cos (2 * ((ψ - φ) / 2)) = 1 - 2 * Real.sin ((ψ - φ) / 2) ^ 2 := by
        rw [Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq ((ψ - φ) / 2)]
      simpa [show 2 * ((ψ - φ) / 2) = ψ - φ by ring] using hcos2
    nlinarith
  have hrhs_nn : 0 ≤ 2 * Real.sin ((ψ - φ) / 2) := by
    refine mul_nonneg (by norm_num) ?_
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  nlinarith [norm_nonneg (Complex.exp ((φ : ℂ) * Complex.I) - Complex.exp ((ψ : ℂ) * Complex.I))]

private lemma fin5_sum_shift (f : Fin 5 → ℝ) (r : Fin 5) :
    f r + (f (r + 1) + (f (r + 2) + (f (r + 3) + f (r + 4)))) = ∑ k : Fin 5, f k := by
  rw [Fin.sum_univ_five]
  fin_cases r
  · change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _; ring
  · change f 1 + (f 2 + (f 3 + (f 4 + f 0))) = _; ring
  · change f 2 + (f 3 + (f 4 + (f 0 + f 1))) = _; ring
  · change f 3 + (f 4 + (f 0 + (f 1 + f 2))) = _; ring
  · change f 4 + (f 0 + (f 1 + (f 2 + f 3))) = _; ring

private lemma fin5_add_ofNat_succ (r : Fin 5) (k : ℕ) (hk : k < 5) :
    r + Fin.ofNat 5 (k + 1) = (r + Fin.ofNat 5 k) + 1 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    fin_cases r <;> decide

private lemma fin5_ofNat_succ (k : ℕ) (hk : k < 5) :
    Fin.ofNat 5 (k + 1) = Fin.ofNat 5 k + 1 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma fin5_add_zero (r : Fin 5) : r = r + Fin.ofNat 5 0 := by fin_cases r <;> decide
private lemma fin5_add_one (r : Fin 5) : r + 1 = r + Fin.ofNat 5 1 := by fin_cases r <;> decide
private lemma fin5_add_two (r : Fin 5) : r + 2 = r + Fin.ofNat 5 2 := by fin_cases r <;> decide
private lemma fin5_add_three (r : Fin 5) : r + 3 = r + Fin.ofNat 5 3 := by fin_cases r <;> decide
private lemma fin5_add_four (r : Fin 5) : r + 4 = r + Fin.ofNat 5 4 := by fin_cases r <;> decide

private lemma reinhardt_pentagon_perimeter (z : Fin 5 → ℂ) (α : Fin 5 → ℝ)
    (hz_diam : ∀ i j, ‖z i - z j‖ ≤ 2)
    (hpolar : ∀ k : Fin 5, z (k + 1) - z k =
      (‖z (k + 1) - z k‖ : ℂ) * Complex.exp ((α k : ℂ) * Complex.I))
    (h01 : α 0 < α 1) (h12 : α 1 < α 2) (h23 : α 2 < α 3) (h34 : α 3 < α 4)
    (h40 : α 4 < α 0 + 2 * Real.pi) :
    ∑ k : Fin 5, ‖z (k + 1) - z k‖ ≤ 20 * Real.sin (Real.pi / 10) := by
  -- Rotate by -α 0 so α' 0 = 0
  let z' : Fin 5 → ℂ := fun k => Complex.exp ((-(α 0) : ℝ) * Complex.I) * z k
  let α' : Fin 5 → ℝ := fun k => α k - α 0
  have hz'_diam : ∀ i j, ‖z' i - z' j‖ ≤ 2 := fun i j => by
    dsimp [z']
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hz_diam i j
  have hnorm_eq : ∀ k : Fin 5, ‖z' (k + 1) - z' k‖ = ‖z (k + 1) - z k‖ := fun k => by
    dsimp [z']
    rw [← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hpolar' : ∀ k : Fin 5, z' (k + 1) - z' k =
      (‖z' (k + 1) - z' k‖ : ℂ) * Complex.exp ((α' k : ℂ) * Complex.I) := fun k => by
    rw [hnorm_eq k]
    dsimp [z', α']
    conv_lhs => rw [← mul_sub, hpolar k]
    push_cast
    rw [sub_mul, Complex.exp_sub]
    have hsub : -((α 0 : ℂ)) * Complex.I = -((α 0 : ℂ) * Complex.I) := by ring
    rw [hsub, Complex.exp_neg]
    ring
  have hα'0 : α' 0 = 0 := sub_self _
  have hα'01 : α' 0 < α' 1 := by dsimp [α']; linarith
  have hα'12 : α' 1 < α' 2 := by dsimp [α']; linarith
  have hα'23 : α' 2 < α' 3 := by dsimp [α']; linarith
  have hα'34 : α' 3 < α' 4 := by dsimp [α']; linarith
  have hα'4 : α' 4 < 2 * Real.pi := by dsimp [α']; linarith
  -- Antipodal angles β k ∈ [0, 2π)
  let β : Fin 5 → ℝ := fun k => if α' k < Real.pi then α' k + Real.pi else α' k - Real.pi
  have hβ_polar : ∀ k : Fin 5, -(z' (k + 1) - z' k) =
      (‖z' (k + 1) - z' k‖ : ℂ) * Complex.exp ((β k : ℂ) * Complex.I) := fun k => by
    conv_lhs => rw [hpolar' k]
    dsimp [β]
    split_ifs
    · push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    · push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
      ring
  have hβ0 : β 0 = Real.pi := by simp [β, hα'0, Real.pi_pos]
  -- Find the shift r : Fin 5 so that j ↦ β (r + j) is strictly increasing in [0, 2π)
  have hex_shift : ∃ r : Fin 5,
      0 ≤ β r ∧ β r < β (r + 1) ∧ β (r + 1) < β (r + 2) ∧
      β (r + 2) < β (r + 3) ∧ β (r + 3) < β (r + 4) ∧ β (r + 4) < 2 * Real.pi := by
    by_cases c1 : α' 1 < Real.pi
    · by_cases c2 : α' 2 < Real.pi
      · by_cases c3 : α' 3 < Real.pi
        · by_cases c4 : α' 4 < Real.pi
          · refine ⟨0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [β, hα'0, Real.pi_pos, c1, c2, c3, c4] <;> linarith
          · refine ⟨4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              simp [β, hα'0, Real.pi_pos, c1, c2, c3, c4] <;> linarith
        · have c4 : ¬ α' 4 < Real.pi := by linarith
          refine ⟨3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [β, hα'0, Real.pi_pos, c1, c2, c3, c4] <;> linarith
      · have c3 : ¬ α' 3 < Real.pi := by linarith
        have c4 : ¬ α' 4 < Real.pi := by linarith
        refine ⟨2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [β, hα'0, Real.pi_pos, c1, c2, c3, c4] <;> linarith
    · have c2 : ¬ α' 2 < Real.pi := by linarith
      have c3 : ¬ α' 3 < Real.pi := by linarith
      have c4 : ¬ α' 4 < Real.pi := by linarith
      refine ⟨1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [β, hα'0, Real.pi_pos, c1, c2, c3, c4] <;> linarith
  obtain ⟨r, hr0, hr01, hr12, hr23, hr34, hr4⟩ := hex_shift
  let listA : List (ℝ × Bool × Fin 5) :=
    [(α' 0, true, 0), (α' 1, true, 1), (α' 2, true, 2), (α' 3, true, 3), (α' 4, true, 4)]
  let listB : List (ℝ × Bool × Fin 5) :=
    [(β r, false, r), (β (r + 1), false, r + 1), (β (r + 2), false, r + 2),
     (β (r + 3), false, r + 3), (β (r + 4), false, r + 4)]
  have hA_pw : listA.Pairwise (fun x y => x.1 ≤ y.1) := by
    simp [listA]; refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  have hB_pw : listB.Pairwise (fun x y => x.1 ≤ y.1) := by
    simp [listB]; refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> linarith
  let L : List (ℝ × Bool × Fin 5) := mergeTagged listA listB
  have hL_len : L.length = 10 := by
    dsimp [L]; rw [mergeTagged_length]; rfl
  have hL_pw : L.Pairwise (fun x y => x.1 ≤ y.1) := mergeTagged_pairwise listA listB hA_pw hB_pw
  have hL_fT : L.filter (fun x => x.2.1) = listA :=
    mergeTagged_filter_true listA listB (by simp [listA]) (by simp [listB])
  have hL_fF : L.filter (fun x => !x.2.1) = listB :=
    mergeTagged_filter_false listA listB (by simp [listA]) (by simp [listB])
  -- Extract ψ : ℕ → ℝ with ψ 10 = 2π, and walk states (a_m, b_m) : Fin 5 × Fin 5
  let entry (m : Fin 10) : ℝ × Bool × Fin 5 := L[m.val]'(by omega)
  let ψ : ℕ → ℝ := fun m => if h : m < 10 then (entry ⟨m, h⟩).1 else 2 * Real.pi
  have hψ_0 : ψ 0 = 0 := by
    have h0_in : (0, true, (0 : Fin 5)) ∈ L := by
      rw [← hα'0]
      exact (mergeTagged_mem_iff listA listB _).mpr (Or.inl (by simp [listA]))
    have hle : ψ 0 ≤ 0 := by
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem h0_in
      have hp := List.pairwise_iff_getElem.mp hL_pw
      by_cases hiz : i = 0
      · subst hiz; simp [ψ, entry, hi_eq]
      · have h0lt : 0 < i := Nat.pos_of_ne_zero hiz
        have hstep0 := hp 0 i (by omega) hi_lt h0lt
        have hψ0_eq : ψ 0 = L[0].1 := by simp [ψ, entry]
        rw [hψ0_eq]
        simpa [hi_eq] using hstep0
    have hge : 0 ≤ ψ 0 := by
      have hmem : entry ⟨0, by omega⟩ ∈ L := List.getElem_mem (by omega)
      have hψ0_eq : ψ 0 = (entry ⟨0, by omega⟩).1 := by simp [ψ]
      rw [hψ0_eq]
      rcases (mergeTagged_mem_iff listA listB _).mp hmem with hA | hB
      · simp only [listA, List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with h | h | h | h | h <;> rw [h] <;> dsimp <;> linarith
      · simp only [listB, List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with h | h | h | h | h <;> rw [h] <;> dsimp <;> linarith
    linarith
  have hψ_mono : ∀ m : Fin 10, ψ m.val ≤ ψ (m.val + 1) := by
    intro m
    by_cases h9 : m.val + 1 < 10
    · simp only [ψ, m.isLt, h9, dite_true, entry]
      exact List.pairwise_iff_getElem.mp hL_pw m.val (m.val + 1) (by omega) (by omega) (by omega)
    · simp only [ψ, m.isLt, h9, dite_true, dite_false]
      have hmem : entry m ∈ L := List.getElem_mem (by omega)
      rcases (mergeTagged_mem_iff listA listB _).mp hmem with hA | hB
      · simp only [listA, List.mem_cons, List.not_mem_nil, or_false] at hA
        rcases hA with h | h | h | h | h <;> rw [h] <;> dsimp <;> linarith
      · simp only [listB, List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with h | h | h | h | h <;> rw [h] <;> dsimp <;> linarith
  have hpi_in_ψ : ∃ p : Fin 10, ψ p.val = Real.pi := by
    have hmemB : (Real.pi, false, (0 : Fin 5)) ∈ listB := by
      rw [← hβ0]
      fin_cases r <;> simp [listB]
    have hmemL : (Real.pi, false, (0 : Fin 5)) ∈ L :=
      (mergeTagged_mem_iff listA listB _).mpr (Or.inr hmemB)
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hmemL
    have hi10 : i < 10 := by rw [← hL_len]; exact hi_lt
    refine ⟨⟨i, hi10⟩, ?_⟩
    simp [ψ, entry, hi10, hi_eq]
  have hψ_gap_le_pi : ∀ m : Fin 10, ψ (m.val + 1) - ψ m.val ≤ Real.pi := by
    obtain ⟨p, hp⟩ := hpi_in_ψ
    have hmono_all : Monotone (fun k : Fin 11 => ψ k.val) := by
      intro a b hab
      have hnat : ∀ d : ℕ, ∀ x : ℕ, x + d ≤ 10 → ψ x ≤ ψ (x + d) := by
        intro d
        induction d with
        | zero => intro x _; exact le_refl _
        | succ d ih =>
          intro x hx
          exact le_trans (ih x (by omega)) (hψ_mono ⟨x + d, by omega⟩)
      have := hnat (b.val - a.val) a.val (by omega)
      rwa [Nat.add_sub_cancel' hab] at this
    intro m
    by_cases hmp : m.val < p.val
    · have h1 : ψ 0 ≤ ψ m.val := hmono_all (show (0 : Fin 11) ≤ ⟨m.val, by omega⟩ by simp)
      have h2 : ψ (m.val + 1) ≤ ψ p.val :=
        hmono_all (show (⟨m.val + 1, by omega⟩ : Fin 11) ≤ ⟨p.val, by omega⟩ by
          exact Fin.mk_le_mk.mpr (by omega))
      linarith
    · have h1 : ψ p.val ≤ ψ m.val :=
        hmono_all (show (⟨p.val, by omega⟩ : Fin 11) ≤ ⟨m.val, by omega⟩ by
          exact Fin.mk_le_mk.mpr (by omega))
      have h2 : ψ (m.val + 1) ≤ ψ 10 :=
        hmono_all (show (⟨m.val + 1, by omega⟩ : Fin 11) ≤ ⟨10, by omega⟩ by
          exact Fin.mk_le_mk.mpr (by omega))
      have h10 : ψ 10 = 2 * Real.pi := by simp [ψ]
      linarith
  -- Walk state (a_m, b_m) counted by number of true/false items in L.take m
  let countT (m : ℕ) : ℕ := ((L.take m).filter (fun x => x.2.1)).length
  let countF (m : ℕ) : ℕ := ((L.take m).filter (fun x => !x.2.1)).length
  let aSt (m : ℕ) : Fin 5 := Fin.ofNat 5 (countT m)
  let bSt (m : ℕ) : Fin 5 := r + Fin.ofNat 5 (countF m)
  let wSt (m : ℕ) : ℂ := z' (aSt m) - z' (bSt m)
  have hcountT10 : countT 10 = 5 := by
    dsimp [countT]; rw [← hL_len, List.take_length, hL_fT]; rfl
  have hcountF10 : countF 10 = 5 := by
    dsimp [countF]; rw [← hL_len, List.take_length, hL_fF]; rfl
  have hwSt_10 : wSt 10 = wSt 0 := by
    have ha0 : aSt 0 = 0 := by simp [aSt, countT]
    have ha10 : aSt 10 = 0 := by simp [aSt, hcountT10]
    have hb0 : bSt 0 = r := by simp [bSt, countF]
    have hb10 : bSt 10 = r := by simp [bSt, hcountF10]
    simp [wSt, ha0, ha10, hb0, hb10]
  -- Key step identity: wSt (m+1) - wSt m = ‖v_{idx}‖ * exp(i * ψ m)
  have hstep : ∀ m : Fin 10,
      wSt (m.val + 1) - wSt m.val =
        (‖z' ((entry m).2.2 + 1) - z' (entry m).2.2‖ : ℂ) *
          Complex.exp ((ψ m.val : ℂ) * Complex.I) := by
    intro m
    have htake : L.take (m.val + 1) = L.take m.val ++ [entry m] := by
      rw [List.take_add_one]
      simp [entry, hL_len, m.isLt]
    have hpsi_m : ψ m.val = (entry m).1 := by simp [ψ, m.isLt]
    rw [hpsi_m]
    -- Show entry m matches the corresponding element of listA or listB
    cases hflag : (entry m).2.1
    · -- false branch: comes from listB at position countF m
      have hcT : countT (m.val + 1) = countT m.val := by
        dsimp [countT]; rw [htake, List.filter_append]; simp [hflag]
      have hcF : countF (m.val + 1) = countF m.val + 1 := by
        dsimp [countF]; rw [htake, List.filter_append]; simp [hflag]
      have hpref : L.filter (fun x => !x.2.1) =
          (L.take m.val).filter (fun x => !x.2.1) ++
            entry m :: (L.drop (m.val + 1)).filter (fun x => !x.2.1) := by
        have hdecomp : L = L.take m.val ++ entry m :: L.drop (m.val + 1) := by
          have := List.take_append_drop m.val L
          have hdrop : L.drop m.val = entry m :: L.drop (m.val + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [← hdrop]
          exact this.symm
        conv_lhs => rw [hdecomp]
        rw [List.filter_append, List.filter_cons_of_pos (by simp [hflag])]
      have hidx_lt : countF m.val < 5 := by
        have hlen := congrArg List.length hpref
        rw [hL_fF] at hlen
        simp only [List.length_append, List.length_cons] at hlen
        change 5 = countF m.val + _ at hlen
        omega
      have hentry_eq : entry m = listB[countF m.val]'(by simpa [listB] using hidx_lt) := by
        have hget : (L.filter (fun x => !x.2.1))[countF m.val]'(by
            rw [hL_fF]; simpa [listB] using hidx_lt) = entry m := by
          simp_rw [hpref]
          rw [List.getElem_append_right (le_refl _)]
          simp
        simpa [hL_fF] using hget.symm
      have hb_eq : (entry m).2.2 = bSt m.val := by
        rw [hentry_eq]
        dsimp [bSt]
        rcases (show countF m.val = 0 ∨ countF m.val = 1 ∨ countF m.val = 2 ∨
            countF m.val = 3 ∨ countF m.val = 4 by omega) with h | h | h | h | h
        · simp only [h, listB, List.getElem_cons_zero]; exact fin5_add_zero r
        · simp only [h, listB, List.getElem_cons_succ, List.getElem_cons_zero]
          exact fin5_add_one r
        · simp only [h, listB, List.getElem_cons_succ, List.getElem_cons_zero]
          exact fin5_add_two r
        · simp only [h, listB, List.getElem_cons_succ, List.getElem_cons_zero]
          exact fin5_add_three r
        · simp only [h, listB, List.getElem_cons_succ, List.getElem_cons_zero]
          exact fin5_add_four r
      have h1_eq : (entry m).1 = β (entry m).2.2 := by
        rw [hentry_eq]
        rcases (show countF m.val = 0 ∨ countF m.val = 1 ∨ countF m.val = 2 ∨
            countF m.val = 3 ∨ countF m.val = 4 by omega) with h | h | h | h | h <;>
          simp [h, listB]
      rw [h1_eq, ← hβ_polar (entry m).2.2]
      have ha_same : aSt (m.val + 1) = aSt m.val := by dsimp [aSt]; rw [hcT]
      have hb_next : bSt (m.val + 1) = (entry m).2.2 + 1 := by
        rw [hb_eq]; dsimp [bSt]; rw [hcF]
        exact fin5_add_ofNat_succ r (countF m.val) hidx_lt
      dsimp [wSt]
      rw [ha_same, hb_next, ← hb_eq]
      ring
    · -- true branch: comes from listA at position countT m
      have hcT : countT (m.val + 1) = countT m.val + 1 := by
        dsimp [countT]; rw [htake, List.filter_append]; simp [hflag]
      have hcF : countF (m.val + 1) = countF m.val := by
        dsimp [countF]; rw [htake, List.filter_append]; simp [hflag]
      have hpref : L.filter (fun x => x.2.1) =
          (L.take m.val).filter (fun x => x.2.1) ++
            entry m :: (L.drop (m.val + 1)).filter (fun x => x.2.1) := by
        have hdecomp : L = L.take m.val ++ entry m :: L.drop (m.val + 1) := by
          have := List.take_append_drop m.val L
          have hdrop : L.drop m.val = entry m :: L.drop (m.val + 1) :=
            List.drop_eq_getElem_cons (by omega)
          rw [← hdrop]
          exact this.symm
        conv_lhs => rw [hdecomp]
        rw [List.filter_append, List.filter_cons_of_pos (by simp [hflag])]
      have hidx_lt : countT m.val < 5 := by
        have hlen := congrArg List.length hpref
        rw [hL_fT] at hlen
        simp only [List.length_append, List.length_cons] at hlen
        change 5 = countT m.val + _ at hlen
        omega
      have hentry_eq : entry m = listA[countT m.val]'(by simpa [listA] using hidx_lt) := by
        have hget : (L.filter (fun x => x.2.1))[countT m.val]'(by
            rw [hL_fT]; simpa [listA] using hidx_lt) = entry m := by
          simp_rw [hpref]
          rw [List.getElem_append_right (le_refl _)]
          simp
        simpa [hL_fT] using hget.symm
      have ha_eq : (entry m).2.2 = aSt m.val := by
        rw [hentry_eq]
        dsimp [aSt]
        rcases (show countT m.val = 0 ∨ countT m.val = 1 ∨ countT m.val = 2 ∨
            countT m.val = 3 ∨ countT m.val = 4 by omega) with h | h | h | h | h <;>
          (simp only [h, listA, List.getElem_cons_zero, List.getElem_cons_succ]; rfl)
      have h1_eq : (entry m).1 = α' (entry m).2.2 := by
        rw [hentry_eq]
        rcases (show countT m.val = 0 ∨ countT m.val = 1 ∨ countT m.val = 2 ∨
            countT m.val = 3 ∨ countT m.val = 4 by omega) with h | h | h | h | h <;>
          simp [h, listA]
      rw [h1_eq, ← hpolar' (entry m).2.2]
      have hb_same : bSt (m.val + 1) = bSt m.val := by dsimp [bSt]; rw [hcF]
      have ha_next : aSt (m.val + 1) = (entry m).2.2 + 1 := by
        rw [ha_eq]; dsimp [aSt]; rw [hcT]
        exact fin5_ofNat_succ (countT m.val) hidx_lt
      dsimp [wSt]
      rw [hb_same, ha_next, ← ha_eq]
      ring
  -- LHS sum equals 2 * perimeter
  let eVec (m : ℕ) : ℂ := Complex.exp ((ψ m : ℂ) * Complex.I)
  have heVec_10 : eVec 10 = eVec 0 := by
    have h10 : ψ 10 = 2 * Real.pi := by simp [ψ]
    dsimp [eVec]
    rw [h10, hψ_0]
    simp [Complex.exp_two_pi_mul_I]
  have hlhs_term : ∀ m : Fin 10,
      ((wSt (m.val + 1) - wSt m.val) * starRingEnd ℂ (eVec m.val)).re =
        ‖z' ((entry m).2.2 + 1) - z' (entry m).2.2‖ := by
    intro m
    rw [hstep m]
    dsimp [eVec]
    have hconj : starRingEnd ℂ (Complex.exp ((ψ m.val : ℂ) * Complex.I)) =
        Complex.exp (-((ψ m.val : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj]
      simp
    rw [hconj, mul_assoc, ← Complex.exp_add]
    simp
  have hlhs_sum : ∑ m : Fin 10,
      ((wSt (m.val + 1) - wSt m.val) * starRingEnd ℂ (eVec m.val)).re =
      2 * ∑ k : Fin 5, ‖z (k + 1) - z k‖ := by
    simp_rw [hlhs_term, hnorm_eq]
    have hlist_sum : ∑ m : Fin 10, ‖z ((entry m).2.2 + 1) - z (entry m).2.2‖ =
        (L.map (fun x => ‖z (x.2.2 + 1) - z x.2.2‖)).sum := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [hL_len]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getElem_map, entry]
    rw [hlist_sum]
    have hperm : L.Perm (listA ++ listB) := mergeTagged_perm listA listB
    rw [(hperm.map _).sum_eq, List.map_append, List.sum_append]
    have hA_sum : (listA.map (fun x => ‖z (x.2.2 + 1) - z x.2.2‖)).sum =
        ∑ k : Fin 5, ‖z (k + 1) - z k‖ := by
      rw [Fin.sum_univ_five]
      simp only [listA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      ring
    have hB_sum : (listB.map (fun x => ‖z (x.2.2 + 1) - z x.2.2‖)).sum =
        ∑ k : Fin 5, ‖z (k + 1) - z k‖ := by
      simp only [listB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact fin5_sum_shift (fun k => ‖z (k + 1) - z k‖) r
    rw [hA_sum, hB_sum]
    ring
  -- Summation by parts
  have hsbp : ∑ m : Fin 10,
      ((wSt (m.val + 1) - wSt m.val) * starRingEnd ℂ (eVec m.val)).re =
      ∑ m : Fin 10, (wSt (m.val + 1) * starRingEnd ℂ (eVec m.val - eVec (m.val + 1))).re := by
    have h1 : ∀ m : Fin 10,
        ((wSt (m.val + 1) - wSt m.val) * starRingEnd ℂ (eVec m.val)).re =
        (wSt (m.val + 1) * starRingEnd ℂ (eVec m.val)).re -
          (wSt m.val * starRingEnd ℂ (eVec m.val)).re := fun m => by
      rw [sub_mul, Complex.sub_re]
    have h2 : ∀ m : Fin 10,
        (wSt (m.val + 1) * starRingEnd ℂ (eVec m.val - eVec (m.val + 1))).re =
        (wSt (m.val + 1) * starRingEnd ℂ (eVec m.val)).re -
          (wSt (m.val + 1) * starRingEnd ℂ (eVec (m.val + 1))).re := fun m => by
      rw [map_sub, mul_sub, Complex.sub_re]
    have hshift : ∑ m : Fin 10, (wSt m.val * starRingEnd ℂ (eVec m.val)).re =
        ∑ m : Fin 10, (wSt (m.val + 1) * starRingEnd ℂ (eVec (m.val + 1))).re :=
      sum_shift_eq 10 (fun k => (wSt k * starRingEnd ℂ (eVec k)).re) (by rw [hwSt_10, heVec_10])
    simp_rw [h1, h2, sum_sub_distrib]
    rw [hshift]
  -- Bound each term by 4 * sin ((ψ (m+1) - ψ m) / 2)
  have hterm_le : ∀ m : Fin 10,
      (wSt (m.val + 1) * starRingEnd ℂ (eVec m.val - eVec (m.val + 1))).re ≤
        4 * Real.sin ((ψ (m.val + 1) - ψ m.val) / 2) := by
    intro m
    calc (wSt (m.val + 1) * starRingEnd ℂ (eVec m.val - eVec (m.val + 1))).re
        ≤ ‖wSt (m.val + 1) * starRingEnd ℂ (eVec m.val - eVec (m.val + 1))‖ :=
          Complex.re_le_norm _
      _ = ‖wSt (m.val + 1)‖ * ‖eVec m.val - eVec (m.val + 1)‖ := by
          rw [norm_mul, Complex.norm_conj]
      _ ≤ 2 * (2 * Real.sin ((ψ (m.val + 1) - ψ m.val) / 2)) := by
          rw [norm_exp_sub_exp_eq (ψ m.val) (ψ (m.val + 1))
            (sub_nonneg.mpr (hψ_mono m)) (hψ_gap_le_pi m)]
          refine mul_le_mul_of_nonneg_right (hz'_diam _ _) ?_
          refine mul_nonneg (by norm_num) ?_
          exact Real.sin_nonneg_of_nonneg_of_le_pi
            (div_nonneg (sub_nonneg.mpr (hψ_mono m)) (by norm_num))
            (by linarith [hψ_gap_le_pi m])
      _ = 4 * Real.sin ((ψ (m.val + 1) - ψ m.val) / 2) := by ring
  -- Apply Jensen via tangent line at π/10
  have hjensen : ∑ m : Fin 10, Real.sin ((ψ (m.val + 1) - ψ m.val) / 2) ≤
      10 * Real.sin (Real.pi / 10) := by
    have ha0 : (0 : ℝ) ≤ Real.pi / 10 := by positivity
    have ha1 : Real.pi / 10 ≤ Real.pi := by linarith [Real.pi_pos]
    calc ∑ m : Fin 10, Real.sin ((ψ (m.val + 1) - ψ m.val) / 2)
        ≤ ∑ m : Fin 10, (Real.sin (Real.pi / 10) +
            Real.cos (Real.pi / 10) * ((ψ (m.val + 1) - ψ m.val) / 2 - Real.pi / 10)) :=
          sum_le_sum fun m _ => sin_tangent_bound ha0 ha1
            (div_nonneg (sub_nonneg.mpr (hψ_mono m)) (by norm_num))
            (by linarith [hψ_gap_le_pi m])
      _ = 10 * Real.sin (Real.pi / 10) +
            Real.cos (Real.pi / 10) *
              ((∑ m : Fin 10, (ψ (m.val + 1) - ψ m.val)) / 2 - Real.pi) := by
          rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_div]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ = 10 * Real.sin (Real.pi / 10) := by
          have htele : ∑ m : Fin 10, (ψ (m.val + 1) - ψ m.val) = ψ 10 - ψ 0 :=
            sum_telescope 10 ψ
          have h10 : ψ 10 = 2 * Real.pi := by simp [ψ]
          rw [htele, h10, hψ_0]
          ring
  have hcomb : 2 * ∑ k : Fin 5, ‖z (k + 1) - z k‖ ≤ 40 * Real.sin (Real.pi / 10) := by
    calc 2 * ∑ k : Fin 5, ‖z (k + 1) - z k‖
        = ∑ m : Fin 10, (wSt (m.val + 1) * starRingEnd ℂ (eVec m.val - eVec (m.val + 1))).re := by
          rw [← hlhs_sum, hsbp]
      _ ≤ ∑ m : Fin 10, 4 * Real.sin ((ψ (m.val + 1) - ψ m.val) / 2) :=
          sum_le_sum fun m _ => hterm_le m
      _ = 4 * ∑ m : Fin 10, Real.sin ((ψ (m.val + 1) - ψ m.val) / 2) := (mul_sum _ _ _).symm
      _ ≤ 4 * (10 * Real.sin (Real.pi / 10)) := by linarith
      _ = 40 * Real.sin (Real.pi / 10) := by ring
  linarith

/-! ### Step 6: Combine side product, diagonal product, and AM-GM for `n = 5` -/

private lemma distProd_fin5_factor (z : Fin 5 → ℂ) :
    distProd z = ((∏ k : Fin 5, ‖z (k + 1) - z k‖) *
      (∏ k : Fin 5, ‖z (k + 2) - z k‖)) ^ 2 := by
  unfold distProd
  have hrow : ∀ i : Fin 5, ∏ j ∈ univ.erase i, ‖z i - z j‖ =
      ‖z i - z (i + 1)‖ * ‖z i - z (i + 2)‖ * ‖z i - z (i + 3)‖ * ‖z i - z (i + 4)‖ := by
    intro i
    have hset : univ.erase i = ({i + 1, i + 2, i + 3, i + 4} : Finset (Fin 5)) := by
      fin_cases i <;> decide
    rw [hset]
    have h12 : i + 1 ∉ ({i + 2, i + 3, i + 4} : Finset (Fin 5)) := by fin_cases i <;> decide
    have h23 : i + 2 ∉ ({i + 3, i + 4} : Finset (Fin 5)) := by fin_cases i <;> decide
    have h34 : i + 3 ∉ ({i + 4} : Finset (Fin 5)) := by fin_cases i <;> decide
    rw [prod_insert h12, prod_insert h23, prod_insert h34, prod_singleton]
    ring
  simp_rw [hrow, Fin.prod_univ_five]
  have hs01 : ‖z 0 - z 1‖ = ‖z 1 - z 0‖ := norm_sub_rev _ _
  have hs12 : ‖z 1 - z 2‖ = ‖z 2 - z 1‖ := norm_sub_rev _ _
  have hs23 : ‖z 2 - z 3‖ = ‖z 3 - z 2‖ := norm_sub_rev _ _
  have hs34 : ‖z 3 - z 4‖ = ‖z 4 - z 3‖ := norm_sub_rev _ _
  have hs40 : ‖z 4 - z 0‖ = ‖z 0 - z 4‖ := norm_sub_rev _ _
  have hd02 : ‖z 0 - z 2‖ = ‖z 2 - z 0‖ := norm_sub_rev _ _
  have hd13 : ‖z 1 - z 3‖ = ‖z 3 - z 1‖ := norm_sub_rev _ _
  have hd24 : ‖z 2 - z 4‖ = ‖z 4 - z 2‖ := norm_sub_rev _ _
  have hd30 : ‖z 3 - z 0‖ = ‖z 0 - z 3‖ := norm_sub_rev _ _
  have hd41 : ‖z 4 - z 1‖ = ‖z 1 - z 4‖ := norm_sub_rev _ _
  change (‖z 0 - z 1‖ * ‖z 0 - z 2‖ * ‖z 0 - z 3‖ * ‖z 0 - z 4‖) *
    (‖z 1 - z 2‖ * ‖z 1 - z 3‖ * ‖z 1 - z 4‖ * ‖z 1 - z 0‖) *
    (‖z 2 - z 3‖ * ‖z 2 - z 4‖ * ‖z 2 - z 0‖ * ‖z 2 - z 1‖) *
    (‖z 3 - z 4‖ * ‖z 3 - z 0‖ * ‖z 3 - z 1‖ * ‖z 3 - z 2‖) *
    (‖z 4 - z 0‖ * ‖z 4 - z 1‖ * ‖z 4 - z 2‖ * ‖z 4 - z 3‖) =
    ((‖z 1 - z 0‖ * ‖z 2 - z 1‖ * ‖z 3 - z 2‖ * ‖z 4 - z 3‖ * ‖z 0 - z 4‖) *
    (‖z 2 - z 0‖ * ‖z 3 - z 1‖ * ‖z 4 - z 2‖ * ‖z 0 - z 3‖ * ‖z 1 - z 4‖)) ^ 2
  rw [hs01, hs12, hs23, hs34, hs40, hd02, hd13, hd24, hd30, hd41]
  ring

private lemma boundAt_five : BoundAt 5 := by
  obtain ⟨w, _, hw_diam, hwMax⟩ := exists_maximizer
  have hpos := maximizer_pos hwMax
  have hinj := maximizer_injective hpos
  have hdiam := maximizer_has_diameter hw_diam hwMax
  obtain ⟨e, α, _, hpolar, h01, h12, h23, h34, h40⟩ :=
    cyclic_ccw_angles hw_diam hinj hdiam
  let z : Fin 5 → ℂ := w ∘ e
  have hz_diam : ∀ i j, ‖z i - z j‖ ≤ 2 := fun i j => hw_diam (e i) (e j)
  have hperim : ∑ k : Fin 5, ‖z (k + 1) - z k‖ ≤ 5 * (Real.sqrt 5 - 1) := by
    have h1 := reinhardt_pentagon_perimeter z α hz_diam hpolar h01 h12 h23 h34 h40
    rw [sin_pi_div_ten] at h1
    linarith
  have hside_prod : ∏ k : Fin 5, ‖z (k + 1) - z k‖ ≤ (Real.sqrt 5 - 1) ^ 5 := by
    have ham := am_gm_fin5 (fun k => ‖z (k + 1) - z k‖) (fun _ => norm_nonneg _)
    have havg : (∑ k : Fin 5, ‖z (k + 1) - z k‖) / 5 ≤ Real.sqrt 5 - 1 := by linarith
    have havg_nn : 0 ≤ (∑ k : Fin 5, ‖z (k + 1) - z k‖) / 5 :=
      div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (by norm_num)
    exact le_trans ham (pow_le_pow_left₀ havg_nn havg 5)
  have hdiag_prod : ∏ k : Fin 5, ‖z (k + 2) - z k‖ ≤ (2 : ℝ) ^ 5 := by
    calc ∏ k : Fin 5, ‖z (k + 2) - z k‖
        ≤ ∏ _k : Fin 5, (2 : ℝ) :=
          prod_le_prod_nn _ _ _ (fun _ _ => norm_nonneg _) (fun k _ => hz_diam (k + 2) k)
      _ = (2 : ℝ) ^ 5 := by simp
  have hs_nn : 0 ≤ ∏ k : Fin 5, ‖z (k + 1) - z k‖ := prod_nonneg fun _ _ => norm_nonneg _
  have hd_nn : 0 ≤ ∏ k : Fin 5, ‖z (k + 2) - z k‖ := prod_nonneg fun _ _ => norm_nonneg _
  have hsqrt5_ge : (1 : ℝ) ≤ Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hprod_le : (∏ k : Fin 5, ‖z (k + 1) - z k‖) * (∏ k : Fin 5, ‖z (k + 2) - z k‖) ≤
      (2 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 5 := by
    calc (∏ k : Fin 5, ‖z (k + 1) - z k‖) * (∏ k : Fin 5, ‖z (k + 2) - z k‖)
        ≤ (Real.sqrt 5 - 1) ^ 5 * (2 : ℝ) ^ 5 :=
          mul_le_mul hside_prod hdiag_prod hd_nn (pow_nonneg (by linarith) 5)
      _ = (2 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 5 := mul_comm _ _
  have hw_le : distProd w ≤ regularValue 5 := by
    rw [← distProd_reindex w e, distProd_fin5_factor z, regularValue_five]
    have hsq : ((∏ k : Fin 5, ‖z (k + 1) - z k‖) * (∏ k : Fin 5, ‖z (k + 2) - z k‖)) ^ 2 ≤
        ((2 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 5) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hs_nn hd_nn) hprod_le 2
    linarith [show ((2 : ℝ) ^ 5 * (Real.sqrt 5 - 1) ^ 5) ^ 2 =
      (2 : ℝ) ^ 10 * (Real.sqrt 5 - 1) ^ 10 by ring]
  intro z0 hz0
  exact le_trans (hwMax z0 hz0) hw_le

end MathAnAn0029SmallOdd

theorem BR.solution : Boundless.Problems.Curated.OddPolygonDistanceProduct.SmallOdd :=
  ⟨MathAnAn0029SmallOdd.boundAt_three, MathAnAn0029SmallOdd.boundAt_five⟩
