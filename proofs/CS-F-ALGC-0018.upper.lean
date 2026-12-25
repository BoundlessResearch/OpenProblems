import Boundless.Problems.Reserve.TensorTypeTwo

namespace CS_F_ALGC_0018

open MeasureTheory ProbabilityTheory Boundless.Problems.Reserve.TensorTypeTwo
open scoped BigOperators Pointwise

def Bp (d : ℕ) (p : ℝ) : Set (Fin d → ℝ) :=
  {x | (∑ j : Fin d, |x j| ^ p) ≤ 1}

noncomputable def pDist {d : ℕ} (p : ℝ) (x y : Fin d → ℝ) : ℝ :=
  (∑ j : Fin d, |x j - y j| ^ p) ^ (1 / p)

def mlin {d r : ℕ} (T : Tensor d r) (u : Fin r → Fin d → ℝ) : ℝ :=
  ∑ a : Fin r → Fin d, T a * ∏ j : Fin r, u j (a j)

def DiagFree {d r : ℕ} (T : Tensor d r) : Prop :=
  ∀ a : Fin r → Fin d, ¬ Function.Injective a → T a = 0

def rSign (b : Bool) : ℝ :=
  if b then 1 else -1

lemma rSign_abs (b : Bool) : |rSign b| = 1 := by
  cases b <;> simp [rSign]

lemma rSign_sq (b : Bool) : rSign b ^ 2 = 1 := by
  cases b <;> simp [rSign]

lemma rSign_mul_self (b : Bool) : rSign b * rSign b = 1 := by
  cases b <;> simp [rSign]

lemma diag_eq_mlin {d r : ℕ} (T : Tensor d r) (x : Fin d → ℝ) :
    diag T x = mlin T (fun _ => x) := rfl

lemma diag_zero {d r : ℕ} (hr : 0 < r) (T : Tensor d r) : diag T 0 = 0 := by
  unfold diag
  apply Finset.sum_eq_zero
  intro a _
  have h0 : (⟨0, hr⟩ : Fin r) ∈ Finset.univ := Finset.mem_univ _
  have hp : (∏ j : Fin r, (0 : Fin d → ℝ) (a j)) = 0 :=
    Finset.prod_eq_zero h0 rfl
  rw [hp, mul_zero]

lemma diag_smul {d r : ℕ} (T : Tensor d r) (c : ℝ) (x : Fin d → ℝ) :
    diag T (c • x) = c ^ r * diag T x := by
  unfold diag
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

lemma diag_tensor_smul {d r : ℕ} (c : ℝ) (T : Tensor d r) (x : Fin d → ℝ) :
    diag (fun a => c * T a) x = c * diag T x := by
  unfold diag
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma diag_tensor_sum {d r n : ℕ} (g : Fin n → ℝ) (T : Fin n → Tensor d r)
    (x : Fin d → ℝ) :
    diag (fun a => ∑ i : Fin n, g i * T i a) x = ∑ i : Fin n, g i * diag (T i) x := by
  unfold diag
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma zero_mem_Bp {d : ℕ} {p : ℝ} (hp : 0 < p) : (0 : Fin d → ℝ) ∈ Bp d p := by
  simp [Bp, Real.zero_rpow hp.ne']

lemma neg_mem_Bp {d : ℕ} {p : ℝ} {x : Fin d → ℝ} (hx : x ∈ Bp d p) : (-x) ∈ Bp d p := by
  simpa [Bp] using hx

lemma abs_le_one_of_mem_Bp {d : ℕ} {p : ℝ} (hp : 0 < p) {x : Fin d → ℝ}
    (hx : x ∈ Bp d p) (j : Fin d) : |x j| ≤ 1 := by
  have h1 : |x j| ^ p ≤ 1 := by
    calc |x j| ^ p
        ≤ ∑ k : Fin d, |x k| ^ p :=
          Finset.single_le_sum (fun k _ => Real.rpow_nonneg (abs_nonneg _) _)
            (Finset.mem_univ j)
      _ ≤ 1 := hx
  by_contra h
  push Not at h
  have h2 : (1 : ℝ) < |x j| ^ p := Real.one_lt_rpow h hp
  linarith

lemma mem_Bp_of_le_exp {d : ℕ} {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (h12 : p₁ ≤ p₂)
    {x : Fin d → ℝ} (hx : x ∈ Bp d p₁) : x ∈ Bp d p₂ := by
  change (∑ j : Fin d, |x j| ^ p₂) ≤ 1
  calc ∑ j : Fin d, |x j| ^ p₂
      ≤ ∑ j : Fin d, |x j| ^ p₁ := by
        apply Finset.sum_le_sum
        intro j _
        exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
          (abs_le_one_of_mem_Bp hp₁ hx j) hp₁.le h12
    _ ≤ 1 := hx

lemma injNorm_set_nonempty {d r : ℕ} {p : ℝ} (hp : 0 < p) (T : Tensor d r) :
    {y : ℝ | ∃ x : Fin d → ℝ, (∑ j, |x j| ^ p) ≤ 1 ∧ y = |diag T x|}.Nonempty :=
  ⟨|diag T 0|, 0, zero_mem_Bp hp, rfl⟩

lemma injNorm_set_bddAbove {d r : ℕ} {p : ℝ} (hp : 0 < p) (T : Tensor d r) :
    BddAbove {y : ℝ | ∃ x : Fin d → ℝ, (∑ j, |x j| ^ p) ≤ 1 ∧ y = |diag T x|} := by
  refine ⟨∑ a : Fin r → Fin d, |T a|, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  unfold diag
  calc |∑ a : Fin r → Fin d, T a * ∏ j : Fin r, x (a j)|
      ≤ ∑ a : Fin r → Fin d, |T a * ∏ j : Fin r, x (a j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin r → Fin d, |T a| := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul, Finset.abs_prod]
        have hprod : (∏ j : Fin r, |x (a j)|) ≤ 1 :=
          (Finset.prod_induction (fun j => |x (a j)|) (fun y : ℝ => 0 ≤ y ∧ y ≤ 1)
            (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1,
              (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans (by norm_num)⟩)
            ⟨zero_le_one, le_rfl⟩
            (fun j _ => ⟨abs_nonneg _, abs_le_one_of_mem_Bp hp hx (a j)⟩)).2
        nlinarith [abs_nonneg (T a)]

lemma abs_diag_le_injNorm {d r : ℕ} {p : ℝ} (hp : 0 < p) (T : Tensor d r)
    {x : Fin d → ℝ} (hx : x ∈ Bp d p) : |diag T x| ≤ injNorm p T :=
  le_csSup (injNorm_set_bddAbove hp T) ⟨x, hx, rfl⟩

lemma injNorm_nonneg {d r : ℕ} {p : ℝ} (hp : 0 < p) (T : Tensor d r) :
    0 ≤ injNorm p T :=
  (abs_nonneg (diag T 0)).trans (abs_diag_le_injNorm hp T (zero_mem_Bp hp))

lemma injNorm_le_of_forall {d r : ℕ} {p : ℝ} (hp : 0 < p) (T : Tensor d r) {B : ℝ}
    (hB : ∀ x ∈ Bp d p, |diag T x| ≤ B) : injNorm p T ≤ B := by
  apply csSup_le (injNorm_set_nonempty hp T)
  rintro y ⟨x, hx, rfl⟩
  exact hB x hx

lemma injNorm_smul {d r : ℕ} {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) (T : Tensor d r) :
    injNorm p (fun a => c * T a) = c * injNorm p T := by
  apply le_antisymm
  · apply injNorm_le_of_forall hp
    intro x hx
    rw [diag_tensor_smul, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_diag_le_injNorm hp T hx) hc
  · by_cases hc0 : c = 0
    · subst hc0
      simpa using injNorm_nonneg hp (fun _ => (0 : ℝ))
    · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀' hcp]
      apply injNorm_le_of_forall hp
      intro x hx
      rw [le_div_iff₀' hcp]
      have h1 := abs_diag_le_injNorm hp (fun a => c * T a) hx
      rwa [diag_tensor_smul, abs_mul, abs_of_nonneg hc] at h1

lemma pDist_nonneg {d : ℕ} {p : ℝ} (x y : Fin d → ℝ) : 0 ≤ pDist p x y :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma pDist_self {d : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin d → ℝ) : pDist p x x = 0 := by
  simp [pDist, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

lemma pDist_symm {d : ℕ} (p : ℝ) (x y : Fin d → ℝ) : pDist p x y = pDist p y x := by
  unfold pDist
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [abs_sub_comm]

lemma pDist_triangle {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y z : Fin d → ℝ) :
    pDist p x z ≤ pDist p x y + pDist p y z := by
  have hp0 : 0 < p := by linarith
  have h1 : (∑ j : Fin d, |x j - z j| ^ p) ^ (1 / p) ≤
      (∑ j : Fin d, (|x j - y j| + |y j - z j|) ^ p) ^ (1 / p) := by
    apply Real.rpow_le_rpow
    · exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    · apply Finset.sum_le_sum
      intro j _
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le (x j) (y j) (z j)) hp0.le
    · positivity
  have h2 := Real.Lp_add_le_of_nonneg (s := Finset.univ)
    (f := fun j => |x j - y j|) (g := fun j => |y j - z j|) hp
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
  exact h1.trans h2

lemma pDist_zero_right_le_one {d : ℕ} {p : ℝ} (hp : 0 < p) {x : Fin d → ℝ} :
    x ∈ Bp d p ↔ pDist p x 0 ≤ 1 := by
  constructor
  · intro hx
    unfold pDist
    have hsum : (∑ j : Fin d, |x j - 0| ^ p) ≤ 1 := by simpa [Bp] using hx
    calc (∑ j : Fin d, |x j - 0| ^ p) ^ (1 / p)
        ≤ 1 ^ (1 / p) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hsum (by positivity)
      _ = 1 := Real.one_rpow _
  · intro hx
    change (∑ j : Fin d, |x j| ^ p) ≤ 1
    have hsum : 0 ≤ ∑ j : Fin d, |x j| ^ p :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    have h1 : ((∑ j : Fin d, |x j| ^ p) ^ (1 / p)) ^ p ≤ 1 ^ p :=
      Real.rpow_le_rpow (Real.rpow_nonneg hsum _) (by simpa [pDist] using hx) hp.le
    rw [← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one, Real.one_rpow] at h1
    exact h1

lemma pDist_smul_le {d : ℕ} {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) (x y : Fin d → ℝ) :
    pDist p (c • x) (c • y) = c * pDist p x y := by
  unfold pDist
  have h1 : (∑ j : Fin d, |c * x j - c * y j| ^ p) =
      c ^ p * ∑ j : Fin d, |x j - y j| ^ p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [h1, Real.mul_rpow (Real.rpow_nonneg hc _)
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

lemma sum_rSign_prod_indicator {r : ℕ} (f : Fin r → Fin r) :
    ∑ ε : Fin r → Bool, (∏ j : Fin r, rSign (ε j)) * ∏ l : Fin r, rSign (ε (f l)) =
      if Function.Bijective f then (2 : ℝ) ^ r else 0 := by
  have hrew : ∀ ε : Fin r → Bool,
      (∏ j : Fin r, rSign (ε j)) * ∏ l : Fin r, rSign (ε (f l)) =
        ∏ j : Fin r, rSign (ε j) ^ (1 + (Finset.univ.filter fun l : Fin r => f l = j).card) := by
    intro ε
    have hfib : (∏ l : Fin r, rSign (ε (f l))) =
        ∏ j : Fin r, ∏ l ∈ Finset.univ.filter (fun l : Fin r => f l = j), rSign (ε (f l)) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)]
      intro _ _; exact Finset.mem_univ _
    rw [hfib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hcon : (∏ l ∈ Finset.univ.filter (fun l : Fin r => f l = j), rSign (ε (f l))) =
        rSign (ε j) ^ (Finset.univ.filter (fun l : Fin r => f l = j)).card := by
      calc ∏ l ∈ Finset.univ.filter (fun l : Fin r => f l = j), rSign (ε (f l))
          = ∏ _l ∈ Finset.univ.filter (fun l : Fin r => f l = j), rSign (ε j) := by
            apply Finset.prod_congr rfl
            intro l hl
            rw [(Finset.mem_filter.mp hl).2]
        _ = rSign (ε j) ^ (Finset.univ.filter (fun l : Fin r => f l = j)).card :=
            Finset.prod_const _
    rw [hcon, pow_add, pow_one]
  simp_rw [hrew]
  rw [← Fintype.prod_sum
    (fun (j : Fin r) (b : Bool) =>
      rSign b ^ (1 + (Finset.univ.filter fun l : Fin r => f l = j).card))]
  split_ifs with hf
  · have hcard : ∀ j : Fin r, (Finset.univ.filter fun l : Fin r => f l = j).card = 1 := by
      intro j
      obtain ⟨l0, hl0⟩ := hf.2 j
      rw [Finset.card_eq_one]
      refine ⟨l0, ?_⟩
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hf.1 (h.trans hl0.symm), fun h => h ▸ hl0⟩
    calc ∏ j : Fin r, ∑ b : Bool, rSign b ^ (1 + (Finset.univ.filter fun l => f l = j).card)
        = ∏ _j : Fin r, (2 : ℝ) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [hcard j]
          simp [rSign]
      _ = (2 : ℝ) ^ r := by simp
  · have hnsurj : ¬ Function.Surjective f :=
      fun hs => hf ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    rw [Function.Surjective] at hnsurj
    push Not at hnsurj
    obtain ⟨j0, hj0⟩ := hnsurj
    apply Finset.prod_eq_zero (Finset.mem_univ j0)
    have hfilt : (Finset.univ.filter fun l : Fin r => f l = j0) = ∅ := by
      ext l
      simp [hj0 l]
    rw [hfilt, Finset.card_empty]
    simp [rSign]

lemma polarization_identity {d r : ℕ} {T : Tensor d r} (hT : Symmetric T)
    (u : Fin r → Fin d → ℝ) :
    ∑ ε : Fin r → Bool, (∏ j : Fin r, rSign (ε j)) *
        diag T (fun k => ∑ j : Fin r, rSign (ε j) * u j k) =
      (2 : ℝ) ^ r * (r.factorial : ℝ) * mlin T u := by
  have hexp : ∀ ε : Fin r → Bool,
      diag T (fun k => ∑ j : Fin r, rSign (ε j) * u j k) =
        ∑ f : Fin r → Fin r,
          (∏ l : Fin r, rSign (ε (f l))) *
            ∑ a : Fin r → Fin d, T a * ∏ l : Fin r, u (f l) (a l) := by
    intro ε
    unfold diag
    simp_rw [Fintype.prod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  have hmul : ∀ ε : Fin r → Bool,
      (∏ j : Fin r, rSign (ε j)) *
        ∑ f : Fin r → Fin r,
          (∏ l : Fin r, rSign (ε (f l))) *
            ∑ a : Fin r → Fin d, T a * ∏ l : Fin r, u (f l) (a l) =
      ∑ f : Fin r → Fin r,
        (∏ j : Fin r, rSign (ε j)) *
          ((∏ l : Fin r, rSign (ε (f l))) *
            ∑ a : Fin r → Fin d, T a * ∏ l : Fin r, u (f l) (a l)) :=
    fun _ => Finset.mul_sum _ _ _
  simp_rw [hmul]
  rw [Finset.sum_comm]
  have hterm : ∀ f : Fin r → Fin r,
      ∑ ε : Fin r → Bool, (∏ j : Fin r, rSign (ε j)) *
          ((∏ l : Fin r, rSign (ε (f l))) *
            ∑ a : Fin r → Fin d, T a * ∏ l : Fin r, u (f l) (a l)) =
        (if Function.Bijective f then (2 : ℝ) ^ r else 0) * mlin T u := by
    intro f
    have hpull :
        ∑ ε : Fin r → Bool, (∏ j : Fin r, rSign (ε j)) *
            ((∏ l : Fin r, rSign (ε (f l))) *
              ∑ a : Fin r → Fin d, T a * ∏ l : Fin r, u (f l) (a l)) =
          (∑ ε : Fin r → Bool, (∏ j : Fin r, rSign (ε j)) * ∏ l : Fin r, rSign (ε (f l))) *
            ∑ a : Fin r → Fin d, T a * ∏ l : Fin r, u (f l) (a l) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ε _
      ring
    rw [hpull, sum_rSign_prod_indicator]
    split_ifs with hf
    · congr 1
      let σ : Equiv.Perm (Fin r) := Equiv.ofBijective f hf
      have hre : (∑ a : Fin r → Fin d, T a * ∏ l : Fin r, u (f l) (a l)) =
          ∑ a : Fin r → Fin d, T (a ∘ σ) * ∏ l : Fin r, u (σ l) (a (σ l)) := by
        refine (Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl (Fin d))).symm _).symm.trans ?_
        apply Finset.sum_congr rfl
        intro a _
        rfl
      rw [hre]
      unfold mlin
      apply Finset.sum_congr rfl
      intro a _
      rw [hT σ a, Equiv.prod_comp σ (fun l => u l (a l))]
    · rw [zero_mul, zero_mul]
  have hsum_eq :
      ∑ f : Fin r → Fin r,
        ∑ ε : Fin r → Bool, (∏ j : Fin r, rSign (ε j)) *
          ((∏ l : Fin r, rSign (ε (f l))) *
            ∑ a : Fin r → Fin d, T a * ∏ l : Fin r, u (f l) (a l)) =
      ∑ f : Fin r → Fin r,
        (if Function.Bijective f then (2 : ℝ) ^ r else 0) * mlin T u :=
    Finset.sum_congr rfl fun f _ => hterm f
  rw [hsum_eq]
  rw [← Finset.sum_mul, ← Finset.sum_filter]
  congr 1
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : (Finset.univ.filter (fun f : Fin r → Fin r => Function.Bijective f)).card =
      Fintype.card (Equiv.Perm (Fin r)) := by
    apply Finset.card_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h
      funext x
      exact congr_fun (congr_arg DFunLike.coe h) x
    · intro σ _
      exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext x; rfl⟩
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

lemma rpow_sum_le_card_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, f i ^ p := by
  by_cases hp1 : p = 1
  · subst hp1; simp
  have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  have hq : p.HolderConjugate (p / (p - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt, ?_⟩
    have hne : p ≠ 0 := by linarith
    field_simp
    ring
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := f) (g := fun _ => (1 : ℝ)) hq
    hf (fun _ _ => zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hH
  have hnonneg : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  have hpow := Real.rpow_le_rpow hnonneg hH (by linarith : 0 ≤ p)
  rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i hi =>
      Real.rpow_nonneg (hf i hi) _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hpow
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _),
    one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one] at hpow
  rw [← Real.rpow_mul (Nat.cast_nonneg _)] at hpow
  have hexp : 1 / (p / (p - 1)) * p = p - 1 := by
    have hp0 : p ≠ 0 := by linarith
    field_simp
  rw [hexp, mul_comm] at hpow
  exact hpow

lemma abs_mlin_le {d r : ℕ} {p : ℝ} (hp : 1 ≤ p) (hr : 0 < r) {T : Tensor d r}
    (hT : Symmetric T) {u : Fin r → Fin d → ℝ} (hu : ∀ j : Fin r, u j ∈ Bp d p) :
    (r.factorial : ℝ) * |mlin T u| ≤ (r : ℝ) ^ r * injNorm p T := by
  have hp0 : 0 < p := by linarith
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hpol := polarization_identity hT u
  have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  have hbound : ∀ ε : Fin r → Bool,
      |diag T (fun k => ∑ j : Fin r, rSign (ε j) * u j k)| ≤ (r : ℝ) ^ r * injNorm p T := by
    intro ε
    let v : Fin d → ℝ := fun k => (r : ℝ)⁻¹ * ∑ j : Fin r, rSign (ε j) * u j k
    have hv_mem : v ∈ Bp d p := by
      change (∑ k : Fin d, |v k| ^ p) ≤ 1
      have hterm : ∀ k : Fin d,
          |v k| ^ p ≤ (r : ℝ)⁻¹ * ∑ j : Fin r, |u j k| ^ p := by
        intro k
        have h1 : |v k| ≤ (r : ℝ)⁻¹ * ∑ j : Fin r, |u j k| := by
          simp only [v, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_pos.le)]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr_pos.le)
          calc |∑ j : Fin r, rSign (ε j) * u j k|
              ≤ ∑ j : Fin r, |rSign (ε j) * u j k| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin r, |u j k| := by
                apply Finset.sum_congr rfl
                intro j _
                rw [abs_mul, rSign_abs, one_mul]
        calc |v k| ^ p
            ≤ ((r : ℝ)⁻¹ * ∑ j : Fin r, |u j k|) ^ p :=
              Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
          _ = (r : ℝ)⁻¹ ^ p * (∑ j : Fin r, |u j k|) ^ p :=
              Real.mul_rpow (inv_nonneg.mpr hr_pos.le) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ ≤ (r : ℝ)⁻¹ ^ p * ((r : ℝ) ^ (p - 1) * ∑ j : Fin r, |u j k| ^ p) := by
              apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (inv_nonneg.mpr hr_pos.le) _)
              simpa using rpow_sum_le_card_rpow_sum (Finset.univ : Finset (Fin r))
                (f := fun j => |u j k|) hp (fun _ _ => abs_nonneg _)
          _ = (r : ℝ)⁻¹ * ∑ j : Fin r, |u j k| ^ p := by
              rw [← mul_assoc]
              congr 1
              rw [Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le,
                ← Real.rpow_add hr_pos]
              have hexp : -p + (p - 1) = -1 := by ring
              rw [hexp, Real.rpow_neg_one]
      calc ∑ k : Fin d, |v k| ^ p
          ≤ ∑ k : Fin d, (r : ℝ)⁻¹ * ∑ j : Fin r, |u j k| ^ p :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = (r : ℝ)⁻¹ * ∑ j : Fin r, ∑ k : Fin d, |u j k| ^ p := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (r : ℝ)⁻¹ * ∑ _j : Fin r, (1 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr_pos.le)
            exact Finset.sum_le_sum fun j _ => hu j
        _ = 1 := by
            simp [inv_mul_cancel₀ hr_pos.ne']
    have hsm : (fun k => ∑ j : Fin r, rSign (ε j) * u j k) = (r : ℝ) • v := by
      ext k
      simp [v, mul_inv_cancel_left₀ hr_pos.ne']
    rw [hsm, diag_smul, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le r)]
    exact mul_le_mul_of_nonneg_left (abs_diag_le_injNorm hp0 T hv_mem) (pow_nonneg hr_pos.le r)
  have htri : (2 : ℝ) ^ r * ((r.factorial : ℝ) * |mlin T u|) ≤
      (2 : ℝ) ^ r * ((r : ℝ) ^ r * injNorm p T) := by
    have h1 : (2 : ℝ) ^ r * ((r.factorial : ℝ) * |mlin T u|) =
        |(2 : ℝ) ^ r * (r.factorial : ℝ) * mlin T u| := by
      symm
      rw [abs_mul, abs_mul, abs_of_pos h2r,
        abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)), mul_assoc]
    rw [h1, ← hpol]
    calc |∑ ε : Fin r → Bool, (∏ j : Fin r, rSign (ε j)) *
            diag T (fun k => ∑ j : Fin r, rSign (ε j) * u j k)|
        ≤ ∑ ε : Fin r → Bool, |(∏ j : Fin r, rSign (ε j)) *
            diag T (fun k => ∑ j : Fin r, rSign (ε j) * u j k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ε : Fin r → Bool, ((r : ℝ) ^ r * injNorm p T) := by
          apply Finset.sum_le_sum
          intro ε _
          rw [abs_mul, Finset.abs_prod]
          have hp1 : (∏ j : Fin r, |rSign (ε j)|) = 1 :=
            Finset.prod_eq_one fun j _ => rSign_abs _
          rw [hp1, one_mul]
          exact hbound ε
      _ = (2 : ℝ) ^ r * ((r : ℝ) ^ r * injNorm p T) := by
          simp [Finset.sum_const]
  exact le_of_mul_le_mul_left htri h2r

lemma mlin_update_sub {d r : ℕ} (T : Tensor d r) (u : Fin r → Fin d → ℝ) (k : Fin r)
    (v w : Fin d → ℝ) :
    mlin T (Function.update u k v) - mlin T (Function.update u k w) =
      mlin T (Function.update u k (v - w)) := by
  unfold mlin
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_sub]
  congr 1
  have hsplit : ∀ z : Fin d → ℝ,
      ∏ j : Fin r, Function.update u k z j (a j) =
        z (a k) * ∏ j ∈ Finset.univ.erase k, u j (a j) := by
    intro z
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsplit v, hsplit w, hsplit (v - w), Pi.sub_apply]
  ring

lemma mlin_update_smul {d r : ℕ} (T : Tensor d r) (u : Fin r → Fin d → ℝ) (k : Fin r)
    (c : ℝ) (v : Fin d → ℝ) :
    mlin T (Function.update u k (c • v)) = c * mlin T (Function.update u k v) := by
  unfold mlin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    Function.update_self, Function.update_self, Pi.smul_apply, smul_eq_mul]
  have heq : ∏ j ∈ Finset.univ.erase k, Function.update u k (c • v) j (a j) =
      ∏ j ∈ Finset.univ.erase k, Function.update u k v j (a j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
      Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  ring

lemma abs_diag_sub_le {d r : ℕ} {p : ℝ} (hp : 1 ≤ p) (hr : 0 < r) {T : Tensor d r}
    (hT : Symmetric T) {x y : Fin d → ℝ} (hx : x ∈ Bp d p) (hy : y ∈ Bp d p) :
    |diag T x - diag T y| ≤ (r : ℝ) ^ (r + 1) * injNorm p T * pDist p x y := by
  have hp0 : 0 < p := by linarith
  let h : ℕ → Fin r → Fin d → ℝ := fun m j => if j.1 < m then x else y
  have h0 : mlin T (h 0) = diag T y := by
    simp [mlin, diag, h]
  have hr_eq : mlin T (h r) = diag T x := by
    unfold mlin diag
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    simp [h, j.2]
  have htele : diag T x - diag T y =
      ∑ m ∈ Finset.range r, (mlin T (h (m + 1)) - mlin T (h m)) := by
    rw [← hr_eq, ← h0, Finset.sum_range_sub (fun m => mlin T (h m)) r]
  have hstep : ∀ m ∈ Finset.range r,
      |mlin T (h (m + 1)) - mlin T (h m)| ≤ (r : ℝ) ^ r * injNorm p T * pDist p x y := by
    intro m hm
    have hmr : m < r := Finset.mem_range.mp hm
    let k : Fin r := ⟨m, hmr⟩
    have hupd1 : h (m + 1) = Function.update (h m) k x := by
      ext j i
      by_cases hjk : j = k
      · subst hjk; simp [h, k]
      · rw [Function.update_of_ne hjk]
        have hne : j.1 ≠ m := fun h' => hjk (Fin.ext h')
        have hiff : j.1 < m + 1 ↔ j.1 < m := by omega
        simp [h, hiff]
    have hupd2 : h m = Function.update (h m) k y := by
      ext j i
      by_cases hjk : j = k
      · subst hjk; simp [h, k]
      · rw [Function.update_of_ne hjk]
    rw [hupd1]
    nth_rw 2 [hupd2]
    rw [mlin_update_sub]
    by_cases hdist : pDist p x y = 0
    · have hxy : x = y := by
        ext j
        have hsum : ∑ l : Fin d, |x l - y l| ^ p = 0 := by
          by_contra hne
          have hpos : 0 < ∑ l : Fin d, |x l - y l| ^ p :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
              (Ne.symm hne)
          have := Real.rpow_pos_of_pos hpos (1 / p)
          rw [← pDist] at this
          linarith
        have hle : |x j - y j| ^ p ≤ 0 := by
          calc |x j - y j| ^ p
              ≤ ∑ l : Fin d, |x l - y l| ^ p :=
                Finset.single_le_sum (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
                  (Finset.mem_univ j)
            _ = 0 := hsum
        have h0' : |x j - y j| ^ p = 0 := le_antisymm hle (Real.rpow_nonneg (abs_nonneg _) _)
        have habs : |x j - y j| = 0 := by
          by_contra hne'
          have := Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne')) p
          linarith
        exact sub_eq_zero.mp (abs_eq_zero.mp habs)
      have hzero : mlin T (Function.update (h m) k (x - y)) = 0 := by
        rw [hxy, sub_self]
        unfold mlin
        apply Finset.sum_eq_zero
        intro a _
        have hpz : (∏ j : Fin r, Function.update (h m) k 0 j (a j)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ k)
          simp
        rw [hpz, mul_zero]
      rw [hzero, abs_zero, hdist, mul_zero]
    · have hdp : 0 < pDist p x y := lt_of_le_of_ne (pDist_nonneg x y) (Ne.symm hdist)
      let w : Fin d → ℝ := (pDist p x y)⁻¹ • (x - y)
      have hw : w ∈ Bp d p := by
        rw [pDist_zero_right_le_one hp0]
        have hsub : w - 0 = (pDist p x y)⁻¹ • (x - y) := by simp [w]
        have h0w : pDist p w 0 = (pDist p x y)⁻¹ * pDist p x y := by
          have := pDist_smul_le hp0 (inv_nonneg.mpr hdp.le) x y
          simpa [w, pDist, Pi.smul_apply, smul_eq_mul, mul_sub] using this
        rw [h0w, inv_mul_cancel₀ hdp.ne']
      have hxy : x - y = pDist p x y • w := by
        ext j
        simp [w, mul_inv_cancel_left₀ hdp.ne']
      rw [hxy, mlin_update_smul, abs_mul, abs_of_pos hdp]
      have hmem : ∀ j : Fin r, Function.update (h m) k w j ∈ Bp d p := by
        intro j
        by_cases hjk : j = k
        · subst hjk; simpa using hw
        · rw [Function.update_of_ne hjk]
          dsimp only [h]
          split_ifs <;> assumption
      have hbd := abs_mlin_le hp hr hT hmem
      have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
      have hbd' : |mlin T (Function.update (h m) k w)| ≤ (r : ℝ) ^ r * injNorm p T := by
        nlinarith [abs_nonneg (mlin T (Function.update (h m) k w))]
      rw [mul_comm (pDist p x y)]
      exact mul_le_mul_of_nonneg_right hbd' hdp.le
  rw [htele]
  calc |∑ m ∈ Finset.range r, (mlin T (h (m + 1)) - mlin T (h m))|
      ≤ ∑ m ∈ Finset.range r, |mlin T (h (m + 1)) - mlin T (h m)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.range r, ((r : ℝ) ^ r * injNorm p T * pDist p x y) :=
        Finset.sum_le_sum hstep
    _ = (r : ℝ) ^ (r + 1) * injNorm p T * pDist p x y := by
        simp [Finset.sum_const, pow_succ]
        ring

def symT {d r : ℕ} (T : Tensor d r) : Tensor (r * d) r :=
  fun a =>
    if Function.Bijective (fun j : Fin r => (finProdFinEquiv.symm (a j)).1) then
      T (fun j : Fin r => (finProdFinEquiv.symm (a j)).2)
    else 0

lemma symT_symmetric {d r : ℕ} {T : Tensor d r} (hT : Symmetric T) :
    Symmetric (symT T) := by
  intro σ a
  unfold symT
  have hbij : Function.Bijective (fun j : Fin r => (finProdFinEquiv.symm (a (σ j))).1) ↔
      Function.Bijective (fun j : Fin r => (finProdFinEquiv.symm (a j)).1) := by
    change Function.Bijective ((fun j : Fin r => (finProdFinEquiv.symm (a j)).1) ∘ σ) ↔ _
    exact ⟨fun h => by
      have := h.comp σ.symm.bijective
      simpa [Function.comp_def] using this, fun h => h.comp σ.bijective⟩
  simp only [Function.comp_apply, hbij]
  split_ifs with h
  · exact hT σ (fun j => (finProdFinEquiv.symm (a j)).2)
  · rfl

lemma symT_diagFree {d r : ℕ} (T : Tensor d r) : DiagFree (symT T) := by
  intro a hni
  unfold symT
  have hnb : ¬ Function.Bijective (fun j : Fin r => (finProdFinEquiv.symm (a j)).1) := by
    intro hb
    apply hni
    intro i j hij
    apply hb.1
    simp [hij]
  exact ite_eq_right (fun h => (hnb h).elim)

lemma symT_linear {d r n : ℕ} (g : Fin n → ℝ) (T : Fin n → Tensor d r) :
    symT (fun a => ∑ i : Fin n, g i * T i a) = fun a => ∑ i : Fin n, g i * symT (T i) a := by
  ext a
  unfold symT
  split_ifs <;> simp

lemma diag_symT {d r : ℕ} {T : Tensor d r} (hT : Symmetric T) (v : Fin (r * d) → ℝ) :
    diag (symT T) v =
      (r.factorial : ℝ) * mlin T (fun q k => v (finProdFinEquiv (q, k))) := by
  let e : (Fin r → Fin r) × (Fin r → Fin d) ≃ (Fin r → Fin (r * d)) :=
    { toFun := fun fb j => finProdFinEquiv (fb.1 j, fb.2 j)
      invFun := fun a =>
        (fun j => (finProdFinEquiv.symm (a j)).1, fun j => (finProdFinEquiv.symm (a j)).2)
      left_inv := fun ⟨f, b⟩ => by
        ext j <;> simp only [Equiv.symm_apply_apply]
      right_inv := fun a => by
        funext j
        exact Equiv.apply_symm_apply finProdFinEquiv (a j) }
  unfold diag
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hrew : ∀ f : Fin r → Fin r,
      ∑ b : Fin r → Fin d, symT T (e (f, b)) * ∏ j : Fin r, v (e (f, b) j) =
        if Function.Bijective f then mlin T (fun q k => v (finProdFinEquiv (q, k))) else 0 := by
    intro f
    have hsimp : ∀ b : Fin r → Fin d,
        symT T (e (f, b)) = if Function.Bijective f then T b else 0 := by
      intro b
      simp [symT, e]
    simp_rw [hsimp]
    split_ifs with hf
    · let σ : Equiv.Perm (Fin r) := Equiv.ofBijective f hf
      have hre : (∑ b : Fin r → Fin d, T b * ∏ j : Fin r, v (e (f, b) j)) =
          ∑ b : Fin r → Fin d,
            T (b ∘ σ) * ∏ j : Fin r, v (finProdFinEquiv (σ j, b (σ j))) := by
        refine (Equiv.sum_comp (Equiv.arrowCongr σ (Equiv.refl (Fin d))).symm _).symm.trans ?_
        apply Finset.sum_congr rfl
        intro b _
        rfl
      rw [hre]
      unfold mlin
      apply Finset.sum_congr rfl
      intro b _
      rw [hT σ b, Equiv.prod_comp σ (fun q => v (finProdFinEquiv (q, b q)))]
    · simp only [zero_mul, Finset.sum_const_zero]
  simp_rw [hrew]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun f : Fin r → Fin r => Function.Bijective f)).card =
      Fintype.card (Equiv.Perm (Fin r)) := by
    apply Finset.card_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h
      funext x
      exact congr_fun (congr_arg DFunLike.coe h) x
    · intro σ _
      exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext x; rfl⟩
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

lemma injNorm_le_injNorm_symT {d r : ℕ} {p : ℝ} (hp : 0 < p) (hr : 0 < r)
    {T : Tensor d r} (hT : Symmetric T) :
    injNorm p T ≤ ((r : ℝ) ^ ((r : ℝ) / p) / (r.factorial : ℝ)) * injNorm p (symT T) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  apply injNorm_le_of_forall hp
  intro x hx
  let c : ℝ := (r : ℝ) ^ (-(1 / p))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hr_pos _
  let v : Fin (r * d) → ℝ := fun m => c * x (finProdFinEquiv.symm m).2
  have hv_mem : v ∈ Bp (r * d) p := by
    change (∑ m : Fin (r * d), |v m| ^ p) ≤ 1
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hcp : c ^ p = (r : ℝ)⁻¹ := by
      dsimp only [c]
      rw [← Real.rpow_mul hr_pos.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]
    calc ∑ q : Fin r, ∑ k : Fin d, |v (finProdFinEquiv (q, k))| ^ p
        = ∑ _q : Fin r, (r : ℝ)⁻¹ * ∑ k : Fin d, |x k| ^ p := by
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          simp only [v, Equiv.symm_apply_apply, abs_mul, abs_of_pos hc_pos,
            Real.mul_rpow hc_pos.le (abs_nonneg _), hcp]
      _ ≤ ∑ _q : Fin r, (r : ℝ)⁻¹ * 1 := by
          apply Finset.sum_le_sum
          intro _ _
          exact mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hr_pos.le)
      _ = 1 := by simp [mul_inv_cancel₀ hr_pos.ne']
  have hdiag : diag (symT T) v =
      (r.factorial : ℝ) * (r : ℝ) ^ (-((r : ℝ) / p)) * diag T x := by
    rw [diag_symT hT v]
    have hml : mlin T (fun q k => v (finProdFinEquiv (q, k))) = c ^ r * diag T x := by
      have h1 : (fun q k => v (finProdFinEquiv (q, k))) = fun _ => c • x := by
        ext q k
        simp only [v, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
      rw [h1, ← diag_eq_mlin, diag_smul]
    rw [hml, ← mul_assoc]
    congr 2
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
    congr 1
    ring
  have hbd := abs_diag_le_injNorm hp (symT T) hv_mem
  rw [hdiag, abs_mul, abs_mul, abs_of_pos hfac_pos,
    abs_of_pos (Real.rpow_pos_of_pos hr_pos _)] at hbd
  have hinv : ((r : ℝ) ^ ((r : ℝ) / p) / (r.factorial : ℝ)) *
      ((r.factorial : ℝ) * (r : ℝ) ^ (-((r : ℝ) / p))) = 1 := by
    rw [Real.rpow_neg hr_pos.le]
    have hne : (r : ℝ) ^ ((r : ℝ) / p) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
    field_simp
  calc |diag T x|
      = ((r : ℝ) ^ ((r : ℝ) / p) / (r.factorial : ℝ)) *
          ((r.factorial : ℝ) * (r : ℝ) ^ (-((r : ℝ) / p)) * |diag T x|) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ((r : ℝ) ^ ((r : ℝ) / p) / (r.factorial : ℝ)) * injNorm p (symT T) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)

lemma injNorm_symT_le {d r : ℕ} {p : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    {T : Tensor d r} (hT : Symmetric T) :
    injNorm p (symT T) ≤ (r : ℝ) ^ r * injNorm p T := by
  have hp0 : 0 < p := by linarith
  apply injNorm_le_of_forall hp0
  intro v hv
  rw [diag_symT hT v, abs_mul, abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos r))]
  apply abs_mlin_le hp hr hT
  intro q
  change (∑ k : Fin d, |v (finProdFinEquiv (q, k))| ^ p) ≤ 1
  have hsum : (∑ q' : Fin r, ∑ k : Fin d, |v (finProdFinEquiv (q', k))| ^ p) ≤ 1 := by
    let g : Fin r × Fin d → ℝ := fun x => |v (finProdFinEquiv x)| ^ p
    change (∑ q' : Fin r, ∑ k : Fin d, g (q', k)) ≤ 1
    rw [← Fintype.sum_prod_type]
    dsimp only [g]
    rw [Equiv.sum_comp finProdFinEquiv (fun m => |v m| ^ p)]
    exact hv
  exact (Finset.single_le_sum (fun q' _ =>
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ q)).trans hsum

lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hfs := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs hga

def frobSq {d q : ℕ} (A : Tensor d q) : ℝ :=
  ∑ a : Fin q → Fin d, (A a) ^ 2

lemma frobSq_nonneg {d q : ℕ} (A : Tensor d q) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma sum_rSign_flip_eq_zero {D : ℕ} (k : Fin D) (f : (Fin D → Bool) → ℝ)
    (hf : ∀ ε, f (Function.update ε k (!ε k)) = -f ε) :
    ∑ ε : Fin D → Bool, f ε = 0 := by
  let e : Equiv.Perm (Fin D → Bool) :=
    { toFun := fun ε => Function.update ε k (!ε k)
      invFun := fun ε => Function.update ε k (!ε k)
      left_inv := fun ε => by
        ext j
        by_cases h : j = k
        · subst h; simp
        · simp [Function.update_of_ne h]
      right_inv := fun ε => by
        ext j
        by_cases h : j = k
        · subst h; simp
        · simp [Function.update_of_ne h] }
  have hsum : ∑ ε : Fin D → Bool, f (e ε) = ∑ ε : Fin D → Bool, f ε :=
    Equiv.sum_comp e f
  have hneg : ∑ ε : Fin D → Bool, f (e ε) = -(∑ ε : Fin D → Bool, f ε) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ε _
    exact hf ε
  linarith

lemma rSign_not_eq_neg (b : Bool) : rSign (!b) = -rSign b := by
  cases b <;> simp [rSign]

lemma rademacher_sq_sum {D : ℕ} (a : Fin D → ℝ) :
    ∑ ε : Fin D → Bool, (∑ j : Fin D, rSign (ε j) * a j) ^ 2 =
      (2 : ℝ) ^ D * ∑ j : Fin D, (a j) ^ 2 := by
  have hexp : ∀ ε : Fin D → Bool,
      (∑ j : Fin D, rSign (ε j) * a j) ^ 2 =
        ∑ j : Fin D, ∑ l : Fin D, (rSign (ε j) * rSign (ε l)) * (a j * a l) := by
    intro ε
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin D,
      ∑ ε : Fin D → Bool, ∑ l : Fin D, (rSign (ε j) * rSign (ε l)) * (a j * a l) =
        (2 : ℝ) ^ D * (a j) ^ 2 := by
    intro j
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j]
    · simp only [rSign_mul_self, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, sq]
    · intro l _ hlj
      rw [← Finset.sum_mul]
      have hz : ∑ ε : Fin D → Bool, rSign (ε j) * rSign (ε l) = 0 := by
        apply sum_rSign_flip_eq_zero j
        intro ε
        rw [Function.update_self, Function.update_of_ne hlj, rSign_not_eq_neg]
        ring
      rw [hz, zero_mul]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  simp_rw [hinner]
  rw [← Finset.mul_sum]

lemma sum_rSign_four_odd {D : ℕ} (i j k l : Fin D)
    (h : ¬ ((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    ∑ ε : Fin D → Bool, rSign (ε i) * rSign (ε j) * rSign (ε k) * rSign (ε l) = 0 := by
  have flip_one : ∀ m : Fin D,
      ((i = m ∧ j ≠ m ∧ k ≠ m ∧ l ≠ m) ∨
       (j = m ∧ i ≠ m ∧ k ≠ m ∧ l ≠ m) ∨
       (k = m ∧ i ≠ m ∧ j ≠ m ∧ l ≠ m) ∨
       (l = m ∧ i ≠ m ∧ j ≠ m ∧ k ≠ m)) →
      ∑ ε : Fin D → Bool, rSign (ε i) * rSign (ε j) * rSign (ε k) * rSign (ε l) = 0 := by
    intro m hm
    apply sum_rSign_flip_eq_zero m
    intro ε
    rcases hm with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ |
      ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩
    · simp [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3, rSign_not_eq_neg]
    · simp [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3, rSign_not_eq_neg]
    · simp [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3, rSign_not_eq_neg]
    · simp [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3, rSign_not_eq_neg]
  by_cases hij : i = j
  · subst hij
    have hkl : k ≠ l := fun h' => h (Or.inl ⟨rfl, h'⟩)
    by_cases hki : k = i
    · subst hki
      exact flip_one l (Or.inr (Or.inr (Or.inr ⟨rfl, hkl, hkl, hkl⟩)))
    · exact flip_one k (Or.inr (Or.inr (Or.inl ⟨rfl, Ne.symm hki, Ne.symm hki, hkl.symm⟩)))
  · by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := fun h' => h (Or.inr (Or.inl ⟨rfl, h'⟩))
      by_cases hli : l = i
      · subst hli
        exact flip_one j (Or.inr (Or.inl ⟨rfl, hij, hij, hjl.symm⟩))
      · exact flip_one l (Or.inr (Or.inr (Or.inr ⟨rfl, Ne.symm hli, hjl, Ne.symm hli⟩)))
    · by_cases hil : i = l
      · subst hil
        have hjk : j ≠ k := fun h' => h (Or.inr (Or.inr ⟨rfl, h'⟩))
        exact flip_one j (Or.inr (Or.inl ⟨rfl, hij, hjk.symm, hij⟩))
      · exact flip_one i (Or.inl ⟨rfl, Ne.symm hij, Ne.symm hik, Ne.symm hil⟩)

lemma rademacher_fourth_sum {D : ℕ} (a : Fin D → ℝ) :
    ∑ ε : Fin D → Bool, (∑ j : Fin D, rSign (ε j) * a j) ^ 4 ≤
      3 * (2 : ℝ) ^ D * (∑ j : Fin D, (a j) ^ 2) ^ 2 := by
  let P : Fin D → Fin D → Fin D → Fin D → Prop :=
    fun i j k l => (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  have hexp : ∀ ε : Fin D → Bool,
      (∑ j : Fin D, rSign (ε j) * a j) ^ 4 =
        ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
          (a i * a j * a k * a l) *
            (rSign (ε i) * rSign (ε j) * rSign (ε k) * rSign (ε l)) := by
    intro ε
    have h4 : (∑ j : Fin D, rSign (ε j) * a j) ^ 4 =
        ((∑ j : Fin D, rSign (ε j) * a j) * (∑ j : Fin D, rSign (ε j) * a j)) *
        ((∑ j : Fin D, rSign (ε j) * a j) * (∑ j : Fin D, rSign (ε j) * a j)) := by ring
    rw [h4]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin D,
      ∑ ε : Fin D → Bool, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
          (a i * a j * a k * a l) *
            (rSign (ε i) * rSign (ε j) * rSign (ε k) * rSign (ε l)) =
        ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
          (a i * a j * a k * a l) *
            ∑ ε : Fin D → Bool,
              rSign (ε i) * rSign (ε j) * rSign (ε k) * rSign (ε l) := by
    intro i
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum]
  simp_rw [hswap]
  have hterm : ∀ i j k l : Fin D,
      (a i * a j * a k * a l) *
          (∑ ε : Fin D → Bool, rSign (ε i) * rSign (ε j) * rSign (ε k) * rSign (ε l)) ≤
        (2 : ℝ) ^ D *
          ((if i = j ∧ k = l then (a i) ^ 2 * (a k) ^ 2 else 0) +
           (if i = k ∧ j = l then (a i) ^ 2 * (a j) ^ 2 else 0) +
           (if i = l ∧ j = k then (a i) ^ 2 * (a j) ^ 2 else 0)) := by
    intro i j k l
    by_cases hp : P i j k l
    · have hprod : ∀ ε : Fin D → Bool,
          rSign (ε i) * rSign (ε j) * rSign (ε k) * rSign (ε l) = 1 := by
        intro ε
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · calc rSign (ε i) * rSign (ε i) * rSign (ε k) * rSign (ε k)
              = (rSign (ε i) * rSign (ε i)) * (rSign (ε k) * rSign (ε k)) := by ring
            _ = 1 := by rw [rSign_mul_self, rSign_mul_self, mul_one]
        · calc rSign (ε i) * rSign (ε j) * rSign (ε i) * rSign (ε j)
              = (rSign (ε i) * rSign (ε i)) * (rSign (ε j) * rSign (ε j)) := by ring
            _ = 1 := by rw [rSign_mul_self, rSign_mul_self, mul_one]
        · calc rSign (ε i) * rSign (ε j) * rSign (ε j) * rSign (ε i)
              = (rSign (ε i) * rSign (ε i)) * (rSign (ε j) * rSign (ε j)) := by ring
            _ = 1 := by rw [rSign_mul_self, rSign_mul_self, mul_one]
      have hcard : (∑ ε : Fin D → Bool,
          rSign (ε i) * rSign (ε j) * rSign (ε k) * rSign (ε l)) = (2 : ℝ) ^ D := by
        simp [hprod]
      rw [hcard, mul_comm _ ((2 : ℝ) ^ D)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h1 : a i * a i * a k * a k = (a i) ^ 2 * (a k) ^ 2 := by ring
        have ht1 : (if i = i ∧ k = k then (a i) ^ 2 * (a k) ^ 2 else 0) =
            (a i) ^ 2 * (a k) ^ 2 := by simp
        have hnn2 : 0 ≤ if i = k ∧ i = k then (a i) ^ 2 * (a i) ^ 2 else 0 := by
          split_ifs <;> positivity
        have hnn3 : 0 ≤ if i = k ∧ i = k then (a i) ^ 2 * (a i) ^ 2 else 0 := hnn2
        rw [h1, ht1]
        linarith
      · have h1 : a i * a j * a i * a j = (a i) ^ 2 * (a j) ^ 2 := by ring
        have ht2 : (if i = i ∧ j = j then (a i) ^ 2 * (a j) ^ 2 else 0) =
            (a i) ^ 2 * (a j) ^ 2 := by simp
        have hnn1 : 0 ≤ if i = j ∧ i = j then (a i) ^ 2 * (a i) ^ 2 else 0 := by
          split_ifs <;> positivity
        have hnn3 : 0 ≤ if i = j ∧ j = i then (a i) ^ 2 * (a j) ^ 2 else 0 := by
          split_ifs <;> positivity
        rw [h1, ht2]
        linarith
      · have h1 : a i * a j * a j * a i = (a i) ^ 2 * (a j) ^ 2 := by ring
        have ht3 : (if i = i ∧ j = j then (a i) ^ 2 * (a j) ^ 2 else 0) =
            (a i) ^ 2 * (a j) ^ 2 := by simp
        have hnn1 : 0 ≤ if i = j ∧ j = i then (a i) ^ 2 * (a j) ^ 2 else 0 := by
          split_ifs <;> positivity
        rw [h1, ht3]
        linarith
    · rw [sum_rSign_four_odd i j k l hp, mul_zero]
      apply mul_nonneg (by positivity)
      have h1 : 0 ≤ if i = j ∧ k = l then (a i) ^ 2 * (a k) ^ 2 else 0 := by
        split_ifs <;> positivity
      have h2 : 0 ≤ if i = k ∧ j = l then (a i) ^ 2 * (a j) ^ 2 else 0 := by
        split_ifs <;> positivity
      have h3 : 0 ≤ if i = l ∧ j = k then (a i) ^ 2 * (a j) ^ 2 else 0 := by
        split_ifs <;> positivity
      linarith
  calc ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
          (a i * a j * a k * a l) *
            ∑ ε : Fin D → Bool,
              rSign (ε i) * rSign (ε j) * rSign (ε k) * rSign (ε l)
      ≤ ∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
          (2 : ℝ) ^ D *
            ((if i = j ∧ k = l then (a i) ^ 2 * (a k) ^ 2 else 0) +
             (if i = k ∧ j = l then (a i) ^ 2 * (a j) ^ 2 else 0) +
             (if i = l ∧ j = k then (a i) ^ 2 * (a j) ^ 2 else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm i j k l
    _ = 3 * (2 : ℝ) ^ D * (∑ m : Fin D, (a m) ^ 2) ^ 2 := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have hs1 : (∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
            if i = j ∧ k = l then (a i) ^ 2 * (a k) ^ 2 else 0) =
            (∑ m : Fin D, (a m) ^ 2) ^ 2 := by
          have hstep : ∀ i : Fin D,
              (∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
                if i = j ∧ k = l then (a i) ^ 2 * (a k) ^ 2 else 0) =
              (a i) ^ 2 * ∑ k : Fin D, (a k) ^ 2 := by
            intro i
            rw [Finset.sum_eq_single i]
            · simp [Finset.mul_sum]
            · intro j _ hji; simp [Ne.symm hji]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          simp_rw [hstep, ← Finset.sum_mul, sq]
        have hs2 : (∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
            if i = k ∧ j = l then (a i) ^ 2 * (a j) ^ 2 else 0) =
            (∑ m : Fin D, (a m) ^ 2) ^ 2 := by
          have hstep : ∀ i : Fin D,
              (∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
                if i = k ∧ j = l then (a i) ^ 2 * (a j) ^ 2 else 0) =
              (a i) ^ 2 * ∑ j : Fin D, (a j) ^ 2 := by
            intro i
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Ne.symm hki]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          simp_rw [hstep, ← Finset.sum_mul, sq]
        have hs3 : (∑ i : Fin D, ∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
            if i = l ∧ j = k then (a i) ^ 2 * (a j) ^ 2 else 0) =
            (∑ m : Fin D, (a m) ^ 2) ^ 2 := by
          have hstep : ∀ i : Fin D,
              (∑ j : Fin D, ∑ k : Fin D, ∑ l : Fin D,
                if i = l ∧ j = k then (a i) ^ 2 * (a j) ^ 2 else 0) =
              (a i) ^ 2 * ∑ j : Fin D, (a j) ^ 2 := by
            intro i
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [Ne.symm hkj]
            · intro hj; exact (hj (Finset.mem_univ j)).elim
          simp_rw [hstep, ← Finset.sum_mul, sq]
        rw [hs1, hs2, hs3]
        ring

lemma khintchine_1d {D : ℕ} {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (a : Fin D → ℝ) :
    (∑ j : Fin D, (a j) ^ 2) ^ (s / 2) ≤
      3 * ((∑ ε : Fin D → Bool, |∑ j : Fin D, rSign (ε j) * a j| ^ s) / (2 : ℝ) ^ D) := by
  let X : (Fin D → Bool) → ℝ := fun ε => ∑ j : Fin D, rSign (ε j) * a j
  let A2 : ℝ := ∑ j : Fin D, (a j) ^ 2
  have h2D : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  have hA2_nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hA2 : A2 = 0
  · rw [show (∑ j : Fin D, (a j) ^ 2) = 0 from hA2, Real.zero_rpow (by linarith)]
    apply mul_nonneg (by norm_num)
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) h2D.le
  have hA2_pos : 0 < A2 := lt_of_le_of_ne hA2_nn (Ne.symm hA2)
  by_cases hs_eq : s = 2
  · subst hs_eq
    have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
    rw [hdiv, Real.rpow_one]
    have hsum : (∑ ε : Fin D → Bool, |X ε| ^ (2 : ℝ)) = (2 : ℝ) ^ D * A2 := by
      have : ∀ ε : Fin D → Bool, |X ε| ^ (2 : ℝ) = (X ε) ^ 2 := fun ε => by
        rw [Real.rpow_two, sq_abs]
      simp_rw [this]
      exact rademacher_sq_sum a
    rw [hsum, mul_div_cancel_left₀ _ h2D.ne']
    linarith
  have hs_lt : s < 2 := lt_of_le_of_ne hs2 hs_eq
  let P : ℝ := (4 - s) / 2
  let Q : ℝ := (4 - s) / (2 - s)
  have hP_gt : 1 < P := by dsimp only [P]; linarith
  have hQ_pos : 0 < Q := div_pos (by linarith) (by linarith)
  have hPQ : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hP_gt, ?_⟩
    dsimp only [P, Q]
    have h4s : 4 - s ≠ 0 := by linarith
    have h2s : 2 - s ≠ 0 := by linarith
    field_simp
    ring
  have hsplit : ∀ ε : Fin D → Bool,
      (X ε) ^ 2 = |X ε| ^ (s / P) * |X ε| ^ (4 / Q) := by
    intro ε
    rw [← sq_abs, ← Real.rpow_two]
    by_cases hx : |X ε| = 0
    · rw [hx, Real.zero_rpow (by norm_num), Real.zero_rpow (by dsimp only [P]; positivity),
        zero_mul]
    · have hxp : 0 < |X ε| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx)
      rw [← Real.rpow_add hxp]
      congr 1
      dsimp only [P, Q]
      have h4s : 4 - s ≠ 0 := by linarith
      have h2s : 2 - s ≠ 0 := by linarith
      field_simp
      ring
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun ε : Fin D → Bool => |X ε| ^ (s / P))
    (g := fun ε : Fin D → Bool => |X ε| ^ (4 / Q))
    hPQ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hlhs : ∑ ε : Fin D → Bool, |X ε| ^ (s / P) * |X ε| ^ (4 / Q) = (2 : ℝ) ^ D * A2 := by
    simp_rw [← hsplit]
    exact rademacher_sq_sum a
  have hfp : ∀ ε : Fin D → Bool, (|X ε| ^ (s / P)) ^ P = |X ε| ^ s := by
    intro ε
    rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ (by linarith : P ≠ 0)]
  have hgq : ∀ ε : Fin D → Bool, (|X ε| ^ (4 / Q)) ^ Q = (X ε) ^ 4 := by
    intro ε
    rw [← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hQ_pos.ne',
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4 : |X ε| ^ 4 = ((X ε) ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
    rw [h4]
    ring
  simp_rw [hfp, hgq] at hH
  rw [hlhs] at hH
  let Ms : ℝ := (∑ ε : Fin D → Bool, |X ε| ^ s) / (2 : ℝ) ^ D
  have hMs_nn : 0 ≤ Ms :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) h2D.le
  have h4bd : (∑ ε : Fin D → Bool, (X ε) ^ 4) ≤ 3 * (2 : ℝ) ^ D * A2 ^ 2 :=
    rademacher_fourth_sum a
  have hH2 : (2 : ℝ) ^ D * A2 ≤
      ((2 : ℝ) ^ D * Ms) ^ (1 / P) * (3 * (2 : ℝ) ^ D * A2 ^ 2) ^ (1 / Q) := by
    have hMs_eq : ∑ ε : Fin D → Bool, |X ε| ^ s = (2 : ℝ) ^ D * Ms := by
      dsimp only [Ms]; rw [mul_div_cancel₀ _ h2D.ne']
    rw [hMs_eq] at hH
    refine hH.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _))
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) h4bd
      (by positivity)
  have hH3 : A2 ≤ Ms ^ (1 / P) * (3 * A2 ^ 2) ^ (1 / Q) := by
    have h2split : ((2 : ℝ) ^ D) ^ (1 / P) * ((2 : ℝ) ^ D) ^ (1 / Q) = (2 : ℝ) ^ D := by
      rw [← Real.rpow_add h2D]
      have h1 : 1 / P + 1 / Q = 1 := by
        dsimp only [P, Q]
        have h4s : 4 - s ≠ 0 := by linarith
        have h2s : 2 - s ≠ 0 := by linarith
        field_simp
        ring
      rw [h1, Real.rpow_one]
    have hrhs : ((2 : ℝ) ^ D * Ms) ^ (1 / P) * (3 * (2 : ℝ) ^ D * A2 ^ 2) ^ (1 / Q) =
        (2 : ℝ) ^ D * (Ms ^ (1 / P) * (3 * A2 ^ 2) ^ (1 / Q)) := by
      rw [Real.mul_rpow h2D.le hMs_nn,
        show 3 * (2 : ℝ) ^ D * A2 ^ 2 = (2 : ℝ) ^ D * (3 * A2 ^ 2) by ring,
        Real.mul_rpow h2D.le (by positivity)]
      calc ((2 : ℝ) ^ D) ^ (1 / P) * Ms ^ (1 / P) *
              (((2 : ℝ) ^ D) ^ (1 / Q) * (3 * A2 ^ 2) ^ (1 / Q))
          = (((2 : ℝ) ^ D) ^ (1 / P) * ((2 : ℝ) ^ D) ^ (1 / Q)) *
              (Ms ^ (1 / P) * (3 * A2 ^ 2) ^ (1 / Q)) := by ring
        _ = (2 : ℝ) ^ D * (Ms ^ (1 / P) * (3 * A2 ^ 2) ^ (1 / Q)) := by rw [h2split]
    rw [hrhs] at hH2
    exact le_of_mul_le_mul_left hH2 h2D
  have hpowP := Real.rpow_le_rpow hA2_nn hH3 (by linarith : 0 ≤ P)
  rw [Real.mul_rpow (Real.rpow_nonneg hMs_nn _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul hMs_nn, one_div_mul_cancel (by linarith : P ≠ 0), Real.rpow_one,
    ← Real.rpow_mul (by positivity),
    Real.mul_rpow (by norm_num) (sq_nonneg A2)] at hpowP
  have hPQ_ratio : 1 / Q * P = (2 - s) / 2 := by
    dsimp only [P, Q]
    have h4s : 4 - s ≠ 0 := by linarith
    have h2s : 2 - s ≠ 0 := by linarith
    field_simp
  rw [hPQ_ratio] at hpowP
  have hA2_pow : (A2 ^ 2) ^ ((2 - s) / 2) = A2 ^ (2 - s) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hA2_nn]
    congr 1; ring
  rw [hA2_pow] at hpowP
  have h3le : (3 : ℝ) ^ ((2 - s) / 2) ≤ 3 := by
    calc (3 : ℝ) ^ ((2 - s) / 2) ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 := Real.rpow_one _
  have hfin : A2 ^ P ≤ Ms * (3 * A2 ^ (2 - s)) :=
    hpowP.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h3le (Real.rpow_nonneg hA2_nn _)) hMs_nn)
  have hP_eq : A2 ^ P = A2 ^ (s / 2) * A2 ^ (2 - s) := by
    rw [← Real.rpow_add hA2_pos]
    congr 1
    dsimp only [P]; ring
  rw [hP_eq] at hfin
  have hA2_pos2 : 0 < A2 ^ (2 - s) := Real.rpow_pos_of_pos hA2_pos _
  have hfin2 : A2 ^ (s / 2) * A2 ^ (2 - s) ≤ (3 * Ms) * A2 ^ (2 - s) := by
    linarith
  exact le_of_mul_le_mul_right hfin2 hA2_pos2

lemma Lp_sum_le_sum_Lp {ι κ : Type*} (t : Finset ι) (s : Finset κ) {r : ℝ} (hr : 1 ≤ r)
    (f : ι → κ → ℝ) (hf : ∀ i ∈ t, ∀ j ∈ s, 0 ≤ f i j) :
    (∑ j ∈ s, (∑ i ∈ t, f i j) ^ r) ^ (1 / r) ≤
      ∑ i ∈ t, (∑ j ∈ s, (f i j) ^ r) ^ (1 / r) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow (by linarith : r ≠ 0), Real.zero_rpow (inv_ne_zero (by linarith : r ≠ 0))]
  | @insert a t ha ih =>
    have hf_a : ∀ j ∈ s, 0 ≤ f a j := fun j hj => hf a (Finset.mem_insert_self a t) j hj
    have hf_t : ∀ i ∈ t, ∀ j ∈ s, 0 ≤ f i j :=
      fun i hi j hj => hf i (Finset.mem_insert_of_mem hi) j hj
    simp_rw [Finset.sum_insert ha]
    have htri := Real.Lp_add_le_of_nonneg (s := s) (f := fun j => f a j)
      (g := fun j => ∑ i ∈ t, f i j) hr hf_a
      (fun j hj => Finset.sum_nonneg fun i hi => hf_t i hi j hj)
    exact htri.trans (add_le_add le_rfl (ih hf_t))

lemma khintchine_multi {D : ℕ} {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    ∀ (m : ℕ) (b : (Fin m → Fin D) → ℝ),
      (∑ α : Fin m → Fin D, (b α) ^ 2) ^ (s / 2) ≤
        (3 : ℝ) ^ m *
          ((∑ ε : Fin m → Fin D → Bool,
            |∑ α : Fin m → Fin D, (∏ l : Fin m, rSign (ε l (α l))) * b α| ^ s) /
              (2 : ℝ) ^ (m * D))
  | 0, b => by
    have h0 : ∑ α : Fin 0 → Fin D, (b α) ^ 2 = (b Fin.elim0) ^ 2 := by
      rw [Finset.sum_eq_single Fin.elim0]
      · intro α _ hne; exact (hne (Subsingleton.elim _ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h1 : ∑ ε : Fin 0 → Fin D → Bool,
        |∑ α : Fin 0 → Fin D, (∏ l : Fin 0, rSign (ε l (α l))) * b α| ^ s =
        |b Fin.elim0| ^ s := by
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [Subsingleton.elim (default : Fin 0 → Fin D) Fin.elim0]
      · intro ε _ hne; exact (hne (Subsingleton.elim _ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h0, h1]
    simp only [pow_zero, zero_mul, div_one, one_mul]
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    have hexp : (2 : ℝ) * (s / 2) = s := by ring
    rw [hexp]
  | m + 1, b => by
    let eA : Fin D × (Fin m → Fin D) ≃ (Fin (m + 1) → Fin D) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun α => (α 0, fun l => α l.succ)
        left_inv := fun ⟨j, α'⟩ => by ext <;> simp
        right_inv := fun α => by
          ext l
          refine Fin.cases ?_ ?_ l <;> simp }
    let eE : (Fin D → Bool) × (Fin m → Fin D → Bool) ≃ (Fin (m + 1) → Fin D → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun ε => (ε 0, fun l => ε l.succ)
        left_inv := fun ⟨ε0, ε'⟩ => by ext <;> simp
        right_inv := fun ε => by
          ext l
          refine Fin.cases ?_ ?_ l <;> simp }
    let c : Fin D → (Fin m → Fin D → Bool) → ℝ :=
      fun j ε' => ∑ α' : Fin m → Fin D, (∏ l : Fin m, rSign (ε' l (α' l))) * b (Fin.cons j α')
    have hsplit : ∀ (ε0 : Fin D → Bool) (ε' : Fin m → Fin D → Bool),
        ∑ α : Fin (m + 1) → Fin D,
            (∏ l : Fin (m + 1), rSign (eE (ε0, ε') l (α l))) * b α =
          ∑ j : Fin D, rSign (ε0 j) * c j ε' := by
      intro ε0 ε'
      rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [c]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro α' _
      simp only [eA, eE, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    have h2mD : (0 : ℝ) < (2 : ℝ) ^ (m * D) := by positivity
    have h2D : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
    have hstep1 : ∀ ε' : Fin m → Fin D → Bool,
        (∑ j : Fin D, (c j ε') ^ 2) ^ (s / 2) ≤
          3 * ((∑ ε0 : Fin D → Bool, |∑ j : Fin D, rSign (ε0 j) * c j ε'| ^ s) /
            (2 : ℝ) ^ D) :=
      fun ε' => khintchine_1d hs1 hs2 (fun j => c j ε')
    have havg1 :
        (∑ ε' : Fin m → Fin D → Bool, (∑ j : Fin D, (c j ε') ^ 2) ^ (s / 2)) /
            (2 : ℝ) ^ (m * D) ≤
          3 * ((∑ ε : Fin (m + 1) → Fin D → Bool,
            |∑ α : Fin (m + 1) → Fin D,
              (∏ l : Fin (m + 1), rSign (ε l (α l))) * b α| ^ s) /
            (2 : ℝ) ^ ((m + 1) * D)) := by
      have hsum_e :
          ∑ ε : Fin (m + 1) → Fin D → Bool,
              |∑ α : Fin (m + 1) → Fin D,
                (∏ l : Fin (m + 1), rSign (ε l (α l))) * b α| ^ s =
            ∑ ε' : Fin m → Fin D → Bool, ∑ ε0 : Fin D → Bool,
              |∑ j : Fin D, rSign (ε0 j) * c j ε'| ^ s := by
        rw [← Equiv.sum_comp eE, Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ε' _
        apply Finset.sum_congr rfl; intro ε0 _
        rw [hsplit]
      rw [hsum_e]
      have hpow : (2 : ℝ) ^ ((m + 1) * D) = (2 : ℝ) ^ (m * D) * (2 : ℝ) ^ D := by
        rw [add_mul, one_mul, pow_add]
      rw [hpow, ← div_div, Finset.sum_div, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro ε' _
      have hle := hstep1 ε'
      calc (∑ j : Fin D, (c j ε') ^ 2) ^ (s / 2) / (2 : ℝ) ^ (m * D)
          ≤ (3 * ((∑ ε0 : Fin D → Bool, |∑ j : Fin D, rSign (ε0 j) * c j ε'| ^ s) /
              (2 : ℝ) ^ D)) / (2 : ℝ) ^ (m * D) := div_le_div_of_nonneg_right hle h2mD.le
        _ = 3 * ((∑ ε0 : Fin D → Bool, |∑ j : Fin D, rSign (ε0 j) * c j ε'| ^ s) /
              (2 : ℝ) ^ (m * D) / (2 : ℝ) ^ D) := by ring
    have hr : (1 : ℝ) ≤ 2 / s := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < s)]
      linarith
    have hmink := Lp_sum_le_sum_Lp (Finset.univ : Finset (Fin m → Fin D → Bool))
      (Finset.univ : Finset (Fin D)) hr (fun ε' j => |c j ε'| ^ s)
      (fun _ _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    have hmink_r : ∀ ε' : Fin m → Fin D → Bool, ∀ j : Fin D,
        (|c j ε'| ^ s) ^ (2 / s) = (c j ε') ^ 2 := by
      intro ε' j
      rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (by linarith : s ≠ 0),
        Real.rpow_two, sq_abs]
    simp_rw [hmink_r] at hmink
    rw [show 1 / (2 / s) = s / 2 by field_simp] at hmink
    have hmink_div :
        (∑ j : Fin D,
          ((∑ ε' : Fin m → Fin D → Bool, |c j ε'| ^ s) / (2 : ℝ) ^ (m * D)) ^ (2 / s)) ^
            (s / 2) ≤
          (∑ ε' : Fin m → Fin D → Bool, (∑ j : Fin D, (c j ε') ^ 2) ^ (s / 2)) /
            (2 : ℝ) ^ (m * D) := by
      have hfact :
          (∑ j : Fin D,
            ((∑ ε' : Fin m → Fin D → Bool, |c j ε'| ^ s) / (2 : ℝ) ^ (m * D)) ^ (2 / s)) ^
              (s / 2) =
            (∑ j : Fin D, (∑ ε' : Fin m → Fin D → Bool, |c j ε'| ^ s) ^ (2 / s)) ^ (s / 2) /
              (2 : ℝ) ^ (m * D) := by
        have hpull : ∀ j : Fin D,
            ((∑ ε' : Fin m → Fin D → Bool, |c j ε'| ^ s) / (2 : ℝ) ^ (m * D)) ^ (2 / s) =
              ((2 : ℝ) ^ (m * D)) ^ (-(2 / s)) *
                (∑ ε' : Fin m → Fin D → Bool, |c j ε'| ^ s) ^ (2 / s) := by
          intro j
          rw [div_eq_mul_inv, Real.mul_rpow (Finset.sum_nonneg fun _ _ =>
            Real.rpow_nonneg (abs_nonneg _) _) (inv_nonneg.mpr h2mD.le),
            Real.inv_rpow h2mD.le, ← Real.rpow_neg h2mD.le, mul_comm]
        simp_rw [hpull, ← Finset.mul_sum]
        rw [Real.mul_rpow (Real.rpow_nonneg h2mD.le _)
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
            Real.rpow_nonneg (abs_nonneg _) _) _),
          ← Real.rpow_mul h2mD.le]
        have hexp : -(2 / s) * (s / 2) = -1 := by
          have hs0 : s ≠ 0 := by linarith
          field_simp
        rw [hexp, Real.rpow_neg_one, inv_mul_eq_div]
      rw [hfact]
      exact div_le_div_of_nonneg_right hmink h2mD.le
    have hih : ∀ j : Fin D,
        (∑ α' : Fin m → Fin D, (b (Fin.cons j α')) ^ 2) ≤
          ((3 : ℝ) ^ m) ^ (2 / s) *
            ((∑ ε' : Fin m → Fin D → Bool, |c j ε'| ^ s) / (2 : ℝ) ^ (m * D)) ^ (2 / s) := by
      intro j
      have h0 := khintchine_multi hs1 hs2 m (fun α' => b (Fin.cons j α'))
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _) h0
        (by positivity : 0 ≤ 2 / s)
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        show s / 2 * (2 / s) = 1 by field_simp, Real.rpow_one,
        Real.mul_rpow (by positivity)
          (div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) h2mD.le)]
        at hpow
      exact hpow
    have hsum_b :
        (∑ α : Fin (m + 1) → Fin D, (b α) ^ 2) ^ (s / 2) ≤
          (3 : ℝ) ^ m *
            (∑ j : Fin D,
              ((∑ ε' : Fin m → Fin D → Bool, |c j ε'| ^ s) /
                (2 : ℝ) ^ (m * D)) ^ (2 / s)) ^ (s / 2) := by
      have hrew : ∑ α : Fin (m + 1) → Fin D, (b α) ^ 2 =
          ∑ j : Fin D, ∑ α' : Fin m → Fin D, (b (Fin.cons j α')) ^ 2 := by
        rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
        rfl
      rw [hrew]
      have hle : ∑ j : Fin D, ∑ α' : Fin m → Fin D, (b (Fin.cons j α')) ^ 2 ≤
          ((3 : ℝ) ^ m) ^ (2 / s) *
            ∑ j : Fin D, ((∑ ε' : Fin m → Fin D → Bool, |c j ε'| ^ s) /
              (2 : ℝ) ^ (m * D)) ^ (2 / s) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hih j
      have hp := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hle
        (by linarith : 0 ≤ s / 2)
      rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
        (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg
          (div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) h2mD.le) _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ m),
        show 2 / s * (s / 2) = 1 by field_simp, Real.rpow_one] at hp
      exact hp
    calc (∑ α : Fin (m + 1) → Fin D, (b α) ^ 2) ^ (s / 2)
        ≤ (3 : ℝ) ^ m *
            (∑ j : Fin D,
              ((∑ ε' : Fin m → Fin D → Bool, |c j ε'| ^ s) /
                (2 : ℝ) ^ (m * D)) ^ (2 / s)) ^ (s / 2) := hsum_b
      _ ≤ (3 : ℝ) ^ m *
            ((∑ ε' : Fin m → Fin D → Bool, (∑ j : Fin D, (c j ε') ^ 2) ^ (s / 2)) /
              (2 : ℝ) ^ (m * D)) :=
          mul_le_mul_of_nonneg_left hmink_div (by positivity)
      _ ≤ (3 : ℝ) ^ m *
            (3 * ((∑ ε : Fin (m + 1) → Fin D → Bool,
              |∑ α : Fin (m + 1) → Fin D,
                (∏ l : Fin (m + 1), rSign (ε l (α l))) * b α| ^ s) /
              (2 : ℝ) ^ ((m + 1) * D))) :=
          mul_le_mul_of_nonneg_left havg1 (by positivity)
      _ = (3 : ℝ) ^ (m + 1) *
            ((∑ ε : Fin (m + 1) → Fin D → Bool,
              |∑ α : Fin (m + 1) → Fin D,
                (∏ l : Fin (m + 1), rSign (ε l (α l))) * b α| ^ s) /
              (2 : ℝ) ^ ((m + 1) * D)) := by rw [pow_succ]; ring

def finInsertEquiv {D m : ℕ} (k : Fin (m + 1)) :
    Fin D × (Fin m → Fin D) ≃ (Fin (m + 1) → Fin D) where
  toFun p := k.insertNth p.1 p.2
  invFun a := (a k, fun j => a (k.succAbove j))
  left_inv p := by
    ext
    · simp
    · simp
  right_inv a := by
    ext l
    by_cases h : l = k
    · subst h; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
      simp

lemma rpow_weighted_sum_le {ι : Type*} (s : Finset ι) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (pwt x : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ pwt i) (hsum : ∑ i ∈ s, pwt i = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, pwt i * (x i) ^ θ ≤ (∑ i ∈ s, pwt i * x i) ^ θ := by
  by_cases hθeq : θ = 1
  · subst hθeq
    simp only [Real.rpow_one]
    exact le_rfl
  have hθlt : θ < 1 := lt_of_le_of_ne hθ1 hθeq
  let P : ℝ := 1 / θ
  let Q : ℝ := 1 / (1 - θ)
  have hP_gt : 1 < P := by
    dsimp only [P]
    rw [one_lt_div hθ0]
    exact hθlt
  have hPQ : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hP_gt, ?_⟩
    dsimp only [P, Q]
    field_simp [hθ0.ne', (sub_pos.mpr hθlt).ne']
    ring
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg s
    (f := fun i => (pwt i) ^ θ * (x i) ^ θ) (g := fun i => (pwt i) ^ (1 - θ)) hPQ
    (fun i hi => mul_nonneg (Real.rpow_nonneg (hp i hi) _) (Real.rpow_nonneg (hx i hi) _))
    (fun i hi => Real.rpow_nonneg (hp i hi) _)
  have hlhs : ∑ i ∈ s, (pwt i) ^ θ * (x i) ^ θ * (pwt i) ^ (1 - θ) =
      ∑ i ∈ s, pwt i * (x i) ^ θ := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hpi : pwt i = 0
    · simp [hpi, Real.zero_rpow hθ0.ne']
    · have hpos : 0 < pwt i := lt_of_le_of_ne (hp i hi) (Ne.symm hpi)
      calc (pwt i) ^ θ * (x i) ^ θ * (pwt i) ^ (1 - θ)
          = ((pwt i) ^ θ * (pwt i) ^ (1 - θ)) * (x i) ^ θ := by ring
        _ = (pwt i) ^ (θ + (1 - θ)) * (x i) ^ θ := by rw [← Real.rpow_add hpos]
        _ = pwt i * (x i) ^ θ := by rw [add_sub_cancel, Real.rpow_one]
  have hfp : ∑ i ∈ s, ((pwt i) ^ θ * (x i) ^ θ) ^ P = ∑ i ∈ s, pwt i * x i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.mul_rpow (Real.rpow_nonneg (hp i hi) _) (Real.rpow_nonneg (hx i hi) _),
      ← Real.rpow_mul (hp i hi), ← Real.rpow_mul (hx i hi)]
    dsimp only [P]
    rw [mul_one_div_cancel hθ0.ne', Real.rpow_one, Real.rpow_one]
  have hgq : ∑ i ∈ s, ((pwt i) ^ (1 - θ)) ^ Q = 1 := by
    have hterm : ∑ i ∈ s, ((pwt i) ^ (1 - θ)) ^ Q = ∑ i ∈ s, pwt i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Real.rpow_mul (hp i hi)]
      dsimp only [Q]
      rw [mul_one_div_cancel (sub_pos.mpr hθlt).ne', Real.rpow_one]
    rw [hterm, hsum]
  rw [hlhs, hfp, hgq, Real.one_rpow, mul_one] at hH
  have h1P : 1 / P = θ := by dsimp only [P]; rw [one_div_one_div]
  rwa [h1P] at hH

lemma frobSq_le_of_mlin_bound_unit {D m : ℕ} (A : Tensor D (m + 1)) {B : ℝ}
    (hB0 : 0 ≤ B) (hF : frobSq A = 1)
    (hB : ∀ u : Fin (m + 1) → Fin D → ℝ,
      (∀ l : Fin (m + 1), u l ∈ Bp D (2 * ((m + 1 : ℕ) : ℝ))) → |mlin A u| ≤ B) :
    1 ≤ (9 : ℝ) ^ m * B ^ 2 := by
  let q : ℕ := m + 1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  let p0 : ℝ := 2 * (q : ℝ)
  have hp0_pos : 0 < p0 := by dsimp only [p0]; linarith
  let s : ℝ := (2 * (q : ℝ)) / (2 * (q : ℝ) - 1)
  have h2q1 : (1 : ℝ) ≤ 2 * (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  have hs1 : 1 ≤ s := by
    dsimp only [s]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hs2 : s ≤ 2 := by
    dsimp only [s]
    rw [div_le_iff₀ (by linarith)]
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_pos m
    linarith
  let θ : ℝ := s / 2
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp only [θ]; linarith
  let c : (Fin (m + 1) → Fin D) → ℝ := fun a => (A a) ^ 2
  have hc_nn : ∀ a, 0 ≤ c a := fun a => sq_nonneg (A a)
  have hc_sum : ∑ a : Fin (m + 1) → Fin D, c a = 1 := hF
  let M : Fin (m + 1) → Fin D → ℝ :=
    fun k i => ∑ α : Fin m → Fin D, c (k.insertNth i α)
  have hM_nn : ∀ k i, 0 ≤ M k i := fun k i => Finset.sum_nonneg fun _ _ => hc_nn _
  have hM_sum : ∀ k, ∑ i : Fin D, M k i = 1 := by
    intro k
    have h1 := Fintype.sum_prod_type (fun p : Fin D × (Fin m → Fin D) => c (finInsertEquiv k p))
    rw [Equiv.sum_comp (finInsertEquiv k) c] at h1
    exact h1.symm.trans hc_sum
  let w : Fin (m + 1) → Fin D → ℝ := fun k i => (M k i) ^ (1 / (q : ℝ))
  have hw_nn : ∀ k i, 0 ≤ w k i := fun k i => Real.rpow_nonneg (hM_nn k i) _
  have hw_pow : ∀ k i, (w k i) ^ q = M k i := by
    intro k i
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hM_nn k i), one_div_mul_cancel hq_pos.ne',
      Real.rpow_one]
  have hSk_le : ∀ k : Fin (m + 1),
      ∑ i : Fin D,
        (∑ α : Fin m → Fin D,
          c (k.insertNth i α) * ∏ j : Fin m, w (k.succAbove j) (α j)) ^ θ ≤
        (3 : ℝ) ^ m * B ^ s := by
    intro k
    have havg_le : ∀ ε : Fin m → Fin D → Bool,
        let y : Fin D → ℝ := fun i =>
          ∑ α : Fin m → Fin D, A (k.insertNth i α) *
            ∏ j : Fin m, (rSign (ε j (α j)) * Real.sqrt (w (k.succAbove j) (α j)))
        ∑ i : Fin D, |y i| ^ s ≤ B ^ s := by
      intro ε
      dsimp only
      set y : Fin D → ℝ := fun i =>
        ∑ α : Fin m → Fin D, A (k.insertNth i α) *
          ∏ j : Fin m, (rSign (ε j (α j)) * Real.sqrt (w (k.succAbove j) (α j)))
      set Ys : ℝ := ∑ i : Fin D, |y i| ^ s
      have hYs_nn : 0 ≤ Ys := Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
      by_cases hYs0 : Ys = 0
      · rw [hYs0]; exact Real.rpow_nonneg hB0 _
      have hYs_pos : 0 < Ys := lt_of_le_of_ne hYs_nn (Ne.symm hYs0)
      let uk : Fin D → ℝ := fun i =>
        (if 0 ≤ y i then 1 else -1) * |y i| ^ (s - 1) / Ys ^ (1 / p0)
      let uother : Fin m → Fin D → ℝ := fun j i =>
        rSign (ε j i) * Real.sqrt (w (k.succAbove j) i)
      let u : Fin (m + 1) → Fin D → ℝ := k.insertNth uk uother
      have hu_mem : ∀ l : Fin (m + 1), u l ∈ Bp D p0 := by
        intro l
        by_cases hlk : l = k
        · subst hlk
          change (∑ i : Fin D, |u l i| ^ p0) ≤ 1
          have hterm : ∀ i : Fin D, |u l i| ^ p0 = |y i| ^ s / Ys := by
            intro i
            have hul : u l i = uk i := by simp [u]
            rw [hul]
            dsimp only [uk]
            have hsign : |if 0 ≤ y i then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
            rw [abs_div, abs_mul, hsign, one_mul,
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              abs_of_pos (Real.rpow_pos_of_pos hYs_pos _),
              Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_pos_of_pos hYs_pos _).le,
              ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hYs_pos.le,
              one_div_mul_cancel hp0_pos.ne', Real.rpow_one]
            congr 2
            dsimp only [s, p0]
            have hne : 2 * (q : ℝ) - 1 ≠ 0 := by linarith
            field_simp
            ring
          simp_rw [hterm, ← Finset.sum_div]
          rw [div_self hYs_pos.ne']
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hlk
          change (∑ i : Fin D, |u (k.succAbove j) i| ^ p0) ≤ 1
          have hterm : ∀ i : Fin D, |u (k.succAbove j) i| ^ p0 = M (k.succAbove j) i := by
            intro i
            have hul : u (k.succAbove j) i = uother j i := by simp [u]
            rw [hul]
            dsimp only [uother]
            rw [abs_mul, rSign_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
              show p0 = ((2 * q : ℕ) : ℝ) by simp [p0], Real.rpow_natCast,
              pow_mul, Real.sq_sqrt (hw_nn _ _), hw_pow]
          simp_rw [hterm, hM_sum]
          exact le_rfl
      have hml : mlin A u = Ys ^ (1 / s) := by
        unfold mlin
        rw [← Equiv.sum_comp (finInsertEquiv k), Fintype.sum_prod_type]
        have hfact : ∀ i : Fin D,
            ∑ α : Fin m → Fin D, A (k.insertNth i α) *
                ∏ l : Fin (m + 1), u l (finInsertEquiv k (i, α) l) =
              y i * uk i := by
          intro i
          dsimp only [y]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro α _
          have hprod : ∏ l : Fin (m + 1), u l (finInsertEquiv k (i, α) l) =
              uk i * ∏ j : Fin m, uother j (α j) := by
            rw [Fin.prod_univ_succAbove _ k]
            simp [u, finInsertEquiv]
          rw [hprod]
          dsimp only [uother]
          ring
        change ∑ i : Fin D, ∑ α : Fin m → Fin D,
            A (k.insertNth i α) * ∏ l : Fin (m + 1), u l (finInsertEquiv k (i, α) l) = _
        simp_rw [hfact]
        have hterm : ∀ i : Fin D, y i * uk i = |y i| ^ s / Ys ^ (1 / p0) := by
          intro i
          dsimp only [uk]
          have hab : y i * (if 0 ≤ y i then (1 : ℝ) else -1) = |y i| := by
            split_ifs with h
            · rw [mul_one, abs_of_nonneg h]
            · rw [mul_neg, mul_one, abs_of_neg (lt_of_not_ge h)]
          rw [mul_div_assoc', ← mul_assoc, hab]
          congr 1
          by_cases hy0 : y i = 0
          · rw [hy0, abs_zero, zero_mul, Real.zero_rpow (by linarith)]
          · have hyp : 0 < |y i| := abs_pos.mpr hy0
            conv_lhs => arg 1; rw [← Real.rpow_one |y i|]
            rw [← Real.rpow_add hyp]
            congr 1; ring
        simp_rw [hterm, ← Finset.sum_div]
        change Ys / Ys ^ (1 / p0) = Ys ^ (1 / s)
        conv_lhs => arg 1; rw [← Real.rpow_one Ys]
        rw [← Real.rpow_sub hYs_pos]
        congr 1
        dsimp only [s, p0]
        have hne : 2 * (q : ℝ) ≠ 0 := by linarith
        field_simp
      have hbd := hB u hu_mem
      rw [hml, abs_of_pos (Real.rpow_pos_of_pos hYs_pos _)] at hbd
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hYs_nn _) hbd (by linarith : 0 ≤ s)
      rw [← Real.rpow_mul hYs_nn, one_div_mul_cancel (by linarith : s ≠ 0), Real.rpow_one] at hpow
      exact hpow
    have h2mD : (0 : ℝ) < (2 : ℝ) ^ (m * D) := by positivity
    have havg : ∑ i : Fin D,
        ((∑ ε : Fin m → Fin D → Bool,
          |∑ α : Fin m → Fin D,
            (∏ j : Fin m, rSign (ε j (α j))) *
              (A (k.insertNth i α) * ∏ j : Fin m, Real.sqrt (w (k.succAbove j) (α j)))| ^ s) /
          (2 : ℝ) ^ (m * D)) ≤ B ^ s := by
      rw [← Finset.sum_div, Finset.sum_comm, div_le_iff₀ h2mD]
      calc ∑ ε : Fin m → Fin D → Bool, ∑ i : Fin D,
              |∑ α : Fin m → Fin D, (∏ j : Fin m, rSign (ε j (α j))) *
                (A (k.insertNth i α) * ∏ j : Fin m, Real.sqrt (w (k.succAbove j) (α j)))| ^ s
          ≤ ∑ _ε : Fin m → Fin D → Bool, B ^ s := by
            apply Finset.sum_le_sum
            intro ε _
            have heq : ∀ i : Fin D,
                ∑ α : Fin m → Fin D, (∏ j : Fin m, rSign (ε j (α j))) *
                  (A (k.insertNth i α) * ∏ j : Fin m, Real.sqrt (w (k.succAbove j) (α j))) =
                ∑ α : Fin m → Fin D, A (k.insertNth i α) *
                  ∏ j : Fin m, (rSign (ε j (α j)) * Real.sqrt (w (k.succAbove j) (α j))) := by
              intro i
              apply Finset.sum_congr rfl
              intro α _
              rw [Finset.prod_mul_distrib]
              ring
            simp_rw [heq]
            exact havg_le ε
        _ = B ^ s * (2 : ℝ) ^ (m * D) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat]
            rw [← pow_mul, mul_comm D m, mul_comm]
    calc ∑ i : Fin D,
            (∑ α : Fin m → Fin D,
              c (k.insertNth i α) * ∏ j : Fin m, w (k.succAbove j) (α j)) ^ θ
        ≤ ∑ i : Fin D,
            (3 : ℝ) ^ m *
              ((∑ ε : Fin m → Fin D → Bool,
                |∑ α : Fin m → Fin D, (∏ j : Fin m, rSign (ε j (α j))) *
                  (A (k.insertNth i α) *
                    ∏ j : Fin m, Real.sqrt (w (k.succAbove j) (α j)))| ^ s) /
                (2 : ℝ) ^ (m * D)) := by
          apply Finset.sum_le_sum
          intro i _
          have hkh := khintchine_multi hs1 hs2 m (fun α =>
            A (k.insertNth i α) * ∏ j : Fin m, Real.sqrt (w (k.succAbove j) (α j)))
          have hsq : ∀ α : Fin m → Fin D,
              (A (k.insertNth i α) * ∏ j : Fin m, Real.sqrt (w (k.succAbove j) (α j))) ^ 2 =
                c (k.insertNth i α) * ∏ j : Fin m, w (k.succAbove j) (α j) := by
            intro α
            rw [mul_pow, ← Finset.prod_pow]
            congr 1
            apply Finset.prod_congr rfl
            intro j _
            exact Real.sq_sqrt (hw_nn _ _)
          simp_rw [hsq] at hkh
          exact hkh
      _ = (3 : ℝ) ^ m * ∑ i : Fin D,
            ((∑ ε : Fin m → Fin D → Bool,
              |∑ α : Fin m → Fin D, (∏ j : Fin m, rSign (ε j (α j))) *
                (A (k.insertNth i α) *
                  ∏ j : Fin m, Real.sqrt (w (k.succAbove j) (α j)))| ^ s) /
              (2 : ℝ) ^ (m * D)) := by rw [← Finset.mul_sum]
      _ ≤ (3 : ℝ) ^ m * B ^ s := mul_le_mul_of_nonneg_left havg (by positivity)
  let f : Fin (m + 1) → (Fin (m + 1) → Fin D) → ℝ := fun k a =>
    if c a = 0 then 0
    else (∏ j : Fin m, (w (k.succAbove j) (a (k.succAbove j))) ^ θ) /
      (w k (a k)) ^ ((m : ℝ) * θ)
  have hf_pos : ∀ k a, c a ≠ 0 → 0 < f k a := by
    intro k a hca
    have hca_pos : 0 < c a := lt_of_le_of_ne (hc_nn a) (Ne.symm hca)
    have hw_pos : ∀ l : Fin (m + 1), 0 < w l (a l) := by
      intro l
      have hMl : c a ≤ M l (a l) := by
        dsimp only [M]
        have hmem : (fun j : Fin m => a (l.succAbove j)) ∈ Finset.univ := Finset.mem_univ _
        have heq : l.insertNth (a l) (fun j : Fin m => a (l.succAbove j)) = a :=
          (finInsertEquiv l).right_inv a
        have hle := Finset.single_le_sum (f := fun α => c (l.insertNth (a l) α))
          (fun _ _ => hc_nn _) hmem
        rwa [heq] at hle
      exact Real.rpow_pos_of_pos (lt_of_lt_of_le hca_pos hMl) _
    dsimp only [f]
    rw [ite_eq_right (fun h => (hca h).elim)]
    exact div_pos (Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hw_pos _) _)
      (Real.rpow_pos_of_pos (hw_pos k) _)
  have hf_nn : ∀ k a, 0 ≤ f k a := by
    intro k a
    by_cases hca : c a = 0
    · simp [f, hca]
    · exact (hf_pos k a hca).le
  have hprod_f : ∀ a, c a ≠ 0 → ∏ k : Fin (m + 1), f k a = 1 := by
    intro a hca
    have hca_pos : 0 < c a := lt_of_le_of_ne (hc_nn a) (Ne.symm hca)
    have hw_pos : ∀ l : Fin (m + 1), 0 < w l (a l) := by
      intro l
      have hMl : c a ≤ M l (a l) := by
        dsimp only [M]
        have heq : l.insertNth (a l) (fun j : Fin m => a (l.succAbove j)) = a :=
          (finInsertEquiv l).right_inv a
        have hle := Finset.single_le_sum (f := fun α => c (l.insertNth (a l) α))
          (fun _ _ => hc_nn _) (Finset.mem_univ (fun j : Fin m => a (l.succAbove j)))
        rwa [heq] at hle
      exact Real.rpow_pos_of_pos (lt_of_lt_of_le hca_pos hMl) _
    have hnum : ∀ k : Fin (m + 1),
        f k a = (∏ l : Fin (m + 1), (w l (a l)) ^ θ) /
          ((w k (a k)) ^ θ * (w k (a k)) ^ ((m : ℝ) * θ)) := by
      intro k
      dsimp only [f]
      rw [ite_eq_right (fun h => (hca h).elim),
        Fin.prod_univ_succAbove (fun l => (w l (a l)) ^ θ) k]
      have hne : (w k (a k)) ^ θ ≠ 0 := (Real.rpow_pos_of_pos (hw_pos k) _).ne'
      field_simp
    simp_rw [hnum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hden : ∀ k : Fin (m + 1),
        (w k (a k)) ^ θ * (w k (a k)) ^ ((m : ℝ) * θ) = ((w k (a k)) ^ θ) ^ (m + 1) := by
      intro k
      rw [← Real.rpow_add (hw_pos k), ← Real.rpow_natCast, ← Real.rpow_mul (hw_pos k).le]
      congr 1
      push_cast
      ring
    simp_rw [hden]
    rw [Finset.prod_pow]
    exact div_self (pow_ne_zero (m + 1)
      (Finset.prod_pos fun l _ => Real.rpow_pos_of_pos (hw_pos l) _).ne')
  let Z : Fin (m + 1) → ℝ := fun k => ∑ a : Fin (m + 1) → Fin D, c a * f k a
  have hZ_le : ∀ k : Fin (m + 1), Z k ≤ (3 : ℝ) ^ m * B ^ s := by
    intro k
    refine (le_trans ?_ (hSk_le k))
    dsimp only [Z]
    rw [← Equiv.sum_comp (finInsertEquiv k), Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro i _
    by_cases hMi : M k i = 0
    · have hci : ∀ α : Fin m → Fin D, c (k.insertNth i α) = 0 := by
        intro α
        have hle := Finset.single_le_sum (f := fun β => c (k.insertNth i β))
          (fun _ _ => hc_nn _) (Finset.mem_univ α)
        exact le_antisymm (hle.trans_eq hMi) (hc_nn _)
      have hz : ∑ α : Fin m → Fin D, c (k.insertNth i α) * f k (k.insertNth i α) = 0 :=
        Finset.sum_eq_zero fun α _ => by rw [hci α, zero_mul]
      change ∑ α : Fin m → Fin D, c (k.insertNth i α) * f k (k.insertNth i α) ≤ _
      rw [hz]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (hc_nn _) (Finset.prod_nonneg fun _ _ => hw_nn _ _)) _
    · have hMi_pos : 0 < M k i := lt_of_le_of_ne (hM_nn k i) (Ne.symm hMi)
      have hwi_pos : 0 < w k i := Real.rpow_pos_of_pos hMi_pos _
      let pwt : (Fin m → Fin D) → ℝ := fun α => c (k.insertNth i α) / M k i
      have hpwt_nn : ∀ α ∈ (Finset.univ : Finset (Fin m → Fin D)), 0 ≤ pwt α :=
        fun α _ => div_nonneg (hc_nn _) hMi_pos.le
      have hpwt_sum : ∑ α : Fin m → Fin D, pwt α = 1 := by
        dsimp only [pwt]
        rw [← Finset.sum_div]
        exact div_self hMi_pos.ne'
      have hjensen := rpow_weighted_sum_le Finset.univ hθ0 hθ1 pwt
        (fun α : Fin m → Fin D => ∏ j : Fin m, w (k.succAbove j) (α j))
        hpwt_nn hpwt_sum
        (fun α _ => Finset.prod_nonneg fun j _ => hw_nn (k.succAbove j) (α j))
      have hmul := mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hMi_pos.le θ)
      have hrhs : (M k i) ^ θ *
          (∑ α : Fin m → Fin D, pwt α * ∏ j : Fin m, w (k.succAbove j) (α j)) ^ θ =
          (∑ α : Fin m → Fin D, c (k.insertNth i α) *
            ∏ j : Fin m, w (k.succAbove j) (α j)) ^ θ := by
        rw [← Real.mul_rpow hMi_pos.le (Finset.sum_nonneg fun _ _ =>
          mul_nonneg (hpwt_nn _ (Finset.mem_univ _))
            (Finset.prod_nonneg fun _ _ => hw_nn _ _)),
          Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro α _
        dsimp only [pwt]
        rw [← mul_assoc, mul_div_cancel₀ _ hMi_pos.ne']
      rw [hrhs] at hmul
      refine le_trans ?_ hmul
      rw [Finset.mul_sum]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro α _
      change c (k.insertNth i α) * f k (k.insertNth i α) =
        (M k i) ^ θ * (pwt α * (∏ j : Fin m, w (k.succAbove j) (α j)) ^ θ)
      by_cases hca : c (k.insertNth i α) = 0
      · simp [hca, pwt]
      · dsimp only [f, pwt]
        rw [ite_eq_right (fun h => (hca h).elim), Fin.insertNth_apply_same]
        have hprod_eq :
            ∏ j : Fin m,
                (w (k.succAbove j) (k.insertNth (α := fun _ => Fin D) i α (k.succAbove j))) ^ θ =
              (∏ j : Fin m, w (k.succAbove j) (α j)) ^ θ := by
          rw [finset_prod_rpow _ _ _ (fun j _ => hw_nn _ _)]
          apply Finset.prod_congr rfl
          intro j _
          rw [Fin.insertNth_apply_succAbove]
        rw [hprod_eq]
        have hM_rel : (M k i) ^ θ / M k i = ((w k i) ^ ((m : ℝ) * θ))⁻¹ := by
          conv_lhs => arg 2; rw [← Real.rpow_one (M k i)]
          rw [← Real.rpow_sub hMi_pos, ← hw_pow k i, ← Real.rpow_natCast,
            ← Real.rpow_mul hwi_pos.le, ← Real.rpow_neg hwi_pos.le]
          congr 1
          dsimp only [θ, s, q]
          push_cast
          have h1 : 2 * ((m : ℝ) + 1) - 1 = 2 * (m : ℝ) + 1 := by ring
          rw [h1]
          have hne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
          field_simp
          ring
        calc c (k.insertNth i α) *
              ((∏ j : Fin m, w (k.succAbove j) (α j)) ^ θ / (w k i) ^ ((m : ℝ) * θ))
            = c (k.insertNth i α) * ((w k i) ^ ((m : ℝ) * θ))⁻¹ *
                (∏ j : Fin m, w (k.succAbove j) (α j)) ^ θ := by ring
          _ = c (k.insertNth i α) * ((M k i) ^ θ / M k i) *
                (∏ j : Fin m, w (k.succAbove j) (α j)) ^ θ := by rw [← hM_rel]
          _ = (M k i) ^ θ * (c (k.insertNth i α) / M k i *
                (∏ j : Fin m, w (k.succAbove j) (α j)) ^ θ) := by ring
  have hZ_pos : ∀ k : Fin (m + 1), 0 < Z k := by
    intro k
    have hex : ∃ a : Fin (m + 1) → Fin D, c a ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ a : Fin (m + 1) → Fin D, c a = 0 := Finset.sum_eq_zero fun a _ => hall a
      linarith
    obtain ⟨a0, ha0⟩ := hex
    have hterm_pos : 0 < c a0 * f k a0 :=
      mul_pos (lt_of_le_of_ne (hc_nn a0) (Ne.symm ha0)) (hf_pos k a0 ha0)
    have hle := Finset.single_le_sum (f := fun a => c a * f k a)
      (fun a _ => mul_nonneg (hc_nn a) (hf_nn k a)) (Finset.mem_univ a0)
    exact lt_of_lt_of_le hterm_pos hle
  have hprodZ_pos : 0 < ∏ k : Fin (m + 1), Z k := Finset.prod_pos fun k _ => hZ_pos k
  have hamgm : (∏ k : Fin (m + 1), Z k) ^ (-(1 / (q : ℝ))) ≤ 1 := by
    have hstep : ∀ a : Fin (m + 1) → Fin D,
        c a * (∏ k : Fin (m + 1), Z k) ^ (-(1 / (q : ℝ))) ≤
          (1 / (q : ℝ)) * ∑ k : Fin (m + 1), c a * (f k a / Z k) := by
      intro a
      by_cases hca : c a = 0
      · simp [hca]
      · have hgm := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
          (w := fun _ : Fin (m + 1) => 1 / (q : ℝ))
          (z := fun k : Fin (m + 1) => f k a / Z k)
          (fun _ _ => by positivity)
          (by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_one_div_cancel hq_pos.ne')
          (fun k _ => div_nonneg (hf_nn k a) (hZ_pos k).le)
        have hlhs : ∏ k : Fin (m + 1), (f k a / Z k) ^ (1 / (q : ℝ)) =
            (∏ k : Fin (m + 1), Z k) ^ (-(1 / (q : ℝ))) := by
          rw [← finset_prod_rpow _ _ _ (fun k _ => div_nonneg (hf_nn k a) (hZ_pos k).le),
            Finset.prod_div_distrib, hprod_f a hca, one_div,
            Real.inv_rpow hprodZ_pos.le, ← Real.rpow_neg hprodZ_pos.le]
        rw [hlhs, ← Finset.mul_sum] at hgm
        have hmul := mul_le_mul_of_nonneg_left hgm (hc_nn a)
        calc c a * (∏ k : Fin (m + 1), Z k) ^ (-(1 / (q : ℝ)))
            ≤ c a * ((1 / (q : ℝ)) * ∑ k : Fin (m + 1), f k a / Z k) := hmul
          _ = (1 / (q : ℝ)) * ∑ k : Fin (m + 1), c a * (f k a / Z k) := by
              rw [← mul_assoc, mul_comm (c a), mul_assoc, Finset.mul_sum]
    calc (∏ k : Fin (m + 1), Z k) ^ (-(1 / (q : ℝ)))
        = (∑ a : Fin (m + 1) → Fin D, c a) * (∏ k : Fin (m + 1), Z k) ^ (-(1 / (q : ℝ))) := by
          rw [hc_sum, one_mul]
      _ = ∑ a : Fin (m + 1) → Fin D, c a * (∏ k : Fin (m + 1), Z k) ^ (-(1 / (q : ℝ))) := by
          rw [Finset.sum_mul]
      _ ≤ ∑ a : Fin (m + 1) → Fin D, (1 / (q : ℝ)) * ∑ k : Fin (m + 1), c a * (f k a / Z k) :=
          Finset.sum_le_sum fun a _ => hstep a
      _ = (1 / (q : ℝ)) * ∑ k : Fin (m + 1), (∑ a : Fin (m + 1) → Fin D, c a * f k a) / Z k := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ = (1 / (q : ℝ)) * ∑ _k : Fin (m + 1), (1 : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          exact div_self (hZ_pos k).ne'
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          exact one_div_mul_cancel hq_pos.ne'
  have hone_le_prodZ : 1 ≤ ∏ k : Fin (m + 1), Z k := by
    by_contra hlt
    push Not at hlt
    have hinv : (1 : ℝ) < (∏ k : Fin (m + 1), Z k)⁻¹ :=
      (one_lt_inv₀ hprodZ_pos).mpr hlt
    have hpow : (1 : ℝ) < ((∏ k : Fin (m + 1), Z k)⁻¹) ^ (1 / (q : ℝ)) :=
      Real.one_lt_rpow hinv (by positivity)
    rw [Real.inv_rpow hprodZ_pos.le, ← Real.rpow_neg hprodZ_pos.le] at hpow
    linarith
  have hprodZ_le : ∏ k : Fin (m + 1), Z k ≤ ((3 : ℝ) ^ m * B ^ s) ^ (m + 1) := by
    calc ∏ k : Fin (m + 1), Z k
        ≤ ∏ _k : Fin (m + 1), ((3 : ℝ) ^ m * B ^ s) :=
          finset_prod_le_prod Finset.univ Z (fun _ => (3 : ℝ) ^ m * B ^ s)
            (fun k _ => (hZ_pos k).le) (fun k _ => hZ_le k)
      _ = ((3 : ℝ) ^ m * B ^ s) ^ (m + 1) := by simp
  have h1_le_pow : (1 : ℝ) ≤ ((3 : ℝ) ^ m * B ^ s) ^ (m + 1) := hone_le_prodZ.trans hprodZ_le
  have h1_le : (1 : ℝ) ≤ (3 : ℝ) ^ m * B ^ s := by
    by_contra hlt
    push Not at hlt
    have hpow : ((3 : ℝ) ^ m * B ^ s) ^ (m + 1) < 1 ^ (m + 1) :=
      pow_lt_pow_left₀ hlt (by positivity) (Nat.succ_ne_zero m)
    rw [one_pow] at hpow
    linarith
  have hraise := Real.rpow_le_rpow zero_le_one h1_le (by positivity : (0 : ℝ) ≤ 2 / s)
  rw [Real.one_rpow, Real.mul_rpow (by positivity) (Real.rpow_nonneg hB0 _),
    ← Real.rpow_mul hB0, mul_div_cancel₀ _ (by linarith : s ≠ 0), Real.rpow_two] at hraise
  have h3pow : ((3 : ℝ) ^ m) ^ (2 / s) ≤ (9 : ℝ) ^ m := by
    have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h2s : 2 / s ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < s)]
      linarith
    calc ((3 : ℝ) ^ m) ^ (2 / s)
        ≤ ((3 : ℝ) ^ m) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h3ge h2s
      _ = (9 : ℝ) ^ m := by
          rw [Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
          norm_num
  exact hraise.trans (mul_le_mul_of_nonneg_right h3pow (sq_nonneg B))

lemma frobSq_le_of_mlin_bound {D m : ℕ} (A : Tensor D (m + 1)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u : Fin (m + 1) → Fin D → ℝ,
      (∀ l : Fin (m + 1), u l ∈ Bp D (2 * ((m + 1 : ℕ) : ℝ))) → |mlin A u| ≤ B) :
    frobSq A ≤ (9 : ℝ) ^ m * B ^ 2 := by
  by_cases hF0 : frobSq A = 0
  · rw [hF0]; positivity
  have hF_pos : 0 < frobSq A := lt_of_le_of_ne (frobSq_nonneg A) (Ne.symm hF0)
  let N : ℝ := Real.sqrt (frobSq A)
  have hN_pos : 0 < N := Real.sqrt_pos.mpr hF_pos
  have hN_sq : N ^ 2 = frobSq A := Real.sq_sqrt hF_pos.le
  let A' : Tensor D (m + 1) := fun a => N⁻¹ * A a
  have hF' : frobSq A' = 1 := by
    unfold frobSq
    dsimp only [A']
    simp_rw [mul_pow, ← Finset.mul_sum]
    change (N⁻¹) ^ 2 * frobSq A = 1
    rw [inv_pow, hN_sq, inv_mul_cancel₀ hF_pos.ne']
  have hB' : ∀ u : Fin (m + 1) → Fin D → ℝ,
      (∀ l : Fin (m + 1), u l ∈ Bp D (2 * ((m + 1 : ℕ) : ℝ))) → |mlin A' u| ≤ B / N := by
    intro u hu
    have hml : mlin A' u = N⁻¹ * mlin A u := by
      unfold mlin
      dsimp only [A']
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [hml, abs_mul, abs_of_pos (inv_pos.mpr hN_pos), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hB u hu) hN_pos.le
  have hunit := frobSq_le_of_mlin_bound_unit A' (div_nonneg hB0 hN_pos.le) hF' hB'
  rw [div_pow, hN_sq] at hunit
  have hmul := mul_le_mul_of_nonneg_right hunit hF_pos.le
  rw [one_mul, mul_div_assoc', div_mul_cancel₀ _ hF_pos.ne'] at hmul
  exact hmul

def splitEquiv {q r : ℕ} (hq : q ≤ r) : Fin q ⊕ Fin (r - q) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hq))

def mergeIdx {D q r : ℕ} (hq : q ≤ r) (b : Fin q → Fin D) (c : Fin (r - q) → Fin D) :
    Fin r → Fin D :=
  Sum.elim b c ∘ (splitEquiv hq).symm

def contract {D r : ℕ} (T : Tensor D r) (x : Fin D → ℝ) {q : ℕ} (hq : q ≤ r) : Tensor D q :=
  fun b => ∑ c : Fin (r - q) → Fin D, T (mergeIdx hq b c) * ∏ j : Fin (r - q), x (c j)

lemma contract_symmetric {D r q : ℕ} {T : Tensor D r} (hT : Symmetric T) (x : Fin D → ℝ)
    (hq : q ≤ r) : Symmetric (contract T x hq) := by
  intro σ b
  unfold contract
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  let τ : Equiv.Perm (Fin r) :=
    (splitEquiv hq).symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin (r - q)))).trans (splitEquiv hq))
  have hcomp : mergeIdx hq (b ∘ σ) c = mergeIdx hq b c ∘ τ := by
    ext l
    dsimp only [mergeIdx, τ, Function.comp_apply, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    cases h : (splitEquiv hq).symm l with
    | inl j => simp
    | inr j => simp
  rw [hcomp, hT τ]

lemma contract_diagFree {D r q : ℕ} {T : Tensor D r} (hT : DiagFree T) (x : Fin D → ℝ)
    (hq : q ≤ r) : DiagFree (contract T x hq) := by
  intro b hni
  unfold contract
  apply Finset.sum_eq_zero
  intro c _
  have hni' : ¬ Function.Injective (mergeIdx hq b c) := by
    intro hinj
    apply hni
    intro i j hij
    have h1 := hinj (a₁ := splitEquiv hq (Sum.inl i)) (a₂ := splitEquiv hq (Sum.inl j))
    have heq : mergeIdx hq b c (splitEquiv hq (Sum.inl i)) =
        mergeIdx hq b c (splitEquiv hq (Sum.inl j)) := by
      simp [mergeIdx, hij]
    have h2 := (splitEquiv hq).injective (h1 heq)
    exact Sum.inl.inj h2
  rw [hT _ hni', zero_mul]

lemma mlin_contract {D r q : ℕ} (T : Tensor D r) (x : Fin D → ℝ) (hq : q ≤ r)
    (u : Fin q → Fin D → ℝ) :
    mlin (contract T x hq) u =
      mlin T (Sum.elim u (fun _ => x) ∘ (splitEquiv hq).symm) := by
  let e : (Fin q → Fin D) × (Fin (r - q) → Fin D) ≃ (Fin r → Fin D) :=
    { toFun := fun bc => mergeIdx hq bc.1 bc.2
      invFun := fun a =>
        (fun j => a (splitEquiv hq (Sum.inl j)), fun j => a (splitEquiv hq (Sum.inr j)))
      left_inv := fun ⟨b, c⟩ => by
        ext j <;> simp [mergeIdx]
      right_inv := fun a => by
        ext l
        dsimp only [mergeIdx, Function.comp_apply]
        cases h : (splitEquiv hq).symm l with
        | inl j =>
          have hl : l = splitEquiv hq (Sum.inl j) := by
            rw [← h, Equiv.apply_symm_apply]
          simp [hl]
        | inr j =>
          have hl : l = splitEquiv hq (Sum.inr j) := by
            rw [← h, Equiv.apply_symm_apply]
          simp [hl] }
  unfold mlin contract
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  have hprod :
      ∏ l : Fin r, (Sum.elim u (fun _ => x) ∘ (splitEquiv hq).symm) l (e (b, c) l) =
        (∏ j : Fin q, u j (b j)) * (∏ j : Fin (r - q), x (c j)) := by
    rw [← Equiv.prod_comp (splitEquiv hq), Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl
      intro j _
      simp [e, mergeIdx]
    · apply Finset.prod_congr rfl
      intro j _
      simp [e, mergeIdx]
  rw [hprod]
  dsimp only [e, Equiv.coe_fn_mk]
  ring

lemma frobSq_contract_le {D r q : ℕ} {p : ℝ} (hp : 2 * (r : ℝ) ≤ p) (hr : 0 < r)
    (hq1 : 1 ≤ q) (hqr : q ≤ r) {T : Tensor D r} (hT : Symmetric T) {x : Fin D → ℝ}
    (hx : x ∈ Bp D p) :
    frobSq (contract T x hqr) ≤ (3 : ℝ) ^ (2 * r) * (r : ℝ) ^ (2 * r) * injNorm p T ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hp1 : 1 ≤ p := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hp0 : 0 < p := by linarith
  have h2q_le : 2 * ((m + 1 : ℕ) : ℝ) ≤ p := by
    have : ((m + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqr
    linarith
  have hB0 : 0 ≤ (r : ℝ) ^ r * injNorm p T :=
    mul_nonneg (by positivity) (injNorm_nonneg hp0 T)
  have hbd : ∀ u : Fin (m + 1) → Fin D → ℝ,
      (∀ l : Fin (m + 1), u l ∈ Bp D (2 * ((m + 1 : ℕ) : ℝ))) →
      |mlin (contract T x hqr) u| ≤ (r : ℝ) ^ r * injNorm p T := by
    intro u hu
    rw [mlin_contract]
    have hmem : ∀ l : Fin r, (Sum.elim u (fun _ => x) ∘ (splitEquiv hqr).symm) l ∈ Bp D p := by
      intro l
      dsimp only [Function.comp_apply]
      cases h : (splitEquiv hqr).symm l with
      | inl j =>
        exact mem_Bp_of_le_exp (by positivity) h2q_le (hu j)
      | inr j => exact hx
    have hpol := abs_mlin_le hp1 hr hT hmem
    have hfac : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    nlinarith [abs_nonneg (mlin T (Sum.elim u (fun _ => x) ∘ (splitEquiv hqr).symm))]
  have hf := frobSq_le_of_mlin_bound (contract T x hqr) hB0 hbd
  have h9le : (9 : ℝ) ^ m ≤ (3 : ℝ) ^ (2 * r) := by
    have h9eq : (9 : ℝ) ^ m = (3 : ℝ) ^ (2 * m) := by
      rw [pow_mul]; norm_num
    rw [h9eq]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc frobSq (contract T x hqr)
      ≤ (9 : ℝ) ^ m * ((r : ℝ) ^ r * injNorm p T) ^ 2 := hf
    _ ≤ (3 : ℝ) ^ (2 * r) * ((r : ℝ) ^ r * injNorm p T) ^ 2 :=
        mul_le_mul_of_nonneg_right h9le (sq_nonneg _)
    _ = (3 : ℝ) ^ (2 * r) * (r : ℝ) ^ (2 * r) * injNorm p T ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm r 2]; ring

lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_finset_prod' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integrable_finset_sum' {X ι : Type*} [MeasurableSpace X] {μ : Measure X} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_finset_sum' {X ι : Type*} [MeasurableSpace X] {μ : Measure X} (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

lemma continuous_sum_abs_rpow {D : ℕ} {p : ℝ} (hp : 0 < p) :
    Continuous (fun x : Fin D → ℝ => ∑ j : Fin D, |x j| ^ p) :=
  continuous_finset_sum' Finset.univ (fun j (x : Fin D → ℝ) => |x j| ^ p) fun j _ =>
    (continuous_abs.comp (continuous_apply j)).rpow_const (fun _ => Or.inr hp.le)

lemma continuous_diag {D r : ℕ} (T : Tensor D r) :
    Continuous (fun x : Fin D → ℝ => diag T x) := by
  unfold diag
  exact continuous_finset_sum' Finset.univ
    (fun a (x : Fin D → ℝ) => T a * ∏ j : Fin r, x (a j)) fun a _ =>
    continuous_const.mul (continuous_finset_prod' Finset.univ
      (fun j (x : Fin D → ℝ) => x (a j)) fun j _ => continuous_apply (a j))

lemma continuous_dNat {D r n : ℕ} (T : Fin n → Tensor D r) (x : Fin D → ℝ) :
    Continuous (fun y : Fin D → ℝ =>
      Real.sqrt (∑ i : Fin n, (diag (T i) x - diag (T i) y) ^ 2)) :=
  Real.continuous_sqrt.comp (continuous_finset_sum' Finset.univ
    (fun i (y : Fin D → ℝ) => (diag (T i) x - diag (T i) y) ^ 2) fun i _ =>
    (continuous_const.sub (continuous_diag (T i))).pow 2)

lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h1 : (∑ i ∈ s, f i) ^ 2 ≤ (∑ i ∈ s, |f i|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs f s) 2
  have h2 := rpow_sum_le_card_rpow_sum s (f := fun i => |f i|) (p := 2) (by norm_num)
    (fun _ _ => abs_nonneg _)
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h21, Real.rpow_one, Real.rpow_two] at h2
  have hsum : ∑ i ∈ s, |f i| ^ (2 : ℝ) = ∑ i ∈ s, (f i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.rpow_two, sq_abs]
  rw [hsum] at h2
  exact h1.trans h2

lemma isClosed_Bp {D : ℕ} {p : ℝ} (hp : 0 < p) : IsClosed (Bp D p) :=
  isClosed_Iic.preimage (continuous_sum_abs_rpow hp)

lemma measurableSet_Bp {D : ℕ} {p : ℝ} (hp : 0 < p) : MeasurableSet (Bp D p) :=
  (isClosed_Bp hp).measurableSet

lemma volume_Bp_pos {D : ℕ} {p : ℝ} (hD : 0 < D) (hp : 0 < p) :
    0 < volume (Bp D p) := by
  let a : ℝ := (D : ℝ) ^ (-(1 / p))
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hD_pos _
  have hsub : Set.univ.pi (fun _ : Fin D => Set.Icc (-a) a) ⊆ Bp D p := by
    intro x hx
    change (∑ j : Fin D, |x j| ^ p) ≤ 1
    have hap : a ^ p = (D : ℝ)⁻¹ := by
      dsimp only [a]
      rw [← Real.rpow_mul hD_pos.le, neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]
    calc ∑ j : Fin D, |x j| ^ p
        ≤ ∑ _j : Fin D, a ^ p := by
          apply Finset.sum_le_sum
          intro j _
          exact Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr (hx j (Set.mem_univ j))) hp.le
      _ = 1 := by simp [hap, mul_inv_cancel₀ hD_pos.ne']
  have hbox : 0 < volume (Set.univ.pi (fun _ : Fin D => Set.Icc (-a) a)) := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) D
  exact lt_of_lt_of_le hbox (measure_mono hsub)

lemma volume_Bp_lt_top {D : ℕ} {p : ℝ} (hp : 0 < p) :
    volume (Bp D p) < ⊤ := by
  have hsub : Bp D p ⊆ Set.univ.pi (fun _ : Fin D => Set.Icc (-1 : ℝ) 1) := by
    intro x hx j _
    exact abs_le.mp (abs_le_one_of_mem_Bp hp hx j)
  have hbox : volume (Set.univ.pi (fun _ : Fin D => Set.Icc (-1 : ℝ) 1)) < ⊤ := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt (measure_mono hsub) hbox

lemma integrableOn_Bp_of_bound {D : ℕ} {p : ℝ} (hp : 0 < p) {f : (Fin D → ℝ) → ℝ}
    (hf : Continuous f) (C : ℝ) (hC : ∀ b ∈ Bp D p, |f b| ≤ C) :
    IntegrableOn f (Bp D p) volume := by
  have : IsFiniteMeasure (volume.restrict (Bp D p)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using volume_Bp_lt_top hp⟩
  refine MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Bp hp)] with b hb
  simpa [Real.norm_eq_abs] using hC b hb

lemma finset_prod_le_one_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 :=
  (Finset.prod_induction f (fun y : ℝ => 0 ≤ y ∧ y ≤ 1)
    (fun _ _ ha hb => ⟨mul_nonneg ha.1 hb.1,
      (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans (by norm_num)⟩)
    ⟨zero_le_one, le_rfl⟩ (fun i hi => ⟨h0 i hi, h1 i hi⟩)).2

lemma abs_diag_le_on_box {D r : ℕ} (T : Tensor D r) {M : ℝ} (_hM : 0 ≤ M)
    {x : Fin D → ℝ} (hx : ∀ j : Fin D, |x j| ≤ M) :
    |diag T x| ≤ (∑ a : Fin r → Fin D, |T a|) * M ^ r := by
  unfold diag
  calc |∑ a : Fin r → Fin D, T a * ∏ j : Fin r, x (a j)|
      ≤ ∑ a : Fin r → Fin D, |T a * ∏ j : Fin r, x (a j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin r → Fin D, |T a| * M ^ r := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul, Finset.abs_prod]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc ∏ j : Fin r, |x (a j)|
            ≤ ∏ _j : Fin r, M :=
              finset_prod_le_prod Finset.univ (fun j => |x (a j)|) (fun _ => M)
                (fun _ _ => abs_nonneg _) (fun j _ => hx (a j))
          _ = M ^ r := by simp
    _ = (∑ a : Fin r → Fin D, |T a|) * M ^ r := (Finset.sum_mul _ _ _).symm

lemma volume_Bp_toReal_pos {D : ℕ} {p : ℝ} (hD : 0 < D) (hp : 0 < p) :
    0 < (volume (Bp D p)).toReal :=
  ENNReal.toReal_pos (volume_Bp_pos hD hp).ne' (volume_Bp_lt_top hp).ne

lemma map_neg_volume_real :
    Measure.map (Neg.neg : ℝ → ℝ) volume = volume := by
  symm
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [Measure.map_apply measurable_neg measurableSet_Ioc]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioc a b = Set.Ico (-b) (-a) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hpre, Real.volume_Ico, Real.volume_Ioc]
  congr 1
  ring

lemma measurePreserving_neg_real :
    MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
  ⟨measurable_neg, map_neg_volume_real⟩

lemma measurePreserving_neg_pi {D : ℕ} :
    MeasurePreserving (Neg.neg : (Fin D → ℝ) → (Fin D → ℝ)) volume volume :=
  MeasureTheory.measurePreserving_pi (fun _ : Fin D => volume) (fun _ : Fin D => volume)
    (fun _ => measurePreserving_neg_real)

lemma map_add_left_volume_real (c : ℝ) :
    Measure.map (fun x : ℝ => c + x) volume = volume := by
  symm
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [Measure.map_apply (measurable_const_add c) measurableSet_Ioc]
  have hpre : (fun x : ℝ => c + x) ⁻¹' Set.Ioc a b = Set.Ioc (a - c) (b - c) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith
  rw [hpre, Real.volume_Ioc, Real.volume_Ioc]
  congr 1
  ring

lemma measurePreserving_add_left_real (c : ℝ) :
    MeasurePreserving (fun x : ℝ => c + x) volume volume :=
  ⟨measurable_const_add c, map_add_left_volume_real c⟩

lemma measurePreserving_add_left_pi {D : ℕ} (x : Fin D → ℝ) :
    MeasurePreserving (fun y : Fin D → ℝ => x + y) volume volume :=
  MeasureTheory.measurePreserving_pi (fun _ : Fin D => volume) (fun _ : Fin D => volume)
    (fun j => measurePreserving_add_left_real (x j))

lemma isLocallyFiniteMeasure_smul_volume (t : ℝ) :
    IsLocallyFiniteMeasure (ENNReal.ofReal t • (volume : Measure ℝ)) := by
  refine ⟨fun x => ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
  rw [smul_apply, smul_eq_mul]
  have hle : volume (Set.Ioo (x - 1) (x + 1)) ≤ volume (Set.Ioc (x - 1) (x + 1)) :=
    measure_mono Set.Ioo_subset_Ioc_self
  rw [Real.volume_Ioc] at hle
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)

lemma map_mul_left_volume_real {t : ℝ} (ht : 0 < t) :
    Measure.map (fun x : ℝ => t⁻¹ * x) volume = ENNReal.ofReal t • volume := by
  symm
  have : IsLocallyFiniteMeasure (ENNReal.ofReal t • (volume : Measure ℝ)) :=
    isLocallyFiniteMeasure_smul_volume t
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [Measure.map_apply (measurable_const_mul t⁻¹) measurableSet_Ioc,
    smul_apply, smul_eq_mul, Real.volume_Ioc]
  have hpre : (fun x : ℝ => t⁻¹ * x) ⁻¹' Set.Ioc a b = Set.Ioc (t * a) (t * b) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩
      have hx : x = t * (t⁻¹ * x) := (mul_inv_cancel_left₀ ht.ne' x).symm
      exact ⟨by rw [hx]; exact mul_lt_mul_of_pos_left h1 ht,
        by rw [hx]; exact mul_le_mul_of_nonneg_left h2 ht.le⟩
    · rintro ⟨h1, h2⟩
      have hi : 0 < t⁻¹ := inv_pos.mpr ht
      have ha : a = t⁻¹ * (t * a) := (inv_mul_cancel_left₀ ht.ne' a).symm
      have hb : b = t⁻¹ * (t * b) := (inv_mul_cancel_left₀ ht.ne' b).symm
      exact ⟨by rw [ha]; exact mul_lt_mul_of_pos_left h1 hi,
        by rw [hb]; exact mul_le_mul_of_nonneg_left h2 hi.le⟩
  rw [hpre, Real.volume_Ioc, ← ENNReal.ofReal_mul ht.le]
  congr 1
  ring

lemma volume_smul_set {D : ℕ} {t : ℝ} (ht : 0 < t) (S : Set (Fin D → ℝ)) :
    volume (t • S) = ENNReal.ofReal (t ^ D) * volume S := by
  have : IsLocallyFiniteMeasure (ENNReal.ofReal t • (volume : Measure ℝ)) :=
    isLocallyFiniteMeasure_smul_volume t
  have : ∀ _ : Fin D, SigmaFinite (ENNReal.ofReal t • (volume : Measure ℝ)) :=
    fun _ => inferInstance
  let e : (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) :=
    { toFun := fun y j => t⁻¹ * y j
      invFun := fun y j => t * y j
      left_inv := fun y => by ext j; simp [mul_inv_cancel_left₀ ht.ne']
      right_inv := fun y => by ext j; simp [inv_mul_cancel_left₀ ht.ne']
      measurable_toFun := measurable_pi_iff.mpr fun j =>
        (measurable_const_mul t⁻¹).comp (measurable_pi_apply j)
      measurable_invFun := measurable_pi_iff.mpr fun j =>
        (measurable_const_mul t).comp (measurable_pi_apply j) }
  have hpre : t • S = e ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have heq : e (t • z) = z := by
        ext j; simp [e, inv_mul_cancel_left₀ ht.ne']
      rwa [Set.mem_preimage, heq]
    · intro hy
      refine ⟨e y, hy, ?_⟩
      ext j
      simp [e, mul_inv_cancel_left₀ ht.ne']
  have hmap1 : Measure.pi (fun _ : Fin D => ENNReal.ofReal t • (volume : Measure ℝ)) =
      Measure.map e volume := by
    apply Measure.pi_eq
    intro s hs
    rw [e.map_apply]
    have hpi : e ⁻¹' Set.univ.pi s = Set.univ.pi (fun j => (fun x : ℝ => t⁻¹ * x) ⁻¹' s j) := by
      ext y; simp [e]
    rw [hpi, MeasureTheory.volume_pi_pi]
    apply Finset.prod_congr rfl
    intro j _
    have h1 := congr_arg (fun μ : Measure ℝ => μ (s j)) (map_mul_left_volume_real ht)
    rw [Measure.map_apply (measurable_const_mul t⁻¹) (hs j)] at h1
    exact h1
  have hmap2 : Measure.pi (fun _ : Fin D => ENNReal.ofReal t • (volume : Measure ℝ)) =
      ENNReal.ofReal (t ^ D) • (volume : Measure (Fin D → ℝ)) := by
    apply Measure.pi_eq
    intro s hs
    rw [smul_apply, smul_eq_mul, MeasureTheory.volume_pi_pi]
    simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow ht.le]
  have hmap : Measure.map e (volume : Measure (Fin D → ℝ)) =
      ENNReal.ofReal (t ^ D) • volume := hmap1.symm.trans hmap2
  rw [hpre, ← e.map_apply, hmap, smul_apply, smul_eq_mul]

lemma volume_translate_smul {D : ℕ} {t : ℝ} (ht : 0 < t) (x : Fin D → ℝ)
    (S : Set (Fin D → ℝ)) :
    volume ((fun b => x + t • b) '' S) = ENNReal.ofReal (t ^ D) * volume S := by
  have himg : (fun b => x + t • b) '' S = (fun y => (-x) + y) ⁻¹' (t • S) := by
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b, hb, ?_⟩
      dsimp only
      rw [neg_add_cancel_left]
    · rintro ⟨b, hb, hby⟩
      refine ⟨b, hb, ?_⟩
      dsimp only at hby ⊢
      have h1 : y = x + ((-x) + y) := by abel
      rw [h1, ← hby]
  let eadd : (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) :=
    { toFun := fun y => (-x) + y
      invFun := fun y => x + y
      left_inv := fun y => by ext j; simp
      right_inv := fun y => by ext j; simp
      measurable_toFun := measurable_pi_iff.mpr fun j =>
        (measurable_const_add (-x j)).comp (measurable_pi_apply j)
      measurable_invFun := measurable_pi_iff.mpr fun j =>
        (measurable_const_add (x j)).comp (measurable_pi_apply j) }
  have hadd_vol : volume ((fun y => (-x) + y) ⁻¹' (t • S)) = volume (t • S) := by
    have hmp := measurePreserving_add_left_pi (-x)
    have h := congr_arg (fun μ : Measure (Fin D → ℝ) => μ (t • S)) hmp.map_eq
    change Measure.map eadd volume (t • S) = volume (t • S) at h
    rwa [eadd.map_apply] at h
  rw [himg, hadd_vol, volume_smul_set ht]

lemma setIntegral_Bp_perm {D : ℕ} {p : ℝ} (σ : Equiv.Perm (Fin D))
    (g : (Fin D → ℝ) → ℝ) :
    ∫ b in Bp D p, g (b ∘ σ) = ∫ b in Bp D p, g b := by
  let e : (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin D => ℝ) σ.symm
  have he_app : ∀ b : Fin D → ℝ, e b = b ∘ σ := by
    intro b
    ext j
    simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin D => ℝ) σ.symm
  have hpre : e ⁻¹' Bp D p = Bp D p := by
    ext b
    simp only [Set.mem_preimage, Bp, Set.mem_ofPred_eq, he_app, Function.comp_apply]
    rw [Equiv.sum_comp σ (fun j => |b j| ^ p)]
  have h := hmp.setIntegral_preimage_emb e.measurableEmbedding g (Bp D p)
  rw [hpre] at h
  simpa [he_app] using h

lemma setIntegral_Bp_signFlip {D : ℕ} {p : ℝ} (k : Fin D) (g : (Fin D → ℝ) → ℝ) :
    ∫ b in Bp D p, g (fun j => if j = k then -b j else b j) = ∫ b in Bp D p, g b := by
  let fk : Fin D → ℝ → ℝ := fun j y => if j = k then -y else y
  have hfk_meas : Measurable (fun (b : Fin D → ℝ) (j : Fin D) => fk j (b j)) := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hjk : j = k
    · have hfn : (fun b : Fin D → ℝ => fk j (b j)) = fun b => -b j := by
        ext b; simp [fk, hjk]
      rw [hfn]
      exact measurable_neg.comp (measurable_pi_apply j)
    · have hfn : (fun b : Fin D → ℝ => fk j (b j)) = fun b => b j := by
        ext b; simp [fk, hjk]
      rw [hfn]
      exact measurable_pi_apply j
  let e : (Fin D → ℝ) ≃ᵐ (Fin D → ℝ) :=
    { toFun := fun b j => fk j (b j)
      invFun := fun b j => fk j (b j)
      left_inv := fun b => by
        ext j; dsimp only [fk]; split_ifs <;> simp
      right_inv := fun b => by
        ext j; dsimp only [fk]; split_ifs <;> simp
      measurable_toFun := hfk_meas
      measurable_invFun := hfk_meas }
  have hmp : MeasurePreserving e volume volume := by
    have hcoord : ∀ j : Fin D, MeasurePreserving (fk j) volume volume := by
      intro j
      dsimp only [fk]
      split_ifs
      · exact measurePreserving_neg_real
      · exact MeasurePreserving.id volume
    exact MeasureTheory.measurePreserving_pi (fun _ => volume) (fun _ => volume) hcoord
  have hpre : e ⁻¹' Bp D p = Bp D p := by
    ext b
    simp only [Set.mem_preimage, Bp, Set.mem_ofPred_eq]
    have hsum : ∑ j : Fin D, |e b j| ^ p = ∑ j : Fin D, |b j| ^ p := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, fk]
      split_ifs <;> simp
    rw [hsum]
  have h := hmp.setIntegral_preimage_emb e.measurableEmbedding g (Bp D p)
  rw [hpre] at h
  exact h

lemma exists_perm_comp_eq {D q : ℕ} {f₁ f₂ : Fin q → Fin D}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    ∃ σ : Equiv.Perm (Fin D), ∀ j : Fin q, σ (f₁ j) = f₂ j := by
  classical
  let s₁ : Finset (Fin D) := Finset.univ.image f₁
  let s₂ : Finset (Fin D) := Finset.univ.image f₂
  have hcard1 : s₁.card = q := by
    rw [Finset.card_image_of_injective _ hf₁, Finset.card_univ, Fintype.card_fin]
  have hcard2 : s₂.card = q := by
    rw [Finset.card_image_of_injective _ hf₂, Finset.card_univ, Fintype.card_fin]
  let e₁ : Fin q ≃ {x : Fin D // x ∈ s₁} :=
    Equiv.ofBijective (fun j => ⟨f₁ j, Finset.mem_image_of_mem f₁ (Finset.mem_univ j)⟩)
      ⟨fun i j h => hf₁ (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨j, rfl⟩⟩
  let e₂ : Fin q ≃ {x : Fin D // x ∈ s₂} :=
    Equiv.ofBijective (fun j => ⟨f₂ j, Finset.mem_image_of_mem f₂ (Finset.mem_univ j)⟩)
      ⟨fun i j h => hf₂ (Subtype.ext_iff.mp h), fun ⟨x, hx⟩ => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨j, rfl⟩⟩
  have hcompl_card : Fintype.card {x : Fin D // x ∉ s₁} = Fintype.card {x : Fin D // x ∉ s₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_coe, hcard1, hcard2]
  let ec : {x : Fin D // x ∉ s₁} ≃ {x : Fin D // x ∉ s₂} := Fintype.equivOfCardEq hcompl_card
  let σ : Equiv.Perm (Fin D) :=
    (Equiv.sumCompl (· ∈ s₁)).symm.trans
      ((Equiv.sumCongr (e₁.symm.trans e₂) ec).trans (Equiv.sumCompl (· ∈ s₂)))
  refine ⟨σ, fun j => ?_⟩
  have hmem : f₁ j ∈ s₁ := Finset.mem_image_of_mem f₁ (Finset.mem_univ j)
  have hleft : (Equiv.sumCompl (· ∈ s₁)).symm (f₁ j) = Sum.inl ⟨f₁ j, hmem⟩ := by
    apply (Equiv.sumCompl (· ∈ s₁)).injective
    simp
  have he1 : e₁.symm ⟨f₁ j, hmem⟩ = j := by
    apply e₁.injective
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [σ, Equiv.trans_apply, hleft, Equiv.sumCongr_apply, Sum.map_inl, he1,
    Equiv.sumCompl_apply_inl]
  rfl

lemma setIntegral_Bp_prod_rpow_eq {D q : ℕ} {p : ℝ} {f₁ f₂ : Fin q → Fin D}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    ∫ b in Bp D p, (∏ j : Fin q, |b (f₁ j)| ^ p) =
      ∫ b in Bp D p, (∏ j : Fin q, |b (f₂ j)| ^ p) := by
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq hf₁ hf₂
  have heq : ∀ b : Fin D → ℝ,
      (∏ j : Fin q, |(b ∘ σ) (f₁ j)| ^ p) = ∏ j : Fin q, |b (f₂ j)| ^ p := by
    intro b
    apply Finset.prod_congr rfl
    intro j _
    simp [hσ j]
  rw [← setIntegral_Bp_perm (p := p) σ (fun b => ∏ j : Fin q, |b (f₁ j)| ^ p)]
  simp_rw [heq]

lemma integral_prod_rpow_le {D : ℕ} {p : ℝ} (hD : 0 < D) (hp : 0 < p) :
    ∀ (q : ℕ), q ≤ D → ∀ (f : Fin q → Fin D), Function.Injective f →
      ∫ b in Bp D p, (∏ j : Fin q, |b (f j)| ^ p) ≤
        (D : ℝ) ^ (-(q : ℝ)) * (volume (Bp D p)).toReal
  | 0, _, _, _ => by
    simp [Measure.real]
  | q + 1, hqD, f, hf => by
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    let f' : Fin q → Fin D := fun j => f j.castSucc
    have hf' : Function.Injective f' := fun i j h => Fin.castSucc_injective q (hf h)
    let k' : Fin D := f (Fin.last q)
    have hk'_nmem : ∀ j : Fin q, f' j ≠ k' := by
      intro j heq
      have := hf heq
      exact Fin.castSucc_ne_last j this
    have hint_k : ∀ k : Fin D,
        IntegrableOn (fun b : Fin D → ℝ => (∏ j : Fin q, |b (f' j)| ^ p) * |b k| ^ p)
          (Bp D p) volume := fun k =>
      integrableOn_Bp_of_bound hp ((continuous_finset_prod' Finset.univ
        (fun j (b : Fin D → ℝ) => |b (f' j)| ^ p) fun j _ =>
        (continuous_abs.comp (continuous_apply (f' j))).rpow_const fun _ => Or.inr hp.le).mul
        ((continuous_abs.comp (continuous_apply k)).rpow_const fun _ => Or.inr hp.le)) 1
        (fun b hb => by
          have h1 : ∀ j : Fin D, |b j| ^ p ≤ 1 := fun j => by
            calc |b j| ^ p ≤ 1 ^ p :=
                  Real.rpow_le_rpow (abs_nonneg _) (abs_le_one_of_mem_Bp hp hb j) hp.le
              _ = 1 := Real.one_rpow p
          have hp0 : 0 ≤ ∏ j : Fin q, |b (f' j)| ^ p :=
            Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
          have hp1 : ∏ j : Fin q, |b (f' j)| ^ p ≤ 1 :=
            finset_prod_le_one_nonneg Finset.univ _ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
              (fun j _ => h1 (f' j))
          rw [abs_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg (abs_nonneg _) _))]
          exact (mul_le_mul hp1 (h1 k) (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one).trans
            (by norm_num))
    have hterm_ge : ∀ k : Fin D,
        ∫ b in Bp D p, (∏ j : Fin (q + 1), |b (f j)| ^ p) ≤
          ∫ b in Bp D p, (∏ j : Fin q, |b (f' j)| ^ p) * |b k| ^ p := by
      intro k
      by_cases hk : ∃ j0 : Fin q, f' j0 = k
      · obtain ⟨j0, hj0⟩ := hk
        subst hj0
        let P : (Fin D → ℝ) → ℝ := fun b =>
          ∏ j ∈ Finset.univ.erase j0, |b (f' j)| ^ p
        have hP_cont : Continuous P := continuous_finset_prod' (Finset.univ.erase j0)
          (fun j (b : Fin D → ℝ) => |b (f' j)| ^ p) fun j _ =>
          (continuous_abs.comp (continuous_apply (f' j))).rpow_const fun _ => Or.inr hp.le
        have hP_bd : ∀ b ∈ Bp D p, 0 ≤ P b ∧ P b ≤ 1 := fun b hb =>
          ⟨Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _,
            finset_prod_le_one_nonneg _ _ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
              (fun j _ => (Real.rpow_le_rpow (abs_nonneg _) (abs_le_one_of_mem_Bp hp hb (f' j))
                hp.le).trans_eq (Real.one_rpow p))⟩
        have hr_bd : ∀ b ∈ Bp D p, ∀ m : Fin D, 0 ≤ |b m| ^ p ∧ |b m| ^ p ≤ 1 := fun b hb m =>
          ⟨Real.rpow_nonneg (abs_nonneg _) _,
            (Real.rpow_le_rpow (abs_nonneg _) (abs_le_one_of_mem_Bp hp hb m) hp.le).trans_eq
              (Real.one_rpow p)⟩
        let g1 : (Fin D → ℝ) → ℝ := fun b => P b * (|b (f' j0)| ^ p) ^ 2
        let g2 : (Fin D → ℝ) → ℝ := fun b => P b * (|b k'| ^ p) ^ 2
        let g3 : (Fin D → ℝ) → ℝ := fun b => P b * (|b (f' j0)| ^ p * |b k'| ^ p)
        have hg1_int : IntegrableOn g1 (Bp D p) volume :=
          integrableOn_Bp_of_bound hp (hP_cont.mul
            (((continuous_abs.comp (continuous_apply (f' j0))).rpow_const
              fun _ => Or.inr hp.le).pow 2)) 1 (fun b hb => by
            have hPb := hP_bd b hb
            have hrb := hr_bd b hb (f' j0)
            rw [abs_of_nonneg (mul_nonneg hPb.1 (sq_nonneg _))]
            nlinarith)
        have hg2_int : IntegrableOn g2 (Bp D p) volume :=
          integrableOn_Bp_of_bound hp (hP_cont.mul
            (((continuous_abs.comp (continuous_apply k')).rpow_const
              fun _ => Or.inr hp.le).pow 2)) 1 (fun b hb => by
            have hPb := hP_bd b hb
            have hrb := hr_bd b hb k'
            rw [abs_of_nonneg (mul_nonneg hPb.1 (sq_nonneg _))]
            nlinarith)
        have hg3_int : IntegrableOn g3 (Bp D p) volume :=
          integrableOn_Bp_of_bound hp (hP_cont.mul
            (((continuous_abs.comp (continuous_apply (f' j0))).rpow_const
              fun _ => Or.inr hp.le).mul
              ((continuous_abs.comp (continuous_apply k')).rpow_const fun _ => Or.inr hp.le))) 1
            (fun b hb => by
              have hPb := hP_bd b hb
              have h1 := hr_bd b hb (f' j0)
              have h2 := hr_bd b hb k'
              rw [abs_of_nonneg (mul_nonneg hPb.1 (mul_nonneg h1.1 h2.1))]
              have h12 : |b (f' j0)| ^ p * |b k'| ^ p ≤ 1 := by nlinarith
              nlinarith [mul_nonneg h1.1 h2.1])
        have hg12_int : IntegrableOn (fun b => g1 b + g2 b) (Bp D p) volume :=
          hg1_int.add hg2_int
        have hg32_int : IntegrableOn (fun b => 2 * g3 b) (Bp D p) volume :=
          hg3_int.const_mul 2
        have hdiff_nn : 0 ≤ ∫ b in Bp D p, ((g1 b + g2 b) - (2 * g3 b)) := by
          apply MeasureTheory.setIntegral_nonneg (measurableSet_Bp hp)
          intro b _
          have heq : g1 b + g2 b - 2 * g3 b =
              P b * (|b (f' j0)| ^ p - |b k'| ^ p) ^ 2 := by
            dsimp only [g1, g2, g3]; ring
          rw [heq]
          exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
            (sq_nonneg _)
        rw [MeasureTheory.integral_sub hg12_int hg32_int,
          MeasureTheory.integral_add hg1_int hg2_int, MeasureTheory.integral_const_mul] at hdiff_nn
        have hg12_eq : ∫ b in Bp D p, g1 b = ∫ b in Bp D p, g2 b := by
          let τ : Equiv.Perm (Fin D) := Equiv.swap (f' j0) k'
          rw [← setIntegral_Bp_perm (p := p) τ g1]
          apply MeasureTheory.setIntegral_congr_fun (measurableSet_Bp hp)
          intro b _
          dsimp only [g1, g2, P, Function.comp_apply]
          have hPeq : ∏ j ∈ Finset.univ.erase j0, |b (τ (f' j))| ^ p =
              ∏ j ∈ Finset.univ.erase j0, |b (f' j)| ^ p := by
            apply Finset.prod_congr rfl
            intro j hj
            have hne1 : f' j ≠ f' j0 := fun h => (Finset.ne_of_mem_erase hj) (hf' h)
            have hne2 : f' j ≠ k' := hk'_nmem j
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rw [hPeq, Equiv.swap_apply_left]
        have hg1_eq : ∀ b : Fin D → ℝ,
            g1 b = (∏ j : Fin q, |b (f' j)| ^ p) * |b (f' j0)| ^ p := by
          intro b
          dsimp only [g1, P]
          rw [← Finset.mul_prod_erase Finset.univ (fun j => |b (f' j)| ^ p) (Finset.mem_univ j0)]
          ring
        have hg3_eq : ∀ b : Fin D → ℝ,
            g3 b = ∏ j : Fin (q + 1), |b (f j)| ^ p := by
          intro b
          dsimp only [g3, P]
          rw [Fin.prod_univ_castSucc]
          change (∏ j ∈ Finset.univ.erase j0, |b (f' j)| ^ p) *
              (|b (f' j0)| ^ p * |b k'| ^ p) =
            (∏ j : Fin q, |b (f' j)| ^ p) * |b k'| ^ p
          rw [← Finset.mul_prod_erase Finset.univ (fun j => |b (f' j)| ^ p) (Finset.mem_univ j0)]
          ring
        have h1eq : ∫ b in Bp D p, g1 b =
            ∫ b in Bp D p, (∏ j : Fin q, |b (f' j)| ^ p) * |b (f' j0)| ^ p :=
          MeasureTheory.setIntegral_congr_fun (measurableSet_Bp hp) fun b _ => hg1_eq b
        have h3eq : ∫ b in Bp D p, g3 b =
            ∫ b in Bp D p, ∏ j : Fin (q + 1), |b (f j)| ^ p :=
          MeasureTheory.setIntegral_congr_fun (measurableSet_Bp hp) fun b _ => hg3_eq b
        linarith
      · push Not at hk
        let fk : Fin (q + 1) → Fin D := Fin.snoc f' k
        have hfk : Function.Injective fk := by
          intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
            simp only [fk, Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact (hk j' hij.symm).elim
          · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
            · simp only [fk, Fin.snoc_last, Fin.snoc_castSucc] at hij
              exact (hk i' hij).elim
            · simp only [fk, Fin.snoc_castSucc] at hij
              rw [hf' hij]
        rw [setIntegral_Bp_prod_rpow_eq hf hfk]
        apply le_of_eq
        apply MeasureTheory.setIntegral_congr_fun (measurableSet_Bp hp)
        intro b _
        dsimp only
        rw [Fin.prod_univ_castSucc]
        simp [fk]
    have hsum_ge :
        (D : ℝ) * (∫ b in Bp D p, ∏ j : Fin (q + 1), |b (f j)| ^ p) ≤
          ∫ b in Bp D p, ∑ k : Fin D, (∏ j : Fin q, |b (f' j)| ^ p) * |b k| ^ p := by
      rw [integral_finset_sum' (μ := volume.restrict (Bp D p)) Finset.univ
        (fun k (b : Fin D → ℝ) => (∏ j : Fin q, |b (f' j)| ^ p) * |b k| ^ p)
        (fun k _ => hint_k k)]
      calc (D : ℝ) * (∫ b in Bp D p, ∏ j : Fin (q + 1), |b (f j)| ^ p)
          = ∑ _k : Fin D, ∫ b in Bp D p, ∏ j : Fin (q + 1), |b (f j)| ^ p := by
            simp [Finset.sum_const]
        _ ≤ ∑ k : Fin D, ∫ b in Bp D p, (∏ j : Fin q, |b (f' j)| ^ p) * |b k| ^ p :=
            Finset.sum_le_sum fun k _ => hterm_ge k
    have hsum_le :
        ∫ b in Bp D p, (∑ k : Fin D, (∏ j : Fin q, |b (f' j)| ^ p) * |b k| ^ p) ≤
          ∫ b in Bp D p, ∏ j : Fin q, |b (f' j)| ^ p := by
      apply MeasureTheory.setIntegral_mono_on
      · exact integrable_finset_sum' (μ := volume.restrict (Bp D p)) Finset.univ
          (fun k (b : Fin D → ℝ) => (∏ j : Fin q, |b (f' j)| ^ p) * |b k| ^ p)
          fun k _ => hint_k k
      · exact integrableOn_Bp_of_bound hp (continuous_finset_prod' Finset.univ
          (fun j (b : Fin D → ℝ) => |b (f' j)| ^ p) fun j _ =>
          (continuous_abs.comp (continuous_apply (f' j))).rpow_const fun _ => Or.inr hp.le) 1
          (fun b hb => by
            rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
            exact finset_prod_le_one_nonneg Finset.univ _
              (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
              (fun j _ => (Real.rpow_le_rpow (abs_nonneg _) (abs_le_one_of_mem_Bp hp hb (f' j))
                hp.le).trans_eq (Real.one_rpow p)))
      · exact measurableSet_Bp hp
      · intro b hb
        rw [← Finset.mul_sum]
        have hnn : 0 ≤ ∏ j : Fin q, |b (f' j)| ^ p :=
          Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
        exact (mul_le_mul_of_nonneg_left hb hnn).trans (by rw [mul_one])
    have hih := integral_prod_rpow_le hD hp q (Nat.le_of_succ_le hqD) f' hf'
    have hcomb : (D : ℝ) * (∫ b in Bp D p, ∏ j : Fin (q + 1), |b (f j)| ^ p) ≤
        (D : ℝ) ^ (-(q : ℝ)) * (volume (Bp D p)).toReal :=
      hsum_ge.trans (hsum_le.trans hih)
    have hpow : (D : ℝ) ^ (-((q + 1 : ℕ) : ℝ)) = (D : ℝ)⁻¹ * (D : ℝ) ^ (-(q : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hD_pos]
      congr 1
      push_cast
      ring
    rw [hpow, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hD_pos.le)
    rwa [inv_mul_cancel_left₀ hD_pos.ne'] at hmul

lemma integral_prod_sq_le {D q : ℕ} {p : ℝ} (hD : 0 < D) (hp : 2 < p) (hqD : q ≤ D)
    {f : Fin q → Fin D} (hf : Function.Injective f) :
    ∫ b in Bp D p, (∏ j : Fin q, (b (f j)) ^ 2) ≤
      (D : ℝ) ^ (-(2 * (q : ℝ) / p)) * (volume (Bp D p)).toReal := by
  have hp0 : 0 < p := by linarith
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  let V : ℝ := (volume (Bp D p)).toReal
  have hV_pos : 0 < V := volume_Bp_toReal_pos hD hp0
  let P : ℝ := p / 2
  let Q : ℝ := P / (P - 1)
  have hP_gt : 1 < P := by dsimp only [P]; linarith
  have hQ_pos : 0 < Q := div_pos (by linarith) (by linarith)
  have hPQ : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hP_gt, ?_⟩
    dsimp only [Q]
    have hP0 : P ≠ 0 := by linarith
    have hP1 : P - 1 ≠ 0 := by linarith
    field_simp
    ring
  let g : (Fin D → ℝ) → ℝ := fun b => ∏ j : Fin q, (b (f j)) ^ 2
  have hg_nn : ∀ b, 0 ≤ g b := fun b => Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hgP : ∀ b, (g b) ^ P = ∏ j : Fin q, |b (f j)| ^ p := by
    intro b
    dsimp only [g]
    rw [finset_prod_rpow _ _ _ (fun _ _ => sq_nonneg _)]
    apply Finset.prod_congr rfl
    intro j _
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp only [P]; ring
  let α : ℝ := ∫ b in Bp D p, (g b) ^ P
  have hα_nn : 0 ≤ α := MeasureTheory.setIntegral_nonneg (measurableSet_Bp hp0)
    fun b _ => Real.rpow_nonneg (hg_nn b) _
  have hα_le : α ≤ (D : ℝ) ^ (-(q : ℝ)) * V := by
    dsimp only [α]
    simp_rw [hgP]
    exact integral_prod_rpow_le hD hp0 q hqD f hf
  have hint_g : IntegrableOn g (Bp D p) volume :=
    integrableOn_Bp_of_bound hp0 (continuous_finset_prod' Finset.univ
      (fun j (b : Fin D → ℝ) => (b (f j)) ^ 2) fun j _ => (continuous_apply (f j)).pow 2) 1
      (fun b hb => by
        rw [abs_of_nonneg (hg_nn b)]
        exact finset_prod_le_one_nonneg Finset.univ _ (fun _ _ => sq_nonneg _) fun j _ => by
          rw [← sq_abs]
          have h1 := abs_le_one_of_mem_Bp hp0 hb (f j)
          nlinarith [abs_nonneg (b (f j))])
  have hint_gP : IntegrableOn (fun b => (g b) ^ P) (Bp D p) volume := by
    simp_rw [hgP]
    exact integrableOn_Bp_of_bound hp0 (continuous_finset_prod' Finset.univ
      (fun j (b : Fin D → ℝ) => |b (f j)| ^ p) fun j _ =>
      (continuous_abs.comp (continuous_apply (f j))).rpow_const fun _ => Or.inr hp0.le) 1
      (fun b hb => by
        rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)]
        exact finset_prod_le_one_nonneg Finset.univ _
          (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
          (fun j _ => (Real.rpow_le_rpow (abs_nonneg _) (abs_le_one_of_mem_Bp hp0 hb (f j))
            hp0.le).trans_eq (Real.one_rpow p)))
  have hyoung : ∀ t : ℝ, 0 < t →
      ∫ b in Bp D p, g b ≤ t ^ (1 - P) * α / P + t * V / Q := by
    intro t ht
    have hpt : ∀ b ∈ Bp D p, g b ≤ t ^ (1 - P) * (g b) ^ P / P + t / Q := by
      intro b _
      have hy := Real.young_inequality_of_nonneg (div_nonneg (hg_nn b) ht.le) zero_le_one hPQ
      rw [mul_one, Real.one_rpow] at hy
      have hmul := mul_le_mul_of_nonneg_left hy ht.le
      rw [mul_div_cancel₀ _ ht.ne', mul_add] at hmul
      refine hmul.trans_eq ?_
      rw [Real.div_rpow (hg_nn b) ht.le]
      have htP : t * ((g b) ^ P / t ^ P / P) = t ^ (1 - P) * (g b) ^ P / P := by
        rw [Real.rpow_sub ht, Real.rpow_one]
        ring
      rw [htP]
      ring
    have hint_c : IntegrableOn (fun _ : Fin D → ℝ => t / Q) (Bp D p) volume :=
      integrableOn_const (volume_Bp_lt_top hp0).ne
    have hint_rhs : IntegrableOn (fun b => t ^ (1 - P) * (g b) ^ P / P + t / Q) (Bp D p) volume :=
      ((hint_gP.const_mul _).div_const _).add hint_c
    have hle := MeasureTheory.setIntegral_mono_on hint_g hint_rhs (measurableSet_Bp hp0) hpt
    rw [MeasureTheory.integral_add ((hint_gP.const_mul _).div_const _) hint_c,
      MeasureTheory.integral_div, MeasureTheory.integral_const_mul,
      MeasureTheory.setIntegral_const] at hle
    simp only [Measure.real, smul_eq_mul] at hle
    have heq : (volume (Bp D p)).toReal * (t / Q) = t * V / Q := by
      dsimp only [V]; ring
    rw [heq] at hle
    exact hle
  have hjensen : ∫ b in Bp D p, g b ≤ α ^ (1 / P) * V ^ (1 - 1 / P) := by
    by_cases hα0 : α = 0
    · rw [hα0, Real.zero_rpow (by positivity), zero_mul]
      by_contra hlt
      push Not at hlt
      let I : ℝ := ∫ b in Bp D p, g b
      have hI_pos : 0 < I := hlt
      have hbd := hyoung (I * Q / (2 * V)) (by positivity)
      rw [hα0, mul_zero, zero_div, zero_add] at hbd
      have hsimp : I * Q / (2 * V) * V / Q = I / 2 := by
        field_simp [hV_pos.ne', hQ_pos.ne']
      rw [hsimp] at hbd
      linarith
    · have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα0)
      let t : ℝ := (α / V) ^ (1 / P)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos hα_pos hV_pos) _
      have hbd := hyoung t ht_pos
      have ht1 : t ^ (1 - P) * α = α ^ (1 / P) * V ^ (1 - 1 / P) := by
        dsimp only [t]
        rw [← Real.rpow_mul (div_nonneg hα_pos.le hV_pos.le),
          Real.div_rpow hα_pos.le hV_pos.le]
        have hexp : 1 / P * (1 - P) = 1 / P - 1 := by
          have hP0 : P ≠ 0 := by linarith
          field_simp
        rw [hexp, Real.rpow_sub hα_pos, Real.rpow_one, Real.rpow_sub hV_pos, Real.rpow_one,
          Real.rpow_sub hV_pos, Real.rpow_one]
        field_simp [hα_pos.ne', hV_pos.ne', (Real.rpow_pos_of_pos hV_pos (1 / P)).ne']
      have ht2 : t * V = α ^ (1 / P) * V ^ (1 - 1 / P) := by
        dsimp only [t]
        rw [Real.div_rpow hα_pos.le hV_pos.le, Real.rpow_sub hV_pos, Real.rpow_one]
        field_simp [(Real.rpow_pos_of_pos hV_pos (1 / P)).ne']
      rw [ht1, ht2] at hbd
      have hPQ_sum : 1 / P + 1 / Q = 1 := by
        dsimp only [Q]
        have hP0 : P ≠ 0 := by linarith
        have hP1 : P - 1 ≠ 0 := by linarith
        field_simp
        ring
      calc ∫ b in Bp D p, g b
          ≤ α ^ (1 / P) * V ^ (1 - 1 / P) / P + α ^ (1 / P) * V ^ (1 - 1 / P) / Q := hbd
        _ = (1 / P + 1 / Q) * (α ^ (1 / P) * V ^ (1 - 1 / P)) := by ring
        _ = α ^ (1 / P) * V ^ (1 - 1 / P) := by rw [hPQ_sum, one_mul]
  calc ∫ b in Bp D p, g b
      ≤ α ^ (1 / P) * V ^ (1 - 1 / P) := hjensen
    _ ≤ ((D : ℝ) ^ (-(q : ℝ)) * V) ^ (1 / P) * V ^ (1 - 1 / P) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hα_nn hα_le (by positivity))
          (Real.rpow_nonneg hV_pos.le _)
    _ = (D : ℝ) ^ (-(2 * (q : ℝ) / p)) * V := by
        rw [Real.mul_rpow (Real.rpow_nonneg hD_pos.le _) hV_pos.le,
          ← Real.rpow_mul hD_pos.le, mul_assoc, ← Real.rpow_add hV_pos,
          add_sub_cancel, Real.rpow_one]
        congr 2
        dsimp only [P]
        have hp_ne : p ≠ 0 := hp0.ne'
        field_simp

lemma integral_diag_sq_le {D q : ℕ} {p : ℝ} (hD : 0 < D) (hp : 2 < p) (hqD : q ≤ D)
    {A : Tensor D q} (hSym : Symmetric A) (hDF : DiagFree A) :
    ∫ b in Bp D p, (diag A b) ^ 2 ≤
      (q.factorial : ℝ) * (D : ℝ) ^ (-(2 * (q : ℝ) / p)) * frobSq A *
        (volume (Bp D p)).toReal := by
  classical
  have hp0 : 0 < p := by linarith
  have hexp : ∀ b : Fin D → ℝ,
      (diag A b) ^ 2 = ∑ a : Fin q → Fin D, ∑ a' : Fin q → Fin D,
        (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))) := by
    intro b
    unfold diag
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro a' _
    ring
  have hint_pair : ∀ (a a' : Fin q → Fin D),
      IntegrableOn (fun b : Fin D → ℝ =>
        (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))))
        (Bp D p) volume := fun a a' =>
    integrableOn_Bp_of_bound hp0 (continuous_const.mul
      ((continuous_finset_prod' Finset.univ (fun j (b : Fin D → ℝ) => b (a j)) fun j _ =>
          continuous_apply (a j)).mul
        (continuous_finset_prod' Finset.univ (fun j (b : Fin D → ℝ) => b (a' j)) fun j _ =>
          continuous_apply (a' j)))) |A a * A a'| (fun b hb => by
      rw [abs_mul, abs_mul (∏ j : Fin q, b (a j)), Finset.abs_prod, Finset.abs_prod]
      have h1 : ∏ j : Fin q, |b (a j)| ≤ 1 :=
        finset_prod_le_one_nonneg Finset.univ _ (fun _ _ => abs_nonneg _)
          (fun j _ => abs_le_one_of_mem_Bp hp0 hb (a j))
      have h2 : ∏ j : Fin q, |b (a' j)| ≤ 1 :=
        finset_prod_le_one_nonneg Finset.univ _ (fun _ _ => abs_nonneg _)
          (fun j _ => abs_le_one_of_mem_Bp hp0 hb (a' j))
      have h12 : (∏ j : Fin q, |b (a j)|) * (∏ j : Fin q, |b (a' j)|) ≤ 1 :=
        (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans
          (by norm_num)
      exact (mul_le_mul_of_nonneg_left h12 (abs_nonneg _)).trans (by rw [mul_one]))
  have hrew : ∫ b in Bp D p, (diag A b) ^ 2 =
      ∑ a : Fin q → Fin D, ∑ a' : Fin q → Fin D,
        ∫ b in Bp D p,
          (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))) := by
    simp_rw [hexp]
    rw [integral_finset_sum' (μ := volume.restrict (Bp D p)) Finset.univ
      (fun a (b : Fin D → ℝ) => ∑ a' : Fin q → Fin D,
        (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))))
      (fun a _ => integrable_finset_sum' (μ := volume.restrict (Bp D p)) Finset.univ
        (fun a' (b : Fin D → ℝ) =>
          (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))))
        fun a' _ => hint_pair a a')]
    apply Finset.sum_congr rfl
    intro a _
    exact integral_finset_sum' (μ := volume.restrict (Bp D p)) Finset.univ
      (fun a' (b : Fin D → ℝ) =>
        (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))))
      fun a' _ => hint_pair a a'
  rw [hrew]
  have hinner : ∀ a : Fin q → Fin D,
      ∑ a' : Fin q → Fin D,
          ∫ b in Bp D p,
            (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))) ≤
        (q.factorial : ℝ) * (D : ℝ) ^ (-(2 * (q : ℝ) / p)) * (A a) ^ 2 *
          (volume (Bp D p)).toReal := by
    intro a
    by_cases ha : Function.Injective a
    · let S : Finset (Fin q → Fin D) :=
        Finset.univ.filter (fun a' => Function.Injective a' ∧
          Finset.univ.image a' = Finset.univ.image a)
      have hzero : ∀ a' : Fin q → Fin D, a' ∉ S →
          ∫ b in Bp D p,
            (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))) = 0 := by
        intro a' ha'
        by_cases ha'_inj : Function.Injective a'
        · have hne_im : Finset.univ.image a' ≠ Finset.univ.image a := by
            intro heq
            exact ha' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'_inj, heq⟩)
          have hex_diff : ∃ k : Fin D,
              (k ∈ Finset.univ.image a ∧ k ∉ Finset.univ.image a') ∨
              (k ∈ Finset.univ.image a' ∧ k ∉ Finset.univ.image a) := by
            by_contra h
            push Not at h
            apply hne_im
            ext k
            exact ⟨fun hk => (h k).2 hk, fun hk => (h k).1 hk⟩
          obtain ⟨k, hk⟩ := hex_diff
          have hflip := setIntegral_Bp_signFlip (p := p) k
            (fun b => (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))))
          have hneg_fn : ∀ b : Fin D → ℝ,
              ((A a * A a') *
                ((∏ j : Fin q, (if a j = k then -b (a j) else b (a j))) *
                 (∏ j : Fin q, (if a' j = k then -b (a' j) else b (a' j))))) =
              -((A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j)))) := by
            intro b
            have hprod_flip : ∀ (c : Fin q → Fin D), Function.Injective c →
                ∏ j : Fin q, (if c j = k then -b (c j) else b (c j)) =
                  (if k ∈ Finset.univ.image c then -1 else 1) * ∏ j : Fin q, b (c j) := by
              intro c hc
              by_cases hkc : k ∈ Finset.univ.image c
              · simp only [hkc, ↓reduceIte]
                obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp hkc
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
                simp only [hj0, ↓reduceIte]
                have hrest :
                    ∏ j ∈ Finset.univ.erase j0, (if c j = k then -b (c j) else b (c j)) =
                      ∏ j ∈ Finset.univ.erase j0, b (c j) := by
                  apply Finset.prod_congr rfl
                  intro j hj
                  have hne : c j ≠ k := fun h =>
                    (Finset.ne_of_mem_erase hj) (hc (h.trans hj0.symm))
                  simp only [hne, ↓reduceIte]
                rw [hrest]; ring
              · simp only [hkc, ↓reduceIte, one_mul]
                apply Finset.prod_congr rfl
                intro j _
                have hne : c j ≠ k := fun h => hkc (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h⟩)
                simp only [hne, ↓reduceIte]
            rw [hprod_flip a ha, hprod_flip a' ha'_inj]
            rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp [h1, h2]
            · simp [h1, h2]
          simp_rw [hneg_fn] at hflip
          rw [MeasureTheory.integral_neg] at hflip
          linarith
        · rw [hDF a' ha'_inj]
          simp
      have hsum_S :
          ∑ a' : Fin q → Fin D,
              ∫ b in Bp D p,
                (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))) =
            ∑ a' ∈ S,
              ∫ b in Bp D p,
                (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro a' _ ha'
        exact hzero a' ha'
      rw [hsum_S]
      have hterm_S : ∀ a' ∈ S,
          ∫ b in Bp D p,
              (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j))) ≤
            (D : ℝ) ^ (-(2 * (q : ℝ) / p)) * (A a) ^ 2 * (volume (Bp D p)).toReal := by
        intro a' ha'
        obtain ⟨_, ha'_inj, him⟩ := Finset.mem_filter.mp ha'
        have hex_perm : ∃ σ : Equiv.Perm (Fin q), a' = a ∘ σ := by
          have hmem : ∀ j : Fin q, ∃ l : Fin q, a l = a' j := by
            intro j
            have : a' j ∈ Finset.univ.image a := by
              rw [← him]; exact Finset.mem_image_of_mem a' (Finset.mem_univ j)
            obtain ⟨l, _, hl⟩ := Finset.mem_image.mp this
            exact ⟨l, hl⟩
          choose g hg using hmem
          have hginj : Function.Injective g := fun i j hij =>
            ha'_inj ((hg i).symm.trans (congr_arg a hij |>.trans (hg j)))
          refine ⟨Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.mp hginj⟩, ?_⟩
          funext j
          exact (hg j).symm
        obtain ⟨σ, rfl⟩ := hex_perm
        have hAe : A (a ∘ σ) = A a := hSym σ a
        have hpe : ∀ b : Fin D → ℝ,
            (A a * A (a ∘ σ)) * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b ((a ∘ σ) j))) =
              (A a) ^ 2 * ∏ j : Fin q, (b (a j)) ^ 2 := by
          intro b
          rw [hAe, Function.comp_def, Equiv.prod_comp σ (fun j => b (a j)),
            ← Finset.prod_mul_distrib]
          simp_rw [← sq]
        simp_rw [hpe, MeasureTheory.integral_const_mul]
        have h42 := integral_prod_sq_le hD hp hqD ha
        calc (A a) ^ 2 * ∫ b in Bp D p, ∏ j : Fin q, (b (a j)) ^ 2
            ≤ (A a) ^ 2 * ((D : ℝ) ^ (-(2 * (q : ℝ) / p)) * (volume (Bp D p)).toReal) :=
              mul_le_mul_of_nonneg_left h42 (sq_nonneg _)
          _ = (D : ℝ) ^ (-(2 * (q : ℝ) / p)) * (A a) ^ 2 * (volume (Bp D p)).toReal := by ring
      have hcard_S : S.card = q.factorial := by
        have hbij : S.card = Fintype.card (Equiv.Perm (Fin q)) := by
          apply Finset.card_bij (fun a' ha' =>
            let h := (Finset.mem_filter.mp ha').2
            Equiv.ofBijective (fun j => Classical.choose (Finset.mem_image.mp
              (h.2 ▸ Finset.mem_image_of_mem a' (Finset.mem_univ j))))
              (by
                have hinj : Function.Injective (fun j => Classical.choose (Finset.mem_image.mp
                    (h.2 ▸ Finset.mem_image_of_mem a' (Finset.mem_univ j)))) := by
                  intro i j hij
                  have hi := (Classical.choose_spec (Finset.mem_image.mp
                    (h.2 ▸ Finset.mem_image_of_mem a' (Finset.mem_univ i)))).2
                  have hj := (Classical.choose_spec (Finset.mem_image.mp
                    (h.2 ▸ Finset.mem_image_of_mem a' (Finset.mem_univ j)))).2
                  exact h.1 (hi.symm.trans (congr_arg a hij |>.trans hj))
                exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩))
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ ha₁ a₂ ha₂ heq
            funext j
            have h1 := (Classical.choose_spec (Finset.mem_image.mp
              ((Finset.mem_filter.mp ha₁).2.2 ▸ Finset.mem_image_of_mem a₁ (Finset.mem_univ j)))).2
            have h2 := (Classical.choose_spec (Finset.mem_image.mp
              ((Finset.mem_filter.mp ha₂).2.2 ▸ Finset.mem_image_of_mem a₂ (Finset.mem_univ j)))).2
            have h3 : (Classical.choose (Finset.mem_image.mp
                ((Finset.mem_filter.mp ha₁).2.2 ▸
                  Finset.mem_image_of_mem a₁ (Finset.mem_univ j)))) =
              (Classical.choose (Finset.mem_image.mp
                ((Finset.mem_filter.mp ha₂).2.2 ▸
                  Finset.mem_image_of_mem a₂ (Finset.mem_univ j)))) :=
              congr_fun (congr_arg DFunLike.coe heq) j
            exact h1.symm.trans (congr_arg a h3 |>.trans h2)
          · intro σ _
            have hmem : a ∘ σ ∈ S := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.comp σ.injective, ?_⟩
              ext k
              simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
              exact ⟨fun ⟨j, hj⟩ => ⟨σ j, hj⟩, fun ⟨j, hj⟩ => ⟨σ.symm j, by simpa using hj⟩⟩
            refine ⟨a ∘ σ, hmem, ?_⟩
            apply Equiv.ext
            intro j
            apply ha
            have hspec := (Classical.choose_spec (Finset.mem_image.mp
              ((Finset.mem_filter.mp hmem).2.2 ▸
                Finset.mem_image_of_mem (a ∘ σ) (Finset.mem_univ j)))).2
            exact hspec
        rw [hbij, Fintype.card_perm, Fintype.card_fin]
      calc ∑ a' ∈ S,
              ∫ b in Bp D p,
                (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j)))
          ≤ ∑ _a' ∈ S,
              ((D : ℝ) ^ (-(2 * (q : ℝ) / p)) * (A a) ^ 2 * (volume (Bp D p)).toReal) :=
            Finset.sum_le_sum hterm_S
        _ = (q.factorial : ℝ) * (D : ℝ) ^ (-(2 * (q : ℝ) / p)) * (A a) ^ 2 *
              (volume (Bp D p)).toReal := by
            rw [Finset.sum_const, hcard_S, nsmul_eq_mul]
            ring
    · rw [hDF a ha]
      simp
  calc ∑ a : Fin q → Fin D, ∑ a' : Fin q → Fin D,
          ∫ b in Bp D p,
            (A a * A a') * ((∏ j : Fin q, b (a j)) * (∏ j : Fin q, b (a' j)))
      ≤ ∑ a : Fin q → Fin D,
          ((q.factorial : ℝ) * (D : ℝ) ^ (-(2 * (q : ℝ) / p)) * (A a) ^ 2 *
            (volume (Bp D p)).toReal) := Finset.sum_le_sum fun a _ => hinner a
    _ = (q.factorial : ℝ) * (D : ℝ) ^ (-(2 * (q : ℝ) / p)) * frobSq A *
          (volume (Bp D p)).toReal := by
        unfold frobSq
        rw [Finset.mul_sum, Finset.sum_mul]

lemma diag_add_smul_sub {D r : ℕ} {T : Tensor D r} (hT : Symmetric T)
    (x b : Fin D → ℝ) (t : ℝ) :
    diag T (x + t • b) - diag T x =
      ∑ q ∈ (Finset.Icc 1 r).attach,
        (r.choose q.1 : ℝ) * t ^ q.1 *
          diag (contract T x (Finset.mem_Icc.mp q.2).2) b := by
  classical
  have hexp : diag T (x + t • b) =
      ∑ s : Finset (Fin r),
        ∑ a : Fin r → Fin D,
          T a * ((∏ j ∈ s, (t * b (a j))) * (∏ j ∈ sᶜ, x (a j))) := by
    unfold diag
    have hprod : ∀ a : Fin r → Fin D,
        ∏ j : Fin r, (x + t • b) (a j) =
          ∑ s : Finset (Fin r), (∏ j ∈ s, (t * b (a j))) * (∏ j ∈ sᶜ, x (a j)) := by
      intro a
      have h1 : ∀ j : Fin r, (x + t • b) (a j) = t * b (a j) + x (a j) := by
        intro j; simp [add_comm]
      simp_rw [h1]
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl
      intro s _
      have hcompl : Finset.univ \ s = sᶜ := by ext j; simp
      rw [hcompl]
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hempty :
      ∑ a : Fin r → Fin D,
        T a * ((∏ j ∈ (∅ : Finset (Fin r)), (t * b (a j))) *
          (∏ j ∈ (∅ : Finset (Fin r))ᶜ, x (a j))) = diag T x := by
    unfold diag
    apply Finset.sum_congr rfl
    intro a _
    simp
  have hs_eval : ∀ (s : Finset (Fin r)),
      let q := s.card
      let hq : q ≤ r := by
        simpa [q] using (Finset.card_le_univ s)
      ∑ a : Fin r → Fin D,
          T a * ((∏ j ∈ s, (t * b (a j))) * (∏ j ∈ sᶜ, x (a j))) =
        t ^ q * diag (contract T x hq) b := by
    intro s
    dsimp only
    let q := s.card
    have hq : q ≤ r := by simpa [q] using (Finset.card_le_univ s)
    have hcs : Fintype.card (Fin q) = Fintype.card {j : Fin r // j ∈ s} := by
      simp [q]
    have hcsc : Fintype.card (Fin (r - q)) = Fintype.card {j : Fin r // j ∉ s} := by
      rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    let e₁ : Fin q ≃ {j : Fin r // j ∈ s} := Fintype.equivOfCardEq hcs
    let e₂ : Fin (r - q) ≃ {j : Fin r // j ∉ s} := Fintype.equivOfCardEq hcsc
    let τ : Equiv.Perm (Fin r) :=
      (splitEquiv hq).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
    have hre :
        ∑ a : Fin r → Fin D, T a * ((∏ j ∈ s, (t * b (a j))) * (∏ j ∈ sᶜ, x (a j))) =
          ∑ a : Fin r → Fin D,
            T (a ∘ τ) * ((∏ j ∈ s, (t * b (a j))) * (∏ j ∈ sᶜ, x (a j))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hT τ a]
    have hre2 :
        ∑ a : Fin r → Fin D, T a * ((∏ j ∈ s, (t * b (a j))) * (∏ j ∈ sᶜ, x (a j))) =
          ∑ a : Fin r → Fin D,
            T a * ((∏ j : Fin q, (t * b (a (splitEquiv hq (Sum.inl j))))) *
              (∏ j : Fin (r - q), x (a (splitEquiv hq (Sum.inr j))))) := by
      refine (Equiv.sum_comp (Equiv.arrowCongr τ (Equiv.refl (Fin D))) _).symm.trans ?_
      apply Finset.sum_congr rfl
      intro a _
      have hTa : T (a ∘ τ.symm) = T a := hT τ.symm a
      have happ : (Equiv.arrowCongr τ (Equiv.refl (Fin D))) a = a ∘ τ.symm := rfl
      rw [happ, hTa]
      congr 1
      congr 1
      · rw [← Finset.prod_coe_sort s, ← Equiv.prod_comp e₁]
        apply Finset.prod_congr rfl
        intro j _
        have hτ : τ.symm (e₁ j).1 = splitEquiv hq (Sum.inl j) := by
          apply τ.injective
          simp [τ]
        simp [hτ]
      · have hsc : ∀ j : Fin r, j ∈ sᶜ ↔ j ∉ s := fun j => Finset.mem_compl
        rw [← Finset.prod_coe_sort sᶜ]
        let e2' : Fin (r - q) ≃ {j : Fin r // j ∈ sᶜ} :=
          e₂.trans (Equiv.subtypeEquivRight (fun j => (hsc j).symm))
        rw [← Equiv.prod_comp e2']
        apply Finset.prod_congr rfl
        intro j _
        have hτ : τ.symm (e2' j).1 = splitEquiv hq (Sum.inr j) := by
          apply τ.injective
          simp [τ, e2']
        simp [hτ]
    rw [hre2]
    let em : (Fin q → Fin D) × (Fin (r - q) → Fin D) ≃ (Fin r → Fin D) :=
      { toFun := fun p => mergeIdx hq p.1 p.2
        invFun := fun a =>
          (fun j => a (splitEquiv hq (Sum.inl j)), fun j => a (splitEquiv hq (Sum.inr j)))
        left_inv := fun ⟨u, v⟩ => by ext j <;> simp [mergeIdx]
        right_inv := fun a => by
          ext l
          dsimp only [mergeIdx, Function.comp_apply]
          cases h : (splitEquiv hq).symm l with
          | inl j =>
            have hl : l = splitEquiv hq (Sum.inl j) := by rw [← h, Equiv.apply_symm_apply]
            simp [hl]
          | inr j =>
            have hl : l = splitEquiv hq (Sum.inr j) := by rw [← h, Equiv.apply_symm_apply]
            simp [hl] }
    rw [← Equiv.sum_comp em, Fintype.sum_prod_type]
    unfold diag contract
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [em, Equiv.coe_fn_mk, mergeIdx, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    ring
  rw [hexp]
  have hsplit_empty :
      ∑ s : Finset (Fin r),
          ∑ a : Fin r → Fin D, T a * ((∏ j ∈ s, (t * b (a j))) * (∏ j ∈ sᶜ, x (a j))) =
        diag T x +
          ∑ s ∈ Finset.univ.erase (∅ : Finset (Fin r)),
            ∑ a : Fin r → Fin D, T a * ((∏ j ∈ s, (t * b (a j))) * (∏ j ∈ sᶜ, x (a j))) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin r))), hempty]
  rw [hsplit_empty, add_sub_cancel_left]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Finset (Fin r) => s.card)
    (t := Finset.Icc 1 r)]
  · rw [← Finset.sum_attach (Finset.Icc 1 r)]
    apply Finset.sum_congr rfl
    intro q _
    have hq_le : q.1 ≤ r := (Finset.mem_Icc.mp q.2).2
    have hcongr :
        ∑ s ∈ (Finset.univ.erase ∅).filter (fun s : Finset (Fin r) => s.card = q.1),
            ∑ a : Fin r → Fin D, T a * ((∏ j ∈ s, (t * b (a j))) * (∏ j ∈ sᶜ, x (a j))) =
          ∑ _s ∈ (Finset.univ.erase ∅).filter (fun s : Finset (Fin r) => s.card = q.1),
            (t ^ q.1 * diag (contract T x hq_le) b) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hscard : s.card = q.1 := (Finset.mem_filter.mp hs).2
      have h1 := hs_eval s
      dsimp only at h1
      rw [h1]
      revert hq_le
      rw [← hscard]
      intro _
      rfl
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    congr 2
    have hfilt :
        (Finset.univ.erase (∅ : Finset (Fin r))).filter (fun s : Finset (Fin r) => s.card = q.1) =
          Finset.powersetCard q.1 (Finset.univ : Finset (Fin r)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro hcard
        refine ⟨?_, hcard⟩
        intro he
        rw [he, Finset.card_empty] at hcard
        have hq1 : 1 ≤ q.1 := (Finset.mem_Icc.mp q.2).1
        omega
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro s hs
    have hne : s ≠ ∅ := (Finset.mem_erase.mp hs).1
    have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hle : s.card ≤ r := by simpa using (Finset.card_le_univ s)
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩

noncomputable def dNat {D r n : ℕ} (T : Fin n → Tensor D r) (x y : Fin D → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (diag (T i) x - diag (T i) y) ^ 2)

lemma dNat_nonneg {D r n : ℕ} (T : Fin n → Tensor D r) (x y : Fin D → ℝ) :
    0 ≤ dNat T x y :=
  Real.sqrt_nonneg _

lemma dNat_self {D r n : ℕ} (T : Fin n → Tensor D r) (x : Fin D → ℝ) :
    dNat T x x = 0 := by
  simp [dNat]

lemma dNat_symm {D r n : ℕ} (T : Fin n → Tensor D r) (x y : Fin D → ℝ) :
    dNat T x y = dNat T y x := by
  unfold dNat
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dNat_triangle {D r n : ℕ} (T : Fin n → Tensor D r) (x y z : Fin D → ℝ) :
    dNat T x z ≤ dNat T x y + dNat T y z := by
  have h1 : Real.sqrt (∑ i : Fin n, (diag (T i) x - diag (T i) z) ^ 2) =
      (∑ i : Fin n, |diag (T i) x - diag (T i) z| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.rpow_two, sq_abs]
  have h2 : Real.sqrt (∑ i : Fin n, (diag (T i) x - diag (T i) y) ^ 2) =
      (∑ i : Fin n, |diag (T i) x - diag (T i) y| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.rpow_two, sq_abs]
  have h3 : Real.sqrt (∑ i : Fin n, (diag (T i) y - diag (T i) z) ^ 2) =
      (∑ i : Fin n, |diag (T i) y - diag (T i) z| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.rpow_two, sq_abs]
  unfold dNat
  rw [h1, h2, h3]
  have hmono : (∑ i : Fin n, |diag (T i) x - diag (T i) z| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      (∑ i : Fin n, (|diag (T i) x - diag (T i) y| +
        |diag (T i) y - diag (T i) z|) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    apply Real.rpow_le_rpow
    · exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
    · apply Finset.sum_le_sum
      intro i _
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le _ _ _) (by norm_num)
    · norm_num
  exact hmono.trans (Real.Lp_add_le_of_nonneg (s := Finset.univ)
    (f := fun i => |diag (T i) x - diag (T i) y|)
    (g := fun i => |diag (T i) y - diag (T i) z|) (by norm_num)
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _))

lemma dNat_zero_right_le {D r n : ℕ} {p : ℝ} (hp : 0 < p) (hr : 0 < r)
    {T : Fin n → Tensor D r} (hnorm : ∑ i : Fin n, injNorm p (T i) ^ 2 ≤ 1)
    {x : Fin D → ℝ} (hx : x ∈ Bp D p) :
    dNat T x 0 ≤ 1 := by
  unfold dNat
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin n, (diag (T i) x - diag (T i) 0) ^ 2
      = ∑ i : Fin n, (diag (T i) x) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [diag_zero hr, sub_zero]
    _ ≤ ∑ i : Fin n, injNorm p (T i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_diag_le_injNorm hp (T i) hx) 2
    _ ≤ 1 := hnorm

lemma dNat_le_lip_pDist {D r n : ℕ} {p : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    {T : Fin n → Tensor D r} (hSym : ∀ i, Symmetric (T i))
    (hnorm : ∑ i : Fin n, injNorm p (T i) ^ 2 ≤ 1)
    {x y : Fin D → ℝ} (hx : x ∈ Bp D p) (hy : y ∈ Bp D p) :
    dNat T x y ≤ (r : ℝ) ^ (r + 1) * pDist p x y := by
  unfold dNat
  have hrhs_nn : 0 ≤ (r : ℝ) ^ (r + 1) * pDist p x y :=
    mul_nonneg (by positivity) (pDist_nonneg x y)
  rw [← Real.sqrt_sq hrhs_nn]
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin n, (diag (T i) x - diag (T i) y) ^ 2
      ≤ ∑ i : Fin n, ((r : ℝ) ^ (r + 1) * injNorm p (T i) * pDist p x y) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_diag_sub_le hp hr (hSym i) hx hy) 2
    _ = ((r : ℝ) ^ (r + 1) * pDist p x y) ^ 2 * ∑ i : Fin n, injNorm p (T i) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ ((r : ℝ) ^ (r + 1) * pDist p x y) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hnorm (sq_nonneg _)
    _ = ((r : ℝ) ^ (r + 1) * pDist p x y) ^ 2 := mul_one _

noncomputable def C44 (r : ℕ) : ℝ :=
  (r : ℝ) * (2 : ℝ) ^ r * (r.factorial : ℝ) * (3 : ℝ) ^ r * (r : ℝ) ^ r

lemma C44_pos {r : ℕ} (hr : 0 < r) : 0 < C44 r := by
  unfold C44
  have hrp : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hfp : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos r)
  positivity

lemma one_le_C44 {r : ℕ} (hr : 0 < r) : 1 ≤ C44 r := by
  unfold C44
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  have h4 : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  have h5 : (1 : ℝ) ≤ (r : ℝ) ^ r := one_le_pow₀ h1
  have h12 : (1 : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ r := by nlinarith
  have h123 : (1 : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ r * (r.factorial : ℝ) := by nlinarith
  have h1234 : (1 : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ r * (r.factorial : ℝ) * (3 : ℝ) ^ r := by nlinarith
  nlinarith

lemma integral_dNat_sq_le {D r n : ℕ} {p : ℝ} (hr : 2 ≤ r) (hrD : r ≤ D)
    (hp : 2 * (r : ℝ) ≤ p) {T : Fin n → Tensor D r}
    (hSym : ∀ i, Symmetric (T i)) (hDF : ∀ i, DiagFree (T i))
    (hnorm : ∑ i : Fin n, injNorm p (T i) ^ 2 ≤ 1)
    {x : Fin D → ℝ} (hx : x ∈ Bp D p) {t : ℝ} (ht : 0 < t)
    (hu : (D : ℝ) ^ (-(1 / p)) * t ≤ 1) :
    ∫ b in Bp D p, (dNat T x (x + t • b)) ^ 2 ≤
      (C44 r) ^ 2 * ((D : ℝ) ^ (-(1 / p)) * t) ^ 2 * (volume (Bp D p)).toReal := by
  have hD : 0 < D := by omega
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hr0 : 0 < r := by omega
  have hp2 : 2 < p := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hp0 : 0 < p := by linarith
  let u : ℝ := (D : ℝ) ^ (-(1 / p)) * t
  have hu_nn : 0 ≤ u := mul_nonneg (Real.rpow_nonneg hD_pos.le _) ht.le
  have hsq_eq : ∀ b : Fin D → ℝ,
      (dNat T x (x + t • b)) ^ 2 = ∑ i : Fin n, (diag (T i) (x + t • b) - diag (T i) x) ^ 2 := by
    intro b
    unfold dNat
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hsq_eq]
  have hint_i : ∀ i : Fin n,
      IntegrableOn (fun b : Fin D → ℝ => (diag (T i) (x + t • b) - diag (T i) x) ^ 2)
        (Bp D p) volume := by
    intro i
    have hcont : Continuous (fun b : Fin D → ℝ => diag (T i) (x + t • b)) :=
      (continuous_diag (T i)).comp (continuous_const.add (continuous_id.const_smul t))
    let B : ℝ := (∑ a : Fin r → Fin D, |T i a|) * (1 + t) ^ r + |diag (T i) x|
    refine integrableOn_Bp_of_bound hp0 ((hcont.sub continuous_const).pow 2) (B ^ 2) fun b hb => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hbox : ∀ j : Fin D, |(x + t • b) j| ≤ 1 + t := fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc |x j + t * b j| ≤ |x j| + |t * b j| := abs_add_le _ _
        _ = |x j| + t * |b j| := by rw [abs_mul, abs_of_pos ht]
        _ ≤ 1 + t * 1 := add_le_add (abs_le_one_of_mem_Bp hp0 hx j)
            (mul_le_mul_of_nonneg_left (abs_le_one_of_mem_Bp hp0 hb j) ht.le)
        _ = 1 + t := by ring
    have hle : |diag (T i) (x + t • b) - diag (T i) x| ≤ B :=
      (abs_sub _ _).trans (add_le_add_left (abs_diag_le_on_box (T i) (by positivity) hbox) _)
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [integral_finset_sum' Finset.univ
    (fun i b => (diag (T i) (x + t • b) - diag (T i) x) ^ 2) fun i _ => hint_i i]
  have hsingle : ∀ i : Fin n,
      ∫ b in Bp D p, (diag (T i) (x + t • b) - diag (T i) x) ^ 2 ≤
        (C44 r) ^ 2 * u ^ 2 * injNorm p (T i) ^ 2 * (volume (Bp D p)).toReal := by
    intro i
    have hcs : ∀ b : Fin D → ℝ,
        (diag (T i) (x + t • b) - diag (T i) x) ^ 2 ≤
          (r : ℝ) * ∑ q ∈ (Finset.Icc 1 r).attach,
            ((r.choose q.1 : ℝ) * t ^ q.1 *
              diag (contract (T i) x (Finset.mem_Icc.mp q.2).2) b) ^ 2 := by
      intro b
      rw [diag_add_smul_sub (hSym i) x b t]
      have hsq := sq_sum_le_card_mul_sum_sq' (s := (Finset.Icc 1 r).attach)
        (f := fun q : {x // x ∈ Finset.Icc 1 r} =>
          (r.choose q.1 : ℝ) * t ^ q.1 *
            diag (contract (T i) x (Finset.mem_Icc.mp q.2).2) b)
      have hcard : ((Finset.Icc 1 r).attach.card : ℝ) = r := by
        rw [Finset.card_attach, Nat.card_Icc]
        simp
      rwa [hcard] at hsq
    let termQ : {q // q ∈ Finset.Icc 1 r} → (Fin D → ℝ) → ℝ := fun q b =>
      ((r.choose q.1 : ℝ) * t ^ q.1 *
        diag (contract (T i) x (Finset.mem_Icc.mp q.2).2) b) ^ 2
    have hint_q : ∀ q : {q // q ∈ Finset.Icc 1 r},
        IntegrableOn (termQ q) (Bp D p) volume := fun q => by
      let A := contract (T i) x (Finset.mem_Icc.mp q.2).2
      let B : ℝ := |(r.choose q.1 : ℝ) * t ^ q.1| * (∑ a : Fin q.1 → Fin D, |A a|)
      refine integrableOn_Bp_of_bound hp0 ((continuous_const.mul (continuous_diag A)).pow 2)
        (B ^ 2) fun b hb => ?_
      dsimp only [termQ]
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul]
      have hd := abs_diag_le_on_box A zero_le_one (fun j => abs_le_one_of_mem_Bp hp0 hb j)
      rw [one_pow, mul_one] at hd
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) 2
    have hmono := MeasureTheory.setIntegral_mono_on (hint_i i)
      ((integrable_finset_sum' (Finset.Icc 1 r).attach termQ fun q _ => hint_q q).const_mul
        (r : ℝ))
      (measurableSet_Bp hp0) (fun b _ => hcs b)
    rw [MeasureTheory.integral_const_mul,
      integral_finset_sum' (Finset.Icc 1 r).attach termQ fun q _ => hint_q q] at hmono
    have hq_bd : ∀ q ∈ (Finset.Icc 1 r).attach,
        ∫ b in Bp D p,
            ((r.choose q.1 : ℝ) * t ^ q.1 *
              diag (contract (T i) x (Finset.mem_Icc.mp q.2).2) b) ^ 2 ≤
          ((2 : ℝ) ^ r * (r.factorial : ℝ) * (3 : ℝ) ^ r * (r : ℝ) ^ r) ^ 2 *
            u ^ 2 * injNorm p (T i) ^ 2 * (volume (Bp D p)).toReal := by
      intro q _
      have hq1 : 1 ≤ q.1 := (Finset.mem_Icc.mp q.2).1
      have hqr : q.1 ≤ r := (Finset.mem_Icc.mp q.2).2
      have hrew : ∀ b : Fin D → ℝ,
          ((r.choose q.1 : ℝ) * t ^ q.1 *
              diag (contract (T i) x hqr) b) ^ 2 =
            ((r.choose q.1 : ℝ) ^ 2 * t ^ (2 * q.1)) *
              (diag (contract (T i) x hqr) b) ^ 2 := fun b => by
        rw [mul_pow, mul_pow, pow_mul']
      simp_rw [hrew, MeasureTheory.integral_const_mul]
      have h43 := integral_diag_sq_le hD hp2 (hqr.trans hrD)
        (contract_symmetric (hSym i) x hqr) (contract_diagFree (hDF i) x hqr)
      have hfr := frobSq_contract_le hp hr0 hq1 hqr (hSym i) hx
      have hch : (r.choose q.1 : ℝ) ≤ (2 : ℝ) ^ r := by
        exact_mod_cast Nat.choose_le_two_pow r q.1
      have hfac : (q.1.factorial : ℝ) ≤ (r.factorial : ℝ) ^ 2 := by
        have h1 : (q.1.factorial : ℝ) ≤ (r.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le hqr
        have h2 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        nlinarith
      have hu_pow : t ^ (2 * q.1) * (D : ℝ) ^ (-(2 * (q.1 : ℝ) / p)) ≤ u ^ 2 := by
        have heq : t ^ (2 * q.1) * (D : ℝ) ^ (-(2 * (q.1 : ℝ) / p)) = u ^ (2 * q.1) := by
          dsimp only [u]
          rw [mul_pow, ← Real.rpow_natCast ((D : ℝ) ^ (-(1 / p))),
            ← Real.rpow_mul hD_pos.le, mul_comm]
          congr 2
          push_cast
          ring
        rw [heq]
        have hle : (u ^ 2) ^ q.1 ≤ (u ^ 2) ^ 1 :=
          pow_le_pow_of_le_one (sq_nonneg u) (by nlinarith) hq1
        rwa [← pow_mul, pow_one] at hle
      have hV_nn : 0 ≤ (volume (Bp D p)).toReal := ENNReal.toReal_nonneg
      calc ((r.choose q.1 : ℝ) ^ 2 * t ^ (2 * q.1)) *
              ∫ b in Bp D p, (diag (contract (T i) x hqr) b) ^ 2
          ≤ ((r.choose q.1 : ℝ) ^ 2 * t ^ (2 * q.1)) *
              ((q.1.factorial : ℝ) * (D : ℝ) ^ (-(2 * (q.1 : ℝ) / p)) *
                frobSq (contract (T i) x hqr) * (volume (Bp D p)).toReal) :=
            mul_le_mul_of_nonneg_left h43 (by positivity)
        _ = (r.choose q.1 : ℝ) ^ 2 * (q.1.factorial : ℝ) *
              (t ^ (2 * q.1) * (D : ℝ) ^ (-(2 * (q.1 : ℝ) / p))) *
              frobSq (contract (T i) x hqr) * (volume (Bp D p)).toReal := by ring
        _ ≤ ((2 : ℝ) ^ r) ^ 2 * (r.factorial : ℝ) ^ 2 * u ^ 2 *
              ((3 : ℝ) ^ (2 * r) * (r : ℝ) ^ (2 * r) * injNorm p (T i) ^ 2) *
              (volume (Bp D p)).toReal := by
            have h1 : (r.choose q.1 : ℝ) ^ 2 * (q.1.factorial : ℝ) ≤
                ((2 : ℝ) ^ r) ^ 2 * (r.factorial : ℝ) ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hch 2) hfac
                (Nat.cast_nonneg _) (by positivity)
            have h2 : (r.choose q.1 : ℝ) ^ 2 * (q.1.factorial : ℝ) *
                (t ^ (2 * q.1) * (D : ℝ) ^ (-(2 * (q.1 : ℝ) / p))) ≤
                ((2 : ℝ) ^ r) ^ 2 * (r.factorial : ℝ) ^ 2 * u ^ 2 :=
              mul_le_mul h1 hu_pow (by positivity) (by positivity)
            have h3 := mul_le_mul h2 hfr (frobSq_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right h3 hV_nn
        _ = ((2 : ℝ) ^ r * (r.factorial : ℝ) * (3 : ℝ) ^ r * (r : ℝ) ^ r) ^ 2 *
              u ^ 2 * injNorm p (T i) ^ 2 * (volume (Bp D p)).toReal := by
            have h3p : (3 : ℝ) ^ (2 * r) = ((3 : ℝ) ^ r) ^ 2 := by
              rw [mul_comm, pow_mul]
            have hrp : (r : ℝ) ^ (2 * r) = ((r : ℝ) ^ r) ^ 2 := by
              rw [mul_comm, pow_mul]
            rw [h3p, hrp]
            ring
    calc ∫ b in Bp D p, (diag (T i) (x + t • b) - diag (T i) x) ^ 2
        ≤ (r : ℝ) * ∑ q ∈ (Finset.Icc 1 r).attach,
            ∫ b in Bp D p, ((r.choose q.1 : ℝ) * t ^ q.1 *
              diag (contract (T i) x (Finset.mem_Icc.mp q.2).2) b) ^ 2 := hmono
      _ ≤ (r : ℝ) * ∑ _q ∈ (Finset.Icc 1 r).attach,
            (((2 : ℝ) ^ r * (r.factorial : ℝ) * (3 : ℝ) ^ r * (r : ℝ) ^ r) ^ 2 *
              u ^ 2 * injNorm p (T i) ^ 2 * (volume (Bp D p)).toReal) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hq_bd) (Nat.cast_nonneg r)
      _ = (C44 r) ^ 2 * u ^ 2 * injNorm p (T i) ^ 2 * (volume (Bp D p)).toReal := by
          rw [Finset.sum_const, Finset.card_attach, Nat.card_Icc, nsmul_eq_mul]
          simp only [add_tsub_cancel_right, C44]
          ring
  calc ∑ i : Fin n, ∫ b in Bp D p, (diag (T i) (x + t • b) - diag (T i) x) ^ 2
      ≤ ∑ i : Fin n, ((C44 r) ^ 2 * u ^ 2 * injNorm p (T i) ^ 2 * (volume (Bp D p)).toReal) :=
        Finset.sum_le_sum fun i _ => hsingle i
    _ = ((C44 r) ^ 2 * u ^ 2 * (volume (Bp D p)).toReal) * ∑ i : Fin n, injNorm p (T i) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ ((C44 r) ^ 2 * u ^ 2 * (volume (Bp D p)).toReal) * 1 :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (C44 r) ^ 2 * u ^ 2 * (volume (Bp D p)).toReal := mul_one _

noncomputable def Cp (p : ℝ) : ℝ :=
  Real.exp p * p

lemma one_le_Cp {p : ℝ} (hp : 2 ≤ p) : 1 ≤ Cp p := by
  unfold Cp
  have h1 : (1 : ℝ) ≤ Real.exp p := Real.one_le_exp (by linarith)
  nlinarith

lemma bernoulli_rpow {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) :
    1 + q * t ≤ (1 + t) ^ q := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  have hq_gt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
  have hPQ : q.HolderConjugate (q / (q - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq_gt, ?_⟩
    have hq0 : q ≠ 0 := by linarith
    have hq1' : q - 1 ≠ 0 := by linarith
    field_simp
    ring
  have ha_nn : 0 ≤ 1 + q * t := by nlinarith
  have hy := Real.young_inequality_of_nonneg
    (Real.rpow_nonneg ha_nn (1 / q)) zero_le_one hPQ
  rw [mul_one, Real.one_rpow, ← Real.rpow_mul ha_nn, one_div_mul_cancel (by linarith : q ≠ 0),
    Real.rpow_one] at hy
  have hrhs : (1 + q * t) / q + 1 / (q / (q - 1)) = 1 + t := by
    have hq0 : q ≠ 0 := by linarith
    have hq1' : q - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hrhs] at hy
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ha_nn (1 / q)) hy (by linarith : 0 ≤ q)
  rwa [← Real.rpow_mul ha_nn, one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one] at hpow

lemma uniform_convexity_unit {p u : ℝ} (hp : 2 ≤ p) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ((1 + u) ^ p + (1 - u) ^ p) / 2 ≤ (1 + Cp p * u ^ 2) ^ (p / 2) := by
  have h1 : (1 + u) ^ p ≤ Real.exp (p * u) := by
    calc (1 + u) ^ p ≤ (Real.exp u) ^ p :=
          Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp u]) (by linarith)
      _ = Real.exp (p * u) := by rw [← Real.exp_mul, mul_comm]
  have h2 : (1 - u) ^ p ≤ Real.exp (-(p * u)) := by
    calc (1 - u) ^ p ≤ (Real.exp (-u)) ^ p :=
          Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp (-u)]) (by linarith)
      _ = Real.exp (-(p * u)) := by rw [← Real.exp_mul]; congr 1; ring
  let x : ℝ := p * u
  have hx0 : 0 ≤ x := mul_nonneg (by linarith) hu0
  have hxp : x ≤ p := by dsimp only [x]; nlinarith
  have hid : Real.exp x + Real.exp (-x) - 2 = (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
    have ha : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hb : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hc : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hdiff_nn : 0 ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  have hdiff_le : Real.exp (x / 2) - Real.exp (-(x / 2)) ≤ Real.exp (p / 2) * x := by
    have hfac : Real.exp (x / 2) - Real.exp (-(x / 2)) =
        Real.exp (x / 2) * (1 - Real.exp (-x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have hle1 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
    have hle2 : Real.exp (x / 2) ≤ Real.exp (p / 2) := Real.exp_le_exp.mpr (by linarith)
    rw [hfac]
    exact (mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hle2 hx0)
  have hsq_le : Real.exp x + Real.exp (-x) - 2 ≤ Real.exp p * x ^ 2 := by
    rw [hid]
    calc (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2
        ≤ (Real.exp (p / 2) * x) ^ 2 := pow_le_pow_left₀ hdiff_nn hdiff_le 2
      _ = Real.exp (p / 2) ^ 2 * x ^ 2 := mul_pow _ _ _
      _ = Real.exp p * x ^ 2 := by
          rw [sq (Real.exp (p / 2)), ← Real.exp_add]
          congr 2; ring
  have hlin : ((1 + u) ^ p + (1 - u) ^ p) / 2 ≤ 1 + (p / 2) * (Cp p * u ^ 2) := by
    have hsum : Real.exp (p * u) + Real.exp (-(p * u)) ≤ 2 + Real.exp p * (p * u) ^ 2 := by
      linarith
    have hcp : 1 + (p / 2) * (Cp p * u ^ 2) = (2 + Real.exp p * (p * u) ^ 2) / 2 := by
      unfold Cp; ring
    rw [hcp]
    linarith
  have hbern := bernoulli_rpow (q := p / 2) (t := Cp p * u ^ 2) (by linarith)
    (mul_nonneg ((zero_le_one).trans (one_le_Cp hp)) (sq_nonneg u))
  exact hlin.trans hbern

lemma uniform_convexity_1d {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    (|a + b| ^ p + |a - b| ^ p) / 2 ≤ (a ^ 2 + Cp p * b ^ 2) ^ (p / 2) := by
  have hCp1 : 1 ≤ Cp p := one_le_Cp hp
  have hp0 : 0 < p := by linarith
  have habs_eq : |a + b| ^ p + |a - b| ^ p = (|a| + |b|) ^ p + |(|a| - |b|)| ^ p := by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)]
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, add_comm (|a + b| ^ p)]
      have h1 : |a - b| = a + -b := abs_of_nonneg (by linarith)
      have h2 : |a + b| = |a - -b| := by ring_nf
      rw [h1, h2]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb, add_comm (|a + b| ^ p)]
      have h1 : |a - b| = -a + b := by
        rw [abs_of_nonpos (by linarith)]; ring
      have h2 : |a + b| = |-a - b| := by
        rw [← abs_neg (a + b)]; ring_nf
      rw [h1, h2]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]
      have h1 : |a + b| = -a + -b := by
        rw [abs_of_nonpos (by linarith)]; ring
      have h2 : |a - b| = |-a - -b| := by
        rw [← abs_neg (a - b)]; ring_nf
      rw [h1, h2]
  rw [habs_eq, ← sq_abs a, ← sq_abs b]
  set x : ℝ := |a|
  set y : ℝ := |b|
  have hx : 0 ≤ x := abs_nonneg a
  have hy : 0 ≤ y := abs_nonneg b
  by_cases hxy : y ≤ x
  · by_cases hx0 : x = 0
    · have hy0 : y = 0 := le_antisymm (hxy.trans_eq hx0) hy
      simp only [hx0, hy0, add_zero, sub_self, abs_zero, Real.zero_rpow hp0.ne',
        zero_div, sq, mul_zero]
      exact Real.rpow_nonneg le_rfl _
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hu := uniform_convexity_unit hp (div_nonneg hy hxp.le)
        ((div_le_one hxp).mpr hxy)
      have hmul := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hxp.le p)
      have hlhs : x ^ p * (((1 + y / x) ^ p + (1 - y / x) ^ p) / 2) =
          ((x + y) ^ p + |x - y| ^ p) / 2 := by
        rw [mul_div_assoc', mul_add, ← Real.mul_rpow hxp.le (by positivity),
          ← Real.mul_rpow hxp.le (sub_nonneg.mpr ((div_le_one hxp).mpr hxy)),
          mul_add, mul_one, mul_div_cancel₀ _ hxp.ne',
          mul_sub, mul_one, mul_div_cancel₀ _ hxp.ne', abs_of_nonneg (sub_nonneg.mpr hxy)]
      have hrhs : x ^ p * (1 + Cp p * (y / x) ^ 2) ^ (p / 2) =
          (x ^ 2 + Cp p * y ^ 2) ^ (p / 2) := by
        have hxp2 : x ^ p = (x ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hx]
          congr 1; ring
        rw [hxp2, ← Real.mul_rpow (sq_nonneg x) (by positivity)]
        congr 1
        field_simp [hxp.ne']
      rwa [hlhs, hrhs] at hmul
  · push Not at hxy
    have hyp : 0 < y := lt_of_le_of_lt hx hxy
    have hu := uniform_convexity_unit hp (div_nonneg hx hyp.le)
      ((div_le_one hyp).mpr hxy.le)
    have hmul := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hyp.le p)
    have hlhs : y ^ p * (((1 + x / y) ^ p + (1 - x / y) ^ p) / 2) =
        ((x + y) ^ p + |x - y| ^ p) / 2 := by
      rw [mul_div_assoc', mul_add, ← Real.mul_rpow hyp.le (by positivity),
        ← Real.mul_rpow hyp.le (sub_nonneg.mpr ((div_le_one hyp).mpr hxy.le)),
        mul_add, mul_one, mul_div_cancel₀ _ hyp.ne',
        mul_sub, mul_one, mul_div_cancel₀ _ hyp.ne', add_comm y x,
        ← abs_neg (x - y), neg_sub, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    have hrhs : y ^ p * (1 + Cp p * (x / y) ^ 2) ^ (p / 2) =
        (y ^ 2 + Cp p * x ^ 2) ^ (p / 2) := by
      have hyp2 : y ^ p = (y ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hy]
        congr 1; ring
      rw [hyp2, ← Real.mul_rpow (sq_nonneg y) (by positivity)]
      congr 1
      field_simp [hyp.ne']
    rw [hlhs, hrhs] at hmul
    refine hmul.trans (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
    have hdiff : (x ^ 2 + Cp p * y ^ 2) - (y ^ 2 + Cp p * x ^ 2) =
        (Cp p - 1) * (y ^ 2 - x ^ 2) := by ring
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy.le 2
    nlinarith

lemma uniform_convexity_Lp {D : ℕ} {p : ℝ} (hp : 2 ≤ p) (x y : Fin D → ℝ) :
    ((∑ j : Fin D, |x j + y j| ^ p) + (∑ j : Fin D, |x j - y j| ^ p)) / 2 ≤
      ((∑ j : Fin D, |x j| ^ p) ^ (2 / p) +
        Cp p * (∑ j : Fin D, |y j| ^ p) ^ (2 / p)) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have hCp_nn : 0 ≤ Cp p := (zero_le_one).trans (one_le_Cp hp)
  have hsum : ((∑ j : Fin D, |x j + y j| ^ p) + (∑ j : Fin D, |x j - y j| ^ p)) / 2 ≤
      ∑ j : Fin D, ((x j) ^ 2 + Cp p * (y j) ^ 2) ^ (p / 2) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => uniform_convexity_1d hp (x j) (y j)
  have hmink := Real.Lp_add_le_of_nonneg (s := Finset.univ)
    (f := fun j : Fin D => (x j) ^ 2) (g := fun j : Fin D => Cp p * (y j) ^ 2)
    (p := p / 2) (by linarith) (fun _ _ => sq_nonneg _)
    (fun _ _ => mul_nonneg hCp_nn (sq_nonneg _))
  have h1 : 1 / (p / 2) = 2 / p := by field_simp [hp0.ne']
  rw [h1] at hmink
  have hf_eq : ∑ j : Fin D, ((x j) ^ 2) ^ (p / 2) = ∑ j : Fin D, |x j| ^ p := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  have hg_eq : (∑ j : Fin D, (Cp p * (y j) ^ 2) ^ (p / 2)) ^ (2 / p) =
      Cp p * (∑ j : Fin D, |y j| ^ p) ^ (2 / p) := by
    have hterm : ∀ j : Fin D, (Cp p * (y j) ^ 2) ^ (p / 2) = Cp p ^ (p / 2) * |y j| ^ p := by
      intro j
      rw [Real.mul_rpow hCp_nn (sq_nonneg _), ← sq_abs, ← Real.rpow_two,
        ← Real.rpow_mul (abs_nonneg _)]
      congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg hCp_nn _)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hCp_nn,
      show p / 2 * (2 / p) = 1 by field_simp [hp0.ne'], Real.rpow_one]
  rw [hf_eq, hg_eq] at hmink
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _) _)
    hmink (by linarith : 0 ≤ p / 2)
  rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _),
    show 2 / p * (p / 2) = 1 by field_simp [hp0.ne'], Real.rpow_one] at hpow
  exact hsum.trans hpow

lemma mem_smul_Bp_iff {D : ℕ} {p R : ℝ} (hR : 0 < R) (y : Fin D → ℝ) :
    y ∈ R • Bp D p ↔ ∑ j : Fin D, |y j| ^ p ≤ R ^ p := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hsum : ∑ j : Fin D, |(R • z) j| ^ p = R ^ p * ∑ j : Fin D, |z j| ^ p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hR,
        Real.mul_rpow hR.le (abs_nonneg _)]
    rw [hsum]
    exact (mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hR.le p)).trans (by rw [mul_one])
  · intro hy
    refine ⟨R⁻¹ • y, ?_, by simp [smul_smul, mul_inv_cancel₀ hR.ne']⟩
    change (∑ j : Fin D, |(R⁻¹ • y) j| ^ p) ≤ 1
    have hsum : ∑ j : Fin D, |(R⁻¹ • y) j| ^ p = (R ^ p)⁻¹ * ∑ j : Fin D, |y j| ^ p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hR),
        Real.mul_rpow (inv_nonneg.mpr hR.le) (abs_nonneg _), Real.inv_rpow hR.le]
    rw [hsum]
    calc (R ^ p)⁻¹ * ∑ j : Fin D, |y j| ^ p
        ≤ (R ^ p)⁻¹ * R ^ p := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 1 := inv_mul_cancel₀ (Real.rpow_pos_of_pos hR p).ne'

lemma isClosed_smul_Bp {D : ℕ} {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    IsClosed (R • Bp D p) := by
  have heq : R • Bp D p = (fun y : Fin D → ℝ => ∑ j : Fin D, |y j| ^ p) ⁻¹' Set.Iic (R ^ p) := by
    ext y; exact mem_smul_Bp_iff hR y
  rw [heq]
  exact isClosed_Iic.preimage (continuous_sum_abs_rpow hp)

lemma volume_half_ball_bound {D : ℕ} {p : ℝ} (hp : 2 ≤ p) {x : Fin D → ℝ} (hx : x ∈ Bp D p)
    {t : ℝ} (ht : 0 < t) :
    let R : ℝ := Real.sqrt (t ^ 2 + Cp p)
    volume (Bp D p) ≤ 2 * volume {b ∈ Bp D p | x + t • b ∈ R • Bp D p} := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have hCp1 : 1 ≤ Cp p := one_le_Cp hp
  let R : ℝ := Real.sqrt (t ^ 2 + Cp p)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = t ^ 2 + Cp p := Real.sq_sqrt (by positivity)
  let A : Set (Fin D → ℝ) := {b ∈ Bp D p | x + t • b ∈ R • Bp D p}
  have hcov : Bp D p ⊆ A ∪ (Neg.neg ⁻¹' A) := by
    intro b hb
    have huc := uniform_convexity_Lp hp (t • b) x
    have htb : (∑ j : Fin D, |(t • b) j| ^ p) ^ (2 / p) ≤ t ^ 2 := by
      have h1 : ∑ j : Fin D, |(t • b) j| ^ p = t ^ p * ∑ j : Fin D, |b j| ^ p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht,
          Real.mul_rpow ht.le (abs_nonneg _)]
      rw [h1]
      calc (t ^ p * ∑ j : Fin D, |b j| ^ p) ^ (2 / p)
          ≤ (t ^ p * 1) ^ (2 / p) := Real.rpow_le_rpow
            (mul_nonneg (Real.rpow_nonneg ht.le p)
              (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
            (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.le p)) (by positivity)
        _ = t ^ 2 := by
            rw [mul_one, ← Real.rpow_mul ht.le, mul_div_cancel₀ _ hp0.ne', Real.rpow_two]
    have hx_le : (∑ j : Fin D, |x j| ^ p) ^ (2 / p) ≤ 1 := by
      calc (∑ j : Fin D, |x j| ^ p) ^ (2 / p)
          ≤ 1 ^ (2 / p) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) hx (by positivity)
        _ = 1 := Real.one_rpow _
    have hsum_le : ((∑ j : Fin D, |(t • b) j + x j| ^ p) +
        (∑ j : Fin D, |(t • b) j - x j| ^ p)) / 2 ≤ R ^ p := by
      have hRp : R ^ p = (t ^ 2 + Cp p) ^ (p / 2) := by
        rw [← hR_sq, ← Real.rpow_two, ← Real.rpow_mul hR_pos.le]
        congr 1; ring
      rw [hRp]
      refine huc.trans (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
      nlinarith
    have hpos_eq : ∑ j : Fin D, |(t • b) j + x j| ^ p = ∑ j : Fin D, |(x + t • b) j| ^ p := by
      apply Finset.sum_congr rfl; intro j _; simp [add_comm]
    have hneg_eq : ∑ j : Fin D, |(t • b) j - x j| ^ p =
        ∑ j : Fin D, |(x + t • (-b)) j| ^ p := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply]
      rw [← abs_neg (t * b j - x j)]
      ring_nf
    rw [hpos_eq, hneg_eq] at hsum_le
    by_cases h1 : ∑ j : Fin D, |(x + t • b) j| ^ p ≤ R ^ p
    · exact Or.inl ⟨hb, (mem_smul_Bp_iff hR_pos _).mpr h1⟩
    · refine Or.inr ⟨neg_mem_Bp hb, (mem_smul_Bp_iff hR_pos _).mpr ?_⟩
      linarith
  have hneg_vol : volume (Neg.neg ⁻¹' A) = volume A :=
    measurePreserving_neg_pi.measure_preimage
      (by
        have hA : MeasurableSet A :=
          (measurableSet_Bp hp0).inter ((isClosed_smul_Bp hp0 hR_pos).preimage
            (continuous_const.add (continuous_id.const_smul t))).measurableSet
        exact hA.nullMeasurableSet)
  calc volume (Bp D p)
      ≤ volume (A ∪ Neg.neg ⁻¹' A) := measure_mono hcov
    _ ≤ volume A + volume (Neg.neg ⁻¹' A) := measure_union_le _ _
    _ = 2 * volume A := by rw [hneg_vol, two_mul]

lemma exists_net_of_card_bound {D : ℕ} {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ)
    (dist : (Fin D → ℝ) → (Fin D → ℝ) → ℝ)
    (hself : ∀ x, dist x x = 0) (hsymm : ∀ x y, dist x y = dist y x)
    (Nmax : ℕ)
    (hcard : ∀ S : Finset (Fin D → ℝ),
      (∀ x ∈ S, x ∈ Bp D p) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) →
      S.card ≤ Nmax) :
    ∃ N : Finset (Fin D → ℝ),
      N.Nonempty ∧ (∀ y ∈ N, y ∈ Bp D p) ∧ N.card ≤ Nmax ∧
        (∀ x ∈ Bp D p, ∃ y ∈ N, dist x y < δ) := by
  classical
  let P : ℕ → Prop := fun m => ∃ S : Finset (Fin D → ℝ),
    (∀ x ∈ S, x ∈ Bp D p) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) ∧ S.card = m
  let k : ℕ := Nat.findGreatest P Nmax
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  have hPk : P k := Nat.findGreatest_spec (Nat.zero_le Nmax) hP0
  have hk_le : k ≤ Nmax := Nat.findGreatest_le Nmax
  obtain ⟨S, hS_mem, hS_sep, hS_card⟩ := hPk
  have hcov : ∀ x ∈ Bp D p, ∃ y ∈ S, dist x y < δ := by
    intro x hx
    by_contra hno
    push Not at hno
    have hx_nmem : x ∉ S := by
      intro hxs
      have := hno x hxs
      rw [hself x] at this
      linarith
    have hS'_mem : ∀ z ∈ insert x S, z ∈ Bp D p := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact hx
      · exact hS_mem z hzs
    have hS'_sep : ∀ z ∈ insert x S, ∀ w ∈ insert x S, z ≠ w → δ ≤ dist z w := by
      intro z hz w hw hzw
      rcases Finset.mem_insert.mp hz with rfl | hzs <;>
        rcases Finset.mem_insert.mp hw with rfl | hws
      · exact (hzw rfl).elim
      · exact hno w hws
      · rw [hsymm]; exact hno z hzs
      · exact hS_sep z hzs w hws hzw
    have hS'_card : (insert x S).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hx_nmem, hS_card]
    have hle_Nmax : k + 1 ≤ Nmax := hS'_card ▸ hcard (insert x S) hS'_mem hS'_sep
    have hP_succ : P (k + 1) := ⟨insert x S, hS'_mem, hS'_sep, hS'_card⟩
    have := Nat.le_findGreatest hle_Nmax hP_succ
    omega
  have hne : S.Nonempty := by
    obtain ⟨y, hy, _⟩ := hcov 0 (zero_mem_Bp hp)
    exact ⟨y, hy⟩
  exact ⟨S, hne, hS_mem, hS_card ▸ hk_le, hcov⟩

lemma exists_dNat_net_large {D r n : ℕ} {p s : ℝ} (hr : 2 ≤ r) (hrD : r ≤ D)
    (hp : 2 * (r : ℝ) ≤ p) {T : Fin n → Tensor D r}
    (hSym : ∀ i, Symmetric (T i)) (hDF : ∀ i, DiagFree (T i))
    (hnorm : ∑ i : Fin n, injNorm p (T i) ^ 2 ≤ 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ N : Finset (Fin D → ℝ),
      N.Nonempty ∧ (∀ y ∈ N, y ∈ Bp D p) ∧
        (N.card : ℝ) ≤ 4 * Real.exp (8 * Cp p * (C44 r) ^ 2 *
          (D : ℝ) ^ (1 - 2 / p) / s ^ 2) ∧
        (∀ x ∈ Bp D p, ∃ y ∈ N, dNat T x y < s) := by
  have hD : 0 < D := by omega
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hr0 : 0 < r := by omega
  have hp2 : 2 ≤ p := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hp0 : 0 < p := by linarith
  have hC44_pos : 0 < C44 r := C44_pos hr0
  have hC44_ge1 : 1 ≤ C44 r := one_le_C44 hr0
  have hCp_ge1 : 1 ≤ Cp p := one_le_Cp hp2
  let t : ℝ := (s / (4 * C44 r)) * (D : ℝ) ^ (1 / p)
  have ht_pos : 0 < t := by positivity
  have hu_eq : (D : ℝ) ^ (-(1 / p)) * t = s / (4 * C44 r) := by
    dsimp only [t]
    rw [← mul_assoc, mul_comm ((D : ℝ) ^ (-(1 / p))), mul_assoc,
      ← Real.rpow_add hD_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hu_le : (D : ℝ) ^ (-(1 / p)) * t ≤ 1 := by
    rw [hu_eq, div_le_one (by positivity)]
    linarith
  let R : ℝ := Real.sqrt (t ^ 2 + Cp p)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = t ^ 2 + Cp p := Real.sq_sqrt (by positivity)
  let Bbound : ℝ := 4 * Real.exp (8 * Cp p * (C44 r) ^ 2 * (D : ℝ) ^ (1 - 2 / p) / s ^ 2)
  have hBbound_nn : 0 ≤ Bbound := by positivity
  have hpack : ∀ S : Finset (Fin D → ℝ),
      (∀ x ∈ S, x ∈ Bp D p) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → s ≤ dNat T x y) →
      S.card ≤ Nat.floor Bbound := by
    intro S hS_mem hS_sep
    refine Nat.le_floor ?_
    let G0 : (Fin D → ℝ) → Set (Fin D → ℝ) := fun x =>
      {b ∈ Bp D p | dNat T x (x + t • b) < s / 2 ∧ x + t • b ∈ R • Bp D p}
    let G : (Fin D → ℝ) → Set (Fin D → ℝ) := fun x => (fun b => x + t • b) '' G0 x
    have hcont_d : ∀ x : Fin D → ℝ, Continuous (fun y : Fin D → ℝ => dNat T x y) :=
      fun x => continuous_dNat T x
    have haff_cont : ∀ x : Fin D → ℝ, Continuous (fun b : Fin D → ℝ => x + t • b) :=
      fun x => continuous_const.add (continuous_id.const_smul t)
    have hG_meas : ∀ x : Fin D → ℝ, MeasurableSet (G x) := by
      intro x
      have hG0_meas : MeasurableSet (G0 x) := by
        have h1 : MeasurableSet (Bp D p) := measurableSet_Bp hp0
        have h2 : MeasurableSet {b : Fin D → ℝ | dNat T x (x + t • b) < s / 2} :=
          (isOpen_Iio.preimage ((hcont_d x).comp (haff_cont x))).measurableSet
        have h3 : MeasurableSet {b : Fin D → ℝ | x + t • b ∈ R • Bp D p} :=
          ((isClosed_smul_Bp hp0 hR_pos).preimage (haff_cont x)).measurableSet
        exact h1.inter (h2.inter h3)
      have heq : G x = (fun y => t⁻¹ • (y - x)) ⁻¹' G0 x := by
        ext y
        constructor
        · rintro ⟨b, hb, rfl⟩
          change t⁻¹ • (x + t • b - x) ∈ G0 x
          rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        · intro hy
          refine ⟨t⁻¹ • (y - x), hy, ?_⟩
          dsimp only
          rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
      rw [heq]
      have hmeas_aff : Measurable (fun y : Fin D → ℝ => t⁻¹ • (y - x)) :=
        ((continuous_id.sub continuous_const).const_smul t⁻¹).measurable
      exact hG0_meas.preimage hmeas_aff
    have hG0_vol : ∀ x ∈ S,
        (volume (Bp D p)).toReal / 4 ≤ (volume (G0 x)).toReal := by
      intro x hxS
      have hx := hS_mem x hxS
      let E1 : Set (Fin D → ℝ) := {b ∈ Bp D p | s / 2 ≤ dNat T x (x + t • b)}
      let A : Set (Fin D → ℝ) := {b ∈ Bp D p | x + t • b ∈ R • Bp D p}
      let E2 : Set (Fin D → ℝ) := Bp D p \ A
      have hE1_meas : MeasurableSet E1 :=
        (measurableSet_Bp hp0).inter (isClosed_Ici.preimage ((hcont_d x).comp
          (haff_cont x))).measurableSet
      have hA_meas : MeasurableSet A :=
        (measurableSet_Bp hp0).inter ((isClosed_smul_Bp hp0 hR_pos).preimage
          (haff_cont x)).measurableSet
      have hE1_bd : (volume E1).toReal ≤ (volume (Bp D p)).toReal / 4 := by
        have hmarkov : (s / 2) ^ 2 * (volume E1).toReal ≤
            ∫ b in Bp D p, (dNat T x (x + t • b)) ^ 2 := by
          have h1 : (s / 2) ^ 2 * (volume E1).toReal = ∫ _b in E1, (s / 2) ^ 2 := by
            rw [MeasureTheory.setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
          rw [h1]
          have hE1_fin : volume E1 < ⊤ :=
            lt_of_le_of_lt (measure_mono (fun _ hb => hb.1)) (volume_Bp_lt_top hp0)
          have hint_d : IntegrableOn (fun b : Fin D → ℝ => (dNat T x (x + t • b)) ^ 2)
              (Bp D p) volume := by
            let B : ℝ := ∑ i : Fin n,
              ((∑ a : Fin r → Fin D, |T i a|) * (1 + t) ^ r + |diag (T i) x|) ^ 2
            refine integrableOn_Bp_of_bound hp0 (((hcont_d x).comp (haff_cont x)).pow 2) B
              fun b hb => ?_
            rw [abs_of_nonneg (sq_nonneg _)]
            unfold dNat
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            apply Finset.sum_le_sum
            intro i _
            rw [← sq_abs]
            have hbox : ∀ j : Fin D, |(x + t • b) j| ≤ 1 + t := fun j => by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              calc |x j + t * b j| ≤ |x j| + |t * b j| := abs_add_le _ _
                _ = |x j| + t * |b j| := by rw [abs_mul, abs_of_pos ht_pos]
                _ ≤ 1 + t * 1 := add_le_add (abs_le_one_of_mem_Bp hp0 hx j)
                    (mul_le_mul_of_nonneg_left (abs_le_one_of_mem_Bp hp0 hb j) ht_pos.le)
                _ = 1 + t := by ring
            have hle : |diag (T i) x - diag (T i) (x + t • b)| ≤
                (∑ a : Fin r → Fin D, |T i a|) * (1 + t) ^ r + |diag (T i) x| := by
              rw [abs_sub_comm]
              exact (abs_sub _ _).trans
                (add_le_add_left (abs_diag_le_on_box (T i) (by positivity) hbox) _)
            exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          calc ∫ _b in E1, (s / 2) ^ 2
              ≤ ∫ b in E1, (dNat T x (x + t • b)) ^ 2 := by
                apply MeasureTheory.setIntegral_mono_on
                  (integrableOn_const hE1_fin.ne)
                  (hint_d.mono_set fun _ hb => hb.1) hE1_meas
                intro b hb
                exact pow_le_pow_left₀ (by positivity) hb.2 2
            _ ≤ ∫ b in Bp D p, (dNat T x (x + t • b)) ^ 2 :=
                MeasureTheory.setIntegral_mono_set hint_d
                  (ae_of_all _ fun b => sq_nonneg _) (ae_of_all _ fun _ hb => hb.1)
        have h44 := integral_dNat_sq_le hr hrD hp hSym hDF hnorm hx ht_pos hu_le
        rw [hu_eq] at h44
        have hsimp : (C44 r) ^ 2 * (s / (4 * C44 r)) ^ 2 = (s / 4) ^ 2 := by
          field_simp [hC44_pos.ne']
        rw [hsimp] at h44
        have hcomb : (s / 2) ^ 2 * (volume E1).toReal ≤
            (s / 4) ^ 2 * (volume (Bp D p)).toReal := hmarkov.trans h44
        have hs2_pos : 0 < (s / 2) ^ 2 := by positivity
        nlinarith
      have hA_bd : (volume (Bp D p)).toReal / 2 ≤ (volume A).toReal := by
        have hhalf := volume_half_ball_bound hp2 hx ht_pos
        have hA_lt : volume A < ⊤ :=
          lt_of_le_of_lt (measure_mono (fun _ hb => hb.1)) (volume_Bp_lt_top hp0)
        have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hA_lt.ne) hhalf
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htr
        linarith
      have hE2_bd : (volume E2).toReal ≤ (volume (Bp D p)).toReal / 2 := by
        have hsub : A ⊆ Bp D p := fun _ hb => hb.1
        have hA_lt : volume A < ⊤ := lt_of_le_of_lt (measure_mono hsub) (volume_Bp_lt_top hp0)
        have hdiff := measure_sdiff hsub hA_meas.nullMeasurableSet hA_lt.ne
        have htr : (volume E2).toReal = (volume (Bp D p)).toReal - (volume A).toReal := by
          dsimp only [E2]
          rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono hsub) (volume_Bp_lt_top hp0).ne]
        linarith
      have hcov : Bp D p ⊆ G0 x ∪ (E1 ∪ E2) := by
        intro b hb
        by_cases h1 : dNat T x (x + t • b) < s / 2
        · by_cases h2 : x + t • b ∈ R • Bp D p
          · exact Or.inl ⟨hb, h1, h2⟩
          · exact Or.inr (Or.inr ⟨hb, fun hA => h2 hA.2⟩)
        · push Not at h1
          exact Or.inr (Or.inl ⟨hb, h1⟩)
      have hG0_lt : volume (G0 x) < ⊤ :=
        lt_of_le_of_lt (measure_mono (fun _ hb => hb.1)) (volume_Bp_lt_top hp0)
      have hE1_lt : volume E1 < ⊤ :=
        lt_of_le_of_lt (measure_mono (fun _ hb => hb.1)) (volume_Bp_lt_top hp0)
      have hE2_lt : volume E2 < ⊤ :=
        lt_of_le_of_lt (measure_mono (fun _ hb => hb.1)) (volume_Bp_lt_top hp0)
      have hunion : volume (Bp D p) ≤ volume (G0 x) + volume E1 + volume E2 := by
        calc volume (Bp D p)
            ≤ volume (G0 x ∪ (E1 ∪ E2)) := measure_mono hcov
          _ ≤ volume (G0 x) + volume (E1 ∪ E2) := measure_union_le _ _
          _ ≤ volume (G0 x) + (volume E1 + volume E2) :=
              add_le_add_right (measure_union_le _ _) _
          _ = volume (G0 x) + volume E1 + volume E2 := (add_assoc _ _ _).symm
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hG0_lt.ne, hE1_lt.ne⟩, hE2_lt.ne⟩)
        hunion
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hG0_lt.ne, hE1_lt.ne⟩) hE2_lt.ne,
        ENNReal.toReal_add hG0_lt.ne hE1_lt.ne] at htr
      linarith
    have hdisj : Set.Pairwise (S : Set (Fin D → ℝ)) (Function.onFun Disjoint G) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨b1, hb1, rfl⟩ ⟨b2, hb2, heq⟩
      have htri := dNat_triangle T x (x + t • b1) y
      dsimp only at heq
      rw [dNat_symm T (x + t • b1) y] at htri
      nth_rw 2 [← heq] at htri
      have hsep := hS_sep x hx y hy hxy
      linarith [hb1.2.1, hb2.2.1]
    have hsub_R : ⋃ x ∈ S, G x ⊆ R • Bp D p := by
      rintro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨x, _, b, hb, rfl⟩ := hz
      exact hb.2.2
    have hvol_union : ∑ x ∈ S, volume (G x) ≤ volume (R • Bp D p) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj (fun x _ => hG_meas x)]
      exact measure_mono hsub_R
    have hR_vol : volume (R • Bp D p) = ENNReal.ofReal (R ^ D) * volume (Bp D p) :=
      volume_smul_set hR_pos (Bp D p)
    have hR_lt : volume (R • Bp D p) < ⊤ := by
      rw [hR_vol]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_Bp_lt_top hp0)
    have htr := ENNReal.toReal_mono hR_lt.ne hvol_union
    rw [ENNReal.toReal_sum (fun x hx =>
        (lt_of_le_of_lt (measure_mono (Set.subset_biUnion_of_mem hx))
          (lt_of_le_of_lt (measure_mono hsub_R) hR_lt)).ne),
      hR_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR_pos.le D)] at htr
    have hG_lb : ∀ x ∈ S,
        t ^ D * ((volume (Bp D p)).toReal / 4) ≤ (volume (G x)).toReal := by
      intro x hx
      rw [volume_translate_smul ht_pos x (G0 x), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg ht_pos.le D)]
      exact mul_le_mul_of_nonneg_left (hG0_vol x hx) (pow_nonneg ht_pos.le D)
    have hsum_lb : (S.card : ℝ) * (t ^ D * ((volume (Bp D p)).toReal / 4)) ≤
        R ^ D * (volume (Bp D p)).toReal := by
      calc (S.card : ℝ) * (t ^ D * ((volume (Bp D p)).toReal / 4))
          = ∑ _x ∈ S, (t ^ D * ((volume (Bp D p)).toReal / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ S, (volume (G x)).toReal := Finset.sum_le_sum hG_lb
        _ ≤ R ^ D * (volume (Bp D p)).toReal := htr
    have hV_pos : 0 < (volume (Bp D p)).toReal := volume_Bp_toReal_pos hD hp0
    have hcard_R : (S.card : ℝ) ≤ 4 * (R / t) ^ D := by
      have h1 : (S.card : ℝ) * (t ^ D / 4) ≤ R ^ D := by
        have hmul : ((S.card : ℝ) * (t ^ D / 4)) * (volume (Bp D p)).toReal ≤
            R ^ D * (volume (Bp D p)).toReal := by linarith
        exact le_of_mul_le_mul_right hmul hV_pos
      rw [div_pow]
      have htD : 0 < t ^ D := pow_pos ht_pos D
      rw [← mul_div_assoc, le_div_iff₀ htD]
      linarith
    have hexp_bd : (R / t) ^ D ≤
        Real.exp (8 * Cp p * (C44 r) ^ 2 * (D : ℝ) ^ (1 - 2 / p) / s ^ 2) := by
      have hRt : R / t = Real.sqrt (1 + Cp p / t ^ 2) := by
        rw [← Real.sqrt_sq ht_pos.le, ← Real.sqrt_div (by positivity)]
        congr 1
        rw [Real.sq_sqrt (sq_nonneg t), add_div, div_self (pow_ne_zero 2 ht_pos.ne')]
      have h1 : (R / t) ^ D = (1 + Cp p / t ^ 2) ^ ((D : ℝ) / 2) := by
        rw [hRt, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [h1]
      have hle_exp : 1 + Cp p / t ^ 2 ≤ Real.exp (Cp p / t ^ 2) := by
        linarith [Real.add_one_le_exp (Cp p / t ^ 2)]
      calc (1 + Cp p / t ^ 2) ^ ((D : ℝ) / 2)
          ≤ (Real.exp (Cp p / t ^ 2)) ^ ((D : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hle_exp (by positivity)
        _ = Real.exp ((Cp p / t ^ 2) * ((D : ℝ) / 2)) := by
            rw [← Real.exp_mul]
        _ = Real.exp (8 * Cp p * (C44 r) ^ 2 * (D : ℝ) ^ (1 - 2 / p) / s ^ 2) := by
            congr 1
            have ht2 : t ^ 2 = (s ^ 2 / (16 * (C44 r) ^ 2)) * (D : ℝ) ^ (2 / p) := by
              dsimp only [t]
              rw [mul_pow, div_pow, mul_pow, ← Real.rpow_two ((D : ℝ) ^ (1 / p)),
                ← Real.rpow_mul hD_pos.le]
              congr 1
              · ring
              · congr 1; ring
            rw [ht2, Real.rpow_sub hD_pos, Real.rpow_one]
            field_simp [hs0.ne', hC44_pos.ne', (Real.rpow_pos_of_pos hD_pos (2 / p)).ne']
            ring
    exact hcard_R.trans (mul_le_mul_of_nonneg_left hexp_bd (by norm_num))
  obtain ⟨N, hne, hmem, hcard, hcov⟩ := exists_net_of_card_bound hp0 hs0 (dNat T)
    (dNat_self T) (dNat_symm T) (Nat.floor Bbound) hpack
  refine ⟨N, hne, hmem, ?_, hcov⟩
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hBbound_nn)

lemma exists_pDist_net_small {D : ℕ} {p δ : ℝ} (hD : 0 < D) (hp : 1 ≤ p) (hδ : 0 < δ) :
    ∃ N : Finset (Fin D → ℝ),
      N.Nonempty ∧ (∀ y ∈ N, y ∈ Bp D p) ∧
        (N.card : ℝ) ≤ (1 + 3 / δ) ^ D ∧
        (∀ x ∈ Bp D p, ∃ y ∈ N, pDist p x y < δ) := by
  have hp0 : 0 < p := by linarith
  let Bbound : ℝ := (1 + 3 / δ) ^ D
  have hBbound_nn : 0 ≤ Bbound := by positivity
  have hpack : ∀ S : Finset (Fin D → ℝ),
      (∀ x ∈ S, x ∈ Bp D p) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ pDist p x y) →
      S.card ≤ Nat.floor Bbound := by
    intro S hS_mem hS_sep
    refine Nat.le_floor ?_
    let t : ℝ := δ / 3
    have ht_pos : 0 < t := by positivity
    let R : ℝ := 1 + t
    have hR_pos : 0 < R := by positivity
    let G : (Fin D → ℝ) → Set (Fin D → ℝ) := fun x => (fun b => x + t • b) '' Bp D p
    have hG_meas : ∀ x : Fin D → ℝ, MeasurableSet (G x) := by
      intro x
      have heq : G x = (fun y => t⁻¹ • (y - x)) ⁻¹' Bp D p := by
        ext y
        constructor
        · rintro ⟨b, hb, rfl⟩
          change t⁻¹ • (x + t • b - x) ∈ Bp D p
          rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
        · intro hy
          refine ⟨t⁻¹ • (y - x), hy, ?_⟩
          dsimp only
          rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
      rw [heq]
      have hmeas_aff : Measurable (fun y : Fin D → ℝ => t⁻¹ • (y - x)) :=
        ((continuous_id.sub continuous_const).const_smul t⁻¹).measurable
      exact (measurableSet_Bp hp0).preimage hmeas_aff
    have hdisj : Set.Pairwise (S : Set (Fin D → ℝ)) (Function.onFun Disjoint G) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨b1, hb1, rfl⟩ ⟨b2, hb2, heq⟩
      have hd1 : pDist p x (x + t • b1) ≤ t := by
        have hsub : pDist p x (x + t • b1) = pDist p (t • b1) 0 := by
          unfold pDist
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
          rw [sub_add_cancel_left, abs_neg]
        rw [hsub]
        have hsm := pDist_smul_le hp0 ht_pos.le b1 0
        simp only [smul_zero] at hsm
        rw [hsm]
        exact (mul_le_mul_of_nonneg_left ((pDist_zero_right_le_one hp0).mp hb1) ht_pos.le).trans
          (by rw [mul_one])
      have hd2 : pDist p (x + t • b1) y ≤ t := by
        dsimp only at heq
        rw [← heq, pDist_symm]
        have hsub : pDist p y (y + t • b2) = pDist p (t • b2) 0 := by
          unfold pDist
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero]
          rw [sub_add_cancel_left, abs_neg]
        rw [hsub]
        have hsm := pDist_smul_le hp0 ht_pos.le b2 0
        simp only [smul_zero] at hsm
        rw [hsm]
        exact (mul_le_mul_of_nonneg_left ((pDist_zero_right_le_one hp0).mp hb2) ht_pos.le).trans
          (by rw [mul_one])
      have htri := pDist_triangle hp x (x + t • b1) y
      have hsep := hS_sep x hx y hy hxy
      dsimp only [t] at hd1 hd2
      linarith
    have hsub_R : ⋃ x ∈ S, G x ⊆ R • Bp D p := by
      rintro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨x, hxS, b, hb, rfl⟩ := hz
      rw [mem_smul_Bp_iff hR_pos]
      have htri := pDist_triangle hp (x + t • b) x 0
      have hx0 : pDist p x 0 ≤ 1 := (pDist_zero_right_le_one hp0).mp (hS_mem x hxS)
      have hxb : pDist p (x + t • b) x ≤ t := by
        have hsub : pDist p (x + t • b) x = pDist p (t • b) 0 := by
          unfold pDist
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          simp
        rw [hsub]
        have hsm := pDist_smul_le hp0 ht_pos.le b 0
        simp only [smul_zero] at hsm
        rw [hsm]
        exact (mul_le_mul_of_nonneg_left ((pDist_zero_right_le_one hp0).mp hb) ht_pos.le).trans
          (by rw [mul_one])
      have hd_le : pDist p (x + t • b) 0 ≤ R := by
        dsimp only [R]; linarith
      have hpow := Real.rpow_le_rpow (pDist_nonneg _ _) hd_le hp0.le
      unfold pDist at hpow
      simp only [Pi.zero_apply, sub_zero] at hpow
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
      exact hpow
    have hvol_union : ∑ x ∈ S, volume (G x) ≤ volume (R • Bp D p) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj (fun x _ => hG_meas x)]
      exact measure_mono hsub_R
    have hR_vol : volume (R • Bp D p) = ENNReal.ofReal (R ^ D) * volume (Bp D p) :=
      volume_smul_set hR_pos (Bp D p)
    have hR_lt : volume (R • Bp D p) < ⊤ := by
      rw [hR_vol]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_Bp_lt_top hp0)
    have htr := ENNReal.toReal_mono hR_lt.ne hvol_union
    rw [ENNReal.toReal_sum (fun x hx =>
        (lt_of_le_of_lt (measure_mono (Set.subset_biUnion_of_mem hx))
          (lt_of_le_of_lt (measure_mono hsub_R) hR_lt)).ne),
      hR_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR_pos.le D)] at htr
    have hG_vol : ∀ x ∈ S, (volume (G x)).toReal = t ^ D * (volume (Bp D p)).toReal := by
      intro x _
      rw [volume_translate_smul ht_pos x (Bp D p), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg ht_pos.le D)]
    rw [Finset.sum_congr rfl hG_vol, Finset.sum_const, nsmul_eq_mul] at htr
    have hV_pos : 0 < (volume (Bp D p)).toReal := volume_Bp_toReal_pos hD hp0
    have h1 : (S.card : ℝ) * t ^ D ≤ R ^ D := by
      have hmul : ((S.card : ℝ) * t ^ D) * (volume (Bp D p)).toReal ≤
          R ^ D * (volume (Bp D p)).toReal := by linarith
      exact le_of_mul_le_mul_right hmul hV_pos
    have hRt : R / t = 1 + 3 / δ := by
      dsimp only [R, t]
      field_simp [hδ.ne']
      ring
    rw [← le_div_iff₀ (pow_pos ht_pos D), ← div_pow, hRt] at h1
    exact h1
  obtain ⟨N, hne, hmem, hcard, hcov⟩ := exists_net_of_card_bound hp0 hδ (pDist p)
    (pDist_self hp0) (pDist_symm p) (Nat.floor Bbound) hpack
  refine ⟨N, hne, hmem, ?_, hcov⟩
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hBbound_nn)

lemma lintegral_finset_sum_inline {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ENNReal) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun a => ∑ j ∈ insert i s, f j a) = fun a => f i a + ∑ j ∈ s, f j a := by
      ext a; exact Finset.sum_insert hi
    rw [hfun, MeasureTheory.lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      Finset.sum_insert hi, ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

lemma lintegral_mul_exp_neg_sq_Ioi_le {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-a * x ^ 2)) ≤
      ENNReal.ofReal (1 / (2 * a)) := by
  let h : ℕ → ℝ → ENNReal := fun n x =>
    let N : ℝ := (n : ℝ) + 1
    ∑ k ∈ Finset.range ((n + 1) * (n + 1)),
      (Set.Ioc ((k : ℝ) / N) (((k : ℝ) + 1) / N)).indicator
        (fun _ => ENNReal.ofReal
          (((k : ℝ) / N) * Real.exp (-a * (((k : ℝ) + 1) / N) ^ 2))) x
  have hmeas : ∀ n : ℕ, Measurable (h n) := fun n =>
    Finset.measurable_sum _ fun k _ => measurable_const.indicator measurableSet_Ioc
  have hbound : ∀ n : ℕ,
      ∫⁻ x in Set.Ioi (0 : ℝ), h n x ≤ ENNReal.ofReal (1 / (2 * a)) := by
    intro n
    let N : ℝ := (n : ℝ) + 1
    have hN : 0 < N := by positivity
    dsimp only [h]
    rw [lintegral_finset_sum_inline _ _ _ fun k _ =>
      measurable_const.indicator measurableSet_Ioc]
    have hterm : ∀ k ∈ Finset.range ((n + 1) * (n + 1)),
        ∫⁻ x in Set.Ioi (0 : ℝ),
          (Set.Ioc ((k : ℝ) / N) (((k : ℝ) + 1) / N)).indicator
            (fun _ => ENNReal.ofReal
              (((k : ℝ) / N) * Real.exp (-a * (((k : ℝ) + 1) / N) ^ 2))) x ≤
          ENNReal.ofReal ((Real.exp (-a * ((k : ℝ) / N) ^ 2) -
            Real.exp (-a * (((k : ℝ) + 1) / N) ^ 2)) / (2 * a)) := by
      intro k _
      rw [MeasureTheory.lintegral_indicator measurableSet_Ioc, MeasureTheory.setLIntegral_const,
        Measure.restrict_apply measurableSet_Ioc]
      have hsub : Set.Ioc ((k : ℝ) / N) (((k : ℝ) + 1) / N) ⊆ Set.Ioi (0 : ℝ) := fun x hx =>
        lt_of_le_of_lt (by positivity) hx.1
      rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioc,
        show (((k : ℝ) + 1) / N - (k : ℝ) / N) = 1 / N by ring,
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      set u : ℝ := (k : ℝ) / N
      set v : ℝ := ((k : ℝ) + 1) / N
      have huv : v - u = 1 / N := by dsimp only [u, v]; ring
      have hsq_nn : 0 ≤ a * (v - u) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      have h1 : 2 * a * u * (v - u) ≤ a * (v ^ 2 - u ^ 2) := by
        linarith [show a * (v ^ 2 - u ^ 2) - 2 * a * u * (v - u) = a * (v - u) ^ 2 by ring]
      have hexp := Real.add_one_le_exp (a * (v ^ 2 - u ^ 2))
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith : 1 + 2 * a * u * (v - u) ≤ Real.exp (a * (v ^ 2 - u ^ 2)))
        (Real.exp_pos (-a * v ^ 2)).le
      rw [← Real.exp_add, show a * (v ^ 2 - u ^ 2) + -a * v ^ 2 = -a * u ^ 2 by ring, huv] at hmul
      have hdiv := div_le_div_of_nonneg_right
        (by linarith : 2 * a * (u * Real.exp (-a * v ^ 2) * (1 / N)) ≤
          Real.exp (-a * u ^ 2) - Real.exp (-a * v ^ 2)) (by positivity : 0 ≤ 2 * a)
      rwa [mul_div_cancel_left₀ _ (by positivity : 2 * a ≠ 0)] at hdiv
    have hnn : ∀ k : ℕ, 0 ≤ (Real.exp (-a * ((k : ℝ) / N) ^ 2) -
        Real.exp (-a * (((k : ℝ) + 1) / N) ^ 2)) / (2 * a) := fun k => by
      apply div_nonneg _ (by positivity)
      apply sub_nonneg.mpr
      apply Real.exp_le_exp.mpr
      have hle : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N :=
        div_le_div_of_nonneg_right (by linarith) hN.le
      have hsq : ((k : ℝ) / N) ^ 2 ≤ (((k : ℝ) + 1) / N) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
    apply ENNReal.ofReal_le_ofReal
    let M : ℕ := (n + 1) * (n + 1)
    have htele : ∑ k ∈ Finset.range M,
        (Real.exp (-a * ((k : ℝ) / N) ^ 2) -
          Real.exp (-a * (((k : ℝ) + 1) / N) ^ 2)) / (2 * a) =
        (Real.exp (-a * ((0 : ℕ) / N) ^ 2) -
          Real.exp (-a * ((M : ℝ) / N) ^ 2)) / (2 * a) := by
      rw [← Finset.sum_div]
      congr 1
      have hsum := Finset.sum_range_sub' (fun k : ℕ => Real.exp (-a * ((k : ℝ) / N) ^ 2)) M
      simpa [Nat.cast_add, Nat.cast_one] using hsum
    rw [htele]
    simp only [Nat.cast_zero, zero_div, zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.exp_pos (-a * ((M : ℝ) / N) ^ 2)]) (by positivity)
  have htend : ∀ x ∈ Set.Ioi (0 : ℝ),
      Filter.Tendsto (fun n => h n x) Filter.atTop
        (nhds (ENNReal.ofReal (x * Real.exp (-a * x ^ 2)))) := by
    intro x hx
    rw [Set.mem_Ioi] at hx
    let kn : ℕ → ℕ := fun n => Nat.ceil (((n : ℝ) + 1) * x) - 1
    have hmem : ∀ n : ℕ,
        x ∈ Set.Ioc ((kn n : ℝ) / ((n : ℝ) + 1)) (((kn n : ℝ) + 1) / ((n : ℝ) + 1)) := by
      intro n
      have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hc_pos : 0 < Nat.ceil (((n : ℝ) + 1) * x) :=
        Nat.ceil_pos.mpr (mul_pos hN hx)
      have hsub : ((kn n : ℕ) : ℝ) = (Nat.ceil (((n : ℝ) + 1) * x) : ℝ) - 1 := by
        dsimp only [kn]
        rw [Nat.cast_sub hc_pos, Nat.cast_one]
      have hlt : (kn n : ℝ) < ((n : ℝ) + 1) * x := by
        rw [hsub]
        have hlt' := Nat.ceil_lt_add_one (mul_pos hN hx).le
        linarith
      have hle : ((n : ℝ) + 1) * x ≤ (kn n : ℝ) + 1 := by
        rw [hsub, sub_add_cancel]
        exact Nat.le_ceil _
      exact ⟨(div_lt_iff₀ hN).mpr (by linarith), (le_div_iff₀ hN).mpr (by linarith)⟩
    have hev : ∀ᶠ n in Filter.atTop,
        h n x = ENNReal.ofReal (((kn n : ℝ) / ((n : ℝ) + 1)) *
          Real.exp (-a * (((kn n : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2)) := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil x)] with n hn
      have hx_le : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (Nat.cast_le.mpr hn)
      have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hkn_lt : kn n < (n + 1) * (n + 1) := by
        have hceil_le : Nat.ceil (((n : ℝ) + 1) * x) ≤ (n + 1) * (n + 1) := by
          rw [Nat.ceil_le]
          have h1 : (((n + 1) * (n + 1) : ℕ) : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
            push_cast; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left (by linarith) hN.le
        have hc_pos : 0 < Nat.ceil (((n : ℝ) + 1) * x) :=
          Nat.ceil_pos.mpr (mul_pos hN hx)
        dsimp only [kn]; omega
      dsimp only [h]
      rw [Finset.sum_eq_single (kn n)]
      · simp [Set.indicator_of_mem (hmem n)]
      · intro k _ hkne
        apply Set.indicator_of_notMem
        intro hxk
        have h1 := hmem n
        have hlt1 : (k : ℝ) < (kn n : ℝ) + 1 := by
          have : (k : ℝ) / ((n : ℝ) + 1) < ((kn n : ℝ) + 1) / ((n : ℝ) + 1) :=
            lt_of_lt_of_le hxk.1 h1.2
          exact (div_lt_div_iff_of_pos_right hN).mp this
        have hlt2 : (kn n : ℝ) < (k : ℝ) + 1 := by
          have : (kn n : ℝ) / ((n : ℝ) + 1) < ((k : ℝ) + 1) / ((n : ℝ) + 1) :=
            lt_of_lt_of_le h1.1 hxk.2
          exact (div_lt_div_iff_of_pos_right hN).mp this
        have hk1 : k < kn n + 1 := by exact_mod_cast hlt1
        have hk2 : kn n < k + 1 := by exact_mod_cast hlt2
        omega
      · intro hnot; exact (hnot (Finset.mem_range.mpr hkn_lt)).elim
    rw [Filter.tendsto_congr' hev]
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hu_t : Filter.Tendsto (fun n : ℕ => (kn n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds x) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa [one_div] using tendsto_const_nhds.sub hinv) tendsto_const_nhds (fun n => ?_)
        (fun n => (hmem n).1.le)
      have h2 := (hmem n).2
      have heq : ((kn n : ℝ) + 1) / ((n : ℝ) + 1) =
          (kn n : ℝ) / ((n : ℝ) + 1) + ((n : ℝ) + 1)⁻¹ := by
        rw [add_div, one_div]
      linarith
    have hv_t : Filter.Tendsto (fun n : ℕ => ((kn n : ℝ) + 1) / ((n : ℝ) + 1))
        Filter.atTop (nhds x) := by
      have heq : (fun n : ℕ => ((kn n : ℝ) + 1) / ((n : ℝ) + 1)) =
          fun n => (kn n : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
        ext n; ring
      rw [heq]
      simpa using hu_t.add hinv
    have hf_t : Filter.Tendsto (fun n : ℕ =>
        ((kn n : ℝ) / ((n : ℝ) + 1)) *
          Real.exp (-a * (((kn n : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2))
        Filter.atTop (nhds (x * Real.exp (-a * x ^ 2))) :=
      hu_t.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hv_t.pow 2)))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf_t
  have hlim_eq : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-a * x ^ 2)) =
      ∫⁻ x in Set.Ioi (0 : ℝ), Filter.liminf (fun n => h n x) Filter.atTop := by
    apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact (htend x hx).liminf_eq.symm
  rw [hlim_eq]
  refine (MeasureTheory.lintegral_liminf_le hmeas).trans ?_
  exact Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently
    (Filter.Eventually.of_forall hbound))

lemma exists_tan_eq {t : ℝ} (ht : 0 < t) :
    ∃ φ : ℝ, 0 < φ ∧ φ < Real.pi / 2 ∧ Real.tan φ = t := by
  let f : ℝ → ℝ := fun θ => Real.sin θ - t * Real.cos θ
  have hf_cont : Continuous f :=
    Real.continuous_sin.sub (continuous_const.mul Real.continuous_cos)
  have hf0 : f 0 = -t := by simp [f]
  have hf1 : f (Real.pi / 2) = 1 := by simp [f]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f (Real.pi / 2)) := by
    rw [hf0, hf1]; exact ⟨by linarith, by norm_num⟩
  obtain ⟨φ, hφ_Icc, hφ_eq⟩ :=
    intermediate_value_Icc Real.pi_div_two_pos.le hf_cont.continuousOn hmem
  have hφ0 : 0 < φ := by
    rcases eq_or_lt_of_le hφ_Icc.1 with rfl | hlt
    · linarith [hf0, hφ_eq]
    · exact hlt
  have hφ1 : φ < Real.pi / 2 := by
    rcases eq_or_lt_of_le hφ_Icc.2 with rfl | hlt
    · linarith [hf1, hφ_eq]
    · exact hlt
  have hcos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos], hφ1⟩
  refine ⟨φ, hφ0, hφ1, ?_⟩
  rw [Real.tan_eq_sin_div_cos, div_eq_iff hcos.ne']
  dsimp only [f] at hφ_eq
  linarith

noncomputable def thetaGrid (n k : ℕ) : ℝ :=
  ((k : ℝ) / ((n : ℝ) + 2)) * (Real.pi / 2)

lemma thetaGrid_mem_Ico {n k : ℕ} (hk : k ≤ n + 1) :
    thetaGrid n k ∈ Set.Ico 0 (Real.pi / 2) := by
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpi : 0 < Real.pi / 2 := Real.pi_div_two_pos
  refine ⟨by unfold thetaGrid; positivity, ?_⟩
  unfold thetaGrid
  have hlt : (k : ℝ) / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one hN]
    have : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk
    linarith
  nlinarith

lemma thetaGrid_strictMono {n k1 k2 : ℕ} (h : k1 < k2) :
    thetaGrid n k1 < thetaGrid n k2 := by
  unfold thetaGrid
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact mul_lt_mul_of_pos_right
    ((div_lt_div_iff_of_pos_right hN).mpr (Nat.cast_lt.mpr h)) Real.pi_div_two_pos

lemma tan_thetaGrid_mono {n k1 k2 : ℕ} (hk2 : k2 ≤ n + 1) (h : k1 ≤ k2) :
    Real.tan (thetaGrid n k1) ≤ Real.tan (thetaGrid n k2) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · have hr1 := thetaGrid_mem_Ico (le_trans h hk2)
    have hr2 := thetaGrid_mem_Ico hk2
    exact (Real.strictMonoOn_tan
      ⟨by linarith [hr1.1, Real.pi_div_two_pos], hr1.2⟩
      ⟨by linarith [hr2.1, Real.pi_div_two_pos], hr2.2⟩
      (thetaGrid_strictMono hlt)).le

lemma thetaGrid_ceil_bounds {φ : ℝ} (hφ0 : 0 < φ) (n : ℕ) :
    let k : ℕ := Nat.ceil (((n : ℝ) + 2) * φ / (Real.pi / 2)) - 1
    thetaGrid n k < φ ∧ φ ≤ thetaGrid n (k + 1) ∧
      thetaGrid n (k + 1) ≤ φ + (Real.pi / 2) / ((n : ℝ) + 2) := by
  intro k
  have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpi : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have harg : 0 < ((n : ℝ) + 2) * φ / (Real.pi / 2) := by positivity
  have hc_pos : 0 < Nat.ceil (((n : ℝ) + 2) * φ / (Real.pi / 2)) := Nat.ceil_pos.mpr harg
  have hsub : (k : ℝ) = (Nat.ceil (((n : ℝ) + 2) * φ / (Real.pi / 2)) : ℝ) - 1 := by
    dsimp only [k]; rw [Nat.cast_sub hc_pos, Nat.cast_one]
  have hceil_lt := Nat.ceil_lt_add_one harg.le
  have hle_ceil := Nat.le_ceil (((n : ℝ) + 2) * φ / (Real.pi / 2))
  have hk_lt : (k : ℝ) < ((n : ℝ) + 2) * φ / (Real.pi / 2) := by linarith
  have hk_le : ((n : ℝ) + 2) * φ / (Real.pi / 2) ≤ (k : ℝ) + 1 := by linarith
  have hk_up : (k : ℝ) + 1 ≤ ((n : ℝ) + 2) * φ / (Real.pi / 2) + 1 := by linarith
  have h1 : thetaGrid n k < φ := by
    unfold thetaGrid
    have hm := (lt_div_iff₀ hpi).mp hk_lt
    have heq : (k : ℝ) / ((n : ℝ) + 2) * (Real.pi / 2) =
        (k : ℝ) * (Real.pi / 2) / ((n : ℝ) + 2) := by ring
    rw [heq, div_lt_iff₀ hN]; linarith
  have h2 : φ ≤ thetaGrid n (k + 1) := by
    unfold thetaGrid
    have hm := (div_le_iff₀ hpi).mp hk_le
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have heq : ((k : ℝ) + 1) / ((n : ℝ) + 2) * (Real.pi / 2) =
        ((k : ℝ) + 1) * (Real.pi / 2) / ((n : ℝ) + 2) := by ring
    rw [heq, le_div_iff₀ hN]; linarith
  have h3 : thetaGrid n (k + 1) ≤ φ + (Real.pi / 2) / ((n : ℝ) + 2) := by
    unfold thetaGrid
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have heq : (((n : ℝ) + 2) * φ / (Real.pi / 2) + 1) / ((n : ℝ) + 2) * (Real.pi / 2) =
        φ + (Real.pi / 2) / ((n : ℝ) + 2) := by field_simp [hN.ne', hpi.ne']
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk_up hN.le) hpi.le
  exact ⟨h1, h2, h3⟩

lemma lintegral_inv_one_add_sq_Ioi_le :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + t ^ 2)) ≤
      ENNReal.ofReal (Real.pi / 2) := by
  let s : ℕ → ℝ → ENNReal := fun n t =>
    ∑ k ∈ Finset.range (n + 1),
      (Set.Ioc (Real.tan (thetaGrid n k)) (Real.tan (thetaGrid n (k + 1)))).indicator
        (fun _ => ENNReal.ofReal (1 / (1 + Real.tan (thetaGrid n (k + 1)) ^ 2))) t
  have hmeas : ∀ n : ℕ, Measurable (s n) := fun n =>
    Finset.measurable_sum _ fun k _ => measurable_const.indicator measurableSet_Ioc
  have hbound : ∀ n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), s n t ≤ ENNReal.ofReal (Real.pi / 2) := by
    intro n
    dsimp only [s]
    rw [lintegral_finset_sum_inline _ _ _ fun k _ =>
      measurable_const.indicator measurableSet_Ioc]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (Set.Ioc (Real.tan (thetaGrid n k)) (Real.tan (thetaGrid n (k + 1)))).indicator
            (fun _ => ENNReal.ofReal (1 / (1 + Real.tan (thetaGrid n (k + 1)) ^ 2))) t ≤
          ENNReal.ofReal ((Real.pi / 2) / ((n : ℝ) + 2)) := by
      intro k hk
      have hklt : k < n + 1 := Finset.mem_range.mp hk
      have hα := thetaGrid_mem_Ico (n := n) (k := k) (by omega)
      have hβ := thetaGrid_mem_Ico (n := n) (k := k + 1) (by omega)
      have hα_lt_β : thetaGrid n k < thetaGrid n (k + 1) :=
        thetaGrid_strictMono (Nat.lt_succ_self k)
      have htan_nn : 0 ≤ Real.tan (thetaGrid n k) := by
        have h0 : Real.tan (thetaGrid n 0) = 0 := by simp [thetaGrid]
        rw [← h0]
        exact tan_thetaGrid_mono (by omega) (Nat.zero_le k)
      rw [MeasureTheory.lintegral_indicator measurableSet_Ioc, MeasureTheory.setLIntegral_const,
        Measure.restrict_apply measurableSet_Ioc]
      have hsub : Set.Ioc (Real.tan (thetaGrid n k)) (Real.tan (thetaGrid n (k + 1))) ⊆
          Set.Ioi (0 : ℝ) := fun t ht => lt_of_le_of_lt htan_nn ht.1
      rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hcα : 0 < Real.cos (thetaGrid n k) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_div_two_pos], hα.2⟩
      have hcβ : 0 < Real.cos (thetaGrid n (k + 1)) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_div_two_pos], hβ.2⟩
      have hc_le : Real.cos (thetaGrid n (k + 1)) ≤ Real.cos (thetaGrid n k) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hα.1 (by linarith [hβ.2, Real.pi_pos]) hα_lt_β.le
      have htan_sub : Real.tan (thetaGrid n (k + 1)) - Real.tan (thetaGrid n k) =
          Real.sin (thetaGrid n (k + 1) - thetaGrid n k) /
            (Real.cos (thetaGrid n k) * Real.cos (thetaGrid n (k + 1))) := by
        rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
        field_simp [hcα.ne', hcβ.ne']
      have h1tan : 1 + Real.tan (thetaGrid n (k + 1)) ^ 2 =
          1 / Real.cos (thetaGrid n (k + 1)) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow]
        have hcs := Real.cos_sq_add_sin_sq (thetaGrid n (k + 1))
        field_simp [hcβ.ne']
        linarith
      have hprod : 1 / (1 + Real.tan (thetaGrid n (k + 1)) ^ 2) *
          (Real.tan (thetaGrid n (k + 1)) - Real.tan (thetaGrid n k)) =
          Real.sin (thetaGrid n (k + 1) - thetaGrid n k) *
            (Real.cos (thetaGrid n (k + 1)) / Real.cos (thetaGrid n k)) := by
        rw [h1tan, htan_sub]
        field_simp [hcα.ne', hcβ.ne']
      rw [hprod]
      have hsin_le : Real.sin (thetaGrid n (k + 1) - thetaGrid n k) ≤
          thetaGrid n (k + 1) - thetaGrid n k :=
        Real.sin_le (sub_nonneg.mpr hα_lt_β.le)
      have hsin_nn : 0 ≤ Real.sin (thetaGrid n (k + 1) - thetaGrid n k) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hα_lt_β.le)
          (by linarith [hα.1, hβ.2, Real.pi_pos])
      have hrat : Real.cos (thetaGrid n (k + 1)) / Real.cos (thetaGrid n k) ≤ 1 :=
        (div_le_one hcα).mpr hc_le
      have hstep : thetaGrid n (k + 1) - thetaGrid n k = (Real.pi / 2) / ((n : ℝ) + 2) := by
        unfold thetaGrid; rw [Nat.cast_add, Nat.cast_one]; ring
      calc Real.sin (thetaGrid n (k + 1) - thetaGrid n k) *
              (Real.cos (thetaGrid n (k + 1)) / Real.cos (thetaGrid n k))
          ≤ Real.sin (thetaGrid n (k + 1) - thetaGrid n k) * 1 :=
            mul_le_mul_of_nonneg_left hrat hsin_nn
        _ ≤ thetaGrid n (k + 1) - thetaGrid n k := by rw [mul_one]; exact hsin_le
        _ = (Real.pi / 2) / ((n : ℝ) + 2) := hstep
    calc ∑ k ∈ Finset.range (n + 1),
            ∫⁻ t in Set.Ioi (0 : ℝ),
              (Set.Ioc (Real.tan (thetaGrid n k)) (Real.tan (thetaGrid n (k + 1)))).indicator
                (fun _ => ENNReal.ofReal (1 / (1 + Real.tan (thetaGrid n (k + 1)) ^ 2))) t
        ≤ ∑ _k ∈ Finset.range (n + 1), ENNReal.ofReal ((Real.pi / 2) / ((n : ℝ) + 2)) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * ((Real.pi / 2) / ((n : ℝ) + 2))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (Real.pi / 2) := by
          apply ENNReal.ofReal_le_ofReal
          have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hpi : 0 < Real.pi / 2 := Real.pi_div_two_pos
          have h1 : ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one hN, Nat.cast_add, Nat.cast_one]; linarith
          calc ((n + 1 : ℕ) : ℝ) * ((Real.pi / 2) / ((n : ℝ) + 2))
              = ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 2) * (Real.pi / 2) := by ring
            _ ≤ 1 * (Real.pi / 2) := mul_le_mul_of_nonneg_right h1 hpi.le
            _ = Real.pi / 2 := one_mul _
  have htend : ∀ t ∈ Set.Ioi (0 : ℝ),
      Filter.Tendsto (fun n => s n t) Filter.atTop
        (nhds (ENNReal.ofReal (1 / (1 + t ^ 2)))) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    obtain ⟨φ, hφ0, hφ1, htanφ⟩ := exists_tan_eq ht
    have hpi : 0 < Real.pi / 2 := Real.pi_div_two_pos
    let kn : ℕ → ℕ := fun n => Nat.ceil (((n : ℝ) + 2) * φ / (Real.pi / 2)) - 1
    let N0 : ℕ := Nat.ceil ((Real.pi / 2) / (Real.pi / 2 - φ)) + 1
    have hbig : ∀ n ≥ N0, kn n < n + 1 ∧
        t ∈ Set.Ioc (Real.tan (thetaGrid n (kn n))) (Real.tan (thetaGrid n (kn n + 1))) := by
      intro n hn
      have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hsub_pos : 0 < Real.pi / 2 - φ := sub_pos.mpr hφ1
      have hn_gt : (Real.pi / 2) / (Real.pi / 2 - φ) < (n : ℝ) + 2 := by
        have h1 : (Real.pi / 2) / (Real.pi / 2 - φ) ≤ (N0 : ℝ) - 1 := by
          dsimp only [N0]
          rw [Nat.cast_add, Nat.cast_one]
          linarith [Nat.le_ceil ((Real.pi / 2) / (Real.pi / 2 - φ))]
        have h2 : (N0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hkn_lt : kn n < n + 1 := by
        have h1 : Real.pi / 2 < ((n : ℝ) + 2) * (Real.pi / 2 - φ) :=
          (div_lt_iff₀ hsub_pos).mp hn_gt
        have h2 : ((n : ℝ) + 2) * φ < ((n : ℝ) + 1) * (Real.pi / 2) := by linarith
        have hceil_le : Nat.ceil (((n : ℝ) + 2) * φ / (Real.pi / 2)) ≤ n + 1 := by
          rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
          exact (div_le_iff₀ hpi).mpr h2.le
        have hc_pos : 0 < Nat.ceil (((n : ℝ) + 2) * φ / (Real.pi / 2)) :=
          Nat.ceil_pos.mpr (by positivity)
        dsimp only [kn]; omega
      obtain ⟨hθ1, hθ2, _⟩ := thetaGrid_ceil_bounds hφ0 n
      have hr1 := thetaGrid_mem_Ico (n := n) (k := kn n) (by omega)
      have hr2 := thetaGrid_mem_Ico (n := n) (k := kn n + 1) (by omega)
      refine ⟨hkn_lt, ?_, ?_⟩
      · rw [← htanφ]
        exact Real.strictMonoOn_tan
          ⟨by linarith [hr1.1], hr1.2⟩ ⟨by linarith, hφ1⟩ hθ1
      · rw [← htanφ]
        rcases eq_or_lt_of_le hθ2 with heq | hlt
        · rw [heq]
        · exact (Real.strictMonoOn_tan
            ⟨by linarith, hφ1⟩ ⟨by linarith [hr2.1], hr2.2⟩ hlt).le
    have hev : ∀ᶠ n in Filter.atTop,
        s n t = ENNReal.ofReal (1 / (1 + Real.tan (thetaGrid n (kn n + 1)) ^ 2)) := by
      filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      obtain ⟨hkn_lt, hmem⟩ := hbig n hn
      dsimp only [s]
      rw [Finset.sum_eq_single (kn n)]
      · simp [Set.indicator_of_mem hmem]
      · intro k hk hkne
        apply Set.indicator_of_notMem
        intro htk
        have hklt : k < n + 1 := Finset.mem_range.mp hk
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have hle_t := tan_thetaGrid_mono (n := n) (k1 := k + 1) (k2 := kn n)
            (by omega) (by omega)
          linarith [htk.2, hmem.1]
        · have hle_t := tan_thetaGrid_mono (n := n) (k1 := kn n + 1) (k2 := k)
            (by omega) (by omega)
          linarith [htk.1, hmem.2]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hkn_lt)).elim
    rw [Filter.tendsto_congr' hev]
    have hθ_t : Filter.Tendsto (fun n => thetaGrid n (kn n + 1)) Filter.atTop (nhds φ) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (Real.pi / 2) / ((n : ℝ) + 2))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1))
            Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
        have h2 : (fun n : ℕ => (Real.pi / 2) / ((n : ℝ) + 2)) =
            fun n => (Real.pi / 2) * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) := by
          ext n; rw [Nat.cast_add, Nat.cast_one]; ring
        rw [h2, ← mul_zero (Real.pi / 2)]
        exact tendsto_const_nhds.mul h1
      have htop : Filter.Tendsto (fun n : ℕ => φ + (Real.pi / 2) / ((n : ℝ) + 2))
          Filter.atTop (nhds φ) := by
        have h := (tendsto_const_nhds (x := φ)).add hinv
        rwa [add_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
        (fun n => (thetaGrid_ceil_bounds hφ0 n).2.1)
        (fun n => (thetaGrid_ceil_bounds hφ0 n).2.2)
    have hcos_ne : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩).ne'
    have htan_t : Filter.Tendsto (fun n => Real.tan (thetaGrid n (kn n + 1)))
        Filter.atTop (nhds t) := by
      have heq : (fun n => Real.tan (thetaGrid n (kn n + 1))) =
          fun n => Real.sin (thetaGrid n (kn n + 1)) / Real.cos (thetaGrid n (kn n + 1)) := by
        ext n; exact Real.tan_eq_sin_div_cos _
      rw [heq, ← htanφ, Real.tan_eq_sin_div_cos]
      exact (Real.continuous_sin.continuousAt.tendsto.comp hθ_t).div
        (Real.continuous_cos.continuousAt.tendsto.comp hθ_t) hcos_ne
    have hf_t : Filter.Tendsto (fun n => 1 / (1 + Real.tan (thetaGrid n (kn n + 1)) ^ 2))
        Filter.atTop (nhds (1 / (1 + t ^ 2))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (htan_t.pow 2)) (by positivity)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf_t
  have hlim_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + t ^ 2)) =
      ∫⁻ t in Set.Ioi (0 : ℝ), Filter.liminf (fun n => s n t) Filter.atTop := by
    apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact (htend t ht).liminf_eq.symm
  rw [hlim_eq]
  refine (MeasureTheory.lintegral_liminf_le hmeas).trans ?_
  exact Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently
    (Filter.Eventually.of_forall hbound))

lemma lintegral_exp_neg_sq_Ioi_le :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x ^ 2)) ≤
      ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
  have hmeas_exp : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2))) :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_id.pow 2).neg)).measurable
  let I : ENNReal := ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x ^ 2))
  have hsq : I * I ≤ ENNReal.ofReal (Real.pi / 4) := by
    have hprod : I * I =
        ∫⁻ x in Set.Ioi (0 : ℝ), ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(x ^ 2 + y ^ 2))) := by
      dsimp only [I]
      rw [← MeasureTheory.lintegral_mul_const _ hmeas_exp]
      apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp only
      rw [← MeasureTheory.lintegral_const_mul _ hmeas_exp]
      apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi
      intro y _
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    have hchg : ∀ x ∈ Set.Ioi (0 : ℝ),
        ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(x ^ 2 + y ^ 2))) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-(1 + t ^ 2) * x ^ 2)) := by
      intro x hx
      rw [Set.mem_Ioi] at hx
      have hmap := map_mul_left_volume_real hx
      have hmeas_g : Measurable (fun y : ℝ => (Set.Ioi (0 : ℝ)).indicator
          (fun t => ENNReal.ofReal (Real.exp (-(x ^ 2 + (x * t) ^ 2)))) y) :=
        (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const.add
            ((continuous_const.mul continuous_id).pow 2)).neg))).measurable.indicator
          measurableSet_Ioi
      have hl1 := MeasureTheory.lintegral_map (μ := (volume : Measure ℝ))
        hmeas_g (measurable_const_mul x⁻¹)
      rw [hmap, MeasureTheory.lintegral_smul_measure, smul_eq_mul] at hl1
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi,
        ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
      have hleft :
          ∫⁻ y : ℝ, (Set.Ioi (0 : ℝ)).indicator
              (fun t => ENNReal.ofReal (Real.exp (-(x ^ 2 + (x * t) ^ 2)))) (x⁻¹ * y) =
            ∫⁻ y : ℝ, (Set.Ioi (0 : ℝ)).indicator
              (fun y => ENNReal.ofReal (Real.exp (-(x ^ 2 + y ^ 2)))) y := by
        apply MeasureTheory.lintegral_congr
        intro y
        by_cases hy : 0 < y
        · have hy' : 0 < x⁻¹ * y := mul_pos (inv_pos.mpr hx) hy
          simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hy),
            Set.indicator_of_mem (Set.mem_Ioi.mpr hy'), mul_inv_cancel_left₀ hx.ne']
        · have hy' : ¬ (0 < x⁻¹ * y) := fun h => hy (by nlinarith [inv_pos.mpr hx])
          simp [Set.indicator_of_notMem, hy, hy']
      have hright :
          ENNReal.ofReal x * ∫⁻ t : ℝ, (Set.Ioi (0 : ℝ)).indicator
              (fun t => ENNReal.ofReal (Real.exp (-(x ^ 2 + (x * t) ^ 2)))) t =
            ∫⁻ t : ℝ, (Set.Ioi (0 : ℝ)).indicator
              (fun t => ENNReal.ofReal (x * Real.exp (-(1 + t ^ 2) * x ^ 2))) t := by
        rw [← MeasureTheory.lintegral_const_mul _ hmeas_g]
        apply MeasureTheory.lintegral_congr
        intro t
        by_cases ht : 0 < t
        · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
          rw [← ENNReal.ofReal_mul hx.le]
          congr 3; ring
        · simp [Set.indicator_of_notMem, ht]
      rw [← hleft, ← hright, hl1]
    rw [hprod, MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi hchg]
    have hmeas_u : Measurable (Function.uncurry fun x t : ℝ =>
        ENNReal.ofReal (x * Real.exp (-(1 + t ^ 2) * x ^ 2))) :=
      (ENNReal.continuous_ofReal.comp (continuous_fst.mul (Real.continuous_exp.comp
        (((continuous_const.add (continuous_snd.pow 2)).neg).mul
          (continuous_fst.pow 2))))).measurable
    have hmeas_inv : Measurable (fun t : ℝ => ENNReal.ofReal (1 / (1 + t ^ 2))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.div
        (continuous_const.add (continuous_id.pow 2)) fun x =>
          ne_of_gt (by positivity : (0 : ℝ) < 1 + x ^ 2))).measurable
    rw [MeasureTheory.lintegral_lintegral_swap hmeas_u.aemeasurable]
    calc ∫⁻ t in Set.Ioi (0 : ℝ),
            ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-(1 + t ^ 2) * x ^ 2))
        ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (2 * (1 + t ^ 2))) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioi fun t _ =>
            lintegral_mul_exp_neg_sq_Ioi_le (by positivity)
      _ = ENNReal.ofReal (1 / 2) *
            ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + t ^ 2)) := by
          rw [← MeasureTheory.lintegral_const_mul _ hmeas_inv]
          apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi
          intro t _
          dsimp only
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
          field_simp [hpos.ne']
      _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.pi / 2) :=
          mul_le_mul_right lintegral_inv_one_add_sq_Ioi_le _
      _ = ENNReal.ofReal (Real.pi / 4) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hrt : ENNReal.ofReal (Real.pi / 4) =
      ENNReal.ofReal (Real.sqrt Real.pi / 2) * ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    linarith [show Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2) =
      Real.sqrt Real.pi * Real.sqrt Real.pi / 4 by ring]
  rw [hrt] at hsq
  by_contra hlt
  push Not at hlt
  have h1 : ENNReal.ofReal (Real.sqrt Real.pi / 2) * ENNReal.ofReal (Real.sqrt Real.pi / 2) <
      I * I := by
    have ha := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr
      (div_pos (Real.sqrt_pos.mpr Real.pi_pos) zero_lt_two)).ne' ENNReal.ofReal_ne_top hlt
    exact lt_of_lt_of_le ha (mul_le_mul_left hlt.le I)
  exact not_lt_of_ge hsq h1

noncomputable def gauss1 : Measure ℝ :=
  volume.withDensity (ProbabilityTheory.gaussianPDF 0 1)

lemma gaussianReal_zero_one_eq : ProbabilityTheory.gaussianReal 0 1 = gauss1 :=
  ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero

lemma gauss1_univ_le_one : gauss1 Set.univ ≤ 1 := by
  have hmeas_exp : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x ^ 2))) :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_id.pow 2).neg)).measurable
  have hmeas_half : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-u ^ 2 / 2))) :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2))).measurable
  have hfull_sq : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2)) ≤
      ENNReal.ofReal (Real.sqrt Real.pi) := by
    have hunion : (Set.univ : Set ℝ) = Set.Iio 0 ∪ ({0} ∪ Set.Ioi 0) := by
      ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff,
        Set.mem_Ioi, true_iff]; exact lt_trichotomy x 0
    have hdisj1 : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi 0) := by
      rw [Set.disjoint_left]; intro x hx1 hx2
      rcases hx2 with rfl | hx2 <;> simp_all [lt_asymm]
    have hdisj2 : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; simp_all
    rw [← MeasureTheory.setLIntegral_univ, hunion,
      MeasureTheory.lintegral_union (measurableSet_singleton 0 |>.union measurableSet_Ioi) hdisj1,
      MeasureTheory.lintegral_union measurableSet_Ioi hdisj2]
    have hzero : ∫⁻ x in ({0} : Set ℝ), ENNReal.ofReal (Real.exp (-x ^ 2)) = 0 := by
      have hv0 : volume ({0} : Set ℝ) = 0 := by
        rw [← Set.Icc_self, Real.volume_Icc, sub_self, ENNReal.ofReal_zero]
      rw [MeasureTheory.setLIntegral_measure_zero _ _ hv0]
    have hneg_eq : ∫⁻ x in Set.Iio (0 : ℝ), ENNReal.ofReal (Real.exp (-x ^ 2)) =
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x ^ 2)) := by
      rw [← MeasureTheory.lintegral_indicator measurableSet_Iio,
        ← MeasureTheory.lintegral_indicator measurableSet_Ioi]
      have hl := MeasureTheory.lintegral_map (μ := (volume : Measure ℝ))
        (hmeas_exp.indicator (measurableSet_Ioi (a := (0 : ℝ)))) measurable_neg
      rw [map_neg_volume_real] at hl
      rw [hl]
      apply MeasureTheory.lintegral_congr
      intro x
      by_cases hx : x < 0
      · have hx' : 0 < -x := neg_pos.mpr hx
        simp [Set.indicator_of_mem (Set.mem_Iio.mpr hx),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hx')]
      · have hx' : ¬ (0 < -x) := fun h => hx (neg_pos.mp h)
        simp [Set.indicator_of_notMem, hx, hx']
    rw [hzero, zero_add, hneg_eq]
    calc (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x ^ 2))) +
            (∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x ^ 2)))
        ≤ ENNReal.ofReal (Real.sqrt Real.pi / 2) + ENNReal.ofReal (Real.sqrt Real.pi / 2) :=
          add_le_add lintegral_exp_neg_sq_Ioi_le lintegral_exp_neg_sq_Ioi_le
      _ = ENNReal.ofReal (Real.sqrt Real.pi) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hhalf : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
    have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hl := MeasureTheory.lintegral_map (μ := (volume : Measure ℝ))
      hmeas_exp (measurable_const_mul (Real.sqrt 2)⁻¹)
    rw [map_mul_left_volume_real hrt2, MeasureTheory.lintegral_smul_measure, smul_eq_mul] at hl
    have heq : ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-((Real.sqrt 2)⁻¹ * u) ^ 2)) =
        ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
      apply MeasureTheory.lintegral_congr
      intro u
      congr 2
      rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [heq] at hl
    rw [← hl]
    calc ENNReal.ofReal (Real.sqrt 2) * ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-x ^ 2))
        ≤ ENNReal.ofReal (Real.sqrt 2) * ENNReal.ofReal (Real.sqrt Real.pi) :=
          mul_le_mul_right hfull_sq _
      _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi)) := by
          rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg 2), ← Real.sqrt_mul zero_le_two]
  unfold gauss1
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hinv_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hpdf : ∀ u : ℝ, ProbabilityTheory.gaussianPDF 0 1 u =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
    intro u
    rw [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [ENNReal.ofReal_mul hinv_nn]
  simp_rw [hpdf]
  rw [MeasureTheory.lintegral_const_mul _ hmeas_half]
  calc ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-u ^ 2 / 2))
      ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) *
          ENNReal.ofReal (Real.sqrt (2 * Real.pi)) :=
        mul_le_mul_right hhalf _
    _ = 1 := by
        rw [← ENNReal.ofReal_mul hinv_nn,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne',
          ENNReal.ofReal_one]

lemma gauss1_univ_pos : 0 < gauss1 Set.univ := by
  unfold gauss1
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ u in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 : ℝ) / 2)) ≤
      ∫⁻ u : ℝ, ProbabilityTheory.gaussianPDF 0 1 u := by
    refine (MeasureTheory.setLIntegral_mono' measurableSet_Ioc fun u hu => ?_).trans
      (MeasureTheory.setLIntegral_le_lintegral _ _)
    rw [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    apply Real.exp_le_exp.mpr
    have hsq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    linarith
  rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
    at hle
  have hpos : 0 < ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 : ℝ) / 2)) :=
    ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])))
      (Real.exp_pos _))
  exact lt_of_lt_of_le hpos hle

instance instIsFiniteMeasureGauss1 : IsFiniteMeasure gauss1 :=
  ⟨lt_of_le_of_lt gauss1_univ_le_one ENNReal.one_lt_top⟩

lemma lintegral_exp_mul_gauss1 (c : ℝ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (c * x)) ∂gauss1 =
      gauss1 Set.univ * ENNReal.ofReal (Real.exp (c ^ 2 / 2)) := by
  have hmeas_pdf : Measurable (ProbabilityTheory.gaussianPDF 0 1) := by
    have hfun : ProbabilityTheory.gaussianPDF 0 1 = fun x =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by
      ext x
      rw [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal_def]
      simp
    rw [hfun]
    exact (ENNReal.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)))).measurable
  have hmeas_shift : Measurable (fun x : ℝ => ProbabilityTheory.gaussianPDF 0 1 (x - c)) :=
    hmeas_pdf.comp (measurable_sub_const c)
  have hmeas_exp : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (c * x))) :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  unfold gauss1
  rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume hmeas_pdf hmeas_exp]
  have hshift : ∀ x : ℝ,
      (ProbabilityTheory.gaussianPDF 0 1 * fun y => ENNReal.ofReal (Real.exp (c * y))) x =
        ENNReal.ofReal (Real.exp (c ^ 2 / 2)) * ProbabilityTheory.gaussianPDF 0 1 (x - c) := by
    intro x
    simp only [Pi.mul_apply, ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal_def,
      NNReal.coe_one, mul_one, sub_zero]
    rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have hexp : Real.exp (-(x ^ 2) / 2) * Real.exp (c * x) =
        Real.exp (c ^ 2 / 2) * Real.exp (-((x - c) ^ 2) / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) * Real.exp (c * x)
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2) / 2) * Real.exp (c * x)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (c ^ 2 / 2) * Real.exp (-((x - c) ^ 2) / 2)) := by rw [hexp]
      _ = Real.exp (c ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((x - c) ^ 2) / 2)) := by ring
  simp_rw [hshift]
  rw [MeasureTheory.lintegral_const_mul _ hmeas_shift, mul_comm]
  congr 1
  have hl := MeasureTheory.lintegral_map (μ := (volume : Measure ℝ))
    hmeas_pdf (measurable_const_add (-c))
  rw [map_add_left_volume_real (-c)] at hl
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hl]
  apply MeasureTheory.lintegral_congr
  intro x
  congr 1
  ring

noncomputable def gaussPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gauss1)

instance instIsFiniteMeasureGaussPi (n : ℕ) : IsFiniteMeasure (gaussPi n) := by
  unfold gaussPi
  infer_instance

lemma gaussPi_univ_eq (n : ℕ) : (gaussPi n) Set.univ = (gauss1 Set.univ) ^ n := by
  unfold gaussPi
  have huniv : (Set.univ : Set (Fin n → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
    ext x; simp
  rw [huniv, Measure.pi_pi]
  simp

lemma gaussPi_univ_toReal_pos (n : ℕ) : 0 < ((gaussPi n) Set.univ).toReal := by
  rw [gaussPi_univ_eq]
  have hne : (gauss1 Set.univ) ^ n ≠ ⊤ :=
    (ENNReal.pow_lt_top (lt_of_le_of_lt gauss1_univ_le_one ENNReal.one_lt_top)).ne
  exact ENNReal.toReal_pos (ENNReal.pow_pos gauss1_univ_pos n).ne' hne

lemma gaussPi_univ_toReal_le_one (n : ℕ) : ((gaussPi n) Set.univ).toReal ≤ 1 := by
  rw [gaussPi_univ_eq]
  have h1 : (gauss1 Set.univ) ^ n ≤ 1 := by
    calc (gauss1 Set.univ) ^ n ≤ (1 : ENNReal) ^ n := pow_le_pow_left' gauss1_univ_le_one n
      _ = 1 := one_pow n
  exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one

lemma lintegral_fin_prod :
    ∀ {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, SigmaFinite (μ i)]
      (f : Fin n → ℝ → ENNReal), (∀ i, Measurable (f i)) →
      ∫⁻ g : Fin n → ℝ, ∏ i : Fin n, f i (g i) ∂(Measure.pi μ) =
        ∏ i : Fin n, ∫⁻ x : ℝ, f i x ∂(μ i)
  | 0, μ, _, f, _ => by
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by
      ext x; simp
    simp only [Finset.univ_eq_empty, Finset.prod_empty, MeasureTheory.lintegral_const, one_mul]
    rw [huniv, Measure.pi_pi]
    simp
  | n + 1, μ, _, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
    let F : ℝ × (Fin n → ℝ) → ENNReal := fun p => f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
    have hF_meas : Measurable F :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod _ fun j _ => (hf j.succ).comp
          ((measurable_pi_apply j).comp measurable_snd))
    have h1 := MeasureTheory.lintegral_map (μ := Measure.pi μ) hF_meas e.measurable
    rw [hmp.map_eq] at h1
    have hcomp : ∀ g : Fin (n + 1) → ℝ, F (e g) = ∏ i : Fin (n + 1), f i (g i) := by
      intro g
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hcomp] at h1
    rw [← h1, MeasureTheory.lintegral_prod F hF_meas.aemeasurable]
    have hsucc : (fun j : Fin n => μ (Fin.succAbove 0 j)) = fun j : Fin n => μ j.succ := rfl
    rw [hsucc]
    have hinner : ∀ x : ℝ,
        ∫⁻ y : Fin n → ℝ, F (x, y) ∂(Measure.pi fun j : Fin n => μ j.succ) =
          f 0 x * ∏ j : Fin n, ∫⁻ z : ℝ, f j.succ z ∂(μ j.succ) := by
      intro x
      dsimp only [F]
      have hm : Measurable (fun y : Fin n → ℝ => ∏ j : Fin n, f j.succ (y j)) :=
        Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
      rw [MeasureTheory.lintegral_const_mul _ hm,
        lintegral_fin_prod (fun j => μ j.succ) (fun j => f j.succ) (fun j => hf j.succ)]
    simp_rw [hinner]
    rw [MeasureTheory.lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

lemma lintegral_exp_linear_gauss {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    ∫⁻ g : Fin n → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i : Fin n, g i * a i)) ∂(gaussPi n) =
      (gaussPi n) Set.univ * ENNReal.ofReal (Real.exp (t ^ 2 * (∑ i : Fin n, (a i) ^ 2) / 2)) := by
  have heq : ∀ g : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin n, g i * a i)) =
        ∏ i : Fin n, ENNReal.ofReal (Real.exp ((t * a i) * g i)) := by
    intro g
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    apply Finset.prod_congr rfl
    intro i _
    congr 2; ring
  simp_rw [heq]
  unfold gaussPi
  rw [lintegral_fin_prod (fun _ : Fin n => gauss1)
    (fun i x => ENNReal.ofReal (Real.exp ((t * a i) * x)))
    (fun i => (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable)]
  simp_rw [lintegral_exp_mul_gauss1, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← gaussPi_univ_eq, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le,
    ← Real.exp_sum]
  congr 3
  rw [← Finset.sum_div, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma integrable_exp_linear_gauss {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    Integrable (fun g : Fin n → ℝ => Real.exp (t * ∑ i : Fin n, g i * a i)) (gaussPi n) := by
  have hcont : Continuous (fun g : Fin n → ℝ => Real.exp (t * ∑ i : Fin n, g i * a i)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum' Finset.univ
      (fun i (g : Fin n → ℝ) => g i * a i) fun i _ => (continuous_apply i).mul continuous_const))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have heq : ∀ g : Fin n → ℝ,
      ‖Real.exp (t * ∑ i : Fin n, g i * a i)‖ₑ =
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin n, g i * a i)) := fun g => by
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
  simp_rw [heq]
  rw [lintegral_exp_linear_gauss]
  exact ENNReal.mul_lt_top (measure_lt_top (gaussPi n) Set.univ) ENNReal.ofReal_lt_top

lemma integral_exp_linear_gauss {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    ∫ g : Fin n → ℝ, Real.exp (t * ∑ i : Fin n, g i * a i) ∂(gaussPi n) =
      ((gaussPi n) Set.univ).toReal * Real.exp (t ^ 2 * (∑ i : Fin n, (a i) ^ 2) / 2) := by
  have hcont : Continuous (fun g : Fin n → ℝ => Real.exp (t * ∑ i : Fin n, g i * a i)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finset_sum' Finset.univ
      (fun i (g : Fin n → ℝ) => g i * a i) fun i _ => (continuous_apply i).mul continuous_const))
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun g => (Real.exp_pos _).le) hcont.aestronglyMeasurable,
    lintegral_exp_linear_gauss, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma integrable_abs_eval_gauss {n : ℕ} (i : Fin n) :
    Integrable (fun g : Fin n → ℝ => |g i|) (gaussPi n) := by
  let e : Fin n → ℝ := fun j => if j = i then 1 else 0
  have hsum : ∀ g : Fin n → ℝ, ∑ j : Fin n, g j * e j = g i := by
    intro g
    rw [Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji; simp [e, hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hdom : Integrable (fun g : Fin n → ℝ =>
      Real.exp (1 * ∑ j : Fin n, g j * e j) + Real.exp ((-1) * ∑ j : Fin n, g j * e j))
      (gaussPi n) :=
    (integrable_exp_linear_gauss e 1).add (integrable_exp_linear_gauss e (-1))
  refine hdom.mono' (continuous_abs.comp (continuous_apply i)).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_abs, hsum g, one_mul, neg_one_mul]
  have h1 : g i ≤ Real.exp (g i) := by linarith [Real.add_one_le_exp (g i)]
  have h2 : -g i ≤ Real.exp (-g i) := by linarith [Real.add_one_le_exp (-g i)]
  have h3 : 0 < Real.exp (g i) := Real.exp_pos _
  have h4 : 0 < Real.exp (-g i) := Real.exp_pos _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma integrable_abs_linear_gauss {n : ℕ} (a : Fin n → ℝ) :
    Integrable (fun g : Fin n → ℝ => |∑ i : Fin n, g i * a i|) (gaussPi n) := by
  have hdom : Integrable (fun g : Fin n → ℝ => ∑ i : Fin n, |a i| * |g i|) (gaussPi n) :=
    integrable_finset_sum' Finset.univ (fun i (g : Fin n → ℝ) => |a i| * |g i|) fun i _ =>
      (integrable_abs_eval_gauss i).const_mul |a i|
  have hcont : Continuous (fun g : Fin n → ℝ => |∑ i : Fin n, g i * a i|) :=
    continuous_abs.comp (continuous_finset_sum' Finset.univ
      (fun i (g : Fin n → ℝ) => g i * a i) fun i _ => (continuous_apply i).mul continuous_const)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  calc |∑ i : Fin n, g i * a i|
      ≤ ∑ i : Fin n, |g i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |a i| * |g i| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, mul_comm]

lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => s.sup' hs (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    by_cases hse : s.Nonempty
    · have hfun : (fun x => (insert a s).sup' hs (fun i => f i x)) =
          fun x => max (f a x) (s.sup' hse (fun i => f i x)) := by
        ext x
        exact Finset.sup'_insert hse (fun i => f i x)
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hse fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · have hsemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hse
      subst hsemp
      have hfun : (fun x => (insert a (∅ : Finset ι)).sup' hs (fun i => f i x)) = f a := by
        ext x; simp
      rw [hfun]
      exact hf a (Finset.mem_singleton_self a)

lemma integrable_sup_abs_linear_gauss {n : ℕ} {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (v : ι → Fin n → ℝ) :
    Integrable (fun g : Fin n → ℝ => F.sup' hF (fun u => |∑ i : Fin n, g i * v u i|))
      (gaussPi n) := by
  have hcont : Continuous (fun g : Fin n → ℝ => F.sup' hF (fun u => |∑ i : Fin n, g i * v u i|)) :=
    continuous_finset_sup' F hF (fun u (g : Fin n → ℝ) => |∑ i : Fin n, g i * v u i|) fun u _ =>
      continuous_abs.comp (continuous_finset_sum' Finset.univ
        (fun i (g : Fin n → ℝ) => g i * v u i) fun i _ =>
        (continuous_apply i).mul continuous_const)
  have hdom : Integrable (fun g : Fin n → ℝ => ∑ u ∈ F, |∑ i : Fin n, g i * v u i|) (gaussPi n) :=
    integrable_finset_sum' F (fun u (g : Fin n → ℝ) => |∑ i : Fin n, g i * v u i|) fun u _ =>
      integrable_abs_linear_gauss (v u)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  obtain ⟨u0, hu0, heq⟩ := Finset.exists_mem_eq_sup' hF (fun u => |∑ i : Fin n, g i * v u i|)
  rw [Real.norm_eq_abs, heq, abs_abs]
  exact Finset.single_le_sum (f := fun u => |∑ i : Fin n, g i * v u i|)
    (fun _ _ => abs_nonneg _) hu0

lemma integral_sup_abs_linear_gauss {n : ℕ} {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (v : ι → Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (hv : ∀ u ∈ F, ∑ i : Fin n, (v u i) ^ 2 ≤ σ ^ 2) :
    ∫ g : Fin n → ℝ, F.sup' hF (fun u => |∑ i : Fin n, g i * v u i|) ∂(gaussPi n) ≤
      σ * Real.sqrt (2 * Real.log (2 * (F.card : ℝ))) := by
  let μ : Measure (Fin n → ℝ) := gaussPi n
  let p0n : ℝ := (μ Set.univ).toReal
  have hp0n_pos : 0 < p0n := gaussPi_univ_toReal_pos n
  have hp0n_le1 : p0n ≤ 1 := gaussPi_univ_toReal_le_one n
  let M : (Fin n → ℝ) → ℝ := fun g => F.sup' hF (fun u => |∑ i : Fin n, g i * v u i|)
  have hM_int : Integrable M μ := integrable_sup_abs_linear_gauss F hF v
  have hM_cont : Continuous M :=
    continuous_finset_sup' F hF (fun u (g : Fin n → ℝ) => |∑ i : Fin n, g i * v u i|) fun u _ =>
      continuous_abs.comp (continuous_finset_sum' Finset.univ
        (fun i (g : Fin n → ℝ) => g i * v u i) fun i _ =>
        (continuous_apply i).mul continuous_const)
  have hcard1 : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF.card_pos
  let L : ℝ := Real.log (2 * (F.card : ℝ))
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  let lam : ℝ := Real.sqrt (2 * L) / σ
  have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr (by positivity)) hσ
  let dom : (Fin n → ℝ) → ℝ := fun g =>
    ∑ u ∈ F, (Real.exp (lam * ∑ i : Fin n, g i * v u i) +
      Real.exp ((-lam) * ∑ i : Fin n, g i * v u i))
  have hdom_int : Integrable dom μ :=
    integrable_finset_sum' F
      (fun u (g : Fin n → ℝ) => Real.exp (lam * ∑ i : Fin n, g i * v u i) +
        Real.exp ((-lam) * ∑ i : Fin n, g i * v u i)) fun u _ =>
      (integrable_exp_linear_gauss (v u) lam).add (integrable_exp_linear_gauss (v u) (-lam))
  have hpt : ∀ g : Fin n → ℝ, Real.exp (lam * M g) ≤ dom g := by
    intro g
    obtain ⟨u0, hu0, heq⟩ := Finset.exists_mem_eq_sup' hF (fun u => |∑ i : Fin n, g i * v u i|)
    have hle1 : Real.exp (lam * M g) ≤
        Real.exp (lam * ∑ i : Fin n, g i * v u0 i) +
        Real.exp ((-lam) * ∑ i : Fin n, g i * v u0 i) := by
      change Real.exp (lam * F.sup' hF (fun u => |∑ i : Fin n, g i * v u i|)) ≤ _
      rw [heq]
      rcases le_total 0 (∑ i : Fin n, g i * v u0 i) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        linarith [Real.exp_pos ((-lam) * ∑ i : Fin n, g i * v u0 i)]
      · rw [abs_of_nonpos hneg, mul_neg, ← neg_mul]
        linarith [Real.exp_pos (lam * ∑ i : Fin n, g i * v u0 i)]
    refine hle1.trans (Finset.single_le_sum (f := fun u =>
      Real.exp (lam * ∑ i : Fin n, g i * v u i) +
        Real.exp ((-lam) * ∑ i : Fin n, g i * v u i)) ?_ hu0)
    intro u _
    exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hexpM_int : Integrable (fun g => Real.exp (lam * M g)) μ := by
    refine hdom_int.mono'
      (Real.continuous_exp.comp (continuous_const.mul hM_cont)).aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpt g
  have hdom_eval : ∫ g, dom g ∂μ ≤ p0n * (2 * (F.card : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2)) := by
    dsimp only [dom]
    rw [integral_finset_sum' F
      (fun u (g : Fin n → ℝ) => Real.exp (lam * ∑ i : Fin n, g i * v u i) +
        Real.exp ((-lam) * ∑ i : Fin n, g i * v u i)) fun u _ =>
      (integrable_exp_linear_gauss (v u) lam).add (integrable_exp_linear_gauss (v u) (-lam))]
    calc ∑ u ∈ F, ∫ g, (Real.exp (lam * ∑ i : Fin n, g i * v u i) +
            Real.exp ((-lam) * ∑ i : Fin n, g i * v u i)) ∂μ
        = ∑ u ∈ F, (p0n * (2 * Real.exp (lam ^ 2 * (∑ i : Fin n, (v u i) ^ 2) / 2))) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [MeasureTheory.integral_add (integrable_exp_linear_gauss (v u) lam)
            (integrable_exp_linear_gauss (v u) (-lam)),
            integral_exp_linear_gauss (v u) lam, integral_exp_linear_gauss (v u) (-lam),
            neg_sq]
          dsimp only [p0n, μ]; ring
      _ ≤ ∑ _u ∈ F, (p0n * (2 * Real.exp (lam ^ 2 * σ ^ 2 / 2))) := by
          apply Finset.sum_le_sum
          intro u hu
          apply mul_le_mul_of_nonneg_left _ hp0n_pos.le
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left (hv u hu) (sq_nonneg lam)
      _ = p0n * (2 * (F.card : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  let x0 : ℝ := lam * (∫ g, M g ∂μ) / p0n
  have hjensen : p0n * Real.exp x0 ≤ ∫ g, Real.exp (lam * M g) ∂μ := by
    have hline : ∀ g : Fin n → ℝ,
        Real.exp x0 * (1 + (lam * M g - x0)) ≤ Real.exp (lam * M g) := by
      intro g
      have h1 := Real.add_one_le_exp (lam * M g - x0)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x0).le
      rw [← Real.exp_add, add_sub_cancel] at h2
      linarith
    have hsub_int : Integrable (fun g => lam * M g - x0) μ :=
      (hM_int.const_mul lam).sub (integrable_const x0)
    have hint_lin : Integrable (fun g => Real.exp x0 * (1 + (lam * M g - x0))) μ :=
      ((integrable_const (1 : ℝ)).add hsub_int).const_mul (Real.exp x0)
    have hmono := MeasureTheory.integral_mono hint_lin hexpM_int hline
    have heval : ∫ g, Real.exp x0 * (1 + (lam * M g - x0)) ∂μ = p0n * Real.exp x0 := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (integrable_const (1 : ℝ)) hsub_int,
        MeasureTheory.integral_sub (hM_int.const_mul lam) (integrable_const x0),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
        MeasureTheory.integral_const]
      simp only [Measure.real, smul_eq_mul, mul_one]
      change Real.exp x0 * (p0n + (lam * ∫ g, M g ∂μ - p0n * x0)) = p0n * Real.exp x0
      dsimp only [x0]
      field_simp [hp0n_pos.ne']
      ring
    rwa [heval] at hmono
  have hexp_le : Real.exp x0 ≤ 2 * (F.card : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2) := by
    have h1 : p0n * Real.exp x0 ≤ p0n * (2 * (F.card : ℝ) * Real.exp (lam ^ 2 * σ ^ 2 / 2)) :=
      hjensen.trans ((MeasureTheory.integral_mono hexpM_int hdom_int hpt).trans hdom_eval)
    exact le_of_mul_le_mul_left h1 hp0n_pos
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hdiv : (∫ g, M g ∂μ) / p0n ≤ L / lam + lam * σ ^ 2 / 2 := by
    dsimp only [x0] at hlog
    rw [mul_div_assoc] at hlog
    have h1 := div_le_div_of_nonneg_right hlog hlam_pos.le
    rw [mul_div_cancel_left₀ _ hlam_pos.ne', add_div] at h1
    refine h1.trans_eq ?_
    congr 1
    field_simp [hlam_pos.ne']
  have hdiv2 : (∫ g, M g ∂μ) / p0n ≤ σ * Real.sqrt (2 * L) := by
    refine hdiv.trans_eq ?_
    dsimp only [lam]
    have hrt_pos : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (2 * L) ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
    have h1 : L / (Real.sqrt (2 * L) / σ) + Real.sqrt (2 * L) / σ * σ ^ 2 / 2 =
        σ * (2 * L + Real.sqrt (2 * L) ^ 2) / (2 * Real.sqrt (2 * L)) := by
      field_simp [hσ.ne', hrt_pos.ne']
    rw [h1, hsq]
    have h2 : σ * (2 * L + 2 * L) / (2 * Real.sqrt (2 * L)) =
        σ * ((2 * L) / Real.sqrt (2 * L)) := by ring
    have h3 : (2 * L) / Real.sqrt (2 * L) = Real.sqrt (2 * L) := by
      rw [div_eq_iff hrt_pos.ne', ← sq, hsq]
    rw [h2, h3]
  have hmul := mul_le_mul_of_nonneg_right hdiv2 hp0n_pos.le
  rw [div_mul_cancel₀ _ hp0n_pos.ne'] at hmul
  exact hmul.trans ((mul_le_mul_of_nonneg_left hp0n_le1 (by positivity)).trans (by rw [mul_one]))

lemma integral_abs_eval_gauss_le {n : ℕ} (i : Fin n) :
    ∫ g : Fin n → ℝ, |g i| ∂(gaussPi n) ≤ 2 := by
  let F : Finset Unit := {()}
  have hF : F.Nonempty := Finset.singleton_nonempty ()
  let v : Unit → Fin n → ℝ := fun _ j => if j = i then 1 else 0
  have hv : ∀ u ∈ F, ∑ j : Fin n, (v u j) ^ 2 ≤ (1 : ℝ) ^ 2 := by
    intro u _
    have hsum : ∑ j : Fin n, (v u j) ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hji; simp [v, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum, one_pow]
  have hbd := integral_sup_abs_linear_gauss F hF v zero_lt_one hv
  have hfun : (fun g : Fin n → ℝ => F.sup' hF (fun u => |∑ j : Fin n, g j * v u j|)) =
      fun g => |g i| := by
    ext g
    simp only [F, Finset.sup'_singleton]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [v]
    · intro j _ hji; simp [v, hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hfun] at hbd
  refine hbd.trans ?_
  simp only [F, Finset.card_singleton, Nat.cast_one, mul_one, one_mul]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hle4 : 2 * Real.log 2 ≤ 2 ^ 2 := by linarith
  calc Real.sqrt (2 * Real.log 2) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt hle4
    _ = 2 := Real.sqrt_sq (by norm_num)

lemma integrable_injNorm_gauss {d r n : ℕ} {p : ℝ} (hp : 0 < p) (T : Fin n → Tensor d r) :
    Integrable (fun g : Fin n → ℝ => injNorm p (fun a => ∑ i : Fin n, g i * T i a))
      (gaussPi n) := by
  let F : (Fin n → ℝ) → ℝ := fun g => injNorm p (fun a => ∑ i : Fin n, g i * T i a)
  have hlip : ∀ g₁ g₂ : Fin n → ℝ,
      |F g₁ - F g₂| ≤ (∑ i : Fin n, injNorm p (T i)) * ‖g₁ - g₂‖ := by
    have h1 : ∀ g₁ g₂ : Fin n → ℝ,
        F g₁ - F g₂ ≤ (∑ i : Fin n, injNorm p (T i)) * ‖g₁ - g₂‖ := by
      intro g₁ g₂
      rw [sub_le_iff_le_add]
      apply injNorm_le_of_forall hp
      intro x hx
      have hdiff : diag (fun a => ∑ i : Fin n, g₁ i * T i a) x -
          diag (fun a => ∑ i : Fin n, g₂ i * T i a) x =
          ∑ i : Fin n, (g₁ i - g₂ i) * diag (T i) x := by
        rw [diag_tensor_sum, diag_tensor_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      have hab : |diag (fun a => ∑ i : Fin n, g₁ i * T i a) x| ≤
          |diag (fun a => ∑ i : Fin n, g₂ i * T i a) x| +
          |∑ i : Fin n, (g₁ i - g₂ i) * diag (T i) x| := by
        rw [← hdiff]
        have htri := abs_add_le (diag (fun a => ∑ i : Fin n, g₂ i * T i a) x)
          (diag (fun a => ∑ i : Fin n, g₁ i * T i a) x -
            diag (fun a => ∑ i : Fin n, g₂ i * T i a) x)
        rwa [add_sub_cancel] at htri
      have hbd1 : |diag (fun a => ∑ i : Fin n, g₂ i * T i a) x| ≤ F g₂ :=
        abs_diag_le_injNorm hp _ hx
      have hbd2 : |∑ i : Fin n, (g₁ i - g₂ i) * diag (T i) x| ≤
          (∑ i : Fin n, injNorm p (T i)) * ‖g₁ - g₂‖ := by
        calc |∑ i : Fin n, (g₁ i - g₂ i) * diag (T i) x|
            ≤ ∑ i : Fin n, |(g₁ i - g₂ i) * diag (T i) x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin n, injNorm p (T i) * ‖g₁ - g₂‖ := by
              apply Finset.sum_le_sum
              intro i _
              rw [abs_mul, mul_comm]
              have hni : |g₁ i - g₂ i| ≤ ‖g₁ - g₂‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (g₁ - g₂) i
              exact mul_le_mul (abs_diag_le_injNorm hp (T i) hx) hni (abs_nonneg _)
                (injNorm_nonneg hp (T i))
          _ = (∑ i : Fin n, injNorm p (T i)) * ‖g₁ - g₂‖ := (Finset.sum_mul _ _ _).symm
      linarith
    intro g₁ g₂
    rw [abs_le]
    refine ⟨?_, h1 g₁ g₂⟩
    have h2 := h1 g₂ g₁
    rw [norm_sub_rev] at h2
    linarith
  have hcont : Continuous F := by
    rw [Metric.continuous_iff]
    intro g ε hε
    let K : ℝ := ∑ i : Fin n, injNorm p (T i) + 1
    have hK_pos : 0 < K := by
      have : 0 ≤ ∑ i : Fin n, injNorm p (T i) :=
        Finset.sum_nonneg fun i _ => injNorm_nonneg hp (T i)
      linarith
    refine ⟨ε / K, div_pos hε hK_pos, fun g' hg' => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hg'
    have h1 := hlip g' g
    have hle : (∑ i : Fin n, injNorm p (T i)) * ‖g' - g‖ ≤ K * ‖g' - g‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlt : K * ‖g' - g‖ < K * (ε / K) := mul_lt_mul_of_pos_left hg' hK_pos
    rw [mul_div_cancel₀ _ hK_pos.ne'] at hlt
    linarith
  have hdom : Integrable (fun g : Fin n → ℝ => ∑ i : Fin n, injNorm p (T i) * |g i|) (gaussPi n) :=
    integrable_finset_sum' Finset.univ (fun i (g : Fin n → ℝ) => injNorm p (T i) * |g i|)
      fun i _ => (integrable_abs_eval_gauss i).const_mul (injNorm p (T i))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (injNorm_nonneg hp _)]
  apply injNorm_le_of_forall hp
  intro x hx
  rw [diag_tensor_sum]
  calc |∑ i : Fin n, g i * diag (T i) x|
      ≤ ∑ i : Fin n, |g i * diag (T i) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, injNorm p (T i) * |g i| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_diag_le_injNorm hp (T i) hx) (abs_nonneg _)

lemma sum_half_pow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ((1 : ℝ) / 2) ^ (j + 1) ≤ 1 := by
  have heq : ∑ j ∈ Finset.range N, ((1 : ℝ) / 2) ^ (j + 1) = 1 - ((1 : ℝ) / 2) ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ N := by positivity
  linarith

lemma sum_mul_half_pow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (j + 1) ≤ 2 := by
  have heq : ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (j + 1) =
      2 - ((N : ℝ) + 2) * ((1 : ℝ) / 2) ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [heq]
  have hnn : (0 : ℝ) ≤ ((N : ℝ) + 2) * ((1 : ℝ) / 2) ^ N := by positivity
  linarith

lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have hp : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hp.le
    rw [inv_mul_cancel₀ hp.ne'] at hmul
    linarith
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

lemma clog_two_le {D : ℕ} (hD : 2 ≤ D) :
    ((Nat.clog 2 D : ℕ) : ℝ) ≤ 2 * (1 + Real.log D) := by
  have hlt : 2 ^ (Nat.clog 2 D - 1) < D := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hltR : ((2 : ℝ) ^ (Nat.clog 2 D - 1)) < (D : ℝ) := by exact_mod_cast hlt
  have hlog := Real.log_lt_log (by positivity) hltR
  rw [Real.log_pow] at hlog
  have hlog2 := half_le_log_two
  have h1 : 1 ≤ Nat.clog 2 D := by
    by_contra h0
    have hz : Nat.clog 2 D = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) D
    rw [hz, pow_zero] at hle
    omega
  have hsub : ((Nat.clog 2 D - 1 : ℕ) : ℝ) = (Nat.clog 2 D : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hsub] at hlog
  have hnn : (0 : ℝ) ≤ (Nat.clog 2 D : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Nat.clog 2 D := by exact_mod_cast h1
    linarith
  nlinarith

lemma sqrt_le_one_add {u : ℝ} (hu : 0 ≤ u) : Real.sqrt u ≤ 1 + u := by
  have h1 : u ≤ (1 + u) ^ 2 := by nlinarith
  calc Real.sqrt u ≤ Real.sqrt ((1 + u) ^ 2) := Real.sqrt_le_sqrt h1
    _ = 1 + u := Real.sqrt_sq (by linarith)

lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 =
        a + b + 2 * Real.sqrt a * Real.sqrt b := by
      have ha' := Real.sq_sqrt ha
      have hb' := Real.sq_sqrt hb
      nlinarith
    have hnn : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith
  calc Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq (by positivity)

noncomputable def Cdf (r : ℕ) (p : ℝ) : ℝ :=
  1 + 2 * (2 * Real.sqrt (2 * Real.log 8) + 2 * Real.sqrt (16 * Cp p * (C44 r) ^ 2)) +
    (20 + 4 * Real.log (8 * (r : ℝ) ^ (r + 1)))

lemma Cdf_pos {r : ℕ} {p : ℝ} (hr : 2 ≤ r) : 0 < Cdf r p := by
  unfold Cdf
  have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ (r + 1) := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    exact one_le_pow₀ this
  have hlog : 0 ≤ Real.log (8 * (r : ℝ) ^ (r + 1)) := Real.log_nonneg (by linarith)
  have hs1 : 0 ≤ Real.sqrt (2 * Real.log 8) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt (16 * Cp p * (C44 r) ^ 2) := Real.sqrt_nonneg _
  linarith

lemma large_scale_term_le {D r : ℕ} {p sc_m Ncard : ℝ} (hD : 0 < D) (hp2 : 2 ≤ p)
    (hr0 : 0 < r) (hsc0 : 0 < sc_m) (hsc1 : sc_m ≤ 1) (hN1 : 1 ≤ Ncard)
    (hcard : Ncard ≤ 4 * Real.exp (8 * Cp p * (C44 r) ^ 2 *
      (D : ℝ) ^ (1 - 2 / p) / sc_m ^ 2)) :
    2 * sc_m * Real.sqrt (2 * Real.log (2 * Ncard)) ≤
      (2 * Real.sqrt (2 * Real.log 8) + 2 * Real.sqrt (16 * Cp p * (C44 r) ^ 2)) *
        (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hexp_nn : (0 : ℝ) ≤ (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p ≤ (1 : ℝ) / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hDpow_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
    Real.one_le_rpow hD_ge1 hexp_nn
  let A1 : ℝ := 8 * Cp p * (C44 r) ^ 2
  have hA1_nn : 0 ≤ A1 := by
    have := one_le_Cp hp2
    have := C44_pos hr0
    positivity
  have hlog_le : 2 * Real.log (2 * Ncard) ≤
      2 * Real.log 8 + 2 * A1 * (D : ℝ) ^ (1 - 2 / p) / sc_m ^ 2 := by
    have h1 : 2 * Ncard ≤ 8 * Real.exp (A1 * (D : ℝ) ^ (1 - 2 / p) / sc_m ^ 2) := by
      dsimp only [A1]; linarith
    have h2 := Real.log_le_log (by linarith) h1
    conv_rhs at h2 => rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
    refine h3.trans_eq ?_
    ring
  have hsqrt_le : Real.sqrt (2 * Real.log (2 * Ncard)) ≤
      Real.sqrt (2 * Real.log 8) +
      Real.sqrt (2 * A1) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / sc_m := by
    have hlog8_nn : 0 ≤ 2 * Real.log 8 :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    have hterm2_nn : 0 ≤ 2 * A1 * (D : ℝ) ^ (1 - 2 / p) / sc_m ^ 2 := by positivity
    have h1 := (Real.sqrt_le_sqrt hlog_le).trans (sqrt_add_le hlog8_nn hterm2_nn)
    refine h1.trans_eq ?_
    congr 1
    have heq : 2 * A1 * (D : ℝ) ^ (1 - 2 / p) / sc_m ^ 2 =
        (2 * A1) * ((D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / sc_m) ^ 2 := by
      rw [div_pow, ← Real.rpow_two ((D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)),
        ← Real.rpow_mul hD_pos.le]
      have hexp : ((1 : ℝ) / 2 - 1 / p) * 2 = 1 - 2 / p := by ring
      rw [hexp]
      ring
    rw [heq, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (div_nonneg (Real.rpow_nonneg hD_pos.le _) hsc0.le), mul_div_assoc]
  have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * sc_m)
  refine hmul.trans ?_
  rw [mul_add]
  have hp1_le : 2 * sc_m * Real.sqrt (2 * Real.log 8) ≤
      2 * Real.sqrt (2 * Real.log 8) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
    have h1 : 2 * sc_m * Real.sqrt (2 * Real.log 8) ≤ 2 * Real.sqrt (2 * Real.log 8) := by
      nlinarith [Real.sqrt_nonneg (2 * Real.log 8)]
    nlinarith [Real.sqrt_nonneg (2 * Real.log 8)]
  have hp2_eq : 2 * sc_m * (Real.sqrt (2 * A1) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / sc_m) =
      2 * Real.sqrt (16 * Cp p * (C44 r) ^ 2) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
    have h16 : 2 * A1 = 16 * Cp p * (C44 r) ^ 2 := by dsimp only [A1]; ring
    rw [h16]
    field_simp [hsc0.ne']
  rw [hp2_eq]
  linarith

lemma small_scale_term_le {D M j : ℕ} {Lr Ncard : ℝ} (hD : 0 < D) (h2M : (D : ℝ) ≤ (2 : ℝ) ^ M)
    (hLr : 1 ≤ Lr) (hN1 : 1 ≤ Ncard)
    (hcard : Ncard ≤ (1 + 3 * Lr / ((1 : ℝ) / 2) ^ (M + j + 1)) ^ D) :
    ((1 : ℝ) / 2) ^ (M + j) * Real.sqrt (2 * Real.log (2 * Ncard)) ≤
      4 * (1 + Real.log (8 * Lr) + (M : ℝ)) * ((1 : ℝ) / 2) ^ (j + 1) +
      4 * ((j + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (j + 1) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hLr
  let sc_next : ℝ := ((1 : ℝ) / 2) ^ (M + j + 1)
  have hsc_pos : 0 < sc_next := by dsimp only [sc_next]; positivity
  have hsc_le1 : sc_next ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1_le_inv : (1 : ℝ) ≤ Lr / sc_next := by
    rw [le_div_iff₀ hsc_pos]; linarith
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ D := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hD
  have h2N_le : 2 * Ncard ≤ (8 * Lr / sc_next) ^ D := by
    have hbase : 1 + 3 * Lr / sc_next ≤ 4 * Lr / sc_next := by
      rw [mul_div_assoc, mul_div_assoc]; linarith
    calc 2 * Ncard
        ≤ 2 * (1 + 3 * Lr / sc_next) ^ D := mul_le_mul_of_nonneg_left hcard (by norm_num)
      _ ≤ (2 : ℝ) ^ D * (4 * Lr / sc_next) ^ D :=
          mul_le_mul h2_le (pow_le_pow_left₀ (by positivity) hbase D)
            (by positivity) (by positivity)
      _ = (8 * Lr / sc_next) ^ D := by rw [← mul_pow]; congr 1; ring
  have hlog_le : 2 * Real.log (2 * Ncard) ≤
      (2 * (D : ℝ)) * (Real.log (8 * Lr) + (M : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
    have h1 := Real.log_le_log (by linarith) h2N_le
    rw [Real.log_pow] at h1
    have hdiv_eq : 8 * Lr / sc_next = (8 * Lr) * (2 : ℝ) ^ (M + j + 1) := by
      dsimp only [sc_next]
      rw [one_div, inv_pow, div_inv_eq_mul]
    conv_rhs at h1 => rw [hdiv_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcast : ((M + j + 1 : ℕ) : ℝ) = (M : ℝ) + ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hmul2 : ((M + j + 1 : ℕ) : ℝ) * Real.log 2 ≤ (M : ℝ) + ((j + 1 : ℕ) : ℝ) := by
      rw [hcast]
      nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) (j + 1)]
    have h2 : Real.log (2 * Ncard) ≤
        (D : ℝ) * (Real.log (8 * Lr) + (M : ℝ) + ((j + 1 : ℕ) : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) hD_pos.le)
    linarith
  have hlog_nn : 0 ≤ Real.log (8 * Lr) + (M : ℝ) + ((j + 1 : ℕ) : ℝ) := by
    have : 0 ≤ Real.log (8 * Lr) := Real.log_nonneg (by linarith)
    positivity
  have hsqrt_le : Real.sqrt (2 * Real.log (2 * Ncard)) ≤
      Real.sqrt (2 * (D : ℝ)) * (1 + Real.log (8 * Lr) + (M : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
    calc Real.sqrt (2 * Real.log (2 * Ncard))
        ≤ Real.sqrt ((2 * (D : ℝ)) * (Real.log (8 * Lr) + (M : ℝ) + ((j + 1 : ℕ) : ℝ))) :=
          Real.sqrt_le_sqrt hlog_le
      _ = Real.sqrt (2 * (D : ℝ)) *
            Real.sqrt (Real.log (8 * Lr) + (M : ℝ) + ((j + 1 : ℕ) : ℝ)) :=
          Real.sqrt_mul (by positivity) _
      _ ≤ Real.sqrt (2 * (D : ℝ)) * (1 + Real.log (8 * Lr) + (M : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          have h1 := sqrt_le_one_add hlog_nn
          linarith
  have hscM_sqrt : ((1 : ℝ) / 2) ^ M * Real.sqrt (2 * (D : ℝ)) ≤ 2 := by
    have hscM : ((1 : ℝ) / 2) ^ M ≤ 1 / (D : ℝ) := by
      rw [one_div, inv_pow, one_div]
      exact inv_anti₀ hD_pos h2M
    have hsqD : Real.sqrt (2 * (D : ℝ)) / (D : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hD_pos]
      have h1 : 2 * (D : ℝ) ≤ (2 * (D : ℝ)) ^ 2 := by nlinarith
      calc Real.sqrt (2 * (D : ℝ)) ≤ Real.sqrt ((2 * (D : ℝ)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * (D : ℝ) := Real.sqrt_sq (by positivity)
    calc ((1 : ℝ) / 2) ^ M * Real.sqrt (2 * (D : ℝ))
        ≤ (1 / (D : ℝ)) * Real.sqrt (2 * (D : ℝ)) :=
          mul_le_mul_of_nonneg_right hscM (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * (D : ℝ)) / (D : ℝ) := by ring
      _ ≤ 2 := hsqD
  have hsc_split : ((1 : ℝ) / 2) ^ (M + j) = 2 * ((1 : ℝ) / 2) ^ M * ((1 : ℝ) / 2) ^ (j + 1) := by
    rw [pow_add, pow_succ]; ring
  rw [hsc_split]
  calc 2 * ((1 : ℝ) / 2) ^ M * ((1 : ℝ) / 2) ^ (j + 1) * Real.sqrt (2 * Real.log (2 * Ncard))
      ≤ 2 * ((1 : ℝ) / 2) ^ M * ((1 : ℝ) / 2) ^ (j + 1) *
          (Real.sqrt (2 * (D : ℝ)) * (1 + Real.log (8 * Lr) + (M : ℝ) + ((j + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = (2 * (((1 : ℝ) / 2) ^ M * Real.sqrt (2 * (D : ℝ)))) * ((1 : ℝ) / 2) ^ (j + 1) *
          (1 + Real.log (8 * Lr) + (M : ℝ) + ((j + 1 : ℕ) : ℝ)) := by ring
    _ ≤ (2 * 2) * ((1 : ℝ) / 2) ^ (j + 1) *
          (1 + Real.log (8 * Lr) + (M : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = 4 * (1 + Real.log (8 * Lr) + (M : ℝ)) * ((1 : ℝ) / 2) ^ (j + 1) +
        4 * ((j + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (j + 1) := by ring

lemma typeTwo_diagFree {D r n : ℕ} {p : ℝ} (hr : 2 ≤ r) (hrD : r ≤ D) (hn : 0 < n)
    (hp : 2 * (r : ℝ) ≤ p) {T : Fin n → Tensor D r}
    (hSym : ∀ i, Symmetric (T i)) (hDF : ∀ i, DiagFree (T i))
    (hnorm : ∑ i : Fin n, injNorm p (T i) ^ 2 ≤ 1) :
    (∫ g : Fin n → ℝ, injNorm p (fun a => ∑ i, g i * T i a) ∂(gaussPi n)) ≤
      Cdf r p * (1 + Real.log D + Real.log n) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
  classical
  have hD2 : 2 ≤ D := le_trans hr hrD
  have hD : 0 < D := by omega
  have hr0 : 0 < r := by omega
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hD_ge1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp2 : 2 ≤ p := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hexp_nn : (0 : ℝ) ≤ (1 : ℝ) / 2 - 1 / p := by
    have : 1 / p ≤ (1 : ℝ) / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hDpow_ge1 : (1 : ℝ) ≤ (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
    Real.one_le_rpow hD_ge1 hexp_nn
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
  have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log D + Real.log n := by linarith
  let Lr : ℝ := (r : ℝ) ^ (r + 1)
  have hLr_ge1 : 1 ≤ Lr := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr0
    exact one_le_pow₀ this
  have hLr_pos : 0 < Lr := lt_of_lt_of_le zero_lt_one hLr_ge1
  let M : ℕ := Nat.clog 2 D
  let K : ℕ := M + Nat.clog 2 n + 1
  have hM_le_K : M < K := by omega
  let sc : ℕ → ℝ := fun m => ((1 : ℝ) / 2) ^ m
  have hsc_pos : ∀ m, 0 < sc m := fun m => by dsimp only [sc]; positivity
  have hsc_le1 : ∀ m, sc m ≤ 1 := fun m => pow_le_one₀ (by norm_num) (by norm_num)
  have hsc_succ : ∀ m, sc m = 2 * sc (m + 1) := fun m => by
    dsimp only [sc]; rw [pow_succ]; ring
  have hnet_exists : ∀ m : ℕ,
      ∃ N : Finset (Fin D → ℝ),
        N.Nonempty ∧ (∀ y ∈ N, y ∈ Bp D p) ∧
        (m = 0 → N = {0}) ∧
        (1 ≤ m → m ≤ M →
          (N.card : ℝ) ≤ 4 * Real.exp (8 * Cp p * (C44 r) ^ 2 *
            (D : ℝ) ^ (1 - 2 / p) / (sc m) ^ 2) ∧
          (∀ x ∈ Bp D p, ∃ y ∈ N, dNat T x y < sc m)) ∧
        (M < m →
          (N.card : ℝ) ≤ (1 + 3 * Lr / sc m) ^ D ∧
          (∀ x ∈ Bp D p, ∃ y ∈ N, pDist p x y < sc m / Lr)) := by
    intro m
    by_cases hm0 : m = 0
    · refine ⟨{0}, Finset.singleton_nonempty 0, fun y hy => ?_, fun _ => rfl,
        fun h1 _ => by omega, fun hlt => by omega⟩
      rw [Finset.mem_singleton.mp hy]
      exact zero_mem_Bp hp0
    · by_cases hmM : m ≤ M
      · obtain ⟨N, hne, hmem, hcard, hcov⟩ :=
          exists_dNat_net_large hr hrD hp hSym hDF hnorm (hsc_pos m) (hsc_le1 m)
        exact ⟨N, hne, hmem, fun h => (hm0 h).elim, fun _ _ => ⟨hcard, hcov⟩,
          fun hlt => by omega⟩
      · have hMlt : M < m := by omega
        obtain ⟨N, hne, hmem, hcard, hcov⟩ :=
          exists_pDist_net_small hD hp1 (div_pos (hsc_pos m) hLr_pos)
        have hcard' : (N.card : ℝ) ≤ (1 + 3 * Lr / sc m) ^ D := by
          have heq : 1 + 3 / (sc m / Lr) = 1 + 3 * Lr / sc m := by
            field_simp [(hsc_pos m).ne', hLr_pos.ne']
          rwa [heq] at hcard
        exact ⟨N, hne, hmem, fun h => (hm0 h).elim, fun _ hle => by omega,
          fun _ => ⟨hcard', hcov⟩⟩
  choose N hN_ne hN_mem hN_zero hN_large hN_small using hnet_exists
  have hN_cov_dNat : ∀ m : ℕ, ∀ x ∈ Bp D p, ∃ y ∈ N m, dNat T x y ≤ sc m := by
    intro m x hx
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨0, ?_, ?_⟩
      · rw [hN_zero 0 rfl]; exact Finset.mem_singleton_self 0
      · simpa [sc] using dNat_zero_right_le hp0 hr0 hnorm hx
    · by_cases hmM : m ≤ M
      · obtain ⟨y, hy, hlt⟩ := (hN_large m (by omega) hmM).2 x hx
        exact ⟨y, hy, hlt.le⟩
      · obtain ⟨y, hy, hlt⟩ := (hN_small m (by omega)).2 x hx
        refine ⟨y, hy, ?_⟩
        have hlip := dNat_le_lip_pDist hp1 hr0 hSym hnorm hx (hN_mem m y hy)
        have hmul := mul_le_mul_of_nonneg_left hlt.le hLr_pos.le
        rw [mul_div_cancel₀ _ hLr_pos.ne'] at hmul
        exact hlip.trans hmul
  let π : ℕ → (Fin D → ℝ) → (Fin D → ℝ) := fun m x =>
    if hx : x ∈ Bp D p then
      if hm : M < m then Classical.choose ((hN_small m hm).2 x hx)
      else Classical.choose (hN_cov_dNat m x hx)
    else 0
  have hπ_mem : ∀ m : ℕ, ∀ x ∈ Bp D p, π m x ∈ N m := by
    intro m x hx
    dsimp only [π]
    simp only [hx, ↓reduceDIte]
    split_ifs with hm
    · exact (Classical.choose_spec ((hN_small m hm).2 x hx)).1
    · exact (Classical.choose_spec (hN_cov_dNat m x hx)).1
  have hπ_dNat : ∀ m : ℕ, ∀ x ∈ Bp D p, dNat T x (π m x) ≤ sc m := by
    intro m x hx
    dsimp only [π]
    simp only [hx, ↓reduceDIte]
    split_ifs with hm
    · have hspec := Classical.choose_spec ((hN_small m hm).2 x hx)
      have hlip := dNat_le_lip_pDist hp1 hr0 hSym hnorm hx (hN_mem m _ hspec.1)
      have hmul := mul_le_mul_of_nonneg_left hspec.2.le hLr_pos.le
      rw [mul_div_cancel₀ _ hLr_pos.ne'] at hmul
      exact hlip.trans hmul
    · exact (Classical.choose_spec (hN_cov_dNat m x hx)).2
  have hπ_pDist_K : ∀ x ∈ Bp D p, pDist p x (π K x) < sc K / Lr := by
    intro x hx
    dsimp only [π]
    simp only [hx, hM_le_K, ↓reduceDIte]
    exact (Classical.choose_spec ((hN_small K hM_le_K).2 x hx)).2
  have hπ_zero : ∀ x ∈ Bp D p, π 0 x = 0 := by
    intro x hx
    have hmem := hπ_mem 0 x hx
    rw [hN_zero 0 rfl] at hmem
    exact Finset.mem_singleton.mp hmem
  let Z : (Fin n → ℝ) → (Fin D → ℝ) → ℝ :=
    fun g y => diag (fun a => ∑ i : Fin n, g i * T i a) y
  let tailTerm : (Fin n → ℝ) → ℝ := fun g => sc K * ∑ i : Fin n, injNorm p (T i) * |g i|
  let stepTerm : ℕ → (Fin n → ℝ) → ℝ := fun m g =>
    (N m).sup' (hN_ne m) (fun y => |∑ i : Fin n, g i * (diag (T i) y - diag (T i) (π (m - 1) y))|)
  have hpt_chain : ∀ g : Fin n → ℝ,
      injNorm p (fun a => ∑ i : Fin n, g i * T i a) ≤
        tailTerm g + ∑ m ∈ Finset.Icc 1 K, stepTerm m g := by
    intro g
    apply injNorm_le_of_forall hp0
    intro x hx
    let ch : ℕ → (Fin D → ℝ) := fun k => Nat.rec (π K x) (fun j prev => π (K - (j + 1)) prev) k
    have hch_mem : ∀ k : ℕ, k ≤ K → ch k ∈ N (K - k) := by
      intro k hk
      induction k with
      | zero => exact hπ_mem K x hx
      | succ j ih =>
        have hj : ch j ∈ Bp D p := hN_mem (K - j) _ (ih (by omega))
        exact hπ_mem (K - (j + 1)) (ch j) hj
    have hch_zero : ch K = 0 := by
      have hmem := hch_mem K le_rfl
      rw [Nat.sub_self, hN_zero 0 rfl] at hmem
      exact Finset.mem_singleton.mp hmem
    have hZ0 : Z g (ch K) = 0 := by
      rw [hch_zero]
      exact diag_zero hr0 _
    have htele : Z g (ch 0) = ∑ k ∈ Finset.range K, (Z g (ch k) - Z g (ch (k + 1))) := by
      have h1 := Finset.sum_range_sub' (fun k => Z g (ch k)) K
      rw [hZ0, sub_zero] at h1
      exact h1.symm
    have hZ_diff : ∀ y₁ y₂ : Fin D → ℝ,
        Z g y₁ - Z g y₂ = ∑ i : Fin n, g i * (diag (T i) y₁ - diag (T i) y₂) := by
      intro y₁ y₂
      dsimp only [Z]
      rw [diag_tensor_sum, diag_tensor_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have htail_bd : |Z g x - Z g (ch 0)| ≤ tailTerm g := by
      rw [hZ_diff]
      have hch0 : ch 0 = π K x := rfl
      rw [hch0]
      calc |∑ i : Fin n, g i * (diag (T i) x - diag (T i) (π K x))|
          ≤ ∑ i : Fin n, |g i * (diag (T i) x - diag (T i) (π K x))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, sc K * (injNorm p (T i) * |g i|) := by
            apply Finset.sum_le_sum
            intro i _
            rw [abs_mul]
            have hlip := abs_diag_sub_le hp1 hr0 (hSym i) hx (hN_mem K _ (hπ_mem K x hx))
            have hdist := (hπ_pDist_K x hx).le
            have hmul := mul_le_mul_of_nonneg_left hdist
              (mul_nonneg hLr_pos.le (injNorm_nonneg hp0 (T i)))
            have hsimp : Lr * injNorm p (T i) * (sc K / Lr) = sc K * injNorm p (T i) := by
              field_simp [hLr_pos.ne']
            have hbd : |diag (T i) x - diag (T i) (π K x)| ≤ sc K * injNorm p (T i) :=
              hlip.trans (hmul.trans_eq hsimp)
            calc |g i| * |diag (T i) x - diag (T i) (π K x)|
                ≤ |g i| * (sc K * injNorm p (T i)) :=
                  mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
              _ = sc K * (injNorm p (T i) * |g i|) := by ring
        _ = tailTerm g := by dsimp only [tailTerm]; rw [← Finset.mul_sum]
    have hsum_bd : |Z g (ch 0)| ≤ ∑ m ∈ Finset.Icc 1 K, stepTerm m g := by
      rw [htele]
      calc |∑ k ∈ Finset.range K, (Z g (ch k) - Z g (ch (k + 1)))|
          ≤ ∑ k ∈ Finset.range K, |Z g (ch k) - Z g (ch (k + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, stepTerm (K - k) g := by
            apply Finset.sum_le_sum
            intro k hk
            have hklt : k < K := Finset.mem_range.mp hk
            have hmemk : ch k ∈ N (K - k) := hch_mem k hklt.le
            have hstep : ch (k + 1) = π (K - k - 1) (ch k) := by
              have hsub : K - (k + 1) = K - k - 1 := by omega
              rw [← hsub]
            rw [hstep, hZ_diff]
            exact Finset.le_sup'
              (f := fun y => |∑ i : Fin n, g i * (diag (T i) y - diag (T i) (π (K - k - 1) y))|)
              hmemk
        _ = ∑ m ∈ Finset.Icc 1 K, stepTerm m g := by
            apply Finset.sum_bij (fun k _ => K - k)
            · intro k hk
              have hklt : k < K := Finset.mem_range.mp hk
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro k₁ hk₁ k₂ hk₂ heq
              have h1 := Finset.mem_range.mp hk₁
              have h2 := Finset.mem_range.mp hk₂
              omega
            · intro m hm
              have hm' := Finset.mem_Icc.mp hm
              refine ⟨K - m, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
    have htri : |Z g x| ≤ |Z g x - Z g (ch 0)| + |Z g (ch 0)| := by
      have h : Z g x = (Z g x - Z g (ch 0)) + Z g (ch 0) := by ring
      conv_lhs => rw [h]
      exact abs_add_le _ _
    exact htri.trans (add_le_add htail_bd hsum_bd)
  have htail_int : Integrable tailTerm (gaussPi n) :=
    (integrable_finset_sum' Finset.univ (fun i (g : Fin n → ℝ) => injNorm p (T i) * |g i|)
      fun i _ => (integrable_abs_eval_gauss i).const_mul (injNorm p (T i))).const_mul (sc K)
  have hstep_int : ∀ m ∈ Finset.Icc 1 K, Integrable (stepTerm m) (gaussPi n) := fun m _ =>
    integrable_sup_abs_linear_gauss (N m) (hN_ne m)
      (fun y i => diag (T i) y - diag (T i) (π (m - 1) y))
  have hsum_step_int : Integrable (fun g => ∑ m ∈ Finset.Icc 1 K, stepTerm m g) (gaussPi n) :=
    integrable_finset_sum' (Finset.Icc 1 K) stepTerm hstep_int
  have hadd_int : Integrable (fun g => tailTerm g + ∑ m ∈ Finset.Icc 1 K, stepTerm m g)
      (gaussPi n) := htail_int.add hsum_step_int
  have hint_main := MeasureTheory.integral_mono (integrable_injNorm_gauss hp0 T)
    hadd_int hpt_chain
  rw [MeasureTheory.integral_add htail_int hsum_step_int,
    integral_finset_sum' (Finset.Icc 1 K) stepTerm hstep_int] at hint_main
  have htail_val : ∫ g, tailTerm g ∂(gaussPi n) ≤ 1 := by
    dsimp only [tailTerm]
    rw [MeasureTheory.integral_const_mul,
      integral_finset_sum' Finset.univ (fun i (g : Fin n → ℝ) => injNorm p (T i) * |g i|)
        fun i _ => (integrable_abs_eval_gauss i).const_mul (injNorm p (T i))]
    have hsum_bd : ∑ i : Fin n, ∫ g, injNorm p (T i) * |g i| ∂(gaussPi n) ≤ 2 * (n : ℝ) := by
      have h1 : ∀ i : Fin n, ∫ g, injNorm p (T i) * |g i| ∂(gaussPi n) ≤ 2 * injNorm p (T i) := by
        intro i
        rw [MeasureTheory.integral_const_mul]
        calc injNorm p (T i) * ∫ g, |g i| ∂(gaussPi n)
            ≤ injNorm p (T i) * 2 :=
              mul_le_mul_of_nonneg_left (integral_abs_eval_gauss_le i) (injNorm_nonneg hp0 (T i))
          _ = 2 * injNorm p (T i) := mul_comm _ _
      have hcs : ∑ i : Fin n, injNorm p (T i) ≤ (n : ℝ) := by
        have hsq := sq_sum_le_card_mul_sum_sq'
          (Finset.univ : Finset (Fin n)) (fun i => injNorm p (T i))
        simp only [Finset.card_univ, Fintype.card_fin] at hsq
        have hle : (∑ i : Fin n, injNorm p (T i)) ^ 2 ≤ (n : ℝ) ^ 2 := by
          have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hnn : 0 ≤ ∑ i : Fin n, injNorm p (T i) :=
          Finset.sum_nonneg fun i _ => injNorm_nonneg hp0 (T i)
        nlinarith
      calc ∑ i : Fin n, ∫ g, injNorm p (T i) * |g i| ∂(gaussPi n)
          ≤ ∑ i : Fin n, 2 * injNorm p (T i) := Finset.sum_le_sum fun i _ => h1 i
        _ = 2 * ∑ i : Fin n, injNorm p (T i) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hcs (by norm_num)
    have h2K : 2 * (n : ℝ) ≤ (2 : ℝ) ^ K := by
      have hcn : n ≤ 2 ^ (Nat.clog 2 n) := Nat.le_pow_clog (by norm_num : 1 < 2) n
      have hpow : 2 * n ≤ 2 ^ K := by
        have hle : Nat.clog 2 n + 1 ≤ K := by omega
        calc 2 * n ≤ 2 * 2 ^ (Nat.clog 2 n) := Nat.mul_le_mul_left 2 hcn
          _ = 2 ^ (Nat.clog 2 n + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hle
      exact_mod_cast hpow
    calc sc K * ∑ i : Fin n, ∫ g, injNorm p (T i) * |g i| ∂(gaussPi n)
        ≤ sc K * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hsum_bd (hsc_pos K).le
      _ ≤ sc K * (2 : ℝ) ^ K := mul_le_mul_of_nonneg_left h2K (hsc_pos K).le
      _ = 1 := by
          dsimp only [sc]
          rw [one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
  have hstep_gauss : ∀ m ∈ Finset.Icc 1 K,
      ∫ g, stepTerm m g ∂(gaussPi n) ≤
        sc (m - 1) * Real.sqrt (2 * Real.log (2 * ((N m).card : ℝ))) := by
    intro m _
    apply integral_sup_abs_linear_gauss (N m) (hN_ne m)
      (fun y i => diag (T i) y - diag (T i) (π (m - 1) y)) (hsc_pos (m - 1))
    intro y hy
    have hd := hπ_dNat (m - 1) y (hN_mem m y hy)
    have hsq := pow_le_pow_left₀ (dNat_nonneg T y (π (m - 1) y)) hd 2
    unfold dNat at hsq
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  have hsplit_sum :
      ∑ m ∈ Finset.Icc 1 K, ∫ g, stepTerm m g ∂(gaussPi n) =
        (∑ m ∈ Finset.Icc 1 M, ∫ g, stepTerm m g ∂(gaussPi n)) +
        (∑ m ∈ Finset.Icc (M + 1) K, ∫ g, stepTerm m g ∂(gaussPi n)) := by
    have hunion : Finset.Icc 1 K = Finset.Icc 1 M ∪ Finset.Icc (M + 1) K := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) K) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      have := Finset.mem_Icc.mp h1
      have := Finset.mem_Icc.mp h2
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hlarge_sum :
      ∑ m ∈ Finset.Icc 1 M, ∫ g, stepTerm m g ∂(gaussPi n) ≤
        2 * (2 * Real.sqrt (2 * Real.log 8) + 2 * Real.sqrt (16 * Cp p * (C44 r) ^ 2)) *
          (1 + Real.log D + Real.log n) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        ∫ g, stepTerm m g ∂(gaussPi n) ≤
          (2 * Real.sqrt (2 * Real.log 8) + 2 * Real.sqrt (16 * Cp p * (C44 r) ^ 2)) *
            (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have hg := hstep_gauss m (Finset.mem_Icc.mpr ⟨hm1, hmM.trans hM_le_K.le⟩)
      have hsc_rel : sc (m - 1) = 2 * sc m := by
        have hsub : m = (m - 1) + 1 := by omega
        conv_rhs => rw [hsub]
        exact hsc_succ (m - 1)
      rw [hsc_rel] at hg
      have hN1 : (1 : ℝ) ≤ ((N m).card : ℝ) := by exact_mod_cast (hN_ne m).card_pos
      exact hg.trans (large_scale_term_le hD hp2 hr0 (hsc_pos m) (hsc_le1 m) hN1
        (hN_large m hm1 hmM).1)
    have hM_bd : (M : ℝ) ≤ 2 * (1 + Real.log D + Real.log n) :=
      (clog_two_le hD2).trans (by linarith)
    calc ∑ m ∈ Finset.Icc 1 M, ∫ g, stepTerm m g ∂(gaussPi n)
        ≤ ∑ _m ∈ Finset.Icc 1 M,
            ((2 * Real.sqrt (2 * Real.log 8) + 2 * Real.sqrt (16 * Cp p * (C44 r) ^ 2)) *
              (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) := Finset.sum_le_sum hterm
      _ = (M : ℝ) * ((2 * Real.sqrt (2 * Real.log 8) + 2 * Real.sqrt (16 * Cp p * (C44 r) ^ 2)) *
            (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp
      _ ≤ (2 * (1 + Real.log D + Real.log n)) *
            ((2 * Real.sqrt (2 * Real.log 8) + 2 * Real.sqrt (16 * Cp p * (C44 r) ^ 2)) *
              (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) :=
          mul_le_mul_of_nonneg_right hM_bd (by positivity)
      _ = 2 * (2 * Real.sqrt (2 * Real.log 8) + 2 * Real.sqrt (16 * Cp p * (C44 r) ^ 2)) *
            (1 + Real.log D + Real.log n) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by ring
  have hsmall_sum :
      ∑ m ∈ Finset.Icc (M + 1) K, ∫ g, stepTerm m g ∂(gaussPi n) ≤
        (20 + 4 * Real.log (8 * Lr)) *
          (1 + Real.log D + Real.log n) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
    have hreidx :
        ∑ m ∈ Finset.Icc (M + 1) K, ∫ g, stepTerm m g ∂(gaussPi n) =
          ∑ j ∈ Finset.range (K - M), ∫ g, stepTerm (M + j + 1) g ∂(gaussPi n) := by
      symm
      apply Finset.sum_bij (fun j _ => M + j + 1)
      · intro j hj
        have := Finset.mem_range.mp hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ _ j₂ _ heq; omega
      · intro m hm
        have hm' := Finset.mem_Icc.mp hm
        refine ⟨m - M - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hreidx]
    have h2M : (D : ℝ) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) D
    have hterm : ∀ j ∈ Finset.range (K - M),
        ∫ g, stepTerm (M + j + 1) g ∂(gaussPi n) ≤
          4 * (1 + Real.log (8 * Lr) + (M : ℝ)) * ((1 : ℝ) / 2) ^ (j + 1) +
          4 * ((j + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (j + 1) := by
      intro j hj
      have hjlt : j < K - M := Finset.mem_range.mp hj
      have hg := hstep_gauss (M + j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hN1 : (1 : ℝ) ≤ ((N (M + j + 1)).card : ℝ) := by
        exact_mod_cast (hN_ne (M + j + 1)).card_pos
      have hsub : M + j + 1 - 1 = M + j := by omega
      rw [hsub] at hg
      exact hg.trans (small_scale_term_le hD h2M hLr_ge1 hN1 (hN_small (M + j + 1) (by omega)).1)
    have hM_bd : (M : ℝ) ≤ 2 * (1 + Real.log D + Real.log n) :=
      (clog_two_le hD2).trans (by linarith)
    have hlog8_nn : 0 ≤ Real.log (8 * Lr) := Real.log_nonneg (by linarith)
    calc ∑ j ∈ Finset.range (K - M), ∫ g, stepTerm (M + j + 1) g ∂(gaussPi n)
        ≤ ∑ j ∈ Finset.range (K - M),
            (4 * (1 + Real.log (8 * Lr) + (M : ℝ)) * ((1 : ℝ) / 2) ^ (j + 1) +
              4 * ((j + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (j + 1)) := Finset.sum_le_sum hterm
      _ = 4 * (1 + Real.log (8 * Lr) + (M : ℝ)) *
            (∑ j ∈ Finset.range (K - M), ((1 : ℝ) / 2) ^ (j + 1)) +
          4 * (∑ j ∈ Finset.range (K - M),
            ((j + 1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ (j + 1)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ 4 * (1 + Real.log (8 * Lr) + (M : ℝ)) * 1 + 4 * 2 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (sum_half_pow_le (K - M)) (by positivity)
          · exact mul_le_mul_of_nonneg_left (sum_mul_half_pow_le (K - M)) (by norm_num)
      _ ≤ (20 + 4 * Real.log (8 * Lr)) * (1 + Real.log D + Real.log n) := by
          nlinarith
      _ ≤ (20 + 4 * Real.log (8 * Lr)) *
            (1 + Real.log D + Real.log n) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
          have hnn : 0 ≤ (20 + 4 * Real.log (8 * Lr)) * (1 + Real.log D + Real.log n) := by
            positivity
          nlinarith
  have htail_final : (1 : ℝ) ≤
      1 * (1 + Real.log D + Real.log n) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
    nlinarith
  calc ∫ g : Fin n → ℝ, injNorm p (fun a => ∑ i, g i * T i a) ∂(gaussPi n)
      ≤ (∫ g, tailTerm g ∂(gaussPi n)) +
          ((∑ m ∈ Finset.Icc 1 M, ∫ g, stepTerm m g ∂(gaussPi n)) +
          (∑ m ∈ Finset.Icc (M + 1) K, ∫ g, stepTerm m g ∂(gaussPi n))) := by
        rwa [← hsplit_sum]
    _ ≤ 1 * (1 + Real.log D + Real.log n) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) +
        (2 * (2 * Real.sqrt (2 * Real.log 8) + 2 * Real.sqrt (16 * Cp p * (C44 r) ^ 2)) *
            (1 + Real.log D + Real.log n) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) +
          (20 + 4 * Real.log (8 * Lr)) *
            (1 + Real.log D + Real.log n) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) :=
        add_le_add (htail_val.trans htail_final) (add_le_add hlarge_sum hsmall_sum)
    _ = Cdf r p * (1 + Real.log D + Real.log n) * (D : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
        unfold Cdf; dsimp only [Lr]; ring

lemma typeTwo_of_two_mul_le {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : 2 * (r : ℝ) ≤ p) :
    TypeTwo r p := by
  have hr0 : 0 < r := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr0
  have hr_ge1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hp1 : 1 ≤ p := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hp0 : 0 < p := by linarith
  let C : ℝ := ((r : ℝ) ^ ((r : ℝ) / p) * (r : ℝ) ^ r / (r.factorial : ℝ)) *
    (1 + Real.log r) * (r : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * Cdf r p
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hfac : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr_ge1
    have hCdf : 0 < Cdf r p := Cdf_pos hr
    have hrp1 : 0 < (r : ℝ) ^ ((r : ℝ) / p) := Real.rpow_pos_of_pos hr_pos _
    have hrp2 : 0 < (r : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := Real.rpow_pos_of_pos hr_pos _
    positivity
  refine ⟨C, 1, hC_pos, fun d n hd hn T hSym => ?_⟩
  simp only [pow_one]
  let Msq : ℝ := ∑ i : Fin n, injNorm p (T i) ^ 2
  have hMsq_nn : 0 ≤ Msq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hM0 : Msq = 0
  · have hTi0 : ∀ i : Fin n, injNorm p (T i) = 0 := by
      intro i
      have hle := Finset.single_le_sum (f := fun j => injNorm p (T j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq0 : injNorm p (T i) ^ 2 = 0 := le_antisymm (hle.trans_eq hM0) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have hlhs0 : ∀ g : Fin n → ℝ, injNorm p (fun a => ∑ i : Fin n, g i * T i a) = 0 := by
      intro g
      apply le_antisymm _ (injNorm_nonneg hp0 _)
      apply injNorm_le_of_forall hp0
      intro x hx
      rw [diag_tensor_sum]
      have hzero : ∑ i : Fin n, g i * diag (T i) x = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hd0 : |diag (T i) x| = 0 :=
          le_antisymm ((abs_diag_le_injNorm hp0 (T i) hx).trans_eq (hTi0 i)) (abs_nonneg _)
        rw [abs_eq_zero.mp hd0, mul_zero]
      rw [hzero, abs_zero]
    simp_rw [hlhs0, MeasureTheory.integral_zero]
    rw [show ∑ i : Fin n, injNorm p (T i) ^ 2 = 0 from hM0, Real.sqrt_zero, mul_zero]
  · have hMsq_pos : 0 < Msq := lt_of_le_of_ne hMsq_nn (Ne.symm hM0)
    let Mnorm : ℝ := Real.sqrt Msq
    have hM_pos : 0 < Mnorm := Real.sqrt_pos.mpr hMsq_pos
    have hM_sq : Mnorm ^ 2 = Msq := Real.sq_sqrt hMsq_pos.le
    let T1 : Fin n → Tensor d r := fun i a => Mnorm⁻¹ * T i a
    have hT1_sym : ∀ i, Symmetric (T1 i) := fun i σ a => by
      dsimp only [T1]; rw [hSym i σ a]
    have hT1_norm : ∑ i : Fin n, injNorm p (T1 i) ^ 2 = 1 := by
      have heq : ∀ i : Fin n, injNorm p (T1 i) = Mnorm⁻¹ * injNorm p (T i) := fun i =>
        injNorm_smul hp0 (inv_nonneg.mpr hM_pos.le) (T i)
      simp_rw [heq, mul_pow, ← Finset.mul_sum]
      change (Mnorm⁻¹) ^ 2 * Msq = 1
      rw [inv_pow, hM_sq, inv_mul_cancel₀ hMsq_pos.ne']
    let S : Fin n → Tensor (r * d) r := fun i a => ((r : ℝ) ^ r)⁻¹ * symT (T1 i) a
    have hS_sym : ∀ i, Symmetric (S i) := fun i σ a => by
      dsimp only [S]; rw [symT_symmetric (hT1_sym i) σ a]
    have hS_df : ∀ i, DiagFree (S i) := fun i a hni => by
      dsimp only [S]; rw [symT_diagFree (T1 i) a hni, mul_zero]
    have hS_norm : ∑ i : Fin n, injNorm p (S i) ^ 2 ≤ 1 := by
      have hterm : ∀ i : Fin n, injNorm p (S i) ≤ injNorm p (T1 i) := by
        intro i
        dsimp only [S]
        rw [injNorm_smul hp0 (by positivity) (symT (T1 i))]
        calc ((r : ℝ) ^ r)⁻¹ * injNorm p (symT (T1 i))
            ≤ ((r : ℝ) ^ r)⁻¹ * ((r : ℝ) ^ r * injNorm p (T1 i)) :=
              mul_le_mul_of_nonneg_left (injNorm_symT_le hp1 hr0 (hT1_sym i)) (by positivity)
          _ = injNorm p (T1 i) := inv_mul_cancel_left₀ (by positivity) _
      calc ∑ i : Fin n, injNorm p (S i) ^ 2
          ≤ ∑ i : Fin n, injNorm p (T1 i) ^ 2 := Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (injNorm_nonneg hp0 (S i)) (hterm i) 2
        _ = 1 := hT1_norm
    have hpt_le : ∀ g : Fin n → ℝ,
        injNorm p (fun a => ∑ i : Fin n, g i * T i a) ≤
          Mnorm * ((r : ℝ) ^ ((r : ℝ) / p) * (r : ℝ) ^ r / (r.factorial : ℝ)) *
            injNorm p (fun a => ∑ i : Fin n, g i * S i a) := by
      intro g
      have hT_eq : (fun a => ∑ i : Fin n, g i * T i a) =
          fun a => Mnorm * ∑ i : Fin n, g i * T1 i a := by
        ext a
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [T1]
        rw [← mul_assoc, mul_comm Mnorm (g i), mul_assoc, mul_inv_cancel_left₀ hM_pos.ne']
      rw [hT_eq, injNorm_smul hp0 hM_pos.le]
      have hsum_sym : Symmetric (fun a => ∑ i : Fin n, g i * T1 i a) := by
        intro σ a
        apply Finset.sum_congr rfl
        intro i _
        rw [hT1_sym i σ a]
      have hsym_le := injNorm_le_injNorm_symT hp0 hr0 hsum_sym
      have hsym_eq : symT (fun a => ∑ i : Fin n, g i * T1 i a) =
          fun a => (r : ℝ) ^ r * ∑ i : Fin n, g i * S i a := by
        rw [symT_linear]
        ext a
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [S]
        rw [← mul_assoc, mul_comm ((r : ℝ) ^ r) (g i), mul_assoc,
          mul_inv_cancel_left₀ (by positivity)]
      rw [hsym_eq, injNorm_smul hp0 (by positivity)] at hsym_le
      calc Mnorm * injNorm p (fun a => ∑ i : Fin n, g i * T1 i a)
          ≤ Mnorm * (((r : ℝ) ^ ((r : ℝ) / p) / (r.factorial : ℝ)) *
              ((r : ℝ) ^ r * injNorm p (fun a => ∑ i : Fin n, g i * S i a))) :=
            mul_le_mul_of_nonneg_left hsym_le hM_pos.le
        _ = Mnorm * ((r : ℝ) ^ ((r : ℝ) / p) * (r : ℝ) ^ r / (r.factorial : ℝ)) *
              injNorm p (fun a => ∑ i : Fin n, g i * S i a) := by ring
    have hint_le :
        (∫ g : Fin n → ℝ, injNorm p (fun a => ∑ i, g i * T i a) ∂(gaussPi n)) ≤
          Mnorm * ((r : ℝ) ^ ((r : ℝ) / p) * (r : ℝ) ^ r / (r.factorial : ℝ)) *
            ∫ g : Fin n → ℝ, injNorm p (fun a => ∑ i, g i * S i a) ∂(gaussPi n) := by
      have h1 := MeasureTheory.integral_mono (integrable_injNorm_gauss hp0 T)
        ((integrable_injNorm_gauss hp0 S).const_mul _) hpt_le
      rwa [MeasureTheory.integral_const_mul] at h1
    have hrD : r ≤ r * d := Nat.le_mul_of_pos_right r hd
    have hdf := typeTwo_diagFree hr hrD hn hp hS_sym hS_df hS_norm
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hlog_rd : 1 + Real.log ((r * d : ℕ) : ℝ) + Real.log n ≤
        (1 + Real.log r) * (1 + Real.log d + Real.log n) := by
      rw [Nat.cast_mul, Real.log_mul hr_pos.ne' hd_pos.ne']
      have hlogr : 0 ≤ Real.log r := Real.log_nonneg hr_ge1
      have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
      have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
      nlinarith
    have hpow_rd : ((r * d : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) =
        (r : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) := by
      rw [Nat.cast_mul, Real.mul_rpow hr_pos.le hd_pos.le]
    have hfac_nn : 0 ≤ Mnorm * ((r : ℝ) ^ ((r : ℝ) / p) * (r : ℝ) ^ r / (r.factorial : ℝ)) := by
      positivity
    have hmeas_eq : (Measure.pi fun _ : Fin n => gaussianReal 0 1) = gaussPi n := by
      unfold gaussPi
      simp only [gaussianReal_zero_one_eq]
    rw [hmeas_eq]
    change (∫ g : Fin n → ℝ, injNorm p (fun a => ∑ i, g i * T i a) ∂(gaussPi n)) ≤
      C * (1 + Real.log d + Real.log n) * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * Mnorm
    calc (∫ g : Fin n → ℝ, injNorm p (fun a => ∑ i, g i * T i a) ∂(gaussPi n))
        ≤ Mnorm * ((r : ℝ) ^ ((r : ℝ) / p) * (r : ℝ) ^ r / (r.factorial : ℝ)) *
            (Cdf r p * (1 + Real.log ((r * d : ℕ) : ℝ) + Real.log n) *
              ((r * d : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) :=
          hint_le.trans (mul_le_mul_of_nonneg_left hdf hfac_nn)
      _ ≤ Mnorm * ((r : ℝ) ^ ((r : ℝ) / p) * (r : ℝ) ^ r / (r.factorial : ℝ)) *
            (Cdf r p * ((1 + Real.log r) * (1 + Real.log d + Real.log n)) *
              ((r : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p))) := by
          rw [hpow_rd]
          apply mul_le_mul_of_nonneg_left _ hfac_nn
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hlog_rd (Cdf_pos hr).le
      _ = C * (1 + Real.log d + Real.log n) * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * Mnorm := by
          dsimp only [C]
          ring

end CS_F_ALGC_0018

theorem BR.solution : Boundless.Problems.Reserve.TensorTypeTwo.Upper := by
  intro r hr p hp
  exact CS_F_ALGC_0018.typeTwo_of_two_mul_le hr hp
