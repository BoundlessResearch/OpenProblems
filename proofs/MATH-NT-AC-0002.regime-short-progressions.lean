/-
Proof of `Boundless.Problems.Curated.ErdosArithmeticProgressions.ShortProgressions`
(MATH-NT-AC-0002, regime `short-progressions`): every set `A ⊆ ℕ` whose sum of reciprocals
diverges contains arithmetic progressions of every length `k ≤ 3`.

The case `k = 3` was first proved by T. F. Bloom and O. Sisask, "Breaking the logarithmic barrier
in Roth's theorem on arithmetic progressions" (arXiv:2007.03528). This file does not follow that
paper. It proves a bound of the kind found by Z. Kelley and R. Meka, "Strong bounds for
3-progressions" (FOCS 2023, arXiv:2302.05537): a subset of `ℤ/Mℤ`, `M` odd, of density `α` without
three-term progressions has `M ≤ exp (C (log (2/α) + 2)^23)`. The exponent 23 is weaker than the
12 of Kelley and Meka, and it is enough here. The proof follows the exposition of T. F. Bloom and
O. Sisask, "The Kelley-Meka bounds for sets free of three-term arithmetic progressions", Essential
Number Theory 2 (2023), 15-44 (arXiv:2302.07211). The numbers of lemmas, propositions and theorems
"of Bloom-Sisask" in the comments below are those of version 3 of that preprint. The
almost-periodicity results are Theorems 2.1, 5.1 and 5.4 and Proposition 5.3 of T. Schoen and
O. Sisask, "Roth's theorem for four variables and additive structures in sums of sparse sets",
Forum Math. Sigma 4 (2016), e5 (arXiv:1408.2568). Regular Bohr sets go back to J. Bourgain, "On
triples in arithmetic progression", Geom. Funct. Anal. 9 (1999), 968-984. The cases `k ≤ 2` are
elementary, and the last section sums over dyadic blocks.

Other Lean 4 formalizations exist. This file does not use them.

* LeanAPAP by Y. Dillies and B. Mehta, with a blueprint by T. Bloom and Y. Dillies
  (github.com/YaelDillies/LeanAPAP), formalizes the same exposition. It proves the finite field
  case and states the integer case.
* B. Alexeev formalized the Kelley-Meka bound as Erdős Problem 140 (github.com/plby/lean-proofs,
  `Erdos140.erdos_140`). From it, github.com/Koerbser/erdos-3-autolab derives the three-term
  case of the reciprocal theorem as it is stated in github.com/google-deepmind/formal-conjectures
  (`Erdos3.erdos_3.variants.three`).
* The Kelley-Meka bound for the integers is also proved in github.com/cslib-community/cslib-frontier
  (S. Schlesinger, `rothNumberNat_le_kelleyMeka`, with the exponent 1/9 of Bloom and Sisask,
  arXiv:2309.02353), in github.com/google-deepmind/formal-papers-2024 (`arxiv/2404.07180`,
  `roth_kelley_meka_bound`) and in github.com/RoaminS/erdos142-kelley-meka-lean4 (R. Kocupyr,
  `Erdos142.logBoundThree`).
* The OpenAI mathematics release (github.com/openai/math, family 159) contains a Lean development
  for every length `k` (`OAI.Erdos3.manuscriptReciprocalProgressionTheorem`). We did not check it.

`LongProgressions` (`k ≥ 4`) and `Goal` are not proved here.
-/
import Boundless.Problems.Curated.ErdosArithmeticProgressions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic

namespace KelleyMekaProof

open Finset BigOperators Classical

/-! ## Section 1: Elementary Inequalities, Finite Jensen, and Hoeffding Moments -/

private lemma sum_div_eq {α K : Type*} [DivisionRing K] (s : Finset α) (f : α → K) (c : K) :
    (∑ a ∈ s, f a) / c = ∑ a ∈ s, f a / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Finite Jensen's inequality for `Real.exp`. -/
private lemma jensen_exp {α : Type*} (s : Finset α) (w f : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hsum : ∑ a ∈ s, w a = 1) :
    Real.exp (∑ a ∈ s, w a * f a) ≤ ∑ a ∈ s, w a * Real.exp (f a) := by
  let μ := ∑ a ∈ s, w a * f a
  have hpos : 0 < Real.exp μ := Real.exp_pos μ
  have h1 : ∀ a ∈ s, w a * (1 + (f a - μ)) ≤ w a * (Real.exp (f a) / Real.exp μ) := by
    intro a ha
    have hle : 1 + (f a - μ) ≤ Real.exp (f a - μ) := by linarith [Real.add_one_le_exp (f a - μ)]
    rw [Real.exp_sub] at hle
    exact mul_le_mul_of_nonneg_left hle (hw a ha)
  have h2 := Finset.sum_le_sum h1
  have hlhs : ∑ a ∈ s, w a * (1 + (f a - μ)) = 1 := by
    have : ∑ a ∈ s, w a * (1 + (f a - μ)) =
        (∑ a ∈ s, w a) + (∑ a ∈ s, w a * f a) - μ * (∑ a ∈ s, w a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [this, hsum]; dsimp only [μ]; ring
  have hrhs : ∑ a ∈ s, w a * (Real.exp (f a) / Real.exp μ) =
      (∑ a ∈ s, w a * Real.exp (f a)) / Real.exp μ := by
    rw [sum_div_eq]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hlhs, hrhs, le_div_iff₀ hpos] at h2
  linarith

/-- Elementary Young-style tangent inequality `(p + 1) a^p b ≤ p a^(p+1) + b^(p+1)`. -/
private lemma pow_tangent_ineq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ p : ℕ, ((p : ℝ) + 1) * a ^ p * b ≤ (p : ℝ) * a ^ (p + 1) + b ^ (p + 1)
  | 0 => by simp
  | p + 1 => by
    have ih := pow_tangent_ineq ha hb p
    have hmul : a * (((p : ℝ) + 1) * a ^ p * b) ≤ a * ((p : ℝ) * a ^ (p + 1) + b ^ (p + 1)) :=
      mul_le_mul_of_nonneg_left ih ha
    have hmono : 0 ≤ (a ^ (p + 1) - b ^ (p + 1)) * (a - b) := by
      rcases le_total a b with hab | hba
      · have hp : a ^ (p + 1) ≤ b ^ (p + 1) := pow_le_pow_left₀ ha hab (p + 1)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hp : b ^ (p + 1) ≤ a ^ (p + 1) := pow_le_pow_left₀ hb hba (p + 1)
        exact mul_nonneg (by linarith) (by linarith)
    push_cast
    have hexp : a * ((p : ℝ) * a ^ (p + 1) + b ^ (p + 1)) =
        (p : ℝ) * a ^ (p + 2) + a * b ^ (p + 1) := by ring
    have hexp2 : a * (((p : ℝ) + 1) * a ^ p * b) = ((p : ℝ) + 1) * a ^ (p + 1) * b := by ring
    have hexp3 : (a ^ (p + 1) - b ^ (p + 1)) * (a - b) =
        a ^ (p + 2) - a ^ (p + 1) * b - a * b ^ (p + 1) + b ^ (p + 2) := by ring
    linarith

/-- Finite Jensen's inequality for `x ↦ x ^ p` on nonnegative values. -/
private lemma jensen_pow {α : Type*} (s : Finset α) (w f : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hsum : ∑ a ∈ s, w a = 1)
    (hf : ∀ a ∈ s, 0 ≤ f a) (p : ℕ) :
    (∑ a ∈ s, w a * f a) ^ p ≤ ∑ a ∈ s, w a * (f a) ^ p := by
  cases p with
  | zero => simp [hsum]
  | succ q =>
    let μ := ∑ a ∈ s, w a * f a
    have hμ : 0 ≤ μ := Finset.sum_nonneg (fun a ha => mul_nonneg (hw a ha) (hf a ha))
    have h1 : ∀ a ∈ s,
        w a * (((q : ℝ) + 1) * μ ^ q * f a - (q : ℝ) * μ ^ (q + 1)) ≤ w a * (f a) ^ (q + 1) := by
      intro a ha
      have ht := pow_tangent_ineq hμ (hf a ha) q
      exact mul_le_mul_of_nonneg_left (by linarith) (hw a ha)
    have h2 := Finset.sum_le_sum h1
    have hlhs : ∑ a ∈ s, w a * (((q : ℝ) + 1) * μ ^ q * f a - (q : ℝ) * μ ^ (q + 1)) =
        μ ^ (q + 1) := by
      have : ∑ a ∈ s, w a * (((q : ℝ) + 1) * μ ^ q * f a - (q : ℝ) * μ ^ (q + 1)) =
          ((q : ℝ) + 1) * μ ^ q * (∑ a ∈ s, w a * f a) -
            (q : ℝ) * μ ^ (q + 1) * (∑ a ∈ s, w a) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [this, hsum]; dsimp only [μ]; ring
    linarith

/-- Weighted finite Cauchy-Schwarz inequality. -/
private lemma cauchy_schwarz_weighted {α : Type*} (s : Finset α) (w f g : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) :
    (∑ a ∈ s, w a * f a * g a) ^ 2 ≤
      (∑ a ∈ s, w a * (f a) ^ 2) * (∑ a ∈ s, w a * (g a) ^ 2) := by
  have hnn : 0 ≤ ∑ a ∈ s, ∑ b ∈ s, w a * w b * (f a * g b - f b * g a) ^ 2 :=
    Finset.sum_nonneg (fun a ha => Finset.sum_nonneg (fun b hb =>
      mul_nonneg (mul_nonneg (hw a ha) (hw b hb)) (sq_nonneg _)))
  have hexp : ∑ a ∈ s, ∑ b ∈ s, w a * w b * (f a * g b - f b * g a) ^ 2 =
      2 * ((∑ a ∈ s, w a * (f a) ^ 2) * (∑ b ∈ s, w b * (g b) ^ 2) -
           (∑ a ∈ s, w a * f a * g a) ^ 2) := by
    have hsplit : ∀ a ∈ s, ∑ b ∈ s, w a * w b * (f a * g b - f b * g a) ^ 2 =
        (w a * (f a) ^ 2) * (∑ b ∈ s, w b * (g b) ^ 2) +
        (w a * (g a) ^ 2) * (∑ b ∈ s, w b * (f b) ^ 2) -
        2 * (w a * f a * g a) * (∑ b ∈ s, w b * f b * g b) := by
      intro a _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- Elementary bound `exp(u - u^2) ≤ 1 + u` for `|u| ≤ 1/2`. -/
private lemma exp_sub_sq_le_one_add {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.exp (u - u ^ 2) ≤ 1 + u := by
  rw [abs_le] at hu
  have h1u : 0 < 1 + u := by linarith
  have hinv : 1 ≤ (1 + u) * Real.exp (u ^ 2 - u) := by
    by_cases h0 : 0 ≤ u
    · have hle : 1 + (u ^ 2 - u) ≤ Real.exp (u ^ 2 - u) := by
        linarith [Real.add_one_le_exp (u ^ 2 - u)]
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt h1u)
      have hpoly : 1 ≤ (1 + u) * (1 + (u ^ 2 - u)) := by nlinarith [sq_nonneg u]
      linarith
    · push Not at h0
      have hx : 0 ≤ u ^ 2 - u := by nlinarith
      have h2 := Real.sum_le_exp_of_nonneg hx 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
      norm_num at h2
      have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt h1u)
      have hpoly : 1 ≤ (1 + u) * (1 + (u ^ 2 - u) + (u ^ 2 - u) ^ 2 / 2) := by
        have hfac : (1 + u) * (1 + (u ^ 2 - u) + (u ^ 2 - u) ^ 2 / 2) - 1 =
            u ^ 2 * (1 + u - u ^ 2 + u ^ 3) / 2 := by ring
        have hpos2 : 0 ≤ 1 + u - u ^ 2 + u ^ 3 := by nlinarith [sq_nonneg (u + 1 / 2)]
        have : 0 ≤ u ^ 2 * (1 + u - u ^ 2 + u ^ 3) / 2 :=
          div_nonneg (mul_nonneg (sq_nonneg u) hpos2) (by norm_num)
        linarith
      linarith
  have hneg : Real.exp (u - u ^ 2) = (Real.exp (u ^ 2 - u))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg]
  have hepos : 0 < Real.exp (u ^ 2 - u) := Real.exp_pos _
  rw [inv_eq_one_div, div_le_iff₀ hepos]
  linarith

/-- Bound `(exp x + exp (-x)) / 2 ≤ exp (x ^ 2)` for all `x : ℝ`. -/
private lemma cosh_le_exp_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2) := by
  have h1 : ∀ y : ℝ, 0 ≤ y → (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2) := by
    intro y hy
    by_cases hy1 : 1 ≤ y
    · have hle1 : Real.exp y ≤ Real.exp (y ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
      have hle2 : Real.exp (-y) ≤ Real.exp (y ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    · push Not at hy1
      have hbp := Real.exp_bound (show |y| ≤ 1 by rw [abs_of_nonneg hy]; linarith)
        (n := 4) (by norm_num)
      have hbn := Real.exp_bound (show |-y| ≤ 1 by rw [abs_neg, abs_of_nonneg hy]; linarith)
        (n := 4) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hbp hbn
      rw [abs_le] at hbp hbn
      have habsy : |y| = y := abs_of_nonneg hy
      have habsny : |-y| = y := by rw [abs_neg, habsy]
      rw [habsy] at hbp
      rw [habsny] at hbn
      norm_num at hbp hbn
      have hneg3 : (-y) ^ 3 = -(y ^ 3) := by ring
      have hy2 : y ^ 2 ≤ 1 := by nlinarith
      have hy4 : y ^ 4 ≤ y ^ 2 := by nlinarith [sq_nonneg y]
      have havg : (Real.exp y + Real.exp (-y)) / 2 ≤ 1 + y ^ 2 := by
        linarith [hbp.2, hbn.2]
      linarith [Real.add_one_le_exp (y ^ 2)]
  by_cases hx : 0 ≤ x
  · exact h1 x hx
  · push Not at hx
    have h2 := h1 (-x) (by linarith)
    simpa [neg_sq, add_comm] using h2

/-- MGF bound for a centered bounded function on a nonempty `Finset`. -/
private lemma centered_mgf_le {α : Type*} (s : Finset α) (hs : s.Nonempty) (g : α → ℝ)
    (hmean : ∑ a ∈ s, g a = 0) (hbnd : ∀ a ∈ s, |g a| ≤ 1) (t : ℝ) :
    (∑ a ∈ s, Real.exp (t * g a)) / (s.card : ℝ) ≤ Real.exp (t ^ 2) := by
  have hsc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hpt : ∀ a ∈ s, Real.exp (t * g a) ≤
      ((1 + g a) / 2) * Real.exp t + ((1 - g a) / 2) * Real.exp (-t) := by
    intro a ha
    have hg := abs_le.mp (hbnd a ha)
    let w : Bool → ℝ := fun b => if b then (1 + g a) / 2 else (1 - g a) / 2
    let f : Bool → ℝ := fun b => if b then t else -t
    have hjen := jensen_exp Finset.univ w f
      (fun b _ => by cases b <;> simp only [w, ↓reduceIte, Bool.false_eq_true] <;> linarith)
      (by simp [w]; ring)
    have hsum_wf : ∑ b ∈ (Finset.univ : Finset Bool), w b * f b = t * g a := by
      simp [w, f]; ring
    have hsum_we : ∑ b ∈ (Finset.univ : Finset Bool), w b * Real.exp (f b) =
        ((1 + g a) / 2) * Real.exp t + ((1 - g a) / 2) * Real.exp (-t) := by
      simp [w, f]
    rwa [hsum_wf, hsum_we] at hjen
  have hsum_le := Finset.sum_le_sum hpt
  have hrhs : ∑ a ∈ s, (((1 + g a) / 2) * Real.exp t + ((1 - g a) / 2) * Real.exp (-t)) =
      (s.card : ℝ) * ((Real.exp t + Real.exp (-t)) / 2) := by
    have : ∑ a ∈ s, (((1 + g a) / 2) * Real.exp t + ((1 - g a) / 2) * Real.exp (-t)) =
        (∑ _a ∈ s, (Real.exp t + Real.exp (-t)) / 2) +
        ((Real.exp t - Real.exp (-t)) / 2) * (∑ a ∈ s, g a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [this, hmean, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hrhs] at hsum_le
  rw [div_le_iff₀ hsc]
  have hcosh := cosh_le_exp_sq t
  nlinarith

/-- Product MGF over `m`-tuples `Fin m → α` of independent samples from `s`. -/
private lemma tuple_mgf_le {α : Type*} [Fintype α] (s : Finset α) (hs : s.Nonempty) (g : α → ℝ)
    (hmean : ∑ a ∈ s, g a = 0) (hbnd : ∀ a ∈ s, |g a| ≤ 1) (m : ℕ) (t : ℝ) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
      Real.exp (t * ∑ i : Fin m, g (v i))) ≤
    ((s.card : ℝ) ^ m) * Real.exp ((m : ℝ) * t ^ 2) := by
  have hsc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hprod : ∀ k : ℕ, ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s),
      ∏ i : Fin k, Real.exp (t * g (v i)) = (∑ a ∈ s, Real.exp (t * g a)) ^ k := by
    intro k
    induction k with
    | zero =>
      have hpi : Fintype.piFinset (fun _ : Fin 0 => s) = Finset.univ := by
        ext v; simp
      rw [hpi, Fintype.sum_unique, pow_zero, Finset.univ_eq_empty, Finset.prod_empty]
    | succ k ih =>
      have hmap : Fintype.piFinset (fun _ : Fin (k + 1) => s) =
          (s ×ˢ Fintype.piFinset (fun _ : Fin k => s)).map
            (Fin.consEquiv (fun _ => α)).toEmbedding := by
        ext v
        simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product,
          Equiv.coe_toEmbedding]
        constructor
        · intro hv
          refine ⟨(v 0, fun i => v i.succ), ⟨hv 0, fun i => hv i.succ⟩, ?_⟩
          ext j; refine Fin.cases ?_ ?_ j <;> simp
        · rintro ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩ i
          refine Fin.cases ?_ ?_ i
          · simpa using ha
          · intro j; simpa using hw j
      rw [hmap, Finset.sum_map, Finset.sum_product]
      simp only [Equiv.coe_toEmbedding, Fin.consEquiv_apply, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']
  have h1 : ∀ v : Fin m → α,
      Real.exp (t * ∑ i : Fin m, g (v i)) = ∏ i : Fin m, Real.exp (t * g (v i)) := by
    intro v; rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [h1]
  rw [hprod m]
  have h1 : ∑ a ∈ s, Real.exp (t * g a) ≤ (s.card : ℝ) * Real.exp (t ^ 2) := by
    have := centered_mgf_le s hs g hmean hbnd t
    rw [div_le_iff₀ hsc] at this
    linarith
  have hnn : 0 ≤ ∑ a ∈ s, Real.exp (t * g a) :=
    Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))
  have hpow := pow_le_pow_left₀ hnn h1 m
  rw [mul_pow, ← Real.exp_nat_mul] at hpow
  exact hpow

/-- Elementary `2q`-th moment Hoeffding bound on `m` independent centered `[-1, 1]` samples. -/
private lemma tuple_even_moment_le {α : Type*} [Fintype α] (s : Finset α) (hs : s.Nonempty)
    (g : α → ℝ) (hmean : ∑ a ∈ s, g a = 0) (hbnd : ∀ a ∈ s, |g a| ≤ 1)
    {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
      ((∑ i : Fin m, g (v i)) / (m : ℝ)) ^ (2 * q)) ≤
    ((s.card : ℝ) ^ m) * (2 * (12 * (q : ℝ) / (m : ℝ)) ^ q) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  let t : ℝ := Real.sqrt ((q : ℝ) / (m : ℝ))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hq_pos hm_pos)
  have ht_sq : t ^ 2 = (q : ℝ) / (m : ℝ) := Real.sq_sqrt (le_of_lt (div_pos hq_pos hm_pos))
  have hpt : ∀ x : ℝ, (t * x) ^ (2 * q) / ((2 * q).factorial : ℝ) ≤
      Real.exp (t * x) + Real.exp ((-t) * x) := by
    intro x
    have h1 := Real.pow_div_factorial_le_exp |t * x| (abs_nonneg _) (2 * q)
    have heven : |t * x| ^ (2 * q) = (t * x) ^ (2 * q) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [heven] at h1
    rcases le_total 0 (t * x) with hpos | hneg
    · rw [abs_of_nonneg hpos] at h1; linarith [Real.exp_pos ((-t) * x)]
    · rw [abs_of_nonpos hneg] at h1
      have : -(t * x) = (-t) * x := by ring
      rw [this] at h1
      linarith [Real.exp_pos (t * x)]
  have hsum_le : ∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
      (t * ∑ i : Fin m, g (v i)) ^ (2 * q) / ((2 * q).factorial : ℝ) ≤
      2 * ((s.card : ℝ) ^ m) * Real.exp (q : ℝ) := by
    calc ∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
          (t * ∑ i : Fin m, g (v i)) ^ (2 * q) / ((2 * q).factorial : ℝ)
        ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
            (Real.exp (t * ∑ i : Fin m, g (v i)) + Real.exp ((-t) * ∑ i : Fin m, g (v i))) :=
          Finset.sum_le_sum (fun v _ => hpt _)
      _ = (∑ v ∈ Fintype.piFinset (fun _ : Fin m => s), Real.exp (t * ∑ i : Fin m, g (v i))) +
          (∑ v ∈ Fintype.piFinset (fun _ : Fin m => s), Real.exp ((-t) * ∑ i : Fin m, g (v i))) :=
          Finset.sum_add_distrib
      _ ≤ ((s.card : ℝ) ^ m) * Real.exp ((m : ℝ) * t ^ 2) +
          ((s.card : ℝ) ^ m) * Real.exp ((m : ℝ) * (-t) ^ 2) :=
          add_le_add (tuple_mgf_le s hs g hmean hbnd m t) (tuple_mgf_le s hs g hmean hbnd m (-t))
      _ = 2 * ((s.card : ℝ) ^ m) * Real.exp (q : ℝ) := by
          have hmt : (m : ℝ) * t ^ 2 = (q : ℝ) := by rw [ht_sq]; field_simp
          rw [neg_sq, hmt]; ring
  have hfact : ((2 * q).factorial : ℝ) ≤ (2 * (q : ℝ)) ^ (2 * q) := by
    have hnat : (2 * q).factorial ≤ (2 * q) ^ (2 * q) := Nat.factorial_le_pow (2 * q)
    exact_mod_cast hnat
  have heq_lhs : ∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
      ((∑ i : Fin m, g (v i)) / (m : ℝ)) ^ (2 * q) =
      (((2 * q).factorial : ℝ) / ((m : ℝ) ^ (2 * q) * t ^ (2 * q))) *
        ∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
          (t * ∑ i : Fin m, g (v i)) ^ (2 * q) / ((2 * q).factorial : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have hfp : (0 : ℝ) < (2 * q).factorial := by exact_mod_cast Nat.factorial_pos (2 * q)
    rw [div_pow, mul_pow]
    field_simp
  have hmt_pow : (m : ℝ) ^ (2 * q) * t ^ (2 * q) = ((m : ℝ) * (q : ℝ)) ^ q := by
    rw [pow_mul, pow_mul, ← mul_pow, ht_sq]
    congr 1; field_simp
  have hexp_le : Real.exp (q : ℝ) ≤ 3 ^ q := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by rw [← Real.exp_nat_mul]; simp
    rw [h2]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1 q
  rw [heq_lhs, hmt_pow]
  have hden_pos : 0 < ((m : ℝ) * (q : ℝ)) ^ q := by positivity
  have hfac_nn : 0 ≤ ((2 * q).factorial : ℝ) / ((m : ℝ) * (q : ℝ)) ^ q := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsum_le hfac_nn
  have h2 : (((2 * q).factorial : ℝ) / ((m : ℝ) * (q : ℝ)) ^ q) *
      (2 * ((s.card : ℝ) ^ m) * Real.exp (q : ℝ)) ≤
      ((s.card : ℝ) ^ m) * (2 * (12 * (q : ℝ) / (m : ℝ)) ^ q) := by
    have hnum : ((2 * q).factorial : ℝ) * Real.exp (q : ℝ) ≤
        (2 * (q : ℝ)) ^ (2 * q) * 3 ^ q :=
      mul_le_mul hfact hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
    have hsimp : (2 * (q : ℝ)) ^ (2 * q) * 3 ^ q / ((m : ℝ) * (q : ℝ)) ^ q =
        (12 * (q : ℝ) / (m : ℝ)) ^ q := by
      rw [pow_mul, ← mul_pow, ← div_pow]
      congr 1; field_simp; ring
    have hsc_nn : 0 ≤ (s.card : ℝ) ^ m := by positivity
    calc (((2 * q).factorial : ℝ) / ((m : ℝ) * (q : ℝ)) ^ q) *
          (2 * ((s.card : ℝ) ^ m) * Real.exp (q : ℝ))
        = (s.card : ℝ) ^ m * (2 * (((2 * q).factorial : ℝ) * Real.exp (q : ℝ) /
            ((m : ℝ) * (q : ℝ)) ^ q)) := by ring
      _ ≤ (s.card : ℝ) ^ m * (2 * ((2 * (q : ℝ)) ^ (2 * q) * 3 ^ q /
            ((m : ℝ) * (q : ℝ)) ^ q)) := by
          apply mul_le_mul_of_nonneg_left _ hsc_nn
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
      _ = ((s.card : ℝ) ^ m) * (2 * (12 * (q : ℝ) / (m : ℝ)) ^ q) := by rw [hsimp]
  linarith

/-! ## Section 2: Finite Abelian Group `ZMod M` Convolutions and DFT -/

/-- Normalized average over `ZMod M`. -/
private noncomputable def avg {M : ℕ} [NeZero M] (f : ZMod M → ℝ) : ℝ :=
  (∑ x : ZMod M, f x) / (M : ℝ)

/-- Normalized inner product over `ZMod M`. -/
private noncomputable def iprod {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) : ℝ :=
  avg (fun x => f x * g x)

/-- Convolution `(f ∗ g)(x) = E_y f(y) g(x - y)`. -/
private noncomputable def conv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  avg (fun y => f y * g (x - y))

/-- Difference convolution `(f ◦ g)(x) = E_y f(x + y) g(y)`. -/
private noncomputable def dconv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  avg (fun y => f (x + y) * g y)

/-- Indicator function `1_A` on `ZMod M`. -/
private noncomputable def indSet {M : ℕ} (A : Finset (ZMod M)) (x : ZMod M) : ℝ :=
  if x ∈ A then 1 else 0

/-- Normalized indicator `μ_A = (M / |A|) * 1_A` on `ZMod M`. -/
private noncomputable def muSet {M : ℕ} (A : Finset (ZMod M)) (x : ZMod M) : ℝ :=
  if x ∈ A then (M : ℝ) / (A.card : ℝ) else 0

/-- Positive integer `k`-fold convolution `f ∗ ... ∗ f` (`k + 1` copies). -/
private noncomputable def convPowSucc {M : ℕ} [NeZero M] (f : ZMod M → ℝ) : ℕ → (ZMod M → ℝ)
  | 0 => f
  | k + 1 => conv f (convPowSucc f k)

private lemma avg_const {M : ℕ} [NeZero M] (c : ℝ) : avg (fun _ : ZMod M => c) = c := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  simp [avg, ZMod.card, hM]

private lemma avg_add {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]

private lemma avg_sub {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

private lemma avg_mul_left {M : ℕ} [NeZero M] (c : ℝ) (f : ZMod M → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

private lemma avg_nonneg {M : ℕ} [NeZero M] {f : ZMod M → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (Nat.cast_nonneg M)

private lemma avg_mono {M : ℕ} [NeZero M] {f g : ZMod M → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg M)

private lemma avg_translate {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (t : ZMod M) :
    avg (fun x => f (x + t)) = avg f := by
  unfold avg; congr 1
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

private lemma avg_neg {M : ℕ} [NeZero M] (f : ZMod M → ℝ) :
    avg (fun x => f (-x)) = avg f := by
  unfold avg; congr 1
  exact Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ (fun _ => rfl)

private lemma avg_sub_left {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (t : ZMod M) :
    avg (fun x => f (t - x)) = avg f := by
  have h1 : (fun x => f (t - x)) = (fun x => f ((-x) + t)) := by ext x; ring_nf
  rw [h1, avg_neg (fun y => f (y + t)), avg_translate]

private lemma avg_muSet {M : ℕ} [NeZero M] {A : Finset (ZMod M)} (hA : A.Nonempty) :
    avg (muSet A) = 1 := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hAc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hA.card_pos)
  unfold avg muSet
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

private lemma avg_indSet {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    avg (indSet A) = (A.card : ℝ) / (M : ℝ) := by
  unfold avg indSet
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma conv_comm {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    conv f g = conv g f := by
  ext x; unfold conv
  have h1 := avg_sub_left (fun y => f y * g (x - y)) x
  simpa [sub_sub_cancel, mul_comm] using h1.symm

private lemma conv_assoc {M : ℕ} [NeZero M] (f g h : ZMod M → ℝ) :
    conv (conv f g) h = conv f (conv g h) := by
  ext x
  simp only [conv, avg, mul_div_assoc, sum_div_eq, div_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
  intro z
  simp only [Equiv.subRight_apply]
  have hx : x - y - (z - y) = x - z := by ring
  rw [hx]; ring

private lemma iprod_conv_eq_dconv {M : ℕ} [NeZero M] (f g h : ZMod M → ℝ) :
    iprod f (conv g h) = iprod (dconv f h) g := by
  simp only [iprod, conv, dconv, avg, mul_div_assoc, sum_div_eq, div_div,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
  intro x
  simp only [Equiv.subRight_apply]
  have hx : y + (x - y) = x := add_sub_cancel y x
  rw [hx]; ring

private lemma avg_conv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    avg (conv f g) = avg f * avg g := by
  have h1 : avg (conv f g) = iprod (fun _ => 1) (conv f g) := by simp [iprod]
  rw [h1, iprod_conv_eq_dconv]
  have h2 : dconv (fun _ => 1) g = fun _ => avg g := by ext x; simp [dconv]
  rw [h2]
  have h3 : iprod (fun _ => avg g) f = avg (fun x => avg g * f x) := rfl
  rw [h3, avg_mul_left, mul_comm]

private lemma dconv_eq_conv_neg {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    dconv f g = conv f (fun y => g (-y)) := by
  ext x; unfold dconv conv
  have h1 := avg_translate (fun y => f y * g (-(x - y))) x
  simpa [add_comm, sub_add_cancel_left, neg_neg] using h1

private lemma avg_dconv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    avg (dconv f g) = avg f * avg g := by
  rw [dconv_eq_conv_neg, avg_conv, avg_neg]

private lemma conv_nonneg {M : ℕ} [NeZero M] {f g : ZMod M → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ZMod M) : 0 ≤ conv f g x :=
  avg_nonneg (fun y => mul_nonneg (hf y) (hg (x - y)))

private lemma dconv_nonneg {M : ℕ} [NeZero M] {f g : ZMod M → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ZMod M) : 0 ≤ dconv f g x :=
  avg_nonneg (fun y => mul_nonneg (hf (x + y)) (hg y))

/-- Additive character `χ_r(x) = exp(2π i r x / M)` on `ZMod M`. -/
private noncomputable def zchar {M : ℕ} [NeZero M] (r x : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((r * x).val : ℕ) : ℂ) / (M : ℂ))

private lemma zchar_eq_val {M : ℕ} [NeZero M] (r x : ZMod M) :
    zchar r x = Complex.exp (2 * Real.pi * Complex.I * ((r.val * x.val : ℕ) : ℂ) / (M : ℂ)) := by
  unfold zchar
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmod : (r * x).val = (r.val * x.val) % M := ZMod.val_mul r x
  have hdiv : r.val * x.val = (r.val * x.val) % M + M * ((r.val * x.val) / M) := by
    have := Nat.mod_add_div (r.val * x.val) M; omega
  have hcast : ((r.val * x.val : ℕ) : ℂ) =
      (((r * x).val : ℕ) : ℂ) + (M : ℂ) * (((r.val * x.val) / M : ℕ) : ℂ) := by
    rw [hmod]; exact_mod_cast hdiv
  rw [hcast]
  have hsplit : 2 * Real.pi * Complex.I *
      ((((r * x).val : ℕ) : ℂ) + (M : ℂ) * (((r.val * x.val) / M : ℕ) : ℂ)) / (M : ℂ) =
      2 * Real.pi * Complex.I * (((r * x).val : ℕ) : ℂ) / (M : ℂ) +
      (((r.val * x.val) / M : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma zchar_zero_right {M : ℕ} [NeZero M] (r : ZMod M) : zchar r 0 = 1 := by
  simp [zchar]

private lemma zchar_zero_left {M : ℕ} [NeZero M] (x : ZMod M) : zchar 0 x = 1 := by
  simp [zchar]

private lemma zchar_add_right {M : ℕ} [NeZero M] (r x y : ZMod M) :
    zchar r (x + y) = zchar r x * zchar r y := by
  rw [zchar_eq_val r (x + y), zchar_eq_val r x, zchar_eq_val r y, ← Complex.exp_add]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hmod : (x + y).val = (x.val + y.val) % M := ZMod.val_add x y
  have hdiv : x.val + y.val = (x.val + y.val) % M + M * ((x.val + y.val) / M) := by
    have := Nat.mod_add_div (x.val + y.val) M; omega
  have hmul : r.val * (x.val + y.val) =
      r.val * (x + y).val + M * (r.val * ((x.val + y.val) / M)) := by
    rw [hmod]; nlinarith
  have hcast : ((r.val * x.val : ℕ) : ℂ) + ((r.val * y.val : ℕ) : ℂ) =
      ((r.val * (x + y).val : ℕ) : ℂ) + (M : ℂ) * ((r.val * ((x.val + y.val) / M) : ℕ) : ℂ) := by
    have : r.val * x.val + r.val * y.val = r.val * (x.val + y.val) := by ring
    rw [← Nat.cast_add, this]; exact_mod_cast hmul
  have hexp : 2 * Real.pi * Complex.I * ((r.val * x.val : ℕ) : ℂ) / (M : ℂ) +
      2 * Real.pi * Complex.I * ((r.val * y.val : ℕ) : ℂ) / (M : ℂ) =
      2 * Real.pi * Complex.I * ((r.val * (x + y).val : ℕ) : ℂ) / (M : ℂ) +
      ((r.val * ((x.val + y.val) / M) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have : 2 * Real.pi * Complex.I * ((r.val * x.val : ℕ) : ℂ) / (M : ℂ) +
        2 * Real.pi * Complex.I * ((r.val * y.val : ℕ) : ℂ) / (M : ℂ) =
        2 * Real.pi * Complex.I * (((r.val * x.val : ℕ) : ℂ) + ((r.val * y.val : ℕ) : ℂ)) /
          (M : ℂ) := by ring
    rw [this, hcast]; field_simp
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma zchar_comm {M : ℕ} [NeZero M] (r x : ZMod M) : zchar r x = zchar x r := by
  simp [zchar, mul_comm]

private lemma zchar_add_left {M : ℕ} [NeZero M] (r s x : ZMod M) :
    zchar (r + s) x = zchar r x * zchar s x := by
  rw [zchar_comm, zchar_add_right, zchar_comm x r, zchar_comm x s]

private lemma norm_zchar {M : ℕ} [NeZero M] (r x : ZMod M) : ‖zchar r x‖ = 1 := by
  unfold zchar
  have harg : 2 * Real.pi * Complex.I * (((r * x).val : ℕ) : ℂ) / (M : ℂ) =
      ((2 * Real.pi * (((r * x).val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma zchar_neg_right {M : ℕ} [NeZero M] (r x : ZMod M) :
    zchar r (-x) = star (zchar r x) := by
  have h1 : zchar r (-x) * zchar r x = 1 := by
    rw [← zchar_add_right, neg_add_cancel, zchar_zero_right]
  have h2 : star (zchar r x) * zchar r x = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_zchar]; simp
  have hne : zchar r x ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

private lemma zchar_sub_right {M : ℕ} [NeZero M] (r x y : ZMod M) :
    zchar r (x - y) = zchar r x * star (zchar r y) := by
  rw [sub_eq_add_neg, zchar_add_right, zchar_neg_right]

private lemma sum_zchar {M : ℕ} [NeZero M] (r : ZMod M) :
    ∑ x : ZMod M, zchar r x = if r = 0 then (M : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr; simp [zchar_zero_left, ZMod.card]
  · simp only [hr, ↓reduceIte]
    have hshift : zchar r 1 * ∑ x : ZMod M, zchar r x = ∑ x : ZMod M, zchar r x := by
      rw [Finset.mul_sum]
      have : ∀ x : ZMod M, zchar r 1 * zchar r x = zchar r (x + 1) := fun x => by
        rw [zchar_add_right, mul_comm]
      simp_rw [this]
      exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
    have hne1 : zchar r 1 ≠ 1 := by
      unfold zchar
      rw [mul_one]
      have harg : 2 * Real.pi * Complex.I * ((r.val : ℕ) : ℂ) / (M : ℂ) =
          ((2 * Real.pi * (r.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨k, hk⟩
      have hre := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at hre
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
      have hr_pos : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr ((ZMod.val_eq_zero r).mp h))
      have hr_lt : r.val < M := ZMod.val_lt r
      have hk_eq : (r.val : ℝ) / (M : ℝ) = (k : ℝ) := by
        have h1 : 2 * Real.pi * ((r.val : ℝ) / (M : ℝ)) = 2 * Real.pi * (k : ℝ) := by
          rw [← mul_div_assoc]; linarith
        exact mul_left_cancel₀ (by positivity) h1
      have h0 : (0 : ℝ) < (k : ℝ) := by rw [← hk_eq]; positivity
      have h1 : (k : ℝ) < 1 := by
        rw [← hk_eq, div_lt_one hM]; exact_mod_cast hr_lt
      have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
      have hk1 : k < (1 : ℤ) := by exact_mod_cast h1
      omega
    have hmul : (zchar r 1 - 1) * ∑ x : ZMod M, zchar r x = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)

/-- Discrete Fourier transform `f^(r) = E_x f(x) χ_r(x)`. -/
private noncomputable def dft {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (r : ZMod M) : ℂ :=
  (∑ x : ZMod M, (f x : ℂ) * zchar r x) / (M : ℂ)

private lemma fourier_inversion {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (x : ZMod M) :
    (f x : ℂ) = ∑ r : ZMod M, dft f r * zchar r (-x) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  unfold dft
  simp_rw [div_mul_eq_mul_div, ← sum_div_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : ZMod M,
      ∑ r : ZMod M, (f y : ℂ) * zchar r y * zchar r (-x) =
        if y = x then (M : ℂ) * (f y : ℂ) else 0 := by
    intro y
    have : ∀ r : ZMod M, (f y : ℂ) * zchar r y * zchar r (-x) =
        (f y : ℂ) * zchar (y - x) r := fun r => by
      rw [mul_assoc, ← zchar_add_right, ← sub_eq_add_neg, zchar_comm]
    simp_rw [this, ← Finset.mul_sum, sum_zchar]
    by_cases hyx : y = x
    · subst hyx; simp [mul_comm]
    · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
      simp [hyx, hne]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_div_cancel_left₀ _ hM]

private lemma dft_conv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) (r : ZMod M) :
    dft (conv f g) r = dft f r * dft g r := by
  unfold dft conv avg
  simp_rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    div_mul_eq_mul_div, ← sum_div_eq, div_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : ZMod M,
      ∑ x : ZMod M, (f y : ℂ) * (g (x - y) : ℂ) * zchar r x =
        ((f y : ℂ) * zchar r y) * ∑ u : ZMod M, (g u : ℂ) * zchar r u := by
    intro y
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
    intro x
    simp only [Equiv.subRight_apply]
    have hx : x = (x - y) + y := (sub_add_cancel x y).symm
    conv_lhs => arg 2; rw [hx]
    rw [zchar_add_right]; ring
  simp_rw [hinner, ← Finset.sum_mul]
  ring

private lemma dft_dconv {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) (r : ZMod M) :
    dft (dconv f g) r = dft f r * star (dft g r) := by
  rw [dconv_eq_conv_neg, dft_conv]
  congr 1
  unfold dft
  rw [Complex.star_def, map_div₀, map_sum, Complex.conj_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod M)) _ _ ?_
  intro y
  simp only [Equiv.neg_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def,
    ← zchar_neg_right, neg_neg]

private lemma dft_dconv_self {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (r : ZMod M) :
    dft (dconv f f) r = ((‖dft f r‖ ^ 2 : ℝ) : ℂ) := by
  rw [dft_dconv, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma dft_translate {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (t r : ZMod M) :
    dft (fun x => f (x + t)) r = dft f r * zchar r (-t) := by
  unfold dft
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  refine congrArg (· / (M : ℂ)) ?_
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
  intro x
  change (f (x + t) : ℂ) * zchar r x = (f (x + t) : ℂ) * zchar r (x + t) * zchar r (-t)
  have : zchar r (x + t) * zchar r (-t) = zchar r x := by
    rw [← zchar_add_right, add_neg_cancel_right]
  rw [mul_assoc, this]

private lemma iprod_eq_sum_dft {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    (iprod f g : ℂ) = ∑ r : ZMod M, dft f r * star (dft g r) := by
  have h1 : iprod f g = dconv f g 0 := by unfold iprod dconv; simp only [zero_add]
  rw [h1, fourier_inversion (dconv f g) 0]
  simp only [dft_dconv, neg_zero, zchar_zero_right, mul_one]

private lemma parseval {M : ℕ} [NeZero M] (f : ZMod M → ℝ) :
    avg (fun x => (f x) ^ 2) = ∑ r : ZMod M, ‖dft f r‖ ^ 2 := by
  have h1 : avg (fun x => (f x) ^ 2) = iprod f f := by
    simp [iprod, sq]
  have h2 := congrArg Complex.re (iprod_eq_sum_dft f f)
  simp only [Complex.ofReal_re, Complex.re_sum] at h2
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro r _
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_dft_le_avg_abs {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (r : ZMod M) :
    ‖dft f r‖ ≤ avg (fun x => |f x|) := by
  unfold dft avg
  rw [norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  calc ‖∑ x : ZMod M, (f x : ℂ) * zchar r x‖
      ≤ ∑ x : ZMod M, ‖(f x : ℂ) * zchar r x‖ := norm_sum_le _ _
    _ = ∑ x : ZMod M, |f x| := by
        apply Finset.sum_congr rfl; intro x _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_zchar, mul_one]

/-- Spectrally nonnegative predicate: `dft f r` is real and nonnegative for all `r`. -/
private def SpecNonneg {M : ℕ} [NeZero M] (f : ZMod M → ℝ) : Prop :=
  ∀ r : ZMod M, (dft f r).im = 0 ∧ 0 ≤ (dft f r).re

private lemma specNonneg_dconv_self {M : ℕ} [NeZero M] (f : ZMod M → ℝ) :
    SpecNonneg (dconv f f) := by
  intro r
  rw [dft_dconv_self, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

private lemma specNonneg_conv {M : ℕ} [NeZero M] {f g : ZMod M → ℝ}
    (hf : SpecNonneg f) (hg : SpecNonneg g) : SpecNonneg (conv f g) := by
  intro r
  rw [dft_conv]
  have hf' := hf r
  have hg' := hg r
  constructor
  · simp [Complex.mul_im, hf'.1, hg'.1]
  · simp [Complex.mul_re, hf'.1, hg'.1]
    exact mul_nonneg hf'.2 hg'.2

/-- Fourier proof of `⟨ν, f^k⟩ ≥ 0` when both `ν` and `f` are spectrally nonnegative. -/
private lemma iprod_pow_nonneg_of_specNonneg {M : ℕ} [NeZero M] {ν f : ZMod M → ℝ}
    (hν : SpecNonneg ν) (hf : SpecNonneg f) (k : ℕ) :
    0 ≤ iprod ν (fun x => (f x) ^ k) := by
  have hdft_pow : ∀ m : ℕ, SpecNonneg (fun x => (f x) ^ m) := by
    intro m
    induction m with
    | zero =>
      intro r
      have : (fun _ : ZMod M => (1 : ℝ)) = fun _ => (1 : ℝ) := rfl
      simp only [pow_zero, dft, Complex.ofReal_one, one_mul, sum_zchar]
      split_ifs with hr
      · have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
        rw [div_self hM]; simp
      · simp
    | succ m ih =>
      intro r
      have hmul : dft (fun x => (f x) ^ (m + 1)) r =
          ∑ s : ZMod M, dft f s * dft (fun x => (f x) ^ m) (r - s) := by
        have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
        unfold dft
        have hstep : ∀ x : ZMod M,
            (((f x) ^ (m + 1) : ℝ) : ℂ) * zchar r x =
              ((f x : ℂ) * (((f x) ^ m : ℝ) : ℂ)) * zchar r x := by
          intro x; push_cast; ring
        simp_rw [hstep]
        have hinv : ∀ x : ZMod M, (f x : ℂ) = ∑ s : ZMod M, dft f s * zchar s (-x) :=
          fun x => fourier_inversion f x
        conv_lhs =>
          arg 1; arg 2; ext x
          rw [hinv x]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, sum_div_eq]
        apply Finset.sum_congr rfl
        intro s _
        have : ∀ x : ZMod M, dft f s * zchar s (-x) * (((f x) ^ m : ℝ) : ℂ) * zchar r x =
            dft f s * ((((f x) ^ m : ℝ) : ℂ) * zchar (r - s) x) := by
          intro x
          have hch : zchar s (-x) * zchar r x = zchar (r - s) x := by
            have hneg : zchar s (-x) = zchar (-s) x := by
              rw [zchar_neg_right, zchar_comm s x, ← zchar_neg_right, zchar_comm]
            rw [hneg, mul_comm, ← zchar_add_left, ← sub_eq_add_neg]
          linear_combination (((f x) ^ m : ℝ) : ℂ) * dft f s * hch
        simp_rw [this, ← Finset.mul_sum, mul_div_assoc]
        rfl
      rw [hmul, Complex.im_sum, Complex.re_sum]
      constructor
      · apply Finset.sum_eq_zero; intro s _
        simp [Complex.mul_im, (hf s).1, (ih (r - s)).1]
      · apply Finset.sum_nonneg; intro s _
        simp [Complex.mul_re, (hf s).1, (ih (r - s)).1]
        exact mul_nonneg (hf s).2 (ih (r - s)).2
  have h := congrArg Complex.re (iprod_eq_sum_dft ν (fun x => (f x) ^ k))
  simp only [Complex.ofReal_re, Complex.re_sum] at h
  rw [h]
  apply Finset.sum_nonneg
  intro r _
  have h1 := hν r
  have h2 := hdft_pow k r
  simp [Complex.mul_re, h1.1, h2.1]
  exact mul_nonneg h1.2 h2.2

/-- Proposition 19 core: `E_x ν(x - t) (f ∗ f)(x)^p ≤ E_x ν(x) (f ◦ f)(x)^p`
for spectrally nonnegative `ν`. -/
private lemma iprod_conv_pow_le_dconv_pow {M : ℕ} [NeZero M] {ν f : ZMod M → ℝ}
    (hν : SpecNonneg ν) (t : ZMod M) (p : ℕ) :
    iprod (fun x => ν (x - t)) (fun x => (conv f f x) ^ p) ≤
      iprod ν (fun x => (dconv f f x) ^ p) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hexp_pow : ∀ (h : ZMod M → ℝ) (k : ℕ) (r : ZMod M),
      dft (fun x => (h x) ^ k) r =
        ∑ s : Fin k → ZMod M, if (∑ i : Fin k, s i) = r then ∏ i : Fin k, dft h (s i) else 0 := by
    intro h k
    induction k with
    | zero =>
      intro r
      rw [Fintype.sum_unique]
      simp only [pow_zero, dft, Complex.ofReal_one, one_mul, sum_zchar, Finset.univ_eq_empty,
        Finset.sum_empty, Finset.prod_empty]
      by_cases hr : r = 0
      · subst hr; simp
      · have hr' : (0 : ZMod M) ≠ r := fun h => hr h.symm
        simp [hr, hr']
    | succ k ih =>
      intro r
      have hmul : dft (fun x => (h x) ^ (k + 1)) r =
          ∑ a : ZMod M, dft h a * dft (fun x => (h x) ^ k) (r - a) := by
        unfold dft
        have hstep : ∀ x : ZMod M,
            (((h x) ^ (k + 1) : ℝ) : ℂ) * zchar r x =
              ((h x : ℂ) * (((h x) ^ k : ℝ) : ℂ)) * zchar r x := by
          intro x; push_cast; ring
        simp_rw [hstep]
        conv_lhs =>
          arg 1; arg 2; ext x
          rw [fourier_inversion h x]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, sum_div_eq]
        apply Finset.sum_congr rfl
        intro a _
        have : ∀ x : ZMod M, dft h a * zchar a (-x) * (((h x) ^ k : ℝ) : ℂ) * zchar r x =
            dft h a * ((((h x) ^ k : ℝ) : ℂ) * zchar (r - a) x) := by
          intro x
          have hch : zchar a (-x) * zchar r x = zchar (r - a) x := by
            have hneg : zchar a (-x) = zchar (-a) x := by
              rw [zchar_neg_right, zchar_comm a x, ← zchar_neg_right, zchar_comm]
            rw [hneg, mul_comm, ← zchar_add_left, ← sub_eq_add_neg]
          linear_combination (((h x) ^ k : ℝ) : ℂ) * dft h a * hch
        simp_rw [this, ← Finset.mul_sum, mul_div_assoc]
        rfl
      rw [hmul]
      simp_rw [ih, Finset.mul_sum, mul_ite, mul_zero]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ => ZMod M)) _ _ ?_
      intro p_ab
      rcases p_ab with ⟨a, s⟩
      simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
      have hiff : (∑ i : Fin k, s i = r - a) ↔ (a + ∑ i : Fin k, s i = r) := by
        constructor <;> intro h <;> linear_combination h
      simp [hiff]
  have hstar_ite : ∀ (h : ZMod M → ℝ) (s : Fin p → ZMod M) (r : ZMod M),
      star (if (∑ i, s i) = r then ∏ i, dft h (s i) else 0) =
        if (∑ i, s i) = r then ∏ i, star (dft h (s i)) else 0 := by
    intro h s r; split_ifs <;> simp
  have hL : (iprod (fun x => ν (x - t)) (fun x => (conv f f x) ^ p) : ℂ) =
      ∑ s : Fin p → ZMod M,
        dft ν (∑ i, s i) * zchar (∑ i, s i) t * ∏ i : Fin p, star (dft (conv f f) (s i)) := by
    rw [iprod_eq_sum_dft]
    have htr : ∀ r, dft (fun x => ν (x - t)) r = dft ν r * zchar r t := fun r => by
      have : (fun x => ν (x - t)) = (fun x => ν (x + (-t))) := by ext x; rw [sub_eq_add_neg]
      rw [this, dft_translate, neg_neg]
    simp_rw [htr, hexp_pow (conv f f) p, star_sum, hstar_ite, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single (∑ i, s i)]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (iprod ν (fun x => (dconv f f x) ^ p) : ℂ) =
      ∑ s : Fin p → ZMod M,
        dft ν (∑ i, s i) * ∏ i : Fin p, star (dft (dconv f f) (s i)) := by
    rw [iprod_eq_sum_dft]
    simp_rw [hexp_pow (dconv f f) p, star_sum, hstar_ite, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single (∑ i, s i)]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLre := congrArg Complex.re hL
  have hRre := congrArg Complex.re hR
  simp only [Complex.ofReal_re, Complex.re_sum] at hLre hRre
  rw [hLre, hRre]
  apply Finset.sum_le_sum
  intro s _
  have hν_s := hν (∑ i, s i)
  have hterm_R : (dft ν (∑ i, s i) * ∏ i : Fin p, star (dft (dconv f f) (s i))).re =
      (dft ν (∑ i, s i)).re * ∏ i : Fin p, ‖dft f (s i)‖ ^ 2 := by
    have hprod : (∏ i : Fin p, star (dft (dconv f f) (s i))) =
        ((∏ i : Fin p, ‖dft f (s i)‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [dft_dconv_self, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_prod]
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hterm_R]
  have hnorm_L : ‖dft ν (∑ i, s i) * zchar (∑ i, s i) t *
      ∏ i : Fin p, star (dft (conv f f) (s i))‖ =
      (dft ν (∑ i, s i)).re * ∏ i : Fin p, ‖dft f (s i)‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_zchar, mul_one, norm_prod]
    have hnorm_ν : ‖dft ν (∑ i, s i)‖ = (dft ν (∑ i, s i)).re := by
      have hreal : dft ν (∑ i, s i) = ((dft ν (∑ i, s i)).re : ℂ) :=
        Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im, hν_s.1])
      conv_lhs => rw [hreal]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hν_s.2]
    rw [hnorm_ν]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [Complex.star_def, Complex.norm_conj, dft_conv, norm_mul, sq]
  exact le_trans (Complex.re_le_norm _) (le_of_eq hnorm_L)

/-! ## Section 3: Bernoulli Moments, Unbalancing (Lemma 7), and Sifting / DRC (Lemmas 8, 10) -/

/-- For `|t| ≤ 1`, `exp t - 1 - t ≤ t^2`. -/
private lemma exp_sub_one_sub_le_sq {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t - 1 - t ≤ t ^ 2 := by
  have hb := Real.exp_bound ht (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  rw [abs_le] at hb
  norm_num at hb
  have htsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have h1 : t ^ 3 ≤ t ^ 2 := by
    have hle : t ≤ 1 := (abs_le.mp ht).2
    nlinarith [sq_nonneg t]
  have h2 : |t| ^ 4 ≤ t ^ 2 := by
    have hle : |t| ^ 2 ≤ 1 := by rw [htsq]; nlinarith [abs_le.mp ht]
    have h4 : |t| ^ 4 = |t| ^ 2 * |t| ^ 2 := by ring
    rw [h4, htsq]; nlinarith [sq_nonneg t]
  linarith [hb.2]

/-- For `q ≥ 1`, `x^(2q) / (2q)! ≤ exp x + exp (-x) - 2`. -/
private lemma pow_even_div_fact_le_exp_add_exp_sub_two (x : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    x ^ (2 * q) / ((2 * q).factorial : ℝ) ≤ Real.exp x + Real.exp (-x) - 2 := by
  have h1 : ∀ u : ℝ, 0 ≤ u →
      u ^ (2 * q) / ((2 * q).factorial : ℝ) ≤ Real.exp u + Real.exp (-u) - 2 := by
    intro u hu
    have hsum := Real.sum_le_exp_of_nonneg hu (2 * q + 1)
    have hsub : ({0, 1, 2 * q} : Finset ℕ) ⊆ Finset.range (2 * q + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => u ^ k / (k.factorial : ℝ))
      hsub (fun k _ _ => div_nonneg (pow_nonneg hu k) (Nat.cast_nonneg _))
    have h01 : (0 : ℕ) ∉ ({1, 2 * q} : Finset ℕ) := by simp; omega
    have h12 : (1 : ℕ) ∉ ({2 * q} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton] at hle
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_one] at hle
    have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    linarith
  by_cases hx : 0 ≤ x
  · exact h1 x hx
  · push Not at hx
    have h2 := h1 (-x) (by linarith)
    have hp : (-x) ^ (2 * q) = x ^ (2 * q) := by
      rw [pow_mul, pow_mul, neg_sq]
    rw [hp, neg_neg, add_comm (Real.exp (-x))] at h2
    exact h2

/-- Variance-sensitive `2q`-th moment bound for `m` i.i.d. `{0, 1}` samples with mean `μ`. -/
private lemma bernoulli_even_moment_le {α : Type*} [Fintype α] (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (hf01 : ∀ a ∈ s, f a = 0 ∨ f a = 1) {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
      ((∑ i : Fin m, (f (v i) - (∑ a ∈ s, f a) / (s.card : ℝ))) / (m : ℝ)) ^ (2 * q)) /
      ((s.card : ℝ) ^ m) ≤
    2 * (12 * (q : ℝ) ^ 2 / (m : ℝ)) ^ q * ((∑ a ∈ s, f a) / (s.card : ℝ)) := by
  set μ : ℝ := (∑ a ∈ s, f a) / (s.card : ℝ)
  have hsc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hμ_nn : 0 ≤ μ := by
    apply div_nonneg _ (le_of_lt hsc)
    apply Finset.sum_nonneg; intro a ha
    rcases hf01 a ha with h | h <;> linarith
  have hμ_le1 : μ ≤ 1 := by
    rw [div_le_one hsc]
    calc ∑ a ∈ s, f a ≤ ∑ _a ∈ s, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro a ha; rcases hf01 a ha with h | h <;> linarith
      _ = (s.card : ℝ) := by simp
  have hmgf_one : ∀ lam : ℝ, |lam| ≤ 1 →
      (∑ a ∈ s, Real.exp (lam * (f a - μ))) / (s.card : ℝ) ≤ Real.exp (μ * lam ^ 2) := by
    intro lam hlam
    have hpt : ∀ a ∈ s, Real.exp (lam * (f a - μ)) =
        Real.exp (-lam * μ) * (1 + f a * (Real.exp lam - 1)) := by
      intro a ha
      rcases hf01 a ha with h | h
      · rw [h]; ring_nf
      · rw [h, one_mul, add_sub_cancel, ← Real.exp_add]; congr 1; ring
    have hsum : ∑ a ∈ s, Real.exp (lam * (f a - μ)) =
        Real.exp (-lam * μ) * ((s.card : ℝ) + (∑ a ∈ s, f a) * (Real.exp lam - 1)) := by
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    rw [hsum, mul_div_assoc, add_div, div_self (ne_of_gt hsc), mul_div_right_comm]
    have h1 : 1 + μ * (Real.exp lam - 1) ≤ Real.exp (μ * (Real.exp lam - 1)) := by
      linarith [Real.add_one_le_exp (μ * (Real.exp lam - 1))]
    calc Real.exp (-lam * μ) * (1 + μ * (Real.exp lam - 1))
        ≤ Real.exp (-lam * μ) * Real.exp (μ * (Real.exp lam - 1)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (μ * (Real.exp lam - 1 - lam)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (μ * lam ^ 2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (exp_sub_one_sub_le_sq hlam) hμ_nn)
  have hmgf_m : ∀ lam : ℝ, |lam| ≤ 1 →
      (∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
        Real.exp (lam * ∑ i : Fin m, (f (v i) - μ))) / ((s.card : ℝ) ^ m) ≤
      Real.exp ((m : ℝ) * μ * lam ^ 2) := by
    intro lam hlam
    have hprod : ∀ k : ℕ, ∑ v ∈ Fintype.piFinset (fun _ : Fin k => s),
        ∏ i : Fin k, Real.exp (lam * (f (v i) - μ)) =
        (∑ a ∈ s, Real.exp (lam * (f a - μ))) ^ k := by
      intro k
      induction k with
      | zero =>
        have hpi : Fintype.piFinset (fun _ : Fin 0 => s) = Finset.univ := by ext v; simp
        rw [hpi, Fintype.sum_unique, pow_zero, Finset.univ_eq_empty, Finset.prod_empty]
      | succ k ih =>
        have hmap : Fintype.piFinset (fun _ : Fin (k + 1) => s) =
            (s ×ˢ Fintype.piFinset (fun _ : Fin k => s)).map
              (Fin.consEquiv (fun _ => α)).toEmbedding := by
          ext v
          simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product,
            Equiv.coe_toEmbedding]
          constructor
          · intro hv
            refine ⟨(v 0, fun i => v i.succ), ⟨hv 0, fun i => hv i.succ⟩, ?_⟩
            ext j; refine Fin.cases ?_ ?_ j <;> simp
          · rintro ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩ i
            refine Fin.cases ?_ ?_ i
            · simpa using ha
            · intro j; simpa using hw j
        rw [hmap, Finset.sum_map, Finset.sum_product]
        simp only [Equiv.coe_toEmbedding, Fin.consEquiv_apply, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih, ← Finset.sum_mul, pow_succ']
    have h1 : ∀ v : Fin m → α, Real.exp (lam * ∑ i : Fin m, (f (v i) - μ)) =
        ∏ i : Fin m, Real.exp (lam * (f (v i) - μ)) := fun v => by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [h1]
    rw [hprod m, ← div_pow]
    have hnn : 0 ≤ (∑ a ∈ s, Real.exp (lam * (f a - μ))) / (s.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _))) (le_of_lt hsc)
    calc ((∑ a ∈ s, Real.exp (lam * (f a - μ))) / (s.card : ℝ)) ^ m
        ≤ (Real.exp (μ * lam ^ 2)) ^ m := pow_le_pow_left₀ hnn (hmgf_one lam hlam) m
      _ = Real.exp ((m : ℝ) * μ * lam ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hpi_card : ((Fintype.piFinset (fun _ : Fin m => s)).card : ℝ) = (s.card : ℝ) ^ m := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have hmom : ∀ lam : ℝ, |lam| ≤ 1 →
      (lam ^ (2 * q) / ((2 * q).factorial : ℝ)) *
        ((∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
          (∑ i : Fin m, (f (v i) - μ)) ^ (2 * q)) / ((s.card : ℝ) ^ m)) ≤
      2 * (Real.exp ((m : ℝ) * μ * lam ^ 2) - 1) := by
    intro lam hlam
    have hsc_m : (0 : ℝ) < (s.card : ℝ) ^ m := pow_pos hsc m
    have hpt : ∀ v ∈ Fintype.piFinset (fun _ : Fin m => s),
        (lam * ∑ i : Fin m, (f (v i) - μ)) ^ (2 * q) / ((2 * q).factorial : ℝ) ≤
        Real.exp (lam * ∑ i : Fin m, (f (v i) - μ)) +
        Real.exp (-lam * ∑ i : Fin m, (f (v i) - μ)) - 2 := fun v _ => by
      simpa [neg_mul] using pow_even_div_fact_le_exp_add_exp_sub_two
        (lam * ∑ i : Fin m, (f (v i) - μ)) hq
    have hsum := Finset.sum_le_sum hpt
    have hlhs : ∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
        (lam * ∑ i : Fin m, (f (v i) - μ)) ^ (2 * q) / ((2 * q).factorial : ℝ) =
        (lam ^ (2 * q) / ((2 * q).factorial : ℝ)) *
          ∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
            (∑ i : Fin m, (f (v i) - μ)) ^ (2 * q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      rw [mul_pow, div_mul_eq_mul_div]
    rw [hlhs, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hpi_card] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hsc_m)
    rw [mul_div_assoc, sub_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt hsc_m)] at hdiv
    have h1 := hmgf_m lam hlam
    have h2 := hmgf_m (-lam) (by rwa [abs_neg])
    rw [neg_sq] at h2
    linarith
  have hfact_le : ((2 * q).factorial : ℝ) ≤ (4 * (q : ℝ) ^ 2) ^ q := by
    have h1 : ((2 * q).factorial : ℕ) ≤ (2 * q) ^ (2 * q) := Nat.factorial_le_pow (2 * q)
    have h2 : ((2 * q).factorial : ℝ) ≤ ((2 * q : ℝ)) ^ (2 * q) := by exact_mod_cast h1
    calc ((2 * q).factorial : ℝ) ≤ ((2 * q : ℝ)) ^ (2 * q) := h2
      _ = ((2 * q : ℝ) ^ 2) ^ q := by rw [pow_mul]
      _ = (4 * (q : ℝ) ^ 2) ^ q := by congr 1; ring
  have hexp_q : Real.exp (q : ℝ) ≤ 3 ^ q := by
    have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by rw [← Real.exp_nat_mul]; simp
    rw [h2]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1 q
  have hscale : (∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
        ((∑ i : Fin m, (f (v i) - μ)) / (m : ℝ)) ^ (2 * q)) / ((s.card : ℝ) ^ m) =
      ((∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
        (∑ i : Fin m, (f (v i) - μ)) ^ (2 * q)) / ((s.card : ℝ) ^ m)) / (m : ℝ) ^ (2 * q) := by
    simp_rw [div_pow, ← sum_div_eq, div_right_comm]
  rw [hscale]
  set S2q : ℝ := (∑ v ∈ Fintype.piFinset (fun _ : Fin m => s),
      (∑ i : Fin m, (f (v i) - μ)) ^ (2 * q)) / ((s.card : ℝ) ^ m)
  have hS2q_nn : 0 ≤ S2q := by
    apply div_nonneg _ (pow_nonneg (le_of_lt hsc) m)
    apply Finset.sum_nonneg; intro v _
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q
  by_cases hcase : (q : ℝ) ≤ (m : ℝ) * μ
  · set lam : ℝ := Real.sqrt ((q : ℝ) / ((m : ℝ) * μ))
    have hmμ_pos : 0 < (m : ℝ) * μ := lt_of_lt_of_le hq_pos hcase
    have hμ_pos : 0 < μ := by nlinarith
    have hlam_sq : lam ^ 2 = (q : ℝ) / ((m : ℝ) * μ) :=
      Real.sq_sqrt (div_nonneg (le_of_lt hq_pos) (le_of_lt hmμ_pos))
    have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
    have hlam_le1 : lam ≤ 1 := by
      have : (q : ℝ) / ((m : ℝ) * μ) ≤ 1 := (div_le_one hmμ_pos).mpr hcase
      calc lam ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
        _ = 1 := Real.sqrt_one
    have hm_bound := hmom lam (by rw [abs_of_nonneg hlam_nn]; exact hlam_le1)
    have harg : (m : ℝ) * μ * lam ^ 2 = (q : ℝ) := by
      rw [hlam_sq]; field_simp
    rw [harg] at hm_bound
    have hlam2q : lam ^ (2 * q) = ((q : ℝ) / ((m : ℝ) * μ)) ^ q := by
      rw [pow_mul, hlam_sq]
    rw [hlam2q] at hm_bound
    have hfp : (0 : ℝ) < ((2 * q).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * q)
    have hrat_pos : 0 < ((q : ℝ) / ((m : ℝ) * μ)) ^ q := pow_pos (div_pos hq_pos hmμ_pos) q
    have hS_le : S2q ≤ 2 * ((2 * q).factorial : ℝ) * 3 ^ q * ((m : ℝ) * μ / (q : ℝ)) ^ q := by
      have h1 : ((q : ℝ) / ((m : ℝ) * μ)) ^ q / ((2 * q).factorial : ℝ) * S2q ≤ 2 * 3 ^ q := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hfp)
      rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hfp)] at h2
      have h3 := mul_le_mul_of_nonneg_left h2
        (pow_nonneg (div_nonneg (le_of_lt hmμ_pos) (le_of_lt hq_pos)) q)
      have hinv : ((m : ℝ) * μ / (q : ℝ)) ^ q * ((q : ℝ) / ((m : ℝ) * μ)) ^ q = 1 := by
        rw [← mul_pow]; have : (m : ℝ) * μ / (q : ℝ) * ((q : ℝ) / ((m : ℝ) * μ)) = 1 := by
          field_simp
        rw [this, one_pow]
      rw [← mul_assoc, hinv, one_mul] at h3
      linarith
    have hμ_pow : μ ^ q ≤ μ := by
      have : q = (q - 1) + 1 := (Nat.sub_add_cancel hq).symm
      rw [this, pow_succ]
      have h1 : μ ^ (q - 1) ≤ 1 := pow_le_one₀ hμ_nn hμ_le1
      nlinarith
    calc S2q / (m : ℝ) ^ (2 * q)
        ≤ (2 * ((2 * q).factorial : ℝ) * 3 ^ q * ((m : ℝ) * μ / (q : ℝ)) ^ q) /
            (m : ℝ) ^ (2 * q) :=
          div_le_div_of_nonneg_right hS_le (pow_nonneg (le_of_lt hm_pos) _)
      _ ≤ (2 * (4 * (q : ℝ) ^ 2) ^ q * 3 ^ q * ((m : ℝ) * μ / (q : ℝ)) ^ q) /
            (m : ℝ) ^ (2 * q) := by
          apply div_le_div_of_nonneg_right _ (pow_nonneg (le_of_lt hm_pos) _)
          have hnn : 0 ≤ 3 ^ q * ((m : ℝ) * μ / (q : ℝ)) ^ q := by positivity
          nlinarith
      _ = 2 * (12 * (q : ℝ) / (m : ℝ)) ^ q * μ ^ q := by
          have hm2q : (m : ℝ) ^ (2 * q) = ((m : ℝ) ^ 2) ^ q := by rw [pow_mul]
          rw [hm2q]
          have htmp : (4 * (q : ℝ) ^ 2) ^ q * 3 ^ q * ((m : ℝ) * μ / (q : ℝ)) ^ q /
              ((m : ℝ) ^ 2) ^ q = (12 * (q : ℝ) / (m : ℝ)) ^ q * μ ^ q := by
            rw [← mul_pow, ← mul_pow, ← div_pow, ← mul_pow]
            congr 1; field_simp; ring
          rw [mul_assoc 2, mul_assoc 2, mul_div_assoc 2, htmp]; ring
      _ ≤ 2 * (12 * (q : ℝ) ^ 2 / (m : ℝ)) ^ q * μ := by
          have hq1 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
            have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            nlinarith
          have hbase : (12 * (q : ℝ) / (m : ℝ)) ^ q ≤ (12 * (q : ℝ) ^ 2 / (m : ℝ)) ^ q := by
            apply pow_le_pow_left₀ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_pos)
          have hpos2 : 0 ≤ (12 * (q : ℝ) ^ 2 / (m : ℝ)) ^ q := by positivity
          have h1 : (12 * (q : ℝ) / (m : ℝ)) ^ q * μ ^ q ≤
              (12 * (q : ℝ) ^ 2 / (m : ℝ)) ^ q * μ ^ q :=
            mul_le_mul_of_nonneg_right hbase (pow_nonneg hμ_nn q)
          have h2 : (12 * (q : ℝ) ^ 2 / (m : ℝ)) ^ q * μ ^ q ≤
              (12 * (q : ℝ) ^ 2 / (m : ℝ)) ^ q * μ :=
            mul_le_mul_of_nonneg_left hμ_pow hpos2
          linarith
  · push Not at hcase
    have hm_bound := hmom 1 (by simp)
    simp only [one_pow, mul_one] at hm_bound
    have hexp_sub : Real.exp ((m : ℝ) * μ) - 1 ≤ (m : ℝ) * μ * Real.exp ((m : ℝ) * μ) := by
      have h1 : 1 - (m : ℝ) * μ ≤ Real.exp (-((m : ℝ) * μ)) := by
        linarith [Real.add_one_le_exp (-((m : ℝ) * μ))]
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos ((m : ℝ) * μ)))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      linarith
    have hfp : (0 : ℝ) < ((2 * q).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * q)
    have hS_le : S2q ≤ 2 * ((2 * q).factorial : ℝ) * 3 ^ q * ((m : ℝ) * μ) := by
      have h1 : Real.exp ((m : ℝ) * μ) ≤ 3 ^ q :=
        le_trans (Real.exp_le_exp.mpr (le_of_lt hcase)) hexp_q
      have h2 : Real.exp ((m : ℝ) * μ) - 1 ≤ (m : ℝ) * μ * 3 ^ q :=
        le_trans hexp_sub (mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_of_lt hm_pos) hμ_nn))
      have h3 : 1 / ((2 * q).factorial : ℝ) * S2q ≤ 2 * ((m : ℝ) * μ * 3 ^ q) := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hfp)
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hfp), one_mul] at h4
      linarith
    have hm_le_pow : (m : ℝ) ≤ (m : ℝ) ^ q := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hpow := pow_le_pow_right₀ hm1 hq
      simpa using hpow
    have hfrac : (m : ℝ) / (m : ℝ) ^ (2 * q) ≤ 1 / (m : ℝ) ^ q := by
      rw [div_le_div_iff₀ (pow_pos hm_pos _) (pow_pos hm_pos _), one_mul]
      have : (m : ℝ) ^ (2 * q) = (m : ℝ) ^ q * (m : ℝ) ^ q := by rw [two_mul, pow_add]
      rw [this]
      exact mul_le_mul_of_nonneg_right hm_le_pow (pow_nonneg (le_of_lt hm_pos) q)
    calc S2q / (m : ℝ) ^ (2 * q)
        ≤ (2 * ((2 * q).factorial : ℝ) * 3 ^ q * ((m : ℝ) * μ)) / (m : ℝ) ^ (2 * q) :=
          div_le_div_of_nonneg_right hS_le (pow_nonneg (le_of_lt hm_pos) _)
      _ ≤ (2 * (4 * (q : ℝ) ^ 2) ^ q * 3 ^ q * ((m : ℝ) * μ)) / (m : ℝ) ^ (2 * q) := by
          apply div_le_div_of_nonneg_right _ (pow_nonneg (le_of_lt hm_pos) _)
          have hnn : 0 ≤ 3 ^ q * ((m : ℝ) * μ) := by positivity
          nlinarith
      _ = 2 * (12 * (q : ℝ) ^ 2) ^ q * ((m : ℝ) / (m : ℝ) ^ (2 * q)) * μ := by
          have : (4 * (q : ℝ) ^ 2) ^ q * 3 ^ q = (12 * (q : ℝ) ^ 2) ^ q := by
            rw [← mul_pow]; congr 1; ring
          rw [mul_assoc 2 ((4 * (q : ℝ) ^ 2) ^ q), this]; ring
      _ ≤ 2 * (12 * (q : ℝ) ^ 2) ^ q * (1 / (m : ℝ) ^ q) * μ := by
          have hnn : 0 ≤ 2 * (12 * (q : ℝ) ^ 2) ^ q := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hnn) hμ_nn
      _ = 2 * (12 * (q : ℝ) ^ 2 / (m : ℝ)) ^ q * μ := by
          rw [div_pow]; ring

/-- Weighted Cauchy-Schwarz for `avg`. -/
private lemma cauchy_schwarz_avg {M : ℕ} [NeZero M] (w f g : ZMod M → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (avg (fun x => w x * f x * g x)) ^ 2 ≤
      avg (fun x => w x * (f x) ^ 2) * avg (fun x => w x * (g x) ^ 2) := by
  set A := avg (fun x => w x * (f x) ^ 2)
  set B := avg (fun x => w x * f x * g x)
  set C := avg (fun x => w x * (g x) ^ 2)
  have hq : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have hnn : 0 ≤ avg (fun x => w x * (f x - t * g x) ^ 2) :=
      avg_nonneg (fun x => mul_nonneg (hw x) (sq_nonneg _))
    have hexp : avg (fun x => w x * (f x - t * g x) ^ 2) = A - 2 * t * B + t ^ 2 * C := by
      have : (fun x => w x * (f x - t * g x) ^ 2) =
          fun x => (w x * (f x) ^ 2 - (2 * t) * (w x * f x * g x)) + t ^ 2 * (w x * (g x) ^ 2) := by
        ext x; ring
      rw [this, avg_add, avg_sub, avg_mul_left, avg_mul_left]
    linarith
  have hC_nn : 0 ≤ C := avg_nonneg (fun x => mul_nonneg (hw x) (sq_nonneg _))
  by_cases hC : C = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have h1 := hq ((A + 1) / (2 * B))
      rw [hC, mul_zero, add_zero] at h1
      have h2 : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
      linarith
    rw [hB0, hC]; norm_num
  · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC)
    have h1 := hq (B / C)
    have h2 : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by field_simp; ring
    rw [h2] at h1
    have h3 : B ^ 2 / C ≤ A := by linarith
    exact (div_le_iff₀ hC_pos).mp h3

/-- Monotonicity of weighted `L^p` lower bounds (zero `Real.rpow`, via `pow_tangent_ineq`). -/
private lemma lp_mono_avg {M : ℕ} [NeZero M] {ν u : ZMod M → ℝ}
    (hν_nn : ∀ x, 0 ≤ ν x) (hν_avg : avg ν = 1) (hu_nn : ∀ x, 0 ≤ u x)
    {c : ℝ} (hc : 0 < c) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (h : c ^ p ≤ avg (fun x => ν x * (u x) ^ p)) :
    c ^ q ≤ avg (fun x => ν x * (u x) ^ q) := by
  have hstep : ∀ k : ℕ, 1 ≤ k → c ^ k ≤ avg (fun x => ν x * (u x) ^ k) →
      c ^ (k + 1) ≤ avg (fun x => ν x * (u x) ^ (k + 1)) := by
    intro k hk hck
    have hpt : ∀ x : ZMod M,
        ν x * (((k : ℝ) + 1) * (u x) ^ k * c) ≤
        ν x * ((k : ℝ) * (u x) ^ (k + 1) + c ^ (k + 1)) := fun x =>
      mul_le_mul_of_nonneg_left (pow_tangent_ineq (hu_nn x) (le_of_lt hc) k) (hν_nn x)
    have havg := avg_mono hpt
    have hlhs : avg (fun x => ν x * (((k : ℝ) + 1) * (u x) ^ k * c)) =
        (((k : ℝ) + 1) * c) * avg (fun x => ν x * (u x) ^ k) := by
      have : (fun x => ν x * (((k : ℝ) + 1) * (u x) ^ k * c)) =
          fun x => (((k : ℝ) + 1) * c) * (ν x * (u x) ^ k) := by ext x; ring
      rw [this, avg_mul_left]
    have hrhs : avg (fun x => ν x * ((k : ℝ) * (u x) ^ (k + 1) + c ^ (k + 1))) =
        (k : ℝ) * avg (fun x => ν x * (u x) ^ (k + 1)) + c ^ (k + 1) := by
      have : (fun x => ν x * ((k : ℝ) * (u x) ^ (k + 1) + c ^ (k + 1))) =
          fun x => (k : ℝ) * (ν x * (u x) ^ (k + 1)) + c ^ (k + 1) * ν x := by ext x; ring
      rw [this, avg_add, avg_mul_left, avg_mul_left, hν_avg, mul_one]
    rw [hlhs, hrhs] at havg
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hmul : ((k : ℝ) + 1) * c ^ (k + 1) ≤
        (k : ℝ) * avg (fun x => ν x * (u x) ^ (k + 1)) + c ^ (k + 1) := by
      have h1 : (((k : ℝ) + 1) * c) * c ^ k ≤
          (((k : ℝ) + 1) * c) * avg (fun x => ν x * (u x) ^ k) :=
        mul_le_mul_of_nonneg_left hck (by positivity)
      have h2 : (((k : ℝ) + 1) * c) * c ^ k = ((k : ℝ) + 1) * c ^ (k + 1) := by
        rw [pow_succ]; ring
      linarith
    nlinarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have hprev := ih (Nat.le_add_right p d)
    have hge1 : 1 ≤ p + d := Nat.le_trans hp (Nat.le_add_right p d)
    simpa [Nat.add_assoc] using hstep (p + d) hge1 hprev

/-- Lemma 7 (Unbalancing of spectrally nonnegative functions) at `ε = 1/8`. -/
private lemma unbalancing_specNonneg_eighth {M : ℕ} [NeZero M] {ν f : ZMod M → ℝ}
    (hν_nn : ∀ x, 0 ≤ ν x) (hν_avg : avg ν = 1) (hν_sp : SpecNonneg ν) (hf_sp : SpecNonneg f)
    {p : ℕ} (hp : 2 ≤ p) (hfp : (1 / 8 : ℝ) ^ p ≤ avg (fun x => ν x * |f x| ^ p)) :
    ∃ p' : ℕ, 1 ≤ p' ∧ p' ≤ 408 * (p + 3) ∧
      (1 + 1 / 16 : ℝ) ^ p' ≤ avg (fun x => ν x * |f x + 1| ^ p') := by
  -- Lift `p` to an odd integer `q ≥ 5` with `q ≤ p + 3`.
  set q : ℕ := if Odd p then (if 5 ≤ p then p else 5) else (if 4 ≤ p then p + 1 else 5)
  have hq_odd : Odd q := by
    by_cases ho : Odd p
    · by_cases h5 : 5 ≤ p
      · simp only [q, ho, h5, ↓reduceIte]
      · simp only [q, ho, h5, ↓reduceIte]; exact ⟨2, rfl⟩
    · by_cases h4 : 4 ≤ p
      · simp only [q, ho, h4, ↓reduceIte]
        rcases Nat.not_odd_iff_even.mp ho with ⟨k, rfl⟩; exact ⟨k, by ring⟩
      · simp only [q, ho, h4, ↓reduceIte]; exact ⟨2, rfl⟩
  have hq_ge5 : 5 ≤ q := by
    by_cases ho : Odd p <;> by_cases h5 : 5 ≤ p <;> by_cases h4 : 4 ≤ p <;>
      simp only [q, ho, h5, h4, ↓reduceIte] <;> omega
  have hpq : p ≤ q := by
    by_cases ho : Odd p <;> by_cases h5 : 5 ≤ p <;> by_cases h4 : 4 ≤ p <;>
      simp only [q, ho, h5, h4, ↓reduceIte] <;> omega
  have hq_le3 : q ≤ p + 3 := by
    by_cases ho : Odd p <;> by_cases h5 : 5 ≤ p <;> by_cases h4 : 4 ≤ p <;>
      simp only [q, ho, h5, h4, ↓reduceIte] <;> omega
  have hfq : (1 / 8 : ℝ) ^ q ≤ avg (fun x => ν x * |f x| ^ q) :=
    lp_mono_avg hν_nn hν_avg (fun x => abs_nonneg (f x)) (by norm_num) (by omega) hpq hfp
  -- Case split on `avg (ν * |f + 1|^(2q)) ≥ 2^(2q)`
  by_cases hbig : (2 : ℝ) ^ (2 * q) ≤ avg (fun x => ν x * |f x + 1| ^ (2 * q))
  · refine ⟨2 * q, by omega, by omega, ?_⟩
    have h1 : (1 + 1 / 16 : ℝ) ^ (2 * q) ≤ (2 : ℝ) ^ (2 * q) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * q)
    linarith
  · push Not at hbig
    -- Use `iprod ν (f^q) ≥ 0` to lower bound the positive part
    have hnonneg : 0 ≤ avg (fun x => ν x * (f x) ^ q) :=
      iprod_pow_nonneg_of_specNonneg hν_sp hf_sp q
    have hpos_part : (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ q ≤
        avg (fun x => if 0 ≤ f x then ν x * (f x) ^ q else 0) := by
      have hpt : ∀ x : ZMod M,
          2 * (if 0 ≤ f x then ν x * (f x) ^ q else 0) =
            ν x * (f x) ^ q + ν x * |f x| ^ q := by
        intro x
        by_cases hx : 0 ≤ f x
        · simp only [hx, ↓reduceIte, abs_of_nonneg hx]; ring
        · push Not at hx
          simp only [show ¬(0 ≤ f x) by linarith, ↓reduceIte, abs_of_neg hx,
            hq_odd.neg_pow]
          ring
      have havg : 2 * avg (fun x => if 0 ≤ f x then ν x * (f x) ^ q else 0) =
          avg (fun x => ν x * (f x) ^ q) + avg (fun x => ν x * |f x| ^ q) := by
        rw [← avg_mul_left, ← avg_add]
        congr 1; ext x; exact hpt x
      linarith
    -- Restrict to `T = {x : 3/32 ≤ f x}`
    have hT_part : (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ q ≤
        avg (fun x => if (3 / 32 : ℝ) ≤ f x then ν x * (f x) ^ q else 0) := by
      have hsplit : ∀ x : ZMod M,
          (if 0 ≤ f x then ν x * (f x) ^ q else 0) ≤
          (if (3 / 32 : ℝ) ≤ f x then ν x * (f x) ^ q else 0) +
          ν x * (3 / 32 : ℝ) ^ q := by
        intro x
        by_cases hT : (3 / 32 : ℝ) ≤ f x
        · have hx0 : 0 ≤ f x := by linarith
          simp only [hx0, hT, ↓reduceIte]
          have : 0 ≤ ν x * (3 / 32 : ℝ) ^ q := mul_nonneg (hν_nn x) (by positivity)
          linarith
        · push Not at hT
          simp only [show ¬((3 / 32 : ℝ) ≤ f x) by linarith, ↓reduceIte, zero_add]
          by_cases hx0 : 0 ≤ f x
          · simp only [hx0, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 (le_of_lt hT) q) (hν_nn x)
          · simp only [hx0, ↓reduceIte]
            exact mul_nonneg (hν_nn x) (by positivity)
      have havg := avg_mono hsplit
      rw [avg_add] at havg
      have htail : avg (fun x => ν x * (3 / 32 : ℝ) ^ q) = (3 / 32 : ℝ) ^ q := by
        have : (fun x => ν x * (3 / 32 : ℝ) ^ q) = fun x => (3 / 32 : ℝ) ^ q * ν x := by
          ext x; ring
        rw [this, avg_mul_left, hν_avg, mul_one]
      rw [htail] at havg
      have h34 : (3 / 32 : ℝ) ^ q ≤ (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ q := by
        have h1 : (3 / 32 : ℝ) ^ q = (3 / 4 : ℝ) ^ q * (1 / 8 : ℝ) ^ q := by
          rw [← mul_pow]; norm_num
        rw [h1]
        have h2 : (3 / 4 : ℝ) ^ q ≤ (3 / 4 : ℝ) ^ 5 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hq_ge5
        have h3 : (3 / 4 : ℝ) ^ 5 ≤ (1 / 4 : ℝ) := by norm_num
        have h4 : (3 / 4 : ℝ) ^ q ≤ 1 / 4 := le_trans h2 h3
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
      linarith
    -- Upper bound `avg (ν * f^(2q)) ≤ 16^q`
    have hf2q_le : avg (fun x => ν x * (f x) ^ (2 * q)) ≤ (16 : ℝ) ^ q := by
      have hpt : ∀ x : ZMod M,
          ν x * (f x) ^ (2 * q) ≤
          ν x * ((2 : ℝ) ^ (2 * q - 1) * (|f x + 1| ^ (2 * q) + 1)) := by
        intro x
        apply mul_le_mul_of_nonneg_left _ (hν_nn x)
        have htri : |f x| ≤ |f x + 1| + 1 := by
          have := abs_add_le (f x + 1) (-1)
          simp only [add_neg_cancel_right, abs_neg, abs_one] at this
          exact this
        have heven : (f x) ^ (2 * q) = |f x| ^ (2 * q) := by
          rw [pow_mul, pow_mul, sq_abs]
        rw [heven]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) htri (2 * q)
        have hjen2 : ((|f x + 1| + 1) / 2) ^ (2 * q) ≤
            (|f x + 1| ^ (2 * q) + 1) / 2 := by
          have hl : (1 / 2 : ℝ) * |f x + 1| + (1 / 2 : ℝ) * 1 = (|f x + 1| + 1) / 2 := by ring
          have hr : (1 / 2 : ℝ) * |f x + 1| ^ (2 * q) + (1 / 2 : ℝ) * 1 ^ (2 * q) =
              (|f x + 1| ^ (2 * q) + 1) / 2 := by rw [one_pow]; ring
          have hjen' := jensen_pow (Finset.univ : Finset Bool)
            (fun _ => (1 / 2 : ℝ)) (fun b => if b then |f x + 1| else 1)
            (fun _ _ => by norm_num) (by rw [Fintype.sum_bool]; norm_num)
            (fun b _ => by cases b <;> simp [abs_nonneg]) (2 * q)
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at hjen'
          rwa [hl, hr] at hjen'
        rw [div_pow] at hjen2
        have h2pow : (2 : ℝ) ^ (2 * q) = 2 * (2 : ℝ) ^ (2 * q - 1) := by
          have : 2 * q = (2 * q - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (2 * q) := by positivity
        have h3 := mul_le_mul_of_nonneg_left hjen2 (le_of_lt hpos2)
        rw [mul_div_cancel₀ _ (ne_of_gt hpos2), h2pow] at h3
        have h4 : 2 * (2 : ℝ) ^ (2 * q - 1) * ((|f x + 1| ^ (2 * q) + 1) / 2) =
            (2 : ℝ) ^ (2 * q - 1) * (|f x + 1| ^ (2 * q) + 1) := by ring
        linarith
      have havg := avg_mono hpt
      have hrhs : avg (fun x => ν x * ((2 : ℝ) ^ (2 * q - 1) * (|f x + 1| ^ (2 * q) + 1))) =
          (2 : ℝ) ^ (2 * q - 1) * (avg (fun x => ν x * |f x + 1| ^ (2 * q)) + 1) := by
        have : (fun x => ν x * ((2 : ℝ) ^ (2 * q - 1) * (|f x + 1| ^ (2 * q) + 1))) =
            fun x => (2 : ℝ) ^ (2 * q - 1) * (ν x * |f x + 1| ^ (2 * q) + ν x) := by ext x; ring
        rw [this, avg_mul_left, avg_add, hν_avg]
      rw [hrhs] at havg
      have hbound : (2 : ℝ) ^ (2 * q - 1) * ((2 : ℝ) ^ (2 * q) + 1) ≤ (16 : ℝ) ^ q := by
        have h1 : (2 : ℝ) ^ (2 * q) + 1 ≤ 2 * (2 : ℝ) ^ (2 * q) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * q) := one_le_pow₀ (by norm_num)
          linarith
        have h2 : (2 : ℝ) ^ (2 * q - 1) * (2 * (2 : ℝ) ^ (2 * q)) = (16 : ℝ) ^ q := by
          have hstep : (2 : ℝ) ^ (2 * q - 1) * 2 = (2 : ℝ) ^ (2 * q) := by
            rw [← pow_succ]; congr 1; omega
          have h16 : (16 : ℝ) ^ q = (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * q) := by
            rw [← mul_pow, pow_mul, show (2 * 2 : ℝ) ^ 2 = 16 by norm_num]
          rw [← mul_assoc, hstep, h16]
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * q - 1) := by positivity
        nlinarith
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * q - 1) := by positivity
      nlinarith
    -- Cauchy-Schwarz gives `ν(T) ≥ (1/64)^(2q)`
    have hcs := cauchy_schwarz_avg ν
      (fun x => if (3 / 32 : ℝ) ≤ f x then (1 : ℝ) else 0)
      (fun x => (f x) ^ q) hν_nn
    have hcs_lhs : avg (fun x => ν x * (if (3 / 32 : ℝ) ≤ f x then (1 : ℝ) else 0) * (f x) ^ q) =
        avg (fun x => if (3 / 32 : ℝ) ≤ f x then ν x * (f x) ^ q else 0) := by
      congr 1; ext x; split_ifs <;> ring
    have hcs_r1 : avg (fun x => ν x * (if (3 / 32 : ℝ) ≤ f x then (1 : ℝ) else 0) ^ 2) =
        avg (fun x => if (3 / 32 : ℝ) ≤ f x then ν x else 0) := by
      congr 1; ext x; split_ifs <;> ring
    have hcs_r2 : avg (fun x => ν x * ((f x) ^ q) ^ 2) = avg (fun x => ν x * (f x) ^ (2 * q)) := by
      congr 1; ext x; rw [← pow_mul, mul_comm q 2]
    rw [hcs_lhs, hcs_r1, hcs_r2] at hcs
    set νT : ℝ := avg (fun x => if (3 / 32 : ℝ) ≤ f x then ν x else 0)
    have hνT_nn : 0 ≤ νT := avg_nonneg (fun x => by split_ifs; exact hν_nn x; exact le_rfl)
    have hνT_ge : (1 / 64 : ℝ) ^ (2 * q) ≤ νT := by
      have hsq : ((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ q) ^ 2 ≤ νT * (16 : ℝ) ^ q := by
        have h1 : ((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ q) ^ 2 ≤
            (avg (fun x => if (3 / 32 : ℝ) ≤ f x then ν x * (f x) ^ q else 0)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hT_part 2
        have h2 : νT * avg (fun x => ν x * (f x) ^ (2 * q)) ≤ νT * (16 : ℝ) ^ q :=
          mul_le_mul_of_nonneg_left hf2q_le hνT_nn
        linarith
      have h16_pos : (0 : ℝ) < (16 : ℝ) ^ q := by positivity
      have hstep : ((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ q) ^ 2 / (16 : ℝ) ^ q ≤ νT :=
        (div_le_iff₀ h16_pos).mpr hsq
      have hcmp : (1 / 64 : ℝ) ^ (2 * q) ≤ ((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ q) ^ 2 / (16 : ℝ) ^ q := by
        have hlhs : (1 / 64 : ℝ) ^ (2 * q) = (1 / 4096 : ℝ) ^ q := by
          rw [pow_mul]; norm_num
        have hrhs : ((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ q) ^ 2 / (16 : ℝ) ^ q =
            (1 / 16 : ℝ) * (1 / 1024 : ℝ) ^ q := by
          rw [mul_pow, ← pow_mul, mul_comm q 2, pow_mul]
          have : ((1 / 8 : ℝ) ^ 2) ^ q / (16 : ℝ) ^ q = (1 / 1024 : ℝ) ^ q := by
            rw [← div_pow]; norm_num
          rw [mul_div_assoc, this]; norm_num
        rw [hlhs, hrhs]
        have h4q : (16 : ℝ) ≤ (4 : ℝ) ^ q := by
          have : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith [show (4 : ℝ) ^ 2 = 16 by norm_num]
        have h1 : (1 / 4096 : ℝ) ^ q = (1 / 4 : ℝ) ^ q * (1 / 1024 : ℝ) ^ q := by
          rw [← mul_pow]; norm_num
        rw [h1]
        have h2 : (1 / 4 : ℝ) ^ q ≤ 1 / 16 := by
          rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
          linarith
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
    -- Pick `p' = 408 * q ≤ 408 * (p + 3)`
    refine ⟨408 * q, by omega, by omega, ?_⟩
    have hpt_T : ∀ x : ZMod M,
        (if (3 / 32 : ℝ) ≤ f x then ν x else 0) * (35 / 32 : ℝ) ^ (408 * q) ≤
        ν x * |f x + 1| ^ (408 * q) := by
      intro x
      by_cases hT : (3 / 32 : ℝ) ≤ f x
      · simp only [hT, ↓reduceIte]
        have hge : (35 / 32 : ℝ) ≤ |f x + 1| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hge _) (hν_nn x)
      · simp only [hT, ↓reduceIte, zero_mul]
        exact mul_nonneg (hν_nn x) (by positivity)
    have havg_T := avg_mono hpt_T
    have hlhs_T :
        avg (fun x => (if (3 / 32 : ℝ) ≤ f x then ν x else 0) * (35 / 32 : ℝ) ^ (408 * q)) =
        (35 / 32 : ℝ) ^ (408 * q) * νT := by
      have : (fun x => (if (3 / 32 : ℝ) ≤ f x then ν x else 0) * (35 / 32 : ℝ) ^ (408 * q)) =
          fun x => (35 / 32 : ℝ) ^ (408 * q) * (if (3 / 32 : ℝ) ≤ f x then ν x else 0) := by
        ext x; ring
      rw [this, avg_mul_left]
    rw [hlhs_T] at havg_T
    have hbern : (4096 : ℝ) ≤ (35 / 34 : ℝ) ^ 408 := by
      have h1 : (2 : ℝ) ≤ (35 / 34 : ℝ) ^ 34 := by
        have htmp := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 34 by norm_num) 34
        have hnum : (1 : ℝ) + (34 : ℕ) * (1 / 34) = 2 := by norm_num
        have hbase : (1 : ℝ) + 1 / 34 = 35 / 34 := by norm_num
        rwa [hnum, hbase] at htmp
      calc (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
        _ ≤ ((35 / 34 : ℝ) ^ 34) ^ 12 := pow_le_pow_left₀ (by norm_num) h1 12
        _ = (35 / 34 : ℝ) ^ 408 := by rw [← pow_mul]
    have hfinal : (1 + 1 / 16 : ℝ) ^ (408 * q) ≤
        (35 / 32 : ℝ) ^ (408 * q) * (1 / 64 : ℝ) ^ (2 * q) := by
      have h1 : (1 + 1 / 16 : ℝ) ^ (408 * q) = ((34 / 32 : ℝ) ^ 408) ^ q := by
        rw [pow_mul, show (1 + 1 / 16 : ℝ) = 34 / 32 by norm_num]
      have h2 : (35 / 32 : ℝ) ^ (408 * q) * (1 / 64 : ℝ) ^ (2 * q) =
          (((35 / 32 : ℝ) ^ 408) * (1 / 4096 : ℝ)) ^ q := by
        rw [pow_mul, pow_mul, ← mul_pow, show (1 / 64 : ℝ) ^ 2 = 1 / 4096 by norm_num]
      rw [h1, h2]
      apply pow_le_pow_left₀ (pow_nonneg (by norm_num) 408)
      have h3 : (35 / 32 : ℝ) ^ 408 = (35 / 34 : ℝ) ^ 408 * (34 / 32 : ℝ) ^ 408 := by
        rw [← mul_pow, show (35 / 34 : ℝ) * (34 / 32) = 35 / 32 by norm_num]
      rw [h3]
      have halg : ∀ a b : ℝ, 0 ≤ b → 4096 ≤ a → b ≤ a * b * (1 / 4096) := fun a b hb ha => by
        nlinarith only [hb, ha]
      exact halg _ _ (pow_nonneg (by norm_num) 408) hbern
    have hmul : (35 / 32 : ℝ) ^ (408 * q) * (1 / 64 : ℝ) ^ (2 * q) ≤
        (35 / 32 : ℝ) ^ (408 * q) * νT :=
      mul_le_mul_of_nonneg_left hνT_ge (by positivity)
    linarith

/-- Helper: `avg_pi` over `Fin p → ZMod M` factors a product of expectations. -/
private lemma sum_pi_prod_eq_pow {M : ℕ} [NeZero M] (p : ℕ) (h : ZMod M → ℝ) :
    (∑ s : Fin p → ZMod M, ∏ i : Fin p, h (s i)) = (∑ x : ZMod M, h x) ^ p := by
  induction p with
  | zero =>
    rw [Fintype.sum_unique, pow_zero, Finset.univ_eq_empty, Finset.prod_empty]
  | succ p ih =>
    have heq := Fintype.sum_equiv (Fin.consEquiv (fun _ => ZMod M))
      (fun p_ab : ZMod M × (Fin p → ZMod M) => h p_ab.1 * ∏ i : Fin p, h (p_ab.2 i))
      (fun s : Fin (p + 1) → ZMod M => ∏ i : Fin (p + 1), h (s i))
      (fun ⟨a, s⟩ => by
        simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ])
    rw [← heq, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih]
    rw [← Finset.sum_mul, pow_succ']

private lemma muSet_nonneg {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (x : ZMod M) :
    0 ≤ muSet A x := by
  unfold muSet; split_ifs
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

private lemma indSet_nonneg {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (x : ZMod M) :
    0 ≤ indSet A x := by
  unfold indSet; split_ifs <;> norm_num

private lemma iprod_dconv_muSet {M : ℕ} [NeZero M] (B₁ B₂ : Finset (ZMod M))
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (h : ZMod M → ℝ) :
    iprod (dconv (muSet B₁) (muSet B₂)) h =
    (1 / ((B₁.card : ℝ) * (B₂.card : ℝ))) * ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, h (b₁ - b₂) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hB₁c : (0 : ℝ) < B₁.card := by exact_mod_cast hB₁.card_pos
  have hB₂c : (0 : ℝ) < B₂.card := by exact_mod_cast hB₂.card_pos
  simp only [iprod, dconv, avg, muSet]
  have h1 : ∀ x : ZMod M,
      (∑ y : ZMod M, (if x + y ∈ B₁ then (M : ℝ) / (B₁.card : ℝ) else 0) *
        (if y ∈ B₂ then (M : ℝ) / (B₂.card : ℝ) else 0)) / (M : ℝ) * h x =
      (∑ y : ZMod M, if x + y ∈ B₁ ∧ y ∈ B₂ then
        ((M : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))) * h x else 0) := by
    intro x
    rw [div_mul_eq_mul_div, Finset.sum_mul, sum_div_eq]
    apply Finset.sum_congr rfl; intro y _
    by_cases h1' : x + y ∈ B₁ <;> by_cases h2' : y ∈ B₂
    · simp only [h1', h2', and_self, ↓reduceIte]; field_simp
    · simp [h1', h2']
    · simp [h1', h2']
    · simp [h1', h2']
  simp_rw [h1]
  rw [Finset.sum_comm, sum_div_eq]
  have h2 : ∀ y : ZMod M,
      (∑ x : ZMod M, if x + y ∈ B₁ ∧ y ∈ B₂ then
        ((M : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ))) * h x else 0) / (M : ℝ) =
      if y ∈ B₂ then ∑ b₁ ∈ B₁, (1 / ((B₁.card : ℝ) * (B₂.card : ℝ))) * h (b₁ - y) else 0 := by
    intro y
    by_cases hy : y ∈ B₂
    · simp only [hy, and_true, ↓reduceIte]
      rw [sum_div_eq]
      have hsub : ∀ x : ZMod M,
          (if x + y ∈ B₁ then (M : ℝ) / ((B₁.card : ℝ) * (B₂.card : ℝ)) * h x else 0) /
            (M : ℝ) =
          if x + y ∈ B₁ then (1 / ((B₁.card : ℝ) * (B₂.card : ℝ))) * h x else 0 := by
        intro x
        by_cases hx : x + y ∈ B₁
        · simp only [hx, ↓reduceIte]; field_simp
        · simp [hx]
      simp_rw [hsub]
      have heq := Fintype.sum_equiv (Equiv.addRight y)
        (fun x : ZMod M => if x + y ∈ B₁ then
          (1 / ((B₁.card : ℝ) * (B₂.card : ℝ))) * h x else 0)
        (fun b₁ : ZMod M => if b₁ ∈ B₁ then
          (1 / ((B₁.card : ℝ) * (B₂.card : ℝ))) * h (b₁ - y) else 0)
        (fun x => by
          change (if x + y ∈ B₁ then (1 / ((B₁.card : ℝ) * (B₂.card : ℝ))) * h x else 0) =
            (if x + y ∈ B₁ then (1 / ((B₁.card : ℝ) * (B₂.card : ℝ))) * h ((x + y) - y) else 0)
          rw [add_sub_cancel_right])
      rw [heq, Finset.sum_ite_mem, Finset.univ_inter]
    · simp [hy]
  simp_rw [h2, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b₁ _
  rw [Finset.mul_sum]

/-- Sifting identity connecting `p`-th moment of `μ_A ◦ μ_A` to random shifted intersections. -/
private lemma sifting_ident {M : ℕ} [NeZero M] (B₁ B₂ A : Finset (ZMod M))
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hA : A.Nonempty)
    (p : ℕ) (g : ZMod M → ℝ) :
    iprod (dconv (muSet B₁) (muSet B₂)) (fun x => (dconv (muSet A) (muSet A) x) ^ p * g x) =
    (1 / (((A.card : ℝ) / (M : ℝ)) ^ (2 * p) * (B₁.card : ℝ) * (B₂.card : ℝ) * (M : ℝ) ^ p)) *
      ∑ s : Fin p → ZMod M,
        ∑ b₁ ∈ B₁.filter (fun b => ∀ i : Fin p, b - s i ∈ A),
        ∑ b₂ ∈ B₂.filter (fun b => ∀ i : Fin p, b - s i ∈ A), g (b₁ - b₂) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set α : ℝ := (A.card : ℝ) / (M : ℝ)
  rw [iprod_dconv_muSet B₁ B₂ hB₁ hB₂]
  have hdconv_A : ∀ b₁ b₂ : ZMod M,
      dconv (muSet A) (muSet A) (b₁ - b₂) =
      (1 / (α ^ 2 * (M : ℝ))) * ∑ t : ZMod M, indSet A (b₁ - t) * indSet A (b₂ - t) := by
    intro b₁ b₂
    unfold dconv avg muSet
    have hrew : ∑ y : ZMod M,
        (if b₁ - b₂ + y ∈ A then (M : ℝ) / (A.card : ℝ) else 0) *
        (if y ∈ A then (M : ℝ) / (A.card : ℝ) else 0) =
        ((M : ℝ) / (A.card : ℝ)) ^ 2 *
        ∑ t : ZMod M, indSet A (b₁ - t) * indSet A (b₂ - t) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subLeft b₂) _ _ ?_
      intro y
      change (if b₁ - b₂ + y ∈ A then (M : ℝ) / (A.card : ℝ) else 0) *
          (if y ∈ A then (M : ℝ) / (A.card : ℝ) else 0) =
        ((M : ℝ) / (A.card : ℝ)) ^ 2 * (indSet A (b₁ - (b₂ - y)) * indSet A (b₂ - (b₂ - y)))
      have hb1 : b₁ - (b₂ - y) = b₁ - b₂ + y := by ring
      have hb2 : b₂ - (b₂ - y) = y := sub_sub_cancel b₂ y
      rw [hb1, hb2]
      unfold indSet
      by_cases h1 : b₁ - b₂ + y ∈ A <;> by_cases h2 : y ∈ A <;> simp [h1, h2, sq]
    rw [hrew]
    have : α = (A.card : ℝ) / (M : ℝ) := rfl
    rw [this]; field_simp
  have hpow_A : ∀ b₁ b₂ : ZMod M,
      (dconv (muSet A) (muSet A) (b₁ - b₂)) ^ p =
      (1 / (α ^ (2 * p) * (M : ℝ) ^ p)) *
        ∑ s : Fin p → ZMod M,
          (if ∀ i, b₁ - s i ∈ A then (1 : ℝ) else 0) *
          (if ∀ i, b₂ - s i ∈ A then (1 : ℝ) else 0) := by
    intro b₁ b₂
    rw [hdconv_A b₁ b₂, mul_pow, one_div, inv_pow, mul_pow, ← pow_mul, ← one_div]
    congr 1
    rw [← sum_pi_prod_eq_pow p (fun t => indSet A (b₁ - t) * indSet A (b₂ - t))]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.prod_mul_distrib]
    have hprod_ind : ∀ b : ZMod M,
        (∏ i : Fin p, indSet A (b - s i)) = if ∀ i, b - s i ∈ A then (1 : ℝ) else 0 := by
      intro b
      split_ifs with hall
      · exact Finset.prod_eq_one (fun i _ => by simp [indSet, hall i])
      · push Not at hall
        rcases hall with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indSet, hi])
    rw [hprod_ind b₁, hprod_ind b₂]
  simp_rw [hpow_A]
  have hswap : ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
      ((1 / (α ^ (2 * p) * (M : ℝ) ^ p)) *
        ∑ s : Fin p → ZMod M,
          (if ∀ i, b₁ - s i ∈ A then (1 : ℝ) else 0) *
          (if ∀ i, b₂ - s i ∈ A then (1 : ℝ) else 0)) * g (b₁ - b₂) =
      (1 / (α ^ (2 * p) * (M : ℝ) ^ p)) *
        ∑ s : Fin p → ZMod M,
          ∑ b₁ ∈ B₁.filter (fun b => ∀ i : Fin p, b - s i ∈ A),
          ∑ b₂ ∈ B₂.filter (fun b => ∀ i : Fin p, b - s i ∈ A), g (b₁ - b₂) := by
    have hfactor : ∀ b₁ b₂ : ZMod M,
        ((1 / (α ^ (2 * p) * (M : ℝ) ^ p)) *
          ∑ s : Fin p → ZMod M,
            (if ∀ i, b₁ - s i ∈ A then (1 : ℝ) else 0) *
            (if ∀ i, b₂ - s i ∈ A then (1 : ℝ) else 0)) * g (b₁ - b₂) =
        (1 / (α ^ (2 * p) * (M : ℝ) ^ p)) *
          ∑ s : Fin p → ZMod M,
            (if ∀ i, b₁ - s i ∈ A then (1 : ℝ) else 0) *
            ((if ∀ i, b₂ - s i ∈ A then (1 : ℝ) else 0) * g (b₁ - b₂)) := by
      intro b₁ b₂; rw [mul_assoc, Finset.sum_mul]
      congr 1; apply Finset.sum_congr rfl; intro s _; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    trans ∑ b₁ ∈ B₁, ∑ s : Fin p → ZMod M, ∑ b₂ ∈ B₂,
      (if ∀ i, b₁ - s i ∈ A then (1 : ℝ) else 0) *
      ((if ∀ i, b₂ - s i ∈ A then (1 : ℝ) else 0) * g (b₁ - b₂))
    · apply Finset.sum_congr rfl; intro b₁ _; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro b₁ _
    split_ifs with h1
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b₂ _
      split_ifs <;> ring
    · apply Finset.sum_eq_zero; intro b₂ _; ring
  rw [hswap]
  ring

/-- Lemma 10 (Dependent Random Choice / Sifting). -/
private lemma sifting_drc {M : ℕ} [NeZero M] (B₁ B₂ A : Finset (ZMod M))
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hA : A.Nonempty)
    (p : ℕ) (f : ZMod M → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hLpos : 0 < iprod (dconv (muSet B₁) (muSet B₂))
      (fun x => (dconv (muSet A) (muSet A) x) ^ p)) :
    ∃ A₁ A₂ : Finset (ZMod M), A₁ ⊆ B₁ ∧ A₂ ⊆ B₂ ∧ A₁.Nonempty ∧ A₂.Nonempty ∧
      iprod (dconv (muSet A₁) (muSet A₂)) f ≤
        2 * (iprod (dconv (muSet B₁) (muSet B₂))
          (fun x => (dconv (muSet A) (muSet A) x) ^ p * f x) /
          iprod (dconv (muSet B₁) (muSet B₂))
            (fun x => (dconv (muSet A) (muSet A) x) ^ p)) ∧
      (1 / 16 : ℝ) * ((A.card : ℝ) / (M : ℝ)) ^ (2 * p) *
        (iprod (dconv (muSet B₁) (muSet B₂))
          (fun x => (dconv (muSet A) (muSet A) x) ^ p)) ^ 2 ≤
        (A₁.card : ℝ) / (B₁.card : ℝ) ∧
      (1 / 16 : ℝ) * ((A.card : ℝ) / (M : ℝ)) ^ (2 * p) *
        (iprod (dconv (muSet B₁) (muSet B₂))
          (fun x => (dconv (muSet A) (muSet A) x) ^ p)) ^ 2 ≤
        (A₂.card : ℝ) / (B₂.card : ℝ) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hB₁c : (0 : ℝ) < B₁.card := by exact_mod_cast hB₁.card_pos
  have hB₂c : (0 : ℝ) < B₂.card := by exact_mod_cast hB₂.card_pos
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set α : ℝ := (A.card : ℝ) / (M : ℝ)
  have hα_pos : 0 < α := div_pos hAc hM
  let A₁s : (Fin p → ZMod M) → Finset (ZMod M) :=
    fun s => B₁.filter (fun b => ∀ i : Fin p, b - s i ∈ A)
  let A₂s : (Fin p → ZMod M) → Finset (ZMod M) :=
    fun s => B₂.filter (fun b => ∀ i : Fin p, b - s i ∈ A)
  have hident : ∀ g : ZMod M → ℝ,
      iprod (dconv (muSet B₁) (muSet B₂)) (fun x => (dconv (muSet A) (muSet A) x) ^ p * g x) =
      (1 / (α ^ (2 * p) * (B₁.card : ℝ) * (B₂.card : ℝ) * (M : ℝ) ^ p)) *
        ∑ s : Fin p → ZMod M, ∑ b₁ ∈ A₁s s, ∑ b₂ ∈ A₂s s, g (b₁ - b₂) :=
    fun g => sifting_ident B₁ B₂ A hB₁ hB₂ hA p g
  -- Let `L`, `η`, `w₁`, `w₂`, `K₀`
  set L : ℝ := iprod (dconv (muSet B₁) (muSet B₂))
    (fun x => (dconv (muSet A) (muSet A) x) ^ p)
  set η : ℝ := iprod (dconv (muSet B₁) (muSet B₂))
    (fun x => (dconv (muSet A) (muSet A) x) ^ p * f x) / L
  let w₁ : (Fin p → ZMod M) → ℝ := fun s => ((A₁s s).card : ℝ) / (B₁.card : ℝ)
  let w₂ : (Fin p → ZMod M) → ℝ := fun s => ((A₂s s).card : ℝ) / (B₂.card : ℝ)
  have hsum_w12 : (∑ s : Fin p → ZMod M, w₁ s * w₂ s) / (M : ℝ) ^ p = α ^ (2 * p) * L := by
    have h1 := hident (fun _ => 1)
    have hsum1 : ∀ s : Fin p → ZMod M,
        ∑ _b₁ ∈ A₁s s, ∑ _b₂ ∈ A₂s s, (1 : ℝ) = ((A₁s s).card : ℝ) * ((A₂s s).card : ℝ) := by
      intro s; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hL' : L = (1 / (α ^ (2 * p) * (B₁.card : ℝ) * (B₂.card : ℝ) * (M : ℝ) ^ p)) *
        ∑ s : Fin p → ZMod M, ((A₁s s).card : ℝ) * ((A₂s s).card : ℝ) := by
      simp only [L]
      have h1' : iprod (dconv (muSet B₁) (muSet B₂)) (fun x => (dconv (muSet A) (muSet A) x) ^ p) =
          iprod (dconv (muSet B₁) (muSet B₂)) (fun x => (dconv (muSet A) (muSet A) x) ^ p * 1) := by
        congr 1; ext x; ring
      rw [h1', h1]
      congr 1; apply Finset.sum_congr rfl; intro s _; exact hsum1 s
    have h2 : ∑ s : Fin p → ZMod M, w₁ s * w₂ s =
        (∑ s : Fin p → ZMod M, ((A₁s s).card : ℝ) * ((A₂s s).card : ℝ)) /
          ((B₁.card : ℝ) * (B₂.card : ℝ)) := by
      rw [sum_div_eq]; apply Finset.sum_congr rfl; intro s _; simp only [w₁, w₂]; ring
    rw [h2, hL']
    set SumCard : ℝ := ∑ s : Fin p → ZMod M, ((A₁s s).card : ℝ) * ((A₂s s).card : ℝ)
    have hMp : (M : ℝ) ^ p ≠ 0 := pow_ne_zero p (ne_of_gt hM)
    have hα2p : α ^ (2 * p) ≠ 0 := pow_ne_zero (2 * p) (ne_of_gt hα_pos)
    field_simp
  have hsum_w : ∀ (B : Finset (ZMod M)), B.Nonempty →
      (∑ s : Fin p → ZMod M, ((B.filter (fun b => ∀ i : Fin p, b - s i ∈ A)).card : ℝ) /
        (B.card : ℝ)) / (M : ℝ) ^ p = α ^ p := by
    intro B hB
    have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    have h1 : ∑ s : Fin p → ZMod M,
        ((B.filter (fun b => ∀ i : Fin p, b - s i ∈ A)).card : ℝ) =
        ∑ b ∈ B, ∑ s : Fin p → ZMod M, ∏ i : Fin p, indSet A (b - s i) := by
      trans ∑ s : Fin p → ZMod M, ∑ b ∈ B, ∏ i : Fin p, indSet A (b - s i)
      · apply Finset.sum_congr rfl; intro s _
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl; intro b _
        split_ifs with hall
        · rw [Nat.cast_one]
          exact (Finset.prod_eq_one (fun i _ => by simp [indSet, hall i])).symm
        · rw [Nat.cast_zero]
          push Not at hall; rcases hall with ⟨i, hi⟩
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indSet, hi])).symm
      · rw [Finset.sum_comm]
    have h2 : ∀ b ∈ B, (∑ s : Fin p → ZMod M, ∏ i : Fin p, indSet A (b - s i)) =
        (A.card : ℝ) ^ p := by
      intro b _
      rw [sum_pi_prod_eq_pow p (fun t => indSet A (b - t))]
      congr 1
      have heq := Fintype.sum_equiv (Equiv.subLeft b)
        (fun t : ZMod M => indSet A (b - t)) (fun u : ZMod M => indSet A u)
        (fun t => rfl)
      rw [heq]
      simp [indSet, Finset.sum_ite_mem]
    rw [← sum_div_eq, h1, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (ne_of_gt hBc), ← div_pow]
  have hmean_w1 : (∑ s : Fin p → ZMod M, w₁ s) / (M : ℝ) ^ p = α ^ p := hsum_w B₁ hB₁
  have hmean_w2 : (∑ s : Fin p → ZMod M, w₂ s) / (M : ℝ) ^ p = α ^ p := hsum_w B₂ hB₂
  -- Good set `G := {s : K₀^2 ≤ w₁ s * w₂ s}` with `K₀ = (1/4) * α^p * L`
  set K₀ : ℝ := (1 / 4 : ℝ) * α ^ p * L
  have hK₀_pos : 0 < K₀ := by positivity
  set Good : Finset (Fin p → ZMod M) := Finset.univ.filter (fun s => K₀ ^ 2 ≤ w₁ s * w₂ s)
  have hbad_le : (∑ s : Fin p → ZMod M, if s ∉ Good then w₁ s * w₂ s else 0) / (M : ℝ) ^ p ≤
      (1 / 4 : ℝ) * (α ^ (2 * p) * L) := by
    have hpt : ∀ s : Fin p → ZMod M,
        (if s ∉ Good then w₁ s * w₂ s else 0) ≤ (K₀ / 2) * (w₁ s + w₂ s) := by
      intro s
      have hw1_nn : 0 ≤ w₁ s := div_nonneg (Nat.cast_nonneg _) (le_of_lt hB₁c)
      have hw2_nn : 0 ≤ w₂ s := div_nonneg (Nat.cast_nonneg _) (le_of_lt hB₂c)
      by_cases hs : s ∈ Good
      · simp only [hs, not_true_eq_false, ↓reduceIte]; positivity
      · simp only [hs, not_false_eq_true, ↓reduceIte]
        have hlt : w₁ s * w₂ s < K₀ ^ 2 := by
          simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hs
          exact hs
        have hsq : (w₁ s * w₂ s) ^ 2 ≤ (K₀ * ((w₁ s + w₂ s) / 2)) ^ 2 := by
          have ham : 4 * (w₁ s * w₂ s) ≤ (w₁ s + w₂ s) ^ 2 := by nlinarith [sq_nonneg (w₁ s - w₂ s)]
          have h1 : (w₁ s * w₂ s) ^ 2 ≤ K₀ ^ 2 * (w₁ s * w₂ s) := by
            have hnn : 0 ≤ w₁ s * w₂ s := mul_nonneg hw1_nn hw2_nn
            nlinarith
          have h2 : K₀ ^ 2 * (w₁ s * w₂ s) ≤ K₀ ^ 2 * ((w₁ s + w₂ s) / 2) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg K₀); linarith
          calc (w₁ s * w₂ s) ^ 2 ≤ K₀ ^ 2 * ((w₁ s + w₂ s) / 2) ^ 2 := le_trans h1 h2
            _ = (K₀ * ((w₁ s + w₂ s) / 2)) ^ 2 := by ring
        have habs : w₁ s * w₂ s ≤ K₀ * ((w₁ s + w₂ s) / 2) := by
          nlinarith [mul_nonneg hw1_nn hw2_nn, show 0 ≤ K₀ * ((w₁ s + w₂ s) / 2) by positivity]
        linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpt s)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum (pow_nonneg (le_of_lt hM) p)
    rw [mul_div_assoc, add_div, hmean_w1, hmean_w2] at hdiv
    have hrhs : (K₀ / 2) * (α ^ p + α ^ p) = (1 / 4 : ℝ) * (α ^ (2 * p) * L) := by
      simp only [K₀]; rw [two_mul, pow_add]; ring
    linarith
  have hgood_ge : (1 / 2 : ℝ) * (∑ s : Fin p → ZMod M, w₁ s * w₂ s) ≤
      ∑ s ∈ Good, w₁ s * w₂ s := by
    have hpart : ∑ s : Fin p → ZMod M, w₁ s * w₂ s =
        (∑ s ∈ Good, w₁ s * w₂ s) +
        ∑ s : Fin p → ZMod M, if s ∉ Good then w₁ s * w₂ s else 0 := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun s => s ∈ Good) (f := fun s => w₁ s * w₂ s)).symm
      rw [hsplit]
      congr 1
      · apply Finset.sum_congr _ (fun _ _ => rfl); ext s; simp
      · rw [Finset.sum_filter]
    have hMp_pos : (0 : ℝ) < (M : ℝ) ^ p := pow_pos hM p
    have hS_nn : 0 ≤ ∑ s : Fin p → ZMod M, w₁ s * w₂ s :=
      Finset.sum_nonneg (fun s _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hB₁c))
        (div_nonneg (Nat.cast_nonneg _) (le_of_lt hB₂c)))
    have hbad' : ∑ s : Fin p → ZMod M, (if s ∉ Good then w₁ s * w₂ s else 0) ≤
        (1 / 4 : ℝ) * (∑ s : Fin p → ZMod M, w₁ s * w₂ s) := by
      have h1 := (div_le_iff₀ hMp_pos).mp hbad_le
      have h2 := (div_eq_iff (ne_of_gt hMp_pos)).mp hsum_w12
      linarith
    linarith
  -- Compare `∑_{s ∈ Good} g(s)` with `2 * η * ∑_{s ∈ Good} w₁ s * w₂ s`
  let g_s : (Fin p → ZMod M) → ℝ := fun s =>
    (∑ b₁ ∈ A₁s s, ∑ b₂ ∈ A₂s s, f (b₁ - b₂)) / ((B₁.card : ℝ) * (B₂.card : ℝ))
  have hsum_g : ∑ s : Fin p → ZMod M, g_s s = η * ∑ s : Fin p → ZMod M, w₁ s * w₂ s := by
    have h1 := hident f
    have hMp : (M : ℝ) ^ p ≠ 0 := pow_ne_zero p (ne_of_gt hM)
    have hα2p : α ^ (2 * p) ≠ 0 := pow_ne_zero (2 * p) (ne_of_gt hα_pos)
    have hsum_w_eq : ∑ s : Fin p → ZMod M, w₁ s * w₂ s = α ^ (2 * p) * L * (M : ℝ) ^ p :=
      (div_eq_iff hMp).mp hsum_w12
    have hg_eq : ∑ s : Fin p → ZMod M, g_s s =
        (∑ s : Fin p → ZMod M, ∑ b₁ ∈ A₁s s, ∑ b₂ ∈ A₂s s, f (b₁ - b₂)) /
          ((B₁.card : ℝ) * (B₂.card : ℝ)) := by
      simp only [g_s, ← sum_div_eq]
    rw [hg_eq, hsum_w_eq]
    have hnum : η * L = iprod (dconv (muSet B₁) (muSet B₂))
        (fun x => (dconv (muSet A) (muSet A) x) ^ p * f x) :=
      div_mul_cancel₀ _ (ne_of_gt hLpos)
    have hnum2 : η * (α ^ (2 * p) * L * (M : ℝ) ^ p) =
        (η * L) * (α ^ (2 * p) * (M : ℝ) ^ p) := by ring
    rw [hnum2, hnum, h1]
    field_simp
  have hsum_good_le : ∑ s ∈ Good, g_s s ≤ 2 * η * ∑ s ∈ Good, w₁ s * w₂ s := by
    have hg_nn : ∀ s, 0 ≤ g_s s := fun s =>
      div_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hf _)))
        (mul_nonneg (le_of_lt hB₁c) (le_of_lt hB₂c))
    have hsub : ∑ s ∈ Good, g_s s ≤ ∑ s : Fin p → ZMod M, g_s s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good) (fun s _ _ => hg_nn s)
    have hη_nn : 0 ≤ η := by
      apply div_nonneg _ (le_of_lt hLpos)
      apply avg_nonneg; intro x
      apply mul_nonneg (dconv_nonneg (muSet_nonneg B₁) (muSet_nonneg B₂) x)
      exact mul_nonneg (pow_nonneg (dconv_nonneg (muSet_nonneg A) (muSet_nonneg A) x) p) (hf x)
    linarith [mul_le_mul_of_nonneg_left hgood_ge (show 0 ≤ 2 * η by positivity)]
  have hgood_ne : Good.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hgood_ge
    have hMp : (M : ℝ) ^ p ≠ 0 := pow_ne_zero p (ne_of_gt hM)
    have hpos : 0 < ∑ s : Fin p → ZMod M, w₁ s * w₂ s := by
      rw [(div_eq_iff hMp).mp hsum_w12]; positivity
    linarith
  have hex : ∃ s ∈ Good, g_s s ≤ 2 * η * (w₁ s * w₂ s) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hgood_ne hall
    rw [← Finset.mul_sum] at hlt
    linarith
  rcases hex with ⟨s, hs_good, hs_le⟩
  have hs_K : K₀ ^ 2 ≤ w₁ s * w₂ s := (Finset.mem_filter.mp hs_good).2
  have hw1_le1 : w₁ s ≤ 1 := by
    rw [div_le_one hB₁c]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ B₁)
  have hw2_le1 : w₂ s ≤ 1 := by
    rw [div_le_one hB₂c]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ B₂)
  have hw1_ge : K₀ ^ 2 ≤ w₁ s := by
    have hw1_nn : 0 ≤ w₁ s := div_nonneg (Nat.cast_nonneg _) (le_of_lt hB₁c)
    nlinarith
  have hw2_ge : K₀ ^ 2 ≤ w₂ s := by
    have hw2_nn : 0 ≤ w₂ s := div_nonneg (Nat.cast_nonneg _) (le_of_lt hB₂c)
    nlinarith
  have hA₁_ne : (A₁s s).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : w₁ s = 0 := by simp [w₁, hemp]
    nlinarith [sq_pos_of_pos hK₀_pos]
  have hA₂_ne : (A₂s s).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : w₂ s = 0 := by simp [w₂, hemp]
    nlinarith [sq_pos_of_pos hK₀_pos]
  have hK₀_sq : K₀ ^ 2 = (1 / 16 : ℝ) * α ^ (2 * p) * L ^ 2 := by
    simp only [K₀]; rw [mul_pow, mul_pow, ← pow_mul, mul_comm p 2]; norm_num
  refine ⟨A₁s s, A₂s s, Finset.filter_subset _ B₁, Finset.filter_subset _ B₂,
    hA₁_ne, hA₂_ne, ?_, by linarith, by linarith⟩
  have hiprod : iprod (dconv (muSet (A₁s s)) (muSet (A₂s s))) f =
      g_s s / (w₁ s * w₂ s) := by
    have hA₁c : (0 : ℝ) < (A₁s s).card := by exact_mod_cast hA₁_ne.card_pos
    have hA₂c : (0 : ℝ) < (A₂s s).card := by exact_mod_cast hA₂_ne.card_pos
    rw [iprod_dconv_muSet (A₁s s) (A₂s s) hA₁_ne hA₂_ne f]
    simp only [g_s, w₁, w₂]
    have hdiv_alg : ∀ x a b c d : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
        (1 / (a * b)) * x = (x / (c * d)) / ((a / c) * (b / d)) := by
      intro x a b c d ha hb hc hd; field_simp
    exact hdiv_alg _ _ _ _ _ (ne_of_gt hA₁c) (ne_of_gt hA₂c) (ne_of_gt hB₁c) (ne_of_gt hB₂c)
  rw [hiprod]
  exact (div_le_iff₀ (lt_of_lt_of_le (sq_pos_of_pos hK₀_pos) hs_K)).mpr hs_le

/-- Lemma 8 (Sifting to a large-density set `S`), specialized to `ε = 1/32`. -/
private lemma sifting_large_set {M : ℕ} [NeZero M] (B₁ B₂ A : Finset (ZMod M))
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (hA : A.Nonempty)
    {p : ℕ} (hp : 1 ≤ p) {R : ℝ} (hR : 0 < R)
    (hnorm : ((1 + 1 / 32 : ℝ) * R) ^ p ≤
      iprod (dconv (muSet B₁) (muSet B₂)) (fun x => (dconv (muSet A) (muSet A) x) ^ p)) :
    let S := Finset.univ.filter (fun x : ZMod M =>
      (1 + 1 / 64 : ℝ) * R ≤ dconv (muSet A) (muSet A) x)
    ∃ A₁ A₂ : Finset (ZMod M), A₁ ⊆ B₁ ∧ A₂ ⊆ B₂ ∧ A₁.Nonempty ∧ A₂.Nonempty ∧
      (1 - 1 / 128 : ℝ) ≤ iprod (dconv (muSet A₁) (muSet A₂)) (indSet S) ∧
      (1 / 16 : ℝ) * (((A.card : ℝ) / (M : ℝ)) * R) ^ (2 * max p 600) ≤
        (A₁.card : ℝ) / (B₁.card : ℝ) ∧
      (1 / 16 : ℝ) * (((A.card : ℝ) / (M : ℝ)) * R) ^ (2 * max p 600) ≤
        (A₂.card : ℝ) / (B₂.card : ℝ) := by
  intro S
  set p₁ : ℕ := max p 600
  have hμ_nn : ∀ x, 0 ≤ dconv (muSet B₁) (muSet B₂) x :=
    dconv_nonneg (muSet_nonneg B₁) (muSet_nonneg B₂)
  have hμ_avg : avg (dconv (muSet B₁) (muSet B₂)) = 1 := by
    rw [avg_dconv, avg_muSet hB₁, avg_muSet hB₂, mul_one]
  have hL : ((1 + 1 / 32 : ℝ) * R) ^ p₁ ≤
      iprod (dconv (muSet B₁) (muSet B₂)) (fun x => (dconv (muSet A) (muSet A) x) ^ p₁) :=
    lp_mono_avg hμ_nn hμ_avg (dconv_nonneg (muSet_nonneg A) (muSet_nonneg A))
      (by positivity) hp (le_max_left p 600) hnorm
  have hLpos : 0 < iprod (dconv (muSet B₁) (muSet B₂))
      (fun x => (dconv (muSet A) (muSet A) x) ^ p₁) :=
    lt_of_lt_of_le (by positivity) hL
  obtain ⟨A₁, A₂, hsub1, hsub2, hne1, hne2, hbound, hd1, hd2⟩ :=
    sifting_drc B₁ B₂ A hB₁ hB₂ hA p₁ (indSet (Finset.univ \ S))
      (indSet_nonneg _) hLpos
  refine ⟨A₁, A₂, hsub1, hsub2, hne1, hne2, ?_, ?_, ?_⟩
  · have hcompl : iprod (dconv (muSet A₁) (muSet A₂)) (indSet S) +
        iprod (dconv (muSet A₁) (muSet A₂)) (indSet (Finset.univ \ S)) = 1 := by
      have h1 : ∀ x : ZMod M, indSet S x + indSet (Finset.univ \ S) x = 1 := by
        intro x; unfold indSet
        by_cases hx : x ∈ S <;> simp [hx]
      have h2 : iprod (dconv (muSet A₁) (muSet A₂)) (indSet S) +
          iprod (dconv (muSet A₁) (muSet A₂)) (indSet (Finset.univ \ S)) =
          avg (dconv (muSet A₁) (muSet A₂)) := by
        unfold iprod; rw [← avg_add]
        congr 1; ext x; rw [← mul_add, h1 x, mul_one]
      rw [h2, avg_dconv, avg_muSet hne1, avg_muSet hne2, mul_one]
    have hnum : iprod (dconv (muSet B₁) (muSet B₂))
        (fun x => (dconv (muSet A) (muSet A) x) ^ p₁ * indSet (Finset.univ \ S) x) ≤
        ((1 + 1 / 64 : ℝ) * R) ^ p₁ := by
      have hpt : ∀ x : ZMod M,
          dconv (muSet B₁) (muSet B₂) x *
            ((dconv (muSet A) (muSet A) x) ^ p₁ * indSet (Finset.univ \ S) x) ≤
          ((1 + 1 / 64 : ℝ) * R) ^ p₁ * dconv (muSet B₁) (muSet B₂) x := by
        intro x
        by_cases hx : x ∈ S
        · have : indSet (Finset.univ \ S) x = 0 := by simp [indSet, hx]
          rw [this, mul_zero, mul_zero]
          exact mul_nonneg (by positivity) (hμ_nn x)
        · have : indSet (Finset.univ \ S) x = 1 := by simp [indSet, hx]
          rw [this, mul_one, mul_comm]
          have hlt : dconv (muSet A) (muSet A) x < (1 + 1 / 64 : ℝ) * R := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
            exact hx
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (dconv_nonneg (muSet_nonneg A) (muSet_nonneg A) x) (le_of_lt hlt) p₁)
            (hμ_nn x)
      calc iprod (dconv (muSet B₁) (muSet B₂))
            (fun x => (dconv (muSet A) (muSet A) x) ^ p₁ * indSet (Finset.univ \ S) x)
          ≤ avg (fun x => ((1 + 1 / 64 : ℝ) * R) ^ p₁ * dconv (muSet B₁) (muSet B₂) x) :=
            avg_mono hpt
        _ = ((1 + 1 / 64 : ℝ) * R) ^ p₁ := by rw [avg_mul_left, hμ_avg, mul_one]
    have hratio : ((1 + 1 / 64 : ℝ) * R) ^ p₁ / ((1 + 1 / 32 : ℝ) * R) ^ p₁ ≤ 1 / 256 := by
      have hdiv : ((1 + 1 / 64 : ℝ) * R) ^ p₁ / ((1 + 1 / 32 : ℝ) * R) ^ p₁ =
          (65 / 66 : ℝ) ^ p₁ := by
        rw [← div_pow]; congr 1; field_simp; ring
      rw [hdiv]
      have hp1_ge : 65 * 9 ≤ p₁ := le_trans (by norm_num) (le_max_right p 600)
      have h1 : (65 / 66 : ℝ) ^ p₁ ≤ ((65 / 66 : ℝ) ^ 65) ^ 9 := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hp1_ge
      have hbern : (2 : ℝ) ≤ (66 / 65 : ℝ) ^ 65 := by
        have htmp := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 65 by norm_num) 65
        have hnum : (1 : ℝ) + (65 : ℕ) * (1 / 65) = 2 := by norm_num
        have hbase : (1 : ℝ) + 1 / 65 = 66 / 65 := by norm_num
        rwa [hnum, hbase] at htmp
      have h2 : (512 : ℝ) ≤ ((66 / 65 : ℝ) ^ 65) ^ 9 := by
        calc (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
          _ ≤ ((66 / 65 : ℝ) ^ 65) ^ 9 := pow_le_pow_left₀ (by norm_num) hbern 9
      have h3 : ((65 / 66 : ℝ) ^ 65) ^ 9 ≤ 1 / 512 := by
        have hinv_eq : ((65 / 66 : ℝ) ^ 65) ^ 9 = (((66 / 65 : ℝ) ^ 65) ^ 9)⁻¹ := by
          rw [← inv_pow, ← inv_pow, inv_div]
        rw [hinv_eq, one_div]
        exact inv_anti₀ (by norm_num) h2
      exact le_trans h1 (le_trans h3 (by norm_num))
    have hdiv_le : iprod (dconv (muSet B₁) (muSet B₂))
        (fun x => (dconv (muSet A) (muSet A) x) ^ p₁ * indSet (Finset.univ \ S) x) /
        iprod (dconv (muSet B₁) (muSet B₂)) (fun x => (dconv (muSet A) (muSet A) x) ^ p₁) ≤
        1 / 256 := by
      have h1 := div_le_div_of_nonneg_right hnum (le_of_lt hLpos)
      have h2 : ((1 + 1 / 64 : ℝ) * R) ^ p₁ /
          iprod (dconv (muSet B₁) (muSet B₂)) (fun x => (dconv (muSet A) (muSet A) x) ^ p₁) ≤
          ((1 + 1 / 64 : ℝ) * R) ^ p₁ / ((1 + 1 / 32 : ℝ) * R) ^ p₁ :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hL
      linarith
    linarith
  · have hRpow : R ^ (2 * p₁) ≤
        (iprod (dconv (muSet B₁) (muSet B₂))
          (fun x => (dconv (muSet A) (muSet A) x) ^ p₁)) ^ 2 := by
      have h1 : R ^ p₁ ≤ ((1 + 1 / 32 : ℝ) * R) ^ p₁ :=
        pow_le_pow_left₀ (le_of_lt hR) (by linarith) p₁
      have h2 := pow_le_pow_left₀ (by positivity) (le_trans h1 hL) 2
      rwa [← pow_mul, mul_comm p₁ 2] at h2
    have hmul : (((A.card : ℝ) / (M : ℝ)) * R) ^ (2 * p₁) =
        ((A.card : ℝ) / (M : ℝ)) ^ (2 * p₁) * R ^ (2 * p₁) := mul_pow _ _ _
    rw [hmul]
    have hnn : 0 ≤ (1 / 16 : ℝ) * ((A.card : ℝ) / (M : ℝ)) ^ (2 * p₁) := by positivity
    nlinarith
  · have hRpow : R ^ (2 * p₁) ≤
        (iprod (dconv (muSet B₁) (muSet B₂))
          (fun x => (dconv (muSet A) (muSet A) x) ^ p₁)) ^ 2 := by
      have h1 : R ^ p₁ ≤ ((1 + 1 / 32 : ℝ) * R) ^ p₁ :=
        pow_le_pow_left₀ (le_of_lt hR) (by linarith) p₁
      have h2 := pow_le_pow_left₀ (by positivity) (le_trans h1 hL) 2
      rwa [← pow_mul, mul_comm p₁ 2] at h2
    have hmul : (((A.card : ℝ) / (M : ℝ)) * R) ^ (2 * p₁) =
        ((A.card : ℝ) / (M : ℝ)) ^ (2 * p₁) * R ^ (2 * p₁) := mul_pow _ _ _
    rw [hmul]
    have hnn : 0 ≤ (1 / 16 : ℝ) * ((A.card : ℝ) / (M : ℝ)) ^ (2 * p₁) := by positivity
    nlinarith

/-! ## Section 4A: Bohr Sets, Cardinality Bounds, Regularity (Lemma 25), and Narrowing (Lemma 16) -/

/-- Character distance `‖χ_γ(x) - 1‖` on `ZMod M`. -/
private noncomputable def chiDist {M : ℕ} [NeZero M] (γ x : ZMod M) : ℝ :=
  ‖zchar γ x - 1‖

private lemma chiDist_nonneg {M : ℕ} [NeZero M] (γ x : ZMod M) : 0 ≤ chiDist γ x :=
  norm_nonneg _

private lemma chiDist_le_two {M : ℕ} [NeZero M] (γ x : ZMod M) : chiDist γ x ≤ 2 := by
  unfold chiDist
  calc ‖zchar γ x - 1‖ ≤ ‖zchar γ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_zchar, norm_one]; norm_num

private lemma chiDist_zero {M : ℕ} [NeZero M] (γ : ZMod M) : chiDist γ 0 = 0 := by
  simp [chiDist, zchar_zero_right]

private lemma chiDist_neg {M : ℕ} [NeZero M] (γ x : ZMod M) : chiDist γ (-x) = chiDist γ x := by
  unfold chiDist
  rw [zchar_neg_right, Complex.star_def]
  have h1 : (starRingEnd ℂ) (zchar γ x) - 1 = (starRingEnd ℂ) (zchar γ x - 1) := by
    simp
  rw [h1, Complex.norm_conj]

private lemma chiDist_add_le {M : ℕ} [NeZero M] (γ x y : ZMod M) :
    chiDist γ (x + y) ≤ chiDist γ x + chiDist γ y := by
  unfold chiDist
  rw [zchar_add_right]
  have h : zchar γ x * zchar γ y - 1 = zchar γ x * (zchar γ y - 1) + (zchar γ x - 1) := by ring
  rw [h]
  calc ‖zchar γ x * (zchar γ y - 1) + (zchar γ x - 1)‖
      ≤ ‖zchar γ x * (zchar γ y - 1)‖ + ‖zchar γ x - 1‖ := norm_add_le _ _
    _ = ‖zchar γ y - 1‖ + ‖zchar γ x - 1‖ := by rw [norm_mul, norm_zchar, one_mul]
    _ = ‖zchar γ x - 1‖ + ‖zchar γ y - 1‖ := add_comm _ _

private lemma chiDist_sub_le {M : ℕ} [NeZero M] (γ x y : ZMod M) :
    chiDist γ (x - y) ≤ chiDist γ x + chiDist γ y := by
  rw [sub_eq_add_neg, ← chiDist_neg γ y]
  exact chiDist_add_le γ x (-y)

private lemma chiDist_sub_eq_norm_sub {M : ℕ} [NeZero M] (γ x y : ZMod M) :
    chiDist γ (x - y) = ‖zchar γ x - zchar γ y‖ := by
  unfold chiDist
  have h : zchar γ x - zchar γ y = zchar γ y * (zchar γ (x - y) - 1) := by
    rw [mul_sub, mul_one, ← zchar_add_right, add_sub_cancel]
  rw [h, norm_mul, norm_zchar, one_mul]

private lemma complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z.re| + |z.im|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : z.re * z.re = |z.re| ^ 2 := by rw [sq_abs, sq]
    have h2 : z.im * z.im = |z.im| ^ 2 := by rw [sq_abs, sq]
    have hnn : 0 ≤ |z.re| * |z.im| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  nlinarith [norm_nonneg z, abs_nonneg z.re, abs_nonneg z.im]

/-- Multiplicative inverse of `2` in `ZMod M` for odd `M`. -/
private def inv2 (M : ℕ) : ZMod M := (((M + 1) / 2 : ℕ) : ZMod M)

private lemma two_mul_inv2 {M : ℕ} (hodd : Odd M) : (2 : ZMod M) * inv2 M = 1 := by
  rcases hodd with ⟨k, rfl⟩
  unfold inv2
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  have hnat : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
      (((2 * k + 1) + 1 : ℕ) : ZMod (2 * k + 1)) := by
    push_cast; ring
  rw [hnat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma inv2_mul_two {M : ℕ} (hodd : Odd M) : inv2 M * (2 : ZMod M) = 1 := by
  rw [mul_comm, two_mul_inv2 hodd]

/-- A Bohr set `Bohr(Γ, ρ)` in `ZMod M`, carrying its frequency set `Γ` and radius `ρ > 0`. -/
private structure BohrSet (M : ℕ) [NeZero M] where
  Γ : Finset (ZMod M)
  ρ : ℝ
  hρ : 0 < ρ

/-- Ball of radius `t * B.ρ` for a Bohr set `B` (works for any real `t`). -/
private noncomputable def BohrSet.ball {M : ℕ} [NeZero M] (B : BohrSet M) (t : ℝ) :
    Finset (ZMod M) :=
  Finset.univ.filter (fun x => ∀ γ ∈ B.Γ, chiDist γ x ≤ t * B.ρ)

private noncomputable def BohrSet.carrier {M : ℕ} [NeZero M] (B : BohrSet M) : Finset (ZMod M) :=
  B.ball 1

private def BohrSet.rk {M : ℕ} [NeZero M] (B : BohrSet M) : ℕ :=
  max B.Γ.card 1

private lemma BohrSet.rk_pos {M : ℕ} [NeZero M] (B : BohrSet M) : 1 ≤ B.rk :=
  le_max_right _ _

private lemma BohrSet.card_le_rk {M : ℕ} [NeZero M] (B : BohrSet M) : B.Γ.card ≤ B.rk :=
  le_max_left _ _

private noncomputable def BohrSet.dilate {M : ℕ} [NeZero M] (B : BohrSet M) (κ : ℝ)
    (hκ : 0 < κ) : BohrSet M :=
  ⟨B.Γ, κ * B.ρ, mul_pos hκ B.hρ⟩

private lemma BohrSet.dilate_ball {M : ℕ} [NeZero M] (B : BohrSet M) {κ : ℝ} (hκ : 0 < κ)
    (t : ℝ) : (B.dilate κ hκ).ball t = B.ball (t * κ) := by
  ext x
  unfold BohrSet.ball BohrSet.dilate
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_assoc]

private lemma BohrSet.dilate_carrier {M : ℕ} [NeZero M] (B : BohrSet M) {κ : ℝ} (hκ : 0 < κ) :
    (B.dilate κ hκ).carrier = B.ball κ := by
  simp only [BohrSet.carrier, BohrSet.dilate_ball, one_mul]

private lemma BohrSet.zero_mem_ball {M : ℕ} [NeZero M] (B : BohrSet M) {t : ℝ} (ht : 0 ≤ t) :
    (0 : ZMod M) ∈ B.ball t := by
  simp only [BohrSet.ball, Finset.mem_filter, Finset.mem_univ, true_and]
  intro γ _
  rw [chiDist_zero]
  exact mul_nonneg ht (le_of_lt B.hρ)

private lemma BohrSet.ball_nonempty {M : ℕ} [NeZero M] (B : BohrSet M) {t : ℝ} (ht : 0 ≤ t) :
    (B.ball t).Nonempty := ⟨0, B.zero_mem_ball ht⟩

private lemma BohrSet.carrier_nonempty {M : ℕ} [NeZero M] (B : BohrSet M) : B.carrier.Nonempty :=
  B.ball_nonempty (by norm_num)

private lemma BohrSet.ball_mono {M : ℕ} [NeZero M] (B : BohrSet M) {a b : ℝ} (hab : a ≤ b) :
    B.ball a ⊆ B.ball b := by
  intro x hx
  simp only [BohrSet.ball, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro γ hγ
  exact le_trans (hx γ hγ) (mul_le_mul_of_nonneg_right hab (le_of_lt B.hρ))

private lemma BohrSet.neg_mem_ball {M : ℕ} [NeZero M] (B : BohrSet M) {t : ℝ} {x : ZMod M}
    (hx : x ∈ B.ball t) : -x ∈ B.ball t := by
  simp only [BohrSet.ball, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro γ hγ; rw [chiDist_neg]; exact hx γ hγ

private lemma BohrSet.add_mem_ball {M : ℕ} [NeZero M] (B : BohrSet M) {a b : ℝ} {x y : ZMod M}
    (hx : x ∈ B.ball a) (hy : y ∈ B.ball b) : x + y ∈ B.ball (a + b) := by
  simp only [BohrSet.ball, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
  intro γ hγ
  calc chiDist γ (x + y) ≤ chiDist γ x + chiDist γ y := chiDist_add_le γ x y
    _ ≤ a * B.ρ + b * B.ρ := add_le_add (hx γ hγ) (hy γ hγ)
    _ = (a + b) * B.ρ := by ring

private lemma BohrSet.sub_mem_ball {M : ℕ} [NeZero M] (B : BohrSet M) {a b : ℝ} {x y : ZMod M}
    (hx : x ∈ B.ball a) (hy : y ∈ B.ball b) : x - y ∈ B.ball (a + b) := by
  rw [sub_eq_add_neg]; exact B.add_mem_ball hx (B.neg_mem_ball hy)

/-- `2 · B` as a Bohr set for odd `M`. -/
private noncomputable def BohrSet.mulTwo {M : ℕ} [NeZero M] (B : BohrSet M) : BohrSet M :=
  ⟨B.Γ.image (fun γ => inv2 M * γ), B.ρ, B.hρ⟩

private lemma BohrSet.rk_mulTwo {M : ℕ} [NeZero M] (B : BohrSet M) (hodd : Odd M) :
    B.mulTwo.rk = B.rk := by
  unfold BohrSet.rk BohrSet.mulTwo
  congr 1
  apply Finset.card_image_of_injective
  intro a b hab
  have h1 := congrArg (fun z => (2 : ZMod M) * z) hab
  simp only [← mul_assoc, two_mul_inv2 hodd, one_mul] at h1
  exact h1

private lemma BohrSet.mem_mulTwo_ball_iff {M : ℕ} [NeZero M] (B : BohrSet M)
    (t : ℝ) (y : ZMod M) : y ∈ B.mulTwo.ball t ↔ inv2 M * y ∈ B.ball t := by
  simp only [BohrSet.ball, BohrSet.mulTwo, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · intro h γ hγ
    have h1 := h (inv2 M * γ) ⟨γ, hγ, rfl⟩
    unfold chiDist at h1 ⊢
    have hz : zchar (inv2 M * γ) y = zchar γ (inv2 M * y) := by
      unfold zchar
      have : (inv2 M * γ) * y = γ * (inv2 M * y) := by ring
      rw [this]
    rwa [hz] at h1
  · rintro h _ ⟨γ, hγ, rfl⟩
    have h1 := h γ hγ
    unfold chiDist at h1 ⊢
    have hz : zchar (inv2 M * γ) y = zchar γ (inv2 M * y) := by
      unfold zchar
      have : (inv2 M * γ) * y = γ * (inv2 M * y) := by ring
      rw [this]
    rwa [hz]

private lemma BohrSet.card_mulTwo_ball {M : ℕ} [NeZero M] (B : BohrSet M) (hodd : Odd M)
    (t : ℝ) : (B.mulTwo.ball t).card = (B.ball t).card := by
  refine Finset.card_bij (fun y _ => inv2 M * y) ?_ ?_ ?_
  · intro y hy; exact (B.mem_mulTwo_ball_iff t y).mp hy
  · intro a _ b _ hab
    have h1 := congrArg (fun z => (2 : ZMod M) * z) hab
    simp only [← mul_assoc, two_mul_inv2 hodd, one_mul] at h1
    exact h1
  · intro x hx
    refine ⟨(2 : ZMod M) * x, ?_, ?_⟩
    · rw [B.mem_mulTwo_ball_iff, ← mul_assoc, inv2_mul_two hodd, one_mul]; exact hx
    · rw [← mul_assoc, inv2_mul_two hodd, one_mul]

/-- Regularity of a Bohr set (Definition 24). -/
private def BohrSet.Regular {M : ℕ} [NeZero M] (B : BohrSet M) : Prop :=
  ∀ δ : ℝ, |δ| ≤ 1 / (100 * (B.rk : ℝ)) →
    (1 - 100 * (B.rk : ℝ) * |δ|) * (B.carrier.card : ℝ) ≤ ((B.ball (1 + δ)).card : ℝ) ∧
    ((B.ball (1 + δ)).card : ℝ) ≤ (1 + 100 * (B.rk : ℝ) * |δ|) * (B.carrier.card : ℝ)

private lemma BohrSet.regular_mulTwo {M : ℕ} [NeZero M] {B : BohrSet M} (hodd : Odd M)
    (hreg : B.Regular) : B.mulTwo.Regular := by
  intro δ hδ
  rw [B.rk_mulTwo hodd] at hδ ⊢
  simp only [BohrSet.carrier, B.card_mulTwo_ball hodd]
  exact hreg δ hδ

/-- Lemma 26 (Bohr dilate cardinality lower bound via `Fin K × Fin K` box pigeonhole). -/
private lemma bohr_card_dilate_nat {M : ℕ} [NeZero M] (B : BohrSet M) {κ : ℝ}
    (hκ_pos : 0 < κ) (K : ℕ) (hK : 1 ≤ K) (hK_ge : 4 / κ ≤ (K : ℝ)) :
    (B.carrier.card : ℝ) ≤ ((K : ℝ) ^ (2 * B.Γ.card)) * ((B.ball κ).card : ℝ) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  -- Map `u ∈ [0, 1]` to `Fin K` so equal bins imply `|u - v| ≤ 1 / K`.
  let idx : ℝ → Fin K := fun u => ⟨min (K - 1) (Nat.floor (u * (K : ℝ))), by omega⟩
  have hidx_close : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      idx u = idx v → |u - v| ≤ 1 / (K : ℝ) := by
    intro u v hu0 hu1 hv0 hv1 heq
    have hval : min (K - 1) (Nat.floor (u * (K : ℝ))) =
        min (K - 1) (Nat.floor (v * (K : ℝ))) := congrArg Fin.val heq
    set k : ℕ := min (K - 1) (Nat.floor (u * (K : ℝ)))
    have hrange : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → min (K - 1) (Nat.floor (w * (K : ℝ))) = k →
        (k : ℝ) ≤ w * (K : ℝ) ∧ w * (K : ℝ) ≤ (k : ℝ) + 1 := by
      intro w hw0 hw1 hmin
      by_cases hlt : Nat.floor (w * (K : ℝ)) < K - 1
      · have hk_eq : Nat.floor (w * (K : ℝ)) = k := by
          rw [← hmin]; exact (min_eq_right (le_of_lt hlt)).symm
        constructor
        · rw [← hk_eq]; exact Nat.floor_le (mul_nonneg hw0 (le_of_lt hK_pos))
        · rw [← hk_eq]; exact le_of_lt (Nat.lt_floor_add_one _)
      · push Not at hlt
        have hk_eq : K - 1 = k := by
          rw [← hmin]; exact (min_eq_left hlt).symm
        have h1 : ((K - 1 : ℕ) : ℝ) ≤ (Nat.floor (w * (K : ℝ)) : ℝ) := by exact_mod_cast hlt
        have h2 : (Nat.floor (w * (K : ℝ)) : ℝ) ≤ w * (K : ℝ) :=
          Nat.floor_le (mul_nonneg hw0 (le_of_lt hK_pos))
        have h3 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
          have : (K - 1) + 1 = K := Nat.sub_add_cancel hK
          exact_mod_cast this
        rw [← hk_eq]
        exact ⟨le_trans h1 h2, by nlinarith⟩
    have hu_r := hrange u hu0 hu1 rfl
    have hv_r := hrange v hv0 hv1 hval.symm
    have hdiff : |(u - v) * (K : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hK_pos] at hdiff
    exact (le_div_iff₀ hK_pos).mpr hdiff
  let box : ZMod M → ({γ // γ ∈ B.Γ} → Fin K × Fin K) := fun x γ =>
    (idx (((zchar γ.1 x - 1).re + B.ρ) / (2 * B.ρ)),
     idx (((zchar γ.1 x - 1).im + B.ρ) / (2 * B.ρ)))
  have hfiber_le : ∀ b : {γ // γ ∈ B.Γ} → Fin K × Fin K,
      ((B.carrier.filter (fun x => box x = b)).card : ℝ) ≤ ((B.ball κ).card : ℝ) := by
    intro b
    set F := B.carrier.filter (fun x => box x = b)
    by_cases hF : F.Nonempty
    · rcases hF with ⟨y₀, hy₀⟩
      have hy₀_mem : y₀ ∈ B.carrier := (Finset.mem_filter.mp hy₀).1
      have hy₀_box : box y₀ = b := (Finset.mem_filter.mp hy₀).2
      have hcard : F.card ≤ (B.ball κ).card := by
        refine Finset.card_le_card_of_injOn (fun x => x - y₀) ?_ ?_
        · intro x hx
          have hx_mem : x ∈ B.carrier := (Finset.mem_filter.mp hx).1
          have hx_box : box x = b := (Finset.mem_filter.mp hx).2
          simp only [Finset.mem_coe, BohrSet.ball, Finset.mem_filter, Finset.mem_univ, true_and]
          intro γ hγ
          have hbx := congrFun (hx_box.trans hy₀_box.symm) ⟨γ, hγ⟩
          have hre_eq := congrArg Prod.fst hbx
          have him_eq := congrArg Prod.snd hbx
          have hx_le : ‖zchar γ x - 1‖ ≤ B.ρ := by
            have := (Finset.mem_filter.mp hx_mem).2 γ hγ
            simpa [chiDist, one_mul] using this
          have hy_le : ‖zchar γ y₀ - 1‖ ≤ B.ρ := by
            have := (Finset.mem_filter.mp hy₀_mem).2 γ hγ
            simpa [chiDist, one_mul] using this
          have h2ρ : 0 < 2 * B.ρ := by linarith [B.hρ]
          have hre_u0 : 0 ≤ ((zchar γ x - 1).re + B.ρ) / (2 * B.ρ) := by
            apply div_nonneg _ (le_of_lt h2ρ)
            have := abs_le.mp (le_trans (Complex.abs_re_le_norm _) hx_le)
            linarith
          have hre_u1 : ((zchar γ x - 1).re + B.ρ) / (2 * B.ρ) ≤ 1 := by
            rw [div_le_one h2ρ]
            have := abs_le.mp (le_trans (Complex.abs_re_le_norm _) hx_le)
            linarith
          have hre_v0 : 0 ≤ ((zchar γ y₀ - 1).re + B.ρ) / (2 * B.ρ) := by
            apply div_nonneg _ (le_of_lt h2ρ)
            have := abs_le.mp (le_trans (Complex.abs_re_le_norm _) hy_le)
            linarith
          have hre_v1 : ((zchar γ y₀ - 1).re + B.ρ) / (2 * B.ρ) ≤ 1 := by
            rw [div_le_one h2ρ]
            have := abs_le.mp (le_trans (Complex.abs_re_le_norm _) hy_le)
            linarith
          have him_u0 : 0 ≤ ((zchar γ x - 1).im + B.ρ) / (2 * B.ρ) := by
            apply div_nonneg _ (le_of_lt h2ρ)
            have := abs_le.mp (le_trans (Complex.abs_im_le_norm _) hx_le)
            linarith
          have him_u1 : ((zchar γ x - 1).im + B.ρ) / (2 * B.ρ) ≤ 1 := by
            rw [div_le_one h2ρ]
            have := abs_le.mp (le_trans (Complex.abs_im_le_norm _) hx_le)
            linarith
          have him_v0 : 0 ≤ ((zchar γ y₀ - 1).im + B.ρ) / (2 * B.ρ) := by
            apply div_nonneg _ (le_of_lt h2ρ)
            have := abs_le.mp (le_trans (Complex.abs_im_le_norm _) hy_le)
            linarith
          have him_v1 : ((zchar γ y₀ - 1).im + B.ρ) / (2 * B.ρ) ≤ 1 := by
            rw [div_le_one h2ρ]
            have := abs_le.mp (le_trans (Complex.abs_im_le_norm _) hy_le)
            linarith
          have hdre := hidx_close _ _ hre_u0 hre_u1 hre_v0 hre_v1 hre_eq
          have hdim := hidx_close _ _ him_u0 him_u1 him_v0 him_v1 him_eq
          have hre_sub : |(zchar γ x - zchar γ y₀).re| ≤ 2 * B.ρ / (K : ℝ) := by
            have heq' : ((zchar γ x - 1).re + B.ρ) / (2 * B.ρ) -
                ((zchar γ y₀ - 1).re + B.ρ) / (2 * B.ρ) =
                (zchar γ x - zchar γ y₀).re / (2 * B.ρ) := by
              simp only [Complex.sub_re, Complex.one_re]; ring
            rw [heq', abs_div, abs_of_pos h2ρ] at hdre
            have h1 := (div_le_iff₀ h2ρ).mp hdre
            linarith [show 1 / (K : ℝ) * (2 * B.ρ) = 2 * B.ρ / (K : ℝ) by ring]
          have him_sub : |(zchar γ x - zchar γ y₀).im| ≤ 2 * B.ρ / (K : ℝ) := by
            have heq' : ((zchar γ x - 1).im + B.ρ) / (2 * B.ρ) -
                ((zchar γ y₀ - 1).im + B.ρ) / (2 * B.ρ) =
                (zchar γ x - zchar γ y₀).im / (2 * B.ρ) := by
              simp only [Complex.sub_im, Complex.one_im]; ring
            rw [heq', abs_div, abs_of_pos h2ρ] at hdim
            have h1 := (div_le_iff₀ h2ρ).mp hdim
            linarith [show 1 / (K : ℝ) * (2 * B.ρ) = 2 * B.ρ / (K : ℝ) by ring]
          have h4K : 4 * B.ρ / (K : ℝ) ≤ κ * B.ρ := by
            have h1 : 4 / (K : ℝ) ≤ κ := by
              have h2 := (div_le_iff₀ hκ_pos).mp hK_ge
              exact (div_le_iff₀ hK_pos).mpr (by linarith)
            calc 4 * B.ρ / (K : ℝ) = (4 / (K : ℝ)) * B.ρ := by ring
              _ ≤ κ * B.ρ := mul_le_mul_of_nonneg_right h1 (le_of_lt B.hρ)
          calc chiDist γ (x - y₀) = ‖zchar γ x - zchar γ y₀‖ := chiDist_sub_eq_norm_sub γ x y₀
            _ ≤ |(zchar γ x - zchar γ y₀).re| + |(zchar γ x - zchar γ y₀).im| :=
              complex_norm_le_abs_re_add_abs_im _
            _ ≤ 2 * B.ρ / (K : ℝ) + 2 * B.ρ / (K : ℝ) := add_le_add hre_sub him_sub
            _ = 4 * B.ρ / (K : ℝ) := by ring
            _ ≤ κ * B.ρ := h4K
        · intro x₁ _ x₂ _ hsub
          exact sub_left_injective hsub
      exact_mod_cast hcard
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      simp only [hF, Finset.card_empty, Nat.cast_zero]
      exact Nat.cast_nonneg _
  have hpart : (B.carrier.card : ℝ) =
      ∑ b : {γ // γ ∈ B.Γ} → Fin K × Fin K, ((B.carrier.filter (fun x => box x = b)).card : ℝ) := by
    have hnat : B.carrier.card =
        ∑ b : {γ // γ ∈ B.Γ} → Fin K × Fin K, (B.carrier.filter (fun x => box x = b)).card := by
      have := Finset.card_eq_sum_card_fiberwise (f := box) (s := B.carrier) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      exact this
    exact_mod_cast hnat
  have hcard_box : (Fintype.card ({γ // γ ∈ B.Γ} → Fin K × Fin K) : ℝ) =
      (K : ℝ) ^ (2 * B.Γ.card) := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    push_cast
    rw [← sq, ← pow_mul]
  calc (B.carrier.card : ℝ)
      = ∑ b : {γ // γ ∈ B.Γ} → Fin K × Fin K,
          ((B.carrier.filter (fun x => box x = b)).card : ℝ) := hpart
    _ ≤ ∑ _b : {γ // γ ∈ B.Γ} → Fin K × Fin K, ((B.ball κ).card : ℝ) :=
        Finset.sum_le_sum (fun b _ => hfiber_le b)
    _ = (Fintype.card ({γ // γ ∈ B.Γ} → Fin K × Fin K) : ℝ) * ((B.ball κ).card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((K : ℝ) ^ (2 * B.Γ.card)) * ((B.ball κ).card : ℝ) := by rw [hcard_box]

private lemma bohr_card_dilate {M : ℕ} [NeZero M] (B : BohrSet M) {κ : ℝ}
    (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1) :
    (κ / 5) ^ (2 * B.Γ.card) * (B.carrier.card : ℝ) ≤ ((B.ball κ).card : ℝ) := by
  set K : ℕ := Nat.ceil (4 / κ)
  have h4κ : 4 ≤ 4 / κ := by
    rw [le_div_iff₀ hκ_pos]; linarith
  have hK_ge : 4 / κ ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := by linarith
    exact_mod_cast this
  have hK_le : (K : ℝ) ≤ 5 / κ := by
    have hlt : (K : ℝ) < 4 / κ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / κ := (one_le_div hκ_pos).mpr hκ_le
    linarith [show 4 / κ + 1 / κ = 5 / κ by ring]
  have hnat := bohr_card_dilate_nat B hκ_pos K hK_pos hK_ge
  have hKpow_le : (K : ℝ) ^ (2 * B.Γ.card) ≤ (5 / κ) ^ (2 * B.Γ.card) :=
    pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le _
  have hbound : (B.carrier.card : ℝ) ≤ (5 / κ) ^ (2 * B.Γ.card) * ((B.ball κ).card : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((B.ball κ).card : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hKpow_le hnn
    linarith
  have hinv : (κ / 5) ^ (2 * B.Γ.card) * (5 / κ) ^ (2 * B.Γ.card) = 1 := by
    rw [← mul_pow]; have : κ / 5 * (5 / κ) = 1 := by field_simp
    rw [this, one_pow]
  have hmul := mul_le_mul_of_nonneg_left hbound
    (pow_nonneg (show 0 ≤ κ / 5 by positivity) (2 * B.Γ.card))
  rw [← mul_assoc, hinv, one_mul] at hmul
  exact hmul

private lemma bohr_card_half {M : ℕ} [NeZero M] (B : BohrSet M) :
    (B.carrier.card : ℝ) ≤ (64 : ℝ) ^ B.Γ.card * ((B.ball (1 / 2)).card : ℝ) := by
  have h := bohr_card_dilate_nat B (by norm_num : (0 : ℝ) < 1 / 2) 8 (by norm_num) (by norm_num)
  have h64 : ((8 : ℕ) : ℝ) ^ (2 * B.Γ.card) = (64 : ℝ) ^ B.Γ.card := by
    push_cast; rw [pow_mul]; norm_num
  rwa [h64] at h

private lemma bohr_card_ge_univ {M : ℕ} [NeZero M] (B : BohrSet M) (hρ : B.ρ ≤ 2) :
    (B.ρ / 10) ^ (2 * B.Γ.card) * (M : ℝ) ≤ (B.carrier.card : ℝ) := by
  let B2 : BohrSet M := ⟨B.Γ, 2, by norm_num⟩
  have hB2_univ : B2.carrier = Finset.univ := by
    ext x
    simp only [BohrSet.carrier, BohrSet.ball, B2, Finset.mem_filter, Finset.mem_univ,
      true_and, one_mul, iff_true]
    intro γ _; exact chiDist_le_two γ x
  have hball_eq : B2.ball (B.ρ / 2) = B.carrier := by
    ext x
    simp only [BohrSet.carrier, BohrSet.ball, B2, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmul : B.ρ / 2 * 2 = 1 * B.ρ := by ring
    rw [hmul]
  have h := bohr_card_dilate B2 (div_pos B.hρ (show (0 : ℝ) < 2 by norm_num))
    ((div_le_one (show (0 : ℝ) < 2 by norm_num)).mpr hρ)
  rw [hB2_univ, hball_eq, Finset.card_univ, ZMod.card] at h
  have hrat : (B.ρ / 2) / 5 = B.ρ / 10 := by ring
  simpa [B2, hrat] using h

/-- Step-function 1D maximal inequality (core of Lemma 25, zero measure theory). -/
private lemma step_fn_exists_good_point {n : ℕ} (hn : 1 ≤ n)
    (p : Fin (n + 1) → ℝ) (C : Fin n → ℝ) (Cend : ℝ)
    (hp_strict : ∀ i : Fin n, p i.castSucc < p i.succ)
    (hC_mono : ∀ i j : Fin n, i ≤ j → C i ≤ C j)
    (hC_end : ∀ i : Fin n, C i ≤ Cend)
    {c : ℝ} (hc : 0 < c)
    {a b : ℝ} (ha : ∃ ia : Fin (n + 1), p ia = a) (hb : ∃ ib : Fin (n + 1), p ib = b)
    (hbound : 2 * (Cend - C ⟨0, by omega⟩) < c * (b - a)) :
    ∃ (i : Fin n) (t : ℝ), a ≤ p i.castSucc ∧ p i.succ ≤ b ∧
      p i.castSucc < t ∧ t < p i.succ ∧
      (∀ j : Fin n, i < j → C j - c * p j.castSucc ≤ C i - c * t) ∧
      Cend - c * p (Fin.last n) ≤ C i - c * t ∧
      (∀ j : Fin n, j < i → C i - c * t ≤ C j - c * p j.succ) := by
  -- Backward recursion `M` for right-maximal envelope (indexed `k : ℕ` from `n` down to `0`).
  have hp_mono : ∀ u v : Fin (n + 1), u ≤ v → p u ≤ p v := by
    intro u v huv
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv
    induction d generalizing v with
    | zero =>
      have : u = v := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      have hlt : u.1 + d < n := by omega
      let w : Fin (n + 1) := ⟨u.1 + d, by omega⟩
      have hw : u ≤ w := by show u.1 ≤ u.1 + d; omega
      have h1 := ih w hw rfl
      have h2 := hp_strict ⟨u.1 + d, hlt⟩
      have h3 : (⟨u.1 + d, hlt⟩ : Fin n).succ = v := Fin.ext (by simp [Fin.succ]; omega)
      rw [h3] at h2
      exact le_trans h1 (le_of_lt h2)
  -- Define `M : ℕ → ℝ` backwards via `Mrev (k) = M (n - k)`.
  let Mrev : ℕ → ℝ := Nat.rec (Cend - c * p (Fin.last n)) (fun k prev =>
    if h : n - (k + 1) < n then
      max prev (C ⟨n - (k + 1), h⟩ - c * p ⟨n - (k + 1), by omega⟩)
    else prev)
  let M : ℕ → ℝ := fun i => Mrev (n - i)
  have hM_last : M n = Cend - c * p (Fin.last n) := by simp [M, Mrev]
  have hM_step : ∀ i : Fin n,
      M i.1 = max (M (i.1 + 1)) (C i - c * p i.castSucc) := by
    intro i
    have hsub : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
    have hback : n - ((n - (i.1 + 1)) + 1) = i.1 := by omega
    simp only [M]
    rw [hsub]
    dsimp only [Mrev]
    have hlt : n - ((n - (i.1 + 1)) + 1) < n := by omega
    simp only [hlt, ↓reduceDIte]
    congr 1
    have hfi : (⟨n - ((n - (i.1 + 1)) + 1), hlt⟩ : Fin n) = i := Fin.ext hback
    have hfp : (⟨n - ((n - (i.1 + 1)) + 1), by omega⟩ : Fin (n + 1)) = i.castSucc :=
      Fin.ext hback
    rw [hfi, hfp]
  have hM_ge_end : ∀ k : ℕ, k ≤ n → Cend - c * p (Fin.last n) ≤ M k := by
    intro k hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    induction d generalizing k with
    | zero =>
      have : k = n := by omega
      subst this; rw [hM_last]
    | succ d ih =>
      have hlt : k < n := by omega
      have h1 := ih (k + 1) (by omega) (by omega)
      rw [hM_step ⟨k, hlt⟩]
      exact le_trans h1 (le_max_left _ _)
  have hM_ge_C : ∀ (k : ℕ) (j : Fin n), k ≤ j.1 → C j - c * p j.castSucc ≤ M k := by
    intro k j hkj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkj
    induction d generalizing k with
    | zero =>
      have : k = j.1 := by omega
      subst this; rw [hM_step j]; exact le_max_right _ _
    | succ d ih =>
      have hlt : k < n := by omega
      have h1 := ih (k + 1) (by omega) (by omega)
      rw [hM_step ⟨k, hlt⟩]
      exact le_trans h1 (le_max_left _ _)
  have hM_ge_next : ∀ i : Fin n, C i - c * p i.succ ≤ M (i.1 + 1) := by
    intro i
    by_cases hlast : i.1 + 1 < n
    · have hle := hM_ge_C (i.1 + 1) ⟨i.1 + 1, hlast⟩ le_rfl
      have hCm : C i ≤ C ⟨i.1 + 1, hlast⟩ :=
        hC_mono i ⟨i.1 + 1, hlast⟩ (by show i.1 ≤ i.1 + 1; omega)
      have hp_eq : (⟨i.1 + 1, hlast⟩ : Fin n).castSucc = i.succ := Fin.ext rfl
      rw [hp_eq] at hle; linarith
    · have heq : i.1 + 1 = n := by omega
      have hp_eq : i.succ = Fin.last n := Fin.ext (by simp [Fin.succ, Fin.last]; omega)
      rw [heq, hM_last, hp_eq]
      linarith [hC_end i]
  -- Forward recursion `N` for left-minimal envelope.
  let N : ℕ → ℝ := Nat.rec (C ⟨0, by omega⟩ - c * p 0) (fun k prev =>
    if h : k < n then
      min prev (C ⟨k, h⟩ - c * p ⟨k + 1, by omega⟩)
    else prev)
  have hN_zero : N 0 = C ⟨0, by omega⟩ - c * p 0 := rfl
  have hN_step : ∀ i : Fin n,
      N (i.1 + 1) = min (N i.1) (C i - c * p i.succ) := by
    intro i
    dsimp only [N]
    simp only [i.2, ↓reduceDIte]
    rfl
  have hN_le_C : ∀ (k : ℕ) (j : Fin n), j.1 < k → k ≤ n → N k ≤ C j - c * p j.succ := by
    intro k j hjk hkn
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hjk)
    induction d generalizing k with
    | zero =>
      have hk : k = j.1 + 1 := by omega
      subst hk; rw [hN_step j]; exact min_le_right _ _
    | succ d ih =>
      have hk1 : k = (j.1 + 1 + d) + 1 := by omega
      have hlt : j.1 + 1 + d < n := by omega
      have h1 := ih (j.1 + 1 + d) (by omega) (by omega) rfl
      rw [hk1, hN_step ⟨j.1 + 1 + d, hlt⟩]
      exact le_trans (min_le_left _ _) h1
  have hN_le_prev : ∀ i : Fin n, N i.1 ≤ C i - c * p i.castSucc := by
    intro i
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      have hp0 : i.castSucc = 0 := Fin.ext h0
      rw [h0, hN_zero, hp0]
      rw [hi0]
    · have hpos : 0 < i.1 := Nat.pos_of_ne_zero h0
      let j : Fin n := ⟨i.1 - 1, by omega⟩
      have hle := hN_le_C i.1 j (by show i.1 - 1 < i.1; omega) (by omega)
      have hCm : C j ≤ C i := hC_mono j i (by show i.1 - 1 ≤ i.1; omega)
      have hp_eq : j.succ = i.castSucc := Fin.ext (by simp [j, Fin.succ, Fin.castSucc]; omega)
      rw [hp_eq] at hle; linarith
  -- Define `s i` and `r i` inside `[p i.castSucc, p i.succ]`.
  let s : Fin n → ℝ := fun i => max (p i.castSucc) ((C i - M (i.1 + 1)) / c)
  let r : Fin n → ℝ := fun i => min (p i.succ) ((C i - N i.1) / c)
  have hs_range : ∀ i : Fin n, p i.castSucc ≤ s i ∧ s i ≤ p i.succ := by
    intro i
    refine ⟨le_max_left _ _, max_le (le_of_lt (hp_strict i)) ?_⟩
    rw [div_le_iff₀ hc]; linarith [hM_ge_next i]
  have hr_range : ∀ i : Fin n, p i.castSucc ≤ r i ∧ r i ≤ p i.succ := by
    intro i
    refine ⟨le_min (le_of_lt (hp_strict i)) ?_, min_le_left _ _⟩
    rw [le_div_iff₀ hc]; linarith [hN_le_prev i]
  have hM_diff : ∀ i : Fin n, M i.1 - M (i.1 + 1) = c * (s i - p i.castSucc) := by
    intro i
    rw [hM_step i]
    dsimp only [s]
    rcases le_or_gt (M (i.1 + 1)) (C i - c * p i.castSucc) with hle | hgt
    · rw [max_eq_right hle, max_eq_right (by rw [le_div_iff₀ hc]; linarith)]
      field_simp; ring
    · rw [max_eq_left (le_of_lt hgt), max_eq_left (by rw [div_le_iff₀ hc]; linarith)]
      ring
  have hN_diff : ∀ i : Fin n, N i.1 - N (i.1 + 1) = c * (p i.succ - r i) := by
    intro i
    rw [hN_step i]
    dsimp only [r]
    rcases le_or_gt (C i - c * p i.succ) (N i.1) with hle | hgt
    · rw [min_eq_right hle, min_eq_right (by rw [div_le_iff₀ hc]; nlinarith)]
      field_simp; ring
    · rw [min_eq_left (le_of_lt hgt), min_eq_left (by rw [le_div_iff₀ hc]; nlinarith)]
      ring
  -- Telescoping sums over `Fin n`.
  have htele : ∀ F : ℕ → ℝ, ∑ i : Fin n, (F i.1 - F (i.1 + 1)) = F 0 - F n := by
    intro F
    induction n with
    | zero => omega
    | succ m ih =>
      -- General telescoping over `Finset.range`
      have h1 : ∑ i : Fin (m + 1), (F i.1 - F (i.1 + 1)) =
          ∑ k ∈ Finset.range (m + 1), (F k - F (k + 1)) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => F k - F (k + 1))]
      rw [h1]
      clear ih
      induction (m + 1) with
      | zero => simp
      | succ d ihd => rw [Finset.sum_range_succ, ihd]; ring
  have hsum_p : ∑ i : Fin n, (p i.succ - p i.castSucc) = p (Fin.last n) - p 0 := by
    have h := htele (fun k => if hk : k ≤ n then -p ⟨k, by omega⟩ else 0)
    have hlhs : ∑ i : Fin n, ((if hk : i.1 ≤ n then -p ⟨i.1, by omega⟩ else 0) -
        (if hk : i.1 + 1 ≤ n then -p ⟨i.1 + 1, by omega⟩ else 0)) =
        ∑ i : Fin n, (p i.succ - p i.castSucc) := by
      apply Finset.sum_congr rfl; intro i _
      have h1 : i.1 ≤ n := by omega
      have h2 : i.1 + 1 ≤ n := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hsucc : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = i.succ := rfl
      have hcast : (⟨i.1, by omega⟩ : Fin (n + 1)) = i.castSucc := rfl
      rw [hsucc, hcast]; ring
    rw [hlhs] at h
    simp only [Nat.zero_le n, le_rfl, ↓reduceDIte] at h
    have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
    have hn' : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [h0, hn'] at h; linarith
  have hbad_R : c * ∑ i : Fin n, (p i.succ - s i) ≤ Cend - C ⟨0, by omega⟩ := by
    have hM0 : C ⟨0, by omega⟩ - c * p 0 ≤ M 0 := hM_ge_C 0 ⟨0, by omega⟩ le_rfl
    have hsum_M : c * ∑ i : Fin n, (s i - p i.castSucc) = M 0 - M n := by
      rw [Finset.mul_sum, ← htele M]
      apply Finset.sum_congr rfl; intro i _; exact (hM_diff i).symm
    have hadd : ∑ i : Fin n, (p i.succ - s i) + ∑ i : Fin n, (s i - p i.castSucc) =
        p (Fin.last n) - p 0 := by
      rw [← Finset.sum_add_distrib, ← hsum_p]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hM_last] at hsum_M
    nlinarith
  have hbad_L : c * ∑ i : Fin n, (r i - p i.castSucc) ≤ Cend - C ⟨0, by omega⟩ := by
    have hNn : N n ≤ Cend - c * p (Fin.last n) := by
      have h1 := hN_le_C n ⟨n - 1, by omega⟩ (by omega) le_rfl
      have h2 : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n :=
        Fin.ext (by simp [Fin.succ, Fin.last]; omega)
      rw [h2] at h1
      linarith [hC_end ⟨n - 1, by omega⟩]
    have hsum_N : c * ∑ i : Fin n, (p i.succ - r i) = N 0 - N n := by
      rw [Finset.mul_sum, ← htele N]
      apply Finset.sum_congr rfl; intro i _; exact (hN_diff i).symm
    have hadd : ∑ i : Fin n, (r i - p i.castSucc) + ∑ i : Fin n, (p i.succ - r i) =
        p (Fin.last n) - p 0 := by
      rw [← Finset.sum_add_distrib, ← hsum_p]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hN_zero] at hsum_N
    nlinarith
  -- Restrict to intervals inside `[a, b]` and find `i` with `r i < s i`.
  rcases ha with ⟨ia, rfl⟩
  rcases hb with ⟨ib, rfl⟩
  set Iab : Finset (Fin n) := Finset.univ.filter (fun i => ia ≤ i.castSucc ∧ i.succ ≤ ib)
  have hsum_Iab : ∑ i ∈ Iab, (p i.succ - p i.castSucc) = p ib - p ia := by
    by_cases hab : ia.1 ≤ ib.1
    · have hIab_eq : ∑ i ∈ Iab, (p i.succ - p i.castSucc) =
          ∑ k ∈ Finset.Ico ia.1 ib.1,
            (if hk : k < n then p ⟨k + 1, by omega⟩ - p ⟨k, by omega⟩ else 0) := by
        refine Finset.sum_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
        · intro i hi
          have h := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_Ico]
          have h1 : ia.1 ≤ i.1 := h.1
          have h2 : i.1 + 1 ≤ ib.1 := h.2
          omega
        · intro i₁ _ i₂ _ heq; exact Fin.ext heq
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          have hkn : k < n := by omega
          refine ⟨⟨k, hkn⟩, ?_, rfl⟩
          simp only [Iab, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hk.1, hk.2⟩
        · intro i _; simp only [i.2, ↓reduceDIte]; rfl
      rw [hIab_eq]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      have htele_Ico : ∀ (d' : ℕ) (hle : ia.1 + d' ≤ n),
          ∑ k ∈ Finset.Ico ia.1 (ia.1 + d'),
            (if hk : k < n then p ⟨k + 1, by omega⟩ - p ⟨k, by omega⟩ else 0) =
          p ⟨ia.1 + d', by omega⟩ - p ia := by
        intro d'
        induction d' with
        | zero => intro _; simp
        | succ d' ih =>
          intro hle
          have hlt' : ia.1 + d' < n := by omega
          have hsum_step : ∑ k ∈ Finset.Ico ia.1 (ia.1 + (d' + 1)),
              (if hk : k < n then p ⟨k + 1, by omega⟩ - p ⟨k, by omega⟩ else 0) =
              (∑ k ∈ Finset.Ico ia.1 (ia.1 + d'),
                if hk : k < n then p ⟨k + 1, by omega⟩ - p ⟨k, by omega⟩ else 0) +
              (if hk : ia.1 + d' < n then p ⟨ia.1 + d' + 1, by omega⟩ - p ⟨ia.1 + d', by omega⟩
                else 0) := by
            rw [show ia.1 + (d' + 1) = (ia.1 + d') + 1 by omega,
              Finset.sum_Ico_succ_top (by omega)]
          rw [hsum_step, ih (by omega)]
          simp only [hlt', ↓reduceDIte]
          have hfin : (⟨ia.1 + d' + 1, by omega⟩ : Fin (n + 1)) =
              ⟨ia.1 + (d' + 1), by omega⟩ := Fin.ext (by simp [Nat.add_assoc])
          rw [hfin]; ring
      have hres := htele_Ico d (by omega)
      have hib_eq : (⟨ia.1 + d, by omega⟩ : Fin (n + 1)) = ib := Fin.ext hd.symm
      rw [hib_eq, ← hd] at hres
      exact hres
    · push Not at hab
      have hlt : p ib ≤ p ia := hp_mono ib ia (le_of_lt hab)
      have hC_nn : 0 ≤ Cend - C ⟨0, by omega⟩ := by linarith [hC_end ⟨0, by omega⟩]
      nlinarith
  have hex : ∃ i ∈ Iab, r i < s i := by
    by_contra hall
    push Not at hall
    have hle1 : ∑ i ∈ Iab, (p i.succ - p i.castSucc) ≤
        ∑ i ∈ Iab, (p i.succ - s i) + ∑ i ∈ Iab, (r i - p i.castSucc) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro i hi
      linarith [hall i hi]
    have hle2 : ∑ i ∈ Iab, (p i.succ - s i) ≤ ∑ i : Fin n, (p i.succ - s i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Iab)
        (fun i _ _ => by linarith [(hs_range i).2])
    have hle3 : ∑ i ∈ Iab, (r i - p i.castSucc) ≤ ∑ i : Fin n, (r i - p i.castSucc) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Iab)
        (fun i _ _ => by linarith [(hr_range i).1])
    have hmul : c * (p ib - p ia) ≤
        c * ∑ i : Fin n, (p i.succ - s i) + c * ∑ i : Fin n, (r i - p i.castSucc) := by
      rw [← hsum_Iab]; nlinarith
    linarith
  rcases hex with ⟨i, hi_mem, hrs⟩
  have hi_ab := (Finset.mem_filter.mp hi_mem).2
  set t : ℝ := (r i + s i) / 2
  have ht_def : t = (r i + s i) / 2 := rfl
  have hrt : r i < t := by linarith
  have hts : t < s i := by linarith
  have hs_def : s i = max (p i.castSucc) ((C i - M (i.1 + 1)) / c) := rfl
  have hr_def : r i = min (p i.succ) ((C i - N i.1) / c) := rfl
  have ht_le_s : t ≤ (C i - M (i.1 + 1)) / c := by
    by_contra hlt; push Not at hlt
    have hlt2 : (C i - M (i.1 + 1)) / c ≤ p i.castSucc := by
      have : s i ≤ p i.castSucc := by
        by_contra hgt; push Not at hgt
        have h1 : s i = (C i - M (i.1 + 1)) / c := by
          rw [hs_def]; apply max_eq_right
          by_contra hbad; push Not at hbad
          have := max_eq_left (le_of_lt hbad); rw [← hs_def] at this; linarith
        linarith
      linarith [le_max_right (p i.castSucc) ((C i - M (i.1 + 1)) / c), hs_def]
    have : s i = p i.castSucc := by rw [hs_def]; exact max_eq_left hlt2
    linarith [(hr_range i).1]
  have hr_le_t : (C i - N i.1) / c ≤ t := by
    by_contra hlt; push Not at hlt
    have hgt2 : p i.succ ≤ (C i - N i.1) / c := by
      have : p i.succ ≤ r i := by
        by_contra hlt'; push Not at hlt'
        have h1 : r i = (C i - N i.1) / c := by
          rw [hr_def]; apply min_eq_right
          by_contra hbad; push Not at hbad
          have := min_eq_left (le_of_lt hbad); rw [← hr_def] at this; linarith
        linarith
      linarith [min_le_right (p i.succ) ((C i - N i.1) / c), hr_def]
    have : r i = p i.succ := by rw [hr_def]; exact min_eq_left hgt2
    linarith [(hs_range i).2]
  refine ⟨i, t, hp_mono ia i.castSucc hi_ab.1, hp_mono i.succ ib hi_ab.2,
    lt_of_le_of_lt (hr_range i).1 hrt, lt_of_lt_of_le hts (hs_range i).2, ?_, ?_, ?_⟩
  · intro j hij
    have hM1 : C j - c * p j.castSucc ≤ M (i.1 + 1) := hM_ge_C (i.1 + 1) j hij
    have ht2 : c * t ≤ C i - M (i.1 + 1) := by
      have := (le_div_iff₀ hc).mp ht_le_s; linarith
    linarith
  · have hMe : Cend - c * p (Fin.last n) ≤ M (i.1 + 1) := hM_ge_end (i.1 + 1) (by omega)
    have ht2 : c * t ≤ C i - M (i.1 + 1) := by
      have := (le_div_iff₀ hc).mp ht_le_s; linarith
    linarith
  · intro j hji
    have hN1 : N i.1 ≤ C j - c * p j.succ := hN_le_C i.1 j hji (le_of_lt i.2)
    have ht2 : C i - N i.1 ≤ c * t := by
      have := (div_le_iff₀ hc).mp hr_le_t; linarith
    linarith

/-- Lemma 25 (Existence of a regular dilate `B_κ` with `κ ∈ [1/2, 1]`). -/
private lemma exists_regular_dilate {M : ℕ} [NeZero M] (B : BohrSet M) :
    ∃ κ : ℝ, ∃ hκ : 0 < κ, 1 / 2 ≤ κ ∧ κ ≤ 1 ∧ (B.dilate κ hκ).Regular := by
  let rad : ZMod M → ℝ := fun x =>
    if h : B.Γ.Nonempty then (B.Γ.sup' h (fun γ => chiDist γ x)) / B.ρ else 0
  have hmem_ball_iff : ∀ (t : ℝ) (x : ZMod M), 0 ≤ t → (x ∈ B.ball t ↔ rad x ≤ t) := by
    intro t x ht
    simp only [BohrSet.ball, Finset.mem_filter, Finset.mem_univ, true_and, rad]
    by_cases hΓ : B.Γ.Nonempty
    · simp only [hΓ, ↓reduceDIte, div_le_iff₀ B.hρ, Finset.sup'_le_iff]
    · simp only [hΓ, ↓reduceDIte]
      rw [Finset.not_nonempty_iff_eq_empty] at hΓ
      simp [hΓ, ht]
  let pts : Finset ℝ :=
    ({(1 / 2 : ℝ), 5 / 8, 7 / 8, 1} : Finset ℝ) ∪
    (Finset.univ.image rad).filter (fun r => 1 / 2 ≤ r ∧ r ≤ 1)
  let L : List ℝ := pts.sort (· ≤ ·)
  have hL_nodup : L.Nodup := pts.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := pts.pairwise_sort (· ≤ ·)
  have hL_strict : L.Pairwise (· < ·) :=
    hL_sorted.imp₂ (fun a b hle hne => lt_of_le_of_ne hle hne) hL_nodup
  have hmem_L : ∀ x : ℝ, x ∈ L ↔ x ∈ pts := fun x => Finset.mem_sort (· ≤ ·)
  have hhalf_mem : (1 / 2 : ℝ) ∈ L := (hmem_L _).mpr (by simp [pts])
  have h58_mem : (5 / 8 : ℝ) ∈ L := (hmem_L _).mpr (by simp [pts])
  have h78_mem : (7 / 8 : ℝ) ∈ L := (hmem_L _).mpr (by simp [pts])
  have hone_mem : (1 : ℝ) ∈ L := (hmem_L _).mpr (by simp [pts])
  have hL_bounds : ∀ x ∈ L, 1 / 2 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rw [hmem_L] at hx
    simp only [pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | ⟨_, h1, h2⟩ <;> constructor <;> norm_num <;> linarith
  have hL_len_ge2 : 2 ≤ L.length := by
    have h12 : ({(1 / 2 : ℝ), 1} : Finset ℝ) ⊆ pts := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [pts]
    have hcard : 2 ≤ pts.card := by
      calc 2 = ({(1 / 2 : ℝ), 1} : Finset ℝ).card := by
            rw [Finset.card_pair (by norm_num)]
        _ ≤ pts.card := Finset.card_le_card h12
    rwa [Finset.length_sort]
  set n : ℕ := L.length - 1
  have hn : 1 ≤ n := by omega
  have hlen : L.length = n + 1 := by omega
  let p : Fin (n + 1) → ℝ := fun k => L.get (k.cast hlen.symm)
  have hp_strict : ∀ i : Fin n, p i.castSucc < p i.succ := by
    intro i
    exact List.pairwise_iff_get.mp hL_strict (i.castSucc.cast hlen.symm) (i.succ.cast hlen.symm)
      (by show i.1 < i.1 + 1; omega)
  have hp_mono : ∀ u v : Fin (n + 1), u ≤ v → p u ≤ p v := by
    intro u v huv
    rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (List.pairwise_iff_get.mp hL_strict (u.cast hlen.symm) (v.cast hlen.symm) hlt)
  have hp0 : p 0 = 1 / 2 := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hhalf_mem
    have hle : p 0 ≤ 1 / 2 := by
      rw [← hk]
      exact hp_mono 0 (k.cast hlen) (Nat.zero_le _)
    have hge := (hL_bounds (p 0) (List.get_mem L _)).1
    linarith
  have hplast : p (Fin.last n) = 1 := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hone_mem
    have hge : 1 ≤ p (Fin.last n) := by
      rw [← hk]
      exact hp_mono (k.cast hlen) (Fin.last n) (by show k.1 ≤ n; omega)
    have hle := (hL_bounds (p (Fin.last n)) (List.get_mem L _)).2
    linarith
  -- Step function `f(t) = Real.log (B.ball t).card` is constant on `[p i.castSucc, p i.succ)`.
  let f : ℝ → ℝ := fun t => Real.log ((B.ball t).card : ℝ)
  have hf_const : ∀ (i : Fin n) (t : ℝ), p i.castSucc ≤ t → t < p i.succ →
      f t = f (p i.castSucc) := by
    intro i t hlo hhi
    have hball_eq : B.ball t = B.ball (p i.castSucc) := by
      have hp_nn : 0 ≤ p i.castSucc := by linarith [(hL_bounds (p i.castSucc) (List.get_mem L _)).1]
      ext x
      rw [hmem_ball_iff t x (by linarith), hmem_ball_iff (p i.castSucc) x hp_nn]
      constructor
      · intro hxt
        by_contra hgt; push Not at hgt
        have hrad_mem : rad x ∈ L := by
          rw [hmem_L]; apply Finset.mem_union_right
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_image_of_mem rad (Finset.mem_univ x), ?_, ?_⟩
          · linarith [(hL_bounds (p i.castSucc) (List.get_mem L _)).1]
          · linarith [(hL_bounds (p i.succ) (List.get_mem L _)).2]
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hrad_mem
        set k' : Fin (n + 1) := k.cast hlen
        have hpk' : p k' = rad x := hk
        have hgt_idx : i.castSucc < k' := by
          by_contra hle; push Not at hle
          have := hp_mono k' i.castSucc hle; linarith
        have hge_succ : i.succ ≤ k' := hgt_idx
        have := hp_mono i.succ k' hge_succ
        linarith
      · intro hx; linarith
    simp only [f, hball_eq]
  have hf_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → f a ≤ f b := by
    intro a b ha hab
    apply Real.log_le_log
    · exact_mod_cast (B.ball_nonempty ha).card_pos
    · exact_mod_cast Finset.card_le_card (B.ball_mono hab)
  -- Apply `step_fn_exists_good_point` with `c = 50 * B.rk`, `a = 5/8`, `b = 7/8`.
  let C : Fin n → ℝ := fun i => f (p i.castSucc)
  let Cend : ℝ := f 1
  set c : ℝ := 50 * (B.rk : ℝ)
  have hrk_pos : (0 : ℝ) < (B.rk : ℝ) := by exact_mod_cast B.rk_pos
  have hc_pos : 0 < c := by positivity
  have h58_ex : ∃ ia : Fin (n + 1), p ia = 5 / 8 := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h58_mem
    exact ⟨k.cast hlen, hk⟩
  have h78_ex : ∃ ib : Fin (n + 1), p ib = 7 / 8 := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp h78_mem
    exact ⟨k.cast hlen, hk⟩
  have hdiff_le : Cend - C ⟨0, by omega⟩ ≤ 5 * (B.rk : ℝ) := by
    have hC0 : C ⟨0, by omega⟩ = f (1 / 2) := by
      change f (p (⟨0, by omega⟩ : Fin n).castSucc) = f (1 / 2)
      have h0eq : (⟨0, by omega⟩ : Fin n).castSucc = 0 := rfl
      rw [h0eq, hp0]
    rw [hC0]
    have hhalf_pos : (0 : ℝ) < ((B.ball (1 / 2)).card : ℝ) := by
      exact_mod_cast (B.ball_nonempty (by norm_num)).card_pos
    have h1_pos : (0 : ℝ) < ((B.ball 1).card : ℝ) := by
      exact_mod_cast (B.ball_nonempty (by norm_num)).card_pos
    have hcard := bohr_card_half B
    have hlog64 : Real.log 64 ≤ 5 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (64 : ℝ) ≤ (5 / 2 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog_le : Real.log ((B.ball 1).card : ℝ) ≤
        (B.Γ.card : ℝ) * Real.log 64 + Real.log ((B.ball (1 / 2)).card : ℝ) := by
      have h1 := Real.log_le_log h1_pos hcard
      rw [Real.log_mul (by positivity) (ne_of_gt hhalf_pos), Real.log_pow] at h1
      exact h1
    have hΓ_le : (B.Γ.card : ℝ) ≤ (B.rk : ℝ) := by exact_mod_cast B.card_le_rk
    have hmul : (B.Γ.card : ℝ) * Real.log 64 ≤ 5 * (B.rk : ℝ) := by
      have h1 : (B.Γ.card : ℝ) * Real.log 64 ≤ (B.Γ.card : ℝ) * 5 :=
        mul_le_mul_of_nonneg_left hlog64 (Nat.cast_nonneg _)
      linarith
    simp only [Cend, f] at hlog_le ⊢
    linarith
  have hC_mono : ∀ i j : Fin n, i ≤ j → C i ≤ C j := by
    intro i j hij
    apply hf_mono
    · linarith [(hL_bounds (p i.castSucc) (List.get_mem L _)).1]
    · exact hp_mono i.castSucc j.castSucc hij
  have hC_end : ∀ i : Fin n, C i ≤ Cend := by
    intro i
    apply hf_mono
    · linarith [(hL_bounds (p i.castSucc) (List.get_mem L _)).1]
    · exact (hL_bounds (p i.castSucc) (List.get_mem L _)).2
  have hbound : 2 * (Cend - C ⟨0, by omega⟩) < c * (7 / 8 - 5 / 8) := by
    simp only [c]; linarith
  obtain ⟨i, t, hlo_58, hhi_78, hpt_lo, hpt_hi, hright, hend, hleft⟩ :=
    step_fn_exists_good_point hn p C Cend hp_strict hC_mono hC_end hc_pos h58_ex h78_ex hbound
  have ht_lo : 5 / 8 ≤ t := le_of_lt (lt_of_le_of_lt hlo_58 hpt_lo)
  have ht_hi : t ≤ 7 / 8 := le_of_lt (lt_of_lt_of_le hpt_hi hhi_78)
  have hft : f t = C i := hf_const i t (le_of_lt hpt_lo) hpt_hi
  -- Locate interval helper: any `y ∈ [1/2, 1)` falls in some `[p j.castSucc, p j.succ)`.
  have hlocate : ∀ y : ℝ, 1 / 2 ≤ y → y < 1 →
      ∃ j : Fin n, p j.castSucc ≤ y ∧ y < p j.succ := by
    intro y hy1 hy2
    set S := Finset.univ.filter (fun k : Fin (n + 1) => p k ≤ y)
    have h0_mem : (0 : Fin (n + 1)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hp0]; exact hy1
    set k := S.max' ⟨0, h0_mem⟩
    have hk_le : p k ≤ y := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
    have hk_lt : k.1 < n := by
      by_contra hge
      have hkeq : k = Fin.last n := Fin.ext (by have := k.2; simp [Fin.last]; omega)
      rw [hkeq, hplast] at hk_le; linarith
    refine ⟨⟨k.1, hk_lt⟩, hk_le, ?_⟩
    by_contra hle; push Not at hle
    have hmem_succ : (⟨k.1, hk_lt⟩ : Fin n).succ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hle
    have hle_max := Finset.le_max' S _ hmem_succ
    have hlt_bad : k.1 + 1 ≤ k.1 := Fin.le_iff_val_le_val.mp hle_max
    omega
  have hR_all : ∀ y : ℝ, t ≤ y → y ≤ 1 → f y - f t ≤ c * (y - t) := by
    intro y hty hy1
    by_cases hy_eq1 : y = 1
    · subst hy_eq1
      rw [hft]; rw [hplast] at hend; linarith
    · have hy_lt1 : y < 1 := lt_of_le_of_ne hy1 hy_eq1
      by_cases hy_same : y < p i.succ
      · rw [hf_const i y (by linarith) hy_same, hft]
        have : 0 ≤ c * (y - t) := mul_nonneg (le_of_lt hc_pos) (by linarith)
        linarith
      · push Not at hy_same
        obtain ⟨j, hj_lo, hj_hi⟩ := hlocate y (by linarith) hy_lt1
        have hij : i < j := by
          by_contra hle; push Not at hle
          have h1 : p j.succ ≤ p i.succ := hp_mono j.succ i.succ (Nat.succ_le_succ hle)
          linarith
        have hfy : f y = C j := hf_const j y hj_lo hj_hi
        have h1 := hright j hij
        rw [hfy, hft]
        have h2 : c * p j.castSucc ≤ c * y := mul_le_mul_of_nonneg_left hj_lo (le_of_lt hc_pos)
        linarith
  have hL_all : ∀ y : ℝ, 1 / 2 ≤ y → y ≤ t → f t - f y ≤ c * (t - y) := by
    intro y hy1 hyt
    by_cases hy_same : p i.castSucc ≤ y
    · rw [hf_const i y hy_same (by linarith), hft]
      have : 0 ≤ c * (t - y) := mul_nonneg (le_of_lt hc_pos) (by linarith)
      linarith
    · push Not at hy_same
      obtain ⟨j, hj_lo, hj_hi⟩ := hlocate y hy1 (by linarith)
      have hji : j < i := by
        by_contra hle; push Not at hle
        have h1 : p i.castSucc ≤ p j.castSucc := hp_mono i.castSucc j.castSucc hle
        linarith
      have hfy : f y = C j := hf_const j y hj_lo hj_hi
      have h1 := hleft j hji
      rw [hfy, hft]
      have h2 : c * y ≤ c * p j.succ := mul_le_mul_of_nonneg_left (le_of_lt hj_hi) (le_of_lt hc_pos)
      linarith
  refine ⟨t, by linarith, by linarith, by linarith, ?_⟩
  intro δ hδ
  have hrk_eq : (B.dilate t (by linarith)).rk = B.rk := rfl
  rw [hrk_eq] at hδ ⊢
  rw [BohrSet.dilate_carrier, BohrSet.dilate_ball]
  have hδ_le : |δ| ≤ 1 / 100 := by
    have h1 : (1 : ℝ) ≤ (B.rk : ℝ) := by exact_mod_cast B.rk_pos
    have h2 : 1 / (100 * (B.rk : ℝ)) ≤ 1 / 100 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hδ_abs := abs_le.mp hδ_le
  set y : ℝ := (1 + δ) * t
  have hy_def : y = (1 + δ) * t := rfl
  have hy_lo : 1 / 2 ≤ y := by nlinarith only [ht_lo, ht_hi, hδ_abs.1, hy_def]
  have hy_hi : y ≤ 1 := by nlinarith only [ht_lo, ht_hi, hδ_abs.2, hy_def]
  have hBt_pos : (0 : ℝ) < ((B.ball t).card : ℝ) := by
    exact_mod_cast (B.ball_nonempty (by linarith only [ht_lo])).card_pos
  have hBy_pos : (0 : ℝ) < ((B.ball y).card : ℝ) := by
    exact_mod_cast (B.ball_nonempty (by linarith only [hy_lo])).card_pos
  by_cases hδ0 : 0 ≤ δ
  · rw [abs_of_nonneg hδ0] at hδ ⊢
    have hty : t ≤ y := by nlinarith only [ht_lo, hδ0, hy_def]
    have hmono : ((B.ball t).card : ℝ) ≤ ((B.ball y).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (B.ball_mono hty)
    constructor
    · nlinarith only [hmono, mul_nonneg (show 0 ≤ 100 * (B.rk : ℝ) * δ by positivity)
        (le_of_lt hBt_pos)]
    · have hlog := hR_all y hty hy_hi
      have hyt_le : y - t ≤ δ := by nlinarith only [ht_hi, hδ0, hy_def]
      have hu_le : 50 * (B.rk : ℝ) * δ ≤ 1 / 2 := by
        have h1 := (le_div_iff₀ (show (0 : ℝ) < 100 * (B.rk : ℝ) by positivity)).mp hδ
        linarith only [h1]
      have hlog2 : f y - f t ≤ 50 * (B.rk : ℝ) * δ := by
        have h1 : c * (y - t) ≤ c * δ := mul_le_mul_of_nonneg_left hyt_le (le_of_lt hc_pos)
        have hc_def : c = 50 * (B.rk : ℝ) := rfl
        rw [hc_def] at h1 hlog; linarith only [hlog, h1]
      have hexp : Real.exp (f y - f t) ≤ 1 + 100 * (B.rk : ℝ) * δ := by
        set u : ℝ := 50 * (B.rk : ℝ) * δ
        have hu_nn : 0 ≤ u := by positivity
        have h1 : Real.exp (f y - f t) ≤ Real.exp u := Real.exp_le_exp.mpr hlog2
        have h2 : Real.exp u ≤ 1 + u + u ^ 2 := by
          have hsq := exp_sub_one_sub_le_sq
            (show |u| ≤ 1 by rw [abs_of_nonneg hu_nn]; linarith only [hu_le])
          linarith only [hsq]
        have h3 : u ^ 2 ≤ u := by nlinarith only [hu_nn, hu_le]
        have hu_def : u = 50 * (B.rk : ℝ) * δ := rfl
        linarith only [h1, h2, h3, hu_def]
      have hratio : Real.exp (f y - f t) = ((B.ball y).card : ℝ) / ((B.ball t).card : ℝ) := by
        simp only [f]; rw [Real.exp_sub, Real.exp_log hBy_pos, Real.exp_log hBt_pos]
      rw [hratio, div_le_iff₀ hBt_pos] at hexp
      exact hexp
  · push Not at hδ0
    rw [abs_of_neg hδ0] at hδ ⊢
    have hyt : y ≤ t := by nlinarith only [ht_lo, hδ0, hy_def]
    have hmono : ((B.ball y).card : ℝ) ≤ ((B.ball t).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (B.ball_mono hyt)
    constructor
    · have hlog := hL_all y hy_lo hyt
      have hty_le : t - y ≤ -δ := by nlinarith only [ht_hi, hδ0, hy_def]
      have hlog2 : f t - f y ≤ 50 * (B.rk : ℝ) * (-δ) := by
        have h1 : c * (t - y) ≤ c * (-δ) := mul_le_mul_of_nonneg_left hty_le (le_of_lt hc_pos)
        have hc_def : c = 50 * (B.rk : ℝ) := rfl
        rw [hc_def] at h1 hlog; linarith only [hlog, h1]
      have hexp : 1 - 100 * (B.rk : ℝ) * (-δ) ≤ Real.exp (f y - f t) := by
        have h1 : 1 - 50 * (B.rk : ℝ) * (-δ) ≤ Real.exp (-(50 * (B.rk : ℝ) * (-δ))) := by
          linarith only [Real.add_one_le_exp (-(50 * (B.rk : ℝ) * (-δ)))]
        have h2 : Real.exp (-(50 * (B.rk : ℝ) * (-δ))) ≤ Real.exp (f y - f t) :=
          Real.exp_le_exp.mpr (by linarith only [hlog2])
        have h3 : 0 ≤ 50 * (B.rk : ℝ) * (-δ) := by nlinarith only [hrk_pos, hδ0]
        linarith only [h1, h2, h3]
      have hratio : Real.exp (f y - f t) = ((B.ball y).card : ℝ) / ((B.ball t).card : ℝ) := by
        simp only [f]; rw [Real.exp_sub, Real.exp_log hBy_pos, Real.exp_log hBt_pos]
      rw [hratio, le_div_iff₀ hBt_pos] at hexp
      exact hexp
    · have hterm : 0 ≤ 100 * (B.rk : ℝ) * (-δ) := by nlinarith only [hrk_pos, hδ0]
      nlinarith only [hmono, hBt_pos, hterm]

/-- Regular Bohr set translation `L^1` stability (`|B ∆ (B + t)| ≤ 200 d κ |B|`). -/
private lemma bohr_translate_l1 {M : ℕ} [NeZero M] {B : BohrSet M} (hreg : B.Regular)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1 / (100 * (B.rk : ℝ)))
    {t : ZMod M} (ht : t ∈ B.ball κ) :
    avg (fun x => |muSet B.carrier (x - t) - muSet B.carrier x|) ≤ 200 * (B.rk : ℝ) * κ := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
  have hsub_lo : B.ball (1 - κ) ⊆ B.carrier.filter (fun x => x - t ∈ B.carrier) := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨B.ball_mono (by linarith) hx, ?_⟩
    have h1 := B.sub_mem_ball hx ht
    have heq : 1 - κ + κ = 1 := by ring
    rwa [heq] at h1
  have hsub_hi : B.carrier.filter (fun x => x - t ∉ B.carrier) ⊆ B.carrier \ B.ball (1 - κ) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_sdiff]
    exact ⟨hx.1, fun h => hx.2 (Finset.mem_filter.mp (hsub_lo h)).2⟩
  have hsub_hi2 : Finset.univ.filter (fun x => x ∉ B.carrier ∧ x - t ∈ B.carrier) ⊆
      B.ball (1 + κ) \ B.carrier := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_sdiff]
    refine ⟨?_, hx.2.1⟩
    have h1 := B.add_mem_ball hx.2.2 ht
    rwa [sub_add_cancel] at h1
  have hsum_abs : ∑ x : ZMod M, |muSet B.carrier (x - t) - muSet B.carrier x| ≤
      ((M : ℝ) / (B.carrier.card : ℝ)) *
        (((B.carrier \ B.ball (1 - κ)).card : ℝ) + ((B.ball (1 + κ) \ B.carrier).card : ℝ)) := by
    have hpt : ∀ x : ZMod M, |muSet B.carrier (x - t) - muSet B.carrier x| ≤
        ((M : ℝ) / (B.carrier.card : ℝ)) *
          ((if x ∈ B.carrier \ B.ball (1 - κ) then (1 : ℝ) else 0) +
           (if x ∈ B.ball (1 + κ) \ B.carrier then (1 : ℝ) else 0)) := by
      intro x
      unfold muSet
      by_cases h1 : x - t ∈ B.carrier <;> by_cases h2 : x ∈ B.carrier
      · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
        apply mul_nonneg (div_nonneg (le_of_lt hM) (le_of_lt hBc))
        apply add_nonneg <;> split_ifs <;> norm_num
      · simp only [h1, h2, ↓reduceIte, sub_zero, abs_of_pos (div_pos hM hBc)]
        have hmem : x ∈ B.ball (1 + κ) \ B.carrier :=
          hsub_hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2, h1⟩)
        simp only [hmem, ↓reduceIte]
        have hnn : (0 : ℝ) ≤ if x ∈ B.carrier \ B.ball (1 - κ) then 1 else 0 := by
          split_ifs <;> norm_num
        nlinarith [div_pos hM hBc]
      · simp only [h1, h2, ↓reduceIte, zero_sub, abs_neg, abs_of_pos (div_pos hM hBc)]
        have hmem : x ∈ B.carrier \ B.ball (1 - κ) :=
          hsub_hi (Finset.mem_filter.mpr ⟨h2, h1⟩)
        simp only [hmem, ↓reduceIte]
        have hnn : (0 : ℝ) ≤ if x ∈ B.ball (1 + κ) \ B.carrier then 1 else 0 := by
          split_ifs <;> norm_num
        nlinarith [div_pos hM hBc]
      · simp only [h1, h2, ↓reduceIte, sub_self, abs_zero]
        apply mul_nonneg (div_nonneg (le_of_lt hM) (le_of_lt hBc))
        apply add_nonneg <;> split_ifs <;> norm_num
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one] at hsum
    exact hsum
  have hreg_pos := hreg κ (by rw [abs_of_pos hκ_pos]; exact hκ_le)
  have hreg_neg := hreg (-κ) (by rw [abs_neg, abs_of_pos hκ_pos]; exact hκ_le)
  rw [abs_of_pos hκ_pos] at hreg_pos
  rw [abs_neg, abs_of_pos hκ_pos, ← sub_eq_add_neg] at hreg_neg
  have hcard1 : ((B.carrier \ B.ball (1 - κ)).card : ℝ) ≤
      100 * (B.rk : ℝ) * κ * (B.carrier.card : ℝ) := by
    have hsub : B.ball (1 - κ) ⊆ B.carrier := B.ball_mono (by linarith)
    have hnat : (B.carrier \ B.ball (1 - κ)).card + (B.ball (1 - κ)).card = B.carrier.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hcast : ((B.carrier \ B.ball (1 - κ)).card : ℝ) + ((B.ball (1 - κ)).card : ℝ) =
        (B.carrier.card : ℝ) := by exact_mod_cast hnat
    linarith [hreg_neg.1]
  have hcard2 : ((B.ball (1 + κ) \ B.carrier).card : ℝ) ≤
      100 * (B.rk : ℝ) * κ * (B.carrier.card : ℝ) := by
    have hsub : B.carrier ⊆ B.ball (1 + κ) := B.ball_mono (by linarith)
    have hnat : (B.ball (1 + κ) \ B.carrier).card + B.carrier.card = (B.ball (1 + κ)).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hcast : ((B.ball (1 + κ) \ B.carrier).card : ℝ) + (B.carrier.card : ℝ) =
        ((B.ball (1 + κ)).card : ℝ) := by exact_mod_cast hnat
    linarith [hreg_pos.2]
  unfold avg
  rw [div_le_iff₀ hM]
  have hcomb : ((B.carrier \ B.ball (1 - κ)).card : ℝ) + ((B.ball (1 + κ) \ B.carrier).card : ℝ) ≤
      200 * (B.rk : ℝ) * κ * (B.carrier.card : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (le_of_lt hM) (le_of_lt hBc))
  have hsimp : (M : ℝ) / (B.carrier.card : ℝ) * (200 * (B.rk : ℝ) * κ * (B.carrier.card : ℝ)) =
      200 * (B.rk : ℝ) * κ * (M : ℝ) := by field_simp
  linarith

/-- Lemma 27: `‖μ_B ∗ ν - μ_B‖₁ ≤ 200 d κ` for probability `ν` supported on `B_κ`. -/
private lemma bohr_conv_l1 {M : ℕ} [NeZero M] {B : BohrSet M} (hreg : B.Regular)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1 / (100 * (B.rk : ℝ)))
    {ν : ZMod M → ℝ} (hν_nn : ∀ x, 0 ≤ ν x) (hν_avg : avg ν = 1)
    (hν_supp : ∀ x, ν x ≠ 0 → x ∈ B.ball κ) :
    avg (fun x => |conv (muSet B.carrier) ν x - muSet B.carrier x|) ≤ 200 * (B.rk : ℝ) * κ := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hpt : ∀ x : ZMod M, |conv (muSet B.carrier) ν x - muSet B.carrier x| ≤
      avg (fun y => ν y * |muSet B.carrier (x - y) - muSet B.carrier x|) := by
    intro x
    have hdiff : conv (muSet B.carrier) ν x - muSet B.carrier x =
        avg (fun y => ν y * (muSet B.carrier (x - y) - muSet B.carrier x)) := by
      rw [conv_comm]
      have h1 : muSet B.carrier x = avg (fun y => ν y * muSet B.carrier x) := by
        have : (fun y => ν y * muSet B.carrier x) = fun y => muSet B.carrier x * ν y := by
          ext y; ring
        rw [this, avg_mul_left, hν_avg, mul_one]
      conv_lhs => rw [h1]
      unfold conv
      rw [← avg_sub]
      congr 1; ext y; ring
    rw [hdiff]
    unfold avg
    rw [abs_div, abs_of_pos hM]
    apply div_le_div_of_nonneg_right _ (le_of_lt hM)
    calc |∑ y : ZMod M, ν y * (muSet B.carrier (x - y) - muSet B.carrier x)|
        ≤ ∑ y : ZMod M, |ν y * (muSet B.carrier (x - y) - muSet B.carrier x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : ZMod M, ν y * |muSet B.carrier (x - y) - muSet B.carrier x| := by
          apply Finset.sum_congr rfl; intro y _
          rw [abs_mul, abs_of_nonneg (hν_nn y)]
  have hswap : avg (fun x => avg (fun y => ν y * |muSet B.carrier (x - y) - muSet B.carrier x|)) =
      avg (fun y => ν y * avg (fun x => |muSet B.carrier (x - y) - muSet B.carrier x|)) := by
    simp only [avg, sum_div_eq, Finset.mul_sum, mul_div_assoc]
    rw [Finset.sum_comm]
  calc avg (fun x => |conv (muSet B.carrier) ν x - muSet B.carrier x|)
      ≤ avg (fun x => avg (fun y => ν y * |muSet B.carrier (x - y) - muSet B.carrier x|)) :=
        avg_mono hpt
    _ = avg (fun y => ν y * avg (fun x => |muSet B.carrier (x - y) - muSet B.carrier x|)) := hswap
    _ ≤ avg (fun y => ν y * (200 * (B.rk : ℝ) * κ)) := by
        apply avg_mono; intro y
        by_cases hy : ν y = 0
        · rw [hy, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (bohr_translate_l1 hreg hκ_pos hκ_le (hν_supp y hy)) (hν_nn y)
    _ = 200 * (B.rk : ℝ) * κ := by
        have : (fun y => ν y * (200 * (B.rk : ℝ) * κ)) =
            fun y => (200 * (B.rk : ℝ) * κ) * ν y := by ext y; ring
        rw [this, avg_mul_left, hν_avg, mul_one]

/-- Lemma 28: `μ_B ≤ 2 μ_{B_{1+κ}} ∗ ν` for probability `ν` supported on `B_κ` (`κ ≤ 1/(200 d)`). -/
private lemma bohr_dom_conv {M : ℕ} [NeZero M] {B : BohrSet M} (hreg : B.Regular)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_le : κ ≤ 1 / (200 * (B.rk : ℝ)))
    {ν : ZMod M → ℝ} (hν_nn : ∀ x, 0 ≤ ν x) (hν_avg : avg ν = 1)
    (hν_supp : ∀ x, ν x ≠ 0 → x ∈ B.ball κ) (x : ZMod M) :
    muSet B.carrier x ≤ 2 * conv (muSet (B.ball (1 + κ))) ν x := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
  have hrk : (0 : ℝ) < B.rk := by exact_mod_cast B.rk_pos
  have hBp_pos : (0 : ℝ) < (B.ball (1 + κ)).card := by
    exact_mod_cast (B.ball_nonempty (by linarith)).card_pos
  have hreg_pos := hreg κ (by
    rw [abs_of_pos hκ_pos]
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 200 * (B.rk : ℝ) by positivity)).mp hκ_le
    exact (le_div_iff₀ (show (0 : ℝ) < 100 * (B.rk : ℝ) by positivity)).mpr (by linarith))
  rw [abs_of_pos hκ_pos] at hreg_pos
  have hcard_le : ((B.ball (1 + κ)).card : ℝ) ≤ 2 * (B.carrier.card : ℝ) := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 200 * (B.rk : ℝ) by positivity)).mp hκ_le
    nlinarith [hreg_pos.2]
  by_cases hx : x ∈ B.carrier
  · have hconv_eq : conv (muSet (B.ball (1 + κ))) ν x = (M : ℝ) / ((B.ball (1 + κ)).card : ℝ) := by
      rw [conv_comm]; unfold conv
      have hpt : ∀ y : ZMod M, ν y * muSet (B.ball (1 + κ)) (x - y) =
          ((M : ℝ) / ((B.ball (1 + κ)).card : ℝ)) * ν y := by
        intro y
        by_cases hy : ν y = 0
        · rw [hy, zero_mul, mul_zero]
        · have hy_mem : y ∈ B.ball κ := hν_supp y hy
          have hxy : x - y ∈ B.ball (1 + κ) := B.sub_mem_ball hx hy_mem
          simp only [muSet, hxy, ↓reduceIte]; ring
      have hfun : (fun y => ν y * muSet (B.ball (1 + κ)) (x - y)) =
          fun y => ((M : ℝ) / ((B.ball (1 + κ)).card : ℝ)) * ν y := funext hpt
      rw [hfun, avg_mul_left, hν_avg, mul_one]
    rw [hconv_eq]
    simp only [muSet, hx, ↓reduceIte]
    rw [div_le_iff₀ hBc]
    have hmul : (M : ℝ) ≤ 2 * ((M : ℝ) / ((B.ball (1 + κ)).card : ℝ)) * (B.carrier.card : ℝ) := by
      have hrew : 2 * ((M : ℝ) / ((B.ball (1 + κ)).card : ℝ)) * (B.carrier.card : ℝ) =
          (2 * (M : ℝ) * (B.carrier.card : ℝ)) / ((B.ball (1 + κ)).card : ℝ) := by ring
      rw [hrew, le_div_iff₀ hBp_pos]
      nlinarith
    exact hmul
  · simp only [muSet, hx, ↓reduceIte]
    exact mul_nonneg (by norm_num) (conv_nonneg (muSet_nonneg _) hν_nn x)

/-- Lemma 16 (Bourgain's regularity narrowing). -/
private lemma bourgain_narrowing {M : ℕ} [NeZero M] {B : BohrSet M} (hreg : B.Regular)
    {A B₁ B₂ : Finset (ZMod M)} (hA : A ⊆ B.carrier) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (hB₁_symm : ∀ x, x ∈ B₁ → -x ∈ B₁) (hB₂_symm : ∀ x, x ∈ B₂ → -x ∈ B₂)
    {ε κ : ℝ} (hε : 0 < ε) (hκ_pos : 0 < κ)
    (hκ_le : κ ≤ ε * ((A.card : ℝ) / (B.carrier.card : ℝ)) / (1600 * (B.rk : ℝ)))
    (hB₁_sub : B₁ ⊆ B.ball κ) (hB₂_sub : B₂ ⊆ B.ball κ) :
    let α := (A.card : ℝ) / (B.carrier.card : ℝ)
    (∃ x : ZMod M, (1 - ε) * α ≤ (((A.image (· - x)) ∩ B₁).card : ℝ) / (B₁.card : ℝ) ∧
      (1 - ε) * α ≤ (((A.image (· - x)) ∩ B₂).card : ℝ) / (B₂.card : ℝ)) ∨
    (∃ x : ZMod M, (1 + ε / 2) * α ≤ (((A.image (· - x)) ∩ B₁).card : ℝ) / (B₁.card : ℝ)) ∨
    (∃ x : ZMod M, (1 + ε / 2) * α ≤ (((A.image (· - x)) ∩ B₂).card : ℝ) / (B₂.card : ℝ)) := by
  intro α
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
  have hα_nn : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) (le_of_lt hBc)
  have hα_le1 : α ≤ 1 := by
    rw [div_le_one hBc]; exact_mod_cast Finset.card_le_card hA
  have hconv_card : ∀ (S : Finset (ZMod M)), S.Nonempty → (∀ y, y ∈ S → -y ∈ S) → ∀ x : ZMod M,
      conv (indSet A) (muSet S) x = (((A.image (· - x)) ∩ S).card : ℝ) / (S.card : ℝ) := by
    intro S hS hSsymm x
    have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    unfold conv avg indSet muSet
    have hpt : ∀ y : ZMod M,
        (if y ∈ A then (1 : ℝ) else 0) * (if x - y ∈ S then (M : ℝ) / (S.card : ℝ) else 0) =
        if y ∈ A ∧ y - x ∈ S then (M : ℝ) / (S.card : ℝ) else 0 := by
      intro y
      have hsym : x - y ∈ S ↔ y - x ∈ S := by
        constructor
        · intro h; have := hSsymm _ h; rwa [neg_sub] at this
        · intro h; have := hSsymm _ h; rwa [neg_sub] at this
      by_cases h1 : y ∈ A <;> by_cases h2 : y - x ∈ S
      · have h2' : x - y ∈ S := hsym.mpr h2
        simp [h1, h2, h2']
      · have h2' : x - y ∉ S := fun h => h2 (hsym.mp h)
        simp [h1, h2, h2']
      · simp [h1]
      · simp [h1]
    simp_rw [hpt]
    have hcard : (Finset.univ.filter (fun y : ZMod M => y ∈ A ∧ y - x ∈ S)).card =
        ((A.image (· - x)) ∩ S).card := by
      refine Finset.card_bij (fun y _ => y - x) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy
        exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hy.2.1, hy.2.2⟩
      · intro y₁ _ y₂ _ heq; exact sub_left_injective heq
      · intro z hz
        rw [Finset.mem_inter, Finset.mem_image] at hz
        rcases hz.1 with ⟨y, hyA, rfl⟩
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyA, hz.2⟩, rfl⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
  by_cases h2 : ∃ x : ZMod M, (1 + ε / 2) * α ≤ (((A.image (· - x)) ∩ B₁).card : ℝ) / (B₁.card : ℝ)
  · exact Or.inr (Or.inl h2)
  by_cases h3 : ∃ x : ZMod M, (1 + ε / 2) * α ≤ (((A.image (· - x)) ∩ B₂).card : ℝ) / (B₂.card : ℝ)
  · exact Or.inr (Or.inr h3)
  left
  push Not at h2 h3
  have hε_or : 0 = α ∨ 0 < α := eq_or_lt_of_le hα_nn
  rcases hε_or with hα0 | hα_pos
  · refine ⟨0, ?_, ?_⟩ <;> rw [← hα0, mul_zero] <;> positivity
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, ?_, ?_⟩
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hα_nn) (by positivity)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hα_nn) (by positivity)
  push Not at hε1
  have hκ_reg : κ ≤ 1 / (100 * (B.rk : ℝ)) := by
    have hrk : (0 : ℝ) < B.rk := by exact_mod_cast B.rk_pos
    have h1 : ε * α / (1600 * (B.rk : ℝ)) ≤ 1 / (100 * (B.rk : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hεα : ε * α ≤ 1 := by nlinarith [hα_le1, hε, hε1, hα_pos]
      nlinarith [hεα, hrk]
    exact le_trans hκ_le h1
  have havg_ge : ∀ (S : Finset (ZMod M)), S.Nonempty → (∀ y, y ∈ S → -y ∈ S) → S ⊆ B.ball κ →
      (1 - ε / 8) * α ≤ iprod (muSet B.carrier) (conv (indSet A) (muSet S)) := by
    intro S hS hSsymm hSsub
    have hiprod_eq : iprod (muSet B.carrier) (conv (indSet A) (muSet S)) =
        iprod (conv (muSet B.carrier) (muSet S)) (indSet A) := by
      rw [iprod_conv_eq_dconv]
      have hd : dconv (muSet B.carrier) (muSet S) = conv (muSet B.carrier) (muSet S) := by
        rw [dconv_eq_conv_neg]
        congr 1; ext y; unfold muSet
        have hiff : -y ∈ S ↔ y ∈ S :=
          ⟨fun h => by have := hSsymm _ h; rwa [neg_neg] at this, hSsymm y⟩
        by_cases hy : y ∈ S
        · simp [hy, hiff.mpr hy]
        · have hny : -y ∉ S := fun h => hy (hiff.mp h)
          simp [hy, hny]
      rw [hd]
    rw [hiprod_eq]
    have hbase : iprod (muSet B.carrier) (indSet A) = α := by
      unfold iprod avg muSet indSet
      have hpt : ∀ x : ZMod M,
          (if x ∈ B.carrier then (M : ℝ) / (B.carrier.card : ℝ) else 0) *
          (if x ∈ A then (1 : ℝ) else 0) =
          if x ∈ A then (M : ℝ) / (B.carrier.card : ℝ) else 0 := by
        intro x
        by_cases hx : x ∈ A
        · simp [hx, hA hx]
        · simp [hx]
      simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      have hα_def : α = (A.card : ℝ) / (B.carrier.card : ℝ) := rfl
      rw [hα_def]; field_simp
    have hdiff : |iprod (conv (muSet B.carrier) (muSet S)) (indSet A) - α| ≤
        200 * (B.rk : ℝ) * κ := by
      rw [← hbase]
      have hsub : iprod (conv (muSet B.carrier) (muSet S)) (indSet A) -
          iprod (muSet B.carrier) (indSet A) =
          avg (fun x => (conv (muSet B.carrier) (muSet S) x - muSet B.carrier x) * indSet A x) := by
        unfold iprod; rw [← avg_sub]; congr 1; ext x; ring
      rw [hsub]
      have habs_avg : |avg (fun x => (conv (muSet B.carrier) (muSet S) x - muSet B.carrier x) *
            indSet A x)| ≤
          avg (fun x => |conv (muSet B.carrier) (muSet S) x - muSet B.carrier x|) := by
        unfold avg
        rw [abs_div, abs_of_pos hM]
        apply div_le_div_of_nonneg_right _ (le_of_lt hM)
        calc |∑ x : ZMod M, (conv (muSet B.carrier) (muSet S) x - muSet B.carrier x) * indSet A x|
            ≤ ∑ x : ZMod M, |(conv (muSet B.carrier) (muSet S) x - muSet B.carrier x) *
                indSet A x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : ZMod M, |conv (muSet B.carrier) (muSet S) x - muSet B.carrier x| := by
              apply Finset.sum_le_sum; intro x _
              rw [abs_mul]
              have h1 : |indSet A x| ≤ 1 := by unfold indSet; split_ifs <;> norm_num
              nlinarith [abs_nonneg (conv (muSet B.carrier) (muSet S) x - muSet B.carrier x)]
      have hl1 := bohr_conv_l1 hreg hκ_pos hκ_reg (muSet_nonneg S) (avg_muSet hS)
        (fun x hx => by
          by_contra hmem
          have hnot : x ∉ S := fun h => hmem (hSsub h)
          exact hx (by simp [muSet, hnot]))
      exact le_trans habs_avg hl1
    have h200 : 200 * (B.rk : ℝ) * κ ≤ (ε / 8) * α := by
      have hrk : (0 : ℝ) < B.rk := by exact_mod_cast B.rk_pos
      have h1 := (le_div_iff₀ (show (0 : ℝ) < 1600 * (B.rk : ℝ) by positivity)).mp hκ_le
      linarith
    have hlo := (abs_le.mp hdiff).1
    linarith
  have hg1 := havg_ge B₁ hB₁ hB₁_symm hB₁_sub
  have hg2 := havg_ge B₂ hB₂ hB₂_symm hB₂_sub
  have hsum_ge : (2 - ε / 4) * α ≤
      iprod (muSet B.carrier) (fun x => conv (indSet A) (muSet B₁) x +
        conv (indSet A) (muSet B₂) x) := by
    have hadd : iprod (muSet B.carrier) (fun x => conv (indSet A) (muSet B₁) x +
          conv (indSet A) (muSet B₂) x) =
        iprod (muSet B.carrier) (conv (indSet A) (muSet B₁)) +
        iprod (muSet B.carrier) (conv (indSet A) (muSet B₂)) := by
      unfold iprod; rw [← avg_add]; congr 1; ext x; ring
    linarith
  have hex : ∃ x : ZMod M, (2 - ε / 4) * α ≤
      conv (indSet A) (muSet B₁) x + conv (indSet A) (muSet B₂) x := by
    by_contra hall
    push Not at hall
    have hlt : iprod (muSet B.carrier) (fun x => conv (indSet A) (muSet B₁) x +
          conv (indSet A) (muSet B₂) x) < (2 - ε / 4) * α := by
      unfold iprod avg
      have hsum_lt : ∑ x : ZMod M, muSet B.carrier x *
            (conv (indSet A) (muSet B₁) x + conv (indSet A) (muSet B₂) x) <
          ∑ x : ZMod M, muSet B.carrier x * ((2 - ε / 4) * α) := by
        apply Finset.sum_lt_sum
        · intro x _
          exact mul_le_mul_of_nonneg_left (le_of_lt (hall x)) (muSet_nonneg B.carrier x)
        · refine ⟨0, Finset.mem_univ 0, ?_⟩
          have h0mem : (0 : ZMod M) ∈ B.carrier := B.zero_mem_ball (by norm_num)
          have h0pos : 0 < muSet B.carrier 0 := by
            simp only [muSet, h0mem, ↓reduceIte]
            exact div_pos hM hBc
          exact mul_lt_mul_of_pos_left (hall 0) h0pos
      have hrhs : (∑ x : ZMod M, muSet B.carrier x * ((2 - ε / 4) * α)) / (M : ℝ) =
          (2 - ε / 4) * α := by
        rw [← Finset.sum_mul, mul_div_right_comm]
        have : (∑ x : ZMod M, muSet B.carrier x) / (M : ℝ) = 1 := avg_muSet B.carrier_nonempty
        rw [this, one_mul]
      rw [← hrhs]
      exact div_lt_div_of_pos_right hsum_lt hM
    linarith
  rcases hex with ⟨x, hx⟩
  rw [hconv_card B₁ hB₁ hB₁_symm x, hconv_card B₂ hB₂ hB₂_symm x] at hx
  refine ⟨x, ?_, ?_⟩
  · nlinarith [h3 x, hε, hα_pos]
  · nlinarith [h2 x, hε, hα_pos]

/-! ## Section 4B: Croot-Sisask Almost-Periodicity, Relative Chang-Sanders, and Bohr AP -/

/-- `(k + 1)`-fold convolution `g ∗ g ∗ ⋯ ∗ g` (so `iterConv g 0 = g`). -/
private noncomputable def iterConv {M : ℕ} [NeZero M] (g : ZMod M → ℝ) : ℕ → ZMod M → ℝ
  | 0 => g
  | k + 1 => conv (iterConv g k) g

private lemma iterConv_nonneg {M : ℕ} [NeZero M] {g : ZMod M → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∀ k x, 0 ≤ iterConv g k x
  | 0, x => hg x
  | k + 1, x => conv_nonneg (iterConv_nonneg hg k) hg x

private lemma avg_iterConv {M : ℕ} [NeZero M] {g : ZMod M → ℝ} (hg : avg g = 1) :
    ∀ k, avg (iterConv g k) = 1
  | 0 => hg
  | k + 1 => by simp only [iterConv, avg_conv, avg_iterConv hg k, hg, mul_one]

private lemma dft_iterConv {M : ℕ} [NeZero M] (g : ZMod M → ℝ) (r : ZMod M) :
    ∀ k, dft (iterConv g k) r = (dft g r) ^ (k + 1)
  | 0 => by simp [iterConv]
  | k + 1 => by rw [iterConv, dft_conv, dft_iterConv g r k, ← pow_succ]

private lemma iterConv_supp_bohr {M : ℕ} [NeZero M] {B : BohrSet M} {κ : ℝ} {g : ZMod M → ℝ}
    (hsupp : ∀ x, g x ≠ 0 → x ∈ B.ball κ) :
    ∀ k x, iterConv g k x ≠ 0 → x ∈ B.ball (((k + 1 : ℕ) : ℝ) * κ)
  | 0, x, hx => by simpa [iterConv] using hsupp x hx
  | k + 1, x, hx => by
    unfold iterConv conv avg at hx
    have hsum_ne : ∑ y : ZMod M, iterConv g k y * g (x - y) ≠ 0 := fun h0 => by
      apply hx; rw [h0, zero_div]
    have hex : ∃ y : ZMod M, iterConv g k y * g (x - y) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hsum_ne (Finset.sum_eq_zero (fun y _ => hall y))
    rcases hex with ⟨y, hy⟩
    have hy1 : iterConv g k y ≠ 0 := left_ne_zero_of_mul hy
    have hy2 : g (x - y) ≠ 0 := right_ne_zero_of_mul hy
    have hm1 := iterConv_supp_bohr hsupp k y hy1
    have hm2 := hsupp (x - y) hy2
    have hadd := B.add_mem_ball hm1 hm2
    have hrew : y + (x - y) = x := add_sub_cancel y x
    have hrad : ((k + 1 : ℕ) : ℝ) * κ + κ = (((k + 1) + 1 : ℕ) : ℝ) * κ := by push_cast; ring
    rw [hrew, hrad] at hadd
    exact hadd

/-- For `|z| ≤ 1/4`, `exp (z - 1/16) ≤ 1 + z`. -/
private lemma exp_sub_sixteenth_le_one_add {z : ℝ} (hz : |z| ≤ 1 / 4) :
    Real.exp (z - 1 / 16) ≤ 1 + z := by
  have hz1 : |z| ≤ 1 := le_trans hz (by norm_num)
  have h1 : Real.exp z ≤ 1 + z + z ^ 2 := by linarith [exp_sub_one_sub_le_sq hz1]
  have hsq : z ^ 2 ≤ 1 / 16 := by
    have h := abs_le.mp hz
    nlinarith
  have h2 : Real.exp z ≤ (1 + z) * Real.exp (1 / 16) := by
    have he16 : 1 + (1 / 16 : ℝ) ≤ Real.exp (1 / 16) := by
      linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
    have hz_lo : -(1 / 4 : ℝ) ≤ z := (abs_le.mp hz).1
    -- Actually `1 + z + z^2` at `z = 1/4` is `1.3125` vs `(1.25)*(1.0625) = 1.328125`,
    -- At `z = -1/4`, `0.8125` vs `0.796875`; use `Real.exp_bound` (`n = 4`).
    have hb := Real.exp_bound hz1 (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    rw [abs_le] at hb
    norm_num at hb
    have habs : -(1 / 4 : ℝ) ≤ z ∧ z ≤ 1 / 4 := abs_le.mp hz
    have h3 : z ^ 3 ≤ (1 / 4 : ℝ) * z ^ 2 := by nlinarith [sq_nonneg z]
    have h4 : |z| ^ 4 ≤ (1 / 16 : ℝ) * z ^ 2 := by
      have hsq' : |z| ^ 2 = z ^ 2 := sq_abs z
      have hpow4 : |z| ^ 4 = |z| ^ 2 * |z| ^ 2 := by ring
      rw [hpow4, hsq']; nlinarith [sq_nonneg z]
    have hexp_tight : Real.exp z ≤ 1 + z + (1 / 2 + 1 / 24 + 5 / 1536) * z ^ 2 := by
      linarith [hb.2]
    have htight2 : (1 / 2 + 1 / 24 + 5 / 1536 : ℝ) * z ^ 2 ≤ 3 / 64 := by
      nlinarith
    have hprod : (1 + z) * (1 + 1 / 16 : ℝ) ≥ 1 + z + 3 / 64 := by nlinarith
    have hmul : (1 + z) * (1 + 1 / 16 : ℝ) ≤ (1 + z) * Real.exp (1 / 16) :=
      mul_le_mul_of_nonneg_left he16 (by linarith)
    linarith
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos (1 / 16 : ℝ))]
  exact h2

/-- Theorem 2.1 of Schoen-Sisask (Croot-Sisask `L^{2q}` almost-periodicity). -/
private lemma croot_sisask_lp {M : ℕ} [NeZero M] (A L S : Finset (ZMod M))
    (hA : A.Nonempty) (hL : L.Nonempty) (hS : S.Nonempty)
    {K ε : ℝ} (hK : 1 ≤ K)
    (hdoubl : ((Finset.univ.filter (fun z : ZMod M => ∃ a ∈ A, ∃ s ∈ S, a + s = z)).card : ℝ) ≤
      K * (A.card : ℝ))
    {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let m := Nat.ceil (192 * (q : ℝ) ^ 2 * (k : ℝ) ^ 2 / ε ^ 2)
    ∃ T : Finset (ZMod M), T ⊆ S ∧ T.Nonempty ∧
      (1 / 2 : ℝ) * (S.card : ℝ) / K ^ m ≤ (T.card : ℝ) ∧
      ∀ a b : Fin k → ZMod M, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) →
        ∑ y : ZMod M, |conv (muSet A) (indSet L) (y + ∑ j : Fin k, (a j - b j)) -
          conv (muSet A) (indSet L) y| ^ (2 * q) ≤
        ε ^ (2 * q) * (L.card : ℝ) := by
  intro m
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hLc : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hm_ge : 192 * (q : ℝ) ^ 2 * (k : ℝ) ^ 2 / ε ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos_nat : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ 192 * (q : ℝ) ^ 2 * (k : ℝ) ^ 2 / ε ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hε_pos)]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      have hqk : (1 : ℝ) ≤ (q : ℝ) ^ 2 * (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h2 : (1 : ℝ) ≤ (m : ℝ) := le_trans h1 hm_ge
    exact_mod_cast h2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos_nat
  let f : ZMod M → ℝ := conv (muSet A) (indSet L)
  have hf_eq : ∀ y : ZMod M, f y = (∑ a ∈ A, indSet L (y - a)) / (A.card : ℝ) := by
    intro y
    unfold f conv avg muSet
    have hpt : ∀ a : ZMod M,
        (if a ∈ A then (M : ℝ) / (A.card : ℝ) else 0) * indSet L (y - a) =
        if a ∈ A then ((M : ℝ) / (A.card : ℝ)) * indSet L (y - a) else 0 := by
      intro a; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    field_simp
  have hsum_f : ∑ y : ZMod M, f y = (L.card : ℝ) := by
    have h1 : avg f = (L.card : ℝ) / (M : ℝ) := by
      simp only [f, avg_conv, avg_muSet hA, avg_indSet, one_mul]
    unfold avg at h1
    exact (div_eq_iff (ne_of_gt hM)).mp h1 |>.trans (div_mul_cancel₀ _ (ne_of_gt hM))
  let emp : (Fin m → ZMod M) → ZMod M → ℝ :=
    fun v y => (∑ i : Fin m, indSet L (y - v i)) / (m : ℝ)
  set Am : Finset (Fin m → ZMod M) := Fintype.piFinset (fun _ : Fin m => A)
  have hAm_card : (Am.card : ℝ) = (A.card : ℝ) ^ m := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  -- Sum variance-sensitive `2q`-th moment bound over all `y : ZMod M`.
  have hexp_bound : (∑ v ∈ Am, ∑ y : ZMod M, (emp v y - f y) ^ (2 * q)) / ((A.card : ℝ) ^ m) ≤
      (1 / 2 : ℝ) * (ε / (2 * (k : ℝ))) ^ (2 * q) * (L.card : ℝ) := by
    rw [Finset.sum_comm, sum_div_eq]
    have hterm : ∀ y : ZMod M,
        (∑ v ∈ Am, (emp v y - f y) ^ (2 * q)) / ((A.card : ℝ) ^ m) ≤
        2 * (12 * (q : ℝ) ^ 2 / (m : ℝ)) ^ q * f y := by
      intro y
      have hb := bernoulli_even_moment_le A hA (fun a => indSet L (y - a))
        (fun a _ => by unfold indSet; split_ifs <;> simp) hm_pos_nat hq
      have hrew : ∀ v : Fin m → ZMod M,
          (∑ i : Fin m, (indSet L (y - v i) - (∑ a ∈ A, indSet L (y - a)) / (A.card : ℝ))) /
            (m : ℝ) = emp v y - f y := by
        intro v
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hm_pos), hf_eq y]
      simp_rw [hrew] at hb
      rwa [← hf_eq y] at hb
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hterm y)
    rw [← Finset.mul_sum, hsum_f] at hsum
    have hrate : 2 * (12 * (q : ℝ) ^ 2 / (m : ℝ)) ^ q ≤
        (1 / 2 : ℝ) * (ε / (2 * (k : ℝ))) ^ (2 * q) := by
      have h12 : 12 * (q : ℝ) ^ 2 / (m : ℝ) ≤ (1 / 4 : ℝ) * (ε / (2 * (k : ℝ))) ^ 2 := by
        rw [div_le_iff₀ hm_pos]
        have h1 : 192 * (q : ℝ) ^ 2 * (k : ℝ) ^ 2 ≤ (m : ℝ) * ε ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hε_pos)).mp hm_ge
        have h2 : (1 / 4 : ℝ) * (ε / (2 * (k : ℝ))) ^ 2 * (m : ℝ) =
            ((m : ℝ) * ε ^ 2) / (16 * (k : ℝ) ^ 2) := by ring
        rw [h2, le_div_iff₀ (by positivity)]
        linarith
      have hpow := pow_le_pow_left₀ (by positivity) h12 q
      rw [mul_pow, ← pow_mul] at hpow
      have h4q : (1 / 4 : ℝ) ^ q ≤ 1 / 4 := by
        have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hq
        simpa using this
      have hnn : 0 ≤ (ε / (2 * (k : ℝ))) ^ (2 * q) := by positivity
      have h2 : 2 * ((1 / 4 : ℝ) ^ q * (ε / (2 * (k : ℝ))) ^ (2 * q)) ≤
          (1 / 2 : ℝ) * (ε / (2 * (k : ℝ))) ^ (2 * q) := by nlinarith
      linarith
    have h2 := mul_le_mul_of_nonneg_right hrate (le_of_lt hLc)
    linarith
  -- Markov gives `|Good| ≥ (1/2) * |A|^m`.
  set thresh : ℝ := (ε / (2 * (k : ℝ))) ^ (2 * q) * (L.card : ℝ)
  have hthresh_pos : 0 < thresh := by positivity
  set Good : Finset (Fin m → ZMod M) :=
    Am.filter (fun v => ∑ y : ZMod M, (emp v y - f y) ^ (2 * q) ≤ thresh)
  have hGood_card : (1 / 2 : ℝ) * (A.card : ℝ) ^ m ≤ (Good.card : ℝ) := by
    have hbad : ((Am \ Good).card : ℝ) * thresh ≤
        ∑ v ∈ Am, ∑ y : ZMod M, (emp v y - f y) ^ (2 * q) := by
      calc ((Am \ Good).card : ℝ) * thresh
          = ∑ _v ∈ Am \ Good, thresh := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Am \ Good, ∑ y : ZMod M, (emp v y - f y) ^ (2 * q) := by
            apply Finset.sum_le_sum; intro v hv
            have hnot : v ∉ Good := (Finset.mem_sdiff.mp hv).2
            have hvAm : v ∈ Am := (Finset.mem_sdiff.mp hv).1
            have hgt : thresh < ∑ y : ZMod M, (emp v y - f y) ^ (2 * q) := by
              by_contra hle; push Not at hle
              exact hnot (Finset.mem_filter.mpr ⟨hvAm, hle⟩)
            exact le_of_lt hgt
        _ ≤ ∑ v ∈ Am, ∑ y : ZMod M, (emp v y - f y) ^ (2 * q) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            intro v _ _
            exact Finset.sum_nonneg (fun y _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) q)
    have hA_m_pos : 0 < (A.card : ℝ) ^ m := pow_pos hAc m
    have h1 : ((Am \ Good).card : ℝ) * thresh ≤ (1 / 2 : ℝ) * thresh * (A.card : ℝ) ^ m := by
      have := (div_le_iff₀ hA_m_pos).mp hexp_bound
      linarith
    have h2 : ((Am \ Good).card : ℝ) ≤ (1 / 2 : ℝ) * (A.card : ℝ) ^ m := by
      nlinarith
    have hsub : Good ⊆ Am := Finset.filter_subset _ Am
    have hnat : (Am \ Good).card + Good.card = Am.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hcast : ((Am \ Good).card : ℝ) + (Good.card : ℝ) = (A.card : ℝ) ^ m := by
      rw [← hAm_card]; exact_mod_cast hnat
    linarith
  -- Fiber pigeonhole on `Φ : Good ×ˢ S → (A + S)^m`, `(v, s) ↦ (fun i => v i + s)`.
  set AS : Finset (ZMod M) := Finset.univ.filter (fun z : ZMod M => ∃ a ∈ A, ∃ s ∈ S, a + s = z)
  set ASm : Finset (Fin m → ZMod M) := Fintype.piFinset (fun _ : Fin m => AS)
  have hASm_card : (ASm.card : ℝ) ≤ K ^ m * (A.card : ℝ) ^ m := by
    have hc : (ASm.card : ℝ) = (AS.card : ℝ) ^ m := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    rw [hc, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hdoubl m
  let Φ : (Fin m → ZMod M) × ZMod M → (Fin m → ZMod M) := fun p i => p.1 i + p.2
  have hΦ_maps : ∀ p ∈ Good ×ˢ S, Φ p ∈ ASm := by
    intro ⟨v, s⟩ hp
    rw [Finset.mem_product] at hp
    have hv : v ∈ Am := (Finset.mem_filter.mp hp.1).1
    rw [Fintype.mem_piFinset] at hv ⊢
    intro i
    simp only [AS, Φ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v i, hv i, s, hp.2, rfl⟩
  have hASm_ne : ASm.Nonempty := by
    rcases hA with ⟨a, ha⟩; rcases hS with ⟨s, hs⟩
    refine ⟨fun _ => a + s, ?_⟩
    rw [Fintype.mem_piFinset]; intro _
    simp only [AS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨a, ha, s, hs, rfl⟩
  have hASm_pos : (0 : ℝ) < ASm.card := by exact_mod_cast hASm_ne.card_pos
  have hex_w : ∃ w ∈ ASm,
      ((Good ×ˢ S).card : ℝ) / (ASm.card : ℝ) ≤
        (((Good ×ˢ S).filter (fun p => Φ p = w)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ w ∈ ASm, (((Good ×ˢ S).filter (fun p => Φ p = w)).card : ℝ) <
        ∑ _w ∈ ASm, ((Good ×ˢ S).card : ℝ) / (ASm.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hASm_ne hall
    have hfib : ((Good ×ˢ S).card : ℝ) =
        ∑ w ∈ ASm, (((Good ×ˢ S).filter (fun p => Φ p = w)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise hΦ_maps
    rw [← hfib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hASm_pos)] at hsum_lt
    exact lt_irrefl _ hsum_lt
  rcases hex_w with ⟨w, _, hw_card⟩
  set T : Finset (ZMod M) := S.filter (fun s => (fun i => w i - s) ∈ Good)
  have hT_card_eq : T.card = ((Good ×ˢ S).filter (fun p => Φ p = w)).card := by
    refine Finset.card_bij (fun s _ => ((fun i => w i - s), s)) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_product.mpr ⟨hs.2, hs.1⟩, ?_⟩
      ext i; simp [Φ]
    · intro s₁ _ s₂ _ heq; exact congrArg Prod.snd heq
    · intro ⟨v, s⟩ hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      have hv_eq : v = fun i => w i - s := by
        ext i; have := congrFun hp.2 i; dsimp only [Φ] at this; exact eq_sub_of_add_eq this
      refine ⟨s, Finset.mem_filter.mpr ⟨hp.1.2, hv_eq ▸ hp.1.1⟩, ?_⟩
      exact Prod.ext hv_eq.symm rfl
  have hT_ge : (1 / 2 : ℝ) * (S.card : ℝ) / K ^ m ≤ (T.card : ℝ) := by
    have hprod_card : ((Good ×ˢ S).card : ℝ) = (Good.card : ℝ) * (S.card : ℝ) := by
      rw [Finset.card_product]; push_cast; rfl
    have h1 : (1 / 2 : ℝ) * (A.card : ℝ) ^ m * (S.card : ℝ) ≤ ((Good ×ˢ S).card : ℝ) := by
      rw [hprod_card]; exact mul_le_mul_of_nonneg_right hGood_card (le_of_lt hSc)
    have hKm_pos : (0 : ℝ) < K ^ m := pow_pos (by linarith) m
    have hAm_pos : (0 : ℝ) < (A.card : ℝ) ^ m := pow_pos hAc m
    have h2 : (1 / 2 : ℝ) * (S.card : ℝ) / K ^ m ≤
        ((Good ×ˢ S).card : ℝ) / (ASm.card : ℝ) := by
      calc (1 / 2 : ℝ) * (S.card : ℝ) / K ^ m
          = ((1 / 2 : ℝ) * (A.card : ℝ) ^ m * (S.card : ℝ)) / (K ^ m * (A.card : ℝ) ^ m) := by
            field_simp
        _ ≤ ((Good ×ˢ S).card : ℝ) / (K ^ m * (A.card : ℝ) ^ m) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ ((Good ×ˢ S).card : ℝ) / (ASm.card : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hASm_pos hASm_card
    rw [hT_card_eq]; exact le_trans h2 hw_card
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (S.card : ℝ) / K ^ m := by
      have : (0 : ℝ) < K ^ m := pow_pos (by linarith) m
      positivity
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hT_ge
    linarith
  refine ⟨T, Finset.filter_subset _ S, hT_ne, hT_ge, ?_⟩
  -- Telescoping + `jensen_pow` over `2k` terms.
  intro a b ha hb
  let ps : ℕ → ZMod M := fun r => ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r), (a j - b j)
  have hps_0 : ps 0 = 0 := by simp [ps]
  have hps_k : ps k = ∑ j : Fin k, (a j - b j) := by
    simp only [ps]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j; simp
  have hps_step : ∀ j : Fin k, ps (j.1 + 1) = ps j.1 + (a j - b j) := by
    intro j
    have hfilt : Finset.univ.filter (fun i : Fin k => i.1 < j.1 + 1) =
        insert j (Finset.univ.filter (fun i : Fin k => i.1 < j.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
        · exact Or.inl (Fin.ext heq)
        · exact Or.inr hlt'
      · rintro (rfl | hlt') <;> omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin k => i.1 < j.1) := by simp
    simp only [ps, hfilt, Finset.sum_insert hnot, add_comm]
  have hemp_shift : ∀ (s₁ s₂ : ZMod M) (z : ZMod M),
      emp (fun i => w i - s₂) (z + (s₁ - s₂)) = emp (fun i => w i - s₁) z := by
    intro s₁ s₂ z
    unfold emp
    congr 1; apply Finset.sum_congr rfl; intro i _
    congr 1; ring
  have hpt_y : ∀ y : ZMod M,
      |f (y + ∑ j : Fin k, (a j - b j)) - f y| ^ (2 * q) ≤
      (2 * (k : ℝ)) ^ (2 * q - 1) *
        ∑ j : Fin k,
          ((emp (fun i => w i - b j) (y + ps (j.1 + 1)) - f (y + ps (j.1 + 1))) ^ (2 * q) +
           (emp (fun i => w i - a j) (y + ps j.1) - f (y + ps j.1)) ^ (2 * q)) := by
    intro y
    have htele_y : f (y + ∑ j : Fin k, (a j - b j)) - f y =
        ∑ j : Fin k, (f (y + ps (j.1 + 1)) - f (y + ps j.1)) := by
      rw [← hps_k]
      have h1 : ∀ r : ℕ, r ≤ k →
          f (y + ps r) - f y =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < r),
            (f (y + ps (j.1 + 1)) - f (y + ps j.1)) := by
        intro r
        induction r with
        | zero => intro _; simp [hps_0]
        | succ r ih =>
          intro hr
          have hrk : r < k := by omega
          let jr : Fin k := ⟨r, hrk⟩
          have hfilt : Finset.univ.filter (fun j : Fin k => j.1 < r + 1) =
              insert jr (Finset.univ.filter (fun j : Fin k => j.1 < r)) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hlt
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
              · exact Or.inl (Fin.ext heq)
              · exact Or.inr hlt'
            · rintro (rfl | hlt') <;> [simp [jr]; omega]
          have hnot : jr ∉ Finset.univ.filter (fun j : Fin k => j.1 < r) := by simp [jr]
          rw [hfilt, Finset.sum_insert hnot, ← ih (by omega)]
          simp only [jr]; ring
      have hfin := h1 k le_rfl
      rw [hfin]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext j; simp
    let u : Fin k × Bool → ℝ := fun p =>
      if p.2 then |emp (fun i => w i - b p.1) (y + ps (p.1.1 + 1)) - f (y + ps (p.1.1 + 1))|
      else |emp (fun i => w i - a p.1) (y + ps p.1.1) - f (y + ps p.1.1)|
    have habs_le : |f (y + ∑ j : Fin k, (a j - b j)) - f y| ≤ ∑ p : Fin k × Bool, u p := by
      rw [htele_y]
      calc |∑ j : Fin k, (f (y + ps (j.1 + 1)) - f (y + ps j.1))|
          ≤ ∑ j : Fin k, |f (y + ps (j.1 + 1)) - f (y + ps j.1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k,
              (|emp (fun i => w i - b j) (y + ps (j.1 + 1)) - f (y + ps (j.1 + 1))| +
               |emp (fun i => w i - a j) (y + ps j.1) - f (y + ps j.1)|) := by
            apply Finset.sum_le_sum; intro j _
            have hsh := hemp_shift (a j) (b j) (y + ps j.1)
            have harg : y + ps j.1 + (a j - b j) = y + ps (j.1 + 1) := by
              rw [hps_step j]; ring
            rw [harg] at hsh
            have hsplit : f (y + ps (j.1 + 1)) - f (y + ps j.1) =
                -(emp (fun i => w i - b j) (y + ps (j.1 + 1)) - f (y + ps (j.1 + 1))) +
                (emp (fun i => w i - a j) (y + ps j.1) - f (y + ps j.1)) := by
              linarith
            rw [hsplit]
            calc |-(emp (fun i => w i - b j) (y + ps (j.1 + 1)) - f (y + ps (j.1 + 1))) +
                    (emp (fun i => w i - a j) (y + ps j.1) - f (y + ps j.1))|
                ≤ |-(emp (fun i => w i - b j) (y + ps (j.1 + 1)) - f (y + ps (j.1 + 1)))| +
                  |emp (fun i => w i - a j) (y + ps j.1) - f (y + ps j.1)| := abs_add_le _ _
              _ = _ := by rw [abs_neg]
        _ = ∑ p : Fin k × Bool, u p := by
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl; intro j _
            rw [Fintype.sum_bool]; simp [u]
    have hjen := jensen_pow (Finset.univ : Finset (Fin k × Bool))
      (fun _ => 1 / (2 * (k : ℝ))) u
      (fun _ _ => by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_bool]; field_simp)
      (fun p _ => by simp only [u]; split_ifs <;> exact abs_nonneg _)
      (2 * q)
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow] at hjen
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hpow_le : (∑ p : Fin k × Bool, u p) ^ (2 * q) ≤
        (2 * (k : ℝ)) ^ (2 * q - 1) * ∑ p : Fin k × Bool, (u p) ^ (2 * q) := by
      have hmul := mul_le_mul_of_nonneg_left hjen (pow_nonneg (le_of_lt h2k_pos) (2 * q))
      have hl : (2 * (k : ℝ)) ^ (2 * q) * ((1 / (2 * (k : ℝ))) ^ (2 * q) *
          (∑ p : Fin k × Bool, u p) ^ (2 * q)) = (∑ p : Fin k × Bool, u p) ^ (2 * q) := by
        rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (ne_of_gt h2k_pos), one_pow, one_mul]
      have hr : (2 * (k : ℝ)) ^ (2 * q) * (1 / (2 * (k : ℝ)) *
          ∑ p : Fin k × Bool, u p ^ (2 * q)) =
          (2 * (k : ℝ)) ^ (2 * q - 1) * ∑ p : Fin k × Bool, u p ^ (2 * q) := by
        rw [← mul_assoc]
        congr 1
        have hsub : 2 * q = (2 * q - 1) + 1 := by omega
        conv_lhs => rw [hsub, pow_succ]
        field_simp
      linarith
    have hsum_u : ∑ p : Fin k × Bool, (u p) ^ (2 * q) =
        ∑ j : Fin k,
          ((emp (fun i => w i - b j) (y + ps (j.1 + 1)) - f (y + ps (j.1 + 1))) ^ (2 * q) +
           (emp (fun i => w i - a j) (y + ps j.1) - f (y + ps j.1)) ^ (2 * q)) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro j _
      rw [Fintype.sum_bool]
      simp only [u, ↓reduceIte, Bool.false_eq_true]
      rw [pow_mul, pow_mul, pow_mul, pow_mul, sq_abs, sq_abs]
    rw [hsum_u] at hpow_le
    exact le_trans (pow_le_pow_left₀ (abs_nonneg _) habs_le (2 * q)) hpow_le
  have hsum_y := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hpt_y y)
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum_y
  have hinner : ∀ j : Fin k,
      ∑ y : ZMod M,
        ((emp (fun i => w i - b j) (y + ps (j.1 + 1)) - f (y + ps (j.1 + 1))) ^ (2 * q) +
         (emp (fun i => w i - a j) (y + ps j.1) - f (y + ps j.1)) ^ (2 * q)) ≤
      2 * thresh := by
    intro j
    rw [Finset.sum_add_distrib]
    have htr1 : ∑ y : ZMod M,
        (emp (fun i => w i - b j) (y + ps (j.1 + 1)) - f (y + ps (j.1 + 1))) ^ (2 * q) =
        ∑ z : ZMod M, (emp (fun i => w i - b j) z - f z) ^ (2 * q) :=
      Fintype.sum_equiv (Equiv.addRight (ps (j.1 + 1))) _ _ (fun _ => rfl)
    have htr2 : ∑ y : ZMod M,
        (emp (fun i => w i - a j) (y + ps j.1) - f (y + ps j.1)) ^ (2 * q) =
        ∑ z : ZMod M, (emp (fun i => w i - a j) z - f z) ^ (2 * q) :=
      Fintype.sum_equiv (Equiv.addRight (ps j.1)) _ _ (fun _ => rfl)
    have hb_good : (fun i => w i - b j) ∈ Good := (Finset.mem_filter.mp (hb j)).2
    have ha_good : (fun i => w i - a j) ∈ Good := (Finset.mem_filter.mp (ha j)).2
    have hle1 : ∑ z : ZMod M, (emp (fun i => w i - b j) z - f z) ^ (2 * q) ≤ thresh :=
      (Finset.mem_filter.mp hb_good).2
    have hle2 : ∑ z : ZMod M, (emp (fun i => w i - a j) z - f z) ^ (2 * q) ≤ thresh :=
      (Finset.mem_filter.mp ha_good).2
    linarith
  have hsum_j : ∑ j : Fin k, ∑ y : ZMod M,
      ((emp (fun i => w i - b j) (y + ps (j.1 + 1)) - f (y + ps (j.1 + 1))) ^ (2 * q) +
       (emp (fun i => w i - a j) (y + ps j.1) - f (y + ps j.1)) ^ (2 * q)) ≤
      (k : ℝ) * (2 * thresh) := by
    calc _ ≤ ∑ _j : Fin k, (2 * thresh) := Finset.sum_le_sum (fun j _ => hinner j)
      _ = (k : ℝ) * (2 * thresh) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hfinal : (2 * (k : ℝ)) ^ (2 * q - 1) * ((k : ℝ) * (2 * thresh)) =
      ε ^ (2 * q) * (L.card : ℝ) := by
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hsub : 2 * q = (2 * q - 1) + 1 := by omega
    have h1 : (2 * (k : ℝ)) ^ (2 * q - 1) * (2 * (k : ℝ)) = (2 * (k : ℝ)) ^ (2 * q) := by
      conv_rhs => rw [hsub, pow_succ]
    simp only [thresh]
    have h2 : (2 * (k : ℝ)) ^ (2 * q - 1) * ((k : ℝ) * (2 * ((ε / (2 * (k : ℝ))) ^ (2 * q) *
        (L.card : ℝ)))) =
        ((2 * (k : ℝ)) ^ (2 * q - 1) * (2 * (k : ℝ))) * (ε / (2 * (k : ℝ))) ^ (2 * q) *
        (L.card : ℝ) := by ring
    rw [h2, h1, ← mul_pow, mul_div_cancel₀ _ (ne_of_gt h2k_pos)]
  have hnn : 0 ≤ (2 * (k : ℝ)) ^ (2 * q - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_j hnn
  linarith

/-- Theorem 5.1 of Schoen-Sisask (`L^∞` almost-periodicity of 3-fold convolutions,
via `jensen_pow`). -/
private lemma croot_sisask_linfty {M : ℕ} [NeZero M] (A Mset L S : Finset (ZMod M))
    (hA : A.Nonempty) (hMset : Mset.Nonempty) (hL : L.Nonempty) (hS : S.Nonempty)
    {K ε : ℝ} (hK : 1 ≤ K)
    (hdoubl : ((Finset.univ.filter (fun z : ZMod M => ∃ a ∈ A, ∃ s ∈ S, a + s = z)).card : ℝ) ≤
      K * (A.card : ℝ))
    {k : ℕ} (hk : 1 ≤ k) (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let q := max 1 (Nat.ceil (Real.log (2 * (L.card : ℝ) / (Mset.card : ℝ))))
    let m := Nat.ceil (192 * (q : ℝ) ^ 2 * (k : ℝ) ^ 2 / (ε / 2) ^ 2)
    ∃ T : Finset (ZMod M), T ⊆ S ∧ T.Nonempty ∧
      (1 / 2 : ℝ) * (S.card : ℝ) / K ^ m ≤ (T.card : ℝ) ∧
      ∀ a b : Fin k → ZMod M, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) → ∀ z : ZMod M,
        |conv (muSet Mset) (conv (muSet A) (indSet L)) (z + ∑ j : Fin k, (a j - b j)) -
          conv (muSet Mset) (conv (muSet A) (indSet L)) z| ≤ ε := by
  intro q m
  have hq : 1 ≤ q := le_max_left 1 _
  have hMc : (0 : ℝ) < Mset.card := by exact_mod_cast hMset.card_pos
  have hLc : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  obtain ⟨T, hTsub, hTne, hTcard, hlp⟩ :=
    croot_sisask_lp A L S hA hL hS hK hdoubl hq hk (ε := ε / 2) (by linarith) (by linarith)
  refine ⟨T, hTsub, hTne, hTcard, ?_⟩
  intro a b ha hb z
  set x : ZMod M := ∑ j : Fin k, (a j - b j)
  let f : ZMod M → ℝ := conv (muSet A) (indSet L)
  have hconv_eq : ∀ w : ZMod M, conv (muSet Mset) f w =
      (∑ u ∈ Mset, f (w - u)) / (Mset.card : ℝ) := by
    intro w
    unfold conv avg muSet
    have hpt : ∀ u : ZMod M,
        (if u ∈ Mset then (M : ℝ) / (Mset.card : ℝ) else 0) * f (w - u) =
        if u ∈ Mset then ((M : ℝ) / (Mset.card : ℝ)) * f (w - u) else 0 := by
      intro u; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    field_simp
  have hdiff : |conv (muSet Mset) f (z + x) - conv (muSet Mset) f z| ≤
      ∑ u ∈ Mset, (1 / (Mset.card : ℝ)) * |f (z - u + x) - f (z - u)| := by
    rw [hconv_eq (z + x), hconv_eq z, ← sub_div, ← Finset.sum_sub_distrib,
      abs_div, abs_of_pos hMc, ← Finset.mul_sum, one_div, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hMc)
    calc |∑ u ∈ Mset, (f (z + x - u) - f (z - u))|
        ≤ ∑ u ∈ Mset, |f (z + x - u) - f (z - u)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ Mset, |f (z - u + x) - f (z - u)| := by
          apply Finset.sum_congr rfl; intro u _
          have : z + x - u = z - u + x := by ring
          rw [this]
  have hjen := jensen_pow Mset (fun _ => 1 / (Mset.card : ℝ))
    (fun u => |f (z - u + x) - f (z - u)|)
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun _ _ => abs_nonneg _) (2 * q)
  have hpow : |conv (muSet Mset) f (z + x) - conv (muSet Mset) f z| ^ (2 * q) ≤ ε ^ (2 * q) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff (2 * q)
    have h2 : ∑ u ∈ Mset, (1 / (Mset.card : ℝ)) * |f (z - u + x) - f (z - u)| ^ (2 * q) ≤
        (1 / (Mset.card : ℝ)) * ∑ y : ZMod M, |f (y + x) - f y| ^ (2 * q) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have heq : ∑ y : ZMod M, |f (y + x) - f y| ^ (2 * q) =
          ∑ u : ZMod M, |f (z - u + x) - f (z - u)| ^ (2 * q) :=
        (Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun _ => rfl)).symm
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mset)
        (fun _ _ _ => pow_nonneg (abs_nonneg _) _)
    have h3 : (L.card : ℝ) / (Mset.card : ℝ) ≤ (2 : ℝ) ^ (2 * q) := by
      have hle_nat : Nat.ceil (Real.log (2 * (L.card : ℝ) / (Mset.card : ℝ))) ≤ q :=
        le_max_right 1 _
      have hlog : Real.log (2 * (L.card : ℝ) / (Mset.card : ℝ)) ≤ (q : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hle_nat)
      have hexp : 2 * (L.card : ℝ) / (Mset.card : ℝ) ≤ Real.exp (q : ℝ) :=
        (Real.log_le_iff_le_exp (by positivity)).mp hlog
      have hexp_le : Real.exp (q : ℝ) ≤ (2 : ℝ) ^ (2 * q) := by
        have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        have hq4 : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by rw [← Real.exp_nat_mul]; simp
        rw [hq4, pow_mul]
        calc (Real.exp 1) ^ q ≤ (4 : ℝ) ^ q := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he4 q
          _ = ((2 : ℝ) ^ 2) ^ q := by norm_num
      have hpos : 0 < (L.card : ℝ) / (Mset.card : ℝ) := by positivity
      linarith [show 2 * (L.card : ℝ) / (Mset.card : ℝ) =
        2 * ((L.card : ℝ) / (Mset.card : ℝ)) by ring]
    have hlp_z := hlp a b ha hb
    have h4 : (1 / (Mset.card : ℝ)) * ((ε / 2) ^ (2 * q) * (L.card : ℝ)) ≤ ε ^ (2 * q) := by
      have hrew : (1 / (Mset.card : ℝ)) * ((ε / 2) ^ (2 * q) * (L.card : ℝ)) =
          ((L.card : ℝ) / (Mset.card : ℝ)) * (ε / 2) ^ (2 * q) := by ring
      rw [hrew]
      calc ((L.card : ℝ) / (Mset.card : ℝ)) * (ε / 2) ^ (2 * q)
          ≤ (2 : ℝ) ^ (2 * q) * (ε / 2) ^ (2 * q) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = ε ^ (2 * q) := by rw [← mul_pow]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left hlp_z (show 0 ≤ 1 / (Mset.card : ℝ) by positivity)
    linarith
  exact le_of_pow_le_pow_left₀ (by omega) (le_of_lt hε_pos) hpow

/-- `zchar` of a finite sum of characters equals the product of characters. -/
private lemma zchar_sum_left {M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι)
    (γ : ι → ZMod M) (x : ZMod M) :
    zchar (∑ i ∈ s, γ i) x = ∏ i ∈ s, zchar (γ i) x := by
  induction s using Finset.induction_on with
  | empty => simp [zchar_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zchar_add_left, ih]

/-- Triangle inequality for `chiDist` on a finite sum of characters. -/
private lemma chiDist_sum_left_le {M : ℕ} [NeZero M] {ι : Type*} (s : Finset ι)
    (γ : ι → ZMod M) (x : ZMod M) :
    chiDist (∑ i ∈ s, γ i) x ≤ ∑ i ∈ s, chiDist (γ i) x := by
  induction s using Finset.induction_on with
  | empty => simp [chiDist, zchar_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : chiDist (γ a + ∑ i ∈ s, γ i) x ≤ chiDist (γ a) x + chiDist (∑ i ∈ s, γ i) x := by
      have hc : ∀ r, chiDist r x = chiDist x r := fun r => by unfold chiDist; rw [zchar_comm]
      rw [hc, hc, hc]
      exact chiDist_add_le x (γ a) (∑ i ∈ s, γ i)
    linarith

private lemma zchar_neg_left {M : ℕ} [NeZero M] (r x : ZMod M) :
    zchar (-r) x = star (zchar r x) := by
  rw [zchar_comm, zchar_neg_right, zchar_comm]

/-- For real-valued `f`, `dft f (-r) = star (dft f r)`. -/
private lemma dft_neg {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (r : ZMod M) :
    dft f (-r) = star (dft f r) := by
  unfold dft
  rw [Complex.star_def, map_div₀, map_sum, Complex.conj_natCast]
  refine congrArg (· / (M : ℂ)) ?_
  apply Finset.sum_congr rfl; intro x _
  rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, ← zchar_neg_left]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hgs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hgs hfs (le_trans hfa hga)

private lemma norm_dft_neg {M : ℕ} [NeZero M] (f : ZMod M → ℝ) (r : ZMod M) :
    ‖dft f (-r)‖ = ‖dft f r‖ := by
  rw [dft_neg, Complex.star_def, Complex.norm_conj]

/-- `B₁`-dissociated predicate for Relative Chang-Sanders (Proposition 5.3). -/
private def IsDissoc {M : ℕ} [NeZero M] (B₁ : BohrSet M) (Λ : Finset (ZMod M)) : Prop :=
  ∀ f : ZMod M → Fin 3, (∀ r ∉ Λ, f r = 0) → (∃ r ∈ Λ, f r ≠ 0) →
    ‖dft (muSet B₁.carrier) (∑ r ∈ Λ, if f r = 1 then r else if f r = 2 then -r else 0)‖ < 1 / 2

/-- Half 1 of Relative Chang-Sanders: every `B₁`-dissociated subset of `Spec_{1/2}(μ_X)`
has size `< m`. -/
private lemma chang_sanders_dissoc_card_lt {M : ℕ} [NeZero M] {B : BohrSet M} (hreg : B.Regular)
    {X : Finset (ZMod M)} (hXsub : X ⊆ B.carrier) (hXne : X.Nonempty)
    {m : ℕ} (hm_ge1 : 1 ≤ m)
    (hm_exp : 8 / ((X.card : ℝ) / (B.carrier.card : ℝ)) ≤ Real.exp ((m : ℝ) / 16))
    {κ₁ : ℝ} (hκ₁_pos : 0 < κ₁) (hκ₁_hi : κ₁ ≤ 1) :
    let κ₀ : ℝ := 1 / (400 * (B.rk : ℝ) * (m : ℝ))
    let B₁ : BohrSet M := (B.dilate κ₀ (by
      have : (0 : ℝ) < B.rk := by exact_mod_cast B.rk_pos
      have : (0 : ℝ) < m := by exact_mod_cast hm_ge1
      positivity)).dilate κ₁ hκ₁_pos
    ∀ Λ : Finset (ZMod M), (∀ γ ∈ Λ, 1 / 2 ≤ ‖dft (muSet X) γ‖) → IsDissoc B₁ Λ →
      Λ.card < m := by
  intro κ₀ B₁ Λ hΛspec hΛdis
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
  have hXc : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
  set σ : ℝ := (X.card : ℝ) / (B.carrier.card : ℝ)
  have hσ_pos : 0 < σ := div_pos hXc hBc
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge1
  have hrk_pos : (0 : ℝ) < B.rk := by exact_mod_cast B.rk_pos
  have hκ₀_pos : 0 < κ₀ := by positivity
  have hB₁_sub : B₁.carrier ⊆ B.ball (κ₁ * κ₀) := by
    intro x hx
    rw [BohrSet.dilate_carrier, BohrSet.dilate_ball] at hx
    exact hx
  by_contra hge
  push Not at hge
  obtain ⟨Λ', hΛ'sub, hΛ'card⟩ := Finset.exists_subset_card_eq hge
  have hΛ'dis : IsDissoc B₁ Λ' := by
    intro f hsupp hne
    have hf_sub : ∀ r ∉ Λ, f r = 0 := fun r hr => hsupp r (fun h => hr (hΛ'sub h))
    rcases hne with ⟨r₀, hr₀, hfr₀⟩
    have h1 := hΛdis f hf_sub ⟨r₀, hΛ'sub hr₀, hfr₀⟩
    have hsum_eq : (∑ r ∈ Λ, if f r = 1 then r else if f r = 2 then -r else 0) =
        (∑ r ∈ Λ', if f r = 1 then r else if f r = 2 then -r else 0) := by
      symm
      apply Finset.sum_subset hΛ'sub
      intro r _ hr
      rw [hsupp r hr]; norm_num
    rwa [hsum_eq] at h1
  let c : ZMod M → ℂ := fun r => star (dft (muSet X) r) / (‖dft (muSet X) r‖ : ℂ)
  have hc_norm : ∀ r ∈ Λ', ‖c r‖ = 1 := by
    intro r hr
    have hrSpec : 1 / 2 ≤ ‖dft (muSet X) r‖ := hΛspec r (hΛ'sub hr)
    have hpos : 0 < ‖dft (muSet X) r‖ := by linarith
    simp only [c, norm_div, Complex.star_def, Complex.norm_conj, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hpos, div_self (ne_of_gt hpos)]
  have hc_re : ∀ r ∈ Λ', (c r * dft (muSet X) r).re = ‖dft (muSet X) r‖ := by
    intro r hr
    have hrSpec : 1 / 2 ≤ ‖dft (muSet X) r‖ := hΛspec r (hΛ'sub hr)
    have hpos : 0 < ‖dft (muSet X) r‖ := by linarith
    have hmul : c r * dft (muSet X) r = (‖dft (muSet X) r‖ : ℂ) := by
      simp only [c]
      rw [div_mul_eq_mul_div, mul_comm (star _), Complex.star_def, Complex.mul_conj', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))]
    rw [hmul, Complex.ofReal_re]
  let F : ZMod M → ℝ := fun x => ∑ r ∈ Λ', (c r * zchar r x).re
  let P : ZMod M → ℝ := fun x => ∏ r ∈ Λ', (1 + (1 / 4 : ℝ) * (c r * zchar r x).re)
  have hP_nn : ∀ x : ZMod M, 0 ≤ P x := by
    intro x
    apply Finset.prod_nonneg; intro r hr
    have habs : |(c r * zchar r x).re| ≤ 1 := by
      calc |(c r * zchar r x).re| ≤ ‖c r * zchar r x‖ := Complex.abs_re_le_norm _
        _ = 1 := by rw [norm_mul, hc_norm r hr, norm_zchar, mul_one]
    linarith [(abs_le.mp habs).1]
  have hP_ge_exp : ∀ x : ZMod M, Real.exp ((1 / 4 : ℝ) * F x - (m : ℝ) / 16) ≤ P x := by
    intro x
    have hexp_eq : Real.exp ((1 / 4 : ℝ) * F x - (m : ℝ) / 16) =
        ∏ r ∈ Λ', Real.exp ((1 / 4 : ℝ) * (c r * zchar r x).re - 1 / 16) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, hΛ'card, nsmul_eq_mul]
      simp only [F]; ring
    rw [hexp_eq]
    apply finset_prod_le_prod_real
    · intro r _; exact le_of_lt (Real.exp_pos _)
    · intro r hr
      have habs : |(1 / 4 : ℝ) * (c r * zchar r x).re| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        have h1 : |(c r * zchar r x).re| ≤ 1 := by
          calc |(c r * zchar r x).re| ≤ ‖c r * zchar r x‖ := Complex.abs_re_le_norm _
            _ = 1 := by rw [norm_mul, hc_norm r hr, norm_zchar, mul_one]
        linarith
      exact exp_sub_sixteenth_le_one_add habs
  have hF_avg : (m : ℝ) / 2 ≤ iprod (muSet X) F := by
    have hterm : ∀ r : ZMod M, iprod (muSet X) (fun x => (c r * zchar r x).re) =
        (c r * dft (muSet X) r).re := by
      intro r
      unfold iprod avg dft
      have hsum : (∑ x : ZMod M, muSet X x * (c r * zchar r x).re) =
          (c r * ∑ x : ZMod M, (muSet X x : ℂ) * zchar r x).re := by
        rw [Finset.mul_sum, Complex.re_sum]
        apply Finset.sum_congr rfl; intro x _
        have h1 : c r * ((muSet X x : ℂ) * zchar r x) = (muSet X x : ℂ) * (c r * zchar r x) := by
          ring
        rw [h1, Complex.re_ofReal_mul]
      rw [hsum, ← mul_div_assoc]
      have hdiv : ((c r * ∑ x : ZMod M, (muSet X x : ℂ) * zchar r x) / (M : ℂ)).re =
          (c r * ∑ x : ZMod M, (muSet X x : ℂ) * zchar r x).re / (M : ℝ) := by
        rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
          mul_comm _ (((M : ℝ)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul, mul_comm, ← div_eq_mul_inv]
      rw [hdiv]
    have hsum_ip : iprod (muSet X) F =
        ∑ r ∈ Λ', iprod (muSet X) (fun x => (c r * zchar r x).re) := by
      unfold iprod avg F
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, sum_div_eq]
    rw [hsum_ip]
    calc (m : ℝ) / 2 = ∑ _r ∈ Λ', (1 / 2 : ℝ) := by
          rw [Finset.sum_const, hΛ'card, nsmul_eq_mul]; ring
      _ ≤ ∑ r ∈ Λ', iprod (muSet X) (fun x => (c r * zchar r x).re) := by
          apply Finset.sum_le_sum; intro r hr
          rw [hterm r, hc_re r hr]
          exact hΛspec r (hΛ'sub hr)
  have hlow : σ * Real.exp ((m : ℝ) / 16) ≤ iprod (muSet B.carrier) P := by
    have h1 : σ * iprod (muSet X) P ≤ iprod (muSet B.carrier) P := by
      unfold iprod avg muSet
      rw [← mul_div_assoc, Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ (le_of_lt hM)
      apply Finset.sum_le_sum; intro x _
      by_cases hx : x ∈ X
      · simp only [hx, hXsub hx, ↓reduceIte]
        have hrew : σ * ((M : ℝ) / (X.card : ℝ) * P x) = (M : ℝ) / (B.carrier.card : ℝ) * P x := by
          simp only [σ]; field_simp
        rw [hrew]
      · simp only [hx, ↓reduceIte, zero_mul, mul_zero]
        split_ifs
        · exact mul_nonneg (div_nonneg (le_of_lt hM) (le_of_lt hBc)) (hP_nn x)
        · simp
    have hjen : Real.exp ((1 / 4 : ℝ) * iprod (muSet X) F - (m : ℝ) / 16) ≤
        iprod (muSet X) (fun x => Real.exp ((1 / 4 : ℝ) * F x - (m : ℝ) / 16)) := by
      have hraw := jensen_exp X (fun _ => 1 / (X.card : ℝ))
        (fun x => (1 / 4 : ℝ) * F x - (m : ℝ) / 16)
        (fun _ _ => by positivity)
        (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp)
      have havg_X : ∀ g : ZMod M → ℝ, iprod (muSet X) g =
          ∑ x ∈ X, (1 / (X.card : ℝ)) * g x := by
        intro g
        unfold iprod avg muSet
        have hpt : ∀ x : ZMod M, (if x ∈ X then (M : ℝ) / (X.card : ℝ) else 0) * g x =
            if x ∈ X then ((M : ℝ) / (X.card : ℝ)) * g x else 0 := fun x => by split_ifs <;> ring
        simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        field_simp
      rw [havg_X, havg_X] at *
      have hsum_eq : ∑ x ∈ X, (1 / (X.card : ℝ)) * ((1 / 4 : ℝ) * F x - (m : ℝ) / 16) =
          (1 / 4 : ℝ) * (∑ x ∈ X, (1 / (X.card : ℝ)) * F x) - (m : ℝ) / 16 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro x _; ring
        · rw [Finset.sum_const, nsmul_eq_mul]; field_simp
      rwa [hsum_eq] at hraw
    have h2 : iprod (muSet X) (fun x => Real.exp ((1 / 4 : ℝ) * F x - (m : ℝ) / 16)) ≤
        iprod (muSet X) P :=
      avg_mono (fun x => mul_le_mul_of_nonneg_left (hP_ge_exp x) (muSet_nonneg X x))
    have h3 : Real.exp ((m : ℝ) / 16) ≤ Real.exp ((1 / 4 : ℝ) * iprod (muSet X) F - (m : ℝ) / 16) :=
      Real.exp_le_exp.mpr (by linarith)
    have h4 : σ * Real.exp ((m : ℝ) / 16) ≤ σ * iprod (muSet X) P :=
      mul_le_mul_of_nonneg_left (le_trans h3 (le_trans hjen h2)) (le_of_lt hσ_pos)
    exact le_trans h4 h1
  let ν₁ : ZMod M → ℝ := dconv (muSet B₁.carrier) (muSet B₁.carrier)
  let νm : ZMod M → ℝ := iterConv ν₁ (m - 1)
  have hν₁_nn : ∀ x, 0 ≤ ν₁ x := dconv_nonneg (muSet_nonneg _) (muSet_nonneg _)
  have hν₁_avg : avg ν₁ = 1 := by rw [avg_dconv, avg_muSet B₁.carrier_nonempty, mul_one]
  have hν₁_supp : ∀ x, ν₁ x ≠ 0 → x ∈ B.ball (2 * (κ₁ * κ₀)) := by
    intro x hx
    unfold ν₁ dconv avg muSet at hx
    have hex : ∃ y : ZMod M, (if x + y ∈ B₁.carrier then (M : ℝ) / (B₁.carrier.card : ℝ) else 0) *
        (if y ∈ B₁.carrier then (M : ℝ) / (B₁.carrier.card : ℝ) else 0) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hx; rw [Finset.sum_eq_zero (fun y _ => hall y), zero_div]
    rcases hex with ⟨y, hy⟩
    have h1 : x + y ∈ B₁.carrier := by by_contra hn; simp [hn] at hy
    have h2 : y ∈ B₁.carrier := by by_contra hn; simp [hn] at hy
    have hsub := B.sub_mem_ball (hB₁_sub h1) (hB₁_sub h2)
    rw [add_sub_cancel_right, ← two_mul] at hsub
    exact hsub
  set κ_tot : ℝ := (m : ℝ) * (2 * (κ₁ * κ₀))
  have hκ_tot_pos : 0 < κ_tot := by positivity
  have hκ_tot_le : κ_tot ≤ 1 / (200 * (B.rk : ℝ)) := by
    have h1 : κ_tot = κ₁ * (1 / (200 * (B.rk : ℝ))) := by
      simp only [κ_tot, κ₀]; field_simp; ring
    rw [h1]
    have hnn : 0 ≤ 1 / (200 * (B.rk : ℝ)) := by positivity
    nlinarith
  have hνm_supp : ∀ x, νm x ≠ 0 → x ∈ B.ball κ_tot := by
    intro x hx
    have h1 := iterConv_supp_bohr hν₁_supp (m - 1) x hx
    have hsub : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_ge1
    rwa [hsub] at h1
  let μ_dom : ZMod M → ℝ := conv (muSet (B.ball (1 + κ_tot))) νm
  have hdom_le : iprod (muSet B.carrier) P ≤ 2 * iprod μ_dom P := by
    unfold iprod
    rw [← avg_mul_left]
    apply avg_mono; intro x
    have h1 := bohr_dom_conv hreg hκ_tot_pos hκ_tot_le (iterConv_nonneg hν₁_nn (m - 1))
      (avg_iterConv hν₁_avg (m - 1)) hνm_supp x
    have h2 := mul_le_mul_of_nonneg_right h1 (hP_nn x)
    linarith
  let coeff : ZMod M → Fin 3 → ℂ := fun r j =>
    if j = 0 then 1 else if j = 1 then (1 / 8 : ℂ) * c r else (1 / 8 : ℂ) * star (c r)
  let freq : ZMod M → Fin 3 → ZMod M := fun r j =>
    if j = 0 then 0 else if j = 1 then r else -r
  have hP_exp : ∀ x : ZMod M, (P x : ℂ) =
      ∑ f : {r // r ∈ Λ'} → Fin 3,
        (∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)) *
          zchar (∑ a : {r // r ∈ Λ'}, freq a.1 (f a)) x := by
    intro x
    have hfac : ∀ r : ZMod M,
        ((1 + (1 / 4 : ℝ) * (c r * zchar r x).re : ℝ) : ℂ) =
        ∑ j : Fin 3, coeff r j * zchar (freq r j) x := by
      intro r
      rw [Fin.sum_univ_three]
      simp only [coeff, freq, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff,
        Fin.reduceEq, zchar_zero_left, mul_one, zchar_neg_left]
      have hre : ((c r * zchar r x).re : ℂ) =
          (c r * zchar r x + star (c r) * star (zchar r x)) / 2 := by
        have h1 := Complex.add_conj (c r * zchar r x)
        rw [← Complex.star_def, star_mul'] at h1
        have h2 : (c r * zchar r x + star (c r) * star (zchar r x)) =
            2 * ((c r * zchar r x).re : ℂ) := by
          simpa [Complex.ofReal_mul] using h1
        rw [h2]; ring
      push_cast; rw [hre]; ring
    have hprod_eq : (P x : ℂ) =
        ∏ a : {r // r ∈ Λ'}, ∑ j : Fin 3, coeff a.1 j * zchar (freq a.1 j) x := by
      simp only [P, Complex.ofReal_prod]
      rw [← Finset.prod_coe_sort Λ' (fun r => ((1 + (1 / 4 : ℝ) * (c r * zchar r x).re : ℝ) : ℂ))]
      apply Finset.prod_congr rfl; intro a _; exact hfac a.1
    rw [hprod_eq, Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.prod_mul_distrib, zchar_sum_left]
  have hiprod_dom : (iprod μ_dom P : ℂ) =
      ∑ f : {r // r ∈ Λ'} → Fin 3,
        (∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)) *
          dft μ_dom (∑ a : {r // r ∈ Λ'}, freq a.1 (f a)) := by
    unfold iprod avg
    rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
    have hpt : ∀ x : ZMod M, ((μ_dom x * P x : ℝ) : ℂ) =
        ∑ f : {r // r ∈ Λ'} → Fin 3,
          (∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)) *
            ((μ_dom x : ℂ) * zchar (∑ a : {r // r ∈ Λ'}, freq a.1 (f a)) x) := by
      intro x
      rw [Complex.ofReal_mul, hP_exp x, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro f _; ring
    simp_rw [hpt]
    rw [Finset.sum_comm, sum_div_eq]
    apply Finset.sum_congr rfl; intro f _
    rw [← Finset.mul_sum, mul_div_assoc]; rfl
  have h1κ : 0 ≤ 1 + κ_tot := by linarith
  have hdom_le2 : iprod μ_dom P ≤ 2 := by
    have hre := congrArg Complex.re hiprod_dom
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    have hzero_term : ((∏ a : {r // r ∈ Λ'}, coeff a.1 0) *
        dft μ_dom (∑ a : {r // r ∈ Λ'}, freq a.1 0)).re = 1 := by
      have h1 : (∏ a : {r // r ∈ Λ'}, coeff a.1 0) = 1 :=
        Finset.prod_eq_one (fun a _ => by simp [coeff])
      have h2 : (∑ a : {r // r ∈ Λ'}, freq a.1 0) = 0 :=
        Finset.sum_eq_zero (fun a _ => by simp [freq])
      have h3 : dft μ_dom 0 = 1 := by
        unfold dft
        simp only [zchar_zero_left, mul_one]
        have havg : avg μ_dom = 1 := by
          dsimp only [μ_dom, νm]
          rw [avg_conv, avg_muSet (B.ball_nonempty h1κ), avg_iterConv hν₁_avg (m - 1), mul_one]
        unfold avg at havg
        have hC := congrArg (fun r : ℝ => (r : ℂ)) havg
        simpa [Complex.ofReal_div, Complex.ofReal_sum] using hC
      rw [h1, h2, h3, mul_one, Complex.one_re]
    have hnorm_sum : ∑ f : {r // r ∈ Λ'} → Fin 3, ‖∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)‖ =
        (5 / 4 : ℝ) ^ m := by
      have h1 : ∀ f : {r // r ∈ Λ'} → Fin 3,
          ‖∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)‖ = ∏ a : {r // r ∈ Λ'}, ‖coeff a.1 (f a)‖ :=
        fun f => norm_prod _ _
      simp_rw [h1]
      rw [← Fintype.prod_sum (fun (a : {r // r ∈ Λ'}) (j : Fin 3) => ‖coeff a.1 j‖)]
      have hfac : ∀ a : {r // r ∈ Λ'}, ∑ j : Fin 3, ‖coeff a.1 j‖ = 5 / 4 := by
        intro a
        have h0 : ‖coeff a.1 0‖ = 1 := by simp [coeff]
        have h1' : ‖coeff a.1 1‖ = 1 / 8 := by simp [coeff, hc_norm a.1 a.2]
        have h2' : ‖coeff a.1 2‖ = 1 / 8 := by simp [coeff, hc_norm a.1 a.2]
        rw [Fin.sum_univ_three, h0, h1', h2']; norm_num
      simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hΛ'card]
    have hterm_le : ∀ f : {r // r ∈ Λ'} → Fin 3,
        ((∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)) *
          dft μ_dom (∑ a : {r // r ∈ Λ'}, freq a.1 (f a))).re ≤
        (if f = fun _ => 0 then (1 : ℝ) else 0) +
        ‖∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)‖ * (1 / 4 : ℝ) ^ m := by
      intro f
      by_cases hf0 : f = fun _ => 0
      · subst hf0
        simp only [↓reduceIte, hzero_term]
        have : 0 ≤ ‖∏ a : {r // r ∈ Λ'}, coeff a.1 0‖ * (1 / 4 : ℝ) ^ m := by positivity
        linarith
      · simp only [hf0, ↓reduceIte, zero_add]
        have hex_ne : ∃ a : {r // r ∈ Λ'}, f a ≠ 0 := by
          by_contra hall; push Not at hall
          exact hf0 (funext hall)
        let fext : ZMod M → Fin 3 := fun r => if hr : r ∈ Λ' then f ⟨r, hr⟩ else 0
        have hfext_supp : ∀ r ∉ Λ', fext r = 0 := fun r hr => by simp [fext, hr]
        have hfext_ne : ∃ r ∈ Λ', fext r ≠ 0 := by
          rcases hex_ne with ⟨a, ha⟩
          exact ⟨a.1, a.2, by simp [fext, a.2, ha]⟩
        have hlt_half := hΛ'dis fext hfext_supp hfext_ne
        have hfreq_eq : (∑ a : {r // r ∈ Λ'}, freq a.1 (f a)) =
            ∑ r ∈ Λ', if fext r = 1 then r else if fext r = 2 then -r else 0 := by
          rw [← Finset.sum_coe_sort Λ'
            (fun r => if fext r = 1 then r else if fext r = 2 then -r else 0)]
          apply Finset.sum_congr rfl; intro a _
          have hfval : fext a.1 = f a := by simp [fext, a.2]
          rw [hfval]
          generalize f a = v
          fin_cases v <;> simp [freq]
        set γ := ∑ a : {r // r ∈ Λ'}, freq a.1 (f a)
        have hB₁_lt : ‖dft (muSet B₁.carrier) γ‖ < 1 / 2 := by rwa [← hfreq_eq] at hlt_half
        have hdft_dom : ‖dft μ_dom γ‖ ≤ (1 / 4 : ℝ) ^ m := by
          have hdft_eq : dft μ_dom γ =
              dft (muSet (B.ball (1 + κ_tot))) γ * (dft ν₁ γ) ^ m := by
            simp only [μ_dom, νm, dft_conv, dft_iterConv]
            rw [Nat.sub_add_cancel hm_ge1]
          rw [hdft_eq, norm_mul, norm_pow]
          have h1 : ‖dft (muSet (B.ball (1 + κ_tot))) γ‖ ≤ 1 := by
            calc ‖dft (muSet (B.ball (1 + κ_tot))) γ‖
                ≤ avg (fun x => |muSet (B.ball (1 + κ_tot)) x|) := norm_dft_le_avg_abs _ _
              _ = avg (muSet (B.ball (1 + κ_tot))) := by
                  congr 1; ext x; exact abs_of_nonneg (muSet_nonneg _ x)
              _ = 1 := avg_muSet (B.ball_nonempty h1κ)
          have h2 : ‖dft ν₁ γ‖ ≤ 1 / 4 := by
            have hsq : dft ν₁ γ = ((‖dft (muSet B₁.carrier) γ‖ ^ 2 : ℝ) : ℂ) :=
              dft_dconv_self _ _
            rw [hsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hnn : 0 ≤ ‖dft (muSet B₁.carrier) γ‖ := norm_nonneg _
            nlinarith
          have h3 : ‖dft ν₁ γ‖ ^ m ≤ (1 / 4 : ℝ) ^ m :=
            pow_le_pow_left₀ (norm_nonneg _) h2 m
          calc ‖dft (muSet (B.ball (1 + κ_tot))) γ‖ * ‖dft ν₁ γ‖ ^ m
              ≤ 1 * (1 / 4 : ℝ) ^ m := mul_le_mul h1 h3 (pow_nonneg (norm_nonneg _) m) (by norm_num)
            _ = (1 / 4 : ℝ) ^ m := one_mul _
        calc ((∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)) * dft μ_dom γ).re
            ≤ ‖(∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)) * dft μ_dom γ‖ := Complex.re_le_norm _
          _ = ‖∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)‖ * ‖dft μ_dom γ‖ := norm_mul _ _
          _ ≤ ‖∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)‖ * (1 / 4 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left hdft_dom (norm_nonneg _)
    calc ∑ f : {r // r ∈ Λ'} → Fin 3,
            ((∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)) *
              dft μ_dom (∑ a : {r // r ∈ Λ'}, freq a.1 (f a))).re
        ≤ ∑ f : {r // r ∈ Λ'} → Fin 3,
            ((if f = fun _ => 0 then (1 : ℝ) else 0) +
              ‖∏ a : {r // r ∈ Λ'}, coeff a.1 (f a)‖ * (1 / 4 : ℝ) ^ m) :=
          Finset.sum_le_sum (fun f _ => hterm_le f)
      _ = 1 + (5 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hnorm_sum]
          congr 1
          rw [Finset.sum_eq_single (fun _ => 0)]
          · simp
          · intro f _ hf; simp [hf]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ ≤ 2 := by
          rw [← mul_pow]
          have h1 : ((5 / 4 : ℝ) * (1 / 4)) ^ m ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          linarith
  have h8 : 8 ≤ σ * Real.exp ((m : ℝ) / 16) := by
    have := mul_le_mul_of_nonneg_left hm_exp (le_of_lt hσ_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hσ_pos)] at this
  linarith

/-- Proposition 5.3 of Schoen-Sisask (Relative Chang-Sanders lemma at `δ = 1/2`). -/
private lemma chang_sanders {M : ℕ} [NeZero M] {B : BohrSet M} (hreg : B.Regular) (hBρ : B.ρ ≤ 2)
    {X : Finset (ZMod M)} (hXsub : X ⊆ B.carrier) (hXne : X.Nonempty)
    {ν : ℝ} (hν_pos : 0 < ν) (hν_le : ν ≤ 1) :
    let σ := (X.card : ℝ) / (B.carrier.card : ℝ)
    let m := max 1 (Nat.ceil (16 * Real.log (8 / σ)))
    ∃ (Λ : Finset (ZMod M)) (ρ' : ℝ) (hρ' : 0 < ρ'),
      Λ.card ≤ m ∧ ρ' ≤ B.ρ ∧
      ν * B.ρ / (1000000 * (B.rk : ℝ) ^ 2 * (m : ℝ)) ≤ ρ' ∧
      ∀ γ : ZMod M, 1 / 2 ≤ ‖dft (muSet X) γ‖ →
        ∀ t ∈ (⟨B.Γ ∪ Λ, ρ', hρ'⟩ : BohrSet M).carrier, chiDist γ t ≤ ν := by
  intro σ m
  have hBρ_pos : 0 < B.ρ := B.hρ
  have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
  have hXc : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
  have hσ_pos : 0 < σ := div_pos hXc hBc
  have hm_ge1 : 1 ≤ m := le_max_left 1 _
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge1
  have hrk_pos : (0 : ℝ) < B.rk := by exact_mod_cast B.rk_pos
  have hrk_ge1 : (1 : ℝ) ≤ B.rk := by exact_mod_cast B.rk_pos
  set κ₀ : ℝ := 1 / (400 * (B.rk : ℝ) * (m : ℝ))
  have hκ₀_pos : 0 < κ₀ := by positivity
  obtain ⟨κ₁, hκ₁_pos, hκ₁_lo, hκ₁_hi, hB₁_reg⟩ := exists_regular_dilate (B.dilate κ₀ hκ₀_pos)
  set B₁ : BohrSet M := (B.dilate κ₀ hκ₀_pos).dilate κ₁ hκ₁_pos
  have hB₁_rk : B₁.rk = B.rk := rfl
  have hB₁_ρ : B₁.ρ = κ₁ * (κ₀ * B.ρ) := rfl
  have hm_exp : 8 / σ ≤ Real.exp ((m : ℝ) / 16) := by
    have hle_nat : Nat.ceil (16 * Real.log (8 / σ)) ≤ m := le_max_right 1 _
    have hlog : 16 * Real.log (8 / σ) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hle_nat)
    exact (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)
  set Spec : Finset (ZMod M) := Finset.univ.filter (fun γ => 1 / 2 ≤ ‖dft (muSet X) γ‖)
  have hdissoc_lt : ∀ Λ : Finset (ZMod M), Λ ⊆ Spec → IsDissoc B₁ Λ → Λ.card < m := by
    intro Λ hΛsub hΛdis
    exact chang_sanders_dissoc_card_lt hreg hXsub hXne hm_ge1 hm_exp hκ₁_pos hκ₁_hi Λ
      (fun γ hγ => (Finset.mem_filter.mp (hΛsub hγ)).2) hΛdis
  -- Pick a maximal `B₁`-dissociated subset `Λ ⊆ Spec`.
  set Cands : Finset (Finset (ZMod M)) := Spec.powerset.filter (fun Λ => IsDissoc B₁ Λ)
  have hempty_mem : (∅ : Finset (ZMod M)) ∈ Cands := by
    simp only [Cands, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    intro f _ ⟨r, hr, _⟩; exact absurd hr (Finset.notMem_empty r)
  obtain ⟨Λ, hΛ_mem, hΛ_max⟩ := Finset.exists_max_image Cands Finset.card ⟨∅, hempty_mem⟩
  have hΛ_sub : Λ ⊆ Spec := Finset.mem_powerset.mp (Finset.mem_filter.mp hΛ_mem).1
  have hΛ_dis : IsDissoc B₁ Λ := (Finset.mem_filter.mp hΛ_mem).2
  have hΛ_lt : Λ.card < m := hdissoc_lt Λ hΛ_sub hΛ_dis
  -- Choose `ρ' := min (ν / (2 * m)) (min (ν * B₁.ρ / (800 * B.rk)) B.ρ)`.
  set ρ' : ℝ := min (ν / (2 * (m : ℝ))) (min (ν * B₁.ρ / (800 * (B.rk : ℝ))) B.ρ)
  have hB₁ρ_pos : 0 < B₁.ρ := B₁.hρ
  have hρ'_pos : 0 < ρ' := lt_min (by positivity) (lt_min (by positivity) B.hρ)
  have hρ'_le1 : ρ' ≤ ν / (2 * (m : ℝ)) := min_le_left _ _
  have hρ'_le2 : ρ' ≤ ν * B₁.ρ / (800 * (B.rk : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ'_leB : ρ' ≤ B.ρ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hρ'_ge : ν * B.ρ / (1000000 * (B.rk : ℝ) ^ 2 * (m : ℝ)) ≤ ρ' := by
    have hB₁_ge : B.ρ / (800 * (B.rk : ℝ) * (m : ℝ)) ≤ B₁.ρ := by
      rw [hB₁_ρ]
      have h1 : (1 / 2 : ℝ) * (κ₀ * B.ρ) ≤ κ₁ * (κ₀ * B.ρ) :=
        mul_le_mul_of_nonneg_right hκ₁_lo (mul_nonneg (le_of_lt hκ₀_pos) (le_of_lt B.hρ))
      have h2 : (1 / 2 : ℝ) * (κ₀ * B.ρ) = B.ρ / (800 * (B.rk : ℝ) * (m : ℝ)) := by
        simp only [κ₀]; ring
      linarith
    apply le_min
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (1 : ℝ) ≤ (B.rk : ℝ) ^ 2 := by nlinarith
      have h2 : B.ρ * (2 * (m : ℝ)) ≤ 4 * (m : ℝ) := by nlinarith
      have h3 : 4 * (m : ℝ) ≤ 1000000 * (B.rk : ℝ) ^ 2 * (m : ℝ) := by nlinarith
      have h4 : B.ρ * (2 * (m : ℝ)) ≤ 1000000 * (B.rk : ℝ) ^ 2 * (m : ℝ) := le_trans h2 h3
      have := mul_le_mul_of_nonneg_left h4 (le_of_lt hν_pos)
      linarith
    · apply le_min
      · have h1 : ν * (B.ρ / (800 * (B.rk : ℝ) * (m : ℝ))) / (800 * (B.rk : ℝ)) ≤
            ν * B₁.ρ / (800 * (B.rk : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB₁_ge (le_of_lt hν_pos))
            (by positivity)
        have h2 : ν * (B.ρ / (800 * (B.rk : ℝ) * (m : ℝ))) / (800 * (B.rk : ℝ)) =
            ν * B.ρ / (640000 * (B.rk : ℝ) ^ 2 * (m : ℝ)) := by ring
        rw [h2] at h1
        have h3 : ν * B.ρ / (1000000 * (B.rk : ℝ) ^ 2 * (m : ℝ)) ≤
            ν * B.ρ / (640000 * (B.rk : ℝ) ^ 2 * (m : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by nlinarith [sq_nonneg (B.rk : ℝ)])
        exact le_trans h3 h1
      · rw [div_le_iff₀ (by positivity)]
        have h1 : (1 : ℝ) ≤ (B.rk : ℝ) ^ 2 * (m : ℝ) := by
          have : (1 : ℝ) ≤ (B.rk : ℝ) ^ 2 := by nlinarith
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
          nlinarith
        nlinarith [B.hρ]
  refine ⟨Λ, ρ', hρ'_pos, le_of_lt hΛ_lt, hρ'_leB, hρ'_ge, ?_⟩
  intro γ hγ t ht
  have ht_Γ : ∀ r ∈ B.Γ, chiDist r t ≤ ρ' := fun r hr => by
    have := (Finset.mem_filter.mp ht).2 r (Finset.mem_union_left Λ hr)
    simpa [one_mul] using this
  have ht_Λ : ∀ r ∈ Λ, chiDist r t ≤ ρ' := fun r hr => by
    have := (Finset.mem_filter.mp ht).2 r (Finset.mem_union_right B.Γ hr)
    simpa [one_mul] using this
  by_cases hγΛ : γ ∈ Λ
  · calc chiDist γ t ≤ ρ' := ht_Λ γ hγΛ
      _ ≤ ν / (2 * (m : ℝ)) := hρ'_le1
      _ ≤ ν := by
        rw [div_le_iff₀ (by positivity)]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
        nlinarith
  · -- By maximality of `Λ`, `insert γ Λ` is not `B₁`-dissociated.
    have hnot_dis : ¬ IsDissoc B₁ (insert γ Λ) := by
      intro hdis
      have hmem_ins : insert γ Λ ∈ Cands := by
        simp only [Cands, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ γ, hγ⟩) hΛ_sub, hdis⟩
      have hcard_le := hΛ_max (insert γ Λ) hmem_ins
      rw [Finset.card_insert_of_notMem hγΛ] at hcard_le
      omega
    unfold IsDissoc at hnot_dis
    push Not at hnot_dis
    rcases hnot_dis with ⟨f, hfsupp, hfne, hge_half⟩
    have hfγ_ne : f γ ≠ 0 := by
      intro hfγ0
      have hsupp_Λ : ∀ r ∉ Λ, f r = 0 := by
        intro r hr
        by_cases hrγ : r = γ
        · rw [hrγ, hfγ0]
        · exact hfsupp r (by simp [hrγ, hr])
      have hne_Λ : ∃ r ∈ Λ, f r ≠ 0 := by
        rcases hfne with ⟨r, hr, hfr⟩
        rw [Finset.mem_insert] at hr
        rcases hr with rfl | hrΛ
        · exact absurd hfγ0 hfr
        · exact ⟨r, hrΛ, hfr⟩
      have hsum_eq : (∑ r ∈ insert γ Λ, if f r = 1 then r else if f r = 2 then -r else 0) =
          ∑ r ∈ Λ, if f r = 1 then r else if f r = 2 then -r else 0 := by
        rw [Finset.sum_insert hγΛ, hfγ0]; simp
      have hlt := hΛ_dis f hsupp_Λ hne_Λ
      rw [hsum_eq] at hge_half
      linarith
    -- Extract `ψ` with `‖dft (muSet B₁) ψ‖ ≥ 1/2` and `γ = ψ + ∑_{r ∈ Λ} ±r`.
    set tail : ZMod M := ∑ r ∈ Λ, if f r = 1 then r else if f r = 2 then -r else 0
    have htail_dist : chiDist tail t ≤ (Λ.card : ℝ) * ρ' := by
      calc chiDist tail t
          ≤ ∑ r ∈ Λ, chiDist (if f r = 1 then r else if f r = 2 then -r else 0) t :=
            chiDist_sum_left_le Λ _ t
        _ ≤ ∑ _r ∈ Λ, ρ' := by
            apply Finset.sum_le_sum; intro r hr
            split_ifs
            · exact ht_Λ r hr
            · have : chiDist (-r) t = chiDist r t := by
                unfold chiDist; rw [zchar_comm (-r), zchar_neg_right, zchar_comm t r,
                  ← zchar_neg_right]; exact chiDist_neg r t
              rw [this]; exact ht_Λ r hr
            · simp [chiDist, zchar_zero_left, le_of_lt hρ'_pos]
        _ = (Λ.card : ℝ) * ρ' := by simp [Finset.sum_const, nsmul_eq_mul]
    have hψ_ex : ∃ ψ : ZMod M, 1 / 2 ≤ ‖dft (muSet B₁.carrier) ψ‖ ∧
        chiDist γ t ≤ chiDist ψ t + chiDist tail t := by
      have hsum_ins : (∑ r ∈ insert γ Λ, if f r = 1 then r else if f r = 2 then -r else 0) =
          (if f γ = 1 then γ else if f γ = 2 then -γ else 0) + tail :=
        Finset.sum_insert hγΛ
      rw [hsum_ins] at hge_half
      generalize hfv : f γ = v
      rw [hfv] at hge_half hfγ_ne
      fin_cases v
      · exact absurd rfl hfγ_ne
      · simp only [Fin.isValue] at hge_half
        refine ⟨γ + tail, hge_half, ?_⟩
        have hrew : γ = (γ + tail) - tail := (add_sub_cancel_right γ tail).symm
        conv_lhs => rw [hrew]
        have hc : ∀ r, chiDist r t = chiDist t r := fun r => by unfold chiDist; rw [zchar_comm]
        rw [hc, hc, hc]
        exact chiDist_sub_le t (γ + tail) tail
      · simp only [Fin.isValue] at hge_half
        refine ⟨γ - tail, ?_, ?_⟩
        · have hneg : -(γ - tail) = -γ + tail := by ring
          rw [← norm_dft_neg (muSet B₁.carrier) (γ - tail), hneg]
          exact hge_half
        · have hrew : γ = (γ - tail) + tail := (sub_add_cancel γ tail).symm
          conv_lhs => rw [hrew]
          have hc : ∀ r, chiDist r t = chiDist t r := fun r => by unfold chiDist; rw [zchar_comm]
          rw [hc, hc, hc]
          exact chiDist_add_le t (γ - tail) tail
    rcases hψ_ex with ⟨ψ, hψ_spec, hγ_tri⟩
    -- Regularity of `B₁` bounds `chiDist ψ t ≤ ν / 2`.
    set κ_t : ℝ := ρ' / B₁.ρ
    have hκt_pos : 0 < κ_t := div_pos hρ'_pos hB₁ρ_pos
    have hκt_le : κ_t ≤ 1 / (100 * (B₁.rk : ℝ)) := by
      rw [hB₁_rk]
      calc ρ' / B₁.ρ ≤ (ν * B₁.ρ / (800 * (B.rk : ℝ))) / B₁.ρ :=
            div_le_div_of_nonneg_right hρ'_le2 (le_of_lt hB₁ρ_pos)
        _ = ν / (800 * (B.rk : ℝ)) := by field_simp
        _ ≤ 1 / (100 * (B.rk : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have ht_B₁ : t ∈ B₁.ball κ_t := by
      simp only [BohrSet.ball, Finset.mem_filter, Finset.mem_univ, true_and]
      intro r hr
      have hκ_eq : κ_t * B₁.ρ = ρ' := div_mul_cancel₀ ρ' (ne_of_gt hB₁ρ_pos)
      rw [hκ_eq]
      exact ht_Γ r hr
    have hψ_dist : chiDist ψ t ≤ ν / 2 := by
      have htr : dft (fun x => muSet B₁.carrier (x - t)) ψ =
          dft (muSet B₁.carrier) ψ * zchar ψ t := by
        have : (fun x => muSet B₁.carrier (x - t)) = (fun x => muSet B₁.carrier (x + (-t))) := by
          ext x; rw [sub_eq_add_neg]
        rw [this, dft_translate, neg_neg]
      have hdiff_dft : dft (fun x => muSet B₁.carrier (x - t) - muSet B₁.carrier x) ψ =
          dft (muSet B₁.carrier) ψ * (zchar ψ t - 1) := by
        have hlin : dft (fun x => muSet B₁.carrier (x - t) - muSet B₁.carrier x) ψ =
            dft (fun x => muSet B₁.carrier (x - t)) ψ - dft (muSet B₁.carrier) ψ := by
          unfold dft
          rw [← sub_div, ← Finset.sum_sub_distrib]
          congr 1; apply Finset.sum_congr rfl; intro x _; push_cast; ring
        rw [hlin, htr]; ring
      have hnorm_le := norm_dft_le_avg_abs
        (fun x => muSet B₁.carrier (x - t) - muSet B₁.carrier x) ψ
      rw [hdiff_dft, norm_mul] at hnorm_le
      have hl1 := bohr_translate_l1 hB₁_reg hκt_pos hκt_le ht_B₁
      rw [hB₁_rk] at hl1
      have h200 : 200 * (B.rk : ℝ) * κ_t ≤ ν / 4 := by
        have h1 : κ_t ≤ ν / (800 * (B.rk : ℝ)) := by
          calc ρ' / B₁.ρ ≤ (ν * B₁.ρ / (800 * (B.rk : ℝ))) / B₁.ρ :=
                div_le_div_of_nonneg_right hρ'_le2 (le_of_lt hB₁ρ_pos)
            _ = ν / (800 * (B.rk : ℝ)) := by field_simp
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 200 * (B.rk : ℝ) by positivity)
        have h3 : 200 * (B.rk : ℝ) * (ν / (800 * (B.rk : ℝ))) = ν / 4 := by field_simp; ring
        linarith
      have hmul : (1 / 2 : ℝ) * chiDist ψ t ≤ ‖dft (muSet B₁.carrier) ψ‖ * chiDist ψ t :=
        mul_le_mul_of_nonneg_right hψ_spec (chiDist_nonneg ψ t)
      unfold chiDist at hmul ⊢
      linarith
    have htail_le : chiDist tail t ≤ ν / 2 := by
      have hΛm : (Λ.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hΛ_lt
      calc chiDist tail t ≤ (Λ.card : ℝ) * ρ' := htail_dist
        _ ≤ (m : ℝ) * (ν / (2 * (m : ℝ))) :=
            mul_le_mul hΛm hρ'_le1 (le_of_lt hρ'_pos) (le_of_lt hm_pos)
        _ = ν / 2 := by field_simp
    linarith

/-- Helper: smoothing `F` by `iterConv (muSet (T - z₀)) (k - 1)` changes `F` by at most `δ`. -/
private lemma iterConv_shift_close {M : ℕ} [NeZero M] (F : ZMod M → ℝ) (T : Finset (ZMod M))
    {z₀ : ZMod M} (hz₀ : z₀ ∈ T) {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hshift : ∀ a b : Fin k → ZMod M, (∀ j, a j ∈ T) → (∀ j, b j ∈ T) → ∀ z : ZMod M,
      |F (z + ∑ j : Fin k, (a j - b j)) - F z| ≤ δ) (z : ZMod M) :
    |conv F (iterConv (muSet (T.image (· - z₀))) (k - 1)) z - F z| ≤ δ := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  set X : Finset (ZMod M) := T.image (· - z₀)
  have hXne : X.Nonempty := ⟨0, Finset.mem_image.mpr ⟨z₀, hz₀, sub_self z₀⟩⟩
  have hsupp_X : ∀ n : ℕ, ∀ x : ZMod M, iterConv (muSet X) n x ≠ 0 →
      ∃ a : Fin (n + 1) → ZMod M, (∀ j, a j ∈ T) ∧ x = ∑ j : Fin (n + 1), (a j - z₀) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hxX : x ∈ X := by
        by_contra hn
        apply hx; simp only [iterConv, muSet, hn, ↓reduceIte]
      rcases Finset.mem_image.mp hxX with ⟨a₀, ha₀, rfl⟩
      exact ⟨fun _ => a₀, fun _ => ha₀, by simp⟩
    | succ n ih =>
      intro x hx
      unfold iterConv conv avg at hx
      have hex : ∃ y : ZMod M, iterConv (muSet X) n y * muSet X (x - y) ≠ 0 := by
        by_contra hall; push Not at hall
        apply hx; rw [Finset.sum_eq_zero (fun y _ => hall y), zero_div]
      rcases hex with ⟨y, hy⟩
      obtain ⟨a, ha, rfl⟩ := ih y (left_ne_zero_of_mul hy)
      have hxyX : x - ∑ j : Fin (n + 1), (a j - z₀) ∈ X := by
        by_contra hn
        exact right_ne_zero_of_mul hy (by simp only [muSet, hn, ↓reduceIte])
      rcases Finset.mem_image.mp hxyX with ⟨an, han, haneq⟩
      refine ⟨Fin.cons an a, ?_, ?_⟩
      · intro j; refine Fin.cases ?_ ?_ j
        · simpa using han
        · intro i; simpa using ha i
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
        rw [haneq]; ring
  let μXk : ZMod M → ℝ := iterConv (muSet X) (k - 1)
  have havg_μ : avg μXk = 1 := avg_iterConv (avg_muSet hXne) (k - 1)
  have hnn_μ : ∀ x, 0 ≤ μXk x := iterConv_nonneg (muSet_nonneg X) (k - 1)
  have hdiff : conv F μXk z - F z = avg (fun y => μXk y * (F (z - y) - F z)) := by
    rw [conv_comm]
    have h1 : F z = avg (fun y => μXk y * F z) := by
      have : (fun y => μXk y * F z) = fun y => F z * μXk y := by ext y; ring
      rw [this, avg_mul_left, havg_μ, mul_one]
    conv_lhs => rw [h1]
    unfold conv; rw [← avg_sub]; congr 1; ext y; ring
  rw [hdiff]
  unfold avg
  rw [abs_div, abs_of_pos hM]
  calc |∑ y : ZMod M, μXk y * (F (z - y) - F z)| / (M : ℝ)
      ≤ (∑ y : ZMod M, |μXk y * (F (z - y) - F z)|) / (M : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hM)
    _ ≤ (∑ y : ZMod M, μXk y * δ) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hM)
        apply Finset.sum_le_sum; intro y _
        rw [abs_mul, abs_of_nonneg (hnn_μ y)]
        by_cases hy : μXk y = 0
        · rw [hy, zero_mul, zero_mul]
        · apply mul_le_mul_of_nonneg_left _ (hnn_μ y)
          obtain ⟨a, ha, rfl⟩ := hsupp_X (k - 1) y hy
          have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
          let a' : Fin k → ZMod M := fun j => a (j.cast hk_eq.symm)
          have ha' : ∀ j : Fin k, a' j ∈ T := fun j => ha _
          have hsum_eq : ∑ j : Fin (k - 1 + 1), (a j - z₀) = ∑ j : Fin k, (a' j - z₀) := by
            refine Fintype.sum_equiv (Fin.castOrderIso hk_eq).toEquiv _ _ ?_
            intro j; simp [a']
          rw [hsum_eq]
          have hlin := hshift (fun _ => z₀) a' (fun _ => hz₀) ha' z
          have hneg_sum : z + ∑ j : Fin k, (z₀ - a' j) = z - ∑ j : Fin k, (a' j - z₀) := by
            have h1 : ∑ j : Fin k, (z₀ - a' j) = -(∑ j : Fin k, (a' j - z₀)) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
            rw [h1, sub_eq_add_neg]
          rwa [hneg_sum] at hlin
    _ = δ := by
        rw [← Finset.sum_mul, mul_div_right_comm]
        have : (∑ y : ZMod M, μXk y) / (M : ℝ) = 1 := havg_μ
        rw [this, one_mul]

/-- Helper: Fourier inversion + Parseval + Cauchy-Schwarz step of Theorem 5.4. -/
private lemma bohr_ap_fourier_step {M : ℕ} [NeZero M]
    (A Mset L X : Finset (ZMod M))
    (hA : A.Nonempty) (hMset : Mset.Nonempty) (hL : L.Nonempty) (hX : X.Nonempty)
    {k : ℕ} (hk : 1 ≤ k) {ν : ℝ} (hν_pos : 0 < ν)
    (h2pow : (1 / 2 : ℝ) ^ k ≤ ν) {t : ZMod M}
    (hann : ∀ r : ZMod M, 1 / 2 ≤ ‖dft (muSet X) r‖ → chiDist r t ≤ ν) (z : ZMod M) :
    let G := conv (conv (muSet Mset) (conv (muSet A) (indSet L))) (iterConv (muSet X) (k - 1))
    |G (z + t) - G z| ≤ 2 * ν * max 1 ((L.card : ℝ) / (Mset.card : ℝ)) := by
  intro G
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hMc : (0 : ℝ) < Mset.card := by exact_mod_cast hMset.card_pos
  have hLc : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hC : ((G (z + t) - G z : ℝ) : ℂ) =
      ∑ r : ZMod M, dft G r * zchar r (-z) * (zchar r (-t) - 1) := by
    rw [Complex.ofReal_sub, fourier_inversion G (z + t), fourier_inversion G z,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro r _
    rw [neg_add, zchar_add_right]; ring
  have hnorm : |G (z + t) - G z| ≤ ∑ r : ZMod M, ‖dft G r‖ * chiDist r t := by
    have h1 : |G (z + t) - G z| = ‖((G (z + t) - G z : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hC]
    calc ‖∑ r : ZMod M, dft G r * zchar r (-z) * (zchar r (-t) - 1)‖
        ≤ ∑ r : ZMod M, ‖dft G r * zchar r (-z) * (zchar r (-t) - 1)‖ := norm_sum_le _ _
      _ = ∑ r : ZMod M, ‖dft G r‖ * chiDist r t := by
          apply Finset.sum_congr rfl; intro r _
          rw [norm_mul, norm_mul, norm_zchar, mul_one]
          exact congrArg (‖dft G r‖ * ·) (chiDist_neg r t)
  have hterm : ∀ r : ZMod M,
      ‖dft G r‖ * chiDist r t ≤ 2 * ν * (‖dft (muSet Mset) r‖ * ‖dft (indSet L) r‖) := by
    intro r
    have hdftG : ‖dft G r‖ =
        ‖dft (muSet Mset) r‖ * ‖dft (muSet A) r‖ * ‖dft (indSet L) r‖ *
          ‖dft (muSet X) r‖ ^ k := by
      dsimp only [G]
      rw [dft_conv, dft_conv, dft_conv, dft_iterConv, Nat.sub_add_cancel hk,
        norm_mul, norm_mul, norm_mul, norm_pow]
      ring
    rw [hdftG]
    have hA_le1 : ‖dft (muSet A) r‖ ≤ 1 := by
      calc ‖dft (muSet A) r‖ ≤ avg (fun x => |muSet A x|) := norm_dft_le_avg_abs _ _
        _ = avg (muSet A) := by congr 1; ext x; exact abs_of_nonneg (muSet_nonneg A x)
        _ = 1 := avg_muSet hA
    have hX_le1 : ‖dft (muSet X) r‖ ≤ 1 := by
      calc ‖dft (muSet X) r‖ ≤ avg (fun x => |muSet X x|) := norm_dft_le_avg_abs _ _
        _ = avg (muSet X) := by congr 1; ext x; exact abs_of_nonneg (muSet_nonneg X x)
        _ = 1 := avg_muSet hX
    have hprod_le : ‖dft (muSet X) r‖ ^ k * chiDist r t ≤ 2 * ν := by
      by_cases hr : 1 / 2 ≤ ‖dft (muSet X) r‖
      · have hchi : chiDist r t ≤ ν := hann r hr
        have hpow1 : ‖dft (muSet X) r‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hX_le1
        have hchi_nn : 0 ≤ chiDist r t := chiDist_nonneg r t
        have hpow_nn : 0 ≤ ‖dft (muSet X) r‖ ^ k := pow_nonneg (norm_nonneg _) k
        nlinarith only [hchi, hpow1, hchi_nn, hpow_nn, hν_pos]
      · push Not at hr
        have hpow : ‖dft (muSet X) r‖ ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hr) k
        have hchi2 : chiDist r t ≤ 2 := chiDist_le_two r t
        have hnn : 0 ≤ ‖dft (muSet X) r‖ ^ k := pow_nonneg (norm_nonneg _) k
        have hchi_nn : 0 ≤ chiDist r t := chiDist_nonneg r t
        nlinarith only [hpow, hchi2, hnn, hchi_nn, h2pow]
    have hML_nn : 0 ≤ ‖dft (muSet Mset) r‖ * ‖dft (indSet L) r‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have h1 : ‖dft (muSet Mset) r‖ * ‖dft (muSet A) r‖ * ‖dft (indSet L) r‖ ≤
        ‖dft (muSet Mset) r‖ * ‖dft (indSet L) r‖ := by
      have : ‖dft (muSet Mset) r‖ * ‖dft (muSet A) r‖ * ‖dft (indSet L) r‖ =
          (‖dft (muSet Mset) r‖ * ‖dft (indSet L) r‖) * ‖dft (muSet A) r‖ := by ring
      rw [this]; nlinarith only [hA_le1, hML_nn]
    have h2 := mul_le_mul h1 hprod_le
      (mul_nonneg (pow_nonneg (norm_nonneg _) k) (chiDist_nonneg r t)) hML_nn
    linarith only [h2]
  have hparseval_sum : ∑ r : ZMod M, ‖dft (muSet Mset) r‖ * ‖dft (indSet L) r‖ ≤
      max 1 ((L.card : ℝ) / (Mset.card : ℝ)) := by
    have hcs := cauchy_schwarz_avg (fun _ => (1 : ℝ))
      (fun r => ‖dft (muSet Mset) r‖) (fun r => ‖dft (indSet L) r‖) (fun _ => by norm_num)
    simp only [one_mul, avg] at hcs
    have hcs_sum : (∑ r : ZMod M, ‖dft (muSet Mset) r‖ * ‖dft (indSet L) r‖) ^ 2 ≤
        (∑ r : ZMod M, ‖dft (muSet Mset) r‖ ^ 2) * (∑ r : ZMod M, ‖dft (indSet L) r‖ ^ 2) := by
      rw [div_pow, div_mul_div_comm, ← sq] at hcs
      exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hM)).mp hcs
    have hpM : ∑ r : ZMod M, ‖dft (muSet Mset) r‖ ^ 2 = (M : ℝ) / (Mset.card : ℝ) := by
      rw [← parseval (muSet Mset)]
      unfold avg muSet
      have hpt : ∀ x : ZMod M, (if x ∈ Mset then (M : ℝ) / (Mset.card : ℝ) else 0) ^ 2 =
          if x ∈ Mset then ((M : ℝ) / (Mset.card : ℝ)) ^ 2 else 0 := fun x => by
        split_ifs <;> simp
      simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      field_simp
    have hpL : ∑ r : ZMod M, ‖dft (indSet L) r‖ ^ 2 = (L.card : ℝ) / (M : ℝ) := by
      rw [← parseval (indSet L)]
      unfold avg indSet
      have hpt : ∀ x : ZMod M, (if x ∈ L then (1 : ℝ) else 0) ^ 2 =
          if x ∈ L then (1 : ℝ) else 0 := fun x => by split_ifs <;> simp
      simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hpM, hpL] at hcs_sum
    have hprod_eq : (M : ℝ) / (Mset.card : ℝ) * ((L.card : ℝ) / (M : ℝ)) =
        (L.card : ℝ) / (Mset.card : ℝ) := by field_simp
    rw [hprod_eq] at hcs_sum
    have hge1 : 1 ≤ max 1 ((L.card : ℝ) / (Mset.card : ℝ)) := le_max_left 1 _
    have hgeR : (L.card : ℝ) / (Mset.card : ℝ) ≤ max 1 ((L.card : ℝ) / (Mset.card : ℝ)) :=
      le_max_right 1 _
    have hsum_nn : 0 ≤ ∑ r : ZMod M, ‖dft (muSet Mset) r‖ * ‖dft (indSet L) r‖ :=
      Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith only [hcs_sum, hge1, hgeR, hsum_nn]
  calc |G (z + t) - G z|
      ≤ ∑ r : ZMod M, ‖dft G r‖ * chiDist r t := hnorm
    _ ≤ ∑ r : ZMod M, 2 * ν * (‖dft (muSet Mset) r‖ * ‖dft (indSet L) r‖) :=
        Finset.sum_le_sum (fun r _ => hterm r)
    _ = 2 * ν * ∑ r : ZMod M, ‖dft (muSet Mset) r‖ * ‖dft (indSet L) r‖ := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * ν * max 1 ((L.card : ℝ) / (Mset.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hparseval_sum (by positivity)

/-- Theorem 5.4 of Schoen-Sisask (`L^∞` almost-periodicity with a regular Bohr set). -/
private lemma bohr_almost_periodicity {M : ℕ} [NeZero M] {B : BohrSet M}
    (hreg : B.Regular) (hBρ : B.ρ ≤ 2)
    (A Mset L S : Finset (ZMod M))
    (hA : A.Nonempty) (hMset : Mset.Nonempty) (hL : L.Nonempty) (hS : S.Nonempty)
    (hSsub : S ⊆ B.carrier)
    {K ε : ℝ} (hK : 1 ≤ K)
    (hdoubl : ((Finset.univ.filter (fun z : ZMod M => ∃ a ∈ A, ∃ s ∈ S, a + s = z)).card : ℝ) ≤
      K * (A.card : ℝ))
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let η := min 1 ((Mset.card : ℝ) / (L.card : ℝ))
    let ν := (ε / 16) * η
    let k := max 1 (2 * Nat.ceil (Real.log (2 / ν)))
    let q := max 1 (Nat.ceil (Real.log (2 * (L.card : ℝ) / (Mset.card : ℝ))))
    let m_cs := Nat.ceil (192 * (q : ℝ) ^ 2 * (k : ℝ) ^ 2 / (ε / 8) ^ 2)
    let σ_lb := (1 / 2 : ℝ) * ((S.card : ℝ) / (B.carrier.card : ℝ)) / K ^ m_cs
    let m_rk := max 1 (Nat.ceil (16 * Real.log (8 / σ_lb)))
    ∃ B' : BohrSet M, B'.Regular ∧ B'.carrier ⊆ B.carrier ∧ B'.ρ ≤ B.ρ ∧
      B'.Γ.card ≤ B.Γ.card + m_rk ∧
      ν * B.ρ / (2000000 * (B.rk : ℝ) ^ 2 * (m_rk : ℝ)) ≤ B'.ρ ∧
      ∀ t ∈ B'.carrier, ∀ z : ZMod M,
        |conv (muSet Mset) (conv (muSet A) (indSet L)) (z + t) -
          conv (muSet Mset) (conv (muSet A) (indSet L)) z| ≤ ε := by
  intro η ν k q m_cs σ_lb m_rk
  have hBρ_pos : 0 < B.ρ := B.hρ
  have hrk_pos : (0 : ℝ) < B.rk := by exact_mod_cast B.rk_pos
  have hmrk_ge1 : 1 ≤ m_rk := le_max_left 1 _
  have hmrk_pos : (0 : ℝ) < m_rk := by exact_mod_cast hmrk_ge1
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
  have hMc : (0 : ℝ) < Mset.card := by exact_mod_cast hMset.card_pos
  have hLc : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hMc hLc)
  have hη_le1 : η ≤ 1 := min_le_left 1 _
  have hν_pos : 0 < ν := by positivity
  have hν_le1 : ν ≤ 1 := by
    have hν_def : ν = (ε / 16) * η := rfl
    have h1 : ε / 16 ≤ 1 := by linarith
    nlinarith only [hν_def, h1, hε_pos, hη_pos, hη_le1]
  have hk_ge1 : 1 ≤ k := le_max_left 1 _
  have hKm_pos : 0 < K ^ m_cs := pow_pos (by linarith) m_cs
  have hσ_lb_pos : 0 < σ_lb := by positivity
  obtain ⟨T, hTsub, hTne, hTcard, hlinf⟩ :=
    croot_sisask_linfty A Mset L S hA hMset hL hS hK hdoubl hk_ge1
      (ε := ε / 4) (by linarith) (by linarith)
  have hε42 : ε / 4 / 2 = ε / 8 := by ring
  rw [hε42] at hTcard
  have hT_B : T ⊆ B.carrier := Finset.Subset.trans hTsub hSsub
  have hTσ : σ_lb ≤ (T.card : ℝ) / (B.carrier.card : ℝ) := by
    calc σ_lb = ((1 / 2 : ℝ) * (S.card : ℝ) / K ^ m_cs) / (B.carrier.card : ℝ) := by
          simp only [σ_lb]; ring
      _ ≤ (T.card : ℝ) / (B.carrier.card : ℝ) :=
          div_le_div_of_nonneg_right hTcard (le_of_lt hBc)
  rcases hTne with ⟨z₀, hz₀⟩
  set X : Finset (ZMod M) := T.image (· - z₀)
  have hXne : X.Nonempty := ⟨0, Finset.mem_image.mpr ⟨z₀, hz₀, sub_self z₀⟩⟩
  have hXcard : X.card = T.card := Finset.card_image_of_injective T (sub_left_injective)
  let F : ZMod M → ℝ := conv (muSet Mset) (conv (muSet A) (indSet L))
  let μXk : ZMod M → ℝ := iterConv (muSet X) (k - 1)
  let G : ZMod M → ℝ := conv F μXk
  have hFG_close : ∀ z : ZMod M, |G z - F z| ≤ ε / 4 :=
    fun z => iterConv_shift_close F T hz₀ hk_ge1 hlinf z
  obtain ⟨Λ, ρ', hρ'_pos, hΛ_card, hρ'_leB, hρ'_ge, hSpec_ann⟩ :=
    chang_sanders hreg hBρ hT_B ⟨z₀, hz₀⟩ hν_pos hν_le1
  have hTc_pos : (0 : ℝ) < T.card := by exact_mod_cast (Finset.nonempty_of_ne_empty
    (Finset.ne_empty_of_mem hz₀)).card_pos
  have hm_T_le :
      max 1 (Nat.ceil (16 * Real.log (8 / ((T.card : ℝ) / (B.carrier.card : ℝ))))) ≤ m_rk := by
    apply max_le (le_max_left 1 _)
    apply le_trans _ (le_max_right 1 _)
    apply Nat.ceil_mono
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hσ_lb_pos hTσ
  let Braw : BohrSet M := ⟨B.Γ ∪ Λ, ρ', hρ'_pos⟩
  obtain ⟨κ, hκ_pos, hκ_lo, hκ_hi, hB'_reg⟩ := exists_regular_dilate Braw
  set B' : BohrSet M := Braw.dilate κ hκ_pos
  have hB'_sub_raw : B'.carrier ⊆ Braw.carrier := by
    rw [BohrSet.dilate_carrier]; exact Braw.ball_mono hκ_hi
  have hB'_sub_B : B'.carrier ⊆ B.carrier := by
    intro x hx
    have hx' := hB'_sub_raw hx
    simp only [BohrSet.carrier, BohrSet.ball, Braw, Finset.mem_filter, Finset.mem_univ,
      true_and, one_mul] at hx' ⊢
    intro γ hγ
    exact le_trans (hx' γ (Finset.mem_union_left Λ hγ)) hρ'_leB
  have hB'_ρ_le : B'.ρ ≤ B.ρ := by
    calc B'.ρ = κ * ρ' := rfl
      _ ≤ 1 * B.ρ := mul_le_mul hκ_hi hρ'_leB (le_of_lt hρ'_pos) (by norm_num)
      _ = B.ρ := one_mul _
  have hB'_rk_card : B'.Γ.card ≤ B.Γ.card + m_rk := by
    calc (B.Γ ∪ Λ).card ≤ B.Γ.card + Λ.card := Finset.card_union_le B.Γ Λ
      _ ≤ B.Γ.card + m_rk := Nat.add_le_add_left (le_trans hΛ_card hm_T_le) _
  have hB'_ρ_ge : ν * B.ρ / (2000000 * (B.rk : ℝ) ^ 2 * (m_rk : ℝ)) ≤ B'.ρ := by
    set mT : ℕ := max 1 (Nat.ceil (16 * Real.log (8 / ((T.card : ℝ) / (B.carrier.card : ℝ)))))
    have hmT_pos : (0 : ℝ) < (mT : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ mT)
    have hm_cast : (mT : ℝ) ≤ (m_rk : ℝ) := Nat.cast_le.mpr hm_T_le
    have h1 : ν * B.ρ / (1000000 * (B.rk : ℝ) ^ 2 * (m_rk : ℝ)) ≤ ρ' := by
      refine le_trans ?_ hρ'_ge
      apply div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hν_pos) (le_of_lt hBρ_pos))
        (by positivity)
      have hnn : (0 : ℝ) ≤ 1000000 * (B.rk : ℝ) ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hm_cast hnn
    calc ν * B.ρ / (2000000 * (B.rk : ℝ) ^ 2 * (m_rk : ℝ))
        = (1 / 2 : ℝ) * (ν * B.ρ / (1000000 * (B.rk : ℝ) ^ 2 * (m_rk : ℝ))) := by ring
      _ ≤ κ * ρ' := mul_le_mul hκ_lo h1 (by positivity) (le_of_lt hκ_pos)
  refine ⟨B', hB'_reg, hB'_sub_B, hB'_ρ_le, hB'_rk_card, hB'_ρ_ge, ?_⟩
  -- Step 4: Fourier inversion + Parseval + Cauchy-Schwarz gives `|G (z + t) - G z| ≤ ε / 8`.
  intro t ht z
  have ht_raw : t ∈ Braw.carrier := hB'_sub_raw ht
  have hdft_X : ∀ r : ZMod M, ‖dft (muSet X) r‖ = ‖dft (muSet T) r‖ := by
    intro r
    have hmuX : muSet X = fun x => muSet T (x + z₀) := by
      ext x; unfold muSet; rw [hXcard]
      have hiff : x ∈ X ↔ x + z₀ ∈ T := by
        simp only [X, Finset.mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩; simpa using ha
        · intro h; exact ⟨x + z₀, h, by ring⟩
      by_cases h : x ∈ X
      · simp [h, hiff.mp h]
      · have h2 : x + z₀ ∉ T := fun h' => h (hiff.mpr h')
        simp [h, h2]
    rw [hmuX, dft_translate, norm_mul, norm_zchar, mul_one]
  have h2pow : (1 / 2 : ℝ) ^ k ≤ ν := by
    have hk_ge : 2 * Nat.ceil (Real.log (2 / ν)) ≤ k := le_max_right 1 _
    set c_nat : ℕ := Nat.ceil (Real.log (2 / ν))
    have hlog : Real.log (2 / ν) ≤ (c_nat : ℝ) := Nat.le_ceil _
    have hexp : 2 / ν ≤ Real.exp (c_nat : ℝ) := (Real.log_le_iff_le_exp (by positivity)).mp hlog
    have h4pow : Real.exp (c_nat : ℝ) ≤ (2 : ℝ) ^ (2 * c_nat) := by
      have he4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have hc : Real.exp (c_nat : ℝ) = (Real.exp 1) ^ c_nat := by rw [← Real.exp_nat_mul]; simp
      rw [hc, pow_mul]
      calc (Real.exp 1) ^ c_nat ≤ (4 : ℝ) ^ c_nat :=
            pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he4 c_nat
        _ = ((2 : ℝ) ^ 2) ^ c_nat := by norm_num
    have h2k : (2 / ν) ≤ (2 : ℝ) ^ k :=
      le_trans (le_trans hexp h4pow) (pow_le_pow_right₀ (by norm_num) hk_ge)
    have hinv : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by
      rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow]
    have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hmul := mul_le_mul_of_nonneg_left h2k (le_of_lt hpos2)
    rw [hinv] at hmul
    have h1 : (1 / 2 : ℝ) ^ k * 2 ≤ ν := by
      have h2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hν_pos)
      have h3 : (1 / 2 : ℝ) ^ k * (2 / ν) * ν = (1 / 2 : ℝ) ^ k * 2 := by field_simp
      linarith
    linarith
  have hG_diff : |G (z + t) - G z| ≤ ε / 8 := by
    have h1 := bohr_ap_fourier_step A Mset L X hA hMset hL hXne hk_ge1 hν_pos h2pow
      (fun r hr => hSpec_ann r (by rwa [← hdft_X r]) t ht_raw) z
    have h2 : η * max 1 ((L.card : ℝ) / (Mset.card : ℝ)) ≤ 1 := by
      have hη_leR : η ≤ (Mset.card : ℝ) / (L.card : ℝ) := min_le_right 1 _
      rcases le_total 1 ((L.card : ℝ) / (Mset.card : ℝ)) with hge | hle
      · rw [max_eq_right hge]
        have hmul := mul_le_mul_of_nonneg_right hη_leR (div_nonneg (le_of_lt hLc) (le_of_lt hMc))
        have hcan : (Mset.card : ℝ) / (L.card : ℝ) * ((L.card : ℝ) / (Mset.card : ℝ)) = 1 := by
          field_simp
        linarith only [hmul, hcan]
      · rw [max_eq_left hle, mul_one]; exact hη_le1
    have h3 : 2 * ν * max 1 ((L.card : ℝ) / (Mset.card : ℝ)) ≤ ε / 8 := by
      have hν_def : ν = (ε / 16) * η := rfl
      rw [hν_def]
      have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (ε / 16) by positivity)
      linarith only [hmul]
    linarith only [h1, h3]
  have h1 := hFG_close (z + t)
  have h2 := hFG_close z
  have htri : |F (z + t) - F z| ≤ |F (z + t) - G (z + t)| + |G (z + t) - G z| + |G z - F z| := by
    have heq : F (z + t) - F z = (F (z + t) - G (z + t)) + (G (z + t) - G z) + (G z - F z) := by
      ring
    rw [heq]
    calc |(F (z + t) - G (z + t)) + (G (z + t) - G z) + (G z - F z)|
        ≤ |(F (z + t) - G (z + t)) + (G (z + t) - G z)| + |G z - F z| := abs_add_le _ _
      _ ≤ |F (z + t) - G (z + t)| + |G (z + t) - G z| + |G z - F z| := by
          linarith only [abs_add_le (F (z + t) - G (z + t)) (G (z + t) - G z)]
  rw [abs_sub_comm (F (z + t)) (G (z + t))] at htri
  linarith only [htri, h1, h2, hG_diff, hε_pos]

/-! ## Section 5: Kelley-Meka Bohr Iteration, Unbalancing, Lifting, and Erdős Short Progressions -/

/-- Logarithmic density parameter `L(α) = log(2 / α) + 2`. -/
private noncomputable def Lval (α : ℝ) : ℝ := Real.log (2 / α) + 2

private lemma Lval_ge_two {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) : 2 ≤ Lval α := by
  unfold Lval
  have h1 : (1 : ℝ) ≤ 2 / α := by rw [le_div_iff₀ hα_pos]; linarith
  linarith [Real.log_nonneg h1]

private lemma Lval_anti {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h12 : α₁ ≤ α₂) :
    Lval α₂ ≤ Lval α₁ := by
  unfold Lval
  have h2 : 0 < α₂ := lt_of_lt_of_le h1 h12
  have hdiv : 2 / α₂ ≤ 2 / α₁ := div_le_div_of_nonneg_left (by norm_num) h1 h12
  linarith [Real.log_le_log (div_pos (by norm_num) h2) hdiv]

private lemma log_inv_le_Lval {α : ℝ} (hα_pos : 0 < α) :
    Real.log (1 / α) ≤ Lval α := by
  unfold Lval
  have h1 : 1 / α ≤ 2 / α := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hα_pos)
  linarith [Real.log_le_log (div_pos (by norm_num) hα_pos) h1]

private lemma Lval_half_le {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    Lval (α / 2) ≤ 2 * Lval α := by
  have hL2 : 2 ≤ Lval α := Lval_ge_two hα_pos hα_le
  have hrew : 2 / (α / 2) = 2 * (2 / α) := by ring
  unfold Lval at *
  rw [hrew, Real.log_mul (by norm_num) (ne_of_gt (div_pos (by norm_num) hα_pos))]
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  linarith

private lemma log_le_self_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma log_two_pow_le (k : ℕ) : Real.log ((2 : ℝ) ^ k) ≤ (k : ℝ) := by
  rw [Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

private lemma log_const_le_of_le_two_pow {c : ℝ} (hc : 0 < c) {k : ℕ} (hle : c ≤ (2 : ℝ) ^ k) :
    Real.log c ≤ (k : ℝ) :=
  le_trans (Real.log_le_log hc hle) (log_two_pow_le k)

private lemma specNonneg_smul {M : ℕ} [NeZero M] {f : ZMod M → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : SpecNonneg f) : SpecNonneg (fun x => c * f x) := by
  intro r
  have hdft : dft (fun x => c * f x) r = (c : ℂ) * dft f r := by
    unfold dft
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro x _; push_cast; ring
  rw [hdft]
  have hre : ((c : ℂ) * dft f r).re = c * (dft f r).re := by simp
  have him : ((c : ℂ) * dft f r).im = c * (dft f r).im := by simp
  exact ⟨by rw [him, (hf r).1, mul_zero], by rw [hre]; exact mul_nonneg hc (hf r).2⟩

private lemma dconv_eq_avg_sub {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) (x : ZMod M) :
    dconv f g x = avg (fun a => f a * g (a - x)) := by
  unfold dconv
  have htr := avg_translate (fun y => f (x + y) * g y) (-x)
  rw [← htr]
  congr 1; ext a
  have h1 : x + (a + -x) = a := by ring
  have h2 : a + -x = a - x := by ring
  rw [h1, h2]

private lemma dconv_muSet_translate_eq_conv {M : ℕ} [NeZero M] (U V : Finset (ZMod M))
    (hVsymm : ∀ x, x ∈ V → -x ∈ V) (t x : ZMod M) :
    dconv (muSet U) (muSet (V.image (· - t))) x = conv (muSet U) (muSet V) (x - t) := by
  have hcard : (V.image (· - t)).card = V.card :=
    Finset.card_image_of_injective V sub_left_injective
  rw [dconv_eq_avg_sub]; unfold conv
  congr 1; ext y
  have hmu : muSet (V.image (· - t)) (y - x) = muSet V (x - t - y) := by
    unfold muSet; rw [hcard]
    have hiff : y - x ∈ V.image (· - t) ↔ x - t - y ∈ V := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨v, hv, hveq⟩
        have hneg : x - t - y = -v := by linear_combination hveq
        rw [hneg]; exact hVsymm v hv
      · intro h
        refine ⟨-(x - t - y), hVsymm _ h, ?_⟩; ring
    by_cases h : y - x ∈ V.image (· - t)
    · simp [h, hiff.mp h]
    · have h2 : x - t - y ∉ V := fun h' => h (hiff.mpr h')
      simp [h, h2]
  rw [hmu]

private lemma iprod_conv_dconv_self_exists_translate {M : ℕ} [NeZero M]
    (U V : Finset (ZMod M)) (hU : U.Nonempty) (hV : V.Nonempty)
    (hUsymm : ∀ x, x ∈ U → -x ∈ U) (hVsymm : ∀ x, x ∈ V → -x ∈ V)
    (g : ZMod M → ℝ) {R : ℝ}
    (hle : R ≤ iprod (conv (dconv (muSet U) (muSet U)) (dconv (muSet V) (muSet V))) g) :
    ∃ t : ZMod M, R ≤ iprod (dconv (muSet U) (muSet (V.image (· - t)))) g := by
  have hmu_symm : ∀ (S : Finset (ZMod M)), (∀ x, x ∈ S → -x ∈ S) →
      dconv (muSet S) (muSet S) = conv (muSet S) (muSet S) := by
    intro S hS; ext x; rw [dconv_eq_avg_sub]; unfold conv
    congr 1; ext y
    have h1 : muSet S (y - x) = muSet S (x - y) := by
      unfold muSet
      have hiff : y - x ∈ S ↔ x - y ∈ S := by
        constructor
        · intro h; have := hS _ h; rwa [neg_sub] at this
        · intro h; have := hS _ h; rwa [neg_sub] at this
      by_cases h : y - x ∈ S
      · simp [h, hiff.mp h]
      · have h2 : x - y ∉ S := fun h' => h (hiff.mpr h')
        simp [h, h2]
    rw [h1]
  have hmeas : conv (dconv (muSet U) (muSet U)) (dconv (muSet V) (muSet V)) =
      conv (conv (muSet U) (muSet V)) (conv (muSet U) (muSet V)) := by
    rw [hmu_symm U hUsymm, hmu_symm V hVsymm, conv_assoc,
      ← conv_assoc (muSet U) (muSet V) (muSet V),
      conv_comm (conv (muSet U) (muSet V)) (muSet V),
      ← conv_assoc (muSet U) (muSet V) (conv (muSet U) (muSet V))]
  set w : ZMod M → ℝ := conv (muSet U) (muSet V)
  have hw_nn : ∀ t, 0 ≤ w t := conv_nonneg (muSet_nonneg U) (muSet_nonneg V)
  have hw_avg : avg w = 1 := by rw [avg_conv, avg_muSet hU, avg_muSet hV, mul_one]
  have hexp : iprod (conv w w) g = avg (fun t => w t * iprod (fun x => w (x - t)) g) := by
    unfold iprod conv
    simp only [avg, sum_div_eq, Finset.mul_sum, Finset.sum_mul, mul_div_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hmeas, hexp] at hle
  by_contra hall
  push Not at hall
  have hstrict : ∀ t : ZMod M, w t * iprod (fun x => w (x - t)) g ≤ w t * R := by
    intro t
    have hlt : iprod (fun x => w (x - t)) g < R := by
      have heq : (fun x => w (x - t)) = dconv (muSet U) (muSet (V.image (· - t))) := by
        ext x; exact (dconv_muSet_translate_eq_conv U V hVsymm t x).symm
      rw [heq]; exact hall t
    exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (hw_nn t)
  have hpos_t : ∃ t : ZMod M, 0 < w t := by
    by_contra h0; push Not at h0
    have hzero : avg w = 0 := by
      have : w = fun _ => 0 := funext (fun t => le_antisymm (h0 t) (hw_nn t))
      rw [this, avg_const]
    linarith [hw_avg]
  rcases hpos_t with ⟨t₀, ht₀⟩
  have hlt_t₀ : w t₀ * iprod (fun x => w (x - t₀)) g < w t₀ * R := by
    have hlt : iprod (fun x => w (x - t₀)) g < R := by
      have heq : (fun x => w (x - t₀)) = dconv (muSet U) (muSet (V.image (· - t₀))) := by
        ext x; exact (dconv_muSet_translate_eq_conv U V hVsymm t₀ x).symm
      rw [heq]; exact hall t₀
    exact mul_lt_mul_of_pos_left hlt ht₀
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hsum_lt : ∑ t : ZMod M, w t * iprod (fun x => w (x - t)) g < ∑ t : ZMod M, w t * R :=
    Finset.sum_lt_sum (fun t _ => hstrict t) ⟨t₀, Finset.mem_univ t₀, hlt_t₀⟩
  have havg_lt : avg (fun t => w t * iprod (fun x => w (x - t)) g) < avg (fun t => w t * R) :=
    div_lt_div_of_pos_right hsum_lt hM
  have hrhs : avg (fun t => w t * R) = R := by
    have : (fun t => w t * R) = fun t => R * w t := by ext t; ring
    rw [this, avg_mul_left, hw_avg, mul_one]
  linarith

private lemma iprod_conv_dconv_adjoint {M : ℕ} [NeZero M]
    (u h g : ZMod M → ℝ) :
    iprod (conv u h) (dconv g g) =
      avg (fun a => g a * avg (fun y => h y * conv u g (a - y))) := by
  have hstep1 : iprod (conv u h) (dconv g g) =
      avg (fun a => g a * avg (fun s => u s * avg (fun x => h (x - s) * g (a - x)))) := by
    unfold iprod conv
    simp_rw [dconv_eq_avg_sub]
    simp only [avg, sum_div_eq, Finset.mul_sum, Finset.sum_mul, mul_div_assoc]
    trans ∑ x : ZMod M, ∑ a : ZMod M, ∑ s : ZMod M,
        u s * h (x - s) / (M : ℝ) * (g a * g (a - x) / (M : ℝ)) / (M : ℝ)
    · apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro s _; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro x _; ring
  rw [hstep1]
  congr 1; ext a; congr 1
  have hshift : ∀ s : ZMod M,
      avg (fun x => h (x - s) * g (a - x)) = avg (fun y => h y * g (a - y - s)) := by
    intro s
    have htr := avg_translate (fun x => h (x - s) * g (a - x)) s
    rw [← htr]
    congr 1; ext y; congr 1
    · rw [add_sub_cancel_right]
    · congr 1; ring
  simp_rw [hshift]
  unfold conv
  simp only [avg, sum_div_eq, Finset.mul_sum, mul_div_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro s _; ring

private lemma conv_muSet_symm_eq_card {M : ℕ} [NeZero M] (B A : Finset (ZMod M))
    (hB : B.Nonempty) (hA : A.Nonempty) (hBsymm : ∀ x, x ∈ B → -x ∈ B) (y : ZMod M) :
    conv (muSet B) (muSet A) y =
      ((M : ℝ) / (A.card : ℝ)) * (((A.image (· - y)) ∩ B).card : ℝ) / (B.card : ℝ) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  unfold conv avg muSet
  have hpt : ∀ s : ZMod M,
      (if s ∈ B then (M : ℝ) / (B.card : ℝ) else 0) *
        (if y - s ∈ A then (M : ℝ) / (A.card : ℝ) else 0) =
      if -s ∈ (A.image (· - y)) ∩ B then ((M : ℝ) / (B.card : ℝ)) * ((M : ℝ) / (A.card : ℝ))
      else 0 := by
    intro s
    have hiff : s ∈ B ∧ y - s ∈ A ↔ -s ∈ (A.image (· - y)) ∩ B := by
      simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨hsB, hysA⟩
        exact ⟨⟨y - s, hysA, by ring⟩, hBsymm s hsB⟩
      · rintro ⟨⟨a, haA, haeq⟩, hnsB⟩
        have hsB : s ∈ B := by simpa using hBsymm (-s) hnsB
        have hys : y - s = a := by linear_combination -haeq
        exact ⟨hsB, hys ▸ haA⟩
    by_cases h1 : s ∈ B <;> by_cases h2 : y - s ∈ A
    · have h3 : -s ∈ (A.image (· - y)) ∩ B := hiff.mp ⟨h1, h2⟩
      simp [h1, h2, h3]
    · have h3 : -s ∉ (A.image (· - y)) ∩ B := fun h' => h2 (hiff.mpr h').2
      simp [h1, h2, h3]
    · have h3 : -s ∉ (A.image (· - y)) ∩ B := fun h' => h1 (hiff.mpr h').1
      simp [h1, h2, h3]
    · have h3 : -s ∉ (A.image (· - y)) ∩ B := fun h' => h1 (hiff.mpr h').1
      simp [h1, h2, h3]
  simp_rw [hpt]
  have hneg_sum : ∑ s : ZMod M, (if -s ∈ (A.image (· - y)) ∩ B then
      ((M : ℝ) / (B.card : ℝ)) * ((M : ℝ) / (A.card : ℝ)) else 0) =
      ∑ s : ZMod M, (if s ∈ (A.image (· - y)) ∩ B then
      ((M : ℝ) / (B.card : ℝ)) * ((M : ℝ) / (A.card : ℝ)) else 0) :=
    Equiv.sum_comp (Equiv.neg (ZMod M)) (fun s : ZMod M =>
      if s ∈ (A.image (· - y)) ∩ B then
        ((M : ℝ) / (B.card : ℝ)) * ((M : ℝ) / (A.card : ℝ)) else 0)
  rw [hneg_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp

private lemma iprod_conv_muSet_dconv_eq_avg_ap {M : ℕ} [NeZero M]
    (B A₁ A₂ S : Finset (ZMod M)) (hBsymm : ∀ x, x ∈ B → -x ∈ B) :
    let F : ZMod M → ℝ := conv (muSet A₁) (conv (muSet (A₂.image (- ·))) (indSet (S.image (- ·))))
    F 0 = iprod (dconv (muSet A₁) (muSet A₂)) (indSet S) ∧
    iprod (conv (muSet B) (dconv (muSet A₁) (muSet A₂))) (indSet S) =
      avg (fun s => muSet B s * F s) := by
  intro F
  have hA₂_card : (A₂.image (- ·)).card = A₂.card :=
    Finset.card_image_of_injective A₂ neg_injective
  have hmu_neg : ∀ v : ZMod M, muSet (A₂.image (- ·)) v = muSet A₂ (-v) := by
    intro v; unfold muSet; rw [hA₂_card]
    have hiff : v ∈ A₂.image (- ·) ↔ -v ∈ A₂ := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro h; exact ⟨-v, h, neg_neg v⟩
    by_cases h : v ∈ A₂.image (- ·)
    · simp [h, hiff.mp h]
    · have h2 : -v ∉ A₂ := fun h' => h (hiff.mpr h')
      simp [h, h2]
  have hind_neg : ∀ v : ZMod M, indSet (S.image (- ·)) v = indSet S (-v) := by
    intro v; unfold indSet
    have hiff : v ∈ S.image (- ·) ↔ -v ∈ S := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; simpa using ha
      · intro h; exact ⟨-v, h, neg_neg v⟩
    by_cases h : v ∈ S.image (- ·)
    · simp [h, hiff.mp h]
    · have h2 : -v ∉ S := fun h' => h (hiff.mpr h')
      simp [h, h2]
  have hF_eval : ∀ s : ZMod M,
      F (-s) = avg (fun u => dconv (muSet A₁) (muSet A₂) u * indSet S (u + s)) := by
    intro s
    have hinner : ∀ a₁ : ZMod M,
        conv (muSet (A₂.image (- ·))) (indSet (S.image (- ·))) (-s - a₁) =
        avg (fun u => muSet A₂ (a₁ - u) * indSet S (u + s)) := by
      intro a₁
      unfold conv
      have h1 : (fun v => muSet (A₂.image (- ·)) v * indSet (S.image (- ·)) (-s - a₁ - v)) =
          fun v => muSet A₂ (-v) * indSet S (a₁ + v + s) := by
        ext v; rw [hmu_neg, hind_neg]
        congr 2; ring
      rw [h1]
      have htr := avg_translate (fun u => muSet A₂ (a₁ - u) * indSet S (u + s)) a₁
      rw [← htr]
      congr 1; ext v
      have harg1 : -v = a₁ - (v + a₁) := by ring
      have harg2 : a₁ + v + s = v + a₁ + s := by ring
      rw [harg1, harg2]
    change avg (fun a₁ => muSet A₁ a₁ *
      conv (muSet (A₂.image (- ·))) (indSet (S.image (- ·))) (-s - a₁)) = _
    simp_rw [hinner, dconv_eq_avg_sub]
    simp only [avg, sum_div_eq, Finset.mul_sum, Finset.sum_mul, mul_div_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro a₁ _; ring
  constructor
  · have h0 := hF_eval 0
    simp only [neg_zero, add_zero] at h0
    exact h0
  · have h1 : iprod (conv (muSet B) (dconv (muSet A₁) (muSet A₂))) (indSet S) =
        avg (fun s => muSet B s *
          avg (fun x => dconv (muSet A₁) (muSet A₂) (x - s) * indSet S x)) := by
      unfold iprod conv
      simp only [avg, sum_div_eq, Finset.mul_sum, Finset.sum_mul, mul_div_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro x _; ring
    have h2 : ∀ s : ZMod M,
        avg (fun x => dconv (muSet A₁) (muSet A₂) (x - s) * indSet S x) = F (-s) := by
      intro s
      rw [hF_eval s]
      have htr := avg_translate (fun x => dconv (muSet A₁) (muSet A₂) (x - s) * indSet S x) s
      rw [← htr]
      congr 1; ext u; rw [add_sub_cancel_right]
    rw [h1]; simp_rw [h2]
    have hneg := avg_neg (fun s => muSet B s * F (-s))
    rw [← hneg]
    congr 1; ext s
    rw [neg_neg]
    congr 1
    unfold muSet
    have hiff : -s ∈ B ↔ s ∈ B := by
      constructor
      · intro h; simpa using hBsymm (-s) h
      · exact hBsymm s
    by_cases h : -s ∈ B
    · simp [h, hiff.mp h]
    · have h2' : s ∉ B := fun h' => h (hiff.mpr h')
      simp [h, h2']

/-- Pure numerical parameter bounds for Proposition 15's Bohr almost-periodicity step. -/
private lemma prop15_ap_param_bounds {αB B''ρ B'''ρ : ℝ} {p₁ A₁c negSc Bapc rkB'' B'''Γ BapΓ : ℕ}
    (hαB_pos : 0 < αB) (hαB_le1 : αB ≤ 1) (hp1_ge : 600 ≤ p₁)
    (hB''ρ_pos : 0 < B''ρ) (hB'''ρ_pos : 0 < B'''ρ)
    (hA₁c_pos : 0 < A₁c) (hnegSc_pos : 0 < negSc) (hBapc_pos : 0 < Bapc)
    (hrkB''_pos : 1 ≤ rkB'') (hBapΓ_le : BapΓ ≤ rkB'')
    (hratio : (negSc : ℝ) / (A₁c : ℝ) ≤ 32 / αB ^ (2 * p₁)) :
    let K := 32 / αB ^ (2 * p₁)
    let η := min 1 ((A₁c : ℝ) / (negSc : ℝ))
    let ν := ((1 / 256 : ℝ) / 16) * η
    let k_ap := max 1 (2 * Nat.ceil (Real.log (2 / ν)))
    let q_ap := max 1 (Nat.ceil (Real.log (2 * (negSc : ℝ) / (A₁c : ℝ))))
    let m_cs := Nat.ceil (192 * (q_ap : ℝ) ^ 2 * (k_ap : ℝ) ^ 2 / ((1 / 256 : ℝ) / 8) ^ 2)
    let σ_lb := (1 / 2 : ℝ) * ((Bapc : ℝ) / (Bapc : ℝ)) / K ^ m_cs
    let m_rk := max 1 (Nat.ceil (16 * Real.log (8 / σ_lb)))
    B'''Γ ≤ BapΓ + m_rk →
    ν * (B''ρ / (200 * (rkB'' : ℝ))) / (2000000 * (rkB'' : ℝ) ^ 2 * (m_rk : ℝ)) ≤ B'''ρ →
    ((max B'''Γ 1 : ℕ) : ℝ) ≤ (rkB'' : ℝ) + (10 ^ 14 : ℝ) * (p₁ : ℝ) ^ 5 * (Lval αB) ^ 5 ∧
    Real.log (2 / B'''ρ) ≤ Real.log (2 / B''ρ) + 50 + 3 * (rkB'' : ℝ) +
      (10 ^ 14 : ℝ) * (p₁ : ℝ) ^ 5 * (Lval αB) ^ 5 + 2 * (p₁ : ℝ) * Lval αB := by
  intro K η ν k_ap q_ap m_cs σ_lb m_rk hB'''Γ_le hB'''ρ_ge
  have hL_ge2 : 2 ≤ Lval αB := Lval_ge_two hαB_pos hαB_le1
  have hp1_r : (600 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp1_ge
  have hA₁c_r : (0 : ℝ) < (A₁c : ℝ) := by exact_mod_cast hA₁c_pos
  have hnegSc_r : (0 : ℝ) < (negSc : ℝ) := by exact_mod_cast hnegSc_pos
  have hBapc_r : (0 : ℝ) < (Bapc : ℝ) := by exact_mod_cast hBapc_pos
  have hrk_r : (0 : ℝ) < (rkB'' : ℝ) := by exact_mod_cast hrkB''_pos
  have hαp_pos : 0 < αB ^ (2 * p₁) := pow_pos hαB_pos _
  have hαp_le1 : αB ^ (2 * p₁) ≤ 1 := pow_le_one₀ (le_of_lt hαB_pos) hαB_le1
  have hK_ge1 : 1 ≤ K := by rw [le_div_iff₀ hαp_pos]; linarith
  have hK_pos : 0 < K := by linarith
  have hη_ge : 1 / K ≤ η := by
    apply le_min
    · exact (div_le_one hK_pos).mpr hK_ge1
    · have h1 := (div_le_iff₀ hA₁c_r).mp hratio
      rw [div_le_div_iff₀ hK_pos hnegSc_r, one_mul]
      linarith
  have hν_ge : 1 / (4096 * K) ≤ ν := by
    have hmul := mul_le_mul_of_nonneg_left hη_ge (show 0 ≤ (1 / 256 : ℝ) / 16 by norm_num)
    have hrew : (1 / 256 : ℝ) / 16 * (1 / K) = 1 / (4096 * K) := by ring
    exact le_trans (le_of_eq hrew.symm) hmul
  have hν_pos : 0 < ν := lt_of_lt_of_le (div_pos (by norm_num) (mul_pos (by norm_num) hK_pos)) hν_ge
  have hlogK_le : Real.log K ≤ 3 * (p₁ : ℝ) * Lval αB := by
    have hK_eq : K = 32 * (1 / αB) ^ (2 * p₁) := by
      simp only [K]; rw [div_eq_mul_inv, one_div, inv_pow]
    rw [hK_eq, Real.log_mul (by norm_num) (ne_of_gt (pow_pos (div_pos (by norm_num) hαB_pos) _)),
      Real.log_pow]
    have h1 : Real.log 32 ≤ 5 :=
      log_const_le_of_le_two_pow (by norm_num) (by norm_num : (32 : ℝ) ≤ 2 ^ 5)
    have h2 : Real.log (1 / αB) ≤ Lval αB := log_inv_le_Lval hαB_pos
    have hcast : ((2 * p₁ : ℕ) : ℝ) = 2 * (p₁ : ℝ) := by push_cast; ring
    rw [hcast]; nlinarith only [h1, h2, hL_ge2, hp1_r]
  have hlog_8192K : Real.log (8192 * K) ≤ 3 * (p₁ : ℝ) * Lval αB := by
    have hK_eq : 8192 * K = 262144 * (1 / αB) ^ (2 * p₁) := by
      simp only [K, one_div, inv_pow]; field_simp; ring
    rw [hK_eq, Real.log_mul (by norm_num) (ne_of_gt (pow_pos (div_pos (by norm_num) hαB_pos) _)),
      Real.log_pow]
    have h1 : Real.log 262144 ≤ 18 :=
      log_const_le_of_le_two_pow (by norm_num) (by norm_num : (262144 : ℝ) ≤ 2 ^ 18)
    have h2 : Real.log (1 / αB) ≤ Lval αB := log_inv_le_Lval hαB_pos
    have hcast : ((2 * p₁ : ℕ) : ℝ) = 2 * (p₁ : ℝ) := by push_cast; ring
    rw [hcast]; nlinarith only [h1, h2, hL_ge2, hp1_r]
  have hlogν_le : Real.log (2 / ν) ≤ 3 * (p₁ : ℝ) * Lval αB := by
    have h2ν : 2 / ν ≤ 8192 * K := by
      rw [div_le_iff₀ hν_pos]
      have hmul := mul_le_mul_of_nonneg_left hν_ge (show 0 ≤ 8192 * K by positivity)
      have hcan : 8192 * K * (1 / (4096 * K)) = 2 := by field_simp; ring
      linarith only [hmul, hcan]
    exact le_trans (Real.log_le_log (div_pos (by norm_num) hν_pos) h2ν) hlog_8192K
  have hk_le : (k_ap : ℝ) ≤ 8 * (p₁ : ℝ) * Lval αB := by
    have h1 : (Nat.ceil (Real.log (2 / ν)) : ℝ) ≤ 3 * (p₁ : ℝ) * Lval αB + 1 := by
      rcases le_or_gt (Real.log (2 / ν)) 0 with hle | hgt
      · rw [Nat.ceil_eq_zero.mpr hle]; push_cast; nlinarith only [hL_ge2, hp1_r]
      · linarith only [Nat.ceil_lt_add_one (le_of_lt hgt), hlogν_le]
    have h2 : (k_ap : ℝ) = max 1 (2 * (Nat.ceil (Real.log (2 / ν)) : ℝ)) := by
      simp only [k_ap]; push_cast; rfl
    rw [h2]; apply max_le (by nlinarith only [hL_ge2, hp1_r]); nlinarith only [h1, hL_ge2, hp1_r]
  have hq_le : (q_ap : ℝ) ≤ 4 * (p₁ : ℝ) * Lval αB := by
    have hlogq : Real.log (2 * (negSc : ℝ) / (A₁c : ℝ)) ≤ 3 * (p₁ : ℝ) * Lval αB := by
      have hle : 2 * (negSc : ℝ) / (A₁c : ℝ) ≤ 8192 * K := by
        have hrew : 2 * (negSc : ℝ) / (A₁c : ℝ) = 2 * ((negSc : ℝ) / (A₁c : ℝ)) := by ring
        rw [hrew]; linarith only [hratio, hK_ge1]
      exact le_trans (Real.log_le_log (by positivity) hle) hlog_8192K
    have h1 : (Nat.ceil (Real.log (2 * (negSc : ℝ) / (A₁c : ℝ))) : ℝ) ≤
        3 * (p₁ : ℝ) * Lval αB + 1 := by
      rcases le_or_gt (Real.log (2 * (negSc : ℝ) / (A₁c : ℝ))) 0 with hle | hgt
      · rw [Nat.ceil_eq_zero.mpr hle]; push_cast; nlinarith only [hL_ge2, hp1_r]
      · linarith only [Nat.ceil_lt_add_one (le_of_lt hgt), hlogq]
    have h2 : (q_ap : ℝ) = max 1 (Nat.ceil (Real.log (2 * (negSc : ℝ) / (A₁c : ℝ))) : ℝ) := by
      simp only [q_ap]; push_cast; rfl
    rw [h2]; apply max_le (by nlinarith only [hL_ge2, hp1_r]); nlinarith only [h1, hL_ge2, hp1_r]
  have hmcs_le : (m_cs : ℝ) ≤ (10 ^ 12 : ℝ) * (p₁ : ℝ) ^ 4 * (Lval αB) ^ 4 := by
    have hceil : (m_cs : ℝ) <
        192 * (q_ap : ℝ) ^ 2 * (k_ap : ℝ) ^ 2 / ((1 / 256 : ℝ) / 8) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hq2 : (q_ap : ℝ) ^ 2 ≤ (4 * (p₁ : ℝ) * Lval αB) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le 2
    have hk2 : (k_ap : ℝ) ^ 2 ≤ (8 * (p₁ : ℝ) * Lval αB) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
    have hqk : (q_ap : ℝ) ^ 2 * (k_ap : ℝ) ^ 2 ≤ 1024 * (p₁ : ℝ) ^ 4 * (Lval αB) ^ 4 := by
      have h1 := mul_le_mul hq2 hk2 (sq_nonneg _) (by positivity)
      have h2 : (4 * (p₁ : ℝ) * Lval αB) ^ 2 * (8 * (p₁ : ℝ) * Lval αB) ^ 2 =
          1024 * (p₁ : ℝ) ^ 4 * (Lval αB) ^ 4 := by ring
      linarith only [h1, h2]
    have hdiv_eq : 192 * (q_ap : ℝ) ^ 2 * (k_ap : ℝ) ^ 2 / ((1 / 256 : ℝ) / 8) ^ 2 =
        805306368 * ((q_ap : ℝ) ^ 2 * (k_ap : ℝ) ^ 2) := by ring
    have hp4L4 : 1 ≤ (p₁ : ℝ) ^ 4 * (Lval αB) ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hp1_r]))
        (one_le_pow₀ (by linarith only [hL_ge2]))
    nlinarith only [hceil, hdiv_eq, hqk, hp4L4]
  have hmcs_ge1 : (1 : ℝ) ≤ (m_cs : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q_ap : ℝ) := by exact_mod_cast le_max_left 1 _
    have hk1 : (1 : ℝ) ≤ (k_ap : ℝ) := by exact_mod_cast le_max_left 1 _
    have h1 : 1 ≤ (q_ap : ℝ) ^ 2 * (k_ap : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq1) (one_le_pow₀ hk1)
    have hdiv_eq : 192 * (q_ap : ℝ) ^ 2 * (k_ap : ℝ) ^ 2 / ((1 / 256 : ℝ) / 8) ^ 2 =
        805306368 * ((q_ap : ℝ) ^ 2 * (k_ap : ℝ) ^ 2) := by ring
    exact le_trans (by linarith only [h1, hdiv_eq]) (Nat.le_ceil _)
  have hmrk_le : (m_rk : ℝ) ≤ (10 ^ 14 : ℝ) * (p₁ : ℝ) ^ 5 * (Lval αB) ^ 5 := by
    have hσ_eq : 8 / σ_lb = 16 * K ^ m_cs := by
      simp only [σ_lb]; rw [div_self (ne_of_gt hBapc_r), mul_one]; field_simp; ring
    have hlogσ : Real.log (8 / σ_lb) ≤ 4 * (m_cs : ℝ) * (p₁ : ℝ) * Lval αB := by
      rw [hσ_eq, Real.log_mul (by norm_num) (ne_of_gt (pow_pos hK_pos m_cs)), Real.log_pow]
      have hlog16 : Real.log 16 ≤ 4 :=
        log_const_le_of_le_two_pow (by norm_num) (by norm_num : (16 : ℝ) ≤ 2 ^ 4)
      have hprod := mul_le_mul_of_nonneg_left hlogK_le (Nat.cast_nonneg (α := ℝ) m_cs)
      have h4 : (4 : ℝ) ≤ (m_cs : ℝ) * (p₁ : ℝ) * Lval αB := by
        have h1 : (4 : ℝ) ≤ (p₁ : ℝ) * Lval αB := by nlinarith only [hp1_r, hL_ge2]
        nlinarith only [hmcs_ge1, h1]
      linarith only [hlog16, hprod, h4]
    have h16 : 16 * Real.log (8 / σ_lb) ≤ 64 * (10 ^ 12 : ℝ) * (p₁ : ℝ) ^ 5 * (Lval αB) ^ 5 := by
      have h1 : 16 * Real.log (8 / σ_lb) ≤ 64 * (m_cs : ℝ) * ((p₁ : ℝ) * Lval αB) := by
        linarith only [hlogσ]
      have h2 := mul_le_mul_of_nonneg_right hmcs_le (show 0 ≤ (p₁ : ℝ) * Lval αB by positivity)
      have h3 : (10 ^ 12 : ℝ) * (p₁ : ℝ) ^ 4 * (Lval αB) ^ 4 * ((p₁ : ℝ) * Lval αB) =
          (10 ^ 12 : ℝ) * (p₁ : ℝ) ^ 5 * (Lval αB) ^ 5 := by ring
      nlinarith only [h1, h2, h3]
    have hceil_le : (Nat.ceil (16 * Real.log (8 / σ_lb)) : ℝ) ≤
        64 * (10 ^ 12 : ℝ) * (p₁ : ℝ) ^ 5 * (Lval αB) ^ 5 + 1 := by
      rcases le_or_gt (16 * Real.log (8 / σ_lb)) 0 with hle | hgt
      · rw [Nat.ceil_eq_zero.mpr hle]; push_cast; positivity
      · linarith only [Nat.ceil_lt_add_one (le_of_lt hgt), h16]
    have hp5L5 : 1 ≤ (p₁ : ℝ) ^ 5 * (Lval αB) ^ 5 :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hp1_r]))
        (one_le_pow₀ (by linarith only [hL_ge2]))
    have hcast : (m_rk : ℝ) = max 1 (Nat.ceil (16 * Real.log (8 / σ_lb)) : ℝ) := by
      simp only [m_rk]; push_cast; rfl
    rw [hcast]; apply max_le (by nlinarith only [hp5L5]); nlinarith only [hceil_le, hp5L5]
  constructor
  · have hmrk1 : 1 ≤ m_rk := le_max_left 1 _
    have hnat : max B'''Γ 1 ≤ rkB'' + m_rk := by
      apply max_le (le_trans hB'''Γ_le (Nat.add_le_add_right hBapΓ_le m_rk)) (by omega)
    have hcast : ((max B'''Γ 1 : ℕ) : ℝ) ≤ (rkB'' : ℝ) + (m_rk : ℝ) := by exact_mod_cast hnat
    linarith only [hcast, hmrk_le]
  · have hmrk_pos : (0 : ℝ) < (m_rk : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ m_rk)
    have hden_pos : 0 < 2000000 * (rkB'' : ℝ) ^ 2 * (m_rk : ℝ) := by positivity
    have hρ_lb : (1 / (4096 * K)) * (B''ρ / (200 * (rkB'' : ℝ))) /
        (2000000 * (rkB'' : ℝ) ^ 2 * (m_rk : ℝ)) ≤ B'''ρ := by
      refine le_trans ?_ hB'''ρ_ge
      apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
      exact mul_le_mul_of_nonneg_right hν_ge (by positivity)
    have halg : (1 / (4096 * K)) * (B''ρ / (200 * (rkB'' : ℝ))) /
        (2000000 * (rkB'' : ℝ) ^ 2 * (m_rk : ℝ)) =
        B''ρ / (52428800000000 * (rkB'' : ℝ) ^ 3 * (m_rk : ℝ) * (1 / αB) ^ (2 * p₁)) := by
      simp only [K, one_div, inv_pow]; field_simp; ring
    rw [halg] at hρ_lb
    have hbig_pos : 0 < 52428800000000 * (rkB'' : ℝ) ^ 3 * (m_rk : ℝ) * (1 / αB) ^ (2 * p₁) := by
      positivity
    have hratio_B : B''ρ / B'''ρ ≤
        52428800000000 * (rkB'' : ℝ) ^ 3 * (m_rk : ℝ) * (1 / αB) ^ (2 * p₁) := by
      rw [div_le_iff₀ hB'''ρ_pos]
      have hmul := mul_le_mul_of_nonneg_left hρ_lb (le_of_lt hbig_pos)
      rw [mul_div_cancel₀ _ (ne_of_gt hbig_pos)] at hmul
      linarith only [hmul]
    have hlog_split : Real.log (2 / B'''ρ) = Real.log (2 / B''ρ) + Real.log (B''ρ / B'''ρ) := by
      have hmul : 2 / B'''ρ = (2 / B''ρ) * (B''ρ / B'''ρ) := by field_simp
      rw [hmul, Real.log_mul (ne_of_gt (div_pos (by norm_num) hB''ρ_pos))
        (ne_of_gt (div_pos hB''ρ_pos hB'''ρ_pos))]
    rw [hlog_split]
    have hlog_rat : Real.log (B''ρ / B'''ρ) ≤
        Real.log (52428800000000 * (rkB'' : ℝ) ^ 3 * (m_rk : ℝ) * (1 / αB) ^ (2 * p₁)) :=
      Real.log_le_log (div_pos hB''ρ_pos hB'''ρ_pos) hratio_B
    have hlog_exp : Real.log (52428800000000 * (rkB'' : ℝ) ^ 3 * (m_rk : ℝ) * (1 / αB) ^ (2 * p₁)) =
        Real.log 52428800000000 + 3 * Real.log (rkB'' : ℝ) + Real.log (m_rk : ℝ) +
        ((2 * p₁ : ℕ) : ℝ) * Real.log (1 / αB) := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
      push_cast; ring
    have h50 : Real.log 52428800000000 ≤ 50 :=
      le_trans (log_const_le_of_le_two_pow (by norm_num)
        (by norm_num : (52428800000000 : ℝ) ≤ 2 ^ 46)) (by norm_num)
    have hrk_log : Real.log (rkB'' : ℝ) ≤ (rkB'' : ℝ) := log_le_self_of_pos hrk_r
    have hmrk_log : Real.log (m_rk : ℝ) ≤ (m_rk : ℝ) := log_le_self_of_pos hmrk_pos
    have hα_log : Real.log (1 / αB) ≤ Lval αB := log_inv_le_Lval hαB_pos
    have hcast2p : ((2 * p₁ : ℕ) : ℝ) = 2 * (p₁ : ℝ) := by push_cast; ring
    rw [hlog_exp, hcast2p] at hlog_rat
    nlinarith only [hlog_rat, h50, hrk_log, hmrk_log, hmrk_le, hα_log, hp1_r]

/-- Deduce density increment from Bohr almost-periodicity of `μ_{A₁} ◦ μ_{A₂}` on `S_supp`. -/
private lemma prop15_density_from_ap {M : ℕ} [NeZero M]
    (B B''' : BohrSet M) (A A₁ A₂ S_supp : Finset (ZMod M))
    (hA : A.Nonempty) (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (hS_iprod : (1 - 1 / 128 : ℝ) ≤ iprod (dconv (muSet A₁) (muSet A₂)) (indSet S_supp))
    (hS_val : ∀ x ∈ S_supp,
      (1 + 1 / 64 : ℝ) * ((M : ℝ) / (B.carrier.card : ℝ)) ≤ dconv (muSet A) (muSet A) x)
    (hB'''_ap : ∀ t ∈ B'''.carrier, ∀ z : ZMod M,
      |conv (muSet A₁) (conv (muSet (A₂.image (- ·))) (indSet (S_supp.image (- ·)))) (z + t) -
        conv (muSet A₁) (conv (muSet (A₂.image (- ·))) (indSet (S_supp.image (- ·)))) z| ≤
        1 / 256) :
    ∃ y : ZMod M, (1 + 1 / 512 : ℝ) * ((A.card : ℝ) / (B.carrier.card : ℝ)) ≤
      (((A.image (· - y)) ∩ B'''.carrier).card : ℝ) / (B'''.carrier.card : ℝ) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set R : ℝ := (M : ℝ) / (B.carrier.card : ℝ)
  have hR_pos : 0 < R := div_pos hM hBc
  have hB'''_symm : ∀ x, x ∈ B'''.carrier → -x ∈ B'''.carrier := fun x hx => B'''.neg_mem_ball hx
  set F : ZMod M → ℝ :=
    conv (muSet A₁) (conv (muSet (A₂.image (- ·))) (indSet (S_supp.image (- ·))))
  have ⟨hF0, hFavg⟩ := iprod_conv_muSet_dconv_eq_avg_ap B'''.carrier A₁ A₂ S_supp hB'''_symm
  have hdiff_ap : |iprod (conv (muSet B'''.carrier) (dconv (muSet A₁) (muSet A₂))) (indSet S_supp) -
      iprod (dconv (muSet A₁) (muSet A₂)) (indSet S_supp)| ≤ 1 / 256 := by
    rw [hFavg, ← hF0]
    have hsub : avg (fun s => muSet B'''.carrier s * F s) - F 0 =
        avg (fun s => muSet B'''.carrier s * (F s - F 0)) := by
      have h1 : F 0 = avg (fun s => muSet B'''.carrier s * F 0) := by
        have : (fun s => muSet B'''.carrier s * F 0) = fun s => F 0 * muSet B'''.carrier s := by
          ext s; ring
        rw [this, avg_mul_left, avg_muSet B'''.carrier_nonempty, mul_one]
      conv_lhs => rw [h1]
      rw [← avg_sub]; congr 1; ext s; ring
    rw [hsub]; unfold avg
    rw [abs_div, abs_of_pos hM, div_le_iff₀ hM]
    calc |∑ s : ZMod M, muSet B'''.carrier s * (F s - F 0)|
        ≤ ∑ s : ZMod M, |muSet B'''.carrier s * (F s - F 0)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : ZMod M, muSet B'''.carrier s * (1 / 256 : ℝ) := by
          apply Finset.sum_le_sum; intro s _
          rw [abs_mul, abs_of_nonneg (muSet_nonneg B'''.carrier s)]
          by_cases hs : s ∈ B'''.carrier
          · have hap := hB'''_ap s hs 0
            rw [zero_add] at hap
            exact mul_le_mul_of_nonneg_left hap (muSet_nonneg B'''.carrier s)
          · simp [muSet, hs]
      _ = (1 / 256 : ℝ) * (M : ℝ) := by
          have h1 : ∑ s : ZMod M, muSet B'''.carrier s * (1 / 256 : ℝ) =
              (1 / 256 : ℝ) * ∑ s : ZMod M, muSet B'''.carrier s := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
          have h2 : ∑ s : ZMod M, muSet B'''.carrier s = (M : ℝ) := by
            have := avg_muSet B'''.carrier_nonempty
            unfold avg at this; exact (div_eq_one_iff_eq (ne_of_gt hM)).mp this
          rw [h1, h2]
  have hS_conv_lb : (253 / 256 : ℝ) ≤
      iprod (conv (muSet B'''.carrier) (dconv (muSet A₁) (muSet A₂))) (indSet S_supp) := by
    rw [abs_le] at hdiff_ap; linarith only [hdiff_ap.1, hS_iprod]
  have hdconv_lb : (1 + 1 / 512 : ℝ) * R ≤
      iprod (conv (muSet B'''.carrier) (dconv (muSet A₁) (muSet A₂)))
        (dconv (muSet A) (muSet A)) := by
    have hpt : ∀ x : ZMod M,
        ((1 + 1 / 64 : ℝ) * R) * (conv (muSet B'''.carrier) (dconv (muSet A₁) (muSet A₂)) x *
          indSet S_supp x) ≤
        conv (muSet B'''.carrier) (dconv (muSet A₁) (muSet A₂)) x *
          dconv (muSet A) (muSet A) x := by
      intro x
      have hconv_nn : 0 ≤ conv (muSet B'''.carrier) (dconv (muSet A₁) (muSet A₂)) x :=
        conv_nonneg (muSet_nonneg _) (dconv_nonneg (muSet_nonneg _) (muSet_nonneg _)) x
      by_cases hx : x ∈ S_supp
      · have hval := hS_val x hx
        simp only [indSet, hx, ↓reduceIte, mul_one]
        nlinarith only [hconv_nn, hval]
      · simp only [indSet, hx, ↓reduceIte, mul_zero]
        exact mul_nonneg hconv_nn (dconv_nonneg (muSet_nonneg A) (muSet_nonneg A) x)
    have h1 := avg_mono hpt
    rw [avg_mul_left] at h1
    have h2 : (1 + 1 / 512 : ℝ) * R ≤ ((1 + 1 / 64 : ℝ) * R) * (253 / 256 : ℝ) := by
      nlinarith only [hR_pos]
    have h3 : ((1 + 1 / 64 : ℝ) * R) * (253 / 256 : ℝ) ≤
        ((1 + 1 / 64 : ℝ) * R) *
          iprod (conv (muSet B'''.carrier) (dconv (muSet A₁) (muSet A₂))) (indSet S_supp) :=
      mul_le_mul_of_nonneg_left hS_conv_lb (by positivity)
    exact le_trans h2 (le_trans h3 h1)
  have hex_y : ∃ y : ZMod M, (1 + 1 / 512 : ℝ) * R ≤ conv (muSet B'''.carrier) (muSet A) y := by
    rw [iprod_conv_dconv_adjoint] at hdconv_lb
    by_contra hall; push Not at hall
    set h_d : ZMod M → ℝ := dconv (muSet A₁) (muSet A₂)
    have hhd_nn : ∀ u, 0 ≤ h_d u := dconv_nonneg (muSet_nonneg A₁) (muSet_nonneg A₂)
    have hhd_avg : avg h_d = 1 := by rw [avg_dconv, avg_muSet hA₁, avg_muSet hA₂, mul_one]
    have hinner_lt : ∀ a : ZMod M,
        avg (fun u => h_d u * conv (muSet B'''.carrier) (muSet A) (a - u)) <
        (1 + 1 / 512 : ℝ) * R := by
      intro a
      have hpos_u : ∃ u : ZMod M, 0 < h_d u := by
        by_contra h0; push Not at h0
        have : h_d = fun _ => 0 := funext (fun u => le_antisymm (h0 u) (hhd_nn u))
        rw [this, avg_const] at hhd_avg; linarith
      rcases hpos_u with ⟨u₀, hu₀⟩
      have hsum := Finset.sum_lt_sum (s := Finset.univ)
        (fun u _ => mul_le_mul_of_nonneg_left (le_of_lt (hall (a - u))) (hhd_nn u))
        ⟨u₀, Finset.mem_univ u₀, mul_lt_mul_of_pos_left (hall (a - u₀)) hu₀⟩
      have havg_lt : avg (fun u => h_d u * conv (muSet B'''.carrier) (muSet A) (a - u)) <
          avg (fun u => h_d u * ((1 + 1 / 512 : ℝ) * R)) :=
        div_lt_div_of_pos_right hsum hM
      have hrhs : avg (fun u => h_d u * ((1 + 1 / 512 : ℝ) * R)) = (1 + 1 / 512 : ℝ) * R := by
        have : (fun u => h_d u * ((1 + 1 / 512 : ℝ) * R)) =
            fun u => ((1 + 1 / 512 : ℝ) * R) * h_d u := by ext u; ring
        rw [this, avg_mul_left, hhd_avg, mul_one]
      linarith
    rcases hA with ⟨a₀, ha₀⟩
    have ha₀_pos : 0 < muSet A a₀ := by simp [muSet, ha₀, div_pos hM hAc]
    have hsum2 := Finset.sum_lt_sum (s := Finset.univ)
      (fun a _ => mul_le_mul_of_nonneg_left (le_of_lt (hinner_lt a)) (muSet_nonneg A a))
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hinner_lt a₀) ha₀_pos⟩
    have havg2 : avg (fun a => muSet A a *
        avg (fun u => h_d u * conv (muSet B'''.carrier) (muSet A) (a - u))) <
        avg (fun a => muSet A a * ((1 + 1 / 512 : ℝ) * R)) :=
      div_lt_div_of_pos_right hsum2 hM
    have hrhs2 : avg (fun a => muSet A a * ((1 + 1 / 512 : ℝ) * R)) = (1 + 1 / 512 : ℝ) * R := by
      have : (fun a => muSet A a * ((1 + 1 / 512 : ℝ) * R)) =
          fun a => ((1 + 1 / 512 : ℝ) * R) * muSet A a := by ext a; ring
      rw [this, avg_mul_left, avg_muSet ⟨a₀, ha₀⟩, mul_one]
    linarith
  rcases hex_y with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  rw [conv_muSet_symm_eq_card B'''.carrier A B'''.carrier_nonempty hA hB'''_symm y] at hy
  have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg (le_of_lt hAc) (le_of_lt hM))
  have hlhs : (A.card : ℝ) / (M : ℝ) * ((1 + 1 / 512 : ℝ) * R) =
      (1 + 1 / 512 : ℝ) * ((A.card : ℝ) / (B.carrier.card : ℝ)) := by
    simp only [R]; field_simp
  have hrhs : (A.card : ℝ) / (M : ℝ) *
      ((M : ℝ) / (A.card : ℝ) * (((A.image (· - y)) ∩ B'''.carrier).card : ℝ) /
        (B'''.carrier.card : ℝ)) =
      (((A.image (· - y)) ∩ B'''.carrier).card : ℝ) / (B'''.carrier.card : ℝ) := by
    have hB'''c : (0 : ℝ) < B'''.carrier.card := by
      exact_mod_cast B'''.carrier_nonempty.card_pos
    field_simp
  linarith only [hmul, hlhs, hrhs]

/-- Proposition 15 of Bloom-Sisask (density increment from high `L^p` norm of `μ_A ◦ μ_A`). -/
private lemma prop15_density_increment {M : ℕ} [NeZero M] (hodd : Odd M)
    {B B' B'' : BohrSet M} (hB_reg : B.Regular) (hB'_reg : B'.Regular) (hB''_reg : B''.Regular)
    (hB''ρ : B''.ρ ≤ 2)
    (hB''_sub : B''.carrier ⊆ B'.ball (1 / (200 * (B'.rk : ℝ))))
    {A : Finset (ZMod M)} (hA : A.Nonempty) (hA_sub : A ⊆ B.carrier)
    {p : ℕ} (hp : 1 ≤ p)
    (hnorm : ((1 + 1 / 32 : ℝ) * ((M : ℝ) / (B.carrier.card : ℝ))) ^ p ≤
      iprod (conv (dconv (muSet B'.mulTwo.carrier) (muSet B'.mulTwo.carrier))
                  (dconv (muSet B''.mulTwo.carrier) (muSet B''.mulTwo.carrier)))
        (fun x => (dconv (muSet A) (muSet A) x) ^ p)) :
    let αB := (A.card : ℝ) / (B.carrier.card : ℝ)
    let p₁ := max p 600
    ∃ B''' : BohrSet M, ∃ y : ZMod M,
      B'''.Regular ∧ B'''.ρ ≤ B''.ρ ∧
      (B'''.rk : ℝ) ≤ (B''.rk : ℝ) + (10 ^ 14 : ℝ) * (p₁ : ℝ) ^ 5 * (Lval αB) ^ 5 ∧
      Real.log (2 / B'''.ρ) ≤ Real.log (2 / B''.ρ) + 50 + 3 * (B''.rk : ℝ) +
        (10 ^ 14 : ℝ) * (p₁ : ℝ) ^ 5 * (Lval αB) ^ 5 + 2 * (p₁ : ℝ) * Lval αB ∧
      (1 + 1 / 512 : ℝ) * αB ≤
        (((A.image (· - y)) ∩ B'''.carrier).card : ℝ) / (B'''.carrier.card : ℝ) := by
  intro αB p₁
  have _ := hB_reg
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hαB_pos : 0 < αB := div_pos hAc hBc
  have hαB_le1 : αB ≤ 1 := (div_le_one hBc).mpr (by exact_mod_cast Finset.card_le_card hA_sub)
  set R : ℝ := (M : ℝ) / (B.carrier.card : ℝ)
  have hR_pos : 0 < R := div_pos hM hBc
  set BU : BohrSet M := B'.mulTwo
  set BV : BohrSet M := B''.mulTwo
  have hBU_reg : BU.Regular := B'.regular_mulTwo hodd hB'_reg
  have hBV_reg : BV.Regular := B''.regular_mulTwo hodd hB''_reg
  have hBU_rk : BU.rk = B'.rk := B'.rk_mulTwo hodd
  have hBV_rk : BV.rk = B''.rk := B''.rk_mulTwo hodd
  have hBU_symm : ∀ x, x ∈ BU.carrier → -x ∈ BU.carrier := fun x hx => BU.neg_mem_ball hx
  have hBV_symm : ∀ x, x ∈ BV.carrier → -x ∈ BV.carrier := fun x hx => BV.neg_mem_ball hx
  -- Step 1: Average to a single translate `t` and apply Dependent Random Choice.
  obtain ⟨t, ht_norm⟩ := iprod_conv_dconv_self_exists_translate BU.carrier BV.carrier
    BU.carrier_nonempty BV.carrier_nonempty hBU_symm hBV_symm
    (fun x => (dconv (muSet A) (muSet A) x) ^ p) hnorm
  set Vt : Finset (ZMod M) := BV.carrier.image (· - t)
  have hVt_ne : Vt.Nonempty := BV.carrier_nonempty.image (· - t)
  have hVt_card : Vt.card = BV.carrier.card :=
    Finset.card_image_of_injective BV.carrier sub_left_injective
  obtain ⟨A₁, A₂, hA₁_sub, hA₂_sub, hA₁_ne, hA₂_ne, hS_iprod, hA₁_dens, hA₂_dens⟩ :=
    sifting_large_set BU.carrier Vt A BU.carrier_nonempty hVt_ne hA hp hR_pos ht_norm
  have hAR_eq : ((A.card : ℝ) / (M : ℝ)) * R = αB := by simp only [R, αB]; field_simp
  rw [hAR_eq] at hA₁_dens hA₂_dens
  set S : Finset (ZMod M) := Finset.univ.filter (fun x : ZMod M =>
    (1 + 1 / 64 : ℝ) * R ≤ dconv (muSet A) (muSet A) x)
  have hBV_sub_BU : BV.carrier ⊆ BU.ball (1 / (200 * (BU.rk : ℝ))) := by
    intro x hx
    rw [hBU_rk]
    change x ∈ B''.mulTwo.ball 1 at hx
    rw [B''.mem_mulTwo_ball_iff 1 x] at hx
    rw [B'.mem_mulTwo_ball_iff (1 / (200 * (B'.rk : ℝ))) x]
    exact hB''_sub hx
  set W : Finset (ZMod M) := (BU.ball (1 + 1 / (200 * (BU.rk : ℝ)))).image (· + t)
  set S_supp : Finset (ZMod M) := S ∩ W
  have hS_supp_eq : iprod (dconv (muSet A₁) (muSet A₂)) (indSet S_supp) =
      iprod (dconv (muSet A₁) (muSet A₂)) (indSet S) := by
    unfold iprod; congr 1; ext x
    by_cases hxW : x ∈ W
    · unfold indSet; by_cases hxS : x ∈ S <;> simp [S_supp, hxS, hxW]
    · have hzero : dconv (muSet A₁) (muSet A₂) x = 0 := by
        rw [dconv_eq_avg_sub]; unfold avg
        have hall0 : ∀ y : ZMod M, muSet A₁ y * muSet A₂ (y - x) = 0 := by
          intro y
          by_cases hy1 : y ∈ A₁
          · by_cases hy2 : y - x ∈ A₂
            · exfalso; apply hxW
              have hyU : y ∈ BU.carrier := hA₁_sub hy1
              have hyV : y - x ∈ Vt := hA₂_sub hy2
              rcases Finset.mem_image.mp hyV with ⟨v, hv, hveq⟩
              have hv_ball : v ∈ BU.ball (1 / (200 * (BU.rk : ℝ))) := hBV_sub_BU hv
              have hsub : y - v ∈ BU.ball (1 + 1 / (200 * (BU.rk : ℝ))) :=
                BU.sub_mem_ball hyU hv_ball
              exact Finset.mem_image.mpr ⟨y - v, hsub, by linear_combination -hveq⟩
            · simp [muSet, hy2]
          · simp [muSet, hy1]
        simp [hall0]
      rw [hzero, zero_mul, zero_mul]
  have hS_supp_iprod : (1 - 1 / 128 : ℝ) ≤ iprod (dconv (muSet A₁) (muSet A₂)) (indSet S_supp) := by
    rwa [hS_supp_eq]
  have hS_supp_ne : S_supp.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : iprod (dconv (muSet A₁) (muSet A₂)) (indSet S_supp) = 0 := by
      simp [iprod, avg, indSet, hemp]
    linarith
  have hBU_rk_pos : (0 : ℝ) < BU.rk := by exact_mod_cast BU.rk_pos
  have hS_supp_card : (S_supp.card : ℝ) ≤ 2 * (BU.carrier.card : ℝ) := by
    have h1 : S_supp.card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
    have h2 : W.card = (BU.ball (1 + 1 / (200 * (BU.rk : ℝ)))).card :=
      Finset.card_image_of_injective _ (add_left_injective t)
    have hreg := hBU_reg (1 / (200 * (BU.rk : ℝ))) (by
      rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
    rw [abs_of_pos (by positivity)] at hreg
    have hsimp : 100 * (BU.rk : ℝ) * (1 / (200 * (BU.rk : ℝ))) = 1 / 2 := by field_simp; ring
    rw [hsimp] at hreg
    have hcast : (S_supp.card : ℝ) ≤ ((BU.ball (1 + 1 / (200 * (BU.rk : ℝ)))).card : ℝ) := by
      exact_mod_cast h2 ▸ h1
    have hnn : (0 : ℝ) ≤ BU.carrier.card := Nat.cast_nonneg _
    linarith [hreg.2]
  -- Step 2: Regular dilate `B_ap` of `BV` and Bohr almost-periodicity (`ε = 1/256`).
  have hBV_rk_pos : (0 : ℝ) < BV.rk := by exact_mod_cast BV.rk_pos
  set r_ap : ℝ := 1 / (100 * (BV.rk : ℝ))
  have hr_ap_pos : 0 < r_ap := by positivity
  have hr_ap_le1 : r_ap ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ BV.rk := by exact_mod_cast BV.rk_pos
    linarith
  set B_tmp : BohrSet M := BV.dilate r_ap hr_ap_pos
  obtain ⟨κ_ap, hκ_ap_pos, hκ_ap_lo, hκ_ap_hi, hB_ap_reg⟩ := exists_regular_dilate B_tmp
  set B_ap : BohrSet M := B_tmp.dilate κ_ap hκ_ap_pos
  have hB_ap_ρ_le : B_ap.ρ ≤ BV.ρ := by
    change κ_ap * (r_ap * BV.ρ) ≤ BV.ρ
    have h1 : κ_ap * r_ap ≤ 1 := by nlinarith
    have h2 : 0 < BV.ρ := BV.hρ
    nlinarith
  have hB_ap_ρ_le2 : B_ap.ρ ≤ 2 := le_trans hB_ap_ρ_le hB''ρ
  have hB_ap_sub : B_ap.carrier ⊆ BV.ball r_ap := by
    intro x hx
    have h1 : x ∈ B_tmp.carrier := by
      rw [BohrSet.dilate_carrier] at hx; exact B_tmp.ball_mono hκ_ap_hi hx
    rwa [BohrSet.dilate_carrier] at h1
  set negA₂ : Finset (ZMod M) := A₂.image (- ·)
  set negS : Finset (ZMod M) := S_supp.image (- ·)
  have hnegA₂_ne : negA₂.Nonempty := hA₂_ne.image (- ·)
  have hnegS_ne : negS.Nonempty := hS_supp_ne.image (- ·)
  have hnegA₂_card : negA₂.card = A₂.card := Finset.card_image_of_injective A₂ neg_injective
  have hnegS_card : negS.card = S_supp.card := Finset.card_image_of_injective S_supp neg_injective
  set K : ℝ := 32 / αB ^ (2 * p₁)
  have hαp_pos : 0 < αB ^ (2 * p₁) := pow_pos hαB_pos _
  have hαp_le1 : αB ^ (2 * p₁) ≤ 1 := pow_le_one₀ (le_of_lt hαB_pos) hαB_le1
  have hK_ge1 : 1 ≤ K := by rw [le_div_iff₀ hαp_pos]; linarith
  have hdoubl : ((Finset.univ.filter (fun z : ZMod M =>
      ∃ a ∈ negA₂, ∃ s ∈ B_ap.carrier, a + s = z)).card : ℝ) ≤ K * (negA₂.card : ℝ) := by
    set SumSet := Finset.univ.filter (fun z : ZMod M =>
      ∃ a ∈ negA₂, ∃ s ∈ B_ap.carrier, a + s = z)
    have hsub : SumSet ⊆ (BV.ball (1 + r_ap)).image (· + t) := by
      intro z hz
      rcases (Finset.mem_filter.mp hz).2 with ⟨a, ha, s, hs, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨a₂, ha₂, rfl⟩
      rcases Finset.mem_image.mp (hA₂_sub ha₂) with ⟨v, hv, hveq⟩
      have hnv : -v ∈ BV.carrier := hBV_symm v hv
      have hs_ball : s ∈ BV.ball r_ap := hB_ap_sub hs
      have hadd : -v + s ∈ BV.ball (1 + r_ap) := BV.add_mem_ball hnv hs_ball
      exact Finset.mem_image.mpr ⟨-v + s, hadd, by linear_combination -hveq⟩
    have hcard_le : (SumSet.card : ℝ) ≤ ((BV.ball (1 + r_ap)).card : ℝ) := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (add_left_injective t)] at h1
      exact_mod_cast h1
    have hreg := hBV_reg r_ap (by rw [abs_of_pos hr_ap_pos])
    rw [abs_of_pos hr_ap_pos] at hreg
    have hsimp : 100 * (BV.rk : ℝ) * r_ap = 1 := by simp only [r_ap]; field_simp
    rw [hsimp] at hreg
    have hA₂_lb : (1 / 16 : ℝ) * αB ^ (2 * p₁) * (BV.carrier.card : ℝ) ≤ (negA₂.card : ℝ) := by
      rw [hnegA₂_card]; rw [hVt_card] at hA₂_dens
      have hBVc : (0 : ℝ) < BV.carrier.card := by exact_mod_cast BV.carrier_nonempty.card_pos
      exact (le_div_iff₀ hBVc).mp hA₂_dens
    have h2BV : 2 * (BV.carrier.card : ℝ) ≤ K * (negA₂.card : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hA₂_lb (show 0 ≤ K by positivity)
      have hcan : K * ((1 / 16 : ℝ) * αB ^ (2 * p₁) * (BV.carrier.card : ℝ)) =
          2 * (BV.carrier.card : ℝ) := by simp only [K]; field_simp; ring
      linarith only [hmul, hcan]
    linarith only [hcard_le, hreg.2, h2BV]
  obtain ⟨B''', hB'''_reg, hB'''_sub, hB'''_ρ_le, hB'''_Γ, hB'''_ρ_ge, hB'''_ap⟩ :=
    bohr_almost_periodicity hB_ap_reg hB_ap_ρ_le2 negA₂ A₁ negS B_ap.carrier
      hnegA₂_ne hA₁_ne hnegS_ne B_ap.carrier_nonempty (Finset.Subset.refl _)
      hK_ge1 hdoubl (ε := 1 / 256) (by norm_num) (by norm_num)
  -- Step 3: Extract rank/width bounds via `prop15_ap_param_bounds`.
  have hratio_le : (negS.card : ℝ) / (A₁.card : ℝ) ≤ K := by
    have hBUc : (0 : ℝ) < BU.carrier.card := by exact_mod_cast BU.carrier_nonempty.card_pos
    have hA₁c : (0 : ℝ) < A₁.card := by exact_mod_cast hA₁_ne.card_pos
    have hA₁_lb : (1 / 16 : ℝ) * αB ^ (2 * p₁) * (BU.carrier.card : ℝ) ≤ (A₁.card : ℝ) :=
      (le_div_iff₀ hBUc).mp hA₁_dens
    rw [div_le_iff₀ hA₁c, hnegS_card]
    have hmul := mul_le_mul_of_nonneg_left hA₁_lb (show 0 ≤ K by positivity)
    have hcan : K * ((1 / 16 : ℝ) * αB ^ (2 * p₁) * (BU.carrier.card : ℝ)) =
        2 * (BU.carrier.card : ℝ) := by simp only [K]; field_simp; ring
    linarith only [hS_supp_card, hmul, hcan]
  have hBap_rk : B_ap.rk = B''.rk := hBV_rk
  have hBap_ρ_ge : B''.ρ / (200 * (B''.rk : ℝ)) ≤ B_ap.ρ := by
    change B''.ρ / (200 * (B''.rk : ℝ)) ≤ κ_ap * (r_ap * B''.ρ)
    have hB''ρ_pos : 0 < B''.ρ := B''.hρ
    have h1 : (1 / 2 : ℝ) * r_ap = 1 / (200 * (B''.rk : ℝ)) := by simp only [r_ap, hBV_rk]; ring
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_ap_lo (le_of_lt hr_ap_pos))
      (le_of_lt hB''ρ_pos)
    rw [h1] at h2
    linarith only [h2, show 1 / (200 * (B''.rk : ℝ)) * B''.ρ = B''.ρ / (200 * (B''.rk : ℝ)) by ring]
  have hBapΓ_le : B_ap.Γ.card ≤ B''.rk := by
    change BV.Γ.card ≤ B''.rk; rw [← hBV_rk]; exact BV.card_le_rk
  have ⟨hB'''_rk_le, hB'''_log_le⟩ :=
    prop15_ap_param_bounds hαB_pos hαB_le1 (le_max_right p 600) B''.hρ B'''.hρ
      hA₁_ne.card_pos hnegS_ne.card_pos B_ap.carrier_nonempty.card_pos B''.rk_pos hBapΓ_le
      hratio_le hB'''_Γ (by
        rw [hBap_rk] at hB'''_ρ_ge
        refine le_trans ?_ hB'''_ρ_ge
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hBap_ρ_ge (by positivity))
  -- Step 4: Extract translate `y` via `prop15_density_from_ap`.
  have hS_val : ∀ x ∈ S_supp, (1 + 1 / 64 : ℝ) * R ≤ dconv (muSet A) (muSet A) x :=
    fun x hx => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
  obtain ⟨y, hy⟩ := prop15_density_from_ap B B''' A A₁ A₂ S_supp hA hA₁_ne hA₂_ne
    hS_supp_iprod hS_val hB'''_ap
  exact ⟨B''', y, hB'''_reg, le_trans hB'''_ρ_le hB_ap_ρ_le, hB'''_rk_le, hB'''_log_le, hy⟩

private lemma two_le_pow_4096 : (2 : ℝ) ≤ (1 + 1 / 4096 : ℝ) ^ 4096 := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 4096 by norm_num) 4096
  have hnum : (1 : ℝ) + (4096 : ℕ) * (1 / 4096) = 2 := by norm_num
  rwa [hnum] at h

private noncomputable def kmTmax (α₀ : ℝ) : ℕ :=
  8192 * (Nat.ceil (Real.log (2 / α₀)) + 1)

private noncomputable def kmCrk (α₀ : ℝ) (p : ℕ) : ℝ :=
  (10 ^ 14 : ℝ) * ((max p 600 : ℕ) : ℝ) ^ 5 * (2 * Lval α₀) ^ 5

private noncomputable def kmDmax (α₀ : ℝ) (p : ℕ) : ℝ :=
  1 + (kmTmax α₀ : ℝ) * kmCrk α₀ p

private noncomputable def kmClog (α₀ : ℝ) (p : ℕ) : ℝ :=
  120 + 8 * kmDmax α₀ p + kmCrk α₀ p + 6 * ((max p 600 : ℕ) : ℝ) * Lval α₀

/-- Theorem 14 of Bloom-Sisask (Kelley-Meka density-increment iteration on Bohr sets). -/
private lemma theorem14_kelley_meka_bohr {M : ℕ} [NeZero M] (hodd : Odd M)
    (A : Finset (ZMod M)) (hA : A.Nonempty) {p : ℕ} (hp : 1 ≤ p) :
    let α₀ := (A.card : ℝ) / (M : ℝ)
    ∃ B' B'' B''' B'''' : BohrSet M, ∃ x : ZMod M, ∃ A' : Finset (ZMod M),
      B'.Regular ∧ B''.Regular ∧ B'''.Regular ∧ B''''.Regular ∧
      B'.ρ ≤ 2 ∧ (B'.rk : ℝ) ≤ kmDmax α₀ p ∧
      Real.log (2 / B'.ρ) ≤ ((kmTmax α₀ : ℝ) + 1) * kmClog α₀ p ∧
      B''.rk = B'.rk ∧
      B''.carrier ⊆ B'.ball (α₀ / (100000 * (B'.rk : ℝ))) ∧
      B'''.carrier ⊆ B''.ball (1 / (800 * (B''.rk : ℝ))) ∧
      B''''.carrier ⊆ B'''.carrier ∧
      A' ⊆ (A.image (· - x)) ∩ B'.carrier ∧
      (1 / 2 : ℝ) * α₀ ≤ (A'.card : ℝ) / (B'.carrier.card : ℝ) ∧
      (1 / 2 : ℝ) * α₀ ≤ ((A' ∩ B''.carrier).card : ℝ) / (B''.carrier.card : ℝ) ∧
      iprod (conv (dconv (muSet B'''.mulTwo.carrier) (muSet B'''.mulTwo.carrier))
                  (dconv (muSet B''''.mulTwo.carrier) (muSet B''''.mulTwo.carrier)))
        (fun z => (dconv (muSet A') (muSet A') z) ^ p) <
        ((1 + 1 / 32 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ))) ^ p := by
  intro α₀
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hα₀_pos : 0 < α₀ := div_pos hAc hM
  have hα₀_le1 : α₀ ≤ 1 := by
    rw [div_le_one hM]
    have : A.card ≤ M := by
      calc A.card ≤ (Finset.univ : Finset (ZMod M)).card := Finset.card_le_univ A
        _ = M := ZMod.card M
    exact_mod_cast this
  have hL₀_ge2 : 2 ≤ Lval α₀ := Lval_ge_two hα₀_pos hα₀_le1
  have hp1_ge600 : (600 : ℝ) ≤ ((max p 600 : ℕ) : ℝ) := by exact_mod_cast le_max_right p 600
  have hC_rk_pos : 0 < kmCrk α₀ p := by unfold kmCrk; positivity
  have hD_max_ge1 : 1 ≤ kmDmax α₀ p := by
    unfold kmDmax
    have : 0 ≤ (kmTmax α₀ : ℝ) * kmCrk α₀ p := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hC_rk_pos)
    linarith only [this]
  have hL_pL : Lval α₀ ≤ ((max p 600 : ℕ) : ℝ) * Lval α₀ := by
    nlinarith only [hp1_ge600, hL₀_ge2]
  have hC_log_def : kmClog α₀ p =
      120 + 8 * kmDmax α₀ p + kmCrk α₀ p + 6 * ((max p 600 : ℕ) : ℝ) * Lval α₀ := rfl
  have hC_log_nn : 0 ≤ kmClog α₀ p := by
    linarith only [hC_log_def, hD_max_ge1, hC_rk_pos, hL_pL, hL₀_ge2]
  let ValidState : ℕ → Prop := fun t =>
    ∃ (B : BohrSet M) (x : ZMod M) (At : Finset (ZMod M)),
      B.Regular ∧ B.ρ ≤ 2 ∧ At ⊆ (A.image (· - x)) ∩ B.carrier ∧ At.Nonempty ∧
      (1 + 1 / 4096 : ℝ) ^ t * α₀ ≤ (At.card : ℝ) / (B.carrier.card : ℝ) ∧
      (B.rk : ℝ) ≤ 1 + (t : ℝ) * kmCrk α₀ p ∧
      Real.log (2 / B.ρ) ≤ (t : ℝ) * kmClog α₀ p
  have hvalid0 : ValidState 0 := by
    let B₀ : BohrSet M := ⟨∅, 2, by norm_num⟩
    have hB₀_univ : ∀ t : ℝ, B₀.ball t = Finset.univ := by
      intro t; ext z; simp [BohrSet.ball, B₀]
    have hB₀_reg : B₀.Regular := by
      intro κ hκ
      rw [hB₀_univ, show B₀.carrier = Finset.univ from hB₀_univ 1]
      have hnn : (0 : ℝ) ≤ (Finset.univ : Finset (ZMod M)).card := Nat.cast_nonneg _
      have h1 : 0 ≤ 100 * (B₀.rk : ℝ) * |κ| := by positivity
      constructor <;> nlinarith only [hnn, h1]
    refine ⟨B₀, 0, A, hB₀_reg, le_rfl, ?_, hA, ?_, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_inter, show B₀.carrier = Finset.univ from hB₀_univ 1]
      exact ⟨Finset.mem_image.mpr ⟨a, ha, sub_zero a⟩, Finset.mem_univ a⟩
    · rw [pow_zero, one_mul, show B₀.carrier = Finset.univ from hB₀_univ 1,
        Finset.card_univ, ZMod.card]
    · simp [B₀, BohrSet.rk]
    · simp [B₀]
  have hnot_Tmax : ¬ ValidState (kmTmax α₀) := by
    rintro ⟨B, x, At, _, _, hAt_sub, _, hdens, _, _⟩
    have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
    have hle1 : (At.card : ℝ) / (B.carrier.card : ℝ) ≤ 1 := by
      rw [div_le_one hBc]
      exact_mod_cast Finset.card_le_card (Finset.Subset.trans hAt_sub Finset.inter_subset_right)
    have hpow : (2 / α₀) ≤ (1 + 1 / 4096 : ℝ) ^ (kmTmax α₀) := by
      set c : ℕ := Nat.ceil (Real.log (2 / α₀)) + 1
      have hlog : Real.log (2 / α₀) ≤ (c : ℝ) := by
        have h1 := Nat.le_ceil (Real.log (2 / α₀))
        push_cast [c]; linarith only [h1]
      have hexp : 2 / α₀ ≤ Real.exp (c : ℝ) :=
        (Real.log_le_iff_le_exp (div_pos (by norm_num) hα₀_pos)).mp hlog
      have h4pow : Real.exp (c : ℝ) ≤ (4 : ℝ) ^ c := by
        rw [show Real.exp (c : ℝ) = (Real.exp 1) ^ c by rw [← Real.exp_nat_mul]; simp]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (by linarith only [Real.exp_one_lt_d9]) c
      have hT : kmTmax α₀ = 4096 * (2 * c) := by unfold kmTmax; simp only [c]; ring
      rw [hT, pow_mul]
      calc 2 / α₀ ≤ (4 : ℝ) ^ c := le_trans hexp h4pow
        _ = (2 : ℝ) ^ (2 * c) := by rw [pow_mul]; norm_num
        _ ≤ ((1 + 1 / 4096 : ℝ) ^ 4096) ^ (2 * c) :=
            pow_le_pow_left₀ (by norm_num) two_le_pow_4096 _
    have hprod : 2 ≤ (1 + 1 / 4096 : ℝ) ^ (kmTmax α₀) * α₀ := by
      have h1 := mul_le_mul_of_nonneg_right hpow (le_of_lt hα₀_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hα₀_pos)] at h1; exact h1
    linarith only [hprod, hdens, hle1]
  have hex_max : ∃ t : ℕ, ValidState t ∧ t ≤ kmTmax α₀ ∧ ¬ ValidState (t + 1) := by
    classical
    let S_valid : Finset ℕ := (Finset.range (kmTmax α₀ + 1)).filter ValidState
    have h0_mem : 0 ∈ S_valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), hvalid0⟩
    refine ⟨S_valid.max' ⟨0, h0_mem⟩, ?_, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.max'_mem S_valid ⟨0, h0_mem⟩)).2
    · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp
        (Finset.mem_filter.mp (Finset.max'_mem S_valid ⟨0, h0_mem⟩)).1)
    · intro hv
      have ht_mem := Finset.max'_mem S_valid ⟨0, h0_mem⟩
      have ht_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1)
      have ht_lt : S_valid.max' ⟨0, h0_mem⟩ < kmTmax α₀ :=
        lt_of_le_of_ne ht_le (fun h => hnot_Tmax (h ▸ (Finset.mem_filter.mp ht_mem).2))
      have hmem : S_valid.max' ⟨0, h0_mem⟩ + 1 ∈ S_valid :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ ht_lt), hv⟩
      have hle := Finset.le_max' S_valid _ hmem
      omega
  rcases hex_max with ⟨t, ht_valid, ht_le, hnext_invalid⟩
  rcases ht_valid with ⟨Bt, xt, At, hBt_reg, hBt_ρ2, hAt_sub, hAt_ne, hAt_dens, hBt_rk, hBt_log⟩
  have hBt_rk_le_D : (Bt.rk : ℝ) ≤ kmDmax α₀ p := by
    have ht_cast : (t : ℝ) ≤ (kmTmax α₀ : ℝ) := Nat.cast_le.mpr ht_le
    have h1 := mul_le_mul_of_nonneg_right ht_cast (le_of_lt hC_rk_pos)
    have hDdef : kmDmax α₀ p = 1 + (kmTmax α₀ : ℝ) * kmCrk α₀ p := rfl
    linarith only [hBt_rk, h1, hDdef]
  have hBt_rk_pos : (0 : ℝ) < Bt.rk := by exact_mod_cast Bt.rk_pos
  have hBt_ρ_pos : 0 < Bt.ρ := Bt.hρ
  set αt : ℝ := (At.card : ℝ) / (Bt.carrier.card : ℝ)
  have hαt_ge : α₀ ≤ αt := by
    have h1 : 1 ≤ (1 + 1 / 4096 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    nlinarith only [hAt_dens, h1, hα₀_pos]
  -- Helper: dilate a regular Bohr set by `r ∈ (0, 1]` and find a regular dilate in `[1/2, 1]`.
  have hreg_step : ∀ (Bcur : BohrSet M) (r : ℝ), 0 < r → r ≤ 1 →
      ∃ Bnext : BohrSet M, Bnext.Regular ∧ Bnext.rk = Bcur.rk ∧ Bnext.ρ ≤ Bcur.ρ ∧
        Bnext.carrier ⊆ Bcur.ball r ∧ (1 / 2 : ℝ) * r * Bcur.ρ ≤ Bnext.ρ := by
    intro Bcur r hr_pos hr_le
    obtain ⟨κ, hκ_pos, hκ_lo, hκ_hi, hreg⟩ := exists_regular_dilate (Bcur.dilate r hr_pos)
    set Bnext : BohrSet M := (Bcur.dilate r hr_pos).dilate κ hκ_pos
    have hρ_pos : 0 < Bcur.ρ := Bcur.hρ
    refine ⟨Bnext, hreg, rfl, ?_, ?_, ?_⟩
    · change κ * (r * Bcur.ρ) ≤ Bcur.ρ
      have h1 : κ * r ≤ 1 := by nlinarith only [hκ_pos, hκ_hi, hr_pos, hr_le]
      nlinarith only [h1, hρ_pos]
    · intro z hz
      have h1 : z ∈ (Bcur.dilate r hr_pos).carrier := by
        rw [BohrSet.dilate_carrier] at hz
        exact (Bcur.dilate r hr_pos).ball_mono hκ_hi hz
      rwa [BohrSet.dilate_carrier] at h1
    · change (1 / 2 : ℝ) * r * Bcur.ρ ≤ κ * (r * Bcur.ρ)
      have h1 := mul_le_mul_of_nonneg_right hκ_lo (le_of_lt hr_pos)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hρ_pos)
      linarith only [h2]
  -- Construct `B'`, `B''`, `B'''`, `B''''`.
  set r₁ : ℝ := α₀ / (4000000 * (Bt.rk : ℝ))
  have hr₁_pos : 0 < r₁ := div_pos hα₀_pos (mul_pos (by norm_num) hBt_rk_pos)
  have hr₁_le1 : r₁ ≤ 1 := by
    rw [div_le_one (mul_pos (by norm_num) hBt_rk_pos)]
    have h1 : (1 : ℝ) ≤ Bt.rk := by exact_mod_cast Bt.rk_pos
    linarith only [h1, hα₀_le1]
  obtain ⟨B', hB'_reg, hB'_rk, hB'_ρ_le, hB'_sub, hB'_ρ_ge⟩ := hreg_step Bt r₁ hr₁_pos hr₁_le1
  have hB'_rk_pos : (0 : ℝ) < B'.rk := by exact_mod_cast B'.rk_pos
  set r₂ : ℝ := α₀ / (100000 * (B'.rk : ℝ))
  have hr₂_pos : 0 < r₂ := div_pos hα₀_pos (mul_pos (by norm_num) hB'_rk_pos)
  have hr₂_le1 : r₂ ≤ 1 := by
    rw [div_le_one (mul_pos (by norm_num) hB'_rk_pos)]
    have h1 : (1 : ℝ) ≤ B'.rk := by exact_mod_cast B'.rk_pos
    linarith only [h1, hα₀_le1]
  obtain ⟨B'', hB''_reg, hB''_rk, hB''_ρ_le, hB''_sub, hB''_ρ_ge⟩ := hreg_step B' r₂ hr₂_pos hr₂_le1
  have hB''_rk_pos : (0 : ℝ) < B''.rk := by exact_mod_cast B''.rk_pos
  set r₃ : ℝ := 1 / (800 * (B''.rk : ℝ))
  have hr₃_pos : 0 < r₃ := div_pos (by norm_num) (mul_pos (by norm_num) hB''_rk_pos)
  have hr₃_le1 : r₃ ≤ 1 := by
    rw [div_le_one (mul_pos (by norm_num) hB''_rk_pos)]
    have h1 : (1 : ℝ) ≤ B''.rk := by exact_mod_cast B''.rk_pos
    linarith only [h1]
  obtain ⟨B''', hB'''_reg, hB'''_rk, hB'''_ρ_le, hB'''_sub, hB'''_ρ_ge⟩ :=
    hreg_step B'' r₃ hr₃_pos hr₃_le1
  have hB'''_rk_pos : (0 : ℝ) < B'''.rk := by exact_mod_cast B'''.rk_pos
  set r₄ : ℝ := 1 / (200 * (B'''.rk : ℝ))
  have hr₄_pos : 0 < r₄ := div_pos (by norm_num) (mul_pos (by norm_num) hB'''_rk_pos)
  have hr₄_le1 : r₄ ≤ 1 := by
    rw [div_le_one (mul_pos (by norm_num) hB'''_rk_pos)]
    have h1 : (1 : ℝ) ≤ B'''.rk := by exact_mod_cast B'''.rk_pos
    linarith only [h1]
  obtain ⟨B'''', hB''''_reg, hB''''_rk, hB''''_ρ_le, hB''''_sub, hB''''_ρ_ge⟩ :=
    hreg_step B''' r₄ hr₄_pos hr₄_le1
  have hlog_step : ∀ (B1 B2 : BohrSet M) (r : ℝ), 0 < r → (1 / 2 : ℝ) * r * B1.ρ ≤ B2.ρ →
      Real.log (2 / B2.ρ) ≤ Real.log (2 / B1.ρ) + Real.log (2 / r) := by
    intro B1 B2 r hr hρ
    have h1 : 0 < B1.ρ := B1.hρ
    have h2 : 0 < B2.ρ := B2.hρ
    have hle : 2 / B2.ρ ≤ (2 / B1.ρ) * (2 / r) := by
      rw [div_le_iff₀ h2]
      have hmul := mul_le_mul_of_nonneg_left hρ
        (mul_nonneg (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (le_of_lt h1))
          (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (le_of_lt hr)))
      have hcan : (2 / B1.ρ) * (2 / r) * ((1 / 2 : ℝ) * r * B1.ρ) = 2 := by field_simp
      linarith only [hmul, hcan]
    calc Real.log (2 / B2.ρ) ≤ Real.log ((2 / B1.ρ) * (2 / r)) :=
          Real.log_le_log (div_pos (by norm_num) h2) hle
      _ = Real.log (2 / B1.ρ) + Real.log (2 / r) :=
          Real.log_mul (ne_of_gt (div_pos (by norm_num) h1)) (ne_of_gt (div_pos (by norm_num) hr))
  have hlog_r1 : Real.log (2 / r₁) ≤ 23 + kmDmax α₀ p + Lval α₀ := by
    have heq : 2 / r₁ = 8000000 * (Bt.rk : ℝ) * (1 / α₀) := by simp only [r₁]; field_simp; ring
    rw [heq, Real.log_mul (ne_of_gt (mul_pos (by norm_num) hBt_rk_pos))
        (ne_of_gt (div_pos (by norm_num) hα₀_pos)),
        Real.log_mul (by norm_num) (ne_of_gt hBt_rk_pos)]
    have h1 : Real.log 8000000 ≤ 23 :=
      log_const_le_of_le_two_pow (by norm_num) (by norm_num : (8000000 : ℝ) ≤ 2 ^ 23)
    have h2 : Real.log (Bt.rk : ℝ) ≤ kmDmax α₀ p :=
      le_trans (log_le_self_of_pos hBt_rk_pos) hBt_rk_le_D
    have h3 : Real.log (1 / α₀) ≤ Lval α₀ := log_inv_le_Lval hα₀_pos
    linarith only [h1, h2, h3]
  have hlog_r2 : Real.log (2 / r₂) ≤ 18 + kmDmax α₀ p + Lval α₀ := by
    have heq : 2 / r₂ = 200000 * (Bt.rk : ℝ) * (1 / α₀) := by
      simp only [r₂, hB'_rk]; field_simp; ring
    rw [heq, Real.log_mul (ne_of_gt (mul_pos (by norm_num) hBt_rk_pos))
        (ne_of_gt (div_pos (by norm_num) hα₀_pos)),
        Real.log_mul (by norm_num) (ne_of_gt hBt_rk_pos)]
    have h1 : Real.log 200000 ≤ 18 :=
      log_const_le_of_le_two_pow (by norm_num) (by norm_num : (200000 : ℝ) ≤ 2 ^ 18)
    have h2 : Real.log (Bt.rk : ℝ) ≤ kmDmax α₀ p :=
      le_trans (log_le_self_of_pos hBt_rk_pos) hBt_rk_le_D
    have h3 : Real.log (1 / α₀) ≤ Lval α₀ := log_inv_le_Lval hα₀_pos
    linarith only [h1, h2, h3]
  have hlog_r3 : Real.log (2 / r₃) ≤ 11 + kmDmax α₀ p := by
    have heq : 2 / r₃ = 1600 * (Bt.rk : ℝ) := by simp only [r₃, hB''_rk, hB'_rk]; field_simp; ring
    rw [heq, Real.log_mul (by norm_num) (ne_of_gt hBt_rk_pos)]
    have h1 : Real.log 1600 ≤ 11 :=
      log_const_le_of_le_two_pow (by norm_num) (by norm_num : (1600 : ℝ) ≤ 2 ^ 11)
    have h2 : Real.log (Bt.rk : ℝ) ≤ kmDmax α₀ p :=
      le_trans (log_le_self_of_pos hBt_rk_pos) hBt_rk_le_D
    linarith only [h1, h2]
  have hlog_r4 : Real.log (2 / r₄) ≤ 9 + kmDmax α₀ p := by
    have heq : 2 / r₄ = 400 * (Bt.rk : ℝ) := by
      simp only [r₄, hB'''_rk, hB''_rk, hB'_rk]; field_simp; ring
    rw [heq, Real.log_mul (by norm_num) (ne_of_gt hBt_rk_pos)]
    have h1 : Real.log 400 ≤ 9 :=
      log_const_le_of_le_two_pow (by norm_num) (by norm_num : (400 : ℝ) ≤ 2 ^ 9)
    have h2 : Real.log (Bt.rk : ℝ) ≤ kmDmax α₀ p :=
      le_trans (log_le_self_of_pos hBt_rk_pos) hBt_rk_le_D
    linarith only [h1, h2]
  have hB'_log : Real.log (2 / B'.ρ) ≤ (t : ℝ) * kmClog α₀ p + (23 + kmDmax α₀ p + Lval α₀) :=
    le_trans (hlog_step Bt B' r₁ hr₁_pos hB'_ρ_ge) (by linarith only [hBt_log, hlog_r1])
  have hB''_log : Real.log (2 / B''.ρ) ≤
      (t : ℝ) * kmClog α₀ p + (41 + 2 * kmDmax α₀ p + 2 * Lval α₀) :=
    le_trans (hlog_step B' B'' r₂ hr₂_pos hB''_ρ_ge) (by linarith only [hB'_log, hlog_r2])
  have hB'''_log : Real.log (2 / B'''.ρ) ≤
      (t : ℝ) * kmClog α₀ p + (52 + 3 * kmDmax α₀ p + 2 * Lval α₀) :=
    le_trans (hlog_step B'' B''' r₃ hr₃_pos hB'''_ρ_ge) (by linarith only [hB''_log, hlog_r3])
  have hB''''_log : Real.log (2 / B''''.ρ) ≤
      (t : ℝ) * kmClog α₀ p + (61 + 4 * kmDmax α₀ p + 2 * Lval α₀) :=
    le_trans (hlog_step B''' B'''' r₄ hr₄_pos hB''''_ρ_ge) (by linarith only [hB'''_log, hlog_r4])
  -- Apply Bourgain narrowing (`ε = 1/2048`) to `At ⊆ Bt` and `B', B'' ⊆ Bt.ball r₁`.
  have hB''_sub_Bt : B''.carrier ⊆ Bt.ball r₁ :=
    Finset.Subset.trans (Finset.Subset.trans hB''_sub (B'.ball_mono hr₂_le1)) hB'_sub
  have hr₁_nar : r₁ ≤ (1 / 2048 : ℝ) * αt / (1600 * (Bt.rk : ℝ)) := by
    simp only [r₁]
    have h1 : α₀ / (4000000 * (Bt.rk : ℝ)) ≤ αt / (4000000 * (Bt.rk : ℝ)) :=
      div_le_div_of_nonneg_right hαt_ge (le_of_lt (mul_pos (by norm_num) hBt_rk_pos))
    have h2 : αt / (4000000 * (Bt.rk : ℝ)) ≤ (1 / 2048 : ℝ) * αt / (1600 * (Bt.rk : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hBt_rk_pos) (mul_pos (by norm_num) hBt_rk_pos)]
      have hαt_nn : 0 ≤ αt := le_trans (le_of_lt hα₀_pos) hαt_ge
      nlinarith only [hαt_nn, hBt_rk_pos]
    exact le_trans h1 h2
  have hAt_Bt : At ⊆ Bt.carrier := Finset.Subset.trans hAt_sub Finset.inter_subset_right
  have hnar := bourgain_narrowing hBt_reg hAt_Bt B'.carrier_nonempty B''.carrier_nonempty
    (fun z hz => B'.neg_mem_ball hz) (fun z hz => B''.neg_mem_ball hz)
    (ε := 1 / 2048) (by norm_num) hr₁_pos hr₁_nar hB'_sub hB''_sub_Bt
  -- Helper: any density `(1 + 1/4096) * αt` on a regular Bohr set contradicts maximality of `t`.
  have hcontra : ∀ (Bnew : BohrSet M) (y : ZMod M),
      Bnew.Regular → Bnew.ρ ≤ 2 →
      (Bnew.rk : ℝ) ≤ 1 + ((t + 1 : ℕ) : ℝ) * kmCrk α₀ p →
      Real.log (2 / Bnew.ρ) ≤ ((t + 1 : ℕ) : ℝ) * kmClog α₀ p →
      (1 + 1 / 4096 : ℝ) * αt ≤
        (((At.image (· - y)) ∩ Bnew.carrier).card : ℝ) / (Bnew.carrier.card : ℝ) →
      False := by
    intro Bnew y hreg hρ2 hrk hlog hdens
    apply hnext_invalid
    set Anew : Finset (ZMod M) := (At.image (· - y)) ∩ Bnew.carrier
    have hAnew_sub : Anew ⊆ (A.image (· - (xt + y))) ∩ Bnew.carrier := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
      rcases Finset.mem_image.mp hw1 with ⟨a_t, ha_t, rfl⟩
      have ha_t' := (Finset.mem_inter.mp (hAt_sub ha_t)).1
      rcases Finset.mem_image.mp ha_t' with ⟨a, ha, rfl⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, by ring⟩, hw2⟩
    have hdens_t1 : (1 + 1 / 4096 : ℝ) ^ (t + 1) * α₀ ≤
        (Anew.card : ℝ) / (Bnew.carrier.card : ℝ) := by
      rw [pow_succ']
      have hmul := mul_le_mul_of_nonneg_left hAt_dens (show (0 : ℝ) ≤ 1 + 1 / 4096 by norm_num)
      linarith only [hmul, hdens]
    have hAnew_ne : Anew.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have h0 : (Anew.card : ℝ) / (Bnew.carrier.card : ℝ) = 0 := by simp [hemp]
      have hpos : 0 < (1 + 1 / 4096 : ℝ) ^ (t + 1) * α₀ :=
        mul_pos (pow_pos (by norm_num) (t + 1)) hα₀_pos
      linarith only [hdens_t1, h0, hpos]
    exact ⟨Bnew, xt + y, Anew, hreg, hρ2, hAnew_sub, hAnew_ne, hdens_t1, hrk, hlog⟩
  rcases hnar with ⟨y, hy1, hy2⟩ | ⟨y, hy⟩ | ⟨y, hy⟩
  · -- Case 1: Both `B'` and `B''` have density `≥ (1 - 1/2048) * αt`.
    set A' : Finset (ZMod M) := (At.image (· - y)) ∩ B'.carrier
    have hA'_sub_A : A' ⊆ (A.image (· - (xt + y))) ∩ B'.carrier := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
      rcases Finset.mem_image.mp hw1 with ⟨a_t, ha_t, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp (hAt_sub ha_t)).1 with ⟨a, ha, rfl⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a, ha, by ring⟩, hw2⟩
    have hA'_dens_lb : (1 - 1 / 2048 : ℝ) * αt ≤ (A'.card : ℝ) / (B'.carrier.card : ℝ) := hy1
    have hA'_dens_half : (1 / 2 : ℝ) * α₀ ≤ (A'.card : ℝ) / (B'.carrier.card : ℝ) := by
      nlinarith only [hA'_dens_lb, hαt_ge, hα₀_pos]
    have hA'_ne : A'.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have h0 : (A'.card : ℝ) / (B'.carrier.card : ℝ) = 0 := by simp [hemp]
      linarith only [hA'_dens_half, h0, hα₀_pos]
    have hA''_eq : A' ∩ B''.carrier = (At.image (· - y)) ∩ B''.carrier := by
      ext z; simp only [A', Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, B'.ball_mono hr₂_le1 (hB''_sub h2)⟩, h2⟩
    have hA''_dens_half :
        (1 / 2 : ℝ) * α₀ ≤ ((A' ∩ B''.carrier).card : ℝ) / (B''.carrier.card : ℝ) := by
      rw [hA''_eq]; nlinarith only [hy2, hαt_ge, hα₀_pos]
    have hB'_log_fin : Real.log (2 / B'.ρ) ≤ ((kmTmax α₀ : ℝ) + 1) * kmClog α₀ p := by
      have ht_cast : (t : ℝ) ≤ (kmTmax α₀ : ℝ) := Nat.cast_le.mpr ht_le
      have h1 := mul_le_mul_of_nonneg_right ht_cast hC_log_nn
      have h2 : 23 + kmDmax α₀ p + Lval α₀ ≤ kmClog α₀ p := by
        linarith only [hC_log_def, hD_max_ge1, hC_rk_pos, hL_pL, hL₀_ge2]
      linarith only [hB'_log, h1, h2]
    refine ⟨B', B'', B''', B'''', xt + y, A', hB'_reg, hB''_reg, hB'''_reg, hB''''_reg,
      le_trans hB'_ρ_le hBt_ρ2, by rwa [hB'_rk], hB'_log_fin, hB''_rk, hB''_sub, hB'''_sub,
      Finset.Subset.trans hB''''_sub (B'''.ball_mono hr₄_le1), hA'_sub_A,
      hA'_dens_half, hA''_dens_half, ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨Bnew, z, hBnew_reg, hBnew_ρ_le, hBnew_rk, hBnew_log, hBnew_dens⟩ :=
      prop15_density_increment hodd hB'_reg hB'''_reg hB''''_reg
        (le_trans hB''''_ρ_le (le_trans hB'''_ρ_le (le_trans hB''_ρ_le (le_trans hB'_ρ_le hBt_ρ2))))
        hB''''_sub hA'_ne Finset.inter_subset_right hp hge
    set α' : ℝ := (A'.card : ℝ) / (B'.carrier.card : ℝ)
    have hLα'_le : Lval α' ≤ 2 * Lval α₀ := by
      have h1 : α₀ / 2 ≤ α' := by linarith only [hA'_dens_half]
      exact le_trans (Lval_anti (div_pos hα₀_pos (by norm_num)) h1) (Lval_half_le hα₀_pos hα₀_le1)
    have hLα'_ge2 : 2 ≤ Lval α' := by
      have hBc' : (0 : ℝ) < B'.carrier.card := by exact_mod_cast B'.carrier_nonempty.card_pos
      have hα'_le1 : α' ≤ 1 :=
        (div_le_one hBc').mpr (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
      exact Lval_ge_two (by linarith only [hA'_dens_half, hα₀_pos]) hα'_le1
    have hL5 : (Lval α') ^ 5 ≤ (2 * Lval α₀) ^ 5 :=
      pow_le_pow_left₀ (by linarith only [hLα'_ge2]) hLα'_le 5
    have hCrk_bound : (10 ^ 14 : ℝ) * ((max p 600 : ℕ) : ℝ) ^ 5 * (Lval α') ^ 5 ≤ kmCrk α₀ p :=
      mul_le_mul_of_nonneg_left hL5 (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 5))
    have hB''''_rk_eq : B''''.rk = Bt.rk := by rw [hB''''_rk, hB'''_rk, hB''_rk, hB'_rk]
    have hBnew_rk_t1 : (Bnew.rk : ℝ) ≤ 1 + ((t + 1 : ℕ) : ℝ) * kmCrk α₀ p := by
      rw [hB''''_rk_eq] at hBnew_rk
      push_cast; linarith only [hBnew_rk, hBt_rk, hCrk_bound]
    have hBnew_log_t1 : Real.log (2 / Bnew.ρ) ≤ ((t + 1 : ℕ) : ℝ) * kmClog α₀ p := by
      rw [hB''''_rk_eq] at hBnew_log
      have h2pL : 2 * ((max p 600 : ℕ) : ℝ) * Lval α' ≤ 4 * ((max p 600 : ℕ) : ℝ) * Lval α₀ := by
        nlinarith only [hLα'_le, hp1_ge600]
      have hstep_sum : (61 + 4 * kmDmax α₀ p + 2 * Lval α₀) + 50 + 3 * (Bt.rk : ℝ) +
          (10 ^ 14 : ℝ) * ((max p 600 : ℕ) : ℝ) ^ 5 * (Lval α') ^ 5 +
          2 * ((max p 600 : ℕ) : ℝ) * Lval α' ≤ kmClog α₀ p := by
        have h2L : 2 * Lval α₀ ≤ 2 * ((max p 600 : ℕ) : ℝ) * Lval α₀ := by
          nlinarith only [hp1_ge600, hL₀_ge2]
        linarith only [hC_log_def, hBt_rk_le_D, hCrk_bound, h2pL, h2L, hD_max_ge1]
      push_cast; linarith only [hBnew_log, hB''''_log, hstep_sum]
    have hA'_to_At : (((A'.image (· - z)) ∩ Bnew.carrier).card : ℝ) ≤
        (((At.image (· - (y + z))) ∩ Bnew.carrier).card : ℝ) := by
      apply Nat.cast_le.mpr; apply Finset.card_le_card
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
      rcases Finset.mem_image.mp hw1 with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp ha').1 with ⟨a_t, ha_t, rfl⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a_t, ha_t, by ring⟩, hw2⟩
    have hBnewc : (0 : ℝ) < Bnew.carrier.card := by exact_mod_cast Bnew.carrier_nonempty.card_pos
    have hdens_At : (1 + 1 / 4096 : ℝ) * αt ≤
        (((At.image (· - (y + z))) ∩ Bnew.carrier).card : ℝ) / (Bnew.carrier.card : ℝ) := by
      have h1 : (1 + 1 / 4096 : ℝ) * αt ≤ (1 + 1 / 512 : ℝ) * α' := by
        nlinarith only [hA'_dens_lb, hαt_ge, hα₀_pos]
      have h2 := div_le_div_of_nonneg_right hA'_to_At (le_of_lt hBnewc)
      exact le_trans h1 (le_trans hBnew_dens h2)
    exact absurd (hcontra Bnew (y + z) hBnew_reg
      (le_trans hBnew_ρ_le (le_trans hB''''_ρ_le (le_trans hB'''_ρ_le
        (le_trans hB''_ρ_le (le_trans hB'_ρ_le hBt_ρ2)))))
      hBnew_rk_t1 hBnew_log_t1 hdens_At) id
  · -- Case 2: Narrowing density increment on `B'`.
    have hdens : (1 + 1 / 4096 : ℝ) * αt ≤
        (((At.image (· - y)) ∩ B'.carrier).card : ℝ) / (B'.carrier.card : ℝ) := by
      have heq : (1 + (1 / 2048 : ℝ) / 2) = 1 + 1 / 4096 := by norm_num
      rwa [heq] at hy
    have hrk : (B'.rk : ℝ) ≤ 1 + ((t + 1 : ℕ) : ℝ) * kmCrk α₀ p := by
      rw [hB'_rk]; push_cast; linarith only [hBt_rk, hC_rk_pos]
    have hlog : Real.log (2 / B'.ρ) ≤ ((t + 1 : ℕ) : ℝ) * kmClog α₀ p := by
      have h2 : 23 + kmDmax α₀ p + Lval α₀ ≤ kmClog α₀ p := by
        linarith only [hC_log_def, hD_max_ge1, hC_rk_pos, hL_pL, hL₀_ge2]
      push_cast; linarith only [hB'_log, h2]
    exact absurd (hcontra B' y hB'_reg (le_trans hB'_ρ_le hBt_ρ2) hrk hlog hdens) id
  · -- Case 3: Narrowing density increment on `B''`.
    have hdens : (1 + 1 / 4096 : ℝ) * αt ≤
        (((At.image (· - y)) ∩ B''.carrier).card : ℝ) / (B''.carrier.card : ℝ) := by
      have heq : (1 + (1 / 2048 : ℝ) / 2) = 1 + 1 / 4096 := by norm_num
      rwa [heq] at hy
    have hrk : (B''.rk : ℝ) ≤ 1 + ((t + 1 : ℕ) : ℝ) * kmCrk α₀ p := by
      rw [hB''_rk, hB'_rk]; push_cast; linarith only [hBt_rk, hC_rk_pos]
    have hlog : Real.log (2 / B''.ρ) ≤ ((t + 1 : ℕ) : ℝ) * kmClog α₀ p := by
      have h2 : 41 + 2 * kmDmax α₀ p + 2 * Lval α₀ ≤ kmClog α₀ p := by
        linarith only [hC_log_def, hD_max_ge1, hC_rk_pos, hL_pL, hL₀_ge2]
      push_cast; linarith only [hB''_log, h2]
    exact absurd (hcontra B'' y hB''_reg (le_trans hB''_ρ_le (le_trans hB'_ρ_le hBt_ρ2))
      hrk hlog hdens) id

/-- Proposition 18 of Bloom-Sisask (unbalancing relative to a regular Bohr set, `ε = 1/8`). -/
private lemma prop18_bohr_unbalancing {M : ℕ} [NeZero M]
    {B : BohrSet M} (hB_reg : B.Regular)
    {A : Finset (ZMod M)} (hA : A.Nonempty) (hA_sub : A ⊆ B.carrier)
    {ν : ZMod M → ℝ} (hν_nn : ∀ x, 0 ≤ ν x) (hν_avg : avg ν = 1) (hν_sp : SpecNonneg ν)
    {κ : ℝ} (hκ_pos : 0 < κ)
    (hκ_le : κ ≤ ((A.card : ℝ) / (B.carrier.card : ℝ)) / (20000 * (B.rk : ℝ)))
    (hν_supp : ∀ x, ν x ≠ 0 → x ∈ B.ball κ)
    {p : ℕ} (hp : 2 ≤ p)
    (hnorm : ((1 / 8 : ℝ) * ((M : ℝ) / (B.carrier.card : ℝ))) ^ p ≤
      iprod ν (fun x => |dconv (fun y => muSet A y - muSet B.carrier y)
        (fun y => muSet A y - muSet B.carrier y) x| ^ p)) :
    ∃ p' : ℕ, 1 ≤ p' ∧ p' ≤ 408 * (p + 3) ∧
      ((1 + 1 / 32 : ℝ) * ((M : ℝ) / (B.carrier.card : ℝ))) ^ p' ≤
        iprod ν (fun x => (dconv (muSet A) (muSet A) x) ^ p') := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hrk_pos : (0 : ℝ) < B.rk := by exact_mod_cast B.rk_pos
  set R : ℝ := (M : ℝ) / (B.carrier.card : ℝ)
  have hR_pos : 0 < R := div_pos hM hBc
  set αB : ℝ := (A.card : ℝ) / (B.carrier.card : ℝ)
  have hαB_pos : 0 < αB := div_pos hAc hBc
  have hαB_le1 : αB ≤ 1 := (div_le_one hBc).mpr (by exact_mod_cast Finset.card_le_card hA_sub)
  set f : ZMod M → ℝ := fun y => muSet A y - muSet B.carrier y
  set h : ZMod M → ℝ := fun x => (1 / R) * dconv f f x
  have hh_sp : SpecNonneg h := specNonneg_smul (by positivity) (specNonneg_dconv_self f)
  have hh_norm : (1 / 8 : ℝ) ^ p ≤ avg (fun x => ν x * |h x| ^ p) := by
    have hmul := mul_le_mul_of_nonneg_left hnorm (pow_nonneg (show 0 ≤ 1 / R by positivity) p)
    have hlhs : (1 / R) ^ p * ((1 / 8 : ℝ) * R) ^ p = (1 / 8 : ℝ) ^ p := by
      rw [← mul_pow]; congr 1; field_simp
    have hrhs : (1 / R) ^ p * iprod ν (fun x => |dconv f f x| ^ p) =
        avg (fun x => ν x * |h x| ^ p) := by
      unfold iprod; rw [← avg_mul_left]; congr 1; ext x
      simp only [h, abs_mul, abs_of_pos (show 0 < 1 / R by positivity), mul_pow]; ring
    linarith only [hmul, hlhs, hrhs]
  obtain ⟨p', hp'_ge1, hp'_le, hunb⟩ :=
    unbalancing_specNonneg_eighth hν_nn hν_avg hν_sp hh_sp hp hh_norm
  refine ⟨p', hp'_ge1, hp'_le, ?_⟩
  have hκ_reg : κ ≤ 1 / (100 * (B.rk : ℝ)) := by
    have h1 := le_trans hκ_le (div_le_div_of_nonneg_right hαB_le1 (by positivity))
    exact le_trans h1 (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  -- Pointwise error bound on `B.ball κ`.
  have hdconv_AB_err : ∀ (S : Finset (ZMod M)), S.Nonempty → S ⊆ B.carrier →
      ∀ x ∈ B.ball κ, |dconv (muSet S) (muSet B.carrier) x - R| ≤
        ((M : ℝ) / (S.card : ℝ)) * (200 * (B.rk : ℝ) * κ) := by
    intro S hS hSsub x hx
    have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hR_eq : R = avg (fun y => muSet S y * muSet B.carrier y) := by
      have hpt : (fun y => muSet S y * muSet B.carrier y) = fun y => R * muSet S y := by
        ext y
        by_cases hy : y ∈ S
        · have hyB : y ∈ B.carrier := hSsub hy
          simp only [muSet, hy, hyB, ↓reduceIte, R]; ring
        · simp [muSet, hy]
      rw [hpt, avg_mul_left, avg_muSet hS, mul_one]
    have hdiff : dconv (muSet S) (muSet B.carrier) x - R =
        avg (fun y => muSet S y * (muSet B.carrier (y - x) - muSet B.carrier y)) := by
      rw [dconv_eq_avg_sub]
      conv_lhs => rw [hR_eq]
      rw [← avg_sub]; congr 1; ext y; ring
    rw [hdiff]
    have habs_avg : |avg (fun y => muSet S y * (muSet B.carrier (y - x) - muSet B.carrier y))| ≤
        avg (fun y => muSet S y * |muSet B.carrier (y - x) - muSet B.carrier y|) := by
      unfold avg; rw [abs_div, abs_of_pos hM]
      apply div_le_div_of_nonneg_right _ (le_of_lt hM)
      calc |∑ y : ZMod M, muSet S y * (muSet B.carrier (y - x) - muSet B.carrier y)|
          ≤ ∑ y : ZMod M, |muSet S y * (muSet B.carrier (y - x) - muSet B.carrier y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : ZMod M, muSet S y * |muSet B.carrier (y - x) - muSet B.carrier y| := by
            apply Finset.sum_congr rfl; intro y _
            rw [abs_mul, abs_of_nonneg (muSet_nonneg S y)]
    have hpt_le : ∀ y : ZMod M,
        muSet S y * |muSet B.carrier (y - x) - muSet B.carrier y| ≤
        ((M : ℝ) / (S.card : ℝ)) * |muSet B.carrier (y - x) - muSet B.carrier y| := by
      intro y
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      unfold muSet; split_ifs
      · exact le_rfl
      · positivity
    calc |avg (fun y => muSet S y * (muSet B.carrier (y - x) - muSet B.carrier y))|
        ≤ avg (fun y => muSet S y * |muSet B.carrier (y - x) - muSet B.carrier y|) := habs_avg
      _ ≤ avg (fun y => ((M : ℝ) / (S.card : ℝ)) * |muSet B.carrier (y - x) - muSet B.carrier y|) :=
          avg_mono hpt_le
      _ = ((M : ℝ) / (S.card : ℝ)) * avg (fun y => |muSet B.carrier (y - x) - muSet B.carrier y|) :=
          avg_mul_left _ _
      _ ≤ ((M : ℝ) / (S.card : ℝ)) * (200 * (B.rk : ℝ) * κ) :=
          mul_le_mul_of_nonneg_left (bohr_translate_l1 hB_reg hκ_pos hκ_reg hx) (by positivity)
  have herr_pt : ∀ x ∈ B.ball κ, |h x + 1| ≤ dconv (muSet A) (muSet A) x / R + 3 / 100 := by
    intro x hx
    have hexpand : dconv f f x = dconv (muSet A) (muSet A) x -
        dconv (muSet A) (muSet B.carrier) x - dconv (muSet B.carrier) (muSet A) x +
        dconv (muSet B.carrier) (muSet B.carrier) x := by
      simp only [dconv_eq_avg_sub, f]
      have hpt : (fun a => (muSet A a - muSet B.carrier a) *
          (muSet A (a - x) - muSet B.carrier (a - x))) =
          fun a => muSet A a * muSet A (a - x) - muSet A a * muSet B.carrier (a - x) -
            muSet B.carrier a * muSet A (a - x) + muSet B.carrier a * muSet B.carrier (a - x) := by
        ext a; ring
      rw [hpt, avg_add, avg_sub, avg_sub]
    have hBA_eq : dconv (muSet B.carrier) (muSet A) x = dconv (muSet A) (muSet B.carrier) (-x) := by
      rw [dconv_eq_avg_sub]; unfold dconv; congr 1; ext a
      have : -x + a = a - x := by ring
      rw [this, mul_comm]
    have h1 := hdconv_AB_err A hA hA_sub x hx
    have h2 := hdconv_AB_err A hA hA_sub (-x) (B.neg_mem_ball hx)
    rw [← hBA_eq] at h2
    have h3 := hdconv_AB_err B.carrier B.carrier_nonempty (Finset.Subset.refl _) x hx
    have hboundA : ((M : ℝ) / (A.card : ℝ)) * (200 * (B.rk : ℝ) * κ) ≤ (1 / 100 : ℝ) * R := by
      have hmul := mul_le_mul_of_nonneg_left hκ_le
        (show 0 ≤ ((M : ℝ) / (A.card : ℝ)) * (200 * (B.rk : ℝ)) by positivity)
      have hcan : ((M : ℝ) / (A.card : ℝ)) * (200 * (B.rk : ℝ)) * (αB / (20000 * (B.rk : ℝ))) =
          (1 / 100 : ℝ) * R := by simp only [αB, R]; field_simp; ring
      linarith only [hmul, hcan]
    have hboundB :
        ((M : ℝ) / (B.carrier.card : ℝ)) * (200 * (B.rk : ℝ) * κ) ≤ (1 / 100 : ℝ) * R := by
      have h1' : κ ≤ 1 / (20000 * (B.rk : ℝ)) :=
        le_trans hκ_le (div_le_div_of_nonneg_right hαB_le1 (by positivity))
      have hmul := mul_le_mul_of_nonneg_left h1' (show 0 ≤ R * (200 * (B.rk : ℝ)) by positivity)
      have hcan : R * (200 * (B.rk : ℝ)) * (1 / (20000 * (B.rk : ℝ))) = (1 / 100 : ℝ) * R := by
        field_simp; ring
      linarith only [hmul, hcan]
    have hAA_nn : 0 ≤ dconv (muSet A) (muSet A) x :=
      dconv_nonneg (muSet_nonneg A) (muSet_nonneg A) x
    have hrew : h x + 1 = dconv (muSet A) (muSet A) x / R +
        ((R - dconv (muSet A) (muSet B.carrier) x) +
         (R - dconv (muSet B.carrier) (muSet A) x) +
         (dconv (muSet B.carrier) (muSet B.carrier) x - R)) / R := by
      simp only [h, hexpand]; field_simp; ring
    have he1 : |R - dconv (muSet A) (muSet B.carrier) x| ≤ (1 / 100 : ℝ) * R := by
      rw [abs_sub_comm]; exact le_trans h1 hboundA
    have he2 : |R - dconv (muSet B.carrier) (muSet A) x| ≤ (1 / 100 : ℝ) * R := by
      rw [abs_sub_comm]; exact le_trans h2 hboundA
    have he3 : |dconv (muSet B.carrier) (muSet B.carrier) x - R| ≤ (1 / 100 : ℝ) * R :=
      le_trans h3 hboundB
    have htri : |((R - dconv (muSet A) (muSet B.carrier) x) +
        (R - dconv (muSet B.carrier) (muSet A) x) +
        (dconv (muSet B.carrier) (muSet B.carrier) x - R)) / R| ≤ 3 / 100 := by
      rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
      have hadd1 := abs_add_le ((R - dconv (muSet A) (muSet B.carrier) x) +
        (R - dconv (muSet B.carrier) (muSet A) x)) (dconv (muSet B.carrier) (muSet B.carrier) x - R)
      have hadd2 := abs_add_le (R - dconv (muSet A) (muSet B.carrier) x)
        (R - dconv (muSet B.carrier) (muSet A) x)
      linarith only [hadd1, hadd2, he1, he2, he3]
    rw [hrew]
    have hadd := abs_add_le (dconv (muSet A) (muSet A) x / R)
      (((R - dconv (muSet A) (muSet B.carrier) x) +
        (R - dconv (muSet B.carrier) (muSet A) x) +
        (dconv (muSet B.carrier) (muSet B.carrier) x - R)) / R)
    rw [abs_of_nonneg (div_nonneg hAA_nn (le_of_lt hR_pos))] at hadd
    linarith only [hadd, htri]
  -- Convex combination via `jensen_pow` with weights `(33/34, 1/34)`.
  have hpt_pow : ∀ x : ZMod M, ν x * |h x + 1| ^ p' ≤
      (33 / 34 : ℝ) * (ν x * (dconv (muSet A) (muSet A) x / R / (33 / 34 : ℝ)) ^ p') +
      ((1 / 34 : ℝ) * (17 / 16 : ℝ) ^ p') * ν x := by
    intro x
    by_cases hν0 : ν x = 0
    · simp [hν0]
    · have hx : x ∈ B.ball κ := hν_supp x hν0
      have hle := herr_pt x hx
      set a : ℝ := dconv (muSet A) (muSet A) x / R
      have ha_nn : 0 ≤ a :=
        div_nonneg (dconv_nonneg (muSet_nonneg A) (muSet_nonneg A) x) (le_of_lt hR_pos)
      let w : Bool → ℝ := fun b => if b then 33 / 34 else 1 / 34
      let u : Bool → ℝ := fun b => if b then a / (33 / 34) else (3 / 100) / (1 / 34)
      have hjen := jensen_pow (Finset.univ : Finset Bool) w u
        (fun b _ => by cases b <;> norm_num [w])
        (by simp [w]; norm_num)
        (fun b _ => by
          cases b
          · exact div_nonneg (by norm_num) (by norm_num)
          · exact div_nonneg ha_nn (by norm_num)) p'
      have hsum_wu : ∑ b ∈ (Finset.univ : Finset Bool), w b * u b = a + 3 / 100 := by
        simp [w, u]; ring
      have hsum_wup : ∑ b ∈ (Finset.univ : Finset Bool), w b * (u b) ^ p' =
          (33 / 34 : ℝ) * (a / (33 / 34)) ^ p' + (1 / 34 : ℝ) * ((3 / 100) / (1 / 34)) ^ p' := by
        simp [w, u]
      rw [hsum_wu, hsum_wup] at hjen
      have h34_le : ((3 / 100 : ℝ) / (1 / 34 : ℝ)) ^ p' ≤ (17 / 16 : ℝ) ^ p' :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) p'
      have hpow_le : |h x + 1| ^ p' ≤
          (33 / 34 : ℝ) * (a / (33 / 34)) ^ p' + (1 / 34 : ℝ) * (17 / 16 : ℝ) ^ p' :=
        le_trans (pow_le_pow_left₀ (abs_nonneg _) hle p')
          (le_trans hjen (by linarith only [h34_le]))
      have hmul := mul_le_mul_of_nonneg_left hpow_le (hν_nn x)
      linarith only [hmul]
  have havg_le := avg_mono hpt_pow
  rw [avg_add, avg_mul_left, avg_mul_left, hν_avg, mul_one] at havg_le
  have h17_eq : (1 + 1 / 16 : ℝ) = 17 / 16 := by norm_num
  rw [h17_eq] at hunb
  have hsub : (33 / 34 : ℝ) * (17 / 16 : ℝ) ^ p' ≤
      (33 / 34 : ℝ) *
        avg (fun x => ν x * (dconv (muSet A) (muSet A) x / R / (33 / 34 : ℝ)) ^ p') := by
    linarith only [hunb, havg_le]
  have hcancel : (17 / 16 : ℝ) ^ p' ≤
      avg (fun x => ν x * (dconv (muSet A) (muSet A) x / R / (33 / 34 : ℝ)) ^ p') := by
    linarith only [hsub]
  have hmul_R := mul_le_mul_of_nonneg_left hcancel
    (pow_nonneg (show 0 ≤ (33 / 34 : ℝ) * R by positivity) p')
  have hlhs : ((33 / 34 : ℝ) * R) ^ p' * (17 / 16 : ℝ) ^ p' = ((1 + 1 / 32 : ℝ) * R) ^ p' := by
    rw [← mul_pow]; congr 1; ring
  have hrhs : ((33 / 34 : ℝ) * R) ^ p' *
      avg (fun x => ν x * (dconv (muSet A) (muSet A) x / R / (33 / 34 : ℝ)) ^ p') =
      iprod ν (fun x => (dconv (muSet A) (muSet A) x) ^ p') := by
    rw [← avg_mul_left]; unfold iprod; congr 1; ext x
    have hpow_can : ((33 / 34 : ℝ) * R) ^ p' *
        (dconv (muSet A) (muSet A) x / R / (33 / 34 : ℝ)) ^ p' =
        (dconv (muSet A) (muSet A) x) ^ p' := by
      rw [← mul_pow]; congr 1; field_simp
    calc ((33 / 34 : ℝ) * R) ^ p' *
          (ν x * (dconv (muSet A) (muSet A) x / R / (33 / 34 : ℝ)) ^ p')
        = ν x * (((33 / 34 : ℝ) * R) ^ p' *
          (dconv (muSet A) (muSet A) x / R / (33 / 34 : ℝ)) ^ p') := by ring
      _ = ν x * (dconv (muSet A) (muSet A) x) ^ p' := by rw [hpow_can]
  rwa [hlhs, hrhs] at hmul_R

/-- Proposition 19 of Bloom-Sisask (`‖f ∗ f‖_p(μ_B) ≤ 2^{1/p} ‖f ◦ f‖_p(ν)` for even `p`). -/
private lemma prop19_bohr_conv_to_dconv {M : ℕ} [NeZero M]
    {B_mid : BohrSet M} (hB_reg : B_mid.Regular)
    {B₁ B₂ : Finset (ZMod M)} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    {κ : ℝ} (hκ_pos : 0 < κ) (h4κ : 4 * κ ≤ 1 / (200 * (B_mid.rk : ℝ)))
    (hB₁_sub : B₁ ⊆ B_mid.ball κ) (hB₂_sub : B₂ ⊆ B_mid.ball κ)
    {p : ℕ} (hp_even : Even p) (f : ZMod M → ℝ) :
    iprod (muSet B_mid.carrier) (fun x => |conv f f x| ^ p) ≤
      2 * iprod (conv (dconv (muSet B₁) (muSet B₁)) (dconv (muSet B₂) (muSet B₂)))
        (fun x => |dconv f f x| ^ p) := by
  set ν : ZMod M → ℝ := conv (dconv (muSet B₁) (muSet B₁)) (dconv (muSet B₂) (muSet B₂))
  have hν_nn : ∀ x, 0 ≤ ν x :=
    conv_nonneg (dconv_nonneg (muSet_nonneg B₁) (muSet_nonneg B₁))
      (dconv_nonneg (muSet_nonneg B₂) (muSet_nonneg B₂))
  have hν_avg : avg ν = 1 := by
    rw [avg_conv, avg_dconv, avg_dconv, avg_muSet hB₁, avg_muSet hB₂]; norm_num
  have hν_sp : SpecNonneg ν :=
    specNonneg_conv (specNonneg_dconv_self (muSet B₁)) (specNonneg_dconv_self (muSet B₂))
  have hdconv_supp : ∀ (S : Finset (ZMod M)), S ⊆ B_mid.ball κ →
      ∀ y, dconv (muSet S) (muSet S) y ≠ 0 → y ∈ B_mid.ball (2 * κ) := by
    intro S hSsub y hy
    have hex : ∃ a : ZMod M, muSet S a * muSet S (a - y) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hy; rw [dconv_eq_avg_sub]; unfold avg; simp [hall]
    rcases hex with ⟨a, ha⟩
    have ha1 : a ∈ S := by by_contra h; simp [muSet, h] at ha
    have ha2 : a - y ∈ S := by by_contra h; simp [muSet, h] at ha
    have hsub := B_mid.sub_mem_ball (hSsub ha1) (hSsub ha2)
    have heq1 : a - (a - y) = y := by ring
    have heq2 : κ + κ = 2 * κ := by ring
    rwa [heq1, heq2] at hsub
  have hν_supp : ∀ x, ν x ≠ 0 → x ∈ B_mid.ball (4 * κ) := by
    intro x hx
    have hex : ∃ y : ZMod M, dconv (muSet B₁) (muSet B₁) y *
        dconv (muSet B₂) (muSet B₂) (x - y) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hx; unfold ν conv avg; simp [hall]
    rcases hex with ⟨y, hy⟩
    have hy1 : dconv (muSet B₁) (muSet B₁) y ≠ 0 := left_ne_zero_of_mul hy
    have hy2 : dconv (muSet B₂) (muSet B₂) (x - y) ≠ 0 := right_ne_zero_of_mul hy
    have hadd := B_mid.add_mem_ball (hdconv_supp B₁ hB₁_sub y hy1)
      (hdconv_supp B₂ hB₂_sub (x - y) hy2)
    have heq1 : y + (x - y) = x := by ring
    have heq2 : 2 * κ + 2 * κ = 4 * κ := by ring
    rwa [heq1, heq2] at hadd
  have habs_pow : ∀ u : ℝ, |u| ^ p = u ^ p := by
    intro u; rcases hp_even with ⟨k, rfl⟩
    rw [show k + k = 2 * k by ring, pow_mul, sq_abs, ← pow_mul]
  have hpow_nn : ∀ u : ℝ, 0 ≤ u ^ p := fun u => by rw [← habs_pow u]; positivity
  simp_rw [habs_pow]
  set W : Finset (ZMod M) := B_mid.ball (1 + 4 * κ)
  have hW_ne : W.Nonempty := B_mid.ball_nonempty (by linarith)
  have hdom := bohr_dom_conv hB_reg (show 0 < 4 * κ by positivity) h4κ hν_nn hν_avg hν_supp
  have h1 : iprod (muSet B_mid.carrier) (fun x => (conv f f x) ^ p) ≤
      2 * iprod (conv (muSet W) ν) (fun x => (conv f f x) ^ p) := by
    unfold iprod; rw [← avg_mul_left]; apply avg_mono; intro x
    have hmul := mul_le_mul_of_nonneg_right (hdom x) (hpow_nn (conv f f x))
    linarith only [hmul]
  have h2 : iprod (conv (muSet W) ν) (fun x => (conv f f x) ^ p) =
      avg (fun t => muSet W t * iprod (fun x => ν (x - t)) (fun x => (conv f f x) ^ p)) := by
    unfold iprod conv
    simp only [avg, sum_div_eq, Finset.mul_sum, Finset.sum_mul, mul_div_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    apply Finset.sum_congr rfl; intro x _; ring
  have h3 : avg (fun t => muSet W t * iprod (fun x => ν (x - t)) (fun x => (conv f f x) ^ p)) ≤
      iprod ν (fun x => (dconv f f x) ^ p) := by
    calc avg (fun t => muSet W t * iprod (fun x => ν (x - t)) (fun x => (conv f f x) ^ p))
        ≤ avg (fun t => muSet W t * iprod ν (fun x => (dconv f f x) ^ p)) :=
          avg_mono (fun t => mul_le_mul_of_nonneg_left
            (iprod_conv_pow_le_dconv_pow hν_sp t p) (muSet_nonneg W t))
      _ = iprod ν (fun x => (dconv f f x) ^ p) := by
          have : (fun t => muSet W t * iprod ν (fun x => (dconv f f x) ^ p)) =
              fun t => iprod ν (fun x => (dconv f f x) ^ p) * muSet W t := by ext t; ring
          rw [this, avg_mul_left, avg_muSet hW_ne, mul_one]
  linarith only [h1, h2, h3]

/-- Proposition 20 of Bloom-Sisask (`L^p` lifting from `⟨μ_A ∗ μ_A, μ_C⟩ < (1/2) μ(B)^{-1}`). -/
private lemma prop20_holder_lifting {M : ℕ} [NeZero M]
    {B : BohrSet M} (hB_reg : B.Regular)
    {A B_mid C : Finset (ZMod M)} (hA : A.Nonempty) (hA_sub : A ⊆ B.carrier)
    (hB_mid : B_mid.Nonempty) (hC : C.Nonempty) (hC_sub : C ⊆ B_mid)
    {κ γ_lb : ℝ} (hκ_pos : 0 < κ)
    (hκ_le : κ ≤ ((A.card : ℝ) / (B.carrier.card : ℝ)) / (4800 * (B.rk : ℝ)))
    (hC_ball : C ⊆ B.ball κ) (hγ_pos : 0 < γ_lb)
    (hγ_le : γ_lb ≤ (C.card : ℝ) / (B_mid.card : ℝ))
    (hsmall : iprod (conv (muSet A) (muSet A)) (muSet C) <
      (1 / 2 : ℝ) * ((M : ℝ) / (B.carrier.card : ℝ))) :
    let p := 4 * max 1 (Nat.ceil (Real.log (2 / γ_lb)))
    ((1 / 4 : ℝ) * ((M : ℝ) / (B.carrier.card : ℝ))) ^ p ≤
      iprod (muSet B_mid) (fun x => |conv (fun y => muSet A y - muSet B.carrier y)
        (fun y => muSet A y - muSet B.carrier y) x| ^ p) := by
  intro p
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hBc : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hCc : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hMidc : (0 : ℝ) < B_mid.card := by exact_mod_cast hB_mid.card_pos
  have hrk_pos : (0 : ℝ) < B.rk := by exact_mod_cast B.rk_pos
  set R : ℝ := (M : ℝ) / (B.carrier.card : ℝ)
  have hR_pos : 0 < R := div_pos hM hBc
  set αB : ℝ := (A.card : ℝ) / (B.carrier.card : ℝ)
  have hαB_le1 : αB ≤ 1 := (div_le_one hBc).mpr (by exact_mod_cast Finset.card_le_card hA_sub)
  have hκ_reg : κ ≤ 1 / (100 * (B.rk : ℝ)) :=
    le_trans (le_trans hκ_le (div_le_div_of_nonneg_right hαB_le1 (by positivity)))
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
  have hμC_supp : ∀ x, muSet C x ≠ 0 → x ∈ B.ball κ := by
    intro x hx; apply hC_ball; by_contra h; simp [muSet, h] at hx
  have hconv_err : ∀ (S : Finset (ZMod M)), S.Nonempty → S ⊆ B.carrier →
      |iprod (conv (muSet S) (muSet B.carrier)) (muSet C) - R| ≤
        ((M : ℝ) / (S.card : ℝ)) * (200 * (B.rk : ℝ) * κ) := by
    intro S hS hSsub
    have hSc : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hadj : iprod (conv (muSet S) (muSet B.carrier)) (muSet C) =
        iprod (muSet S) (conv (muSet B.carrier) (muSet C)) := by
      have hsym : ∀ u : ZMod M, muSet B.carrier u = muSet B.carrier (-u) := by
        intro u; unfold muSet
        have hiff : u ∈ B.carrier ↔ -u ∈ B.carrier :=
          ⟨fun h => B.neg_mem_ball h, fun h => by
            have h' := B.neg_mem_ball h; rwa [neg_neg] at h'⟩
        by_cases h : u ∈ B.carrier
        · simp [h, hiff.mp h]
        · have h2 : -u ∉ B.carrier := fun h' => h (hiff.mpr h')
          simp [h, h2]
      unfold iprod conv
      simp only [avg, sum_div_eq, Finset.mul_sum, Finset.sum_mul, mul_div_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      trans ∑ x : ZMod M, muSet S y * (muSet B.carrier (y - x) * muSet C x / (M : ℝ)) / (M : ℝ)
      · apply Finset.sum_congr rfl; intro x _
        rw [hsym (x - y), neg_sub]; ring
      · refine (Fintype.sum_equiv (Equiv.subLeft y) _ _ ?_).symm
        intro u; simp only [Equiv.subLeft_apply]; rw [sub_sub_cancel]; ring
    have hR_eq : R = iprod (muSet S) (muSet B.carrier) := by
      unfold iprod
      have hpt : (fun y => muSet S y * muSet B.carrier y) = fun y => R * muSet S y := by
        ext y
        by_cases hy : y ∈ S
        · have hyB := hSsub hy; simp only [muSet, hy, hyB, ↓reduceIte, R]; ring
        · simp [muSet, hy]
      rw [hpt, avg_mul_left, avg_muSet hS, mul_one]
    have hsub : iprod (conv (muSet S) (muSet B.carrier)) (muSet C) - R =
        avg (fun y => muSet S y * (conv (muSet B.carrier) (muSet C) y - muSet B.carrier y)) := by
      rw [hadj]
      conv_lhs => rw [hR_eq]
      unfold iprod; rw [← avg_sub]; congr 1; ext y; ring
    rw [hsub]
    have habs :
        |avg (fun y => muSet S y * (conv (muSet B.carrier) (muSet C) y - muSet B.carrier y))| ≤
        avg (fun y => muSet S y * |conv (muSet B.carrier) (muSet C) y - muSet B.carrier y|) := by
      unfold avg; rw [abs_div, abs_of_pos hM]
      apply div_le_div_of_nonneg_right _ (le_of_lt hM)
      calc |∑ y : ZMod M, muSet S y * (conv (muSet B.carrier) (muSet C) y - muSet B.carrier y)|
          ≤ ∑ y : ZMod M, |muSet S y * (conv (muSet B.carrier) (muSet C) y - muSet B.carrier y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : ZMod M, muSet S y * |conv (muSet B.carrier) (muSet C) y - muSet B.carrier y| := by
            apply Finset.sum_congr rfl; intro y _
            rw [abs_mul, abs_of_nonneg (muSet_nonneg S y)]
    have hpt_le : ∀ y : ZMod M,
        muSet S y * |conv (muSet B.carrier) (muSet C) y - muSet B.carrier y| ≤
        ((M : ℝ) / (S.card : ℝ)) * |conv (muSet B.carrier) (muSet C) y - muSet B.carrier y| := by
      intro y; apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      unfold muSet; split_ifs; exact le_rfl; positivity
    calc |avg (fun y => muSet S y * (conv (muSet B.carrier) (muSet C) y - muSet B.carrier y))|
        ≤ avg (fun y =>
            muSet S y * |conv (muSet B.carrier) (muSet C) y - muSet B.carrier y|) := habs
      _ ≤ avg (fun y => ((M : ℝ) / (S.card : ℝ)) *
            |conv (muSet B.carrier) (muSet C) y - muSet B.carrier y|) := avg_mono hpt_le
      _ = ((M : ℝ) / (S.card : ℝ)) *
            avg (fun y => |conv (muSet B.carrier) (muSet C) y - muSet B.carrier y|) :=
          avg_mul_left _ _
      _ ≤ ((M : ℝ) / (S.card : ℝ)) * (200 * (B.rk : ℝ) * κ) :=
          mul_le_mul_of_nonneg_left
            (bohr_conv_l1 hB_reg hκ_pos hκ_reg (muSet_nonneg C) (avg_muSet hC) hμC_supp)
            (by positivity)
  set g : ZMod M → ℝ := conv (fun y => muSet A y - muSet B.carrier y)
    (fun y => muSet A y - muSet B.carrier y)
  have hexpand : iprod (conv (muSet A) (muSet A)) (muSet C) =
      iprod g (muSet C) + 2 * iprod (conv (muSet A) (muSet B.carrier)) (muSet C) -
        iprod (conv (muSet B.carrier) (muSet B.carrier)) (muSet C) := by
    have hpt : ∀ x : ZMod M, conv (muSet A) (muSet A) x =
        g x + 2 * conv (muSet A) (muSet B.carrier) x -
          conv (muSet B.carrier) (muSet B.carrier) x := by
      intro x
      have hcomm : conv (muSet B.carrier) (muSet A) x = conv (muSet A) (muSet B.carrier) x :=
        congrFun (conv_comm (muSet B.carrier) (muSet A)) x
      simp only [g, conv]
      have hf : (fun y => (muSet A y - muSet B.carrier y) *
          (muSet A (x - y) - muSet B.carrier (x - y))) =
          fun y => muSet A y * muSet A (x - y) - muSet A y * muSet B.carrier (x - y) -
            muSet B.carrier y * muSet A (x - y) + muSet B.carrier y * muSet B.carrier (x - y) := by
        ext y; ring
      rw [hf, avg_add, avg_sub, avg_sub]
      change avg (fun y => muSet A y * muSet A (x - y)) =
        avg (fun y => muSet A y * muSet A (x - y)) -
        avg (fun y => muSet A y * muSet B.carrier (x - y)) -
        avg (fun y => muSet B.carrier y * muSet A (x - y)) +
        avg (fun y => muSet B.carrier y * muSet B.carrier (x - y)) +
        2 * avg (fun y => muSet A y * muSet B.carrier (x - y)) -
        avg (fun y => muSet B.carrier y * muSet B.carrier (x - y))
      unfold conv at hcomm; linarith only [hcomm]
    unfold iprod
    have hfn : (fun x => conv (muSet A) (muSet A) x * muSet C x) =
        fun x => g x * muSet C x + 2 * (conv (muSet A) (muSet B.carrier) x * muSet C x) -
          conv (muSet B.carrier) (muSet B.carrier) x * muSet C x := by
      ext x; rw [hpt x]; ring
    rw [hfn, avg_sub, avg_add, avg_mul_left]
  have herrA : |iprod (conv (muSet A) (muSet B.carrier)) (muSet C) - R| ≤ (1 / 24 : ℝ) * R := by
    have h1 := hconv_err A hA hA_sub
    have hmul := mul_le_mul_of_nonneg_left hκ_le
      (show 0 ≤ ((M : ℝ) / (A.card : ℝ)) * (200 * (B.rk : ℝ)) by positivity)
    have hcan : ((M : ℝ) / (A.card : ℝ)) * (200 * (B.rk : ℝ)) * (αB / (4800 * (B.rk : ℝ))) =
        (1 / 24 : ℝ) * R := by simp only [αB, R]; field_simp; ring
    linarith only [h1, hmul, hcan]
  have herrB :
      |iprod (conv (muSet B.carrier) (muSet B.carrier)) (muSet C) - R| ≤ (1 / 24 : ℝ) * R := by
    have h1 := hconv_err B.carrier B.carrier_nonempty (Finset.Subset.refl _)
    have hκ1 : κ ≤ 1 / (4800 * (B.rk : ℝ)) :=
      le_trans hκ_le (div_le_div_of_nonneg_right hαB_le1 (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hκ1 (show 0 ≤ R * (200 * (B.rk : ℝ)) by positivity)
    have hcan : R * (200 * (B.rk : ℝ)) * (1 / (4800 * (B.rk : ℝ))) = (1 / 24 : ℝ) * R := by
      field_simp; ring
    linarith only [h1, hmul, hcan]
  have hg_lb : (3 / 8 : ℝ) * R ≤ |iprod g (muSet C)| := by
    rw [abs_le] at herrA herrB
    have hneg : iprod g (muSet C) ≤ -((3 / 8 : ℝ) * R) := by
      linarith only [hsmall, hexpand, herrA.1, herrB.2]
    linarith only [neg_le_abs (iprod g (muSet C)), hneg]
  -- Apply `jensen_pow` on `C` with uniform weight `1 / C.card`.
  have hiprod_C_eq : iprod g (muSet C) = ∑ x ∈ C, (1 / (C.card : ℝ)) * g x := by
    unfold iprod avg muSet
    have hpt : ∀ x : ZMod M, g x * (if x ∈ C then (M : ℝ) / (C.card : ℝ) else 0) =
        if x ∈ C then ((M : ℝ) / (C.card : ℝ)) * g x else 0 := fun x => by split_ifs <;> ring
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    field_simp
  have hjen_C : ((3 / 8 : ℝ) * R) ^ p ≤ ∑ x ∈ C, (1 / (C.card : ℝ)) * |g x| ^ p := by
    have h1 : |iprod g (muSet C)| ≤ ∑ x ∈ C, (1 / (C.card : ℝ)) * |g x| := by
      rw [hiprod_C_eq]
      calc |∑ x ∈ C, (1 / (C.card : ℝ)) * g x|
          ≤ ∑ x ∈ C, |(1 / (C.card : ℝ)) * g x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x ∈ C, (1 / (C.card : ℝ)) * |g x| := by
            apply Finset.sum_congr rfl; intro x _
            rw [abs_mul, abs_of_pos (div_pos (by norm_num) hCc)]
    have h2 := jensen_pow C (fun _ => 1 / (C.card : ℝ)) (fun x => |g x|)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun _ _ => abs_nonneg _) p
    exact le_trans (pow_le_pow_left₀ (by positivity) (le_trans hg_lb h1) p) h2
  have hsum_mid : γ_lb * ∑ x ∈ C, (1 / (C.card : ℝ)) * |g x| ^ p ≤
      iprod (muSet B_mid) (fun x => |g x| ^ p) := by
    have hmid_eq : iprod (muSet B_mid) (fun x => |g x| ^ p) =
        (1 / (B_mid.card : ℝ)) * ∑ x ∈ B_mid, |g x| ^ p := by
      unfold iprod avg muSet
      have hpt : ∀ x : ZMod M,
          (if x ∈ B_mid then (M : ℝ) / (B_mid.card : ℝ) else 0) * |g x| ^ p =
          if x ∈ B_mid then ((M : ℝ) / (B_mid.card : ℝ)) * |g x| ^ p else 0 :=
        fun x => by split_ifs <;> ring
      simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]; field_simp
    rw [hmid_eq, ← Finset.mul_sum]
    have hsub_sum : ∑ x ∈ C, |g x| ^ p ≤ ∑ x ∈ B_mid, |g x| ^ p :=
      Finset.sum_le_sum_of_subset_of_nonneg hC_sub (fun x _ _ => pow_nonneg (abs_nonneg (g x)) p)
    have hfac : γ_lb * (1 / (C.card : ℝ)) ≤ 1 / (B_mid.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hγ_le
        (div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (le_of_lt hCc))
      have hcan : (C.card : ℝ) / (B_mid.card : ℝ) * (1 / (C.card : ℝ)) = 1 / (B_mid.card : ℝ) := by
        field_simp
      linarith only [h1, hcan]
    have hnn : 0 ≤ ∑ x ∈ C, |g x| ^ p := Finset.sum_nonneg (fun _ _ => by positivity)
    calc γ_lb * ((1 / (C.card : ℝ)) * ∑ x ∈ C, |g x| ^ p)
        = (γ_lb * (1 / (C.card : ℝ))) * ∑ x ∈ C, |g x| ^ p := by ring
      _ ≤ (1 / (B_mid.card : ℝ)) * ∑ x ∈ C, |g x| ^ p := mul_le_mul_of_nonneg_right hfac hnn
      _ ≤ (1 / (B_mid.card : ℝ)) * ∑ x ∈ B_mid, |g x| ^ p :=
          mul_le_mul_of_nonneg_left hsub_sum (by positivity)
  -- Finally `(1/4)^p ≤ γ_lb * (3/8)^p` since `(3/2)^p = ((3/2)^4)^m ≥ exp m ≥ 2 / γ_lb ≥ 1 / γ_lb`.
  have hpow32 : 1 / γ_lb ≤ (3 / 2 : ℝ) ^ p := by
    set m : ℕ := max 1 (Nat.ceil (Real.log (2 / γ_lb)))
    have hlog : Real.log (2 / γ_lb) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    have hexp : 2 / γ_lb ≤ Real.exp (m : ℝ) :=
      (Real.log_le_iff_le_exp (div_pos (by norm_num) hγ_pos)).mp hlog
    have hbase : Real.exp 1 ≤ (3 / 2 : ℝ) ^ 4 := by
      have h1 : (3 / 2 : ℝ) ^ 4 = 81 / 16 := by norm_num
      linarith [Real.exp_one_lt_d9]
    have hexp_m : Real.exp (m : ℝ) ≤ ((3 / 2 : ℝ) ^ 4) ^ m := by
      rw [show Real.exp (m : ℝ) = (Real.exp 1) ^ m by rw [← Real.exp_nat_mul]; simp]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hbase m
    have h12 : 1 / γ_lb ≤ 2 / γ_lb := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hγ_pos)
    calc 1 / γ_lb ≤ 2 / γ_lb := h12
      _ ≤ Real.exp (m : ℝ) := hexp
      _ ≤ ((3 / 2 : ℝ) ^ 4) ^ m := hexp_m
      _ = (3 / 2 : ℝ) ^ p := by rw [← pow_mul]
  have hγ_ratio : ((1 / 4 : ℝ) * R) ^ p ≤ γ_lb * ((3 / 8 : ℝ) * R) ^ p := by
    have h1 := mul_le_mul_of_nonneg_right hpow32 (le_of_lt hγ_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hγ_pos)] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (show 0 ≤ (1 / 4 : ℝ) * R by positivity) p)
    rw [one_mul] at h2
    have h3 : (3 / 2 : ℝ) ^ p * γ_lb * ((1 / 4 : ℝ) * R) ^ p = γ_lb * ((3 / 8 : ℝ) * R) ^ p := by
      have hmul_p : (3 / 2 : ℝ) ^ p * ((1 / 4 : ℝ) * R) ^ p = ((3 / 8 : ℝ) * R) ^ p := by
        rw [← mul_pow]; congr 1; ring
      calc (3 / 2 : ℝ) ^ p * γ_lb * ((1 / 4 : ℝ) * R) ^ p
          = γ_lb * ((3 / 2 : ℝ) ^ p * ((1 / 4 : ℝ) * R) ^ p) := by ring
        _ = γ_lb * ((3 / 8 : ℝ) * R) ^ p := by rw [hmul_p]
    rwa [h3] at h2
  exact le_trans hγ_ratio (le_trans (mul_le_mul_of_nonneg_left hjen_C (le_of_lt hγ_pos)) hsum_mid)

private noncomputable def kmK1 : ℝ := (10 ^ 14 : ℝ) * (12000 : ℝ) ^ 5
private noncomputable def kmK2 : ℝ := 1 + 16384 * kmK1
private noncomputable def kmK3 : ℝ := 120 + 8 * kmK2 + kmK1 + 36000
private noncomputable def kmK4 : ℝ := 16385 * kmK3
private noncomputable def kmConst : ℝ := 3 + 2 * kmK2 * (2 + kmK4)

private lemma km_exponent_bound {α₀ B'ρ : ℝ} {B'rk p20 : ℕ}
    (hα₀_pos : 0 < α₀) (hα₀_le1 : α₀ ≤ 1) (hB'ρ_pos : 0 < B'ρ) (hB'ρ2 : B'ρ ≤ 2)
    (hp20_eq : p20 = 4 * max 1 (Nat.ceil (Real.log (2 / ((1 / 2 : ℝ) * α₀)))))
    (hB'_rk_D : (B'rk : ℝ) ≤ kmDmax α₀ (408 * (p20 + 3)))
    (hB'_log_T : Real.log (2 / B'ρ) ≤
      ((kmTmax α₀ : ℝ) + 1) * kmClog α₀ (408 * (p20 + 3))) :
    3 * Lval α₀ + 2 * (B'rk : ℝ) * (2 + Real.log (2 / B'ρ)) ≤ kmConst * (Lval α₀) ^ 23 := by
  have hK1_pos : 0 < kmK1 := by unfold kmK1; positivity
  have hK2_pos : 0 < kmK2 := by unfold kmK2; linarith only [hK1_pos]
  have hK3_pos : 0 < kmK3 := by unfold kmK3; linarith only [hK1_pos, hK2_pos]
  have hK4_pos : 0 < kmK4 := by unfold kmK4; linarith only [hK3_pos]
  have hL₀_ge2 : 2 ≤ Lval α₀ := Lval_ge_two hα₀_pos hα₀_le1
  have hL₀_ge1 : 1 ≤ Lval α₀ := by linarith only [hL₀_ge2]
  have hL₀_pos : 0 < Lval α₀ := by linarith only [hL₀_ge2]
  set pmax : ℕ := 408 * (p20 + 3)
  set p₁ : ℕ := max pmax 600
  have hp20_le : (p20 : ℝ) ≤ 12 * Lval α₀ := by
    have hlog : Real.log (2 / ((1 / 2 : ℝ) * α₀)) ≤ 2 * Lval α₀ := by
      have hrew : 2 / ((1 / 2 : ℝ) * α₀) = 2 / (α₀ / 2) := by ring
      rw [hrew]
      have h1 : Real.log (2 / (α₀ / 2)) ≤ Lval (α₀ / 2) := by unfold Lval; linarith
      exact le_trans h1 (Lval_half_le hα₀_pos hα₀_le1)
    have hceil : (Nat.ceil (Real.log (2 / ((1 / 2 : ℝ) * α₀))) : ℝ) ≤ 2 * Lval α₀ + 1 := by
      rcases le_or_gt (Real.log (2 / ((1 / 2 : ℝ) * α₀))) 0 with hle | hgt
      · rw [Nat.ceil_eq_zero.mpr hle]; push_cast; linarith only [hL₀_ge2]
      · linarith only [Nat.ceil_lt_add_one (le_of_lt hgt), hlog]
    have hcast : (p20 : ℝ) = 4 * max 1 (Nat.ceil (Real.log (2 / ((1 / 2 : ℝ) * α₀))) : ℝ) := by
      rw [hp20_eq]; push_cast; rfl
    rw [hcast]
    have hm : max 1 (Nat.ceil (Real.log (2 / ((1 / 2 : ℝ) * α₀))) : ℝ) ≤ 3 * Lval α₀ :=
      max_le (by linarith only [hL₀_ge2]) (by linarith only [hceil, hL₀_ge2])
    linarith only [hm]
  have hp1_le : (p₁ : ℝ) ≤ 6000 * Lval α₀ := by
    have hpmax_le : (pmax : ℝ) ≤ 6000 * Lval α₀ := by
      have hcast : (pmax : ℝ) = 408 * ((p20 : ℝ) + 3) := by simp only [pmax]; push_cast; ring
      rw [hcast]; nlinarith only [hp20_le, hL₀_ge2]
    have hcast : (p₁ : ℝ) = max (pmax : ℝ) 600 := by simp only [p₁]; push_cast; rfl
    rw [hcast]; exact max_le hpmax_le (by linarith only [hL₀_ge2])
  have hT_r : (kmTmax α₀ : ℝ) ≤ 16384 * Lval α₀ := by
    have hcast : (kmTmax α₀ : ℝ) = 8192 * ((Nat.ceil (Real.log (2 / α₀)) : ℝ) + 1) := by
      unfold kmTmax; push_cast; ring
    have hlog_nn : 0 ≤ Real.log (2 / α₀) :=
      Real.log_nonneg ((one_le_div hα₀_pos).mpr (by linarith only [hα₀_le1]))
    have hceil : (Nat.ceil (Real.log (2 / α₀)) : ℝ) ≤ Real.log (2 / α₀) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one hlog_nn)
    have hLdef : Lval α₀ = Real.log (2 / α₀) + 2 := rfl
    linarith only [hcast, hceil, hLdef, hL₀_ge2]
  have hCrk_le : kmCrk α₀ pmax ≤ kmK1 * (Lval α₀) ^ 10 := by
    unfold kmCrk
    have hp5 : (p₁ : ℝ) ^ 5 ≤ (6000 * Lval α₀) ^ 5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp1_le 5
    have hmul := mul_le_mul_of_nonneg_left hp5 (show (0 : ℝ) ≤ (10 ^ 14 : ℝ) by norm_num)
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (pow_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (le_of_lt hL₀_pos)) 5)
    have heq : (10 ^ 14 : ℝ) * (6000 * Lval α₀) ^ 5 * (2 * Lval α₀) ^ 5 =
        kmK1 * (Lval α₀) ^ 10 := by unfold kmK1; ring
    linarith only [hmul2, heq]
  have hDmax_le : kmDmax α₀ pmax ≤ kmK2 * (Lval α₀) ^ 11 := by
    have hCrk_nn : 0 ≤ kmCrk α₀ pmax := by unfold kmCrk; positivity
    have h1 : (kmTmax α₀ : ℝ) * kmCrk α₀ pmax ≤ (16384 * Lval α₀) * (kmK1 * (Lval α₀) ^ 10) :=
      mul_le_mul hT_r hCrk_le hCrk_nn (mul_nonneg (by norm_num) (le_of_lt hL₀_pos))
    have hL11 : 1 ≤ (Lval α₀) ^ 11 := one_le_pow₀ hL₀_ge1
    have heq : (16384 * Lval α₀) * (kmK1 * (Lval α₀) ^ 10) =
        16384 * kmK1 * (Lval α₀) ^ 11 := by ring
    have hK2 : kmK2 * (Lval α₀) ^ 11 = (Lval α₀) ^ 11 + 16384 * kmK1 * (Lval α₀) ^ 11 := by
      unfold kmK2; ring
    have hDdef : kmDmax α₀ pmax = 1 + (kmTmax α₀ : ℝ) * kmCrk α₀ pmax := rfl
    linarith only [hDdef, h1, hL11, heq, hK2]
  have hClog_le : kmClog α₀ pmax ≤ kmK3 * (Lval α₀) ^ 11 := by
    have hL10_11 : (Lval α₀) ^ 10 ≤ (Lval α₀) ^ 11 := pow_le_pow_right₀ hL₀_ge1 (by norm_num)
    have hL2_11 : (Lval α₀) ^ 2 ≤ (Lval α₀) ^ 11 := pow_le_pow_right₀ hL₀_ge1 (by norm_num)
    have hL11 : 1 ≤ (Lval α₀) ^ 11 := one_le_pow₀ hL₀_ge1
    have h6pL : 6 * (p₁ : ℝ) * Lval α₀ ≤ 36000 * (Lval α₀) ^ 11 := by
      have h1 : 6 * (p₁ : ℝ) * Lval α₀ ≤ 36000 * (Lval α₀) ^ 2 := by
        nlinarith only [hp1_le, hL₀_ge2]
      linarith only [h1, mul_le_mul_of_nonneg_left hL2_11 (show (0 : ℝ) ≤ 36000 by norm_num)]
    have hCrk11 : kmCrk α₀ pmax ≤ kmK1 * (Lval α₀) ^ 11 :=
      le_trans hCrk_le (mul_le_mul_of_nonneg_left hL10_11 (le_of_lt hK1_pos))
    have hK3 : kmK3 * (Lval α₀) ^ 11 =
        120 * (Lval α₀) ^ 11 + 8 * kmK2 * (Lval α₀) ^ 11 + kmK1 * (Lval α₀) ^ 11 +
          36000 * (Lval α₀) ^ 11 := by unfold kmK3; ring
    have hCdef : kmClog α₀ pmax =
        120 + 8 * kmDmax α₀ pmax + kmCrk α₀ pmax + 6 * (p₁ : ℝ) * Lval α₀ := rfl
    linarith only [hCdef, hDmax_le, hCrk11, h6pL, hL11, hK3]
  have hlog_fin : Real.log (2 / B'ρ) ≤ kmK4 * (Lval α₀) ^ 12 := by
    have hT1 : (kmTmax α₀ : ℝ) + 1 ≤ 16385 * Lval α₀ := by linarith only [hT_r, hL₀_ge2]
    have hClog_nn : 0 ≤ kmClog α₀ pmax := by
      have hCrk_nn : 0 ≤ kmCrk α₀ pmax := by unfold kmCrk; positivity
      have hD_nn : 0 ≤ kmDmax α₀ pmax := by
        unfold kmDmax; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (kmTmax α₀)) hCrk_nn]
      have hCdef : kmClog α₀ pmax =
          120 + 8 * kmDmax α₀ pmax + kmCrk α₀ pmax + 6 * (p₁ : ℝ) * Lval α₀ := rfl
      have h6nn : 0 ≤ 6 * (p₁ : ℝ) * Lval α₀ :=
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (le_of_lt hL₀_pos)
      linarith only [hCdef, hD_nn, hCrk_nn, h6nn]
    have hmul := mul_le_mul hT1 hClog_le hClog_nn (mul_nonneg (by norm_num) (le_of_lt hL₀_pos))
    have heq : (16385 * Lval α₀) * (kmK3 * (Lval α₀) ^ 11) = kmK4 * (Lval α₀) ^ 12 := by
      unfold kmK4; ring
    exact le_trans hB'_log_T (by linarith only [hmul, heq])
  have hL1_23 : Lval α₀ ≤ (Lval α₀) ^ 23 := by
    calc Lval α₀ = (Lval α₀) ^ 1 := (pow_one _).symm
      _ ≤ (Lval α₀) ^ 23 := pow_le_pow_right₀ hL₀_ge1 (by norm_num)
  have hL12 : 1 ≤ (Lval α₀) ^ 12 := one_le_pow₀ hL₀_ge1
  have h2log : 2 + Real.log (2 / B'ρ) ≤ (2 + kmK4) * (Lval α₀) ^ 12 := by
    linarith only [hlog_fin, hL12]
  have hrk_le : (B'rk : ℝ) ≤ kmK2 * (Lval α₀) ^ 11 := le_trans hB'_rk_D hDmax_le
  have hlog_nn : 0 ≤ Real.log (2 / B'ρ) := Real.log_nonneg ((one_le_div hB'ρ_pos).mpr hB'ρ2)
  have hprod : 2 * (B'rk : ℝ) * (2 + Real.log (2 / B'ρ)) ≤
      2 * (kmK2 * (Lval α₀) ^ 11) * ((2 + kmK4) * (Lval α₀) ^ 12) := by
    have h1 := mul_le_mul hrk_le h2log (by linarith only [hlog_nn])
      (mul_nonneg (le_of_lt hK2_pos) (pow_nonneg (le_of_lt hL₀_pos) 11))
    linarith only [h1]
  have heq : 2 * (kmK2 * (Lval α₀) ^ 11) * ((2 + kmK4) * (Lval α₀) ^ 12) =
      2 * kmK2 * (2 + kmK4) * (Lval α₀) ^ 23 := by ring
  have hCeq : kmConst * (Lval α₀) ^ 23 =
      3 * (Lval α₀) ^ 23 + 2 * kmK2 * (2 + kmK4) * (Lval α₀) ^ 23 := by
    unfold kmConst; ring
  linarith only [hL1_23, hprod, heq, hCeq]

/-- Trivial 3-AP count upper bound: if `A'` is 3-AP-free and `A'' ⊆ A'`, then
`⟨μ_{A'} ∗ μ_{A'}, μ_{2 · A''}⟩ ≤ M / |A'|^2`. -/
private lemma iprod_conv_3ap_free_ub {M : ℕ} [NeZero M] (hodd : Odd M)
    {A' A'' : Finset (ZMod M)} (hA' : A'.Nonempty) (hA'' : A''.Nonempty) (hsub : A'' ⊆ A')
    (h3ap : ∀ a ∈ A', ∀ b ∈ A', ∀ c ∈ A', a + b = 2 * c → a = c) :
    iprod (conv (muSet A') (muSet A')) (muSet (A''.image ((2 : ZMod M) * ·))) ≤
      (M : ℝ) / ((A'.card : ℝ) ^ 2) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hA'c : (0 : ℝ) < A'.card := by exact_mod_cast hA'.card_pos
  have hA''c : (0 : ℝ) < A''.card := by exact_mod_cast hA''.card_pos
  have hmul2_inj : Function.Injective (fun z : ZMod M => (2 : ZMod M) * z) := by
    intro u v huv
    have h1 := congrArg (inv2 M * ·) huv
    simp only [← mul_assoc, inv2_mul_two hodd, one_mul] at h1
    exact h1
  set C : Finset (ZMod M) := A''.image ((2 : ZMod M) * ·)
  have hC_card : C.card = A''.card := Finset.card_image_of_injective A'' hmul2_inj
  have hsum_eq : iprod (conv (muSet A') (muSet A')) (muSet C) =
      ((M : ℝ) / ((A'.card : ℝ) ^ 2 * (A''.card : ℝ))) *
        ∑ c ∈ A'', ∑ a ∈ A', if (2 : ZMod M) * c - a ∈ A' then (1 : ℝ) else 0 := by
    unfold iprod conv avg muSet
    have h1 : ∀ z : ZMod M,
        ((∑ a : ZMod M, (if a ∈ A' then (M : ℝ) / (A'.card : ℝ) else 0) *
            (if z - a ∈ A' then (M : ℝ) / (A'.card : ℝ) else 0)) / (M : ℝ)) *
          (if z ∈ C then (M : ℝ) / (C.card : ℝ) else 0) =
        if z ∈ C then ((M : ℝ) ^ 2 / ((A'.card : ℝ) ^ 2 * (A''.card : ℝ))) *
          ∑ a ∈ A', (if z - a ∈ A' then (1 : ℝ) else 0) else 0 := by
      intro z
      by_cases hz : z ∈ C
      · simp only [hz, ↓reduceIte, hC_card]
        have hin : ∑ a : ZMod M, (if a ∈ A' then (M : ℝ) / (A'.card : ℝ) else 0) *
            (if z - a ∈ A' then (M : ℝ) / (A'.card : ℝ) else 0) =
            ((M : ℝ) / (A'.card : ℝ)) ^ 2 * ∑ a ∈ A', (if z - a ∈ A' then (1 : ℝ) else 0) := by
          have hpt : ∀ a : ZMod M, (if a ∈ A' then (M : ℝ) / (A'.card : ℝ) else 0) *
              (if z - a ∈ A' then (M : ℝ) / (A'.card : ℝ) else 0) =
              if a ∈ A' then ((M : ℝ) / (A'.card : ℝ)) ^ 2 * (if z - a ∈ A' then (1 : ℝ) else 0)
              else 0 := fun a => by split_ifs <;> ring
          simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        rw [hin]; field_simp
      · simp [hz]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    rw [Finset.sum_image (fun u _ v _ huv => hmul2_inj huv)]
    field_simp
  rw [hsum_eq]
  have hinner : ∀ c ∈ A'', (∑ a ∈ A', if (2 : ZMod M) * c - a ∈ A' then (1 : ℝ) else 0) ≤ 1 := by
    intro c hc
    have hcA' : c ∈ A' := hsub hc
    have hpt : ∀ a ∈ A', (if (2 : ZMod M) * c - a ∈ A' then (1 : ℝ) else 0) ≤
        if a = c then (1 : ℝ) else 0 := by
      intro a ha
      by_cases hmem : (2 : ZMod M) * c - a ∈ A'
      · have heq : a = c := h3ap a ha ((2 : ZMod M) * c - a) hmem c hcA' (by ring)
        simp only [hmem, ↓reduceIte]
        rw [heq]; simp only [↓reduceIte, le_rfl]
      · simp only [hmem, ↓reduceIte]; split_ifs <;> norm_num
    calc ∑ a ∈ A', (if (2 : ZMod M) * c - a ∈ A' then (1 : ℝ) else 0)
        ≤ ∑ a ∈ A', (if a = c then (1 : ℝ) else 0) := Finset.sum_le_sum hpt
      _ = 1 := by simp [hcA']
  have houter : (∑ c ∈ A'', ∑ a ∈ A', if (2 : ZMod M) * c - a ∈ A' then (1 : ℝ) else 0) ≤
      (A''.card : ℝ) := by
    calc ∑ c ∈ A'', ∑ a ∈ A', (if (2 : ZMod M) * c - a ∈ A' then (1 : ℝ) else 0)
        ≤ ∑ _c ∈ A'', (1 : ℝ) := Finset.sum_le_sum hinner
      _ = (A''.card : ℝ) := by simp
  have hmul := mul_le_mul_of_nonneg_left houter
    (div_nonneg (le_of_lt hM) (mul_nonneg (sq_nonneg (A'.card : ℝ)) (le_of_lt hA''c)))
  have hcan : (M : ℝ) / ((A'.card : ℝ) ^ 2 * (A''.card : ℝ)) * (A''.card : ℝ) =
      (M : ℝ) / ((A'.card : ℝ) ^ 2) := by field_simp
  linarith only [hmul, hcan]

/-- Lower bound `(1/2) * (M / |B'|) ≤ ⟨μ_{A'} ∗ μ_{A'}, μ_{2 · (A' ∩ B'')}⟩` from Theorem 14. -/
private lemma km_iprod_lb_from_t14 {M : ℕ} [NeZero M] (hodd : Odd M)
    {B' B'' B''' B'''' : BohrSet M} {A' : Finset (ZMod M)} {α₀ : ℝ} {p20 pmax : ℕ}
    (hα₀_pos : 0 < α₀)
    (hp20_eq : p20 = 4 * max 1 (Nat.ceil (Real.log (2 / ((1 / 2 : ℝ) * α₀)))))
    (hpmax_ge : 408 * (p20 + 3) ≤ pmax)
    (hB'_reg : B'.Regular) (hB''_reg : B''.Regular)
    (hB''_sub : B''.carrier ⊆ B'.ball (α₀ / (100000 * (B'.rk : ℝ))))
    (hB'''_sub : B'''.carrier ⊆ B''.ball (1 / (800 * (B''.rk : ℝ))))
    (hB''''_sub : B''''.carrier ⊆ B'''.carrier)
    (hA'_B' : A' ⊆ B'.carrier) (hA'_ne : A'.Nonempty)
    (hA'_dens : (1 / 2 : ℝ) * α₀ ≤ (A'.card : ℝ) / (B'.carrier.card : ℝ))
    (hA''_dens : (1 / 2 : ℝ) * α₀ ≤ ((A' ∩ B''.carrier).card : ℝ) / (B''.carrier.card : ℝ))
    (hlp_lt : iprod (conv (dconv (muSet B'''.mulTwo.carrier) (muSet B'''.mulTwo.carrier))
                          (dconv (muSet B''''.mulTwo.carrier) (muSet B''''.mulTwo.carrier)))
      (fun z => (dconv (muSet A') (muSet A') z) ^ pmax) <
      ((1 + 1 / 32 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ))) ^ pmax) :
    (1 / 2 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ)) ≤
      iprod (conv (muSet A') (muSet A')) (muSet ((A' ∩ B''.carrier).image ((2 : ZMod M) * ·))) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hB'c : (0 : ℝ) < B'.carrier.card := by exact_mod_cast B'.carrier_nonempty.card_pos
  have hB'rk_pos : (0 : ℝ) < B'.rk := by exact_mod_cast B'.rk_pos
  have hB''rk_pos : (0 : ℝ) < B''.rk := by exact_mod_cast B''.rk_pos
  have hp20_even : Even p20 := ⟨2 * max 1 (Nat.ceil (Real.log (2 / ((1 / 2 : ℝ) * α₀)))), by
    rw [hp20_eq]; ring⟩
  have hp20_ge2 : 2 ≤ p20 := by
    have : 1 ≤ max 1 (Nat.ceil (Real.log (2 / ((1 / 2 : ℝ) * α₀)))) := le_max_left 1 _
    omega
  set A'' : Finset (ZMod M) := A' ∩ B''.carrier
  have hA''_ne : A''.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : (A''.card : ℝ) / (B''.carrier.card : ℝ) = 0 := by simp [hemp]
    linarith only [hA''_dens, h0, hα₀_pos]
  set B_mid : BohrSet M := B''.mulTwo
  have hB_mid_reg : B_mid.Regular := B''.regular_mulTwo hodd hB''_reg
  have hB_mid_rk : B_mid.rk = B''.rk := B''.rk_mulTwo hodd
  have hmul2_inj : Function.Injective (fun z : ZMod M => (2 : ZMod M) * z) := by
    intro u v huv
    have h1 := congrArg (inv2 M * ·) huv
    simp only [← mul_assoc, inv2_mul_two hodd, one_mul] at h1
    exact h1
  set C : Finset (ZMod M) := A''.image ((2 : ZMod M) * ·)
  have hC_ne : C.Nonempty := hA''_ne.image _
  have hC_card : C.card = A''.card := Finset.card_image_of_injective A'' hmul2_inj
  have hB_mid_card : B_mid.carrier.card = B''.carrier.card := B''.card_mulTwo_ball hodd 1
  have hC_sub_mid : C ⊆ B_mid.carrier := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    change (2 : ZMod M) * w ∈ B''.mulTwo.ball 1
    rw [B''.mem_mulTwo_ball_iff 1, ← mul_assoc, inv2_mul_two hodd, one_mul]
    exact (Finset.mem_inter.mp hw).2
  set r₂ : ℝ := α₀ / (100000 * (B'.rk : ℝ))
  have hr₂_pos : 0 < r₂ := div_pos hα₀_pos (mul_pos (by norm_num) hB'rk_pos)
  have hB_mid_in_B' : B_mid.carrier ⊆ B'.ball (2 * r₂) := by
    intro z hz
    change z ∈ B''.mulTwo.ball 1 at hz
    rw [B''.mem_mulTwo_ball_iff 1] at hz
    have hw : inv2 M * z ∈ B'.ball r₂ := hB''_sub hz
    have hadd := B'.add_mem_ball hw hw
    have heq1 : inv2 M * z + inv2 M * z = z := by
      calc inv2 M * z + inv2 M * z = ((2 : ZMod M) * inv2 M) * z := by ring
        _ = 1 * z := by rw [two_mul_inv2 hodd]
        _ = z := one_mul z
    have heq2 : r₂ + r₂ = 2 * r₂ := by ring
    rwa [heq1, heq2] at hadd
  have hA'_dens_nn : 0 ≤ (A'.card : ℝ) / (B'.carrier.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (le_of_lt hB'c)
  have h2r₂_le18 : 2 * r₂ ≤ ((A'.card : ℝ) / (B'.carrier.card : ℝ)) / (20000 * (B'.rk : ℝ)) := by
    have h1 : 2 * r₂ = ((1 / 2 : ℝ) * α₀) / (25000 * (B'.rk : ℝ)) := by simp only [r₂]; ring
    rw [h1]
    exact le_trans
      (div_le_div_of_nonneg_right hA'_dens (le_of_lt (mul_pos (by norm_num) hB'rk_pos)))
      (div_le_div_of_nonneg_left hA'_dens_nn (mul_pos (by norm_num) hB'rk_pos)
        (by linarith only [hB'rk_pos]))
  have h2r₂_le20 : 2 * r₂ ≤ ((A'.card : ℝ) / (B'.carrier.card : ℝ)) / (4800 * (B'.rk : ℝ)) :=
    le_trans h2r₂_le18 (div_le_div_of_nonneg_left hA'_dens_nn (mul_pos (by norm_num) hB'rk_pos)
      (by linarith only [hB'rk_pos]))
  by_contra hlt; push Not at hlt
  have hC_dens : (1 / 2 : ℝ) * α₀ ≤ (C.card : ℝ) / (B_mid.carrier.card : ℝ) := by
    rwa [hC_card, hB_mid_card]
  have hp20_norm := prop20_holder_lifting hB'_reg hA'_ne hA'_B' B_mid.carrier_nonempty hC_ne
    hC_sub_mid (mul_pos (by norm_num) hr₂_pos) h2r₂_le20
    (Finset.Subset.trans hC_sub_mid hB_mid_in_B') (mul_pos (by norm_num) hα₀_pos) hC_dens hlt
  rw [← hp20_eq] at hp20_norm
  set r₃ : ℝ := 1 / (800 * (B''.rk : ℝ))
  have hr₃_pos : 0 < r₃ := div_pos (by norm_num) (mul_pos (by norm_num) hB''rk_pos)
  have hB'''_mid : B'''.mulTwo.carrier ⊆ B_mid.ball r₃ := by
    intro z hz; change z ∈ B'''.mulTwo.ball 1 at hz
    rw [B'''.mem_mulTwo_ball_iff 1] at hz
    rw [B''.mem_mulTwo_ball_iff r₃]
    exact hB'''_sub hz
  have hB''''_mid : B''''.mulTwo.carrier ⊆ B_mid.ball r₃ := by
    intro z hz; change z ∈ B''''.mulTwo.ball 1 at hz
    rw [B''''.mem_mulTwo_ball_iff 1] at hz
    rw [B''.mem_mulTwo_ball_iff r₃]
    exact hB'''_sub (hB''''_sub hz)
  have h4r₃ : 4 * r₃ ≤ 1 / (200 * (B_mid.rk : ℝ)) := by
    rw [hB_mid_rk]; simp only [r₃]
    have heq : 4 * (1 / (800 * (B''.rk : ℝ))) = 1 / (200 * (B''.rk : ℝ)) := by field_simp; ring
    exact le_of_eq heq
  set f' : ZMod M → ℝ := fun y => muSet A' y - muSet B'.carrier y
  have hp19 := prop19_bohr_conv_to_dconv hB_mid_reg B'''.mulTwo.carrier_nonempty
    B''''.mulTwo.carrier_nonempty hr₃_pos h4r₃ hB'''_mid hB''''_mid hp20_even f'
  set ν : ZMod M → ℝ := conv (dconv (muSet B'''.mulTwo.carrier) (muSet B'''.mulTwo.carrier))
    (dconv (muSet B''''.mulTwo.carrier) (muSet B''''.mulTwo.carrier))
  have h8_norm : ((1 / 8 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ))) ^ p20 ≤
      iprod ν (fun z => |dconv f' f' z| ^ p20) := by
    have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ p20 := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ p20 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hhalf : ((1 / 8 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ))) ^ p20 * 2 ≤
        ((1 / 4 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ))) ^ p20 := by
      have hmul := mul_le_mul_of_nonneg_left h2_le
        (pow_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1 / 8 by norm_num)
          (div_nonneg (le_of_lt hM) (le_of_lt hB'c))) p20)
      have heq : ((1 / 8 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ))) ^ p20 * (2 : ℝ) ^ p20 =
          ((1 / 4 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ))) ^ p20 := by
        rw [← mul_pow]; exact congrArg (· ^ p20) (by ring)
      linarith only [hmul, heq]
    have hstep : ((1 / 8 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ))) ^ p20 * 2 ≤
        2 * iprod ν (fun z => |dconv f' f' z| ^ p20) :=
      le_trans hhalf (le_trans hp20_norm hp19)
    linarith only [hstep]
  have hν_nn : ∀ z, 0 ≤ ν z :=
    conv_nonneg (dconv_nonneg (muSet_nonneg _) (muSet_nonneg _))
      (dconv_nonneg (muSet_nonneg _) (muSet_nonneg _))
  have hν_avg : avg ν = 1 := by
    rw [avg_conv, avg_dconv, avg_dconv, avg_muSet B'''.mulTwo.carrier_nonempty,
      avg_muSet B''''.mulTwo.carrier_nonempty]; norm_num
  have hν_sp : SpecNonneg ν :=
    specNonneg_conv (specNonneg_dconv_self _) (specNonneg_dconv_self _)
  have hν_supp : ∀ z, ν z ≠ 0 → z ∈ B'.ball (2 * r₂) := by
    intro z hz
    apply hB_mid_in_B'
    have hd_supp : ∀ (S : Finset (ZMod M)), S ⊆ B_mid.ball r₃ →
        ∀ y, dconv (muSet S) (muSet S) y ≠ 0 → y ∈ B_mid.ball (2 * r₃) := by
      intro S hS y hy
      have hex : ∃ a : ZMod M, muSet S a * muSet S (a - y) ≠ 0 := by
        by_contra hall; push Not at hall
        apply hy; rw [dconv_eq_avg_sub]; unfold avg; simp [hall]
      rcases hex with ⟨a, ha⟩
      have ha1 : a ∈ S := by by_contra h; simp [muSet, h] at ha
      have ha2 : a - y ∈ S := by by_contra h; simp [muSet, h] at ha
      have hsub := B_mid.sub_mem_ball (hS ha1) (hS ha2)
      rwa [show a - (a - y) = y by ring, show r₃ + r₃ = 2 * r₃ by ring] at hsub
    have hex : ∃ y : ZMod M, dconv (muSet B'''.mulTwo.carrier) (muSet B'''.mulTwo.carrier) y *
        dconv (muSet B''''.mulTwo.carrier) (muSet B''''.mulTwo.carrier) (z - y) ≠ 0 := by
      by_contra hall; push Not at hall; apply hz; unfold ν conv avg; simp [hall]
    rcases hex with ⟨y, hy⟩
    have hadd := B_mid.add_mem_ball (hd_supp _ hB'''_mid y (left_ne_zero_of_mul hy))
      (hd_supp _ hB''''_mid (z - y) (right_ne_zero_of_mul hy))
    rw [show y + (z - y) = z by ring, show 2 * r₃ + 2 * r₃ = 4 * r₃ by ring] at hadd
    have h4r₃_le1 : 4 * r₃ ≤ 1 := by
      have h1 : (1 : ℝ) ≤ B_mid.rk := by exact_mod_cast B_mid.rk_pos
      exact le_trans h4r₃ ((div_le_one (by linarith only [h1])).mpr (by linarith only [h1]))
    exact B_mid.ball_mono h4r₃_le1 hadd
  obtain ⟨p', hp'_ge1, hp'_le, hunb⟩ := prop18_bohr_unbalancing hB'_reg hA'_ne hA'_B'
    hν_nn hν_avg hν_sp (mul_pos (by norm_num) hr₂_pos) h2r₂_le18 hν_supp hp20_ge2 h8_norm
  have hlift := lp_mono_avg hν_nn hν_avg (dconv_nonneg (muSet_nonneg A') (muSet_nonneg A'))
    (mul_pos (by norm_num) (div_pos hM hB'c)) hp'_ge1 (le_trans hp'_le hpmax_ge) hunb
  exact not_le_of_gt hlp_lt hlift

/-- Kelley-Meka bound in `ZMod M` (odd `M`): 3-AP-free sets satisfy `M ≤ exp(C_km * L(α)^23)`. -/
private lemma kelley_meka_zmod :
    ∃ C_km : ℝ, 0 < C_km ∧
      ∀ (M : ℕ) [NeZero M], Odd M →
        ∀ (A : Finset (ZMod M)), A.Nonempty →
          (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b = 2 * c → a = c) →
          (M : ℝ) ≤ Real.exp (C_km * (Lval ((A.card : ℝ) / (M : ℝ))) ^ 23) := by
  have hC_pos : 0 < kmConst := by
    unfold kmConst kmK4 kmK3 kmK2 kmK1; positivity
  refine ⟨kmConst, hC_pos, ?_⟩
  intro M _ hodd A hA h3ap
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set α₀ : ℝ := (A.card : ℝ) / (M : ℝ)
  have hα₀_pos : 0 < α₀ := div_pos hAc hM
  have hα₀_le1 : α₀ ≤ 1 := by
    rw [div_le_one hM]
    have : A.card ≤ M := by
      calc A.card ≤ (Finset.univ : Finset (ZMod M)).card := Finset.card_le_univ A
        _ = M := ZMod.card M
    exact_mod_cast this
  have hL₀_ge2 : 2 ≤ Lval α₀ := Lval_ge_two hα₀_pos hα₀_le1
  obtain ⟨p20, hp20_eq⟩ :
      ∃ p20 : ℕ, p20 = 4 * max 1 (Nat.ceil (Real.log (2 / ((1 / 2 : ℝ) * α₀)))) := ⟨_, rfl⟩
  obtain ⟨pmax, hpmax_eq⟩ : ∃ pmax : ℕ, pmax = 408 * (p20 + 3) := ⟨_, rfl⟩
  have hpmax_ge1 : 1 ≤ pmax := by omega
  obtain ⟨B', B'', B''', B'''', x, A', hB'_reg, hB''_reg, _, _,
      hB'ρ2, hB'_rk_D, hB'_log_T, _, hB''_sub, hB'''_sub, hB''''_sub,
      hA'_sub, hA'_dens, hA''_dens, hlp_lt⟩ :=
    theorem14_kelley_meka_bohr hodd A hA hpmax_ge1
  have hA'_B' : A' ⊆ B'.carrier := Finset.Subset.trans hA'_sub Finset.inter_subset_right
  have hB'c : (0 : ℝ) < B'.carrier.card := by exact_mod_cast B'.carrier_nonempty.card_pos
  have hA'_ne : A'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : (A'.card : ℝ) / (B'.carrier.card : ℝ) = 0 := by simp [hemp]
    linarith only [hA'_dens, h0, hα₀_pos]
  have hA''_ne : (A' ∩ B''.carrier).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : ((A' ∩ B''.carrier).card : ℝ) / (B''.carrier.card : ℝ) = 0 := by simp [hemp]
    linarith only [hA''_dens, h0, hα₀_pos]
  have hiprod_lb := km_iprod_lb_from_t14 hodd hα₀_pos hp20_eq (le_of_eq hpmax_eq.symm)
    hB'_reg hB''_reg hB''_sub hB'''_sub hB''''_sub hA'_B' hA'_ne hA'_dens hA''_dens hlp_lt
  have hA'_3ap : ∀ a ∈ A', ∀ b ∈ A', ∀ c ∈ A', a + b = 2 * c → a = c := by
    intro a ha b hb c hc heq
    rcases Finset.mem_image.mp (Finset.mem_inter.mp (hA'_sub ha)).1 with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp (hA'_sub hb)).1 with ⟨b₀, hb₀, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp (hA'_sub hc)).1 with ⟨c₀, hc₀, rfl⟩
    have heq₀ : a₀ + b₀ = 2 * c₀ := by linear_combination heq
    rw [h3ap a₀ ha₀ b₀ hb₀ c₀ hc₀ heq₀]
  have hiprod_ub := iprod_conv_3ap_free_ub hodd hA'_ne hA''_ne Finset.inter_subset_left hA'_3ap
  have hB'_card_ub : (B'.carrier.card : ℝ) ≤ 8 / α₀ ^ 2 := by
    have hA'c : (0 : ℝ) < A'.card := by exact_mod_cast hA'_ne.card_pos
    have hcomb : (1 / 2 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ)) ≤ (M : ℝ) / ((A'.card : ℝ) ^ 2) :=
      le_trans hiprod_lb hiprod_ub
    have hA'sq : (A'.card : ℝ) ^ 2 ≤ 2 * (B'.carrier.card : ℝ) := by
      have h1 : (M : ℝ) / (2 * (B'.carrier.card : ℝ)) ≤ (M : ℝ) / ((A'.card : ℝ) ^ 2) := by
        linarith only [hcomb, show (1 / 2 : ℝ) * ((M : ℝ) / (B'.carrier.card : ℝ)) =
          (M : ℝ) / (2 * (B'.carrier.card : ℝ)) by ring]
      rw [div_le_div_iff₀ (mul_pos (by norm_num) hB'c) (sq_pos_of_pos hA'c)] at h1
      nlinarith only [h1, hM]
    have hA'lb : (1 / 2 : ℝ) * α₀ * (B'.carrier.card : ℝ) ≤ (A'.card : ℝ) :=
      (le_div_iff₀ hB'c).mp hA'_dens
    have hsq_lb : ((1 / 2 : ℝ) * α₀ * (B'.carrier.card : ℝ)) ^ 2 ≤ 2 * (B'.carrier.card : ℝ) :=
      le_trans (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (le_of_lt hα₀_pos)) (le_of_lt hB'c)) hA'lb 2) hA'sq
    have hB'mul : α₀ ^ 2 * (B'.carrier.card : ℝ) ≤ 8 := by
      have : ((1 / 2 : ℝ) * α₀ * (B'.carrier.card : ℝ)) ^ 2 =
          (1 / 4 : ℝ) * (α₀ ^ 2 * (B'.carrier.card : ℝ)) * (B'.carrier.card : ℝ) := by ring
      nlinarith only [hsq_lb, this, hB'c]
    rw [le_div_iff₀ (sq_pos_of_pos hα₀_pos)]
    linarith only [hB'mul]
  have hbohr_lb := bohr_card_ge_univ B' hB'ρ2
  have hB'ρ_pos : 0 < B'.ρ := B'.hρ
  have hM_le : (M : ℝ) ≤ (8 / α₀ ^ 2) * (10 / B'.ρ) ^ (2 * B'.Γ.card) := by
    have h1 : (B'.ρ / 10) ^ (2 * B'.Γ.card) * (M : ℝ) ≤ 8 / α₀ ^ 2 :=
      le_trans hbohr_lb hB'_card_ub
    have hmul := mul_le_mul_of_nonneg_left h1
      (pow_nonneg (div_nonneg (show (0 : ℝ) ≤ 10 by norm_num) (le_of_lt hB'ρ_pos)) (2 * B'.Γ.card))
    have hcan : (10 / B'.ρ) ^ (2 * B'.Γ.card) * ((B'.ρ / 10) ^ (2 * B'.Γ.card) * (M : ℝ)) =
        (M : ℝ) := by
      rw [← mul_assoc, ← mul_pow, show (10 / B'.ρ) * (B'.ρ / 10) = 1 by field_simp,
        one_pow, one_mul]
    linarith only [hmul, hcan, show (10 / B'.ρ) ^ (2 * B'.Γ.card) * (8 / α₀ ^ 2) =
      (8 / α₀ ^ 2) * (10 / B'.ρ) ^ (2 * B'.Γ.card) by ring]
  have h8α_exp : 8 / α₀ ^ 2 ≤ Real.exp (3 * Lval α₀) := by
    have h2α : 2 / α₀ ≤ Real.exp (Lval α₀) := by
      rw [← Real.log_le_iff_le_exp (div_pos (by norm_num) hα₀_pos)]
      unfold Lval; linarith
    have h2e : (2 : ℝ) ≤ Real.exp (Lval α₀) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      exact le_trans h1 (Real.exp_le_exp.mpr (by linarith only [hL₀_ge2]))
    calc 8 / α₀ ^ 2 = 2 * (2 / α₀) ^ 2 := by ring
      _ ≤ Real.exp (Lval α₀) * (Real.exp (Lval α₀)) ^ 2 :=
          mul_le_mul h2e (pow_le_pow_left₀ (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
            (le_of_lt hα₀_pos)) h2α 2) (sq_nonneg _) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (3 * Lval α₀) := by rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h10ρ_exp : (10 / B'.ρ) ^ (2 * B'.Γ.card) ≤
      Real.exp (2 * (B'.rk : ℝ) * (2 + Real.log (2 / B'.ρ))) := by
    have h5e : (5 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h2 : (5 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
      have h3 : (2.7 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      have h4 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
      linarith only [h2, h3, h4]
    have hbase : 10 / B'.ρ ≤ Real.exp (2 + Real.log (2 / B'.ρ)) := by
      rw [Real.exp_add, Real.exp_log (div_pos (by norm_num) hB'ρ_pos)]
      have hrew : 10 / B'.ρ = 5 * (2 / B'.ρ) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right h5e
        (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (le_of_lt hB'ρ_pos))
    have hlog_nn : 0 ≤ Real.log (2 / B'.ρ) := Real.log_nonneg ((one_le_div hB'ρ_pos).mpr hB'ρ2)
    have hΓ_le : (B'.Γ.card : ℝ) ≤ (B'.rk : ℝ) := by exact_mod_cast B'.card_le_rk
    calc (10 / B'.ρ) ^ (2 * B'.Γ.card)
        ≤ (Real.exp (2 + Real.log (2 / B'.ρ))) ^ (2 * B'.Γ.card) :=
          pow_le_pow_left₀ (div_nonneg (show (0 : ℝ) ≤ 10 by norm_num) (le_of_lt hB'ρ_pos)) hbase _
      _ = Real.exp (((2 * B'.Γ.card : ℕ) : ℝ) * (2 + Real.log (2 / B'.ρ))) := by
          rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (2 * (B'.rk : ℝ) * (2 + Real.log (2 / B'.ρ))) := by
          apply Real.exp_le_exp.mpr
          push_cast; nlinarith only [hΓ_le, hlog_nn]
  have hexp_le := km_exponent_bound hα₀_pos hα₀_le1 hB'ρ_pos hB'ρ2 hp20_eq
    (hpmax_eq ▸ hB'_rk_D) (hpmax_eq ▸ hB'_log_T)
  calc (M : ℝ) ≤ (8 / α₀ ^ 2) * (10 / B'.ρ) ^ (2 * B'.Γ.card) := hM_le
    _ ≤ Real.exp (3 * Lval α₀) * Real.exp (2 * (B'.rk : ℝ) * (2 + Real.log (2 / B'.ρ))) :=
        mul_le_mul h8α_exp h10ρ_exp
          (pow_nonneg (div_nonneg (show (0 : ℝ) ≤ 10 by norm_num) (le_of_lt hB'ρ_pos)) _)
          (le_of_lt (Real.exp_pos _))
    _ = Real.exp (3 * Lval α₀ + 2 * (B'.rk : ℝ) * (2 + Real.log (2 / B'.ρ))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (kmConst * (Lval α₀) ^ 23) := Real.exp_le_exp.mpr hexp_le

/-- Dyadic-block density decay for 3-AP-free subsets of `ℕ`. -/
private lemma dyadic_block_bound (A : Set ℕ)
    (hno3 : ¬ Boundless.Problems.Curated.ErdosArithmeticProgressions.HasAP A 3) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (· ∈ A)).card : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤
        1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
  classical
  obtain ⟨C_km, hC_pos, hKM⟩ := kelley_meka_zmod
  set thresh : ℝ := 4 * C_km * (6 : ℝ) ^ 23 * (Nat.factorial 24 : ℝ)
  set m₀ : ℕ := max 2 (Nat.ceil (Real.exp thresh))
  refine ⟨m₀, ?_⟩
  intro m hm
  have hm2 : 2 ≤ m := le_trans (le_max_left 2 _) hm
  have hm_exp : Real.exp thresh < ((m + 2 : ℕ) : ℝ) := by
    have h1 : Real.exp thresh ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right 2 _) hm)
    push_cast; linarith
  by_contra hgt; push Not at hgt
  set Sm : Finset ℕ := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (· ∈ A)
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hSm_ne : Sm.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : (Sm.card : ℝ) / ((2 ^ m : ℕ) : ℝ) = 0 := by simp [hemp]
    have hpos : 0 < 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by positivity
    linarith only [hgt, h0, hpos]
  set M : ℕ := 2 ^ (m + 2) + 1
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  have hodd : Odd M := ⟨2 ^ (m + 1), by simp only [M, pow_succ]; ring⟩
  set AZ : Finset (ZMod M) := Sm.image (Nat.cast : ℕ → ZMod M)
  have hcast_inj : Set.InjOn (Nat.cast : ℕ → ZMod M) (Sm : Set ℕ) := by
    intro a ha b hb hab
    have ha_lt : a < M := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1).2
      (by simp only [M, pow_succ]; omega)
    have hb_lt : b < M := lt_of_lt_of_le (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
      (by simp only [M, pow_succ]; omega)
    have h1 := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at h1
  have hAZ_ne : AZ.Nonempty := hSm_ne.image _
  have hAZ_card : AZ.card = Sm.card := Finset.card_image_of_injOn hcast_inj
  have hAZ_3ap : ∀ a ∈ AZ, ∀ b ∈ AZ, ∀ c ∈ AZ, a + b = 2 * c → a = c := by
    intro a ha b hb c hc heq
    rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
    have ha_lt : a₀ < 2 ^ (m + 1) := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha₀).1).2
    have hb_lt : b₀ < 2 ^ (m + 1) := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb₀).1).2
    have hc_lt : c₀ < 2 ^ (m + 1) := (Finset.mem_Ico.mp (Finset.mem_filter.mp hc₀).1).2
    have hsum_lt : a₀ + b₀ < M := by simp only [M, pow_succ]; omega
    have h2c_lt : 2 * c₀ < M := by simp only [M, pow_succ]; omega
    have hcast_eq : ((a₀ + b₀ : ℕ) : ZMod M) = ((2 * c₀ : ℕ) : ZMod M) := by push_cast; exact heq
    have hnat_eq : a₀ + b₀ = 2 * c₀ := by
      have hv := congrArg ZMod.val hcast_eq
      rwa [ZMod.val_natCast_of_lt hsum_lt, ZMod.val_natCast_of_lt h2c_lt] at hv
    have haA : a₀ ∈ A := (Finset.mem_filter.mp ha₀).2
    have hbA : b₀ ∈ A := (Finset.mem_filter.mp hb₀).2
    have hcA : c₀ ∈ A := (Finset.mem_filter.mp hc₀).2
    by_cases hne : a₀ = c₀
    · rw [hne]
    · exfalso; apply hno3
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · refine ⟨a₀, c₀ - a₀, by omega, ?_⟩
        intro i hi
        have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi_cases with rfl | rfl | rfl
        · simpa using haA
        · convert hcA using 1; omega
        · convert hbA using 1; omega
      · refine ⟨b₀, c₀ - b₀, by omega, ?_⟩
        intro i hi
        have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi_cases with rfl | rfl | rfl
        · simpa using hbA
        · convert hcA using 1; omega
        · convert haA using 1; omega
  have hkm := hKM M hodd AZ hAZ_ne hAZ_3ap
  rw [hAZ_card] at hkm
  set α : ℝ := (Sm.card : ℝ) / (M : ℝ)
  have hM_le5 : (M : ℝ) ≤ 5 * ((2 ^ m : ℕ) : ℝ) := by
    have h1 : M ≤ 5 * 2 ^ m := by
      simp only [M, pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    exact_mod_cast h1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hα_lb : 1 / (5 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) < α := by
    have h1 : ((2 ^ m : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) < (Sm.card : ℝ) := by
      have := (lt_div_iff₀ h2m_pos).mp hgt
      linarith only [this, show 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) * ((2 ^ m : ℕ) : ℝ) =
        ((2 ^ m : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) by ring]
    have h2 : (M : ℝ) / (5 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) < (Sm.card : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hM_le5
        (show 0 ≤ 5 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) by positivity)
      have hcan : 5 * ((2 ^ m : ℕ) : ℝ) / (5 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) =
          ((2 ^ m : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by field_simp
      linarith only [h1, hdiv, hcan]
    rw [div_lt_div_iff₀ (by positivity) hM_pos, one_mul]
    have h3 := (div_lt_iff₀
      (show 0 < 5 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) by positivity)).mp h2
    linarith only [h3]
  have hα_pos : 0 < α := lt_trans (by positivity) hα_lb
  set y : ℝ := Real.log ((m + 2 : ℕ) : ℝ)
  have hy_ge1 : 1 ≤ y := by
    have h4 : Real.exp 1 ≤ ((m + 2 : ℕ) : ℝ) := by
      have hcast : (4 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m + 2)
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h4
  have hL_le : Lval α ≤ 6 * y := by
    have h2α : 2 / α ≤ (((m + 2 : ℕ) : ℝ)) ^ 4 := by
      have hinv : 2 / α < 10 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
        rw [div_lt_iff₀ hα_pos]
        have hmul := mul_lt_mul_of_pos_left hα_lb
          (show 0 < 10 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) by positivity)
        have hcan : 10 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) *
            (1 / (5 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)))) = 2 := by field_simp; ring
        linarith only [hmul, hcan]
      have hm_r : (4 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m + 2)
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m + 1)
      have hsq : (10 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by nlinarith only [hm_r]
      have hmul1 : ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
        nlinarith only [hm_r, h1]
      have hmul2 := mul_le_mul hsq hmul1 (by positivity) (by positivity)
      have h2 : 10 * (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) ≤ (((m + 2 : ℕ) : ℝ)) ^ 4 := by
        linarith only [hmul2,
          show ((m + 2 : ℕ) : ℝ) ^ 2 * ((m + 2 : ℕ) : ℝ) ^ 2 = ((m + 2 : ℕ) : ℝ) ^ 4 by ring]
      linarith only [hinv, h2]
    have hlog : Real.log (2 / α) ≤ 4 * y := by
      have h1 := Real.log_le_log (div_pos (by norm_num) hα_pos) h2α
      rwa [Real.log_pow, show ((4 : ℕ) : ℝ) = 4 by norm_num] at h1
    unfold Lval; linarith only [hlog, hy_ge1]
  have hm_log_le : (m : ℝ) / 2 ≤ C_km * (6 : ℝ) ^ 23 * y ^ 23 := by
    have h2m_lt_M : (2 : ℝ) ^ m ≤ (M : ℝ) := by
      have h1 : 2 ^ m ≤ M := by simp only [M, pow_succ]; omega
      exact_mod_cast h1
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlogM : (m : ℝ) * Real.log 2 ≤ C_km * (Lval α) ^ 23 := by
      have h1 : Real.log ((2 : ℝ) ^ m) ≤ C_km * (Lval α) ^ 23 :=
        (Real.log_le_iff_le_exp (by positivity)).mpr (le_trans h2m_lt_M hkm)
      rwa [Real.log_pow] at h1
    have hL23 : (Lval α) ^ 23 ≤ (6 : ℝ) ^ 23 * y ^ 23 := by
      have hnn : 0 ≤ Lval α := by
        have hα_le1 : α ≤ 1 := by
          rw [div_le_one hM_pos]
          have : Sm.card ≤ M := by
            calc Sm.card ≤ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card :=
                  Finset.card_le_card (Finset.filter_subset _ _)
              _ ≤ 2 ^ (m + 1) := by rw [Nat.card_Ico]; exact Nat.sub_le _ _
              _ ≤ M := Nat.le_succ_of_le (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
          exact_mod_cast this
        linarith [Lval_ge_two hα_pos hα_le1]
      rw [← mul_pow]; exact pow_le_pow_left₀ hnn hL_le 23
    have h1 : (m : ℝ) / 2 ≤ (m : ℝ) * Real.log 2 := by
      nlinarith only [hlog2, Nat.cast_nonneg (α := ℝ) m]
    have h2 := mul_le_mul_of_nonneg_left hL23 (le_of_lt hC_pos)
    linarith only [h1, hlogM, h2,
      show C_km * ((6 : ℝ) ^ 23 * y ^ 23) = C_km * (6 : ℝ) ^ 23 * y ^ 23 by ring]
  have hy24 := Real.pow_div_factorial_le_exp y (by linarith only [hy_ge1]) 24
  rw [Real.exp_log (by positivity)] at hy24
  have hm2_le : ((m + 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have : m + 2 ≤ 2 * m := by omega
    exact_mod_cast this
  have hy23_le : y ^ 24 ≤ (Nat.factorial 24 : ℝ) * (2 * (m : ℝ)) := by
    have hfact_pos : (0 : ℝ) < (Nat.factorial 24 : ℝ) := by exact_mod_cast Nat.factorial_pos 24
    have h1 := (div_le_iff₀ hfact_pos).mp (le_trans hy24 hm2_le)
    linarith only [h1]
  have hy_le_thresh : y ≤ thresh := by
    have hy_pos : 0 < y := by linarith only [hy_ge1]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 : ((m : ℝ) / 2) * y ≤ C_km * (6 : ℝ) ^ 23 * y ^ 24 := by
      have hmul := mul_le_mul_of_nonneg_right hm_log_le (le_of_lt hy_pos)
      have heq : C_km * (6 : ℝ) ^ 23 * y ^ 23 * y = C_km * (6 : ℝ) ^ 23 * y ^ 24 := by ring
      linarith only [hmul, heq]
    have h2 : C_km * (6 : ℝ) ^ 23 * y ^ 24 ≤
        C_km * (6 : ℝ) ^ 23 * ((Nat.factorial 24 : ℝ) * (2 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hy23_le (by positivity)
    have h3 : ((m : ℝ) / 2) * y ≤ ((m : ℝ) / 2) * thresh := by
      have heq : C_km * (6 : ℝ) ^ 23 * ((Nat.factorial 24 : ℝ) * (2 * (m : ℝ))) =
          ((m : ℝ) / 2) * thresh := by simp only [thresh]; ring
      linarith only [h1, h2, heq]
    nlinarith only [h3, hm_pos]
  have hy_gt_thresh : thresh < y := (Real.lt_log_iff_exp_lt (by positivity)).mpr hm_exp
  linarith only [hy_le_thresh, hy_gt_thresh]

/-- Any 3-AP-free set `A ⊆ ℕ` has summable reciprocals `∑_{n ∈ A} 1/n < ∞`. -/
private lemma not_hasAP3_summable (A : Set ℕ)
    (hno3 : ¬ Boundless.Problems.Curated.ErdosArithmeticProgressions.HasAP A 3) :
    Summable (A.indicator fun n : ℕ => (1 : ℝ) / n) := by
  classical
  obtain ⟨m₀, hm₀⟩ := dyadic_block_bound A hno3
  set f : ℕ → ℝ := A.indicator (fun n : ℕ => (1 : ℝ) / n)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := by
    intro n; unfold f Set.indicator; split_ifs <;> positivity
  have hblock_le : ∀ m : ℕ, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n ≤
      (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (· ∈ A)).card : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    intro m
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hpt : ∀ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
        f n ≤ if n ∈ A then (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) else 0 := by
      intro n hn
      have hge : ((2 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      unfold f Set.indicator
      by_cases hA : n ∈ A
      · simp only [hA, ↓reduceIte]
        exact div_le_div_of_nonneg_left (by norm_num) h2m_pos hge
      · simp [hA]
    calc ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n
        ≤ ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
            (if n ∈ A then (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = (((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (· ∈ A)).card : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
  have hblock_le1 : ∀ m : ℕ, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n ≤ 1 := by
    intro m
    refine le_trans (hblock_le m) ?_
    rw [div_le_one (by positivity)]
    have hcard : ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (· ∈ A)).card ≤ 2 ^ m := by
      calc ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter (· ∈ A)).card
          ≤ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ m := by rw [Nat.card_Ico, pow_succ]; omega
    exact_mod_cast hcard
  have hdyadic_split : ∀ k : ℕ, ∑ i ∈ Finset.range (2 ^ k), f i =
      ∑ m ∈ Finset.range k, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Finset.sum_range_one, Finset.range_zero, Finset.sum_empty]
      unfold f Set.indicator; split_ifs <;> simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (Finset.sum_range_add_sum_Ico f (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))).symm
  have htele : ∀ k : ℕ, ∑ m ∈ Finset.range k,
      (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) ≤ 1 := by
    intro k
    have hEq : ∑ m ∈ Finset.range k, (1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))) =
        1 - 1 / ((k + 1 : ℕ) : ℝ) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hpart : 1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) =
            1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
          have hd : ((k + 2 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
          field_simp; linarith only [hd]
        linarith only [hpart]
    rw [hEq]
    have : 0 ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  apply summable_of_sum_range_le hf_nn (c := (m₀ : ℝ) + 1)
  intro N
  have hN_le : N ≤ 2 ^ N := le_of_lt Nat.lt_two_pow_self
  have h1 : ∑ i ∈ Finset.range N, f i ≤ ∑ i ∈ Finset.range (2 ^ N), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) (fun _ _ _ => hf_nn _)
  rw [hdyadic_split N] at h1
  have hterm : ∀ m ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n ≤
      (if m < m₀ then (1 : ℝ) else 0) + 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
    intro m _
    by_cases hlt : m < m₀
    · simp only [hlt, ↓reduceIte]
      have hpos : 0 ≤ 1 / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by positivity
      linarith only [hblock_le1 m, hpos]
    · simp only [hlt, ↓reduceIte, zero_add]
      exact le_trans (hblock_le m) (hm₀ m (Nat.le_of_not_lt hlt))
  have h2 := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at h2
  have hhead : ∑ m ∈ Finset.range N, (if m < m₀ then (1 : ℝ) else 0) ≤ (m₀ : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.range N).filter (· < m₀) ⊆ Finset.range m₀ :=
      fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
    have hcard : ((Finset.range N).filter (· < m₀)).card ≤ m₀ := by
      calc ((Finset.range N).filter (· < m₀)).card
          ≤ (Finset.range m₀).card := Finset.card_le_card hsub
        _ = m₀ := Finset.card_range m₀
    exact_mod_cast hcard
  linarith only [h1, h2, hhead, htele N]

end KelleyMekaProof

/-- Solution to `MATH-NT-AC-0002` (`regime-short-progressions`): every set of natural numbers
with divergent sum of reciprocals contains arithmetic progressions of length `k ≤ 3`. -/
theorem BR.solution :
    Boundless.Problems.Curated.ErdosArithmeticProgressions.ShortProgressions := by
  intro A hDiv k hk
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact ⟨0, 1, by omega, fun i hi => by omega⟩
  · have hne : ∃ a ∈ A, 0 < a := by
      by_contra hall; push Not at hall
      apply hDiv
      apply summable_of_sum_range_le (c := 0)
      · intro n; unfold Set.indicator; split_ifs <;> positivity
      · intro N
        have hzero : ∀ i ∈ Finset.range N, A.indicator (fun n : ℕ => (1 : ℝ) / n) i = 0 := by
          intro i _
          unfold Set.indicator
          by_cases hi : i ∈ A
          · have hi0 : i = 0 := Nat.eq_zero_of_le_zero (hall i hi)
            simp [hi0]
          · simp [hi]
        rw [Finset.sum_eq_zero hzero]
    rcases hne with ⟨a, ha, _⟩
    refine ⟨a, 1, by omega, ?_⟩
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simpa using ha
  · have htwo : ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ a < b := by
      by_contra hall; push Not at hall
      apply hDiv
      apply summable_of_sum_range_le (c := 1)
      · intro n; unfold Set.indicator; split_ifs <;> positivity
      · intro N
        by_cases hex : ∃ a ∈ A, 0 < a
        · rcases hex with ⟨a₀, ha₀, ha₀_pos⟩
          have hpt : ∀ i ∈ Finset.range N,
              A.indicator (fun n : ℕ => (1 : ℝ) / n) i ≤ if i = a₀ then (1 : ℝ) else 0 := by
            intro i _
            unfold Set.indicator
            by_cases hi : i ∈ A
            · have hi_eq : i = a₀ := by
                have h1 := hall i a₀ hi ha₀
                have h2 := hall a₀ i ha₀ hi
                omega
              simp only [hi, ↓reduceIte]
              rw [hi_eq]; simp only [↓reduceIte]
              have ha₀_r : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀_pos
              exact (div_le_one (by linarith only [ha₀_r])).mpr ha₀_r
            · simp [hi]; split_ifs <;> norm_num
          calc ∑ i ∈ Finset.range N, A.indicator (fun n : ℕ => (1 : ℝ) / n) i
              ≤ ∑ i ∈ Finset.range N, (if i = a₀ then (1 : ℝ) else 0) := Finset.sum_le_sum hpt
            _ ≤ 1 := by by_cases hmem : a₀ ∈ Finset.range N <;> simp [hmem]
        · push Not at hex
          have hzero : ∀ i ∈ Finset.range N, A.indicator (fun n : ℕ => (1 : ℝ) / n) i = 0 := by
            intro i _; unfold Set.indicator
            by_cases hi : i ∈ A
            · have hi0 : i = 0 := Nat.eq_zero_of_le_zero (hex i hi)
              simp [hi0]
            · simp [hi]
          rw [Finset.sum_eq_zero hzero]; norm_num
    rcases htwo with ⟨a, b, ha, hb, hab⟩
    refine ⟨a, b - a, by omega, ?_⟩
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · simpa using ha
    · convert hb using 1; omega
  · by_contra hno3
    exact hDiv (KelleyMekaProof.not_hasAP3_summable A hno3)
