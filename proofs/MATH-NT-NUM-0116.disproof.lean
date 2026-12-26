import Boundless.Problems.Curated.GcdSumNearLinear
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

namespace Boundless.Problems.Curated.GcdSumNearLinear

open scoped BigOperators Nat.Prime

/-- If a prime divides a finite product of natural numbers, it divides one of the factors. -/
private lemma prime_dvd_finset_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ)
    (hdvd : q ∣ ∏ p ∈ S, p) : ∃ r ∈ S, q ∣ r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact (hq.not_dvd_one hdvd).elim
  | insert a T ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqT
    · exact ⟨a, Finset.mem_insert_self a T, hqa⟩
    · obtain ⟨r, hr, hqr⟩ := ih hqT
      exact ⟨r, Finset.mem_insert_of_mem hr, hqr⟩

/-- Product of a finite set of primes uniquely determines the set. -/
private lemma prod_inj_on_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (P.powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ hEq
  dsimp only at hEq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  ext q
  constructor
  · intro hq
    have hqP : q.Prime := hP q (hS₁ hq)
    have hdvd : q ∣ ∏ p ∈ S₂, p := by
      rw [← hEq]
      exact Finset.dvd_prod_of_mem _ hq
    obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod hqP S₂ hdvd
    have hrP : r.Prime := hP r (hS₂ hr)
    have heq : q = r := ((hrP.dvd_iff_eq hqP.ne_one).mp hqr).symm
    exact heq ▸ hr
  · intro hq
    have hqP : q.Prime := hP q (hS₂ hq)
    have hdvd : q ∣ ∏ p ∈ S₁, p := by
      rw [hEq]
      exact Finset.dvd_prod_of_mem _ hq
    obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod hqP S₁ hdvd
    have hrP : r.Prime := hP r (hS₁ hr)
    have heq : q = r := ((hrP.dvd_iff_eq hqP.ne_one).mp hqr).symm
    exact heq ▸ hr

/-- Exact multiplicative identity over subsets of a finite set of positive integers. -/
private lemma sum_powerset_inter_div_sqrt (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    ∑ S₁ ∈ P.powerset, ∑ S₂ ∈ P.powerset,
      ((∏ p ∈ S₁ ∩ S₂, (p : ℝ)) /
        (Real.sqrt (∏ p ∈ S₁, (p : ℝ)) * Real.sqrt (∏ p ∈ S₂, (p : ℝ)))) =
      (2 : ℝ) ^ P.card * ∏ p ∈ P, (1 + 1 / Real.sqrt (p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp
  | insert q Q hq ih =>
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (hP q (Finset.mem_insert_self q Q))
    have hQ : ∀ p ∈ Q, 0 < p := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have ih' := ih hQ
    have hdisj : Disjoint Q.powerset (Q.powerset.image (insert q)) := by
      rw [Finset.disjoint_left]
      intro S hS hSim
      rw [Finset.mem_image] at hSim
      rcases hSim with ⟨T, _, rfl⟩
      exact hq (Finset.mem_powerset.mp hS (Finset.mem_insert_self q T))
    have hinj : Set.InjOn (insert q) (Q.powerset : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ hEq
      have hq1 : q ∉ S₁ := fun h => hq (Finset.mem_powerset.mp hS₁ h)
      have hq2 : q ∉ S₂ := fun h => hq (Finset.mem_powerset.mp hS₂ h)
      ext x
      by_cases hx : x = q
      · subst hx; exact ⟨fun h => (hq1 h).elim, fun h => (hq2 h).elim⟩
      · have hmem : x ∈ insert q S₁ ↔ x ∈ insert q S₂ := by rw [hEq]
        simpa [Finset.mem_insert, hx] using hmem
    let term : Finset ℕ → Finset ℕ → ℝ := fun S₁ S₂ =>
      (∏ p ∈ S₁ ∩ S₂, (p : ℝ)) /
        (Real.sqrt (∏ p ∈ S₁, (p : ℝ)) * Real.sqrt (∏ p ∈ S₂, (p : ℝ)))
    have hprod_nonneg : ∀ S : Finset ℕ, 0 ≤ ∏ p ∈ S, (p : ℝ) := fun S =>
      Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
    have hsqrt_q_ne : Real.sqrt (q : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
    have hmul_sqrt : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) :=
      Real.mul_self_sqrt hq_pos.le
    have hterm_both : ∀ S₁ ∈ Q.powerset, ∀ S₂ ∈ Q.powerset,
        term (insert q S₁) (insert q S₂) = term S₁ S₂ := by
      intro S₁ hS₁ S₂ hS₂
      have hq1 : q ∉ S₁ := fun h => hq (Finset.mem_powerset.mp hS₁ h)
      have hq2 : q ∉ S₂ := fun h => hq (Finset.mem_powerset.mp hS₂ h)
      have hq12 : q ∉ S₁ ∩ S₂ := fun h => hq1 (Finset.mem_inter.mp h).1
      have hinter : insert q S₁ ∩ insert q S₂ = insert q (S₁ ∩ S₂) := by
        ext x; simp [Finset.mem_insert, Finset.mem_inter, or_and_left]
      dsimp only [term]
      rw [hinter, Finset.prod_insert hq12, Finset.prod_insert hq1, Finset.prod_insert hq2,
        Real.sqrt_mul hq_pos.le, Real.sqrt_mul hq_pos.le]
      have hden : Real.sqrt (q : ℝ) * Real.sqrt (∏ p ∈ S₁, (p : ℝ)) *
            (Real.sqrt (q : ℝ) * Real.sqrt (∏ p ∈ S₂, (p : ℝ))) =
          (q : ℝ) * (Real.sqrt (∏ p ∈ S₁, (p : ℝ)) * Real.sqrt (∏ p ∈ S₂, (p : ℝ))) := by
        calc
          Real.sqrt (q : ℝ) * Real.sqrt (∏ p ∈ S₁, (p : ℝ)) *
              (Real.sqrt (q : ℝ) * Real.sqrt (∏ p ∈ S₂, (p : ℝ)))
            = (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) *
                (Real.sqrt (∏ p ∈ S₁, (p : ℝ)) * Real.sqrt (∏ p ∈ S₂, (p : ℝ))) := by ring
          _ = (q : ℝ) * (Real.sqrt (∏ p ∈ S₁, (p : ℝ)) * Real.sqrt (∏ p ∈ S₂, (p : ℝ))) := by
                rw [hmul_sqrt]
      rw [hden, mul_div_mul_left _ _ (ne_of_gt hq_pos)]
    have hterm_left : ∀ S₁ ∈ Q.powerset, ∀ S₂ ∈ Q.powerset,
        term (insert q S₁) S₂ = (1 / Real.sqrt (q : ℝ)) * term S₁ S₂ := by
      intro S₁ hS₁ S₂ hS₂
      have hq1 : q ∉ S₁ := fun h => hq (Finset.mem_powerset.mp hS₁ h)
      have hq2 : q ∉ S₂ := fun h => hq (Finset.mem_powerset.mp hS₂ h)
      have hinter : insert q S₁ ∩ S₂ = S₁ ∩ S₂ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | h1, h2⟩
          · exact (hq2 h2).elim
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      dsimp only [term]
      rw [hinter, Finset.prod_insert hq1, Real.sqrt_mul hq_pos.le]
      ring
    have hterm_right : ∀ S₁ ∈ Q.powerset, ∀ S₂ ∈ Q.powerset,
        term S₁ (insert q S₂) = (1 / Real.sqrt (q : ℝ)) * term S₁ S₂ := by
      intro S₁ hS₁ S₂ hS₂
      have hq1 : q ∉ S₁ := fun h => hq (Finset.mem_powerset.mp hS₁ h)
      have hq2 : q ∉ S₂ := fun h => hq (Finset.mem_powerset.mp hS₂ h)
      have hinter : S₁ ∩ insert q S₂ = S₁ ∩ S₂ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, rfl | h2⟩
          · exact (hq1 h1).elim
          · exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
      dsimp only [term]
      rw [hinter, Finset.prod_insert hq2, Real.sqrt_mul hq_pos.le]
      ring
    change ∑ S₁ ∈ (insert q Q).powerset, ∑ S₂ ∈ (insert q Q).powerset, term S₁ S₂ = _
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hpart1 :
        ∑ S₁ ∈ Q.powerset, ∑ S₂ ∈ Q.powerset ∪ Q.powerset.image (insert q), term S₁ S₂ =
          (1 + 1 / Real.sqrt (q : ℝ)) * ∑ S₁ ∈ Q.powerset, ∑ S₂ ∈ Q.powerset, term S₁ S₂ := by
      calc
        ∑ S₁ ∈ Q.powerset, ∑ S₂ ∈ Q.powerset ∪ Q.powerset.image (insert q), term S₁ S₂
          = ∑ S₁ ∈ Q.powerset, (∑ S₂ ∈ Q.powerset, term S₁ S₂ +
              ∑ S₂ ∈ Q.powerset, term S₁ (insert q S₂)) := by
              refine Finset.sum_congr rfl (fun S₁ _ => ?_)
              rw [Finset.sum_union hdisj, Finset.sum_image hinj]
        _ = ∑ S₁ ∈ Q.powerset, (∑ S₂ ∈ Q.powerset, term S₁ S₂ +
              ∑ S₂ ∈ Q.powerset, (1 / Real.sqrt (q : ℝ)) * term S₁ S₂) := by
              refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
              congr 1
              exact Finset.sum_congr rfl (fun S₂ hS₂ => hterm_right S₁ hS₁ S₂ hS₂)
        _ = ∑ S₁ ∈ Q.powerset, ((1 + 1 / Real.sqrt (q : ℝ)) * ∑ S₂ ∈ Q.powerset, term S₁ S₂) := by
              refine Finset.sum_congr rfl (fun S₁ _ => ?_)
              rw [← Finset.mul_sum]; ring
        _ = (1 + 1 / Real.sqrt (q : ℝ)) * ∑ S₁ ∈ Q.powerset, ∑ S₂ ∈ Q.powerset, term S₁ S₂ := by
              rw [Finset.mul_sum]
    have hpart2 :
        ∑ S₁ ∈ Q.powerset, ∑ S₂ ∈ Q.powerset ∪ Q.powerset.image (insert q), term (insert q S₁) S₂ =
          (1 + 1 / Real.sqrt (q : ℝ)) * ∑ S₁ ∈ Q.powerset, ∑ S₂ ∈ Q.powerset, term S₁ S₂ := by
      calc
        ∑ S₁ ∈ Q.powerset, ∑ S₂ ∈ Q.powerset ∪ Q.powerset.image (insert q), term (insert q S₁) S₂
          = ∑ S₁ ∈ Q.powerset, (∑ S₂ ∈ Q.powerset, term (insert q S₁) S₂ +
              ∑ S₂ ∈ Q.powerset, term (insert q S₁) (insert q S₂)) := by
              refine Finset.sum_congr rfl (fun S₁ _ => ?_)
              rw [Finset.sum_union hdisj, Finset.sum_image hinj]
        _ = ∑ S₁ ∈ Q.powerset, (∑ S₂ ∈ Q.powerset, (1 / Real.sqrt (q : ℝ)) * term S₁ S₂ +
              ∑ S₂ ∈ Q.powerset, term S₁ S₂) := by
              refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
              congr 1
              · exact Finset.sum_congr rfl (fun S₂ hS₂ => hterm_left S₁ hS₁ S₂ hS₂)
              · exact Finset.sum_congr rfl (fun S₂ hS₂ => hterm_both S₁ hS₁ S₂ hS₂)
        _ = ∑ S₁ ∈ Q.powerset, ((1 + 1 / Real.sqrt (q : ℝ)) * ∑ S₂ ∈ Q.powerset, term S₁ S₂) := by
              refine Finset.sum_congr rfl (fun S₁ _ => ?_)
              rw [← Finset.mul_sum]; ring
        _ = (1 + 1 / Real.sqrt (q : ℝ)) * ∑ S₁ ∈ Q.powerset, ∑ S₂ ∈ Q.powerset, term S₁ S₂ := by
              rw [Finset.mul_sum]
    rw [hpart1, hpart2, ih', Finset.card_insert_of_notMem hq, Finset.prod_insert hq, pow_succ]
    ring

/-- Normalized GCD bilinear form on a finite set of positive integers. -/
private noncomputable def normGcdSum (S : Finset ℕ) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, ((Nat.gcd a b : ℝ) / (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)))

/-- Positive-semidefinite representation via Euler's totient identity `∑_{d ∣ g} φ(d) = g`. -/
private lemma normGcdSum_eq_totient_sq (M : ℕ) (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ∣ M) :
    normGcdSum S =
      ∑ d ∈ M.divisors, (Nat.totient d : ℝ) *
        (∑ a ∈ S.filter (fun a => d ∣ a), (1 / Real.sqrt (a : ℝ))) ^ 2 := by
  classical
  have hMne : M ≠ 0 := ne_of_gt hM
  have hterm : ∀ d ∈ M.divisors,
      (Nat.totient d : ℝ) *
        (∑ a ∈ S.filter (fun a => d ∣ a), (1 / Real.sqrt (a : ℝ))) ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S,
        if d ∣ a ∧ d ∣ b then
          (Nat.totient d : ℝ) / (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
        else 0 := by
    intro d _
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hda : d ∣ a
    · simp only [hda, ↓reduceIte, true_and]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hdb : d ∣ b
      · simp only [hdb, ↓reduceIte]; ring
      · simp only [hdb, ↓reduceIte]
    · simp only [hda, ↓reduceIte, false_and, Finset.sum_const_zero]
  symm
  calc
    ∑ d ∈ M.divisors, (Nat.totient d : ℝ) *
        (∑ a ∈ S.filter (fun a => d ∣ a), (1 / Real.sqrt (a : ℝ))) ^ 2
      = ∑ d ∈ M.divisors, ∑ a ∈ S, ∑ b ∈ S,
          if d ∣ a ∧ d ∣ b then
            (Nat.totient d : ℝ) / (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
          else 0 := Finset.sum_congr rfl hterm
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ d ∈ M.divisors,
          if d ∣ a ∧ d ∣ b then
            (Nat.totient d : ℝ) / (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))
          else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = normGcdSum S := by
      dsimp only [normGcdSum]
      refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos (hS a ha) hM
      have hg_ne : Nat.gcd a b ≠ 0 := ne_of_gt (Nat.gcd_pos_of_pos_left b ha_pos)
      have hfilt : M.divisors.filter (fun d => d ∣ a ∧ d ∣ b) = (Nat.gcd a b).divisors := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        exact ⟨fun h => ⟨h.2, hg_ne⟩, fun h => ⟨⟨dvd_trans h.1.1 (hS a ha), hMne⟩, h.1⟩⟩
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_div]
      have htot : ∑ d ∈ (Nat.gcd a b).divisors, (Nat.totient d : ℝ) = (Nat.gcd a b : ℝ) := by
        exact_mod_cast Nat.sum_totient (Nat.gcd a b)
      rw [htot]

/-- Dyadic Cauchy-Schwarz inequality for the normalized GCD sum. -/
private lemma normGcdSum_le_dyadic (M L : ℕ) (hM : 0 < M) (A : Finset ℕ)
    (hA_dvd : ∀ a ∈ A, a ∣ M) (hA_log : ∀ a ∈ A, Nat.log2 a < L) :
    normGcdSum A ≤
      (L : ℝ) * ∑ j ∈ Finset.range L, normGcdSum (A.filter (fun a => Nat.log2 a = j)) := by
  classical
  rw [normGcdSum_eq_totient_sq M hM A hA_dvd]
  have hpart_eq : ∀ j ∈ Finset.range L,
      normGcdSum (A.filter (fun a => Nat.log2 a = j)) =
        ∑ d ∈ M.divisors, (Nat.totient d : ℝ) *
          (∑ a ∈ (A.filter (fun a => Nat.log2 a = j)).filter (fun a => d ∣ a),
            (1 / Real.sqrt (a : ℝ))) ^ 2 := by
    intro j _
    exact normGcdSum_eq_totient_sq M hM _ (fun a ha => hA_dvd a (Finset.mem_filter.mp ha).1)
  rw [Finset.sum_congr rfl hpart_eq, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum (fun d _ => ?_)
  have hsplit :
      ∑ a ∈ A.filter (fun a => d ∣ a), (1 / Real.sqrt (a : ℝ)) =
        ∑ j ∈ Finset.range L,
          ∑ a ∈ (A.filter (fun a => Nat.log2 a = j)).filter (fun a => d ∣ a),
            (1 / Real.sqrt (a : ℝ)) := by
    have hbi : A.filter (fun a => d ∣ a) =
        (Finset.range L).biUnion (fun j => (A.filter (fun a => Nat.log2 a = j)).filter (fun a => d ∣ a)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨ha, hda⟩
        exact ⟨Nat.log2 a, hA_log a ha, ⟨ha, rfl⟩, hda⟩
      · rintro ⟨_, _, ⟨ha, _⟩, hda⟩
        exact ⟨ha, hda⟩
    rw [hbi, Finset.sum_biUnion]
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2
    exact hij (h1.symm.trans h2)
  rw [hsplit, ← Finset.mul_sum, ← mul_assoc, mul_comm (L : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range L)
    (f := fun j => ∑ a ∈ (A.filter (fun a => Nat.log2 a = j)).filter (fun a => d ∣ a),
      (1 / Real.sqrt (a : ℝ)))
  simpa [Finset.card_range] using hcs

/-- Elementary falling-factorial lower bound: `(n - m)^m ≤ m! * C(n, m)`. -/
private lemma sub_pow_le_descFactorial (n m : ℕ) : (n - m) ^ m ≤ n.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    have h1 : (n - (m + 1)) ^ m ≤ (n - m) ^ m := Nat.pow_le_pow_left (by omega) m
    have h2 : (n - (m + 1)) ^ m ≤ n.descFactorial m := le_trans h1 ih
    have h3 : n - (m + 1) ≤ n - m := by omega
    calc
      (n - (m + 1)) ^ m * (n - (m + 1)) ≤ n.descFactorial m * (n - m) :=
        Nat.mul_le_mul h2 h3
      _ = (n - m) * n.descFactorial m := Nat.mul_comm _ _

/-- Single-term binomial lower bound on `(1 + u)^n` for `u ≥ 0`. -/
private lemma binomial_term_le_one_add_pow (u : ℝ) (hu : 0 ≤ u) (n m : ℕ) (hmn : m ≤ n) :
    (((n - m : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) * u ^ m ≤ (1 + u) ^ n := by
  have h1 : (n.choose m : ℝ) * u ^ m ≤ (1 + u) ^ n := by
    rw [add_comm, add_pow]
    have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hnonneg : ∀ i ∈ Finset.range (n + 1), 0 ≤ u ^ i * (1 : ℝ) ^ (n - i) * (n.choose i : ℝ) :=
      fun i _ => by positivity
    have hle := Finset.single_le_sum hnonneg hmem
    simpa [mul_comm, mul_left_comm, mul_assoc] using hle
  have h2 : (((n - m : ℕ) : ℝ) ^ m) ≤ (m.factorial : ℝ) * (n.choose m : ℝ) := by
    have hnat : (n - m) ^ m ≤ m.factorial * n.choose m := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact sub_pow_le_descFactorial n m
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h3 : (((n - m : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) ≤ (n.choose m : ℝ) := by
    rw [div_le_iff₀ hfac_pos]
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg hu m)) h1

/-- Averaging over a finite partition: some nonempty part achieves at least the average. -/
private lemma exists_mem_ge_avg (L : ℕ) (f c : ℕ → ℝ) (val : ℝ)
    (hf0 : ∀ j ∈ Finset.range L, c j = 0 → f j = 0)
    (hc_nonneg : ∀ j ∈ Finset.range L, 0 ≤ c j)
    (hsum_pos : 0 < ∑ j ∈ Finset.range L, c j)
    (havg : (∑ j ∈ Finset.range L, c j) * val ≤ ∑ j ∈ Finset.range L, f j) :
    ∃ j ∈ Finset.range L, 0 < c j ∧ c j * val ≤ f j := by
  by_contra hno
  push Not at hno
  have hlt_or_eq : ∀ j ∈ Finset.range L, f j ≤ c j * val := by
    intro j hj
    rcases eq_or_lt_of_le (hc_nonneg j hj) with hc0 | hcpos
    · rw [← hc0, zero_mul, hf0 j hj hc0.symm]
    · exact le_of_lt (hno j hj hcpos)
  have hex_pos : ∃ j ∈ Finset.range L, 0 < c j := by
    by_contra hall
    push Not at hall
    have hz : ∑ j ∈ Finset.range L, c j = 0 :=
      Finset.sum_eq_zero (fun j hj => le_antisymm (hall j hj) (hc_nonneg j hj))
    linarith
  rcases hex_pos with ⟨j₀, hj₀, hcj₀⟩
  have hstrict : ∑ j ∈ Finset.range L, f j < ∑ j ∈ Finset.range L, c j * val :=
    Finset.sum_lt_sum hlt_or_eq ⟨j₀, hj₀, hno j₀ hj₀ hcj₀⟩
  rw [← Finset.sum_mul] at hstrict
  linarith

/-- Reindexing a `Finset ℕ` by `orderEmbOfFin` preserves linear and pairwise-gcd sums. -/
private lemma orderEmb_sums (B : Finset ℕ) :
    (∑ i : Fin B.card, (B.orderEmbOfFin rfl) i = ∑ a ∈ B, a) ∧
    (gcdSum (B.orderEmbOfFin rfl) = ∑ a ∈ B, ∑ b ∈ B, Nat.gcd a b) := by
  let e : Fin B.card ↪o ℕ := B.orderEmbOfFin rfl
  have hbij : (Finset.univ : Finset (Fin B.card)).image e = B := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    change a ∈ Set.range (B.orderEmbOfFin rfl) ↔ a ∈ (B : Set ℕ)
    rw [Finset.range_orderEmbOfFin B rfl]
  have hsum : ∑ i : Fin B.card, e i = ∑ a ∈ B, a := by
    have h := Finset.sum_image (f := id) (s := (Finset.univ : Finset (Fin B.card)))
      (g := e) (fun _ _ _ _ h => e.injective h)
    rw [hbij] at h
    exact h.symm
  have hgcd : gcdSum e = ∑ a ∈ B, ∑ b ∈ B, Nat.gcd a b := by
    dsimp only [gcdSum]
    have houter := Finset.sum_image (f := fun a => ∑ b ∈ B, Nat.gcd a b)
      (s := (Finset.univ : Finset (Fin B.card))) (g := e) (fun _ _ _ _ h => e.injective h)
    rw [hbij] at houter
    rw [houter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hinner := Finset.sum_image (f := fun b => Nat.gcd (e i) b)
      (s := (Finset.univ : Finset (Fin B.card))) (g := e) (fun _ _ _ _ h => e.injective h)
    rw [hbij] at hinner
    exact hinner.symm
  exact ⟨hsum, hgcd⟩

/-- Chebyshev-based polynomial lower bound of arbitrary degree `m` on `∏_{p ≤ T^4} (1 + 1/√p)`. -/
private lemma chebyshev_prod_lower_bound (T m : ℕ) (hT16 : 16 ≤ T) (hTm : 16 * m ≤ T) :
    (T : ℝ) ^ m / ((16 : ℝ) ^ m * (m.factorial : ℝ)) ≤
      ∏ p ∈ Nat.primesLE (T ^ 4), (1 + 1 / Real.sqrt (p : ℝ)) := by
  let X : ℕ := T ^ 4
  let P : Finset ℕ := Nat.primesLE X
  have hX4 : 4 ≤ X := by
    have : 16 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hT16 4
    omega
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hP_pos : ∀ p ∈ P, 0 < p := fun p hp => (hP_prime p hp).pos
  have hP_le : ∀ p ∈ P, p ≤ X := fun p hp => (Nat.mem_primesLE.mp hp).1
  have hP_card_eq : P.card = π X := by
    change (Nat.primesBelow (X + 1)).card = Nat.count Nat.Prime (X + 1)
    rw [Nat.primesBelow_eq_filter_range, Nat.count_eq_card_filter_range]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_lb : (T : ℝ) ^ 3 / 8 ≤ (P.card : ℝ) := by
    rw [hP_card_eq]
    have hcheb : (X : ℝ) * Real.log 2 / Real.log (X : ℝ) ≤ (π X : ℝ) :=
      Chebyshev.pi_ge_of_four_le hX4
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hX_cast : (X : ℝ) = (T : ℝ) ^ 4 := by simp [X]
    have hlogX_le : Real.log (X : ℝ) ≤ 4 * (T : ℝ) := by
      rw [hX_cast, Real.log_pow]
      have hlogT : Real.log (T : ℝ) ≤ (T : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos hT_pos) (by linarith)
      push_cast
      linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
    have hstep1 : (T : ℝ) ^ 3 / 8 ≤ (X : ℝ) * Real.log 2 / Real.log (X : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 8) hlogX_pos]
      have hmul1 : (T : ℝ) ^ 3 * Real.log (X : ℝ) ≤ (T : ℝ) ^ 3 * (4 * (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogX_le (by positivity)
      have hmul2 : (T : ℝ) ^ 4 * (1 / 2 : ℝ) ≤ (T : ℝ) ^ 4 * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
      calc
        (T : ℝ) ^ 3 * Real.log (X : ℝ) ≤ (T : ℝ) ^ 3 * (4 * (T : ℝ)) := hmul1
        _ = 8 * ((T : ℝ) ^ 4 * (1 / 2 : ℝ)) := by ring
        _ ≤ 8 * ((T : ℝ) ^ 4 * Real.log 2) := mul_le_mul_of_nonneg_left hmul2 (by norm_num)
        _ = (X : ℝ) * Real.log 2 * 8 := by rw [hX_cast]; ring
    exact le_trans hstep1 hcheb
  have hPi_ge_pow : (1 + 1 / (T : ℝ) ^ 2) ^ P.card ≤ ∏ p ∈ P, (1 + 1 / Real.sqrt (p : ℝ)) := by
    have hpt : ∀ p ∈ P, (1 + 1 / (T : ℝ) ^ 2) ≤ 1 + 1 / Real.sqrt (p : ℝ) := by
      intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hP_pos p hp)
      have hsqrt_le : Real.sqrt (p : ℝ) ≤ (T : ℝ) ^ 2 := by
        have hp_le : (p : ℝ) ≤ ((T : ℝ) ^ 2) ^ 2 := by
          have h1 : p ≤ T ^ 4 := hP_le p hp
          have h2 : (p : ℝ) ≤ (T : ℝ) ^ 4 := by exact_mod_cast h1
          linarith
        exact le_trans (Real.sqrt_le_sqrt hp_le) (Real.sqrt_sq (by positivity)).le
      have hdiv : 1 / (T : ℝ) ^ 2 ≤ 1 / Real.sqrt (p : ℝ) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp_pos) hsqrt_le
      linarith
    have hprod_le : ∀ S : Finset ℕ, (∀ p ∈ S, (1 + 1 / (T : ℝ) ^ 2) ≤ 1 + 1 / Real.sqrt (p : ℝ)) →
        (1 + 1 / (T : ℝ) ^ 2) ^ S.card ≤ ∏ p ∈ S, (1 + 1 / Real.sqrt (p : ℝ)) := by
      classical
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a Q ha ih =>
        intro hQ
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_le_mul (hQ a (Finset.mem_insert_self a Q))
          (ih (fun p hp => hQ p (Finset.mem_insert_of_mem hp)))
          (by positivity) (by positivity)
    exact hprod_le P hpt
  have hT_le_T3 : (T : ℝ) ≤ (T : ℝ) ^ 3 := by
    have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
    have hsq : (1 : ℝ) ≤ (T : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hm_le_T : (m : ℝ) ≤ (T : ℝ) / 16 := by
    have : (16 * m : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTm
    linarith
  have hm_le_P : m ≤ P.card := by
    have hreal : (m : ℝ) ≤ (P.card : ℝ) := by linarith
    exact_mod_cast hreal
  have hPm_ge : (T : ℝ) ^ 3 / 16 ≤ ((P.card - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm_le_P]
    linarith
  have hbin := binomial_term_le_one_add_pow (1 / (T : ℝ) ^ 2) (by positivity) P.card m hm_le_P
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  have hstep : (T : ℝ) ^ m / ((16 : ℝ) ^ m * (m.factorial : ℝ)) ≤
      (((P.card - m : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) * (1 / (T : ℝ) ^ 2) ^ m := by
    have hpow : ((T : ℝ) ^ 3 / 16) ^ m ≤ ((P.card - m : ℕ) : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) hPm_ge m
    have h1 : (((T : ℝ) ^ 3 / 16) ^ m / (m.factorial : ℝ)) * (1 / (T : ℝ) ^ 2) ^ m ≤
        (((P.card - m : ℕ) : ℝ) ^ m / (m.factorial : ℝ)) * (1 / (T : ℝ) ^ 2) ^ m := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
    have heq : (((T : ℝ) ^ 3 / 16) ^ m / (m.factorial : ℝ)) * (1 / (T : ℝ) ^ 2) ^ m =
        (T : ℝ) ^ m / ((16 : ℝ) ^ m * (m.factorial : ℝ)) := by
      rw [div_pow, one_div, inv_pow, ← pow_mul, ← pow_mul]
      have hT2m : (T : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hT_ne
      have hsplit : (T : ℝ) ^ (3 * m) = (T : ℝ) ^ m * (T : ℝ) ^ (2 * m) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      field_simp [hT2m]
    linarith
  exact le_trans hstep (le_trans hbin hPi_ge_pow)

end Boundless.Problems.Curated.GcdSumNearLinear

open Boundless.Problems.Curated.GcdSumNearLinear
open scoped BigOperators Nat.Prime

theorem BR.solution : ¬ Boundless.Problems.Curated.GcdSumNearLinear.Goal := by
  classical
  rintro ⟨c, d, hbound⟩
  let m : ℕ := 4 * d + 5
  obtain ⟨T, hT16, hTm, hTbig⟩ :
      ∃ T : ℕ, 16 ≤ T ∧ 16 * m ≤ T ∧ 16 ^ m * m.factorial * (c + 1) * 6 ^ (d + 1) < T := by
    refine ⟨max 16 (max (16 * m) (16 ^ m * m.factorial * (c + 1) * 6 ^ (d + 1) + 1)), ?_, ?_, ?_⟩
    · exact le_max_left (16 : ℕ) _
    · exact le_trans (le_max_left (16 * m) _) (le_max_right (16 : ℕ) _)
    · have h : 16 ^ m * m.factorial * (c + 1) * 6 ^ (d + 1) + 1 ≤
          max 16 (max (16 * m) (16 ^ m * m.factorial * (c + 1) * 6 ^ (d + 1) + 1)) :=
        le_trans (le_max_right (16 * m) _) (le_max_right (16 : ℕ) _)
      omega
  let X : ℕ := T ^ 4
  have hX4 : 4 ≤ X := by
    have : 16 ^ 4 ≤ T ^ 4 := Nat.pow_le_pow_left hT16 4
    omega
  have hX1 : 1 ≤ X := by omega
  let P : Finset ℕ := Nat.primesLE X
  let M : ℕ := primorial X
  let L : ℕ := 2 * X + 1
  have hM_eq : M = ∏ p ∈ P, p := rfl
  have hM_pos : 0 < M := primorial_pos X
  have hM_le : M ≤ 4 ^ X := primorial_le_four_pow X
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hP_pos : ∀ p ∈ P, 0 < p := fun p hp => (hP_prime p hp).pos
  have hP_le : ∀ p ∈ P, p ≤ X := fun p hp => (Nat.mem_primesLE.mp hp).1
  have hP_card_eq : P.card = π X := by
    change (Nat.primesBelow (X + 1)).card = Nat.count Nat.Prime (X + 1)
    rw [Nat.primesBelow_eq_filter_range, Nat.count_eq_card_filter_range]
  have hP_card_le_X : P.card ≤ X := by
    have hsub : P ⊆ Finset.Icc 1 X := by
      intro p hp
      rw [Finset.mem_Icc]
      exact ⟨(hP_prime p hp).one_le, hP_le p hp⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hsub
  let F : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
  let A : Finset ℕ := P.powerset.image F
  have hF_inj : Set.InjOn F (P.powerset : Set (Finset ℕ)) := prod_inj_on_primes hP_prime
  have hA_card : A.card = 2 ^ P.card := by
    rw [Finset.card_image_of_injOn hF_inj, Finset.card_powerset]
  have hA_dvd : ∀ a ∈ A, a ∣ M := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨S, hS, rfl⟩
    rw [hM_eq]
    exact Finset.prod_dvd_prod_of_subset S P id (Finset.mem_powerset.mp hS)
  have hA_pos : ∀ a ∈ A, 0 < a := fun a ha => Nat.pos_of_dvd_of_pos (hA_dvd a ha) hM_pos
  have hA_le_M : ∀ a ∈ A, a ≤ M := fun a ha => Nat.le_of_dvd hM_pos (hA_dvd a ha)
  have hA_log : ∀ a ∈ A, Nat.log2 a < L := by
    intro a ha
    rw [Nat.log2_eq_log_two]
    have hle : a ≤ 2 ^ (2 * X) := by
      calc a ≤ M := hA_le_M a ha
        _ ≤ 4 ^ X := hM_le
        _ = (2 ^ 2) ^ X := by norm_num
        _ = 2 ^ (2 * X) := by rw [← pow_mul]
    have hlog : Nat.log 2 a ≤ 2 * X := by
      have hlt : a < 2 ^ (2 * X + 1) := lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by omega) (by omega))
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (ne_of_gt (hA_pos a ha)) hlt)
    omega
  -- Lower bound on normGcdSum A via the exact powerset identity
  let prodP : ℝ := ∏ p ∈ P, (1 + 1 / Real.sqrt (p : ℝ))
  have hnormA_ge : (A.card : ℝ) * prodP ≤ normGcdSum A := by
    rw [hA_card]
    dsimp only [normGcdSum]
    rw [Finset.sum_image hF_inj]
    have hinner : ∀ S₁ ∈ P.powerset,
        ∑ b ∈ A, ((Nat.gcd (F S₁) b : ℝ) / (Real.sqrt (F S₁ : ℝ) * Real.sqrt (b : ℝ))) =
          ∑ S₂ ∈ P.powerset,
            ((Nat.gcd (F S₁) (F S₂) : ℝ) / (Real.sqrt (F S₁ : ℝ) * Real.sqrt (F S₂ : ℝ))) :=
      fun S₁ _ => Finset.sum_image hF_inj
    rw [Finset.sum_congr rfl hinner]
    have hid := sum_powerset_inter_div_sqrt P hP_pos
    rw [← Nat.cast_two, ← Nat.cast_pow] at hid
    rw [← hid]
    refine Finset.sum_le_sum (fun S₁ hS₁ => Finset.sum_le_sum (fun S₂ hS₂ => ?_))
    have hF1 : ∏ p ∈ S₁, (p : ℝ) = ((F S₁ : ℕ) : ℝ) := by simp [F]
    have hF2 : ∏ p ∈ S₂, (p : ℝ) = ((F S₂ : ℕ) : ℝ) := by simp [F]
    have hF12 : ∏ p ∈ S₁ ∩ S₂, (p : ℝ) = ((F (S₁ ∩ S₂) : ℕ) : ℝ) := by simp [F]
    rw [hF1, hF2, hF12]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hd1 : F (S₁ ∩ S₂) ∣ F S₁ :=
      Finset.prod_dvd_prod_of_subset (S₁ ∩ S₂) S₁ id Finset.inter_subset_left
    have hd2 : F (S₁ ∩ S₂) ∣ F S₂ :=
      Finset.prod_dvd_prod_of_subset (S₁ ∩ S₂) S₂ id Finset.inter_subset_right
    have hpos1 : 0 < F S₁ := Finset.prod_pos (fun p hp => hP_pos p (Finset.mem_powerset.mp hS₁ hp))
    have hle_gcd : F (S₁ ∩ S₂) ≤ Nat.gcd (F S₁) (F S₂) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos1) (Nat.dvd_gcd hd1 hd2)
    exact_mod_cast hle_gcd
  -- Dyadic decomposition and Cauchy-Schwarz
  let bucket : ℕ → Finset ℕ := fun j => A.filter (fun a => Nat.log2 a = j)
  have hcs := normGcdSum_le_dyadic M L hM_pos A hA_dvd hA_log
  have hcard_sum : ∑ j ∈ Finset.range L, ((bucket j).card : ℝ) = (A.card : ℝ) := by
    have hnat : ∑ j ∈ Finset.range L, (bucket j).card = A.card := by
      have hbi : A = (Finset.range L).biUnion bucket := by
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_range, bucket, Finset.mem_filter]
        exact ⟨fun ha => ⟨Nat.log2 a, hA_log a ha, ha, rfl⟩, fun ⟨_, _, ha, _⟩ => ha⟩
      conv_rhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact hij ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
    exact_mod_cast hnat
  have hA_card_pos : (0 : ℝ) < (A.card : ℝ) := by
    rw [hA_card]; positivity
  have havg :
      (∑ j ∈ Finset.range L, ((bucket j).card : ℝ)) * prodP ≤
        ∑ j ∈ Finset.range L, (L : ℝ) * normGcdSum (bucket j) := by
    rw [hcard_sum, ← Finset.mul_sum]
    exact le_trans hnormA_ge hcs
  obtain ⟨j, hj_mem, hj_card_pos, hj_ineq⟩ := exists_mem_ge_avg L
    (fun j => (L : ℝ) * normGcdSum (bucket j))
    (fun j => ((bucket j).card : ℝ))
    prodP
    (fun j _ hcz => by
      have hcz_nat : (bucket j).card = 0 := by exact_mod_cast hcz
      have hemp : bucket j = ∅ := Finset.card_eq_zero.mp hcz_nat
      simp [hemp, normGcdSum])
    (fun j _ => Nat.cast_nonneg _)
    (by rw [hcard_sum]; exact hA_card_pos)
    havg
  let B : Finset ℕ := bucket j
  have hB_sub : B ⊆ A := Finset.filter_subset _ _
  have hB_card_pos_nat : 0 < B.card := by exact_mod_cast hj_card_pos
  have hB_pos : ∀ a ∈ B, 0 < a := fun a ha => hA_pos a (hB_sub ha)
  have hB_bounds : ∀ a ∈ B, 2 ^ j ≤ a ∧ a < 2 ^ (j + 1) := by
    intro a ha
    have hlog : Nat.log 2 a = j := by
      rw [← Nat.log2_eq_log_two]
      exact (Finset.mem_filter.mp ha).2
    have hpos : a ≠ 0 := ne_of_gt (hB_pos a ha)
    refine ⟨?_, ?_⟩
    · rw [← hlog]; exact Nat.pow_log_le_self 2 hpos
    · rw [← hlog]; exact Nat.lt_pow_succ_log_self (by omega) a
  -- Compare ∑ a ∈ B, a and ∑ a ∈ B, ∑ b ∈ B, gcd a b on the dyadic slice B
  have hsumB_le : ∑ a ∈ B, (a : ℝ) ≤ 2 * (2 ^ j : ℝ) * (B.card : ℝ) := by
    calc
      ∑ a ∈ B, (a : ℝ) ≤ ∑ _a ∈ B, (2 * (2 ^ j : ℝ)) := by
        refine Finset.sum_le_sum (fun a ha => ?_)
        have hlt : a ≤ 2 * 2 ^ j := by
          have := (hB_bounds a ha).2
          rw [pow_succ'] at this
          omega
        exact_mod_cast hlt
      _ = 2 * (2 ^ j : ℝ) * (B.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hgcdB_ge : (2 ^ j : ℝ) * normGcdSum B ≤ ∑ a ∈ B, ∑ b ∈ B, (Nat.gcd a b : ℝ) := by
    dsimp only [normGcdSum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun a ha => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun b hb => ?_)
    have ha_ge : (2 ^ j : ℝ) ≤ (a : ℝ) := by exact_mod_cast (hB_bounds a ha).1
    have hb_ge : (2 ^ j : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hB_bounds b hb).1
    have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    have hsq : (2 ^ j : ℝ) ≤ Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) := by
      have h1 : Real.sqrt (2 ^ j : ℝ) ≤ Real.sqrt (a : ℝ) := Real.sqrt_le_sqrt ha_ge
      have h2 : Real.sqrt (2 ^ j : ℝ) ≤ Real.sqrt (b : ℝ) := Real.sqrt_le_sqrt hb_ge
      calc
        (2 ^ j : ℝ) = Real.sqrt (2 ^ j : ℝ) * Real.sqrt (2 ^ j : ℝ) :=
          (Real.mul_self_sqrt h2j_pos.le).symm
        _ ≤ Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hden_pos : 0 < Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) := lt_of_lt_of_le h2j_pos hsq
    rw [mul_div_assoc', div_le_iff₀ hden_pos, mul_comm (Nat.gcd a b : ℝ)]
    exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
  -- Convert B into a strictly increasing sequence x : Fin B.card → ℕ and apply hbound
  let e : Fin B.card ↪o ℕ := B.orderEmbOfFin rfl
  have hx_pos : ∀ i : Fin B.card, 0 < e i := fun i => hB_pos (e i) (Finset.orderEmbOfFin_mem B rfl i)
  have hx_strict : StrictMono e := e.strictMono
  have hspec := hbound B.card e hx_pos hx_strict
  obtain ⟨hsum_e, hgcd_e⟩ := orderEmb_sums B
  rw [hsum_e, hgcd_e] at hspec
  -- Upper bound on Nat.log2 ((∑ a ∈ B, a) + 2) + 1
  set N_B : ℕ := ∑ a ∈ B, a
  have hNB_pos : 0 < N_B := by
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hB_card_pos_nat
    exact lt_of_lt_of_le (hB_pos a₀ ha₀) (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha₀)
  have hNB_le : N_B ≤ 2 ^ (3 * X) := by
    calc
      N_B = ∑ a ∈ B, a := rfl
      _ ≤ ∑ _a ∈ B, M := Finset.sum_le_sum (fun a ha => hA_le_M a (hB_sub ha))
      _ = B.card * M := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ A.card * M := Nat.mul_le_mul_right M (Finset.card_le_card hB_sub)
      _ = 2 ^ P.card * M := by rw [hA_card]
      _ ≤ 2 ^ X * 4 ^ X := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hP_card_le_X) hM_le
      _ = 2 ^ X * (2 ^ 2) ^ X := by norm_num
      _ = 2 ^ (3 * X) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hlog_NB : Nat.log2 (N_B + 2) + 1 ≤ 6 * X := by
    rw [Nat.log2_eq_log_two]
    have hlt : N_B + 2 < 2 ^ (3 * X + 2) := by
      have h1 : 2 ≤ 2 ^ (3 * X) := by
        have : 1 ≤ 3 * X := by omega
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (3 * X) := Nat.pow_le_pow_right (by omega) this
      have hpow : 2 ^ (3 * X + 2) = 4 * 2 ^ (3 * X) := by ring
      omega
    have hlog_lt : Nat.log 2 (N_B + 2) < 3 * X + 2 := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  -- Combine lower and upper bounds to get prodP ≤ 2 * L * c * (6 * X)^d
  have hPi_le : prodP ≤ ((c + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (d + 1) * (T : ℝ) ^ (4 * d + 4) := by
    have hNB_real_pos : (0 : ℝ) < (N_B : ℝ) := Nat.cast_pos.mpr hNB_pos
    have hPi_nonneg : 0 ≤ prodP :=
      Finset.prod_nonneg (fun p _ => by positivity)
    have h1 : (N_B : ℝ) * prodP ≤ 2 * (L : ℝ) * ∑ a ∈ B, ∑ b ∈ B, (Nat.gcd a b : ℝ) := by
      have hsumB_cast : (N_B : ℝ) = ∑ a ∈ B, (a : ℝ) := by simp [N_B]
      calc
        (N_B : ℝ) * prodP = (∑ a ∈ B, (a : ℝ)) * prodP := by rw [hsumB_cast]
        _ ≤ (2 * (2 ^ j : ℝ) * (B.card : ℝ)) * prodP := mul_le_mul_of_nonneg_right hsumB_le hPi_nonneg
        _ = 2 * (2 ^ j : ℝ) * ((B.card : ℝ) * prodP) := by ring
        _ ≤ 2 * (2 ^ j : ℝ) * ((L : ℝ) * normGcdSum B) :=
          mul_le_mul_of_nonneg_left hj_ineq (by positivity)
        _ = 2 * (L : ℝ) * ((2 ^ j : ℝ) * normGcdSum B) := by ring
        _ ≤ 2 * (L : ℝ) * ∑ a ∈ B, ∑ b ∈ B, (Nat.gcd a b : ℝ) :=
          mul_le_mul_of_nonneg_left hgcdB_ge (by positivity)
    have h2 : ∑ a ∈ B, ∑ b ∈ B, (Nat.gcd a b : ℝ) ≤
        ((c : ℝ) * (6 * (X : ℝ)) ^ d) * (N_B : ℝ) := by
      have hnat : ∑ a ∈ B, ∑ b ∈ B, Nat.gcd a b ≤ c * (6 * X) ^ d * N_B := by
        calc
          ∑ a ∈ B, ∑ b ∈ B, Nat.gcd a b ≤ c * (Nat.log2 (N_B + 2) + 1) ^ d * N_B := hspec
          _ ≤ c * (6 * X) ^ d * N_B :=
            Nat.mul_le_mul_right N_B (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlog_NB d))
      exact_mod_cast hnat
    have h3 : (N_B : ℝ) * prodP ≤ (2 * (L : ℝ) * ((c : ℝ) * (6 * (X : ℝ)) ^ d)) * (N_B : ℝ) := by
      calc
        (N_B : ℝ) * prodP ≤ 2 * (L : ℝ) * ∑ a ∈ B, ∑ b ∈ B, (Nat.gcd a b : ℝ) := h1
        _ ≤ 2 * (L : ℝ) * (((c : ℝ) * (6 * (X : ℝ)) ^ d) * (N_B : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 * (L : ℝ) * ((c : ℝ) * (6 * (X : ℝ)) ^ d)) * (N_B : ℝ) := by ring
    have h4 : prodP ≤ 2 * (L : ℝ) * ((c : ℝ) * (6 * (X : ℝ)) ^ d) :=
      le_of_mul_le_mul_right (by linarith) hNB_real_pos
    have h2L : 2 * (L : ℝ) ≤ 6 * (X : ℝ) := by
      have : 2 * L ≤ 6 * X := by omega
      exact_mod_cast this
    have hc_le : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ c
    have hX_real : (X : ℝ) = (T : ℝ) ^ 4 := by simp [X]
    calc
      prodP ≤ 2 * (L : ℝ) * ((c : ℝ) * (6 * (X : ℝ)) ^ d) := h4
      _ ≤ (6 * (X : ℝ)) * (((c + 1 : ℕ) : ℝ) * (6 * (X : ℝ)) ^ d) :=
        mul_le_mul h2L (mul_le_mul_of_nonneg_right hc_le (by positivity)) (by positivity) (by positivity)
      _ = ((c + 1 : ℕ) : ℝ) * (6 * (X : ℝ)) ^ (d + 1) := by rw [pow_succ]; ring
      _ = ((c + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (d + 1) * (T : ℝ) ^ (4 * d + 4) := by
        rw [mul_pow, hX_real, ← pow_mul]
        have hexp : 4 * (d + 1) = 4 * d + 4 := by omega
        rw [hexp]; ring
  -- Lower bound on prodP via Chebyshev's prime counting lower bound and single binomial term
  have hPi_ge : (T : ℝ) ^ m / ((16 : ℝ) ^ m * (m.factorial : ℝ)) ≤ prodP :=
    chebyshev_prod_lower_bound T m hT16 hTm
  -- Final contradiction
  have hcontra : (T : ℝ) ^ m / ((16 : ℝ) ^ m * (m.factorial : ℝ)) ≤
      ((c + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (d + 1) * (T : ℝ) ^ (4 * d + 4) :=
    le_trans hPi_ge hPi_le
  have hden_pos : (0 : ℝ) < (16 : ℝ) ^ m * (m.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos] at hcontra
  have hm_eq : (T : ℝ) ^ m = (T : ℝ) * (T : ℝ) ^ (4 * d + 4) := by
    change (T : ℝ) ^ (4 * d + 5) = (T : ℝ) * (T : ℝ) ^ (4 * d + 4)
    rw [pow_succ']
  rw [hm_eq] at hcontra
  have hTpow_pos : (0 : ℝ) < (T : ℝ) ^ (4 * d + 4) := by positivity
  have hT_le_real : (T : ℝ) ≤
      ((16 ^ m * m.factorial * (c + 1) * 6 ^ (d + 1) : ℕ) : ℝ) := by
    have h1 : (T : ℝ) * (T : ℝ) ^ (4 * d + 4) ≤
        (((16 ^ m * m.factorial * (c + 1) * 6 ^ (d + 1) : ℕ) : ℝ)) * (T : ℝ) ^ (4 * d + 4) := by
      push_cast at hcontra ⊢
      linarith
    exact le_of_mul_le_mul_right h1 hTpow_pos
  have hT_le : T ≤ 16 ^ m * m.factorial * (c + 1) * 6 ^ (d + 1) := by exact_mod_cast hT_le_real
  omega
