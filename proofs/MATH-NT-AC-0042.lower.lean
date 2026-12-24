import Boundless.Problems.Curated.RuzsaEquationXPlus3Y
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
Ruzsa's lower bound `f(N) ≫ N^{1/2}` for `x + 3y = 2z + 2w`.

For a prime `p ≡ 5 (mod 12)` the set `{8p·i + (i² mod p) + 1 : 0 ≤ i < p} ⊆ [1, 8p²]` has no
solution with `y ≠ z`: the integer equation splits into `i + 3j = 2k + 2l` and
`r_i + 3r_j = 2r_k + 2r_l` (no carries), and modulo `p` these give
`2((k-j)² + 4(k-j)(l-j) + (l-j)²) = 0`; the form `a² + 4ab + b²` has discriminant `12`, and `3`
is a non-residue mod `p`, so `k = j`. Primes `p ≡ 5 (mod 12)` exist in every interval `(x, 2x]`
for large `x` by the prime number theorem in arithmetic progressions.
-/

namespace RuzsaLowerAux

open Filter Finset Boundless.Problems.Curated.RuzsaEquationXPlus3Y


/-- Primes `≡ 5 (mod 12)` in every interval `(x, 2x]`, `x` large (PNT in APs). -/
theorem exists_prime_five_mod_twelve :
    ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∃ p : ℕ, p.Prime ∧ p % 12 = 5 ∧ x < p ∧ (p : ℝ) ≤ 2 * x := by
  set f : ℝ → ℝ := fun x => ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ 5 [MOD 12], Real.log p with hf
  have h1 : Tendsto (fun x : ℝ => f x / x) atTop (nhds ((Nat.totient 12 : ℝ)⁻¹)) :=
    Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 12) (a := 5) (by norm_num)
  have ht : (Nat.totient 12 : ℝ) = 4 := by
    have : Nat.totient 12 = 4 := by decide
    rw [this]; norm_num
  rw [ht] at h1
  have h2 : Tendsto (fun x : ℝ => f (2 * x) / (2 * x)) atTop (nhds ((4 : ℝ)⁻¹)) :=
    h1.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h3 : Tendsto (fun x : ℝ => (f (2 * x) / (2 * x)) * 2 - f x / x) atTop
      (nhds ((4 : ℝ)⁻¹ * 2 - (4 : ℝ)⁻¹)) := (h2.mul_const 2).sub h1
  have hev := h3.eventually_const_lt (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹ * 2 - (4 : ℝ)⁻¹)
  rw [eventually_atTop] at hev
  obtain ⟨X1, hX1⟩ := hev
  refine ⟨max X1 1, fun x hx => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) hx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hx)
  have key := hX1 x hx1
  have hlt : f x < f (2 * x) := by
    have e : f (2 * x) / (2 * x) * 2 - f x / x = (f (2 * x) - f x) / x := by
      field_simp
    rw [e] at key
    have := (div_pos_iff_of_pos_right hxpos).mp key
    linarith
  by_contra hne
  push Not at hne
  apply absurd hlt
  apply not_lt.mpr
  simp only [hf]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [mem_filter, mem_Ioc] at hp ⊢
    obtain ⟨⟨hp0, hpl⟩, hpp, hpm⟩ := hp
    refine ⟨⟨hp0, ?_⟩, hpp, hpm⟩
    have hp2 : (p : ℝ) ≤ 2 * x := by
      have := Nat.floor_le (show (0 : ℝ) ≤ 2 * x by linarith)
      exact le_trans (by exact_mod_cast hpl) this
    have hpx : (p : ℝ) ≤ x := by
      by_contra hc
      push Not at hc
      exact absurd (hne p hpp (by
        have : p ≡ 5 [MOD 12] := hpm
        exact this) hc) (not_lt.mpr hp2)
    exact Nat.le_floor hpx
  · intro p _ _
    exact Real.log_natCast_nonneg p


theorem two_not_sq : ¬ IsSquare (2 : ZMod 3) := by decide


theorem aniso' (p : ℕ) [Fact p.Prime] (hp : p % 12 = 5) (a b : ZMod p)
    (h : a ^ 2 + 4 * a * b + b ^ 2 = 0) : b = 0 := by
  by_contra hb
  have h3 : ¬ IsSquare ((3 : ℕ) : ZMod p) := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by norm_num)]
    have e : ((p : ℕ) : ZMod 3) = 2 := by
      rw [show p = 3 * (p / 3) + 2 by omega]
      push_cast
      rw [show ((3 : ZMod 3)) = 0 from rfl]; ring
    rw [e]
    exact two_not_sq
  apply h3
  refine ⟨(a + 2 * b) / b, ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hb hb)]
  push_cast
  linear_combination -h

theorem split_eq (P U V s t : ℕ) (hP : 0 < P) (hs : s < P) (ht : t < P)
    (h : P * U + s = P * V + t) : U = V ∧ s = t := by
  have h1 : (P * U + s) / P = (P * V + t) / P := by rw [h]
  have h2 : (P * U + s) % P = (P * V + t) % P := by rw [h]
  rw [Nat.mul_add_div hP, Nat.mul_add_div hP, Nat.div_eq_of_lt hs, Nat.div_eq_of_lt ht] at h1
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h2
  omega

theorem construction (p : ℕ) [hpr : Fact p.Prime] (hp : p % 12 = 5) :
    ∃ A ⊆ Finset.Icc 1 (8 * p * p), NoSolution A ∧ A.card = p := by
  have hp0 : 0 < p := hpr.out.pos
  set g : ℕ → ℕ := fun i => 8 * p * i + i ^ 2 % p + 1 with hg
  have hmod : ∀ i, i ^ 2 % p < p := fun i => Nat.mod_lt _ hp0
  have hinj : Set.InjOn g (Finset.range p : Set ℕ) := by
    intro i _ j _ hij
    simp only [hg] at hij
    have := split_eq (8 * p) i j (i ^ 2 % p) (j ^ 2 % p) (by omega)
      (by have := hmod i; omega) (by have := hmod j; omega) (by omega)
    exact this.1
  refine ⟨(Finset.range p).image g, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Finset.mem_Icc, hg]
    refine ⟨by omega, ?_⟩
    have h1 := hmod i
    have h2 : 8 * p * i ≤ 8 * p * (p - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : 8 * p * (p - 1) + p ≤ 8 * p * p := by
      rcases p with _ | q
      · omega
      · simp only [Nat.add_sub_cancel]; nlinarith
    omega
  · intro x hx y hy z hz w hw _ _ _ hyz _ _ heq
    simp only [Finset.mem_image, Finset.mem_range] at hx hy hz hw
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨k, hk, rfl⟩ := hz
    obtain ⟨l, hl, rfl⟩ := hw
    apply hyz
    simp only [hg] at heq ⊢
    have hs := split_eq (8 * p) (i + 3 * j) (2 * k + 2 * l)
      (i ^ 2 % p + 3 * (j ^ 2 % p)) (2 * (k ^ 2 % p) + 2 * (l ^ 2 % p)) (by omega)
      (by have := hmod i; have := hmod j; omega) (by have := hmod k; have := hmod l; omega)
      (by ring_nf; ring_nf at heq; omega)
    obtain ⟨e1, e2⟩ := hs
    have c1 : ((i : ℕ) : ZMod p) + 3 * j = 2 * k + 2 * l := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) e1
    have c2 : ((i : ℕ) : ZMod p) ^ 2 + 3 * j ^ 2 = 2 * k ^ 2 + 2 * l ^ 2 := by
      have := congrArg (Nat.cast : ℕ → ZMod p) e2
      push_cast [ZMod.natCast_mod] at this
      exact this
    have hp2 : (2 : ZMod p) ≠ 0 := by
      intro h2
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have key : (2 : ZMod p) * (((l : ZMod p) - j) ^ 2 + 4 * ((l : ZMod p) - j) * ((k : ZMod p) - j)
        + ((k : ZMod p) - j) ^ 2) = 0 := by
      linear_combination c2 - (2 * (k : ZMod p) + 2 * l - 3 * j + i) * c1
    have k0 := aniso' p hp _ _ ((mul_eq_zero.mp key).resolve_left hp2)
    have : ((j : ℕ) : ZMod p) = k := by linear_combination -k0
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk] at this
    rw [this]
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]

end RuzsaLowerAux

open RuzsaLowerAux in
theorem BR.solution : Boundless.Problems.Curated.RuzsaEquationXPlus3Y.Lower := by
  obtain ⟨X0, hX0⟩ := exists_prime_five_mod_twelve
  set Y := max X0 1 with hY
  have hY1 : (1 : ℝ) ≤ Y := le_max_right _ _
  have h32 : (0 : ℝ) < Real.sqrt 32 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨1 / (Real.sqrt 32 * Y), by positivity, fun N hN => ?_⟩
  have hNs : Real.sqrt ((N : ℝ) / 32) = Real.sqrt N / Real.sqrt 32 :=
    Real.sqrt_div (Nat.cast_nonneg N) 32
  have hc : 1 / (Real.sqrt 32 * Y) * Real.sqrt N = Real.sqrt ((N : ℝ) / 32) / Y := by
    rw [hNs]; field_simp
  by_cases hbig : Y ≤ Real.sqrt ((N : ℝ) / 32)
  · obtain ⟨p, hpp, hp5, hlt, hle⟩ := hX0 (Real.sqrt ((N : ℝ) / 32)) (le_trans (le_max_left _ _) hbig)
    have := Fact.mk hpp
    obtain ⟨A, hA, hns, hcard⟩ := construction p hp5
    refine ⟨A, hA.trans ?_, hns, ?_⟩
    · apply Finset.Icc_subset_Icc le_rfl
      have hs0 : 0 ≤ Real.sqrt ((N : ℝ) / 32) := Real.sqrt_nonneg _
      have hsq : Real.sqrt ((N : ℝ) / 32) ^ 2 = (N : ℝ) / 32 :=
        Real.sq_sqrt (by positivity)
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have : ((8 * p * p : ℕ) : ℝ) ≤ N := by
        push_cast
        nlinarith
      exact_mod_cast this
    · rw [hc, hcard]
      have hs0 : 0 ≤ Real.sqrt ((N : ℝ) / 32) := Real.sqrt_nonneg _
      calc Real.sqrt ((N : ℝ) / 32) / Y ≤ Real.sqrt ((N : ℝ) / 32) :=
            div_le_self hs0 hY1
        _ ≤ p := hlt.le
  · push Not at hbig
    refine ⟨{1}, by simp; omega, ?_, ?_⟩
    · intro x hx y hy _ _ _ _ hxy _ _ _ _ _ _
      simp only [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
    · rw [hc, Finset.card_singleton, Nat.cast_one, div_le_one (by linarith)]
      exact hbig.le
