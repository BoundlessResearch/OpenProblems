import Boundless.Problems.Curated.LonelyRunner
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Order.Compact

open Boundless.Problems.Curated.LonelyRunner

namespace LonelyRunnerSmall

lemma abs_sub_round_le_abs_sub (x : ℝ) (k : ℤ) :
    distNearestInt x ≤ |x - (k : ℝ)| := by
  unfold distNearestInt
  by_cases hk : k = round x
  · rw [hk]
  · by_contra hlt
    push Not at hlt
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by
      have hne : k - round x ≠ 0 := sub_ne_zero.mpr hk
      have habs : (1 : ℤ) ≤ |k - round x| := Int.one_le_abs hne
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|k - round x| : ℤ) : ℝ) := Int.cast_le.mpr habs
      simpa [Int.cast_abs, Int.cast_sub] using hcast
    have htri :
        |(k : ℝ) - (round x : ℝ)| ≤ |x - (k : ℝ)| + |x - (round x : ℝ)| := by
      have hsub : (k : ℝ) - (round x : ℝ) =
          (x - (round x : ℝ)) - (x - (k : ℝ)) := by ring
      rw [hsub]
      calc |(x - (round x : ℝ)) - (x - (k : ℝ))|
          ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := abs_sub _ _
        _ = |x - (k : ℝ)| + |x - (round x : ℝ)| := add_comm _ _
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    linarith

lemma le_distNearestInt_iff (c x : ℝ) :
    c ≤ distNearestInt x ↔ ∀ k : ℤ, c ≤ |x - (k : ℝ)| := by
  constructor
  · intro h k
    exact le_trans h (abs_sub_round_le_abs_sub x k)
  · intro h
    exact h (round x)

lemma distNearestInt_nonneg (x : ℝ) : 0 ≤ distNearestInt x := abs_nonneg _

lemma distNearestInt_le_half (x : ℝ) : distNearestInt x ≤ 1 / 2 := abs_sub_round x

lemma distNearestInt_neg (x : ℝ) : distNearestInt (-x) = distNearestInt x := by
  apply le_antisymm
  · rw [le_distNearestInt_iff]
    intro k
    have h := abs_sub_round_le_abs_sub (-x) (-k)
    have heq : |-x - ((-k : ℤ) : ℝ)| = |x - (k : ℝ)| := by
      rw [Int.cast_neg]
      have : -x - -(k : ℝ) = -(x - (k : ℝ)) := by ring
      rw [this, abs_neg]
    linarith
  · rw [le_distNearestInt_iff]
    intro k
    have h := abs_sub_round_le_abs_sub x (-k)
    have heq : |x - ((-k : ℤ) : ℝ)| = |-x - (k : ℝ)| := by
      rw [Int.cast_neg]
      have : x - -(k : ℝ) = -(-x - (k : ℝ)) := by ring
      rw [this, abs_neg]
    linarith

lemma distNearestInt_add_int (x : ℝ) (m : ℤ) :
    distNearestInt (x + (m : ℝ)) = distNearestInt x := by
  apply le_antisymm
  · rw [le_distNearestInt_iff]
    intro k
    have h := abs_sub_round_le_abs_sub (x + (m : ℝ)) (k + m)
    have heq : |x + (m : ℝ) - ((k + m : ℤ) : ℝ)| = |x - (k : ℝ)| := by
      rw [Int.cast_add]; ring_nf
    linarith
  · rw [le_distNearestInt_iff]
    intro k
    have h := abs_sub_round_le_abs_sub x (k - m)
    have heq : |x - ((k - m : ℤ) : ℝ)| = |x + (m : ℝ) - (k : ℝ)| := by
      rw [Int.cast_sub]; ring_nf
    linarith

lemma distNearestInt_sub_int (x : ℝ) (m : ℤ) :
    distNearestInt (x - (m : ℝ)) = distNearestInt x := by
  have h : x - (m : ℝ) = x + ((-m : ℤ) : ℝ) := by simp [sub_eq_add_neg]
  rw [h, distNearestInt_add_int]

lemma distNearestInt_fract (x : ℝ) :
    distNearestInt (Int.fract x) = distNearestInt x := by
  rw [Int.fract, distNearestInt_sub_int]

lemma distNearestInt_sub_le (x y : ℝ) :
    distNearestInt x - |x - y| ≤ distNearestInt y := by
  rw [le_distNearestInt_iff]
  intro k
  have h1 : distNearestInt x ≤ |x - (k : ℝ)| := abs_sub_round_le_abs_sub x k
  have h2 : |x - (k : ℝ)| ≤ |x - y| + |y - (k : ℝ)| := by
    have : x - (k : ℝ) = (x - y) + (y - (k : ℝ)) := by ring
    rw [this]
    exact abs_add_le _ _
  linarith

lemma distNearestInt_continuous : Continuous distNearestInt := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have h1 : distNearestInt x - |x - y| ≤ distNearestInt y := distNearestInt_sub_le x y
  have h2 : distNearestInt y - |y - x| ≤ distNearestInt x := distNearestInt_sub_le y x
  rw [abs_sub_comm] at h1
  rw [abs_lt]
  constructor <;> linarith

lemma distNearestInt_eq_min_fract (x : ℝ) :
    distNearestInt x = min (Int.fract x) (1 - Int.fract x) := by
  rw [← distNearestInt_fract]
  set f := Int.fract x
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f < 1 := Int.fract_lt_one x
  apply le_antisymm
  · apply le_min
    · have h := abs_sub_round_le_abs_sub f 0
      simpa [abs_of_nonneg hf0] using h
    · have h := abs_sub_round_le_abs_sub f 1
      have hsub : |f - (1 : ℝ)| = 1 - f := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      simpa [hsub] using h
  · rw [le_distNearestInt_iff]
    intro k
    by_cases hk0 : k ≤ 0
    · have hk0' : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
      have hpos : 0 ≤ f - (k : ℝ) := by linarith
      rw [abs_of_nonneg hpos]
      exact le_trans (min_le_left _ _) (by linarith)
    · by_cases hk1 : k = 1
      · subst hk1
        have hsub : |f - (1 : ℝ)| = 1 - f := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        simp [hsub]
      · have hk2 : (2 : ℤ) ≤ k := by omega
        have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hneg : f - (k : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        exact le_trans (min_le_right f (1 - f)) (by linarith)

lemma le_distNearestInt_of_fract {c x : ℝ} (h1 : c ≤ Int.fract x) (h2 : Int.fract x ≤ 1 - c) :
    c ≤ distNearestInt x := by
  rw [distNearestInt_eq_min_fract]
  exact le_min h1 (by linarith)

lemma discrete_bridge {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (a : ℤ)
    (hlo : (N : ℤ) ≤ (p : ℤ) * (a % (N : ℤ)))
    (hhi : (p : ℤ) * (a % (N : ℤ)) ≤ ((p : ℤ) - 1) * (N : ℤ)) :
    1 / (p : ℝ) ≤ distNearestInt ((a : ℝ) / (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hdiv : a = (N : ℤ) * (a / (N : ℤ)) + a % (N : ℤ) :=
    (Int.mul_ediv_add_emod a (N : ℤ)).symm
  have hsplit : (a : ℝ) / (N : ℝ) =
      ((a / (N : ℤ) : ℤ) : ℝ) + ((a % (N : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
    have hcast : (a : ℝ) =
        (N : ℝ) * ((a / (N : ℤ) : ℤ) : ℝ) + ((a % (N : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hdiv
    rw [hcast, add_div, mul_div_cancel_left₀ _ hN0]
  rw [hsplit, add_comm, distNearestInt_add_int]
  set r : ℝ := ((a % (N : ℤ) : ℤ) : ℝ) / (N : ℝ)
  have hr0 : 0 ≤ r := by
    apply div_nonneg
    · exact_mod_cast Int.emod_nonneg a (by omega)
    · exact le_of_lt hNpos
  have hr1 : r < 1 := by
    rw [div_lt_one hNpos]
    exact_mod_cast Int.emod_lt_of_pos a (by omega : (0 : ℤ) < (N : ℤ))
  have hfr : Int.fract r = r := Int.fract_eq_self.mpr ⟨hr0, hr1⟩
  apply le_distNearestInt_of_fract
  · rw [hfr, div_le_div_iff₀ hppos hNpos]
    have hlo' : (N : ℝ) ≤ (p : ℝ) * ((a % (N : ℤ) : ℤ) : ℝ) := by exact_mod_cast hlo
    linarith
  · rw [hfr]
    have hhi' : (p : ℝ) * ((a % (N : ℤ) : ℤ) : ℝ) ≤ ((p : ℝ) - 1) * (N : ℝ) := by
      exact_mod_cast hhi
    have h1 : r ≤ ((p : ℝ) - 1) / (p : ℝ) := by
      rw [div_le_div_iff₀ hNpos hppos]
      linarith
    have h2 : ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
      rw [sub_div, div_self (ne_of_gt hppos)]
    linarith

lemma discrete_bridge_mul {n N p : ℕ} (hN : 0 < N) (hp : 0 < p) (hpn : p ≤ n + 1)
    (v : Fin n → ℕ) (lam : ℤ)
    (hgood : ∀ i : Fin n,
      (N : ℤ) ≤ (p : ℤ) * ((lam * (v i : ℤ)) % (N : ℤ)) ∧
      (p : ℤ) * ((lam * (v i : ℤ)) % (N : ℤ)) ≤ ((p : ℤ) - 1) * (N : ℤ)) :
    ∃ t : ℝ, ∀ i : Fin n, 1 / ((n : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
  refine ⟨(lam : ℝ) / (N : ℝ), ?_⟩
  intro i
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (p : ℝ) := by
    apply one_div_le_one_div_of_le (Nat.cast_pos.mpr hp)
    exact_mod_cast hpn
  have hmul : (lam : ℝ) / (N : ℝ) * (v i : ℝ) =
      ((lam * (v i : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
    push_cast; ring
  rw [hmul]
  exact le_trans hle (discrete_bridge hN hp (lam * (v i : ℤ)) (hgood i).1 (hgood i).2)

lemma discrete_bridge_signed {n N p : ℕ} (hN : 0 < N) (hp : 0 < p) (hpn : p ≤ n + 1)
    (v : Fin n → ℕ) (d : Fin n → ℤ) (hsgn : ∀ i, d i = (v i : ℤ) ∨ d i = -(v i : ℤ))
    (lam : ℤ)
    (hgood : ∀ i : Fin n,
      (N : ℤ) ≤ (p : ℤ) * ((lam * d i) % (N : ℤ)) ∧
      (p : ℤ) * ((lam * d i) % (N : ℤ)) ≤ ((p : ℤ) - 1) * (N : ℤ)) :
    ∃ t : ℝ, ∀ i : Fin n, 1 / ((n : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
  refine ⟨(lam : ℝ) / (N : ℝ), ?_⟩
  intro i
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / (p : ℝ) := by
    apply one_div_le_one_div_of_le (Nat.cast_pos.mpr hp)
    exact_mod_cast hpn
  have hbr := discrete_bridge hN hp (lam * d i) (hgood i).1 (hgood i).2
  have heq : distNearestInt (((lam * d i : ℤ) : ℝ) / (N : ℝ)) =
      distNearestInt ((lam : ℝ) / (N : ℝ) * (v i : ℝ)) := by
    rcases hsgn i with h | h
    · rw [h]; push_cast; ring_nf
    · rw [h]; push_cast
      have : (lam : ℝ) * -(v i : ℝ) / (N : ℝ) =
          -((lam : ℝ) / (N : ℝ) * (v i : ℝ)) := by ring
      rw [this, distNearestInt_neg]
  rw [← heq]
  exact le_trans hle hbr

lemma gcd_reduction {n : ℕ} (hn : 1 ≤ n)
    (hred : ∀ v : Fin n → ℕ, Function.Injective v → (∀ i, 0 < v i) →
      (∀ p : ℕ, p.Prime → ∃ i : Fin n, ¬ p ∣ v i) →
      ∃ t : ℝ, ∀ i, 1 / ((n : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ))) :
    LonelyFor n := by
  intro v hinj hpos
  let g := Finset.univ.gcd v
  have hg_dvd : ∀ i : Fin n, g ∣ v i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hg_pos : 0 < g := by
    have h0 : Fin n := ⟨0, by omega⟩
    have hd : g ∣ v h0 := hg_dvd h0
    exact Nat.pos_of_dvd_of_pos hd (hpos h0)
  let w : Fin n → ℕ := fun i => v i / g
  have hgw : ∀ i, g * w i = v i := fun i => Nat.mul_div_cancel' (hg_dvd i)
  have hwinj : Function.Injective w := by
    intro i j hij
    apply hinj
    rw [← hgw i, ← hgw j, hij]
  have hwpos : ∀ i, 0 < w i := by
    intro i
    by_contra h0
    have hw0 : w i = 0 := by omega
    have hv0 : v i = 0 := by rw [← hgw i, hw0, mul_zero]
    exact ne_of_gt (hpos i) hv0
  have hcop : ∀ p : ℕ, p.Prime → ∃ i : Fin n, ¬ p ∣ w i := by
    intro p hp
    by_contra hall
    push Not at hall
    have hgp : g * p ∣ g := by
      apply Finset.dvd_gcd
      intro i _
      rcases hall i with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← hgw i, hk, mul_assoc]
    have hle : g * p ≤ g := Nat.le_of_dvd hg_pos hgp
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  obtain ⟨t, ht⟩ := hred w hwinj hwpos hcop
  refine ⟨t / (g : ℝ), ?_⟩
  intro i
  have hcast : (v i : ℝ) = (g : ℝ) * (w i : ℝ) := by exact_mod_cast (hgw i).symm
  have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
  have hmul : t / (g : ℝ) * (v i : ℝ) = t * (w i : ℝ) := by
    rw [hcast]; field_simp [hg0]
  rw [hmul]
  exact ht i

lemma non_multiple_step {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n + 1)
    (v : Fin n → ℕ) (hndvd : ∀ i : Fin n, ¬ k ∣ v i) :
    ∃ t : ℝ, ∀ i : Fin n, 1 / ((n : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
  apply discrete_bridge_mul (N := k) (p := k) (by omega) (by omega) hkn v 1
  intro i
  rw [one_mul]
  have hmod_ne : (v i : ℤ) % (k : ℤ) ≠ 0 := by
    intro h0
    apply hndvd i
    exact Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero h0)
  have hmod_ge : 0 ≤ (v i : ℤ) % (k : ℤ) := Int.emod_nonneg _ (by omega)
  have hmod_lt : (v i : ℤ) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have h1 : (1 : ℤ) ≤ (v i : ℤ) % (k : ℤ) := by omega
  have h2 : (v i : ℤ) % (k : ℤ) ≤ (k : ℤ) - 1 := by omega
  constructor
  · nlinarith
  · nlinarith

lemma interval_hit_distNearestInt {r a b : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 2)
    (hlen : 2 * r ≤ b - a) :
    ∃ y : ℝ, a ≤ y ∧ y ≤ b ∧ r ≤ distNearestInt y := by
  set f := Int.fract a
  have hf0 : 0 ≤ f := Int.fract_nonneg a
  have hf1 : f < 1 := Int.fract_lt_one a
  have ha_eq : a = (⌊a⌋ : ℝ) + f := by dsimp [f]; rw [Int.fract]; ring
  by_cases h1 : f < r
  · refine ⟨(⌊a⌋ : ℝ) + r, by linarith, by linarith, ?_⟩
    rw [add_comm, distNearestInt_add_int]
    have hfr : Int.fract r = r := Int.fract_eq_self.mpr ⟨le_of_lt hr0, by linarith⟩
    exact le_distNearestInt_of_fract (by rw [hfr]) (by rw [hfr]; linarith)
  · by_cases h2 : f ≤ 1 - r
    · refine ⟨a, le_rfl, by linarith, ?_⟩
      exact le_distNearestInt_of_fract (by linarith) h2
    · refine ⟨(⌊a⌋ : ℝ) + 1 + r, by linarith, by linarith, ?_⟩
      have hcast : (⌊a⌋ : ℝ) + 1 + r = r + ((⌊a⌋ + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [hcast, distNearestInt_add_int]
      have hfr : Int.fract r = r := Int.fract_eq_self.mpr ⟨le_of_lt hr0, by linarith⟩
      exact le_distNearestInt_of_fract (by rw [hfr]) (by rw [hfr]; linarith)

lemma lacunary_step {n : ℕ} (hn : 1 ≤ n) (hprev : LonelyFor n)
    (v : Fin (n + 1) → ℕ) (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (j : Fin (n + 1)) (hlac : ∀ i ≠ j, (n + 1) * v i ≤ v j) :
    ∃ t : ℝ, ∀ i : Fin (n + 1),
      1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
  let w : Fin n → ℕ := fun i => v (j.succAbove i)
  have hwinj : Function.Injective w := hinj.comp (Fin.succAbove_right_injective)
  have hwpos : ∀ i, 0 < w i := fun i => hpos (j.succAbove i)
  obtain ⟨t0, ht0⟩ := hprev w hwinj hwpos
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let M : ℕ := (Finset.univ.image w).max' (hne.image w)
  have hM_mem : M ∈ Finset.univ.image w := Finset.max'_mem _ _
  have hM_le : ∀ i : Fin n, w i ≤ M := fun i =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem w (Finset.mem_univ i))
  have hM_pos : 0 < M := by
    rcases Finset.mem_image.mp hM_mem with ⟨i, _, hi⟩
    rw [← hi]; exact hwpos i
  have hM_lac : (n + 1) * M ≤ v j := by
    rcases Finset.mem_image.mp hM_mem with ⟨i, _, hi⟩
    rw [← hi]
    exact hlac (j.succAbove i) (Fin.succAbove_ne j i)
  set r : ℝ := 1 / (((n + 1 : ℕ) : ℝ) + 1)
  have hr0 : 0 < r := by positivity
  have hr_half : r ≤ 1 / 2 := by
    dsimp [r]
    rw [one_div_le_one_div (by positivity) (by positivity)]
    push_cast
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set δ : ℝ := 1 / (((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) + 1) * (M : ℝ))
  have hδ0 : 0 < δ := by
    have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    positivity
  have hvj0 : (0 : ℝ) < (v j : ℝ) := Nat.cast_pos.mpr (hpos j)
  have hlen : 2 * r ≤ (t0 + δ) * (v j : ℝ) - (t0 - δ) * (v j : ℝ) := by
    have hsub : (t0 + δ) * (v j : ℝ) - (t0 - δ) * (v j : ℝ) = 2 * δ * (v j : ℝ) := by ring
    rw [hsub]
    have hM_lac' : ((n : ℝ) + 1) * (M : ℝ) ≤ (v j : ℝ) := by exact_mod_cast hM_lac
    have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hcalc : δ * (((n : ℝ) + 1) * (M : ℝ)) = r := by
      dsimp [δ, r]
      field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt hM0]
    nlinarith
  obtain ⟨y, hya, hyb, hyr⟩ := interval_hit_distNearestInt hr0 hr_half hlen
  refine ⟨y / (v j : ℝ), ?_⟩
  intro i
  by_cases hij : i = j
  · subst hij
    have : y / (v i : ℝ) * (v i : ℝ) = y := div_mul_cancel₀ y (ne_of_gt hvj0)
    rw [this]; exact hyr
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
    subst hk
    have ht_lo : t0 - δ ≤ y / (v j : ℝ) := (le_div_iff₀ hvj0).mpr hya
    have ht_hi : y / (v j : ℝ) ≤ t0 + δ := (div_le_iff₀ hvj0).mpr hyb
    have hdiff : |t0 - y / (v j : ℝ)| ≤ δ := by
      rw [abs_le]; constructor <;> linarith
    have hsub := distNearestInt_sub_le (t0 * (w k : ℝ)) (y / (v j : ℝ) * (w k : ℝ))
    have habs : |t0 * (w k : ℝ) - y / (v j : ℝ) * (w k : ℝ)| ≤ δ * (M : ℝ) := by
      have hf : t0 * (w k : ℝ) - y / (v j : ℝ) * (w k : ℝ) =
          (t0 - y / (v j : ℝ)) * (w k : ℝ) := by ring
      have hwk_abs : |(w k : ℝ)| = (w k : ℝ) := abs_of_nonneg (Nat.cast_nonneg (w k))
      rw [hf, abs_mul, hwk_abs]
      have hwM : (w k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hM_le k)
      exact mul_le_mul hdiff hwM (Nat.cast_nonneg _) (le_of_lt hδ0)
    have hgap : 1 / ((n : ℝ) + 1) - δ * (M : ℝ) = r := by
      have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      dsimp [δ, r]
      push_cast
      field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt hM0]
      ring
    have htk := ht0 k
    change 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ distNearestInt (y / (v j : ℝ) * (w k : ℝ))
    linarith

lemma cont_filter_2 {n : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 4) (v : Fin n → ℕ)
    (j : Fin n) (hodd : ¬ 2 ∣ v j) (t0 : ℝ)
    (hgood : ∀ i ≠ j, 2 ∣ v i ∧ δ ≤ distNearestInt (t0 * ((v i / 2 : ℕ) : ℝ))) :
    ∃ t : ℝ, ∀ i : Fin n, δ ≤ distNearestInt (t * (v i : ℝ)) := by
  have hstep : ∀ k : ℕ, ∀ i ≠ j,
      distNearestInt ((t0 + (k : ℝ)) / 2 * (v i : ℝ)) =
      distNearestInt (t0 * ((v i / 2 : ℕ) : ℝ)) := by
    intro k i hij
    have hd : 2 ∣ v i := (hgood i hij).1
    have h2 : (v i : ℝ) = 2 * ((v i / 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd).symm
    have heq : (t0 + (k : ℝ)) / 2 * (v i : ℝ) =
        t0 * ((v i / 2 : ℕ) : ℝ) + (((k * (v i / 2) : ℕ) : ℤ) : ℝ) := by
      rw [h2, Int.cast_natCast, Nat.cast_mul]; ring
    rw [heq, distNearestInt_add_int]
  by_cases h0 : δ ≤ distNearestInt (t0 / 2 * (v j : ℝ))
  · refine ⟨t0 / 2, ?_⟩
    intro i
    by_cases hij : i = j
    · subst hij; exact h0
    · have hs := hstep 0 i hij
      simp only [Nat.cast_zero, add_zero] at hs
      rw [hs]; exact (hgood i hij).2
  · refine ⟨(t0 + 1) / 2, ?_⟩
    intro i
    by_cases hij : i = j
    · subst hij
      push Not at h0
      have hvodd : v i % 2 = 1 := by omega
      have hv2 : (v i : ℝ) = 2 * ((v i / 2 : ℕ) : ℝ) + 1 := by
        have : v i = 2 * (v i / 2) + 1 := by omega
        exact_mod_cast this
      have hdiff : (t0 + 1) / 2 * (v i : ℝ) =
          (t0 / 2 * (v i : ℝ) + 1 / 2) + (((v i / 2 : ℕ) : ℤ) : ℝ) := by
        rw [hv2, Int.cast_natCast]; ring
      rw [hdiff, distNearestInt_add_int]
      have hlt : distNearestInt (t0 / 2 * (v i : ℝ)) < 1 / 4 := lt_of_lt_of_le h0 hδ
      rw [le_distNearestInt_iff]
      intro k
      have h1 : |t0 / 2 * (v i : ℝ) - (round (t0 / 2 * (v i : ℝ)) : ℝ)| < 1 / 4 := hlt
      have h2 : (1 / 2 : ℝ) ≤
          |(round (t0 / 2 * (v i : ℝ)) : ℝ) + 1 / 2 - (k : ℝ)| := by
        have htri := abs_sub_round_le_abs_sub (1 / 2 : ℝ) (k - round (t0 / 2 * (v i : ℝ)))
        have hhalf : distNearestInt (1 / 2 : ℝ) = 1 / 2 := by
          rw [distNearestInt_eq_min_fract]
          have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
            Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
          rw [hfr]; norm_num
        rw [hhalf] at htri
        have heq : (1 / 2 : ℝ) - ((k - round (t0 / 2 * (v i : ℝ)) : ℤ) : ℝ) =
            (round (t0 / 2 * (v i : ℝ)) : ℝ) + 1 / 2 - (k : ℝ) := by
          push_cast; ring
        rw [← heq]; exact htri
      have htri : |(round (t0 / 2 * (v i : ℝ)) : ℝ) + 1 / 2 - (k : ℝ)| ≤
          |t0 / 2 * (v i : ℝ) + 1 / 2 - (k : ℝ)| +
          |t0 / 2 * (v i : ℝ) - (round (t0 / 2 * (v i : ℝ)) : ℝ)| := by
        have : (round (t0 / 2 * (v i : ℝ)) : ℝ) + 1 / 2 - (k : ℝ) =
            (t0 / 2 * (v i : ℝ) + 1 / 2 - (k : ℝ)) -
            (t0 / 2 * (v i : ℝ) - (round (t0 / 2 * (v i : ℝ)) : ℝ)) := by ring
        rw [this]; exact abs_sub _ _
      linarith
    · have hs := hstep 1 i hij
      simp only [Nat.cast_one] at hs
      rw [hs]; exact (hgood i hij).2

lemma cont_filter_3_one_bad (x : ℝ) {u : ℕ} (hu : ¬ 3 ∣ u) :
    ∃ k0 : Fin 3, ∀ k : Fin 3, k ≠ k0 →
      (1 / 6 : ℝ) ≤ distNearestInt (x + (k.val : ℝ) * (u : ℝ) / 3) := by
  by_contra hall
  push Not at hall
  have h2 : ∃ k1 k2 : Fin 3, k1 ≠ k2 ∧
      distNearestInt (x + (k1.val : ℝ) * (u : ℝ) / 3) < 1 / 6 ∧
      distNearestInt (x + (k2.val : ℝ) * (u : ℝ) / 3) < 1 / 6 := by
    obtain ⟨k1, hk1ne, hk1⟩ := hall 0
    obtain ⟨k2, hk2ne, hk2⟩ := hall k1
    exact ⟨k1, k2, hk2ne.symm, hk1, hk2⟩
  obtain ⟨k1, k2, hne, hlt1, hlt2⟩ := h2
  set y1 := x + (k1.val : ℝ) * (u : ℝ) / 3
  set y2 := x + (k2.val : ℝ) * (u : ℝ) / 3
  have hd : distNearestInt (y1 - y2) < 1 / 3 := by
    have hle := abs_sub_round_le_abs_sub (y1 - y2) (round y1 - round y2)
    have hsplit : y1 - y2 - ((round y1 - round y2 : ℤ) : ℝ) =
        (y1 - (round y1 : ℝ)) - (y2 - (round y2 : ℝ)) := by push_cast; ring
    have htri : |(y1 - (round y1 : ℝ)) - (y2 - (round y2 : ℝ))| ≤
        |y1 - (round y1 : ℝ)| + |y2 - (round y2 : ℝ)| := abs_sub _ _
    rw [hsplit] at hle
    unfold distNearestInt at hlt1 hlt2
    linarith
  have hndvd : ¬ (3 : ℤ) ∣ (((k1.val : ℤ) - (k2.val : ℤ)) * (u : ℤ)) := by
    intro h3
    have hp3 : Nat.Prime 3 := by decide
    have hp3z : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp3)
    rcases hp3z.dvd_or_dvd h3 with h3a | h3b
    · have hk1 : k1.val < 3 := k1.isLt
      have hk2 : k2.val < 3 := k2.isLt
      have hne' : k1.val ≠ k2.val := fun h => hne (Fin.ext h)
      omega
    · exact hu (Int.natCast_dvd_natCast.mp h3b)
  have hge : (1 / 3 : ℝ) ≤ distNearestInt (y1 - y2) := by
    have heq : y1 - y2 =
        ((((k1.val : ℤ) - (k2.val : ℤ)) * (u : ℤ) : ℤ) : ℝ) / (3 : ℕ) := by
      dsimp [y1, y2]; push_cast; ring
    rw [heq]
    set a : ℤ := ((k1.val : ℤ) - (k2.val : ℤ)) * (u : ℤ)
    have hmod_ne : a % 3 ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
    have hmod_ge : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
    have hmod_lt : a % 3 < 3 := Int.emod_lt_of_pos a (by norm_num)
    have hbr := discrete_bridge (N := 3) (p := 3) (by omega) (by omega) a (by omega) (by omega)
    simpa using hbr
  linarith

lemma cont_filter_3 {n : ℕ} (v : Fin n → ℕ) (S : Finset (Fin n)) (hScard : S.card ≤ 2)
    (hdiv : ∀ i ∉ S, 3 ∣ v i) (hndiv : ∀ i ∈ S, ¬ 3 ∣ v i) (t0 : ℝ)
    (hgood : ∀ i ∉ S, (1 / 6 : ℝ) ≤ distNearestInt (t0 * ((v i / 3 : ℕ) : ℝ))) :
    ∃ t : ℝ, ∀ i : Fin n, (1 / 6 : ℝ) ≤ distNearestInt (t * (v i : ℝ)) := by
  have hbad : ∀ i ∈ S, ∃ k0 : Fin 3, ∀ k : Fin 3, k ≠ k0 →
      (1 / 6 : ℝ) ≤ distNearestInt ((t0 + (k.val : ℝ)) / 3 * (v i : ℝ)) := by
    intro i hi
    obtain ⟨k0, hk0⟩ := cont_filter_3_one_bad (t0 * (v i : ℝ) / 3) (hndiv i hi)
    refine ⟨k0, fun k hk => ?_⟩
    have heq : (t0 + (k.val : ℝ)) / 3 * (v i : ℝ) =
        t0 * (v i : ℝ) / 3 + (k.val : ℝ) * (v i : ℝ) / 3 := by ring
    rw [heq]; exact hk0 k hk
  have hex : ∃ k : Fin 3, ∀ i ∈ S,
      (1 / 6 : ℝ) ≤ distNearestInt ((t0 + (k.val : ℝ)) / 3 * (v i : ℝ)) := by
    classical
    let f : Fin n → Fin 3 := fun i =>
      if hi : i ∈ S then Classical.choose (hbad i hi) else 0
    have hlt : (S.image f).card < (Finset.univ : Finset (Fin 3)).card := by
      calc (S.image f).card ≤ S.card := Finset.card_image_le
        _ ≤ 2 := hScard
        _ < 3 := by norm_num
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨k, fun i hi => ?_⟩
    have hne : k ≠ f i := fun heq => hk (heq ▸ Finset.mem_image_of_mem f hi)
    have hspec := Classical.choose_spec (hbad i hi)
    have hfi : f i = Classical.choose (hbad i hi) := dite_eq_left hi
    rw [hfi] at hne
    exact hspec k hne
  obtain ⟨k, hk⟩ := hex
  refine ⟨(t0 + (k.val : ℝ)) / 3, ?_⟩
  intro i
  by_cases hi : i ∈ S
  · exact hk i hi
  · have hd : 3 ∣ v i := hdiv i hi
    have h3 : (v i : ℝ) = 3 * ((v i / 3 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hd).symm
    have heq : (t0 + (k.val : ℝ)) / 3 * (v i : ℝ) =
        t0 * ((v i / 3 : ℕ) : ℝ) + (((k.val * (v i / 3) : ℕ) : ℤ) : ℝ) := by
      rw [h3, Int.cast_natCast, Nat.cast_mul]; ring
    rw [heq, distNearestInt_add_int]
    exact hgood i hi

def pval (p : ℕ) (x : ℤ) : ℕ := x.natAbs.factorization p

def qnat (p m : ℕ) (x : ℤ) : ℤ := (x % ((p ^ (m + 1) : ℕ) : ℤ)) / ((p ^ m : ℕ) : ℤ)

def qval (p m : ℕ) (x : ℤ) : ZMod p := (qnat p m x : ZMod p)

def rval (p : ℕ) (x : ℤ) : ZMod p := ((x / ((p ^ pval p x : ℕ) : ℤ)) : ZMod p)

lemma pval_dvd {p : ℕ} (x : ℤ) : ((p ^ pval p x : ℕ) : ℤ) ∣ x :=
  Int.natCast_dvd.mpr (Nat.ordProj_dvd x.natAbs p)

lemma not_dvd_succ_pval {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    ¬ ((p ^ (pval p x + 1) : ℕ) : ℤ) ∣ x := by
  rw [Int.natCast_dvd]
  have hne : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  intro hd
  have hle := (hp.pow_dvd_iff_le_factorization hne).mp hd
  change pval p x + 1 ≤ pval p x at hle
  omega

lemma pval_eq_iff {p k : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    pval p x = k ↔ ((p ^ k : ℕ) : ℤ) ∣ x ∧ ¬ ((p ^ (k + 1) : ℕ) : ℤ) ∣ x := by
  have hne : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  rw [Int.natCast_dvd, Int.natCast_dvd]
  rw [hp.pow_dvd_iff_le_factorization hne, hp.pow_dvd_iff_le_factorization hne]
  change pval p x = k ↔ k ≤ pval p x ∧ ¬ k + 1 ≤ pval p x
  omega

lemma le_pval_iff {p k : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    k ≤ pval p x ↔ ((p ^ k : ℕ) : ℤ) ∣ x := by
  have hne : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  rw [Int.natCast_dvd, hp.pow_dvd_iff_le_factorization hne]
  rfl

lemma pval_neg (p : ℕ) (x : ℤ) : pval p (-x) = pval p x := by
  simp [pval]

lemma pval_mul {p : ℕ} {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    pval p (x * y) = pval p x + pval p y := by
  unfold pval
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hx)
    (Int.natAbs_ne_zero.mpr hy)]
  rfl

lemma pval_mul_coprime {p : ℕ} (hp : p.Prime) {lam x : ℤ} (hlam : ¬ (p : ℤ) ∣ lam) :
    pval p (lam * x) = pval p x := by
  by_cases hx : x = 0
  · simp [hx, pval]
  · have hlam0 : lam ≠ 0 := by
      intro h0; exact hlam (h0 ▸ dvd_zero _)
    rw [pval_mul hlam0 hx]
    have h0 : pval p lam = 0 := by
      rw [pval_eq_iff hp hlam0]
      simp [hlam]
    omega

lemma rval_ne_zero {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    rval p x ≠ 0 := by
  unfold rval
  intro h0
  set k := pval p x
  have hd : (p : ℤ) ∣ x / ((p ^ k : ℕ) : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
  rcases hd with ⟨c, hc⟩
  have hdiv : ((p ^ k : ℕ) : ℤ) * (x / ((p ^ k : ℕ) : ℤ)) = x :=
    Int.mul_ediv_cancel' (pval_dvd x)
  have hsucc : ((p ^ (k + 1) : ℕ) : ℤ) ∣ x := by
    refine ⟨c, ?_⟩
    calc x = ((p ^ k : ℕ) : ℤ) * (x / ((p ^ k : ℕ) : ℤ)) := hdiv.symm
      _ = ((p ^ k : ℕ) : ℤ) * ((p : ℤ) * c) := by rw [hc]
      _ = ((p ^ (k + 1) : ℕ) : ℤ) * c := by push_cast [pow_succ]; ring
  exact not_dvd_succ_pval hp hx hsucc

lemma rval_neg {p : ℕ} (x : ℤ) : rval p (-x) = -rval p x := by
  unfold rval
  rw [pval_neg]
  have hd : ((p ^ pval p x : ℕ) : ℤ) ∣ x := pval_dvd x
  have hdiv : (-x) / ((p ^ pval p x : ℕ) : ℤ) = -(x / ((p ^ pval p x : ℕ) : ℤ)) :=
    Int.neg_ediv_of_dvd hd
  rw [hdiv, Int.cast_neg]

lemma rval_mul_coprime {p : ℕ} (hp : p.Prime) {lam x : ℤ} (hlam : ¬ (p : ℤ) ∣ lam) :
    rval p (lam * x) = (lam : ZMod p) * rval p x := by
  unfold rval
  rw [pval_mul_coprime hp hlam]
  have hd : ((p ^ pval p x : ℕ) : ℤ) ∣ x := pval_dvd x
  have hdiv : lam * x / ((p ^ pval p x : ℕ) : ℤ) = lam * (x / ((p ^ pval p x : ℕ) : ℤ)) :=
    Int.mul_ediv_assoc lam hd
  rw [hdiv, Int.cast_mul]

lemma qnat_nonneg {p m : ℕ} (hp : 0 < p) (x : ℤ) : 0 ≤ qnat p m x := by
  unfold qnat
  have hM : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by positivity
  have hN : (0 : ℤ) < ((p ^ (m + 1) : ℕ) : ℤ) := by positivity
  exact Int.ediv_nonneg (Int.emod_nonneg x (ne_of_gt hN)) (le_of_lt hM)

lemma qnat_lt {p m : ℕ} (hp : 0 < p) (x : ℤ) : qnat p m x < (p : ℤ) := by
  unfold qnat
  have hM : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by positivity
  have hN : (0 : ℤ) < ((p ^ (m + 1) : ℕ) : ℤ) := by positivity
  rw [Int.ediv_lt_iff_lt_mul hM]
  have hlt : x % ((p ^ (m + 1) : ℕ) : ℤ) < ((p ^ (m + 1) : ℕ) : ℤ) :=
    Int.emod_lt_of_pos x hN
  have heq : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by
    push_cast [pow_succ]; ring
  linarith

lemma emod_decomp {p m : ℕ} (x : ℤ) :
    x % ((p ^ (m + 1) : ℕ) : ℤ) =
    qnat p m x * ((p ^ m : ℕ) : ℤ) + x % ((p ^ m : ℕ) : ℤ) := by
  unfold qnat
  set M : ℤ := ((p ^ m : ℕ) : ℤ)
  set N : ℤ := ((p ^ (m + 1) : ℕ) : ℤ)
  have hdvd : M ∣ N := by
    refine ⟨(p : ℤ), ?_⟩
    dsimp [M, N]; push_cast [pow_succ]; ring
  have h1 := Int.mul_ediv_add_emod (x % N) M
  have h2 : (x % N) % M = x % M := Int.emod_emod_of_dvd x hdvd
  rw [h2, mul_comm] at h1
  exact h1.symm

lemma qval_eq_of_mod_eq {p m : ℕ} {x y : ℤ}
    (h : x % ((p ^ (m + 1) : ℕ) : ℤ) = y % ((p ^ (m + 1) : ℕ) : ℤ)) :
    qval p m x = qval p m y := by
  unfold qval qnat
  rw [h]

lemma qval_good {p m : ℕ} (hp : 2 ≤ p) (x : ℤ)
    (h0 : qval p m x ≠ 0) (hm1 : qval p m x ≠ (-1 : ZMod p)) :
    ((p ^ (m + 1) : ℕ) : ℤ) ≤ (p : ℤ) * (x % ((p ^ (m + 1) : ℕ) : ℤ)) ∧
    (p : ℤ) * (x % ((p ^ (m + 1) : ℕ) : ℤ)) ≤
      ((p : ℤ) - 1) * ((p ^ (m + 1) : ℕ) : ℤ) := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 ≤ qnat p m x := qnat_nonneg hp0 x
  have hqp : qnat p m x < (p : ℤ) := qnat_lt hp0 x
  have hne0 : qnat p m x ≠ 0 := by
    intro h; apply h0; simp [qval, h]
  have hnep : qnat p m x ≠ (p : ℤ) - 1 := by
    intro h; apply hm1
    have hc : ((qnat p m x : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by
      rw [h]; push_cast; simp
    simpa [qval] using hc
  have hqlo : 1 ≤ qnat p m x := by omega
  have hqhi : qnat p m x ≤ (p : ℤ) - 2 := by omega
  have hdec := emod_decomp (p := p) (m := m) x
  set M : ℤ := ((p ^ m : ℕ) : ℤ)
  set N : ℤ := ((p ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hr0 : 0 ≤ x % M := Int.emod_nonneg x (ne_of_gt hMpos)
  have hrM : x % M < M := Int.emod_lt_of_pos x hMpos
  have hNp : N = (p : ℤ) * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  have hloM : M ≤ x % N := by rw [hdec]; nlinarith
  have hhiM : x % N < ((p : ℤ) - 1) * M := by rw [hdec]; nlinarith
  constructor
  · calc N = (p : ℤ) * M := hNp
      _ ≤ (p : ℤ) * (x % N) := by nlinarith
  · calc (p : ℤ) * (x % N) ≤ (p : ℤ) * (((p : ℤ) - 1) * M) := by nlinarith
      _ = ((p : ℤ) - 1) * ((p : ℤ) * M) := by ring
      _ = ((p : ℤ) - 1) * N := by rw [← hNp]

lemma top_level_good {p m : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) (hm : pval p x = m) :
    ((p ^ (m + 1) : ℕ) : ℤ) ≤ (p : ℤ) * (x % ((p ^ (m + 1) : ℕ) : ℤ)) ∧
    (p : ℤ) * (x % ((p ^ (m + 1) : ℕ) : ℤ)) ≤
      ((p : ℤ) - 1) * ((p ^ (m + 1) : ℕ) : ℤ) := by
  have hp0 : 0 < p := hp.pos
  set M : ℤ := ((p ^ m : ℕ) : ℤ)
  set N : ℤ := ((p ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hd : M ∣ x := by dsimp [M]; rw [← hm]; exact pval_dvd x
  have hnd : ¬ N ∣ x := by
    have := not_dvd_succ_pval hp hx
    rwa [hm] at this
  have hrem0 : x % M = 0 := Int.emod_eq_zero_of_dvd hd
  have hdec := emod_decomp (p := p) (m := m) x
  rw [hrem0, add_zero] at hdec
  have hq0 : 0 ≤ qnat p m x := qnat_nonneg hp0 x
  have hqp : qnat p m x < (p : ℤ) := qnat_lt hp0 x
  have hqne0 : qnat p m x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdec
    exact hnd (Int.dvd_of_emod_eq_zero hdec)
  have hqlo : 1 ≤ qnat p m x := by omega
  have hqhi : qnat p m x ≤ (p : ℤ) - 1 := by omega
  have hNp : N = (p : ℤ) * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  have hloM : M ≤ x % N := by rw [hdec]; change M ≤ qnat p m x * M; nlinarith
  have hhiM : x % N ≤ ((p : ℤ) - 1) * M := by
    rw [hdec]; change qnat p m x * M ≤ ((p : ℤ) - 1) * M; nlinarith
  constructor
  · calc N = (p : ℤ) * M := hNp
      _ ≤ (p : ℤ) * (x % N) := by nlinarith
  · calc (p : ℤ) * (x % N) ≤ (p : ℤ) * (((p : ℤ) - 1) * M) := by nlinarith
      _ = ((p : ℤ) - 1) * ((p : ℤ) * M) := by ring
      _ = ((p : ℤ) - 1) * N := by rw [← hNp]

lemma qval_add_carry {p m : ℕ} (hp : 0 < p) (x y : ℤ) :
    qval p m (x + y) = qval p m x + qval p m y ∨
    qval p m (x + y) = qval p m x + qval p m y + 1 := by
  set M : ℤ := ((p ^ m : ℕ) : ℤ)
  set N : ℤ := ((p ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hNpos : 0 < N := by positivity
  have hNp : N = (p : ℤ) * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  have hdx := emod_decomp (p := p) (m := m) x
  have hdy := emod_decomp (p := p) (m := m) y
  have hdxy := emod_decomp (p := p) (m := m) (x + y)
  have hrx0 : 0 ≤ x % M := Int.emod_nonneg x (ne_of_gt hMpos)
  have hrxM : x % M < M := Int.emod_lt_of_pos x hMpos
  have hry0 : 0 ≤ y % M := Int.emod_nonneg y (ne_of_gt hMpos)
  have hryM : y % M < M := Int.emod_lt_of_pos y hMpos
  have hcongr : N ∣ ((x + y) % N - (x % N + y % N)) := by
    have h1 : (x + y) % N ≡ x + y [ZMOD N] := Int.mod_modEq (x + y) N
    have h2 : x % N + y % N ≡ x + y [ZMOD N] :=
      Int.ModEq.add (Int.mod_modEq x N) (Int.mod_modEq y N)
    exact (Int.modEq_iff_dvd.mp (h2.trans h1.symm))
  by_cases hc : x % M + y % M < M
  · left
    have hrm : (x + y) % M = x % M + y % M := by
      rw [Int.add_emod, Int.emod_eq_of_lt (by omega) hc]
    have hdiff : ((x + y) % N - (x % N + y % N)) =
        (qnat p m (x + y) - (qnat p m x + qnat p m y)) * M := by
      rw [hdxy, hdx, hdy, hrm]; ring
    rw [hdiff, hNp] at hcongr
    have hd : (p : ℤ) ∣ (qnat p m (x + y) - (qnat p m x + qnat p m y)) := by
      rcases hcongr with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : (qnat p m (x + y) - (qnat p m x + qnat p m y)) * M = ((p : ℤ) * t) * M := by
        linarith
      exact mul_right_cancel₀ (ne_of_gt hMpos) hmul
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    simp only [Int.cast_sub, Int.cast_add, sub_eq_zero] at hz
    exact hz
  · right
    have hrm : (x + y) % M = x % M + y % M - M := by
      rw [Int.add_emod]
      have hsub : (x % M + y % M) = (x % M + y % M - M) + M := by ring
      conv_lhs => rw [hsub]
      rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hdiff : ((x + y) % N - (x % N + y % N)) =
        (qnat p m (x + y) - (qnat p m x + qnat p m y + 1)) * M := by
      rw [hdxy, hdx, hdy, hrm]; ring
    rw [hdiff, hNp] at hcongr
    have hd : (p : ℤ) ∣ (qnat p m (x + y) - (qnat p m x + qnat p m y + 1)) := by
      rcases hcongr with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hmul : (qnat p m (x + y) - (qnat p m x + qnat p m y + 1)) * M =
          ((p : ℤ) * t) * M := by linarith
      exact mul_right_cancel₀ (ne_of_gt hMpos) hmul
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    simp only [Int.cast_sub, Int.cast_add, Int.cast_one, sub_eq_zero] at hz
    exact hz

lemma qval_add_of_dvd {p m : ℕ} (hp : 0 < p) {x y : ℤ} (hy : ((p ^ m : ℕ) : ℤ) ∣ y) :
    qval p m (x + y) = qval p m x + qval p m y := by
  set M : ℤ := ((p ^ m : ℕ) : ℤ)
  set N : ℤ := ((p ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hNp : N = (p : ℤ) * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  have hry0 : y % M = 0 := Int.emod_eq_zero_of_dvd hy
  have hrm : (x + y) % M = x % M := by
    rw [Int.add_emod, hry0, add_zero, Int.emod_emod]
  have hdx := emod_decomp (p := p) (m := m) x
  have hdy := emod_decomp (p := p) (m := m) y
  have hdxy := emod_decomp (p := p) (m := m) (x + y)
  have hcongr : N ∣ ((x + y) % N - (x % N + y % N)) := by
    have h1 : (x + y) % N ≡ x + y [ZMOD N] := Int.mod_modEq (x + y) N
    have h2 : x % N + y % N ≡ x + y [ZMOD N] :=
      Int.ModEq.add (Int.mod_modEq x N) (Int.mod_modEq y N)
    exact Int.modEq_iff_dvd.mp (h2.trans h1.symm)
  have hdiff : (x + y) % N - (x % N + y % N) =
      (qnat p m (x + y) - (qnat p m x + qnat p m y)) * M := by
    rw [hdxy, hdx, hdy, hrm, hry0]; ring
  rw [hdiff, hNp] at hcongr
  have hd : (p : ℤ) ∣ (qnat p m (x + y) - (qnat p m x + qnat p m y)) := by
    rcases hcongr with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : (qnat p m (x + y) - (qnat p m x + qnat p m y)) * M = ((p : ℤ) * t) * M := by
      linarith
    exact mul_right_cancel₀ (ne_of_gt hMpos) hmul
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  simp only [Int.cast_sub, Int.cast_add, sub_eq_zero] at hz
  exact hz

lemma qval_mul_pow {p m : ℕ} (hp : 0 < p) (u : ℤ) :
    qval p m (u * ((p ^ m : ℕ) : ℤ)) = (u : ZMod p) := by
  set M : ℤ := ((p ^ m : ℕ) : ℤ)
  set N : ℤ := ((p ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hNp : N = (p : ℤ) * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  unfold qval qnat
  have hmod : (u * M) % N = (u % (p : ℤ)) * M := by
    rw [hNp, mul_comm (p : ℤ) M, mul_comm u M, Int.mul_emod_mul_of_pos u (p : ℤ) hMpos, mul_comm]
  rw [hmod, Int.mul_ediv_cancel _ (ne_of_gt hMpos)]
  exact ZMod.intCast_mod u p

lemma qval_mul_lambda_gt {p m j : ℕ} (hjm : j < m) (k : ℤ) {x : ℤ}
    (hx : ((p ^ (j + 1) : ℕ) : ℤ) ∣ x) :
    qval p m ((1 + k * ((p ^ (m - j) : ℕ) : ℤ)) * x) = qval p m x := by
  apply qval_eq_of_mod_eq
  rcases hx with ⟨u, rfl⟩
  have heq : (1 + k * ((p ^ (m - j) : ℕ) : ℤ)) * (((p ^ (j + 1) : ℕ) : ℤ) * u) =
      ((p ^ (j + 1) : ℕ) : ℤ) * u + ((p ^ (m + 1) : ℕ) : ℤ) * (k * u) := by
    have hpow : (p ^ (m - j) : ℕ) * (p ^ (j + 1) : ℕ) = p ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    have hcast : ((p ^ (m - j) : ℕ) : ℤ) * ((p ^ (j + 1) : ℕ) : ℤ) =
        ((p ^ (m + 1) : ℕ) : ℤ) := by exact_mod_cast hpow
    calc (1 + k * ((p ^ (m - j) : ℕ) : ℤ)) * (((p ^ (j + 1) : ℕ) : ℤ) * u)
        = ((p ^ (j + 1) : ℕ) : ℤ) * u +
          (((p ^ (m - j) : ℕ) : ℤ) * ((p ^ (j + 1) : ℕ) : ℤ)) * (k * u) := by ring
      _ = ((p ^ (j + 1) : ℕ) : ℤ) * u + ((p ^ (m + 1) : ℕ) : ℤ) * (k * u) := by rw [hcast]
  rw [heq, Int.add_mul_emod_self_left]

lemma qval_mul_lambda_eq {p m j : ℕ} (hp : 0 < p) (hjm : j < m) (k : ℤ) {x : ℤ}
    (hj : pval p x = j) :
    qval p m ((1 + k * ((p ^ (m - j) : ℕ) : ℤ)) * x) =
    qval p m x + (k : ZMod p) * rval p x := by
  have hdiv : ((p ^ j : ℕ) : ℤ) * (x / ((p ^ j : ℕ) : ℤ)) = x := by
    rw [← hj]; exact Int.mul_ediv_cancel' (pval_dvd x)
  set u : ℤ := x / ((p ^ j : ℕ) : ℤ)
  have hpow : (p ^ (m - j) : ℕ) * (p ^ j : ℕ) = p ^ m := by
    rw [← pow_add]; congr 1; omega
  have hcast : ((p ^ (m - j) : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ) = ((p ^ m : ℕ) : ℤ) := by
    exact_mod_cast hpow
  have heq : (1 + k * ((p ^ (m - j) : ℕ) : ℤ)) * x =
      x + (k * u) * ((p ^ m : ℕ) : ℤ) := by
    calc (1 + k * ((p ^ (m - j) : ℕ) : ℤ)) * x
        = x + k * ((p ^ (m - j) : ℕ) : ℤ) * x := by ring
      _ = x + k * ((p ^ (m - j) : ℕ) : ℤ) * (((p ^ j : ℕ) : ℤ) * u) := by rw [← hdiv]
      _ = x + (k * u) * (((p ^ (m - j) : ℕ) : ℤ) * ((p ^ j : ℕ) : ℤ)) := by ring
      _ = x + (k * u) * ((p ^ m : ℕ) : ℤ) := by rw [hcast]
  rw [heq, qval_add_of_dvd hp (dvd_mul_left _ _), qval_mul_pow hp (k * u)]
  simp [rval, hj, u]

lemma qval_mul_top {p m : ℕ} (hp : 0 < p) (lam : ℤ) {x : ℤ}
    (hx : ((p ^ m : ℕ) : ℤ) ∣ x) :
    qval p m (lam * x) = (lam : ZMod p) * qval p m x := by
  rcases hx with ⟨u, rfl⟩
  have h1 : lam * (((p ^ m : ℕ) : ℤ) * u) = (lam * u) * ((p ^ m : ℕ) : ℤ) := by ring
  have h2 : ((p ^ m : ℕ) : ℤ) * u = u * ((p ^ m : ℕ) : ℤ) := by ring
  rw [h1, h2, qval_mul_pow hp, qval_mul_pow hp, Int.cast_mul]

lemma qval_eq_rval_top {p m : ℕ} (hp : 0 < p) {x : ℤ} (hm : pval p x = m) :
    qval p m x = rval p x := by
  have hdiv : ((p ^ m : ℕ) : ℤ) * (x / ((p ^ m : ℕ) : ℤ)) = x := by
    rw [← hm]; exact Int.mul_ediv_cancel' (pval_dvd x)
  have h1 : x = (x / ((p ^ m : ℕ) : ℤ)) * ((p ^ m : ℕ) : ℤ) := by linarith
  nth_rw 1 [h1]
  rw [qval_mul_pow hp]
  simp [rval, hm]

lemma lambda_coprime {p m j : ℕ} (hp : p.Prime) (hjm : j < m) (k : ℤ) :
    ¬ (p : ℤ) ∣ (1 + k * ((p ^ (m - j) : ℕ) : ℤ)) := by
  intro hd
  have hpm : (p : ℤ) ∣ ((p ^ (m - j) : ℕ) : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : m - j ≠ 0)
  have hd2 : (p : ℤ) ∣ k * ((p ^ (m - j) : ℕ) : ℤ) := dvd_mul_of_dvd_right hpm k
  have hd1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub hd hd2
    simpa using this
  have hle : p ≤ 1 :=
    Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp (by simpa using hd1))
  exact absurd hle (not_le.mpr hp.one_lt)

lemma prime_filter_level {p m j : ℕ} (hp : p.Prime) (hjm : j < m)
    (S : Finset ℤ) (F : ℤ → Finset (ZMod p))
    (hS : ∀ d ∈ S, d ≠ 0 ∧ pval p d = j)
    (hcard : ∑ d ∈ S, (F d).card ≤ p - 1) :
    ∃ k : ℤ, ∀ d ∈ S, qval p m ((1 + k * ((p ^ (m - j) : ℕ) : ℤ)) * d) ∉ F d := by
  have : Fact p.Prime := ⟨hp⟩
  let bad : ℤ → Finset (ZMod p) := fun d =>
    (F d).image (fun f => (f - qval p m d) * (rval p d)⁻¹)
  have hbad_card : ∀ d ∈ S, (bad d).card ≤ (F d).card := fun d _ => Finset.card_image_le
  have hunion : (S.biUnion bad).card < (Finset.univ : Finset (ZMod p)).card := by
    calc (S.biUnion bad).card
        ≤ ∑ d ∈ S, (bad d).card := Finset.card_biUnion_le
      _ ≤ ∑ d ∈ S, (F d).card := Finset.sum_le_sum hbad_card
      _ ≤ p - 1 := hcard
      _ < p := Nat.sub_lt hp.pos (by norm_num)
      _ = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
  obtain ⟨kz, _, hkz⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
  refine ⟨(kz.val : ℤ), ?_⟩
  intro d hd hmem
  have hdj : pval p d = j := (hS d hd).2
  have hd0 : d ≠ 0 := (hS d hd).1
  rw [qval_mul_lambda_eq hp.pos hjm (kz.val : ℤ) hdj] at hmem
  have hcast : ((kz.val : ℤ) : ZMod p) = kz := by simp
  rw [hcast] at hmem
  have hrne : rval p d ≠ 0 := rval_ne_zero hp hd0
  apply hkz
  rw [Finset.mem_biUnion]
  refine ⟨d, hd, Finset.mem_image.mpr ⟨qval p m d + kz * rval p d, hmem, ?_⟩⟩
  simp [mul_assoc, mul_inv_cancel₀ hrne]

lemma prime_filter_down {p m : ℕ} (hp : p.Prime) :
    ∀ (r : ℕ) (S : Finset ℤ) (F : ℤ → Finset (ZMod p)),
      (∀ d ∈ S, d ≠ 0) → r ≤ m →
      (∀ j < r, ∑ d ∈ S.filter (fun d => pval p d = j), (F d).card ≤ p - 1) →
      ∃ lam : ℤ, ¬ (p : ℤ) ∣ lam ∧
        (∀ x : ℤ, ((p ^ r : ℕ) : ℤ) ∣ x → qval p m (lam * x) = qval p m x) ∧
        (∀ d ∈ S, pval p d < r → qval p m (lam * d) ∉ F d) := by
  intro r
  induction r with
  | zero =>
    intro S F _ _ _
    refine ⟨1, ?_, ?_, ?_⟩
    · intro h
      have : p ≤ 1 := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.mp (by simpa using h))
      exact absurd this (not_le.mpr hp.one_lt)
    · intro x _; simp
    · intro d _ h; omega
  | succ r ih =>
    intro S F hS0 hrm hcard
    have hrm' : r < m := by omega
    let Sr := S.filter (fun d => pval p d = r)
    obtain ⟨kr, hkr⟩ := prime_filter_level hp hrm' Sr F
      (fun d hd => ⟨hS0 d (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩)
      (hcard r (Nat.lt_succ_self r))
    set lamr : ℤ := 1 + kr * ((p ^ (m - r) : ℕ) : ℤ)
    have hlamr_cop : ¬ (p : ℤ) ∣ lamr := lambda_coprime hp hrm' kr
    let S' : Finset ℤ := S.image (fun d => lamr * d)
    have hmul_inj : ∀ d1 d2 : ℤ, lamr * d1 = lamr * d2 → d1 = d2 := by
      intro d1 d2 h
      have hlamr0 : lamr ≠ 0 := fun h0 => hlamr_cop (h0 ▸ dvd_zero _)
      exact mul_left_cancel₀ hlamr0 h
    let F' : ℤ → Finset (ZMod p) := fun y =>
      if h : ∃ d ∈ S, lamr * d = y then F (Classical.choose h) else ∅
    have hF'_eq : ∀ d ∈ S, F' (lamr * d) = F d := by
      intro d hd
      have hex : ∃ d0 ∈ S, lamr * d0 = lamr * d := ⟨d, hd, rfl⟩
      simp only [F', dite_eq_left hex]
      have hspec := Classical.choose_spec hex
      have heq := hmul_inj _ _ hspec.2
      rw [heq]
    have hS'0 : ∀ y ∈ S', y ≠ 0 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have hlamr0 : lamr ≠ 0 := fun h0 => hlamr_cop (h0 ▸ dvd_zero _)
      exact mul_ne_zero hlamr0 (hS0 d hd)
    have hcard' : ∀ j < r,
        ∑ y ∈ S'.filter (fun y => pval p y = j), (F' y).card ≤ p - 1 := by
      intro j hj
      have hfilt : S'.filter (fun y => pval p y = j) =
          (S.filter (fun d => pval p d = j)).image (fun d => lamr * d) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image, S']
        constructor
        · rintro ⟨⟨d, hd, rfl⟩, hv⟩
          rw [pval_mul_coprime hp hlamr_cop] at hv
          exact ⟨d, ⟨hd, hv⟩, rfl⟩
        · rintro ⟨d, ⟨hd, hv⟩, rfl⟩
          exact ⟨⟨d, hd, rfl⟩, by rw [pval_mul_coprime hp hlamr_cop]; exact hv⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ h => hmul_inj a b h)]
      have hsum_eq : ∑ d ∈ S.filter (fun d => pval p d = j), (F' (lamr * d)).card =
          ∑ d ∈ S.filter (fun d => pval p d = j), (F d).card := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [hF'_eq d (Finset.mem_filter.mp hd).1]
      rw [hsum_eq]
      exact hcard j (Nat.lt_trans hj (Nat.lt_succ_self r))
    obtain ⟨lam1, hlam1_cop, hlam1_fix, hlam1_good⟩ := ih S' F' hS'0 (le_of_lt hrm') hcard'
    refine ⟨lam1 * lamr, ?_, ?_, ?_⟩
    · intro hd
      have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      rcases hp'.dvd_or_dvd hd with h1 | h2
      · exact hlam1_cop h1
      · exact hlamr_cop h2
    · intro x hx
      rw [mul_assoc]
      have hx' : ((p ^ r : ℕ) : ℤ) ∣ lamr * x := by
        have hpr : ((p ^ r : ℕ) : ℤ) ∣ ((p ^ (r + 1) : ℕ) : ℤ) := by
          refine ⟨(p : ℤ), ?_⟩; push_cast [pow_succ]; ring
        exact dvd_mul_of_dvd_right (dvd_trans hpr hx) lamr
      rw [hlam1_fix (lamr * x) hx', qval_mul_lambda_gt hrm' kr hx]
    · intro d hd hlt
      rw [mul_assoc]
      by_cases hdr : pval p d = r
      · have hdx : ((p ^ r : ℕ) : ℤ) ∣ lamr * d := by
          have : ((p ^ r : ℕ) : ℤ) ∣ d := by rw [← hdr]; exact pval_dvd d
          exact dvd_mul_of_dvd_right this lamr
        rw [hlam1_fix (lamr * d) hdx]
        exact hkr d (Finset.mem_filter.mpr ⟨hd, hdr⟩)
      · have hlt' : pval p (lamr * d) < r := by
          rw [pval_mul_coprime hp hlamr_cop]; omega
        have hgood1 := hlam1_good (lamr * d) (Finset.mem_image_of_mem _ hd) hlt'
        rwa [hF'_eq d hd] at hgood1

lemma prime_filter_cor {n p m i0 : ℕ} (hp : p.Prime) (hpn : p ≤ n + 1) (hi0 : i0 ≤ m)
    (v : Fin n → ℕ) (hpos : ∀ i, 0 < v i)
    (hmax : ∀ i, pval p (v i : ℤ) ≤ m)
    (hsmall : ∀ j < i0,
      (Finset.univ.filter (fun i : Fin n => pval p (v i : ℤ) = j)).card * 2 ≤ p - 1)
    (htop : ∀ i : Fin n, i0 ≤ pval p (v i : ℤ) →
      ((p ^ (m + 1) : ℕ) : ℤ) ≤ (p : ℤ) * ((v i : ℤ) % ((p ^ (m + 1) : ℕ) : ℤ)) ∧
      (p : ℤ) * ((v i : ℤ) % ((p ^ (m + 1) : ℕ) : ℤ)) ≤
      ((p : ℤ) - 1) * ((p ^ (m + 1) : ℕ) : ℤ)) :
    ∃ t : ℝ, ∀ i : Fin n, 1 / ((n : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
  let S : Finset ℤ := Finset.univ.image (fun i : Fin n => (v i : ℤ))
  let F : ℤ → Finset (ZMod p) := fun _ => {0, (-1 : ZMod p)}
  have hS0 : ∀ d ∈ S, d ≠ 0 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    exact Int.natCast_ne_zero.mpr (ne_of_gt (hpos i))
  have hFcard : ∀ d : ℤ, (F d).card ≤ 2 := fun _ => Finset.card_le_two
  have hcard : ∀ j < i0, ∑ d ∈ S.filter (fun d => pval p d = j), (F d).card ≤ p - 1 := by
    intro j hj
    have hsub : (S.filter (fun d => pval p d = j)).card ≤
        (Finset.univ.filter (fun i : Fin n => pval p (v i : ℤ) = j)).card := by
      have heq : S.filter (fun d => pval p d = j) =
          (Finset.univ.filter (fun i : Fin n => pval p (v i : ℤ) = j)).image
          (fun i : Fin n => (v i : ℤ)) := by
        ext d
        simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨a, rfl⟩, hv⟩; exact ⟨a, hv, rfl⟩
        · rintro ⟨a, hv, rfl⟩; exact ⟨⟨a, rfl⟩, hv⟩
      rw [heq]
      exact Finset.card_image_le
    calc ∑ d ∈ S.filter (fun d => pval p d = j), (F d).card
        ≤ ∑ _d ∈ S.filter (fun d => pval p d = j), 2 :=
            Finset.sum_le_sum (fun d _ => hFcard d)
      _ = (S.filter (fun d => pval p d = j)).card * 2 := by simp
      _ ≤ (Finset.univ.filter (fun i : Fin n => pval p (v i : ℤ) = j)).card * 2 :=
          Nat.mul_le_mul_right 2 hsub
      _ ≤ p - 1 := hsmall j hj
  obtain ⟨lam, hlam_cop, hlam_fix, hlam_good⟩ := prime_filter_down hp i0 S F hS0 hi0 hcard
  apply discrete_bridge_mul (N := p ^ (m + 1)) (p := p) (pow_pos hp.pos _) hp.pos hpn v lam
  intro i
  by_cases hi : pval p (v i : ℤ) < i0
  · have hg := hlam_good (v i : ℤ) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hi
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    exact qval_good hp.two_le (lam * (v i : ℤ)) hg.1 hg.2
  · push Not at hi
    by_cases htopm : pval p (v i : ℤ) = m
    · have hne : lam * (v i : ℤ) ≠ 0 := by
        have hlam0 : lam ≠ 0 := fun h0 => hlam_cop (h0 ▸ dvd_zero _)
        exact mul_ne_zero hlam0 (Int.natCast_ne_zero.mpr (ne_of_gt (hpos i)))
      have hv : pval p (lam * (v i : ℤ)) = m := by
        rw [pval_mul_coprime hp hlam_cop, htopm]
      exact top_level_good hp hne hv
    · have hltm : pval p (v i : ℤ) < m := lt_of_le_of_ne (hmax i) htopm
      have hd_i0 : ((p ^ i0 : ℕ) : ℤ) ∣ (v i : ℤ) :=
        (le_pval_iff hp (Int.natCast_ne_zero.mpr (ne_of_gt (hpos i)))).mp hi
      have hfix := hlam_fix (v i : ℤ) hd_i0
      have hti := htop i hi
      have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
      have hMpos : (0 : ℤ) < ((p ^ m : ℕ) : ℤ) := by
        exact_mod_cast pow_pos hp.pos m
      have hq0 : qval p m (v i : ℤ) ≠ 0 := by
        intro hz
        have hqn : qnat p m (v i : ℤ) = 0 := by
          have h0 : 0 ≤ qnat p m (v i : ℤ) := qnat_nonneg hp.pos _
          have hlt : qnat p m (v i : ℤ) < (p : ℤ) := qnat_lt hp.pos _
          have hd : (p : ℤ) ∣ qnat p m (v i : ℤ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
          rcases hd with ⟨c, hc⟩
          have hc0 : c = 0 := by nlinarith
          rw [hc0, mul_zero] at hc; exact hc
        have hdec := emod_decomp (p := p) (m := m) (v i : ℤ)
        rw [hqn, zero_mul, zero_add] at hdec
        have hlt : (v i : ℤ) % ((p ^ m : ℕ) : ℤ) < ((p ^ m : ℕ) : ℤ) :=
          Int.emod_lt_of_pos _ hMpos
        have hNp : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by
          push_cast [pow_succ]; ring
        have h1 := hti.1
        rw [hdec] at h1
        nlinarith
      have hqm1 : qval p m (v i : ℤ) ≠ (-1 : ZMod p) := by
        intro hz
        have hqn : qnat p m (v i : ℤ) = (p : ℤ) - 1 := by
          have h0 : 0 ≤ qnat p m (v i : ℤ) := qnat_nonneg hp.pos _
          have hlt : qnat p m (v i : ℤ) < (p : ℤ) := qnat_lt hp.pos _
          have hz' : ((qnat p m (v i : ℤ) + 1 : ℤ) : ZMod p) = 0 := by
            push_cast
            rw [show (qnat p m (v i : ℤ) : ZMod p) = qval p m (v i : ℤ) from rfl, hz]
            ring
          have hd : (p : ℤ) ∣ qnat p m (v i : ℤ) + 1 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz'
          rcases hd with ⟨c, hc⟩
          have hc1 : c = 1 := by nlinarith
          rw [hc1, mul_one] at hc; omega
        have hdec := emod_decomp (p := p) (m := m) (v i : ℤ)
        rw [hqn] at hdec
        have hrem_ne : (v i : ℤ) % ((p ^ m : ℕ) : ℤ) ≠ 0 := by
          intro h0
          have hd : ((p ^ m : ℕ) : ℤ) ∣ (v i : ℤ) := Int.dvd_of_emod_eq_zero h0
          have hle := (le_pval_iff hp (Int.natCast_ne_zero.mpr (ne_of_gt (hpos i)))).mpr hd
          omega
        have hrem_ge : 0 ≤ (v i : ℤ) % ((p ^ m : ℕ) : ℤ) := Int.emod_nonneg _ (ne_of_gt hMpos)
        have hNp : ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) := by
          push_cast [pow_succ]; ring
        have hgt : ((p : ℤ) - 1) * ((p ^ m : ℕ) : ℤ) <
            (v i : ℤ) % ((p ^ (m + 1) : ℕ) : ℤ) := by
          rw [hdec]; omega
        nlinarith [hti.2]
      rw [← hfix] at hq0 hqm1
      exact qval_good hp.two_le (lam * (v i : ℤ)) hq0 hqm1

lemma lonely_1 : LonelyFor 1 := by
  intro v _ hpos
  refine ⟨1 / (2 * (v 0 : ℝ)), ?_⟩
  intro i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have hv0 : (v 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hpos 0))
  have hmul : 1 / (2 * (v 0 : ℝ)) * (v 0 : ℝ) = 1 / 2 := by field_simp [hv0]
  rw [hmul, distNearestInt_eq_min_fract]
  have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [hfr]; norm_num

lemma lonely_2 : LonelyFor 2 := by
  apply gcd_reduction (by norm_num)
  intro v _ hpos hcop
  have hp3 : Nat.Prime 3 := by decide
  let m := max (pval 3 (v 0 : ℤ)) (pval 3 (v 1 : ℤ))
  by_cases hm : m = 0
  · apply non_multiple_step (k := 3) (by norm_num) (by norm_num) v
    intro i hd
    have hle : 1 ≤ pval 3 (v i : ℤ) :=
      (le_pval_iff hp3 (Int.natCast_ne_zero.mpr (ne_of_gt (hpos i)))).mpr
        (by simpa using Int.natCast_dvd_natCast.mpr hd)
    have hmax : pval 3 (v i : ℤ) ≤ m := by fin_cases i <;> simp [m]
    omega
  · have hmpos : 0 < m := by omega
    obtain ⟨i0, hi0⟩ := hcop 3 hp3
    have hi0_val : pval 3 (v i0 : ℤ) = 0 := by
      rw [pval_eq_iff hp3 (Int.natCast_ne_zero.mpr (ne_of_gt (hpos i0)))]
      simp only [pow_zero, Nat.cast_one, one_dvd, true_and]
      intro hd
      exact hi0 (Int.natCast_dvd_natCast.mp hd)
    have htop_ex : ∃ i1 : Fin 2, pval 3 (v i1 : ℤ) = m := by
      by_cases h : pval 3 (v 0 : ℤ) ≤ pval 3 (v 1 : ℤ)
      · exact ⟨1, by simp [m, max_eq_right h]⟩
      · exact ⟨0, by simp [m, max_eq_left (le_of_not_ge h)]⟩
    obtain ⟨i1, hi1⟩ := htop_ex
    apply prime_filter_cor (p := 3) (m := m) (i0 := m) hp3 (by norm_num) le_rfl v hpos
    · intro i; fin_cases i <;> simp [m]
    · intro j hj
      have hcard : (Finset.univ.filter (fun i : Fin 2 => pval 3 (v i : ℤ) = j)).card ≤ 1 := by
        have hlt : (Finset.univ.filter (fun i : Fin 2 => pval 3 (v i : ℤ) = j)).card <
            (Finset.univ : Finset (Fin 2)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hmem : i1 ∈ Finset.univ.filter (fun i : Fin 2 => pval 3 (v i : ℤ) = j) := by
            rw [heq]; exact Finset.mem_univ i1
          have := (Finset.mem_filter.mp hmem).2
          omega
        simp at hlt; omega
      omega
    · intro i hi
      have hmax : pval 3 (v i : ℤ) ≤ m := by fin_cases i <;> simp [m]
      have hEq : pval 3 (v i : ℤ) = m := le_antisymm hmax hi
      exact top_level_good hp3 (Int.natCast_ne_zero.mpr (ne_of_gt (hpos i))) hEq

lemma lonely_3_one_mult4 {v : Fin 3 → ℕ} (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (j : Fin 3) (h4 : 4 ∣ v j) (hodd : ∀ i ≠ j, ¬ 2 ∣ v i) :
    ∃ t : ℝ, ∀ i : Fin 3, 1 / ((3 : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
  let a : ℕ := v j / 4
  have hva : 4 * a = v j := Nat.mul_div_cancel' h4
  have ha_pos : 0 < a := by
    by_contra h0; have : v j = 0 := by omega
    exact ne_of_gt (hpos j) this
  by_cases hdiv : ∀ i ≠ j, v i ∣ a
  · apply lacunary_step (n := 2) (by norm_num) lonely_2 v hinj hpos j
    intro i hij
    have hle : v i ≤ a := Nat.le_of_dvd ha_pos (hdiv i hij)
    omega
  · push Not at hdiv
    obtain ⟨i1, hi1j, hndvd⟩ := hdiv
    have hex2 : ∃ i2 : Fin 3, i2 ≠ j ∧ i2 ≠ i1 := by
      fin_cases j <;> fin_cases i1 <;> decide
    obtain ⟨i2, hi2j, hi21⟩ := hex2
    let g := Nat.gcd a (v i1)
    let a' := a / g
    let b := v i1 / g
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ ha_pos
    have hga : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a (v i1))
    have hgb : g * b = v i1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right a (v i1))
    have hcop : Nat.Coprime a' b := Nat.coprime_div_gcd_div_gcd hg_pos
    have hb2 : 2 ≤ b := by
      by_contra hlt
      have hb0 : 0 < b :=
        Nat.div_pos (Nat.le_of_dvd (hpos i1) (Nat.gcd_dvd_right a (v i1))) hg_pos
      have hb1 : b = 1 := by omega
      have : v i1 ∣ a := by
        rw [← hgb, hb1, mul_one]; exact Nat.gcd_dvd_left a (v i1)
      exact hndvd this
    have hbez : ∃ c : ℤ, (c * (a' : ℤ)) % (b : ℤ) = ((b / 2 : ℕ) : ℤ) := by
      refine ⟨Nat.gcdA a' b * ((b / 2 : ℕ) : ℤ), ?_⟩
      have hgcd : ((a' : ℤ) * Nat.gcdA a' b + (b : ℤ) * Nat.gcdB a' b) = 1 := by
        have h1 := Nat.gcd_eq_gcd_ab a' b
        rw [hcop.gcd_eq_one] at h1
        exact h1.symm
      have hsub : (a' : ℤ) * Nat.gcdA a' b = 1 - (b : ℤ) * Nat.gcdB a' b := by linarith
      have hmul : (Nat.gcdA a' b * ((b / 2 : ℕ) : ℤ)) * (a' : ℤ) =
          ((b / 2 : ℕ) : ℤ) + (b : ℤ) * (-Nat.gcdB a' b * ((b / 2 : ℕ) : ℤ)) := by
        calc (Nat.gcdA a' b * ((b / 2 : ℕ) : ℤ)) * (a' : ℤ)
            = ((a' : ℤ) * Nat.gcdA a' b) * ((b / 2 : ℕ) : ℤ) := by ring
          _ = (1 - (b : ℤ) * Nat.gcdB a' b) * ((b / 2 : ℕ) : ℤ) := by rw [hsub]
          _ = ((b / 2 : ℕ) : ℤ) + (b : ℤ) * (-Nat.gcdB a' b * ((b / 2 : ℕ) : ℤ)) := by ring
      rw [hmul, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    obtain ⟨c, hc⟩ := hbez
    set t0 : ℝ := (c : ℝ) / (v i1 : ℝ)
    have hgood_j : (1 / 4 : ℝ) ≤ distNearestInt (t0 * (a : ℝ)) := by
      have heq : t0 * (a : ℝ) = ((c * (a' : ℤ) : ℤ) : ℝ) / (b : ℕ) := by
        have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
        have hga' : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast hga.symm
        have hgb' : (v i1 : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hgb.symm
        dsimp [t0]
        rw [hga', hgb']; push_cast; field_simp [hg0]
      rw [heq]
      have h3 : (1 / 3 : ℝ) ≤ distNearestInt (((c * (a' : ℤ) : ℤ) : ℝ) / (b : ℕ)) := by
        apply discrete_bridge (N := b) (p := 3) (by omega) (by norm_num)
        · rw [hc]; omega
        · rw [hc]; omega
      linarith
    have hbad1 : ∃ k1 : Fin 4, ∀ k : Fin 4, k ≠ k1 →
        (1 / 4 : ℝ) ≤ distNearestInt ((t0 + (k.val : ℝ)) / 4 * (v i1 : ℝ)) := by
      have hv1ne : (v i1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hpos i1))
      have hval : ∀ k : Fin 4, (t0 + (k.val : ℝ)) / 4 * (v i1 : ℝ) =
          (((c + (k.val : ℤ) * (v i1 : ℤ)) : ℤ) : ℝ) / (4 : ℕ) := by
        intro k; dsimp [t0]; push_cast; field_simp [hv1ne]
      have hodd1 : (v i1 : ℤ) % 2 = 1 := by have := hodd i1 hi1j; omega
      have huniq : ∃ k1 : Fin 4, (c + (k1.val : ℤ) * (v i1 : ℤ)) % 4 = 0 := by
        have h4 : ∀ r : ℤ, 0 ≤ r → r < 4 →
            ∃ k : Fin 4, (r + (k.val : ℤ) * (v i1 : ℤ)) % 4 = 0 := by
          intro r hr0 hr4
          have hmod_step : ∀ x : ℤ,
              (r + (x % 4) * (v i1 : ℤ)) % 4 = (r + x * ((v i1 : ℤ) % 4)) % 4 := by
            intro x
            rw [Int.add_emod, Int.mul_emod, Int.emod_emod,
              Int.add_emod r (x * _), Int.mul_emod x ((v i1 : ℤ) % 4), Int.emod_emod]
          have hv4 : (v i1 : ℤ) % 4 = 1 ∨ (v i1 : ℤ) % 4 = 3 := by omega
          rcases hv4 with h1 | h3
          · refine ⟨⟨((4 - r) % 4).toNat, by omega⟩, ?_⟩
            have hval4 : (((4 - r) % 4).toNat : ℤ) = (4 - r) % 4 := Int.toNat_of_nonneg (by omega)
            rw [hval4, hmod_step (4 - r), h1]; omega
          · refine ⟨⟨(r % 4).toNat, by omega⟩, ?_⟩
            have hval4 : ((r % 4).toNat : ℤ) = r % 4 := Int.toNat_of_nonneg (by omega)
            rw [hval4, hmod_step r, h3]; omega
        obtain ⟨k1, hk1⟩ :=
          h4 (c % 4) (Int.emod_nonneg c (by norm_num)) (Int.emod_lt_of_pos c (by norm_num))
        refine ⟨k1, ?_⟩
        rw [Int.add_emod] at hk1 ⊢
        simpa [Int.emod_emod] using hk1
      obtain ⟨k1, hk1⟩ := huniq
      refine ⟨k1, fun k hk => ?_⟩
      rw [hval k]
      have hne0 : (c + (k.val : ℤ) * (v i1 : ℤ)) % 4 ≠ 0 := by
        intro h0
        have hdiff : ((k.val : ℤ) - (k1.val : ℤ)) * (v i1 : ℤ) % 4 = 0 := by
          have : ((k.val : ℤ) - (k1.val : ℤ)) * (v i1 : ℤ) =
              (c + (k.val : ℤ) * (v i1 : ℤ)) - (c + (k1.val : ℤ) * (v i1 : ℤ)) := by ring
          rw [this, Int.sub_emod, h0, hk1]; norm_num
        have hd4 : (4 : ℤ) ∣ ((k.val : ℤ) - (k1.val : ℤ)) * (v i1 : ℤ) :=
          Int.dvd_of_emod_eq_zero hdiff
        have hcop4 : IsCoprime (4 : ℤ) (v i1 : ℤ) := by
          have hc : Nat.Coprime 4 (v i1) := by
            rw [Nat.coprime_iff_gcd_eq_one]
            have h2 := hodd i1 hi1j
            have h4eq : (4 : ℕ) = 2 ^ 2 := by norm_num
            rw [h4eq]
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |> Nat.Coprime.pow_left 2
          exact_mod_cast hc.isCoprime
        have hd : (4 : ℤ) ∣ (k.val : ℤ) - (k1.val : ℤ) := hcop4.dvd_of_dvd_mul_right hd4
        have hklt : k.val < 4 := k.isLt
        have hk1lt : k1.val < 4 := k1.isLt
        have : k.val = k1.val := by omega
        exact hk (Fin.ext this)
      have hge0 : 0 ≤ (c + (k.val : ℤ) * (v i1 : ℤ)) % 4 := Int.emod_nonneg _ (by norm_num)
      have hlt4 : (c + (k.val : ℤ) * (v i1 : ℤ)) % 4 < 4 := Int.emod_lt_of_pos _ (by norm_num)
      exact discrete_bridge (N := 4) (p := 4) (by norm_num) (by norm_num) _ (by omega) (by omega)
    have hpair : ∀ k : Fin 4,
        (1 / 4 : ℝ) ≤ distNearestInt ((t0 + (k.val : ℝ)) / 4 * (v i2 : ℝ)) ∨
        (1 / 4 : ℝ) ≤
          distNearestInt ((t0 + (((k.val + 2) % 4 : ℕ) : ℝ)) / 4 * (v i2 : ℝ)) := by
      intro k
      by_contra hboth
      push Not at hboth
      set k' : ℕ := (k.val + 2) % 4
      set y1 : ℝ := (t0 + (k.val : ℝ)) / 4 * (v i2 : ℝ)
      set y2 : ℝ := (t0 + (k' : ℝ)) / 4 * (v i2 : ℝ)
      have hd : distNearestInt (y2 - y1) < 1 / 2 := by
        have hle := abs_sub_round_le_abs_sub (y2 - y1) (round y2 - round y1)
        have hsplit : y2 - y1 - ((round y2 - round y1 : ℤ) : ℝ) =
            (y2 - (round y2 : ℝ)) - (y1 - (round y1 : ℝ)) := by push_cast; ring
        have htri : |(y2 - (round y2 : ℝ)) - (y1 - (round y1 : ℝ))| ≤
            |y2 - (round y2 : ℝ)| + |y1 - (round y1 : ℝ)| := abs_sub _ _
        rw [hsplit] at hle
        unfold distNearestInt at hboth
        linarith
      have hodd2 : ¬ 2 ∣ v i2 := hodd i2 hi2j
      have hdiff_int : ∃ m : ℤ, y2 - y1 = 1 / 2 + (m : ℝ) := by
        have hklt : k.val < 4 := k.isLt
        have hkd : (k' : ℤ) - (k.val : ℤ) = 2 ∨ (k' : ℤ) - (k.val : ℤ) = -2 := by
          dsimp [k']; omega
        have hv2 : (v i2 : ℤ) = 2 * ((v i2 / 2 : ℕ) : ℤ) + 1 := by omega
        rcases hkd with h2 | hm2
        · refine ⟨(v i2 / 2 : ℕ), ?_⟩
          have heq : y2 - y1 = ((k' : ℝ) - (k.val : ℝ)) / 4 * (v i2 : ℝ) := by
            dsimp [y1, y2]; ring
          have h2' : (k' : ℝ) - (k.val : ℝ) = 2 := by exact_mod_cast h2
          have hv2' : (v i2 : ℝ) = 2 * ((v i2 / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hv2
          rw [heq, h2', hv2', Int.cast_natCast]; ring
        · refine ⟨-((v i2 / 2 : ℕ) : ℤ) - 1, ?_⟩
          have heq : y2 - y1 = ((k' : ℝ) - (k.val : ℝ)) / 4 * (v i2 : ℝ) := by
            dsimp [y1, y2]; ring
          have hm2' : (k' : ℝ) - (k.val : ℝ) = -2 := by exact_mod_cast hm2
          have hv2' : (v i2 : ℝ) = 2 * ((v i2 / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hv2
          rw [heq, hm2', hv2', Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]; ring
      obtain ⟨m, hm⟩ := hdiff_int
      rw [hm, distNearestInt_add_int] at hd
      have hhalf : distNearestInt (1 / 2 : ℝ) = 1 / 2 := by
        rw [distNearestInt_eq_min_fract]
        have hfr : Int.fract (1 / 2 : ℝ) = 1 / 2 :=
          Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
        rw [hfr]; norm_num
      linarith
    obtain ⟨k1, hk1⟩ := hbad1
    have hex_k : ∃ k : Fin 4, k ≠ k1 ∧
        (1 / 4 : ℝ) ≤ distNearestInt ((t0 + (k.val : ℝ)) / 4 * (v i2 : ℝ)) := by
      let k0 : Fin 4 := ⟨(k1.val + 1) % 4, by omega⟩
      let k0' : Fin 4 := ⟨(k0.val + 2) % 4, by omega⟩
      have hk0_ne : k0 ≠ k1 := by
        intro h; have := congrArg Fin.val h; dsimp [k0] at this; have := k1.isLt; omega
      have hk0'_ne : k0' ≠ k1 := by
        intro h; have := congrArg Fin.val h; dsimp [k0', k0] at this; have := k1.isLt; omega
      rcases hpair k0 with hL | hR
      · exact ⟨k0, hk0_ne, hL⟩
      · exact ⟨k0', hk0'_ne, hR⟩
    obtain ⟨k, hkne, hk2⟩ := hex_k
    refine ⟨(t0 + (k.val : ℝ)) / 4, ?_⟩
    intro i
    have hfour : 1 / ((3 : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
    rw [hfour]
    by_cases hij : i = j
    · subst hij
      have heq : (t0 + (k.val : ℝ)) / 4 * (v i : ℝ) =
          t0 * (a : ℝ) + (((k.val * a : ℕ) : ℤ) : ℝ) := by
        have hva' : (v i : ℝ) = 4 * (a : ℝ) := by exact_mod_cast hva.symm
        rw [hva']; push_cast; ring
      rw [heq, distNearestInt_add_int]
      exact hgood_j
    · by_cases hi1 : i = i1
      · subst hi1; exact hk1 k hkne
      · have hi2 : i = i2 := by
          fin_cases j <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases i <;> simp_all
        subst hi2; exact hk2

lemma lonely_3 : LonelyFor 3 := by
  apply gcd_reduction (by norm_num)
  intro v hinj hpos hcop
  by_cases h4 : ∀ i : Fin 3, ¬ 4 ∣ v i
  · exact non_multiple_step (k := 4) (by norm_num) (by norm_num) v h4
  · push Not at h4
    obtain ⟨j, hj4⟩ := h4
    have hj2 : 2 ∣ v j := dvd_trans (by decide : 2 ∣ 4) hj4
    by_cases hall_odd : ∀ i ≠ j, ¬ 2 ∣ v i
    · exact lonely_3_one_mult4 hinj hpos j hj4 hall_odd
    · push Not at hall_odd
      obtain ⟨j2, hj2ne, hj2ev⟩ := hall_odd
      obtain ⟨j3, hj3odd⟩ := hcop 2 Nat.prime_two
      have hj3_ne_j : j3 ≠ j := fun h => hj3odd (h ▸ hj2)
      have hj3_ne_j2 : j3 ≠ j2 := fun h => hj3odd (h ▸ hj2ev)
      have hev_other : ∀ i ≠ j3, 2 ∣ v i := by
        intro i hij3
        have : i = j ∨ i = j2 := by
          fin_cases j <;> fin_cases j2 <;> fin_cases j3 <;> fin_cases i <;> simp_all
        rcases this with rfl | rfl
        · exact hj2
        · exact hj2ev
      let w : Fin 2 → ℕ := fun i => v (j3.succAbove i) / 2
      have hwinj : Function.Injective w := by
        intro a b hab
        apply Fin.succAbove_right_injective (p := j3)
        apply hinj
        have ha := Nat.mul_div_cancel' (hev_other _ (Fin.succAbove_ne j3 a))
        have hb := Nat.mul_div_cancel' (hev_other _ (Fin.succAbove_ne j3 b))
        dsimp [w] at hab; omega
      have hwpos : ∀ i, 0 < w i := by
        intro i
        have hd := hev_other _ (Fin.succAbove_ne j3 i)
        have hp := hpos (j3.succAbove i)
        have hmul := Nat.mul_div_cancel' hd
        dsimp [w]; omega
      obtain ⟨t0, ht0⟩ := lonely_2 w hwinj hwpos
      have hres := cont_filter_2 (δ := 1 / ((3 : ℝ) + 1)) (by norm_num) v j3 hj3odd t0 (by
        intro i hij3
        refine ⟨hev_other i hij3, ?_⟩
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij3
        have hk := ht0 k
        have hle : 1 / ((3 : ℝ) + 1) ≤ 1 / ((2 : ℝ) + 1) := by norm_num
        exact le_trans hle hk)
      exact hres

lemma zmod5_compress3 (q1 q2 q3 : ZMod 5) (c1 c2 c3 : ℕ × ℕ)
    (hc1 : c1 = (0, 0) ∨ c1 = (0, 1) ∨ c1 = (1, 1) ∨ c1 = (1, 2))
    (hc2 : c2 = (0, 0) ∨ c2 = (0, 1) ∨ c2 = (1, 1) ∨ c2 = (1, 2))
    (hc3 : c3 = (0, 0) ∨ c3 = (0, 1) ∨ c3 = (1, 1) ∨ c3 = (1, 2)) :
    (∃ s : ZMod 5, q1 ∈ ({s, s + 1, s + 2} : Finset (ZMod 5)) ∧
      q2 ∈ ({s, s + 1, s + 2} : Finset (ZMod 5)) ∧
      q3 ∈ ({s, s + 1, s + 2} : Finset (ZMod 5))) ∨
    (∃ s : ZMod 5, 2 * q1 + (c1.1 : ZMod 5) ∈ ({s, s + 1, s + 2} : Finset (ZMod 5)) ∧
      2 * q2 + (c2.1 : ZMod 5) ∈ ({s, s + 1, s + 2} : Finset (ZMod 5)) ∧
      2 * q3 + (c3.1 : ZMod 5) ∈ ({s, s + 1, s + 2} : Finset (ZMod 5))) ∨
    (∃ s : ZMod 5, 3 * q1 + (c1.2 : ZMod 5) ∈ ({s, s + 1, s + 2} : Finset (ZMod 5)) ∧
      3 * q2 + (c2.2 : ZMod 5) ∈ ({s, s + 1, s + 2} : Finset (ZMod 5)) ∧
      3 * q3 + (c3.2 : ZMod 5) ∈ ({s, s + 1, s + 2} : Finset (ZMod 5))) := by
  rcases hc1 with rfl | rfl | rfl | rfl <;>
  rcases hc2 with rfl | rfl | rfl | rfl <;>
  rcases hc3 with rfl | rfl | rfl | rfl <;>
  revert q1 q2 q3 <;> decide

lemma zmod5_compress2 (q1 q2 : ZMod 5) (c1 c2 : ℕ × ℕ)
    (hc1 : c1 = (0, 0) ∨ c1 = (0, 1) ∨ c1 = (1, 1) ∨ c1 = (1, 2))
    (hc2 : c2 = (0, 0) ∨ c2 = (0, 1) ∨ c2 = (1, 1) ∨ c2 = (1, 2)) :
    (∃ s : ZMod 5, q1 ∈ ({s, s + 1} : Finset (ZMod 5)) ∧
      q2 ∈ ({s, s + 1} : Finset (ZMod 5))) ∨
    (∃ s : ZMod 5, 2 * q1 + (c1.1 : ZMod 5) ∈ ({s, s + 1} : Finset (ZMod 5)) ∧
      2 * q2 + (c2.1 : ZMod 5) ∈ ({s, s + 1} : Finset (ZMod 5))) ∨
    (∃ s : ZMod 5, 3 * q1 + (c1.2 : ZMod 5) ∈ ({s, s + 1} : Finset (ZMod 5)) ∧
      3 * q2 + (c2.2 : ZMod 5) ∈ ({s, s + 1} : Finset (ZMod 5))) := by
  rcases hc1 with rfl | rfl | rfl | rfl <;>
  rcases hc2 with rfl | rfl | rfl | rfl <;>
  revert q1 q2 <;> decide

lemma zmod5_shift2 (s q3 r : ZMod 5) (hr : r = 2 ∨ r = 3) :
    ∃ k : ZMod 5,
      s + k ≠ 0 ∧ s + k ≠ (-1 : ZMod 5) ∧
      s + 1 + k ≠ 0 ∧ s + 1 + k ≠ (-1 : ZMod 5) ∧
      q3 + r * k ≠ 0 ∧ q3 + r * k ≠ (-1 : ZMod 5) := by
  rcases hr with rfl | rfl <;> revert s q3 <;> decide

lemma qval_mul_small_carry {p m : ℕ} (hp : 0 < p) (j : ℕ) (x : ℤ) :
    qval p m ((j : ℤ) * x) =
      (j : ZMod p) * qval p m x +
      ((((j : ℤ) * (x % ((p ^ m : ℕ) : ℤ))) / ((p ^ m : ℕ) : ℤ)) : ZMod p) := by
  set M : ℤ := ((p ^ m : ℕ) : ℤ)
  set N : ℤ := ((p ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hNp : N = (p : ℤ) * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  set r : ℤ := x % M
  set c : ℤ := ((j : ℤ) * r) / M
  set r' : ℤ := ((j : ℤ) * r) % M
  have hjr : (j : ℤ) * r = c * M + r' := by
    have := Int.mul_ediv_add_emod ((j : ℤ) * r) M
    linarith
  have hdx := emod_decomp (p := p) (m := m) x
  have hmul_mod : ((j : ℤ) * x) % N = ((j : ℤ) * (x % N)) % N := by
    rw [Int.mul_emod, Int.mul_emod (j : ℤ) (x % N), Int.emod_emod]
  have hdecomp : (j : ℤ) * (x % N) = ((j : ℤ) * qnat p m x + c) * M + r' := by
    rw [hdx]; linear_combination hjr
  have hr'0 : 0 ≤ r' := Int.emod_nonneg _ (ne_of_gt hMpos)
  have hr'M : r' < M := Int.emod_lt_of_pos _ hMpos
  have hd_jx := emod_decomp (p := p) (m := m) ((j : ℤ) * x)
  have hrm : ((j : ℤ) * x) % M = r' := by
    dsimp [r', r]
    rw [Int.mul_emod, Int.mul_emod (j : ℤ) (x % M), Int.emod_emod]
  have hcongr : N ∣ (((j : ℤ) * x) % N - (j : ℤ) * (x % N)) := by
    rw [hmul_mod]
    exact Int.modEq_iff_dvd.mp (Int.mod_modEq _ N).symm
  have hdiff : ((j : ℤ) * x) % N - (j : ℤ) * (x % N) =
      (qnat p m ((j : ℤ) * x) - ((j : ℤ) * qnat p m x + c)) * M := by
    rw [hd_jx, hdecomp, hrm]; ring
  rw [hdiff, hNp] at hcongr
  have hd : (p : ℤ) ∣ (qnat p m ((j : ℤ) * x) - ((j : ℤ) * qnat p m x + c)) := by
    rcases hcongr with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : (qnat p m ((j : ℤ) * x) - ((j : ℤ) * qnat p m x + c)) * M =
        ((p : ℤ) * t) * M := by linarith
    exact mul_right_cancel₀ (ne_of_gt hMpos) hmul
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, sub_eq_zero] at hz
  exact hz

lemma carry_2_3_cases {M r : ℤ} (hM : 0 < M) (hr0 : 0 ≤ r) (hrM : r < M) :
    let c : ℕ × ℕ := (((2 * r) / M).toNat, ((3 * r) / M).toNat)
    (c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 1) ∨ c = (1, 2)) ∧
    ((c.1 : ℤ) = (2 * r) / M) ∧ ((c.2 : ℤ) = (3 * r) / M) := by
  have h20 : 0 ≤ (2 * r) / M := Int.ediv_nonneg (by omega) (le_of_lt hM)
  have h30 : 0 ≤ (3 * r) / M := Int.ediv_nonneg (by omega) (le_of_lt hM)
  have h2lt : (2 * r) / M < 2 := (Int.ediv_lt_iff_lt_mul hM).mpr (by linarith)
  have h3lt : (3 * r) / M < 3 := (Int.ediv_lt_iff_lt_mul hM).mpr (by linarith)
  have hc1 : (((2 * r) / M).toNat : ℤ) = (2 * r) / M := Int.toNat_of_nonneg h20
  have hc2 : (((3 * r) / M).toNat : ℤ) = (3 * r) / M := Int.toNat_of_nonneg h30
  refine ⟨?_, hc1, hc2⟩
  by_cases h2 : 2 * r < M
  · have hq2 : (2 * r) / M = 0 := Int.ediv_eq_zero_of_lt (by omega) h2
    have h3lt2 : (3 * r) / M < 2 := (Int.ediv_lt_iff_lt_mul hM).mpr (by linarith)
    have : ((2 * r) / M).toNat = 0 := by omega
    have : ((3 * r) / M).toNat = 0 ∨ ((3 * r) / M).toNat = 1 := by omega
    rcases this with h | h <;> simp [*]
  · have hq2 : (2 * r) / M = 1 := by
      have hge1 : 1 ≤ (2 * r) / M := (Int.le_ediv_iff_mul_le hM).mpr (by linarith)
      omega
    have hq3ge : 1 ≤ (3 * r) / M := (Int.le_ediv_iff_mul_le hM).mpr (by linarith)
    have : ((2 * r) / M).toNat = 1 := by omega
    have : ((3 * r) / M).toNat = 1 ∨ ((3 * r) / M).toNat = 2 := by omega
    rcases this with h | h <;> simp [*]

lemma lonely_4_three_coprime {m : ℕ} (hm : 1 ≤ m) {v : Fin 4 → ℕ} (hpos : ∀ i, 0 < v i)
    (i4 : Fin 4) (hi4 : pval 5 (v i4 : ℤ) = m)
    (hcop : ∀ i ≠ i4, pval 5 (v i : ℤ) = 0) :
    ∃ t : ℝ, ∀ i : Fin 4, 1 / ((4 : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
  have hp5 : Nat.Prime 5 := by decide
  let d : Fin 4 → ℤ := fun i =>
    if ((v i : ℤ) % 5) = 1 ∨ ((v i : ℤ) % 5) = 2 then (v i : ℤ) else -(v i : ℤ)
  have hsgn : ∀ i, d i = (v i : ℤ) ∨ d i = -(v i : ℤ) := by
    intro i; dsimp [d]; split_ifs <;> simp
  have hd_val : ∀ i, pval 5 (d i) = pval 5 (v i : ℤ) := by
    intro i; rcases hsgn i with h | h <;> simp [h, pval_neg]
  have hd_ne0 : ∀ i, d i ≠ 0 := by
    intro i; rcases hsgn i with h | h <;> simp [h, ne_of_gt (hpos i)]
  have hd_rval : ∀ i ≠ i4, rval 5 (d i) = 1 ∨ rval 5 (d i) = 2 := by
    intro i hi
    have hv0 : pval 5 (d i) = 0 := by rw [hd_val, hcop i hi]
    have hrv : rval 5 (d i) = (d i : ZMod 5) := by simp [rval, hv0]
    rw [hrv]
    have hnd : ¬ (5 : ℤ) ∣ (v i : ℤ) := by
      have := not_dvd_succ_pval hp5 (Int.natCast_ne_zero.mpr (ne_of_gt (hpos i)))
      simpa [hcop i hi] using this
    have hm5 : (v i : ℤ) % 5 = 1 ∨ (v i : ℤ) % 5 = 2 ∨
        (v i : ℤ) % 5 = 3 ∨ (v i : ℤ) % 5 = 4 := by
      have h0 : 0 ≤ (v i : ℤ) % 5 := Int.emod_nonneg _ (by norm_num)
      have h5 : (v i : ℤ) % 5 < 5 := Int.emod_lt_of_pos _ (by norm_num)
      have hne0 : (v i : ℤ) % 5 ≠ 0 := fun h0 => hnd (Int.dvd_of_emod_eq_zero h0)
      omega
    have hmod_z : ∀ x : ℤ, (x : ZMod 5) = ((x % 5 : ℤ) : ZMod 5) := fun x =>
      (ZMod.intCast_mod x 5).symm
    dsimp [d]
    rcases hm5 with h | h | h | h
    · rw [ite_eq_left (Or.inl h), hmod_z, h]; left; rfl
    · rw [ite_eq_left (Or.inr h), hmod_z, h]; right; rfl
    · rw [ite_eq_right (by omega), Int.cast_neg, hmod_z, h]; right; decide
    · rw [ite_eq_right (by omega), Int.cast_neg, hmod_z, h]; left; decide
  let A : Finset (Fin 4) := Finset.univ.erase i4
  have hAcard : A.card = 3 := by simp [A]
  let A1 := A.filter (fun i => rval 5 (d i) = 1)
  let A2 := A.filter (fun i => rval 5 (d i) = 2)
  have hpart : A1.card + A2.card = 3 := by
    have hu : A1 ∪ A2 = A := by
      ext i; simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        rcases hd_rval i (Finset.ne_of_mem_erase hi) with h | h
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ⟨hi, h⟩
    have hdisj : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      rw [e1] at e2; exact absurd e2 (by decide)
    rw [← Finset.card_union_of_disjoint hdisj, hu, hAcard]
  have hmaj : ∃ s : ZMod 5, (s = 1 ∨ s = 2) ∧
      2 ≤ (A.filter (fun i => rval 5 (d i) = s)).card := by
    by_cases h : 2 ≤ A1.card
    · exact ⟨1, Or.inl rfl, h⟩
    · refine ⟨2, Or.inr rfl, ?_⟩
      change 2 ≤ A2.card; omega
  obtain ⟨s, hs, hmaj_card⟩ := hmaj
  set As := A.filter (fun i => rval 5 (d i) = s)
  have hMpos : (0 : ℤ) < ((5 ^ m : ℕ) : ℤ) := by positivity
  have hlam_finish : ∀ (j : ℕ), (j = 1 ∨ j = 2 ∨ j = 3) →
      (∃ k : ℤ, ∀ i ∈ A,
        qval 5 m ((1 + k * ((5 ^ m : ℕ) : ℤ)) * ((j : ℤ) * d i)) ≠ 0 ∧
        qval 5 m ((1 + k * ((5 ^ m : ℕ) : ℤ)) * ((j : ℤ) * d i)) ≠ (-1 : ZMod 5)) →
      ∃ t : ℝ, ∀ i : Fin 4, 1 / ((4 : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
    intro j hj ⟨k, hk⟩
    set lam : ℤ := (1 + k * ((5 ^ m : ℕ) : ℤ)) * (j : ℤ)
    apply discrete_bridge_signed (N := 5 ^ (m + 1)) (p := 5) (pow_pos hp5.pos _) hp5.pos
      (by norm_num) v d hsgn lam
    intro i
    by_cases hi : i = i4
    · subst hi
      have hlam_cop : ¬ (5 : ℤ) ∣ lam := by
        intro hd
        have hp' : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp5)
        rcases hp'.dvd_or_dvd hd with h1 | h2
        · have := lambda_coprime hp5 (show 0 < m by omega) k
          simpa using this h1
        · rcases hj with rfl | rfl | rfl <;> omega
      have hne : lam * d i ≠ 0 := mul_ne_zero (fun h0 => hlam_cop (h0 ▸ dvd_zero _)) (hd_ne0 i)
      have hv : pval 5 (lam * d i) = m := by
        rw [pval_mul_coprime hp5 hlam_cop, hd_val, hi4]
      exact top_level_good hp5 hne hv
    · have hiA : i ∈ A := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hki := hk i hiA
      rw [mul_assoc]
      exact qval_good hp5.two_le _ hki.1 hki.2
  by_cases h3 : As.card = 3
  · have hAs_eq : As = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    obtain ⟨a1, a2, a3, h12, h13, h23, hAeq⟩ := Finset.card_eq_three.mp hAcard
    let c : Fin 4 → ℕ × ℕ := fun i =>
      (((2 * (d i % ((5 ^ m : ℕ) : ℤ))) / ((5 ^ m : ℕ) : ℤ)).toNat,
       ((3 * (d i % ((5 ^ m : ℕ) : ℤ))) / ((5 ^ m : ℕ) : ℤ)).toNat)
    have hc_prop : ∀ i : Fin 4,
        (c i = (0, 0) ∨ c i = (0, 1) ∨ c i = (1, 1) ∨ c i = (1, 2)) ∧
        (((c i).1 : ℤ) = (2 * (d i % ((5 ^ m : ℕ) : ℤ))) / ((5 ^ m : ℕ) : ℤ)) ∧
        (((c i).2 : ℤ) = (3 * (d i % ((5 ^ m : ℕ) : ℤ))) / ((5 ^ m : ℕ) : ℤ)) := fun i =>
      carry_2_3_cases hMpos (Int.emod_nonneg _ (ne_of_gt hMpos)) (Int.emod_lt_of_pos _ hMpos)
    have hcomp := zmod5_compress3 (qval 5 m (d a1)) (qval 5 m (d a2)) (qval 5 m (d a3))
      (c a1) (c a2) (c a3) (hc_prop a1).1 (hc_prop a2).1 (hc_prop a3).1
    have hfinish_j : ∀ (j : ℕ), (j = 1 ∨ j = 2 ∨ j = 3) →
        (∃ s0 : ZMod 5, qval 5 m ((j : ℤ) * d a1) ∈ ({s0, s0 + 1, s0 + 2} : Finset (ZMod 5)) ∧
          qval 5 m ((j : ℤ) * d a2) ∈ ({s0, s0 + 1, s0 + 2} : Finset (ZMod 5)) ∧
          qval 5 m ((j : ℤ) * d a3) ∈ ({s0, s0 + 1, s0 + 2} : Finset (ZMod 5))) →
        ∃ t : ℝ, ∀ i : Fin 4, 1 / ((4 : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
      intro j hj ⟨s0, hs1, hs2, hs3⟩
      apply hlam_finish j hj
      have hjcop : ¬ (5 : ℤ) ∣ (j : ℤ) := by rcases hj with rfl | rfl | rfl <;> omega
      have hjs : ∀ i ∈ A, rval 5 ((j : ℤ) * d i) = (j : ZMod 5) * s := by
        intro i hi
        rw [rval_mul_coprime hp5 hjcop]
        have hiAs : i ∈ As := hAs_eq ▸ hi
        rw [(Finset.mem_filter.mp hiAs).2, Int.cast_natCast]
      have hjs_ne : (j : ZMod 5) * s ≠ 0 := by
        rcases hj with rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> decide
      have h123 : ((1 : ZMod 5) ≠ 0 ∧ (1 : ZMod 5) ≠ -1) ∧
          ((2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ -1) ∧
          ((3 : ZMod 5) ≠ 0 ∧ (3 : ZMod 5) ≠ -1) := by decide
      have : Fact (Nat.Prime 5) := ⟨hp5⟩
      let kz : ZMod 5 := (1 - s0) * ((j : ZMod 5) * s)⁻¹
      refine ⟨(kz.val : ℤ), fun i hi => ?_⟩
      have hv0 : pval 5 ((j : ℤ) * d i) = 0 := by
        rw [pval_mul_coprime hp5 hjcop, hd_val, hcop i (Finset.ne_of_mem_erase hi)]
      have hq := qval_mul_lambda_eq (p := 5) (m := m) (j := 0) hp5.pos (by omega) (kz.val : ℤ) hv0
      simp only [Nat.sub_zero] at hq
      rw [hq, hjs i hi]
      have hcast : ((kz.val : ℤ) : ZMod 5) * ((j : ZMod 5) * s) = 1 - s0 := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        dsimp [kz]; rw [mul_assoc, inv_mul_cancel₀ hjs_ne, mul_one]
      rw [hcast]
      have hmem : qval 5 m ((j : ℤ) * d i) ∈ ({s0, s0 + 1, s0 + 2} : Finset (ZMod 5)) := by
        rw [hAeq] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hsum : s0 + (1 - s0) = 1 ∧ (s0 + 1) + (1 - s0) = 2 ∧
          (s0 + 2) + (1 - s0) = 3 := ⟨by ring, by ring, by ring⟩
      rcases hmem with h | h | h <;> rw [h]
      · rw [hsum.1]; exact h123.1
      · rw [hsum.2.1]; exact h123.2.1
      · rw [hsum.2.2]; exact h123.2.2
    rcases hcomp with ⟨s0, h1, h2, h3'⟩ | ⟨s0, h1, h2, h3'⟩ | ⟨s0, h1, h2, h3'⟩
    · exact hfinish_j 1 (Or.inl rfl) ⟨s0, by simpa using h1, by simpa using h2, by simpa using h3'⟩
    · apply hfinish_j 2 (Or.inr (Or.inl rfl))
      refine ⟨s0, ?_, ?_, ?_⟩
      · rw [qval_mul_small_carry hp5.pos 2]; norm_cast; rw [← (hc_prop a1).2.1]; exact h1
      · rw [qval_mul_small_carry hp5.pos 2]; norm_cast; rw [← (hc_prop a2).2.1]; exact h2
      · rw [qval_mul_small_carry hp5.pos 2]; norm_cast; rw [← (hc_prop a3).2.1]; exact h3'
    · apply hfinish_j 3 (Or.inr (Or.inr rfl))
      refine ⟨s0, ?_, ?_, ?_⟩
      · rw [qval_mul_small_carry hp5.pos 3]; norm_cast; rw [← (hc_prop a1).2.2]; exact h1
      · rw [qval_mul_small_carry hp5.pos 3]; norm_cast; rw [← (hc_prop a2).2.2]; exact h2
      · rw [qval_mul_small_carry hp5.pos 3]; norm_cast; rw [← (hc_prop a3).2.2]; exact h3'
  · have hAs2 : As.card = 2 := by
      have hle : As.card ≤ 3 := hAcard ▸ Finset.card_le_card (Finset.filter_subset _ _)
      omega
    obtain ⟨a1, a2, h12, hAseq⟩ := Finset.card_eq_two.mp hAs2
    have hAs_sub : As ⊆ A := Finset.filter_subset _ _
    have hrem_card : (A \ As).card = 1 := by
      rw [Finset.card_sdiff_of_subset hAs_sub, hAcard, hAs2]
    obtain ⟨a3, ha3eq⟩ := Finset.card_eq_one.mp hrem_card
    have ha1A : a1 ∈ A := hAs_sub (by rw [hAseq]; simp)
    have ha2A : a2 ∈ A := hAs_sub (by rw [hAseq]; simp)
    have ha3A : a3 ∈ A := (Finset.mem_sdiff.mp (by rw [ha3eq]; simp)).1
    have ha3_not : a3 ∉ As := (Finset.mem_sdiff.mp (by rw [ha3eq]; simp)).2
    have hr3 : rval 5 (d a3) = 2 * s ∨ rval 5 (d a3) = 3 * s := by
      have hne : rval 5 (d a3) ≠ s := fun h => ha3_not (Finset.mem_filter.mpr ⟨ha3A, h⟩)
      rcases hd_rval a3 (Finset.ne_of_mem_erase ha3A) with h | h <;>
        rcases hs with rfl | rfl <;> simp_all
      · right; decide
    let c : Fin 4 → ℕ × ℕ := fun i =>
      (((2 * (d i % ((5 ^ m : ℕ) : ℤ))) / ((5 ^ m : ℕ) : ℤ)).toNat,
       ((3 * (d i % ((5 ^ m : ℕ) : ℤ))) / ((5 ^ m : ℕ) : ℤ)).toNat)
    have hc_prop : ∀ i : Fin 4,
        (c i = (0, 0) ∨ c i = (0, 1) ∨ c i = (1, 1) ∨ c i = (1, 2)) ∧
        (((c i).1 : ℤ) = (2 * (d i % ((5 ^ m : ℕ) : ℤ))) / ((5 ^ m : ℕ) : ℤ)) ∧
        (((c i).2 : ℤ) = (3 * (d i % ((5 ^ m : ℕ) : ℤ))) / ((5 ^ m : ℕ) : ℤ)) := fun i =>
      carry_2_3_cases hMpos (Int.emod_nonneg _ (ne_of_gt hMpos)) (Int.emod_lt_of_pos _ hMpos)
    have hcomp := zmod5_compress2 (qval 5 m (d a1)) (qval 5 m (d a2))
      (c a1) (c a2) (hc_prop a1).1 (hc_prop a2).1
    have hfinish_j : ∀ (j : ℕ), (j = 1 ∨ j = 2 ∨ j = 3) →
        (∃ s0 : ZMod 5, qval 5 m ((j : ℤ) * d a1) ∈ ({s0, s0 + 1} : Finset (ZMod 5)) ∧
          qval 5 m ((j : ℤ) * d a2) ∈ ({s0, s0 + 1} : Finset (ZMod 5))) →
        ∃ t : ℝ, ∀ i : Fin 4, 1 / ((4 : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
      intro j hj ⟨s0, hs1, hs2⟩
      apply hlam_finish j hj
      have hjcop : ¬ (5 : ℤ) ∣ (j : ℤ) := by rcases hj with rfl | rfl | rfl <;> omega
      have hjs_ne : (j : ZMod 5) * s ≠ 0 := by
        rcases hj with rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> decide
      have : Fact (Nat.Prime 5) := ⟨hp5⟩
      have hr3_ratio : ∃ r : ZMod 5, (r = 2 ∨ r = 3) ∧
          rval 5 ((j : ℤ) * d a3) = r * ((j : ZMod 5) * s) := by
        rw [rval_mul_coprime hp5 hjcop, Int.cast_natCast]
        rcases hr3 with h | h
        · exact ⟨2, Or.inl rfl, by rw [h]; ring⟩
        · exact ⟨3, Or.inr rfl, by rw [h]; ring⟩
      obtain ⟨r, hr, hr3_eq⟩ := hr3_ratio
      obtain ⟨k0, hk0⟩ := zmod5_shift2 s0 (qval 5 m ((j : ℤ) * d a3)) r hr
      let kz : ZMod 5 := k0 * ((j : ZMod 5) * s)⁻¹
      refine ⟨(kz.val : ℤ), fun i hi => ?_⟩
      have hv0 : pval 5 ((j : ℤ) * d i) = 0 := by
        rw [pval_mul_coprime hp5 hjcop, hd_val, hcop i (Finset.ne_of_mem_erase hi)]
      have hq := qval_mul_lambda_eq (p := 5) (m := m) (j := 0) hp5.pos (by omega) (kz.val : ℤ) hv0
      simp only [Nat.sub_zero] at hq
      rw [hq]
      have hcast : ((kz.val : ℤ) : ZMod 5) = kz := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hcast]
      have hkz_mul : kz * ((j : ZMod 5) * s) = k0 := by
        dsimp [kz]; rw [mul_assoc, inv_mul_cancel₀ hjs_ne, mul_one]
      by_cases hiAs : i ∈ As
      · have hri : rval 5 ((j : ℤ) * d i) = (j : ZMod 5) * s := by
          rw [rval_mul_coprime hp5 hjcop, Int.cast_natCast, (Finset.mem_filter.mp hiAs).2]
        rw [hri, hkz_mul]
        rw [hAseq] at hiAs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hiAs
        have hmem : qval 5 m ((j : ℤ) * d i) ∈ ({s0, s0 + 1} : Finset (ZMod 5)) := by
          rcases hiAs with rfl | rfl <;> assumption
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h <;> rw [h]
        · exact ⟨hk0.1, hk0.2.1⟩
        · exact ⟨hk0.2.2.1, hk0.2.2.2.1⟩
      · have hia3 : i = a3 := by
          have : i ∈ A \ As := Finset.mem_sdiff.mpr ⟨hi, hiAs⟩
          rw [ha3eq] at this; exact Finset.mem_singleton.mp this
        subst hia3
        rw [hr3_eq]
        have heq : kz * (r * ((j : ZMod 5) * s)) = r * k0 := by
          calc kz * (r * ((j : ZMod 5) * s))
              = r * (kz * ((j : ZMod 5) * s)) := by ring
            _ = r * k0 := by rw [hkz_mul]
        rw [heq]
        exact ⟨hk0.2.2.2.2.1, hk0.2.2.2.2.2⟩
    rcases hcomp with ⟨s0, h1, h2⟩ | ⟨s0, h1, h2⟩ | ⟨s0, h1, h2⟩
    · exact hfinish_j 1 (Or.inl rfl) ⟨s0, by simpa using h1, by simpa using h2⟩
    · apply hfinish_j 2 (Or.inr (Or.inl rfl))
      refine ⟨s0, ?_, ?_⟩
      · rw [qval_mul_small_carry hp5.pos 2]; norm_cast; rw [← (hc_prop a1).2.1]; exact h1
      · rw [qval_mul_small_carry hp5.pos 2]; norm_cast; rw [← (hc_prop a2).2.1]; exact h2
    · apply hfinish_j 3 (Or.inr (Or.inr rfl))
      refine ⟨s0, ?_, ?_⟩
      · rw [qval_mul_small_carry hp5.pos 3]; norm_cast; rw [← (hc_prop a1).2.2]; exact h1
      · rw [qval_mul_small_carry hp5.pos 3]; norm_cast; rw [← (hc_prop a2).2.2]; exact h2

lemma lonely_4 : LonelyFor 4 := by
  apply gcd_reduction (by norm_num)
  intro v _ hpos hcop
  have hp5 : Nat.Prime 5 := by decide
  let S5 : Finset ℕ := Finset.univ.image (fun i : Fin 4 => pval 5 (v i : ℤ))
  have hS5ne : S5.Nonempty := Finset.univ_nonempty.image _
  let m := S5.max' hS5ne
  have hmax : ∀ i : Fin 4, pval 5 (v i : ℤ) ≤ m := fun i =>
    Finset.le_max' S5 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hm_mem : m ∈ S5 := Finset.max'_mem S5 hS5ne
  obtain ⟨i4, _, hi4⟩ := Finset.mem_image.mp hm_mem
  by_cases hm0 : m = 0
  · apply non_multiple_step (k := 5) (by norm_num) (by norm_num) v
    intro i hd
    have hle : 1 ≤ pval 5 (v i : ℤ) :=
      (le_pval_iff hp5 (Int.natCast_ne_zero.mpr (ne_of_gt (hpos i)))).mpr
        (by simpa using Int.natCast_dvd_natCast.mpr hd)
    have := hmax i; omega
  · by_cases hsmall : ∀ j < m,
        (Finset.univ.filter (fun i : Fin 4 => pval 5 (v i : ℤ) = j)).card * 2 ≤ 5 - 1
    · apply prime_filter_cor (p := 5) (m := m) (i0 := m) hp5 (by norm_num) le_rfl v hpos
        hmax hsmall
      intro i hi
      have heq : pval 5 (v i : ℤ) = m := le_antisymm (hmax i) hi
      exact top_level_good hp5 (Int.natCast_ne_zero.mpr (ne_of_gt (hpos i))) heq
    · push Not at hsmall
      obtain ⟨j0, hj0m, hj0card⟩ := hsmall
      have hcard3 : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => pval 5 (v i : ℤ) = j0)).card := by
        omega
      obtain ⟨i0, hi0⟩ := hcop 5 hp5
      have hi0_val : pval 5 (v i0 : ℤ) = 0 := by
        rw [pval_eq_iff hp5 (Int.natCast_ne_zero.mpr (ne_of_gt (hpos i0)))]
        simp only [pow_zero, Nat.cast_one, one_dvd, true_and]
        intro hd; exact hi0 (Int.natCast_dvd_natCast.mp hd)
      have hj0_eq : j0 = 0 := by
        by_contra hne
        have hdisj1 : i0 ∉ Finset.univ.filter (fun i : Fin 4 => pval 5 (v i : ℤ) = j0) := by
          simp [hi0_val, Ne.symm hne]
        have hdisj2 : i4 ∉ Finset.univ.filter (fun i : Fin 4 => pval 5 (v i : ℤ) = j0) := by
          simp [hi4, ne_of_gt hj0m]
        have hi04 : i0 ≠ i4 := by
          intro h; rw [h, hi4] at hi0_val; omega
        have hsub : insert i0 (insert i4
            (Finset.univ.filter (fun i : Fin 4 => pval 5 (v i : ℤ) = j0))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hi04, hdisj1]),
          Finset.card_insert_of_notMem hdisj2] at hle
        simp at hle; omega
      subst hj0_eq
      have hcop_all : ∀ i ≠ i4, pval 5 (v i : ℤ) = 0 := by
        have hsub : Finset.univ.filter (fun i : Fin 4 => pval 5 (v i : ℤ) = 0) ⊆
            Finset.univ.erase i4 := by
          intro i hi
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ i⟩
          intro heq
          have hv := (Finset.mem_filter.mp hi).2
          rw [heq, hi4] at hv; omega
        have heq : Finset.univ.filter (fun i : Fin 4 => pval 5 (v i : ℤ) = 0) =
            Finset.univ.erase i4 :=
          Finset.eq_of_subset_of_card_le hsub (by simp; omega)
        intro i hi
        have : i ∈ Finset.univ.filter (fun i : Fin 4 => pval 5 (v i : ℤ) = 0) := by
          rw [heq]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        exact (Finset.mem_filter.mp this).2
      exact lonely_4_three_coprime (by omega) hpos i4 hi4 hcop_all


inductive FTree5 where
  | L (b0 b1 b2 b3 : ℕ) (w : List (ℕ × ℕ))
  | S (idx mid : ℕ) (lo hi : FTree5)

def critList5 : List ℕ := [60, 72, 75, 80, 84, 90, 96, 100, 105, 108, 120, 132, 135, 140, 144,
  150, 156, 160, 165, 168, 180, 192, 195, 200, 204, 210, 216, 220, 225, 228, 240, 252, 255, 260,
  264, 270, 276, 280, 285, 288, 300]

def masks5_0 : List ℕ := [0, 1056964608, 1056964608, 1056964608, 1056964608, 1073479680,
  1073479680, 1073479680, 16515072, 16515072, 16515072, 16515072, 16515072, 16515072, 16515072,
  16773120, 258048, 258048, 258048, 258048, 258048, 258048, 258048, 1057222656, 1057222656,
  1057222656, 1056964608, 1056964608, 1056964608, 1056964608, 1056964608, 1056968640, 4032, 4032,
  4032, 4032, 4032, 16519104, 16519104, 16519104, 16519104, 16519104, 16519104, 16519104, 4032,
  4032, 4032, 4032, 4032, 1056968640, 1056964608, 1056964608, 1056964608, 1056964608, 1056964608,
  1057222656, 1057222656, 1057222656, 258048, 258048, 258048, 258048, 258048, 258048, 258048,
  16773120, 16515072, 16515072, 16515072, 16515072, 16515072, 16515072, 16515072, 1073479680,
  1073479680, 1073479680, 1056964608, 1056964608, 1056964608, 1056964608, 63]
def masks5_1 : List ℕ := [34636848, 51955248, 18400816, 555271728, 554223152, 554485296,
  554452528, 554460720, 537683504, 806118960, 805593648, 813982512, 277111600, 411329328,
  411312944, 411317040, 411054896, 415249200, 146813744, 213922608, 71307544, 107090328,
  39981464, 56758680, 52564376, 53612952, 53608856, 53674392, 20119960, 556990872, 554893464,
  555417816, 538640600, 807076056, 806944984, 806977752, 805929176, 806191320, 269320408,
  403538136, 134512716, 210028620, 75810892, 109365324, 109103180, 113297484, 113264716,
  113272908, 46164044, 62941260, 54552588, 56650764, 23096332, 559967244, 559950860, 559954956,
  555760652, 556809228, 540032012, 808467468, 269489158, 404362758, 135927302, 203036166,
  201987590, 202249734, 202245638, 202311174, 68093446, 101647878, 101122566, 109511430,
  42402566, 59179782, 59048710, 59081478, 58819334, 63013638, 29459206, 566330118, 541098243]
def masks5_2 : List ℕ := [4720932, 155789604, 155789604, 155789604, 151071012, 153430308,
  153430308, 153430308, 2435364, 606415140, 606412836, 606413988, 606413988, 606413988,
  606340260, 606377124, 604017828, 613455012, 9475236, 311465124, 311465124, 311465124, 9475236,
  160470180, 151032996, 155751588, 155714724, 155862180, 155862180, 155862180, 155861028,
  155861604, 4866660, 608846436, 608846436, 608846436, 604127844, 606487140, 606487140,
  606487140, 2359890, 304423506, 304423506, 304423506, 302064210, 311501394, 311501394,
  311501394, 9511506, 160506450, 160505874, 160508178, 160508178, 160508178, 160434450,
  160471314, 151034130, 155752722, 4757778, 608737554, 608737554, 608737554, 4757778, 306747666,
  302029074, 304388370, 304351506, 304498962, 304498962, 304498962, 304496658, 304497810,
  2507922, 153502866, 153502866, 153502866, 151143570, 160580754, 160580754, 160580754, 9438345]
def masks5_3 : List ℕ := [172032, 352496256, 352496256, 352496256, 352496256, 358001280,
  357829248, 357829248, 5507712, 5507712, 5507712, 5507712, 5507712, 710150784, 710150784,
  710236800, 704731776, 704731776, 704731776, 704731776, 86058, 11096106, 11096106, 363417642,
  363417642, 363417642, 363331626, 363331626, 363331626, 363331626, 352321578, 352322922, 1386,
  1386, 1386, 173418, 173418, 5678442, 5678442, 710321514, 710321514, 710321514, 5678442,
  5678442, 173418, 173418, 1386, 1386, 1386, 352322922, 352321578, 363331626, 363331626,
  363331626, 363331626, 363417642, 363417642, 363417642, 11096106, 11096106, 86016, 704731776,
  704731776, 704731776, 704731776, 710236800, 710150784, 710150784, 5507712, 5507712, 5507712,
  5507712, 5507712, 357829248, 357829248, 358001280, 352496256, 352496256, 352496256, 352496256,
  172053]
def masks5_4 : List ℕ := [9438354, 160580754, 160580754, 160580754, 151143570, 153502866,
  153502866, 153502866, 2507922, 304497810, 304496658, 304498962, 304498962, 304498962,
  304351506, 304388370, 302029074, 306747666, 4757778, 608737554, 608737554, 608737554, 4757778,
  155752722, 151034130, 160471314, 160434450, 160508178, 160508178, 160508178, 160505874,
  160506450, 9511506, 311501394, 311501394, 311501394, 302064210, 304423506, 304423506,
  304423506, 2359908, 606487140, 606487140, 606487140, 604127844, 608846436, 608846436,
  608846436, 4866660, 155861604, 155861028, 155862180, 155862180, 155862180, 155714724,
  155751588, 151032996, 160470180, 9475236, 311465124, 311465124, 311465124, 9475236, 613455012,
  604017828, 606377124, 606340260, 606413988, 606413988, 606413988, 606412836, 606415140,
  2435364, 153430308, 153430308, 153430308, 151071012, 155789604, 155789604, 155789604, 4720905]
def masks5_5 : List ℕ := [541098246, 566330118, 29459206, 63013638, 58819334, 59081478, 59048710,
  59179782, 42402566, 109511430, 101122566, 101647878, 68093446, 202311174, 202245638, 202249734,
  201987590, 203036166, 135927302, 404362758, 269489164, 808467468, 540032012, 556809228,
  555760652, 559954956, 559950860, 559967244, 23096332, 56650764, 54552588, 62941260, 46164044,
  113272908, 113264716, 113297484, 109103180, 109365324, 75810892, 210028620, 134512728,
  403538136, 269320408, 806191320, 805929176, 806977752, 806944984, 807076056, 538640600,
  555417816, 554893464, 556990872, 20119960, 53674392, 53608856, 53612952, 52564376, 56758680,
  39981464, 107090328, 71307568, 213922608, 146813744, 415249200, 411054896, 411317040,
  411312944, 411329328, 277111600, 813982512, 805593648, 806118960, 537683504, 554460720,
  554452528, 554485296, 554223152, 555271728, 18400816, 51955248, 34636833]

def treesChunk5_0 : List (ℕ × ℕ × ℕ × ℕ × FTree5) := [
  (0, 1, 1, 1,
    FTree5.S 1 19
      (FTree5.L 0 59 90 90 [(64, 14), (128, 10), (256, 4), (512, 3), (1024, 12), (2048, 24),
        (4096, 8), (8192, 4), (16384, 4), (32768, 9), (65536, 18), (131072, 18), (262144, 11),
        (524288, 7), (1048576, 5), (2097152, 17), (4194304, 12), (8388608, 6), (16777216, 6),
        (33554432, 9), (67108864, 11), (134217728, 10), (268435456, 11), (536870912, 7)])
      (FTree5.S 2 19
        (FTree5.L 0 183 117 183 [(64, 27), (128, 19), (256, 8), (512, 6), (1024, 24), (2048, 50),
          (4096, 17), (8192, 8), (16384, 8), (32768, 19), (65536, 39), (131072, 36),
          (262144, 21), (524288, 13), (1048576, 11), (2097152, 36), (4194304, 23), (8388608, 12),
          (16777216, 11), (33554432, 22), (67108864, 20), (134217728, 19), (268435456, 24),
          (536870912, 13)])
        (FTree5.S 3 19
          (FTree5.L 0 876 876 562 [(64, 135), (128, 91), (256, 37), (512, 26), (1024, 117),
            (2048, 250), (4096, 75), (8192, 38), (16384, 44), (32768, 88), (65536, 180),
            (131072, 176), (262144, 104), (524288, 63), (1048576, 64), (2097152, 168),
            (4194304, 89), (8388608, 56), (16777216, 59), (33554432, 101), (67108864, 97),
            (134217728, 96), (268435456, 103), (536870912, 61)])
          (FTree5.L 0 170 170 170 [(64, 10), (128, 35), (256, 50), (512, 37), (1024, 10),
            (2048, 4), (4096, 17), (8192, 48), (16384, 46), (32768, 18), (65536, 7), (131072, 6),
            (262144, 22), (524288, 26), (1048576, 25), (2097152, 13), (4194304, 10),
            (8388608, 15), (16777216, 10), (33554432, 10), (67108864, 22), (134217728, 25),
            (268435456, 24), (536870912, 22)])))),
  (0, 1, 1, 2,
    FTree5.S 1 19
      (FTree5.L 0 81 115 105 [(64, 23), (128, 13), (256, 4), (512, 5), (1024, 16), (2048, 24),
        (4096, 15), (8192, 6), (16384, 6), (32768, 12), (65536, 18), (131072, 20), (262144, 11),
        (524288, 8), (1048576, 10), (2097152, 15), (4194304, 14), (8388608, 13), (16777216, 11),
        (33554432, 11), (67108864, 12), (134217728, 12), (268435456, 12), (536870912, 11)])
      (FTree5.S 2 19
        (FTree5.L 0 107 76 97 [(64, 20), (128, 10), (256, 4), (512, 5), (1024, 16), (2048, 24),
          (4096, 14), (8192, 6), (16384, 5), (32768, 11), (65536, 18), (131072, 20),
          (262144, 10), (524288, 8), (1048576, 10), (2097152, 13), (4194304, 12), (8388608, 12),
          (16777216, 10), (33554432, 11), (67108864, 12), (134217728, 11), (268435456, 10),
          (536870912, 10)])
        (FTree5.L 0 3846 3846 3914 [(64, 267), (128, 780), (256, 957), (512, 787), (1024, 273),
          (2048, 114), (4096, 559), (8192, 1000), (16384, 992), (32768, 570), (65536, 126),
          (131072, 122), (262144, 453), (524288, 499), (1048576, 484), (2097152, 371),
          (4194304, 318), (8388608, 377), (16777216, 280), (33554432, 293), (67108864, 442),
          (134217728, 554), (268435456, 564), (536870912, 429)]))),
  (0, 1, 1, 4,
    FTree5.S 1 19
      (FTree5.L 0 81 115 105 [(64, 23), (128, 13), (256, 4), (512, 5), (1024, 16), (2048, 24),
        (4096, 15), (8192, 6), (16384, 6), (32768, 12), (65536, 18), (131072, 20), (262144, 11),
        (524288, 8), (1048576, 10), (2097152, 15), (4194304, 14), (8388608, 13), (16777216, 11),
        (33554432, 11), (67108864, 12), (134217728, 12), (268435456, 12), (536870912, 11)])
      (FTree5.S 2 19
        (FTree5.L 0 107 76 97 [(64, 20), (128, 10), (256, 4), (512, 5), (1024, 16), (2048, 24),
          (4096, 14), (8192, 6), (16384, 5), (32768, 11), (65536, 18), (131072, 20),
          (262144, 10), (524288, 8), (1048576, 10), (2097152, 13), (4194304, 12), (8388608, 12),
          (16777216, 10), (33554432, 11), (67108864, 12), (134217728, 11), (268435456, 10),
          (536870912, 10)])
        (FTree5.L 0 3846 3846 3914 [(64, 267), (128, 780), (256, 957), (512, 787), (1024, 273),
          (2048, 114), (4096, 559), (8192, 1000), (16384, 992), (32768, 570), (65536, 126),
          (131072, 122), (262144, 453), (524288, 499), (1048576, 484), (2097152, 371),
          (4194304, 318), (8388608, 377), (16777216, 280), (33554432, 293), (67108864, 442),
          (134217728, 554), (268435456, 564), (536870912, 429)]))),
  (0, 1, 1, 5,
    FTree5.S 1 19
      (FTree5.L 0 59 90 90 [(64, 14), (128, 10), (256, 4), (512, 3), (1024, 12), (2048, 24),
        (4096, 8), (8192, 4), (16384, 4), (32768, 9), (65536, 18), (131072, 18), (262144, 11),
        (524288, 7), (1048576, 5), (2097152, 17), (4194304, 12), (8388608, 6), (16777216, 6),
        (33554432, 9), (67108864, 11), (134217728, 10), (268435456, 11), (536870912, 7)])
      (FTree5.S 2 19
        (FTree5.L 0 183 117 183 [(64, 27), (128, 19), (256, 8), (512, 6), (1024, 24), (2048, 50),
          (4096, 17), (8192, 8), (16384, 8), (32768, 19), (65536, 39), (131072, 36),
          (262144, 21), (524288, 13), (1048576, 11), (2097152, 36), (4194304, 23), (8388608, 12),
          (16777216, 11), (33554432, 22), (67108864, 20), (134217728, 19), (268435456, 24),
          (536870912, 13)])
        (FTree5.S 3 59
          (FTree5.L 0 170 170 170 [(64, 10), (128, 35), (256, 50), (512, 37), (1024, 10),
            (2048, 4), (4096, 17), (8192, 48), (16384, 46), (32768, 18), (65536, 7), (131072, 6),
            (262144, 22), (524288, 26), (1048576, 25), (2097152, 13), (4194304, 10),
            (8388608, 15), (16777216, 10), (33554432, 10), (67108864, 22), (134217728, 25),
            (268435456, 24), (536870912, 22)])
          (FTree5.L 0 876 876 562 [(64, 135), (128, 91), (256, 37), (512, 26), (1024, 117),
            (2048, 250), (4096, 75), (8192, 38), (16384, 44), (32768, 88), (65536, 180),
            (131072, 176), (262144, 104), (524288, 63), (1048576, 64), (2097152, 168),
            (4194304, 89), (8388608, 56), (16777216, 59), (33554432, 101), (67108864, 97),
            (134217728, 96), (268435456, 103), (536870912, 61)])))),
  (0, 1, 2, 5,
    FTree5.S 1 19
      (FTree5.L 0 81 105 115 [(64, 23), (128, 13), (256, 4), (512, 5), (1024, 16), (2048, 24),
        (4096, 15), (8192, 6), (16384, 6), (32768, 12), (65536, 18), (131072, 20), (262144, 11),
        (524288, 8), (1048576, 10), (2097152, 15), (4194304, 14), (8388608, 13), (16777216, 11),
        (33554432, 11), (67108864, 12), (134217728, 12), (268435456, 12), (536870912, 11)])
      (FTree5.S 3 59
        (FTree5.L 0 3846 3914 3846 [(64, 267), (128, 780), (256, 957), (512, 787), (1024, 273),
          (2048, 114), (4096, 559), (8192, 1000), (16384, 992), (32768, 570), (65536, 126),
          (131072, 122), (262144, 453), (524288, 499), (1048576, 484), (2097152, 371),
          (4194304, 318), (8388608, 377), (16777216, 280), (33554432, 293), (67108864, 442),
          (134217728, 554), (268435456, 564), (536870912, 429)])
        (FTree5.L 0 107 97 76 [(64, 20), (128, 10), (256, 4), (512, 5), (1024, 16), (2048, 24),
          (4096, 14), (8192, 6), (16384, 5), (32768, 11), (65536, 18), (131072, 20),
          (262144, 10), (524288, 8), (1048576, 10), (2097152, 13), (4194304, 12), (8388608, 12),
          (16777216, 10), (33554432, 11), (67108864, 12), (134217728, 11), (268435456, 10),
          (536870912, 10)]))),
  (1, 0, 1, 1,
    FTree5.L 0 1559 1552 1552 [(4, 559), (32, 1000), (64, 316), (128, 457), (1024, 35),
      (2048, 152), (4096, 285), (8192, 1), (16384, 185), (65536, 352), (131072, 144),
      (262144, 66), (524288, 131), (2097152, 391), (8388608, 2), (16777216, 129), (33554432, 68),
      (67108864, 195), (134217728, 67), (268435456, 129)]),
  (1, 0, 1, 2,
    FTree5.S 1 59
      (FTree5.L 0 30 97 66 [(4, 16), (8, 50), (16, 38), (32, 30), (512, 7), (1024, 6), (2048, 8),
        (4096, 4), (8192, 4), (16384, 8), (65536, 4), (131072, 1), (262144, 1), (524288, 1),
        (1048576, 1), (8388608, 6), (16777216, 2), (33554432, 1), (67108864, 3), (134217728, 1),
        (268435456, 2)])
      (FTree5.L 0 22 40 36 [(4, 2), (8, 6), (16, 7), (32, 6), (64, 4), (128, 8), (512, 10),
        (1024, 7), (2048, 12), (4096, 5), (8192, 3), (16384, 2), (65536, 3), (131072, 4),
        (262144, 1), (524288, 1), (1048576, 1), (2097152, 1), (8388608, 1), (16777216, 3),
        (33554432, 3), (67108864, 4), (134217728, 3), (268435456, 3)])),
  (1, 0, 1, 4,
    FTree5.S 1 59
      (FTree5.L 0 618 1842 1214 [(4, 226), (8, 1000), (16, 649), (32, 571), (64, 3), (512, 139),
        (1024, 128), (2048, 139), (4096, 67), (8192, 101), (16384, 155), (65536, 64),
        (131072, 20), (262144, 18), (524288, 28), (1048576, 23), (2097152, 12), (8388608, 123),
        (16777216, 44), (33554432, 24), (67108864, 70), (134217728, 26), (268435456, 45)])
      (FTree5.L 0 22 40 36 [(4, 2), (8, 6), (16, 7), (32, 6), (64, 4), (128, 8), (512, 10),
        (1024, 7), (2048, 12), (4096, 5), (8192, 3), (16384, 2), (65536, 3), (131072, 4),
        (262144, 1), (524288, 1), (1048576, 1), (2097152, 1), (8388608, 1), (16777216, 3),
        (33554432, 3), (67108864, 4), (134217728, 3), (268435456, 3)])),
  (1, 0, 1, 5,
    FTree5.L 0 1559 1552 1552 [(4, 559), (32, 1000), (64, 316), (128, 457), (1024, 35),
      (2048, 152), (4096, 285), (8192, 1), (16384, 185), (65536, 352), (131072, 144),
      (262144, 66), (524288, 131), (2097152, 391), (8388608, 2), (16777216, 129), (33554432, 68),
      (67108864, 195), (134217728, 67), (268435456, 129)]),
  (1, 0, 2, 5,
    FTree5.S 1 59
      (FTree5.L 0 30 66 97 [(4, 16), (8, 50), (16, 38), (32, 30), (512, 7), (1024, 6), (2048, 8),
        (4096, 4), (8192, 4), (16384, 8), (65536, 4), (131072, 1), (262144, 1), (524288, 1),
        (1048576, 1), (8388608, 6), (16777216, 2), (33554432, 1), (67108864, 3), (134217728, 1),
        (268435456, 2)])
      (FTree5.L 0 22 36 40 [(4, 2), (8, 6), (16, 7), (32, 6), (64, 4), (128, 8), (512, 10),
        (1024, 7), (2048, 12), (4096, 5), (8192, 3), (16384, 2), (65536, 3), (131072, 4),
        (262144, 1), (524288, 1), (1048576, 1), (2097152, 1), (8388608, 1), (16777216, 3),
        (33554432, 3), (67108864, 4), (134217728, 3), (268435456, 3)])),
  (1, 0, 4, 5,
    FTree5.S 1 59
      (FTree5.L 0 618 1214 1842 [(4, 226), (8, 1000), (16, 649), (32, 571), (64, 3), (512, 139),
        (1024, 128), (2048, 139), (4096, 67), (8192, 101), (16384, 155), (65536, 64),
        (131072, 20), (262144, 18), (524288, 28), (1048576, 23), (2097152, 12), (8388608, 123),
        (16777216, 44), (33554432, 24), (67108864, 70), (134217728, 26), (268435456, 45)])
      (FTree5.L 0 22 36 40 [(4, 2), (8, 6), (16, 7), (32, 6), (64, 4), (128, 8), (512, 10),
        (1024, 7), (2048, 12), (4096, 5), (8192, 3), (16384, 2), (65536, 3), (131072, 4),
        (262144, 1), (524288, 1), (1048576, 1), (2097152, 1), (8388608, 1), (16777216, 3),
        (33554432, 3), (67108864, 4), (134217728, 3), (268435456, 3)])),
  (1, 0, 5, 5,
    FTree5.L 0 1559 1552 1552 [(4, 559), (32, 1000), (64, 316), (128, 457), (1024, 35),
      (2048, 152), (4096, 285), (8192, 1), (16384, 185), (65536, 352), (131072, 144),
      (262144, 66), (524288, 131), (2097152, 391), (8388608, 2), (16777216, 129), (33554432, 68),
      (67108864, 195), (134217728, 67), (268435456, 129)]),
  (1, 1, 1, 1,
    FTree5.L 0 534 534 534 [(4, 14), (32, 250), (64, 115), (128, 104), (512, 22), (1024, 74),
      (2048, 156), (4096, 83), (8192, 1), (16384, 35), (65536, 124), (131072, 67), (262144, 30),
      (524288, 55), (2097152, 141), (8388608, 47), (16777216, 62), (33554432, 36),
      (67108864, 92), (134217728, 37), (268435456, 63)]),
  (1, 1, 1, 2,
    FTree5.S 1 19
      (FTree5.L 0 99 198 147 [(4, 6), (8, 27), (64, 41), (128, 26), (512, 7), (1024, 26),
        (2048, 50), (4096, 36), (8192, 3), (16384, 8), (65536, 30), (131072, 28), (262144, 4),
        (524288, 23), (1048576, 4), (2097152, 23), (8388608, 16), (16777216, 18), (33554432, 13),
        (67108864, 26), (134217728, 11), (268435456, 19)])
      (FTree5.S 2 19
        (FTree5.L 0 361 175 267 [(4, 10), (8, 47), (64, 80), (128, 49), (512, 11), (1024, 45),
          (2048, 100), (4096, 65), (8192, 5), (16384, 15), (65536, 53), (131072, 50),
          (262144, 6), (524288, 40), (1048576, 7), (2097152, 39), (8388608, 34), (16777216, 35),
          (33554432, 22), (67108864, 42), (134217728, 17), (268435456, 35)])
        (FTree5.L 0 176 176 256 [(8, 1), (16, 60), (32, 100), (64, 1), (128, 13), (512, 53),
          (1024, 20), (2048, 38), (4096, 30), (8192, 17), (16384, 36), (65536, 26), (131072, 4),
          (262144, 8), (524288, 25), (1048576, 7), (2097152, 23), (8388608, 48), (16777216, 28),
          (33554432, 4), (67108864, 31), (134217728, 5), (268435456, 31)]))),
  (1, 1, 1, 3,
    FTree5.S 1 19
      (FTree5.L 0 146 335 282 [(4, 100), (8, 13), (16, 13), (32, 6), (64, 71), (128, 80),
        (512, 9), (1024, 35), (2048, 46), (4096, 21), (8192, 15), (16384, 11), (65536, 46),
        (131072, 56), (262144, 11), (524288, 24), (1048576, 10), (2097152, 77), (8388608, 18),
        (16777216, 13), (33554432, 25), (67108864, 26), (134217728, 22), (268435456, 16)])
      (FTree5.S 2 19
        (FTree5.L 0 41 17 35 [(4, 12), (8, 1), (16, 2), (32, 1), (64, 10), (128, 10), (512, 1),
          (1024, 4), (2048, 5), (4096, 3), (8192, 2), (16384, 1), (65536, 6), (131072, 6),
          (262144, 1), (524288, 3), (1048576, 1), (2097152, 11), (8388608, 2), (16777216, 2),
          (33554432, 2), (67108864, 3), (134217728, 3), (268435456, 2)])
        (FTree5.L 0 40 40 52 [(4, 3), (16, 20), (32, 24), (64, 5), (128, 6), (512, 16), (1024, 7),
          (2048, 11), (4096, 2), (8192, 5), (16384, 4), (65536, 2), (131072, 1), (262144, 2),
          (524288, 1), (1048576, 2), (2097152, 5), (8388608, 9), (16777216, 2), (33554432, 1),
          (67108864, 1), (134217728, 2), (268435456, 2)])))]

def treesChunk5_15 : List (ℕ × ℕ × ℕ × ℕ × FTree5) := [
  (1, 1, 1, 4,
    FTree5.S 1 19
      (FTree5.L 0 99 198 147 [(4, 6), (8, 27), (64, 41), (128, 26), (512, 7), (1024, 26),
        (2048, 50), (4096, 36), (8192, 3), (16384, 8), (65536, 30), (131072, 28), (262144, 4),
        (524288, 23), (1048576, 4), (2097152, 23), (8388608, 16), (16777216, 18), (33554432, 13),
        (67108864, 26), (134217728, 11), (268435456, 19)])
      (FTree5.S 2 19
        (FTree5.L 0 361 175 267 [(4, 10), (8, 47), (64, 80), (128, 49), (512, 11), (1024, 45),
          (2048, 100), (4096, 65), (8192, 5), (16384, 15), (65536, 53), (131072, 50),
          (262144, 6), (524288, 40), (1048576, 7), (2097152, 39), (8388608, 34), (16777216, 35),
          (33554432, 22), (67108864, 42), (134217728, 17), (268435456, 35)])
        (FTree5.L 0 176 176 256 [(8, 1), (16, 60), (32, 100), (64, 1), (128, 13), (512, 53),
          (1024, 20), (2048, 38), (4096, 30), (8192, 17), (16384, 36), (65536, 26), (131072, 4),
          (262144, 8), (524288, 25), (1048576, 7), (2097152, 23), (8388608, 48), (16777216, 28),
          (33554432, 4), (67108864, 31), (134217728, 5), (268435456, 31)]))),
  (1, 1, 1, 5,
    FTree5.L 0 534 534 534 [(4, 14), (32, 250), (64, 115), (128, 104), (512, 22), (1024, 74),
      (2048, 156), (4096, 83), (8192, 1), (16384, 35), (65536, 124), (131072, 67), (262144, 30),
      (524288, 55), (2097152, 141), (8388608, 47), (16777216, 62), (33554432, 36),
      (67108864, 92), (134217728, 37), (268435456, 63)]),
  (1, 1, 2, 2,
    FTree5.L 0 287 191 191 [(8, 100), (128, 18), (512, 45), (1024, 27), (2048, 44), (4096, 56),
      (8192, 3), (16384, 21), (65536, 52), (131072, 35), (262144, 22), (524288, 43),
      (1048576, 1), (2097152, 20), (8388608, 42), (16777216, 36), (33554432, 11), (67108864, 47),
      (134217728, 11), (268435456, 36)]),
  (1, 1, 2, 3,
    FTree5.S 1 39
      (FTree5.L 0 140 212 184 [(4, 56), (8, 15), (16, 16), (64, 59), (128, 7), (512, 14),
        (1024, 52), (2048, 100), (4096, 11), (8192, 9), (16384, 19), (65536, 2), (131072, 14),
        (262144, 2), (524288, 19), (1048576, 1), (2097152, 25), (8388608, 61), (16777216, 7),
        (33554432, 12), (67108864, 18), (134217728, 11), (268435456, 7)])
      (FTree5.L 0 50 95 77 [(4, 5), (8, 3), (16, 50), (32, 37), (64, 14), (128, 27), (512, 9),
        (1024, 3), (2048, 18), (4096, 5), (8192, 4), (65536, 6), (131072, 4), (262144, 3),
        (524288, 14), (1048576, 5), (2097152, 4), (8388608, 2), (16777216, 2), (33554432, 2),
        (67108864, 2), (134217728, 2), (268435456, 2)])),
  (1, 1, 2, 4,
    FTree5.L 0 711 470 470 [(8, 250), (128, 45), (512, 112), (1024, 66), (2048, 111),
      (4096, 136), (8192, 7), (16384, 48), (65536, 130), (131072, 88), (262144, 56),
      (524288, 106), (1048576, 3), (2097152, 51), (8388608, 104), (16777216, 86), (33554432, 27),
      (67108864, 112), (134217728, 28), (268435456, 87)]),
  (1, 1, 2, 5,
    FTree5.S 1 19
      (FTree5.L 0 99 147 198 [(4, 6), (8, 27), (64, 41), (128, 26), (512, 7), (1024, 26),
        (2048, 50), (4096, 36), (8192, 3), (16384, 8), (65536, 30), (131072, 28), (262144, 4),
        (524288, 23), (1048576, 4), (2097152, 23), (8388608, 16), (16777216, 18), (33554432, 13),
        (67108864, 26), (134217728, 11), (268435456, 19)])
      (FTree5.S 3 59
        (FTree5.L 0 176 256 176 [(8, 1), (16, 60), (32, 100), (64, 1), (128, 13), (512, 53),
          (1024, 20), (2048, 38), (4096, 30), (8192, 17), (16384, 36), (65536, 26), (131072, 4),
          (262144, 8), (524288, 25), (1048576, 7), (2097152, 23), (8388608, 48), (16777216, 28),
          (33554432, 4), (67108864, 31), (134217728, 5), (268435456, 31)])
        (FTree5.L 0 361 267 175 [(4, 10), (8, 47), (64, 80), (128, 49), (512, 11), (1024, 45),
          (2048, 100), (4096, 65), (8192, 5), (16384, 15), (65536, 53), (131072, 50),
          (262144, 6), (524288, 40), (1048576, 7), (2097152, 39), (8388608, 34), (16777216, 35),
          (33554432, 22), (67108864, 42), (134217728, 17), (268435456, 35)]))),
  (1, 1, 3, 4,
    FTree5.S 1 39
      (FTree5.L 0 140 184 212 [(4, 56), (8, 15), (16, 16), (64, 59), (128, 7), (512, 14),
        (1024, 52), (2048, 100), (4096, 11), (8192, 9), (16384, 19), (65536, 2), (131072, 14),
        (262144, 2), (524288, 19), (1048576, 1), (2097152, 25), (8388608, 61), (16777216, 7),
        (33554432, 12), (67108864, 18), (134217728, 11), (268435456, 7)])
      (FTree5.L 0 50 77 95 [(4, 5), (8, 3), (16, 50), (32, 37), (64, 14), (128, 27), (512, 9),
        (1024, 3), (2048, 18), (4096, 5), (8192, 4), (65536, 6), (131072, 4), (262144, 3),
        (524288, 14), (1048576, 5), (2097152, 4), (8388608, 2), (16777216, 2), (33554432, 2),
        (67108864, 2), (134217728, 2), (268435456, 2)])),
  (1, 1, 3, 5,
    FTree5.S 1 19
      (FTree5.L 0 146 282 335 [(4, 100), (8, 13), (16, 13), (32, 6), (64, 71), (128, 80),
        (512, 9), (1024, 35), (2048, 46), (4096, 21), (8192, 15), (16384, 11), (65536, 46),
        (131072, 56), (262144, 11), (524288, 24), (1048576, 10), (2097152, 77), (8388608, 18),
        (16777216, 13), (33554432, 25), (67108864, 26), (134217728, 22), (268435456, 16)])
      (FTree5.S 3 59
        (FTree5.L 0 40 52 40 [(4, 3), (16, 20), (32, 24), (64, 5), (128, 6), (512, 16), (1024, 7),
          (2048, 11), (4096, 2), (8192, 5), (16384, 4), (65536, 2), (131072, 1), (262144, 2),
          (524288, 1), (1048576, 2), (2097152, 5), (8388608, 9), (16777216, 2), (33554432, 1),
          (67108864, 1), (134217728, 2), (268435456, 2)])
        (FTree5.L 0 41 35 17 [(4, 12), (8, 1), (16, 2), (32, 1), (64, 10), (128, 10), (512, 1),
          (1024, 4), (2048, 5), (4096, 3), (8192, 2), (16384, 1), (65536, 6), (131072, 6),
          (262144, 1), (524288, 3), (1048576, 1), (2097152, 11), (8388608, 2), (16777216, 2),
          (33554432, 2), (67108864, 3), (134217728, 3), (268435456, 2)]))),
  (1, 1, 4, 4,
    FTree5.L 0 703 462 462 [(8, 250), (128, 41), (512, 108), (1024, 68), (2048, 109),
      (4096, 136), (8192, 4), (16384, 49), (65536, 131), (131072, 87), (262144, 52),
      (524288, 102), (1048576, 1), (2097152, 47), (8388608, 100), (16777216, 87), (33554432, 27),
      (67108864, 115), (134217728, 27), (268435456, 87)]),
  (1, 1, 4, 5,
    FTree5.S 1 19
      (FTree5.L 0 99 147 198 [(4, 6), (8, 27), (64, 41), (128, 26), (512, 7), (1024, 26),
        (2048, 50), (4096, 36), (8192, 3), (16384, 8), (65536, 30), (131072, 28), (262144, 4),
        (524288, 23), (1048576, 4), (2097152, 23), (8388608, 16), (16777216, 18), (33554432, 13),
        (67108864, 26), (134217728, 11), (268435456, 19)])
      (FTree5.S 3 59
        (FTree5.L 0 176 256 176 [(8, 1), (16, 60), (32, 100), (64, 1), (128, 13), (512, 53),
          (1024, 20), (2048, 38), (4096, 30), (8192, 17), (16384, 36), (65536, 26), (131072, 4),
          (262144, 8), (524288, 25), (1048576, 7), (2097152, 23), (8388608, 48), (16777216, 28),
          (33554432, 4), (67108864, 31), (134217728, 5), (268435456, 31)])
        (FTree5.L 0 361 267 175 [(4, 10), (8, 47), (64, 80), (128, 49), (512, 11), (1024, 45),
          (2048, 100), (4096, 65), (8192, 5), (16384, 15), (65536, 53), (131072, 50),
          (262144, 6), (524288, 40), (1048576, 7), (2097152, 39), (8388608, 34), (16777216, 35),
          (33554432, 22), (67108864, 42), (134217728, 17), (268435456, 35)]))),
  (1, 1, 5, 5,
    FTree5.L 0 534 534 534 [(4, 14), (32, 250), (64, 115), (128, 104), (512, 22), (1024, 74),
      (2048, 156), (4096, 83), (8192, 1), (16384, 35), (65536, 124), (131072, 67), (262144, 30),
      (524288, 55), (2097152, 141), (8388608, 47), (16777216, 62), (33554432, 36),
      (67108864, 92), (134217728, 37), (268435456, 63)]),
  (1, 2, 2, 3,
    FTree5.L 0 96 96 106 [(4, 33), (8, 50), (16, 33), (64, 16), (128, 20), (512, 20), (1024, 16),
      (2048, 36), (4096, 8), (8192, 5), (16384, 3), (65536, 3), (131072, 6), (262144, 1),
      (524288, 9), (1048576, 1), (2097152, 8), (8388608, 9), (16777216, 2), (33554432, 6),
      (67108864, 9), (134217728, 5), (268435456, 3)]),
  (1, 2, 2, 5,
    FTree5.L 0 191 191 287 [(8, 100), (128, 18), (512, 45), (1024, 27), (2048, 44), (4096, 56),
      (8192, 3), (16384, 21), (65536, 52), (131072, 35), (262144, 22), (524288, 43),
      (1048576, 1), (2097152, 20), (8388608, 42), (16777216, 36), (33554432, 11), (67108864, 47),
      (134217728, 11), (268435456, 36)]),
  (1, 2, 3, 4,
    FTree5.L 0 480 536 480 [(4, 152), (8, 250), (16, 158), (64, 79), (128, 94), (512, 101),
      (1024, 73), (2048, 178), (4096, 40), (8192, 27), (16384, 17), (65536, 13), (131072, 34),
      (262144, 7), (524288, 50), (1048576, 8), (2097152, 44), (8388608, 44), (16777216, 15),
      (33554432, 28), (67108864, 43), (134217728, 30), (268435456, 14)]),
  (1, 2, 3, 5,
    FTree5.S 1 39
      (FTree5.L 0 59 63 95 [(4, 3), (8, 4), (16, 50), (64, 20), (128, 3), (512, 8), (1024, 21),
        (2048, 34), (4096, 6), (8192, 2), (16384, 2), (65536, 1), (131072, 6), (524288, 9),
        (2097152, 13), (8388608, 19), (16777216, 1), (33554432, 4), (67108864, 6),
        (134217728, 4), (268435456, 2)])
      (FTree5.L 0 29 46 50 [(4, 24), (8, 1), (16, 3), (32, 24), (64, 7), (128, 16), (512, 6),
        (1024, 2), (2048, 12), (4096, 3), (8192, 2), (65536, 4), (131072, 3), (262144, 1),
        (524288, 7), (1048576, 2), (2097152, 2), (8388608, 1), (16777216, 1), (33554432, 1),
        (67108864, 2), (134217728, 1), (268435456, 1)]))]

def treesChunk5_30 : List (ℕ × ℕ × ℕ × ℕ × FTree5) := [
  (1, 2, 4, 5,
    FTree5.L 0 470 470 711 [(8, 250), (128, 45), (512, 112), (1024, 66), (2048, 111),
      (4096, 136), (8192, 7), (16384, 48), (65536, 130), (131072, 88), (262144, 56),
      (524288, 106), (1048576, 3), (2097152, 51), (8388608, 104), (16777216, 86), (33554432, 27),
      (67108864, 112), (134217728, 28), (268435456, 87)]),
  (1, 2, 5, 5,
    FTree5.S 1 39
      (FTree5.S 1 19
        (FTree5.L 0 356 605 605 [(8, 27), (16, 69), (64, 186), (128, 26), (512, 250), (1024, 7),
          (2048, 83), (4096, 104), (8192, 1), (16384, 103), (65536, 51), (131072, 99),
          (524288, 49), (1048576, 3), (2097152, 132), (8388608, 85), (16777216, 80),
          (33554432, 38), (67108864, 81), (134217728, 9), (268435456, 84)])
        (FTree5.L 0 32 53 53 [(16, 12), (32, 1), (128, 2), (512, 7), (1024, 2), (2048, 24),
          (4096, 7), (8192, 5), (16384, 3), (65536, 18), (131072, 3), (262144, 3), (524288, 8),
          (1048576, 2), (2097152, 6), (8388608, 8), (16777216, 7), (33554432, 3), (67108864, 9),
          (134217728, 3), (268435456, 6)]))
      (FTree5.L 0 37 50 50 [(4, 11), (8, 4), (32, 24), (64, 5), (128, 10), (512, 2), (1024, 2),
        (2048, 10), (4096, 6), (8192, 1), (16384, 3), (65536, 10), (131072, 4), (262144, 2),
        (524288, 8), (1048576, 3), (2097152, 7), (8388608, 4), (16777216, 5), (33554432, 3),
        (67108864, 7), (134217728, 3), (268435456, 6)])),
  (1, 3, 4, 4,
    FTree5.L 0 213 193 193 [(4, 61), (8, 100), (16, 62), (64, 31), (128, 43), (512, 44),
      (1024, 31), (2048, 67), (4096, 16), (8192, 11), (16384, 6), (65536, 6), (131072, 12),
      (262144, 3), (524288, 20), (1048576, 3), (2097152, 17), (8388608, 17), (16777216, 5),
      (33554432, 12), (67108864, 19), (134217728, 10), (268435456, 6)]),
  (1, 3, 4, 5,
    FTree5.S 2 39
      (FTree5.L 0 46 29 50 [(4, 24), (8, 1), (16, 3), (32, 24), (64, 7), (128, 16), (512, 6),
        (1024, 2), (2048, 12), (4096, 3), (8192, 2), (65536, 4), (131072, 3), (262144, 1),
        (524288, 7), (1048576, 2), (2097152, 2), (8388608, 1), (16777216, 1), (33554432, 1),
        (67108864, 2), (134217728, 1), (268435456, 1)])
      (FTree5.L 0 63 59 95 [(4, 3), (8, 4), (16, 50), (64, 20), (128, 3), (512, 8), (1024, 21),
        (2048, 34), (4096, 6), (8192, 2), (16384, 2), (65536, 1), (131072, 6), (524288, 9),
        (2097152, 13), (8388608, 19), (16777216, 1), (33554432, 4), (67108864, 6),
        (134217728, 4), (268435456, 2)])),
  (1, 3, 5, 5,
    FTree5.S 1 19
      (FTree5.L 0 24 43 43 [(4, 5), (8, 3), (16, 5), (32, 11), (64, 11), (128, 2), (512, 1),
        (1024, 5), (2048, 1), (4096, 4), (8192, 2), (16384, 2), (65536, 5), (131072, 4),
        (262144, 1), (524288, 7), (1048576, 1), (2097152, 12), (8388608, 11), (16777216, 3),
        (33554432, 3), (67108864, 4), (134217728, 4), (268435456, 4)])
      (FTree5.S 1 50
        (FTree5.L 0 36 55 55 [(4, 8), (16, 7), (32, 2), (64, 5), (128, 24), (512, 20), (1024, 5),
          (2048, 21), (4096, 3), (8192, 5), (16384, 4), (65536, 4), (131072, 3), (262144, 4),
          (524288, 3), (1048576, 2), (2097152, 4), (8388608, 4), (16777216, 4), (33554432, 3),
          (67108864, 4), (134217728, 4), (268435456, 4)])
        (FTree5.L 0 35 53 53 [(4, 7), (16, 9), (32, 15), (64, 24), (128, 6), (512, 2), (1024, 19),
          (2048, 3), (4096, 1), (8192, 6), (131072, 11), (262144, 2), (1048576, 2),
          (2097152, 12), (8388608, 6), (33554432, 6), (67108864, 1), (134217728, 10)]))),
  (1, 4, 4, 5,
    FTree5.L 0 462 462 703 [(8, 250), (128, 41), (512, 108), (1024, 68), (2048, 109),
      (4096, 136), (8192, 4), (16384, 49), (65536, 131), (131072, 87), (262144, 52),
      (524288, 102), (1048576, 1), (2097152, 47), (8388608, 100), (16777216, 87), (33554432, 27),
      (67108864, 115), (134217728, 27), (268435456, 87)]),
  (1, 4, 5, 5,
    FTree5.S 1 39
      (FTree5.L 0 37 50 50 [(4, 11), (8, 4), (32, 24), (64, 5), (128, 10), (512, 2), (1024, 2),
        (2048, 10), (4096, 6), (8192, 1), (16384, 3), (65536, 10), (131072, 4), (262144, 2),
        (524288, 8), (1048576, 3), (2097152, 7), (8388608, 4), (16777216, 5), (33554432, 3),
        (67108864, 7), (134217728, 3), (268435456, 6)])
      (FTree5.S 1 60
        (FTree5.L 0 32 53 53 [(16, 12), (32, 1), (128, 2), (512, 7), (1024, 2), (2048, 24),
          (4096, 7), (8192, 5), (16384, 3), (65536, 18), (131072, 3), (262144, 3), (524288, 8),
          (1048576, 2), (2097152, 6), (8388608, 8), (16777216, 7), (33554432, 3), (67108864, 9),
          (134217728, 3), (268435456, 6)])
        (FTree5.L 0 356 605 605 [(8, 27), (16, 69), (64, 186), (128, 26), (512, 250), (1024, 7),
          (2048, 83), (4096, 104), (8192, 1), (16384, 103), (65536, 51), (131072, 99),
          (524288, 49), (1048576, 3), (2097152, 132), (8388608, 85), (16777216, 80),
          (33554432, 38), (67108864, 81), (134217728, 9), (268435456, 84)]))),
  (1, 5, 5, 5,
    FTree5.L 0 534 534 534 [(4, 14), (32, 250), (64, 115), (128, 104), (512, 22), (1024, 74),
      (2048, 156), (4096, 83), (8192, 1), (16384, 35), (65536, 124), (131072, 67), (262144, 30),
      (524288, 55), (2097152, 141), (8388608, 47), (16777216, 62), (33554432, 36),
      (67108864, 92), (134217728, 37), (268435456, 63)]),
  (2, 0, 1, 1,
    FTree5.L 0 14 13 13 [(2, 6), (4, 1), (16, 2), (32, 5), (64, 4), (256, 1), (2048, 3),
      (4096, 1), (8192, 1), (16384, 1), (32768, 1), (65536, 1), (131072, 2), (524288, 1),
      (2097152, 4), (4194304, 1), (16777216, 1), (33554432, 1), (67108864, 1), (134217728, 1),
      (268435456, 1), (536870912, 1)]),
  (2, 0, 1, 5,
    FTree5.L 0 14 13 13 [(2, 6), (4, 1), (16, 2), (32, 5), (64, 4), (256, 1), (2048, 3),
      (4096, 1), (8192, 1), (16384, 1), (32768, 1), (65536, 1), (131072, 2), (524288, 1),
      (2097152, 4), (4194304, 1), (16777216, 1), (33554432, 1), (67108864, 1), (134217728, 1),
      (268435456, 1), (536870912, 1)]),
  (2, 0, 5, 5,
    FTree5.L 0 14 13 13 [(2, 6), (4, 1), (16, 2), (32, 5), (64, 4), (256, 1), (2048, 3),
      (4096, 1), (8192, 1), (16384, 1), (32768, 1), (65536, 1), (131072, 2), (524288, 1),
      (2097152, 4), (4194304, 1), (16777216, 1), (33554432, 1), (67108864, 1), (134217728, 1),
      (268435456, 1), (536870912, 1)]),
  (2, 1, 1, 1,
    FTree5.L 0 8 8 8 [(2, 2), (32, 3), (64, 2), (256, 1), (2048, 2), (4096, 1), (8192, 1),
      (16384, 1), (32768, 1), (65536, 1), (131072, 1), (524288, 1), (2097152, 2), (16777216, 1),
      (33554432, 1), (67108864, 1), (134217728, 1), (268435456, 1), (536870912, 1)]),
  (2, 1, 1, 2,
    FTree5.S 3 39
      (FTree5.L 0 259 259 206 [(2, 100), (16, 60), (32, 7), (64, 38), (256, 8), (512, 3),
        (2048, 43), (4096, 49), (8192, 35), (16384, 48), (32768, 45), (65536, 14), (131072, 22),
        (262144, 5), (524288, 17), (2097152, 22), (4194304, 11), (16777216, 32), (33554432, 46),
        (67108864, 27), (134217728, 23), (268435456, 40), (536870912, 33)])
      (FTree5.L 0 115 115 92 [(2, 2), (4, 24), (32, 50), (64, 21), (256, 6), (2048, 4),
        (4096, 18), (8192, 6), (16384, 8), (32768, 17), (65536, 21), (131072, 32), (524288, 5),
        (2097152, 16), (4194304, 4), (16777216, 17), (33554432, 10), (67108864, 13),
        (134217728, 17), (268435456, 14), (536870912, 18)])),
  (2, 1, 1, 3,
    FTree5.S 1 19
      (FTree5.L 0 68 155 145 [(2, 11), (4, 31), (16, 11), (32, 1), (64, 32), (256, 11), (512, 5),
        (2048, 50), (4096, 8), (8192, 4), (16384, 6), (32768, 8), (65536, 32), (131072, 37),
        (262144, 4), (524288, 11), (2097152, 39), (4194304, 4), (16777216, 9), (33554432, 11),
        (67108864, 12), (134217728, 12), (268435456, 12), (536870912, 9)])
      (FTree5.S 2 19
        (FTree5.L 0 314 137 288 [(2, 22), (4, 58), (16, 25), (32, 2), (64, 74), (256, 21),
          (512, 10), (2048, 100), (4096, 18), (8192, 7), (16384, 12), (32768, 16), (65536, 62),
          (131072, 65), (262144, 8), (524288, 27), (2097152, 78), (4194304, 7), (16777216, 19),
          (33554432, 26), (67108864, 20), (134217728, 22), (268435456, 23), (536870912, 18)])
        (FTree5.L 0 167 167 237 [(2, 6), (4, 13), (16, 70), (32, 100), (64, 23), (256, 27),
          (512, 66), (2048, 61), (4096, 16), (8192, 17), (16384, 21), (32768, 11), (65536, 10),
          (131072, 9), (262144, 3), (524288, 16), (2097152, 18), (4194304, 1), (16777216, 15),
          (33554432, 10), (67108864, 16), (134217728, 12), (268435456, 19), (536870912, 12)]))),
  (2, 1, 1, 4,
    FTree5.S 3 39
      (FTree5.L 0 115 115 92 [(2, 2), (4, 24), (32, 50), (64, 21), (256, 6), (2048, 4),
        (4096, 18), (8192, 6), (16384, 8), (32768, 17), (65536, 21), (131072, 32), (524288, 5),
        (2097152, 16), (4194304, 4), (16777216, 17), (33554432, 10), (67108864, 13),
        (134217728, 17), (268435456, 14), (536870912, 18)])
      (FTree5.L 0 259 259 206 [(2, 100), (16, 60), (32, 7), (64, 38), (256, 8), (512, 3),
        (2048, 43), (4096, 49), (8192, 35), (16384, 48), (32768, 45), (65536, 14), (131072, 22),
        (262144, 5), (524288, 17), (2097152, 22), (4194304, 11), (16777216, 32), (33554432, 46),
        (67108864, 27), (134217728, 23), (268435456, 40), (536870912, 33)]))]

def treesChunk5_45 : List (ℕ × ℕ × ℕ × ℕ × FTree5) := [
  (2, 1, 1, 5,
    FTree5.L 0 8 8 8 [(2, 2), (32, 3), (64, 2), (256, 1), (2048, 2), (4096, 1), (8192, 1),
      (16384, 1), (32768, 1), (65536, 1), (131072, 1), (524288, 1), (2097152, 2), (16777216, 1),
      (33554432, 1), (67108864, 1), (134217728, 1), (268435456, 1), (536870912, 1)]),
  (2, 1, 2, 3,
    FTree5.S 1 39
      (FTree5.L 0 165 455 325 [(2, 142), (4, 250), (16, 13), (64, 64), (256, 2), (512, 43),
        (2048, 139), (4096, 50), (8192, 9), (16384, 25), (32768, 20), (65536, 7), (131072, 23),
        (524288, 8), (2097152, 12), (4194304, 4), (16777216, 24), (33554432, 32), (67108864, 25),
        (134217728, 12), (268435456, 32), (536870912, 10)])
      (FTree5.S 1 60
        (FTree5.L 0 22 71 56 [(2, 1), (4, 3), (16, 24), (32, 6), (64, 1), (256, 14), (512, 18),
          (2048, 1), (4096, 4), (8192, 1), (16384, 3), (32768, 3), (65536, 13), (131072, 14),
          (262144, 1), (524288, 13), (2097152, 2), (4194304, 1), (16777216, 5), (33554432, 4),
          (67108864, 5), (134217728, 5), (268435456, 4), (536870912, 4)])
        (FTree5.L 0 12 38 31 [(4, 2), (16, 12), (32, 5), (64, 11), (2048, 12), (4096, 3),
          (8192, 7), (16384, 8), (32768, 2), (65536, 1), (524288, 2), (2097152, 3), (4194304, 1),
          (16777216, 4), (33554432, 1), (67108864, 3), (134217728, 2), (268435456, 2),
          (536870912, 2)]))),
  (2, 1, 2, 5,
    FTree5.S 2 39
      (FTree5.L 0 259 206 259 [(2, 100), (16, 60), (32, 7), (64, 38), (256, 8), (512, 3),
        (2048, 43), (4096, 49), (8192, 35), (16384, 48), (32768, 45), (65536, 14), (131072, 22),
        (262144, 5), (524288, 17), (2097152, 22), (4194304, 11), (16777216, 32), (33554432, 46),
        (67108864, 27), (134217728, 23), (268435456, 40), (536870912, 33)])
      (FTree5.L 0 115 92 115 [(2, 2), (4, 24), (32, 50), (64, 21), (256, 6), (2048, 4),
        (4096, 18), (8192, 6), (16384, 8), (32768, 17), (65536, 21), (131072, 32), (524288, 5),
        (2097152, 16), (4194304, 4), (16777216, 17), (33554432, 10), (67108864, 13),
        (134217728, 17), (268435456, 14), (536870912, 18)])),
  (2, 1, 3, 4,
    FTree5.S 1 39
      (FTree5.L 0 165 325 455 [(2, 142), (4, 250), (16, 13), (64, 64), (256, 2), (512, 43),
        (2048, 139), (4096, 50), (8192, 9), (16384, 25), (32768, 20), (65536, 7), (131072, 23),
        (524288, 8), (2097152, 12), (4194304, 4), (16777216, 24), (33554432, 32), (67108864, 25),
        (134217728, 12), (268435456, 32), (536870912, 10)])
      (FTree5.S 1 60
        (FTree5.L 0 22 56 71 [(2, 1), (4, 3), (16, 24), (32, 6), (64, 1), (256, 14), (512, 18),
          (2048, 1), (4096, 4), (8192, 1), (16384, 3), (32768, 3), (65536, 13), (131072, 14),
          (262144, 1), (524288, 13), (2097152, 2), (4194304, 1), (16777216, 5), (33554432, 4),
          (67108864, 5), (134217728, 5), (268435456, 4), (536870912, 4)])
        (FTree5.L 0 12 31 38 [(4, 2), (16, 12), (32, 5), (64, 11), (2048, 12), (4096, 3),
          (8192, 7), (16384, 8), (32768, 2), (65536, 1), (524288, 2), (2097152, 3), (4194304, 1),
          (16777216, 4), (33554432, 1), (67108864, 3), (134217728, 2), (268435456, 2),
          (536870912, 2)]))),
  (2, 1, 3, 5,
    FTree5.S 1 19
      (FTree5.L 0 68 145 155 [(2, 11), (4, 31), (16, 11), (32, 1), (64, 32), (256, 11), (512, 5),
        (2048, 50), (4096, 8), (8192, 4), (16384, 6), (32768, 8), (65536, 32), (131072, 37),
        (262144, 4), (524288, 11), (2097152, 39), (4194304, 4), (16777216, 9), (33554432, 11),
        (67108864, 12), (134217728, 12), (268435456, 12), (536870912, 9)])
      (FTree5.S 3 59
        (FTree5.L 0 167 237 167 [(2, 6), (4, 13), (16, 70), (32, 100), (64, 23), (256, 27),
          (512, 66), (2048, 61), (4096, 16), (8192, 17), (16384, 21), (32768, 11), (65536, 10),
          (131072, 9), (262144, 3), (524288, 16), (2097152, 18), (4194304, 1), (16777216, 15),
          (33554432, 10), (67108864, 16), (134217728, 12), (268435456, 19), (536870912, 12)])
        (FTree5.L 0 314 288 137 [(2, 22), (4, 58), (16, 25), (32, 2), (64, 74), (256, 21),
          (512, 10), (2048, 100), (4096, 18), (8192, 7), (16384, 12), (32768, 16), (65536, 62),
          (131072, 65), (262144, 8), (524288, 27), (2097152, 78), (4194304, 7), (16777216, 19),
          (33554432, 26), (67108864, 20), (134217728, 22), (268435456, 23), (536870912, 18)]))),
  (2, 1, 4, 5,
    FTree5.S 2 39
      (FTree5.L 0 115 92 115 [(2, 2), (4, 24), (32, 50), (64, 21), (256, 6), (2048, 4),
        (4096, 18), (8192, 6), (16384, 8), (32768, 17), (65536, 21), (131072, 32), (524288, 5),
        (2097152, 16), (4194304, 4), (16777216, 17), (33554432, 10), (67108864, 13),
        (134217728, 17), (268435456, 14), (536870912, 18)])
      (FTree5.L 0 259 206 259 [(2, 100), (16, 60), (32, 7), (64, 38), (256, 8), (512, 3),
        (2048, 43), (4096, 49), (8192, 35), (16384, 48), (32768, 45), (65536, 14), (131072, 22),
        (262144, 5), (524288, 17), (2097152, 22), (4194304, 11), (16777216, 32), (33554432, 46),
        (67108864, 27), (134217728, 23), (268435456, 40), (536870912, 33)])),
  (2, 1, 5, 5,
    FTree5.L 0 8 8 8 [(2, 2), (32, 3), (64, 2), (256, 1), (2048, 2), (4096, 1), (8192, 1),
      (16384, 1), (32768, 1), (65536, 1), (131072, 1), (524288, 1), (2097152, 2), (16777216, 1),
      (33554432, 1), (67108864, 1), (134217728, 1), (268435456, 1), (536870912, 1)]),
  (2, 2, 3, 5,
    FTree5.S 1 39
      (FTree5.L 0 277 462 474 [(2, 202), (4, 26), (16, 250), (64, 74), (256, 4), (512, 43),
        (2048, 180), (4096, 73), (8192, 9), (16384, 37), (32768, 49), (65536, 4), (131072, 39),
        (262144, 1), (524288, 15), (2097152, 20), (4194304, 6), (16777216, 20), (33554432, 54),
        (67108864, 20), (134217728, 11), (268435456, 65), (536870912, 13)])
      (FTree5.S 3 19
        (FTree5.L 0 63 68 32 [(4, 9), (16, 9), (32, 13), (64, 22), (512, 2), (2048, 24),
          (4096, 5), (8192, 15), (16384, 16), (32768, 3), (65536, 2), (131072, 1), (524288, 5),
          (2097152, 6), (4194304, 3), (16777216, 8), (33554432, 2), (67108864, 6),
          (134217728, 4), (268435456, 5), (536870912, 5)])
        (FTree5.L 0 61 80 80 [(4, 50), (16, 2), (32, 11), (64, 3), (256, 9), (512, 23), (2048, 2),
          (4096, 7), (8192, 1), (16384, 5), (32768, 3), (65536, 16), (131072, 23), (524288, 19),
          (2097152, 3), (4194304, 3), (16777216, 6), (33554432, 6), (67108864, 8),
          (134217728, 9), (268435456, 5), (536870912, 8)]))),
  (2, 2, 5, 5,
    FTree5.S 1 39
      (FTree5.L 0 206 259 259 [(2, 100), (16, 60), (32, 7), (64, 38), (256, 8), (512, 3),
        (2048, 43), (4096, 49), (8192, 35), (16384, 48), (32768, 45), (65536, 14), (131072, 22),
        (262144, 5), (524288, 17), (2097152, 22), (4194304, 11), (16777216, 32), (33554432, 46),
        (67108864, 27), (134217728, 23), (268435456, 40), (536870912, 33)])
      (FTree5.L 0 92 115 115 [(2, 2), (4, 24), (32, 50), (64, 21), (256, 6), (2048, 4),
        (4096, 18), (8192, 6), (16384, 8), (32768, 17), (65536, 21), (131072, 32), (524288, 5),
        (2097152, 16), (4194304, 4), (16777216, 17), (33554432, 10), (67108864, 13),
        (134217728, 17), (268435456, 14), (536870912, 18)])),
  (2, 3, 4, 5,
    FTree5.S 1 19
      (FTree5.L 0 42 98 75 [(2, 19), (4, 12), (16, 10), (32, 17), (64, 24), (256, 19), (2048, 3),
        (4096, 7), (8192, 7), (16384, 8), (32768, 7), (65536, 4), (131072, 5), (524288, 17),
        (2097152, 19), (4194304, 1), (16777216, 7), (33554432, 6), (67108864, 6), (134217728, 7),
        (268435456, 6), (536870912, 6)])
      (FTree5.S 2 39
        (FTree5.S 3 19
          (FTree5.L 0 68 63 32 [(4, 9), (16, 9), (32, 13), (64, 22), (512, 2), (2048, 24),
            (4096, 5), (8192, 15), (16384, 16), (32768, 3), (65536, 2), (131072, 1), (524288, 5),
            (2097152, 6), (4194304, 3), (16777216, 8), (33554432, 2), (67108864, 6),
            (134217728, 4), (268435456, 5), (536870912, 5)])
          (FTree5.L 0 80 61 80 [(4, 50), (16, 2), (32, 11), (64, 3), (256, 9), (512, 23),
            (2048, 2), (4096, 7), (8192, 1), (16384, 5), (32768, 3), (65536, 16), (131072, 23),
            (524288, 19), (2097152, 3), (4194304, 3), (16777216, 6), (33554432, 6),
            (67108864, 8), (134217728, 9), (268435456, 5), (536870912, 8)]))
        (FTree5.L 0 462 277 474 [(2, 202), (4, 26), (16, 250), (64, 74), (256, 4), (512, 43),
          (2048, 180), (4096, 73), (8192, 9), (16384, 37), (32768, 49), (65536, 4), (131072, 39),
          (262144, 1), (524288, 15), (2097152, 20), (4194304, 6), (16777216, 20), (33554432, 54),
          (67108864, 20), (134217728, 11), (268435456, 65), (536870912, 13)]))),
  (2, 3, 5, 5,
    FTree5.S 1 19
      (FTree5.L 0 7 10 10 [(2, 3), (4, 1), (16, 1), (32, 3), (64, 3), (256, 2), (2048, 1),
        (4096, 1), (8192, 1), (16384, 1), (32768, 1), (65536, 1), (131072, 1), (524288, 2),
        (2097152, 3), (16777216, 1), (33554432, 1), (67108864, 1), (134217728, 1),
        (268435456, 1), (536870912, 1)])
      (FTree5.S 1 50
        (FTree5.L 0 92 154 154 [(2, 3), (4, 11), (16, 55), (64, 14), (256, 12), (512, 57),
          (2048, 100), (4096, 6), (8192, 2), (16384, 3), (32768, 7), (65536, 24), (131072, 26),
          (262144, 2), (524288, 13), (2097152, 19), (4194304, 2), (16777216, 7), (33554432, 8),
          (67108864, 7), (134217728, 7), (268435456, 10), (536870912, 6)])
        (FTree5.L 0 273 318 318 [(2, 55), (4, 43), (16, 40), (32, 51), (64, 100), (256, 58),
          (512, 9), (2048, 32), (4096, 11), (8192, 55), (16384, 8), (32768, 50), (65536, 6),
          (131072, 64), (262144, 11), (524288, 38), (2097152, 79), (4194304, 7), (16777216, 6),
          (33554432, 49), (67108864, 10), (134217728, 60), (268435456, 9), (536870912, 61)]))),
  (2, 4, 5, 5,
    FTree5.S 1 39
      (FTree5.L 0 92 115 115 [(2, 2), (4, 24), (32, 50), (64, 21), (256, 6), (2048, 4),
        (4096, 18), (8192, 6), (16384, 8), (32768, 17), (65536, 21), (131072, 32), (524288, 5),
        (2097152, 16), (4194304, 4), (16777216, 17), (33554432, 10), (67108864, 13),
        (134217728, 17), (268435456, 14), (536870912, 18)])
      (FTree5.L 0 206 259 259 [(2, 100), (16, 60), (32, 7), (64, 38), (256, 8), (512, 3),
        (2048, 43), (4096, 49), (8192, 35), (16384, 48), (32768, 45), (65536, 14), (131072, 22),
        (262144, 5), (524288, 17), (2097152, 22), (4194304, 11), (16777216, 32), (33554432, 46),
        (67108864, 27), (134217728, 23), (268435456, 40), (536870912, 33)])),
  (2, 5, 5, 5,
    FTree5.L 0 8 8 8 [(2, 2), (32, 3), (64, 2), (256, 1), (2048, 2), (4096, 1), (8192, 1),
      (16384, 1), (32768, 1), (65536, 1), (131072, 1), (524288, 1), (2097152, 2), (16777216, 1),
      (33554432, 1), (67108864, 1), (134217728, 1), (268435456, 1), (536870912, 1)]),
  (3, 1, 1, 1,
    FTree5.L 0 9 9 9 [(2, 3), (32, 3), (64, 2), (128, 2), (256, 1), (1024, 1), (2048, 2),
      (4096, 1), (16384, 1), (65536, 1), (262144, 1), (524288, 1), (1048576, 1), (2097152, 2),
      (4194304, 1), (8388608, 1), (16777216, 1), (33554432, 1), (67108864, 1), (134217728, 1),
      (268435456, 1), (536870912, 1)]),
  (3, 1, 1, 2,
    FTree5.S 3 39
      (FTree5.L 0 137 137 126 [(2, 50), (8, 7), (32, 8), (64, 23), (128, 32), (256, 18), (512, 4),
        (1024, 7), (2048, 26), (4096, 11), (16384, 27), (65536, 10), (262144, 15), (524288, 10),
        (1048576, 14), (2097152, 23), (4194304, 15), (8388608, 13), (16777216, 12),
        (33554432, 14), (67108864, 11), (134217728, 14), (268435456, 22), (536870912, 15)])
      (FTree5.L 0 157 157 159 [(2, 18), (8, 6), (32, 50), (64, 24), (128, 30), (256, 11),
        (512, 5), (1024, 21), (2048, 35), (4096, 15), (16384, 12), (65536, 30), (262144, 18),
        (524288, 14), (1048576, 17), (2097152, 28), (4194304, 18), (8388608, 14), (16777216, 14),
        (33554432, 17), (67108864, 26), (134217728, 18), (268435456, 15), (536870912, 18)]))]

def treesChunk5_60 : List (ℕ × ℕ × ℕ × ℕ × FTree5) := [
  (3, 1, 1, 4,
    FTree5.S 3 39
      (FTree5.L 0 157 157 159 [(2, 18), (8, 6), (32, 50), (64, 24), (128, 30), (256, 11),
        (512, 5), (1024, 21), (2048, 35), (4096, 15), (16384, 12), (65536, 30), (262144, 18),
        (524288, 14), (1048576, 17), (2097152, 28), (4194304, 18), (8388608, 14), (16777216, 14),
        (33554432, 17), (67108864, 26), (134217728, 18), (268435456, 15), (536870912, 18)])
      (FTree5.L 0 137 137 126 [(2, 50), (8, 7), (32, 8), (64, 23), (128, 32), (256, 18), (512, 4),
        (1024, 7), (2048, 26), (4096, 11), (16384, 27), (65536, 10), (262144, 15), (524288, 10),
        (1048576, 14), (2097152, 23), (4194304, 15), (8388608, 13), (16777216, 12),
        (33554432, 14), (67108864, 11), (134217728, 14), (268435456, 22), (536870912, 15)])),
  (3, 1, 1, 5,
    FTree5.L 0 9 9 9 [(2, 3), (32, 3), (64, 2), (128, 2), (256, 1), (1024, 1), (2048, 2),
      (4096, 1), (16384, 1), (65536, 1), (262144, 1), (524288, 1), (1048576, 1), (2097152, 2),
      (4194304, 1), (8388608, 1), (16777216, 1), (33554432, 1), (67108864, 1), (134217728, 1),
      (268435456, 1), (536870912, 1)]),
  (3, 1, 2, 2,
    FTree5.L 0 307 248 248 [(2, 17), (8, 100), (32, 16), (64, 11), (128, 20), (256, 54),
      (512, 63), (1024, 47), (2048, 21), (4096, 29), (16384, 28), (65536, 32), (262144, 42),
      (524288, 39), (1048576, 26), (2097152, 18), (4194304, 24), (8388608, 38), (16777216, 27),
      (33554432, 29), (67108864, 31), (134217728, 31), (268435456, 32), (536870912, 30)]),
  (3, 1, 2, 4,
    FTree5.L 0 307 248 248 [(2, 17), (8, 100), (32, 16), (64, 11), (128, 20), (256, 54),
      (512, 63), (1024, 47), (2048, 21), (4096, 29), (16384, 28), (65536, 32), (262144, 42),
      (524288, 39), (1048576, 26), (2097152, 18), (4194304, 24), (8388608, 38), (16777216, 27),
      (33554432, 29), (67108864, 31), (134217728, 31), (268435456, 32), (536870912, 30)]),
  (3, 1, 2, 5,
    FTree5.S 2 39
      (FTree5.L 0 137 126 137 [(2, 50), (8, 7), (32, 8), (64, 23), (128, 32), (256, 18), (512, 4),
        (1024, 7), (2048, 26), (4096, 11), (16384, 27), (65536, 10), (262144, 15), (524288, 10),
        (1048576, 14), (2097152, 23), (4194304, 15), (8388608, 13), (16777216, 12),
        (33554432, 14), (67108864, 11), (134217728, 14), (268435456, 22), (536870912, 15)])
      (FTree5.L 0 157 159 157 [(2, 18), (8, 6), (32, 50), (64, 24), (128, 30), (256, 11),
        (512, 5), (1024, 21), (2048, 35), (4096, 15), (16384, 12), (65536, 30), (262144, 18),
        (524288, 14), (1048576, 17), (2097152, 28), (4194304, 18), (8388608, 14), (16777216, 14),
        (33554432, 17), (67108864, 26), (134217728, 18), (268435456, 15), (536870912, 18)])),
  (3, 1, 4, 4,
    FTree5.L 0 307 248 248 [(2, 17), (8, 100), (32, 16), (64, 11), (128, 20), (256, 54),
      (512, 63), (1024, 47), (2048, 21), (4096, 29), (16384, 28), (65536, 32), (262144, 42),
      (524288, 39), (1048576, 26), (2097152, 18), (4194304, 24), (8388608, 38), (16777216, 27),
      (33554432, 29), (67108864, 31), (134217728, 31), (268435456, 32), (536870912, 30)])]


def critNum5 (i : ℕ) : ℕ := critList5.getD i 300

def cellNum720 (c : ℕ) : ℕ :=
  if c % 2 = 0 then 2 * critNum5 (c / 2)
  else critNum5 (c / 2) + critNum5 (c / 2 + 1)

def cellBlocks5 (e c bit : ℕ) : Bool :=
  let num := cellNum720 c
  let m := bit / 6 + 1
  let k := bit % 6
  let r := (m * num + 120 * k * e) % 720
  if m = 1 then decide (r < 120 ∨ r ≥ 600) else decide (r < 120 ∨ r > 600)

def maskAux5 (e c : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => maskAux5 e c b + if cellBlocks5 e c b then 2 ^ b else 0

def masksOf5 : ℕ → List ℕ
  | 0 => masks5_0
  | 1 => masks5_1
  | 2 => masks5_2
  | 3 => masks5_3
  | 4 => masks5_4
  | 5 => masks5_5
  | _ => []

def checkMasksAux5 (e c : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => (m == maskAux5 e c 30) && checkMasksAux5 e (c + 1) ms

lemma masks5_0_ok : checkMasksAux5 0 0 masks5_0 = true := by decide
lemma masks5_1_ok : checkMasksAux5 1 0 masks5_1 = true := by decide
lemma masks5_2_ok : checkMasksAux5 2 0 masks5_2 = true := by decide
lemma masks5_3_ok : checkMasksAux5 3 0 masks5_3 = true := by decide
lemma masks5_4_ok : checkMasksAux5 4 0 masks5_4 = true := by decide
lemma masks5_5_ok : checkMasksAux5 5 0 masks5_5 = true := by decide

lemma masksOf5_len (e : ℕ) (he : e < 6) : (masksOf5 e).length = 81 := by
  interval_cases e <;> decide

lemma masksOf5_ok (e : ℕ) (he : e < 6) : checkMasksAux5 e 0 (masksOf5 e) = true := by
  interval_cases e
  · exact masks5_0_ok
  · exact masks5_1_ok
  · exact masks5_2_ok
  · exact masks5_3_ok
  · exact masks5_4_ok
  · exact masks5_5_ok

lemma checkMasksAux5_getD (e : ℕ) :
    ∀ (L : List ℕ) (start idx : ℕ), checkMasksAux5 e start L = true → idx < L.length →
      L.getD idx 0 = maskAux5 e (start + idx) 30
  | [], _, _, _, hlt => by simp at hlt
  | m :: ms, start, 0, hok, _ => by
    simp only [checkMasksAux5, Bool.and_eq_true, beq_iff_eq] at hok
    simpa [List.getD] using hok.1
  | m :: ms, start, idx + 1, hok, hlt => by
    simp only [checkMasksAux5, Bool.and_eq_true] at hok
    have hlt' : idx < ms.length := by simpa using hlt
    have ih := checkMasksAux5_getD e ms (start + 1) idx hok.2 hlt'
    have heq : start + 1 + idx = start + (idx + 1) := by omega
    rw [heq] at ih
    simpa [List.getD] using ih

lemma masksOf5_getD (e c : ℕ) (he : e < 6) (hc : c < 81) :
    (masksOf5 e).getD c 0 = maskAux5 e c 30 := by
  have h := checkMasksAux5_getD e (masksOf5 e) 0 c (masksOf5_ok e he)
    (by rw [masksOf5_len e he]; exact hc)
  simpa using h

lemma maskAux5_lt (e c : ℕ) : ∀ n : ℕ, maskAux5 e c n < 2 ^ n
  | 0 => by simp [maskAux5]
  | n + 1 => by
    have ih := maskAux5_lt e c n
    simp only [maskAux5]
    split_ifs <;> rw [pow_succ] <;> omega

lemma maskAux5_bit (e c : ℕ) :
    ∀ (n b : ℕ), b < n →
      (maskAux5 e c n / 2 ^ b) % 2 = if cellBlocks5 e c b then 1 else 0
  | 0, _, hb => by omega
  | n + 1, b, hb => by
    simp only [maskAux5]
    by_cases hbn : b = n
    · subst hbn
      have hlt : maskAux5 e c b < 2 ^ b := maskAux5_lt e c b
      split_ifs with hcb
      · have hdiv : (maskAux5 e c b + 2 ^ b) / 2 ^ b = 1 := by
          rw [Nat.add_div_right _ (pow_pos (by norm_num) b), Nat.div_eq_of_lt hlt]
        rw [hdiv]
      · rw [add_zero, Nat.div_eq_of_lt hlt]
    · have hblt : b < n := by omega
      have ih := maskAux5_bit e c n b hblt
      by_cases hcb : cellBlocks5 e c n = true
      · rw [ite_eq_left hcb]
        have hpow : 2 ^ n = 2 ^ b * (2 * 2 ^ (n - 1 - b)) := by
          rw [← mul_assoc, ← pow_succ, ← pow_add]
          congr 1; omega
        rw [hpow, Nat.add_mul_div_left _ _ (pow_pos (by norm_num) b),
          Nat.add_mul_mod_self_left]
        exact ih
      · rw [ite_eq_right hcb, add_zero]
        exact ih

def pow2List5 : List ℕ := (List.range 30).map (fun b => 2 ^ b)

def dotMask5 (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (bm, w) :: ws => (if (m / bm) % 2 == 1 then w else 0) + dotMask5 m ws

def sumW5 : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, w) :: ws => w + sumW5 ws

def validW5 : List (ℕ × ℕ) → Bool
  | [] => true
  | (bm, _) :: ws => pow2List5.contains bm && validW5 ws

def checkSlice5 (w : List (ℕ × ℕ)) (bd : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => Nat.ble (dotMask5 m w) bd && checkSlice5 w bd ms

def checkRange5 (e lo hi bd : ℕ) (w : List (ℕ × ℕ)) : Bool :=
  checkSlice5 w bd (((masksOf5 e).drop lo).take (hi + 1 - lo))

def checkTree5 (e0 e1 e2 e3 l0 h0 l1 h1 l2 h2 l3 h3 : ℕ) : FTree5 → Bool
  | FTree5.L b0 b1 b2 b3 w =>
    validW5 w &&
    Nat.blt (b0 + b1 + b2 + b3) (sumW5 w) &&
    checkRange5 e0 l0 h0 b0 w && checkRange5 e1 l1 h1 b1 w &&
    checkRange5 e2 l2 h2 b2 w && checkRange5 e3 l3 h3 b3 w
  | FTree5.S 0 mid lo hi =>
    checkTree5 e0 e1 e2 e3 l0 mid l1 h1 l2 h2 l3 h3 lo &&
    checkTree5 e0 e1 e2 e3 (mid + 1) h0 l1 h1 l2 h2 l3 h3 hi
  | FTree5.S 1 mid lo hi =>
    checkTree5 e0 e1 e2 e3 l0 h0 l1 mid l2 h2 l3 h3 lo &&
    checkTree5 e0 e1 e2 e3 l0 h0 (mid + 1) h1 l2 h2 l3 h3 hi
  | FTree5.S 2 mid lo hi =>
    checkTree5 e0 e1 e2 e3 l0 h0 l1 h1 l2 mid l3 h3 lo &&
    checkTree5 e0 e1 e2 e3 l0 h0 l1 h1 (mid + 1) h2 l3 h3 hi
  | FTree5.S 3 mid lo hi =>
    checkTree5 e0 e1 e2 e3 l0 h0 l1 h1 l2 h2 l3 mid lo &&
    checkTree5 e0 e1 e2 e3 l0 h0 l1 h1 l2 h2 (mid + 1) h3 hi
  | FTree5.S _ _ _ _ => false

lemma treesChunk5_0_ok : treesChunk5_0.all (fun x =>
    checkTree5 x.1 x.2.1 x.2.2.1 x.2.2.2.1 80 80 0 80 0 80 0 80 x.2.2.2.2) = true := by decide
lemma treesChunk5_15_ok : treesChunk5_15.all (fun x =>
    checkTree5 x.1 x.2.1 x.2.2.1 x.2.2.2.1 80 80 0 80 0 80 0 80 x.2.2.2.2) = true := by decide
lemma treesChunk5_30_ok : treesChunk5_30.all (fun x =>
    checkTree5 x.1 x.2.1 x.2.2.1 x.2.2.2.1 80 80 0 80 0 80 0 80 x.2.2.2.2) = true := by decide
lemma treesChunk5_45_ok : treesChunk5_45.all (fun x =>
    checkTree5 x.1 x.2.1 x.2.2.1 x.2.2.2.1 80 80 0 80 0 80 0 80 x.2.2.2.2) = true := by decide
lemma treesChunk5_60_ok : treesChunk5_60.all (fun x =>
    checkTree5 x.1 x.2.1 x.2.2.1 x.2.2.2.1 80 80 0 80 0 80 0 80 x.2.2.2.2) = true := by decide

def allTrees5 : List (ℕ × ℕ × ℕ × ℕ × FTree5) :=
  treesChunk5_0 ++ treesChunk5_15 ++ treesChunk5_30 ++ treesChunk5_45 ++ treesChunk5_60

lemma allTrees5_ok : allTrees5.all (fun x =>
    checkTree5 x.1 x.2.1 x.2.2.1 x.2.2.2.1 80 80 0 80 0 80 0 80 x.2.2.2.2) = true := by
  simp only [allTrees5, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨treesChunk5_0_ok, treesChunk5_15_ok⟩, treesChunk5_30_ok⟩, treesChunk5_45_ok⟩,
    treesChunk5_60_ok⟩

lemma checkSlice5_sound (w : List (ℕ × ℕ)) (bd : ℕ) :
    ∀ (L : List ℕ), checkSlice5 w bd L = true → ∀ m ∈ L, dotMask5 m w ≤ bd
  | [], _, _, hm => by simp at hm
  | a :: as, hok, m, hm => by
    simp only [checkSlice5, Bool.and_eq_true, Nat.ble_eq] at hok
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact hok.1
    · exact checkSlice5_sound w bd as hok.2 m hm'

lemma getD_mem_take_drop (L : List ℕ) (lo hi c : ℕ)
    (hlo : lo ≤ c) (hhi : c ≤ hi) (hclt : c < L.length) :
    L.getD c 0 ∈ (L.drop lo).take (hi + 1 - lo) := by
  have hget : L.getD c 0 = L[c]'hclt := by
    simp [List.getD, List.getElem?_eq_getElem hclt]
  rw [hget]
  have h1 : c - lo < ((L.drop lo).take (hi + 1 - lo)).length := by
    simp [List.length_take, List.length_drop]; omega
  have h2 : ((L.drop lo).take (hi + 1 - lo))[c - lo]'h1 = L[c]'hclt := by
    simp [List.getElem_take, List.getElem_drop, show lo + (c - lo) = c by omega]
  rw [← h2]
  exact List.getElem_mem h1

lemma checkRange5_sound (e lo hi bd c : ℕ) (w : List (ℕ × ℕ)) (he : e < 6)
    (hok : checkRange5 e lo hi bd w = true) (hlo : lo ≤ c) (hhi : c ≤ hi) (hc : c < 81) :
    dotMask5 (maskAux5 e c 30) w ≤ bd := by
  rw [← masksOf5_getD e c he hc]
  have hmem := getD_mem_take_drop (masksOf5 e) lo hi c hlo hhi (by rw [masksOf5_len e he]; exact hc)
  exact checkSlice5_sound w bd _ hok _ hmem

lemma sumW5_le_four_dot (m0 m1 m2 m3 : ℕ)
    (hcov : ∀ b < 30, (m0 / 2 ^ b) % 2 = 1 ∨ (m1 / 2 ^ b) % 2 = 1 ∨
      (m2 / 2 ^ b) % 2 = 1 ∨ (m3 / 2 ^ b) % 2 = 1) :
    ∀ w : List (ℕ × ℕ), validW5 w = true →
      sumW5 w ≤ dotMask5 m0 w + dotMask5 m1 w + dotMask5 m2 w + dotMask5 m3 w
  | [], _ => by simp [sumW5, dotMask5]
  | (bm, wt) :: ws, hv => by
    simp only [validW5, Bool.and_eq_true] at hv
    have hmem : bm ∈ pow2List5 := List.contains_iff_mem.mp hv.1
    simp only [pow2List5, List.mem_map, List.mem_range] at hmem
    obtain ⟨b, hb, rfl⟩ := hmem
    have ih := sumW5_le_four_dot m0 m1 m2 m3 hcov ws hv.2
    simp only [sumW5, dotMask5]
    rcases hcov b hb with h | h | h | h <;> simp [h] <;> omega

lemma checkTree5_sound (e0 e1 e2 e3 : ℕ) (he0 : e0 < 6) (he1 : e1 < 6) (he2 : e2 < 6)
    (he3 : e3 < 6) (c0 c1 c2 c3 : ℕ) (hc0 : c0 < 81) (hc1 : c1 < 81) (hc2 : c2 < 81)
    (hc3 : c3 < 81)
    (hcov : ∀ b < 30, cellBlocks5 e0 c0 b = true ∨ cellBlocks5 e1 c1 b = true ∨
      cellBlocks5 e2 c2 b = true ∨ cellBlocks5 e3 c3 b = true) :
    ∀ (t : FTree5) (l0 h0 l1 h1 l2 h2 l3 h3 : ℕ),
      checkTree5 e0 e1 e2 e3 l0 h0 l1 h1 l2 h2 l3 h3 t = true →
      l0 ≤ c0 → c0 ≤ h0 → l1 ≤ c1 → c1 ≤ h1 → l2 ≤ c2 → c2 ≤ h2 → l3 ≤ c3 → c3 ≤ h3 → False
  | FTree5.L b0 b1 b2 b3 w, l0, h0, l1, h1, l2, h2, l3, h3, hok,
      hl0, hh0, hl1, hh1, hl2, hh2, hl3, hh3 => by
    simp only [checkTree5, Bool.and_eq_true, Nat.blt_eq] at hok
    obtain ⟨⟨⟨⟨⟨hvw, hlt⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩ := hok
    have hd0 := checkRange5_sound e0 l0 h0 b0 c0 w he0 hr0 hl0 hh0 hc0
    have hd1 := checkRange5_sound e1 l1 h1 b1 c1 w he1 hr1 hl1 hh1 hc1
    have hd2 := checkRange5_sound e2 l2 h2 b2 c2 w he2 hr2 hl2 hh2 hc2
    have hd3 := checkRange5_sound e3 l3 h3 b3 c3 w he3 hr3 hl3 hh3 hc3
    have hcov' : ∀ b < 30, (maskAux5 e0 c0 30 / 2 ^ b) % 2 = 1 ∨
        (maskAux5 e1 c1 30 / 2 ^ b) % 2 = 1 ∨ (maskAux5 e2 c2 30 / 2 ^ b) % 2 = 1 ∨
        (maskAux5 e3 c3 30 / 2 ^ b) % 2 = 1 := by
      intro b hb
      rw [maskAux5_bit e0 c0 30 b hb, maskAux5_bit e1 c1 30 b hb,
        maskAux5_bit e2 c2 30 b hb, maskAux5_bit e3 c3 30 b hb]
      rcases hcov b hb with h | h | h | h <;> simp [h]
    have hsum := sumW5_le_four_dot _ _ _ _ hcov' w hvw
    omega
  | FTree5.S idx mid lo hi, l0, h0, l1, h1, l2, h2, l3, h3, hok,
      hl0, hh0, hl1, hh1, hl2, hh2, hl3, hh3 => by
    match idx with
    | 0 =>
      simp only [checkTree5, Bool.and_eq_true] at hok
      by_cases h : c0 ≤ mid
      · exact checkTree5_sound e0 e1 e2 e3 he0 he1 he2 he3 c0 c1 c2 c3 hc0 hc1 hc2 hc3 hcov
          lo l0 mid l1 h1 l2 h2 l3 h3 hok.1 hl0 h hl1 hh1 hl2 hh2 hl3 hh3
      · exact checkTree5_sound e0 e1 e2 e3 he0 he1 he2 he3 c0 c1 c2 c3 hc0 hc1 hc2 hc3 hcov
          hi (mid + 1) h0 l1 h1 l2 h2 l3 h3 hok.2 (by omega) hh0 hl1 hh1 hl2 hh2 hl3 hh3
    | 1 =>
      simp only [checkTree5, Bool.and_eq_true] at hok
      by_cases h : c1 ≤ mid
      · exact checkTree5_sound e0 e1 e2 e3 he0 he1 he2 he3 c0 c1 c2 c3 hc0 hc1 hc2 hc3 hcov
          lo l0 h0 l1 mid l2 h2 l3 h3 hok.1 hl0 hh0 hl1 h hl2 hh2 hl3 hh3
      · exact checkTree5_sound e0 e1 e2 e3 he0 he1 he2 he3 c0 c1 c2 c3 hc0 hc1 hc2 hc3 hcov
          hi l0 h0 (mid + 1) h1 l2 h2 l3 h3 hok.2 hl0 hh0 (by omega) hh1 hl2 hh2 hl3 hh3
    | 2 =>
      simp only [checkTree5, Bool.and_eq_true] at hok
      by_cases h : c2 ≤ mid
      · exact checkTree5_sound e0 e1 e2 e3 he0 he1 he2 he3 c0 c1 c2 c3 hc0 hc1 hc2 hc3 hcov
          lo l0 h0 l1 h1 l2 mid l3 h3 hok.1 hl0 hh0 hl1 hh1 hl2 h hl3 hh3
      · exact checkTree5_sound e0 e1 e2 e3 he0 he1 he2 he3 c0 c1 c2 c3 hc0 hc1 hc2 hc3 hcov
          hi l0 h0 l1 h1 (mid + 1) h2 l3 h3 hok.2 hl0 hh0 hl1 hh1 (by omega) hh2 hl3 hh3
    | 3 =>
      simp only [checkTree5, Bool.and_eq_true] at hok
      by_cases h : c3 ≤ mid
      · exact checkTree5_sound e0 e1 e2 e3 he0 he1 he2 he3 c0 c1 c2 c3 hc0 hc1 hc2 hc3 hcov
          lo l0 h0 l1 h1 l2 h2 l3 mid hok.1 hl0 hh0 hl1 hh1 hl2 hh2 hl3 h
      · exact checkTree5_sound e0 e1 e2 e3 he0 he1 he2 he3 c0 c1 c2 c3 hc0 hc1 hc2 hc3 hcov
          hi l0 h0 l1 h1 l2 h2 (mid + 1) h3 hok.2 hl0 hh0 hl1 hh1 hl2 hh2 (by omega) hh3
    | _ + 4 => simp [checkTree5] at hok

def hasKey5 (e0 e1 e2 e3 : ℕ) : Bool :=
  allTrees5.any (fun x => x.1 == e0 && x.2.1 == e1 && x.2.2.1 == e2 && x.2.2.2.1 == e3)

def validPattern5 (e0 e1 e2 e3 : ℕ) : Bool :=
  let c03 := (if e0 == 0 || e0 == 3 then 1 else 0) + (if e1 == 0 || e1 == 3 then 1 else 0) +
             (if e2 == 0 || e2 == 3 then 1 else 0) + (if e3 == 0 || e3 == 3 then 1 else 0)
  let cev := (if e0 % 2 == 0 then 1 else 0) + (if e1 % 2 == 0 then 1 else 0) +
             (if e2 % 2 == 0 then 1 else 0) + (if e3 % 2 == 0 then 1 else 0)
  Nat.ble c03 1 && Nat.ble cev 2

def sort3Nat (a b c : ℕ) : ℕ × ℕ × ℕ :=
  if a ≤ b then
    if b ≤ c then (a, b, c)
    else if a ≤ c then (a, c, b)
    else (c, a, b)
  else
    if a ≤ c then (b, a, c)
    else if b ≤ c then (b, c, a)
    else (c, b, a)

lemma all_valid_covered5 :
    (List.range 6).all (fun e0 => (List.range 6).all (fun e1 =>
      (List.range 6).all (fun e2 => (List.range 6).all (fun e3 =>
        if validPattern5 e0 e1 e2 e3 then
          let s := sort3Nat e1 e2 e3
          let sn := sort3Nat ((6 - e1) % 6) ((6 - e2) % 6) ((6 - e3) % 6)
          hasKey5 e0 s.1 s.2.1 s.2.2 || hasKey5 ((6 - e0) % 6) sn.1 sn.2.1 sn.2.2
        else true)))) = true := by decide

lemma cellBlocks5_neg_e (e c bit : ℕ) (he : e < 6) :
    cellBlocks5 ((6 - e) % 6) c bit =
    cellBlocks5 e c (6 * (bit / 6) + (6 - bit % 6) % 6) := by
  unfold cellBlocks5
  dsimp only
  set m := bit / 6 + 1
  set k := bit % 6
  set k' := (6 - k) % 6
  set e' := (6 - e) % 6
  have hdiv : (6 * (bit / 6) + k') / 6 = bit / 6 := by
    have hk' : k' < 6 := Nat.mod_lt _ (by norm_num)
    omega
  have hmod : (6 * (bit / 6) + k') % 6 = k' := by
    have hk' : k' < 6 := Nat.mod_lt _ (by norm_num)
    omega
  rw [hdiv, hmod]
  have hke : (k * e') % 6 = (k' * e) % 6 := by
    have hk : k < 6 := Nat.mod_lt _ (by norm_num)
    dsimp [k', e']
    interval_cases k <;> interval_cases e <;> decide
  have hr : (m * cellNum720 c + 120 * k * e') % 720 =
      (m * cellNum720 c + 120 * k' * e) % 720 := by
    have h120 : (120 * k * e') % 720 = (120 * k' * e) % 720 := by
      have ha : 120 * k * e' = 120 * (k * e') := by ring
      have hb : 120 * k' * e = 120 * (k' * e) := by ring
      rw [ha, hb, show (720 : ℕ) = 120 * 6 by norm_num,
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hke]
    rw [Nat.add_mod, h120, ← Nat.add_mod]
  change (if m = 1 then decide ((m * cellNum720 c + 120 * k * e') % 720 < 120 ∨
      (m * cellNum720 c + 120 * k * e') % 720 ≥ 600)
    else decide ((m * cellNum720 c + 120 * k * e') % 720 < 120 ∨
      (m * cellNum720 c + 120 * k * e') % 720 > 600)) =
    if m = 1 then decide ((m * cellNum720 c + 120 * k' * e) % 720 < 120 ∨
      (m * cellNum720 c + 120 * k' * e) % 720 ≥ 600)
    else decide ((m * cellNum720 c + 120 * k' * e) % 720 < 120 ∨
      (m * cellNum720 c + 120 * k' * e) % 720 > 600)
  rw [hr]

lemma no_cover_cells5 (e0 e1 e2 e3 c1 c2 c3 : ℕ)
    (he0 : e0 < 6) (he1 : e1 < 6) (he2 : e2 < 6) (he3 : e3 < 6)
    (hval : validPattern5 e0 e1 e2 e3 = true)
    (hc1 : c1 < 81) (hc2 : c2 < 81) (hc3 : c3 < 81)
    (hcov : ∀ b < 30, cellBlocks5 e0 80 b = true ∨ cellBlocks5 e1 c1 b = true ∨
      cellBlocks5 e2 c2 b = true ∨ cellBlocks5 e3 c3 b = true) : False := by
  have hall := all_valid_covered5
  simp only [List.all_eq_true, List.mem_range] at hall
  have hcur := hall e0 he0 e1 he1 e2 he2 e3 he3
  rw [ite_eq_left hval, Bool.or_eq_true] at hcur
  have hrun : ∀ (f0 f1 f2 f3 d1 d2 d3 : ℕ), f0 < 6 → f1 < 6 → f2 < 6 → f3 < 6 →
      d1 < 81 → d2 < 81 → d3 < 81 → hasKey5 f0 f1 f2 f3 = true →
      (∀ b < 30, cellBlocks5 f0 80 b = true ∨ cellBlocks5 f1 d1 b = true ∨
        cellBlocks5 f2 d2 b = true ∨ cellBlocks5 f3 d3 b = true) → False := by
    intro f0 f1 f2 f3 d1 d2 d3 hf0 hf1 hf2 hf3 hd1 hd2 hd3 hkey hcv
    simp only [hasKey5, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hkey
    obtain ⟨x, hxmem, ⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩⟩ := hkey
    have hok := (List.all_eq_true.mp allTrees5_ok) x hxmem
    rw [hx0, hx1, hx2, hx3] at hok
    exact checkTree5_sound f0 f1 f2 f3 hf0 hf1 hf2 hf3 80 d1 d2 d3
      (by omega) hd1 hd2 hd3 hcv x.2.2.2.2 80 80 0 80 0 80 0 80 hok
      le_rfl le_rfl (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
      (Nat.zero_le _) (by omega)
  have hperm : ∀ (f0 a1 a2 a3 d1 d2 d3 : ℕ), f0 < 6 → a1 < 6 → a2 < 6 → a3 < 6 →
      d1 < 81 → d2 < 81 → d3 < 81 →
      hasKey5 f0 (sort3Nat a1 a2 a3).1 (sort3Nat a1 a2 a3).2.1 (sort3Nat a1 a2 a3).2.2 = true →
      (∀ b < 30, cellBlocks5 f0 80 b = true ∨ cellBlocks5 a1 d1 b = true ∨
        cellBlocks5 a2 d2 b = true ∨ cellBlocks5 a3 d3 b = true) → False := by
    intro f0 a1 a2 a3 d1 d2 d3 hf0 ha1 ha2 ha3 hd1 hd2 hd3 hkey hcv
    unfold sort3Nat at hkey
    split_ifs at hkey <;> dsimp only at hkey
    · exact hrun f0 a1 a2 a3 d1 d2 d3 hf0 ha1 ha2 ha3 hd1 hd2 hd3 hkey hcv
    · exact hrun f0 a1 a3 a2 d1 d3 d2 hf0 ha1 ha3 ha2 hd1 hd3 hd2 hkey
        (fun b hb => by
          rcases hcv b hb with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h)))
    · exact hrun f0 a3 a1 a2 d3 d1 d2 hf0 ha3 ha1 ha2 hd3 hd1 hd2 hkey
        (fun b hb => by
          rcases hcv b hb with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl h))
    · exact hrun f0 a2 a1 a3 d2 d1 d3 hf0 ha2 ha1 ha3 hd2 hd1 hd3 hkey
        (fun b hb => by
          rcases hcv b hb with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h)))
    · exact hrun f0 a2 a3 a1 d2 d3 d1 hf0 ha2 ha3 ha1 hd2 hd3 hd1 hkey
        (fun b hb => by
          rcases hcv b hb with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h)))
    · exact hrun f0 a3 a2 a1 d3 d2 d1 hf0 ha3 ha2 ha1 hd3 hd2 hd1 hkey
        (fun b hb => by
          rcases hcv b hb with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inl h))
  rcases hcur with hpos_k | hneg_k
  · exact hperm e0 e1 e2 e3 c1 c2 c3 he0 he1 he2 he3 hc1 hc2 hc3 hpos_k hcov
  · apply hperm ((6 - e0) % 6) ((6 - e1) % 6) ((6 - e2) % 6) ((6 - e3) % 6) c1 c2 c3
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) hc1 hc2 hc3 hneg_k
    intro b hb
    rw [cellBlocks5_neg_e e0 80 b he0, cellBlocks5_neg_e e1 c1 b he1,
      cellBlocks5_neg_e e2 c2 b he2, cellBlocks5_neg_e e3 c3 b he3]
    have hb' : 6 * (b / 6) + (6 - b % 6) % 6 < 30 := by omega
    exact hcov _ hb'

lemma crit_step_ok :
    (List.range 40).all (fun i =>
      Nat.blt (critNum5 i) (critNum5 (i + 1)) &&
      (List.range 5).all (fun m0 =>
        let m := m0 + 1
        let q := (m * critNum5 i) / 60
        Nat.ble (60 * q) (m * critNum5 i) &&
        Nat.ble (m * critNum5 (i + 1)) (60 * (q + 1)))) = true := by decide

def cellMatches5 (x : ℝ) (c : ℕ) : Prop :=
  if c % 2 = 0 then 360 * x = (critNum5 (c / 2) : ℝ)
  else (critNum5 (c / 2) : ℝ) < 360 * x ∧ 360 * x < (critNum5 (c / 2 + 1) : ℝ)

lemma exists_cell5_aux (x : ℝ) (hlo : (critNum5 0 : ℝ) ≤ 360 * x) :
    ∀ k : ℕ, k ≤ 40 → 360 * x ≤ (critNum5 k : ℝ) → ∃ c < 2 * k + 1, cellMatches5 x c
  | 0, _, hle => by
    refine ⟨0, by norm_num, ?_⟩
    simp only [cellMatches5, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
    linarith
  | k + 1, hk, hle => by
    by_cases hprev : 360 * x ≤ (critNum5 k : ℝ)
    · obtain ⟨c, hclt, hcm⟩ := exists_cell5_aux x hlo k (by omega) hprev
      exact ⟨c, by omega, hcm⟩
    · push Not at hprev
      by_cases heq : 360 * x = (critNum5 (k + 1) : ℝ)
      · refine ⟨2 * (k + 1), by omega, ?_⟩
        simp only [cellMatches5]
        rw [ite_eq_left (by omega : 2 * (k + 1) % 2 = 0)]
        have : 2 * (k + 1) / 2 = k + 1 := by omega
        rw [this]; exact heq
      · refine ⟨2 * k + 1, by omega, ?_⟩
        simp only [cellMatches5]
        rw [ite_eq_right (by omega : ¬ (2 * k + 1) % 2 = 0)]
        have : (2 * k + 1) / 2 = k := by omega
        rw [this]
        exact ⟨hprev, lt_of_le_of_ne hle heq⟩

lemma exists_cell5 (x : ℝ) (hlo : (1 / 6 : ℝ) ≤ x) (hhi : x ≤ 5 / 6) :
    ∃ c < 81, cellMatches5 x c := by
  have h0 : (critNum5 0 : ℝ) = 60 := by norm_num [critNum5, critList5]
  have h40 : (critNum5 40 : ℝ) = 300 := by norm_num [critNum5, critList5]
  exact exists_cell5_aux x (by linarith) 40 le_rfl (by linarith)

lemma cellMatches5_56 : cellMatches5 (5 / 6 : ℝ) 80 := by
  simp only [cellMatches5, show (80 : ℕ) % 2 = 0 by norm_num, ↓reduceIte,
    show (80 : ℕ) / 2 = 40 by norm_num]
  have h40 : (critNum5 40 : ℝ) = 300 := by norm_num [critNum5, critList5]
  linarith

lemma fract_nat_div (a N : ℕ) (hN : 0 < N) :
    Int.fract ((a : ℝ) / (N : ℝ)) = ((a % N : ℕ) : ℝ) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiv : (a : ℝ) = (N : ℝ) * ((a / N : ℕ) : ℝ) + ((a % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod a N).symm
  have hsplit : (a : ℝ) / (N : ℝ) = ((a % N : ℕ) : ℝ) / (N : ℝ) + ((a / N : ℕ) : ℤ) := by
    rw [hdiv, add_div, mul_div_cancel_left₀ _ hN0, Int.cast_natCast, add_comm]
  rw [hsplit, Int.fract_add_intCast]
  apply Int.fract_eq_self.mpr
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hNpos]
  exact_mod_cast Nat.mod_lt a hN

lemma cellBlocks5_of_real (e c bit : ℕ) (x : ℝ) (hc : c < 81) (hbit : bit < 30)
    (hm : cellMatches5 x c)
    (hblk : let m := bit / 6 + 1; let k := bit % 6
      if m = 1 then
        Int.fract (x + (k : ℝ) * (e : ℝ) / 6) < 1 / 6 ∨
        5 / 6 ≤ Int.fract (x + (k : ℝ) * (e : ℝ) / 6)
      else
        distNearestInt ((m : ℝ) * x + (k : ℝ) * (e : ℝ) / 6) < 1 / 6) :
    cellBlocks5 e c bit = true := by
  set m := bit / 6 + 1
  set k := bit % 6
  have hm_ge : 1 ≤ m := by omega
  have hm_le : m ≤ 5 := by omega
  unfold cellBlocks5
  dsimp only [cellNum720]
  by_cases hev : c % 2 = 0
  · rw [ite_eq_left hev]
    simp only [cellMatches5, ite_eq_left hev] at hm
    set a := critNum5 (c / 2)
    have hval : (m : ℝ) * x + (k : ℝ) * (e : ℝ) / 6 =
        (((m * (2 * a) + 120 * k * e : ℕ) : ℝ)) / (720 : ℕ) := by
      push_cast; rw [← hm]; ring
    have hfr := fract_nat_div (m * (2 * a) + 120 * k * e) 720 (by norm_num)
    rw [← hval] at hfr
    set r := (m * (2 * a) + 120 * k * e) % 720
    change (if m = 1 then decide (r < 120 ∨ r ≥ 600) else decide (r < 120 ∨ r > 600)) = true
    by_cases hm1 : m = 1
    · rw [ite_eq_left hm1]
      simp only [hm1, ↓reduceIte] at hblk
      rw [hm1, Nat.cast_one, one_mul] at hfr
      rw [hfr] at hblk
      rw [decide_eq_true_eq]
      rcases hblk with h1 | h2
      · left; have : (r : ℝ) < 120 := by linarith
        exact_mod_cast this
      · right; have : (600 : ℝ) ≤ (r : ℝ) := by linarith
        exact_mod_cast this
    · rw [ite_eq_right hm1]
      simp only [hm1, ↓reduceIte] at hblk
      rw [distNearestInt_eq_min_fract, hfr, min_lt_iff] at hblk
      rw [decide_eq_true_eq]
      rcases hblk with h1 | h2
      · left; have : (r : ℝ) < 120 := by linarith
        exact_mod_cast this
      · right; have : (600 : ℝ) < (r : ℝ) := by linarith
        exact_mod_cast this
  · rw [ite_eq_right hev]
    simp only [cellMatches5, ite_eq_right hev] at hm
    set i := c / 2
    have hi40 : i < 40 := by omega
    set a := critNum5 i
    set b := critNum5 (i + 1)
    have hst := crit_step_ok
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hst
    have hstep := (hst i hi40).2 (m - 1) (by omega)
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq] at hstep
    set q := (m * a) / 60
    have hqa : 60 * q ≤ m * a := hstep.1
    have hqb : m * b ≤ 60 * (q + 1) := hstep.2
    have hqa' : (60 * q : ℝ) ≤ (m : ℝ) * (a : ℝ) := by exact_mod_cast hqa
    have hqb' : (m : ℝ) * (b : ℝ) ≤ (60 * (q + 1) : ℝ) := by exact_mod_cast hqb
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h6lo : (q : ℝ) < 6 * ((m : ℝ) * x) := by nlinarith [hm.1]
    have h6hi : 6 * ((m : ℝ) * x) < (q : ℝ) + 1 := by nlinarith [hm.2]
    set Q := (q + k * e) / 6
    set s := (q + k * e) % 6
    have hQeq : 6 * Q + s = q + k * e := Nat.div_add_mod (q + k * e) 6
    have hs6 : s < 6 := Nat.mod_lt _ (by norm_num)
    have hlo_f : (Q : ℝ) + (s : ℝ) / 6 < (m : ℝ) * x + (k : ℝ) * (e : ℝ) / 6 := by
      have hQ' : 6 * (Q : ℝ) + (s : ℝ) = (q : ℝ) + (k : ℝ) * (e : ℝ) := by exact_mod_cast hQeq
      linarith
    have hhi_f : (m : ℝ) * x + (k : ℝ) * (e : ℝ) / 6 < (Q : ℝ) + ((s : ℝ) + 1) / 6 := by
      have hQ' : 6 * (Q : ℝ) + (s : ℝ) = (q : ℝ) + (k : ℝ) * (e : ℝ) := by exact_mod_cast hQeq
      linarith
    have hfr_eq : Int.fract ((m : ℝ) * x + (k : ℝ) * (e : ℝ) / 6) =
        (m : ℝ) * x + (k : ℝ) * (e : ℝ) / 6 - (Q : ℝ) := by
      have hfl : ⌊(m : ℝ) * x + (k : ℝ) * (e : ℝ) / 6⌋ = (Q : ℤ) := by
        rw [Int.floor_eq_iff]
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        have hs5 : (s : ℝ) + 1 ≤ 6 := by exact_mod_cast hs6
        constructor <;> (push_cast; linarith)
      rw [Int.fract, hfl, Int.cast_natCast]
    have hfr_lo : (s : ℝ) / 6 < Int.fract ((m : ℝ) * x + (k : ℝ) * (e : ℝ) / 6) := by linarith
    have hfr_hi : Int.fract ((m : ℝ) * x + (k : ℝ) * (e : ℝ) / 6) < ((s : ℝ) + 1) / 6 := by
      linarith
    have hab_lt : a < b := (hst i hi40).1
    have hd_lo : 120 * q < m * (a + b) := by nlinarith
    have hd_hi : m * (a + b) < 120 * (q + 1) := by nlinarith
    set d := m * (a + b) - 120 * q
    have hd0 : 0 < d := by omega
    have hd120 : d < 120 := by omega
    have hnum_eq : m * (a + b) + 120 * k * e = 720 * Q + (120 * s + d) := by
      have h1 : m * (a + b) = 120 * q + d := by omega
      have h2 : 120 * k * e = 120 * (k * e) := by ring
      omega
    have hr_eq : (m * (a + b) + 120 * k * e) % 720 = 120 * s + d := by
      rw [hnum_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    set r := (m * (a + b) + 120 * k * e) % 720
    change (if m = 1 then decide (r < 120 ∨ r ≥ 600) else decide (r < 120 ∨ r > 600)) = true
    have hs_case : s = 0 ∨ s = 5 := by
      by_cases hm1 : m = 1
      · simp only [hm1, ↓reduceIte] at hblk
        rw [hm1, Nat.cast_one, one_mul] at hfr_lo hfr_hi
        rcases hblk with h1 | h2
        · have : (s : ℝ) < 1 := by linarith
          have : s < 1 := by exact_mod_cast this
          left; omega
        · have : (4 : ℝ) < (s : ℝ) := by linarith
          have : 4 < s := by exact_mod_cast this
          right; omega
      · simp only [hm1, ↓reduceIte] at hblk
        rw [distNearestInt_eq_min_fract, min_lt_iff] at hblk
        rcases hblk with h1 | h2
        · have : (s : ℝ) < 1 := by linarith
          have : s < 1 := by exact_mod_cast this
          left; omega
        · have : (4 : ℝ) < (s : ℝ) := by linarith
          have : 4 < s := by exact_mod_cast this
          right; omega
    split_ifs <;> rw [decide_eq_true_eq] <;> rcases hs_case with hs0 | hs5 <;> omega

lemma lonely_5_extremal (h4 : LonelyFor 4) {v : Fin 5 → ℕ}
    (hinj : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (i0 : Fin 5) (h6 : 6 ∣ v i0)
    (h3cnt : ((Finset.univ.erase i0).filter (fun i => 3 ∣ v i)).card ≤ 1)
    (h2cnt : ((Finset.univ.erase i0).filter (fun i => 2 ∣ v i)).card ≤ 2) :
    ∃ t : ℝ, ∀ i : Fin 5, 1 / ((5 : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
  by_contra hno
  push Not at hno
  have hfive : (1 / ((5 : ℝ) + 1)) = (1 / 6 : ℝ) := by norm_num
  simp only [hfive] at hno
  let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩
    ⋂ (i : Fin 5) (_ : i ≠ i0), { t : ℝ | (1 / 6 : ℝ) ≤ distNearestInt (t * (v i : ℝ)) }
  have hS_closed : IsClosed (⋂ (i : Fin 5) (_ : i ≠ i0),
      { t : ℝ | (1 / 6 : ℝ) ≤ distNearestInt (t * (v i : ℝ)) }) := by
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    exact isClosed_Ici.preimage
      (distNearestInt_continuous.comp (continuous_id.mul continuous_const))
  have hS_compact : IsCompact S := isCompact_Icc.inter_right hS_closed
  have hpos_pt : ∃ t1 ∈ S, 0 < distNearestInt (t1 * (v i0 : ℝ)) := by
    let w : Fin 4 → ℕ := fun k => v (i0.succAbove k)
    have hwinj : Function.Injective w := hinj.comp Fin.succAbove_right_injective
    have hwpos : ∀ k, 0 < w k := fun k => hpos _
    obtain ⟨t0, ht0⟩ := h4 w hwinj hwpos
    have ht0_all : ∀ i ≠ i0, (1 / 5 : ℝ) ≤ distNearestInt (t0 * (v i : ℝ)) := by
      intro i hi
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      have := ht0 k; norm_num at this; exact this
    let M : ℕ := (Finset.univ.image w).max' (Finset.univ_nonempty.image w)
    have hM_le : ∀ i ≠ i0, v i ≤ M := by
      intro i hi
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem w (Finset.mem_univ k))
    have hM_pos : 0 < M := by
      have hm := Finset.max'_mem (Finset.univ.image w) (Finset.univ_nonempty.image w)
      rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
      dsimp [M]; rw [← hk]; exact hwpos k
    have hShiftS : ∀ t : ℝ, (∀ i ≠ i0, (1 / 6 : ℝ) ≤ distNearestInt (t * (v i : ℝ))) →
        0 < distNearestInt (t * (v i0 : ℝ)) →
        ∃ t1 ∈ S, 0 < distNearestInt (t1 * (v i0 : ℝ)) := by
      intro t ht htp
      refine ⟨Int.fract t, ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩, ?_⟩, ?_⟩
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro i hi
        have heq : Int.fract t * (v i : ℝ) = t * (v i : ℝ) - ((⌊t⌋ * (v i : ℤ) : ℤ) : ℝ) := by
          rw [Int.fract]; push_cast; ring
        rw [heq, distNearestInt_sub_int]
        exact ht i hi
      · have heq : Int.fract t * (v i0 : ℝ) =
            t * (v i0 : ℝ) - ((⌊t⌋ * (v i0 : ℤ) : ℤ) : ℝ) := by
          rw [Int.fract]; push_cast; ring
        rw [heq, distNearestInt_sub_int]; exact htp
    by_cases hp0 : 0 < distNearestInt (t0 * (v i0 : ℝ))
    · exact hShiftS t0 (fun i hi => le_trans (by norm_num) (ht0_all i hi)) hp0
    · have hz0 : distNearestInt (t0 * (v i0 : ℝ)) = 0 :=
        le_antisymm (not_lt.mp hp0) (distNearestInt_nonneg _)
      set δ : ℝ := min (1 / (30 * (M : ℝ))) (1 / (4 * (v i0 : ℝ)))
      have hM0 : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      have hv0 : (0 : ℝ) < (v i0 : ℝ) := Nat.cast_pos.mpr (hpos i0)
      have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
      apply hShiftS (t0 + δ)
      · intro i hi
        have hsub := distNearestInt_sub_le (t0 * (v i : ℝ)) ((t0 + δ) * (v i : ℝ))
        have habs : |t0 * (v i : ℝ) - (t0 + δ) * (v i : ℝ)| ≤ 1 / 30 := by
          have hf : t0 * (v i : ℝ) - (t0 + δ) * (v i : ℝ) = -(δ * (v i : ℝ)) := by ring
          rw [hf, abs_neg, abs_of_nonneg (by positivity)]
          have h1 : δ ≤ 1 / (30 * (M : ℝ)) := min_le_left _ _
          have h2 : (v i : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (hM_le i hi)
          have h3 : δ * (v i : ℝ) ≤ (1 / (30 * (M : ℝ))) * (M : ℝ) :=
            mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
          have h4' : (1 / (30 * (M : ℝ))) * (M : ℝ) = 1 / 30 := by
            field_simp [ne_of_gt hM0]
          linarith
        linarith [ht0_all i hi]
      · set r0 : ℤ := round (t0 * (v i0 : ℝ))
        have hint : t0 * (v i0 : ℝ) = (r0 : ℝ) := by
          unfold distNearestInt at hz0
          exact sub_eq_zero.mp (abs_eq_zero.mp hz0)
        have hmul : (t0 + δ) * (v i0 : ℝ) = δ * (v i0 : ℝ) + (r0 : ℝ) := by
          rw [add_mul, hint]; ring
        rw [hmul, distNearestInt_add_int, distNearestInt_eq_min_fract]
        have hδv_pos : 0 < δ * (v i0 : ℝ) := by positivity
        have hδv_le : δ * (v i0 : ℝ) ≤ 1 / 4 := by
          have h1 : δ ≤ 1 / (4 * (v i0 : ℝ)) := min_le_right _ _
          have h2 : δ * (v i0 : ℝ) ≤ (1 / (4 * (v i0 : ℝ))) * (v i0 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hv0)
          have h3 : (1 / (4 * (v i0 : ℝ))) * (v i0 : ℝ) = 1 / 4 := by
            field_simp [ne_of_gt hv0]
          linarith
        have hfr : Int.fract (δ * (v i0 : ℝ)) = δ * (v i0 : ℝ) :=
          Int.fract_eq_self.mpr ⟨le_of_lt hδv_pos, by linarith⟩
        rw [hfr]; exact lt_min hδv_pos (by linarith)
  obtain ⟨t1, ht1S, ht1pos⟩ := hpos_pt
  have hcont : ContinuousOn (fun t : ℝ => distNearestInt (t * (v i0 : ℝ))) S :=
    (distNearestInt_continuous.comp (continuous_id.mul continuous_const)).continuousOn
  obtain ⟨tbar0, htbar0S, hmax0⟩ := hS_compact.exists_isMaxOn ⟨t1, ht1S⟩ hcont
  have hmem_S_all : ∀ t : ℝ, (∀ i ≠ i0, (1 / 6 : ℝ) ≤ distNearestInt (t * (v i : ℝ))) →
      distNearestInt (t * (v i0 : ℝ)) ≤ distNearestInt (tbar0 * (v i0 : ℝ)) := by
    intro t ht
    have hfrS : Int.fract t ∈ S := by
      refine ⟨⟨Int.fract_nonneg t, le_of_lt (Int.fract_lt_one t)⟩, ?_⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro i hi
      have heq : Int.fract t * (v i : ℝ) = t * (v i : ℝ) - ((⌊t⌋ * (v i : ℤ) : ℤ) : ℝ) := by
        rw [Int.fract]; push_cast; ring
      rw [heq, distNearestInt_sub_int]; exact ht i hi
    have hle : distNearestInt (Int.fract t * (v i0 : ℝ)) ≤
        distNearestInt (tbar0 * (v i0 : ℝ)) := hmax0 hfrS
    have heq : Int.fract t * (v i0 : ℝ) = t * (v i0 : ℝ) - ((⌊t⌋ * (v i0 : ℤ) : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rwa [heq, distNearestInt_sub_int] at hle
  have hpos_bar0 : 0 < distNearestInt (tbar0 * (v i0 : ℝ)) := lt_of_lt_of_le ht1pos (hmax0 ht1S)
  have hlt_bar0 : distNearestInt (tbar0 * (v i0 : ℝ)) < 1 / 6 := by
    obtain ⟨i, hi⟩ := hno tbar0
    by_cases hii0 : i = i0
    · rwa [hii0] at hi
    · have hge : (1 / 6 : ℝ) ≤ distNearestInt (tbar0 * (v i : ℝ)) := by
        have := htbar0S.2
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
        exact this i hii0
      linarith
  have htbar_ex : ∃ tbar : ℝ,
      (∀ i ≠ i0, (1 / 6 : ℝ) ≤ distNearestInt (tbar * (v i : ℝ))) ∧
      0 < Int.fract (tbar * (v i0 : ℝ)) ∧ Int.fract (tbar * (v i0 : ℝ)) < 1 / 6 ∧
      distNearestInt (tbar * (v i0 : ℝ)) = distNearestInt (tbar0 * (v i0 : ℝ)) := by
    have hfr0 := distNearestInt_eq_min_fract (tbar0 * (v i0 : ℝ))
    by_cases hle : Int.fract (tbar0 * (v i0 : ℝ)) ≤ 1 / 2
    · refine ⟨tbar0, ?_, ?_, ?_, rfl⟩
      · intro i hi
        have := htbar0S.2; simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this; exact this i hi
      · rw [hfr0, min_eq_left (by linarith)] at hpos_bar0; exact hpos_bar0
      · rw [hfr0, min_eq_left (by linarith)] at hlt_bar0; exact hlt_bar0
    · push Not at hle
      refine ⟨-tbar0, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [neg_mul, distNearestInt_neg]
        have := htbar0S.2; simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this; exact this i hi
      · have hne : Int.fract (tbar0 * (v i0 : ℝ)) ≠ 0 := by linarith
        have hfr_neg : Int.fract (-tbar0 * (v i0 : ℝ)) = 1 - Int.fract (tbar0 * (v i0 : ℝ)) := by
          rw [neg_mul, Int.fract_neg hne]
        rw [hfr_neg]
        have := Int.fract_lt_one (tbar0 * (v i0 : ℝ)); linarith
      · have hne : Int.fract (tbar0 * (v i0 : ℝ)) ≠ 0 := by linarith
        have hfr_neg : Int.fract (-tbar0 * (v i0 : ℝ)) = 1 - Int.fract (tbar0 * (v i0 : ℝ)) := by
          rw [neg_mul, Int.fract_neg hne]
        rw [hfr_neg]
        rw [hfr0, min_eq_right (by linarith)] at hlt_bar0; exact hlt_bar0
      · rw [neg_mul, distNearestInt_neg]
  obtain ⟨tbar, htbar_ok, hε_pos, hε_lt, htbar_max⟩ := htbar_ex
  set ε : ℝ := Int.fract (tbar * (v i0 : ℝ))
  have hε_eq : distNearestInt (tbar * (v i0 : ℝ)) = ε := by
    rw [distNearestInt_eq_min_fract, min_eq_left (by linarith)]
  have hmax_all : ∀ t : ℝ, (∀ i ≠ i0, (1 / 6 : ℝ) ≤ distNearestInt (t * (v i : ℝ))) →
      distNearestInt (t * (v i0 : ℝ)) ≤ ε := by
    intro t ht; rw [← hε_eq, htbar_max]; exact hmem_S_all t ht
  have hfract_shift : ∀ (m k : ℕ) (i : Fin 5),
      Int.fract (((m : ℝ) * tbar + (k : ℝ) / 6) * (v i : ℝ)) =
      Int.fract ((m : ℝ) * Int.fract (tbar * (v i : ℝ)) +
        (k : ℝ) * ((v i % 6 : ℕ) : ℝ) / 6) := by
    intro m k i
    have hv6 : (v i : ℝ) = 6 * ((v i / 6 : ℕ) : ℝ) + ((v i % 6 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (v i) 6).symm
    set z : ℝ := tbar * (v i : ℝ)
    have hfl : z = Int.fract z + (⌊z⌋ : ℝ) := by rw [Int.fract]; ring
    have heq : ((m : ℝ) * tbar + (k : ℝ) / 6) * (v i : ℝ) =
        ((m : ℝ) * Int.fract z + (k : ℝ) * ((v i % 6 : ℕ) : ℝ) / 6) +
        (((m : ℤ) * ⌊z⌋ + ((k * (v i / 6) : ℕ) : ℤ) : ℤ) : ℝ) := by
      calc ((m : ℝ) * tbar + (k : ℝ) / 6) * (v i : ℝ)
          = (m : ℝ) * z + (k : ℝ) / 6 * (v i : ℝ) := by dsimp [z]; ring
        _ = (m : ℝ) * (Int.fract z + (⌊z⌋ : ℝ)) +
            (k : ℝ) / 6 * (6 * ((v i / 6 : ℕ) : ℝ) + ((v i % 6 : ℕ) : ℝ)) := by
            rw [← hfl, hv6]
        _ = ((m : ℝ) * Int.fract z + (k : ℝ) * ((v i % 6 : ℕ) : ℝ) / 6) +
            (((m : ℤ) * ⌊z⌋ + ((k * (v i / 6) : ℕ) : ℤ) : ℤ) : ℝ) := by
            rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]
            ring
    rw [heq, Int.fract_add_intCast]
  have hblk_all : ∀ (bit : ℕ), bit < 30 → ∃ i ≠ i0,
      let m := bit / 6 + 1; let k := bit % 6
      if m = 1 then
        Int.fract (Int.fract (tbar * (v i : ℝ)) + (k : ℝ) * ((v i % 6 : ℕ) : ℝ) / 6) < 1 / 6 ∨
        5 / 6 ≤ Int.fract (Int.fract (tbar * (v i : ℝ)) + (k : ℝ) * ((v i % 6 : ℕ) : ℝ) / 6)
      else
        distNearestInt ((m : ℝ) * Int.fract (tbar * (v i : ℝ)) +
          (k : ℝ) * ((v i % 6 : ℕ) : ℝ) / 6) < 1 / 6 := by
    intro bit hbit
    set m := bit / 6 + 1
    set k := bit % 6
    by_cases hm1 : m = 1
    · simp only [hm1, ↓reduceIte]
      by_contra hnone
      push Not at hnone
      have hgood_k : ∀ i ≠ i0,
          (1 / 6 : ℝ) ≤ Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ)) ∧
          Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ)) < 5 / 6 := by
        intro i hi
        have hfs := hfract_shift 1 k i
        simp only [Nat.cast_one, one_mul] at hfs
        rw [hfs]; exact hnone i hi
      let gaps : Finset ℝ :=
        insert ((1 / 6 - ε) / (v i0 : ℝ))
          ((Finset.univ.erase i0).image (fun i =>
            (5 / 6 - Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ))) / (v i : ℝ)))
      have hne_g : gaps.Nonempty := Finset.insert_nonempty _ _
      have hmin_pos : 0 < gaps.min' hne_g := by
        have hmin_mem := Finset.min'_mem gaps hne_g
        simp only [gaps, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true] at hmin_mem
        rcases hmin_mem with heq | ⟨i, hi, heq⟩
        · have hv0 : (0 : ℝ) < (v i0 : ℝ) := Nat.cast_pos.mpr (hpos i0)
          change 0 < (insert ((1 / 6 - ε) / (v i0 : ℝ))
            ((Finset.univ.erase i0).image (fun i =>
              (5 / 6 - Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ))) / (v i : ℝ)))).min' hne_g
          rw [heq]; exact div_pos (by linarith) hv0
        · have hvi : (0 : ℝ) < (v i : ℝ) := Nat.cast_pos.mpr (hpos i)
          have hlt := (hgood_k i hi).2
          change 0 < (insert ((1 / 6 - ε) / (v i0 : ℝ))
            ((Finset.univ.erase i0).image (fun i =>
              (5 / 6 - Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ))) / (v i : ℝ)))).min' hne_g
          rw [← heq]; exact div_pos (by linarith) hvi
      set η : ℝ := gaps.min' hne_g / 2
      have hη_pos : 0 < η := by dsimp [η]; linarith
      have hη_i0 : η * (v i0 : ℝ) < 1 / 6 - ε := by
        have hle : gaps.min' hne_g ≤ (1 / 6 - ε) / (v i0 : ℝ) :=
          Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
        have hv0 : (0 : ℝ) < (v i0 : ℝ) := Nat.cast_pos.mpr (hpos i0)
        have h1 : η < (1 / 6 - ε) / (v i0 : ℝ) := by dsimp [η]; linarith
        exact (lt_div_iff₀ hv0).mp h1
      have hη_other : ∀ i ≠ i0,
          η * (v i : ℝ) < 5 / 6 - Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ)) := by
        intro i hi
        have hmem : (5 / 6 - Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ))) / (v i : ℝ) ∈ gaps :=
          Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
        have hle := Finset.min'_le gaps _ hmem
        have hvi : (0 : ℝ) < (v i : ℝ) := Nat.cast_pos.mpr (hpos i)
        have h1 : η < (5 / 6 - Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ))) / (v i : ℝ) := by
          dsimp [η]; linarith
        exact (lt_div_iff₀ hvi).mp h1
      set t' : ℝ := tbar + (k : ℝ) / 6 + η
      have ht'_ok : ∀ i ≠ i0, (1 / 6 : ℝ) ≤ distNearestInt (t' * (v i : ℝ)) := by
        intro i hi
        have hsp : t' * (v i : ℝ) =
            (Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ)) + η * (v i : ℝ)) +
            (⌊(tbar + (k : ℝ) / 6) * (v i : ℝ)⌋ : ℝ) := by
          dsimp [t']; rw [Int.fract]; ring
        rw [hsp, distNearestInt_add_int]
        have hg := hgood_k i hi
        have hηi := hη_other i hi
        have hvi : (0 : ℝ) < (v i : ℝ) := Nat.cast_pos.mpr (hpos i)
        have hfr : Int.fract (Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ)) + η * (v i : ℝ)) =
            Int.fract ((tbar + (k : ℝ) / 6) * (v i : ℝ)) + η * (v i : ℝ) := by
          apply Int.fract_eq_self.mpr
          constructor <;> nlinarith
        apply le_distNearestInt_of_fract
        · rw [hfr]; nlinarith
        · rw [hfr]; linarith
      have ht'_gt : ε < distNearestInt (t' * (v i0 : ℝ)) := by
        rcases h6 with ⟨q0, hq0⟩
        have hsp : t' * (v i0 : ℝ) =
            (ε + η * (v i0 : ℝ)) +
            ((⌊tbar * (v i0 : ℝ)⌋ + ((k * q0 : ℕ) : ℤ) : ℤ) : ℝ) := by
          have hv0 : (v i0 : ℝ) = 6 * (q0 : ℝ) := by exact_mod_cast hq0
          dsimp [t', ε]
          rw [add_mul, add_mul, Int.fract]
          have hkv : (k : ℝ) / 6 * (v i0 : ℝ) = (k : ℝ) * (q0 : ℝ) := by
            rw [hv0]; ring
          rw [hkv]; push_cast; ring
        rw [hsp, distNearestInt_add_int, distNearestInt_eq_min_fract]
        have hv0 : (0 : ℝ) < (v i0 : ℝ) := Nat.cast_pos.mpr (hpos i0)
        have hfr : Int.fract (ε + η * (v i0 : ℝ)) = ε + η * (v i0 : ℝ) :=
          Int.fract_eq_self.mpr ⟨by nlinarith, by linarith⟩
        rw [hfr]; exact lt_min (by nlinarith) (by linarith)
      linarith [hmax_all t' ht'_ok]
    · simp only [hm1, ↓reduceIte]
      by_contra hnone
      push Not at hnone
      set t' : ℝ := (m : ℝ) * tbar + (k : ℝ) / 6
      have ht'_ok : ∀ i ≠ i0, (1 / 6 : ℝ) ≤ distNearestInt (t' * (v i : ℝ)) := by
        intro i hi
        rw [← distNearestInt_fract, hfract_shift m k i, distNearestInt_fract]
        exact hnone i hi
      have ht'_gt : ε < distNearestInt (t' * (v i0 : ℝ)) := by
        rcases h6 with ⟨q0, hq0⟩
        have hsp : t' * (v i0 : ℝ) =
            (m : ℝ) * ε + (((m : ℤ) * ⌊tbar * (v i0 : ℝ)⌋ + ((k * q0 : ℕ) : ℤ) : ℤ) : ℝ) := by
          have hv0 : (v i0 : ℝ) = 6 * (q0 : ℝ) := by exact_mod_cast hq0
          dsimp [t', ε]
          rw [add_mul, mul_assoc, Int.fract]
          have hkv : (k : ℝ) / 6 * (v i0 : ℝ) = (k : ℝ) * (q0 : ℝ) := by
            rw [hv0]; ring
          rw [hkv]; push_cast; ring
        rw [hsp, distNearestInt_add_int, distNearestInt_eq_min_fract]
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
        have hm5 : (m : ℝ) ≤ 5 := by exact_mod_cast (show m ≤ 5 by omega)
        have hfr : Int.fract ((m : ℝ) * ε) = (m : ℝ) * ε :=
          Int.fract_eq_self.mpr ⟨by nlinarith, by nlinarith⟩
        rw [hfr]
        exact lt_min (by nlinarith) (by nlinarith)
      linarith [hmax_all t' ht'_ok]
  obtain ⟨j0, hj0_ne, hj0_blk⟩ := hblk_all 0 (by norm_num)
  simp only [Nat.zero_div, zero_add, ↓reduceIte, Nat.zero_mod, Nat.cast_zero, zero_mul,
    zero_div, add_zero, Int.fract_fract] at hj0_blk
  have hj0_56 : Int.fract (tbar * (v j0 : ℝ)) = 5 / 6 := by
    have hok := htbar_ok j0 hj0_ne
    rw [distNearestInt_eq_min_fract, le_min_iff] at hok
    rcases hj0_blk with h1 | h2 <;> linarith
  have hrem_card : ((Finset.univ.erase i0).erase j0).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj0_ne, Finset.mem_univ j0⟩)]
    simp
  obtain ⟨j1, j2, j3, h12, h13, h23, hremeq⟩ := Finset.card_eq_three.mp hrem_card
  have hmem_rem : ∀ j ∈ ({j1, j2, j3} : Finset (Fin 5)), j ≠ i0 ∧ j ≠ j0 := by
    intro j hj
    rw [← hremeq] at hj
    have h1 := Finset.mem_erase.mp hj
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨h2.1, h1.1⟩
  have hj1_ne : j1 ≠ i0 := (hmem_rem j1 (by simp)).1
  have hj2_ne : j2 ≠ i0 := (hmem_rem j2 (by simp)).1
  have hj3_ne : j3 ≠ i0 := (hmem_rem j3 (by simp)).1
  have hcell : ∀ i ≠ i0, ∃ c < 81, cellMatches5 (Int.fract (tbar * (v i : ℝ))) c := by
    intro i hi
    have hok := htbar_ok i hi
    rw [distNearestInt_eq_min_fract, le_min_iff] at hok
    exact exists_cell5 _ hok.1 (by linarith)
  obtain ⟨c1, hc1, hm1⟩ := hcell j1 hj1_ne
  obtain ⟨c2, hc2, hm2⟩ := hcell j2 hj2_ne
  obtain ⟨c3, hc3, hm3⟩ := hcell j3 hj3_ne
  have hm0 : cellMatches5 (Int.fract (tbar * (v j0 : ℝ))) 80 := by
    rw [hj0_56]; exact cellMatches5_56
  have hvalid : validPattern5 (v j0 % 6) (v j1 % 6) (v j2 % 6) (v j3 % 6) = true := by
    have hpart : Finset.univ.erase i0 = {j0, j1, j2, j3} := by
      have hins : insert j0 ((Finset.univ.erase i0).erase j0) = Finset.univ.erase i0 :=
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hj0_ne, Finset.mem_univ j0⟩)
      rw [← hins, hremeq]
    have hj01 : j0 ≠ j1 := (hmem_rem j1 (by simp)).2.symm
    have hj02 : j0 ≠ j2 := (hmem_rem j2 (by simp)).2.symm
    have hj03 : j0 ≠ j3 := (hmem_rem j3 (by simp)).2.symm
    have hcard_sum : ∀ P : Fin 5 → Prop, [DecidablePred P] →
        ((Finset.univ.erase i0).filter P).card =
        (if P j0 then 1 else 0) + (if P j1 then 1 else 0) +
        (if P j2 then 1 else 0) + (if P j3 then 1 else 0) := by
      intro P _
      rw [hpart]
      rw [Finset.card_filter, Finset.sum_insert (by simp [hj01, hj02, hj03]),
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      omega
    have h3_iff : ∀ a : ℕ, (3 ∣ a) ↔ (a % 6 = 0 ∨ a % 6 = 3) := fun a => by omega
    have h2_iff : ∀ a : ℕ, (2 ∣ a) ↔ (a % 6) % 2 = 0 := fun a => by omega
    have hc3 := hcard_sum (fun i => 3 ∣ v i)
    have hc2 := hcard_sum (fun i => 2 ∣ v i)
    rw [hc3] at h3cnt
    rw [hc2] at h2cnt
    simp only [h3_iff] at h3cnt
    simp only [h2_iff] at h2cnt
    unfold validPattern5
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, beq_iff_eq]
    constructor <;> omega
  apply no_cover_cells5 (v j0 % 6) (v j1 % 6) (v j2 % 6) (v j3 % 6) c1 c2 c3
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    hvalid hc1 hc2 hc3
  intro b hb
  obtain ⟨i, hi_ne, hi_blk⟩ := hblk_all b hb
  have himem : i = j0 ∨ i = j1 ∨ i = j2 ∨ i = j3 := by
    have : i ∈ insert j0 ((Finset.univ.erase i0).erase j0) := by
      rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hj0_ne, Finset.mem_univ j0⟩)]
      exact Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩
    rw [hremeq] at this
    simpa only [Finset.mem_insert, Finset.mem_singleton] using this
  rcases himem with rfl | rfl | rfl | rfl
  · exact Or.inl (cellBlocks5_of_real _ 80 b _ (by omega) hb hm0 hi_blk)
  · exact Or.inr (Or.inl (cellBlocks5_of_real _ c1 b _ hc1 hb hm1 hi_blk))
  · exact Or.inr (Or.inr (Or.inl (cellBlocks5_of_real _ c2 b _ hc2 hb hm2 hi_blk)))
  · exact Or.inr (Or.inr (Or.inr (cellBlocks5_of_real _ c3 b _ hc3 hb hm3 hi_blk)))

lemma lonely_5_from_34 (h3 : LonelyFor 3) (h4 : LonelyFor 4) : LonelyFor 5 := by
  apply gcd_reduction (by norm_num)
  intro v hinj hpos hcop
  by_cases h6 : ∀ i : Fin 5, ¬ 6 ∣ v i
  · exact non_multiple_step (k := 6) (by norm_num) (by norm_num) v h6
  · push Not at h6
    obtain ⟨i0, hi06⟩ := h6
    by_cases h2many : 4 ≤ (Finset.univ.filter (fun i : Fin 5 => 2 ∣ v i)).card
    · obtain ⟨j, hjodd⟩ := hcop 2 Nat.prime_two
      have hev_all : ∀ i ≠ j, 2 ∣ v i := by
        have hsub : Finset.univ.filter (fun i : Fin 5 => 2 ∣ v i) ⊆ Finset.univ.erase j := by
          intro i hi
          rw [Finset.mem_erase]
          exact ⟨fun h => hjodd (h ▸ (Finset.mem_filter.mp hi).2), Finset.mem_univ i⟩
        have heq : Finset.univ.filter (fun i : Fin 5 => 2 ∣ v i) = Finset.univ.erase j :=
          Finset.eq_of_subset_of_card_le hsub (by simp; omega)
        intro i hi
        have : i ∈ Finset.univ.filter (fun i : Fin 5 => 2 ∣ v i) := by
          rw [heq]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        exact (Finset.mem_filter.mp this).2
      let w : Fin 4 → ℕ := fun k => v (j.succAbove k) / 2
      have hwinj : Function.Injective w := by
        intro a b hab
        apply Fin.succAbove_right_injective (p := j)
        apply hinj
        have ha := Nat.mul_div_cancel' (hev_all _ (Fin.succAbove_ne j a))
        have hb := Nat.mul_div_cancel' (hev_all _ (Fin.succAbove_ne j b))
        dsimp [w] at hab; omega
      have hwpos : ∀ k, 0 < w k := by
        intro k
        have hd := hev_all _ (Fin.succAbove_ne j k)
        have hp := hpos (j.succAbove k)
        have hm := Nat.mul_div_cancel' hd
        dsimp [w]; omega
      obtain ⟨t0, ht0⟩ := h4 w hwinj hwpos
      exact cont_filter_2 (δ := 1 / ((5 : ℝ) + 1)) (by norm_num) v j hjodd t0 (by
        intro i hi
        refine ⟨hev_all i hi, ?_⟩
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        exact le_trans (by norm_num) (ht0 k))
    · by_cases h3many : 3 ≤ (Finset.univ.filter (fun i : Fin 5 => 3 ∣ v i)).card
      · set T := Finset.univ.filter (fun i : Fin 5 => 3 ∣ v i)
        set S := Finset.univ.filter (fun i : Fin 5 => ¬ 3 ∣ v i)
        have hdisj : Disjoint T S := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunion : T ∪ S = Finset.univ := by
          ext i; simp only [T, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => em _⟩
        have hsum_ts : T.card + S.card = 5 := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp
        have hScard : S.card ≤ 2 := by omega
        obtain ⟨j3, hj3⟩ := hcop 3 (by decide)
        have hSpos : 1 ≤ S.card :=
          Finset.card_pos.mpr ⟨j3, Finset.mem_filter.mpr ⟨Finset.mem_univ j3, hj3⟩⟩
        have hTcard : T.card = 3 ∨ T.card = 4 := by omega
        have ht0_ex : ∃ t0 : ℝ, ∀ i ∈ T, (1 / 6 : ℝ) ≤ distNearestInt (t0 * ((v i / 3 : ℕ) : ℝ)) :=
          by
          rcases hTcard with hT3 | hT4
          · let e := T.equivFinOfCardEq hT3
            let w : Fin 3 → ℕ := fun k => v (e.symm k).1 / 3
            have hwinj : Function.Injective w := by
              intro a b hab
              apply e.symm.injective
              apply Subtype.ext
              apply hinj
              have ha := Nat.mul_div_cancel' (Finset.mem_filter.mp (e.symm a).2).2
              have hb := Nat.mul_div_cancel' (Finset.mem_filter.mp (e.symm b).2).2
              dsimp [w] at hab; omega
            have hwpos : ∀ k, 0 < w k := by
              intro k
              have hm := Nat.mul_div_cancel' (Finset.mem_filter.mp (e.symm k).2).2
              have hp := hpos (e.symm k).1
              dsimp [w]; omega
            obtain ⟨t0, ht0⟩ := h3 w hwinj hwpos
            refine ⟨t0, fun i hi => ?_⟩
            have := ht0 (e ⟨i, hi⟩)
            dsimp [w] at this
            simp only [Equiv.symm_apply_apply] at this
            exact le_trans (by norm_num) this
          · let e := T.equivFinOfCardEq hT4
            let w : Fin 4 → ℕ := fun k => v (e.symm k).1 / 3
            have hwinj : Function.Injective w := by
              intro a b hab
              apply e.symm.injective
              apply Subtype.ext
              apply hinj
              have ha := Nat.mul_div_cancel' (Finset.mem_filter.mp (e.symm a).2).2
              have hb := Nat.mul_div_cancel' (Finset.mem_filter.mp (e.symm b).2).2
              dsimp [w] at hab; omega
            have hwpos : ∀ k, 0 < w k := by
              intro k
              have hm := Nat.mul_div_cancel' (Finset.mem_filter.mp (e.symm k).2).2
              have hp := hpos (e.symm k).1
              dsimp [w]; omega
            obtain ⟨t0, ht0⟩ := h4 w hwinj hwpos
            refine ⟨t0, fun i hi => ?_⟩
            have := ht0 (e ⟨i, hi⟩)
            dsimp [w] at this
            simp only [Equiv.symm_apply_apply] at this
            exact le_trans (by norm_num) this
        obtain ⟨t0, ht0⟩ := ht0_ex
        have hres := cont_filter_3 v S hScard
          (fun i hi => by
            by_contra hnd; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩))
          (fun i hi => (Finset.mem_filter.mp hi).2)
          t0
          (fun i hi => ht0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by
            by_contra hnd; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnd⟩)⟩))
        obtain ⟨t, ht⟩ := hres
        refine ⟨t, fun i => le_trans (by norm_num) (ht i)⟩
      · have h3i0 : 3 ∣ v i0 := dvd_trans (by decide : 3 ∣ 6) hi06
        have h2i0 : 2 ∣ v i0 := dvd_trans (by decide : 2 ∣ 6) hi06
        have h3cnt : ((Finset.univ.erase i0).filter (fun i => 3 ∣ v i)).card ≤ 1 := by
          have heq : (Finset.univ.erase i0).filter (fun i => 3 ∣ v i) =
              (Finset.univ.filter (fun i : Fin 5 => 3 ∣ v i)).erase i0 := by
            ext i; simp [and_comm]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, h3i0⟩)]
          omega
        have h2cnt : ((Finset.univ.erase i0).filter (fun i => 2 ∣ v i)).card ≤ 2 := by
          have heq : (Finset.univ.erase i0).filter (fun i => 2 ∣ v i) =
              (Finset.univ.filter (fun i : Fin 5 => 2 ∣ v i)).erase i0 := by
            ext i; simp [and_comm]
          rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, h2i0⟩)]
          omega
        exact lonely_5_extremal h4 hinj hpos i0 hi06 h3cnt h2cnt


lemma lonely_5 : LonelyFor 5 := lonely_5_from_34 lonely_3 lonely_4

def q7 (m : ℕ) (x : ℤ) : ZMod 7 := qval 7 m x
def v7 (x : ℤ) : ℕ := pval 7 x
def r7 (x : ℤ) : ZMod 7 := rval 7 x
def et7 (m : ℕ) (x y : ℤ) : ZMod 7 := 2 * q7 m x - q7 m y

lemma prime7 : Nat.Prime 7 := by decide

lemma q7_sub_carry (m : ℕ) (x y : ℤ) :
    q7 m (x - y) = q7 m x - q7 m y ∨ q7 m (x - y) = q7 m x - q7 m y - 1 := by
  have h := qval_add_carry (p := 7) (m := m) (by norm_num) (x - y) y
  rw [sub_add_cancel] at h
  rcases h with h1 | h2
  · left; unfold q7; linear_combination -h1
  · right; unfold q7; linear_combination -h2

lemma q7_sub_of_dvd (m : ℕ) {x y : ℤ} (hy : ((7 ^ m : ℕ) : ℤ) ∣ y) :
    q7 m (x - y) = q7 m x - q7 m y := by
  have h := qval_add_of_dvd (p := 7) (m := m) (by norm_num) (x := x - y) hy
  rw [sub_add_cancel] at h
  unfold q7; linear_combination -h

lemma q7_neg_of_not_dvd (m : ℕ) {x : ℤ} (hx : ¬ ((7 ^ m : ℕ) : ℤ) ∣ x) :
    q7 m (-x) = -q7 m x - 1 := by
  set M : ℤ := ((7 ^ m : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hx0 : 0 ≤ x % M := Int.emod_nonneg x (ne_of_gt hMpos)
  have hxne : x % M ≠ 0 := fun h0 => hx (Int.dvd_of_emod_eq_zero h0)
  have hxm : x % M < M := Int.emod_lt_of_pos x hMpos
  have hneg_rem : (-x) % M = M - x % M := by
    have h1 : (-x) % M = (M - x % M) % M := by
      have : -x = (M - x % M) + M * (-(x / M) - 1) := by
        have hd := Int.mul_ediv_add_emod x M; linarith
      rw [this, Int.add_mul_emod_self_left]
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
  have h0 : qval 7 m ((-x) + x) = 0 := by simp [qval, qnat]
  have hdec1 := emod_decomp (p := 7) (m := m) (-x)
  have hdec2 := emod_decomp (p := 7) (m := m) x
  set N : ℤ := ((7 ^ (m + 1) : ℕ) : ℤ)
  have hNp : N = 7 * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  have hcongr : N ∣ ((-x) % N + x % N) := by
    have h1 : (-x) % N + x % N ≡ (-x) + x [ZMOD N] :=
      Int.ModEq.add (Int.mod_modEq (-x) N) (Int.mod_modEq x N)
    rw [neg_add_cancel] at h1
    exact Int.modEq_zero_iff_dvd.mp h1
  have hsum : (-x) % N + x % N = (qnat 7 m (-x) + qnat 7 m x + 1) * M := by
    rw [hdec1, hdec2, hneg_rem]; ring
  rw [hsum, hNp] at hcongr
  have hd : (7 : ℤ) ∣ (qnat 7 m (-x) + qnat 7 m x + 1) := by
    rcases hcongr with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hmul : (qnat 7 m (-x) + qnat 7 m x + 1) * M = (7 * t) * M := by linarith
    exact mul_right_cancel₀ (ne_of_gt hMpos) hmul
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
  simp only [Int.cast_add, Int.cast_one] at hz
  change q7 m (-x) + q7 m x + 1 = 0 at hz
  linear_combination hz

lemma q7_neg_of_dvd (m : ℕ) {x : ℤ} (hx : ((7 ^ m : ℕ) : ℤ) ∣ x) :
    q7 m (-x) = -q7 m x := by
  have h := qval_add_of_dvd (p := 7) (m := m) (by norm_num) (x := -x) hx
  rw [neg_add_cancel] at h
  have h0 : qval 7 m 0 = 0 := by simp [qval, qnat]
  rw [h0] at h
  unfold q7; linear_combination -h

lemma et7_sub_q7 (m : ℕ) (x y : ℤ) :
    et7 m x y = q7 m (2 * x - y) ∨
    et7 m x y = q7 m (2 * x - y) - 1 ∨
    et7 m x y = q7 m (2 * x - y) + 1 := by
  have h1 := qval_add_carry (p := 7) (m := m) (by norm_num) x x
  have h2x : x + x = 2 * x := by ring
  rw [h2x] at h1
  have h2 := qval_add_carry (p := 7) (m := m) (by norm_num) (2 * x - y) y
  rw [sub_add_cancel] at h2
  unfold et7 q7
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · left; linear_combination h2a - h1a
  · right; right; linear_combination h2b - h1a
  · right; left; linear_combination h2a - h1b
  · left; linear_combination h2b - h1b

lemma et7_inv_lam_le (m j : ℕ) (hjm : j < m) (k : ℤ) {x y : ℤ}
    (hx : v7 x = j) (hy : v7 y = j) (hr : r7 y = 2 * r7 x) :
    let lam : ℤ := 1 + k * ((7 ^ (m - j) : ℕ) : ℤ)
    et7 m (lam * x) (lam * y) = et7 m x y := by
  intro lam
  unfold et7 q7
  rw [qval_mul_lambda_eq (p := 7) (m := m) (j := j) (by norm_num) hjm k hx,
    qval_mul_lambda_eq (p := 7) (m := m) (j := j) (by norm_num) hjm k hy]
  change 2 * (qval 7 m x + (k : ZMod 7) * r7 x) - (qval 7 m y + (k : ZMod 7) * r7 y) =
    2 * qval 7 m x - qval 7 m y
  rw [hr]; ring

lemma et7_inv_lam_lt (m j : ℕ) (hjm : j < m) (k : ℤ) {x y : ℤ}
    (hx : ((7 ^ (j + 1) : ℕ) : ℤ) ∣ x) (hy : ((7 ^ (j + 1) : ℕ) : ℤ) ∣ y) :
    let lam : ℤ := 1 + k * ((7 ^ (m - j) : ℕ) : ℤ)
    et7 m (lam * x) (lam * y) = et7 m x y := by
  intro lam
  unfold et7 q7
  rw [qval_mul_lambda_gt hjm k hx, qval_mul_lambda_gt hjm k hy]

lemma q7_mul7_eq (m : ℕ) (x : ℤ) :
    qnat 7 m (7 * x) = (7 * (x % ((7 ^ m : ℕ) : ℤ))) / ((7 ^ m : ℕ) : ℤ) := by
  unfold qnat
  set M : ℤ := ((7 ^ m : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hNp : ((7 ^ (m + 1) : ℕ) : ℤ) = 7 * M := by dsimp [M]; push_cast [pow_succ]; ring
  rw [hNp, Int.mul_emod_mul_of_pos x M (by norm_num)]

lemma carry_from_q7_mul7 {m : ℕ} (x : ℤ) :
    let M : ℤ := ((7 ^ m : ℕ) : ℤ)
    let r : ℤ := x % M
    let e1 : ℤ := (2 * r) / M
    let e2 : ℤ := (2 * ((2 * r) % M)) / M
    (q7 m (7 * x) = 0 → e1 = 0 ∧ e2 = 0) ∧
    (q7 m (7 * x) = 2 → e1 = 0 ∧ e2 = 1) ∧
    (q7 m (7 * x) = 4 → e1 = 1 ∧ e2 = 0) ∧
    (q7 m (7 * x) = 6 → e1 = 1 ∧ e2 = 1) := by
  intro M r e1 e2
  have hMpos : 0 < M := by positivity
  have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hMpos)
  have hrM : r < M := Int.emod_lt_of_pos x hMpos
  have hq7_eq : qnat 7 m (7 * x) = (7 * r) / M := q7_mul7_eq m x
  have hqnat_of_q7 : ∀ c : ℤ, 0 ≤ c → c < 7 → q7 m (7 * x) = (c : ZMod 7) →
      (7 * r) / M = c := by
    intro c hc0 hc7 hq
    rw [← hq7_eq]
    have h0 : 0 ≤ qnat 7 m (7 * x) := qnat_nonneg (by norm_num) _
    have h7 : qnat 7 m (7 * x) < 7 := qnat_lt (by norm_num) _
    have hz : ((qnat 7 m (7 * x) - c : ℤ) : ZMod 7) = 0 := by
      rw [Int.cast_sub]; exact sub_eq_zero.mpr hq
    have hd : (7 : ℤ) ∣ qnat 7 m (7 * x) - c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hz
    rcases hd with ⟨t, ht⟩
    have ht0 : t = 0 := by nlinarith
    omega
  have hdiv_bounds : ∀ q : ℤ, (7 * r) / M = q → q * M ≤ 7 * r ∧ 7 * r < (q + 1) * M := by
    intro q hq
    constructor
    · exact (Int.le_ediv_iff_mul_le hMpos).mp (le_of_eq hq.symm)
    · exact (Int.ediv_lt_iff_lt_mul hMpos).mp (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq
    have hb := hdiv_bounds 0 (hqnat_of_q7 0 (by omega) (by omega) (by simpa using hq))
    have h2lt : 2 * r < M := by nlinarith
    have hrem : (2 * r) % M = 2 * r := Int.emod_eq_of_lt (by omega) h2lt
    refine ⟨Int.ediv_eq_zero_of_lt (by omega) h2lt, ?_⟩
    rw [show e2 = (2 * ((2 * r) % M)) / M from rfl, hrem]
    exact Int.ediv_eq_zero_of_lt (by omega) (by nlinarith)
  · intro hq
    have hb := hdiv_bounds 2 (hqnat_of_q7 2 (by omega) (by omega) (by simpa using hq))
    have h2lt : 2 * r < M := by nlinarith
    have hrem : (2 * r) % M = 2 * r := Int.emod_eq_of_lt (by omega) h2lt
    refine ⟨Int.ediv_eq_zero_of_lt (by omega) h2lt, ?_⟩
    rw [show e2 = (2 * ((2 * r) % M)) / M from rfl, hrem]
    have hge : 1 ≤ (2 * (2 * r)) / M := (Int.le_ediv_iff_mul_le hMpos).mpr (by nlinarith)
    have hlt : (2 * (2 * r)) / M < 2 := (Int.ediv_lt_iff_lt_mul hMpos).mpr (by nlinarith)
    omega
  · intro hq
    have hb := hdiv_bounds 4 (hqnat_of_q7 4 (by omega) (by omega) (by simpa using hq))
    have h2ge : M ≤ 2 * r := by nlinarith
    have h2lt : 2 * r < 2 * M := by nlinarith
    have he1 : e1 = 1 := by
      have h1 : 1 ≤ (2 * r) / M := (Int.le_ediv_iff_mul_le hMpos).mpr (by linarith)
      have h2 : (2 * r) / M < 2 := (Int.ediv_lt_iff_lt_mul hMpos).mpr (by linarith)
      dsimp [e1]; omega
    have hrem : (2 * r) % M = 2 * r - M := by
      have hsp : 2 * r = (2 * r - M) + M := by ring
      conv_lhs => rw [hsp]
      rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    refine ⟨he1, ?_⟩
    rw [show e2 = (2 * ((2 * r) % M)) / M from rfl, hrem]
    exact Int.ediv_eq_zero_of_lt (by omega) (by nlinarith)
  · intro hq
    have hb := hdiv_bounds 6 (hqnat_of_q7 6 (by omega) (by omega) (by simpa using hq))
    have h2ge : M ≤ 2 * r := by nlinarith
    have h2lt : 2 * r < 2 * M := by nlinarith
    have he1 : e1 = 1 := by
      have h1 : 1 ≤ (2 * r) / M := (Int.le_ediv_iff_mul_le hMpos).mpr (by linarith)
      have h2 : (2 * r) / M < 2 := (Int.ediv_lt_iff_lt_mul hMpos).mpr (by linarith)
      dsimp [e1]; omega
    have hrem : (2 * r) % M = 2 * r - M := by
      have hsp : 2 * r = (2 * r - M) + M := by ring
      conv_lhs => rw [hsp]
      rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    refine ⟨he1, ?_⟩
    rw [show e2 = (2 * ((2 * r) % M)) / M from rfl, hrem]
    have hge : 1 ≤ (2 * (2 * r - M)) / M := (Int.le_ediv_iff_mul_le hMpos).mpr (by nlinarith)
    have hlt : (2 * (2 * r - M)) / M < 2 := (Int.ediv_lt_iff_lt_mul hMpos).mpr (by nlinarith)
    omega

lemma et7_of_dvd_top {m : ℕ} {x y : ℤ} (hxy : ((7 ^ m : ℕ) : ℤ) ∣ (2 * x - y)) :
    et7 m x y = q7 m (2 * x - y) -
      ((((2 * (x % ((7 ^ m : ℕ) : ℤ))) / ((7 ^ m : ℕ) : ℤ)) : ℤ) : ZMod 7) := by
  have h1 := qval_add_of_dvd (p := 7) (m := m) (by norm_num) (x := y) hxy
  have hadd : y + (2 * x - y) = 2 * x := by ring
  rw [hadd] at h1
  have h2 := qval_mul_small_carry (p := 7) (m := m) (by norm_num) 2 x
  norm_cast at h2
  unfold et7 q7
  linear_combination h1 - h2

lemma et7_pair_from_q7_mul7 {m : ℕ} {x y z : ℤ}
    (hxy : ((7 ^ m : ℕ) : ℤ) ∣ (2 * x - y)) (hyz : ((7 ^ m : ℕ) : ℤ) ∣ (2 * y - z)) :
    (q7 m (7 * x) = 0 → et7 m x y = q7 m (2 * x - y) ∧ et7 m y z = q7 m (2 * y - z)) ∧
    (q7 m (7 * x) = 2 → et7 m x y = q7 m (2 * x - y) ∧ et7 m y z = q7 m (2 * y - z) - 1) ∧
    (q7 m (7 * x) = 4 → et7 m x y = q7 m (2 * x - y) - 1 ∧ et7 m y z = q7 m (2 * y - z)) ∧
    (q7 m (7 * x) = 6 →
      et7 m x y = q7 m (2 * x - y) - 1 ∧ et7 m y z = q7 m (2 * y - z) - 1) := by
  set M : ℤ := ((7 ^ m : ℕ) : ℤ)
  have hy_rem : y % M = (2 * (x % M)) % M := by
    have hcongr : y ≡ 2 * x [ZMOD M] := by
      rw [Int.modEq_iff_dvd]; exact hxy
    have h1 : y % M = (2 * x) % M := hcongr
    rw [h1, Int.mul_emod, Int.mul_emod 2 (x % M), Int.emod_emod]
  have h1 := et7_of_dvd_top (m := m) hxy
  have h2 := et7_of_dvd_top (m := m) hyz
  rw [show ((7 ^ m : ℕ) : ℤ) = M from rfl] at h1 h2
  rw [hy_rem] at h2
  have hc := carry_from_q7_mul7 (m := m) x
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨e1, e2⟩ := hc.1 h
    rw [h1, h2, e1, e2]; simp
  · obtain ⟨e1, e2⟩ := hc.2.1 h
    rw [h1, h2, e1, e2]; simp
  · obtain ⟨e1, e2⟩ := hc.2.2.1 h
    rw [h1, h2, e1, e2]; simp
  · obtain ⟨e1, e2⟩ := hc.2.2.2 h
    rw [h1, h2, e1, e2]; simp

lemma set_q7_target {m j : ℕ} (hjm : j < m) {x : ℤ} (hx0 : x ≠ 0) (hxj : v7 x = j)
    (target : ZMod 7) :
    ∃ k : ℤ, q7 m ((1 + k * ((7 ^ (m - j) : ℕ) : ℤ)) * x) = target := by
  have : Fact (Nat.Prime 7) := ⟨prime7⟩
  have hr : r7 x ≠ 0 := rval_ne_zero prime7 hx0
  let kz : ZMod 7 := (target - q7 m x) * (r7 x)⁻¹
  refine ⟨(kz.val : ℤ), ?_⟩
  unfold q7
  rw [qval_mul_lambda_eq (p := 7) (m := m) (j := j) (by norm_num) hjm (kz.val : ℤ) hxj]
  have hcast : ((kz.val : ℤ) : ZMod 7) = kz := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast]
  change q7 m x + kz * r7 x = target
  dsimp [kz]; rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]; ring

def carryList7 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,0,0,0), (0,0,0,1), (0,0,1,1), (0,1,1,1), (0,1,1,2),
   (1,1,2,2), (1,1,2,3), (1,2,2,3), (1,2,3,3), (1,2,3,4)]

lemma carry_2_to_5_cases {M r : ℤ} (hM : 0 < M) (hr0 : 0 ≤ r) (hrM : r < M) :
    let c : ℕ × ℕ × ℕ × ℕ :=
      (((2 * r) / M).toNat, ((3 * r) / M).toNat, ((4 * r) / M).toNat, ((5 * r) / M).toNat)
    (c ∈ carryList7) ∧
    ((c.1 : ℤ) = (2 * r) / M) ∧ ((c.2.1 : ℤ) = (3 * r) / M) ∧
    ((c.2.2.1 : ℤ) = (4 * r) / M) ∧ ((c.2.2.2 : ℤ) = (5 * r) / M) := by
  have hd_eq : ∀ (k : ℤ) (a : ℕ), (a : ℤ) * M ≤ k * r → k * r < ((a : ℤ) + 1) * M →
      (k * r / M).toNat = a := by
    intro k a h1 h2
    have hlo : (a : ℤ) ≤ k * r / M := (Int.le_ediv_iff_mul_le hM).mpr h1
    have hhi : k * r / M < (a : ℤ) + 1 := (Int.ediv_lt_iff_lt_mul hM).mpr h2
    omega
  have hc1 : (((2 * r) / M).toNat : ℤ) = (2 * r) / M :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (le_of_lt hM))
  have hc2 : (((3 * r) / M).toNat : ℤ) = (3 * r) / M :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (le_of_lt hM))
  have hc3 : (((4 * r) / M).toNat : ℤ) = (4 * r) / M :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (le_of_lt hM))
  have hc4 : (((5 * r) / M).toNat : ℤ) = (5 * r) / M :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (le_of_lt hM))
  refine ⟨?_, hc1, hc2, hc3, hc4⟩
  dsimp only [carryList7]
  by_cases h51 : 5 * r < M
  · have e2 := hd_eq 2 0 (by omega) (by omega)
    have e3 := hd_eq 3 0 (by omega) (by omega)
    have e4 := hd_eq 4 0 (by omega) (by omega)
    have e5 := hd_eq 5 0 (by omega) (by omega)
    simp [e2, e3, e4, e5]
  · by_cases h41 : 4 * r < M
    · have e2 := hd_eq 2 0 (by omega) (by omega)
      have e3 := hd_eq 3 0 (by omega) (by omega)
      have e4 := hd_eq 4 0 (by omega) (by omega)
      have e5 := hd_eq 5 1 (by omega) (by omega)
      simp [e2, e3, e4, e5]
    · by_cases h31 : 3 * r < M
      · have e2 := hd_eq 2 0 (by omega) (by omega)
        have e3 := hd_eq 3 0 (by omega) (by omega)
        have e4 := hd_eq 4 1 (by omega) (by omega)
        have e5 := hd_eq 5 1 (by omega) (by omega)
        simp [e2, e3, e4, e5]
      · by_cases h52 : 5 * r < 2 * M
        · have e2 := hd_eq 2 0 (by omega) (by omega)
          have e3 := hd_eq 3 1 (by omega) (by omega)
          have e4 := hd_eq 4 1 (by omega) (by omega)
          have e5 := hd_eq 5 1 (by omega) (by omega)
          simp [e2, e3, e4, e5]
        · by_cases h21 : 2 * r < M
          · have e2 := hd_eq 2 0 (by omega) (by omega)
            have e3 := hd_eq 3 1 (by omega) (by omega)
            have e4 := hd_eq 4 1 (by omega) (by omega)
            have e5 := hd_eq 5 2 (by omega) (by omega)
            simp [e2, e3, e4, e5]
          · by_cases h53 : 5 * r < 3 * M
            · have e2 := hd_eq 2 1 (by omega) (by omega)
              have e3 := hd_eq 3 1 (by omega) (by omega)
              have e4 := hd_eq 4 2 (by omega) (by omega)
              have e5 := hd_eq 5 2 (by omega) (by omega)
              simp [e2, e3, e4, e5]
            · by_cases h32 : 3 * r < 2 * M
              · have e2 := hd_eq 2 1 (by omega) (by omega)
                have e3 := hd_eq 3 1 (by omega) (by omega)
                have e4 := hd_eq 4 2 (by omega) (by omega)
                have e5 := hd_eq 5 3 (by omega) (by omega)
                simp [e2, e3, e4, e5]
              · by_cases h43 : 4 * r < 3 * M
                · have e2 := hd_eq 2 1 (by omega) (by omega)
                  have e3 := hd_eq 3 2 (by omega) (by omega)
                  have e4 := hd_eq 4 2 (by omega) (by omega)
                  have e5 := hd_eq 5 3 (by omega) (by omega)
                  simp [e2, e3, e4, e5]
                · by_cases h54 : 5 * r < 4 * M
                  · have e2 := hd_eq 2 1 (by omega) (by omega)
                    have e3 := hd_eq 3 2 (by omega) (by omega)
                    have e4 := hd_eq 4 3 (by omega) (by omega)
                    have e5 := hd_eq 5 3 (by omega) (by omega)
                    simp [e2, e3, e4, e5]
                  · have e2 := hd_eq 2 1 (by omega) (by omega)
                    have e3 := hd_eq 3 2 (by omega) (by omega)
                    have e4 := hd_eq 4 3 (by omega) (by omega)
                    have e5 := hd_eq 5 4 (by omega) (by omega)
                    simp [e2, e3, e4, e5]

def inArc7 (s L : ℕ) (x : ZMod 7) : Bool :=
  (List.range L).any (fun i => x == ((s + i : ℕ) : ZMod 7))

def hasArc7 (L : ℕ) (xs : List (ZMod 7)) : Bool :=
  (List.range 7).any (fun s => xs.all (fun x => inArc7 s L x))

lemma sec5_compress4_aux (c1 c2 c3 c4 : ℕ × ℕ × ℕ × ℕ)
    (hc1 : c1 ∈ carryList7) (hc2 : c2 ∈ carryList7)
    (hc3 : c3 ∈ carryList7) (hc4 : c4 ∈ carryList7) :
    hasArc7 5 [3 * (0 : ZMod 7) + c1.2.1, 3 * 2 + c2.2.1, 3 * 4 + c3.2.1, 3 * 6 + c4.2.1] = true ∨
    hasArc7 5 [4 * (0 : ZMod 7) + c1.2.2.1, 4 * 2 + c2.2.2.1,
      4 * 4 + c3.2.2.1, 4 * 6 + c4.2.2.1] = true := by
  have h1 : (c1.2.1, c1.2.2.1) ∈ ([(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)] : List _) := by
    simp only [carryList7, List.mem_cons, List.not_mem_nil, or_false] at hc1
    rcases hc1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h2 : (c2.2.1, c2.2.2.1) ∈ ([(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)] : List _) := by
    simp only [carryList7, List.mem_cons, List.not_mem_nil, or_false] at hc2
    rcases hc2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h3 : (c3.2.1, c3.2.2.1) ∈ ([(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)] : List _) := by
    simp only [carryList7, List.mem_cons, List.not_mem_nil, or_false] at hc3
    rcases hc3 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h4 : (c4.2.1, c4.2.2.1) ∈ ([(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)] : List _) := by
    simp only [carryList7, List.mem_cons, List.not_mem_nil, or_false] at hc4
    rcases hc4 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  generalize c1.2.1 = a1, c1.2.2.1 = b1 at h1 ⊢
  generalize c2.2.1 = a2, c2.2.2.1 = b2 at h2 ⊢
  generalize c3.2.1 = a3, c3.2.2.1 = b3 at h3 ⊢
  generalize c4.2.1 = a4, c4.2.2.1 = b4 at h4 ⊢
  have hall : ([(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)] : List (ℕ × ℕ)).all (fun p1 =>
      ([(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)] : List (ℕ × ℕ)).all (fun p2 =>
      ([(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)] : List (ℕ × ℕ)).all (fun p3 =>
      ([(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)] : List (ℕ × ℕ)).all (fun p4 =>
        hasArc7 5 [3 * (0 : ZMod 7) + p1.1, 3 * 2 + p2.1, 3 * 4 + p3.1, 3 * 6 + p4.1] ||
        hasArc7 5 [4 * (0 : ZMod 7) + p1.2, 4 * 2 + p2.2, 4 * 4 + p3.2, 4 * 6 + p4.2])))) = true :=
          by
    decide
  simp only [List.all_eq_true, Bool.or_eq_true] at hall
  exact hall (a1, b1) h1 (a2, b2) h2 (a3, b3) h3 (a4, b4) h4

lemma sec5_compress3_aux :
    (carryList7.all fun c1 => carryList7.all fun c2 => carryList7.all fun c3 =>
      (hasArc7 4 [2 * (0 : ZMod 7) + c1.1, 2 * 1 + c2.1, 2 * 4 + c3.1] ||
       hasArc7 4 [3 * (0 : ZMod 7) + c1.2.1, 3 * 1 + c2.2.1, 3 * 4 + c3.2.1] ||
       hasArc7 4 [4 * (0 : ZMod 7) + c1.2.2.1, 4 * 1 + c2.2.2.1, 4 * 4 + c3.2.2.1]) &&
      (hasArc7 4 [2 * (0 : ZMod 7) + c1.1, 2 * 2 + c2.1, 2 * 4 + c3.1] ||
       hasArc7 4 [3 * (0 : ZMod 7) + c1.2.1, 3 * 2 + c2.2.1, 3 * 4 + c3.2.1] ||
       hasArc7 4 [4 * (0 : ZMod 7) + c1.2.2.1, 4 * 2 + c2.2.2.1, 4 * 4 + c3.2.2.1])) = true := by
  decide

lemma sec5_compress2_aux :
    (carryList7.all fun c1 => carryList7.all fun c2 =>
      (hasArc7 2 [2 * (0 : ZMod 7) + c1.1, 2 * 2 + c2.1] ||
       hasArc7 2 [3 * (0 : ZMod 7) + c1.2.1, 3 * 2 + c2.2.1] ||
       hasArc7 2 [4 * (0 : ZMod 7) + c1.2.2.1, 4 * 2 + c2.2.2.1] ||
       hasArc7 2 [5 * (0 : ZMod 7) + c1.2.2.2, 5 * 2 + c2.2.2.2]) &&
      (hasArc7 2 [2 * (0 : ZMod 7) + c1.1, 2 * 3 + c2.1] ||
       hasArc7 2 [3 * (0 : ZMod 7) + c1.2.1, 3 * 3 + c2.2.1] ||
       hasArc7 2 [4 * (0 : ZMod 7) + c1.2.2.1, 4 * 3 + c2.2.2.1] ||
       hasArc7 2 [5 * (0 : ZMod 7) + c1.2.2.2, 5 * 3 + c2.2.2.2])) = true := by
  decide

lemma zmod7_not_arc5 (q1 q2 q3 q4 : ZMod 7) (h : hasArc7 5 [q1, q2, q3, q4] = false) :
    ∃ s : ZMod 7, ({q1, q2, q3, q4} : Finset (ZMod 7)) = {s, s + 2, s + 4, s + 6} := by
  revert q1 q2 q3 q4 h; decide

lemma zmod7_not_arc4 (q1 q2 q3 : ZMod 7) (h : hasArc7 4 [q1, q2, q3] = false) :
    ∃ s : ZMod 7, ({q1, q2, q3} : Finset (ZMod 7)) = {s, s + 1, s + 4} ∨
      ({q1, q2, q3} : Finset (ZMod 7)) = {s, s + 2, s + 4} := by
  revert q1 q2 q3 h; decide

lemma zmod7_not_arc2 (q1 q2 : ZMod 7) (h : hasArc7 2 [q1, q2] = false) :
    ∃ s : ZMod 7, ({q1, q2} : Finset (ZMod 7)) = {s, s + 2} ∨
      ({q1, q2} : Finset (ZMod 7)) = {s, s + 3} := by
  revert q1 q2 h; decide

def allZMod7 : List (ZMod 7) := [0, 1, 2, 3, 4, 5, 6]

lemma mem_allZMod7 (x : ZMod 7) : x ∈ allZMod7 := by
  have h : allZMod7.contains x = true := by revert x; decide
  exact List.contains_iff_mem.mp h

def hasShift7 (A1 A2 A4 : Finset (ZMod 7)) : Prop :=
  ∃ k : ZMod 7,
    (∀ a ∈ A1, a + k ≠ 0 ∧ a + k ≠ (-1 : ZMod 7)) ∧
    (∀ b ∈ A2, b + 2 * k ≠ 0 ∧ b + 2 * k ≠ (-1 : ZMod 7)) ∧
    (∀ c ∈ A4, c + 4 * k ≠ 0 ∧ c + 4 * k ≠ (-1 : ZMod 7))

def hasShift7b (L1 L2 L4 : List (ZMod 7)) : Bool :=
  allZMod7.any (fun k =>
    L1.all (fun a => a + k != 0 && a + k != (-1 : ZMod 7)) &&
    L2.all (fun b => b + 2 * k != 0 && b + 2 * k != (-1 : ZMod 7)) &&
    L4.all (fun c => c + 4 * k != 0 && c + 4 * k != (-1 : ZMod 7)))

lemma hasShift7_of_bool {A1 A2 A4 : Finset (ZMod 7)} {L1 L2 L4 : List (ZMod 7)}
    (h1 : ∀ a ∈ A1, a ∈ L1) (h2 : ∀ b ∈ A2, b ∈ L2) (h4 : ∀ c ∈ A4, c ∈ L4)
    (hb : hasShift7b L1 L2 L4 = true) : hasShift7 A1 A2 A4 := by
  unfold hasShift7b at hb
  simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hb
  obtain ⟨k, _, ⟨⟨hk1, hk2⟩, hk4⟩⟩ := hb
  exact ⟨k, fun a ha => hk1 a (h1 a ha), fun b hb' => hk2 b (h2 b hb'),
    fun c hc => hk4 c (h4 c hc)⟩

lemma hasShift7_mono {A1 A2 A4 B1 B2 B4 : Finset (ZMod 7)}
    (h1 : A1 ⊆ B1) (h2 : A2 ⊆ B2) (h4 : A4 ⊆ B4) (h : hasShift7 B1 B2 B4) :
    hasShift7 A1 A2 A4 := by
  obtain ⟨k, hk1, hk2, hk4⟩ := h
  exact ⟨k, fun a ha => hk1 a (h1 ha), fun b hb => hk2 b (h2 hb), fun c hc => hk4 c (h4 hc)⟩

lemma shift7_L5 (s1 : ZMod 7) :
    hasShift7 {s1, s1 + 1, s1 + 2, s1 + 3, s1 + 4} ∅ ∅ := by
  have h : allZMod7.all (fun a =>
      hasShift7b [a, a + 1, a + 2, a + 3, a + 4] [] []) = true := by decide
  rw [List.all_eq_true] at h
  refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2, s1 + 3, s1 + 4]) (L2 := []) (L4 := [])
    ?_ ?_ ?_ (h s1 (mem_allZMod7 s1)) <;> simp

lemma shift7_L4_1 (s1 b : ZMod 7) :
    hasShift7 {s1, s1 + 1, s1 + 2, s1 + 3} {b} ∅ ∧
    hasShift7 {s1, s1 + 1, s1 + 2, s1 + 3} ∅ {b} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x =>
      hasShift7b [a, a + 1, a + 2, a + 3] [x] [] &&
      hasShift7b [a, a + 1, a + 2, a + 3] [] [x])) = true := by decide
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h s1 (mem_allZMod7 s1) b (mem_allZMod7 b)
  constructor
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2, s1 + 3]) (L2 := [b]) (L4 := [])
      ?_ ?_ ?_ h1 <;> simp
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2, s1 + 3]) (L2 := []) (L4 := [b])
      ?_ ?_ ?_ h2 <;> simp

lemma shift7_L2_22 (s1 b c : ZMod 7) :
    hasShift7 {s1, s1 + 1} {b, c} ∅ ∧
    hasShift7 {s1, s1 + 1} {b} {c} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x => allZMod7.all (fun y =>
      hasShift7b [a, a + 1] [x, y] [] &&
      hasShift7b [a, a + 1] [x] [y]))) = true := by decide
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h s1 (mem_allZMod7 s1) b (mem_allZMod7 b) c (mem_allZMod7 c)
  constructor
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1]) (L2 := [b, c]) (L4 := [])
      ?_ ?_ ?_ h1 <;> simp
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1]) (L2 := [b]) (L4 := [c])
      ?_ ?_ ?_ h2 <;> simp

lemma shift7_L3_2 (s1 s2 : ZMod 7) :
    hasShift7 {s1, s1 + 1, s1 + 2} {s2, s2 + 1} ∅ ∧
    hasShift7 {s1, s1 + 1, s1 + 2} ∅ {s2, s2 + 1} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x =>
      hasShift7b [a, a + 1, a + 2] [x, x + 1] [] &&
      hasShift7b [a, a + 1, a + 2] [] [x, x + 1])) = true := by decide
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h s1 (mem_allZMod7 s1) s2 (mem_allZMod7 s2)
  constructor
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2]) (L2 := [s2, s2 + 1]) (L4 := [])
      ?_ ?_ ?_ h1 <;> simp
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2]) (L2 := []) (L4 := [s2, s2 + 1])
      ?_ ?_ ?_ h2 <;> simp

lemma shift7_L3_1_1 (s1 b c : ZMod 7) (hbc : 2 * b - c ≠ 2 ∧ 2 * b - c ≠ 4) :
    hasShift7 {s1, s1 + 1, s1 + 2} {b} {c} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x => allZMod7.all (fun y =>
      (2 * x - y == 2 || 2 * x - y == 4) ||
      hasShift7b [a, a + 1, a + 2] [x] [y]))) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h s1 (mem_allZMod7 s1) b (mem_allZMod7 b) c (mem_allZMod7 c) with (hbad | hbad) | hok
  · exact (hbc.1 hbad).elim
  · exact (hbc.2 hbad).elim
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2]) (L2 := [b]) (L4 := [c])
      ?_ ?_ ?_ hok <;> simp

lemma shift7_L2_2_1 (s1 s2 c : ZMod 7) :
    hasShift7 {s1, s1 + 1} {s2, s2 + 1} {c} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x => allZMod7.all (fun y =>
      hasShift7b [a, a + 1] [x, x + 1] [y]))) = true := by decide
  simp only [List.all_eq_true] at h
  refine hasShift7_of_bool (L1 := [s1, s1 + 1]) (L2 := [s2, s2 + 1]) (L4 := [c])
    ?_ ?_ ?_ (h s1 (mem_allZMod7 s1) s2 (mem_allZMod7 s2) c (mem_allZMod7 c)) <;> simp

lemma shift7_L5_0_1 (s1 c : ZMod 7) (hsc : 2 * c - s1 ≠ 4 ∧ 2 * c - s1 ≠ 6) :
    hasShift7 {s1, s1 + 1, s1 + 2, s1 + 3, s1 + 4} ∅ {c} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun y =>
      (2 * y - a == 4 || 2 * y - a == 6) ||
      hasShift7b [a, a + 1, a + 2, a + 3, a + 4] [] [y])) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h s1 (mem_allZMod7 s1) c (mem_allZMod7 c) with (hbad | hbad) | hok
  · exact (hsc.1 hbad).elim
  · exact (hsc.2 hbad).elim
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2, s1 + 3, s1 + 4]) (L2 := []) (L4 := [c])
      ?_ ?_ ?_ hok <;> simp

lemma shift7_L5_1_0 (s1 b : ZMod 7) (hsb : 2 * s1 - b ≠ 2 ∧ 2 * s1 - b ≠ 3) :
    hasShift7 {s1, s1 + 1, s1 + 2, s1 + 3, s1 + 4} {b} ∅ := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x =>
      (2 * a - x == 2 || 2 * a - x == 3) ||
      hasShift7b [a, a + 1, a + 2, a + 3, a + 4] [x] [])) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h s1 (mem_allZMod7 s1) b (mem_allZMod7 b) with (hbad | hbad) | hok
  · exact (hsb.1 hbad).elim
  · exact (hsb.2 hbad).elim
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2, s1 + 3, s1 + 4]) (L2 := [b]) (L4 := [])
      ?_ ?_ ?_ hok <;> simp

lemma shift7_L4_0_2 (s1 s4 : ZMod 7) :
    hasShift7 {s1, s1 + 1, s1 + 2, s1 + 3} ∅ {s4, s4 + 1} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun y =>
      hasShift7b [a, a + 1, a + 2, a + 3] [] [y, y + 1])) = true := by decide
  simp only [List.all_eq_true] at h
  refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2, s1 + 3]) (L2 := []) (L4 := [s4, s4 + 1])
    ?_ ?_ ?_ (h s1 (mem_allZMod7 s1) s4 (mem_allZMod7 s4)) <;> simp

lemma shift7_L4_2_0 (s1 s2 : ZMod 7) (hs : 2 * s1 - s2 ≠ 4) :
    hasShift7 {s1, s1 + 1, s1 + 2, s1 + 3} {s2, s2 + 1} ∅ := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x =>
      (2 * a - x == 4) ||
      hasShift7b [a, a + 1, a + 2, a + 3] [x, x + 1] [])) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h s1 (mem_allZMod7 s1) s2 (mem_allZMod7 s2) with hbad | hok
  · exact (hs hbad).elim
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2, s1 + 3]) (L2 := [s2, s2 + 1]) (L4 := [])
      ?_ ?_ ?_ hok <;> simp

lemma shift7_L3_3 (s1 s2 : ZMod 7) :
    hasShift7 {s1, s1 + 1, s1 + 2} {s2, s2 + 1, s2 + 2} ∅ ∧
    hasShift7 {s1, s1 + 1, s1 + 2} ∅ {s2, s2 + 1, s2 + 2} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x =>
      hasShift7b [a, a + 1, a + 2] [x, x + 1, x + 2] [] &&
      hasShift7b [a, a + 1, a + 2] [] [x, x + 1, x + 2])) = true := by decide
  simp only [List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h s1 (mem_allZMod7 s1) s2 (mem_allZMod7 s2)
  constructor
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2]) (L2 := [s2, s2 + 1, s2 + 2]) (L4 := [])
      ?_ ?_ ?_ h1 <;> simp
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2]) (L2 := []) (L4 := [s2, s2 + 1, s2 + 2])
      ?_ ?_ ?_ h2 <;> simp

lemma shift7_L3_two2 (s1 b1 b2 : ZMod 7) :
    hasShift7 {s1, s1 + 1, s1 + 2} {b1, b2} ∅ := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x => allZMod7.all (fun y =>
      hasShift7b [a, a + 1, a + 2] [x, y] []))) = true := by decide
  simp only [List.all_eq_true] at h
  refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2]) (L2 := [b1, b2]) (L4 := [])
    ?_ ?_ ?_ (h s1 (mem_allZMod7 s1) b1 (mem_allZMod7 b1) b2 (mem_allZMod7 b2)) <;> simp

lemma shift7_L4_two2 (s1 b1 b2 : ZMod 7)
    (hs : 2 * s1 - b1 = 0 ∨ 2 * s1 - b1 = 1 ∨ 2 * s1 - b1 = 6) :
    hasShift7 {s1, s1 + 1, s1 + 2, s1 + 3} {b1, b2} ∅ := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x => allZMod7.all (fun y =>
      !(2 * a - x == 0 || 2 * a - x == 1 || 2 * a - x == 6) ||
      hasShift7b [a, a + 1, a + 2, a + 3] [x, y] []))) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  rcases h s1 (mem_allZMod7 s1) b1 (mem_allZMod7 b1) b2 (mem_allZMod7 b2) with hbad | hok
  · rcases hs with h0 | h1 | h6
    · exact (hbad.1.1 h0).elim
    · exact (hbad.1.2 h1).elim
    · exact (hbad.2 h6).elim
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2, s1 + 3]) (L2 := [b1, b2]) (L4 := [])
      ?_ ?_ ?_ hok <;> simp

def badPairs63 : List (ZMod 7 × ZMod 7) :=
  [(2, 4), (2, 5), (3, 2), (3, 3), (4, 3), (4, 4), (5, 1), (5, 2)]

lemma shift7_63_hm (s1 b c : ZMod 7)
    (hbad : (2 * s1 - b, 2 * b - c) ∉ badPairs63) :
    hasShift7 {s1, s1 + 1, s1 + 3} {b} {c} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x => allZMod7.all (fun y =>
      badPairs63.contains (2 * a - x, 2 * x - y) ||
      hasShift7b [a, a + 1, a + 3] [x] [y]))) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h s1 (mem_allZMod7 s1) b (mem_allZMod7 b) c (mem_allZMod7 c) with hm | hok
  · exact (hbad hm).elim
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 3]) (L2 := [b]) (L4 := [c])
      ?_ ?_ ?_ hok <;> simp

lemma shift7_65_hm (s1 c : ZMod 7) (hsc : 2 * (c + 4) - s1 ≠ 4 ∧ 2 * (c + 4) - s1 ≠ 5) :
    hasShift7 {s1, s1 + 1, s1 + 2} ∅ {c, c + 4} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun y =>
      (2 * (y + 4) - a == 4 || 2 * (y + 4) - a == 5) ||
      hasShift7b [a, a + 1, a + 2] [] [y, y + 4])) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h s1 (mem_allZMod7 s1) c (mem_allZMod7 c) with (hbad | hbad) | hok
  · exact (hsc.1 hbad).elim
  · exact (hsc.2 hbad).elim
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1, s1 + 2]) (L2 := []) (L4 := [c, c + 4])
      ?_ ?_ ?_ hok <;> simp

lemma shift7_65_hm_x2 (s1 c : ZMod 7) (hsc : 2 * (c + 1) - s1 = 3) :
    hasShift7 {s1, s1 + 2, s1 + 4} ∅ {c, c + 1} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun y =>
      (2 * (y + 1) - a != 3) ||
      hasShift7b [a, a + 2, a + 4] [] [y, y + 1])) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  rcases h s1 (mem_allZMod7 s1) c (mem_allZMod7 c) with hbad | hok
  · exact (hbad hsc).elim
  · refine hasShift7_of_bool (L1 := [s1, s1 + 2, s1 + 4]) (L2 := []) (L4 := [c, c + 1])
      ?_ ?_ ?_ hok <;> simp

def badPairs66a : List (ZMod 7 × ZMod 7) :=
  [(4, 2), (4, 4), (5, 4), (6, 4), (6, 6)]

lemma shift7_66a (s1 b c : ZMod 7)
    (hbad : (2 * s1 - b, 2 * c - s1) ∉ badPairs66a) :
    hasShift7 {s1, s1 + 2} {b, b + 1} {c} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x => allZMod7.all (fun y =>
      badPairs66a.contains (2 * a - x, 2 * y - a) ||
      hasShift7b [a, a + 2] [x, x + 1] [y]))) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h s1 (mem_allZMod7 s1) b (mem_allZMod7 b) c (mem_allZMod7 c) with hm | hok
  · exact (hbad hm).elim
  · refine hasShift7_of_bool (L1 := [s1, s1 + 2]) (L2 := [b, b + 1]) (L4 := [c])
      ?_ ?_ ?_ hok <;> simp

lemma shift7_66b (s1 s2 c : ZMod 7) (hs : 2 * s1 - s2 ≠ 2 ∧ 2 * s1 - s2 ≠ 4) :
    hasShift7 {s1, s1 + 1} {s2, s2 + 2} {c} := by
  have h : allZMod7.all (fun a => allZMod7.all (fun x => allZMod7.all (fun y =>
      (2 * a - x == 2 || 2 * a - x == 4) ||
      hasShift7b [a, a + 1] [x, x + 2] [y]))) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h s1 (mem_allZMod7 s1) s2 (mem_allZMod7 s2) c (mem_allZMod7 c) with (hbad | hbad) | hok
  · exact (hs.1 hbad).elim
  · exact (hs.2 hbad).elim
  · refine hasShift7_of_bool (L1 := [s1, s1 + 1]) (L2 := [s2, s2 + 2]) (L4 := [c])
      ?_ ?_ ?_ hok <;> simp

lemma finish_from_hasShift7_unit {m : ℕ} (hm : 1 ≤ m) {c : ZMod 7} (hc : c ≠ 0)
    {A : Finset ℤ} {B1 B2 B4 : Finset (ZMod 7)}
    (hA : ∀ x ∈ A, v7 x = 0 ∧
      ((r7 x = c ∧ q7 m x ∈ B1) ∨ (r7 x = 2 * c ∧ q7 m x ∈ B2) ∨
       (r7 x = 4 * c ∧ q7 m x ∈ B4)))
    (hs : hasShift7 B1 B2 B4) :
    ∃ k : ℤ, ∀ x ∈ A,
      q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * x) ≠ 0 ∧
      q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * x) ≠ (-1 : ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨prime7⟩
  obtain ⟨k0, hk1, hk2, hk4⟩ := hs
  let kz : ZMod 7 := c⁻¹ * k0
  refine ⟨(kz.val : ℤ), fun x hx => ?_⟩
  obtain ⟨hvx, hrc⟩ := hA x hx
  have hcast : ((kz.val : ℤ) : ZMod 7) = kz := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hq : q7 m ((1 + (kz.val : ℤ) * ((7 ^ m : ℕ) : ℤ)) * x) = q7 m x + kz * r7 x := by
    have h1 := qval_mul_lambda_eq (p := 7) (m := m) (j := 0) (by norm_num) (by omega)
      (kz.val : ℤ) hvx
    simp only [Nat.sub_zero] at h1
    change q7 m _ = q7 m x + ((kz.val : ℤ) : ZMod 7) * r7 x at h1
    rw [hcast] at h1
    exact h1
  rw [hq]
  rcases hrc with ⟨hr, hqB⟩ | ⟨hr, hqB⟩ | ⟨hr, hqB⟩
  · rw [hr]
    have heq : kz * c = k0 := by dsimp [kz]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [heq]; exact hk1 _ hqB
  · rw [hr]
    have heq : kz * (2 * c) = 2 * k0 := by
      dsimp [kz]; rw [mul_comm 2 c, ← mul_assoc, mul_comm (c⁻¹ * k0) c, ← mul_assoc,
        mul_inv_cancel₀ hc, one_mul]; ring
    rw [heq]; exact hk2 _ hqB
  · rw [hr]
    have heq : kz * (4 * c) = 4 * k0 := by
      dsimp [kz]; rw [mul_comm 4 c, ← mul_assoc, mul_comm (c⁻¹ * k0) c, ← mul_assoc,
        mul_inv_cancel₀ hc, one_mul]; ring
    rw [heq]; exact hk4 _ hqB

lemma hasArc7_shift (L : ℕ) (sh : ZMod 7) (xs : List (ZMod 7)) :
    hasArc7 L (xs.map (fun x => sh + x)) = hasArc7 L xs := by
  have hin : ∀ (s : ℕ) (x : ZMod 7),
      inArc7 ((s + sh.val) % 7) L (sh + x) = inArc7 s L x := by
    intro s x
    unfold inArc7
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
    constructor <;> rintro ⟨i, hi, heq⟩ <;> refine ⟨i, hi, ?_⟩
    · have hmod : ((((s + sh.val) % 7 + i : ℕ) : ZMod 7)) = sh + ((s + i : ℕ) : ZMod 7) := by
        push_cast
        have h1 : (((s + sh.val) % 7 : ℕ) : ZMod 7) = ((s + sh.val : ℕ) : ZMod 7) := by
          rw [ZMod.natCast_mod]
        rw [h1]; push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hmod] at heq; exact add_left_cancel heq
    · have hmod : ((((s + sh.val) % 7 + i : ℕ) : ZMod 7)) = sh + ((s + i : ℕ) : ZMod 7) := by
        push_cast
        have h1 : (((s + sh.val) % 7 : ℕ) : ZMod 7) = ((s + sh.val : ℕ) : ZMod 7) := by
          rw [ZMod.natCast_mod]
        rw [h1]; push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hmod, heq]
  apply Bool.eq_iff_iff.mpr
  unfold hasArc7
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true, List.mem_map]
  constructor
  · rintro ⟨s, hs, hall⟩
    refine ⟨(s + (7 - sh.val)) % 7, Nat.mod_lt _ (by omega), fun x hx => ?_⟩
    have h1 := hall (sh + x) ⟨x, hx, rfl⟩
    have h2 := hin ((s + (7 - sh.val)) % 7) x
    have h3 : ((s + (7 - sh.val)) % 7 + sh.val) % 7 = s := by
      have hsv : sh.val < 7 := ZMod.val_lt sh
      have : (s + (7 - sh.val)) % 7 + sh.val ≡ s [MOD 7] := by
        calc (s + (7 - sh.val)) % 7 + sh.val
            ≡ (s + (7 - sh.val)) + sh.val [MOD 7] :=
              Nat.ModEq.add_right sh.val (Nat.mod_modEq _ 7)
          _ = s + 7 := by omega
          _ ≡ s [MOD 7] := by simp [Nat.ModEq]
      rw [Nat.ModEq] at this
      rw [this, Nat.mod_eq_of_lt hs]
    rw [h3] at h2
    exact h2.symm.trans h1
  · rintro ⟨s, hs, hall⟩
    refine ⟨(s + sh.val) % 7, Nat.mod_lt _ (by omega), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [hin s x]
    exact hall x hx

lemma hasArc7_5_mem {xs : List (ZMod 7)} (h : hasArc7 5 xs = true) :
    ∃ s : ZMod 7, ∀ x ∈ xs, x ∈ ({s, s + 1, s + 2, s + 3, s + 4} : Finset (ZMod 7)) := by
  unfold hasArc7 inArc7 at h
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨s, _, hs⟩ := h
  refine ⟨(s : ZMod 7), fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hs x hx
  interval_cases i <;> simp [Nat.cast_add]

lemma hasArc7_4_mem {xs : List (ZMod 7)} (h : hasArc7 4 xs = true) :
    ∃ s : ZMod 7, ∀ x ∈ xs, x ∈ ({s, s + 1, s + 2, s + 3} : Finset (ZMod 7)) := by
  unfold hasArc7 inArc7 at h
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨s, _, hs⟩ := h
  refine ⟨(s : ZMod 7), fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hs x hx
  interval_cases i <;> simp [Nat.cast_add]

lemma hasArc7_2_mem {xs : List (ZMod 7)} (h : hasArc7 2 xs = true) :
    ∃ s : ZMod 7, ∀ x ∈ xs, x ∈ ({s, s + 1} : Finset (ZMod 7)) := by
  unfold hasArc7 inArc7 at h
  simp only [List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨s, _, hs⟩ := h
  refine ⟨(s : ZMod 7), fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hs x hx
  interval_cases i <;> simp [Nat.cast_add]

lemma finset_card_le_4_list {α : Type*} [DecidableEq α] {S : Finset α} (hcard : S.card ≤ 4)
    (hne : S.Nonempty) :
    ∃ a b c d : α, ∀ x, x ∈ S ↔ x ∈ ({a, b, c, d} : Finset α) := by
  obtain ⟨x0, hx0⟩ := hne
  have hl : S.toList.length ≤ 4 := by simpa [Finset.length_toList] using hcard
  have hmem : ∀ x, x ∈ S ↔ x ∈ S.toList := fun x => (Finset.mem_toList).symm
  match hL : S.toList with
  | [] =>
    have := (hmem x0).mp hx0; rw [hL] at this; simp at this
  | [a] =>
    refine ⟨a, a, a, a, fun x => ?_⟩; rw [hmem, hL]; simp
  | [a, b] =>
    refine ⟨a, b, a, a, fun x => ?_⟩; rw [hmem, hL]; simp only [List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton]; tauto
  | [a, b, c] =>
    refine ⟨a, b, c, a, fun x => ?_⟩; rw [hmem, hL]; simp only [List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton]; tauto
  | [a, b, c, d] =>
    refine ⟨a, b, c, d, fun x => ?_⟩; rw [hmem, hL]; simp
  | a :: b :: c :: d :: e :: rest =>
    rw [hL] at hl; simp at hl; omega

lemma finset_card_le_3_list {α : Type*} [DecidableEq α] {S : Finset α} (hcard : S.card ≤ 3)
    (hne : S.Nonempty) :
    ∃ a b c : α, ∀ x, x ∈ S ↔ x ∈ ({a, b, c} : Finset α) := by
  obtain ⟨x0, hx0⟩ := hne
  have hl : S.toList.length ≤ 3 := by simpa [Finset.length_toList] using hcard
  have hmem : ∀ x, x ∈ S ↔ x ∈ S.toList := fun x => (Finset.mem_toList).symm
  match hL : S.toList with
  | [] =>
    have := (hmem x0).mp hx0; rw [hL] at this; simp at this
  | [a] =>
    refine ⟨a, a, a, fun x => ?_⟩; rw [hmem, hL]; simp
  | [a, b] =>
    refine ⟨a, b, a, fun x => ?_⟩; rw [hmem, hL]; simp only [List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_insert, Finset.mem_singleton]; tauto
  | [a, b, c] =>
    refine ⟨a, b, c, fun x => ?_⟩; rw [hmem, hL]; simp
  | a :: b :: c :: d :: rest =>
    rw [hL] at hl; simp at hl; omega

lemma finset_card_le_2_list {α : Type*} [DecidableEq α] {S : Finset α} (hcard : S.card ≤ 2)
    (hne : S.Nonempty) :
    ∃ a b : α, ∀ x, x ∈ S ↔ x ∈ ({a, b} : Finset α) := by
  obtain ⟨x0, hx0⟩ := hne
  have hl : S.toList.length ≤ 2 := by simpa [Finset.length_toList] using hcard
  have hmem : ∀ x, x ∈ S ↔ x ∈ S.toList := fun x => (Finset.mem_toList).symm
  match hL : S.toList with
  | [] =>
    have := (hmem x0).mp hx0; rw [hL] at this; simp at this
  | [a] =>
    refine ⟨a, a, fun x => ?_⟩; rw [hmem, hL]; simp
  | [a, b] =>
    refine ⟨a, b, fun x => ?_⟩; rw [hmem, hL]; simp
  | a :: b :: c :: rest =>
    rw [hL] at hl; simp at hl

lemma mul_small_q7_carry {m : ℕ} (s : ℕ) (x : ℤ) :
    q7 m ((s : ℤ) * x) =
      (s : ZMod 7) * q7 m x +
        ((((s : ℤ) * (x % ((7 ^ m : ℕ) : ℤ))) / ((7 ^ m : ℕ) : ℤ)) : ZMod 7) := by
  have h := qval_mul_small_carry (p := 7) (m := m) (by norm_num) s x
  unfold q7
  simpa using h

lemma q7_mul2 (m : ℕ) (x : ℤ) :
    q7 m (2 * x) = 2 * q7 m x + (((2 * (x % ((7 ^ m : ℕ) : ℤ))) / ((7 ^ m : ℕ) : ℤ)) : ZMod 7) := by
  simpa using mul_small_q7_carry (m := m) 2 x

lemma q7_mul3 (m : ℕ) (x : ℤ) :
    q7 m (3 * x) = 3 * q7 m x + (((3 * (x % ((7 ^ m : ℕ) : ℤ))) / ((7 ^ m : ℕ) : ℤ)) : ZMod 7) := by
  simpa using mul_small_q7_carry (m := m) 3 x

lemma q7_mul4 (m : ℕ) (x : ℤ) :
    q7 m (4 * x) = 4 * q7 m x + (((4 * (x % ((7 ^ m : ℕ) : ℤ))) / ((7 ^ m : ℕ) : ℤ)) : ZMod 7) := by
  simpa using mul_small_q7_carry (m := m) 4 x

lemma q7_mul5 (m : ℕ) (x : ℤ) :
    q7 m (5 * x) = 5 * q7 m x + (((5 * (x % ((7 ^ m : ℕ) : ℤ))) / ((7 ^ m : ℕ) : ℤ)) : ZMod 7) := by
  simpa using mul_small_q7_carry (m := m) 5 x

lemma ne_zero_of_not_dvd7 {x : ℤ} (hx : ¬ (7 : ℤ) ∣ x) : x ≠ 0 :=
  fun h0 => hx (h0 ▸ dvd_zero 7)

lemma v7_eq_zero_of_not_dvd {x : ℤ} (hx : ¬ (7 : ℤ) ∣ x) : v7 x = 0 := by
  by_contra hne
  have h1 : 1 ≤ v7 x := by omega
  have hd : ((7 ^ 1 : ℕ) : ℤ) ∣ x := (le_pval_iff prime7 (ne_zero_of_not_dvd7 hx)).mp h1
  exact hx (by simpa using hd)

lemma sec5_mul_class {c : ZMod 7} {s : ℕ} (hs1 : 1 ≤ s) (hs5 : s ≤ 5) {x : ℤ}
    (hvx : v7 x = 0) (hrx : r7 x = c) :
    v7 ((s : ℤ) * x) = 0 ∧ r7 ((s : ℤ) * x) = (s : ZMod 7) * c := by
  have hs7 : ¬ (7 : ℤ) ∣ (s : ℤ) := by omega
  have hvs := pval_mul_coprime prime7 hs7 (x := x)
  have hrs := rval_mul_coprime prime7 hs7 (x := x)
  exact ⟨by unfold v7; rw [hvs]; exact hvx, by unfold r7 at hrx ⊢; rw [hrs, hrx]; simp⟩

lemma sec5_ordered {m : ℕ} (hm : 1 ≤ m) {c : ZMod 7} (hc : c ≠ 0)
    {C1 C2 C4 : Finset ℤ}
    (h1 : ∀ x ∈ C1, v7 x = 0 ∧ r7 x = c)
    (h2 : ∀ x ∈ C2, v7 x = 0 ∧ r7 x = 2 * c)
    (h4 : ∀ x ∈ C4, v7 x = 0 ∧ r7 x = 4 * c)
    (hcase : (C1.card ≤ 4 ∧ C2 = ∅ ∧ C4 = ∅) ∨
      (C1.card ≤ 3 ∧ C2.card + C4.card ≤ 1) ∨
      (C1.card ≤ 2 ∧ ((C2.card ≤ 2 ∧ C4 = ∅) ∨ (C2.card ≤ 1 ∧ C4.card ≤ 1)))) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 5 ∧ ∃ k : ℤ,
      ∀ x ∈ C1 ∪ C2 ∪ C4,
        q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * x)) ≠ 0 ∧
        q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * x)) ≠ (-1 : ZMod 7) := by
  have hMpos : (0 : ℤ) < ((7 ^ m : ℕ) : ℤ) := by positivity
  have finish_s : ∀ (s : ℕ), 1 ≤ s → s ≤ 5 →
      ∀ (B1 B2 B4 : Finset (ZMod 7)),
      (∀ x ∈ C1, q7 m ((s : ℤ) * x) ∈ B1) →
      (∀ x ∈ C2, q7 m ((s : ℤ) * x) ∈ B2) →
      (∀ x ∈ C4, q7 m ((s : ℤ) * x) ∈ B4) →
      hasShift7 B1 B2 B4 →
      ∃ s' : ℕ, 1 ≤ s' ∧ s' ≤ 5 ∧ ∃ k : ℤ,
        ∀ x ∈ C1 ∪ C2 ∪ C4,
          q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s' : ℤ) * x)) ≠ 0 ∧
          q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s' : ℤ) * x)) ≠ (-1 : ZMod 7) := by
    intro s hs1 hs5 B1 B2 B4 hB1 hB2 hB4 hsh
    have hsne : (s : ZMod 7) ≠ 0 := by
      interval_cases s <;> decide
    have : Fact (Nat.Prime 7) := ⟨prime7⟩
    have hsc : (s : ZMod 7) * c ≠ 0 := mul_ne_zero hsne hc
    let A' : Finset ℤ := (C1 ∪ C2 ∪ C4).image (fun x => (s : ℤ) * x)
    have hA' : ∀ y ∈ A', v7 y = 0 ∧
        ((r7 y = (s : ZMod 7) * c ∧ q7 m y ∈ B1) ∨
         (r7 y = 2 * ((s : ZMod 7) * c) ∧ q7 m y ∈ B2) ∨
         (r7 y = 4 * ((s : ZMod 7) * c) ∧ q7 m y ∈ B4)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_union.mp hx with hx12 | hx4
      · rcases Finset.mem_union.mp hx12 with hx1 | hx2
        · obtain ⟨hv, hr⟩ := sec5_mul_class hs1 hs5 (h1 x hx1).1 (h1 x hx1).2
          exact ⟨hv, Or.inl ⟨hr, hB1 x hx1⟩⟩
        · obtain ⟨hv, hr⟩ := sec5_mul_class hs1 hs5 (h2 x hx2).1 (h2 x hx2).2
          exact ⟨hv, Or.inr (Or.inl ⟨by rw [hr]; ring, hB2 x hx2⟩)⟩
      · obtain ⟨hv, hr⟩ := sec5_mul_class hs1 hs5 (h4 x hx4).1 (h4 x hx4).2
        exact ⟨hv, Or.inr (Or.inr ⟨by rw [hr]; ring, hB4 x hx4⟩)⟩
    obtain ⟨k, hk⟩ := finish_from_hasShift7_unit hm hsc hA' hsh
    exact ⟨s, hs1, hs5, k, fun x hx => hk ((s : ℤ) * x) (Finset.mem_image_of_mem _ hx)⟩
  rcases hcase with ⟨hc1, rfl, rfl⟩ | ⟨hc1, hc24⟩ | ⟨hc1, hc24⟩
  · by_cases hne : C1.Nonempty
    · obtain ⟨q1, q2, q3, q4, hQ⟩ := finset_card_le_4_list
        (le_trans Finset.card_image_le hc1) (hne.image (q7 m))
      cases harc : hasArc7 5 [q1, q2, q3, q4]
      · obtain ⟨a, hset⟩ := zmod7_not_arc5 q1 q2 q3 q4 harc
        have hmem_a : ∀ z ∈ ({a, a + 2, a + 4, a + 6} : Finset (ZMod 7)),
            ∃ x ∈ C1, q7 m x = z := by
          intro z hz
          rw [← hset, ← hQ] at hz
          exact Finset.mem_image.mp hz
        obtain ⟨x1, hx1, hq1⟩ := hmem_a a (by simp)
        obtain ⟨x2, hx2, hq2⟩ := hmem_a (a + 2) (by simp)
        obtain ⟨x3, hx3, hq3⟩ := hmem_a (a + 4) (by simp)
        obtain ⟨x4, hx4, hq4⟩ := hmem_a (a + 6) (by simp)
        have h4card : ({a, a + 2, a + 4, a + 6} : Finset (ZMod 7)).card = 4 := by
          fin_cases a <;> decide
        have hsub : ({x1, x2, x3, x4} : Finset ℤ) ⊆ C1 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hxcard : ({x1, x2, x3, x4} : Finset ℤ).card = 4 := by
          have himg : (({x1, x2, x3, x4} : Finset ℤ).image (q7 m)) = {a, a + 2, a + 4, a + 6} := by
            simp [Finset.image_insert, hq1, hq2, hq3, hq4]
          have hle1 : 4 ≤ ({x1, x2, x3, x4} : Finset ℤ).card := by
            rw [← h4card, ← himg]; exact Finset.card_image_le
          have hle2 : ({x1, x2, x3, x4} : Finset ℤ).card ≤ 4 :=
            le_trans (Finset.card_le_card hsub) hc1
          omega
        have hC1eq : C1 = {x1, x2, x3, x4} :=
          (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have hc_1 := carry_2_to_5_cases hMpos (Int.emod_nonneg x1 (ne_of_gt hMpos))
          (Int.emod_lt_of_pos x1 hMpos)
        have hc_2 := carry_2_to_5_cases hMpos (Int.emod_nonneg x2 (ne_of_gt hMpos))
          (Int.emod_lt_of_pos x2 hMpos)
        have hc_3 := carry_2_to_5_cases hMpos (Int.emod_nonneg x3 (ne_of_gt hMpos))
          (Int.emod_lt_of_pos x3 hMpos)
        have hc_4 := carry_2_to_5_cases hMpos (Int.emod_nonneg x4 (ne_of_gt hMpos))
          (Int.emod_lt_of_pos x4 hMpos)
        rcases sec5_compress4_aux _ _ _ _ hc_1.1 hc_2.1 hc_3.1 hc_4.1 with h3 | h4
        · have h3s : hasArc7 5 [q7 m (3 * x1), q7 m (3 * x2), q7 m (3 * x3), q7 m (3 * x4)] =
            true := by
            rw [← hasArc7_shift 5 (3 * a)] at h3
            convert h3 using 2
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [q7_mul3 m x1, hq1, ← hc_1.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            · rw [q7_mul3 m x2, hq2, ← hc_2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            · rw [q7_mul3 m x3, hq3, ← hc_3.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            · rw [q7_mul3 m x4, hq4, ← hc_4.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
          obtain ⟨s0, hs0⟩ := hasArc7_5_mem h3s
          refine finish_s 3 (by omega) (by omega) {s0, s0 + 1, s0 + 2, s0 + 3, s0 + 4} ∅ ∅
            ?_ (by simp) (by simp) (shift7_L5 s0)
          intro x hx; rw [hC1eq] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact hs0 _ (by simp)
        · have h4s : hasArc7 5 [q7 m (4 * x1), q7 m (4 * x2), q7 m (4 * x3), q7 m (4 * x4)] =
            true := by
            rw [← hasArc7_shift 5 (4 * a)] at h4
            convert h4 using 2
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [q7_mul4 m x1, hq1, ← hc_1.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            · rw [q7_mul4 m x2, hq2, ← hc_2.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            · rw [q7_mul4 m x3, hq3, ← hc_3.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            · rw [q7_mul4 m x4, hq4, ← hc_4.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
          obtain ⟨s0, hs0⟩ := hasArc7_5_mem h4s
          refine finish_s 4 (by omega) (by omega) {s0, s0 + 1, s0 + 2, s0 + 3, s0 + 4} ∅ ∅
            ?_ (by simp) (by simp) (shift7_L5 s0)
          intro x hx; rw [hC1eq] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> exact hs0 _ (by simp)
      · obtain ⟨s0, hs0⟩ := hasArc7_5_mem harc
        refine finish_s 1 (by omega) (by omega) {s0, s0 + 1, s0 + 2, s0 + 3, s0 + 4} ∅ ∅
          ?_ (by simp) (by simp) (shift7_L5 s0)
        intro x hx
        have hmx : q7 m x ∈ ({q1, q2, q3, q4} : Finset (ZMod 7)) :=
          (hQ (q7 m x)).mp (Finset.mem_image_of_mem _ hx)
        simp only [Nat.cast_one, one_mul]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmx
        rcases hmx with heq | heq | heq | heq <;> rw [heq] <;> exact hs0 _ (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨1, by omega, by omega, 0, by simp⟩
  · have finish_31 : ∀ (s : ℕ), 1 ≤ s → s ≤ 5 →
        ∀ (s0 : ZMod 7),
          (∀ x ∈ C1, q7 m ((s : ℤ) * x) ∈ ({s0, s0 + 1, s0 + 2, s0 + 3} : Finset (ZMod 7))) →
        ∃ s' : ℕ, 1 ≤ s' ∧ s' ≤ 5 ∧ ∃ k : ℤ,
          ∀ x ∈ C1 ∪ C2 ∪ C4,
            q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s' : ℤ) * x)) ≠ 0 ∧
            q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s' : ℤ) * x)) ≠ (-1 : ZMod 7) := by
      intro s hs1 hs5 s0 hC1
      by_cases h2e : C2.Nonempty
      · have h2p := h2e.card_pos
        have hC2_1 : C2.card = 1 := by omega
        have hC4_0 : C4 = ∅ := Finset.card_eq_zero.mp (by omega)
        obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hC2_1
        subst hC4_0
        exact finish_s s hs1 hs5 {s0, s0 + 1, s0 + 2, s0 + 3} {q7 m ((s : ℤ) * y)} ∅
          hC1 (by simp) (by simp) (shift7_L4_1 s0 (q7 m ((s : ℤ) * y))).1
      · rw [Finset.not_nonempty_iff_eq_empty] at h2e; subst h2e
        by_cases h4e : C4.Nonempty
        · have h4p := h4e.card_pos
          have hC4_1 : C4.card = 1 := by omega
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hC4_1
          exact finish_s s hs1 hs5 {s0, s0 + 1, s0 + 2, s0 + 3} ∅ {q7 m ((s : ℤ) * y)}
            hC1 (by simp) (by simp) (shift7_L4_1 s0 (q7 m ((s : ℤ) * y))).2
        · rw [Finset.not_nonempty_iff_eq_empty] at h4e; subst h4e
          exact finish_s s hs1 hs5 {s0, s0 + 1, s0 + 2, s0 + 3} ∅ {0}
            hC1 (by simp) (by simp) (shift7_L4_1 s0 0).2
    by_cases hne : C1.Nonempty
    · obtain ⟨q1, q2, q3, hQ⟩ := finset_card_le_3_list
        (le_trans Finset.card_image_le hc1) (hne.image (q7 m))
      cases harc : hasArc7 4 [q1, q2, q3]
      · obtain ⟨a, hset⟩ := zmod7_not_arc4 q1 q2 q3 harc
        have hcomp := sec5_compress3_aux
        simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hcomp
        rcases hset with hset | hset
        · have hmem_a : ∀ z ∈ ({a, a + 1, a + 4} : Finset (ZMod 7)), ∃ x ∈ C1, q7 m x = z := by
            intro z hz; rw [← hset, ← hQ] at hz; exact Finset.mem_image.mp hz
          obtain ⟨x1, hx1, hq1⟩ := hmem_a a (by simp)
          obtain ⟨x2, hx2, hq2⟩ := hmem_a (a + 1) (by simp)
          obtain ⟨x3, hx3, hq3⟩ := hmem_a (a + 4) (by simp)
          have h3card : ({a, a + 1, a + 4} : Finset (ZMod 7)).card = 3 := by fin_cases a <;> decide
          have hsub : ({x1, x2, x3} : Finset ℤ) ⊆ C1 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hxcard : ({x1, x2, x3} : Finset ℤ).card = 3 := by
            have himg : (({x1, x2, x3} : Finset ℤ).image (q7 m)) = {a, a + 1, a + 4} := by
              simp [Finset.image_insert, hq1, hq2, hq3]
            have hle1 : 3 ≤ ({x1, x2, x3} : Finset ℤ).card := by
              rw [← h3card, ← himg]; exact Finset.card_image_le
            have hle2 : ({x1, x2, x3} : Finset ℤ).card ≤ 3 :=
              le_trans (Finset.card_le_card hsub) hc1
            omega
          have hC1eq : C1 = {x1, x2, x3} :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hc_1 := carry_2_to_5_cases hMpos (Int.emod_nonneg x1 (ne_of_gt hMpos))
            (Int.emod_lt_of_pos x1 hMpos)
          have hc_2 := carry_2_to_5_cases hMpos (Int.emod_nonneg x2 (ne_of_gt hMpos))
            (Int.emod_lt_of_pos x2 hMpos)
          have hc_3 := carry_2_to_5_cases hMpos (Int.emod_nonneg x3 (ne_of_gt hMpos))
            (Int.emod_lt_of_pos x3 hMpos)
          rcases (hcomp _ hc_1.1 _ hc_2.1 _ hc_3.1).1 with (h2 | h3) | h4
          · have h2s : hasArc7 4 [q7 m (2 * x1), q7 m (2 * x2), q7 m (2 * x3)] = true := by
              rw [← hasArc7_shift 4 (2 * a)] at h2
              convert h2 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_, ?_⟩
              · rw [q7_mul2 m x1, hq1, ← hc_1.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul2 m x2, hq2, ← hc_2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul2 m x3, hq3, ← hc_3.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_4_mem h2s
            refine finish_31 2 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact hs0 _ (by simp)
          · have h3s : hasArc7 4 [q7 m (3 * x1), q7 m (3 * x2), q7 m (3 * x3)] = true := by
              rw [← hasArc7_shift 4 (3 * a)] at h3
              convert h3 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_, ?_⟩
              · rw [q7_mul3 m x1, hq1, ← hc_1.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul3 m x2, hq2, ← hc_2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul3 m x3, hq3, ← hc_3.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_4_mem h3s
            refine finish_31 3 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact hs0 _ (by simp)
          · have h4s : hasArc7 4 [q7 m (4 * x1), q7 m (4 * x2), q7 m (4 * x3)] = true := by
              rw [← hasArc7_shift 4 (4 * a)] at h4
              convert h4 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_, ?_⟩
              · rw [q7_mul4 m x1, hq1, ← hc_1.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul4 m x2, hq2, ← hc_2.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul4 m x3, hq3, ← hc_3.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_4_mem h4s
            refine finish_31 4 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact hs0 _ (by simp)
        · have hmem_a : ∀ z ∈ ({a, a + 2, a + 4} : Finset (ZMod 7)), ∃ x ∈ C1, q7 m x = z := by
            intro z hz; rw [← hset, ← hQ] at hz; exact Finset.mem_image.mp hz
          obtain ⟨x1, hx1, hq1⟩ := hmem_a a (by simp)
          obtain ⟨x2, hx2, hq2⟩ := hmem_a (a + 2) (by simp)
          obtain ⟨x3, hx3, hq3⟩ := hmem_a (a + 4) (by simp)
          have h3card : ({a, a + 2, a + 4} : Finset (ZMod 7)).card = 3 := by fin_cases a <;> decide
          have hsub : ({x1, x2, x3} : Finset ℤ) ⊆ C1 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hxcard : ({x1, x2, x3} : Finset ℤ).card = 3 := by
            have himg : (({x1, x2, x3} : Finset ℤ).image (q7 m)) = {a, a + 2, a + 4} := by
              simp [Finset.image_insert, hq1, hq2, hq3]
            have hle1 : 3 ≤ ({x1, x2, x3} : Finset ℤ).card := by
              rw [← h3card, ← himg]; exact Finset.card_image_le
            have hle2 : ({x1, x2, x3} : Finset ℤ).card ≤ 3 :=
              le_trans (Finset.card_le_card hsub) hc1
            omega
          have hC1eq : C1 = {x1, x2, x3} :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hc_1 := carry_2_to_5_cases hMpos (Int.emod_nonneg x1 (ne_of_gt hMpos))
            (Int.emod_lt_of_pos x1 hMpos)
          have hc_2 := carry_2_to_5_cases hMpos (Int.emod_nonneg x2 (ne_of_gt hMpos))
            (Int.emod_lt_of_pos x2 hMpos)
          have hc_3 := carry_2_to_5_cases hMpos (Int.emod_nonneg x3 (ne_of_gt hMpos))
            (Int.emod_lt_of_pos x3 hMpos)
          rcases (hcomp _ hc_1.1 _ hc_2.1 _ hc_3.1).2 with (h2 | h3) | h4
          · have h2s : hasArc7 4 [q7 m (2 * x1), q7 m (2 * x2), q7 m (2 * x3)] = true := by
              rw [← hasArc7_shift 4 (2 * a)] at h2
              convert h2 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_, ?_⟩
              · rw [q7_mul2 m x1, hq1, ← hc_1.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul2 m x2, hq2, ← hc_2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul2 m x3, hq3, ← hc_3.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_4_mem h2s
            refine finish_31 2 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact hs0 _ (by simp)
          · have h3s : hasArc7 4 [q7 m (3 * x1), q7 m (3 * x2), q7 m (3 * x3)] = true := by
              rw [← hasArc7_shift 4 (3 * a)] at h3
              convert h3 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_, ?_⟩
              · rw [q7_mul3 m x1, hq1, ← hc_1.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul3 m x2, hq2, ← hc_2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul3 m x3, hq3, ← hc_3.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_4_mem h3s
            refine finish_31 3 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact hs0 _ (by simp)
          · have h4s : hasArc7 4 [q7 m (4 * x1), q7 m (4 * x2), q7 m (4 * x3)] = true := by
              rw [← hasArc7_shift 4 (4 * a)] at h4
              convert h4 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_, ?_⟩
              · rw [q7_mul4 m x1, hq1, ← hc_1.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul4 m x2, hq2, ← hc_2.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul4 m x3, hq3, ← hc_3.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_4_mem h4s
            refine finish_31 4 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact hs0 _ (by simp)
      · obtain ⟨s0, hs0⟩ := hasArc7_4_mem harc
        refine finish_31 1 (by omega) (by omega) s0 (fun x hx => ?_)
        have hmx : q7 m x ∈ ({q1, q2, q3} : Finset (ZMod 7)) :=
          (hQ (q7 m x)).mp (Finset.mem_image_of_mem _ hx)
        simp only [Nat.cast_one, one_mul]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmx
        rcases hmx with heq | heq | heq <;> rw [heq] <;> exact hs0 _ (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact finish_31 1 (by omega) (by omega) 0 (by simp)
  · have finish_22 : ∀ (s : ℕ), 1 ≤ s → s ≤ 5 →
        ∀ (s0 : ZMod 7), (∀ x ∈ C1, q7 m ((s : ℤ) * x) ∈ ({s0, s0 + 1} : Finset (ZMod 7))) →
        ∃ s' : ℕ, 1 ≤ s' ∧ s' ≤ 5 ∧ ∃ k : ℤ,
          ∀ x ∈ C1 ∪ C2 ∪ C4,
            q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s' : ℤ) * x)) ≠ 0 ∧
            q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s' : ℤ) * x)) ≠ (-1 : ZMod 7) := by
      intro s hs1 hs5 s0 hC1
      rcases hc24 with ⟨hc2, rfl⟩ | ⟨hc2, hc4⟩
      · by_cases h2e : C2.Nonempty
        · obtain ⟨b, c0, hB⟩ := finset_card_le_2_list
            (le_trans Finset.card_image_le hc2) (h2e.image (fun x => q7 m ((s : ℤ) * x)))
          refine finish_s s hs1 hs5 {s0, s0 + 1} {b, c0} ∅ hC1 ?_ (by simp)
            (shift7_L2_22 s0 b c0).1
          intro x hx; exact (hB _).mp (Finset.mem_image_of_mem _ hx)
        · rw [Finset.not_nonempty_iff_eq_empty] at h2e; subst h2e
          exact finish_s s hs1 hs5 {s0, s0 + 1} {0, 0} ∅ hC1 (by simp) (by simp)
            (shift7_L2_22 s0 0 0).1
      · have hB2 : ∃ b : ZMod 7, ∀ x ∈ C2, q7 m ((s : ℤ) * x) ∈ ({b} : Finset (ZMod 7)) := by
          by_cases h2e : C2.Nonempty
          · have h2p := h2e.card_pos
            have hC2_1 : C2.card = 1 := by omega
            obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hC2_1
            exact ⟨q7 m ((s : ℤ) * y), by simp⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at h2e; subst h2e; exact ⟨0, by simp⟩
        have hB4 : ∃ c0 : ZMod 7, ∀ x ∈ C4, q7 m ((s : ℤ) * x) ∈ ({c0} : Finset (ZMod 7)) := by
          by_cases h4e : C4.Nonempty
          · have h4p := h4e.card_pos
            have hC4_1 : C4.card = 1 := by omega
            obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hC4_1
            exact ⟨q7 m ((s : ℤ) * y), by simp⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at h4e; subst h4e; exact ⟨0, by simp⟩
        obtain ⟨b, hb⟩ := hB2
        obtain ⟨c0, hc0⟩ := hB4
        exact finish_s s hs1 hs5 {s0, s0 + 1} {b} {c0} hC1 hb hc0 (shift7_L2_22 s0 b c0).2
    by_cases hne : C1.Nonempty
    · obtain ⟨q1, q2, hQ⟩ := finset_card_le_2_list
        (le_trans Finset.card_image_le hc1) (hne.image (q7 m))
      cases harc : hasArc7 2 [q1, q2]
      · obtain ⟨a, hset⟩ := zmod7_not_arc2 q1 q2 harc
        have hcomp := sec5_compress2_aux
        simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hcomp
        rcases hset with hset | hset
        · have hmem_a : ∀ z ∈ ({a, a + 2} : Finset (ZMod 7)), ∃ x ∈ C1, q7 m x = z := by
            intro z hz; rw [← hset, ← hQ] at hz; exact Finset.mem_image.mp hz
          obtain ⟨x1, hx1, hq1⟩ := hmem_a a (by simp)
          obtain ⟨x2, hx2, hq2⟩ := hmem_a (a + 2) (by simp)
          have h2card : ({a, a + 2} : Finset (ZMod 7)).card = 2 := by fin_cases a <;> decide
          have hsub : ({x1, x2} : Finset ℤ) ⊆ C1 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hxcard : ({x1, x2} : Finset ℤ).card = 2 := by
            have himg : (({x1, x2} : Finset ℤ).image (q7 m)) = {a, a + 2} := by
              simp [Finset.image_insert, hq1, hq2]
            have hle1 : 2 ≤ ({x1, x2} : Finset ℤ).card := by
              rw [← h2card, ← himg]; exact Finset.card_image_le
            have hle2 : ({x1, x2} : Finset ℤ).card ≤ 2 :=
              le_trans (Finset.card_le_card hsub) hc1
            omega
          have hC1eq : C1 = {x1, x2} :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hc_1 := carry_2_to_5_cases hMpos (Int.emod_nonneg x1 (ne_of_gt hMpos))
            (Int.emod_lt_of_pos x1 hMpos)
          have hc_2 := carry_2_to_5_cases hMpos (Int.emod_nonneg x2 (ne_of_gt hMpos))
            (Int.emod_lt_of_pos x2 hMpos)
          rcases (hcomp _ hc_1.1 _ hc_2.1).1 with ((h2 | h3) | h4) | h5
          · have h2s : hasArc7 2 [q7 m (2 * x1), q7 m (2 * x2)] = true := by
              rw [← hasArc7_shift 2 (2 * a)] at h2
              convert h2 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_⟩
              · rw [q7_mul2 m x1, hq1, ← hc_1.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul2 m x2, hq2, ← hc_2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_2_mem h2s
            refine finish_22 2 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact hs0 _ (by simp)
          · have h3s : hasArc7 2 [q7 m (3 * x1), q7 m (3 * x2)] = true := by
              rw [← hasArc7_shift 2 (3 * a)] at h3
              convert h3 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_⟩
              · rw [q7_mul3 m x1, hq1, ← hc_1.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul3 m x2, hq2, ← hc_2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_2_mem h3s
            refine finish_22 3 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact hs0 _ (by simp)
          · have h4s : hasArc7 2 [q7 m (4 * x1), q7 m (4 * x2)] = true := by
              rw [← hasArc7_shift 2 (4 * a)] at h4
              convert h4 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_⟩
              · rw [q7_mul4 m x1, hq1, ← hc_1.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul4 m x2, hq2, ← hc_2.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_2_mem h4s
            refine finish_22 4 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact hs0 _ (by simp)
          · have h5s : hasArc7 2 [q7 m (5 * x1), q7 m (5 * x2)] = true := by
              rw [← hasArc7_shift 2 (5 * a)] at h5
              convert h5 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_⟩
              · rw [q7_mul5 m x1, hq1, ← hc_1.2.2.2.2, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul5 m x2, hq2, ← hc_2.2.2.2.2, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_2_mem h5s
            refine finish_22 5 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact hs0 _ (by simp)
        · have hmem_a : ∀ z ∈ ({a, a + 3} : Finset (ZMod 7)), ∃ x ∈ C1, q7 m x = z := by
            intro z hz; rw [← hset, ← hQ] at hz; exact Finset.mem_image.mp hz
          obtain ⟨x1, hx1, hq1⟩ := hmem_a a (by simp)
          obtain ⟨x2, hx2, hq2⟩ := hmem_a (a + 3) (by simp)
          have h2card : ({a, a + 3} : Finset (ZMod 7)).card = 2 := by fin_cases a <;> decide
          have hsub : ({x1, x2} : Finset ℤ) ⊆ C1 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hxcard : ({x1, x2} : Finset ℤ).card = 2 := by
            have himg : (({x1, x2} : Finset ℤ).image (q7 m)) = {a, a + 3} := by
              simp [Finset.image_insert, hq1, hq2]
            have hle1 : 2 ≤ ({x1, x2} : Finset ℤ).card := by
              rw [← h2card, ← himg]; exact Finset.card_image_le
            have hle2 : ({x1, x2} : Finset ℤ).card ≤ 2 :=
              le_trans (Finset.card_le_card hsub) hc1
            omega
          have hC1eq : C1 = {x1, x2} :=
            (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          have hc_1 := carry_2_to_5_cases hMpos (Int.emod_nonneg x1 (ne_of_gt hMpos))
            (Int.emod_lt_of_pos x1 hMpos)
          have hc_2 := carry_2_to_5_cases hMpos (Int.emod_nonneg x2 (ne_of_gt hMpos))
            (Int.emod_lt_of_pos x2 hMpos)
          rcases (hcomp _ hc_1.1 _ hc_2.1).2 with ((h2 | h3) | h4) | h5
          · have h2s : hasArc7 2 [q7 m (2 * x1), q7 m (2 * x2)] = true := by
              rw [← hasArc7_shift 2 (2 * a)] at h2
              convert h2 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_⟩
              · rw [q7_mul2 m x1, hq1, ← hc_1.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul2 m x2, hq2, ← hc_2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_2_mem h2s
            refine finish_22 2 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact hs0 _ (by simp)
          · have h3s : hasArc7 2 [q7 m (3 * x1), q7 m (3 * x2)] = true := by
              rw [← hasArc7_shift 2 (3 * a)] at h3
              convert h3 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_⟩
              · rw [q7_mul3 m x1, hq1, ← hc_1.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul3 m x2, hq2, ← hc_2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_2_mem h3s
            refine finish_22 3 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact hs0 _ (by simp)
          · have h4s : hasArc7 2 [q7 m (4 * x1), q7 m (4 * x2)] = true := by
              rw [← hasArc7_shift 2 (4 * a)] at h4
              convert h4 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_⟩
              · rw [q7_mul4 m x1, hq1, ← hc_1.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul4 m x2, hq2, ← hc_2.2.2.2.1, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_2_mem h4s
            refine finish_22 4 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact hs0 _ (by simp)
          · have h5s : hasArc7 2 [q7 m (5 * x1), q7 m (5 * x2)] = true := by
              rw [← hasArc7_shift 2 (5 * a)] at h5
              convert h5 using 2
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
              refine ⟨?_, ?_⟩
              · rw [q7_mul5 m x1, hq1, ← hc_1.2.2.2.2, Int.toNat_natCast, Int.cast_natCast]; ring
              · rw [q7_mul5 m x2, hq2, ← hc_2.2.2.2.2, Int.toNat_natCast, Int.cast_natCast]; ring
            obtain ⟨s0, hs0⟩ := hasArc7_2_mem h5s
            refine finish_22 5 (by omega) (by omega) s0 (fun x hx => ?_)
            rw [hC1eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact hs0 _ (by simp)
      · obtain ⟨s0, hs0⟩ := hasArc7_2_mem harc
        refine finish_22 1 (by omega) (by omega) s0 (fun x hx => ?_)
        have hmx : q7 m x ∈ ({q1, q2} : Finset (ZMod 7)) :=
          (hQ (q7 m x)).mp (Finset.mem_image_of_mem _ hx)
        simp only [Nat.cast_one, one_mul]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmx
        rcases hmx with heq | heq <;> rw [heq] <;> exact hs0 _ (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact finish_22 1 (by omega) (by omega) 0 (by simp)

def normSign7 (x : ℤ) : ℤ :=
  if r7 x = 1 ∨ r7 x = 2 ∨ r7 x = 4 then x else -x

lemma normSign7_spec {x : ℤ} (hx : ¬ (7 : ℤ) ∣ x) :
    v7 (normSign7 x) = 0 ∧
    (r7 (normSign7 x) = 1 ∨ r7 (normSign7 x) = 2 ∨ r7 (normSign7 x) = 4) := by
  have hx0 : x ≠ 0 := ne_zero_of_not_dvd7 hx
  have hvx : v7 x = 0 := v7_eq_zero_of_not_dvd hx
  have hrne : r7 x ≠ 0 := rval_ne_zero prime7 hx0
  unfold normSign7
  split_ifs with h
  · exact ⟨hvx, h⟩
  · refine ⟨by unfold v7; rw [pval_neg]; exact hvx, ?_⟩
    have hneg : r7 (-x) = -r7 x := rval_neg x
    rw [hneg]
    have hall : ∀ z : ZMod 7, z ≠ 0 → ¬ (z = 1 ∨ z = 2 ∨ z = 4) →
        (-z = 1 ∨ -z = 2 ∨ -z = 4) := by decide
    exact hall (r7 x) hrne h

lemma q7_good_of_normSign7 {m : ℕ} (hm : 1 ≤ m) {lam x : ℤ}
    (hlam : ¬ (7 : ℤ) ∣ lam) (hx : ¬ (7 : ℤ) ∣ x)
    (hgood : q7 m (lam * normSign7 x) ≠ 0 ∧ q7 m (lam * normSign7 x) ≠ (-1 : ZMod 7)) :
    q7 m (lam * x) ≠ 0 ∧ q7 m (lam * x) ≠ (-1 : ZMod 7) := by
  unfold normSign7 at hgood
  split_ifs at hgood with h
  · exact hgood
  · have hvx : v7 x = 0 := v7_eq_zero_of_not_dvd hx
    have hnd : ¬ ((7 ^ m : ℕ) : ℤ) ∣ (lam * x) := by
      have hv : v7 (lam * x) = 0 := by
        unfold v7; rw [pval_mul_coprime prime7 hlam]; exact hvx
      intro hd
      have hle := (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam)
        (ne_zero_of_not_dvd7 hx))).mpr hd
      change m ≤ v7 (lam * x) at hle
      omega
    have hneg := q7_neg_of_not_dvd m hnd
    rw [mul_neg, hneg] at hgood
    have hstep : ∀ z : ZMod 7, (-z - 1 ≠ 0 ∧ -z - 1 ≠ -1) → z ≠ 0 ∧ z ≠ -1 := by decide
    exact hstep (q7 m (lam * x)) hgood

lemma sec5_solve_four {m : ℕ} (hm : 1 ≤ m) {A : Finset ℤ}
    (hcard : A.card ≤ 4) (hA : ∀ x ∈ A, ¬ (7 : ℤ) ∣ x) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ 5 ∧ ∃ k : ℤ,
      ∀ x ∈ A,
        q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * x)) ≠ 0 ∧
        q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * x)) ≠ (-1 : ZMod 7) := by
  let A' : Finset ℤ := A.image normSign7
  have hA'c : A'.card ≤ 4 := le_trans Finset.card_image_le hcard
  let C1 : Finset ℤ := A'.filter (fun x => r7 x = 1)
  let C2 : Finset ℤ := A'.filter (fun x => r7 x = 2)
  let C4 : Finset ℤ := A'.filter (fun x => r7 x = 4)
  have hdisj12 : Disjoint C1 C2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by
    rw [h1] at h2; revert h2; decide)
  have hdisj14 : Disjoint C1 C4 := Finset.disjoint_filter.mpr (fun _ _ h1 h4 => by
    rw [h1] at h4; revert h4; decide)
  have hdisj24 : Disjoint C2 C4 := Finset.disjoint_filter.mpr (fun _ _ h2 h4 => by
    rw [h2] at h4; revert h4; decide)
  have hunion : C1 ∪ C2 ∪ C4 = A' := by
    ext y
    simp only [C1, C2, C4, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases (normSign7_spec (hA x hx)).2 with h1 | h2 | h4
      · exact Or.inl (Or.inl ⟨hy, h1⟩)
      · exact Or.inl (Or.inr ⟨hy, h2⟩)
      · exact Or.inr ⟨hy, h4⟩
  have hsum : C1.card + C2.card + C4.card ≤ 4 := by
    have hc12 : (C1 ∪ C2).card = C1.card + C2.card := Finset.card_union_of_disjoint hdisj12
    have hdisj124 : Disjoint (C1 ∪ C2) C4 := Finset.disjoint_union_left.mpr ⟨hdisj14, hdisj24⟩
    have hc124 : (C1 ∪ C2 ∪ C4).card = (C1 ∪ C2).card + C4.card :=
      Finset.card_union_of_disjoint hdisj124
    rw [hunion] at hc124; omega
  have hv1 : ∀ y ∈ C1, v7 y = 0 ∧ r7 y = 1 := by
    intro y hy
    have hyA := (Finset.mem_filter.mp hy).1
    rcases Finset.mem_image.mp hyA with ⟨x, hx, rfl⟩
    exact ⟨(normSign7_spec (hA x hx)).1, (Finset.mem_filter.mp hy).2⟩
  have hv2 : ∀ y ∈ C2, v7 y = 0 ∧ r7 y = 2 := by
    intro y hy
    have hyA := (Finset.mem_filter.mp hy).1
    rcases Finset.mem_image.mp hyA with ⟨x, hx, rfl⟩
    exact ⟨(normSign7_spec (hA x hx)).1, (Finset.mem_filter.mp hy).2⟩
  have hv4 : ∀ y ∈ C4, v7 y = 0 ∧ r7 y = 4 := by
    intro y hy
    have hyA := (Finset.mem_filter.mp hy).1
    rcases Finset.mem_image.mp hyA with ⟨x, hx, rfl⟩
    exact ⟨(normSign7_spec (hA x hx)).1, (Finset.mem_filter.mp hy).2⟩
  have wrap : ∀ {U : Finset ℤ}, U = A' →
      (∃ s : ℕ, 1 ≤ s ∧ s ≤ 5 ∧ ∃ k : ℤ,
        ∀ y ∈ U,
          q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * y)) ≠ 0 ∧
          q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * y)) ≠ (-1 : ZMod 7)) →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ 5 ∧ ∃ k : ℤ,
        ∀ x ∈ A,
          q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * x)) ≠ 0 ∧
          q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * x)) ≠ (-1 : ZMod 7) := by
    intro U hU ⟨s, hs1, hs5, k, hk⟩
    refine ⟨s, hs1, hs5, k, fun x hx => ?_⟩
    have hlam7 : ¬ (7 : ℤ) ∣ ((1 + k * ((7 ^ m : ℕ) : ℤ)) * (s : ℤ)) := by
      have hd1 : ¬ (7 : ℤ) ∣ (1 + k * ((7 ^ m : ℕ) : ℤ)) := by
        have h7m : (7 : ℤ) ∣ ((7 ^ m : ℕ) : ℤ) := by
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          push_cast [pow_succ]; exact dvd_mul_left 7 _
        intro hd
        have : (7 : ℤ) ∣ 1 := by
          have := dvd_sub hd (dvd_mul_of_dvd_right h7m k)
          simp at this
        omega
      have hd2 : ¬ (7 : ℤ) ∣ (s : ℤ) := by omega
      intro hmul
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using prime7)).dvd_or_dvd hmul with h | h
      · exact hd1 h
      · exact hd2 h
    have hy := hk (normSign7 x) (hU ▸ Finset.mem_image_of_mem _ hx)
    rw [← mul_assoc] at hy ⊢
    exact q7_good_of_normSign7 hm hlam7 (hA x hx) hy
  have hU2 : C2 ∪ C4 ∪ C1 = A' := by rw [← hunion]; ext; simp only [Finset.mem_union]; tauto
  have hU4 : C4 ∪ C1 ∪ C2 = A' := by rw [← hunion]; ext; simp only [Finset.mem_union]; tauto
  by_cases h1_4 : C1.card = 4
  · exact wrap hunion (sec5_ordered hm (c := 1) (by decide)
      (fun y hy => by simpa using hv1 y hy)
      (fun y hy => by simpa using hv2 y hy)
      (fun y hy => by simpa using hv4 y hy)
      (Or.inl ⟨by omega, Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩))
  · by_cases h2_4 : C2.card = 4
    · exact wrap hU2 (sec5_ordered hm (c := 2) (by decide)
        (fun y hy => by simpa using hv2 y hy)
        (fun y hy => by have := hv4 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
        (fun y hy => by have := hv1 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
        (Or.inl ⟨by omega, Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩))
    · by_cases h4_4 : C4.card = 4
      · exact wrap hU4 (sec5_ordered hm (c := 4) (by decide)
          (fun y hy => by simpa using hv4 y hy)
          (fun y hy => by have := hv1 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
          (fun y hy => by have := hv2 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
          (Or.inl ⟨by omega, Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩))
      · by_cases h1_3 : C1.card = 3
        · exact wrap hunion (sec5_ordered hm (c := 1) (by decide)
            (fun y hy => by simpa using hv1 y hy)
            (fun y hy => by simpa using hv2 y hy)
            (fun y hy => by simpa using hv4 y hy)
            (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · by_cases h2_3 : C2.card = 3
          · exact wrap hU2 (sec5_ordered hm (c := 2) (by decide)
              (fun y hy => by simpa using hv2 y hy)
              (fun y hy => by have := hv4 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
              (fun y hy => by have := hv1 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
              (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          · by_cases h4_3 : C4.card = 3
            · exact wrap hU4 (sec5_ordered hm (c := 4) (by decide)
                (fun y hy => by simpa using hv4 y hy)
                (fun y hy => by have := hv1 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
                (fun y hy => by have := hv2 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
                (Or.inr (Or.inl ⟨by omega, by omega⟩)))
            · by_cases h14 : C1.card = 2 ∧ C4.card = 2
              · exact wrap hU4 (sec5_ordered hm (c := 4) (by decide)
                  (fun y hy => by simpa using hv4 y hy)
                  (fun y hy => by have := hv1 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
                  (fun y hy => by have := hv2 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
                  (Or.inr (Or.inr
                    ⟨by omega, Or.inl ⟨by omega, Finset.card_eq_zero.mp (by omega)⟩⟩)))
              · by_cases h12 : C1.card = 2 ∧ C2.card = 2
                · exact wrap hunion (sec5_ordered hm (c := 1) (by decide)
                    (fun y hy => by simpa using hv1 y hy)
                    (fun y hy => by simpa using hv2 y hy)
                    (fun y hy => by simpa using hv4 y hy)
                    (Or.inr (Or.inr
                      ⟨by omega, Or.inl ⟨by omega, Finset.card_eq_zero.mp (by omega)⟩⟩)))
                · by_cases h24 : C2.card = 2 ∧ C4.card = 2
                  · exact wrap hU2 (sec5_ordered hm (c := 2) (by decide)
                      (fun y hy => by simpa using hv2 y hy)
                      (fun y hy => by have := hv4 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
                      (fun y hy => by have := hv1 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
                      (Or.inr (Or.inr
                        ⟨by omega, Or.inl ⟨by omega, Finset.card_eq_zero.mp (by omega)⟩⟩)))
                  · by_cases h1_2 : C1.card = 2
                    · exact wrap hunion (sec5_ordered hm (c := 1) (by decide)
                        (fun y hy => by simpa using hv1 y hy)
                        (fun y hy => by simpa using hv2 y hy)
                        (fun y hy => by simpa using hv4 y hy)
                        (Or.inr (Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩)))
                    · by_cases h2_2 : C2.card = 2
                      · exact wrap hU2 (sec5_ordered hm (c := 2) (by decide)
                          (fun y hy => by simpa using hv2 y hy)
                          (fun y hy => by have := hv4 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
                          (fun y hy => by have := hv1 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
                          (Or.inr (Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩)))
                      · exact wrap hU4 (sec5_ordered hm (c := 4) (by decide)
                          (fun y hy => by simpa using hv4 y hy)
                          (fun y hy => by have := hv1 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
                          (fun y hy => by have := hv2 y hy; exact ⟨this.1, by rw [this.2]; decide⟩)
                          (Or.inr (Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩)))

lemma sec5_prep_mid {m : ℕ} {d : ℤ} (hd0 : d ≠ 0) (hj1 : 1 ≤ v7 d) (hjm : v7 d < m) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧
      ∀ (s : ℕ), 1 ≤ s → s ≤ 5 → ∀ (k : ℤ),
        q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * (u * d))) ≠ 0 ∧
        q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * (u * d))) ≠ (-1 : ZMod 7) := by
  set j : ℕ := v7 d
  have hdvd : ((7 ^ j : ℕ) : ℤ) ∣ d := pval_dvd d
  obtain ⟨q, hq⟩ := hdvd
  have hq7 : ¬ (7 : ℤ) ∣ q := by
    intro h7q
    have hdvd1 : ((7 ^ (j + 1) : ℕ) : ℤ) ∣ d := by
      rcases h7q with ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      rw [hq]; push_cast [pow_succ]; ring
    exact not_dvd_succ_pval prime7 hd0 hdvd1
  have hcop : IsCoprime q ((7 ^ (m + 1) : ℕ) : ℤ) := by
    have hc7 : IsCoprime q (7 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hdiv : Nat.gcd q.natAbs 7 ∣ 7 := Nat.gcd_dvd_right _ _
      rcases (Nat.dvd_prime prime7).mp hdiv with h1 | h7
      · exact h1
      · exfalso; apply hq7
        have := h7 ▸ Nat.gcd_dvd_left q.natAbs 7
        exact Int.natCast_dvd.mpr this
    simpa [Nat.cast_pow] using hc7.pow_right (n := m + 1)
  obtain ⟨a, b, hab⟩ := hcop
  set u : ℤ := a * (((7 ^ (m - j) : ℕ) : ℤ) + 1)
  have hu7 : ¬ (7 : ℤ) ∣ u := by
    have ha7 : ¬ (7 : ℤ) ∣ a := by
      intro h7a
      have h7p : (7 : ℤ) ∣ ((7 ^ (m + 1) : ℕ) : ℤ) := by
        push_cast [pow_succ]; exact dvd_mul_left 7 _
      have : (7 : ℤ) ∣ 1 := by
        rw [← hab]
        exact dvd_add (dvd_mul_of_dvd_left h7a q) (dvd_mul_of_dvd_right h7p b)
      omega
    have hr7 : ¬ (7 : ℤ) ∣ (((7 ^ (m - j) : ℕ) : ℤ) + 1) := by
      have h7mj : (7 : ℤ) ∣ ((7 ^ (m - j) : ℕ) : ℤ) := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - j ≠ 0)
        rw [hr]; push_cast [pow_succ]; exact dvd_mul_left 7 _
      intro h
      have : (7 : ℤ) ∣ 1 := by
        have := dvd_sub h h7mj; simp at this
      omega
    intro h7u
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using prime7)).dvd_or_dvd h7u with h | h
    · exact ha7 h
    · exact hr7 h
  refine ⟨u, hu7, fun s hs1 hs5 k => ?_⟩
  have hdvdN : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (u * d - (((7 ^ m : ℕ) : ℤ) + ((7 ^ j : ℕ) : ℤ))) := by
    have h1 : u * d - (((7 ^ m : ℕ) : ℤ) + ((7 ^ j : ℕ) : ℤ)) =
        (a * q - 1) * (((7 ^ m : ℕ) : ℤ) + ((7 ^ j : ℕ) : ℤ)) := by
      have hpow : (7 : ℤ) ^ j * (7 : ℤ) ^ (m - j) = (7 : ℤ) ^ m := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjm)]
      dsimp [u]; rw [hq]; push_cast; linear_combination a * q * hpow
    rw [h1]
    have haq : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (a * q - 1) :=
      ⟨-b, by linarith⟩
    exact dvd_mul_of_dvd_left haq _
  have hdvd7 : (7 : ℤ) ∣ d := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have h7j : (7 : ℤ) ∣ ((7 ^ j : ℕ) : ℤ) := by
      rw [hr]; push_cast [pow_succ]; exact dvd_mul_left 7 _
    rw [hq]; exact dvd_mul_of_dvd_left h7j q
  have hcongr : ((7 ^ (m + 1) : ℕ) : ℤ) ∣
      ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * (u * d)) -
        ((s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ))) := by
    have hstep1 : ((7 ^ (m + 1) : ℕ) : ℤ) ∣
        ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * (u * d)) - (s : ℤ) * (u * d)) := by
      have hEq : (1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * (u * d)) - (s : ℤ) * (u * d) =
          k * (s : ℤ) * u * (((7 ^ m : ℕ) : ℤ) * d) := by ring
      rw [hEq]
      rcases hdvd7 with ⟨t, ht⟩
      refine ⟨k * (s : ℤ) * u * t, ?_⟩
      rw [ht]; push_cast [pow_succ]; ring
    have hstep2 : ((7 ^ (m + 1) : ℕ) : ℤ) ∣
        ((s : ℤ) * (u * d) - ((s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ))) := by
      have hEq : (s : ℤ) * (u * d) - ((s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ)) =
          (s : ℤ) * (u * d - (((7 ^ m : ℕ) : ℤ) + ((7 ^ j : ℕ) : ℤ))) := by ring
      rw [hEq]; exact dvd_mul_of_dvd_right hdvdN _
    have := dvd_add hstep1 hstep2
    simpa using this
  have hmod : ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * (u * d))) % ((7 ^ (m + 1) : ℕ) : ℤ) =
      ((s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ)) % ((7 ^ (m + 1) : ℕ) : ℤ) :=
    Int.ModEq.eq (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hcongr.neg_right))
  have hqeq : q7 m ((1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * (u * d))) =
      q7 m ((s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ)) :=
    qval_eq_of_mod_eq hmod
  rw [hqeq]
  have h7j_lt : (s : ℤ) * ((7 ^ j : ℕ) : ℤ) < ((7 ^ m : ℕ) : ℤ) := by
    have hpow : (7 : ℤ) * ((7 ^ j : ℕ) : ℤ) ≤ ((7 ^ m : ℕ) : ℤ) := by
      have : 7 ^ (j + 1) ≤ 7 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : ((7 ^ (j + 1) : ℕ) : ℤ) ≤ ((7 ^ m : ℕ) : ℤ) := Nat.cast_le.mpr this
      push_cast [pow_succ] at h1 ⊢; linarith
    have h7jpos : (0 : ℤ) < ((7 ^ j : ℕ) : ℤ) := by positivity
    nlinarith
  have hMpos : (0 : ℤ) < ((7 ^ m : ℕ) : ℤ) := by positivity
  have hltN : (s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ) < ((7 ^ (m + 1) : ℕ) : ℤ) :=
    by
    have hN : ((7 ^ (m + 1) : ℕ) : ℤ) = 7 * ((7 ^ m : ℕ) : ℤ) := by push_cast [pow_succ]; ring
    nlinarith
  have hge0 : (0 : ℤ) ≤ (s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ) := by positivity
  have hqn : qnat 7 m ((s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ)) = (s : ℤ) := by
    unfold qnat
    rw [Int.emod_eq_of_lt hge0 hltN]
    have hlo : (s : ℤ) ≤
      ((s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ)) / ((7 ^ m : ℕ) : ℤ) :=
      (Int.le_ediv_iff_mul_le hMpos).mpr
        (by linarith [show (0 : ℤ) ≤ (s : ℤ) * ((7 ^ j : ℕ) : ℤ) by positivity])
    have hhi : ((s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ)) / ((7 ^ m : ℕ) : ℤ) <
      (s : ℤ) + 1 :=
      (Int.ediv_lt_iff_lt_mul hMpos).mpr (by nlinarith [h7j_lt])
    omega
  have hqz : q7 m ((s : ℤ) * ((7 ^ m : ℕ) : ℤ) + (s : ℤ) * ((7 ^ j : ℕ) : ℤ)) = (s : ZMod 7) := by
    unfold q7 qval; rw [hqn]; norm_cast
  rw [hqz]
  interval_cases s <;> decide

def units49 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24]

def goodLams49 : List ℕ :=
  [8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24]

def distN (x N : ℕ) : ℕ :=
  let r := x % N
  min r (N - r)

def good49 (lam v : ℕ) : Bool := Nat.ble 7 (distN (lam * v) 49)

def allGood49 (lam : ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs => good49 lam v && allGood49 lam vs

def fails49 : List (List ℕ) :=
  [[1, 3, 4, 5, 18], [1, 3, 8, 19, 22], [1, 4, 6, 10, 11], [1, 4, 6, 10, 22],
   [1, 4, 18, 20, 22], [1, 5, 6, 19, 20], [1, 5, 8, 9, 13], [1, 5, 12, 19, 20],
   [1, 6, 15, 16, 18], [1, 8, 10, 17, 18], [1, 8, 17, 18, 20], [1, 9, 10, 16, 19],
   [1, 11, 12, 13, 20], [1, 12, 15, 22, 23], [1, 12, 19, 22, 23]]

def isFail49 (F : List ℕ) : Bool :=
  fails49.any (fun G => G.all (fun x => F.contains x))

def badForLam49 (lam : ℕ) (B : List ℕ) : List ℕ :=
  units49.filter (fun v => !good49 lam v && !B.contains v)

def pickLam49 (F B : List ℕ) : Option (ℕ × List ℕ) :=
  goodLams49.foldl (fun acc lam =>
    if allGood49 lam F then
      let rem := badForLam49 lam B
      match acc with
      | none => some (lam, rem)
      | some (_, bestRem) => if rem.length < bestRem.length then some (lam, rem) else acc
    else acc) none

def checkList49 (f : List ℕ → List ℕ → Bool) (F curB : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => f (x :: F) curB && checkList49 f F (x :: curB) xs

def checkBranch49 : ℕ → List ℕ → List ℕ → Bool
  | 0, F, _ => goodLams49.any (fun lam => allGood49 lam F) || isFail49 F
  | k + 1, F, B =>
    match pickLam49 F B with
    | none => false
    | some (_, rem) => checkList49 (checkBranch49 k) F B rem

lemma branch49_ok : checkBranch49 4 [1] [] = true := by decide

def canonSets49 : List (List ℕ) :=
  [[1, 3, 4, 5, 18], [1, 4, 6, 10, 11], [1, 4, 6, 10, 22]]

def failUnits98 : List (List ℕ × ℕ × ℕ) :=
  [([1, 3, 4, 5, 18], 1, 0), ([1, 3, 8, 19, 22], 31, 0), ([1, 4, 6, 10, 11], 1, 1),
   ([1, 4, 6, 10, 22], 1, 2), ([1, 4, 18, 20, 22], 27, 2), ([1, 5, 6, 19, 20], 39, 1),
   ([1, 5, 8, 9, 13], 11, 1), ([1, 5, 12, 19, 20], 39, 2), ([1, 6, 15, 16, 18], 3, 0),
   ([1, 8, 10, 17, 18], 43, 1), ([1, 8, 17, 18, 20], 43, 2), ([1, 9, 10, 16, 19], 5, 0),
   ([1, 11, 12, 13, 20], 45, 0), ([1, 12, 15, 22, 23], 45, 1), ([1, 12, 19, 22, 23], 45, 2)]

lemma failUnits98_ok :
    fails49.all (fun G =>
      failUnits98.any (fun p =>
        p.1 == G && p.2.1 % 2 == 1 && p.2.1 % 7 != 0 &&
        Nat.blt p.2.2 3 &&
        (G.all (fun x => (canonSets49.getD p.2.2 []).contains (distN (p.2.1 * x) 49))) &&
        ((canonSets49.getD p.2.2 []).all (fun y =>
          G.any (fun x => distN (p.2.1 * x) 49 == y))))) = true := by decide

def hasLam98 (D : List ℕ) : Bool :=
  (List.range 49).any (fun k =>
    let lam := k + 1
    D.all (fun x => Nat.ble 14 (distN (lam * x) 98)))

def check98Set (S : List ℕ) : Bool :=
  (List.range 32).all (fun mask =>
    let A := S.zipIdx.map (fun p =>
      if (mask / (2 ^ p.2)) % 2 == 1 then p.1 + 49 else p.1)
    ([7, 14, 21, 28, 35, 42] : List ℕ).all (fun d6 =>
      let D := d6 :: A
      if D.any (fun x => x % 2 == 1) then hasLam98 D else true))

lemma check98_ok : canonSets49.all check98Set = true := by decide


lemma allGood49_append (lam : ℕ) (L1 L2 : List ℕ) :
    allGood49 lam (L1 ++ L2) = (allGood49 lam L1 && allGood49 lam L2) := by
  induction L1 with
  | nil => simp [allGood49]
  | cons x xs ih => simp [allGood49, ih, Bool.and_assoc]

lemma allGood49_iff (lam : ℕ) (L : List ℕ) :
    allGood49 lam L = true ↔ ∀ x ∈ L, good49 lam x = true := by
  induction L with
  | nil => simp [allGood49]
  | cons x xs ih => simp [allGood49, ih]

lemma pickLam49_spec (F B : List ℕ) (lam : ℕ) (rem : List ℕ)
    (h : pickLam49 F B = some (lam, rem)) :
    lam ∈ goodLams49 ∧ allGood49 lam F = true ∧ rem = badForLam49 lam B := by
  unfold pickLam49 at h
  have hgen : ∀ (L : List ℕ) (acc : Option (ℕ × List ℕ)),
      (∀ l r, acc = some (l, r) → l ∈ goodLams49 ∧ allGood49 l F = true ∧ r = badForLam49 l B) →
      (∀ l ∈ L, l ∈ goodLams49) →
      ∀ l r, L.foldl (fun acc lam =>
        if allGood49 lam F then
          let rem := badForLam49 lam B
          match acc with
          | none => some (lam, rem)
          | some (_, bestRem) => if rem.length < bestRem.length then some (lam, rem) else acc
        else acc) acc = some (l, r) →
      l ∈ goodLams49 ∧ allGood49 l F = true ∧ r = badForLam49 l B := by
    intro L
    induction L with
    | nil =>
      intro acc hacc _ l r heq; exact hacc l r heq
    | cons a as ih =>
      intro acc hacc hmem l r heq
      apply ih _ _ (fun x hx => hmem x (List.mem_cons_of_mem a hx)) l r heq
      intro l0 r0 hstep
      dsimp only at hstep
      split_ifs at hstep with hg
      · cases acc with
        | none =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl⟩ := hstep
          exact ⟨hmem a (by simp), hg, rfl⟩
        | some p =>
          simp only at hstep
          split_ifs at hstep with hlt
          · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            obtain ⟨rfl, rfl⟩ := hstep
            exact ⟨hmem a (by simp), hg, rfl⟩
          · exact hacc l0 r0 hstep
      · exact hacc l0 r0 hstep
  exact hgen goodLams49 none (by simp) (fun _ hx => hx) lam rem h

lemma checkList49_sound (f : List ℕ → List ℕ → Bool) (F : List ℕ) :
    ∀ (rem curB rest : List ℕ),
      checkList49 f F curB rem = true →
      (∀ x ∈ rest, x ∉ curB) →
      (∃ x ∈ rest, x ∈ rem) →
      ∃ (x : ℕ) (curB' : List ℕ),
        x ∈ rest ∧ f (x :: F) curB' = true ∧ (∀ y ∈ rest.erase x, y ∉ curB') := by
  intro rem
  induction rem with
  | nil =>
    intro curB rest _ _ ⟨x, _, hnil⟩; simp at hnil
  | cons a as ih =>
    intro curB rest hchk hnotB hex
    simp only [checkList49, Bool.and_eq_true] at hchk
    by_cases ha : a ∈ rest
    · exact ⟨a, curB, ha, hchk.1, fun y hy => hnotB y (List.mem_of_mem_erase hy)⟩
    · have hex' : ∃ x ∈ rest, x ∈ as := by
        obtain ⟨x, hxr, hxa⟩ := hex
        rcases List.mem_cons.mp hxa with rfl | hmem
        · exact (ha hxr).elim
        · exact ⟨x, hxr, hmem⟩
      have hnotB' : ∀ x ∈ rest, x ∉ (a :: curB) := by
        intro x hxr hmem
        rcases List.mem_cons.mp hmem with rfl | hB
        · exact ha hxr
        · exact hnotB x hxr hB
      exact ih (a :: curB) rest hchk.2 hnotB' hex'

lemma checkBranch49_sound : ∀ (k : ℕ) (F B : List ℕ),
    checkBranch49 k F B = true →
    ∀ (rest : List ℕ), rest.length = k →
    (∀ x ∈ rest, x ∈ units49 ∧ x ∉ B) →
    (∃ lam ∈ goodLams49, allGood49 lam (rest ++ F) = true) ∨
    (∃ G ∈ fails49, ∀ g ∈ G, g ∈ rest ++ F) := by
  intro k
  induction k with
  | zero =>
    intro F B hchk rest hlen _
    have hnil : rest = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [checkBranch49, isFail49, Bool.or_eq_true, List.any_eq_true,
      List.all_eq_true, List.contains_iff_mem] at hchk
    simpa using hchk
  | succ k ih =>
    intro F B hchk rest hlen hrest
    simp only [checkBranch49] at hchk
    cases hp : pickLam49 F B with
    | none => rw [hp] at hchk; simp at hchk
    | some p =>
      obtain ⟨lam, rem⟩ := p
      rw [hp] at hchk
      obtain ⟨hlam, hgoodF, rfl⟩ := pickLam49_spec F B lam rem hp
      by_cases hgoodR : allGood49 lam rest = true
      · left; exact ⟨lam, hlam, by rw [allGood49_append, hgoodR, hgoodF]; rfl⟩
      · have hbad : ∃ x ∈ rest, good49 lam x = false := by
          by_contra hall
          push Not at hall
          apply hgoodR
          rw [allGood49_iff]
          intro x hx
          cases hg : good49 lam x
          · exact (hall x hx hg).elim
          · rfl
        obtain ⟨x0, hx0r, hx0bad⟩ := hbad
        have hx0rem : x0 ∈ badForLam49 lam B := by
          unfold badForLam49
          rw [List.mem_filter]
          refine ⟨(hrest x0 hx0r).1, ?_⟩
          have hnb : B.contains x0 = false := by
            cases hc : B.contains x0
            · rfl
            · exact ((hrest x0 hx0r).2 (List.contains_iff_mem.mp hc)).elim
          rw [hx0bad, hnb]; rfl
        obtain ⟨x, curB', hxr, hfk, hnotB'⟩ :=
          checkList49_sound (checkBranch49 k) F (badForLam49 lam B) B rest hchk
            (fun y hy => (hrest y hy).2) ⟨x0, hx0r, hx0rem⟩
        have hlen' : (rest.erase x).length = k := by
          rw [List.length_erase_of_mem hxr, hlen]; omega
        have hrest' : ∀ y ∈ rest.erase x, y ∈ units49 ∧ y ∉ curB' := fun y hy =>
          ⟨(hrest y (List.mem_of_mem_erase hy)).1, hnotB' y hy⟩
        rcases ih (x :: F) curB' hfk (rest.erase x) hlen' hrest' with
          ⟨lam', hlam', hgood'⟩ | ⟨G, hG, hsub⟩
        · left
          refine ⟨lam', hlam', ?_⟩
          rw [allGood49_iff] at hgood' ⊢
          intro y hy
          apply hgood'
          rcases List.mem_append.mp hy with hyr | hyF
          · by_cases hyx : y = x
            · subst hyx; exact List.mem_append_right _ (by simp)
            · exact List.mem_append_left _ ((List.mem_erase_of_ne hyx).mpr hyr)
          · exact List.mem_append_right _ (List.mem_cons_of_mem x hyF)
        · right
          refine ⟨G, hG, fun g hg => ?_⟩
          have hmem := hsub g hg
          rcases List.mem_append.mp hmem with hgr | hgF
          · exact List.mem_append_left _ (List.mem_of_mem_erase hgr)
          · rcases List.mem_cons.mp hgF with rfl | hgF'
            · exact List.mem_append_left _ hxr
            · exact List.mem_append_right _ hgF'

lemma distN_49_props :
    ((List.range 49).all (fun r =>
      if r % 7 == 0 then true else units49.contains (distN r 49))) = true ∧
    ((List.range 49).all (fun lam => (List.range 49).all (fun r =>
      distN (lam * distN r 49) 49 == distN (lam * r) 49))) = true ∧
    (goodLams49.all (fun lam => Nat.blt 0 lam && lam % 7 != 0)) = true ∧
    (fails49.all (fun G => G.length == 5 && G.Nodup)) = true := by decide

lemma distN_98_props :
    ((List.range 98).all (fun r =>
      if r % 7 == 0 && r % 49 != 0 then
        ([7, 14, 21, 28, 35, 42] : List ℕ).contains (distN r 98)
      else true)) = true ∧
    ((List.range 98).all (fun lam => (List.range 98).all (fun r =>
      distN (lam * distN r 98) 98 == distN (lam * r) 98))) = true ∧
    ((List.range 98).all (fun r => distN r 98 % 2 == r % 2)) = true ∧
    ((List.range 98).all (fun r => (List.range 98).all (fun lam =>
      let c := distN (r % 49) 49
      if r == c || r == (98 - c) % 98 then
        distN (lam * r) 98 == distN (lam * c) 98 && r % 2 == c % 2
      else
        distN (lam * r) 98 == distN (lam * (c + 49)) 98 && r % 2 == (c + 49) % 2))) = true := by
  decide

lemma distN_int_bridge {N : ℕ} (hN : 1 ≤ N) (k x : ℤ)
    (h : N ≤ 7 * distN ((k * x) % (N : ℤ)).toNat N) :
    (N : ℤ) ≤ 7 * ((k * x) % (N : ℤ)) ∧ 7 * ((k * x) % (N : ℤ)) ≤ 6 * (N : ℤ) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  have hr0 : 0 ≤ (k * x) % (N : ℤ) := Int.emod_nonneg _ (ne_of_gt hNpos)
  have hrN : (k * x) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hNpos
  set r : ℕ := ((k * x) % (N : ℤ)).toNat
  have hr_eq : (r : ℤ) = (k * x) % (N : ℤ) := Int.toNat_of_nonneg hr0
  have hrlt : r < N := by omega
  unfold distN at h
  rw [Nat.mod_eq_of_lt hrlt] at h
  have h1 : N ≤ 7 * r := le_trans h (Nat.mul_le_mul_left 7 (min_le_left _ _))
  have h2 : N ≤ 7 * (N - r) := le_trans h (Nat.mul_le_mul_left 7 (min_le_right _ _))
  omega

lemma distN_mul_int_mod {N : ℕ} (hN : 1 ≤ N) (lam : ℕ) (x : ℤ) :
    distN (((lam : ℤ) * x) % (N : ℤ)).toNat N = distN (lam * (x % (N : ℤ)).toNat) N := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  have hr0 : 0 ≤ x % (N : ℤ) := Int.emod_nonneg _ (ne_of_gt hNpos)
  have hmod : (((lam : ℤ) * x) % (N : ℤ)).toNat = (lam * (x % (N : ℤ)).toNat) % N := by
    have h1 : ((lam : ℤ) * x) % (N : ℤ) = ((lam : ℤ) * (x % (N : ℤ))) % (N : ℤ) :=
      Int.ModEq.eq (Int.ModEq.mul_left (lam : ℤ) (Int.mod_modEq x (N : ℤ)).symm)
    rw [h1, ← Int.toNat_of_nonneg hr0]
    norm_cast
  unfold distN
  rw [hmod, Nat.mod_mod]

lemma lonely_6_m1 {v : Fin 6 → ℕ}
    (hpos : ∀ i, 0 < v i) (hodd : ∃ i, ¬ 2 ∣ v i)
    (hcard0 : (Finset.univ.filter (fun i : Fin 6 => v7 (v i : ℤ) = 0)).card = 5)
    (hcard1 : (Finset.univ.filter (fun i : Fin 6 => v7 (v i : ℤ) = 1)).card = 1) :
    ∃ t : ℝ, ∀ i : Fin 6, 1 / ((6 : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
  set S0 : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => v7 (v i : ℤ) = 0)
  set S1 : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => v7 (v i : ℤ) = 1)
  obtain ⟨i6, hi6eq⟩ := Finset.card_eq_one.mp hcard1
  have hi6_v : v7 (v i6 : ℤ) = 1 := by
    have : i6 ∈ S1 := by rw [hi6eq]; simp
    exact (Finset.mem_filter.mp this).2
  have hS0_eq : S0 = Finset.univ.erase i6 := by
    have hsub : S0 ⊆ Finset.univ.erase i6 := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩
      rintro rfl
      have := (Finset.mem_filter.mp hi).2; omega
    exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard0])
  have hS0_len : S0.toList.length = 5 := by simp [Finset.length_toList, hcard0]
  rcases hL : S0.toList with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | ⟨i4, _ | _⟩⟩⟩⟩⟩
  · rw [hL] at hS0_len; simp at hS0_len
  · rw [hL] at hS0_len; simp at hS0_len
  · rw [hL] at hS0_len; simp at hS0_len
  · rw [hL] at hS0_len; simp at hS0_len
  · rw [hL] at hS0_len; simp at hS0_len
  swap
  · rw [hL] at hS0_len; simp at hS0_len
  have hmem_S0 : ∀ i : Fin 6, i ≠ i6 ↔ i ∈ ([i0, i1, i2, i3, i4] : List (Fin 6)) := by
    intro i
    have h1 : i ∈ S0 ↔ i ∈ S0.toList := (Finset.mem_toList).symm
    rw [hL, hS0_eq, Finset.mem_erase] at h1
    simpa using h1
  have hnodup_S0 : ([i0, i1, i2, i3, i4] : List (Fin 6)).Nodup := by
    rw [← hL]; exact Finset.nodup_toList S0
  have hv0_of : ∀ i ∈ ([i0, i1, i2, i3, i4] : List (Fin 6)), ¬ (7 : ℤ) ∣ (v i : ℤ) := by
    intro i hi
    have hiS0 : i ∈ S0 := by rw [Finset.mem_toList.symm, hL]; exact hi
    have hv0 : v7 (v i : ℤ) = 0 := (Finset.mem_filter.mp hiS0).2
    intro h7
    have hpos_i : (v i : ℤ) ≠ 0 := by have := hpos i; omega
    have h1 : 1 ≤ v7 (v i : ℤ) := (le_pval_iff prime7 hpos_i).mpr (by simpa using h7)
    omega
  have hi0_cop : IsCoprime (v i0 : ℤ) (49 : ℤ) := by
    have hc7 : IsCoprime (v i0 : ℤ) (7 : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hd : Nat.gcd (v i0) 7 ∣ 7 := Nat.gcd_dvd_right _ _
      rcases (Nat.dvd_prime prime7).mp hd with h1 | h7
      · exact h1
      · exfalso; apply hv0_of i0 (by simp)
        have h7d := Nat.gcd_dvd_left (v i0) 7
        rw [h7] at h7d
        exact Int.natCast_dvd_natCast.mpr h7d
    simpa using hc7.pow_right (n := 2)
  obtain ⟨u0, b0, hub0⟩ := hi0_cop
  let u : ℤ := if u0 % 2 = 1 then u0 else u0 + 49
  have hu_odd : u % 2 = 1 := by dsimp [u]; split_ifs <;> omega
  have hu_mod49 : (u * (v i0 : ℤ)) % 49 = 1 := by
    have h1 : u * (v i0 : ℤ) - 1 = (u - u0) * (v i0 : ℤ) - b0 * 49 := by linarith
    have h49 : (49 : ℤ) ∣ (u - u0) := by
      dsimp [u]; split_ifs
      · simp
      · exact ⟨1, by ring⟩
    have hd : (49 : ℤ) ∣ (u * (v i0 : ℤ) - 1) := by
      rw [h1]; exact dvd_sub (dvd_mul_of_dvd_left h49 _) (dvd_mul_left 49 b0)
    have hcongr : u * (v i0 : ℤ) ≡ 1 [ZMOD 49] :=
      Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hd.neg_right)
    exact hcongr
  have hu7 : ¬ (7 : ℤ) ∣ u := by
    intro h7u
    have h7_49 : (7 : ℤ) ∣ (49 : ℤ) := ⟨7, by norm_num⟩
    have h1 : (7 : ℤ) ∣ (u * (v i0 : ℤ)) % 49 := by
      have hd := Int.mul_ediv_add_emod (u * (v i0 : ℤ)) 49
      have : (u * (v i0 : ℤ)) % 49 = u * (v i0 : ℤ) - 49 * (u * (v i0 : ℤ) / 49) := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left h7u _) (dvd_mul_of_dvd_left h7_49 _)
    rw [hu_mod49] at h1; omega
  let n49 : Fin 6 → ℕ := fun i => distN ((u * (v i : ℤ)) % 49).toNat 49
  have hn49_i0 : n49 i0 = 1 := by dsimp [n49]; rw [hu_mod49]; decide
  have hn49_unit : ∀ i ∈ ([i0, i1, i2, i3, i4] : List (Fin 6)), n49 i ∈ units49 := by
    intro i hi
    have hnd7 : ¬ (7 : ℤ) ∣ (u * (v i : ℤ)) := by
      intro h7
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using prime7)).dvd_or_dvd h7 with h | h
      · exact hu7 h
      · exact hv0_of i hi h
    set r : ℕ := ((u * (v i : ℤ)) % 49).toNat
    have hr0 : 0 ≤ (u * (v i : ℤ)) % 49 := Int.emod_nonneg _ (by norm_num)
    have hr49 : (u * (v i : ℤ)) % 49 < 49 := Int.emod_lt_of_pos _ (by norm_num)
    have hrlt : r < 49 := by omega
    have hr7 : r % 7 ≠ 0 := by
      intro h0
      apply hnd7
      have h7r : (7 : ℤ) ∣ (r : ℤ) := by omega
      have hreq : (r : ℤ) = (u * (v i : ℤ)) % 49 := Int.toNat_of_nonneg hr0
      rw [hreq] at h7r
      have hd := Int.mul_ediv_add_emod (u * (v i : ℤ)) 49
      have h49 : (7 : ℤ) ∣ (49 : ℤ) := ⟨7, by norm_num⟩
      have : u * (v i : ℤ) = 49 * (u * (v i : ℤ) / 49) + (u * (v i : ℤ)) % 49 := by linarith
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left h49 _) h7r
    have hprop := distN_49_props.1
    simp only [List.all_eq_true, List.mem_range] at hprop
    have hspec := hprop r hrlt
    have hbeq : (r % 7 == 0) = false := beq_false_of_ne hr7
    rw [hbeq] at hspec
    simpa [List.contains_iff_mem] using hspec
  have hbranch := checkBranch49_sound 4 [1] [] branch49_ok [n49 i1, n49 i2, n49 i3, n49 i4] rfl
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hn49_unit i1 (by simp), by simp⟩
      · exact ⟨hn49_unit i2 (by simp), by simp⟩
      · exact ⟨hn49_unit i3 (by simp), by simp⟩
      · exact ⟨hn49_unit i4 (by simp), by simp⟩)
  rcases hbranch with ⟨lam, hlam_mem, hgood_all⟩ | ⟨G, hG_mem, hG_sub⟩
  · have hlam_p := distN_49_props.2.2.1
    simp only [List.all_eq_true, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne] at hlam_p
    obtain ⟨hlam_pos, hlam7⟩ := hlam_p lam hlam_mem
    have hlam_lt : lam < 49 := by
      have : goodLams49.all (fun l => Nat.blt l 49) = true := by decide
      simp only [List.all_eq_true, Nat.blt_eq] at this
      exact this lam hlam_mem
    refine discrete_bridge_mul (n := 6) (N := 49) (p := 7) (by omega) (by omega) (by omega)
      v ((lam : ℤ) * u) (fun i => ?_)
    apply distN_int_bridge (N := 49) (by omega)
    rw [mul_assoc, distN_mul_int_mod (N := 49) (by omega)]
    by_cases hi : i = i6
    · subst i
      have hv6_ne : (v i6 : ℤ) ≠ 0 := by have := hpos i6; omega
      have h7d : (7 : ℤ) ∣ (v i6 : ℤ) := by
        have h1 := pval_dvd (p := 7) (v i6 : ℤ)
        change ((7 ^ v7 (v i6 : ℤ) : ℕ) : ℤ) ∣ (v i6 : ℤ) at h1
        rw [hi6_v] at h1; simpa using h1
      have h49nd : ¬ (49 : ℤ) ∣ (v i6 : ℤ) := by
        have h2 := not_dvd_succ_pval prime7 hv6_ne
        change ¬ ((7 ^ (v7 (v i6 : ℤ) + 1) : ℕ) : ℤ) ∣ (v i6 : ℤ) at h2
        rw [hi6_v] at h2; simpa using h2
      have h7prod : (7 : ℤ) ∣ ((lam : ℤ) * (u * (v i6 : ℤ))) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h7d u) _
      have h49prod : ¬ (49 : ℤ) ∣ ((lam : ℤ) * (u * (v i6 : ℤ))) := by
        intro h49
        rcases h7d with ⟨q, hq⟩
        have hq7 : ¬ (7 : ℤ) ∣ q :=
          fun h => h49nd (by rcases h with ⟨t, rfl⟩; exact ⟨t, by linarith⟩)
        have h7mul : (7 : ℤ) ∣ ((lam : ℤ) * u * q) := by
          rcases h49 with ⟨t, ht⟩
          rw [hq] at ht
          refine ⟨t, ?_⟩
          have hmul : 7 * ((lam : ℤ) * u * q) = 7 * (7 * t) := by linarith
          exact mul_left_cancel₀ (by norm_num) hmul
        have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using prime7)
        rcases hp7.dvd_or_dvd h7mul with hlu | hq'
        · rcases hp7.dvd_or_dvd hlu with hl | hu'
          · exact hlam7 (by omega)
          · exact hu7 hu'
        · exact hq7 hq'
      rw [← distN_mul_int_mod (N := 49) (by omega)]
      change 49 ≤ 7 * distN (((lam : ℤ) * (u * (v i6 : ℤ))) % 49).toNat 49
      set r6 : ℕ := (((lam : ℤ) * (u * (v i6 : ℤ))) % 49).toNat
      have hr60 : 0 ≤ ((lam : ℤ) * (u * (v i6 : ℤ))) % 49 := Int.emod_nonneg _ (by norm_num)
      have hr6lt : r6 < 49 := by
        have := Int.emod_lt_of_pos ((lam : ℤ) * (u * (v i6 : ℤ))) (by norm_num : (0 : ℤ) < 49)
        omega
      have hr6eq : (r6 : ℤ) = ((lam : ℤ) * (u * (v i6 : ℤ))) % 49 := Int.toNat_of_nonneg hr60
      have hr6_7 : 7 ∣ r6 := by
        have : (7 : ℤ) ∣ (r6 : ℤ) := by
          rw [hr6eq]
          have hd := Int.mul_ediv_add_emod ((lam : ℤ) * (u * (v i6 : ℤ))) 49
          have hsub : ((lam : ℤ) * (u * (v i6 : ℤ))) % 49 =
              (lam : ℤ) * (u * (v i6 : ℤ)) - 49 * ((lam : ℤ) * (u * (v i6 : ℤ)) / 49) := by linarith
          rw [hsub]
          exact dvd_sub h7prod (dvd_mul_of_dvd_left ⟨7, by norm_num⟩ _)
        exact Int.natCast_dvd_natCast.mp this
      have hr6_ne0 : r6 ≠ 0 := by
        intro h0; apply h49prod
        exact Int.dvd_of_emod_eq_zero (by rw [← hr6eq, h0]; rfl)
      unfold distN; dsimp only; rw [Nat.mod_eq_of_lt hr6lt]
      rcases hr6_7 with ⟨t, ht⟩
      have ht1 : 1 ≤ t := by omega
      have ht6 : t ≤ 6 := by omega
      have hmin : 7 ≤ min r6 (49 - r6) := by omega
      omega
    · have hi_mem : i ∈ ([i0, i1, i2, i3, i4] : List (Fin 6)) := (hmem_S0 i).mp hi
      have hgn : good49 lam (n49 i) = true := by
        rw [allGood49_iff] at hgood_all
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_mem
        rcases hi_mem with rfl | rfl | rfl | rfl | rfl
        · rw [hn49_i0]; exact hgood_all 1 (by simp)
        · exact hgood_all _ (by simp)
        · exact hgood_all _ (by simp)
        · exact hgood_all _ (by simp)
        · exact hgood_all _ (by simp)
      unfold good49 at hgn
      have h7le : 7 ≤ distN (lam * n49 i) 49 := Nat.le_of_ble_eq_true hgn
      have hdist_eq := distN_49_props.2.1
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hdist_eq
      have hrlt : ((u * (v i : ℤ)) % 49).toNat < 49 := by
        have := Int.emod_lt_of_pos (u * (v i : ℤ)) (by norm_num : (0 : ℤ) < 49)
        omega
      have heq := hdist_eq lam hlam_lt ((u * (v i : ℤ)) % 49).toNat hrlt
      dsimp [n49] at h7le
      rw [heq] at h7le
      change 49 ≤ 7 * distN (lam * ((u * (v i : ℤ)) % 49).toNat) 49
      omega
  · have hG_props := distN_49_props.2.2.2
    simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hG_props
    obtain ⟨hGlen, hGnd⟩ := hG_props G hG_mem
    have hS_eq : ∀ y ∈ ([n49 i1, n49 i2, n49 i3, n49 i4, 1] : List ℕ), y ∈ G := by
      have hsubF : G.toFinset ⊆ ([n49 i1, n49 i2, n49 i3, n49 i4, 1] : List ℕ).toFinset := by
        intro g hg
        exact List.mem_toFinset.mpr (hG_sub g (List.mem_toFinset.mp hg))
      have hcardG : G.toFinset.card = 5 := by
        rw [List.toFinset_card_of_nodup (of_decide_eq_true hGnd), hGlen]
      have hcardR : ([n49 i1, n49 i2, n49 i3, n49 i4, 1] : List ℕ).toFinset.card ≤ 5 :=
        le_trans (List.toFinset_card_le _) (by simp)
      have heqF : G.toFinset = ([n49 i1, n49 i2, n49 i3, n49 i4, 1] : List ℕ).toFinset :=
        Finset.eq_of_subset_of_card_le hsubF (by omega)
      intro y hy
      exact List.mem_toFinset.mp (heqF ▸ List.mem_toFinset.mpr hy)
    have hfu := failUnits98_ok
    simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      bne_iff_ne, Nat.blt_eq, List.contains_iff_mem] at hfu
    obtain ⟨⟨G', w, idx⟩, _, ⟨⟨⟨⟨⟨hGeq, hw2⟩, hw7⟩, hidx3⟩, hmap_to⟩, hmap_onto⟩⟩ := hfu G hG_mem
    dsimp only at hGeq hw2 hw7 hidx3 hmap_to hmap_onto
    subst hGeq
    set C : List ℕ := canonSets49.getD idx []
    have hC_mem : C ∈ canonSets49 := by
      dsimp [C, canonSets49]; interval_cases idx <;> simp
    have hC_len : C.length = 5 := by
      dsimp [C, canonSets49]; interval_cases idx <;> rfl
    have hC_lt49 : ∀ c ∈ C, c < 49 := by
      have : canonSets49.all (fun S => S.all (fun c => Nat.blt c 49)) = true := by decide
      simp only [List.all_eq_true, Nat.blt_eq] at this
      exact this C hC_mem
    set U : ℤ := (w : ℤ) * u
    have hU_odd : U % 2 = 1 := by
      dsimp [U]
      have hw_mod : (w : ℤ) % 2 = 1 := by omega
      rw [Int.mul_emod, hw_mod, hu_odd]; norm_num
    have hU7 : ¬ (7 : ℤ) ∣ U := by
      intro h7
      rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using prime7)).dvd_or_dvd h7 with h | h
      · exact hw7 (by omega)
      · exact hu7 h
    have hmap49 : ∀ i ∈ ([i0, i1, i2, i3, i4] : List (Fin 6)),
        distN ((U * (v i : ℤ)) % 49).toNat 49 = distN (w * n49 i) 49 := by
      intro i _
      dsimp [U, n49]
      rw [mul_assoc, show (49 : ℤ) = ((49 : ℕ) : ℤ) from rfl,
        distN_mul_int_mod (N := 49) (by omega)]
      change distN (w * ((u * (v i : ℤ)) % 49).toNat) 49 =
        distN (w * distN ((u * (v i : ℤ)) % 49).toNat 49) 49
      have hdist_eq := distN_49_props.2.1
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hdist_eq
      have hrlt : ((u * (v i : ℤ)) % 49).toNat < 49 := by
        have := Int.emod_lt_of_pos (u * (v i : ℤ)) (by norm_num : (0 : ℤ) < 49); omega
      have hwm : distN ((w % 49) * distN ((u * (v i : ℤ)) % 49).toNat 49) 49 =
          distN ((w % 49) * ((u * (v i : ℤ)) % 49).toNat) 49 :=
        hdist_eq (w % 49) (Nat.mod_lt w (by omega)) _ hrlt
      have hmod_left : ∀ a b : ℕ, distN (a * b) 49 = distN ((a % 49) * b) 49 := by
        intro a b
        have h := Nat.ModEq.mul_right b (Nat.mod_modEq a 49)
        rw [Nat.ModEq] at h
        unfold distN; dsimp only; rw [← h]
      have hmod1 := hmod_left w (distN ((u * (v i : ℤ)) % 49).toNat 49)
      have hmod2 := hmod_left w ((u * (v i : ℤ)) % 49).toNat
      rw [hmod1, hmod2, hwm]
    have hhit_C : ∀ c ∈ C, ∃ i ∈ ([i0, i1, i2, i3, i4] : List (Fin 6)),
        distN ((U * (v i : ℤ)) % 49).toNat 49 = c := by
      intro c hc
      obtain ⟨g, hgG, hgc⟩ := hmap_onto c hc
      have hgS := hG_sub g hgG
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgS
      rcases hgS with (rfl | rfl | rfl | rfl) | rfl
      · exact ⟨i1, by simp, by rw [hmap49 i1 (by simp), hgc]⟩
      · exact ⟨i2, by simp, by rw [hmap49 i2 (by simp), hgc]⟩
      · exact ⟨i3, by simp, by rw [hmap49 i3 (by simp), hgc]⟩
      · exact ⟨i4, by simp, by rw [hmap49 i4 (by simp), hgc]⟩
      · exact ⟨i0, by simp, by rw [hmap49 i0 (by simp), hn49_i0, hgc]⟩
    have hto_C : ∀ i ∈ ([i0, i1, i2, i3, i4] : List (Fin 6)),
        distN ((U * (v i : ℤ)) % 49).toNat 49 ∈ C := by
      intro i hi
      rw [hmap49 i hi]
      apply hmap_to (n49 i)
      apply hS_eq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · rw [hn49_i0]; simp
      · simp
      · simp
      · simp
      · simp
    have hC_nd : C.Nodup := by
      dsimp [C, canonSets49]; interval_cases idx <;> decide
    rcases hC_eq : C with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩⟩
    · rw [hC_eq] at hC_len; simp at hC_len
    · rw [hC_eq] at hC_len; simp at hC_len
    · rw [hC_eq] at hC_len; simp at hC_len
    · rw [hC_eq] at hC_len; simp at hC_len
    · rw [hC_eq] at hC_len; simp at hC_len
    swap
    · rw [hC_eq] at hC_len; simp at hC_len
    obtain ⟨j0, hj0m, hj0c⟩ := hhit_C c0 (by rw [hC_eq]; simp)
    obtain ⟨j1, hj1m, hj1c⟩ := hhit_C c1 (by rw [hC_eq]; simp)
    obtain ⟨j2, hj2m, hj2c⟩ := hhit_C c2 (by rw [hC_eq]; simp)
    obtain ⟨j3, hj3m, hj3c⟩ := hhit_C c3 (by rw [hC_eq]; simp)
    obtain ⟨j4, hj4m, hj4c⟩ := hhit_C c4 (by rw [hC_eq]; simp)
    have hbij : ∀ i ∈ ([i0, i1, i2, i3, i4] : List (Fin 6)),
        i ∈ ([j0, j1, j2, j3, j4] : List (Fin 6)) := by
      have hsubJ : ([j0, j1, j2, j3, j4] : List (Fin 6)).toFinset ⊆
          ([i0, i1, i2, i3, i4] : List (Fin 6)).toFinset := by
        intro j hj
        rw [List.mem_toFinset] at hj ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl <;> assumption
      have himg : (([j0, j1, j2, j3, j4] : List (Fin 6)).toFinset.image
          (fun i => distN ((U * (v i : ℤ)) % 49).toNat 49)) = C.toFinset := by
        rw [hC_eq]; ext x
        simp [hj0c, hj1c, hj2c, hj3c, hj4c]
      have hcardJ : 5 ≤ ([j0, j1, j2, j3, j4] : List (Fin 6)).toFinset.card := by
        have h1 : C.toFinset.card = 5 := by rw [List.toFinset_card_of_nodup hC_nd, hC_len]
        rw [← h1, ← himg]; exact Finset.card_image_le
      have hcardI : ([i0, i1, i2, i3, i4] : List (Fin 6)).toFinset.card = 5 := by
        rw [List.toFinset_card_of_nodup hnodup_S0]; rfl
      have heqJI := Finset.eq_of_subset_of_card_le hsubJ (by omega)
      intro i hi
      exact List.mem_toFinset.mp (heqJI.symm ▸ List.mem_toFinset.mpr hi)
    let r98 : Fin 6 → ℕ := fun i => ((U * (v i : ℤ)) % 98).toNat
    have hr98_lt : ∀ i, r98 i < 98 := fun i => by
      dsimp [r98]
      have := Int.emod_lt_of_pos (U * (v i : ℤ)) (by norm_num : (0 : ℤ) < 98); omega
    have hr98_mod49 : ∀ i, r98 i % 49 = ((U * (v i : ℤ)) % 49).toNat := by
      intro i
      have h0 : 0 ≤ (U * (v i : ℤ)) % 98 := Int.emod_nonneg _ (by norm_num)
      have h1 : ((U * (v i : ℤ)) % 98) % 49 = (U * (v i : ℤ)) % 49 :=
        Int.emod_emod_of_dvd _ ⟨2, by norm_num⟩
      have h2 : (((r98 i : ℕ) : ℤ) % 49) = (U * (v i : ℤ)) % 49 := by
        dsimp [r98]; rw [Int.toNat_of_nonneg h0, h1]
      have h3 : ((r98 i % 49 : ℕ) : ℤ) = (U * (v i : ℤ)) % 49 := by
        rw [Int.natCast_emod]; exact h2
      have h0' : 0 ≤ (U * (v i : ℤ)) % 49 := Int.emod_nonneg _ (by norm_num)
      have h4 : (((U * (v i : ℤ)) % 49).toNat : ℤ) = (U * (v i : ℤ)) % 49 :=
        Int.toNat_of_nonneg h0'
      exact Int.ofNat.inj (h3.trans h4.symm)
    let bitOf : Fin 6 → ℕ → ℕ := fun i c =>
      if r98 i = c ∨ r98 i = (98 - c) % 98 then 0 else 1
    let b0 := bitOf j0 c0
    let b1 := bitOf j1 c1
    let b2 := bitOf j2 c2
    let b3 := bitOf j3 c3
    let b4 := bitOf j4 c4
    let mask : ℕ := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4
    have hmask_lt : mask < 32 := by
      have hb0 : b0 ≤ 1 := by dsimp [b0, bitOf]; split_ifs <;> omega
      have hb1 : b1 ≤ 1 := by dsimp [b1, bitOf]; split_ifs <;> omega
      have hb2 : b2 ≤ 1 := by dsimp [b2, bitOf]; split_ifs <;> omega
      have hb3 : b3 ≤ 1 := by dsimp [b3, bitOf]; split_ifs <;> omega
      have hb4 : b4 ≤ 1 := by dsimp [b4, bitOf]; split_ifs <;> omega
      dsimp [mask]; omega
    have hbit_extract :
        mask % 2 = b0 ∧ (mask / 2) % 2 = b1 ∧ (mask / 4) % 2 = b2 ∧
        (mask / 8) % 2 = b3 ∧ (mask / 16) % 2 = b4 := by
      have hb0 : b0 = 0 ∨ b0 = 1 := by dsimp [b0, bitOf]; split_ifs <;> omega
      have hb1 : b1 = 0 ∨ b1 = 1 := by dsimp [b1, bitOf]; split_ifs <;> omega
      have hb2 : b2 = 0 ∨ b2 = 1 := by dsimp [b2, bitOf]; split_ifs <;> omega
      have hb3 : b3 = 0 ∨ b3 = 1 := by dsimp [b3, bitOf]; split_ifs <;> omega
      have hb4 : b4 = 0 ∨ b4 = 1 := by dsimp [b4, bitOf]; split_ifs <;> omega
      dsimp [mask]
      rcases hb0 with h0 | h0 <;> rcases hb1 with h1 | h1 <;>
        rcases hb2 with h2 | h2 <;> rcases hb3 with h3 | h3 <;>
        rcases hb4 with h4 | h4 <;> simp [h0, h1, h2, h3, h4]
    let d6r : ℕ := distN (r98 i6) 98
    have hd6r_mem : d6r ∈ ([7, 14, 21, 28, 35, 42] : List ℕ) := by
      have hv6_ne : (v i6 : ℤ) ≠ 0 := by have := hpos i6; omega
      have h7d : (7 : ℤ) ∣ (v i6 : ℤ) := by
        have h1 := pval_dvd (p := 7) (v i6 : ℤ)
        change ((7 ^ v7 (v i6 : ℤ) : ℕ) : ℤ) ∣ (v i6 : ℤ) at h1
        rw [hi6_v] at h1; simpa using h1
      have h49nd : ¬ (49 : ℤ) ∣ (v i6 : ℤ) := by
        have h2 := not_dvd_succ_pval prime7 hv6_ne
        change ¬ ((7 ^ (v7 (v i6 : ℤ) + 1) : ℕ) : ℤ) ∣ (v i6 : ℤ) at h2
        rw [hi6_v] at h2; simpa using h2
      have h7r : r98 i6 % 7 = 0 := by
        have h0 : 0 ≤ (U * (v i6 : ℤ)) % 98 := Int.emod_nonneg _ (by norm_num)
        have h7p : (7 : ℤ) ∣ (U * (v i6 : ℤ)) := dvd_mul_of_dvd_right h7d U
        have hd := Int.mul_ediv_add_emod (U * (v i6 : ℤ)) 98
        have h7m : (7 : ℤ) ∣ ((U * (v i6 : ℤ)) % 98) := by
          have : (U * (v i6 : ℤ)) % 98 = U * (v i6 : ℤ) - 98 * ((U * (v i6 : ℤ)) / 98) := by
            linarith
          rw [this]; exact dvd_sub h7p (dvd_mul_of_dvd_left ⟨14, by norm_num⟩ _)
        have hreq : (r98 i6 : ℤ) = (U * (v i6 : ℤ)) % 98 := Int.toNat_of_nonneg h0
        omega
      have h49r : r98 i6 % 49 ≠ 0 := by
        intro h0
        apply h49nd
        have h49p : (49 : ℤ) ∣ (U * (v i6 : ℤ)) := by
          have h0' : 0 ≤ (U * (v i6 : ℤ)) % 98 := Int.emod_nonneg _ (by norm_num)
          have hreq : (r98 i6 : ℤ) = (U * (v i6 : ℤ)) % 98 := Int.toNat_of_nonneg h0'
          have h49m : (49 : ℤ) ∣ ((U * (v i6 : ℤ)) % 98) := by omega
          have hd := Int.mul_ediv_add_emod (U * (v i6 : ℤ)) 98
          have : U * (v i6 : ℤ) = 98 * ((U * (v i6 : ℤ)) / 98) + (U * (v i6 : ℤ)) % 98 := by
            linarith
          rw [this]; exact dvd_add (dvd_mul_of_dvd_left ⟨2, by norm_num⟩ _) h49m
        rcases h7d with ⟨q, hq⟩
        have h7q : (7 : ℤ) ∣ (U * q) := by
          rcases h49p with ⟨t, ht⟩
          rw [hq] at ht
          refine ⟨t, ?_⟩
          have hmul : 7 * (U * q) = 7 * (7 * t) := by linarith
          exact mul_left_cancel₀ (by norm_num) hmul
        rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using prime7)).dvd_or_dvd h7q with h | h
        · exact (hU7 h).elim
        · rcases h with ⟨t, rfl⟩; exact ⟨t, by linarith⟩
      have hp := distN_98_props.1
      simp only [List.all_eq_true, List.mem_range] at hp
      have hs := hp (r98 i6) (hr98_lt i6)
      have hb : (r98 i6 % 7 == 0 && r98 i6 % 49 != 0) = true := by
        simp [h7r, h49r]
      rw [hb] at hs
      simpa [d6r, List.contains_iff_mem] using hs
    have hrep_spec : ∀ (i : Fin 6) (c : ℕ), distN ((U * (v i : ℤ)) % 49).toNat 49 = c →
        ∀ (lam : ℕ), lam < 98 →
        let rep := if bitOf i c = 1 then c + 49 else c
        distN (lam * r98 i) 98 = distN (lam * rep) 98 ∧ r98 i % 2 = rep % 2 := by
      intro i c hc lam hlam
      have hprop := distN_98_props.2.2.2
      simp only [List.all_eq_true, List.mem_range] at hprop
      have hs := hprop (r98 i) (hr98_lt i) lam hlam
      have hc' : distN (r98 i % 49) 49 = c := by rw [hr98_mod49 i]; exact hc
      rw [hc'] at hs
      dsimp only [bitOf]
      by_cases hor : r98 i = c ∨ r98 i = (98 - c) % 98
      · have htrue : (r98 i == c || r98 i == (98 - c) % 98) = true := by
          rcases hor with h | h <;> simp [h]
        rw [htrue] at hs; simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at hs
        simp [hor, hs]
      · have hfalse : (r98 i == c || r98 i == (98 - c) % 98) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact not_or.mp hor
        rw [hfalse] at hs; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          beq_iff_eq] at hs
        simp [hor, hs]
    let A98 : List ℕ := C.zipIdx.map (fun p =>
      if (mask / (2 ^ p.2)) % 2 == 1 then p.1 + 49 else p.1)
    have hA98_eq : A98 =
        [if b0 = 1 then c0 + 49 else c0,
         if b1 = 1 then c1 + 49 else c1,
         if b2 = 1 then c2 + 49 else c2,
         if b3 = 1 then c3 + 49 else c3,
         if b4 = 1 then c4 + 49 else c4] := by
      dsimp [A98]
      rw [hC_eq]
      simp [List.zipIdx, hbit_extract.1, hbit_extract.2.1, hbit_extract.2.2.1,
        hbit_extract.2.2.2.1, hbit_extract.2.2.2.2]
    have hD_odd : (d6r :: A98).any (fun x => x % 2 == 1) = true := by
      obtain ⟨iodd, hiodd⟩ := hodd
      have hr_odd : r98 iodd % 2 = 1 := by
        have hv_odd : (v iodd : ℤ) % 2 = 1 := by omega
        have hprod : (U * (v iodd : ℤ)) % 2 = 1 := by
          rw [Int.mul_emod, hU_odd, hv_odd]; norm_num
        have h0 : 0 ≤ (U * (v iodd : ℤ)) % 98 := Int.emod_nonneg _ (by norm_num)
        have hreq : (r98 iodd : ℤ) = (U * (v iodd : ℤ)) % 98 := Int.toNat_of_nonneg h0
        have h2 : ((U * (v iodd : ℤ)) % 98) % 2 = (U * (v iodd : ℤ)) % 2 :=
          Int.emod_emod_of_dvd _ ⟨49, by norm_num⟩
        omega
      rw [List.any_eq_true]
      by_cases hi6 : iodd = i6
      · subst hi6
        refine ⟨d6r, by simp, ?_⟩
        have hp := distN_98_props.2.2.1
        simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hp
        have heq := hp (r98 iodd) (hr98_lt iodd)
        dsimp [d6r]; rw [heq, hr_odd]; rfl
      · have hmJ := hbij iodd ((hmem_S0 iodd).mp hi6)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmJ
        rw [hA98_eq]
        rcases hmJ with rfl | rfl | rfl | rfl | rfl
        · refine ⟨if b0 = 1 then c0 + 49 else c0, by simp, ?_⟩
          have := (hrep_spec iodd c0 hj0c 1 (by omega)).2
          dsimp [b0]; rw [← this, hr_odd]; rfl
        · refine ⟨if b1 = 1 then c1 + 49 else c1, by simp, ?_⟩
          have := (hrep_spec iodd c1 hj1c 1 (by omega)).2
          dsimp [b1]; rw [← this, hr_odd]; rfl
        · refine ⟨if b2 = 1 then c2 + 49 else c2, by simp, ?_⟩
          have := (hrep_spec iodd c2 hj2c 1 (by omega)).2
          dsimp [b2]; rw [← this, hr_odd]; rfl
        · refine ⟨if b3 = 1 then c3 + 49 else c3, by simp, ?_⟩
          have := (hrep_spec iodd c3 hj3c 1 (by omega)).2
          dsimp [b3]; rw [← this, hr_odd]; rfl
        · refine ⟨if b4 = 1 then c4 + 49 else c4, by simp, ?_⟩
          have := (hrep_spec iodd c4 hj4c 1 (by omega)).2
          dsimp [b4]; rw [← this, hr_odd]; rfl
    have h98 := check98_ok
    rw [List.all_eq_true] at h98
    have hset98 := h98 C hC_mem
    unfold check98Set at hset98
    simp only [List.all_eq_true, List.mem_range] at hset98
    have hlam98 := hset98 mask hmask_lt d6r hd6r_mem
    change (if (d6r :: A98).any (fun x => x % 2 == 1) then hasLam98 (d6r :: A98) else true) = true
      at hlam98
    rw [hD_odd] at hlam98
    simp only [ite_true, hasLam98, List.any_eq_true, List.mem_range, List.all_eq_true] at hlam98
    obtain ⟨k98, hk98_lt, hgood98⟩ := hlam98
    set lam : ℕ := k98 + 1
    have hlam_lt98 : lam < 98 := by omega
    refine discrete_bridge_mul (n := 6) (N := 98) (p := 7) (by omega) (by omega) (by omega)
      v ((lam : ℤ) * U) (fun i => ?_)
    apply distN_int_bridge (N := 98) (by omega)
    rw [mul_assoc, distN_mul_int_mod (N := 98) (by omega)]
    change 98 ≤ 7 * distN (lam * r98 i) 98
    by_cases hi6 : i = i6
    · subst i
      have h14 : 14 ≤ distN (lam * d6r) 98 :=
        Nat.le_of_ble_eq_true (hgood98 d6r (by simp))
      have hp := distN_98_props.2.1
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hp
      have heq := hp lam hlam_lt98 (r98 i6) (hr98_lt i6)
      dsimp [d6r] at h14; rw [heq] at h14; omega
    · have hmJ := hbij i ((hmem_S0 i).mp hi6)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmJ
      rw [hA98_eq] at hgood98
      rcases hmJ with rfl | rfl | rfl | rfl | rfl
      · have h14 : 14 ≤ distN (lam * (if b0 = 1 then c0 + 49 else c0)) 98 :=
          Nat.le_of_ble_eq_true (hgood98 _ (by simp))
        dsimp [b0] at h14
        rw [(hrep_spec i c0 hj0c lam hlam_lt98).1]; omega
      · have h14 : 14 ≤ distN (lam * (if b1 = 1 then c1 + 49 else c1)) 98 :=
          Nat.le_of_ble_eq_true (hgood98 _ (by simp))
        dsimp [b1] at h14
        rw [(hrep_spec i c1 hj1c lam hlam_lt98).1]; omega
      · have h14 : 14 ≤ distN (lam * (if b2 = 1 then c2 + 49 else c2)) 98 :=
          Nat.le_of_ble_eq_true (hgood98 _ (by simp))
        dsimp [b2] at h14
        rw [(hrep_spec i c2 hj2c lam hlam_lt98).1]; omega
      · have h14 : 14 ≤ distN (lam * (if b3 = 1 then c3 + 49 else c3)) 98 :=
          Nat.le_of_ble_eq_true (hgood98 _ (by simp))
        dsimp [b3] at h14
        rw [(hrep_spec i c3 hj3c lam hlam_lt98).1]; omega
      · have h14 : 14 ≤ distN (lam * (if b4 = 1 then c4 + 49 else c4)) 98 :=
          Nat.le_of_ble_eq_true (hgood98 _ (by simp))
        dsimp [b4] at h14
        rw [(hrep_spec i c4 hj4c lam hlam_lt98).1]; omega


def Good5 (m : ℕ) (A : Finset ℤ) : Prop :=
  ∃ lam : ℤ, ¬ (7 : ℤ) ∣ lam ∧
    ∀ x ∈ A, q7 m (lam * x) ≠ 0 ∧ q7 m (lam * x) ≠ (-1 : ZMod 7)

lemma not_dvd7_mul {a b : ℤ} (ha : ¬ (7 : ℤ) ∣ a) (hb : ¬ (7 : ℤ) ∣ b) :
    ¬ (7 : ℤ) ∣ (a * b) := by
  intro h
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using prime7)
  rcases hp7.dvd_or_dvd h with h1 | h2
  · exact ha h1
  · exact hb h2

lemma not_dvd7_lambda {m j : ℕ} (hjm : j < m) (k : ℤ) :
    ¬ (7 : ℤ) ∣ (1 + k * ((7 ^ (m - j) : ℕ) : ℤ)) :=
  lambda_coprime prime7 (by omega) k

lemma not_dvd7_zmod_val {u : ZMod 7} (hu : u ≠ 0) : ¬ (7 : ℤ) ∣ (u.val : ℤ) := by
  have hlt : u.val < 7 := ZMod.val_lt u
  have hpos : 0 < u.val := by
    by_contra h0
    apply hu
    have hval0 : u.val = 0 := by omega
    rw [← ZMod.natCast_zmod_val u, hval0]; rfl
  omega

lemma good5_scale {m : ℕ} {A : Finset ℤ} {u : ℤ} (hu : ¬ (7 : ℤ) ∣ u)
    (h : Good5 m (A.image (fun x => u * x))) : Good5 m A := by
  obtain ⟨lam, hlam, hgood⟩ := h
  refine ⟨lam * u, not_dvd7_mul hlam hu, fun x hx => ?_⟩
  have := hgood (u * x) (Finset.mem_image_of_mem _ hx)
  simpa [mul_assoc] using this

lemma good5_of_sec5 {m : ℕ} (hm : 1 ≤ m) {A : Finset ℤ}
    (hcard : A.card ≤ 4) (hA : ∀ x ∈ A, ¬ (7 : ℤ) ∣ x) : Good5 m A := by
  obtain ⟨s, hs1, hs5, k, hk⟩ := sec5_solve_four hm hcard hA
  have hs7 : ¬ (7 : ℤ) ∣ (s : ℤ) := by omega
  have hlam : ¬ (7 : ℤ) ∣ (1 + k * ((7 ^ m : ℕ) : ℤ)) := by
    have := not_dvd7_lambda (m := m) (j := 0) (by omega) k
    simpa using this
  refine ⟨(1 + k * ((7 ^ m : ℕ) : ℤ)) * (s : ℤ), not_dvd7_mul hlam hs7, fun x hx => ?_⟩
  simpa [mul_assoc] using hk x hx

lemma good5_of_hasShift7 {m : ℕ} (hm : 1 ≤ m) {c : ZMod 7} (hc : c ≠ 0)
    {A : Finset ℤ} {B1 B2 B4 : Finset (ZMod 7)}
    (hA : ∀ x ∈ A, ¬ (7 : ℤ) ∣ x ∧
      ((r7 x = c ∧ q7 m x ∈ B1) ∨ (r7 x = 2 * c ∧ q7 m x ∈ B2) ∨
       (r7 x = 4 * c ∧ q7 m x ∈ B4)))
    (hs : hasShift7 B1 B2 B4) : Good5 m A := by
  obtain ⟨k, hk⟩ := finish_from_hasShift7_unit hm hc
    (fun x hx => ⟨v7_eq_zero_of_not_dvd (hA x hx).1, (hA x hx).2⟩) hs
  have hlam : ¬ (7 : ℤ) ∣ (1 + k * ((7 ^ m : ℕ) : ℤ)) := by
    have := not_dvd7_lambda (m := m) (j := 0) (by omega) k
    simpa using this
  exact ⟨1 + k * ((7 ^ m : ℕ) : ℤ), hlam, hk⟩

lemma v7_sub_pos {x y : ℤ} (hxy : x ≠ y) (h7 : (7 : ℤ) ∣ (x - y)) : 1 ≤ v7 (x - y) :=
  (le_pval_iff prime7 (sub_ne_zero.mpr hxy)).mpr (by simpa using h7)

lemma v7_le_m_of_not_dvd {m : ℕ} {z : ℤ} (hnd : ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ z) : v7 z ≤ m := by
  by_contra hgt
  have hge : m + 1 ≤ v7 z := by omega
  have hz0 : z ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero _)
  exact hnd ((le_pval_iff prime7 hz0).mp hge)

lemma r7_eq_iff_dvd7 {x y : ℤ} (hx : ¬ (7 : ℤ) ∣ x) (hy : ¬ (7 : ℤ) ∣ y) :
    r7 x = r7 y ↔ (7 : ℤ) ∣ (x - y) := by
  have hvx : v7 x = 0 := v7_eq_zero_of_not_dvd hx
  have hvy : v7 y = 0 := v7_eq_zero_of_not_dvd hy
  have hrx : r7 x = (x : ZMod 7) := by
    unfold r7 rval; change ((x / ((7 ^ v7 x : ℕ) : ℤ)) : ZMod 7) = _; rw [hvx]; simp
  have hry : r7 y = (y : ZMod 7) := by
    unfold r7 rval; change ((y / ((7 ^ v7 y : ℕ) : ℤ)) : ZMod 7) = _; rw [hvy]; simp
  rw [hrx, hry, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

lemma dvd7_two_mul_sub {x y : ℤ} (hx : ¬ (7 : ℤ) ∣ x) (hy : ¬ (7 : ℤ) ∣ y)
    (hr : r7 y = 2 * r7 x) : (7 : ℤ) ∣ (2 * x - y) := by
  have hvx : v7 x = 0 := v7_eq_zero_of_not_dvd hx
  have hvy : v7 y = 0 := v7_eq_zero_of_not_dvd hy
  have hrx : r7 x = (x : ZMod 7) := by
    unfold r7 rval; change ((x / ((7 ^ v7 x : ℕ) : ℤ)) : ZMod 7) = _; rw [hvx]; simp
  have hry : r7 y = (y : ZMod 7) := by
    unfold r7 rval; change ((y / ((7 ^ v7 y : ℕ) : ℤ)) : ZMod 7) = _; rw [hvy]; simp
  change ((7 : ℕ) : ℤ) ∣ (2 * x - y)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← hrx, ← hry, hr]; ring

lemma r7_sub_of_eq_val {x y : ℤ} (hv : v7 x = v7 y)
    (hr : r7 x ≠ r7 y) : v7 (x - y) = v7 x ∧ r7 (x - y) = r7 x - r7 y := by
  set h : ℕ := v7 x
  have hdx : ((7 ^ h : ℕ) : ℤ) ∣ x := pval_dvd x
  have hdy : ((7 ^ h : ℕ) : ℤ) ∣ y := hv ▸ pval_dvd y
  obtain ⟨a, ha⟩ := hdx
  obtain ⟨b, hb⟩ := hdy
  have h7hpos : ((7 ^ h : ℕ) : ℤ) ≠ 0 := by positivity
  have hrx : r7 x = (a : ZMod 7) := by
    unfold r7 rval; change ((x / ((7 ^ h : ℕ) : ℤ)) : ZMod 7) = _
    rw [ha, Int.mul_ediv_cancel_left _ h7hpos]
  have hry : r7 y = (b : ZMod 7) := by
    unfold r7 rval; change ((y / ((7 ^ v7 y : ℕ) : ℤ)) : ZMod 7) = _
    rw [← hv, hb, Int.mul_ediv_cancel_left _ h7hpos]
  have hab : ¬ (7 : ℤ) ∣ (a - b) := by
    intro hd
    apply hr
    rw [hrx, hry, ← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
  have hsub : x - y = ((7 ^ h : ℕ) : ℤ) * (a - b) := by rw [ha, hb]; ring
  have hne : x - y ≠ 0 := by
    rw [hsub]; exact mul_ne_zero h7hpos (ne_zero_of_not_dvd7 hab)
  have hval : v7 (x - y) = h := by
    apply (pval_eq_iff prime7 hne).mpr
    refine ⟨⟨a - b, hsub⟩, ?_⟩
    intro ⟨t, ht⟩
    apply hab
    refine ⟨t, ?_⟩
    have hmul : ((7 ^ h : ℕ) : ℤ) * (a - b) = ((7 ^ h : ℕ) : ℤ) * (7 * t) := by
      rw [← hsub, ht]; push_cast [pow_succ]; ring
    exact mul_left_cancel₀ h7hpos hmul
  refine ⟨hval, ?_⟩
  unfold r7 rval
  change (((x - y) / ((7 ^ v7 (x - y) : ℕ) : ℤ)) : ZMod 7) = r7 x - r7 y
  rw [hval, hsub, Int.mul_ediv_cancel_left _ h7hpos, hrx, hry, Int.cast_sub]

lemma v7_sub_gt_of_eq_r7 {x y : ℤ} (hv : v7 x = v7 y)
    (hr : r7 x = r7 y) (hne : x ≠ y) : v7 x < v7 (x - y) := by
  set h : ℕ := v7 x
  have hdx : ((7 ^ h : ℕ) : ℤ) ∣ x := pval_dvd (p := 7) x
  obtain ⟨a, ha⟩ := hdx
  have hdy : ((7 ^ h : ℕ) : ℤ) ∣ y := by
    have := pval_dvd (p := 7) y; change ((7 ^ v7 y : ℕ) : ℤ) ∣ y at this; rwa [← hv] at this
  obtain ⟨b, hb⟩ := hdy
  have h7hpos : ((7 ^ h : ℕ) : ℤ) ≠ 0 := by positivity
  have hrx : r7 x = (a : ZMod 7) := by
    unfold r7 rval; change ((x / ((7 ^ h : ℕ) : ℤ)) : ZMod 7) = _
    rw [ha, Int.mul_ediv_cancel_left _ h7hpos]
  have hry : r7 y = (b : ZMod 7) := by
    unfold r7 rval; change ((y / ((7 ^ v7 y : ℕ) : ℤ)) : ZMod 7) = _
    rw [← hv, hb, Int.mul_ediv_cancel_left _ h7hpos]
  have hab : (7 : ℤ) ∣ (a - b) := by
    change ((7 : ℕ) : ℤ) ∣ (a - b)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ← hrx, ← hry, hr, sub_self]
  obtain ⟨t, ht⟩ := hab
  have hdvd : ((7 ^ (h + 1) : ℕ) : ℤ) ∣ (x - y) := by
    refine ⟨t, ?_⟩
    rw [ha, hb]
    have : ((7 ^ h : ℕ) : ℤ) * a - ((7 ^ h : ℕ) : ℤ) * b = ((7 ^ h : ℕ) : ℤ) * (a - b) := by ring
    rw [this, ht]; push_cast [pow_succ]; ring
  have hle : h + 1 ≤ v7 (x - y) := (le_pval_iff prime7 (sub_ne_zero.mpr hne)).mpr hdvd
  omega

lemma v7_add_gt_of_neg_r7 {x y : ℤ} (hv : v7 x = v7 y)
    (hr : r7 x = -r7 y) (hne : x + y ≠ 0) : v7 x < v7 (x + y) := by
  have h1 := v7_sub_gt_of_eq_r7 (x := x) (y := -y)
    (by unfold v7; rw [pval_neg]; exact hv) (by unfold r7; rw [rval_neg]; exact hr)
    (by intro heq; apply hne; linarith)
  simpa [sub_neg_eq_add] using h1

lemma v7_sub_eq_min {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : v7 y < v7 x) :
    v7 (x - y) = v7 y := by
  have hne : x - y ≠ 0 := by
    intro h0; have : x = y := sub_eq_zero.mp h0; subst this; omega
  have hdy : ((7 ^ v7 y : ℕ) : ℤ) ∣ y := pval_dvd y
  have hdx1 : ((7 ^ (v7 y + 1) : ℕ) : ℤ) ∣ x :=
    (le_pval_iff prime7 hx).mp (by change v7 y + 1 ≤ v7 x; omega)
  have hdx : ((7 ^ v7 y : ℕ) : ℤ) ∣ x :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 (Nat.le_succ _))) hdx1
  apply (pval_eq_iff prime7 hne).mpr
  refine ⟨dvd_sub hdx hdy, fun hd => ?_⟩
  have : ((7 ^ (v7 y + 1) : ℕ) : ℤ) ∣ y := by
    have := dvd_sub hdx1 hd; simpa using this
  exact not_dvd_succ_pval prime7 hy this

lemma set_q7_top {m : ℕ} {x : ℤ} (hx0 : x ≠ 0) (hxm : v7 x = m)
    {t : ZMod 7} (ht : t ≠ 0) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧ q7 m (u * x) = t := by
  have : Fact (Nat.Prime 7) := ⟨prime7⟩
  have hrx : r7 x ≠ 0 := rval_ne_zero prime7 hx0
  let uz : ZMod 7 := t * (r7 x)⁻¹
  have huz : uz ≠ 0 := mul_ne_zero ht (inv_ne_zero hrx)
  refine ⟨(uz.val : ℤ), not_dvd7_zmod_val huz, ?_⟩
  have hval : v7 ((uz.val : ℤ) * x) = m := by
    unfold v7; rw [pval_mul_coprime prime7 (not_dvd7_zmod_val huz)]; exact hxm
  unfold q7
  rw [qval_eq_rval_top (by norm_num) hval]
  rw [rval_mul_coprime prime7 (not_dvd7_zmod_val huz)]
  have hcast : ((uz.val : ℤ) : ZMod 7) = uz := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast]
  change uz * r7 x = t
  dsimp [uz]; rw [mul_assoc, inv_mul_cancel₀ hrx, mul_one]

lemma set_q7_le_m {m : ℕ} {x : ℤ} (hx0 : x ≠ 0) (hxm : v7 x ≤ m)
    {t : ZMod 7} (ht : v7 x = m → t ≠ 0) :
    ∃ lam : ℤ, ¬ (7 : ℤ) ∣ lam ∧ q7 m (lam * x) = t ∧
      (v7 x < m → ∀ y : ℤ, ((7 ^ (v7 x + 1) : ℕ) : ℤ) ∣ y → q7 m (lam * y) = q7 m y) := by
  by_cases heq : v7 x = m
  · obtain ⟨u, hu7, hq⟩ := set_q7_top hx0 heq (ht heq)
    exact ⟨u, hu7, hq, fun hlt => (by omega : False).elim⟩
  · have hlt : v7 x < m := by omega
    obtain ⟨k, hk⟩ := set_q7_target hlt hx0 rfl t
    refine ⟨1 + k * ((7 ^ (m - v7 x) : ℕ) : ℤ), not_dvd7_lambda hlt k, hk, fun _ y hy => ?_⟩
    exact qval_mul_lambda_gt hlt k hy

lemma lemma7_avoid {m : ℕ} (hm : 2 ≤ m) {x y : ℤ}
    (hx : ¬ (7 : ℤ) ∣ x) (X : Finset (ZMod 7))
    (hX_lt : ∃ a : ZMod 7, a - 1 ∉ X ∧ a ∉ X ∧ a + 1 ∉ X)
    (hX_top : ((7 ^ m : ℕ) : ℤ) ∣ (2 * x - y) →
      q7 m (2 * x - y) ∉ X ∨ q7 m (2 * x - y) - 1 ∉ X) :
    ∃ lam : ℤ, ¬ (7 : ℤ) ∣ lam ∧ et7 m (lam * x) (lam * y) ∉ X ∧
      (∀ z : ℤ, ((7 ^ m : ℕ) : ℤ) ∣ z → q7 m (lam * z) = q7 m z) := by
  have hx0 : x ≠ 0 := ne_zero_of_not_dvd7 hx
  by_cases htop : ((7 ^ m : ℕ) : ℤ) ∣ (2 * x - y)
  · have hv7x : v7 (7 * x) = 1 := by
      have hvx : v7 x = 0 := v7_eq_zero_of_not_dvd hx
      unfold v7
      have h7 : pval 7 (7 : ℤ) = 1 := by
        apply (pval_eq_iff prime7 (by norm_num)).mpr
        refine ⟨⟨1, by norm_num⟩, ?_⟩
        intro ⟨t, ht⟩; omega
      rw [pval_mul (by norm_num) hx0, h7]; unfold v7 at hvx; omega
    have h1m : 1 < m := by omega
    have hfix : ∀ (k : ℤ) (z : ℤ), ((7 ^ m : ℕ) : ℤ) ∣ z →
        q7 m ((1 + k * ((7 ^ (m - 1) : ℕ) : ℤ)) * z) = q7 m z := by
      intro k z hz
      have h2z : ((7 ^ (1 + 1) : ℕ) : ℤ) ∣ z :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 hm)) hz
      exact qval_mul_lambda_gt h1m k h2z
    rcases hX_top htop with h0 | h1
    · obtain ⟨k, hk⟩ := set_q7_target (m := m) (j := 1) h1m (mul_ne_zero (by norm_num) hx0) hv7x 0
      set lam : ℤ := 1 + k * ((7 ^ (m - 1) : ℕ) : ℤ)
      refine ⟨lam, not_dvd7_lambda h1m k, ?_, hfix k⟩
      have hdvd' : ((7 ^ m : ℕ) : ℤ) ∣ (2 * (lam * x) - lam * y) := by
        have : 2 * (lam * x) - lam * y = lam * (2 * x - y) := by ring
        rw [this]; exact dvd_mul_of_dvd_right htop lam
      have heq := et7_of_dvd_top (m := m) hdvd'
      have hmul7 : lam * (7 * x) = 7 * (lam * x) := by ring
      rw [hmul7] at hk
      have hc := (carry_from_q7_mul7 (m := m) (lam * x)).1 hk
      rw [heq, hc.1, show 2 * (lam * x) - lam * y = lam * (2 * x - y) by ring, hfix k _ htop]
      simpa using h0
    · obtain ⟨k, hk⟩ := set_q7_target (m := m) (j := 1) h1m (mul_ne_zero (by norm_num) hx0) hv7x 6
      set lam : ℤ := 1 + k * ((7 ^ (m - 1) : ℕ) : ℤ)
      refine ⟨lam, not_dvd7_lambda h1m k, ?_, hfix k⟩
      have hdvd' : ((7 ^ m : ℕ) : ℤ) ∣ (2 * (lam * x) - lam * y) := by
        have : 2 * (lam * x) - lam * y = lam * (2 * x - y) := by ring
        rw [this]; exact dvd_mul_of_dvd_right htop lam
      have heq := et7_of_dvd_top (m := m) hdvd'
      have hmul7 : lam * (7 * x) = 7 * (lam * x) := by ring
      rw [hmul7] at hk
      have hc := (carry_from_q7_mul7 (m := m) (lam * x)).2.2.2 hk
      rw [heq, hc.1, show 2 * (lam * x) - lam * y = lam * (2 * x - y) by ring, hfix k _ htop]
      simpa using h1
  · have he0 : 2 * x - y ≠ 0 := fun h0 => htop (h0 ▸ dvd_zero _)
    have hve_lt : v7 (2 * x - y) < m := by
      by_contra hge
      exact htop ((le_pval_iff prime7 he0).mp (by unfold v7 at hge; omega))
    obtain ⟨a, ha1, ha2, ha3⟩ := hX_lt
    obtain ⟨k, hk⟩ := set_q7_target hve_lt he0 rfl a
    set lam : ℤ := 1 + k * ((7 ^ (m - v7 (2 * x - y)) : ℕ) : ℤ)
    refine ⟨lam, not_dvd7_lambda hve_lt k, ?_, fun z hz => ?_⟩
    · have hsub := et7_sub_q7 m (lam * x) (lam * y)
      rw [show 2 * (lam * x) - lam * y = lam * (2 * x - y) by ring, hk] at hsub
      rcases hsub with h | h | h <;> rw [h] <;> assumption
    · have hdz : ((7 ^ (v7 (2 * x - y) + 1) : ℕ) : ℤ) ∣ z :=
        dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 (by omega))) hz
      exact qval_mul_lambda_gt hve_lt k hdz

lemma lemma7_pair_eq_m {m : ℕ} (hm : 2 ≤ m) {x y z : ℤ}
    (hx : ¬ (7 : ℤ) ∣ x)
    (hxy : ((7 ^ m : ℕ) : ℤ) ∣ (2 * x - y)) (hyz : ((7 ^ m : ℕ) : ℤ) ∣ (2 * y - z))
    (e1 e2 : Bool) :
    ∃ lam : ℤ, ¬ (7 : ℤ) ∣ lam ∧
      et7 m (lam * x) (lam * y) = q7 m (2 * x - y) - (if e1 then 1 else 0) ∧
      et7 m (lam * y) (lam * z) = q7 m (2 * y - z) - (if e2 then 1 else 0) ∧
      (∀ w : ℤ, ((7 ^ m : ℕ) : ℤ) ∣ w → q7 m (lam * w) = q7 m w) := by
  have hx0 : x ≠ 0 := ne_zero_of_not_dvd7 hx
  have hv7x : v7 (7 * x) = 1 := by
    have hvx : v7 x = 0 := v7_eq_zero_of_not_dvd hx
    unfold v7
    have h7 : pval 7 (7 : ℤ) = 1 := by
      apply (pval_eq_iff prime7 (by norm_num)).mpr
      refine ⟨⟨1, by norm_num⟩, ?_⟩
      intro ⟨t, ht⟩; omega
    rw [pval_mul (by norm_num) hx0, h7]; unfold v7 at hvx; omega
  have h1m : 1 < m := by omega
  let target : ZMod 7 := if e1 then (if e2 then 6 else 4) else (if e2 then 2 else 0)
  obtain ⟨k, hk⟩ := set_q7_target (m := m) (j := 1) h1m (mul_ne_zero (by norm_num) hx0) hv7x target
  set lam : ℤ := 1 + k * ((7 ^ (m - 1) : ℕ) : ℤ)
  have hfix : ∀ w : ℤ, ((7 ^ m : ℕ) : ℤ) ∣ w → q7 m (lam * w) = q7 m w := by
    intro w hw
    have h2w : ((7 ^ (1 + 1) : ℕ) : ℤ) ∣ w :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 hm)) hw
    exact qval_mul_lambda_gt h1m k h2w
  have hxy' : ((7 ^ m : ℕ) : ℤ) ∣ (2 * (lam * x) - lam * y) := by
    have : 2 * (lam * x) - lam * y = lam * (2 * x - y) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hxy lam
  have hyz' : ((7 ^ m : ℕ) : ℤ) ∣ (2 * (lam * y) - lam * z) := by
    have : 2 * (lam * y) - lam * z = lam * (2 * y - z) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hyz lam
  have hpair := et7_pair_from_q7_mul7 hxy' hyz'
  have hmul7 : lam * (7 * x) = 7 * (lam * x) := by ring
  rw [hmul7] at hk
  refine ⟨lam, not_dvd7_lambda h1m k, ?_, ?_, hfix⟩
  · cases e1 <;> cases e2
    · have := (hpair.1 hk).1
      rw [show 2 * (lam * x) - lam * y = lam * (2 * x - y) by ring, hfix _ hxy] at this
      simpa using this
    · have := (hpair.2.1 hk).1
      rw [show 2 * (lam * x) - lam * y = lam * (2 * x - y) by ring, hfix _ hxy] at this
      simpa using this
    · have := (hpair.2.2.1 hk).1
      rw [show 2 * (lam * x) - lam * y = lam * (2 * x - y) by ring, hfix _ hxy] at this
      simpa using this
    · have := (hpair.2.2.2 hk).1
      rw [show 2 * (lam * x) - lam * y = lam * (2 * x - y) by ring, hfix _ hxy] at this
      simpa using this
  · cases e1 <;> cases e2
    · have := (hpair.1 hk).2
      rw [show 2 * (lam * y) - lam * z = lam * (2 * y - z) by ring, hfix _ hyz] at this
      simpa using this
    · have := (hpair.2.1 hk).2
      rw [show 2 * (lam * y) - lam * z = lam * (2 * y - z) by ring, hfix _ hyz] at this
      simpa using this
    · have := (hpair.2.2.1 hk).2
      rw [show 2 * (lam * y) - lam * z = lam * (2 * y - z) by ring, hfix _ hyz] at this
      simpa using this
    · have := (hpair.2.2.2 hk).2
      rw [show 2 * (lam * y) - lam * z = lam * (2 * y - z) by ring, hfix _ hyz] at this
      simpa using this

def InClosedM (m : ℕ) (B : Finset ℤ) : Prop :=
  ∃ b0 L : ℤ, ∀ x ∈ B, ∃ δ : ℤ,
    ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (x - b0 - δ) ∧ L ≤ δ ∧ δ ≤ L + ((7 ^ m : ℕ) : ℤ)

lemma q7_eq_ediv_mod7 (m : ℕ) (x : ℤ) :
    q7 m x = ((x / ((7 ^ m : ℕ) : ℤ)) : ZMod 7) := by
  set M : ℤ := ((7 ^ m : ℕ) : ℤ)
  set N : ℤ := ((7 ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hNp : N = 7 * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  have hdiv : x / M = 7 * (x / N) + qnat 7 m x := by
    have h1 := Int.mul_ediv_add_emod x N
    have h2 := emod_decomp (p := 7) (m := m) x
    have hrem0 : 0 ≤ x % M := Int.emod_nonneg x (ne_of_gt hMpos)
    have hremM : x % M < M := Int.emod_lt_of_pos x hMpos
    have h3 : x = M * (7 * (x / N) + qnat 7 m x) + x % M := by
      have h2' : x % N = qnat 7 m x * M + x % M := h2
      have h1' : x = N * (x / N) + x % N := by linarith
      rw [h2'] at h1'
      linear_combination h1' + (x / N) * hNp
    have h4 : (M * (7 * (x / N) + qnat 7 m x) + x % M) / M =
        (7 * (x / N) + qnat 7 m x) + (x % M) / M := by
      rw [Int.add_ediv_of_dvd_left (dvd_mul_right M _), Int.mul_ediv_cancel_left _ (ne_of_gt hMpos)]
    conv_lhs => rw [h3]
    rw [h4, Int.ediv_eq_zero_of_lt hrem0 hremM, add_zero]
  unfold q7 qval
  rw [hdiv]
  push_cast
  have h7 : (7 : ZMod 7) = 0 := by decide
  rw [h7]; ring

lemma remark8_closed_arc {m : ℕ} {B : Finset ℤ} (hB : InClosedM m B) (k : ℕ) :
    ∃ s : ZMod 7, ∀ x ∈ B, ∃ i : ℕ, i ≤ k ∧ q7 m ((k : ℤ) * x) = s + (i : ZMod 7) := by
  obtain ⟨b0, L, hL⟩ := hB
  set M : ℤ := ((7 ^ m : ℕ) : ℤ)
  set N : ℤ := ((7 ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  let base : ℤ := (k : ℤ) * b0 + (k : ℤ) * L
  refine ⟨((base / M : ℤ) : ZMod 7), fun x hx => ?_⟩
  obtain ⟨δ, hdvd, hlo, hhi⟩ := hL x hx
  have hcongr : N ∣ ((k : ℤ) * x - ((k : ℤ) * b0 + (k : ℤ) * δ)) := by
    have : (k : ℤ) * x - ((k : ℤ) * b0 + (k : ℤ) * δ) = (k : ℤ) * (x - b0 - δ) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hdvd _
  have hmod : ((k : ℤ) * x) % N = ((k : ℤ) * b0 + (k : ℤ) * δ) % N :=
    Int.ModEq.eq (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hcongr.neg_right))
  have hq : q7 m ((k : ℤ) * x) = q7 m ((k : ℤ) * b0 + (k : ℤ) * δ) := qval_eq_of_mod_eq hmod
  rw [hq, q7_eq_ediv_mod7]
  have hle1 : base / M ≤ ((k : ℤ) * b0 + (k : ℤ) * δ) / M :=
    Int.ediv_le_ediv hMpos (by nlinarith)
  have hle2 : ((k : ℤ) * b0 + (k : ℤ) * δ) / M ≤ base / M + (k : ℤ) := by
    have htop : (k : ℤ) * b0 + (k : ℤ) * δ ≤ base + (k : ℤ) * M := by dsimp [base]; nlinarith
    have h1 := Int.ediv_le_ediv hMpos htop
    have h2 : (base + (k : ℤ) * M) / M = base / M + (k : ℤ) := by
      rw [Int.add_ediv_of_dvd_right (dvd_mul_left M _), Int.mul_ediv_cancel _ (ne_of_gt hMpos)]
    linarith
  set diff : ℤ := ((k : ℤ) * b0 + (k : ℤ) * δ) / M - base / M
  refine ⟨diff.toNat, by omega, ?_⟩
  have hd_eq : (diff.toNat : ℤ) = diff := Int.toNat_of_nonneg (by omega)
  have hsum : ((k : ℤ) * b0 + (k : ℤ) * δ) / M = base / M + (diff.toNat : ℤ) := by omega
  rw [hsum]; push_cast; rfl

lemma inClosedM_lambda0 {m : ℕ} {B : Finset ℤ} (hB : InClosedM m B)
    (h7 : ∀ x ∈ B, ∀ y ∈ B, (7 : ℤ) ∣ (x - y)) (k : ℤ) :
    InClosedM m (B.image (fun x => (1 + k * ((7 ^ m : ℕ) : ℤ)) * x)) := by
  by_cases hne : B.Nonempty
  · obtain ⟨b0, L, hL⟩ := hB
    obtain ⟨b1, hb1⟩ := hne
    obtain ⟨δ1, hδ1, hlo1, hhi1⟩ := hL b1 hb1
    set lam : ℤ := 1 + k * ((7 ^ m : ℕ) : ℤ)
    refine ⟨lam * b1, L - δ1, fun y hy => ?_⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    obtain ⟨δ, hδ, hlo, hhi⟩ := hL x hx
    refine ⟨δ - δ1, ?_, by omega, by omega⟩
    have hd1 : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (lam * (x - b1) - (x - b1)) := by
      have : lam * (x - b1) - (x - b1) = k * ((7 ^ m : ℕ) : ℤ) * (x - b1) := by dsimp [lam]; ring
      rw [this]
      rcases h7 x hx b1 hb1 with ⟨t, ht⟩
      refine ⟨k * t, ?_⟩
      rw [ht]; push_cast [pow_succ]; ring
    have hd2 : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ ((x - b1) - (δ - δ1)) := by
      have : (x - b1) - (δ - δ1) = (x - b0 - δ) - (b1 - b0 - δ1) := by ring
      rw [this]; exact dvd_sub hδ hδ1
    have hsum := dvd_add hd1 hd2
    have hEq : lam * x - lam * b1 - (δ - δ1) =
      (lam * (x - b1) - (x - b1)) + ((x - b1) - (δ - δ1)) := by ring
    rw [hEq]; exact hsum
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨0, 0, by simp⟩

lemma arc2_of_inClosedM {m : ℕ} {B : Finset ℤ} (hB : InClosedM m B) :
    ∃ s : ZMod 7, ∀ x ∈ B, q7 m x ∈ ({s, s + 1} : Finset (ZMod 7)) := by
  obtain ⟨s, hs⟩ := remark8_closed_arc hB 1
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨i, hi, hq⟩ := hs x hx
  simp only [Nat.cast_one, one_mul] at hq
  interval_cases i <;> simp [hq]

lemma arc3_of_inClosedM_mul2 {m : ℕ} {B : Finset ℤ} (hB : InClosedM m B) :
    ∃ s : ZMod 7, ∀ x ∈ B, q7 m (2 * x) ∈ ({s, s + 1, s + 2} : Finset (ZMod 7)) := by
  obtain ⟨s, hs⟩ := remark8_closed_arc hB 2
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨i, hi, hq⟩ := hs x hx
  change q7 m (2 * x) = s + (i : ZMod 7) at hq
  interval_cases i <;> simp [hq]

lemma arc4_of_inClosedM_mul3 {m : ℕ} {B : Finset ℤ} (hB : InClosedM m B) :
    ∃ s : ZMod 7, ∀ x ∈ B, q7 m (3 * x) ∈ ({s, s + 1, s + 2, s + 3} : Finset (ZMod 7)) := by
  obtain ⟨s, hs⟩ := remark8_closed_arc hB 3
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨i, hi, hq⟩ := hs x hx
  change q7 m (3 * x) = s + (i : ZMod 7) at hq
  interval_cases i <;> simp [hq]

lemma arc2_of_q7_diff_06 {m : ℕ} {x y : ℤ} (h : q7 m (x - y) = 0 ∨ q7 m (x - y) = 6) :
    ∃ s : ZMod 7, q7 m x ∈ ({s, s + 1} : Finset (ZMod 7)) ∧
      q7 m y ∈ ({s, s + 1} : Finset (ZMod 7)) := by
  have hsub := q7_sub_carry m x y
  have hall : ∀ a b d : ZMod 7, (d = 0 ∨ d = 6) → (d = a - b ∨ d = a - b - 1) →
      ∃ s : ZMod 7, (a = s ∨ a = s + 1) ∧ (b = s ∨ b = s + 1) := by decide
  obtain ⟨s, ha, hb⟩ := hall (q7 m x) (q7 m y) (q7 m (x - y)) h hsub
  exact ⟨s, by simp [ha], by simp [hb]⟩

lemma arc3_of_q7_diff_0156 {m : ℕ} {x y : ℤ}
    (h : q7 m (x - y) = 0 ∨ q7 m (x - y) = 1 ∨ q7 m (x - y) = 5 ∨ q7 m (x - y) = 6) :
    ∃ s : ZMod 7, q7 m x ∈ ({s, s + 1, s + 2} : Finset (ZMod 7)) ∧
      q7 m y ∈ ({s, s + 1, s + 2} : Finset (ZMod 7)) := by
  have hsub := q7_sub_carry m x y
  have hall : ∀ a b d : ZMod 7, (d = 0 ∨ d = 1 ∨ d = 5 ∨ d = 6) →
      (d = a - b ∨ d = a - b - 1) →
      ∃ s : ZMod 7, (a = s ∨ a = s + 1 ∨ a = s + 2) ∧ (b = s ∨ b = s + 1 ∨ b = s + 2) := by decide
  obtain ⟨s, ha, hb⟩ := hall (q7 m x) (q7 m y) (q7 m (x - y)) h hsub
  exact ⟨s, by simp [ha], by simp [hb]⟩

lemma arc3_of_triple_diffs_0156 {m : ℕ} {b1 b2 b3 : ℤ}
    (h13 : q7 m (b1 - b3) ∈ ({0, 1, 5, 6} : Finset (ZMod 7)))
    (h23 : q7 m (b2 - b3) ∈ ({0, 1, 5, 6} : Finset (ZMod 7)))
    (h12 : q7 m (b1 - b2) ∈ ({0, 1, 5, 6} : Finset (ZMod 7))) :
    ∃ s : ZMod 7, q7 m b1 ∈ ({s, s + 1, s + 2} : Finset (ZMod 7)) ∧
      q7 m b2 ∈ ({s, s + 1, s + 2} : Finset (ZMod 7)) ∧
      q7 m b3 ∈ ({s, s + 1, s + 2} : Finset (ZMod 7)) := by
  have s13 := q7_sub_carry m b1 b3
  have s23 := q7_sub_carry m b2 b3
  have s12 := q7_sub_carry m b1 b2
  have hall : ∀ q1 q2 q3 d13 d23 d12 : ZMod 7,
      (d13 = 0 ∨ d13 = 1 ∨ d13 = 5 ∨ d13 = 6) →
      (d23 = 0 ∨ d23 = 1 ∨ d23 = 5 ∨ d23 = 6) →
      (d12 = 0 ∨ d12 = 1 ∨ d12 = 5 ∨ d12 = 6) →
      (d13 = q1 - q3 ∨ d13 = q1 - q3 - 1) →
      (d23 = q2 - q3 ∨ d23 = q2 - q3 - 1) →
      (d12 = q1 - q2 ∨ d12 = q1 - q2 - 1) →
      ∃ s : ZMod 7, (q1 = s ∨ q1 = s + 1 ∨ q1 = s + 2) ∧
        (q2 = s ∨ q2 = s + 1 ∨ q2 = s + 2) ∧ (q3 = s ∨ q3 = s + 1 ∨ q3 = s + 2) := by
    have hb : allZMod7.all (fun q1 => allZMod7.all (fun q2 => allZMod7.all (fun q3 =>
        let ok (a b : ZMod 7) : Bool :=
          ([0, 1, 5, 6] : List (ZMod 7)).contains (a - b) ||
          ([0, 1, 5, 6] : List (ZMod 7)).contains (a - b - 1)
        !(ok q1 q3 && ok q2 q3 && ok q1 q2) ||
        allZMod7.any (fun s =>
          ([s, s + 1, s + 2] : List (ZMod 7)).contains q1 &&
          ([s, s + 1, s + 2] : List (ZMod 7)).contains q2 &&
          ([s, s + 1, s + 2] : List (ZMod 7)).contains q3)))) = true := by decide
    intro q1 q2 q3 d13 d23 d12 hd13 hd23 hd12 hs13 hs23 hs12
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.or_eq_false_iff, List.contains_iff_mem,
      List.any_eq_true, Bool.and_eq_true] at hb
    have hspec := hb q1 (mem_allZMod7 q1) q2 (mem_allZMod7 q2) q3 (mem_allZMod7 q3)
    have hok : ∀ a b d : ZMod 7, (d = 0 ∨ d = 1 ∨ d = 5 ∨ d = 6) →
        (d = a - b ∨ d = a - b - 1) →
        (a - b ∈ ([0, 1, 5, 6] : List (ZMod 7)) ∨ a - b - 1 ∈ ([0, 1, 5, 6] : List (ZMod 7))) := by
      intro a b d hd hs
      rcases hs with rfl | rfl
      · left; rcases hd with h | h | h | h <;> simp [h]
      · right; rcases hd with h | h | h | h <;> simp [h]
    rcases hspec with hbad | ⟨s, _, ⟨⟨h1, h2⟩, h3⟩⟩
    · exfalso
      have c1 := hok q1 q3 d13 hd13 hs13
      have c2 := hok q2 q3 d23 hd23 hs23
      have c3 := hok q1 q2 d12 hd12 hs12
      have hnf : ∀ (L : List (ZMod 7)) (x : ZMod 7), L.contains x = false → x ∉ L := by
        intro L x h hx; rw [List.contains_iff_mem.mpr hx] at h; cases h
      rcases hbad with (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩
      · rcases c1 with h | h
        · exact hnf _ _ h1a h
        · exact hnf _ _ h1b h
      · rcases c2 with h | h
        · exact hnf _ _ h2a h
        · exact hnf _ _ h2b h
      · rcases c3 with h | h
        · exact hnf _ _ h3a h
        · exact hnf _ _ h3b h
    · exact ⟨s, by simpa using h1, by simpa using h2, by simpa using h3⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at h13 h23 h12
  obtain ⟨s, h1, h2, h3⟩ := hall _ _ _ _ _ _ h13 h23 h12 s13 s23 s12
  exact ⟨s, by simp [h1], by simp [h2], by simp [h3]⟩

lemma qnat_eq_of_q7_eq {m : ℕ} {x : ℤ} {c : ℤ} (hc0 : 0 ≤ c) (hc7 : c < 7)
    (hq : q7 m x = (c : ZMod 7)) : qnat 7 m x = c := by
  have h0 : 0 ≤ qnat 7 m x := qnat_nonneg (by norm_num) x
  have h7 : qnat 7 m x < 7 := qnat_lt (by norm_num) x
  have hz : ((qnat 7 m x - c : ℤ) : ZMod 7) = 0 := by
    rw [Int.cast_sub]; exact sub_eq_zero.mpr hq
  have hd : (7 : ℤ) ∣ (qnat 7 m x - c) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hz
  rcases hd with ⟨t, ht⟩
  have ht0 : t = 0 := by nlinarith
  omega

lemma rem_bounds_of_q7 {m : ℕ} {x : ℤ} {c : ℤ} (hc0 : 0 ≤ c) (hc7 : c < 7)
    (hq : q7 m x = (c : ZMod 7)) :
    c * ((7 ^ m : ℕ) : ℤ) ≤ x % ((7 ^ (m + 1) : ℕ) : ℤ) ∧
    x % ((7 ^ (m + 1) : ℕ) : ℤ) < (c + 1) * ((7 ^ m : ℕ) : ℤ) := by
  have hqn := qnat_eq_of_q7_eq hc0 hc7 hq
  have hdec := emod_decomp (p := 7) (m := m) x
  have hMpos : (0 : ℤ) < ((7 ^ m : ℕ) : ℤ) := by positivity
  have hr0 := Int.emod_nonneg x (ne_of_gt hMpos)
  have hrM := Int.emod_lt_of_pos x hMpos
  rw [hqn] at hdec
  constructor <;> nlinarith

lemma lemma9_diff_val {m : ℕ} {b1 b2 b3 : ℤ}
    (hx0 : b1 - b3 ≠ 0) (hy0 : b2 - b3 ≠ 0)
    (hxm : v7 (b1 - b3) ≤ m) (hylt : v7 (b2 - b3) < v7 (b1 - b3)) :
    ∃ lam : ℤ, ¬ (7 : ℤ) ∣ lam ∧ InClosedM m {lam * b1, lam * b2, lam * b3} := by
  set x : ℤ := b1 - b3
  set y : ℤ := b2 - b3
  set M : ℤ := ((7 ^ m : ℕ) : ℤ)
  set N : ℤ := ((7 ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hNp : N = 7 * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  obtain ⟨lam1, hlam1, hq1, _⟩ := set_q7_le_m (m := m) hx0 hxm
    (t := if v7 x = m then 1 else 0) (fun heq => by simp [heq]; decide)
  have hv_y1 : v7 (lam1 * y) = v7 y := by unfold v7; exact pval_mul_coprime prime7 hlam1
  have hv_x1 : v7 (lam1 * x) = v7 x := by unfold v7; exact pval_mul_coprime prime7 hlam1
  have hy1_lt : v7 (lam1 * y) < m := by omega
  obtain ⟨k2, hk2⟩ := set_q7_target hy1_lt (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) hy0) rfl 0
  set lam2 : ℤ := 1 + k2 * ((7 ^ (m - v7 (lam1 * y)) : ℕ) : ℤ)
  have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda hy1_lt k2
  have hq1' : q7 m (lam2 * (lam1 * x)) = q7 m (lam1 * x) := by
    have hd : ((7 ^ (v7 (lam1 * y) + 1) : ℕ) : ℤ) ∣ (lam1 * x) :=
      (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) hx0)).mp
        (by change v7 (lam1 * y) + 1 ≤ v7 (lam1 * x); omega)
    exact qval_mul_lambda_gt hy1_lt k2 hd
  set lam : ℤ := lam2 * lam1
  refine ⟨lam, not_dvd7_mul hlam2 hlam1, lam * b3, 0, fun z hz => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  have hq_y : q7 m (lam * y) = 0 := by simpa [lam, mul_assoc] using hk2
  have hby := rem_bounds_of_q7 (m := m) (c := 0) (by omega) (by omega) hq_y
  rcases hz with rfl | rfl | rfl
  · by_cases hxm_eq : v7 x = m
    · have hqx : q7 m (lam * x) = 1 := by
        rw [show lam * x = lam2 * (lam1 * x) by dsimp [lam]; ring, hq1', hq1]; simp [hxm_eq]
      have hdx : ((7 ^ m : ℕ) : ℤ) ∣ (lam * x) := by
        have h1 := pval_dvd (p := 7) (lam * x)
        have hv : v7 (lam * x) = m := by
          unfold v7; rw [pval_mul_coprime prime7 (not_dvd7_mul hlam2 hlam1)]; exact hxm_eq
        change ((7 ^ v7 (lam * x) : ℕ) : ℤ) ∣ (lam * x) at h1
        rw [hv] at h1; exact h1
      have hmod : (lam * x) % N = M := by
        have hdec := emod_decomp (p := 7) (m := m) (lam * x)
        have hqn := qnat_eq_of_q7_eq (m := m) (c := 1) (by omega) (by omega) hqx
        have hrem0 : (lam * x) % M = 0 := Int.emod_eq_zero_of_dvd hdx
        rw [hqn, hrem0] at hdec; linarith
      refine ⟨M, ?_, by linarith, by linarith⟩
      have hcongr : N ∣ (lam * x - M) := by
        rw [← hmod]; exact ⟨lam * x / N, by linarith [Int.mul_ediv_add_emod (lam * x) N]⟩
      have : lam * b1 - lam * b3 - M = lam * x - M := by dsimp [x]; ring
      rw [this]; exact hcongr
    · have hqx : q7 m (lam * x) = 0 := by
        rw [show lam * x = lam2 * (lam1 * x) by dsimp [lam]; ring, hq1', hq1]; simp [hxm_eq]
      have hbx := rem_bounds_of_q7 (m := m) (c := 0) (by omega) (by omega) hqx
      refine ⟨(lam * x) % N, ?_, by linarith, by linarith⟩
      have hcongr : N ∣ (lam * x - (lam * x) % N) :=
        ⟨lam * x / N, by linarith [Int.mul_ediv_add_emod (lam * x) N]⟩
      have : lam * b1 - lam * b3 - (lam * x) % N = lam * x - (lam * x) % N := by dsimp [x]; ring
      rw [this]; exact hcongr
  · refine ⟨(lam * y) % N, ?_, by linarith, by linarith⟩
    have hcongr : N ∣ (lam * y - (lam * y) % N) :=
      ⟨lam * y / N, by linarith [Int.mul_ediv_add_emod (lam * y) N]⟩
    have : lam * b2 - lam * b3 - (lam * y) % N = lam * y - (lam * y) % N := by dsimp [y]; ring
    rw [this]; exact hcongr
  · exact ⟨0, by simp, by linarith, by linarith⟩

lemma lemma9_pair_r2 {m : ℕ} {x y : ℤ} (hx0 : x ≠ 0)
    (hv : v7 x = v7 y) (hvm : v7 x < m) (hr : r7 y = 2 * r7 x) :
    ∃ lam : ℤ, ¬ (7 : ℤ) ∣ lam ∧
      (q7 m (lam * x) = 0 ∨ q7 m (lam * x) = 6) ∧
      (q7 m (lam * y) = 0 ∨ q7 m (lam * y) = 6) ∧
      (q7 m (lam * x) = 6 → q7 m (lam * y) = 6) ∧
      (q7 m (lam * x) = 0 → q7 m (lam * y) = 6 →
        2 * ((lam * x) % ((7 ^ (m + 1) : ℕ) : ℤ)) +
        (((7 ^ (m + 1) : ℕ) : ℤ) - (lam * y) % ((7 ^ (m + 1) : ℕ) : ℤ)) ≤ ((7 ^ m : ℕ) : ℤ)) := by
  set h : ℕ := v7 x
  set e : ℤ := 2 * x - y
  set M : ℤ := ((7 ^ m : ℕ) : ℤ)
  set N : ℤ := ((7 ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hNp : N = 7 * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  have hstep1 : ∃ lam1 : ℤ, ¬ (7 : ℤ) ∣ lam1 ∧
      (q7 m (lam1 * e) = 0 ∨ (q7 m (lam1 * e) = 1 ∧ ((7 ^ m : ℕ) : ℤ) ∣ (lam1 * e))) := by
    by_cases hN : N ∣ e
    · refine ⟨1, by omega, Or.inl ?_⟩
      simp only [one_mul]; unfold q7 qval qnat
      rw [Int.emod_eq_zero_of_dvd hN]; simp
    · have he0 : e ≠ 0 := fun h0 => hN (h0 ▸ dvd_zero _)
      have hve_le : v7 e ≤ m := v7_le_m_of_not_dvd hN
      by_cases hve_m : v7 e = m
      · obtain ⟨u, hu7, hq⟩ := set_q7_top he0 hve_m (t := 1) (by decide)
        refine ⟨u, hu7, Or.inr ⟨hq, ?_⟩⟩
        have h1 := pval_dvd (p := 7) (u * e)
        have hv' : v7 (u * e) = m := by unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hve_m
        change ((7 ^ v7 (u * e) : ℕ) : ℤ) ∣ (u * e) at h1; rw [hv'] at h1; exact h1
      · obtain ⟨k, hk⟩ := set_q7_target (m := m) (j := v7 e) (by omega) he0 rfl 0
        exact ⟨1 + k * ((7 ^ (m - v7 e) : ℕ) : ℤ), not_dvd7_lambda (by omega) k, Or.inl hk⟩
  obtain ⟨lam1, hlam1, hqe⟩ := hstep1
  have hrx1 : r7 (lam1 * y) = 2 * r7 (lam1 * x) := by
    unfold r7; rw [rval_mul_coprime prime7 hlam1, rval_mul_coprime prime7 hlam1]
    change (lam1 : ZMod 7) * r7 y = 2 * ((lam1 : ZMod 7) * r7 x)
    rw [hr]; ring
  have hvx1 : v7 (lam1 * x) = h := by unfold v7; exact pval_mul_coprime prime7 hlam1
  have hvy1 : v7 (lam1 * y) = h := by unfold v7; rw [pval_mul_coprime prime7 hlam1]; exact hv.symm
  have het_cases : et7 m (lam1 * x) (lam1 * y) = 0 ∨ et7 m (lam1 * x) (lam1 * y) = 1 ∨
      et7 m (lam1 * x) (lam1 * y) = 6 := by
    rcases hqe with h0 | ⟨h1, hdvd⟩
    · have hs := et7_sub_q7 m (lam1 * x) (lam1 * y)
      rw [show 2 * (lam1 * x) - lam1 * y = lam1 * e by dsimp [e]; ring, h0] at hs
      rcases hs with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (by rw [h]; decide))
      · exact Or.inr (Or.inl (by rw [h]; decide))
    · have hdvd' : M ∣ (2 * (lam1 * x) - lam1 * y) := by
        rw [show 2 * (lam1 * x) - lam1 * y = lam1 * e by dsimp [e]; ring]; exact hdvd
      have heq := et7_of_dvd_top (m := m) hdvd'
      rw [show 2 * (lam1 * x) - lam1 * y = lam1 * e by dsimp [e]; ring, h1] at heq
      set c := (2 * ((lam1 * x) % M)) / M
      have hr0 := Int.emod_nonneg (lam1 * x) (ne_of_gt hMpos)
      have hrM := Int.emod_lt_of_pos (lam1 * x) hMpos
      have hc0 : 0 ≤ c := Int.ediv_nonneg (by omega) (le_of_lt hMpos)
      have hc2 : c < 2 := (Int.ediv_lt_iff_lt_mul hMpos).mpr (by linarith)
      have hc01 : c = 0 ∨ c = 1 := by omega
      rcases hc01 with hc | hc
      · rw [heq, hc]; exact Or.inr (Or.inl (by decide))
      · rw [heq, hc]; exact Or.inl (by decide)
  let t : ZMod 7 := if et7 m (lam1 * x) (lam1 * y) = 6 then 6 else 0
  obtain ⟨k2, hk2⟩ := set_q7_target (m := m) (j := h) hvm
    (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) hx0) hvx1 t
  set lam2 : ℤ := 1 + k2 * ((7 ^ (m - h) : ℕ) : ℤ)
  have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda hvm k2
  have het_inv : et7 m (lam2 * (lam1 * x)) (lam2 * (lam1 * y)) = et7 m (lam1 * x) (lam1 * y) :=
    et7_inv_lam_le m h hvm k2 hvx1 hvy1 hrx1
  set lam : ℤ := lam2 * lam1
  have hqx_eq : q7 m (lam * x) = t := by simpa [lam, mul_assoc] using hk2
  have hqy_eq : q7 m (lam * y) = 2 * t - et7 m (lam1 * x) (lam1 * y) := by
    have h1 : et7 m (lam * x) (lam * y) = 2 * q7 m (lam * x) - q7 m (lam * y) := rfl
    have h2 : et7 m (lam * x) (lam * y) = et7 m (lam1 * x) (lam1 * y) := by
      rw [show lam * x = lam2 * (lam1 * x) by dsimp [lam]; ring,
        show lam * y = lam2 * (lam1 * y) by dsimp [lam]; ring]
      exact het_inv
    rw [h2, hqx_eq] at h1
    linear_combination h1
  refine ⟨lam, not_dvd7_mul hlam2 hlam1, ?_, ?_, ?_, ?_⟩
  · dsimp [t] at hqx_eq; split_ifs at hqx_eq <;> simp [hqx_eq]
  · rcases het_cases with h0 | h1 | h6
    · left; rw [hqy_eq, h0]; dsimp [t]; rw [h0]; decide
    · right; rw [hqy_eq, h1]; dsimp [t]; rw [h1]; decide
    · right; rw [hqy_eq, h6]; dsimp [t]; rw [h6]; decide
  · intro hqx6
    rcases het_cases with h0 | h1 | h6
    · exfalso; rw [hqx_eq] at hqx6; dsimp [t] at hqx6; rw [h0] at hqx6; revert hqx6; decide
    · exfalso; rw [hqx_eq] at hqx6; dsimp [t] at hqx6; rw [h1] at hqx6; revert hqx6; decide
    · rw [hqy_eq, h6]; dsimp [t]; rw [h6]; decide
  · intro hqx0 hqy6
    have hrem_e : (lam * e) % N ≤ M := by
      have hqe' : q7 m (lam * e) = q7 m (lam1 * e) := by
        by_cases hN : N ∣ (lam1 * e)
        · have hN2 : N ∣ (lam * e) := by
            rw [show lam * e = lam2 * (lam1 * e) by dsimp [lam]; ring]
            exact dvd_mul_of_dvd_right hN _
          unfold q7 qval qnat; rw [Int.emod_eq_zero_of_dvd hN, Int.emod_eq_zero_of_dvd hN2]
        · have he1_0 : lam1 * e ≠ 0 := fun h0 => hN (h0 ▸ dvd_zero _)
          have hve_gt : h < v7 (lam1 * e) := by
            have h2x : r7 (2 * (lam1 * x)) = 2 * r7 (lam1 * x) := by
              unfold r7; rw [rval_mul_coprime prime7 (by omega : ¬ (7 : ℤ) ∣ 2)]; norm_cast
            have h2v : v7 (2 * (lam1 * x)) = h := by
              unfold v7; rw [pval_mul_coprime prime7 (by omega : ¬ (7 : ℤ) ∣ 2)]; exact hvx1
            have hne2 : 2 * (lam1 * x) ≠ lam1 * y := fun heq =>
              he1_0 (by dsimp [e]; linarith)
            have hgt := v7_sub_gt_of_eq_r7 (by omega) (by rw [h2x, hrx1]) hne2
            rw [h2v, show 2 * (lam1 * x) - lam1 * y = lam1 * e by dsimp [e]; ring] at hgt
            exact hgt
          have hdvd : ((7 ^ (h + 1) : ℕ) : ℤ) ∣ (lam1 * e) :=
            (le_pval_iff prime7 he1_0).mp (by change h + 1 ≤ v7 (lam1 * e); omega)
          rw [show lam * e = lam2 * (lam1 * e) by dsimp [lam]; ring]
          exact qval_mul_lambda_gt hvm k2 hdvd
      rcases hqe with h0 | ⟨h1, hdvd⟩
      · rw [h0] at hqe'
        have hb := rem_bounds_of_q7 (m := m) (c := 0) (by omega) (by omega) hqe'
        linarith
      · rw [h1] at hqe'
        have hdvd2 : M ∣ (lam * e) := by
          rw [show lam * e = lam2 * (lam1 * e) by dsimp [lam]; ring]
          exact dvd_mul_of_dvd_right hdvd _
        have hdec := emod_decomp (p := 7) (m := m) (lam * e)
        have hqn := qnat_eq_of_q7_eq (m := m) (c := 1) (by omega) (by omega) hqe'
        have hrem0 : (lam * e) % M = 0 := Int.emod_eq_zero_of_dvd hdvd2
        rw [hqn, hrem0] at hdec; linarith
    have hbx := rem_bounds_of_q7 (m := m) (c := 0) (by omega) (by omega) hqx0
    have hby := rem_bounds_of_q7 (m := m) (c := 6) (by omega) (by omega) hqy6
    have hsum_eq : (2 * ((lam * x) % N) + (N - (lam * y) % N)) % N = (lam * e) % N := by
      have hcongr : 2 * ((lam * x) % N) + (N - (lam * y) % N) ≡ lam * e [ZMOD N] := by
        have h1 : (lam * x) % N ≡ lam * x [ZMOD N] := Int.mod_modEq _ _
        have h2 : (lam * y) % N ≡ lam * y [ZMOD N] := Int.mod_modEq _ _
        have h3 : 2 * ((lam * x) % N) - (lam * y) % N ≡ 2 * (lam * x) - lam * y [ZMOD N] :=
          Int.ModEq.sub (Int.ModEq.mul_left 2 h1) h2
        have h4 : 2 * ((lam * x) % N) + (N - (lam * y) % N) ≡
          2 * ((lam * x) % N) - (lam * y) % N [ZMOD N] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
        have h5 : 2 * (lam * x) - lam * y = lam * e := by dsimp [e]; ring
        rw [h5] at h3; exact h4.trans h3
      exact hcongr
    have hltN : 2 * ((lam * x) % N) + (N - (lam * y) % N) < N := by nlinarith
    have hge0 : 0 ≤ 2 * ((lam * x) % N) + (N - (lam * y) % N) := by nlinarith
    rw [Int.emod_eq_of_lt hge0 hltN] at hsum_eq
    linarith

lemma lemma9_r2 {m : ℕ} {b1 b2 b3 : ℤ}
    (hx0 : b1 - b3 ≠ 0)
    (hv : v7 (b1 - b3) = v7 (b2 - b3)) (hvm : v7 (b1 - b3) < m)
    (hr : r7 (b2 - b3) = 2 * r7 (b1 - b3)) :
    ∃ lam : ℤ, ¬ (7 : ℤ) ∣ lam ∧ InClosedM m {lam * b1, lam * b2, lam * b3} := by
  set x : ℤ := b1 - b3
  set y : ℤ := b2 - b3
  set M : ℤ := ((7 ^ m : ℕ) : ℤ)
  set N : ℤ := ((7 ^ (m + 1) : ℕ) : ℤ)
  have hMpos : 0 < M := by positivity
  have hNp : N = 7 * M := by dsimp [M, N]; push_cast [pow_succ]; ring
  obtain ⟨lam, hlam, hqx, hqy, h66, hcross⟩ := lemma9_pair_r2 hx0 hv hvm hr
  refine ⟨lam, hlam, ?_⟩
  rcases hqx with hqx0 | hqx6 <;> rcases hqy with hqy0 | hqy6
  · have hbx := rem_bounds_of_q7 (m := m) (c := 0) (by omega) (by omega) hqx0
    have hby := rem_bounds_of_q7 (m := m) (c := 0) (by omega) (by omega) hqy0
    refine ⟨lam * b3, 0, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(lam * x) % N, ?_, by linarith, by linarith⟩
      have : lam * b1 - lam * b3 - (lam * x) % N = lam * x - (lam * x) % N := by dsimp [x]; ring
      rw [this]; exact ⟨lam * x / N, by linarith [Int.mul_ediv_add_emod (lam * x) N]⟩
    · refine ⟨(lam * y) % N, ?_, by linarith, by linarith⟩
      have : lam * b2 - lam * b3 - (lam * y) % N = lam * y - (lam * y) % N := by dsimp [y]; ring
      rw [this]; exact ⟨lam * y / N, by linarith [Int.mul_ediv_add_emod (lam * y) N]⟩
    · exact ⟨0, by simp, by linarith, by linarith⟩
  · have hbx := rem_bounds_of_q7 (m := m) (c := 0) (by omega) (by omega) hqx0
    have hby := rem_bounds_of_q7 (m := m) (c := 6) (by omega) (by omega) hqy6
    have hc := hcross hqx0 hqy6
    set dy : ℤ := (lam * y) % N - N
    refine ⟨lam * b3, dy, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(lam * x) % N, ?_, by dsimp [dy, N, M] at *; linarith [hbx.1, hby.2],
        by dsimp [dy, N, M] at *; linarith [hbx.1, hc]⟩
      have : lam * b1 - lam * b3 - (lam * x) % N = lam * x - (lam * x) % N := by dsimp [x]; ring
      rw [this]; exact ⟨lam * x / N, by linarith [Int.mul_ediv_add_emod (lam * x) N]⟩
    · refine ⟨dy, ?_, by linarith, by linarith⟩
      have : lam * b2 - lam * b3 - dy = (lam * y - (lam * y) % N) + N := by dsimp [y, dy]; ring
      rw [this]
      exact dvd_add ⟨lam * y / N, by linarith [Int.mul_ediv_add_emod (lam * y) N]⟩ (dvd_refl N)
    · exact ⟨0, by simp, by dsimp [dy, N, M] at *; linarith [hby.2],
        by dsimp [dy, N, M] at *; linarith [hby.1, hNp]⟩
  · exfalso
    have := h66 hqx6
    rw [hqy0] at this; revert this; decide
  · have hbx := rem_bounds_of_q7 (m := m) (c := 6) (by omega) (by omega) hqx6
    have hby := rem_bounds_of_q7 (m := m) (c := 6) (by omega) (by omega) hqy6
    refine ⟨lam * b3, -M, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(lam * x) % N - N, ?_, by linarith, by linarith⟩
      have : lam * b1 - lam * b3 - ((lam * x) % N - N) = (lam * x - (lam * x) % N) + N := by
        dsimp [x]; ring
      rw [this]
      exact dvd_add ⟨lam * x / N, by linarith [Int.mul_ediv_add_emod (lam * x) N]⟩ (dvd_refl N)
    · refine ⟨(lam * y) % N - N, ?_, by linarith, by linarith⟩
      have : lam * b2 - lam * b3 - ((lam * y) % N - N) = (lam * y - (lam * y) % N) + N := by
        dsimp [y]; ring
      rw [this]
      exact dvd_add ⟨lam * y / N, by linarith [Int.mul_ediv_add_emod (lam * y) N]⟩ (dvd_refl N)
    · exact ⟨0, by simp, by linarith, by linarith⟩

lemma lemma9_r3_diffs {m : ℕ} {b1 b2 b3 : ℤ}
    (hy0 : b2 - b3 ≠ 0)
    (hv : v7 (b1 - b3) = v7 (b2 - b3)) (hvm : v7 (b1 - b3) < m)
    (hr : r7 (b2 - b3) = 3 * r7 (b1 - b3)) :
    ∃ k : ℤ,
      let lam : ℤ := 1 + k * ((7 ^ (m - v7 (b1 - b3)) : ℕ) : ℤ)
      (q7 m (lam * (b2 - b3)) = 0 ∨ q7 m (lam * (b2 - b3)) = 5 ∨ q7 m (lam * (b2 - b3)) = 6) ∧
      q7 m (lam * (b1 - b3)) ∈ ({0, 1, 5, 6} : Finset (ZMod 7)) ∧
      q7 m (lam * (b2 - b3)) ∈ ({0, 1, 5, 6} : Finset (ZMod 7)) ∧
      q7 m (lam * (b1 - b2)) ∈ ({0, 1, 5, 6} : Finset (ZMod 7)) ∧
      (∃ s : ZMod 7,
        q7 m (lam * b1) ∈ ({s, s + 1, s + 2} : Finset (ZMod 7)) ∧
        q7 m (lam * b2) ∈ ({s, s + 1, s + 2} : Finset (ZMod 7)) ∧
        q7 m (lam * b3) ∈ ({s, s + 1, s + 2} : Finset (ZMod 7))) := by
  set h : ℕ := v7 (b1 - b3)
  set x : ℤ := b1 - b3
  set y : ℤ := b2 - b3
  let u : ZMod 7 := 3 * q7 m y + 5 * q7 m x
  let target : ZMod 7 := if u = 0 ∨ u = 2 then 0 else if u = 3 ∨ u = 5 then 5 else 6
  obtain ⟨k, hk⟩ := set_q7_target (m := m) (j := h) hvm hy0 hv.symm target
  set lam : ℤ := 1 + k * ((7 ^ (m - h) : ℕ) : ℤ)
  have hinv : 3 * q7 m (lam * y) + 5 * q7 m (lam * x) = u := by
    have hqy := qval_mul_lambda_eq (p := 7) (m := m) (j := h) (by norm_num) hvm k (x := y) hv.symm
    have hqx := qval_mul_lambda_eq (p := 7) (m := m) (j := h) (by norm_num) hvm k (x := x) rfl
    change q7 m (lam * y) = q7 m y + (k : ZMod 7) * r7 y at hqy
    change q7 m (lam * x) = q7 m x + (k : ZMod 7) * r7 x at hqx
    rw [hqy, hqx, hr]
    have h14 : (14 : ZMod 7) = 0 := by decide
    dsimp [u]
    linear_combination (k : ZMod 7) * r7 x * h14
  have hcheck : ∀ qx qy : ZMod 7,
      let u0 := 3 * qy + 5 * qx
      let t0 : ZMod 7 := if u0 = 0 ∨ u0 = 2 then 0 else if u0 = 3 ∨ u0 = 5 then 5 else 6
      qy = t0 →
      (qy = 0 ∨ qy = 5 ∨ qy = 6) ∧
      (qx = 0 ∨ qx = 1 ∨ qx = 5 ∨ qx = 6) ∧
      (qx - qy = 0 ∨ qx - qy = 1 ∨ qx - qy = 6) := by decide
  have hres := hcheck (q7 m (lam * x)) (q7 m (lam * y)) (by rw [hinv]; exact hk)
  have h13 : q7 m (lam * (b1 - b3)) ∈ ({0, 1, 5, 6} : Finset (ZMod 7)) := by
    rcases hres.2.1 with hq | hq | hq | hq <;> simp [x, hq]
  have h23 : q7 m (lam * (b2 - b3)) ∈ ({0, 1, 5, 6} : Finset (ZMod 7)) := by
    rcases hres.1 with hq | hq | hq <;> simp [y, hq]
  have h12 : q7 m (lam * (b1 - b2)) ∈ ({0, 1, 5, 6} : Finset (ZMod 7)) := by
    have hs := q7_sub_carry m (lam * x) (lam * y)
    rw [show lam * (b1 - b2) = lam * x - lam * y by dsimp [x, y]; ring]
    rcases hs with h | h <;> rw [h]
    · rcases hres.2.2 with hq | hq | hq <;> simp [hq]
    · rcases hres.2.2 with hq | hq | hq <;> (rw [hq]; decide)
  refine ⟨k, hres.1, h13, h23, h12, ?_⟩
  exact arc3_of_triple_diffs_0156
    (by rw [show lam * b1 - lam * b3 = lam * (b1 - b3) by ring]; exact h13)
    (by rw [show lam * b2 - lam * b3 = lam * (b2 - b3) by ring]; exact h23)
    (by rw [show lam * b1 - lam * b2 = lam * (b1 - b2) by ring]; exact h12)

lemma lemma9_r3 {m : ℕ} {b1 b2 b3 : ℤ}
    (hy0 : b2 - b3 ≠ 0)
    (hv : v7 (b1 - b3) = v7 (b2 - b3)) (hvm : v7 (b1 - b3) < m)
    (hr : r7 (b2 - b3) = 3 * r7 (b1 - b3)) :
    ∃ k : ℤ,
      let lam : ℤ := 1 + k * ((7 ^ (m - v7 (b1 - b3)) : ℕ) : ℤ)
      (q7 m (lam * (b2 - b3)) = 0 ∨ q7 m (lam * (b2 - b3)) = 5 ∨ q7 m (lam * (b2 - b3)) = 6) ∧
      (∃ s : ZMod 7,
        q7 m (lam * b1) ∈ ({s, s + 1, s + 2} : Finset (ZMod 7)) ∧
        q7 m (lam * b2) ∈ ({s, s + 1, s + 2} : Finset (ZMod 7)) ∧
        q7 m (lam * b3) ∈ ({s, s + 1, s + 2} : Finset (ZMod 7))) := by
  obtain ⟨k, h1, _, _, _, h5⟩ := lemma9_r3_diffs hy0 hv hvm hr
  exact ⟨k, h1, h5⟩

lemma zmod7_seven : (7 : ZMod 7) = 0 := by decide

lemma zmod7_two_ne_zero : (2 : ZMod 7) ≠ 0 := by decide

lemma zmod7_three_ne_zero : (3 : ZMod 7) ≠ 0 := by decide

lemma zmod7_perm10_h6 :
    allZMod7.all (fun x => allZMod7.all (fun y => allZMod7.all (fun z =>
      (x == 0 || y == 0 || z == 0 || x == y || x == z || y == z) ||
      (y == 2 * x || z == 2 * x || x == 2 * y || z == 2 * y || x == 2 * z || y == 2 * z)))) =
        true := by
  decide

lemma zmod7_perm10_3456 :
    allZMod7.all (fun a => allZMod7.all (fun b =>
      (a == 0 || b == 0 || b == a || b == 2 * a) ||
      (b == 3 * a || b == 4 * a || b == 5 * a || b == 6 * a))) = true := by
  decide

lemma zmod7_perm11_aux :
    allZMod7.all (fun x => allZMod7.all (fun y => allZMod7.all (fun s0 =>
      let ok (u v : ZMod 7) : Bool := u == 2 * v || (u == 3 * v && (u == s0 || u == -s0))
      (x == 0 || y == 0 || x == y || s0 == 0) ||
      (ok x y || ok y x || ok (x - y) (-y) || ok (-y) (x - y) ||
       ok (y - x) (-x) || ok (-x) (y - x))))) = true := by
  decide

lemma lemma10_label {m : ℕ} {a1 a2 a3 a4 : ℤ}
    (hne12 : a1 ≠ a2) (hne13 : a1 ≠ a3) (hne14 : a1 ≠ a4)
    (hne23 : a2 ≠ a3) (hne24 : a2 ≠ a4) (hne34 : a3 ≠ a4)
    (hnd : ∀ x ∈ ({a1, a2, a3, a4} : Finset ℤ), ∀ y ∈ ({a1, a2, a3, a4} : Finset ℤ),
      x ≠ y → v7 (x - y) ≤ m) :
    ∃ d1 d2 d3 d4 : ℤ,
      ({d1, d2, d3, d4} : Finset ℤ) = {a1, a2, a3, a4} ∧
      d1 ≠ d2 ∧ d1 ≠ d3 ∧ d1 ≠ d4 ∧ d2 ≠ d3 ∧ d2 ≠ d4 ∧ d3 ≠ d4 ∧
      (v7 (d3 - d1) < v7 (d2 - d1) ∨
        (∃ h : ℕ, h ≤ m ∧
          v7 (d2 - d1) = h ∧ v7 (d3 - d1) = h ∧ v7 (d4 - d1) = h ∧
          v7 (d3 - d2) = h ∧ v7 (d4 - d2) = h ∧ v7 (d4 - d3) = h ∧
          r7 (d3 - d1) = 2 * r7 (d2 - d1) ∧
          (r7 (d4 - d1) = 3 * r7 (d2 - d1) ∨ r7 (d4 - d1) = 4 * r7 (d2 - d1)))) := by
  have hsym : ∀ x y : ℤ, v7 (x - y) = v7 (y - x) := fun x y => by
    have : x - y = -(y - x) := by ring
    rw [this]; unfold v7; exact pval_neg 7 _
  set h := v7 (a2 - a1)
  have hdiff_win : ∀ p q r s : ℤ,
      ({p, q, r, s} : Finset ℤ) = {a1, a2, a3, a4} →
      p ≠ q → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      v7 (q - p) ≠ v7 (r - p) →
      ∃ d1 d2 d3 d4 : ℤ,
        ({d1, d2, d3, d4} : Finset ℤ) = {a1, a2, a3, a4} ∧
        d1 ≠ d2 ∧ d1 ≠ d3 ∧ d1 ≠ d4 ∧ d2 ≠ d3 ∧ d2 ≠ d4 ∧ d3 ≠ d4 ∧
        (v7 (d3 - d1) < v7 (d2 - d1) ∨
          (∃ h : ℕ, h ≤ m ∧
            v7 (d2 - d1) = h ∧ v7 (d3 - d1) = h ∧ v7 (d4 - d1) = h ∧
            v7 (d3 - d2) = h ∧ v7 (d4 - d2) = h ∧ v7 (d4 - d3) = h ∧
            r7 (d3 - d1) = 2 * r7 (d2 - d1) ∧
            (r7 (d4 - d1) = 3 * r7 (d2 - d1) ∨ r7 (d4 - d1) = 4 * r7 (d2 - d1)))) := by
    intro p q r s hset hpq hpr hps hqr hqs hrs hne
    by_cases hlt : v7 (r - p) < v7 (q - p)
    · exact ⟨p, q, r, s, hset, hpq, hpr, hps, hqr, hqs, hrs, Or.inl hlt⟩
    · refine ⟨p, r, q, s, ?_, hpr, hpq, hps, hqr.symm, hrs, hqs, Or.inl (by omega)⟩
      rw [← hset]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (h|h|h|h) <;> simp [h])
  by_cases h13 : v7 (a3 - a1) ≠ h
  · exact hdiff_win a1 a2 a3 a4 rfl hne12 hne13 hne14 hne23 hne24 hne34 h13.symm
  · push Not at h13
    by_cases h14 : v7 (a4 - a1) ≠ h
    · exact hdiff_win a1 a2 a4 a3
        (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
          (rintro (h|h|h|h) <;> simp [h]))
        hne12 hne14 hne13 hne24 hne23 hne34.symm h14.symm
    · push Not at h14
      by_cases h23 : v7 (a3 - a2) ≠ h
      · exact hdiff_win a2 a1 a3 a4
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
            (rintro (h|h|h|h) <;> simp [h]))
          hne12.symm hne23 hne24 hne13 hne14 hne34 (by rw [hsym a1 a2]; exact h23.symm)
      · push Not at h23
        by_cases h24 : v7 (a4 - a2) ≠ h
        · exact hdiff_win a2 a1 a4 a3
            (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
              (rintro (h|h|h|h) <;> simp [h]))
            hne12.symm hne24 hne23 hne14 hne13 hne34.symm (by rw [hsym a1 a2]; exact h24.symm)
        · push Not at h24
          by_cases h34 : v7 (a4 - a3) ≠ h
          · exact hdiff_win a3 a1 a4 a2
              (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
                (rintro (h|h|h|h) <;> simp [h]))
              hne13.symm hne34 hne23.symm hne14 hne12 hne24.symm
                (by rw [hsym a1 a3, h13]; exact h34.symm)
          · push Not at h34
            have hhm : h ≤ m := hnd a2 (by simp) a1 (by simp) hne12.symm
            set r2 := r7 (a2 - a1)
            set r3 := r7 (a3 - a1)
            set r4 := r7 (a4 - a1)
            have hr20 : r2 ≠ 0 := rval_ne_zero prime7 (sub_ne_zero.mpr hne12.symm)
            have hr30 : r3 ≠ 0 := rval_ne_zero prime7 (sub_ne_zero.mpr hne13.symm)
            have hr40 : r4 ≠ 0 := rval_ne_zero prime7 (sub_ne_zero.mpr hne14.symm)
            have hr23 : r2 ≠ r3 := fun heq => by
              have hgt := v7_sub_gt_of_eq_r7 (by omega) heq (by intro h0; apply hne23; linarith)
              have : (a2 - a1) - (a3 - a1) = a2 - a3 := by ring
              rw [this, hsym a2 a3, h23] at hgt; omega
            have hr24 : r2 ≠ r4 := fun heq => by
              have hgt := v7_sub_gt_of_eq_r7 (by omega) heq (by intro h0; apply hne24; linarith)
              have : (a2 - a1) - (a4 - a1) = a2 - a4 := by ring
              rw [this, hsym a2 a4, h24] at hgt; omega
            have hr34 : r3 ≠ r4 := fun heq => by
              have hgt := v7_sub_gt_of_eq_r7 (by omega) heq (by intro h0; apply hne34; linarith)
              have : (a3 - a1) - (a4 - a1) = a3 - a4 := by ring
              rw [this, hsym a3 a4, h34] at hgt; omega
            have h6 : r3 = 2 * r2 ∨ r4 = 2 * r2 ∨ r2 = 2 * r3 ∨ r4 = 2 * r3 ∨ r2 = 2 * r4 ∨
              r3 = 2 * r4 := by
              have h6_b := zmod7_perm10_h6
              simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h6_b
              have hs := h6_b r2 (mem_allZMod7 r2) r3 (mem_allZMod7 r3) r4 (mem_allZMod7 r4)
              rcases hs with (((((h0|h0)|h0)|h0)|h0)|h0) | h0
              · exact (hr20 h0).elim
              · exact (hr30 h0).elim
              · exact (hr40 h0).elim
              · exact (hr23 h0).elim
              · exact (hr24 h0).elim
              · exact (hr34 h0).elim
              · rcases h0 with ((((h0|h0)|h0)|h0)|h0)|h0
                · exact Or.inl h0
                · exact Or.inr (Or.inl h0)
                · exact Or.inr (Or.inr (Or.inl h0))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0))))
            have hv_all : ∀ p q : ℤ, p ∈ ({a1, a2, a3, a4} : Finset ℤ) →
                q ∈ ({a1, a2, a3, a4} : Finset ℤ) → p ≠ q → v7 (p - q) = h := by
              intro p q hp hq hpq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
              rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
                (first | exact (hpq rfl).elim | exact rfl | exact h13 | exact h14 | exact h23 |
                  exact h24 | exact h34 | (rw [hsym]; exact h13) | (rw [hsym]; exact h14) |
                    (rw [hsym]; exact h23) | (rw [hsym]; exact h24) | (rw [hsym]; exact h34) |
                      rw [hsym])
            have finish_pair : ∀ p q r t : ℤ,
                ({p, q, r, t} : Finset ℤ) = {a1, a2, a3, a4} →
                p ≠ q → p ≠ r → p ≠ t → q ≠ r → q ≠ t → r ≠ t →
                r7 (r - p) = 2 * r7 (q - p) →
                ∃ d1 d2 d3 d4 : ℤ,
                  ({d1, d2, d3, d4} : Finset ℤ) = {a1, a2, a3, a4} ∧
                  d1 ≠ d2 ∧ d1 ≠ d3 ∧ d1 ≠ d4 ∧ d2 ≠ d3 ∧ d2 ≠ d4 ∧ d3 ≠ d4 ∧
                  (v7 (d3 - d1) < v7 (d2 - d1) ∨
                    (∃ h : ℕ, h ≤ m ∧
                      v7 (d2 - d1) = h ∧ v7 (d3 - d1) = h ∧ v7 (d4 - d1) = h ∧
                      v7 (d3 - d2) = h ∧ v7 (d4 - d2) = h ∧ v7 (d4 - d3) = h ∧
                      r7 (d3 - d1) = 2 * r7 (d2 - d1) ∧
                      (r7 (d4 - d1) = 3 * r7 (d2 - d1) ∨ r7 (d4 - d1) = 4 * r7 (d2 - d1)))) := by
              intro p q r t hset hpq hpr hpt hqr hqt hrt h2
              have hp : p ∈ ({a1, a2, a3, a4} : Finset ℤ) := by rw [← hset]; simp
              have hq : q ∈ ({a1, a2, a3, a4} : Finset ℤ) := by rw [← hset]; simp
              have hr' : r ∈ ({a1, a2, a3, a4} : Finset ℤ) := by rw [← hset]; simp
              have ht' : t ∈ ({a1, a2, a3, a4} : Finset ℤ) := by rw [← hset]; simp
              set u := r7 (q - p)
              set w := r7 (t - p)
              have hu0 : u ≠ 0 := rval_ne_zero prime7 (sub_ne_zero.mpr hpq.symm)
              have hw0 : w ≠ 0 := rval_ne_zero prime7 (sub_ne_zero.mpr hpt.symm)
              have hwu : w ≠ u := fun heq => by
                have hgt := v7_sub_gt_of_eq_r7
                  (by rw [hv_all t p ht' hp hpt.symm, hv_all q p hq hp hpq.symm]) heq
                  (by intro h0; apply hqt; linarith)
                have hsub : (t - p) - (q - p) = t - q := by ring
                rw [hsub, hv_all t q ht' hq hqt.symm, hv_all t p ht' hp hpt.symm] at hgt; omega
              have hw2u : w ≠ 2 * u := fun heq => by
                have hgt := v7_sub_gt_of_eq_r7
                  (by rw [hv_all t p ht' hp hpt.symm, hv_all r p hr' hp hpr.symm])
                    (heq.trans h2.symm)
                  (by intro h0; apply hrt; linarith)
                have hsub : (t - p) - (r - p) = t - r := by ring
                rw [hsub, hv_all t r ht' hr' hrt.symm, hv_all t p ht' hp hpt.symm] at hgt; omega
              have hw_cases : w = 3 * u ∨ w = 4 * u ∨ w = 5 * u ∨ w = 6 * u := by
                have hc := zmod7_perm10_3456
                simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
                rcases hc u (mem_allZMod7 u) w (mem_allZMod7 w) with (((h0|h0)|h0)|h0) |
                  (((h0|h0)|h0)|h0)
                · exact (hu0 h0).elim
                · exact (hw0 h0).elim
                · exact (hwu h0).elim
                · exact (hw2u h0).elim
                · exact Or.inl h0
                · exact Or.inr (Or.inl h0)
                · exact Or.inr (Or.inr (Or.inl h0))
                · exact Or.inr (Or.inr (Or.inr h0))
              rcases hw_cases with h34 | h34 | h56 | h56
              · exact ⟨p, q, r, t, hset, hpq, hpr, hpt, hqr, hqt, hrt, Or.inr ⟨h, hhm,
                  hv_all q p hq hp hpq.symm, hv_all r p hr' hp hpr.symm, hv_all t p ht' hp hpt.symm,
                  hv_all r q hr' hq hqr.symm, hv_all t q ht' hq hqt.symm,
                    hv_all t r ht' hr' hrt.symm,
                  h2, Or.inl h34⟩⟩
              · exact ⟨p, q, r, t, hset, hpq, hpr, hpt, hqr, hqt, hrt, Or.inr ⟨h, hhm,
                  hv_all q p hq hp hpq.symm, hv_all r p hr' hp hpr.symm, hv_all t p ht' hp hpt.symm,
                  hv_all r q hr' hq hqr.symm, hv_all t q ht' hq hqt.symm,
                    hv_all t r ht' hr' hrt.symm,
                  h2, Or.inr h34⟩⟩
              · have hqr_r : r7 (q - r) = -u := by
                  have h1 := (r7_sub_of_eq_val (x := q - p) (y := r - p)
                    (by rw [hv_all q p hq hp hpq.symm, hv_all r p hr' hp hpr.symm])
                    (by rw [h2]; intro heq; apply hu0; linear_combination -heq)).2
                  rw [show (q - p) - (r - p) = q - r by ring, h2] at h1; rw [h1]; ring
                have hpr_r : r7 (p - r) = -2 * u := by
                  rw [show p - r = -(r - p) by ring,
                    show r7 (-(r - p)) = -r7 (r - p) from rval_neg _, h2]
                  ring
                have htr_r : r7 (t - r) = 3 * u := by
                  have h1 := (r7_sub_of_eq_val (x := t - p) (y := r - p)
                    (by rw [hv_all t p ht' hp hpt.symm, hv_all r p hr' hp hpr.symm])
                    (by rw [h2]; exact hw2u)).2
                  rw [show (t - p) - (r - p) = t - r by ring, h2] at h1
                  rw [h1]; change w - 2 * u = 3 * u; rw [h56]; ring
                refine ⟨r, q, p, t, ?_, hqr.symm, hpr.symm, hrt, hpq.symm, hqt, hpt, Or.inr ⟨h, hhm,
                  hv_all q r hq hr' hqr, hv_all p r hp hr' hpr, hv_all t r ht' hr' hrt.symm,
                  hv_all p q hp hq hpq, hv_all t q ht' hq hqt.symm, hv_all t p ht' hp hpt.symm,
                  ?_, Or.inr ?_⟩⟩
                · rw [← hset]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                  constructor <;> (rintro (h|h|h|h) <;> simp [h])
                · rw [hpr_r, hqr_r]; ring
                · rw [htr_r, hqr_r]; have h7z : (7 : ZMod 7) = 0 := zmod7_seven
                  linear_combination u * h7z
              · have hqr_r : r7 (q - r) = -u := by
                  have h1 := (r7_sub_of_eq_val (x := q - p) (y := r - p)
                    (by rw [hv_all q p hq hp hpq.symm, hv_all r p hr' hp hpr.symm])
                    (by rw [h2]; intro heq; apply hu0; linear_combination -heq)).2
                  rw [show (q - p) - (r - p) = q - r by ring, h2] at h1; rw [h1]; ring
                have hpr_r : r7 (p - r) = -2 * u := by
                  rw [show p - r = -(r - p) by ring,
                    show r7 (-(r - p)) = -r7 (r - p) from rval_neg _, h2]
                  ring
                have htr_r : r7 (t - r) = 4 * u := by
                  have h1 := (r7_sub_of_eq_val (x := t - p) (y := r - p)
                    (by rw [hv_all t p ht' hp hpt.symm, hv_all r p hr' hp hpr.symm])
                    (by rw [h2]; exact hw2u)).2
                  rw [show (t - p) - (r - p) = t - r by ring, h2] at h1
                  rw [h1]; change w - 2 * u = 4 * u; rw [h56]; ring
                refine ⟨r, q, p, t, ?_, hqr.symm, hpr.symm, hrt, hpq.symm, hqt, hpt, Or.inr ⟨h, hhm,
                  hv_all q r hq hr' hqr, hv_all p r hp hr' hpr, hv_all t r ht' hr' hrt.symm,
                  hv_all p q hp hq hpq, hv_all t q ht' hq hqt.symm, hv_all t p ht' hp hpt.symm,
                  ?_, Or.inl ?_⟩⟩
                · rw [← hset]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                  constructor <;> (rintro (h|h|h|h) <;> simp [h])
                · rw [hpr_r, hqr_r]; ring
                · rw [htr_r, hqr_r]; have h7z : (7 : ZMod 7) = 0 := zmod7_seven
                  linear_combination u * h7z
            rcases h6 with h0 | h0 | h0 | h0 | h0 | h0
            · exact finish_pair a1 a2 a3 a4 rfl hne12 hne13 hne14 hne23 hne24 hne34 h0
            · exact finish_pair a1 a2 a4 a3
                (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
                  (rintro (h|h|h|h) <;> simp [h]))
                hne12 hne14 hne13 hne24 hne23 hne34.symm h0
            · exact finish_pair a1 a3 a2 a4
                (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
                  (rintro (h|h|h|h) <;> simp [h]))
                hne13 hne12 hne14 hne23.symm hne34 hne24 h0
            · exact finish_pair a1 a3 a4 a2
                (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
                  (rintro (h|h|h|h) <;> simp [h]))
                hne13 hne14 hne12 hne34 hne23.symm hne24.symm h0
            · exact finish_pair a1 a4 a2 a3
                (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
                  (rintro (h|h|h|h) <;> simp [h]))
                hne14 hne12 hne13 hne24.symm hne34.symm hne23 h0
            · exact finish_pair a1 a4 a3 a2
                (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
                  (rintro (h|h|h|h) <;> simp [h]))
                hne14 hne13 hne12 hne34.symm hne24.symm hne23.symm h0

lemma lemma11_label {m : ℕ} {a1 a2 a3 : ℤ} (s : ZMod 7) (hs : s ≠ 0)
    (hne12 : a1 ≠ a2) (hne13 : a1 ≠ a3) (hne23 : a2 ≠ a3)
    (h12m : v7 (a1 - a2) ≤ m) (h13m : v7 (a1 - a3) ≤ m) (h23m : v7 (a2 - a3) ≤ m) :
    ∃ d1 d2 d3 : ℤ,
      ({d1, d2, d3} : Finset ℤ) = {a1, a2, a3} ∧
      d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d3 ∧
      (v7 (d2 - d3) < v7 (d1 - d3) ∨
        (∃ h : ℕ, h ≤ m ∧
          v7 (d1 - d3) = h ∧ v7 (d2 - d3) = h ∧ v7 (d1 - d2) = h ∧
          (r7 (d1 - d3) = 2 * r7 (d2 - d3) ∨
            (r7 (d1 - d3) = 3 * r7 (d2 - d3) ∧ (r7 (d1 - d3) = s ∨ r7 (d1 - d3) = -s))))) := by
  have hsym : ∀ x y : ℤ, v7 (x - y) = v7 (y - x) := fun x y => by
    have : x - y = -(y - x) := by ring
    rw [this]; unfold v7; exact pval_neg 7 _
  set h := v7 (a1 - a3)
  by_cases h23 : v7 (a2 - a3) ≠ h
  · by_cases hlt : v7 (a2 - a3) < h
    · exact ⟨a1, a2, a3, rfl, hne12, hne13, hne23, Or.inl hlt⟩
    · refine ⟨a2, a1, a3, ?_, hne12.symm, hne23, hne13, Or.inl (by omega)⟩
      ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · push Not at h23
    by_cases h12 : v7 (a1 - a2) ≠ h
    · by_cases hlt : v7 (a1 - a2) < h
      · refine ⟨a3, a1, a2, ?_, hne13.symm, hne23.symm, hne12, Or.inl ?_⟩
        · ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · rw [hsym a3 a2, h23]; exact hlt
      · refine ⟨a1, a3, a2, ?_, hne13, hne12, hne23.symm, Or.inl ?_⟩
        · ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · rw [hsym a3 a2, h23]; omega
    · push Not at h12
      set r1 := r7 (a1 - a3)
      set r2 := r7 (a2 - a3)
      have hr10 : r1 ≠ 0 := rval_ne_zero prime7 (sub_ne_zero.mpr hne13)
      have hr20 : r2 ≠ 0 := rval_ne_zero prime7 (sub_ne_zero.mpr hne23)
      have hr12ne : r1 ≠ r2 := fun heq => by
        have hgt := v7_sub_gt_of_eq_r7 (by omega) heq (by intro h0; apply hne12; linarith)
        have : (a1 - a3) - (a2 - a3) = a1 - a2 := by ring
        rw [this, h12] at hgt; omega
      have hneg : ∀ u v : ℤ, r7 (u - v) = -r7 (v - u) := fun u v => by
        rw [show u - v = -(v - u) by ring]; exact rval_neg _
      have hr_12 : r7 (a1 - a2) = r1 - r2 := by
        have := (r7_sub_of_eq_val (by omega) hr12ne).2
        simpa [show (a1 - a3) - (a2 - a3) = a1 - a2 by ring] using this
      have hr_21 : r7 (a2 - a1) = r2 - r1 := by rw [hneg, hr_12]; ring
      have hr_31 : r7 (a3 - a1) = -r1 := hneg a3 a1
      have hr_32 : r7 (a3 - a2) = -r2 := hneg a3 a2
      have hperm : ∀ x y s0 : ZMod 7, x ≠ 0 → y ≠ 0 → x ≠ y → s0 ≠ 0 →
          let ok (u v : ZMod 7) : Prop := u = 2 * v ∨ (u = 3 * v ∧ (u = s0 ∨ u = -s0))
          ok x y ∨ ok y x ∨ ok (x - y) (-y) ∨ ok (-y) (x - y) ∨
          ok (y - x) (-x) ∨ ok (-x) (y - x) := by
        intro x y s0 hx hy hxy hs0
        have hperm_b := zmod7_perm11_aux
        simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hperm_b
        rcases hperm_b x (mem_allZMod7 x) y (mem_allZMod7 y) s0 (mem_allZMod7 s0) with
          (((h0|h0)|h0)|h0) | (((((h0|h0)|h0)|h0)|h0)|h0)
        · exact (hx h0).elim
        · exact (hy h0).elim
        · exact (hxy h0).elim
        · exact (hs0 h0).elim
        · exact Or.inl h0
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr (Or.inl h0))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h0)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h0))))
      have hv_all : ∀ p q : ℤ, p ∈ ({a1, a2, a3} : Finset ℤ) →
          q ∈ ({a1, a2, a3} : Finset ℤ) → p ≠ q → v7 (p - q) = h := by
        intro p q hp hq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          (first | exact (hpq rfl).elim | exact rfl | exact h23 | exact h12 |
            (rw [hsym]; exact h23) | (rw [hsym]; exact h12) | rw [hsym])
      have mk : ∀ p q r : ℤ,
          ({p, q, r} : Finset ℤ) = {a1, a2, a3} → p ≠ q → p ≠ r → q ≠ r →
          (r7 (p - r) = 2 * r7 (q - r) ∨
            (r7 (p - r) = 3 * r7 (q - r) ∧ (r7 (p - r) = s ∨ r7 (p - r) = -s))) →
          ∃ d1 d2 d3 : ℤ,
            ({d1, d2, d3} : Finset ℤ) = {a1, a2, a3} ∧ d1 ≠ d2 ∧ d1 ≠ d3 ∧ d2 ≠ d3 ∧
            (v7 (d2 - d3) < v7 (d1 - d3) ∨
              (∃ h : ℕ, h ≤ m ∧
                v7 (d1 - d3) = h ∧ v7 (d2 - d3) = h ∧ v7 (d1 - d2) = h ∧
                (r7 (d1 - d3) = 2 * r7 (d2 - d3) ∨
                  (r7 (d1 - d3) = 3 * r7 (d2 - d3) ∧ (r7 (d1 - d3) = s ∨ r7 (d1 - d3) = -s))))) :=
                    by
        intro p q r hset hpq hpr hqr hok
        have hp : p ∈ ({a1, a2, a3} : Finset ℤ) := by rw [← hset]; simp
        have hq : q ∈ ({a1, a2, a3} : Finset ℤ) := by rw [← hset]; simp
        have hr' : r ∈ ({a1, a2, a3} : Finset ℤ) := by rw [← hset]; simp
        exact ⟨p, q, r, hset, hpq, hpr, hqr, Or.inr ⟨h, h13m,
          hv_all p r hp hr' hpr, hv_all q r hq hr' hqr, hv_all p q hp hq hpq, hok⟩⟩
      rcases hperm r1 r2 s hr10 hr20 hr12ne hs with h0 | h0 | h0 | h0 | h0 | h0
      · exact mk a1 a2 a3 rfl hne12 hne13 hne23 h0
      · exact mk a2 a1 a3
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
            (rintro (h|h|h) <;> simp [h])) hne12.symm hne23 hne13 h0
      · exact mk a1 a3 a2
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
            (rintro (h|h|h) <;> simp [h])) hne13 hne12 hne23.symm (by rw [hr_12, hr_32]; exact h0)
      · exact mk a3 a1 a2
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
            (rintro (h|h|h) <;> simp [h])) hne13.symm hne23.symm hne12
              (by rw [hr_32, hr_12]; exact h0)
      · exact mk a2 a3 a1
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
            (rintro (h|h|h) <;> simp [h])) hne23 hne12.symm hne13.symm
              (by rw [hr_21, hr_31]; exact h0)
      · exact mk a3 a2 a1
          (by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;>
            (rintro (h|h|h) <;> simp [h])) hne23.symm hne13.symm hne12.symm
              (by rw [hr_31, hr_21]; exact h0)


lemma q7_mul2_cases {m : ℕ} (x : ℤ) :
    q7 m (2 * x) = 2 * q7 m x ∨ q7 m (2 * x) = 2 * q7 m x + 1 := by
  have hMpos : (0 : ℤ) < ((7 ^ m : ℕ) : ℤ) := by positivity
  set M : ℤ := ((7 ^ m : ℕ) : ℤ)
  have hr0 := Int.emod_nonneg x (ne_of_gt hMpos)
  have hrM := Int.emod_lt_of_pos x hMpos
  set c : ℤ := (2 * (x % M)) / M
  have hc0 : 0 ≤ c := Int.ediv_nonneg (by omega) (le_of_lt hMpos)
  have hc2 : c < 2 := (Int.ediv_lt_iff_lt_mul hMpos).mpr (by linarith)
  have hq := q7_mul2 m x
  change q7 m (2 * x) = 2 * q7 m x + (c : ZMod 7) at hq
  have hc01 : c = 0 ∨ c = 1 := by omega
  rcases hc01 with h | h <;> rw [hq, h] <;> simp

lemma q7_mul3_cases {m : ℕ} (x : ℤ) :
    q7 m (3 * x) = 3 * q7 m x ∨ q7 m (3 * x) = 3 * q7 m x + 1 ∨ q7 m (3 * x) = 3 * q7 m x + 2 := by
  have hMpos : (0 : ℤ) < ((7 ^ m : ℕ) : ℤ) := by positivity
  set M : ℤ := ((7 ^ m : ℕ) : ℤ)
  have hr0 := Int.emod_nonneg x (ne_of_gt hMpos)
  have hrM := Int.emod_lt_of_pos x hMpos
  set c : ℤ := (3 * (x % M)) / M
  have hc0 : 0 ≤ c := Int.ediv_nonneg (by omega) (le_of_lt hMpos)
  have hc3 : c < 3 := (Int.ediv_lt_iff_lt_mul hMpos).mpr (by linarith)
  have hq := q7_mul3 m x
  change q7 m (3 * x) = 3 * q7 m x + (c : ZMod 7) at hq
  have hc012 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc012 with h | h | h <;> rw [hq, h] <;> simp

lemma shift_inClosedM_to_06 {m : ℕ} (hm : 1 ≤ m) {c : ZMod 7} (hc : c ≠ 0)
    {B : Finset ℤ} (hB : InClosedM m B)
    (hBr : ∀ x ∈ B, ¬ (7 : ℤ) ∣ x ∧ r7 x = c) :
    ∃ k : ℤ,
      let lam : ℤ := 1 + k * ((7 ^ m : ℕ) : ℤ)
      InClosedM m (B.image (fun x => lam * x)) ∧
      ∀ x ∈ B, q7 m (lam * x) = 0 ∨ q7 m (lam * x) = 6 := by
  have : Fact (Nat.Prime 7) := ⟨prime7⟩
  obtain ⟨s, hs⟩ := arc2_of_inClosedM hB
  let kz : ZMod 7 := (6 - s) * c⁻¹
  refine ⟨(kz.val : ℤ), ?_, ?_⟩
  · apply inClosedM_lambda0 hB
    intro x hx y hy
    exact (r7_eq_iff_dvd7 (hBr x hx).1 (hBr y hy).1).mp ((hBr x hx).2.trans (hBr y hy).2.symm)
  · intro x hx
    have hq := qval_mul_lambda_eq (p := 7) (m := m) (j := 0) (by norm_num) (by omega)
      (kz.val : ℤ) (x := x) (v7_eq_zero_of_not_dvd (hBr x hx).1)
    simp only [Nat.sub_zero] at hq
    change q7 m ((1 + (kz.val : ℤ) * ((7 ^ m : ℕ) : ℤ)) * x) =
      q7 m x + ((kz.val : ℤ) : ZMod 7) * r7 x at hq
    have hcast : ((kz.val : ℤ) : ZMod 7) = kz := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hq, hcast, (hBr x hx).2]
    have hkc : kz * c = 6 - s := by dsimp [kz]; rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
    rw [hkc]
    have hxmem := hs x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
    rcases hxmem with h | h
    · right; rw [h]; ring
    · left; rw [h]; have h7z : (7 : ZMod 7) = 0 := zmod7_seven
      linear_combination h7z

lemma sec61_mul3_B {m : ℕ} {B : Finset ℤ} (hB : InClosedM m B)
    (h06 : ∀ x ∈ B, q7 m x = 0 ∨ q7 m x = 6) :
    (∀ x ∈ B, q7 m (3 * x) ∈ ({4, 5, 6, 0, 1} : Finset (ZMod 7))) ∨
    (∀ x ∈ B, q7 m (3 * x) ∈ ({5, 6, 0, 1, 2} : Finset (ZMod 7))) := by
  have hall : ∀ x ∈ B, q7 m (3 * x) ∈ ({4, 5, 6, 0, 1, 2} : Finset (ZMod 7)) := by
    intro x hx
    rcases h06 x hx with h0 | h6 <;> rcases q7_mul3_cases (m := m) x with h | h | h
    all_goals rw [h]; first | rw [h0]; decide | rw [h6]; decide
  by_cases h2 : ∃ y ∈ B, q7 m (3 * y) = 2
  · right
    intro x hx
    have hmem := hall x hx
    have hne4 : q7 m (3 * x) ≠ 4 := by
      intro hx4
      obtain ⟨y, hy, hy2⟩ := h2
      obtain ⟨b0, L, hL⟩ := hB
      obtain ⟨δx, hδx, hlox, hhix⟩ := hL x hx
      obtain ⟨δy, hδy, hloy, hhiy⟩ := hL y hy
      set M : ℤ := ((7 ^ m : ℕ) : ℤ)
      set N : ℤ := ((7 ^ (m + 1) : ℕ) : ℤ)
      have hMpos : 0 < M := by positivity
      have hNp : N = 7 * M := by dsimp [M, N]; push_cast [pow_succ]; ring
      have hx6 : q7 m x = 6 := by
        rcases h06 x hx with h0 | h6
        · exfalso
          rcases q7_mul3_cases (m := m) x with h | h | h <;> rw [h, h0] at hx4 <;> revert hx4 <;>
            decide
        · exact h6
      have hy0 : q7 m y = 0 := by
        rcases h06 y hy with h0 | h6
        · exact h0
        · exfalso
          rcases q7_mul3_cases (m := m) y with h | h | h <;> rw [h, h6] at hy2 <;> revert hy2 <;>
            decide
      have hbx := rem_bounds_of_q7 (m := m) (c := 6) (by omega) (by omega) hx6
      have hby := rem_bounds_of_q7 (m := m) (c := 0) (by omega) (by omega) hy0
      have hbx3 := rem_bounds_of_q7 (m := m) (c := 4) (by omega) (by omega) hx4
      have hby3 := rem_bounds_of_q7 (m := m) (c := 2) (by omega) (by omega) hy2
      have hx_rem : (3 * x) % N = 3 * (x % N) - 2 * N := by
        have h1 : 3 * (x % N) - 2 * N ≡ 3 * x [ZMOD N] := by
          have ha : 3 * (x % N) ≡ 3 * x [ZMOD N] := Int.ModEq.mul_left 3 (Int.mod_modEq x N)
          have hb : 3 * (x % N) - 2 * N ≡ 3 * (x % N) [ZMOD N] := by
            rw [Int.modEq_iff_dvd]; exact ⟨2, by ring⟩
          exact hb.trans ha
        have hlo : 0 ≤ 3 * (x % N) - 2 * N := by linarith [hbx.1, hNp]
        have hhi : 3 * (x % N) - 2 * N < N := by linarith [hbx.2, hNp]
        rw [← h1.eq, Int.emod_eq_of_lt hlo hhi]
      have hy_rem : (3 * y) % N = 3 * (y % N) := by
        have h1 : 3 * (y % N) ≡ 3 * y [ZMOD N] := Int.ModEq.mul_left 3 (Int.mod_modEq y N)
        have hlo : 0 ≤ 3 * (y % N) := by linarith [hby.1]
        have hhi : 3 * (y % N) < N := by linarith [hby.2, hNp]
        rw [← h1.eq, Int.emod_eq_of_lt hlo hhi]
      rw [hx_rem] at hbx3
      rw [hy_rem] at hby3
      set tx : ℤ := x % N - N
      set ty : ℤ := y % N
      have hty_tx : 4 * M < 3 * (ty - tx) := by dsimp [tx, ty]; linarith [hbx3.2, hby3.1, hNp]
      have hdvd_diff : N ∣ ((ty - tx) - (δy - δx)) := by
        have hd1 : N ∣ (y - x - (δy - δx)) := by
          have : y - x - (δy - δx) = (y - b0 - δy) - (x - b0 - δx) := by ring
          rw [this]; exact dvd_sub hδy hδx
        have hd2 : N ∣ ((ty - tx) - (y - x)) := by
          have h1 : (y % N) - y = -(N * (y / N)) := by linarith [Int.mul_ediv_add_emod y N]
          have h2 : (x % N) - x = -(N * (x / N)) := by linarith [Int.mul_ediv_add_emod x N]
          refine ⟨x / N - y / N + 1, ?_⟩; dsimp [tx, ty]; linarith
        have := dvd_add hd2 hd1
        have hEq : (ty - tx) - (δy - δx) = ((ty - tx) - (y - x)) + (y - x - (δy - δx)) := by ring
        rw [hEq]; exact this
      rcases hdvd_diff with ⟨t, ht⟩
      have hbd1 : -2 * M < ty - tx ∧ ty - tx < 2 * M := by
        dsimp [tx, ty]; constructor <;> linarith [hbx.1, hbx.2, hby.1, hby.2, hNp]
      have hbd2 : -M ≤ δy - δx ∧ δy - δx ≤ M := by constructor <;> linarith
      have ht0 : t = 0 := by nlinarith [hNp, hMpos]
      rw [ht0, mul_zero] at ht
      have heq : ty - tx = δy - δx := by linarith
      nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h | h | h | h
    · exact (hne4 h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · left
    push Not at h2
    intro x hx
    have hmem := hall x hx
    have hne2 := h2 x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact (hne2 h).elim

lemma sec61_not24_arc5_aux :
    allZMod7.all (fun q4 => allZMod7.all (fun q5 =>
      (q4 == 2 && q5 == 4) || (q4 == 4 && q5 == 2) ||
      hasArc7 5 [0, 6, q4, q5])) = true := by decide

lemma sec61_all_m_arc5_aux :
    allZMod7.all (fun r2 => allZMod7.all (fun r3 => allZMod7.all (fun r4 => allZMod7.all (fun r5 =>
      (r2 == 0 || r3 == 0 || r4 == 0 || r5 == 0 ||
       r2 == r3 || r2 == r4 || r2 == r5 || r3 == r4 || r3 == r5 || r4 == r5) ||
      allZMod7.any (fun u => u != 0 && hasArc7 5 [0, u * r2, u * r3, u * r4, u * r5]))))) = true :=
        by
  decide

lemma sec62_not3_arc4_aux :
    allZMod7.all (fun q4 => (q4 == 3) || hasArc7 4 [0, 6, q4]) = true := by decide

lemma arc2_of_triple_diffs_06 {m : ℕ} {b1 b2 b3 : ℤ}
    (h13 : q7 m (b1 - b3) = 0 ∨ q7 m (b1 - b3) = 6)
    (h23 : q7 m (b2 - b3) = 0 ∨ q7 m (b2 - b3) = 6)
    (h12 : q7 m (b1 - b2) = 0 ∨ q7 m (b1 - b2) = 6) :
    ∃ s : ZMod 7, q7 m b1 ∈ ({s, s + 1} : Finset (ZMod 7)) ∧
      q7 m b2 ∈ ({s, s + 1} : Finset (ZMod 7)) ∧
      q7 m b3 ∈ ({s, s + 1} : Finset (ZMod 7)) := by
  have hb : allZMod7.all (fun q1 => allZMod7.all (fun q2 => allZMod7.all (fun q3 =>
      let ok (a b : ZMod 7) : Bool :=
        ([0, 6] : List (ZMod 7)).contains (a - b) || ([0, 6] : List (ZMod 7)).contains (a - b - 1)
      !(ok q1 q3 && ok q2 q3 && ok q1 q2) ||
      allZMod7.any (fun s =>
        ([s, s + 1] : List (ZMod 7)).contains q1 &&
        ([s, s + 1] : List (ZMod 7)).contains q2 &&
        ([s, s + 1] : List (ZMod 7)).contains q3)))) = true := by decide
  have s13 := q7_sub_carry m b1 b3
  have s23 := q7_sub_carry m b2 b3
  have s12 := q7_sub_carry m b1 b2
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.or_eq_false_iff, List.contains_iff_mem,
    List.any_eq_true, Bool.and_eq_true] at hb
  have hspec := hb (q7 m b1) (mem_allZMod7 _) (q7 m b2) (mem_allZMod7 _) (q7 m b3) (mem_allZMod7 _)
  have hok : ∀ a b d : ZMod 7, (d = 0 ∨ d = 6) → (d = a - b ∨ d = a - b - 1) →
      (a - b ∈ ([0, 6] : List (ZMod 7)) ∨ a - b - 1 ∈ ([0, 6] : List (ZMod 7))) := by
    intro a b d hd hs
    rcases hs with rfl | rfl
    · left; rcases hd with h | h <;> simp [h]
    · right; rcases hd with h | h <;> simp [h]
  rcases hspec with hbad | ⟨s, _, ⟨⟨h1, h2⟩, h3⟩⟩
  · exfalso
    have hnf : ∀ (L : List (ZMod 7)) (x : ZMod 7), L.contains x = false → x ∉ L := by
      intro L x h hx; rw [List.contains_iff_mem.mpr hx] at h; cases h
    have c1 := hok _ _ _ h13 s13
    have c2 := hok _ _ _ h23 s23
    have c3 := hok _ _ _ h12 s12
    rcases hbad with (⟨h1a, h1b⟩ | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩
    · rcases c1 with h | h
      · exact hnf _ _ h1a h
      · exact hnf _ _ h1b h
    · rcases c2 with h | h
      · exact hnf _ _ h2a h
      · exact hnf _ _ h2b h
    · rcases c3 with h | h
      · exact hnf _ _ h3a h
      · exact hnf _ _ h3b h
  · exact ⟨s, by simpa using h1, by simpa using h2, by simpa using h3⟩

lemma sec63_table_choice_aux :
    allZMod7.all (fun et => allZMod7.all (fun ut => allZMod7.all (fun c12 =>
      !(et == 0 || et == 1) || !(c12 == 0 || c12 == 1) ||
      allZMod7.any (fun q45 =>
        let q13 := q45 + et
        let q23 := 3 * (ut - 3 * q13)
        let q12 := q13 - q23 - c12
        let in06 (z : ZMod 7) : Bool := z == 0 || z == 6
        let in0156 (z : ZMod 7) : Bool := z == 0 || z == 1 || z == 5 || z == 6
        (in06 q13 && in06 q23 && in06 q12) ||
        (in06 q45 && in0156 q13 && in0156 q23 && in0156 q12) ||
        (q45 == 3 && q13 == 3 && q23 == 3 && in06 q12))))) = true := by decide

lemma sec63_hm_mid_aux :
    allZMod7.all (fun q0 =>
      allZMod7.any (fun a =>
        ([0, 1] : List (ZMod 7)).all (fun eps =>
          ([-1, 0, 1] : List (ZMod 7)).all (fun d =>
            !badPairs63.contains (q0 - eps, a + d))))) = true := by decide

lemma sec63_hm_both_aux :
    allZMod7.all (fun a => allZMod7.all (fun b =>
      ([false, true] : List Bool).any (fun e1 =>
        ([false, true] : List Bool).any (fun e2 =>
          !badPairs63.contains (a - (if e1 then 1 else 0), b - (if e2 then 1 else 0)))))) = true :=
            by
  decide

lemma sec66a_mid_aux :
    allZMod7.all (fun q0 =>
      allZMod7.any (fun a =>
        ([0, 1] : List (ZMod 7)).all (fun eps =>
          ([-1, 0, 1] : List (ZMod 7)).all (fun d =>
            !badPairs66a.contains (q0 - eps, a + d))))) = true := by decide

lemma sec66a_both_aux :
    allZMod7.all (fun a => allZMod7.all (fun b =>
      ([false, true] : List Bool).any (fun e1 =>
        ([false, true] : List Bool).any (fun e2 =>
          !badPairs66a.contains (b - (if e2 then 1 else 0), a - (if e1 then 1 else 0)))))) = true :=
            by
  decide

lemma sec6_case1 {m : ℕ} (hm : 2 ≤ m) {A : Finset ℤ}
    (hcard : A.card = 5)
    (hA : ∀ x ∈ A, ¬ (7 : ℤ) ∣ x ∧ r7 x = 1)
    (hnd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (x - y)) :
    Good5 m A := by
  have hlen : A.toList.length = 5 := by simp [Finset.length_toList, hcard]
  have hndL : A.toList.Nodup := Finset.nodup_toList A
  rcases hL : A.toList with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  swap
  · rw [hL] at hlen; simp at hlen
  have hAeq : A = {x1, x2, x3, x4, x5} := by
    ext z; rw [← Finset.mem_toList, hL]; simp
  rw [hL] at hndL
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndL
  obtain ⟨⟨h12', h13', h14', h15'⟩, ⟨h23', h24', h25'⟩, ⟨h34', h35'⟩, h45', _⟩ := hndL
  have h12 : x1 ≠ x2 := h12'
  have h13 : x1 ≠ x3 := h13'
  have h14 : x1 ≠ x4 := h14'
  have h15 : x1 ≠ x5 := h15'
  have h23 : x2 ≠ x3 := h23'
  have h24 : x2 ≠ x4 := h24'
  have h25 : x2 ≠ x5 := h25'
  have h34 : x3 ≠ x4 := h34'
  have h35 : x3 ≠ x5 := h35'
  have h45 : x4 ≠ x5 := h45'
  have hle_m : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → v7 (x - y) ≤ m :=
    fun x hx y hy hne => v7_le_m_of_not_dvd (hnd x hx y hy hne)
  by_cases hall_m : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → v7 (x - y) = m
  · set r2 := r7 (x2 - x1)
    set r3 := r7 (x3 - x1)
    set r4 := r7 (x4 - x1)
    set r5 := r7 (x5 - x1)
    have hv_m : ∀ y ∈ ({x2, x3, x4, x5} : Finset ℤ), y ≠ x1 → v7 (y - x1) = m :=
      fun y hy hne =>
        hall_m y (by rw [hAeq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto)
        x1 (by rw [hAeq]; simp) hne
    have hrne0 : r2 ≠ 0 ∧ r3 ≠ 0 ∧ r4 ≠ 0 ∧ r5 ≠ 0 :=
      ⟨rval_ne_zero prime7 (sub_ne_zero.mpr h12.symm),
       rval_ne_zero prime7 (sub_ne_zero.mpr h13.symm),
       rval_ne_zero prime7 (sub_ne_zero.mpr h14.symm),
       rval_ne_zero prime7 (sub_ne_zero.mpr h15.symm)⟩
    have hr_diff : ∀ a b : ℤ, a ∈ A → b ∈ A → a ≠ x1 → b ≠ x1 → a ≠ b →
        r7 (a - x1) ≠ r7 (b - x1) := by
      intro a b ha hb ha1 hb1 hab heq
      have hgt := v7_sub_gt_of_eq_r7 (x := a - x1) (y := b - x1)
        (by rw [hall_m a ha x1 (by rw [hAeq]; simp) ha1, hall_m b hb x1 (by rw [hAeq]; simp) hb1])
        heq (by intro h0; apply hab; linarith)
      rw [show (a - x1) - (b - x1) = a - b by ring, hall_m a ha b hb hab,
        hall_m a ha x1 (by rw [hAeq]; simp) ha1] at hgt
      omega
    have hxA : x2 ∈ A ∧ x3 ∈ A ∧ x4 ∈ A ∧ x5 ∈ A := by rw [hAeq]; simp
    have hspec := sec61_all_m_arc5_aux
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true,
      bne_iff_ne] at hspec
    have hres :=
      hspec r2 (mem_allZMod7 r2) r3 (mem_allZMod7 r3) r4 (mem_allZMod7 r4) r5 (mem_allZMod7 r5)
    rcases hres with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) | ⟨u, _, hu0, harc⟩
    · exact (hrne0.1 h).elim
    · exact (hrne0.2.1 h).elim
    · exact (hrne0.2.2.1 h).elim
    · exact (hrne0.2.2.2 h).elim
    · exact (hr_diff x2 x3 hxA.1 hxA.2.1 h12.symm h13.symm h23 h).elim
    · exact (hr_diff x2 x4 hxA.1 hxA.2.2.1 h12.symm h14.symm h24 h).elim
    · exact (hr_diff x2 x5 hxA.1 hxA.2.2.2 h12.symm h15.symm h25 h).elim
    · exact (hr_diff x3 x4 hxA.2.1 hxA.2.2.1 h13.symm h14.symm h34 h).elim
    · exact (hr_diff x3 x5 hxA.2.1 hxA.2.2.2 h13.symm h15.symm h35 h).elim
    · exact (hr_diff x4 x5 hxA.2.2.1 hxA.2.2.2 h14.symm h15.symm h45 h).elim
    · set lam : ℤ := (u.val : ℤ)
      have hlam7 : ¬ (7 : ℤ) ∣ lam := not_dvd7_zmod_val hu0
      apply good5_scale hlam7
      have harc' : hasArc7 5 [q7 m (lam * x1), q7 m (lam * x2), q7 m (lam * x3),
          q7 m (lam * x4), q7 m (lam * x5)] = true := by
        rw [← hasArc7_shift 5 (q7 m (lam * x1))] at harc
        have hstep : ∀ y : ℤ, y ∈ A → y ≠ x1 →
            q7 m (lam * y) = q7 m (lam * x1) + u * r7 (y - x1) := by
          intro y hy hy1
          have hvm : v7 (lam * (y - x1)) = m := by
            unfold v7; rw [pval_mul_coprime prime7 hlam7]
            exact hall_m y hy x1 (by rw [hAeq]; simp) hy1
          have hd : ((7 ^ m : ℕ) : ℤ) ∣ (lam * (y - x1)) := by
            have h1 := pval_dvd (p := 7) (lam * (y - x1))
            change ((7 ^ v7 (lam * (y - x1)) : ℕ) : ℤ) ∣ _ at h1
            rwa [hvm] at h1
          have hadd := qval_add_of_dvd (p := 7) (m := m) (by norm_num) (x := lam * x1) hd
          rw [show lam * x1 + lam * (y - x1) = lam * y by ring] at hadd
          change q7 m (lam * y) = q7 m (lam * x1) + q7 m (lam * (y - x1)) at hadd
          rw [hadd]
          have hqt : q7 m (lam * (y - x1)) = r7 (lam * (y - x1)) :=
            qval_eq_rval_top (by norm_num) hvm
          rw [hqt]
          unfold r7; rw [rval_mul_coprime prime7 hlam7]
          have hcast : (lam : ZMod 7) = u := by
            dsimp [lam]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          rw [hcast]
        convert harc using 2
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        exact ⟨by ring, hstep x2 hxA.1 h12.symm, hstep x3 hxA.2.1 h13.symm,
          hstep x4 hxA.2.2.1 h14.symm, hstep x5 hxA.2.2.2 h15.symm⟩
      obtain ⟨s0, hs0⟩ := hasArc7_5_mem harc'
      refine good5_of_hasShift7 (by omega) (c := u) hu0
        (B1 := {s0, s0 + 1, s0 + 2, s0 + 3, s0 + 4}) (B2 := ∅) (B4 := ∅) ?_ (shift7_L5 s0)
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hcast : (lam : ZMod 7) = u := by
        dsimp [lam]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      refine ⟨not_dvd7_mul hlam7 (hA y hy).1, Or.inl ⟨?_, ?_⟩⟩
      · unfold r7; rw [rval_mul_coprime prime7 hlam7, hcast]
        change u * r7 y = u; rw [(hA y hy).2, mul_one]
      · rw [hAeq] at hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact hs0 _ (by simp)
  · push Not at hall_m
    obtain ⟨p0, hp0, q0, hq0, hpq, hvlt⟩ := hall_m
    have hlt_m : v7 (p0 - q0) < m := by
      have := hle_m p0 hp0 q0 hq0 hpq; omega
    have hsub_card : ((A.erase p0).erase q0).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq0⟩),
        Finset.card_erase_of_mem hp0, hcard]
    have hrest_len : ((A.erase p0).erase q0).toList.length = 3 := by
      simp [Finset.length_toList, hsub_card]
    have hrest_nd : ((A.erase p0).erase q0).toList.Nodup := Finset.nodup_toList _
    rcases hR : ((A.erase p0).erase q0).toList with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩
    · rw [hR] at hrest_len; simp at hrest_len
    · rw [hR] at hrest_len; simp at hrest_len
    · rw [hR] at hrest_len; simp at hrest_len
    swap
    · rw [hR] at hrest_len; simp at hrest_len
    have hr_mem : ∀ z, z ∈ ([r1, r2, r3] : List ℤ) ↔ z ∈ (A.erase p0).erase q0 := by
      intro z; rw [← hR, Finset.mem_toList]
    have hr1 : r1 ∈ A ∧ r1 ≠ p0 ∧ r1 ≠ q0 := by
      have := (hr_mem r1).mp (by simp); simp only [Finset.mem_erase] at this
      exact ⟨this.2.2, this.2.1, this.1⟩
    have hr2 : r2 ∈ A ∧ r2 ≠ p0 ∧ r2 ≠ q0 := by
      have := (hr_mem r2).mp (by simp); simp only [Finset.mem_erase] at this
      exact ⟨this.2.2, this.2.1, this.1⟩
    have hr3 : r3 ∈ A ∧ r3 ≠ p0 ∧ r3 ≠ q0 := by
      have := (hr_mem r3).mp (by simp); simp only [Finset.mem_erase] at this
      exact ⟨this.2.2, this.2.1, this.1⟩
    rw [hR] at hrest_nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hrest_nd
    obtain ⟨⟨hr12', _⟩, _, _⟩ := hrest_nd
    have hr12 : r1 ≠ r2 := hr12'
    have hA_pq : A = {p0, q0, r1, r2, r3} := by
      ext z
      by_cases zp : z = p0
      · subst zp; simp [hp0]
      · by_cases zq : z = q0
        · subst zq; simp [hq0]
        · have := hr_mem z
          simp only [Finset.mem_erase, List.mem_cons, List.not_mem_nil, or_false] at this
          simp only [Finset.mem_insert, Finset.mem_singleton]
          tauto
    have h4sub : ({p0, q0, r1, r2} : Finset ℤ) ⊆ A := by
      intro z hz; rw [hA_pq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    obtain ⟨d1, d2, d3, d4, hdset, hd12, hd13, hd14, hd23, hd24, hd34, hdcase⟩ :=
      lemma10_label (m := m) hpq hr1.2.1.symm hr2.2.1.symm hr1.2.2.symm hr2.2.2.symm hr12
        (fun x hx y hy hne => hle_m x (h4sub hx) y (h4sub hy) hne)
    have hA_d : A = {d1, d2, d3, d4, r3} := by
      ext z; rw [hA_pq]
      have hmem4 : z ∈ ({d1, d2, d3, d4} : Finset ℤ) ↔ z ∈ ({p0, q0, r1, r2} : Finset ℤ) := by
        rw [hdset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem4 ⊢
      constructor
      · rintro (h | h | h | h | h)
        · rcases hmem4.mpr (Or.inl h) with h' | h' | h' | h' <;> simp [h']
        · rcases hmem4.mpr (Or.inr (Or.inl h)) with h' | h' | h' | h' <;> simp [h']
        · rcases hmem4.mpr (Or.inr (Or.inr (Or.inl h))) with h' | h' | h' | h' <;> simp [h']
        · rcases hmem4.mpr (Or.inr (Or.inr (Or.inr h))) with h' | h' | h' | h' <;> simp [h']
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | h | h | h | h)
        · rcases hmem4.mp (Or.inl h) with h' | h' | h' | h' <;> simp [h']
        · rcases hmem4.mp (Or.inr (Or.inl h)) with h' | h' | h' | h' <;> simp [h']
        · rcases hmem4.mp (Or.inr (Or.inr (Or.inl h))) with h' | h' | h' | h' <;> simp [h']
        · rcases hmem4.mp (Or.inr (Or.inr (Or.inr h))) with h' | h' | h' | h' <;> simp [h']
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have hclosed : ∃ lam : ℤ, ¬ (7 : ℤ) ∣ lam ∧ InClosedM m {lam * d1, lam * d2, lam * d3} := by
      rcases hdcase with hlt | ⟨h, hhm, hv21, hv31, hv41, hv32, hv42, hv43, hr31, _⟩
      · obtain ⟨lam, hlam, hc⟩ := lemma9_diff_val (m := m) (b1 := d2) (b2 := d3) (b3 := d1)
          (sub_ne_zero.mpr hd12.symm) (sub_ne_zero.mpr hd13.symm)
          (hle_m d2 (by rw [hA_d]; simp) d1 (by rw [hA_d]; simp) hd12.symm) hlt
        refine ⟨lam, hlam, ?_⟩
        convert hc using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (h|h|h) <;> simp [h])
      · have hlt' : h < m := by
          have hp_in : p0 ∈ ({d1, d2, d3, d4} : Finset ℤ) := by rw [hdset]; simp
          have hq_in : q0 ∈ ({d1, d2, d3, d4} : Finset ℤ) := by rw [hdset]; simp
          have hsym : ∀ a b : ℤ, v7 (a - b) = v7 (b - a) := fun a b => by
            rw [show a - b = -(b - a) by ring]; unfold v7; exact pval_neg 7 _
          have hv_pq : v7 (p0 - q0) = h := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
            rcases hp_in with rfl | rfl | rfl | rfl <;>
              rcases hq_in with rfl | rfl | rfl | rfl <;>
              (first
                | exact (hpq rfl).elim | exact hv21 | exact hv31 | exact hv41
                | exact hv32 | exact hv42 | exact hv43
                | (rw [hsym]; first
                  | exact hv21 | exact hv31 | exact hv41
                  | exact hv32 | exact hv42 | exact hv43))
          omega
        obtain ⟨lam, hlam, hc⟩ := lemma9_r2 (m := m) (b1 := d2) (b2 := d3) (b3 := d1)
          (sub_ne_zero.mpr hd12.symm) (by omega) (by omega) hr31
        refine ⟨lam, hlam, ?_⟩
        convert hc using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (h|h|h) <;> simp [h])
    obtain ⟨lam1, hlam1, hcl1⟩ := hclosed
    apply good5_scale hlam1
    let c1 : ZMod 7 := (lam1 : ZMod 7)
    have hc1ne : c1 ≠ 0 := by
      intro h0; exact hlam1 ((ZMod.intCast_zmod_eq_zero_iff_dvd lam1 7).mp h0)
    have hA1 : ∀ y ∈ A.image (fun x => lam1 * x), ¬ (7 : ℤ) ∣ y ∧ r7 y = c1 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      refine ⟨not_dvd7_mul hlam1 (hA x hx).1, ?_⟩
      unfold r7; rw [rval_mul_coprime prime7 hlam1]
      change c1 * r7 x = c1; rw [(hA x hx).2, mul_one]
    set B1 : Finset ℤ := {lam1 * d1, lam1 * d2, lam1 * d3}
    have hB1sub : B1 ⊆ A.image (fun x => lam1 * x) := by
      intro y hy; simp only [B1, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (by rw [hA_d]; simp)
    obtain ⟨k0, hcl2, h06⟩ := shift_inClosedM_to_06 (by omega) hc1ne hcl1
      (fun y hy => hA1 y (hB1sub hy))
    set lam2 : ℤ := 1 + k0 * ((7 ^ m : ℕ) : ℤ)
    have hlam2 : ¬ (7 : ℤ) ∣ lam2 := by
      dsimp [lam2]; simpa using not_dvd7_lambda (m := m) (j := 0) (by omega) k0
    apply good5_scale hlam2
    set B2 : Finset ℤ := B1.image (fun x => lam2 * x)
    set y4 : ℤ := lam2 * (lam1 * d4)
    set y5 : ℤ := lam2 * (lam1 * r3)
    have hB2_06 : ∀ y ∈ B2, q7 m y = 0 ∨ q7 m y = 6 := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact h06 x hx
    have hA2_eq : (A.image (fun x => lam1 * x)).image (fun x => lam2 * x) =
        B2 ∪ {y4, y5} := by
      ext z; simp only [B2, B1, y4, y5, Finset.mem_union, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton, hA_d]
      constructor
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        rcases hx with hx0 | hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
        · left; exact ⟨lam1 * d1, Or.inl rfl, rfl⟩
        · left; exact ⟨lam1 * d2, Or.inr (Or.inl rfl), rfl⟩
        · left; exact ⟨lam1 * d3, Or.inr (Or.inr rfl), rfl⟩
        · right; left; rfl
        · right; right; rfl
      · rintro (⟨w, hw, rfl⟩ | hz | hz)
        · rcases hw with hw0 | hw0 | hw0 <;> rw [hw0]
          · exact ⟨lam1 * d1, ⟨d1, Or.inl rfl, rfl⟩, rfl⟩
          · exact ⟨lam1 * d2, ⟨d2, Or.inr (Or.inl rfl), rfl⟩, rfl⟩
          · exact ⟨lam1 * d3, ⟨d3, Or.inr (Or.inr (Or.inl rfl)), rfl⟩, rfl⟩
        · rw [hz]; exact ⟨lam1 * d4, ⟨d4, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩, rfl⟩
        · rw [hz]; exact ⟨lam1 * r3, ⟨r3, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩, rfl⟩
    have hA2_r : ∀ z ∈ B2 ∪ {y4, y5}, ¬ (7 : ℤ) ∣ z ∧ r7 z = c1 := by
      intro z hz
      rw [← hA2_eq] at hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      refine ⟨not_dvd7_mul hlam2 (hA1 w hw).1, ?_⟩
      have hlam2z : (lam2 : ZMod 7) = 1 := by
        dsimp [lam2]; push_cast
        have h7m : ((7 : ZMod 7) ^ m) = 0 := by
          obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          rw [hm', pow_succ, zmod7_seven, mul_zero]
        rw [h7m]; ring
      unfold r7; rw [rval_mul_coprime prime7 hlam2, hlam2z, one_mul]; exact (hA1 w hw).2
    by_cases h24 : (q7 m y4 = 2 ∧ q7 m y5 = 4) ∨ (q7 m y4 = 4 ∧ q7 m y5 = 2)
    · apply good5_scale (u := 3) (by omega)
      have h3y45 : q7 m (3 * y4) ∈ ({5, 6, 0, 1} : Finset (ZMod 7)) ∧
          q7 m (3 * y5) ∈ ({5, 6, 0, 1} : Finset (ZMod 7)) := by
        rcases h24 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> constructor
        all_goals
          (first | (rcases q7_mul3_cases (m := m) y4 with h | h | h <;> rw [h, h4] <;> decide) |
            (rcases q7_mul3_cases (m := m) y5 with h | h | h <;> rw [h, h5] <;> decide))
      have hc3ne : (3 : ZMod 7) * c1 ≠ 0 := by
        have : Fact (Nat.Prime 7) := ⟨prime7⟩
        exact mul_ne_zero (by decide) hc1ne
      rcases sec61_mul3_B hcl2 hB2_06 with h41 | h52
      · have hs : hasShift7 {4, 5, 6, 0, 1} ∅ ∅ := by
          convert shift7_L5 4 using 1; decide
        refine good5_of_hasShift7 (by omega) (c := 3 * c1) hc3ne ?_ hs
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        rw [hA2_eq] at hw
        refine ⟨not_dvd7_mul (by omega) (hA2_r w hw).1, Or.inl ⟨?_, ?_⟩⟩
        · unfold r7; rw [rval_mul_coprime prime7 (by omega : ¬ (7 : ℤ) ∣ 3)]
          change (3 : ZMod 7) * r7 w = 3 * c1; rw [(hA2_r w hw).2]
        · rcases Finset.mem_union.mp hw with hwB | hw45
          · exact h41 w hwB
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw45
            rcases hw45 with rfl | rfl
            · exact Finset.mem_insert_of_mem h3y45.1
            · exact Finset.mem_insert_of_mem h3y45.2
      · have hs : hasShift7 {5, 6, 0, 1, 2} ∅ ∅ := by
          convert shift7_L5 5 using 1; decide
        refine good5_of_hasShift7 (by omega) (c := 3 * c1) hc3ne ?_ hs
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        rw [hA2_eq] at hw
        refine ⟨not_dvd7_mul (by omega) (hA2_r w hw).1, Or.inl ⟨?_, ?_⟩⟩
        · unfold r7; rw [rval_mul_coprime prime7 (by omega : ¬ (7 : ℤ) ∣ 3)]
          change (3 : ZMod 7) * r7 w = 3 * c1; rw [(hA2_r w hw).2]
        · rcases Finset.mem_union.mp hw with hwB | hw45
          · exact h52 w hwB
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hw45
            rcases hw45 with hw0 | hw0 <;> rw [hw0]
            · have h := h3y45.1; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
              rcases h with h | h | h | h <;> simp [h]
            · have h := h3y45.2; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
              rcases h with h | h | h | h <;> simp [h]
    · have haux := sec61_not24_arc5_aux
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at haux
      have harc : hasArc7 5 [0, 6, q7 m y4, q7 m y5] = true := by
        rcases haux (q7 m y4) (mem_allZMod7 _) (q7 m y5) (mem_allZMod7 _) with (h | h) | h
        · exact (h24 (Or.inl h)).elim
        · exact (h24 (Or.inr h)).elim
        · exact h
      obtain ⟨s0, hs0⟩ := hasArc7_5_mem harc
      refine good5_of_hasShift7 (by omega) (c := c1) hc1ne
        (B1 := {s0, s0 + 1, s0 + 2, s0 + 3, s0 + 4}) (B2 := ∅) (B4 := ∅) ?_ (shift7_L5 s0)
      intro z hz
      rw [hA2_eq] at hz
      refine ⟨(hA2_r z hz).1, Or.inl ⟨(hA2_r z hz).2, ?_⟩⟩
      rcases Finset.mem_union.mp hz with hzB | hz45
      · rcases hB2_06 z hzB with h0 | h6
        · rw [h0]; exact hs0 0 (by simp)
        · rw [h6]; exact hs0 6 (by simp)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz45
        rcases hz45 with rfl | rfl
        · exact hs0 _ (by simp)
        · exact hs0 _ (by simp)

lemma sec6_case2 {m : ℕ} (hm : 2 ≤ m) {C1 : Finset ℤ} {d5 : ℤ}
    (hcard : C1.card = 4)
    (hC1 : ∀ x ∈ C1, ¬ (7 : ℤ) ∣ x ∧ r7 x = 1)
    (hd5 : ¬ (7 : ℤ) ∣ d5 ∧ (r7 d5 = 2 ∨ r7 d5 = 4))
    (hnd : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (x - y)) :
    Good5 m (insert d5 C1) := by
  have hlen : C1.toList.length = 4 := by simp [Finset.length_toList, hcard]
  have hndL : C1.toList.Nodup := Finset.nodup_toList C1
  rcases hL : C1.toList with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  swap
  · rw [hL] at hlen; simp at hlen
  have hC1eq : C1 = {a1, a2, a3, a4} := by ext z; rw [← Finset.mem_toList, hL]; simp
  rw [hL] at hndL
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndL
  obtain ⟨⟨h12', h13', h14'⟩, ⟨h23', h24'⟩, h34', _⟩ := hndL
  have h12 : a1 ≠ a2 := h12'
  have h13 : a1 ≠ a3 := h13'
  have h14 : a1 ≠ a4 := h14'
  have h23 : a2 ≠ a3 := h23'
  have h24 : a2 ≠ a4 := h24'
  have h34 : a3 ≠ a4 := h34'
  have hle_m : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → v7 (x - y) ≤ m :=
    fun x hx y hy hne => v7_le_m_of_not_dvd (hnd x hx y hy hne)
  obtain ⟨d1, d2, d3, d4, hdset, hd12, hd13, hd14, hd23, hd24, hd34, hdcase⟩ :=
    lemma10_label (m := m) h12 h13 h14 h23 h24 h34
      (fun x hx y hy hne => hle_m x (hC1eq ▸ hx) y (hC1eq ▸ hy) hne)
  have hC1_d : C1 = {d1, d2, d3, d4} := by rw [hC1eq, hdset]
  have solve_closed : ∀ (lam1 : ℤ), ¬ (7 : ℤ) ∣ lam1 →
      InClosedM m {lam1 * d1, lam1 * d2, lam1 * d3} → Good5 m (insert d5 C1) := by
    intro lam1 hlam1 hcl1
    apply good5_scale hlam1
    let c1 : ZMod 7 := (lam1 : ZMod 7)
    have hc1ne : c1 ≠ 0 := fun h0 => hlam1 ((ZMod.intCast_zmod_eq_zero_iff_dvd lam1 7).mp h0)
    have hC1_1 : ∀ y ∈ C1.image (fun x => lam1 * x), ¬ (7 : ℤ) ∣ y ∧ r7 y = c1 := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      refine ⟨not_dvd7_mul hlam1 (hC1 x hx).1, ?_⟩
      unfold r7; rw [rval_mul_coprime prime7 hlam1]; change c1 * r7 x = c1
      rw [(hC1 x hx).2, mul_one]
    set B1 : Finset ℤ := {lam1 * d1, lam1 * d2, lam1 * d3}
    have hB1sub : B1 ⊆ C1.image (fun x => lam1 * x) := by
      intro y hy; simp only [B1, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (by rw [hC1_d]; simp)
    obtain ⟨k0, hcl2, h06⟩ :=
      shift_inClosedM_to_06 (by omega) hc1ne hcl1 (fun y hy => hC1_1 y (hB1sub hy))
    set lam2 : ℤ := 1 + k0 * ((7 ^ m : ℕ) : ℤ)
    have hlam2 : ¬ (7 : ℤ) ∣ lam2 := by
      dsimp [lam2]; simpa using not_dvd7_lambda (m := m) (j := 0) (by omega) k0
    apply good5_scale hlam2
    set lam := lam2 * lam1
    have hlam7 : ¬ (7 : ℤ) ∣ lam := not_dvd7_mul hlam2 hlam1
    have hlamz : (lam : ZMod 7) = c1 := by
      dsimp [lam, lam2, c1]; push_cast
      have h7m : ((7 : ZMod 7) ^ m) = 0 := by
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [hm', pow_succ, zmod7_seven, mul_zero]
      rw [h7m]; ring
    have hB2_06 : ∀ x ∈ ({d1, d2, d3} : Finset ℤ), q7 m (lam2 * (lam1 * x)) = 0 ∨
      q7 m (lam2 * (lam1 * x)) = 6 := by
      intro x hx; apply h06 (lam1 * x)
      simp only [B1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> simp
    by_cases hq4 : q7 m (lam2 * (lam1 * d4)) = 3
    · apply good5_scale (u := 2) (by omega)
      have hc2ne : (2 : ZMod 7) * c1 ≠ 0 := by
        have : Fact (Nat.Prime 7) := ⟨prime7⟩; exact mul_ne_zero (by decide) hc1ne
      have hall_arc : ∀ x ∈ C1, q7 m (2 * (lam2 * (lam1 * x))) ∈ ({5, 6, 0, 1} : Finset (ZMod 7)) :=
        by
        intro x hx; rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
        · rcases hB2_06 d1 (by simp) with h0 | h6 <;>
            rcases q7_mul2_cases (m := m) (lam2 * (lam1 * d1)) with h | h <;> rw [h]
          · rw [h0]; decide
          · rw [h0]; decide
          · rw [h6]; decide
          · rw [h6]; decide
        · rcases hB2_06 d2 (by simp) with h0 | h6 <;>
            rcases q7_mul2_cases (m := m) (lam2 * (lam1 * d2)) with h | h <;> rw [h]
          · rw [h0]; decide
          · rw [h0]; decide
          · rw [h6]; decide
          · rw [h6]; decide
        · rcases hB2_06 d3 (by simp) with h0 | h6 <;>
            rcases q7_mul2_cases (m := m) (lam2 * (lam1 * d3)) with h | h <;> rw [h]
          · rw [h0]; decide
          · rw [h0]; decide
          · rw [h6]; decide
          · rw [h6]; decide
        · rcases q7_mul2_cases (m := m) (lam2 * (lam1 * d4)) with h | h <;> rw [h, hq4] <;> decide
      set q5 : ZMod 7 := q7 m (2 * (lam2 * (lam1 * d5)))
      rcases hd5.2 with hr5 | hr5
      · have hs : hasShift7 {5, 6, 0, 1} {q5} ∅ := by
          convert (shift7_L4_1 5 q5).1 using 1; decide
        refine good5_of_hasShift7 (by omega) (c := 2 * c1) hc2ne ?_ hs
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w2, hw2, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨w1, hw1, rfl⟩
        rcases Finset.mem_image.mp hw1 with ⟨x, hx, rfl⟩
        rcases Finset.mem_insert.mp hx with hx5 | hxC
        · rw [hx5]
          refine ⟨not_dvd7_mul (by omega) (not_dvd7_mul hlam2 (not_dvd7_mul hlam1 hd5.1)),
            Or.inr (Or.inl ⟨?_, by simp [q5]⟩)⟩
          rw [show 2 * (lam2 * (lam1 * d5)) = (2 * lam) * d5 by dsimp [lam]; ring]
          unfold r7; rw [rval_mul_coprime prime7 (not_dvd7_mul (by omega) hlam7)]
          push_cast; rw [hlamz]; change (2 : ZMod 7) * c1 * r7 d5 = 2 * (2 * c1); rw [hr5]; ring
        · refine ⟨not_dvd7_mul (by omega) (not_dvd7_mul hlam2 (not_dvd7_mul hlam1 (hC1 x hxC).1)),
            Or.inl ⟨?_, hall_arc x hxC⟩⟩
          rw [show 2 * (lam2 * (lam1 * x)) = (2 * lam) * x by dsimp [lam]; ring]
          unfold r7; rw [rval_mul_coprime prime7 (not_dvd7_mul (by omega) hlam7)]
          push_cast; rw [hlamz]; change (2 : ZMod 7) * c1 * r7 x = 2 * c1
          rw [(hC1 x hxC).2, mul_one]
      · have hs : hasShift7 {5, 6, 0, 1} ∅ {q5} := by
          convert (shift7_L4_1 5 q5).2 using 1; decide
        refine good5_of_hasShift7 (by omega) (c := 2 * c1) hc2ne ?_ hs
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w2, hw2, rfl⟩
        rcases Finset.mem_image.mp hw2 with ⟨w1, hw1, rfl⟩
        rcases Finset.mem_image.mp hw1 with ⟨x, hx, rfl⟩
        rcases Finset.mem_insert.mp hx with hx5 | hxC
        · rw [hx5]
          refine ⟨not_dvd7_mul (by omega) (not_dvd7_mul hlam2 (not_dvd7_mul hlam1 hd5.1)),
            Or.inr (Or.inr ⟨?_, by simp [q5]⟩)⟩
          rw [show 2 * (lam2 * (lam1 * d5)) = (2 * lam) * d5 by dsimp [lam]; ring]
          unfold r7; rw [rval_mul_coprime prime7 (not_dvd7_mul (by omega) hlam7)]
          push_cast; rw [hlamz]; change (2 : ZMod 7) * c1 * r7 d5 = 4 * (2 * c1); rw [hr5]; ring
        · refine ⟨not_dvd7_mul (by omega) (not_dvd7_mul hlam2 (not_dvd7_mul hlam1 (hC1 x hxC).1)),
            Or.inl ⟨?_, hall_arc x hxC⟩⟩
          rw [show 2 * (lam2 * (lam1 * x)) = (2 * lam) * x by dsimp [lam]; ring]
          unfold r7; rw [rval_mul_coprime prime7 (not_dvd7_mul (by omega) hlam7)]
          push_cast; rw [hlamz]; change (2 : ZMod 7) * c1 * r7 x = 2 * c1
          rw [(hC1 x hxC).2, mul_one]
    · have haux := sec62_not3_arc4_aux
      simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at haux
      have harc : hasArc7 4 [0, 6, q7 m (lam2 * (lam1 * d4))] = true := by
        rcases haux (q7 m (lam2 * (lam1 * d4))) (mem_allZMod7 _) with h3 | hok
        · exact (hq4 h3).elim
        · exact hok
      obtain ⟨s0, hs0⟩ := hasArc7_4_mem harc
      set q5 : ZMod 7 := q7 m (lam2 * (lam1 * d5))
      have hC1_in : ∀ x ∈ C1,
        q7 m (lam2 * (lam1 * x)) ∈ ({s0, s0 + 1, s0 + 2, s0 + 3} : Finset (ZMod 7)) := by
        intro x hx; rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
        · rcases hB2_06 d1 (by simp) with h | h <;> rw [h] <;> exact hs0 _ (by simp)
        · rcases hB2_06 d2 (by simp) with h | h <;> rw [h] <;> exact hs0 _ (by simp)
        · rcases hB2_06 d3 (by simp) with h | h <;> rw [h] <;> exact hs0 _ (by simp)
        · exact hs0 _ (by simp)
      rcases hd5.2 with hr5 | hr5
      · refine good5_of_hasShift7 (by omega) (c := c1) hc1ne ?_ (shift7_L4_1 s0 q5).1
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w1, hw1, rfl⟩
        rcases Finset.mem_image.mp hw1 with ⟨x, hx, rfl⟩
        rcases Finset.mem_insert.mp hx with hx5 | hxC
        · rw [hx5]
          refine ⟨not_dvd7_mul hlam2 (not_dvd7_mul hlam1 hd5.1), Or.inr (Or.inl ⟨?_, by simp [q5]⟩)⟩
          rw [show lam2 * (lam1 * d5) = lam * d5 by dsimp [lam]; ring]
          unfold r7; rw [rval_mul_coprime prime7 hlam7, hlamz]
          change c1 * r7 d5 = 2 * c1; rw [hr5]; ring
        · refine ⟨not_dvd7_mul hlam2 (not_dvd7_mul hlam1 (hC1 x hxC).1), Or.inl ⟨?_, hC1_in x hxC⟩⟩
          rw [show lam2 * (lam1 * x) = lam * x by dsimp [lam]; ring]
          unfold r7; rw [rval_mul_coprime prime7 hlam7, hlamz]
          change c1 * r7 x = c1; rw [(hC1 x hxC).2, mul_one]
      · refine good5_of_hasShift7 (by omega) (c := c1) hc1ne ?_ (shift7_L4_1 s0 q5).2
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w1, hw1, rfl⟩
        rcases Finset.mem_image.mp hw1 with ⟨x, hx, rfl⟩
        rcases Finset.mem_insert.mp hx with hx5 | hxC
        · rw [hx5]
          refine ⟨not_dvd7_mul hlam2 (not_dvd7_mul hlam1 hd5.1), Or.inr (Or.inr ⟨?_, by simp [q5]⟩)⟩
          rw [show lam2 * (lam1 * d5) = lam * d5 by dsimp [lam]; ring]
          unfold r7; rw [rval_mul_coprime prime7 hlam7, hlamz]
          change c1 * r7 d5 = 4 * c1; rw [hr5]; ring
        · refine ⟨not_dvd7_mul hlam2 (not_dvd7_mul hlam1 (hC1 x hxC).1), Or.inl ⟨?_, hC1_in x hxC⟩⟩
          rw [show lam2 * (lam1 * x) = lam * x by dsimp [lam]; ring]
          unfold r7; rw [rval_mul_coprime prime7 hlam7, hlamz]
          change c1 * r7 x = c1; rw [(hC1 x hxC).2, mul_one]
  rcases hdcase with hlt | ⟨h, hhm, hv21, hv31, hv41, hv32, hv42, hv43, hr31, hr41⟩
  · obtain ⟨lam1, hlam1, hc⟩ := lemma9_diff_val (m := m) (b1 := d2) (b2 := d3) (b3 := d1)
      (sub_ne_zero.mpr hd12.symm) (sub_ne_zero.mpr hd13.symm)
      (hle_m d2 (by rw [hC1_d]; simp) d1 (by rw [hC1_d]; simp) hd12.symm) hlt
    refine solve_closed lam1 hlam1 ?_
    convert hc using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (h|h|h) <;> simp [h])
  · by_cases hhm_lt : h < m
    · obtain ⟨lam1, hlam1, hc⟩ := lemma9_r2 (m := m) (b1 := d2) (b2 := d3) (b3 := d1)
        (sub_ne_zero.mpr hd12.symm) (by omega) (by omega) hr31
      refine solve_closed lam1 hlam1 ?_
      convert hc using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> (rintro (h|h|h) <;> simp [h])
    · have hheq : h = m := by omega
      subst hheq
      obtain ⟨u, hu7, hq21⟩ :=
        set_q7_top (m := h) (sub_ne_zero.mpr hd12.symm) hv21 (t := 1) (by decide)
      apply good5_scale hu7
      let cu : ZMod 7 := (u : ZMod 7)
      have hcune : cu ≠ 0 := fun h0 => hu7 ((ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp h0)
      have hdvd_diff : ∀ y ∈ ({d2, d3, d4} : Finset ℤ), ((7 ^ h : ℕ) : ℤ) ∣ (u * (y - d1)) := by
        intro y hy
        have hvy : v7 (y - d1) = h := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl <;> assumption
        have hd1 := pval_dvd (p := 7) (y - d1)
        change ((7 ^ v7 (y - d1) : ℕ) : ℤ) ∣ (y - d1) at hd1
        rw [hvy] at hd1; exact dvd_mul_of_dvd_right hd1 u
      have hq_u : ∀ (y : ℤ) (c : ZMod 7), v7 (y - d1) = h → r7 (y - d1) = c * r7 (d2 - d1) →
          q7 h (u * (y - d1)) = c := by
        intro y c hvy hry
        have hvm : v7 (u * (y - d1)) = h := by
          unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hvy
        have hvm2 : v7 (u * (d2 - d1)) = h := by
          unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hv21
        have hq1 : q7 h (u * (d2 - d1)) = cu * r7 (d2 - d1) := by
          unfold q7; rw [qval_eq_rval_top (by norm_num) hvm2, rval_mul_coprime prime7 hu7]; rfl
        have hq2 : q7 h (u * (y - d1)) = cu * r7 (y - d1) := by
          unfold q7; rw [qval_eq_rval_top (by norm_num) hvm, rval_mul_coprime prime7 hu7]; rfl
        rw [hq2, hry, ← mul_assoc, mul_comm cu c, mul_assoc, ← hq1, hq21, mul_one]
      have hq_add : ∀ (lam : ℤ) (y : ℤ), ((7 ^ h : ℕ) : ℤ) ∣ (u * (y - d1)) →
          q7 h (lam * (u * y)) = q7 h (lam * (u * d1)) + q7 h (lam * (u * (y - d1))) := by
        intro lam y hdy
        have hd' : ((7 ^ h : ℕ) : ℤ) ∣ (lam * (u * (y - d1))) := dvd_mul_of_dvd_right hdy lam
        have ha := qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := lam * (u * d1)) hd'
        rw [show lam * (u * d1) + lam * (u * (y - d1)) = lam * (u * y) by ring] at ha
        exact ha
      have hq31 : q7 h (u * (d3 - d1)) = 2 := hq_u d3 2 hv31 hr31
      rcases hr41 with hr41_3 | hr41_4
      · have hq41 : q7 h (u * (d4 - d1)) = 3 := hq_u d4 3 hv41 hr41_3
        set s0 := q7 h (u * d1)
        set q5 := q7 h (u * d5)
        have hC1_in : ∀ x ∈ C1, q7 h (u * x) ∈ ({s0, s0 + 1, s0 + 2, s0 + 3} : Finset (ZMod 7)) :=
          by
          intro x hx; rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
          · simp [s0]
          · have := hq_add 1 d2 (hdvd_diff d2 (by simp)); simp only [one_mul] at this
            rw [this, hq21]; simp [s0]
          · have := hq_add 1 d3 (hdvd_diff d3 (by simp)); simp only [one_mul] at this
            rw [this, hq31]; simp [s0]
          · have := hq_add 1 d4 (hdvd_diff d4 (by simp)); simp only [one_mul] at this
            rw [this, hq41]; simp [s0]
        rcases hd5.2 with hr5 | hr5
        · refine good5_of_hasShift7 (by omega) (c := cu) hcune ?_ (shift7_L4_1 s0 q5).1
          intro z hz; rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          rcases Finset.mem_insert.mp hx with hx5 | hxC
          · rw [hx5]; refine ⟨not_dvd7_mul hu7 hd5.1, Or.inr (Or.inl ⟨?_, by simp [q5]⟩)⟩
            unfold r7; rw [rval_mul_coprime prime7 hu7]; change cu * r7 d5 = 2 * cu; rw [hr5]; ring
          · refine ⟨not_dvd7_mul hu7 (hC1 x hxC).1, Or.inl ⟨?_, hC1_in x hxC⟩⟩
            unfold r7; rw [rval_mul_coprime prime7 hu7]; change cu * r7 x = cu
            rw [(hC1 x hxC).2, mul_one]
        · refine good5_of_hasShift7 (by omega) (c := cu) hcune ?_ (shift7_L4_1 s0 q5).2
          intro z hz; rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
          rcases Finset.mem_insert.mp hx with hx5 | hxC
          · rw [hx5]; refine ⟨not_dvd7_mul hu7 hd5.1, Or.inr (Or.inr ⟨?_, by simp [q5]⟩)⟩
            unfold r7; rw [rval_mul_coprime prime7 hu7]; change cu * r7 d5 = 4 * cu; rw [hr5]; ring
          · refine ⟨not_dvd7_mul hu7 (hC1 x hxC).1, Or.inl ⟨?_, hC1_in x hxC⟩⟩
            unfold r7; rw [rval_mul_coprime prime7 hu7]; change cu * r7 x = cu
            rw [(hC1 x hxC).2, mul_one]
      · have hq41 : q7 h (u * (d4 - d1)) = 4 := hq_u d4 4 hv41 hr41_4
        rcases hd5.2 with hr5 | hr5
        · by_cases hbad3 : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (u * d1) - u * d5) ∧
              q7 h (2 * (u * d1) - u * d5) = 3
          · apply good5_scale (u := 2) (by omega)
            have hc2ne : (2 : ZMod 7) * cu ≠ 0 := by
              have : Fact (Nat.Prime 7) := ⟨prime7⟩; exact mul_ne_zero (by decide) hcune
            have hq2_e : q7 h (2 * (2 * (u * d1)) - 2 * (u * d5)) = 6 := by
              have hdiv2 : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (u * d1) - u * d5) := hbad3.1
              have hadd :=
                qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := 2 * (u * d1) - u * d5) hdiv2
              rw [show 2 * (2 * (u * d1)) - 2 * (u * d5) =
                (2 * (u * d1) - u * d5) + (2 * (u * d1) - u * d5) by ring]
              change q7 h ((2 * (u * d1) - u * d5) + (2 * (u * d1) - u * d5)) = 6
              change q7 h _ = q7 h _ + q7 h _ at hadd
              rw [hadd, hbad3.2]; decide
            obtain ⟨lam2, hlam2, het, hfix⟩ :=
              lemma7_avoid (m := h) hm (x := 2 * (u * d1)) (y := 2 * (u * d5))
              (not_dvd7_mul (by omega) (not_dvd7_mul hu7 (hC1 d1 (by rw [hC1_d]; simp)).1))
              ({2, 3} : Finset (ZMod 7)) ⟨6, by decide⟩ (fun _ => Or.inl (by rw [hq2_e]; decide))
            apply good5_scale hlam2
            have hlam2z : (lam2 : ZMod 7) * (2 * cu) ≠ 0 := by
              have : Fact (Nat.Prime 7) := ⟨prime7⟩
              exact mul_ne_zero
                (fun h0 => hlam2 ((ZMod.intCast_zmod_eq_zero_iff_dvd lam2 7).mp h0)) hc2ne
            set s1 := q7 h (lam2 * (2 * (u * d1)))
            set q5 := q7 h (lam2 * (2 * (u * d5)))
            have hsh := shift7_L5_1_0 s1 q5 ⟨fun h => het (by simp [et7, s1, q5, h]),
              fun h => het (by simp [et7, s1, q5, h])⟩
            refine good5_of_hasShift7 (by omega) (c := (lam2 : ZMod 7) * (2 * cu)) hlam2z ?_ hsh
            have hq_2d : ∀ y : ℤ, ((7 ^ h : ℕ) : ℤ) ∣ (u * (y - d1)) →
                q7 h (lam2 * (2 * (u * y))) = s1 + 2 * q7 h (u * (y - d1)) := by
              intro y hdy
              have hd2 : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (u * (y - d1))) := dvd_mul_of_dvd_right hdy 2
              have hq_add2 := hq_add (lam2 * 2) y hdy
              rw [show (lam2 * 2) * (u * y) = lam2 * (2 * (u * y)) by ring,
                show (lam2 * 2) * (u * d1) = lam2 * (2 * (u * d1)) by ring,
                show (lam2 * 2) * (u * (y - d1)) = lam2 * (2 * (u * (y - d1))) by ring] at hq_add2
              rw [hq_add2, hfix _ hd2]
              have h2 := qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := u * (y - d1)) hdy
              rw [show 2 * (u * (y - d1)) = u * (y - d1) + u * (y - d1) by ring]
              change s1 + q7 h (u * (y - d1) + u * (y - d1)) = s1 + 2 * q7 h (u * (y - d1))
              change q7 h _ = q7 h _ + q7 h _ at h2
              rw [h2]; ring
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨w2, hw2, rfl⟩
            rcases Finset.mem_image.mp hw2 with ⟨w1, hw1, rfl⟩
            rcases Finset.mem_image.mp hw1 with ⟨x, hx, rfl⟩
            rcases Finset.mem_insert.mp hx with hx5 | hxC
            · rw [hx5]
              refine ⟨not_dvd7_mul hlam2 (not_dvd7_mul (by omega) (not_dvd7_mul hu7 hd5.1)),
                Or.inr (Or.inl ⟨?_, by simp [q5]⟩)⟩
              rw [show lam2 * (2 * (u * d5)) = (lam2 * 2 * u) * d5 by ring]
              unfold r7
              rw [rval_mul_coprime prime7 (not_dvd7_mul (not_dvd7_mul hlam2 (by omega)) hu7)]
              push_cast; change (lam2 : ZMod 7) * 2 * cu * r7 d5 = 2 * ((lam2 : ZMod 7) * (2 * cu))
              rw [hr5]; ring
            · refine ⟨not_dvd7_mul hlam2 (not_dvd7_mul (by omega) (not_dvd7_mul hu7 (hC1 x hxC).1)),
                Or.inl ⟨?_, ?_⟩⟩
              · rw [show lam2 * (2 * (u * x)) = (lam2 * 2 * u) * x by ring]
                unfold r7
                rw [rval_mul_coprime prime7 (not_dvd7_mul (not_dvd7_mul hlam2 (by omega)) hu7)]
                push_cast; change (lam2 : ZMod 7) * 2 * cu * r7 x = (lam2 : ZMod 7) * (2 * cu)
                rw [(hC1 x hxC).2]; ring
              · rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
                rcases hxC with hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
                · simp [s1]
                · rw [hq_2d d2 (hdvd_diff d2 (by simp)), hq21]; simp
                · rw [hq_2d d3 (hdvd_diff d3 (by simp)), hq31]
                  have : (2 : ZMod 7) * 2 = 4 := by decide
                  rw [this]; simp
                · rw [hq_2d d4 (hdvd_diff d4 (by simp)), hq41]
                  have : (2 : ZMod 7) * 4 = 1 := by decide
                  rw [this]; simp
          · obtain ⟨lam2, hlam2, het, hfix⟩ := lemma7_avoid (m := h) hm (x := u * d1) (y := u * d5)
              (not_dvd7_mul hu7 (hC1 d1 (by rw [hC1_d]; simp)).1)
              ({2, 3} : Finset (ZMod 7)) ⟨6, by decide⟩ (fun htop => by
                have hne3 : q7 h (2 * (u * d1) - u * d5) ≠ 3 := fun h3 => hbad3 ⟨htop, h3⟩
                by_cases h2 : q7 h (2 * (u * d1) - u * d5) = 2
                · right; rw [h2]; decide
                · left; simp [h2, hne3])
            apply good5_scale hlam2
            have hlam2z : (lam2 : ZMod 7) * cu ≠ 0 := by
              have : Fact (Nat.Prime 7) := ⟨prime7⟩
              exact mul_ne_zero
                (fun h0 => hlam2 ((ZMod.intCast_zmod_eq_zero_iff_dvd lam2 7).mp h0)) hcune
            set s1 := q7 h (lam2 * (u * d1))
            set q5 := q7 h (lam2 * (u * d5))
            have hsh := shift7_L5_1_0 s1 q5 ⟨fun h0 => het (by simp [et7, s1, q5, h0]),
              fun h0 => het (by simp [et7, s1, q5, h0])⟩
            refine good5_of_hasShift7 (by omega) (c := (lam2 : ZMod 7) * cu) hlam2z ?_ hsh
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨w1, hw1, rfl⟩
            rcases Finset.mem_image.mp hw1 with ⟨x, hx, rfl⟩
            rcases Finset.mem_insert.mp hx with hx5 | hxC
            · rw [hx5]
              refine ⟨not_dvd7_mul hlam2 (not_dvd7_mul hu7 hd5.1),
                Or.inr (Or.inl ⟨?_, by simp [q5]⟩)⟩
              rw [show lam2 * (u * d5) = (lam2 * u) * d5 by ring]
              unfold r7; rw [rval_mul_coprime prime7 (not_dvd7_mul hlam2 hu7)]
              push_cast; change (lam2 : ZMod 7) * cu * r7 d5 = 2 * ((lam2 : ZMod 7) * cu); rw [hr5]
              ring
            · refine ⟨not_dvd7_mul hlam2 (not_dvd7_mul hu7 (hC1 x hxC).1), Or.inl ⟨?_, ?_⟩⟩
              · rw [show lam2 * (u * x) = (lam2 * u) * x by ring]
                unfold r7; rw [rval_mul_coprime prime7 (not_dvd7_mul hlam2 hu7)]
                push_cast; change (lam2 : ZMod 7) * cu * r7 x = (lam2 : ZMod 7) * cu
                rw [(hC1 x hxC).2, mul_one]
              · rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
                rcases hxC with hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
                · simp [s1]
                · rw [hq_add lam2 d2 (hdvd_diff d2 (by simp)), hfix _ (hdvd_diff d2 (by simp)),
                    hq21]
                  simp [s1]
                · rw [hq_add lam2 d3 (hdvd_diff d3 (by simp)), hfix _ (hdvd_diff d3 (by simp)),
                    hq31]
                  simp [s1]
                · rw [hq_add lam2 d4 (hdvd_diff d4 (by simp)), hfix _ (hdvd_diff d4 (by simp)),
                    hq41]
                  simp [s1]
        · obtain ⟨lam2, hlam2, het, hfix⟩ := lemma7_avoid (m := h) hm (x := u * d5) (y := u * d1)
            (not_dvd7_mul hu7 hd5.1) ({4, 6} : Finset (ZMod 7)) ⟨1, by decide⟩ (fun _ => by
              have hc : ∀ z : ZMod 7, z ∉ ({4, 6} : Finset (ZMod 7)) ∨
                z - 1 ∉ ({4, 6} : Finset (ZMod 7)) := by decide
              exact hc _)
          apply good5_scale hlam2
          have hlam2z : (lam2 : ZMod 7) * cu ≠ 0 := by
            have : Fact (Nat.Prime 7) := ⟨prime7⟩
            exact mul_ne_zero
              (fun h0 => hlam2 ((ZMod.intCast_zmod_eq_zero_iff_dvd lam2 7).mp h0)) hcune
          set s1 := q7 h (lam2 * (u * d1))
          set q5 := q7 h (lam2 * (u * d5))
          have hsh := shift7_L5_0_1 s1 q5 ⟨fun h0 => het (by simp [et7, s1, q5, h0]),
            fun h0 => het (by simp [et7, s1, q5, h0])⟩
          refine good5_of_hasShift7 (by omega) (c := (lam2 : ZMod 7) * cu) hlam2z ?_ hsh
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨w1, hw1, rfl⟩
          rcases Finset.mem_image.mp hw1 with ⟨x, hx, rfl⟩
          rcases Finset.mem_insert.mp hx with hx5 | hxC
          · rw [hx5]
            refine ⟨not_dvd7_mul hlam2 (not_dvd7_mul hu7 hd5.1), Or.inr (Or.inr ⟨?_, by simp [q5]⟩)⟩
            rw [show lam2 * (u * d5) = (lam2 * u) * d5 by ring]
            unfold r7; rw [rval_mul_coprime prime7 (not_dvd7_mul hlam2 hu7)]
            push_cast; change (lam2 : ZMod 7) * cu * r7 d5 = 4 * ((lam2 : ZMod 7) * cu); rw [hr5]
            ring
          · refine ⟨not_dvd7_mul hlam2 (not_dvd7_mul hu7 (hC1 x hxC).1), Or.inl ⟨?_, ?_⟩⟩
            · rw [show lam2 * (u * x) = (lam2 * u) * x by ring]
              unfold r7; rw [rval_mul_coprime prime7 (not_dvd7_mul hlam2 hu7)]
              push_cast; change (lam2 : ZMod 7) * cu * r7 x = (lam2 : ZMod 7) * cu
              rw [(hC1 x hxC).2, mul_one]
            · rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
              rcases hxC with hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
              · simp [s1]
              · rw [hq_add lam2 d2 (hdvd_diff d2 (by simp)), hfix _ (hdvd_diff d2 (by simp)), hq21]
                simp [s1]
              · rw [hq_add lam2 d3 (hdvd_diff d3 (by simp)), hfix _ (hdvd_diff d3 (by simp)), hq31]
                simp [s1]
              · rw [hq_add lam2 d4 (hdvd_diff d4 (by simp)), hfix _ (hdvd_diff d4 (by simp)), hq41]
                simp [s1]


lemma zmod7_cast_ne_zero {u : ℤ} (hu : ¬ (7 : ℤ) ∣ u) : (u : ZMod 7) ≠ 0 :=
  fun h0 => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp h0)

lemma good5_mul_shift {m : ℕ} (hm : 1 ≤ m) {lam : ℤ} (hlam : ¬ (7 : ℤ) ∣ lam)
    {A : Finset ℤ} {B1 B2 B4 : Finset (ZMod 7)}
    (hA : ∀ x ∈ A, ¬ (7 : ℤ) ∣ x ∧
      ((r7 x = 1 ∧ q7 m (lam * x) ∈ B1) ∨
       (r7 x = 2 ∧ q7 m (lam * x) ∈ B2) ∨
       (r7 x = 4 ∧ q7 m (lam * x) ∈ B4)))
    (hs : hasShift7 B1 B2 B4) : Good5 m A := by
  apply good5_scale hlam
  refine good5_of_hasShift7 hm (c := (lam : ZMod 7)) (zmod7_cast_ne_zero hlam) ?_ hs
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  obtain ⟨hx7, hrc⟩ := hA x hx
  refine ⟨not_dvd7_mul hlam hx7, ?_⟩
  have hrm : r7 (lam * x) = (lam : ZMod 7) * r7 x := by
    unfold r7; exact rval_mul_coprime prime7 hlam
  rcases hrc with ⟨hr, hq⟩ | ⟨hr, hq⟩ | ⟨hr, hq⟩
  · exact Or.inl ⟨by rw [hrm, hr, mul_one], hq⟩
  · exact Or.inr (Or.inl ⟨by rw [hrm, hr]; ring, hq⟩)
  · exact Or.inr (Or.inr ⟨by rw [hrm, hr]; ring, hq⟩)

lemma sec6_case3 {m : ℕ} (hm : 2 ≤ m) {C1 : Finset ℤ} {d4 d5 : ℤ}
    (hcard : C1.card = 3)
    (hC1 : ∀ x ∈ C1, ¬ (7 : ℤ) ∣ x ∧ r7 x = 1)
    (hd4 : ¬ (7 : ℤ) ∣ d4 ∧ r7 d4 = 2)
    (hd5 : ¬ (7 : ℤ) ∣ d5 ∧ r7 d5 = 4)
    (hnd : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (x - y)) :
    Good5 m (insert d4 (insert d5 C1)) := by
  have hlen : C1.toList.length = 3 := by simp [Finset.length_toList, hcard]
  have hndL : C1.toList.Nodup := Finset.nodup_toList C1
  rcases hL : C1.toList with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  swap
  · rw [hL] at hlen; simp at hlen
  have hC1eq : C1 = {a1, a2, a3} := by ext z; rw [← Finset.mem_toList, hL]; simp
  rw [hL] at hndL
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndL
  obtain ⟨⟨h12', h13'⟩, h23', _⟩ := hndL
  have h12 : a1 ≠ a2 := h12'
  have h13 : a1 ≠ a3 := h13'
  have h23 : a2 ≠ a3 := h23'
  set e45 : ℤ := 2 * d4 - d5
  let s : ZMod 7 := if e45 = 0 then 1 else r7 e45
  have hsne : s ≠ 0 := by
    dsimp [s]; split_ifs with he
    · decide
    · exact rval_ne_zero prime7 he
  have hle_m : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → v7 (x - y) ≤ m :=
    fun x hx y hy hne => v7_le_m_of_not_dvd (hnd x hx y hy hne)
  obtain ⟨d1, d2, d3, hdset, hd12, hd13, hd23, hdcase⟩ :=
    lemma11_label (m := m) s hsne h12 h13 h23
      (hle_m a1 (by rw [hC1eq]; simp) a2 (by rw [hC1eq]; simp) h12)
      (hle_m a1 (by rw [hC1eq]; simp) a3 (by rw [hC1eq]; simp) h13)
      (hle_m a2 (by rw [hC1eq]; simp) a3 (by rw [hC1eq]; simp) h23)
  have hC1_d : C1 = {d1, d2, d3} := by rw [hC1eq, hdset]
  have hd1C : d1 ∈ C1 := by rw [hC1_d]; simp
  have hd3C : d3 ∈ C1 := by rw [hC1_d]; simp
  have finish_arc2 : ∀ (lam : ℤ), ¬ (7 : ℤ) ∣ lam →
      (∃ s0 : ZMod 7, ∀ x ∈ C1, q7 m (lam * x) ∈ ({s0, s0 + 1} : Finset (ZMod 7))) →
      Good5 m (insert d4 (insert d5 C1)) := by
    intro lam hlam ⟨s0, hs0⟩
    refine good5_mul_shift (by omega) hlam ?_
      (shift7_L2_22 s0 (q7 m (lam * d4)) (q7 m (lam * d5))).2
    intro x hx
    rcases Finset.mem_insert.mp hx with hx4 | hx'
    · rw [hx4]; exact ⟨hd4.1, Or.inr (Or.inl ⟨hd4.2, by simp⟩)⟩
    · rcases Finset.mem_insert.mp hx' with hx5 | hxC
      · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inr ⟨hd5.2, by simp⟩)⟩
      · exact ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, hs0 x hxC⟩⟩
  have finish_arc3 : ∀ (lam : ℤ), ¬ (7 : ℤ) ∣ lam →
      (∃ s0 : ZMod 7, ∀ x ∈ C1, q7 m (lam * x) ∈ ({s0, s0 + 1, s0 + 2} : Finset (ZMod 7))) →
      (et7 m (lam * d4) (lam * d5) ≠ 2 ∧ et7 m (lam * d4) (lam * d5) ≠ 4) →
      Good5 m (insert d4 (insert d5 C1)) := by
    intro lam hlam ⟨s0, hs0⟩ het
    refine good5_mul_shift (by omega) hlam ?_
      (shift7_L3_1_1 s0 (q7 m (lam * d4)) (q7 m (lam * d5)) het)
    intro x hx
    rcases Finset.mem_insert.mp hx with hx4 | hx'
    · rw [hx4]; exact ⟨hd4.1, Or.inr (Or.inl ⟨hd4.2, by simp⟩)⟩
    · rcases Finset.mem_insert.mp hx' with hx5 | hxC
      · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inr ⟨hd5.2, by simp⟩)⟩
      · exact ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, hs0 x hxC⟩⟩
  have et_good_of_q45 : ∀ (lam : ℤ),
      (q7 m (lam * e45) = 0 ∨ q7 m (lam * e45) = 6) →
      et7 m (lam * d4) (lam * d5) ≠ 2 ∧ et7 m (lam * d4) (lam * d5) ≠ 4 := by
    intro lam hq
    have hsub := et7_sub_q7 m (lam * d4) (lam * d5)
    rw [show 2 * (lam * d4) - lam * d5 = lam * e45 by dsimp [e45]; ring] at hsub
    rcases hq with h0 | h6 <;> rcases hsub with h | h | h <;> rw [h]
    · rw [h0]; decide
    · rw [h0]; decide
    · rw [h0]; decide
    · rw [h6]; decide
    · rw [h6]; decide
    · rw [h6]; decide
  rcases hdcase with hlt | ⟨h, hhm, hv13, hv23, hv12, hrel⟩
  · obtain ⟨lam, hlam, hc⟩ := lemma9_diff_val (m := m) (b1 := d1) (b2 := d2) (b3 := d3)
      (sub_ne_zero.mpr hd13) (sub_ne_zero.mpr hd23) (hle_m d1 hd1C d3 hd3C hd13) hlt
    obtain ⟨s0, hs0⟩ := arc2_of_inClosedM hc
    refine finish_arc2 lam hlam ⟨s0, fun x hx => ?_⟩
    rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx0 | hx0 | hx0 <;> rw [hx0] <;> exact hs0 _ (by simp)
  · by_cases hlt_m : h < m
    · rcases hrel with hr2 | ⟨hr3, hr_s⟩
      · obtain ⟨lam, hlam, hc⟩ := lemma9_r2 (m := m) (b1 := d2) (b2 := d1) (b3 := d3)
          (sub_ne_zero.mpr hd23) (by omega) (by omega) hr2
        obtain ⟨s0, hs0⟩ := arc2_of_inClosedM hc
        refine finish_arc2 lam hlam ⟨s0, fun x hx => ?_⟩
        rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx0 | hx0 | hx0 <;> rw [hx0] <;> exact hs0 _ (by simp)
      · by_cases hN45 : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ e45
        · obtain ⟨k, _, s0, h2, h1, h3⟩ := lemma9_r3 (m := m) (b1 := d2) (b2 := d1) (b3 := d3)
            (sub_ne_zero.mpr hd13) (by omega) (by omega) hr3
          set lam : ℤ := 1 + k * ((7 ^ (m - v7 (d2 - d3)) : ℕ) : ℤ)
          have hlam : ¬ (7 : ℤ) ∣ lam := not_dvd7_lambda (by omega) k
          have hq45 : q7 m (lam * e45) = 0 := by
            unfold q7 qval qnat
            rw [Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right hN45 lam)]; simp
          refine finish_arc3 lam hlam ⟨s0, fun x hx => ?_⟩ (et_good_of_q45 lam (Or.inl hq45))
          rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
          · exact h1
          · exact h2
          · exact h3
        · have he45_0 : e45 ≠ 0 := fun h0 => hN45 (h0 ▸ dvd_zero _)
          have hv45_le : v7 e45 ≤ m := v7_le_m_of_not_dvd hN45
          by_cases hgt : h < v7 e45
          · obtain ⟨lam1, hlam1, hq45_1, _⟩ :=
              set_q7_le_m (m := m) he45_0 hv45_le (t := 6) (fun _ => by decide)
            have hv13' : v7 (lam1 * d1 - lam1 * d3) = h := by
              rw [show lam1 * d1 - lam1 * d3 = lam1 * (d1 - d3) by ring]; unfold v7
              rw [pval_mul_coprime prime7 hlam1]; exact hv13
            have hv23' : v7 (lam1 * d2 - lam1 * d3) = h := by
              rw [show lam1 * d2 - lam1 * d3 = lam1 * (d2 - d3) by ring]; unfold v7
              rw [pval_mul_coprime prime7 hlam1]; exact hv23
            have hr3' : r7 (lam1 * d1 - lam1 * d3) = 3 * r7 (lam1 * d2 - lam1 * d3) := by
              rw [show lam1 * d1 - lam1 * d3 = lam1 * (d1 - d3) by ring,
                show lam1 * d2 - lam1 * d3 = lam1 * (d2 - d3) by ring]
              unfold r7; rw [rval_mul_coprime prime7 hlam1, rval_mul_coprime prime7 hlam1]
              change (lam1 : ZMod 7) * r7 (d1 - d3) = 3 * ((lam1 : ZMod 7) * r7 (d2 - d3)); rw [hr3]
              ring
            obtain ⟨k2, _, s0, h2, h1, h3⟩ :=
              lemma9_r3 (m := m) (b1 := lam1 * d2) (b2 := lam1 * d1) (b3 := lam1 * d3)
              (by
                rw [show lam1 * d1 - lam1 * d3 = lam1 * (d1 - d3) by ring]
                exact mul_ne_zero (ne_zero_of_not_dvd7 hlam1) (sub_ne_zero.mpr hd13))
              (by omega) (by omega) hr3'
            set lam2 : ℤ := 1 + k2 * ((7 ^ (m - v7 (lam1 * d2 - lam1 * d3)) : ℕ) : ℤ)
            have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda (by omega) k2
            have hd45 : ((7 ^ (v7 (lam1 * d2 - lam1 * d3) + 1) : ℕ) : ℤ) ∣ (lam1 * e45) := by
              have hv45' : v7 (lam1 * e45) = v7 e45 := by
                unfold v7; exact pval_mul_coprime prime7 hlam1
              exact (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) he45_0)).mp
                (by change v7 (lam1 * d2 - lam1 * d3) + 1 ≤ v7 (lam1 * e45); omega)
            have hq45_2 : q7 m ((lam2 * lam1) * e45) = 6 := by
              rw [mul_assoc]; exact (qval_mul_lambda_gt (by omega) k2 hd45).trans hq45_1
            refine finish_arc3 (lam2 * lam1) (not_dvd7_mul hlam2 hlam1) ⟨s0, fun x hx => ?_⟩
              (et_good_of_q45 _ (Or.inr hq45_2))
            rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx0 | hx0 | hx0 <;> rw [hx0, mul_assoc]
            · exact h1
            · exact h2
            · exact h3
          · by_cases hlt45 : v7 e45 < h
            · obtain ⟨k1, _, h23_1, h13_1, h21_1, _⟩ :=
                lemma9_r3_diffs (m := m) (b1 := d2) (b2 := d1) (b3 := d3)
                (sub_ne_zero.mpr hd13) (by omega) (by omega) hr3
              set lam1 : ℤ := 1 + k1 * ((7 ^ (m - v7 (d2 - d3)) : ℕ) : ℤ)
              have hlam1 : ¬ (7 : ℤ) ∣ lam1 := not_dvd7_lambda (by omega) k1
              have hv45_1 : v7 (lam1 * e45) = v7 e45 := by
                unfold v7; exact pval_mul_coprime prime7 hlam1
              obtain ⟨k2, hk2⟩ := set_q7_target (m := m) (j := v7 e45) (by omega)
                (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) he45_0) hv45_1 6
              set lam2 : ℤ := 1 + k2 * ((7 ^ (m - v7 e45) : ℕ) : ℤ)
              have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda (by omega) k2
              have hfix : ∀ z : ℤ, z ≠ 0 → v7 z = h → q7 m (lam2 * (lam1 * z)) = q7 m (lam1 * z) :=
                by
                intro z hz0 hvz
                have hvz' : v7 (lam1 * z) = h := by
                  unfold v7; rw [pval_mul_coprime prime7 hlam1]; exact hvz
                have hd : ((7 ^ (v7 e45 + 1) : ℕ) : ℤ) ∣ (lam1 * z) :=
                  (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) hz0)).mp
                    (by change v7 e45 + 1 ≤ v7 (lam1 * z); omega)
                exact qval_mul_lambda_gt (by omega) k2 hd
              have hv21 : v7 (d2 - d1) = h := by
                rw [show d2 - d1 = -(d1 - d2) by ring]; unfold v7; rw [pval_neg 7]; exact hv12
              obtain ⟨s1, hs2, hs1, hs3⟩ := arc3_of_triple_diffs_0156 (m := m)
                (b1 := (lam2 * lam1) * d2) (b2 := (lam2 * lam1) * d1) (b3 := (lam2 * lam1) * d3)
                (by rw [show (lam2 * lam1) * d2 - (lam2 * lam1) * d3 =
                  lam2 * (lam1 * (d2 - d3)) by ring,
                    hfix (d2 - d3) (sub_ne_zero.mpr hd23) hv23]; exact h23_1)
                (by rw [show (lam2 * lam1) * d1 - (lam2 * lam1) * d3 =
                  lam2 * (lam1 * (d1 - d3)) by ring,
                    hfix (d1 - d3) (sub_ne_zero.mpr hd13) hv13]; exact h13_1)
                (by rw [show (lam2 * lam1) * d2 - (lam2 * lam1) * d1 =
                  lam2 * (lam1 * (d2 - d1)) by ring,
                    hfix (d2 - d1) (sub_ne_zero.mpr hd12.symm) hv21]; exact h21_1)
              refine finish_arc3 (lam2 * lam1) (not_dvd7_mul hlam2 hlam1) ⟨s1, fun x hx => ?_⟩
                (et_good_of_q45 (lam2 * lam1) (Or.inr (by rw [mul_assoc]; exact hk2)))
              rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
              · exact hs1
              · exact hs2
              · exact hs3
            · have hv45_eq : v7 e45 = h := by omega
              have hrs_e45 : r7 (d1 - d3) = r7 e45 ∨ r7 (d1 - d3) = -r7 e45 := by
                dsimp [s] at hr_s; simp [he45_0] at hr_s; exact hr_s
              set e45s : ℤ := if r7 (d1 - d3) = r7 e45 then e45 else -e45
              have hv45s : v7 e45s = h := by
                dsimp [e45s]; split_ifs
                · exact hv45_eq
                · unfold v7; rw [pval_neg 7]; exact hv45_eq
              have hr45s : r7 e45s = r7 (d1 - d3) := by
                dsimp [e45s]; split_ifs with heq
                · exact heq.symm
                · have hneg : r7 (d1 - d3) = -r7 e45 := hrs_e45.resolve_left heq
                  unfold r7; rw [rval_neg]; change -r7 e45 = r7 (d1 - d3); exact hneg.symm
              set f : ℤ := (d1 - d3) - e45s
              have hstep1 : ∃ lam1 : ℤ, ¬ (7 : ℤ) ∣ lam1 ∧
                  (q7 m (lam1 * (d1 - d3)) - q7 m (lam1 * e45s) = 0 ∨
                   q7 m (lam1 * (d1 - d3)) - q7 m (lam1 * e45s) = 1) := by
                by_cases hNf : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ f
                · refine ⟨1, by omega, Or.inl ?_⟩
                  simp only [one_mul]
                  have hneg : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ e45s - (d1 - d3) := by
                    rw [show e45s - (d1 - d3) = -f by dsimp [f]; ring]; exact hNf.neg_right
                  have hmod : (d1 - d3) % ((7 ^ (m + 1) : ℕ) : ℤ) =
                    e45s % ((7 ^ (m + 1) : ℕ) : ℤ) :=
                    Int.ModEq.eq (Int.modEq_iff_dvd.mpr hneg)
                  unfold q7; rw [qval_eq_of_mod_eq hmod, sub_self]
                · have hf0 : f ≠ 0 := fun h0 => hNf (h0 ▸ dvd_zero _)
                  have hvf_le : v7 f ≤ m := v7_le_m_of_not_dvd hNf
                  by_cases hvf_m : v7 f = m
                  · obtain ⟨u, hu7, hqf⟩ := set_q7_top hf0 hvf_m (t := 1) (by decide)
                    refine ⟨u, hu7, Or.inr ?_⟩
                    have hd : ((7 ^ m : ℕ) : ℤ) ∣ (u * f) := by
                      have h1 := pval_dvd (p := 7) (u * f)
                      have hv' : v7 (u * f) = m := by
                        unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hvf_m
                      change ((7 ^ v7 (u * f) : ℕ) : ℤ) ∣ (u * f) at h1; rwa [hv'] at h1
                    have hadd := qval_add_of_dvd (p := 7) (m := m) (by norm_num) (x := u * e45s) hd
                    rw [show u * e45s + u * f = u * (d1 - d3) by dsimp [f]; ring] at hadd
                    change q7 m (u * (d1 - d3)) = q7 m (u * e45s) + q7 m (u * f) at hadd
                    rw [hadd, hqf]; ring
                  · obtain ⟨k, hk⟩ := set_q7_target (m := m) (j := v7 f) (by omega) hf0 rfl 0
                    set lam1 : ℤ := 1 + k * ((7 ^ (m - v7 f) : ℕ) : ℤ)
                    refine ⟨lam1, not_dvd7_lambda (by omega) k, ?_⟩
                    have hadd :=
                      qval_add_carry (p := 7) (m := m) (by norm_num) (lam1 * e45s) (lam1 * f)
                    rw [show lam1 * e45s + lam1 * f = lam1 * (d1 - d3) by dsimp [f]; ring] at hadd
                    change q7 m (lam1 * (d1 - d3)) = q7 m (lam1 * e45s) + q7 m (lam1 * f) ∨
                      q7 m (lam1 * (d1 - d3)) = q7 m (lam1 * e45s) + q7 m (lam1 * f) + 1 at hadd
                    rw [hk] at hadd
                    rcases hadd with h0 | h1
                    · left; rw [h0]; ring
                    · right; rw [h1]; ring
              obtain ⟨lam1, hlam1, het01⟩ := hstep1
              set e13' := lam1 * (d1 - d3)
              set e23' := lam1 * (d2 - d3)
              set e12' := lam1 * (d1 - d2)
              set e45s' := lam1 * e45s
              have hv_eqs : v7 e13' = h ∧ v7 e23' = h ∧ v7 e12' = h ∧ v7 e45s' = h := by
                refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold v7; rwa [pval_mul_coprime prime7 hlam1])
              have hr_eqs : r7 e13' = 3 * r7 e23' ∧ r7 e45s' = r7 e13' ∧
                r7 e12' = r7 e13' - r7 e23' := by
                have hrm : ∀ z : ℤ, r7 (lam1 * z) = (lam1 : ZMod 7) * r7 z := fun z => by
                  unfold r7; exact rval_mul_coprime prime7 hlam1
                have hr12_0 : r7 (d1 - d2) = r7 (d1 - d3) - r7 (d2 - d3) := by
                  have hne_r : r7 (d1 - d3) ≠ r7 (d2 - d3) := by
                    rw [hr3]; intro heq
                    have hr20 : r7 (d2 - d3) ≠ 0 := rval_ne_zero prime7 (sub_ne_zero.mpr hd23)
                    have h20 : (2 : ZMod 7) * r7 (d2 - d3) = 0 := by linear_combination heq
                    have : Fact (Nat.Prime 7) := ⟨prime7⟩
                    exact (mul_ne_zero zmod7_two_ne_zero hr20) h20
                  have := (r7_sub_of_eq_val (x := d1 - d3) (y := d2 - d3) (by omega) hne_r).2
                  simpa [show (d1 - d3) - (d2 - d3) = d1 - d2 by ring] using this
                refine ⟨by rw [hrm, hrm, hr3]; ring, by rw [hrm, hrm, hr45s],
                  by rw [hrm, hrm, hrm, hr12_0]; ring⟩
              set et : ZMod 7 := q7 m e13' - q7 m e45s'
              set ut : ZMod 7 := 3 * q7 m e13' + 5 * q7 m e23'
              set c12 : ZMod 7 := q7 m e13' - q7 m e23' - q7 m e12'
              have hc12 : c12 = 0 ∨ c12 = 1 := by
                have hs := q7_sub_carry m e13' e23'
                rw [show e13' - e23' = e12' by dsimp [e13', e23', e12']; ring] at hs
                rcases hs with h0 | h1
                · left; dsimp [c12]; rw [h0]; ring
                · right; dsimp [c12]; rw [h1]; ring
              have htab := sec63_table_choice_aux
              simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.any_eq_true,
                Bool.and_eq_true, beq_iff_eq] at htab
              have hts := htab et (mem_allZMod7 et) ut (mem_allZMod7 ut) c12 (mem_allZMod7 c12)
              have hq45_ex : ∃ q45 : ZMod 7,
                  let q13 := q45 + et
                  let q23 := 3 * (ut - 3 * q13)
                  let q12 := q13 - q23 - c12
                  ((q13 = 0 ∨ q13 = 6) ∧ (q23 = 0 ∨ q23 = 6) ∧ (q12 = 0 ∨ q12 = 6)) ∨
                  ((q45 = 0 ∨ q45 = 6) ∧ (q13 = 0 ∨ q13 = 1 ∨ q13 = 5 ∨ q13 = 6) ∧
                    (q23 = 0 ∨ q23 = 1 ∨ q23 = 5 ∨ q23 = 6) ∧
                      (q12 = 0 ∨ q12 = 1 ∨ q12 = 5 ∨ q12 = 6)) ∨
                  (q45 = 3 ∧ q13 = 3 ∧ q23 = 3 ∧ (q12 = 0 ∨ q12 = 6)) := by
                rcases hts with (hbad | hbad) | ⟨q45, _, hok⟩
                · exfalso; rcases het01 with h0 | h1
                  · exact hbad.1 h0
                  · exact hbad.2 h1
                · exfalso; rcases hc12 with h0 | h1
                  · exact hbad.1 h0
                  · exact hbad.2 h1
                · refine ⟨q45, ?_⟩
                  rcases hok with (h1 | h2) | h3
                  · exact Or.inl ⟨h1.1.1, h1.1.2, h1.2⟩
                  · exact Or.inr (Or.inl ⟨h2.1.1.1,
                      by rcases h2.1.1.2 with ((h|h)|h)|h <;> simp [h],
                      by rcases h2.1.2 with ((h|h)|h)|h <;> simp [h],
                      by rcases h2.2 with ((h|h)|h)|h <;> simp [h]⟩)
                  · exact Or.inr (Or.inr ⟨h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩)
              obtain ⟨q45, hq45_spec⟩ := hq45_ex
              have he45s'_ne : e45s' ≠ 0 := by
                dsimp [e45s', e45s]; apply mul_ne_zero (ne_zero_of_not_dvd7 hlam1)
                split_ifs
                · exact he45_0
                · exact neg_ne_zero.mpr he45_0
              obtain ⟨k2, hk2⟩ := set_q7_target (m := m) (j := h) hlt_m he45s'_ne hv_eqs.2.2.2 q45
              set lam2 : ℤ := 1 + k2 * ((7 ^ (m - h) : ℕ) : ℤ)
              have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda hlt_m k2
              set lam : ℤ := lam2 * lam1
              have hlam : ¬ (7 : ℤ) ∣ lam := not_dvd7_mul hlam2 hlam1
              have hstep_q : ∀ z : ℤ, v7 z = h → q7 m (lam2 * z) = q7 m z + (k2 : ZMod 7) * r7 z :=
                fun z hvz =>
                  qval_mul_lambda_eq (p := 7) (m := m) (j := h) (by norm_num) hlt_m k2 hvz
              have hq13_eq : q7 m (lam2 * e13') = q45 + et := by
                have hq45' : q7 m e45s' + (k2 : ZMod 7) * r7 e45s' = q45 := by
                  rw [← hstep_q e45s' hv_eqs.2.2.2]; exact hk2
                rw [hstep_q e13' hv_eqs.1, ← hr_eqs.2.1]; dsimp [et]; linear_combination hq45'
              have hq23_eq : q7 m (lam2 * e23') = 3 * (ut - 3 * (q45 + et)) := by
                have hinv : 3 * q7 m (lam2 * e13') + 5 * q7 m (lam2 * e23') = ut := by
                  rw [hstep_q e13' hv_eqs.1, hstep_q e23' hv_eqs.2.1, hr_eqs.1]
                  dsimp [ut]; linear_combination 2 * (k2 : ZMod 7) * r7 e23' * zmod7_seven
                rw [hq13_eq] at hinv
                linear_combination 3 * hinv - 2 * q7 m (lam2 * e23') * zmod7_seven
              have hq12_eq : q7 m (lam2 * e12') = (q45 + et) - 3 * (ut - 3 * (q45 + et)) - c12 := by
                have hinv : q7 m (lam2 * e13') - q7 m (lam2 * e23') - q7 m (lam2 * e12') = c12 := by
                  rw [hstep_q e13' hv_eqs.1, hstep_q e23' hv_eqs.2.1, hstep_q e12' hv_eqs.2.2.1,
                    hr_eqs.2.2]
                  dsimp [c12]; ring
                rw [hq13_eq, hq23_eq] at hinv; linear_combination -hinv
              have hq45_real : (q45 = 0 ∨ q45 = 6) →
                (q7 m (lam * e45) = 0 ∨ q7 m (lam * e45) = 6) := by
                intro h06
                have hnd_e : ¬ ((7 ^ m : ℕ) : ℤ) ∣ (lam * e45) := by
                  intro hd
                  have hle :=
                    (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam) he45_0)).mpr hd
                  have hv' : v7 (lam * e45) = h := by
                    unfold v7; rw [pval_mul_coprime prime7 hlam]; exact hv45_eq
                  change m ≤ v7 (lam * e45) at hle; omega
                have heq : q7 m (lam2 * e45s') = q45 := hk2
                dsimp [e45s', e45s] at heq
                split_ifs at heq
                · rw [show lam * e45 = lam2 * (lam1 * e45) by dsimp [lam]; ring, heq]; exact h06
                · rw [show lam2 * (lam1 * -e45) = -(lam * e45) by dsimp [lam]; ring,
                    q7_neg_of_not_dvd m hnd_e] at heq
                  rcases h06 with h0 | h6
                  · right; rw [h0] at heq; linear_combination -heq - zmod7_seven
                  · left; rw [h6] at heq; linear_combination -heq - zmod7_seven
              rcases hq45_spec with ⟨ha, hb, hc⟩ | ⟨h45, ha, hb, hc⟩ | ⟨h45, ha, hb, hc⟩
              · obtain ⟨s0, h1, h2, h3⟩ :=
                  arc2_of_triple_diffs_06 (m := m) (b1 := lam * d1) (b2 := lam * d2)
                    (b3 := lam * d3)
                  (by rw [show lam * d1 - lam * d3 = lam2 * e13' by dsimp [lam, e13']; ring,
                    hq13_eq]; exact ha)
                  (by rw [show lam * d2 - lam * d3 = lam2 * e23' by dsimp [lam, e23']; ring,
                    hq23_eq]; exact hb)
                  (by rw [show lam * d1 - lam * d2 = lam2 * e12' by dsimp [lam, e12']; ring,
                    hq12_eq]; exact hc)
                refine finish_arc2 lam hlam ⟨s0, fun x hx => ?_⟩
                rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
                · exact h1
                · exact h2
                · exact h3
              · obtain ⟨s0, h1, h2, h3⟩ :=
                  arc3_of_triple_diffs_0156 (m := m) (b1 := lam * d1) (b2 := lam * d2)
                    (b3 := lam * d3)
                  (by rw [show lam * d1 - lam * d3 = lam2 * e13' by dsimp [lam, e13']; ring,
                    hq13_eq]
                      rcases ha with h0 | h0 | h0 | h0 <;> simp [h0])
                  (by rw [show lam * d2 - lam * d3 = lam2 * e23' by dsimp [lam, e23']; ring,
                    hq23_eq]
                      rcases hb with h0 | h0 | h0 | h0 <;> simp [h0])
                  (by rw [show lam * d1 - lam * d2 = lam2 * e12' by dsimp [lam, e12']; ring,
                    hq12_eq]
                      rcases hc with h0 | h0 | h0 | h0 <;> simp [h0])
                refine finish_arc3 lam hlam ⟨s0, fun x hx => ?_⟩
                  (et_good_of_q45 lam (hq45_real h45))
                rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
                · exact h1
                · exact h2
                · exact h3
              · have hq45_3 : q7 m (lam * e45) = 3 := by
                  have hnd_e : ¬ ((7 ^ m : ℕ) : ℤ) ∣ (lam * e45) := by
                    intro hd
                    have hle :=
                      (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam) he45_0)).mpr hd
                    have hv' : v7 (lam * e45) = h := by
                      unfold v7; rw [pval_mul_coprime prime7 hlam]; exact hv45_eq
                    change m ≤ v7 (lam * e45) at hle; omega
                  have heq : q7 m (lam2 * e45s') = 3 := h45 ▸ hk2
                  dsimp [e45s', e45s] at heq
                  split_ifs at heq
                  · rw [show lam * e45 = lam2 * (lam1 * e45) by dsimp [lam]; ring]; exact heq
                  · rw [show lam2 * (lam1 * -e45) = -(lam * e45) by dsimp [lam]; ring,
                      q7_neg_of_not_dvd m hnd_e] at heq
                    linear_combination -heq - zmod7_seven
                have h2e45 : q7 m ((2 * lam) * e45) = 0 ∨ q7 m ((2 * lam) * e45) = 6 := by
                  rw [mul_assoc]
                  rcases q7_mul2_cases (m := m) (lam * e45) with h0 | h0 <;> rw [h0, hq45_3]
                  · right; decide
                  · left; decide
                have h2d : ∀ z : ℤ, (q7 m z = 3 ∨ q7 m z = 0 ∨ q7 m z = 6) →
                    q7 m (2 * z) ∈ ({0, 1, 5, 6} : Finset (ZMod 7)) := by
                  intro z hz
                  rcases hz with h0 | h0 | h0 <;> rcases q7_mul2_cases (m := m) z with h2 | h2 <;>
                    rw [h2, h0] <;> decide
                obtain ⟨s0, h1, h2, h3⟩ := arc3_of_triple_diffs_0156 (m := m)
                  (b1 := (2 * lam) * d1) (b2 := (2 * lam) * d2) (b3 := (2 * lam) * d3)
                  (by rw [show (2 * lam) * d1 - (2 * lam) * d3 =
                    2 * (lam2 * e13') by dsimp [lam, e13']; ring]
                      exact h2d _ (Or.inl (hq13_eq.trans ha)))
                  (by rw [show (2 * lam) * d2 - (2 * lam) * d3 =
                    2 * (lam2 * e23') by dsimp [lam, e23']; ring]
                      exact h2d _ (Or.inl (hq23_eq.trans hb)))
                  (by rw [show (2 * lam) * d1 - (2 * lam) * d2 =
                    2 * (lam2 * e12') by dsimp [lam, e12']; ring]
                      exact h2d _ (Or.inr (by rw [hq12_eq]; exact hc)))
                refine finish_arc3 (2 * lam) (not_dvd7_mul (by omega) hlam) ⟨s0, fun x hx => ?_⟩
                  (et_good_of_q45 (2 * lam) h2e45)
                rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
                · exact h1
                · exact h2
                · exact h3
    · have hheq : h = m := by omega
      subst hheq
      obtain ⟨u, hu7, hq23⟩ := set_q7_top (m := h) (sub_ne_zero.mpr hd23) hv23 (t := 1) (by decide)
      have hdvd23 : ((7 ^ h : ℕ) : ℤ) ∣ (u * (d2 - d3)) := by
        have h1 := pval_dvd (p := 7) (d2 - d3); change ((7 ^ v7 (d2 - d3) : ℕ) : ℤ) ∣ _ at h1
        rw [hv23] at h1; exact dvd_mul_of_dvd_right h1 u
      have hdvd13 : ((7 ^ h : ℕ) : ℤ) ∣ (u * (d1 - d3)) := by
        have h1 := pval_dvd (p := 7) (d1 - d3); change ((7 ^ v7 (d1 - d3) : ℕ) : ℤ) ∣ _ at h1
        rw [hv13] at h1; exact dvd_mul_of_dvd_right h1 u
      have hq_u : ∀ c : ZMod 7, r7 (d1 - d3) = c * r7 (d2 - d3) → q7 h (u * (d1 - d3)) = c := by
        intro c hrc
        have hv1 : v7 (u * (d1 - d3)) = h := by
          unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hv13
        have hv2 : v7 (u * (d2 - d3)) = h := by
          unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hv23
        have hq1 : q7 h (u * (d1 - d3)) = (u : ZMod 7) * r7 (d1 - d3) := by
          unfold q7; rw [qval_eq_rval_top (by norm_num) hv1, rval_mul_coprime prime7 hu7]; rfl
        have hq2 : q7 h (u * (d2 - d3)) = (u : ZMod 7) * r7 (d2 - d3) := by
          unfold q7; rw [qval_eq_rval_top (by norm_num) hv2, rval_mul_coprime prime7 hu7]; rfl
        rw [hq1, hrc, ← mul_assoc, mul_comm (u : ZMod 7) c, mul_assoc, ← hq2, hq23, mul_one]
      have hq_step : ∀ (lam : ℤ) (y : ℤ), ((7 ^ h : ℕ) : ℤ) ∣ (u * (y - d3)) →
          q7 h ((lam * u) * y) = q7 h ((lam * u) * d3) + q7 h (lam * (u * (y - d3))) := by
        intro lam y hdy
        have hd' : ((7 ^ h : ℕ) : ℤ) ∣ (lam * (u * (y - d3))) := dvd_mul_of_dvd_right hdy lam
        have ha := qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := (lam * u) * d3) hd'
        rw [show (lam * u) * d3 + lam * (u * (y - d3)) = (lam * u) * y by ring] at ha
        exact ha
      rcases hrel with hr2 | ⟨hr3, _⟩
      · have hq13 : q7 h (u * (d1 - d3)) = 2 := hq_u 2 hr2
        obtain ⟨lam2, hlam2, het, hfix⟩ := lemma7_avoid (m := h) hm (x := u * d4) (y := u * d5)
          (not_dvd7_mul hu7 hd4.1) ({2, 4} : Finset (ZMod 7)) ⟨0, by decide⟩ (fun _ => by
            have hc : ∀ z : ZMod 7, z ∉ ({2, 4} : Finset (ZMod 7)) ∨
              z - 1 ∉ ({2, 4} : Finset (ZMod 7)) := by decide
            exact hc _)
        set s0 := q7 h ((lam2 * u) * d3)
        refine finish_arc3 (lam2 * u) (not_dvd7_mul hlam2 hu7) ⟨s0, fun x hx => ?_⟩
          ⟨fun h0 => het (by rw [mul_assoc, mul_assoc] at h0; simp [h0]),
           fun h0 => het (by rw [mul_assoc, mul_assoc] at h0; simp [h0])⟩
        rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
        · rw [hq_step lam2 d1 hdvd13, hfix _ hdvd13, hq13]; simp [s0]
        · rw [hq_step lam2 d2 hdvd23, hfix _ hdvd23, hq23]; simp [s0]
        · simp [s0]
      · have hq13 : q7 h (u * (d1 - d3)) = 3 := hq_u 3 hr3
        have finish_63_hm : ∀ (lam2 : ℤ), ¬ (7 : ℤ) ∣ lam2 →
            (∀ z : ℤ, ((7 ^ h : ℕ) : ℤ) ∣ z → q7 h (lam2 * z) = q7 h z) →
            (et7 h (lam2 * (u * d3)) (lam2 * (u * d4)),
             et7 h (lam2 * (u * d4)) (lam2 * (u * d5))) ∉ badPairs63 →
            Good5 h (insert d4 (insert d5 C1)) := by
          intro lam2 hlam2 hfix hnotbad
          set s1 := q7 h ((lam2 * u) * d3)
          set b := q7 h ((lam2 * u) * d4)
          set c := q7 h ((lam2 * u) * d5)
          have hnb' : (2 * s1 - b, 2 * b - c) ∉ badPairs63 := by
            simpa [et7, s1, b, c, mul_assoc] using hnotbad
          refine good5_mul_shift (by omega) (not_dvd7_mul hlam2 hu7) ?_ (shift7_63_hm s1 b c hnb')
          intro x hx
          rcases Finset.mem_insert.mp hx with hx4 | hx'
          · rw [hx4]; exact ⟨hd4.1, Or.inr (Or.inl ⟨hd4.2, by simp [b]⟩)⟩
          · rcases Finset.mem_insert.mp hx' with hx5 | hxC
            · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inr ⟨hd5.2, by simp [c]⟩)⟩
            · refine ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, ?_⟩⟩
              rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
              rcases hxC with hx0 | hx0 | hx0 <;> rw [hx0]
              · rw [hq_step lam2 d1 hdvd13, hfix _ hdvd13, hq13]; simp [s1]
              · rw [hq_step lam2 d2 hdvd23, hfix _ hdvd23, hq23]; simp [s1]
              · simp [s1]
        set e34' : ℤ := 2 * (u * d3) - u * d4
        set e45' : ℤ := 2 * (u * d4) - u * d5
        by_cases h34 : ((7 ^ h : ℕ) : ℤ) ∣ e34'
        · by_cases h45 : ((7 ^ h : ℕ) : ℤ) ∣ e45'
          · have haux := sec63_hm_both_aux
            simp only [List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at haux
            obtain ⟨e1, _, e2, _, hok⟩ :=
              haux (q7 h e34') (mem_allZMod7 _) (q7 h e45') (mem_allZMod7 _)
            obtain ⟨lam2, hlam2, he1, he2, hfix⟩ :=
              lemma7_pair_eq_m hm (x := u * d3) (y := u * d4) (z := u * d5)
              (not_dvd7_mul hu7 (hC1 d3 hd3C).1) h34 h45 e1 e2
            refine finish_63_hm lam2 hlam2 hfix ?_
            rw [he1, he2]
            intro hmem
            rw [List.contains_iff_mem.mpr hmem] at hok; cases hok
          · have he45'_0 : e45' ≠ 0 := fun h0 => h45 (h0 ▸ dvd_zero _)
            have hv45'_lt : v7 e45' < h := by
              by_contra hge
              exact h45 ((le_pval_iff prime7 he45'_0).mp (by change h ≤ v7 e45'; omega))
            have haux := sec63_hm_mid_aux
            simp only [List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at haux
            obtain ⟨a, _, ha_ok⟩ := haux (q7 h e34') (mem_allZMod7 _)
            obtain ⟨k2, hk2⟩ := set_q7_target hv45'_lt he45'_0 rfl a
            set lam2 : ℤ := 1 + k2 * ((7 ^ (h - v7 e45') : ℕ) : ℤ)
            have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda hv45'_lt k2
            have hfix : ∀ z : ℤ, ((7 ^ h : ℕ) : ℤ) ∣ z → q7 h (lam2 * z) = q7 h z := fun z hz =>
              qval_mul_lambda_gt hv45'_lt k2
                (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 (by omega))) hz)
            refine finish_63_hm lam2 hlam2 hfix ?_
            have hd34_2 : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (lam2 * (u * d3)) - lam2 * (u * d4)) := by
              rw [show 2 * (lam2 * (u * d3)) - lam2 * (u * d4) = lam2 * e34' by dsimp [e34']; ring]
              exact dvd_mul_of_dvd_right h34 lam2
            have het1 := et7_of_dvd_top (m := h) hd34_2
            rw [show 2 * (lam2 * (u * d3)) - lam2 * (u * d4) = lam2 * e34' by dsimp [e34']; ring,
              hfix _ h34] at het1
            have hMpos : (0 : ℤ) < ((7 ^ h : ℕ) : ℤ) := by positivity
            set c : ℤ := (2 * ((lam2 * (u * d3)) % ((7 ^ h : ℕ) : ℤ))) / ((7 ^ h : ℕ) : ℤ)
            have hc0 : 0 ≤ c :=
              Int.ediv_nonneg (by have := Int.emod_nonneg (lam2 * (u * d3)) (ne_of_gt hMpos); omega)
                (le_of_lt hMpos)
            have hc2 : c < 2 :=
              (Int.ediv_lt_iff_lt_mul hMpos).mpr
                (by have := Int.emod_lt_of_pos (lam2 * (u * d3)) hMpos; linarith)
            have hc01 : (c : ZMod 7) ∈ ([0, 1] : List (ZMod 7)) := by
              have hc_or : c = 0 ∨ c = 1 := by omega
              rcases hc_or with h0 | h0 <;> simp [h0]
            have het2 := et7_sub_q7 h (lam2 * (u * d4)) (lam2 * (u * d5))
            rw [show 2 * (lam2 * (u * d4)) - lam2 * (u * d5) = lam2 * e45' by dsimp [e45']; ring,
              hk2] at het2
            have hd2_mem : ∃ d ∈ ([-1, 0, 1] : List (ZMod 7)),
              et7 h (lam2 * (u * d4)) (lam2 * (u * d5)) = a + d := by
              rcases het2 with h0 | h0 | h0
              · exact ⟨0, by simp, by rw [h0]; ring⟩
              · exact ⟨-1, by simp, by rw [h0]; ring⟩
              · exact ⟨1, by simp, h0⟩
            obtain ⟨d, hd_mem, hd_eq⟩ := hd2_mem
            rw [het1, hd_eq]
            intro hmem
            have hb := ha_ok (c : ZMod 7) hc01 d hd_mem
            rw [List.contains_iff_mem.mpr hmem] at hb; cases hb
        · obtain ⟨lam2, hlam2, het, hfix⟩ := lemma7_avoid (m := h) hm (x := u * d3) (y := u * d4)
            (not_dvd7_mul hu7 (hC1 d3 hd3C).1) ({2, 3, 4, 5} : Finset (ZMod 7)) ⟨0, by decide⟩
            (fun htop => (h34 htop).elim)
          refine finish_63_hm lam2 hlam2 hfix ?_
          intro hmem
          have hfirst : ∀ p ∈ badPairs63, p.1 ∈ ({2, 3, 4, 5} : Finset (ZMod 7)) := by decide
          exact het (hfirst _ hmem)

lemma sec6_case4 {m : ℕ} (hm : 2 ≤ m) {C1 : Finset ℤ} {d4 d5 : ℤ}
    (hcard : C1.card = 3) (h45ne : d4 ≠ d5)
    (hC1 : ∀ x ∈ C1, ¬ (7 : ℤ) ∣ x ∧ r7 x = 1)
    (hd4 : ¬ (7 : ℤ) ∣ d4 ∧ r7 d4 = 2)
    (hd5 : ¬ (7 : ℤ) ∣ d5 ∧ r7 d5 = 2)
    (hnd1 : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (x - y))
    (hnd45 : ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (d4 - d5)) :
    Good5 m (insert d4 (insert d5 C1)) := by
  have hlen : C1.toList.length = 3 := by simp [Finset.length_toList, hcard]
  have hndL : C1.toList.Nodup := Finset.nodup_toList C1
  rcases hL : C1.toList with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  swap
  · rw [hL] at hlen; simp at hlen
  have hC1eq : C1 = {a1, a2, a3} := by ext z; rw [← Finset.mem_toList, hL]; simp
  rw [hL] at hndL
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndL
  obtain ⟨⟨h12', h13'⟩, h23', _⟩ := hndL
  have h12 : a1 ≠ a2 := h12'
  have h13 : a1 ≠ a3 := h13'
  have h23 : a2 ≠ a3 := h23'
  set e45 : ℤ := d4 - d5
  have he45_0 : e45 ≠ 0 := sub_ne_zero.mpr h45ne
  have hsne : (3 : ZMod 7) * r7 e45 ≠ 0 := by
    have : Fact (Nat.Prime 7) := ⟨prime7⟩
    exact mul_ne_zero (by decide) (rval_ne_zero prime7 he45_0)
  have hle_m : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → v7 (x - y) ≤ m :=
    fun x hx y hy hne => v7_le_m_of_not_dvd (hnd1 x hx y hy hne)
  obtain ⟨d1, d2, d3, hdset, _, hd13, hd23, hdcase⟩ :=
    lemma11_label (m := m) (3 * r7 e45) hsne h12 h13 h23
      (hle_m a1 (by rw [hC1eq]; simp) a2 (by rw [hC1eq]; simp) h12)
      (hle_m a1 (by rw [hC1eq]; simp) a3 (by rw [hC1eq]; simp) h13)
      (hle_m a2 (by rw [hC1eq]; simp) a3 (by rw [hC1eq]; simp) h23)
  have hC1_d : C1 = {d1, d2, d3} := by rw [hC1eq, hdset]
  have hd1C : d1 ∈ C1 := by rw [hC1_d]; simp
  have hd3C : d3 ∈ C1 := by rw [hC1_d]; simp
  have finish_arc3 : ∀ (lam : ℤ), ¬ (7 : ℤ) ∣ lam →
      (∃ s0 : ZMod 7, ∀ x ∈ C1, q7 m (lam * x) ∈ ({s0, s0 + 1, s0 + 2} : Finset (ZMod 7))) →
      Good5 m (insert d4 (insert d5 C1)) := by
    intro lam hlam ⟨s0, hs0⟩
    refine good5_mul_shift (by omega) hlam ?_
      (shift7_L3_two2 s0 (q7 m (lam * d4)) (q7 m (lam * d5)))
    intro x hx
    rcases Finset.mem_insert.mp hx with hx4 | hx'
    · rw [hx4]; exact ⟨hd4.1, Or.inr (Or.inl ⟨hd4.2, by simp⟩)⟩
    · rcases Finset.mem_insert.mp hx' with hx5 | hxC
      · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inl ⟨hd5.2, by simp⟩)⟩
      · exact ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, hs0 x hxC⟩⟩
  rcases hdcase with hlt | ⟨h, hhm, hv13, hv23, _, hrel⟩
  · obtain ⟨lam, hlam, hc⟩ := lemma9_diff_val (m := m) (b1 := d1) (b2 := d2) (b3 := d3)
      (sub_ne_zero.mpr hd13) (sub_ne_zero.mpr hd23) (hle_m d1 hd1C d3 hd3C hd13) hlt
    obtain ⟨s0, hs0⟩ := arc2_of_inClosedM hc
    refine finish_arc3 lam hlam ⟨s0, fun x hx => ?_⟩
    rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
    · have hm2 := hs0 (lam * d1) (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 ⊢
      rcases hm2 with h0 | h0 <;> simp [h0]
    · have hm2 := hs0 (lam * d2) (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 ⊢
      rcases hm2 with h0 | h0 <;> simp [h0]
    · have hm2 := hs0 (lam * d3) (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 ⊢
      rcases hm2 with h0 | h0 <;> simp [h0]
  · by_cases hlt_m : h < m
    · rcases hrel with hr2 | ⟨hr3, _⟩
      · obtain ⟨lam, hlam, hc⟩ := lemma9_r2 (m := m) (b1 := d2) (b2 := d1) (b3 := d3)
          (sub_ne_zero.mpr hd23) (by omega) (by omega) hr2
        obtain ⟨s0, hs0⟩ := arc2_of_inClosedM hc
        refine finish_arc3 lam hlam ⟨s0, fun x hx => ?_⟩
        rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
        · have hm2 := hs0 (lam * d1) (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 ⊢
          rcases hm2 with h0 | h0 <;> simp [h0]
        · have hm2 := hs0 (lam * d2) (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 ⊢
          rcases hm2 with h0 | h0 <;> simp [h0]
        · have hm2 := hs0 (lam * d3) (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 ⊢
          rcases hm2 with h0 | h0 <;> simp [h0]
      · obtain ⟨k, _, s0, h2, h1, h3⟩ := lemma9_r3 (m := m) (b1 := d2) (b2 := d1) (b3 := d3)
          (sub_ne_zero.mpr hd13) (by omega) (by omega) hr3
        set lam : ℤ := 1 + k * ((7 ^ (m - v7 (d2 - d3)) : ℕ) : ℤ)
        refine finish_arc3 lam (not_dvd7_lambda (by omega) k) ⟨s0, fun x hx => ?_⟩
        rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
        · exact h1
        · exact h2
        · exact h3
    · have hheq : h = m := by omega
      subst hheq
      obtain ⟨u, hu7, hq23⟩ := set_q7_top (m := h) (sub_ne_zero.mpr hd23) hv23 (t := 1) (by decide)
      have hdvd23 : ((7 ^ h : ℕ) : ℤ) ∣ (u * (d2 - d3)) := by
        have h1 := pval_dvd (p := 7) (d2 - d3); change ((7 ^ v7 (d2 - d3) : ℕ) : ℤ) ∣ _ at h1
        rw [hv23] at h1; exact dvd_mul_of_dvd_right h1 u
      have hdvd13 : ((7 ^ h : ℕ) : ℤ) ∣ (u * (d1 - d3)) := by
        have h1 := pval_dvd (p := 7) (d1 - d3); change ((7 ^ v7 (d1 - d3) : ℕ) : ℤ) ∣ _ at h1
        rw [hv13] at h1; exact dvd_mul_of_dvd_right h1 u
      have hq_u : ∀ c : ZMod 7, r7 (d1 - d3) = c * r7 (d2 - d3) → q7 h (u * (d1 - d3)) = c := by
        intro c hrc
        have hv1 : v7 (u * (d1 - d3)) = h := by
          unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hv13
        have hv2 : v7 (u * (d2 - d3)) = h := by
          unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hv23
        have hq1 : q7 h (u * (d1 - d3)) = (u : ZMod 7) * r7 (d1 - d3) := by
          unfold q7; rw [qval_eq_rval_top (by norm_num) hv1, rval_mul_coprime prime7 hu7]; rfl
        have hq2 : q7 h (u * (d2 - d3)) = (u : ZMod 7) * r7 (d2 - d3) := by
          unfold q7; rw [qval_eq_rval_top (by norm_num) hv2, rval_mul_coprime prime7 hu7]; rfl
        rw [hq1, hrc, ← mul_assoc, mul_comm (u : ZMod 7) c, mul_assoc, ← hq2, hq23, mul_one]
      have hq_step : ∀ (lam : ℤ) (y : ℤ), ((7 ^ h : ℕ) : ℤ) ∣ (u * (y - d3)) →
          q7 h ((lam * u) * y) = q7 h ((lam * u) * d3) + q7 h (lam * (u * (y - d3))) := by
        intro lam y hdy
        have hd' : ((7 ^ h : ℕ) : ℤ) ∣ (lam * (u * (y - d3))) := dvd_mul_of_dvd_right hdy lam
        have ha := qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := (lam * u) * d3) hd'
        rw [show (lam * u) * d3 + lam * (u * (y - d3)) = (lam * u) * y by ring] at ha
        exact ha
      rcases hrel with hr2 | ⟨hr3, hrs⟩
      · have hq13 : q7 h (u * (d1 - d3)) = 2 := hq_u 2 hr2
        set s0 := q7 h (u * d3)
        refine finish_arc3 u hu7 ⟨s0, fun x hx => ?_⟩
        rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
        · have := hq_step 1 d1 hdvd13; simp only [one_mul] at this; rw [this, hq13]; simp [s0]
        · have := hq_step 1 d2 hdvd23; simp only [one_mul] at this; rw [this, hq23]; simp [s0]
        · simp [s0]
      · have hq13 : q7 h (u * (d1 - d3)) = 3 := hq_u 3 hr3
        by_cases h34 : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (u * d3) - u * d4)
        · by_cases h35 : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (u * d3) - u * d5)
          · have hdvd45 : ((7 ^ h : ℕ) : ℤ) ∣ (u * e45) := by
              have hsub := dvd_sub h35 h34
              rw [show (2 * (u * d3) - u * d5) - (2 * (u * d3) - u * d4) =
                u * e45 by dsimp [e45]; ring] at hsub
              exact hsub
            have hv45_m : v7 (u * e45) = h := by
              have hge : h ≤ v7 (u * e45) :=
                (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hu7) he45_0)).mpr hdvd45
              have hle : v7 e45 ≤ h := v7_le_m_of_not_dvd hnd45
              have hv' : v7 (u * e45) = v7 e45 := by unfold v7; exact pval_mul_coprime prime7 hu7
              omega
            have hq45 : q7 h (u * e45) = 1 ∨ q7 h (u * e45) = 6 := by
              have hr23_e45 : r7 (d2 - d3) = r7 e45 ∨ r7 (d2 - d3) = -r7 e45 := by
                have h3 : (3 : ZMod 7) * (r7 (d2 - d3) - r7 e45) = 0 ∨
                  (3 : ZMod 7) * (r7 (d2 - d3) + r7 e45) = 0 := by
                  rcases hrs with hs | hs
                  · left; linear_combination -hr3 + hs
                  · right; linear_combination -hr3 + hs
                have : Fact (Nat.Prime 7) := ⟨prime7⟩
                rcases h3 with h0 | h0
                · left; have := (mul_eq_zero.mp h0).resolve_left zmod7_three_ne_zero
                  linear_combination this
                · right; have := (mul_eq_zero.mp h0).resolve_left zmod7_three_ne_zero
                  linear_combination this
              have hv2 : v7 (u * (d2 - d3)) = h := by
                unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hv23
              have hq1 : q7 h (u * e45) = (u : ZMod 7) * r7 e45 := by
                unfold q7; rw [qval_eq_rval_top (by norm_num) hv45_m, rval_mul_coprime prime7 hu7]
                rfl
              have hq2 : q7 h (u * (d2 - d3)) = (u : ZMod 7) * r7 (d2 - d3) := by
                unfold q7; rw [qval_eq_rval_top (by norm_num) hv2, rval_mul_coprime prime7 hu7]; rfl
              rcases hr23_e45 with hr | hr
              · left; rw [hq1, ← hr, ← hq2, hq23]
              · right; rw [hq1, show r7 e45 = -r7 (d2 - d3) by linear_combination hr]
                have : (u : ZMod 7) * -r7 (d2 - d3) = -((u : ZMod 7) * r7 (d2 - d3)) := by ring
                rw [this, ← hq2, hq23]; decide
            rcases hq45 with hq45_1 | hq45_6
            · obtain ⟨lam2, hlam2, het, hfix⟩ :=
                lemma7_avoid (m := h) hm (x := u * d3) (y := u * d5)
                (not_dvd7_mul hu7 (hC1 d3 hd3C).1) ({4} : Finset (ZMod 7)) ⟨1, by decide⟩
                  (fun _ => by
                  have hc : ∀ z : ZMod 7, z ∉ ({4} : Finset (ZMod 7)) ∨
                    z - 1 ∉ ({4} : Finset (ZMod 7)) := by decide
                  exact hc _)
              set s1 := q7 h ((lam2 * u) * d3)
              set s2 := q7 h ((lam2 * u) * d5)
              have hsh :=
                shift7_L4_2_0 s1 s2
                  (fun h0 => het
                    (by dsimp [s1, s2] at h0; rw [mul_assoc, mul_assoc] at h0; simp [et7, h0]))
              refine good5_mul_shift (by omega) (not_dvd7_mul hlam2 hu7) ?_ hsh
              intro x hx
              rcases Finset.mem_insert.mp hx with hx4 | hx'
              · rw [hx4]; refine ⟨hd4.1, Or.inr (Or.inl ⟨hd4.2, ?_⟩)⟩
                have ha :=
                  qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := (lam2 * u) * d5)
                    (dvd_mul_of_dvd_right hdvd45 lam2)
                rw [show (lam2 * u) * d5 + lam2 * (u * e45) =
                  (lam2 * u) * d4 by dsimp [e45]; ring] at ha
                change q7 h ((lam2 * u) * d4) = s2 + q7 h (lam2 * (u * e45)) at ha
                rw [ha, hfix _ hdvd45, hq45_1]; simp
              · rcases Finset.mem_insert.mp hx' with hx5 | hxC
                · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inl ⟨hd5.2, by simp [s2]⟩)⟩
                · refine ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, ?_⟩⟩
                  rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
                  rcases hxC with hx0 | hx0 | hx0 <;> rw [hx0]
                  · rw [hq_step lam2 d1 hdvd13, hfix _ hdvd13, hq13]; simp [s1]
                  · rw [hq_step lam2 d2 hdvd23, hfix _ hdvd23, hq23]; simp [s1]
                  · simp [s1]
            · obtain ⟨lam2, hlam2, het, hfix⟩ :=
                lemma7_avoid (m := h) hm (x := u * d3) (y := u * d4)
                (not_dvd7_mul hu7 (hC1 d3 hd3C).1) ({4} : Finset (ZMod 7)) ⟨1, by decide⟩
                  (fun _ => by
                  have hc : ∀ z : ZMod 7, z ∉ ({4} : Finset (ZMod 7)) ∨
                    z - 1 ∉ ({4} : Finset (ZMod 7)) := by decide
                  exact hc _)
              set s1 := q7 h ((lam2 * u) * d3)
              set s2 := q7 h ((lam2 * u) * d4)
              have hsh :=
                shift7_L4_2_0 s1 s2
                  (fun h0 => het
                    (by dsimp [s1, s2] at h0; rw [mul_assoc, mul_assoc] at h0; simp [et7, h0]))
              refine good5_mul_shift (by omega) (not_dvd7_mul hlam2 hu7) ?_ hsh
              intro x hx
              rcases Finset.mem_insert.mp hx with hx4 | hx'
              · rw [hx4]; exact ⟨hd4.1, Or.inr (Or.inl ⟨hd4.2, by simp [s2]⟩)⟩
              · rcases Finset.mem_insert.mp hx' with hx5 | hxC
                · rw [hx5]; refine ⟨hd5.1, Or.inr (Or.inl ⟨hd5.2, ?_⟩)⟩
                  have hdvd54 : ((7 ^ h : ℕ) : ℤ) ∣ (-(lam2 * (u * e45))) :=
                    (dvd_mul_of_dvd_right hdvd45 lam2).neg_right
                  have ha :=
                    qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := (lam2 * u) * d4) hdvd54
                  rw [show (lam2 * u) * d4 + -(lam2 * (u * e45)) =
                    (lam2 * u) * d5 by dsimp [e45]; ring] at ha
                  change q7 h ((lam2 * u) * d5) = s2 + q7 h (-(lam2 * (u * e45))) at ha
                  rw [ha, q7_neg_of_dvd h (dvd_mul_of_dvd_right hdvd45 lam2), hfix _ hdvd45, hq45_6]
                  have : -(6 : ZMod 7) = 1 := by decide
                  rw [this]; simp
                · refine ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, ?_⟩⟩
                  rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
                  rcases hxC with hx0 | hx0 | hx0 <;> rw [hx0]
                  · rw [hq_step lam2 d1 hdvd13, hfix _ hdvd13, hq13]; simp [s1]
                  · rw [hq_step lam2 d2 hdvd23, hfix _ hdvd23, hq23]; simp [s1]
                  · simp [s1]
          · obtain ⟨lam2, hlam2, het, hfix⟩ := lemma7_avoid (m := h) hm (x := u * d3) (y := u * d5)
              (not_dvd7_mul hu7 (hC1 d3 hd3C).1) ({2, 3, 4, 5} : Finset (ZMod 7)) ⟨0, by decide⟩
              (fun htop => (h35 htop).elim)
            set s1 := q7 h ((lam2 * u) * d3)
            set b1 := q7 h ((lam2 * u) * d5)
            set b2 := q7 h ((lam2 * u) * d4)
            have h016 : 2 * s1 - b1 = 0 ∨ 2 * s1 - b1 = 1 ∨ 2 * s1 - b1 = 6 := by
              have hc : ∀ z : ZMod 7, z ∉ ({2, 3, 4, 5} : Finset (ZMod 7)) →
                z = 0 ∨ z = 1 ∨ z = 6 := by decide
              exact hc _ (by simpa [et7, s1, b1, mul_assoc] using het)
            refine good5_mul_shift (by omega) (not_dvd7_mul hlam2 hu7) ?_
              (shift7_L4_two2 s1 b1 b2 h016)
            intro x hx
            rcases Finset.mem_insert.mp hx with hx4 | hx'
            · rw [hx4]; exact ⟨hd4.1, Or.inr (Or.inl ⟨hd4.2, by simp [b2]⟩)⟩
            · rcases Finset.mem_insert.mp hx' with hx5 | hxC
              · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inl ⟨hd5.2, by simp [b1]⟩)⟩
              · refine ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, ?_⟩⟩
                rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
                rcases hxC with hx0 | hx0 | hx0 <;> rw [hx0]
                · rw [hq_step lam2 d1 hdvd13, hfix _ hdvd13, hq13]; simp [s1]
                · rw [hq_step lam2 d2 hdvd23, hfix _ hdvd23, hq23]; simp [s1]
                · simp [s1]
        · obtain ⟨lam2, hlam2, het, hfix⟩ := lemma7_avoid (m := h) hm (x := u * d3) (y := u * d4)
            (not_dvd7_mul hu7 (hC1 d3 hd3C).1) ({2, 3, 4, 5} : Finset (ZMod 7)) ⟨0, by decide⟩
            (fun htop => (h34 htop).elim)
          set s1 := q7 h ((lam2 * u) * d3)
          set b1 := q7 h ((lam2 * u) * d4)
          set b2 := q7 h ((lam2 * u) * d5)
          have h016 : 2 * s1 - b1 = 0 ∨ 2 * s1 - b1 = 1 ∨ 2 * s1 - b1 = 6 := by
            have hc : ∀ z : ZMod 7, z ∉ ({2, 3, 4, 5} : Finset (ZMod 7)) → z = 0 ∨ z = 1 ∨ z = 6 :=
              by decide
            exact hc _ (by simpa [et7, s1, b1, mul_assoc] using het)
          refine good5_mul_shift (by omega) (not_dvd7_mul hlam2 hu7) ?_
            (shift7_L4_two2 s1 b1 b2 h016)
          intro x hx
          rcases Finset.mem_insert.mp hx with hx4 | hx'
          · rw [hx4]; exact ⟨hd4.1, Or.inr (Or.inl ⟨hd4.2, by simp [b1]⟩)⟩
          · rcases Finset.mem_insert.mp hx' with hx5 | hxC
            · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inl ⟨hd5.2, by simp [b2]⟩)⟩
            · refine ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, ?_⟩⟩
              rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
              rcases hxC with hx0 | hx0 | hx0 <;> rw [hx0]
              · rw [hq_step lam2 d1 hdvd13, hfix _ hdvd13, hq13]; simp [s1]
              · rw [hq_step lam2 d2 hdvd23, hfix _ hdvd23, hq23]; simp [s1]
              · simp [s1]

lemma sec6_case5 {m : ℕ} (hm : 2 ≤ m) {C1 : Finset ℤ} {d4 d5 : ℤ}
    (hcard : C1.card = 3) (h45ne : d4 ≠ d5)
    (hC1 : ∀ x ∈ C1, ¬ (7 : ℤ) ∣ x ∧ r7 x = 1)
    (hd4 : ¬ (7 : ℤ) ∣ d4 ∧ r7 d4 = 4)
    (hd5 : ¬ (7 : ℤ) ∣ d5 ∧ r7 d5 = 4)
    (hnd1 : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (x - y))
    (hnd45 : ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (d4 - d5)) :
    Good5 m (insert d4 (insert d5 C1)) := by
  have hlen : C1.toList.length = 3 := by simp [Finset.length_toList, hcard]
  have hndL : C1.toList.Nodup := Finset.nodup_toList C1
  rcases hL : C1.toList with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  · rw [hL] at hlen; simp at hlen
  swap
  · rw [hL] at hlen; simp at hlen
  have hC1eq : C1 = {a1, a2, a3} := by ext z; rw [← Finset.mem_toList, hL]; simp
  rw [hL] at hndL
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndL
  obtain ⟨⟨h12', h13'⟩, h23', _⟩ := hndL
  have h12 : a1 ≠ a2 := h12'
  have h13 : a1 ≠ a3 := h13'
  have h23 : a2 ≠ a3 := h23'
  set e45 : ℤ := d4 - d5
  have he45_0 : e45 ≠ 0 := sub_ne_zero.mpr h45ne
  have hv45_le : v7 e45 ≤ m := v7_le_m_of_not_dvd hnd45
  let s : ZMod 7 := if v7 e45 = m then 3 * r7 e45 else r7 e45
  have hsne : s ≠ 0 := by
    have : Fact (Nat.Prime 7) := ⟨prime7⟩
    dsimp [s]; split_ifs
    · exact mul_ne_zero (by decide) (rval_ne_zero prime7 he45_0)
    · exact rval_ne_zero prime7 he45_0
  have hle_m : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → v7 (x - y) ≤ m :=
    fun x hx y hy hne => v7_le_m_of_not_dvd (hnd1 x hx y hy hne)
  obtain ⟨d1, d2, d3, hdset, hd12, hd13, hd23, hdcase⟩ :=
    lemma11_label (m := m) s hsne h12 h13 h23
      (hle_m a1 (by rw [hC1eq]; simp) a2 (by rw [hC1eq]; simp) h12)
      (hle_m a1 (by rw [hC1eq]; simp) a3 (by rw [hC1eq]; simp) h13)
      (hle_m a2 (by rw [hC1eq]; simp) a3 (by rw [hC1eq]; simp) h23)
  have hC1_d : C1 = {d1, d2, d3} := by rw [hC1eq, hdset]
  have hd1C : d1 ∈ C1 := by rw [hC1_d]; simp
  have hd3C : d3 ∈ C1 := by rw [hC1_d]; simp
  have finish_33 : ∀ (lam : ℤ), ¬ (7 : ℤ) ∣ lam →
      (∃ s1 : ZMod 7, ∀ x ∈ C1, q7 m (lam * x) ∈ ({s1, s1 + 1, s1 + 2} : Finset (ZMod 7))) →
      (q7 m (lam * e45) = 0 ∨ q7 m (lam * e45) = 1 ∨ q7 m (lam * e45) = 5 ∨ q7 m (lam * e45) = 6) →
      Good5 m (insert d4 (insert d5 C1)) := by
    intro lam hlam ⟨s1, hs1⟩ h45
    have h45' : q7 m (lam * d4 - lam * d5) = 0 ∨ q7 m (lam * d4 - lam * d5) = 1 ∨
        q7 m (lam * d4 - lam * d5) = 5 ∨ q7 m (lam * d4 - lam * d5) = 6 := by
      rw [show lam * d4 - lam * d5 = lam * e45 by dsimp [e45]; ring]; exact h45
    obtain ⟨s4, h4in, h5in⟩ := arc3_of_q7_diff_0156 h45'
    refine good5_mul_shift (by omega) hlam ?_ (shift7_L3_3 s1 s4).2
    intro x hx
    rcases Finset.mem_insert.mp hx with hx4 | hx'
    · rw [hx4]; exact ⟨hd4.1, Or.inr (Or.inr ⟨hd4.2, h4in⟩)⟩
    · rcases Finset.mem_insert.mp hx' with hx5 | hxC
      · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inr ⟨hd5.2, h5in⟩)⟩
      · exact ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, hs1 x hxC⟩⟩
  have finish_42 : ∀ (lam : ℤ), ¬ (7 : ℤ) ∣ lam →
      (∃ s1 : ZMod 7, ∀ x ∈ C1, q7 m (lam * x) ∈ ({s1, s1 + 1, s1 + 2, s1 + 3} : Finset (ZMod 7))) →
      (q7 m (lam * e45) = 0 ∨ q7 m (lam * e45) = 6) →
      Good5 m (insert d4 (insert d5 C1)) := by
    intro lam hlam ⟨s1, hs1⟩ h45
    have h45' : q7 m (lam * d4 - lam * d5) = 0 ∨ q7 m (lam * d4 - lam * d5) = 6 := by
      rw [show lam * d4 - lam * d5 = lam * e45 by dsimp [e45]; ring]; exact h45
    obtain ⟨s4, h4in, h5in⟩ := arc2_of_q7_diff_06 h45'
    refine good5_mul_shift (by omega) hlam ?_ (shift7_L4_0_2 s1 s4)
    intro x hx
    rcases Finset.mem_insert.mp hx with hx4 | hx'
    · rw [hx4]; exact ⟨hd4.1, Or.inr (Or.inr ⟨hd4.2, h4in⟩)⟩
    · rcases Finset.mem_insert.mp hx' with hx5 | hxC
      · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inr ⟨hd5.2, h5in⟩)⟩
      · exact ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, hs1 x hxC⟩⟩
  have solve_closed : ∀ (lam : ℤ), ¬ (7 : ℤ) ∣ lam →
      InClosedM m {lam * d1, lam * d2, lam * d3} → Good5 m (insert d4 (insert d5 C1)) := by
    intro lam hlam hcl
    by_cases h0156 : q7 m (lam * e45) = 0 ∨ q7 m (lam * e45) = 1 ∨ q7 m (lam * e45) = 5 ∨
      q7 m (lam * e45) = 6
    · obtain ⟨s1, hs1⟩ := arc2_of_inClosedM hcl
      refine finish_33 lam hlam ⟨s1, fun x hx => ?_⟩ h0156
      rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
      · have hm2 := hs1 (lam * d1) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 ⊢
        rcases hm2 with h0 | h0 <;> simp [h0]
      · have hm2 := hs1 (lam * d2) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 ⊢
        rcases hm2 with h0 | h0 <;> simp [h0]
      · have hm2 := hs1 (lam * d3) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm2 ⊢
        rcases hm2 with h0 | h0 <;> simp [h0]
    · have h234 : q7 m (lam * e45) = 2 ∨ q7 m (lam * e45) = 3 ∨ q7 m (lam * e45) = 4 := by
        have hc : ∀ z : ZMod 7, ¬ (z = 0 ∨ z = 1 ∨ z = 5 ∨ z = 6) → z = 2 ∨ z = 3 ∨ z = 4 := by
          decide
        exact hc _ h0156
      set M : ℤ := ((7 ^ m : ℕ) : ℤ)
      set N : ℤ := ((7 ^ (m + 1) : ℕ) : ℤ)
      have hMpos : 0 < M := by positivity
      have hNp : N = 7 * M := by dsimp [M, N]; push_cast [pow_succ]; ring
      set r : ℤ := (lam * e45) % N
      have hr_bd : 2 * M ≤ r ∧ r < 5 * M := by
        rcases h234 with h | h | h
        · have hb := rem_bounds_of_q7 (m := m) (c := 2) (by omega) (by omega) h
          constructor <;> linarith
        · have hb := rem_bounds_of_q7 (m := m) (c := 3) (by omega) (by omega) h
          constructor <;> linarith
        · have hb := rem_bounds_of_q7 (m := m) (c := 4) (by omega) (by omega) h
          constructor <;> linarith
      by_cases hmid : 5 * M ≤ 2 * r ∧ 2 * r < 9 * M
      · obtain ⟨s1, hs1⟩ := arc3_of_inClosedM_mul2 hcl
        have h2e : q7 m ((2 * lam) * e45) = 0 ∨ q7 m ((2 * lam) * e45) = 1 ∨
            q7 m ((2 * lam) * e45) = 5 ∨ q7 m ((2 * lam) * e45) = 6 := by
          have hmod : ((2 * lam) * e45) % N = (2 * r) % N := by
            rw [mul_assoc]
            exact Int.ModEq.eq (Int.ModEq.mul_left 2 (Int.mod_modEq (lam * e45) N).symm)
          have hq_eq : q7 m ((2 * lam) * e45) = q7 m (2 * r) := qval_eq_of_mod_eq hmod
          rw [hq_eq, q7_eq_ediv_mod7]
          have hge5 : 5 ≤ (2 * r) / M := (Int.le_ediv_iff_mul_le hMpos).mpr (by linarith)
          have hlt9 : (2 * r) / M < 9 := (Int.ediv_lt_iff_lt_mul hMpos).mpr (by linarith)
          have hcases : (2 * r) / M = 5 ∨ (2 * r) / M = 6 ∨ (2 * r) / M = 7 ∨ (2 * r) / M = 8 := by
            omega
          rcases hcases with h | h | h | h <;> rw [h]
          · right; right; left; decide
          · right; right; right; decide
          · left; decide
          · right; left; decide
        refine finish_33 (2 * lam) (not_dvd7_mul (by omega) hlam) ⟨s1, fun x hx => ?_⟩ h2e
        rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx0 | hx0 | hx0 <;> rw [hx0, mul_assoc] <;> exact hs1 _ (by simp)
      · obtain ⟨s1, hs1⟩ := arc4_of_inClosedM_mul3 hcl
        have h3e : q7 m ((3 * lam) * e45) = 0 ∨ q7 m ((3 * lam) * e45) = 6 := by
          have hmod : ((3 * lam) * e45) % N = (3 * r) % N := by
            rw [mul_assoc]
            exact Int.ModEq.eq (Int.ModEq.mul_left 3 (Int.mod_modEq (lam * e45) N).symm)
          have hq_eq : q7 m ((3 * lam) * e45) = q7 m (3 * r) := qval_eq_of_mod_eq hmod
          rw [hq_eq, q7_eq_ediv_mod7]
          have hlo_or_hi : 2 * r < 5 * M ∨ 9 * M ≤ 2 * r := by omega
          rcases hlo_or_hi with hlo | hhi
          · have hge6 : 6 ≤ (3 * r) / M := (Int.le_ediv_iff_mul_le hMpos).mpr (by linarith)
            have hlt8 : (3 * r) / M < 8 := (Int.ediv_lt_iff_lt_mul hMpos).mpr (by linarith)
            have h67 : (3 * r) / M = 6 ∨ (3 * r) / M = 7 := by omega
            rcases h67 with h | h <;> rw [h]
            · right; decide
            · left; decide
          · have hge13 : 13 ≤ (3 * r) / M := (Int.le_ediv_iff_mul_le hMpos).mpr (by linarith)
            have hlt15 : (3 * r) / M < 15 := (Int.ediv_lt_iff_lt_mul hMpos).mpr (by linarith)
            have h1314 : (3 * r) / M = 13 ∨ (3 * r) / M = 14 := by omega
            rcases h1314 with h | h <;> rw [h]
            · right; decide
            · left; decide
        refine finish_42 (3 * lam) (not_dvd7_mul (by omega) hlam) ⟨s1, fun x hx => ?_⟩ h3e
        rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx0 | hx0 | hx0 <;> rw [hx0, mul_assoc] <;> exact hs1 _ (by simp)
  rcases hdcase with hlt | ⟨h, hhm, hv13, hv23, hv12, hrel⟩
  · obtain ⟨lam, hlam, hc⟩ := lemma9_diff_val (m := m) (b1 := d1) (b2 := d2) (b3 := d3)
      (sub_ne_zero.mpr hd13) (sub_ne_zero.mpr hd23) (hle_m d1 hd1C d3 hd3C hd13) hlt
    exact solve_closed lam hlam hc
  · by_cases hlt_m : h < m
    · rcases hrel with hr2 | ⟨hr3, hrs⟩
      · obtain ⟨lam, hlam, hc⟩ := lemma9_r2 (m := m) (b1 := d2) (b2 := d1) (b3 := d3)
          (sub_ne_zero.mpr hd23) (by omega) (by omega) hr2
        refine solve_closed lam hlam ?_
        convert hc using 1; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> (rintro (h0|h0|h0) <;> simp [h0])
      · by_cases hgt : h < v7 e45
        · obtain ⟨lam1, hlam1, hq45_1, _⟩ := set_q7_le_m (m := m) he45_0 hv45_le
            (t := if v7 e45 = m then 1 else 0) (fun heq => by simp [heq]; decide)
          have hv13' : v7 (lam1 * d1 - lam1 * d3) = h := by
            rw [show lam1 * d1 - lam1 * d3 = lam1 * (d1 - d3) by ring]; unfold v7
            rw [pval_mul_coprime prime7 hlam1]; exact hv13
          have hv23' : v7 (lam1 * d2 - lam1 * d3) = h := by
            rw [show lam1 * d2 - lam1 * d3 = lam1 * (d2 - d3) by ring]; unfold v7
            rw [pval_mul_coprime prime7 hlam1]; exact hv23
          have hr3' : r7 (lam1 * d1 - lam1 * d3) = 3 * r7 (lam1 * d2 - lam1 * d3) := by
            rw [show lam1 * d1 - lam1 * d3 = lam1 * (d1 - d3) by ring,
              show lam1 * d2 - lam1 * d3 = lam1 * (d2 - d3) by ring]
            unfold r7; rw [rval_mul_coprime prime7 hlam1, rval_mul_coprime prime7 hlam1]
            change (lam1 : ZMod 7) * r7 (d1 - d3) = 3 * ((lam1 : ZMod 7) * r7 (d2 - d3)); rw [hr3]
            ring
          obtain ⟨k2, _, s1, h2, h1, h3⟩ :=
            lemma9_r3 (m := m) (b1 := lam1 * d2) (b2 := lam1 * d1) (b3 := lam1 * d3)
            (by
              rw [show lam1 * d1 - lam1 * d3 = lam1 * (d1 - d3) by ring]
              exact mul_ne_zero (ne_zero_of_not_dvd7 hlam1) (sub_ne_zero.mpr hd13))
            (by omega) (by omega) hr3'
          set lam2 : ℤ := 1 + k2 * ((7 ^ (m - v7 (lam1 * d2 - lam1 * d3)) : ℕ) : ℤ)
          have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda (by omega) k2
          have hd45 : ((7 ^ (v7 (lam1 * d2 - lam1 * d3) + 1) : ℕ) : ℤ) ∣ (lam1 * e45) := by
            have hv45' : v7 (lam1 * e45) = v7 e45 := by
              unfold v7; exact pval_mul_coprime prime7 hlam1
            exact (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) he45_0)).mp
              (by change v7 (lam1 * d2 - lam1 * d3) + 1 ≤ v7 (lam1 * e45); omega)
          have hq45_2 : q7 m ((lam2 * lam1) * e45) = (if v7 e45 = m then 1 else 0) := by
            rw [mul_assoc]; exact (qval_mul_lambda_gt (by omega) k2 hd45).trans hq45_1
          refine finish_33 (lam2 * lam1) (not_dvd7_mul hlam2 hlam1) ⟨s1, fun x hx => ?_⟩ (by
            split_ifs at hq45_2 <;> simp [hq45_2])
          rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx0 | hx0 | hx0 <;> rw [hx0, mul_assoc]
          · exact h1
          · exact h2
          · exact h3
        · by_cases hlt45 : v7 e45 < h
          · obtain ⟨k1, _, h23_1, h13_1, h21_1, _⟩ :=
              lemma9_r3_diffs (m := m) (b1 := d2) (b2 := d1) (b3 := d3)
              (sub_ne_zero.mpr hd13) (by omega) (by omega) hr3
            set lam1 : ℤ := 1 + k1 * ((7 ^ (m - v7 (d2 - d3)) : ℕ) : ℤ)
            have hlam1 : ¬ (7 : ℤ) ∣ lam1 := not_dvd7_lambda (by omega) k1
            have hv45_1 : v7 (lam1 * e45) = v7 e45 := by
              unfold v7; exact pval_mul_coprime prime7 hlam1
            obtain ⟨k2, hk2⟩ := set_q7_target (m := m) (j := v7 e45) (by omega)
              (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) he45_0) hv45_1 0
            set lam2 : ℤ := 1 + k2 * ((7 ^ (m - v7 e45) : ℕ) : ℤ)
            have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda (by omega) k2
            have hfix : ∀ z : ℤ, z ≠ 0 → v7 z = h → q7 m (lam2 * (lam1 * z)) = q7 m (lam1 * z) := by
              intro z hz0 hvz
              have hvz' : v7 (lam1 * z) = h := by
                unfold v7; rw [pval_mul_coprime prime7 hlam1]; exact hvz
              have hd : ((7 ^ (v7 e45 + 1) : ℕ) : ℤ) ∣ (lam1 * z) :=
                (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) hz0)).mp
                  (by change v7 e45 + 1 ≤ v7 (lam1 * z); omega)
              exact qval_mul_lambda_gt (by omega) k2 hd
            have hv21 : v7 (d2 - d1) = h := by
              rw [show d2 - d1 = -(d1 - d2) by ring]; unfold v7; rw [pval_neg 7]; exact hv12
            obtain ⟨s1, hs2, hs1, hs3⟩ := arc3_of_triple_diffs_0156 (m := m)
              (b1 := (lam2 * lam1) * d2) (b2 := (lam2 * lam1) * d1) (b3 := (lam2 * lam1) * d3)
              (by rw [show (lam2 * lam1) * d2 - (lam2 * lam1) * d3 =
                lam2 * (lam1 * (d2 - d3)) by ring,
                  hfix (d2 - d3) (sub_ne_zero.mpr hd23) hv23]; exact h23_1)
              (by rw [show (lam2 * lam1) * d1 - (lam2 * lam1) * d3 =
                lam2 * (lam1 * (d1 - d3)) by ring,
                  hfix (d1 - d3) (sub_ne_zero.mpr hd13) hv13]; exact h13_1)
              (by rw [show (lam2 * lam1) * d2 - (lam2 * lam1) * d1 =
                lam2 * (lam1 * (d2 - d1)) by ring,
                  hfix (d2 - d1) (sub_ne_zero.mpr hd12.symm) hv21]; exact h21_1)
            refine finish_33 (lam2 * lam1) (not_dvd7_mul hlam2 hlam1) ⟨s1, fun x hx => ?_⟩
              (Or.inl (by rw [mul_assoc]; exact hk2))
            rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
            · exact hs1
            · exact hs2
            · exact hs3
          · have hv45_eq : v7 e45 = h := by omega
            have hrs_e45 : r7 (d1 - d3) = r7 e45 ∨ r7 (d1 - d3) = -r7 e45 := by
              dsimp [s] at hrs; simp [show v7 e45 ≠ m by omega] at hrs; exact hrs
            set e45s : ℤ := if r7 (d1 - d3) = r7 e45 then e45 else -e45
            have hv45s : v7 e45s = h := by
              dsimp [e45s]; split_ifs
              · exact hv45_eq
              · unfold v7; rw [pval_neg 7]; exact hv45_eq
            have hr45s : r7 e45s = r7 (d1 - d3) := by
              dsimp [e45s]; split_ifs with heq
              · exact heq.symm
              · have hneg : r7 (d1 - d3) = -r7 e45 := hrs_e45.resolve_left heq
                unfold r7; rw [rval_neg]; change -r7 e45 = r7 (d1 - d3); exact hneg.symm
            set f : ℤ := e45s - (d1 - d3)
            have hstep1 : ∃ lam1 : ℤ, ¬ (7 : ℤ) ∣ lam1 ∧
                (q7 m (lam1 * f) = 0 ∨ (q7 m (lam1 * f) = 1 ∧ ((7 ^ m : ℕ) : ℤ) ∣ (lam1 * f))) := by
              by_cases hNf : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ f
              · refine ⟨1, by omega, Or.inl ?_⟩
                simp only [one_mul]; unfold q7 qval qnat
                rw [Int.emod_eq_zero_of_dvd hNf]; simp
              · have hf0 : f ≠ 0 := fun h0 => hNf (h0 ▸ dvd_zero _)
                have hvf_le : v7 f ≤ m := v7_le_m_of_not_dvd hNf
                by_cases hvf_m : v7 f = m
                · obtain ⟨u, hu7, hqf⟩ := set_q7_top hf0 hvf_m (t := 1) (by decide)
                  refine ⟨u, hu7, Or.inr ⟨hqf, ?_⟩⟩
                  have h1 := pval_dvd (p := 7) (u * f)
                  have hv' : v7 (u * f) = m := by
                    unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hvf_m
                  change ((7 ^ v7 (u * f) : ℕ) : ℤ) ∣ (u * f) at h1; rwa [hv'] at h1
                · obtain ⟨k, hk⟩ := set_q7_target (m := m) (j := v7 f) (by omega) hf0 rfl 0
                  exact ⟨1 + k * ((7 ^ (m - v7 f) : ℕ) : ℤ), not_dvd7_lambda (by omega) k,
                    Or.inl hk⟩
            obtain ⟨lam1, hlam1, hqf1⟩ := hstep1
            have hv13' : v7 (lam1 * d1 - lam1 * d3) = h := by
              rw [show lam1 * d1 - lam1 * d3 = lam1 * (d1 - d3) by ring]; unfold v7
              rw [pval_mul_coprime prime7 hlam1]; exact hv13
            have hv23' : v7 (lam1 * d2 - lam1 * d3) = h := by
              rw [show lam1 * d2 - lam1 * d3 = lam1 * (d2 - d3) by ring]; unfold v7
              rw [pval_mul_coprime prime7 hlam1]; exact hv23
            have hr3' : r7 (lam1 * d1 - lam1 * d3) = 3 * r7 (lam1 * d2 - lam1 * d3) := by
              rw [show lam1 * d1 - lam1 * d3 = lam1 * (d1 - d3) by ring,
                show lam1 * d2 - lam1 * d3 = lam1 * (d2 - d3) by ring]
              unfold r7; rw [rval_mul_coprime prime7 hlam1, rval_mul_coprime prime7 hlam1]
              change (lam1 : ZMod 7) * r7 (d1 - d3) = 3 * ((lam1 : ZMod 7) * r7 (d2 - d3)); rw [hr3]
              ring
            obtain ⟨k2, hq13_2, s1, h2, h1, h3⟩ := lemma9_r3 (m := m)
              (b1 := lam1 * d2) (b2 := lam1 * d1) (b3 := lam1 * d3)
              (by
                rw [show lam1 * d1 - lam1 * d3 = lam1 * (d1 - d3) by ring]
                exact mul_ne_zero (ne_zero_of_not_dvd7 hlam1) (sub_ne_zero.mpr hd13))
              (by omega) (by omega) hr3'
            set lam2 : ℤ := 1 + k2 * ((7 ^ (m - v7 (lam1 * d2 - lam1 * d3)) : ℕ) : ℤ)
            have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda (by omega) k2
            set lam := lam2 * lam1
            have hlam : ¬ (7 : ℤ) ∣ lam := not_dvd7_mul hlam2 hlam1
            have hq45s_0156 : q7 m (lam * e45s) = 0 ∨ q7 m (lam * e45s) = 1 ∨
                q7 m (lam * e45s) = 5 ∨ q7 m (lam * e45s) = 6 := by
              have hqf2 : q7 m (lam * f) = q7 m (lam1 * f) := by
                by_cases hf0 : f = 0
                · simp [hf0]
                · have hvf_gt : h < v7 f := by
                    rw [← hv45s]; exact v7_sub_gt_of_eq_r7 (by omega) hr45s (sub_ne_zero.mp hf0)
                  have hv' : v7 (lam1 * f) = v7 f := by
                    unfold v7; exact pval_mul_coprime prime7 hlam1
                  have hd : ((7 ^ (v7 (lam1 * d2 - lam1 * d3) + 1) : ℕ) : ℤ) ∣ (lam1 * f) :=
                    (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) hf0)).mp
                      (by change v7 (lam1 * d2 - lam1 * d3) + 1 ≤ v7 (lam1 * f); omega)
                  rw [mul_assoc]; exact qval_mul_lambda_gt (by omega) k2 hd
              have hq13' : q7 m (lam * (d1 - d3)) = 0 ∨ q7 m (lam * (d1 - d3)) = 5 ∨
                q7 m (lam * (d1 - d3)) = 6 := by
                simpa [lam, mul_sub, mul_assoc] using hq13_2
              rcases hqf1 with h0 | ⟨h1f, hdvd⟩
              · have ha :=
                  qval_add_carry (p := 7) (m := m) (by norm_num) (lam * (d1 - d3)) (lam * f)
                rw [show lam * (d1 - d3) + lam * f = lam * e45s by dsimp [f]; ring] at ha
                change q7 m (lam * e45s) = q7 m (lam * (d1 - d3)) + q7 m (lam * f) ∨
                  q7 m (lam * e45s) = q7 m (lam * (d1 - d3)) + q7 m (lam * f) + 1 at ha
                rw [hqf2, h0] at ha
                rcases hq13' with hq | hq | hq <;> rcases ha with h0' | h0' <;> rw [h0', hq] <;>
                  decide
              · have hd2 : ((7 ^ m : ℕ) : ℤ) ∣ (lam * f) := by
                  rw [show lam * f = lam2 * (lam1 * f) by dsimp [lam]; ring]
                  exact dvd_mul_of_dvd_right hdvd lam2
                have ha :=
                  qval_add_of_dvd (p := 7) (m := m) (by norm_num) (x := lam * (d1 - d3)) hd2
                rw [show lam * (d1 - d3) + lam * f = lam * e45s by dsimp [f]; ring] at ha
                change q7 m (lam * e45s) = q7 m (lam * (d1 - d3)) + q7 m (lam * f) at ha
                rw [hqf2, h1f] at ha
                rcases hq13' with hq | hq | hq <;> rw [ha, hq] <;> decide
            have hq45_0156 : q7 m (lam * e45) = 0 ∨ q7 m (lam * e45) = 1 ∨
                q7 m (lam * e45) = 5 ∨ q7 m (lam * e45) = 6 := by
              dsimp [e45s] at hq45s_0156
              split_ifs at hq45s_0156
              · exact hq45s_0156
              · have hnd_e : ¬ ((7 ^ m : ℕ) : ℤ) ∣ (lam * e45) := by
                  intro hd
                  have hle :=
                    (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam) he45_0)).mpr hd
                  have hv' : v7 (lam * e45) = h := by
                    unfold v7; rw [pval_mul_coprime prime7 hlam]; exact hv45_eq
                  change m ≤ v7 (lam * e45) at hle; omega
                rw [mul_neg, q7_neg_of_not_dvd m hnd_e] at hq45s_0156
                have hc : ∀ z : ZMod 7, (-z - 1 = 0 ∨ -z - 1 = 1 ∨ -z - 1 = 5 ∨ -z - 1 = 6) →
                    z = 0 ∨ z = 1 ∨ z = 5 ∨ z = 6 := by decide
                exact hc _ hq45s_0156
            refine finish_33 lam hlam ⟨s1, fun x hx => ?_⟩ hq45_0156
            rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx0 | hx0 | hx0 <;> (rw [hx0]; dsimp [lam]; rw [mul_assoc])
            · exact h1
            · exact h2
            · exact h3
    · have hheq : h = m := by omega
      subst hheq
      obtain ⟨u, hu7, hq23⟩ := set_q7_top (m := h) (sub_ne_zero.mpr hd23) hv23 (t := 1) (by decide)
      have hdvd23 : ((7 ^ h : ℕ) : ℤ) ∣ (u * (d2 - d3)) := by
        have h1 := pval_dvd (p := 7) (d2 - d3); change ((7 ^ v7 (d2 - d3) : ℕ) : ℤ) ∣ _ at h1
        rw [hv23] at h1; exact dvd_mul_of_dvd_right h1 u
      have hdvd13 : ((7 ^ h : ℕ) : ℤ) ∣ (u * (d1 - d3)) := by
        have h1 := pval_dvd (p := 7) (d1 - d3); change ((7 ^ v7 (d1 - d3) : ℕ) : ℤ) ∣ _ at h1
        rw [hv13] at h1; exact dvd_mul_of_dvd_right h1 u
      have hq_u : ∀ c : ZMod 7, r7 (d1 - d3) = c * r7 (d2 - d3) → q7 h (u * (d1 - d3)) = c := by
        intro c hrc
        have hv1 : v7 (u * (d1 - d3)) = h := by
          unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hv13
        have hv2 : v7 (u * (d2 - d3)) = h := by
          unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hv23
        have hq1 : q7 h (u * (d1 - d3)) = (u : ZMod 7) * r7 (d1 - d3) := by
          unfold q7; rw [qval_eq_rval_top (by norm_num) hv1, rval_mul_coprime prime7 hu7]; rfl
        have hq2 : q7 h (u * (d2 - d3)) = (u : ZMod 7) * r7 (d2 - d3) := by
          unfold q7; rw [qval_eq_rval_top (by norm_num) hv2, rval_mul_coprime prime7 hu7]; rfl
        rw [hq1, hrc, ← mul_assoc, mul_comm (u : ZMod 7) c, mul_assoc, ← hq2, hq23, mul_one]
      have hq_step : ∀ (lam : ℤ) (y : ℤ), ((7 ^ h : ℕ) : ℤ) ∣ (u * (y - d3)) →
          q7 h ((lam * u) * y) = q7 h ((lam * u) * d3) + q7 h (lam * (u * (y - d3))) := by
        intro lam y hdy
        have hd' : ((7 ^ h : ℕ) : ℤ) ∣ (lam * (u * (y - d3))) := dvd_mul_of_dvd_right hdy lam
        have ha := qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := (lam * u) * d3) hd'
        rw [show (lam * u) * d3 + lam * (u * (y - d3)) = (lam * u) * y by ring] at ha
        exact ha
      rcases hrel with hr2 | ⟨hr3, hrs⟩
      · have hq13 : q7 h (u * (d1 - d3)) = 2 := hq_u 2 hr2
        by_cases hv45_lt : v7 e45 < h
        · have hv45' : v7 (u * e45) = v7 e45 := by unfold v7; exact pval_mul_coprime prime7 hu7
          obtain ⟨k2, hk2⟩ := set_q7_target (m := h) (j := v7 e45) hv45_lt
            (mul_ne_zero (ne_zero_of_not_dvd7 hu7) he45_0) hv45' 0
          set lam2 : ℤ := 1 + k2 * ((7 ^ (h - v7 e45) : ℕ) : ℤ)
          have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda hv45_lt k2
          have hfix : ∀ z : ℤ, ((7 ^ h : ℕ) : ℤ) ∣ z → q7 h (lam2 * z) = q7 h z := fun z hz =>
            qval_mul_lambda_gt hv45_lt k2
              (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 (by omega))) hz)
          set s1 := q7 h ((lam2 * u) * d3)
          refine finish_33 (lam2 * u) (not_dvd7_mul hlam2 hu7) ⟨s1, fun x hx => ?_⟩
            (Or.inl (by rw [mul_assoc]; exact hk2))
          rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
          · rw [hq_step lam2 d1 hdvd13, hfix _ hdvd13, hq13]; simp [s1]
          · rw [hq_step lam2 d2 hdvd23, hfix _ hdvd23, hq23]; simp [s1]
          · simp [s1]
        · have hv45_m : v7 (u * e45) = h := by
            unfold v7; rw [pval_mul_coprime prime7 hu7]; change v7 e45 = h; omega
          have hdvd45 : ((7 ^ h : ℕ) : ℤ) ∣ (u * e45) := by
            have h1 := pval_dvd (p := 7) (u * e45); change ((7 ^ v7 (u * e45) : ℕ) : ℤ) ∣ _ at h1
            rwa [hv45_m] at h1
          by_cases h0156 : q7 h (u * e45) = 0 ∨ q7 h (u * e45) = 1 ∨ q7 h (u * e45) = 2 ∨
              q7 h (u * e45) = 5 ∨ q7 h (u * e45) = 6
          · by_cases h2 : q7 h (u * e45) = 2
            · set s1 := q7 h (u * d3)
              set c := q7 h (u * d5)
              have hq4 : q7 h (u * d4) = c + 2 := by
                have ha := qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := u * d5) hdvd45
                rw [show u * d5 + u * e45 = u * d4 by dsimp [e45]; ring] at ha
                change q7 h (u * d4) = c + q7 h (u * e45) at ha; rw [ha, h2]
              refine good5_mul_shift (by omega) hu7 ?_ (shift7_L3_3 s1 c).2
              intro x hx
              rcases Finset.mem_insert.mp hx with hx4 | hx'
              · rw [hx4]; exact ⟨hd4.1, Or.inr (Or.inr ⟨hd4.2, by rw [hq4]; simp⟩)⟩
              · rcases Finset.mem_insert.mp hx' with hx5 | hxC
                · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inr ⟨hd5.2, by simp [c]⟩)⟩
                · refine ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, ?_⟩⟩
                  rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
                  rcases hxC with hx0 | hx0 | hx0 <;> rw [hx0]
                  · have := hq_step 1 d1 hdvd13; simp only [one_mul] at this; rw [this, hq13]
                    simp [s1]
                  · have := hq_step 1 d2 hdvd23; simp only [one_mul] at this; rw [this, hq23]
                    simp [s1]
                  · simp [s1]
            · set s1 := q7 h (u * d3)
              refine finish_33 u hu7 ⟨s1, fun x hx => ?_⟩ (by tauto)
              rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
              · have := hq_step 1 d1 hdvd13; simp only [one_mul] at this; rw [this, hq13]; simp [s1]
              · have := hq_step 1 d2 hdvd23; simp only [one_mul] at this; rw [this, hq23]; simp [s1]
              · simp [s1]
          · have h34 : q7 h (u * e45) = 3 ∨ q7 h (u * e45) = 4 := by
              have hc : ∀ z : ZMod 7, ¬ (z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 5 ∨ z = 6) → z = 3 ∨ z = 4 :=
                by decide
              exact hc _ h0156
            have solve_q4 : ∀ (p q : ℤ), ({p, q} : Finset ℤ) = {d4, d5} →
                ¬ (7 : ℤ) ∣ p → r7 p = 4 → ¬ (7 : ℤ) ∣ q → r7 q = 4 →
                ((7 ^ h : ℕ) : ℤ) ∣ (u * (p - q)) → q7 h (u * (p - q)) = 4 →
                Good5 h (insert d4 (insert d5 C1)) := by
              intro p q hpq hp7 hrp hq7 hrq hdpq hq4
              have hset_eq : insert d4 (insert d5 C1) = insert p (insert q C1) := by
                ext z; have hm : z ∈ ({p, q} : Finset ℤ) ↔ z ∈ ({d4, d5} : Finset ℤ) := by rw [hpq]
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
                constructor
                · rintro (h | h | h)
                  · rcases hm.mpr (Or.inl h) with h' | h' <;> simp [h']
                  · rcases hm.mpr (Or.inr h) with h' | h' <;> simp [h']
                  · exact Or.inr (Or.inr h)
                · rintro (h | h | h)
                  · rcases hm.mp (Or.inl h) with h' | h' <;> simp [h']
                  · rcases hm.mp (Or.inr h) with h' | h' <;> simp [h']
                  · exact Or.inr (Or.inr h)
              rw [hset_eq]
              by_cases hbad5 : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (u * p) - u * d3) ∧
                q7 h (2 * (u * p) - u * d3) = 5
              · have h2p_e : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (2 * (u * p)) - 2 * (u * d3)) := by
                  rw [show 2 * (2 * (u * p)) - 2 * (u * d3) = 2 * (2 * (u * p) - u * d3) by ring]
                  exact dvd_mul_of_dvd_right hbad5.1 2
                have h2p_q : q7 h (2 * (2 * (u * p)) - 2 * (u * d3)) = 3 := by
                  have ha :=
                    qval_add_of_dvd (p := 7) (m := h) (by norm_num)
                      (x := 2 * (u * p) - u * d3) hbad5.1
                  rw [show 2 * (2 * (u * p)) - 2 * (u * d3) =
                    (2 * (u * p) - u * d3) + (2 * (u * p) - u * d3) by ring]
                  change q7 h ((2 * (u * p) - u * d3) + (2 * (u * p) - u * d3)) = 3
                  change q7 h _ = q7 h _ + q7 h _ at ha; rw [ha, hbad5.2]; decide
                have hv7p : v7 (7 * (2 * (u * p))) = 1 := by
                  have hne2p : ¬ (7 : ℤ) ∣ (2 * (u * p)) :=
                    not_dvd7_mul (by omega) (not_dvd7_mul hu7 hp7)
                  have hv0 : v7 (2 * (u * p)) = 0 := v7_eq_zero_of_not_dvd hne2p
                  unfold v7
                  have h7 : pval 7 (7 : ℤ) = 1 := by
                    apply (pval_eq_iff prime7 (by norm_num)).mpr
                    exact ⟨⟨1, by norm_num⟩, fun ⟨t, ht⟩ => by omega⟩
                  rw [pval_mul (by norm_num) (ne_zero_of_not_dvd7 hne2p), h7]; unfold v7 at hv0
                  omega
                obtain ⟨k2, hk2⟩ := set_q7_target (m := h) (j := 1) (by omega)
                  (mul_ne_zero (by norm_num)
                    (ne_zero_of_not_dvd7 (not_dvd7_mul (by omega) (not_dvd7_mul hu7 hp7))))
                  hv7p 0
                set lam2 : ℤ := 1 + k2 * ((7 ^ (h - 1) : ℕ) : ℤ)
                have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda (by omega) k2
                have hfix : ∀ z : ℤ, ((7 ^ h : ℕ) : ℤ) ∣ z → q7 h (lam2 * z) = q7 h z := fun z hz =>
                  qval_mul_lambda_gt (by omega) k2
                    (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 hm)) hz)
                have het3 : et7 h (lam2 * (2 * (u * p))) (lam2 * (2 * (u * d3))) = 3 := by
                  have hd' : ((7 ^ h : ℕ) : ℤ) ∣
                    (2 * (lam2 * (2 * (u * p))) - lam2 * (2 * (u * d3))) := by
                    rw [show 2 * (lam2 * (2 * (u * p))) - lam2 * (2 * (u * d3)) =
                      lam2 * (2 * (2 * (u * p)) - 2 * (u * d3)) by ring]
                    exact dvd_mul_of_dvd_right h2p_e lam2
                  have he := et7_of_dvd_top (m := h) hd'
                  rw [show lam2 * (7 * (2 * (u * p))) = 7 * (lam2 * (2 * (u * p))) by ring] at hk2
                  have hc := (carry_from_q7_mul7 (m := h) (lam2 * (2 * (u * p)))).1 hk2
                  rw [he, hc.1, show 2 * (lam2 * (2 * (u * p))) - lam2 * (2 * (u * d3)) =
                    lam2 * (2 * (2 * (u * p)) - 2 * (u * d3)) by ring, hfix _ h2p_e, h2p_q]; simp
                set lam := lam2 * 2 * u
                have hlam : ¬ (7 : ℤ) ∣ lam := not_dvd7_mul (not_dvd7_mul hlam2 (by omega)) hu7
                set s1 := q7 h (lam * d3)
                set c := q7 h (lam * q)
                have hqp_eq : q7 h (lam * p) = c + 1 := by
                  have hd2 : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (u * (p - q))) := dvd_mul_of_dvd_right hdpq 2
                  have ha :=
                    qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := lam * q)
                      (dvd_mul_of_dvd_right hd2 lam2)
                  rw [show lam * q + lam2 * (2 * (u * (p - q))) =
                    lam * p by dsimp [lam]; ring] at ha
                  change q7 h (lam * p) = c + q7 h (lam2 * (2 * (u * (p - q)))) at ha
                  rw [ha, hfix _ hd2]
                  have h2 := qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := u * (p - q)) hdpq
                  rw [show 2 * (u * (p - q)) = u * (p - q) + u * (p - q) by ring]
                  change c + q7 h (u * (p - q) + u * (p - q)) = c + 1
                  change q7 h _ = q7 h _ + q7 h _ at h2
                  rw [h2, hq4, show (4 : ZMod 7) + 4 = 1 by decide]
                have het3' : 2 * (c + 1) - s1 = 3 := by
                  rw [← hqp_eq]; simpa [et7, lam, s1, mul_assoc] using het3
                refine good5_mul_shift (by omega) hlam ?_ (shift7_65_hm_x2 s1 c het3')
                have hq2_add : ∀ y : ℤ, ((7 ^ h : ℕ) : ℤ) ∣ (u * (y - d3)) →
                    q7 h (lam * y) = s1 + 2 * q7 h (u * (y - d3)) := by
                  intro y hdy
                  have hd2 : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (u * (y - d3))) := dvd_mul_of_dvd_right hdy 2
                  have ha :=
                    qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := lam * d3)
                      (dvd_mul_of_dvd_right hd2 lam2)
                  rw [show lam * d3 + lam2 * (2 * (u * (y - d3))) =
                    lam * y by dsimp [lam]; ring] at ha
                  change q7 h (lam * y) = s1 + q7 h (lam2 * (2 * (u * (y - d3)))) at ha
                  rw [ha, hfix _ hd2]
                  have h2 := qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := u * (y - d3)) hdy
                  rw [show 2 * (u * (y - d3)) = u * (y - d3) + u * (y - d3) by ring]
                  change s1 + q7 h (u * (y - d3) + u * (y - d3)) = s1 + 2 * q7 h (u * (y - d3))
                  change q7 h _ = q7 h _ + q7 h _ at h2; rw [h2]; ring
                intro x hx
                rcases Finset.mem_insert.mp hx with hxp | hx'
                · rw [hxp]; exact ⟨hp7, Or.inr (Or.inr ⟨hrp, by rw [hqp_eq]; simp⟩)⟩
                · rcases Finset.mem_insert.mp hx' with hxq | hxC
                  · rw [hxq]; exact ⟨hq7, Or.inr (Or.inr ⟨hrq, by simp [c]⟩)⟩
                  · refine ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, ?_⟩⟩
                    rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
                    rcases hxC with hx0 | hx0 | hx0 <;> rw [hx0]
                    · rw [hq2_add d1 hdvd13, hq13, show (2 : ZMod 7) * 2 = 4 by decide]; simp
                    · rw [hq2_add d2 hdvd23, hq23]; simp
                    · simp [s1]
              · obtain ⟨lam2, hlam2, het, hfix⟩ :=
                  lemma7_avoid (m := h) hm (x := u * p) (y := u * d3)
                  (not_dvd7_mul hu7 hp7) ({4, 5} : Finset (ZMod 7)) ⟨1, by decide⟩ (fun htop => by
                    have hne5 : q7 h (2 * (u * p) - u * d3) ≠ 5 := fun h5 => hbad5 ⟨htop, h5⟩
                    by_cases h4 : q7 h (2 * (u * p) - u * d3) = 4
                    · right; rw [h4]; decide
                    · left; simp [h4, hne5])
                set s1 := q7 h ((lam2 * u) * d3)
                set c := q7 h ((lam2 * u) * q)
                have hqp_eq : q7 h ((lam2 * u) * p) = c + 4 := by
                  have ha :=
                    qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := (lam2 * u) * q)
                      (dvd_mul_of_dvd_right hdpq lam2)
                  rw [show (lam2 * u) * q + lam2 * (u * (p - q)) = (lam2 * u) * p by ring] at ha
                  change q7 h ((lam2 * u) * p) = c + q7 h (lam2 * (u * (p - q))) at ha
                  rw [ha, hfix _ hdpq, hq4]
                have het' : 2 * (c + 4) - s1 ≠ 4 ∧ 2 * (c + 4) - s1 ≠ 5 := by
                  rw [← hqp_eq]
                  exact ⟨fun h0 => het (by simpa [et7, s1, mul_assoc] using Or.inl h0),
                         fun h0 => het (by simpa [et7, s1, mul_assoc] using Or.inr h0)⟩
                refine good5_mul_shift (by omega) (not_dvd7_mul hlam2 hu7) ?_
                  (shift7_65_hm s1 c het')
                intro x hx
                rcases Finset.mem_insert.mp hx with hxp | hx'
                · rw [hxp]; exact ⟨hp7, Or.inr (Or.inr ⟨hrp, by rw [hqp_eq]; simp⟩)⟩
                · rcases Finset.mem_insert.mp hx' with hxq | hxC
                  · rw [hxq]; exact ⟨hq7, Or.inr (Or.inr ⟨hrq, by simp [c]⟩)⟩
                  · refine ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, ?_⟩⟩
                    rw [hC1_d] at hxC; simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
                    rcases hxC with hx0 | hx0 | hx0 <;> rw [hx0]
                    · rw [hq_step lam2 d1 hdvd13, hfix _ hdvd13, hq13]; simp [s1]
                    · rw [hq_step lam2 d2 hdvd23, hfix _ hdvd23, hq23]; simp [s1]
                    · simp [s1]
            rcases h34 with h3 | h4
            · refine solve_q4 d5 d4 (Finset.pair_comm d5 d4)
                hd5.1 hd5.2 hd4.1 hd4.2 ?_ ?_
              · rw [show u * (d5 - d4) = -(u * e45) by dsimp [e45]; ring]; exact hdvd45.neg_right
              · rw [show u * (d5 - d4) = -(u * e45) by dsimp [e45]; ring, q7_neg_of_dvd h hdvd45,
                  h3]
                decide
            · exact solve_q4 d4 d5 rfl hd4.1 hd4.2 hd5.1 hd5.2 hdvd45 h4
      · have hq13 : q7 h (u * (d1 - d3)) = 3 := hq_u 3 hr3
        by_cases hv45_lt : v7 e45 < h
        · have hv45' : v7 (u * e45) = v7 e45 := by unfold v7; exact pval_mul_coprime prime7 hu7
          obtain ⟨k2, hk2⟩ := set_q7_target (m := h) (j := v7 e45) hv45_lt
            (mul_ne_zero (ne_zero_of_not_dvd7 hu7) he45_0) hv45' 0
          set lam2 : ℤ := 1 + k2 * ((7 ^ (h - v7 e45) : ℕ) : ℤ)
          have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda hv45_lt k2
          have hfix : ∀ z : ℤ, ((7 ^ h : ℕ) : ℤ) ∣ z → q7 h (lam2 * z) = q7 h z := fun z hz =>
            qval_mul_lambda_gt hv45_lt k2
              (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 (by omega))) hz)
          set s1 := q7 h ((lam2 * u) * d3)
          refine finish_42 (lam2 * u) (not_dvd7_mul hlam2 hu7) ⟨s1, fun x hx => ?_⟩
            (Or.inl (by rw [mul_assoc]; exact hk2))
          rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
          · rw [hq_step lam2 d1 hdvd13, hfix _ hdvd13, hq13]; simp [s1]
          · rw [hq_step lam2 d2 hdvd23, hfix _ hdvd23, hq23]; simp [s1]
          · simp [s1]
        · have hv45_eq : v7 e45 = h := by omega
          have hrs_m : r7 (d1 - d3) = 3 * r7 e45 ∨ r7 (d1 - d3) = -(3 * r7 e45) := by
            dsimp [s] at hrs; simp [hv45_eq] at hrs; exact hrs
          have hr23_e45 : r7 (d2 - d3) = r7 e45 ∨ r7 (d2 - d3) = -r7 e45 := by
            have h3 : (3 : ZMod 7) * (r7 (d2 - d3) - r7 e45) = 0 ∨
              (3 : ZMod 7) * (r7 (d2 - d3) + r7 e45) = 0 := by
              rcases hrs_m with hs | hs
              · left; linear_combination -hr3 + hs
              · right; linear_combination -hr3 + hs
            have : Fact (Nat.Prime 7) := ⟨prime7⟩
            rcases h3 with h0 | h0
            · left; have := (mul_eq_zero.mp h0).resolve_left zmod7_three_ne_zero
              linear_combination this
            · right; have := (mul_eq_zero.mp h0).resolve_left zmod7_three_ne_zero
              linear_combination this
          have hv45_u : v7 (u * e45) = h := by
            unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hv45_eq
          have hdvd45 : ((7 ^ h : ℕ) : ℤ) ∣ (u * e45) := by
            have h1 := pval_dvd (p := 7) (u * e45); change ((7 ^ v7 (u * e45) : ℕ) : ℤ) ∣ _ at h1
            rwa [hv45_u] at h1
          have hq45 : q7 h (u * e45) = 1 ∨ q7 h (u * e45) = 6 := by
            have hv2 : v7 (u * (d2 - d3)) = h := by
              unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hv23
            have hq1 : q7 h (u * e45) = (u : ZMod 7) * r7 e45 := by
              unfold q7; rw [qval_eq_rval_top (by norm_num) hv45_u, rval_mul_coprime prime7 hu7]
              rfl
            have hq2 : q7 h (u * (d2 - d3)) = (u : ZMod 7) * r7 (d2 - d3) := by
              unfold q7; rw [qval_eq_rval_top (by norm_num) hv2, rval_mul_coprime prime7 hu7]; rfl
            rcases hr23_e45 with hr | hr
            · left; rw [hq1, ← hr, ← hq2, hq23]
            · right; rw [hq1, show r7 e45 = -r7 (d2 - d3) by linear_combination hr]
              have : (u : ZMod 7) * -r7 (d2 - d3) = -((u : ZMod 7) * r7 (d2 - d3)) := by ring
              rw [this, ← hq2, hq23]; decide
          set s1 := q7 h (u * d3)
          have hC1_in : ∀ x ∈ C1, q7 h (u * x) ∈ ({s1, s1 + 1, s1 + 2, s1 + 3} : Finset (ZMod 7)) :=
            by
            intro x hx; rw [hC1_d] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx0 | hx0 | hx0 <;> rw [hx0]
            · have := hq_step 1 d1 hdvd13; simp only [one_mul] at this; rw [this, hq13]; simp [s1]
            · have := hq_step 1 d2 hdvd23; simp only [one_mul] at this; rw [this, hq23]; simp [s1]
            · simp [s1]
          rcases hq45 with h1 | h6
          · set s4 := q7 h (u * d5)
            refine good5_mul_shift (by omega) hu7 ?_ (shift7_L4_0_2 s1 s4)
            intro x hx
            rcases Finset.mem_insert.mp hx with hx4 | hx'
            · rw [hx4]; refine ⟨hd4.1, Or.inr (Or.inr ⟨hd4.2, ?_⟩)⟩
              have ha := qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := u * d5) hdvd45
              rw [show u * d5 + u * e45 = u * d4 by dsimp [e45]; ring] at ha
              change q7 h (u * d4) = s4 + q7 h (u * e45) at ha; rw [ha, h1]; simp
            · rcases Finset.mem_insert.mp hx' with hx5 | hxC
              · rw [hx5]; exact ⟨hd5.1, Or.inr (Or.inr ⟨hd5.2, by simp [s4]⟩)⟩
              · exact ⟨(hC1 x hxC).1, Or.inl ⟨(hC1 x hxC).2, hC1_in x hxC⟩⟩
          · exact finish_42 u hu7 ⟨s1, hC1_in⟩ (Or.inr h6)

lemma sec6_case6 {m : ℕ} (hm : 2 ≤ m) {d1 d2 d3 d4 d5 : ℤ}
    (h12 : d1 ≠ d2) (h34 : d3 ≠ d4)
    (hd1 : ¬ (7 : ℤ) ∣ d1 ∧ r7 d1 = 1) (hd2 : ¬ (7 : ℤ) ∣ d2 ∧ r7 d2 = 1)
    (hd3 : ¬ (7 : ℤ) ∣ d3 ∧ r7 d3 = 2) (hd4 : ¬ (7 : ℤ) ∣ d4 ∧ r7 d4 = 2)
    (hd5 : ¬ (7 : ℤ) ∣ d5 ∧ r7 d5 = 4)
    (hnd12 : ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (d1 - d2))
    (hnd34 : ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (d3 - d4)) :
    Good5 m {d1, d2, d3, d4, d5} := by
  have solve_norm : ∀ (a1 a2 a3 a4 : ℤ),
      ({a1, a2} : Finset ℤ) = {d1, d2} → ({a3, a4} : Finset ℤ) = {d3, d4} →
      a1 ≠ a2 → a3 ≠ a4 →
      (¬ (7 : ℤ) ∣ a1 ∧ r7 a1 = 1) → (¬ (7 : ℤ) ∣ a2 ∧ r7 a2 = 1) →
      (¬ (7 : ℤ) ∣ a3 ∧ r7 a3 = 2) → (¬ (7 : ℤ) ∣ a4 ∧ r7 a4 = 2) →
      ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (a1 - a2) → ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (a3 - a4) →
      (r7 (a1 - a2) = 1 ∨ r7 (a1 - a2) = 2 ∨ r7 (a1 - a2) = 4) →
      (r7 (a3 - a4) = 1 ∨ r7 (a3 - a4) = 2 ∨ r7 (a3 - a4) = 4) →
      Good5 m {d1, d2, d3, d4, d5} := by
    intro a1 a2 a3 a4 hs12 hs34 ha12 ha34 ha1 ha2 ha3 ha4 hnd_a hnd_b hr12 hr34
    have hset : ({d1, d2, d3, d4, d5} : Finset ℤ) = {a1, a2, a3, a4, d5} := by
      ext z
      have h1 : z ∈ ({a1, a2} : Finset ℤ) ↔ z ∈ ({d1, d2} : Finset ℤ) := by rw [hs12]
      have h2 : z ∈ ({a3, a4} : Finset ℤ) ↔ z ∈ ({d3, d4} : Finset ℤ) := by rw [hs34]
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
      constructor
      · rintro (h | h | h | h | h)
        · rcases h1.mpr (Or.inl h) with h' | h' <;> simp [h']
        · rcases h1.mpr (Or.inr h) with h' | h' <;> simp [h']
        · rcases h2.mpr (Or.inl h) with h' | h' <;> simp [h']
        · rcases h2.mpr (Or.inr h) with h' | h' <;> simp [h']
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | h | h | h | h)
        · rcases h1.mp (Or.inl h) with h' | h' <;> simp [h']
        · rcases h1.mp (Or.inr h) with h' | h' <;> simp [h']
        · rcases h2.mp (Or.inl h) with h' | h' <;> simp [h']
        · rcases h2.mp (Or.inr h) with h' | h' <;> simp [h']
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    rw [hset]
    set e12 : ℤ := a1 - a2
    set e34 : ℤ := a3 - a4
    have he12_0 : e12 ≠ 0 := sub_ne_zero.mpr ha12
    have he34_0 : e34 ≠ 0 := sub_ne_zero.mpr ha34
    have hv12_le : v7 e12 ≤ m := v7_le_m_of_not_dvd hnd_a
    have hv34_le : v7 e34 ≤ m := v7_le_m_of_not_dvd hnd_b
    have finish_221 : ∀ (lam : ℤ), ¬ (7 : ℤ) ∣ lam →
        (∃ s1 : ZMod 7, q7 m (lam * a1) ∈ ({s1, s1 + 1} : Finset (ZMod 7)) ∧
          q7 m (lam * a2) ∈ ({s1, s1 + 1} : Finset (ZMod 7))) →
        (∃ s2 : ZMod 7, q7 m (lam * a3) ∈ ({s2, s2 + 1} : Finset (ZMod 7)) ∧
          q7 m (lam * a4) ∈ ({s2, s2 + 1} : Finset (ZMod 7))) →
        Good5 m {a1, a2, a3, a4, d5} := by
      intro lam hlam ⟨s1, h1, h2⟩ ⟨s2, h3, h4⟩
      refine good5_mul_shift (by omega) hlam ?_ (shift7_L2_2_1 s1 s2 (q7 m (lam * d5)))
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx0 | hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
      · exact ⟨ha1.1, Or.inl ⟨ha1.2, h1⟩⟩
      · exact ⟨ha2.1, Or.inl ⟨ha2.2, h2⟩⟩
      · exact ⟨ha3.1, Or.inr (Or.inl ⟨ha3.2, h3⟩)⟩
      · exact ⟨ha4.1, Or.inr (Or.inl ⟨ha4.2, h4⟩)⟩
      · exact ⟨hd5.1, Or.inr (Or.inr ⟨hd5.2, by simp⟩)⟩
    have arc2_of_top_or_06 : ∀ (lam x y : ℤ),
        (q7 m (lam * (x - y)) = 0 ∨ q7 m (lam * (x - y)) = 6 ∨
          (q7 m (lam * (x - y)) = 1 ∧ ((7 ^ m : ℕ) : ℤ) ∣ (lam * (x - y)))) →
        ∃ s0 : ZMod 7, q7 m (lam * x) ∈ ({s0, s0 + 1} : Finset (ZMod 7)) ∧
          q7 m (lam * y) ∈ ({s0, s0 + 1} : Finset (ZMod 7)) := by
      intro lam x y hq
      rcases hq with h0 | h6 | ⟨h1, hd⟩
      · exact arc2_of_q7_diff_06
          (Or.inl (by rw [show lam * x - lam * y = lam * (x - y) by ring]; exact h0))
      · exact arc2_of_q7_diff_06
          (Or.inr (by rw [show lam * x - lam * y = lam * (x - y) by ring]; exact h6))
      · have ha := qval_add_of_dvd (p := 7) (m := m) (by norm_num) (x := lam * y) hd
        rw [show lam * y + lam * (x - y) = lam * x by ring] at ha
        change q7 m (lam * x) = q7 m (lam * y) + q7 m (lam * (x - y)) at ha
        rw [h1] at ha
        exact ⟨q7 m (lam * y), by rw [ha]; simp, by simp⟩
    by_cases hveq : v7 e12 = v7 e34
    · set h := v7 e12
      by_cases hreq : r7 e12 = r7 e34
      · by_cases hhm : h = m
        · obtain ⟨u, hu7, hq12⟩ := set_q7_top he12_0 hhm (t := 1) (by decide)
          have hq34 : q7 m (u * e34) = 1 := by
            have hv1 : v7 (u * e12) = m := by unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hhm
            have hv2 : v7 (u * e34) = m := by
              unfold v7; rw [pval_mul_coprime prime7 hu7]; change v7 e34 = m; omega
            unfold q7 at hq12 ⊢
            rw [qval_eq_rval_top (by norm_num) hv1, rval_mul_coprime prime7 hu7] at hq12
            rw [qval_eq_rval_top (by norm_num) hv2, rval_mul_coprime prime7 hu7]
            change (u : ZMod 7) * r7 e34 = 1; rw [← hreq]; exact hq12
          have hd12 : ((7 ^ m : ℕ) : ℤ) ∣ (u * e12) := by
            have h1 := pval_dvd (p := 7) (u * e12); change ((7 ^ v7 (u * e12) : ℕ) : ℤ) ∣ _ at h1
            have hv1 : v7 (u * e12) = m := by unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hhm
            rwa [hv1] at h1
          have hd34 : ((7 ^ m : ℕ) : ℤ) ∣ (u * e34) := by
            have h1 := pval_dvd (p := 7) (u * e34); change ((7 ^ v7 (u * e34) : ℕ) : ℤ) ∣ _ at h1
            have hv2 : v7 (u * e34) = m := by
              unfold v7; rw [pval_mul_coprime prime7 hu7]; change v7 e34 = m; omega
            rwa [hv2] at h1
          exact finish_221 u hu7 (arc2_of_top_or_06 u a1 a2 (Or.inr (Or.inr ⟨hq12, hd12⟩)))
            (arc2_of_top_or_06 u a3 a4 (Or.inr (Or.inr ⟨hq34, hd34⟩)))
        · have hlt : h < m := by omega
          set f := e12 - e34
          by_cases hNf : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ f
          · obtain ⟨k, hk⟩ := set_q7_target (m := m) (j := h) hlt he34_0 hveq.symm 0
            set lam := 1 + k * ((7 ^ (m - h) : ℕ) : ℤ)
            have hlam : ¬ (7 : ℤ) ∣ lam := not_dvd7_lambda hlt k
            have hq12 : q7 m (lam * e12) = 0 := by
              have hcongr : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (lam * e34 - lam * e12) := by
                rw [show lam * e34 - lam * e12 = -(lam * f) by dsimp [f]; ring]
                exact (dvd_mul_of_dvd_right hNf lam).neg_right
              have hmod : (lam * e12) % ((7 ^ (m + 1) : ℕ) : ℤ) =
                (lam * e34) % ((7 ^ (m + 1) : ℕ) : ℤ) :=
                Int.ModEq.eq (Int.modEq_iff_dvd.mpr hcongr)
              unfold q7; rw [qval_eq_of_mod_eq hmod]; exact hk
            exact finish_221 lam hlam (arc2_of_top_or_06 lam a1 a2 (Or.inl hq12))
              (arc2_of_top_or_06 lam a3 a4 (Or.inl hk))
          · have hf0 : f ≠ 0 := fun h0 => hNf (h0 ▸ dvd_zero _)
            have hvf_le : v7 f ≤ m := v7_le_m_of_not_dvd hNf
            have hvf_gt : h < v7 f := v7_sub_gt_of_eq_r7 hveq hreq (sub_ne_zero.mp hf0)
            obtain ⟨lam1, hlam1, hqf1, _⟩ :=
              set_q7_le_m (m := m) hf0 hvf_le (t := 6) (fun _ => by decide)
            have hv34' : v7 (lam1 * e34) = h := by
              unfold v7; rw [pval_mul_coprime prime7 hlam1]; exact hveq.symm
            obtain ⟨k2, hk2⟩ := set_q7_target (m := m) (j := h) hlt
              (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) he34_0) hv34' 0
            set lam2 := 1 + k2 * ((7 ^ (m - h) : ℕ) : ℤ)
            have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda hlt k2
            have hdf : ((7 ^ (h + 1) : ℕ) : ℤ) ∣ (lam1 * f) := by
              have hv' : v7 (lam1 * f) = v7 f := by unfold v7; exact pval_mul_coprime prime7 hlam1
              exact (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) hf0)).mp
                (by change h + 1 ≤ v7 (lam1 * f); omega)
            have hqf2 : q7 m ((lam2 * lam1) * f) = 6 := by
              rw [mul_assoc]; exact (qval_mul_lambda_gt hlt k2 hdf).trans hqf1
            have hq34 : q7 m ((lam2 * lam1) * e34) = 0 := by rw [mul_assoc]; exact hk2
            have hq12 : q7 m ((lam2 * lam1) * e12) = 0 ∨ q7 m ((lam2 * lam1) * e12) = 6 := by
              have ha :=
                qval_add_carry (p := 7) (m := m) (by norm_num) ((lam2 * lam1) * e34)
                  ((lam2 * lam1) * f)
              rw [show (lam2 * lam1) * e34 + (lam2 * lam1) * f =
                (lam2 * lam1) * e12 by dsimp [f]; ring] at ha
              change q7 m _ = q7 m ((lam2 * lam1) * e34) + q7 m ((lam2 * lam1) * f) ∨
                q7 m _ = q7 m ((lam2 * lam1) * e34) + q7 m ((lam2 * lam1) * f) + 1 at ha
              rw [hq34, hqf2] at ha
              rcases ha with h0 | h0 <;> rw [h0]
              · right; decide
              · left; decide
            exact finish_221 (lam2 * lam1) (not_dvd7_mul hlam2 hlam1)
              (arc2_of_top_or_06 _ a1 a2
                (by rcases hq12 with h0 | h6; exact Or.inl h0; exact Or.inr (Or.inl h6)))
              (arc2_of_top_or_06 _ a3 a4 (Or.inl hq34))
      · have h2rel : r7 e12 = 2 * r7 e34 ∨ r7 e34 = 2 * r7 e12 := by
          rcases hr12 with h1 | h1 | h1 <;> rcases hr34 with h2 | h2 | h2
          · exact (hreq (h1.trans h2.symm)).elim
          · right; rw [h1, h2]; decide
          · left; rw [h1, h2]; decide
          · left; rw [h1, h2]; decide
          · exact (hreq (h1.trans h2.symm)).elim
          · right; rw [h1, h2]; decide
          · right; rw [h1, h2]; decide
          · left; rw [h1, h2]; decide
          · exact (hreq (h1.trans h2.symm)).elim
        by_cases hlt : h < m
        · rcases h2rel with hr | hr
          · obtain ⟨lam, hlam, hq34, hq12, _, _⟩ :=
              lemma9_pair_r2 he34_0 hveq.symm (by rw [← hveq]; exact hlt) hr
            exact finish_221 lam hlam
              (arc2_of_top_or_06 lam a1 a2
                (by rcases hq12 with h0 | h6; exact Or.inl h0; exact Or.inr (Or.inl h6)))
              (arc2_of_top_or_06 lam a3 a4
                (by rcases hq34 with h0 | h6; exact Or.inl h0; exact Or.inr (Or.inl h6)))
          · obtain ⟨lam, hlam, hq12, hq34, _, _⟩ := lemma9_pair_r2 he12_0 hveq hlt hr
            exact finish_221 lam hlam
              (arc2_of_top_or_06 lam a1 a2
                (by rcases hq12 with h0 | h6; exact Or.inl h0; exact Or.inr (Or.inl h6)))
              (arc2_of_top_or_06 lam a3 a4
                (by rcases hq34 with h0 | h6; exact Or.inl h0; exact Or.inr (Or.inl h6)))
        · have hheq : h = m := by omega
          subst hheq
          rcases h2rel with hr | hr
          · obtain ⟨u, hu7, hq34⟩ := set_q7_top (m := h) he34_0 hveq.symm (t := 1) (by decide)
            have hdvd12 : ((7 ^ h : ℕ) : ℤ) ∣ (u * e12) := by
              have h1 := pval_dvd (p := 7) e12; change ((7 ^ v7 e12 : ℕ) : ℤ) ∣ e12 at h1
              exact dvd_mul_of_dvd_right h1 u
            have hdvd34 : ((7 ^ h : ℕ) : ℤ) ∣ (u * e34) := by
              have h1 := pval_dvd (p := 7) e34; change ((7 ^ v7 e34 : ℕ) : ℤ) ∣ e34 at h1
              rw [← hveq] at h1; exact dvd_mul_of_dvd_right h1 u
            have hq12 : q7 h (u * e12) = 2 := by
              have hv1 : v7 (u * e12) = h := by unfold v7; rw [pval_mul_coprime prime7 hu7]; rfl
              have hv2 : v7 (u * e34) = h := by
                unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hveq.symm
              have h1 : q7 h (u * e12) = (u : ZMod 7) * r7 e12 := by
                unfold q7; rw [qval_eq_rval_top (by norm_num) hv1, rval_mul_coprime prime7 hu7]; rfl
              have h2 : q7 h (u * e34) = (u : ZMod 7) * r7 e34 := by
                unfold q7; rw [qval_eq_rval_top (by norm_num) hv2, rval_mul_coprime prime7 hu7]; rfl
              rw [h1, hr, ← mul_assoc, mul_comm (u : ZMod 7) 2, mul_assoc, ← h2, hq34, mul_one]
            have finish_66a : ∀ (lam2 : ℤ), ¬ (7 : ℤ) ∣ lam2 →
                (∀ z : ℤ, ((7 ^ h : ℕ) : ℤ) ∣ z → q7 h (lam2 * z) = q7 h z) →
                (et7 h (lam2 * (u * a2)) (lam2 * (u * a4)),
                 et7 h (lam2 * (u * d5)) (lam2 * (u * a2))) ∉ badPairs66a →
                Good5 h {a1, a2, a3, a4, d5} := by
              intro lam2 hlam2 hfix hnb
              set s1 := q7 h ((lam2 * u) * a2)
              set b := q7 h ((lam2 * u) * a4)
              set c := q7 h ((lam2 * u) * d5)
              have hnb' : (2 * s1 - b, 2 * c - s1) ∉ badPairs66a := by
                simpa [et7, s1, b, c, mul_assoc] using hnb
              refine good5_mul_shift (by omega) (not_dvd7_mul hlam2 hu7) ?_ (shift7_66a s1 b c hnb')
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx0 | hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
              · refine ⟨ha1.1, Or.inl ⟨ha1.2, ?_⟩⟩
                have ha :=
                  qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := (lam2 * u) * a2)
                    (dvd_mul_of_dvd_right hdvd12 lam2)
                rw [show (lam2 * u) * a2 + lam2 * (u * e12) =
                  (lam2 * u) * a1 by dsimp [e12]; ring] at ha
                change q7 h ((lam2 * u) * a1) = s1 + q7 h (lam2 * (u * e12)) at ha
                rw [ha, hfix _ hdvd12, hq12]; simp
              · exact ⟨ha2.1, Or.inl ⟨ha2.2, by simp [s1]⟩⟩
              · refine ⟨ha3.1, Or.inr (Or.inl ⟨ha3.2, ?_⟩)⟩
                have ha :=
                  qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := (lam2 * u) * a4)
                    (dvd_mul_of_dvd_right hdvd34 lam2)
                rw [show (lam2 * u) * a4 + lam2 * (u * e34) =
                  (lam2 * u) * a3 by dsimp [e34]; ring] at ha
                change q7 h ((lam2 * u) * a3) = b + q7 h (lam2 * (u * e34)) at ha
                rw [ha, hfix _ hdvd34, hq34]; simp
              · exact ⟨ha4.1, Or.inr (Or.inl ⟨ha4.2, by simp [b]⟩)⟩
              · exact ⟨hd5.1, Or.inr (Or.inr ⟨hd5.2, by simp [c]⟩)⟩
            set e24' : ℤ := 2 * (u * a2) - u * a4
            set e52' : ℤ := 2 * (u * d5) - u * a2
            by_cases h24 : ((7 ^ h : ℕ) : ℤ) ∣ e24'
            · by_cases h52 : ((7 ^ h : ℕ) : ℤ) ∣ e52'
              · have haux := sec66a_both_aux
                simp only [List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at haux
                obtain ⟨e1, _, e2, _, hok⟩ :=
                  haux (q7 h e52') (mem_allZMod7 _) (q7 h e24') (mem_allZMod7 _)
                obtain ⟨lam2, hlam2, he1, he2, hfix⟩ :=
                  lemma7_pair_eq_m hm (x := u * d5) (y := u * a2) (z := u * a4)
                  (not_dvd7_mul hu7 hd5.1) h52 h24 e1 e2
                refine finish_66a lam2 hlam2 hfix ?_
                rw [he1, he2]
                intro hmem
                rw [List.contains_iff_mem.mpr hmem] at hok; cases hok
              · have he52'_0 : e52' ≠ 0 := fun h0 => h52 (h0 ▸ dvd_zero _)
                have hv52'_lt : v7 e52' < h := by
                  by_contra hge
                  exact h52 ((le_pval_iff prime7 he52'_0).mp (by change h ≤ v7 e52'; omega))
                have haux := sec66a_mid_aux
                simp only [List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at haux
                obtain ⟨a, _, ha_ok⟩ := haux (q7 h e24') (mem_allZMod7 _)
                obtain ⟨k2, hk2⟩ := set_q7_target hv52'_lt he52'_0 rfl a
                set lam2 : ℤ := 1 + k2 * ((7 ^ (h - v7 e52') : ℕ) : ℤ)
                have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda hv52'_lt k2
                have hfix : ∀ z : ℤ, ((7 ^ h : ℕ) : ℤ) ∣ z → q7 h (lam2 * z) = q7 h z := fun z hz =>
                  qval_mul_lambda_gt hv52'_lt k2
                    (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 7 (by omega))) hz)
                refine finish_66a lam2 hlam2 hfix ?_
                have hd24_2 : ((7 ^ h : ℕ) : ℤ) ∣ (2 * (lam2 * (u * a2)) - lam2 * (u * a4)) := by
                  rw [show 2 * (lam2 * (u * a2)) - lam2 * (u * a4) =
                    lam2 * e24' by dsimp [e24']; ring]
                  exact dvd_mul_of_dvd_right h24 lam2
                have het1 := et7_of_dvd_top (m := h) hd24_2
                rw [show 2 * (lam2 * (u * a2)) - lam2 * (u * a4) =
                  lam2 * e24' by dsimp [e24']; ring, hfix _ h24] at het1
                have hMpos : (0 : ℤ) < ((7 ^ h : ℕ) : ℤ) := by positivity
                set c : ℤ := (2 * ((lam2 * (u * a2)) % ((7 ^ h : ℕ) : ℤ))) / ((7 ^ h : ℕ) : ℤ)
                have hc0 : 0 ≤ c :=
                  Int.ediv_nonneg
                    (by have := Int.emod_nonneg (lam2 * (u * a2)) (ne_of_gt hMpos); omega)
                      (le_of_lt hMpos)
                have hc2 : c < 2 :=
                  (Int.ediv_lt_iff_lt_mul hMpos).mpr
                    (by have := Int.emod_lt_of_pos (lam2 * (u * a2)) hMpos; linarith)
                have hc01 : (c : ZMod 7) ∈ ([0, 1] : List (ZMod 7)) := by
                  have hc_or : c = 0 ∨ c = 1 := by omega
                  rcases hc_or with h0 | h0 <;> simp [h0]
                have het2 := et7_sub_q7 h (lam2 * (u * d5)) (lam2 * (u * a2))
                rw [show 2 * (lam2 * (u * d5)) - lam2 * (u * a2) =
                  lam2 * e52' by dsimp [e52']; ring, hk2] at het2
                have hd2_mem : ∃ d ∈ ([-1, 0, 1] : List (ZMod 7)),
                  et7 h (lam2 * (u * d5)) (lam2 * (u * a2)) = a + d := by
                  rcases het2 with h0 | h0 | h0
                  · exact ⟨0, by simp, by rw [h0]; ring⟩
                  · exact ⟨-1, by simp, by rw [h0]; ring⟩
                  · exact ⟨1, by simp, h0⟩
                obtain ⟨d, hd_mem, hd_eq⟩ := hd2_mem
                rw [het1, hd_eq]
                intro hmem
                have hb := ha_ok (c : ZMod 7) hc01 d hd_mem
                rw [List.contains_iff_mem.mpr hmem] at hb; cases hb
            · obtain ⟨lam2, hlam2, het, hfix⟩ :=
                lemma7_avoid (m := h) hm (x := u * a2) (y := u * a4)
                (not_dvd7_mul hu7 ha2.1) ({4, 5, 6} : Finset (ZMod 7)) ⟨1, by decide⟩
                (fun htop => (h24 htop).elim)
              refine finish_66a lam2 hlam2 hfix ?_
              intro hmem
              have hfirst : ∀ p ∈ badPairs66a, p.1 ∈ ({4, 5, 6} : Finset (ZMod 7)) := by decide
              exact het (hfirst _ hmem)
          · obtain ⟨u, hu7, hq12⟩ := set_q7_top (m := h) he12_0 rfl (t := 1) (by decide)
            have hdvd12 : ((7 ^ h : ℕ) : ℤ) ∣ (u * e12) := by
              have h1 := pval_dvd (p := 7) e12; change ((7 ^ v7 e12 : ℕ) : ℤ) ∣ e12 at h1
              exact dvd_mul_of_dvd_right h1 u
            have hdvd34 : ((7 ^ h : ℕ) : ℤ) ∣ (u * e34) := by
              have h1 := pval_dvd (p := 7) e34; change ((7 ^ v7 e34 : ℕ) : ℤ) ∣ e34 at h1
              rw [← hveq] at h1; exact dvd_mul_of_dvd_right h1 u
            have hq34 : q7 h (u * e34) = 2 := by
              have hv1 : v7 (u * e12) = h := by unfold v7; rw [pval_mul_coprime prime7 hu7]; rfl
              have hv2 : v7 (u * e34) = h := by
                unfold v7; rw [pval_mul_coprime prime7 hu7]; exact hveq.symm
              have h1 : q7 h (u * e12) = (u : ZMod 7) * r7 e12 := by
                unfold q7; rw [qval_eq_rval_top (by norm_num) hv1, rval_mul_coprime prime7 hu7]; rfl
              have h2 : q7 h (u * e34) = (u : ZMod 7) * r7 e34 := by
                unfold q7; rw [qval_eq_rval_top (by norm_num) hv2, rval_mul_coprime prime7 hu7]; rfl
              rw [h2, hr, ← mul_assoc, mul_comm (u : ZMod 7) 2, mul_assoc, ← h1, hq12, mul_one]
            obtain ⟨lam2, hlam2, het, hfix⟩ := lemma7_avoid (m := h) hm (x := u * a2) (y := u * a4)
              (not_dvd7_mul hu7 ha2.1) ({2, 4} : Finset (ZMod 7)) ⟨0, by decide⟩ (fun _ => by
                have hc : ∀ z : ZMod 7, z ∉ ({2, 4} : Finset (ZMod 7)) ∨
                  z - 1 ∉ ({2, 4} : Finset (ZMod 7)) := by decide
                exact hc _)
            set s1 := q7 h ((lam2 * u) * a2)
            set s2 := q7 h ((lam2 * u) * a4)
            set c := q7 h ((lam2 * u) * d5)
            have het' : 2 * s1 - s2 ≠ 2 ∧ 2 * s1 - s2 ≠ 4 :=
              ⟨fun h0 => het (by simpa [et7, s1, s2, mul_assoc] using Or.inl h0),
               fun h0 => het (by simpa [et7, s1, s2, mul_assoc] using Or.inr h0)⟩
            refine good5_mul_shift (by omega) (not_dvd7_mul hlam2 hu7) ?_ (shift7_66b s1 s2 c het')
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hx0 | hx0 | hx0 | hx0 | hx0 <;> rw [hx0]
            · refine ⟨ha1.1, Or.inl ⟨ha1.2, ?_⟩⟩
              have ha :=
                qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := (lam2 * u) * a2)
                  (dvd_mul_of_dvd_right hdvd12 lam2)
              rw [show (lam2 * u) * a2 + lam2 * (u * e12) =
                (lam2 * u) * a1 by dsimp [e12]; ring] at ha
              change q7 h ((lam2 * u) * a1) = s1 + q7 h (lam2 * (u * e12)) at ha
              rw [ha, hfix _ hdvd12, hq12]; simp
            · exact ⟨ha2.1, Or.inl ⟨ha2.2, by simp [s1]⟩⟩
            · refine ⟨ha3.1, Or.inr (Or.inl ⟨ha3.2, ?_⟩)⟩
              have ha :=
                qval_add_of_dvd (p := 7) (m := h) (by norm_num) (x := (lam2 * u) * a4)
                  (dvd_mul_of_dvd_right hdvd34 lam2)
              rw [show (lam2 * u) * a4 + lam2 * (u * e34) =
                (lam2 * u) * a3 by dsimp [e34]; ring] at ha
              change q7 h ((lam2 * u) * a3) = s2 + q7 h (lam2 * (u * e34)) at ha
              rw [ha, hfix _ hdvd34, hq34]; simp
            · exact ⟨ha4.1, Or.inr (Or.inl ⟨ha4.2, by simp [s2]⟩)⟩
            · exact ⟨hd5.1, Or.inr (Or.inr ⟨hd5.2, by simp [c]⟩)⟩
    · by_cases hlt : v7 e34 < v7 e12
      · obtain ⟨lam1, hlam1, hq12_1, _⟩ := set_q7_le_m (m := m) he12_0 hv12_le
          (t := if v7 e12 = m then 1 else 0) (fun heq => by simp [heq]; decide)
        have hv34' : v7 (lam1 * e34) = v7 e34 := by unfold v7; exact pval_mul_coprime prime7 hlam1
        obtain ⟨k2, hk2⟩ := set_q7_target (m := m) (j := v7 e34) (by omega)
          (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) he34_0) hv34' 0
        set lam2 := 1 + k2 * ((7 ^ (m - v7 e34) : ℕ) : ℤ)
        have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda (by omega) k2
        have hd12 : ((7 ^ (v7 e34 + 1) : ℕ) : ℤ) ∣ (lam1 * e12) := by
          have hv' : v7 (lam1 * e12) = v7 e12 := by unfold v7; exact pval_mul_coprime prime7 hlam1
          exact (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) he12_0)).mp
            (by change v7 e34 + 1 ≤ v7 (lam1 * e12); omega)
        have hq12_2 : q7 m ((lam2 * lam1) * e12) = (if v7 e12 = m then 1 else 0) := by
          rw [mul_assoc]; exact (qval_mul_lambda_gt (by omega) k2 hd12).trans hq12_1
        have hq34_2 : q7 m ((lam2 * lam1) * e34) = 0 := by rw [mul_assoc]; exact hk2
        have ha12_arc : ∃ s1 : ZMod 7,
          q7 m ((lam2 * lam1) * a1) ∈ ({s1, s1 + 1} : Finset (ZMod 7)) ∧
            q7 m ((lam2 * lam1) * a2) ∈ ({s1, s1 + 1} : Finset (ZMod 7)) := by
          by_cases h12m : v7 e12 = m
          · simp [h12m] at hq12_2
            have hdm : ((7 ^ m : ℕ) : ℤ) ∣ ((lam2 * lam1) * e12) := by
              have h1 := pval_dvd (p := 7) ((lam2 * lam1) * e12)
              change ((7 ^ v7 ((lam2 * lam1) * e12) : ℕ) : ℤ) ∣ _ at h1
              have hv' : v7 ((lam2 * lam1) * e12) = m := by
                unfold v7; rw [pval_mul_coprime prime7 (not_dvd7_mul hlam2 hlam1)]; exact h12m
              rwa [hv'] at h1
            exact arc2_of_top_or_06 _ a1 a2 (Or.inr (Or.inr ⟨hq12_2, hdm⟩))
          · simp [h12m] at hq12_2
            exact arc2_of_top_or_06 _ a1 a2 (Or.inl hq12_2)
        exact finish_221 (lam2 * lam1) (not_dvd7_mul hlam2 hlam1) ha12_arc
          (arc2_of_top_or_06 _ a3 a4 (Or.inl hq34_2))
      · have hlt' : v7 e12 < v7 e34 := by omega
        obtain ⟨lam1, hlam1, hq34_1, _⟩ := set_q7_le_m (m := m) he34_0 hv34_le
          (t := if v7 e34 = m then 1 else 0) (fun heq => by simp [heq]; decide)
        have hv12' : v7 (lam1 * e12) = v7 e12 := by unfold v7; exact pval_mul_coprime prime7 hlam1
        obtain ⟨k2, hk2⟩ := set_q7_target (m := m) (j := v7 e12) (by omega)
          (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) he12_0) hv12' 0
        set lam2 := 1 + k2 * ((7 ^ (m - v7 e12) : ℕ) : ℤ)
        have hlam2 : ¬ (7 : ℤ) ∣ lam2 := not_dvd7_lambda (by omega) k2
        have hd34 : ((7 ^ (v7 e12 + 1) : ℕ) : ℤ) ∣ (lam1 * e34) := by
          have hv' : v7 (lam1 * e34) = v7 e34 := by unfold v7; exact pval_mul_coprime prime7 hlam1
          exact (le_pval_iff prime7 (mul_ne_zero (ne_zero_of_not_dvd7 hlam1) he34_0)).mp
            (by change v7 e12 + 1 ≤ v7 (lam1 * e34); omega)
        have hq34_2 : q7 m ((lam2 * lam1) * e34) = (if v7 e34 = m then 1 else 0) := by
          rw [mul_assoc]; exact (qval_mul_lambda_gt (by omega) k2 hd34).trans hq34_1
        have hq12_2 : q7 m ((lam2 * lam1) * e12) = 0 := by rw [mul_assoc]; exact hk2
        have ha34_arc : ∃ s2 : ZMod 7,
          q7 m ((lam2 * lam1) * a3) ∈ ({s2, s2 + 1} : Finset (ZMod 7)) ∧
            q7 m ((lam2 * lam1) * a4) ∈ ({s2, s2 + 1} : Finset (ZMod 7)) := by
          by_cases h34m : v7 e34 = m
          · simp [h34m] at hq34_2
            have hdm : ((7 ^ m : ℕ) : ℤ) ∣ ((lam2 * lam1) * e34) := by
              have h1 := pval_dvd (p := 7) ((lam2 * lam1) * e34)
              change ((7 ^ v7 ((lam2 * lam1) * e34) : ℕ) : ℤ) ∣ _ at h1
              have hv' : v7 ((lam2 * lam1) * e34) = m := by
                unfold v7; rw [pval_mul_coprime prime7 (not_dvd7_mul hlam2 hlam1)]; exact h34m
              rwa [hv'] at h1
            exact arc2_of_top_or_06 _ a3 a4 (Or.inr (Or.inr ⟨hq34_2, hdm⟩))
          · simp [h34m] at hq34_2
            exact arc2_of_top_or_06 _ a3 a4 (Or.inl hq34_2)
        exact finish_221 (lam2 * lam1) (not_dvd7_mul hlam2 hlam1)
          (arc2_of_top_or_06 _ a1 a2 (Or.inl hq12_2)) ha34_arc
  have h12_or : (r7 (d1 - d2) = 1 ∨ r7 (d1 - d2) = 2 ∨ r7 (d1 - d2) = 4) ∨
      (r7 (d2 - d1) = 1 ∨ r7 (d2 - d1) = 2 ∨ r7 (d2 - d1) = 4) := by
    have hne : r7 (d1 - d2) ≠ 0 := rval_ne_zero prime7 (sub_ne_zero.mpr h12)
    have hneg : r7 (d2 - d1) = -r7 (d1 - d2) := by
      rw [show d2 - d1 = -(d1 - d2) by ring]; exact rval_neg _
    rw [hneg]
    have hc : ∀ z : ZMod 7, z ≠ 0 → (z = 1 ∨ z = 2 ∨ z = 4) ∨ (-z = 1 ∨ -z = 2 ∨ -z = 4) := by
      decide
    exact hc _ hne
  have h34_or : (r7 (d3 - d4) = 1 ∨ r7 (d3 - d4) = 2 ∨ r7 (d3 - d4) = 4) ∨
      (r7 (d4 - d3) = 1 ∨ r7 (d4 - d3) = 2 ∨ r7 (d4 - d3) = 4) := by
    have hne : r7 (d3 - d4) ≠ 0 := rval_ne_zero prime7 (sub_ne_zero.mpr h34)
    have hneg : r7 (d4 - d3) = -r7 (d3 - d4) := by
      rw [show d4 - d3 = -(d3 - d4) by ring]; exact rval_neg _
    rw [hneg]
    have hc : ∀ z : ZMod 7, z ≠ 0 → (z = 1 ∨ z = 2 ∨ z = 4) ∨ (-z = 1 ∨ -z = 2 ∨ -z = 4) := by
      decide
    exact hc _ hne
  have hnd21 : ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (d2 - d1) :=
    fun h => hnd12 (by rw [show d1 - d2 = -(d2 - d1) by ring]; exact h.neg_right)
  have hnd43 : ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (d4 - d3) :=
    fun h => hnd34 (by rw [show d3 - d4 = -(d4 - d3) by ring]; exact h.neg_right)
  rcases h12_or with h12r | h21r <;> rcases h34_or with h34r | h43r
  · exact solve_norm d1 d2 d3 d4 rfl rfl h12 h34 hd1 hd2 hd3 hd4 hnd12 hnd34 h12r h34r
  · exact solve_norm d1 d2 d4 d3 rfl
      (Finset.pair_comm d4 d3) h12 h34.symm hd1 hd2 hd4 hd3 hnd12 hnd43 h12r h43r
  · exact solve_norm d2 d1 d3 d4
      (Finset.pair_comm d2 d1) rfl h12.symm h34 hd2 hd1 hd3 hd4 hnd21 hnd34 h21r h34r
  · exact solve_norm d2 d1 d4 d3 (Finset.pair_comm d2 d1)
      (Finset.pair_comm d4 d3) h12.symm h34.symm hd2 hd1 hd4 hd3 hnd21 hnd43 h21r h43r

lemma sec6_solve_five {m : ℕ} (hm : 2 ≤ m) {A : Finset ℤ}
    (hcard : A.card = 5) (hA : ∀ x ∈ A, ¬ (7 : ℤ) ∣ x) : Good5 m A := by
  let A' : Finset ℤ := A.image normSign7
  have hA'_spec : ∀ y ∈ A', ¬ (7 : ℤ) ∣ y ∧ (r7 y = 1 ∨ r7 y = 2 ∨ r7 y = 4) := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hns := normSign7_spec (hA x hx)
    refine ⟨?_, hns.2⟩
    unfold normSign7; split_ifs
    · exact hA x hx
    · intro h; exact hA x hx (by simpa using h.neg_right)
  have lift_norm : Good5 m A' → Good5 m A := by
    rintro ⟨lam, hlam, hgood⟩
    exact ⟨lam, hlam, fun x hx => q7_good_of_normSign7 (by omega) hlam (hA x hx)
      (hgood (normSign7 x) (Finset.mem_image_of_mem _ hx))⟩
  apply lift_norm
  by_cases hle4 : A'.card ≤ 4
  · exact good5_of_sec5 (by omega) hle4 (fun y hy => (hA'_spec y hy).1)
  · have hcard5 : A'.card = 5 := by
      have hle := Finset.card_image_le (f := normSign7) (s := A)
      change A'.card ≤ A.card at hle; omega
    by_cases hdup : ∃ x ∈ A', ∃ y ∈ A', x ≠ y ∧ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (x - y)
    · obtain ⟨x, hx, y, hy, hxy, hdvd⟩ := hdup
      have hc4 : (A'.erase y).card ≤ 4 := by rw [Finset.card_erase_of_mem hy, hcard5]
      obtain ⟨lam, hlam, hgood⟩ := good5_of_sec5 (m := m) (by omega) hc4
        (fun z hz => (hA'_spec z (Finset.mem_of_mem_erase hz)).1)
      refine ⟨lam, hlam, fun z hz => ?_⟩
      by_cases hzy : z = y
      · subst hzy
        have hcongr : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (lam * x - lam * z) := by
          rw [show lam * x - lam * z = lam * (x - z) by ring]; exact dvd_mul_of_dvd_right hdvd lam
        have hmod : (lam * z) % ((7 ^ (m + 1) : ℕ) : ℤ) = (lam * x) % ((7 ^ (m + 1) : ℕ) : ℤ) :=
          Int.ModEq.eq (Int.modEq_iff_dvd.mpr hcongr)
        have hq_eq : q7 m (lam * z) = q7 m (lam * x) := qval_eq_of_mod_eq hmod
        rw [hq_eq]
        exact hgood x (Finset.mem_erase.mpr ⟨hxy, hx⟩)
      · exact hgood z (Finset.mem_erase.mpr ⟨hzy, hz⟩)
    · push Not at hdup
      have solve_ordered : ∀ (B : Finset ℤ), B.card = 5 →
          (∀ y ∈ B, ¬ (7 : ℤ) ∣ y ∧ (r7 y = 1 ∨ r7 y = 2 ∨ r7 y = 4)) →
          (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (x - y)) →
          (B.filter (fun y => r7 y = 1)).card ≥ (B.filter (fun y => r7 y = 2)).card →
          (B.filter (fun y => r7 y = 1)).card ≥ (B.filter (fun y => r7 y = 4)).card →
          ((B.filter (fun y => r7 y = 1)).card = 2 → (B.filter (fun y => r7 y = 2)).card = 2) →
          Good5 m B := by
        intro B hBc hB hBnd hge2 hge4 h22
        let C1 := B.filter (fun y => r7 y = 1)
        let C2 := B.filter (fun y => r7 y = 2)
        let C4 := B.filter (fun y => r7 y = 4)
        change C1.card ≥ C2.card at hge2
        change C1.card ≥ C4.card at hge4
        change C1.card = 2 → C2.card = 2 at h22
        have hdisj12 : Disjoint C1 C2 :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; revert h2; decide)
        have hdisj14 : Disjoint C1 C4 :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h4 => by rw [h1] at h4; revert h4; decide)
        have hdisj24 : Disjoint C2 C4 :=
          Finset.disjoint_filter.mpr (fun _ _ h2 h4 => by rw [h2] at h4; revert h4; decide)
        have hunion : C1 ∪ C2 ∪ C4 = B := by
          ext y; simp only [C1, C2, C4, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
          · intro hy; rcases (hB y hy).2 with h1 | h2 | h4
            · exact Or.inl (Or.inl ⟨hy, h1⟩)
            · exact Or.inl (Or.inr ⟨hy, h2⟩)
            · exact Or.inr ⟨hy, h4⟩
        have hsum : C1.card + C2.card + C4.card = 5 := by
          have hc12 : (C1 ∪ C2).card = C1.card + C2.card := Finset.card_union_of_disjoint hdisj12
          have hc124 : (C1 ∪ C2 ∪ C4).card = (C1 ∪ C2).card + C4.card :=
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj14, hdisj24⟩)
          rw [hunion, hBc] at hc124; omega
        have hC1_spec : ∀ y ∈ C1, ¬ (7 : ℤ) ∣ y ∧ r7 y = 1 :=
          fun y hy => ⟨(hB y (Finset.mem_filter.mp hy).1).1, (Finset.mem_filter.mp hy).2⟩
        have hC1_nd : ∀ x ∈ C1, ∀ y ∈ C1, x ≠ y → ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (x - y) :=
          fun x hx y hy hne => hBnd x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
        have hC1_ge2 : 2 ≤ C1.card := by omega
        have hC1_le5 : C1.card ≤ 5 := by omega
        by_cases hc5 : C1.card = 5
        · have hB_eq : B = C1 :=
            (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hc5, hBc])).symm
          rw [hB_eq]; exact sec6_case1 hm hc5 hC1_spec hC1_nd
        · by_cases hc4 : C1.card = 4
          · by_cases hc2_1 : C2.card = 1
            · obtain ⟨d5, hd5eq⟩ := Finset.card_eq_one.mp hc2_1
              have hC4_0 : C4 = ∅ := Finset.card_eq_zero.mp (by omega)
              have hB_eq : B = insert d5 C1 := by
                rw [← hunion, hd5eq, hC4_0]; ext z; simp
              have hd5_in : d5 ∈ C2 := by rw [hd5eq]; simp
              rw [hB_eq]
              exact sec6_case2 hm hc4 hC1_spec
                ⟨(hB d5 (Finset.mem_filter.mp hd5_in).1).1, Or.inl (Finset.mem_filter.mp hd5_in).2⟩
                  hC1_nd
            · have hc4_1 : C4.card = 1 := by omega
              obtain ⟨d5, hd5eq⟩ := Finset.card_eq_one.mp hc4_1
              have hC2_0 : C2 = ∅ := Finset.card_eq_zero.mp (by omega)
              have hB_eq : B = insert d5 C1 := by
                rw [← hunion, hC2_0, hd5eq]; ext z; simp
              have hd5_in : d5 ∈ C4 := by rw [hd5eq]; simp
              rw [hB_eq]
              exact sec6_case2 hm hc4 hC1_spec
                ⟨(hB d5 (Finset.mem_filter.mp hd5_in).1).1, Or.inr (Finset.mem_filter.mp hd5_in).2⟩
                  hC1_nd
          · by_cases hc3 : C1.card = 3
            · by_cases hc2_1 : C2.card = 1
              · have hc4_1 : C4.card = 1 := by omega
                obtain ⟨d4, hd4eq⟩ := Finset.card_eq_one.mp hc2_1
                obtain ⟨d5, hd5eq⟩ := Finset.card_eq_one.mp hc4_1
                have hB_eq : B = insert d4 (insert d5 C1) := by
                  rw [← hunion, hd4eq, hd5eq]; ext z
                  simp only [Finset.mem_union, Finset.mem_insert,
                    Finset.mem_singleton]
                  constructor
                  · rintro ((h | h) | h) <;> simp [h]
                  · rintro (h | h | h) <;> simp [h]
                have hd4_in : d4 ∈ C2 := by rw [hd4eq]; simp
                have hd5_in : d5 ∈ C4 := by rw [hd5eq]; simp
                rw [hB_eq]
                exact sec6_case3 hm hc3 hC1_spec
                  ⟨(hB d4 (Finset.mem_filter.mp hd4_in).1).1, (Finset.mem_filter.mp hd4_in).2⟩
                  ⟨(hB d5 (Finset.mem_filter.mp hd5_in).1).1, (Finset.mem_filter.mp hd5_in).2⟩
                    hC1_nd
              · by_cases hc2_2 : C2.card = 2
                · obtain ⟨d4, d5, h45ne, hd45eq⟩ := Finset.card_eq_two.mp hc2_2
                  have hC4_0 : C4 = ∅ := Finset.card_eq_zero.mp (by omega)
                  have hB_eq : B = insert d4 (insert d5 C1) := by
                    rw [← hunion, hd45eq, hC4_0]; ext z
                    simp only [Finset.mem_union, Finset.mem_insert,
                      Finset.mem_singleton, Finset.notMem_empty, or_false]
                    constructor
                    · rintro (h | h | h) <;> simp [h]
                    · rintro (h | h | h) <;> simp [h]
                  have hd4_in : d4 ∈ C2 := by rw [hd45eq]; simp
                  have hd5_in : d5 ∈ C2 := by rw [hd45eq]; simp
                  rw [hB_eq]
                  exact sec6_case4 hm hc3 h45ne hC1_spec
                    ⟨(hB d4 (Finset.mem_filter.mp hd4_in).1).1, (Finset.mem_filter.mp hd4_in).2⟩
                    ⟨(hB d5 (Finset.mem_filter.mp hd5_in).1).1, (Finset.mem_filter.mp hd5_in).2⟩
                    hC1_nd (hBnd d4 (Finset.mem_filter.mp hd4_in).1 d5
                      (Finset.mem_filter.mp hd5_in).1 h45ne)
                · have hc4_2 : C4.card = 2 := by omega
                  obtain ⟨d4, d5, h45ne, hd45eq⟩ := Finset.card_eq_two.mp hc4_2
                  have hC2_0 : C2 = ∅ := Finset.card_eq_zero.mp (by omega)
                  have hB_eq : B = insert d4 (insert d5 C1) := by
                    rw [← hunion, hC2_0, hd45eq]; ext z
                    simp only [Finset.mem_union, Finset.mem_insert,
                      Finset.mem_singleton, Finset.notMem_empty, or_false]
                    constructor
                    · rintro (h | h | h) <;> simp [h]
                    · rintro (h | h | h) <;> simp [h]
                  have hd4_in : d4 ∈ C4 := by rw [hd45eq]; simp
                  have hd5_in : d5 ∈ C4 := by rw [hd45eq]; simp
                  rw [hB_eq]
                  exact sec6_case5 hm hc3 h45ne hC1_spec
                    ⟨(hB d4 (Finset.mem_filter.mp hd4_in).1).1, (Finset.mem_filter.mp hd4_in).2⟩
                    ⟨(hB d5 (Finset.mem_filter.mp hd5_in).1).1, (Finset.mem_filter.mp hd5_in).2⟩
                    hC1_nd (hBnd d4 (Finset.mem_filter.mp hd4_in).1 d5
                      (Finset.mem_filter.mp hd5_in).1 h45ne)
            · have hc1_2 : C1.card = 2 := by omega
              have hc2_2 : C2.card = 2 := h22 hc1_2
              have hc4_1 : C4.card = 1 := by omega
              obtain ⟨d1, d2, h12ne, hd12eq⟩ := Finset.card_eq_two.mp hc1_2
              obtain ⟨d3, d4, h34ne, hd34eq⟩ := Finset.card_eq_two.mp hc2_2
              obtain ⟨d5, hd5eq⟩ := Finset.card_eq_one.mp hc4_1
              have hB_eq : B = {d1, d2, d3, d4, d5} := by
                rw [← hunion, hd12eq, hd34eq, hd5eq]; ext z; simp only [Finset.mem_union,
                  Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro (((h | h) | (h | h)) | h) <;> simp [h]
                · rintro (h | h | h | h | h) <;> simp [h]
              have hd1_in : d1 ∈ C1 := by rw [hd12eq]; simp
              have hd2_in : d2 ∈ C1 := by rw [hd12eq]; simp
              have hd3_in : d3 ∈ C2 := by rw [hd34eq]; simp
              have hd4_in : d4 ∈ C2 := by rw [hd34eq]; simp
              have hd5_in : d5 ∈ C4 := by rw [hd5eq]; simp
              rw [hB_eq]
              exact sec6_case6 hm h12ne h34ne
                (hC1_spec d1 hd1_in) (hC1_spec d2 hd2_in)
                ⟨(hB d3 (Finset.mem_filter.mp hd3_in).1).1, (Finset.mem_filter.mp hd3_in).2⟩
                ⟨(hB d4 (Finset.mem_filter.mp hd4_in).1).1, (Finset.mem_filter.mp hd4_in).2⟩
                ⟨(hB d5 (Finset.mem_filter.mp hd5_in).1).1, (Finset.mem_filter.mp hd5_in).2⟩
                (hC1_nd d1 hd1_in d2 hd2_in h12ne)
                (hBnd d3 (Finset.mem_filter.mp hd3_in).1 d4 (Finset.mem_filter.mp hd4_in).1 h34ne)
      let n1 := (A'.filter (fun y => r7 y = 1)).card
      let n2 := (A'.filter (fun y => r7 y = 2)).card
      let n4 := (A'.filter (fun y => r7 y = 4)).card
      have hdisj12 : Disjoint (A'.filter (fun y => r7 y = 1)) (A'.filter (fun y => r7 y = 2)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; revert h2; decide)
      have hdisj14 : Disjoint (A'.filter (fun y => r7 y = 1)) (A'.filter (fun y => r7 y = 4)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h4 => by rw [h1] at h4; revert h4; decide)
      have hdisj24 : Disjoint (A'.filter (fun y => r7 y = 2)) (A'.filter (fun y => r7 y = 4)) :=
        Finset.disjoint_filter.mpr (fun _ _ h2 h4 => by rw [h2] at h4; revert h4; decide)
      have hsum_n : n1 + n2 + n4 = 5 := by
        have hun : A'.filter (fun y => r7 y = 1) ∪ A'.filter (fun y => r7 y = 2) ∪ A'.filter
          (fun y => r7 y = 4) = A' := by
          ext y; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | ⟨hy, _⟩) <;> exact hy
          · intro hy; rcases (hA'_spec y hy).2 with h1 | h2 | h4
            · exact Or.inl (Or.inl ⟨hy, h1⟩)
            · exact Or.inl (Or.inr ⟨hy, h2⟩)
            · exact Or.inr ⟨hy, h4⟩
        have hc12 := Finset.card_union_of_disjoint hdisj12
        have hc124 :=
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj14, hdisj24⟩)
        dsimp [n1, n2, n4]; rw [hun, hcard5] at hc124; omega
      have rot_scale : ∀ (u : ℤ), (u = 2 ∨ u = 4) →
          (let B := A'.image (fun x => u * x)
           (B.filter (fun y => r7 y = 1)).card =
             (A'.filter (fun y => (u : ZMod 7) * r7 y = 1)).card ∧
           (B.filter (fun y => r7 y = 2)).card =
             (A'.filter (fun y => (u : ZMod 7) * r7 y = 2)).card ∧
           (B.filter (fun y => r7 y = 4)).card =
             (A'.filter (fun y => (u : ZMod 7) * r7 y = 4)).card ∧
           B.card = 5 ∧
           (∀ y ∈ B, ¬ (7 : ℤ) ∣ y ∧ (r7 y = 1 ∨ r7 y = 2 ∨ r7 y = 4)) ∧
           (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬ ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (x - y))) := by
        intro u hu
        have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> omega
        have hu7 : ¬ (7 : ℤ) ∣ u := by rcases hu with rfl | rfl <;> omega
        have hinj : Function.Injective (fun x : ℤ => u * x) :=
          fun a b hab => mul_left_cancel₀ hu0 hab
        have hfilt : ∀ t : ZMod 7, ((A'.image (fun x => u * x)).filter (fun y => r7 y = t)) =
            (A'.filter (fun x => (u : ZMod 7) * r7 x = t)).image (fun x => u * x) := by
          intro t; ext y; simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hrt⟩
            refine ⟨x, ⟨hx, ?_⟩, rfl⟩
            unfold r7 at hrt; rw [rval_mul_coprime prime7 hu7] at hrt; exact hrt
          · rintro ⟨x, ⟨hx, hrt⟩, rfl⟩
            refine ⟨⟨x, hx, rfl⟩, ?_⟩
            unfold r7; rw [rval_mul_coprime prime7 hu7]; exact hrt
        refine ⟨by rw [hfilt 1, Finset.card_image_of_injective _ hinj],
          by rw [hfilt 2, Finset.card_image_of_injective _ hinj],
          by rw [hfilt 4, Finset.card_image_of_injective _ hinj],
          by rw [Finset.card_image_of_injective _ hinj, hcard5], ?_, ?_⟩
        · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          refine ⟨not_dvd7_mul hu7 (hA'_spec x hx).1, ?_⟩
          have hrm : r7 (u * x) = (u : ZMod 7) * r7 x := by
            unfold r7; exact rval_mul_coprime prime7 hu7
          rw [hrm]
          rcases hu with rfl | rfl <;> rcases (hA'_spec x hx).2 with hr | hr | hr <;> rw [hr] <;>
            decide
        · intro y1 hy1 y2 hy2 hne hd
          rcases Finset.mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
          rcases Finset.mem_image.mp hy2 with ⟨x2, hx2, rfl⟩
          have hxne : x1 ≠ x2 := fun heq => hne (by rw [heq])
          have hcop : IsCoprime u ((7 ^ (m + 1) : ℕ) : ℤ) := by
            have hc7 : IsCoprime u (7 : ℤ) := by
              rw [Int.isCoprime_iff_gcd_eq_one]; rcases hu with rfl | rfl <;> decide
            simpa [Nat.cast_pow] using hc7.pow_right (n := m + 1)
          have hdu : ((7 ^ (m + 1) : ℕ) : ℤ) ∣ (u * (x1 - x2)) := by
            rw [mul_sub]; exact hd
          exact hdup x1 hx1 x2 hx2 hxne (hcop.symm.dvd_of_dvd_mul_left hdu)
      by_cases hc1 : n1 ≥ n2 ∧ n1 ≥ n4 ∧ (n1 = 2 → n2 = 2)
      · exact solve_ordered A' hcard5 hA'_spec hdup hc1.1 hc1.2.1 hc1.2.2
      · by_cases hc2 : n2 ≥ n4 ∧ n2 ≥ n1 ∧ (n2 = 2 → n4 = 2)
        · apply good5_scale (u := 4) (by omega)
          have hr := rot_scale 4 (Or.inr rfl)
          have heq1 : (A'.filter (fun y => ((4 : ℤ) : ZMod 7) * r7 y = 1)).card = n2 := by
            congr 1; ext y; simp only [Finset.mem_filter]
            constructor <;> rintro ⟨hy, hr'⟩ <;> refine ⟨hy, ?_⟩
            · rcases (hA'_spec y hy).2 with h | h | h <;> rw [h] at hr' ⊢ <;> (revert hr'; decide)
            · rw [hr']; decide
          have heq2 : (A'.filter (fun y => ((4 : ℤ) : ZMod 7) * r7 y = 2)).card = n4 := by
            congr 1; ext y; simp only [Finset.mem_filter]
            constructor <;> rintro ⟨hy, hr'⟩ <;> refine ⟨hy, ?_⟩
            · rcases (hA'_spec y hy).2 with h | h | h <;> rw [h] at hr' ⊢ <;> (revert hr'; decide)
            · rw [hr']; decide
          have heq4 : (A'.filter (fun y => ((4 : ℤ) : ZMod 7) * r7 y = 4)).card = n1 := by
            congr 1; ext y; simp only [Finset.mem_filter]
            constructor <;> rintro ⟨hy, hr'⟩ <;> refine ⟨hy, ?_⟩
            · rcases (hA'_spec y hy).2 with h | h | h <;> rw [h] at hr' ⊢ <;> (revert hr'; decide)
            · rw [hr']; decide
          exact solve_ordered _ hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2
            (by rw [hr.1, hr.2.1, heq1, heq2]; exact hc2.1)
            (by rw [hr.1, hr.2.2.1, heq1, heq4]; exact hc2.2.1)
            (by rw [hr.1, hr.2.1, heq1, heq2]; exact hc2.2.2)
        · apply good5_scale (u := 2) (by omega)
          have hr := rot_scale 2 (Or.inl rfl)
          have heq1 : (A'.filter (fun y => ((2 : ℤ) : ZMod 7) * r7 y = 1)).card = n4 := by
            congr 1; ext y; simp only [Finset.mem_filter]
            constructor <;> rintro ⟨hy, hr'⟩ <;> refine ⟨hy, ?_⟩
            · rcases (hA'_spec y hy).2 with h | h | h <;> rw [h] at hr' ⊢ <;> (revert hr'; decide)
            · rw [hr']; decide
          have heq2 : (A'.filter (fun y => ((2 : ℤ) : ZMod 7) * r7 y = 2)).card = n1 := by
            congr 1; ext y; simp only [Finset.mem_filter]
            constructor <;> rintro ⟨hy, hr'⟩ <;> refine ⟨hy, ?_⟩
            · rcases (hA'_spec y hy).2 with h | h | h <;> rw [h] at hr' ⊢ <;> (revert hr'; decide)
            · rw [hr']; decide
          have heq4 : (A'.filter (fun y => ((2 : ℤ) : ZMod 7) * r7 y = 4)).card = n2 := by
            congr 1; ext y; simp only [Finset.mem_filter]
            constructor <;> rintro ⟨hy, hr'⟩ <;> refine ⟨hy, ?_⟩
            · rcases (hA'_spec y hy).2 with h | h | h <;> rw [h] at hr' ⊢ <;> (revert hr'; decide)
            · rw [hr']; decide
          exact solve_ordered _ hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2
            (by rw [hr.1, hr.2.1, heq1, heq2]; omega)
            (by rw [hr.1, hr.2.2.1, heq1, heq4]; omega)
            (by rw [hr.1, hr.2.1, heq1, heq2]; omega)

lemma lonely_6 : LonelyFor 6 := by
  apply gcd_reduction (by omega)
  intro v hinj hpos hprime
  set m : ℕ := Finset.univ.sup (fun i : Fin 6 => v7 (v i : ℤ))
  have hmax : ∀ i : Fin 6, v7 (v i : ℤ) ≤ m :=
    fun i => Finset.le_sup (f := fun i : Fin 6 => v7 (v i : ℤ)) (Finset.mem_univ i)
  by_cases hm0 : m = 0
  · apply non_multiple_step (k := 7) (by omega) (by omega)
    intro i hd
    have h1 : 1 ≤ v7 (v i : ℤ) := (le_pval_iff prime7 (by have := hpos i; omega)).mpr
      (by simpa using Int.natCast_dvd_natCast.mpr hd)
    have := hmax i; omega
  · have hm1 : 1 ≤ m := by omega
    let S : ℕ → Finset (Fin 6) := fun j => Finset.univ.filter (fun i : Fin 6 => v7 (v i : ℤ) = j)
    have hS0_ne : (S 0).Nonempty := by
      obtain ⟨i0, hi0⟩ := hprime 7 prime7
      refine ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, v7_eq_zero_of_not_dvd ?_⟩⟩
      intro hd; exact hi0 (Int.natCast_dvd_natCast.mp hd)
    have hSm_ne : (S m).Nonempty := by
      obtain ⟨im, _, him⟩ :=
        Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty) (fun i : Fin 6 => v7 (v i : ℤ))
      exact ⟨im, Finset.mem_filter.mpr ⟨Finset.mem_univ im, him.symm⟩⟩
    have hS0_pos : 1 ≤ (S 0).card := hS0_ne.card_pos
    have hSm_pos : 1 ≤ (S m).card := hSm_ne.card_pos
    by_cases hall_le3 : ∀ j < m, (S j).card ≤ 3
    · refine prime_filter_cor (n := 6) (p := 7) (m := m) (i0 := m) prime7 (by omega) (le_refl m)
        v hpos hmax (fun j hj => by have := hall_le3 j hj; change (S j).card * 2 ≤ 6; omega)
          (fun i hi => ?_)
      have hvm : pval 7 (v i : ℤ) = m := le_antisymm (hmax i) hi
      exact top_level_good prime7 (by have := hpos i; omega) hvm
    · push Not at hall_le3
      obtain ⟨i0, hi0m, hi0_ge4⟩ := hall_le3
      by_cases hi0_pos : 0 < i0
      · have hdisj0i : Disjoint (S 0) (S i0) :=
          Finset.disjoint_filter.mpr (fun _ _ h0 hi => by omega)
        have hdisj0m : Disjoint (S 0) (S m) :=
          Finset.disjoint_filter.mpr (fun _ _ h0 hm' => by omega)
        have hdisjim : Disjoint (S i0) (S m) :=
          Finset.disjoint_filter.mpr (fun _ _ hi hm' => by omega)
        have hsum_le6 : (S 0).card + (S i0).card + (S m).card ≤ 6 := by
          have h1 := Finset.card_union_of_disjoint hdisj0i
          have h2 :=
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj0m, hdisjim⟩)
          have hle : (S 0 ∪ S i0 ∪ S m).card ≤ (Finset.univ : Finset (Fin 6)).card :=
            Finset.card_le_univ _
          simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
        have hcard_i0 : (S i0).card = 4 := by omega
        have hcard_0 : (S 0).card = 1 := by omega
        have hcard_m : (S m).card = 1 := by omega
        have hunion_all : S 0 ∪ S i0 ∪ S m = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          have h1 := Finset.card_union_of_disjoint hdisj0i
          have h2 :=
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj0m, hdisjim⟩)
          simp only [Finset.card_univ, Fintype.card_fin]; omega
        let A : Finset ℤ := (S i0).image (fun i => (v i : ℤ) / ((7 ^ i0 : ℕ) : ℤ))
        have hAc : A.card ≤ 4 := le_trans Finset.card_image_le (by omega)
        have hA7 : ∀ x ∈ A, ¬ (7 : ℤ) ∣ x := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hvi : v7 (v i : ℤ) = i0 := (Finset.mem_filter.mp hi).2
          have hd : ((7 ^ i0 : ℕ) : ℤ) ∣ (v i : ℤ) := by
            have h1 := pval_dvd (p := 7) (v i : ℤ); change ((7 ^ v7 (v i : ℤ) : ℕ) : ℤ) ∣ _ at h1
            rwa [hvi] at h1
          intro ⟨t, ht⟩
          have hd1 : ((7 ^ (i0 + 1) : ℕ) : ℤ) ∣ (v i : ℤ) := by
            refine ⟨t, ?_⟩
            have hmul := Int.mul_ediv_cancel' hd
            rw [ht] at hmul; rw [pow_succ, Nat.cast_mul]; linear_combination -hmul
          have hnd1 := not_dvd_succ_pval prime7 (by have := hpos i; omega : (v i : ℤ) ≠ 0)
          change ¬ ((7 ^ (v7 (v i : ℤ) + 1) : ℕ) : ℤ) ∣ (v i : ℤ) at hnd1
          rw [hvi] at hnd1; exact hnd1 hd1
        obtain ⟨s, hs1, hs5, k, hk⟩ := sec5_solve_four (m := m - i0) (by omega) hAc hA7
        set lam : ℤ := (1 + k * ((7 ^ (m - i0) : ℕ) : ℤ)) * (s : ℤ)
        have hlam7 : ¬ (7 : ℤ) ∣ lam :=
          not_dvd7_mul (by simpa using not_dvd7_lambda (m := m - i0) (j := 0) (by omega) k)
            (by omega)
        set N : ℤ := ((7 ^ (m + 1) : ℕ) : ℤ)
        have hNpos : 0 < N := by positivity
        set lnat : ℕ := (lam % N).toNat
        have hlnat_eq : (lnat : ℤ) = lam % N :=
          Int.toNat_of_nonneg (Int.emod_nonneg lam (ne_of_gt hNpos))
        have hlnat7 : ¬ (7 : ℤ) ∣ (lnat : ℤ) := by
          rw [hlnat_eq]; intro h7; apply hlam7
          have hd := Int.mul_ediv_add_emod lam N
          have h7N : (7 : ℤ) ∣ N := by dsimp [N]; push_cast [pow_succ]; exact dvd_mul_left 7 _
          have : lam = N * (lam / N) + lam % N := by linarith
          rw [this]; exact dvd_add (dvd_mul_of_dvd_left h7N _) h7
        have hlnat_pos : 0 < lnat := by
          by_contra h0; have : lnat = 0 := by omega
          apply hlnat7; rw [this]; simp
        let v' : Fin 6 → ℕ := fun i => lnat * v i
        have hv'_pos : ∀ i, 0 < v' i := fun i => Nat.mul_pos hlnat_pos (hpos i)
        have hv'_val : ∀ i, pval 7 (v' i : ℤ) = v7 (v i : ℤ) := fun i => by
          dsimp [v']; exact pval_mul_coprime prime7 hlnat7
        have hsmall : ∀ j < i0,
          (Finset.univ.filter (fun i : Fin 6 => pval 7 (v' i : ℤ) = j)).card * 2 ≤ 6 := by
          intro j hj
          have hsub : Finset.univ.filter (fun i : Fin 6 => pval 7 (v' i : ℤ) = j) ⊆ S 0 := by
            intro i hi
            have hvj : v7 (v i : ℤ) = j := by rw [← hv'_val i]; exact (Finset.mem_filter.mp hi).2
            have hmem : i ∈ S 0 ∪ S i0 ∪ S m := hunion_all ▸ Finset.mem_univ i
            simp only [S, Finset.mem_union, Finset.mem_filter] at hmem ⊢
            rcases hmem with (h | h) | h
            · exact h
            · omega
            · omega
          have := Finset.card_le_card hsub; omega
        have htop : ∀ i : Fin 6, i0 ≤ pval 7 (v' i : ℤ) →
            ((7 ^ (m + 1) : ℕ) : ℤ) ≤ (7 : ℤ) * ((v' i : ℤ) % ((7 ^ (m + 1) : ℕ) : ℤ)) ∧
            (7 : ℤ) * ((v' i : ℤ) % ((7 ^ (m + 1) : ℕ) : ℤ)) ≤ (7 - 1) * ((7 ^ (m + 1) : ℕ) : ℤ) :=
              by
          intro i hi
          rw [hv'_val i] at hi
          have hmem : i ∈ S 0 ∪ S i0 ∪ S m := hunion_all ▸ Finset.mem_univ i
          simp only [S, Finset.mem_union, Finset.mem_filter] at hmem
          rcases hmem with (⟨_, h0⟩ | ⟨_, hi0'⟩) | ⟨_, hm'⟩
          · omega
          · have hqi : q7 m (v' i : ℤ) ≠ 0 ∧ q7 m (v' i : ℤ) ≠ (-1 : ZMod 7) := by
              have hmod : (v' i : ℤ) % N = (lam * (v i : ℤ)) % N := by
                dsimp [v']; rw [hlnat_eq]
                exact Int.ModEq.eq (Int.ModEq.mul_right (v i : ℤ) (Int.mod_modEq lam N))
              have hq_eq : q7 m (v' i : ℤ) = q7 m (lam * (v i : ℤ)) := qval_eq_of_mod_eq hmod
              rw [hq_eq]
              have hd : ((7 ^ i0 : ℕ) : ℤ) ∣ (v i : ℤ) := by
                have h1 := pval_dvd (p := 7) (v i : ℤ)
                change ((7 ^ v7 (v i : ℤ) : ℕ) : ℤ) ∣ _ at h1; rwa [hi0'] at h1
              set q := (v i : ℤ) / ((7 ^ i0 : ℕ) : ℤ)
              have hqeq : (v i : ℤ) = ((7 ^ i0 : ℕ) : ℤ) * q := (Int.mul_ediv_cancel' hd).symm
              have hshift : q7 m (lam * (v i : ℤ)) = q7 (m - i0) (lam * q) := by
                have hpow : ((7 ^ (m + 1) : ℕ) : ℤ) =
                  ((7 ^ i0 : ℕ) : ℤ) * ((7 ^ (m - i0 + 1) : ℕ) : ℤ) := by
                  rw [← Nat.cast_mul, ← pow_add, show i0 + (m - i0 + 1) = m + 1 by omega]
                have hpowM : ((7 ^ m : ℕ) : ℤ) = ((7 ^ i0 : ℕ) : ℤ) * ((7 ^ (m - i0) : ℕ) : ℤ) := by
                  rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le (le_of_lt hi0m)]
                have h7i0pos : (0 : ℤ) < ((7 ^ i0 : ℕ) : ℤ) := by positivity
                unfold q7 qval qnat
                rw [hqeq,
                  show lam * (((7 ^ i0 : ℕ) : ℤ) * q) = ((7 ^ i0 : ℕ) : ℤ) * (lam * q) by ring,
                  hpow, hpowM, Int.mul_emod_mul_of_pos _ _ h7i0pos,
                    Int.mul_ediv_mul_of_pos _ _ h7i0pos]
              rw [hshift]
              have hqin : q ∈ A :=
                Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0'⟩, rfl⟩
              simpa [lam, mul_assoc] using hk q hqin
            exact qval_good (by norm_num) (v' i : ℤ) hqi.1 hqi.2
          · exact top_level_good prime7 (by have := hv'_pos i; omega) (by rw [hv'_val i]; exact hm')
        obtain ⟨t', ht'⟩ := prime_filter_cor (n := 6) (p := 7) (m := m) (i0 := i0) prime7 (by omega)
          (le_of_lt hi0m) v' hv'_pos (fun i => by rw [hv'_val i]; exact hmax i) hsmall htop
        refine ⟨t' * (lnat : ℝ), fun i => ?_⟩
        have h1 := ht' i
        dsimp [v'] at h1; push_cast at h1
        simpa [mul_assoc] using h1
      · have hi0_eq : i0 = 0 := by omega
        subst hi0_eq
        have hdisj0m : Disjoint (S 0) (S m) :=
          Finset.disjoint_filter.mpr (fun _ _ h0 hm' => by omega)
        have hle5 : (S 0).card ≤ 5 := by
          have h1 := Finset.card_union_of_disjoint hdisj0m
          have hle : (S 0 ∪ S m).card ≤ 6 := by
            have := Finset.card_le_univ (S 0 ∪ S m)
            simpa using this
          omega
        by_cases hc4 : (S 0).card = 4
        · have hcompl : (Finset.univ \ S 0).card = 2 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
            simp [hc4]
          obtain ⟨j1, j2, hj12, hcompl_eq⟩ := Finset.card_eq_two.mp hcompl
          have hj1_pos : 1 ≤ v7 (v j1 : ℤ) := by
            have hnot : j1 ∉ S 0 := by
              have : j1 ∈ Finset.univ \ S 0 := by rw [hcompl_eq]; simp
              exact (Finset.mem_sdiff.mp this).2
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
          have hj2_pos : 1 ≤ v7 (v j2 : ℤ) := by
            have hnot : j2 ∉ S 0 := by
              have : j2 ∈ Finset.univ \ S 0 := by rw [hcompl_eq]; simp
              exact (Finset.mem_sdiff.mp this).2
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot; omega
          have hmem_all : ∀ i : Fin 6, i ∈ S 0 ∨ i = j1 ∨ i = j2 := by
            intro i
            by_cases hi : i ∈ S 0
            · exact Or.inl hi
            · right
              have : i ∈ Finset.univ \ S 0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
              rw [hcompl_eq] at this; simpa using this
          have hS0_nd : ∀ i ∈ S 0, ¬ (7 : ℤ) ∣ (v i : ℤ) := by
            intro i hi h7
            have hv0 : v7 (v i : ℤ) = 0 := (Finset.mem_filter.mp hi).2
            have h1 : 1 ≤ v7 (v i : ℤ) :=
              (le_pval_iff prime7 (by have := hpos i; omega)).mpr (by simpa using h7)
            omega
          have htop_j : v7 (v j1 : ℤ) = m ∨ v7 (v j2 : ℤ) = m := by
            obtain ⟨im, him⟩ := hSm_ne
            have hm_v : v7 (v im : ℤ) = m := (Finset.mem_filter.mp him).2
            rcases hmem_all im with h0 | rfl | rfl
            · have := (Finset.mem_filter.mp h0).2; omega
            · exact Or.inl hm_v
            · exact Or.inr hm_v
          have solve_4_mid : ∀ (jmid jtop : Fin 6), (∀ i : Fin 6, i ∈ S 0 ∨ i = jmid ∨ i = jtop) →
              1 ≤ v7 (v jmid : ℤ) → v7 (v jtop : ℤ) = m →
              ∃ t : ℝ, ∀ i : Fin 6, 1 / ((6 : ℝ) + 1) ≤ distNearestInt (t * (v i : ℝ)) := by
            intro jmid jtop hall hjmid1 hjtopm
            by_cases hmid_m : v7 (v jmid : ℤ) = m
            · let A : Finset ℤ := (S 0).image (fun i => (v i : ℤ))
              have hAc : A.card ≤ 4 := le_trans Finset.card_image_le (by omega)
              obtain ⟨s, hs1, hs5, k, hk⟩ := sec5_solve_four (A := A) hm1 hAc
                (fun x hx => by rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩; exact hS0_nd i hi)
              set lam : ℤ := (1 + k * ((7 ^ m : ℕ) : ℤ)) * (s : ℤ)
              have hlam7 : ¬ (7 : ℤ) ∣ lam :=
                not_dvd7_mul (by simpa using not_dvd7_lambda (m := m) (j := 0) (by omega) k)
                  (by omega)
              refine discrete_bridge_mul (n := 6) (N := 7 ^ (m + 1)) (p := 7) (by positivity)
                (by omega) (by omega) v lam (fun i => ?_)
              rcases hall i with hi0 | hi_mid | hi_top
              · have hqi := hk (v i : ℤ) (Finset.mem_image_of_mem _ hi0)
                rw [← mul_assoc] at hqi
                exact qval_good (by norm_num) (lam * (v i : ℤ)) hqi.1 hqi.2
              · rw [hi_mid]
                exact top_level_good prime7
                  (mul_ne_zero (ne_zero_of_not_dvd7 hlam7) (by have := hpos jmid; omega))
                  (by rw [pval_mul_coprime prime7 hlam7]; exact hmid_m)
              · rw [hi_top]
                exact top_level_good prime7
                  (mul_ne_zero (ne_zero_of_not_dvd7 hlam7) (by have := hpos jtop; omega))
                  (by rw [pval_mul_coprime prime7 hlam7]; exact hjtopm)
            · have hmid_lt : v7 (v jmid : ℤ) < m := by have := hmax jmid; omega
              obtain ⟨u, hu7, hmid_good⟩ :=
                sec5_prep_mid (m := m) (by have := hpos jmid; omega) hjmid1 hmid_lt
              let A : Finset ℤ := (S 0).image (fun i => u * (v i : ℤ))
              have hAc : A.card ≤ 4 := le_trans Finset.card_image_le (by omega)
              obtain ⟨s, hs1, hs5, k, hk⟩ := sec5_solve_four (A := A) hm1 hAc
                (fun x hx => by rcases Finset.mem_image.mp hx with
                  ⟨i, hi, rfl⟩; exact not_dvd7_mul hu7 (hS0_nd i hi))
              set lam : ℤ := (1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * u)
              have hlam7 : ¬ (7 : ℤ) ∣ lam :=
                not_dvd7_mul (by simpa using not_dvd7_lambda (m := m) (j := 0) (by omega) k)
                  (not_dvd7_mul (by omega) hu7)
              refine discrete_bridge_mul (n := 6) (N := 7 ^ (m + 1)) (p := 7) (by positivity)
                (by omega) (by omega) v lam (fun i => ?_)
              rcases hall i with hi0 | hi_mid | hi_top
              · have hqi := hk (u * (v i : ℤ)) (Finset.mem_image_of_mem _ hi0)
                have heq : (1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * (u * (v i : ℤ))) =
                  lam * (v i : ℤ) := by
                  dsimp [lam]; ring
                rw [heq] at hqi
                exact qval_good (by norm_num) (lam * (v i : ℤ)) hqi.1 hqi.2
              · rw [hi_mid]
                have hqm := hmid_good s hs1 hs5 k
                have heq : (1 + k * ((7 ^ m : ℕ) : ℤ)) * ((s : ℤ) * (u * (v jmid : ℤ))) =
                  lam * (v jmid : ℤ) := by
                  dsimp [lam]; ring
                rw [heq] at hqm
                exact qval_good (by norm_num) (lam * (v jmid : ℤ)) hqm.1 hqm.2
              · rw [hi_top]
                exact top_level_good prime7
                  (mul_ne_zero (ne_zero_of_not_dvd7 hlam7) (by have := hpos jtop; omega))
                  (by rw [pval_mul_coprime prime7 hlam7]; exact hjtopm)
          rcases htop_j with h1m | h2m
          · exact solve_4_mid j2 j1
              (fun i => by rcases hmem_all i with h | h | h <;> tauto) hj2_pos h1m
          · exact solve_4_mid j1 j2 hmem_all hj1_pos h2m
        · have hc5 : (S 0).card = 5 := by omega
          have hcm1 : (S m).card = 1 := by
            have h1 := Finset.card_union_of_disjoint hdisj0m
            have hle : (S 0 ∪ S m).card ≤ 6 := by simpa using Finset.card_le_univ (S 0 ∪ S m)
            omega
          by_cases hm_eq1 : m = 1
          · exact lonely_6_m1 hpos (hprime 2 Nat.prime_two) hc5 (by simpa [S, hm_eq1] using hcm1)
          · have hm2 : 2 ≤ m := by omega
            let A : Finset ℤ := (S 0).image (fun i => (v i : ℤ))
            have hAc : A.card = 5 := by
              dsimp [A]
              rw [Finset.card_image_of_injective _ (fun a b hab => hinj (Nat.cast_injective hab)),
                hc5]
            have hA7 : ∀ x ∈ A, ¬ (7 : ℤ) ∣ x := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              have hv0 : v7 (v i : ℤ) = 0 := (Finset.mem_filter.mp hi).2
              intro h7
              have h1 : 1 ≤ v7 (v i : ℤ) :=
                (le_pval_iff prime7 (by have := hpos i; omega)).mpr (by simpa using h7)
              omega
            obtain ⟨lam, hlam7, hgood⟩ := sec6_solve_five hm2 hAc hA7
            have hunion : S 0 ∪ S m = Finset.univ := by
              apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              rw [Finset.card_union_of_disjoint hdisj0m, hc5, hcm1]; simp
            refine discrete_bridge_mul (n := 6) (N := 7 ^ (m + 1)) (p := 7) (by positivity)
              (by omega) (by omega) v lam (fun i => ?_)
            have hmem : i ∈ S 0 ∪ S m := hunion ▸ Finset.mem_univ i
            rcases Finset.mem_union.mp hmem with h0 | hm'
            · have hqi := hgood (v i : ℤ) (Finset.mem_image_of_mem _ h0)
              exact qval_good (by norm_num) (lam * (v i : ℤ)) hqi.1 hqi.2
            · exact top_level_good prime7
                (mul_ne_zero (ne_zero_of_not_dvd7 hlam7) (by have := hpos i; omega))
                (by rw [pval_mul_coprime prime7 hlam7]; exact (Finset.mem_filter.mp hm').2)


end LonelyRunnerSmall

theorem BR.solution : Boundless.Problems.Curated.LonelyRunner.SmallCase := by
  intro n h1 h6
  interval_cases n
  · exact LonelyRunnerSmall.lonely_1
  · exact LonelyRunnerSmall.lonely_2
  · exact LonelyRunnerSmall.lonely_3
  · exact LonelyRunnerSmall.lonely_4
  · exact LonelyRunnerSmall.lonely_5
  · exact LonelyRunnerSmall.lonely_6
