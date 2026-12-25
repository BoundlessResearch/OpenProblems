import Boundless.Problems.Curated.BarkerSequences
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Boundless.Problems.Curated.BarkerSequences

private def sgn (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

private theorem sgn_pm (n : ℕ) : sgn n = 1 ∨ sgn n = -1 := by
  unfold sgn; split_ifs <;> simp

private theorem sgn_sq (n : ℕ) : sgn n * sgn n = 1 := by
  rcases sgn_pm n with h | h <;> rw [h] <;> decide

private theorem sgn_mul (a b : ℕ) : sgn a * sgn b = sgn (a + b) := by
  unfold sgn
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, this]
  · have : (a + b) % 2 = 0 := by omega
    simp [ha, hb, this]

private theorem sgn_succ (n : ℕ) : sgn (n + 1) = -sgn n := by
  unfold sgn
  by_cases h : n % 2 = 0
  · have : (n + 1) % 2 ≠ 0 := by omega
    simp [h, this]
  · have : (n + 1) % 2 = 0 := by omega
    simp [h, this]

private theorem sgn_two_mul (n : ℕ) : sgn (2 * n) = 1 := by
  unfold sgn; simp

private theorem sum_sgn_range (n : ℕ) : ∑ j ∈ Finset.range n, sgn j = (n % 2 : ℤ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    unfold sgn
    push_cast
    by_cases h : m % 2 = 0
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega

private theorem prod_pm1 (m : ℕ) (f : ℕ → ℤ) (hf : ∀ i < m, f i = 1 ∨ f i = -1) :
    (∏ i ∈ Finset.range m, f i) = 1 ∨ (∏ i ∈ Finset.range m, f i) = -1 := by
  induction m with
  | zero => left; simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp

private theorem sum_pm1_mod4 (m : ℕ) (f : ℕ → ℤ) (hf : ∀ i < m, f i = 1 ∨ f i = -1) :
    ((∑ i ∈ Finset.range m, f i) - (m : ℤ) + (1 - ∏ i ∈ Finset.range m, f i)) % 4 = 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hprev := ih fun i hi => hf i (by omega)
    have hp := prod_pm1 n f fun i hi => hf i (by omega)
    have hfn := hf n (by omega)
    push_cast
    rcases hfn with hfn | hfn <;> rcases hp with hp | hp
    · rw [hp] at hprev; rw [hfn, hp]; omega
    · rw [hp] at hprev; rw [hfn, hp]; omega
    · rw [hp] at hprev; rw [hfn, hp]; omega
    · rw [hp] at hprev; rw [hfn, hp]; omega

private theorem sum_pm1_mod2 (m : ℕ) (f : ℕ → ℤ) (hf : ∀ i < m, f i = 1 ∨ f i = -1) :
    ((∑ i ∈ Finset.range m, f i) - (m : ℤ)) % 2 = 0 := by
  have h4 := sum_pm1_mod4 m f hf
  have hp := prod_pm1 m f hf
  rcases hp with hp | hp <;> rw [hp] at h4 <;> omega

private theorem sum_mod_zero (d : ℤ) (n : ℕ) (F : ℕ → ℤ) (hF : ∀ r < n, F r % d = 0) :
    (∑ r ∈ Finset.range n, F r) % d = 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun r hr => hF r (by omega)
    have h2 := hF m (by omega)
    rw [Int.add_emod, h1, h2]
    simp

private theorem prod_range_add (m n : ℕ) (f : ℕ → ℤ) :
    (∏ i ∈ Finset.range m, f i) * (∏ i ∈ Finset.range n, f (m + i)) =
      ∏ i ∈ Finset.range (m + n), f i := by
  induction n with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, ← Nat.add_assoc, Finset.prod_range_succ]

private theorem sum_range_add (m n : ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ Finset.range m, f i) + (∑ i ∈ Finset.range n, f (m + i)) =
      ∑ i ∈ Finset.range (m + n), f i := by
  induction n with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, ← Nat.add_assoc, Finset.sum_range_succ]

private theorem sum_rev_range (n : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range n, f (n - 1 - j) = ∑ j ∈ Finset.range n, f j := by
  refine Finset.sum_nbij (fun j => n - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    dsimp only at hab; omega
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_range] at hy
    refine ⟨n - 1 - y, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
    dsimp only; omega
  · intro j _; rfl

private theorem normalize_barker {N : ℕ} (hN : 2 ≤ N) (a : Fin N → ℤ) (hb : IsBarker a) :
    ∃ a' : Fin N → ℤ, IsBarker a' ∧ a' ⟨0, by omega⟩ = 1 ∧ a' ⟨1, by omega⟩ = 1 := by
  rcases hb with ⟨hpm, hacf⟩
  let s0 : ℤ := a ⟨0, by omega⟩
  let a1 : Fin N → ℤ := fun j => s0 * a j
  have hs0_sq : s0 * s0 = 1 := by rcases hpm ⟨0, by omega⟩ with h | h <;> simp [s0, h]
  have ha1_pm : ∀ j, a1 j = 1 ∨ a1 j = -1 := by
    intro j
    rcases hpm ⟨0, by omega⟩ with h0 | h0 <;> rcases hpm j with hj | hj <;> simp [a1, s0, h0, hj]
  have ha1_acf : ∀ v, acf a1 v = acf a v := by
    intro v
    unfold acf
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · dsimp only [a1]
      have : s0 * a j * (s0 * a ⟨j.val + v, h⟩) = (s0 * s0) * (a j * a ⟨j.val + v, h⟩) := by ring
      rw [this, hs0_sq, one_mul]
    · rfl
  let c : ℤ := a1 ⟨1, by omega⟩
  let powc (n : ℕ) : ℤ := if n % 2 = 0 then 1 else c
  have hc_sq : c * c = 1 := by rcases ha1_pm ⟨1, by omega⟩ with h | h <;> simp [c, h]
  have hpowc_pm : ∀ n, powc n = 1 ∨ powc n = -1 := by
    intro n; unfold powc
    rcases ha1_pm ⟨1, by omega⟩ with h | h <;> split_ifs <;> simp [c, h]
  have hpowc_mul : ∀ x y, powc x * powc (x + y) = powc y := by
    intro x y
    unfold powc
    by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
    · have hxy : (x + y) % 2 = 0 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x + y) % 2 ≠ 0 := by omega
      simp [hx, hy, hxy]
    · have hxy : (x + y) % 2 ≠ 0 := by omega
      simp [hx, hy, hxy, hc_sq]
    · have hxy : (x + y) % 2 = 0 := by omega
      simp [hx, hy, hxy]
  let a2 : Fin N → ℤ := fun j => powc j.val * a1 j
  refine ⟨a2, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j
    rcases hpowc_pm j.val with h1 | h1 <;> rcases ha1_pm j with h2 | h2 <;> simp [a2, h1, h2]
  · intro v hv1 hv2
    have hrel : acf a2 v = powc v * acf a1 v := by
      unfold acf
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · dsimp only [a2]
        have : powc j.val * a1 j * (powc (j.val + v) * a1 ⟨j.val + v, h⟩) =
            (powc j.val * powc (j.val + v)) * (a1 j * a1 ⟨j.val + v, h⟩) := by ring
        rw [this, hpowc_mul]
      · ring
    rw [hrel, ha1_acf, abs_mul]
    have habs : |powc v| = 1 := by rcases hpowc_pm v with h | h <;> rw [h] <;> decide
    rw [habs, one_mul]
    exact hacf v hv1 hv2
  · dsimp only [a2, powc, a1]
    simp only [Nat.zero_mod, ↓reduceIte, one_mul]
    exact hs0_sq
  · change c * c = 1
    exact hc_sq

private def acfN (N : ℕ) (A : ℕ → ℤ) (v : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (N - v), A j * A (j + v)

private theorem acfN_eq_acf {N : ℕ} (a : Fin N → ℤ) (v : ℕ) (hv : v < N) :
    acfN N (fun i => if h : i < N then a ⟨i, h⟩ else 0) v = acf a v := by
  unfold acfN acf
  have hdite : ∑ j : Fin N, (if h : j.val + v < N then a j * a ⟨j.val + v, h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val + v < N),
        (if h : j.val + v < N then a j * a ⟨j.val + v, h⟩ else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j.val + v < N <;> simp [h]
  rw [hdite]
  refine Finset.sum_nbij' (fun j => if h : j < N then ⟨j, h⟩ else ⟨0, by omega⟩)
    (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    have hjN : j < N := by omega
    simp only [hjN, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    rw [Finset.mem_range] at hj
    have hjN : j < N := by omega
    simp [hjN]
  · intro x _
    simp [x.isLt]
  · intro j hj
    rw [Finset.mem_range] at hj
    have h1 : j < N := by omega
    have h2 : j + v < N := by omega
    simp [h1, h2]

private theorem two_mul_adj_mod8 (x c1 c2 : ℤ)
    (hx : x = 1 ∨ x = -1) (h1 : c1 = 0 ∨ c1 = 1) (h2 : c2 = 0 ∨ c2 = 1) :
    (2 * x * (1 + (1 - 2 * c1) * (1 - 2 * c2)) - 4 * (1 + c1 + c2)) % 8 = 0 := by
  rcases hx with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

private theorem barker_acf_vals (k : ℕ) (A : ℕ → ℤ)
    (hpm : ∀ i < 2 * k + 1, A i = 1 ∨ A i = -1)
    (hbark : ∀ v, 0 < v → v < 2 * k + 1 → |acfN (2 * k + 1) A v| ≤ 1) :
    (∀ v, 0 < v → v < 2 * k + 1 → v % 2 = 1 → acfN (2 * k + 1) A v = 0) ∧
    (∀ v, 0 < v → v < 2 * k + 1 → v % 2 = 0 → acfN (2 * k + 1) A v = sgn k) := by
  set N := 2 * k + 1
  have hacf_mod4 : ∀ v, 0 < v → v < N →
      (acfN N A v + acfN N A (N - v) - (N : ℤ)) % 4 = 0 := by
    intro v hv1 hv2
    let g (i : ℕ) : ℤ :=
      if i < N - v then A i * A (i + v) else A (i - (N - v)) * A i
    have hg_pm : ∀ i < N, g i = 1 ∨ g i = -1 := by
      intro i hi
      dsimp only [g]
      split_ifs with hlt
      · rcases hpm i hi with h1 | h1 <;> rcases hpm (i + v) (by omega) with h2 | h2 <;>
          simp [h1, h2]
      · rcases hpm (i - (N - v)) (by omega) with h1 | h1 <;> rcases hpm i hi with h2 | h2 <;>
          simp [h1, h2]
    have hsum_g : ∑ i ∈ Finset.range N, g i = acfN N A v + acfN N A (N - v) := by
      have hN_eq : N - v + v = N := by omega
      conv_lhs => rw [← hN_eq]
      rw [← sum_range_add]
      congr 1
      · unfold acfN
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        simp [g, hj]
      · unfold acfN
        have hsub : N - (N - v) = v := by omega
        rw [hsub]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hnot : ¬ (N - v + j < N - v) := by omega
        have hsub2 : N - v + j - (N - v) = j := by omega
        have hadd2 : j + (N - v) = N - v + j := by omega
        simp [g, hnot, hsub2, hadd2]
    have hprod_g : ∏ i ∈ Finset.range N, g i = 1 := by
      have hN_eq : N - v + v = N := by omega
      have hN_eq2 : v + (N - v) = N := by omega
      conv_lhs => rw [← hN_eq]
      rw [← prod_range_add]
      have hp1 : ∏ i ∈ Finset.range (N - v), g i =
          (∏ i ∈ Finset.range (N - v), A i) * (∏ i ∈ Finset.range (N - v), A (v + i)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp [g, hi, Nat.add_comm]
      have hp2 : ∏ i ∈ Finset.range v, g (N - v + i) =
          (∏ i ∈ Finset.range v, A i) * (∏ i ∈ Finset.range v, A (N - v + i)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hnot : ¬ (N - v + i < N - v) := by omega
        have hsub2 : N - v + i - (N - v) = i := by omega
        simp [g, hnot, hsub2]
      rw [hp1, hp2]
      have hrearr :
          ((∏ i ∈ Finset.range (N - v), A i) * (∏ i ∈ Finset.range (N - v), A (v + i))) *
          ((∏ i ∈ Finset.range v, A i) * (∏ i ∈ Finset.range v, A (N - v + i))) =
          ((∏ i ∈ Finset.range (N - v), A i) * (∏ i ∈ Finset.range v, A (N - v + i))) *
          ((∏ i ∈ Finset.range v, A i) * (∏ i ∈ Finset.range (N - v), A (v + i))) := by ring
      rw [hrearr, prod_range_add, prod_range_add, hN_eq, hN_eq2]
      rcases prod_pm1 N A hpm with hP | hP <;> rw [hP] <;> decide
    have h4 := sum_pm1_mod4 N g hg_pm
    rw [hsum_g, hprod_g] at h4
    omega
  have hacf_odd : ∀ v, 0 < v → v < N → v % 2 = 1 → acfN N A v = 0 := by
    intro v hv1 hv2 hodd
    have h2 := sum_pm1_mod2 (N - v) (fun j => A j * A (j + v)) fun j hj => by
      rcases hpm j (by omega) with h1 | h1 <;> rcases hpm (j + v) (by omega) with h2 | h2 <;>
        simp [h1, h2]
    have hbd := hbark v hv1 hv2
    rw [abs_le] at hbd
    change (acfN N A v - ((N - v : ℕ) : ℤ)) % 2 = 0 at h2
    have hev : ((N - v : ℕ) : ℤ) % 2 = 0 := by omega
    omega
  have hacf_even : ∀ v, 0 < v → v < N → v % 2 = 0 → acfN N A v = sgn k := by
    intro v hv1 hv2 hev
    have hnv_odd : (N - v) % 2 = 1 := by omega
    have h0 := hacf_odd (N - v) (by omega) (by omega) hnv_odd
    have h4 := hacf_mod4 v hv1 hv2
    rw [h0] at h4
    have hbd := hbark v hv1 hv2
    rw [abs_le] at hbd
    unfold sgn
    by_cases hk2 : k % 2 = 0 <;> simp only [hk2, ↓reduceIte] <;> omega
  exact ⟨hacf_odd, hacf_even⟩

private theorem barker_skew (k : ℕ) (hk : 1 ≤ k) (A : ℕ → ℤ)
    (hpm : ∀ i < 2 * k + 1, A i = 1 ∨ A i = -1) (hA0 : A 0 = 1)
    (hacf_odd : ∀ v, 0 < v → v < 2 * k + 1 → v % 2 = 1 → acfN (2 * k + 1) A v = 0)
    (hacf_even : ∀ v, 0 < v → v < 2 * k + 1 → v % 2 = 0 → acfN (2 * k + 1) A v = sgn k) :
    ∀ m ≤ 2 * k, A m * A (2 * k - m) = sgn (k + m) := by
  set N := 2 * k + 1
  have hAsq : ∀ i < N, A i * A i = 1 := by
    intro i hi; rcases hpm i hi with h | h <;> rw [h] <;> decide
  have hskew_half : ∀ m ≤ k, A m * A (2 * k - m) = sgn (k + m) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hmk
      by_cases hmk_eq : m = k
      · rw [hmk_eq]
        have hsub : 2 * k - k = k := by omega
        have hev : (k + k) % 2 = 0 := by omega
        rw [hsub, hAsq k (by omega)]
        simp [sgn, hev]
      · have hmlt : m < k := by omega
        by_cases hm0 : m = 0
        · rw [hm0]
          have h2k := hacf_even (2 * k) (by omega) (by omega) (by omega)
          unfold acfN at h2k
          have hsub : N - 2 * k = 1 := by omega
          rw [hsub, Finset.sum_range_one, zero_add] at h2k
          simpa [Nat.sub_zero, Nat.add_zero] using h2k
        · have hv : 0 < 2 * k - m ∧ 2 * k - m < N := by omega
          have hsub : N - (2 * k - m) = m + 1 := by omega
          have hdecomp : acfN N A (2 * k - m) =
              A 0 * A (2 * k - m) + A m * A (2 * k) +
              ∑ j ∈ Finset.range (m - 1), A (j + 1) * A (2 * k - m + (j + 1)) := by
            unfold acfN
            rw [hsub, Finset.sum_range_succ]
            have hfirst : ∑ j ∈ Finset.range m, A j * A (j + (2 * k - m)) =
                A 0 * A (2 * k - m) +
                ∑ j ∈ Finset.range (m - 1), A (j + 1) * A (2 * k - m + (j + 1)) := by
              have hm1 : m = (m - 1) + 1 := by omega
              have hs := Finset.sum_range_succ'
                (fun j => A j * A (j + (2 * k - m))) (m - 1)
              rw [← hm1] at hs
              rw [hs, zero_add, add_comm]
              congr 1
              refine Finset.sum_congr rfl fun j _ => by congr 2; omega
            have h1 : m + (2 * k - m) = 2 * k := by omega
            rw [hfirst, h1]; ring
          have hinter_rw :
              ∑ j ∈ Finset.range (m - 1), A (j + 1) * A (2 * k - m + (j + 1)) =
              ∑ j ∈ Finset.range (m - 1),
                sgn (k + (m - 1 - j)) * (A (j + 1) * A (m - 1 - j)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            have hsk := ih (m - 1 - j) (by omega) (by omega)
            have hidx : 2 * k - m + (j + 1) = 2 * k - (m - 1 - j) := by omega
            rw [hidx]
            have hA_eq : A (2 * k - (m - 1 - j)) = sgn (k + (m - 1 - j)) * A (m - 1 - j) := by
              have : A (2 * k - (m - 1 - j)) =
                  (A (m - 1 - j) * A (m - 1 - j)) * A (2 * k - (m - 1 - j)) := by
                rw [hAsq (m - 1 - j) (by omega), one_mul]
              rw [this, mul_assoc, hsk]; ring
            rw [hA_eq]; ring
          have hA2k : A (2 * k) = sgn k := by
            have h0 := ih 0 (by omega) (by omega)
            rw [hA0, one_mul, Nat.sub_zero, Nat.add_zero] at h0
            exact h0
          by_cases hm_odd : m % 2 = 1
          · have hacf0 : acfN N A (2 * k - m) = 0 :=
              hacf_odd (2 * k - m) hv.1 hv.2 (by omega)
            have hinter0 :
                ∑ j ∈ Finset.range (m - 1),
                  sgn (k + (m - 1 - j)) * (A (j + 1) * A (m - 1 - j)) = 0 := by
              set f := fun j => sgn (k + (m - 1 - j)) * (A (j + 1) * A (m - 1 - j))
              have hrev := sum_rev_range (m - 1) f
              have hneg : ∑ j ∈ Finset.range (m - 1), f (m - 1 - 1 - j) =
                  -∑ j ∈ Finset.range (m - 1), f j := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Finset.mem_range] at hj
                dsimp only [f]
                have h1 : m - 1 - (m - 1 - 1 - j) = j + 1 := by omega
                have h2 : m - 1 - 1 - j + 1 = m - 1 - j := by omega
                have hs : sgn (k + (j + 1)) = -sgn (k + (m - 1 - j)) := by
                  unfold sgn
                  by_cases hp : (k + (m - 1 - j)) % 2 = 0
                  · have : (k + (j + 1)) % 2 ≠ 0 := by omega
                    simp [hp, this]
                  · have : (k + (j + 1)) % 2 = 0 := by omega
                    simp [hp, this]
                rw [h1, h2, hs]; ring
              have : 2 * ∑ j ∈ Finset.range (m - 1), f j = 0 := by linarith
              linarith
            rw [hacf0, hinter_rw, hinter0, add_zero, hA0, one_mul, hA2k] at hdecomp
            have hAeq : A (2 * k - m) = -(A m * sgn k) := by linarith
            rw [hAeq]
            have : A m * -(A m * sgn k) = -(A m * A m) * sgn k := by ring
            rw [this, hAsq m (by omega)]
            have hs : sgn (k + m) = -sgn k := by
              unfold sgn
              by_cases hp : k % 2 = 0
              · have : (k + m) % 2 ≠ 0 := by omega
                simp [hp, this]
              · have : (k + m) % 2 = 0 := by omega
                simp [hp, this]
            rw [hs]; ring
          · set r := m / 2
            have hacf_s : acfN N A (2 * k - m) = sgn k :=
              hacf_even (2 * k - m) hv.1 hv.2 (by omega)
            let f (j : ℕ) : ℤ := sgn (k + (m - 1 - j)) * (A (j + 1) * A (m - 1 - j))
            have hf_sym : ∀ j < r - 1, f (2 * r - 2 - j) = f j := by
              intro j hj
              dsimp only [f]
              have h1 : m - 1 - (2 * r - 2 - j) = j + 1 := by omega
              have h2 : 2 * r - 2 - j + 1 = m - 1 - j := by omega
              have hs : sgn (k + (j + 1)) = sgn (k + (m - 1 - j)) := by
                unfold sgn
                by_cases hp : (k + (m - 1 - j)) % 2 = 0
                · have : (k + (j + 1)) % 2 = 0 := by omega
                  simp [hp, this]
                · have : (k + (j + 1)) % 2 ≠ 0 := by omega
                  simp [hp, this]
              rw [h1, h2, hs]; ring
            have hinter_split : ∑ j ∈ Finset.range (m - 1), f j =
                2 * (∑ j ∈ Finset.range (r - 1), f j) + f (r - 1) := by
              have hlen : m - 1 = (r - 1) + 1 + (r - 1) := by omega
              rw [hlen, ← sum_range_add, Finset.sum_range_succ]
              have hhi : ∑ j ∈ Finset.range (r - 1), f ((r - 1) + 1 + j) =
                  ∑ j ∈ Finset.range (r - 1), f j := by
                rw [← sum_rev_range (r - 1) (fun j => f ((r - 1) + 1 + j))]
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Finset.mem_range] at hj
                have hidx : (r - 1) + 1 + (r - 1 - 1 - j) = 2 * r - 2 - j := by omega
                rw [hidx, hf_sym j hj]
              rw [hhi]; ring
            have hmid : f (r - 1) = sgn (k + r) := by
              dsimp only [f]
              have h1 : m - 1 - (r - 1) = r := by omega
              have h2 : r - 1 + 1 = r := by omega
              rw [h1, h2, hAsq r (by omega), mul_one]
            have hpair_mod4 :
                (2 * (∑ j ∈ Finset.range (r - 1), f j) - 2 * ((r - 1 : ℕ) : ℤ)) % 4 = 0 := by
              have h2 := sum_pm1_mod2 (r - 1) f fun j hj => by
                dsimp only [f]
                rcases sgn_pm (k + (m - 1 - j)) with h1 | h1 <;>
                rcases hpm (j + 1) (by omega) with h2 | h2 <;>
                rcases hpm (m - 1 - j) (by omega) with h3 | h3 <;>
                  simp [h1, h2, h3]
              omega
            have hmod4_int : ((∑ j ∈ Finset.range (m - 1), f j) + sgn k) % 4 = 0 := by
              rw [hinter_split, hmid]
              have hs_kr : sgn (k + r) = sgn k * sgn r := (sgn_mul k r).symm
              rw [hs_kr]
              have hrc : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
              rw [hrc] at hpair_mod4
              unfold sgn
              by_cases hk2 : k % 2 = 0 <;> by_cases hr2 : r % 2 = 0 <;>
                simp only [hk2, hr2, ↓reduceIte] at hpair_mod4 ⊢ <;> omega
            rw [hacf_s, hinter_rw, hA0, one_mul, hA2k] at hdecomp
            have hdec_f : sgn k = A (2 * k - m) + A m * sgn k +
                ∑ j ∈ Finset.range (m - 1), f j := hdecomp
            have hsum2_mod4 : (A (2 * k - m) + A m * sgn k - 2 * sgn k) % 4 = 0 := by
              omega
            have hAm_pm := hpm m (by omega)
            have hA2km_pm := hpm (2 * k - m) (by omega)
            have hs_pm := sgn_pm k
            have hs_eq : sgn (k + m) = sgn k := by
              unfold sgn
              by_cases hk2 : k % 2 = 0
              · have : (k + m) % 2 = 0 := by omega
                simp [hk2, this]
              · have : (k + m) % 2 ≠ 0 := by omega
                simp [hk2, this]
            rw [hs_eq]
            rcases hAm_pm with h1 | h1 <;> rcases hA2km_pm with h2 | h2 <;>
            rcases hs_pm with h3 | h3 <;> rw [h1, h2, h3] at hsum2_mod4 ⊢ <;> omega
  intro m hm
  by_cases hle : m ≤ k
  · exact hskew_half m hle
  · have h := hskew_half (2 * k - m) (by omega)
    have hsub : 2 * k - (2 * k - m) = m := by omega
    rw [hsub, mul_comm] at h
    have hs : sgn (k + (2 * k - m)) = sgn (k + m) := by
      unfold sgn
      by_cases hp : (k + m) % 2 = 0
      · have : (k + (2 * k - m)) % 2 = 0 := by omega
        simp [hp, this]
      · have : (k + (2 * k - m)) % 2 ≠ 0 := by omega
        simp [hp, this]
    rw [h, hs]

private def Sval (A : ℕ → ℤ) (u : ℕ) : ℤ :=
  ∑ j ∈ Finset.range u, sgn j * A j * A (2 * u - j)

private def yval (A : ℕ → ℤ) (t : ℕ) : ℤ := A (t - 1) * A t

private theorem barker_S_and_double (k : ℕ) (hk : 3 ≤ k) (A : ℕ → ℤ)
    (hpm : ∀ i < 2 * k + 1, A i = 1 ∨ A i = -1) (hA0 : A 0 = 1) (hA1 : A 1 = 1)
    (hacf_even : ∀ v, 0 < v → v < 2 * k + 1 → v % 2 = 0 → acfN (2 * k + 1) A v = sgn k)
    (hskew : ∀ m ≤ 2 * k, A m * A (2 * k - m) = sgn (k + m)) :
    (∀ u, 1 ≤ u → u ≤ k - 1 → Sval A u = (u % 2 : ℤ)) ∧
    yval A 1 = 1 ∧ yval A 2 = 1 ∧
    (∀ t, 1 ≤ t → t ≤ 2 * k → yval A (2 * k + 1 - t) = -yval A t) ∧
    (∀ t, 1 ≤ t → t ≤ k - 1 → yval A (2 * t) = yval A t) := by
  set N := 2 * k + 1
  have hAsq : ∀ i < N, A i * A i = 1 := by
    intro i hi; rcases hpm i hi with h | h <;> rw [h] <;> decide
  have hS_eq : ∀ u, 1 ≤ u → u ≤ k - 1 → Sval A u = (u % 2 : ℤ) := by
    intro u hu1 hu2
    have hv : 0 < 2 * k - 2 * u ∧ 2 * k - 2 * u < N := by omega
    have hacf_s := hacf_even (2 * k - 2 * u) hv.1 hv.2 (by omega)
    have hsub : N - (2 * k - 2 * u) = 2 * u + 1 := by omega
    have hrew : acfN N A (2 * k - 2 * u) =
        ∑ j ∈ Finset.range (2 * u + 1), sgn (k + j) * A j * A (2 * u - j) := by
      unfold acfN
      rw [hsub]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hidx : j + (2 * k - 2 * u) = 2 * k - (2 * u - j) := by omega
      rw [hidx]
      have hsk := hskew (2 * u - j) (by omega)
      have hA_eq : A (2 * k - (2 * u - j)) = sgn (k + (2 * u - j)) * A (2 * u - j) := by
        have : A (2 * k - (2 * u - j)) =
            (A (2 * u - j) * A (2 * u - j)) * A (2 * k - (2 * u - j)) := by
          rw [hAsq (2 * u - j) (by omega), one_mul]
        rw [this, mul_assoc, hsk]; ring
      have hs : sgn (k + (2 * u - j)) = sgn (k + j) := by
        unfold sgn
        by_cases hp : (k + j) % 2 = 0
        · have : (k + (2 * u - j)) % 2 = 0 := by omega
          simp [hp, this]
        · have : (k + (2 * u - j)) % 2 ≠ 0 := by omega
          simp [hp, this]
      rw [hA_eq, hs]; ring
    have hsplit : ∑ j ∈ Finset.range (2 * u + 1), sgn (k + j) * A j * A (2 * u - j) =
        2 * sgn k * Sval A u + sgn k * sgn u := by
      have hlen : 2 * u + 1 = (u + 1) + u := by omega
      rw [hlen, ← sum_range_add, Finset.sum_range_succ]
      have hlo : ∑ j ∈ Finset.range u, sgn (k + j) * A j * A (2 * u - j) = sgn k * Sval A u := by
        unfold Sval
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← sgn_mul]; ring
      have hhi : ∑ j ∈ Finset.range u, sgn (k + (u + 1 + j)) * A (u + 1 + j) *
          A (2 * u - (u + 1 + j)) = sgn k * Sval A u := by
        rw [← sum_rev_range u (fun j => sgn (k + (u + 1 + j)) * A (u + 1 + j) *
            A (2 * u - (u + 1 + j)))]
        unfold Sval
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h1 : u + 1 + (u - 1 - j) = 2 * u - j := by omega
        have h2 : 2 * u - (2 * u - j) = j := by omega
        have hs : sgn (k + (2 * u - j)) = sgn k * sgn j := by
          rw [sgn_mul]
          unfold sgn
          by_cases hp : (k + j) % 2 = 0
          · have : (k + (2 * u - j)) % 2 = 0 := by omega
            simp [hp, this]
          · have : (k + (2 * u - j)) % 2 ≠ 0 := by omega
            simp [hp, this]
        rw [h1, h2, hs]; ring
      have hmid : sgn (k + u) * A u * A (2 * u - u) = sgn k * sgn u := by
        have hsubu : 2 * u - u = u := by omega
        rw [hsubu, mul_assoc, hAsq u (by omega), mul_one, ← sgn_mul]
      rw [hlo, hhi, hmid]; ring
    rw [hacf_s, hsplit] at hrew
    have hmul : sgn k * sgn k = sgn k * (2 * sgn k * Sval A u + sgn k * sgn u) :=
      congrArg (fun x => sgn k * x) hrew
    have hsimp : sgn k * (2 * sgn k * Sval A u + sgn k * sgn u) =
        2 * (sgn k * sgn k) * Sval A u + (sgn k * sgn k) * sgn u := by ring
    rw [hsimp, sgn_sq] at hmul
    unfold sgn at hmul
    by_cases hu_ev : u % 2 = 0 <;> simp only [hu_ev, ↓reduceIte] at hmul <;> omega
  let e (j : ℕ) : ℤ := if A j = 1 then 0 else 1
  have hAe : ∀ j < N, A j = 1 - 2 * e j := by
    intro j hj; dsimp only [e]; rcases hpm j hj with h | h <;> simp [h]
  let T (u : ℕ) : ℤ := ∑ j ∈ Finset.range u, (e j + e (2 * u - j))
  have hT_even : ∀ u, 1 ≤ u → u ≤ k - 1 → T u % 2 = 0 := by
    intro u hu1 hu2
    have hSu := hS_eq u hu1 hu2
    have hmod4 : (Sval A u - (u % 2 : ℤ) - 2 * T u) % 4 = 0 := by
      have hsum4 := sum_mod_zero 4 u
        (fun j => sgn j * A j * A (2 * u - j) - sgn j - 2 * (e j + e (2 * u - j)))
        fun j hj => by
          rw [hAe j (by omega), hAe (2 * u - j) (by omega)]
          rcases sgn_pm j with hs | hs <;> rw [hs] <;> dsimp only [e] <;> split_ifs <;> decide
      have hexp : ∑ j ∈ Finset.range u,
          (sgn j * A j * A (2 * u - j) - sgn j - 2 * (e j + e (2 * u - j))) =
          Sval A u - (u % 2 : ℤ) - 2 * T u := by
        unfold Sval
        dsimp only [T]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_sgn_range, ← Finset.mul_sum]
      rw [← hexp]; exact hsum4
    rw [hSu] at hmod4
    omega
  have hy_pm : ∀ t, 1 ≤ t → t ≤ 2 * k → yval A t = 1 ∨ yval A t = -1 := by
    intro t ht1 ht2
    unfold yval
    rcases hpm (t - 1) (by omega) with h1 | h1 <;> rcases hpm t (by omega) with h2 | h2 <;>
      simp [h1, h2]
  have hy_eq_e : ∀ t, 1 ≤ t → t ≤ 2 * k → (yval A t = 1 ↔ (e (t - 1) + e t) % 2 = 0) := by
    intro t ht1 ht2
    unfold yval; dsimp only [e]
    rcases hpm (t - 1) (by omega) with h1 | h1 <;> rcases hpm t (by omega) with h2 | h2 <;>
      simp [h1, h2]
  have hy1 : yval A 1 = 1 := by unfold yval; rw [hA0, hA1]; decide
  have hy2 : yval A 2 = 1 := by
    have hS1 := hS_eq 1 (by omega) (by omega)
    unfold Sval at hS1
    rw [Finset.sum_range_one] at hS1
    simp only [sgn, Nat.zero_mod, ↓reduceIte, one_mul, hA0, Nat.sub_zero] at hS1
    unfold yval; rw [hA1, one_mul]; exact hS1
  have hy_skew : ∀ t, 1 ≤ t → t ≤ 2 * k → yval A (N - t) = -yval A t := by
    intro t ht1 ht2
    unfold yval
    have h1 : N - t - 1 = 2 * k - t := by omega
    have h2 : N - t = 2 * k - (t - 1) := by omega
    rw [h1, h2]
    have hsk1 := hskew t (by omega)
    have hsk2 := hskew (t - 1) (by omega)
    have hA1' : A (2 * k - t) = sgn (k + t) * A t := by
      have : A (2 * k - t) = (A t * A t) * A (2 * k - t) := by rw [hAsq t (by omega), one_mul]
      rw [this, mul_assoc, hsk1]; ring
    have hA2' : A (2 * k - (t - 1)) = sgn (k + (t - 1)) * A (t - 1) := by
      have : A (2 * k - (t - 1)) = (A (t - 1) * A (t - 1)) * A (2 * k - (t - 1)) := by
        rw [hAsq (t - 1) (by omega), one_mul]
      rw [this, mul_assoc, hsk2]; ring
    have hsp : sgn (k + t) * sgn (k + (t - 1)) = -1 := by
      have hkt : k + t = (k + (t - 1)) + 1 := by omega
      rw [hkt, sgn_succ]
      have : -sgn (k + (t - 1)) * sgn (k + (t - 1)) = -(sgn (k + (t - 1)) * sgn (k + (t - 1))) := by
        ring
      rw [this, sgn_sq]
    rw [hA1', hA2']
    have : sgn (k + t) * A t * (sgn (k + (t - 1)) * A (t - 1)) =
        (sgn (k + t) * sgn (k + (t - 1))) * (A (t - 1) * A t) := by ring
    rw [this, hsp]; ring
  have hy_double : ∀ t, 1 ≤ t → t ≤ k - 1 → yval A (2 * t) = yval A t := by
    intro t ht1 ht2
    by_cases ht_eq1 : t = 1
    · rw [ht_eq1, hy1, hy2]
    · set u := t - 1
      have hTu := hT_even u (by omega) (by omega)
      have hTu1 := hT_even (u + 1) (by omega) (by omega)
      have hTu_sum : T u = (∑ j ∈ Finset.range u, e j) +
          ∑ j ∈ Finset.range u, e (u + 1 + j) := by
        dsimp only [T]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [← sum_rev_range u (fun j => e (2 * u - j))]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        congr 1; omega
      have hTu1_sum : T (u + 1) = (∑ j ∈ Finset.range (u + 1), e j) +
          ∑ j ∈ Finset.range (u + 1), e (u + 2 + j) := by
        dsimp only [T]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [← sum_rev_range (u + 1) (fun j => e (2 * (u + 1) - j))]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        congr 1; omega
      have hT_diff : T u + T (u + 1) =
          2 * (∑ j ∈ Finset.range u, e j) +
          2 * (∑ j ∈ Finset.range (u - 1), e (u + 2 + j)) +
          e u + e (u + 1) + e (2 * u + 1) + e (2 * u + 2) := by
        rw [hTu_sum, hTu1_sum, Finset.sum_range_succ (n := u)]
        have h1 : ∑ j ∈ Finset.range u, e (u + 1 + j) =
            e (u + 1) + ∑ j ∈ Finset.range (u - 1), e (u + 2 + j) := by
          have hu_eq : u = (u - 1) + 1 := by omega
          have hs := Finset.sum_range_succ' (fun j => e (u + 1 + j)) (u - 1)
          rw [← hu_eq] at hs
          rw [hs, Nat.add_zero, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by congr 1; omega
        have h2 : ∑ j ∈ Finset.range (u + 1), e (u + 2 + j) =
            (∑ j ∈ Finset.range (u - 1), e (u + 2 + j)) + e (2 * u + 1) + e (2 * u + 2) := by
          have hu1_eq : u + 1 = (u - 1) + 1 + 1 := by omega
          have hs1 := Finset.sum_range_succ (fun j => e (u + 2 + j)) ((u - 1) + 1)
          have hs2 := Finset.sum_range_succ (fun j => e (u + 2 + j)) (u - 1)
          rw [← hu1_eq] at hs1
          rw [hs1, hs2]
          have ha : u + 2 + (u - 1) = 2 * u + 1 := by omega
          have hb : u + 2 + (u - 1 + 1) = 2 * u + 2 := by omega
          rw [ha, hb]
        rw [h1, h2]; ring
      have he4 : (e u + e (u + 1) + e (2 * u + 1) + e (2 * u + 2)) % 2 = 0 := by omega
      have htu1 : t - 1 = u := by omega
      have htu2 : t = u + 1 := by omega
      have htu3 : 2 * t - 1 = 2 * u + 1 := by omega
      have htu4 : 2 * t = 2 * u + 2 := by omega
      have hiff1 := hy_eq_e t ht1 (by omega)
      have hiff2 := hy_eq_e (2 * t) (by omega) (by omega)
      rw [htu1, htu2] at hiff1
      rw [htu3, htu4] at hiff2
      rcases hy_pm t ht1 (by omega) with hyt | hyt <;>
      rcases hy_pm (2 * t) (by omega) (by omega) with hy2t | hy2t
      · rw [hyt, hy2t]
      · exfalso
        rw [htu2] at hyt; rw [htu4] at hy2t
        have h1 : (e u + e (u + 1)) % 2 = 0 := hiff1.mp hyt
        have h2 : (e (2 * u + 1) + e (2 * u + 2)) % 2 ≠ 0 := by
          intro h; rw [hiff2.mpr h] at hy2t; omega
        omega
      · exfalso
        rw [htu2] at hyt; rw [htu4] at hy2t
        have h1 : (e u + e (u + 1)) % 2 ≠ 0 := by
          intro h; rw [hiff1.mpr h] at hyt; omega
        have h2 : (e (2 * u + 1) + e (2 * u + 2)) % 2 = 0 := hiff2.mp hy2t
        omega
      · rw [hyt, hy2t]
  exact ⟨hS_eq, hy1, hy2, hy_skew, hy_double⟩

private theorem barker_mod8_contra (k : ℕ) (A : ℕ → ℤ)
    (hpm : ∀ i < 2 * k + 1, A i = 1 ∨ A i = -1)
    (hS_eq : ∀ u, 1 ≤ u → u ≤ k - 1 → Sval A u = (u % 2 : ℤ))
    (hy_double : ∀ t, 1 ≤ t → t ≤ k - 1 → yval A (2 * t) = yval A t)
    (p q : ℕ) (hp3 : 3 ≤ p) (hpq : p < q) (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1)
    (hndiv : ¬ (p ∣ q)) (hsum_le : p + q ≤ 2 * k - 2)
    (hyp : yval A p = -1) (hyq : yval A q = -1)
    (hmin : ∀ t, 1 ≤ t → t < q → ¬ (p ∣ t) → yval A t = 1) : False := by
  set N := 2 * k + 1
  have hAsq : ∀ i < N, A i * A i = 1 := by
    intro i hi; rcases hpm i hi with h | h <;> rw [h] <;> decide
  have hy_pm : ∀ t, 1 ≤ t → t ≤ 2 * k → yval A t = 1 ∨ yval A t = -1 := by
    intro t ht1 ht2; unfold yval
    rcases hpm (t - 1) (by omega) with h1 | h1 <;> rcases hpm t (by omega) with h2 | h2 <;>
      simp [h1, h2]
  let b (t : ℕ) : ℤ := if yval A t = 1 then 0 else 1
  have hb01 : ∀ t, b t = 0 ∨ b t = 1 := by intro t; dsimp only [b]; split_ifs <;> simp
  have hy_b : ∀ t, 1 ≤ t → t ≤ 2 * k → yval A t = 1 - 2 * b t := by
    intro t ht1 ht2; dsimp only [b]; rcases hy_pm t ht1 ht2 with h | h <;> simp [h]
  have hb_double : ∀ t, 1 ≤ t → t ≤ k - 1 → b (2 * t) = b t := by
    intro t ht1 ht2; dsimp only [b]; rw [hy_double t ht1 ht2]
  have hA_step : ∀ t, 1 ≤ t → t ≤ 2 * k → A t = A (t - 1) * yval A t := by
    intro t ht1 ht2; unfold yval
    rw [← mul_assoc, hAsq (t - 1) (by omega), one_mul]
  have hA_two_step : ∀ t, 2 ≤ t → t ≤ 2 * k → A t = A (t - 2) * (yval A (t - 1) * yval A t) := by
    intro t ht1 ht2
    rw [hA_step t (by omega) ht2, hA_step (t - 1) (by omega) (by omega), mul_assoc]
    congr 2
  have hS_pair : ∀ v, 1 ≤ v → v ≤ k - 1 →
      Sval A v = 2 * (∑ r ∈ Finset.range (v / 2),
          A (2 * r) * A (2 * v - 2 * r - 1) * (b (2 * r + 1) - b (v - r))) +
        if v % 2 = 1 then A (v - 1) * A (v + 1) else 0 := by
    intro v hv1 hv2
    have hpair_step : ∀ m, 2 * m ≤ v →
        ∑ j ∈ Finset.range (2 * m), sgn j * A j * A (2 * v - j) =
        2 * ∑ r ∈ Finset.range m,
          A (2 * r) * A (2 * v - 2 * r - 1) * (b (2 * r + 1) - b (v - r)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hlen : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
        rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega),
            Finset.sum_range_succ, mul_add]
        have hs1 : sgn (2 * m) = 1 := sgn_two_mul m
        have hs2 : sgn (2 * m + 1) = -1 := by rw [sgn_succ, sgn_two_mul]
        rw [hs1, hs2]
        have hstep1 : A (2 * m + 1) = A (2 * m) * yval A (2 * m + 1) := by
          have := hA_step (2 * m + 1) (by omega) (by omega); simpa using this
        have hstep2 : A (2 * v - 2 * m) = A (2 * v - 2 * m - 1) * yval A (2 * v - 2 * m) :=
          hA_step (2 * v - 2 * m) (by omega) (by omega)
        have hsub : 2 * v - (2 * m + 1) = 2 * v - 2 * m - 1 := by omega
        have hyd : yval A (2 * v - 2 * m) = yval A (v - m) := by
          have h2 : 2 * v - 2 * m = 2 * (v - m) := by omega
          rw [h2, hy_double (v - m) (by omega) (by omega)]
        rw [hsub, hstep1, hstep2, hyd,
            hy_b (2 * m + 1) (by omega) (by omega), hy_b (v - m) (by omega) (by omega)]
        ring
    unfold Sval
    by_cases hv_odd : v % 2 = 1
    · have hv_eq : v = 2 * (v / 2) + 1 := by omega
      have hs := Finset.sum_range_succ (fun j => sgn j * A j * A (2 * v - j)) (2 * (v / 2))
      rw [← hv_eq] at hs
      rw [hs, hpair_step (v / 2) (by omega)]
      simp only [hv_odd, ↓reduceIte]
      have h1 : 2 * (v / 2) = v - 1 := by omega
      have h2 : 2 * v - (v - 1) = v + 1 := by omega
      have hs0 : sgn (2 * (v / 2)) = 1 := sgn_two_mul (v / 2)
      rw [hs0, h1, h2, one_mul]
    · have hv_eq : v = 2 * (v / 2) := by omega
      have hs := hpair_step (v / 2) (by omega)
      rw [← hv_eq] at hs
      rw [hs]; simp [hv_odd]
  set u := (p + q) / 2
  have h2u : 2 * u = p + q := by omega
  have hu_ge : p + 1 ≤ u := by omega
  have hu_lt_q : u < q := by omega
  have hu_le : u ≤ k - 1 := by omega
  have hp_ndiv_u : ¬ (p ∣ u) := by
    intro hd
    rcases hd with ⟨c, hc⟩
    have hq_eq : q = p * (2 * c - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have : p * (2 * c) = 2 * (p * c) := by ring
      rw [this]; omega
    exact hndiv ⟨2 * c - 1, hq_eq⟩
  have hbu0 : b u = 0 := by
    dsimp only [b]; rw [hmin u (by omega) hu_lt_q hp_ndiv_u]; rfl
  have hbp1 : b p = 1 := by dsimp only [b]; rw [hyp]; rfl
  have hbq1 : b q = 1 := by dsimp only [b]; rw [hyq]; rfl
  let Xodd : ℤ :=
    ∑ r ∈ Finset.range (u / 2), b (2 * r + 1) * (1 + b (2 * u - 2 * r - 2) + b (2 * u - 2 * r - 1))
  let Xright : ℤ :=
    ∑ r ∈ Finset.range ((u - 1) / 2), b (u - (r + 1)) * (1 + b (2 * r + 1) + b (2 * r + 2))
  have hmod8 : (Sval A u + Sval A (u - 1) - (1 + 4 * (Xodd + Xright))) % 8 = 0 := by
    rw [hS_pair u (by omega) hu_le, hS_pair (u - 1) (by omega) (by omega)]
    have hpair_odd : ∀ r < (u - 1) / 2,
        (2 * (A (2 * r) * A (2 * u - 2 * r - 1) * b (2 * r + 1) +
              A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * b (2 * r + 1)) -
         4 * (b (2 * r + 1) * (1 + b (2 * u - 2 * r - 2) + b (2 * u - 2 * r - 1)))) % 8 = 0 := by
      intro r hr
      have hstep := hA_two_step (2 * u - 2 * r - 1) (by omega) (by omega)
      have hidx1 : 2 * u - 2 * r - 1 - 2 = 2 * (u - 1) - 2 * r - 1 := by omega
      have hidx2 : 2 * u - 2 * r - 1 - 1 = 2 * u - 2 * r - 2 := by omega
      rw [hidx1, hidx2] at hstep
      rw [hstep, hy_b (2 * u - 2 * r - 2) (by omega) (by omega),
          hy_b (2 * u - 2 * r - 1) (by omega) (by omega)]
      have hpm_x : A (2 * r) * A (2 * (u - 1) - 2 * r - 1) = 1 ∨
          A (2 * r) * A (2 * (u - 1) - 2 * r - 1) = -1 := by
        rcases hpm (2 * r) (by omega) with h1 | h1 <;>
        rcases hpm (2 * (u - 1) - 2 * r - 1) (by omega) with h2 | h2 <;> simp [h1, h2]
      have hadj := two_mul_adj_mod8 (A (2 * r) * A (2 * (u - 1) - 2 * r - 1))
        (b (2 * u - 2 * r - 2)) (b (2 * u - 2 * r - 1)) hpm_x (hb01 _) (hb01 _)
      rcases hb01 (2 * r + 1) with hb | hb <;> rw [hb]
      · simp
      · have heq : 2 * (A (2 * r) * (A (2 * (u - 1) - 2 * r - 1) *
              ((1 - 2 * b (2 * u - 2 * r - 2)) * (1 - 2 * b (2 * u - 2 * r - 1)))) * 1 +
            A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * 1) -
            4 * (1 * (1 + b (2 * u - 2 * r - 2) + b (2 * u - 2 * r - 1))) =
            2 * (A (2 * r) * A (2 * (u - 1) - 2 * r - 1)) *
              (1 + (1 - 2 * b (2 * u - 2 * r - 2)) * (1 - 2 * b (2 * u - 2 * r - 1))) -
            4 * (1 + b (2 * u - 2 * r - 2) + b (2 * u - 2 * r - 1)) := by ring
        rw [heq]; exact hadj
    have hpair_right : ∀ r < u / 2 - 1,
        (2 * (A (2 * (r + 1)) * A (2 * u - 2 * (r + 1) - 1) * (-b (u - (r + 1))) +
              A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * (-b (u - 1 - r))) -
         4 * (b (u - (r + 1)) * (1 + b (2 * r + 1) + b (2 * r + 2)))) % 8 = 0 := by
      intro r hr
      have hidx_eq : 2 * u - 2 * (r + 1) - 1 = 2 * (u - 1) - 2 * r - 1 := by omega
      have hidx_b : u - 1 - r = u - (r + 1) := by omega
      rw [hidx_eq, hidx_b]
      have hstep := hA_two_step (2 * (r + 1)) (by omega) (by omega)
      have h1 : 2 * (r + 1) - 2 = 2 * r := by omega
      have h2 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      have h3 : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [h1, h2, h3] at hstep
      rw [h3, hstep, hy_b (2 * r + 1) (by omega) (by omega),
          hy_b (2 * r + 2) (by omega) (by omega)]
      have hpm_x : -(A (2 * r) * A (2 * (u - 1) - 2 * r - 1)) = 1 ∨
          -(A (2 * r) * A (2 * (u - 1) - 2 * r - 1)) = -1 := by
        rcases hpm (2 * r) (by omega) with ha | ha <;>
        rcases hpm (2 * (u - 1) - 2 * r - 1) (by omega) with hb | hb <;> simp [ha, hb]
      have hadj := two_mul_adj_mod8 (-(A (2 * r) * A (2 * (u - 1) - 2 * r - 1)))
        (b (2 * r + 1)) (b (2 * r + 2)) hpm_x (hb01 _) (hb01 _)
      rcases hb01 (u - (r + 1)) with hb | hb <;> rw [hb]
      · simp
      · have heq : 2 * (A (2 * r) * ((1 - 2 * b (2 * r + 1)) * (1 - 2 * b (2 * r + 2))) *
              A (2 * (u - 1) - 2 * r - 1) * -1 +
            A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * -1) -
            4 * (1 * (1 + b (2 * r + 1) + b (2 * r + 2))) =
            2 * -(A (2 * r) * A (2 * (u - 1) - 2 * r - 1)) *
              (1 + (1 - 2 * b (2 * r + 1)) * (1 - 2 * b (2 * r + 2))) -
            4 * (1 + b (2 * r + 1) + b (2 * r + 2)) := by ring
        rw [heq]; exact hadj
    by_cases hu_even : u % 2 = 0
    · set h := u / 2
      have hu1_div : (u - 1) / 2 = h - 1 := by omega
      have hu_odd : u % 2 ≠ 1 := by omega
      have hu1_odd : (u - 1) % 2 = 1 := by omega
      simp only [hu_odd, hu1_odd, ↓reduceIte, add_zero]
      have hsplit_u : ∑ r ∈ Finset.range h,
          A (2 * r) * A (2 * u - 2 * r - 1) * (b (2 * r + 1) - b (u - r)) =
          (∑ r ∈ Finset.range (h - 1), A (2 * r) * A (2 * u - 2 * r - 1) * b (2 * r + 1)) +
          A (2 * (h - 1)) * A (2 * u - 2 * (h - 1) - 1) * b (2 * (h - 1) + 1) +
          (∑ r ∈ Finset.range (h - 1),
            A (2 * (r + 1)) * A (2 * u - 2 * (r + 1) - 1) * (-b (u - (r + 1)))) := by
        have hsum_sub : ∑ r ∈ Finset.range h,
            A (2 * r) * A (2 * u - 2 * r - 1) * (b (2 * r + 1) - b (u - r)) =
            (∑ r ∈ Finset.range h, A (2 * r) * A (2 * u - 2 * r - 1) * b (2 * r + 1)) +
            ∑ r ∈ Finset.range h, A (2 * r) * A (2 * u - 2 * r - 1) * (-b (u - r)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsum_sub]
        have hh1 : h = (h - 1) + 1 := by omega
        have hpart1 : ∑ r ∈ Finset.range h, A (2 * r) * A (2 * u - 2 * r - 1) * b (2 * r + 1) =
            (∑ r ∈ Finset.range (h - 1), A (2 * r) * A (2 * u - 2 * r - 1) * b (2 * r + 1)) +
            A (2 * (h - 1)) * A (2 * u - 2 * (h - 1) - 1) * b (2 * (h - 1) + 1) := by
          have hs := Finset.sum_range_succ
            (fun r => A (2 * r) * A (2 * u - 2 * r - 1) * b (2 * r + 1)) (h - 1)
          rwa [← hh1] at hs
        have hpart2 : ∑ r ∈ Finset.range h, A (2 * r) * A (2 * u - 2 * r - 1) * (-b (u - r)) =
            ∑ r ∈ Finset.range (h - 1),
              A (2 * (r + 1)) * A (2 * u - 2 * (r + 1) - 1) * (-b (u - (r + 1))) := by
          have hs := Finset.sum_range_succ'
            (fun r => A (2 * r) * A (2 * u - 2 * r - 1) * (-b (u - r))) (h - 1)
          rw [← hh1] at hs
          rw [hs]; simp [hbu0]
        rw [hpart1, hpart2]
      have hsplit_u1 : ∑ r ∈ Finset.range ((u - 1) / 2),
          A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * (b (2 * r + 1) - b (u - 1 - r)) =
          (∑ r ∈ Finset.range (h - 1), A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * b (2 * r + 1)) +
          ∑ r ∈ Finset.range (h - 1),
            A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * (-b (u - 1 - r)) := by
        rw [hu1_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hXodd_split : Xodd =
          (∑ r ∈ Finset.range (h - 1),
            b (2 * r + 1) * (1 + b (2 * u - 2 * r - 2) + b (2 * u - 2 * r - 1))) +
          b (2 * (h - 1) + 1) * (1 + b u + b (u + 1)) := by
        dsimp only [Xodd]
        have hh1 : u / 2 = (h - 1) + 1 := by omega
        rw [hh1, Finset.sum_range_succ]
        have h1 : 2 * u - 2 * (h - 1) - 2 = u := by omega
        have h2 : 2 * u - 2 * (h - 1) - 1 = u + 1 := by omega
        rw [h1, h2]
      have hmid_mod8 :
          (2 * (A (2 * (h - 1)) * A (2 * u - 2 * (h - 1) - 1) * b (2 * (h - 1) + 1)) +
           A (u - 1 - 1) * A (u - 1 + 1) -
           (1 + 4 * (b (2 * (h - 1) + 1) * (1 + b u + b (u + 1))))) % 8 = 0 := by
        have h4 : 2 * (h - 1) + 1 = u - 1 := by omega
        have h5 : 2 * u - 2 * (h - 1) - 1 = u + 1 := by omega
        have h1 : 2 * (h - 1) = u - 2 := by omega
        have h2 : u - 1 - 1 = u - 2 := by omega
        have h3 : u - 1 + 1 = u := by omega
        rw [h4, h5, h1, h2, h3]
        have hAu := hA_two_step u (by omega) (by omega)
        have hAu1 : A (u + 1) = A u * yval A (u + 1) := by
          have := hA_step (u + 1) (by omega) (by omega); simpa using this
        rw [hAu1, hAu, hy_b (u - 1) (by omega) (by omega), hy_b u (by omega) (by omega),
            hy_b (u + 1) (by omega) (by omega), hbu0]
        have hsq := hAsq (u - 2) (by omega)
        have hsimp : 2 * (A (u - 2) * (A (u - 2) * ((1 - 2 * b (u - 1)) * (1 - 2 * 0)) *
              (1 - 2 * b (u + 1))) * b (u - 1)) +
            A (u - 2) * (A (u - 2) * ((1 - 2 * b (u - 1)) * (1 - 2 * 0))) =
            (A (u - 2) * A (u - 2)) * (2 * (1 - 2 * b (u - 1)) * (1 - 2 * b (u + 1)) * b (u - 1) +
              (1 - 2 * b (u - 1))) := by ring
        rw [hsimp, hsq, one_mul]
        rcases hb01 (u - 1) with hb1 | hb1 <;> rcases hb01 (u + 1) with hb2 | hb2 <;>
          rw [hb1, hb2] <;> decide
      have hS1 := sum_mod_zero 8 (h - 1) _ fun r hr => hpair_odd r (by omega)
      have hS2 := sum_mod_zero 8 (h - 1) _ fun r hr => hpair_right r (by omega)
      change (2 * (∑ r ∈ Finset.range h, _) + _ - _) % 8 = 0
      rw [hsplit_u, hsplit_u1, hXodd_split]
      dsimp only [Xright]
      rw [hu1_div]
      set SA := ∑ r ∈ Finset.range (h - 1), A (2 * r) * A (2 * u - 2 * r - 1) * b (2 * r + 1)
      set SB := ∑ r ∈ Finset.range (h - 1),
        A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * b (2 * r + 1)
      set SC := ∑ r ∈ Finset.range (h - 1),
        A (2 * (r + 1)) * A (2 * u - 2 * (r + 1) - 1) * (-b (u - (r + 1)))
      set SD := ∑ r ∈ Finset.range (h - 1),
        A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * (-b (u - 1 - r))
      set SX := ∑ r ∈ Finset.range (h - 1),
        b (2 * r + 1) * (1 + b (2 * u - 2 * r - 2) + b (2 * u - 2 * r - 1))
      set SY := ∑ r ∈ Finset.range (h - 1),
        b (u - (r + 1)) * (1 + b (2 * r + 1) + b (2 * r + 2))
      have hS1' : (2 * (SA + SB) - 4 * SX) % 8 = 0 := by
        simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          SA, SB, SX] using hS1
      have hS2' : (2 * (SC + SD) - 4 * SY) % 8 = 0 := by
        simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          SC, SD, SY] using hS2
      omega
    · set h := u / 2
      have hu1_div : (u - 1) / 2 = h := by omega
      have hu_odd : u % 2 = 1 := by omega
      have hu1_odd : (u - 1) % 2 ≠ 1 := by omega
      simp only [hu_odd, hu1_odd, ↓reduceIte, add_zero]
      have hsplit_u : ∑ r ∈ Finset.range h,
          A (2 * r) * A (2 * u - 2 * r - 1) * (b (2 * r + 1) - b (u - r)) =
          (∑ r ∈ Finset.range h, A (2 * r) * A (2 * u - 2 * r - 1) * b (2 * r + 1)) +
          ∑ r ∈ Finset.range (h - 1),
            A (2 * (r + 1)) * A (2 * u - 2 * (r + 1) - 1) * (-b (u - (r + 1))) := by
        have hsum_sub : ∑ r ∈ Finset.range h,
            A (2 * r) * A (2 * u - 2 * r - 1) * (b (2 * r + 1) - b (u - r)) =
            (∑ r ∈ Finset.range h, A (2 * r) * A (2 * u - 2 * r - 1) * b (2 * r + 1)) +
            ∑ r ∈ Finset.range h, A (2 * r) * A (2 * u - 2 * r - 1) * (-b (u - r)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsum_sub]
        have hh1 : h = (h - 1) + 1 := by omega
        have hpart2 : ∑ r ∈ Finset.range h, A (2 * r) * A (2 * u - 2 * r - 1) * (-b (u - r)) =
            ∑ r ∈ Finset.range (h - 1),
              A (2 * (r + 1)) * A (2 * u - 2 * (r + 1) - 1) * (-b (u - (r + 1))) := by
          have hs := Finset.sum_range_succ'
            (fun r => A (2 * r) * A (2 * u - 2 * r - 1) * (-b (u - r))) (h - 1)
          rw [← hh1] at hs
          rw [hs]; simp [hbu0]
        rw [hpart2]
      have hsplit_u1 : ∑ r ∈ Finset.range ((u - 1) / 2),
          A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * (b (2 * r + 1) - b (u - 1 - r)) =
          (∑ r ∈ Finset.range h, A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * b (2 * r + 1)) +
          (∑ r ∈ Finset.range (h - 1),
            A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * (-b (u - 1 - r))) +
          A (2 * (h - 1)) * A (2 * (u - 1) - 2 * (h - 1) - 1) * (-b (u - 1 - (h - 1))) := by
        rw [hu1_div]
        have hsum_sub : ∑ r ∈ Finset.range h,
            A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * (b (2 * r + 1) - b (u - 1 - r)) =
            (∑ r ∈ Finset.range h, A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * b (2 * r + 1)) +
            ∑ r ∈ Finset.range h, A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * (-b (u - 1 - r)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsum_sub]
        have hh1 : h = (h - 1) + 1 := by omega
        have hs := Finset.sum_range_succ
          (fun r => A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * (-b (u - 1 - r))) (h - 1)
        rw [← hh1] at hs
        rw [hs, add_assoc]
      have hXright_split : Xright =
          (∑ r ∈ Finset.range (h - 1), b (u - (r + 1)) * (1 + b (2 * r + 1) + b (2 * r + 2))) +
          b (h + 1) * (1 + b (2 * h - 1) + b (2 * h)) := by
        dsimp only [Xright]
        have hh1 : (u - 1) / 2 = (h - 1) + 1 := by omega
        rw [hh1, Finset.sum_range_succ]
        have h1 : u - (h - 1 + 1) = h + 1 := by omega
        have h2 : 2 * (h - 1) + 1 = 2 * h - 1 := by omega
        have h3 : 2 * (h - 1) + 2 = 2 * h := by omega
        rw [h1, h2, h3]
      have hmid_mod8 :
          (A (u - 1) * A (u + 1) +
           2 * (A (2 * (h - 1)) * A (2 * (u - 1) - 2 * (h - 1) - 1) * (-b (u - 1 - (h - 1)))) -
           (1 + 4 * (b (h + 1) * (1 + b (2 * h - 1) + b (2 * h))))) % 8 = 0 := by
        have h4 : 2 * (u - 1) - 2 * (h - 1) - 1 = u := by omega
        have h5 : u - 1 - (h - 1) = h + 1 := by omega
        have h1 : u - 1 = 2 * h := by omega
        have h2 : u + 1 = 2 * (h + 1) := by omega
        have h3 : 2 * (h - 1) = 2 * h - 2 := by omega
        rw [h4, h5, h1, h2, h3]
        have hAu1 : A (2 * (h + 1)) = A (2 * h) * (yval A u * yval A (2 * (h + 1))) := by
          have := hA_two_step (2 * (h + 1)) (by omega) (by omega)
          have ha : 2 * (h + 1) - 2 = 2 * h := by omega
          have hb : 2 * (h + 1) - 1 = u := by omega
          rw [ha, hb] at this; exact this
        have hA2h : A (2 * h) = A (2 * h - 2) * (yval A (2 * h - 1) * yval A (2 * h)) :=
          hA_two_step (2 * h) (by omega) (by omega)
        have hAu : A u = A (2 * h) * yval A u := by
          have := hA_step u (by omega) (by omega)
          have ha : u - 1 = 2 * h := by omega
          rw [ha] at this; exact this
        rw [hAu1, hAu, hA2h, hy_double (h + 1) (by omega) (by omega),
            hy_b u (by omega) (by omega), hy_b (h + 1) (by omega) (by omega),
            hy_b (2 * h - 1) (by omega) (by omega), hy_b (2 * h) (by omega) (by omega), hbu0]
        have hsq1 := hAsq (2 * h - 2) (by omega)
        have hsq2 : ((1 - 2 * b (2 * h - 1)) * (1 - 2 * b (2 * h))) *
            ((1 - 2 * b (2 * h - 1)) * (1 - 2 * b (2 * h))) = 1 := by
          rcases hb01 (2 * h - 1) with ha | ha <;> rcases hb01 (2 * h) with hb | hb <;>
            rw [ha, hb] <;> decide
        have hsimp :
            A (2 * h - 2) * ((1 - 2 * b (2 * h - 1)) * (1 - 2 * b (2 * h))) *
              (A (2 * h - 2) * ((1 - 2 * b (2 * h - 1)) * (1 - 2 * b (2 * h))) *
                ((1 - 2 * 0) * (1 - 2 * b (h + 1)))) +
            2 * (A (2 * h - 2) *
              (A (2 * h - 2) * ((1 - 2 * b (2 * h - 1)) * (1 - 2 * b (2 * h))) * (1 - 2 * 0)) *
              -b (h + 1)) =
            (A (2 * h - 2) * A (2 * h - 2)) *
              (((1 - 2 * b (2 * h - 1)) * (1 - 2 * b (2 * h))) *
                ((1 - 2 * b (2 * h - 1)) * (1 - 2 * b (2 * h))) * (1 - 2 * b (h + 1)) -
               2 * ((1 - 2 * b (2 * h - 1)) * (1 - 2 * b (2 * h))) * b (h + 1)) := by ring
        rw [hsimp, hsq1, hsq2, one_mul, one_mul]
        rcases hb01 (h + 1) with ha | ha <;> rcases hb01 (2 * h - 1) with hb | hb <;>
        rcases hb01 (2 * h) with hc | hc <;> rw [ha, hb, hc] <;> decide
      have hS1 := sum_mod_zero 8 h _ fun r hr => hpair_odd r (by omega)
      have hS2 := sum_mod_zero 8 (h - 1) _ fun r hr => hpair_right r (by omega)
      change (2 * (∑ r ∈ Finset.range h, _) + _ + _ - _) % 8 = 0
      rw [hsplit_u, hsplit_u1, hXright_split]
      dsimp only [Xodd]
      change (_ - (1 + 4 * ((∑ r ∈ Finset.range h, _) + _))) % 8 = 0
      set SA := ∑ r ∈ Finset.range h, A (2 * r) * A (2 * u - 2 * r - 1) * b (2 * r + 1)
      set SB := ∑ r ∈ Finset.range h, A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * b (2 * r + 1)
      set SC := ∑ r ∈ Finset.range (h - 1),
        A (2 * (r + 1)) * A (2 * u - 2 * (r + 1) - 1) * (-b (u - (r + 1)))
      set SD := ∑ r ∈ Finset.range (h - 1),
        A (2 * r) * A (2 * (u - 1) - 2 * r - 1) * (-b (u - 1 - r))
      set SX := ∑ r ∈ Finset.range h,
        b (2 * r + 1) * (1 + b (2 * u - 2 * r - 2) + b (2 * u - 2 * r - 1))
      set SY := ∑ r ∈ Finset.range (h - 1),
        b (u - (r + 1)) * (1 + b (2 * r + 1) + b (2 * r + 2))
      have hS1' : (2 * (SA + SB) - 4 * SX) % 8 = 0 := by
        simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          SA, SB, SX] using hS1
      have hS2' : (2 * (SC + SD) - 4 * SY) % 8 = 0 := by
        simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          SC, SD, SY] using hS2
      omega
  have hlin_eq : ∑ r ∈ Finset.range (u / 2), b (2 * r + 1) =
      ∑ r ∈ Finset.range ((u - 1) / 2), b (u - (r + 1)) := by
    have hsplit_all : ∑ t ∈ Finset.range (u - 1), b (t + 1) =
        (∑ r ∈ Finset.range (u / 2), b (2 * r + 1)) +
        ∑ r ∈ Finset.range ((u - 1) / 2), b (2 * (r + 1)) := by
      have hgen : ∀ m, ∑ t ∈ Finset.range m, b (t + 1) =
          (∑ r ∈ Finset.range ((m + 1) / 2), b (2 * r + 1)) +
          ∑ r ∈ Finset.range (m / 2), b (2 * (r + 1)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hm : m % 2 = 0
          · have h1 : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
            have h2 : (m + 1) / 2 = m / 2 := by omega
            have h3 : 2 * (m / 2) + 1 = m + 1 := by omega
            rw [h1, h2, Finset.sum_range_succ (f := fun r => b (2 * r + 1)), h3]; ring
          · have h1 : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
            have h2 : (m + 1) / 2 = m / 2 + 1 := by omega
            have h3 : 2 * (m / 2 + 1) = m + 1 := by omega
            rw [h1, h2, Finset.sum_range_succ (f := fun r => b (2 * (r + 1))), h3]; ring
      have := hgen (u - 1)
      have h1 : (u - 1 + 1) / 2 = u / 2 := by omega
      rwa [h1] at this
    have heven_eq : ∑ r ∈ Finset.range ((u - 1) / 2), b (2 * (r + 1)) =
        ∑ r ∈ Finset.range ((u - 1) / 2), b (r + 1) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      exact hb_double (r + 1) (by omega) (by omega)
    rw [heven_eq] at hsplit_all
    have htop : ∑ t ∈ Finset.range (u - 1), b (t + 1) =
        (∑ r ∈ Finset.range ((u - 1) / 2), b (r + 1)) +
        ∑ r ∈ Finset.range ((u - 1) / 2), b (u - (r + 1)) := by
      by_cases hu_ev : u % 2 = 0
      · set h := u / 2
        have hlen : u - 1 = (h - 1) + 1 + (h - 1) := by omega
        have hdiv : (u - 1) / 2 = h - 1 := by omega
        rw [hdiv, hlen, ← sum_range_add, Finset.sum_range_succ]
        have hbh : b ((h - 1) + 1) = 0 := by
          have : b (2 * ((h - 1) + 1)) = b ((h - 1) + 1) := hb_double _ (by omega) (by omega)
          have h2 : 2 * ((h - 1) + 1) = u := by omega
          rw [h2, hbu0] at this; exact this.symm
        rw [hbh, add_zero]
        congr 1
        rw [← sum_rev_range (h - 1) (fun r => b (u - (r + 1)))]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        congr 1; omega
      · set h := u / 2
        have hlen : u - 1 = h + h := by omega
        have hdiv : (u - 1) / 2 = h := by omega
        rw [hdiv, hlen, ← sum_range_add]
        congr 1
        rw [← sum_rev_range h (fun r => b (u - (r + 1)))]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        congr 1; omega
    linarith
  have hXodd_exp : Xodd =
      (∑ r ∈ Finset.range (u / 2), b (2 * r + 1)) +
      (∑ r ∈ Finset.range (u / 2), b (2 * r + 1) * b (u - (r + 1))) +
      ∑ r ∈ Finset.range (u / 2), b (2 * r + 1) * b (2 * u - 2 * r - 1) := by
    dsimp only [Xodd]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have h2 : 2 * u - 2 * r - 2 = 2 * (u - (r + 1)) := by omega
    rw [h2, hb_double (u - (r + 1)) (by omega) (by omega)]
    ring
  have hXright_exp : Xright =
      (∑ r ∈ Finset.range ((u - 1) / 2), b (u - (r + 1))) +
      (∑ r ∈ Finset.range ((u - 1) / 2), b (u - (r + 1)) * b (2 * r + 1)) +
      ∑ r ∈ Finset.range ((u - 1) / 2), b (u - (r + 1)) * b (r + 1) := by
    dsimp only [Xright]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have h2 : 2 * r + 2 = 2 * (r + 1) := by omega
    rw [h2, hb_double (r + 1) (by omega) (by omega)]
    ring
  have hquad_cancel : ∑ r ∈ Finset.range (u / 2), b (2 * r + 1) * b (u - (r + 1)) =
      ∑ r ∈ Finset.range ((u - 1) / 2), b (u - (r + 1)) * b (2 * r + 1) := by
    by_cases hu_ev : u % 2 = 0
    · have hh : u / 2 = (u - 1) / 2 + 1 := by omega
      rw [hh, Finset.sum_range_succ]
      have hhalf : b (u - ((u - 1) / 2 + 1)) = 0 := by
        have hd := hb_double (u - ((u - 1) / 2 + 1)) (by omega) (by omega)
        have h2 : 2 * (u - ((u - 1) / 2 + 1)) = u := by omega
        rw [h2, hbu0] at hd; exact hd.symm
      rw [hhalf, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
    · have hh : u / 2 = (u - 1) / 2 := by omega
      rw [hh]
      refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hquad_zero : ∑ r ∈ Finset.range ((u - 1) / 2), b (u - (r + 1)) * b (r + 1) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    by_cases hd1 : p ∣ (r + 1)
    · have hnd2 : ¬ (p ∣ (u - (r + 1))) := by
        intro hd2
        rcases hd1 with ⟨c1, hc1⟩
        rcases hd2 with ⟨c2, hc2⟩
        have hu_mul : u = p * (c1 + c2) := by rw [Nat.mul_add]; omega
        exact hp_ndiv_u ⟨c1 + c2, hu_mul⟩
      have hb0 : b (u - (r + 1)) = 0 := by
        dsimp only [b]; rw [hmin (u - (r + 1)) (by omega) (by omega) hnd2]; rfl
      rw [hb0, zero_mul]
    · have hb0 : b (r + 1) = 0 := by
        dsimp only [b]; rw [hmin (r + 1) (by omega) (by omega) hd1]; rfl
      rw [hb0, mul_zero]
  have hquad_one : ∑ r ∈ Finset.range (u / 2), b (2 * r + 1) * b (2 * u - 2 * r - 1) = 1 := by
    have hr0_mem : (p - 1) / 2 ∈ Finset.range (u / 2) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single ((p - 1) / 2)]
    · have h1 : 2 * ((p - 1) / 2) + 1 = p := by omega
      have h2 : 2 * u - 2 * ((p - 1) / 2) - 1 = q := by omega
      rw [h1, h2, hbp1, hbq1]; decide
    · intro r hr hne
      rw [Finset.mem_range] at hr
      by_cases hdp : p ∣ (2 * r + 1)
      · have hgt : p < 2 * r + 1 := by
          rcases hdp with ⟨c, hc⟩
          have hc_ge2 : 2 ≤ c := by
            by_contra hlt
            have hc01 : c = 0 ∨ c = 1 := by omega
            rcases hc01 with rfl | rfl
            · simp at hc
            · simp at hc; omega
          have hmul : p * 2 ≤ p * c := Nat.mul_le_mul_left p hc_ge2
          omega
        have hnd2 : ¬ (p ∣ (2 * u - 2 * r - 1)) := by
          intro hd2
          rcases hdp with ⟨c1, hc1⟩
          rcases hd2 with ⟨c2, hc2⟩
          have hc12 : 1 ≤ c1 + c2 := by
            by_contra h0
            have : c1 = 0 ∧ c2 = 0 := by omega
            rw [this.1] at hc1; omega
          have hq_mul : q = p * (c1 + c2 - 1) := by
            rw [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_one]
            omega
          exact hndiv ⟨c1 + c2 - 1, hq_mul⟩
        have hb0 : b (2 * u - 2 * r - 1) = 0 := by
          dsimp only [b]; rw [hmin (2 * u - 2 * r - 1) (by omega) (by omega) hnd2]; rfl
        rw [hb0, mul_zero]
      · have hb0 : b (2 * r + 1) = 0 := by
          dsimp only [b]; rw [hmin (2 * r + 1) (by omega) (by omega) hdp]; rfl
        rw [hb0, zero_mul]
    · intro hnot; exact absurd hr0_mem hnot
  have hX_sum : (Xodd + Xright) % 2 = 1 := by
    rw [hXodd_exp, hXright_exp, hlin_eq, hquad_cancel, hquad_zero, hquad_one]
    omega
  have hSu := hS_eq u (by omega) hu_le
  have hSu1 := hS_eq (u - 1) (by omega) (by omega)
  have hS_sum : Sval A u + Sval A (u - 1) = 1 := by rw [hSu, hSu1]; omega
  rw [hS_sum] at hmod8
  omega

private theorem odd_barker_false (k : ℕ) (hk : 7 ≤ k) (A : ℕ → ℤ)
    (hpm : ∀ i < 2 * k + 1, A i = 1 ∨ A i = -1)
    (hA0 : A 0 = 1) (hA1 : A 1 = 1)
    (hbark : ∀ v, 0 < v → v < 2 * k + 1 → |acfN (2 * k + 1) A v| ≤ 1) : False := by
  classical
  set N := 2 * k + 1
  rcases barker_acf_vals k A hpm hbark with ⟨hacf_odd, hacf_even⟩
  have hskew := barker_skew k (by omega) A hpm hA0 hacf_odd hacf_even
  rcases barker_S_and_double k (by omega) A hpm hA0 hA1 hacf_even hskew with
    ⟨hS_eq, hy1, hy2, hy_skew, hy_double⟩
  have hy_pm : ∀ t, 1 ≤ t → t ≤ 2 * k → yval A t = 1 ∨ yval A t = -1 := by
    intro t ht1 ht2; unfold yval
    rcases hpm (t - 1) (by omega) with h1 | h1 <;> rcases hpm t (by omega) with h2 | h2 <;>
      simp [h1, h2]
  have hex_neg : ∃ t, 1 ≤ t ∧ t ≤ k - 1 ∧ yval A t = -1 := by
    by_cases h3 : yval A 3 = -1
    · exact ⟨3, by omega, by omega, h3⟩
    · have hy3 : yval A 3 = 1 := (hy_pm 3 (by omega) (by omega)).resolve_right h3
      have hkm1 : yval A (k - 1) = -1 := by
        have h1 := hy_double (k - 1) (by omega) (le_refl _)
        have h2 := hy_skew 3 (by omega) (by omega)
        have h3eq : N - 3 = 2 * (k - 1) := by omega
        rw [h3eq, hy3] at h2
        rw [← h1, h2]
      exact ⟨k - 1, by omega, le_refl _, hkm1⟩
  let P (t : ℕ) : Prop := 1 ≤ t ∧ yval A t = -1
  have hexP : ∃ t, P t := by rcases hex_neg with ⟨t, h1, _, h3⟩; exact ⟨t, h1, h3⟩
  let p := Nat.find hexP
  have hp_spec : P p := Nat.find_spec hexP
  have hp_le : p ≤ k - 1 := by
    rcases hex_neg with ⟨t0, h1, h2, h3⟩
    exact le_trans (Nat.find_min' hexP ⟨h1, h3⟩) h2
  have hp_min : ∀ t < p, 1 ≤ t → yval A t = 1 := by
    intro t htp ht1
    have hnot : ¬ P t := Nat.find_min hexP htp
    rcases hy_pm t ht1 (by omega) with h | h
    · exact h
    · exact absurd ⟨ht1, h⟩ hnot
  have hp_ge3 : 3 ≤ p := by
    by_contra hlt
    have hp12 : p = 1 ∨ p = 2 := by have := hp_spec.1; omega
    rcases hp12 with h1 | h2
    · have := hp_spec.2; rw [h1, hy1] at this; omega
    · have := hp_spec.2; rw [h2, hy2] at this; omega
  have hp_odd : p % 2 = 1 := by
    by_contra hev
    have hhalf : 1 ≤ p / 2 ∧ p / 2 < p := by omega
    have h2 : 2 * (p / 2) = p := by omega
    have h1 := hp_min (p / 2) hhalf.2 hhalf.1
    have hd := hy_double (p / 2) hhalf.1 (by omega)
    rw [h2, hp_spec.2, h1] at hd
    omega
  have hno_nonmult : ∀ t, 1 ≤ t → t ≤ 2 * k - 2 - p → ¬ (p ∣ t) → yval A t = 1 := by
    intro t ht1 ht2 hndiv
    by_contra hne
    have hexQ : ∃ q, 1 ≤ q ∧ q ≤ 2 * k - 2 - p ∧ ¬ (p ∣ q) ∧ yval A q = -1 :=
      ⟨t, ht1, ht2, hndiv, (hy_pm t ht1 (by omega)).resolve_left hne⟩
    set q := Nat.find hexQ
    have hq_spec : 1 ≤ q ∧ q ≤ 2 * k - 2 - p ∧ ¬ (p ∣ q) ∧ yval A q = -1 :=
      Nat.find_spec hexQ
    have hq_gt_p : p < q := by
      by_contra hle
      have hlt : q < p := by
        have : q ≠ p := fun h => by rw [h] at hq_spec; exact hq_spec.2.2.1 (dvd_refl p)
        omega
      have := hp_min q hlt hq_spec.1
      rw [hq_spec.2.2.2] at this; omega
    have hq_odd : q % 2 = 1 := by
      by_contra hev
      have h2 : 2 * (q / 2) = q := by omega
      have hnd_half : ¬ (p ∣ (q / 2)) := by
        intro hd
        have : p ∣ q := by rw [← h2]; exact dvd_mul_of_dvd_right hd 2
        exact hq_spec.2.2.1 this
      have hy_half : yval A (q / 2) = -1 := by
        have hd := hy_double (q / 2) (by omega) (by omega)
        rw [h2, hq_spec.2.2.2] at hd; exact hd.symm
      have hnot := Nat.find_min hexQ (show q / 2 < q by omega)
      exact hnot ⟨by omega, by omega, hnd_half, hy_half⟩
    have hq_min : ∀ s, 1 ≤ s → s < q → ¬ (p ∣ s) → yval A s = 1 := by
      intro s hs1 hsq hnds
      have hnot := Nat.find_min hexQ hsq
      rcases hy_pm s hs1 (by omega) with h | h
      · exact h
      · exact absurd ⟨hs1, by omega, hnds, h⟩ hnot
    exact barker_mod8_contra k A hpm hS_eq hy_double p q hp_ge3 hq_gt_p hp_odd hq_odd
      hq_spec.2.2.1 (by omega) hp_spec.2 hq_spec.2.2.2 hq_min
  have htwo_neg : ∀ s1 s2, 1 ≤ s1 → 1 ≤ s2 → s1 < s2 → s2 ≤ 2 * k - 2 - p →
      yval A s1 = -1 → yval A s2 = -1 → ¬ (p ∣ (s2 - s1)) → False := by
    intro s1 s2 hs1 hs2 hlt hle hy1' hy2' hnd_diff
    have hd1 : p ∣ s1 := by
      by_contra hnd; have := hno_nonmult s1 hs1 (by omega) hnd; rw [hy1'] at this; omega
    have hd2 : p ∣ s2 := by
      by_contra hnd; have := hno_nonmult s2 hs2 hle hnd; rw [hy2'] at this; omega
    rcases hd1 with ⟨c1, hc1⟩
    rcases hd2 with ⟨c2, hc2⟩
    have hdiff : s2 - s1 = p * (c2 - c1) := by rw [Nat.mul_sub_left_distrib]; omega
    exact hnd_diff ⟨c2 - c1, hdiff⟩
  by_cases hp3 : p = 3
  · have hy5 : yval A 5 = 1 := hno_nonmult 5 (by omega) (by omega) (by rw [hp3]; omega)
    have hy7 : yval A 7 = 1 := hno_nonmult 7 (by omega) (by omega) (by rw [hp3]; omega)
    have ht1 : yval A (k - 2) = -1 := by
      have h1 := hy_double (k - 2) (by omega) (by omega)
      have h2 := hy_skew 5 (by omega) (by omega)
      have h3 : N - 5 = 2 * (k - 2) := by omega
      rw [h3, hy5] at h2; rw [← h1, h2]
    have ht2 : yval A (k - 3) = -1 := by
      have h1 := hy_double (k - 3) (by omega) (by omega)
      have h2 := hy_skew 7 (by omega) (by omega)
      have h3 : N - 7 = 2 * (k - 3) := by omega
      rw [h3, hy7] at h2; rw [← h1, h2]
    exact htwo_neg (k - 3) (k - 2) (by omega) (by omega) (by omega) (by omega) ht2 ht1
      (by rw [hp3]; omega)
  · by_cases hp5 : p = 5
    · have hy3 : yval A 3 = 1 := hp_min 3 (by omega) (by omega)
      have hy7 : yval A 7 = 1 := hno_nonmult 7 (by omega) (by omega) (by rw [hp5]; omega)
      have ht1 : yval A (k - 1) = -1 := by
        have h1 := hy_double (k - 1) (by omega) (le_refl _)
        have h2 := hy_skew 3 (by omega) (by omega)
        have h3 : N - 3 = 2 * (k - 1) := by omega
        rw [h3, hy3] at h2; rw [← h1, h2]
      have ht2 : yval A (k - 3) = -1 := by
        have h1 := hy_double (k - 3) (by omega) (by omega)
        have h2 := hy_skew 7 (by omega) (by omega)
        have h3 : N - 7 = 2 * (k - 3) := by omega
        rw [h3, hy7] at h2; rw [← h1, h2]
      exact htwo_neg (k - 3) (k - 1) (by omega) (by omega) (by omega) (by omega) ht2 ht1
        (by rw [hp5]; omega)
    · have hp_ge7 : 7 ≤ p := by omega
      have hy_p2 : yval A (p - 2) = 1 := hp_min (p - 2) (by omega) (by omega)
      have hy_p4 : yval A (p - 4) = 1 := hp_min (p - 4) (by omega) (by omega)
      set t1 := (2 * k + 3 - p) / 2
      set t2 := (2 * k + 5 - p) / 2
      have h2t1 : 2 * k + 1 - (p - 2) = 2 * t1 := by omega
      have h2t2 : 2 * k + 1 - (p - 4) = 2 * t2 := by omega
      have hyt1 : yval A t1 = -1 := by
        have h1 := hy_double t1 (by omega) (by omega)
        have h2 := hy_skew (p - 2) (by omega) (by omega)
        rw [h2t1, hy_p2] at h2; rw [← h1, h2]
      have hyt2 : yval A t2 = -1 := by
        have h1 := hy_double t2 (by omega) (by omega)
        have h2 := hy_skew (p - 4) (by omega) (by omega)
        rw [h2t2, hy_p4] at h2; rw [← h1, h2]
      have ht1_ge_p : p ≤ t1 := by
        by_contra hlt
        have := hp_min t1 (by omega) (by omega)
        rw [hyt1] at this; omega
      exact htwo_neg t1 t2 (by omega) (by omega) (by omega) (by omega) hyt1 hyt2
        (by
          have hdiff : t2 - t1 = 1 := by omega
          rw [hdiff]
          intro hd
          rcases hd with ⟨c, hc⟩
          have hc0 : c ≠ 0 := by intro h; rw [h] at hc; omega
          have hge : p * 1 ≤ p * c := Nat.mul_le_mul_left p (by omega)
          omega)

theorem BR.solution : Boundless.Problems.Curated.BarkerSequences.OddLengths := by
  intro N hN hodd a hb
  have hmod : N % 2 = 1 := by
    by_contra h
    exact hodd ⟨N / 2, by omega⟩
  set k := N / 2
  have hN_eq : N = 2 * k + 1 := by omega
  rcases normalize_barker (by omega) a hb with ⟨a', ⟨hpm, hacf⟩, ha0, ha1⟩
  let A (i : ℕ) : ℤ := if h : i < N then a' ⟨i, h⟩ else 0
  have hA_pm : ∀ i < 2 * k + 1, A i = 1 ∨ A i = -1 := by
    intro i hi
    have hiN : i < N := by omega
    simp only [A, hiN, ↓reduceDIte]
    exact hpm ⟨i, hiN⟩
  have hA0 : A 0 = 1 := by
    have h0 : 0 < N := by omega
    simp only [A, h0, ↓reduceDIte]; exact ha0
  have hA1 : A 1 = 1 := by
    have h1 : 1 < N := by omega
    simp only [A, h1, ↓reduceDIte]; exact ha1
  have hbark : ∀ v, 0 < v → v < 2 * k + 1 → |acfN (2 * k + 1) A v| ≤ 1 := by
    intro v hv1 hv2
    have hvN : v < N := by omega
    have heq : acfN (2 * k + 1) A v = acf a' v := by
      rw [← hN_eq]
      exact acfN_eq_acf a' v hvN
    rw [heq]
    exact hacf v hv1 hvN
  exact odd_barker_false k (by omega) A hA_pm hA0 hA1 hbark
