import Boundless.Problems.Curated.DoesABroomTreeMinimiseTheUniversalPhylogenet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases

namespace CSJCB0042

open Real




/-- `c_λ(k) = k(1-λ) - k log₂ k + λ k(k+1)/2`: the broom-dependent part of `F_λ(B(S-k,k))`. -/
noncomputable def cc (lam k : ℝ) : ℝ := k * (1 - lam) - k * Real.log k / Real.log 2 + lam * k * (k + 1) / 2


theorem log_one_add_ge (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : p * Real.log 2 ≤ Real.log (1 + p) := by
  have hc := strictConcaveOn_log_Ioi.concaveOn
  have := hc.2 (by norm_num : (1:ℝ) ∈ Set.Ioi 0) (by norm_num : (2:ℝ) ∈ Set.Ioi 0)
    (by linarith : (0:ℝ) ≤ 1 - p) h0 (by ring : 1 - p + p = 1)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at this
  have e : (1 - p) * 1 + p * 2 = 1 + p := by ring
  rw [e] at this
  exact this


theorem entropy_ge (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    a * Real.log a + b * Real.log b + 2 * a * Real.log 2 ≤ (a + b) * Real.log (a + b) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : Real.log 2 + Real.log a ≤ Real.log (a + b) := by
    rw [← Real.log_mul (by norm_num) ha.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hp0 : 0 ≤ a / b := by positivity
  have hp1 : a / b ≤ 1 := (div_le_one hb).2 hab
  have h2 := log_one_add_ge (a / b) hp0 hp1
  have e : 1 + a / b = (a + b) / b := by field_simp; ring
  rw [e, Real.log_div (by positivity) hb.ne'] at h2
  have h3 : b * (a / b * Real.log 2) = a * Real.log 2 := by field_simp
  have h4 : b * (a / b * Real.log 2) ≤ b * (Real.log (a + b) - Real.log b) :=
    mul_le_mul_of_nonneg_left h2 hb.le
  rw [h3] at h4
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le]


theorem log_le_three_halves (a : ℝ) (ha : 1 ≤ a) : Real.log a ≤ 3 / 2 * (a - 1) * Real.log 2 := by
  have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < a)
  have h2 := Real.log_two_gt_d9
  nlinarith


/-- (BI) for `d = 2` with both children internal: with `a ≤ s₁`, `b ≤ s₂` the broom-minimiser
sizes of the children (`2 ≤ a ≤ b`), one of the brooms of size `a+b` or `b` (both `≤ S`) beats the
split. -/
theorem two_split (lam a b s1 s2 : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (ha : 2 ≤ a) (hab : a ≤ b)
    (hs1 : a ≤ s1) (hs2 : b ≤ s2) :
    min (cc lam (a + b)) (cc lam b) ≤ cc lam a + cc lam b + lam * (s1 * s2 - s1 - s2) := by
  have hℓ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono : lam * (a * b - a - b) ≤ lam * (s1 * s2 - s1 - s2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hl0
  have hA := entropy_ge a b (by linarith) hab
  set H := (a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b with hH
  by_cases h : lam * (a + b) * Real.log 2 ≤ H
  · apply min_le_of_left_le
    have key : cc lam (a + b) - cc lam a - cc lam b = lam * a * b - H / Real.log 2 := by
      unfold cc; rw [hH]; field_simp; ring
    have hH2 : lam * (a + b) ≤ H / Real.log 2 := by rw [le_div_iff₀ hℓ]; linarith
    nlinarith
  · apply min_le_of_right_le
    push Not at h
    have hlt : 2 * a < lam * (a + b) := by
      by_contra hc; push Not at hc
      nlinarith [mul_le_mul_of_nonneg_right hc hℓ.le]
    have hla := log_le_three_halves a (by linarith)
    have hX : a * Real.log a / Real.log 2 ≤ a * (3 / 2 * (a - 1)) := by
      rw [div_le_iff₀ hℓ]; nlinarith
    have hca : cc lam a = a * (1 - lam) - a * Real.log a / Real.log 2 + lam * a * (a + 1) / 2 := rfl
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 1) (by linarith : (0 : ℝ) ≤ lam * (a + b) - 2 * a),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - lam) (by positivity : (0 : ℝ) ≤ a * a + a)]



/-- `m_λ(S) = min_{2 ≤ k ≤ S} c_λ(k)` (and `m_λ(1) = λ`). -/
noncomputable def mm (lam : ℝ) (S : ℕ) : ℝ :=
  if h : 2 ≤ S then (Finset.Icc 2 S).inf' ⟨2, by simp [Finset.mem_Icc]; omega⟩ (fun k : ℕ => cc lam k)
  else lam


theorem mm_le (lam : ℝ) (S k : ℕ) (hk : 2 ≤ k) (hkS : k ≤ S) : mm lam S ≤ cc lam k := by
  unfold mm
  simp only [le_trans hk hkS, ↓reduceDIte]
  exact Finset.inf'_le (fun k : ℕ => cc lam k) (by simp [Finset.mem_Icc]; omega)


theorem mm_eq (lam : ℝ) (S : ℕ) (hS : 2 ≤ S) : ∃ k : ℕ, 2 ≤ k ∧ k ≤ S ∧ mm lam S = cc lam k := by
  unfold mm
  simp only [hS, ↓reduceDIte]
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_inf' (s := Finset.Icc 2 S)
    ⟨2, by simp [Finset.mem_Icc]; omega⟩ (fun k : ℕ => cc lam k)
  simp only [Finset.mem_Icc] at hk
  exact ⟨k, hk.1, hk.2, he⟩


/-- (BI), `d = 2` with a leaf child: `m` is non-increasing. -/
theorem mm_succ_le (lam : ℝ) (S : ℕ) (hS : 2 ≤ S) : mm lam (S + 1) ≤ mm lam S := by
  obtain ⟨k, hk, hkS, he⟩ := mm_eq lam S hS
  rw [he]; exact mm_le lam (S + 1) k hk (by omega)


/-- (BI), `d = 2` with both children internal, in `m`-form. -/
theorem bi_two_internal (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (s1 s2 : ℕ)
    (h1 : 2 ≤ s1) (h2 : 2 ≤ s2) :
    mm lam (s1 + s2) ≤ mm lam s1 + mm lam s2 + lam * ((s1 : ℝ) * s2 - s1 - s2) := by
  obtain ⟨a, ha, has, hea⟩ := mm_eq lam s1 h1
  obtain ⟨b, hb, hbs, heb⟩ := mm_eq lam s2 h2
  rw [hea, heb]
  have hab_le : mm lam (s1 + s2) ≤ cc lam ((a : ℝ) + b) := by
    have := mm_le lam (s1 + s2) (a + b) (by omega) (by omega); push_cast at this; exact this
  rcases le_total a b with hab | hab
  · have hb' : mm lam (s1 + s2) ≤ cc lam b := mm_le lam _ b hb (by omega)
    have := two_split lam a b s1 s2 hl0 hl1 (by exact_mod_cast ha) (by exact_mod_cast hab)
      (by exact_mod_cast has) (by exact_mod_cast hbs)
    have hmin : mm lam (s1 + s2) ≤ min (cc lam ((a : ℝ) + b)) (cc lam b) := le_min hab_le hb'
    linarith
  · have ha' : mm lam (s1 + s2) ≤ cc lam a := mm_le lam _ a ha (by omega)
    have := two_split lam b a s2 s1 hl0 hl1 (by exact_mod_cast hb) (by exact_mod_cast hab)
      (by exact_mod_cast hbs) (by exact_mod_cast has)
    have e : cc lam ((b : ℝ) + a) = cc lam ((a : ℝ) + b) := by rw [add_comm]
    rw [e] at this
    have hmin : mm lam (s1 + s2) ≤ min (cc lam ((a : ℝ) + b)) (cc lam a) := le_min hab_le ha'
    have e2 : (s2 : ℝ) * s1 - s2 - s1 = (s1 : ℝ) * s2 - s1 - s2 := by ring
    rw [e2] at this
    linarith



/-- `b_λ(S) = L(S) − λ S(S+1)/2 + m_λ(S)`: the best broom value of `j1Num − λ j1Den`. -/
noncomputable def bfun (lam : ℝ) (S : ℕ) : ℝ :=
  (S : ℝ) * Real.log S / Real.log 2 - lam * S * (S + 1) / 2 + mm lam S


theorem bfun_one (lam : ℝ) : bfun lam 1 = 0 := by
  simp [bfun, mm]; ring


theorem sum_bfun (lam : ℝ) : ∀ l : List ℕ,
    (l.map (bfun lam)).sum
      = (l.map fun s : ℕ => (s : ℝ) * Real.log s).sum / Real.log 2
        - lam * ((l.map fun s : ℕ => (s : ℝ) ^ 2).sum + ((l.sum : ℕ) : ℝ)) / 2
        + (l.map (mm lam)).sum
  | [] => by simp
  | s :: l => by
    simp only [List.map_cons, List.sum_cons, sum_bfun lam l, bfun]
    push_cast
    ring


/-- The `m`-form of (BI) implies the hypothesis of `bellman_induction` for `b = bfun λ`. -/
theorem glue (lam : ℝ) (l : List ℕ) (hl : 2 ≤ l.length)
    (hBIm : mm lam l.sum ≤ (l.map (mm lam)).sum
        + lam * ((((l.sum : ℕ) : ℝ) ^ 2 - (l.map fun s : ℕ => (s : ℝ) ^ 2).sum) / 2 - l.sum)
        - (1 - Real.log 2 / Real.log l.length)
          * ((((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ)
              - (l.map fun s : ℕ => (s : ℝ) * Real.log s).sum) / Real.log 2)) :
    bfun lam l.sum ≤ (((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ)
          - (l.map fun s : ℕ => (s : ℝ) * Real.log (s : ℝ)).sum) / Real.log (l.length : ℝ)
        - lam * ((l.sum : ℕ) : ℝ) + (l.map (bfun lam)).sum := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hd : Real.log (l.length : ℝ) ≠ 0 := by
    have : (1 : ℝ) < l.length := by exact_mod_cast (by omega : 1 < l.length)
    exact (Real.log_pos this).ne'
  set X := ((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ)
    - (l.map fun s : ℕ => (s : ℝ) * Real.log s).sum with hX
  have hid : (1 - Real.log 2 / Real.log l.length) * (X / Real.log 2)
      = X / Real.log 2 - X / Real.log l.length := by
    field_simp
  rw [sum_bfun]
  unfold bfun
  have hX' : ((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ) / Real.log 2
      = X / Real.log 2 + (l.map fun s : ℕ => (s : ℝ) * Real.log s).sum / Real.log 2 := by
    rw [hX]; ring
  rw [hX']
  nlinarith [hid, hBIm]



theorem mm_two (lam : ℝ) : mm lam 2 = lam := by
  obtain ⟨k, hk, hk2, he⟩ := mm_eq lam 2 le_rfl
  have : k = 2 := by omega
  subst this
  rw [he]; unfold cc
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  push_cast
  field_simp
  ring


/-- The whole `d = 2` case of the `m`-form of (BI), for `0 ≤ λ ≤ 1`. -/
theorem bi_two (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (s1 s2 : ℕ) (h1 : 1 ≤ s1) (h2 : 1 ≤ s2) :
    mm lam (s1 + s2) ≤ mm lam s1 + mm lam s2
      + lam * ((((s1 + s2 : ℕ) : ℝ) ^ 2 - ((s1 : ℝ) ^ 2 + (s2 : ℝ) ^ 2)) / 2 - ((s1 + s2 : ℕ) : ℝ)) := by
  push_cast
  have hq : (((s1 : ℝ) + s2) ^ 2 - ((s1 : ℝ) ^ 2 + (s2 : ℝ) ^ 2)) / 2 - ((s1 : ℝ) + s2)
      = (s1 : ℝ) * s2 - s1 - s2 := by ring
  rw [hq]
  rcases Nat.lt_or_ge s1 2 with hs1 | hs1 <;> rcases Nat.lt_or_ge s2 2 with hs2 | hs2
  · have e1 : s1 = 1 := by omega
    have e2 : s2 = 1 := by omega
    subst e1; subst e2
    have hm1 : mm lam 1 = lam := by simp [mm]
    norm_num [hm1, mm_two]
  · have e1 : s1 = 1 := by omega
    subst e1
    have hm1 : mm lam 1 = lam := by simp [mm]
    have := mm_succ_le lam s2 hs2
    rw [add_comm 1 s2, hm1]; push_cast; nlinarith
  · have e2 : s2 = 1 := by omega
    subst e2
    have hm1 : mm lam 1 = lam := by simp [mm]
    have := mm_succ_le lam s1 hs1
    rw [hm1]; push_cast; nlinarith
  · exact bi_two_internal lam hl0 hl1 s1 s2 hs1 hs2



/-- The star case of the `m`-form of (BI): all `S` children are leaves (any `S ≥ 2`). -/
theorem bi_star (lam : ℝ) (S : ℕ) (hS : 2 ≤ S) :
    mm lam S ≤ (S : ℝ) * lam
        + lam * (((S : ℝ) ^ 2 - S) / 2 - S)
        - (1 - Real.log 2 / Real.log S) * (((S : ℝ) * Real.log S - 0) / Real.log 2) := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hSl : Real.log (S : ℝ) ≠ 0 := by
    have : (1 : ℝ) < S := by exact_mod_cast (by omega : 1 < S)
    exact (Real.log_pos this).ne'
  have := mm_le lam S S hS le_rfl
  have e : (S : ℝ) * lam + lam * (((S : ℝ) ^ 2 - S) / 2 - S)
      - (1 - Real.log 2 / Real.log S) * (((S : ℝ) * Real.log S - 0) / Real.log 2) = cc lam S := by
    unfold cc
    field_simp
    ring
  rw [e]; exact this



/-- The `m`-form of the Bellman inequality (BI) for one list of child sizes. The only open
case is `3 ≤ l.length`. -/
def BIm (lam : ℝ) (l : List ℕ) : Prop :=
  mm lam l.sum ≤ (l.map (mm lam)).sum
        + lam * ((((l.sum : ℕ) : ℝ) ^ 2 - (l.map fun s : ℕ => (s : ℝ) ^ 2).sum) / 2 - l.sum)
        - (1 - Real.log 2 / Real.log l.length)
          * ((((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ)
              - (l.map fun s : ℕ => (s : ℝ) * Real.log s).sum) / Real.log 2)


theorem BIm_pair (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (s1 s2 : ℕ) (h1 : 1 ≤ s1)
    (h2 : 1 ≤ s2) : BIm lam [s1, s2] := by
  have h := bi_two lam hl0 hl1 s1 s2 h1 h2
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold BIm
  simp only [List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, add_zero]
  have e : (1 - Real.log 2 / Real.log ((0 + 1 + 1 : ℕ) : ℝ)) = 0 := by
    norm_num [div_self hl2]
  rw [e, zero_mul, sub_zero]
  push_cast at h ⊢
  linarith



/-! ## Structural part of the proof of (BI) for `d ≥ 3` -/


noncomputable def sqS (l : List ℕ) : ℝ := (l.map fun s : ℕ => (s : ℝ) ^ 2).sum

noncomputable def lgS (l : List ℕ) : ℝ := (l.map fun s : ℕ => (s : ℝ) * Real.log s).sum

noncomputable def mmS (lam : ℝ) (l : List ℕ) : ℝ := (l.map (mm lam)).sum


/-- entropy (in bits) of a list of child sizes -/
noncomputable def Hb (l : List ℕ) : ℝ :=
  (((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ) - lgS l) / Real.log 2


noncomputable def rhoL (n : ℕ) : ℝ := 1 - Real.log 2 / Real.log n


noncomputable def slack (lam : ℝ) (l : List ℕ) : ℝ :=
  mmS lam l + lam * ((((l.sum : ℕ) : ℝ) ^ 2 - sqS l) / 2 - ((l.sum : ℕ) : ℝ))
    - rhoL l.length * Hb l - mm lam l.sum


theorem BIm_iff (lam : ℝ) (l : List ℕ) : BIm lam l ↔ 0 ≤ slack lam l := by
  unfold BIm slack mmS sqS Hb lgS rhoL
  constructor <;> intro h <;> linarith


theorem slack_perm (lam : ℝ) {l l' : List ℕ} (h : l.Perm l') : slack lam l = slack lam l' := by
  unfold slack mmS sqS Hb lgS
  rw [h.sum_eq, (h.map _).sum_eq, (h.map _).sum_eq, (h.map _).sum_eq, h.length_eq]


theorem sum_cons_cast (t : ℕ) (rest : List ℕ) :
    (((t :: rest).sum : ℕ) : ℝ) = (t : ℝ) + ((rest.sum : ℕ) : ℝ) := by
  simp


theorem rhoL_two : rhoL 2 = 0 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold rhoL; norm_num [div_self h2]


/-- CHAIN identity: splitting off the first entry. -/
theorem slack_chain (lam : ℝ) (t : ℕ) (rest : List ℕ) :
    slack lam (t :: rest) = slack lam rest + slack lam [rest.sum, t]
      + lam * ((rest.sum : ℕ) : ℝ)
      - rhoL (rest.length + 1) * Hb (t :: rest) + rhoL rest.length * Hb rest := by
  unfold slack mmS sqS Hb lgS
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, List.length_cons,
    List.length_nil, add_zero]
  push_cast
  ring_nf
  rw [rhoL_two]
  ring



theorem mm_anti (lam : ℝ) (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) : mm lam n ≤ mm lam m := by
  obtain ⟨k, hk, hkm, he⟩ := mm_eq lam m hm
  rw [he]; exact mm_le lam n k hk (le_trans hkm hmn)


theorem cc_one (lam : ℝ) : cc lam 1 = 1 := by
  unfold cc; simp; ring


theorem mm_one (lam : ℝ) : mm lam 1 = lam := by simp [mm]


theorem mmS_tight (lam : ℝ) : ∀ l : List ℕ, (∀ s ∈ l, s = 1 ∨ mm lam s = cc lam s) →
    mmS lam l = (l.map fun s : ℕ => cc lam (s : ℝ)).sum - (l.count 1 : ℝ) * (1 - lam)
  | [], _ => by simp [mmS]
  | s :: l, h => by
    have ih := mmS_tight lam l (fun x hx => h x (by simp [hx]))
    unfold mmS at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    by_cases hs : s = 1
    · subst hs
      rw [mm_one, show ((1 : ℕ) : ℝ) = 1 by norm_num, cc_one, List.count_cons_self]
      push_cast; ring
    · have h1 : mm lam s = cc lam s := by
        rcases h s (by simp) with h1 | h1
        · exact absurd h1 hs
        · exact h1
      rw [h1, List.count_cons]
      simp [hs]; ring_nf


theorem sum_cc (lam : ℝ) : ∀ l : List ℕ,
    (l.map fun s : ℕ => cc lam (s : ℝ)).sum
      = ((l.sum : ℕ) : ℝ) * (1 - lam) - lgS l / Real.log 2 + lam * (sqS l + ((l.sum : ℕ) : ℝ)) / 2
  | [] => by simp [lgS, sqS]
  | s :: l => by
    have ih := sum_cc lam l
    unfold lgS sqS at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih]; unfold cc; push_cast; ring


/-- Comparison with the star of size `S` (rule ALL): if all entries are tight,
`slack ≥ (1 − ρ_d)·H − r(1 − λ) − λS`. -/
theorem slack_ge_E (lam : ℝ) (l : List ℕ) (hS : 2 ≤ l.sum)
    (htight : ∀ s ∈ l, s = 1 ∨ mm lam s = cc lam s) :
    (1 - rhoL l.length) * Hb l - (l.count 1 : ℝ) * (1 - lam) - lam * ((l.sum : ℕ) : ℝ)
      ≤ slack lam l := by
  have h1 := mmS_tight lam l htight
  have h2 := sum_cc lam l
  have h3 := mm_le lam l.sum l.sum hS le_rfl
  have key : cc lam ((l.sum : ℕ) : ℝ) = ((l.sum : ℕ) : ℝ) * (1 - lam)
      - ((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ) / Real.log 2
      + lam * ((l.sum : ℕ) : ℝ) * (((l.sum : ℕ) : ℝ) + 1) / 2 := rfl
  have hHb : Hb l = ((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ) / Real.log 2
      - lgS l / Real.log 2 := by unfold Hb; ring
  unfold slack
  rw [hHb] at ⊢
  rw [h1, h2]
  rw [key] at h3
  nlinarith [h3]


noncomputable def DL (x : ℕ) : ℝ :=
  (((x : ℝ) + 1) * Real.log ((x : ℝ) + 1) - (x : ℝ) * Real.log x) / Real.log 2


noncomputable def gfun (lam : ℝ) (rest : List ℕ) (t : ℕ) : ℝ :=
  lam * ((((t : ℝ) + ((rest.sum : ℕ) : ℝ)) ^ 2 - ((t : ℝ) ^ 2 + sqS rest)) / 2
      - ((t : ℝ) + ((rest.sum : ℕ) : ℝ)))
    - rhoL (rest.length + 1) * ((((t : ℝ) + ((rest.sum : ℕ) : ℝ))
        * Real.log ((t : ℝ) + ((rest.sum : ℕ) : ℝ)) - ((t : ℝ) * Real.log t + lgS rest)) / Real.log 2)


theorem slack_cons_eq (lam : ℝ) (t : ℕ) (rest : List ℕ) :
    slack lam (t :: rest) = mm lam t + mmS lam rest + gfun lam rest t - mm lam (t + rest.sum) := by
  unfold slack gfun mmS sqS Hb lgS
  simp only [List.map_cons, List.sum_cons, List.length_cons]
  push_cast
  ring


theorem gfun_succ (lam : ℝ) (rest : List ℕ) (t : ℕ) :
    gfun lam rest (t + 1) - gfun lam rest t
      = lam * (((rest.sum : ℕ) : ℝ) - 1) - rhoL (rest.length + 1) * (DL (t + rest.sum) - DL t) := by
  unfold gfun DL
  rw [show ((t + rest.sum : ℕ) : ℝ) = (t : ℝ) + ((rest.sum : ℕ) : ℝ) by push_cast; ring,
    show ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 by push_cast; ring]
  generalize ((rest.sum : ℕ) : ℝ) = R
  rw [show (t : ℝ) + 1 + R = (t : ℝ) + R + 1 by ring]
  ring


/-- Step 1 (Lemma R, structural part): replacing a non-tight entry `s` by its minimiser `a`. -/
theorem slack_replace (lam : ℝ) (a s : ℕ) (rest : List ℕ) (ha : 2 ≤ a) (has : a ≤ s)
    (hmin : mm lam s = cc lam a)
    (hstep : ∀ t : ℕ, a ≤ t → t < s →
      rhoL (rest.length + 1) * (DL (t + rest.sum) - DL t) ≤ lam * (((rest.sum : ℕ) : ℝ) - 1)) :
    slack lam (a :: rest) ≤ slack lam (s :: rest) := by
  have hma : mm lam s = mm lam a := by
    have h1 := mm_le lam a a ha le_rfl
    have h2 := mm_anti lam a s ha has
    linarith
  have hmS : mm lam (s + rest.sum) ≤ mm lam (a + rest.sum) :=
    mm_anti lam _ _ (by omega) (by omega)
  have hg : ∀ n : ℕ, a + n ≤ s → gfun lam rest a ≤ gfun lam rest (a + n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have := ih (by omega)
      have hs := gfun_succ lam rest (a + n)
      have hst := hstep (a + n) (by omega) (by omega)
      rw [show a + (n + 1) = a + n + 1 by omega]
      linarith
  have := hg (s - a) (by omega)
  rw [show a + (s - a) = s by omega] at this
  rw [slack_cons_eq, slack_cons_eq]
  linarith



theorem Hb_split (t : ℕ) (rest : List ℕ) :
    Hb (t :: rest) = Hb rest + Hb [rest.sum, t] := by
  unfold Hb lgS
  simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
  rw [show ((t + rest.sum : ℕ) : ℝ) = (t : ℝ) + ((rest.sum : ℕ) : ℝ) by push_cast; ring,
    show ((rest.sum + t : ℕ) : ℝ) = (t : ℝ) + ((rest.sum : ℕ) : ℝ) by push_cast; ring]
  ring


/-- The λ-free inequality (★) for the list `t :: rest` (t the smallest entry). -/
def StarIneq (t : ℕ) (rest : List ℕ) : Prop :=
  ((((t :: rest).sum : ℕ) : ℝ) - ((t :: rest).count 1 : ℝ))
      * ((rhoL (rest.length + 1) - rhoL rest.length) * Hb (t :: rest)
          + rhoL rest.length * Hb [rest.sum, t])
    ≤ ((rest.sum : ℕ) : ℝ) * ((1 - rhoL (rest.length + 1)) * Hb (t :: rest)
          - ((t :: rest).count 1 : ℝ))


/-- Step 2: E or CHAIN, combined through (★). -/
theorem slack_chain_final (lam : ℝ) (t : ℕ) (rest : List ℕ)
    (hrest : 0 ≤ slack lam rest) (hpair : 0 ≤ slack lam [rest.sum, t])
    (hstar : StarIneq t rest) (hS : 2 ≤ (t :: rest).sum)
    (hR : 1 ≤ rest.sum) (hr : ((t :: rest).count 1 : ℝ) < (((t :: rest).sum : ℕ) : ℝ))
    (htight : ∀ s ∈ t :: rest, s = 1 ∨ mm lam s = cc lam s) :
    0 ≤ slack lam (t :: rest) := by
  have hE := slack_ge_E lam (t :: rest) hS htight
  have hC := slack_chain lam t rest
  have hH := Hb_split t rest
  simp only [List.length_cons] at hE
  unfold StarIneq at hstar
  set S : ℝ := (((t :: rest).sum : ℕ) : ℝ) with hSdef
  set R : ℝ := ((rest.sum : ℕ) : ℝ) with hRdef
  set r : ℝ := ((t :: rest).count 1 : ℝ)
  set H := Hb (t :: rest)
  set H2 := Hb [rest.sum, t]
  set a := rhoL (rest.length + 1)
  set b := rhoL rest.length
  have hSR : S = (t : ℝ) + R := by rw [hSdef, hRdef]; simp
  have hRpos : (0 : ℝ) < R := by rw [hRdef]; exact_mod_cast hR
  by_contra hneg
  push Not at hneg
  -- E < 0 and C < 0
  have hEneg : (1 - a) * H - r * (1 - lam) - lam * S < 0 := lt_of_le_of_lt hE hneg
  have hCneg : lam * R - (a - b) * H - b * H2 < 0 := by
    have : slack lam (t :: rest) ≥ lam * R - (a - b) * H - b * H2 := by
      rw [hC]; rw [hH] at *; nlinarith [hrest, hpair]
    linarith
  have h1 : R * ((1 - a) * H - r) < R * (lam * (S - r)) := by
    apply mul_lt_mul_of_pos_left _ hRpos; linarith
  have h2 : (S - r) * (lam * R) < (S - r) * ((a - b) * H + b * H2) := by
    apply mul_lt_mul_of_pos_left _ (by linarith); linarith
  nlinarith [hstar, h1, h2]



theorem length_le_sum : ∀ l : List ℕ, (∀ s ∈ l, 1 ≤ s) → l.length ≤ l.sum
  | [], _ => by simp
  | s :: l, h => by
    have := length_le_sum l (fun x hx => h x (by simp [hx]))
    have := h s (by simp)
    simp only [List.length_cons, List.sum_cons]; omega


theorem count_one_le_sum : ∀ l : List ℕ, (∀ s ∈ l, 1 ≤ s) →
    l.count 1 ≤ l.sum ∧ ((∃ s ∈ l, s ≠ 1) → l.count 1 < l.sum)
  | [], _ => by simp
  | s :: l, h => by
    obtain ⟨h1, h2⟩ := count_one_le_sum l (fun x hx => h x (by simp [hx]))
    have hs := h s (by simp)
    rw [List.count_cons, List.sum_cons]
    by_cases hs1 : s = 1
    · subst hs1
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      rintro ⟨x, hx, hx1⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd rfl hx1
      · have := h2 ⟨x, hx, hx1⟩; omega
    · have : (s == 1) = false := by simpa using hs1
      simp only [this]
      refine ⟨by simp; omega, fun _ => by simp; omega⟩


theorem lgS_ones : ∀ l : List ℕ, (∀ s ∈ l, s = 1) → lgS l = 0 ∧ l.sum = l.length ∧ l.count 1 = l.length
  | [], _ => by simp [lgS]
  | s :: l, h => by
    obtain ⟨h1, h2, h3⟩ := lgS_ones l (fun x hx => h x (by simp [hx]))
    have hs := h s (by simp)
    subst hs
    unfold lgS at h1 ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.count_cons_self]
    refine ⟨by simp [h1], by omega, by omega⟩


theorem exists_min_mem (l : List ℕ) (hl : l ≠ []) : ∃ t ∈ l, ∀ s ∈ l, t ≤ s := by
  have hne : l.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
    exact ⟨x, List.mem_toFinset.2 hx⟩
  refine ⟨l.toFinset.min' hne, List.mem_toFinset.1 (Finset.min'_mem _ _), ?_⟩
  intro s hs
  exact Finset.min'_le _ _ (List.mem_toFinset.2 hs)


/-- **(BI) for all lists**, assuming Lemma R and (★) (both pure real inequalities). -/
theorem BIm_all (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (HR : ∀ a t R d : ℕ, 2 ≤ a → a ≤ t → 3 ≤ d → d ≤ R + 1 →
      cc lam a ≤ cc lam ((a : ℝ) + 1) → rhoL d * (DL (t + R) - DL t) ≤ lam * ((R : ℝ) - 1))
    (HS : ∀ (t : ℕ) (rest : List ℕ), 2 ≤ rest.length → (∀ s ∈ t :: rest, 1 ≤ s) →
      (∀ s ∈ rest, t ≤ s) → (t :: rest).count 1 < (t :: rest).sum → StarIneq t rest) :
    ∀ l : List ℕ, 2 ≤ l.length → (∀ s ∈ l, 1 ≤ s) → BIm lam l := by
  suffices H : ∀ d, 2 ≤ d → ∀ l : List ℕ, l.length = d → (∀ s ∈ l, 1 ≤ s) → 0 ≤ slack lam l by
    intro l hl hpos; rw [BIm_iff]; exact H l.length hl l rfl hpos
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    intro l hlen hpos
    match l, hlen with
    | [s1, s2], _ =>
      exact (BIm_iff lam _).1 (BIm_pair lam hl0 hl1 s1 s2 (hpos s1 (by simp)) (hpos s2 (by simp)))
  | succ d hd ih =>
    suffices H2 : ∀ S, ∀ l : List ℕ, l.length = d + 1 → l.sum = S → (∀ s ∈ l, 1 ≤ s) →
        0 ≤ slack lam l by
      intro l hlen hpos; exact H2 l.sum l hlen rfl hpos
    intro S
    induction S using Nat.strong_induction_on with
    | _ S ihS =>
    intro l hlen hsum hpos
    by_cases hnt : ∃ s ∈ l, 2 ≤ s ∧ mm lam s ≠ cc lam s
    · obtain ⟨s, hs, hs2, hne⟩ := hnt
      obtain ⟨k, hk2, hks, hke⟩ := mm_eq lam s hs2
      have hklt : k < s := by
        rcases lt_or_eq_of_le hks with h | h
        · exact h
        · exact absurd (h ▸ hke) hne
      have hperm : l.Perm (s :: l.erase s) := List.perm_cons_erase hs
      have hrlen : (l.erase s).length = d := by
        rw [List.length_erase_of_mem hs, hlen]; rfl
      have hrpos : ∀ x ∈ l.erase s, 1 ≤ x := fun x hx => hpos x (List.mem_of_mem_erase hx)
      have hRge := length_le_sum _ hrpos
      have hsumS : s + (l.erase s).sum = S := by
        have := hperm.sum_eq; simp at this; omega
      rw [slack_perm lam hperm]
      have hcc : cc lam k ≤ cc lam ((k : ℝ) + 1) := by
        have := mm_le lam s (k + 1) (by omega) (by omega)
        push_cast at this
        rw [← hke]; exact this
      have hrep := slack_replace lam k s (l.erase s) hk2 hks hke (by
        intro t hkt hts
        exact HR k t (l.erase s).sum ((l.erase s).length + 1) hk2 hkt (by omega) (by omega) hcc)
      have hIH := ihS (k + (l.erase s).sum) (by omega) (k :: l.erase s)
        (by simp [hrlen]) (by simp) (by
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact hrpos x hx)
      linarith
    · push Not at hnt
      have htight : ∀ s ∈ l, s = 1 ∨ mm lam s = cc lam s := by
        intro s hs
        by_cases h1 : s = 1
        · exact Or.inl h1
        · exact Or.inr (hnt s hs (by have := hpos s hs; omega))
      have hS2 : 2 ≤ l.sum := by have := length_le_sum l hpos; omega
      by_cases hall : ∀ s ∈ l, s = 1
      · obtain ⟨h1, h2, h3⟩ := lgS_ones l hall
        have hE := slack_ge_E lam l hS2 htight
        have hn : (2 : ℝ) ≤ (l.length : ℝ) := by rw [hlen]; exact_mod_cast (by omega : 2 ≤ d + 1)
        have hlogn : Real.log (l.length : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        have hE0 : (1 - rhoL l.length) * Hb l - (l.count 1 : ℝ) * (1 - lam)
            - lam * ((l.sum : ℕ) : ℝ) = 0 := by
          unfold rhoL Hb
          rw [h1, h2, h3]
          field_simp
          ring
        linarith
      · push Not at hall
        obtain ⟨s0, hs0, hs01⟩ := hall
        have hlne : l ≠ [] := by intro h; rw [h] at hs0; simp at hs0
        obtain ⟨t, ht, hmin⟩ := exists_min_mem l hlne
        have hperm : l.Perm (t :: l.erase t) := List.perm_cons_erase ht
        have hrlen : (l.erase t).length = d := by
          rw [List.length_erase_of_mem ht, hlen]; rfl
        have hrpos : ∀ x ∈ l.erase t, 1 ≤ x := fun x hx => hpos x (List.mem_of_mem_erase hx)
        have hRge := length_le_sum _ hrpos
        have ht1 := hpos t ht
        have hcnt := (count_one_le_sum l hpos).2 ⟨s0, hs0, hs01⟩
        have hcnt' : (t :: l.erase t).count 1 < (t :: l.erase t).sum := by
          rw [← hperm.count_eq, ← hperm.sum_eq]; exact hcnt
        rw [slack_perm lam hperm]
        apply slack_chain_final lam t (l.erase t)
        · exact ih (l.erase t) hrlen hrpos
        · exact (BIm_iff lam _).1 (BIm_pair lam hl0 hl1 _ t (by omega) ht1)
        · apply HS t (l.erase t) (by omega)
          · intro x hx; exact hpos x (hperm.mem_iff.2 hx)
          · intro x hx; exact hmin x (List.mem_of_mem_erase hx)
          · exact hcnt'
        · rw [← hperm.sum_eq]; exact hS2
        · omega
        · exact_mod_cast hcnt'
        · intro x hx; exact htight x (hperm.mem_iff.2 hx)


/-- `(x+1) log(x+1) − x log x ≥ log x + 1` for `x ≥ 1`. -/
theorem f_lower (x : ℝ) (hx : 1 ≤ x) :
    Real.log x + 1 ≤ (x + 1) * Real.log (x + 1) - x * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x + 1) = Real.log x + Real.log ((x + 1) / x) := by
    rw [← Real.log_mul hx0.ne' (by positivity)]; congr 1; field_simp
  have h2 : 1 - ((x + 1) / x)⁻¹ ≤ Real.log ((x + 1) / x) :=
    Real.one_sub_inv_le_log_of_pos (by positivity)
  have h3 : ((x + 1) / x)⁻¹ = x / (x + 1) := by rw [inv_div]
  rw [h3] at h2
  have h4 : (x + 1) * (1 - x / (x + 1)) = 1 := by field_simp; ring
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ x + 1)]


/-- `(y+1) log(y+1) − y log y ≤ log(y+1) + 1` for `y ≥ 1`. -/
theorem f_upper (y : ℝ) (hy : 1 ≤ y) :
    (y + 1) * Real.log (y + 1) - y * Real.log y ≤ Real.log (y + 1) + 1 := by
  have hy0 : 0 < y := by linarith
  have h1 : Real.log (y + 1) = Real.log y + Real.log ((y + 1) / y) := by
    rw [← Real.log_mul hy0.ne' (by positivity)]; congr 1; field_simp
  have h2 : Real.log ((y + 1) / y) ≤ (y + 1) / y - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h4 : y * ((y + 1) / y - 1) = 1 := by field_simp; ring
  have : y * Real.log ((y + 1) / y) ≤ 1 := by
    have h5 := mul_le_mul_of_nonneg_left h2 hy0.le
    rw [h4] at h5; exact h5
  nlinarith [h1]


theorem sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 * n + 1 ≤ n ^ 2 := by nlinarith
    calc (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      _ ≤ n ^ 2 + n ^ 2 := by omega
      _ ≤ 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring


set_option maxHeartbeats 800000 in
/-- **Lemma R** (the reduction step of (BI) for `d ≥ 3`). -/
theorem lemmaR (lam : ℝ) (a t R d : ℕ) (ha : 2 ≤ a) (hat : a ≤ t) (hd : 3 ≤ d) (hdR : d ≤ R + 1)
    (hcc : cc lam a ≤ cc lam ((a : ℝ) + 1)) :
    rhoL d * (DL (t + R) - DL t) ≤ lam * ((R : ℝ) - 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ht' : (a : ℝ) ≤ t := by exact_mod_cast hat
  have hR2 : 2 ≤ R := by omega
  have hR' : (2 : ℝ) ≤ R := by exact_mod_cast hR2
  -- (1) lambda * a ≥ DL a − 1
  have hlam : ((a : ℝ) + 1) * Real.log ((a : ℝ) + 1) / Real.log 2
      - (a : ℝ) * Real.log a / Real.log 2 - 1 ≤ lam * a := by
    unfold cc at hcc; nlinarith [hcc]
  -- (2) DL a ≥ (log a + 1)/log 2
  have hfa := f_lower a (by linarith)
  have hlam2 : (Real.log a + 1) / Real.log 2 - 1 ≤ lam * a := by
    have : (Real.log a + 1) / Real.log 2 ≤ ((a : ℝ) + 1) * Real.log ((a : ℝ) + 1) / Real.log 2
        - (a : ℝ) * Real.log a / Real.log 2 := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right hfa hl2.le
    linarith
  -- (3) DL(t+R) − DL t ≤ (log(t+R+1) − log t)/log 2
  have htR : ((t + R : ℕ) : ℝ) = (t : ℝ) + R := by push_cast; ring
  have hdiff : DL (t + R) - DL t ≤ (Real.log ((t : ℝ) + R + 1) - Real.log t) / Real.log 2 := by
    unfold DL
    rw [htR, ← sub_div]
    apply div_le_div_of_nonneg_right _ hl2.le
    have u := f_upper ((t : ℝ) + R) (by linarith)
    have l := f_lower (t : ℝ) (by linarith)
    linarith
  -- (4) log(t+R+1) − log t ≤ log(1 + (R+1)/a)
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog4 : Real.log ((t : ℝ) + R + 1) - Real.log t ≤ Real.log (1 + ((R : ℝ) + 1) / a) := by
    rw [← Real.log_div (by positivity) ht0.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ ht0]
    have : ((R : ℝ) + 1) / a * t ≥ (R : ℝ) + 1 := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      nlinarith
    nlinarith
  -- (5) 0 ≤ rho_d ≤ rho_{R+1}
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : Real.log 2 < Real.log d := Real.log_lt_log (by norm_num) (by linarith)
  have hlogdpos : 0 < Real.log d := lt_trans hl2 hlogd
  have hdR' : (d : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast hdR
  have hlogdR : Real.log d ≤ Real.log ((R : ℝ) + 1) := Real.log_le_log (by linarith) hdR'
  have hrho0 : 0 ≤ rhoL d := by
    unfold rhoL; rw [sub_nonneg, div_le_one hlogdpos]; exact hlogd.le
  have hrhoR : rhoL d ≤ 1 - Real.log 2 / Real.log ((R : ℝ) + 1) := by
    unfold rhoL
    have : Real.log 2 / Real.log ((R : ℝ) + 1) ≤ Real.log 2 / Real.log d :=
      div_le_div_of_nonneg_left hl2.le hlogdpos hlogdR
    linarith
  -- combine: LHS ≤ rhoR * log(1+(R+1)/a) / log 2
  set ρ := 1 - Real.log 2 / Real.log ((R : ℝ) + 1) with hρ
  set Λ := Real.log (1 + ((R : ℝ) + 1) / a) with hΛ
  have hΛ0 : 0 ≤ Λ := by
    apply Real.log_nonneg
    have h : (0 : ℝ) ≤ ((R : ℝ) + 1) / a := by positivity
    linarith
  have hLHS : rhoL d * (DL (t + R) - DL t) ≤ ρ * (Λ / Real.log 2) := by
    have h1 : DL (t + R) - DL t ≤ Λ / Real.log 2 :=
      le_trans hdiff (div_le_div_of_nonneg_right hlog4 hl2.le)
    have h2 : 0 ≤ Λ / Real.log 2 := div_nonneg hΛ0 hl2.le
    calc rhoL d * (DL (t + R) - DL t) ≤ rhoL d * (Λ / Real.log 2) :=
          mul_le_mul_of_nonneg_left h1 hrho0
      _ ≤ ρ * (Λ / Real.log 2) := mul_le_mul_of_nonneg_right hrhoR h2
  -- key numeric inequality: ρ * a * Λ ≤ (log a + 1 − log 2) (R − 1)
  have haΛ : (a : ℝ) * Λ ≤ (R : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 + ((R : ℝ) + 1) / a by positivity)
    have e : (a : ℝ) * (1 + ((R : ℝ) + 1) / a - 1) = (R : ℝ) + 1 := by field_simp; ring
    rw [← e]; exact mul_le_mul_of_nonneg_left this (by linarith)
  have hloga : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) ha'
  have hkey : ρ * ((a : ℝ) * Λ) ≤ (Real.log a + 1 - Real.log 2) * ((R : ℝ) - 1) := by
    have hlogR1 : 0 < Real.log ((R : ℝ) + 1) := Real.log_pos (by linarith)
    rcases Nat.lt_or_ge R 3 with hR3 | hR3
    · -- R = 2, d = 3
      have hR2e : R = 2 := by omega
      subst hR2e
      have e3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h3u : Real.log (3 / 2) ≤ 1 / 2 := by
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 / 2 by norm_num); linarith
      have h3l : 1 / 3 ≤ Real.log (3 / 2) := by
        have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 3 / 2 by norm_num)
        norm_num at h; linarith
      have hl2v := Real.log_two_gt_d9
      have hl2u := Real.log_two_lt_d9
      have hcast : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
      have hl3 : 0 < Real.log 3 := by linarith
      have hq : 0.58 ≤ Real.log 2 / Real.log 3 := by
        rw [le_div_iff₀ hl3]; linarith
      have hq1 : Real.log 2 / Real.log 3 ≤ 1 := by
        rw [div_le_one hl3]; linarith
      have hρv : ρ ≤ 0.42 := by rw [hρ, hcast]; linarith
      have hρ0 : 0 ≤ ρ := by rw [hρ, hcast]; linarith
      have hgoalR : (Real.log a + 1 - Real.log 2) * (((2 : ℕ) : ℝ) - 1)
          = Real.log a + 1 - Real.log 2 := by push_cast; ring
      rw [hgoalR]
      rcases Nat.lt_or_ge a 3 with ha3 | ha3
      · have hae : a = 2 := by omega
        subst hae
        have hΛv : Λ ≤ Real.log 2 + 1 / 4 := by
          rw [hΛ]
          have e : (1 : ℝ) + (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = 2 * (5 / 4) := by
            push_cast; norm_num
          rw [e, Real.log_mul (by norm_num) (by norm_num)]
          have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / 4 by norm_num)
          linarith
        have h2Λ : ((2 : ℕ) : ℝ) * Λ ≤ 1.9 := by push_cast; linarith
        have h2Λ0 : 0 ≤ ((2 : ℕ) : ℝ) * Λ := by positivity
        have := mul_le_mul hρv h2Λ h2Λ0 (by norm_num)
        have hfin : Real.log ((2 : ℕ) : ℝ) + 1 - Real.log 2 = 1 := by push_cast; ring
        rw [hfin]; push_cast at this ⊢; norm_num at this; linarith
      · have ha3' : (3 : ℝ) ≤ a := by exact_mod_cast ha3
        have hloga3 : Real.log 3 ≤ Real.log a := Real.log_le_log (by norm_num) ha3'
        have h3Λ : (a : ℝ) * Λ ≤ 3 := by
          have := haΛ; rw [hcast] at this; exact this
        have h3Λ0 : 0 ≤ (a : ℝ) * Λ := by positivity
        have := mul_le_mul hρv h3Λ h3Λ0 (by norm_num)
        norm_num at this; linarith
    · -- R ≥ 3: ρ (R+1) ≤ R − 1
      have hpow : ((R + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (R + 1) := by
        exact_mod_cast sq_le_two_pow (R + 1) (by omega)
      have hlogpow : 2 * Real.log ((R : ℝ) + 1) ≤ ((R : ℝ) + 1) * Real.log 2 := by
        have h := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow, Real.log_pow] at h
        push_cast at h; linarith
      have hρR : ρ * ((R : ℝ) + 1) ≤ (R : ℝ) - 1 := by
        rw [hρ]
        have : Real.log 2 / Real.log ((R : ℝ) + 1) * ((R : ℝ) + 1) ≥ 2 := by
          rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ hlogR1]; linarith
        nlinarith
      have hρ0 : 0 ≤ ρ := by
        rw [hρ, sub_nonneg, div_le_one hlogR1]
        exact Real.log_le_log (by norm_num) (by linarith)
      have h1 : ρ * ((a : ℝ) * Λ) ≤ ρ * ((R : ℝ) + 1) := mul_le_mul_of_nonneg_left haΛ hρ0
      have h2 : (R : ℝ) - 1 ≤ (Real.log a + 1 - Real.log 2) * ((R : ℝ) - 1) := by
        nlinarith
      linarith
  -- final
  have hRHS : (Real.log a + 1 - Real.log 2) / (Real.log 2 * a) * ((R : ℝ) - 1)
      ≤ lam * ((R : ℝ) - 1) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [div_le_iff₀ (by positivity)]
    have : (Real.log a + 1) / Real.log 2 - 1 = (Real.log a + 1 - Real.log 2) / Real.log 2 := by
      field_simp
    rw [this, div_le_iff₀ hl2] at hlam2
    nlinarith
  have hmid : ρ * (Λ / Real.log 2) ≤ (Real.log a + 1 - Real.log 2) / (Real.log 2 * a) * ((R : ℝ) - 1) := by
    rw [show ρ * (Λ / Real.log 2) = ρ * ((a : ℝ) * Λ) / (Real.log 2 * a) by field_simp]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hkey (by positivity)
  linarith







/-- Chord bound for the concave function `s ↦ s log(M/s)` between `a` and `M`. -/
theorem chord_term (M a s : ℝ) (ha : 0 < a) (has : a ≤ s) (hsM : s ≤ M) (haM : a < M) :
    (M - s) / (M - a) * (a * Real.log (M / a)) ≤ s * Real.log (M / s) := by
  have hM : 0 < M := by linarith
  have hs : 0 < s := by linarith
  set θ := (M - s) / (M - a) with hθ
  have hMa : 0 < M - a := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hMa.le
  have hθ1 : θ ≤ 1 := by rw [div_le_one hMa]; linarith
  have hcomb : θ * a + (1 - θ) * M = s := by
    rw [hθ]; field_simp; ring
  have hc := Real.concaveOn_negMulLog.2 (x := a) (y := M) (Set.mem_Ici.2 ha.le)
    (Set.mem_Ici.2 hM.le) hθ0 (by linarith : (0:ℝ) ≤ 1 - θ) (by ring)
  simp only [smul_eq_mul] at hc
  rw [hcomb] at hc
  simp only [Real.negMulLog] at hc
  rw [Real.log_div hM.ne' ha.ne', Real.log_div hM.ne' hs.ne']
  have : s * Real.log M = θ * a * Real.log M + (1 - θ) * M * Real.log M := by
    rw [← hcomb]; ring
  nlinarith [hc, this]


theorem list_chord (M a : ℝ) (ha : 0 < a) (haM : a < M) : ∀ l : List ℕ,
    (∀ s ∈ l, a ≤ (s : ℝ) ∧ (s : ℝ) ≤ M) →
    (l.map fun s : ℕ => M - (s : ℝ)).sum / (M - a) * (a * Real.log (M / a))
      ≤ (l.map fun s : ℕ => (s : ℝ) * Real.log (M / s)).sum
  | [], _ => by simp
  | s :: l, h => by
    have ih := list_chord M a ha haM l (fun x hx => h x (by simp [hx]))
    have hs := h s (by simp)
    have ht := chord_term M a s ha hs.1 hs.2 haM
    simp only [List.map_cons, List.sum_cons]
    rw [add_div, add_mul]
    linarith


theorem sum_slog (M : ℝ) (hM : 0 < M) : ∀ l : List ℕ, (∀ s ∈ l, 1 ≤ s) →
    (l.map fun s : ℕ => (s : ℝ) * Real.log (M / s)).sum = ((l.sum : ℕ) : ℝ) * Real.log M - lgS l
  | [], _ => by simp [lgS]
  | s :: l, h => by
    have ih := sum_slog M hM l (fun x hx => h x (by simp [hx]))
    have hs : (0 : ℝ) < s := by exact_mod_cast (h s (by simp))
    unfold lgS at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Real.log_div hM.ne' hs.ne']
    push_cast; ring


theorem sum_M_sub (M : ℝ) : ∀ l : List ℕ,
    (l.map fun s : ℕ => M - (s : ℝ)).sum = l.length * M - ((l.sum : ℕ) : ℝ)
  | [] => by simp
  | s :: l => by
    have ih := sum_M_sub M l
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]; push_cast; ring


theorem le_sum_of_mem : ∀ (l : List ℕ) (s : ℕ), s ∈ l → s ≤ l.sum
  | [], _, h => by simp at h
  | x :: l, s, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := le_sum_of_mem l s h; simp; omega



/-- Explicit real inequality for the case `r ≥ 1` (`n = d - 1`). -/
def StarR1 (n S r : ℕ) : Prop :=
  0 ≤ ((S : ℝ) - 1) * Real.log n - ((S : ℝ) - r) * (Real.log ((n : ℝ) + 1) - Real.log n) ∧
  ((S : ℝ) - 1) * Real.log n * Real.log 2 * r * Real.log ((n : ℝ) + 1)
      + ((S : ℝ) - r) * Real.log ((n : ℝ) + 1) * (Real.log n - Real.log 2)
        * ((S : ℝ) * Real.log S - ((S : ℝ) - 1) * Real.log ((S : ℝ) - 1))
    ≤ (n : ℝ) * S * Real.log S / ((S : ℝ) - 1) * Real.log 2
        * (((S : ℝ) - 1) * Real.log n - ((S : ℝ) - r) * (Real.log ((n : ℝ) + 1) - Real.log n))


/-- Explicit real inequality for the case `r = 0` (`t ≥ 2` the smallest entry). -/
def StarR0 (n t S : ℕ) : Prop :=
  0 ≤ ((S : ℝ) - t) * Real.log n - (S : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n) ∧
  ((t : ℝ) * Real.log ((S : ℝ) / t) + t)
      * ((S : ℝ) * Real.log ((n : ℝ) + 1) * (Real.log n - Real.log 2)
          - Real.log 2 * (((S : ℝ) - t) * Real.log n - (S : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n)))
    ≤ ((n : ℝ) - 1) * t * Real.log (((S : ℝ) - t) / t)
        * (Real.log 2 * (((S : ℝ) - t) * Real.log n - (S : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log n)))


/-- StarIneq from its form multiplied by `log 2 · log(n+1) · log n`. -/
theorem starIneq_of_core (t : ℕ) (rest : List ℕ) (hn : 2 ≤ rest.length)
    (h : ((((t :: rest).sum : ℕ) : ℝ) - ((t :: rest).count 1 : ℝ))
        * (Real.log 2 * (Real.log ((rest.length : ℝ) + 1) - Real.log rest.length)
              * (Hb (t :: rest) * Real.log 2)
            + Real.log ((rest.length : ℝ) + 1) * (Real.log rest.length - Real.log 2)
              * (Hb [rest.sum, t] * Real.log 2))
      ≤ ((rest.sum : ℕ) : ℝ) * Real.log rest.length * Real.log 2
          * (Hb (t :: rest) * Real.log 2 - ((t :: rest).count 1 : ℝ) * Real.log ((rest.length : ℝ) + 1))) :
    StarIneq t rest := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (2 : ℝ) ≤ rest.length := by exact_mod_cast hn
  have hB : 0 < Real.log (rest.length : ℝ) := Real.log_pos (by linarith)
  have hA : 0 < Real.log ((rest.length : ℝ) + 1) := Real.log_pos (by linarith)
  unfold StarIneq rhoL
  have hcast : ((rest.length + 1 : ℕ) : ℝ) = (rest.length : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hpos : 0 < Real.log 2 * Real.log ((rest.length : ℝ) + 1) * Real.log rest.length := by positivity
  apply le_of_mul_le_mul_right _ hpos
  have e1 : ((((t :: rest).sum : ℕ) : ℝ) - ((t :: rest).count 1 : ℝ))
      * ((1 - Real.log 2 / Real.log ((rest.length : ℝ) + 1) - (1 - Real.log 2 / Real.log rest.length))
          * Hb (t :: rest) + (1 - Real.log 2 / Real.log rest.length) * Hb [rest.sum, t])
      * (Real.log 2 * Real.log ((rest.length : ℝ) + 1) * Real.log rest.length)
      = ((((t :: rest).sum : ℕ) : ℝ) - ((t :: rest).count 1 : ℝ))
        * (Real.log 2 * (Real.log ((rest.length : ℝ) + 1) - Real.log rest.length)
              * (Hb (t :: rest) * Real.log 2)
            + Real.log ((rest.length : ℝ) + 1) * (Real.log rest.length - Real.log 2)
              * (Hb [rest.sum, t] * Real.log 2)) := by
    field_simp; ring
  have e2 : ((rest.sum : ℕ) : ℝ) * ((1 - (1 - Real.log 2 / Real.log ((rest.length : ℝ) + 1)))
          * Hb (t :: rest) - ((t :: rest).count 1 : ℝ))
      * (Real.log 2 * Real.log ((rest.length : ℝ) + 1) * Real.log rest.length)
      = ((rest.sum : ℕ) : ℝ) * Real.log rest.length * Real.log 2
          * (Hb (t :: rest) * Real.log 2 - ((t :: rest).count 1 : ℝ) * Real.log ((rest.length : ℝ) + 1)) := by
    field_simp; ring
  rw [e1, e2]; exact h



theorem count_sum_bound : ∀ l : List ℕ, (∀ s ∈ l, 1 ≤ s) →
    l.count 1 + 2 * (l.length - l.count 1) ≤ l.sum ∧ l.count 1 ≤ l.length
  | [], _ => by simp
  | s :: l, h => by
    obtain ⟨h1, h2⟩ := count_sum_bound l (fun x hx => h x (by simp [hx]))
    have hs := h s (by simp)
    rw [List.count_cons]
    simp only [List.length_cons, List.sum_cons]
    by_cases hs1 : s = 1
    · subst hs1; simp; omega
    · have : (s == 1) = false := by simpa using hs1
      simp only [this]; simp; omega


theorem sum_ge_mul : ∀ (l : List ℕ) (t : ℕ), (∀ s ∈ l, t ≤ s) → l.length * t ≤ l.sum
  | [], _, _ => by simp
  | s :: l, t, h => by
    have := sum_ge_mul l t (fun x hx => h x (by simp [hx]))
    have hs := h s (by simp)
    simp only [List.length_cons, List.sum_cons]; nlinarith


theorem Hb_mul (l : List ℕ) : Hb l * Real.log 2 = ((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ) - lgS l := by
  have hc : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold Hb; field_simp


theorem sum_all_one : ∀ l : List ℕ, (∀ b ∈ l, b = 1) → l.sum = l.length
  | [], _ => by simp
  | x :: l, h => by
    have := sum_all_one l (fun b hb => h b (by simp [hb]))
    have hx := h x (by simp)
    simp [hx, this]; omega


/-- (★) from the explicit real inequalities `StarR1` and `StarR0`. -/
theorem star_of_R
    (HR1 : ∀ n S r : ℕ, 2 ≤ n → n + 2 ≤ S → 1 ≤ r → r ≤ n → 2 * (n + 1) ≤ S + r → StarR1 n S r)
    (HR0 : ∀ n t S : ℕ, 2 ≤ n → 2 ≤ t → (n + 1) * t ≤ S → StarR0 n t S)
    (t : ℕ) (rest : List ℕ) (hn : 2 ≤ rest.length) (hpos : ∀ s ∈ t :: rest, 1 ≤ s)
    (hmin : ∀ s ∈ rest, t ≤ s) (hcnt : (t :: rest).count 1 < (t :: rest).sum) :
    StarIneq t rest := by
  apply starIneq_of_core t rest hn
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (2 : ℝ) ≤ rest.length := by exact_mod_cast hn
  have hB : 0 < Real.log (rest.length : ℝ) := Real.log_pos (by linarith)
  have ht1 := hpos t (by simp)
  obtain ⟨hcs, hcl⟩ := count_sum_bound (t :: rest) hpos
  simp only [List.length_cons] at hcs hcl
  have hsumc : (t :: rest).sum = t + rest.sum := by simp
  have hRge := sum_ge_mul rest t hmin
  have hSR : (((t :: rest).sum : ℕ) : ℝ) = (t : ℝ) + ((rest.sum : ℕ) : ℝ) := by
    rw [List.sum_cons, Nat.cast_add]
  have hH2e : Hb [rest.sum, t] * Real.log 2 = (((rest.sum : ℕ) : ℝ) + t) * Real.log (((rest.sum : ℕ) : ℝ) + t)
      - (((rest.sum : ℕ) : ℝ) * Real.log ((rest.sum : ℕ) : ℝ) + (t : ℝ) * Real.log t) := by
    rw [Hb_mul]; unfold lgS
    simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil, Nat.cast_add]
  have hHne : Hb (t :: rest) * Real.log 2 = ((t : ℝ) + ((rest.sum : ℕ) : ℝ))
      * Real.log ((t : ℝ) + ((rest.sum : ℕ) : ℝ)) - ((t : ℝ) * Real.log t + lgS rest) := by
    rw [Hb_mul, hSR]; unfold lgS; simp only [List.map_cons, List.sum_cons]
  -- chord facts (stated before generalizing)
  have hin_rest : ∀ s ∈ rest, (t : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ ((rest.sum : ℕ) : ℝ) := by
    intro s hs
    exact ⟨by exact_mod_cast hmin s hs, by exact_mod_cast le_sum_of_mem rest s hs⟩
  have hrestpos : ∀ s ∈ rest, 1 ≤ s := fun x hx => hpos x (by simp [hx])
  rw [hSR, hHne, hH2e]
  by_cases hr : (t :: rest).count 1 = 0
  · -- r = 0
    have ht2 : 2 ≤ t := by
      by_contra h
      have : t = 1 := by omega
      rw [this, List.count_cons_self] at hr; omega
    have hS : (rest.length + 1) * t ≤ (t :: rest).sum := by rw [hsumc]; nlinarith
    obtain ⟨hcoef, hY⟩ := HR0 rest.length t _ hn ht2 hS
    rw [hSR] at hcoef hY
    have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht2
    have ht0 : (0 : ℝ) < t := by linarith
    have hRt : (rest.length : ℝ) * t ≤ ((rest.sum : ℕ) : ℝ) := by exact_mod_cast hRge
    have hch0 := list_chord ((rest.sum : ℕ) : ℝ) t ht0 (by nlinarith) rest hin_rest
    have hR0 : (0 : ℝ) < ((rest.sum : ℕ) : ℝ) := by nlinarith
    rw [sum_M_sub, sum_slog _ hR0 rest hrestpos] at hch0
    rw [hr]
    generalize ((rest.sum : ℕ) : ℝ) = R at *
    generalize (rest.length : ℝ) = n at *
    generalize lgS rest = G at *
    have hRt2 : 2 * (t : ℝ) ≤ R := by nlinarith
    have hlogRt : 0 ≤ Real.log (R / t) := Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
    have hHp : (n - 1) * t * Real.log (R / t) ≤ R * Real.log R - G := by
      have e : (n * R - R) / (R - t) * ((t : ℝ) * Real.log (R / t))
          ≥ (n - 1) * t * Real.log (R / t) := by
        rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        have h1 : 0 ≤ (n - 1) * t * Real.log (R / t) :=
          mul_nonneg (mul_nonneg (by linarith) ht0.le) hlogRt
        nlinarith
      linarith
    have hRtS : (t + R - t) / t = R / t := by ring_nf
    rw [hRtS] at hY
    rw [show (t : ℝ) + R - t = R by ring] at hcoef hY
    -- H2 in the split form
    have hl1 : Real.log ((R + t) / t) = Real.log (R + t) - Real.log t :=
      Real.log_div (by linarith) ht0.ne'
    have hl2 : Real.log ((R + t) / R) = Real.log (R + t) - Real.log R :=
      Real.log_div (by linarith) hR0.ne'
    have hRlog : R * Real.log ((R + t) / R) ≤ t := by
      have := Real.log_le_sub_one_of_pos (show 0 < (R + t) / R by positivity)
      have e : R * ((R + t) / R - 1) = t := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left this hR0.le]
    have hRlog0 : 0 ≤ R * Real.log ((R + t) / R) :=
      mul_nonneg hR0.le (Real.log_nonneg (by rw [le_div_iff₀ hR0]; linarith))
    have htlog0 : 0 ≤ (t : ℝ) * Real.log ((R + t) / t) :=
      mul_nonneg ht0.le (Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith))
    set H2 := (R + t) * Real.log (R + t) - (R * Real.log R + (t : ℝ) * Real.log t) with hH2def
    have hH2s : H2 = (t : ℝ) * Real.log ((R + t) / t) + R * Real.log ((R + t) / R) := by
      rw [hH2def, hl1, hl2]; ring
    have hS' : (t : ℝ) + R = R + t := by ring
    have hH2u : H2 ≤ (t : ℝ) * Real.log ((t + R) / t) + t := by
      rw [hH2s, hS']; linarith
    have hH20 : 0 ≤ H2 := by rw [hH2s]; linarith
    have hsplit : ((t : ℝ) + R) * Real.log ((t : ℝ) + R) - ((t : ℝ) * Real.log t + G)
        = (R * Real.log R - G) + H2 := by rw [hH2def, hS']; ring
    rw [hsplit]
    set coef := R * Real.log n - (t + R) * (Real.log (n + 1) - Real.log n) with hcoefdef
    set D := (t + R) * Real.log (n + 1) * (Real.log n - Real.log 2) - Real.log 2 * coef with hDdef
    have hcc : 0 ≤ Real.log 2 * coef := mul_nonneg hc.le hcoef
    have hHp0 : 0 ≤ R * Real.log R - G :=
      le_trans (mul_nonneg (mul_nonneg (by linarith) ht0.le) hlogRt) hHp
    have hid : (t + R) * Real.log (n + 1) * (Real.log n - Real.log 2) * H2
        = H2 * D + H2 * (Real.log 2 * coef) := by rw [hDdef]; ring
    have key : (t + R) * Real.log (n + 1) * (Real.log n - Real.log 2) * H2
        ≤ ((R * Real.log R - G) + H2) * (Real.log 2 * coef) := by
      rw [hid]
      have h1 : 0 ≤ (R * Real.log R - G) * (Real.log 2 * coef) := mul_nonneg hHp0 hcc
      rcases le_or_gt D 0 with hD | hD
      · have h3 : H2 * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH20 hD
        linarith
      · have h2 : H2 * D ≤ ((t : ℝ) * Real.log ((t + R) / t) + t) * D :=
          mul_le_mul_of_nonneg_right hH2u hD.le
        have h4 : (n - 1) * t * Real.log (R / t) * (Real.log 2 * coef)
            ≤ (R * Real.log R - G) * (Real.log 2 * coef) := mul_le_mul_of_nonneg_right hHp hcc
        have hY' : ((t : ℝ) * Real.log ((t + R) / t) + t) * D
            ≤ (n - 1) * t * Real.log (R / t) * (Real.log 2 * coef) := hY
        linarith
    push_cast
    rw [hcoefdef] at key
    linear_combination key
  · -- r ≥ 1, so t = 1
    have hr1 : 1 ≤ (t :: rest).count 1 := by omega
    have htone : t = 1 := by
      by_contra h
      have : (t :: rest).count 1 = 0 := by
        apply List.count_eq_zero.2
        intro hm
        rcases List.mem_cons.1 hm with h1 | h1
        · exact h h1.symm
        · have := hmin 1 h1; omega
      omega
    subst htone
    have hrn : (1 :: rest).count 1 ≤ rest.length := by
      by_contra h
      have hrl : (1 :: rest).count 1 = (1 :: rest).length := by rw [List.length_cons]; omega
      have hall := List.count_eq_length.1 hrl
      have := sum_all_one _ (fun b hb => (hall b hb).symm)
      omega
    have hS2 : 2 * (rest.length + 1) ≤ (1 :: rest).sum + (1 :: rest).count 1 := by omega
    have hSn : rest.length + 2 ≤ (1 :: rest).sum := by omega
    obtain ⟨hK, hX⟩ := HR1 rest.length _ _ hn hSn hr1 hrn hS2
    have hSn' : ((rest.length : ℝ) + 2) ≤ (((1 :: rest).sum : ℕ) : ℝ) := by exact_mod_cast hSn
    have hS1 : (1 : ℝ) < (((1 :: rest).sum : ℕ) : ℝ) := by linarith
    -- chord over all entries
    have hall_in : ∀ s ∈ (1 :: rest), (1 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (((1 :: rest).sum : ℕ) : ℝ) := by
      intro s hs
      exact ⟨by exact_mod_cast hpos s hs, by exact_mod_cast le_sum_of_mem _ s hs⟩
    have hch := list_chord _ 1 one_pos hS1 (1 :: rest) hall_in
    rw [sum_M_sub, sum_slog _ (by linarith) (1 :: rest) hpos] at hch
    simp only [List.length_cons, div_one, one_mul] at hch
    have hlgS : lgS (1 :: rest) = (1 : ℝ) * Real.log 1 + lgS rest := by
      unfold lgS; simp
    rw [hlgS, hSR, Nat.cast_succ] at hch
    rw [hSR] at hK hX hSn' hS1
    generalize ((rest.sum : ℕ) : ℝ) = R at *
    generalize (rest.length : ℝ) = n at *
    generalize lgS rest = G at *
    generalize (((1 :: rest).count 1 : ℕ) : ℝ) = r at *
    push_cast at hch hK hX hSn' hS1 ⊢
    simp only [Real.log_one, mul_zero, zero_add] at hch ⊢
    have hRpos : 0 < R := by linarith
    set K := (1 + R - 1) * Real.log n - (1 + R - r) * (Real.log (n + 1) - Real.log n) with hKdef
    have hh : n * (1 + R) * Real.log (1 + R) / (1 + R - 1) ≤ (1 + R) * Real.log (1 + R) - G := by
      have e : ((n + 1) * (1 + R) - (1 + R)) / (1 + R - 1) * Real.log (1 + R)
          = n * (1 + R) * Real.log (1 + R) / (1 + R - 1) := by ring
      rw [e] at hch; exact hch
    have hcK : 0 ≤ Real.log 2 * K := mul_nonneg hc.le hK
    have h3 := mul_le_mul_of_nonneg_right hh hcK
    rw [show (1 : ℝ) + R - 1 = R by ring] at hX h3 hKdef
    rw [show R + 1 = 1 + R by ring]
    rw [hKdef] at hX h3
    linear_combination hX + h3



theorem log_ge_of (m M : ℝ) (hm : 0 < m) (hM : 0 < M) : Real.log M + 1 - M / m ≤ Real.log m := by
  have h := Real.log_le_sub_one_of_pos (show 0 < M / m by positivity)
  rw [Real.log_div hM.ne' hm.ne'] at h
  linarith


theorem lb2 : (0.6931471 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931472 := by
  have := Real.log_two_gt_d9; have := Real.log_two_lt_d9
  constructor <;> norm_num at * <;> linarith


theorem lb3 : (1.0983356 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.0988795 := by
  have h2 := lb2
  have eP : Real.log (243 : ℝ) = 5 * Real.log 3 := by
    rw [show (243 : ℝ) = 3 ^ 5 by norm_num, Real.log_pow]; norm_num
  have eM : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2^8 by norm_num]
    simp [Real.log_pow]
  have g1 := log_ge_of (243 : ℝ) 256 (by norm_num) (by norm_num)
  have g2 := log_ge_of (256 : ℝ) 243 (by norm_num) (by norm_num)
  rw [eP, eM] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb4 : (1.3862940 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ 1.3862946 := by
  have h2 := lb2
  have e : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num]
    simp [Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb5 : (1.6093430 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1.6095312 := by
  have h2 := lb2
  have eP : Real.log (125 : ℝ) = 3 * Real.log 5 := by
    rw [show (125 : ℝ) = 5 ^ 3 by norm_num, Real.log_pow]; norm_num
  have eM : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2^7 by norm_num]
    simp [Real.log_pow]
  have g1 := log_ge_of (125 : ℝ) 128 (by norm_num) (by norm_num)
  have g2 := log_ge_of (128 : ℝ) 125 (by norm_num) (by norm_num)
  rw [eP, eM] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb6 : (1.7914825 : ℝ) ≤ Real.log 6 ∧ Real.log 6 ≤ 1.7920269 := by
  have h2 := lb2
  have h3 := lb3
  have e : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb7 : (1.9456659 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 1.9461510 := by
  have h2 := lb2
  have h3 := lb3
  have eP : Real.log (49 : ℝ) = 2 * Real.log 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
  have eM : Real.log (48 : ℝ) = 4 * Real.log 2 + 1 * Real.log 3 := by
    rw [show (48 : ℝ) = 2^4 * 3 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  have g1 := log_ge_of (49 : ℝ) 48 (by norm_num) (by norm_num)
  have g2 := log_ge_of (48 : ℝ) 49 (by norm_num) (by norm_num)
  rw [eP, eM] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb8 : (2.0794411 : ℝ) ≤ Real.log 8 ∧ Real.log 8 ≤ 2.0794418 := by
  have h2 := lb2
  have e : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2^3 by norm_num]
    simp [Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb9 : (2.1966710 : ℝ) ≤ Real.log 9 ∧ Real.log 9 ≤ 2.1977592 := by
  have h3 := lb3
  have e : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3^2 by norm_num]
    simp [Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb10 : (2.3024899 : ℝ) ≤ Real.log 10 ∧ Real.log 10 ≤ 2.3026786 := by
  have h2 := lb2
  have h5 := lb5
  have e : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb120 : (4.7871197 : ℝ) ≤ Real.log 120 ∧ Real.log 120 ≤ 4.7878525 := by
  have h2 := lb2
  have h3 := lb3
  have h5 := lb5
  have e : Real.log (120 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (120 : ℝ) = 2^3 * 3 * 5 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb11 : (2.3976919 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 2.3980931 := by
  have hm := lb120
  have eP : Real.log (121 : ℝ) = 2 * Real.log 11 := by
    rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (121 : ℝ) 120 (by norm_num) (by norm_num)
  have g2 := log_ge_of (120 : ℝ) 121 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb12 : (2.4846296 : ℝ) ≤ Real.log 12 ∧ Real.log 12 ≤ 2.4851741 := by
  have h2 := lb2
  have h3 := lb3
  have e : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2^2 * 3 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb168 : (5.1234426 : ℝ) ≤ Real.log 168 ∧ Real.log 168 ≤ 5.1244723 := by
  have h2 := lb2
  have h3 := lb3
  have h7 := lb7
  have e : Real.log (168 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [show (168 : ℝ) = 2^3 * 3 * 7 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb13 : (2.5646797 : ℝ) ≤ Real.log 13 ∧ Real.log 13 ≤ 2.5652125 := by
  have hm := lb168
  have eP : Real.log (169 : ℝ) = 2 * Real.log 13 := by
    rw [show (169 : ℝ) = 13 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (169 : ℝ) 168 (by norm_num) (by norm_num)
  have g2 := log_ge_of (168 : ℝ) 169 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb14 : (2.6388128 : ℝ) ≤ Real.log 14 ∧ Real.log 14 ≤ 2.6392984 := by
  have h2 := lb2
  have h7 := lb7
  have e : Real.log (14 : ℝ) = Real.log 2 + Real.log 7 := by
    rw [show (14 : ℝ) = 2 * 7 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb15 : (2.7076784 : ℝ) ≤ Real.log 15 ∧ Real.log 15 ≤ 2.7084109 := by
  have h3 := lb3
  have h5 := lb5
  have e : Real.log (15 : ℝ) = Real.log 3 + Real.log 5 := by
    rw [show (15 : ℝ) = 3 * 5 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb16 : (2.7725882 : ℝ) ≤ Real.log 16 ∧ Real.log 16 ≤ 2.7725890 := by
  have h2 := lb2
  have e : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2^4 by norm_num]
    simp [Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb288 : (5.6624065 : ℝ) ≤ Real.log 288 ∧ Real.log 288 ≤ 5.6634952 := by
  have h2 := lb2
  have h3 := lb3
  have e : Real.log (288 : ℝ) = 5 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (288 : ℝ) = 2^5 * 3^2 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb17 : (2.8329332 : ℝ) ≤ Real.log 17 ∧ Real.log 17 ≤ 2.8334839 := by
  have hm := lb288
  have eP : Real.log (289 : ℝ) = 2 * Real.log 17 := by
    rw [show (289 : ℝ) = 17 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (289 : ℝ) 288 (by norm_num) (by norm_num)
  have g2 := log_ge_of (288 : ℝ) 289 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb18 : (2.8898181 : ℝ) ≤ Real.log 18 ∧ Real.log 18 ≤ 2.8909064 := by
  have h2 := lb2
  have h3 := lb3
  have e : Real.log (18 : ℝ) = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = 2 * 3^2 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb360 : (5.8854553 : ℝ) ≤ Real.log 360 ∧ Real.log 360 ≤ 5.8867320 := by
  have h2 := lb2
  have h3 := lb3
  have h5 := lb5
  have e : Real.log (360 : ℝ) = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
    rw [show (360 : ℝ) = 2^3 * 3^2 * 5 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb19 : (2.9441125 : ℝ) ≤ Real.log 19 ∧ Real.log 19 ≤ 2.9447551 := by
  have hm := lb360
  have eP : Real.log (361 : ℝ) = 2 * Real.log 19 := by
    rw [show (361 : ℝ) = 19 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (361 : ℝ) 360 (by norm_num) (by norm_num)
  have g2 := log_ge_of (360 : ℝ) 361 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb20 : (2.9956370 : ℝ) ≤ Real.log 20 ∧ Real.log 20 ≤ 2.9958258 := by
  have h2 := lb2
  have h5 := lb5
  have e : Real.log (20 : ℝ) = 2 * Real.log 2 + Real.log 5 := by
    rw [show (20 : ℝ) = 2^2 * 5 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb21 : (3.0440013 : ℝ) ≤ Real.log 21 ∧ Real.log 21 ≤ 3.0450307 := by
  have h3 := lb3
  have h7 := lb7
  have e : Real.log (21 : ℝ) = Real.log 3 + Real.log 7 := by
    rw [show (21 : ℝ) = 3 * 7 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb22 : (3.0908388 : ℝ) ≤ Real.log 22 ∧ Real.log 22 ≤ 3.0912405 := by
  have h2 := lb2
  have h11 := lb11
  have e : Real.log (22 : ℝ) = Real.log 2 + Real.log 11 := by
    rw [show (22 : ℝ) = 2 * 11 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb528 : (6.2686157 : ℝ) ≤ Real.log 528 ∧ Real.log 528 ≤ 6.2695616 := by
  have h2 := lb2
  have h3 := lb3
  have h11 := lb11
  have e : Real.log (528 : ℝ) = 4 * Real.log 2 + Real.log 3 + Real.log 11 := by
    rw [show (528 : ℝ) = 2^4 * 3 * 11 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb23 : (3.1352528 : ℝ) ≤ Real.log 23 ∧ Real.log 23 ≤ 3.1357280 := by
  have hm := lb528
  have eP : Real.log (529 : ℝ) = 2 * Real.log 23 := by
    rw [show (529 : ℝ) = 23 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (529 : ℝ) 528 (by norm_num) (by norm_num)
  have g2 := log_ge_of (528 : ℝ) 529 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb24 : (3.1777767 : ℝ) ≤ Real.log 24 ∧ Real.log 24 ≤ 3.1783213 := by
  have h2 := lb2
  have h3 := lb3
  have e : Real.log (24 : ℝ) = 3 * Real.log 2 + Real.log 3 := by
    rw [show (24 : ℝ) = 2^3 * 3 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb25 : (3.2186858 : ℝ) ≤ Real.log 25 ∧ Real.log 25 ≤ 3.2190626 := by
  have h5 := lb5
  have e : Real.log (25 : ℝ) = 2 * Real.log 5 := by
    rw [show (25 : ℝ) = 5^2 by norm_num]
    simp [Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb26 : (3.2578266 : ℝ) ≤ Real.log 26 ∧ Real.log 26 ≤ 3.2583599 := by
  have h2 := lb2
  have h13 := lb13
  have e : Real.log (26 : ℝ) = Real.log 2 + Real.log 13 := by
    rw [show (26 : ℝ) = 2 * 13 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb27 : (3.2950066 : ℝ) ≤ Real.log 27 ∧ Real.log 27 ≤ 3.2966387 := by
  have h3 := lb3
  have e : Real.log (27 : ℝ) = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3^3 by norm_num]
    simp [Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb28 : (3.3319599 : ℝ) ≤ Real.log 28 ∧ Real.log 28 ≤ 3.3324456 := by
  have h2 := lb2
  have h7 := lb7
  have e : Real.log (28 : ℝ) = 2 * Real.log 2 + Real.log 7 := by
    rw [show (28 : ℝ) = 2^2 * 7 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb840 : (6.7327856 : ℝ) ≤ Real.log 840 ∧ Real.log 840 ≤ 6.7340035 := by
  have h2 := lb2
  have h3 := lb3
  have h5 := lb5
  have h7 := lb7
  have e : Real.log (840 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (840 : ℝ) = 2^3 * 3 * 5 * 7 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb29 : (3.3669871 : ℝ) ≤ Real.log 29 ∧ Real.log 29 ≤ 3.3675972 := by
  have hm := lb840
  have eP : Real.log (841 : ℝ) = 2 * Real.log 29 := by
    rw [show (841 : ℝ) = 29 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (841 : ℝ) 840 (by norm_num) (by norm_num)
  have g2 := log_ge_of (840 : ℝ) 841 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb30 : (3.4008255 : ℝ) ≤ Real.log 30 ∧ Real.log 30 ≤ 3.4015581 := by
  have h2 := lb2
  have h3 := lb3
  have h5 := lb5
  have e : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb960 : (6.8665610 : ℝ) ≤ Real.log 960 ∧ Real.log 960 ≤ 6.8672941 := by
  have h2 := lb2
  have h3 := lb3
  have h5 := lb5
  have e : Real.log (960 : ℝ) = 6 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (960 : ℝ) = 2^6 * 3 * 5 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb31 : (3.4338006 : ℝ) ≤ Real.log 31 ∧ Real.log 31 ≤ 3.4341681 := by
  have hm := lb960
  have eP : Real.log (961 : ℝ) = 2 * Real.log 31 := by
    rw [show (961 : ℝ) = 31 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (961 : ℝ) 960 (by norm_num) (by norm_num)
  have g2 := log_ge_of (960 : ℝ) 961 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb32 : (3.4657353 : ℝ) ≤ Real.log 32 ∧ Real.log 32 ≤ 3.4657362 := by
  have h2 := lb2
  have e : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2^5 by norm_num]
    simp [Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb33 : (3.4960273 : ℝ) ≤ Real.log 33 ∧ Real.log 33 ≤ 3.4969728 := by
  have h3 := lb3
  have h11 := lb11
  have e : Real.log (33 : ℝ) = Real.log 3 + Real.log 11 := by
    rw [show (33 : ℝ) = 3 * 11 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb34 : (3.5260801 : ℝ) ≤ Real.log 34 ∧ Real.log 34 ≤ 3.5266313 := by
  have h2 := lb2
  have h17 := lb17
  have e : Real.log (34 : ℝ) = Real.log 2 + Real.log 17 := by
    rw [show (34 : ℝ) = 2 * 17 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb35 : (3.5550087 : ℝ) ≤ Real.log 35 ∧ Real.log 35 ≤ 3.5556824 := by
  have h5 := lb5
  have h7 := lb7
  have e : Real.log (35 : ℝ) = Real.log 5 + Real.log 7 := by
    rw [show (35 : ℝ) = 5 * 7 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb36 : (3.5829652 : ℝ) ≤ Real.log 36 ∧ Real.log 36 ≤ 3.5840536 := by
  have h2 := lb2
  have h3 := lb3
  have e : Real.log (36 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (36 : ℝ) = 2^2 * 3^2 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb1368 : (7.2202248 : ℝ) ≤ Real.log 1368 ∧ Real.log 1368 ≤ 7.2219559 := by
  have h2 := lb2
  have h3 := lb3
  have h19 := lb19
  have e : Real.log (1368 : ℝ) = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 19 := by
    rw [show (1368 : ℝ) = 2^3 * 3^2 * 19 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb37 : (3.6104774 : ℝ) ≤ Real.log 37 ∧ Real.log 37 ≤ 3.6113436 := by
  have hm := lb1368
  have eP : Real.log (1369 : ℝ) = 2 * Real.log 37 := by
    rw [show (1369 : ℝ) = 37 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (1369 : ℝ) 1368 (by norm_num) (by norm_num)
  have g2 := log_ge_of (1368 : ℝ) 1369 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb38 : (3.6372594 : ℝ) ≤ Real.log 38 ∧ Real.log 38 ≤ 3.6379025 := by
  have h2 := lb2
  have h19 := lb19
  have e : Real.log (38 : ℝ) = Real.log 2 + Real.log 19 := by
    rw [show (38 : ℝ) = 2 * 19 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb39 : (3.6630151 : ℝ) ≤ Real.log 39 ∧ Real.log 39 ≤ 3.6640922 := by
  have h3 := lb3
  have h13 := lb13
  have e : Real.log (39 : ℝ) = Real.log 3 + Real.log 13 := by
    rw [show (39 : ℝ) = 3 * 13 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb40 : (3.6887841 : ℝ) ≤ Real.log 40 ∧ Real.log 40 ≤ 3.6889730 := by
  have h2 := lb2
  have h5 := lb5
  have e : Real.log (40 : ℝ) = 3 * Real.log 2 + Real.log 5 := by
    rw [show (40 : ℝ) = 2^3 * 5 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb1680 : (7.4259327 : ℝ) ≤ Real.log 1680 ∧ Real.log 1680 ≤ 7.4271507 := by
  have h2 := lb2
  have h3 := lb3
  have h5 := lb5
  have h7 := lb7
  have e : Real.log (1680 : ℝ) = 4 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (1680 : ℝ) = 2^4 * 3 * 5 * 7 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb41 : (3.7132636 : ℝ) ≤ Real.log 41 ∧ Real.log 41 ≤ 3.7138732 := by
  have hm := lb1680
  have eP : Real.log (1681 : ℝ) = 2 * Real.log 41 := by
    rw [show (1681 : ℝ) = 41 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (1681 : ℝ) 1680 (by norm_num) (by norm_num)
  have g2 := log_ge_of (1680 : ℝ) 1681 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb42 : (3.7371484 : ℝ) ≤ Real.log 42 ∧ Real.log 42 ≤ 3.7381779 := by
  have h2 := lb2
  have h3 := lb3
  have h7 := lb7
  have e : Real.log (42 : ℝ) = Real.log 2 + Real.log 3 + Real.log 7 := by
    rw [show (42 : ℝ) = 2 * 3 * 7 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb1848 : (7.5211345 : ℝ) ≤ Real.log 1848 ∧ Real.log 1848 ≤ 7.5225654 := by
  have h2 := lb2
  have h3 := lb3
  have h7 := lb7
  have h11 := lb11
  have e : Real.log (1848 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 7 + Real.log 11 := by
    rw [show (1848 : ℝ) = 2^3 * 3 * 7 * 11 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb43 : (3.7608375 : ℝ) ≤ Real.log 43 ∧ Real.log 43 ≤ 3.7615535 := by
  have hm := lb1848
  have eP : Real.log (1849 : ℝ) = 2 * Real.log 43 := by
    rw [show (1849 : ℝ) = 43 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (1849 : ℝ) 1848 (by norm_num) (by norm_num)
  have g2 := log_ge_of (1848 : ℝ) 1849 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb44 : (3.7839859 : ℝ) ≤ Real.log 44 ∧ Real.log 44 ≤ 3.7843877 := by
  have h2 := lb2
  have h11 := lb11
  have e : Real.log (44 : ℝ) = 2 * Real.log 2 + Real.log 11 := by
    rw [show (44 : ℝ) = 2^2 * 11 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb45 : (3.8060140 : ℝ) ≤ Real.log 45 ∧ Real.log 45 ≤ 3.8072904 := by
  have h3 := lb3
  have h5 := lb5
  have e : Real.log (45 : ℝ) = 2 * Real.log 3 + Real.log 5 := by
    rw [show (45 : ℝ) = 3^2 * 5 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb46 : (3.8283997 : ℝ) ≤ Real.log 46 ∧ Real.log 46 ≤ 3.8288754 := by
  have h2 := lb2
  have h23 := lb23
  have e : Real.log (46 : ℝ) = Real.log 2 + Real.log 23 := by
    rw [show (46 : ℝ) = 2 * 23 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb2208 : (7.6993237 : ℝ) ≤ Real.log 2208 ∧ Real.log 2208 ≤ 7.7003437 := by
  have h2 := lb2
  have h3 := lb3
  have h23 := lb23
  have e : Real.log (2208 : ℝ) = 5 * Real.log 2 + Real.log 3 + Real.log 23 := by
    rw [show (2208 : ℝ) = 2^5 * 3 * 23 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb47 : (3.8498880 : ℝ) ≤ Real.log 47 ∧ Real.log 47 ≤ 3.8503985 := by
  have hm := lb2208
  have eP : Real.log (2209 : ℝ) = 2 * Real.log 47 := by
    rw [show (2209 : ℝ) = 47 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (2209 : ℝ) 2208 (by norm_num) (by norm_num)
  have g2 := log_ge_of (2208 : ℝ) 2209 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb48 : (3.8709238 : ℝ) ≤ Real.log 48 ∧ Real.log 48 ≤ 3.8714685 := by
  have h2 := lb2
  have h3 := lb3
  have e : Real.log (48 : ℝ) = 4 * Real.log 2 + Real.log 3 := by
    rw [show (48 : ℝ) = 2^4 * 3 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb51 : (3.9312686 : ℝ) ≤ Real.log 51 ∧ Real.log 51 ≤ 3.9323636 := by
  have h3 := lb3
  have h17 := lb17
  have e : Real.log (51 : ℝ) = Real.log 3 + Real.log 17 := by
    rw [show (51 : ℝ) = 3 * 17 by norm_num]
    simp [Real.log_mul]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb2808 : (7.9391276 : ℝ) ≤ Real.log 2808 ∧ Real.log 2808 ≤ 7.9412928 := by
  have h2 := lb2
  have h3 := lb3
  have h13 := lb13
  have e : Real.log (2808 : ℝ) = 3 * Real.log 2 + 3 * Real.log 3 + Real.log 13 := by
    rw [show (2808 : ℝ) = 2^3 * 3^3 * 13 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb53 : (3.9697416 : ℝ) ≤ Real.log 53 ∧ Real.log 53 ≤ 3.9708247 := by
  have hm := lb2808
  have eP : Real.log (2809 : ℝ) = 2 * Real.log 53 := by
    rw [show (2809 : ℝ) = 53 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (2809 : ℝ) 2808 (by norm_num) (by norm_num)
  have g2 := log_ge_of (2808 : ℝ) 2809 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb3480 : (8.1541068 : ℝ) ≤ Real.log 3480 ∧ Real.log 3480 ≤ 8.1554497 := by
  have h2 := lb2
  have h3 := lb3
  have h5 := lb5
  have h29 := lb29
  have e : Real.log (3480 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 29 := by
    rw [show (3480 : ℝ) = 2^3 * 3 * 5 * 29 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb59 : (4.0771968 : ℝ) ≤ Real.log 59 ∧ Real.log 59 ≤ 4.0778687 := by
  have hm := lb3480
  have eP : Real.log (3481 : ℝ) = 2 * Real.log 59 := by
    rw [show (3481 : ℝ) = 59 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (3481 : ℝ) 3480 (by norm_num) (by norm_num)
  have g2 := log_ge_of (3480 : ℝ) 3481 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb3720 : (8.2209203 : ℝ) ≤ Real.log 3720 ∧ Real.log 3720 ≤ 8.2220206 := by
  have h2 := lb2
  have h3 := lb3
  have h5 := lb5
  have h31 := lb31
  have e : Real.log (3720 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 31 := by
    rw [show (3720 : ℝ) = 2^3 * 3 * 5 * 31 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb61 : (4.1105943 : ℝ) ≤ Real.log 61 ∧ Real.log 61 ≤ 4.1111449 := by
  have hm := lb3720
  have eP : Real.log (3721 : ℝ) = 2 * Real.log 61 := by
    rw [show (3721 : ℝ) = 61 ^ 2 by norm_num, Real.log_pow]; norm_num
  have g1 := log_ge_of (3721 : ℝ) 3720 (by norm_num) (by norm_num)
  have g2 := log_ge_of (3720 : ℝ) 3721 (by norm_num) (by norm_num)
  rw [eP] at g1 g2
  constructor <;> norm_num at * <;> linarith


theorem lb92 : (4.5215468 : ℝ) ≤ Real.log 92 ∧ Real.log 92 ≤ 4.5220226 := by
  have h2 := lb2
  have h23 := lb23
  have e : Real.log (92 : ℝ) = 2 * Real.log 2 + Real.log 23 := by
    rw [show (92 : ℝ) = 2^2 * 23 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb108 : (4.6813008 : ℝ) ≤ Real.log 108 ∧ Real.log 108 ≤ 4.6829331 := by
  have h2 := lb2
  have h3 := lb3
  have e : Real.log (108 : ℝ) = 2 * Real.log 2 + 3 * Real.log 3 := by
    rw [show (108 : ℝ) = 2^2 * 3^3 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb112 : (4.7182541 : ℝ) ≤ Real.log 112 ∧ Real.log 112 ≤ 4.7187400 := by
  have h2 := lb2
  have h7 := lb7
  have e : Real.log (112 : ℝ) = 4 * Real.log 2 + Real.log 7 := by
    rw [show (112 : ℝ) = 2^4 * 7 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb128 : (4.8520295 : ℝ) ≤ Real.log 128 ∧ Real.log 128 ≤ 4.8520306 := by
  have h2 := lb2
  have e : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2^7 by norm_num]
    simp [Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb162 : (5.0864893 : ℝ) ≤ Real.log 162 ∧ Real.log 162 ≤ 5.0886654 := by
  have h2 := lb2
  have h3 := lb3
  have e : Real.log (162 : ℝ) = Real.log 2 + 4 * Real.log 3 := by
    rw [show (162 : ℝ) = 2 * 3^4 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb245 : (5.5006746 : ℝ) ≤ Real.log 245 ∧ Real.log 245 ≤ 5.5018334 := by
  have h5 := lb5
  have h7 := lb7
  have e : Real.log (245 : ℝ) = Real.log 5 + 2 * Real.log 7 := by
    rw [show (245 : ℝ) = 5 * 7^2 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb294 : (5.6828143 : ℝ) ≤ Real.log 294 ∧ Real.log 294 ≤ 5.6843289 := by
  have h2 := lb2
  have h3 := lb3
  have h7 := lb7
  have e : Real.log (294 : ℝ) = Real.log 2 + Real.log 3 + 2 * Real.log 7 := by
    rw [show (294 : ℝ) = 2 * 3 * 7^2 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith


theorem lb324 : (5.7796364 : ℝ) ≤ Real.log 324 ∧ Real.log 324 ≤ 5.7818126 := by
  have h2 := lb2
  have h3 := lb3
  have e : Real.log (324 : ℝ) = 2 * Real.log 2 + 4 * Real.log 3 := by
    rw [show (324 : ℝ) = 2^2 * 3^4 by norm_num]
    simp [Real.log_mul, Real.log_pow]
  rw [e]
  constructor <;> norm_num at * <;> linarith








/-! Certified bounds on `log 2`, `log 3`. -/


theorem log2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9

theorem log2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9


theorem log3_lo : (1.0983 : ℝ) ≤ Real.log 3 := by
  have h := log_ge_of 243 256 (by norm_num) (by norm_num)
  have e1 : Real.log (243 : ℝ) = 5 * Real.log 3 := by
    rw [show (243 : ℝ) = 3 ^ 5 by norm_num, Real.log_pow]; norm_num
  have e2 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
  rw [e1, e2] at h
  have := log2_lo
  norm_num at h ⊢; linarith


theorem log3_hi : Real.log 3 ≤ (1.0989 : ℝ) := by
  have h := log_ge_of 256 243 (by norm_num) (by norm_num)
  have e1 : Real.log (243 : ℝ) = 5 * Real.log 3 := by
    rw [show (243 : ℝ) = 3 ^ 5 by norm_num, Real.log_pow]; norm_num
  have e2 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
  rw [e1, e2] at h
  have := log2_hi
  norm_num at h ⊢; linarith


theorem starR1_two_of (S r : ℕ) (hS : 4 ≤ S) (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hmain : ((S : ℝ) - 1) ^ 2 * Real.log 2 * r * Real.log 3
      ≤ 2 * S * Real.log S * ((2 * S - r - 1) * Real.log 2 - (S - r) * Real.log 3)) :
    StarR1 2 S r := by
  have hc := log2_lo
  have hA := log3_lo
  have hA' := log3_hi
  have hc' := log2_hi
  have hS' : (4 : ℝ) ≤ S := by exact_mod_cast hS
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr2' : (r : ℝ) ≤ 2 := by exact_mod_cast hr2
  unfold StarR1
  have e3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [e3]
  simp only [Nat.cast_ofNat, sub_self, mul_zero, zero_mul, add_zero]
  constructor
  · nlinarith
  · have hS1 : (0 : ℝ) < (S : ℝ) - 1 := by linarith
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hS1]
    have hl2 : 0 < Real.log 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hmain hl2.le]


theorem starR1_two_4_2 : StarR1 2 4 2 := by
  apply starR1_two_of 4 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (1.386293:ℝ) ≤ Real.log (4:ℝ) := by
    have eM : Real.log (4:ℝ) = 2*Real.log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (1.267935:ℝ) ≤ (2 * 4 - 2 - 1) * Real.log 2 - (4 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (1.386293:ℝ) * 1.267935 ≤ Real.log 4 * ((2 * 4 - 2 - 1) * Real.log 2 - (4 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_5_1 : StarR1 2 5 1 := by
  apply starR1_two_of 5 1 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (1.591446:ℝ) ≤ Real.log (5:ℝ) := by
    have hg := log_ge_of 5 6 (by norm_num) (by norm_num)
    have eM : Real.log (6:ℝ) = Real.log 2 + Real.log 3 := by rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (1.149576:ℝ) ≤ (2 * 5 - 1 - 1) * Real.log 2 - (5 - 1) * Real.log 3 := by
    norm_num; linarith
  have h2 : (1.591446:ℝ) * 1.149576 ≤ Real.log 5 * ((2 * 5 - 1 - 1) * Real.log 2 - (5 - 1) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_5_2 : StarR1 2 5 2 := by
  apply starR1_two_of 5 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (1.591446:ℝ) ≤ Real.log (5:ℝ) := by
    have hg := log_ge_of 5 6 (by norm_num) (by norm_num)
    have eM : Real.log (6:ℝ) = Real.log 2 + Real.log 3 := by rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (1.555329:ℝ) ≤ (2 * 5 - 2 - 1) * Real.log 2 - (5 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (1.591446:ℝ) * 1.555329 ≤ Real.log 5 * ((2 * 5 - 2 - 1) * Real.log 2 - (5 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_6_1 : StarR1 2 6 1 := by
  apply starR1_two_of 6 1 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (1.791446:ℝ) ≤ Real.log (6:ℝ) := by
    have eM : Real.log (6:ℝ) = Real.log 2 + Real.log 3 := by rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (1.436971:ℝ) ≤ (2 * 6 - 1 - 1) * Real.log 2 - (6 - 1) * Real.log 3 := by
    norm_num; linarith
  have h2 : (1.791446:ℝ) * 1.436971 ≤ Real.log 6 * ((2 * 6 - 1 - 1) * Real.log 2 - (6 - 1) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_6_2 : StarR1 2 6 2 := by
  apply starR1_two_of 6 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (1.791446:ℝ) ≤ Real.log (6:ℝ) := by
    have eM : Real.log (6:ℝ) = Real.log 2 + Real.log 3 := by rw [show (6:ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (1.842724:ℝ) ≤ (2 * 6 - 2 - 1) * Real.log 2 - (6 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (1.791446:ℝ) * 1.842724 ≤ Real.log 6 * ((2 * 6 - 2 - 1) * Real.log 2 - (6 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_7_1 : StarR1 2 7 1 := by
  apply starR1_two_of 7 1 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (1.936583:ℝ) ≤ Real.log (7:ℝ) := by
    have hg := log_ge_of 7 8 (by norm_num) (by norm_num)
    have eM : Real.log (8:ℝ) = 3*Real.log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (1.724365:ℝ) ≤ (2 * 7 - 1 - 1) * Real.log 2 - (7 - 1) * Real.log 3 := by
    norm_num; linarith
  have h2 : (1.936583:ℝ) * 1.724365 ≤ Real.log 7 * ((2 * 7 - 1 - 1) * Real.log 2 - (7 - 1) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_7_2 : StarR1 2 7 2 := by
  apply starR1_two_of 7 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (1.936583:ℝ) ≤ Real.log (7:ℝ) := by
    have hg := log_ge_of 7 8 (by norm_num) (by norm_num)
    have eM : Real.log (8:ℝ) = 3*Real.log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (2.130118:ℝ) ≤ (2 * 7 - 2 - 1) * Real.log 2 - (7 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (1.936583:ℝ) * 2.130118 ≤ Real.log 7 * ((2 * 7 - 2 - 1) * Real.log 2 - (7 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_8_1 : StarR1 2 8 1 := by
  apply starR1_two_of 8 1 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.079441:ℝ) ≤ Real.log (8:ℝ) := by
    have eM : Real.log (8:ℝ) = 3*Real.log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
    linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (2.011760:ℝ) ≤ (2 * 8 - 1 - 1) * Real.log 2 - (8 - 1) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.079441:ℝ) * 2.011760 ≤ Real.log 8 * ((2 * 8 - 1 - 1) * Real.log 2 - (8 - 1) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_8_2 : StarR1 2 8 2 := by
  apply starR1_two_of 8 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.079441:ℝ) ≤ Real.log (8:ℝ) := by
    have eM : Real.log (8:ℝ) = 3*Real.log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
    linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (2.417512:ℝ) ≤ (2 * 8 - 2 - 1) * Real.log 2 - (8 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.079441:ℝ) * 2.417512 ≤ Real.log 8 * ((2 * 8 - 2 - 1) * Real.log 2 - (8 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_9_1 : StarR1 2 9 1 := by
  apply starR1_two_of 9 1 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.196599:ℝ) ≤ Real.log (9:ℝ) := by
    have eM : Real.log (9:ℝ) = 2*Real.log 3 := by rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]; norm_num
    linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (2.299154:ℝ) ≤ (2 * 9 - 1 - 1) * Real.log 2 - (9 - 1) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.196599:ℝ) * 2.299154 ≤ Real.log 9 * ((2 * 9 - 1 - 1) * Real.log 2 - (9 - 1) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_9_2 : StarR1 2 9 2 := by
  apply starR1_two_of 9 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.196599:ℝ) ≤ Real.log (9:ℝ) := by
    have eM : Real.log (9:ℝ) = 2*Real.log 3 := by rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow]; norm_num
    linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (2.704907:ℝ) ≤ (2 * 9 - 2 - 1) * Real.log 2 - (9 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.196599:ℝ) * 2.704907 ≤ Real.log 9 * ((2 * 9 - 2 - 1) * Real.log 2 - (9 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_10_1 : StarR1 2 10 1 := by
  apply starR1_two_of 10 1 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.284593:ℝ) ≤ Real.log (10:ℝ) := by
    have hg := log_ge_of 10 12 (by norm_num) (by norm_num)
    have eM : Real.log (12:ℝ) = 2*Real.log 2 + Real.log 3 := by rw [show (12:ℝ) = 2^2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (2.586548:ℝ) ≤ (2 * 10 - 1 - 1) * Real.log 2 - (10 - 1) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.284593:ℝ) * 2.586548 ≤ Real.log 10 * ((2 * 10 - 1 - 1) * Real.log 2 - (10 - 1) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_10_2 : StarR1 2 10 2 := by
  apply starR1_two_of 10 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.284593:ℝ) ≤ Real.log (10:ℝ) := by
    have hg := log_ge_of 10 12 (by norm_num) (by norm_num)
    have eM : Real.log (12:ℝ) = 2*Real.log 2 + Real.log 3 := by rw [show (12:ℝ) = 2^2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (2.992301:ℝ) ≤ (2 * 10 - 2 - 1) * Real.log 2 - (10 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.284593:ℝ) * 2.992301 ≤ Real.log 10 * ((2 * 10 - 2 - 1) * Real.log 2 - (10 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_11_1 : StarR1 2 11 1 := by
  apply starR1_two_of 11 1 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.393684:ℝ) ≤ Real.log (11:ℝ) := by
    have hg := log_ge_of 11 12 (by norm_num) (by norm_num)
    have eM : Real.log (12:ℝ) = 2*Real.log 2 + Real.log 3 := by rw [show (12:ℝ) = 2^2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (2.873943:ℝ) ≤ (2 * 11 - 1 - 1) * Real.log 2 - (11 - 1) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.393684:ℝ) * 2.873943 ≤ Real.log 11 * ((2 * 11 - 1 - 1) * Real.log 2 - (11 - 1) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_11_2 : StarR1 2 11 2 := by
  apply starR1_two_of 11 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.393684:ℝ) ≤ Real.log (11:ℝ) := by
    have hg := log_ge_of 11 12 (by norm_num) (by norm_num)
    have eM : Real.log (12:ℝ) = 2*Real.log 2 + Real.log 3 := by rw [show (12:ℝ) = 2^2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (3.279695:ℝ) ≤ (2 * 11 - 2 - 1) * Real.log 2 - (11 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.393684:ℝ) * 3.279695 ≤ Real.log 11 * ((2 * 11 - 2 - 1) * Real.log 2 - (11 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_12_1 : StarR1 2 12 1 := by
  apply starR1_two_of 12 1 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.484593:ℝ) ≤ Real.log (12:ℝ) := by
    have eM : Real.log (12:ℝ) = 2*Real.log 2 + Real.log 3 := by rw [show (12:ℝ) = 2^2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (3.161337:ℝ) ≤ (2 * 12 - 1 - 1) * Real.log 2 - (12 - 1) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.484593:ℝ) * 3.161337 ≤ Real.log 12 * ((2 * 12 - 1 - 1) * Real.log 2 - (12 - 1) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_12_2 : StarR1 2 12 2 := by
  apply starR1_two_of 12 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.484593:ℝ) ≤ Real.log (12:ℝ) := by
    have eM : Real.log (12:ℝ) = 2*Real.log 2 + Real.log 3 := by rw [show (12:ℝ) = 2^2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
    linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (3.567090:ℝ) ≤ (2 * 12 - 2 - 1) * Real.log 2 - (12 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.484593:ℝ) * 3.567090 ≤ Real.log 12 * ((2 * 12 - 2 - 1) * Real.log 2 - (12 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_13_1 : StarR1 2 13 1 := by
  apply starR1_two_of 13 1 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.541818:ℝ) ≤ Real.log (13:ℝ) := by
    have hg := log_ge_of 13 16 (by norm_num) (by norm_num)
    have eM : Real.log (16:ℝ) = 4*Real.log 2 := by rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (3.448731:ℝ) ≤ (2 * 13 - 1 - 1) * Real.log 2 - (13 - 1) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.541818:ℝ) * 3.448731 ≤ Real.log 13 * ((2 * 13 - 1 - 1) * Real.log 2 - (13 - 1) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_13_2 : StarR1 2 13 2 := by
  apply starR1_two_of 13 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.541818:ℝ) ≤ Real.log (13:ℝ) := by
    have hg := log_ge_of 13 16 (by norm_num) (by norm_num)
    have eM : Real.log (16:ℝ) = 4*Real.log 2 := by rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (3.854484:ℝ) ≤ (2 * 13 - 2 - 1) * Real.log 2 - (13 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.541818:ℝ) * 3.854484 ≤ Real.log 13 * ((2 * 13 - 2 - 1) * Real.log 2 - (13 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_14_1 : StarR1 2 14 1 := by
  apply starR1_two_of 14 1 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.629731:ℝ) ≤ Real.log (14:ℝ) := by
    have hg := log_ge_of 14 16 (by norm_num) (by norm_num)
    have eM : Real.log (16:ℝ) = 4*Real.log 2 := by rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (3.736126:ℝ) ≤ (2 * 14 - 1 - 1) * Real.log 2 - (14 - 1) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.629731:ℝ) * 3.736126 ≤ Real.log 14 * ((2 * 14 - 1 - 1) * Real.log 2 - (14 - 1) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]


theorem starR1_two_14_2 : StarR1 2 14 2 := by
  apply starR1_two_of 14 2 (by norm_num) (by norm_num) (by norm_num)
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hx : (2.629731:ℝ) ≤ Real.log (14:ℝ) := by
    have hg := log_ge_of 14 16 (by norm_num) (by norm_num)
    have eM : Real.log (16:ℝ) = 4*Real.log 2 := by rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  push_cast
  have h1 : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hK : (4.141879:ℝ) ≤ (2 * 14 - 2 - 1) * Real.log 2 - (14 - 2) * Real.log 3 := by
    norm_num; linarith
  have h2 : (2.629731:ℝ) * 4.141879 ≤ Real.log 14 * ((2 * 14 - 2 - 1) * Real.log 2 - (14 - 2) * Real.log 3) :=
    mul_le_mul hx hK (by norm_num) (by linarith)
  nlinarith [h1, h2]



theorem starR1_two_tail (S r : ℕ) (hS : 15 ≤ S) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) : StarR1 2 S r := by
  apply starR1_two_of S r (by omega) hr1 hr2
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have hS' : (15 : ℝ) ≤ S := by exact_mod_cast hS
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr2' : (r : ℝ) ≤ 2 := by exact_mod_cast hr2
  have h15 : (2.7059 : ℝ) ≤ Real.log 15 := by
    have hg := log_ge_of 15 16 (by norm_num) (by norm_num)
    have eM : Real.log (16:ℝ) = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
    rw [eM] at hg; norm_num at hg ⊢; linarith
  have hx : (2.7059 : ℝ) ≤ Real.log S := le_trans h15 (Real.log_le_log (by norm_num) hS')
  set K := (2 * (S : ℝ) - r - 1) * Real.log 2 - ((S : ℝ) - r) * Real.log 3 with hKdef
  have hKe : K = ((S : ℝ) - 1) * (2 * Real.log 2 - Real.log 3) + ((r : ℝ) - 1) * (Real.log 3 - Real.log 2) := by
    rw [hKdef]; ring
  have hK : 0.28739 * ((S : ℝ) - 1) ≤ K := by
    rw [hKe]
    have h1 : 0.28739 * ((S : ℝ) - 1) ≤ ((S : ℝ) - 1) * (2 * Real.log 2 - Real.log 3) := by
      nlinarith
    have h2 : 0 ≤ ((r : ℝ) - 1) * (Real.log 3 - Real.log 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hxK : 2.7059 * (0.28739 * ((S : ℝ) - 1)) ≤ Real.log S * K :=
    mul_le_mul hx hK (by nlinarith) (by linarith)
  have hcA : Real.log 2 * Real.log 3 ≤ 0.6931471808 * 1.0989 :=
    mul_le_mul hc'.le hA' (by linarith) (by norm_num)
  have hL : ((S : ℝ) - 1) ^ 2 * (r * (Real.log 2 * Real.log 3))
      ≤ ((S : ℝ) - 1) ^ 2 * (2 * (0.6931471808 * 1.0989)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul hr2' hcA (by nlinarith) (by norm_num)
  have e1 : ((S : ℝ) - 1) ^ 2 * Real.log 2 * r * Real.log 3
      = ((S : ℝ) - 1) ^ 2 * (r * (Real.log 2 * Real.log 3)) := by ring
  have e2 : 2 * (S : ℝ) * Real.log S * K = 2 * (S : ℝ) * (Real.log S * K) := by ring
  rw [e1, e2]
  have h3 : 2 * (S : ℝ) * (2.7059 * (0.28739 * ((S : ℝ) - 1))) ≤ 2 * (S : ℝ) * (Real.log S * K) :=
    mul_le_mul_of_nonneg_left hxK (by positivity)
  nlinarith [hL, h3]


theorem starR1_two (S r : ℕ) (hS : 4 ≤ S) (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (h6 : 6 ≤ S + r) :
    StarR1 2 S r := by
  by_cases hS15 : 15 ≤ S
  · exact starR1_two_tail S r hS15 hr1 hr2
  · have hr : r = 1 ∨ r = 2 := by omega
    interval_cases S <;> rcases hr with rfl | rfl
    all_goals
      first
        | exact starR1_two_4_2
        | exact starR1_two_5_1
        | exact starR1_two_5_2
        | exact starR1_two_6_1
        | exact starR1_two_6_2
        | exact starR1_two_7_1
        | exact starR1_two_7_2
        | exact starR1_two_8_1
        | exact starR1_two_8_2
        | exact starR1_two_9_1
        | exact starR1_two_9_2
        | exact starR1_two_10_1
        | exact starR1_two_10_2
        | exact starR1_two_11_1
        | exact starR1_two_11_2
        | exact starR1_two_12_1
        | exact starR1_two_12_2
        | exact starR1_two_13_1
        | exact starR1_two_13_2
        | exact starR1_two_14_1
        | exact starR1_two_14_2
        | omega


theorem starR0_two (t S : ℕ) (ht : 2 ≤ t) (hS : 3 * t ≤ S) : StarR0 2 t S := by
  have hc := log2_lo
  have hc' := log2_hi
  have hA := log3_lo
  have hA' := log3_hi
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hS' : 3 * (t : ℝ) ≤ S := by exact_mod_cast hS
  unfold StarR0
  have e3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [e3]
  simp only [Nat.cast_ofNat, sub_self, mul_zero, zero_sub]
  have hcoef : 0 ≤ ((S : ℝ) - t) * Real.log 2 - (S : ℝ) * (Real.log 3 - Real.log 2) := by nlinarith
  refine ⟨hcoef, ?_⟩
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog1 : 0 ≤ Real.log ((S : ℝ) / t) := Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
  have hlog2 : 0 ≤ Real.log (((S : ℝ) - t) / t) := Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
  have hP : 0 ≤ (t : ℝ) * Real.log ((S : ℝ) / t) + t := by positivity
  have hQ : 0 ≤ Real.log 2 * (((S : ℝ) - t) * Real.log 2 - (S : ℝ) * (Real.log 3 - Real.log 2)) :=
    mul_nonneg (by linarith) hcoef
  have h1 : ((t : ℝ) * Real.log ((S : ℝ) / t) + t)
      * -(Real.log 2 * (((S : ℝ) - t) * Real.log 2 - (S : ℝ) * (Real.log 3 - Real.log 2))) ≤ 0 := by
    nlinarith [mul_nonneg hP hQ]
  have h2 : 0 ≤ ((2 : ℝ) - 1) * t * Real.log (((S : ℝ) - t) / t)
      * (Real.log 2 * (((S : ℝ) - t) * Real.log 2 - (S : ℝ) * (Real.log 3 - Real.log 2))) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht0.le) hlog2) hQ
  linarith







/-- `log((n+1)/n) ≤ 1/n`. -/
theorem log_succ_sub_le (n : ℝ) (hn : 0 < n) : Real.log (n + 1) - Real.log n ≤ 1 / n := by
  rw [← Real.log_div (by positivity) hn.ne']
  have h := Real.log_le_sub_one_of_pos (show 0 < (n + 1) / n by positivity)
  have e : (n + 1) / n - 1 = 1 / n := by field_simp; ring
  linarith


/-- The `n`-only condition `C0(n)` used for `StarR0`. -/
def C0 (n : ℕ) : Prop :=
  let A := Real.log ((n : ℝ) + 1)
  let B := Real.log n
  let c := Real.log 2
  let q := ((n : ℝ) * (2 * B - A) - (A - B)) / ((n : ℝ) + 1)
  (A * (B - c) - c * q) * (B + 1 + 1 / (n : ℝ)) ≤ B * ((n : ℝ) - 1) * (c * q)


theorem starR0_of_C0 (n t S : ℕ) (hn : 3 ≤ n) (ht : 2 ≤ t) (hS : (n + 1) * t ≤ S) (hC : C0 n) :
    StarR0 n t S := by
  unfold C0 at hC
  simp only at hC
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ht' : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hS' : ((n : ℝ) + 1) * t ≤ S := by exact_mod_cast hS
  have ht0 : (0 : ℝ) < t := by linarith
  set A := Real.log ((n : ℝ) + 1) with hAdef
  set B := Real.log (n : ℝ) with hBdef
  set c := Real.log 2 with hcdef
  have hAB : A - B ≤ 1 / (n : ℝ) := log_succ_sub_le n (by linarith)
  have hAB0 : 0 ≤ A - B := by
    rw [hAdef, hBdef, sub_nonneg]; exact Real.log_le_log (by linarith) (by linarith)
  have hB3 : Real.log 3 ≤ B := Real.log_le_log (by norm_num) hn'
  have hl3 : (1.0983 : ℝ) ≤ Real.log 3 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 256 / 243 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at h
    have e1 : Real.log (243 : ℝ) = 5 * Real.log 3 := by
      rw [show (243 : ℝ) = 3 ^ 5 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
    rw [e1, e2] at h
    have := Real.log_two_gt_d9
    norm_num at h ⊢; linarith
  have hinv : 1 / (n : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  set q := ((n : ℝ) * (2 * B - A) - (A - B)) / ((n : ℝ) + 1) with hqdef
  have hq0 : 0 ≤ q := by
    rw [hqdef]; apply div_nonneg _ (by linarith)
    have e : (n : ℝ) * (2 * B - A) = (n : ℝ) * B - (n : ℝ) * (A - B) := by ring
    have h2 : (n : ℝ) * (A - B) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hAB (by linarith : (0:ℝ) ≤ n)
      rwa [mul_one_div_cancel (by linarith)] at this
    have hnB : 3 * 1.0983 ≤ (n : ℝ) * B := mul_le_mul hn' (by linarith) (by norm_num) (by linarith)
    rw [e]; linarith
  set coef := ((S : ℝ) - t) * B - (S : ℝ) * (A - B) with hcoefdef
  have hF1 : (S : ℝ) * q ≤ coef := by
    have key : ((n : ℝ) + 1) * coef - (S : ℝ) * ((n : ℝ) * (2 * B - A) - (A - B))
        = B * ((S : ℝ) - t - (n : ℝ) * t) := by rw [hcoefdef]; ring
    have hB0 : 0 ≤ B := by linarith
    have : 0 ≤ B * ((S : ℝ) - t - (n : ℝ) * t) := mul_nonneg hB0 (by nlinarith)
    have hq' : (S : ℝ) * q * ((n : ℝ) + 1) = (S : ℝ) * ((n : ℝ) * (2 * B - A) - (A - B)) := by
      rw [hqdef]; field_simp
    have e : ((n : ℝ) + 1) * (coef - (S : ℝ) * q) = B * ((S : ℝ) - t - (n : ℝ) * t) := by
      linear_combination key - hq'
    by_contra hneg; push Not at hneg
    have : ((n : ℝ) + 1) * (coef - (S : ℝ) * q) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith
  have hS0 : (0 : ℝ) < S := by nlinarith
  have hcoef0 : 0 ≤ coef := le_trans (mul_nonneg hS0.le hq0) hF1
  refine ⟨hcoef0, ?_⟩
  -- logs
  have hR : (n : ℝ) * t ≤ (S : ℝ) - t := by nlinarith
  have hR0 : (0 : ℝ) < (S : ℝ) - t := by nlinarith
  set L2 := Real.log (((S : ℝ) - t) / t) with hL2
  have hL2B : B ≤ L2 := by
    rw [hBdef, hL2]; apply Real.log_le_log (by linarith)
    rw [le_div_iff₀ ht0]; linarith
  have hL1 : Real.log ((S : ℝ) / t) ≤ L2 + 1 / (n : ℝ) := by
    have e : Real.log ((S : ℝ) / t) = Real.log ((S : ℝ) / ((S : ℝ) - t)) + L2 := by
      rw [hL2, ← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have h := Real.log_le_sub_one_of_pos (show 0 < (S : ℝ) / ((S : ℝ) - t) by positivity)
    have h2 : (S : ℝ) / ((S : ℝ) - t) - 1 ≤ 1 / (n : ℝ) := by
      rw [div_sub_one hR0.ne', div_le_div_iff₀ hR0 (by linarith)]; nlinarith
    linarith
  have hL10 : 0 ≤ Real.log ((S : ℝ) / t) := Real.log_nonneg (by rw [le_div_iff₀ ht0]; nlinarith)
  set X := A * (B - c) - c * q with hXdef
  set Y := c * q with hYdef
  have hY0 : 0 ≤ Y := mul_nonneg hc.le hq0
  set D := (S : ℝ) * A * (B - c) - c * coef with hDdef
  have hDX : D ≤ (S : ℝ) * X := by
    have := mul_le_mul_of_nonneg_left hF1 hc.le
    rw [hDdef, hXdef]; linear_combination this
  have hP0 : 0 ≤ (t : ℝ) * Real.log ((S : ℝ) / t) + t := by positivity
  have hRHS0 : 0 ≤ ((n : ℝ) - 1) * t * L2 * (c * coef) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) ht0.le) (by linarith)) (mul_nonneg hc.le hcoef0)
  show ((t : ℝ) * Real.log ((S : ℝ) / t) + t) * D ≤ ((n : ℝ) - 1) * t * L2 * (c * coef)
  rcases le_or_gt D 0 with hD | hD
  · have := mul_nonpos_of_nonneg_of_nonpos hP0 hD
    linarith
  · have hX : 0 < X := by
      by_contra h; push Not at h
      have := mul_nonpos_of_nonneg_of_nonpos hS0.le h
      linarith
    -- (n-1) Y ≥ X
    have hB0 : 0 < B := by linarith
    have hnY : X ≤ ((n : ℝ) - 1) * Y := by
      have h1 : X * B ≤ X * (B + 1 + 1 / (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hX.le; have : 0 < 1 / (n : ℝ) := by positivity
        linarith
      have h3 : B * X ≤ B * (((n : ℝ) - 1) * Y) := by linear_combination h1 + hC
      exact le_of_mul_le_mul_left h3 hB0
    have hstep1 : ((t : ℝ) * Real.log ((S : ℝ) / t) + t) * D
        ≤ ((t : ℝ) * Real.log ((S : ℝ) / t) + t) * ((S : ℝ) * X) := mul_le_mul_of_nonneg_left hDX hP0
    have hstep2 : ((n : ℝ) - 1) * t * L2 * ((S : ℝ) * Y) ≤ ((n : ℝ) - 1) * t * L2 * (c * coef) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (by linarith) ht0.le) (by linarith))
      rw [hYdef]; linear_combination mul_le_mul_of_nonneg_left hF1 hc.le
    -- core: (L1 + 1) X ≤ (n-1) L2 Y
    have hcore : (Real.log ((S : ℝ) / t) + 1) * X ≤ ((n : ℝ) - 1) * L2 * Y := by
      have h1 : (Real.log ((S : ℝ) / t) + 1) * X ≤ (L2 + 1 + 1 / (n : ℝ)) * X :=
        mul_le_mul_of_nonneg_right (by linarith) hX.le
      have h2 : B * (((n : ℝ) - 1) * Y - X) ≤ L2 * (((n : ℝ) - 1) * Y - X) :=
        mul_le_mul_of_nonneg_right hL2B (by linarith)
      linear_combination h1 + hC + h2
    have hfin : ((t : ℝ) * Real.log ((S : ℝ) / t) + t) * ((S : ℝ) * X)
        ≤ ((n : ℝ) - 1) * t * L2 * ((S : ℝ) * Y) := by
      have := mul_le_mul_of_nonneg_left hcore (mul_nonneg ht0.le hS0.le)
      linear_combination this
    linarith



theorem C0_of_bounds (n : ℕ) (al au bl bu cl cu : ℝ) (hn : (3 : ℝ) ≤ n)
    (ha : al ≤ Real.log ((n : ℝ) + 1) ∧ Real.log ((n : ℝ) + 1) ≤ au)
    (hb : bl ≤ Real.log n ∧ Real.log n ≤ bu)
    (hc : cl ≤ Real.log 2 ∧ Real.log 2 ≤ cu)
    (h1 : cu ≤ bl) (hcl : 0 ≤ cl) (hal : 0 ≤ al)
    (h2 : 0 < (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * bl - au)
    (h3 : au * (bu - cl) * (bu + 1 + 1 / (n : ℝ))
      ≤ cl * ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * bl - au) * (bl * n + 1 + 1 / (n : ℝ))) :
    C0 n := by
  unfold C0
  simp only
  set a := Real.log ((n : ℝ) + 1)
  set b := Real.log (n : ℝ)
  set c := Real.log 2
  have hn0 : (0 : ℝ) < n := by linarith
  have hq : ((n : ℝ) * (2 * b - a) - (a - b)) / ((n : ℝ) + 1)
      = (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * b - a := by field_simp; ring
  rw [hq]
  set q := (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * b - a with hqdef
  have hk : 0 ≤ (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) := by positivity
  have hql : (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * bl - au ≤ q := by
    rw [hqdef]; nlinarith [mul_le_mul_of_nonneg_left hb.1 hk]
  have hinv : 0 ≤ 1 / (n : ℝ) := by positivity
  have hL : a * (b - c) * (b + 1 + 1 / (n : ℝ)) ≤ au * (bu - cl) * (bu + 1 + 1 / (n : ℝ)) := by
    apply mul_le_mul (mul_le_mul ha.2 (by linarith) (by linarith) (by linarith)) (by linarith)
      (by linarith) (mul_nonneg (by linarith) (by linarith))
  have hR : cl * ((2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * bl - au) * (bl * n + 1 + 1 / (n : ℝ))
      ≤ c * q * (b * n + 1 + 1 / (n : ℝ)) := by
    have hbn : 0 ≤ bl * n := mul_nonneg (by linarith) hn0.le
    apply mul_le_mul (mul_le_mul hc.1 hql h2.le (by linarith)) _ (by linarith)
      (mul_nonneg (by linarith) (by linarith))
    have := mul_le_mul_of_nonneg_right hb.1 hn0.le
    linarith
  have key : a * (b - c) * (b + 1 + 1 / (n : ℝ)) ≤ c * q * (b * n + 1 + 1 / (n : ℝ)) := by linarith
  have e : (a * (b - c) - c * q) * (b + 1 + 1 / (n : ℝ)) - b * ((n : ℝ) - 1) * (c * q)
      = a * (b - c) * (b + 1 + 1 / (n : ℝ)) - c * q * (b * n + 1 + 1 / (n : ℝ)) := by ring
  linarith



theorem C0_3 : C0 3 := by
  have ha := lb4
  have hb := lb3
  have hc := lb2
  refine C0_of_bounds 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_4 : C0 4 := by
  have ha := lb5
  have hb := lb4
  have hc := lb2
  refine C0_of_bounds 4 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_5 : C0 5 := by
  have ha := lb6
  have hb := lb5
  have hc := lb2
  refine C0_of_bounds 5 1.7914825 1.7920269 1.6093430 1.6095312 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_6 : C0 6 := by
  have ha := lb7
  have hb := lb6
  have hc := lb2
  refine C0_of_bounds 6 1.9456659 1.9461510 1.7914825 1.7920269 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_7 : C0 7 := by
  have ha := lb8
  have hb := lb7
  have hc := lb2
  refine C0_of_bounds 7 2.0794411 2.0794418 1.9456659 1.9461510 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_8 : C0 8 := by
  have ha := lb9
  have hb := lb8
  have hc := lb2
  refine C0_of_bounds 8 2.1966710 2.1977592 2.0794411 2.0794418 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_9 : C0 9 := by
  have ha := lb10
  have hb := lb9
  have hc := lb2
  refine C0_of_bounds 9 2.3024899 2.3026786 2.1966710 2.1977592 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_10 : C0 10 := by
  have ha := lb11
  have hb := lb10
  have hc := lb2
  refine C0_of_bounds 10 2.3976919 2.3980931 2.3024899 2.3026786 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_11 : C0 11 := by
  have ha := lb12
  have hb := lb11
  have hc := lb2
  refine C0_of_bounds 11 2.4846296 2.4851741 2.3976919 2.3980931 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_12 : C0 12 := by
  have ha := lb13
  have hb := lb12
  have hc := lb2
  refine C0_of_bounds 12 2.5646797 2.5652125 2.4846296 2.4851741 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_13 : C0 13 := by
  have ha := lb14
  have hb := lb13
  have hc := lb2
  refine C0_of_bounds 13 2.6388128 2.6392984 2.5646797 2.5652125 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_14 : C0 14 := by
  have ha := lb15
  have hb := lb14
  have hc := lb2
  refine C0_of_bounds 14 2.7076784 2.7084109 2.6388128 2.6392984 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


theorem C0_15 : C0 15 := by
  have ha := lb16
  have hb := lb15
  have hc := lb2
  refine C0_of_bounds 15 2.7725882 2.7725890 2.7076784 2.7084109 0.6931471 0.6931472 (by norm_num) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · push_cast; norm_num at ha ⊢; exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · push_cast; norm_num at hb ⊢; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · norm_num at hc ⊢; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩


set_option maxHeartbeats 800000 in
theorem C0_large (n : ℕ) (hn : 16 ≤ n) : C0 n := by
  unfold C0
  simp only
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h16 := lb16
  have hc := lb2
  set a := Real.log ((n : ℝ) + 1) with hadef
  set b := Real.log (n : ℝ) with hbdef
  set c := Real.log 2 with hcdef
  have hb_lo : (2.7725 : ℝ) ≤ b := by
    have := Real.log_le_log (by norm_num) hn'; norm_num at h16; linarith [h16.1]
  have hb_hi : b ≤ 1.7726 + (n : ℝ) / 16 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / 16 by positivity)
    rw [Real.log_div hn0.ne' (by norm_num)] at h
    norm_num at h16; linarith [h16.1]
  have hab : a - b ≤ 1 / (n : ℝ) := by
    rw [hadef, hbdef, ← Real.log_div (by positivity) hn0.ne']
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  have hab0 : 0 ≤ a - b := by
    rw [hadef, hbdef, sub_nonneg]; exact Real.log_le_log hn0 (by linarith)
  have hinv : 1 / (n : ℝ) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  have hinv0 : 0 ≤ 1 / (n : ℝ) := by positivity
  have hq : ((n : ℝ) * (2 * b - a) - (a - b)) / ((n : ℝ) + 1)
      = (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * b - a := by field_simp; ring
  rw [hq]
  set q := (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * b - a with hqdef
  have hqn : q * ((n : ℝ) + 1) = (n : ℝ) * b - ((n : ℝ) + 1) * (a - b) := by
    rw [hqdef]; field_simp; ring
  have hnab : ((n : ℝ) + 1) * (a - b) ≤ 1.0625 := by
    have := mul_le_mul_of_nonneg_left hab (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
    have e : ((n : ℝ) + 1) * (1 / (n : ℝ)) = 1 + 1 / (n : ℝ) := by field_simp
    linarith
  have hnb : 16 * 2.7725 ≤ (n : ℝ) * b := mul_le_mul hn' hb_lo (by norm_num) (by linarith)
  have hq1 : 0.97 * ((n : ℝ) * b) ≤ q * ((n : ℝ) + 1) := by rw [hqn]; nlinarith
  have hq0 : 0 ≤ q := by
    by_contra h; push Not at h
    have : q * ((n : ℝ) + 1) < 0 := mul_neg_of_neg_of_pos h (by linarith)
    nlinarith
  -- LHS bound
  have ha1 : a ≤ 1.0226 * b := by nlinarith
  have hbc : b - c ≤ b := by norm_num at hc; linarith [hc.1]
  have hbc0 : 0 ≤ b - c := by norm_num at hc; linarith [hc.2]
  have ht : b + 1 + 1 / (n : ℝ) ≤ 1.3833 * b := by nlinarith
  have hL : a * (b - c) * (b + 1 + 1 / (n : ℝ)) ≤ (1.0226 * b) * b * (1.3833 * b) := by
    apply mul_le_mul (mul_le_mul ha1 hbc hbc0 (by linarith)) ht (by positivity) (by positivity)
  -- RHS bound
  have hR : c * q * (b * (n : ℝ)) ≤ c * q * (b * n + 1 + 1 / (n : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num at hc; linarith [hc.1]) hq0)
    linarith
  have hR2 : c * (0.97 * ((n : ℝ) * b)) * (b * (n : ℝ)) ≤ c * (q * ((n : ℝ) + 1)) * (b * (n : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hq1 (by norm_num at hc; linarith [hc.1])
  have hfin : ((n : ℝ) + 1) * ((1.0226 * b) * b * (1.3833 * b))
      ≤ c * (0.97 * ((n : ℝ) * b)) * (b * (n : ℝ)) := by
    have hb0 : 0 ≤ b := by linarith
    have hpoly : 1.0226 * 1.3833 * ((n : ℝ) + 1) * b ≤ 0.6931471 * 0.97 * (n : ℝ) ^ 2 := by nlinarith
    have hc1 : (0.6931471 : ℝ) ≤ c := by norm_num at hc; linarith [hc.1]
    have hb2 : 0 ≤ b ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hpoly hb2, mul_le_mul_of_nonneg_right hc1
      (by positivity : (0 : ℝ) ≤ 0.97 * (n : ℝ) ^ 2 * b ^ 2)]
  -- assemble
  have key : a * (b - c) * (b + 1 + 1 / (n : ℝ)) ≤ c * q * (b * n + 1 + 1 / (n : ℝ)) := by
    have h1 : ((n : ℝ) + 1) * (a * (b - c) * (b + 1 + 1 / (n : ℝ)))
        ≤ ((n : ℝ) + 1) * (c * q * (b * n + 1 + 1 / (n : ℝ))) := by
      have e : c * (q * ((n : ℝ) + 1)) * (b * (n : ℝ)) = ((n : ℝ) + 1) * (c * q * (b * (n : ℝ))) := by ring
      nlinarith [mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1),
        mul_le_mul_of_nonneg_left hR (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)]
    exact le_of_mul_le_mul_left h1 (by linarith)
  have e : (a * (b - c) - c * q) * (b + 1 + 1 / (n : ℝ)) - b * ((n : ℝ) - 1) * (c * q)
      = a * (b - c) * (b + 1 + 1 / (n : ℝ)) - c * q * (b * n + 1 + 1 / (n : ℝ)) := by ring
  linarith


theorem C0_all (n : ℕ) (hn : 3 ≤ n) : C0 n := by
  by_cases h : 16 ≤ n
  · exact C0_large n h
  · interval_cases n
    · exact C0_3
    · exact C0_4
    · exact C0_5
    · exact C0_6
    · exact C0_7
    · exact C0_8
    · exact C0_9
    · exact C0_10
    · exact C0_11
    · exact C0_12
    · exact C0_13
    · exact C0_14
    · exact C0_15







/-- The simplified inequality `GA` (real `r`). -/
def GA (n S : ℕ) (r : ℝ) : Prop :=
  ((S : ℝ) - r) * (Real.log 2 * Real.log S * S / ((S : ℝ) - 1)
      + Real.log ((n : ℝ) + 1) * (Real.log n - Real.log 2) * (Real.log S + 1))
    ≤ Real.log 2 * Real.log n * ((n : ℝ) * Real.log S * S - ((S : ℝ) - 1) * r * Real.log ((n : ℝ) + 1))


theorem log_succ_sub_le' (n : ℝ) (hn : 0 < n) : Real.log (n + 1) - Real.log n ≤ 1 / n := by
  rw [← Real.log_div (by positivity) hn.ne']
  have h := Real.log_le_sub_one_of_pos (show 0 < (n + 1) / n by positivity)
  have e : (n + 1) / n - 1 = 1 / n := by field_simp; ring
  linarith


theorem phi_le (S : ℝ) (hS : 2 ≤ S) :
    S * Real.log S - (S - 1) * Real.log (S - 1) ≤ Real.log S + 1 := by
  have hy : 0 < S - 1 := by linarith
  have h1 : Real.log S = Real.log (S - 1) + Real.log (S / (S - 1)) := by
    rw [← Real.log_mul hy.ne' (by positivity)]; congr 1; field_simp
  have h2 : Real.log (S / (S - 1)) ≤ S / (S - 1) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h4 : (S - 1) * (S / (S - 1) - 1) = 1 := by field_simp; ring
  have h5 : (S - 1) * Real.log (S / (S - 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 hy.le; rw [h4] at this; exact this
  rw [h1]; nlinarith


theorem starR1_of_GA (n S r : ℕ) (hn : 3 ≤ n) (hS : n + 2 ≤ S) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hGA : GA n S r) : StarR1 n S r := by
  unfold GA at hGA
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hS' : (n : ℝ) + 2 ≤ S := by exact_mod_cast hS
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS1 : (0 : ℝ) < (S : ℝ) - 1 := by linarith
  set A := Real.log ((n : ℝ) + 1)
  set B := Real.log (n : ℝ)
  set c := Real.log 2
  set x := Real.log (S : ℝ)
  have hAB : A - B ≤ 1 / (n : ℝ) := log_succ_sub_le' n (by linarith)
  have hAB0 : 0 ≤ A - B := by
    show 0 ≤ Real.log ((n : ℝ) + 1) - Real.log n
    rw [sub_nonneg]; exact Real.log_le_log (by linarith) (by linarith)
  have hB : c ≤ B := Real.log_le_log (by norm_num) (by linarith)
  have hnAB : (n : ℝ) * (A - B) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hAB (by linarith : (0 : ℝ) ≤ n)
    rwa [mul_one_div_cancel (by linarith)] at this
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  have hA0 : 0 ≤ A := Real.log_nonneg (by linarith)
  constructor
  · -- K ≥ 0
    have hl2 := Real.log_two_gt_d9
    have h1 : A - B ≤ B := by
      have : 1 / (n : ℝ) ≤ 1 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    nlinarith
  · have hphi := phi_le (S : ℝ) (by linarith)
    have hL : ((S : ℝ) - 1) * B * c * r * A + ((S : ℝ) - r) * A * (B - c)
          * ((S : ℝ) * x - ((S : ℝ) - 1) * Real.log ((S : ℝ) - 1))
        ≤ ((S : ℝ) - 1) * B * c * r * A + ((S : ℝ) - r) * A * (B - c) * (x + 1) := by
      have := mul_le_mul_of_nonneg_left hphi
        (mul_nonneg (mul_nonneg (by linarith) hA0) (by linarith) : (0 : ℝ) ≤ ((S : ℝ) - r) * A * (B - c))
      linarith
    have hR : c * (n : ℝ) * S * x * B - c * S * x * ((S : ℝ) - r) / ((S : ℝ) - 1)
        ≤ (n : ℝ) * S * x / ((S : ℝ) - 1) * c * (((S : ℝ) - 1) * B - ((S : ℝ) - r) * (A - B)) := by
      have e : (n : ℝ) * S * x / ((S : ℝ) - 1) * c * (((S : ℝ) - 1) * B - ((S : ℝ) - r) * (A - B))
          = c * (n : ℝ) * S * x * B - c * S * x * ((S : ℝ) - r) * ((n : ℝ) * (A - B)) / ((S : ℝ) - 1) := by
        field_simp
      rw [e]
      have h0 : 0 ≤ c * S * x * ((S : ℝ) - r) := by
        apply mul_nonneg (mul_nonneg (mul_nonneg hc.le (by linarith)) hx0) (by linarith)
      have : c * S * x * ((S : ℝ) - r) * ((n : ℝ) * (A - B)) ≤ c * S * x * ((S : ℝ) - r) := by
        nlinarith [mul_le_mul_of_nonneg_left hnAB h0]
      have := div_le_div_of_nonneg_right this hS1.le
      linarith
    have hG : ((S : ℝ) - r) * (c * x * S / ((S : ℝ) - 1) + A * (B - c) * (x + 1))
        ≤ c * B * ((n : ℝ) * x * S - ((S : ℝ) - 1) * r * A) := hGA
    have e2 : ((S : ℝ) - r) * (c * x * S / ((S : ℝ) - 1)) = c * S * x * ((S : ℝ) - r) / ((S : ℝ) - 1) := by
      field_simp
    nlinarith [hL, hR, hG, e2]


/-- `GA` is affine in `r`: it holds on `[1, n]` once it holds at both ends. -/
theorem GA_interp (n S : ℕ) (r : ℝ) (hn : (1 : ℝ) < n) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (h1 : GA n S 1) (h2 : GA n S n) : GA n S r := by
  unfold GA at *
  set U := Real.log 2 * Real.log S * S / ((S : ℝ) - 1)
      + Real.log ((n : ℝ) + 1) * (Real.log n - Real.log 2) * (Real.log S + 1)
  set V := Real.log 2 * Real.log n
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have key : ((n : ℝ) - 1) * (V * ((n : ℝ) * Real.log S * S - ((S : ℝ) - 1) * r * Real.log ((n : ℝ) + 1))
      - ((S : ℝ) - r) * U)
      = ((n : ℝ) - r) * (V * ((n : ℝ) * Real.log S * S - ((S : ℝ) - 1) * 1 * Real.log ((n : ℝ) + 1))
          - ((S : ℝ) - 1) * U)
        + (r - 1) * (V * ((n : ℝ) * Real.log S * S - ((S : ℝ) - 1) * n * Real.log ((n : ℝ) + 1))
          - ((S : ℝ) - n) * U) := by ring
  have hA : 0 ≤ ((n : ℝ) - r) * (V * ((n : ℝ) * Real.log S * S - ((S : ℝ) - 1) * 1 * Real.log ((n : ℝ) + 1))
          - ((S : ℝ) - 1) * U) := mul_nonneg (by linarith) (by linarith [h1])
  have hB : 0 ≤ (r - 1) * (V * ((n : ℝ) * Real.log S * S - ((S : ℝ) - 1) * n * Real.log ((n : ℝ) + 1))
          - ((S : ℝ) - n) * U) := mul_nonneg (by linarith) (by linarith)
  have : 0 ≤ ((n : ℝ) - 1) * (V * ((n : ℝ) * Real.log S * S - ((S : ℝ) - 1) * r * Real.log ((n : ℝ) + 1))
      - ((S : ℝ) - r) * U) := by rw [key]; linarith
  by_contra hneg
  push Not at hneg
  have : ((n : ℝ) - 1) * (V * ((n : ℝ) * Real.log S * S - ((S : ℝ) - 1) * r * Real.log ((n : ℝ) + 1))
      - ((S : ℝ) - r) * U) < 0 := mul_neg_of_pos_of_neg hn1 (by linarith)
  linarith



noncomputable def Wf (n : ℕ) : ℝ := Real.log 2 * Real.log n * n

noncomputable def Qf (n : ℕ) : ℝ :=
  Real.log 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) + Real.log ((n : ℝ) + 1) * (Real.log n - Real.log 2)

noncomputable def Pf (n : ℕ) : ℝ :=
  Real.log 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1)) * Real.log ((n : ℝ) + 1)
    + Real.log ((n : ℝ) + 1) * (Real.log n - Real.log 2) * (Real.log ((n : ℝ) + 1) + 1)


/-- The `y`-form inequality implying `GA n S n`. -/
def Yq (n S : ℕ) : Prop :=
  0 ≤ (Real.log S - Real.log ((n : ℝ) + 1)) * (Wf n * S - Qf n * ((S : ℝ) - n))
      + Wf n * Real.log ((n : ℝ) + 1) - Pf n * ((S : ℝ) - n)


theorem GAn_of_Y (n S : ℕ) (hn : 3 ≤ n) (hS : n + 2 ≤ S) (hY : Yq n S) : GA n S n := by
  unfold GA
  unfold Yq Wf Qf Pf at hY
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hS' : (n : ℝ) + 2 ≤ S := by exact_mod_cast hS
  have hS1 : (0 : ℝ) < (S : ℝ) - 1 := by linarith
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg (by linarith)
  set A := Real.log ((n : ℝ) + 1)
  set B := Real.log (n : ℝ)
  set c := Real.log 2
  set x := Real.log (S : ℝ)
  set ρ := ((n : ℝ) + 2) / ((n : ℝ) + 1) with hρ
  have hB : c ≤ B := Real.log_le_log (by norm_num) (by linarith)
  have hA0 : 0 ≤ A := Real.log_nonneg (by linarith)
  have hSρ : (S : ℝ) / ((S : ℝ) - 1) ≤ ρ := by
    rw [hρ, div_le_div_iff₀ hS1 (by linarith)]; nlinarith
  have h1 : c * x * S / ((S : ℝ) - 1) ≤ c * x * ρ := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hSρ (mul_nonneg hc.le hx0)
  have h2 : ((S : ℝ) - n) * (c * x * S / ((S : ℝ) - 1) + A * (B - c) * (x + 1))
      ≤ ((S : ℝ) - n) * (c * x * ρ + A * (B - c) * (x + 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  have e1 : c * x * S / ((S : ℝ) - 1) = c * Real.log S * S / ((S : ℝ) - 1) := rfl
  nlinarith [h2, hY]


theorem Y_uniform (n S : ℕ) (hn : 3 ≤ n) (hS : n + 2 ≤ S)
    (hPQ : Pf n + Qf n ≤ Wf n) (hP : Pf n ≤ Wf n * Real.log ((n : ℝ) + 1))
    (hQ0 : 0 ≤ Qf n) (hP0 : 0 ≤ Pf n) : Yq n S := by
  unfold Yq
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hS' : (n : ℝ) + 2 ≤ S := by exact_mod_cast hS
  have hS0 : (0 : ℝ) < S := by linarith
  set W := Wf n
  set Q := Qf n
  set P := Pf n
  set A := Real.log ((n : ℝ) + 1)
  have hy : ((S : ℝ) - n - 1) / S ≤ Real.log S - A := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (S : ℝ) / ((n : ℝ) + 1) by positivity)
    have e : 1 - ((S : ℝ) / ((n : ℝ) + 1))⁻¹ = ((S : ℝ) - n - 1) / S := by field_simp; ring
    linarith
  have hC : 0 ≤ W * S - Q * ((S : ℝ) - n) := by nlinarith
  have hm0 : 0 ≤ ((S : ℝ) - n - 1) / S := div_nonneg (by linarith) hS0.le
  have h1 : ((S : ℝ) - n - 1) / S * (W * S - Q * ((S : ℝ) - n))
      ≤ (Real.log S - A) * (W * S - Q * ((S : ℝ) - n)) := mul_le_mul_of_nonneg_right hy hC
  have e : ((S : ℝ) - n - 1) / S * (W * S - Q * ((S : ℝ) - n))
      = ((S : ℝ) - n - 1) * W - Q * ((S : ℝ) - n - 1) * (((S : ℝ) - n) / S) := by
    field_simp
  have hfrac : ((S : ℝ) - n) / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have h2 : Q * ((S : ℝ) - n - 1) * (((S : ℝ) - n) / S) ≤ Q * ((S : ℝ) - n - 1) :=
    by nlinarith [mul_le_mul_of_nonneg_left hfrac (mul_nonneg hQ0 (by linarith : (0:ℝ) ≤ (S : ℝ) - n - 1))]
  nlinarith [h1, h2]


/-- `Y` from numeric bounds on an interval `[Sa, Sb]`. -/
theorem Y_interval (n S Sa Sb : ℕ) (Wl Qu Pu al ya : ℝ) (_hn : 3 ≤ n)
    (hW : Wl ≤ Wf n) (hQ : Qf n ≤ Qu) (hP : Pf n ≤ Pu) (hA : al ≤ Real.log ((n : ℝ) + 1))
    (hal : 0 ≤ al) (hWl : 0 ≤ Wl)
    (hya : ya ≤ Real.log Sa - Real.log ((n : ℝ) + 1)) (hya0 : 0 ≤ ya) (hQW : Qu ≤ Wl)
    (hSa : Sa ≤ S) (hSb : S ≤ Sb) (hnS : n ≤ Sa) (hSa1 : 1 ≤ Sa)
    (ha : 0 ≤ ya * (Wl * Sa - Qu * ((Sa : ℝ) - n)) + Wl * al - Pu * ((Sa : ℝ) - n))
    (hb : 0 ≤ ya * (Wl * Sb - Qu * ((Sb : ℝ) - n)) + Wl * al - Pu * ((Sb : ℝ) - n)) :
    Yq n S := by
  unfold Yq
  have hSa' : (Sa : ℝ) ≤ S := by exact_mod_cast hSa
  have hSb' : (S : ℝ) ≤ Sb := by exact_mod_cast hSb
  have hnS' : (n : ℝ) ≤ Sa := by exact_mod_cast hnS
  have hSa1' : (1 : ℝ) ≤ Sa := by exact_mod_cast hSa1
  have hy : ya ≤ Real.log S - Real.log ((n : ℝ) + 1) := by
    have := Real.log_le_log (by linarith) hSa'; linarith
  have hC : Wl * S - Qu * ((S : ℝ) - n) ≤ Wf n * S - Qf n * ((S : ℝ) - n) := by nlinarith
  have hC0 : 0 ≤ Wl * S - Qu * ((S : ℝ) - n) := by nlinarith
  have h1 : ya * (Wl * S - Qu * ((S : ℝ) - n))
      ≤ (Real.log S - Real.log ((n : ℝ) + 1)) * (Wf n * S - Qf n * ((S : ℝ) - n)) :=
    mul_le_mul hy hC hC0 (by linarith)
  have h2 : Wl * al ≤ Wf n * Real.log ((n : ℝ) + 1) := mul_le_mul hW hA hal (by linarith)
  have h3 : Pf n * ((S : ℝ) - n) ≤ Pu * ((S : ℝ) - n) := mul_le_mul_of_nonneg_right hP (by linarith)
  -- linear interpolation of L' between Sa and Sb
  have hL : 0 ≤ ya * (Wl * S - Qu * ((S : ℝ) - n)) + Wl * al - Pu * ((S : ℝ) - n) := by
    rcases eq_or_lt_of_le hSa' with h | h
    · rw [← h]; exact ha
    · have hab : (Sa : ℝ) < Sb := lt_of_lt_of_le h hSb'
      have key : ((Sb : ℝ) - Sa) * (ya * (Wl * S - Qu * ((S : ℝ) - n)) + Wl * al - Pu * ((S : ℝ) - n))
          = ((Sb : ℝ) - S) * (ya * (Wl * Sa - Qu * ((Sa : ℝ) - n)) + Wl * al - Pu * ((Sa : ℝ) - n))
            + ((S : ℝ) - Sa) * (ya * (Wl * Sb - Qu * ((Sb : ℝ) - n)) + Wl * al - Pu * ((Sb : ℝ) - n)) := by
        ring
      have : 0 ≤ ((Sb : ℝ) - Sa) * (ya * (Wl * S - Qu * ((S : ℝ) - n)) + Wl * al - Pu * ((S : ℝ) - n)) := by
        rw [key]; exact add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg (by linarith) hb)
      by_contra hneg; push Not at hneg
      have : ((Sb : ℝ) - Sa) * (ya * (Wl * S - Qu * ((S : ℝ) - n)) + Wl * al - Pu * ((S : ℝ) - n)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hneg
      linarith
  linarith


/-- `Y` from numeric bounds on a tail `[Sa, ∞)`. -/
theorem Y_tail (n S Sa : ℕ) (Wl Qu Pu al ya : ℝ) (hn : 3 ≤ n)
    (hW : Wl ≤ Wf n) (hQ : Qf n ≤ Qu) (hP : Pf n ≤ Pu) (hA : al ≤ Real.log ((n : ℝ) + 1))
    (hal : 0 ≤ al) (hWl : 0 ≤ Wl)
    (hya : ya ≤ Real.log Sa - Real.log ((n : ℝ) + 1)) (hya0 : 0 ≤ ya) (hQW : Qu ≤ Wl)
    (hSa : Sa ≤ S) (hnS : n ≤ Sa) (hSa1 : 1 ≤ Sa)
    (ha : 0 ≤ ya * (Wl * Sa - Qu * ((Sa : ℝ) - n)) + Wl * al - Pu * ((Sa : ℝ) - n))
    (hslope : 0 ≤ ya * (Wl - Qu) - Pu) :
    Yq n S := by
  apply Y_interval n S Sa S Wl Qu Pu al ya hn hW hQ hP hA hal hWl hya hya0 hQW hSa le_rfl hnS hSa1 ha
  have hSa' : (Sa : ℝ) ≤ S := by exact_mod_cast hSa
  have e : ya * (Wl * S - Qu * ((S : ℝ) - n)) + Wl * al - Pu * ((S : ℝ) - n)
      = (ya * (Wl * Sa - Qu * ((Sa : ℝ) - n)) + Wl * al - Pu * ((Sa : ℝ) - n))
        + ((S : ℝ) - Sa) * (ya * (Wl - Qu) - Pu) := by ring
  rw [e]; exact add_nonneg ha (mul_nonneg (by linarith) hslope)


/-- Numeric bounds for `W`, `Q`, `P`. -/
theorem WQP_bounds (n : ℕ) (al au bl bu cl cu : ℝ) (hn : (3 : ℝ) ≤ n)
    (ha : al ≤ Real.log ((n : ℝ) + 1) ∧ Real.log ((n : ℝ) + 1) ≤ au)
    (hb : bl ≤ Real.log n ∧ Real.log n ≤ bu)
    (hc : cl ≤ Real.log 2 ∧ Real.log 2 ≤ cu) (hcb : cu ≤ bl) (hcl : 0 ≤ cl) (hal : 0 ≤ al) :
    cl * bl * n ≤ Wf n ∧
    Qf n ≤ cu * (((n : ℝ) + 2) / ((n : ℝ) + 1)) + au * (bu - cl) ∧
    Pf n ≤ cu * (((n : ℝ) + 2) / ((n : ℝ) + 1)) * au + au * (bu - cl) * (au + 1) ∧
    0 ≤ Qf n ∧ 0 ≤ Pf n := by
  unfold Wf Qf Pf
  have hρ : 0 ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
  have hBc : 0 ≤ Real.log n - Real.log 2 := by linarith [hb.1, hc.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul hc.1 hb.1 (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  · have h1 := mul_le_mul_of_nonneg_right hc.2 hρ
    have h2 := mul_le_mul ha.2 (by linarith [hb.2, hc.1] : Real.log n - Real.log 2 ≤ bu - cl) hBc (by linarith)
    linarith
  · have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hc.2 hρ) ha.2 (by linarith)
      (mul_nonneg (by linarith [hc.1, hc.2]) hρ)
    have h2 := mul_le_mul (mul_le_mul ha.2 (by linarith [hb.2, hc.1] : Real.log n - Real.log 2 ≤ bu - cl)
      hBc (by linarith)) (by linarith [ha.2] : Real.log ((n : ℝ) + 1) + 1 ≤ au + 1)
      (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith
  · have := mul_nonneg (by linarith : 0 ≤ Real.log ((n : ℝ) + 1)) hBc
    have := mul_nonneg (by linarith : 0 ≤ Real.log 2) hρ
    linarith
  · have h1 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ Real.log 2) hρ) (by linarith : 0 ≤ Real.log ((n : ℝ) + 1))
    have h2 := mul_nonneg (mul_nonneg (by linarith : 0 ≤ Real.log ((n : ℝ) + 1)) hBc)
      (by linarith : 0 ≤ Real.log ((n : ℝ) + 1) + 1)
    linarith


/-- `GA n S 1` from the `K1/K2` condition. -/
theorem GA1_of_K (n S : ℕ) (hn : 3 ≤ n) (hS : n + 2 ≤ S)
    (hK : Real.log ((n : ℝ) + 1) * (Real.log 2 * Real.log n + Real.log n - Real.log 2)
      ≤ Real.log S * (Real.log 2 * Real.log n * n - Real.log 2
          - Real.log ((n : ℝ) + 1) * (Real.log n - Real.log 2))) :
    GA n S 1 := by
  unfold GA
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hS' : (n : ℝ) + 2 ≤ S := by exact_mod_cast hS
  have hS1 : (0 : ℝ) < (S : ℝ) - 1 := by linarith
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  have hA0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hx0 : 0 ≤ Real.log (S : ℝ) := Real.log_nonneg (by linarith)
  have e : ((S : ℝ) - 1) * (Real.log 2 * Real.log S * S / ((S : ℝ) - 1)) = Real.log 2 * Real.log S * S := by
    field_simp
  have hbr : 0 ≤ Real.log ((n : ℝ) + 1) * (Real.log 2 * Real.log n + (Real.log n - Real.log 2) * (Real.log S + 1)) := by
    apply mul_nonneg hA0; nlinarith
  have hS1le : ((S : ℝ) - 1) * (Real.log ((n : ℝ) + 1) * (Real.log 2 * Real.log n + (Real.log n - Real.log 2) * (Real.log S + 1)))
      ≤ S * (Real.log ((n : ℝ) + 1) * (Real.log 2 * Real.log n + (Real.log n - Real.log 2) * (Real.log S + 1))) := by
    nlinarith
  have hKS := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ S)
  nlinarith [e, hS1le, hKS]



/-- Exact `StarR1` instance from numeric bounds. -/
theorem SR1_of_bounds (n S r : ℕ) (al au bl bu cl cu xl xu xpl : ℝ)
    (hn : (3 : ℝ) ≤ n) (hS : (n : ℝ) + 2 ≤ S) (hr : (r : ℝ) ≤ S)
    (ha : al ≤ Real.log ((n : ℝ) + 1) ∧ Real.log ((n : ℝ) + 1) ≤ au)
    (hb : bl ≤ Real.log n ∧ Real.log n ≤ bu)
    (hc : cl ≤ Real.log 2 ∧ Real.log 2 ≤ cu)
    (hx : xl ≤ Real.log S ∧ Real.log S ≤ xu) (hxp : xpl ≤ Real.log ((S : ℝ) - 1))
    (hcb : cu ≤ bl) (hcl : 0 ≤ cl) (hal : 0 ≤ al) (hxl : 0 ≤ xl) (hr0 : 0 ≤ (r : ℝ))
    (hK : 0 ≤ ((S : ℝ) - 1) * bl - ((S : ℝ) - r) * (au - bl))
    (hmain : ((S : ℝ) - 1) * r * (bu * cu * au) + ((S : ℝ) - r) * (au * (bu - cl))
        * ((S : ℝ) * xu - ((S : ℝ) - 1) * xpl)
      ≤ (n : ℝ) * S / ((S : ℝ) - 1) * xl * cl * (((S : ℝ) - 1) * bl - ((S : ℝ) - r) * (au - bl))) :
    StarR1 n S r := by
  unfold StarR1
  have hS1 : (0 : ℝ) < (S : ℝ) - 1 := by linarith
  set A := Real.log ((n : ℝ) + 1)
  set B := Real.log (n : ℝ)
  set c := Real.log 2
  set x := Real.log (S : ℝ)
  set x' := Real.log ((S : ℝ) - 1)
  have hK' : ((S : ℝ) - 1) * bl - ((S : ℝ) - r) * (au - bl) ≤ ((S : ℝ) - 1) * B - ((S : ℝ) - r) * (A - B) := by
    nlinarith [hb.1, ha.2]
  refine ⟨le_trans hK hK', ?_⟩
  have hphi0 : 0 ≤ (S : ℝ) * x - ((S : ℝ) - 1) * x' := by
    have h1 : x' ≤ x := Real.log_le_log hS1 (by linarith)
    have h2 : 0 ≤ x' := Real.log_nonneg (by linarith)
    nlinarith
  have hphi : (S : ℝ) * x - ((S : ℝ) - 1) * x' ≤ (S : ℝ) * xu - ((S : ℝ) - 1) * xpl := by
    nlinarith [hx.2, hxp]
  have hBcA : B * c * A ≤ bu * cu * au :=
    mul_le_mul (mul_le_mul hb.2 hc.2 (by linarith) (by linarith)) ha.2 (by linarith)
      (mul_nonneg (by linarith) (by linarith))
  have hABc : A * (B - c) ≤ au * (bu - cl) :=
    mul_le_mul ha.2 (by linarith [hb.2, hc.1]) (by linarith [hb.1, hc.2]) (by linarith)
  have hL : ((S : ℝ) - 1) * B * c * r * A + ((S : ℝ) - r) * A * (B - c) * ((S : ℝ) * x - ((S : ℝ) - 1) * x')
      ≤ ((S : ℝ) - 1) * r * (bu * cu * au) + ((S : ℝ) - r) * (au * (bu - cl))
        * ((S : ℝ) * xu - ((S : ℝ) - 1) * xpl) := by
    have h1 : ((S : ℝ) - 1) * r * (B * c * A) ≤ ((S : ℝ) - 1) * r * (bu * cu * au) :=
      mul_le_mul_of_nonneg_left hBcA (mul_nonneg hS1.le hr0)
    have h2 : (A * (B - c)) * ((S : ℝ) * x - ((S : ℝ) - 1) * x') ≤ (au * (bu - cl)) * ((S : ℝ) * xu - ((S : ℝ) - 1) * xpl) :=
      mul_le_mul hABc hphi hphi0 (le_trans (mul_nonneg (Real.log_nonneg (by linarith)) (by linarith [hb.1, hc.2])) hABc)
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ (S : ℝ) - r)
    nlinarith [h1, h3]
  have hR : (n : ℝ) * S / ((S : ℝ) - 1) * xl * cl * (((S : ℝ) - 1) * bl - ((S : ℝ) - r) * (au - bl))
      ≤ (n : ℝ) * S * x / ((S : ℝ) - 1) * c * (((S : ℝ) - 1) * B - ((S : ℝ) - r) * (A - B)) := by
    have hq : 0 ≤ (n : ℝ) * S / ((S : ℝ) - 1) := by positivity
    have h1 : (n : ℝ) * S / ((S : ℝ) - 1) * xl ≤ (n : ℝ) * S / ((S : ℝ) - 1) * x :=
      mul_le_mul_of_nonneg_left hx.1 hq
    have h2 := mul_le_mul (mul_le_mul h1 hc.1 hcl (mul_nonneg hq (le_trans hxl hx.1))) hK' hK
      (mul_nonneg (mul_nonneg hq (le_trans hxl hx.1)) (le_trans hcl hc.1))
    have e : (n : ℝ) * S * x / ((S : ℝ) - 1) = (n : ℝ) * S / ((S : ℝ) - 1) * x := by ring
    rw [e]; exact h2
  linarith


/-- `GA n S n` at a single point from numeric bounds. -/
theorem GAn_of_bounds (n S : ℕ) (al au bl bu cl cu xl xu : ℝ)
    (hn : (3 : ℝ) ≤ n) (hS : (n : ℝ) + 2 ≤ S)
    (ha : al ≤ Real.log ((n : ℝ) + 1) ∧ Real.log ((n : ℝ) + 1) ≤ au)
    (hb : bl ≤ Real.log n ∧ Real.log n ≤ bu)
    (hc : cl ≤ Real.log 2 ∧ Real.log 2 ≤ cu)
    (hx : xl ≤ Real.log S ∧ Real.log S ≤ xu)
    (hcb : cu ≤ bl) (hcl : 0 ≤ cl) (hal : 0 ≤ al)
    (hpos : 0 ≤ xl * S - ((S : ℝ) - 1) * au)
    (hmain : ((S : ℝ) - n) * (cu * xu * S / ((S : ℝ) - 1) + au * (bu - cl) * (xu + 1))
      ≤ cl * bl * ((n : ℝ) * (xl * S - ((S : ℝ) - 1) * au))) :
    GA n S n := by
  unfold GA
  have hS1 : (0 : ℝ) < (S : ℝ) - 1 := by linarith
  set A := Real.log ((n : ℝ) + 1)
  set B := Real.log (n : ℝ)
  set c := Real.log 2
  set x := Real.log (S : ℝ)
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  have hL : ((S : ℝ) - n) * (c * x * S / ((S : ℝ) - 1) + A * (B - c) * (x + 1))
      ≤ ((S : ℝ) - n) * (cu * xu * S / ((S : ℝ) - 1) + au * (bu - cl) * (xu + 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have h1 : c * x * S / ((S : ℝ) - 1) ≤ cu * xu * S / ((S : ℝ) - 1) := by
      apply div_le_div_of_nonneg_right _ hS1.le
      apply mul_le_mul (mul_le_mul hc.2 hx.2 hx0 (by linarith)) le_rfl (by linarith)
        (mul_nonneg (by linarith) (by linarith))
    have h2 : A * (B - c) * (x + 1) ≤ au * (bu - cl) * (xu + 1) :=
      mul_le_mul (mul_le_mul ha.2 (by linarith [hb.2, hc.1]) (by linarith [hb.1, hc.2]) (by linarith))
        (by linarith [hx.2]) (by linarith)
        (mul_nonneg (by linarith) (by linarith))
    linarith
  have hR : cl * bl * ((n : ℝ) * (xl * S - ((S : ℝ) - 1) * au))
      ≤ c * B * ((n : ℝ) * x * S - ((S : ℝ) - 1) * n * A) := by
    have h1 : xl * S - ((S : ℝ) - 1) * au ≤ x * S - ((S : ℝ) - 1) * A := by nlinarith [hx.1, ha.2]
    have h2 : cl * bl ≤ c * B := mul_le_mul hc.1 hb.1 (by linarith) (by linarith)
    have h3 := mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ n))
      (mul_nonneg (by linarith) hpos) (by nlinarith)
    have e : c * B * ((n : ℝ) * (x * S - ((S : ℝ) - 1) * A)) = c * B * ((n : ℝ) * x * S - ((S : ℝ) - 1) * n * A) := by ring
    rw [← e]; exact h3
  linarith


/-- `GA n S 1` from numeric bounds (`x ≥ xl`). -/
theorem GA1_of_bounds (n S : ℕ) (al au bl bu cl cu xl : ℝ) (hn : 3 ≤ n) (hS : n + 2 ≤ S)
    (ha : al ≤ Real.log ((n : ℝ) + 1) ∧ Real.log ((n : ℝ) + 1) ≤ au)
    (hb : bl ≤ Real.log n ∧ Real.log n ≤ bu)
    (hc : cl ≤ Real.log 2 ∧ Real.log 2 ≤ cu)
    (hx : xl ≤ Real.log S) (hcb : cu ≤ bl) (hcl : 0 ≤ cl) (hal : 0 ≤ al) (hxl : 0 ≤ xl)
    (hK1 : 0 ≤ cl * bl * n - cu - au * (bu - cl))
    (hmain : au * (cu * bu + bu - cl) ≤ xl * (cl * bl * n - cu - au * (bu - cl))) :
    GA n S 1 := by
  apply GA1_of_K n S hn hS
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : Real.log ((n : ℝ) + 1) * (Real.log 2 * Real.log n + Real.log n - Real.log 2)
      ≤ au * (cu * bu + bu - cl) := by
    apply mul_le_mul ha.2 _ (by nlinarith [hb.1, hc.1, hc.2]) (by linarith)
    nlinarith [mul_le_mul hc.2 hb.2 (by linarith [hb.1, hc.1, hcl]) (by linarith)]
  have hK : cl * bl * n - cu - au * (bu - cl)
      ≤ Real.log 2 * Real.log n * n - Real.log 2 - Real.log ((n : ℝ) + 1) * (Real.log n - Real.log 2) := by
    have h1 : cl * bl * n ≤ Real.log 2 * Real.log n * n :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc.1 hb.1 (by linarith) (by linarith)) (by linarith)
    have h2 : Real.log ((n : ℝ) + 1) * (Real.log n - Real.log 2) ≤ au * (bu - cl) :=
      mul_le_mul ha.2 (by linarith [hb.2, hc.1]) (by linarith [hb.1, hc.2]) (by linarith)
    linarith [hc.2]
  have hR := mul_le_mul hx hK hK1 (le_trans hxl hx)
  linarith


/-- `GA n S 1` for all `n ≥ 6`. -/
theorem GA1_large (n S : ℕ) (hn : 6 ≤ n) (hS : n + 2 ≤ S) : GA n S 1 := by
  apply GA1_of_K n S (by omega) hS
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hS' : (n : ℝ) + 2 ≤ S := by exact_mod_cast hS
  have hc := Real.log_two_gt_d9
  have hc' := Real.log_two_lt_d9
  set A := Real.log ((n : ℝ) + 1)
  set B := Real.log (n : ℝ)
  set c := Real.log 2 with hcdef
  have hB : c ≤ B := Real.log_le_log (by norm_num) (by linarith)
  have hA0 : 0 ≤ A := Real.log_nonneg (by linarith)
  have hAx : A ≤ Real.log S := Real.log_le_log (by linarith) (by linarith)
  -- A ≤ 3c + (n+1)/8 - 1
  have hA8 : A ≤ 3 * c + ((n : ℝ) + 1) / 8 - 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / 8 by positivity)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    change A - Real.log 8 ≤ ((n : ℝ) + 1) / 8 - 1 at h
    have e : Real.log (8 : ℝ) = 3 * c := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, hcdef]; push_cast; ring
    linarith
  have hcond : 1 + A ≤ c * ((n : ℝ) - 1) := by norm_num at hc hc'; nlinarith
  have hK1 : B * (c + 1) - c ≤ c * B * n - c - A * (B - c) := by nlinarith
  have hK1' : 0 ≤ c * B * n - c - A * (B - c) := by nlinarith
  have hAK : A * (c * B + B - c) ≤ A * (c * B * n - c - A * (B - c)) := by
    apply mul_le_mul_of_nonneg_left _ hA0
    nlinarith
  have := mul_le_mul_of_nonneg_right hAx hK1'
  linarith



set_option maxHeartbeats 800000 in
/-- Uniform `W ≥ P + Q`, `W·A ≥ P` for `n ≥ 33`. -/
theorem unif_large (n : ℕ) (hn : 33 ≤ n) :
    Pf n + Qf n ≤ Wf n ∧ Pf n ≤ Wf n * Real.log ((n : ℝ) + 1) ∧ 0 ≤ Qf n ∧ 0 ≤ Pf n := by
  have hn' : (33 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hc := Real.log_two_gt_d9
  have hc' := Real.log_two_lt_d9
  have he := Real.exp_one_gt_d9
  unfold Pf Qf Wf
  set A := Real.log ((n : ℝ) + 1) with hAdef
  set B := Real.log (n : ℝ) with hBdef
  set c := Real.log 2 with hcdef
  set ρ := ((n : ℝ) + 2) / ((n : ℝ) + 1) with hρdef
  have hρ1 : ρ ≤ 35 / 34 := by
    rw [hρdef, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hB32 : 5 * c ≤ B := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 32) (by linarith : (32 : ℝ) ≤ n)
    have e : Real.log (32 : ℝ) = 5 * c := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow, hcdef]; push_cast; ring
    linarith
  have hB0 : (3.4657 : ℝ) ≤ B := by norm_num at hc; linarith
  have hAB : A ≤ B + 1 / 33 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn0.ne'] at h
    change A - B ≤ ((n : ℝ) + 1) / n - 1 at h
    have e : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    have : 1 / (n : ℝ) ≤ 1 / 33 := by rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
    linarith
  have hBA : B ≤ A := Real.log_le_log hn0 (by linarith)
  have hcB : c ≤ B := by norm_num at hc hc'; linarith
  -- fourth-root bound on B
  set u := Real.sqrt (n : ℝ) with hu
  set t := Real.sqrt u with ht
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = n := Real.sq_sqrt hn0.le
  have ht2 : t ^ 2 = u := Real.sq_sqrt hu0
  have ht4 : t ^ 4 = n := by rw [← hu2, ← ht2]; ring
  have htpos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h] at ht4; norm_num at ht4; linarith
    · exact h
  have hBt : B ≤ 4 * t / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < t / Real.exp 1 by positivity)
    rw [Real.log_div htpos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    have e : B = 4 * Real.log t := by rw [hBdef, ← ht4, Real.log_pow]; push_cast; ring
    have : 4 * t / Real.exp 1 = 4 * (t / Real.exp 1) := by ring
    linarith
  have hBt' : B ≤ 1.4716 * t := by
    have : 4 * t / Real.exp 1 ≤ 1.4716 * t := by
      rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  have ht_lo : (2.3967 : ℝ) ≤ t := by
    by_contra h; push Not at h
    have : t ^ 4 < 2.3967 ^ 4 := by
      apply pow_lt_pow_left₀ h ht0 (by norm_num)
    norm_num at this; linarith
  have hQ0 : 0 ≤ c * ρ + A * (B - c) :=
    add_nonneg (mul_nonneg (by linarith) hρ0) (mul_nonneg (by linarith) (by linarith))
  have hP0 : 0 ≤ c * ρ * A + A * (B - c) * (A + 1) := by
    have h1 : 0 ≤ c * ρ * A := mul_nonneg (mul_nonneg (by linarith) hρ0) (by linarith)
    have h2 : 0 ≤ A * (B - c) * (A + 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  -- polynomial bounds
  have hcρ : c * ρ ≤ 0.7136 := by
    have := mul_le_mul (le_of_lt hc') hρ1 hρ0 (by norm_num); norm_num at this ⊢; linarith
  have hnB : 0.6931 * 3.4657 * t ^ 4 ≤ c * B * n := by
    rw [← ht4]
    have h1 : (0.6931 : ℝ) * 3.4657 ≤ c * B := mul_le_mul (by norm_num at hc; linarith) hB0 (by norm_num) (by linarith)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hAB2 : A * (B - c) ≤ (B + 1 / 33) * B := mul_le_mul hAB (by linarith) (by linarith) (by linarith)
  have hPQ_le : c * ρ * A + A * (B - c) * (A + 1) + (c * ρ + A * (B - c))
      ≤ 0.7136 * (1 + B + 1 / 33) + (B + 1 / 33) * B * (B + 1 / 33 + 2) := by
    have h1 : c * ρ * A ≤ 0.7136 * A := mul_le_mul_of_nonneg_right hcρ (by linarith)
    have h2 : A * (B - c) * (A + 1) ≤ (B + 1 / 33) * B * (B + 1 / 33 + 1) :=
      mul_le_mul hAB2 (by linarith) (by linarith) (by positivity)
    nlinarith
  have hpoly : 0.7136 * (1 + B + 1 / 33) + (B + 1 / 33) * B * (B + 1 / 33 + 2)
      ≤ 0.7136 * (1 + 1.4716 * t + 1 / 33) + (1.4716 * t + 1 / 33) * (1.4716 * t) * (1.4716 * t + 1 / 33 + 2) := by
    have hB' : 0 ≤ B := by linarith
    have h1 : (B + 1 / 33) * B ≤ (1.4716 * t + 1 / 33) * (1.4716 * t) :=
      mul_le_mul (by linarith) hBt' hB' (by positivity)
    have h2 := mul_le_mul h1 (by linarith : B + 1 / 33 + 2 ≤ 1.4716 * t + 1 / 33 + 2) (by positivity) (by positivity)
    linarith
  have htpoly : 0.7136 * (1 + 1.4716 * t + 1 / 33) + (1.4716 * t + 1 / 33) * (1.4716 * t) * (1.4716 * t + 1 / 33 + 2)
      ≤ 0.6931 * 3.4657 * t ^ 4 := by
    nlinarith [ht_lo, sq_nonneg (t - 2.3967), mul_pos htpos htpos]
  refine ⟨by linarith, ?_, hQ0, hP0⟩
  -- P ≤ W A
  have hA0 : 0 ≤ A := by linarith
  have hP_le : c * ρ * A + A * (B - c) * (A + 1) ≤ A * (0.7136 + B * (B + 1 / 33 + 1)) := by
    have h1 : c * ρ * A ≤ 0.7136 * A := mul_le_mul_of_nonneg_right hcρ hA0
    have h2 : (B - c) * (A + 1) ≤ B * (B + 1 / 33 + 1) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h2 hA0]
  have hX1 : 0.7136 + B * (B + 1 / 33 + 1)
      ≤ 0.7136 * (1 + B + 1 / 33) + (B + 1 / 33) * B * (B + 1 / 33 + 2) := by
    have hB' : (0 : ℝ) ≤ B := by linarith
    have hsq : (0 : ℝ) ≤ (B + 1 / 33) * (B + 1 / 33) := mul_self_nonneg _
    have hw : (0 : ℝ) ≤ (B + 1 / 33) * (B + 1 / 33) + (B + 1 / 33) - 1 := by linarith
    have hprod := mul_nonneg hB' hw
    have key : (0.7136 * (1 + B + 1 / 33) + (B + 1 / 33) * B * (B + 1 / 33 + 2))
        - (0.7136 + B * (B + 1 / 33 + 1))
        = 0.7136 * (B + 1 / 33) + B * ((B + 1 / 33) * (B + 1 / 33) + (B + 1 / 33) - 1) := by ring
    linarith
  have hX : 0.7136 + B * (B + 1 / 33 + 1) ≤ c * B * n := by linarith
  have h3 := mul_le_mul_of_nonneg_left hX hA0
  have e : A * (c * B * n) = c * B * n * A := by ring
  linarith



theorem nb_3 : ((1.3862940 : ℝ) ≤ Real.log ((((3 : ℕ) : ℝ)) + 1) ∧ Real.log ((((3 : ℕ) : ℝ)) + 1) ≤ 1.3862946)
    ∧ ((1.0983356 : ℝ) ≤ Real.log (((3 : ℕ) : ℝ)) ∧ Real.log (((3 : ℕ) : ℝ)) ≤ 1.0988795) := by
  have h1 := lb4
  have h2 := lb3
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem sr1_3_5_1 : StarR1 3 5 1 := by
  have hnb := nb_3
  have hx : (1.6093430 : ℝ) ≤ Real.log (((5:ℕ):ℝ)) ∧ Real.log (((5:ℕ):ℝ)) ≤ 1.6095312 := by
    have h := lb5; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.3862940 : ℝ) ≤ Real.log (((5:ℕ):ℝ) - 1) ∧ Real.log (((5:ℕ):ℝ) - 1) ≤ 1.3862946 := by
    have h := lb4; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 5 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 1.6093430 1.6095312 1.3862940
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_5_2 : StarR1 3 5 2 := by
  have hnb := nb_3
  have hx : (1.6093430 : ℝ) ≤ Real.log (((5:ℕ):ℝ)) ∧ Real.log (((5:ℕ):ℝ)) ≤ 1.6095312 := by
    have h := lb5; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.3862940 : ℝ) ≤ Real.log (((5:ℕ):ℝ) - 1) ∧ Real.log (((5:ℕ):ℝ) - 1) ≤ 1.3862946 := by
    have h := lb4; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 5 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 1.6093430 1.6095312 1.3862940
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_5_3 : StarR1 3 5 3 := by
  have hnb := nb_3
  have hx : (1.6093430 : ℝ) ≤ Real.log (((5:ℕ):ℝ)) ∧ Real.log (((5:ℕ):ℝ)) ≤ 1.6095312 := by
    have h := lb5; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.3862940 : ℝ) ≤ Real.log (((5:ℕ):ℝ) - 1) ∧ Real.log (((5:ℕ):ℝ) - 1) ≤ 1.3862946 := by
    have h := lb4; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 5 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 1.6093430 1.6095312 1.3862940
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_6_1 : StarR1 3 6 1 := by
  have hnb := nb_3
  have hx : (1.7914825 : ℝ) ≤ Real.log (((6:ℕ):ℝ)) ∧ Real.log (((6:ℕ):ℝ)) ≤ 1.7920269 := by
    have h := lb6; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.6093430 : ℝ) ≤ Real.log (((6:ℕ):ℝ) - 1) ∧ Real.log (((6:ℕ):ℝ) - 1) ≤ 1.6095312 := by
    have h := lb5; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 6 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 1.7914825 1.7920269 1.6093430
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_6_2 : StarR1 3 6 2 := by
  have hnb := nb_3
  have hx : (1.7914825 : ℝ) ≤ Real.log (((6:ℕ):ℝ)) ∧ Real.log (((6:ℕ):ℝ)) ≤ 1.7920269 := by
    have h := lb6; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.6093430 : ℝ) ≤ Real.log (((6:ℕ):ℝ) - 1) ∧ Real.log (((6:ℕ):ℝ) - 1) ≤ 1.6095312 := by
    have h := lb5; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 6 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 1.7914825 1.7920269 1.6093430
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_6_3 : StarR1 3 6 3 := by
  have hnb := nb_3
  have hx : (1.7914825 : ℝ) ≤ Real.log (((6:ℕ):ℝ)) ∧ Real.log (((6:ℕ):ℝ)) ≤ 1.7920269 := by
    have h := lb6; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.6093430 : ℝ) ≤ Real.log (((6:ℕ):ℝ) - 1) ∧ Real.log (((6:ℕ):ℝ) - 1) ≤ 1.6095312 := by
    have h := lb5; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 6 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 1.7914825 1.7920269 1.6093430
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_7_1 : StarR1 3 7 1 := by
  have hnb := nb_3
  have hx : (1.9456659 : ℝ) ≤ Real.log (((7:ℕ):ℝ)) ∧ Real.log (((7:ℕ):ℝ)) ≤ 1.9461510 := by
    have h := lb7; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.7914825 : ℝ) ≤ Real.log (((7:ℕ):ℝ) - 1) ∧ Real.log (((7:ℕ):ℝ) - 1) ≤ 1.7920269 := by
    have h := lb6; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 7 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 1.9456659 1.9461510 1.7914825
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_7_2 : StarR1 3 7 2 := by
  have hnb := nb_3
  have hx : (1.9456659 : ℝ) ≤ Real.log (((7:ℕ):ℝ)) ∧ Real.log (((7:ℕ):ℝ)) ≤ 1.9461510 := by
    have h := lb7; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.7914825 : ℝ) ≤ Real.log (((7:ℕ):ℝ) - 1) ∧ Real.log (((7:ℕ):ℝ) - 1) ≤ 1.7920269 := by
    have h := lb6; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 7 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 1.9456659 1.9461510 1.7914825
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_7_3 : StarR1 3 7 3 := by
  have hnb := nb_3
  have hx : (1.9456659 : ℝ) ≤ Real.log (((7:ℕ):ℝ)) ∧ Real.log (((7:ℕ):ℝ)) ≤ 1.9461510 := by
    have h := lb7; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.7914825 : ℝ) ≤ Real.log (((7:ℕ):ℝ) - 1) ∧ Real.log (((7:ℕ):ℝ) - 1) ≤ 1.7920269 := by
    have h := lb6; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 7 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 1.9456659 1.9461510 1.7914825
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_8_1 : StarR1 3 8 1 := by
  have hnb := nb_3
  have hx : (2.0794411 : ℝ) ≤ Real.log (((8:ℕ):ℝ)) ∧ Real.log (((8:ℕ):ℝ)) ≤ 2.0794418 := by
    have h := lb8; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.9456659 : ℝ) ≤ Real.log (((8:ℕ):ℝ) - 1) ∧ Real.log (((8:ℕ):ℝ) - 1) ≤ 1.9461510 := by
    have h := lb7; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 8 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.0794411 2.0794418 1.9456659
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_8_2 : StarR1 3 8 2 := by
  have hnb := nb_3
  have hx : (2.0794411 : ℝ) ≤ Real.log (((8:ℕ):ℝ)) ∧ Real.log (((8:ℕ):ℝ)) ≤ 2.0794418 := by
    have h := lb8; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.9456659 : ℝ) ≤ Real.log (((8:ℕ):ℝ) - 1) ∧ Real.log (((8:ℕ):ℝ) - 1) ≤ 1.9461510 := by
    have h := lb7; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 8 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.0794411 2.0794418 1.9456659
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_8_3 : StarR1 3 8 3 := by
  have hnb := nb_3
  have hx : (2.0794411 : ℝ) ≤ Real.log (((8:ℕ):ℝ)) ∧ Real.log (((8:ℕ):ℝ)) ≤ 2.0794418 := by
    have h := lb8; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (1.9456659 : ℝ) ≤ Real.log (((8:ℕ):ℝ) - 1) ∧ Real.log (((8:ℕ):ℝ) - 1) ≤ 1.9461510 := by
    have h := lb7; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 8 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.0794411 2.0794418 1.9456659
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_9_1 : StarR1 3 9 1 := by
  have hnb := nb_3
  have hx : (2.1966710 : ℝ) ≤ Real.log (((9:ℕ):ℝ)) ∧ Real.log (((9:ℕ):ℝ)) ≤ 2.1977592 := by
    have h := lb9; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.0794411 : ℝ) ≤ Real.log (((9:ℕ):ℝ) - 1) ∧ Real.log (((9:ℕ):ℝ) - 1) ≤ 2.0794418 := by
    have h := lb8; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 9 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.1966710 2.1977592 2.0794411
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_9_2 : StarR1 3 9 2 := by
  have hnb := nb_3
  have hx : (2.1966710 : ℝ) ≤ Real.log (((9:ℕ):ℝ)) ∧ Real.log (((9:ℕ):ℝ)) ≤ 2.1977592 := by
    have h := lb9; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.0794411 : ℝ) ≤ Real.log (((9:ℕ):ℝ) - 1) ∧ Real.log (((9:ℕ):ℝ) - 1) ≤ 2.0794418 := by
    have h := lb8; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 9 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.1966710 2.1977592 2.0794411
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_9_3 : StarR1 3 9 3 := by
  have hnb := nb_3
  have hx : (2.1966710 : ℝ) ≤ Real.log (((9:ℕ):ℝ)) ∧ Real.log (((9:ℕ):ℝ)) ≤ 2.1977592 := by
    have h := lb9; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.0794411 : ℝ) ≤ Real.log (((9:ℕ):ℝ) - 1) ∧ Real.log (((9:ℕ):ℝ) - 1) ≤ 2.0794418 := by
    have h := lb8; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 9 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.1966710 2.1977592 2.0794411
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_10_1 : StarR1 3 10 1 := by
  have hnb := nb_3
  have hx : (2.3024899 : ℝ) ≤ Real.log (((10:ℕ):ℝ)) ∧ Real.log (((10:ℕ):ℝ)) ≤ 2.3026786 := by
    have h := lb10; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.1966710 : ℝ) ≤ Real.log (((10:ℕ):ℝ) - 1) ∧ Real.log (((10:ℕ):ℝ) - 1) ≤ 2.1977592 := by
    have h := lb9; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 10 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.3024899 2.3026786 2.1966710
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_10_2 : StarR1 3 10 2 := by
  have hnb := nb_3
  have hx : (2.3024899 : ℝ) ≤ Real.log (((10:ℕ):ℝ)) ∧ Real.log (((10:ℕ):ℝ)) ≤ 2.3026786 := by
    have h := lb10; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.1966710 : ℝ) ≤ Real.log (((10:ℕ):ℝ) - 1) ∧ Real.log (((10:ℕ):ℝ) - 1) ≤ 2.1977592 := by
    have h := lb9; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 10 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.3024899 2.3026786 2.1966710
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_10_3 : StarR1 3 10 3 := by
  have hnb := nb_3
  have hx : (2.3024899 : ℝ) ≤ Real.log (((10:ℕ):ℝ)) ∧ Real.log (((10:ℕ):ℝ)) ≤ 2.3026786 := by
    have h := lb10; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.1966710 : ℝ) ≤ Real.log (((10:ℕ):ℝ) - 1) ∧ Real.log (((10:ℕ):ℝ) - 1) ≤ 2.1977592 := by
    have h := lb9; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 10 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.3024899 2.3026786 2.1966710
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_11_1 : StarR1 3 11 1 := by
  have hnb := nb_3
  have hx : (2.3976919 : ℝ) ≤ Real.log (((11:ℕ):ℝ)) ∧ Real.log (((11:ℕ):ℝ)) ≤ 2.3980931 := by
    have h := lb11; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.3024899 : ℝ) ≤ Real.log (((11:ℕ):ℝ) - 1) ∧ Real.log (((11:ℕ):ℝ) - 1) ≤ 2.3026786 := by
    have h := lb10; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 11 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.3976919 2.3980931 2.3024899
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_11_2 : StarR1 3 11 2 := by
  have hnb := nb_3
  have hx : (2.3976919 : ℝ) ≤ Real.log (((11:ℕ):ℝ)) ∧ Real.log (((11:ℕ):ℝ)) ≤ 2.3980931 := by
    have h := lb11; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.3024899 : ℝ) ≤ Real.log (((11:ℕ):ℝ) - 1) ∧ Real.log (((11:ℕ):ℝ) - 1) ≤ 2.3026786 := by
    have h := lb10; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 11 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.3976919 2.3980931 2.3024899
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_11_3 : StarR1 3 11 3 := by
  have hnb := nb_3
  have hx : (2.3976919 : ℝ) ≤ Real.log (((11:ℕ):ℝ)) ∧ Real.log (((11:ℕ):ℝ)) ≤ 2.3980931 := by
    have h := lb11; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.3024899 : ℝ) ≤ Real.log (((11:ℕ):ℝ) - 1) ∧ Real.log (((11:ℕ):ℝ) - 1) ≤ 2.3026786 := by
    have h := lb10; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 11 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.3976919 2.3980931 2.3024899
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_12_1 : StarR1 3 12 1 := by
  have hnb := nb_3
  have hx : (2.4846296 : ℝ) ≤ Real.log (((12:ℕ):ℝ)) ∧ Real.log (((12:ℕ):ℝ)) ≤ 2.4851741 := by
    have h := lb12; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.3976919 : ℝ) ≤ Real.log (((12:ℕ):ℝ) - 1) ∧ Real.log (((12:ℕ):ℝ) - 1) ≤ 2.3980931 := by
    have h := lb11; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 12 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.4846296 2.4851741 2.3976919
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_12_2 : StarR1 3 12 2 := by
  have hnb := nb_3
  have hx : (2.4846296 : ℝ) ≤ Real.log (((12:ℕ):ℝ)) ∧ Real.log (((12:ℕ):ℝ)) ≤ 2.4851741 := by
    have h := lb12; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.3976919 : ℝ) ≤ Real.log (((12:ℕ):ℝ) - 1) ∧ Real.log (((12:ℕ):ℝ) - 1) ≤ 2.3980931 := by
    have h := lb11; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 12 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.4846296 2.4851741 2.3976919
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_12_3 : StarR1 3 12 3 := by
  have hnb := nb_3
  have hx : (2.4846296 : ℝ) ≤ Real.log (((12:ℕ):ℝ)) ∧ Real.log (((12:ℕ):ℝ)) ≤ 2.4851741 := by
    have h := lb12; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.3976919 : ℝ) ≤ Real.log (((12:ℕ):ℝ) - 1) ∧ Real.log (((12:ℕ):ℝ) - 1) ≤ 2.3980931 := by
    have h := lb11; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 12 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.4846296 2.4851741 2.3976919
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_13_1 : StarR1 3 13 1 := by
  have hnb := nb_3
  have hx : (2.5646797 : ℝ) ≤ Real.log (((13:ℕ):ℝ)) ∧ Real.log (((13:ℕ):ℝ)) ≤ 2.5652125 := by
    have h := lb13; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.4846296 : ℝ) ≤ Real.log (((13:ℕ):ℝ) - 1) ∧ Real.log (((13:ℕ):ℝ) - 1) ≤ 2.4851741 := by
    have h := lb12; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 13 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.5646797 2.5652125 2.4846296
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_13_2 : StarR1 3 13 2 := by
  have hnb := nb_3
  have hx : (2.5646797 : ℝ) ≤ Real.log (((13:ℕ):ℝ)) ∧ Real.log (((13:ℕ):ℝ)) ≤ 2.5652125 := by
    have h := lb13; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.4846296 : ℝ) ≤ Real.log (((13:ℕ):ℝ) - 1) ∧ Real.log (((13:ℕ):ℝ) - 1) ≤ 2.4851741 := by
    have h := lb12; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 13 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.5646797 2.5652125 2.4846296
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_13_3 : StarR1 3 13 3 := by
  have hnb := nb_3
  have hx : (2.5646797 : ℝ) ≤ Real.log (((13:ℕ):ℝ)) ∧ Real.log (((13:ℕ):ℝ)) ≤ 2.5652125 := by
    have h := lb13; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.4846296 : ℝ) ≤ Real.log (((13:ℕ):ℝ) - 1) ∧ Real.log (((13:ℕ):ℝ) - 1) ≤ 2.4851741 := by
    have h := lb12; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 13 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.5646797 2.5652125 2.4846296
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_14_1 : StarR1 3 14 1 := by
  have hnb := nb_3
  have hx : (2.6388128 : ℝ) ≤ Real.log (((14:ℕ):ℝ)) ∧ Real.log (((14:ℕ):ℝ)) ≤ 2.6392984 := by
    have h := lb14; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.5646797 : ℝ) ≤ Real.log (((14:ℕ):ℝ) - 1) ∧ Real.log (((14:ℕ):ℝ) - 1) ≤ 2.5652125 := by
    have h := lb13; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 14 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.6388128 2.6392984 2.5646797
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_14_2 : StarR1 3 14 2 := by
  have hnb := nb_3
  have hx : (2.6388128 : ℝ) ≤ Real.log (((14:ℕ):ℝ)) ∧ Real.log (((14:ℕ):ℝ)) ≤ 2.6392984 := by
    have h := lb14; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.5646797 : ℝ) ≤ Real.log (((14:ℕ):ℝ) - 1) ∧ Real.log (((14:ℕ):ℝ) - 1) ≤ 2.5652125 := by
    have h := lb13; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 14 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.6388128 2.6392984 2.5646797
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_14_3 : StarR1 3 14 3 := by
  have hnb := nb_3
  have hx : (2.6388128 : ℝ) ≤ Real.log (((14:ℕ):ℝ)) ∧ Real.log (((14:ℕ):ℝ)) ≤ 2.6392984 := by
    have h := lb14; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.5646797 : ℝ) ≤ Real.log (((14:ℕ):ℝ) - 1) ∧ Real.log (((14:ℕ):ℝ) - 1) ≤ 2.5652125 := by
    have h := lb13; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 14 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.6388128 2.6392984 2.5646797
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_15_1 : StarR1 3 15 1 := by
  have hnb := nb_3
  have hx : (2.7076784 : ℝ) ≤ Real.log (((15:ℕ):ℝ)) ∧ Real.log (((15:ℕ):ℝ)) ≤ 2.7084109 := by
    have h := lb15; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.6388128 : ℝ) ≤ Real.log (((15:ℕ):ℝ) - 1) ∧ Real.log (((15:ℕ):ℝ) - 1) ≤ 2.6392984 := by
    have h := lb14; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 15 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.7076784 2.7084109 2.6388128
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_15_2 : StarR1 3 15 2 := by
  have hnb := nb_3
  have hx : (2.7076784 : ℝ) ≤ Real.log (((15:ℕ):ℝ)) ∧ Real.log (((15:ℕ):ℝ)) ≤ 2.7084109 := by
    have h := lb15; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.6388128 : ℝ) ≤ Real.log (((15:ℕ):ℝ) - 1) ∧ Real.log (((15:ℕ):ℝ) - 1) ≤ 2.6392984 := by
    have h := lb14; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 15 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.7076784 2.7084109 2.6388128
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_15_3 : StarR1 3 15 3 := by
  have hnb := nb_3
  have hx : (2.7076784 : ℝ) ≤ Real.log (((15:ℕ):ℝ)) ∧ Real.log (((15:ℕ):ℝ)) ≤ 2.7084109 := by
    have h := lb15; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.6388128 : ℝ) ≤ Real.log (((15:ℕ):ℝ) - 1) ∧ Real.log (((15:ℕ):ℝ) - 1) ≤ 2.6392984 := by
    have h := lb14; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 15 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.7076784 2.7084109 2.6388128
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_16_1 : StarR1 3 16 1 := by
  have hnb := nb_3
  have hx : (2.7725882 : ℝ) ≤ Real.log (((16:ℕ):ℝ)) ∧ Real.log (((16:ℕ):ℝ)) ≤ 2.7725890 := by
    have h := lb16; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.7076784 : ℝ) ≤ Real.log (((16:ℕ):ℝ) - 1) ∧ Real.log (((16:ℕ):ℝ) - 1) ≤ 2.7084109 := by
    have h := lb15; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 16 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.7725882 2.7725890 2.7076784
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_16_2 : StarR1 3 16 2 := by
  have hnb := nb_3
  have hx : (2.7725882 : ℝ) ≤ Real.log (((16:ℕ):ℝ)) ∧ Real.log (((16:ℕ):ℝ)) ≤ 2.7725890 := by
    have h := lb16; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.7076784 : ℝ) ≤ Real.log (((16:ℕ):ℝ) - 1) ∧ Real.log (((16:ℕ):ℝ) - 1) ≤ 2.7084109 := by
    have h := lb15; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 16 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.7725882 2.7725890 2.7076784
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_16_3 : StarR1 3 16 3 := by
  have hnb := nb_3
  have hx : (2.7725882 : ℝ) ≤ Real.log (((16:ℕ):ℝ)) ∧ Real.log (((16:ℕ):ℝ)) ≤ 2.7725890 := by
    have h := lb16; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.7076784 : ℝ) ≤ Real.log (((16:ℕ):ℝ) - 1) ∧ Real.log (((16:ℕ):ℝ) - 1) ≤ 2.7084109 := by
    have h := lb15; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 16 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.7725882 2.7725890 2.7076784
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_17_1 : StarR1 3 17 1 := by
  have hnb := nb_3
  have hx : (2.8329332 : ℝ) ≤ Real.log (((17:ℕ):ℝ)) ∧ Real.log (((17:ℕ):ℝ)) ≤ 2.8334839 := by
    have h := lb17; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.7725882 : ℝ) ≤ Real.log (((17:ℕ):ℝ) - 1) ∧ Real.log (((17:ℕ):ℝ) - 1) ≤ 2.7725890 := by
    have h := lb16; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 17 1 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.8329332 2.8334839 2.7725882
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_17_2 : StarR1 3 17 2 := by
  have hnb := nb_3
  have hx : (2.8329332 : ℝ) ≤ Real.log (((17:ℕ):ℝ)) ∧ Real.log (((17:ℕ):ℝ)) ≤ 2.8334839 := by
    have h := lb17; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.7725882 : ℝ) ≤ Real.log (((17:ℕ):ℝ) - 1) ∧ Real.log (((17:ℕ):ℝ) - 1) ≤ 2.7725890 := by
    have h := lb16; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 17 2 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.8329332 2.8334839 2.7725882
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem sr1_3_17_3 : StarR1 3 17 3 := by
  have hnb := nb_3
  have hx : (2.8329332 : ℝ) ≤ Real.log (((17:ℕ):ℝ)) ∧ Real.log (((17:ℕ):ℝ)) ≤ 2.8334839 := by
    have h := lb17; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hxp : (2.7725882 : ℝ) ≤ Real.log (((17:ℕ):ℝ) - 1) ∧ Real.log (((17:ℕ):ℝ) - 1) ≤ 2.7725890 := by
    have h := lb16; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact SR1_of_bounds 3 17 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.8329332 2.8334839 2.7725882
    (by norm_num) (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx hxp.1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_18 : GA 3 18 3 := by
  have hnb := nb_3
  have hx : (2.8898181 : ℝ) ≤ Real.log (((18:ℕ):ℝ)) ∧ Real.log (((18:ℕ):ℝ)) ≤ 2.8909064 := by
    have h := lb18; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 18 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.8898181 2.8909064
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_19 : GA 3 19 3 := by
  have hnb := nb_3
  have hx : (2.9441125 : ℝ) ≤ Real.log (((19:ℕ):ℝ)) ∧ Real.log (((19:ℕ):ℝ)) ≤ 2.9447551 := by
    have h := lb19; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 19 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.9441125 2.9447551
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_20 : GA 3 20 3 := by
  have hnb := nb_3
  have hx : (2.9956370 : ℝ) ≤ Real.log (((20:ℕ):ℝ)) ∧ Real.log (((20:ℕ):ℝ)) ≤ 2.9958258 := by
    have h := lb20; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 20 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 2.9956370 2.9958258
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_21 : GA 3 21 3 := by
  have hnb := nb_3
  have hx : (3.0440013 : ℝ) ≤ Real.log (((21:ℕ):ℝ)) ∧ Real.log (((21:ℕ):ℝ)) ≤ 3.0450307 := by
    have h := lb21; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 21 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.0440013 3.0450307
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_22 : GA 3 22 3 := by
  have hnb := nb_3
  have hx : (3.0908388 : ℝ) ≤ Real.log (((22:ℕ):ℝ)) ∧ Real.log (((22:ℕ):ℝ)) ≤ 3.0912405 := by
    have h := lb22; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 22 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.0908388 3.0912405
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_23 : GA 3 23 3 := by
  have hnb := nb_3
  have hx : (3.1352528 : ℝ) ≤ Real.log (((23:ℕ):ℝ)) ∧ Real.log (((23:ℕ):ℝ)) ≤ 3.1357280 := by
    have h := lb23; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 23 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.1352528 3.1357280
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_24 : GA 3 24 3 := by
  have hnb := nb_3
  have hx : (3.1777767 : ℝ) ≤ Real.log (((24:ℕ):ℝ)) ∧ Real.log (((24:ℕ):ℝ)) ≤ 3.1783213 := by
    have h := lb24; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 24 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.1777767 3.1783213
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_25 : GA 3 25 3 := by
  have hnb := nb_3
  have hx : (3.2186858 : ℝ) ≤ Real.log (((25:ℕ):ℝ)) ∧ Real.log (((25:ℕ):ℝ)) ≤ 3.2190626 := by
    have h := lb25; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 25 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.2186858 3.2190626
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_26 : GA 3 26 3 := by
  have hnb := nb_3
  have hx : (3.2578266 : ℝ) ≤ Real.log (((26:ℕ):ℝ)) ∧ Real.log (((26:ℕ):ℝ)) ≤ 3.2583599 := by
    have h := lb26; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 26 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.2578266 3.2583599
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_27 : GA 3 27 3 := by
  have hnb := nb_3
  have hx : (3.2950066 : ℝ) ≤ Real.log (((27:ℕ):ℝ)) ∧ Real.log (((27:ℕ):ℝ)) ≤ 3.2966387 := by
    have h := lb27; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 27 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.2950066 3.2966387
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_28 : GA 3 28 3 := by
  have hnb := nb_3
  have hx : (3.3319599 : ℝ) ≤ Real.log (((28:ℕ):ℝ)) ∧ Real.log (((28:ℕ):ℝ)) ≤ 3.3324456 := by
    have h := lb28; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 28 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.3319599 3.3324456
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_29 : GA 3 29 3 := by
  have hnb := nb_3
  have hx : (3.3669871 : ℝ) ≤ Real.log (((29:ℕ):ℝ)) ∧ Real.log (((29:ℕ):ℝ)) ≤ 3.3675972 := by
    have h := lb29; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 29 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.3669871 3.3675972
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_30 : GA 3 30 3 := by
  have hnb := nb_3
  have hx : (3.4008255 : ℝ) ≤ Real.log (((30:ℕ):ℝ)) ∧ Real.log (((30:ℕ):ℝ)) ≤ 3.4015581 := by
    have h := lb30; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 30 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.4008255 3.4015581
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_31 : GA 3 31 3 := by
  have hnb := nb_3
  have hx : (3.4338006 : ℝ) ≤ Real.log (((31:ℕ):ℝ)) ∧ Real.log (((31:ℕ):ℝ)) ≤ 3.4341681 := by
    have h := lb31; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 31 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.4338006 3.4341681
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_32 : GA 3 32 3 := by
  have hnb := nb_3
  have hx : (3.4657353 : ℝ) ≤ Real.log (((32:ℕ):ℝ)) ∧ Real.log (((32:ℕ):ℝ)) ≤ 3.4657362 := by
    have h := lb32; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 32 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.4657353 3.4657362
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_33 : GA 3 33 3 := by
  have hnb := nb_3
  have hx : (3.4960273 : ℝ) ≤ Real.log (((33:ℕ):ℝ)) ∧ Real.log (((33:ℕ):ℝ)) ≤ 3.4969728 := by
    have h := lb33; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 33 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.4960273 3.4969728
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_34 : GA 3 34 3 := by
  have hnb := nb_3
  have hx : (3.5260801 : ℝ) ≤ Real.log (((34:ℕ):ℝ)) ∧ Real.log (((34:ℕ):ℝ)) ≤ 3.5266313 := by
    have h := lb34; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 34 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.5260801 3.5266313
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_35 : GA 3 35 3 := by
  have hnb := nb_3
  have hx : (3.5550087 : ℝ) ≤ Real.log (((35:ℕ):ℝ)) ∧ Real.log (((35:ℕ):ℝ)) ≤ 3.5556824 := by
    have h := lb35; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 35 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.5550087 3.5556824
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_36 : GA 3 36 3 := by
  have hnb := nb_3
  have hx : (3.5829652 : ℝ) ≤ Real.log (((36:ℕ):ℝ)) ∧ Real.log (((36:ℕ):ℝ)) ≤ 3.5840536 := by
    have h := lb36; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 36 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.5829652 3.5840536
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_37 : GA 3 37 3 := by
  have hnb := nb_3
  have hx : (3.6104774 : ℝ) ≤ Real.log (((37:ℕ):ℝ)) ∧ Real.log (((37:ℕ):ℝ)) ≤ 3.6113436 := by
    have h := lb37; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 37 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.6104774 3.6113436
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_38 : GA 3 38 3 := by
  have hnb := nb_3
  have hx : (3.6372594 : ℝ) ≤ Real.log (((38:ℕ):ℝ)) ∧ Real.log (((38:ℕ):ℝ)) ≤ 3.6379025 := by
    have h := lb38; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 38 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.6372594 3.6379025
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_39 : GA 3 39 3 := by
  have hnb := nb_3
  have hx : (3.6630151 : ℝ) ≤ Real.log (((39:ℕ):ℝ)) ∧ Real.log (((39:ℕ):ℝ)) ≤ 3.6640922 := by
    have h := lb39; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 39 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.6630151 3.6640922
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_40 : GA 3 40 3 := by
  have hnb := nb_3
  have hx : (3.6887841 : ℝ) ≤ Real.log (((40:ℕ):ℝ)) ∧ Real.log (((40:ℕ):ℝ)) ≤ 3.6889730 := by
    have h := lb40; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 40 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.6887841 3.6889730
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_41 : GA 3 41 3 := by
  have hnb := nb_3
  have hx : (3.7132636 : ℝ) ≤ Real.log (((41:ℕ):ℝ)) ∧ Real.log (((41:ℕ):ℝ)) ≤ 3.7138732 := by
    have h := lb41; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 41 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.7132636 3.7138732
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_42 : GA 3 42 3 := by
  have hnb := nb_3
  have hx : (3.7371484 : ℝ) ≤ Real.log (((42:ℕ):ℝ)) ∧ Real.log (((42:ℕ):ℝ)) ≤ 3.7381779 := by
    have h := lb42; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 42 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.7371484 3.7381779
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_43 : GA 3 43 3 := by
  have hnb := nb_3
  have hx : (3.7608375 : ℝ) ≤ Real.log (((43:ℕ):ℝ)) ∧ Real.log (((43:ℕ):ℝ)) ≤ 3.7615535 := by
    have h := lb43; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 43 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.7608375 3.7615535
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_44 : GA 3 44 3 := by
  have hnb := nb_3
  have hx : (3.7839859 : ℝ) ≤ Real.log (((44:ℕ):ℝ)) ∧ Real.log (((44:ℕ):ℝ)) ≤ 3.7843877 := by
    have h := lb44; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 44 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.7839859 3.7843877
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_3_45 : GA 3 45 3 := by
  have hnb := nb_3
  have hx : (3.8060140 : ℝ) ≤ Real.log (((45:ℕ):ℝ)) ∧ Real.log (((45:ℕ):ℝ)) ≤ 3.8072904 := by
    have h := lb45; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 3 45 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 3.8060140 3.8072904
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem nb_4 : ((1.6093430 : ℝ) ≤ Real.log ((((4 : ℕ) : ℝ)) + 1) ∧ Real.log ((((4 : ℕ) : ℝ)) + 1) ≤ 1.6095312)
    ∧ ((1.3862940 : ℝ) ≤ Real.log (((4 : ℕ) : ℝ)) ∧ Real.log (((4 : ℕ) : ℝ)) ≤ 1.3862946) := by
  have h1 := lb5
  have h2 := lb4
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem gan_4_6 : GA 4 6 4 := by
  have hnb := nb_4
  have hx : (1.7914825 : ℝ) ≤ Real.log (((6:ℕ):ℝ)) ∧ Real.log (((6:ℕ):ℝ)) ≤ 1.7920269 := by
    have h := lb6; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 6 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 1.7914825 1.7920269
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_7 : GA 4 7 4 := by
  have hnb := nb_4
  have hx : (1.9456659 : ℝ) ≤ Real.log (((7:ℕ):ℝ)) ∧ Real.log (((7:ℕ):ℝ)) ≤ 1.9461510 := by
    have h := lb7; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 7 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 1.9456659 1.9461510
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_8 : GA 4 8 4 := by
  have hnb := nb_4
  have hx : (2.0794411 : ℝ) ≤ Real.log (((8:ℕ):ℝ)) ∧ Real.log (((8:ℕ):ℝ)) ≤ 2.0794418 := by
    have h := lb8; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 8 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 2.0794411 2.0794418
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_9 : GA 4 9 4 := by
  have hnb := nb_4
  have hx : (2.1966710 : ℝ) ≤ Real.log (((9:ℕ):ℝ)) ∧ Real.log (((9:ℕ):ℝ)) ≤ 2.1977592 := by
    have h := lb9; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 9 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 2.1966710 2.1977592
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_10 : GA 4 10 4 := by
  have hnb := nb_4
  have hx : (2.3024899 : ℝ) ≤ Real.log (((10:ℕ):ℝ)) ∧ Real.log (((10:ℕ):ℝ)) ≤ 2.3026786 := by
    have h := lb10; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 10 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 2.3024899 2.3026786
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_11 : GA 4 11 4 := by
  have hnb := nb_4
  have hx : (2.3976919 : ℝ) ≤ Real.log (((11:ℕ):ℝ)) ∧ Real.log (((11:ℕ):ℝ)) ≤ 2.3980931 := by
    have h := lb11; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 11 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 2.3976919 2.3980931
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_12 : GA 4 12 4 := by
  have hnb := nb_4
  have hx : (2.4846296 : ℝ) ≤ Real.log (((12:ℕ):ℝ)) ∧ Real.log (((12:ℕ):ℝ)) ≤ 2.4851741 := by
    have h := lb12; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 12 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 2.4846296 2.4851741
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_13 : GA 4 13 4 := by
  have hnb := nb_4
  have hx : (2.5646797 : ℝ) ≤ Real.log (((13:ℕ):ℝ)) ∧ Real.log (((13:ℕ):ℝ)) ≤ 2.5652125 := by
    have h := lb13; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 13 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 2.5646797 2.5652125
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_14 : GA 4 14 4 := by
  have hnb := nb_4
  have hx : (2.6388128 : ℝ) ≤ Real.log (((14:ℕ):ℝ)) ∧ Real.log (((14:ℕ):ℝ)) ≤ 2.6392984 := by
    have h := lb14; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 14 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 2.6388128 2.6392984
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_15 : GA 4 15 4 := by
  have hnb := nb_4
  have hx : (2.7076784 : ℝ) ≤ Real.log (((15:ℕ):ℝ)) ∧ Real.log (((15:ℕ):ℝ)) ≤ 2.7084109 := by
    have h := lb15; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 15 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 2.7076784 2.7084109
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_16 : GA 4 16 4 := by
  have hnb := nb_4
  have hx : (2.7725882 : ℝ) ≤ Real.log (((16:ℕ):ℝ)) ∧ Real.log (((16:ℕ):ℝ)) ≤ 2.7725890 := by
    have h := lb16; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 16 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 2.7725882 2.7725890
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem gan_4_17 : GA 4 17 4 := by
  have hnb := nb_4
  have hx : (2.8329332 : ℝ) ≤ Real.log (((17:ℕ):ℝ)) ∧ Real.log (((17:ℕ):ℝ)) ≤ 2.8334839 := by
    have h := lb17; push_cast; norm_num at h ⊢; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  exact GAn_of_bounds 4 17 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 2.8329332 2.8334839
    (by norm_num) (by norm_num) hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem ga1_3 (S : ℕ) (hS : 3 + 2 ≤ S) : GA 3 S 1 := by
  have hnb := nb_3
  have hx : (1.6093430 : ℝ) ≤ Real.log S := by
    have h := lb5
    have hS' : (5 : ℝ) ≤ S := by exact_mod_cast hS
    have := Real.log_le_log (by norm_num) hS'
    norm_num at h; linarith [h.1]
  exact GA1_of_bounds 3 S 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 1.6093430
    (by norm_num) hS hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem ga1_4 (S : ℕ) (hS : 4 + 2 ≤ S) : GA 4 S 1 := by
  have hnb := nb_4
  have hx : (1.7914825 : ℝ) ≤ Real.log S := by
    have h := lb6
    have hS' : (6 : ℝ) ≤ S := by exact_mod_cast hS
    have := Real.log_le_log (by norm_num) hS'
    norm_num at h; linarith [h.1]
  exact GA1_of_bounds 4 S 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 1.7914825
    (by norm_num) hS hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem nb_5 : ((1.7914825 : ℝ) ≤ Real.log ((((5 : ℕ) : ℝ)) + 1) ∧ Real.log ((((5 : ℕ) : ℝ)) + 1) ≤ 1.7920269)
    ∧ ((1.6093430 : ℝ) ≤ Real.log (((5 : ℕ) : ℝ)) ∧ Real.log (((5 : ℕ) : ℝ)) ≤ 1.6095312) := by
  have h1 := lb6
  have h2 := lb5
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem ga1_5 (S : ℕ) (hS : 5 + 2 ≤ S) : GA 5 S 1 := by
  have hnb := nb_5
  have hx : (1.9456659 : ℝ) ≤ Real.log S := by
    have h := lb7
    have hS' : (7 : ℝ) ≤ S := by exact_mod_cast hS
    have := Real.log_le_log (by norm_num) hS'
    norm_num at h; linarith [h.1]
  exact GA1_of_bounds 5 S 1.7914825 1.7920269 1.6093430 1.6095312 0.6931471 0.6931472 1.9456659
    (by norm_num) hS hnb.1 hnb.2 lb2 hx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem wqp_3 : (0.6931471 * 1.0983356 * 3) ≤ Wf 3 ∧ Qf 3 ≤ (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) + 1.3862946 * (1.0988795 - 0.6931471)) ∧ Pf 3 ≤ (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) * 1.3862946 + 1.3862946 * (1.0988795 - 0.6931471) * (1.3862946 + 1)) ∧ 0 ≤ Qf 3 ∧ 0 ≤ Pf 3 := by
  have h := WQP_bounds 3 1.3862940 1.3862946 1.0983356 1.0988795 0.6931471 0.6931472 (by norm_num)
    nb_3.1 nb_3.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_3_46_46 (S : ℕ) (h1 : 46 ≤ S) (h2 : S ≤ 46) : Yq 3 S := by
  have hw := wqp_3
  have hnb := nb_3
  have hya : (3.8283997 : ℝ) - 1.3862946 ≤ Real.log ((46:ℕ):ℝ) - Real.log (((3:ℕ):ℝ) + 1) := by
    have h := lb46; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 3 S 46 46 (0.6931471 * 1.0983356 * 3) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) + 1.3862946 * (1.0988795 - 0.6931471)) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) * 1.3862946 + 1.3862946 * (1.0988795 - 0.6931471) * (1.3862946 + 1)) 1.3862940 (3.8283997 - 1.3862946) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_3_47_48 (S : ℕ) (h1 : 47 ≤ S) (h2 : S ≤ 48) : Yq 3 S := by
  have hw := wqp_3
  have hnb := nb_3
  have hya : (3.8498880 : ℝ) - 1.3862946 ≤ Real.log ((47:ℕ):ℝ) - Real.log (((3:ℕ):ℝ) + 1) := by
    have h := lb47; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 3 S 47 48 (0.6931471 * 1.0983356 * 3) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) + 1.3862946 * (1.0988795 - 0.6931471)) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) * 1.3862946 + 1.3862946 * (1.0988795 - 0.6931471) * (1.3862946 + 1)) 1.3862940 (3.8498880 - 1.3862946) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_3_48_51 (S : ℕ) (h1 : 48 ≤ S) (h2 : S ≤ 51) : Yq 3 S := by
  have hw := wqp_3
  have hnb := nb_3
  have hya : (3.8709238 : ℝ) - 1.3862946 ≤ Real.log ((48:ℕ):ℝ) - Real.log (((3:ℕ):ℝ) + 1) := by
    have h := lb48; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 3 S 48 51 (0.6931471 * 1.0983356 * 3) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) + 1.3862946 * (1.0988795 - 0.6931471)) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) * 1.3862946 + 1.3862946 * (1.0988795 - 0.6931471) * (1.3862946 + 1)) 1.3862940 (3.8709238 - 1.3862946) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_3_51_59 (S : ℕ) (h1 : 51 ≤ S) (h2 : S ≤ 59) : Yq 3 S := by
  have hw := wqp_3
  have hnb := nb_3
  have hya : (3.9312686 : ℝ) - 1.3862946 ≤ Real.log ((51:ℕ):ℝ) - Real.log (((3:ℕ):ℝ) + 1) := by
    have h := lb51; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 3 S 51 59 (0.6931471 * 1.0983356 * 3) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) + 1.3862946 * (1.0988795 - 0.6931471)) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) * 1.3862946 + 1.3862946 * (1.0988795 - 0.6931471) * (1.3862946 + 1)) 1.3862940 (3.9312686 - 1.3862946) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_3_59_92 (S : ℕ) (h1 : 59 ≤ S) (h2 : S ≤ 92) : Yq 3 S := by
  have hw := wqp_3
  have hnb := nb_3
  have hya : (4.0771968 : ℝ) - 1.3862946 ≤ Real.log ((59:ℕ):ℝ) - Real.log (((3:ℕ):ℝ) + 1) := by
    have h := lb59; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 3 S 59 92 (0.6931471 * 1.0983356 * 3) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) + 1.3862946 * (1.0988795 - 0.6931471)) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) * 1.3862946 + 1.3862946 * (1.0988795 - 0.6931471) * (1.3862946 + 1)) 1.3862940 (4.0771968 - 1.3862946) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_3_tail (S : ℕ) (hS : 92 ≤ S) : Yq 3 S := by
  have hw := wqp_3
  have hnb := nb_3
  have hya : (4.5215468 : ℝ) - 1.3862946 ≤ Real.log ((92:ℕ):ℝ) - Real.log (((3:ℕ):ℝ) + 1) := by
    have h := lb92; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 3 S 92 (0.6931471 * 1.0983356 * 3) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) + 1.3862946 * (1.0988795 - 0.6931471)) (0.6931472 * (((3:ℝ) + 2) / ((3:ℝ) + 1)) * 1.3862946 + 1.3862946 * (1.0988795 - 0.6931471) * (1.3862946 + 1)) 1.3862940 (4.5215468 - 1.3862946) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_3_all (S : ℕ) (hS : 46 ≤ S) : Yq 3 S := by
  have hcov : (46 ≤ S ∧ S ≤ 46) ∨ (47 ≤ S ∧ S ≤ 48) ∨ (48 ≤ S ∧ S ≤ 51) ∨ (51 ≤ S ∧ S ≤ 59) ∨ (59 ≤ S ∧ S ≤ 92) ∨ 92 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h
  · exact y_3_46_46 S h.1 h.2
  · exact y_3_47_48 S h.1 h.2
  · exact y_3_48_51 S h.1 h.2
  · exact y_3_51_59 S h.1 h.2
  · exact y_3_59_92 S h.1 h.2
  · exact y_3_tail S h


theorem wqp_4 : (0.6931471 * 1.3862940 * 4) ≤ Wf 4 ∧ Qf 4 ≤ (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) + 1.6095312 * (1.3862946 - 0.6931471)) ∧ Pf 4 ≤ (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) * 1.6095312 + 1.6095312 * (1.3862946 - 0.6931471) * (1.6095312 + 1)) ∧ 0 ≤ Qf 4 ∧ 0 ≤ Pf 4 := by
  have h := WQP_bounds 4 1.6093430 1.6095312 1.3862940 1.3862946 0.6931471 0.6931472 (by norm_num)
    nb_4.1 nb_4.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_4_18_18 (S : ℕ) (h1 : 18 ≤ S) (h2 : S ≤ 18) : Yq 4 S := by
  have hw := wqp_4
  have hnb := nb_4
  have hya : (2.8898181 : ℝ) - 1.6095312 ≤ Real.log ((18:ℕ):ℝ) - Real.log (((4:ℕ):ℝ) + 1) := by
    have h := lb18; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 4 S 18 18 (0.6931471 * 1.3862940 * 4) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) + 1.6095312 * (1.3862946 - 0.6931471)) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) * 1.6095312 + 1.6095312 * (1.3862946 - 0.6931471) * (1.6095312 + 1)) 1.6093430 (2.8898181 - 1.6095312) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_4_19_19 (S : ℕ) (h1 : 19 ≤ S) (h2 : S ≤ 19) : Yq 4 S := by
  have hw := wqp_4
  have hnb := nb_4
  have hya : (2.9441125 : ℝ) - 1.6095312 ≤ Real.log ((19:ℕ):ℝ) - Real.log (((4:ℕ):ℝ) + 1) := by
    have h := lb19; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 4 S 19 19 (0.6931471 * 1.3862940 * 4) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) + 1.6095312 * (1.3862946 - 0.6931471)) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) * 1.6095312 + 1.6095312 * (1.3862946 - 0.6931471) * (1.6095312 + 1)) 1.6093430 (2.9441125 - 1.6095312) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_4_20_20 (S : ℕ) (h1 : 20 ≤ S) (h2 : S ≤ 20) : Yq 4 S := by
  have hw := wqp_4
  have hnb := nb_4
  have hya : (2.9956370 : ℝ) - 1.6095312 ≤ Real.log ((20:ℕ):ℝ) - Real.log (((4:ℕ):ℝ) + 1) := by
    have h := lb20; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 4 S 20 20 (0.6931471 * 1.3862940 * 4) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) + 1.6095312 * (1.3862946 - 0.6931471)) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) * 1.6095312 + 1.6095312 * (1.3862946 - 0.6931471) * (1.6095312 + 1)) 1.6093430 (2.9956370 - 1.6095312) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_4_21_22 (S : ℕ) (h1 : 21 ≤ S) (h2 : S ≤ 22) : Yq 4 S := by
  have hw := wqp_4
  have hnb := nb_4
  have hya : (3.0440013 : ℝ) - 1.6095312 ≤ Real.log ((21:ℕ):ℝ) - Real.log (((4:ℕ):ℝ) + 1) := by
    have h := lb21; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 4 S 21 22 (0.6931471 * 1.3862940 * 4) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) + 1.6095312 * (1.3862946 - 0.6931471)) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) * 1.6095312 + 1.6095312 * (1.3862946 - 0.6931471) * (1.6095312 + 1)) 1.6093430 (3.0440013 - 1.6095312) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_4_22_24 (S : ℕ) (h1 : 22 ≤ S) (h2 : S ≤ 24) : Yq 4 S := by
  have hw := wqp_4
  have hnb := nb_4
  have hya : (3.0908388 : ℝ) - 1.6095312 ≤ Real.log ((22:ℕ):ℝ) - Real.log (((4:ℕ):ℝ) + 1) := by
    have h := lb22; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 4 S 22 24 (0.6931471 * 1.3862940 * 4) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) + 1.6095312 * (1.3862946 - 0.6931471)) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) * 1.6095312 + 1.6095312 * (1.3862946 - 0.6931471) * (1.6095312 + 1)) 1.6093430 (3.0908388 - 1.6095312) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_4_24_27 (S : ℕ) (h1 : 24 ≤ S) (h2 : S ≤ 27) : Yq 4 S := by
  have hw := wqp_4
  have hnb := nb_4
  have hya : (3.1777767 : ℝ) - 1.6095312 ≤ Real.log ((24:ℕ):ℝ) - Real.log (((4:ℕ):ℝ) + 1) := by
    have h := lb24; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 4 S 24 27 (0.6931471 * 1.3862940 * 4) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) + 1.6095312 * (1.3862946 - 0.6931471)) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) * 1.6095312 + 1.6095312 * (1.3862946 - 0.6931471) * (1.6095312 + 1)) 1.6093430 (3.1777767 - 1.6095312) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_4_27_34 (S : ℕ) (h1 : 27 ≤ S) (h2 : S ≤ 34) : Yq 4 S := by
  have hw := wqp_4
  have hnb := nb_4
  have hya : (3.2950066 : ℝ) - 1.6095312 ≤ Real.log ((27:ℕ):ℝ) - Real.log (((4:ℕ):ℝ) + 1) := by
    have h := lb27; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 4 S 27 34 (0.6931471 * 1.3862940 * 4) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) + 1.6095312 * (1.3862946 - 0.6931471)) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) * 1.6095312 + 1.6095312 * (1.3862946 - 0.6931471) * (1.6095312 + 1)) 1.6093430 (3.2950066 - 1.6095312) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_4_34_61 (S : ℕ) (h1 : 34 ≤ S) (h2 : S ≤ 61) : Yq 4 S := by
  have hw := wqp_4
  have hnb := nb_4
  have hya : (3.5260801 : ℝ) - 1.6095312 ≤ Real.log ((34:ℕ):ℝ) - Real.log (((4:ℕ):ℝ) + 1) := by
    have h := lb34; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 4 S 34 61 (0.6931471 * 1.3862940 * 4) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) + 1.6095312 * (1.3862946 - 0.6931471)) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) * 1.6095312 + 1.6095312 * (1.3862946 - 0.6931471) * (1.6095312 + 1)) 1.6093430 (3.5260801 - 1.6095312) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_4_tail (S : ℕ) (hS : 61 ≤ S) : Yq 4 S := by
  have hw := wqp_4
  have hnb := nb_4
  have hya : (4.1105943 : ℝ) - 1.6095312 ≤ Real.log ((61:ℕ):ℝ) - Real.log (((4:ℕ):ℝ) + 1) := by
    have h := lb61; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 4 S 61 (0.6931471 * 1.3862940 * 4) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) + 1.6095312 * (1.3862946 - 0.6931471)) (0.6931472 * (((4:ℝ) + 2) / ((4:ℝ) + 1)) * 1.6095312 + 1.6095312 * (1.3862946 - 0.6931471) * (1.6095312 + 1)) 1.6093430 (4.1105943 - 1.6095312) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_4_all (S : ℕ) (hS : 18 ≤ S) : Yq 4 S := by
  have hcov : (18 ≤ S ∧ S ≤ 18) ∨ (19 ≤ S ∧ S ≤ 19) ∨ (20 ≤ S ∧ S ≤ 20) ∨ (21 ≤ S ∧ S ≤ 22) ∨ (22 ≤ S ∧ S ≤ 24) ∨ (24 ≤ S ∧ S ≤ 27) ∨ (27 ≤ S ∧ S ≤ 34) ∨ (34 ≤ S ∧ S ≤ 61) ∨ 61 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h | h | h | h
  · exact y_4_18_18 S h.1 h.2
  · exact y_4_19_19 S h.1 h.2
  · exact y_4_20_20 S h.1 h.2
  · exact y_4_21_22 S h.1 h.2
  · exact y_4_22_24 S h.1 h.2
  · exact y_4_24_27 S h.1 h.2
  · exact y_4_27_34 S h.1 h.2
  · exact y_4_34_61 S h.1 h.2
  · exact y_4_tail S h


theorem wqp_5 : (0.6931471 * 1.6093430 * 5) ≤ Wf 5 ∧ Qf 5 ≤ (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) ∧ Pf 5 ≤ (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) ∧ 0 ≤ Qf 5 ∧ 0 ≤ Pf 5 := by
  have h := WQP_bounds 5 1.7914825 1.7920269 1.6093430 1.6095312 0.6931471 0.6931472 (by norm_num)
    nb_5.1 nb_5.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_5_7_7 (S : ℕ) (h1 : 7 ≤ S) (h2 : S ≤ 7) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (1.9456659 : ℝ) - 1.7920269 ≤ Real.log ((7:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb7; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 7 7 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (1.9456659 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_8_8 (S : ℕ) (h1 : 8 ≤ S) (h2 : S ≤ 8) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.0794411 : ℝ) - 1.7920269 ≤ Real.log ((8:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb8; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 8 8 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.0794411 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_9_9 (S : ℕ) (h1 : 9 ≤ S) (h2 : S ≤ 9) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.1966710 : ℝ) - 1.7920269 ≤ Real.log ((9:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb9; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 9 9 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.1966710 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_10_10 (S : ℕ) (h1 : 10 ≤ S) (h2 : S ≤ 10) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.3024899 : ℝ) - 1.7920269 ≤ Real.log ((10:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb10; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 10 10 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.3024899 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_11_11 (S : ℕ) (h1 : 11 ≤ S) (h2 : S ≤ 11) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.3976919 : ℝ) - 1.7920269 ≤ Real.log ((11:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb11; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 11 11 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.3976919 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_12_12 (S : ℕ) (h1 : 12 ≤ S) (h2 : S ≤ 12) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.4846296 : ℝ) - 1.7920269 ≤ Real.log ((12:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb12; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 12 12 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.4846296 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_13_13 (S : ℕ) (h1 : 13 ≤ S) (h2 : S ≤ 13) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.5646797 : ℝ) - 1.7920269 ≤ Real.log ((13:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb13; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 13 13 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.5646797 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_14_14 (S : ℕ) (h1 : 14 ≤ S) (h2 : S ≤ 14) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.6388128 : ℝ) - 1.7920269 ≤ Real.log ((14:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb14; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 14 14 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.6388128 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_15_16 (S : ℕ) (h1 : 15 ≤ S) (h2 : S ≤ 16) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.7076784 : ℝ) - 1.7920269 ≤ Real.log ((15:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb15; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 15 16 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.7076784 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_16_17 (S : ℕ) (h1 : 16 ≤ S) (h2 : S ≤ 17) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.7725882 : ℝ) - 1.7920269 ≤ Real.log ((16:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb16; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 16 17 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.7725882 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_17_19 (S : ℕ) (h1 : 17 ≤ S) (h2 : S ≤ 19) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.8329332 : ℝ) - 1.7920269 ≤ Real.log ((17:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb17; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 17 19 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.8329332 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_19_22 (S : ℕ) (h1 : 19 ≤ S) (h2 : S ≤ 22) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (2.9441125 : ℝ) - 1.7920269 ≤ Real.log ((19:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb19; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 19 22 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (2.9441125 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_22_28 (S : ℕ) (h1 : 22 ≤ S) (h2 : S ≤ 28) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (3.0908388 : ℝ) - 1.7920269 ≤ Real.log ((22:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb22; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 22 28 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (3.0908388 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_28_48 (S : ℕ) (h1 : 28 ≤ S) (h2 : S ≤ 48) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (3.3319599 : ℝ) - 1.7920269 ≤ Real.log ((28:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb28; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 5 S 28 48 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (3.3319599 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_5_tail (S : ℕ) (hS : 48 ≤ S) : Yq 5 S := by
  have hw := wqp_5
  have hnb := nb_5
  have hya : (3.8709238 : ℝ) - 1.7920269 ≤ Real.log ((48:ℕ):ℝ) - Real.log (((5:ℕ):ℝ) + 1) := by
    have h := lb48; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 5 S 48 (0.6931471 * 1.6093430 * 5) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) + 1.7920269 * (1.6095312 - 0.6931471)) (0.6931472 * (((5:ℝ) + 2) / ((5:ℝ) + 1)) * 1.7920269 + 1.7920269 * (1.6095312 - 0.6931471) * (1.7920269 + 1)) 1.7914825 (3.8709238 - 1.7920269) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_5_all (S : ℕ) (hS : 7 ≤ S) : Yq 5 S := by
  have hcov : (7 ≤ S ∧ S ≤ 7) ∨ (8 ≤ S ∧ S ≤ 8) ∨ (9 ≤ S ∧ S ≤ 9) ∨ (10 ≤ S ∧ S ≤ 10) ∨ (11 ≤ S ∧ S ≤ 11) ∨ (12 ≤ S ∧ S ≤ 12) ∨ (13 ≤ S ∧ S ≤ 13) ∨ (14 ≤ S ∧ S ≤ 14) ∨ (15 ≤ S ∧ S ≤ 16) ∨ (16 ≤ S ∧ S ≤ 17) ∨ (17 ≤ S ∧ S ≤ 19) ∨ (19 ≤ S ∧ S ≤ 22) ∨ (22 ≤ S ∧ S ≤ 28) ∨ (28 ≤ S ∧ S ≤ 48) ∨ 48 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact y_5_7_7 S h.1 h.2
  · exact y_5_8_8 S h.1 h.2
  · exact y_5_9_9 S h.1 h.2
  · exact y_5_10_10 S h.1 h.2
  · exact y_5_11_11 S h.1 h.2
  · exact y_5_12_12 S h.1 h.2
  · exact y_5_13_13 S h.1 h.2
  · exact y_5_14_14 S h.1 h.2
  · exact y_5_15_16 S h.1 h.2
  · exact y_5_16_17 S h.1 h.2
  · exact y_5_17_19 S h.1 h.2
  · exact y_5_19_22 S h.1 h.2
  · exact y_5_22_28 S h.1 h.2
  · exact y_5_28_48 S h.1 h.2
  · exact y_5_tail S h


theorem nb_6 : ((1.9456659 : ℝ) ≤ Real.log ((((6 : ℕ) : ℝ)) + 1) ∧ Real.log ((((6 : ℕ) : ℝ)) + 1) ≤ 1.9461510)
    ∧ ((1.7914825 : ℝ) ≤ Real.log (((6 : ℕ) : ℝ)) ∧ Real.log (((6 : ℕ) : ℝ)) ≤ 1.7920269) := by
  have h1 := lb7
  have h2 := lb6
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_6 : (0.6931471 * 1.7914825 * 6) ≤ Wf 6 ∧ Qf 6 ≤ (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) ∧ Pf 6 ≤ (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) ∧ 0 ≤ Qf 6 ∧ 0 ≤ Pf 6 := by
  have h := WQP_bounds 6 1.9456659 1.9461510 1.7914825 1.7920269 0.6931471 0.6931472 (by norm_num)
    nb_6.1 nb_6.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_6_8_8 (S : ℕ) (h1 : 8 ≤ S) (h2 : S ≤ 8) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (2.0794411 : ℝ) - 1.9461510 ≤ Real.log ((8:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb8; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 8 8 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (2.0794411 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_9_9 (S : ℕ) (h1 : 9 ≤ S) (h2 : S ≤ 9) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (2.1966710 : ℝ) - 1.9461510 ≤ Real.log ((9:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb9; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 9 9 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (2.1966710 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_10_10 (S : ℕ) (h1 : 10 ≤ S) (h2 : S ≤ 10) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (2.3024899 : ℝ) - 1.9461510 ≤ Real.log ((10:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb10; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 10 10 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (2.3024899 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_11_11 (S : ℕ) (h1 : 11 ≤ S) (h2 : S ≤ 11) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (2.3976919 : ℝ) - 1.9461510 ≤ Real.log ((11:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb11; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 11 11 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (2.3976919 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_12_13 (S : ℕ) (h1 : 12 ≤ S) (h2 : S ≤ 13) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (2.4846296 : ℝ) - 1.9461510 ≤ Real.log ((12:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb12; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 12 13 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (2.4846296 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_13_14 (S : ℕ) (h1 : 13 ≤ S) (h2 : S ≤ 14) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (2.5646797 : ℝ) - 1.9461510 ≤ Real.log ((13:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb13; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 13 14 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (2.5646797 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_14_15 (S : ℕ) (h1 : 14 ≤ S) (h2 : S ≤ 15) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (2.6388128 : ℝ) - 1.9461510 ≤ Real.log ((14:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb14; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 14 15 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (2.6388128 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_15_17 (S : ℕ) (h1 : 15 ≤ S) (h2 : S ≤ 17) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (2.7076784 : ℝ) - 1.9461510 ≤ Real.log ((15:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb15; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 15 17 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (2.7076784 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_17_20 (S : ℕ) (h1 : 17 ≤ S) (h2 : S ≤ 20) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (2.8329332 : ℝ) - 1.9461510 ≤ Real.log ((17:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb17; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 17 20 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (2.8329332 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_20_25 (S : ℕ) (h1 : 20 ≤ S) (h2 : S ≤ 25) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (2.9956370 : ℝ) - 1.9461510 ≤ Real.log ((20:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb20; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 20 25 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (2.9956370 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_25_40 (S : ℕ) (h1 : 25 ≤ S) (h2 : S ≤ 40) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (3.2186858 : ℝ) - 1.9461510 ≤ Real.log ((25:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb25; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 6 S 25 40 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (3.2186858 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_6_tail (S : ℕ) (hS : 40 ≤ S) : Yq 6 S := by
  have hw := wqp_6
  have hnb := nb_6
  have hya : (3.6887841 : ℝ) - 1.9461510 ≤ Real.log ((40:ℕ):ℝ) - Real.log (((6:ℕ):ℝ) + 1) := by
    have h := lb40; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 6 S 40 (0.6931471 * 1.7914825 * 6) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) + 1.9461510 * (1.7920269 - 0.6931471)) (0.6931472 * (((6:ℝ) + 2) / ((6:ℝ) + 1)) * 1.9461510 + 1.9461510 * (1.7920269 - 0.6931471) * (1.9461510 + 1)) 1.9456659 (3.6887841 - 1.9461510) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_6_all (S : ℕ) (hS : 8 ≤ S) : Yq 6 S := by
  have hcov : (8 ≤ S ∧ S ≤ 8) ∨ (9 ≤ S ∧ S ≤ 9) ∨ (10 ≤ S ∧ S ≤ 10) ∨ (11 ≤ S ∧ S ≤ 11) ∨ (12 ≤ S ∧ S ≤ 13) ∨ (13 ≤ S ∧ S ≤ 14) ∨ (14 ≤ S ∧ S ≤ 15) ∨ (15 ≤ S ∧ S ≤ 17) ∨ (17 ≤ S ∧ S ≤ 20) ∨ (20 ≤ S ∧ S ≤ 25) ∨ (25 ≤ S ∧ S ≤ 40) ∨ 40 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h | h | h | h | h | h | h
  · exact y_6_8_8 S h.1 h.2
  · exact y_6_9_9 S h.1 h.2
  · exact y_6_10_10 S h.1 h.2
  · exact y_6_11_11 S h.1 h.2
  · exact y_6_12_13 S h.1 h.2
  · exact y_6_13_14 S h.1 h.2
  · exact y_6_14_15 S h.1 h.2
  · exact y_6_15_17 S h.1 h.2
  · exact y_6_17_20 S h.1 h.2
  · exact y_6_20_25 S h.1 h.2
  · exact y_6_25_40 S h.1 h.2
  · exact y_6_tail S h


theorem nb_7 : ((2.0794411 : ℝ) ≤ Real.log ((((7 : ℕ) : ℝ)) + 1) ∧ Real.log ((((7 : ℕ) : ℝ)) + 1) ≤ 2.0794418)
    ∧ ((1.9456659 : ℝ) ≤ Real.log (((7 : ℕ) : ℝ)) ∧ Real.log (((7 : ℕ) : ℝ)) ≤ 1.9461510) := by
  have h1 := lb8
  have h2 := lb7
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_7 : (0.6931471 * 1.9456659 * 7) ≤ Wf 7 ∧ Qf 7 ≤ (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) ∧ Pf 7 ≤ (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) ∧ 0 ≤ Qf 7 ∧ 0 ≤ Pf 7 := by
  have h := WQP_bounds 7 2.0794411 2.0794418 1.9456659 1.9461510 0.6931471 0.6931472 (by norm_num)
    nb_7.1 nb_7.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_7_9_10 (S : ℕ) (h1 : 9 ≤ S) (h2 : S ≤ 10) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (2.1966710 : ℝ) - 2.0794418 ≤ Real.log ((9:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb9; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 7 S 9 10 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (2.1966710 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_7_10_11 (S : ℕ) (h1 : 10 ≤ S) (h2 : S ≤ 11) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (2.3024899 : ℝ) - 2.0794418 ≤ Real.log ((10:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb10; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 7 S 10 11 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (2.3024899 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_7_11_12 (S : ℕ) (h1 : 11 ≤ S) (h2 : S ≤ 12) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (2.3976919 : ℝ) - 2.0794418 ≤ Real.log ((11:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb11; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 7 S 11 12 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (2.3976919 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_7_12_13 (S : ℕ) (h1 : 12 ≤ S) (h2 : S ≤ 13) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (2.4846296 : ℝ) - 2.0794418 ≤ Real.log ((12:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb12; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 7 S 12 13 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (2.4846296 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_7_13_14 (S : ℕ) (h1 : 13 ≤ S) (h2 : S ≤ 14) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (2.5646797 : ℝ) - 2.0794418 ≤ Real.log ((13:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb13; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 7 S 13 14 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (2.5646797 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_7_14_16 (S : ℕ) (h1 : 14 ≤ S) (h2 : S ≤ 16) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (2.6388128 : ℝ) - 2.0794418 ≤ Real.log ((14:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb14; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 7 S 14 16 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (2.6388128 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_7_16_19 (S : ℕ) (h1 : 16 ≤ S) (h2 : S ≤ 19) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (2.7725882 : ℝ) - 2.0794418 ≤ Real.log ((16:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb16; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 7 S 16 19 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (2.7725882 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_7_19_24 (S : ℕ) (h1 : 19 ≤ S) (h2 : S ≤ 24) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (2.9441125 : ℝ) - 2.0794418 ≤ Real.log ((19:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb19; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 7 S 19 24 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (2.9441125 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_7_24_37 (S : ℕ) (h1 : 24 ≤ S) (h2 : S ≤ 37) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (3.1777767 : ℝ) - 2.0794418 ≤ Real.log ((24:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb24; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 7 S 24 37 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (3.1777767 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_7_37_324 (S : ℕ) (h1 : 37 ≤ S) (h2 : S ≤ 324) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (3.6104774 : ℝ) - 2.0794418 ≤ Real.log ((37:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb37; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 7 S 37 324 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (3.6104774 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_7_tail (S : ℕ) (hS : 324 ≤ S) : Yq 7 S := by
  have hw := wqp_7
  have hnb := nb_7
  have hya : (5.7796364 : ℝ) - 2.0794418 ≤ Real.log ((324:ℕ):ℝ) - Real.log (((7:ℕ):ℝ) + 1) := by
    have h := lb324; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 7 S 324 (0.6931471 * 1.9456659 * 7) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) + 2.0794418 * (1.9461510 - 0.6931471)) (0.6931472 * (((7:ℝ) + 2) / ((7:ℝ) + 1)) * 2.0794418 + 2.0794418 * (1.9461510 - 0.6931471) * (2.0794418 + 1)) 2.0794411 (5.7796364 - 2.0794418) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_7_all (S : ℕ) (hS : 9 ≤ S) : Yq 7 S := by
  have hcov : (9 ≤ S ∧ S ≤ 10) ∨ (10 ≤ S ∧ S ≤ 11) ∨ (11 ≤ S ∧ S ≤ 12) ∨ (12 ≤ S ∧ S ≤ 13) ∨ (13 ≤ S ∧ S ≤ 14) ∨ (14 ≤ S ∧ S ≤ 16) ∨ (16 ≤ S ∧ S ≤ 19) ∨ (19 ≤ S ∧ S ≤ 24) ∨ (24 ≤ S ∧ S ≤ 37) ∨ (37 ≤ S ∧ S ≤ 324) ∨ 324 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h | h | h | h | h | h
  · exact y_7_9_10 S h.1 h.2
  · exact y_7_10_11 S h.1 h.2
  · exact y_7_11_12 S h.1 h.2
  · exact y_7_12_13 S h.1 h.2
  · exact y_7_13_14 S h.1 h.2
  · exact y_7_14_16 S h.1 h.2
  · exact y_7_16_19 S h.1 h.2
  · exact y_7_19_24 S h.1 h.2
  · exact y_7_24_37 S h.1 h.2
  · exact y_7_37_324 S h.1 h.2
  · exact y_7_tail S h


theorem nb_8 : ((2.1966710 : ℝ) ≤ Real.log ((((8 : ℕ) : ℝ)) + 1) ∧ Real.log ((((8 : ℕ) : ℝ)) + 1) ≤ 2.1977592)
    ∧ ((2.0794411 : ℝ) ≤ Real.log (((8 : ℕ) : ℝ)) ∧ Real.log (((8 : ℕ) : ℝ)) ≤ 2.0794418) := by
  have h1 := lb9
  have h2 := lb8
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_8 : (0.6931471 * 2.0794411 * 8) ≤ Wf 8 ∧ Qf 8 ≤ (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) ∧ Pf 8 ≤ (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) ∧ 0 ≤ Qf 8 ∧ 0 ≤ Pf 8 := by
  have h := WQP_bounds 8 2.1966710 2.1977592 2.0794411 2.0794418 0.6931471 0.6931472 (by norm_num)
    nb_8.1 nb_8.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_8_10_11 (S : ℕ) (h1 : 10 ≤ S) (h2 : S ≤ 11) : Yq 8 S := by
  have hw := wqp_8
  have hnb := nb_8
  have hya : (2.3024899 : ℝ) - 2.1977592 ≤ Real.log ((10:ℕ):ℝ) - Real.log (((8:ℕ):ℝ) + 1) := by
    have h := lb10; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 8 S 10 11 (0.6931471 * 2.0794411 * 8) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) 2.1966710 (2.3024899 - 2.1977592) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_8_11_12 (S : ℕ) (h1 : 11 ≤ S) (h2 : S ≤ 12) : Yq 8 S := by
  have hw := wqp_8
  have hnb := nb_8
  have hya : (2.3976919 : ℝ) - 2.1977592 ≤ Real.log ((11:ℕ):ℝ) - Real.log (((8:ℕ):ℝ) + 1) := by
    have h := lb11; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 8 S 11 12 (0.6931471 * 2.0794411 * 8) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) 2.1966710 (2.3976919 - 2.1977592) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_8_12_13 (S : ℕ) (h1 : 12 ≤ S) (h2 : S ≤ 13) : Yq 8 S := by
  have hw := wqp_8
  have hnb := nb_8
  have hya : (2.4846296 : ℝ) - 2.1977592 ≤ Real.log ((12:ℕ):ℝ) - Real.log (((8:ℕ):ℝ) + 1) := by
    have h := lb12; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 8 S 12 13 (0.6931471 * 2.0794411 * 8) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) 2.1966710 (2.4846296 - 2.1977592) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_8_13_14 (S : ℕ) (h1 : 13 ≤ S) (h2 : S ≤ 14) : Yq 8 S := by
  have hw := wqp_8
  have hnb := nb_8
  have hya : (2.5646797 : ℝ) - 2.1977592 ≤ Real.log ((13:ℕ):ℝ) - Real.log (((8:ℕ):ℝ) + 1) := by
    have h := lb13; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 8 S 13 14 (0.6931471 * 2.0794411 * 8) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) 2.1966710 (2.5646797 - 2.1977592) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_8_14_16 (S : ℕ) (h1 : 14 ≤ S) (h2 : S ≤ 16) : Yq 8 S := by
  have hw := wqp_8
  have hnb := nb_8
  have hya : (2.6388128 : ℝ) - 2.1977592 ≤ Real.log ((14:ℕ):ℝ) - Real.log (((8:ℕ):ℝ) + 1) := by
    have h := lb14; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 8 S 14 16 (0.6931471 * 2.0794411 * 8) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) 2.1966710 (2.6388128 - 2.1977592) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_8_16_19 (S : ℕ) (h1 : 16 ≤ S) (h2 : S ≤ 19) : Yq 8 S := by
  have hw := wqp_8
  have hnb := nb_8
  have hya : (2.7725882 : ℝ) - 2.1977592 ≤ Real.log ((16:ℕ):ℝ) - Real.log (((8:ℕ):ℝ) + 1) := by
    have h := lb16; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 8 S 16 19 (0.6931471 * 2.0794411 * 8) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) 2.1966710 (2.7725882 - 2.1977592) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_8_19_24 (S : ℕ) (h1 : 19 ≤ S) (h2 : S ≤ 24) : Yq 8 S := by
  have hw := wqp_8
  have hnb := nb_8
  have hya : (2.9441125 : ℝ) - 2.1977592 ≤ Real.log ((19:ℕ):ℝ) - Real.log (((8:ℕ):ℝ) + 1) := by
    have h := lb19; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 8 S 19 24 (0.6931471 * 2.0794411 * 8) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) 2.1966710 (2.9441125 - 2.1977592) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_8_24_37 (S : ℕ) (h1 : 24 ≤ S) (h2 : S ≤ 37) : Yq 8 S := by
  have hw := wqp_8
  have hnb := nb_8
  have hya : (3.1777767 : ℝ) - 2.1977592 ≤ Real.log ((24:ℕ):ℝ) - Real.log (((8:ℕ):ℝ) + 1) := by
    have h := lb24; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 8 S 24 37 (0.6931471 * 2.0794411 * 8) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) 2.1966710 (3.1777767 - 2.1977592) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_8_37_294 (S : ℕ) (h1 : 37 ≤ S) (h2 : S ≤ 294) : Yq 8 S := by
  have hw := wqp_8
  have hnb := nb_8
  have hya : (3.6104774 : ℝ) - 2.1977592 ≤ Real.log ((37:ℕ):ℝ) - Real.log (((8:ℕ):ℝ) + 1) := by
    have h := lb37; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 8 S 37 294 (0.6931471 * 2.0794411 * 8) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) 2.1966710 (3.6104774 - 2.1977592) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_8_tail (S : ℕ) (hS : 294 ≤ S) : Yq 8 S := by
  have hw := wqp_8
  have hnb := nb_8
  have hya : (5.6828143 : ℝ) - 2.1977592 ≤ Real.log ((294:ℕ):ℝ) - Real.log (((8:ℕ):ℝ) + 1) := by
    have h := lb294; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 8 S 294 (0.6931471 * 2.0794411 * 8) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) + 2.1977592 * (2.0794418 - 0.6931471)) (0.6931472 * (((8:ℝ) + 2) / ((8:ℝ) + 1)) * 2.1977592 + 2.1977592 * (2.0794418 - 0.6931471) * (2.1977592 + 1)) 2.1966710 (5.6828143 - 2.1977592) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_8_all (S : ℕ) (hS : 10 ≤ S) : Yq 8 S := by
  have hcov : (10 ≤ S ∧ S ≤ 11) ∨ (11 ≤ S ∧ S ≤ 12) ∨ (12 ≤ S ∧ S ≤ 13) ∨ (13 ≤ S ∧ S ≤ 14) ∨ (14 ≤ S ∧ S ≤ 16) ∨ (16 ≤ S ∧ S ≤ 19) ∨ (19 ≤ S ∧ S ≤ 24) ∨ (24 ≤ S ∧ S ≤ 37) ∨ (37 ≤ S ∧ S ≤ 294) ∨ 294 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h | h | h | h | h
  · exact y_8_10_11 S h.1 h.2
  · exact y_8_11_12 S h.1 h.2
  · exact y_8_12_13 S h.1 h.2
  · exact y_8_13_14 S h.1 h.2
  · exact y_8_14_16 S h.1 h.2
  · exact y_8_16_19 S h.1 h.2
  · exact y_8_19_24 S h.1 h.2
  · exact y_8_24_37 S h.1 h.2
  · exact y_8_37_294 S h.1 h.2
  · exact y_8_tail S h


theorem nb_9 : ((2.3024899 : ℝ) ≤ Real.log ((((9 : ℕ) : ℝ)) + 1) ∧ Real.log ((((9 : ℕ) : ℝ)) + 1) ≤ 2.3026786)
    ∧ ((2.1966710 : ℝ) ≤ Real.log (((9 : ℕ) : ℝ)) ∧ Real.log (((9 : ℕ) : ℝ)) ≤ 2.1977592) := by
  have h1 := lb10
  have h2 := lb9
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_9 : (0.6931471 * 2.1966710 * 9) ≤ Wf 9 ∧ Qf 9 ≤ (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) + 2.3026786 * (2.1977592 - 0.6931471)) ∧ Pf 9 ≤ (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) * 2.3026786 + 2.3026786 * (2.1977592 - 0.6931471) * (2.3026786 + 1)) ∧ 0 ≤ Qf 9 ∧ 0 ≤ Pf 9 := by
  have h := WQP_bounds 9 2.3024899 2.3026786 2.1966710 2.1977592 0.6931471 0.6931472 (by norm_num)
    nb_9.1 nb_9.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_9_11_12 (S : ℕ) (h1 : 11 ≤ S) (h2 : S ≤ 12) : Yq 9 S := by
  have hw := wqp_9
  have hnb := nb_9
  have hya : (2.3976919 : ℝ) - 2.3026786 ≤ Real.log ((11:ℕ):ℝ) - Real.log (((9:ℕ):ℝ) + 1) := by
    have h := lb11; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 9 S 11 12 (0.6931471 * 2.1966710 * 9) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) + 2.3026786 * (2.1977592 - 0.6931471)) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) * 2.3026786 + 2.3026786 * (2.1977592 - 0.6931471) * (2.3026786 + 1)) 2.3024899 (2.3976919 - 2.3026786) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_9_12_13 (S : ℕ) (h1 : 12 ≤ S) (h2 : S ≤ 13) : Yq 9 S := by
  have hw := wqp_9
  have hnb := nb_9
  have hya : (2.4846296 : ℝ) - 2.3026786 ≤ Real.log ((12:ℕ):ℝ) - Real.log (((9:ℕ):ℝ) + 1) := by
    have h := lb12; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 9 S 12 13 (0.6931471 * 2.1966710 * 9) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) + 2.3026786 * (2.1977592 - 0.6931471)) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) * 2.3026786 + 2.3026786 * (2.1977592 - 0.6931471) * (2.3026786 + 1)) 2.3024899 (2.4846296 - 2.3026786) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_9_13_14 (S : ℕ) (h1 : 13 ≤ S) (h2 : S ≤ 14) : Yq 9 S := by
  have hw := wqp_9
  have hnb := nb_9
  have hya : (2.5646797 : ℝ) - 2.3026786 ≤ Real.log ((13:ℕ):ℝ) - Real.log (((9:ℕ):ℝ) + 1) := by
    have h := lb13; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 9 S 13 14 (0.6931471 * 2.1966710 * 9) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) + 2.3026786 * (2.1977592 - 0.6931471)) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) * 2.3026786 + 2.3026786 * (2.1977592 - 0.6931471) * (2.3026786 + 1)) 2.3024899 (2.5646797 - 2.3026786) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_9_14_16 (S : ℕ) (h1 : 14 ≤ S) (h2 : S ≤ 16) : Yq 9 S := by
  have hw := wqp_9
  have hnb := nb_9
  have hya : (2.6388128 : ℝ) - 2.3026786 ≤ Real.log ((14:ℕ):ℝ) - Real.log (((9:ℕ):ℝ) + 1) := by
    have h := lb14; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 9 S 14 16 (0.6931471 * 2.1966710 * 9) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) + 2.3026786 * (2.1977592 - 0.6931471)) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) * 2.3026786 + 2.3026786 * (2.1977592 - 0.6931471) * (2.3026786 + 1)) 2.3024899 (2.6388128 - 2.3026786) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_9_16_19 (S : ℕ) (h1 : 16 ≤ S) (h2 : S ≤ 19) : Yq 9 S := by
  have hw := wqp_9
  have hnb := nb_9
  have hya : (2.7725882 : ℝ) - 2.3026786 ≤ Real.log ((16:ℕ):ℝ) - Real.log (((9:ℕ):ℝ) + 1) := by
    have h := lb16; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 9 S 16 19 (0.6931471 * 2.1966710 * 9) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) + 2.3026786 * (2.1977592 - 0.6931471)) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) * 2.3026786 + 2.3026786 * (2.1977592 - 0.6931471) * (2.3026786 + 1)) 2.3024899 (2.7725882 - 2.3026786) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_9_19_24 (S : ℕ) (h1 : 19 ≤ S) (h2 : S ≤ 24) : Yq 9 S := by
  have hw := wqp_9
  have hnb := nb_9
  have hya : (2.9441125 : ℝ) - 2.3026786 ≤ Real.log ((19:ℕ):ℝ) - Real.log (((9:ℕ):ℝ) + 1) := by
    have h := lb19; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 9 S 19 24 (0.6931471 * 2.1966710 * 9) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) + 2.3026786 * (2.1977592 - 0.6931471)) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) * 2.3026786 + 2.3026786 * (2.1977592 - 0.6931471) * (2.3026786 + 1)) 2.3024899 (2.9441125 - 2.3026786) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_9_24_37 (S : ℕ) (h1 : 24 ≤ S) (h2 : S ≤ 37) : Yq 9 S := by
  have hw := wqp_9
  have hnb := nb_9
  have hya : (3.1777767 : ℝ) - 2.3026786 ≤ Real.log ((24:ℕ):ℝ) - Real.log (((9:ℕ):ℝ) + 1) := by
    have h := lb24; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 9 S 24 37 (0.6931471 * 2.1966710 * 9) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) + 2.3026786 * (2.1977592 - 0.6931471)) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) * 2.3026786 + 2.3026786 * (2.1977592 - 0.6931471) * (2.3026786 + 1)) 2.3024899 (3.1777767 - 2.3026786) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_9_37_245 (S : ℕ) (h1 : 37 ≤ S) (h2 : S ≤ 245) : Yq 9 S := by
  have hw := wqp_9
  have hnb := nb_9
  have hya : (3.6104774 : ℝ) - 2.3026786 ≤ Real.log ((37:ℕ):ℝ) - Real.log (((9:ℕ):ℝ) + 1) := by
    have h := lb37; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 9 S 37 245 (0.6931471 * 2.1966710 * 9) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) + 2.3026786 * (2.1977592 - 0.6931471)) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) * 2.3026786 + 2.3026786 * (2.1977592 - 0.6931471) * (2.3026786 + 1)) 2.3024899 (3.6104774 - 2.3026786) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_9_tail (S : ℕ) (hS : 245 ≤ S) : Yq 9 S := by
  have hw := wqp_9
  have hnb := nb_9
  have hya : (5.5006746 : ℝ) - 2.3026786 ≤ Real.log ((245:ℕ):ℝ) - Real.log (((9:ℕ):ℝ) + 1) := by
    have h := lb245; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 9 S 245 (0.6931471 * 2.1966710 * 9) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) + 2.3026786 * (2.1977592 - 0.6931471)) (0.6931472 * (((9:ℝ) + 2) / ((9:ℝ) + 1)) * 2.3026786 + 2.3026786 * (2.1977592 - 0.6931471) * (2.3026786 + 1)) 2.3024899 (5.5006746 - 2.3026786) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_9_all (S : ℕ) (hS : 11 ≤ S) : Yq 9 S := by
  have hcov : (11 ≤ S ∧ S ≤ 12) ∨ (12 ≤ S ∧ S ≤ 13) ∨ (13 ≤ S ∧ S ≤ 14) ∨ (14 ≤ S ∧ S ≤ 16) ∨ (16 ≤ S ∧ S ≤ 19) ∨ (19 ≤ S ∧ S ≤ 24) ∨ (24 ≤ S ∧ S ≤ 37) ∨ (37 ≤ S ∧ S ≤ 245) ∨ 245 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h | h | h | h
  · exact y_9_11_12 S h.1 h.2
  · exact y_9_12_13 S h.1 h.2
  · exact y_9_13_14 S h.1 h.2
  · exact y_9_14_16 S h.1 h.2
  · exact y_9_16_19 S h.1 h.2
  · exact y_9_19_24 S h.1 h.2
  · exact y_9_24_37 S h.1 h.2
  · exact y_9_37_245 S h.1 h.2
  · exact y_9_tail S h


theorem nb_10 : ((2.3976919 : ℝ) ≤ Real.log ((((10 : ℕ) : ℝ)) + 1) ∧ Real.log ((((10 : ℕ) : ℝ)) + 1) ≤ 2.3980931)
    ∧ ((2.3024899 : ℝ) ≤ Real.log (((10 : ℕ) : ℝ)) ∧ Real.log (((10 : ℕ) : ℝ)) ≤ 2.3026786) := by
  have h1 := lb11
  have h2 := lb10
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_10 : (0.6931471 * 2.3024899 * 10) ≤ Wf 10 ∧ Qf 10 ≤ (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) + 2.3980931 * (2.3026786 - 0.6931471)) ∧ Pf 10 ≤ (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) * 2.3980931 + 2.3980931 * (2.3026786 - 0.6931471) * (2.3980931 + 1)) ∧ 0 ≤ Qf 10 ∧ 0 ≤ Pf 10 := by
  have h := WQP_bounds 10 2.3976919 2.3980931 2.3024899 2.3026786 0.6931471 0.6931472 (by norm_num)
    nb_10.1 nb_10.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_10_12_13 (S : ℕ) (h1 : 12 ≤ S) (h2 : S ≤ 13) : Yq 10 S := by
  have hw := wqp_10
  have hnb := nb_10
  have hya : (2.4846296 : ℝ) - 2.3980931 ≤ Real.log ((12:ℕ):ℝ) - Real.log (((10:ℕ):ℝ) + 1) := by
    have h := lb12; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 10 S 12 13 (0.6931471 * 2.3024899 * 10) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) + 2.3980931 * (2.3026786 - 0.6931471)) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) * 2.3980931 + 2.3980931 * (2.3026786 - 0.6931471) * (2.3980931 + 1)) 2.3976919 (2.4846296 - 2.3980931) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_10_13_14 (S : ℕ) (h1 : 13 ≤ S) (h2 : S ≤ 14) : Yq 10 S := by
  have hw := wqp_10
  have hnb := nb_10
  have hya : (2.5646797 : ℝ) - 2.3980931 ≤ Real.log ((13:ℕ):ℝ) - Real.log (((10:ℕ):ℝ) + 1) := by
    have h := lb13; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 10 S 13 14 (0.6931471 * 2.3024899 * 10) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) + 2.3980931 * (2.3026786 - 0.6931471)) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) * 2.3980931 + 2.3980931 * (2.3026786 - 0.6931471) * (2.3980931 + 1)) 2.3976919 (2.5646797 - 2.3980931) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_10_14_16 (S : ℕ) (h1 : 14 ≤ S) (h2 : S ≤ 16) : Yq 10 S := by
  have hw := wqp_10
  have hnb := nb_10
  have hya : (2.6388128 : ℝ) - 2.3980931 ≤ Real.log ((14:ℕ):ℝ) - Real.log (((10:ℕ):ℝ) + 1) := by
    have h := lb14; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 10 S 14 16 (0.6931471 * 2.3024899 * 10) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) + 2.3980931 * (2.3026786 - 0.6931471)) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) * 2.3980931 + 2.3980931 * (2.3026786 - 0.6931471) * (2.3980931 + 1)) 2.3976919 (2.6388128 - 2.3980931) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_10_16_19 (S : ℕ) (h1 : 16 ≤ S) (h2 : S ≤ 19) : Yq 10 S := by
  have hw := wqp_10
  have hnb := nb_10
  have hya : (2.7725882 : ℝ) - 2.3980931 ≤ Real.log ((16:ℕ):ℝ) - Real.log (((10:ℕ):ℝ) + 1) := by
    have h := lb16; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 10 S 16 19 (0.6931471 * 2.3024899 * 10) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) + 2.3980931 * (2.3026786 - 0.6931471)) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) * 2.3980931 + 2.3980931 * (2.3026786 - 0.6931471) * (2.3980931 + 1)) 2.3976919 (2.7725882 - 2.3980931) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_10_19_24 (S : ℕ) (h1 : 19 ≤ S) (h2 : S ≤ 24) : Yq 10 S := by
  have hw := wqp_10
  have hnb := nb_10
  have hya : (2.9441125 : ℝ) - 2.3980931 ≤ Real.log ((19:ℕ):ℝ) - Real.log (((10:ℕ):ℝ) + 1) := by
    have h := lb19; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 10 S 19 24 (0.6931471 * 2.3024899 * 10) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) + 2.3980931 * (2.3026786 - 0.6931471)) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) * 2.3980931 + 2.3980931 * (2.3026786 - 0.6931471) * (2.3980931 + 1)) 2.3976919 (2.9441125 - 2.3980931) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_10_24_36 (S : ℕ) (h1 : 24 ≤ S) (h2 : S ≤ 36) : Yq 10 S := by
  have hw := wqp_10
  have hnb := nb_10
  have hya : (3.1777767 : ℝ) - 2.3980931 ≤ Real.log ((24:ℕ):ℝ) - Real.log (((10:ℕ):ℝ) + 1) := by
    have h := lb24; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 10 S 24 36 (0.6931471 * 2.3024899 * 10) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) + 2.3980931 * (2.3026786 - 0.6931471)) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) * 2.3980931 + 2.3980931 * (2.3026786 - 0.6931471) * (2.3980931 + 1)) 2.3976919 (3.1777767 - 2.3980931) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_10_36_162 (S : ℕ) (h1 : 36 ≤ S) (h2 : S ≤ 162) : Yq 10 S := by
  have hw := wqp_10
  have hnb := nb_10
  have hya : (3.5829652 : ℝ) - 2.3980931 ≤ Real.log ((36:ℕ):ℝ) - Real.log (((10:ℕ):ℝ) + 1) := by
    have h := lb36; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 10 S 36 162 (0.6931471 * 2.3024899 * 10) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) + 2.3980931 * (2.3026786 - 0.6931471)) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) * 2.3980931 + 2.3980931 * (2.3026786 - 0.6931471) * (2.3980931 + 1)) 2.3976919 (3.5829652 - 2.3980931) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_10_tail (S : ℕ) (hS : 162 ≤ S) : Yq 10 S := by
  have hw := wqp_10
  have hnb := nb_10
  have hya : (5.0864893 : ℝ) - 2.3980931 ≤ Real.log ((162:ℕ):ℝ) - Real.log (((10:ℕ):ℝ) + 1) := by
    have h := lb162; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 10 S 162 (0.6931471 * 2.3024899 * 10) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) + 2.3980931 * (2.3026786 - 0.6931471)) (0.6931472 * (((10:ℝ) + 2) / ((10:ℝ) + 1)) * 2.3980931 + 2.3980931 * (2.3026786 - 0.6931471) * (2.3980931 + 1)) 2.3976919 (5.0864893 - 2.3980931) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_10_all (S : ℕ) (hS : 12 ≤ S) : Yq 10 S := by
  have hcov : (12 ≤ S ∧ S ≤ 13) ∨ (13 ≤ S ∧ S ≤ 14) ∨ (14 ≤ S ∧ S ≤ 16) ∨ (16 ≤ S ∧ S ≤ 19) ∨ (19 ≤ S ∧ S ≤ 24) ∨ (24 ≤ S ∧ S ≤ 36) ∨ (36 ≤ S ∧ S ≤ 162) ∨ 162 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h | h | h
  · exact y_10_12_13 S h.1 h.2
  · exact y_10_13_14 S h.1 h.2
  · exact y_10_14_16 S h.1 h.2
  · exact y_10_16_19 S h.1 h.2
  · exact y_10_19_24 S h.1 h.2
  · exact y_10_24_36 S h.1 h.2
  · exact y_10_36_162 S h.1 h.2
  · exact y_10_tail S h


theorem nb_11 : ((2.4846296 : ℝ) ≤ Real.log ((((11 : ℕ) : ℝ)) + 1) ∧ Real.log ((((11 : ℕ) : ℝ)) + 1) ≤ 2.4851741)
    ∧ ((2.3976919 : ℝ) ≤ Real.log (((11 : ℕ) : ℝ)) ∧ Real.log (((11 : ℕ) : ℝ)) ≤ 2.3980931) := by
  have h1 := lb12
  have h2 := lb11
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_11 : (0.6931471 * 2.3976919 * 11) ≤ Wf 11 ∧ Qf 11 ≤ (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) + 2.4851741 * (2.3980931 - 0.6931471)) ∧ Pf 11 ≤ (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) * 2.4851741 + 2.4851741 * (2.3980931 - 0.6931471) * (2.4851741 + 1)) ∧ 0 ≤ Qf 11 ∧ 0 ≤ Pf 11 := by
  have h := WQP_bounds 11 2.4846296 2.4851741 2.3976919 2.3980931 0.6931471 0.6931472 (by norm_num)
    nb_11.1 nb_11.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_11_13_14 (S : ℕ) (h1 : 13 ≤ S) (h2 : S ≤ 14) : Yq 11 S := by
  have hw := wqp_11
  have hnb := nb_11
  have hya : (2.5646797 : ℝ) - 2.4851741 ≤ Real.log ((13:ℕ):ℝ) - Real.log (((11:ℕ):ℝ) + 1) := by
    have h := lb13; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 11 S 13 14 (0.6931471 * 2.3976919 * 11) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) + 2.4851741 * (2.3980931 - 0.6931471)) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) * 2.4851741 + 2.4851741 * (2.3980931 - 0.6931471) * (2.4851741 + 1)) 2.4846296 (2.5646797 - 2.4851741) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_11_14_16 (S : ℕ) (h1 : 14 ≤ S) (h2 : S ≤ 16) : Yq 11 S := by
  have hw := wqp_11
  have hnb := nb_11
  have hya : (2.6388128 : ℝ) - 2.4851741 ≤ Real.log ((14:ℕ):ℝ) - Real.log (((11:ℕ):ℝ) + 1) := by
    have h := lb14; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 11 S 14 16 (0.6931471 * 2.3976919 * 11) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) + 2.4851741 * (2.3980931 - 0.6931471)) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) * 2.4851741 + 2.4851741 * (2.3980931 - 0.6931471) * (2.4851741 + 1)) 2.4846296 (2.6388128 - 2.4851741) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_11_16_19 (S : ℕ) (h1 : 16 ≤ S) (h2 : S ≤ 19) : Yq 11 S := by
  have hw := wqp_11
  have hnb := nb_11
  have hya : (2.7725882 : ℝ) - 2.4851741 ≤ Real.log ((16:ℕ):ℝ) - Real.log (((11:ℕ):ℝ) + 1) := by
    have h := lb16; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 11 S 16 19 (0.6931471 * 2.3976919 * 11) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) + 2.4851741 * (2.3980931 - 0.6931471)) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) * 2.4851741 + 2.4851741 * (2.3980931 - 0.6931471) * (2.4851741 + 1)) 2.4846296 (2.7725882 - 2.4851741) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_11_19_24 (S : ℕ) (h1 : 19 ≤ S) (h2 : S ≤ 24) : Yq 11 S := by
  have hw := wqp_11
  have hnb := nb_11
  have hya : (2.9441125 : ℝ) - 2.4851741 ≤ Real.log ((19:ℕ):ℝ) - Real.log (((11:ℕ):ℝ) + 1) := by
    have h := lb19; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 11 S 19 24 (0.6931471 * 2.3976919 * 11) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) + 2.4851741 * (2.3980931 - 0.6931471)) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) * 2.4851741 + 2.4851741 * (2.3980931 - 0.6931471) * (2.4851741 + 1)) 2.4846296 (2.9441125 - 2.4851741) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_11_24_35 (S : ℕ) (h1 : 24 ≤ S) (h2 : S ≤ 35) : Yq 11 S := by
  have hw := wqp_11
  have hnb := nb_11
  have hya : (3.1777767 : ℝ) - 2.4851741 ≤ Real.log ((24:ℕ):ℝ) - Real.log (((11:ℕ):ℝ) + 1) := by
    have h := lb24; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 11 S 24 35 (0.6931471 * 2.3976919 * 11) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) + 2.4851741 * (2.3980931 - 0.6931471)) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) * 2.4851741 + 2.4851741 * (2.3980931 - 0.6931471) * (2.4851741 + 1)) 2.4846296 (3.1777767 - 2.4851741) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_11_35_112 (S : ℕ) (h1 : 35 ≤ S) (h2 : S ≤ 112) : Yq 11 S := by
  have hw := wqp_11
  have hnb := nb_11
  have hya : (3.5550087 : ℝ) - 2.4851741 ≤ Real.log ((35:ℕ):ℝ) - Real.log (((11:ℕ):ℝ) + 1) := by
    have h := lb35; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 11 S 35 112 (0.6931471 * 2.3976919 * 11) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) + 2.4851741 * (2.3980931 - 0.6931471)) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) * 2.4851741 + 2.4851741 * (2.3980931 - 0.6931471) * (2.4851741 + 1)) 2.4846296 (3.5550087 - 2.4851741) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_11_tail (S : ℕ) (hS : 112 ≤ S) : Yq 11 S := by
  have hw := wqp_11
  have hnb := nb_11
  have hya : (4.7182541 : ℝ) - 2.4851741 ≤ Real.log ((112:ℕ):ℝ) - Real.log (((11:ℕ):ℝ) + 1) := by
    have h := lb112; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 11 S 112 (0.6931471 * 2.3976919 * 11) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) + 2.4851741 * (2.3980931 - 0.6931471)) (0.6931472 * (((11:ℝ) + 2) / ((11:ℝ) + 1)) * 2.4851741 + 2.4851741 * (2.3980931 - 0.6931471) * (2.4851741 + 1)) 2.4846296 (4.7182541 - 2.4851741) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_11_all (S : ℕ) (hS : 13 ≤ S) : Yq 11 S := by
  have hcov : (13 ≤ S ∧ S ≤ 14) ∨ (14 ≤ S ∧ S ≤ 16) ∨ (16 ≤ S ∧ S ≤ 19) ∨ (19 ≤ S ∧ S ≤ 24) ∨ (24 ≤ S ∧ S ≤ 35) ∨ (35 ≤ S ∧ S ≤ 112) ∨ 112 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h | h
  · exact y_11_13_14 S h.1 h.2
  · exact y_11_14_16 S h.1 h.2
  · exact y_11_16_19 S h.1 h.2
  · exact y_11_19_24 S h.1 h.2
  · exact y_11_24_35 S h.1 h.2
  · exact y_11_35_112 S h.1 h.2
  · exact y_11_tail S h


theorem nb_12 : ((2.5646797 : ℝ) ≤ Real.log ((((12 : ℕ) : ℝ)) + 1) ∧ Real.log ((((12 : ℕ) : ℝ)) + 1) ≤ 2.5652125)
    ∧ ((2.4846296 : ℝ) ≤ Real.log (((12 : ℕ) : ℝ)) ∧ Real.log (((12 : ℕ) : ℝ)) ≤ 2.4851741) := by
  have h1 := lb13
  have h2 := lb12
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_12 : (0.6931471 * 2.4846296 * 12) ≤ Wf 12 ∧ Qf 12 ≤ (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) + 2.5652125 * (2.4851741 - 0.6931471)) ∧ Pf 12 ≤ (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) * 2.5652125 + 2.5652125 * (2.4851741 - 0.6931471) * (2.5652125 + 1)) ∧ 0 ≤ Qf 12 ∧ 0 ≤ Pf 12 := by
  have h := WQP_bounds 12 2.5646797 2.5652125 2.4846296 2.4851741 0.6931471 0.6931472 (by norm_num)
    nb_12.1 nb_12.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_12_14_16 (S : ℕ) (h1 : 14 ≤ S) (h2 : S ≤ 16) : Yq 12 S := by
  have hw := wqp_12
  have hnb := nb_12
  have hya : (2.6388128 : ℝ) - 2.5652125 ≤ Real.log ((14:ℕ):ℝ) - Real.log (((12:ℕ):ℝ) + 1) := by
    have h := lb14; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 12 S 14 16 (0.6931471 * 2.4846296 * 12) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) + 2.5652125 * (2.4851741 - 0.6931471)) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) * 2.5652125 + 2.5652125 * (2.4851741 - 0.6931471) * (2.5652125 + 1)) 2.5646797 (2.6388128 - 2.5652125) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_12_16_18 (S : ℕ) (h1 : 16 ≤ S) (h2 : S ≤ 18) : Yq 12 S := by
  have hw := wqp_12
  have hnb := nb_12
  have hya : (2.7725882 : ℝ) - 2.5652125 ≤ Real.log ((16:ℕ):ℝ) - Real.log (((12:ℕ):ℝ) + 1) := by
    have h := lb16; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 12 S 16 18 (0.6931471 * 2.4846296 * 12) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) + 2.5652125 * (2.4851741 - 0.6931471)) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) * 2.5652125 + 2.5652125 * (2.4851741 - 0.6931471) * (2.5652125 + 1)) 2.5646797 (2.7725882 - 2.5652125) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_12_18_22 (S : ℕ) (h1 : 18 ≤ S) (h2 : S ≤ 22) : Yq 12 S := by
  have hw := wqp_12
  have hnb := nb_12
  have hya : (2.8898181 : ℝ) - 2.5652125 ≤ Real.log ((18:ℕ):ℝ) - Real.log (((12:ℕ):ℝ) + 1) := by
    have h := lb18; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 12 S 18 22 (0.6931471 * 2.4846296 * 12) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) + 2.5652125 * (2.4851741 - 0.6931471)) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) * 2.5652125 + 2.5652125 * (2.4851741 - 0.6931471) * (2.5652125 + 1)) 2.5646797 (2.8898181 - 2.5652125) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_12_22_29 (S : ℕ) (h1 : 22 ≤ S) (h2 : S ≤ 29) : Yq 12 S := by
  have hw := wqp_12
  have hnb := nb_12
  have hya : (3.0908388 : ℝ) - 2.5652125 ≤ Real.log ((22:ℕ):ℝ) - Real.log (((12:ℕ):ℝ) + 1) := by
    have h := lb22; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 12 S 22 29 (0.6931471 * 2.4846296 * 12) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) + 2.5652125 * (2.4851741 - 0.6931471)) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) * 2.5652125 + 2.5652125 * (2.4851741 - 0.6931471) * (2.5652125 + 1)) 2.5646797 (3.0908388 - 2.5652125) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_12_29_53 (S : ℕ) (h1 : 29 ≤ S) (h2 : S ≤ 53) : Yq 12 S := by
  have hw := wqp_12
  have hnb := nb_12
  have hya : (3.3669871 : ℝ) - 2.5652125 ≤ Real.log ((29:ℕ):ℝ) - Real.log (((12:ℕ):ℝ) + 1) := by
    have h := lb29; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 12 S 29 53 (0.6931471 * 2.4846296 * 12) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) + 2.5652125 * (2.4851741 - 0.6931471)) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) * 2.5652125 + 2.5652125 * (2.4851741 - 0.6931471) * (2.5652125 + 1)) 2.5646797 (3.3669871 - 2.5652125) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_12_tail (S : ℕ) (hS : 53 ≤ S) : Yq 12 S := by
  have hw := wqp_12
  have hnb := nb_12
  have hya : (3.9697416 : ℝ) - 2.5652125 ≤ Real.log ((53:ℕ):ℝ) - Real.log (((12:ℕ):ℝ) + 1) := by
    have h := lb53; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 12 S 53 (0.6931471 * 2.4846296 * 12) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) + 2.5652125 * (2.4851741 - 0.6931471)) (0.6931472 * (((12:ℝ) + 2) / ((12:ℝ) + 1)) * 2.5652125 + 2.5652125 * (2.4851741 - 0.6931471) * (2.5652125 + 1)) 2.5646797 (3.9697416 - 2.5652125) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_12_all (S : ℕ) (hS : 14 ≤ S) : Yq 12 S := by
  have hcov : (14 ≤ S ∧ S ≤ 16) ∨ (16 ≤ S ∧ S ≤ 18) ∨ (18 ≤ S ∧ S ≤ 22) ∨ (22 ≤ S ∧ S ≤ 29) ∨ (29 ≤ S ∧ S ≤ 53) ∨ 53 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h
  · exact y_12_14_16 S h.1 h.2
  · exact y_12_16_18 S h.1 h.2
  · exact y_12_18_22 S h.1 h.2
  · exact y_12_22_29 S h.1 h.2
  · exact y_12_29_53 S h.1 h.2
  · exact y_12_tail S h


theorem nb_13 : ((2.6388128 : ℝ) ≤ Real.log ((((13 : ℕ) : ℝ)) + 1) ∧ Real.log ((((13 : ℕ) : ℝ)) + 1) ≤ 2.6392984)
    ∧ ((2.5646797 : ℝ) ≤ Real.log (((13 : ℕ) : ℝ)) ∧ Real.log (((13 : ℕ) : ℝ)) ≤ 2.5652125) := by
  have h1 := lb14
  have h2 := lb13
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_13 : (0.6931471 * 2.5646797 * 13) ≤ Wf 13 ∧ Qf 13 ≤ (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) + 2.6392984 * (2.5652125 - 0.6931471)) ∧ Pf 13 ≤ (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) * 2.6392984 + 2.6392984 * (2.5652125 - 0.6931471) * (2.6392984 + 1)) ∧ 0 ≤ Qf 13 ∧ 0 ≤ Pf 13 := by
  have h := WQP_bounds 13 2.6388128 2.6392984 2.5646797 2.5652125 0.6931471 0.6931472 (by norm_num)
    nb_13.1 nb_13.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_13_15_17 (S : ℕ) (h1 : 15 ≤ S) (h2 : S ≤ 17) : Yq 13 S := by
  have hw := wqp_13
  have hnb := nb_13
  have hya : (2.7076784 : ℝ) - 2.6392984 ≤ Real.log ((15:ℕ):ℝ) - Real.log (((13:ℕ):ℝ) + 1) := by
    have h := lb15; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 13 S 15 17 (0.6931471 * 2.5646797 * 13) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) + 2.6392984 * (2.5652125 - 0.6931471)) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) * 2.6392984 + 2.6392984 * (2.5652125 - 0.6931471) * (2.6392984 + 1)) 2.6388128 (2.7076784 - 2.6392984) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_13_17_20 (S : ℕ) (h1 : 17 ≤ S) (h2 : S ≤ 20) : Yq 13 S := by
  have hw := wqp_13
  have hnb := nb_13
  have hya : (2.8329332 : ℝ) - 2.6392984 ≤ Real.log ((17:ℕ):ℝ) - Real.log (((13:ℕ):ℝ) + 1) := by
    have h := lb17; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 13 S 17 20 (0.6931471 * 2.5646797 * 13) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) + 2.6392984 * (2.5652125 - 0.6931471)) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) * 2.6392984 + 2.6392984 * (2.5652125 - 0.6931471) * (2.6392984 + 1)) 2.6388128 (2.8329332 - 2.6392984) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_13_20_25 (S : ℕ) (h1 : 20 ≤ S) (h2 : S ≤ 25) : Yq 13 S := by
  have hw := wqp_13
  have hnb := nb_13
  have hya : (2.9956370 : ℝ) - 2.6392984 ≤ Real.log ((20:ℕ):ℝ) - Real.log (((13:ℕ):ℝ) + 1) := by
    have h := lb20; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 13 S 20 25 (0.6931471 * 2.5646797 * 13) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) + 2.6392984 * (2.5652125 - 0.6931471)) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) * 2.6392984 + 2.6392984 * (2.5652125 - 0.6931471) * (2.6392984 + 1)) 2.6388128 (2.9956370 - 2.6392984) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_13_25_36 (S : ℕ) (h1 : 25 ≤ S) (h2 : S ≤ 36) : Yq 13 S := by
  have hw := wqp_13
  have hnb := nb_13
  have hya : (3.2186858 : ℝ) - 2.6392984 ≤ Real.log ((25:ℕ):ℝ) - Real.log (((13:ℕ):ℝ) + 1) := by
    have h := lb25; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 13 S 25 36 (0.6931471 * 2.5646797 * 13) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) + 2.6392984 * (2.5652125 - 0.6931471)) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) * 2.6392984 + 2.6392984 * (2.5652125 - 0.6931471) * (2.6392984 + 1)) 2.6388128 (3.2186858 - 2.6392984) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_13_36_108 (S : ℕ) (h1 : 36 ≤ S) (h2 : S ≤ 108) : Yq 13 S := by
  have hw := wqp_13
  have hnb := nb_13
  have hya : (3.5829652 : ℝ) - 2.6392984 ≤ Real.log ((36:ℕ):ℝ) - Real.log (((13:ℕ):ℝ) + 1) := by
    have h := lb36; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 13 S 36 108 (0.6931471 * 2.5646797 * 13) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) + 2.6392984 * (2.5652125 - 0.6931471)) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) * 2.6392984 + 2.6392984 * (2.5652125 - 0.6931471) * (2.6392984 + 1)) 2.6388128 (3.5829652 - 2.6392984) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_13_tail (S : ℕ) (hS : 108 ≤ S) : Yq 13 S := by
  have hw := wqp_13
  have hnb := nb_13
  have hya : (4.6813008 : ℝ) - 2.6392984 ≤ Real.log ((108:ℕ):ℝ) - Real.log (((13:ℕ):ℝ) + 1) := by
    have h := lb108; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 13 S 108 (0.6931471 * 2.5646797 * 13) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) + 2.6392984 * (2.5652125 - 0.6931471)) (0.6931472 * (((13:ℝ) + 2) / ((13:ℝ) + 1)) * 2.6392984 + 2.6392984 * (2.5652125 - 0.6931471) * (2.6392984 + 1)) 2.6388128 (4.6813008 - 2.6392984) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_13_all (S : ℕ) (hS : 15 ≤ S) : Yq 13 S := by
  have hcov : (15 ≤ S ∧ S ≤ 17) ∨ (17 ≤ S ∧ S ≤ 20) ∨ (20 ≤ S ∧ S ≤ 25) ∨ (25 ≤ S ∧ S ≤ 36) ∨ (36 ≤ S ∧ S ≤ 108) ∨ 108 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h
  · exact y_13_15_17 S h.1 h.2
  · exact y_13_17_20 S h.1 h.2
  · exact y_13_20_25 S h.1 h.2
  · exact y_13_25_36 S h.1 h.2
  · exact y_13_36_108 S h.1 h.2
  · exact y_13_tail S h


theorem nb_14 : ((2.7076784 : ℝ) ≤ Real.log ((((14 : ℕ) : ℝ)) + 1) ∧ Real.log ((((14 : ℕ) : ℝ)) + 1) ≤ 2.7084109)
    ∧ ((2.6388128 : ℝ) ≤ Real.log (((14 : ℕ) : ℝ)) ∧ Real.log (((14 : ℕ) : ℝ)) ≤ 2.6392984) := by
  have h1 := lb15
  have h2 := lb14
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_14 : (0.6931471 * 2.6388128 * 14) ≤ Wf 14 ∧ Qf 14 ≤ (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) + 2.7084109 * (2.6392984 - 0.6931471)) ∧ Pf 14 ≤ (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) * 2.7084109 + 2.7084109 * (2.6392984 - 0.6931471) * (2.7084109 + 1)) ∧ 0 ≤ Qf 14 ∧ 0 ≤ Pf 14 := by
  have h := WQP_bounds 14 2.7076784 2.7084109 2.6388128 2.6392984 0.6931471 0.6931472 (by norm_num)
    nb_14.1 nb_14.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_14_16_18 (S : ℕ) (h1 : 16 ≤ S) (h2 : S ≤ 18) : Yq 14 S := by
  have hw := wqp_14
  have hnb := nb_14
  have hya : (2.7725882 : ℝ) - 2.7084109 ≤ Real.log ((16:ℕ):ℝ) - Real.log (((14:ℕ):ℝ) + 1) := by
    have h := lb16; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 14 S 16 18 (0.6931471 * 2.6388128 * 14) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) + 2.7084109 * (2.6392984 - 0.6931471)) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) * 2.7084109 + 2.7084109 * (2.6392984 - 0.6931471) * (2.7084109 + 1)) 2.7076784 (2.7725882 - 2.7084109) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_14_18_21 (S : ℕ) (h1 : 18 ≤ S) (h2 : S ≤ 21) : Yq 14 S := by
  have hw := wqp_14
  have hnb := nb_14
  have hya : (2.8898181 : ℝ) - 2.7084109 ≤ Real.log ((18:ℕ):ℝ) - Real.log (((14:ℕ):ℝ) + 1) := by
    have h := lb18; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 14 S 18 21 (0.6931471 * 2.6388128 * 14) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) + 2.7084109 * (2.6392984 - 0.6931471)) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) * 2.7084109 + 2.7084109 * (2.6392984 - 0.6931471) * (2.7084109 + 1)) 2.7076784 (2.8898181 - 2.7084109) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_14_21_26 (S : ℕ) (h1 : 21 ≤ S) (h2 : S ≤ 26) : Yq 14 S := by
  have hw := wqp_14
  have hnb := nb_14
  have hya : (3.0440013 : ℝ) - 2.7084109 ≤ Real.log ((21:ℕ):ℝ) - Real.log (((14:ℕ):ℝ) + 1) := by
    have h := lb21; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 14 S 21 26 (0.6931471 * 2.6388128 * 14) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) + 2.7084109 * (2.6392984 - 0.6931471)) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) * 2.7084109 + 2.7084109 * (2.6392984 - 0.6931471) * (2.7084109 + 1)) 2.7076784 (3.0440013 - 2.7084109) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_14_26_38 (S : ℕ) (h1 : 26 ≤ S) (h2 : S ≤ 38) : Yq 14 S := by
  have hw := wqp_14
  have hnb := nb_14
  have hya : (3.2578266 : ℝ) - 2.7084109 ≤ Real.log ((26:ℕ):ℝ) - Real.log (((14:ℕ):ℝ) + 1) := by
    have h := lb26; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 14 S 26 38 (0.6931471 * 2.6388128 * 14) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) + 2.7084109 * (2.6392984 - 0.6931471)) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) * 2.7084109 + 2.7084109 * (2.6392984 - 0.6931471) * (2.7084109 + 1)) 2.7076784 (3.2578266 - 2.7084109) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_14_38_128 (S : ℕ) (h1 : 38 ≤ S) (h2 : S ≤ 128) : Yq 14 S := by
  have hw := wqp_14
  have hnb := nb_14
  have hya : (3.6372594 : ℝ) - 2.7084109 ≤ Real.log ((38:ℕ):ℝ) - Real.log (((14:ℕ):ℝ) + 1) := by
    have h := lb38; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 14 S 38 128 (0.6931471 * 2.6388128 * 14) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) + 2.7084109 * (2.6392984 - 0.6931471)) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) * 2.7084109 + 2.7084109 * (2.6392984 - 0.6931471) * (2.7084109 + 1)) 2.7076784 (3.6372594 - 2.7084109) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_14_tail (S : ℕ) (hS : 128 ≤ S) : Yq 14 S := by
  have hw := wqp_14
  have hnb := nb_14
  have hya : (4.8520295 : ℝ) - 2.7084109 ≤ Real.log ((128:ℕ):ℝ) - Real.log (((14:ℕ):ℝ) + 1) := by
    have h := lb128; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 14 S 128 (0.6931471 * 2.6388128 * 14) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) + 2.7084109 * (2.6392984 - 0.6931471)) (0.6931472 * (((14:ℝ) + 2) / ((14:ℝ) + 1)) * 2.7084109 + 2.7084109 * (2.6392984 - 0.6931471) * (2.7084109 + 1)) 2.7076784 (4.8520295 - 2.7084109) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_14_all (S : ℕ) (hS : 16 ≤ S) : Yq 14 S := by
  have hcov : (16 ≤ S ∧ S ≤ 18) ∨ (18 ≤ S ∧ S ≤ 21) ∨ (21 ≤ S ∧ S ≤ 26) ∨ (26 ≤ S ∧ S ≤ 38) ∨ (38 ≤ S ∧ S ≤ 128) ∨ 128 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h
  · exact y_14_16_18 S h.1 h.2
  · exact y_14_18_21 S h.1 h.2
  · exact y_14_21_26 S h.1 h.2
  · exact y_14_26_38 S h.1 h.2
  · exact y_14_38_128 S h.1 h.2
  · exact y_14_tail S h


theorem nb_15 : ((2.7725882 : ℝ) ≤ Real.log ((((15 : ℕ) : ℝ)) + 1) ∧ Real.log ((((15 : ℕ) : ℝ)) + 1) ≤ 2.7725890)
    ∧ ((2.7076784 : ℝ) ≤ Real.log (((15 : ℕ) : ℝ)) ∧ Real.log (((15 : ℕ) : ℝ)) ≤ 2.7084109) := by
  have h1 := lb16
  have h2 := lb15
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_15 : (0.6931471 * 2.7076784 * 15) ≤ Wf 15 ∧ Qf 15 ≤ (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) + 2.7725890 * (2.7084109 - 0.6931471)) ∧ Pf 15 ≤ (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) * 2.7725890 + 2.7725890 * (2.7084109 - 0.6931471) * (2.7725890 + 1)) ∧ 0 ≤ Qf 15 ∧ 0 ≤ Pf 15 := by
  have h := WQP_bounds 15 2.7725882 2.7725890 2.7076784 2.7084109 0.6931471 0.6931472 (by norm_num)
    nb_15.1 nb_15.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_15_17_19 (S : ℕ) (h1 : 17 ≤ S) (h2 : S ≤ 19) : Yq 15 S := by
  have hw := wqp_15
  have hnb := nb_15
  have hya : (2.8329332 : ℝ) - 2.7725890 ≤ Real.log ((17:ℕ):ℝ) - Real.log (((15:ℕ):ℝ) + 1) := by
    have h := lb17; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 15 S 17 19 (0.6931471 * 2.7076784 * 15) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) + 2.7725890 * (2.7084109 - 0.6931471)) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) * 2.7725890 + 2.7725890 * (2.7084109 - 0.6931471) * (2.7725890 + 1)) 2.7725882 (2.8329332 - 2.7725890) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_15_19_22 (S : ℕ) (h1 : 19 ≤ S) (h2 : S ≤ 22) : Yq 15 S := by
  have hw := wqp_15
  have hnb := nb_15
  have hya : (2.9441125 : ℝ) - 2.7725890 ≤ Real.log ((19:ℕ):ℝ) - Real.log (((15:ℕ):ℝ) + 1) := by
    have h := lb19; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 15 S 19 22 (0.6931471 * 2.7076784 * 15) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) + 2.7725890 * (2.7084109 - 0.6931471)) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) * 2.7725890 + 2.7725890 * (2.7084109 - 0.6931471) * (2.7725890 + 1)) 2.7725882 (2.9441125 - 2.7725890) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_15_22_28 (S : ℕ) (h1 : 22 ≤ S) (h2 : S ≤ 28) : Yq 15 S := by
  have hw := wqp_15
  have hnb := nb_15
  have hya : (3.0908388 : ℝ) - 2.7725890 ≤ Real.log ((22:ℕ):ℝ) - Real.log (((15:ℕ):ℝ) + 1) := by
    have h := lb22; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 15 S 22 28 (0.6931471 * 2.7076784 * 15) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) + 2.7725890 * (2.7084109 - 0.6931471)) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) * 2.7725890 + 2.7725890 * (2.7084109 - 0.6931471) * (2.7725890 + 1)) 2.7725882 (3.0908388 - 2.7725890) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_15_28_43 (S : ℕ) (h1 : 28 ≤ S) (h2 : S ≤ 43) : Yq 15 S := by
  have hw := wqp_15
  have hnb := nb_15
  have hya : (3.3319599 : ℝ) - 2.7725890 ≤ Real.log ((28:ℕ):ℝ) - Real.log (((15:ℕ):ℝ) + 1) := by
    have h := lb28; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 15 S 28 43 (0.6931471 * 2.7076784 * 15) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) + 2.7725890 * (2.7084109 - 0.6931471)) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) * 2.7725890 + 2.7725890 * (2.7084109 - 0.6931471) * (2.7725890 + 1)) 2.7725882 (3.3319599 - 2.7725890) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_15_43_324 (S : ℕ) (h1 : 43 ≤ S) (h2 : S ≤ 324) : Yq 15 S := by
  have hw := wqp_15
  have hnb := nb_15
  have hya : (3.7608375 : ℝ) - 2.7725890 ≤ Real.log ((43:ℕ):ℝ) - Real.log (((15:ℕ):ℝ) + 1) := by
    have h := lb43; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 15 S 43 324 (0.6931471 * 2.7076784 * 15) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) + 2.7725890 * (2.7084109 - 0.6931471)) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) * 2.7725890 + 2.7725890 * (2.7084109 - 0.6931471) * (2.7725890 + 1)) 2.7725882 (3.7608375 - 2.7725890) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_15_tail (S : ℕ) (hS : 324 ≤ S) : Yq 15 S := by
  have hw := wqp_15
  have hnb := nb_15
  have hya : (5.7796364 : ℝ) - 2.7725890 ≤ Real.log ((324:ℕ):ℝ) - Real.log (((15:ℕ):ℝ) + 1) := by
    have h := lb324; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 15 S 324 (0.6931471 * 2.7076784 * 15) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) + 2.7725890 * (2.7084109 - 0.6931471)) (0.6931472 * (((15:ℝ) + 2) / ((15:ℝ) + 1)) * 2.7725890 + 2.7725890 * (2.7084109 - 0.6931471) * (2.7725890 + 1)) 2.7725882 (5.7796364 - 2.7725890) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_15_all (S : ℕ) (hS : 17 ≤ S) : Yq 15 S := by
  have hcov : (17 ≤ S ∧ S ≤ 19) ∨ (19 ≤ S ∧ S ≤ 22) ∨ (22 ≤ S ∧ S ≤ 28) ∨ (28 ≤ S ∧ S ≤ 43) ∨ (43 ≤ S ∧ S ≤ 324) ∨ 324 ≤ S := by omega
  rcases hcov with h | h | h | h | h | h
  · exact y_15_17_19 S h.1 h.2
  · exact y_15_19_22 S h.1 h.2
  · exact y_15_22_28 S h.1 h.2
  · exact y_15_28_43 S h.1 h.2
  · exact y_15_43_324 S h.1 h.2
  · exact y_15_tail S h


theorem nb_16 : ((2.8329332 : ℝ) ≤ Real.log ((((16 : ℕ) : ℝ)) + 1) ∧ Real.log ((((16 : ℕ) : ℝ)) + 1) ≤ 2.8334839)
    ∧ ((2.7725882 : ℝ) ≤ Real.log (((16 : ℕ) : ℝ)) ∧ Real.log (((16 : ℕ) : ℝ)) ≤ 2.7725890) := by
  have h1 := lb17
  have h2 := lb16
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_16 : (0.6931471 * 2.7725882 * 16) ≤ Wf 16 ∧ Qf 16 ≤ (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) + 2.8334839 * (2.7725890 - 0.6931471)) ∧ Pf 16 ≤ (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) * 2.8334839 + 2.8334839 * (2.7725890 - 0.6931471) * (2.8334839 + 1)) ∧ 0 ≤ Qf 16 ∧ 0 ≤ Pf 16 := by
  have h := WQP_bounds 16 2.8329332 2.8334839 2.7725882 2.7725890 0.6931471 0.6931472 (by norm_num)
    nb_16.1 nb_16.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem y_16_18_20 (S : ℕ) (h1 : 18 ≤ S) (h2 : S ≤ 20) : Yq 16 S := by
  have hw := wqp_16
  have hnb := nb_16
  have hya : (2.8898181 : ℝ) - 2.8334839 ≤ Real.log ((18:ℕ):ℝ) - Real.log (((16:ℕ):ℝ) + 1) := by
    have h := lb18; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 16 S 18 20 (0.6931471 * 2.7725882 * 16) (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) + 2.8334839 * (2.7725890 - 0.6931471)) (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) * 2.8334839 + 2.8334839 * (2.7725890 - 0.6931471) * (2.8334839 + 1)) 2.8329332 (2.8898181 - 2.8334839) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_16_20_24 (S : ℕ) (h1 : 20 ≤ S) (h2 : S ≤ 24) : Yq 16 S := by
  have hw := wqp_16
  have hnb := nb_16
  have hya : (2.9956370 : ℝ) - 2.8334839 ≤ Real.log ((20:ℕ):ℝ) - Real.log (((16:ℕ):ℝ) + 1) := by
    have h := lb20; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 16 S 20 24 (0.6931471 * 2.7725882 * 16) (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) + 2.8334839 * (2.7725890 - 0.6931471)) (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) * 2.8334839 + 2.8334839 * (2.7725890 - 0.6931471) * (2.8334839 + 1)) 2.8329332 (2.9956370 - 2.8334839) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_16_24_31 (S : ℕ) (h1 : 24 ≤ S) (h2 : S ≤ 31) : Yq 16 S := by
  have hw := wqp_16
  have hnb := nb_16
  have hya : (3.1777767 : ℝ) - 2.8334839 ≤ Real.log ((24:ℕ):ℝ) - Real.log (((16:ℕ):ℝ) + 1) := by
    have h := lb24; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 16 S 24 31 (0.6931471 * 2.7725882 * 16) (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) + 2.8334839 * (2.7725890 - 0.6931471)) (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) * 2.8334839 + 2.8334839 * (2.7725890 - 0.6931471) * (2.8334839 + 1)) 2.8329332 (3.1777767 - 2.8334839) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_16_31_53 (S : ℕ) (h1 : 31 ≤ S) (h2 : S ≤ 53) : Yq 16 S := by
  have hw := wqp_16
  have hnb := nb_16
  have hya : (3.4338006 : ℝ) - 2.8334839 ≤ Real.log ((31:ℕ):ℝ) - Real.log (((16:ℕ):ℝ) + 1) := by
    have h := lb31; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_interval 16 S 31 53 (0.6931471 * 2.7725882 * 16) (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) + 2.8334839 * (2.7725890 - 0.6931471)) (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) * 2.8334839 + 2.8334839 * (2.7725890 - 0.6931471) * (2.8334839 + 1)) 2.8329332 (3.4338006 - 2.8334839) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) h1 h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem y_16_tail (S : ℕ) (hS : 53 ≤ S) : Yq 16 S := by
  have hw := wqp_16
  have hnb := nb_16
  have hya : (3.9697416 : ℝ) - 2.8334839 ≤ Real.log ((53:ℕ):ℝ) - Real.log (((16:ℕ):ℝ) + 1) := by
    have h := lb53; push_cast; norm_num at h ⊢; linarith [h.1, hnb.1.2]
  exact Y_tail 16 S 53 (0.6931471 * 2.7725882 * 16) (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) + 2.8334839 * (2.7725890 - 0.6931471)) (0.6931472 * (((16:ℝ) + 2) / ((16:ℝ) + 1)) * 2.8334839 + 2.8334839 * (2.7725890 - 0.6931471) * (2.8334839 + 1)) 2.8329332 (3.9697416 - 2.8334839) (by norm_num)
    hw.1 hw.2.1 hw.2.2.1 hnb.1.1 (by norm_num) (by norm_num) hya (by norm_num) (by norm_num) hS (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)


theorem yq_16_all (S : ℕ) (hS : 18 ≤ S) : Yq 16 S := by
  have hcov : (18 ≤ S ∧ S ≤ 20) ∨ (20 ≤ S ∧ S ≤ 24) ∨ (24 ≤ S ∧ S ≤ 31) ∨ (31 ≤ S ∧ S ≤ 53) ∨ 53 ≤ S := by omega
  rcases hcov with h | h | h | h | h
  · exact y_16_18_20 S h.1 h.2
  · exact y_16_20_24 S h.1 h.2
  · exact y_16_24_31 S h.1 h.2
  · exact y_16_31_53 S h.1 h.2
  · exact y_16_tail S h


theorem nb_17 : ((2.8898181 : ℝ) ≤ Real.log ((((17 : ℕ) : ℝ)) + 1) ∧ Real.log ((((17 : ℕ) : ℝ)) + 1) ≤ 2.8909064)
    ∧ ((2.8329332 : ℝ) ≤ Real.log (((17 : ℕ) : ℝ)) ∧ Real.log (((17 : ℕ) : ℝ)) ≤ 2.8334839) := by
  have h1 := lb18
  have h2 := lb17
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_17 : (0.6931471 * 2.8329332 * 17) ≤ Wf 17 ∧ Qf 17 ≤ (0.6931472 * (((17:ℝ) + 2) / ((17:ℝ) + 1)) + 2.8909064 * (2.8334839 - 0.6931471)) ∧ Pf 17 ≤ (0.6931472 * (((17:ℝ) + 2) / ((17:ℝ) + 1)) * 2.8909064 + 2.8909064 * (2.8334839 - 0.6931471) * (2.8909064 + 1)) ∧ 0 ≤ Qf 17 ∧ 0 ≤ Pf 17 := by
  have h := WQP_bounds 17 2.8898181 2.8909064 2.8329332 2.8334839 0.6931471 0.6931472 (by norm_num)
    nb_17.1 nb_17.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_17 : Pf 17 + Qf 17 ≤ Wf 17 ∧ Pf 17 ≤ Wf 17 * Real.log (((17:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 17 ∧ 0 ≤ Pf 17 := by
  have hw := wqp_17
  have hnb := nb_17
  have hWA : (0.6931471 * 2.8329332 * 17) * 2.8898181 ≤ Wf 17 * Real.log (((17:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((17:ℝ) + 2) / ((17:ℝ) + 1)) * 2.8909064 + 2.8909064 * (2.8334839 - 0.6931471) * (2.8909064 + 1)) + (0.6931472 * (((17:ℝ) + 2) / ((17:ℝ) + 1)) + 2.8909064 * (2.8334839 - 0.6931471)) ≤ (0.6931471 * 2.8329332 * 17) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((17:ℝ) + 2) / ((17:ℝ) + 1)) * 2.8909064 + 2.8909064 * (2.8334839 - 0.6931471) * (2.8909064 + 1)) ≤ (0.6931471 * 2.8329332 * 17) * 2.8898181 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_18 : ((2.9441125 : ℝ) ≤ Real.log ((((18 : ℕ) : ℝ)) + 1) ∧ Real.log ((((18 : ℕ) : ℝ)) + 1) ≤ 2.9447551)
    ∧ ((2.8898181 : ℝ) ≤ Real.log (((18 : ℕ) : ℝ)) ∧ Real.log (((18 : ℕ) : ℝ)) ≤ 2.8909064) := by
  have h1 := lb19
  have h2 := lb18
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_18 : (0.6931471 * 2.8898181 * 18) ≤ Wf 18 ∧ Qf 18 ≤ (0.6931472 * (((18:ℝ) + 2) / ((18:ℝ) + 1)) + 2.9447551 * (2.8909064 - 0.6931471)) ∧ Pf 18 ≤ (0.6931472 * (((18:ℝ) + 2) / ((18:ℝ) + 1)) * 2.9447551 + 2.9447551 * (2.8909064 - 0.6931471) * (2.9447551 + 1)) ∧ 0 ≤ Qf 18 ∧ 0 ≤ Pf 18 := by
  have h := WQP_bounds 18 2.9441125 2.9447551 2.8898181 2.8909064 0.6931471 0.6931472 (by norm_num)
    nb_18.1 nb_18.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_18 : Pf 18 + Qf 18 ≤ Wf 18 ∧ Pf 18 ≤ Wf 18 * Real.log (((18:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 18 ∧ 0 ≤ Pf 18 := by
  have hw := wqp_18
  have hnb := nb_18
  have hWA : (0.6931471 * 2.8898181 * 18) * 2.9441125 ≤ Wf 18 * Real.log (((18:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((18:ℝ) + 2) / ((18:ℝ) + 1)) * 2.9447551 + 2.9447551 * (2.8909064 - 0.6931471) * (2.9447551 + 1)) + (0.6931472 * (((18:ℝ) + 2) / ((18:ℝ) + 1)) + 2.9447551 * (2.8909064 - 0.6931471)) ≤ (0.6931471 * 2.8898181 * 18) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((18:ℝ) + 2) / ((18:ℝ) + 1)) * 2.9447551 + 2.9447551 * (2.8909064 - 0.6931471) * (2.9447551 + 1)) ≤ (0.6931471 * 2.8898181 * 18) * 2.9441125 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_19 : ((2.9956370 : ℝ) ≤ Real.log ((((19 : ℕ) : ℝ)) + 1) ∧ Real.log ((((19 : ℕ) : ℝ)) + 1) ≤ 2.9958258)
    ∧ ((2.9441125 : ℝ) ≤ Real.log (((19 : ℕ) : ℝ)) ∧ Real.log (((19 : ℕ) : ℝ)) ≤ 2.9447551) := by
  have h1 := lb20
  have h2 := lb19
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_19 : (0.6931471 * 2.9441125 * 19) ≤ Wf 19 ∧ Qf 19 ≤ (0.6931472 * (((19:ℝ) + 2) / ((19:ℝ) + 1)) + 2.9958258 * (2.9447551 - 0.6931471)) ∧ Pf 19 ≤ (0.6931472 * (((19:ℝ) + 2) / ((19:ℝ) + 1)) * 2.9958258 + 2.9958258 * (2.9447551 - 0.6931471) * (2.9958258 + 1)) ∧ 0 ≤ Qf 19 ∧ 0 ≤ Pf 19 := by
  have h := WQP_bounds 19 2.9956370 2.9958258 2.9441125 2.9447551 0.6931471 0.6931472 (by norm_num)
    nb_19.1 nb_19.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_19 : Pf 19 + Qf 19 ≤ Wf 19 ∧ Pf 19 ≤ Wf 19 * Real.log (((19:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 19 ∧ 0 ≤ Pf 19 := by
  have hw := wqp_19
  have hnb := nb_19
  have hWA : (0.6931471 * 2.9441125 * 19) * 2.9956370 ≤ Wf 19 * Real.log (((19:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((19:ℝ) + 2) / ((19:ℝ) + 1)) * 2.9958258 + 2.9958258 * (2.9447551 - 0.6931471) * (2.9958258 + 1)) + (0.6931472 * (((19:ℝ) + 2) / ((19:ℝ) + 1)) + 2.9958258 * (2.9447551 - 0.6931471)) ≤ (0.6931471 * 2.9441125 * 19) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((19:ℝ) + 2) / ((19:ℝ) + 1)) * 2.9958258 + 2.9958258 * (2.9447551 - 0.6931471) * (2.9958258 + 1)) ≤ (0.6931471 * 2.9441125 * 19) * 2.9956370 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_20 : ((3.0440013 : ℝ) ≤ Real.log ((((20 : ℕ) : ℝ)) + 1) ∧ Real.log ((((20 : ℕ) : ℝ)) + 1) ≤ 3.0450307)
    ∧ ((2.9956370 : ℝ) ≤ Real.log (((20 : ℕ) : ℝ)) ∧ Real.log (((20 : ℕ) : ℝ)) ≤ 2.9958258) := by
  have h1 := lb21
  have h2 := lb20
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_20 : (0.6931471 * 2.9956370 * 20) ≤ Wf 20 ∧ Qf 20 ≤ (0.6931472 * (((20:ℝ) + 2) / ((20:ℝ) + 1)) + 3.0450307 * (2.9958258 - 0.6931471)) ∧ Pf 20 ≤ (0.6931472 * (((20:ℝ) + 2) / ((20:ℝ) + 1)) * 3.0450307 + 3.0450307 * (2.9958258 - 0.6931471) * (3.0450307 + 1)) ∧ 0 ≤ Qf 20 ∧ 0 ≤ Pf 20 := by
  have h := WQP_bounds 20 3.0440013 3.0450307 2.9956370 2.9958258 0.6931471 0.6931472 (by norm_num)
    nb_20.1 nb_20.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_20 : Pf 20 + Qf 20 ≤ Wf 20 ∧ Pf 20 ≤ Wf 20 * Real.log (((20:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 20 ∧ 0 ≤ Pf 20 := by
  have hw := wqp_20
  have hnb := nb_20
  have hWA : (0.6931471 * 2.9956370 * 20) * 3.0440013 ≤ Wf 20 * Real.log (((20:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((20:ℝ) + 2) / ((20:ℝ) + 1)) * 3.0450307 + 3.0450307 * (2.9958258 - 0.6931471) * (3.0450307 + 1)) + (0.6931472 * (((20:ℝ) + 2) / ((20:ℝ) + 1)) + 3.0450307 * (2.9958258 - 0.6931471)) ≤ (0.6931471 * 2.9956370 * 20) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((20:ℝ) + 2) / ((20:ℝ) + 1)) * 3.0450307 + 3.0450307 * (2.9958258 - 0.6931471) * (3.0450307 + 1)) ≤ (0.6931471 * 2.9956370 * 20) * 3.0440013 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_21 : ((3.0908388 : ℝ) ≤ Real.log ((((21 : ℕ) : ℝ)) + 1) ∧ Real.log ((((21 : ℕ) : ℝ)) + 1) ≤ 3.0912405)
    ∧ ((3.0440013 : ℝ) ≤ Real.log (((21 : ℕ) : ℝ)) ∧ Real.log (((21 : ℕ) : ℝ)) ≤ 3.0450307) := by
  have h1 := lb22
  have h2 := lb21
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_21 : (0.6931471 * 3.0440013 * 21) ≤ Wf 21 ∧ Qf 21 ≤ (0.6931472 * (((21:ℝ) + 2) / ((21:ℝ) + 1)) + 3.0912405 * (3.0450307 - 0.6931471)) ∧ Pf 21 ≤ (0.6931472 * (((21:ℝ) + 2) / ((21:ℝ) + 1)) * 3.0912405 + 3.0912405 * (3.0450307 - 0.6931471) * (3.0912405 + 1)) ∧ 0 ≤ Qf 21 ∧ 0 ≤ Pf 21 := by
  have h := WQP_bounds 21 3.0908388 3.0912405 3.0440013 3.0450307 0.6931471 0.6931472 (by norm_num)
    nb_21.1 nb_21.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_21 : Pf 21 + Qf 21 ≤ Wf 21 ∧ Pf 21 ≤ Wf 21 * Real.log (((21:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 21 ∧ 0 ≤ Pf 21 := by
  have hw := wqp_21
  have hnb := nb_21
  have hWA : (0.6931471 * 3.0440013 * 21) * 3.0908388 ≤ Wf 21 * Real.log (((21:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((21:ℝ) + 2) / ((21:ℝ) + 1)) * 3.0912405 + 3.0912405 * (3.0450307 - 0.6931471) * (3.0912405 + 1)) + (0.6931472 * (((21:ℝ) + 2) / ((21:ℝ) + 1)) + 3.0912405 * (3.0450307 - 0.6931471)) ≤ (0.6931471 * 3.0440013 * 21) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((21:ℝ) + 2) / ((21:ℝ) + 1)) * 3.0912405 + 3.0912405 * (3.0450307 - 0.6931471) * (3.0912405 + 1)) ≤ (0.6931471 * 3.0440013 * 21) * 3.0908388 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_22 : ((3.1352528 : ℝ) ≤ Real.log ((((22 : ℕ) : ℝ)) + 1) ∧ Real.log ((((22 : ℕ) : ℝ)) + 1) ≤ 3.1357280)
    ∧ ((3.0908388 : ℝ) ≤ Real.log (((22 : ℕ) : ℝ)) ∧ Real.log (((22 : ℕ) : ℝ)) ≤ 3.0912405) := by
  have h1 := lb23
  have h2 := lb22
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_22 : (0.6931471 * 3.0908388 * 22) ≤ Wf 22 ∧ Qf 22 ≤ (0.6931472 * (((22:ℝ) + 2) / ((22:ℝ) + 1)) + 3.1357280 * (3.0912405 - 0.6931471)) ∧ Pf 22 ≤ (0.6931472 * (((22:ℝ) + 2) / ((22:ℝ) + 1)) * 3.1357280 + 3.1357280 * (3.0912405 - 0.6931471) * (3.1357280 + 1)) ∧ 0 ≤ Qf 22 ∧ 0 ≤ Pf 22 := by
  have h := WQP_bounds 22 3.1352528 3.1357280 3.0908388 3.0912405 0.6931471 0.6931472 (by norm_num)
    nb_22.1 nb_22.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_22 : Pf 22 + Qf 22 ≤ Wf 22 ∧ Pf 22 ≤ Wf 22 * Real.log (((22:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 22 ∧ 0 ≤ Pf 22 := by
  have hw := wqp_22
  have hnb := nb_22
  have hWA : (0.6931471 * 3.0908388 * 22) * 3.1352528 ≤ Wf 22 * Real.log (((22:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((22:ℝ) + 2) / ((22:ℝ) + 1)) * 3.1357280 + 3.1357280 * (3.0912405 - 0.6931471) * (3.1357280 + 1)) + (0.6931472 * (((22:ℝ) + 2) / ((22:ℝ) + 1)) + 3.1357280 * (3.0912405 - 0.6931471)) ≤ (0.6931471 * 3.0908388 * 22) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((22:ℝ) + 2) / ((22:ℝ) + 1)) * 3.1357280 + 3.1357280 * (3.0912405 - 0.6931471) * (3.1357280 + 1)) ≤ (0.6931471 * 3.0908388 * 22) * 3.1352528 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_23 : ((3.1777767 : ℝ) ≤ Real.log ((((23 : ℕ) : ℝ)) + 1) ∧ Real.log ((((23 : ℕ) : ℝ)) + 1) ≤ 3.1783213)
    ∧ ((3.1352528 : ℝ) ≤ Real.log (((23 : ℕ) : ℝ)) ∧ Real.log (((23 : ℕ) : ℝ)) ≤ 3.1357280) := by
  have h1 := lb24
  have h2 := lb23
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_23 : (0.6931471 * 3.1352528 * 23) ≤ Wf 23 ∧ Qf 23 ≤ (0.6931472 * (((23:ℝ) + 2) / ((23:ℝ) + 1)) + 3.1783213 * (3.1357280 - 0.6931471)) ∧ Pf 23 ≤ (0.6931472 * (((23:ℝ) + 2) / ((23:ℝ) + 1)) * 3.1783213 + 3.1783213 * (3.1357280 - 0.6931471) * (3.1783213 + 1)) ∧ 0 ≤ Qf 23 ∧ 0 ≤ Pf 23 := by
  have h := WQP_bounds 23 3.1777767 3.1783213 3.1352528 3.1357280 0.6931471 0.6931472 (by norm_num)
    nb_23.1 nb_23.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_23 : Pf 23 + Qf 23 ≤ Wf 23 ∧ Pf 23 ≤ Wf 23 * Real.log (((23:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 23 ∧ 0 ≤ Pf 23 := by
  have hw := wqp_23
  have hnb := nb_23
  have hWA : (0.6931471 * 3.1352528 * 23) * 3.1777767 ≤ Wf 23 * Real.log (((23:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((23:ℝ) + 2) / ((23:ℝ) + 1)) * 3.1783213 + 3.1783213 * (3.1357280 - 0.6931471) * (3.1783213 + 1)) + (0.6931472 * (((23:ℝ) + 2) / ((23:ℝ) + 1)) + 3.1783213 * (3.1357280 - 0.6931471)) ≤ (0.6931471 * 3.1352528 * 23) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((23:ℝ) + 2) / ((23:ℝ) + 1)) * 3.1783213 + 3.1783213 * (3.1357280 - 0.6931471) * (3.1783213 + 1)) ≤ (0.6931471 * 3.1352528 * 23) * 3.1777767 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_24 : ((3.2186858 : ℝ) ≤ Real.log ((((24 : ℕ) : ℝ)) + 1) ∧ Real.log ((((24 : ℕ) : ℝ)) + 1) ≤ 3.2190626)
    ∧ ((3.1777767 : ℝ) ≤ Real.log (((24 : ℕ) : ℝ)) ∧ Real.log (((24 : ℕ) : ℝ)) ≤ 3.1783213) := by
  have h1 := lb25
  have h2 := lb24
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_24 : (0.6931471 * 3.1777767 * 24) ≤ Wf 24 ∧ Qf 24 ≤ (0.6931472 * (((24:ℝ) + 2) / ((24:ℝ) + 1)) + 3.2190626 * (3.1783213 - 0.6931471)) ∧ Pf 24 ≤ (0.6931472 * (((24:ℝ) + 2) / ((24:ℝ) + 1)) * 3.2190626 + 3.2190626 * (3.1783213 - 0.6931471) * (3.2190626 + 1)) ∧ 0 ≤ Qf 24 ∧ 0 ≤ Pf 24 := by
  have h := WQP_bounds 24 3.2186858 3.2190626 3.1777767 3.1783213 0.6931471 0.6931472 (by norm_num)
    nb_24.1 nb_24.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_24 : Pf 24 + Qf 24 ≤ Wf 24 ∧ Pf 24 ≤ Wf 24 * Real.log (((24:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 24 ∧ 0 ≤ Pf 24 := by
  have hw := wqp_24
  have hnb := nb_24
  have hWA : (0.6931471 * 3.1777767 * 24) * 3.2186858 ≤ Wf 24 * Real.log (((24:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((24:ℝ) + 2) / ((24:ℝ) + 1)) * 3.2190626 + 3.2190626 * (3.1783213 - 0.6931471) * (3.2190626 + 1)) + (0.6931472 * (((24:ℝ) + 2) / ((24:ℝ) + 1)) + 3.2190626 * (3.1783213 - 0.6931471)) ≤ (0.6931471 * 3.1777767 * 24) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((24:ℝ) + 2) / ((24:ℝ) + 1)) * 3.2190626 + 3.2190626 * (3.1783213 - 0.6931471) * (3.2190626 + 1)) ≤ (0.6931471 * 3.1777767 * 24) * 3.2186858 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_25 : ((3.2578266 : ℝ) ≤ Real.log ((((25 : ℕ) : ℝ)) + 1) ∧ Real.log ((((25 : ℕ) : ℝ)) + 1) ≤ 3.2583599)
    ∧ ((3.2186858 : ℝ) ≤ Real.log (((25 : ℕ) : ℝ)) ∧ Real.log (((25 : ℕ) : ℝ)) ≤ 3.2190626) := by
  have h1 := lb26
  have h2 := lb25
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_25 : (0.6931471 * 3.2186858 * 25) ≤ Wf 25 ∧ Qf 25 ≤ (0.6931472 * (((25:ℝ) + 2) / ((25:ℝ) + 1)) + 3.2583599 * (3.2190626 - 0.6931471)) ∧ Pf 25 ≤ (0.6931472 * (((25:ℝ) + 2) / ((25:ℝ) + 1)) * 3.2583599 + 3.2583599 * (3.2190626 - 0.6931471) * (3.2583599 + 1)) ∧ 0 ≤ Qf 25 ∧ 0 ≤ Pf 25 := by
  have h := WQP_bounds 25 3.2578266 3.2583599 3.2186858 3.2190626 0.6931471 0.6931472 (by norm_num)
    nb_25.1 nb_25.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_25 : Pf 25 + Qf 25 ≤ Wf 25 ∧ Pf 25 ≤ Wf 25 * Real.log (((25:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 25 ∧ 0 ≤ Pf 25 := by
  have hw := wqp_25
  have hnb := nb_25
  have hWA : (0.6931471 * 3.2186858 * 25) * 3.2578266 ≤ Wf 25 * Real.log (((25:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((25:ℝ) + 2) / ((25:ℝ) + 1)) * 3.2583599 + 3.2583599 * (3.2190626 - 0.6931471) * (3.2583599 + 1)) + (0.6931472 * (((25:ℝ) + 2) / ((25:ℝ) + 1)) + 3.2583599 * (3.2190626 - 0.6931471)) ≤ (0.6931471 * 3.2186858 * 25) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((25:ℝ) + 2) / ((25:ℝ) + 1)) * 3.2583599 + 3.2583599 * (3.2190626 - 0.6931471) * (3.2583599 + 1)) ≤ (0.6931471 * 3.2186858 * 25) * 3.2578266 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_26 : ((3.2950066 : ℝ) ≤ Real.log ((((26 : ℕ) : ℝ)) + 1) ∧ Real.log ((((26 : ℕ) : ℝ)) + 1) ≤ 3.2966387)
    ∧ ((3.2578266 : ℝ) ≤ Real.log (((26 : ℕ) : ℝ)) ∧ Real.log (((26 : ℕ) : ℝ)) ≤ 3.2583599) := by
  have h1 := lb27
  have h2 := lb26
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_26 : (0.6931471 * 3.2578266 * 26) ≤ Wf 26 ∧ Qf 26 ≤ (0.6931472 * (((26:ℝ) + 2) / ((26:ℝ) + 1)) + 3.2966387 * (3.2583599 - 0.6931471)) ∧ Pf 26 ≤ (0.6931472 * (((26:ℝ) + 2) / ((26:ℝ) + 1)) * 3.2966387 + 3.2966387 * (3.2583599 - 0.6931471) * (3.2966387 + 1)) ∧ 0 ≤ Qf 26 ∧ 0 ≤ Pf 26 := by
  have h := WQP_bounds 26 3.2950066 3.2966387 3.2578266 3.2583599 0.6931471 0.6931472 (by norm_num)
    nb_26.1 nb_26.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_26 : Pf 26 + Qf 26 ≤ Wf 26 ∧ Pf 26 ≤ Wf 26 * Real.log (((26:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 26 ∧ 0 ≤ Pf 26 := by
  have hw := wqp_26
  have hnb := nb_26
  have hWA : (0.6931471 * 3.2578266 * 26) * 3.2950066 ≤ Wf 26 * Real.log (((26:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((26:ℝ) + 2) / ((26:ℝ) + 1)) * 3.2966387 + 3.2966387 * (3.2583599 - 0.6931471) * (3.2966387 + 1)) + (0.6931472 * (((26:ℝ) + 2) / ((26:ℝ) + 1)) + 3.2966387 * (3.2583599 - 0.6931471)) ≤ (0.6931471 * 3.2578266 * 26) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((26:ℝ) + 2) / ((26:ℝ) + 1)) * 3.2966387 + 3.2966387 * (3.2583599 - 0.6931471) * (3.2966387 + 1)) ≤ (0.6931471 * 3.2578266 * 26) * 3.2950066 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_27 : ((3.3319599 : ℝ) ≤ Real.log ((((27 : ℕ) : ℝ)) + 1) ∧ Real.log ((((27 : ℕ) : ℝ)) + 1) ≤ 3.3324456)
    ∧ ((3.2950066 : ℝ) ≤ Real.log (((27 : ℕ) : ℝ)) ∧ Real.log (((27 : ℕ) : ℝ)) ≤ 3.2966387) := by
  have h1 := lb28
  have h2 := lb27
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_27 : (0.6931471 * 3.2950066 * 27) ≤ Wf 27 ∧ Qf 27 ≤ (0.6931472 * (((27:ℝ) + 2) / ((27:ℝ) + 1)) + 3.3324456 * (3.2966387 - 0.6931471)) ∧ Pf 27 ≤ (0.6931472 * (((27:ℝ) + 2) / ((27:ℝ) + 1)) * 3.3324456 + 3.3324456 * (3.2966387 - 0.6931471) * (3.3324456 + 1)) ∧ 0 ≤ Qf 27 ∧ 0 ≤ Pf 27 := by
  have h := WQP_bounds 27 3.3319599 3.3324456 3.2950066 3.2966387 0.6931471 0.6931472 (by norm_num)
    nb_27.1 nb_27.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_27 : Pf 27 + Qf 27 ≤ Wf 27 ∧ Pf 27 ≤ Wf 27 * Real.log (((27:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 27 ∧ 0 ≤ Pf 27 := by
  have hw := wqp_27
  have hnb := nb_27
  have hWA : (0.6931471 * 3.2950066 * 27) * 3.3319599 ≤ Wf 27 * Real.log (((27:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((27:ℝ) + 2) / ((27:ℝ) + 1)) * 3.3324456 + 3.3324456 * (3.2966387 - 0.6931471) * (3.3324456 + 1)) + (0.6931472 * (((27:ℝ) + 2) / ((27:ℝ) + 1)) + 3.3324456 * (3.2966387 - 0.6931471)) ≤ (0.6931471 * 3.2950066 * 27) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((27:ℝ) + 2) / ((27:ℝ) + 1)) * 3.3324456 + 3.3324456 * (3.2966387 - 0.6931471) * (3.3324456 + 1)) ≤ (0.6931471 * 3.2950066 * 27) * 3.3319599 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_28 : ((3.3669871 : ℝ) ≤ Real.log ((((28 : ℕ) : ℝ)) + 1) ∧ Real.log ((((28 : ℕ) : ℝ)) + 1) ≤ 3.3675972)
    ∧ ((3.3319599 : ℝ) ≤ Real.log (((28 : ℕ) : ℝ)) ∧ Real.log (((28 : ℕ) : ℝ)) ≤ 3.3324456) := by
  have h1 := lb29
  have h2 := lb28
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_28 : (0.6931471 * 3.3319599 * 28) ≤ Wf 28 ∧ Qf 28 ≤ (0.6931472 * (((28:ℝ) + 2) / ((28:ℝ) + 1)) + 3.3675972 * (3.3324456 - 0.6931471)) ∧ Pf 28 ≤ (0.6931472 * (((28:ℝ) + 2) / ((28:ℝ) + 1)) * 3.3675972 + 3.3675972 * (3.3324456 - 0.6931471) * (3.3675972 + 1)) ∧ 0 ≤ Qf 28 ∧ 0 ≤ Pf 28 := by
  have h := WQP_bounds 28 3.3669871 3.3675972 3.3319599 3.3324456 0.6931471 0.6931472 (by norm_num)
    nb_28.1 nb_28.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_28 : Pf 28 + Qf 28 ≤ Wf 28 ∧ Pf 28 ≤ Wf 28 * Real.log (((28:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 28 ∧ 0 ≤ Pf 28 := by
  have hw := wqp_28
  have hnb := nb_28
  have hWA : (0.6931471 * 3.3319599 * 28) * 3.3669871 ≤ Wf 28 * Real.log (((28:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((28:ℝ) + 2) / ((28:ℝ) + 1)) * 3.3675972 + 3.3675972 * (3.3324456 - 0.6931471) * (3.3675972 + 1)) + (0.6931472 * (((28:ℝ) + 2) / ((28:ℝ) + 1)) + 3.3675972 * (3.3324456 - 0.6931471)) ≤ (0.6931471 * 3.3319599 * 28) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((28:ℝ) + 2) / ((28:ℝ) + 1)) * 3.3675972 + 3.3675972 * (3.3324456 - 0.6931471) * (3.3675972 + 1)) ≤ (0.6931471 * 3.3319599 * 28) * 3.3669871 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_29 : ((3.4008255 : ℝ) ≤ Real.log ((((29 : ℕ) : ℝ)) + 1) ∧ Real.log ((((29 : ℕ) : ℝ)) + 1) ≤ 3.4015581)
    ∧ ((3.3669871 : ℝ) ≤ Real.log (((29 : ℕ) : ℝ)) ∧ Real.log (((29 : ℕ) : ℝ)) ≤ 3.3675972) := by
  have h1 := lb30
  have h2 := lb29
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_29 : (0.6931471 * 3.3669871 * 29) ≤ Wf 29 ∧ Qf 29 ≤ (0.6931472 * (((29:ℝ) + 2) / ((29:ℝ) + 1)) + 3.4015581 * (3.3675972 - 0.6931471)) ∧ Pf 29 ≤ (0.6931472 * (((29:ℝ) + 2) / ((29:ℝ) + 1)) * 3.4015581 + 3.4015581 * (3.3675972 - 0.6931471) * (3.4015581 + 1)) ∧ 0 ≤ Qf 29 ∧ 0 ≤ Pf 29 := by
  have h := WQP_bounds 29 3.4008255 3.4015581 3.3669871 3.3675972 0.6931471 0.6931472 (by norm_num)
    nb_29.1 nb_29.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_29 : Pf 29 + Qf 29 ≤ Wf 29 ∧ Pf 29 ≤ Wf 29 * Real.log (((29:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 29 ∧ 0 ≤ Pf 29 := by
  have hw := wqp_29
  have hnb := nb_29
  have hWA : (0.6931471 * 3.3669871 * 29) * 3.4008255 ≤ Wf 29 * Real.log (((29:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((29:ℝ) + 2) / ((29:ℝ) + 1)) * 3.4015581 + 3.4015581 * (3.3675972 - 0.6931471) * (3.4015581 + 1)) + (0.6931472 * (((29:ℝ) + 2) / ((29:ℝ) + 1)) + 3.4015581 * (3.3675972 - 0.6931471)) ≤ (0.6931471 * 3.3669871 * 29) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((29:ℝ) + 2) / ((29:ℝ) + 1)) * 3.4015581 + 3.4015581 * (3.3675972 - 0.6931471) * (3.4015581 + 1)) ≤ (0.6931471 * 3.3669871 * 29) * 3.4008255 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_30 : ((3.4338006 : ℝ) ≤ Real.log ((((30 : ℕ) : ℝ)) + 1) ∧ Real.log ((((30 : ℕ) : ℝ)) + 1) ≤ 3.4341681)
    ∧ ((3.4008255 : ℝ) ≤ Real.log (((30 : ℕ) : ℝ)) ∧ Real.log (((30 : ℕ) : ℝ)) ≤ 3.4015581) := by
  have h1 := lb31
  have h2 := lb30
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_30 : (0.6931471 * 3.4008255 * 30) ≤ Wf 30 ∧ Qf 30 ≤ (0.6931472 * (((30:ℝ) + 2) / ((30:ℝ) + 1)) + 3.4341681 * (3.4015581 - 0.6931471)) ∧ Pf 30 ≤ (0.6931472 * (((30:ℝ) + 2) / ((30:ℝ) + 1)) * 3.4341681 + 3.4341681 * (3.4015581 - 0.6931471) * (3.4341681 + 1)) ∧ 0 ≤ Qf 30 ∧ 0 ≤ Pf 30 := by
  have h := WQP_bounds 30 3.4338006 3.4341681 3.4008255 3.4015581 0.6931471 0.6931472 (by norm_num)
    nb_30.1 nb_30.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_30 : Pf 30 + Qf 30 ≤ Wf 30 ∧ Pf 30 ≤ Wf 30 * Real.log (((30:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 30 ∧ 0 ≤ Pf 30 := by
  have hw := wqp_30
  have hnb := nb_30
  have hWA : (0.6931471 * 3.4008255 * 30) * 3.4338006 ≤ Wf 30 * Real.log (((30:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((30:ℝ) + 2) / ((30:ℝ) + 1)) * 3.4341681 + 3.4341681 * (3.4015581 - 0.6931471) * (3.4341681 + 1)) + (0.6931472 * (((30:ℝ) + 2) / ((30:ℝ) + 1)) + 3.4341681 * (3.4015581 - 0.6931471)) ≤ (0.6931471 * 3.4008255 * 30) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((30:ℝ) + 2) / ((30:ℝ) + 1)) * 3.4341681 + 3.4341681 * (3.4015581 - 0.6931471) * (3.4341681 + 1)) ≤ (0.6931471 * 3.4008255 * 30) * 3.4338006 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_31 : ((3.4657353 : ℝ) ≤ Real.log ((((31 : ℕ) : ℝ)) + 1) ∧ Real.log ((((31 : ℕ) : ℝ)) + 1) ≤ 3.4657362)
    ∧ ((3.4338006 : ℝ) ≤ Real.log (((31 : ℕ) : ℝ)) ∧ Real.log (((31 : ℕ) : ℝ)) ≤ 3.4341681) := by
  have h1 := lb32
  have h2 := lb31
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_31 : (0.6931471 * 3.4338006 * 31) ≤ Wf 31 ∧ Qf 31 ≤ (0.6931472 * (((31:ℝ) + 2) / ((31:ℝ) + 1)) + 3.4657362 * (3.4341681 - 0.6931471)) ∧ Pf 31 ≤ (0.6931472 * (((31:ℝ) + 2) / ((31:ℝ) + 1)) * 3.4657362 + 3.4657362 * (3.4341681 - 0.6931471) * (3.4657362 + 1)) ∧ 0 ≤ Qf 31 ∧ 0 ≤ Pf 31 := by
  have h := WQP_bounds 31 3.4657353 3.4657362 3.4338006 3.4341681 0.6931471 0.6931472 (by norm_num)
    nb_31.1 nb_31.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_31 : Pf 31 + Qf 31 ≤ Wf 31 ∧ Pf 31 ≤ Wf 31 * Real.log (((31:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 31 ∧ 0 ≤ Pf 31 := by
  have hw := wqp_31
  have hnb := nb_31
  have hWA : (0.6931471 * 3.4338006 * 31) * 3.4657353 ≤ Wf 31 * Real.log (((31:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((31:ℝ) + 2) / ((31:ℝ) + 1)) * 3.4657362 + 3.4657362 * (3.4341681 - 0.6931471) * (3.4657362 + 1)) + (0.6931472 * (((31:ℝ) + 2) / ((31:ℝ) + 1)) + 3.4657362 * (3.4341681 - 0.6931471)) ≤ (0.6931471 * 3.4338006 * 31) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((31:ℝ) + 2) / ((31:ℝ) + 1)) * 3.4657362 + 3.4657362 * (3.4341681 - 0.6931471) * (3.4657362 + 1)) ≤ (0.6931471 * 3.4338006 * 31) * 3.4657353 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem nb_32 : ((3.4960273 : ℝ) ≤ Real.log ((((32 : ℕ) : ℝ)) + 1) ∧ Real.log ((((32 : ℕ) : ℝ)) + 1) ≤ 3.4969728)
    ∧ ((3.4657353 : ℝ) ≤ Real.log (((32 : ℕ) : ℝ)) ∧ Real.log (((32 : ℕ) : ℝ)) ≤ 3.4657362) := by
  have h1 := lb33
  have h2 := lb32
  push_cast; norm_num at h1 h2 ⊢
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩


theorem wqp_32 : (0.6931471 * 3.4657353 * 32) ≤ Wf 32 ∧ Qf 32 ≤ (0.6931472 * (((32:ℝ) + 2) / ((32:ℝ) + 1)) + 3.4969728 * (3.4657362 - 0.6931471)) ∧ Pf 32 ≤ (0.6931472 * (((32:ℝ) + 2) / ((32:ℝ) + 1)) * 3.4969728 + 3.4969728 * (3.4657362 - 0.6931471) * (3.4969728 + 1)) ∧ 0 ≤ Qf 32 ∧ 0 ≤ Pf 32 := by
  have h := WQP_bounds 32 3.4960273 3.4969728 3.4657353 3.4657362 0.6931471 0.6931472 (by norm_num)
    nb_32.1 nb_32.2 lb2 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h ⊢
  exact h


theorem unif_32 : Pf 32 + Qf 32 ≤ Wf 32 ∧ Pf 32 ≤ Wf 32 * Real.log (((32:ℕ):ℝ) + 1) ∧ 0 ≤ Qf 32 ∧ 0 ≤ Pf 32 := by
  have hw := wqp_32
  have hnb := nb_32
  have hWA : (0.6931471 * 3.4657353 * 32) * 3.4960273 ≤ Wf 32 * Real.log (((32:ℕ):ℝ) + 1) :=
    mul_le_mul hw.1 hnb.1.1 (by norm_num) (le_trans (by norm_num) hw.1)
  refine ⟨?_, ?_, hw.2.2.2.1, hw.2.2.2.2⟩
  · have : (0.6931472 * (((32:ℝ) + 2) / ((32:ℝ) + 1)) * 3.4969728 + 3.4969728 * (3.4657362 - 0.6931471) * (3.4969728 + 1)) + (0.6931472 * (((32:ℝ) + 2) / ((32:ℝ) + 1)) + 3.4969728 * (3.4657362 - 0.6931471)) ≤ (0.6931471 * 3.4657353 * 32) := by norm_num
    have h1 := hw.1; have h2 := hw.2.1; have h3 := hw.2.2.1
    norm_num at h1 h2 h3 this ⊢; linarith
  · have : (0.6931472 * (((32:ℝ) + 2) / ((32:ℝ) + 1)) * 3.4969728 + 3.4969728 * (3.4657362 - 0.6931471) * (3.4969728 + 1)) ≤ (0.6931471 * 3.4657353 * 32) * 3.4960273 := by norm_num
    have h3 := hw.2.2.1
    norm_num at h3 this hWA ⊢; linarith


theorem starR1_ge3 (n S r : ℕ) (hn : 3 ≤ n) (hS : n + 2 ≤ S) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    StarR1 n S r := by
  by_cases h3 : n = 3 ∧ S ≤ 17
  · obtain ⟨rfl, hS17⟩ := h3
    interval_cases S <;> interval_cases r
    · exact sr1_3_5_1
    · exact sr1_3_5_2
    · exact sr1_3_5_3
    · exact sr1_3_6_1
    · exact sr1_3_6_2
    · exact sr1_3_6_3
    · exact sr1_3_7_1
    · exact sr1_3_7_2
    · exact sr1_3_7_3
    · exact sr1_3_8_1
    · exact sr1_3_8_2
    · exact sr1_3_8_3
    · exact sr1_3_9_1
    · exact sr1_3_9_2
    · exact sr1_3_9_3
    · exact sr1_3_10_1
    · exact sr1_3_10_2
    · exact sr1_3_10_3
    · exact sr1_3_11_1
    · exact sr1_3_11_2
    · exact sr1_3_11_3
    · exact sr1_3_12_1
    · exact sr1_3_12_2
    · exact sr1_3_12_3
    · exact sr1_3_13_1
    · exact sr1_3_13_2
    · exact sr1_3_13_3
    · exact sr1_3_14_1
    · exact sr1_3_14_2
    · exact sr1_3_14_3
    · exact sr1_3_15_1
    · exact sr1_3_15_2
    · exact sr1_3_15_3
    · exact sr1_3_16_1
    · exact sr1_3_16_2
    · exact sr1_3_16_3
    · exact sr1_3_17_1
    · exact sr1_3_17_2
    · exact sr1_3_17_3
  · have hGA1 : GA n S 1 := by
      by_cases h6 : 6 ≤ n
      · exact GA1_large n S h6 hS
      · interval_cases n
        · exact ga1_3 S hS
        · exact ga1_4 S hS
        · exact ga1_5 S hS
    have hGAn : GA n S n := by
      by_cases h33 : 33 ≤ n
      · obtain ⟨a, b, c, d⟩ := unif_large n h33
        exact GAn_of_Y n S hn hS (Y_uniform n S hn hS a b c d)
      · by_cases h17 : 17 ≤ n
        · interval_cases n
          · obtain ⟨a, b, c, d⟩ := unif_17
            exact GAn_of_Y 17 S hn hS (Y_uniform 17 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_18
            exact GAn_of_Y 18 S hn hS (Y_uniform 18 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_19
            exact GAn_of_Y 19 S hn hS (Y_uniform 19 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_20
            exact GAn_of_Y 20 S hn hS (Y_uniform 20 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_21
            exact GAn_of_Y 21 S hn hS (Y_uniform 21 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_22
            exact GAn_of_Y 22 S hn hS (Y_uniform 22 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_23
            exact GAn_of_Y 23 S hn hS (Y_uniform 23 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_24
            exact GAn_of_Y 24 S hn hS (Y_uniform 24 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_25
            exact GAn_of_Y 25 S hn hS (Y_uniform 25 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_26
            exact GAn_of_Y 26 S hn hS (Y_uniform 26 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_27
            exact GAn_of_Y 27 S hn hS (Y_uniform 27 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_28
            exact GAn_of_Y 28 S hn hS (Y_uniform 28 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_29
            exact GAn_of_Y 29 S hn hS (Y_uniform 29 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_30
            exact GAn_of_Y 30 S hn hS (Y_uniform 30 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_31
            exact GAn_of_Y 31 S hn hS (Y_uniform 31 S hn hS a b c d)
          · obtain ⟨a, b, c, d⟩ := unif_32
            exact GAn_of_Y 32 S hn hS (Y_uniform 32 S hn hS a b c d)
        · interval_cases n
          · have h18 : 18 ≤ S := by omega
            by_cases hS45 : S ≤ 45
            · interval_cases S
              · exact gan_3_18
              · exact gan_3_19
              · exact gan_3_20
              · exact gan_3_21
              · exact gan_3_22
              · exact gan_3_23
              · exact gan_3_24
              · exact gan_3_25
              · exact gan_3_26
              · exact gan_3_27
              · exact gan_3_28
              · exact gan_3_29
              · exact gan_3_30
              · exact gan_3_31
              · exact gan_3_32
              · exact gan_3_33
              · exact gan_3_34
              · exact gan_3_35
              · exact gan_3_36
              · exact gan_3_37
              · exact gan_3_38
              · exact gan_3_39
              · exact gan_3_40
              · exact gan_3_41
              · exact gan_3_42
              · exact gan_3_43
              · exact gan_3_44
              · exact gan_3_45
            · exact GAn_of_Y 3 S hn hS (yq_3_all S (by omega))
          · by_cases hS17 : S ≤ 17
            · interval_cases S
              · exact gan_4_6
              · exact gan_4_7
              · exact gan_4_8
              · exact gan_4_9
              · exact gan_4_10
              · exact gan_4_11
              · exact gan_4_12
              · exact gan_4_13
              · exact gan_4_14
              · exact gan_4_15
              · exact gan_4_16
              · exact gan_4_17
            · exact GAn_of_Y 4 S hn hS (yq_4_all S (by omega))
          · exact GAn_of_Y 5 S hn hS (yq_5_all S (by omega))
          · exact GAn_of_Y 6 S hn hS (yq_6_all S (by omega))
          · exact GAn_of_Y 7 S hn hS (yq_7_all S (by omega))
          · exact GAn_of_Y 8 S hn hS (yq_8_all S (by omega))
          · exact GAn_of_Y 9 S hn hS (yq_9_all S (by omega))
          · exact GAn_of_Y 10 S hn hS (yq_10_all S (by omega))
          · exact GAn_of_Y 11 S hn hS (yq_11_all S (by omega))
          · exact GAn_of_Y 12 S hn hS (yq_12_all S (by omega))
          · exact GAn_of_Y 13 S hn hS (yq_13_all S (by omega))
          · exact GAn_of_Y 14 S hn hS (yq_14_all S (by omega))
          · exact GAn_of_Y 15 S hn hS (yq_15_all S (by omega))
          · exact GAn_of_Y 16 S hn hS (yq_16_all S (by omega))
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hrn' : (r : ℝ) ≤ n := by exact_mod_cast hrn
    exact starR1_of_GA n S r hn hS hr1 hrn (GA_interp n S r hn1 hr1' hrn' hGA1 hGAn)


theorem HR1_all (n S r : ℕ) (hn : 2 ≤ n) (hS : n + 2 ≤ S) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (h2 : 2 * (n + 1) ≤ S + r) : StarR1 n S r := by
  by_cases h : n = 2
  · subst h; exact starR1_two S r (by omega) hr1 hrn (by omega)
  · exact starR1_ge3 n S r (by omega) hS hr1 hrn


theorem HR0_all (n t S : ℕ) (hn : 2 ≤ n) (ht : 2 ≤ t) (hS : (n + 1) * t ≤ S) : StarR0 n t S := by
  by_cases h : n = 2
  · subst h; exact starR0_two t S ht (by omega)
  · exact starR0_of_C0 n t S (by omega) ht hS (C0_all n (by omega))


end CSJCB0042


namespace Boundless.Problems.Curated.BroomTreeMinJ1

theorem star_leafCount (k : ℕ) : (starTree k).leafCount = k := by
  simp [starTree, RootedTree.leafCount, List.map_replicate, List.sum_replicate]

theorem broom_leafCount (m k : ℕ) : (broomTree m k).leafCount = m + k := by
  induction m with
  | zero => simp [broomTree, star_leafCount]
  | succ m ih =>
    simp only [broomTree, RootedTree.leafCount, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil] at ih ⊢
    rw [ih]; omega

theorem star_noUnary (k : ℕ) (hk : 2 ≤ k) : (starTree k).noUnary := by
  simp only [starTree, RootedTree.noUnary]
  refine ⟨by simpa using hk, ?_⟩
  intro c hc
  rw [List.eq_of_mem_replicate hc, RootedTree.noUnary]; trivial

theorem broom_noUnary (m k : ℕ) (hk : 2 ≤ k) : (broomTree m k).noUnary := by
  induction m with
  | zero => exact star_noUnary k hk
  | succ m ih =>
    simp only [broomTree]
    rw [RootedTree.noUnary]
    refine ⟨by simp, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [RootedTree.noUnary]; trivial
    · exact ih

theorem star_j1Den (k : ℕ) : (starTree k).j1Den = k := by
  have : (starTree k).j1Den = ((starTree k).leafCount : ℝ) := by
    simp [starTree, RootedTree.j1Den, List.map_replicate, List.sum_replicate]
  rw [this, star_leafCount]

/-- `2 · j1Den(B(m,k)) = 2k + (m+k)(m+k+1) - k(k+1)`. -/
theorem broom_j1Den (m k : ℕ) :
    2 * (broomTree m k).j1Den = 2 * k + ((m + k : ℝ) * (m + k + 1) - k * (k + 1)) := by
  induction m with
  | zero => simp [broomTree, star_j1Den]
  | succ m ih =>
    have hl := broom_leafCount (m + 1) k
    have hd : (broomTree (m + 1) k).j1Den
        = ((broomTree (m + 1) k).leafCount : ℝ) + (broomTree m k).j1Den := by
      simp [broomTree, RootedTree.j1Den]
    rw [hd, hl]
    push_cast
    linear_combination ih

theorem star_leafCount' (k : ℕ) : (starTree k).leafCount = k := by
  simp [starTree, RootedTree.leafCount, List.map_replicate, List.sum_replicate]

theorem star_j1Num (k : ℕ) (hk : 2 ≤ k) : (starTree k).j1Num = k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : Real.log k ≠ 0 := by
    have : (1 : ℝ) < k := by linarith
    exact ne_of_gt (Real.log_pos this)
  have hS : ((RootedTree.node (List.replicate k RootedTree.leaf)).leafCount : ℝ) = k := by
    have := star_leafCount' k; simp only [starTree] at this; rw [this]
  simp only [starTree, RootedTree.j1Num]
  rw [hS]
  simp only [List.length_replicate, List.map_replicate, List.sum_replicate, RootedTree.leafCount,
    Nat.cast_one, zero_lt_one]
  simp [RootedTree.j1Num]
  simp only [show 2 ≤ k from hk, show 0 < k by omega, and_self, ↓reduceIte]
  field_simp

/-- Closed form: `j1Num(B(m,k)) = k + ((m+k) log(m+k) - k log k)/log 2`. -/
theorem broom_j1Num (m k : ℕ) (hk : 2 ≤ k) :
    (broomTree m k).j1Num
      = k + (((m + k : ℕ) : ℝ) * Real.log ((m + k : ℕ) : ℝ) - (k : ℝ) * Real.log k) / Real.log 2 := by
  induction m with
  | zero => simp [broomTree, star_j1Num k hk]
  | succ m ih =>
    have hB := broom_leafCount m k
    have ha : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by
      have : 2 ≤ m + k := by omega
      exact_mod_cast (show 0 < m + k by omega)
    show (RootedTree.node [.leaf, broomTree m k]).j1Num = _
    simp only [RootedTree.j1Num, RootedTree.leafCount, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hB, List.length_cons, List.length_nil]
    simp only [ih]
    push_cast
    simp
    have ha' : (0 : ℝ) < (m : ℝ) + k := by exact_mod_cast ha
    simp only [show (0 : ℝ) < 1 + ((m : ℝ) + k) by linarith, ha', ↓reduceIte]
    rw [Real.log_div (ne_of_gt ha') (by linarith)]
    have e : ((m : ℝ) + 1 + k) = 1 + ((m : ℝ) + k) := by ring
    rw [e]
    have h2 : Real.log 2 ≠ 0 := by positivity
    field_simp
    ring


/-- `c_λ(k)`, the broom-dependent part of `F_λ(B(S-k,k))`. -/
noncomputable def cc (lam k : ℝ) : ℝ :=
  k * (1 - lam) - k * Real.log k / Real.log 2 + lam * k * (k + 1) / 2

/-- `F_λ(B(m,k)) = L(S) − λS(S+1)/2 + c_λ(k)` with `S = m + k`, `L(x) = x log₂ x`. -/
theorem broom_F (lam : ℝ) (m k : ℕ) (hk : 2 ≤ k) :
    (broomTree m k).j1Num - lam * (broomTree m k).j1Den
      = ((m + k : ℕ) : ℝ) * Real.log ((m + k : ℕ) : ℝ) / Real.log 2
        - lam * ((m + k : ℕ) : ℝ) * (((m + k : ℕ) : ℝ) + 1) / 2 + cc lam k := by
  rw [broom_j1Num m k hk]
  have hD := broom_j1Den m k
  have hD' : (broomTree m k).j1Den = (2 * k + ((m + k : ℝ) * (m + k + 1) - k * (k + 1))) / 2 := by
    linarith
  rw [hD']
  unfold cc
  push_cast
  ring


/-- The value `bfun λ S` is attained by a broom with `S` leaves. -/
theorem broom_attains (lam : ℝ) (S : ℕ) (hS : 2 ≤ S) :
    ∃ k, 2 ≤ k ∧ k ≤ S ∧
      (broomTree (S - k) k).j1Num - lam * (broomTree (S - k) k).j1Den = CSJCB0042.bfun lam S := by
  obtain ⟨k, hk, hkS, he⟩ := CSJCB0042.mm_eq lam S hS
  refine ⟨k, hk, hkS, ?_⟩
  rw [broom_F lam (S - k) k hk]
  have e : S - k + k = S := by omega
  rw [e]
  unfold CSJCB0042.bfun
  rw [he]
  unfold cc CSJCB0042.cc
  ring

theorem localSum_eq (S ld : ℝ) (hS : 0 < S) :
    ∀ l : List RootedTree, (∀ c ∈ l, 1 ≤ c.leafCount) →
      (l.map fun c =>
          if 0 < (c.leafCount : ℝ) then - (c.leafCount : ℝ) * (Real.log ((c.leafCount : ℝ) / S) / ld)
          else 0).sum
        = (((l.map RootedTree.leafCount).sum : ℕ) * Real.log S
            - (l.map fun c => (c.leafCount : ℝ) * Real.log (c.leafCount : ℝ)).sum) / ld
  | [], _ => by simp
  | c :: l, h => by
    have hc : (0 : ℝ) < (c.leafCount : ℝ) := by
      have := h c (by simp); exact_mod_cast this
    have ih := localSum_eq S ld hS l (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    simp only [hc, ↓reduceIte]
    rw [ih, Real.log_div hc.ne' hS.ne']
    push_cast
    ring

/-- Node formula: `j1Num(node cs) = (S log S − Σ s_j log s_j)/log d + Σ j1Num(c_j)`. -/
theorem j1Num_node (cs : List RootedTree) (h2 : 2 ≤ cs.length)
    (hpos : ∀ c ∈ cs, 1 ≤ c.leafCount) :
    (RootedTree.node cs).j1Num
      = (((RootedTree.node cs).leafCount : ℝ) * Real.log ((RootedTree.node cs).leafCount : ℝ)
          - (cs.map fun c => (c.leafCount : ℝ) * Real.log (c.leafCount : ℝ)).sum)
          / Real.log (cs.length : ℝ)
        + (cs.map RootedTree.j1Num).sum := by
  have hSn : 1 ≤ (RootedTree.node cs).leafCount := by
    match cs, h2 with
    | c :: _, _ =>
      have := hpos c (by simp)
      simp only [RootedTree.leafCount, List.map_cons, List.sum_cons]
      omega
  have hS : (0 : ℝ) < ((RootedTree.node cs).leafCount : ℝ) := by exact_mod_cast hSn
  rw [RootedTree.j1Num]
  dsimp only
  simp only [h2, hS, and_self, ↓reduceIte]
  rw [localSum_eq _ _ hS cs hpos]
  simp only [RootedTree.leafCount]


theorem noUnary_node' (cs : List RootedTree) :
    (RootedTree.node cs).noUnary ↔ 2 ≤ cs.length ∧ ∀ c ∈ cs, c.noUnary := by
  rw [RootedTree.noUnary]

theorem leafCount_pos' : ∀ T : RootedTree, T.noUnary → 1 ≤ T.leafCount
  | .leaf, _ => by simp [RootedTree.leafCount]
  | .node [], h => by simp [noUnary_node'] at h
  | .node (c :: rest), h => by
      have hc : c.noUnary := ((noUnary_node' _).1 h).2 c (by simp)
      have := leafCount_pos' c hc
      simp only [RootedTree.leafCount, List.map_cons, List.sum_cons]
      omega

theorem sum_le_aux (lam : ℝ) (b : ℕ → ℝ) :
    ∀ l : List RootedTree, (∀ c ∈ l, b c.leafCount ≤ c.j1Num - lam * c.j1Den) →
      ((l.map RootedTree.leafCount).map b).sum
        ≤ (l.map RootedTree.j1Num).sum - lam * (l.map RootedTree.j1Den).sum
  | [], _ => by simp
  | c :: l, h => by
    have h1 := h c (by simp)
    have ih := sum_le_aux lam b l (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons]
    nlinarith

/-- Bellman induction: if `b` satisfies the one-node inequality (BI) for every list of child
sizes, then `b(leafCount T) ≤ j1Num T − λ·j1Den T` for every tree without unary nodes. -/
theorem bellman_induction (lam : ℝ) (b : ℕ → ℝ) (hb1 : b 1 ≤ 0)
    (hBI : ∀ l : List ℕ, 2 ≤ l.length → (∀ s ∈ l, 1 ≤ s) →
      b l.sum ≤ (((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ)
          - (l.map fun s : ℕ => (s : ℝ) * Real.log (s : ℝ)).sum) / Real.log (l.length : ℝ)
        - lam * ((l.sum : ℕ) : ℝ) + (l.map b).sum) :
    ∀ T : RootedTree, T.noUnary → b T.leafCount ≤ T.j1Num - lam * T.j1Den
  | .leaf, _ => by simpa [RootedTree.leafCount, RootedTree.j1Num, RootedTree.j1Den] using hb1
  | .node cs, h => by
    have h' := (noUnary_node' cs).1 h
    have hpos : ∀ c ∈ cs, 1 ≤ c.leafCount := fun c hc => leafCount_pos' c (h'.2 c hc)
    have hrec : ∀ c ∈ cs, b c.leafCount ≤ c.j1Num - lam * c.j1Den := by
      intro c hc
      have := List.sizeOf_lt_of_mem hc
      exact bellman_induction lam b hb1 hBI c (h'.2 c hc)
    have hl : 2 ≤ (cs.map RootedTree.leafCount).length := by simpa using h'.1
    have hl1 : ∀ s ∈ cs.map RootedTree.leafCount, 1 ≤ s := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
      exact hpos c hc
    have key := hBI _ hl hl1
    have hsum := sum_le_aux lam b cs hrec
    rw [j1Num_node cs h'.1 hpos]
    have hD : (RootedTree.node cs).j1Den
        = ((RootedTree.node cs).leafCount : ℝ) + (cs.map RootedTree.j1Den).sum := by
      rw [RootedTree.j1Den]
    rw [hD]
    rw [List.map_map, List.map_map, List.length_map] at key
    have e : (RootedTree.node cs).leafCount = (cs.map RootedTree.leafCount).sum := by
      rw [RootedTree.leafCount]
    rw [e]
    simp only [List.map_map] at hsum
    have e2 : (List.map ((fun s : ℕ => (s : ℝ) * Real.log (s : ℝ)) ∘ RootedTree.leafCount) cs)
        = cs.map (fun c => (c.leafCount : ℝ) * Real.log (c.leafCount : ℝ)) := rfl
    rw [e2] at key
    linarith
termination_by T => sizeOf T
decreasing_by simp_wf; omega

theorem j1Den_nonneg : ∀ T : RootedTree, 0 ≤ T.j1Den
  | .leaf => by simp [RootedTree.j1Den]
  | .node cs => by
      rw [RootedTree.j1Den]
      have : 0 ≤ (cs.map RootedTree.j1Den).sum := by
        apply List.sum_nonneg
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        have := List.sizeOf_lt_of_mem hc
        exact j1Den_nonneg c
      positivity
termination_by T => sizeOf T
decreasing_by simp_wf; have := List.sizeOf_lt_of_mem hc; omega

theorem j1Den_pos_of_two_le (T : RootedTree) (h2 : 2 ≤ T.leafCount) : 0 < T.j1Den := by
  cases T with
  | leaf => simp [RootedTree.leafCount] at h2
  | node cs =>
    rw [RootedTree.j1Den]
    have h0 : 0 ≤ (cs.map RootedTree.j1Den).sum :=
      List.sum_nonneg (by
        intro x hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
        exact j1Den_nonneg c)
    have : (2 : ℝ) ≤ ((RootedTree.node cs).leafCount : ℝ) := by exact_mod_cast h2
    linarith

/-- Parametric (Dinkelbach) reduction: if, at `λ = J¹(B(n-k,k))` with `B(n-k,k)` the best broom,
every tree is dominated in `j1Num - λ·j1Den` by some broom, then the `n`-instance of `Goal` holds. -/
theorem goal_of_param (n k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hbest : ∀ k', 2 ≤ k' → k' ≤ n →
      (broomTree (n - k) k).j1Index ≤ (broomTree (n - k') k').j1Index)
    (hP : ∀ T : RootedTree, T.noUnary → T.leafCount = n →
      ∃ k', 2 ≤ k' ∧ k' ≤ n ∧
        (broomTree (n - k') k').j1Num - (broomTree (n - k) k).j1Index * (broomTree (n - k') k').j1Den
          ≤ T.j1Num - (broomTree (n - k) k).j1Index * T.j1Den)
    (hBleaf : ∀ k', 2 ≤ k' → k' ≤ n → (broomTree (n - k') k').leafCount = n) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧
      ∀ T : RootedTree, T.noUnary → T.leafCount = n →
        (broomTree (n - k) k).j1Index ≤ T.j1Index := by
  refine ⟨k, hk2, hkn, fun T hT hTn => ?_⟩
  set lam := (broomTree (n - k) k).j1Index
  obtain ⟨k', hk'2, hk'n, hle⟩ := hP T hT hTn
  have hDB : 0 < (broomTree (n - k') k').j1Den :=
    j1Den_pos_of_two_le _ (by rw [hBleaf k' hk'2 hk'n]; omega)
  have hDT : 0 < T.j1Den := j1Den_pos_of_two_le _ (by omega)
  have h1 : lam ≤ (broomTree (n - k') k').j1Num / (broomTree (n - k') k').j1Den :=
    hbest k' hk'2 hk'n
  have h2 : 0 ≤ (broomTree (n - k') k').j1Num - lam * (broomTree (n - k') k').j1Den := by
    rw [le_div_iff₀ hDB] at h1; linarith
  show lam ≤ T.j1Num / T.j1Den
  rw [le_div_iff₀ hDT]; linarith


theorem star_J_one (n : ℕ) (hn : 2 ≤ n) : (broomTree 0 n).j1Index = 1 := by
  have h1 : (broomTree 0 n).j1Num = n := by simpa [broomTree] using star_j1Num n hn
  have h2 : (broomTree 0 n).j1Den = n := by simpa [broomTree] using star_j1Den n
  have : (n : ℝ) ≠ 0 := by positivity
  rw [RootedTree.j1Index, h1, h2, div_self this]

theorem broom_j1Num_nonneg (m k : ℕ) (hk : 2 ≤ k) : 0 ≤ (broomTree m k).j1Num := by
  rw [broom_j1Num m k hk]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkm : (k : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ m + k)
  have hlog : Real.log k ≤ Real.log ((m + k : ℕ) : ℝ) := Real.log_le_log (by linarith) hkm
  have hlk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk1
  have : (k : ℝ) * Real.log k ≤ ((m + k : ℕ) : ℝ) * Real.log ((m + k : ℕ) : ℝ) :=
    mul_le_mul hkm hlog hlk (by linarith)
  have : 0 ≤ (((m + k : ℕ) : ℝ) * Real.log ((m + k : ℕ) : ℝ) - k * Real.log k) / Real.log 2 :=
    div_nonneg (by linarith) hl2.le
  positivity

/-- **Conditional resolution of Conjecture 5.** `Goal` follows from the `m`-form of the Bellman
inequality for lists of at least three child sizes. -/
theorem goal_of_BI3
    (hBI3 : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → ∀ l : List ℕ, 3 ≤ l.length → (∀ s ∈ l, 1 ≤ s) →
      CSJCB0042.BIm lam l) : Goal := by
  intro n hn
  obtain ⟨k, hkmem, hkmin⟩ := (Finset.Icc 2 n).exists_min_image
    (fun k => (broomTree (n - k) k).j1Index) ⟨2, by simp [Finset.mem_Icc]; omega⟩
  simp only [Finset.mem_Icc] at hkmem
  have hbest : ∀ k', 2 ≤ k' → k' ≤ n →
      (broomTree (n - k) k).j1Index ≤ (broomTree (n - k') k').j1Index :=
    fun k' h1 h2 => hkmin k' (by simp [Finset.mem_Icc]; omega)
  set lam := (broomTree (n - k) k).j1Index with hlam
  have hlam1 : lam ≤ 1 := by
    have := hbest n hn le_rfl
    rw [Nat.sub_self, star_J_one n hn] at this
    exact this
  have hlam0 : 0 ≤ lam := by
    have hD : 0 < (broomTree (n - k) k).j1Den :=
      j1Den_pos_of_two_le _ (by rw [broom_leafCount]; omega)
    exact div_nonneg (broom_j1Num_nonneg _ _ hkmem.1) hD.le
  have hBleaf : ∀ k', 2 ≤ k' → k' ≤ n → (broomTree (n - k') k').leafCount = n := by
    intro k' _ h2; rw [broom_leafCount]; omega
  have hb : ∀ l : List ℕ, 2 ≤ l.length → (∀ s ∈ l, 1 ≤ s) →
      CSJCB0042.bfun lam l.sum ≤ (((l.sum : ℕ) : ℝ) * Real.log ((l.sum : ℕ) : ℝ)
          - (l.map fun s : ℕ => (s : ℝ) * Real.log (s : ℝ)).sum) / Real.log (l.length : ℝ)
        - lam * ((l.sum : ℕ) : ℝ) + (l.map (CSJCB0042.bfun lam)).sum := by
    intro l hl hpos
    apply CSJCB0042.glue lam l hl
    rcases Nat.lt_or_ge l.length 3 with h3 | h3
    · match l, hl, hpos with
      | [s1, s2], _, hpos =>
        exact CSJCB0042.BIm_pair lam hlam0 hlam1 s1 s2 (hpos s1 (by simp)) (hpos s2 (by simp))
      | [], hl, _ => simp at hl
      | [_], hl, _ => simp at hl
      | _ :: _ :: _ :: _, _, _ => simp at h3; omega
    · exact hBI3 lam hlam0 hlam1 l h3 hpos
  refine goal_of_param n k hkmem.1 hkmem.2 hbest ?_ hBleaf
  intro T hT hTn
  have hT' := bellman_induction lam (CSJCB0042.bfun lam) (by rw [CSJCB0042.bfun_one]) hb T hT
  rw [hTn] at hT'
  obtain ⟨k', hk'2, hk'n, he⟩ := broom_attains lam n hn
  exact ⟨k', hk'2, hk'n, by rw [he]; exact hT'⟩

/-- **Conjecture 5 reduced to the λ-free inequality (★)** (`CSJCB0042.StarIneq`). -/
theorem goal_of_star
    (HS : ∀ (t : ℕ) (rest : List ℕ), 2 ≤ rest.length → (∀ s ∈ t :: rest, 1 ≤ s) →
      (∀ s ∈ rest, t ≤ s) → (t :: rest).count 1 < (t :: rest).sum → CSJCB0042.StarIneq t rest) :
    Goal :=
  goal_of_BI3 (fun lam h0 h1 l hl hpos =>
    CSJCB0042.BIm_all lam h0 h1
      (fun a t R d ha hat hd hdR hcc => CSJCB0042.lemmaR lam a t R d ha hat hd hdR hcc)
      HS l (by omega) hpos)


/-- **Conjecture 5 (as formalised) holds.** -/
theorem goal_proved : Goal :=
  goal_of_star (fun t rest h1 h2 h3 h4 =>
    CSJCB0042.star_of_R CSJCB0042.HR1_all CSJCB0042.HR0_all t rest h1 h2 h3 h4)

end Boundless.Problems.Curated.BroomTreeMinJ1


theorem BR.solution : Boundless.Problems.Curated.BroomTreeMinJ1.Goal :=
  Boundless.Problems.Curated.BroomTreeMinJ1.goal_proved
