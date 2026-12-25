import Boundless.Problems.Curated.ShellsortWorstCase
import Mathlib.Tactic

/-!
Proof of `Boundless.Problems.Curated.ShellsortWorstCase.Upper`:
Pratt's theorem (Shellsort and Sorting Networks, report STAN-CS-72-260, Stanford, 1972)
that Shellsort with the 3-smooth increments `2^a * 3^b <= N` has worst-case cost
`O(N (log N)^2)`.
-/

namespace CsASys0023Upper

open Boundless.Problems.Curated.ShellsortWorstCase

/-- `HSorted N h v` holds when every `h`-step pair in `[0, N)` is ordered. -/
def HSorted (N h : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, i + h < N → v i ≤ v (i + h)

private lemma HSorted_mul {N h : ℕ} {v : ℕ → ℕ} (hs : HSorted N h v) :
    ∀ m i : ℕ, i + m * h < N → v i ≤ v (i + m * h)
  | 0, i, _ => by simp only [Nat.zero_mul, Nat.add_zero, le_refl]
  | m + 1, i, hi => by
      have h1 : i + m * h < N := by
        have : m * h ≤ (m + 1) * h := Nat.mul_le_mul_right h (Nat.le_succ m)
        omega
      have h2 := HSorted_mul hs m i h1
      have heq : i + (m + 1) * h = i + m * h + h := by rw [Nat.succ_mul, Nat.add_assoc]
      have h3 := hs (i + m * h) (by rw [← heq]; exact hi)
      rw [heq]
      exact le_trans h2 h3

private lemma HSorted_of_ge {N k : ℕ} (hk : N ≤ k) (v : ℕ → ℕ) : HSorted N k v := by
  intro i hi
  omega

private lemma hsorted_two_three_ge2 {N h : ℕ} {v : ℕ → ℕ}
    (h2 : HSorted N (2 * h) v) (h3 : HSorted N (3 * h) v) :
    ∀ m i : ℕ, 2 ≤ m → i + m * h < N → v i ≤ v (i + m * h) := by
  intro m i hm hi
  by_cases heven : m % 2 = 0
  · obtain ⟨q, hq⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
    have heq : i + m * h = i + q * (2 * h) := by rw [hq]; ring
    rw [heq]
    exact HSorted_mul h2 q i (by rw [← heq]; exact hi)
  · obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 3 := ⟨(m - 3) / 2, by omega⟩
    have hmid : i + q * (2 * h) < N := by
      have : q * (2 * h) ≤ m * h := by
        rw [hq]
        nlinarith
      omega
    have hA := HSorted_mul h2 q i hmid
    have heq : i + m * h = (i + q * (2 * h)) + 3 * h := by rw [hq]; ring
    rw [heq]
    exact le_trans hA (h3 (i + q * (2 * h)) (by rw [← heq]; exact hi))

private lemma runCount_append (l₁ l₂ : List (ℕ × ℕ)) (v : ℕ → ℕ) :
    runCount (l₁ ++ l₂) v =
      let r := runCount l₁ v
      ( (runCount l₂ r.1).1, r.2 + (runCount l₂ r.1).2 ) := by
  induction l₁ generalizing v with
  | nil =>
      simp only [List.nil_append, runCount, Nat.zero_add]
  | cons p rest ih =>
      rcases p with ⟨i, j⟩
      rw [List.cons_append]
      dsimp only [runCount]
      rw [ih]
      dsimp only
      exact Prod.ext rfl (by omega)

private lemma compareExchange_le {i j : ℕ} (hij : i ≠ j) (v : ℕ → ℕ) :
    compareExchange i j v i ≤ compareExchange i j v j := by
  simp only [compareExchange, ↓reduceIte, hij.symm]
  exact min_le_max

private lemma compareExchange_other {i j k : ℕ} (hki : k ≠ i) (hkj : k ≠ j) (v : ℕ → ℕ) :
    compareExchange i j v k = v k := by
  simp only [compareExchange, hki, hkj, ↓reduceIte]

private lemma compareExchange_eq_self {i j : ℕ} {v : ℕ → ℕ} (hv : v i ≤ v j) :
    compareExchange i j v = v := by
  funext k
  dsimp only [compareExchange]
  split_ifs with h1 h2
  · rw [h1, min_eq_left hv]
  · rw [h2, max_eq_right hv]
  · rfl

private lemma compareExchange_swap_val {i j : ℕ} {v : ℕ → ℕ} (hij : i ≠ j) (hv : v j < v i) :
    compareExchange i j v i = v j ∧ compareExchange i j v j = v i := by
  refine ⟨?_, ?_⟩
  · simp only [compareExchange, ↓reduceIte]
    exact min_eq_right (le_of_lt hv)
  · simp only [compareExchange, hij.symm, ↓reduceIte]
    exact max_eq_left (le_of_lt hv)

private def swapFun (i j x : ℕ) : ℕ :=
  if x = i then j else if x = j then i else x

private lemma swapFun_invol (i j x : ℕ) : swapFun i j (swapFun i j x) = x := by
  dsimp only [swapFun]
  split_ifs <;> omega

private lemma compareExchange_comp_swap {i j : ℕ} {v : ℕ → ℕ} (hij : i ≠ j) (hv : v j < v i)
    (x : ℕ) : compareExchange i j v (swapFun i j x) = v x := by
  obtain ⟨hci, hcj⟩ := compareExchange_swap_val hij hv
  dsimp only [swapFun]
  split_ifs with h1 h2
  · rw [h1, hcj]
  · rw [h2, hci]
  · exact compareExchange_other h1 h2 v

private lemma eq_add_mul_of_mod_eq {x y h : ℕ} (hxy : x % h = y % h) (hle : x ≤ y) :
    ∃ m : ℕ, y = x + m * h := by
  by_cases hh : h = 0
  · subst hh; simp only [Nat.mod_zero] at hxy; exact ⟨0, by omega⟩
  · have hmod := Nat.sub_mod_eq_zero_of_mod_eq hxy.symm
    have hdiv := Nat.div_add_mod (y - x) h
    rw [hmod, Nat.add_zero] at hdiv
    refine ⟨(y - x) / h, ?_⟩
    rw [Nat.mul_comm]
    omega

private lemma div_mul_lt_of_lt_div {q M h : ℕ} (hh : 1 ≤ h) (hq : q < M / h) :
    q * h + M % h < M := by
  have h1 : (q + 1) * h ≤ (M / h) * h := Nat.mul_le_mul_right h hq
  have h2 := Nat.div_add_mod M h
  nlinarith

private def InsertStepInv (h M t : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ i : ℕ, i + h ≤ M → i % h ≠ M % h → w i ≤ w (i + h)) ∧
  (∀ i : ℕ, i + h ≤ M → i % h = M % h → i + h ≠ M - t * h → w i ≤ w (i + h)) ∧
  (1 ≤ t → 2 * h ≤ M - (t - 1) * h → w (M - (t + 1) * h) ≤ w (M - (t - 1) * h))

private lemma insertStep_run (h M : ℕ) (hh : 1 ≤ h) (v₀ : ℕ → ℕ) (hprev : HSorted M h v₀) :
    ∀ t : ℕ, t ≤ M / h →
      InsertStepInv h M t
        (runCount ((List.range t).map fun s => (M - (s + 1) * h, M - s * h)) v₀).1
  | 0, _ => by
      simp only [List.range_zero, List.map_nil, runCount]
      refine ⟨fun i hi hmod =>
          hprev i (lt_of_le_of_ne hi (fun hEq => hmod (by rw [← hEq, Nat.add_mod_right]))),
        fun i hi _ hne => hprev i (lt_of_le_of_ne hi (by
          simp only [Nat.zero_mul, Nat.sub_zero] at hne; exact hne)),
        fun h1 => by omega⟩
  | t + 1, ht => by
      have ht0 : t ≤ M / h := Nat.le_of_succ_le ht
      have ih := insertStep_run h M hh v₀ hprev t ht0
      rw [List.range_succ, List.map_append, List.map_singleton, runCount_append]
      dsimp only [runCount]
      set w := (runCount ((List.range t).map fun s => (M - (s + 1) * h, M - s * h)) v₀).1
      have hth : (t + 1) * h ≤ M := (Nat.le_div_iff_mul_le hh).mp ht
      set a := M - (t + 1) * h
      set b := M - t * h
      have hab_step : a + h = b := by
        have : (t + 1) * h = t * h + h := Nat.succ_mul t h
        omega
      have hab : a < b := by omega
      have hne : a ≠ b := Nat.ne_of_lt hab
      have hmod_a : a % h = M % h := by
        have : a + (t + 1) * h = M := Nat.sub_add_cancel hth
        rw [← this, Nat.add_mul_mod_self_right]
      have hmod_b : b % h = M % h := by
        have : b + t * h = M := by
          have : t * h ≤ M := by nlinarith
          exact Nat.sub_add_cancel this
        rw [← this, Nat.add_mul_mod_self_right]
      rcases ih with ⟨hres_other, hres_same, hbridge⟩
      refine ⟨fun i hi1 hi2 => ?_, fun i hi1 hi2 hneq => ?_, fun _ h2h => ?_⟩
      · have hi_mod : (i + h) % h ≠ M % h := by
          rw [Nat.add_mod_right]; exact hi2
        rw [compareExchange_other (fun heq => by rw [heq, hmod_a] at hi2; exact hi2 rfl)
          (fun heq => by rw [heq, hmod_b] at hi2; exact hi2 rfl),
          compareExchange_other (fun heq => by rw [heq, hmod_a] at hi_mod; exact hi_mod rfl)
          (fun heq => by rw [heq, hmod_b] at hi_mod; exact hi_mod rfl)]
        exact hres_other i hi1 hi2
      · by_cases hia : i = a
        · subst hia
          rw [hab_step]
          exact compareExchange_le hne w
        · by_cases hib : i = b
          · subst hib
            have ht1 : 1 ≤ t := by
              by_contra ht0'
              have : t = 0 := by omega
              subst this
              simp only [b, Nat.zero_mul, Nat.sub_zero] at hi1
              omega
            have htmul : (t - 1) * h + h = t * h := by
              have : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
              conv_rhs => rw [this, Nat.succ_mul]
            have hth_exp : t * h + h ≤ M := by rwa [← Nat.succ_mul]
            have h2h : 2 * h ≤ M - (t - 1) * h := by omega
            have hbr := hbridge ht1 h2h
            have hsub1 : M - (t + 1) * h = a := rfl
            have hsub2 : M - (t - 1) * h = b + h := by
              dsimp only [b]
              omega
            rw [hsub1, hsub2] at hbr
            have hcur : w b ≤ w (b + h) := hres_same b hi1 hmod_b (by omega)
            rw [compareExchange_other (by omega : b + h ≠ a) (by omega : b + h ≠ b)]
            simp only [compareExchange, hne.symm, ↓reduceIte]
            exact max_le hbr hcur
          · by_cases hih : i + h = a
            · rw [compareExchange_other hia hib, hih]
              have hle1 : w i ≤ w a := by
                have := hres_same i hi1 hi2 (by omega)
                rwa [hih] at this
              have hle2 : w i ≤ w b := by
                have hle_ab : w a ≤ w b := by
                  by_cases ht0' : t = 0
                  · subst ht0'
                    have hbM : b = M := by simp only [b, Nat.zero_mul, Nat.sub_zero]
                    rw [hbM]
                    have haM : a + h = M := by omega
                    have heq_a : w a = v₀ a := by
                      dsimp only [w]
                      simp only [List.range_zero, List.map_nil, runCount]
                    have heq_b : w M = v₀ M := by
                      dsimp only [w]
                      simp only [List.range_zero, List.map_nil, runCount]
                    rw [heq_a, heq_b]
                    have := hprev a (by omega)
                    rwa [haM] at this
                  · have := hres_same a (by omega) hmod_a (by omega)
                    rwa [hab_step] at this
                exact le_trans hle1 hle_ab
              dsimp only [compareExchange]
              simp only [↓reduceIte]
              exact le_min hle1 hle2
            · rw [compareExchange_other hia hib, compareExchange_other hih (by omega)]
              exact hres_same i hi1 hi2 (by omega)
      · have hmul12 : (t + 1 + 1) * h = (t + 1) * h + h := Nat.succ_mul (t + 1) h
        have heq1 : M - (t + 1 + 1) * h = a - h := by
          dsimp only [a]; rw [hmul12, ← Nat.sub_sub]
        have heq2 : M - (t + 1 - 1) * h = b := rfl
        rw [heq1, heq2]
        rw [compareExchange_other (by omega) (by omega)]
        have ha_ge : h ≤ a := by
          change 2 * h ≤ b at h2h
          omega
        have hpre : w (a - h) ≤ w a := by
          have hmod_ah : (a - h) % h = M % h := by
            have hadd : (a - h) + h = a := Nat.sub_add_cancel ha_ge
            have hc := congrArg (· % h) hadd
            rw [Nat.add_mod_right] at hc
            rw [hc, hmod_a]
          have := hres_same (a - h) (by omega) hmod_ah (by omega)
          rwa [Nat.sub_add_cancel ha_ge] at this
        dsimp only [compareExchange]
        simp only [hne.symm, ↓reduceIte]
        exact le_trans hpre (le_max_left _ _)

private lemma insertionPairs_sorted (N h : ℕ) (hh : 1 ≤ h) (v : ℕ → ℕ) :
    HSorted N h (runCount (insertionPairs N h) v).1 := by
  suffices hgen : ∀ M ≤ N,
      HSorted M h (runCount ((List.range M).flatMap fun p =>
        (List.range (p / h)).map fun t => (p - (t + 1) * h, p - t * h)) v).1 by
    exact hgen N le_rfl
  intro M hMN
  induction M with
  | zero =>
      intro i hi
      omega
  | succ M ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, runCount_append]
      set v₀ := (runCount ((List.range M).flatMap fun p =>
        (List.range (p / h)).map fun t => (p - (t + 1) * h, p - t * h)) v).1
      have hprev : HSorted M h v₀ := ih (Nat.le_of_succ_le hMN)
      have hstep := insertStep_run h M hh v₀ hprev (M / h) le_rfl
      rcases hstep with ⟨hres_other, hres_same, _⟩
      have hrem : M - (M / h) * h = M % h := by
        have := Nat.div_add_mod M h
        rw [Nat.mul_comm] at this
        omega
      have hrem_lt : M - (M / h) * h < h := by
        rw [hrem]
        exact Nat.mod_lt M hh
      intro i hi
      by_cases hm : i % h = M % h
      · exact hres_same i (by omega) hm (by omega)
      · exact hres_other i (by omega) hm

private def countLE (N h r T : ℕ) (v : ℕ → ℕ) : ℕ :=
  ((Finset.range N).filter (fun x => x % h = r ∧ v x ≤ T)).card

private lemma countLE_compareExchange {N h r T i j : ℕ} (hi : i < N) (hj : j < N)
    (hij : i ≠ j) (hmod : i % h = j % h) (v : ℕ → ℕ) :
    countLE N h r T (compareExchange i j v) = countLE N h r T v := by
  by_cases hle : v i ≤ v j
  · rw [compareExchange_eq_self hle]
  · have hlt : v j < v i := Nat.lt_of_not_ge hle
    dsimp only [countLE]
    refine Finset.card_bij (fun x _ => swapFun i j x) (fun x hx => ?_)
      (fun x₁ _ x₂ _ h => ?_) (fun y hy => ?_)
    · rw [Finset.mem_filter, Finset.mem_range] at hx
      rcases hx with ⟨hxN, hxr, hxv⟩
      have hsw : compareExchange i j v x = v (swapFun i j x) := by
        have heq := compareExchange_comp_swap hij hlt (swapFun i j x)
        rwa [swapFun_invol] at heq
      rw [hsw] at hxv
      rw [Finset.mem_filter, Finset.mem_range]
      by_cases h1 : x = i
      · have hfx : swapFun i j x = j := by simp only [swapFun, h1, ↓reduceIte]
        rw [hfx] at hxv ⊢
        exact ⟨hj, by rw [← hmod, ← h1, hxr], hxv⟩
      · by_cases h2 : x = j
        · have hfx : swapFun i j x = i := by simp only [swapFun, h2, hij.symm, ↓reduceIte]
          rw [hfx] at hxv ⊢
          exact ⟨hi, by rw [hmod, ← h2, hxr], hxv⟩
        · have hfx : swapFun i j x = x := by simp only [swapFun, h1, h2, ↓reduceIte]
          rw [hfx] at hxv ⊢
          exact ⟨hxN, hxr, hxv⟩
    · have := congrArg (swapFun i j) h
      rwa [swapFun_invol, swapFun_invol] at this
    · rw [Finset.mem_filter, Finset.mem_range] at hy
      rcases hy with ⟨hyN, hyr, hyv⟩
      refine ⟨swapFun i j y, ?_, swapFun_invol i j y⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [swapFun]; split_ifs <;> omega
      · dsimp only [swapFun]
        split_ifs with h1 h2
        · subst h1; rw [← hmod, hyr]
        · subst h2; rw [hmod, hyr]
        · exact hyr
      · rw [compareExchange_comp_swap hij hlt]; exact hyv

private lemma countLE_insertionPairs (N h r T : ℕ) (hh : 1 ≤ h) (v : ℕ → ℕ) :
    countLE N h r T (runCount (insertionPairs N h) v).1 = countLE N h r T v := by
  suffices hgen : ∀ (l : List (ℕ × ℕ)) (w : ℕ → ℕ),
      (∀ p ∈ l, p.1 < p.2 ∧ p.2 < N ∧ p.1 % h = p.2 % h) →
      countLE N h r T (runCount l w).1 = countLE N h r T w by
    refine hgen (insertionPairs N h) v fun p hp => ?_
    simp only [insertionPairs, List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨q, hqN, t, htq, rfl⟩
    have hqh : (t + 1) * h ≤ q := (Nat.le_div_iff_mul_le hh).mp htq
    have hth : t * h ≤ q := le_trans (Nat.mul_le_mul_right h (Nat.le_succ t)) hqh
    have hsub : q - (t + 1) * h + h = q - t * h := by
      have : (t + 1) * h = t * h + h := Nat.succ_mul t h
      omega
    refine ⟨by omega, by omega, ?_⟩
    rw [← hsub, Nat.add_mod_right]
  intro l
  induction l with
  | nil => intro w _; rfl
  | cons p rest ih =>
      intro w hmem
      rcases p with ⟨i, j⟩
      have hp := hmem (i, j) List.mem_cons_self
      dsimp only [runCount]
      rw [ih _ (fun q hq => hmem q (List.mem_cons_of_mem _ hq))]
      exact countLE_compareExchange (by omega) hp.2.1 (Nat.ne_of_lt hp.1) hp.2.2 w

private lemma insertionPairs_preserves_k_sorted (N h k : ℕ) (hh : 1 ≤ h)
    {v : ℕ → ℕ} (hk : HSorted N k v) :
    HSorted N k (runCount (insertionPairs N h) v).1 := by
  set w := (runCount (insertionPairs N h) v).1
  have hw_h : HSorted N h w := insertionPairs_sorted N h hh v
  intro i hik
  by_contra hlt
  have hlt' : w (i + k) < w i := Nat.lt_of_not_ge hlt
  set T := w (i + k)
  set r₁ := i % h
  set r₂ := (i + k) % h
  let S₁ : Finset ℕ := (Finset.range N).filter (fun x => x % h = r₁ ∧ x < i)
  let S₂ : Finset ℕ := (Finset.range N).filter (fun x => x % h = r₂ ∧ x ≤ i + k)
  have hle1 : countLE N h r₁ T w ≤ S₁.card := by
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hx.1, hx.2.1, ?_⟩
    by_contra hxi
    have hix : i ≤ x := Nat.le_of_not_lt hxi
    obtain ⟨m, hm⟩ := eq_add_mul_of_mod_eq hx.2.1.symm hix
    have hwi : w i ≤ w x := by
      rw [hm]
      exact HSorted_mul hw_h m i (by rw [← hm]; exact hx.1)
    omega
  have hle2 : S₂.card ≤ countLE N h r₂ T w := by
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hx.1, hx.2.1, ?_⟩
    obtain ⟨m, hm⟩ := eq_add_mul_of_mod_eq hx.2.1 hx.2.2
    have hwx : w x ≤ w (i + k) := by
      rw [hm]
      exact HSorted_mul hw_h m x (by rw [← hm]; exact hik)
    exact hwx
  have hc1 : countLE N h r₁ T w = countLE N h r₁ T v :=
    countLE_insertionPairs N h r₁ T hh v
  have hc2 : countLE N h r₂ T w = countLE N h r₂ T v :=
    countLE_insertionPairs N h r₂ T hh v
  let d : ℕ := (r₁ + k) / h
  have hd_eq : r₁ + k = d * h + r₂ := by
    have hr2 : r₂ = (r₁ + k) % h := by
      dsimp only [r₁, r₂]
      rw [Nat.add_mod i k h, Nat.add_mod (i % h) k h, Nat.mod_mod]
    rw [hr2, Nat.mul_comm]
    exact (Nat.div_add_mod (r₁ + k) h).symm
  have h_gap : countLE N h r₂ T v ≤ d + countLE N h r₁ T v := by
    let F₂ := (Finset.range N).filter (fun x => x % h = r₂ ∧ v x ≤ T)
    let F₂lo := F₂.filter (fun x => x < d * h + r₂)
    let F₂hi := F₂.filter (fun x => d * h + r₂ ≤ x)
    have hsplit : F₂.card ≤ F₂lo.card + F₂hi.card := by
      have : F₂ = F₂lo ∪ F₂hi := by
        ext x
        rw [Finset.mem_union, Finset.mem_filter (s := F₂), Finset.mem_filter (s := F₂)]
        constructor
        · intro hx; by_cases hxd : x < d * h + r₂
          · exact Or.inl ⟨hx, hxd⟩
          · exact Or.inr ⟨hx, Nat.le_of_not_lt hxd⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      rw [this]
      exact Finset.card_union_le F₂lo F₂hi
    have hlo_card : F₂lo.card ≤ d := by
      have hinj : F₂lo.card ≤ (Finset.range d).card := by
        refine Finset.card_le_card_of_injOn (fun x => x / h) (fun x hx => ?_)
          (fun x₁ hx₁ x₂ hx₂ heq => ?_)
        · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hx
          rw [Finset.mem_coe, Finset.mem_range]
          have hdiv := Nat.div_add_mod x h
          rw [hx.1.2.1, Nat.mul_comm] at hdiv
          have : (x / h) * h < d * h := by omega
          exact (Nat.mul_lt_mul_right hh).mp this
        · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
          have h1 := Nat.div_add_mod x₁ h
          have h2 := Nat.div_add_mod x₂ h
          rw [hx₁.1.2.1] at h1
          rw [hx₂.1.2.1] at h2
          dsimp only at heq
          rw [heq] at h1
          omega
      simpa only [Finset.card_range] using hinj
    have hhi_card : F₂hi.card ≤ countLE N h r₁ T v := by
      refine Finset.card_le_card_of_injOn (fun x => x - k) (fun x hx => ?_)
        (fun x₁ hx₁ x₂ hx₂ heq => ?_)
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hx
        rcases hx with ⟨⟨hxN, hxr, hxv⟩, hxge⟩
        have hk_le : k ≤ x := by omega
        have hyk : (x - k) + k = x := Nat.sub_add_cancel hk_le
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        dsimp only
        refine ⟨by omega, ?_, le_trans (hk (x - k) (by omega)) (by rw [hyk]; exact hxv)⟩
        have hr1_lt : r₁ < h := Nat.mod_lt i hh
        have hx_m : x = r₂ + (x / h) * h := by
          have := Nat.div_add_mod x h
          rw [hxr, Nat.mul_comm] at this
          omega
        have hd_le : d ≤ x / h := by
          by_contra hlt_d
          have hle_d : x / h + 1 ≤ d := Nat.lt_of_not_ge hlt_d
          have : (x / h) * h + r₂ < d * h + r₂ := by
            have : (x / h) * h + h ≤ d * h := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right h hle_d
            omega
          omega
        have hsub_eq : x - k = r₁ + (x / h - d) * h := by
          have : (x / h - d) * h + d * h = (x / h) * h := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hd_le]
          omega
        rw [hsub_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1_lt]
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hx₁ hx₂
        dsimp only at heq
        omega
    exact le_trans hsplit (Nat.add_le_add hlo_card hhi_card)
  have hS1 : S₁.card = i / h := by
    have hbij : S₁.card = (Finset.range (i / h)).card := by
      refine Finset.card_bij (fun x _ => x / h) (fun x hx => ?_)
        (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun q hq => ?_)
      · rw [Finset.mem_filter, Finset.mem_range] at hx
        rw [Finset.mem_range]
        have h1 := Nat.div_add_mod x h
        have h2 := Nat.div_add_mod i h
        rw [hx.2.1] at h1
        have hmul : h * (x / h) < h * (i / h) := by omega
        exact (Nat.mul_lt_mul_left hh).mp hmul
      · rw [Finset.mem_filter] at hx₁ hx₂
        have h1 := Nat.div_add_mod x₁ h
        have h2 := Nat.div_add_mod x₂ h
        rw [hx₁.2.1] at h1
        rw [hx₂.2.1] at h2
        rw [heq] at h1
        omega
      · rw [Finset.mem_range] at hq
        refine ⟨q * h + r₁, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          have hr1_lt : r₁ < h := Nat.mod_lt i hh
          have hq1 : q * h + r₁ < i := div_mul_lt_of_lt_div hh hq
          refine ⟨by omega, ?_, hq1⟩
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1_lt]
        · have hr1_lt : r₁ < h := Nat.mod_lt i hh
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hr1_lt, Nat.zero_add]
    simpa only [Finset.card_range] using hbij
  have hS2 : S₂.card = d + i / h + 1 := by
    have hbij : S₂.card = (Finset.range (d + i / h + 1)).card := by
      refine Finset.card_bij (fun x _ => x / h) (fun x hx => ?_)
        (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun q hq => ?_)
      · rw [Finset.mem_filter, Finset.mem_range] at hx
        rw [Finset.mem_range]
        have h1 := Nat.div_add_mod x h
        have h2 := Nat.div_add_mod i h
        have heq_ik : i + k = (d + i / h) * h + r₂ := by
          calc i + k = h * (i / h) + r₁ + k := by rw [h2]
            _ = h * (i / h) + (d * h + r₂) := by rw [Nat.add_assoc, hd_eq]
            _ = (d + i / h) * h + r₂ := by ring
        rw [hx.2.1, Nat.mul_comm] at h1
        have hqh : (x / h) * h ≤ (d + i / h) * h := by omega
        have hqle : x / h ≤ d + i / h := Nat.le_of_mul_le_mul_right hqh hh
        exact Nat.lt_succ_of_le hqle
      · rw [Finset.mem_filter] at hx₁ hx₂
        have h1 := Nat.div_add_mod x₁ h
        have h2 := Nat.div_add_mod x₂ h
        rw [hx₁.2.1] at h1
        rw [hx₂.2.1] at h2
        rw [heq] at h1
        omega
      · rw [Finset.mem_range] at hq
        refine ⟨q * h + r₂, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          have hr2_lt : r₂ < h := Nat.mod_lt (i + k) hh
          have h2 := Nat.div_add_mod i h
          have heq_ik : i + k = (d + i / h) * h + r₂ := by
            calc i + k = h * (i / h) + r₁ + k := by rw [h2]
              _ = h * (i / h) + (d * h + r₂) := by rw [Nat.add_assoc, hd_eq]
              _ = (d + i / h) * h + r₂ := by ring
          have hqle : q ≤ d + i / h := Nat.lt_succ_iff.mp hq
          have hqmul : q * h + r₂ ≤ i + k := by
            rw [heq_ik]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right h hqle) r₂
          refine ⟨by omega, ?_, hqmul⟩
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2_lt]
        · have hr2_lt : r₂ < h := Nat.mod_lt (i + k) hh
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hr2_lt, Nat.zero_add]
    simpa only [Finset.card_range] using hbij
  omega

private def invCount (N h : ℕ) (v : ℕ → ℕ) : ℕ :=
  ((Finset.range N ×ˢ Finset.range N).filter
    (fun p => p.1 < p.2 ∧ p.1 % h = p.2 % h ∧ v p.2 < v p.1)).card

private lemma invCount_compareExchange_adj {N h i : ℕ} (hi : i + h < N) (hh : 1 ≤ h)
    (v : ℕ → ℕ) :
    invCount N h (compareExchange i (i + h) v) + (if v (i + h) < v i then 1 else 0) =
      invCount N h v := by
  by_cases hlt : v (i + h) < v i
  · simp only [hlt, ↓reduceIte]
    have hne : i ≠ i + h := by omega
    let S := (Finset.range N ×ˢ Finset.range N).filter
      (fun p => p.1 < p.2 ∧ p.1 % h = p.2 % h ∧ v p.2 < v p.1)
    let S' := (Finset.range N ×ˢ Finset.range N).filter
      (fun p => p.1 < p.2 ∧ p.1 % h = p.2 % h ∧
        compareExchange i (i + h) v p.2 < compareExchange i (i + h) v p.1)
    have hmem : (i, i + h) ∈ S := by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨by omega, hi⟩, by omega, (Nat.add_mod_right i h).symm, hlt⟩
    have hnmem : (i, i + h) ∉ S' := by
      obtain ⟨hci, hcj⟩ := compareExchange_swap_val hne hlt
      rw [Finset.mem_filter]
      intro hbad
      rw [hci, hcj] at hbad
      omega
    let f : ℕ × ℕ → ℕ × ℕ := fun p => (swapFun i (i + h) p.1, swapFun i (i + h) p.2)
    have hf_invol : ∀ p, f (f p) = p := fun p => by
      dsimp only [f]; ext <;> exact swapFun_invol _ _ _
    have hswap_mod : ∀ x : ℕ, (swapFun i (i + h) x) % h = x % h := by
      intro x
      dsimp only [swapFun]
      split_ifs with h1 h2
      · rw [h1, Nat.add_mod_right]
      · rw [h2, Nat.add_mod_right]
      · rfl
    have hf_ord : ∀ p, p ≠ (i, i + h) → p.1 < p.2 → p.1 % h = p.2 % h →
        (f p).1 < (f p).2 := by
      intro p hp h12 hmod
      obtain ⟨m, hm⟩ := eq_add_mul_of_mod_eq hmod (le_of_lt h12)
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have : m = 0 := by omega
        subst this
        omega
      dsimp only [f, swapFun]
      by_cases hp1a : p.1 = i
      · have hp2b : p.2 ≠ i + h := fun h => hp (Prod.ext hp1a h)
        have hm2 : 2 ≤ m := by
          by_contra hlt2
          have : m = 1 := by omega
          subst this
          exact hp2b (by omega)
        have h2a : p.2 ≠ i := by omega
        have hlt_b : i + h < p.2 := by nlinarith
        simp only [hp1a, ↓reduceIte, h2a, hp2b]
        exact hlt_b
      · by_cases hp1b : p.1 = i + h
        · have hp2a : p.2 ≠ i := by omega
          have hp2b : p.2 ≠ i + h := by omega
          simp only [hp1b, hne.symm, ↓reduceIte, hp2a, hp2b]
          omega
        · by_cases hp2a : p.2 = i
          · simp only [hp1a, hp1b, ↓reduceIte, hp2a]
            omega
          · by_cases hp2b : p.2 = i + h
            · have hm2 : 2 ≤ m := by
                by_contra hlt2
                have : m = 1 := by omega
                subst this
                exact hp1a (by omega)
              have hlt_a : p.1 < i := by nlinarith
              simp only [hp1a, hp1b, hp2b, hne.symm, ↓reduceIte]
              exact hlt_a
            · simp only [hp1a, hp1b, ↓reduceIte, hp2a, hp2b]
              exact h12
    have hf_mod : ∀ p, p.1 % h = p.2 % h → (f p).1 % h = (f p).2 % h := by
      intro p hmod
      dsimp only [f]
      rw [hswap_mod, hswap_mod, hmod]
    have hcard : S'.card = (S.erase (i, i + h)).card := by
      refine Finset.card_bij (fun p _ => f p) (fun p hp => ?_)
        (fun p₁ _ p₂ _ heq => ?_) (fun q hq => ?_)
      · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rcases hp with ⟨⟨hp1, hp2⟩, hp12, hmod, hv⟩
        have hnot : p ≠ (i, i + h) := fun heq => hnmem (by
          rw [← heq, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          exact ⟨⟨hp1, hp2⟩, hp12, hmod, hv⟩)
        have hsw1 : compareExchange i (i + h) v p.1 = v (f p).1 := by
          have := compareExchange_comp_swap hne hlt (swapFun i (i + h) p.1)
          rwa [swapFun_invol] at this
        have hsw2 : compareExchange i (i + h) v p.2 = v (f p).2 := by
          have := compareExchange_comp_swap hne hlt (swapFun i (i + h) p.2)
          rwa [swapFun_invol] at this
        rw [hsw1, hsw2] at hv
        have hf_ne : f p ≠ (i, i + h) := by
          intro heq
          have := congrArg f heq
          rw [hf_invol] at this
          exact hnot (by
            have hfi : f (i, i + h) = (i + h, i) := by
              dsimp only [f, swapFun]
              simp only [↓reduceIte, hne.symm]
            rw [hfi] at this
            have hfp1 := congrArg Prod.fst this
            have hfp2 := congrArg Prod.snd this
            dsimp only at hfp1 hfp2
            omega)
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_range]
        refine ⟨hf_ne, ⟨?_, ?_⟩, hf_ord p hnot hp12 hmod, hf_mod p hmod, hv⟩
        · dsimp only [f, swapFun]; split_ifs <;> omega
        · dsimp only [f, swapFun]; split_ifs <;> omega
      · have := congrArg f heq
        rwa [hf_invol, hf_invol] at this
      · rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_range] at hq
        rcases hq with ⟨hq_ne, ⟨hq1, hq2⟩, hq12, hmod, hvq⟩
        refine ⟨f q, ?_, hf_invol q⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨⟨?_, ?_⟩, hf_ord q hq_ne hq12 hmod, hf_mod q hmod, ?_⟩
        · dsimp only [f, swapFun]; split_ifs <;> omega
        · dsimp only [f, swapFun]; split_ifs <;> omega
        · dsimp only [f]
          rw [compareExchange_comp_swap hne hlt, compareExchange_comp_swap hne hlt]
          exact hvq
    have hS : (S.erase (i, i + h)).card + 1 = S.card := Finset.card_erase_add_one hmem
    dsimp only [invCount]
    rw [hcard]
    exact hS
  · simp only [hlt, ↓reduceIte, Nat.add_zero, compareExchange_eq_self (Nat.le_of_not_lt hlt)]

private lemma runCount_snd_le_invCount (N h : ℕ) (hh : 1 ≤ h) (v : ℕ → ℕ) :
    (runCount (insertionPairs N h) v).2 ≤ invCount N h v := by
  suffices hgen : ∀ (l : List (ℕ × ℕ)) (w : ℕ → ℕ),
      (∀ p ∈ l, p.1 + h = p.2 ∧ p.2 < N) →
      (runCount l w).2 + invCount N h (runCount l w).1 = invCount N h w by
    have heq := hgen (insertionPairs N h) v fun p hp => ?_
    · omega
    · simp only [insertionPairs, List.mem_flatMap, List.mem_range, List.mem_map] at hp
      rcases hp with ⟨q, hqN, t, htq, rfl⟩
      have hqh : (t + 1) * h ≤ q := (Nat.le_div_iff_mul_le hh).mp htq
      have hth : t * h ≤ q := le_trans (Nat.mul_le_mul_right h (Nat.le_succ t)) hqh
      have : (t + 1) * h = t * h + h := Nat.succ_mul t h
      exact ⟨by omega, by omega⟩
  intro l
  induction l with
  | nil => intro w _; simp only [runCount, Nat.zero_add]
  | cons p rest ih =>
      intro w hmem
      rcases p with ⟨i, j⟩
      have hp := hmem (i, j) List.mem_cons_self
      have hj : j = i + h := hp.1.symm
      subst hj
      dsimp only [runCount]
      have ih' := ih (compareExchange i (i + h) w)
        (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
      have hadj := invCount_compareExchange_adj hp.2 hh w
      omega

private lemma invCount_le_of_two_three {N h : ℕ} {v : ℕ → ℕ}
    (h2 : HSorted N (2 * h) v) (h3 : HSorted N (3 * h) v) :
    invCount N h v ≤ N := by
  dsimp only [invCount]
  have hinj : ((Finset.range N ×ˢ Finset.range N).filter
      (fun p => p.1 < p.2 ∧ p.1 % h = p.2 % h ∧ v p.2 < v p.1)).card ≤
      (Finset.range N).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_)
      (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hp
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hp.1.1)
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hp₁ hp₂
      have hadj : ∀ p : ℕ × ℕ, p.1 < p.2 → p.2 < N → p.1 % h = p.2 % h →
          v p.2 < v p.1 → p.2 = p.1 + h := by
        intro p hp12 hpN hmod hv
        obtain ⟨m, hm⟩ := eq_add_mul_of_mod_eq hmod (le_of_lt hp12)
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have : m = 0 := by omega
          subst this
          omega
        by_cases hm2 : 2 ≤ m
        · exfalso
          have hle := hsorted_two_three_ge2 h2 h3 m p.1 hm2 (by rw [← hm]; exact hpN)
          rw [← hm] at hle
          omega
        · have : m = 1 := by omega
          subst this
          omega
      have e1 := hadj p₁ hp₁.2.1 hp₁.1.2 hp₁.2.2.1 hp₁.2.2.2
      have e2 := hadj p₂ hp₂.2.1 hp₂.1.2 hp₂.2.2.1 hp₂.2.2.2
      exact Prod.ext heq (by omega)
  simpa only [Finset.card_range] using hinj

private def smoothGrid (N : ℕ) : List ℕ :=
  (List.range (Nat.log 2 N + 1)).flatMap fun a =>
    (List.range (Nat.log 3 N + 1)).map fun b => 2 ^ a * 3 ^ b

private def smoothSeq (N : ℕ) : List ℕ :=
  (List.range (N + 1)).reverse.filter (fun h => decide (h ∈ smoothGrid N))

private lemma mem_smoothGrid {N a b : ℕ} (hN : 2 ^ a * 3 ^ b ≤ N) :
    2 ^ a * 3 ^ b ∈ smoothGrid N := by
  simp only [smoothGrid, List.mem_flatMap, List.mem_range, List.mem_map]
  have ha1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
  have hb1 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by omega)
  have h2le : 2 ^ a ≤ N := by nlinarith
  have h3le : 3 ^ b ≤ N := by nlinarith
  have ha : a ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) h2le
  have hb : b ≤ Nat.log 3 N := Nat.le_log_of_pow_le (by omega) h3le
  exact ⟨a, Nat.lt_succ_of_le ha, b, Nat.lt_succ_of_le hb, rfl⟩

private lemma smoothSeq_pos {N h : ℕ} (hh : h ∈ smoothSeq N) : 1 ≤ h ∧ h ≤ N := by
  simp only [smoothSeq, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq,
    smoothGrid, List.mem_flatMap, List.mem_map] at hh
  rcases hh with ⟨hhN, a, _, b, _, rfl⟩
  have ha : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
  have hb : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by omega)
  exact ⟨by nlinarith, Nat.lt_succ_iff.mp hhN⟩

private lemma smoothSeq_one_mem {N : ℕ} (hN : 1 ≤ N) : 1 ∈ smoothSeq N := by
  simp only [smoothSeq, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  have h1 : (1 : ℕ) = 2 ^ 0 * 3 ^ 0 := by norm_num
  rw [h1]
  exact mem_smoothGrid (by omega)

private lemma smoothSeq_pairwise_gt (N : ℕ) : (smoothSeq N).Pairwise (· > ·) := by
  apply List.Pairwise.filter
  rw [List.pairwise_reverse]
  exact List.pairwise_lt_range

private lemma list_getLast?_eq_some_min :
    ∀ l : List ℕ, l.Pairwise (· > ·) → (∀ x ∈ l, 1 ≤ x) → 1 ∈ l → l.getLast? = some 1
  | [], _, _, h1 => by cases h1
  | [x], _, _, h1 => by
      simp only [List.mem_singleton] at h1
      subst h1; rfl
  | x :: y :: rest, hpw, hge, h1 => by
      have hcons : (x :: y :: rest).getLast? = (y :: rest).getLast? := rfl
      rw [hcons]
      have hpw' := List.pairwise_cons.mp hpw
      refine list_getLast?_eq_some_min (y :: rest) hpw'.2
        (fun z hz => hge z (List.mem_cons_of_mem x hz)) ?_
      rcases List.mem_cons.mp h1 with rfl | h1'
      · exfalso
        have hlt : 1 > y := hpw'.1 y List.mem_cons_self
        have hy1 : 1 ≤ y := hge y (List.mem_cons_of_mem 1 List.mem_cons_self)
        omega
      · exact h1'

private lemma smoothSeq_getLast {N : ℕ} (hN : 1 ≤ N) : (smoothSeq N).getLast? = some 1 :=
  list_getLast?_eq_some_min (smoothSeq N) (smoothSeq_pairwise_gt N)
    (fun _ hh => (smoothSeq_pos hh).1) (smoothSeq_one_mem hN)

private lemma smoothSeq_admissible {N : ℕ} (hN : 1 ≤ N) : Admissible (smoothSeq N) :=
  ⟨fun _ hh => (smoothSeq_pos hh).1, smoothSeq_getLast hN⟩

private lemma smoothSeq_length_le (N : ℕ) :
    (smoothSeq N).length ≤ (Nat.log 2 N + 1) * (Nat.log 3 N + 1) := by
  have hnd : (smoothSeq N).Nodup := List.Pairwise.imp (fun h => Nat.ne_of_gt h)
    (smoothSeq_pairwise_gt N)
  have hsub : (smoothSeq N).toFinset ⊆ (smoothGrid N).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    simp only [smoothSeq, List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  calc (smoothSeq N).length
      = (smoothSeq N).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (smoothGrid N).toFinset.card := Finset.card_le_card hsub
    _ ≤ (smoothGrid N).length := List.toFinset_card_le (smoothGrid N)
    _ = (Nat.log 2 N + 1) * (Nat.log 3 N + 1) := by
          simp only [smoothGrid, List.length_flatMap, List.length_map, List.length_range,
            List.map_const', List.sum_replicate, smul_eq_mul]

private lemma shellCost_split_bound {N : ℕ} :
    ∀ (l pref : List ℕ) (v : ℕ → ℕ),
      smoothSeq N = pref ++ l →
      (∀ m ∈ pref, HSorted N m v) →
      shellCost N l v ≤ 2 * N * l.length := by
  intro l
  induction l with
  | nil =>
      intro pref v _ _
      simp only [shellCost, List.length_nil, Nat.mul_zero, le_refl]
  | cons h rest ih =>
      intro pref v hsplit hinv
      have hh_mem : h ∈ smoothSeq N := by
        rw [hsplit, List.mem_append]
        exact Or.inr List.mem_cons_self
      have hh_pos : 1 ≤ h := (smoothSeq_pos hh_mem).1
      have h_smooth : ∃ a b : ℕ, h = 2 ^ a * 3 ^ b := by
        simp only [smoothSeq, List.mem_filter, decide_eq_true_eq, smoothGrid, List.mem_flatMap,
          List.mem_map] at hh_mem
        rcases hh_mem.2 with ⟨a, _, b, _, hab⟩
        exact ⟨a, b, hab.symm⟩
      rcases h_smooth with ⟨a, b, rfl⟩
      have hgt_in_pref : ∀ m ∈ smoothSeq N, 2 ^ a * 3 ^ b < m → m ∈ pref := by
        intro m hm hlt
        have hpw := smoothSeq_pairwise_gt N
        rw [hsplit] at hm hpw
        rcases List.mem_append.mp hm with hmp | hmr
        · exact hmp
        · exfalso
          rcases List.mem_cons.mp hmr with rfl | hm'
          · omega
          · have hpw_suf := (List.pairwise_append.mp hpw).2.1
            have := (List.pairwise_cons.mp hpw_suf).1 m hm'
            omega
      have h2_sorted : HSorted N (2 * (2 ^ a * 3 ^ b)) v := by
        by_cases hle : 2 * (2 ^ a * 3 ^ b) ≤ N
        · have hmem2 : 2 * (2 ^ a * 3 ^ b) ∈ smoothSeq N := by
            have heq : 2 * (2 ^ a * 3 ^ b) = 2 ^ (a + 1) * 3 ^ b := by
              rw [Nat.pow_succ]; ring
            simp only [smoothSeq, List.mem_filter, List.mem_reverse, List.mem_range,
              decide_eq_true_eq]
            refine ⟨by omega, ?_⟩
            rw [heq]; exact mem_smoothGrid (by rw [← heq]; exact hle)
          exact hinv _ (hgt_in_pref _ hmem2 (by omega))
        · exact HSorted_of_ge (by omega) v
      have h3_sorted : HSorted N (3 * (2 ^ a * 3 ^ b)) v := by
        by_cases hle : 3 * (2 ^ a * 3 ^ b) ≤ N
        · have hmem3 : 3 * (2 ^ a * 3 ^ b) ∈ smoothSeq N := by
            have heq : 3 * (2 ^ a * 3 ^ b) = 2 ^ a * 3 ^ (b + 1) := by
              rw [Nat.pow_succ]; ring
            simp only [smoothSeq, List.mem_filter, List.mem_reverse, List.mem_range,
              decide_eq_true_eq]
            refine ⟨by omega, ?_⟩
            rw [heq]; exact mem_smoothGrid (by rw [← heq]; exact hle)
          exact hinv _ (hgt_in_pref _ hmem3 (by omega))
        · exact HSorted_of_ge (by omega) v
      set r := runCount (insertionPairs N (2 ^ a * 3 ^ b)) v
      have hr2_le : r.2 ≤ N :=
        le_trans (runCount_snd_le_invCount N (2 ^ a * 3 ^ b) hh_pos v)
          (invCount_le_of_two_three h2_sorted h3_sorted)
      have ih_rest : shellCost N rest r.1 ≤ 2 * N * rest.length := by
        refine ih (pref ++ [2 ^ a * 3 ^ b]) r.1 ?_ fun m hm => ?_
        · rw [hsplit, List.append_assoc, List.singleton_append]
        · rcases List.mem_append.mp hm with hmp | hmh
          · exact insertionPairs_preserves_k_sorted N (2 ^ a * 3 ^ b) m hh_pos (hinv m hmp)
          · simp only [List.mem_singleton] at hmh
            rw [hmh]
            exact insertionPairs_sorted N (2 ^ a * 3 ^ b) hh_pos v
      dsimp only [shellCost]
      simp only [List.length_cons]
      have hpass : r.2 + (N - 2 ^ a * 3 ^ b) ≤ 2 * N := by omega
      have hmul : 2 * N * (rest.length + 1) = 2 * N * rest.length + 2 * N := by ring
      dsimp only [r] at hpass ih_rest
      rw [hmul]
      omega

theorem upper_proof : Boundless.Problems.Curated.ShellsortWorstCase.Upper := by
  refine ⟨8 / Real.log 2 ^ 2, 2, fun N hN =>
    ⟨smoothSeq N, smoothSeq_admissible (by omega), fun v => ?_⟩⟩
  have hcost : shellCost N (smoothSeq N) v ≤ 2 * N * (smoothSeq N).length :=
    shellCost_split_bound (smoothSeq N) [] v rfl (fun _ h => by cases h)
  have hlen : (smoothSeq N).length ≤ (Nat.log 2 N + 1) * (Nat.log 3 N + 1) :=
    smoothSeq_length_le N
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hnat2 : ((Nat.log 2 N : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hnat3 : ((Nat.log 3 N : ℕ) : ℝ) ≤ Real.log (N : ℝ) / Real.log 3 := by
    rw [le_div_iff₀ hlog3_pos, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    exact_mod_cast Nat.pow_log_le_self 3 (by omega : N ≠ 0)
  have hlog3_ge : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hdiv_ge : 1 ≤ Real.log (N : ℝ) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr hlogN_ge
  have hnat2_le : ((Nat.log 2 N : ℕ) : ℝ) + 1 ≤ 2 * (Real.log (N : ℝ) / Real.log 2) := by
    linarith
  have hnat3_le : ((Nat.log 3 N : ℕ) : ℝ) + 1 ≤ 2 * (Real.log (N : ℝ) / Real.log 2) := by
    have hdiv32 : Real.log (N : ℝ) / Real.log 3 ≤ Real.log (N : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_left (le_trans (le_of_lt hlog2_pos) hlogN_ge) hlog2_pos hlog3_ge
    linarith
  have hlenR : ((smoothSeq N).length : ℝ) ≤
      (4 / Real.log 2 ^ 2) * Real.log (N : ℝ) ^ 2 := by
    have h1 : ((smoothSeq N).length : ℝ) ≤
        (((Nat.log 2 N : ℕ) : ℝ) + 1) * (((Nat.log 3 N : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlen
    have h2 : (((Nat.log 2 N : ℕ) : ℝ) + 1) * (((Nat.log 3 N : ℕ) : ℝ) + 1) ≤
        (2 * (Real.log (N : ℝ) / Real.log 2)) * (2 * (Real.log (N : ℝ) / Real.log 2)) :=
      mul_le_mul hnat2_le hnat3_le (by positivity) (by positivity)
    have h3 : (2 * (Real.log (N : ℝ) / Real.log 2)) * (2 * (Real.log (N : ℝ) / Real.log 2)) =
        (4 / Real.log 2 ^ 2) * Real.log (N : ℝ) ^ 2 := by
      field_simp
      ring
    linarith
  have hcostR : (shellCost N (smoothSeq N) v : ℝ) ≤ 2 * (N : ℝ) * ((smoothSeq N).length : ℝ) := by
    exact_mod_cast hcost
  calc (shellCost N (smoothSeq N) v : ℝ)
      ≤ 2 * (N : ℝ) * ((smoothSeq N).length : ℝ) := hcostR
    _ ≤ 2 * (N : ℝ) * ((4 / Real.log 2 ^ 2) * Real.log (N : ℝ) ^ 2) := by
          exact mul_le_mul_of_nonneg_left hlenR (by positivity)
    _ = (8 / Real.log 2 ^ 2) * (N : ℝ) * Real.log (N : ℝ) ^ 2 := by ring

end CsASys0023Upper

theorem BR.solution : Boundless.Problems.Curated.ShellsortWorstCase.Upper :=
  CsASys0023Upper.upper_proof
