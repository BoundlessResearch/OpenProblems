import Boundless.Problems.Curated.HalfEnvyFreeMakespanApproximation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
A 3-approximation with half-envy-freeness, for arbitrary nonnegative costs.
Give each job a parking option at its benchmark cost. Active jobs face
machine-specific rates, increasing in steps of 4/3. An overloaded machine
can release a job to a cheaper option or raise its rate. Parking controls
the price of every single job, so the last release cannot cause a large
undershoot. To pay a machine, add one benchmark makespan per rate step to
its final load and divide by two.
-/

open Boundless.Problems.Curated.HalfEnvyFreeMakespanApproximation Finset

namespace Parking
noncomputable section

private def rate (u : ℕ) : ℝ := (4 / 3 : ℝ) ^ u

private lemma start : rate 0 = 1 := by simp [rate]
private lemma one (u : ℕ) : 1 ≤ rate u := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4 / 3)
private lemma pos (u : ℕ) : 0 < rate u := lt_of_lt_of_le zero_lt_one (one u)
private lemma nextRate (u : ℕ) : 3 * rate (u + 1) = 4 * rate u := by
  unfold rate
  rw [pow_succ]
  ring

private lemma growth (u d : ℕ) : (3 + (d : ℝ)) * rate u ≤ 3 * rate (u + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith only [ih, nextRate (u + d), mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (pos u).le]

private lemma faster (u d : ℕ) (hd : 3 ≤ d) : (4 + (d : ℝ)) * rate u ≤ 3 * rate (u + d) := by
  induction d, hd using Nat.le_induction with
  | base =>
    norm_num
    linarith only [nextRate u, nextRate (u + 1), nextRate (u + 2), pos u]
  | succ d _ ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith only [ih, nextRate (u + d), mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (pos u).le, pos u]

-- If v is the level of the bundle owner, B is its active load, E its
-- parked load, and X the cost of this same bundle to a machine at level u.
private lemma upward (u d : ℕ) {T B E X : ℝ} (ht : 0 ≤ T) (hb : 0 ≤ B) (hb' : B ≤ 2*T)
    (he : 0 ≤ E) (he' : E ≤ T)
    (floor : 0 < u + d → 6 * rate (u+d) * T ≤ 3 * rate (u+d) * B + 4*T)
    (off : 3 * rate (u+d) * B + 4*E ≤ 4 * rate u * X) :
    B + E + (d : ℝ)*T ≤ 2*X := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * rate u by have := pos u; positivity)
  by_cases hz : u+d = 0
  · have h : u = 0 := by omega
    have h' : d = 0 := by omega
    subst u d
    simp only [Nat.add_zero, start, Nat.cast_zero] at off ⊢
    linarith only [off, hb, he]
  have hf := floor (by omega)
  have cap := mul_le_mul_of_nonneg_left hb' (pos u).le
  by_cases ha : 2 ≤ rate u
  · have inc := mul_le_mul_of_nonneg_right (growth u d) ht
    have credit := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr he')
    linarith only [hf, off, cap, inc, credit]
  have fee := mul_nonneg (sub_nonneg.mpr (le_of_not_ge ha)) he
  by_cases hd : 3 ≤ d
  · have inc := mul_le_mul_of_nonneg_right (faster u d hd) ht
    linarith only [hf, off, cap, inc, fee, mul_le_mul_of_nonneg_right (one u) ht]
  have lt := mul_le_mul_of_nonneg_right (one u) ht
  have e : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases e with rfl | rfl | rfl
  · simp only [Nat.add_zero, Nat.cast_zero] at off ⊢
    linarith only [off, fee, mul_nonneg (pos u).le hb]
  · rw [Nat.cast_one]
    linarith only [off, hf, fee, lt, congrArg (· * T) (nextRate u), congrArg (· * B) (nextRate u)]
  · rw [Nat.cast_ofNat]
    linarith only [off, hf, fee, lt, ht, congrArg (· * T) (nextRate u),
      congrArg (· * B) (nextRate u), congrArg (· * T) (nextRate (u+1)),
      congrArg (· * B) (nextRate (u+1))]

private lemma pay_bound (u v : ℕ) {T B E X : ℝ} (ht : 0 ≤ T) (hb : 0 ≤ B) (hb' : B ≤ 2*T)
    (he : 0 ≤ E) (he' : E ≤ T) (hx : 0 ≤ X)
    (floor : 0 < v → 6 * rate v * T ≤ 3 * rate v * B + 4*T)
    (off : 3 * rate v * B + 4*E ≤ 4 * rate u * X) :
    B + E + (v : ℝ)*T ≤ 2*X + (u : ℝ)*T := by
  by_cases h : u ≤ v
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.cast_add]
    linarith only [upward u d ht hb hb' he he' floor off]
  by_cases hl : v+3 ≤ u
  · have z : (v : ℝ) + 3 ≤ u := by exact_mod_cast hl
    linarith only [hb', he', hx, mul_le_mul_of_nonneg_right z ht]
  apply le_of_mul_le_mul_left _ (pos v)
  have z : u = v+1 ∨ u = v+2 := by omega
  rcases z with rfl | rfl
  · rw [Nat.cast_add, Nat.cast_one]
    linarith only [off, he, congrArg (· * X) (nextRate v), mul_nonneg (pos v).le hb,
      mul_le_mul_of_nonneg_left he' (pos v).le]
  · rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [off, he, congrArg (· * X) (nextRate v), congrArg (· * X) (nextRate (v+1)),
      mul_le_mul_of_nonneg_left he' (pos v).le, mul_le_mul_of_nonneg_left hb' (pos v).le,
      mul_nonneg (pos v).le ht]

variable {m n : ℕ}
private abbrev Costs (m n : ℕ) := Fin m → Fin n → ℝ
private abbrev Plan (m n : ℕ) := Fin n → Fin m
private abbrev Book (m n : ℕ) := Fin n → Option (Fin m)

-- H is a reference schedule of makespan at most T. A parked job goes back
-- to its machine in H. Quotes of parked jobs have no machine multiplier.
private def price (c : Costs m n) (H : Plan m n) (h : Fin m → ℕ) (x : Fin n) : Option (Fin m) → ℝ
  | none => c (H x) x
  | some i => rate (h i) * c i x

private def bid (c : Costs m n) (H : Plan m n) (h : Fin m → ℕ) (x : Fin n) : Option (Fin m) → ℝ
  | none => 4 * c (H x) x
  | some i => 3 * rate (h i) * c i x

private def active (c : Costs m n) (A : Book m n) (i : Fin m) : ℝ :=
  ∑ x, if A x = some i then c i x else 0

private def parked (c : Costs m n) (H : Plan m n) (A : Book m n) (i : Fin m) : ℝ :=
  ∑ x, if A x = none ∧ H x = i then c i x else 0

private def finish (H : Plan m n) (A : Book m n) : Plan m n := fun x => (A x).getD (H x)

private structure Good (c : Costs m n) (H : Plan m n) (T : ℝ) (h : Fin m → ℕ) (A : Book m n) : Prop where
  cheap : ∀ x o, bid c H h x (A x) ≤ 4 * price c H h x o
  floor : ∀ i, 0 < h i → 6 * rate (h i) * T ≤ 3 * rate (h i) * active c A i + 4*T

variable {c : Costs m n} {H : Plan m n} {T : ℝ} {h : Fin m → ℕ} {A : Book m n}

private lemma price_min (c : Costs m n) (H : Plan m n) (h : Fin m → ℕ) (x : Fin n) :
    ∃ w, ∀ o, price c H h x w ≤ price c H h x o := by
  obtain ⟨w, _, hw⟩ := univ.exists_min_image (price c H h x) univ_nonempty
  exact ⟨w, fun o => hw o (mem_univ _)⟩

private lemma exact_bid (hc : Nonneg c) (H : Plan m n) (h : Fin m → ℕ) (x : Fin n)
    (w : Option (Fin m)) : bid c H h x w ≤ 4 * price c H h x w := by
  cases w with
  | none => exact le_rfl
  | some i =>
    simp only [bid, price]
    linarith only [mul_nonneg (pos (h i)).le (hc i x)]

private lemma initial (hc : Nonneg c) (H : Plan m n) (T : ℝ) :
    ∃ A, Good c H T (fun _ => 0) A := by
  choose A ha using price_min c H (fun _ => 0)
  refine ⟨A, fun x o => ?_, fun i hi => False.elim (Nat.lt_irrefl 0 hi)⟩
  exact (exact_bid hc _ _ _ _).trans (mul_le_mul_of_nonneg_left (ha x o) (by norm_num))

private lemma cost_nonneg (hc : Nonneg c) (H : Plan m n) (i k : Fin m) : 0 ≤ bundleCost c i H k := by
  apply sum_nonneg
  intro x _
  split
  · exact hc _ _
  · exact le_rfl

private lemma home_cap (hc : Nonneg c) (hh : ∀ i, bundleCost c i H i ≤ T) (x : Fin n) :
    c (H x) x ≤ T := by
  apply le_trans _ (hh (H x))
  unfold bundleCost
  have le := single_le_sum (s := univ) (f := fun j => if H j = H x then c (H x) j else 0)
    (by intro j _; split; exact hc _ _; exact le_rfl) (mem_univ x)
  simpa using le

private lemma Good.limit (g : Good c H T h A) (hc : Nonneg c)
    (hh : ∀ i, bundleCost c i H i ≤ T) (ht : 0 < T) (i : Fin m) : h i ≤ 2*n+2 := by
  by_cases hi : 0 < h i
  · have cap : 3 * rate (h i) * active c A i ≤ ∑ _x : Fin n, 4*T := by
      rw [active, mul_sum]
      apply sum_le_sum
      intro x _
      split
      next hx =>
        have a := g.cheap x none
        rw [hx, bid, price] at a
        linarith only [a, home_cap hc hh x]
      next => linarith only [ht]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at cap
    have lin := growth 0 (h i)
    rw [start, zero_add] at lin
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    apply le_of_mul_le_mul_right _ ht
    linarith only [g.floor i hi, cap, mul_le_mul_of_nonneg_right lin ht.le, ht]
  · omega

-- Increasing one level preserves bids when all active jobs there minimize price.
private lemma raise_ok (g : Good c H T h A) (hc : Nonneg c) (nonneg : 0 ≤ T) (i : Fin m)
    (heavy : 2*T < active c A i)
    (tight : ∀ x, A x = some i → ∀ o, price c H h x (some i) ≤ price c H h x o) :
    Good c H T (Function.update h i (h i + 1)) A := by
  let h' := Function.update h i (h i + 1)
  have mono (x : Fin n) (o) : price c H h x o ≤ price c H h' x o := by
    cases o with
    | none => exact le_rfl
    | some j =>
      by_cases hj : j = i
      · subst j
        simp only [price, h', Function.update_self]
        exact mul_le_mul_of_nonneg_right (by linarith only [nextRate (h i), pos (h i)]) (hc _ _)
      simp only [price, h', Function.update_of_ne hj, le_refl]
  constructor
  · intro x o
    apply le_trans _ (mul_le_mul_of_nonneg_left (mono x o) (by norm_num : (0:ℝ) ≤ 4))
    have old := g.cheap x o
    cases hw : A x with
    | none => rw [hw, bid] at old; exact old
    | some j =>
      by_cases hj : j = i
      · subst j
        have p := tight x hw o
        rw [price] at p
        simp only [bid, Function.update_self, nextRate]
        linarith only [p]
      rw [hw, bid] at old
      rw [bid, Function.update_of_ne hj]
      exact old
  · intro j hj
    by_cases e : j = i
    · subst j
      have a := mul_le_mul_of_nonneg_left heavy.le (pos (h' i)).le
      change 6 * rate (h' i) * T ≤ 3 * rate (h' i) * active c A i + 4*T
      linarith only [a, nonneg]
    rw [Function.update_of_ne e] at hj ⊢
    exact g.floor j hj

-- Taking a single job from an overloaded machine loses at most 4T in
-- three times the weighted load. All other active loads can only increase.
private lemma move_ok (g : Good c H T h A) (hc : Nonneg c)
    (hh : ∀ i, bundleCost c i H i ≤ T) (i : Fin m) (heavy : 2*T < active c A i)
    (x : Fin n) (ha : A x = some i) (w : Option (Fin m))
    (hw : ∀ o, price c H h x w ≤ price c H h x o) :
    Good c H T h (Function.update A x w) := by
  let A' := Function.update A x w
  have bound (j : Fin m) : active c A j ≤ active c A' j + (if i = j then c i x else 0) := by
    let e := if i = j then c i x else 0
    have t : (∑ y : Fin n, if y = x then e else 0) = e := by simp
    change active c A j ≤ active c A' j + e
    conv_rhs => rhs; rw [← t]
    unfold active
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    by_cases hy : y = x
    · subst y
      rw [ite_eq_left (rfl : x = x)]
      simp only [A', ha, Function.update_self, Option.some.injEq]
      have hw' : 0 ≤ if w = some j then c j x else 0 := by
        split
        · exact hc _ _
        · exact le_rfl
      by_cases hj : i = j
      · subst j; simpa [e] using (le_add_of_nonneg_left (a := c i x) hw')
      · simp only [e, ite_eq_right hj, add_zero]; exact hw'
    simp [A', hy]
  constructor
  · intro y o
    by_cases hy : y = x
    · subst y
      rw [Function.update_self]
      exact (exact_bid hc _ _ _ _).trans (mul_le_mul_of_nonneg_left (hw o) (by norm_num))
    rw [Function.update_of_ne hy]
    exact g.cheap y o
  · intro j hj
    have t := bound j
    change 6 * rate (h j) * T ≤ 3 * rate (h j) * active c A' j + 4*T
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl] at t
      have b := g.cheap x none
      rw [ha, bid, price] at b
      linarith only [b, home_cap hc hh x, mul_le_mul_of_nonneg_left (heavy.le.trans t) (pos (h i)).le]
    rw [ite_eq_right e, add_zero] at t
    linarith only [g.floor j hj, mul_le_mul_of_nonneg_left t (pos (h j)).le]

-- Use an extremal state instead of encoding a run of the update algorithm.
private lemma balanced (hc : Nonneg c) (hh : ∀ i, bundleCost c i H i ≤ T) (ht : 0 < T) :
    ∃ h A, Good c H T h A ∧ ∀ i, active c A i ≤ 2*T := by
  classical
  let feasible (k : ℕ) := ∃ (h : Fin m → ℕ) (A : Book m n), Good c H T h A ∧ (∑ i, h i) = k
  let top := ∑ _ : Fin m, (2*n+2)
  have bounded {h A} (g : Good c H T h A) : (∑ i, h i) ≤ top :=
    sum_le_sum (fun i _ => g.limit hc hh ht i)
  obtain ⟨W, g0⟩ := initial hc H T
  have f0 : feasible 0 := ⟨_, W, g0, by simp⟩
  obtain ⟨h, V, gv, eq⟩ := Nat.findGreatest_spec (Nat.zero_le top) f0
  let allowed := univ.filter (fun B => Good c H T h B)
  let bill (B : Book m n) := ∑ x, price c H h x (B x)
  obtain ⟨A, ha, minimal⟩ := allowed.exists_min_image bill ⟨V, mem_filter.mpr ⟨mem_univ _, gv⟩⟩
  have g : Good c H T h A := (mem_filter.mp ha).2
  refine ⟨h, A, g, fun i => le_of_not_gt fun heavy => ?_⟩
  have tight (x : Fin n) (hx : A x = some i) (o) : price c H h x (some i) ≤ price c H h x o := by
    obtain ⟨w, hw⟩ := price_min c H h x
    apply le_trans _ (hw o)
    by_contra! cheaper
    have ok := move_ok g hc hh i heavy x hx w hw
    apply (minimal _ (mem_filter.mpr ⟨mem_univ _, ok⟩)).not_gt
    apply sum_lt_sum
    · intro y _
      by_cases e : y = x
      · subst y; rw [Function.update_self, hx]; exact cheaper.le
      rw [Function.update_of_ne e]
    · exact ⟨x, mem_univ _, by rw [Function.update_self, hx]; exact cheaper⟩
  have ok := raise_ok g hc ht.le i heavy tight
  have inc : (∑ j, h j) < ∑ j, Function.update h i (h i+1) j := by
    apply sum_lt_sum
    · intro j _
      by_cases e : j = i
      · subst j; rw [Function.update_self]; omega
      rw [Function.update_of_ne e]
    · exact ⟨i, mem_univ _, by rw [Function.update_self]; omega⟩
  rw [eq] at inc
  exact Nat.findGreatest_is_greatest inc (bounded ok) ⟨_, A, ok, rfl⟩

private lemma split_load (c : Costs m n) (H : Plan m n) (A : Book m n) (k : Fin m) :
    bundleCost c k (finish H A) k = active c A k + parked c H A k := by
  rw [bundleCost, active, parked, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases hw : A x <;> simp [finish, hw]

private lemma park_bounds (hc : Nonneg c) (A : Book m n) (H : Plan m n) (k : Fin m) :
    0 ≤ parked c H A k ∧ parked c H A k ≤ bundleCost c k H k := by
  constructor
  · apply sum_nonneg
    intro x _
    split
    · exact hc _ _
    · exact le_rfl
  apply sum_le_sum
  intro x _
  by_cases h : H x = k
  · rw [ite_eq_left h]
    split
    · exact le_rfl
    · exact hc _ _
  simp [h]

-- Parking quotes never increase. An active job gets the factor 3 here,
-- but a parked job gets the full factor 4; the distinction matters.
private lemma compare_cost (g : Good c H T h A) (i k : Fin m) :
    3 * rate (h k) * active c A k + 4 * parked c H A k ≤
    4 * rate (h i) * bundleCost c i (finish H A) k := by
  rw [active, parked, bundleCost, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have b := g.cheap x (some i)
  cases ha : A x with
  | none =>
    by_cases e : H x = k
    · rw [ha, bid, price, e] at b
      simpa [finish, ha, e, mul_assoc] using b
    simp [finish, ha, e]
  | some j =>
    by_cases e : j = k
    · subst j
      rw [ha, bid, price] at b
      simpa [finish, ha, mul_assoc] using b
    simp [finish, ha, e]

private lemma improve (hc : Nonneg c) (hh : ∀ i, bundleCost c i H i ≤ T) (ht : 0 ≤ T) :
    ∃ (F : Plan m n) (p : Fin m → ℝ), (∀ i, bundleCost c i F i ≤ 3*T) ∧
      ∀ i k, 1/2 * bundleCost c i F i - p i ≤ bundleCost c i F k - p k := by
  rcases ht.eq_or_lt with hz | hp
  · subst T
    refine ⟨H, fun _ => 0, fun i => by simpa using hh i, fun i k => ?_⟩
    linarith only [hh i, cost_nonneg hc H i k]
  obtain ⟨h, A, g, bound⟩ := balanced hc hh hp
  refine ⟨finish H A, fun i => (bundleCost c i (finish H A) i + (h i : ℝ)*T)/2, ?_, ?_⟩
  · intro i
    rw [split_load]
    linarith only [bound i, (park_bounds hc A H i).2, hh i]
  · intro i k
    have hb : 0 ≤ active c A k := by
      apply sum_nonneg
      intro x _
      split
      · exact hc _ _
      · exact le_rfl
    have e := park_bounds hc A H k
    have hpay := pay_bound (h i) (h k) hp.le hb (bound k) e.1 (e.2.trans (hh k))
      (cost_nonneg hc _ _ _) (g.floor k) (compare_cost g i k)
    rw [← split_load] at hpay
    linarith only [hpay]

private lemma for_cost [Nonempty (Fin m)] (c : Costs m n) :
    ∃ (F : Plan m n) (p : Fin m → ℝ), Nonneg c → WithinFactor 3 c F ∧
      ∀ i k, 1/2 * bundleCost c i F i - p i ≤ bundleCost c i F k - p k := by
  classical
  let : Inhabited (Fin m) := Classical.inhabited_of_nonempty inferInstance
  by_cases hc : Nonneg c
  · have bestRow (H : Plan m n) : ∃ i, ∀ j, bundleCost c j H j ≤ bundleCost c i H i := by
      obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun j => bundleCost c j H j) univ_nonempty
      exact ⟨i, fun j => hi j (mem_univ _)⟩
    choose peak maxrow using bestRow
    let time := fun H => bundleCost c (peak H) H (peak H)
    obtain ⟨H, _, opt⟩ := univ.exists_min_image time univ_nonempty
    obtain ⟨F, p, load, pay⟩ := improve hc (maxrow H) (cost_nonneg hc _ _ _)
    refine ⟨F, p, fun _ => ⟨?_, pay⟩⟩
    intro B i
    exact ⟨peak B, (load i).trans (mul_le_mul_of_nonneg_left (opt B (mem_univ _)) (by norm_num))⟩
  exact ⟨fun _ => default, fun _ => 0, fun h => False.elim (hc h)⟩

end
end Parking

theorem BR.solution : Boundless.Problems.Curated.HalfEnvyFreeMakespanApproximation.Goal := by
  refine ⟨3, by norm_num, ?_⟩
  intro m n hm _
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  choose F p h using Parking.for_cost (m := m) (n := n)
  exact ⟨F, p, fun c hc => (h c hc).2, fun c hc => (h c hc).1⟩
