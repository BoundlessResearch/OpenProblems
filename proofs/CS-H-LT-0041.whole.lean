import Boundless.Problems.Curated.DoesTheOKNEstimationRateHoldForEveryData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
The leave-one-out estimator for unions of exact-multiplicity neighborhoods.

Feldman, Kale, Raman, Talwar and Tewari (arXiv:2610.41244, Theorem 5.7)
bound the probability that deleting one observation changes the event.
Here we bound products of errors after holding out two observations. For
a fixed query, adding a draw can destroy coverage for at most one value:
the unique covering witness. Reciprocal losses of coverage can therefore
be charged to a sum of squared probabilities. New coverage is controlled
separately by counting the observations that could have created it.
-/

open Boundless.Problems.Curated.HeavyHitterNeighborhoodEstimation
open Finset

namespace NeighborhoodRisk
noncomputable section
variable {X n : ℕ}
abbrev Hist (X : ℕ) := Fin X → ℕ
abbrev Sample (X n : ℕ) := Fin n → Fin X


section Sums
variable {α β : Type} [Fintype α] [Fintype β]

def E (p f : α → ℝ) : ℝ := ∑ x, p x * f x

lemma E_mono {p f g : α → ℝ} (hp : ∀ x, 0 ≤ p x) (h : ∀ x, f x ≤ g x) :
    E p f ≤ E p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x)

lemma E_congr {p f g : α → ℝ} (h : ∀ x, f x = g x) : E p f = E p g :=
  congrArg (E p) (funext h)

lemma E_const {p : α → ℝ} (hp : ∑ x, p x = 1) (a : ℝ) :
    E p (fun _ => a) = a := by rw [E, ← sum_mul, hp, one_mul]

lemma E_add (p f g : α → ℝ) : E p (fun x => f x + g x) = E p f + E p g := by
  simp only [E, mul_add, sum_add_distrib]

lemma E_sub (p f g : α → ℝ) : E p (fun x => f x - g x) = E p f - E p g := by
  simp only [E, mul_sub, sum_sub_distrib]

lemma E_mul (p : α → ℝ) (a : ℝ) (f : α → ℝ) :
    E p (fun x => a * f x) = a * E p f := by
  rw [E, E, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma E_mul' (p f : α → ℝ) (a : ℝ) :
    E p (fun x => f x * a) = E p f * a := by simp only [E, sum_mul, mul_assoc]

lemma E_swap (p : α → ℝ) (q : β → ℝ) (f : α → β → ℝ) :
    E p (fun x => E q (f x)) = E q (fun y => E p (fun x => f x y)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma E_sum (p : α → ℝ) (f : α → β → ℝ) :
    E p (fun x => ∑ y, f x y) = ∑ y, E p (fun x => f x y) := by
  simp only [E, mul_sum]
  exact sum_comm

end Sums

variable (P : FiniteProbDist X)

def wt (P : FiniteProbDist X) (n : ℕ) (s : Sample X n) := sampleWeight P s

lemma wt_nn (n : ℕ) (s : Sample X n) : 0 ≤ wt P n s :=
  by
    unfold wt sampleWeight
    exact prod_nonneg fun i _ => P.hNonneg (s i)

def inc (h : Hist X) (x : Fin X) : Hist X :=
  fun t => h t + if t = x then 1 else 0

def dec (h : Hist X) (x : Fin X) : Hist X :=
  fun t => h t - if t = x then 1 else 0

lemma inc_comm (h : Hist X) (x y : Fin X) : inc (inc h x) y = inc (inc h y) x := by
  funext t
  simp only [inc]
  omega

@[simp] lemma dec_inc (h : Hist X) (x : Fin X) : dec (inc h x) x = h := by
  funext t
  simp [dec, inc]

lemma hist_insert (s : Sample X n) (i : Fin (n+1)) (x : Fin X) :
    count (Fin.insertNth i x s : Sample X (n+1)) = inc (count s) x := by
  funext t
  simp only [count, inc, card_filter]
  rw [Fin.sum_univ_succAbove _ i]
  simp [eq_comm, add_comm]

lemma E_insert (i : Fin (n+1)) (f : Sample X (n+1) → ℝ) :
    E (wt P (n+1)) f = E (wt P n) (fun s =>
      E P.prob fun x => f (Fin.insertNth i x s)) := by
  let e := Fin.insertNthEquiv (fun _ => Fin X) i
  unfold E
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have eq : wt P (n+1) (e (x,s)) = P.prob x * wt P n s := by
    unfold wt sampleWeight
    rw [Fin.prod_univ_succAbove _ i]
    simp [e, Fin.insertNthEquiv_apply]
  rw [eq]
  change P.prob x * wt P n s * f (Fin.insertNth i x s) = _
  ring

lemma wt_total (n : ℕ) : ∑ s, wt P n s = 1 := by
  induction n with
  | zero => simp [wt, sampleWeight]
  | succ n ih =>
    have h := E_insert P (n := n) 0 (fun _ => 1)
    rw [E_const P.hSumOne, E_const ih] at h
    simpa [E] using h

lemma E_point (i : Fin (n+1)) (f : Hist X → Fin X → ℝ) :
    E (wt P (n+1)) (fun s => f (count s) (s i)) =
    E (wt P n) (fun s => E P.prob (fun x => f (inc (count s) x) x)) := by
  rw [E_insert P i]
  simp only [Fin.insertNth_apply_same, hist_insert]

lemma E_pair (i : Fin (n+2)) (j : Fin (n+1)) (f : Hist X → Fin X → Fin X → ℝ) :
    E (wt P (n+2)) (fun s => f (count s) (s i) (s (i.succAbove j))) =
    E (wt P n) (fun s => E P.prob (fun x =>
      E P.prob (fun y => f (inc (inc (count s) x) y) x y))) := by
  rw [E_insert P i, E_insert P j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hist_insert]
  refine E_congr fun s => ?_
  rw [E_swap P.prob P.prob]
  simp only [inc_comm (count s)]


lemma score_bound {c : ℝ} (f : Hist X → Fin X → ℝ)
    (h : ∀ s : Sample X (n+1), ∑ i, f (count s) (s i) ≤ c) :
    ((n+1 : ℕ) : ℝ) * E (wt P n) (fun s => E P.prob fun x => f (inc (count s) x) x) ≤ c := by
  have hs := E_mono (wt_nn P (n+1)) h
  rw [E_const (wt_total P _), E_sum] at hs
  simp only [E_point, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  exact hs

lemma frequencies (s : Sample X n) (f : Fin X → ℝ) :
    ∑ i, f (s i) = ∑ x, (count s x : ℝ) * f x := by
  have elt (i : Fin n) :
      f (s i) = ∑ x, (if s i = x then (1 : ℝ) else 0) * f x := by
    simp
  calc
    _ = ∑ i, ∑ x, (if s i = x then (1 : ℝ) else 0) * f x := sum_congr rfl fun i _ => elt i
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_mul, sum_boole, count]

variable (N : NeighborhoodFn X) (k : ℕ)

def covers (h : Hist X) (x z : Fin X) : Prop := h x = k ∧ z ∈ N.nbr x

open Classical in
def hit (h : Hist X) (z : Fin X) : ℝ :=
  if ∃ x, covers N k h x z then 1 else 0

open Classical in
/-- Only the sole covering value can toggle coverage when its count changes. -/
def sole (h : Hist X) (x z : Fin X) : ℝ :=
  if covers N k h x z ∧ (∀ y, covers N k h y z → y = x) then 1 else 0

lemma hit_range (h : Hist X) (z : Fin X) : 0 ≤ hit N k h z ∧ hit N k h z ≤ 1 := by
  unfold hit
  split <;> simp

lemma sole_nn (h : Hist X) (x z : Fin X) : 0 ≤ sole N k h x z := by
  unfold sole
  split <;> simp

lemma sole_one (h : Hist X) (x z : Fin X) : sole N k h x z ≤ 1 := by
  unfold sole
  split <;> simp

lemma sole_count {h : Hist X} {x z : Fin X} (hpos : sole N k h x z ≠ 0) : h x = k := by
  unfold sole at hpos
  split at hpos
  · rename_i h'
    exact h'.1.1
  · contradiction

lemma sole_sum (h : Hist X) (z : Fin X) : ∑ x, sole N k h x z ≤ 1 := by
  classical
  by_cases e : ∃ x, sole N k h x z ≠ 0
  · obtain ⟨x, hx⟩ := e
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · exact sole_one N k h x z
    intro y _ hy
    unfold sole at hx ⊢
    split at hx
    · rename_i a
      exact ite_eq_right (fun b => hy (a.2 y b.1))
    · contradiction
  · push Not at e
    simp [e]

lemma difference (h : Hist X) (x z : Fin X) :
    hit N k (inc h x) z - hit N k h z =
    sole N k (inc h x) x z - sole N k h x z := by
  classical
  have same (y : Fin X) (ne : y ≠ x) :
      covers N k (inc h x) y z ↔ covers N k h y z := by simp [covers, inc, ne]
  by_cases e : ∃ y, y ≠ x ∧ covers N k h y z
  · obtain ⟨y, hy, hc⟩ := e
    have hc' := (same y hy).mpr hc
    rw [hit, hit, sole, sole, ite_eq_left ⟨y,hc'⟩, ite_eq_left ⟨y,hc⟩,
      ite_eq_right (fun a => hy (a.2 y hc')), ite_eq_right (fun a => hy (a.2 y hc))]
    norm_num
  · have unique (g : Hist X) (honly : ∀ y, covers N k g y z → y = x) :
        hit N k g z = sole N k g x z := by
      unfold hit sole
      have iff : (∃ y, covers N k g y z) ↔
          covers N k g x z ∧ ∀ y, covers N k g y z → y = x := by
        constructor
        · rintro ⟨y, hy⟩
          exact ⟨honly y hy ▸ hy, honly⟩
        · exact fun h' => ⟨x, h'.1⟩
      simp only [iff]
    rw [unique (inc h x) (fun y hy => Classical.byContradiction fun hn => e ⟨y,hn,(same y hn).mp hy⟩),
      unique h (fun y hy => Classical.byContradiction fun hn => e ⟨y,hn,hy⟩)]

def mass (h : Hist X) := E P.prob (hit N k h)
def old (h : Hist X) (x : Fin X) := E P.prob (sole N k h x)
def newHit (h : Hist X) (x : Fin X) := old P N k (inc h x) x
def birth (h : Hist X) := E P.prob (newHit P N k h)

lemma mass_range (h : Hist X) : 0 ≤ mass P N k h ∧ mass P N k h ≤ 1 := by
  constructor
  · exact sum_nonneg (s := univ) fun z _ => mul_nonneg (P.hNonneg z) (hit_range N k h z).1
  · exact (E_mono P.hNonneg (fun z => (hit_range N k h z).2)).trans_eq (E_const P.hSumOne _)

lemma old_nn (h : Hist X) (x : Fin X) : 0 ≤ old P N k h x :=
  sum_nonneg (s := univ) fun z _ => mul_nonneg (P.hNonneg z) (sole_nn N k h x z)

lemma old_sum (h : Hist X) : ∑ x, old P N k h x ≤ 1 := by
  have hs := E_mono P.hNonneg (sole_sum N k h)
  rw [E_sum, E_const P.hSumOne] at hs
  exact hs

lemma old_one (h : Hist X) (x : Fin X) : old P N k h x ≤ 1 :=
  (E_mono P.hNonneg (sole_one N k h x)).trans_eq (E_const P.hSumOne _)

lemma old_zero {h : Hist X} {x : Fin X} (hx : h x ≠ k) : old P N k h x = 0 := by
  have hz (z) : sole N k h x z = 0 := by
    by_contra hne
    exact hx (sole_count N k hne)
  simp [old, hz, E]

lemma mass_difference (h : Hist X) (x : Fin X) :
    mass P N k (inc h x) - mass P N k h = newHit P N k h x - old P N k h x := by
  unfold mass newHit old
  rw [← E_sub, ← E_sub]
  exact E_congr (difference N k h x)

lemma birth_bound (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * E (wt P n) (fun s => birth P N k (count s)) ≤ k := by
  refine score_bound P (old P N k) ?_
  intro s
  rw [frequencies]
  calc
    _ = ∑ x, (k : ℝ) * old P N k (count s) x := by
      refine sum_congr rfl fun x _ => ?_
      by_cases h : count s x = k
      · rw [h]
      · rw [old_zero P N k h, mul_zero, mul_zero]
    _ ≤ k := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (old_sum P N k _)


/-- Collision mass of symbols with at most k occurrences. -/
def light (h : Hist X) (x : Fin X) : ℝ := if h x ≤ k then P.prob x else 0
def collision (h : Hist X) := E P.prob (light P k h)

lemma collision_bound (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * E (wt P n) (fun s => collision P k (count s)) ≤ (k : ℝ) + 1 := by
  let f := fun (h : Hist X) (x : Fin X) => if h x ≤ k+1 then P.prob x else 0
  have eq (h : Hist X) (x : Fin X) : light P k h x = f (inc h x) x := by
    simp [light, f, inc]
  unfold collision
  simp only [funext (eq _)]
  refine score_bound P f ?_
  intro s
  rw [frequencies]
  calc
    _ ≤ ∑ x, ((k : ℝ)+1) * P.prob x := by
      refine sum_le_sum fun x _ => ?_
      unfold f
      split
      · rename_i h
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (P.hNonneg x)
      · rw [mul_zero]
        exact mul_nonneg (by positivity) (P.hNonneg x)
    _ = _ := by rw [← mul_sum, P.hSumOne, mul_one]

/-- If each row distributes at most one unit among light columns,
two opposite entries have small expected product. -/
lemma reciprocal (h : Hist X) (R : Fin X → Fin X → ℝ)
    (hp : ∀ x y, 0 ≤ R x y) (hs : ∀ x, ∑ y, R x y ≤ 1)
    (hz : ∀ x y, k < h y → R x y = 0) :
    E P.prob (fun x => E P.prob fun y => R x y * R y x) ≤ collision P k h := by
  let q x := P.prob x * light P k h x
  have qnn (x) : 0 ≤ q x := by
    apply mul_nonneg (P.hNonneg _)
    unfold light
    split
    · exact P.hNonneg _
    · exact le_rfl
  have b (x y) : R x y ≤ 1 :=
    (single_le_sum (f := R x) (fun i _ => hp x i) (mem_univ y)).trans (hs x)
  have bound (x y) :
      2 * (P.prob x * (P.prob y * (R x y * R y x))) ≤ q x * R x y + q y * R y x := by
    by_cases hx : k < h x
    · rw [hz y x hx, mul_zero, mul_zero, mul_zero, mul_zero, mul_zero, add_zero]
      exact mul_nonneg (qnn x) (hp x y)
    by_cases hy : k < h y
    · rw [hz x y hy, zero_mul, mul_zero, mul_zero, mul_zero, mul_zero, zero_add]
      exact mul_nonneg (qnn y) (hp y x)
    have lx : q x = P.prob x ^ 2 := by
      simp [q, light, le_of_not_gt hx, sq]
    have ly : q y = P.prob y ^ 2 := by
      simp [q, light, le_of_not_gt hy, sq]
    rw [lx, ly]
    calc
      _ ≤ (P.prob x ^ 2 + P.prob y ^ 2) * (R x y * R y x) := by
        have hsq := mul_le_mul_of_nonneg_right
          (show 2 * P.prob x * P.prob y ≤ P.prob x ^ 2 + P.prob y ^ 2 from by
            nlinarith [sq_nonneg (P.prob x - P.prob y)]) (mul_nonneg (hp x y) (hp y x))
        linarith only [hsq]
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hp x y) (b y x)) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hp y x) (b x y)) (sq_nonneg _))
  have row : ∑ x, ∑ y, q x * R x y ≤ collision P k h := by
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (qnn x) (hs x)
  have total := sum_le_sum (s := univ) (fun x _ =>
    sum_le_sum (s := univ) (fun y _ => bound x y))
  simp only [sum_add_distrib, ← mul_sum] at total
  have flip : ∑ x, ∑ y, q y * R y x = ∑ y, q y * ∑ x, R y x := by
    rw [sum_comm]
    simp only [← mul_sum]
  rw [flip] at total
  simp only [← mul_sum] at row
  unfold E
  linarith only [total, row]


def centered (h : Hist X) (x : Fin X) := hit N k h x - mass P N k h

lemma centered_zero (h : Hist X) : E P.prob (centered P N k h) = 0 := by
  unfold centered
  rw [E_sub, E_const P.hSumOne]
  exact sub_self _

def changeIn (h : Hist X) (x y : Fin X) :=
  centered P N k (inc h x) y - centered P N k h y

/-- In the product for two distinct sample positions, both changes are
needed. Terms involving just one change disappear on integrating. -/
lemma center_pair (h : Hist X) :
    E P.prob (fun x => E P.prob fun y =>
      centered P N k (inc h x) y * centered P N k (inc h y) x) =
    E P.prob (fun x => E P.prob fun y =>
      changeIn P N k h x y * changeIn P N k h y x) := by
  let c := centered P N k
  let d := changeIn P N k h
  have hz (x) : E P.prob (fun y => c (inc h x) y * c h x) = 0 := by
    rw [E_mul', centered_zero, zero_mul]
  have hz' (y) : E P.prob (fun x => c h y * d y x) = 0 := by
    unfold d changeIn
    rw [E_mul, E_sub, centered_zero, centered_zero, sub_zero, mul_zero]
  have eq (x y) : c (inc h x) y * c (inc h y) x =
      d x y * d y x + c (inc h x) y * c h x + c h y * d y x := by
    unfold c d changeIn
    ring
  have z : E P.prob (fun x => E P.prob fun y => c h y * d y x) = 0 := by
    rw [E_swap P.prob P.prob (fun x y => c h y * d y x)]
    simp only [hz', E_const P.hSumOne]
  change E P.prob (fun x => E P.prob fun y => c (inc h x) y * c (inc h y) x) = _
  simp only [eq, E_add, hz, add_zero, z]
  rfl

lemma point_bound {u v d b u' v' d' b' : ℝ}
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hu' : 0 ≤ u' ∧ u' ≤ 1) (hv' : 0 ≤ v' ∧ v' ≤ 1)
    (hd' : 0 ≤ d' ∧ d' ≤ 1) (hb' : 0 ≤ b' ∧ b' ≤ 1) :
    (u+v-(d+b)) * (u'+v'-(d'+b')) ≤
    d*d' + v*v' + 2*((u+b)+(u'+b')) := by
  linarith only [
    mul_nonneg (add_nonneg hu.1 hv.1) (add_nonneg hd'.1 hb'.1),
    mul_nonneg (add_nonneg hd.1 hb.1) (add_nonneg hu'.1 hv'.1),
    mul_le_of_le_one_right hu.1 hu'.2, mul_le_of_le_one_right hu.1 hv'.2,
    mul_le_of_le_one_left hu'.1 hv.2, mul_le_of_le_one_right hb.1 hd'.2,
    mul_le_of_le_one_right hb.1 hb'.2, mul_le_of_le_one_left hb'.1 hd.2,
    hu'.1, hb'.1]

lemma change_eq (h : Hist X) (x y : Fin X) :
    changeIn P N k h x y =
    sole N k (inc h x) x y + old P N k h x - (sole N k h x y + newHit P N k h x) := by
  unfold changeIn centered
  linarith only [difference N k h x y, mass_difference P N k h x]


lemma centered_pair_bound (h : Hist X) :
    E P.prob (fun x => E P.prob fun y =>
      centered P N k (inc h x) y * centered P N k (inc h y) x) ≤
      2 * collision P k h + 8 * birth P N k h := by
  let U (x y) := sole N k (inc h x) x y + newHit P N k h x
  have hu : E P.prob (fun x => E P.prob (U x)) = birth P N k h + birth P N k h := by
    unfold U
    simp only [E_add, E_const P.hSumOne]
    rfl
  have hr : E P.prob (fun x => E P.prob fun y => U y x) = birth P N k h + birth P N k h :=
    (E_swap P.prob P.prob U).symm.trans hu
  have hs := reciprocal P k h (fun x y => sole N k h y x)
    (fun x y => sole_nn N k h y x) (sole_sum N k h)
    (fun _ _ ht => Classical.byContradiction fun he => (ne_of_gt ht) (sole_count N k he))
  have ho := reciprocal P k h (fun _ y => old P N k h y)
    (fun _ => old_nn P N k h) (fun _ => old_sum P N k h)
    (fun _ _ ht => old_zero P N k (ne_of_gt ht))
  have sr (g : Hist X) (x y) := And.intro (sole_nn N k g x y) (sole_one N k g x y)
  have orng (g : Hist X) (x) := And.intro (old_nn P N k g x) (old_one P N k g x)
  rw [center_pair]
  calc
    _ ≤ E P.prob (fun x => E P.prob fun y =>
        sole N k h y x * sole N k h x y + old P N k h y * old P N k h x +
          2 * (U y x + U x y)) := by
      refine E_mono P.hNonneg fun x => E_mono P.hNonneg fun y => ?_
      rw [mul_comm, change_eq, change_eq]
      exact point_bound (sr _ _ _) (orng _ _) (sr _ _ _) (orng _ _)
        (sr _ _ _) (orng _ _) (sr _ _ _) (orng _ _)
    _ ≤ _ := by
      simp only [E_add, E_mul]
      linarith only [hr, hu, hs, ho]

def massChange (h : Hist X) (x : Fin X) := mass P N k h - mass P N k (inc h x)

lemma mass_pair_bound (h : Hist X) :
    E P.prob (fun x => E P.prob fun y =>
      massChange P N k (inc h x) y * massChange P N k (inc h y) x) ≤
      collision P k h + E P.prob (fun x => birth P N k (inc h x)) := by
  let R (x y) := old P N k (inc h x) y
  have ho := reciprocal P k h R
    (fun x => old_nn P N k (inc h x)) (fun x => old_sum P N k (inc h x))
    (fun x y ht => old_zero P N k (by unfold inc; omega))
  have he (g : Hist X) (x) : massChange P N k g x = old P N k g x - newHit P N k g x := by
    unfold massChange
    linarith only [mass_difference P N k g x]
  calc
    _ ≤ E P.prob (fun x => E P.prob fun y =>
        R x y * R y x + newHit P N k (inc h x) y) := by
      refine E_mono P.hNonneg fun x => E_mono P.hNonneg fun y => ?_
      rw [he, he]
      unfold R newHit
      linarith only [
        mul_nonneg (old_nn P N k (inc h x) y) (old_nn P N k (inc (inc h y) x) x),
        mul_nonneg (old_nn P N k (inc (inc h x) y) y) (old_nn P N k (inc h y) x),
        mul_le_of_le_one_right (old_nn P N k (inc (inc h x) y) y)
          (old_one P N k (inc (inc h y) x) x)]
    _ ≤ _ := by
      simp only [E_add]
      exact add_le_add ho le_rfl


def residual (h : Hist X) (x : Fin X) := centered P N k (dec h x) x
def shift (h : Hist X) (x : Fin X) := mass P N k (dec h x) - mass P N k h

def pairLoss (h : Hist X) (x y : Fin X) :=
  residual P N k h x * residual P N k h y + shift P N k h x * shift P N k h y

lemma diag_bound (h : Hist X) (x : Fin X) : pairLoss P N k h x x ≤ 2 := by
  have aux (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
      (a-b)*(a-b) ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-(a-b) by linarith) (show 0 ≤ 1+(a-b) by linarith)]
  unfold pairLoss residual shift centered
  linarith only [aux _ _ (hit_range N k (dec h x) x) (mass_range P N k (dec h x)),
    aux _ _ (mass_range P N k (dec h x)) (mass_range P N k h)]

def off (h : Hist X) := E P.prob (fun x => E P.prob fun y =>
  pairLoss P N k (inc (inc h x) y) x y)

lemma off_bound (h : Hist X) :
    off P N k h ≤ 3 * collision P k h + 8 * birth P N k h +
      E P.prob (fun x => birth P N k (inc h x)) := by
  have eq (x y) : pairLoss P N k (inc (inc h x) y) x y =
      centered P N k (inc h x) y * centered P N k (inc h y) x +
      massChange P N k (inc h x) y * massChange P N k (inc h y) x := by
    have dx : dec (inc (inc h x) y) x = inc h y := by rw [inc_comm, dec_inc]
    unfold pairLoss residual shift massChange
    rw [dx, dec_inc, inc_comm h x y]
    ring
  unfold off
  simp only [eq, E_add]
  linarith only [centered_pair_bound P N k h, mass_pair_bound P N k h]

lemma off_expectation (hk : 1 ≤ k) (n : ℕ) :
    ((n+1 : ℕ) : ℝ) * E (wt P n) (fun s => off P N k (count s)) ≤ 15 * (k : ℝ) := by
  have ho := E_mono (wt_nn P n) (fun s => off_bound P N k (count s))
  have hi := E_insert P (n := n) 0 (fun s => birth P N k (count s))
  simp only [hist_insert] at hi
  simp only [E_add, E_mul, ← hi] at ho
  have hlast : ((n+1 : ℕ) : ℝ) * E (wt P (n+1)) (fun s => birth P N k (count s)) ≤ k := by
    have hc := birth_bound P N k (n+1)
    by_cases he : 0 ≤ E (wt P (n+1)) (fun s => birth P N k (count s))
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (n+1)) he).trans hc
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_ge he)).trans
        (Nat.cast_nonneg _)
  have hm := mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg (α := ℝ) (n+1))
  linarith only [hm, hlast, birth_bound P N k n, collision_bound P k n,
    show (1 : ℝ) ≤ k by exact_mod_cast hk]


def totalLoss (s : Sample X n) :=
  ∑ i, ∑ j, pairLoss P N k (count s) (s i) (s j)

lemma row_bound (hk : 1 ≤ k) (i : Fin (n+2)) :
    E (wt P (n+2)) (fun s => ∑ j, pairLoss P N k (count s) (s i) (s j)) ≤ 17 * (k : ℝ) := by
  have hd := E_mono (wt_nn P (n+2)) (fun s => diag_bound P N k (count s) (s i))
  rw [E_const (wt_total P _)] at hd
  rw [E_sum, Fin.sum_univ_succAbove _ i]
  simp only [E_pair P i _ (pairLoss P N k), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb := off_expectation P N k hk n
  unfold off at hb
  linarith only [hd, hb, show (1 : ℝ) ≤ k by exact_mod_cast hk]

lemma total_bound (hk : 1 ≤ k) (n : ℕ) :
    E (wt P (n+2)) (totalLoss P N k) ≤ ((n+2 : ℕ) : ℝ) * (17 * (k : ℝ)) := by
  unfold totalLoss
  rw [E_sum]
  have h := sum_le_sum (s := univ) fun i _ => row_bound P N k (n := n) hk i
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h

lemma total_eq (s : Sample X n) :
    totalLoss P N k s =
      (∑ i, residual P N k (count s) (s i)) ^ 2 +
      (∑ i, shift P N k (count s) (s i)) ^ 2 := by
  simp only [totalLoss, pairLoss, sum_add_distrib, ← mul_sum, ← sum_mul, sq]

/-- Hold out each observation and ask whether its value is covered by
a neighborhood of a symbol occurring exactly k times in the remaining data. -/
def estimator (s : Sample X n) :=
  (∑ i, hit N k (dec (count s) (s i)) (s i)) / (n : ℝ)

lemma mass_eq (s : Sample X n) : eventMass P N k s = mass P N k (count s) := by
  classical
  have ev : heavyHitterEvent N k s = univ.filter (fun z => ∃ x, covers N k (count s) x z) := by
    ext z
    rw [mem_filter]
    simp [heavyHitterEvent, heavyHitters, covers]
  simp [eventMass, ev, mass, E, hit, sum_filter]

lemma sample_bound (hn : 1 ≤ n) (s : Sample X n) :
    (estimator N k s - eventMass P N k s) ^ 2 * (n : ℝ) ^ 2 ≤ 2 * totalLoss P N k s := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have eq :
      (estimator N k s - eventMass P N k s) * (n : ℝ) =
      (∑ i, residual P N k (count s) (s i)) + ∑ i, shift P N k (count s) (s i) := by
    rw [mass_eq, sub_mul, estimator, div_mul_cancel₀ _ hn']
    simp only [residual, centered, shift, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← mul_pow, eq, total_eq]
  exact (show ∀ a b : ℝ, (a+b)^2 ≤ 2*(a^2+b^2) from
    fun a b => by nlinarith only [sq_nonneg (a-b)]) _ _


lemma risk (hk : 1 ≤ k) (n : ℕ) :
    expectedError P N k (n := n+2) (estimator N k) ≤ 34 * (k : ℝ) / ((n+2 : ℕ) : ℝ) := by
  have hp : 0 < ((n+2 : ℕ) : ℝ) := by positivity
  have h := E_mono (wt_nn P (n+2)) (sample_bound P N k (by omega))
  rw [E_mul', E_mul] at h
  change expectedError P N k (n := n+2) (estimator N k) * ((n+2 : ℕ) : ℝ)^2 ≤ _ at h
  rw [le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h, total_bound P N k hk n]

lemma one_sample (hk : 1 ≤ k) :
    expectedError P N k (n := 1) (fun _ => 0) ≤ 34 * (k : ℝ) / (1 : ℕ) := by
  have h (s : Sample X 1) : (0 - eventMass P N k s)^2 ≤ 1 := by
    rw [mass_eq]
    obtain ⟨ha, hb⟩ := mass_range P N k (count s)
    nlinarith only [ha, hb]
  have ht := E_mono (wt_nn P 1) h
  rw [E_const (wt_total P _)] at ht
  exact ht.trans (by rw [Nat.cast_one, div_one]; linarith only [show (1 : ℝ) ≤ k by exact_mod_cast hk])


end
end NeighborhoodRisk

open NeighborhoodRisk

theorem BR.solution : Boundless.Problems.Curated.HeavyHitterNeighborhoodEstimation.Goal := by
  refine ⟨34, by norm_num, ?_⟩
  intro X k n _ hk hn N
  match n with
  | 0 => omega
  | 1 => exact ⟨fun _ => 0, fun P => one_sample P N k hk⟩
  | n+2 => exact ⟨estimator N k, fun P => risk P N k hk n⟩
