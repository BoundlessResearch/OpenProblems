import Boundless.Problems.ReserveLean.W19DbCkr
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
An LP bound for CKR-Pivot on complete signed graphs. We reallocate all
short positive disagreements to long pairs. A large directed charge to one
such pair bounds the total charge from that endpoint, giving a uniform gain.
-/

namespace CKRBound

def gamma : ℚ := 1 / 4096

def factor : ℚ := 3 - gamma / 4

lemma gamma_pos : 0 < gamma := by norm_num [gamma]

lemma factor_range : 0 < factor ∧ factor < 3 := by norm_num [factor, gamma]

/-- A step and its integral up to x. -/
def cut (s r : ℚ) : ℚ := if r < s then 1 else 0

/-- The baseline and the saving interval at distance d. -/
def baseline (b : Bool) (d r : ℚ) : ℚ :=
  if b then 2 * cut d r - cut (d/2) r
  else 2 + cut d r - 3 * cut (d/2) r

def window (d r : ℚ) : ℚ := cut (3*d/4) r - cut (d/2) r

/-- Unit of the extra budget spent on positive edges. -/
def allowance (b : Bool) (d r : ℚ) : ℚ := if b then cut (3*d) r else 0

def rate (b : Bool) (d r : ℚ) : ℚ :=
  baseline b d r - gamma * window d r + (gamma/25) * allowance b d r

def primitive (b : Bool) (d x : ℚ) : ℚ :=
  (if b then 2 * min x d - min x (d/2) else 2*x + min x d - 3 * min x (d/2)) -
  gamma * (min x (3*d/4) - min x (d/2)) +
  gamma/25 * (if b then min x (3*d) else 0)

def price (b : Bool) (d : ℚ) : ℚ := if b then d else 1-d

lemma primitive_zero (b : Bool) (d : ℚ) (hd : 0 ≤ d) : primitive b d 0 = 0 := by
  have h1 : 0 ≤ d/2 := by linarith
  have h2 : 0 ≤ 3*d/4 := by linarith
  have h3 : 0 ≤ 3*d := by linarith
  cases b <;> simp [primitive, min_eq_left hd, min_eq_left h1, min_eq_left h2, min_eq_left h3]

/-- Twice the integrated rate, with the radius clipped to [0, 1/2]. -/
lemma clipped (b : Bool) (d : ℚ) (hd : 0 ≤ d) (hu : d ≤ 1) :
    2 * primitive b d (1/2) ≤ factor * price b d := by
  have h : d/2 ≤ 1/2 := by linarith
  have le : min (1/2 : ℚ) (3*d) ≤ 3*d := min_le_right _ _
  have nd : min (1/2 : ℚ) d ≤ d := min_le_right _ _
  have nr : min (1/2 : ℚ) d ≤ 1/2 := min_le_left _ _
  cases b <;> simp only [primitive, price, factor, gamma, Bool.false_eq_true,
    ↓reduceIte, min_eq_right h] <;>
    rcases le_total (3*d/4) (1/2) with a|a
  · rw [min_eq_right a]
    linarith
  · rw [min_eq_left a]
    linarith
  · rw [min_eq_right a]
    linarith
  · rw [min_eq_left a]
    linarith

lemma jaccard_bound {a b c j h k : ℚ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (ca : c ≤ a) (cb : c ≤ b) (hj : j = c / (a+b-c))
    (nnk : 0 ≤ k) (uh : h ≤ c/a) (uk : k ≤ c/b) :
    h * k ≤ j := by
  have hab : 0 < a+b-c := by linarith
  have hcc : c*(a+b-c) ≤ a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr ca) (sub_nonneg.mpr cb)]
  refine le_trans (mul_le_mul uh uk nnk (by positivity)) ?_
  rw [hj, div_mul_div_comm, div_le_div_iff₀ (by positivity) hab]
  nlinarith only [mul_le_mul_of_nonneg_left hcc hc]

lemma pair_saving (b : Bool) {j h k : ℚ} (j1 : j ≤ 1)
    (hk : h*k ≤ j) (h1 : h ≤ 1) (k1 : k ≤ 1)
    (x y : ℚ) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (ex : 63/64 < h → x = 1) (ey : 63/64 < k → y = 1) :
    (if b then 1-j else j) + h + k ≤
      (if b then (2 : ℚ) else 3) - gamma + gamma * (x+y) := by
  have trivial : (if b then 1-j else j) + h + k ≤ (if b then (2 : ℚ) else 3) := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · linarith
    nlinarith only [hk, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr k1)]
  by_cases a : 63/64 < h
  · rw [ex a]
    unfold gamma
    linarith
  by_cases c : 63/64 < k
  · rw [ey c]
    unfold gamma
    linarith
  have w : 1/64* (1/64 : ℚ) ≤ (1-h)*(1-k) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, gamma] at * <;> linarith

end CKRBound

namespace CKRBound
open Reserve.W19.CKR Finset
variable {n : ℕ} {g : Instance n} {d : Distance n} {r : ℚ}

/-- Treat the (uncounted) diagonal as positive, with zero LP cost. -/
def sign (g : Instance n) (i j : Vertex n) : Bool :=
  if i = j then true else g.positive i j

lemma sign_symm (hg : WellFormed g) (i j : Vertex n) : sign g i j = sign g j i := by
  by_cases h : i = j
  · subst j; rfl
  simp [sign, h, Ne.symm h, hg.1 i j]

def ball (d : Distance n) (r : ℚ) (i : Vertex n) : Finset (Vertex n) :=
  univ.filter (fun v => d i v ≤ r)

@[simp] lemma mem_ball {i v : Vertex n} : v ∈ ball d r i ↔ d i v ≤ r := by
  simp [ball]

lemma center (hd : LPFeasible g d) (hr : 0 ≤ r) (i : Vertex n) :
    i ∈ ball d r i := by rw [mem_ball, hd.1]; exact hr

def mass (d : Distance n) (r : ℚ) (i : Vertex n) : ℚ := (ball d r i).card

def common (d : Distance n) (r : ℚ) (i j : Vertex n) : ℚ :=
  (ball d r i ∩ ball d r j).card

def denom (d : Distance n) (r : ℚ) (i j : Vertex n) : ℚ :=
  (ball d r i ∪ ball d r j).card

def jac (d : Distance n) (r : ℚ) (i j : Vertex n) : ℚ :=
  common d r i j / denom d r i j

/-- Contribution from the part of the second ball outside the first. -/
def spill (d : Distance n) (r : ℚ) (i j : Vertex n) : ℚ :=
  (((ball d r j \ ball d r i).card : ℕ) : ℚ) / denom d r i j

lemma common_symm (d : Distance n) (r : ℚ) (i j : Vertex n) :
    common d r i j = common d r j i := by unfold common; rw [inter_comm]

lemma denom_symm (d : Distance n) (r : ℚ) (i j : Vertex n) :
    denom d r i j = denom d r j i := by unfold denom; rw [union_comm]

lemma jac_symm (d : Distance n) (r : ℚ) (i j : Vertex n) :
    jac d r i j = jac d r j i := by unfold jac; rw [common_symm d r i j, denom_symm d r i j]

lemma mass_pos (hd : LPFeasible g d) (hr : 0 ≤ r) (i : Vertex n) : 0 < mass d r i := by
  unfold mass
  exact_mod_cast (card_pos.mpr ⟨i,center hd hr i⟩ : 0 < (ball d r i).card)

lemma mass_le (d : Distance n) (r : ℚ) (i j : Vertex n) :
    mass d r i ≤ denom d r i j := by
  unfold mass denom
  exact_mod_cast card_le_card (show ball d r i ⊆ ball d r i ∪ ball d r j from subset_union_left)

lemma denom_pos (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    0 < denom d r i j := (mass_pos hd hr i).trans_le (mass_le d r i j)

lemma common_le (d : Distance n) (r : ℚ) (i j : Vertex n) :
    common d r i j ≤ mass d r i := by
  unfold common mass
  exact_mod_cast card_le_card (show ball d r i ∩ ball d r j ⊆ ball d r i from inter_subset_left)

lemma common_nn (d : Distance n) (r : ℚ) (i j : Vertex n) :
    0 ≤ common d r i j := by unfold common; positivity

lemma jac_le (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    jac d r i j ≤ 1 :=
  (div_le_one (denom_pos hd hr i j)).mpr ((common_le d r i j).trans (mass_le d r i j))

lemma jac_self (hd : LPFeasible g d) (hr : 0 ≤ r) (i : Vertex n) : jac d r i i = 1 := by
  have e : common d r i i = denom d r i i := by simp [common,denom]
  exact (div_eq_iff (denom_pos hd hr i i).ne').mpr (by rw [one_mul, e])

lemma denom_val (d : Distance n) (r : ℚ) (i j : Vertex n) :
    denom d r i j = mass d r i + mass d r j - common d r i j := by
  rw [eq_sub_iff_add_eq]
  unfold denom mass common
  exact_mod_cast card_union_add_card_inter (ball d r i) (ball d r j)

lemma spill_formula (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    spill d r i j = 1 - mass d r i / denom d r i j := by
  have h : ((ball d r j \ ball d r i).card : ℚ) + common d r i j = mass d r j := by
    rw [common_symm]
    unfold common mass
    exact_mod_cast card_sdiff_add_card_inter (ball d r j) (ball d r i)
  unfold spill
  rw [div_eq_iff (denom_pos hd hr i j).ne', sub_mul, one_mul,
    div_mul_cancel₀ _ (denom_pos hd hr i j).ne', denom_val]
  linarith

lemma spill_add (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    spill d r i j + spill d r j i = 1 - jac d r i j := by
  rw [spill_formula hd hr,spill_formula hd hr,denom_symm d r j i]
  unfold jac
  have h : (mass d r i + mass d r j - common d r i j) / denom d r i j = 1 := by
    rw [← denom_val, div_self (denom_pos hd hr i j).ne']
  rw [sub_div, add_div] at h
  linarith

lemma common_zero (hd : LPFeasible g d) {i j : Vertex n} (h : r < d i j / 2) :
    common d r i j = 0 := by
  have empty : ball d r i ∩ ball d r j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    simp only [mem_inter, mem_ball] at hk
    have edge := hd.2.2.2.1 i j k
    rw [hd.2.1 k j] at edge
    linarith
  simp [common, empty]

end CKRBound

namespace CKRBound
open Reserve.W19.CKR Finset
variable {n : ℕ} {g : Instance n} {d : Distance n} {r : ℚ}

/-- A short positive ij pays for each center k in the j-ball but not in
the i-ball. Charge this contribution to the directed long pair ik. -/
def via (g : Instance n) (d : Distance n) (r : ℚ) (i j k : Vertex n) : ℚ :=
  if d i j ≤ r ∧ sign g i j = true ∧ d j k ≤ r ∧ r < d i k then
    1 / denom d r i j
  else 0

def flow (g : Instance n) (d : Distance n) (r : ℚ) (i k : Vertex n) : ℚ :=
  ∑ j, via g d r i j k

def moved (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n) : ℚ :=
  if d i j ≤ r ∧ sign g i j = true then spill d r i j else 0

lemma via_total (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n) :
    (∑ k, via g d r i j k) = moved g d r i j := by
  by_cases h : d i j ≤ r ∧ sign g i j = true
  · have hset : univ.filter (fun k => d j k ≤ r ∧ r < d i k) = ball d r j \ ball d r i := by
      ext k
      simp [not_le]
    simp only [via, moved,h.1,h.2,true_and,↓reduceIte]
    rw [← sum_filter, hset, sum_const, nsmul_eq_mul, mul_one_div]
    rfl
  simp only [via,moved,← and_assoc, not_and_or] at *
  rcases h with h|h <;> simp [h]

lemma flow_sum (g : Instance n) (d : Distance n) (r : ℚ) (i : Vertex n) :
    (∑ k, flow g d r i k) = ∑ j, moved g d r i j := by
  unfold flow
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => via_total _ _ _ i j)

lemma via_nn (hd : LPFeasible g d) (hr : 0 ≤ r) (i j k : Vertex n) :
    0 ≤ via g d r i j k := by
  have hp := denom_pos hd hr i j
  unfold via
  split <;> positivity

lemma flow_nn (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    0 ≤ flow g d r i j := sum_nonneg (fun k _ => via_nn hd hr i k j)

lemma flow_short (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n)
    (h : d i j ≤ r) : flow g d r i j = 0 := by
  simp [flow, via, not_lt.mpr h]

lemma unit_transfer (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    mass d r i * (1 / denom d r i j) ≤ 1 := by
  rw [mul_one_div, div_le_one (denom_pos hd hr i j)]
  exact mass_le _ _ _ _

lemma flow_le (hd : LPFeasible g d) (hr : 0 ≤ r) (i k : Vertex n) :
    flow g d r i k ≤ common d r i k / mass d r i := by
  rw [le_div_iff₀ (mass_pos hd hr i), mul_comm, flow, mul_sum]
  have cn : common d r i k = ∑ j, if d i j ≤ r ∧ d j k ≤ r then (1 : ℚ) else 0 := by
    rw [sum_boole, common]
    congr 2
    ext j
    simp [hd.2.1 j k]
  rw [cn]
  refine sum_le_sum (fun j _ => ?_)
  unfold via
  split
  · rename_i h
    rw [ite_eq_left (And.intro h.1 h.2.2.1)]
    exact unit_transfer hd hr i j
  rw [mul_zero]
  split <;> norm_num

lemma flow_one (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    flow g d r i j ≤ 1 := by
  refine (flow_le hd hr i j).trans ?_
  exact (div_le_one (mass_pos hd hr i)).mpr (common_le _ _ _ _)

lemma flow_product (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    flow g d r i j * flow g d r j i ≤ jac d r i j := by
  refine jaccard_bound (mass_pos hd hr i) (mass_pos hd hr j) (common_nn d r i j)
    (common_le d r i j) ?_ ?_ (flow_nn hd hr j i) (flow_le hd hr i j) ?_
  · rw [common_symm]; exact common_le _ _ _ _
  · unfold jac; rw [denom_val]
  · rw [common_symm]; exact flow_le hd hr j i

/-- A high directed charge forces a small total at the same endpoint. -/
lemma row_cap (hd : LPFeasible g d) (hr : 0 ≤ r) (i w : Vertex n) :
    (∑ k, flow g d r i k) + mass d r i * flow g d r i w ≤ mass d r i := by
  have total : (∑ j, if d i j ≤ r then (1 : ℚ) else 0) = mass d r i := by
    rw [sum_boole]
    rfl
  rw [flow_sum, flow, mul_sum, ← sum_add_distrib]
  refine le_trans (sum_le_sum (s := univ) ?_) total.le
  intro j _
  by_cases h : d i j ≤ r ∧ sign g i j = true
  · rw [moved, ite_eq_left h, spill_formula hd hr, ite_eq_left h.1]
    have hn := mass_pos hd hr i
    have hp := denom_pos hd hr i j
    unfold via
    split
    · rw [mul_one_div]; linarith
    · rw [mul_zero]
      linarith [div_nonneg hn.le hp.le]
  have hv : via g d r i j w = 0 := by
    unfold via
    exact ite_eq_right (fun a => h ⟨a.1,a.2.1⟩)
  rw [moved, ite_eq_right h, hv, mul_zero, add_zero]
  split <;> norm_num

end CKRBound

namespace CKRBound
open Reserve.W19.CKR Finset
variable {n : ℕ} {g : Instance n} {d : Distance n} {r : ℚ}

def exceptionWeight (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n) : ℚ :=
  if r < 3 * d i j / 4 ∧ 63/64 < flow g d r i j then 1 else 0

def available (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n) : ℚ :=
  allowance (sign g i j) (d i j) r

lemma exception_nn (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n) :
    0 ≤ exceptionWeight g d r i j := by unfold exceptionWeight; split <;> norm_num

lemma available_nn (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n) :
    0 ≤ available g d r i j := by
  unfold available allowance cut
  split_ifs <;> norm_num

lemma mult_flow (hd : LPFeasible g d) (hr : 0 ≤ r) (i k : Vertex n)
    (h : r < 3 * d i k / 4) :
    mass d r i * flow g d r i k ≤ ∑ j, available g d r i j := by
  rw [flow, mul_sum]
  refine sum_le_sum (fun j _ => ?_)
  unfold via
  split
  · rename_i e
    have w : r < 3 * d i j := by linarith [hd.2.2.2.1 i k j, e.2.2.1]
    have eq : available g d r i j = 1 := by simp [available, allowance, cut, e.2.1,w]
    rw [eq]
    exact unit_transfer hd hr _ _
  rw [mul_zero]
  exact available_nn _ _ _ _ _

lemma pay_exceptions (hd : LPFeasible g d) (hr : 0 ≤ r) (i : Vertex n) :
    50 * (∑ j, exceptionWeight g d r i j) ≤ ∑ j, available g d r i j := by
  by_cases ex : ∃ k, r < 3*d i k/4 ∧ 63/64 < flow g d r i k
  · obtain ⟨k,hk,hh⟩ := ex
    have aux : 63/64 * (∑ j, exceptionWeight g d r i j) ≤ ∑ j, flow g d r i j := by
      rw [mul_sum]
      refine sum_le_sum (fun j _ => ?_)
      unfold exceptionWeight
      split
      · rename_i h
        rw [mul_one]
        exact h.2.le
      rw [mul_zero]
      exact flow_nn hd hr i j
    have key := mul_lt_mul_of_pos_left hh (mass_pos hd hr i)
    have budget := mult_flow hd hr i k hk
    have cap := row_cap hd hr i k
    linarith only [aux,key,budget,cap,mass_pos hd hr i]
  have hz (k : Vertex n) : exceptionWeight g d r i k = 0 :=
    ite_eq_right (fun e => ex ⟨k,e⟩)
  simp only [hz,sum_const_zero,mul_zero]
  exact sum_nonneg (fun j _ => available_nn _ _ _ _ _)

def actual (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n) : ℚ :=
  if sign g i j then 1 - jac d r i j else jac d r i j

def direct (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n) : ℚ :=
  if sign g i j then (if r < d i j then 1 - jac d r i j else 0)
  else jac d r i j

def charged (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n) : ℚ :=
  direct g d r i j + flow g d r i j + flow g d r j i

lemma actual_eq (hg : WellFormed g) (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    actual g d r i j = direct g d r i j + moved g d r i j + moved g d r j i := by
  unfold actual direct moved
  rw [sign_symm hg j i, hd.2.1 j i]
  by_cases hs : sign g i j = true
  · by_cases h : d i j ≤ r
    · simp [hs,h, not_lt.mpr h, spill_add hd hr]
    simp [hs,h, lt_of_not_ge h]
  simp [hs]

lemma redistribute (hg : WellFormed g) (hd : LPFeasible g d) (hr : 0 ≤ r) :
    (∑ i, ∑ j, actual g d r i j) = ∑ i, ∑ j, charged g d r i j := by
  have swap (f : Vertex n → Vertex n → ℚ) : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  simp only [actual_eq hg hd hr, charged, sum_add_distrib]
  rw [swap (moved g d r), swap (flow g d r)]
  simp only [flow_sum]

end CKRBound

namespace CKRBound
open Reserve.W19.CKR Finset
variable {n : ℕ} {g : Instance n} {d : Distance n} {r : ℚ}

def mainRate (g : Instance n) (d : Distance n) (r : ℚ) (i j : Vertex n) :=
  baseline (sign g i j) (d i j) r - gamma * window (d i j) r

lemma charged_le (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    charged g d r i j ≤ mainRate g d r i j +
      gamma * (exceptionWeight g d r i j + exceptionWeight g d r j i) := by
  have ds := hd.2.1 j i
  have jj := jac_le hd hr i j
  have ex : 0 ≤ gamma * (exceptionWeight g d r i j + exceptionWeight g d r j i) :=
    mul_nonneg gamma_pos.le (add_nonneg (exception_nn _ _ _ _ _) (exception_nn _ _ _ _ _))
  by_cases long : r < d i j
  swap
  · have sh : d i j ≤ r := le_of_not_gt long
    have sh' : d j i ≤ r := ds.le.trans sh
    refine le_trans ?_ (le_add_of_nonneg_right ex)
    rw [charged,flow_short _ _ _ _ _ sh,flow_short _ _ _ _ _ sh']
    have a : ¬ r < d i j / 2 := by linarith
    have b : ¬ r < 3*d i j / 4 := by linarith
    cases h : sign g i j <;> simp [direct,mainRate,baseline,window,cut,long,h,a,b]
    linarith
  have hp := flow_product hd hr i j
  have p := flow_one hd hr i j
  have q := flow_one hd hr j i
  by_cases far : r < d i j / 2
  · have c := common_zero hd far
    have z : flow g d r i j = 0 := by
      apply le_antisymm _ (flow_nn hd hr i j)
      simpa only [c,zero_div] using flow_le hd hr i j
    have z' : flow g d r j i = 0 := by
      apply le_antisymm _ (flow_nn hd hr j i)
      simpa only [common_symm d r j i,c,zero_div] using flow_le hd hr j i
    have w : r < 3*d i j/4 := by linarith
    refine le_trans ?_ (le_add_of_nonneg_right ex)
    cases h : sign g i j <;>
      norm_num [charged,direct,mainRate,baseline,window,cut,long,far,w,h,jac,c,z,z']
  by_cases w : r < 3*d i j/4
  · have s := pair_saving (sign g i j) jj hp p q
        (exceptionWeight g d r i j) (exceptionWeight g d r j i)
        (exception_nn _ _ _ _ _) (exception_nn _ _ _ _ _)
        (fun e => ite_eq_left ⟨w,e⟩)
        (fun e => ite_eq_left ⟨by rw [ds]; exact w,e⟩)
    cases h : sign g i j <;>
      norm_num [charged,direct,mainRate,baseline,window,cut,long,far,w,h] at s ⊢ <;> exact s
  refine le_trans ?_ (le_add_of_nonneg_right ex)
  cases h : sign g i j <;>
    norm_num [charged,direct,mainRate,baseline,window,cut,long,far,w,h]
  · linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr q)]

def totalRate (g : Instance n) (d : Distance n) (r : ℚ) : ℚ :=
  ∑ i, ∑ j, rate (sign g i j) (d i j) r

lemma pointwise_sum (hg : WellFormed g) (hd : LPFeasible g d) (hr : 0 ≤ r) :
    (∑ i, ∑ j, actual g d r i j) ≤ totalRate g d r := by
  rw [redistribute hg hd hr]
  have cost := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => charged_le hd hr i j))
  have pay := sum_le_sum (s := univ) (fun i _ => pay_exceptions hd hr i)
  rw [← mul_sum] at pay
  simp only [sum_add_distrib, ← mul_sum] at cost
  have symm : (∑ i, ∑ j, exceptionWeight g d r j i) = ∑ i, ∑ j, exceptionWeight g d r i j :=
    sum_comm
  rw [symm] at cost
  have e : totalRate g d r = (∑ i, ∑ j, mainRate g d r i j) +
      gamma / 25 * ∑ i, ∑ j, available g d r i j := by
    simp only [totalRate,rate,mainRate,available,sum_add_distrib,← mul_sum]
  rw [e]
  refine cost.trans (add_le_add_right ?_ _)
  unfold gamma
  linarith only [pay]

end CKRBound

namespace CKRBound
open Reserve.W19.CKR Finset

/-- A function with a continuous piecewise affine primitive, specified by
the slopes on open cells. Values at the finitely many cuts are irrelevant. -/
def StepPrimitive (f F : ℚ → ℚ) : Prop :=
  ∃ E : Finset ℚ, ∀ a b t : ℚ, a < t → t < b →
    (∀ x ∈ E, x ≤ a ∨ b ≤ x) → F b - F a = (b-a)*f t

lemma min_step (s a b t : ℚ) (ha : a < t) (hb : t < b) (h : s ≤ a ∨ b ≤ s) :
    min b s - min a s = (b-a)*cut s t := by
  rcases h with x|x
  · have z : ¬ t < s := by linarith
    rw [min_eq_right (by linarith : s ≤ b), min_eq_right x]
    simp [cut,z]
  · have z : t < s := by linarith
    rw [min_eq_left x, min_eq_left (by linarith : a ≤ s)]
    simp [cut,z]

lemma rate_primitive (p : Bool) (d : ℚ) : StepPrimitive (rate p d) (primitive p d) := by
  refine ⟨{d,d/2,3*d/4,3*d}, ?_⟩
  intro a b t ha hb h
  have x := min_step d a b t ha hb (h _ (by simp))
  have y := min_step (d/2) a b t ha hb (h _ (by simp))
  have z := min_step (3*d/4) a b t ha hb (h _ (by simp))
  have w := min_step (3*d) a b t ha hb (h _ (by simp))
  cases p <;> simp only [rate,primitive,baseline,window,allowance,gamma,
      Bool.false_eq_true,↓reduceIte] <;> linarith

lemma step_sum {α : Type} (S : Finset α) (f F : α → ℚ → ℚ)
    (h : ∀ i, StepPrimitive (f i) (F i)) :
    StepPrimitive (fun r => ∑ i ∈ S, f i r) (fun r => ∑ i ∈ S, F i r) := by
  classical
  unfold StepPrimitive at h
  choose E hE using h
  refine ⟨S.biUnion E, ?_⟩
  intro a b t ha hb hB
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl (fun i hi => hE i a b t ha hb ?_)
  exact fun x hx => hB x (mem_biUnion.mpr ⟨i,hi,hx⟩)

/-- Subdivide at the finitely many thresholds not already listed in the
catalog's breakpoints. This avoids an assumption that the rate is affine
on an entire original cell. -/
lemma subdivide (E : Finset ℚ) (F : ℚ → ℚ) (q s t : ℚ) (st : s ≤ t)
    (H : ∀ a b : ℚ, s ≤ a → a < b → b ≤ t → (∀ x ∈ E, x ≤ a ∨ b ≤ x) →
      (b-a)*q ≤ F b - F a) : (t-s)*q ≤ F t - F s := by
  induction E using Finset.induction_on generalizing s t with
  | empty =>
    rcases st.eq_or_lt with h|h
    · subst t; simp
    exact H s t le_rfl h le_rfl (by simp)
  | @insert x E _ ih =>
    have part (a b : ℚ) (sa : s ≤ a) (ab : a ≤ b) (bt : b ≤ t)
        (outside : x ≤ a ∨ b ≤ x) : (b-a)*q ≤ F b - F a := by
      apply ih a b ab
      intro c d ac cd db h
      apply H c d (sa.trans ac) cd (db.trans bt)
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact outside.imp (fun e => e.trans ac) (fun e => db.trans e)
      exact h y hy
    by_cases mid : s < x ∧ x < t
    · have l := part s x le_rfl mid.1.le mid.2.le (Or.inr le_rfl)
      have r := part x t mid.1.le mid.2.le le_rfl (Or.inl le_rfl)
      linarith
    exact part s t le_rfl st le_rfl (by rcases le_or_gt x s with a|a
                                        · exact Or.inl a
                                        exact Or.inr (le_of_not_gt (fun b => mid ⟨a,b⟩)))

lemma StepPrimitive.lower {f F : ℚ → ℚ} (h : StepPrimitive f F) (s t q : ℚ) (st : s ≤ t)
    (hq : ∀ r, s < r → r < t → q ≤ f r) : (t-s)*q ≤ F t-F s := by
  obtain ⟨E,h⟩ := h
  apply subdivide E F q s t st
  intro a b sa ab bt zero
  let r := (a+b)/2
  have ar : a < r := by unfold r; linarith
  have rb : r < b := by unfold r; linarith
  rw [h a b r ar rb zero]
  exact mul_le_mul_of_nonneg_left (hq r (lt_of_le_of_lt sa ar) (lt_of_lt_of_le rb bt))
    (sub_nonneg.mpr ab.le)

variable {n : ℕ}

def totalPrimitive (g : Instance n) (d : Distance n) (r : ℚ) : ℚ :=
  ∑ i, ∑ j, primitive (sign g i j) (d i j) r

lemma summed_primitive (g : Instance n) (d : Distance n) :
    StepPrimitive (totalRate g d) (totalPrimitive g d) := by
  unfold totalRate totalPrimitive
  exact step_sum univ (fun i r => ∑ j, rate (sign g i j) (d i j) r)
    (fun i r => ∑ j, primitive (sign g i j) (d i j) r)
    (fun i => step_sum univ (fun j => rate (sign g i j) (d i j))
      (fun j => primitive (sign g i j) (d i j)) (fun j => rate_primitive _ _))

end CKRBound

namespace CKRBound
open Reserve.W19.CKR Finset

/-- Walk along a sorted list. The list may have repetitions. -/
lemma walk_list (L : List ℚ) (f F : ℚ → ℚ)
    (step : ∀ a b : ℚ, 0 ≤ a → a ≤ b → b ≤ 1/2 →
      (∀ u ∈ L, u ≤ a ∨ b ≤ u) → (b-a)*(2*f ((a+b)/2)) ≤ F b - F a)
    (tail : List ℚ) (a : ℚ) (sort : List.Pairwise (· ≤ ·) (a::tail))
    (lo : 0 ≤ a) (hi : ∀ u ∈ a::tail, u ≤ 1/2)
    (last : 1/2 ∈ a::tail) (left : ∀ u ∈ L, u ≤ a ∨ u ∈ tail) :
    2 * integralCells f (a::tail) ≤ F (1/2)-F a := by
  induction tail generalizing a with
  | nil =>
    have ha : 1/2 = a := by simpa only [List.mem_singleton] using last
    rw [ha]
    simp [integralCells]
  | cons b xs ih =>
    have ⟨ab',sort'⟩ := List.pairwise_cons.mp sort
    have ab : a ≤ b := ab' b (by simp)
    have hi' : ∀ u ∈ b::xs, u ≤ 1/2 := fun u hu => hi u (List.mem_cons_of_mem _ hu)
    have hb := hi' b (by simp)
    have last' : 1/2 ∈ b::xs := by
      rcases List.mem_cons.mp last with h|h
      · exact List.mem_cons.mpr (Or.inl (le_antisymm (h.le.trans ab) hb))
      exact h
    have left' : ∀ u ∈ L, u ≤ b ∨ u ∈ xs := by
      intro u hu
      rcases left u hu with h|h
      · exact Or.inl (h.trans ab)
      rcases List.mem_cons.mp h with h|h
      · exact Or.inl h.le
      exact Or.inr h
    have seg : ∀ u ∈ L, u ≤ a ∨ b ≤ u := by
      intro u hu
      rcases left u hu with h|h
      · exact Or.inl h
      rcases List.mem_cons.mp h with h|h
      · exact Or.inr h.ge
      exact Or.inr ((List.pairwise_cons.mp sort').1 u h)
    have w := ih b sort' (lo.trans ab) hi' last' left'
    have z := step a b lo ab hb seg
    rw [integralCells]
    linarith only [w,z]

lemma walk_all (L : List ℚ) (f F : ℚ → ℚ)
    (sort : List.Pairwise (· ≤ ·) L) (bounds : ∀ u ∈ L, 0 ≤ u ∧ u ≤ 1/2)
    (zero : 0 ∈ L) (top : 1/2 ∈ L)
    (step : ∀ a b : ℚ, 0 ≤ a → a ≤ b → b ≤ 1/2 →
      (∀ u ∈ L, u ≤ a ∨ b ≤ u) → (b-a)*(2*f ((a+b)/2)) ≤ F b - F a) :
    2 * integralCells f L ≤ F (1/2)-F 0 := by
  cases L with
  | nil => simp at zero
  | cons a tail =>
    have h : a = 0 := by
      rcases List.mem_cons.mp zero with h|h
      · exact h.symm
      exact le_antisymm ((List.pairwise_cons.mp sort).1 0 h) (bounds a (by simp)).1
    subst a
    refine walk_list _ f F step tail 0 sort le_rfl (fun u hu => (bounds u hu).2) top ?_
    intro u hu
    exact (List.mem_cons.mp hu).imp (fun e => e.le) id

variable {n : ℕ} {d : Distance n}
lemma breaks_sorted (d : Distance n) : List.Pairwise (· ≤ ·) (breakpoints d) := by
  let cmp := fun a b : ℚ => decide (a ≤ b)
  have trans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have total : ∀ a b, (cmp a b || cmp b a) = true := by
    intro a b
    simpa only [cmp,Bool.or_eq_true,decide_eq_true_eq] using le_total a b
  unfold breakpoints
  have h := List.pairwise_mergeSort trans total
  simp only [cmp,decide_eq_true_eq] at h
  exact h _

lemma breaks_mem (d : Distance n) (u : ℚ) :
    u ∈ breakpoints d ↔ u = 0 ∨ u = 1/2 ∨
      (∃ i j, d i j = u) ∧ 0 ≤ u ∧ u ≤ 1/2 := by
  simp [breakpoints,List.mem_mergeSort]

lemma constant_cell (d : Distance n) (g : Instance n) (a b r s : ℚ)
    (ha : 0 ≤ a) (hb : b ≤ 1/2)
    (empty : ∀ u ∈ breakpoints d, u ≤ a ∨ b ≤ u)
    (ar : a < r) (rb : r < b) (as' : a < s) (sb : s < b) :
    conditionalCost g d r = conditionalCost g d s := by
  have eq (i j : Vertex n) : d i j ≤ r ↔ d i j ≤ s := by
    by_cases w : 0 ≤ d i j ∧ d i j ≤ 1/2
    · have mem : d i j ∈ breakpoints d := (breaks_mem _ _).mpr
        (Or.inr (Or.inr ⟨⟨i,j,rfl⟩,w⟩))
      rcases empty _ mem with h|h <;> constructor <;> intro <;> linarith
    push Not at w
    constructor <;> intro <;> by_contra h <;> have := w (by linarith) <;> linarith
  have ep : ckrPartition d r = ckrPartition d s := by
    funext order i
    have h : (fun j => decide (d i j ≤ r)) = (fun j => decide (d i j ≤ s)) := by
      funext j
      simp [eq i j]
    unfold ckrPartition
    rw [h]
  unfold conditionalCost
  rw [ep]

/-- The exact rational catalog expectation is bounded by the primitive
evaluated at the endpoint, provided the fixed-radius inequality holds. -/
lemma integrate_cost (g : Instance n) (d : Distance n)
    (H : ∀ r : ℚ, 0 ≤ r → 2 * conditionalCost g d r ≤ totalRate g d r) :
    expectedCost g d ≤ totalPrimitive g d (1/2) - totalPrimitive g d 0 := by
  apply walk_all (breakpoints d) (conditionalCost g d) (totalPrimitive g d) (breaks_sorted d)
  · intro u hu
    rcases (breaks_mem d u).mp hu with rfl|rfl|⟨_,h⟩
    · norm_num
    · norm_num
    exact h
  · exact (breaks_mem d 0).mpr (Or.inl rfl)
  · exact (breaks_mem d _).mpr (Or.inr (Or.inl rfl))
  intro a b ha ab hb empty
  apply (summed_primitive g d).lower a b _ ab
  intro t at' tb
  rw [constant_cell d g a b ((a+b)/2) t ha hb empty (by linarith) (by linarith) at' tb]
  exact H t (ha.trans at'.le)

end CKRBound

namespace CKRBound
open Reserve.W19.CKR Finset

/-- The insertion code in the statement enumerates the usual permutations. -/
lemma insertions_eq {α : Type} (a : α) (l : List α) :
    insertions a l = List.permutations'Aux a l := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [insertions, List.permutations'Aux, ih]

lemma perms_eq {α : Type} (l : List α) : permutations l = l.permutations' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : insertions a = List.permutations'Aux a := funext (insertions_eq a)
    rw [permutations, List.permutations', ih, h]

variable {n : ℕ}
def Ω (n : ℕ) : Finset (List (Vertex n)) := (orders n).toFinset

lemma orders_once (n : ℕ) : (orders n).Nodup := by
  rw [orders, perms_eq]
  exact (List.permutations_perm_permutations' _).nodup_iff.mp
    (List.nodup_permutations _ (List.nodup_finRange _))

lemma Ω_size (n : ℕ) : (Ω n).card = (orders n).length :=
  List.toFinset_card_of_nodup (orders_once n)

lemma Ω_mem (l : List (Vertex n)) : l ∈ Ω n ↔ l.Perm (List.finRange (n+1)) := by
  rw [Ω, List.mem_toFinset, orders, perms_eq, List.mem_permutations']

lemma Ω_pos (n : ℕ) : 0 < (Ω n).card :=
  card_pos.mpr ⟨List.finRange (n+1), (Ω_mem _).mpr (List.Perm.refl _)⟩

lemma full_order {l : List (Vertex n)} (hl : l ∈ Ω n) (x : Vertex n) : x ∈ l :=
  ((Ω_mem _).mp hl).mem_iff.mpr (List.mem_finRange x)

lemma perm_order {l : List (Vertex n)} (hl : l ∈ Ω n) (e : Equiv.Perm (Vertex n)) :
    l.map e ∈ Ω n := by
  refine (Ω_mem _).mpr ?_
  have h := ((Ω_mem _).mp hl).nodup_iff.mpr (List.nodup_finRange _)
  apply (List.perm_ext_iff_of_nodup (h.map e.injective) (List.nodup_finRange _)).mpr
  intro x
  exact iff_of_true (List.mem_map.mpr ⟨e.symm x,full_order hl _, e.apply_symm_apply x⟩)
    (List.mem_finRange _)

/-- First entry belonging to a nonempty set in a full order. -/
def pick (S : Finset (Vertex n)) (l : List (Vertex n)) :=
  (l.find? (fun x => decide (x ∈ S))).getD 0

lemma pick_some {l : List (Vertex n)} (hl : l ∈ Ω n) {S : Finset (Vertex n)}
    (hs : S.Nonempty) :
    l.find? (fun x => decide (x ∈ S)) = some (pick S l) := by
  unfold pick
  cases eq : l.find? (fun x => decide (x ∈ S)) with
  | none =>
    obtain ⟨x,hx⟩ := hs
    exact False.elim ((List.find?_eq_none.mp eq) x (full_order hl x) (decide_eq_true hx))
  | some x => rfl

lemma pick_mem {l : List (Vertex n)} (hl : l ∈ Ω n) {S : Finset (Vertex n)}
    (hs : S.Nonempty) : pick S l ∈ S :=
  by
    have h := List.find?_some (pick_some hl hs)
    exact of_decide_eq_true h

lemma pick_map {l : List (Vertex n)} (hl : l ∈ Ω n) {S : Finset (Vertex n)} (hs : S.Nonempty)
    (e : Equiv.Perm (Vertex n)) (he : ∀ x, e x ∈ S ↔ x ∈ S) :
    pick S (l.map e) = e (pick S l) := by
  have det : (fun x => decide (x ∈ S)) ∘ e = fun x => decide (x ∈ S) := by
    funext x; simp only [Function.comp_apply,he]
  unfold pick
  rw [List.find?_map,det,pick_some hl hs]
  rfl

lemma pick_count {S : Finset (Vertex n)} (x y : Vertex n) (hx : x ∈ S) (hy : y ∈ S) :
    ((Ω n).filter (fun l => pick S l = x)).card ≤
      ((Ω n).filter (fun l => pick S l = y)).card := by
  let e := Equiv.swap x y
  have he : ∀ z, e z ∈ S ↔ z ∈ S := by
    intro z
    by_cases hz : z = x
    · subst z; simp [e,hx,hy]
    by_cases hz' : z = y
    · subst z; simp [e,hx,hy]
    rw [show e z = z from Equiv.swap_apply_of_ne_of_ne hz hz']
  apply card_le_card_of_injOn (List.map e)
  · intro l h
    obtain ⟨h,eq⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨perm_order h e,?_⟩
    rw [pick_map h ⟨x,hx⟩ e he,eq]
    exact Equiv.swap_apply_left _ _
  exact (List.map_injective_iff.mpr e.injective).injOn

lemma uniform_pick (S T : Finset (Vertex n)) (hs : S.Nonempty) (ht : T ⊆ S) :
    (((Ω n).filter (fun l => pick S l ∈ T)).card : ℚ) / ((Ω n).card : ℚ)
      = (T.card : ℚ) / S.card := by
  obtain ⟨z,hz⟩ := hs
  let p := ((Ω n).filter (fun l => pick S l = z)).card
  have mul (B : Finset (Vertex n)) (hb : B ⊆ S) :
      ((Ω n).filter (fun l => pick S l ∈ B)).card = B.card * p := by
    have e : B.card * p = ∑ _x ∈ B, p := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [← sum_card_fiberwise_eq_card_filter (Ω n) B (pick S), e]
    refine sum_congr rfl ?_
    intro x hx
    exact le_antisymm (pick_count _ _ (hb hx) hz) (pick_count _ _ hz (hb hx))
  have all := mul S (Subset.refl _)
  rw [filter_true_of_mem (fun _ h => pick_mem h ⟨z,hz⟩)] at all
  have a : (0 : ℚ) < (Ω n).card := by exact_mod_cast Ω_pos n
  have b : (0 : ℚ) < S.card := by exact_mod_cast (card_pos.mpr ⟨z,hz⟩ : 0 < S.card)
  rw [div_eq_div_iff a.ne' b.ne',mul T ht,all]
  push_cast
  ring

end CKRBound

namespace CKRBound
open Reserve.W19.CKR Finset
variable {n : ℕ} {g : Instance n} {d : Distance n} {r : ℚ}
variable {l : List (Vertex n)}

lemma pick_sub (hl : l ∈ Ω n) {S T : Finset (Vertex n)}
    (st : S ⊆ T) (ht : T.Nonempty) (hmem : pick T l ∈ S) : pick S l = pick T l := by
  obtain ⟨_,a,b,eq,first⟩ := List.find?_eq_some_iff_append.mp (pick_some hl ht)
  have ok : l.find? (fun x => decide (x ∈ S)) = some (pick T l) := by
    apply List.find?_eq_some_iff_append.mpr
    refine ⟨decide_eq_true hmem,a,b,eq,?_⟩
    intro x hx
    have h := first x hx
    simp only [Bool.not_eq_true',decide_eq_false_iff_not] at h ⊢
    exact fun e => h (st e)
  unfold pick
  rw [ok]
  rfl

lemma pick_agree (hl : l ∈ Ω n) (A B : Finset (Vertex n))
    (ha : A.Nonempty) (hb : B.Nonempty) :
    pick A l = pick B l ↔ pick (A ∪ B) l ∈ A ∩ B := by
  have hab : (A ∪ B).Nonempty := ha.mono subset_union_left
  have left := pick_sub hl (show A ⊆ A ∪ B from subset_union_left) hab
  have right := pick_sub hl (show B ⊆ A ∪ B from subset_union_right) hab
  rw [mem_inter]
  constructor
  · intro h
    rcases mem_union.mp (pick_mem hl hab) with u | u
    · exact ⟨u, (h.symm.trans (left u)) ▸ pick_mem hl hb⟩
    exact ⟨(h.trans (right u)) ▸ pick_mem hl ha,u⟩
  exact fun h => (left h.1).trans (right h.2).symm

lemma center_pick (d : Distance n) (r : ℚ) (l : List (Vertex n)) (i : Vertex n) :
    ckrPartition d r l i = pick (ball d r i) l := by
  simp [ckrPartition,pick]

lemma center_mem (hd : LPFeasible g d) (hr : 0 ≤ r) (hl : l ∈ Ω n) (i : Vertex n) :
    d i (ckrPartition d r l i) ≤ r := by
  rw [center_pick]
  exact mem_ball.mp (pick_mem hl ⟨i,center hd hr i⟩)

/-- Feasibility holds for every sampled order, including on pseudometrics. -/
lemma hard_links (hd : LPFeasible g d) (hr : 0 ≤ r) (top : r < 1/2)
    (hl : l ∈ orders n) : FeasiblePartition g (ckrPartition d r l) := by
  have hΩ : l ∈ Ω n := List.mem_toFinset.mpr hl
  constructor
  · intro i j hij
    have hzero := hd.2.2.2.2.1 i j hij
    have rev := hd.2.1 j i
    have eq : ball d r i = ball d r j := by
      ext k
      rw [mem_ball,mem_ball]
      constructor <;> intro <;> linarith [hd.2.2.2.1 i k j,hd.2.2.2.1 j k i]
    rw [center_pick,center_pick,eq]
  intro i j hij eq
  have h1 := center_mem hd hr hΩ i
  have h2 := center_mem hd hr hΩ j
  have h3 := hd.2.2.2.1 i j (ckrPartition d r l i)
  rw [eq] at h1 h3
  rw [hd.2.1 (ckrPartition d r l j) j] at h3
  linarith [hd.2.2.2.2.2 i j hij]

def same (p : Partition n) (i j : Vertex n) : ℚ := if p i = p j then 1 else 0

def mistake (g : Instance n) (p : Partition n) (i j : Vertex n) : ℚ :=
  if sign g i j then 1 - same p i j else same p i j

lemma same_mean (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    (∑ l ∈ Ω n, same (ckrPartition d r l) i j) / ((Ω n).card : ℚ) = jac d r i j := by
  let A := ball d r i
  let B := ball d r j
  have ha : A.Nonempty := ⟨i,center hd hr i⟩
  have hb : B.Nonempty := ⟨j,center hd hr j⟩
  have e : (∑ l ∈ Ω n, same (ckrPartition d r l) i j) =
      ∑ l ∈ Ω n, if pick (A ∪ B) l ∈ A ∩ B then (1 : ℚ) else 0 := by
    refine sum_congr rfl ?_
    intro l hl
    unfold same
    rw [center_pick,center_pick]
    exact if_congr (pick_agree hl A B ha hb) rfl rfl
  rw [e,sum_boole]
  exact uniform_pick (A ∪ B) (A ∩ B) (ha.mono subset_union_left)
    (inter_subset_left.trans subset_union_left)

lemma mistake_mean (hd : LPFeasible g d) (hr : 0 ≤ r) (i j : Vertex n) :
    (∑ l ∈ Ω n, mistake g (ckrPartition d r l) i j) / ((Ω n).card : ℚ)
      = actual g d r i j := by
  have pos : (0 : ℚ) < (Ω n).card := by exact_mod_cast Ω_pos n
  by_cases h : sign g i j = true
  · simp only [mistake,actual,h,↓reduceIte,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
      sub_div,div_self pos.ne',same_mean hd hr i j]
  simpa only [mistake,actual,h,Bool.false_eq_true,↓reduceIte] using same_mean hd hr i j

end CKRBound

namespace CKRBound
open Reserve.W19.CKR Finset
variable {n : ℕ} {g : Instance n} {d : Distance n}

lemma flat_total {α β : Type} (l : List α) (L : α → List β) (f : β → ℚ) :
    ((l.flatMap L).map f).sum = (l.map (fun a => ((L a).map f).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,ih]

lemma filtered_total {α : Type} (l : List α) (p : α → Bool) (f : α → ℚ) :
    ((l.filter p).map f).sum = (l.map (fun a => if p a then f a else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a = true <;> simp [h,ih]

lemma filtered_length {α : Type} (l : List α) (p : α → Bool) :
    ((l.filter p).length : ℚ) = (l.map (fun a => if p a then (1 : ℚ) else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h,ih,add_comm]

lemma fin_total (f : Vertex n → ℚ) :
    ((List.finRange (n+1)).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange _),List.toFinset_finRange]

lemma pair_index (p : Vertex n × Vertex n) (hp : p ∈ pairs n) : p.1 < p.2 := by
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
  subst p
  have w := (List.mem_filter.mp hj).2
  exact of_decide_eq_true w

/-- Convert the catalog's unordered list to a symmetric ordered sum. -/
lemma twice_pairs (f : Vertex n → Vertex n → ℚ)
    (symm : ∀ i j, f i j = f j i) (zero : ∀ i, f i i = 0) :
    2 * ((pairs n).map (fun p => f p.1 p.2)).sum = ∑ i, ∑ j, f i j := by
  let w := fun i j : Vertex n => if i < j then f i j else (0 : ℚ)
  have eq : ((pairs n).map (fun p => f p.1 p.2)).sum = ∑ i, ∑ j, w i j := by
    unfold pairs
    rw [flat_total,fin_total]
    refine sum_congr rfl ?_
    intro i _
    rw [List.map_map,filtered_total,fin_total]
    simp [w]
  rw [eq,two_mul]
  have rev : (∑ i, ∑ j, w i j) = ∑ i, ∑ j, w j i := sum_comm
  conv_lhs =>
    rhs
    rw [rev]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  rcases lt_trichotomy i j with a|a|a
  · simp [w,a,not_lt_of_ge a.le]
  · subst j; simp [w,zero]
  simp [w,a,not_lt_of_ge a.le,symm j i]

lemma twice_part (hg : WellFormed g) (p : Partition n) :
    2 * (partitionCost g p : ℚ) = ∑ i, ∑ j, mistake g p i j := by
  have hs : ∀ i j, mistake g p i j = mistake g p j i := by
    intro i j
    simp only [mistake,same,sign_symm hg i j,eq_comm]
  have hz : ∀ i, mistake g p i i = 0 := by simp [mistake,sign,same]
  rw [← twice_pairs (mistake g p) hs hz,partitionCost,filtered_length]
  congr 2
  apply List.map_inj_left.mpr
  rintro ⟨i,j⟩ hij
  have ne : i ≠ j := (pair_index _ hij).ne
  cases h : g.positive i j <;> by_cases e : p i = p j <;> simp [mistake,sign,ne,h,same,e]

lemma twice_lp (hg : WellFormed g) (hd : LPFeasible g d) :
    2 * lpCost g d = ∑ i, ∑ j, price (sign g i j) (d i j) := by
  let f := fun i j => price (sign g i j) (d i j)
  have symm : ∀ i j, f i j = f j i := by
    intro i j
    unfold f
    rw [sign_symm hg i j,hd.2.1 i j]
  have zero : ∀ i, f i i = 0 := by simp [f,price,sign,hd.1]
  rw [← twice_pairs f symm zero,lpCost,← List.sum_eq_foldl]
  congr 2
  apply List.map_inj_left.mpr
  rintro ⟨i,j⟩ hij
  have ne : i ≠ j := (pair_index _ hij).ne
  simp [f,price,sign,ne]

end CKRBound

namespace CKRBound
open Reserve.W19.CKR Finset
variable {n : ℕ} {g : Instance n} {d : Distance n} {r : ℚ}

lemma mean_cost (hg : WellFormed g) (hd : LPFeasible g d) (hr : 0 ≤ r) :
    2 * conditionalCost g d r = ∑ i, ∑ j, actual g d r i j := by
  let evalCost := fun l => (partitionCost g (ckrPartition d r l) : ℚ)
  have sumEq : ((orders n).map evalCost).sum = ∑ l ∈ Ω n, evalCost l :=
    (List.sum_toFinset evalCost (orders_once n)).symm
  change 2 * (((orders n).map evalCost).foldl (· + ·) 0 / ((orders n).length : ℚ)) = _
  rw [← List.sum_eq_foldl,sumEq,← Ω_size,← mul_div_assoc,mul_sum]
  dsimp only [evalCost]
  simp_rw [twice_part hg]
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro j _
  exact (div_eq_mul_inv _ _).symm.trans (mistake_mean hd hr i j)

lemma endpoint_zero (hd : LPFeasible g d) : totalPrimitive g d 0 = 0 := by
  unfold totalPrimitive
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  exact primitive_zero _ _ (hd.2.2.1 i j).1

lemma endpoint_bound (hg : WellFormed g) (hd : LPFeasible g d) :
    totalPrimitive g d (1/2) ≤ factor * lpCost g d := by
  apply (mul_le_mul_iff_right₀ (show (0:ℚ) < 2 by norm_num)).mp
  rw [mul_left_comm (2:ℚ) factor,twice_lp hg hd,totalPrimitive,mul_sum,mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  rw [mul_sum,mul_sum]
  exact sum_le_sum (fun j _ => clipped _ _ (hd.2.2.1 i j).1 (hd.2.2.1 i j).2)

/-- The estimate is uniform over every feasible LP metric. -/
theorem bound_by_lp (hg : WellFormed g) (hd : LPFeasible g d) :
    expectedCost g d ≤ factor * lpCost g d := by
  have a := integrate_cost g d (fun r hr =>
    (mean_cost hg hd hr).le.trans (pointwise_sum hg hd hr))
  rw [endpoint_zero hd, sub_zero] at a
  exact a.trans (endpoint_bound hg hd)

/-- The ordinary zero-one distance of a partition. -/
def separation (p : Partition n) : Distance n :=
  fun i j => if p i = p j then 0 else 1

lemma separation_feasible {p : Partition n} (hp : FeasiblePartition g p) :
    LPFeasible g (separation p) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i; simp [separation]
  · intro i j; simp only [separation,eq_comm]
  · intro i j; unfold separation; split <;> norm_num
  · intro i j k
    unfold separation
    by_cases h : p i = p k
    · rw [h]; simp
    by_cases a : p k = p j
    · rw [← a]; simp
    rw [ite_eq_right h,ite_eq_right a]
    split <;> norm_num
  · exact fun i j hij => ite_eq_left (hp.1 i j hij)
  exact fun i j hij => ite_eq_right (hp.2 i j hij)

lemma separation_value (hg : WellFormed g) {p : Partition n} (hp : FeasiblePartition g p) :
    lpCost g (separation p) = (partitionCost g p : ℚ) := by
  apply mul_left_cancel₀ (show (2:ℚ) ≠ 0 by norm_num)
  rw [twice_lp hg (separation_feasible hp), twice_part hg]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  cases h : sign g i j <;> by_cases e : p i = p j <;> simp [price,separation,mistake,h,same,e]

theorem against_integral (hg : WellFormed g) (hd : LPOptimal g d) :
    AgainstOPT factor g d := by
  intro p hp
  have h := hd.2 (separation p) (separation_feasible hp)
  rw [separation_value hg hp] at h
  exact (bound_by_lp hg hd.1).trans (mul_le_mul_of_nonneg_left h factor_range.1.le)

end CKRBound

/-- CKR-Pivot is a strict improvement over factor three for constrained
correlation clustering, with no restriction on ties in the LP optimum. -/
theorem BR.solution : Reserve.W19.CKR.RationalCKRConjecture := by
  exact ⟨CKRBound.factor, CKRBound.factor_range.1, CKRBound.factor_range.2,
    fun _ _ hg _ _ hd => CKRBound.against_integral hg hd⟩
