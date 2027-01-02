import Boundless.Problems.Curated.PureDpContinualHistogramError
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Normed


namespace CH17
open scoped BigOperators
noncomputable section
open Classical

def width (h : Nat) : Nat := 4^h
lemma width_pos (h : Nat) : 0 < width h := by simp [width]
lemma width_succ (h : Nat) : width (h+1) = 4 * width h := by simp [width, pow_succ, Nat.mul_comm]
lemma nonempty (h : Nat) : (Finset.univ : Finset (Fin (width h))).Nonempty :=
  ⟨⟨0, width_pos h⟩, Finset.mem_univ _⟩

def lo (z : Nat → ℝ) (a h : Nat) : ℝ :=
  Finset.univ.inf' (nonempty h) (fun j : Fin (width h) => z (a+j.val))
def hi (z : Nat → ℝ) (a h : Nat) : ℝ :=
  Finset.univ.sup' (nonempty h) (fun j : Fin (width h) => z (a+j.val))
def mid (z : Nat → ℝ) (a h : Nat) : ℝ := (lo z a h + hi z a h)/2
def span (z : Nat → ℝ) (a h : Nat) : ℝ := hi z a h - lo z a h

lemma lo_le (z : Nat → ℝ) (a h j : Nat) (haj : a ≤ j) (hj : j < a+width h) :
    lo z a h ≤ z j := by
  let i : Fin (width h) := ⟨j-a, by omega⟩
  have hx : a+i.val = j := by dsimp [i]; omega
  have := Finset.inf'_le (s := (Finset.univ : Finset (Fin (width h))))
    (fun i => z (a+i.val)) (Finset.mem_univ i)
  change lo z a h ≤ z (a+i.val) at this
  rwa [hx] at this

lemma le_hi (z : Nat → ℝ) (a h j : Nat) (haj : a ≤ j) (hj : j < a+width h) :
    z j ≤ hi z a h := by
  let i : Fin (width h) := ⟨j-a, by omega⟩
  have hx : a+i.val = j := by dsimp [i]; omega
  have := Finset.le_sup' (s := (Finset.univ : Finset (Fin (width h))))
    (fun i => z (a+i.val)) (Finset.mem_univ i)
  change z (a+i.val) ≤ hi z a h at this
  rwa [hx] at this

lemma le_lo (z : Nat → ℝ) (a h : Nat) (r : ℝ)
    (H : ∀ j, a ≤ j → j < a+width h → r ≤ z j) : r ≤ lo z a h := by
  unfold lo
  apply Finset.le_inf'
  intro i _
  exact H _ (by omega) (by have := i.isLt; omega)
lemma hi_le (z : Nat → ℝ) (a h : Nat) (r : ℝ)
    (H : ∀ j, a ≤ j → j < a+width h → z j ≤ r) : hi z a h ≤ r := by
  unfold hi
  apply Finset.sup'_le
  intro i _
  exact H _ (by omega) (by have := i.isLt; omega)

lemma span_nonneg (z : Nat → ℝ) (a h : Nat) : 0 ≤ span z a h := by
  have p := width_pos h
  have x := lo_le z a h a (by omega) (by omega)
  have y := le_hi z a h a (by omega) (by omega)
  unfold span
  linarith

lemma span_le (z : Nat → ℝ) (a h : Nat) (R : ℝ)
    (H : ∀ j, a ≤ j → j < a+width h → |z j| ≤ R) : span z a h ≤ 2*R := by
  have l := le_lo z a h (-R) (fun j hj hk => (abs_le.mp (H j hj hk)).1)
  have u := hi_le z a h R (fun j hj hk => (abs_le.mp (H j hj hk)).2)
  unfold span; linarith

lemma lo_add (z y : Nat → ℝ) (a h : Nat) (s : ℝ)
    (H : ∀ j, a ≤ j → j < a+width h → y j = z j+s) :
    lo y a h = lo z a h+s := by
  apply le_antisymm
  · have hh := le_lo z a h (lo y a h-s) (fun j hj hk => by
      have p := lo_le y a h j hj hk
      rw [H j hj hk] at p
      linarith)
    linarith
  · apply le_lo
    intro j hj hk
    rw [H j hj hk]
    exact add_le_add_left (lo_le z a h j hj hk) _
lemma hi_add (z y : Nat → ℝ) (a h : Nat) (s : ℝ)
    (H : ∀ j, a ≤ j → j < a+width h → y j = z j+s) :
    hi y a h = hi z a h+s := by
  apply le_antisymm
  · apply hi_le
    intro j hj hk
    rw [H j hj hk]
    exact add_le_add_left (le_hi z a h j hj hk) _
  · have hh := hi_le z a h (hi y a h-s) (fun j hj hk => by
      have p := le_hi y a h j hj hk
      rw [H j hj hk] at p
      linarith)
    linarith
lemma mid_add (z y : Nat → ℝ) (a h : Nat) (s : ℝ)
    (H : ∀ j, a ≤ j → j < a+width h → y j = z j+s) :
    mid y a h = mid z a h+s := by
  unfold mid
  rw [lo_add z y a h s H, hi_add z y a h s H]
  ring

lemma child_lo (z : Nat → ℝ) (a h i : Nat) (hi4 : i < 4) :
    lo z a (h+1) ≤ lo z (a+i*width h) h := by
  apply le_lo
  intro j hj hk
  apply lo_le
  · omega
  · rw [width_succ]
    interval_cases i <;> omega
lemma child_hi (z : Nat → ℝ) (a h i : Nat) (hi4 : i < 4) :
    hi z (a+i*width h) h ≤ hi z a (h+1) := by
  apply hi_le
  intro j hj hk
  apply le_hi
  · omega
  · rw [width_succ]
    interval_cases i <;> omega
lemma mid_pair (z : Nat → ℝ) (a h i j : Nat) (hi4 : i < 4) (hj4 : j < 4) :
    |mid z (a+i*width h) h - mid z (a+j*width h) h| ≤
      span z a (h+1) - (span z (a+i*width h) h+span z (a+j*width h) h)/2 := by
  have l1 := child_lo z a h i hi4
  have l2 := child_lo z a h j hj4
  have u1 := child_hi z a h i hi4
  have u2 := child_hi z a h j hj4
  apply abs_le.mpr
  unfold mid span
  constructor <;> linarith

structure Probe where
  target : Nat
  left : Nat
  right : Nat
  depth : Nat
  deriving DecidableEq

def Probe.Valid (p : Probe) (a h : Nat) : Prop :=
  a ≤ p.left ∧ p.left + width p.depth ≤ p.target ∧
  p.target < p.right ∧ p.right + width p.depth ≤ a + width h

def rootTests (a h : Nat) : List Probe :=
  ((List.range (width h)).map fun j => ⟨a+width h+j,a,a+2*width h,h⟩) ++
  ((List.range (width h)).map fun j => ⟨a+2*width h+j,a+width h,a+3*width h,h⟩)

def tests (a : Nat) : Nat → List Probe
  | 0 => []
  | h+1 => rootTests a h ++
    (tests a h ++ tests (a+width h) h ++ tests (a+2*width h) h ++ tests (a+3*width h) h)

theorem tests_length (a h : Nat) : 2 * (tests a h).length = h*width h := by
  induction h generalizing a with
  | zero => simp [tests, width]
  | succ h ih =>
    have h0 := ih a
    have h1 := ih (a+width h)
    have h2 := ih (a+2*width h)
    have h3 := ih (a+3*width h)
    simp only [tests, rootTests, List.length_append, List.length_map, List.length_range]
    rw [width_succ]
    rw [Nat.add_mul, Nat.mul_left_comm h]
    omega

theorem tests_valid (a h : Nat) (p : Probe) (hp : p ∈ tests a h) : p.Valid a h := by
  induction h generalizing a with
  | zero => simp [tests] at hp
  | succ h ih =>
    simp only [tests, rootTests, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ((⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) | (((hx | hx) | hx) | hx))
    · simp only [Probe.Valid, width_succ]; omega
    · simp only [Probe.Valid, width_succ]; omega
    · have hq := ih a hx; unfold Probe.Valid at *; rw [width_succ]; omega
    · have hq := ih (a+width h) hx; unfold Probe.Valid at *; rw [width_succ]; omega
    · have hq := ih (a+2*width h) hx; unfold Probe.Valid at *; rw [width_succ]; omega
    · have hq := ih (a+3*width h) hx; unfold Probe.Valid at *; rw [width_succ]; omega

def diff (z : Nat → ℝ) (p : Probe) : ℝ :=
  mid z p.right p.depth - mid z p.left p.depth

def bad (z : Nat → ℝ) (p : Probe) : ℝ := if (1:ℝ)/2 ≤ |diff z p| then 1 else 0
lemma bad_le (z : Nat → ℝ) (p : Probe) : bad z p ≤ 2*|diff z p| := by
  unfold bad; split <;> linarith [abs_nonneg (diff z p)]

lemma root_sum (z : Nat → ℝ) (a h : Nat) :
    ((rootTests a h).map (bad z)).sum ≤
      (width h : ℝ)*(4*span z a (h+1) -
      (span z a h+span z (a+width h) h+span z (a+2*width h) h+span z (a+3*width h) h)) := by
  have P := mid_pair z a h 0 2 (by decide) (by decide)
  have Q := mid_pair z a h 1 3 (by decide) (by decide)
  simp only [zero_mul, add_zero, one_mul] at P Q
  rw [abs_sub_comm] at P Q
  have A : (if (1:ℝ)/2 ≤ |mid z (a+2*width h) h - mid z a h| then 1 else 0)
      ≤ 2*|mid z (a+2*width h) h - mid z a h| := by split <;> linarith [abs_nonneg (mid z (a+2*width h) h-mid z a h)]
  have B : (if (1:ℝ)/2 ≤ |mid z (a+3*width h) h - mid z (a+width h) h| then 1 else 0)
      ≤ 2*|mid z (a+3*width h) h - mid z (a+width h) h| := by split <;> linarith [abs_nonneg (mid z (a+3*width h) h-mid z (a+width h) h)]
  have HH : (if (1:ℝ)/2 ≤ |mid z (a+2*width h) h - mid z a h| then 1 else 0) +
      (if (1:ℝ)/2 ≤ |mid z (a+3*width h) h - mid z (a+width h) h| then 1 else 0)
      ≤ 4*span z a (h+1) -
      (span z a h+span z (a+width h) h+span z (a+2*width h) h+span z (a+3*width h) h) := by linarith
  unfold rootTests
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, bad, diff]
  change ((List.range (width h)).map (fun _ => if (1:ℝ)/2 ≤ |mid z (a+2*width h) h-mid z a h| then 1 else 0)).sum +
    ((List.range (width h)).map (fun _ => if (1:ℝ)/2 ≤ |mid z (a+3*width h) h-mid z (a+width h) h| then 1 else 0)).sum ≤ _
  simp only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left HH (by positivity)

theorem test_bad_sum (z : Nat → ℝ) (a h : Nat) :
    ((tests a h).map (bad z)).sum ≤ (width h : ℝ)*span z a h := by
  induction h generalizing a with
  | zero => simp only [tests, List.map_nil, List.sum_nil]; exact mul_nonneg (by positivity) (span_nonneg _ _ _)
  | succ h ih =>
    have R := root_sum z a h
    have h0 := ih a
    have h1 := ih (a+width h)
    have h2 := ih (a+2*width h)
    have h3 := ih (a+3*width h)
    simp only [tests, List.map_append, List.sum_append]
    rw [width_succ, Nat.cast_mul]
    push_cast
    linarith

theorem test_bad_average (z : Nat → ℝ) (h : Nat) (R : ℝ)
    (hz : ∀ j < width h, |z j| ≤ R) :
    ((tests 0 h).map (bad z)).sum ≤ (width h : ℝ)*(2*R) := by
  apply (test_bad_sum z 0 h).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply span_le
  intro j _ hj
  exact hz j (by simpa using hj)

end
end CH17


namespace CH17
open scoped BigOperators
open Boundless.Problems.Curated.PureDpContinualHistogramError
open Classical
noncomputable section

abbrev Bits (h d : Nat) := Fin (width h) → Fin d → Bool
abbrev Mask (d : Nat) := Fin d → Bool

def expand {h d : Nat} (k : Nat) (x : Bits h d) : Stream (width h*k) d :=
  fun t b => x (finProdFinEquiv.symm t).1 b
def endTime {h : Nat} {k : Nat} (hk : 0 < k) (j : Fin (width h)) : Fin (width h*k) :=
  finProdFinEquiv (j, ⟨k-1, by omega⟩)

def bit (x : Bool) : ℝ := if x then 1 else 0
def flipAt {h d : Nat} (x : Bits h d) (p : Probe) (A : Mask d) : Bits h d :=
  fun j b => if j.val = p.target then x j b ^^ A b else x j b

theorem flip_twice {h d : Nat} (x : Bits h d) (p : Probe) (A : Mask d) :
    flipAt (flipAt x p A) p A = x := by
  funext j b
  unfold flipAt
  by_cases hj : j.val = p.target
  · simp [hj, Bool.xor_assoc]
  · simp [hj]

def flipEquiv (h d : Nat) (p : Probe) (A : Mask d) : Bits h d ≃ Bits h d :=
  ⟨fun x => flipAt x p A, fun x => flipAt x p A, fun x => flip_twice x p A, fun x => flip_twice x p A⟩

lemma time_le_iff {h k : Nat} (hk : 0 < k) (i j : Fin (width h)) (r : Fin k) :
    (finProdFinEquiv (i,r)).val ≤ (endTime hk j).val ↔ i.val ≤ j.val := by
  change r.val + k*i.val ≤ (k-1)+k*j.val ↔ i.val ≤ j.val
  constructor
  · intro H
    by_contra hc
    have h0 : j.val+1 ≤ i.val := by omega
    have hk0 := Nat.mul_le_mul_left k h0
    rw [Nat.mul_add, Nat.mul_one] at hk0
    have := r.isLt
    omega
  · intro H
    have hk0 := Nat.mul_le_mul_left k H
    have := r.isLt
    omega

theorem true_expand {h d k : Nat} (hk : 0 < k) (x : Bits h d)
    (j : Fin (width h)) (b : Fin d) :
    trueHist (expand k x) (endTime hk j) b =
      (k:ℝ) * ∑ i : Fin (width h), if i.val ≤ j.val then bit (x i b) else 0 := by
  unfold trueHist
  rw [← Finset.sum_boole]
  have H : (∑ t : Fin (width h*k), if t.val ≤ (endTime hk j).val ∧ expand k x t b = true then (1:ℝ) else 0) =
      ∑ ir : Fin (width h) × Fin k, if ir.1.val ≤ j.val then bit (x ir.1 b) else 0 := by
    symm
    apply Fintype.sum_equiv finProdFinEquiv
    intro ir
    by_cases hj : ir.1.val ≤ j.val
    · have HJ := (time_le_iff hk ir.1 j ir.2).mpr hj
      change ir.2.val + k*ir.1.val ≤ (endTime hk j).val at HJ
      cases hx : x ir.1 b <;> simp [hj, HJ, expand, bit, hx]
    · have HJ := mt (time_le_iff hk ir.1 j ir.2).mp hj
      change ¬ (ir.2.val + k*ir.1.val ≤ (endTime hk j).val) at HJ
      simp [hj, HJ, expand, bit]
  rw [H, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]

lemma test_target_lt {h : Nat} {p : Probe} (hp : p.Valid 0 h) : p.target < width h := by
  have := width_pos p.depth
  unfold Probe.Valid at hp
  omega

def targetFin {h : Nat} {p : Probe} (hp : p.Valid 0 h) : Fin (width h) := ⟨p.target, test_target_lt hp⟩

lemma prefix_shift {h d : Nat} (x : Bits h d) (p : Probe) (hp : p.Valid 0 h)
    (A : Mask d) (j : Fin (width h)) (b : Fin d) :
    (∑ i : Fin (width h), if i.val ≤ j.val then bit (x i b) else 0) -
    (∑ i : Fin (width h), if i.val ≤ j.val then bit (flipAt x p A i b) else 0) =
      if p.target ≤ j.val then bit (x (targetFin hp) b) - bit (x (targetFin hp) b ^^ A b) else 0 := by
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (targetFin hp)]
  · by_cases H : p.target ≤ j.val <;> simp [flipAt, targetFin, H]
  · intro i _ hi
    have hn : i.val ≠ p.target := by intro H; apply hi; exact Fin.ext H
    simp [flipAt, hn]
  · simp

def err {h d k : Nat} (hk : 0 < k) (x : Bits h d)
    (w : Hist (width h*k) d) (j : Nat) (b : Fin d) : ℝ :=
  if hj : j < width h then
    (w (endTime hk ⟨j,hj⟩) b-trueHist (expand k x) (endTime hk ⟨j,hj⟩) b) / k
  else 0

def shift {h d : Nat} (x : Bits h d) {p : Probe} (hp : p.Valid 0 h) (A : Mask d)
    (b : Fin d) : ℝ := bit (x (targetFin hp) b) - bit (x (targetFin hp) b ^^ A b)

lemma err_shift {h d k : Nat} (hk : 0 < k) (x : Bits h d) (p : Probe) (hp : p.Valid 0 h)
    (A : Mask d) (w : Hist (width h*k) d) (j : Nat) (hj : j < width h) (b : Fin d) :
    err hk (flipAt x p A) w j b = err hk x w j b + if p.target ≤ j then shift x hp A b else 0 := by
  unfold err
  simp only [dif_pos hj]
  rw [true_expand hk, true_expand hk]
  have H := prefix_shift x p hp A ⟨j,hj⟩ b
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  calc
    _ = (w (endTime hk ⟨j,hj⟩) b - (k:ℝ)*(∑ i : Fin (width h), if i.val ≤ j then bit (x i b) else 0))/k +
      ((∑ i : Fin (width h), if i.val ≤ j then bit (x i b) else 0) -
      (∑ i : Fin (width h), if i.val ≤ j then bit (flipAt x p A i b) else 0)) := by
        field_simp; ring
    _ = _ := by
      change _ + ((∑ i : Fin (width h), if i.val ≤ (⟨j,hj⟩ : Fin (width h)).val then bit (x i b) else 0) -
      (∑ i : Fin (width h), if i.val ≤ (⟨j,hj⟩ : Fin (width h)).val then bit (flipAt x p A i b) else 0)) = _
      rw [H]
      rfl

lemma diff_shift {h d k : Nat} (hk : 0 < k) (x : Bits h d) (p : Probe) (hp : p.Valid 0 h)
    (A : Mask d) (w : Hist (width h*k) d) (b : Fin d) :
    diff (fun j => err hk (flipAt x p A) w j b) p =
    diff (fun j => err hk x w j b) p + shift x hp A b := by
  have H := hp
  unfold Probe.Valid at H
  have left : ∀ j, p.left ≤ j → j < p.left+width p.depth →
      err hk (flipAt x p A) w j b = err hk x w j b+0 := by
    intro j hj hj'
    have hw := width_pos p.depth
    rw [err_shift hk x p hp A w j (by omega) b, if_neg (by omega)]
  have right : ∀ j, p.right ≤ j → j < p.right+width p.depth →
      err hk (flipAt x p A) w j b = err hk x w j b+shift x hp A b := by
    intro j hj hj'
    rw [err_shift hk x p hp A w j (by omega) b, if_pos (by omega)]
  unfold diff
  rw [mid_add _ _ _ _ _ right, mid_add _ _ _ _ _ left]
  ring

def predict {h d k : Nat} (hk : 0 < k) (x : Bits h d) (p : Probe)
    (w : Hist (width h*k) d) : Mask d :=
  fun b => decide ((1:ℝ)/2 ≤ |diff (fun j => err hk x w j b) p|)

lemma shift_correct (u v : Bool) (z : ℝ) (hz : |z| < 1/2) :
    decide ((1:ℝ)/2 ≤ |z + (bit u-bit (u ^^ v))|) = v := by
  have h0 := abs_lt.mp hz
  cases u <;> cases v <;> simp [bit, Bool.xor]
  · simpa only [one_div] using hz
  · apply le_abs.mpr; right; norm_num at *; linarith
  · simpa only [one_div] using hz
  · apply le_abs.mpr; left; norm_num at *; linarith

theorem bit_error_le {h d k : Nat} (hk : 0 < k) (x : Bits h d) (p : Probe) (hp : p.Valid 0 h)
    (A : Mask d) (w : Hist (width h*k) d) (b : Fin d) :
    (if predict hk (flipAt x p A) p w b ≠ A b then (1:ℝ) else 0) ≤
      bad (fun j => err hk x w j b) p := by
  by_cases hh : (1:ℝ)/2 ≤ |diff (fun j => err hk x w j b) p|
  · simp only [bad, hh, if_true]; split <;> norm_num
  · have heq : predict hk (flipAt x p A) p w b = A b := by
      unfold predict
      rw [diff_shift hk x p hp]
      exact shift_correct _ _ _ (lt_of_not_ge hh)
    unfold bad
    rw [if_neg hh]
    simp [heq]

end
end CH17


namespace CH17
open scoped BigOperators
open Boundless.Problems.Curated.PureDpContinualHistogramError
open Classical
noncomputable section

abbrev ProbeIndex (h : Nat) := Fin (tests 0 h).length
def probe {h : Nat} (i : ProbeIndex h) : Probe := (tests 0 h).get i
lemma probe_valid {h : Nat} (i : ProbeIndex h) : (probe i).Valid 0 h :=
  tests_valid _ _ _ (List.get_mem _ _)
lemma probe_count (h : Nat) : (2:ℝ)*(Fintype.card (ProbeIndex h):ℝ) = (h:ℝ)*(width h:ℝ) := by
  have H := tests_length 0 h
  simp only [Fintype.card_fin]
  exact_mod_cast H
lemma probe_count_pos {h : Nat} (hh : 0<h) : 0 < (Fintype.card (ProbeIndex h):ℝ) := by
  have ht := probe_count h
  have hp : 0 < (h:ℝ)*(width h:ℝ) := by have := width_pos h; positivity
  linarith

def distNat {d : Nat} (u A : Mask d) : Nat := ((Finset.univ : Finset (Fin d)).filter fun b => u b ≠ A b).card
lemma dist_cast {d : Nat} (u A : Mask d) :
    (distNat u A : ℝ) = ∑ b : Fin d, if u b ≠ A b then (1:ℝ) else 0 := by
  unfold distNat
  symm
  exact Finset.sum_boole _ _

def good {h d k : Nat} (x : Bits h d) : Set (Hist (width h*k) d) :=
  {w | ∀ t b, |w t b-trueHist (expand k x) t b| ≤ (k:ℝ)*h/128}

def success {h d k : Nat} (hk : 0 < k) (x : Bits h d) (p : Probe) (A : Mask d) : Set (Hist (width h*k) d) :=
  {w | 4*distNat (predict hk x p w) A ≤ d}

lemma err_bound {h d k : Nat} (hk : 0 < k) (x : Bits h d) (w : Hist (width h*k) d)
    (hw : w ∈ good x) (j : Nat) (hj : j < width h) (b : Fin d) :
    |err hk x w j b| ≤ (h:ℝ)/128 := by
  have H := hw (endTime hk ⟨j,hj⟩) b
  unfold err
  simp only [dif_pos hj, abs_div, abs_of_nonneg (show 0 ≤ (k:ℝ) by positivity)]
  apply (div_le_iff₀ (show 0 < (k:ℝ) by exact_mod_cast hk)).mpr
  have heq : (h:ℝ)/128*k = (k:ℝ)*h/128 := by ring
  rw [heq]
  exact H

lemma test_sum_fin (z : Nat → ℝ) (h : Nat) :
    (∑ i : ProbeIndex h, bad z (probe i)) = ((tests 0 h).map (bad z)).sum := by
  unfold probe
  rw [← List.sum_ofFn]
  change (List.ofFn ((bad z) ∘ (tests 0 h).get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem total_distance {h d k : Nat} (hk : 0 < k) (x : Bits h d) (w : Hist (width h*k) d)
    (hw : w ∈ good x) (A : Mask d) :
    ∑ i : ProbeIndex h, (distNat (predict hk (flipAt x (probe i) A) (probe i) w) A : ℝ) ≤
      (d:ℝ) * (Fintype.card (ProbeIndex h):ℝ) / 32 := by
  have HB (b : Fin d) : ∑ i : ProbeIndex h, bad (fun j => err hk x w j b) (probe i) ≤
      (Fintype.card (ProbeIndex h):ℝ) / 32 := by
    rw [test_sum_fin]
    have H := test_bad_average (fun j => err hk x w j b) h ((h:ℝ)/128)
      (fun j hj => err_bound hk x w hw j hj b)
    have HN := probe_count h
    calc
      _ ≤ (width h:ℝ)*(2*((h:ℝ)/128)) := H
      _ = (Fintype.card (ProbeIndex h):ℝ)/32 := by linarith only [HN]
  simp_rw [dist_cast]
  calc
    _ ≤ ∑ i : ProbeIndex h, ∑ b : Fin d, bad (fun j => err hk x w j b) (probe i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ =>
        bit_error_le hk x (probe i) (probe_valid i) A w b
    _ = ∑ b : Fin d, ∑ i : ProbeIndex h, bad (fun j => err hk x w j b) (probe i) := Finset.sum_comm
    _ ≤ ∑ _b : Fin d, (Fintype.card (ProbeIndex h):ℝ)/32 := Finset.sum_le_sum fun b _ => HB b
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem many_success {h d k : Nat} (hk : 0 < k) (hd : 0 < d) (x : Bits h d) (w : Hist (width h*k) d)
    (hw : w ∈ good x) (A : Mask d) :
    (Fintype.card (ProbeIndex h):ℝ)/2 ≤
      ∑ i : ProbeIndex h, if w ∈ success hk (flipAt x (probe i) A) (probe i) A then (1:ℝ) else 0 := by
  have D := total_distance hk x w hw A
  let ok := fun i : ProbeIndex h => if w ∈ success hk (flipAt x (probe i) A) (probe i) A then (1:ℝ) else 0
  have H (i : ProbeIndex h) :
      (d:ℝ)/4 * (1-ok i) ≤ (distNat (predict hk (flipAt x (probe i) A) (probe i) w) A : ℝ) := by
    unfold ok
    split
    · simp
    · rename_i hn
      have hD : d < 4 * distNat (predict hk (flipAt x (probe i) A) (probe i) w) A := by
        exact Nat.lt_of_not_ge hn
      have hr : (d:ℝ) < 4*(distNat (predict hk (flipAt x (probe i) A) (probe i) w) A : ℝ) := by exact_mod_cast hD
      simp
      linarith
  have HS := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => H i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at HS
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at HS
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hc : 0 ≤ (Fintype.card (ProbeIndex h):ℝ) := by positivity
  change (Fintype.card (ProbeIndex h):ℝ)/2 ≤ ∑ i, ok i
  by_contra! HN
  have hm := mul_lt_mul_of_pos_left HN (show 0 < (d:ℝ)/4 by positivity)
  nlinarith [mul_nonneg hd'.le hc]

def scoreMask {d : Nat} (u A : Mask d) : ℝ :=
  ∏ b : Fin d, if u b = A b then (2:ℝ) else 1
theorem mask_sum {d : Nat} (u : Mask d) :
    ∑ A : Mask d, scoreMask u A = (3:ℝ)^d := by
  unfold scoreMask
  rw [← Fintype.prod_sum (fun (b : Fin d) (a : Bool) => if u b = a then (2:ℝ) else 1)]
  have H (b : Fin d) : (∑ a : Bool, if u b = a then (2:ℝ) else 1) = 3 := by
    cases hu : u b <;> norm_num [hu]
  simp_rw [H]
  simp

lemma mask_score_pow {d : Nat} (u A : Mask d) :
    scoreMask u A = (2:ℝ)^(d-distNat u A) := by
  unfold scoreMask
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
  have H := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d))) (fun b => u b = A b)
  simp only [Finset.card_univ, Fintype.card_fin] at H
  unfold distNat
  congr 1
  change ((Finset.univ : Finset (Fin d)).filter (fun b => u b = A b)).card + ((Finset.univ : Finset (Fin d)).filter (fun b => u b ≠ A b)).card = d at H
  omega

theorem mask_ball (k : Nat) (u : Mask (64*k)) :
    (∑ A : Mask (64*k), if 4*distNat u A ≤ 64*k then (1:ℝ) else 0) ≤
      (3:ℝ)^(64*k)/(2:ℝ)^(48*k) := by
  apply (le_div_iff₀ (show 0 < (2:ℝ)^(48*k) by positivity)).mpr
  rw [Finset.sum_mul, ← mask_sum u]
  apply Finset.sum_le_sum
  intro A _
  split
  · rename_i hA
    rw [one_mul, mask_score_pow]
    apply pow_le_pow_right₀ (by norm_num)
    omega
  · rw [zero_mul]
    unfold scoreMask
    positivity

end
end CH17


namespace CH17
open scoped BigOperators ENNReal
open MeasureTheory
open Boundless.Problems.Curated.PureDpContinualHistogramError
open Classical
noncomputable section

def mix {T d : Nat} (u v : Stream T d) (S : Finset (Fin T)) : Stream T d :=
  fun t b => if t ∈ S then v t b else u t b

lemma mix_empty {T d : Nat} (u v : Stream T d) : mix u v ∅ = u := by
  funext t b; simp [mix]

lemma neighbor_mix_insert {T d : Nat} (u v : Stream T d) (S : Finset (Fin T)) (j : Fin T) :
    Neighboring (mix u v S) (mix u v (insert j S)) := by
  refine ⟨j, ?_⟩
  intro t ht
  funext b
  have H : t ∈ insert j S ↔ t ∈ S := by simp [ht]
  unfold mix
  by_cases h : t ∈ S
  · simp [h, H.mpr h]
  · simp [h, mt H.mp h]

theorem real_dp {T d : Nat} (M : Stream T d → Measure (Hist T d))
    (hn : ∀ u, IsProbabilityMeasure (M u)) (hDP : IsPureDP M 1)
    (u v : Stream T d) (h : Neighboring u v) (E : Set (Hist T d)) (hE : MeasurableSet E) :
    (M u).real E ≤ Real.exp 1 * (M v).real E := by
  letI := hn u
  letI := hn v
  have HH := hDP u v h E hE
  have Htop : ENNReal.ofReal (Real.exp 1) * M v E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have Hreal := (ENNReal.toReal_le_toReal (measure_ne_top (M u) E) Htop).mpr HH
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)] at Hreal
  exact Hreal

theorem group_mix {T d : Nat} (M : Stream T d → Measure (Hist T d))
    (hn : ∀ u, IsProbabilityMeasure (M u)) (hDP : IsPureDP M 1)
    (u v : Stream T d) (S : Finset (Fin T)) (E : Set (Hist T d)) (hE : MeasurableSet E) :
    (M u).real E ≤ Real.exp 1 ^ S.card * (M (mix u v S)).real E := by
  induction S using Finset.induction_on with
  | empty => simp [mix_empty]
  | @insert j S hj ih =>
    have h := real_dp M hn hDP (mix u v S) (mix u v (insert j S)) (neighbor_mix_insert u v S j) E hE
    rw [Finset.card_insert_of_notMem hj, pow_succ]
    calc
      _ ≤ Real.exp 1 ^ S.card * (M (mix u v S)).real E := ih
      _ ≤ Real.exp 1 ^ S.card * (Real.exp 1 * (M (mix u v (insert j S))).real E) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring

def rowEmb {h k : Nat} {p : Probe} (hp : p.Valid 0 h) : Fin k ↪ Fin (width h*k) :=
  ⟨fun r => finProdFinEquiv (targetFin hp,r), fun i j h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩

def rows {h k : Nat} {p : Probe} (hp : p.Valid 0 h) : Finset (Fin (width h*k)) :=
  Finset.univ.map (rowEmb hp)

lemma rows_card {h k : Nat} {p : Probe} (hp : p.Valid 0 h) : (rows (k:=k) hp).card = k := by simp [rows]

lemma mem_rows_iff {h k : Nat} {p : Probe} (hp : p.Valid 0 h) (t : Fin (width h*k)) :
    t ∈ rows hp ↔ (finProdFinEquiv.symm t).1.val = p.target := by
  unfold rows
  constructor
  · intro H
    obtain ⟨r, _, hr⟩ := Finset.mem_map.mp H
    have HH : finProdFinEquiv.symm t = (targetFin hp,r) := by
      rw [← hr]; change finProdFinEquiv.symm (finProdFinEquiv (targetFin hp,r)) = (targetFin hp,r); exact finProdFinEquiv.symm_apply_apply _
    rw [HH]; rfl
  · intro H
    let ir := finProdFinEquiv.symm t
    have hE : ir.1 = targetFin hp := Fin.ext H
    refine Finset.mem_map.mpr ⟨ir.2, Finset.mem_univ _, ?_⟩
    change finProdFinEquiv (targetFin hp,ir.2) = t
    rw [← hE]
    exact finProdFinEquiv.apply_symm_apply t

lemma mix_flip {h d k : Nat} (x : Bits h d) (p : Probe) (hp : p.Valid 0 h) (A : Mask d) :
    mix (expand k x) (expand k (flipAt x p A)) (rows hp) = expand k (flipAt x p A) := by
  funext t b
  unfold mix
  by_cases ht : t ∈ rows hp
  · simp [ht]
  · have H := mt (mem_rows_iff hp t).mpr ht
    change t.val / k ≠ p.target at H
    simp [ht, expand, flipAt, H]

theorem group_flip {h d k : Nat} (M : Stream (width h*k) d → Measure (Hist (width h*k) d))
    (hn : ∀ u, IsProbabilityMeasure (M u)) (hDP : IsPureDP M 1)
    (x : Bits h d) (p : Probe) (hp : p.Valid 0 h) (A : Mask d)
    (E : Set (Hist (width h*k) d)) (hE : MeasurableSet E) :
    (M (expand k x)).real E ≤ Real.exp 1 ^ k * (M (expand k (flipAt x p A))).real E := by
  have H := group_mix M hn hDP (expand k x) (expand k (flipAt x p A)) (rows hp) E hE
  rwa [rows_card, mix_flip x p hp A] at H

end
end CH17


namespace CH17
open scoped BigOperators ENNReal
open MeasureTheory
open Boundless.Problems.Curated.PureDpContinualHistogramError
open Classical
noncomputable section

lemma err_cont {h d k : Nat} (hk : 0 < k) (x : Bits h d) (j : Nat) (b : Fin d) :
    Continuous (fun w : Hist (width h*k) d => err hk x w j b) := by
  unfold err
  split
  · apply Continuous.div_const
    apply Continuous.sub
    · exact (continuous_apply b).comp (continuous_apply _)
    · exact continuous_const
  · exact continuous_const

lemma mid_cont {h d k : Nat} (hk : 0 < k) (x : Bits h d) (a depth : Nat) (b : Fin d) :
    Continuous (fun w : Hist (width h*k) d => mid (fun j => err hk x w j b) a depth) := by
  unfold mid lo hi
  apply Continuous.div_const
  apply Continuous.add
  · exact Continuous.finset_inf'_apply (nonempty depth) (fun i _ => err_cont hk x _ b)
  · exact Continuous.finset_sup'_apply (nonempty depth) (fun i _ => err_cont hk x _ b)

lemma diff_cont {h d k : Nat} (hk : 0 < k) (x : Bits h d) (p : Probe) (b : Fin d) :
    Continuous (fun w : Hist (width h*k) d => diff (fun j => err hk x w j b) p) := by
  unfold diff
  exact Continuous.sub (mid_cont hk x _ _ b) (mid_cont hk x _ _ b)

lemma predict_meas {h d k : Nat} (hk : 0 < k) (x : Bits h d) (p : Probe) :
    Measurable (predict hk (k:=k) x p) := by
  apply measurable_pi_lambda
  intro b
  have H : MeasurableSet {w : Hist (width h*k) d | (1:ℝ)/2 ≤ |diff (fun j => err hk x w j b) p|} :=
    measurableSet_le measurable_const (diff_cont hk x p b).abs.measurable
  have Hm : Measurable (fun w : Hist (width h*k) d => if (1:ℝ)/2 ≤ |diff (fun j => err hk x w j b) p| then true else false) :=
    Measurable.ite H measurable_const measurable_const
  convert Hm using 1
  funext w
  unfold predict
  split <;> simp_all

theorem success_meas {h d k : Nat} (hk : 0 < k) (x : Bits h d) (p : Probe) (A : Mask d) :
    MeasurableSet (success hk (k:=k) x p A) := by
  let S : Set (Mask d) := {u | 4*distNat u A ≤ d}
  have H : MeasurableSet S := (Set.toFinite S).measurableSet
  exact H.preimage (predict_meas hk x p)

theorem good_meas {h d k : Nat} (x : Bits h d) : MeasurableSet (good (k:=k) x) := by
  unfold good
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro t
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro b
  have he : Continuous (fun w : Hist (width h*k) d => w t b) := (continuous_apply b).comp (continuous_apply t)
  have hc : Continuous (fun w : Hist (width h*k) d => w t b - trueHist (expand k x) t b) :=
    he.sub continuous_const
  exact measurableSet_le hc.abs.measurable measurable_const

def ind {α : Type*} (S : Set α) (x : α) : ℝ := if x ∈ S then 1 else 0

lemma ind_eq {α : Type*} (S : Set α) : ind S = S.indicator 1 := by
  funext x; unfold ind Set.indicator; rfl
lemma ind_nonneg {α : Type*} (S : Set α) (x : α) : 0 ≤ ind S x := by unfold ind; split <;> norm_num
lemma ind_int {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : Set α) (hS : MeasurableSet S) : Integrable (ind S) μ := by
  rw [ind_eq]
  exact (integrable_const (1:ℝ)).indicator hS
lemma int_ind {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α) (hS : MeasurableSet S) :
    ∫ x, ind S x ∂μ = μ.real S := by
  rw [ind_eq, integral_indicator_one hS]

theorem measure_lower {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (G : Set α) (E : ι → Set α) (r : ℝ)
    (hG : MeasurableSet G) (hE : ∀ i, MeasurableSet (E i))
    (H : ∀ x ∈ G, r ≤ ∑ i, ind (E i) x) :
    r * μ.real G ≤ ∑ i, μ.real (E i) := by
  have huv : (fun x => r*ind G x) ≤ (fun x => ∑ i, ind (E i) x) := by
    intro x
    by_cases hx : x ∈ G
    · simpa [ind, hx] using H x hx
    · unfold ind; simp only [ite_eq_right hx, mul_zero]
      exact Finset.sum_nonneg fun i _ => by split <;> norm_num
  have hh := integral_mono ((ind_int μ G hG).const_mul r)
    (integrable_finsetSum Finset.univ (fun i _ => ind_int μ (E i) (hE i))) huv
  rw [integral_const_mul, int_ind μ G hG,
      integral_finsetSum Finset.univ (fun i _ => ind_int μ (E i) (hE i))] at hh
  simpa only [int_ind μ _ (hE _)] using hh

theorem measure_upper {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) [IsProbabilityMeasure μ] (E : ι → Set α) (r : ℝ)
    (hE : ∀ i, MeasurableSet (E i))
    (H : ∀ x, (∑ i, ind (E i) x) ≤ r) :
    ∑ i, μ.real (E i) ≤ r := by
  have hle : (fun x => ∑ i, ind (E i) x) ≤ (fun _ => r) := H
  have hh := integral_mono
    (integrable_finsetSum Finset.univ (fun i _ => ind_int μ (E i) (hE i)))
    (integrable_const r) hle
  rw [integral_finsetSum Finset.univ (fun i _ => ind_int μ (E i) (hE i)), integral_const] at hh
  have hu : μ.real Set.univ = 1 := by simp [measureReal_def]
  rw [hu, one_smul] at hh
  simpa only [int_ind μ _ (hE _)] using hh

theorem accuracy_measure {h d k : Nat} (hk : 0 < k) (hd : 0 < d) (x : Bits h d)
    (μ : Measure (Hist (width h*k) d)) [IsProbabilityMeasure μ]
    (hg : (2:ℝ)/3 ≤ μ.real (good x)) (A : Mask d) :
    (Fintype.card (ProbeIndex h):ℝ)/3 ≤
      ∑ i : ProbeIndex h, μ.real (success hk (flipAt x (probe i) A) (probe i) A) := by
  let E := fun i : ProbeIndex h => success hk (flipAt x (probe i) A) (probe i) A
  have H := measure_lower μ (good x) E ((Fintype.card (ProbeIndex h):ℝ)/2)
    (good_meas x) (fun i => success_meas hk _ _ _)
      (fun w hw => many_success hk hd x w hw A)
  calc
    _ = ((Fintype.card (ProbeIndex h):ℝ)/2)*((2:ℝ)/3) := by ring
    _ ≤ ((Fintype.card (ProbeIndex h):ℝ)/2) * μ.real (good x) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ ≤ _ := H

theorem reference_measure {h k : Nat} (hk : 0 < k) (x : Bits h (64*k))
    (μ : Measure (Hist (width h*k) (64*k))) [IsProbabilityMeasure μ] (p : Probe) :
    ∑ A : Mask (64*k), μ.real (success hk x p A) ≤ (3:ℝ)^(64*k)/(2:ℝ)^(48*k) := by
  apply measure_upper μ (fun A : Mask (64*k) => success hk x p A) _
    (fun A => success_meas hk x p A)
  intro w
  simpa only [ind, success, Set.mem_setOf_eq] using mask_ball k (predict hk x p w)

end
end CH17


namespace CH17
open scoped BigOperators ENNReal
open MeasureTheory
open Boundless.Problems.Curated.PureDpContinualHistogramError
open Classical
noncomputable section

lemma mask_card (d : Nat) : Fintype.card (Mask d) = 2^d := by simp [Mask, Fintype.card_fun]

lemma numerical (k : Nat) (hk : 0 < k) :
    Real.exp 1 ^ k * ((3:ℝ)^(64*k)/(2:ℝ)^(48*k)) < (2:ℝ)^(64*k)/3 := by
  have h1 : Real.exp 1 ^ k ≤ (3:ℝ)^k := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
  have h2 : 0 ≤ (3:ℝ)^(64*k)/(2:ℝ)^(48*k) := by positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 h2)
  have H : (3:ℝ)^65 / (2:ℝ)^112 ≤ 1/4 := by norm_num
  have Hpow := pow_le_pow_left₀ (show 0 ≤ (3:ℝ)^65/(2:ℝ)^112 by positivity) H k
  have P : (1/4:ℝ)^k ≤ 1/4 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [pow_succ]
    have h := pow_le_one₀ (show (0:ℝ) ≤ 1/4 by norm_num) (show (1/4:ℝ) ≤ 1 by norm_num) (n:=j)
    calc
      _ ≤ 1*(1/4:ℝ) := mul_le_mul_of_nonneg_right h (by norm_num)
      _ = _ := one_mul _
  have H4 := Hpow.trans P
  rw [div_pow, ← pow_mul, ← pow_mul] at H4
  have hT : (3:ℝ)^(65*k) ≤ (2:ℝ)^(112*k)/4 := by
    have hh := (div_le_iff₀ (show 0 < (2:ℝ)^(112*k) by positivity)).mp H4
    linarith
  have RR : (3:ℝ)^k * (3:ℝ)^(64*k) = (3:ℝ)^(65*k) := by rw [← pow_add]; congr 1; omega
  have SS : (2:ℝ)^(64*k)*(2:ℝ)^(48*k) = (2:ℝ)^(112*k) := by rw [← pow_add]; congr 1; omega
  have hp : 0 < (2:ℝ)^(48*k) := by positivity
  rw [← mul_div_assoc, RR]
  apply (div_lt_iff₀ hp).mpr
  rw [div_mul_eq_mul_div, SS]
  have Hpos : 0 < (2:ℝ)^(112*k) := by positivity
  exact hT.trans_lt (by linarith only [Hpos])

theorem impossibility {h k : Nat} (hh : 0 < h) (hk : 0 < k)
    (M : Stream (width h*k) (64*k) → Measure (Hist (width h*k) (64*k)))
    (hn : ∀ u, IsProbabilityMeasure (M u)) (hDP : IsPureDP M 1)
    (hg : ∀ x : Bits h (64*k), ENNReal.ofReal (2/3) ≤ M (expand k x) (good x)) : False := by
  let d := 64*k
  let X := Bits h d
  let A := Mask d
  let P := ProbeIndex h
  have hd : 0 < d := by dsimp [d]; omega
  have hX : 0 < (Fintype.card X : ℝ) := by
    haveI : Nonempty X := ⟨fun _ _ => false⟩
    exact_mod_cast Fintype.card_pos (α:=X)
  have hP : 0 < (Fintype.card P : ℝ) := probe_count_pos hh
  let l : X → A → P → ℝ := fun x a i =>
    (M (expand k x)).real (success hk (flipAt x (probe i) a) (probe i) a)
  let r : X → A → P → ℝ := fun x a i =>
    (M (expand k x)).real (success hk x (probe i) a)
  have HA (x : X) (a : A) : (Fintype.card P:ℝ)/3 ≤ ∑ i : P, l x a i := by
    letI := hn (expand k x)
    have H := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top (M (expand k x)) (good x))).mpr (hg x)
    rw [ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/3)] at H
    exact accuracy_measure hk hd x (M (expand k x)) H a
  have HR (x : X) (i : P) : ∑ a : A, r x a i ≤ (3:ℝ)^d/(2:ℝ)^(48*k) := by
    letI := hn (expand k x)
    exact reference_measure hk x (M (expand k x)) (probe i)
  have HP (i : P) (a : A) : ∑ x : X, l x a i ≤ Real.exp 1 ^ k * ∑ x : X, r x a i := by
    calc
      _ ≤ ∑ x : X, Real.exp 1 ^ k * r (flipAt x (probe i) a) a i :=
        Finset.sum_le_sum fun x _ =>
          group_flip M hn hDP x (probe i) (probe_valid i) a _ (success_meas hk _ _ _)
      _ = Real.exp 1 ^ k * ∑ x : X, r (flipAt x (probe i) a) a i := by rw [Finset.mul_sum]
      _ = _ := by
        congr 1
        exact Fintype.sum_equiv (flipEquiv h d (probe i) a)
          (fun x => r (flipAt x (probe i) a) a i) (fun x => r x a i) (fun x => rfl)
  have HI (i : P) : (∑ a : A, ∑ x : X, l x a i) ≤
      Real.exp 1 ^ k * ((Fintype.card X:ℝ)*((3:ℝ)^d/(2:ℝ)^(48*k))) := by
    calc
      _ ≤ ∑ a : A, Real.exp 1 ^ k * ∑ x : X, r x a i :=
        Finset.sum_le_sum fun a _ => HP i a
      _ = Real.exp 1 ^ k * ∑ a : A, ∑ x : X, r x a i := by rw [Finset.mul_sum]
      _ = Real.exp 1 ^ k * ∑ x : X, ∑ a : A, r x a i := by rw [Finset.sum_comm]
      _ ≤ Real.exp 1 ^ k * ∑ _x : X, ((3:ℝ)^d/(2:ℝ)^(48*k)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => HR x i) (by positivity)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  let U := ∑ i : P, ∑ a : A, ∑ x : X, l x a i
  have HL : (Fintype.card X:ℝ)*(Fintype.card A:ℝ)*(Fintype.card P:ℝ)/3 ≤ U := by
    calc
      _ = ∑ _x : X, ∑ _a : A, (Fintype.card P:ℝ)/3 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ x : X, ∑ a : A, ∑ i : P, l x a i :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => HA x a
      _ = ∑ x : X, ∑ i : P, ∑ a : A, l x a i :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ i : P, ∑ x : X, ∑ a : A, l x a i := Finset.sum_comm
      _ = U := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have HU : U ≤ (Fintype.card P:ℝ) * (Real.exp 1 ^ k * ((Fintype.card X:ℝ)*((3:ℝ)^d/(2:ℝ)^(48*k)))) := by
    calc
      U ≤ ∑ _i : P, Real.exp 1 ^ k * ((Fintype.card X:ℝ)*((3:ℝ)^d/(2:ℝ)^(48*k))) :=
        Finset.sum_le_sum fun i _ => HI i
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have H := HL.trans HU
  have Hcard : (Fintype.card A : ℝ) = (2:ℝ)^d := by
    change (Fintype.card (Mask d):ℝ) = _
    rw [mask_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [Hcard] at H
  have C : (2:ℝ)^d/3 ≤ Real.exp 1 ^ k * ((3:ℝ)^d/(2:ℝ)^(48*k)) := by
    apply (le_of_mul_le_mul_left ?_ (show 0 < (Fintype.card X:ℝ)*(Fintype.card P:ℝ) by positivity))
    nlinarith only [H]
  exact (not_le_of_gt (numerical k hk)) C

end
end CH17


namespace CH17
open scoped BigOperators ENNReal
open MeasureTheory
open Filter
open Boundless.Problems.Curated.PureDpContinualHistogramError
noncomputable section

theorem scale_separation (c : ℝ) (p : Nat) (hc : 0 < c) :
    ∃ h k : Nat, 0 < h ∧ 0 < k ∧ 2 ≤ width h*k ∧ 1 ≤ 64*k ∧
      c * (((64*k:Nat):ℝ) + Real.log ((width h*k:Nat):ℝ)^2) *
        (Real.log ((64*k:Nat):ℝ) + Real.log (Real.log ((width h*k:Nat):ℝ)+2)+1)^p
      ≤ (k:ℝ)*h/128 := by
  let C : ℝ := 128*100*c*(100:ℝ)^p
  have lim0 := tendsto_pow_const_div_const_pow_of_one_lt p (r:=2) (by norm_num)
  have lim := lim0.const_mul C
  rw [mul_zero] at lim
  have near := lim.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  obtain ⟨s0,hs0⟩ := eventually_atTop.mp near
  let s := max s0 1
  have hs : 1 ≤ s := le_max_right _ _
  have hsmall := hs0 s (le_max_left _ _)
  change C * ((s:ℝ)^p/(2:ℝ)^s) < 1 at hsmall
  have hsreal : (1:ℝ) ≤ s := by exact_mod_cast hs
  let h : Nat := 2^s
  let k : Nat := h*h
  have hpos : 0<h := by dsimp [h]; positivity
  have kpos : 0<k := by dsimp [k]; positivity
  have hge : 1≤h := hpos
  have hR : (1:ℝ) ≤ h := by exact_mod_cast hge
  have hcast : (h:ℝ)=(2:ℝ)^s := by simp [h]
  have kcast : (k:ℝ)=(h:ℝ)^2 := by simp [k,pow_two]
  have hlarge : C*(s:ℝ)^p ≤ h := by
    rw [← mul_div_assoc] at hsmall
    have H := (div_lt_iff₀ (show 0 < (2:ℝ)^s by positivity)).mp hsmall
    rw [hcast]
    linarith only [H]
  have Tge : 2 ≤ width h*k := by
    have hw : 4 ≤ width h := by
      unfold width
      exact Nat.le_self_pow (Nat.ne_of_gt hpos) 4
    have := Nat.mul_le_mul_left (width h) (show 1 ≤ k by omega)
    omega
  have dge : 1 ≤ 64*k := by omega
  refine ⟨h,k,hpos,kpos,Tge,dge,?_⟩
  let T : ℝ := ((width h*k:Nat):ℝ)
  let D : ℝ := ((64*k:Nat):ℝ)
  have Tpos : 0<T := by dsimp [T]; exact_mod_cast (show 0 < width h*k by omega)
  have Dpos : 0<D := by dsimp [D]; positivity
  have Tcast : T = (4:ℝ)^h*(h:ℝ)^2 := by simp [T, width, kcast]
  have Dcast : D = 64*(h:ℝ)^2 := by simp [D,kcast]
  have logh_le_s : Real.log (h:ℝ) ≤ s := by
    rw [hcast, Real.log_pow]
    have H2 := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
    apply (mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith) (show 0 ≤ (s:ℝ) by positivity)).trans
    ring_nf
    exact le_rfl
  have logh_le_h : Real.log (h:ℝ) ≤ h := by
    have H := Real.log_le_sub_one_of_pos (show 0 < (h:ℝ) by positivity)
    linarith
  have logT_nonneg : 0 ≤ Real.log T := Real.log_nonneg (by dsimp [T]; exact_mod_cast (show 1 ≤ width h*k by omega))
  have logD_nonneg : 0 ≤ Real.log D := Real.log_nonneg (by dsimp [D]; exact_mod_cast dge)
  have logT_bound : Real.log T ≤ 5*(h:ℝ) := by
    rw [Tcast, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have H4 := Real.log_le_sub_one_of_pos (show 0 < (4:ℝ) by norm_num)
    have H4' : Real.log 4 ≤ 3 := by linarith
    have hh := mul_le_mul_of_nonneg_left H4' (show 0 ≤ (h:ℝ) by positivity)
    norm_num at *
    linarith only [hh, logh_le_h]
  have logD_bound : Real.log D ≤ 63 + 2*(s:ℝ) := by
    rw [Dcast, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have H64 := Real.log_le_sub_one_of_pos (show 0 < (64:ℝ) by norm_num)
    norm_num at H64 ⊢
    linarith only [H64, logh_le_s]
  have loglogT_bound : Real.log (Real.log T+2) ≤ 6+(s:ℝ) := by
    have H : Real.log T+2 ≤ 7*(h:ℝ) := by linarith only [logT_bound,hR]
    calc
      _ ≤ Real.log (7*(h:ℝ)) := Real.log_le_log (by linarith) H
      _ = Real.log 7 + Real.log (h:ℝ) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by
        have H7 := Real.log_le_sub_one_of_pos (show 0 < (7:ℝ) by norm_num)
        linarith only [H7,logh_le_s]
  let L : ℝ := Real.log D + Real.log (Real.log T+2)+1
  have Lpos : 0 ≤ L := by
    have H := Real.log_nonneg (show 1 ≤ Real.log T+2 by linarith)
    dsimp [L]
    linarith
  have Lbound : L ≤ 100*(s:ℝ) := by
    dsimp [L]
    linarith only [logD_bound, loglogT_bound,hsreal]
  have boundT : D+Real.log T^2 ≤ 100*(h:ℝ)^2 := by
    rw [Dcast]
    have H := pow_le_pow_left₀ logT_nonneg logT_bound 2
    nlinarith only [H, sq_nonneg (h:ℝ)]
  change c*(D+Real.log T^2)*L^p ≤ (k:ℝ)*h/128
  calc
    _ ≤ c*(100*(h:ℝ)^2)*(100*(s:ℝ))^p := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left boundT hc.le
      · exact pow_le_pow_left₀ Lpos Lbound p
      · positivity
      · positivity
    _ = (h:ℝ)^2/128*(C*(s:ℝ)^p) := by rw [mul_pow]; dsimp [C]; ring
    _ ≤ (h:ℝ)^2/128*h := mul_le_mul_of_nonneg_left hlarge (by positivity)
    _ = _ := by rw [kcast]; ring

end
end CH17

section BR_Export
open scoped ENNReal
open MeasureTheory
open Boundless.Problems.Curated.PureDpContinualHistogramError

theorem BR.solution : ¬ Goal := by
  intro H
  obtain ⟨c,p,hc,H⟩ := H
  obtain ⟨h,k,hh,hk,hT,hd,hb⟩ := CH17.scale_separation c p hc
  obtain ⟨M,hn,hDP,ha⟩ := H (CH17.width h*k) (64*k) 1 hT hd (by norm_num) (by norm_num)
  apply CH17.impossibility hh hk M hn hDP
  intro x
  have Hacc := ha (CH17.expand k x)
  apply Hacc.trans (measure_mono ?_)
  intro w hw
  intro t b
  exact (hw t b).trans (by simpa using hb)
end BR_Export
