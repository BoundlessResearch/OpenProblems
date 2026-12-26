/-
A 3/5 approximation for monotone bisubmodular maximization under a total
cardinality constraint. At a largest marginal, mix the two labels with
four fresh bits and thresholds chosen to limit the loss on a hit.
The comparator retains every unvisited coordinate, even on a miss.
The analysis tracks both time left and the number of those coordinates.
-/
import Boundless.Problems.Curated.KSubmodularBeatHalf
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

open Boundless.Problems.Curated.KSubmodularBeatHalf

namespace TwoLabelBudget

noncomputable section

variable {n : ℕ}
abbrev X (n : ℕ) := KAssign n 2
abbrev Obj (n : ℕ) := X n → ℝ
abbrev put (x : X n) (i : Fin n) (a : Fin 3) : X n := Function.update x i a

def Ext (x y : X n) : Prop := ∀ j, x j ≠ 0 → y j = x j

def left (x y : X n) : Finset (Fin n) :=
  Finset.univ.filter fun j => x j = 0 ∧ y j ≠ 0

@[simp] lemma mem_left {x y : X n} {i : Fin n} : i ∈ left x y ↔ x i = 0 ∧ y i ≠ 0 := by
  simp [left]

lemma stepSize {x : X n} {i : Fin n} (hi : x i = 0) {a : Fin 3} (ha : a ≠ 0) :
    supp (put x i a) = supp x + 1 := by
  unfold supp
  have eq : (Finset.univ.filter fun j => put x i a j ≠ 0) =
      insert i (Finset.univ.filter fun j => x j ≠ 0) := by
    ext j
    by_cases h : j = i
    · subst j; simp [put, ha]
    · simp [put, h]
  rw [eq, Finset.card_insert_of_notMem (by simp [hi])]

lemma stepExt {x y : X n} (h : Ext x y) (i : Fin n) (a : Fin 3) :
    Ext (put x i a) (put y i a) := by
  intro j hj
  by_cases e : j = i
  · subst j; simp [put]
  · simp only [put, Function.update_of_ne e] at hj ⊢
    exact h j hj

lemma stepLeft (x y : X n) (i : Fin n) (a : Fin 3) :
    left (put x i a) (put y i a) = (left x y).erase i := by
  ext j
  by_cases e : j = i
  · subst j; simp [put]
  · simp [put, e]

/-- Erase a coordinate in the comparator. The loss there is bounded by its
    marginal at the current assignment. -/
lemma eraseBound {f : Obj n} (hf : IsMonotoneKSubmodular f) {x y : X n}
    (h : Ext x y) {i : Fin n} (hi : x i = 0) :
    f y - f (put y i 0) ≤ f (put x i (y i)) - f x := by
  have hm : meet (put x i (y i)) (put y i 0) = x := by
    funext j
    by_cases e : j = i
    · subst j; simp [meet, put, hi]
    · by_cases hj : x j = 0
      · simp [meet, put, e, hj]
      · simp [meet, put, e, h j hj]
  have hj : join (put x i (y i)) (put y i 0) = y := by
    funext j
    by_cases e : j = i
    · subst j; by_cases hj : y i = 0 <;> simp [join, put, hj]
    · by_cases hj : x j = 0
      · simp [join, put, e, hj]
      · simp [join, put, e, h j hj]
  have b := hf.2.2.2 (put x i (y i)) (put y i 0)
  rw [hm, hj] at b
  linarith

lemma gap {f : Obj n} (hf : IsMonotoneKSubmodular f) {x : X n} {M : ℝ}
    (hm : ∀ j, x j = 0 → ∀ b, b ≠ 0 → f (put x j b) - f x ≤ M)
    (y : X n) (h : Ext x y) : f y - f x ≤ ((left x y).card : ℝ) * M := by
  suffices ∀ r : ℕ, ∀ z, Ext x z → (left x z).card = r → f z - f x ≤ (r : ℝ) * M from
    this _ y h rfl
  intro r
  induction r with
  | zero =>
    intro z hx hz
    have he : z = x := by
      funext j
      by_cases hj : x j = 0
      · have hn : j ∉ left x z := by rw [Finset.card_eq_zero.mp hz]; simp
        simp [hj] at hn
        exact hn.trans hj.symm
      · exact hx j hj
    simp [he]
  | succ r ih =>
    intro z hx hz
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (left x z).card by omega)
    obtain ⟨xi, zi⟩ := mem_left.mp hi
    have eq : put x i 0 = x := by rw [← xi]; exact Function.update_eq_self i x
    have he := stepExt hx i 0
    have hs := stepLeft x z i 0
    rw [eq] at he hs
    have hh := ih (put z i 0) he (by rw [hs, Finset.card_erase_of_mem hi, hz]; omega)
    push_cast
    linarith [eraseBound hf hx xi, hm i xi _ zi]

/-- Weight on comparator value with time-to-residual ratio u. -/
def w (u : ℝ) : ℝ := (92*u - 39*u^2 + 7*u^3)/100

def slope (u : ℝ) : ℝ := (92 - 78*u + 21*u^2)/100

lemma supportLine {x y : ℝ} (hx : x ≤ 1) (hy : y ≤ 1) :
    w y - w x ≤ slope x * (y-x) := by
  unfold w slope
  linarith only [mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ 39-7*y-14*x by linarith)]

lemma missSlack {x : ℝ} (hx : x ≤ 1) : slope x ≤ (1-w x)*(15/16) := by
  unfold w slope
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (4*x-1)),
    sq_nonneg (5*x-2),sq_nonneg x]

lemma hitSlack {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    slope x * (1-x) ≤ (1-w x)*(15/16) - w x * (5/8) := by
  have b : 0 ≤ 28 + 448*x - 161*x^2 := by nlinarith [mul_le_of_le_one_right h0 h1]
  unfold w slope
  linarith only [mul_nonneg (sub_nonneg.mpr h1) b]

def W (t r : ℕ) : ℝ := w ((t : ℝ) / r)

lemma ratio {t r : ℕ} (h : t ≤ r) : 0 ≤ (t : ℝ) / r ∧ (t : ℝ) / r ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases r with _ | r
  · simp
  · exact (div_le_one (by positivity : (0 : ℝ) < (↑(r + 1 : ℕ) : ℝ))).2 (by exact_mod_cast h)

lemma rangeW {t r : ℕ} (h : t ≤ r) : 0 ≤ W t r ∧ W t r ≤ 3/5 := by
  let x := (t:ℝ)/r
  obtain ⟨h0,h1⟩ : 0 ≤ x ∧ x ≤ 1 := ratio h
  change 0 ≤ w x ∧ w x ≤ 3/5
  unfold w
  constructor
  · nlinarith [mul_le_of_le_one_right h0 h1, pow_nonneg h0 3]
  · have b : 0 ≤ 60 - 32*x + 7*x^2 := by nlinarith [sq_nonneg x]
    linarith only [mul_nonneg (sub_nonneg.mpr h1) b]

/-- If the step misses, only time decreases; on a hit both counters decrease. -/
lemma inc {t r : ℕ} (h : t + 1 ≤ r) :
    (W (t+1) r - W t r) * r ≤ (1 - W t r) * (15/16) ∧
    (W (t+1) r - W t (r-1)) * r ≤ (1 - W t (r-1)) * (15/16) - W t (r-1) * (5/8) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let y := (↑(t+1 : ℕ) : ℝ) / r
  have hy : y * r = t + (1 : ℝ) := by dsimp [y]; rw [div_mul_cancel₀ _ hr.ne']; push_cast; rfl
  constructor
  · let x := (t : ℝ) / r
    have hx : x * r = t := div_mul_cancel₀ _ hr.ne'
    have hx1 : x ≤ 1 := (ratio (show t ≤ r by omega)).2
    have ht := mul_le_mul_of_nonneg_right (supportLine hx1 (ratio h).2) hr.le
    change (w y - w x) * r ≤ slope x * (y-x)*r at ht
    rw [mul_assoc, sub_mul y x, hy, hx] at ht
    exact ht.trans (by simpa [W,x] using missSlack hx1)
  · let x := (t : ℝ) / (↑(r-1 : ℕ) : ℝ)
    have hx : x * r = t + x := by
      rcases r with _ | r
      · omega
      cases r with
      | zero => simp [x, show t = 0 by omega]
      | succ r =>
        have hb : x * (↑(r+1 : ℕ) : ℝ) = t := by
          dsimp [x]; rw [div_mul_cancel₀ _ (by positivity)]
        rw [Nat.cast_add, Nat.cast_one, mul_add, hb, mul_one]
    obtain ⟨hx0,hx1⟩ : 0 ≤ x ∧ x ≤ 1 := ratio (show t ≤ r-1 by omega)
    have ht := mul_le_mul_of_nonneg_right (supportLine hx1 (ratio h).2) hr.le
    change (w y - w x) * r ≤ slope x * (y-x)*r at ht
    rw [mul_assoc, sub_mul y x, hy, hx] at ht
    exact ht.trans (by simpa [W,x] using hitSlack hx0 hx1)


/-- Affine certificate: every choice is followed by a smaller-budget tree. -/
def Phi (f : Obj n) (x y : X n) (t r : ℕ) : ℝ :=
  f x + W t r * (f y - f x)

lemma pay {f : Obj n} {x y u v z z' : X n} {t r q : ℕ} {M c d : ℝ}
    (hr : t ≤ q) (hc : c ≤ 5/8) (hm : 0 ≤ M) (hxy : f x ≤ f y)
    (hd : f y - f x ≤ r * M)
    (gain : 15*M ≤ (16-d)*(f u - f x) + d*(f v - f x))
    (loss : (16-d)*(f y - f z) + d*(f y - f z') ≤ 16*c*M)
    (h : (W (t+1) r - W t q) * r ≤ (1-W t q) * (15/16) - W t q * c) :
    16 * Phi f x y (t+1) r ≤ (16-d) * Phi f u z t q + d * Phi f v z' t q := by
  obtain ⟨a,b⟩ := rangeW hr
  have h0 : (W (t+1) r - W t q) * (f y - f x) ≤ ((1-W t q) * (15/16) - W t q * c) * M := by
    by_cases he : W t q ≤ W (t+1) r
    · exact (mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr he)).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h hm)
    · have hz : 0 ≤ (1-W t q) * (15/16) - W t q * c := by
        linarith [mul_le_mul_of_nonneg_left hc a]
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge he))
        (sub_nonneg.mpr hxy)).trans (mul_nonneg hz hm)
  unfold Phi
  linarith only [h0, mul_le_mul_of_nonneg_left gain (show 0 ≤ 1-W t q by linarith),
    mul_le_mul_of_nonneg_left loss a]

/-- The seeds on which the smaller marginal is chosen. -/
def mix (M N : ℝ) : Finset (Fin 16) :=
  if 8*N ≤ 5*M then ∅ else
  if 7*N ≤ 5*M then {0,1} else
  if 13*N ≤ 10*M then {0,1,2} else
  if 6*N ≤ 5*M then {0,1,2,3} else
  if 11*N ≤ 10*M then {0,1,2,3,4} else {0,1,2,3,4,5}

lemma mix_bounds {M N : ℝ} (h : 0 ≤ M) (h' : N ≤ M) :
    let d : ℝ := (mix M N).card
    15*M ≤ (16-d)*M + d*N ∧ (16-d)*N ≤ 10*M ∧ d*M ≤ 10*M := by
  have a : ({0,1} : Finset (Fin 16)).card = 2 := by decide
  have b : ({0,1,2} : Finset (Fin 16)).card = 3 := by decide
  have c : ({0,1,2,3} : Finset (Fin 16)).card = 4 := by decide
  have d : ({0,1,2,3,4} : Finset (Fin 16)).card = 5 := by decide
  have e : ({0,1,2,3,4,5} : Finset (Fin 16)).card = 6 := by decide
  unfold mix
  split_ifs <;> simp only [a,b,c,d,e,Finset.card_empty,Nat.cast_zero,Nat.cast_ofNat] <;>
    constructor <;> first | linarith | constructor <;> linarith

/-- The other of the two nonzero labels. -/
def flip (a : Fin 3) : Fin 3 := if a = 1 then 2 else 1

lemma flip_ne (a : Fin 3) : flip a ≠ 0 := by unfold flip; split <;> decide

lemma two {a b : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0) : b = a ∨ b = flip a := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

/-- A single batch of queries. All choices below depend only on this batch. -/
def batch (x : X n) : Finset (X n) :=
  insert x (Finset.univ.image fun p : Fin n × Fin 3 => put x p.1 p.2)

lemma batchSize (x : X n) : (batch x).card ≤ n * 3 + 1 := by
  unfold batch
  apply (Finset.card_insert_le _ _).trans
  exact Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1

lemma move {x : X n} (hx : supp x < n) (g : Obj n) :
    ∃ (u v : X n) (D : Finset (Fin 16)), supp u = supp x + 1 ∧ supp v = supp x + 1 ∧
    ∀ f : Obj n, IsMonotoneKSubmodular f → (∀ p ∈ batch x, f p = g p) →
    ∀ (y : X n) (t r : ℕ), Ext x y → (left x y).card ≤ r → t + 1 ≤ r →
      ∃ z z' q, Ext u z ∧ Ext v z' ∧ (left u z).card ≤ q ∧ (left v z').card ≤ q ∧ t ≤ q ∧
        16 * Phi f x y (t+1) r ≤ (16-D.card:ℝ)*Phi f u z t q + D.card*Phi f v z' t q := by
  classical
  let A := Finset.univ.filter fun p : Fin n × Fin 3 => x p.1 = 0 ∧ p.2 ≠ 0
  have hn : A.Nonempty := by
    by_contra h
    have hall : ∀ i, x i ≠ 0 := fun i hi => h ⟨(i,1), by simp [A, hi]⟩
    simp [supp, hall] at hx
  obtain ⟨⟨i,a⟩,hmem,hmax⟩ := Finset.exists_max_image A (fun p => g (put x p.1 p.2)) hn
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨hi,ha⟩ := hmem
  let b := flip a
  let D := mix (g (put x i a) - g x) (g (put x i b) - g x)
  refine ⟨put x i a, put x i b, D, stepSize hi ha, stepSize hi (flip_ne _), ?_⟩
  intro f hf eq y t r hxy hsize htr
  have ex : f x = g x := eq _ (Finset.mem_insert_self _ _)
  have ep (j : Fin n) (c : Fin 3) : f (put x j c) = g (put x j c) := by
    apply eq; apply Finset.mem_insert_of_mem; exact Finset.mem_image.mpr ⟨(j,c), Finset.mem_univ _, rfl⟩
  let M := f (put x i a) - f x
  let N := f (put x i b) - f x
  have hm : 0 ≤ M := by
    apply sub_nonneg.mpr; apply hf.2.2.1; intro j hj
    exact Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
  have hM (j) (hj : x j = 0) (c) (hc : c ≠ 0) : f (put x j c) - f x ≤ M := by
    unfold M; rw [ep, ep]; exact sub_le_sub (hmax (j,c) (by simp [A,hj,hc])) le_rfl
  have hmixed : mix M N = D := by unfold M N; rw [ep,ep,ex]
  have mb := mix_bounds hm (show N ≤ M from hM i hi b (flip_ne a))
  rw [hmixed] at mb
  obtain ⟨gain,other,top⟩ := mb
  have d0 : 0 ≤ (D.card:ℝ) := by positivity
  have d1 : 0 ≤ (16-D.card:ℝ) := sub_nonneg.mpr (by
    exact_mod_cast (show D.card ≤ 16 by simpa using Finset.card_le_univ D))
  have hgap := (gap hf hM y hxy).trans (mul_le_mul_of_nonneg_right
    (show ((left x y).card : ℝ) ≤ r by exact_mod_cast hsize) hm)
  have hdel (c : Fin 3) : f (put y i 0) ≤ f (put y i c) := by
    apply hf.2.2.1; intro j hj
    by_cases e : j = i
    · subst j; simp [put] at hj
    · simp [put,e]
  have eqL := stepLeft x y i a
  have eqR := stepLeft x y i b
  by_cases hy : y i = 0
  · have eqy : put y i 0 = y := by rw [← hy]; exact Function.update_eq_self i y
    have hcard := (Finset.card_le_card (Finset.erase_subset i (left x y))).trans hsize
    refine ⟨_, _, r, stepExt hxy i a, stepExt hxy i b, eqL ▸ hcard, eqR ▸ hcard, by omega, ?_⟩
    apply pay (c := 0) (by omega) (by norm_num) hm (hf.2.2.1 _ _ hxy) hgap gain
    · rw [eqy] at hdel
      linarith only [mul_le_mul_of_nonneg_left (hdel a) d1, mul_le_mul_of_nonneg_left (hdel b) d0]
    · simpa using (inc htr).1
  · have hcard : ((left x y).erase i).card ≤ r-1 := by
      rw [Finset.card_erase_of_mem (mem_left.mpr ⟨hi,hy⟩)]; omega
    refine ⟨_, _, r-1, stepExt hxy i a, stepExt hxy i b, eqL ▸ hcard, eqR ▸ hcard, by omega, ?_⟩
    apply pay (c := 5/8) (by omega) le_rfl hm (hf.2.2.1 _ _ hxy) hgap gain _ (inc htr).2
    have hyM := eraseBound hf hxy hi
    rcases two ha hy with h | h
    · have e : put y i a = y := by rw [← h]; exact Function.update_eq_self i y
      rw [e]; rw [h] at hyM
      have hb : f y - f (put y i b) ≤ M := by unfold M; linarith [hdel b]
      linarith only [top,mul_le_mul_of_nonneg_left hb d0]
    · change y i = b at h
      have e : put y i b = y := by rw [← h]; exact Function.update_eq_self i y
      rw [e]; rw [h] at hyM
      have hb : f y - f (put y i a) ≤ N := by unfold N; linarith [hdel a]
      linarith only [other,mul_le_mul_of_nonneg_left hb d1]


/-- Compile a common batch of oracle questions. The completion of the answer
    table is the same for all random seeds, and its other entries are irrelevant. -/
lemma gather {α : Type} (S : Finset (X n)) (d : ℕ)
    (next : Obj n → α → QTree n 2 d) :
    ∃ T : α → QTree n 2 (d + S.card), ∀ f : Obj n,
      ∃ g : Obj n, (∀ x ∈ S, f x = g x) ∧ ∀ i, (T i).eval f = (next g i).eval f := by
  classical
  induction S using Finset.induction_on generalizing next with
  | empty =>
    rw [Finset.card_empty]
    exact ⟨next (fun _ => 0), fun _ => ⟨_, by simp, fun _ => rfl⟩⟩
  | @insert x S hx ih =>
    rw [Finset.card_insert_of_notMem hx]
    choose T hT using fun (a : ℝ) => ih (fun g => next (Function.update g x a))
    refine ⟨fun i => .query x (fun a => T a i), fun f => ?_⟩
    obtain ⟨g, eq, out⟩ := hT (f x) f
    refine ⟨Function.update g x (f x), ?_, fun i => out i⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · simp
    · rw [Function.update_of_ne (show p ≠ x by rintro rfl; contradiction)]
      exact eq p h

def idle (x : X n) : (d : ℕ) → QTree n 2 d
  | 0 => .output x
  | d+1 => .query x fun _ => idle x d

@[simp] lemma idleEval (x : X n) (d : ℕ) (f : Obj n) : (idle x d).eval f = x := by
  induction d <;> simp_all [idle, QTree.eval]

def Good {α : Type} [Fintype α] {d : ℕ} (x : X n) (t : ℕ) (T : α → QTree n 2 d) : Prop :=
  ∀ f : Obj n, IsMonotoneKSubmodular f →
  (∀ i, supp ((T i).eval f) = supp x + t) ∧
  ∀ y r, Ext x y → (left x y).card ≤ r → t ≤ r →
    Fintype.card α * Phi f x y t r ≤ ∑ i, f ((T i).eval f)

lemma splitSum (D : Finset (Fin 16)) (a b : ℝ) :
    (∑ i : Fin 16, if i ∈ D then b else a) = (16 - D.card : ℝ)*a + D.card*b := by
  have he (i : Fin 16) : (if i ∈ D then b else a) = a + (if i ∈ D then b-a else 0) := by
    split <;> ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp [Finset.sum_const]; ring

/-- Backward induction simultaneously constructs the query trees and verifies
    their average. Neither the trees nor their seed set depend on the comparator. -/
theorem forest (n t : ℕ) : ∃ (α : Type) (_ : Fintype α), Nonempty α ∧
    ∀ (x : X n) (d : ℕ), supp x + t ≤ n → (n * 3 + 1) * t ≤ d →
      ∃ T : α → QTree n 2 d, Good x t T := by
  induction t with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, ?_⟩
    intro x d _ _
    refine ⟨fun _ => idle x d, fun f _ => ?_⟩
    simp [Phi, W, w]
  | succ t ih =>
    obtain ⟨α, inst, ne, ih⟩ := ih
    refine ⟨Fin 16 × α, inferInstance, inferInstance, ?_⟩
    intro x d hx hd
    let k := d - (batch x).card
    have hk : (n * 3 + 1) * t ≤ k := by
      have := batchSize x
      rw [Nat.mul_succ] at hd
      unfold k; omega
    have he : d = k + (batch x).card := by
      have := batchSize x
      rw [Nat.mul_succ] at hd
      unfold k; omega
    choose u v D hu hv hp using (move (x := x) (by omega))
    choose U hU using fun g => ih (u g) k (by rw [hu]; omega) hk
    choose V hV using fun g => ih (v g) k (by rw [hv]; omega) hk
    let next := fun (g : Obj n) (p : Fin 16 × α) => if p.1 ∈ D g then V g p.2 else U g p.2
    rw [he]
    obtain ⟨T, hT⟩ := gather (batch x) k next
    refine ⟨T, fun f hf => ?_⟩
    obtain ⟨g, eq, out⟩ := hT f
    obtain ⟨su, bu⟩ := hU g f hf
    obtain ⟨sv, bv⟩ := hV g f hf
    constructor
    · intro i
      rw [out]; unfold next; split
      · rw [sv, hv]; omega
      · rw [su, hu]; omega
    intro y r hxy hc hr
    obtain ⟨z, z', q, eu, ev, cu, cv, hq, payStep⟩ := hp g f hf eq y t r hxy hc hr
    have hl := mul_le_mul_of_nonneg_left payStep (show (0 : ℝ) ≤ Fintype.card α by positivity)
    have hd0 : (0:ℝ) ≤ 16 - (D g).card := sub_nonneg.mpr (by
      exact_mod_cast (show (D g).card ≤ 16 by simpa using Finset.card_le_univ (D g)))
    have side (i : Fin 16) : (∑ j, f ((T (i,j)).eval f)) =
        if i ∈ D g then (∑ j, f ((V g j).eval f)) else ∑ j, f ((U g j).eval f) := by
      by_cases h : i ∈ D g <;> simp [out,next,h]
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type]
    simp only [side,Nat.cast_ofNat]
    rw [splitSum]
    linarith only [hl, mul_le_mul_of_nonneg_left (bu z q eu cu hq) hd0,
      mul_le_mul_of_nonneg_left (bv z' q ev cv hq) (Nat.cast_nonneg (α := ℝ) (D g).card)]

end
end TwoLabelBudget

open TwoLabelBudget

theorem BR.solution : Boundless.Problems.Curated.KSubmodularBeatHalf.Goal := by
  refine ⟨2, 1/10, 4, 2, le_rfl, by norm_num, ?_⟩
  intro n B hB hn
  obtain ⟨α, inst, ne, run⟩ := forest n B
  let zero : X n := fun _ => 0
  have h0 : supp zero = 0 := by simp [supp, zero]
  have depth : (n * 3 + 1) * B ≤ 4 * (n+1)^2 := by nlinarith
  obtain ⟨T,hT⟩ := run zero _ (by omega) depth
  let e := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α, Fintype.card_pos, fun i => T (e i), ?_⟩
  intro f hf
  obtain ⟨hs,hv⟩ := hT f hf
  refine ⟨fun i => by rw [hs, h0, zero_add], ?_⟩
  intro y hy
  have he : Ext zero y := by simp [Ext, zero]
  have hc : (left zero y).card ≤ B := by simpa [left, zero, supp] using hy
  have hh := hv y B he hc le_rfl
  have hw : W B B = 3/5 := by
    have hb : (0:ℝ) < B := by exact_mod_cast hB
    unfold W w; rw [div_self hb.ne']; norm_num
  have hf0 : f zero = 0 := hf.2.1
  have hn0 : (0:ℝ) < Fintype.card α := by exact_mod_cast (Fintype.card_pos (α := α))
  rw [le_div_iff₀ hn0, Equiv.sum_comp e (fun j => f ((T j).eval f))]
  unfold Phi at hh
  rw [hw, hf0] at hh
  linarith

