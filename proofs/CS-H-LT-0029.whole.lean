import Boundless.Problems.Curated.JaccardConvexCalibrationDimension
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Finset Boundless.Problems.Curated.JaccardConvexCalibrationDimension
noncomputable section
namespace Fold
abbrev Y (s : ℕ) := Fin (2^(s+1))
abbrev I (s : ℕ) := Fin (2^s)
abbrev X (s : ℕ) := I s → ℝ
abbrev K (s : ℕ) := Option (I s × Bool)
variable {s : ℕ}
def left (i : I s) : Y s := ⟨i.val,by rw [pow_succ]; omega⟩
def right (i : I s) : Y s := ⟨2^(s+1)-(i.val+1),by have := Nat.two_pow_pos (s+1); omega⟩
def full (s : ℕ) : Y s := right 0
def tags (a : Y s) := labelSet (s+1) a
def L (a b : Y s) := 1 - jaccard (tags a) (tags b)
theorem mem_tags (a : Y s) (j : Fin (s+1)) :
    j ∈ tags a ↔ a.val.testBit j.val := by
  simp [tags,labelSet,Nat.testBit_eq_decide_div_mod_eq]

theorem complement (i : I s) : tags (right i) = (tags (left i))ᶜ := by
  ext j
  rw [mem_compl,mem_tags,mem_tags]
  have h : i.val < 2^(s+1) := (left i).isLt
  simp [right,left,Nat.testBit_two_pow_sub_succ h,j.isLt]

theorem top : tags (full s) = univ := by
  ext j
  simp [mem_tags,full,right,j.isLt]

theorem pos_left {i : I s} (h : i ≠ 0) : 0 < (tags (left i)).card := by
  apply card_pos.mpr
  have hi : 2^0 ≤ i.val := by
    rw [pow_zero]
    exact Nat.pos_of_ne_zero fun e => h (Fin.ext e)
  obtain ⟨j,_,hj⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hi
  have hl : j < s+1 := by
    by_contra! hn
    have := Nat.testBit_lt_two_pow ((left i).isLt.trans_le (Nat.pow_le_pow_right (by decide) hn))
    change i.val.testBit j = false at this
    simp [this] at hj
  exact ⟨⟨j,hl⟩,(mem_tags _ _).mpr hj⟩

theorem pos_right (i : I s) : 0 < (tags (right i)).card := by
  have h := Nat.testBit_lt_two_pow i.isLt
  apply card_pos.mpr
  refine ⟨⟨s,by omega⟩,?_⟩
  rw [complement,mem_compl,mem_tags]
  simp [left,h]

theorem nonneg (a b : Y s) : 0 ≤ L a b := by
  unfold L jaccard
  split
  · simp
  next h =>
    apply sub_nonneg.mpr
    apply (div_le_one (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h))).mpr
    exact_mod_cast card_le_card (show tags a ∩ tags b ⊆ tags a ∪ tags b from fun _ e => mem_union_left _ (mem_inter.mp e).1)

theorem score (A B : Finset (Fin (s+1))) :
    (B.card : ℝ) * jaccard A B ≤ (A ∩ B).card := by
  unfold jaccard
  split
  next h =>
    have z : B = ∅ := by
      have t : B ⊆ A ∪ B := subset_union_right
      rw [h] at t
      exact subset_empty.mp t
    simp [z]
  next h =>
    rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)), mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (show B ⊆ A ∪ B from subset_union_right)) (by positivity)

theorem slope (a : Y s) (i : I s) :
    0 ≤ (tags (left i)).card * (L a (left i) - L a (full s)) +
      (tags (right i)).card * (L a (right i) - L a (full s)) := by
  let A := tags a
  let B := tags (left i)
  have ht : ((s:ℝ)+1) * jaccard A (univ : Finset (Fin (s+1))) = A.card := by
    simp [jaccard,univ_nonempty.ne_empty]
    field_simp
  have hs : (B.card : ℝ) + (Bᶜ.card : ℝ) = s+1 := by
    exact_mod_cast (by simp : B.card + Bᶜ.card = s+1)
  have hi : ((A ∩ B).card : ℝ) + ((A ∩ Bᶜ).card : ℝ) = A.card := by
    exact_mod_cast (by rw [← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter] :
      (A ∩ B).card + (A ∩ Bᶜ).card = A.card)
  rw [← hs] at ht
  simp only [L,top,complement]
  dsimp [A,B] at *
  linarith only [ht,hi,score (tags a) (tags (left i)),score (tags a) (tags (left i))ᶜ]

def a (i : I s) : ℝ := if i = 0 then 1 else (tags (left i)).card
def b (i : I s) : ℝ := (tags (right i)).card
theorem ap (i : I s) : 0 < a i := by
  unfold a
  split
  · exact zero_lt_one
  next h => exact_mod_cast pos_left h

theorem bp (i : I s) : 0 < b i := by
  unfold b
  exact_mod_cast pos_right i

def mix (A B : I s → ℝ) (u : X s) :=
  ∑ i, (max (u i) 0 * a i * A i + max (-u i) 0 * b i * B i)
def mass (u : X s) := mix (fun _ => 1) (fun _ => 1) u
def C (u : X s) := 0 ≤ u 0 ∧ mass u ≤ 1

theorem bend (A B : I s → ℝ) (h : ∀ i, i ≠ 0 → 0 ≤ a i*A i + b i*B i)
    (u v : X s) (t : ℝ) (hu : C u) (hv : C v) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    mix A B (fun i => t*u i + (1-t)*v i) ≤ t*mix A B u + (1-t)*mix A B v := by
  unfold mix
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have ht₀ := sub_nonneg.mpr ht'
  have n (x : ℝ) : max (-x) 0 = max x 0 - x := by
    simp only [max_def]
    split_ifs <;> linarith
  simp only [n]
  have e : max (t*u i + (1-t)*v i) 0 ≤ t*max (u i) 0 + (1-t)*max (v i) 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₀))
      (add_nonneg (mul_nonneg ht (le_max_right _ _)) (mul_nonneg ht₀ (le_max_right _ _)))
  by_cases hi : i = 0
  · subst i
    rw [max_eq_left (add_nonneg (mul_nonneg ht hu.1) (mul_nonneg ht₀ hv.1)),
      max_eq_left hu.1,max_eq_left hv.1]
    exact le_of_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_right e (h i hi)]

theorem convex : ConvexSet (2^s) (C (s := s)) := by
  intro u v t hu hv ht ht'
  have h := sub_nonneg.mpr ht'
  refine ⟨add_nonneg (mul_nonneg ht hu.1) (mul_nonneg h hv.1), ?_⟩
  have z : ∀ i : I s, i ≠ 0 → 0 ≤ a i * 1 + b i * 1 :=
    fun i _ => by simpa using (add_nonneg (ap i).le (bp i).le)
  refine (bend (fun _ => 1) (fun _ => 1) z u v t hu hv ht ht').trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left hu.2 ht)
    (mul_le_mul_of_nonneg_left hv.2 h)).trans (by linarith)

def w (u : X s) : K s → ℝ
  | none => 1 - mass u
  | some (i,true) => max (u i) 0 * a i
  | some (i,false) => max (-u i) 0 * b i
def output : K s → Y s
  | none => full s
  | some (i,true) => left i
  | some (i,false) => right i

def loss (z : Y s) (u : X s) := ∑ k, w u k * L z (output k)

theorem positive {u : X s} (h : C u) (k : K s) : 0 ≤ w u k := by
  rcases k with _|⟨i,_|_⟩
  · exact sub_nonneg.mpr h.2
  · exact mul_nonneg (le_max_right _ _) (bp i).le
  · exact mul_nonneg (le_max_right _ _) (ap i).le

theorem total (u : X s) : ∑ k, w u k = 1 := by
  simp only [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,w,mass,mix,mul_one]
  ring

theorem form (z : Y s) (u : X s) :
    loss z u = L z (full s) +
      mix (fun i => L z (left i) - L z (full s)) (fun i => L z (right i) - L z (full s)) u := by
  simp only [loss,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,w,output,mass,mix,
    mul_one,sub_mul,one_mul,mul_sub,add_mul,sum_mul,sum_add_distrib,sum_sub_distrib]
  ring

theorem convexLoss (z : Y s) : ConvexOn' (2^s) C (loss z) := by
  intro u v t hu hv ht ht'
  have c := bend (fun i => L z (left i) - L z (full s))
    (fun i => L z (right i) - L z (full s))
    (fun i hi => by simpa [a,b,hi] using slope z i) u v t hu hv ht ht'
  simp only [form]
  linarith only [c]

def spike (i : I s) (t : ℝ) : X s := fun j => if j = i then t else 0

theorem single (A B : I s → ℝ) (i : I s) (t : ℝ) :
    mix A B (spike i t) = max t 0 * a i * A i + max (-t) 0 * b i * B i := by
  unfold mix
  rw [sum_eq_single i]
  · simp [spike]
  · intro j _ h
    simp [spike,h]
  · simp

theorem origin : C (fun _ : I s => 0) := by simp [C,mass,mix]

theorem vertex (y : Y s) : ∃ u : X s, C u ∧ ∀ z, loss z u = L z y := by
  by_cases h : y.val < 2^s
  · let i : I s := ⟨y.val,h⟩
    have hi : left i = y := Fin.ext rfl
    have ha := inv_pos.mpr (ap i)
    refine ⟨spike i (a i)⁻¹, ⟨?_,?_⟩,?_⟩
    · simp only [spike]
      split
      · exact ha.le
      · exact le_rfl
    · simp [mass,single,max_eq_left ha.le,max_eq_right (neg_nonpos.mpr ha.le),
        inv_mul_cancel₀ (ap i).ne']
    · intro z
      rw [form,single,max_eq_left ha.le,max_eq_right (neg_nonpos.mpr ha.le),
        inv_mul_cancel₀ (ap i).ne',hi]
      ring
  let i : I s := ⟨2^(s+1)-(y.val+1),by have := pow_succ (2:ℕ) s; have := Nat.two_pow_pos s; omega⟩
  have hi : right i = y := by
    apply Fin.ext
    dsimp [right,i]
    omega
  by_cases h₀ : i = 0
  · rw [h₀] at hi
    refine ⟨_, origin, fun z => ?_⟩
    rw [← hi,form]
    simp [mix,full]
  have hb := inv_pos.mpr (bp i)
  refine ⟨spike i (-(b i)⁻¹), ⟨?_,?_⟩,?_⟩
  · simp [spike,Ne.symm h₀]
  · simp [mass,single,max_eq_right (neg_nonpos.mpr hb.le),max_eq_left hb.le,
      inv_mul_cancel₀ (bp i).ne']
  · intro z
    rw [form,single,neg_neg,max_eq_left hb.le,max_eq_right (neg_nonpos.mpr hb.le),
      inv_mul_cancel₀ (bp i).ne',hi]
    ring

def pick (u : X s) := (exists_max_image univ (w u) univ_nonempty).choose

theorem heavy (u : X s) : 1 / (Fintype.card (K s) : ℝ) ≤ w u (pick u) := by
  have le : ∑ k, w u k ≤ ∑ _k : K s, w u (pick u) :=
    sum_le_sum (exists_max_image univ (w u) univ_nonempty).choose_spec.2
  rw [total, sum_const, card_univ, nsmul_eq_mul, mul_comm] at le
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := K s))).mpr le

theorem excess (p : Y s → ℝ) (u : X s) (r : ℝ) :
    (∑ z, p z * loss z u) - r = ∑ k, w u k * (expLoss (s+1) p (output k) - r) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, total, one_mul]
  congr 1
  change (∑ z, p z * ∑ k, w u k * L z (output k)) = ∑ k, w u k * ∑ z, p z * L z (output k)
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem calibrated (s : ℕ) : Calibrated (s+1) (2^s) := by
  refine ⟨C, loss, fun u => output (pick u), ⟨_, origin⟩, convex, convexLoss, ?_, ?_⟩
  · intro z u h
    exact sum_nonneg fun k _ => mul_nonneg (positive h k) (nonneg z _)
  intro p _
  let R : Y s → ℝ := expLoss (s+1) p
  obtain ⟨j, _, hj⟩ := exists_min_image univ R univ_nonempty
  have best (i) : R j ≤ R i := hj i (mem_univ i)
  let gap (i) := if R j < R i then R i - R j else (1 : ℝ)
  obtain ⟨q, _, hq⟩ := exists_min_image univ gap univ_nonempty
  have good : 0 < gap q := by
    unfold gap
    split
    · exact sub_pos.mpr ‹_›
    · exact zero_lt_one
  refine ⟨1 / (Fintype.card (K s):ℝ) * gap q, mul_pos (div_pos zero_lt_one (by exact_mod_cast Fintype.card_pos (α := K s))) good, ?_⟩
  intro u hu bad
  have worse : R j < R (output (pick u)) := by
    apply lt_of_not_ge
    exact fun he => bad (fun i => le_trans he (best i))
  have diff := hq (output (pick u)) (mem_univ _)
  rw [show gap (output (pick u)) = R (output (pick u)) - R j from ite_eq_left worse] at diff
  obtain ⟨v,hv,ev⟩ := vertex j
  refine ⟨v, hv, ?_⟩
  simp only [ev]
  rw [add_comm, ← le_sub_iff_add_le]
  refine le_trans ?_ (excess p u (R j)).symm.le
  exact (mul_le_mul (heavy u) diff good.le (positive hu _)).trans
    (single_le_sum (f := fun k => w u k * (R (output k) - R j))
      (fun k _ => mul_nonneg (positive hu k) (sub_nonneg.mpr (best _))) (mem_univ _))

theorem exactUpper : Boundless.Problems.Curated.JaccardConvexCalibrationDimension.LowerTight := by
  rintro (_|s) hs
  · omega
  · exact calibrated s

end Fold

theorem BR.solution : ¬ (Boundless.Problems.Curated.JaccardConvexCalibrationDimension.Goal) := by
  intro h
  exact h 2 (by decide) (Fold.exactUpper 2 (by decide))
