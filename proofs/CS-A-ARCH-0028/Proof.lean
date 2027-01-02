import Mathlib.Algebra.BigOperators.Fin
import Boundless.Problems.ReserveLean.W49ArchGlobalTreeVerifier
import Mathlib.Analysis.Real.Sqrt
-- Bin Huang (@benny108), assisted by OpenAI Codex.
namespace Exchange
open BoundlessResearch.Round49.TreeVerifier Finset
variable {m v h k : ℕ}
abbrev Row (k v h : ℕ) := Fin k × Path v h
abbrev Batch (m k v h : ℕ) := Fin m → Row k v h
abbrev Plan (k v h : ℕ) := Fin k → Path v h → ℚ
variable (C : Plan k v h) (s : Batch m k v h → Equiv.Perm (Fin m))

def weight (r : Batch m k v h) := (∏ i, C (r i).1 (r i).2) / (m:ℚ)
def law (t : Fin k) (x : Path v h) :=
  ∑ r, ∑ i, if (r i).1 = t ∧ (r (s r i)).2 = x then weight C r else 0
def total (f : Plan k v h) (r : Batch m k v h) (a : Equiv.Perm (Fin m)) :=
  ∑ i, f (r i).1 (r (a i)).2

theorem evaluate (f : Plan k v h) :
    ∑ t, ∑ x, law C s t x * f t x =
      ∑ r, weight C r * total f r (s r) := by
  unfold law total
  simp_rw [sum_mul]
  have swap {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
      (f : A → B → C → D → ℚ) :
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
    let g : A × B → C × D → ℚ := fun x y => f x.1 x.2 y.1 y.2
    simpa only [Fintype.sum_prod_type,g] using
      (sum_comm (s := univ) (t := univ) (f := g))
  rw [swap]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp [ite_mul,ite_and]

variable {p : List (Fin v) → Distribution v} {q : Distribution k}
theorem baseline (hm : 0 < m) (hc : LosslessCoupling p q C) (f : Plan k v h) :
    ∑ r : Batch m k v h, weight C r * total f r (Equiv.refl _) =
      ∑ t, ∑ x, C t x * f t x := by
  let w := fun a : Row k v h => C a.1 a.2
  have norm : ∑ a, w a = 1 := by
    simp [w,Fintype.sum_prod_type,hc.2.1,q.total]
  have mean (i : Fin m) :
      ∑ r : Batch m k v h, (∏ j, w (r j)) * f (r i).1 (r i).2 =
        ∑ t, ∑ x, C t x * f t x := by
    have g := Fintype.prod_sum (κ := fun _ : Fin m => Row k v h)
      (fun l a => w a * (if i = l then f a.1 a.2 else 1))
    simp only [prod_mul_distrib,prod_ite_eq,mem_univ,ite_true] at g
    rw [← g,prod_eq_single i]
    · simp [w,Fintype.sum_prod_type]
    · intro l _ hl; simp [Ne.symm hl,norm]
    · simp
  simp only [weight,total,Equiv.refl_apply,div_mul_eq_mul_div,mul_sum]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  unfold w at mean
  simp_rw [mean]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem positive (hc : LosslessCoupling p q C) (r : Batch m k v h) : 0 ≤ weight C r :=
  div_nonneg (prod_nonneg fun _ _ => hc.1 _ _) (Nat.cast_nonneg _)

theorem preserve (hm : 0 < m) (hc : LosslessCoupling p q C) :
    LosslessCoupling p q (law C s) := by
  refine ⟨fun t x => sum_nonneg fun r _ => sum_nonneg fun i _ => ?_,?_,?_⟩
  · split
    · exact positive C hc r
    · exact le_rfl
  · intro a
    have e := evaluate C s (fun t _ => if t = a then 1 else 0)
    have b := baseline C hm hc (fun t _ => if t = a then 1 else 0)
    simp only [total] at e b
    have g := e.trans b
    simp [mul_ite] at g
    exact g.trans (hc.2.1 a)
  · intro a
    have e := evaluate C s (fun _ x => if x = a then 1 else 0)
    have b := baseline C hm hc (fun _ x => if x = a then 1 else 0)
    have eq (r : Batch m k v h) :
        total (fun _ x => if x = a then 1 else 0) r (s r) =
        total (fun _ x => if x = a then 1 else 0) r (Equiv.refl _) :=
      Equiv.sum_comp (s r) (fun i => if (r i).2 = a then (1:ℚ) else 0)
    simp_rw [eq] at e
    have g := e.trans b
    simp [mul_ite] at g
    exact g.trans (hc.2.2 a)

def reward (T : Fin k → Tree v) : Plan k v h := fun t x => acceptedLength (T t) x

theorem bestExists (T : Fin k → Tree v) (r : Batch m k v h) :
    ∃ a, ∀ b, total (reward T) r b ≤ total (reward T) r a := by
  classical
  let _ := Fintype.ofInjective (fun a : Equiv.Perm (Fin m) => (a : Fin m → Fin m))
    (fun _ _ e => Equiv.ext (congrFun e))
  obtain ⟨a,_,g⟩ := exists_max_image univ (total (reward T) r) ⟨Equiv.refl _,mem_univ _⟩
  exact ⟨a,fun b => g b (mem_univ _)⟩

noncomputable def best (T : Fin k → Tree v) (r : Batch m k v h) := (bestExists T r).choose

theorem improve (hm : 0 < m) (hc : LosslessCoupling p q C) (T : Fin k → Tree v) :
    LosslessCoupling p q (law C (best (m := m) T)) ∧
    expectedAcceptedLength T C ≤ expectedAcceptedLength T (law C (best (m := m) T)) := by
  refine ⟨preserve C _ hm hc,?_⟩
  change (∑ t, ∑ x, C t x * reward T t x) ≤
    ∑ t, ∑ x, law C (best (m := m) T) t x * reward T t x
  rw [evaluate,← baseline C hm hc]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    ((bestExists T r).choose_spec _) (positive C hc r)

theorem strictGain (hm : 0 < m) (hc : LosslessCoupling p q C) (T : Fin k → Tree v)
    (r : Batch m k v h) (a : Equiv.Perm (Fin m))
    (support : ∀ i, 0 < C (r i).1 (r i).2)
    (gain : total (reward T) r (Equiv.refl _) < total (reward T) r a) :
    expectedAcceptedLength T C < expectedAcceptedLength T (law C (best (m := m) T)) := by
  change (∑ t, ∑ x, C t x * reward T t x) <
    ∑ t, ∑ x, law C (best (m := m) T) t x * reward T t x
  rw [evaluate,← baseline C hm hc]
  apply sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left
    ((bestExists T b).choose_spec _) (positive C hc b))
  exact ⟨r,mem_univ _,mul_lt_mul_of_pos_left
    (gain.trans_le ((bestExists T r).choose_spec a))
    (div_pos (prod_pos fun i _ => support i) (by positivity))⟩

theorem dual (hc : LosslessCoupling p q C) (T : Fin k → Tree v)
    (u : Fin k → ℚ) (z : Path v h → ℚ)
    (cover : ∀ i x, acceptedLength (T i) x ≤ u i + z x) :
    expectedAcceptedLength T C ≤
    (∑ i, q.mass i * u i) + ∑ x, targetMass p x * z x := by
  unfold expectedAcceptedLength
  calc
    _ ≤ ∑ i, ∑ x, C i x * (u i + z x) :=
      sum_le_sum fun i _ => sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (cover i x) (hc.1 i x)
    _ = _ := by
      simp_rw [mul_add,sum_add_distrib,← sum_mul,hc.2.1]
      congr 1
      rw [sum_comm]
      simp_rw [← sum_mul,hc.2.2]

theorem certificate (hm : 0 < m) (hc : LosslessCoupling p q C)
    (T : Fin k → Tree v) (valid : ∀ i, ValidTree h (T i))
    (u : Fin k → ℚ) (z : Path v h → ℚ)
    (cover : ∀ i x, acceptedLength (T i) x ≤ u i + z x) :
    NearOptimalGlobalCoupling T p q
      ((∑ i, q.mass i * u i) + (∑ x, targetMass p x * z x) -
        expectedAcceptedLength T (law C (best (m := m) T))) (law C (best (m := m) T)) := by
  have g := preserve C (best T) hm hc
  refine ⟨valid,sub_nonneg.mpr (dual _ g T u z cover),g,?_⟩
  intro D hd
  rw [add_sub_cancel]
  exact dual D hd T u z cover
end Exchange

namespace Exchange
open Finset BoundlessResearch.Round49.TreeVerifier
variable {m v k h : ℕ} {J : Type} [Fintype J] [DecidableEq J]

def countAt (x : Fin m → J) (j : J) : ℚ :=
  ∑ i, if x i = j then 1 else 0

def missing (x y : Fin m → J) (s : Equiv.Perm (Fin m)) : ℚ :=
  ∑ i, if x i = y (s i) then 0 else 1

omit [Fintype J] in
theorem align (x y : Fin m → J) :
    ∃ s : Equiv.Perm (Fin m), ∀ i l, x i ≠ y (s i) → x i = y (s l) → x l = y (s l) := by
  classical
  let _ := Fintype.ofInjective (fun a : Equiv.Perm (Fin m) => (a : Fin m → Fin m))
    (fun _ _ e => Equiv.ext (congrFun e))
  obtain ⟨s,_,opt⟩ := exists_min_image univ (missing x y) ⟨Equiv.refl _,mem_univ _⟩
  refine ⟨s,?_⟩
  intro i l bad eq
  by_contra ne
  have neq : y (s l) ≠ y (s i) := fun e => bad (eq.trans e)
  let t := (Equiv.swap i l).trans s
  have lt : missing x y t < missing x y s := by
    unfold missing
    apply sum_lt_sum
    · intro a _
      by_cases e : a = i
      · subst a; simp [t,eq,neq]
      by_cases f : a = l
      · subst a; simp [t,ne]; split <;> norm_num
      simp [t,Equiv.swap_apply_of_ne_of_ne e f]
    · exact ⟨i,mem_univ _,by simp [t,eq,neq]⟩
  exact (opt t (mem_univ _)).not_gt lt

theorem discrepancy (x y : Fin m → J) :
    ∃ s : Equiv.Perm (Fin m),
      2 * missing x y s ≤ ∑ j, |countAt x j - countAt y j| := by
  obtain ⟨s,g⟩ := align x y
  let d (j : J) (i : Fin m) : ℚ :=
    (if x i = j then 1 else 0) - (if y (s i) = j then 1 else 0)
  have col (j : J) : ∑ i, |d j i| = |countAt x j - countAt y j| := by
    have e : countAt x j - countAt y j = ∑ i, d j i := by
      unfold countAt d
      rw [sum_sub_distrib,Equiv.sum_comp s (fun i => if y i = j then (1:ℚ) else 0)]
    rw [e]
    by_cases u : ∃ i, x i = j ∧ x i ≠ y (s i)
    · obtain ⟨i,rfl,hi⟩ := u
      have pos (l : Fin m) : 0 ≤ d (x i) l := by
        by_cases z : y (s l) = x i
        · simp [d,g i l hi z.symm,z]
        simp [d,z];split <;> norm_num
      rw [abs_of_nonneg (sum_nonneg fun l _ => pos l)]
      exact sum_congr rfl fun l _ => abs_of_nonneg (pos l)
    push Not at u
    have neg (l : Fin m) : d j l ≤ 0 := by
      by_cases z : x l = j
      · have f := u l z
        simp [d,← f,z]
      simp [d,z];split <;> norm_num
    rw [abs_of_nonpos (sum_nonpos fun l _ => neg l),← sum_neg_distrib]
    exact sum_congr rfl fun l _ => abs_of_nonpos (neg l)
  refine ⟨s,?_⟩
  simp_rw [← col]
  unfold missing
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  by_cases z : x i = y (s i)
  · simp [d,z]
  have b := sum_le_sum_of_subset_of_nonneg
    (subset_univ ({x i,y (s i)} : Finset J)) (fun j _ _ => abs_nonneg (d j i))
  norm_num [d,z,Ne.symm z] at b ⊢
  exact b

omit [Fintype J] [DecidableEq J] in
theorem bounds (T : Tree v) (x : Path v h) :
    0 ≤ acceptedLength T x ∧ acceptedLength T x ≤ h := by
  unfold acceptedLength
  constructor
  · apply sum_nonneg; intro i _; split <;> norm_num
  · calc
      _ ≤ ∑ i : Fin (h+1), if i = 0 then (0:ℚ) else 1 := by
        apply sum_le_sum
        intro i _
        by_cases z : i = 0
        · subst i; simp
        rw [ite_eq_right z]
        split <;> norm_num
      _ = h := by
        rw [← add_sum_erase _ _ (mem_univ 0)]
        have e : (∑ i ∈ univ.erase (0 : Fin (h+1)), if i = 0 then (0:ℚ) else 1) =
            ∑ _i ∈ univ.erase (0 : Fin (h+1)), (1:ℚ) :=
          sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
        rw [e]
        simp

theorem batchGap (T : Fin k → Tree v) (r : Batch m k v h) (a : Fin m → Path v h)
    (label : Path v h → J)
    (same : ∀ t x y, label x = label y → acceptedLength (T t) x = acceptedLength (T t) y) :
    (∑ i, acceptedLength (T (r i).1) (a i)) ≤ total (reward T) r (best T r) +
      h/2 * ∑ j, |countAt (fun i => label (a i)) j - countAt (fun i => label (r i).2) j| := by
  let x := fun i => label (a i)
  let y := fun i => label (r i).2
  obtain ⟨s,g⟩ := discrepancy x y
  have b : (∑ i, acceptedLength (T (r i).1) (a i)) ≤
      total (reward T) r s + h * missing x y s := by
    unfold total missing reward
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split
    · rename_i he
      rw [same _ _ _ he]; simp
    · have u := (bounds (T (r i).1) (a i)).2
      have l := (bounds (T (r i).1) (r (s i)).2).1
      linarith
  refine b.trans (add_le_add ((bestExists T r).choose_spec s) ?_)
  have c := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℚ) h)
  unfold x y at *
  linarith
end Exchange
namespace Exchange
open Finset BoundlessResearch.Round49.TreeVerifier
variable {R : Type} [Fintype R] {m v : ℕ}

def iid (w : R → ℚ) (r : Fin m → R) := ∏ i, w (r i)

theorem factor (w : R → ℚ) (f : Fin m → R → ℚ) :
    ∑ r : Fin m → R, iid w r * ∏ i, f i (r i) =
      ∏ i, ∑ a, w a * f i a := by
  rw [Fintype.prod_sum (κ := fun _ : Fin m => R)]
  simp [iid,prod_mul_distrib]

theorem singleMean (w g : R → ℚ) (hw : ∑ a, w a = 1) (i : Fin m) :
    ∑ r : Fin m → R, iid w r * g (r i) = ∑ a, w a * g a := by
  have h := factor w (fun l : Fin m => fun a => if i = l then g a else 1)
  simp only [prod_ite_eq,mem_univ,ite_true] at h
  rw [h,prod_eq_single i]
  · simp
  · intro l _ hl; simp [Ne.symm hl,hw]
  · simp

theorem zeroCross (w g : R → ℚ) (hg : ∑ a, w a * g a = 0)
    (i k : Fin m) (hik : i ≠ k) :
    ∑ r : Fin m → R, iid w r * (g (r i) * g (r k)) = 0 := by
  have h := factor w (fun l : Fin m => fun a =>
    (if i = l then g a else 1) * (if k = l then g a else 1))
  simp only [prod_mul_distrib,prod_ite_eq,mem_univ,ite_true] at h
  rw [h]
  apply prod_eq_zero (mem_univ i)
  simp [hik.symm,hg]
variable {R S : Type} [Fintype R] [Fintype S] {m : ℕ}

theorem forget [DecidableEq S] (w : R → ℚ) (π : R → S) (p : S → ℚ)
    (marg : ∀ y, ∑ x, (if π x = y then w x else 0) = p y)
    (g : (Fin m → S) → ℚ) :
    ∑ r : Fin m → R, iid w r * g (π ∘ r) = ∑ y, iid p y * g y := by
  classical
  have h (y : Fin m → S) : iid p y =
      ∑ r : Fin m → R, if π ∘ r = y then iid w r else 0 := by
    unfold iid
    simp_rw [← marg]
    rw [Fintype.prod_sum (κ := fun _ : Fin m => R)]
    apply sum_congr rfl
    intro r _
    split
    · rename_i e
      subst y
      simp
    · rename_i e
      obtain ⟨i,hi⟩ := Function.ne_iff.mp e
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp_rw [h,sum_mul]
  rw [sum_comm]
  simp [ite_mul]
end Exchange
namespace Exchange
open Finset
variable {R J : Type} [Fintype R] [Fintype J] [DecidableEq J] {m : ℕ}

omit [Fintype J] [DecidableEq J] in
theorem squareMean (m : ℕ) (w g : R → ℚ) (hw : ∑ a, w a = 1)
    (hg : ∑ a, w a*g a = 0) :
    ∑ r : Fin m → R, iid w r * (∑ i, g (r i))^2 = (m:ℚ)*∑ a, w a*(g a)^2 := by
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  conv => rhs; rw [← mul_sum,← Fintype.card_fin m,← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro i _
  rw [sum_comm,sum_eq_single i]
  · exact singleMean w (fun a => g a * g a) hw i
  · intro k _ h; exact zeroCross w g hg i k (Ne.symm h)
  · simp

theorem fluctuations (m : ℕ) (w : R → ℚ) (x y : R → J)
    (pos : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1)
    (hg : ∀ j, (∑ a, if x a = j then w a else 0) = ∑ a, if y a = j then w a else 0)
    (t : ℚ) (ht : 0 < t) :
    ∑ r : Fin m → R, iid w r * (∑ j, |countAt (x ∘ r) j - countAt (y ∘ r) j|) ≤
      2*m*t + Fintype.card J * (1/(4*t)) := by
  let g (j : J) (a : R) : ℚ := (if x a = j then 1 else 0) - (if y a = j then 1 else 0)
  have zero (j : J) : ∑ a, w a*g j a = 0 := by
    simp [g,mul_sub,mul_ite,sum_sub_distrib,hg]
  have row (a : R) : ∑ j, (g j a)^2 ≤ 2 := by
    calc
      _ ≤ ∑ j, ((if x a = j then (1:ℚ) else 0) + (if y a = j then 1 else 0)) := by
        apply sum_le_sum
        intro j _
        unfold g
        split <;> split <;> norm_num
      _ = 2 := by simp [sum_add_distrib];norm_num
  have norm : ∑ r : Fin m → R, iid w r = 1 := by
    unfold iid
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => R) (fun _ => w)]
    simp [hw]
  have each (j : J) :
      ∑ r : Fin m → R, iid w r * |countAt (x ∘ r) j - countAt (y ∘ r) j| ≤
        t * ((m:ℚ)*∑ a, w a*(g j a)^2) + 1/(4*t) := by
    rw [← squareMean m w _ hw (zero j)]
    have bd (z : ℚ) : |z| ≤ t*z^2 + 1/(4*t) := by
      field_simp
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz];nlinarith [sq_nonneg (2*t*z-1)]
      · rw [abs_of_nonpos hz];nlinarith [sq_nonneg (2*t*z+1)]
    have l := sum_le_sum (s := univ) fun r : Fin m → R =>
      fun _ => mul_le_mul_of_nonneg_left (bd (∑ i, g j (r i)))
        (show 0 ≤ iid w r from prod_nonneg fun i _ => pos _)
    simp only [mul_add,sum_add_distrib] at l
    simp_rw [mul_left_comm (iid w _) t,← mul_sum,← sum_mul,norm,one_mul] at l
    simpa only [g,countAt,Function.comp_apply,sum_sub_distrib] using l
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (fun j _ => each j)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← mul_sum,sum_comm]
  have b := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (row a) (pos a)
  simp_rw [mul_sum,← sum_mul,hw] at b
  have z := mul_le_mul_of_nonneg_left b (show 0 ≤ t*m by positivity)
  linarith
end Exchange

namespace Exchange
open Finset BoundlessResearch.Round49.TreeVerifier
variable {m v h k : ℕ} {J : Type} [Fintype J] [DecidableEq J]
variable {p : List (Fin v) → Distribution v} {q : Distribution k}
abbrev Triple (k v h : ℕ) := Row k v h × Path v h

def glue (q : Distribution k) (C D : Plan k v h) (r : Triple k v h) :=
  C r.1.1 r.1.2 * D r.1.1 r.2 / q.mass r.1.1

omit [Fintype J] [DecidableEq J] in
theorem left (C D : Plan k v h) (hc : LosslessCoupling p q C) (hd : LosslessCoupling p q D)
    (a : Row k v h) : ∑ y, glue q C D (a,y) = C a.1 a.2 := by
  simp only [glue,div_eq_mul_inv,← sum_mul,← mul_sum,hd.2.1]
  by_cases z : q.mass a.1 = 0
  · have l : C a.1 a.2 ≤ q.mass a.1 := by
      rw [← hc.2.1]
      exact single_le_sum (f := C a.1) (fun i _ => hc.1 _ _) (mem_univ _)
    rw [z] at l
    rw [le_antisymm l (hc.1 _ _)]
    simp
  field_simp

omit [Fintype J] [DecidableEq J] in
theorem marginal (C D : Plan k v h) (hc : LosslessCoupling p q C) (hd : LosslessCoupling p q D)
    (f : Row k v h → ℚ) :
    ∑ r, glue q C D r * f r.1 = ∑ a, C a.1 a.2 * f a := by
  rw [Fintype.sum_prod_type]
  simp_rw [← sum_mul,left C D hc hd]

omit [Fintype J] [DecidableEq J] in
theorem reverseMarginal (C D : Plan k v h) (hc : LosslessCoupling p q C)
    (hd : LosslessCoupling p q D) (f : Row k v h → ℚ) :
    ∑ r, glue q C D r * f (r.1.1,r.2) = ∑ a, D a.1 a.2 * f a := by
  rw [← marginal D C hd hc f]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [glue,mul_comm (C i _)]

theorem converge (C : Plan k v h) (hc : LosslessCoupling p q C) (hm : 0 < m)
    (T : Fin k → Tree v) (valid : ∀ i, ValidTree h (T i))
    (label : Path v h → J)
    (same : ∀ i x y, label x = label y → acceptedLength (T i) x = acceptedLength (T i) y)
    (t : ℚ) (ht : 0 < t) :
    NearOptimalGlobalCoupling T p q
      ((h:ℚ)/2 * (2*m*t + Fintype.card J * (1/(4*t))) / m)
      (law C (best (m := m) T)) := by
  refine ⟨valid,by positivity,preserve C _ hm hc,?_⟩
  intro D hd
  let w := glue q C D
  let x : Triple k v h → J := fun a => label a.2
  let y : Triple k v h → J := fun a => label a.1.2
  have pos (a) : 0 ≤ w a := div_nonneg (mul_nonneg (hc.1 _ _) (hd.1 _ _)) (q.nonnegative _)
  have norm : ∑ a, w a = 1 := by
    simpa [w,Fintype.sum_prod_type,hc.2.1,q.total] using marginal C D hc hd (fun _ => 1)
  have eq (j : J) : (∑ a, if x a = j then w a else 0) = ∑ a, if y a = j then w a else 0 := by
    let f : Row k v h → ℚ := fun a => if label a.2 = j then 1 else 0
    have u : ∑ a, D a.1 a.2 * f a = ∑ a, C a.1 a.2 * f a := by
      simp only [Fintype.sum_prod_type,f]
      rw [sum_comm, sum_comm (f := fun i x => C i x * (if label x = j then 1 else 0))]
      apply sum_congr rfl
      intro a _
      by_cases e : label a = j <;> simp [e,hc.2.2,hd.2.2]
    simpa only [x,y,w,f,mul_ite,mul_one,mul_zero] using
      (reverseMarginal C D hc hd f).trans (u.trans (marginal C D hc hd f).symm)
  let pay (r : Batch m k v h) := total (reward T) r (best T r)
  have proj (a : Row k v h) : (∑ b, if b.1 = a then w b else 0) = C a.1 a.2 := by
    simpa [mul_ite,w] using marginal C D hc hd (fun b => if b = a then 1 else 0)
  have out : ∑ r : Fin m → Triple k v h, iid w r * pay (Prod.fst ∘ r) =
      m * expectedAcceptedLength T (law C (best (m := m) T)) := by
    rw [forget w Prod.fst (fun a => C a.1 a.2) proj pay]
    change _ = (m:ℚ) * ∑ i, ∑ a, law C (best (m := m) T) i a * reward T i a
    rw [evaluate,mul_sum]
    apply sum_congr rfl
    intro r _
    unfold pay weight iid
    field_simp
  let gain : Triple k v h → ℚ := fun a => reward T a.1.1 a.2
  have ref : ∑ r : Fin m → Triple k v h, iid w r * (∑ i, gain (r i)) =
      m * expectedAcceptedLength T D := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have e : ∑ a, w a * gain a = expectedAcceptedLength T D := by
      simpa [expectedAcceptedLength,Fintype.sum_prod_type,gain,w,reward] using
        reverseMarginal C D hc hd (fun a => reward T a.1 a.2)
    simp_rw [singleMean w gain norm,e]
    simp
  have b := sum_le_sum (s := univ) fun r : Fin m → Triple k v h => fun _ =>
    mul_le_mul_of_nonneg_left (batchGap T (Prod.fst ∘ r) (fun i => (r i).2) label same)
      (show 0 ≤ iid w r from prod_nonneg fun i _ => pos _)
  simp only [mul_add,sum_add_distrib] at b
  simp_rw [mul_left_comm (iid w _) ((h:ℚ)/2),← mul_sum] at b
  have a := mul_le_mul_of_nonneg_left (fluctuations m w x y pos norm eq t ht)
    (show 0 ≤ (h:ℚ)/2 by positivity)
  unfold gain at ref
  unfold reward at ref
  unfold pay at out
  unfold x y at a
  simp only [Function.comp_apply] at a b
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < m)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : (m:ℚ) ≠ 0)]
  rw [← ref,← out]
  exact b.trans (add_le_add le_rfl a)
end Exchange

open Exchange BoundlessResearch.Round49.TreeVerifier
theorem Exchange.fromPlan {m v h k : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (T : Fin k → Tree v) (valid : ∀ i, ValidTree h (T i))
    (p : List (Fin v) → Distribution v) (q : Distribution k)
    (C : Plan k v h) (hc : LosslessCoupling p q C)
    (label : Path v h → J)
    (same : ∀ i x y, label x = label y → acceptedLength (T i) x = acceptedLength (T i) y)
    (ε : ℚ) (he : 0 < ε) (hm : 0 < m)
    (size : Fintype.card J * ((h:ℚ)+1)^2 ≤ 2*m*ε^2) :
    NearOptimalGlobalCoupling T p q ε (law C (best (m := m) T)) := by
  let t : ℚ := ε/(2*(h+1))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨_,_,loss,bound⟩ := converge C hc hm T valid label same t ht
  refine ⟨valid,he.le,loss,fun D hd => (bound D hd).trans (add_le_add le_rfl ?_)⟩
  calc
    _ ≤ ((h:ℚ)+1)/2 * (2*m*t + Fintype.card J * (1/(4*t))) / m := by
      gcongr
      linarith
    _ ≤ ε := by
      unfold t
      field_simp
      nlinarith

theorem Exchange.totalPath {v : ℕ} (p : List (Fin v) → Distribution v) (h : ℕ) :
    ∑ x : Path v h, targetMass p x = 1 := by
  induction h with
  | zero => simp [targetMass, Path]
  | succ h ih =>
    let e := Fin.snocEquiv (n := h) (fun _ => Fin v)
    have split (a : Fin v) (x : Path v h) :
        targetMass p (e (a,x)) = targetMass p x * (p (List.ofFn x)).mass a := by
      have pre (i : ℕ) (hi : i ≤ h) : tokenPrefix (e (a,x)) i = (List.ofFn x).take i := by
        unfold tokenPrefix
        rw [List.ofFn_succ', List.concat_eq_append]
        simp [e, Fin.snocEquiv, List.take_append_of_le_length (show i ≤ (List.ofFn x).length by simpa)]
      unfold targetMass
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl
        intro i _
        rw [Fin.val_castSucc, pre _ i.isLt.le]
        simp [e, Fin.snocEquiv, tokenPrefix]
      · rw [Fin.val_last, pre _ (le_refl h)]
        simp [e, Fin.snocEquiv, List.take_of_length_le (show (List.ofFn x).length ≤ h by simp)]
    rw [← Equiv.sum_comp e (targetMass p), Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [split, ← Finset.mul_sum, Distribution.total, mul_one]
    exact ih

theorem BR.solution : ∀ (v h k : ℕ) (T : Fin k → Tree v), (∀ i, ValidTree h (T i)) →
    ∀ (p : List (Fin v) → Distribution v) (q : Distribution k) (ε : ℚ), 0 < ε →
      ∃ C : Plan k v h, NearOptimalGlobalCoupling T p q ε C := by
  intro v h k T valid p q ε he
  let C : Plan k v h := fun i x => q.mass i * targetMass p x
  have hc : LosslessCoupling p q C := by
    refine ⟨fun i x => mul_nonneg (q.nonnegative i)
      (Finset.prod_nonneg fun j _ => Distribution.nonnegative _ _),?_,?_⟩
    · intro i
      simp [C, ← Finset.mul_sum, Exchange.totalPath]
    · intro x
      simp [C, ← Finset.sum_mul, q.total]
  let b := (Fintype.card (Path v h) : ℚ) * ((h:ℚ)+1)^2
  let m := ⌈b / (2*ε^2)⌉₊ + 1
  have size : b ≤ 2*(m:ℚ)*ε^2 := by
    have l : b / (2*ε^2) ≤ (m:ℚ) := (Nat.le_ceil _).trans (by unfold m; simp)
    linarith [(div_le_iff₀ (by positivity : 0 < 2*ε^2)).mp l]
  exact ⟨_,Exchange.fromPlan T valid p q C hc id (fun i _ _ eq => congrArg (acceptedLength (T i)) eq)
    ε he (Nat.succ_pos _) size⟩
