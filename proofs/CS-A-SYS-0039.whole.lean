import Boundless.Problems.Curated.DNARandomAccessMonotonicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Finset Boundless.Problems.Curated.DNARandomAccessMonotonicity
namespace BinaryAccess
abbrev K := ZMod 2
abbrev Mat (n : ℕ) := GenMatrix K n 2
variable {n : ℕ} (G : Mat n)

def P (i : Fin 2) := univ.filter fun j => G j i = 0
def Q := univ.filter fun j => G j 0 ≠ 0 ∧ G j 1 ≠ 0
def pick (S : Fin n → Bool) := univ.filter fun j => S j = true

lemma single (S : Fin n → Bool) (x : Fin n) (h : x ∈ pick S) :
    InColumnSpan G S (G x) := by
  refine ⟨fun j => if j = x then 1 else 0, fun r => ?_⟩
  rw [sum_eq_single x]
  · simp [(mem_filter.mp h).2]
  · intro y _ hy; simp [hy]
  · simp

lemma plus (S : Fin n → Bool) {v w : Fin 2 → K}
    (h : InColumnSpan G S v) (k : InColumnSpan G S w) : InColumnSpan G S (v+w) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a+b,fun r => ?_⟩
  rw [Pi.add_apply, ← ha, ← hb, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : S j = true <;> simp [e,add_mul]

lemma missed (S : Fin n → Bool) (i : Fin 2)
    (h : pick S ⊆ P G i ∨ pick S ⊆ Q G) :
    ¬ InColumnSpan G S (stdBasis K i) := by
  rintro ⟨w,hw⟩
  rcases h with hp|hq
  · have e := hw i
    rw [sum_eq_zero] at e
    · simp [stdBasis] at e
    · intro j hj
      split
      · rename_i hs
        rw [(mem_filter.mp (hp (mem_filter.mpr ⟨hj,hs⟩))).2, mul_zero]
      · rfl
  · have e : stdBasis K i 0 = stdBasis K i 1 := by
      rw [← hw, ← hw]
      apply sum_congr rfl
      intro j hj
      by_cases hs : S j = true
      · have m := (mem_filter.mp (hq (mem_filter.mpr ⟨hj,hs⟩))).2
        have one : ∀ x : K, x ≠ 0 → x = 1 := by decide
        rw [one _ m.1,one _ m.2]
      · simp [hs]
    fin_cases i <;> simp [stdBasis] at e

lemma binary (x y : Fin 2 → K) (i : Fin 2) (hx : x i ≠ 0)
    (hy : ¬ (y 0 ≠ 0 ∧ y 1 ≠ 0)) (hn : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    x = stdBasis K i ∨ y = stdBasis K i ∨ x+y = stdBasis K i := by
  have test : ∀ a b c d : K, ∀ j : Fin 2,
      (if j = 0 then a else b) ≠ 0 → ¬ (c ≠ 0 ∧ d ≠ 0) → (c ≠ 0 ∨ d ≠ 0) →
      (a = stdBasis K j 0 ∧ b = stdBasis K j 1) ∨
      (c = stdBasis K j 0 ∧ d = stdBasis K j 1) ∨
      (a+c = stdBasis K j 0 ∧ b+d = stdBasis K j 1) := by
    intro a b c d j
    have cases2 : ∀ x : K, x = 0 ∨ x = 1 := by decide
    rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;>
      rcases cases2 c with rfl|rfl <;> rcases cases2 d with rfl|rfl <;> revert j <;> decide
  have ext2 (v w : Fin 2 → K) (h : v 0 = w 0 ∧ v 1 = w 1) : v = w := by
    funext r; fin_cases r
    · exact h.1
    · exact h.2
  have e : (if i = 0 then x 0 else x 1) ≠ 0 := by fin_cases i <;> simpa using hx
  exact (test _ _ _ _ i e hy hn).imp (ext2 _ _) (Or.imp (ext2 _ _) (ext2 _ _))

def NZ := ∀ j, G j 0 ≠ 0 ∨ G j 1 ≠ 0

lemma converse (nz : NZ G) (S : Fin n → Bool) (i : Fin 2)
    (h : ¬ InColumnSpan G S (stdBasis K i)) : pick S ⊆ P G i ∨ pick S ⊆ Q G := by
  by_contra! hf
  obtain ⟨x,hx,ex⟩ := not_subset.mp hf.1
  obtain ⟨y,hy,ey⟩ := not_subset.mp hf.2
  have a := single G S x hx
  have b := single G S y hy
  simp only [P,Q,mem_filter,mem_univ,true_and] at ex ey
  rcases binary _ _ i ex ey (nz y) with e|e|e
  · exact h (e ▸ a)
  · exact h (e ▸ b)
  · exact h (e ▸ plus G S a b)

lemma counts (i : Fin 2) (s : ℕ) (hs : 0 < s) :
    (P G i).card.choose s + (Q G).card.choose s ≤ badSetCount G i s ∧
    (NZ G → badSetCount G i s = (P G i).card.choose s + (Q G).card.choose s) := by
  classical
  let B := univ.filter fun S : Fin n → Bool =>
    subsetCard S = s ∧ ¬ InColumnSpan G S (stdBasis K i)
  let W := (P G i).powersetCard s ∪ (Q G).powersetCard s
  have inj : Function.Injective (@pick n) := by
    intro S T e
    funext j
    have h : j ∈ pick S ↔ j ∈ pick T := by rw [e]
    simpa [pick] using h
  have size : (B.image pick).card = badSetCount G i s := card_image_of_injective B inj
  have ds : Disjoint ((P G i).powersetCard s) ((Q G).powersetCard s) := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨p,e⟩ := mem_powersetCard.mp ht
    obtain ⟨j,hj⟩ := card_pos.mp (e.symm ▸ hs : 0 < t.card)
    have a := (mem_filter.mp (p hj)).2
    have b := (mem_filter.mp ((mem_powersetCard.mp hu).1 hj)).2
    fin_cases i
    · exact b.1 a
    · exact b.2 a
  have wsize : W.card = (P G i).card.choose s + (Q G).card.choose s := by
    rw [show W = _ from rfl, card_union_of_disjoint ds,card_powersetCard,card_powersetCard]
  have wh (t : Finset (Fin n)) : t ∈ W ↔ t.card = s ∧ (t ⊆ P G i ∨ t ⊆ Q G) := by
    simp only [W,mem_union,mem_powersetCard]; tauto
  have sub : W ⊆ B.image pick := by
    intro t ht
    let S := fun j => decide (j ∈ t)
    have eq : pick S = t := by ext; simp [pick,S]
    obtain ⟨e,h⟩ := (wh t).mp ht
    refine mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,?_,missed G S i (by rw [eq];exact h)⟩,eq⟩
    change (pick S).card = s
    rw [eq,e]
  rw [← wsize,← size]
  refine ⟨card_le_card sub,fun nz => congrArg Finset.card (Subset.antisymm ?_ sub)⟩
  intro t ht
  obtain ⟨S,hS,rfl⟩ := mem_image.mp ht
  have m := (mem_filter.mp hS).2
  exact (wh _).mpr ⟨m.1,converse G nz S i m.2⟩

lemma sizes (i : Fin 2) (h : HasFullRank G) : (P G i).card < n ∧ (Q G).card < n := by
  have e (T : Finset (Fin n)) (ht : ¬ pick (fun _ : Fin n => true) ⊆ T) : T.card < n := by
    have a := card_lt_card (show T ⊂ univ from ⟨subset_univ _,by simpa [pick] using ht⟩)
    simpa using a
  exact ⟨e _ (fun a => missed G _ i (.inl a) (h i)), e _ (fun b => missed G _ i (.inr b) (h i))⟩

lemma chooseEq (m s : ℕ) : natChoose m s = m.choose s := by
  induction m generalizing s with
  | zero => cases s <;> simp [natChoose]
  | succ m ih => cases s <;> simp [natChoose,Nat.choose_succ_succ,ih]

noncomputable def R (a N s : ℕ) : ℝ := (a.choose s : ℝ) / N.choose s

lemma step (a N s : ℕ) (h : s < N) :
    (a - (s:ℝ)) * R a N s = (N - (s:ℝ)) * R a N (s+1) := by
  by_cases hs : s ≤ a
  · have recu (m : ℕ) (hm : s ≤ m) :
        (m.choose (s+1):ℝ) * (s+1:ℝ) = m.choose s * (m-(s:ℝ)) := by
      have h' := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq m s)
      simpa only [Nat.cast_mul,Nat.cast_sub hm,Nat.cast_add,Nat.cast_one] using h'
    have e : 0 < (N.choose s : ℝ) := by exact_mod_cast Nat.choose_pos h.le
    have f : 0 < (N.choose (s+1) : ℝ) := by exact_mod_cast Nat.choose_pos h
    unfold R
    rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff e.ne' f.ne']
    linear_combination (a.choose (s+1) : ℝ) * recu N h.le - (N.choose (s+1) : ℝ) * recu a hs
  · simp [R,Nat.choose_eq_zero_of_lt (show a < s by omega),
        Nat.choose_eq_zero_of_lt (show a < s+1 by omega)]

lemma telescope (a : ℕ) (ha : a < n) :
    (∑ s : Fin (n-1), (a.choose (s.val+1) : ℝ) / natChoose (n-1) (s.val+1)) =
    a / ((n:ℝ) - a) := by
  cases n with
  | zero => omega
  | succ N =>
    simp only [Nat.succ_sub_one,chooseEq]
    change (∑ s : Fin N, R a N (s.val+1)) = _
    rw [Fin.sum_univ_eq_sum_range (fun s => R a N (s+1))]
    have p : (a:ℝ) < N.succ := by exact_mod_cast ha
    apply (eq_div_iff (sub_pos.mpr p).ne').mpr
    let u := fun s : ℕ => (a-(s:ℝ)) * R a N s
    rw [mul_comm, mul_sum]
    calc
      _ = ∑ s ∈ range N, (u s - u (s+1)) := by
        apply sum_congr rfl
        intro s hs
        dsimp only [u]
        rw [step a N s (mem_range.mp hs)]
        push_cast
        ring
      _ = _ := by
        rw [sum_range_sub']
        have z : u N = 0 := by
          rcases Nat.lt_or_eq_of_le (show a ≤ N by omega) with h|h
          · simp [u,R,Nat.choose_eq_zero_of_lt h]
          · simp [u,h]
        rw [z]; simp [u,R]

lemma expected (i : Fin 2) (h : HasFullRank G) :
    let p := (P G i).card
    let q := (Q G).card
    let c := 1 + ((p:ℝ)/(n-p) + (q:ℝ)/(n-q))
    c ≤ expectedSamples G i ∧ (NZ G → expectedSamples G i = c) := by
  dsimp only
  rw [← telescope _ (sizes G i h).1, ← telescope _ (sizes G i h).2, ← sum_add_distrib]
  unfold expectedSamples
  constructor
  · apply add_le_add le_rfl
    apply sum_le_sum
    intro s _
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (counts G i (s.val+1) (Nat.succ_pos _)).1
  · intro nz
    congr 1
    apply sum_congr rfl
    intro s _
    rw [(counts G i (s.val+1) (Nat.succ_pos _)).2 nz,Nat.cast_add,add_div]

noncomputable def cost (n a : ℕ) : ℝ := (a:ℝ)/(n-a) + n/(2*(a:ℝ))

lemma cover : n ≤ (P G 0).card + (P G 1).card + (Q G).card := by
  have h : univ ⊆ P G 0 ∪ P G 1 ∪ Q G := by
    intro j _
    simp only [P,Q,mem_union,mem_filter,mem_univ,true_and]
    tauto
  have a := card_le_card h
  rw [card_univ,Fintype.card_fin] at a
  exact a.trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma lower {t : ℝ} (h : HasFullRank G) (ht : IsMatrixTmax G t) :
    ∃ b : ℕ, 0 < b ∧ b < n ∧ cost n b ≤ t := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, n ≤ 2 * (P G i).card + (Q G).card := by
    have hh := cover G
    by_cases he : (P G 0).card ≤ (P G 1).card
    · exact ⟨1,by omega⟩
    · exact ⟨0,by omega⟩
  obtain ⟨hp,hq⟩ := sizes G i h
  refine ⟨(P G i).card,by omega,hp,le_trans ?_ ((expected G i h).1.trans (ht.1 i))⟩
  have eq : ((Q G).card:ℝ) < n := by exact_mod_cast hq
  have ep : 0 < ((P G i).card:ℝ) := by exact_mod_cast (show 0 < (P G i).card by omega)
  have hd : (n:ℝ) - (Q G).card ≤ 2 * (P G i).card := by
    rw [sub_le_iff_le_add]
    exact_mod_cast hi
  have lt := div_le_div_of_nonneg_left (show (0:ℝ) ≤ n by positivity) (sub_pos.mpr eq) hd
  have iden : (n:ℝ)/(n-(Q G).card:ℝ) = 1 + ((Q G).card:ℝ)/(n-(Q G).card:ℝ) := by
    have pos := sub_pos.mpr eq
    field_simp
    ring
  unfold cost
  linarith

def balanced (n a : ℕ) : Mat n := fun j i =>
  if j.val < a then (if i = 0 then 0 else 1)
  else if j.val < 2*a then (if i = 0 then 1 else 0) else 1

lemma balance (a : ℕ) (ha : 0 < a) (hn : 2*a < n) :
    HasFullRank (balanced n a) ∧ IsMatrixTmax (balanced n a) (cost n a) := by
  let l : Fin n := ⟨a,by omega⟩
  let r : Fin n := ⟨2*a,hn⟩
  have p0 : P (balanced n a) 0 = Iio l := by
    ext j
    simp only [P,mem_filter,mem_univ,true_and,mem_Iio,Fin.lt_def,l,balanced]
    split_ifs <;> norm_num at * <;> omega
  have p1 : P (balanced n a) 1 = Ico l r := by
    ext j
    rw [P,mem_filter,mem_Ico]
    simp only [mem_univ,true_and,Fin.lt_def,Fin.le_def,l,r,balanced]
    split_ifs <;> norm_num at * <;> omega
  have q : Q (balanced n a) = Ici r := by
    ext j
    simp only [Q,mem_filter,mem_univ,true_and,mem_Ici,Fin.le_def,r,balanced]
    split_ifs <;> norm_num at * <;> omega
  have cp (i : Fin 2) : (P (balanced n a) i).card = a := by
    fin_cases i
    · exact p0 ▸ Fin.card_Iio l
    · change (P (balanced n a) 1).card = a
      rw [p1,Fin.card_Ico]
      dsimp [l,r]; omega
  have cq : (Q (balanced n a)).card = n - 2*a := by rw [q,Fin.card_Ici]
  have nz : NZ (balanced n a) := by
    intro j
    unfold balanced
    split_ifs <;> norm_num at *
  have full : HasFullRank (balanced n a) := by
    intro i
    by_contra hf
    have z := converse _ nz _ _ hf
    rcases z with e|e
    · have c := card_le_card e
      rw [cp] at c
      simp [pick] at c
      omega
    · have c := card_le_card e
      rw [cq] at c
      simp [pick] at c
      omega
  have formula (i : Fin 2) : expectedSamples (balanced n a) i = cost n a := by
    rw [(expected _ i full).2 nz,cp,cq,Nat.cast_sub hn.le]
    push_cast
    rw [sub_sub_cancel]
    have pos : 0 < (a:ℝ) := by exact_mod_cast ha
    unfold cost
    have lt : (a:ℝ) < n := by exact_mod_cast (show a < n by omega)
    have pos' := sub_pos.mpr lt
    field_simp
    ring
  exact ⟨full,fun i => (formula i).le,0,formula 0⟩

lemma optimum (h : HasFullRank G) : ∃ t, IsOptimalTmax K n 2 t := by
  classical
  let M := fun A : Mat n => max (expectedSamples A 0) (expectedSamples A 1)
  let U := univ.filter (fun A : Mat n => HasFullRank A)
  obtain ⟨A,ha,hh⟩ := exists_min_image U M ⟨G,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  refine ⟨M A,⟨A,(mem_filter.mp ha).2,?_,?_⟩,?_⟩
  · intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · rcases le_total (expectedSamples A 0) (expectedSamples A 1) with e|e
    · exact ⟨1,(max_eq_right e).symm⟩
    · exact ⟨0,(max_eq_left e).symm⟩
  · intro B hb t ht
    exact (hh B (mem_filter.mpr ⟨mem_univ _,hb⟩)).trans (max_le (ht.1 0) (ht.1 1))

lemma pell (N : ℕ) :
    ∃ n a : ℕ, N < n ∧ 2 ≤ a ∧ 2*a < n ∧
      (-1:ℝ) ≤ (n:ℝ)^2 - 2*n*a - (a:ℝ)^2 ∧ (n:ℝ)^2 - 2*n*a - (a:ℝ)^2 ≤ 1 := by
  induction N with
  | zero => exact ⟨5,2,by norm_num⟩
  | succ N ih =>
    obtain ⟨m,a,hm,ha,hma,lo,hi⟩ := ih
    refine ⟨2*m+a,m,by omega,by omega,by omega,?_⟩
    push_cast
    constructor <;> linarith

lemma gap {a b : ℕ} (ha : 2 ≤ a) (hn : 2*a < n)
    (lo : (-1:ℝ) ≤ (n:ℝ)^2 - 2*n*a - (a:ℝ)^2)
    (hi : (n:ℝ)^2 - 2*n*a - (a:ℝ)^2 ≤ 1)
    (hb : 0 < b) (hbn : b < n+1) : cost n a < cost (n+1) b := by
  have a2 : (2:ℝ) ≤ a := by exact_mod_cast ha
  have u : 2*(a:ℝ) < n := by exact_mod_cast hn
  have pa : 0 < (a:ℝ) := by linarith
  have pn : 0 < (n:ℝ) := by linarith
  have pb : 0 < (b:ℝ) := by exact_mod_cast hb
  have d : 0 < (n:ℝ) - a := by linarith
  have e : 0 < (n:ℝ)+1-b := sub_pos.mpr (by exact_mod_cast hbn)
  let L : ℝ := (n:ℝ)*b-(n+1:ℝ)*a
  let H : ℝ := (a:ℝ)*b+(n:ℝ)*b+(n+1:ℝ)*a-(n:ℝ)*(n+1:ℝ)
  have prod : 0 < L * H := by
    dsimp only [L,H]
    by_cases h : b ≤ a
    · have v : (b:ℝ) ≤ a := by exact_mod_cast h
      have h₁ := mul_le_mul_of_nonneg_left v pn.le
      have h₂ := mul_le_mul_of_nonneg_left v pa.le
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have v : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
      have h₁ := mul_le_mul_of_nonneg_left v pn.le
      have h₂ := mul_le_mul_of_nonneg_left v pa.le
      exact mul_pos (by linarith) (by linarith)
  apply sub_pos.mp
  have diff : cost (n+1) b - cost n a =
      L*H / (2*(a:ℝ)*b*(n-a:ℝ)*(n+1-b:ℝ)) := by
    unfold cost L H
    push_cast
    field_simp
    ring
  rw [diff]
  exact div_pos prod (by positivity)

end BinaryAccess
open BinaryAccess

theorem BR.disproof : ¬ (Boundless.Problems.Curated.DNARandomAccessMonotonicity.Goal) := by
  intro goal
  obtain ⟨N,_,mon⟩ := goal K 2 (by decide)
  obtain ⟨n,a,hN,ha,hn,lo,hi⟩ := pell N
  obtain ⟨full,m⟩ := balance a (by omega) hn
  obtain ⟨t,ht⟩ := optimum _ full
  obtain ⟨s,hs⟩ := optimum _ (balance (n := n+1) a (by omega) (by omega)).1
  obtain ⟨G,hg,hmax⟩ := hs.1
  obtain ⟨b,hb,hbn,bd⟩ := lower G hg hmax
  exact (not_lt_of_ge ((mon n hN).1 t s ht hs))
    (lt_of_le_of_lt (ht.2 _ full _ m) ((gap ha hn lo hi hb hbn).trans_le bd))

theorem BR.solution : ¬ (Boundless.Problems.Curated.DNARandomAccessMonotonicity.Goal) := by
  exact BR.disproof
