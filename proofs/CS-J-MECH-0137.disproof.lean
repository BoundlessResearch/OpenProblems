import Boundless.Problems.Curated.IsThereADeterministicTruthfulEf1AndPareto
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

section

namespace BivaluedMatroidRigidity

abbrev Report (m : ℕ) : Type := Fin m → Bool

abbrev Profile (n m : ℕ) : Type := Fin n → Report m

abbrev Alloc (n m : ℕ) : Type := Fin m → Fin n

variable {n m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def share (A : Alloc n m) (i : Fin n) : Finset (Fin m) := Finset.univ.filter fun g => A g = i

def worth (q p : K) (r : Report m) (g : Fin m) : K := if r g then p else q

def utility (q p : K) (r : Report m) (S : Finset (Fin m)) : K := ∑ g ∈ S, worth q p r g

def Truthful (q p : K) (M : Profile n m → Alloc n m) : Prop :=
  ∀ (P : Profile n m) (i : Fin n) (r : Report m),
    utility q p (P i) (share (M (Function.update P i r)) i) ≤ utility q p (P i) (share (M P) i)

def EF1 (q p : K) (P : Profile n m) (A : Alloc n m) : Prop :=
  ∀ i j : Fin n, ∃ S ⊆ share A j, S.card ≤ 1 ∧
    utility q p (P i) (share A j \ S) ≤ utility q p (P i) (share A i)

def ParetoOptimal (q p : K) (P : Profile n m) (A : Alloc n m) : Prop :=
  ¬ ∃ B : Alloc n m,
    (∀ i, utility q p (P i) (share A i) ≤ utility q p (P i) (share B i)) ∧
      ∃ i, utility q p (P i) (share A i) < utility q p (P i) (share B i)

def Admissible (q p : K) (M : Profile n m → Alloc n m) : Prop :=
  Truthful q p M ∧ (∀ P, EF1 q p P (M P)) ∧ ∀ P, ParetoOptimal q p P (M P)

def highSet (r : Report m) : Finset (Fin m) := Finset.univ.filter fun g => r g = true

def highCount (r : Report m) (S : Finset (Fin m)) : ℕ := (highSet r ∩ S).card

def SameSize (A B : Alloc n m) : Prop := ∀ i, (share B i).card = (share A i).card

def OwnSizeHighMax (P : Profile n m) (A : Alloc n m) : Prop :=
  ∀ B : Alloc n m, SameSize A B →
    ∑ i, highCount (P i) (share B i) ≤ ∑ i, highCount (P i) (share A i)

def bundleReport (A : Alloc n m) (i : Fin n) : Report m := fun g => decide (A g = i)

def Balanced (M : Profile n m → Alloc n m) : Prop :=
  ∀ P i j, (share (M P) j).card ≤ (share (M P) i).card + 1

end BivaluedMatroidRigidity

end

section

open Finset

namespace BivaluedMatroidRigidity

section Hits

variable {G : Type} [DecidableEq G]

def hits (A X : Finset G) : ℕ := (A ∩ X).card

theorem hits_le (A X : Finset G) : hits A X ≤ X.card := card_le_card inter_subset_right

theorem hits_eq {A X : Finset G} : hits A X = X.card ↔ X ⊆ A := by
  unfold hits
  rw [← inter_eq_right]
  exact ⟨eq_of_subset_of_card_le inter_subset_right ∘ ge_of_eq, congrArg card⟩

end Hits

variable {n m : ℕ}

@[simp] theorem mem_share {A : Alloc n m} {i : Fin n} {g : Fin m} : g ∈ share A i ↔ A g = i := by
  simp [share]

@[simp] theorem mem_highSet {r : Report m} {g : Fin m} : g ∈ highSet r ↔ r g = true := by
  simp [highSet]

theorem highCount_eq_hits (r : Report m) (S : Finset (Fin m)) :
    highCount r S = hits (highSet r) S := rfl

theorem highCount_eq_filter (r : Report m) (S : Finset (Fin m)) :
    highCount r S = (S.filter fun g => r g = true).card := by
  unfold highCount
  congr 1
  ext g
  simp [and_comm]

theorem highCount_eq_sum (R : Type*) [AddCommMonoidWithOne R] (r : Report m)
    (S : Finset (Fin m)) : (highCount r S : R) = ∑ g ∈ S, if r g = true then 1 else 0 := by
  rw [highCount_eq_filter, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun g _ => ?_
  split <;> simp

theorem highCount_eq_sum_nat (r : Report m) (S : Finset (Fin m)) :
    highCount r S = ∑ g ∈ S, if r g = true then 1 else 0 := by
  rw [highCount_eq_filter, card_filter]

section Field

variable {K : Type*} [Field K]

theorem utility_eq (q p : K) (r : Report m) (S : Finset (Fin m)) :
    utility q p r S = q * S.card + (p - q) * highCount r S := by
  have e : ∀ g, worth q p r g = q + (p - q) * (if r g = true then 1 else 0) := by
    intro g
    cases h : r g <;> simp [worth, h]
  unfold utility
  rw [highCount_eq_sum K r S, mul_sum]
  simp_rw [e]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm]

theorem utility_erase (q p : K) (r : Report m) {S : Finset (Fin m)} {g : Fin m} (h : g ∈ S) :
    utility q p r (S \ {g}) = utility q p r S - worth q p r g := by
  have e := sum_sdiff (f := worth q p r) (singleton_subset_iff.mpr h)
  rw [sum_singleton] at e
  unfold utility
  linear_combination e

end Field

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in

omit [Field K] [IsStrictOrderedRing K] in

theorem worth_le {q p : K} (hp : q ≤ p) (r : Report m) (g : Fin m) : worth q p r g ≤ p := by
  unfold worth
  split
  · exact le_rfl
  · exact hp

theorem utility_le_of_small {q p : K} (hq : 0 ≤ q) (hp : q ≤ p) (r : Report m)
    {S T : Finset (Fin m)} (sub : S ⊆ T) (small : S.card ≤ 1) :
    utility q p r T ≤ utility q p r (T \ S) + p := by
  have e := sum_sdiff (f := worth q p r) sub
  have b : (∑ g ∈ S, worth q p r g) ≤ p := by
    refine (sum_le_card_nsmul S _ p fun g _ => worth_le hp r g).trans ?_
    rw [nsmul_eq_mul]
    have c : (S.card : K) ≤ 1 := by exact_mod_cast small
    exact (mul_le_mul_of_nonneg_right c (hq.trans hp)).trans_eq (one_mul p)
  unfold utility
  linarith only [e, b]

end Ordered

theorem size_total (A : Alloc n m) : (∑ i, (share A i).card) = m := by
  simp only [share, card_filter]
  rw [sum_comm]
  simp

theorem total_two (A : Alloc 2 m) (i j : Fin 2) (ne : i ≠ j) :
    (share A i).card + (share A j).card = m := by
  have h := size_total (A := A)
  rw [Fin.sum_univ_two] at h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rwa [show j = 1 by omega]
  rw [show j = 0 by omega, Nat.add_comm]
  exact h

theorem share_injective {A B : Alloc 2 m} {i : Fin 2} (e : share A i = share B i) : A = B := by
  funext g
  have t := Finset.ext_iff.mp e g
  simp only [mem_share] at t
  omega

theorem sum_share {R : Type*} [AddCommMonoid R] (A : Alloc n m) (f : Fin n → Fin m → R) :
    (∑ i, ∑ g ∈ share A i, f i g) = ∑ g, f (A g) g := by
  rw [← sum_fiberwise univ A (fun g => f (A g) g)]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun g hg => ?_
  rw [mem_share.mp hg]

end BivaluedMatroidRigidity

end

section

open Finset

namespace BivaluedMatroidRigidity

variable {n m : ℕ} {P : Profile n m} {A B : Alloc n m}

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def HasCut (P : Profile n m) (A : Alloc n m) : Prop :=
  ∃ (W : Fin m → Prop) (S : Fin n → Prop),
    (∀ g, ¬ W g → P (A g) g = true) ∧
    (∀ g i, W g → P i g = true → S i) ∧
    (∀ g, S (A g) → W g ∧ P (A g) g = true)

def Stable (P : Profile n m) (A : Alloc n m) : Prop :=
  ∀ C : Alloc n m, SameSize A C →
    (∀ i, highCount (P i) (share A i) ≤ highCount (P i) (share C i)) →
    ∀ i, highCount (P i) (share C i) ≤ highCount (P i) (share A i)

private def EqualCounts (P : Profile n m) (A B : Alloc n m) : Prop :=
  ∀ i, (share B i).card = (share A i).card ∧
    highCount (P i) (share B i) = highCount (P i) (share A i)

def swapAt (B : Alloc n m) (g t : Fin m) : Alloc n m :=
  fun x => if x = g then B t else if x = t then B g else B x

theorem sum_share_swapAt {R : Type*} [CommRing R] (f : Fin m → R) (B : Alloc n m)
    {g t : Fin m} (h : g ≠ t) (i : Fin n) :
    (∑ x ∈ share (swapAt B g t) i, f x) - (∑ x ∈ share B i, f x) =
      (if B g = i then f t - f g else 0) + (if B t = i then f g - f t else 0) := by
  unfold share
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  let d := fun x => (if swapAt B g t x = i then f x else 0) - (if B x = i then f x else 0)
  have he : (∑ x, d x) = ∑ x ∈ ({g, t} : Finset (Fin m)), d x := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    simp only [mem_insert, mem_singleton, not_or] at hx
    simp [d, swapAt, hx.1, hx.2]
  change (∑ x, d x) = _
  rw [he, sum_pair h]
  by_cases a : B g = i <;> by_cases b : B t = i <;>
    simp [d, swapAt, h.symm, a, b] <;> ring

theorem card_share_swapAt (B : Alloc n m) {g t : Fin m} (h : g ≠ t) (i : Fin n) :
    (share (swapAt B g t) i).card = (share B i).card := by
  have e := sum_share_swapAt (fun _ => (1 : ℤ)) B h i
  simp only [sum_const, sub_self, ite_self, add_zero, nsmul_eq_mul, mul_one] at e
  exact_mod_cast sub_eq_zero.mp e

theorem highCount_share_swapAt (v : Report m) (B : Alloc n m) {g t : Fin m} (h : g ≠ t)
    (i : Fin n) :
    (highCount v (share (swapAt B g t) i) : ℤ) - highCount v (share B i) =
      (if B g = i then (if v t = true then 1 else 0) - (if v g = true then 1 else 0) else 0) +
      (if B t = i then (if v g = true then 1 else 0) - (if v t = true then 1 else 0) else 0) := by
  rw [highCount_eq_sum ℤ, highCount_eq_sum ℤ]
  exact sum_share_swapAt (fun x => if v x = true then (1 : ℤ) else 0) B h i

private theorem moveLow (hs : Stable P A) (hb : EqualCounts P A B) {g t : Fin m}
    (hg : P (B g) g = false) (ht : P (B t) g = true) :
    P (B t) t = true ∧ P (B g) t = false ∧ EqualCounts P A (swapAt B g t) := by
  have hn : B g ≠ B t := by
    intro e
    rw [e, ht] at hg
    contradiction
  have hgt : g ≠ t := fun e => hn (congrArg B e)
  have hsize : SameSize A (swapAt B g t) := fun i => by
    rw [card_share_swapAt B hgt, (hb i).1]
  have hweak : ∀ i, highCount (P i) (share A i) ≤
      highCount (P i) (share (swapAt B g t) i) := by
    intro i
    have d := highCount_share_swapAt (P i) B hgt i
    have nn : (0 : ℤ) ≤ (highCount (P i) (share (swapAt B g t) i) : ℤ) -
        highCount (P i) (share B i) := by
      rw [d]
      by_cases a : B g = i
      · subst a
        cases e : P (B g) t <;> simp [hn.symm, hg]
      by_cases b : B t = i
      · subst b
        cases e : P (B t) t <;> simp [hn, ht]
      simp [a, b]
    have := (hb i).2
    omega
  have he (i : Fin n) : highCount (P i) (share (swapAt B g t) i) =
      highCount (P i) (share B i) := by
    rw [(hb i).2]
    exact le_antisymm (hs _ hsize hweak i) (hweak i)
  have low : P (B g) t = false := by
    have d := highCount_share_swapAt (P (B g)) B hgt (B g)
    rw [he, sub_self] at d
    cases h : P (B g) t
    · rfl
    · simp [h, hn.symm, hg] at d
  have high : P (B t) t = true := by
    have d := highCount_share_swapAt (P (B t)) B hgt (B t)
    rw [he, sub_self] at d
    cases h : P (B t) t
    · simp [h, hn, ht] at d
    · rfl
  exact ⟨high, low, fun i => ⟨(card_share_swapAt B hgt i).trans (hb i).1, (he i).trans (hb i).2⟩⟩

private def Supports (P : Profile n m) (A : Alloc n m) (W : Fin m → Prop) : Prop :=
  ∀ g, W g → ∃ B : Alloc n m, EqualCounts P A B ∧
    (∀ t, ¬ W t → B t = A t) ∧ P (B g) g = false

private theorem stableCut (hs : Stable P A) : HasCut P A := by
  classical
  let W := fun g => ∃ U : Fin m → Prop, Supports P A U ∧ U g
  let S := fun i => ∃ g, W g ∧ P i g = true
  have hW : Supports P A W := by
    rintro g ⟨U, hu, hg⟩
    obtain ⟨B, hb, ho, hl⟩ := hu g hg
    exact ⟨B, hb, fun t ht => ho t fun h => ht ⟨U, hu, h⟩, hl⟩
  refine ⟨W, S, ?_, fun g _ hw hv => ⟨g, hw, hv⟩, ?_⟩
  · intro g hg
    cases e : P (A g) g with
    | true => rfl
    | false =>
      exfalso
      refine hg ⟨fun x => x = g, ?_, rfl⟩
      rintro _ rfl
      exact ⟨A, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, e⟩
  · rintro t ⟨g, hw, hv⟩
    obtain ⟨B, hb, ho, hl⟩ := hW g hw
    constructor
    · by_contra hnt
      have ht : P (B t) g = true := by rw [ho t hnt, hv]
      obtain ⟨_, htlow, heq⟩ := moveLow hs hb hl ht
      refine hnt ⟨fun x => W x ∨ x = t, ?_, Or.inr rfl⟩
      rintro x (hx | hxt)
      · obtain ⟨C, hc, he, hlow⟩ := hW x hx
        exact ⟨C, hc, fun y h => he y fun e => h (Or.inl e), hlow⟩
      · subst x
        refine ⟨swapAt B g t, heq, ?_, ?_⟩
        · intro y hy
          have yg : y ≠ g := by
            rintro rfl
            exact hy (Or.inl hw)
          have yt : y ≠ t := fun h => hy (Or.inr h)
          simp [swapAt, yg, yt, ho y fun h => hy (Or.inl h)]
        · have tg : t ≠ g := by
            rintro rfl
            contradiction
          simp [swapAt, tg, htlow]
    · have allHigh : highCount (P (A t)) (share B (A t)) = (share B (A t)).card := by
        rw [highCount_eq_hits, hits_eq]
        intro x hx
        have h := (moveLow hs hb hl (show P (B x) g = true by rw [mem_share.mp hx, hv])).1
        rw [mem_share.mp hx] at h
        exact mem_highSet.mpr h
      rw [(hb (A t)).2, (hb (A t)).1, highCount_eq_hits, hits_eq] at allHigh
      exact mem_highSet.mp (allHigh (mem_share.mpr rfl))

private theorem stable_of_pareto {q p : K} (hp : q < p) (h : ParetoOptimal q p P A) :
    Stable P A := by
  intro C hc hw i
  by_contra! hi
  have gap : 0 < p - q := sub_pos.mpr hp
  refine h ⟨C, fun j => ?_, i, ?_⟩
  · rw [utility_eq, utility_eq, hc j]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hw j)) gap.le) _
  · rw [utility_eq, utility_eq, hc i]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hi) gap) _

private theorem stable_of_highMax (h : OwnSizeHighMax P A) : Stable P A := by
  intro C hc hw i
  by_contra! hi
  exact (not_lt_of_ge (h C hc)) (sum_lt_sum (fun j _ => hw j) ⟨i, mem_univ _, hi⟩)

omit [LinearOrder K] [IsStrictOrderedRing K] in

theorem sum_weighted_utility (P : Profile n m) (A : Alloc n m) (q p : K) (w : Fin n → K) :
    (∑ i, w i * utility q p (P i) (share A i)) = ∑ g, w (A g) * worth q p (P (A g)) g := by
  unfold utility
  simp_rw [mul_sum]
  exact sum_share A fun i g => w i * worth q p (P i) g

private theorem pareto_of_cut {q p : K} (hq : 0 < q) (hp : q < p) (h : HasCut P A) :
    ParetoOptimal q p P A := by
  classical
  obtain ⟨W, S, outside, inside, sat⟩ := h
  let w : Fin n → K := fun i => if S i then q else p
  have pos (i : Fin n) : 0 < w i := by
    unfold w
    split <;> linarith
  have best (g : Fin m) (i : Fin n) :
      w i * worth q p (P i) g ≤ w (A g) * worth q p (P (A g)) g := by
    have vi : worth q p (P i) g ≤ p := worth_le hp.le _ _
    have wi : w i ≤ p := by
      unfold w
      split <;> linarith
    by_cases hw : W g
    · have bound : w i * worth q p (P i) g ≤ q * p := by
        cases e : P i g with
        | true => simp [w, worth, e, inside g i hw e]
        | false => simpa [worth, e, mul_comm] using mul_le_mul_of_nonneg_right wi hq.le
      apply bound.trans
      by_cases hs : S (A g)
      · simp [w, hs, worth, (sat g hs).2]
      · have hl : P (A g) g = false :=
          Bool.eq_false_iff.mpr fun e => hs (inside g _ hw e)
        simp [w, hs, worth, hl, mul_comm]
    · have hs : ¬ S (A g) := fun e => hw (sat g e).1
      have own : w (A g) * worth q p (P (A g)) g = p * p := by
        simp [w, hs, worth, outside g hw]
      rw [own]
      exact (mul_le_mul_of_nonneg_left vi (pos i).le).trans
        (mul_le_mul_of_nonneg_right wi (hq.trans hp).le)
  rintro ⟨C, hw, i, hi⟩
  have ht : (∑ j, w j * utility q p (P j) (share A j)) <
      ∑ j, w j * utility q p (P j) (share C j) :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hw j) (pos j).le)
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left hi (pos i)⟩
  rw [sum_weighted_utility, sum_weighted_utility] at ht
  exact (not_lt_of_ge (sum_le_sum fun g _ => best g (C g))) ht

private theorem sum_highCount (P : Profile n m) (A : Alloc n m) :
    (∑ i, highCount (P i) (share A i)) = ∑ g, if P (A g) g = true then 1 else 0 := by
  have h := sum_share A fun i g => if P i g = true then (1 : ℕ) else 0
  rw [← h]
  exact sum_congr rfl fun i _ => highCount_eq_sum_nat (P i) (share A i)

private theorem highMax_of_cut (h : HasCut P A) : OwnSizeHighMax P A := by
  classical
  obtain ⟨W, S, outside, inside, sat⟩ := h
  let w : Fin n → ℕ := fun i => if S i then 0 else 1
  let v := fun (i : Fin n) (g : Fin m) => if P i g = true then (1 : ℕ) else 0
  have best (g : Fin m) (i : Fin n) : v i g + w i ≤ v (A g) g + w (A g) := by
    by_cases hw : W g
    · have upper : v i g + w i ≤ 1 := by
        cases e : P i g with
        | true => simp [v, e, w, inside g _ hw e]
        | false =>
          simp only [v, e, w, Bool.false_eq_true, ite_false, zero_add]
          split <;> omega
      apply upper.trans
      by_cases hs : S (A g)
      · simp [v, (sat g hs).2, w, hs]
      · simp only [w, hs, ite_false]
        omega
    · have hs : ¬ S (A g) := fun e => hw (sat g e).1
      simp only [v, w, outside g hw, hs, ite_true, ite_false]
      split_ifs <;> omega
  intro C hc
  have sizes (D : Alloc n m) : (∑ g, w (D g)) = ∑ i, w i * (share D i).card := by
    rw [← sum_share D fun i _ => w i]
    exact sum_congr rfl fun i _ => by rw [sum_const, smul_eq_mul, mul_comm]
  have he : (∑ g, w (C g)) = ∑ g, w (A g) := by
    rw [sizes, sizes]
    exact sum_congr rfl fun i _ => by rw [hc i]
  have hle := sum_le_sum (s := univ) fun g (_ : g ∈ univ) => best g (C g)
  rw [sum_add_distrib, sum_add_distrib, he] at hle
  rw [sum_highCount, sum_highCount]
  exact Nat.le_of_add_le_add_right hle

theorem pareto_iff_cut {q p : K} (hq : 0 < q) (hp : q < p) :
    ParetoOptimal q p P A ↔ HasCut P A :=
  ⟨fun h => stableCut (stable_of_pareto hp h), pareto_of_cut hq hp⟩

theorem pareto_iff_highMax {q p : K} (hq : 0 < q) (hp : q < p) :
    ParetoOptimal q p P A ↔ OwnSizeHighMax P A :=
  ⟨fun h => highMax_of_cut ((pareto_iff_cut hq hp).mp h),
    fun h => pareto_of_cut hq hp (stableCut (stable_of_highMax h))⟩

end BivaluedMatroidRigidity

end

section

open Finset

namespace BivaluedMatroidRigidity

variable {n m : ℕ} {M : Profile n m → Alloc n m}

theorem highSet_bundleReport (A : Alloc n m) (i : Fin n) :
    highSet (bundleReport A i) = share A i := by
  ext g
  simp [bundleReport]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}

omit [LinearOrder K] [IsStrictOrderedRing K] in

theorem utility_bundleReport (q p : K) (A : Alloc n m) (i : Fin n) :
    utility q p (bundleReport A i) (share A i) = p * (share A i).card := by
  have h : highCount (bundleReport A i) (share A i) = (share A i).card := by
    rw [highCount_eq_hits, highSet_bundleReport]
    exact hits_eq.mpr (Subset.refl _)
  rw [utility_eq, h]
  ring

end BivaluedMatroidRigidity

end

section

open Finset

namespace BivaluedMatroidRigidity

variable {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}
  {M : Profile 2 m → Alloc 2 m}

def blank (m : ℕ) : Report m := fun _ => false

omit [LinearOrder K] [IsStrictOrderedRing K] in

theorem utility_blank (q p : K) (S : Finset (Fin m)) :
    utility q p (blank m) S = q * S.card := by
  have z : highCount (blank m) S = 0 := by simp [highCount, highSet, blank]
  rw [utility_eq, z, Nat.cast_zero, mul_zero, add_zero]

private theorem mark_max (hq : 0 < q) (hp : q < p) (tr : Truthful q p M)
    (i : Fin 2) (P) (mx : ∀ R, (share (M R) i).card ≤ (share (M P) i).card) :
    M (Function.update P i (bundleReport (M P) i)) = M P := by
  let Q := Function.update P i (bundleReport (M P) i)
  have a := tr Q i (P i)
  rw [show Function.update Q i (P i) = P by simp [Q],
    show Q i = bundleReport (M P) i by simp [Q], utility_bundleReport, utility_eq,
    highCount_eq_hits, highSet_bundleReport] at a
  have sz := mx Q
  have h : (share (M P) i).card ≤ hits (share (M P) i) (share (M Q) i) := by
    by_contra! bad
    have p₁ := mul_lt_mul_of_pos_left (Nat.cast_lt (α := K) |>.mpr bad) (sub_pos.mpr hp)
    have p₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := K) |>.mpr sz) hq.le
    linarith only [a, p₁, p₂]
  have sub : share (M P) i ⊆ share (M Q) i := by
    rw [← inter_eq_left]
    exact eq_of_subset_of_card_le inter_subset_left h
  exact share_injective (eq_of_subset_of_card_le sub sz).symm

private theorem blank_subset (hp : q < p) {P : Profile 2 m} {T V : Alloc 2 m}
    {i j : Fin 2} (ne : i ≠ j) (a : P i = bundleReport T i) (b : P j = blank m)
    (opt : ParetoOptimal q p P V) (le : (share V i).card ≤ (share T i).card) :
    share V i ⊆ share T i := by
  obtain ⟨X, sub, card⟩ := exists_subset_card_eq le
  let W : Alloc 2 m := fun g => if g ∈ X then i else j
  have wi : share W i = X := by
    ext g
    by_cases h : g ∈ X <;> simp [W, h, ne.symm]
  have eq : (share W i).card = (share V i).card := by rw [wi, card]
  have eq' : (share W j).card = (share V j).card := by
    have := total_two W i j ne
    have := total_two V i j ne
    omega
  by_contra h
  have diff : hits (share T i) (share V i) < (share V i).card :=
    lt_of_le_of_ne (hits_le _ _) fun w => h (hits_eq.mp w)
  have gain : utility q p (P i) (share V i) < utility q p (P i) (share W i) := by
    rw [a, utility_eq, utility_eq, eq, add_lt_add_iff_left, highCount_eq_hits,
      highCount_eq_hits, highSet_bundleReport, wi, hits_eq.mpr sub, card]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr diff) (sub_pos.mpr hp)
  refine opt ⟨W, fun t => ?_, i, gain⟩
  by_cases ht : t = i
  · subst t
    exact gain.le
  rw [show t = j by omega, b, utility_blank, utility_blank, eq']

private theorem blank_preserves (hq : 0 < q) (hp : q < p) (tr : Truthful q p M)
    (opt : ∀ R, ParetoOptimal q p R (M R)) (i j : Fin 2) (ne : i ≠ j) (P)
    (mx : ∀ R, (share (M R) i).card ≤ (share (M P) i).card) :
    M (Function.update (Function.update P i (bundleReport (M P) i)) j (blank m)) = M P := by
  let Q := Function.update P i (bundleReport (M P) i)
  let R := Function.update Q j (blank m)
  have lock : M Q = M P := mark_max hq hp tr _ _ mx
  have sub : share (M R) i ⊆ share (M P) i :=
    blank_subset hp ne (by simp [R, Q, ne]) (by simp [R]) (opt R) (mx R)
  have opp : share (M P) j ⊆ share (M R) j := by
    intro g hg
    rw [mem_share] at hg ⊢
    by_contra t
    have e := sub (show g ∈ share (M R) i from mem_share.mpr (by omega))
    rw [mem_share, hg] at e
    exact ne e.symm
  have t := tr Q j (blank m)
  rw [lock] at t
  change utility q p (Q j) (share (M R) j) ≤ utility q p (Q j) (share (M P) j) at t
  rw [utility_eq, utility_eq] at t
  have hit : highCount (Q j) (share (M P) j) ≤ highCount (Q j) (share (M R) j) :=
    card_le_card (inter_subset_inter (Subset.refl (highSet (Q j))) opp)
  have sz : (share (M R) j).card ≤ (share (M P) j).card := by
    by_contra! bad
    linarith only [t, mul_lt_mul_of_pos_left (Nat.cast_lt (α := K) |>.mpr bad) hq,
      mul_le_mul_of_nonneg_left (Nat.cast_le (α := K) |>.mpr hit) (sub_nonneg.mpr hp.le)]
  exact share_injective (eq_of_subset_of_card_le opp sz).symm

private theorem blank_largest (hq : 0 < q) (hp : q < p) (tr : Truthful q p M)
    (opt : ∀ R, ParetoOptimal q p R (M R)) (i j : Fin 2) (ne : i ≠ j) (A) :
    (share (M A) i).card ≤ (share (M fun _ => blank m) i).card := by
  classical
  obtain ⟨P, _, mx⟩ := exists_max_image univ (fun P => (share (M P) i).card) ⟨A, mem_univ _⟩
  have top (Q) := mx Q (mem_univ _)
  have keep := blank_preserves hq hp tr opt i j ne P top
  let O : Profile 2 m := fun _ => blank m
  have g : Function.update O i (bundleReport (M P) i) =
      Function.update (Function.update P i (bundleReport (M P) i)) j (blank m) := by
    funext f
    by_cases e : f = i
    · subst f
      simp [ne]
    rw [show f = j by omega]
    simp [O, ne.symm]
  have t := tr O i (bundleReport (M P) i)
  rw [g, keep, show O i = blank m from rfl, utility_blank, utility_blank,
    mul_le_mul_iff_right₀ hq, Nat.cast_le] at t
  exact (top _).trans t

theorem quota_rigidity (hq : 0 < q) (hp : q < p) (tr : Truthful q p M)
    (opt : ∀ P, ParetoOptimal q p P (M P)) :
    ∀ P Q i, (share (M P) i).card = (share (M Q) i).card := by
  have k (P) (i : Fin 2) : (share (M P) i).card = (share (M fun _ => blank m) i).card := by
    obtain ⟨j, ne⟩ : ∃ j : Fin 2, i ≠ j := by
      by_cases h : i = 0
      · exact ⟨1, by omega⟩
      exact ⟨0, h⟩
    have := blank_largest hq hp tr opt i j ne P
    have := blank_largest hq hp tr opt j i ne.symm P
    have := total_two (M P) i j ne
    have := total_two (M fun _ => blank m) i j ne
    omega
  exact fun P Q i => (k P i).trans (k Q i).symm

theorem forced_balance (hq : 0 < q) (hp : q < p) (ok : Admissible q p M) : Balanced M := by
  let O : Profile 2 m := fun _ => blank m
  have k := quota_rigidity hq hp ok.1 ok.2.2
  intro P i j
  rw [k P O j, k P O i]
  obtain ⟨S, sub, small, h⟩ := ok.2.1 O i j
  rw [show O i = blank m from rfl, utility_blank, utility_blank,
    mul_le_mul_iff_right₀ hq, Nat.cast_le] at h
  have := card_sdiff_add_card_eq_card sub
  omega

end BivaluedMatroidRigidity

end

section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

structure QuotaRule (G : Type*) [Fintype G] [DecidableEq G] (k : ℕ) where

  S : Finset G → Finset G → Finset G
  card_S : ∀ A B, (S A B).card = k
  mem_S : ∀ A B, (A \ B).card ≤ k → (B \ A).card + k ≤ Fintype.card G →
    ∀ x ∈ A, x ∉ B → x ∈ S A B
  not_mem_S : ∀ A B, (A \ B).card ≤ k → (B \ A).card + k ≤ Fintype.card G →
    ∀ x ∈ B, x ∉ A → x ∉ S A B
  truthful₀ : ∀ A A' B, (S A' B ∩ A).card ≤ (S A B ∩ A).card
  truthful₁ : ∀ A B B', (B \ S A B').card ≤ (B \ S A B).card

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k)

def keeps (U : Finset G) (x y : G) : Prop := x ∈ R.S (insert x U) (insert y U)ᶜ

theorem lock₀ (A B : Finset G) : R.S (R.S A B) B = R.S A B := by
  have h := R.truthful₀ (R.S A B) A B
  rw [inter_self, R.card_S] at h
  have sub : R.S A B ⊆ R.S (R.S A B) B := by
    have := eq_of_subset_of_card_le (inter_subset_right (s₁ := R.S (R.S A B) B)
      (s₂ := R.S A B)) (by rw [R.card_S]; exact h)
    exact inter_eq_right.mp this
  exact (eq_of_subset_of_card_le sub (by rw [R.card_S, R.card_S])).symm

theorem lock₁ (A B : Finset G) : R.S A (R.S A B)ᶜ = R.S A B := by
  have h := R.truthful₁ A (R.S A B)ᶜ B
  have e : (R.S A B)ᶜ \ R.S A B = (R.S A B)ᶜ := sdiff_eq_self_of_disjoint disjoint_compl_left
  rw [e] at h
  have sub : (R.S A B)ᶜ ⊆ (R.S A B)ᶜ \ R.S A (R.S A B)ᶜ :=
    (eq_of_subset_of_card_le sdiff_subset h).ge
  have sub' : R.S A (R.S A B)ᶜ ⊆ R.S A B := by
    intro x hx
    by_contra hn
    exact (mem_sdiff.mp (sub (mem_compl.mpr hn))).2 hx
  exact eq_of_subset_of_card_le sub' (by rw [R.card_S, R.card_S])

theorem outcome_pair {U : Finset G} (hU : U.card + 1 = k) (hk : k < Fintype.card G) {x y : G}
    (hx : x ∉ U) (hy : y ∉ U) (xy : x ≠ y) :
    R.S (insert x U) (insert y U)ᶜ = insert x U ∨ R.S (insert x U) (insert y U)ᶜ = insert y U := by
  set S' := R.S (insert x U) (insert y U)ᶜ with hS
  have e₁ : insert x U \ (insert y U)ᶜ = U := by
    ext z
    simp only [mem_sdiff, mem_insert, mem_compl, not_not]
    constructor
    · rintro ⟨rfl | h, h' | h'⟩
      · exact absurd h' xy
      · exact h'
      · exact h
      · exact h
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  have e₂ : (insert y U)ᶜ \ insert x U = (insert x (insert y U))ᶜ := by
    ext z
    simp only [mem_sdiff, mem_insert, mem_compl]
    tauto
  have c₁ : (insert x U \ (insert y U)ᶜ).card ≤ k := by rw [e₁]; omega
  have c₂ : ((insert y U)ᶜ \ insert x U).card + k ≤ Fintype.card G := by
    have : x ∉ insert y U := by simp [xy, hx]
    rw [e₂, card_compl, card_insert_of_notMem this, card_insert_of_notMem hy]
    omega
  have sub : U ⊆ S' := fun z hz => R.mem_S _ _ c₁ c₂ z (mem_insert_of_mem hz) (by simp [hz])
  have cS : S'.card = k := R.card_S _ _
  have up : ∀ z ∈ S', z = x ∨ z = y ∨ z ∈ U := by
    intro z hz
    by_contra! h
    exact R.not_mem_S _ _ c₁ c₂ z (by simp [h.2.1, h.2.2]) (by simp [h.1, h.2.2]) hz
  obtain ⟨z, hz, hzU⟩ : ∃ z ∈ S', z ∉ U := by
    by_contra! h
    have := card_le_card (show S' ⊆ U from h)
    omega
  have full : insert z U = S' :=
    eq_of_subset_of_card_le (insert_subset hz sub) (by rw [card_insert_of_notMem hzU, cS]; omega)
  rcases up z hz with rfl | rfl | h
  · exact Or.inl full.symm
  · exact Or.inr full.symm
  · exact absurd h hzU

theorem keeps_iff {U : Finset G} (hU : U.card + 1 = k) (hk : k < Fintype.card G) {x y : G}
    (hx : x ∉ U) (hy : y ∉ U) (xy : x ≠ y) :
    R.keeps U x y ↔ R.S (insert x U) (insert y U)ᶜ = insert x U := by
  constructor
  · intro h
    refine (R.outcome_pair hU hk hx hy xy).resolve_right fun e => ?_
    unfold keeps at h
    rw [e, mem_insert] at h
    exact h.elim xy hx
  · intro h
    unfold keeps
    rw [h]
    exact mem_insert_self _ _

theorem not_keeps_iff {U : Finset G} (hU : U.card + 1 = k) (hk : k < Fintype.card G) {x y : G}
    (hx : x ∉ U) (hy : y ∉ U) (xy : x ≠ y) :
    ¬ R.keeps U x y ↔ R.S (insert x U) (insert y U)ᶜ = insert y U := by
  rw [R.keeps_iff hU hk hx hy xy]
  constructor
  · exact (R.outcome_pair hU hk hx hy xy).resolve_left
  · intro h e
    rw [h] at e
    have : x ∈ insert y U := e ▸ mem_insert_self x U
    exact (mem_insert.mp this).elim xy hx

theorem kept (hk : k < Fintype.card G) {A B : Finset G} {x y : G} (hx : x ∈ R.S A B)
    (xB : x ∈ B) (hy : y ∉ R.S A B) (yB : y ∉ B) : R.keeps ((R.S A B).erase x) x y := by
  set C := R.S A B with hC
  have xy : x ≠ y := by rintro rfl; exact hy hx
  have cC : C.card = k := R.card_S _ _
  have cU := card_erase_add_one hx
  have hU : (C.erase x).card + 1 = k := by omega
  by_contra h
  rw [R.not_keeps_iff hU hk (notMem_erase _ _) (fun h => hy (mem_of_mem_erase h)) xy,
    insert_erase hx] at h
  have t := R.truthful₁ C B (insert y (C.erase x))ᶜ
  rw [h, hC, R.lock₀, ← hC] at t
  have sub : insert x (B \ C) ⊆ B \ insert y (C.erase x) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [xB, xy]
    · obtain ⟨zB, zC⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨zB, ?_⟩
      rw [mem_insert, mem_erase]
      rintro (rfl | h)
      · exact yB zB
      · exact zC h.2
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp [hx])] at c
  omega

theorem lost (hk : k < Fintype.card G) {A B : Finset G} {x y : G} (hx : x ∉ R.S A B)
    (xA : x ∈ A) (hy : y ∈ R.S A B) (yA : y ∉ A) : ¬ R.keeps ((R.S A B).erase y) x y := by
  set C := R.S A B with hC
  have xy : x ≠ y := by rintro rfl; exact hx hy
  have cC : C.card = k := R.card_S _ _
  have cU := card_erase_add_one hy
  have hU : (C.erase y).card + 1 = k := by omega
  intro h
  rw [R.keeps_iff hU hk (fun h => hx (mem_of_mem_erase h)) (notMem_erase _ _) xy,
    insert_erase hy] at h
  have t := R.truthful₀ A (insert x (C.erase y)) Cᶜ
  rw [h, hC, R.lock₁, ← hC] at t
  have sub : insert x (C ∩ A) ⊆ insert x (C.erase y) ∩ A := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [xA]
    · obtain ⟨zC, zA⟩ := mem_inter.mp hz
      refine mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨?_, zC⟩), zA⟩
      rintro rfl
      exact yA zA
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp [hx])] at c
  omega

theorem card_le_of_kept (hk : k < Fintype.card G) {A B C : Finset G} (hC : C.card = k)
    (h₀ : ∀ x ∈ A, x ∉ B → x ∈ C) (h₁ : ∀ x ∈ C, x ∈ A ∨ x ∉ B)
    (st : ∀ x ∈ C, x ∈ A → x ∈ B → ∀ y, y ∉ C → y ∉ A → y ∉ B → R.keeps (C.erase x) x y) :
    (C ∩ A).card ≤ (R.S A B ∩ A).card := by
  have nC : (univ \ C).card + k = Fintype.card G := by
    have := card_sdiff_add_card_eq_card (subset_univ C)
    rwa [hC, card_univ] at this
  have key : R.S C B = C := by
    by_contra ne
    obtain ⟨x, xC, xS⟩ : ∃ x ∈ C, x ∉ R.S C B := by
      by_contra! h
      exact ne (eq_of_subset_of_card_le h (by rw [R.card_S, hC])).symm
    have c₁ : (C \ B).card ≤ k := hC ▸ card_le_card sdiff_subset
    have c₂ : (B \ C).card + k ≤ Fintype.card G := by
      have := card_le_card (sdiff_subset_sdiff (subset_univ B) (subset_refl C))
      omega
    have xB : x ∈ B := by
      by_contra h
      exact xS (R.mem_S _ _ c₁ c₂ x xC h)
    have xA : x ∈ A := (h₁ x xC).resolve_right (not_not.mpr xB)

    set B₁ := insert x (B \ C) with hB₁
    have xD : x ∉ B \ C := by simp [xC]
    have none₁ : ∀ z ∈ B₁, z ∉ R.S C B₁ := by
      have t := R.truthful₁ C B₁ B
      have e : B₁ \ R.S C B = B₁ := by
        refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun z hz => ?_)
        rcases mem_insert.mp hz with rfl | hz
        · exact xS
        · obtain ⟨a, b⟩ := mem_sdiff.mp hz
          exact R.not_mem_S _ _ c₁ c₂ z a b
      rw [e] at t
      have := eq_of_subset_of_card_le sdiff_subset t
      intro z hz
      exact (mem_sdiff.mp (this.ge hz)).2
    have d₁ : (C \ B₁).card ≤ k := hC ▸ card_le_card sdiff_subset
    have d₂ : (B₁ \ C).card + k ≤ Fintype.card G := by
      have := card_le_card (sdiff_subset_sdiff (subset_univ B₁) (subset_refl C))
      omega
    have sub : C.erase x ⊆ R.S C B₁ := by
      intro z hz
      obtain ⟨zx, zC⟩ := mem_erase.mp hz
      exact R.mem_S _ _ d₁ d₂ z zC (by simp [hB₁, zx, zC])
    have cE := card_erase_add_one xC
    obtain ⟨y, yS, yE⟩ : ∃ y ∈ R.S C B₁, y ∉ C.erase x := by
      by_contra! h
      have := card_le_card (show R.S C B₁ ⊆ C.erase x from h)
      rw [R.card_S] at this
      omega
    have xS₁ : x ∉ R.S C B₁ := none₁ x (mem_insert_self _ _)
    have yx : y ≠ x := by rintro rfl; exact xS₁ yS
    have yC : y ∉ C := fun h => yE (mem_erase.mpr ⟨yx, h⟩)
    have yB₁ : y ∉ B₁ := fun h => none₁ y h yS
    have yB : y ∉ B := fun h => yB₁ (mem_insert_of_mem (mem_sdiff.mpr ⟨h, yC⟩))
    have yA : y ∉ A := fun h => yC (h₀ y h yB)
    have e : R.S C B₁ = insert y (C.erase x) :=
      (eq_of_subset_of_card_le (insert_subset yS sub)
        (by rw [card_insert_of_notMem yE, R.card_S]; omega)).symm
    have l := R.lost hk xS₁ xC yS yC
    rw [e, erase_insert yE] at l
    exact l (st x xC xA xB y yC yA yB)
  have := R.truthful₀ A C B
  rwa [key] at this

theorem card_le_of_lost (hk : k < Fintype.card G) {A B C : Finset G} (hC : C.card = k)
    (h₀ : ∀ x ∈ A, x ∉ B → x ∈ C) (h₁ : ∀ x ∈ C, x ∈ A ∨ x ∉ B)
    (st : ∀ x, x ∉ C → x ∈ A → x ∈ B → ∀ y ∈ C, y ∉ A → y ∉ B → ¬ R.keeps (C.erase y) x y) :
    (B \ C).card ≤ (B \ R.S A B).card := by
  have nC : Cᶜ.card + k = Fintype.card G := by
    rw [card_compl, hC]
    omega
  have key : R.S A Cᶜ = C := by
    by_contra ne
    obtain ⟨x, xS, xC⟩ : ∃ x ∈ R.S A Cᶜ, x ∉ C := by
      by_contra! h
      exact ne (eq_of_subset_of_card_le h (by rw [R.card_S, hC]))
    have c₁ : (A \ Cᶜ).card ≤ k := by
      rw [← hC]
      exact card_le_card fun z hz => by simpa using (mem_sdiff.mp hz).2
    have c₂ : (Cᶜ \ A).card + k ≤ Fintype.card G := by
      have := card_le_card (sdiff_subset (s := Cᶜ) (t := A))
      omega
    have xA : x ∈ A := by
      by_contra h
      exact R.not_mem_S _ _ c₁ c₂ x (mem_compl.mpr xC) h xS
    have xB : x ∈ B := by
      by_contra h
      exact xC (h₀ x xA h)

    set A₁ := insert x (A ∩ C) with hA₁
    have all₁ : A₁ ⊆ R.S A₁ Cᶜ := by
      have t := R.truthful₀ A₁ A Cᶜ
      have e : A₁ ⊆ R.S A Cᶜ := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact xS
        · obtain ⟨a, b⟩ := mem_inter.mp hz
          exact R.mem_S _ _ c₁ c₂ z a (by simp [b])
      rw [inter_eq_right.mpr e] at t
      exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right t)
    have d₁ : (A₁ \ Cᶜ).card ≤ k := by
      rw [← hC]
      exact card_le_card fun z hz => by simpa using (mem_sdiff.mp hz).2
    have d₂ : (Cᶜ \ A₁).card + k ≤ Fintype.card G := by
      have := card_le_card (sdiff_subset (s := Cᶜ) (t := A₁))
      omega
    have xS₁ : x ∈ R.S A₁ Cᶜ := all₁ (mem_insert_self _ _)
    have sub : (R.S A₁ Cᶜ).erase x ⊆ C := by
      intro z hz
      obtain ⟨zx, zS⟩ := mem_erase.mp hz
      by_contra zC
      exact R.not_mem_S _ _ d₁ d₂ z (mem_compl.mpr zC) (by simp [hA₁, zx, zC]) zS
    have cE := card_erase_add_one xS₁
    rw [R.card_S] at cE
    obtain ⟨y, yC, yE⟩ : ∃ y ∈ C, y ∉ (R.S A₁ Cᶜ).erase x := by
      by_contra! h
      have := card_le_card (show C ⊆ (R.S A₁ Cᶜ).erase x from h)
      omega
    have yx : y ≠ x := by rintro rfl; exact xC yC
    have yS : y ∉ R.S A₁ Cᶜ := fun h => yE (mem_erase.mpr ⟨yx, h⟩)
    have yA : y ∉ A := fun h => yS (all₁ (mem_insert_of_mem (mem_inter.mpr ⟨h, yC⟩)))
    have yB : y ∉ B := (h₁ y yC).resolve_left yA
    have e : (R.S A₁ Cᶜ).erase x = C.erase y := by
      refine eq_of_subset_of_card_le (fun z hz => mem_erase.mpr ⟨?_, sub hz⟩) ?_
      · rintro rfl
        exact yE hz
      · have := card_erase_add_one yC
        omega
    have l := R.kept hk xS₁ (mem_compl.mpr xC) yS (by simpa using yC)
    rw [e] at l
    exact st x xC xA xB y yC yA yB l
  have := R.truthful₁ A B Cᶜ
  rwa [key] at this

theorem level (hk : k < Fintype.card G) {A B C D : Finset G} (hC : C.card = k) (hD : D.card = k)
    (c₀ : ∀ x ∈ A, x ∉ B → x ∈ C) (c₁ : ∀ x ∈ C, x ∈ A ∨ x ∉ B)
    (d₀ : ∀ x ∈ A, x ∉ B → x ∈ D) (d₁ : ∀ x ∈ D, x ∈ A ∨ x ∉ B)
    (sC : ∀ x ∈ C, x ∈ A → x ∈ B → ∀ y, y ∉ C → y ∉ A → y ∉ B → R.keeps (C.erase x) x y)
    (sD : ∀ x, x ∉ D → x ∈ A → x ∈ B → ∀ y ∈ D, y ∉ A → y ∉ B → ¬ R.keeps (D.erase y) x y) :
    (C ∩ A).card + (B \ D).card ≤ (A ∪ B).card := by
  have a := R.card_le_of_kept hk hC c₀ c₁ sC
  have b := R.card_le_of_lost hk hD d₀ d₁ sD
  have dis : Disjoint (R.S A B ∩ A) (B \ R.S A B) :=
    disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_inter.mp hx).1
  have sub : (R.S A B ∩ A) ∪ (B \ R.S A B) ⊆ A ∪ B := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ (mem_inter.mp h).2
    · exact mem_union_right _ (mem_sdiff.mp h).1
  have := card_le_card sub
  rw [card_union_of_disjoint dis] at this
  omega

end QuotaRule

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

open Finset

section

variable {N : Type*} {D : Finset N} {w : N → N → Prop}

private noncomputable def beats (D : Finset N) (w : N → N → Prop) (x : N) : Finset N :=
  open Classical in D.filter fun y => y ≠ x ∧ w x y

private theorem mem_beats {x y : N} : y ∈ beats D w x ↔ y ∈ D ∧ y ≠ x ∧ w x y := by
  simp [beats]

def NoCrossing (D : Finset N) (w : N → N → Prop) : Prop :=
  ∀ x ∈ D, ∀ x' ∈ D, ∀ y ∈ D, ∀ y' ∈ D, x ≠ x' → x ≠ y → x ≠ y' → x' ≠ y → x' ≠ y' → y ≠ y' →
    w x y → ¬ w x y' → ¬ w x' y → w x' y' → False

private def Best (D : Finset N) (w : N → N → Prop) (a : N) : Prop :=
  a ∈ D ∧ ∀ x ∈ D, (beats D w x).card ≤ (beats D w a).card

private theorem exchange (nc : NoCrossing D w) {a b p : N} (ha : Best D w a) (hb : b ∈ D)
    (ab : b ≠ a) (lab : ¬ w a b) (hp : p ∈ D) (pb : p ≠ b) (wpb : w p b) :
    Best D w p ∧ p ∈ beats D w a ∧ ∀ y, y ∈ beats D w p ↔ y = b ∨ (y ∈ beats D w a ∧ y ≠ p) := by
  classical
  have pa : p ≠ a := by rintro rfl; exact lab wpb
  have nb : b ∉ beats D w a := fun h => lab (mem_beats.mp h).2.2
  have sub : insert b ((beats D w a).erase p) ⊆ beats D w p := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_beats.mpr ⟨hb, pb.symm, wpb⟩
    · obtain ⟨yp, hy⟩ := mem_erase.mp hy
      obtain ⟨yD, ya, way⟩ := mem_beats.mp hy
      refine mem_beats.mpr ⟨yD, yp, ?_⟩
      by_contra l
      have yb : y ≠ b := by rintro rfl; exact lab way
      exact nc a ha.1 p hp y yD b hb pa.symm ya.symm ab.symm yp.symm pb yb way lab l wpb
  have c₁ := card_le_card sub
  have c₂ := ha.2 p hp
  have nb' : b ∉ (beats D w a).erase p := fun h => nb (mem_of_mem_erase h)
  rw [card_insert_of_notMem nb'] at c₁
  have hpa : p ∈ beats D w a := by
    by_contra h
    rw [erase_eq_of_notMem h] at c₁
    omega
  have ce := card_erase_add_one hpa
  have eq : insert b ((beats D w a).erase p) = beats D w p := by
    refine eq_of_subset_of_card_le sub ?_
    rw [card_insert_of_notMem nb']
    omega
  refine ⟨⟨hp, fun x hx => (ha.2 x hx).trans ?_⟩, hpa, fun y => ?_⟩
  · rw [← eq, card_insert_of_notMem nb']
    omega
  · rw [← eq, mem_insert, mem_erase]
    tauto

private theorem beater (nc : NoCrossing D w) {a b p q : N} (ha : Best D w a) (hb : b ∈ D)
    (ab : b ≠ a) (lab : ¬ w a b) (hp : p ∈ D) (pb : p ≠ b) (wpb : w p b) (hq : q ∈ D)
    (qa : q ≠ a) (wqa : w q a) : q = b := by
  obtain ⟨bp, hpa, ep⟩ := exchange nc ha hb ab lab hp pb wpb
  have pa : p ≠ a := (mem_beats.mp hpa).2.1
  have na : a ∉ beats D w p := by
    rw [ep]
    rintro (h | h)
    · exact ab h.symm
    · exact (mem_beats.mp h.1).2.1 rfl
  have lpa : ¬ w p a := fun h => na (mem_beats.mpr ⟨ha.1, pa.symm, h⟩)
  obtain ⟨_, hqp, eq⟩ := exchange nc bp ha.1 pa.symm lpa hq qa wqa
  by_contra qb
  have hbq : b ∈ beats D w q := (eq b).mpr (Or.inr ⟨(ep b).mpr (Or.inl rfl), Ne.symm qb⟩)
  obtain ⟨_, _, eq'⟩ := exchange nc ha hb ab lab hq qb (mem_beats.mp hbq).2.2
  rcases (eq' a).mp (mem_beats.mpr ⟨ha.1, qa.symm, wqa⟩) with h | h
  · exact ab h.symm
  · exact (mem_beats.mp h.1).2.1 rfl

theorem exists_cycle (hD : D.Nonempty) (nc : NoCrossing D w)
    (row : ∀ x ∈ D, ∃ y ∈ D, y ≠ x ∧ ¬ w x y) (col : ∀ y ∈ D, ∃ x ∈ D, x ≠ y ∧ w x y) :
    ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ ¬ w a b ∧ ¬ w b c ∧ ¬ w c a ∧
      w b a ∧ w c b ∧ w a c ∧ ∀ y ∈ D, y ≠ a → y ≠ b → y ≠ c →
        (w a y ∧ w b y ∧ w c y) ∧ ¬ w y a ∧ ¬ w y b ∧ ¬ w y c := by
  obtain ⟨a, haD, hmax⟩ := exists_max_image D (fun x => (beats D w x).card) hD
  have ha : Best D w a := ⟨haD, hmax⟩
  obtain ⟨b, hb, ba, lab⟩ := row a haD
  obtain ⟨p, hp, pb, wpb⟩ := col b hb
  obtain ⟨q, hq, qa, wqa⟩ := col a haD
  obtain rfl := beater nc ha hb ba lab hp pb wpb hq qa wqa

  obtain ⟨bp, hpa, ep⟩ := exchange nc ha hb ba lab hp pb wpb
  obtain ⟨_, pa, wap⟩ := mem_beats.mp hpa
  have lpa : ¬ w p a := by
    intro h
    rcases (ep a).mp (mem_beats.mpr ⟨haD, pa.symm, h⟩) with h | h
    · exact ba h.symm
    · exact (mem_beats.mp h.1).2.1 rfl
  obtain ⟨bq, _, eq⟩ := exchange nc bp haD pa.symm lpa hb ba wqa
  have lqp : ¬ w q p := by
    intro h
    rcases (eq p).mp (mem_beats.mpr ⟨hp, pb, h⟩) with h | h
    · exact pa h
    · exact (mem_beats.mp h.1).2.1 rfl

  have only : ∀ y ∈ D, y ≠ a → ¬ w a y → y = q := by
    intro y hy ya l
    obtain ⟨p', hp', py, wpy⟩ := col y hy
    exact (beater nc ha hy ya l hp' py wpy hb ba wqa).symm

  have unique : ∀ {x y z t : N}, Best D w x → y ∈ D → y ≠ x → ¬ w x y → z ∈ D → z ≠ y → w z y →
      w y x → (∀ s ∈ D, s ≠ y → s ≠ z → w y s) → t ∈ D → t ≠ y → w t y → t = z := by
    intro x y z t bx hy yx l hz zy wzy wyx all ht ty wty
    by_contra tz
    obtain ⟨bt, htx, et⟩ := exchange nc bx hy yx l ht ty wty
    have tx : t ≠ x := (mem_beats.mp htx).2.1
    have ltx : ¬ w t x := by
      intro h
      rcases (et x).mp (mem_beats.mpr ⟨bx.1, tx.symm, h⟩) with h | h
      · exact yx h.symm
      · exact (mem_beats.mp h.1).2.1 rfl
    obtain ⟨_, _, ey⟩ := exchange nc bt bx.1 tx.symm ltx hy yx wyx
    rcases (ey t).mp (mem_beats.mpr ⟨ht, ty, all t ht ty tz⟩) with h | h
    · exact tx h
    · exact (mem_beats.mp h.1).2.1 rfl
  have wa : ∀ y ∈ D, y ≠ a → y ≠ q → w a y := fun y hy ya yq => by
    by_contra l
    exact yq (only y hy ya l)
  have wp : ∀ y ∈ D, y ≠ p → y ≠ a → w p y := fun y hy yp ya => by
    by_cases yq : y = q
    · exact yq ▸ wpb
    · exact (mem_beats.mp ((ep y).mpr (Or.inr ⟨mem_beats.mpr ⟨hy, ya, wa y hy ya yq⟩, yp⟩))).2.2
  have wq : ∀ y ∈ D, y ≠ q → y ≠ p → w q y := fun y hy yq yp => by
    by_cases ya : y = a
    · exact ya ▸ wqa
    · exact (mem_beats.mp ((eq y).mpr (Or.inr ⟨mem_beats.mpr ⟨hy, yp, wp y hy yp ya⟩, yq⟩))).2.2
  refine ⟨a, haD, q, hb, p, hp, ba.symm, pb.symm, pa, lab, lqp, lpa, wqa, wpb, wap, ?_⟩
  intro y hy ya yq yp
  refine ⟨⟨wa y hy ya yq, wq y hy yq yp, wp y hy yp ya⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact yq (beater nc ha hb ba lab hp pb wpb hy ya h)
  · exact yp (unique ha hb ba lab hp pb wpb wqa wq hy yq h)
  · exact ya (unique bq hp pb lqp haD pa.symm wap wpb wp hy yp h)

end

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

structure IsTop {H : Type*} (β : H → H → H → Prop) (u a b c : H) : Prop where
  ua : a ≠ u
  ub : b ≠ u
  uc : c ≠ u
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a
  lab : ¬ β u a b
  lbc : ¬ β u b c
  lca : ¬ β u c a
  wba : β u b a
  wcb : β u c b
  wac : β u a c
  wa : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → β u a y
  wb : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → β u b y
  wc : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → β u c y
  la : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → ¬ β u y a
  lb : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → ¬ β u y b
  lc : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → ¬ β u y c

theorem IsTop.rotate {H : Type*} {β : H → H → H → Prop} {u a b c : H} (h : IsTop β u a b c) :
    IsTop β u b c a where
  ua := h.ub
  ub := h.uc
  uc := h.ua
  ab := h.bc
  bc := h.ca
  ca := h.ab
  lab := h.lbc
  lbc := h.lca
  lca := h.lab
  wba := h.wcb
  wcb := h.wac
  wac := h.wba
  wa := fun y h0 h1 h2 h3 => h.wb y h0 h3 h1 h2
  wb := fun y h0 h1 h2 h3 => h.wc y h0 h3 h1 h2
  wc := fun y h0 h1 h2 h3 => h.wa y h0 h3 h1 h2
  la := fun y h0 h1 h2 h3 => h.lb y h0 h3 h1 h2
  lb := fun y h0 h1 h2 h3 => h.lc y h0 h3 h1 h2
  lc := fun y h0 h1 h2 h3 => h.la y h0 h3 h1 h2

def InTop {H : Type*} (β : H → H → H → Prop) (u x : H) : Prop := ∃ b c, IsTop β u x b c

theorem IsTop.inTop_iff {H : Type*} {β : H → H → H → Prop} {u a b c : H} (h : IsTop β u a b c)
    (x : H) : InTop β u x ↔ x = a ∨ x = b ∨ x = c := by
  constructor
  · rintro ⟨y, z, t⟩
    by_contra! hx
    obtain ⟨xa, xb, xc⟩ := hx

    have key : ∀ d, d ≠ u → d ≠ x → β u d x → ¬ β u x d → d = y := by
      intro d du dx w l
      by_contra dy
      by_cases dz : d = z
      · subst d
        exact l t.wac
      · exact t.la d du dx dy dz w
    have ha := key a h.ua (Ne.symm xa) (h.wa x t.ua xa xb xc) (h.la x t.ua xa xb xc)
    have hb := key b h.ub (Ne.symm xb) (h.wb x t.ua xa xb xc) (h.lb x t.ua xa xb xc)
    exact h.ab (ha.trans hb.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨b, c, h⟩
    · exact ⟨c, a, h.rotate⟩
    · exact ⟨a, b, h.rotate.rotate⟩

structure TwoSlot (H : Type*) (sink : Option H) where

  β : H → H → H → Prop
  sad : ∀ u x x' y y' : H, x ≠ u → x' ≠ u → y ≠ u → y' ≠ u → x ≠ x' → x ≠ y → x ≠ y' →
    x' ≠ y → x' ≠ y' → y ≠ y' →
    (¬ β u x y ∨ ¬ β u x y') → (¬ β u x' y ∨ ¬ β u x' y') →
    (β u x y ∨ β u x' y) → (β u x y' ∨ β u x' y') → False
  e13 : ∀ x a b c : H, x ≠ a → x ≠ b → x ≠ c → a ≠ b → a ≠ c → b ≠ c →
    (¬ β a x b ∨ ¬ β a x c) → (¬ β b x a ∨ ¬ β b x c) → (¬ β c x a ∨ ¬ β c x b) →
    (β a x b ∨ β b x a) → (β a x c ∨ β c x a) → (β b x c ∨ β c x b) → False
  e31 : ∀ y a b c : H, y ≠ a → y ≠ b → y ≠ c → a ≠ b → a ≠ c → b ≠ c →
    (β a b y ∨ β a c y) → (β b a y ∨ β b c y) → (β c a y ∨ β c b y) →
    (¬ β a b y ∨ ¬ β b a y) → (¬ β a c y ∨ ¬ β c a y) → (¬ β b c y ∨ ¬ β c b y) → False
  e22 : ∀ x x' y y' : H, x ≠ x' → x ≠ y → x ≠ y' → x' ≠ y → x' ≠ y' → y ≠ y' →
    (¬ β x x' y ∨ ¬ β x x' y' ∨ ¬ β x' x y ∨ ¬ β x' x y') →
    (β y x y' ∨ β y x' y' ∨ β y' x y ∨ β y' x' y) →
    (¬ β y x y' ∨ β x x' y) → (¬ β y' x y ∨ β x x' y') →
    (¬ β y x' y' ∨ β x' x y) → (¬ β y' x' y ∨ β x' x y') → False
  un1 : ∀ x a b c : H, x ≠ a → x ≠ b → x ≠ c → a ≠ b → a ≠ c → b ≠ c →
    β c x a → β c x b → ¬ β a x b → ¬ β b x a → False
  un3 : ∀ y a b c : H, y ≠ a → y ≠ b → y ≠ c → a ≠ b → a ≠ c → b ≠ c →
    β a b y → β b a y → ¬ β c a y → ¬ β c b y → False
  top : ∀ u : H, (∃ a b c, IsTop β u a b c) ∨ ∃ s, sink = some s ∧ u ≠ s ∧
    (∀ y, y ≠ u → y ≠ s → β u s y) ∧ ∃ x, x ≠ u ∧ x ≠ s ∧ β u x s

inductive Cert
  | sad (u x x' y y' : Nat)
  | e13 (x a b c : Nat)
  | e31 (y a b c : Nat)
  | e22 (x x' y y' : Nat)
  | un1 (x a b c : Nat)
  | un3 (y a b c : Nat)
  | split (u x y : Nat) (t f : Cert)
  | top (v : Nat) (cs : Cert)
  | sink (v : Nat) (cs r : Cert)
  | nil
  | cons (c rest : Cert)

def topBit (a b c x y : Nat) : Option Bool :=
  bif x == a then some (!(y == b))
  else bif x == b then some (!(y == c))
  else bif x == c then some (!(y == a))
  else bif y == a || y == b || y == c then some false
  else none

def topsBit : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Option Bool
  | [], _, _, _ => none
  | (v, a, b, c) :: r, u, x, y =>
    bif v == u then (topBit a b c x y).orElse fun _ => topsBit r u x y else topsBit r u x y

def decBit : List (Nat × Nat × Nat × Bool) → Nat → Nat → Nat → Option Bool
  | [], _, _, _ => none
  | (v, a, b, s) :: r, u, x, y =>
    bif v == u && (a == x && b == y) then some s else decBit r u x y

def fullBit (l : List Nat) (u x : Nat) : Option Bool :=
  bif x == 0 && l.contains u then some true else none

structure Branch where
  n : Nat
  tops : List (Nat × Nat × Nat × Nat)
  bits : List (Nat × Nat × Nat × Bool)
  full : List Nat
  tri : List Nat

def Branch.known (s : Branch) (u x y : Nat) : Option Bool :=
  (topsBit s.tops u x y).orElse fun _ => (fullBit s.full u x).orElse fun _ => decBit s.bits u x y

def Branch.yes (s : Branch) (u x y : Nat) : Bool :=
  match s.known u x y with
  | some true => true
  | _ => false

def Branch.no (s : Branch) (u x y : Nat) : Bool :=
  match s.known u x y with
  | some false => true
  | _ => false

def differ4 (n a b c d : Nat) : Bool :=
  Nat.blt a n && Nat.blt b n && Nat.blt c n && Nat.blt d n &&
    !(a == b) && !(a == c) && !(a == d) && !(b == c) && !(b == d) && !(c == d)

abbrev Member := Nat × Nat × Bool

def memberOk (mem : List Member) (v a b c : Nat) : Bool :=
  mem.all fun e => !(e.1 == v) || ((e.2.1 == a || e.2.1 == b || e.2.1 == c) == e.2.2)

def choices (mem : List Member) (n v : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (n + 1)).flatMap fun a =>
    bif a == v then [] else
    (List.range ((bif a == n then n + 1 else n) + 1)).flatMap fun b =>
      bif b == v || !(Nat.blt a b) then [] else
      (List.range ((bif b == (bif a == n then n + 1 else n) then
          (bif a == n then n + 1 else n) + 1 else (bif a == n then n + 1 else n)) + 1)).flatMap
        fun c =>
        bif c == v || !(Nat.blt a c) || c == b || !(memberOk mem v a b c) then [] else
        [(a, b, c,
          bif c == (bif b == (bif a == n then n + 1 else n) then
              (bif a == n then n + 1 else n) + 1 else (bif a == n then n + 1 else n)) then
            (bif b == (bif a == n then n + 1 else n) then
              (bif a == n then n + 1 else n) + 1 else (bif a == n then n + 1 else n)) + 1
          else (bif b == (bif a == n then n + 1 else n) then
              (bif a == n then n + 1 else n) + 1 else (bif a == n then n + 1 else n)))]

def beaters (n v : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (n + 1)).flatMap fun x =>
    bif x == 0 || x == v then [] else [(x, 0, 0, bif x == n then n + 1 else n)]

def Branch.child (s : Branch) (b : Bool) (v : Nat) (p : Nat × Nat × Nat × Nat) : Branch :=
  bif b then ⟨p.2.2.2, s.tops, (v, p.1, 0, true) :: s.bits, v :: s.full, s.tri⟩
  else ⟨p.2.2.2, (v, p.1, p.2.1, p.2.2.1) :: s.tops, s.bits, s.full, s.tri⟩

def check (ex : Bool) (mem : List Member) :
    Cert → Branch → Option (Bool × Nat × List (Nat × Nat × Nat × Nat)) → Bool
  | .sad u x x' y y', s, none =>
    Nat.blt u s.n && !(u == x) && !(u == x') && !(u == y) && !(u == y') &&
      differ4 s.n x x' y y' &&
      (s.no u x y || s.no u x y') && (s.no u x' y || s.no u x' y') &&
      (s.yes u x y || s.yes u x' y) && (s.yes u x y' || s.yes u x' y')
  | .e13 x a b c, s, none =>
    differ4 s.n x a b c &&
      (s.no a x b || s.no a x c) && (s.no b x a || s.no b x c) && (s.no c x a || s.no c x b) &&
      (s.yes a x b || s.yes b x a) && (s.yes a x c || s.yes c x a) &&
      (s.yes b x c || s.yes c x b)
  | .e31 y a b c, s, none =>
    differ4 s.n y a b c &&
      (s.yes a b y || s.yes a c y) && (s.yes b a y || s.yes b c y) &&
      (s.yes c a y || s.yes c b y) &&
      (s.no a b y || s.no b a y) && (s.no a c y || s.no c a y) && (s.no b c y || s.no c b y)
  | .e22 x x' y y', s, none =>
    differ4 s.n x x' y y' &&
      (s.no x x' y || (s.no x x' y' || (s.no x' x y || s.no x' x y'))) &&
      (s.yes y x y' || (s.yes y x' y' || (s.yes y' x y || s.yes y' x' y))) &&
      (s.no y x y' || s.yes x x' y) && (s.no y' x y || s.yes x x' y') &&
      (s.no y x' y' || s.yes x' x y) && (s.no y' x' y || s.yes x' x y')
  | .un1 x a b c, s, none =>
    differ4 s.n x a b c && s.yes c x a && s.yes c x b && s.no a x b && s.no b x a
  | .un3 y a b c, s, none =>
    differ4 s.n y a b c && s.yes a b y && s.yes b a y && s.no c a y && s.no c b y
  | .split u x y t f, s, none =>
    Nat.blt u s.n && Nat.blt x s.n && Nat.blt y s.n && !(u == x) && !(u == y) && !(x == y) &&
      check ex mem t ⟨s.n, s.tops, (u, x, y, true) :: s.bits, s.full, s.tri⟩ none &&
      check ex mem f ⟨s.n, s.tops, (u, x, y, false) :: s.bits, s.full, s.tri⟩ none
  | .top v cs, s, none =>
    Nat.blt v s.n &&
      (!ex || (v == 0 || (s.tri.contains v || mem.any fun e => e.1 == v && e.2.2))) &&
      check ex mem cs s (some (false, v, choices mem s.n v))
  | .sink v cs r, s, none =>
    ex && Nat.blt v s.n && !(v == 0) && check ex mem cs s (some (true, v, beaters s.n v)) &&
      check ex mem r ⟨s.n, s.tops, s.bits, s.full, v :: s.tri⟩ none
  | .nil, _, some (_, _, []) => true
  | .cons c r, s, some (b, v, p :: ps) =>
    check ex mem c (s.child b v p) none && check ex mem r s (some (b, v, ps))
  | _, _, _ => false

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

variable {H : Type*} {σ : Option H} {T : TwoSlot H σ} {g : ℕ → H}

def Names (g : ℕ → H) (n : ℕ) : Prop := ∀ i < n, ∀ j < n, g i = g j → i = j

theorem Names.ne {n i j : ℕ} (h : Names g n) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    g i ≠ g j := fun e => ne (h i hi j hj e)

structure Branch.Good (T : TwoSlot H σ) (g : ℕ → H) (s : Branch) : Prop where
  names : Names g s.n
  tops : ∀ t ∈ s.tops, t.1 < s.n ∧ t.2.1 < s.n ∧ t.2.2.1 < s.n ∧ t.2.2.2 < s.n ∧
    IsTop T.β (g t.1) (g t.2.1) (g t.2.2.1) (g t.2.2.2)
  bits : ∀ b ∈ s.bits, b.1 < s.n ∧ b.2.1 < s.n ∧ b.2.2.1 < s.n ∧
    (T.β (g b.1) (g b.2.1) (g b.2.2.1) ↔ b.2.2.2 = true)
  full : ∀ v ∈ s.full, v < s.n ∧ ∀ y, y ≠ g v → y ≠ g 0 → T.β (g v) (g 0) y
  tri : ∀ v ∈ s.tri, v < s.n ∧ ∃ a b c, IsTop T.β (g v) a b c

def MemberGood (T : TwoSlot H σ) (g : ℕ → H) (n : ℕ) (mem : List Member) : Prop :=
  ∀ e ∈ mem, e.1 < n ∧ e.2.1 < n ∧ (InTop T.β (g e.1) (g e.2.1) ↔ e.2.2 = true)

theorem topBit_sound {β : H → H → H → Prop} {n u a b c x y : ℕ} {s : Bool} (hg : Names g n)
    (h : IsTop β (g u) (g a) (g b) (g c)) (ha : a < n) (hb : b < n) (hc : c < n) (hu : u < n)
    (hx : x < n) (hy : y < n) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y)
    (e : topBit a b c x y = some s) : β (g u) (g x) (g y) ↔ s = true := by
  have nx : ∀ {d}, d < n → x ≠ d → g x ≠ g d := fun hd => hg.ne hx hd
  have ny : ∀ {d}, d < n → y ≠ d → g y ≠ g d := fun hd => hg.ne hy hd
  unfold topBit at e
  simp only [cond_eq_ite, beq_iff_eq, Bool.or_eq_true] at e
  split_ifs at e with h1 h2 h3 h4
  · subst h1
    obtain rfl := Option.some.inj e
    by_cases yb : y = b
    · subst yb; simp [h.lab]
    by_cases yc : y = c
    · subst yc; simp [h.wac, yb]
    · simp [h.wa _ (ny hu yu) (ny ha xy.symm) (ny hb yb) (ny hc yc), yb]
  · subst h2
    obtain rfl := Option.some.inj e
    by_cases yc : y = c
    · subst yc; simp [h.lbc]
    by_cases ya : y = a
    · subst ya; simp [h.wba, yc]
    · simp [h.wb _ (ny hu yu) (ny ha ya) (ny hb xy.symm) (ny hc yc), yc]
  · subst h3
    obtain rfl := Option.some.inj e
    by_cases ya : y = a
    · subst ya; simp [h.lca]
    by_cases yb : y = b
    · subst yb; simp [h.wcb, ya]
    · simp [h.wc _ (ny hu yu) (ny ha ya) (ny hb yb) (ny hc xy.symm), ya]
  · obtain rfl := Option.some.inj e
    rcases h4 with (rfl | rfl) | rfl
    · simp [h.la _ (nx hu xu) (nx ha h1) (nx hb h2) (nx hc h3)]
    · simp [h.lb _ (nx hu xu) (nx ha h1) (nx hb h2) (nx hc h3)]
    · simp [h.lc _ (nx hu xu) (nx ha h1) (nx hb h2) (nx hc h3)]

theorem topsBit_sound {n u x y : ℕ} {s : Bool} (hg : Names g n) (hu : u < n) (hx : x < n)
    (hy : y < n) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y) :
    ∀ l : List (ℕ × ℕ × ℕ × ℕ), (∀ t ∈ l, t.1 < n ∧ t.2.1 < n ∧ t.2.2.1 < n ∧ t.2.2.2 < n ∧
      IsTop T.β (g t.1) (g t.2.1) (g t.2.2.1) (g t.2.2.2)) →
      topsBit l u x y = some s → (T.β (g u) (g x) (g y) ↔ s = true)
  | [], _, e => by simp [topsBit] at e
  | (v, a, b, c) :: r, h, e => by
    have hr := topsBit_sound (s := s) hg hu hx hy xu yu xy r fun t ht =>
      h t (List.mem_cons_of_mem _ ht)
    unfold topsBit at e
    simp only [cond_eq_ite, beq_iff_eq] at e
    split_ifs at e with hv
    · subst hv
      obtain ⟨_, ha, hb, hc, t⟩ := h _ List.mem_cons_self
      cases k : topBit a b c x y with
      | none =>
        rw [k] at e
        exact hr e
      | some s' =>
        rw [k] at e
        obtain rfl := Option.some.inj e
        exact topBit_sound hg t ha hb hc hu hx hy xu yu xy k
    · exact hr e

theorem decBit_sound {u x y : ℕ} {s : Bool} :
    ∀ l : List (ℕ × ℕ × ℕ × Bool), (∀ b ∈ l, (T.β (g b.1) (g b.2.1) (g b.2.2.1) ↔
      b.2.2.2 = true)) → decBit l u x y = some s → (T.β (g u) (g x) (g y) ↔ s = true)
  | [], _, e => by simp [decBit] at e
  | (v, a, b, s') :: r, h, e => by
    unfold decBit at e
    simp only [cond_eq_ite, Bool.and_eq_true, beq_iff_eq] at e
    split_ifs at e with hv
    · obtain ⟨rfl, rfl, rfl⟩ := hv
      obtain rfl := Option.some.inj e
      exact h _ List.mem_cons_self
    · exact decBit_sound r (fun t ht => h t (List.mem_cons_of_mem _ ht)) e

theorem fullBit_sound {n u x y : ℕ} {b : Bool} (hg : Names g n) (hu : u < n) (hx : x < n)
    (hy : y < n) (yu : y ≠ u) (xy : x ≠ y) {l : List ℕ}
    (h : ∀ v ∈ l, v < n ∧ ∀ y, y ≠ g v → y ≠ g 0 → T.β (g v) (g 0) y)
    (e : fullBit l u x = some b) : T.β (g u) (g x) (g y) ↔ b = true := by
  unfold fullBit at e
  simp only [cond_eq_ite, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at e
  split_ifs at e with k
  obtain ⟨rfl, k⟩ := k
  obtain rfl := Option.some.inj e
  exact iff_of_true ((h u k).2 _ (hg.ne hy hu yu) (hg.ne hy hx xy.symm)) rfl

variable {s : Branch}

theorem known_sound {u x y : ℕ} {b : Bool} (hs : s.Good T g) (hu : u < s.n) (hx : x < s.n)
    (hy : y < s.n) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y) (e : s.known u x y = some b) :
    T.β (g u) (g x) (g y) ↔ b = true := by
  unfold Branch.known at e
  cases k : topsBit s.tops u x y with
  | none =>
    rw [k] at e
    cases k' : fullBit s.full u x with
    | none =>
      simp only [Option.orElse_none, k'] at e
      exact decBit_sound _ (fun b hb => (hs.bits b hb).2.2.2) e
    | some b' =>
      simp only [Option.orElse_none, k'] at e
      obtain rfl := Option.some.inj e
      exact fullBit_sound hs.names hu hx hy yu xy hs.full k'
  | some b' =>
    rw [k] at e
    obtain rfl := Option.some.inj e
    exact topsBit_sound hs.names hu hx hy xu yu xy _ hs.tops k

theorem yes_sound {u x y : ℕ} (hs : s.Good T g) (hu : u < s.n) (hx : x < s.n)
    (hy : y < s.n) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y) (e : s.yes u x y = true) :
    T.β (g u) (g x) (g y) := by
  unfold Branch.yes at e
  split at e
  · exact (known_sound hs hu hx hy xu yu xy ‹_›).mpr rfl
  · simp at e

theorem no_sound {u x y : ℕ} (hs : s.Good T g) (hu : u < s.n) (hx : x < s.n)
    (hy : y < s.n) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y) (e : s.no u x y = true) :
    ¬ T.β (g u) (g x) (g y) := by
  unfold Branch.no at e
  split at e
  · exact fun h => Bool.false_ne_true ((known_sound hs hu hx hy xu yu xy ‹_›).mp h)
  · simp at e

theorem differ4_iff {n a b c d : ℕ} : differ4 n a b c d = true ↔
    (a < n ∧ b < n ∧ c < n ∧ d < n) ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [differ4, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  tauto

theorem Names.place {n : ℕ} (h : Names g n) (X : H) :
    ∃ i, ∃ g' : ℕ → H, i ≤ n ∧ (∀ j < n, g' j = g j) ∧ Names g' (bif i == n then n + 1 else n) ∧
      i < (bif i == n then n + 1 else n) ∧ g' i = X ∧ (i = n ↔ ∀ j < n, g j ≠ X) := by
  by_cases hX : ∃ i < n, g i = X
  · obtain ⟨i, hi, e⟩ := hX
    have ne : (i == n) = false := by simp; omega
    refine ⟨i, g, hi.le, fun _ _ => rfl, by simpa [ne] using h, by simpa [ne] using hi, e, ?_⟩
    exact ⟨fun k => absurd k hi.ne, fun k => absurd e (k i hi)⟩
  · push Not at hX
    refine ⟨n, Function.update g n X, le_rfl, fun j hj => Function.update_of_ne hj.ne _ _, ?_,
      by simp, by simp, ⟨fun _ => hX, fun _ => rfl⟩⟩
    simp only [beq_self_eq_true, Bool.cond_true]
    intro i hi j hj e
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hj'.ne] at e
      exact h i hi' j hj' e
    · rw [Function.update_of_ne hi'.ne, Function.update_self] at e
      exact absurd e (hX i hi')
    · rw [Function.update_of_ne hj'.ne, Function.update_self] at e
      exact absurd e.symm (hX j hj')
    · rfl

theorem memberOk_iff {mem : List Member} {n v a b c : ℕ} {β : H → H → H → Prop}
    (hg : Names g n) (hm : ∀ e ∈ mem, e.1 < n ∧ e.2.1 < n ∧
      (InTop β (g e.1) (g e.2.1) ↔ e.2.2 = true)) (ha : a < n) (hb : b < n) (hc : c < n)
    (h : IsTop β (g v) (g a) (g b) (g c)) : memberOk mem v a b c = true := by
  unfold memberOk
  rw [List.all_eq_true]
  rintro ⟨v', x, t⟩ he
  obtain ⟨_, hx, k⟩ := hm _ he
  by_cases e : v' = v
  · subst e
    rw [h.inTop_iff] at k
    have q : ∀ d < n, (g x = g d ↔ x = d) := fun d hd => ⟨hg x hx d hd, fun e => by rw [e]⟩
    simp only [q a ha, q b hb, q c hc] at k
    cases t <;> simp at k ⊢ <;> tauto
  · simp [e]

theorem choices_sound {mem : List Member} {n v : ℕ} {β : H → H → H → Prop} (hg : Names g n)
    (hm : ∀ e ∈ mem, e.1 < n ∧ e.2.1 < n ∧ (InTop β (g e.1) (g e.2.1) ↔ e.2.2 = true))
    (hv : v < n) {A B C : H} (h : IsTop β (g v) A B C) :
    ∃ p ∈ choices mem n v, ∃ g' : ℕ → H, (∀ j < n, g' j = g j) ∧ n ≤ p.2.2.2 ∧
      Names g' p.2.2.2 ∧ p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
      IsTop β (g' v) (g' p.1) (g' p.2.1) (g' p.2.2.1) := by
  classical

  let r : H → ℕ := fun X => if hX : ∃ i, i < n ∧ g i = X then Nat.find hX else n
  have rlt : ∀ X, (∃ i, i < n ∧ g i = X) → r X < n ∧ g (r X) = X := by
    intro X hX
    simp only [r, hX, dite_true]
    exact Nat.find_spec hX
  have req : ∀ X, ¬ (∃ i, i < n ∧ g i = X) → r X = n := fun X hX => by simp only [r, hX, dite_false]
  have rle : ∀ X, r X ≤ n := by
    intro X
    by_cases hX : ∃ i, i < n ∧ g i = X
    · exact (rlt X hX).1.le
    · exact (req X hX).le
  have run : ∀ X i, i < n → g i = X → r X = i := by
    intro X i hi e
    obtain ⟨a, b⟩ := rlt X ⟨i, hi, e⟩
    exact hg _ a _ hi (b.trans e.symm)
  obtain ⟨A, B, C, h, hAB, hAC⟩ : ∃ A B C, IsTop β (g v) A B C ∧ r A ≤ r B ∧ r A ≤ r C := by
    rcases le_total (r A) (r B) with ab | ab <;> rcases le_total (r B) (r C) with bc | bc <;>
      rcases le_total (r A) (r C) with ac | ac
    · exact ⟨A, B, C, h, ab, ac⟩
    · exact ⟨A, B, C, h, ab, ab.trans bc⟩
    · exact ⟨A, B, C, h, ab, ac⟩
    · exact ⟨C, A, B, h.rotate.rotate, ac, bc⟩
    · exact ⟨B, C, A, h.rotate, bc, ab⟩
    · exact ⟨B, C, A, h.rotate, bc, ab⟩
    · exact ⟨C, A, B, h.rotate.rotate, bc.trans ab, bc⟩
    · exact ⟨C, A, B, h.rotate.rotate, ac, bc⟩
  obtain ⟨a, g₁, ha, k₁, n₁, a₁, e₁, f₁⟩ := hg.place A
  set N₁ := bif a == n then n + 1 else n with hN₁
  have nN₁ : n ≤ N₁ := by rw [hN₁]; cases a == n <;> simp
  obtain ⟨b, g₂, hb, k₂, n₂, b₂, e₂, f₂⟩ := n₁.place B
  set N₂ := bif b == N₁ then N₁ + 1 else N₁ with hN₂
  have nN₂ : N₁ ≤ N₂ := by rw [hN₂]; cases b == N₁ <;> simp
  obtain ⟨c, g₃, hc, k₃, n₃, c₃, e₃, f₃⟩ := n₂.place C
  set N₃ := bif c == N₂ then N₂ + 1 else N₂ with hN₃
  have nN₃ : N₂ ≤ N₃ := by rw [hN₃]; cases c == N₂ <;> simp
  have ga : g₃ a = A := by rw [k₃ a (a₁.trans_le nN₂), k₂ a a₁, e₁]
  have gb : g₃ b = B := by rw [k₃ b b₂, e₂]
  have old : ∀ j < n, g₃ j = g j := fun j hj => by
    rw [k₃ j (hj.trans_le (nN₁.trans nN₂)), k₂ j (hj.trans_le nN₁), k₁ j hj]
  have gv : g₃ v = g v := old v hv
  have aN : a < N₃ := a₁.trans_le (nN₂.trans nN₃)
  have bN : b < N₃ := b₂.trans_le nN₃
  have vN : v < N₃ := hv.trans_le (nN₁.trans (nN₂.trans nN₃))
  have top : IsTop β (g₃ v) (g₃ a) (g₃ b) (g₃ c) := by rw [ga, gb, e₃, gv]; exact h
  have av : a ≠ v := fun e => top.ua (by rw [e])
  have bv : b ≠ v := fun e => top.ub (by rw [e])
  have cv : c ≠ v := fun e => top.uc (by rw [e])
  have cb : c ≠ b := fun e => top.bc (by rw [e])
  have ba : a ≠ b := fun e => top.ab (by rw [e])
  have ca : c ≠ a := fun e => top.ca (by rw [e])

  have small : ∀ X d, r A ≤ r X → g₃ d = X → d < N₃ → a ≠ d → a < d := by
    intro X d hX hd dN ne
    by_contra! lt
    have da : d < a := lt_of_le_of_ne lt (Ne.symm ne)
    have dn : d < n := da.trans_le ha
    have rd : r X = d := run X d dn (by rw [← old d dn, hd])
    have ra : r A = a := by
      by_cases an : a = n
      · rw [an]
        exact req A fun ⟨i, hi, e⟩ => (f₁.mp an) i hi e
      · exact run A a (lt_of_le_of_ne ha an) (by rw [← old a (lt_of_le_of_ne ha an), ga])
    omega
  have ab : a < b := small B b hAB gb bN ba
  have ac : a < c := small C c hAC e₃ c₃ (Ne.symm ca)
  have ok : memberOk mem v a b c = true := by
    refine memberOk_iff (g := g₃) n₃ (fun e he => ?_) aN bN c₃ top
    obtain ⟨x, y, z⟩ := hm e he
    have le : n ≤ N₃ := nN₁.trans (nN₂.trans nN₃)
    exact ⟨x.trans_le le, y.trans_le le, by rw [old _ x, old _ y]; exact z⟩
  refine ⟨(a, b, c, N₃), ?_, g₃, old, nN₁.trans (nN₂.trans nN₃), n₃, aN, bN, c₃, top⟩
  unfold choices
  rw [List.mem_flatMap]
  refine ⟨a, List.mem_range.mpr (Nat.lt_succ_of_le ha), ?_⟩
  rw [show (a == v) = false by simpa using av, Bool.cond_false, List.mem_flatMap]
  refine ⟨b, List.mem_range.mpr (Nat.lt_succ_of_le hb), ?_⟩
  rw [show (b == v || !(Nat.blt a b)) = false by simp [bv, ab], Bool.cond_false, List.mem_flatMap]
  refine ⟨c, List.mem_range.mpr (Nat.lt_succ_of_le hc), ?_⟩
  rw [show (c == v || !(Nat.blt a c) || c == b || !(memberOk mem v a b c)) = false by
    simp [cv, ac, cb, ok], Bool.cond_false]
  exact List.mem_singleton.mpr rfl

theorem MemberGood.extend {n n' : ℕ} {mem : List Member} (h : MemberGood T g n mem) (le : n ≤ n')
    {g' : ℕ → H} (e : ∀ j < n, g' j = g j) : MemberGood T g' n' mem := by
  intro x hx
  obtain ⟨a, b, c⟩ := h x hx
  exact ⟨a.trans_le le, b.trans_le le, by rw [e _ a, e _ b]; exact c⟩

def Exceptional (σ : Option H) (ex : Bool) (g : ℕ → H) (n : ℕ) : Prop :=
  (ex = false → σ = none) ∧ (ex = true → σ = some (g 0) ∧ 0 < n)

theorem Exceptional.extend {n n' : ℕ} {ex : Bool} (h : Exceptional σ ex g n) (le : n ≤ n')
    {g' : ℕ → H} (e : ∀ j < n, g' j = g j) : Exceptional σ ex g' n' := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨a, b⟩ := h.2 x
  exact ⟨by rw [e 0 b]; exact a, b.trans_le le⟩

def Refutes (T : TwoSlot H σ) (ex : Bool) (mem : List Member) (s : Branch) :
    Option (Bool × ℕ × List (ℕ × ℕ × ℕ × ℕ)) → Prop
  | none => ∀ g : ℕ → H, s.Good T g → MemberGood T g s.n mem → Exceptional σ ex g s.n → False
  | some (b, v, l) => ∀ p ∈ l, ∀ g : ℕ → H, (s.child b v p).Good T g →
      MemberGood T g (s.child b v p).n mem → Exceptional σ ex g (s.child b v p).n → False

theorem Branch.Good.extend {s : Branch} (hg : s.Good T g) {n' : ℕ} (le : s.n ≤ n') {g' : ℕ → H}
    (old : ∀ j < s.n, g' j = g j) (nm : Names g' n') (pos : 0 < s.n ∨ s.full = []) :
    Branch.Good T g' ⟨n', s.tops, s.bits, s.full, s.tri⟩ := by
  refine ⟨nm, fun q hq => ?_, fun b hb => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hg.tops q hq
    refine ⟨a₁.trans_le le, a₂.trans_le le, a₃.trans_le le, a₄.trans_le le, ?_⟩
    rw [old _ a₁, old _ a₂, old _ a₃, old _ a₄]
    exact a₅
  · obtain ⟨b₁, b₂, b₃, b₄⟩ := hg.bits b hb
    refine ⟨b₁.trans_le le, b₂.trans_le le, b₃.trans_le le, ?_⟩
    rw [old _ b₁, old _ b₂, old _ b₃]
    exact b₄
  · obtain ⟨a, b⟩ := hg.full v hv
    have pos : 0 < s.n := pos.resolve_right fun e => by simp [e] at hv
    refine ⟨a.trans_le le, ?_⟩
    rw [old _ a, old _ pos]
    exact b
  · obtain ⟨a, b⟩ := hg.tri v hv
    refine ⟨a.trans_le le, ?_⟩
    rw [old _ a]
    exact b

theorem check_sound (T : TwoSlot H σ) (ex : Bool) (mem : List Member) : ∀ (c : Cert) (s : Branch)
    (o : Option (Bool × ℕ × List (ℕ × ℕ × ℕ × ℕ))), check ex mem c s o = true →
      Refutes T ex mem s o := by
  intro c
  induction c with
  | sad u x x' y y' =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, differ4_iff, Nat.blt_eq,
        Bool.not_eq_true', beq_eq_false_iff_ne] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, ux⟩, ux'⟩, uy⟩, uy'⟩, ⟨hx, hx', hy, hy'⟩, xx, xy, xy', xy₁, xy₂, yy⟩, a⟩,
        b⟩, c⟩, d⟩ := h
      have N := hg.names
      refine T.sad (g u) (g x) (g x') (g y) (g y') (N.ne hx hu ux.symm) (N.ne hx' hu ux'.symm)
        (N.ne hy hu uy.symm) (N.ne hy' hu uy'.symm) (N.ne hx hx' xx) (N.ne hx hy xy)
        (N.ne hx hy' xy') (N.ne hx' hy xy₁) (N.ne hx' hy' xy₂) (N.ne hy hy' yy) ?_ ?_ ?_ ?_
      · exact a.imp (no_sound hg hu hx hy ux.symm uy.symm xy)
          (no_sound hg hu hx hy' ux.symm uy'.symm xy')
      · exact b.imp (no_sound hg hu hx' hy ux'.symm uy.symm xy₁)
          (no_sound hg hu hx' hy' ux'.symm uy'.symm xy₂)
      · exact c.imp (yes_sound hg hu hx hy ux.symm uy.symm xy)
          (yes_sound hg hu hx' hy ux'.symm uy.symm xy₁)
      · exact d.imp (yes_sound hg hu hx hy' ux.symm uy'.symm xy')
          (yes_sound hg hu hx' hy' ux'.symm uy'.symm xy₂)
    · simp [check] at h
  | e13 x a b c =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, differ4_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, ha, hb, hc⟩, xa, xb, xc, ab, ac, bc⟩, p⟩, q⟩, r⟩, i⟩, j⟩, k⟩ := h
      have N := hg.names
      refine T.e13 (g x) (g a) (g b) (g c) (N.ne hx ha xa) (N.ne hx hb xb) (N.ne hx hc xc)
        (N.ne ha hb ab) (N.ne ha hc ac) (N.ne hb hc bc) ?_ ?_ ?_ ?_ ?_ ?_
      · exact p.imp (no_sound hg ha hx hb xa ab.symm xb) (no_sound hg ha hx hc xa ac.symm xc)
      · exact q.imp (no_sound hg hb hx ha xb ab xa) (no_sound hg hb hx hc xb bc.symm xc)
      · exact r.imp (no_sound hg hc hx ha xc ac xa) (no_sound hg hc hx hb xc bc xb)
      · exact i.imp (yes_sound hg ha hx hb xa ab.symm xb) (yes_sound hg hb hx ha xb ab xa)
      · exact j.imp (yes_sound hg ha hx hc xa ac.symm xc) (yes_sound hg hc hx ha xc ac xa)
      · exact k.imp (yes_sound hg hb hx hc xb bc.symm xc) (yes_sound hg hc hx hb xc bc xb)
    · simp [check] at h
  | e31 y a b c =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, differ4_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hy, ha, hb, hc⟩, ya, yb, yc, ab, ac, bc⟩, p⟩, q⟩, r⟩, i⟩, j⟩, k⟩ := h
      have N := hg.names
      refine T.e31 (g y) (g a) (g b) (g c) (N.ne hy ha ya) (N.ne hy hb yb) (N.ne hy hc yc)
        (N.ne ha hb ab) (N.ne ha hc ac) (N.ne hb hc bc) ?_ ?_ ?_ ?_ ?_ ?_
      · exact p.imp (yes_sound hg ha hb hy ab.symm ya yb.symm)
          (yes_sound hg ha hc hy ac.symm ya yc.symm)
      · exact q.imp (yes_sound hg hb ha hy ab yb ya.symm) (yes_sound hg hb hc hy bc.symm yb yc.symm)
      · exact r.imp (yes_sound hg hc ha hy ac yc ya.symm) (yes_sound hg hc hb hy bc yc yb.symm)
      · exact i.imp (no_sound hg ha hb hy ab.symm ya yb.symm) (no_sound hg hb ha hy ab yb ya.symm)
      · exact j.imp (no_sound hg ha hc hy ac.symm ya yc.symm) (no_sound hg hc ha hy ac yc ya.symm)
      · exact k.imp (no_sound hg hb hc hy bc.symm yb yc.symm) (no_sound hg hc hb hy bc yc yb.symm)
    · simp [check] at h
  | e22 x x' y y' =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, differ4_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, hx', hy, hy'⟩, xx, xy, xy', xy₁, xy₂, yy⟩, p⟩, q⟩, i⟩, j⟩, k⟩, l⟩ := h
      have N := hg.names
      refine T.e22 (g x) (g x') (g y) (g y') (N.ne hx hx' xx) (N.ne hx hy xy) (N.ne hx hy' xy')
        (N.ne hx' hy xy₁) (N.ne hx' hy' xy₂) (N.ne hy hy' yy) ?_ ?_ ?_ ?_ ?_ ?_
      · exact p.imp (no_sound hg hx hx' hy xx.symm xy.symm xy₁) fun p =>
          p.imp (no_sound hg hx hx' hy' xx.symm xy'.symm xy₂) fun p =>
          p.imp (no_sound hg hx' hx hy xx xy₁.symm xy) (no_sound hg hx' hx hy' xx xy₂.symm xy')
      · exact q.imp (yes_sound hg hy hx hy' xy yy.symm xy') fun q =>
          q.imp (yes_sound hg hy hx' hy' xy₁ yy.symm xy₂) fun q =>
          q.imp (yes_sound hg hy' hx hy xy' yy xy) (yes_sound hg hy' hx' hy xy₂ yy xy₁)
      · exact i.imp (no_sound hg hy hx hy' xy yy.symm xy')
          (yes_sound hg hx hx' hy xx.symm xy.symm xy₁)
      · exact j.imp (no_sound hg hy' hx hy xy' yy xy) (yes_sound hg hx hx' hy' xx.symm xy'.symm xy₂)
      · exact k.imp (no_sound hg hy hx' hy' xy₁ yy.symm xy₂) (yes_sound hg hx' hx hy xx xy₁.symm xy)
      · exact l.imp (no_sound hg hy' hx' hy xy₂ yy xy₁) (yes_sound hg hx' hx hy' xx xy₂.symm xy')
    · simp [check] at h
  | un1 x a b c =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, differ4_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨hx, ha, hb, hc⟩, xa, xb, xc, ab, ac, bc⟩, p⟩, q⟩, r⟩, t⟩ := h
      have N := hg.names
      exact T.un1 (g x) (g a) (g b) (g c) (N.ne hx ha xa) (N.ne hx hb xb) (N.ne hx hc xc)
        (N.ne ha hb ab) (N.ne ha hc ac) (N.ne hb hc bc)
        (yes_sound hg hc hx ha xc ac xa p) (yes_sound hg hc hx hb xc bc xb q)
        (no_sound hg ha hx hb xa ab.symm xb r) (no_sound hg hb hx ha xb ab xa t)
    · simp [check] at h
  | un3 y a b c =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, differ4_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨hy, ha, hb, hc⟩, ya, yb, yc, ab, ac, bc⟩, p⟩, q⟩, r⟩, t⟩ := h
      have N := hg.names
      exact T.un3 (g y) (g a) (g b) (g c) (N.ne hy ha ya) (N.ne hy hb yb) (N.ne hy hc yc)
        (N.ne ha hb ab) (N.ne ha hc ac) (N.ne hb hc bc)
        (yes_sound hg ha hb hy ab.symm ya yb.symm p) (yes_sound hg hb ha hy ab yb ya.symm q)
        (no_sound hg hc ha hy ac yc ya.symm r) (no_sound hg hc hb hy bc yc yb.symm t)
    · simp [check] at h
  | split u x y t f iht ihf =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg hm he
      simp only [check, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hu, hx⟩, hy⟩, _⟩, _⟩, _⟩, h₁⟩, h₂⟩ := h
      by_cases k : T.β (g u) (g x) (g y)
      · refine iht _ none h₁ g ⟨hg.names, hg.tops, fun b hb => ?_, hg.full, hg.tri⟩ hm he
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨Nat.blt_eq.mp hu, Nat.blt_eq.mp hx, Nat.blt_eq.mp hy, by simpa using k⟩
        · exact hg.bits b hb
      · refine ihf _ none h₂ g ⟨hg.names, hg.tops, fun b hb => ?_, hg.full, hg.tri⟩ hm he
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨Nat.blt_eq.mp hu, Nat.blt_eq.mp hx, Nat.blt_eq.mp hy, by simpa using k⟩
        · exact hg.bits b hb
    · simp [check] at h
  | top v cs ih =>
    rintro s (_ | ⟨b₀, v', l⟩) h
    · intro g hg hm he
      simp only [check, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨hv, k⟩, h⟩ := h
      obtain ⟨A, B, C, t⟩ : ∃ a b c, IsTop T.β (g v) a b c := by
        rcases T.top (g v) with t | ⟨s₀, e, ne, _⟩
        · exact t
        cases ex with
        | false => simp [he.1 rfl] at e
        | true =>
          simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
            List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true] at k
          rcases k with rfl | k | ⟨⟨v', x, b⟩, hx, rfl, rfl⟩
          · rw [(he.2 rfl).1] at e
            exact absurd (Option.some.inj e) ne
          · exact (hg.tri v k).2
          · obtain ⟨b, c, t⟩ := ((hm _ hx).2.2).mpr rfl
            exact ⟨_, b, c, t⟩
      obtain ⟨p, hp, g', old, le, nm, h₁, h₂, h₃, t'⟩ := choices_sound hg.names hm hv t
      have pos : 0 < s.n := (Nat.zero_le v).trans_lt hv
      have gd := hg.extend le old nm (Or.inl pos)
      refine ih s (some (false, v, choices mem s.n v)) h p hp g' ⟨nm, fun q hq => ?_, gd.bits,
        gd.full, gd.tri⟩ (hm.extend le old) (he.extend le old)
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hv.trans_le le, h₁, h₂, h₃, t'⟩
      · exact gd.tops q hq
    · simp [check] at h
  | sink v cs r ihc ihr =>
    rintro s (_ | ⟨b₀, v', l⟩) h
    · intro g hg hm he
      simp only [check, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      obtain ⟨⟨⟨⟨rfl, hv⟩, v₀⟩, h₁⟩, h₂⟩ := h
      obtain ⟨e₀, pos⟩ := he.2 rfl
      rcases T.top (g v) with t | ⟨s₀, e, ne, full, X, xu, xs, bx⟩
      · refine ihr _ none h₂ g ⟨hg.names, hg.tops, hg.bits, hg.full, fun w hw => ?_⟩ hm he
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨hv, t⟩
        · exact hg.tri w hw
      · rw [e₀] at e
        obtain rfl := Option.some.inj e
        obtain ⟨i, g', hi, old, nm, iN, ei, _⟩ := hg.names.place X
        have le : s.n ≤ bif i == s.n then s.n + 1 else s.n := by cases i == s.n <;> simp
        have gd := hg.extend le old nm (Or.inl pos)
        have i₀ : i ≠ 0 := by
          rintro rfl
          rw [old _ pos] at ei
          exact xs ei.symm
        have iv : i ≠ v := by
          rintro rfl
          rw [old _ hv] at ei
          exact xu ei.symm
        refine ihc s (some (true, v, beaters s.n v)) h₁
          (i, 0, 0, bif i == s.n then s.n + 1 else s.n) ?_ g' ⟨nm, gd.tops, fun b hb => ?_,
            fun w hw => ?_, gd.tri⟩ (hm.extend le old) (he.extend le old)
        · unfold beaters
          rw [List.mem_flatMap]
          exact ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), by simp [i₀, iv]⟩
        · rcases List.mem_cons.mp hb with rfl | hb
          · refine ⟨hv.trans_le le, iN, pos.trans_le le, ?_⟩
            rw [old _ hv, ei, old _ pos]
            exact iff_of_true bx rfl
          · exact gd.bits b hb
        · rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨hv.trans_le le, ?_⟩
            rw [old _ hv, old _ pos]
            exact full
          · exact gd.full w hw
    · simp [check] at h
  | nil =>
    rintro s (_ | ⟨b₀, v, _ | ⟨p, l⟩⟩) h
    · simp [check] at h
    · intro p hp
      simp at hp
    · simp [check] at h
  | cons c r ihc ihr =>
    rintro s (_ | ⟨b₀, v, _ | ⟨p, l⟩⟩) h
    · simp [check] at h
    · simp [check] at h
    · simp only [check, Bool.and_eq_true] at h
      intro q hq g hg hm he
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ihc _ none h.1 g hg hm he
      · exact ihr s (some (b₀, v, l)) h.2 q hq g hg hm he

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

def seq : List Cert → Cert
  | [] => .nil
  | c :: r => .cons c (seq r)

namespace Data

def disjoint_1 : Cert := .top 3 (seq [
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e13 1 0 2 3,
    .un1 4 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjoint_2 : Cert := .top 3 (seq [
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjoint_3 : Cert := .top 2 (seq [
    disjoint_1,
    .split 3 0 1 (.e22 0 3 1 2) (.e22 0 2 1 3),
    disjoint_2,
    .un1 3 0 1 2,
    .split 3 0 1 (.e22 0 3 1 2) (.e22 0 2 1 3),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 3 0 1 2,
    .un1 4 0 1 2])

def disjoint_4 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .e13 2 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjoint_5 : Cert := .top 2 (seq [
    .e13 3 0 1 2,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    disjoint_4,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .e22 0 1 2 4,
    .e13 3 0 1 2,
    .un1 4 0 1 2,
    .e22 0 1 2 4,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def disjoint_6 : Cert := .top 2 (seq [
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .e22 0 1 2 3,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .split 4 1 2 (.e22 1 4 0 2) (.e22 0 1 2 4),
    .split 3 0 4 (.un3 4 0 3 1) (.split 4 1 3 (.un3 3 1 4 2) (.split 3 1 4 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 0 4 (.e22 0 1 4 5) (.split 5 1 4 (.e22 0 1 4 5) (.un1 1
    4 5 0))),
    .e22 0 1 2 5,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .e22 0 1 2 3,
    .e22 0 1 2 5,
    .e22 0 1 2 3,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2])

def disjoint_7 : Cert := .top 1 (seq [
    disjoint_3,
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 0 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split
    2 4 3 (.split 4 2 3 (.un3 3 2 4 0) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 4 3 0
    (.un3 0 3 4 1) (.split 2 4 1 (.e22 2 4 1 3) (.split 2 3 1 (.split 2 3 0 (.un1 3 0 1 2)
    (.split 2 4 0 (.sad 2 3 4 0 1) (.e22 3 4 0 2))) (.split 2 0 1 (.e22 0 3 1 2) (.split 2 0 4
    (.e22 0 2 1 4) (.split 4 0 1 (.e22 0 4 1 2) (.split 4 0 3 (.sad 4 0 2 1 3) (.split 4 3 1
    (.e22 3 4 1 2) (.split 2 3 4 (.e22 2 3 1 4) (.split 3 0 4 (.un3 4 0 3 2) (.un1 0 3 4
    1)))))))))))) (.e22 2 4 0 3))) (.split 3 4 2 (.split 4 1 3 (.e22 1 4 2 3) (.split 3 1 4
    (.split 4 0 3 (.split 2 0 3 (.split 2 0 4 (.split 2 0 1 (.split 2 3 1 (.split 3 0 1 (.split 3
    0 4 (.split 3 4 1 (.split 4 3 1 (.un3 1 3 4 0) (.split 2 3 4 (.un1 3 1 4 2) (.e22 0 3 2 4)))
    (.sad 3 0 4 1 2)) (.e22 0 2 3 4)) (.e22 0 2 1 3)) (.e22 0 3 1 2)) (.e22 0 2 1 4)) (.split 2 1
    4 (.split 3 2 4 (.split 2 1 3 (.e22 1 2 3 4) (.sad 2 0 1 3 4)) (.e22 1 2 3 4)) (.un3 4 0 1
    2))) (.e22 0 4 2 3)) (.un3 3 0 1 4)) (.un1 1 3 4 0))) (.un1 4 2 3 1))) (.un1 2 1 4 0))) (.un1
    2 0 3 1)),
    disjoint_5,
    disjoint_6])

def disjoint_8 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjoint_9 : Cert := .top 2 (seq [
    disjoint_8,
    .e22 0 1 2 4,
    .e13 3 0 1 2,
    .e22 0 1 2 4,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .e13 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def disjoint_10 : Cert := .top 2 (seq [
    .split 3 0 2 (.e22 0 3 1 2) (.e22 0 1 2 3),
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 0 3 (.e22 0 2 3 4) (.split 4 2 3 (.e22 0 2 3 4) (.un1 2
    3 4 0))),
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .split 3 0 5 (.un3 5 0 3 2) (.split 3 1 5 (.e22 0 1 3 5) (.un3 5 0 1 3)),
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .split 3 0 5 (.un3 5 0 3 2) (.split 3 1 5 (.e22 0 1 3 5) (.un3 5 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2])

def disjoint_11 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 2 0 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjoint_12 : Cert := .top 3 (seq [
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjoint_13 : Cert := .top 2 (seq [
    disjoint_11,
    .e22 0 3 1 2,
    disjoint_12,
    .split 3 2 1 (.split 3 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split
    4 3 1 (.split 3 2 4 (.e22 2 3 1 4) (.un1 2 3 4 0)) (.un3 1 2 3 4)))) (.un1 4 1 3 2)) (.e22 0
    2 1 3),
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 3 0 2 (.e22 0 3 1 2) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 4 2 (.e22 3
    4 1 2) (.split 4 0 2 (.e22 0 4 2 3) (.un1 0 2 4 1)))) (.un1 4 0 3 2)),
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def disjoint_14 : Cert := .top 1 (seq [
    disjoint_9,
    disjoint_10,
    disjoint_13,
    .split 3 0 2 (.split 2 0 1 (.split 2 0 4 (.e22 0 2 1 4) (.split 4 2 1 (.split 2 4 0 (.split 2
    4 1 (.un3 1 2 4 0) (.e22 2 4 0 1)) (.e22 2 4 0 1)) (.e22 0 2 1 4))) (.e22 0 3 1 2)) (.split 2
    0 3 (.e22 0 1 2 3) (.un1 0 2 3 1))])

def disjoint_15 : Cert := .top 0 (seq [
    disjoint_7,
    disjoint_14])

def disjoint : Cert := disjoint_15

def step_1 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 2 3 5,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3])

def step_2 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .split 3 2 4 (.e22 2 3 1 4) (.e31 4 1 2 3),
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 5 (.un3 5 1 4 3) (.split 5 1 2 (.e22 1 5 2 3) (.split 5 1 4 (.split 5 3 2 (.split
    5 3 4 (.un3 4 3 5 1) (.sad 5 1 3 2 4)) (.un1 3 2 5 0)) (.un1 1 4 5 0))),
    .split 3 5 1 (.split 5 2 1 (.split 5 2 3 (.un3 3 2 5 0) (.split 5 2 7 (.e22 2 5 3 7) (.split
    5 3 1 (.un3 1 3 5 0) (.split 5 3 7 (.sad 5 2 3 1 7) (.un3 7 2 3 5))))) (.e22 2 3 1 5)) (.un1
    5 1 3 2),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 6 1 3 (.split 6 3 1 (.un3 1 3 6 0) (.split
    6 3 2 (.e22 3 6 1 2) (.split 3 1 2 (.e22 1 3 2 6) (.e22 1 6 2 3)))) (.un1 1 3 6 0)) (.un1 6 1
    2 3))])

def step_3 : Cert := .top 2 (seq [
    .split 3 4 0 (.split 3 4 2 (.un1 4 0 2 3) (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 2 (.e22 1
    4 2 3) (.split 4 1 3 (.e22 1 4 0 3) (.split 4 3 2 (.split 3 1 4 (.e22 1 3 2 4) (.un1 1 3 4
    0)) (.un1 3 2 4 0)))))) (.un1 4 0 3 1),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 4 0 (.split 3 5 1 (.split 4 1 0 (.un3 0 1 4 2) (.split
    4 1 3 (.e22 1 4 0 3) (.split 5 1 3 (.split 5 3 1 (.un3 1 3 5 0) (.split 1 5 0 (.split 3 1 0
    (.split 3 1 4 (.e22 1 3 0 4) (.un1 1 3 4 0)) (.e22 1 5 0 3)) (.e22 3 5 0 1))) (.un1 1 3 5
    0)))) (.un1 5 1 3 2)) (.un1 4 0 3 1)),
    step_1,
    .split 3 0 1 (.split 3 0 2 (.e22 0 3 1 2) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 2 5 (.e22 0
    2 3 5) (.un3 5 0 2 3)))) (.un1 0 1 3 2),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 3 2 4 (.split 3 4 1
    (.un3 1 3 4 0) (.split 4 2 1 (.e22 2 4 1 3) (.e22 2 3 1 4))) (.un3 4 2 5 3)) (.e22 3 5 1 4)))
    (.split 3 1 4 (.e22 1 3 4 5) (.split 4 1 3 (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 5
    (.split 3 2 4 (.e22 2 3 4 5) (.e22 1 2 3 4)) (.un1 3 4 5 0))) (.un1 1 3 4 0)))) (.e31 4 1 2
    5)) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    step_2,
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.un3 5
    1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 3 1 (.split 4 6 1 (.split 5 1 4 (.split 6 1 4
    (.split 6 4 1 (.un3 1 4 6 0) (.split 3 1 4 (.split 3 1 6 (.e22 1 3 4 6) (.split 3 4 1 (.un3 1
    3 4 0) (.split 3 6 1 (.split 5 3 4 (.split 6 4 3 (.e22 4 6 1 3) (.split 3 4 6 (.split 3 5 4
    (.un3 4 3 5 1) (.split 3 5 6 (.sad 3 1 5 4 6) (.sad 3 4 5 1 6))) (.un1 4 3 6 1))) (.e22 1 3 4
    5)) (.e22 4 6 1 3)))) (.un1 1 3 4 0))) (.un1 1 4 6 0)) (.un1 1 4 5 0)) (.un1 6 1 4 2)) (.un1
    3 1 4 2))))) (.un1 5 1 3 2)),
    .split 3 5 1 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2
    5 0) (.split 5 2 4 (.split 5 3 1 (.un3 1 3 5 0) (.split 5 3 2 (.split 5 4 1 (.un3 1 4 5 0)
    (.split 5 4 2 (.e13 4 1 2 5) (.split 5 1 2 (.e22 1 4 2 5) (.split 5 2 1 (.split 5 3 4 (.split
    5 4 3 (.sad 5 2 4 1 3) (.split 3 4 5 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 4 3 5
    (.un3 5 3 4 2) (.e13 3 1 4 5)) (.e22 3 5 1 4))) (.un1 4 3 5 1))) (.sad 5 1 3 2 4)) (.e22 2 5
    1 4))))) (.un1 3 2 5 0))) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1 4 2))) (.un1 5 1 3 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2 5 0) (.split
    5 3 2 (.split 5 4 1 (.un3 1 4 5 0) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 2) (.split 5 4 2
    (.split 2 4 1 (.e13 4 1 2 5) (.e22 4 5 1 2)) (.e22 3 4 2 5))) (.split 5 4 3 (.split 5 2 1
    (.sad 5 2 4 1 3) (.split 5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5))))
    (.un1 4 3 5 1)))) (.un1 3 2 5 0))) (.un1 1 4 5 0)) (.un1 5 1 4 2))])

def step_4 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e13 3 0 1 2,
    .split 2 1 3 (.e22 1 2 0 3) (.e31 3 0 1 2),
    .e13 3 0 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e31 3 1 2 4)) (.un1
    1 3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3
    2 4 0) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 5 2 4 (.un3 4 2 5 1) (.un1 2 4 5 0))))) (.un1 1
    3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.split 2 1 3 (.e22 1
    2 3 5) (.e31 3 1 2 5))) (.un1 1 3 5 0))])

def step_5 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split 4 2 3 (.un3 3 2 4 0) (.split 4 3 2 (.split
    5 1 3 (.un3 3 1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 3 2 5 (.split 3 4 1
    (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 1 (.un3
    1 3 4 0) (.split 4 3 5 (.sad 4 2 3 1 5) (.un3 5 2 3 4))))) (.un1 1 3 4 0)) (.e22 2 4 1 3))
    (.e31 5 1 2 3)) (.un1 1 3 5 0)))) (.un1 3 2 4 0))) (.un1 2 1 4 0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 3 2 (.split 5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4
    1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5)
    (.un1 1 4 5 0)) (.un1 1 3 4 0)) (.un1 1 3 5 0))))) (.un1 3 2 4 0)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2 3 5 1)
    (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5) (.sad
    3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)) (.un1 3 2 5 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 1) (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2
    3 5 1) (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5)
    (.sad 3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)))) (.un1 1 4 6 0)) (.un1 3 2 5 0)))))),
    .split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 3 1 (.split
    5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4 1 5 2) (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1
    (.split 5 6 1 (.split 6 1 5 (.split 6 5 1 (.un3 1 5 6 0) (.split 3 1 4 (.split 3 1 5 (.split
    4 1 5 (.split 4 1 6 (.e22 1 4 5 6) (.split 4 5 1 (.un3 1 4 5 0) (.split 4 6 1 (.split 6 5 4
    (.e22 5 6 1 4) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 1)
    (.split 4 3 6 (.sad 4 1 3 5 6) (.split 4 5 6 (.sad 4 3 5 1 6) (.un1 5 4 6 1)))) (.sad 3 1 4 2
    5)))) (.e22 5 6 1 4)))) (.un1 1 4 5 0)) (.un1 1 3 5 0)) (.un1 1 3 4 0))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 4 1 5 2))))) (.un1 3 1 4 2)))) (.un1 4 2 3 1),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 3 (.un3 3 2 6 0) (.split 6 2 5 (.split 6 3 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2
    (.e13 5 1 2 6) (.split 3 2 5 (.split 3 6 5 (.split 6 1 2 (.e22 1 5 2 6) (.split 6 3 5 (.un3 5
    3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6 3 5)) (.un1 2 3 5 1)))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))
    (.un1 1 5 6 0)) (.un1 6 1 5 2))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 5 1 6 (.un3 6 1 5 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 6 1 4 (.split 6 1 5 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4
    (.un3 4 2 6 1) (.split 6 2 5 (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 2 5 (.split
    3 6 5 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 3 5 (.un3 5 3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6
    3 5)) (.un1 2 3 5 1))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 1 4 6 0))))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 1 (.split 4 6 1 (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 4 (.split 6 1 5 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 2 1 4 (.e22 1
    2 4 6) (.split 2 4 1 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 2 1 (.split 6 4 5 (.split 6 5 4
    (.sad 6 2 5 1 4) (.split 4 5 6 (.split 4 6 5 (.un3 5 4 6 1) (.split 5 4 1 (.split 5 4 6 (.un3
    6 4 5 2) (.e13 4 1 5 6)) (.e22 4 6 1 5))) (.un1 5 4 6 1))) (.sad 6 1 4 2 5)) (.un3 1 2 4 6)))
    (.e22 4 6 1 2)))) (.un1 4 2 6 1)))) (.un1 1 5 6 0)) (.un1 1 4 6 0)) (.un1 6 1 5 2))) (.un1 6
    1 4 2)) (.un1 2 1 4 0)))])

def step_6 : Cert := .top 1 (seq [
    step_3,
    step_4,
    step_5])

def step_7 : Cert := .top 2 (seq [
    .e22 0 2 1 4,
    .e22 0 2 1 4,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 3 1 (.split 4 5 1 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3
    (.un3 3 2 5 1) (.split 5 4 2 (.split 3 2 5 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 3 (.sad 4
    1 5 2 3) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 2 4 (.e22 2 3 1 4) (.split 4 2 3 (.sad 4 2 5
    1 3) (.un1 2 3 4 0)))))) (.un1 2 3 5 0)) (.e22 1 4 2 5)))) (.un1 1 2 5 0)) (.e22 2 5 1 4))
    (.un1 3 1 4 0))))) (.un1 1 2 4 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))])

def step_8 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 1 5 (.un3 5 1 4 2) (.split
    4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 4 5 1 (.split 5 1 2
    (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split
    3 2 4 (.split 3 4 2 (.un3 2 3 4 0) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 3 1 (.split 5 1 3
    (.un1 1 3 4 5) (.split 5 2 3 (.sad 5 1 2 3 4) (.split 5 3 1 (.split 5 3 2 (.split 3 1 2
    (.split 3 1 5 (.e22 1 3 2 5) (.split 3 2 1 (.un1 2 1 4 3) (.split 3 2 5 (.split 3 4 5 (.sad 3
    1 4 2 5) (.sad 3 2 4 1 5)) (.un1 2 3 5 0)))) (.un3 2 1 4 3)) (.sad 5 3 4 1 2)) (.un3 1 3 4
    5)))) (.e13 3 1 2 4)))) (.un1 2 3 4 0)) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 1 2 5 0))
    (.un1 5 1 4 2)) (.e22 1 3 2 4))))) (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 5 3 2 (.split 3 2 5
    (.split 3 5 2 (.un3 2 3 5 0) (.split 5 1 3 (.e31 3 1 2 5) (.split 5 3 1 (.split 3 1 2 (.split
    3 1 4 (.e22 1 3 2 4) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 4 1 (.split 3 5 4 (.sad 3 1 5 2
    4) (.split 4 2 3 (.e22 2 4 1 3) (.split 3 2 4 (.sad 3 2 5 1 4) (.un1 2 3 4 0)))) (.e22 2 4 1
    3)))) (.e22 1 5 2 3)) (.e13 3 1 2 5)))) (.un1 2 3 5 0)) (.e22 1 3 2 5)))) (.un1 1 2 5 0)))
    (.un1 1 2 4 0)) (.un1 5 1 3 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split 3 4 1 (.split 3 5 1 (.split
    4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 2 1
    (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 3 2 4 (.split 3 2 5 (.split 3 4 2 (.un3 2
    3 4 0) (.split 3 1 2 (.split 3 2 1 (.un1 2 1 4 3) (.split 3 4 5 (.sad 3 1 4 2 5) (.sad 3 2 4
    1 5))) (.un3 2 1 4 3))) (.un1 2 3 5 0)) (.un1 2 3 4 0)))) (.e22 1 3 2 4)))) (.un1 1 2 4 0))
    (.un1 5 1 3 2)) (.un1 4 1 3 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2)))])

def step_9 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split
    5 1 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 4 1 (.split 3 2 4
    (.e22 2 3 1 4) (.split 4 1 5 (.split 4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.sad 4 1 2 3 5))
    (.un1 2 3 4 0)) (.un1 1 4 5 0))) (.e22 2 4 1 5)))) (.un1 1 2 5 0)) (.un1 3 1 4 0)))) (.un1 1
    2 4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split 4 1 5 (.sad 4 1 2 3
    5) (.un1 1 4 5 0)))) (.un1 2 3 4 0)))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 6 (.un3 6
    1 4 2) (.split 4 2 3 (.split 4 3 1 (.split 4 3 2 (.un3 2 3 4 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 3 4) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 3 6 (.sad 4 1 3 2 6) (.sad 4 2 3 1 6)) (.un1 2 4 6 0))) (.un1 1 2 4 0)) (.e22
    3 4 1 2))))) (.un1 3 1 4 0)) (.un1 2 3 4 0)))) (.un1 4 2 3 1)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 1 2 (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 2 (.split 4 6 1 (.split 5 1 2 (.split 5
    1 6 (.e22 1 5 2 6) (.split 5 4 1 (.split 5 4 2 (.un3 2 4 5 0) (.split 5 4 6 (.sad 5 1 4 2 6)
    (.split 6 1 5 (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 5 (.e13 4 1 5 6) (.e22 1 4 5 6)))
    (.un1 1 5 6 0)))) (.un1 4 1 5 2))) (.un1 1 2 5 0)) (.un1 6 1 4 2)) (.e22 1 5 2 4))) (.un1 1 2
    4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def step_10 : Cert := .top 1 (seq [
    step_7,
    step_8,
    step_9])

def step_11 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 4 2 3 0,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .split 4 0 2 (.un3 2 0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 0 5 (.e22 0 4 3 5) (.split
    4 2 5 (.un3 5 2 4 3) (.split 4 5 2 (.split 5 0 4 (.e22 0 5 2 4) (.split 5 2 4 (.e22 0 2 4 5)
    (.un1 2 4 5 1))) (.un1 5 2 4 3))))),
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def step_12 : Cert := .top 3 (seq [
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.un3 5 2 4 3) (.split 4 5 1 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.un1 2 4 5 1))) (.e22 2 5 1 4))),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.un3 5 2 4 3) (.split 4 5 1 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.un1 2 4 5 1))) (.e22 2 5 1 4))),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3)])

def step_13 : Cert := .top 2 (seq [
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    step_11,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    step_12,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1
    2 4 5) (.e31 4 1 2 5))) (.un1 1 4 5 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1
    2 4 5) (.e31 4 1 2 5))) (.un1 1 4 5 0))])

def step_14 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 2 1 4 (.e22 1 2 0 4) (.split 4 0 2 (.un3 2 0 4 1) (.split 4 1 2 (.split 1 0 4 (.e22 0
    1 2 4) (.e31 4 0 1 2)) (.un1 1 2 4 0))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 4 2 1 (.un3 1 2 4 0) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.un3 4 2 5 0) (.split
    5 4 1 (.split 4 2 5 (.e22 2 4 1 5) (.un1 2 4 5 1)) (.e22 2 4 1 5)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    4 1 5 (.e31 5 1 2 4) (.un1 1 4 5 0)))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 5 1 2 (.split 5 2 4 (.un3 4 2 5 0) (.split 5 4 2 (.split 4 2 5 (.split 4 5 2 (.un3 2 4
    5 1) (.split 2 1 4 (.e22 1 2 4 5) (.e22 1 5 2 4))) (.un1 2 4 5 1)) (.un1 4 2 5 0))) (.un1 1 2
    5 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    4 1 5 (.e31 5 1 2 4) (.un1 1 4 5 0)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def step_15 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 3) (.split 4 5 0 (.split
    5 1 0 (.un3 0 1 5 2) (.split 5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0))) (.e22 1 5 0 4)))) (.un1 5
    0 1 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def step_16 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def step_17 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4 3 5 0) (.e31 4 1 3 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split
    4 2 6 (.e22 2 4 3 6) (.split 4 6 1 (.split 6 1 4 (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))
    (.un1 1 4 6 0)) (.un1 6 1 4 3))))),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4 3 5 0) (.e31 4 1 3 5)) (.un1
    1 4 5 0)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4
    3 5 0) (.e31 4 1 3 5)) (.un1 1 4 5 0))),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def step_18 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .un1 4 2 3 0,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def step_19 : Cert := .top 2 (seq [
    step_15,
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 0 (.un3 0 1 5 2) (.split 5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0))) (.e22 1 5 0 4)))) (.e22 2
    5 0 1),
    step_16,
    .split 1 0 5 (.e22 0 1 2 5) (.split 1 5 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0
    3 2 5) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split 3 2 0 (.split 3 5 0
    (.split 5 0 3 (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 3 (.e22 1 5 0 3) (.e22 0 1 3 5)))
    (.un1 0 3 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1)))))) (.e22 2 5 0 1)),
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0)) (.e22 1 5 0 4)))) (.un1 5 0 1 2),
    .split 2 3 1 (.split 3 0 1 (.split 3 0 5 (.un3 5 0 3 2) (.split 3 2 0 (.split 3 2 1 (.e22 2 3
    0 1) (.split 3 2 5 (.sad 3 0 2 1 5) (.split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1)))) (.un1 2 0
    3 1))) (.un1 0 1 3 2)) (.un1 3 1 2 0),
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0)) (.e22 1 5 0 4)))) (.un1 5 0 1 2),
    step_17,
    step_18,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 0) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.split 4 5 2 (.e22 4 5 1 2) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5
    1 6))) (.e22 1 2 4 6))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 1 4 6 0)) (.un1 4 2 5 0))))
    (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    .split 2 3 1 (.split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 1 5 (.un3 5 1
    4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 3 2 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0)
    (.split 5 2 3 (.un3 3 2 5 0) (.split 5 2 4 (.un3 4 2 5 0) (.split 5 3 2 (.split 3 2 5 (.split
    4 2 5 (.split 4 3 1 (.split 4 3 5 (.split 5 3 1 (.split 3 2 1 (.e22 2 3 1 5) (.split 3 4 5
    (.un3 5 3 4 2) (.sad 3 2 4 1 5))) (.e13 3 1 2 5)) (.sad 4 2 3 1 5)) (.e13 3 1 2 4)) (.e22 1 2
    4 5)) (.un1 2 3 5 1)) (.un1 3 2 5 0))))) (.un1 1 4 5 0)) (.e22 1 3 2 4)))) (.un1 1 2 4 0))
    (.un1 4 1 3 2))) (.un1 3 1 2 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 0) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.split 4 5 2 (.e22 4 5 1 2) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5
    1 6))) (.e22 1 2 4 6))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 1 4 6 0)) (.un1 4 2 5 0))))
    (.un1 1 4 5 0)) (.un1 5 1 4 2)))])

def step_20 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .split 4 1 2 (.split 4 1 3 (.un1 1 2 3 4) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split
    4 3 1 (.split 4 3 5 (.un3 5 3 4 1) (.split 5 1 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 4 1 5
    (.split 4 2 5 (.sad 4 2 3 1 5) (.sad 4 1 2 3 5)) (.un1 1 4 5 0))) (.un1 1 2 5 0))) (.un3 1 2
    3 4)) (.e22 1 2 3 4)))) (.un1 1 2 4 0),
    .e13 5 1 2 3,
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .e22 1 5 2 3,
    .e13 5 1 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .e22 1 5 2 3,
    .split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 4 (.e22 1 5 2 4) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 4 1 (.split 4 1 5 (.split 4 2 5
    (.e22 2 4 1 5) (.split 4 1 3 (.un1 1 3 5 4) (.split 4 2 3 (.sad 4 1 2 3 5) (.e22 1 2 3 4))))
    (.un1 1 4 5 0)) (.e22 2 4 1 5))))) (.un1 1 2 5 0))) (.un1 1 2 4 0),
    .split 2 6 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 6 (.un3 6 2 5 3) (.split 5 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.un1 2 5 6 1))) (.e22 2 6 1 5)))) (.e22 3
    6 1 2),
    .e22 1 5 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .e13 5 1 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .split 4 1 2 (.split 4 1 3 (.un1 1 2 3 4) (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 4 (.e22 1 5 2 4) (.split 5 4 3 (.split 4 1 5 (.e22 1 4 3 5) (.un1 1 4 5 0)) (.un1 4 3 5
    0)))) (.un1 1 2 5 0))) (.un1 1 2 4 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split 4 3 5 (.un3 5 3 4 1) (.split 4 2 5 (.sad 4
    2 3 1 5) (.un3 5 2 3 4))) (.un3 1 2 3 4)),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 2 6 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 6 (.un3 6 2 5 3) (.split 5 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.un1 2 5 6 1))) (.e22 2 6 1 5)))) (.un1 6
    1 2 3),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 6 (.e22 1 5 2 6) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.split 5 6 1 (.split 5 6 3
    (.split 6 1 5 (.e22 1 6 3 5) (.un1 1 5 6 0)) (.sad 5 2 6 1 3)) (.e22 2 6 1 5)) (.un1 2 3 5
    1))))) (.un1 1 2 5 0)) (.un1 6 1 2 3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def step_21 : Cert := .top 2 (seq [
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split 3 2 0 (.split 3 2 1 (.e22 2 3 0 1) (.split
    3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2) (.split 4 0 3
    (.e22 0 4 2 3) (.split 1 3 0 (.split 3 0 4 (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 4 (.sad 3
    1 2 0 4) (.sad 3 0 1 2 4))) (.un1 0 3 4 2)) (.e22 2 3 0 1)))) (.un1 0 1 4 2)) (.un1 4 2 3
    0)))) (.un1 2 0 3 1)) (.e22 0 1 2 3)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 3 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.un3 5
    0 3 1) (.split 3 1 2 (.split 3 2 0 (.split 3 2 1 (.e22 2 3 0 1) (.split 5 2 3 (.un3 3 2 5 0)
    (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 2 5 (.sad 3 0 2 1 5) (.un1 2 3 5 1))
    (.un1 0 1 3 2))))) (.un1 2 0 3 1)) (.e22 0 1 2 3)))) (.un1 3 1 2 0)),
    .split 1 6 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 6 0 (.split
    6 1 0 (.un3 0 1 6 2) (.split 6 1 4 (.e22 1 6 0 4) (.un1 1 4 6 0))) (.e22 1 6 0 4)))) (.e22 2
    6 0 1),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    step_20,
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 1 (.split 3 2 5 (.e22 2
    3 1 5) (.un1 2 3 5 1)) (.un1 3 1 5 0))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 4 6 1 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 2 (.split 2 1 4
    (.e22 1 2 4 6) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2
    4 1 5) (.split 4 2 6 (.split 4 5 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 4 1 5 (.sad 4 1 2 5
    6) (.un1 1 4 5 0))) (.e22 1 5 2 4)) (.e22 1 2 4 6)))) (.un1 1 2 4 0)) (.e22 4 6 1 2))) (.un1
    4 2 6 0)))) (.un1 1 4 6 0))) (.un1 1 2 5 0)) (.un1 6 1 4 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 2 3 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 1 (.split
    3 2 5 (.e22 2 3 1 5) (.un1 2 3 5 1)) (.un1 3 1 5 0)))) (.un1 3 1 2 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def step_22 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 4 0 5 (.un3 5 0 4 1) (.split 4 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5
    1 2) (.split 5 0 4 (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 4 (.e22 1 5 0 4)
    (.sad 5 0 1 2 4)) (.un1 1 2 5 0))) (.un1 0 4 5 2))) (.un1 0 1 5 2)) (.un1 5 0 4 1))) (.un1 5
    0 2 1),
    .split 1 0 6 (.e22 0 1 2 6) (.split 6 0 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 0 2 6 (.e22 0
    2 1 6) (.e31 6 0 1 2))) (.un1 0 1 6 2)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 0 5 2 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 1 0 (.un3 0
    1 3 2) (.split 3 2 0 (.split 3 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split 5 0 3
    (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 3 (.e22 1 5 0 3) (.sad 5 0 1 2 3))
    (.un1 1 2 5 0))) (.un1 0 3 5 2))) (.un1 0 1 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1))))) (.un1 5
    0 2 1),
    .split 1 0 6 (.e22 0 1 2 6) (.split 1 6 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 6 (.e22 0
    3 2 6) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 6 (.un3 6 1 3 2) (.split 3 2 0 (.split 3 6 0
    (.split 6 0 3 (.split 6 1 0 (.un3 0 1 6 2) (.split 6 1 3 (.e22 1 6 0 3) (.e22 0 1 3 6)))
    (.un1 0 3 6 2)) (.e22 2 6 0 3)) (.un1 2 0 3 1)))))) (.e22 2 6 0 1)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 1 0 6 (.e22 0 1 2 6) (.split 1 6 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 6 (.e22 0
    3 2 6) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 6 (.un3 6 1 3 2) (.split 3 2 0 (.split 3 6 0
    (.split 6 0 3 (.split 6 1 0 (.un3 0 1 6 2) (.split 6 1 3 (.e22 1 6 0 3) (.e22 0 1 3 6)))
    (.un1 0 3 6 2)) (.e22 2 6 0 3)) (.un1 2 0 3 1)))))) (.e22 2 6 0 1)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 1 0 (.un3 0
    1 3 2) (.split 3 2 0 (.split 3 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split 5 0 3
    (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 3 (.e22 1 5 0 3) (.sad 5 0 1 2 3))
    (.un1 1 2 5 0))) (.un1 0 3 5 2))) (.un1 0 1 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1))))) (.un1 5
    0 2 1),
    .split 2 3 1 (.split 3 0 1 (.split 3 0 6 (.un3 6 0 3 2) (.split 3 2 0 (.split 3 2 1 (.e22 2 3
    0 1) (.split 3 2 6 (.sad 3 0 2 1 6) (.split 6 2 3 (.un3 3 2 6 0) (.un1 2 3 6 1)))) (.un1 2 0
    3 1))) (.un1 0 1 3 2)) (.un1 3 1 2 0),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 4
    (.un3 4 2 5 0) (.split 3 2 4 (.split 3 4 2 (.un3 2 3 4 1) (.split 4 1 3 (.e31 3 1 2 4)
    (.split 4 3 1 (.split 3 1 2 (.split 3 1 5 (.e22 1 3 2 5) (.split 3 2 1 (.e22 2 3 1 4) (.split
    3 4 5 (.sad 3 1 4 2 5) (.split 3 5 1 (.split 3 5 4 (.split 5 2 3 (.e22 2 5 1 3) (.split 5 3 4
    (.un3 4 3 5 0) (.split 5 4 3 (.split 3 2 5 (.sad 3 2 4 1 5) (.split 4 2 5 (.e22 2 4 3 5)
    (.split 4 3 5 (.e22 2 3 4 5) (.un1 3 4 5 1)))) (.un1 4 3 5 0)))) (.sad 3 2 5 1 4)) (.e22 2 5
    1 3))))) (.e22 1 4 2 3)) (.e13 3 1 2 4)))) (.un1 2 3 4 1)))) (.un1 1 2 5 0)) (.e22 1 3 2
    4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 4 5 2 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1 (.split 5 6 1 (.split 6 1 5 (.split 6
    2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 2 1 5 (.e22 1 2 5 6)
    (.split 2 5 1 (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 6 (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 6 (.sad 5 1 4 2 6) (.sad 5 2 4 1 6))) (.e22 1
    2 5 6))) (.un1 1 2 5 0))) (.e22 5 6 1 2))) (.un1 5 2 6 1)))) (.un1 1 5 6 0)) (.un1 6 1 5 2))
    (.un1 4 1 5 2))) (.un1 5 2 4 1),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 1 2 (.split 4 2 3 (.split 4 2 5 (.un3 5 2
    4 1) (.split 4 3 2 (.un3 2 3 4 1) (.split 5 1 4 (.un3 4 1 5 2) (.split 3 1 2 (.e22 1 3 2 4)
    (.split 4 1 3 (.un1 1 2 3 4) (.split 4 1 5 (.sad 4 1 2 3 5) (.un1 1 4 5 0))))))) (.un1 2 3 4
    1)) (.un1 1 2 4 0)) (.un1 4 2 3 0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 3 4) (.split 2 4 1
    (.split 3 2 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.split 4 3 1 (.split
    4 3 6 (.split 1 4 6 (.split 4 1 6 (.un3 6 1 4 2) (.sad 4 1 3 2 6)) (.e22 2 4 1 6)) (.sad 4 2
    3 1 6)) (.un3 1 2 3 4)) (.un1 2 4 6 1))) (.un1 1 2 4 0)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))))
    (.un1 2 3 4 1)) (.un1 4 2 3 0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split 6 2 1 (.un3 1
    2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 3 2 1 (.split 3 2 6 (.e22 2 3 1 6) (.un1 2 3 6
    1)) (.e22 2 4 1 3)))) (.un1 2 3 4 1))),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 2 4 1 (.split 3 2 1 (.split 3 2 6
    (.e22 2 3 1 6) (.un1 2 3 6 1)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))) (.un1 2 3 4 1)) (.un1 4 2 3
    0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 2 4 1 (.split 3 2 1 (.split 3 2 6
    (.e22 2 3 1 6) (.un1 2 3 6 1)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))) (.un1 2 3 4 1)) (.un1 4 2 3
    0)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 3 1 (.split 3 1 4 (.un3 4 1 3 2) (.split 3 1 6 (.un3 6
    1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3)
    (.split 4 3 2 (.split 6 2 3 (.un3 3 2 6 0) (.split 3 2 4 (.split 3 2 6 (.split 3 4 2 (.un3 2
    3 4 1) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 3 1 (.split 3 1 2 (.split 3 2 1 (.e22 2 3 1 4)
    (.split 3 4 6 (.sad 3 1 4 2 6) (.sad 3 2 4 1 6))) (.e22 1 4 2 3)) (.e13 3 1 2 4)))) (.un1 2 3
    6 1)) (.un1 2 3 4 1))) (.e22 1 3 2 4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)))) (.un1 3 1 2 0)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 3 1 4 (.un3 4 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split
    3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2
    (.split 4 5 2 (.split 5 1 2 (.split 5 2 3 (.un3 3 2 5 0) (.split 5 4 1 (.split 3 4 2 (.un3 2
    3 4 1) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 3 (.e31 3 1 2 5)
    (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 3 (.sad 5 1 4 2 3) (.split 3 1 2 (.split 3 4 5 (.sad
    3 1 4 2 5) (.un1 4 3 5 0)) (.e22 1 4 2 3)))))))) (.un1 4 1 5 2))) (.un1 1 2 5 0)) (.un1 5 2 4
    1)) (.e22 1 3 2 4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)))),
    .split 4 5 2 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1 (.split 5 6 1 (.split 6 1 5 (.split 6
    2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 2 1 5 (.e22 1 2 5 6)
    (.split 2 5 1 (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 6 (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 6 (.sad 5 1 4 2 6) (.sad 5 2 4 1 6))) (.e22 1
    2 5 6))) (.un1 1 2 5 0))) (.e22 5 6 1 2))) (.un1 5 2 6 1)))) (.un1 1 5 6 0)) (.un1 6 1 5 2))
    (.un1 4 1 5 2))) (.un1 5 2 4 1),
    .split 2 3 1 (.split 3 5 1 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 3 2 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 5
    (.un3 5 2 6 1) (.split 6 3 2 (.split 3 2 6 (.split 5 2 6 (.split 5 3 1 (.split 5 3 6 (.split
    6 3 1 (.split 3 2 1 (.e22 2 3 1 6) (.split 3 5 6 (.un3 6 3 5 2) (.sad 3 2 5 1 6))) (.e13 3 1
    2 6)) (.sad 5 2 3 1 6)) (.e13 3 1 2 5)) (.e22 1 2 5 6)) (.un1 2 3 6 1)) (.un1 3 2 6 0)))))
    (.un1 1 5 6 0)) (.un1 3 2 5 0)))) (.un1 5 1 3 2)) (.un1 3 1 2 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 1 7 (.un3 7 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 7 1 5 (.split 7 2 5
    (.un3 5 2 7 1) (.split 2 1 5 (.e22 1 2 5 6) (.split 2 5 1 (.split 5 1 2 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 7 (.split 5 6 2 (.e22 5 6 1 2) (.split 5 6 7 (.sad 5 1 6 2 7) (.sad 5 2 6
    1 7))) (.e22 1 2 5 7))) (.un1 1 2 5 0)) (.e22 5 6 1 2)))) (.un1 1 5 7 0)) (.un1 5 2 6 1))))
    (.un1 1 5 6 0)) (.un1 6 1 5 2)))])

def step_23 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 5 1 3 (.un3 3 1 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .split 5 1 2 (.un3 2 1 5 3) (.un1 1 2 5 0),
    .split 5 1 2 (.un3 2 1 5 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.e22 1 4 2 6) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split 4 6 1 (.split 4 6 3
    (.split 6 1 4 (.e22 1 6 3 4) (.un1 1 4 6 0)) (.sad 4 2 6 1 3)) (.e22 2 6 1 4)) (.un1 2 3 4
    1))))) (.un1 1 2 4 0)) (.un1 6 1 2 3)),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3)])

def step_24 : Cert := .top 2 (seq [
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 2 (.un3 2
    0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2 3 4 1)))) (.un1 4 2
    3 0))),
    .split 0 5 2 (.split 3 0 5 (.un3 5 0 3 1) (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split
    5 0 3 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.sad 5 0 1 2 3)) (.un1 1 2 5 0)) (.un1 0 3
    5 2))) (.un1 0 1 5 2))) (.un1 5 0 2 1),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    step_23,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.un3 4
    2 5 0) (.split 5 2 6 (.sad 5 1 2 4 6) (.split 6 1 5 (.split 6 2 5 (.un3 5 2 6 1) (.e22 1 2 5
    6)) (.un1 1 5 6 0))))) (.un1 1 4 5 0)),
    .split 3 4 2 (.split 4 1 2 (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 3 1 (.split 4 3 2 (.un3 2 3 4 1) (.split 4 3 6 (.sad 4 1 3 2 6) (.split 4 6 1 (.split 6 2 1
    (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.split 4 2 6 (.sad 4 2 3 1 6) (.un1 2 4 6 1))))
    (.e22 2 6 1 4)))) (.un1 3 1 4 2)))) (.un1 1 2 4 0)) (.un1 4 2 3 0),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split
    4 2 3 (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 1 2
    5))) (.un1 1 4 5 0)) (.un1 2 3 4 1)))),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split
    4 2 3 (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 1 2
    6))) (.un1 1 4 6 0)) (.un1 2 3 4 1)))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.un3 4
    2 5 0) (.split 5 2 6 (.sad 5 1 2 4 6) (.split 6 1 5 (.split 6 2 5 (.un3 5 2 6 1) (.e22 1 2 5
    6)) (.un1 1 5 6 0))))) (.un1 1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1
    2 4 6) (.e31 4 1 2 6))) (.un1 1 4 6 0))])

def step_25 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 2 (.un3 2
    0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2 3 4 1)))) (.un1 4 2
    3 0))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 3 0 5 (.un3 5 0 3 1) (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split
    5 0 3 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.sad 5 0 1 2 3)) (.un1 1 2 5 0)) (.un1 0 3
    5 2))) (.un1 0 1 5 2))) (.un1 5 0 2 1),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 2 4 (.split 2 1 6 (.e22 1 2 4 6) (.split 4 1 6 (.e31 6 1 2 4) (.un1 1 4 6 0))) (.un1 2 4 6
    1)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4 2 6 0) (.split
    6 4 1 (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6 1)) (.e22 2 4 1 6)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 2 4 (.split 2 1 6 (.e22 1 2 4 6) (.split 4 1 6 (.e31 6 1 2 4) (.un1 1 4 6 0))) (.un1 2 4 6
    1)))),
    .split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4
    2 6 0) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6
    1))) (.e22 3 4 1 2))))) (.un1 4 2 3 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split 3 2 6 (.e22 2
    3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0))),
    .split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split 3 2 6 (.e22 2
    3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4
    2 6 0) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6
    1))) (.e22 3 4 1 2))))) (.un1 4 2 3 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))])

def step_26 : Cert := .top 1 (seq [
    step_13,
    step_14,
    step_19,
    step_21,
    step_22,
    step_24,
    step_25])

def step_27 : Cert := .top 0 (seq [
    step_6,
    step_10,
    step_26])

def step : Cert := step_27

def replace_1 : Cert := .top 2 (seq [
    .un1 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 3 0 1 2,
    .un1 4 0 1 2])

def replace_2 : Cert := .top 2 (seq [
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .e13 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def replace_3 : Cert := .top 2 (seq [
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .split 3 0 4 (.un3 4 0 3 1) (.split 4 1 3 (.un3 3 1 4 2) (.split 3 1 4 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 0 4 (.e22 0 1 4 5) (.split 5 1 4 (.e22 0 1 4 5) (.un1 1
    4 5 0))),
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2])

def replace_4 : Cert := .top 1 (seq [
    replace_1,
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 0 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split
    2 4 3 (.split 4 2 3 (.un3 3 2 4 0) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 4 3 0
    (.un3 0 3 4 1) (.split 2 4 1 (.e22 2 4 1 3) (.split 2 3 1 (.split 2 3 0 (.un1 3 0 1 2)
    (.split 2 4 0 (.sad 2 3 4 0 1) (.e22 3 4 0 2))) (.split 2 0 1 (.e22 0 3 1 2) (.split 2 0 4
    (.e22 0 2 1 4) (.split 4 0 1 (.e22 0 4 1 2) (.split 4 0 3 (.sad 4 0 2 1 3) (.split 4 3 1
    (.e22 3 4 1 2) (.split 2 3 4 (.e22 2 3 1 4) (.split 3 0 4 (.un3 4 0 3 2) (.un1 0 3 4
    1)))))))))))) (.e22 2 4 0 3))) (.split 3 4 2 (.split 4 1 3 (.e22 1 4 2 3) (.split 3 1 4
    (.split 4 0 3 (.split 2 0 3 (.split 2 0 4 (.split 2 0 1 (.split 2 3 1 (.split 3 0 1 (.split 3
    0 4 (.split 3 4 1 (.split 4 3 1 (.un3 1 3 4 0) (.split 2 3 4 (.un1 3 1 4 2) (.e22 0 3 2 4)))
    (.sad 3 0 4 1 2)) (.e22 0 2 3 4)) (.e22 0 2 1 3)) (.e22 0 3 1 2)) (.e22 0 2 1 4)) (.split 2 1
    4 (.split 3 2 4 (.split 2 1 3 (.e22 1 2 3 4) (.sad 2 0 1 3 4)) (.e22 1 2 3 4)) (.un3 4 0 1
    2))) (.e22 0 4 2 3)) (.un3 3 0 1 4)) (.un1 1 3 4 0))) (.un1 4 2 3 1))) (.un1 2 1 4 0))) (.un1
    2 0 3 1)),
    replace_2,
    replace_3])

def replace_5 : Cert := .top 2 (seq [
    .e22 0 1 2 4,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def replace_6 : Cert := .top 2 (seq [
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2])

def replace_7 : Cert := .top 2 (seq [
    .split 3 2 1 (.split 3 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split
    4 3 1 (.split 3 2 4 (.e22 2 3 1 4) (.un1 2 3 4 0)) (.un3 1 2 3 4)))) (.un1 4 1 3 2)) (.e22 0
    2 1 3),
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def replace_8 : Cert := .top 1 (seq [
    replace_5,
    replace_6,
    replace_7,
    .split 3 0 2 (.split 2 0 1 (.split 2 0 4 (.e22 0 2 1 4) (.split 4 2 1 (.split 2 4 0 (.split 2
    4 1 (.un3 1 2 4 0) (.e22 2 4 0 1)) (.e22 2 4 0 1)) (.e22 0 2 1 4))) (.e22 0 3 1 2)) (.split 2
    0 3 (.e22 0 1 2 3) (.un1 0 2 3 1))])

def replace_9 : Cert := .top 2 (seq [
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2])

def replace_10 : Cert := .top 2 (seq [
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .e22 0 1 2 6,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .un1 6 0 1 2,
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .un1 6 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 6 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 6 0 1 2])

def replace_11 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .un1 2 0 1 3,
    .un1 2 0 1 3,
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 1 4 (.e22 1 2 3 4) (.split 2 3 1 (.split 2 4 1 (.split
    2 4 3 (.split 4 1 2 (.split 4 1 3 (.e22 1 4 2 3) (.e22 0 1 3 4)) (.un1 1 2 4 0)) (.e13 4 1 2
    3)) (.e22 3 4 1 2)) (.un1 3 1 2 0))),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 3 (.split 4 1 2 (.e22 1 4 2 3) (.split 2 0 4 (.e22 0
    1 2 4) (.split 2 1 4 (.e22 0 1 2 4) (.un1 1 2 4 0)))) (.un1 4 2 3 0)),
    .split 4 1 5 (.un3 5 1 4 3) (.split 5 0 4 (.e22 0 1 4 5) (.split 5 1 4 (.e22 0 1 4 5) (.un1 1
    4 5 0))),
    .e22 0 1 3 5,
    .un1 5 0 1 3,
    .un1 5 0 1 3,
    .un1 5 0 1 3,
    .un1 2 0 1 3,
    .un1 2 0 1 3,
    .e22 0 1 2 3,
    .e22 0 1 3 5,
    .e22 0 1 2 3,
    .un1 5 0 1 3,
    .un1 5 0 1 3,
    .un1 2 0 1 3,
    .un1 2 0 1 3,
    .un1 2 0 1 3,
    .un1 5 0 1 3,
    .un1 5 0 1 3])

def replace_12 : Cert := .top 2 (seq [
    .split 4 0 5 (.un3 5 0 4 1) (.split 4 5 0 (.split 5 0 4 (.split 5 1 0 (.un3 0 1 5 2) (.split
    5 1 4 (.e22 1 5 0 4) (.e22 0 1 4 5))) (.un1 0 4 5 2)) (.un1 5 0 4 1)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 4 0 5 (.un3 5 0 4 1) (.split 4 5 0 (.split 5 0 4 (.split 5 1 0 (.un3 0 1 5 2) (.split
    5 1 4 (.e22 1 5 0 4) (.e22 0 1 4 5))) (.un1 0 4 5 2)) (.un1 5 0 4 1)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.un3 4
    2 5 0) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.un1 2 4 5
    1))) (.e22 3 4 1 2))))) (.un1 4 2 3 0),
    .split 2 3 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 1 (.split
    3 2 5 (.e22 2 3 1 5) (.un1 2 3 5 1)) (.un1 3 1 5 0)))) (.un1 3 1 2 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 6 0 5 (.e22 0 1 5 6) (.split 6 1 5 (.e22 0 1 5 6) (.un1 1
    5 6 0))),
    .un1 6 0 1 2,
    .un1 6 0 1 2,
    .un1 6 0 1 2,
    .un1 6 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 6 0 1 2,
    .un1 4 0 1 2,
    .un1 6 0 1 2,
    .un1 6 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 6 0 1 2,
    .un1 6 0 1 2])

def replace_13 : Cert := .top 1 (seq [
    replace_9,
    .split 2 1 4 (.split 4 1 0 (.split 4 1 3 (.e22 1 4 0 3) (.split 3 4 0 (.split 3 4 1 (.un1 4 0
    1 3) (.e22 3 4 0 1)) (.e22 1 4 0 3))) (.e22 1 2 0 4)) (.split 2 0 4 (.e22 0 1 2 4) (.un3 4 0
    1 2)),
    replace_10,
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 3 1 (.split 4 0 3 (.un3 3 0 4 1) (.split 4 3 0 (.split
    3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 2 4 0
    (.un1 4 0 1 2) (.split 3 4 0 (.e22 3 4 0 2) (.split 3 2 0 (.split 3 2 1 (.un1 2 0 1 3)
    (.split 3 4 1 (.sad 3 2 4 0 1) (.e22 2 4 1 3))) (.split 3 1 0 (.e22 1 2 0 3) (.split 3 1 4
    (.e22 1 3 0 4) (.split 4 1 0 (.e22 1 4 0 3) (.split 4 1 2 (.sad 4 1 3 0 2) (.split 4 2 0
    (.e22 2 4 0 3) (.split 2 1 4 (.split 3 2 4 (.e22 2 3 0 4) (.un3 4 1 2 3)) (.un1 1 2 4
    0))))))))))) (.e22 3 4 1 2))) (.split 2 4 3 (.split 4 0 2 (.e22 0 4 2 3) (.split 4 1 2
    (.split 2 0 4 (.split 3 1 2 (.split 3 1 4 (.split 2 1 4 (.split 3 1 0 (.split 3 2 0 (.split 3
    2 4 (.split 4 2 0 (.split 2 1 0 (.split 2 4 0 (.un3 0 2 4 1) (.sad 2 1 4 0 3)) (.e22 1 3 0
    2)) (.un1 2 0 4 3)) (.e22 1 2 3 4)) (.e22 1 2 0 3)) (.e22 1 3 0 4)) (.e22 1 3 2 4)) (.split 3
    0 4 (.split 2 3 4 (.split 3 0 2 (.e22 0 3 2 4) (.sad 3 0 1 2 4)) (.e22 0 3 2 4)) (.un3 4 0 1
    3))) (.e22 1 4 2 3)) (.un1 0 2 4 1)) (.un3 2 0 1 4))) (.un1 4 2 3 0))) (.un1 3 0 4 1))) (.un1
    3 1 2 0)),
    replace_11,
    replace_12])

def replace_14 : Cert := .top 0 (seq [
    replace_4,
    replace_8,
    replace_13])

def replace : Cert := replace_14

def disjointA_1 : Cert := .top 3 (seq [
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e13 1 0 2 3,
    .un1 4 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjointA_2 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointA_1

def disjointA_3 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjointA_4 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointA_3

def disjointA_5 : Cert := .top 0 (seq [
    disjointA_2,
    .e22 0 2 1 3,
    disjointA_4,
    .split 3 0 2 (.split 3 4 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split
    4 3 2 (.split 3 0 4 (.e22 0 3 2 4) (.un1 0 3 4 1)) (.un3 2 0 3 4)))) (.un1 4 2 3 0)) (.e22 0
    1 2 3),
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 3 0 1 (.split 3 4 1 (.split 4 0 1 (.un3 1 0 4 2) (.split 4 0 3 (.e22 0 4 1 3) (.split
    4 3 1 (.split 3 0 4 (.e22 0 3 1 4) (.un1 0 3 4 1)) (.un3 1 0 3 4)))) (.un1 4 1 3 0)) (.e22 0
    2 1 3),
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointA_6 : Cert := .top 3 (seq [
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjointA_7 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) disjointA_6

def disjointA_8 : Cert := .top 0 (seq [
    disjointA_7,
    .e22 0 4 1 2,
    .e13 3 0 1 2,
    .e22 0 4 1 2,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .e13 3 0 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointA_9 : Cert := .top 0 (seq [
    .split 3 0 1 (.e22 0 3 1 2) (.e22 0 2 1 3),
    .e22 0 4 1 2,
    .e22 0 5 1 2,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .e22 0 4 1 2,
    .e22 0 5 1 2,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .split 3 1 5 (.un3 5 1 3 0) (.split 3 2 5 (.e22 1 2 3 5) (.un3 5 1 2 3)),
    .un1 5 1 2 0,
    .e22 0 4 1 2,
    .un1 5 1 2 0,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .split 3 1 5 (.un3 5 1 3 0) (.split 3 2 5 (.e22 1 2 3 5) (.un3 5 1 2 3)),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0])

def disjointA_10 : Cert := .top 2 (seq [
    disjointA_5,
    .split 3 0 1 (.split 0 3 1 (.un3 1 0 3 2) (.e22 0 3 1 2)) (.split 0 2 1 (.e22 0 2 1 3)
    (.split 0 4 1 (.split 4 2 0 (.e22 2 4 0 1) (.split 0 1 4 (.e22 1 2 0 4) (.split 0 2 4 (.e22 1
    2 0 4) (.un1 2 0 4 1)))) (.e22 2 4 0 1))),
    disjointA_8,
    disjointA_9])

def disjointA_11 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 2 0 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjointA_12 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) disjointA_11

def disjointA_13 : Cert := .top 0 (seq [
    .e13 3 0 1 2,
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3
    0 2 4))),
    disjointA_12,
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .e22 0 4 1 2,
    .e13 3 0 1 2,
    .un1 4 1 2 0,
    .e22 0 4 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointA_14 : Cert := .top 0 (seq [
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .e22 0 3 1 2,
    .un1 3 1 2 0,
    .un1 3 1 2 0,
    .split 4 0 2 (.e22 0 4 1 2) (.e22 0 1 2 4),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 2 3 (.un3 3 2 4 0) (.split 3 2 4 (.e22 1 2 3 4) (.un1 2
    3 4 1))),
    .split 4 2 5 (.un3 5 2 4 0) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 1))),
    .e22 0 5 1 2,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 3 1 2 0,
    .un1 3 1 2 0,
    .e22 0 3 1 2,
    .e22 0 5 1 2,
    .e22 0 3 1 2,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 3 1 2 0,
    .un1 3 1 2 0,
    .un1 3 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0])

def disjointA_15 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .e13 2 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjointA_16 : Cert := .sink 3 (seq [
    .split 3 1 2 (.un1 1 0 2 3) (.e22 0 1 2 3),
    .split 3 2 1 (.e22 2 3 0 1) (.e13 2 0 1 3),
    .split 3 1 2 (.split 3 4 2 (.un1 4 0 2 3) (.split 3 1 0 (.un1 1 0 2 3) (.sad 3 1 4 0 2)))
    (.e22 0 1 2 3)]) disjointA_15

def disjointA_17 : Cert := .top 3 (seq [
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjointA_18 : Cert := .sink 3 (seq [
    .split 3 1 2 (.e22 1 3 0 2) (.e13 1 0 2 3),
    .split 3 2 1 (.un1 2 0 1 3) (.e22 0 2 1 3),
    .split 3 2 1 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 2 0 (.un1 2 0 1 3) (.sad 3 2 4 0 1)))
    (.e22 0 2 1 3)]) disjointA_17

def disjointA_19 : Cert := .top 0 (seq [
    disjointA_16,
    .split 3 1 2 (.e22 1 3 0 2) (.e22 0 1 2 3),
    disjointA_18,
    .un1 3 1 2 0,
    .split 3 1 2 (.e22 1 3 0 2) (.e22 0 1 2 3),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 3 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 3 1 2 0,
    .un1 4 1 2 0])

def disjointA_20 : Cert := .top 2 (seq [
    disjointA_13,
    disjointA_14,
    disjointA_19,
    .split 3 0 1 (.split 3 1 0 (.un3 0 1 3 2) (.split 4 0 2 (.split 4 2 0 (.un3 0 2 4 1) (.split
    0 4 3 (.split 4 0 3 (.un3 3 0 4 1) (.split 3 4 1 (.split 3 4 2 (.un1 4 1 2 3) (.split 4 3 1
    (.un3 1 3 4 2) (.split 0 4 2 (.e22 0 4 2 3) (.split 0 3 2 (.split 0 3 1 (.un1 3 1 2 0)
    (.split 0 4 1 (.sad 0 3 4 1 2) (.e22 3 4 0 1))) (.split 0 1 2 (.e22 1 3 0 2) (.split 0 1 4
    (.e22 0 1 2 4) (.split 4 1 2 (.e22 1 4 0 2) (.split 4 1 3 (.sad 4 0 1 2 3) (.split 4 3 2
    (.e22 3 4 0 2) (.split 0 3 4 (.e22 0 3 2 4) (.split 3 1 4 (.un3 4 1 3 0) (.un1 1 3 4
    2)))))))))))) (.e22 0 4 1 3))) (.split 3 4 0 (.split 4 2 3 (.e22 2 4 0 3) (.split 3 2 4
    (.split 4 1 3 (.split 0 1 3 (.split 0 1 4 (.split 0 1 2 (.split 0 3 2 (.split 3 1 2 (.split 3
    1 4 (.split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 0 3 4 (.un1 3 2 4 0) (.e22 1 3 0 4)))
    (.sad 3 1 4 0 2)) (.e22 0 1 3 4)) (.e22 0 1 2 3)) (.e22 1 3 0 2)) (.e22 0 1 2 4)) (.split 0 2
    4 (.split 3 0 4 (.split 0 2 3 (.e22 0 2 3 4) (.sad 0 1 2 3 4)) (.e22 0 2 3 4)) (.un3 4 1 2
    0))) (.e22 1 4 0 3)) (.un3 3 1 2 4)) (.un1 2 3 4 1))) (.un1 4 0 3 2)))) (.un1 0 2 4 1)))
    (.un1 0 1 3 2)])

def disjointA_21 : Cert := .top 1 (seq [
    disjointA_10,
    disjointA_20])

def disjointA : Cert := disjointA_21

def disjointB_1 : Cert := .top 3 (seq [
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e13 1 0 2 3,
    .un1 4 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjointB_2 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_1

def disjointB_3 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjointB_4 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_3

def disjointB_5 : Cert := .top 0 (seq [
    disjointB_2,
    .e22 0 2 1 3,
    disjointB_4,
    .split 3 0 2 (.split 3 4 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split
    4 3 2 (.split 3 0 4 (.e22 0 3 2 4) (.un1 0 3 4 1)) (.un3 2 0 3 4)))) (.un1 4 2 3 0)) (.e22 0
    1 2 3),
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 3 0 1 (.split 3 4 1 (.split 4 0 1 (.un3 1 0 4 2) (.split 4 0 3 (.e22 0 4 1 3) (.split
    4 3 1 (.split 3 0 4 (.e22 0 3 1 4) (.un1 0 3 4 1)) (.un3 1 0 3 4)))) (.un1 4 1 3 0)) (.e22 0
    2 1 3),
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointB_6 : Cert := .top 3 (seq [
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def disjointB_7 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) disjointB_6

def disjointB_8 : Cert := .top 0 (seq [
    disjointB_7,
    .e22 0 4 1 2,
    .e13 3 0 1 2,
    .e22 0 4 1 2,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .e13 3 0 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointB_9 : Cert := .top 3 (seq [
    .split 0 1 4 (.un3 4 0 1 2) (.split 0 3 4 (.e22 1 3 0 4) (.un3 4 1 3 0)),
    .split 0 1 4 (.un3 4 0 1 2) (.split 4 2 0 (.un3 0 2 4 3) (.split 0 2 4 (.e22 1 2 0 4) (.un1 2
    0 4 1))),
    .un1 5 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 0 1 4 (.un3 4 0 1 2) (.split 0 3 4 (.e22 1 3 0 4) (.un3 4 1 3 0)),
    .split 0 1 4 (.un3 4 0 1 2) (.split 0 3 4 (.e22 1 3 0 4) (.un3 4 1 3 0)),
    .split 4 2 3 (.e22 2 4 1 3) (.e22 1 2 3 4),
    .split 4 2 5 (.un3 5 2 4 3) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 1))),
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def disjointB_10 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_9

def disjointB_11 : Cert := .top 2 (seq [
    disjointB_5,
    disjointB_8,
    .split 0 1 3 (.un3 3 0 1 2) (.split 0 3 1 (.split 4 2 3 (.un3 3 2 4 1) (.split 4 3 2 (.split
    3 4 0 (.split 4 3 0 (.un3 0 3 4 1) (.split 0 4 1 (.split 0 4 2 (.un1 4 1 2 0) (.split 3 4 2
    (.e22 3 4 0 2) (.split 4 0 1 (.un3 1 0 4 2) (.split 3 0 2 (.split 3 0 1 (.un1 0 1 2 3)
    (.split 3 4 1 (.sad 3 0 4 1 2) (.e22 0 4 1 3))) (.split 3 1 2 (.e22 0 1 2 3) (.split 3 1 4
    (.e22 1 3 2 4) (.split 4 0 2 (.e22 0 4 2 3) (.split 4 1 2 (.e22 1 4 2 3) (.split 3 0 4 (.e22
    0 3 2 4) (.split 4 1 0 (.sad 4 1 3 0 2) (.split 0 1 4 (.un3 4 0 1 3) (.un1 1 0 4
    2)))))))))))) (.e22 3 4 0 1))) (.split 0 4 3 (.split 4 2 0 (.e22 2 4 0 3) (.split 0 2 4
    (.split 4 1 0 (.split 3 1 0 (.split 3 1 4 (.split 0 1 4 (.split 3 0 4 (.split 3 1 2 (.split 0
    1 2 (.split 0 4 2 (.split 3 0 2 (.split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3)) (.e22 0 1 2 3))
    (.sad 0 1 4 2 3)) (.e22 1 3 0 2)) (.e22 1 3 2 4)) (.e22 0 1 3 4)) (.e22 1 3 0 4)) (.split 3 2
    4 (.split 0 3 4 (.split 3 2 0 (.e22 2 3 0 4) (.sad 3 1 2 0 4)) (.e22 2 3 0 4)) (.un3 4 1 2
    3))) (.e22 1 4 0 3)) (.un3 0 1 2 4)) (.un1 2 0 4 1))) (.un1 4 0 3 2))) (.un1 3 2 4 1))) (.un1
    3 0 1 2)),
    disjointB_10])

def disjointB_12 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 2 0 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjointB_13 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) disjointB_12

def disjointB_14 : Cert := .top 0 (seq [
    .e13 3 0 1 2,
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3
    0 2 4))),
    disjointB_13,
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .e22 0 4 1 2,
    .e13 3 0 1 2,
    .un1 4 1 2 0,
    .e22 0 4 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0])

def disjointB_15 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .e13 2 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def disjointB_16 : Cert := .sink 3 (seq [
    .split 3 1 2 (.un1 1 0 2 3) (.e22 0 1 2 3),
    .split 3 2 1 (.e22 2 3 0 1) (.e13 2 0 1 3),
    .split 3 1 2 (.split 3 4 2 (.un1 4 0 2 3) (.split 3 1 0 (.un1 1 0 2 3) (.sad 3 1 4 0 2)))
    (.e22 0 1 2 3)]) disjointB_15

def disjointB_17 : Cert := .top 3 (seq [
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def disjointB_18 : Cert := .sink 3 (seq [
    .split 3 1 2 (.e22 1 3 0 2) (.e13 1 0 2 3),
    .split 3 2 1 (.un1 2 0 1 3) (.e22 0 2 1 3),
    .split 3 2 1 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 2 0 (.un1 2 0 1 3) (.sad 3 2 4 0 1)))
    (.e22 0 2 1 3)]) disjointB_17

def disjointB_19 : Cert := .top 0 (seq [
    disjointB_16,
    .split 3 1 2 (.e22 1 3 0 2) (.e22 0 1 2 3),
    disjointB_18,
    .un1 3 1 2 0,
    .split 3 1 2 (.e22 1 3 0 2) (.e22 0 1 2 3),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 3 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 3 1 2 0,
    .un1 4 1 2 0])

def disjointB_20 : Cert := .top 0 (seq [
    .e22 0 1 2 4,
    .e22 0 1 2 4,
    .e22 0 1 2 4,
    .split 3 0 2 (.e22 0 3 1 2) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 4 2 (.e22 3
    4 1 2) (.split 4 0 2 (.e22 0 4 2 3) (.un1 0 2 4 1)))) (.un1 4 0 3 2)),
    .split 4 2 0 (.un3 0 2 4 1) (.split 4 3 0 (.split 3 2 4 (.e22 2 3 0 4) (.split 4 1 3 (.e22 1
    2 3 4) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2 3 4 1)))) (.un1 3 0 4 1)),
    .split 3 2 5 (.un3 5 2 3 0) (.split 5 1 3 (.e22 1 2 3 5) (.split 5 2 3 (.e22 1 2 3 5) (.un1 2
    3 5 1))),
    .e22 0 4 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .e22 0 5 1 2,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .e22 0 4 1 2,
    .e22 0 5 1 2,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .e22 0 4 1 2,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0])

def disjointB_21 : Cert := .top 2 (seq [
    disjointB_14,
    disjointB_19,
    disjointB_20,
    .split 4 2 3 (.split 3 2 1 (.split 0 3 1 (.split 0 3 2 (.un1 3 1 2 0) (.e22 0 3 1 2)) (.e22 2
    3 0 1)) (.e22 2 4 1 3)) (.split 3 1 4 (.e22 1 2 3 4) (.split 3 2 4 (.e22 1 2 3 4) (.un1 2 3 4
    1)))])

def disjointB_22 : Cert := .top 0 (seq [
    .split 3 1 0 (.split 3 4 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 3 (.e22 1 4 0 3) (.split
    4 3 0 (.split 3 1 4 (.e22 1 3 0 4) (.un1 1 3 4 0)) (.un3 0 1 3 4)))) (.un1 4 0 3 1)) (.e22 1
    2 0 3),
    .e22 0 4 1 2,
    .e22 0 5 1 2,
    .e22 0 2 1 4,
    .e22 0 4 1 2,
    .e22 0 5 1 2,
    .e22 0 2 1 4,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .e22 0 2 1 4,
    .un1 5 1 2 0,
    .e22 0 4 1 2,
    .un1 5 1 2 0,
    .split 4 1 0 (.un3 0 1 4 2) (.split 4 3 0 (.split 3 1 4 (.e22 1 3 0 4) (.split 3 2 4 (.e22 1
    2 3 4) (.un3 4 1 2 3))) (.un1 3 0 4 2)),
    .split 3 1 5 (.un3 5 1 3 0) (.split 3 2 5 (.e22 1 2 3 5) (.un3 5 1 2 3)),
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0,
    .un1 4 1 2 0,
    .un1 5 1 2 0])

def disjointB_23 : Cert := .top 4 (seq [
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e13 2 1 3 4,
    .un1 5 2 3 4,
    .un1 1 2 3 4,
    .un1 1 2 3 4,
    .un1 1 2 3 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4])

def disjointB_24 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_23

def disjointB_25 : Cert := .top 4 (seq [
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e13 1 2 3 4,
    .e13 1 2 3 4,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 5 1 3 4,
    .un1 2 1 3 4,
    .un1 2 1 3 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4])

def disjointB_26 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_25

def disjointB_27 : Cert := .top 3 (seq [
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .un1 4 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .un1 4 1 2 3,
    .un1 5 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    disjointB_24,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    disjointB_26,
    .un1 4 1 2 3,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3])

def disjointB_28 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_27

def disjointB_29 : Cert := .top 4 (seq [
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 2 3 4,
    .un1 2 1 3 4,
    .e13 3 1 2 4,
    .e22 1 2 3 4,
    .un1 5 1 3 4,
    .e22 1 2 3 4,
    .un1 5 1 2 4,
    .e22 1 2 3 4,
    .un1 2 1 3 4,
    .un1 2 1 3 4,
    .e22 1 2 3 4,
    .un1 5 1 2 4])

def disjointB_30 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_29

def disjointB_31 : Cert := .top 3 (seq [
    .split 0 4 3 (.split 4 0 2 (.split 4 0 3 (.un3 3 0 4 2) (.e22 0 4 2 3)) (.un1 0 2 4 3)) (.un1
    4 0 3 1),
    .split 4 2 0 (.un3 0 2 4 3) (.split 0 1 4 (.e22 1 2 0 4) (.split 0 2 4 (.e22 1 2 0 4) (.un1 2
    0 4 1))),
    .un1 5 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e13 4 1 2 3,
    .split 4 2 5 (.un3 5 2 4 3) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 1))),
    disjointB_30,
    .split 4 2 5 (.un3 5 2 4 3) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 1))),
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def disjointB_32 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_31

def disjointB_33 : Cert := .top 3 (seq [
    .split 0 4 3 (.split 4 0 2 (.split 4 0 3 (.un3 3 0 4 2) (.e22 0 4 2 3)) (.e22 0 4 2 3)) (.un1
    4 0 3 1),
    .un1 4 1 2 3,
    .split 5 2 0 (.un3 0 2 5 3) (.split 0 1 5 (.e22 1 2 0 5) (.split 0 2 5 (.e22 1 2 0 5) (.un1 2
    0 5 1))),
    .un1 6 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .e22 1 2 3 4,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .split 5 2 3 (.e22 2 5 1 3) (.e22 1 2 3 5),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 2 4 (.un3 4 2 5 3) (.split 4 2 5 (.e22 1 2 4 5) (.un1 2
    4 5 1))),
    .split 5 2 6 (.un3 6 2 5 3) (.split 6 1 5 (.e22 1 2 5 6) (.split 6 2 5 (.e22 1 2 5 6) (.un1 2
    5 6 1))),
    .e22 1 2 3 6,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .e22 1 2 3 4,
    .e22 1 2 3 6,
    .e22 1 2 3 4,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3])

def disjointB_34 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_33

def disjointB_35 : Cert := .top 2 (seq [
    .split 0 2 3 (.un3 3 0 2 1) (.split 0 3 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 3 1 (.split
    3 4 0 (.split 4 3 0 (.un3 0 3 4 2) (.split 0 4 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 0 4 1
    (.un1 4 1 2 0) (.split 3 4 1 (.e22 3 4 0 1) (.split 3 0 1 (.split 3 0 2 (.un1 0 1 2 3)
    (.split 3 4 2 (.sad 3 0 4 1 2) (.e22 0 4 2 3))) (.split 3 2 1 (.e22 0 2 1 3) (.split 3 2 4
    (.e22 2 3 1 4) (.split 4 0 1 (.e22 0 4 1 3) (.split 4 2 1 (.e22 2 4 1 3) (.split 3 0 4 (.e22
    0 3 1 4) (.split 4 2 0 (.sad 4 2 3 0 1) (.split 0 2 4 (.un3 4 0 2 3) (.un1 2 0 4
    1)))))))))))) (.e22 3 4 0 2))) (.split 0 4 3 (.split 4 1 0 (.e22 1 4 0 3) (.split 4 2 0
    (.split 0 1 4 (.split 3 2 0 (.split 3 2 4 (.split 0 2 4 (.split 3 0 4 (.split 3 2 1 (.split 0
    2 1 (.split 0 4 1 (.split 3 0 1 (.split 4 0 1 (.un3 1 0 4 2) (.un1 0 1 4 3)) (.e22 0 2 1 3))
    (.sad 0 2 4 1 3)) (.e22 2 3 0 1)) (.e22 2 3 1 4)) (.e22 0 2 3 4)) (.e22 2 3 0 4)) (.split 3 1
    4 (.split 0 3 4 (.split 3 1 0 (.e22 1 3 0 4) (.sad 3 1 2 0 4)) (.e22 1 3 0 4)) (.un3 4 1 2
    3))) (.e22 2 4 0 3)) (.un1 1 0 4 2)) (.un3 0 1 2 4))) (.un1 4 0 3 1))) (.un1 3 1 4 2))) (.un1
    3 0 2 1)),
    disjointB_22,
    disjointB_28,
    .split 4 1 3 (.un3 3 1 4 2) (.split 4 3 1 (.split 5 2 3 (.un3 3 2 5 1) (.split 5 3 2 (.split
    3 5 4 (.split 5 3 4 (.un3 4 3 5 1) (.split 4 5 1 (.split 4 5 2 (.un1 5 1 2 4) (.split 5 4 1
    (.un3 1 4 5 2) (.split 3 5 2 (.e22 3 5 2 4) (.split 3 4 2 (.split 3 4 1 (.un1 4 1 2 3)
    (.split 3 5 1 (.sad 3 4 5 1 2) (.e22 4 5 1 3))) (.split 3 1 2 (.e22 1 4 2 3) (.split 3 1 5
    (.e22 1 3 2 5) (.split 5 1 2 (.e22 1 5 2 3) (.split 5 1 4 (.sad 5 1 3 2 4) (.split 5 4 2
    (.e22 4 5 2 3) (.split 3 4 5 (.e22 3 4 2 5) (.split 4 1 5 (.un3 5 1 4 3) (.un1 1 4 5
    2)))))))))))) (.e22 3 5 1 4))) (.split 4 5 3 (.split 5 2 4 (.e22 2 5 3 4) (.split 4 2 5
    (.split 5 1 4 (.split 3 1 4 (.split 3 1 5 (.split 3 1 2 (.split 3 4 2 (.split 4 1 2 (.split 4
    1 5 (.split 4 5 2 (.split 5 4 2 (.un3 2 4 5 1) (.split 3 4 5 (.un1 4 2 5 3) (.e22 1 4 3 5)))
    (.sad 4 1 5 2 3)) (.e22 1 3 4 5)) (.e22 1 3 2 4)) (.e22 1 4 2 3)) (.e22 1 3 2 5)) (.split 3 2
    5 (.split 4 3 5 (.split 3 2 4 (.e22 2 3 4 5) (.sad 3 1 2 4 5)) (.e22 2 3 4 5)) (.un3 5 1 2
    3))) (.e22 1 5 3 4)) (.un3 4 1 2 5)) (.un1 2 4 5 1))) (.un1 5 3 4 2))) (.un1 3 2 5 1))) (.un1
    3 1 4 2)),
    disjointB_32,
    disjointB_34])

def disjointB_36 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .split 0 2 4 (.un3 4 0 2 1) (.split 0 3 4 (.e22 2 3 0 4) (.un3 4 2 3 0)),
    .split 0 4 2 (.split 4 0 1 (.split 4 0 2 (.un1 0 1 2 4) (.e22 0 4 1 2)) (.un1 0 1 4 3)) (.un1
    4 0 2 1),
    .un1 5 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 3 (.e22 1 4 2 3) (.e22 1 2 3 4),
    .e22 1 2 3 5,
    .split 0 2 4 (.un3 4 0 2 1) (.split 0 3 4 (.e22 2 3 0 4) (.un3 4 2 3 0)),
    .e22 1 2 3 5,
    .split 0 2 4 (.un3 4 0 2 1) (.split 0 3 4 (.e22 2 3 0 4) (.un3 4 2 3 0)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def disjointB_37 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_36

def disjointB_38 : Cert := .top 4 (seq [
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e13 3 1 2 4,
    .un1 5 2 3 4,
    .e22 1 2 3 4,
    .e22 1 2 3 4,
    .un1 1 2 3 4,
    .un1 1 2 3 4,
    .un1 1 2 3 4,
    .e22 1 2 3 4,
    .e22 1 2 3 4,
    .un1 5 1 2 4,
    .e22 1 2 3 4,
    .un1 5 1 2 4])

def disjointB_39 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_38

def disjointB_40 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .split 4 0 1 (.split 4 0 2 (.un1 0 1 2 4) (.e22 0 4 1 2)) (.un1 0 1 4 3),
    .split 4 0 1 (.split 4 0 2 (.un1 0 1 2 4) (.e22 0 4 1 2)) (.un1 0 1 4 3),
    .un1 5 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    disjointB_39,
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .e22 1 2 3 5,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def disjointB_41 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_40

def disjointB_42 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .split 4 0 1 (.split 4 0 2 (.un1 0 1 2 4) (.e22 0 4 1 2)) (.un1 0 1 4 3),
    .split 4 0 1 (.split 4 0 2 (.un1 0 1 2 4) (.e22 0 4 1 2)) (.un1 0 1 4 3),
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 3 (.e22 1 4 2 3) (.e22 1 2 3 4),
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .split 4 3 5 (.un3 5 3 4 2) (.split 5 1 4 (.e22 1 3 4 5) (.split 5 3 4 (.e22 1 3 4 5) (.un1 3
    4 5 1))),
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 6 (.un3 6 1 4 3) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6 1 2 4)),
    .un1 6 1 2 3,
    .e22 1 2 3 5,
    .un1 6 1 2 3,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .split 4 1 6 (.un3 6 1 4 3) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3])

def disjointB_43 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_42

def disjointB_44 : Cert := .top 4 (seq [
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .e13 1 2 3 4,
    .e13 1 2 3 4,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 3 1 2 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4,
    .un1 3 1 2 4,
    .un1 5 1 2 4])

def disjointB_45 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_44

def disjointB_46 : Cert := .top 4 (seq [
    .e22 0 4 1 3,
    .e22 0 4 1 3,
    .e22 0 4 1 3,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e13 2 1 3 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .un1 3 1 2 4,
    .e22 1 3 2 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4,
    .e13 2 1 3 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .un1 3 1 2 4,
    .un1 5 1 2 4])

def disjointB_47 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) disjointB_46

def disjointB_48 : Cert := .top 3 (seq [
    .e22 1 4 2 3,
    .split 0 2 3 (.split 0 4 3 (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 2 4 1 3) (.e22 0
    2 3 4))) (.e22 2 4 0 3)) (.un1 2 0 3 1),
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 0 1 3 (.split 0 4 3 (.split 4 0 3 (.un3 3 0 4 1) (.split 4 1 3 (.e22 1 4 2 3) (.e22 0
    1 3 4))) (.e22 1 4 0 3)) (.un1 1 0 3 2),
    .e22 1 4 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    disjointB_45,
    .e22 1 4 2 3,
    disjointB_47,
    .split 4 3 2 (.split 4 5 2 (.split 5 3 2 (.un3 2 3 5 1) (.split 5 3 4 (.e22 3 5 2 4) (.split
    5 4 2 (.split 4 3 5 (.e22 3 4 2 5) (.un1 3 4 5 1)) (.un3 2 3 4 5)))) (.un1 5 2 4 3)) (.e22 1
    3 2 4),
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 4 1 3 (.e22 1 4 2 3) (.split 4 5 1 (.split 4 5 2 (.un1 5 1 2 4) (.split 4 5 3 (.e22 4
    5 2 3) (.split 5 1 3 (.e22 1 5 3 4) (.un1 1 3 5 2)))) (.un1 5 1 4 3)),
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def disjointB_49 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) disjointB_48

def disjointB_50 : Cert := .top 2 (seq [
    disjointB_37,
    .split 0 2 3 (.split 3 2 1 (.split 3 2 4 (.e22 2 3 1 4) (.split 4 3 1 (.split 4 3 2 (.un1 3 1
    2 4) (.e22 3 4 1 2)) (.e22 2 3 1 4))) (.e22 0 2 1 3)) (.split 0 1 3 (.e22 1 2 0 3) (.un3 3 1
    2 0)),
    disjointB_41,
    disjointB_43,
    disjointB_49,
    .split 4 1 3 (.split 3 1 2 (.split 3 1 5 (.e22 1 3 2 5) (.split 5 3 2 (.split 3 5 1 (.split 3
    5 2 (.un3 2 3 5 1) (.e22 3 5 1 2)) (.e22 3 5 1 2)) (.e22 1 3 2 5))) (.e22 1 4 2 3)) (.split 3
    1 4 (.e22 1 2 3 4) (.un1 1 3 4 2))])

def disjointB_51 : Cert := .top 1 (seq [
    disjointB_11,
    disjointB_21,
    disjointB_35,
    disjointB_50])

def disjointB : Cert := disjointB_51

def stepS_1 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 2 3 5,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3])

def stepS_2 : Cert := .sink 3 (seq [
    .un3 0 1 3 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) stepS_1

def stepS_3 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .split 3 2 4 (.e22 2 3 1 4) (.e31 4 1 2 3),
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 5 (.un3 5 1 4 3) (.split 5 1 2 (.e22 1 5 2 3) (.split 5 1 4 (.split 5 3 2 (.split
    5 3 4 (.un3 4 3 5 1) (.sad 5 1 3 2 4)) (.un1 3 2 5 0)) (.un1 1 4 5 0))),
    .split 3 5 1 (.split 5 2 1 (.split 5 2 3 (.un3 3 2 5 0) (.split 5 2 7 (.e22 2 5 3 7) (.split
    5 3 1 (.un3 1 3 5 0) (.split 5 3 7 (.sad 5 2 3 1 7) (.un3 7 2 3 5))))) (.e22 2 3 1 5)) (.un1
    5 1 3 2),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 6 1 3 (.split 6 3 1 (.un3 1 3 6 0) (.split
    6 3 2 (.e22 3 6 1 2) (.split 3 1 2 (.e22 1 3 2 6) (.e22 1 6 2 3)))) (.un1 1 3 6 0)) (.un1 6 1
    2 3))])

def stepS_4 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) stepS_3

def stepS_5 : Cert := .top 2 (seq [
    .split 3 4 0 (.split 3 4 2 (.un1 4 0 2 3) (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 2 (.e22 1
    4 2 3) (.split 4 1 3 (.e22 1 4 0 3) (.split 4 3 2 (.split 3 1 4 (.e22 1 3 2 4) (.un1 1 3 4
    0)) (.un1 3 2 4 0)))))) (.un1 4 0 3 1),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 4 0 (.split 3 5 1 (.split 4 1 0 (.un3 0 1 4 2) (.split
    4 1 3 (.e22 1 4 0 3) (.split 5 1 3 (.split 5 3 1 (.un3 1 3 5 0) (.split 1 5 0 (.split 3 1 0
    (.split 3 1 4 (.e22 1 3 0 4) (.un1 1 3 4 0)) (.e22 1 5 0 3)) (.e22 3 5 0 1))) (.un1 1 3 5
    0)))) (.un1 5 1 3 2)) (.un1 4 0 3 1)),
    stepS_2,
    .split 3 0 1 (.split 3 0 2 (.e22 0 3 1 2) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 2 5 (.e22 0
    2 3 5) (.un3 5 0 2 3)))) (.un1 0 1 3 2),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 3 2 4 (.split 3 4 1
    (.un3 1 3 4 0) (.split 4 2 1 (.e22 2 4 1 3) (.e22 2 3 1 4))) (.un3 4 2 5 3)) (.e22 3 5 1 4)))
    (.split 3 1 4 (.e22 1 3 4 5) (.split 4 1 3 (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 5
    (.split 3 2 4 (.e22 2 3 4 5) (.e22 1 2 3 4)) (.un1 3 4 5 0))) (.un1 1 3 4 0)))) (.e31 4 1 2
    5)) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    stepS_4,
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.un3 5
    1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 3 1 (.split 4 6 1 (.split 5 1 4 (.split 6 1 4
    (.split 6 4 1 (.un3 1 4 6 0) (.split 3 1 4 (.split 3 1 6 (.e22 1 3 4 6) (.split 3 4 1 (.un3 1
    3 4 0) (.split 3 6 1 (.split 5 3 4 (.split 6 4 3 (.e22 4 6 1 3) (.split 3 4 6 (.split 3 5 4
    (.un3 4 3 5 1) (.split 3 5 6 (.sad 3 1 5 4 6) (.sad 3 4 5 1 6))) (.un1 4 3 6 1))) (.e22 1 3 4
    5)) (.e22 4 6 1 3)))) (.un1 1 3 4 0))) (.un1 1 4 6 0)) (.un1 1 4 5 0)) (.un1 6 1 4 2)) (.un1
    3 1 4 2))))) (.un1 5 1 3 2)),
    .split 3 5 1 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2
    5 0) (.split 5 2 4 (.split 5 3 1 (.un3 1 3 5 0) (.split 5 3 2 (.split 5 4 1 (.un3 1 4 5 0)
    (.split 5 4 2 (.e13 4 1 2 5) (.split 5 1 2 (.e22 1 4 2 5) (.split 5 2 1 (.split 5 3 4 (.split
    5 4 3 (.sad 5 2 4 1 3) (.split 3 4 5 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 4 3 5
    (.un3 5 3 4 2) (.e13 3 1 4 5)) (.e22 3 5 1 4))) (.un1 4 3 5 1))) (.sad 5 1 3 2 4)) (.e22 2 5
    1 4))))) (.un1 3 2 5 0))) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1 4 2))) (.un1 5 1 3 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2 5 0) (.split
    5 3 2 (.split 5 4 1 (.un3 1 4 5 0) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 2) (.split 5 4 2
    (.split 2 4 1 (.e13 4 1 2 5) (.e22 4 5 1 2)) (.e22 3 4 2 5))) (.split 5 4 3 (.split 5 2 1
    (.sad 5 2 4 1 3) (.split 5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5))))
    (.un1 4 3 5 1)))) (.un1 3 2 5 0))) (.un1 1 4 5 0)) (.un1 5 1 4 2))])

def stepS_6 : Cert := .sink 2 (seq [
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3))]) stepS_5

def stepS_7 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e13 3 0 1 2,
    .split 2 1 3 (.e22 1 2 0 3) (.e31 3 0 1 2),
    .e13 3 0 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e31 3 1 2 4)) (.un1
    1 3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3
    2 4 0) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 5 2 4 (.un3 4 2 5 1) (.un1 2 4 5 0))))) (.un1 1
    3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.split 2 1 3 (.e22 1
    2 3 5) (.e31 3 1 2 5))) (.un1 1 3 5 0))])

def stepS_8 : Cert := .sink 2 (seq [
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1]) stepS_7

def stepS_9 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split 4 2 3 (.un3 3 2 4 0) (.split 4 3 2 (.split
    5 1 3 (.un3 3 1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 3 2 5 (.split 3 4 1
    (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 1 (.un3
    1 3 4 0) (.split 4 3 5 (.sad 4 2 3 1 5) (.un3 5 2 3 4))))) (.un1 1 3 4 0)) (.e22 2 4 1 3))
    (.e31 5 1 2 3)) (.un1 1 3 5 0)))) (.un1 3 2 4 0))) (.un1 2 1 4 0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 3 2 (.split 5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4
    1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5)
    (.un1 1 4 5 0)) (.un1 1 3 4 0)) (.un1 1 3 5 0))))) (.un1 3 2 4 0)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2 3 5 1)
    (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5) (.sad
    3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)) (.un1 3 2 5 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 1) (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2
    3 5 1) (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5)
    (.sad 3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)))) (.un1 1 4 6 0)) (.un1 3 2 5 0)))))),
    .split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 3 1 (.split
    5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4 1 5 2) (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1
    (.split 5 6 1 (.split 6 1 5 (.split 6 5 1 (.un3 1 5 6 0) (.split 3 1 4 (.split 3 1 5 (.split
    4 1 5 (.split 4 1 6 (.e22 1 4 5 6) (.split 4 5 1 (.un3 1 4 5 0) (.split 4 6 1 (.split 6 5 4
    (.e22 5 6 1 4) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 1)
    (.split 4 3 6 (.sad 4 1 3 5 6) (.split 4 5 6 (.sad 4 3 5 1 6) (.un1 5 4 6 1)))) (.sad 3 1 4 2
    5)))) (.e22 5 6 1 4)))) (.un1 1 4 5 0)) (.un1 1 3 5 0)) (.un1 1 3 4 0))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 4 1 5 2))))) (.un1 3 1 4 2)))) (.un1 4 2 3 1),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 3 (.un3 3 2 6 0) (.split 6 2 5 (.split 6 3 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2
    (.e13 5 1 2 6) (.split 3 2 5 (.split 3 6 5 (.split 6 1 2 (.e22 1 5 2 6) (.split 6 3 5 (.un3 5
    3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6 3 5)) (.un1 2 3 5 1)))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))
    (.un1 1 5 6 0)) (.un1 6 1 5 2))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 5 1 6 (.un3 6 1 5 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 6 1 4 (.split 6 1 5 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4
    (.un3 4 2 6 1) (.split 6 2 5 (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 2 5 (.split
    3 6 5 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 3 5 (.un3 5 3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6
    3 5)) (.un1 2 3 5 1))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 1 4 6 0))))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 1 (.split 4 6 1 (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 4 (.split 6 1 5 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 2 1 4 (.e22 1
    2 4 6) (.split 2 4 1 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 2 1 (.split 6 4 5 (.split 6 5 4
    (.sad 6 2 5 1 4) (.split 4 5 6 (.split 4 6 5 (.un3 5 4 6 1) (.split 5 4 1 (.split 5 4 6 (.un3
    6 4 5 2) (.e13 4 1 5 6)) (.e22 4 6 1 5))) (.un1 5 4 6 1))) (.sad 6 1 4 2 5)) (.un3 1 2 4 6)))
    (.e22 4 6 1 2)))) (.un1 4 2 6 1)))) (.un1 1 5 6 0)) (.un1 1 4 6 0)) (.un1 6 1 5 2))) (.un1 6
    1 4 2)) (.un1 2 1 4 0)))])

def stepS_10 : Cert := .sink 2 (seq [
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1]) stepS_9

def stepS_11 : Cert := .top 1 (seq [
    stepS_6,
    stepS_8,
    stepS_10])

def stepS_12 : Cert := .top 2 (seq [
    .e22 0 2 1 4,
    .e22 0 2 1 4,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 3 1 (.split 4 5 1 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3
    (.un3 3 2 5 1) (.split 5 4 2 (.split 3 2 5 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 3 (.sad 4
    1 5 2 3) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 2 4 (.e22 2 3 1 4) (.split 4 2 3 (.sad 4 2 5
    1 3) (.un1 2 3 4 0)))))) (.un1 2 3 5 0)) (.e22 1 4 2 5)))) (.un1 1 2 5 0)) (.e22 2 5 1 4))
    (.un1 3 1 4 0))))) (.un1 1 2 4 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))])

def stepS_13 : Cert := .sink 2 (seq [
    .un3 3 0 2 1,
    .un3 3 0 2 1,
    .un3 3 0 2 1,
    .un3 3 0 2 1]) stepS_12

def stepS_14 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 1 5 (.un3 5 1 4 2) (.split
    4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 4 5 1 (.split 5 1 2
    (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split
    3 2 4 (.split 3 4 2 (.un3 2 3 4 0) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 3 1 (.split 5 1 3
    (.un1 1 3 4 5) (.split 5 2 3 (.sad 5 1 2 3 4) (.split 5 3 1 (.split 5 3 2 (.split 3 1 2
    (.split 3 1 5 (.e22 1 3 2 5) (.split 3 2 1 (.un1 2 1 4 3) (.split 3 2 5 (.split 3 4 5 (.sad 3
    1 4 2 5) (.sad 3 2 4 1 5)) (.un1 2 3 5 0)))) (.un3 2 1 4 3)) (.sad 5 3 4 1 2)) (.un3 1 3 4
    5)))) (.e13 3 1 2 4)))) (.un1 2 3 4 0)) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 1 2 5 0))
    (.un1 5 1 4 2)) (.e22 1 3 2 4))))) (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 5 3 2 (.split 3 2 5
    (.split 3 5 2 (.un3 2 3 5 0) (.split 5 1 3 (.e31 3 1 2 5) (.split 5 3 1 (.split 3 1 2 (.split
    3 1 4 (.e22 1 3 2 4) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 4 1 (.split 3 5 4 (.sad 3 1 5 2
    4) (.split 4 2 3 (.e22 2 4 1 3) (.split 3 2 4 (.sad 3 2 5 1 4) (.un1 2 3 4 0)))) (.e22 2 4 1
    3)))) (.e22 1 5 2 3)) (.e13 3 1 2 5)))) (.un1 2 3 5 0)) (.e22 1 3 2 5)))) (.un1 1 2 5 0)))
    (.un1 1 2 4 0)) (.un1 5 1 3 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split 3 4 1 (.split 3 5 1 (.split
    4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 2 1
    (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 3 2 4 (.split 3 2 5 (.split 3 4 2 (.un3 2
    3 4 0) (.split 3 1 2 (.split 3 2 1 (.un1 2 1 4 3) (.split 3 4 5 (.sad 3 1 4 2 5) (.sad 3 2 4
    1 5))) (.un3 2 1 4 3))) (.un1 2 3 5 0)) (.un1 2 3 4 0)))) (.e22 1 3 2 4)))) (.un1 1 2 4 0))
    (.un1 5 1 3 2)) (.un1 4 1 3 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2)))])

def stepS_15 : Cert := .sink 2 (seq [
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3]) stepS_14

def stepS_16 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split
    5 1 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 4 1 (.split 3 2 4
    (.e22 2 3 1 4) (.split 4 1 5 (.split 4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.sad 4 1 2 3 5))
    (.un1 2 3 4 0)) (.un1 1 4 5 0))) (.e22 2 4 1 5)))) (.un1 1 2 5 0)) (.un1 3 1 4 0)))) (.un1 1
    2 4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split 4 1 5 (.sad 4 1 2 3
    5) (.un1 1 4 5 0)))) (.un1 2 3 4 0)))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 6 (.un3 6
    1 4 2) (.split 4 2 3 (.split 4 3 1 (.split 4 3 2 (.un3 2 3 4 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 3 4) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 3 6 (.sad 4 1 3 2 6) (.sad 4 2 3 1 6)) (.un1 2 4 6 0))) (.un1 1 2 4 0)) (.e22
    3 4 1 2))))) (.un1 3 1 4 0)) (.un1 2 3 4 0)))) (.un1 4 2 3 1)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 1 2 (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 2 (.split 4 6 1 (.split 5 1 2 (.split 5
    1 6 (.e22 1 5 2 6) (.split 5 4 1 (.split 5 4 2 (.un3 2 4 5 0) (.split 5 4 6 (.sad 5 1 4 2 6)
    (.split 6 1 5 (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 5 (.e13 4 1 5 6) (.e22 1 4 5 6)))
    (.un1 1 5 6 0)))) (.un1 4 1 5 2))) (.un1 1 2 5 0)) (.un1 6 1 4 2)) (.e22 1 5 2 4))) (.un1 1 2
    4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def stepS_17 : Cert := .sink 2 (seq [
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1,
    .un3 4 0 2 1]) stepS_16

def stepS_18 : Cert := .top 1 (seq [
    stepS_13,
    stepS_15,
    stepS_17])

def stepS_19 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 4 0 1 (.e22 0 4 1 3) (.un1 0 1 4 2),
    .split 2 1 3 (.un1 1 0 3 2) (.e22 0 1 2 3),
    .split 2 1 3 (.un1 1 0 3 2) (.e22 0 1 2 3),
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 3 (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 0 1 2)) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_20 : Cert := .sink 3 (seq [
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4)]) stepS_19

def stepS_21 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 4 0 1 (.e22 0 4 1 3) (.un1 0 1 4 2),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 3 (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 0 1 2)) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_22 : Cert := .sink 3 (seq [
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4)]) stepS_21

def stepS_23 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 4 0 1 (.e22 0 4 1 3) (.un1 0 1 4 2),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 3 (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 0 1 2)) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_24 : Cert := .sink 3 (seq [
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4)]) stepS_23

def stepS_25 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 4 0 1 (.e22 0 4 1 3) (.un1 0 1 4 2),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 3 (.e22 1 2 0 3) (.e22 0 1 2 3),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .split 2 1 0 (.un3 0 1 2 3) (.split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2)),
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 3 (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 0 1 2)) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 2 1 3 (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 0 1 2)) (.e22 0 1 2 3),
    .split 0 2 5 (.e22 0 2 3 5) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 3 (.split 2 1 5 (.e22 1
    2 3 5) (.e31 5 0 1 2)) (.e22 0 1 2 3))),
    .split 0 2 6 (.un3 6 0 2 3) (.split 1 0 6 (.un3 6 0 1 3) (.split 2 1 6 (.un3 6 1 2 3) (.e31 6
    0 1 2))),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 2 1 4 (.un3 4 1 2 3) (.e31 4 0 1 2),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 6 (.un3 6 0 2 3) (.split 1 0 6 (.un3 6 0 1 3) (.split 2 1 6 (.un3 6 1 2 3) (.e31 6
    0 1 2)))])

def stepS_26 : Cert := .sink 3 (seq [
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4),
    .split 4 0 2 (.un3 2 0 4 1) (.e22 0 3 2 4)]) stepS_25

def stepS_27 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 4 2 3 0,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .split 4 0 2 (.un3 2 0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 0 5 (.e22 0 4 3 5) (.split
    4 2 5 (.un3 5 2 4 3) (.split 4 5 2 (.split 5 0 4 (.e22 0 5 2 4) (.split 5 2 4 (.e22 0 2 4 5)
    (.un1 2 4 5 1))) (.un1 5 2 4 3))))),
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def stepS_28 : Cert := .sink 3 (seq [
    .un3 0 1 3 2,
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3)]) stepS_27

def stepS_29 : Cert := .top 3 (seq [
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .split 4 0 2 (.un3 2 0 4 1) (.un1 0 2 4 3),
    .un1 5 0 3 2,
    .un1 4 2 3 0,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.un3 5 2 4 3) (.split 4 5 1 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.un1 2 4 5 1))) (.e22 2 5 1 4))),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.un3 5 2 4 3) (.split 4 5 1 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.un1 2 4 5 1))) (.e22 2 5 1 4))),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3)])

def stepS_30 : Cert := .sink 3 (seq [
    .un3 5 0 3 2,
    .un3 5 0 3 2,
    .un3 5 0 3 2,
    .un3 5 0 3 2,
    .un3 5 0 3 2]) stepS_29

def stepS_31 : Cert := .top 2 (seq [
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    stepS_28,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    stepS_30,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1
    2 4 5) (.e31 4 1 2 5))) (.un1 1 4 5 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1
    2 4 5) (.e31 4 1 2 5))) (.un1 1 4 5 0))])

def stepS_32 : Cert := .sink 2 (seq [
    stepS_20,
    stepS_22,
    stepS_24,
    stepS_26]) stepS_31

def stepS_33 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 2 1 4 (.e22 1 2 0 4) (.split 4 0 2 (.un3 2 0 4 1) (.split 4 1 2 (.split 1 0 4 (.e22 0
    1 2 4) (.e31 4 0 1 2)) (.un1 1 2 4 0))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 4 2 1 (.un3 1 2 4 0) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.un3 4 2 5 0) (.split
    5 4 1 (.split 4 2 5 (.e22 2 4 1 5) (.un1 2 4 5 1)) (.e22 2 4 1 5)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    4 1 5 (.e31 5 1 2 4) (.un1 1 4 5 0)))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 5 1 2 (.split 5 2 4 (.un3 4 2 5 0) (.split 5 4 2 (.split 4 2 5 (.split 4 5 2 (.un3 2 4
    5 1) (.split 2 1 4 (.e22 1 2 4 5) (.e22 1 5 2 4))) (.un1 2 4 5 1)) (.un1 4 2 5 0))) (.un1 1 2
    5 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    4 1 5 (.e31 5 1 2 4) (.un1 1 4 5 0)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 4 5) (.e31 5 1 2 6)))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 2 4 5 1))))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def stepS_34 : Cert := .sink 2 (seq [
    .split 3 0 1 (.split 3 0 5 (.un3 5 0 3 1) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 0 5 (.un3 5
    0 4 1) (.split 5 0 1 (.split 5 0 4 (.split 5 4 1 (.split 3 0 4 (.split 4 0 1 (.split 4 5 1
    (.un3 1 4 5 0) (.split 4 5 3 (.sad 4 0 5 1 3) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 0)
    (.un1 5 3 4 1)) (.e22 0 3 4 5)))) (.e22 0 3 1 4)) (.un1 0 3 4 2)) (.e22 0 4 1 5)) (.un1 0 4 5
    2)) (.un1 0 1 5 2))))) (.un1 0 1 3 2),
    .split 3 0 1 (.split 3 0 5 (.un3 5 0 3 1) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 0 5 (.un3 5
    0 4 1) (.split 5 0 1 (.split 5 0 4 (.split 5 4 1 (.split 3 0 4 (.split 4 0 1 (.split 4 5 1
    (.un3 1 4 5 0) (.split 4 5 3 (.sad 4 0 5 1 3) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 0)
    (.un1 5 3 4 1)) (.e22 0 3 4 5)))) (.e22 0 3 1 4)) (.un1 0 3 4 2)) (.e22 0 4 1 5)) (.un1 0 4 5
    2)) (.un1 0 1 5 2))))) (.un1 0 1 3 2),
    .split 3 0 1 (.split 3 0 5 (.un3 5 0 3 1) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 0 5 (.un3 5
    0 4 1) (.split 5 0 1 (.split 5 0 4 (.split 5 4 1 (.split 3 0 4 (.split 4 0 1 (.split 4 5 1
    (.un3 1 4 5 0) (.split 4 5 3 (.sad 4 0 5 1 3) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 0)
    (.un1 5 3 4 1)) (.e22 0 3 4 5)))) (.e22 0 3 1 4)) (.un1 0 3 4 2)) (.e22 0 4 1 5)) (.un1 0 4 5
    2)) (.un1 0 1 5 2))))) (.un1 0 1 3 2),
    .split 3 0 1 (.split 3 0 5 (.un3 5 0 3 1) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 0 5 (.un3 5
    0 4 1) (.split 5 0 1 (.split 5 0 4 (.split 5 4 1 (.split 3 0 4 (.split 4 0 1 (.split 4 5 1
    (.un3 1 4 5 0) (.split 4 5 3 (.sad 4 0 5 1 3) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 0)
    (.un1 5 3 4 1)) (.e22 0 3 4 5)))) (.e22 0 3 1 4)) (.un1 0 3 4 2)) (.e22 0 4 1 5)) (.un1 0 4 5
    2)) (.un1 0 1 5 2))))) (.un1 0 1 3 2),
    .split 3 0 1 (.split 3 0 5 (.un3 5 0 3 1) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 0 5 (.un3 5
    0 4 1) (.split 5 0 1 (.split 5 0 4 (.split 5 4 1 (.split 3 0 4 (.split 4 0 1 (.split 4 5 1
    (.un3 1 4 5 0) (.split 4 5 3 (.sad 4 0 5 1 3) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 0)
    (.un1 5 3 4 1)) (.e22 0 3 4 5)))) (.e22 0 3 1 4)) (.un1 0 3 4 2)) (.e22 0 4 1 5)) (.un1 0 4 5
    2)) (.un1 0 1 5 2))))) (.un1 0 1 3 2)]) stepS_33

def stepS_35 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 2 1 3 (.un1 1 0 3 2) (.e22 0 1 2 3),
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un3 0 1 2 3,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_36 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_35

def stepS_37 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_38 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_37

def stepS_39 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2)))])

def stepS_40 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_39

def stepS_41 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 2 1 3 (.un3 3 1 2 0) (.e22 0 1 2 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 6 (.un3 6 0 2 3) (.split 1 0 6 (.un3 6 0 1 3) (.split 2 1 6 (.un3 6 1 2 3) (.e31 6
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.un3 5 1 2 3) (.e31 5
    0 1 2))),
    .split 0 2 6 (.un3 6 0 2 3) (.split 1 0 6 (.un3 6 0 1 3) (.split 2 1 6 (.un3 6 1 2 3) (.e31 6
    0 1 2)))])

def stepS_42 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_41

def stepS_43 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 3) (.split 4 5 0 (.split
    5 1 0 (.un3 0 1 5 2) (.split 5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0))) (.e22 1 5 0 4)))) (.un1 5
    0 1 3),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def stepS_44 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_43

def stepS_45 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 4 1 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2))),
    .split 0 2 5 (.un3 5 0 2 3) (.split 1 0 5 (.un3 5 0 1 3) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5
    0 1 2)))])

def stepS_46 : Cert := .sink 3 (seq [
    .un3 0 1 3 2,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_45

def stepS_47 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .split 3 1 4 (.e22 1 3 0 4) (.e31 4 0 1 3),
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .un1 4 1 3 2,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4 3 5 0) (.e31 4 1 3 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split
    4 2 6 (.e22 2 4 3 6) (.split 4 6 1 (.split 6 1 4 (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))
    (.un1 1 4 6 0)) (.un1 6 1 4 3))))),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4 3 5 0) (.e31 4 1 3 5)) (.un1
    1 4 5 0)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 3 4 (.un3 4
    3 5 0) (.e31 4 1 3 5)) (.un1 1 4 5 0))),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def stepS_48 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_47

def stepS_49 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 4 1 3,
    .e13 4 0 1 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .un1 4 2 3 0,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .un1 4 2 3 0,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .split 5 1 2 (.e22 1 5 2 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def stepS_50 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_49

def stepS_51 : Cert := .top 2 (seq [
    stepS_44,
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 0 (.un3 0 1 5 2) (.split 5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0))) (.e22 1 5 0 4)))) (.e22 2
    5 0 1),
    stepS_46,
    .split 1 0 5 (.e22 0 1 2 5) (.split 1 5 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0
    3 2 5) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split 3 2 0 (.split 3 5 0
    (.split 5 0 3 (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 3 (.e22 1 5 0 3) (.e22 0 1 3 5)))
    (.un1 0 3 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1)))))) (.e22 2 5 0 1)),
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0)) (.e22 1 5 0 4)))) (.un1 5 0 1 2),
    .split 2 3 1 (.split 3 0 1 (.split 3 0 5 (.un3 5 0 3 2) (.split 3 2 0 (.split 3 2 1 (.e22 2 3
    0 1) (.split 3 2 5 (.sad 3 0 2 1 5) (.split 5 2 3 (.un3 3 2 5 0) (.un1 2 3 5 1)))) (.un1 2 0
    3 1))) (.un1 0 1 3 2)) (.un1 3 1 2 0),
    .split 1 5 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 0 (.split
    5 1 4 (.e22 1 5 0 4) (.un1 1 4 5 0)) (.e22 1 5 0 4)))) (.un1 5 0 1 2),
    stepS_48,
    stepS_50,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 0) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.split 4 5 2 (.e22 4 5 1 2) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5
    1 6))) (.e22 1 2 4 6))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 1 4 6 0)) (.un1 4 2 5 0))))
    (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    .split 2 3 1 (.split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 1 5 (.un3 5 1
    4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 3 2 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0)
    (.split 5 2 3 (.un3 3 2 5 0) (.split 5 2 4 (.un3 4 2 5 0) (.split 5 3 2 (.split 3 2 5 (.split
    4 2 5 (.split 4 3 1 (.split 4 3 5 (.split 5 3 1 (.split 3 2 1 (.e22 2 3 1 5) (.split 3 4 5
    (.un3 5 3 4 2) (.sad 3 2 4 1 5))) (.e13 3 1 2 5)) (.sad 4 2 3 1 5)) (.e13 3 1 2 4)) (.e22 1 2
    4 5)) (.un1 2 3 5 1)) (.un1 3 2 5 0))))) (.un1 1 4 5 0)) (.e22 1 3 2 4)))) (.un1 1 2 4 0))
    (.un1 4 1 3 2))) (.un1 3 1 2 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 0) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.split 4 5 2 (.e22 4 5 1 2) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5
    1 6))) (.e22 1 2 4 6))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 1 4 6 0)) (.un1 4 2 5 0))))
    (.un1 1 4 5 0)) (.un1 5 1 4 2)))])

def stepS_52 : Cert := .sink 2 (seq [
    stepS_36,
    stepS_38,
    stepS_40,
    stepS_42]) stepS_51

def stepS_53 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .split 4 1 2 (.split 4 1 3 (.un1 1 2 3 4) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split
    4 3 1 (.split 4 3 5 (.un3 5 3 4 1) (.split 5 1 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 4 1 5
    (.split 4 2 5 (.sad 4 2 3 1 5) (.sad 4 1 2 3 5)) (.un1 1 4 5 0))) (.un1 1 2 5 0))) (.un3 1 2
    3 4)) (.e22 1 2 3 4)))) (.un1 1 2 4 0),
    .e13 5 1 2 3,
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .e22 1 5 2 3,
    .e13 5 1 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .e22 1 5 2 3,
    .split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 4 (.e22 1 5 2 4) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 4 1 (.split 4 1 5 (.split 4 2 5
    (.e22 2 4 1 5) (.split 4 1 3 (.un1 1 3 5 4) (.split 4 2 3 (.sad 4 1 2 3 5) (.e22 1 2 3 4))))
    (.un1 1 4 5 0)) (.e22 2 4 1 5))))) (.un1 1 2 5 0))) (.un1 1 2 4 0),
    .split 2 6 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 6 (.un3 6 2 5 3) (.split 5 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.un1 2 5 6 1))) (.e22 2 6 1 5)))) (.e22 3
    6 1 2),
    .e22 1 5 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .e13 5 1 2 3,
    .split 3 2 5 (.e22 2 3 1 5) (.e31 5 1 2 3),
    .split 4 1 2 (.split 4 1 3 (.un1 1 2 3 4) (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 4 (.e22 1 5 2 4) (.split 5 4 3 (.split 4 1 5 (.e22 1 4 3 5) (.un1 1 4 5 0)) (.un1 4 3 5
    0)))) (.un1 1 2 5 0))) (.un1 1 2 4 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split 4 3 5 (.un3 5 3 4 1) (.split 4 2 5 (.sad 4
    2 3 1 5) (.un3 5 2 3 4))) (.un3 1 2 3 4)),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 4 1 2 (.un3 2 1 4 3) (.un1 1 2 4 0),
    .split 2 6 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 6 (.un3 6 2 5 3) (.split 5 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.un1 2 5 6 1))) (.e22 2 6 1 5)))) (.un1 6
    1 2 3),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.split
    5 1 6 (.e22 1 5 2 6) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.split 5 6 1 (.split 5 6 3
    (.split 6 1 5 (.e22 1 6 3 5) (.un1 1 5 6 0)) (.sad 5 2 6 1 3)) (.e22 2 6 1 5)) (.un1 2 3 5
    1))))) (.un1 1 2 5 0)) (.un1 6 1 2 3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3)),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 6 (.un3 6 1 4 3) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split 6 1 4 (.split 6 2 1 (.un3 1 2 6 0)
    (.split 6 2 4 (.e22 2 6 1 4) (.e22 1 2 4 6))) (.un1 1 4 6 0)) (.un1 6 1 4 3))))) (.un1 6 1 2
    3))])

def stepS_54 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_53

def stepS_55 : Cert := .top 2 (seq [
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split 3 2 0 (.split 3 2 1 (.e22 2 3 0 1) (.split
    3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2) (.split 4 0 3
    (.e22 0 4 2 3) (.split 1 3 0 (.split 3 0 4 (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 4 (.sad 3
    1 2 0 4) (.sad 3 0 1 2 4))) (.un1 0 3 4 2)) (.e22 2 3 0 1)))) (.un1 0 1 4 2)) (.un1 4 2 3
    0)))) (.un1 2 0 3 1)) (.e22 0 1 2 3)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 3 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.un3 5
    0 3 1) (.split 3 1 2 (.split 3 2 0 (.split 3 2 1 (.e22 2 3 0 1) (.split 5 2 3 (.un3 3 2 5 0)
    (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 2 5 (.sad 3 0 2 1 5) (.un1 2 3 5 1))
    (.un1 0 1 3 2))))) (.un1 2 0 3 1)) (.e22 0 1 2 3)))) (.un1 3 1 2 0)),
    .split 1 6 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 6 0 (.split
    6 1 0 (.un3 0 1 6 2) (.split 6 1 4 (.e22 1 6 0 4) (.un1 1 4 6 0))) (.e22 1 6 0 4)))) (.e22 2
    6 0 1),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    .split 0 2 5 (.e22 0 2 1 5) (.e31 5 0 1 2),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 5 (.e22 1 2 0 5) (.e31 5 0 1 2)),
    stepS_54,
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 1 (.split 3 2 5 (.e22 2
    3 1 5) (.un1 2 3 5 1)) (.un1 3 1 5 0))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 4 6 1 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 2 (.split 2 1 4
    (.e22 1 2 4 6) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.e22 2
    4 1 5) (.split 4 2 6 (.split 4 5 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 4 1 5 (.sad 4 1 2 5
    6) (.un1 1 4 5 0))) (.e22 1 5 2 4)) (.e22 1 2 4 6)))) (.un1 1 2 4 0)) (.e22 4 6 1 2))) (.un1
    4 2 6 0)))) (.un1 1 4 6 0))) (.un1 1 2 5 0)) (.un1 6 1 4 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 2 3 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 1 (.split
    3 2 5 (.e22 2 3 1 5) (.un1 2 3 5 1)) (.un1 3 1 5 0)))) (.un1 3 1 2 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def stepS_56 : Cert := .sink 2 (seq [
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 5 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 5 (.un3 5 0 3 1) (.split 3 1 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2)
    (.split 5 0 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 2 4 1 (.split
    3 0 1 (.split 3 1 5 (.split 3 2 5 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 1
    (.un3 1 2 4 0) (.split 3 0 4 (.split 3 2 1 (.split 3 2 4 (.un1 2 1 4 3) (.sad 3 0 2 4 5))
    (.sad 3 0 2 1 5)) (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.e22 1 2 3 5)) (.e22 0 1 3 5)) (.un1 0 1
    3 2)) (.e22 0 4 1 2)))) (.un1 0 3 5 2))) (.un1 0 1 4 2)) (.e22 0 1 2 3)))) (.e31 5 0 1 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 5 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 5 (.un3 5 0 3 1) (.split 3 1 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2)
    (.split 5 0 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 2 4 1 (.split
    3 0 1 (.split 3 1 5 (.split 3 2 5 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 1
    (.un3 1 2 4 0) (.split 3 0 4 (.split 3 2 1 (.split 3 2 4 (.un1 2 1 4 3) (.sad 3 0 2 4 5))
    (.sad 3 0 2 1 5)) (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.e22 1 2 3 5)) (.e22 0 1 3 5)) (.un1 0 1
    3 2)) (.e22 0 4 1 2)))) (.un1 0 3 5 2))) (.un1 0 1 4 2)) (.e22 0 1 2 3)))) (.e31 5 0 1 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 5 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 5 (.un3 5 0 3 1) (.split 3 1 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2)
    (.split 5 0 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 2 4 1 (.split
    3 0 1 (.split 3 1 5 (.split 3 2 5 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 1
    (.un3 1 2 4 0) (.split 3 0 4 (.split 3 2 1 (.split 3 2 4 (.un1 2 1 4 3) (.sad 3 0 2 4 5))
    (.sad 3 0 2 1 5)) (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.e22 1 2 3 5)) (.e22 0 1 3 5)) (.un1 0 1
    3 2)) (.e22 0 4 1 2)))) (.un1 0 3 5 2))) (.un1 0 1 4 2)) (.e22 0 1 2 3)))) (.e31 5 0 1 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 5 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 5 (.un3 5 0 3 1) (.split 3 1 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2)
    (.split 5 0 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 2 4 1 (.split
    3 0 1 (.split 3 1 5 (.split 3 2 5 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 1
    (.un3 1 2 4 0) (.split 3 0 4 (.split 3 2 1 (.split 3 2 4 (.un1 2 1 4 3) (.sad 3 0 2 4 5))
    (.sad 3 0 2 1 5)) (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.e22 1 2 3 5)) (.e22 0 1 3 5)) (.un1 0 1
    3 2)) (.e22 0 4 1 2)))) (.un1 0 3 5 2))) (.un1 0 1 4 2)) (.e22 0 1 2 3)))) (.e31 5 0 1 2))),
    .split 0 2 5 (.e22 0 2 1 5) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 5 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 5 (.un3 5 0 3 1) (.split 3 1 2 (.split 4 0 1 (.split 4 0 2 (.e22 0 4 1 2)
    (.split 5 0 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 2 4 1 (.split
    3 0 1 (.split 3 1 5 (.split 3 2 5 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 1
    (.un3 1 2 4 0) (.split 3 0 4 (.split 3 2 1 (.split 3 2 4 (.un1 2 1 4 3) (.sad 3 0 2 4 5))
    (.sad 3 0 2 1 5)) (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.e22 1 2 3 5)) (.e22 0 1 3 5)) (.un1 0 1
    3 2)) (.e22 0 4 1 2)))) (.un1 0 3 5 2))) (.un1 0 1 4 2)) (.e22 0 1 2 3)))) (.e31 5 0 1 2)))])
  stepS_55

def stepS_57 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 4 0 5 (.un3 5 0 4 1) (.split 4 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5
    1 2) (.split 5 0 4 (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 4 (.e22 1 5 0 4)
    (.sad 5 0 1 2 4)) (.un1 1 2 5 0))) (.un1 0 4 5 2))) (.un1 0 1 5 2)) (.un1 5 0 4 1))) (.un1 5
    0 2 1),
    .split 1 0 6 (.e22 0 1 2 6) (.split 6 0 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 0 2 6 (.e22 0
    2 1 6) (.e31 6 0 1 2))) (.un1 0 1 6 2)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 0 5 2 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 1 0 (.un3 0
    1 3 2) (.split 3 2 0 (.split 3 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split 5 0 3
    (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 3 (.e22 1 5 0 3) (.sad 5 0 1 2 3))
    (.un1 1 2 5 0))) (.un1 0 3 5 2))) (.un1 0 1 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1))))) (.un1 5
    0 2 1),
    .split 1 0 6 (.e22 0 1 2 6) (.split 1 6 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 6 (.e22 0
    3 2 6) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 6 (.un3 6 1 3 2) (.split 3 2 0 (.split 3 6 0
    (.split 6 0 3 (.split 6 1 0 (.un3 0 1 6 2) (.split 6 1 3 (.e22 1 6 0 3) (.e22 0 1 3 6)))
    (.un1 0 3 6 2)) (.e22 2 6 0 3)) (.un1 2 0 3 1)))))) (.e22 2 6 0 1)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 1 0 6 (.e22 0 1 2 6) (.split 1 6 0 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 6 (.e22 0
    3 2 6) (.split 3 1 0 (.un3 0 1 3 2) (.split 3 1 6 (.un3 6 1 3 2) (.split 3 2 0 (.split 3 6 0
    (.split 6 0 3 (.split 6 1 0 (.un3 0 1 6 2) (.split 6 1 3 (.e22 1 6 0 3) (.e22 0 1 3 6)))
    (.un1 0 3 6 2)) (.e22 2 6 0 3)) (.un1 2 0 3 1)))))) (.e22 2 6 0 1)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2
    3 4 1))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 1 0 (.un3 0
    1 3 2) (.split 3 2 0 (.split 3 5 0 (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split 5 0 3
    (.split 5 1 0 (.un3 0 1 5 2) (.split 5 1 2 (.split 5 1 3 (.e22 1 5 0 3) (.sad 5 0 1 2 3))
    (.un1 1 2 5 0))) (.un1 0 3 5 2))) (.un1 0 1 5 2)) (.e22 2 5 0 3)) (.un1 2 0 3 1))))) (.un1 5
    0 2 1),
    .split 2 3 1 (.split 3 0 1 (.split 3 0 6 (.un3 6 0 3 2) (.split 3 2 0 (.split 3 2 1 (.e22 2 3
    0 1) (.split 3 2 6 (.sad 3 0 2 1 6) (.split 6 2 3 (.un3 3 2 6 0) (.un1 2 3 6 1)))) (.un1 2 0
    3 1))) (.un1 0 1 3 2)) (.un1 3 1 2 0),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 4
    (.un3 4 2 5 0) (.split 3 2 4 (.split 3 4 2 (.un3 2 3 4 1) (.split 4 1 3 (.e31 3 1 2 4)
    (.split 4 3 1 (.split 3 1 2 (.split 3 1 5 (.e22 1 3 2 5) (.split 3 2 1 (.e22 2 3 1 4) (.split
    3 4 5 (.sad 3 1 4 2 5) (.split 3 5 1 (.split 3 5 4 (.split 5 2 3 (.e22 2 5 1 3) (.split 5 3 4
    (.un3 4 3 5 0) (.split 5 4 3 (.split 3 2 5 (.sad 3 2 4 1 5) (.split 4 2 5 (.e22 2 4 3 5)
    (.split 4 3 5 (.e22 2 3 4 5) (.un1 3 4 5 1)))) (.un1 4 3 5 0)))) (.sad 3 2 5 1 4)) (.e22 2 5
    1 3))))) (.e22 1 4 2 3)) (.e13 3 1 2 4)))) (.un1 2 3 4 1)))) (.un1 1 2 5 0)) (.e22 1 3 2
    4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 4 5 2 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1 (.split 5 6 1 (.split 6 1 5 (.split 6
    2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 2 1 5 (.e22 1 2 5 6)
    (.split 2 5 1 (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 6 (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 6 (.sad 5 1 4 2 6) (.sad 5 2 4 1 6))) (.e22 1
    2 5 6))) (.un1 1 2 5 0))) (.e22 5 6 1 2))) (.un1 5 2 6 1)))) (.un1 1 5 6 0)) (.un1 6 1 5 2))
    (.un1 4 1 5 2))) (.un1 5 2 4 1),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 1 2 (.split 4 2 3 (.split 4 2 5 (.un3 5 2
    4 1) (.split 4 3 2 (.un3 2 3 4 1) (.split 5 1 4 (.un3 4 1 5 2) (.split 3 1 2 (.e22 1 3 2 4)
    (.split 4 1 3 (.un1 1 2 3 4) (.split 4 1 5 (.sad 4 1 2 3 5) (.un1 1 4 5 0))))))) (.un1 2 3 4
    1)) (.un1 1 2 4 0)) (.un1 4 2 3 0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 3 4) (.split 2 4 1
    (.split 3 2 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.split 4 3 1 (.split
    4 3 6 (.split 1 4 6 (.split 4 1 6 (.un3 6 1 4 2) (.sad 4 1 3 2 6)) (.e22 2 4 1 6)) (.sad 4 2
    3 1 6)) (.un3 1 2 3 4)) (.un1 2 4 6 1))) (.un1 1 2 4 0)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))))
    (.un1 2 3 4 1)) (.un1 4 2 3 0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split 6 2 1 (.un3 1
    2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 3 2 1 (.split 3 2 6 (.e22 2 3 1 6) (.un1 2 3 6
    1)) (.e22 2 4 1 3)))) (.un1 2 3 4 1))),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 2 4 1 (.split 3 2 1 (.split 3 2 6
    (.e22 2 3 1 6) (.un1 2 3 6 1)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))) (.un1 2 3 4 1)) (.un1 4 2 3
    0)),
    .split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 2 3 (.split 4 3 2 (.un3 2 3 4 1) (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 2 4 1 (.split 3 2 1 (.split 3 2 6
    (.e22 2 3 1 6) (.un1 2 3 6 1)) (.e22 2 4 1 3)) (.e22 3 4 1 2))))) (.un1 2 3 4 1)) (.un1 4 2 3
    0)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 3 1 (.split 3 1 4 (.un3 4 1 3 2) (.split 3 1 6 (.un3 6
    1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3)
    (.split 4 3 2 (.split 6 2 3 (.un3 3 2 6 0) (.split 3 2 4 (.split 3 2 6 (.split 3 4 2 (.un3 2
    3 4 1) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 3 1 (.split 3 1 2 (.split 3 2 1 (.e22 2 3 1 4)
    (.split 3 4 6 (.sad 3 1 4 2 6) (.sad 3 2 4 1 6))) (.e22 1 4 2 3)) (.e13 3 1 2 4)))) (.un1 2 3
    6 1)) (.un1 2 3 4 1))) (.e22 1 3 2 4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)))) (.un1 3 1 2 0)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 3 1 4 (.un3 4 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split
    3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2
    (.split 4 5 2 (.split 5 1 2 (.split 5 2 3 (.un3 3 2 5 0) (.split 5 4 1 (.split 3 4 2 (.un3 2
    3 4 1) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 3 (.e31 3 1 2 5)
    (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 3 (.sad 5 1 4 2 3) (.split 3 1 2 (.split 3 4 5 (.sad
    3 1 4 2 5) (.un1 4 3 5 0)) (.e22 1 4 2 3)))))))) (.un1 4 1 5 2))) (.un1 1 2 5 0)) (.un1 5 2 4
    1)) (.e22 1 3 2 4)))) (.un1 1 2 4 0)) (.un1 4 1 3 2)))),
    .split 4 5 2 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1 (.split 5 6 1 (.split 6 1 5 (.split 6
    2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 2 1 5 (.e22 1 2 5 6)
    (.split 2 5 1 (.split 4 5 1 (.un3 1 4 5 0) (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 6 (.split 5 4 2 (.e22 4 5 1 2) (.split 5 4 6 (.sad 5 1 4 2 6) (.sad 5 2 4 1 6))) (.e22 1
    2 5 6))) (.un1 1 2 5 0))) (.e22 5 6 1 2))) (.un1 5 2 6 1)))) (.un1 1 5 6 0)) (.un1 6 1 5 2))
    (.un1 4 1 5 2))) (.un1 5 2 4 1),
    .split 2 3 1 (.split 3 5 1 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 3 2 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 5
    (.un3 5 2 6 1) (.split 6 3 2 (.split 3 2 6 (.split 5 2 6 (.split 5 3 1 (.split 5 3 6 (.split
    6 3 1 (.split 3 2 1 (.e22 2 3 1 6) (.split 3 5 6 (.un3 6 3 5 2) (.sad 3 2 5 1 6))) (.e13 3 1
    2 6)) (.sad 5 2 3 1 6)) (.e13 3 1 2 5)) (.e22 1 2 5 6)) (.un1 2 3 6 1)) (.un1 3 2 6 0)))))
    (.un1 1 5 6 0)) (.un1 3 2 5 0)))) (.un1 5 1 3 2)) (.un1 3 1 2 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 1 7 (.un3 7 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 5 (.un3 5 2 6 1) (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2 (.split 7 1 5 (.split 7 2 5
    (.un3 5 2 7 1) (.split 2 1 5 (.e22 1 2 5 6) (.split 2 5 1 (.split 5 1 2 (.split 5 2 1 (.un3 1
    2 5 0) (.split 5 2 7 (.split 5 6 2 (.e22 5 6 1 2) (.split 5 6 7 (.sad 5 1 6 2 7) (.sad 5 2 6
    1 7))) (.e22 1 2 5 7))) (.un1 1 2 5 0)) (.e22 5 6 1 2)))) (.un1 1 5 7 0)) (.un1 5 2 6 1))))
    (.un1 1 5 6 0)) (.un1 6 1 5 2)))])

def stepS_58 : Cert := .sink 2 (seq [
    .split 2 4 1 (.split 3 0 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 4 0 2 (.un3 2 0 4 1) (.split
    4 0 3 (.un3 3 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 3 0 4 (.split 4 0 1 (.split 4 2 3
    (.sad 4 0 2 1 3) (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.un1 2 3 4 1)) (.e22 0 3 2 4)))
    (.e22 0 3 1 4)) (.un1 0 3 4 2)))))) (.un1 0 1 3 2)) (.e22 0 4 1 2),
    .split 2 4 1 (.split 3 0 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 4 0 2 (.un3 2 0 4 1) (.split
    4 0 3 (.un3 3 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 3 0 4 (.split 4 0 1 (.split 4 2 3
    (.sad 4 0 2 1 3) (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.un1 2 3 4 1)) (.e22 0 3 2 4)))
    (.e22 0 3 1 4)) (.un1 0 3 4 2)))))) (.un1 0 1 3 2)) (.e22 0 4 1 2),
    .split 2 4 1 (.split 3 0 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 4 0 2 (.un3 2 0 4 1) (.split
    4 0 3 (.un3 3 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 3 0 4 (.split 4 0 1 (.split 4 2 3
    (.sad 4 0 2 1 3) (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.un1 2 3 4 1)) (.e22 0 3 2 4)))
    (.e22 0 3 1 4)) (.un1 0 3 4 2)))))) (.un1 0 1 3 2)) (.e22 0 4 1 2),
    .split 2 4 1 (.split 3 0 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 4 0 2 (.un3 2 0 4 1) (.split
    4 0 3 (.un3 3 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 3 0 4 (.split 4 0 1 (.split 4 2 3
    (.sad 4 0 2 1 3) (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.un1 2 3 4 1)) (.e22 0 3 2 4)))
    (.e22 0 3 1 4)) (.un1 0 3 4 2)))))) (.un1 0 1 3 2)) (.e22 0 4 1 2),
    .split 2 4 1 (.split 3 0 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 4 0 2 (.un3 2 0 4 1) (.split
    4 0 3 (.un3 3 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 3 0 4 (.split 4 0 1 (.split 4 2 3
    (.sad 4 0 2 1 3) (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.un1 2 3 4 1)) (.e22 0 3 2 4)))
    (.e22 0 3 1 4)) (.un1 0 3 4 2)))))) (.un1 0 1 3 2)) (.e22 0 4 1 2)]) stepS_57

def stepS_59 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 5 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e13 4 1 2 3,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 5 1 3 (.un3 3 1 5 0) (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .un1 4 2 3 0,
    .e13 4 1 2 3,
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .split 3 2 4 (.un3 4 2 3 0) (.e31 4 1 2 3),
    .split 5 1 2 (.un3 2 1 5 3) (.un1 1 2 5 0),
    .split 5 1 2 (.un3 2 1 5 3) (.un1 1 2 5 0),
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .un1 4 2 3 0,
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.e22 1 4 2 6) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split 4 6 1 (.split 4 6 3
    (.split 6 1 4 (.e22 1 6 3 4) (.un1 1 4 6 0)) (.sad 4 2 6 1 3)) (.e22 2 6 1 4)) (.un1 2 3 4
    1))))) (.un1 1 2 4 0)) (.un1 6 1 2 3)),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 2 3 (.split 4 5 1 (.split 4 5 3 (.split 5 1 3 (.un3 3 1 5 0) (.split 5 1 4
    (.e22 1 5 3 4) (.un1 1 4 5 0))) (.sad 4 2 5 1 3)) (.e22 2 5 1 4)) (.un1 2 3 4 1))))) (.un1 1
    2 4 0),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3),
    .split 2 6 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.un3 6 2 4 3) (.split 4 6 1 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.un1 2 4 6 1))) (.e22 2 6 1 4)))) (.un1 6
    1 2 3)])

def stepS_60 : Cert := .sink 3 (seq [
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1,
    .un3 2 0 3 1]) stepS_59

def stepS_61 : Cert := .top 2 (seq [
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 2 (.un3 2
    0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2 3 4 1)))) (.un1 4 2
    3 0))),
    .split 0 5 2 (.split 3 0 5 (.un3 5 0 3 1) (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split
    5 0 3 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.sad 5 0 1 2 3)) (.un1 1 2 5 0)) (.un1 0 3
    5 2))) (.un1 0 1 5 2))) (.un1 5 0 2 1),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .e13 4 0 1 2,
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 2 1 4 (.e22 1 2 0 4) (.e31 4 0 1 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    stepS_60,
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.un3 4
    2 5 0) (.split 5 2 6 (.sad 5 1 2 4 6) (.split 6 1 5 (.split 6 2 5 (.un3 5 2 6 1) (.e22 1 2 5
    6)) (.un1 1 5 6 0))))) (.un1 1 4 5 0)),
    .split 3 4 2 (.split 4 1 2 (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 3 1 (.split 4 3 2 (.un3 2 3 4 1) (.split 4 3 6 (.sad 4 1 3 2 6) (.split 4 6 1 (.split 6 2 1
    (.un3 1 2 6 0) (.split 6 2 4 (.e22 2 6 1 4) (.split 4 2 6 (.sad 4 2 3 1 6) (.un1 2 4 6 1))))
    (.e22 2 6 1 4)))) (.un1 3 1 4 2)))) (.un1 1 2 4 0)) (.un1 4 2 3 0),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.un3 5 1 4 2) (.split
    4 2 3 (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 1 2
    5))) (.un1 1 4 5 0)) (.un1 2 3 4 1)))),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split
    4 2 3 (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1 2 3 4) (.e31 4 1 2
    6))) (.un1 1 4 6 0)) (.un1 2 3 4 1)))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 0) (.e31 4 1 2 5)) (.un1
    1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.e31 4 1 2 6)) (.un1
    1 4 6 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 1 6 (.un3 6 1 5 2) (.split 5 2 4 (.un3 4
    2 5 0) (.split 5 2 6 (.sad 5 1 2 4 6) (.split 6 1 5 (.split 6 2 5 (.un3 5 2 6 1) (.e22 1 2 5
    6)) (.un1 1 5 6 0))))) (.un1 1 4 5 0)),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 0) (.split 2 1 4 (.e22 1
    2 4 6) (.e31 4 1 2 6))) (.un1 1 4 6 0))])

def stepS_62 : Cert := .sink 2 (seq [
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split
    4 0 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 1 0 3 (.e22 0 1 2 3)
    (.split 3 0 1 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 3 (.sad 4 0 2 1 3)
    (.split 3 0 4 (.split 3 2 4 (.split 2 3 4 (.un3 4 2 3 0) (.e22 0 3 2 4)) (.un1 2 3 4 1))
    (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.un1 0 1 3 2))))) (.un1 0 1 4 2)) (.e22 0 1 2 3))) (.e22 0
    4 1 2)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split
    4 0 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 1 0 3 (.e22 0 1 2 3)
    (.split 3 0 1 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 3 (.sad 4 0 2 1 3)
    (.split 3 0 4 (.split 3 2 4 (.split 2 3 4 (.un3 4 2 3 0) (.e22 0 3 2 4)) (.un1 2 3 4 1))
    (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.un1 0 1 3 2))))) (.un1 0 1 4 2)) (.e22 0 1 2 3))) (.e22 0
    4 1 2)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split
    4 0 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 1 0 3 (.e22 0 1 2 3)
    (.split 3 0 1 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 3 (.sad 4 0 2 1 3)
    (.split 3 0 4 (.split 3 2 4 (.split 2 3 4 (.un3 4 2 3 0) (.e22 0 3 2 4)) (.un1 2 3 4 1))
    (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.un1 0 1 3 2))))) (.un1 0 1 4 2)) (.e22 0 1 2 3))) (.e22 0
    4 1 2)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split
    4 0 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 1 0 3 (.e22 0 1 2 3)
    (.split 3 0 1 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 3 (.sad 4 0 2 1 3)
    (.split 3 0 4 (.split 3 2 4 (.split 2 3 4 (.un3 4 2 3 0) (.e22 0 3 2 4)) (.un1 2 3 4 1))
    (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.un1 0 1 3 2))))) (.un1 0 1 4 2)) (.e22 0 1 2 3))) (.e22 0
    4 1 2)),
    .split 2 1 3 (.un3 3 1 2 0) (.split 2 4 1 (.split 3 0 2 (.un3 2 0 3 1) (.split 3 1 2 (.split
    4 0 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 1 (.un3 1 2 4 0) (.split 1 0 3 (.e22 0 1 2 3)
    (.split 3 0 1 (.split 3 4 1 (.split 4 0 3 (.e22 0 4 1 3) (.split 4 2 3 (.sad 4 0 2 1 3)
    (.split 3 0 4 (.split 3 2 4 (.split 2 3 4 (.un3 4 2 3 0) (.e22 0 3 2 4)) (.un1 2 3 4 1))
    (.un1 0 3 4 2)))) (.e22 0 4 1 3)) (.un1 0 1 3 2))))) (.un1 0 1 4 2)) (.e22 0 1 2 3))) (.e22 0
    4 1 2))]) stepS_61

def stepS_63 : Cert := .top 2 (seq [
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 4 (.un3 4 2 3 0) (.split 3 4 2 (.split 4 0 2 (.un3 2
    0 4 1) (.split 4 0 3 (.e22 0 4 2 3) (.split 4 2 3 (.e31 3 0 2 4) (.un1 2 3 4 1)))) (.un1 4 2
    3 0))),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 5 2 (.split 3 0 5 (.un3 5 0 3 1) (.split 5 0 1 (.split 5 0 2 (.e22 0 5 1 2) (.split
    5 0 3 (.split 5 1 2 (.split 5 1 3 (.un3 3 1 5 0) (.sad 5 0 1 2 3)) (.un1 1 2 5 0)) (.un1 0 3
    5 2))) (.un1 0 1 5 2))) (.un1 5 0 2 1),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 1 0 4 (.e22 0 1 2 4) (.e31 4 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 0 2 6 (.e22 0 2 1 6) (.e31 6 0 1 2),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 6 (.e22 1 2 0 6) (.e31 6 0 1 2)),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 2 4 (.split 2 1 6 (.e22 1 2 4 6) (.split 4 1 6 (.e31 6 1 2 4) (.un1 1 4 6 0))) (.un1 2 4 6
    1)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4 2 6 0) (.split
    6 4 1 (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6 1)) (.e22 2 4 1 6)))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 2 4 (.split 2 1 6 (.e22 1 2 4 6) (.split 4 1 6 (.e31 6 1 2 4) (.un1 1 4 6 0))) (.un1 2 4 6
    1)))),
    .split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4
    2 6 0) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6
    1))) (.e22 3 4 1 2))))) (.un1 4 2 3 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split 3 2 6 (.e22 2
    3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0))),
    .split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split 3 2 6 (.e22 2
    3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 3 4 2 (.split 4 3 2 (.un3 2 3 4 1) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 4 (.un3 4
    2 6 0) (.split 2 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.un1 2 4 6
    1))) (.e22 3 4 1 2))))) (.un1 4 2 3 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 6 (.e22 2 4 1 6) (.split 6 1 4 (.un3 4 1 6 2) (.split
    6 1 7 (.un3 7 1 6 2) (.split 6 2 4 (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0)
    (.split 7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 4 6) (.e31 6 1 2 7)))) (.un1 1 6 7 0))
    (.un1 7 1 6 2)) (.un1 2 4 6 1))))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 2 3 1 (.split 6 2 1 (.un3 1 2 6 0) (.split 6 2 3 (.un3 3 2 6 0) (.split 6 3 1 (.split
    3 2 6 (.e22 2 3 1 6) (.un1 2 3 6 1)) (.un1 3 1 6 0)))) (.un1 3 1 2 0),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2)),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 2 1 (.un3 1 2 6 0) (.split 6 7 1 (.split 7 1 6 (.split
    7 2 1 (.un3 1 2 7 0) (.split 7 2 6 (.e22 2 7 1 6) (.e31 6 1 2 7))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))),
    .split 6 1 7 (.un3 7 1 6 2) (.split 6 7 1 (.split 7 1 6 (.split 7 2 1 (.un3 1 2 7 0) (.split
    7 2 6 (.e22 2 7 1 6) (.split 2 1 6 (.e22 1 2 6 7) (.e31 6 1 2 7)))) (.un1 1 6 7 0)) (.un1 7 1
    6 2))])

def stepS_64 : Cert := .sink 2 (seq [
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2))),
    .split 0 2 6 (.e22 0 2 1 6) (.split 2 1 3 (.un3 3 1 2 0) (.split 2 1 6 (.split 3 0 2 (.un3 2
    0 3 1) (.split 3 0 6 (.un3 6 0 3 1) (.split 3 1 2 (.split 4 0 2 (.un3 2 0 4 1) (.split 6 0 3
    (.split 6 1 3 (.un3 3 1 6 0) (.split 1 0 3 (.e22 0 1 2 3) (.split 3 0 1 (.split 3 1 6 (.split
    3 2 6 (.split 3 0 4 (.split 2 3 4 (.split 3 2 4 (.un3 4 2 3 0) (.sad 3 0 2 4 6)) (.e22 0 3 2
    4)) (.split 4 0 3 (.split 1 4 3 (.split 4 0 1 (.e22 0 4 1 3) (.split 1 0 4 (.e13 0 1 3 4)
    (.un1 0 1 4 2))) (.un3 3 0 4 1)) (.un1 0 3 4 2))) (.e22 1 2 3 6)) (.e22 0 1 3 6)) (.un1 0 1 3
    2)))) (.un1 0 3 6 2))) (.e22 0 1 2 3)))) (.e31 6 0 1 2)))]) stepS_63

def stepS_65 : Cert := .top 1 (seq [
    stepS_32,
    stepS_34,
    stepS_52,
    stepS_56,
    stepS_58,
    stepS_62,
    stepS_64])

def stepS_66 : Cert := .top 0 (seq [
    stepS_11,
    stepS_18,
    stepS_65])

def stepS : Cert := stepS_66

def shared_1 : Cert := .top 3 (seq [
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e13 1 0 2 3,
    .un1 4 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def shared_2 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_1

def shared_3 : Cert := .top 3 (seq [
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3])

def shared_4 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) shared_3

def shared_5 : Cert := .top 2 (seq [
    shared_2,
    .split 3 0 1 (.e22 0 3 1 2) (.e22 0 2 1 3),
    shared_4,
    .un1 3 0 1 2,
    .split 3 0 1 (.e22 0 3 1 2) (.e22 0 2 1 3),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 3 0 1 2,
    .un1 4 0 1 2])

def shared_6 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .e13 2 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 1 0 2 3,
    .un1 1 0 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def shared_7 : Cert := .sink 3 (seq [
    .split 3 1 2 (.un1 1 0 2 3) (.e22 0 1 2 3),
    .split 3 2 1 (.e22 2 3 0 1) (.e13 2 0 1 3),
    .split 3 1 2 (.split 3 4 2 (.un1 4 0 2 3) (.split 3 1 0 (.un1 1 0 2 3) (.sad 3 1 4 0 2)))
    (.e22 0 1 2 3)]) shared_6

def shared_8 : Cert := .top 2 (seq [
    .e13 3 0 1 2,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    shared_7,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.e22 0 1 3 4) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .e22 0 1 2 4,
    .e13 3 0 1 2,
    .un1 4 0 1 2,
    .e22 0 1 2 4,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def shared_9 : Cert := .top 2 (seq [
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .e22 0 1 2 3,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .split 4 1 2 (.e22 1 4 0 2) (.e22 0 1 2 4),
    .split 3 0 4 (.un3 4 0 3 1) (.split 4 1 3 (.un3 3 1 4 2) (.split 3 1 4 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 0 4 (.e22 0 1 4 5) (.split 5 1 4 (.e22 0 1 4 5) (.un1 1
    4 5 0))),
    .e22 0 1 2 5,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .e22 0 1 2 3,
    .e22 0 1 2 5,
    .e22 0 1 2 3,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2])

def shared_10 : Cert := .top 3 (seq [
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .un1 0 1 3 2,
    .e22 0 2 3 5,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3,
    .un1 5 0 2 3])

def shared_11 : Cert := .sink 3 (seq [
    .un3 0 1 3 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) shared_10

def shared_12 : Cert := .top 4 (seq [
    .un1 0 2 3 4,
    .e13 3 0 1 4,
    .un1 0 2 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 3 2 4,
    .un1 3 2 4 0,
    .un1 3 2 4 0,
    .un1 5 2 3 4,
    .un1 3 2 4 0,
    .un1 1 2 3 4,
    .un1 1 2 3 4,
    .e22 1 3 2 4,
    .un1 3 2 4 0,
    .un1 3 2 4 0,
    .un1 5 1 2 4,
    .un1 5 1 2 4])

def shared_13 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_12

def shared_14 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e13 1 0 2 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    shared_13,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .split 4 1 2 (.e22 1 4 2 3) (.split 4 1 3 (.e13 1 2 3 4) (.un1 1 3 4 0)),
    .un1 4 1 2 3,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3])

def shared_15 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_14

def shared_16 : Cert := .top 4 (seq [
    .e22 0 1 2 4,
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .e13 1 0 2 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 2 3 4,
    .un1 2 1 3 4,
    .un1 1 3 4 0,
    .un1 1 3 4 0,
    .un1 5 1 3 4,
    .e22 1 2 3 4,
    .un1 5 1 2 4,
    .un1 1 3 4 0,
    .un1 1 3 4 0,
    .un1 2 1 3 4,
    .un1 1 3 4 0,
    .un1 5 1 2 4])

def shared_17 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_16

def shared_18 : Cert := .top 3 (seq [
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e13 4 1 2 3,
    .split 4 2 5 (.un3 5 2 4 3) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 0))),
    shared_17,
    .split 4 2 5 (.un3 5 2 4 3) (.split 5 1 4 (.e22 1 2 4 5) (.split 5 2 4 (.e22 1 2 4 5) (.un1 2
    4 5 0))),
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_19 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_18

def shared_20 : Cert := .top 3 (seq [
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .e22 1 3 2 5,
    .split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e22 1 2 3 4)) (.un1 1 3 4 0),
    .split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e22 1 2 3 4)) (.un1 1 3 4 0),
    .split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e22 1 2 3 4)) (.un1 1 3 4 0),
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .e22 1 2 3 6,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .e22 1 2 3 5,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3])

def shared_21 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_20

def shared_22 : Cert := .top 3 (seq [
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 3 5 (.e22 1 3 4 5) (.un3 5 1 3 4)),
    .e22 1 2 3 4,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .split 5 1 3 (.split 5 2 3 (.e22 2 5 1 3) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 5 1 3 (.split 5 2 3 (.e22 2 5 1 3) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 5 1 3 (.split 5 2 3 (.e22 2 5 1 3) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .e22 1 2 3 6,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .e22 1 2 3 4,
    .e22 1 2 3 6,
    .e22 1 2 3 4,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .un1 4 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3])

def shared_23 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_22

def shared_24 : Cert := .top 3 (seq [
    .e22 0 1 2 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .split 3 2 4 (.e22 2 3 1 4) (.e31 4 1 2 3),
    .e22 1 4 2 3,
    .e13 4 1 2 3,
    .un1 5 1 3 2,
    .un1 5 1 3 2,
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 5 (.un3 5 1 4 3) (.split 5 1 2 (.e22 1 5 2 3) (.split 5 1 4 (.split 5 3 2 (.split
    5 3 4 (.un3 4 3 5 1) (.sad 5 1 3 2 4)) (.un1 3 2 5 0)) (.un1 1 4 5 0))),
    .split 3 5 1 (.split 5 2 1 (.split 5 2 3 (.un3 3 2 5 0) (.split 5 2 7 (.e22 2 5 3 7) (.split
    5 3 1 (.un3 1 3 5 0) (.split 5 3 7 (.sad 5 2 3 1 7) (.un3 7 2 3 5))))) (.e22 2 3 1 5)) (.un1
    5 1 3 2),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 4 1 3 (.un3 3 1 4 2) (.un1 1 3 4 0),
    .split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1 1 3 5 0),
    .split 2 1 6 (.un3 6 1 2 3) (.split 2 6 1 (.split 6 1 3 (.split 6 3 1 (.un3 1 3 6 0) (.split
    6 3 2 (.e22 3 6 1 2) (.split 3 1 2 (.e22 1 3 2 6) (.e22 1 6 2 3)))) (.un1 1 3 6 0)) (.un1 6 1
    2 3))])

def shared_25 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) shared_24

def shared_26 : Cert := .top 2 (seq [
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 1 0 (.split 3 4 0 (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 3 (.e22 1 4 0 3) (.split
    4 3 0 (.split 3 1 4 (.e22 1 3 0 4) (.un1 1 3 4 0)) (.un3 0 1 3 4)))) (.un1 4 0 3 1)) (.e22 1
    2 0 3),
    .split 3 4 0 (.split 3 4 2 (.un1 4 0 2 3) (.split 4 1 0 (.un3 0 1 4 2) (.split 4 1 2 (.e22 1
    4 2 3) (.split 4 1 3 (.e22 1 4 0 3) (.split 4 3 2 (.split 3 1 4 (.e22 1 3 2 4) (.un1 1 3 4
    0)) (.un1 3 2 4 0)))))) (.un1 4 0 3 1),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 4 0 (.split 3 5 1 (.split 4 1 0 (.un3 0 1 4 2) (.split
    4 1 3 (.e22 1 4 0 3) (.split 5 1 3 (.split 5 3 1 (.un3 1 3 5 0) (.split 1 5 0 (.split 3 1 0
    (.split 3 1 4 (.e22 1 3 0 4) (.un1 1 3 4 0)) (.e22 1 5 0 3)) (.e22 3 5 0 1))) (.un1 1 3 5
    0)))) (.un1 5 1 3 2)) (.un1 4 0 3 1)),
    .split 3 0 1 (.e22 0 3 1 2) (.un1 0 1 3 2),
    shared_11,
    .split 3 0 1 (.split 3 0 2 (.e22 0 3 1 2) (.split 3 0 5 (.e22 0 3 2 5) (.split 3 2 5 (.e22 0
    2 3 5) (.un3 5 0 2 3)))) (.un1 0 1 3 2),
    .split 3 0 1 (.e22 0 3 1 2) (.un1 0 1 3 2),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    .split 3 0 4 (.un3 4 0 3 1) (.split 3 2 4 (.e22 0 2 3 4) (.un3 4 0 2 3)),
    shared_15,
    .split 4 1 3 (.un3 3 1 4 2) (.split 5 3 2 (.split 3 1 4 (.split 3 4 5 (.split 4 3 5 (.un3 5 3
    4 2) (.split 5 3 4 (.split 5 4 2 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 5 2 (.un3 2 4 5 0)
    (.split 4 5 3 (.split 5 4 3 (.un3 3 4 5 0) (.split 3 5 2 (.split 4 1 2 (.sad 4 1 5 2 3)
    (.split 4 3 2 (.split 3 1 2 (.e22 1 3 2 4) (.sad 3 1 5 2 4)) (.un3 2 3 5 4))) (.e22 4 5 2
    3))) (.un1 5 3 4 2)))) (.e22 3 4 2 5)) (.un1 3 4 5 0))) (.split 5 4 3 (.split 4 1 5 (.e22 1 4
    3 5) (.split 4 5 3 (.un3 3 4 5 0) (.split 5 1 4 (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 1)
    (.un1 5 3 4 2)) (.e22 1 3 4 5)) (.un1 1 4 5 0)))) (.un1 4 3 5 1))) (.un1 1 3 4 0)) (.un1 3 2
    5 0)),
    shared_19,
    shared_21,
    shared_23,
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1
    1 3 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1
    1 3 5 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 3 2 4 (.split 3 4 1
    (.un3 1 3 4 0) (.split 4 2 1 (.e22 2 4 1 3) (.e22 2 3 1 4))) (.un3 4 2 5 3)) (.e22 3 5 1 4)))
    (.split 3 1 4 (.e22 1 3 4 5) (.split 4 1 3 (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 5
    (.split 3 2 4 (.e22 2 3 4 5) (.e22 1 2 3 4)) (.un1 3 4 5 0))) (.un1 1 3 4 0)))) (.e31 4 1 2
    5)) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    shared_25,
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 3 (.un3 3 1 4 2) (.split 4 1 5 (.un3 5
    1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 3 1 (.split 4 6 1 (.split 5 1 4 (.split 6 1 4
    (.split 6 4 1 (.un3 1 4 6 0) (.split 3 1 4 (.split 3 1 6 (.e22 1 3 4 6) (.split 3 4 1 (.un3 1
    3 4 0) (.split 3 6 1 (.split 5 3 4 (.split 6 4 3 (.e22 4 6 1 3) (.split 3 4 6 (.split 3 5 4
    (.un3 4 3 5 1) (.split 3 5 6 (.sad 3 1 5 4 6) (.sad 3 4 5 1 6))) (.un1 4 3 6 1))) (.e22 1 3 4
    5)) (.e22 4 6 1 3)))) (.un1 1 3 4 0))) (.un1 1 4 6 0)) (.un1 1 4 5 0)) (.un1 6 1 4 2)) (.un1
    3 1 4 2))))) (.un1 5 1 3 2)),
    .split 3 5 1 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2
    5 0) (.split 5 2 4 (.split 5 3 1 (.un3 1 3 5 0) (.split 5 3 2 (.split 5 4 1 (.un3 1 4 5 0)
    (.split 5 4 2 (.e13 4 1 2 5) (.split 5 1 2 (.e22 1 4 2 5) (.split 5 2 1 (.split 5 3 4 (.split
    5 4 3 (.sad 5 2 4 1 3) (.split 3 4 5 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 3 1 (.split 4 3 5
    (.un3 5 3 4 2) (.e13 3 1 4 5)) (.e22 3 5 1 4))) (.un1 4 3 5 1))) (.sad 5 1 3 2 4)) (.e22 2 5
    1 4))))) (.un1 3 2 5 0))) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1 4 2))) (.un1 5 1 3 2),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 3 (.un3 3 2 5 0) (.split
    5 3 2 (.split 5 4 1 (.un3 1 4 5 0) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 2) (.split 5 4 2
    (.split 2 4 1 (.e13 4 1 2 5) (.e22 4 5 1 2)) (.e22 3 4 2 5))) (.split 5 4 3 (.split 5 2 1
    (.sad 5 2 4 1 3) (.split 5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5))))
    (.un1 4 3 5 1)))) (.un1 3 2 5 0))) (.un1 1 4 5 0)) (.un1 5 1 4 2))])

def shared_27 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e13 1 0 2 3,
    .e22 0 3 1 4,
    .e22 0 3 1 4,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e31 3 1 2 4)) (.e22 1 2 3 4),
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .e22 1 2 3 5,
    .split 4 2 1 (.split 4 2 3 (.un3 3 2 4 0) (.e13 2 1 3 4)) (.un1 2 1 4 0),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e31 3 1 2 4)) (.un1 1 3 4 0),
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_28 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_27

def shared_29 : Cert := .top 4 (seq [
    .e22 0 1 2 4,
    .un1 2 1 4 0,
    .un1 2 1 4 0,
    .e13 1 0 2 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 2 1 4 0,
    .un1 2 1 4 0,
    .un1 2 1 4 0,
    .un1 2 1 4 0,
    .un1 2 1 4 0,
    .un1 3 1 2 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4,
    .un1 3 1 2 4,
    .un1 5 1 2 4])

def shared_30 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_29

def shared_31 : Cert := .top 3 (seq [
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .un1 2 0 3 1,
    .e22 0 3 1 4,
    .e22 0 3 1 4,
    .e22 0 3 1 4,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    shared_30,
    .e22 1 4 2 3,
    .split 4 2 1 (.split 4 2 3 (.e22 2 4 1 3) (.e13 2 1 3 4)) (.un1 2 1 4 0),
    .split 4 2 1 (.split 4 2 3 (.e22 2 4 1 3) (.split 4 2 5 (.un3 5 2 4 3) (.split 5 2 3 (.split
    5 2 4 (.un1 2 3 4 5) (.un1 2 4 5 0)) (.un1 2 3 5 1)))) (.un1 2 1 4 0),
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.e22 1 4 2 3) (.un1 1 3 4 0)),
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_32 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_31

def shared_33 : Cert := .top 2 (seq [
    .e13 3 0 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 3 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 3 1 2,
    .e13 3 0 1 2,
    .split 2 1 3 (.e22 1 2 0 3) (.e31 3 0 1 2),
    .e22 0 3 1 2,
    .e13 3 0 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    shared_28,
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5
    1 2 4))),
    shared_32,
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.split 4 1 5 (.e22 1
    4 2 5) (.split 4 2 3 (.un3 3 2 4 0) (.split 4 2 5 (.sad 4 1 2 3 5) (.un3 5 1 2 4)))) (.un1 1
    3 4 0))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.e22 1 2 4 5)) (.un1
    1 4 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e22 1 2 3 5)) (.un1
    1 3 5 0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6
    1 2 4))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 2 3 (.un3 3 2 4 0) (.e31 3 1 2 4)) (.un1
    1 3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.e31 3 1 2 5)) (.un1
    1 3 5 0)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 1 3 (.split 4 1 5 (.un3 5 1 4 2) (.split 4 2 3 (.un3 3
    2 4 0) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 5 2 4 (.un3 4 2 5 1) (.un1 2 4 5 0))))) (.un1 1
    3 4 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 1 3 (.split 5 2 3 (.un3 3 2 5 0) (.split 2 1 3 (.e22 1
    2 3 5) (.e31 3 1 2 5))) (.un1 1 3 5 0))])

def shared_34 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 3 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 3 1 2,
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .split 3 0 5 (.un3 5 0 3 1) (.split 3 2 5 (.e22 0 2 3 5) (.un3 5 0 2 3)),
    .e22 0 3 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 3 1 2,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 3 2 (.split 5 1 3 (.un3 3 1 5 2) (.split 3 1 5 (.split
    4 1 5 (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 1) (.sad 4 1 3 2 5)) (.e22 1 4 3 5)) (.split 4
    2 5 (.e22 1 2 4 5) (.un3 5 1 2 4))) (.un1 1 3 5 0))) (.un1 3 2 4 0)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 2 3 (.e22 1 2 3 4) (.split
    3 1 4 (.e22 1 2 3 4) (.un1 1 3 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6
    1 2 4))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.e22 1
    4 2 3) (.split 4 2 1 (.split 4 2 3 (.split 4 3 1 (.split 4 3 2 (.un1 3 1 2 4) (.split 5 1 4
    (.un3 4 1 5 2) (.split 3 1 2 (.e22 1 3 2 4) (.split 3 1 4 (.split 3 2 1 (.split 3 4 1 (.un3 1
    3 4 0) (.split 4 1 5 (.split 4 2 5 (.split 3 4 5 (.split 3 2 5 (.split 4 3 5 (.un3 5 3 4 1)
    (.e22 2 3 4 5)) (.sad 3 2 4 1 5)) (.split 3 1 5 (.sad 3 1 4 2 5) (.split 3 2 5 (.sad 3 1 2 4
    5) (.un3 5 1 2 3)))) (.sad 4 1 2 3 5)) (.un1 1 4 5 0))) (.e22 2 4 1 3)) (.un1 1 3 4 0)))))
    (.e22 2 3 1 4)) (.un3 3 1 2 4)) (.un1 2 1 4 0)))) (.un1 4 2 3 1)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split 4 2 3 (.un3 3 2 4 0) (.split 4 3 2 (.split
    5 2 3 (.un3 3 2 5 0) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 2 5 (.split 3 4 1 (.split 4 1 3
    (.split 4 3 1 (.un3 1 3 4 0) (.split 4 3 5 (.split 3 4 5 (.un3 5 3 4 1) (.split 4 2 5 (.e22 2
    4 3 5) (.sad 4 2 3 1 5))) (.split 4 1 5 (.sad 4 1 3 2 5) (.split 4 2 5 (.sad 4 1 2 3 5) (.un3
    5 1 2 4))))) (.un1 1 3 4 0)) (.e22 2 4 1 3)) (.un1 2 3 5 1)))) (.un1 3 2 4 0))) (.un1 2 1 4
    0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 2 6 (.split 4 3 2 (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.sad 4 1 2 3 6) (.un1 1 3 4
    0))) (.un1 3 2 4 0)) (.un3 6 1 2 4)))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.e22 1
    4 2 3) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)))) (.un1 4 2 3 1)),
    .split 5 2 3 (.un3 3 2 5 0) (.split 3 1 5 (.e22 1 2 3 5) (.split 3 2 5 (.e22 1 2 3 5) (.un1 2
    3 5 1))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.e22 1 4 2 6) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6
    1 2 4))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.e22 1
    4 2 3) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)))) (.un1 4 2 3 1)),
    .split 6 2 3 (.un3 3 2 6 0) (.split 3 1 6 (.e22 1 2 3 6) (.split 3 2 6 (.e22 1 2 3 6) (.un1 2
    3 6 1))),
    .split 4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 4 (.un3 4 2 6 1) (.e22 1 2 4 6)) (.un1
    1 4 6 0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 7 (.e22 1 4 2 7) (.split 4 2 7 (.e22 1 2 4 7) (.un3 7
    1 2 4))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split 4 2 3 (.un3 3 2 4 0) (.split 4 3 2 (.split
    5 1 3 (.un3 3 1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 3 2 5 (.split 3 4 1
    (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5) (.split 4 2 5 (.sad 4 1 2 3 5) (.split 4 3 1 (.un3
    1 3 4 0) (.split 4 3 5 (.sad 4 2 3 1 5) (.un3 5 2 3 4))))) (.un1 1 3 4 0)) (.e22 2 4 1 3))
    (.e31 5 1 2 3)) (.un1 1 3 5 0)))) (.un1 3 2 4 0))) (.un1 2 1 4 0)),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 3 2 (.split 5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4
    1 5 2) (.split 3 1 4 (.e22 1 3 2 4) (.split 3 1 5 (.split 4 1 3 (.split 4 1 5 (.e22 1 4 3 5)
    (.un1 1 4 5 0)) (.un1 1 3 4 0)) (.un1 1 3 5 0))))) (.un1 3 2 4 0)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2 3 5 1)
    (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5) (.sad
    3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)) (.un1 3 2 5 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 3 2 (.split 6 1 4 (.split 6 2 4
    (.un3 4 2 6 1) (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 5 (.split 3 5 2 (.un3 2
    3 5 1) (.split 5 1 2 (.e22 1 5 2 3) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 5 (.e22 1 3 2 5)
    (.sad 3 1 2 4 5))))) (.un1 2 3 5 1)) (.un1 1 3 4 0)))) (.un1 1 4 6 0)) (.un1 3 2 5 0)))))),
    .split 3 4 2 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split 4 3 1 (.split
    5 1 3 (.un3 3 1 5 2) (.split 5 1 4 (.un3 4 1 5 2) (.split 5 1 6 (.un3 6 1 5 2) (.split 5 4 1
    (.split 5 6 1 (.split 6 1 5 (.split 6 5 1 (.un3 1 5 6 0) (.split 3 1 4 (.split 3 1 5 (.split
    4 1 5 (.split 4 1 6 (.e22 1 4 5 6) (.split 4 5 1 (.un3 1 4 5 0) (.split 4 6 1 (.split 6 5 4
    (.e22 5 6 1 4) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 1)
    (.split 4 3 6 (.sad 4 1 3 5 6) (.split 4 5 6 (.sad 4 3 5 1 6) (.un1 5 4 6 1)))) (.sad 3 1 4 2
    5)))) (.e22 5 6 1 4)))) (.un1 1 4 5 0)) (.un1 1 3 5 0)) (.un1 1 3 4 0))) (.un1 1 5 6 0))
    (.un1 6 1 5 2)) (.un1 4 1 5 2))))) (.un1 3 1 4 2)))) (.un1 4 2 3 1),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 2 (.un3 2 1 4 0) (.split 4 1 3 (.un3 3 1 4 2) (.split
    4 1 6 (.un3 6 1 4 2) (.split 6 1 4 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 1 4 (.split 3 2 6 (.split 6 1 2 (.un1 1
    2 4 6) (.split 3 1 2 (.un1 1 2 4 3) (.split 3 1 6 (.e22 1 3 2 6) (.sad 3 1 2 4 6)))) (.un1 2
    3 6 1)) (.un1 1 3 4 0))) (.un1 3 2 6 0)))) (.un1 1 4 6 0))))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 3 (.un3 3 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 3 (.un3 3 2 6 0) (.split 6 2 5 (.split 6 3 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 6 5 2
    (.e13 5 1 2 6) (.split 3 2 5 (.split 3 6 5 (.split 6 1 2 (.e22 1 5 2 6) (.split 6 3 5 (.un3 5
    3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6 3 5)) (.un1 2 3 5 1)))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))
    (.un1 1 5 6 0)) (.un1 6 1 5 2))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 3 (.un3 3 2 4 0) (.split
    4 3 2 (.split 6 2 4 (.un3 4 2 6 1) (.split 3 1 4 (.e22 1 3 2 4) (.split 4 1 3 (.split 4 2 6
    (.sad 4 1 2 3 6) (.un1 2 4 6 0)) (.un1 1 3 4 0)))) (.un1 3 2 4 0)))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 5 1 6 (.un3 6 1 5 2) (.split
    5 2 3 (.un3 3 2 5 0) (.split 6 1 4 (.split 6 1 5 (.split 6 2 3 (.un3 3 2 6 0) (.split 6 2 4
    (.un3 4 2 6 1) (.split 6 2 5 (.split 6 3 2 (.split 2 1 4 (.e22 1 2 4 6) (.split 3 2 5 (.split
    3 6 5 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 3 5 (.un3 5 3 6 1) (.sad 6 1 3 2 5))) (.e22 2 6
    3 5)) (.un1 2 3 5 1))) (.un1 3 2 6 0)) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 1 4 6 0))))),
    .split 4 1 2 (.un3 2 1 4 0) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 2 1 (.split 4 6 1 (.split
    5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 4 (.split 6 1 5 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 2 (.split 6 5 1 (.un3 1 5 6 0) (.split 2 1 4 (.e22 1
    2 4 6) (.split 2 4 1 (.split 6 1 2 (.un1 1 2 4 6) (.split 6 2 1 (.split 6 4 5 (.split 6 5 4
    (.sad 6 2 5 1 4) (.split 4 5 6 (.split 4 6 5 (.un3 5 4 6 1) (.split 5 4 1 (.split 5 4 6 (.un3
    6 4 5 2) (.e13 4 1 5 6)) (.e22 4 6 1 5))) (.un1 5 4 6 1))) (.sad 6 1 4 2 5)) (.un3 1 2 4 6)))
    (.e22 4 6 1 2)))) (.un1 4 2 6 1)))) (.un1 1 5 6 0)) (.un1 1 4 6 0)) (.un1 6 1 5 2))) (.un1 6
    1 4 2)) (.un1 2 1 4 0)))])

def shared_35 : Cert := .top 1 (seq [
    shared_5,
    .split 3 0 2 (.un3 2 0 3 1) (.split 3 2 0 (.split 4 1 2 (.un3 2 1 4 0) (.split 4 2 1 (.split
    2 4 3 (.split 4 2 3 (.un3 3 2 4 0) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 4 3 0
    (.un3 0 3 4 1) (.split 2 4 1 (.e22 2 4 1 3) (.split 2 3 1 (.split 2 3 0 (.un1 3 0 1 2)
    (.split 2 4 0 (.sad 2 3 4 0 1) (.e22 3 4 0 2))) (.split 2 0 1 (.e22 0 3 1 2) (.split 2 0 4
    (.e22 0 2 1 4) (.split 4 0 1 (.e22 0 4 1 2) (.split 4 0 3 (.sad 4 0 2 1 3) (.split 4 3 1
    (.e22 3 4 1 2) (.split 2 3 4 (.e22 2 3 1 4) (.split 3 0 4 (.un3 4 0 3 2) (.un1 0 3 4
    1)))))))))))) (.e22 2 4 0 3))) (.split 3 4 2 (.split 4 1 3 (.e22 1 4 2 3) (.split 3 1 4
    (.split 4 0 3 (.split 2 0 3 (.split 2 0 4 (.split 2 0 1 (.split 2 3 1 (.split 3 0 1 (.split 3
    0 4 (.split 3 4 1 (.split 4 3 1 (.un3 1 3 4 0) (.split 2 3 4 (.un1 3 1 4 2) (.e22 0 3 2 4)))
    (.sad 3 0 4 1 2)) (.e22 0 2 3 4)) (.e22 0 2 1 3)) (.e22 0 3 1 2)) (.e22 0 2 1 4)) (.split 2 1
    4 (.split 3 2 4 (.split 2 1 3 (.e22 1 2 3 4) (.sad 2 0 1 3 4)) (.e22 1 2 3 4)) (.un3 4 0 1
    2))) (.e22 0 4 2 3)) (.un3 3 0 1 4)) (.un1 1 3 4 0))) (.un1 4 2 3 1))) (.un1 2 1 4 0))) (.un1
    2 0 3 1)),
    shared_8,
    shared_9,
    shared_26,
    shared_33,
    shared_34])

def shared_36 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e22 0 1 2 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3,
    .e22 0 1 2 3,
    .un1 4 0 1 3])

def shared_37 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_36

def shared_38 : Cert := .top 2 (seq [
    shared_37,
    .e22 0 1 2 4,
    .e13 3 0 1 2,
    .e22 0 1 2 4,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .e13 3 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def shared_39 : Cert := .top 2 (seq [
    .split 3 0 2 (.e22 0 3 1 2) (.e22 0 1 2 3),
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 0 3 (.e22 0 2 3 4) (.split 4 2 3 (.e22 0 2 3 4) (.un1 2
    3 4 0))),
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .split 3 0 5 (.un3 5 0 3 2) (.split 3 1 5 (.e22 0 1 3 5) (.un3 5 0 1 3)),
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .split 3 0 4 (.un3 4 0 3 2) (.split 3 1 4 (.e22 0 1 3 4) (.un3 4 0 1 3)),
    .split 3 0 5 (.un3 5 0 3 2) (.split 3 1 5 (.e22 0 1 3 5) (.un3 5 0 1 3)),
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2])

def shared_40 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e13 0 1 2 3,
    .e13 0 1 2 3,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 2 0 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def shared_41 : Cert := .sink 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2]) shared_40

def shared_42 : Cert := .top 3 (seq [
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .e22 0 2 1 3,
    .un1 4 0 1 3,
    .un1 4 0 1 3,
    .e13 1 0 2 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .un1 2 0 1 3,
    .un1 4 0 1 3])

def shared_43 : Cert := .sink 3 (seq [
    .split 3 1 2 (.e22 1 3 0 2) (.e13 1 0 2 3),
    .split 3 2 1 (.un1 2 0 1 3) (.e22 0 2 1 3),
    .split 3 2 1 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 2 0 (.un1 2 0 1 3) (.sad 3 2 4 0 1)))
    (.e22 0 2 1 3)]) shared_42

def shared_44 : Cert := .top 2 (seq [
    shared_41,
    .e22 0 3 1 2,
    shared_43,
    .split 3 2 1 (.split 3 4 1 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split
    4 3 1 (.split 3 2 4 (.e22 2 3 1 4) (.un1 2 3 4 0)) (.un3 1 2 3 4)))) (.un1 4 1 3 2)) (.e22 0
    2 1 3),
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .split 3 0 2 (.e22 0 3 1 2) (.split 3 4 0 (.split 3 4 1 (.un1 4 0 1 3) (.split 3 4 2 (.e22 3
    4 1 2) (.split 4 0 2 (.e22 0 4 2 3) (.un1 0 2 4 1)))) (.un1 4 0 3 2)),
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2])

def shared_45 : Cert := .top 4 (seq [
    .un1 3 1 4 0,
    .e22 0 1 3 4,
    .un1 3 1 4 0,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 3 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 3 1 4 0,
    .un1 3 1 4 0,
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 3 1 4 0,
    .un1 3 1 4 0,
    .un1 3 1 4 0,
    .un1 5 1 3 4,
    .un1 2 1 3 4,
    .un1 2 1 3 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4])

def shared_46 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_45

def shared_47 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .e22 0 2 1 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 2 1 (.e22 2 4 1 3) (.split 4 2 3 (.e13 2 1 3 4) (.un1 2 3 4 0)),
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    shared_46,
    .un1 4 1 2 3,
    .split 4 1 2 (.e22 1 4 2 3) (.e22 1 3 2 4),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 4 1 2 3,
    .un1 5 1 2 3])

def shared_48 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_47

def shared_49 : Cert := .top 3 (seq [
    .e13 2 0 1 3,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 1 0 3 2,
    .un1 1 0 3 2,
    .un1 1 0 3 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .e13 4 1 2 3,
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.e13 1 2 3 4)) (.un1 1 2 4 0),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e31 3 1 2 4) (.e22 1 2 3 4)),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e31 3 1 2 4) (.un1 2 3 4 0)),
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .e22 1 2 3 5,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_50 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_49

def shared_51 : Cert := .top 2 (seq [
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .e22 0 2 1 4,
    .e22 0 2 1 4,
    .e22 0 2 1 4,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    .un1 3 0 2 1,
    shared_48,
    .split 4 1 3 (.un3 3 1 4 0) (.split 5 2 3 (.un3 3 2 5 1) (.split 5 3 2 (.split 3 2 5 (.split
    3 5 2 (.un3 2 3 5 0) (.split 4 3 5 (.split 3 4 5 (.un3 5 3 4 2) (.split 5 4 3 (.split 4 1 5
    (.e22 1 4 3 5) (.split 4 5 3 (.un3 3 4 5 0) (.split 5 1 4 (.split 3 5 4 (.split 5 3 4 (.un3 4
    3 5 1) (.split 3 1 4 (.e22 1 3 4 5) (.split 5 1 2 (.split 5 1 3 (.un1 1 3 4 5) (.split 3 1 2
    (.sad 3 1 5 2 4) (.e22 1 5 2 3))) (.sad 5 1 3 2 4)))) (.un1 5 3 4 2)) (.un1 1 4 5 0)))) (.un1
    4 3 5 1))) (.split 5 3 4 (.split 3 5 4 (.un3 4 3 5 1) (.split 4 5 3 (.split 5 2 4 (.e22 2 5 3
    4) (.e22 2 3 4 5)) (.un1 5 3 4 2))) (.un1 3 4 5 0)))) (.un1 2 3 5 0)) (.un1 3 2 5 1))),
    shared_50,
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split 5 2 3 (.un3 3 2 5 1) (.split 3 2 5 (.split
    4 2 5 (.split 3 4 5 (.split 4 3 5 (.un3 5 3 4 2) (.sad 4 2 3 1 5)) (.e22 2 4 3 5)) (.split 4
    1 5 (.e22 1 2 4 5) (.un3 5 1 2 4))) (.un1 2 3 5 0))) (.un1 3 1 4 0)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.e22 1 2 4 5))) (.un1 1 4 5 0)) (.un1 5 1 4 2)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 5 2 3 (.un3 3 2 5 1) (.split 3 2 5 (.e22 1 2 3 5) (.un1 2
    3 5 0))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.e22 1 2 4 5))) (.un1 1 4 5 0)) (.un1 5 1 4 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 5 (.e22 1 4 2 5) (.split 4 2 1 (.un3 1
    2 4 0) (.split 4 3 1 (.split 4 5 1 (.split 5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3
    (.un3 3 2 5 1) (.split 5 4 2 (.split 3 2 5 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 3 (.sad 4
    1 5 2 3) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 2 4 (.e22 2 3 1 4) (.split 4 2 3 (.sad 4 2 5
    1 3) (.un1 2 3 4 0)))))) (.un1 2 3 5 0)) (.e22 1 4 2 5)))) (.un1 1 2 5 0)) (.e22 2 5 1 4))
    (.un1 3 1 4 0))))) (.un1 1 2 4 0),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 1 (.un3 1 2 5 0) (.split 5 2 4 (.e22 2 5 1 4) (.e31 4 1 2 5))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split 5 2 1 (.un3 1 2 5 0) (.split
    5 2 4 (.e22 2 5 1 4) (.split 2 1 4 (.e22 1 2 4 5) (.e31 4 1 2 5)))) (.un1 1 4 5 0)) (.un1 5 1
    4 2))])

def shared_52 : Cert := .top 4 (seq [
    .e13 2 0 1 4,
    .un1 0 2 3 4,
    .un1 0 2 3 4,
    .e22 0 2 1 4,
    .e22 0 4 1 2,
    .e22 0 4 1 2,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 2 3 4 0,
    .un1 5 2 3 4,
    .e22 1 2 3 4,
    .un1 2 3 4 0,
    .un1 1 2 3 4,
    .un1 2 3 4 0,
    .un1 1 2 3 4,
    .un1 2 3 4 0,
    .e22 1 2 3 4,
    .un1 5 1 2 4,
    .un1 2 3 4 0,
    .un1 5 1 2 4])

def shared_53 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_52

def shared_54 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 3 2,
    .un1 4 0 3 2,
    .un1 4 0 3 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    shared_53,
    .e22 1 2 3 5,
    .e13 4 1 2 3,
    .e22 1 2 3 5,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .e13 4 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_55 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_54

def shared_56 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 5 0 3 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 3 (.e22 1 4 2 3) (.e22 1 2 3 4),
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .split 4 3 5 (.un3 5 3 4 2) (.split 5 1 4 (.e22 1 3 4 5) (.split 5 3 4 (.e22 1 3 4 5) (.un1 3
    4 5 0))),
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .split 4 1 5 (.un3 5 1 4 3) (.split 4 2 5 (.e22 1 2 4 5) (.un3 5 1 2 4)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .split 4 1 6 (.un3 6 1 4 3) (.split 4 2 6 (.e22 1 2 4 6) (.un3 6 1 2 4)),
    .un1 6 1 2 3,
    .e22 1 2 3 5,
    .un1 6 1 2 3,
    .split 4 1 3 (.e22 1 4 2 3) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2 3 4 0)),
    .split 4 1 3 (.e22 1 4 2 3) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2 3 4 0)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3])

def shared_57 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_56

def shared_58 : Cert := .top 4 (seq [
    .un1 1 2 4 0,
    .e22 0 1 3 4,
    .e22 0 4 1 3,
    .e22 0 2 1 4,
    .un1 1 2 4 0,
    .un1 1 2 4 0,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 1 2 4 0,
    .un1 1 2 4 0,
    .e22 1 3 2 4,
    .un1 3 1 2 4,
    .e22 1 3 2 4,
    .un1 5 1 2 4,
    .un1 5 1 2 4,
    .un1 1 2 4 0,
    .un1 1 2 4 0,
    .un1 1 2 4 0,
    .un1 3 1 2 4,
    .un1 5 1 2 4])

def shared_59 : Cert := .sink 4 (seq [
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4,
    .un1 0 1 2 4]) shared_58

def shared_60 : Cert := .top 3 (seq [
    .e22 0 3 2 4,
    .e22 0 3 2 4,
    .e22 0 3 2 4,
    .un1 1 0 3 2,
    .un1 1 0 3 2,
    .un1 1 0 3 2,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 2 (.split 4 1 3 (.e22 1 4 2 3) (.e13 1 2 3 4)) (.un1 1 2 4 0),
    .e22 1 4 2 3,
    shared_59,
    .split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.un1 2 3 4 0)),
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .e22 1 3 2 4,
    .split 4 1 2 (.split 4 1 5 (.un3 5 1 4 3) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 5 (.split
    4 3 1 (.split 4 3 2 (.un3 2 3 4 0) (.split 4 3 5 (.sad 4 1 3 2 5) (.sad 4 2 3 1 5))) (.e22 2
    3 1 4)) (.un3 5 1 2 4)))) (.un1 1 2 4 0),
    .e22 1 4 2 3,
    .e22 1 4 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3])

def shared_61 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_60

def shared_62 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    .e22 0 2 1 3,
    shared_55,
    shared_57,
    shared_61,
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 2 4 (.un3 4 2 5 1) (.split 3 2 4 (.split 3 4 2
    (.un3 2 3 4 0) (.split 4 1 3 (.split 4 2 5 (.split 3 1 2 (.split 3 2 1 (.un1 2 1 4 3) (.split
    4 1 5 (.split 3 4 5 (.split 3 1 5 (.split 4 3 5 (.un3 5 3 4 2) (.e22 1 3 4 5)) (.sad 3 1 4 2
    5)) (.split 3 1 5 (.split 3 2 5 (.sad 3 2 4 1 5) (.sad 3 1 2 4 5)) (.un3 5 1 4 3))) (.sad 4 1
    2 3 5))) (.un3 2 1 4 3)) (.un1 2 4 5 0)) (.un3 3 1 2 4))) (.un1 2 3 4 0))) (.e22 1 3 2 4))))
    (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.e22 1 2 4 5)) (.un1
    1 4 5 0)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.e22 2
    5 1 3) (.split 3 2 5 (.e22 1 2 3 5) (.un1 2 3 5 0)))) (.un1 5 1 3 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.e22 1 2 4 5)) (.un1
    1 4 5 0)),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 4 1 (.split 4 1 2 (.split 4 1 5 (.un3 5 1 4 2) (.split
    4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 4 5 1 (.split 5 1 2
    (.split 5 1 4 (.split 5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split
    3 2 4 (.split 3 4 2 (.un3 2 3 4 0) (.split 4 1 3 (.e31 3 1 2 4) (.split 4 3 1 (.split 5 1 3
    (.un1 1 3 4 5) (.split 5 2 3 (.sad 5 1 2 3 4) (.split 5 3 1 (.split 5 3 2 (.split 3 1 2
    (.split 3 1 5 (.e22 1 3 2 5) (.split 3 2 1 (.un1 2 1 4 3) (.split 3 2 5 (.split 3 4 5 (.sad 3
    1 4 2 5) (.sad 3 2 4 1 5)) (.un1 2 3 5 0)))) (.un3 2 1 4 3)) (.sad 5 3 4 1 2)) (.un3 1 3 4
    5)))) (.e13 3 1 2 4)))) (.un1 2 3 4 0)) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 1 2 5 0))
    (.un1 5 1 4 2)) (.e22 1 3 2 4))))) (.un1 1 2 4 0)) (.un1 4 1 3 2)),
    .split 3 1 5 (.un3 5 1 3 2) (.split 3 5 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    5 1 2 (.split 5 2 1 (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 5 3 2 (.split 3 2 5
    (.split 3 5 2 (.un3 2 3 5 0) (.split 5 1 3 (.e31 3 1 2 5) (.split 5 3 1 (.split 3 1 2 (.split
    3 1 4 (.e22 1 3 2 4) (.split 3 2 1 (.e22 2 3 1 5) (.split 3 4 1 (.split 3 5 4 (.sad 3 1 5 2
    4) (.split 4 2 3 (.e22 2 4 1 3) (.split 3 2 4 (.sad 3 2 5 1 4) (.un1 2 3 4 0)))) (.e22 2 4 1
    3)))) (.e22 1 5 2 3)) (.e13 3 1 2 5)))) (.un1 2 3 5 0)) (.e22 1 3 2 5)))) (.un1 1 2 5 0)))
    (.un1 1 2 4 0)) (.un1 5 1 3 2)),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 3 1 5 (.un3 5 1 3 2) (.split 3 4 1 (.split 3 5 1 (.split
    4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.e22 2 4 1 3) (.split 4 3 2 (.split 5 2 1
    (.un3 1 2 5 0) (.split 5 2 3 (.e22 2 5 1 3) (.split 3 2 4 (.split 3 2 5 (.split 3 4 2 (.un3 2
    3 4 0) (.split 3 1 2 (.split 3 2 1 (.un1 2 1 4 3) (.split 3 4 5 (.sad 3 1 4 2 5) (.sad 3 2 4
    1 5))) (.un3 2 1 4 3))) (.un1 2 3 5 0)) (.un1 2 3 4 0)))) (.e22 1 3 2 4)))) (.un1 1 2 4 0))
    (.un1 5 1 3 2)) (.un1 4 1 3 2))),
    .split 4 1 5 (.un3 5 1 4 2) (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 1 (.split 5 1 4 (.split
    5 2 4 (.un3 4 2 5 1) (.split 5 4 1 (.un3 1 4 5 0) (.split 5 4 2 (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 4 5) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 5 2 (.un3 2 4 5 0) (.split 4 5 6 (.sad 4 1 5 2 6) (.sad 4 2 5 1 6))) (.un1 2
    4 6 0))) (.un1 1 2 4 0)) (.e22 4 5 1 2)))) (.un1 4 2 5 1)))) (.un1 1 4 5 0)) (.un1 5 1 4 2)))])

def shared_63 : Cert := .top 3 (seq [
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .e22 0 3 1 2,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 4 0 3 1,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .split 4 1 3 (.un3 3 1 4 0) (.e22 1 2 3 4),
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .e22 1 5 2 3,
    .e22 1 2 3 5,
    .e22 1 2 3 6,
    .e22 1 5 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .e22 1 5 2 3,
    .un1 6 1 2 3,
    .e22 1 2 3 5,
    .un1 6 1 2 3,
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2 3 4 0)),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2 3 4 0)),
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3,
    .un1 5 1 2 3,
    .un1 6 1 2 3])

def shared_64 : Cert := .sink 3 (seq [
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3,
    .un1 0 1 2 3]) shared_63

def shared_65 : Cert := .top 2 (seq [
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .e22 0 2 1 5,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    .un1 4 0 2 1,
    shared_64,
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2
    3 4 0))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2
    3 4 0))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split 4 1 5 (.sad 4 1 2 3
    5) (.un1 1 4 5 0)))) (.un1 2 3 4 0)))),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split
    4 3 1 (.split 4 3 2 (.un1 3 1 2 4) (.split 5 1 3 (.un3 3 1 5 0) (.split 3 1 5 (.split 4 2 5
    (.split 4 3 5 (.split 3 4 5 (.un3 5 3 4 1) (.split 4 1 5 (.e22 1 4 3 5) (.sad 4 1 3 2 5)))
    (.sad 4 2 3 1 5)) (.split 4 1 5 (.sad 4 1 2 3 5) (.un3 5 1 2 4))) (.un1 1 3 5 2)))) (.un1 3 1
    4 0)) (.un3 3 1 2 4)))) (.un1 1 2 4 0),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 2 3 (.split 4 2 5 (.e22 2
    4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split 4 1 5 (.sad 4 1 2 3 5) (.un1 1 4 5 0)))) (.un3 3
    1 2 4))),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2
    3 4 0))),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un1 2
    3 4 0))),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)),
    .split 4 1 3 (.un3 3 1 4 0) (.split 4 2 3 (.e22 1 2 3 4) (.un3 3 1 2 4)),
    .split 4 1 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split 4 3 1 (.split
    5 1 2 (.split 5 1 4 (.e22 1 5 2 4) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 4 1 (.split 3 2 4
    (.e22 2 3 1 4) (.split 4 1 5 (.split 4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.sad 4 1 2 3 5))
    (.un1 2 3 4 0)) (.un1 1 4 5 0))) (.e22 2 4 1 5)))) (.un1 1 2 5 0)) (.un1 3 1 4 0)))) (.un1 1
    2 4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 4 1 3 (.un3 3 1 4 0) (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 3 (.split 4 2 5 (.e22 2 4 1 5) (.split 5 1 4 (.un3 4 1 5 2) (.split 4 1 5 (.sad 4 1 2 3
    5) (.un1 1 4 5 0)))) (.un1 2 3 4 0)))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 3 2 4 (.un3 4 2 3 1) (.split 3 4 2 (.split 4 1 3 (.un3 3 1 4 0) (.split 4 1 6 (.un3 6
    1 4 2) (.split 4 2 3 (.split 4 3 1 (.split 4 3 2 (.un3 2 3 4 0) (.split 6 2 4 (.un3 4 2 6 1)
    (.split 2 1 4 (.e22 1 2 3 4) (.split 2 4 1 (.split 4 1 2 (.split 4 2 1 (.un3 1 2 4 0) (.split
    4 2 6 (.split 4 3 6 (.sad 4 1 3 2 6) (.sad 4 2 3 1 6)) (.un1 2 4 6 0))) (.un1 1 2 4 0)) (.e22
    3 4 1 2))))) (.un1 3 1 4 0)) (.un1 2 3 4 0)))) (.un1 4 2 3 1)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 4 1 2 (.split 4 1 6 (.un3 6 1 4 2) (.split 4 5 2 (.split 4 6 1 (.split 5 1 2 (.split 5
    1 6 (.e22 1 5 2 6) (.split 5 4 1 (.split 5 4 2 (.un3 2 4 5 0) (.split 5 4 6 (.sad 5 1 4 2 6)
    (.split 6 1 5 (.split 6 4 1 (.un3 1 4 6 0) (.split 6 4 5 (.e13 4 1 5 6) (.e22 1 4 5 6)))
    (.un1 1 5 6 0)))) (.un1 4 1 5 2))) (.un1 1 2 5 0)) (.un1 6 1 4 2)) (.e22 1 5 2 4))) (.un1 1 2
    4 0),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2)),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 2 1 (.un3 1 2 5 0) (.split 5 6 1 (.split 6 1 5 (.split
    6 2 1 (.un3 1 2 6 0) (.split 6 2 5 (.e22 2 6 1 5) (.e31 5 1 2 6))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))),
    .split 5 1 6 (.un3 6 1 5 2) (.split 5 6 1 (.split 6 1 5 (.split 6 2 1 (.un3 1 2 6 0) (.split
    6 2 5 (.e22 2 6 1 5) (.split 2 1 5 (.e22 1 2 5 6) (.e31 5 1 2 6)))) (.un1 1 5 6 0)) (.un1 6 1
    5 2))])

def shared_66 : Cert := .top 1 (seq [
    shared_38,
    shared_39,
    shared_44,
    .split 3 0 2 (.split 2 0 1 (.split 2 0 4 (.e22 0 2 1 4) (.split 4 2 1 (.split 2 4 0 (.split 2
    4 1 (.un3 1 2 4 0) (.e22 2 4 0 1)) (.e22 2 4 0 1)) (.e22 0 2 1 4))) (.e22 0 3 1 2)) (.split 2
    0 3 (.e22 0 1 2 3) (.un1 0 2 3 1)),
    shared_51,
    shared_62,
    shared_65])

def shared_67 : Cert := .top 0 (seq [
    shared_35,
    shared_66])

def shared : Cert := shared_67

def single_1 : Cert := .top 2 (seq [
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3
    0 2 4))),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3 0 2 4)),
    .split 3 1 2 (.e22 1 3 0 2) (.e22 0 1 2 3),
    .split 3 1 4 (.un3 4 1 3 2) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 1 3 (.e22 0 1 3 4) (.un1 1
    3 4 0))),
    .split 3 2 4 (.un3 4 2 3 0) (.split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un1 2
    3 4 1))),
    .e22 0 1 2 4,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .e22 0 1 2 5,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .e22 0 1 2 5,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .e22 0 1 2 4,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2,
    .un1 4 0 1 2,
    .un1 5 0 1 2])

def single_2 : Cert := .sink 2 (seq [
    .split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3 0 2 4)),
    .split 4 0 3 (.un3 3 0 4 1) (.split 4 2 3 (.e22 0 2 3 4) (.un3 3 0 2 4)),
    .split 2 4 1 (.un1 4 0 1 2) (.e22 2 4 0 1),
    .split 2 5 1 (.un1 5 0 1 2) (.e22 2 5 0 1)]) single_1

def single_3 : Cert := .top 1 (seq [
    .split 3 1 2 (.un3 2 1 3 0) (.split 3 2 1 (.split 4 0 2 (.un3 2 0 4 1) (.split 4 2 0 (.split
    2 4 3 (.split 4 2 3 (.un3 3 2 4 1) (.split 3 4 1 (.split 4 3 1 (.un3 1 3 4 0) (.split 3 4 0
    (.un1 4 0 1 3) (.split 2 4 0 (.e22 2 4 0 3) (.split 2 3 0 (.split 2 3 1 (.un1 3 0 1 2)
    (.split 2 4 1 (.sad 2 3 4 0 1) (.e22 3 4 1 2))) (.split 2 1 0 (.e22 1 3 0 2) (.split 2 1 4
    (.e22 1 2 0 4) (.split 4 1 0 (.e22 1 4 0 2) (.split 4 1 3 (.sad 4 1 2 0 3) (.split 4 3 0
    (.e22 3 4 0 2) (.split 2 3 4 (.e22 2 3 0 4) (.split 3 1 4 (.un3 4 1 3 2) (.un1 1 3 4
    0)))))))))))) (.e22 2 4 1 3))) (.split 3 4 2 (.split 4 0 3 (.e22 0 4 2 3) (.split 4 1 3
    (.split 2 1 3 (.split 3 0 4 (.split 2 1 4 (.split 2 1 0 (.split 2 3 0 (.split 3 1 0 (.split 3
    1 4 (.split 3 4 0 (.split 4 3 0 (.un3 0 3 4 1) (.split 2 3 4 (.un1 3 0 4 2) (.e22 1 3 2 4)))
    (.sad 3 1 4 0 2)) (.e22 1 2 3 4)) (.e22 1 2 0 3)) (.e22 1 3 0 2)) (.e22 1 2 0 4)) (.split 2 0
    4 (.split 3 2 4 (.split 2 0 3 (.e22 0 2 3 4) (.sad 2 0 1 3 4)) (.e22 0 2 3 4)) (.un3 4 0 1
    2))) (.un1 0 3 4 1)) (.e22 1 4 2 3)) (.un3 3 0 1 4))) (.un1 4 2 3 0))) (.un1 2 0 4 1))) (.un1
    2 1 3 0)),
    single_2])

def single_4 : Cert := .top 2 (seq [
    .e22 0 1 2 3,
    .split 4 0 2 (.e22 0 4 1 2) (.e22 0 1 2 4),
    .e22 0 1 2 5,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .e22 0 1 2 3,
    .e22 0 1 2 5,
    .split 3 1 4 (.un3 4 1 3 0) (.split 3 2 4 (.e22 1 2 3 4) (.un3 4 1 2 3)),
    .e22 0 1 2 3,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .split 3 1 4 (.un3 4 1 3 0) (.split 4 0 3 (.un3 3 0 4 2) (.split 4 1 3 (.e22 0 1 3 4) (.un3 3
    0 1 4))),
    .split 4 0 5 (.un3 5 0 4 2) (.split 4 1 5 (.e22 0 1 4 5) (.un3 5 0 1 4)),
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 3 0 1 2,
    .un1 5 0 1 2,
    .un1 5 0 1 2])

def single_5 : Cert := .sink 2 (seq [
    .split 2 1 3 (.split 3 1 0 (.split 3 1 4 (.un3 4 1 3 0) (.split 3 4 1 (.split 3 4 2 (.split 4
    3 2 (.un3 2 3 4 0) (.split 2 3 4 (.split 3 1 2 (.e22 1 3 2 4) (.split 3 4 0 (.split 4 3 0
    (.un3 0 3 4 1) (.split 2 3 0 (.un1 3 0 4 2) (.split 4 1 0 (.e22 1 3 0 4) (.split 2 1 4 (.un1
    1 0 4 2) (.sad 2 1 3 0 4))))) (.sad 3 1 4 0 2))) (.un1 3 2 4 1))) (.split 4 2 3 (.split 2 1 4
    (.e22 1 2 3 4) (.split 2 4 3 (.un3 3 2 4 1) (.split 3 2 1 (.split 2 3 1 (.un3 1 2 3 0)
    (.split 2 4 1 (.split 4 3 2 (.e22 3 4 1 2) (.split 2 3 4 (.split 2 3 0 (.split 4 3 0 (.split
    4 3 1 (.un1 3 0 1 4) (.e22 3 4 0 1)) (.un1 3 0 4 2)) (.sad 2 1 3 0 4)) (.un1 3 2 4 1))) (.e22
    3 4 1 2))) (.e22 2 4 1 3)))) (.split 3 2 4 (.e22 1 2 3 4) (.un1 2 3 4 0)))) (.un1 4 1 3 0)))
    (.e22 1 2 0 3)) (.e22 0 1 2 3),
    .split 2 3 1 (.un1 3 0 1 2) (.split 3 4 1 (.split 2 3 4 (.split 4 3 0 (.split 4 3 1 (.un1 3 0
    1 4) (.e22 3 4 0 1)) (.un1 3 0 4 2)) (.split 4 3 2 (.split 3 4 2 (.un3 2 3 4 0) (.e22 3 4 1
    2)) (.un1 3 2 4 1))) (.un1 4 1 3 0)),
    .split 2 1 3 (.split 3 1 4 (.un3 4 1 3 0) (.split 3 4 1 (.split 4 2 3 (.split 2 1 4 (.e22 1 2
    3 4) (.split 2 4 3 (.un3 3 2 4 1) (.split 3 2 1 (.split 2 1 0 (.split 2 3 1 (.un3 1 2 3 0)
    (.split 2 3 4 (.split 2 3 0 (.split 4 3 0 (.split 4 3 1 (.un1 3 0 1 4) (.e22 3 4 0 1)) (.un1
    3 0 4 2)) (.sad 2 1 3 0 4)) (.split 4 3 2 (.split 3 4 2 (.un3 2 3 4 0) (.e22 3 4 1 2)) (.un1
    3 2 4 1)))) (.sad 2 1 4 0 3)) (.e22 2 4 1 3)))) (.split 3 2 4 (.e22 1 2 3 4) (.un1 2 3 4 0)))
    (.un1 4 1 3 0))) (.e22 0 1 2 3),
    .split 3 4 1 (.split 4 3 2 (.split 3 4 2 (.un3 2 3 4 0) (.split 2 3 1 (.split 3 2 0 (.split 3
    2 1 (.un3 1 2 3 0) (.e22 2 3 0 1)) (.e22 2 3 0 1)) (.e22 3 4 1 2))) (.split 2 3 4 (.split 2 3
    0 (.split 4 3 0 (.split 4 3 1 (.un1 3 0 1 4) (.e22 3 4 0 1)) (.un1 3 0 4 2)) (.split 2 5 4
    (.split 4 5 0 (.split 4 5 1 (.un1 5 0 1 4) (.e22 4 5 0 1)) (.un1 5 0 4 2)) (.sad 2 3 5 0 4)))
    (.un1 3 2 4 1))) (.un1 4 1 3 0)]) single_4

def single_6 : Cert := .top 1 (seq [
    single_5,
    .split 3 1 2 (.split 2 1 0 (.split 2 1 4 (.e22 1 2 0 4) (.split 4 2 0 (.split 4 2 1 (.un1 2 0
    1 4) (.e22 2 4 0 1)) (.e22 1 2 0 4))) (.e22 1 3 0 2)) (.split 2 0 3 (.e22 0 1 2 3) (.split 2
    1 3 (.e22 0 1 2 3) (.un1 1 2 3 0)))])

def single_7 : Cert := .top 0 (seq [
    single_3,
    single_6])

def single : Cert := single_7

end Data

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

variable {H : Type*}

private def start (l : List H) (d : H) (i : ℕ) : H := l[i]?.getD d

private theorem start_names {l : List H} (d : H) (nd : l.Nodup) : Names (start l d) l.length := by
  intro i hi j hj e
  simp only [start, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] at e
  exact (nd.getElem_inj_iff).mp e

private theorem refuted {σ : Option H} (T : TwoSlot H σ) (ex : Bool) (l : List H) (d : H) {n : ℕ}
    (len : l.length = n) (nd : l.Nodup) (mem : List Member) (tri : List ℕ) (c : Cert)
    (ok : check ex mem c ⟨n, [], [], [], tri⟩ none = true)
    (hm : ∀ e ∈ mem, e.1 < n ∧ e.2.1 < n ∧
      (InTop T.β (start l d e.1) (start l d e.2.1) ↔ e.2.2 = true))
    (ht : ∀ v ∈ tri, v < n ∧ ∃ a b c, IsTop T.β (start l d v) a b c)
    (he : Exceptional σ ex (start l d) n) : False :=
  check_sound T ex mem c _ none ok (start l d)
    ⟨len ▸ start_names d nd, by simp, by simp, by simp, ht⟩ hm he

theorem InTop.ne {β : H → H → H → Prop} {u x : H} (h : InTop β u x) : x ≠ u := by
  obtain ⟨_, _, h⟩ := h
  exact h.ua

theorem InTop.exists_isTop {β : H → H → H → Prop} {u x : H} (h : InTop β u x) :
    ∃ a b c, IsTop β u a b c := by
  obtain ⟨b, c, h⟩ := h
  exact ⟨x, b, c, h⟩

theorem TwoSlot.tops_disjoint (T : TwoSlot H none) {a b p : H} (ab : InTop T.β a b)
    (ba : InTop T.β b a) (ap : InTop T.β a p) (bp : InTop T.β b p) : False := by
  refine refuted T false [a, b, p] a (n := 3) rfl (by simp [ba.ne, ap.ne.symm, bp.ne.symm])
    [(0, 1, true), (0, 2, true), (1, 0, true), (1, 2, true)] [] Data.disjoint (by decide +kernel)
    ?_ (by simp) ⟨fun _ => rfl, by simp⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [start, ab, ba, ap, bp]

theorem TwoSlot.top_step (T : TwoSlot H none) {u x t : H} (ux : InTop T.β u x)
    (xt : InTop T.β x t) (xu : ¬ InTop T.β x u) : InTop T.β t x := by
  by_contra tx
  have ut : u ≠ t := by rintro rfl; exact xu xt
  refine refuted T false [u, x, t] u (n := 3) rfl (by simp [ux.ne.symm, xt.ne.symm, ut])
    [(0, 1, true), (1, 2, true), (1, 0, false), (2, 1, false)] [] Data.step (by decide +kernel)
    ?_ (by simp) ⟨fun _ => rfl, by simp⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [start, ux, xt, xu, tx]

theorem TwoSlot.top_replace (T : TwoSlot H none) {x y o : H} (xy : InTop T.β x y)
    (yx : InTop T.β y x) (yo : InTop T.β y o) (ox : o ≠ x) : InTop T.β o y := by
  by_contra oy
  refine refuted T false [x, y, o] x (n := 3) rfl (by simp [xy.ne.symm, yo.ne.symm, ox.symm])
    [(0, 1, true), (1, 0, true), (1, 2, true), (2, 1, false)] [] Data.replace (by decide +kernel)
    ?_ (by simp) ⟨fun _ => rfl, by simp⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [start, xy, yx, yo, oy]

section

variable {s : H} (T : TwoSlot H (some s))

theorem TwoSlot.tops_disjoint_of_ne {a b p : H} (as : a ≠ s) (bs : b ≠ s) (ab : InTop T.β a b)
    (ba : InTop T.β b a) (ap : InTop T.β a p) (bp : InTop T.β b p) : False := by
  by_cases ps : p = s
  · subst ps
    refine refuted T true [p, a, b] p (n := 3) rfl (by simp [as.symm, bs.symm, ba.ne])
      [(1, 2, true), (2, 1, true), (1, 0, true), (2, 0, true)] [] Data.disjointA (by decide +kernel)
      ?_ (by simp) ⟨by simp, fun _ => ⟨rfl, by simp⟩⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [start, ab, ba, ap, bp]
  · refine refuted T true [s, a, b, p] s (n := 4) rfl
      (by simp [as.symm, bs.symm, ba.ne, Ne.symm ps, ap.ne.symm, bp.ne.symm])
      [(1, 2, true), (2, 1, true), (1, 3, true), (2, 3, true)] [] Data.disjointB (by decide +kernel)
      ?_ (by simp) ⟨by simp, fun _ => ⟨rfl, by simp⟩⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [start, ab, ba, ap, bp]

theorem TwoSlot.top_step_exceptional {x t : H} (sx : InTop T.β s x) (xt : InTop T.β x t)
    (xs : ¬ InTop T.β x s) : InTop T.β t x := by
  by_contra tx
  have st : s ≠ t := by rintro rfl; exact xs xt
  refine refuted T true [s, x, t] s (n := 3) rfl (by simp [sx.ne.symm, xt.ne.symm, st])
    [(0, 1, true), (1, 2, true), (1, 0, false), (2, 1, false)] [] Data.stepS (by decide +kernel)
    ?_ (by simp) ⟨by simp, fun _ => ⟨rfl, by simp⟩⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp [start, sx, xt, xs, tx]

theorem TwoSlot.no_shared {h o : H} (sh : InTop T.β s h) (so : InTop T.β s o)
    (ho : InTop T.β h o) (top : ∃ a b c, IsTop T.β o a b c) : False := by
  refine refuted T true [s, h, o] s (n := 3) rfl (by simp [sh.ne.symm, so.ne.symm, ho.ne.symm])
    [(0, 1, true), (0, 2, true), (1, 2, true)] [1, 2] Data.shared (by decide +kernel)
    ?_ ?_ ⟨by simp, fun _ => ⟨rfl, by simp⟩⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [start, sh, so, ho]
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨by simp, by simpa [start] using ho.exists_isTop⟩
    · exact ⟨by simp, by simpa [start] using top⟩

theorem TwoSlot.no_single {h y z w : H} (hs : InTop T.β h s) (hy : InTop T.β h y)
    (hz : InTop T.β h z) (sh : InTop T.β s h) (sy : InTop T.β s y) (sw : InTop T.β s w)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) (zs : z ≠ s) (wh : w ≠ h) : False := by
  refine refuted T true [s, h, y, z, w] s (n := 5) rfl
    (by simp [sh.ne.symm, sy.ne.symm, zs.symm, sw.ne.symm, hy.ne.symm, hz.ne.symm, wh.symm, yz, yw,
      zw])
    [(1, 0, true), (1, 2, true), (1, 3, true), (0, 1, true), (0, 2, true), (0, 4, true)] [1]
    Data.single (by decide +kernel) ?_ ?_ ⟨by simp, fun _ => ⟨rfl, by simp⟩⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [start, hs, hy, hz, sh, sy, sw]
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv
    exact ⟨by simp, by simpa [start] using hs.exists_isTop⟩

end

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k)

private theorem sizes {W I Z : Finset G} (hI : Disjoint I W) (hZ : Disjoint Z W)
    (IZ : Disjoint I Z) (hW : W.card ≤ k) (h : k ≤ W.card + (I ∪ Z).card) :
    ((W ∪ I) \ (W ∪ Z)ᶜ).card ≤ k ∧ ((W ∪ Z)ᶜ \ (W ∪ I)).card + k ≤ Fintype.card G := by
  have e₁ : (W ∪ I) \ (W ∪ Z)ᶜ = W := by
    ext x
    simp only [mem_sdiff, mem_union, mem_compl, not_not]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact h
      · exact h
      · exact h'
      · exact absurd h' (disjoint_left.mp IZ h)
    · exact fun h => ⟨Or.inl h, Or.inl h⟩
  have e₂ : (W ∪ Z)ᶜ \ (W ∪ I) = (W ∪ (I ∪ Z))ᶜ := by
    ext x
    simp only [mem_sdiff, mem_union, mem_compl]
    tauto
  have d : Disjoint W (I ∪ Z) := (disjoint_union_right.mpr ⟨hI.symm, hZ.symm⟩)
  rw [e₁, e₂, card_compl, card_union_of_disjoint d]
  have := card_le_univ (W ∪ (I ∪ Z))
  rw [card_union_of_disjoint d] at this
  omega

private theorem shape {W I Z : Finset G} (hI : Disjoint I W) (hZ : Disjoint Z W)
    (IZ : Disjoint I Z) (hW : W.card ≤ k) (h : k ≤ W.card + (I ∪ Z).card) :
    W ⊆ R.S (W ∪ I) (W ∪ Z)ᶜ ∧ ∀ x ∈ R.S (W ∪ I) (W ∪ Z)ᶜ, x ∈ W ∨ x ∈ I ∪ Z := by
  obtain ⟨c₁, c₂⟩ := sizes hI hZ IZ hW h
  refine ⟨fun x hx => R.mem_S _ _ c₁ c₂ x (mem_union_left _ hx) (by simp [hx]), fun x hx => ?_⟩
  by_contra! hn
  simp only [mem_union, not_or] at hn
  exact R.not_mem_S _ _ c₁ c₂ x (by simp [hn.1, hn.2.2]) (by simp [hn.1, hn.2.1]) hx

theorem one_slot (hk : k < Fintype.card G) {U I Z : Finset G} (hU : U.card + 1 = k)
    (hI : Disjoint I U) (hZ : Disjoint Z U) (IZ : Disjoint I Z) (ne : (I ∪ Z).Nonempty) :
    ∃ g ∈ I ∪ Z, (g ∈ I → ∀ y ∈ Z, R.keeps U g y) ∧ (g ∈ Z → ∀ x ∈ I, ¬ R.keeps U x g) := by
  have pos := card_pos.mpr ne
  obtain ⟨sub, up⟩ := R.shape hI hZ IZ (by omega) (by omega)
  set S := R.S (U ∪ I) (U ∪ Z)ᶜ with hS
  have cS : S.card = k := R.card_S _ _
  obtain ⟨g, gS, gU⟩ : ∃ g ∈ S, g ∉ U := by
    by_contra! h
    have := card_le_card (show S ⊆ U from h)
    omega
  have e : insert g U = S :=
    eq_of_subset_of_card_le (insert_subset gS sub) (by rw [card_insert_of_notMem gU]; omega)
  have er : S.erase g = U := by rw [← e, erase_insert gU]
  refine ⟨g, (up g gS).resolve_left gU, fun gI y hy => ?_, fun gZ x hx => ?_⟩
  · have yU := disjoint_left.mp hZ hy
    have yS : y ∉ S := by
      rw [← e, mem_insert]
      rintro (rfl | h)
      · exact disjoint_left.mp IZ gI hy
      · exact yU h
    have := R.kept hk gS (by simp [gU, disjoint_left.mp IZ gI]) yS (by simp [hy])
    rwa [← hS, er] at this
  · have xU := disjoint_left.mp hI hx
    have xS : x ∉ S := by
      rw [← e, mem_insert]
      rintro (rfl | h)
      · exact disjoint_left.mp IZ hx gZ
      · exact xU h
    have := R.lost hk xS (mem_union_right _ hx) gS
      (by simp only [mem_union, not_or]; exact ⟨gU, fun h => disjoint_left.mp IZ h gZ⟩)
    rwa [← hS, er] at this

theorem two_slots (hk : k < Fintype.card G) {W I Z : Finset G} (hW : W.card + 2 = k)
    (hI : Disjoint I W) (hZ : Disjoint Z W) (IZ : Disjoint I Z) (two : 2 ≤ (I ∪ Z).card) :
    ∃ g ∈ I ∪ Z, ∃ h ∈ I ∪ Z, g ≠ h ∧
      (g ∈ I → ∀ y ∈ Z, y ≠ h → R.keeps (insert h W) g y) ∧
      (h ∈ I → ∀ y ∈ Z, y ≠ g → R.keeps (insert g W) h y) ∧
      (g ∈ Z → ∀ x ∈ I, x ≠ h → ¬ R.keeps (insert h W) x g) ∧
      (h ∈ Z → ∀ x ∈ I, x ≠ g → ¬ R.keeps (insert g W) x h) := by
  obtain ⟨sub, up⟩ := R.shape hI hZ IZ (by omega) (by omega)
  set S := R.S (W ∪ I) (W ∪ Z)ᶜ with hS
  have cS : S.card = k := R.card_S _ _
  have cD : (S \ W).card = 2 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨g, h, gh, e⟩ := card_eq_two.mp cD
  have gD : g ∈ S \ W := e ▸ mem_insert_self _ _
  have hD : h ∈ S \ W := e ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨gS, gW⟩ := mem_sdiff.mp gD
  obtain ⟨hS', hW'⟩ := mem_sdiff.mp hD
  have mem : ∀ x, x ∈ S ↔ x = g ∨ x = h ∨ x ∈ W := by
    intro x
    constructor
    · intro hx
      by_cases xW : x ∈ W
      · exact Or.inr (Or.inr xW)
      · have : x ∈ S \ W := mem_sdiff.mpr ⟨hx, xW⟩
        rw [e, mem_insert, mem_singleton] at this
        tauto
    · rintro (rfl | rfl | h)
      · exact gS
      · exact hS'
      · exact sub h
  have eg : S.erase g = insert h W := by
    ext x
    rw [mem_erase, mem, mem_insert]
    constructor
    · tauto
    · rintro (rfl | h)
      · exact ⟨gh.symm, by tauto⟩
      · exact ⟨fun e => gW (e ▸ h), by tauto⟩
  have eh : S.erase h = insert g W := by
    ext x
    rw [mem_erase, mem, mem_insert]
    constructor
    · tauto
    · rintro (rfl | h)
      · exact ⟨gh, by tauto⟩
      · exact ⟨fun e => hW' (e ▸ h), by tauto⟩
  have win : ∀ x ∈ S, x ∉ W → x ∈ I → ∀ y ∈ Z, y ≠ g → y ≠ h → R.keeps (S.erase x) x y := by
    intro x xS xW xI y hy yg yh
    have yW := disjoint_left.mp hZ hy
    exact R.kept hk xS (by simp [xW, disjoint_left.mp IZ xI]) (by rw [mem]; tauto) (by simp [hy])
  have lose : ∀ y ∈ S, y ∉ W → y ∈ Z → ∀ x ∈ I, x ≠ g → x ≠ h → ¬ R.keeps (S.erase y) x y := by
    intro y yS yW yZ x hx xg xh
    have xW := disjoint_left.mp hI hx
    exact R.lost hk (by rw [mem]; tauto) (mem_union_right _ hx) yS
      (by simp only [mem_union, not_or]; exact ⟨yW, fun h => disjoint_left.mp IZ h yZ⟩)
  refine ⟨g, (up g gS).resolve_left gW, h, (up h hS').resolve_left hW', gh, ?_, ?_, ?_, ?_⟩
  · intro gI y hy yh
    rw [← eg]
    exact win g gS gW gI y hy (by rintro rfl; exact disjoint_left.mp IZ gI hy) yh
  · intro hI' y hy yg
    rw [← eh]
    exact win h hS' hW' hI' y hy yg (by rintro rfl; exact disjoint_left.mp IZ hI' hy)
  · intro gZ x hx xh
    rw [← eg]
    exact lose g gS gW gZ x hx (by rintro rfl; exact disjoint_left.mp IZ hx gZ) xh
  · intro hZ' x hx xg
    rw [← eh]
    exact lose h hS' hW' hZ' x hx xg (by rintro rfl; exact disjoint_left.mp IZ hx hZ')

def NoRow (U : Finset G) : Prop := ∀ x, x ∉ U → ∃ y, y ∉ U ∧ y ≠ x ∧ ¬ R.keeps U x y

def NoColumn (U : Finset G) : Prop := ∀ y, y ∉ U → ∃ x, x ∉ U ∧ x ≠ y ∧ R.keeps U x y

theorem noCrossing (hk : k < Fintype.card G) {U : Finset G} (hU : U.card + 1 = k) :
    NoCrossing Uᶜ (R.keeps U) := by
  intro x hx x' hx' y hy y' hy' xx xy xy' xy₁ xy₂ yy a b c d
  rw [mem_compl] at hx hx' hy hy'
  obtain ⟨g, hg, h₁, h₂⟩ := R.one_slot hk hU (I := {x, x'}) (Z := {y, y'})
    (by simp [hx, hx']) (by simp [hy, hy']) (by simp [xy.symm, xy'.symm, xy₁.symm, xy₂.symm])
    ⟨x, by simp⟩
  simp only [mem_union, mem_insert, mem_singleton] at hg h₁ h₂
  rcases hg with (rfl | rfl) | (rfl | rfl)
  · exact b (h₁ (Or.inl rfl) y' (Or.inr rfl))
  · exact c (h₁ (Or.inr rfl) y (Or.inl rfl))
  · exact h₂ (Or.inl rfl) x (Or.inl rfl) a
  · exact h₂ (Or.inr rfl) x' (Or.inr rfl) d

def bits (W : Finset G) (u x y : {g // g ∉ W}) : Prop := R.keeps (insert u.1 W) x.1 y.1

theorem exists_top (hk : k < Fintype.card G) {W : Finset G} (hW : W.card + 2 = k)
    (u : {g // g ∉ W}) (row : R.NoRow (insert u.1 W)) (col : R.NoColumn (insert u.1 W)) :
    ∃ a b c, IsTop (R.bits W) u a b c := by
  have hU : (insert u.1 W).card + 1 = k := by rw [card_insert_of_notMem u.2]; omega
  have ne : ((insert u.1 W)ᶜ : Finset G).Nonempty := by
    rw [← card_pos, card_compl]
    omega
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ca, lab, lbc, lca, wba, wcb, wac, rest⟩ :=
    exists_cycle ne (R.noCrossing hk hU)
      (fun x hx => by
        obtain ⟨y, hy, h⟩ := row x (mem_compl.mp hx)
        exact ⟨y, mem_compl.mpr hy, h⟩)
      (fun y hy => by
        obtain ⟨x, hx, h⟩ := col y (mem_compl.mp hy)
        exact ⟨x, mem_compl.mpr hx, h⟩)
  rw [mem_compl, mem_insert, not_or] at ha hb hc
  have q : ∀ y : {g // g ∉ W}, y ≠ u → y.1 ∈ (insert u.1 W)ᶜ := fun y hy => by
    rw [mem_compl, mem_insert, not_or]
    exact ⟨fun e => hy (Subtype.ext e), y.2⟩
  have r : ∀ (y : {g // g ∉ W}) (d : G) (hd : d ∉ W), y ≠ ⟨d, hd⟩ → y.1 ≠ d :=
    fun y d hd h e => h (Subtype.ext e)
  refine ⟨⟨a, ha.2⟩, ⟨b, hb.2⟩, ⟨c, hc.2⟩, ?_⟩
  exact
    { ua := fun e => ha.1 (congrArg Subtype.val e)
      ub := fun e => hb.1 (congrArg Subtype.val e)
      uc := fun e => hc.1 (congrArg Subtype.val e)
      ab := fun e => ab (congrArg Subtype.val e)
      bc := fun e => bc (congrArg Subtype.val e)
      ca := fun e => ca (congrArg Subtype.val e)
      lab := lab, lbc := lbc, lca := lca, wba := wba, wcb := wcb, wac := wac
      wa := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).1.1
      wb := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).1.2.1
      wc := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).1.2.2
      la := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).2.1
      lb := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).2.2.1
      lc := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).2.2.2 }

end QuotaRule

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k) {W : Finset G}

theorem bits_sad (hk : k < Fintype.card G) (hW : W.card + 2 = k) (u x x' y y' : {g // g ∉ W})
    (xu : x ≠ u) (xu' : x' ≠ u) (yu : y ≠ u) (yu' : y' ≠ u) (xy : x ≠ y) (xy' : x ≠ y')
    (xy₁ : x' ≠ y) (xy₂ : x' ≠ y')
    (a : ¬ R.bits W u x y ∨ ¬ R.bits W u x y') (b : ¬ R.bits W u x' y ∨ ¬ R.bits W u x' y')
    (c : R.bits W u x y ∨ R.bits W u x' y) (d : R.bits W u x y' ∨ R.bits W u x' y') : False := by
  have hU : (insert u.1 W).card + 1 = k := by rw [card_insert_of_notMem u.2]; omega
  have v : ∀ {p q : {g // g ∉ W}}, p ≠ q → p.1 ≠ q.1 := fun h e => h (Subtype.ext e)
  obtain ⟨g, hg, h₁, h₂⟩ := R.one_slot hk hU (I := {x.1, x'.1}) (Z := {y.1, y'.1})
    (by simp [x.2, x'.2, (v xu).symm, (v xu').symm])
    (by simp [y.2, y'.2, (v yu).symm, (v yu').symm])
    (by simp [(v xy).symm, (v xy').symm, (v xy₁).symm, (v xy₂).symm]) ⟨x.1, by simp⟩
  simp only [mem_union, mem_insert, mem_singleton] at hg h₁ h₂
  unfold bits at a b c d
  rcases hg with (rfl | rfl) | (rfl | rfl)
  · exact a.elim (fun h => h (h₁ (Or.inl rfl) y (Or.inl rfl)))
      fun h => h (h₁ (Or.inl rfl) y' (Or.inr rfl))
  · exact b.elim (fun h => h (h₁ (Or.inr rfl) y (Or.inl rfl)))
      fun h => h (h₁ (Or.inr rfl) y' (Or.inr rfl))
  · exact c.elim (h₂ (Or.inl rfl) x (Or.inl rfl)) (h₂ (Or.inl rfl) x' (Or.inr rfl))
  · exact d.elim (h₂ (Or.inr rfl) x (Or.inl rfl)) (h₂ (Or.inr rfl) x' (Or.inr rfl))

theorem stable_pair (hk : k < Fintype.card G) (hW : W.card + 2 = k)
    (I Z : Finset {g // g ∉ W}) (IZ : Disjoint I Z) (two : 2 ≤ (I ∪ Z).card) :
    ∃ g ∈ I ∪ Z, ∃ h ∈ I ∪ Z, g ≠ h ∧
      (g ∈ I → ∀ y ∈ Z, y ≠ h → R.bits W h g y) ∧ (h ∈ I → ∀ y ∈ Z, y ≠ g → R.bits W g h y) ∧
      (g ∈ Z → ∀ x ∈ I, x ≠ h → ¬ R.bits W h x g) ∧
      (h ∈ Z → ∀ x ∈ I, x ≠ g → ¬ R.bits W g x h) := by
  let f : {g // g ∉ W} ↪ G := Function.Embedding.subtype _
  have dis : ∀ J : Finset {g // g ∉ W}, Disjoint (J.map f) W := by
    intro J
    refine disjoint_left.mpr fun x hx => ?_
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := mem_map.mp hx
    exact hy
  have m : ∀ (J : Finset {g // g ∉ W}) (x : {g // g ∉ W}), x.1 ∈ J.map f ↔ x ∈ J :=
    fun J x => mem_map' f
  obtain ⟨g', hg', h', hh', gh, c₁, c₂, c₃, c₄⟩ := R.two_slots hk hW (dis I) (dis Z)
    ((disjoint_map f).mpr IZ) (by rwa [← map_union, card_map])
  rw [← map_union] at hg' hh'
  obtain ⟨g, hg, rfl⟩ := mem_map.mp hg'
  obtain ⟨h, hh, rfl⟩ := mem_map.mp hh'
  have v : ∀ {p q : {g // g ∉ W}}, p ≠ q → p.1 ≠ q.1 := fun h e => h (Subtype.ext e)
  refine ⟨g, hg, h, hh, fun e => gh (by rw [e]), ?_, ?_, ?_, ?_⟩
  · exact fun gI y hy yh => c₁ ((m I g).mpr gI) y.1 ((m Z y).mpr hy) (v yh)
  · exact fun hI y hy yg => c₂ ((m I h).mpr hI) y.1 ((m Z y).mpr hy) (v yg)
  · exact fun gZ x hx xh => c₃ ((m Z g).mpr gZ) x.1 ((m I x).mpr hx) (v xh)
  · exact fun hZ x hx xg => c₄ ((m Z h).mpr hZ) x.1 ((m I x).mpr hx) (v xg)

theorem bits_e13 (hk : k < Fintype.card G) (hW : W.card + 2 = k) (x a b c : {g // g ∉ W})
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : ¬ R.bits W a x b ∨ ¬ R.bits W a x c) (q : ¬ R.bits W b x a ∨ ¬ R.bits W b x c)
    (r : ¬ R.bits W c x a ∨ ¬ R.bits W c x b) (i : R.bits W a x b ∨ R.bits W b x a)
    (j : R.bits W a x c ∨ R.bits W c x a) (l : R.bits W b x c ∨ R.bits W c x b) : False := by
  obtain ⟨g, hg, h, hh, gh, c₁, c₂, c₃, c₄⟩ := R.stable_pair hk hW {x} {a, b, c}
    (by simp [xa, xb, xc]) (by
      rw [singleton_union, card_insert_of_notMem (by simp [xa, xb, xc]),
        card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
      omega)
  simp only [mem_union, mem_singleton, mem_insert, forall_eq, forall_eq_or_imp] at hg hh c₁ c₂ c₃ c₄
  rcases hg with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
    simp_all [Ne.symm]

theorem bits_e31 (hk : k < Fintype.card G) (hW : W.card + 2 = k) (y a b c : {g // g ∉ W})
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : R.bits W a b y ∨ R.bits W a c y) (q : R.bits W b a y ∨ R.bits W b c y)
    (r : R.bits W c a y ∨ R.bits W c b y) (i : ¬ R.bits W a b y ∨ ¬ R.bits W b a y)
    (j : ¬ R.bits W a c y ∨ ¬ R.bits W c a y) (l : ¬ R.bits W b c y ∨ ¬ R.bits W c b y) :
    False := by
  obtain ⟨g, hg, h, hh, gh, c₁, c₂, c₃, c₄⟩ := R.stable_pair hk hW {a, b, c} {y}
    (by simp [ya, yb, yc]) (by
      rw [union_comm, singleton_union, card_insert_of_notMem (by simp [ya, yb, yc]),
        card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
      omega)
  simp only [mem_union, mem_singleton, mem_insert, forall_eq, forall_eq_or_imp] at hg hh c₁ c₂ c₃ c₄
  rcases hg with (rfl | rfl | rfl) | rfl <;> rcases hh with (rfl | rfl | rfl) | rfl <;>
    simp_all [Ne.symm]

theorem bits_e22 (hk : k < Fintype.card G) (hW : W.card + 2 = k) (x x' y y' : {g // g ∉ W})
    (xx : x ≠ x') (xy : x ≠ y) (xy' : x ≠ y') (xy₁ : x' ≠ y) (xy₂ : x' ≠ y') (yy : y ≠ y')
    (p : ¬ R.bits W x x' y ∨ ¬ R.bits W x x' y' ∨ ¬ R.bits W x' x y ∨ ¬ R.bits W x' x y')
    (q : R.bits W y x y' ∨ R.bits W y x' y' ∨ R.bits W y' x y ∨ R.bits W y' x' y)
    (i : ¬ R.bits W y x y' ∨ R.bits W x x' y) (j : ¬ R.bits W y' x y ∨ R.bits W x x' y')
    (l : ¬ R.bits W y x' y' ∨ R.bits W x' x y) (m : ¬ R.bits W y' x' y ∨ R.bits W x' x y') :
    False := by
  obtain ⟨g, hg, h, hh, gh, c₁, c₂, c₃, c₄⟩ := R.stable_pair hk hW {x, x'} {y, y'}
    (by simp [xy.symm, xy'.symm, xy₁.symm, xy₂.symm])
    ((card_pair xx).ge.trans (card_le_card subset_union_left))
  simp only [mem_union, mem_singleton, mem_insert, forall_eq, forall_eq_or_imp] at hg hh c₁ c₂ c₃ c₄
  rcases hg with (rfl | rfl) | (rfl | rfl) <;> rcases hh with (rfl | rfl) | (rfl | rfl) <;>
    simp_all [Ne.symm]

theorem bits_un1 (hk : k < Fintype.card G) (hW : W.card + 2 = k) (x a b c : {g // g ∉ W})
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : R.bits W c x a) (q : R.bits W c x b) (r : ¬ R.bits W a x b) (t : ¬ R.bits W b x a) :
    False := by
  have v : ∀ {p q : {g // g ∉ W}}, p ≠ q → p.1 ≠ q.1 := fun h e => h (Subtype.ext e)
  obtain ⟨x, hx⟩ := x
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨c, hc⟩ := c
  replace xa := v xa
  replace xb := v xb
  replace xc := v xc
  replace ab := v ab
  replace ac := v ac
  replace bc := v bc
  dsimp only at xa xb xc ab ac bc
  simp only [bits] at p q r t
  have cC : (insert x (insert c W)).card = k := by
    rw [card_insert_of_notMem (by simp [xc, hx]), card_insert_of_notMem hc]; omega
  have cD : (insert a (insert b W)).card = k := by
    rw [card_insert_of_notMem (by simp [ab, ha]), card_insert_of_notMem hb]; omega
  have cV : (insert a (insert b (insert c W))).card = k + 1 := by
    rw [card_insert_of_notMem (by simp [ab, ac, ha]), card_insert_of_notMem (by simp [bc, hb]),
      card_insert_of_notMem hc]
    omega
  have e₁ : (insert x (insert c W)).erase x = insert c W := erase_insert (by simp [xc, hx])
  have e₂ : (insert a (insert b W)).erase a = insert b W := erase_insert (by simp [ab, ha])
  have e₃ : (insert a (insert b W)).erase b = insert a W := by
    rw [insert_comm, erase_insert (by simp [ab.symm, hb])]
  have l := R.level hk (A := insert x W) (B := (insert a (insert b (insert c W)))ᶜ) cC cD
    (fun y hy hy' => by simp at hy hy' ⊢; tauto) (fun y hy => by simp at hy ⊢; tauto)
    (fun y hy hy' => by simp at hy hy' ⊢; grind) (fun y hy => by simp at hy ⊢; tauto)
    (fun y _ hyA hyB z hzC hzA hzB => by
      have : y = x := by simp at hyA hyB; tauto
      subst this
      have : z = a ∨ z = b := by simp at hzC hzB; tauto
      rw [e₁]
      rcases this with rfl | rfl
      · exact p
      · exact q)
    (fun y _ hyA hyB z hzD hzA hzB => by
      have : y = x := by simp at hyA hyB; tauto
      subst this
      have : z = a ∨ z = b := by simp at hzD hzA; tauto
      rcases this with rfl | rfl
      · rw [e₂]; exact t
      · rw [e₃]; exact r)
  have i₁ : insert x W ⊆ insert x (insert c W) ∩ insert x W :=
    subset_inter (insert_subset_insert _ (subset_insert _ _)) (subset_refl _)
  have i₂ : (insert a (insert b (insert c W)))ᶜ ⊆
      (insert a (insert b (insert c W)))ᶜ \ insert a (insert b W) := by
    intro y hy
    simp at hy ⊢
    tauto
  have i₃ : insert x W ∪ (insert a (insert b (insert c W)))ᶜ ⊆ {a, b, c}ᶜ := by
    intro y hy
    simp at hy ⊢
    grind
  have j₁ := card_le_card i₁
  have j₂ := card_le_card i₂
  have j₃ := card_le_card i₃
  have c₃ : ({a, b, c} : Finset G).card = 3 := by
    rw [card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
  have u₃ := card_le_univ ({a, b, c} : Finset G)
  have uV := card_le_univ (insert a (insert b (insert c W)))
  rw [card_insert_of_notMem hx] at j₁
  rw [card_compl, cV] at j₂
  rw [card_compl, c₃] at j₃
  omega

theorem bits_un3 (hk : k < Fintype.card G) (hW : W.card + 2 = k) (y a b c : {g // g ∉ W})
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : R.bits W a b y) (q : R.bits W b a y) (r : ¬ R.bits W c a y) (t : ¬ R.bits W c b y) :
    False := by
  have v : ∀ {p q : {g // g ∉ W}}, p ≠ q → p.1 ≠ q.1 := fun h e => h (Subtype.ext e)
  obtain ⟨y, hy⟩ := y
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨c, hc⟩ := c
  replace ya := v ya
  replace yb := v yb
  replace yc := v yc
  replace ab := v ab
  replace ac := v ac
  replace bc := v bc
  dsimp only at ya yb yc ab ac bc
  simp only [bits] at p q r t
  have cC : (insert a (insert b W)).card = k := by
    rw [card_insert_of_notMem (by simp [ab, ha]), card_insert_of_notMem hb]; omega
  have cD : (insert y (insert c W)).card = k := by
    rw [card_insert_of_notMem (by simp [yc, hy]), card_insert_of_notMem hc]; omega
  have cB : (insert y W).card + 1 = k := by rw [card_insert_of_notMem hy]; omega
  have e₁ : (insert a (insert b W)).erase a = insert b W := erase_insert (by simp [ab, ha])
  have e₂ : (insert a (insert b W)).erase b = insert a W := by
    rw [insert_comm, erase_insert (by simp [ab.symm, hb])]
  have e₃ : (insert y (insert c W)).erase y = insert c W := erase_insert (by simp [yc, hy])
  have l := R.level hk (A := insert a (insert b (insert c W))) (B := (insert y W)ᶜ) cC cD
    (fun z hz hz' => by simp at hz hz' ⊢; grind) (fun z hz => by simp at hz ⊢; tauto)
    (fun z hz hz' => by simp at hz hz' ⊢; grind) (fun z hz => by simp at hz ⊢; tauto)
    (fun z hzC hzA hzB t' ht hA hB => by
      have : t' = y := by simp at hA hB; tauto
      subst this
      have : z = a ∨ z = b := by simp at hzC hzB; tauto
      rcases this with rfl | rfl
      · rw [e₁]; exact q
      · rw [e₂]; exact p)
    (fun z hzD hzA hzB t' ht hA hB => by
      have : t' = y := by simp at hA hB; tauto
      subst this
      have : z = a ∨ z = b := by simp at hzA hzD; tauto
      rw [e₃]
      rcases this with rfl | rfl
      · exact r
      · exact t)
  have i₁ : insert a (insert b W) ⊆ insert a (insert b W) ∩ insert a (insert b (insert c W)) := by
    intro z hz
    simp at hz ⊢
    tauto
  have i₂ : ((insert y W)ᶜ).erase c ⊆ (insert y W)ᶜ \ insert y (insert c W) := by
    intro z hz
    simp at hz ⊢
    tauto
  have i₃ : insert a (insert b (insert c W)) ∪ (insert y W)ᶜ ⊆ {y}ᶜ := by
    intro z hz
    simp at hz ⊢
    grind
  have j₁ := card_le_card i₁
  have j₂ := card_le_card i₂
  have j₃ := card_le_card i₃
  have hc' : c ∈ (insert y W)ᶜ := by simp [yc.symm, hc]
  have uB := card_le_univ (insert y W)
  rw [cC] at j₁
  rw [card_erase_of_mem hc', card_compl] at j₂
  rw [card_compl, card_singleton] at j₃
  omega

def twoSlot (hk : k < Fintype.card G) (hW : W.card + 2 = k)
    (row : ∀ u, u ∉ W → R.NoRow (insert u W)) (col : ∀ u, u ∉ W → R.NoColumn (insert u W)) :
    TwoSlot {g // g ∉ W} none where
  β := R.bits W
  sad := fun u x x' y y' xu xu' yu yu' _ xy xy' xy₁ xy₂ _ a b c d =>
    R.bits_sad hk hW u x x' y y' xu xu' yu yu' xy xy' xy₁ xy₂ a b c d
  e13 := R.bits_e13 hk hW
  e31 := R.bits_e31 hk hW
  e22 := R.bits_e22 hk hW
  un1 := R.bits_un1 hk hW
  un3 := R.bits_un3 hk hW
  top := fun u => Or.inl (R.exists_top hk hW u (row u.1 u.2) (col u.1 u.2))

def twoSlotSink (hk : k < Fintype.card G) (hW : W.card + 2 = k) (s : {g // g ∉ W})
    (row : ∀ u, u ∉ W → ∀ x, x ∉ insert u W →
      (∀ y, y ∉ insert u W → y ≠ x → R.keeps (insert u W) x y) → x = s.1)
    (col : ∀ u, u ∉ W → R.NoColumn (insert u W)) : TwoSlot {g // g ∉ W} (some s) where
  β := R.bits W
  sad := fun u x x' y y' xu xu' yu yu' _ xy xy' xy₁ xy₂ _ a b c d =>
    R.bits_sad hk hW u x x' y y' xu xu' yu yu' xy xy' xy₁ xy₂ a b c d
  e13 := R.bits_e13 hk hW
  e31 := R.bits_e31 hk hW
  e22 := R.bits_e22 hk hW
  un1 := R.bits_un1 hk hW
  un3 := R.bits_un3 hk hW
  top := by
    intro u
    by_cases h : R.NoRow (insert u.1 W)
    · exact Or.inl (R.exists_top hk hW u h (col u.1 u.2))
    · right
      unfold NoRow at h
      push Not at h
      obtain ⟨x, hx, full⟩ := h
      obtain rfl := row u.1 u.2 x hx full
      have su : u ≠ s := fun e => hx (by rw [e]; exact mem_insert_self _ _)
      obtain ⟨z, hz, zs, beat⟩ := col u.1 u.2 _ hx
      rw [mem_insert, not_or] at hz
      refine ⟨s, rfl, su, fun y yu ys => full y.1 ?_ fun e => ys (Subtype.ext e), ⟨z, hz.2⟩,
        fun e => hz.1 (congrArg Subtype.val e), fun e => zs (congrArg Subtype.val e), beat⟩
      rw [mem_insert, not_or]
      exact ⟨fun e => yu (Subtype.ext e), y.2⟩

end QuotaRule

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k)

structure Cyc (U : Finset G) (a b c : G) : Prop where
  ha : a ∉ U
  hb : b ∉ U
  hc : c ∉ U
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a
  lab : ¬ R.keeps U a b
  lbc : ¬ R.keeps U b c
  lca : ¬ R.keeps U c a
  wba : R.keeps U b a
  wcb : R.keeps U c b
  wac : R.keeps U a c
  rest : ∀ y, y ∉ U → y ≠ a → y ≠ b → y ≠ c →
    (R.keeps U a y ∧ R.keeps U b y ∧ R.keeps U c y) ∧
      ¬ R.keeps U y a ∧ ¬ R.keeps U y b ∧ ¬ R.keeps U y c

variable {R} in

theorem Cyc.rot {U : Finset G} {a b c : G} (h : R.Cyc U a b c) : R.Cyc U b c a where
  ha := h.hb
  hb := h.hc
  hc := h.ha
  ab := h.bc
  bc := h.ca
  ca := h.ab
  lab := h.lbc
  lbc := h.lca
  lca := h.lab
  wba := h.wcb
  wcb := h.wac
  wac := h.wba
  rest := fun y hy yb yc ya => by
    have := h.rest y hy ya yb yc
    tauto

def InCyc (U : Finset G) (x : G) : Prop := ∃ b c, R.Cyc U x b c

theorem inTop_iff {W : Finset G} (u x : {g // g ∉ W}) :
    InTop (R.bits W) u x ↔ R.InCyc (insert u.1 W) x.1 := by
  have v : ∀ {p q : {g // g ∉ W}}, p ≠ q → p.1 ≠ q.1 := fun h e => h (Subtype.ext e)
  have nm : ∀ {p : {g // g ∉ W}}, p ≠ u → p.1 ∉ insert u.1 W := fun {p} h => by
    rw [mem_insert, not_or]
    exact ⟨v h, p.2⟩
  constructor
  · rintro ⟨b, c, h⟩
    refine ⟨b.1, c.1, ⟨nm h.ua, nm h.ub, nm h.uc, v h.ab, v h.bc, v h.ca, h.lab,
      h.lbc, h.lca, h.wba, h.wcb, h.wac, fun y hy ya yb yc => ?_⟩⟩
    rw [mem_insert, not_or] at hy
    have e : ∀ {z : {g // g ∉ W}}, y ≠ z.1 → (⟨y, hy.2⟩ : {g // g ∉ W}) ≠ z :=
      fun h e => h (congrArg Subtype.val e)
    exact ⟨⟨h.wa ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc),
      h.wb ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc), h.wc ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc)⟩,
      h.la ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc),
      h.lb ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc), h.lc ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc)⟩
  · rintro ⟨b, c, h⟩
    have hb := h.hb
    have hc := h.hc
    have ha := h.ha
    rw [mem_insert, not_or] at ha hb hc
    have r : ∀ y : {g // g ∉ W}, y ≠ u → y ≠ x → y ≠ ⟨b, hb.2⟩ → y ≠ ⟨c, hc.2⟩ → _ :=
      fun y yu yx yb yc => h.rest y.1 (nm yu) (v yx) (v yb) (v yc)
    exact ⟨⟨b, hb.2⟩, ⟨c, hc.2⟩,
      { ua := fun e => ha.1 (congrArg Subtype.val e)
        ub := fun e => hb.1 (congrArg Subtype.val e)
        uc := fun e => hc.1 (congrArg Subtype.val e)
        ab := fun e => h.ab (congrArg Subtype.val e)
        bc := fun e => h.bc (congrArg Subtype.val e)
        ca := fun e => h.ca (congrArg Subtype.val e)
        lab := h.lab, lbc := h.lbc, lca := h.lca, wba := h.wba, wcb := h.wcb, wac := h.wac
        wa := fun y a b c d => (r y a b c d).1.1
        wb := fun y a b c d => (r y a b c d).1.2.1
        wc := fun y a b c d => (r y a b c d).1.2.2
        la := fun y a b c d => (r y a b c d).2.1
        lb := fun y a b c d => (r y a b c d).2.2.1
        lc := fun y a b c d => (r y a b c d).2.2.2 }⟩

structure Open (P : Finset G) : Prop where
  row : ∀ U, P ⊆ U → U.card + 1 = k → R.NoRow U
  col : ∀ U, P ⊆ U → U.card + 1 = k → R.NoColumn U

section

variable {R} {P : Finset G} (hk : k < Fintype.card G) (o : R.Open P)

include o in

private theorem Open.lift {W : Finset G} (hP : P ⊆ W) (hW : W.card + 2 = k) :
    (∀ u, u ∉ W → R.NoRow (insert u W)) ∧ ∀ u, u ∉ W → R.NoColumn (insert u W) := by
  have c : ∀ u, u ∉ W → (insert u W).card + 1 = k := fun u hu => by
    rw [card_insert_of_notMem hu]
    omega
  exact ⟨fun u hu => o.row _ (hP.trans (subset_insert _ _)) (c u hu),
    fun u hu => o.col _ (hP.trans (subset_insert _ _)) (c u hu)⟩

include hk o in

theorem Open.exists_cyc {U : Finset G} (hP : P ⊆ U) (hU : U.card + 1 = k) :
    ∃ a b c, R.Cyc U a b c := by
  have ne : (Uᶜ : Finset G).Nonempty := by
    rw [← card_pos, card_compl]
    omega
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ca, lab, lbc, lca, wba, wcb, wac, rest⟩ :=
    exists_cycle ne (R.noCrossing hk hU)
      (fun x hx => by
        obtain ⟨y, hy, h⟩ := o.row U hP hU x (mem_compl.mp hx)
        exact ⟨y, mem_compl.mpr hy, h⟩)
      (fun y hy => by
        obtain ⟨x, hx, h⟩ := o.col U hP hU y (mem_compl.mp hy)
        exact ⟨x, mem_compl.mpr hx, h⟩)
  exact ⟨a, b, c, ⟨mem_compl.mp ha, mem_compl.mp hb, mem_compl.mp hc, ab, bc, ca, lab, lbc, lca,
    wba, wcb, wac, fun y hy => rest y (mem_compl.mpr hy)⟩⟩

include hk o in

theorem Open.step {W : Finset G} (hP : P ⊆ W) (hW : W.card + 2 = k) {u x t : G} (hu : u ∉ W)
    (hx : x ∉ W) (ht : t ∉ W) (ux : R.InCyc (insert u W) x) (xt : R.InCyc (insert x W) t)
    (xu : ¬ R.InCyc (insert x W) u) : R.InCyc (insert t W) x := by
  obtain ⟨r, c⟩ := o.lift hP hW
  exact (R.inTop_iff ⟨t, ht⟩ ⟨x, hx⟩).mp ((R.twoSlot hk hW r c).top_step
    (u := ⟨u, hu⟩) (x := ⟨x, hx⟩) (t := ⟨t, ht⟩) ((R.inTop_iff _ _).mpr ux)
    ((R.inTop_iff _ _).mpr xt) fun h => xu ((R.inTop_iff _ _).mp h))

include hk o in

theorem Open.disjoint {W : Finset G} (hP : P ⊆ W) (hW : W.card + 2 = k) {a b p : G} (ha : a ∉ W)
    (hb : b ∉ W) (ab : R.InCyc (insert a W) b) (ba : R.InCyc (insert b W) a)
    (ap : R.InCyc (insert a W) p) (bp : R.InCyc (insert b W) p) : False := by
  obtain ⟨r, c⟩ := o.lift hP hW
  have hp : p ∉ W := by
    obtain ⟨_, _, h⟩ := ap
    exact fun hp => h.ha (mem_insert_of_mem hp)
  exact (R.twoSlot hk hW r c).tops_disjoint (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (p := ⟨p, hp⟩)
    ((R.inTop_iff _ _).mpr ab) ((R.inTop_iff _ _).mpr ba) ((R.inTop_iff _ _).mpr ap)
    ((R.inTop_iff _ _).mpr bp)

include hk o in

theorem Open.replace {W : Finset G} (hP : P ⊆ W) (hW : W.card + 2 = k) {x y t : G} (hx : x ∉ W)
    (hy : y ∉ W) (xy : R.InCyc (insert x W) y) (yx : R.InCyc (insert y W) x)
    (yt : R.InCyc (insert y W) t) (tx : t ≠ x) : R.InCyc (insert t W) y := by
  obtain ⟨r, c⟩ := o.lift hP hW
  have ht : t ∉ W := by
    obtain ⟨_, _, h⟩ := yt
    exact fun ht => h.ha (mem_insert_of_mem ht)
  exact (R.inTop_iff ⟨t, ht⟩ ⟨y, hy⟩).mp ((R.twoSlot hk hW r c).top_replace
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (o := ⟨t, ht⟩) ((R.inTop_iff _ _).mpr xy)
    ((R.inTop_iff _ _).mpr yx) ((R.inTop_iff _ _).mpr yt) fun e => tx (congrArg Subtype.val e))

theorem Open.mono {P' : Finset G} (o : R.Open P) (sub : P ⊆ P') : R.Open P' :=
  ⟨fun U hU => o.row U (sub.trans hU), fun U hU => o.col U (sub.trans hU)⟩

variable (R) (P) in

private noncomputable def crit (K : Finset G) : Finset G :=
  open Classical in (K \ P).filter fun g => R.InCyc (K.erase g) g

private theorem mem_crit {K : Finset G} {g : G} :
    g ∈ crit R P K ↔ (g ∈ K ∧ g ∉ P) ∧ R.InCyc (K.erase g) g := by
  simp [crit]

include hk o in

theorem Open.exists_critical (hP : P.card ≤ k) :
    ∃ K : Finset G, P ⊆ K ∧ K.card = k ∧ ∀ g ∈ K, g ∉ P → R.InCyc (K.erase g) g := by
  classical
  obtain ⟨K₀, hK₀, cK₀⟩ := exists_superset_card_eq hP hk.le
  obtain ⟨K, hK, hmax⟩ := exists_max_image (univ.filter fun K : Finset G => P ⊆ K ∧ K.card = k)
    (fun K => (crit R P K).card) ⟨K₀, by simp [hK₀, cK₀]⟩
  obtain ⟨PK, cK⟩ : P ⊆ K ∧ K.card = k := by simpa using hK
  refine ⟨K, PK, cK, fun g gK gP => ?_⟩
  by_contra ng
  have cg := card_erase_add_one gK
  have Pg : P ⊆ K.erase g := fun x hx => mem_erase.mpr ⟨fun e => gP (e ▸ hx), PK hx⟩
  obtain ⟨b, c, d, hb⟩ := o.exists_cyc hk Pg (by omega)
  have bg : b ≠ g := by rintro rfl; exact ng ⟨c, d, hb⟩
  have bK : b ∉ K := fun h => hb.ha (mem_erase.mpr ⟨bg, h⟩)
  have cK' : (insert b (K.erase g)).card = k := by rw [card_insert_of_notMem hb.ha]; omega
  have more : insert b (crit R P K) ⊆ crit R P (insert b (K.erase g)) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · refine mem_crit.mpr ⟨⟨mem_insert_self _ _, fun h => bK (PK h)⟩, ?_⟩
      rw [erase_insert hb.ha]
      exact ⟨c, d, hb⟩
    · obtain ⟨⟨xK, xP⟩, hx⟩ := mem_crit.mp hx
      have xg : x ≠ g := by rintro rfl; exact ng hx
      have xb : x ≠ b := by rintro rfl; exact bK xK
      refine mem_crit.mpr ⟨⟨mem_insert_of_mem (mem_erase.mpr ⟨xg, xK⟩), xP⟩, ?_⟩
      have e₁ : insert g ((K.erase g).erase x) = K.erase x := by
        rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨xg.symm, gK⟩)]
      have e₂ : insert x ((K.erase g).erase x) = K.erase g :=
        insert_erase (mem_erase.mpr ⟨xg, xK⟩)
      have e₃ : insert b ((K.erase g).erase x) = (insert b (K.erase g)).erase x :=
        (erase_insert_of_ne xb.symm).symm
      have cx := card_erase_add_one (mem_erase.mpr ⟨xg, xK⟩ : x ∈ K.erase g)
      rw [← e₃]
      refine o.step hk (u := g) (fun y hy => mem_erase.mpr ⟨by rintro rfl; exact xP hy, Pg hy⟩)
        (by omega) (by simp) (by simp) (fun h => hb.ha (mem_of_mem_erase h)) ?_ ?_ ?_
      · rwa [e₁]
      · rw [e₂]
        exact ⟨c, d, hb⟩
      · rwa [e₂]
  have l := card_le_card more
  rw [card_insert_of_notMem fun h => bK (mem_crit.mp h).1.1] at l
  have := hmax (insert b (K.erase g))
    (by simp [cK', Pg.trans (subset_insert _ _)])
  omega

include hk o in

theorem Open.three_mul_le (hP : P.card ≤ k) : 3 * (k - P.card) + P.card ≤ Fintype.card G := by
  classical
  obtain ⟨K, PK, cK, hK⟩ := o.exists_critical hk hP
  let C : G → Finset G := fun g => univ.filter fun x => R.InCyc (K.erase g) x
  have mC : ∀ g x, x ∈ C g ↔ R.InCyc (K.erase g) x := fun g x => by simp [C]
  have three : ∀ g ∈ K \ P, 3 ≤ (C g).card := by
    intro g hg
    obtain ⟨gK, gP⟩ := mem_sdiff.mp hg
    obtain ⟨b, c, h⟩ := hK g gK gP
    have : ({g, b, c} : Finset G) ⊆ C g := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (mC _ _).mpr ⟨_, _, h⟩
      · exact (mC _ _).mpr ⟨_, _, h.rot⟩
      · exact (mC _ _).mpr ⟨_, _, h.rot.rot⟩
    have c₃ : ({g, b, c} : Finset G).card = 3 := by
      rw [card_insert_of_notMem (by simp [h.ab, h.ca.symm]), card_pair h.bc]
    exact c₃ ▸ card_le_card this
  have dis : ((K \ P : Finset G) : Set G).PairwiseDisjoint C := by
    intro g hg g' hg' ne
    obtain ⟨gK, gP⟩ := mem_sdiff.mp (mem_coe.mp hg)
    obtain ⟨gK', gP'⟩ := mem_sdiff.mp (mem_coe.mp hg')
    refine disjoint_left.mpr fun x hx hx' => ?_
    rw [mC] at hx hx'
    have e₁ : insert g' ((K.erase g).erase g') = K.erase g :=
      insert_erase (mem_erase.mpr ⟨ne.symm, gK'⟩)
    have e₂ : insert g ((K.erase g).erase g') = K.erase g' := by
      rw [erase_right_comm]
      exact insert_erase (mem_erase.mpr ⟨ne, gK⟩)
    have c₁ := card_erase_add_one gK
    have c₂ := card_erase_add_one (mem_erase.mpr ⟨ne.symm, gK'⟩ : g' ∈ K.erase g)
    exact o.disjoint hk (W := (K.erase g).erase g') (a := g') (b := g) (p := x)
      (fun y hy => mem_erase.mpr ⟨by rintro rfl; exact gP' hy,
        mem_erase.mpr ⟨by rintro rfl; exact gP hy, PK hy⟩⟩)
      (by omega) (by simp) (by simp) (by rw [e₁]; exact hK g gK gP)
      (by rw [e₂]; exact hK g' gK' gP')
      (by rwa [e₁]) (by rwa [e₂])
  have out : Disjoint ((K \ P).biUnion C) P := by
    refine disjoint_left.mpr fun x hx xP => ?_
    obtain ⟨g, hg, hx⟩ := mem_biUnion.mp hx
    obtain ⟨_, _, h⟩ := (mC _ _).mp hx
    exact h.ha (mem_erase.mpr ⟨fun e => (mem_sdiff.mp hg).2 (e ▸ xP), PK xP⟩)
  have l₁ : (K \ P).card * 3 ≤ ((K \ P).biUnion C).card := by
    rw [card_biUnion dis, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ three
  have l₂ := card_le_univ ((K \ P).biUnion C ∪ P)
  rw [card_union_of_disjoint out] at l₂
  have l₃ := card_sdiff_add_card_eq_card PK
  omega

end

end QuotaRule

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k)

def Bounded (d : ℕ) : Prop := ∀ H : Finset G, H.card = d + 1 → ¬ H ⊆ R.S H H

def dual (_ : k ≤ Fintype.card G) : QuotaRule G k where
  S A B := R.S Bᶜ Aᶜ
  card_S A B := R.card_S _ _
  mem_S A B h₁ h₂ x hA hB := by
    have e₁ : Bᶜ \ Aᶜ = A \ B := by ext z; simp [and_comm]
    have e₂ : Aᶜ \ Bᶜ = B \ A := by ext z; simp [and_comm]
    exact R.mem_S _ _ (by rwa [e₁]) (by rwa [e₂]) x (mem_compl.mpr hB) (by simpa using hA)
  not_mem_S A B h₁ h₂ x hB hA := by
    have e₁ : Bᶜ \ Aᶜ = A \ B := by ext z; simp [and_comm]
    have e₂ : Aᶜ \ Bᶜ = B \ A := by ext z; simp [and_comm]
    exact R.not_mem_S _ _ (by rwa [e₁]) (by rwa [e₂]) x (mem_compl.mpr hA) (by simpa using hB)
  truthful₀ A A' B := by
    have key : ∀ X : Finset G, X.card = k → (X ∩ A).card + Fintype.card G =
        (Aᶜ \ X).card + A.card + k := by
      intro X hX
      have e : Aᶜ \ X = (A ∪ X)ᶜ := by ext z; simp
      have u := card_union_add_card_inter A X
      have b := card_le_univ (A ∪ X)
      rw [e, card_compl, inter_comm]
      omega
    have t := R.truthful₁ Bᶜ Aᶜ A'ᶜ
    have a := key _ (R.card_S Bᶜ A'ᶜ)
    have b := key _ (R.card_S Bᶜ Aᶜ)
    omega
  truthful₁ A B B' := by
    have key : ∀ X : Finset G, X.card = k → (B \ X).card + k = (X ∩ Bᶜ).card + B.card := by
      intro X hX
      have e : X ∩ Bᶜ = X \ B := by ext z; simp
      have u := card_sdiff_add_card B X
      have v := card_sdiff_add_card X B
      rw [union_comm] at v
      rw [e]
      omega
    have t := R.truthful₀ Bᶜ B'ᶜ Aᶜ
    have a := key _ (R.card_S B'ᶜ Aᶜ)
    have b := key _ (R.card_S Bᶜ Aᶜ)
    omega

def secured (P : Finset G) : Finset G := univ.filter fun y => y ∉ P ∧ y ∈ R.S (insert y P) {y}

theorem mem_secured {P : Finset G} {y : G} :
    y ∈ R.secured P ↔ y ∉ P ∧ y ∈ R.S (insert y P) {y} := by simp [secured]

theorem all_of_secured {P : Finset G} (hP : P.card ≤ k) (hk : k ≤ Fintype.card G) {y : G}
    (h : y ∈ R.secured P) : insert y P ⊆ R.S (insert y P) {y} := by
  obtain ⟨yP, h⟩ := R.mem_secured.mp h
  have e₁ : insert y P \ {y} = P := by
    ext z
    simp only [mem_sdiff, mem_insert, mem_singleton]
    constructor
    · tauto
    · exact fun hz => ⟨Or.inr hz, fun e => yP (e ▸ hz)⟩
  have e₂ : ({y} : Finset G) \ insert y P = ∅ := by simp
  refine insert_subset h fun z hz => R.mem_S _ _ (by rwa [e₁]) (by rw [e₂]; simpa using hk) z
    (mem_insert_of_mem hz) ?_
  simp only [mem_singleton]
  rintro rfl
  exact yP hz

theorem secured_anti {P P' : Finset G} (sub : P ⊆ P') (hP : P'.card ≤ k)
    (hk : k ≤ Fintype.card G) : R.secured P' ⊆ R.secured P \ P' := by
  intro y hy
  have all := R.all_of_secured hP hk hy
  have yP := (R.mem_secured.mp hy).1
  refine mem_sdiff.mpr ⟨R.mem_secured.mpr ⟨fun h => yP (sub h), ?_⟩, yP⟩
  have t₀ := R.truthful₀ (insert y P) (insert y P') {y}
  rw [inter_eq_right.mpr ((insert_subset_insert _ sub).trans all)] at t₀
  exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right t₀) (mem_insert_self _ _)

section

variable {R} {d : ℕ} (b : R.Bounded d) (hk : k ≤ Fintype.card G)

include b hk

theorem Bounded.exists_not_secured {P H : Finset G} (hP : P.card + d ≤ k) (hH : H.card = d + 1) :
    ∃ y ∈ H, y ∉ R.secured (P ∪ H.erase y) := by
  by_contra! h
  have hA : ∀ y ∈ H, insert y (P ∪ H.erase y) = P ∪ H := by
    intro y hy
    rw [← union_insert, insert_erase hy]
  have get : H ⊆ R.S (P ∪ H) H := by
    intro y hy
    have c : (P ∪ H.erase y).card ≤ k := by
      have := card_union_le P (H.erase y)
      rw [card_erase_of_mem hy, hH] at this
      omega
    have all := R.all_of_secured c hk (h y hy)
    rw [hA y hy] at all
    have t := R.truthful₁ (P ∪ H) {y} H
    have e : ({y} : Finset G) \ R.S (P ∪ H) {y} = ∅ := by
      simpa using all (mem_union_right _ hy)
    rw [e, card_empty, Nat.le_zero, card_eq_zero, sdiff_eq_empty_iff_subset,
      singleton_subset_iff] at t
    exact t
  have t := R.truthful₀ H (P ∪ H) H
  rw [inter_eq_right.mpr get] at t
  exact b H hH (inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right t))

theorem Bounded.shrink {P : Finset G} (hP : P.card + d ≤ k) (hd : d ≤ (R.secured P).card) :
    ∃ D ⊆ R.secured P, D.card = d ∧
      (d + 1) * (R.secured (P ∪ D)).card ≤ d * ((R.secured P).card - d) := by
  set Q := R.secured P with hQ
  by_contra! h
  let F := (powersetCard d Q).sigma fun D => (Q \ D) \ R.secured (P ∪ D)
  have pick : ∀ H ∈ powersetCard (d + 1) Q, ∃ y ∈ H, y ∉ R.secured (P ∪ H.erase y) := fun H hH =>
    b.exists_not_secured hk hP (mem_powersetCard.mp hH).2
  have : Nonempty G := by
    obtain ⟨D, sub, c⟩ := exists_subset_card_eq hd
    have pos : 0 < (R.secured (P ∪ D)).card := by
      by_contra! z
      have := h D sub c
      rw [Nat.le_zero.mp z] at this
      omega
    obtain ⟨y, _⟩ := card_pos.mp pos
    exact ⟨y⟩
  choose! g hg hg' using pick
  have inj : (powersetCard (d + 1) Q).card ≤ F.card := by
    refine card_le_card_of_injOn (fun H => ⟨H.erase (g H), g H⟩) ?_ ?_
    · intro H hH
      have hH := mem_coe.mp hH
      obtain ⟨sub, c⟩ := mem_powersetCard.mp hH
      refine mem_coe.mpr (mem_sigma.mpr ⟨mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans sub, by rw [card_erase_of_mem (hg H hH), c]; rfl⟩, ?_⟩)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sub (hg H hH), notMem_erase _ _⟩, hg' H hH⟩
    · intro H hH H' hH' e
      simp only [Sigma.mk.injEq, heq_eq_eq] at e
      rw [← insert_erase (hg H (mem_coe.mp hH)), e.1, e.2,
        insert_erase (hg H' (mem_coe.mp hH'))]
  have small : ∀ D ∈ powersetCard d Q,
      (d + 1) * ((Q \ D) \ R.secured (P ∪ D)).card + 1 ≤ Q.card - d := by
    intro D hD
    obtain ⟨sub, c⟩ := mem_powersetCard.mp hD
    have cP : (P ∪ D).card ≤ k := (card_union_le P D).trans (by omega)
    have s : R.secured (P ∪ D) ⊆ Q \ D := by
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := mem_sdiff.mp (R.secured_anti subset_union_left cP hk hy)
      exact mem_sdiff.mpr ⟨hy₁, fun h => hy₂ (mem_union_right _ h)⟩
    have c₁ := card_sdiff_add_card_eq_card s
    have c₂ := card_sdiff_add_card_eq_card sub
    have := h D sub c
    rw [c] at c₂
    have e : (Q \ D).card = Q.card - d := by omega
    rw [e] at c₁
    have m₁ : (d + 1) * ((Q \ D) \ R.secured (P ∪ D)).card +
        (d + 1) * (R.secured (P ∪ D)).card = (d + 1) * (Q.card - d) := by
      rw [← Nat.mul_add, c₁]
    have m₂ : (d + 1) * (Q.card - d) = d * (Q.card - d) + (Q.card - d) := by ring
    omega
  have total : (d + 1) * F.card + Q.card.choose d ≤ Q.card.choose d * (Q.card - d) := by
    have := sum_le_card_nsmul (powersetCard d Q)
      (fun D => (d + 1) * ((Q \ D) \ R.secured (P ∪ D)).card + 1) _ small
    rw [sum_add_distrib, ← mul_sum, sum_const, card_powersetCard, smul_eq_mul, smul_eq_mul,
      mul_one, ← card_sigma] at this
    exact this
  rw [card_powersetCard] at inj
  have ch := Nat.choose_succ_right_eq Q.card d
  have pos := Nat.choose_pos hd
  have := Nat.mul_le_mul_left (d + 1) inj
  rw [Nat.mul_comm (d + 1) (Q.card.choose (d + 1)), ch] at this
  omega

end

theorem noRow_of_unsecured (hk : k < Fintype.card G) {P U : Finset G} (hP : P ⊆ U)
    (hU : U.card + 1 = k) (e : R.secured P = ∅) : R.NoRow U := by
  intro x xU
  by_contra! full
  have cx : (insert x U).card = k := by rw [card_insert_of_notMem xU]; omega
  have a := R.card_le_of_kept hk (A := insert x U) (B := {x}) cx (fun z hz _ => hz)
    (fun z hz => Or.inl hz) (fun z _ _ hz y hy _ _ => by
      rw [mem_singleton] at hz
      subst hz
      rw [erase_insert xU]
      rw [mem_insert, not_or] at hy
      exact full y hy.2 hy.1)
  rw [inter_self] at a
  have s₁ := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right a)
  have : x ∈ R.secured U := R.mem_secured.mpr ⟨xU, s₁ (mem_insert_self _ _)⟩
  have := (mem_sdiff.mp (R.secured_anti hP (by omega) hk.le this)).1
  simp [e] at this

theorem dual_keeps (hk : k < Fintype.card G) {U : Finset G} (hU : U.card + 1 = k) {x y : G}
    (hx : x ∉ U) (hy : y ∉ U) (xy : x ≠ y) :
    (R.dual hk.le).keeps U x y ↔ ¬ R.keeps U y x := by
  rw [R.not_keeps_iff hU hk hy hx xy.symm, keeps_iff _ hU hk hx hy xy]
  change R.S (insert y U)ᶜᶜ (insert x U)ᶜ = insert x U ↔ _
  rw [compl_compl]

theorem noColumn_of_dual (hk : k < Fintype.card G) {U : Finset G} (hU : U.card + 1 = k)
    (h : (R.dual hk.le).NoRow U) : R.NoColumn U := by
  intro y hy
  obtain ⟨x, hx, xy, h⟩ := h y hy
  rw [R.dual_keeps hk hU hy hx xy.symm, not_not] at h
  exact ⟨x, hx, xy, h⟩

end QuotaRule

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k)

structure Sole (P : Finset G) (s : G) : Prop where
  hs : s ∉ P
  row : ∀ U, P ⊆ U → U.card + 1 = k → ∀ x, x ∉ U → (∀ y, y ∉ U → y ≠ x → R.keeps U x y) → x = s
  col : ∀ U, P ⊆ U → U.card + 1 = k → R.NoColumn U

variable {R}

theorem Cyc.inCyc_iff {U : Finset G} {a b c : G} (h : R.Cyc U a b c) (x : G) :
    R.InCyc U x ↔ x = a ∨ x = b ∨ x = c := by
  constructor
  · rintro ⟨y, z, t⟩
    by_contra! hx
    obtain ⟨xa, xb, xc⟩ := hx
    have key : ∀ d, d ∉ U → d ≠ x → R.keeps U d x → ¬ R.keeps U x d → d = y := by
      intro d du dx w l
      by_contra dy
      by_cases dz : d = z
      · subst d
        exact l t.wac
      · exact (t.rest d du dx dy dz).2.1 w
    have r := h.rest x t.ha xa xb xc
    exact h.ab ((key a h.ha (Ne.symm xa) r.1.1 r.2.1).trans
      (key b h.hb (Ne.symm xb) r.1.2.1 r.2.2.1).symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, _, h⟩
    · exact ⟨_, _, h.rot⟩
    · exact ⟨_, _, h.rot.rot⟩

theorem InCyc.notMem {U : Finset G} {x : G} (h : R.InCyc U x) : x ∉ U := by
  obtain ⟨_, _, h⟩ := h
  exact h.ha

section Windows

variable {P W : Finset G} {s : G} (hk : k < Fintype.card G) (h : R.Sole P s) (hP : P ⊆ W)
  (hW : W.card + 2 = k) (sW : s ∉ W)

include h hP hW in

private theorem Sole.window : (∀ u, u ∉ W → ∀ x, x ∉ insert u W →
      (∀ y, y ∉ insert u W → y ≠ x → R.keeps (insert u W) x y) → x = s) ∧
    ∀ u, u ∉ W → R.NoColumn (insert u W) := by
  have c : ∀ u, u ∉ W → (insert u W).card + 1 = k := fun u hu => by
    rw [card_insert_of_notMem hu]
    omega
  exact ⟨fun u hu => h.row _ (hP.trans (subset_insert _ _)) (c u hu),
    fun u hu => h.col _ (hP.trans (subset_insert _ _)) (c u hu)⟩

include hk h hP hW sW

theorem Sole.disjoint {a b p : G} (ha : a ∉ W) (hb : b ∉ W) (as : a ≠ s) (bs : b ≠ s)
    (ab : R.InCyc (insert a W) b) (ba : R.InCyc (insert b W) a) (ap : R.InCyc (insert a W) p)
    (bp : R.InCyc (insert b W) p) : False := by
  obtain ⟨r, c⟩ := h.window hP hW
  have hp : p ∉ W := fun hp => ap.notMem (mem_insert_of_mem hp)
  exact (R.twoSlotSink hk hW ⟨s, sW⟩ r c).tops_disjoint_of_ne (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (p := ⟨p, hp⟩) (fun e => as (congrArg Subtype.val e)) (fun e => bs (congrArg Subtype.val e))
    ((R.inTop_iff _ _).mpr ab) ((R.inTop_iff _ _).mpr ba) ((R.inTop_iff _ _).mpr ap)
    ((R.inTop_iff _ _).mpr bp)

theorem Sole.step {x t : G} (hx : x ∉ W) (sx : R.InCyc (insert s W) x)
    (xt : R.InCyc (insert x W) t) (xs : ¬ R.InCyc (insert x W) s) : R.InCyc (insert t W) x := by
  obtain ⟨r, c⟩ := h.window hP hW
  have ht : t ∉ W := fun ht => xt.notMem (mem_insert_of_mem ht)
  exact (R.inTop_iff ⟨t, ht⟩ ⟨x, hx⟩).mp ((R.twoSlotSink hk hW ⟨s, sW⟩ r c).top_step_exceptional
    (x := ⟨x, hx⟩) (t := ⟨t, ht⟩) ((R.inTop_iff _ _).mpr sx) ((R.inTop_iff _ _).mpr xt)
    fun e => xs ((R.inTop_iff _ _).mp e))

theorem Sole.no_shared {x t : G} (hx : x ∉ W) (sx : R.InCyc (insert s W) x)
    (st : R.InCyc (insert s W) t) (xt : R.InCyc (insert x W) t)
    (top : ∃ a, R.InCyc (insert t W) a) : False := by
  obtain ⟨r, c⟩ := h.window hP hW
  obtain ⟨a, ta⟩ := top
  have ht : t ∉ W := fun ht => xt.notMem (mem_insert_of_mem ht)
  have ha : a ∉ W := fun ha => ta.notMem (mem_insert_of_mem ha)
  exact (R.twoSlotSink hk hW ⟨s, sW⟩ r c).no_shared (h := ⟨x, hx⟩) (o := ⟨t, ht⟩)
    ((R.inTop_iff _ _).mpr sx) ((R.inTop_iff _ _).mpr st) ((R.inTop_iff _ _).mpr xt)
    ((R.inTop_iff ⟨t, ht⟩ ⟨a, ha⟩).mpr ta).exists_isTop

theorem Sole.no_single {x y z w : G} (hx : x ∉ W) (xs : R.InCyc (insert x W) s)
    (xy : R.InCyc (insert x W) y) (xz : R.InCyc (insert x W) z) (sx : R.InCyc (insert s W) x)
    (sy : R.InCyc (insert s W) y) (sw : R.InCyc (insert s W) w) (yz : y ≠ z) (yw : y ≠ w)
    (zw : z ≠ w) (zs : z ≠ s) (wx : w ≠ x) : False := by
  obtain ⟨r, c⟩ := h.window hP hW
  have hy : y ∉ W := fun q => xy.notMem (mem_insert_of_mem q)
  have hz : z ∉ W := fun q => xz.notMem (mem_insert_of_mem q)
  have hw : w ∉ W := fun q => sw.notMem (mem_insert_of_mem q)
  have v : ∀ {a b : G} {ha : a ∉ W} {hb : b ∉ W}, a ≠ b →
      (⟨a, ha⟩ : {g // g ∉ W}) ≠ ⟨b, hb⟩ := fun ne e => ne (congrArg Subtype.val e)
  exact (R.twoSlotSink hk hW ⟨s, sW⟩ r c).no_single (h := ⟨x, hx⟩) (y := ⟨y, hy⟩) (z := ⟨z, hz⟩)
    (w := ⟨w, hw⟩) ((R.inTop_iff _ _).mpr xs) ((R.inTop_iff _ _).mpr xy)
    ((R.inTop_iff _ _).mpr xz) ((R.inTop_iff _ _).mpr sx) ((R.inTop_iff _ _).mpr sy)
    ((R.inTop_iff _ _).mpr sw) (v yz) (v yw) (v zw) (v zs) (v wx)

end Windows

omit [Fintype G] in

private theorem erase_pair {K : Finset G} {x y : G} (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) :
    insert x ((K.erase x).erase y) = K.erase y ∧ insert y ((K.erase x).erase y) = K.erase x ∧
      ((K.erase x).erase y).card + 2 = K.card ∧ x ∉ (K.erase x).erase y ∧
        y ∉ (K.erase x).erase y := by
  have hy' : y ∈ K.erase x := mem_erase.mpr ⟨ne.symm, hy⟩
  refine ⟨?_, insert_erase hy', ?_, by simp, by simp⟩
  · rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨ne, hx⟩)]
  · have := card_erase_add_one hx
    have := card_erase_add_one hy'
    omega

omit [Fintype G] in

private theorem erase_swap {K : Finset G} {x y t : G} (ne : t ≠ y) :
    (insert t (K.erase x)).erase y = insert t ((K.erase x).erase y) :=
  erase_insert_of_ne ne

private noncomputable def tops (R : QuotaRule G k) (K X : Finset G) : Finset G :=
  open Classical in X.biUnion fun x => univ.filter fun p => R.InCyc (K.erase x) p

private theorem mem_tops {K X : Finset G} {p : G} :
    p ∈ tops R K X ↔ ∃ x ∈ X, R.InCyc (K.erase x) p := by simp [tops]

private theorem card_tops {K X : Finset G} (cr : ∀ x ∈ X, R.InCyc (K.erase x) x)
    (dis : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ p, R.InCyc (K.erase x) p → R.InCyc (K.erase y) p → False) :
    3 * X.card ≤ (tops R K X).card := by
  classical
  have pw : (X : Set G).PairwiseDisjoint fun x => univ.filter fun p => R.InCyc (K.erase x) p := by
    intro x hx y hy ne
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact dis x (mem_coe.mp hx) y (mem_coe.mp hy) ne p (by simpa using hp) (by simpa using hp')
  unfold tops
  rw [card_biUnion pw, Nat.mul_comm, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun x hx => ?_
  obtain ⟨b, c, h⟩ := cr x hx
  have c₃ : ({x, b, c} : Finset G).card = 3 := by
    rw [card_insert_of_notMem (by simp [h.ab, h.ca.symm]), card_pair h.bc]
  rw [← c₃]
  refine card_le_card fun p hp => ?_
  simp only [mem_insert, mem_singleton] at hp
  simpa using (h.inCyc_iff p).mpr hp

private theorem notMem_tops {K X : Finset G} {p : G} (hp : p ∈ K) (pX : p ∉ X) :
    p ∉ tops R K X := by
  rw [mem_tops]
  rintro ⟨x, hx, h⟩
  exact h.notMem (mem_erase.mpr ⟨fun e => pX (e ▸ hx), hp⟩)

section Main

variable {P : Finset G} {s : G} {Ω : Finset G} {σ : ℕ} (hk : k < Fintype.card G)
  (h : R.Sole P s) (hΩ : ∀ x ∈ Ω, x ∉ P ∧ R.Open (insert x P))
  (count : Fintype.card G + 2 ≤ 3 * (k - P.card) + P.card + σ) (hσ : σ ≤ 1)

private def Crit (R : QuotaRule G k) (K : Finset G) (x : G) : Prop := R.InCyc (K.erase x) x

include hk hΩ in

private theorem swap_crit {K : Finset G} (PK : P ⊆ K) (cK : K.card = k) {w x y t : G} (hw : w ∈ Ω)
    (wK : w ∈ K) (wx : w ≠ x) (wy : w ≠ y) (hx : x ∈ K) (xP : x ∉ P) (hy : y ∈ K) (yP : y ∉ P)
    (xy : x ≠ y) (cx : Crit R K x) (cy : Crit R K y) (ht : R.InCyc (K.erase x) t) (tx : t ≠ x) :
    Crit R (insert t (K.erase x)) y := by
  obtain ⟨e₁, e₂, c, n₁, n₂⟩ := erase_pair hx hy xy
  have ty : t ≠ y := by
    rintro rfl
    exact ht.notMem (mem_erase.mpr ⟨tx, hy⟩)
  have sub : insert w P ⊆ (K.erase x).erase y := by
    refine insert_subset (by simp [wx, wy, wK]) fun p hp => ?_
    exact mem_erase.mpr ⟨fun e => yP (e ▸ hp), mem_erase.mpr ⟨fun e => xP (e ▸ hp), PK hp⟩⟩
  unfold Crit at *
  rw [erase_swap ty]
  refine (hΩ w hw).2.replace hk sub (by omega) n₁ n₂ ?_ ?_ ?_ tx
  · rwa [e₁]
  · rwa [e₂]
  · rwa [e₂]

include hk hΩ in

private theorem disjoint_crit {K : Finset G} (PK : P ⊆ K) (cK : K.card = k) {w x y p : G}
    (hw : w ∈ Ω) (wK : w ∈ K) (wx : w ≠ x) (wy : w ≠ y) (hx : x ∈ K) (xP : x ∉ P) (hy : y ∈ K)
    (yP : y ∉ P) (xy : x ≠ y) (cx : Crit R K x) (cy : Crit R K y)
    (px : R.InCyc (K.erase x) p) (py : R.InCyc (K.erase y) p) : False := by
  obtain ⟨e₁, e₂, c, n₁, n₂⟩ := erase_pair hx hy xy
  have sub : insert w P ⊆ (K.erase x).erase y := by
    refine insert_subset (by simp [wx, wy, wK]) fun p hp => ?_
    exact mem_erase.mpr ⟨fun e => yP (e ▸ hp), mem_erase.mpr ⟨fun e => xP (e ▸ hp), PK hp⟩⟩
  unfold Crit at *
  exact (hΩ w hw).2.disjoint hk sub (by omega) (a := x) (b := y) (p := p) n₁ n₂ (by rwa [e₁])
    (by rwa [e₂]) (by rwa [e₁]) (by rwa [e₂])

include count hσ in

private theorem no_room {K : Finset G} (PK : P ⊆ K) (cK : K.card = k)
    (cr : ∀ x ∈ K, x ∉ P → Crit R K x)
    (dis : ∀ x ∈ K, x ∉ P → ∀ y ∈ K, y ∉ P → x ≠ y → ∀ p, R.InCyc (K.erase x) p →
      R.InCyc (K.erase y) p → False) : False := by
  have a := card_tops (R := R) (K := K) (X := K \ P)
    (fun x hx => cr x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
    (fun x hx y hy => dis x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 y (mem_sdiff.mp hy).1
      (mem_sdiff.mp hy).2)
  have d : Disjoint (tops R K (K \ P)) P := disjoint_right.mpr fun p hp =>
    notMem_tops (PK hp) (by simp [hp])
  have b := card_le_univ (tops R K (K \ P) ∪ P)
  rw [card_union_of_disjoint d] at b
  have := card_sdiff_add_card_eq_card PK
  omega

include hk h count hσ in

private theorem crit_sink {K : Finset G} (PK : P ⊆ K) (cK : K.card = k) (sK : s ∈ K)
    (cr : ∀ x ∈ K, x ∉ P → x ≠ s → Crit R K x) {b : G} (hb : R.InCyc (K.erase s) b) :
    Crit R K s := by
  by_contra ns
  have bs : b ≠ s := by rintro rfl; exact ns hb
  have bK : b ∉ K := fun q => hb.notMem (mem_erase.mpr ⟨bs, q⟩)
  have cs := card_erase_add_one sK
  have cK' : (insert b (K.erase s)).card = k := by
    rw [card_insert_of_notMem hb.notMem]
    omega
  have PK' : P ⊆ insert b (K.erase s) := fun p hp =>
    mem_insert_of_mem (mem_erase.mpr ⟨fun e => h.hs (e ▸ hp), PK hp⟩)
  have sK' : s ∉ insert b (K.erase s) := by simp [bs.symm]
  have cr' : ∀ x ∈ insert b (K.erase s), x ∉ P → Crit R (insert b (K.erase s)) x := by
    intro x hx xP
    rcases mem_insert.mp hx with rfl | hx
    · unfold Crit
      rwa [erase_insert hb.notMem]
    · obtain ⟨xs, xK⟩ := mem_erase.mp hx
      obtain ⟨e₁, e₂, c, n₁, n₂⟩ := erase_pair sK xK xs.symm
      have bx : b ≠ x := by rintro rfl; exact bK xK
      unfold Crit
      rw [erase_swap bx]
      refine h.step hk (fun p hp => ?_) (by omega) n₁ n₂ ?_ ?_ ?_
      · exact mem_erase.mpr ⟨fun e => xP (e ▸ hp), mem_erase.mpr ⟨fun e => h.hs (e ▸ hp), PK hp⟩⟩
      · rw [e₁]
        exact cr x xK xP xs
      · rwa [e₂]
      · rw [e₂]
        exact ns
  refine no_room count hσ PK' cK' cr' fun x hx xP y hy yP xy p px py => ?_
  obtain ⟨e₁, e₂, c, n₁, n₂⟩ := erase_pair hx hy xy
  have cx := cr' x hx xP
  have cy := cr' y hy yP
  unfold Crit at cx cy
  refine h.disjoint hk (W := ((insert b (K.erase s)).erase x).erase y) (fun p hp => ?_) (by omega)
    (fun q => sK' (mem_of_mem_erase (mem_of_mem_erase q))) n₁ n₂ (fun e => sK' (e ▸ hx))
    (fun e => sK' (e ▸ hy)) (a := x) (b := y) (p := p) ?_ ?_ ?_ ?_
  · exact mem_erase.mpr ⟨fun e => yP (e ▸ hp), mem_erase.mpr ⟨fun e => xP (e ▸ hp), PK' hp⟩⟩
  · rwa [e₁]
  · rwa [e₂]
  · rwa [e₁]
  · rwa [e₂]

private structure GoodBundle (R : QuotaRule G k) (P Ω : Finset G) (s : G) (K : Finset G) :
    Prop where
  PK : P ⊆ K
  cK : K.card = k
  sK : s ∈ K
  other : ∃ w ∈ K, w ∈ Ω ∧ w ≠ s
  cr : ∀ x ∈ K, x ∉ P → x ≠ s → Crit R K x

include hk h hΩ count in

private theorem exists_good (sΩ : s ∈ Ω) (big : 3 + σ ≤ Ω.card) (hP : P.card + 2 ≤ k) :
    ∃ K, GoodBundle R P Ω s K := by
  classical
  obtain ⟨w, hw, ws⟩ : ∃ w ∈ Ω, w ≠ s := by
    by_contra! all
    have := card_le_card (show Ω ⊆ {s} from fun x hx => mem_singleton.mpr (all x hx))
    rw [card_singleton] at this
    omega
  have o := (hΩ s sΩ).2
  have wP := (hΩ w hw).1
  have o' : R.Open (insert w (insert s P)) := o.mono (subset_insert _ _)
  have cP : (insert w (insert s P)).card = P.card + 2 := by
    rw [card_insert_of_notMem (by simp [ws, wP]), card_insert_of_notMem h.hs]
  obtain ⟨K, sub, cK, cr⟩ := o'.exists_critical hk (by omega)
  have wK : w ∈ K := sub (mem_insert_self _ _)
  have sK : s ∈ K := sub (mem_insert_of_mem (mem_insert_self _ _))
  have PK : P ⊆ K := fun p hp => sub (mem_insert_of_mem (mem_insert_of_mem hp))
  have cr₁ : ∀ x ∈ K, x ∉ P → x ≠ s → x ≠ w → Crit R K x := fun x hx xP xs xw =>
    cr x hx (by simp [xP, xs, xw])
  by_cases cw : Crit R K w
  · refine ⟨K, PK, cK, sK, ⟨w, wK, hw, ws⟩, fun x hx xP xs => ?_⟩
    by_cases xw : x = w
    · exact xw ▸ cw
    · exact cr₁ x hx xP xs xw

  have cE := card_erase_add_one wK
  have PE : ∀ {x}, x ∉ P → P ⊆ K.erase x := fun hx p hp =>
    mem_erase.mpr ⟨fun e => hx (e ▸ hp), PK hp⟩
  obtain ⟨b, c, d, hb⟩ := o.exists_cyc hk (U := K.erase w)
    (insert_subset (mem_erase.mpr ⟨ws.symm, sK⟩) (PE wP)) (by omega)
  have ib : R.InCyc (K.erase w) b := ⟨c, d, hb⟩
  have bw : b ≠ w := by rintro rfl; exact cw ib
  have bK : b ∉ K := fun q => ib.notMem (mem_erase.mpr ⟨bw, q⟩)
  set K' := insert b (K.erase w) with hK'
  have cK' : K'.card = k := by rw [hK', card_insert_of_notMem ib.notMem]; omega
  have PK' : P ⊆ K' := (PE wP).trans (subset_insert _ _)
  have sK' : s ∈ K' := mem_insert_of_mem (mem_erase.mpr ⟨ws.symm, sK⟩)
  have cr' : ∀ x ∈ K', x ∉ P → x ≠ s → Crit R K' x := by
    intro x hx xP xs
    rcases mem_insert.mp hx with rfl | hx
    · unfold Crit
      rwa [hK', erase_insert ib.notMem]
    · obtain ⟨xw, xK⟩ := mem_erase.mp hx
      obtain ⟨e₁, e₂, c, n₁, n₂⟩ := erase_pair wK xK xw.symm
      have bx : b ≠ x := by rintro rfl; exact bK xK
      unfold Crit
      rw [hK', erase_swap bx]
      refine o.step hk (insert_subset (by simp [ws.symm, xs.symm, sK]) fun p hp => ?_) (by omega)
        n₁ n₂ (fun q => bK (mem_of_mem_erase (mem_of_mem_erase q))) ?_ ?_ ?_
      · exact mem_erase.mpr ⟨fun e => xP (e ▸ hp), PE wP hp⟩
      · rw [e₁]
        exact cr₁ x xK xP xs xw
      · rwa [e₂]
      · rw [e₂]
        exact cw
  by_cases another : ∃ w' ∈ K', w' ∈ Ω ∧ w' ≠ s
  · exact ⟨K', PK', cK', sK', another, cr'⟩
  push Not at another

  let X := (K' \ P).erase s
  have memX : ∀ x, x ∈ X ↔ x ≠ s ∧ x ∈ K' ∧ x ∉ P := fun x => by simp [X]
  have cX : X.card + 1 + P.card = k := by
    have a := card_erase_add_one (show s ∈ K' \ P from mem_sdiff.mpr ⟨sK', h.hs⟩)
    have b := card_sdiff_add_card_eq_card PK'
    change X.card + 1 = _ at a
    omega
  have three := card_tops (R := R) (K := K') (X := X)
    (fun x hx => cr' x ((memX x).mp hx).2.1 ((memX x).mp hx).2.2 ((memX x).mp hx).1)
    (fun x hx y hy xy p px py => by
      obtain ⟨xs, xK, xP⟩ := (memX x).mp hx
      obtain ⟨ys, yK, yP⟩ := (memX y).mp hy
      exact disjoint_crit hk hΩ PK' cK' sΩ sK' xs.symm ys.symm xK xP yK yP xy (cr' x xK xP xs)
        (cr' y yK yP ys) px py)
  have disj : Disjoint (tops R K' X) (insert s P) := disjoint_right.mpr fun p hp => by
    rcases mem_insert.mp hp with rfl | hp
    · exact notMem_tops sK' (by simp [X])
    · exact notMem_tops (PK' hp) fun q => ((memX p).mp q).2.2 hp
  obtain ⟨t, tΩ, ts, tT⟩ : ∃ t ∈ Ω, t ≠ s ∧ t ∈ tops R K' X := by
    by_contra! none
    have d : Disjoint (Ω.erase s) (tops R K' X ∪ insert s P) := disjoint_left.mpr fun t ht ht' => by
      obtain ⟨ts, tΩ⟩ := mem_erase.mp ht
      rcases mem_union.mp ht' with q | q
      · exact none t tΩ ts q
      · rcases mem_insert.mp q with rfl | q
        · exact ts rfl
        · exact (hΩ t tΩ).1 q
    have a := card_le_univ (Ω.erase s ∪ (tops R K' X ∪ insert s P))
    rw [card_union_of_disjoint d, card_union_of_disjoint disj, card_insert_of_notMem h.hs] at a
    have := card_erase_add_one sΩ
    omega
  obtain ⟨x, hx, ht⟩ := mem_tops.mp tT
  obtain ⟨xs, xK, xP⟩ := (memX x).mp hx
  have tK' : t ∉ K' := fun q => ts (another t q tΩ)
  have tx : t ≠ x := by rintro rfl; exact tK' xK
  have cx := card_erase_add_one xK
  refine ⟨insert t (K'.erase x), fun p hp => mem_insert_of_mem (mem_erase.mpr
    ⟨fun e => xP (e ▸ hp), PK' hp⟩), ?_, mem_insert_of_mem (mem_erase.mpr ⟨xs.symm, sK'⟩),
    ⟨t, mem_insert_self _ _, tΩ, ts⟩, fun y hy yP ys => ?_⟩
  · rw [card_insert_of_notMem ht.notMem]
    omega
  · rcases mem_insert.mp hy with rfl | hy
    · unfold Crit
      rwa [erase_insert ht.notMem]
    · obtain ⟨yx, yK⟩ := mem_erase.mp hy
      exact swap_crit hk hΩ PK' cK' sΩ sK' xs.symm ys.symm xK xP yK yP yx.symm (cr' x xK xP xs)
        (cr' y yK yP ys) ht tx

include hk hΩ count hσ in

private theorem no_three {K : Finset G} (PK : P ⊆ K) (cK : K.card = k)
    (cr : ∀ x ∈ K, x ∉ P → Crit R K x) {a b c : G} (ha : a ∈ Ω) (hb : b ∈ Ω) (hc : c ∈ Ω)
    (aK : a ∈ K) (bK : b ∈ K) (cK' : c ∈ K) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  refine no_room count hσ PK cK cr fun x hx xP y hy yP xy p px py => ?_
  obtain ⟨w, hw, wK, wx, wy⟩ : ∃ w ∈ Ω, w ∈ K ∧ w ≠ x ∧ w ≠ y := by
    by_cases h₁ : a ≠ x ∧ a ≠ y
    · exact ⟨a, ha, aK, h₁⟩
    by_cases h₂ : b ≠ x ∧ b ≠ y
    · exact ⟨b, hb, bK, h₂⟩
    refine ⟨c, hc, cK', ?_⟩
    grind
  exact disjoint_crit hk hΩ PK cK hw wK wx wy hx xP hy yP xy (cr x hx xP) (cr y hy yP) px py

include hk h hΩ count hσ in

theorem Sole.card_le (sΩ : s ∈ Ω) (hP : P.card + 2 ≤ k) : Ω.card ≤ 2 + σ := by
  classical
  by_contra! big
  obtain ⟨K, g⟩ := exists_good hk h hΩ count sΩ (by omega) hP
  obtain ⟨PK, cK, sK, ⟨w, wK, wΩ, ws⟩, cr₀⟩ := g
  have wP := (hΩ w wΩ).1
  have PE : ∀ {x}, x ∉ P → P ⊆ K.erase x := fun hx p hp =>
    mem_erase.mpr ⟨fun e => hx (e ▸ hp), PK hp⟩
  have cE := card_erase_add_one sK

  have cs : Crit R K s := by
    obtain ⟨b, c, d, hb⟩ := (hΩ w wΩ).2.exists_cyc hk (U := K.erase s)
      (insert_subset (mem_erase.mpr ⟨ws, wK⟩) (PE h.hs)) (by omega)
    exact crit_sink hk h count hσ PK cK sK cr₀ ⟨c, d, hb⟩
  have cr : ∀ x ∈ K, x ∉ P → Crit R K x := fun x hx xP => by
    by_cases xs : x = s
    · exact xs ▸ cs
    · exact cr₀ x hx xP xs

  have two : ∀ t ∈ Ω, t ∈ K → t = s ∨ t = w := by
    intro t tΩ tK
    by_contra! q
    exact no_three hk hΩ count hσ PK cK cr sΩ wΩ tΩ sK wK tK ws.symm q.1.symm q.2.symm
  obtain ⟨y, z, hsyz⟩ := cs
  obtain ⟨y', z', hwyz⟩ := cr w wK wP
  have ms := hsyz.inCyc_iff
  have mw := hwyz.inCyc_iff
  have wnotin : ¬ R.InCyc (K.erase s) w := fun q => q.notMem (mem_erase.mpr ⟨ws, wK⟩)
  have snotin : ¬ R.InCyc (K.erase w) s := fun q => q.notMem (mem_erase.mpr ⟨ws.symm, sK⟩)
  obtain ⟨e₁, e₂, cW, n₁, n₂⟩ := erase_pair sK wK ws.symm
  have PW : P ⊆ (K.erase s).erase w := fun p hp =>
    mem_erase.mpr ⟨fun e => wP (e ▸ hp), PE h.hs hp⟩

  have notBoth : ∀ t ∈ Ω, t ∉ K → R.InCyc (K.erase s) t → R.InCyc (K.erase w) t → False := by
    intro t tΩ tK t₁ t₂
    refine h.no_shared hk PW (by omega) n₁ n₂ (x := w) (t := t) ?_ ?_ ?_ ?_
    · rw [e₁]
      exact cr w wK wP
    · rwa [e₁]
    · rwa [e₂]
    · have tW : t ∉ (K.erase s).erase w := fun q => tK (mem_of_mem_erase (mem_of_mem_erase q))
      obtain ⟨a, b, c, ha⟩ := (hΩ t tΩ).2.exists_cyc hk (U := insert t ((K.erase s).erase w))
        (insert_subset_insert _ PW) (by rw [card_insert_of_notMem tW]; omega)
      exact ⟨a, b, c, ha⟩

  have dis : ∀ x ∈ K, x ∉ P → ∀ x' ∈ K, x' ∉ P → x ≠ x' → ¬ (x = s ∧ x' = w) →
      ¬ (x = w ∧ x' = s) → ∀ p, R.InCyc (K.erase x) p → R.InCyc (K.erase x') p → False := by
    intro x hx xP x' hx' xP' ne a b p px px'
    by_cases q : s ≠ x ∧ s ≠ x'
    · exact disjoint_crit hk hΩ PK cK sΩ sK q.1 q.2 hx xP hx' xP' ne (cr x hx xP) (cr x' hx' xP')
        px px'
    · refine disjoint_crit hk hΩ PK cK wΩ wK ?_ ?_ hx xP hx' xP' ne (cr x hx xP) (cr x' hx' xP')
        px px' <;> grind

  obtain ⟨p, p₁, p₂⟩ : ∃ p, R.InCyc (K.erase s) p ∧ R.InCyc (K.erase w) p := by
    by_contra! none
    refine no_room count hσ PK cK cr fun x hx xP x' hx' xP' ne p px px' => ?_
    by_cases a : x = s ∧ x' = w
    · obtain ⟨rfl, rfl⟩ := a
      exact none p px px'
    by_cases b : x = w ∧ x' = s
    · obtain ⟨rfl, rfl⟩ := b
      exact none p px' px
    exact dis x hx xP x' hx' xP' ne a b p px px'
  have ps : p ≠ s := by rintro rfl; exact snotin p₂
  have pw : p ≠ w := by rintro rfl; exact wnotin p₁

  have same : ∀ t, t ≠ s → t ≠ w → (R.InCyc (K.erase s) t ↔ R.InCyc (K.erase w) t) := by
    by_contra! ex
    have single : ∀ a b, R.InCyc (K.erase s) a → ¬ R.InCyc (K.erase w) a → a ≠ s →
        R.InCyc (K.erase w) b → ¬ R.InCyc (K.erase s) b → b ≠ w → False := by
      intro a b a₁ a₂ as b₁ b₂ bw
      refine h.no_single hk PW (by omega) n₁ n₂ (x := w) (y := p) (z := a) (w := b)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ as bw
      · rw [e₂]
        exact ⟨y, z, hsyz⟩
      · rwa [e₂]
      · rwa [e₂]
      · rw [e₁]
        exact cr w wK wP
      · rwa [e₁]
      · rwa [e₁]
      · rintro rfl
        exact a₂ p₂
      · rintro rfl
        exact b₂ p₁
      · rintro rfl
        exact a₂ b₁
    have sy : y ≠ s := hsyz.ab.symm
    have sz : z ≠ s := hsyz.ca
    have wy : y' ≠ w := hwyz.ab.symm
    have wz : z' ≠ w := hwyz.ca
    have yz := hsyz.bc
    have yz' := hwyz.bc
    have s₁ := single y y'
    have s₂ := single y z'
    have s₃ := single z y'
    have s₄ := single z z'
    simp only [ms, mw] at *
    grind

  have crX : 3 * ((K \ P).erase w).card ≤ (tops R K ((K \ P).erase w)).card :=
    card_tops (fun x hx => cr x (mem_sdiff.mp (mem_of_mem_erase hx)).1
      (mem_sdiff.mp (mem_of_mem_erase hx)).2) fun x hx x' hx' ne p px px' => by
        obtain ⟨xw, hx⟩ := mem_erase.mp hx
        obtain ⟨xw', hx'⟩ := mem_erase.mp hx'
        exact dis x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 x' (mem_sdiff.mp hx').1
          (mem_sdiff.mp hx').2 ne (fun q => xw' q.2) (fun q => xw q.1) p px px'
  have cX : ((K \ P).erase w).card + 1 + P.card = k := by
    have a := card_erase_add_one (show w ∈ K \ P from mem_sdiff.mpr ⟨wK, wP⟩)
    have b := card_sdiff_add_card_eq_card PK
    omega
  have disj : Disjoint (tops R K ((K \ P).erase w)) (insert w P) := by
    refine disjoint_right.mpr fun p hp => ?_
    rcases mem_insert.mp hp with rfl | hp
    · exact notMem_tops wK (by simp)
    · exact notMem_tops (PK hp) (by simp [hp])
  obtain ⟨t, tΩ, ts, tw, tT⟩ : ∃ t ∈ Ω, t ≠ s ∧ t ≠ w ∧ t ∈ tops R K ((K \ P).erase w) := by
    by_contra! none
    have d : Disjoint ((Ω.erase s).erase w) (tops R K ((K \ P).erase w) ∪ insert w P) :=
      disjoint_left.mpr fun t ht ht' => by
        obtain ⟨tw, ht⟩ := mem_erase.mp ht
        obtain ⟨ts, tΩ⟩ := mem_erase.mp ht
        rcases mem_union.mp ht' with q | q
        · exact none t tΩ ts tw q
        · rcases mem_insert.mp q with rfl | q
          · exact tw rfl
          · exact (hΩ t tΩ).1 q
    have a := card_le_univ ((Ω.erase s).erase w ∪ (tops R K ((K \ P).erase w) ∪ insert w P))
    rw [card_union_of_disjoint d, card_union_of_disjoint disj, card_insert_of_notMem wP] at a
    have a₁ := card_erase_add_one sΩ
    have a₂ := card_erase_add_one (show w ∈ Ω.erase s from mem_erase.mpr ⟨ws, wΩ⟩)
    omega
  obtain ⟨x, hx, ht⟩ := mem_tops.mp tT
  obtain ⟨xw, hx⟩ := mem_erase.mp hx
  obtain ⟨xK, xP⟩ := mem_sdiff.mp hx
  have tK : t ∉ K := fun q => (two t tΩ q).elim ts tw
  have tx : t ≠ x := by rintro rfl; exact tK xK
  by_cases xs : x = s
  · subst xs
    exact notBoth t tΩ tK ht ((same t ts tw).mp ht)

  have cx := card_erase_add_one xK
  refine no_three hk hΩ count hσ (K := insert t (K.erase x))
    ((PE xP).trans (subset_insert _ _)) (by rw [card_insert_of_notMem ht.notMem]; omega)
    (fun a ha aP => ?_) sΩ wΩ tΩ (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm xs, sK⟩))
    (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm xw, wK⟩)) (mem_insert_self _ _) ws.symm ts.symm
    tw.symm
  rcases mem_insert.mp ha with rfl | ha
  · unfold Crit
    rwa [erase_insert ht.notMem]
  · obtain ⟨ax, aK⟩ := mem_erase.mp ha
    by_cases as : a = s
    · subst as
      exact swap_crit hk hΩ PK cK wΩ wK (Ne.symm xw) ws xK xP aK aP ax.symm (cr x xK xP)
        (cr a aK aP) ht tx
    · exact swap_crit hk hΩ PK cK sΩ sK (Ne.symm xs) (Ne.symm as) xK xP aK aP ax.symm (cr x xK xP)
        (cr a aK aP) ht tx

end Main

end QuotaRule

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} {R : QuotaRule G k}

theorem mem_secured_of_row (hk : k < Fintype.card G) {U : Finset G} (hU : U.card + 1 = k) {x : G}
    (xU : x ∉ U) (full : ∀ y, y ∉ U → y ≠ x → R.keeps U x y) : x ∈ R.secured U := by
  have cx : (insert x U).card = k := by rw [card_insert_of_notMem xU]; omega
  have a := R.card_le_of_kept hk (A := insert x U) (B := {x}) cx (fun z hz _ => hz)
    (fun z hz => Or.inl hz) (fun z _ _ hz y hy _ _ => by
      rw [mem_singleton] at hz
      subst hz
      rw [erase_insert xU]
      rw [mem_insert, not_or] at hy
      exact full y hy.2 hy.1)
  rw [inter_self] at a
  have s₁ := inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right a)
  exact R.mem_secured.mpr ⟨xU, s₁ (mem_insert_self _ _)⟩

variable (b : R.Bounded 1) (hk : k < Fintype.card G)

include b hk

theorem Bounded.halve {P : Finset G} (hP : P.card + 1 ≤ k) : ∃ P', P ⊆ P' ∧
    P'.card ≤ P.card + 1 ∧ (R.secured P').card ≤ ((R.secured P).card - 1) / 2 := by
  by_cases h : 1 ≤ (R.secured P).card
  · obtain ⟨D, _, cD, hD⟩ := b.shrink hk.le hP h
    have := card_union_le P D
    exact ⟨P ∪ D, subset_union_left, by omega, by omega⟩
  · exact ⟨P, Subset.refl _, by omega, by omega⟩

theorem Bounded.exists_le_one (r : ℕ) : ∀ P : Finset G, P.card + r ≤ k →
    (R.secured P).card + 2 ≤ 3 * 2 ^ r →
      ∃ P', P ⊆ P' ∧ P'.card ≤ P.card + r ∧ (R.secured P').card ≤ 1 := by
  induction r with
  | zero => exact fun P _ h => ⟨P, Subset.refl _, by omega, by omega⟩
  | succ r ih =>
    intro P hP h
    have e : 3 * 2 ^ (r + 1) = 2 * (3 * 2 ^ r) := by ring
    obtain ⟨P₁, s₁, c₁, h₁⟩ := b.halve hk (P := P) (by omega)
    obtain ⟨P₂, s₂, c₂, h₂⟩ := ih P₁ (by omega) (by omega)
    exact ⟨P₂, s₁.trans s₂, by omega, h₂⟩

theorem Bounded.not_mutual {P : Finset G} (hP : P.card + 1 ≤ k) {s t : G} (st : s ≠ t)
    (h₁ : s ∈ R.secured (insert t P)) (h₂ : t ∈ R.secured (insert s P)) : False := by
  obtain ⟨y, hy, no⟩ := b.exists_not_secured hk.le (P := P) (H := {s, t}) hP (card_pair st)
  rw [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl
  · rw [show ({y, t} : Finset G).erase y = {t} by
      rw [erase_insert (by simpa using st)], union_comm, ← insert_eq] at no
    exact no h₁
  · rw [show ({s, y} : Finset G).erase y = {s} by
      rw [pair_comm, erase_insert (by simpa using st.symm)], union_comm, ← insert_eq] at no
    exact no h₂

theorem Bounded.false_of_few (hm : 2 * k ≤ Fintype.card G) {P₀ : Finset G}
    (c₀ : (R.dual hk.le).secured P₀ = ∅) {r : ℕ} (hr : (R.secured P₀).card + 2 ≤ 3 * 2 ^ r)
    (h₁ : Fintype.card G + 2 * (P₀.card + r) + 1 ≤ 3 * k)
    (h₂ : Fintype.card G + 2 * P₀.card + 4 < 3 * k) : False := by
  classical
  have col : ∀ U, P₀ ⊆ U → U.card + 1 = k → R.NoColumn U := fun U hU cU =>
    R.noColumn_of_dual hk cU ((R.dual hk.le).noRow_of_unsecured hk hU cU c₀)
  have none : ∀ P, P₀ ⊆ P → P.card ≤ k → R.secured P = ∅ →
      3 * (k - P.card) + P.card ≤ Fintype.card G := fun P sub cP h => by
    have o : R.Open P := ⟨fun U hU cU => R.noRow_of_unsecured hk hU cU h,
      fun U hU cU => col U (sub.trans hU) cU⟩
    exact o.three_mul_le hk cP
  obtain ⟨P, sub, cP, one⟩ := b.exists_le_one hk r P₀ (by omega) hr
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp one with z | z
  · have := none P sub (by omega) (card_eq_zero.mp z)
    omega

  obtain ⟨s, hs⟩ := card_eq_one.mp z
  have sP : s ∉ P := (R.mem_secured.mp (hs ▸ mem_singleton_self s)).1
  have only : ∀ U, P ⊆ U → U.card + 1 = k → ∀ x, x ∉ U →
      (∀ y, y ∉ U → y ≠ x → R.keeps U x y) → x = s := by
    intro U hU cU x xU full
    have h := (mem_sdiff.mp (R.secured_anti hU (by omega) hk.le
      (mem_secured_of_row hk cU xU full))).1
    rwa [hs, mem_singleton] at h
  have sole : R.Sole P s := ⟨sP, only, fun U hU => col U (sub.trans hU)⟩
  let Ω : Finset G := univ.filter fun x => x ∉ P ∧ R.Open (insert x P)
  have mΩ : ∀ x, x ∈ Ω ↔ x ∉ P ∧ R.Open (insert x P) := fun x => by simp [Ω]

  have points : ∀ t, t ∉ P → t ∉ Ω → s ∈ R.secured (insert t P₀) := by
    intro t tP h
    rw [mΩ, not_and] at h
    have h := h tP
    by_contra no
    refine h ⟨fun U hU cU x xU => ?_,
      fun U hU cU => col U ((sub.trans (subset_insert _ _)).trans hU) cU⟩
    by_contra! full
    obtain rfl := only U ((subset_insert _ _).trans hU) cU x xU full
    exact no (mem_sdiff.mp (R.secured_anti ((insert_subset_insert _ sub).trans hU) (by omega) hk.le
      (mem_secured_of_row hk cU xU full))).1
  have sΩ : s ∈ Ω := by
    by_contra h
    exact (R.mem_secured.mp (points s sP h)).1 (mem_insert_self _ _)
  have few := sole.card_le hk (Ω := Ω) (σ := 1) (fun x hx => (mΩ x).mp hx) (by omega) le_rfl sΩ
    (by omega)

  have inΩ : R.secured (insert s P₀) ⊆ Ω.erase s := by
    intro t ht
    have ts : t ≠ s := fun e => (R.mem_secured.mp ht).1 (e ▸ mem_insert_self _ _)
    refine mem_erase.mpr ⟨ts, ?_⟩
    by_contra no
    refine b.not_mutual hk (P := P₀) (by omega) ts.symm ?_ ht
    by_cases tP : t ∈ P
    · exact (mem_sdiff.mp (R.secured_anti (insert_subset tP sub) (by omega) hk.le
        (hs ▸ mem_singleton_self s))).1
    · exact points t tP no
  have c₁ := card_le_card inΩ
  rw [card_erase_of_mem sΩ] at c₁
  have c₂ := card_insert_le s P₀
  obtain ⟨P', sub', c', e⟩ := b.halve hk (P := insert s P₀) (by omega)
  have := none P' ((subset_insert _ _).trans sub') (by omega) (card_eq_zero.mp (by omega))
  omega

end QuotaRule

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

open Finset BivaluedMatroidRigidity

variable {m : ℕ}

def pairReport (s : Fin 2) (A B : Finset (Fin m)) : Profile 2 m :=
  fun i g => if i = s then decide (g ∈ A) else decide (g ∈ B)

theorem highSet_self (s : Fin 2) (A B : Finset (Fin m)) : highSet (pairReport s A B s) = A := by
  ext g
  simp [pairReport]

theorem highSet_other {s t : Fin 2} (ts : t ≠ s) (A B : Finset (Fin m)) :
    highSet (pairReport s A B t) = B := by
  ext g
  simp [pairReport, ts]

theorem update_self (s : Fin 2) (A A' B : Finset (Fin m)) :
    Function.update (pairReport s A B) s (pairReport s A' B s) = pairReport s A' B := by
  funext i
  by_cases h : i = s
  · subst h
    simp
  · rw [Function.update_of_ne h]
    funext g
    simp [h, pairReport]

theorem update_other {s t : Fin 2} (ts : t ≠ s) (A B B' : Finset (Fin m)) :
    Function.update (pairReport s A B) t (pairReport s A B' t) = pairReport s A B' := by
  funext i
  by_cases h : i = t
  · subst h
    simp
  · rw [Function.update_of_ne h, show i = s by omega]
    funext g
    simp [pairReport]

theorem share_other {s t : Fin 2} (ts : t ≠ s) (A : Alloc 2 m) : share A t = (share A s)ᶜ := by
  ext g
  simp only [mem_share, mem_compl]
  omega

theorem highCount_self (s : Fin 2) (A B S : Finset (Fin m)) :
    highCount (pairReport s A B s) S = (S ∩ A).card := by
  rw [highCount, highSet_self, inter_comm]

theorem highCount_other {s t : Fin 2} (ts : t ≠ s) (A B S : Finset (Fin m)) :
    highCount (pairReport s A B t) Sᶜ = (B \ S).card := by
  rw [highCount, highSet_other ts]
  congr 1
  ext g
  simp

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}

theorem high_of_utility (hp : q < p) (r : Report m) {S T : Finset (Fin m)} (c : S.card = T.card)
    (h : utility q p r S ≤ utility q p r T) : highCount r S ≤ highCount r T := by
  rw [utility_eq, utility_eq, c, add_le_add_iff_left,
    mul_le_mul_iff_right₀ (sub_pos.mpr hp), Nat.cast_le] at h
  exact h

theorem wishes_max (hq : 0 < q) (hp : q < p) {s t : Fin 2} (ts : t ≠ s) {A B : Finset (Fin m)}
    {X : Alloc 2 m} (opt : ParetoOptimal q p (pairReport s A B) X) (S : Finset (Fin m))
    (c : S.card = (share X s).card) :
    (S ∩ A).card + (B \ S).card ≤ (share X s ∩ A).card + (B \ share X s).card := by
  let Y : Alloc 2 m := fun g => if g ∈ S then s else t
  have Ys : share Y s = S := by
    ext g
    by_cases h : g ∈ S <;> simp [Y, h, ts]
  have two : ∀ f : Fin 2 → ℕ, ∑ i, f i = f s + f t := by
    intro f
    rw [Fin.sum_univ_two]
    rcases (show s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Nat.add_comm _ _
  have same : SameSize X Y := by
    intro i
    by_cases h : i = s
    · subst h
      rw [Ys, c]
    · rw [share_other h, share_other h, Ys, card_compl, card_compl, c]
  have := (pareto_iff_highMax hq hp).mp opt Y same
  rw [two, two, share_other ts, share_other ts, Ys, highCount_self, highCount_self,
    highCount_other ts, highCount_other ts] at this
  exact this

def toRule (hq : 0 < q) (hp : q < p) (M : Profile 2 m → Alloc 2 m) (tr : Truthful q p M)
    (opt : ∀ P, ParetoOptimal q p P (M P)) (s : Fin 2) (k : ℕ)
    (hk : ∀ P, (share (M P) s).card = k) : QuotaRule (Fin m) k where
  S A B := share (M (pairReport s A B)) s
  card_S A B := hk _
  mem_S A B c₁ c₂ x xA xB := by
    obtain ⟨t, ts⟩ : ∃ t : Fin 2, t ≠ s := exists_ne s
    by_contra xS
    set S := share (M (pairReport s A B)) s with hS
    have cS : S.card = k := hk _
    obtain ⟨y, yS, hy⟩ : ∃ y ∈ S, y ∉ A \ B := by
      by_contra! h
      have := card_le_card (insert_subset (mem_sdiff.mpr ⟨xA, xB⟩) h)
      rw [card_insert_of_notMem xS] at this
      omega
    have xy : x ≠ y := by rintro rfl; exact xS yS
    have ce := card_erase_add_one yS
    have x' : x ∉ S.erase y := fun h => xS (mem_of_mem_erase h)
    have l := wishes_max hq hp ts (opt (pairReport s A B)) (insert x (S.erase y))
      (by rw [card_insert_of_notMem x', ← hS]; omega)
    rw [← hS, insert_inter_of_mem xA, card_insert_of_notMem fun h => x' (mem_inter.mp h).1,
      erase_inter] at l
    have i₁ : B \ S ⊆ B \ insert x (S.erase y) := by
      intro z hz
      obtain ⟨zB, zS⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨zB, ?_⟩
      rw [mem_insert]
      rintro (rfl | h)
      · exact xB zB
      · exact zS (mem_of_mem_erase h)
    have j₁ := card_le_card i₁
    by_cases yA : y ∈ A
    · have yB : y ∈ B := by
        by_contra h
        exact hy (mem_sdiff.mpr ⟨yA, h⟩)
      have := card_erase_add_one (mem_inter.mpr ⟨yS, yA⟩)
      have i₂ : insert y (B \ S) ⊆ B \ insert x (S.erase y) :=
        insert_subset (by simp [yB, xy.symm]) i₁
      have j₂ := card_le_card i₂
      rw [card_insert_of_notMem (by simp [yS])] at j₂
      omega
    · rw [erase_eq_of_notMem fun h => yA (mem_inter.mp h).2] at l
      omega
  not_mem_S A B c₁ c₂ x xB xA := by
    obtain ⟨t, ts⟩ : ∃ t : Fin 2, t ≠ s := exists_ne s
    intro xS
    set S := share (M (pairReport s A B)) s with hS
    have cS : S.card = k := hk _
    rw [Fintype.card_fin] at c₂
    have cT : Sᶜ.card + k = m := by
      have := card_le_univ S
      rw [card_compl, Fintype.card_fin, cS]
      rw [Fintype.card_fin] at this
      omega
    obtain ⟨y, yS, hy⟩ : ∃ y ∈ Sᶜ, y ∉ B \ A := by
      by_contra! h
      have := card_le_card (insert_subset (mem_sdiff.mpr ⟨xB, xA⟩) h)
      rw [card_insert_of_notMem (by simp [xS])] at this
      omega
    rw [mem_compl] at yS
    have xy : x ≠ y := by rintro rfl; exact yS xS
    have ce := card_erase_add_one xS
    have y' : y ∉ S.erase x := fun h => yS (mem_of_mem_erase h)
    have l := wishes_max hq hp ts (opt (pairReport s A B)) (insert y (S.erase x))
      (by rw [card_insert_of_notMem y', ← hS]; omega)
    rw [← hS] at l
    have i₁ : S ∩ A ⊆ insert y (S.erase x) ∩ A := by
      intro z hz
      obtain ⟨zS, zA⟩ := mem_inter.mp hz
      refine mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨?_, zS⟩), zA⟩
      rintro rfl
      exact xA zA
    have j₁ := card_le_card i₁
    have i₂ : insert x ((B \ S).erase y) ⊆ B \ insert y (S.erase x) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp [xB, xy]
      · obtain ⟨zy, hz⟩ := mem_erase.mp hz
        obtain ⟨zB, zS⟩ := mem_sdiff.mp hz
        simp [zB, zy, zS]
    have j₂ := card_le_card i₂
    rw [card_insert_of_notMem (by simp [xS])] at j₂
    by_cases yB : y ∈ B
    · have yA : y ∈ A := by
        by_contra h
        exact hy (mem_sdiff.mpr ⟨yB, h⟩)
      have := card_erase_add_one (mem_sdiff.mpr ⟨yB, yS⟩)
      have i₃ : insert y (S ∩ A) ⊆ insert y (S.erase x) ∩ A :=
        insert_subset (by simp [yA]) i₁
      have j₃ := card_le_card i₃
      rw [card_insert_of_notMem (by simp [yS])] at j₃
      omega
    · rw [erase_eq_of_notMem fun h => yB (mem_sdiff.mp h).1] at j₂
      omega
  truthful₀ A A' B := by
    have h := tr (pairReport s A B) s (pairReport s A' B s)
    rw [update_self] at h
    have := high_of_utility hp _ ((hk _).trans (hk _).symm) h
    rwa [highCount_self, highCount_self] at this
  truthful₁ A B B' := by
    obtain ⟨t, ts⟩ : ∃ t : Fin 2, t ≠ s := exists_ne s
    have h := tr (pairReport s A B) t (pairReport s A B' t)
    rw [update_other ts, share_other ts, share_other ts] at h
    have := high_of_utility hp _ (by rw [card_compl, card_compl, hk, hk]) h
    rwa [highCount_other ts, highCount_other ts] at this

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

open Finset BivaluedMatroidRigidity

variable {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}

theorem bounds_of_admissible (hq : 0 < q) (hp : q < p) {M : Profile 2 m → Alloc 2 m}
    (ok : Admissible q p M) (s : Fin 2) (size : ∀ P, (share (M P) s).card = m / 2) :
    (∀ d : ℕ, p + q * (m - 2 * (m / 2) : ℕ) < (p - q) * (d + 1) →
      (toRule hq hp M ok.1 ok.2.2 s _ size).Bounded d) ∧
    ∀ (hk : m / 2 ≤ Fintype.card (Fin m)) (e : ℕ),
      p < (p - q) * (e + 1) + p * (m - 2 * (m / 2) : ℕ) →
        ((toRule hq hp M ok.1 ok.2.2 s _ size).dual hk).Bounded e := by
  obtain ⟨t, ts⟩ : ∃ t : Fin 2, t ≠ s := exists_ne s
  have size' : ∀ P, (share (M P) t).card = m / 2 + (m - 2 * (m / 2)) := by
    intro P
    have := total_two (M P) s t ts.symm
    have := size P
    omega
  refine ⟨fun d hd H cH sub => ?_, fun hk e he H cH sub => ?_⟩
  ·
    let P := pairReport s H H
    have sub : H ⊆ share (M P) s := sub
    obtain ⟨X, hX, small, ef⟩ := ok.2.1 P t s
    have u := utility_le_of_small hq.le hp.le (P t) hX small
    have h₁ : highCount (P t) (share (M P) s) = d + 1 := by
      rw [highCount, highSet_other ts, inter_eq_left.mpr sub, cH]
    have h₂ : highCount (P t) (share (M P) t) = 0 := by
      rw [share_other ts, highCount_other ts, card_eq_zero, sdiff_eq_empty_iff_subset]
      exact sub
    rw [utility_eq q p (P t) (share (M P) s), h₁, size] at u
    rw [utility_eq q p (P t) (share (M P) t), h₂, size'] at ef
    push_cast at u ef
    linarith
  ·
    let P := pairReport s Hᶜ Hᶜ
    have sub : H ⊆ share (M P) s := sub
    obtain ⟨X, hX, small, ef⟩ := ok.2.1 P s t
    have u := utility_le_of_small hq.le hp.le (P s) hX small
    have h₁ : highCount (P s) (share (M P) t) = m / 2 + (m - 2 * (m / 2)) := by
      rw [← size' P, highCount, highSet_self, inter_eq_right.mpr]
      rw [share_other ts]
      exact compl_subset_compl.mpr sub
    have h₂ : highCount (P s) (share (M P) s) + (e + 1) = m / 2 := by
      rw [← size P, highCount, highSet_self, ← cH, inter_comm, ← sdiff_eq_inter_compl]
      exact card_sdiff_add_card_eq_card sub
    have h₃ : (highCount (P s) (share (M P) s) : K) = (m / 2 : ℕ) - (e + 1) := by
      rw [← h₂]
      push_cast
      ring
    rw [utility_eq q p (P s) (share (M P) t), h₁, size'] at u
    rw [utility_eq q p (P s) (share (M P) s), h₃, size] at ef
    push_cast at u ef
    linarith

theorem exists_rule (hq : 0 < q) (hp : q < p) {M : Profile 2 m → Alloc 2 m}
    (ok : Admissible q p M) : ∃ R : QuotaRule (Fin m) (m / 2),
      (∀ d : ℕ, p + q * (m - 2 * (m / 2) : ℕ) < (p - q) * (d + 1) → R.Bounded d) ∧
      ∀ (hk : m / 2 ≤ Fintype.card (Fin m)) (e : ℕ),
        p < (p - q) * (e + 1) + p * (m - 2 * (m / 2) : ℕ) → (R.dual hk).Bounded e := by
  have rigid := quota_rigidity hq hp ok.1 ok.2.2
  have bal := forced_balance hq hp ok
  let O : Profile 2 m := pairReport 0 ∅ ∅
  obtain ⟨s, hs⟩ : ∃ s, (share (M O) s).card = m / 2 := by
    have a := bal O 0 1
    have b := bal O 1 0
    have c := total_two (M O) 0 1 (by decide)
    by_cases h : (share (M O) 0).card = m / 2
    · exact ⟨0, h⟩
    · exact ⟨1, by omega⟩
  exact ⟨_, bounds_of_admissible hq hp ok s fun P => (rigid P O s).trans hs⟩

private theorem odd_rounds (k : ℕ) (hk : 8 ≤ k) : ∃ r, 2 * k + 3 ≤ 3 * 2 ^ r ∧ 2 * r + 2 ≤ k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨3, by norm_num, by norm_num⟩
  | succ k hk ih =>
    obtain ⟨r, h₁, h₂⟩ := ih
    by_cases h : 2 * (k + 1) + 3 ≤ 3 * 2 ^ r
    · exact ⟨r, h, by omega⟩
    · have e : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      have grow : ∀ i : ℕ, 3 ≤ i → 4 * i + 12 ≤ 3 * 2 ^ i := by
        intro i hi
        induction i, hi using Nat.le_induction with
        | base => norm_num
        | succ i _ ih =>
          have : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
          omega
      have r₃ : 3 ≤ r := by
        by_contra! lt
        have : 2 ^ r ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have := grow r r₃
      exact ⟨r + 1, by omega, by omega⟩

theorem no_mechanism_of_large_odd (hq : 0 < q) (low : 3 * q < p) (hm : 17 ≤ m) (odd : m % 2 = 1) :
    ¬ ∃ M : Profile 2 m → Alloc 2 m, Admissible q p M := by
  rintro ⟨M, ok⟩
  have hp : q < p := by linarith
  have o : m - 2 * (m / 2) = 1 := by omega
  obtain ⟨R, h₁, h₂⟩ := exists_rule hq hp ok
  have c : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hk : m / 2 < Fintype.card (Fin m) := by omega
  have b₁ : R.Bounded 1 := h₁ 1 (by rw [o]; push_cast; linarith)
  have b₂ : (R.dual hk.le).Bounded 0 := h₂ hk.le 0 (by rw [o]; push_cast; linarith)
  have c₀ : ((R.dual hk.le).secured ∅) = ∅ := by
    refine subset_empty.mp fun y hy => ?_
    obtain ⟨z, hz, h⟩ := b₂.exists_not_secured hk.le (P := ∅) (H := {y}) (by simp) (by simp)
    rw [mem_singleton] at hz
    subst hz
    simp [hy] at h
  obtain ⟨r, r₁, r₂⟩ := odd_rounds (m / 2) (by omega)
  have few := card_le_univ (R.secured ∅)
  exact b₁.false_of_few hk (by omega) (P₀ := ∅) c₀ (r := r) (by omega)
    (by rw [card_empty]; omega) (by rw [card_empty]; omega)

end BivaluedImpossibility

end

section

namespace BivaluedImpossibility

open Finset

namespace Bridge

open Boundless.Problems.Curated.BivaluedTruthfulEf1PoMechanism

variable {n m : ℕ} (q p : ℚ)

theorem bundle_eq (v : Report m) (A : Alloc n m) (j : Fin n) :
    bundle q p v A j =
      BivaluedMatroidRigidity.utility q p v (BivaluedMatroidRigidity.share A j) := by
  unfold bundle BivaluedMatroidRigidity.utility BivaluedMatroidRigidity.share
  rw [sum_filter]
  rfl

theorem truthful {M : Profile n m → Alloc n m} (h : Truthful q p M) :
    BivaluedMatroidRigidity.Truthful q p M := by
  intro P i r
  have := h P i r
  rwa [bundle_eq, bundle_eq] at this

theorem ef1 {P : Profile n m} {A : Alloc n m} (h : EF1 q p P A) :
    BivaluedMatroidRigidity.EF1 q p P A := by
  intro i j
  rcases h i j with h | ⟨g, hg, h⟩
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    rwa [bundle_eq, bundle_eq, ← sdiff_empty (s := BivaluedMatroidRigidity.share A j)] at h
  · have hg' : g ∈ BivaluedMatroidRigidity.share A j := BivaluedMatroidRigidity.mem_share.mpr hg
    refine ⟨{g}, singleton_subset_iff.mpr hg', by simp, ?_⟩
    rw [bundle_eq, bundle_eq] at h
    rwa [BivaluedMatroidRigidity.utility_erase q p _ hg']

theorem paretoOptimal {P : Profile n m} {A : Alloc n m} (h : ParetoOptimal q p P A) :
    BivaluedMatroidRigidity.ParetoOptimal q p P A := by
  rintro ⟨B, h₁, i, h₂⟩
  refine h ⟨B, fun i => ?_, i, ?_⟩
  · rw [bundle_eq, bundle_eq]
    exact h₁ i
  · rw [bundle_eq, bundle_eq]
    exact h₂

end Bridge

theorem not_goal : ¬ Boundless.Problems.Curated.BivaluedTruthfulEf1PoMechanism.Goal := by
  intro goal
  obtain ⟨M, tr, ef, opt⟩ := goal 2 17 (by norm_num) (by norm_num) 1 4 (by norm_num) (by norm_num)
  exact no_mechanism_of_large_odd (K := ℚ) (q := 1) (p := 4) (m := 17) (by norm_num) (by norm_num)
    le_rfl rfl ⟨M, Bridge.truthful 1 4 tr, fun P => Bridge.ef1 1 4 (ef P),
      fun P => Bridge.paretoOptimal 1 4 (opt P)⟩

end BivaluedImpossibility

end

theorem BR.solution :
    ¬ (Boundless.Problems.Curated.BivaluedTruthfulEf1PoMechanism.Goal) :=
  BivaluedImpossibility.not_goal
