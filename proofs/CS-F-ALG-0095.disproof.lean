import Boundless.Problems.Curated.MedianConstantExpectedFragility
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
A comparison involving the median can be charged once to each of a succession
of disjoint ranges of ranks. We count input permutations, with no bound on
the work or on comparisons involving any other element.
-/
namespace MedianLower
open Finset
open Boundless.Problems.Curated.MedianConstantExpectedFragility

/-- A coarse lower bound on a strip of adjacent central binomial coefficients. -/
lemma central_strip (h k : ℕ) (hh : 0 < h) (hk : 4 * h * h ≤ k)
    (d : ℕ) (hd : d ≤ h) :
    (2*k).choose k ≤ 2 * (2*k).choose (k+d) := by
  let b := fun i : ℕ => (2*k).choose (k+i)
  have step (i : ℕ) (hi : i < h) : 2*h*b i ≤ 2*h*b (i+1) + b 0 := by
    have imax : b i ≤ b 0 := by
      simpa [b] using Nat.choose_le_middle (k+i) (2*k)
    have hi' : i ≤ k := by nlinarith
    have eq : b (i+1) * (k+i+1) + b i * (2*i+1) = b i * (k+i+1) := by
      have e : b (i+1) * (k+i+1) = b i * (2*k-(k+i)) := by
        simpa only [b, Nat.add_assoc] using Nat.choose_succ_right_eq (2*k) (k+i)
      rw [e, ← Nat.mul_add, show 2*k-(k+i)+(2*i+1) = k+i+1 by omega]
    have small : 2*h*(2*i+1) ≤ k+i+1 := by nlinarith
    have w := Nat.mul_le_mul imax small
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k+i+1 by omega)
    nlinarith only [w, congrArg (fun x => 2*h*x) eq]
  have cum (i : ℕ) (hi : i ≤ h) : 2*h*b 0 ≤ 2*h*b i + i*b 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have prev := ih (by omega)
      have st := step i hi
      rw [Nat.succ_mul i (b 0)]
      omega
  change b 0 ≤ 2 * b d
  have w := cum d hd
  apply Nat.le_of_mul_le_mul_left _ hh
  nlinarith only [w, Nat.mul_le_mul_right (b 0) hd]

/-- The next outer radius for a given inner radius. -/
def radius (t : ℕ) : ℕ := 2 * (4 * (8 * (2*t+1)) * (8 * (2*t+1)))

lemma radius_gt (t : ℕ) : t < radius t := by
  unfold radius
  nlinarith

lemma strip_bound (h k : ℕ) (hh : 0 < h) (hk : 4*h*h ≤ k) :
    h * ((2*k).choose k)^2 ≤ 4 * (2*(2*k)).choose (2*k) := by
  have hhk : h ≤ k := by nlinarith
  have hs : Ico k (k+h) ⊆ range (2*k+1) := by
    intro i hi
    rw [mem_Ico] at hi
    rw [mem_range]
    omega
  rw [← Nat.sum_range_choose_sq (2*k), Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (f := fun i => 4 * (2*k).choose i ^ 2) hs)
  have hsum : h * ((2*k).choose k)^2 =
      ∑ _i ∈ Ico k (k+h), ((2*k).choose k)^2 := by
    rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, smul_eq_mul]
  rw [hsum]
  apply sum_le_sum
  intro i hi
  rw [mem_Ico] at hi
  have w := central_strip h k hh hk (i-k) (by omega)
  rw [Nat.add_sub_of_le hi.1] at w
  simpa only [mul_pow, show (2:ℕ)^2 = 4 from rfl] using Nat.pow_le_pow_left w 2

lemma broad_peak (t : ℕ) :
    2 * (2*t+1) * ((radius t).choose (radius t / 2)) ^ 2 ≤
      (2 * radius t).choose (radius t) := by
  let h := 8*(2*t+1)
  let k := 4*h*h
  have b := strip_bound h k (by unfold h; omega) le_rfl
  change 2 * (2*t+1) * ((2*k).choose (2*k / 2)) ^ 2 ≤ (2*(2*k)).choose (2*k)
  rw [Nat.mul_div_cancel_left k (by decide : 0 < 2)]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [← mul_assoc, ← mul_assoc]
  exact b

end MedianLower

namespace MedianLower
open Finset

/-- Under the uniform distribution on m-subsets of a set of size 2m, the
number on a fixed half is not concentrated in any 2t+1 possible counts. -/
lemma narrow_sets {α : Type} [DecidableEq α] (s l : Finset α) (t m : ℕ)
    (hm : m = radius t) (hs : s.card = 2*m) (hl : l ⊆ s) (hcl : l.card = m)
    (D : Finset ℕ) (hd : D.card ≤ 2*t+1) :
    2 * ((s.powersetCard m).filter (fun T => (T ∩ l).card ∈ D)).card ≤
      (s.powersetCard m).card := by
  have hc : (s \ l).card = m := by
    rw [card_sdiff_of_subset hl, hs, hcl]
    omega
  let W := s.powersetCard m
  have single (k : ℕ) :
      (W.filter (fun T => (T ∩ l).card = k)).card ≤ (m.choose (m/2)) ^ 2 := by
    by_cases h : k ≤ m
    · let R := l.powersetCard k ×ˢ (s \ l).powersetCard (m-k)
      have a : (W.filter (fun T => (T ∩ l).card = k)).card ≤ R.card := by
        apply card_le_card_of_injOn (fun T : Finset α => (T ∩ l, T \ l))
        · intro T hT
          obtain ⟨hT,he⟩ := mem_filter.mp hT
          obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
          refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, he⟩, ?_⟩
          refine mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro z hz
            obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
            exact mem_sdiff.mpr ⟨sub hz,hz'⟩
          · have eq := card_inter_add_card_sdiff T l
            change (T \ l).card = m-k
            omega
        · intro X _ Y _ eq
          have eq' := congrArg (fun p : Finset α × Finset α => p.2 ∪ p.1) eq
          simpa only [sdiff_union_inter] using eq'
      dsimp [R] at a
      rw [card_product, card_powersetCard, card_powersetCard, hc, hcl, Nat.choose_symm h] at a
      rw [pow_two]
      exact le_trans a (Nat.mul_le_mul (Nat.choose_le_middle k m) (Nat.choose_le_middle k m))
    · have hnil : W.filter (fun T => (T ∩ l).card = k) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T hT
        have e := (mem_filter.mp hT).2
        have sub := card_le_card (inter_subset_right (s₁ := T) (s₂ := l))
        omega
      simp [hnil]
  rw [← sum_card_fiberwise_eq_card_filter (s.powersetCard m) D (fun T => (T ∩ l).card),
    card_powersetCard, hs]
  have b := sum_le_card_nsmul D (fun k => (W.filter (fun T => (T ∩ l).card = k)).card)
    ((m.choose (m/2)) ^ 2) (fun k _ => single k)
  rw [smul_eq_mul] at b
  refine le_trans (Nat.mul_le_mul_left 2 (le_trans b (Nat.mul_le_mul_right _ hd))) ?_
  rw [← mul_assoc]
  subst m
  exact broad_peak t

/-- Summing over fibers transfers a cardinality bound through a uniform map. -/
lemma uniform_transfer {α β : Type} [DecidableEq β] (A : Finset α) (B : Finset β)
    (f : α → β) (hf : ∀ x ∈ A, f x ∈ B)
    (he : ∀ u ∈ B, ∀ v ∈ B, (A.filter (fun x => f x = u)).card ≤
      (A.filter (fun x => f x = v)).card)
    (p : β → Prop) [DecidablePred p]
    (hp : 2 * (B.filter p).card ≤ B.card) :
    2 * (A.filter (fun x => p (f x))).card ≤ A.card := by
  by_cases hA : A.Nonempty
  · obtain ⟨a,ha⟩ := hA
    let r := (A.filter (fun x => f x = f a)).card
    have h (C : Finset β) (hC : C ⊆ B) :
        (A.filter (fun x => f x ∈ C)).card = C.card * r := by
      rw [← sum_card_fiberwise_eq_card_filter A C f, ← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro z hz
      exact le_antisymm (he z (hC hz) _ (hf a ha)) (he _ (hf a ha) z (hC hz))
    have lhs := h (B.filter p) (filter_subset _ _)
    have rhs := h B (Subset.refl _)
    have eq : A.filter (fun x => f x ∈ B.filter p) = A.filter (fun x => p (f x)) := by
      apply filter_congr
      intro x hx
      simp only [mem_filter, hf x hx, true_and]
    rw [eq] at lhs
    rw [filter_true_of_mem hf] at rhs
    rw [lhs, rhs, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hp
  · simp [not_nonempty_iff_eq_empty.mp hA]

end MedianLower

namespace MedianLower
open Finset

/-- Relabel a chosen set of ranks in order, permuting only within an ambient set. -/
lemma reorder {α : Type} [LinearOrder α] [Fintype α] (s u v : Finset α)
    (hu : u ⊆ s) (hv : v ⊆ s) (h : u.card = v.card) :
    ∃ e : Equiv.Perm α, (∀ x ∉ s, e x = x) ∧ u.image e = v ∧
      (∀ x ∈ u, ∀ y ∈ u, e x < e y ↔ x < y) := by
  let a : u ≃o v := (u.orderIsoOfFin h).symm.trans (v.orderIsoOfFin rfl)
  let b : ↥(s \ u) ≃ ↥(s \ v) := equivOfCardEq (by
    rw [card_sdiff_of_subset hu, card_sdiff_of_subset hv, h])
  let f : α → α := fun x =>
    if hx : x ∈ u then a ⟨x,hx⟩
    else if hy : x ∈ s \ u then b ⟨x,hy⟩ else x
  have au (x : α) (hx : x ∈ u) : f x = (a ⟨x,hx⟩).val := by simp [f,hx]
  have bu (x : α) (hx : x ∈ s \ u) : f x = (b ⟨x,hx⟩).val := by
    dsimp [f]
    rw [dite_eq_right (mem_sdiff.mp hx).2, dite_eq_left hx]
  have out (x : α) (hx : x ∉ s) : f x = x := by
    have hx' : x ∉ u := fun hw => hx (hu hw)
    simp [f,hx',hx]
  have sur : Function.Surjective f := by
    intro y
    by_cases hy : y ∈ v
    · let x := a.symm ⟨y,hy⟩
      refine ⟨x.val, (au x.val x.property).trans ?_⟩
      exact congrArg Subtype.val (a.apply_symm_apply ⟨y,hy⟩)
    by_cases hs : y ∈ s
    · have hsy : y ∈ s \ v := mem_sdiff.mpr ⟨hs,hy⟩
      let x := b.symm ⟨y,hsy⟩
      refine ⟨x.val, (bu x.val x.property).trans ?_⟩
      exact congrArg Subtype.val (b.apply_symm_apply ⟨y,hsy⟩)
    exact ⟨y, out y hs⟩
  let e : Equiv.Perm α := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp sur)
  refine ⟨e, out, ?_, ?_⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      change f x ∈ v
      rw [au x hx]
      exact (a ⟨x,hx⟩).property
    · intro hy
      let x := a.symm ⟨y,hy⟩
      exact mem_image.mpr ⟨x.val, x.property,
        (au x.val x.property).trans (congrArg Subtype.val (a.apply_symm_apply ⟨y,hy⟩))⟩
  · intro x hx y hy
    change f x < f y ↔ x < y
    rw [au x hx, au y hy]
    exact a.lt_iff_lt

variable {n : ℕ}
abbrev OrderInput (n : ℕ) := Equiv.Perm (Fin n)

/-- An input collection is closed under any relabeling of ranks within s
which preserves all comparisons among the positions in V. -/
def ClosedRanks (A : Finset (OrderInput n)) (s V : Finset (Fin n)) : Prop :=
  ∀ π ∈ A, ∀ e : OrderInput n, (∀ x ∉ s, e x = x) →
    (∀ i ∈ V, ∀ j ∈ V, e (π i) < e (π j) ↔ π i < π j) → π.trans e ∈ A

lemma rank_uniform (A : Finset (OrderInput n)) (s V : Finset (Fin n))
    (hs : ClosedRanks A s V) (u v : Finset (Fin n)) (hu : u ⊆ s) (hv : v ⊆ s)
    (he : u.card = v.card) :
    (A.filter (fun π : OrderInput n => V.image π = u)).card ≤
    (A.filter (fun π : OrderInput n => V.image π = v)).card := by
  obtain ⟨e,fix,im,iso⟩ := reorder s u v hu hv he
  apply card_le_card_of_injOn (fun π : OrderInput n => π.trans e)
  · intro π hπ
    obtain ⟨hπ,eq⟩ := mem_filter.mp hπ
    refine mem_filter.mpr ⟨hs π hπ e fix ?_, ?_⟩
    · intro i hi j hj
      apply iso
      · rw [← eq]
        exact mem_image_of_mem _ hi
      · rw [← eq]
        exact mem_image_of_mem _ hj
    · change V.image (e ∘ π) = v
      rw [← image_image, eq, im]
  · intro π _ σ _ eq
    apply Equiv.ext
    intro x
    have hw := congrArg (fun w : OrderInput n => w x) eq
    exact e.injective hw

end MedianLower

namespace MedianLower
open Finset
variable {n : ℕ}

/-- Ranks at distance at most r from z. -/
def band (z : Fin n) (r : ℕ) : Finset (Fin n) :=
  univ.filter (fun x : Fin n => z.val ≤ x.val+r ∧ x.val ≤ z.val+r)

@[simp] lemma in_band {z x : Fin n} {r : ℕ} :
    x ∈ band z r ↔ z.val ≤ x.val+r ∧ x.val ≤ z.val+r := by simp [band]

@[simp] lemma center_band (z : Fin n) (r : ℕ) : z ∈ band z r := by simp

lemma band_mono (z : Fin n) {r r' : ℕ} (h : r ≤ r') : band z r ⊆ band z r' := by
  intro x hx
  rw [in_band] at *
  omega

lemma band_size (z : Fin n) (m : ℕ) (a : m ≤ z.val) (b : z.val+m < n) :
    (band z m).card = 2*m+1 ∧
    (((band z m).erase z).filter (fun x => x < z)).card = m := by
  let left : Fin n := ⟨z.val-m, by omega⟩
  let right : Fin n := ⟨z.val+m,b⟩
  have i : band z m = Icc left right := by
    ext x
    simp only [in_band, mem_Icc, Fin.le_def, left, right]
    omega
  have j : ((band z m).erase z).filter (fun x => x < z) = Ico left z := by
    ext x
    simp only [mem_filter, mem_erase, in_band, mem_Ico, Fin.le_def, Fin.lt_def, left]
    omega
  rw [j, i, Fin.card_Icc, Fin.card_Ico]
  dsimp [left, right]
  omega

lemma count_lt (T : Finset (Fin n)) (x y : Fin n) (t : ℕ) (h : x.val ≤ y.val+t) :
    (T.filter (· < x)).card ≤ (T.filter (· < y)).card + t := by
  have ss : T.filter (· < x) ⊆ T.filter (· < y) ∪ Ico y x := by
    intro a ha
    obtain ⟨ha,hx⟩ := mem_filter.mp ha
    by_cases hy : a < y
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨ha,hy⟩))
    exact mem_union.mpr (.inr (mem_Ico.mpr ⟨le_of_not_gt hy,hx⟩))
  have hh := le_trans (card_le_card ss) (card_union_le _ _)
  rw [Fin.card_Ico] at hh
  omega

/-- Partition by a finite statistic and sum a linear inequality over its fibers. -/
lemma by_stat {α β : Type} [DecidableEq β] [Fintype β] (A : Finset α) (k : α → β)
    (f : α → ℕ) (a b : ℕ)
    (h : ∀ z, a * (A.filter (fun x => k x = z)).card ≤
      b * ∑ x ∈ A with k x = z, f x) :
    a * A.card ≤ b * ∑ x ∈ A, f x := by
  have e := sum_le_sum (s := univ) (fun z _ => h z)
  rw [← mul_sum, ← mul_sum, sum_fiberwise, sum_card_fiberwise_eq_card_filter] at e
  simpa using e

/-- Uniformity of the relative rank sample gives a bound even when the
opponent j has already participated in arbitrary comparisons inside V. -/
lemma opponent (A : Finset (OrderInput n)) (s V : Finset (Fin n))
    (z j : Fin n) (t m : ℕ)
    (hm : m = radius t) (hsize : s.card = 2*m)
    (hlo : (s.filter (· < z)).card = m) (hV : V.card = m) (hj : j ∈ V)
    (hv : ∀ π ∈ A, V.image π ⊆ s)
    (hstable : ClosedRanks A s V) :
    A.card ≤ 2 * ∑ π ∈ A, if π j ∈ band z t then 0 else 1 := by
  let key := fun π : OrderInput n => V.filter (fun i => π i < π j)
  rw [← one_mul A.card]
  apply by_stat A key _ 1 2
  intro R
  let C := A.filter (fun π : OrderInput n => key π = R)
  have hclosed : ClosedRanks C s V := by
    intro π hπ e fix ord
    obtain ⟨hπ,hr⟩ := mem_filter.mp hπ
    refine mem_filter.mpr ⟨hstable π hπ e fix ord, ?_⟩
    rw [← hr]
    exact filter_congr (fun i hi => ord i hi j hj)
  let f := fun π : OrderInput n => V.image π
  have hmap : ∀ π ∈ C, f π ∈ s.powersetCard m := by
    intro π hπ
    exact mem_powersetCard.mpr ⟨hv π (mem_filter.mp hπ).1,
      (card_image_of_injective V π.injective).trans hV⟩
  let l := s.filter (· < z)
  let D := Icc (R.card - t) (R.card + t)
  have hd : D.card ≤ 2*t+1 := by
    unfold D
    rw [Nat.card_Icc]
    omega
  let p := fun T : Finset (Fin n) => (T ∩ l).card ∈ D
  have hbound : 2 * (C.filter (fun π => p (f π))).card ≤ C.card := by
    refine uniform_transfer C _ f hmap ?_ p
      (narrow_sets s l t m hm hsize (filter_subset _ _) hlo D hd)
    intro u hu v hv'
    obtain ⟨hu,hu'⟩ := mem_powersetCard.mp hu
    obtain ⟨hv',hv''⟩ := mem_powersetCard.mp hv'
    exact rank_uniform C s V hclosed u v hu hv' (hu'.trans hv''.symm)
  have near : C.filter (fun π : OrderInput n => π j ∈ band z t) ⊆
      C.filter (fun π => p (f π)) := by
    intro π hπ
    obtain ⟨hπ,hclose⟩ := mem_filter.mp hπ
    refine mem_filter.mpr ⟨hπ, ?_⟩
    have sub : f π ⊆ s := (mem_powersetCard.mp (hmap π hπ)).1
    have el : f π ∩ l = (f π).filter (· < z) := by
      ext x
      simp only [mem_inter, mem_filter, l]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,sub h.1,h.2⟩⟩
    have er : ((f π).filter (· < π j)).card = R.card := by
      unfold f
      rw [filter_image, card_image_of_injective _ π.injective]
      exact congrArg Finset.card (mem_filter.mp hπ).2
    obtain ⟨a,b⟩ := in_band.mp hclose
    have e1 := count_lt (f π) z (π j) t a
    have e2 := count_lt (f π) (π j) z t b
    unfold p D
    rw [el, mem_Icc]
    omega
  have hnear := (Nat.mul_le_mul_left 2 (card_le_card near)).trans hbound
  change 1 * C.card ≤ 2 * ∑ π ∈ C, if π j ∈ band z t then 0 else 1
  have e := card_filter_add_card_filter_not (s := C) (fun π : OrderInput n => π j ∈ band z t)
  have hfar : ∑ π ∈ C, (if π j ∈ band z t then 0 else 1 : ℕ) =
      (C.filter (fun π : OrderInput n => π j ∉ band z t)).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro π _
    by_cases h : π j ∈ band z t <;> simp [h]
  rw [hfar, one_mul]
  omega

end MedianLower

namespace MedianLower
open Finset
variable {n : ℕ} {A : Finset (OrderInput n)} {z : Fin n} {m : ℕ} {P S : Finset (Fin n)}

/-- P is the set of positions whose ranks lie in the band, and S consists of
the positions already seen in comparisons internal to the band. On the
ongoing paths none of S is the median. The closure property records exactly
what can be changed without disturbing the comparison transcript. -/
structure Pool (A : Finset (OrderInput n)) (z : Fin n) (m : ℕ)
    (P S : Finset (Fin n)) : Prop where
  sub : S ⊆ P
  size : P.card = 2*m+1
  inside : ∀ π ∈ A, ∀ k, π k ∈ band z m ↔ k ∈ P
  avoid : ∀ π ∈ A, ∀ k ∈ S, π k ≠ z
  closed : ∀ π ∈ A, ∀ e : OrderInput n, (∀ x ∉ band z m, e x = x) →
    (∀ k ∈ S, e (π k) ≠ z) →
    (∀ i ∈ S, ∀ j ∈ S, e (π i) < e (π j) ↔ π i < π j) → π.trans e ∈ A

lemma stays {s : Finset (Fin n)} {e : OrderInput n}
    (fix : ∀ x ∉ s, e x = x) (x : Fin n) : e x ∈ s ↔ x ∈ s := by
  by_cases a : x ∈ s
  · have b : e x ∈ s := by
      by_contra h
      exact h ((e.injective (fix _ h)).symm ▸ a)
    exact iff_of_true b a
  rw [fix _ a]

lemma Pool.unknown (pool : Pool A z m P S) {π : OrderInput n} (hπ : π ∈ A) :
    π.symm z ∈ P \ S := by
  apply mem_sdiff.mpr
  constructor
  · rw [← pool.inside π hπ]
    simp
  · exact fun hx => pool.avoid π hπ _ hx (π.apply_symm_apply z)

/-- The median is uniform on the unseen positions. -/
lemma Pool.exchange (pool : Pool A z m P S)
    (i j : Fin n) (hi : i ∈ P \ S) (hj : j ∈ P \ S) :
    (A.filter (fun π : OrderInput n => π.symm z = i)).card ≤
      (A.filter (fun π : OrderInput n => π.symm z = j)).card := by
  obtain ⟨hip,his⟩ := mem_sdiff.mp hi
  obtain ⟨hjp,hjs⟩ := mem_sdiff.mp hj
  apply card_le_card_of_injOn (fun π : OrderInput n => (Equiv.swap i j).trans π)
  · intro π hπ
    obtain ⟨hπ,med⟩ := mem_filter.mp hπ
    have pi : π i ∈ band z m := (pool.inside π hπ _).mpr hip
    have pj : π j ∈ band z m := (pool.inside π hπ _).mpr hjp
    let e := Equiv.swap (π i) (π j)
    have fx (k : Fin n) (hk : k ∈ S) : e (π k) = π k := by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact fun h => his (π.injective h ▸ hk)
      · exact fun h => hjs (π.injective h ▸ hk)
    have tr : (Equiv.swap i j).trans π = π.trans e := by
      apply Equiv.ext
      intro k
      by_cases a : k = i
      · subst k; simp [e]
      by_cases b : k = j
      · subst k; simp [e]
      simp [e, Equiv.swap_apply_of_ne_of_ne a b, Equiv.swap_apply_of_ne_of_ne
        (π.injective.ne a) (π.injective.ne b)]
    apply mem_filter.mpr
    constructor
    · change (Equiv.swap i j).trans π ∈ A
      rw [tr]
      refine pool.closed π hπ e ?_ ?_ ?_
      · intro x hx
        exact Equiv.swap_apply_of_ne_of_ne (fun eq => hx (eq.symm ▸ pi)) (fun eq => hx (eq.symm ▸ pj))
      · intro k hk
        rw [fx k hk]
        exact pool.avoid π hπ k hk
      · intro k hk l hl
        rw [fx k hk, fx l hl]
    · rw [Equiv.symm_apply_eq]
      simpa using (π.symm_apply_eq.mp med)
  · intro π _ σ _ eq
    apply Equiv.ext
    intro k
    have eq' := congrArg (fun w : OrderInput n => w ((Equiv.swap i j).symm k)) eq
    simpa using eq'

lemma Pool.ratio (pool : Pool A z m P S) (Q : Finset (Fin n))
    (hQ : S ⊆ Q) (hsmall : S.card < m) :
    (P \ S).card * (A.filter (fun π : OrderInput n => π.symm z ∉ Q)).card =
      (P \ Q).card * A.card := by
  let f := fun π : OrderInput n => π.symm z
  have hU : 0 < (P \ S).card := by
    rw [card_sdiff_of_subset pool.sub, pool.size]
    omega
  obtain ⟨i,hi⟩ := card_pos.mp hU
  let r := (A.filter (fun π => f π = i)).card
  have same (X : Finset (Fin n)) (hX : X ⊆ P \ S) :
      (A.filter (fun π => f π ∈ X)).card = X.card * r := by
    rw [← sum_card_fiberwise_eq_card_filter A X f, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl ?_
    intro j hj
    exact le_antisymm (pool.exchange _ _ (hX hj) hi) (pool.exchange _ _ hi (hX hj))
  have h1 := same (P \ S) (Subset.refl _)
  rw [filter_true_of_mem (fun _ h => pool.unknown h)] at h1
  have h2 := same (P \ Q) (sdiff_subset_sdiff (Subset.refl _) hQ)
  have e : A.filter (fun π => f π ∈ P \ Q) =
      A.filter (fun π : OrderInput n => π.symm z ∉ Q) := by
    apply filter_congr
    intro π hπ
    exact ⟨fun h => (mem_sdiff.mp h).2, fun h => mem_sdiff.mpr
      ⟨(mem_sdiff.mp (pool.unknown hπ)).1,h⟩⟩
  rw [e] at h2
  rw [h2, h1]
  ring

end MedianLower

namespace MedianLower
open Finset
variable {n : ℕ} {A : Finset (OrderInput n)} {z : Fin n} {m : ℕ} {P S : Finset (Fin n)}

/-- A point is charged if the comparison has the median as one endpoint
and the other endpoint in the specified band. -/
def point (z : Fin n) (r : ℕ) (a b : Fin n) : ℕ :=
  if (a = z ∧ b ∈ band z r) ∨ (b = z ∧ a ∈ band z r) then 1 else 0

def gain (z : Fin n) (t m : ℕ) (i j : Fin n) (π : OrderInput n) : ℕ :=
  point z m (π i) (π j) - point z t (π i) (π j)

lemma gain_comm (z : Fin n) (t m : ℕ) (i j : Fin n) (π : OrderInput n) :
    gain z t m i j π = gain z t m j i π := by
  unfold gain point
  simp only [or_comm]

lemma Pool.fresh (pool : Pool A z m P S) (t : ℕ) (hm : m = radius t)
    (left : m ≤ z.val) (right : z.val+m < n)
    (hsmall : S.card < m) (i j : Fin n) (ne : i ≠ j) (hj : j ∈ P) :
    (A.filter (fun π : OrderInput n => π.symm z = i)).card ≤
      2 * ∑ π ∈ A with π.symm z = i, gain z t m i j π := by
  let C := A.filter (fun π : OrderInput n => π.symm z = i)
  change C.card ≤ 2 * ∑ π ∈ C, gain z t m i j π
  by_cases hC : C.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hC]
  obtain ⟨ρ,hρ⟩ := hC
  obtain ⟨hρ,he⟩ := mem_filter.mp hρ
  have hi := pool.unknown hρ
  rw [he] at hi
  obtain ⟨hip,his⟩ := mem_sdiff.mp hi
  have sub : insert j S ⊆ P.erase i := by
    intro k hk
    rw [mem_insert] at hk
    rcases hk with rfl | hk
    · exact mem_erase.mpr ⟨ne.symm,hj⟩
    exact mem_erase.mpr ⟨fun e => his (e ▸ hk),pool.sub hk⟩
  have small : (insert j S).card ≤ m := by
    have := card_insert_le j S
    omega
  have large : m ≤ (P.erase i).card := by
    rw [card_erase_of_mem hip, pool.size]
    omega
  obtain ⟨V,hV,hV',sz⟩ := exists_subsuperset_card_eq sub small large
  let s := (band z m).erase z
  have av (π : OrderInput n) (hπ : π ∈ C) : π i = z :=
    (π.symm_apply_eq.mp (mem_filter.mp hπ).2).symm
  have subV : S ⊆ V := (subset_insert _ _).trans hV
  have vals : ∀ π ∈ C, V.image π ⊆ s := by
    intro π hπ x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨kne,kp⟩ := mem_erase.mp (hV' hk)
    refine mem_erase.mpr ⟨?_, (pool.inside π (mem_filter.mp hπ).1 k).mpr kp⟩
    exact fun e => kne (π.injective (e.trans (av π hπ).symm))
  have closed : ClosedRanks C s V := by
    intro π hπ e fix ord
    have hA := (mem_filter.mp hπ).1
    have ez : e z = z := fix z (notMem_erase _ _)
    refine mem_filter.mpr ⟨pool.closed π hA e ?_ ?_ ?_, ?_⟩
    · intro k hk
      exact fix k (fun h => hk (mem_erase.mp h).2)
    · intro k hk eq
      exact pool.avoid π hA k hk (e.injective (eq.trans ez.symm))
    · exact fun k hk l hl => ord k (subV hk) l (subV hl)
    · rw [Equiv.symm_apply_eq, Equiv.trans_apply, av π hπ, ez]
  have ⟨szB,szL⟩ := band_size z m left right
  have szs : s.card = 2*m := by
    unfold s
    rw [card_erase_of_mem (center_band _ _), szB]
    omega
  have main := opponent C s V z j t m hm szs szL sz (hV (mem_insert_self _ _)) vals closed
  have eq : (∑ π ∈ C, gain z t m i j π) =
      ∑ π ∈ C, if π j ∈ band z t then 0 else 1 := by
    apply sum_congr rfl
    intro π hπ
    have q := (pool.inside π (mem_filter.mp hπ).1 j).mpr hj
    have neq : π j ≠ z := fun e => ne (π.injective ((av π hπ).trans e.symm))
    by_cases h : π j ∈ band z t <;> simp only [gain, point, av π hπ, q, neq, h] <;> simp
  rw [eq]
  exact main

end MedianLower

namespace MedianLower
open Finset

variable {n : ℕ} {A : Finset (OrderInput n)} {z : Fin n} {m : ℕ} {P S : Finset (Fin n)}

def advance (P S : Finset (Fin n)) (i j : Fin n) :=
  if i ∈ P ∧ j ∈ P then insert i (insert j S) else S

lemma old_seen (P S : Finset (Fin n)) (i j : Fin n) : S ⊆ advance P S i j := by
  intro k hk
  unfold advance
  split <;> simp [hk]

lemma Pool.new_seen (pool : Pool A z m P S) (i j : Fin n) : advance P S i j ⊆ P := by
  unfold advance
  split
  · rename_i h
    exact insert_subset h.1 (insert_subset h.2 pool.sub)
  exact pool.sub

lemma fixed_cmp {e : OrderInput n} (fix : ∀ x ∉ band z m, e x = x)
    (a b : Fin n) (ho : ¬ (a ∈ band z m ∧ b ∈ band z m)) :
    e a < e b ↔ a < b := by
  have ha := stays fix a
  have hb := stays fix b
  by_cases ax : a ∈ band z m
  · have bx : b ∉ band z m := fun h => ho ⟨ax,h⟩
    rw [fix b bx, Fin.lt_def, Fin.lt_def]
    have aa := ha.mpr ax
    simp only [in_band] at aa ax bx
    omega
  rw [fix a ax]
  by_cases bx : b ∈ band z m
  · have bb := hb.mpr bx
    simp only [in_band] at bb ax bx
    rw [Fin.lt_def, Fin.lt_def]
    omega
  rw [fix b bx]

/-- Paths not charged here continue into the appropriate subtree. -/
def remaining (A : Finset (OrderInput n)) (z : Fin n) (Q : Finset (Fin n)) :=
  A.filter (fun π : OrderInput n => π.symm z ∉ Q)

lemma Pool.child (pool : Pool A z m P S) (i j : Fin n)
    (p : OrderInput n → Prop) [DecidablePred p]
    (det : ∀ π σ : OrderInput n, (σ i < σ j ↔ π i < π j) → p π → p σ) :
    Pool ((remaining A z (advance P S i j)).filter p) z m P (advance P S i j) := by
  refine ⟨pool.new_seen i j, pool.size, ?_, ?_, ?_⟩
  · intro π hπ
    exact pool.inside π (mem_filter.mp (mem_filter.mp hπ).1).1
  · intro π hπ k hk eq
    have e : π.symm z = k := π.symm_apply_eq.mpr eq.symm
    exact (mem_filter.mp (mem_filter.mp hπ).1).2 (e.symm ▸ hk)
  intro π hπ e fix avoid ord
  obtain ⟨hπ,hp⟩ := mem_filter.mp hπ
  have hA := (mem_filter.mp hπ).1
  have old := old_seen P S i j
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨pool.closed π hA e fix ?_ ?_, ?_⟩, det π _ ?_ hp⟩
  · exact fun k hk => avoid k (old hk)
  · exact fun a ha b hb => ord a (old ha) b (old hb)
  · intro h
    exact avoid _ h ((π.trans e).apply_symm_apply z)
  · by_cases both : i ∈ P ∧ j ∈ P
    · exact ord i (by simp [advance,both]) j (by simp [advance,both])
    · exact fixed_cmp fix (π i) (π j) (fun h => both
        ⟨(pool.inside π hA i).mp h.1,(pool.inside π hA j).mp h.2⟩)

/-- A newly seen median charges the current annulus on at least half of
its input permutations. We do not need to charge any later comparison. -/
lemma Pool.enter (pool : Pool A z m P S) (t : ℕ) (hm : m = radius t)
    (left : m ≤ z.val) (right : z.val+m < n)
    (hsmall : S.card < m) (i j : Fin n) (ne : i ≠ j) :
    A.card ≤ 2 * ∑ π ∈ A, gain z t m i j π +
      (remaining A z (advance P S i j)).card := by
  let Q := advance P S i j
  let H := A.filter (fun π : OrderInput n => π.symm z ∈ Q)
  have bound : 1 * H.card ≤ 2 * ∑ π ∈ H, gain z t m i j π := by
    apply by_stat H (fun π : OrderInput n => π.symm z) _ 1 2
    intro k
    rw [one_mul]
    by_cases hk : k ∈ Q ∧ k ∉ S
    swap
    · have empty : H.filter (fun π : OrderInput n => π.symm z = k) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro π hπ
        obtain ⟨hπ,he⟩ := mem_filter.mp hπ
        obtain ⟨hA,hQ⟩ := mem_filter.mp hπ
        exact hk (he ▸ And.intro hQ (mem_sdiff.mp (pool.unknown hA)).2)
      simp [empty]
    have hboth : i ∈ P ∧ j ∈ P := by
      by_contra h
      have e : Q = S := ite_eq_right h
      exact hk.2 (e ▸ hk.1)
    have eq : H.filter (fun π : OrderInput n => π.symm z = k) =
        A.filter (fun π : OrderInput n => π.symm z = k) := by
      ext π
      simp only [H,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hk.1⟩,h.2⟩⟩
    rw [eq]
    have alt : k = i ∨ k = j := by
      simpa [Q,advance,hboth,hk.2] using hk.1
    rcases alt with rfl | rfl
    · exact pool.fresh t hm left right hsmall _ _ ne hboth.2
    · simp_rw [gain_comm z t m i _]
      exact pool.fresh t hm left right hsmall _ _ ne.symm hboth.1
  rw [one_mul] at bound
  have sub : H ⊆ A := filter_subset _ _
  have hle := Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (f := gain z t m i j) sub)
  have cnt : H.card + (remaining A z Q).card = A.card :=
    card_filter_add_card_filter_not (s := A) (fun π : OrderInput n => π.symm z ∈ Q)
  exact cnt.symm.le.trans (Nat.add_le_add_right (bound.trans hle) _)

end MedianLower

namespace MedianLower
open Finset
open Boundless.Problems.Curated.MedianConstantExpectedFragility
variable {n : ℕ} {A : Finset (OrderInput n)} {z : Fin n} {m : ℕ} {P S : Finset (Fin n)}

lemma Pool.terminal (pool : Pool A z m P S) (small : S.card < m)
    (x : Fin n) (correct : ∀ π ∈ A, π x = z) : A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro π hπ
  have many : 1 < (P \ S).card := by
    rw [card_sdiff_of_subset pool.sub, pool.size]
    omega
  have hx : π.symm z = x := π.symm_apply_eq.mpr (correct π hπ).symm
  have hin : x ∈ P \ S := hx ▸ pool.unknown hπ
  have pos : 0 < ((P \ S).erase x).card := by rw [card_erase_of_mem hin]; omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨ne,hy⟩ := mem_erase.mp hy
  have pos' : 0 < (A.filter (fun σ : OrderInput n => σ.symm z = x)).card :=
    card_pos.mpr ⟨π, mem_filter.mpr ⟨hπ,hx⟩⟩
  obtain ⟨σ,hσ⟩ := card_pos.mp (lt_of_lt_of_le pos' (pool.exchange x y hin hy))
  obtain ⟨hσ,hmed⟩ := mem_filter.mp hσ
  exact ne (hmed.symm.trans (σ.symm_apply_eq.mpr (correct σ hσ).symm))

lemma update_count {u v a b k h c : ℕ} (hv : 0 < v)
    (ratio : u*b = v*a) (enter : a ≤ 2*h+b)
    (next : v*b ≤ 2*v*c + k*b) : u*a ≤ 2*u*(h+c) + k*a := by
  have aux : u*b ≤ 2*u*c + k*a := by
    apply Nat.le_of_mul_le_mul_left _ hv
    calc
      v*(u*b) = u*(v*b) := by ring
      _ ≤ u*(2*v*c + k*b) := Nat.mul_le_mul_left _ next
      _ = 2*v*u*c + k*(u*b) := by ring
      _ = v*(2*u*c + k*a) := by rw [ratio]; ring
  calc
    u*a ≤ u*(2*h+b) := Nat.mul_le_mul_left _ enter
    _ = 2*u*h + u*b := by ring
    _ ≤ 2*u*h + (2*u*c+k*a) := Nat.add_le_add_left aux _
    _ = _ := by ring

/-- Count comparisons against ranks in the annulus between t and m. -/
def charge (z : Fin n) (t m : ℕ) : CompTree n → OrderInput n → ℕ
  | .leaf _, _ => 0
  | .branch i j _ l r, π =>
    gain z t m i j π + if π i < π j then charge z t m l π else charge z t m r π

lemma split_sum {α : Type} (A : Finset α) (p : α → Prop) [DecidablePred p]
    (a b : α → ℕ) :
    (∑ x ∈ A with p x, a x) + (∑ x ∈ A with ¬ p x, b x) =
      ∑ x ∈ A, if p x then a x else b x := by
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

/-- The potential u - (m+1), where u is the number of unseen positions,
drops by a quantity paid for by the comparisons at each internal node. -/
lemma charge_bound (z : Fin n) (t m : ℕ) (hm : m = radius t)
    (left : m ≤ z.val) (right : z.val+m < n)
    (T : CompTree n) (pool : Pool A z m P S)
    (correct : ∀ π ∈ A, π (T.eval π) = z) :
    (P \ S).card * A.card ≤ 2 * (P \ S).card * (∑ π ∈ A, charge z t m T π) +
      (m+1) * A.card := by
  induction T generalizing A S with
  | leaf x =>
    by_cases h : S.card < m
    · rw [pool.terminal h x correct]
      simp
    have small : (P \ S).card ≤ m+1 := by
      rw [card_sdiff_of_subset pool.sub, pool.size]
      omega
    exact le_trans (Nat.mul_le_mul_right _ small) (Nat.le_add_left _ _)
  | branch i j ne l r il ir =>
    by_cases h : S.card < m
    swap
    · have small : (P \ S).card ≤ m+1 := by
        rw [card_sdiff_of_subset pool.sub, pool.size]
        omega
      exact le_trans (Nat.mul_le_mul_right _ small) (Nat.le_add_left _ _)
    let Q := advance P S i j
    let B := remaining A z Q
    let p := fun π : OrderInput n => π i < π j
    let rest := fun π : OrderInput n =>
      if p π then charge z t m l π else charge z t m r π
    have bsub : B ⊆ A := filter_subset _ _
    have cl : ∀ π ∈ B.filter p, π (l.eval π) = z := by
      intro π hπ
      obtain ⟨hπ,hp⟩ := mem_filter.mp hπ
      have hh := correct π (bsub hπ)
      change π i < π j at hp
      simpa [CompTree.eval,hp] using hh
    have cr : ∀ π ∈ B.filter (fun π => ¬ p π), π (r.eval π) = z := by
      intro π hπ
      obtain ⟨hπ,hp⟩ := mem_filter.mp hπ
      have hh := correct π (bsub hπ)
      change ¬ π i < π j at hp
      simpa only [CompTree.eval,hp,↓reduceIte] using hh
    have bl := il (pool.child i j p (fun _ _ a => a.mpr)) cl
    have br := ir (pool.child i j (fun π => ¬ p π) (fun _ _ a => mt a.mp)) cr
    have next : (P \ Q).card * B.card ≤
        2 * (P \ Q).card * (∑ π ∈ B, rest π) + (m+1) * B.card := by
      have w := Nat.add_le_add bl br
      rw [← mul_add, add_add_add_comm, ← mul_add, ← mul_add,
          card_filter_add_card_filter_not, split_sum] at w
      exact w
    have vpos : 0 < (P \ Q).card := by
      have hsub : Q ⊆ P := pool.new_seen i j
      rw [card_sdiff_of_subset hsub, pool.size]
      have q : Q.card ≤ S.card+2 := by
        unfold Q advance
        split
        · have h₁ := card_insert_le i (insert j S)
          have h₂ := card_insert_le j S
          omega
        omega
      exact Nat.sub_pos_of_lt (show Q.card < 2*m+1 by omega)
    have ub := update_count vpos (pool.ratio Q (old_seen _ _ _ _) h)
      (pool.enter t hm left right h i j ne) next
    have le : (∑ π ∈ A, gain z t m i j π) + (∑ π ∈ B, rest π) ≤
        ∑ π ∈ A, charge z t m (.branch i j ne l r) π := by
      simp only [charge, sum_add_distrib]
      exact Nat.add_le_add_left (sum_le_sum_of_subset (f := rest) bsub) _
    exact ub.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)

end MedianLower

namespace MedianLower
open Finset
open Boundless.Problems.Curated.MedianConstantExpectedFragility
variable {n : ℕ}

def places (z : Fin n) (m : ℕ) (π : OrderInput n) := (band z m).image π.symm

@[simp] lemma mem_places (z : Fin n) (m : ℕ) (π : OrderInput n) (i : Fin n) :
    i ∈ places z m π ↔ π i ∈ band z m := by
  constructor
  · intro hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    rwa [π.apply_symm_apply]
  intro hi
  exact mem_image.mpr ⟨_,hi,π.symm_apply_apply i⟩

lemma annulus (z : Fin n) (t m : ℕ) (hm : m = radius t)
    (left : m ≤ z.val) (right : z.val+m < n)
    (T : CompTree n) (correct : ∀ π : OrderInput n, π (T.eval π) = z) :
    Fintype.card (OrderInput n) ≤ 6 * ∑ π : OrderInput n, charge z t m T π := by
  rw [← card_univ, ← one_mul (univ : Finset (OrderInput n)).card]
  apply by_stat univ (places z m) _ 1 6
  intro P
  let A := univ.filter (fun π : OrderInput n => places z m π = P)
  change 1 * A.card ≤ 6 * ∑ π ∈ A, charge z t m T π
  by_cases hex : A.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hex]
  obtain ⟨π,hπ⟩ := hex
  have cardP : P.card = 2*m+1 := by
    rw [← (mem_filter.mp hπ).2]
    unfold places
    rw [card_image_of_injective _ π.symm.injective]
    exact (band_size z m left right).1
  have pool : Pool A z m P ∅ := by
    refine ⟨empty_subset _,cardP,?_,?_,?_⟩
    · intro σ hσ k
      rw [← (mem_filter.mp hσ).2, mem_places]
    · simp
    · intro σ hσ e fix _ _
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← (mem_filter.mp hσ).2]
      ext i
      rw [mem_places, mem_places, Equiv.trans_apply, stays fix]
  have h := charge_bound z t m hm left right T pool (fun σ _ => correct σ)
  rw [sdiff_empty, cardP] at h
  rw [one_mul]
  have mpos : 0 < m := by rw [hm]; exact lt_of_le_of_lt (Nat.zero_le _) (radius_gt t)
  apply Nat.le_of_mul_le_mul_left _ mpos
  nlinarith only [h, Nat.mul_le_mul_right (∑ π ∈ A, charge z t m T π) mpos]

/-- Cumulative comparison count inside a rank interval. -/
def enclosed (z : Fin n) (r : ℕ) : CompTree n → OrderInput n → ℕ
  | .leaf _, _ => 0
  | .branch i j _ l s, π =>
    point z r (π i) (π j) + if π i < π j then enclosed z r l π else enclosed z r s π

lemma point_le (z a b : Fin n) {t m : ℕ} (h : t ≤ m) : point z t a b ≤ point z m a b := by
  unfold point
  split
  · rename_i hx
    have hy : (a = z ∧ b ∈ band z m) ∨ (b = z ∧ a ∈ band z m) := by
      rcases hx with h₁|h₂
      · exact Or.inl ⟨h₁.1,band_mono z h h₁.2⟩
      · exact Or.inr ⟨h₂.1,band_mono z h h₂.2⟩
    rw [ite_eq_left hy]
  exact Nat.zero_le _

lemma charge_add (z : Fin n) {t m : ℕ} (h : t ≤ m)
    (T : CompTree n) (π : OrderInput n) :
    charge z t m T π + enclosed z t T π = enclosed z m T π := by
  induction T with
  | leaf x => rfl
  | branch i j _ l r il ir =>
    simp only [charge,enclosed,gain]
    have a := point_le z (π i) (π j) h
    split <;> omega

lemma enclosed_le (z : Fin n) (m : ℕ) (T : CompTree n) (π : OrderInput n) :
    enclosed z m T π ≤ T.hits (π.symm z) π := by
  induction T with
  | leaf x => exact le_rfl
  | branch i j _ l r il ir =>
    simp only [enclosed, CompTree.hits]
    apply Nat.add_le_add
    · unfold point
      split
      · rename_i h
        have he : i = π.symm z ∨ j = π.symm z := by
          rcases h with a|a
          · exact Or.inl (π.symm_apply_eq.mpr a.1.symm).symm
          · exact Or.inr (π.symm_apply_eq.mpr a.1.symm).symm
        rw [ite_eq_left he]
      exact Nat.zero_le _
    · split
      · exact il
      exact ir

def width : ℕ → ℕ
  | 0 => 0
  | k+1 => radius (width k)

/-- Every k annuli charge at least k/6 comparisons on average. -/
lemma accumulated (z : Fin n) (k : ℕ) (left : width k ≤ z.val)
    (right : z.val+width k < n) (T : CompTree n)
    (correct : ∀ π : OrderInput n, π (T.eval π) = z) :
    k * Fintype.card (OrderInput n) ≤ 6 * ∑ π : OrderInput n, enclosed z (width k) T π := by
  induction k with
  | zero => simp
  | succ k ih =>
    have inc : width k < width (k+1) := radius_gt _
    have prev := ih (by omega) (by omega)
    have incCost := annulus z (width k) (width (k+1)) rfl left right T correct
    have together := Nat.add_le_add incCost prev
    rw [← mul_add, ← sum_add_distrib] at together
    simp_rw [charge_add z inc.le] at together
    rw [Nat.succ_mul, add_comm]
    exact together

lemma deterministic (z : Fin n) (k : ℕ) (left : width k ≤ z.val)
    (right : z.val+width k < n) (T : CompTree n)
    (correct : ∀ π : OrderInput n, π (T.eval π) = z) :
    k * Fintype.card (OrderInput n) ≤ 6 * ∑ π : OrderInput n, T.hits (π.symm z) π := by
  refine (accumulated z k left right T correct).trans ?_
  exact Nat.mul_le_mul_left _ (sum_le_sum (fun π _ => enclosed_le z (width k) T π))

end MedianLower

namespace MedianLower
open Finset
open Boundless.Problems.Curated.MedianConstantExpectedFragility

/-- Average first over all inputs and then over the distribution of trees. -/
lemma randomized {n : ℕ} (z : Fin n) (k : ℕ) (left : width k ≤ z.val)
    (right : z.val+width k < n) {s : ℕ}
    (w : Fin s → ℝ) (T : Fin s → CompTree n)
    (hw : ∀ r, 0 ≤ w r) (normal : ∑ r, w r = 1)
    (correct : ∀ r (π : OrderInput n), π ((T r).eval π) = z)
    (C : ℝ) (upper : ∀ π : OrderInput n,
      (∑ r, w r * ((T r).hits (π.symm z) π : ℝ)) ≤ C) : (k : ℝ) ≤ 6*C := by
  let N : ℝ := Fintype.card (OrderInput n)
  let H := fun (r : Fin s) (π : OrderInput n) => ((T r).hits (π.symm z) π : ℝ)
  have pos : 0 < N := by
    unfold N
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (OrderInput n))
  have weighted (r : Fin s) : w r * ((k : ℝ)*N) ≤ 6 * ∑ π, w r * H r π := by
    have base : (k : ℝ)*N ≤ 6 * ∑ π, H r π := by
      unfold N H
      exact_mod_cast deterministic z k left right (T r) (correct r)
    rw [← mul_sum, mul_left_comm (6 : ℝ)]
    exact mul_le_mul_of_nonneg_left base (hw r)
  apply le_of_mul_le_mul_right _ pos
  calc
    (k : ℝ)*N = ∑ r, w r * ((k : ℝ)*N) := by rw [← sum_mul,normal,one_mul]
    _ ≤ ∑ r, 6 * ∑ π, w r * H r π := sum_le_sum (fun r _ => weighted r)
    _ = 6 * ∑ π, ∑ r, w r * H r π := by rw [← mul_sum, sum_comm]
    _ ≤ 6 * ∑ _π : OrderInput n, C :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun π _ => upper π)) (by norm_num)
    _ = 6*C*N := by rw [sum_const, card_univ, nsmul_eq_mul]; unfold N; ring

end MedianLower

open Boundless.Problems.Curated.MedianConstantExpectedFragility

theorem BR.solution : ¬ Boundless.Problems.Curated.MedianConstantExpectedFragility.Goal := by
  rintro ⟨C,alg⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (6*C)
  let d := MedianLower.width k + 1
  let n := 2*d+1
  let z : Fin n := ⟨d, by unfold n; omega⟩
  have odd : n % 2 = 1 := by unfold n; omega
  have big : 3 ≤ n := by unfold n d; omega
  have center : z.val = n/2 := by dsimp [z,n]; omega
  obtain ⟨s,w,T,hw,normal,correct,upper⟩ := alg n odd big
  apply hk.not_ge
  refine MedianLower.randomized z k ?_ ?_ w T hw normal ?_ C ?_
  · dsimp [z,d]; omega
  · dsimp [z,n,d]; omega
  · intro r π
    exact Fin.ext ((correct r π).trans center.symm)
  intro π
  exact upper π (π.symm z) (by rw [π.apply_symm_apply,center])
