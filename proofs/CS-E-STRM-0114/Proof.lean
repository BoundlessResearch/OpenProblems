import Boundless.Problems.Curated.DeterministicStreamingSpaceLowerBoundOmegaK
import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max


/- Module Rectangle -/

namespace HHRect
open Finset
open scoped BigOperators Classical
noncomputable section
variable {r w : Nat}
abbrev Point (r : Nat) := Fin r → Nat
abbrev Cube (r B : Nat) := Fin r → Fin (B+1)
structure System (r w : Nat) where
  lo : Nat → Fin w → Point r
  hi : Nat → Fin w → Point r
  active : Nat → Fin w → Prop
  ordered : ∀ t v, active t v → ∀ j, lo t v j ≤ hi t v j
  cover : ∀ t (x : Point r), (∀ j, x j ≤ t) →
    ∃ v, active t v ∧ ∀ j, lo t v j ≤ x j ∧ x j ≤ hi t v j
  shift : ∀ t v, active t v → ∀ e : Fin r → Bool,
    ∃ v', active (t+1) v' ∧ ∀ j,
      lo (t+1) v' j ≤ lo t v j + (if e j then 1 else 0) ∧
      hi t v j + (if e j then 1 else 0) ≤ hi (t+1) v' j

def Contains (R : System r w) (t : Nat) (v : Fin w) (x : Point r) : Prop :=
  R.active t v ∧ ∀ j, R.lo t v j ≤ x j ∧ x j ≤ R.hi t v j

noncomputable def coverage (R : System r w) (t : Nat) (x : Point r) : Finset (Fin w) :=
  univ.filter fun v => Contains R t v x

def score (R : System r w) (t : Nat) (v : Fin w) (x : Point r) : Nat :=
  ∑ j, (R.hi t v j - x j)

noncomputable def potential (R : System r w) (t : Nat) (x : Point r) : Nat :=
  (coverage R t x).sup (fun v => score R t v x)

def rangeSum (R : System r w) (t : Nat) (v : Fin w) : Nat :=
  ∑ j, (R.hi t v j - R.lo t v j)

def minima (R : System r w) (t : Nat) (v : Fin w) (x : Point r) : Finset (Fin r) :=
  univ.filter (fun j => x j = R.lo t v j)

theorem potential_step (R : System r w) (t : Nat) (x : Point r)
    (hx : ∀ j, x j ≤ t) :
    ∃ v, Contains R t v x ∧
      potential R t x + (r - (minima R t v x).card) ≤ potential R (t+1) x := by
  classical
  have hn : (coverage R t x).Nonempty := by
    obtain ⟨v,hv⟩ := R.cover t x hx
    exact ⟨v, by unfold coverage; exact Finset.mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  obtain ⟨v,hv,hmax⟩ := Finset.exists_mem_eq_sup _ hn (fun v => score R t v x)
  have hc : Contains R t v x := by unfold coverage at hv; exact (Finset.mem_filter.mp hv).2
  let e : Fin r → Bool := fun j => decide (R.lo t v j < x j)
  obtain ⟨v',ha,hshift⟩ := R.shift t v hc.1 e
  have hcontain : Contains R (t+1) v' x := by
    refine ⟨ha, fun j => ?_⟩
    have hj := hc.2 j
    have hs := hshift j
    by_cases h : R.lo t v j < x j
    · simp [e,h] at hs
      omega
    · simp [e,h] at hs
      omega
  have hm : v' ∈ coverage R (t+1) x := by unfold coverage; exact Finset.mem_filter.mpr ⟨mem_univ _,hcontain⟩
  have hs := Finset.le_sup (f := fun v => score R (t+1) v x) hm
  have hi : ∀ j : Fin r,
      R.hi t v j - x j + (if e j then 1 else 0) ≤ R.hi (t+1) v' j - x j := by
    intro j
    have h1 := (hc.2 j).2
    have h2 := (hshift j).2
    omega
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ => hi j)
  rw [Finset.sum_add_distrib] at hsum
  have hcount : (∑ j : Fin r, if e j then 1 else 0) = r - (minima R t v x).card := by
    have h : (univ.filter fun j : Fin r => e j = true) =
        univ \ minima R t v x := by
      ext j
      have hj := (hc.2 j).1
      simp [e,minima]
      omega
    rw [← Finset.card_filter, h, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  rw [hcount] at hsum
  refine ⟨v,hc,?_⟩
  change potential R t x + _ ≤ _
  change potential R t x = score R t v x at hmax
  rw [hmax]
  exact hsum.trans hs

end
end HHRect

/- Module Bounds -/
namespace HHRect
open Finset
open scoped BigOperators Classical
noncomputable section
variable {r w B : Nat}
def natPoint (x : Cube r B) : Point r := fun j => (x j).val

def Bad (R : System r w) (q t : Nat) (x : Cube r B) : Prop :=
  ∃ v, q ≤ (minima R t v (natPoint x)).card

noncomputable def badSet (R : System r w) (q t : Nat) : Finset (Cube r B) :=
  univ.filter (Bad R q t)

noncomputable def fixedSet (a : Point r) (I : Finset (Fin r)) : Finset (Cube r B) :=
  univ.filter (fun x => ∀ j ∈ I, natPoint x j = a j)

theorem fixedSet_card (a : Point r) (I : Finset (Fin r)) :
    (fixedSet (B:=B) a I).card ≤ (B+1)^(r-I.card) := by
  classical
  let f : Cube r B → (↥Iᶜ → Fin (B+1)) := fun x j => x j.val
  have hinj : Set.InjOn f ↑(fixedSet (B:=B) a I) := by
    intro x hx y hy he
    funext j
    by_cases hj : j ∈ I
    · apply Fin.ext
      have hx' : ∀ j ∈ I, natPoint x j = a j := by simpa [fixedSet] using hx
      have hy' : ∀ j ∈ I, natPoint y j = a j := by simpa [fixedSet] using hy
      exact (hx' j hj).trans (hy' j hj).symm
    · exact congrFun he ⟨j, by simpa using hj⟩
  have h := Finset.card_le_card_of_injOn f
    (s := fixedSet (B:=B) a I) (t := univ)
    (by intro x hx; simp) hinj
  simpa [Fintype.card_pi, Finset.card_compl] using h

theorem badSet_card (R : System r w) (q t : Nat) :
    (badSet (B:=B) R q t).card ≤ w * 2^r * (B+1)^(r-q) := by
  classical
  let Is : Finset (Finset (Fin r)) := (univ : Finset (Fin r)).powersetCard q
  let F : Fin w → Finset (Cube r B) := fun v =>
    Is.biUnion (fun I => fixedSet (B:=B) (R.lo t v) I)
  have hsub : badSet (B:=B) R q t ⊆ univ.biUnion F := by
    intro x hx
    simp only [badSet, mem_filter, mem_univ, true_and, Bad] at hx
    obtain ⟨v,hv⟩ := hx
    obtain ⟨I,hsub,hcard⟩ := Finset.exists_subset_card_eq hv
    apply Finset.mem_biUnion.mpr
    refine ⟨v,mem_univ _,?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨I,?_ ,?_⟩
    · simp [Is,hcard]
    · simp only [fixedSet, mem_filter, mem_univ, true_and]
      intro j hj
      have hm := hsub hj
      simpa [minima] using hm
  have hI : Is.card ≤ 2^r := by
    have hs : Is ⊆ (univ : Finset (Fin r)).powerset := by
      intro I hI
      simp
    have hc := Finset.card_le_card hs
    simpa using hc
  have hF : ∀ v, (F v).card ≤ 2^r * (B+1)^(r-q) := by
    intro v
    apply (Finset.card_biUnion_le.trans ?_)
    have hx : ∑ I ∈ Is, (fixedSet (B:=B) (R.lo t v) I).card ≤
        ∑ I ∈ Is, (B+1)^(r-q) := by
      apply Finset.sum_le_sum
      intro I hI
      have hc : I.card = q := by simpa [Is] using hI
      simpa [hc] using (fixedSet_card (B:=B) (R.lo t v) I)
    apply hx.trans
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ hI
  apply (Finset.card_le_card hsub).trans
  apply Finset.card_biUnion_le.trans
  have hx : ∑ v ∈ (univ : Finset (Fin w)), (F v).card ≤
      ∑ v ∈ (univ : Finset (Fin w)), 2^r * (B+1)^(r-q) :=
    Finset.sum_le_sum (fun v _ => hF v)
  simpa [Nat.mul_assoc] using hx

noncomputable def total (R : System r w) (B t : Nat) : Nat :=
  ∑ x : Cube r B, potential R t (natPoint x)

theorem cube_card : Fintype.card (Cube r B) = (B+1)^r := by
  simp [Cube, Fintype.card_pi]

theorem step_total (R : System r w) {q t : Nat} (ht : B ≤ t)
    (hq : q ≤ r) (hsmall : 64*w*2^r ≤ (B+1)^q) :
    64 * total R B t + 63 * (B+1)^r * (r-q+1) ≤ 64 * total R B (t+1) := by
  classical
  let m := (B+1)^r
  let bad := badSet (B:=B) R q t
  let good : Finset (Cube r B) := univ.filter (fun x => ¬Bad R q t x)
  have hc : bad.card + good.card = m := by
    simpa [bad, good, badSet, m, cube_card] using
      (Finset.card_filter_add_card_filter_not (s:=univ) (Bad (B:=B) R q t))
  have hbc : 64 * bad.card ≤ m := by
    have hh := Nat.mul_le_mul_right ((B+1)^(r-q)) hsmall
    rw [← pow_add, show q+(r-q)=r by omega] at hh
    have h2 := Nat.mul_le_mul_left 64 (badSet_card (B:=B) R q t)
    have hh' : 64 * (w * 2^r * (B+1)^(r-q)) ≤ (B+1)^r := by simpa [Nat.mul_assoc] using hh
    simpa [m,bad] using h2.trans hh'
  have hg : 63*m ≤ 64*good.card := by omega
  have hp : ∀ x : Cube r B,
      potential R t (natPoint x) +
        (if ¬ Bad R q t x then r-q+1 else 0) ≤ potential R (t+1) (natPoint x) := by
    intro x
    have hx : ∀ j, natPoint x j ≤ t := fun j => by
      have h := (x j).isLt
      dsimp [natPoint]
      omega
    obtain ⟨v,hv,hstep⟩ := potential_step R t (natPoint x) hx
    by_cases h : Bad R q t x
    · simp [h]
      omega
    · simp [h]
      have hmin : (minima R t v (natPoint x)).card < q := by
        by_contra hn
        exact h ⟨v, by omega⟩
      omega
  have hs := Finset.sum_le_sum (s := (univ : Finset (Cube r B))) (fun x _ => hp x)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter] at hs
  simp only [Finset.sum_const,nsmul_eq_mul] at hs
  change total R B t + good.card * (r-q+1) ≤ total R B (t+1) at hs
  have h1 := Nat.mul_le_mul_left 64 hs
  have h2 := Nat.mul_le_mul_right (r-q+1) hg
  dsimp [m] at h2
  rw [Nat.mul_add] at h1
  rw [← Nat.mul_assoc] at h1
  omega

theorem total_lower (R : System r w) {q N : Nat} (hN : B ≤ N)
    (hq : q ≤ r) (hsmall : 64*w*2^r ≤ (B+1)^q) :
    63 * (N-B) * (B+1)^r * (r-q+1) ≤ 64 * total R B N := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le hN
  induction D with
  | zero => simp
  | succ d ih =>
    have h := step_total (B:=B) R (q:=q) (t:=B+d) (by omega) hq hsmall
    have hb : B+d-B=d := by omega
    have hb' : B+(d+1)-B=d+1 := by omega
    rw [hb] at ih
    rw [hb']
    have h' : 63*(d+1)*(B+1)^r*(r-q+1) =
        63*d*(B+1)^r*(r-q+1)+63*(B+1)^r*(r-q+1) := by ring
    rw [h']
    exact (Nat.add_le_add_right (ih (by omega)) _).trans h

theorem total_upper (R : System r w) (t M : Nat)
    (hM : ∀ v, R.active t v → rangeSum R t v ≤ M) :
    total R B t ≤ (B+1)^r * M := by
  classical
  have hp : ∀ x : Cube r B, potential R t (natPoint x) ≤ M := by
    intro x
    apply Finset.sup_le
    intro v hv
    have hc : Contains R t v (natPoint x) := by simpa [coverage] using hv
    apply (hM v hc.1).trans' 
    exact Finset.sum_le_sum (fun j _ => Nat.sub_le_sub_left (hc.2 j).1 _)
  have h := Finset.sum_le_sum (s := (univ : Finset (Cube r B))) (fun x _ => hp x)
  simpa [total, cube_card] using h

/-- If all occupied rectangles have small total range, the width must be large. -/
theorem rectangle_bound (R : System r w) {q N M : Nat} (hN : B ≤ N)
    (hq : q ≤ r) (hsmall : 64*w*2^r ≤ (B+1)^q)
    (hM : ∀ v, R.active N v → rangeSum R N v ≤ M) :
    63 * (N-B) * (r-q+1) ≤ 64 * M := by
  have hl := total_lower (B:=B) R hN hq hsmall
  have hu := Nat.mul_le_mul_left 64 (total_upper (B:=B) R N M hM)
  have h := hl.trans hu
  have hh : (63*(N-B)*(r-q+1)) * (B+1)^r ≤ (64*M)*(B+1)^r := by
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  exact Nat.le_of_mul_le_mul_right hh (Nat.pow_pos (by omega))

end
end HHRect

/- Module Machine -/
namespace HHRect
open Finset
open scoped BigOperators Classical
noncomputable section
variable {r w : Nat}
abbrev Input (r : Nat) := Fin r → Bool
abbrev Trans (r w : Nat) := Nat → Fin w → Input r → Fin w

def addInput (x : Point r) (e : Input r) : Point r :=
  fun j => x j + if e j then 1 else 0

inductive Reach (T : Trans r w) (start : Fin w) : Nat → Fin w → Point r → Prop where
  | base : Reach T start 0 start (fun _ => 0)
  | step {t v x} (h : Reach T start t v x) (e : Input r) :
      Reach T start (t+1) (T t v e) (addInput x e)

theorem reach_bound {T : Trans r w} {start : Fin w}
    {t v x} (h : Reach T start t v x) : ∀ j, x j ≤ t := by
  induction h with
  | base => simp
  | step h e ih =>
    intro j
    have hh := ih j
    dsimp [addInput]
    split <;> omega

theorem reach_cover (T : Trans r w) (start : Fin w) (t : Nat)
    (x : Point r) (hx : ∀ j, x j ≤ t) : ∃ v, Reach T start t v x := by
  induction t generalizing x with
  | zero =>
    have h : x = fun _ => 0 := funext (fun j => by have := hx j; omega)
    subst x
    exact ⟨start,Reach.base⟩
  | succ t ih =>
    let e : Input r := fun j => decide (x j = t+1)
    let y : Point r := fun j => x j - if e j then 1 else 0
    have hy : ∀ j, y j ≤ t := by
      intro j
      have h := hx j
      dsimp [y,e]
      by_cases he : x j = t+1
      · simp [he]
      · simp [he]; omega
    obtain ⟨v,hv⟩ := ih y hy
    have he : addInput y e = x := by
      funext j
      dsimp [addInput,y,e]
      by_cases he : x j = t+1
      · simp [he]
      · simp [he]
    exact ⟨T t v e, he ▸ Reach.step hv e⟩

def Active (T : Trans r w) (start : Fin w) (t : Nat) (v : Fin w) : Prop :=
  ∃ x, Reach T start t v x

noncomputable def vals (T : Trans r w) (start : Fin w) (t : Nat) (v : Fin w) (j : Fin r) : Finset Nat :=
  (range (t+1)).filter (fun a => ∃ x, Reach T start t v x ∧ x j = a)

theorem mem_vals {T : Trans r w} {start : Fin w} {t v j a} :
    a ∈ vals T start t v j ↔ ∃ x, Reach T start t v x ∧ x j = a := by
  simp only [vals, mem_filter, mem_range]
  constructor
  · exact And.right
  · rintro ⟨x,h,hx⟩
    refine ⟨?_,x,h,hx⟩
    have hh := reach_bound h j
    omega

theorem vals_nonempty {T : Trans r w} {start : Fin w} {t v}
    (h : Active T start t v) (j : Fin r) : (vals T start t v j).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x j, mem_vals.mpr ⟨x,hx,rfl⟩⟩

noncomputable def low (T : Trans r w) (start : Fin w) (t : Nat) (v : Fin w) (j : Fin r) : Nat :=
  if h : (vals T start t v j).Nonempty then (vals T start t v j).min' h else 0

noncomputable def high (T : Trans r w) (start : Fin w) (t : Nat) (v : Fin w) (j : Fin r) : Nat :=
  if h : (vals T start t v j).Nonempty then (vals T start t v j).max' h else 0

theorem low_witness {T : Trans r w} {start : Fin w} {t v}
    (h : Active T start t v) (j : Fin r) :
    ∃ x, Reach T start t v x ∧ x j = low T start t v j := by
  have hn := vals_nonempty h j
  unfold low
  rw [dif_pos hn]
  exact mem_vals.mp (Finset.min'_mem _ hn)

theorem high_witness {T : Trans r w} {start : Fin w} {t v}
    (h : Active T start t v) (j : Fin r) :
    ∃ x, Reach T start t v x ∧ x j = high T start t v j := by
  have hn := vals_nonempty h j
  unfold high
  rw [dif_pos hn]
  exact mem_vals.mp (Finset.max'_mem _ hn)

theorem reach_between {T : Trans r w} {start : Fin w} {t v x}
    (h : Reach T start t v x) (j : Fin r) :
    low T start t v j ≤ x j ∧ x j ≤ high T start t v j := by
  have hn := vals_nonempty (show Active T start t v from ⟨x,h⟩) j
  have hm : x j ∈ vals T start t v j := mem_vals.mpr ⟨x,h,rfl⟩
  unfold low high
  rw [dif_pos hn,dif_pos hn]
  exact ⟨Finset.min'_le _ _ hm,Finset.le_max' _ _ hm⟩

noncomputable def rectSystem (T : Trans r w) (start : Fin w) : System r w where
  lo := low T start
  hi := high T start
  active := Active T start
  ordered := by
    intro t v h j
    obtain ⟨x,hx⟩ := h
    exact (reach_between hx j).1.trans (reach_between hx j).2
  cover := by
    intro t x hx
    obtain ⟨v,hv⟩ := reach_cover T start t x hx
    exact ⟨v,⟨x,hv⟩,reach_between hv⟩
  shift := by
    intro t v h e
    obtain ⟨x,hx⟩ := h
    refine ⟨T t v e,⟨addInput x e,Reach.step hx e⟩,fun j => ?_⟩
    have ha := low_witness (show Active T start t v from ⟨x,hx⟩) j
    have hb := high_witness (show Active T start t v from ⟨x,hx⟩) j
    obtain ⟨a,ha,hea⟩ := ha
    obtain ⟨b,hb,heb⟩ := hb
    have h1 := (reach_between (Reach.step ha e) j).1
    have h2 := (reach_between (Reach.step hb e) j).2
    simpa [addInput,hea,heb] using And.intro h1 h2

end
end HHRect

/- Module Stream -/
namespace HHProof
open DriveCurated.Batch251.DB1043
open HHRect
open scoped BigOperators Classical
open Finset
noncomputable section

theorem countEq_count {U : Nat} (u : Fin U) (xs : List (Fin U)) :
    countFinEq u xs = xs.count u := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [countFinEq, List.count_cons, ih]
    by_cases h : x = u
    · subst x; simp; omega
    · have hval : x.val ≠ u.val := fun e => h (Fin.ext e)
      simp [h,hval]
theorem memEq_mem {U : Nat} (u : Fin U) (xs : List (Fin U)) :
    memFinEq u xs = true ↔ u ∈ xs := by
  induction xs with
  | nil => simp [memFinEq]
  | cons x xs ih =>
    simp only [memFinEq,Bool.or_eq_true,beq_iff_eq,ih,List.mem_cons]
    exact or_congr (⟨fun h => (Fin.ext h).symm,fun h => congrArg Fin.val h.symm⟩) Iff.rfl

theorem run_append {n U k : Nat} (P : ROBP n U k)
    (t : Nat) (v : Fin (P.widthSucc+1)) (xs ys : List (Fin U))
    (ht : t+xs.length ≤ n) :
    evalROBPGo P t v (xs++ys) =
      evalROBPGo P (t+xs.length) (evalROBPGo P t v xs) ys := by
  induction xs generalizing t v with
  | nil => simp [evalROBPGo]
  | cons a xs ih =>
    have hh : t < n := by simp at ht; omega
    have ht' : t+1+xs.length ≤ n := by simp at ht; omega
    simp only [List.cons_append, evalROBPGo, dif_pos hh,List.length_cons]
    rw [ih (t:=t+1) (v:=P.trans ⟨t,hh⟩ v a) ht']
    congr 1 <;> omega

def block {r U : Nat} (label : Fin r × Bool → Fin U) (e : Input r) : List (Fin U) :=
  (List.finRange r).map (fun j => label (j,e j))

theorem block_length {r U : Nat} (label : Fin r × Bool → Fin U) (e : Input r) :
    (block label e).length = r := by simp [block]

theorem block_count {r U : Nat} (label : Fin r × Bool → Fin U)
    (hinj : Function.Injective label) (e : Input r) (j : Fin r) (b : Bool) :
    (block label e).count (label (j,b)) = if e j = b then 1 else 0 := by
  have hn : (block label e).Nodup := by
    apply List.Nodup.map
    · intro a b h
      exact congrArg Prod.fst (hinj h)
    · exact List.nodup_finRange r
  rw [hn.count]
  have hm : label (j,b) ∈ block label e ↔ e j = b := by
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := List.mem_map.mp h
      have h2 := hinj he
      cases h2
      rfl
    · intro h
      exact List.mem_map.mpr ⟨j,List.mem_finRange j,by rw [h]⟩
  by_cases he : e j = b <;> simp [hm,he]

def blockTrans {n U k r : Nat} (P : ROBP n U k) (offset : Nat)
    (label : Fin r × Bool → Fin U) : Trans r (P.widthSucc+1) :=
  fun t v e => evalROBPGo P (offset+t*r) v (block label e)

theorem reach_stream {n U k r : Nat} (P : ROBP n U k) (offset : Nat)
    (label : Fin r × Bool → Fin U) (hinj : Function.Injective label)
    (start : Fin (P.widthSucc+1)) {t v x}
    (hr : Reach (blockTrans P offset label) start t v x)
    (ht : offset+t*r ≤ n) :
    ∃ xs : List (Fin U), xs.length=t*r ∧ evalROBPGo P offset start xs = v ∧
      (∀ j, xs.count (label (j,true)) = x j ∧ xs.count (label (j,false)) = t - x j) := by
  induction hr with
  | base =>
    exact ⟨[],by simp,by simp [evalROBPGo],by simp⟩
  | @step t v x h e ih =>
    have htr : t*r ≤ (t+1)*r := Nat.mul_le_mul_right _ (by omega)
    have ht0 : offset+t*r ≤ n := by omega
    obtain ⟨xs,hlen,hstate,hcounts⟩ := ih ht0
    refine ⟨xs ++ block label e,?_,?_,fun j => ?_⟩
    · simp [hlen,block_length,Nat.add_mul]
    · rw [run_append P offset start xs _ (by rw [hlen]; exact ht0),hlen,hstate]
      rfl
    · rw [List.count_append,List.count_append,block_count label hinj,block_count label hinj]
      rw [(hcounts j).1,(hcounts j).2]
      have hb := reach_bound h j
      cases he : e j <;> simp [addInput,he] <;> omega

/-- A family of prefixes merged to one state can require all of a large set of outputs. -/
theorem impossible_deficits {n U k : Nat} (P : ROBP n U k) (hP : SolvesIdentityHH P)
    {A : Type} [Fintype A] (label : A → Fin U) (hinj : Function.Injective label)
    (m : Nat) (hm : k < Fintype.card A)
    (h : Nat) (hh : n ≤ k*h) (v : Fin (P.widthSucc+1)) (t : Nat)
    (a : A → Nat) (ha : ∀ j, a j ≤ h)
    (prefixes : ∀ j, ∃ xs : List (Fin U), xs.length=t ∧
      evalROBPGo P 0 ⟨0,Nat.zero_lt_succ P.widthSucc⟩ xs=v ∧ a j ≤ xs.count (label j))
    (hdef : (∑ j, (h-a j)) ≤ n-t) (ht : t ≤ n) (filler : Fin U) : False := by
  classical
  let suffix0 : List (Fin U) := (univ : Finset A).toList.flatMap
    (fun j => List.replicate (h-a j) (label j))
  have hl0 : suffix0.length = ∑ j, (h-a j) := by
    simp only [suffix0,List.length_flatMap,List.length_replicate]
    rw [← List.sum_toFinset (fun j => h-a j) (Finset.nodup_toList _)]
    simp
  let suffix := suffix0 ++ List.replicate (n-t-suffix0.length) filler
  have hl : suffix.length = n-t := by
    have h1 := hl0.trans_le hdef
    simp only [suffix,List.length_append,List.length_replicate]
    omega
  have hsf : ∀ j, h-a j ≤ suffix.count (label j) := by
    intro j
    have hj : j ∈ (univ : Finset A).toList := by simp
    have hc : h-a j ≤ suffix0.count (label j) := by
      dsimp [suffix0]
      -- counting a member block in the flatMap
      let f := fun j => List.replicate (h-a j) (label j)
      have haux : ∀ (l : List A), j ∈ l → h-a j ≤ (l.flatMap f).count (label j) := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          intro he
          simp only [List.flatMap_cons,List.count_append]
          rcases List.mem_cons.mp he with rfl | hx
          · simp [f]
          · exact (ih hx).trans (Nat.le_add_left _ _)
      exact haux _ hj
    simpa [suffix,List.count_append] using hc.trans (Nat.le_add_right _ _)
  let out := P.output (evalROBPGo P t v suffix)
  have hall : ∀ j, label j ∈ out := by
    intro j
    obtain ⟨xs,hxs,hv,hcount⟩ := prefixes j
    have hlen : (xs++suffix).length=n := by simp [hxs,hl]; omega
    have hfreq : h ≤ (xs++suffix).count (label j) := by
      rw [List.count_append]
      have hj := ha j
      have hs := hsf j
      omega
    have hheavy : n ≤ k*countFinEq (label j) (xs++suffix) := by
      rw [countEq_count]
      exact hh.trans (Nat.mul_le_mul_left k hfreq)
    have hout := (memEq_mem _ _).mp (hP (xs++suffix) hlen (label j) hheavy)
    change label j ∈ P.output (evalROBPGo P 0 _ (xs++suffix)) at hout
    rw [run_append P 0 _ xs suffix (by simp [hxs,ht]),Nat.zero_add,hxs,hv] at hout
    exact hout
  have hsub : (univ : Finset A).image label ⊆ out.toFinset := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr (hall j)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj,Finset.card_univ] at hc
  have ho : out.length ≤ k := P.outLen (evalROBPGo P t v suffix)
  have hz := List.toFinset_card_le out
  omega

end
end HHProof

/- Module Large -/
namespace HHProof
open DriveCurated.Batch251.DB1043
open HHRect
open scoped BigOperators Classical
open Finset
noncomputable section

def labPair {r U : Nat} (h : 2*r ≤ U) (p : Fin r × Bool) : Fin U :=
  ⟨2*p.1.val + if p.2 then 1 else 0, by have := p.1.isLt; split <;> omega⟩
theorem labPair_inj {r U : Nat} (h : 2*r ≤ U) : Function.Injective (labPair h) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  have hv := congrArg Fin.val he
  cases b <;> cases d <;> simp [labPair] at hv ⊢ <;> omega

def labAll {r e U : Nat} (h : 2*r+e ≤ U) :
    (Fin r × Bool) ⊕ Fin e → Fin U
  | Sum.inl p => labPair (by omega) p
  | Sum.inr j => ⟨2*r+j.val,by have := j.isLt; omega⟩

theorem labAll_inj {r e U : Nat} (h : 2*r+e ≤ U) :
    Function.Injective (labAll h) := by
  intro a b he
  cases a with
  | inl p =>
    cases b with
    | inl q => exact congrArg Sum.inl (labPair_inj (by omega) he)
    | inr j =>
      have hv := congrArg Fin.val he
      have hp := p.1.isLt
      dsimp [labAll,labPair] at hv
      split at hv <;> omega
  | inr j =>
    cases b with
    | inl p =>
      have hv := congrArg Fin.val he
      have hp := p.1.isLt
      dsimp [labAll,labPair] at hv
      split at hv <;> omega
    | inr l =>
      have hv := congrArg Fin.val he
      dsimp [labAll] at hv
      exact congrArg Sum.inr (Fin.ext (by omega))

theorem range_forced {n U k r e N H : Nat} (P : ROBP n U k)
    (hP : SolvesIdentityHH P) (hr : 0<r) (hc : 2*r+e=k+1)
    (hU : 2*r+e≤U) (hN : N≤H) (hNH : n≤k*H) (ht : N*r≤n)
    (T : Trans r (P.widthSucc+1))
    (hT : T=blockTrans P 0 (labPair (by omega)))
    (v : Fin (P.widthSucc+1))
    (hv : Active T ⟨0,Nat.zero_lt_succ P.widthSucc⟩ N v) :
    rangeSum (rectSystem T ⟨0,Nat.zero_lt_succ P.widthSucc⟩) N v < (k+1)*H-n := by
  classical
  subst T
  let start : Fin (P.widthSucc+1) := ⟨0,Nat.zero_lt_succ P.widthSucc⟩
  let T := blockTrans P 0 (labPair (r:=r) (U:=U) (by omega))
  change Active T start N v at hv
  let R := rectSystem T start
  change rangeSum R N v < _
  let A := (Fin r × Bool) ⊕ Fin e
  let label : A → Fin U := labAll hU
  let a : A → Nat := fun j =>
    match j with
    | Sum.inl (i, true) => high T start N v i
    | Sum.inl (i, false) => N-low T start N v i
    | Sum.inr _ => 0
  have hlo : ∀ i, low T start N v i ≤ N := by
    intro i
    obtain ⟨x,hx,he⟩ := low_witness hv i
    rw [← he]; exact reach_bound hx i
  have hhi : ∀ i, high T start N v i ≤ N := by
    intro i
    obtain ⟨x,hx,he⟩ := high_witness hv i
    rw [← he]; exact reach_bound hx i
  have horder : ∀ i, low T start N v i ≤ high T start N v i := R.ordered N v hv
  have ha : ∀ j, a j ≤ H := by
    intro j
    cases j with
    | inl p =>
      rcases p with ⟨i,b⟩
      cases b
      · dsimp [a]; exact (Nat.sub_le ..).trans hN
      · exact (hhi i).trans hN
    | inr j => simp [a]
  have hsum : (∑ j : A, a j) = N*r + rangeSum R N v := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,a,Finset.sum_const_zero,add_zero]
    have hs : ∀ i, high T start N v i + (N-low T start N v i) =
        N + (high T start N v i - low T start N v i) := by
      intro i; have := hlo i; have := horder i; omega
    simp_rw [hs,Finset.sum_add_distrib]
    simp [rangeSum,R,rectSystem,Nat.mul_comm]
  have hcard : Fintype.card A = k+1 := by simp [A,Fintype.card_sum,Fintype.card_prod]; omega
  have hprefs : ∀ j : A, ∃ xs : List (Fin U), xs.length=N*r ∧
      evalROBPGo P 0 start xs=v ∧ a j ≤ xs.count (label j) := by
    intro j
    cases j with
    | inr j =>
      obtain ⟨x,hx⟩ := hv
      obtain ⟨xs,hl,hs,hcount⟩ := reach_stream P 0 _ (labPair_inj _) start hx (by simpa using ht)
      exact ⟨xs,hl,hs,by simp [a]⟩
    | inl p =>
      rcases p with ⟨i,b⟩
      cases b
      · obtain ⟨x,hx,he⟩ := low_witness hv i
        obtain ⟨xs,hl,hs,hcount⟩ := reach_stream P 0 _ (labPair_inj _) start hx (by simpa using ht)
        exact ⟨xs,hl,hs,by simp [a,label,labAll,←he,(hcount i).2]⟩
      · obtain ⟨x,hx,he⟩ := high_witness hv i
        obtain ⟨xs,hl,hs,hcount⟩ := reach_stream P 0 _ (labPair_inj _) start hx (by simpa using ht)
        exact ⟨xs,hl,hs,by simp [a,label,labAll,←he,(hcount i).1]⟩
  by_contra hbad
  have hdef : (∑ j : A, (H-a j)) ≤ n-N*r := by
    rw [Finset.sum_tsub_distrib _ (fun j _ => ha j),Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,hcard,hsum]
    change (k+1)*H-(N*r+rangeSum R N v) ≤ n-N*r
    omega
  exact impossible_deficits P hP label (labAll_inj hU) (k+1) (by rw [hcard]; omega)
    H hNH v (N*r) a ha hprefs hdef ht (labPair (by omega) (⟨0,hr⟩,false))

theorem large_width {n U k : Nat} (P : ROBP n U k)
    (hP : SolvesIdentityHH P) (hk : 3≤k) (hU : k+1≤U) (hN : 128≤n/k) :
    let N := n/k; let r := (k+1)/2; let q := r/2; let B := N/64
    (B+1)^q < 64*(P.widthSucc+1)*2^r := by
  dsimp only
  let N := n/k
  let r := (k+1)/2
  let q := r/2
  let B := N/64
  let H := N+1
  let e := k+1-2*r
  have hr : 2≤r := by dsimp [r]; omega
  have hrc : 2*r+e=k+1 := by dsimp [r,e]; omega
  have hkr : k≤2*r := by dsimp [r]; omega
  have hrk : r≤k := by dsimp [r]; omega
  have hq : q≤r := by dsimp [q]; omega
  have hNdiv : k*N≤n := by
    dsimp [N]; exact (Nat.mul_comm _ _).trans_le (Nat.div_mul_le_self _ _)
  have hNmod : n<k*(N+1) := by
    have h := Nat.div_add_mod n k
    have h2 := Nat.mod_lt n (by omega : 0<k)
    dsimp [N]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hNH : n≤k*H := hNmod.le
  have ht : N*r≤n := (Nat.mul_le_mul_left _ hrk).trans (by rwa [Nat.mul_comm])
  let start : Fin (P.widthSucc+1) := ⟨0,Nat.zero_lt_succ P.widthSucc⟩
  let T := blockTrans P 0 (labPair (r:=r) (U:=U) (by omega))
  let R := rectSystem T start
  have hRange : ∀ v, R.active N v → rangeSum R N v ≤ N+k+1 := by
    intro v hv
    have h := range_forced (r:=r) (e:=e) (N:=N) (H:=H) P hP (by omega) hrc
      (by omega) (by dsimp [H]; omega) hNH ht T rfl v hv
    have hbound : (k+1)*H-n ≤ N+k+1 := by
      dsimp [H]
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      omega
    exact h.le.trans hbound
  change (B+1)^q < 64*(P.widthSucc+1)*2^r
  by_contra hsmall
  have hb := rectangle_bound (B:=B) R (q:=q) (N:=N) (M:=N+k+1)
    (by dsimp [B]; omega) hq (by omega) hRange
  have hrate : 60*N ≤ 63*(N-B) := by dsimp [B]; omega
  let f := r-q+1
  have hf : 2≤f := by dsimp [f,q]; omega
  have hkf : k≤4*f := by dsimp [f,q]; omega
  have hl := Nat.mul_le_mul_right f hrate
  have hbig1 := Nat.mul_le_mul_left (40*N) hf
  have hbig2 := Nat.mul_le_mul_left (5*N) hkf
  have hbig3 : 640*k ≤ 5*N*k := Nat.mul_le_mul_right k (by omega)
  change 63*(N-B)*f ≤ 64*(N+k+1) at hb
  nlinarith [Nat.zero_le (N*f)]

end
end HHProof

/- Module Small -/
namespace HHProof
open DriveCurated.Batch251.DB1043
open HHRect
open scoped BigOperators Classical
open Finset
noncomputable section

def binLabel {U : Nat} (a b : Fin U) (p : Fin 1 × Bool) : Fin U :=
  if p.2 then b else a

theorem binLabel_inj {U : Nat} {a b : Fin U} (h : a ≠ b) :
    Function.Injective (binLabel a b) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hi : i=j := Subsingleton.elim _ _
  subst j
  cases x <;> cases y <;> simp [binLabel,h,Ne.symm h] at he ⊢

theorem binary_phase {n U k L : Nat} (P : ROBP n U k)
    (offset : Nat) (start : Fin (P.widthSucc+1)) (a b : Fin U) (hab : a≠b)
    (hL : 128≤L) (ht : offset+L≤n)
    (hwidth : 128*(P.widthSucc+1) ≤ L/64+1) :
    ∃ (v : Fin (P.widthSucc+1)) (xa xb : List (Fin U)),
      xa.length=L ∧ xb.length=L ∧
      evalROBPGo P offset start xa=v ∧ evalROBPGo P offset start xb=v ∧
      (19*L)/20 ≤ xa.count a ∧ (19*L)/20 ≤ xb.count b := by
  let T := blockTrans P offset (binLabel a b)
  let R := rectSystem T start
  let p := (19*L)/20
  have hh : ∃ v, R.active L v ∧ p ≤ rangeSum R L v := by
    by_contra hn
    have hb : ∀ v, R.active L v → rangeSum R L v ≤ p-1 := by
      intro v hv
      have h : ¬ p ≤ rangeSum R L v := fun he => hn ⟨v,hv,he⟩
      omega
    have h := rectangle_bound (B:=L/64) R (q:=1) (N:=L) (M:=p-1)
      (by omega) (by omega) (by simp; omega) hb
    dsimp [p] at h
    omega
  obtain ⟨v,hv,hr⟩ := hh
  let j : Fin 1 := 0
  have hr' : p ≤ high T start L v j - low T start L v j := by
    simpa [rangeSum,R,rectSystem,j,Fin.sum_univ_one] using hr
  obtain ⟨x,hx,he⟩ := low_witness hv j
  obtain ⟨y,hy,he'⟩ := high_witness hv j
  have hxb := reach_bound hy j
  obtain ⟨xa,hla,hsa,hca⟩ := reach_stream P offset _ (binLabel_inj hab) start hx (by simpa using ht)
  obtain ⟨xb,hlb,hsb,hcb⟩ := reach_stream P offset _ (binLabel_inj hab) start hy (by simpa using ht)
  refine ⟨v,xa,xb,by simpa using hla,by simpa using hlb,hsa,hsb,?_ ,?_⟩
  · have h := (hca j).2
    simp [binLabel] at h
    omega
  · have h := (hcb j).1
    simp [binLabel] at h
    omega

theorem small_width {n U : Nat} (P : ROBP n U 2) (hP : SolvesIdentityHH P)
    (hU : 3≤U) (hN : 1024≤n/2) :
    ((2*(n/2))/5)/64+1 < 128*(P.widthSucc+1) := by
  let N := n/2
  let L := (2*N)/5
  let H := N+1
  let p := (19*L)/20
  change L/64+1 < _
  by_contra hn
  have hw : 128*(P.widthSucc+1)≤L/64+1 := by omega
  have hL : 128≤L := by dsimp [L,N] at *; omega
  have ht : 3*L≤n := by dsimp [L,N]; omega
  let a : Fin U := ⟨0,by omega⟩
  let b : Fin U := ⟨1,by omega⟩
  let c : Fin U := ⟨2,by omega⟩
  have hab : a≠b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
  have hbc : b≠c := by intro h; have := congrArg Fin.val h; simp [b,c] at this
  have hca : c≠a := by intro h; have := congrArg Fin.val h; simp [c,a] at this
  let start : Fin (P.widthSucc+1) := ⟨0,Nat.zero_lt_succ P.widthSucc⟩
  obtain ⟨v1,xa,xb,hxa,hxb,hsa,hsb,hca1,hcb1⟩ :=
    binary_phase P 0 start a b hab hL (by omega) hw
  obtain ⟨v2,yb,yc,hyb,hyc,hsby,hscy,hcb2,hcc2⟩ :=
    binary_phase P L v1 b c hbc hL (by omega) hw
  obtain ⟨v3,zc,za,hzc,hza,hscz,hsaz,hcc3,hca3⟩ :=
    binary_phase P (2*L) v2 c a hca hL (by omega) hw
  have merge : ∀ x y z : List (Fin U),
      x.length=L → y.length=L → z.length=L →
      evalROBPGo P 0 start x=v1 → evalROBPGo P L v1 y=v2 →
      evalROBPGo P (2*L) v2 z=v3 →
      (x++y++z).length=3*L ∧ evalROBPGo P 0 start (x++y++z)=v3 := by
    intro x y z hx hy hz h1 h2 h3
    refine ⟨by simp [hx,hy,hz]; omega,?_⟩
    rw [List.append_assoc,run_append P 0 start x _ (by simp [hx]; omega),Nat.zero_add,hx,h1,
      run_append P L v1 y z (by rw [hy]; omega),hy,h2]
    have h : L+L=2*L := by omega
    rwa [h]
  have hmA := merge xa yb za hxa hyb hza hsa hsby hsaz
  have hmB := merge xb yb zc hxb hyb hzc hsb hsby hscz
  have hmC := merge xa yc zc hxa hyc hzc hsa hscy hscz
  let label : Fin 3 → Fin U := fun j => ⟨j.val,by have := j.isLt; omega⟩
  have hinj : Function.Injective label := fun i j h => Fin.ext (congrArg (fun x : Fin U => x.val) h)
  have hLa : label 0=a := rfl
  have hLb : label 1=b := rfl
  have hLc : label 2=c := rfl
  let counts : Fin 3 → Nat := fun _ => 2*p
  have hcnt : ∀ j, counts j≤H := by intro j; dsimp [counts,p,L,H,N]; omega
  have hprefixes : ∀ j, ∃ xs : List (Fin U), xs.length=3*L ∧
      evalROBPGo P 0 start xs=v3 ∧ counts j≤xs.count (label j) := by
    intro j
    fin_cases j
    · refine ⟨xa++yb++za,hmA.1,hmA.2,?_⟩
      change 2*p ≤ (xa++yb++za).count a
      rw [List.count_append,List.count_append]
      dsimp [counts,p]
      omega
    · refine ⟨xb++yb++zc,hmB.1,hmB.2,?_⟩
      change 2*p ≤ (xb++yb++zc).count b
      rw [List.count_append,List.count_append]
      dsimp [counts,p]
      omega
    · refine ⟨xa++yc++zc,hmC.1,hmC.2,?_⟩
      change 2*p ≤ (xa++yc++zc).count c
      rw [List.count_append,List.count_append]
      dsimp [counts,p]
      omega
  have hdef : (∑ j : Fin 3, (H-counts j))≤n-3*L := by
    simp only [counts,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [H,p,L,N]
    omega
  exact impossible_deficits P hP label hinj 3 (by simp) H (by dsimp [H,N]; omega)
    v3 (3*L) counts hcnt hprefixes hdef ht a
end
end HHProof

/- Module Arithmetic -/
namespace HHProof
open DriveCurated.Batch251.DB1043

def fuelLen : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | fuel+1,n+1 => 1+fuelLen fuel ((n+1)/2)

theorem bitLen_eq_fuel (n : Nat) : bitLen n = fuelLen (n+1) n := by
  unfold bitLen
  generalize n+1 = f
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [fuelLen]
      change 1 + _ = 1 + _
      congr 1
      apply ih

theorem fuelLen_lower {f n : Nat} (hf : n < f) (hn : 0<n) :
    1≤fuelLen f n ∧ 2^(fuelLen f n-1) ≤ n ∧ n < 2^(fuelLen f n) := by
  induction f generalizing n with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero => omega
    | succ x =>
      simp only [fuelLen]
      by_cases hz : (x+1)/2=0
      · have hx : x=0 := by omega
        subst x
        cases f <;> simp [fuelLen]
      · have hd : (x+1)/2<f := by omega
        obtain ⟨hp,hl,hu⟩ := ih hd (by omega : 0<(x+1)/2)
        refine ⟨by omega,?_,?_⟩
        · have hi : 2^(fuelLen f ((x+1)/2)) =
              2^(fuelLen f ((x+1)/2)-1)*2 := by
            conv_lhs => rw [← Nat.sub_add_cancel hp,pow_add]
            rfl
          rw [show 1+fuelLen f ((x+1)/2)-1=fuelLen f ((x+1)/2) by omega,hi]
          have h := Nat.mul_le_mul_right 2 hl
          omega
        · rw [pow_add]
          omega

theorem bitLen_bounds {n : Nat} (hn : 0<n) :
    1≤bitLen n ∧ 2^(bitLen n-1)≤n ∧ n<2^(bitLen n) := by
  rw [bitLen_eq_fuel]
  exact fuelLen_lower (by omega) hn

theorem pow2_eq (s : Nat) : pow2 s = 2^s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [pow2,ih,pow_succ,Nat.mul_comm]

theorem large_exp {k s N : Nat} (hk : 3≤k) (hN : 2^64≤N)
    (hs : 128*s < k*bitLen N) :
    let r := (k+1)/2; let q := r/2; let B := N/64
    64*2^s*2^r ≤ (B+1)^q := by
  dsimp only
  let r := (k+1)/2
  let q := r/2
  let B := N/64
  let b := bitLen N
  have hpos : 0<N := by omega
  obtain ⟨hb1,hpow,hupper⟩ := bitLen_bounds hpos
  change 1≤b at hb1
  change 2^(b-1)≤N at hpow
  change N<2^b at hupper
  have hb : 65≤b := by
    have h : 2^64<2^b := hN.trans_lt hupper
    exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h)
  have hq : 1≤q := by dsimp [q,r]; omega
  have hkr : k≤6*q := by dsimp [q,r]; omega
  have hrq : r≤3*q := by dsimp [q]; omega
  have hbB : 2^(b-7) ≤ B+1 := by
    have he : 2^(b-7)*64=2^(b-1) := by
      rw [show 64=2^6 by decide,← pow_add,show b-7+6=b-1 by omega]
    have h := (Nat.le_div_iff_mul_le (by decide : 0<64)).mpr (he.trans_le hpow)
    exact h.trans (Nat.le_succ _)
  have hsb : s*2 ≤ q*b := by
    change 128*s<k*b at hs
    have h := Nat.mul_le_mul_right b hkr
    nlinarith [Nat.zero_le s]
  have he : 6+s+r ≤ (b-7)*q := by
    have h1 : 32*q ≤ b*q := Nat.mul_le_mul_right q (by omega)
    have h2 : 6≤6*q := by omega
    have he' : (b-7)*q+7*q=b*q := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega : 7≤b)]
    nlinarith
  change 64*2^s*2^r≤(B+1)^q
  rw [show 64=2^6 by decide,← pow_add,← pow_add]
  apply (Nat.pow_le_pow_right (by decide : 0<2) he).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left hbB _

theorem small_exp {s N : Nat} (hN : 2^64≤N)
    (hs : 128*s < 2*bitLen N) :
    128*2^s ≤ ((2*N)/5)/64+1 := by
  let b := bitLen N
  obtain ⟨hb1,hpow,hupper⟩ := bitLen_bounds (by omega : 0<N)
  change 2^(b-1)≤N at hpow
  change N<2^b at hupper
  have hb : 65≤b := Nat.succ_le_of_lt
    ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (hN.trans_lt hupper))
  have hsb : s+7≤b-10 := by change 128*s<2*b at hs; omega
  have hB : 2^(b-10) ≤ ((2*N)/5)/64+1 := by
    have he : 2^(b-10)*512=2^(b-1) := by
      rw [show 512=2^9 by decide,← pow_add,show b-10+9=b-1 by omega]
    have hx : 2^(b-10)*512 ≤ N := he.trans_le hpow
    have ht : 2^(b-10)*64 ≤ (2*N)/5 := by omega
    exact ((Nat.le_div_iff_mul_le (by decide : 0<64)).mpr ht).trans (Nat.le_succ _)
  rw [show 128=2^7 by decide,← pow_add,Nat.add_comm]
  exact (Nat.pow_le_pow_right (by decide : 0<2) hsb).trans hB

end HHProof

/- Module Solution -/
namespace HHProof
open DriveCurated.Batch251.DB1043

theorem exact_goal : IdentityOnlyHeavyHittersLowerBound := by
  refine ⟨128,2^64,by decide,by decide,?_⟩
  intro k n U s hk hn hU hP
  obtain ⟨P,hw,hP⟩ := hP
  have hN : 2^64≤n/k := (Nat.le_div_iff_mul_le (by omega : 0<k)).mpr hn
  have hkU : k+1≤U := by
    have h : 2*k≤2^64*k := Nat.mul_le_mul_right _ (by decide)
    omega
  rw [pow2_eq] at hw
  by_contra hbad
  have hs : 128*s < k*bitLen (n/k) := by omega
  by_cases h : k=2
  · subst k
    have hh := small_width P hP (by omega) (by omega)
    have h1 := small_exp (N:=n/2) hN hs
    have h2 := Nat.mul_le_mul_left 128 hw
    omega
  · have hk' : 3≤k := by omega
    have hh := large_width P hP hk' hkU (by omega)
    have h1 := large_exp (N:=n/k) hk' hN hs
    have h2 := Nat.mul_le_mul_right (2^((k+1)/2)) (Nat.mul_le_mul_left 64 hw)
    exact (not_lt_of_ge (h2.trans h1)) hh

end HHProof

theorem BR.solution : DriveCurated.Batch251.DB1043.IdentityOnlyHeavyHittersLowerBound :=
  HHProof.exact_goal
