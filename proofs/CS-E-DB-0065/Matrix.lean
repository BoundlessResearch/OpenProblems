import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Number
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Sym := Fin 4
def tab (f g : Label) (i j : Sym) :=
  ((univ.filter fun x => f x = i) ∩ (univ.filter fun x => g x = j)).card

theorem margins (f g : Label) (i : Sym) :
    ∑ j, tab f g i j = (univ.filter fun x => f x = i).card := by
  have t := sum_card_fiberwise_eq_card_filter (univ.filter fun x => f x = i) univ g
  simp only [mem_univ,filter_true] at t
  rw [← t]
  apply sum_congr rfl
  intro j _
  unfold tab
  congr 1
  ext x
  simp

theorem splitEdges (f : Label) (T : Finset (Finset Index)) :
    (eqPairs f ∩ T).card = ∑ i : Sym, ((univ.filter fun x => f x = i).powersetCard 2 ∩ T).card := by
  rw [eqPairs,biUnion_inter,card_biUnion]
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro R ri rj
  obtain ⟨sub,m⟩ := mem_powersetCard.mp (mem_inter.mp ri).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by omega)
  exact ne ((mem_filter.mp (sub hx)).2.symm.trans
    (mem_filter.mp ((mem_powersetCard.mp (mem_inter.mp rj).1).1 hx)).2)

theorem meetFormula (f g : Label) :
    meet f g = ∑ i : Sym, ∑ j : Sym, (tab f g i j).choose 2 := by
  rw [meet,splitEdges]
  apply sum_congr rfl
  intro i _
  rw [inter_comm,splitEdges]
  apply sum_congr rfl
  intro j _
  rw [← powersetCard_inter,card_powersetCard,inter_comm]
  rfl

theorem align {α : Type} [DecidableEq α] (f g : Index → α)
    (m : ∀ a, (univ.filter fun x => f x = a).card = (univ.filter fun x => g x = a).card) :
    ∃ p : Equiv.Perm Index, ∀ x, g (p x) = f x := by
  let e (a : α) := (Finset.equivFinOfCardEq (m a)).trans
    (Finset.equivFinOfCardEq (s := univ.filter fun x => g x = a) rfl).symm
  let z (a : α) (u : ↥(univ.filter fun x => f x = a)) := (e a u).val
  let u (x : Index) : ↥(univ.filter fun y => f y = f x) := ⟨x,by simp⟩
  let p (x : Index) := z (f x) (u x)
  have eq (x : Index) : g (p x) = f x := (mem_filter.mp (e (f x) (u x)).property).2
  have inj : Function.Injective p := by
    intro x y h
    have b := (eq x).symm.trans ((congrArg g h).trans (eq y))
    have aux (a b : α) (d : a = b) (i : ↥(univ.filter fun v => f v = a))
        (j : ↥(univ.filter fun v => f v = b)) (hij : z a i = z b j) : i.val = j.val := by
      subst b
      exact congrArg Subtype.val ((e _).injective (Subtype.ext hij))
    exact aux _ _ b (u x) (u y) h
  exact ⟨Equiv.ofBijective p inj.bijective_of_finite,eq⟩

theorem pairAlign (f g a b : Label) (h : ∀ i j, tab f g i j = tab a b i j) :
    ∃ p : Equiv.Perm Index, ∀ x, a (p x) = f x ∧ b (p x) = g x := by
  have conv (l r : Label) (i j : Sym) :
      (univ.filter fun x => (l x,r x) = (i,j)).card = tab l r i j := by
    unfold tab
    congr 1
    ext x
    simp
  obtain ⟨p,hp⟩ := align (fun x => (f x,g x)) (fun x => (a x,b x))
    (by rintro ⟨i,j⟩;rw [conv,conv,h])
  exact ⟨p,fun x => Prod.mk.inj (hp x)⟩
end Rows
