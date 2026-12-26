import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Triples

open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
abbrev Col := Fin 11
variable {C : Finset Word}
def edges (C : Finset Word) (i : Col) : Finset (Finset Word) :=
  univ.biUnion fun b : Fin 4 => powersetCard 2 (C.filter fun u => u i = b)

theorem edgeCount (h : IsArmstrong C) (m : C.card = 12) (i : Col) :
    (edges C i).card = 12 := by
  unfold edges
  rw [card_biUnion]
  · have hc (b : Fin 4) : (C.filter fun u => u i = b).card = 3 := triples h m i b
    simp [card_powersetCard,hc]
  · intro b _ c _ hn
    apply disjoint_left.mpr
    intro R hr hs
    obtain ⟨hb,he⟩ := mem_powersetCard.mp hr
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < R.card)
    exact hn ((mem_filter.mp (hb hu)).2.symm.trans
      (mem_filter.mp ((mem_powersetCard.mp hs).1 hu)).2)

theorem edgeIff {u v : Word} (hu : u ∈ C) (hv : v ∈ C) (ne : u ≠ v) (i : Col) :
    {u,v} ∈ edges C i ↔ i ∈ agree u v := by
  simp [edges,mem_powersetCard,ne,agree]
  constructor
  · rintro ⟨b,hb⟩
    exact (mem_filter.mp (hb (mem_insert_self _ _))).2.trans
      (mem_filter.mp (hb (mem_insert_of_mem (mem_singleton_self _)))).2.symm
  · intro e
    refine ⟨v i,?_⟩
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl <;> simp [*]

theorem incidence (h : IsArmstrong C) {i : Col} {R : Finset Word} (hr : R ∈ edges C i) :
    (univ.filter fun j : Col => R ∈ edges C j).card = 2 := by
  obtain ⟨b,_,hb⟩ := mem_biUnion.mp hr
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hb
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp sz
  have hu := (mem_filter.mp (sub (mem_insert_self _ _))).1
  have hv := (mem_filter.mp (sub (mem_insert_of_mem (mem_singleton_self _)))).1
  have e : (univ.filter fun j : Col => ({u,v} : Finset Word) ∈ edges C j) = agree u v := by
    ext j
    simp only [mem_filter,mem_univ,true_and,edgeIff hu hv ne]
  rw [e]
  exact exactly h u hu v hv ne

def overlap (C : Finset Word) (i j : Col) := ((edges C i) ∩ (edges C j)).card

theorem positive (h : IsArmstrong C) {i j : Col} (ne : i ≠ j) : 1 ≤ overlap C i j := by
  obtain ⟨u,hu,v,hv,n,e⟩ := h.2 {i,j} (by simp [ne])
  apply card_pos.mpr
  exact ⟨{u,v},mem_inter.mpr ⟨(edgeIff hu hv n i).mpr (by simp [e]),
    (edgeIff hu hv n j).mpr (by simp [e])⟩⟩

theorem rowTotal (h : IsArmstrong C) (m : C.card = 12) (i : Col) :
    ∑ j ∈ univ.erase i, overlap C i j = 12 := by
  have total : ∑ j : Col, overlap C i j = 24 := by
    have step (j : Col) : overlap C i j =
        ∑ R ∈ edges C i, if R ∈ edges C j then 1 else 0 := by
      simp [overlap]
    simp_rw [step]
    rw [sum_comm]
    have e (R) (hr : R ∈ edges C i) :
        (∑ j : Col, if R ∈ edges C j then 1 else 0) = 2 := by
      simpa using incidence h hr
    rw [sum_congr rfl e]
    simp [edgeCount h m]
  rw [← sum_erase_add _ _ (mem_univ i)] at total
  have self : overlap C i i = 12 := by simp [overlap,edgeCount h m]
  omega
end Rows
