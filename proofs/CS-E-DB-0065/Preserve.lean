import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.Third
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset
namespace Rows
variable {C : Finset Word}

abbrev Block := Finset (Finset Word)
abbrev Links := Col → Col → Block → Block → Prop

def live (C : Finset Word) (R : Links) :=
  ∀ i j, i ≠ j → R i j (edges C i) (edges C j)

def covers (C : Finset Word) (T : Col → Block → Prop) :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v →
    ∃ i j : Col, i ≠ j ∧
      (∃ X, T i X ∧ ({u,v} : Finset Word) ∈ X) ∧
      (∃ Y, T j Y ∧ ({u,v} : Finset Word) ∈ Y)

theorem twiceNecessary (h : IsArmstrong C) (T : Col → Block → Prop)
    (t : ∀ k, T k (edges C k)) : covers C T := by
  intro u hu v hv n
  obtain ⟨i,j,ij,e⟩ := card_eq_two.mp (exactly h u hu v hv n)
  refine ⟨i,j,ij,⟨_,t i,(edgeIff hu hv n i).mpr ?_⟩,⟨_,t j,(edgeIff hu hv n j).mpr ?_⟩⟩
  · simp [e]
  · simp [e]

abbrev Test := Col → Col → Col → Block → Block → Block → Prop

def soundTest (C : Finset Word) (F : Test) :=
  ∀ i j k, i ≠ j → k ≠ i → k ≠ j → F i j k (edges C i) (edges C j) (edges C k)

def supported (F : Test) (R : Links) (i j : Col) (X Y : Block)
    (k : Col) (W : Block) :=
  (k = i → W = X) ∧ (k = j → W = Y) ∧
  (k ≠ i → k ≠ j → R i k X W ∧ R j k Y W ∧ Disjoint (X ∩ Y) W ∧
    F i j k X Y W)

theorem retained (h : IsArmstrong C) (F : Test) (f : soundTest C F) (R : Links) (r : live C R) (i j : Col)
    (ij : i ≠ j) :
    covers C (supported F R i j (edges C i) (edges C j)) := by
  apply twiceNecessary h
  intro k
  refine ⟨fun e => by rw [e],fun e => by rw [e],fun ki kj => ?_⟩
  exact ⟨r i k ki.symm,r j k kj.symm,noTriple h i j k ij ki.symm kj.symm,
    f i j k ij ki kj⟩

theorem repeated (h : IsArmstrong C) (F : ℕ → Test) (f : ∀ n, soundTest C (F n)) (R : ℕ → Links) (start : live C (R 0))
    (step : ∀ n i j X Y, i ≠ j → R n i j X Y →
      covers C (supported (F n) (R n) i j X Y) → R (n+1) i j X Y) :
    ∀ n, live C (R n) := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    intro i j ij
    exact step n i j _ _ ij (ih i j ij) (retained h _ (f n) _ ih i j ij)
theorem emptyPair (R : Links) (i j : Col) (ij : i ≠ j)
    (empty : ∀ X Y, ¬R i j X Y) : ¬live C R := by
  exact fun r => empty _ _ (r i j ij)
end Rows
