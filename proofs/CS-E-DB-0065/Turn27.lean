import Boundless.Problems.Curated.ArmstrongCodeFourThree
import ComparatorSolution.OddAnchor
open Boundless.Problems.Curated.ArmstrongCodeFourThree Finset Rows
namespace Turn27
variable {C : Finset Word} {a b z : Col}

structure Hinge (C : Finset Word) (a b z : Col) : Prop where
  ab : a ≠ b
  az : a ≠ z
  bz : b ≠ z
  first : overlap C a b = 2
  second : overlap C a z = 2
  clean : cleanTurn C a b z

theorem mirror (s : Hinge C a b z) : Hinge C a z b := by
  refine ⟨s.az,s.ab,s.bz.symm,s.second,s.first,?_⟩
  intro j ja jz jb zj bj
  exact s.clean j ja jb jz bj zj

theorem pivot (h : IsArmstrong C) (m : C.card=12) (s : Hinge C a b z)
    {y : Col} (ya : y≠a) (yb : y≠b) (yz : y≠z)
    (e : overlap C b y=2) : Hinge C b a y := by
  refine ⟨s.ab.symm,yb.symm,ya.symm,?_,e,
    rotateTurn h m s.ab s.az s.bz ya yb yz s.first s.second s.clean e⟩
  rw [overlap,inter_comm,← overlap,s.first]

theorem minimum (h : IsArmstrong C) (m : C.card=12) (score : Col → Col → Col → ℕ) :
    ∃ a b z, Hinge C a b z ∧
      (∀ i j k, Hinge C i j k → score a b z ≤ score i j k) ∧
      ∀ y, y≠a → y≠b → y≠z →
        (overlap C b y=2 → score a b z ≤ score b a y ∧ overlap C z y ≠ 2) ∧
        (overlap C z y=2 → score a b z ≤ score z a y ∧ overlap C b y ≠ 2) := by
  classical
  let good (n : ℕ) := ∃ a b z, Hinge C a b z ∧ score a b z=n
  have ex : ∃ n, good n := by
    obtain ⟨b,z,a,bz,ba,za,x,w,c⟩ := tightAnchor h m
    refine ⟨_,a,b,z,⟨ba.symm,za.symm,bz,?_,?_,c⟩,rfl⟩
    · rw [overlap,inter_comm,← overlap,x]
    · rw [overlap,inter_comm,← overlap,w]
  obtain ⟨a,b,z,s,e⟩ := Nat.find_spec ex
  have mn (i j k : Col) (t : Hinge C i j k) : score a b z ≤ score i j k := by
    rw [e]
    exact Nat.find_min' ex ⟨i,j,k,t,rfl⟩
  refine ⟨a,b,z,s,mn,?_⟩
  intro y ya yb yz
  exact ⟨fun f => ⟨mn _ _ _ (pivot h m s ya yb yz f),s.clean y ya yb yz f⟩,
      fun f => ⟨mn _ _ _ (pivot h m (mirror s) ya yz yb f),(mirror s).clean y ya yz yb f⟩⟩
end Turn27
