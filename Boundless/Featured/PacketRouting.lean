import Std

namespace BoundlessResearch.PacketRouting

def Target : Prop :=
  ∃ K : Nat, ∀ n C D : Nat, ∀ path : Fin n → List Nat,
    (∀ i, (path i).Nodup ∧ (path i).length ≤ D) →
    (∀ edge : Nat, ((List.finRange n).filter
      (fun i => (path i).contains edge)).length ≤ C) →
    ∃ slot : Fin n → Nat → Nat,
      (∀ i h, h+1 < (path i).length → slot i h < slot i (h+1)) ∧
      (∀ i h, h < (path i).length → slot i h < K*(C+D)) ∧
      ∀ i j h g, i ≠ j → h < (path i).length → g < (path j).length →
        (path i)[h]? = (path j)[g]? → slot i h ≠ slot j g

end BoundlessResearch.PacketRouting
