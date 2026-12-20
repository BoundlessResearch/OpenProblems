import Std

namespace BoundlessResearch.TriangleJoinOutput

abbrev Relation := List (Nat × Nat)

def triangles (r s t : Relation) : Nat :=
  (r.map fun ab =>
    (s.filter fun bc => ab.2 == bc.1 && t.contains (ab.1, bc.2)).length).sum

def Target : Prop :=
  ∀ r s t : Relation, r.Nodup → s.Nodup → t.Nodup →
    (triangles r s t)^2 ≤ r.length * s.length * t.length

end BoundlessResearch.TriangleJoinOutput
