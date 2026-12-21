import Mathlib.Analysis.Real.Sqrt

/-!
Open Problem CS-G-GR-0002:
Does every obtuse triangle have a periodic billiard path?

Primary sources:
- George Tokarsky, Alexey Garber, Boyan Marinov, and Kenneth Moore,
  "One Hundred and Twelve Point Three Degree Theorem", arXiv:1808.06667.
- W. Patrick Hooper and Richard Evan Schwartz,
  "Billiards in Nearly Isosceles Triangles", arXiv:0807.3498.

Faithful Lean 4 v4.36.0 formalization of the problem statement.
-/

namespace Boundless.Curated.CS_G_GR_0002

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point := ℝ × ℝ

/-- Vector subtraction in `ℝ²`. -/
def vecSub (p q : Point) : Point :=
  (p.1 - q.1, p.2 - q.2)

/-- Euclidean inner product in `ℝ²`. -/
def dot2 (p q : Point) : ℝ :=
  p.1 * q.1 + p.2 * q.2

/-- Squared Euclidean norm in `ℝ²`. -/
def normSq (p : Point) : ℝ :=
  dot2 p p

/-- 2D determinant (signed area / cross product) of two vectors in `ℝ²`. -/
def cross2 (p q : Point) : ℝ :=
  p.1 * q.2 - p.2 * q.1

/-- Convex combination `(1 - t) • a + t • b` of two points in `ℝ²`. -/
def lerp2 (a b : Point) (t : ℝ) : Point :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

/-- A triple of points `v : Fin 3 → Point` forms a non-degenerate triangle when
its three vertices are not collinear. -/
def IsNonDegenerateTriangle (v : Fin 3 → Point) : Prop :=
  cross2 (vecSub (v 1) (v 0)) (vecSub (v 2) (v 0)) ≠ 0

/-- A non-degenerate triangle is obtuse if at least one of its interior angles
exceeds `π / 2`, equivalently the inner product of the two edge vectors
emanating from that vertex is strictly negative. -/
def IsObtuseTriangle (v : Fin 3 → Point) : Prop :=
  IsNonDegenerateTriangle v ∧
  ∃ i : Fin 3, dot2 (vecSub (v (i + 1)) (v i)) (vecSub (v (i + 2)) (v i)) < 0

/-- The point `p` lies strictly in the interior of side `s` (the open edge
opposite vertex `v s`, excluding both endpoints). -/
def OnOpenSide (v : Fin 3 → Point) (s : Fin 3) (p : Point) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = lerp2 (v (s + 1)) (v (s + 2)) t

/-- Direction vector of side `s` (from vertex `v (s + 1)` to `v (s + 2)`). -/
def sideVec (v : Fin 3 → Point) (s : Fin 3) : Point :=
  vecSub (v (s + 2)) (v (s + 1))

/-- Exact Euclidean law of specular reflection at side `s`: the unit incoming
direction `d_in / ‖d_in‖` and unit outgoing direction `d_out / ‖d_out‖` have
equal tangential components and opposite normal components with respect to the
edge direction `sideVec v s`. -/
def ReflectsAtSide (v : Fin 3 → Point) (s : Fin 3) (pPrev pCurr pNext : Point) : Prop :=
  let dIn := vecSub pCurr pPrev
  let dOut := vecSub pNext pCurr
  let e := sideVec v s
  let lIn := Real.sqrt (normSq dIn)
  let lOut := Real.sqrt (normSq dOut)
  dot2 dIn e * lOut = dot2 dOut e * lIn ∧
  cross2 e dIn * lOut = -(cross2 e dOut * lIn)

/-- A triangle `v` has a periodic billiard path if there exist a period
`N ≥ 2`, a cyclic sequence of bounce points `p : Fin N → Point`, and side
labels `side : Fin N → Fin 3` such that:
1. Every bounce point `p k` lies strictly on the open edge `side k` (never
   hitting a vertex);
2. Consecutive bounces occur on distinct sides (which, by convexity of the
   triangle, implies every open chord between `p k` and `p (k + 1)` lies
   strictly inside the triangle);
3. At every bounce point, the incoming and outgoing chords satisfy the exact
   law of specular reflection (angle of incidence equals angle of reflection). -/
def HasPeriodicBilliardPath (v : Fin 3 → Point) : Prop :=
  ∃ (N : ℕ) (hN : 2 ≤ N) (p : Fin N → Point) (side : Fin N → Fin 3),
    ∀ k : Fin N,
      let kNext : Fin N := ⟨(k.val + 1) % N, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hN)⟩
      let kPrev : Fin N := ⟨(k.val + N - 1) % N, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hN)⟩
      OnOpenSide v (side k) (p k) ∧
      side k ≠ side kNext ∧
      ReflectsAtSide v (side k) (p kPrev) (p k) (p kNext)

/-- Open Problem CS-G-GR-0002: Does every obtuse triangle have a periodic
billiard path? -/
def OpenProblem : Prop :=
  ∀ v : Fin 3 → Point, IsObtuseTriangle v → HasPeriodicBilliardPath v

end Boundless.Curated.CS_G_GR_0002
