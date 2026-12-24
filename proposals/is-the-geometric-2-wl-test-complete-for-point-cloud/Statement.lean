/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B153ai-AS1253): is the
folklore geometric 2-WL test complete for finite point clouds in `ℝ⁴`?

Question (Delle Rose, Kozachinskiy, Rojas, Petrache and Barceló, "Three iterations of (d-1)-WL
test distinguish non isometric clouds of d-dimensional points", arXiv:2303.12853v4, abstract and
introduction): `(d-1)`-WL is complete in `ℝᵈ` (so 2-WL is complete in `ℝ³`), and 2-WL is not
complete in `ℝ⁶`, "leaving as an open question its completeness in `ℝᵈ` for `d = 4, 5`".

What `Goal` states: whenever two finite point clouds `S, T ⊆ ℝ⁴` have equal folklore 2-WL colour
multisets after every number of rounds, they are isometric.

Caveat: `Goal` covers `d = 4` only; the source asks about `d = 4` and `d = 5`. Since `ℝ⁴` embeds
isometrically in `ℝ⁵`, completeness in `ℝ⁵` implies completeness in `ℝ⁴`; so a negative answer
to `Goal` settles both dimensions, while a positive answer leaves `d = 5` open.

Formalisation choices:
* Folklore 2-WL on the complete distance graph: the round-0 colour of an ordered pair `(x₁, x₂)`
  is `dist x₁ x₂`; the round-`t+1` colour is the round-`t` colour together with the multiset of
  pairs `(χᵗ(y, x₂), χᵗ(x₁, y))` over `y ∈ S`.
* Isometry of clouds = a distance-preserving bijection `S ≃ T` (equivalent to a global rigid
  motion mapping `S` onto `T`). Empty and singleton clouds are handled correctly, since equal
  round-0 multisets force `|S| = |T|`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Boundless.Problems.Curated.Geometric2WLCompletenessR4

/-- Colour type of folklore 2-WL after `t` rounds. -/
def WL2Color : ℕ → Type
  | 0 => ℝ
  | t + 1 => WL2Color t × Multiset (WL2Color t × WL2Color t)

/-- Folklore geometric 2-WL colouring of ordered pairs of points of a finite cloud `S`. -/
noncomputable def wl2Color {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    (t : ℕ) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → WL2Color t
  | 0, p => dist p.1 p.2
  | t + 1, p =>
    (wl2Color S t p,
     S.val.map fun y => (wl2Color S t (y, p.2), wl2Color S t (p.1, y)))

/-- The multiset of round-`t` colours of all ordered pairs in `S × S`. -/
noncomputable def wl2Profile {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) (t : ℕ) :
    Multiset (WL2Color t) :=
  (S ×ˢ S).val.map (wl2Color S t)

/-- `S` and `T` are 2-WL equivalent: equal colour multisets at every round. -/
def WL2Equiv {d : ℕ} (S T : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t : ℕ, wl2Profile S t = wl2Profile T t

/-- `S` and `T` are isometric: some bijection between them preserves distances. -/
def Isometric {d : ℕ} (S T : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ e : {x // x ∈ S} ≃ {y // y ∈ T},
    ∀ x y : {x // x ∈ S}, dist (e x).1 (e y).1 = dist x.1 y.1

/-- Folklore geometric 2-WL is complete for finite clouds in `ℝ⁴`. -/
def Goal : Prop :=
  ∀ S T : Finset (EuclideanSpace ℝ (Fin 4)), WL2Equiv S T → Isometric S T

end Boundless.Problems.Curated.Geometric2WLCompletenessR4
