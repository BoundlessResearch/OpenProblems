/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B128fm-FM453): the conjecture
that the height ht(Q) alone bounds the arrow multiplicities needed to mutate a rank-four
mutation-acyclic quiver to an acyclic one.

Source: Kymani T. K. Armstrong-Williams, Edward Hirst, Blake Jackson, Kyu-Hwan Lee,
"Mutation-acyclicity in rank four is decidable but not semialgebraic" (arXiv:2610.36179, math.CO,
26 Oct 2026). They prove that if a four-vertex quiver `Q` is mutation-acyclic then some mutation
sequence reaches an acyclic quiver with no arrow multiplicity exceeding `max{ht(Q), m(Q)}`, where
`ht(Q)` is the largest arrow multiplicity and `m(Q)` is the Markov invariant. They verify for height
at most 3 that `ht(Q)` alone suffices, and conjecture it in general:
"We conjecture that ht(Q) alone suffices as the bound, which would reduce the search to O(h^6)
states, and we verify this for all four-vertex quivers of height at most three."

Modelling. A quiver on four vertices is recorded by its skew-symmetric exchange matrix
`B : Fin 4 → Fin 4 → ℤ` (`B j i = -B i j`): `B i j > 0` means `B i j` arrows `i → j`. Matrix
mutation at vertex `k` (Fomin–Zelevinsky) is
    `(μ_k B) i j = -B i j`                                          if `i = k` or `j = k`,
    `(μ_k B) i j = B i j + [B i k]_+ · [B k j]_+ − [−B i k]_+ · [−B k j]_+`   otherwise,
where `[x]_+ = max x 0` (the division-free form of `B i j + (|B i k|·B k j + B i k·|B k j|)/2`).
`height B = max_{i,j} |B i j|` is `ht(Q)`. `B` is *acyclic* when its arrows have a topological order,
`∃ f : Fin 4 → ℕ, ∀ i j, 0 < B i j → f i < f j` (equivalently the digraph has no directed cycle), and
*mutation-acyclic* when some finite mutation sequence makes it acyclic.

What `Goal` states. For every skew-symmetric `B : Fin 4 → Fin 4 → ℤ` that is mutation-acyclic there is
a mutation sequence `ks` such that (i) every intermediate quiver along `ks` — i.e. every entry of
`List.scanl mutate B ks`, the quivers `B, μ_{k₁}B, μ_{k₂}μ_{k₁}B, …` — has height at most `height B`,
and (ii) the final quiver `mutatePath B ks` is acyclic. This is exactly "ht(Q) alone suffices as the
bound".

The earlier submitted statement left `height`, `minPeakMultiplicityToAcyclic` and `isMutationAcyclic`
as free structure fields with no quiver, so `minPeak ≤ height` was refuted by `1000 ≤ 1`; here the
quiver, its mutations, height and acyclicity are all defined concretely, so the bound is a real
statement about rank-four cluster quivers.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Group.Int

namespace Boundless.Problems.Curated.Rank4QuiverHeightMutationBound

/-- A rank-four quiver is its skew-symmetric exchange matrix `B : Fin 4 → Fin 4 → ℤ`. -/
abbrev Quiver4 := Fin 4 → Fin 4 → ℤ

/-- `B` is skew-symmetric (an exchange matrix): `B j i = -B i j`, forcing `B i i = 0`. -/
def IsSkewSym (B : Quiver4) : Prop := ∀ i j, B j i = - B i j

/-- Fomin–Zelevinsky matrix mutation at vertex `k`, in the division-free `max · 0` form. -/
def mutate (B : Quiver4) (k : Fin 4) : Quiver4 :=
  fun i j =>
    if i = k ∨ j = k then - B i j
    else B i j + max (B i k) 0 * max (B k j) 0 - max (- B i k) 0 * max (- B k j) 0

/-- Result of mutating `B` along the sequence `ks` (left to right). -/
def mutatePath (B : Quiver4) (ks : List (Fin 4)) : Quiver4 :=
  ks.foldl mutate B

/-- `ht(Q)`: the largest arrow multiplicity `max_{i,j} |B i j|`. -/
def height (B : Quiver4) : ℕ :=
  Finset.univ.sup fun i => Finset.univ.sup fun j => (B i j).natAbs

/-- `B` is acyclic: its arrows have a topological order (no directed cycle). -/
def IsAcyclic (B : Quiver4) : Prop :=
  ∃ f : Fin 4 → ℕ, ∀ i j, 0 < B i j → f i < f j

/-- `B` is mutation-acyclic: some finite mutation sequence makes it acyclic. -/
def IsMutationAcyclic (B : Quiver4) : Prop :=
  ∃ ks : List (Fin 4), IsAcyclic (mutatePath B ks)

/-- **FM453 (Armstrong-Williams–Hirst–Jackson–Lee, arXiv:2610.36179).** Every mutation-acyclic
    four-vertex quiver can be mutated to an acyclic quiver along a path whose intermediate quivers
    never exceed the original height `ht(Q)`. -/
def Goal : Prop :=
  ∀ B : Quiver4, IsSkewSym B → IsMutationAcyclic B →
    ∃ ks : List (Fin 4),
      (∀ C ∈ List.scanl mutate B ks, height C ≤ height B) ∧ IsAcyclic (mutatePath B ks)

end Boundless.Problems.Curated.Rank4QuiverHeightMutationBound
