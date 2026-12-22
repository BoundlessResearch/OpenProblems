/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B137fm-FM470): the
Berger–Mani sharp bound for sum-intersecting families.

Question: Aaron Berger and Nitya Mani (On sum-intersecting families of positive integers,
arXiv:2304.14167) call a family `F` of subsets of `{1, …, n}` *sum-intersecting* if for every
two members `A, B ∈ F` the intersection `A ∩ B` contains a solution of `x + y = z` (a Schur
triple). They prove that every sum-intersecting family has at most `0.32 · 2^n` members and
conjecture the sharp bound: "We conjecture that any such sum-intersecting family must have size
at most `1/4 · 2^n` (which would be tight if correct)."

What `Goal` states: for every `n ≥ 2` and every sum-intersecting family
`F ⊆ 2^{\{1, …, n\}}`, `4 · |F| ≤ 2^n`, i.e. `|F| ≤ 2^{n-2}`. A family exceeding this bound
would refute `Goal`.

Formalisation choices:
* The ground set `{1, …, n}` is encoded as `Fin n` with the element `i : Fin n` standing for the
  integer `i.val + 1`; thus a Schur triple `x + y = z` becomes
  `(x.val + 1) + (y.val + 1) = (z.val + 1)`.
* A Schur triple allows `x = y` (the equation `x + y = z` is taken with no distinctness
  requirement), matching the paper's definition.
* `IsSumIntersecting` quantifies over *all* ordered pairs `A, B ∈ F`, including `A = B`; the
  case `A = B` forces every member of the family to contain a Schur triple inside itself. This is
  the pairwise-intersection reading of "sum-intersecting" used by Berger and Mani.
* `F : Finset (Finset (Fin n))` is the family; `F.card` is `|F|`. The bound is stated in the
  cleared form `4 * F.card ≤ 2 ^ n` over `ℕ`.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fin.Basic

namespace Boundless.Problems.Curated.SumIntersectingFamilies

/-- `S ⊆ {1, …, n}` (encoded in `Fin n` via `i ↦ i.val + 1`) contains a Schur triple
`x + y = z`, with `x = y` allowed. -/
def ContainsSumTriple {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∃ x y z : Fin n, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ (x.val + 1) + (y.val + 1) = (z.val + 1)

/-- A family `F ⊆ 2^{\{1, …, n\}}` is sum-intersecting: for every `A, B ∈ F` (including
`A = B`) the intersection `A ∩ B` contains a Schur triple. -/
def IsSumIntersecting {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ContainsSumTriple (A ∩ B)

/-- Berger–Mani conjecture: every sum-intersecting family of subsets of `{1, …, n}` (`n ≥ 2`)
has at most `2^{n-2}` members, i.e. `4 · |F| ≤ 2^n`. -/
def Goal : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ F : Finset (Finset (Fin n)),
      IsSumIntersecting F →
        4 * F.card ≤ 2 ^ n

end Boundless.Problems.Curated.SumIntersectingFamilies
