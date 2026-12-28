/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B179ccf-TC975): the local
list-colouring version of Reed's conjecture — is every graph `L`-colourable whenever each vertex
`v` has a list of size at least `⌈(d(v) + 1 + ω(v))/2⌉`?

Source: T. Kelly and L. Postle, "A local epsilon version of Reed's Conjecture" (arXiv:1911.02672).
They conjecture: "if G is a graph with list-assignment L such that for each vertex v of G,
|L(v)| ≥ ⌈½(d(v) + 1 + ω(v))⌉, where d(v) is the degree of v and ω(v) is the size of the largest
clique containing v, then G is L-colorable." Only ε versions are proven (Kelly and Postle prove an
analogous statement with `½` relaxed, for `ε ≤ 1/330` under mild additional assumptions); the
conjecture itself is open.

This is the STRONGER LOCAL version of the global list-chromatic Reed bound recorded as
CS-F-GRPH-0149 (Bonamy, Kelly, Nelson and Postle, arXiv:1803.01051,
`χ_ℓ(G) ≤ ⌈½(Δ + 1 + ω)⌉`). A per-vertex list-size hypothesis `|L(v)| ≥ ⌈½(d(v)+1+ω(v))⌉`
implies the global bound, but the global bound does not imply this local one; the two are distinct
problems (local ⇒ global, not conversely).

What `Goal` states: for every simple graph `g` on `Fin n` (`n ≥ 1`) and every list-assignment
`L : Fin n → Finset ℕ`, if for each vertex `v` (with local clique number `ω(v)`)
`|L(v)| ≥ ⌈(d(v) + 1 + ω(v))/2⌉`, then `g` admits a proper `L`-colouring.

Modelling choices (definitions copied from the repository machine model):
* Graphs are adjacency matrices on `Fin n`, loopless and symmetric (`Simple`).
* `ω(v)` is pinned to the true local clique number: `IsLocalCliqueNum g v (om v)` says `om v` is the
  size of the largest clique containing `v` (there is a clique of that size, and none larger).
* `⌈a/2⌉` is `ceilHalf a = (a + 1) / 2` in `ℕ`.
* A proper `L`-colouring `col : Fin n → ℕ` satisfies `col v ∈ L v` and `col u ≠ col v` on every edge.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange

namespace Boundless.Problems.Curated.LocalListColouringReed

/-- Adjacency matrix on `n` vertices. -/
abbrev Graph (n : Nat) := Fin n → Fin n → Bool

/-- Simple undirected: loopless and symmetric. -/
def Simple {n : Nat} (g : Graph n) : Prop :=
  (∀ v, g v v = false) ∧ ∀ u v, g u v = g v u

/-- Degree of vertex `v` in `g`: the number of neighbours. -/
def deg {n : Nat} (g : Graph n) (v : Fin n) : Nat :=
  ((List.finRange n).filter (fun u => g v u)).length

/-- `C : Finset (Fin n)` is a clique of `g` containing vertex `v`. -/
def IsCliqueContaining {n : Nat} (g : Graph n) (v : Fin n) (C : Finset (Fin n)) : Prop :=
  v ∈ C ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → g x y = true

/-- `om` is the exact local clique number of `v` in `g`: the size of the largest clique
containing `v`. -/
def IsLocalCliqueNum {n : Nat} (g : Graph n) (v : Fin n) (om : Nat) : Prop :=
  (∃ C : Finset (Fin n), IsCliqueContaining g v C ∧ C.card = om) ∧
  (∀ C : Finset (Fin n), IsCliqueContaining g v C → C.card ≤ om)

/-- A proper list colouring of `g` from `L : Fin n → Finset ℕ`. -/
def IsProperLColoring {n : Nat} (g : Graph n) (L : Fin n → Finset Nat) (col : Fin n → Nat) : Prop :=
  (∀ v, col v ∈ L v) ∧ (∀ u v, g u v = true → col u ≠ col v)

/-- Ceiling of `a / 2` in `ℕ`: `(a + 1) / 2`. -/
def ceilHalf (a : Nat) : Nat := (a + 1) / 2

/-- Kelly–Postle (arXiv:1911.02672): the local list-colouring version of Reed's conjecture. -/
def Goal : Prop :=
  ∀ (n : Nat) (g : Graph n) (L : Fin n → Finset Nat) (om : Fin n → Nat),
    n ≥ 1 → Simple g →
    (∀ v : Fin n, IsLocalCliqueNum g v (om v)) →
    (∀ v : Fin n, (L v).card ≥ ceilHalf (deg g v + 1 + om v)) →
    ∃ col : Fin n → Nat, IsProperLColoring g L col

end Boundless.Problems.Curated.LocalListColouringReed
