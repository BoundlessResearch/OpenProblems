import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Finite.Prod
import Mathlib.Logic.Relation

/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B182ai-AS1524): the Felsner–Weil
conjecture — for every `r ≥ 3`, does the flip graph `G_n^r` of `r`-signotopes on `n` elements have
minimum degree `n - r + 1` and is it `(n - r + 1)`-connected?

Source: "Flip Graph Connectivity for Arrangements of Pseudolines and Pseudocircles"
(arXiv:2310.19711v1, 30 Oct 2023), Conjecture 1, attributed to Felsner and Weil: "For every r ≥ 3,
the flip graph G_n^r of r-signotopes on n elements has minimum degree n − r + 1 and is
(n − r + 1)-connected." The cases `r = 1, 2` are known; for `r = 3` the paper proves only the
connectivity part, and only for `n ≤ 7` and `n ≥ 24`; the general case is open.

This is a DIFFERENT conjecture from the signotope-extendability conjecture of Bergold–Felsner–
Scheucher (arXiv:2303.04079; site entry MATH-GE-DG-0108, B96fm-CG391), which concerns non-extendable
signotopes in even ranks, not the flip graph.

What `Goal` states: for all `r n : ℕ` with `3 ≤ r` and `r ≤ n`, (i) every `r`-signotope on `Fin n`
has at least `n - r + 1` flip-neighbours (minimum-degree lower bound), and (ii) removing any set of
fewer than `n - r + 1` vertices leaves the flip graph connected ((n − r + 1)-vertex-connectivity).

Modelling choices:
* An `r`-signotope is a Boolean sign assignment `σ` on the `r`-element subsets of `Fin n` such that on
  every `(r+1)`-subset `T` the signs `x ↦ σ(T \ {x})`, in the order of `x`, change sign at most once
  (equivalently: no `a < b < c` in `T` with `σ(T\{a}) = σ(T\{c}) ≠ σ(T\{b})`).
* The flip graph: two signotopes are adjacent (`FlipAdj`) iff they differ on exactly one `r`-subset.
* CAVEAT (strength): the minimum-degree part is encoded as the lower bound `n - r + 1 ≤ degree`
  rather than the source's exact equality `degree = n - r + 1`; the lower-bound direction is the
  content of the conjecture (the matching upper bound on the degree is comparatively routine).
* Connectivity is encoded as vertex `(n - r + 1)`-connectivity: for any cut set `Cut` of size
  `< n - r + 1`, any two vertices outside `Cut` are joined by a `ReflTransGen` path of flip edges that
  avoids `Cut`.
-/

namespace Boundless.Problems.Curated.SignotopeFlipGraphConnectivity

open Classical

/-- The finite type of `r`-element subsets of `Fin n`. -/
abbrev RSub (n r : ℕ) := {s : Finset (Fin n) // s.card = r}

/-- `RSub n r` is a subtype of the finite type `Finset (Fin n)`, hence finite. -/
noncomputable instance instFintypeRSub (n r : ℕ) : Fintype (RSub n r) := Fintype.ofFinite _

/-- `σ` is an `r`-signotope on `Fin n`: on every `(r + 1)`-subset `T`, the sign sequence
`x ↦ σ(T.erase x)` has at most one sign change. -/
def IsSignotope {n r : ℕ} (σ : RSub n r → Bool) : Prop :=
  ∀ (T : Finset (Fin n)) (hT : T.card = r + 1),
    ∀ (a b c : Fin n) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T),
      a < b → b < c →
      let sa : RSub n r := ⟨T.erase a, by rw [Finset.card_erase_of_mem ha, hT]; omega⟩
      let sb : RSub n r := ⟨T.erase b, by rw [Finset.card_erase_of_mem hb, hT]; omega⟩
      let sc : RSub n r := ⟨T.erase c, by rw [Finset.card_erase_of_mem hc, hT]; omega⟩
      ¬ (σ sa = σ sc ∧ σ sa ≠ σ sb)

/-- The finite subtype of all `r`-signotopes on `Fin n`. -/
abbrev Signotope (n r : ℕ) := {σ : RSub n r → Bool // IsSignotope σ}

/-- `Signotope n r` is a subtype of the finite function type `RSub n r → Bool`, hence finite. -/
noncomputable instance instFintypeSignotope (n r : ℕ) : Fintype (Signotope n r) :=
  Fintype.ofFinite _

/-- Two `r`-signotopes are adjacent in the flip graph `G_n^r` if they differ on exactly one
`r`-element subset. -/
noncomputable def FlipAdj {n r : ℕ} (σ τ : Signotope n r) : Prop :=
  (Finset.univ.filter (fun s : RSub n r => σ.1 s ≠ τ.1 s)).card = 1

/-- Conjecture 1 (Felsner–Weil): for every `r ≥ 3` and `n ≥ r`, every vertex of the flip
graph `G_n^r` has degree at least `n - r + 1`, and deleting fewer than `n - r + 1` vertices
leaves a connected graph. -/
def Goal : Prop :=
  ∀ r n : ℕ, 3 ≤ r → r ≤ n →
    (∀ σ : Signotope n r,
      n - r + 1 ≤ (Finset.univ.filter (fun τ : Signotope n r => FlipAdj σ τ)).card) ∧
    (∀ Cut : Finset (Signotope n r),
      Cut.card < n - r + 1 →
      ∀ σ τ : Signotope n r, σ ∉ Cut → τ ∉ Cut →
        Relation.ReflTransGen (fun x y => x ∉ Cut ∧ y ∉ Cut ∧ FlipAdj x y) σ τ)

end Boundless.Problems.Curated.SignotopeFlipGraphConnectivity
