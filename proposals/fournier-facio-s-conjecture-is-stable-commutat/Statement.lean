/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B163fm-FM523): is stable
commutator length rational on free `ℚ`-groups (Fournier-Facio, Conjecture D)?

A `ℚ`-group is a group in which every element has a unique `k`-th root for every `k ≥ 1`
(Baumslag). Fournier-Facio (arXiv:2507.14009, Bull. LMS) proved that `scl` is positive on
non-identity elements of a free `ℚ`-group `F_S^ℚ` and conjectured that `scl` is rational on
`F_S^ℚ`, a question tied to rationality of `scl` on closed surface groups.

Formalisation choices:
* `IsFreeQGroup X G ι` is the universal property of the free `ℚ`-group on `X`, tested against
  `ℚ`-groups in `Type`. Group homomorphisms between `ℚ`-groups automatically preserve unique
  roots, so they are the `ℚ`-group homomorphisms. Free `ℚ`-groups exist (Baumslag 1960), so the
  hypothesis is not vacuous.
* `scl g = inf_n cl(g^n)/n`, which equals `lim cl(g^n)/n` by subadditivity (Fekete); `cl` is
  the commutator length, finite on `[G, G]`.
* Caveat: the source defines rationality for all rational chains in `C_1^H(G)`; `Goal` states the
  element version (every `g ∈ [G, G]` has rational `scl`), which the chain version implies.
-/
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Lattice.Nat

namespace Boundless.Problems.Curated.SclRationalFreeQGroups

open scoped commutatorElement

/-- A `ℚ`-group: every element has a unique `n`-th root for every `n ≥ 1`. -/
def IsQGroup (G : Type) [Group G] : Prop :=
  ∀ n : ℕ, 0 < n → Function.Bijective (fun g : G => g ^ n)

/-- `ι : X → G` exhibits `G` as the free `ℚ`-group on `X`. -/
def IsFreeQGroup (X G : Type) [Group G] (ι : X → G) : Prop :=
  IsQGroup G ∧
    ∀ (H : Type) [Group H], IsQGroup H → ∀ f : X → H, ∃! φ : G →* H, ∀ x, φ (ι x) = f x

/-- `g` is a product of `k` commutators. -/
def IsProductOfCommutators {G : Type} [Group G] (k : ℕ) (g : G) : Prop :=
  ∃ a b : Fin k → G, g = (List.ofFn fun i => ⁅a i, b i⁆).prod

/-- Commutator length (meaningful for `g ∈ [G, G]`). -/
noncomputable def commutatorLength {G : Type} [Group G] (g : G) : ℕ :=
  sInf {k | IsProductOfCommutators k g}

/-- Stable commutator length `scl g = lim cl(g^n)/n = inf_n cl(g^n)/n` (Fekete). -/
noncomputable def scl {G : Type} [Group G] (g : G) : ℝ :=
  ⨅ n : ℕ, (commutatorLength (g ^ (n + 1)) : ℝ) / (n + 1)

def Goal : Prop :=
  ∀ (X G : Type) [Group G] (ι : X → G), IsFreeQGroup X G ι →
    ∀ g ∈ commutator G, ∃ q : ℚ, scl g = q

end Boundless.Problems.Curated.SclRationalFreeQGroups
