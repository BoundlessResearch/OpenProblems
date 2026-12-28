/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B180ai-AS1516):
the Edoukou conjecture on rational points of a degree-`d` hypersurface meeting a
non-degenerate Hermitian threefold.

Mrinmoy Datta and Subrata Manna, "Maximum number of points on an intersection of a cubic
threefold and a non-degenerate Hermitian threefold", arXiv:2406.07326 (11 Jun 2024),
state (Conjecture 1, due to Edoukou [8]):

  Let `F ∈ F_{q²}[x₀, …, x₄]` be a homogeneous polynomial of degree `d` and `V₃` a
  non-degenerate Hermitian threefold in `P⁴(F_{q²})`. If `d ≤ q`, then
  `|V(F)(F_{q²}) ∩ V₃| ≤ d (q⁵ + q²) + q³ + 1`.

Edoukou proved the case `d = 2`; Datta–Manna prove `d = 3` for `q ≥ 7`; the conjecture
"remained open to date" in general (`d ≥ 4` open).

`Goal` states Conjecture 1 for the standard non-degenerate Hermitian threefold
`∑ᵢ xᵢ^{q+1} = 0` (every non-degenerate Hermitian threefold is projectively equivalent over
`F_{q²}` to this diagonal form, so this is without loss of generality).

Formalisation choices:
* Projective counting is replaced by affine counting: each projective `F_{q²}`-point of
  `V(F) ∩ V₃` corresponds to exactly `q² - 1` nonzero affine solutions `x : Fin 5 → K`, since
  `F` is homogeneous of degree `d` and the Hermitian form is homogeneous of degree `q + 1`
  (`∑ (t·xᵢ)^{q+1} = t^{q+1} ∑ xᵢ^{q+1}`). Hence `Goal` bounds the affine count by
  `(q² - 1) · (d(q⁵+q²)+q³+1)`, equivalent to the projective bound.
* `V₃` is fixed to the diagonal Hermitian form `∑ᵢ xᵢ^{q+1} = 0` (WLOG, as above).
* CAVEAT: the paper's working convention (Section 4) is `1 < d ≤ q`, with `d = 1` already
  settled by linear sections; `Goal` uses `1 ≤ d ≤ q`, i.e. it additionally includes the
  (true, trivial) case `d = 1`. The substantive open content is identical.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Boundless.Problems.Curated.EdoukouHermitianThreefold

open Classical Finset

/-- Nonzero affine points `x : Fin 5 → K` lying on both `V(F)` and the standard
non-degenerate Hermitian threefold `∑ i, (x i)^(q + 1) = 0`. -/
noncomputable def affineIntersection {K : Type} [Field K] [Fintype K]
    (q : ℕ) (F : MvPolynomial (Fin 5) K) : Finset (Fin 5 → K) :=
  Finset.univ.filter (fun x : Fin 5 → K =>
    x ≠ 0 ∧ MvPolynomial.eval x F = 0 ∧ ∑ i : Fin 5, (x i) ^ (q + 1) = 0)

/-- Edoukou Conjecture (Conjecture 1): for any finite field `K` of cardinality `q²` (`q ≥ 2`)
and any nonzero homogeneous polynomial `F ∈ K[x₀, …, x₄]` of degree `1 ≤ d ≤ q`, the
number of projective `K`-rational points in `V(F) ∩ V₃` is at most
`d * (q⁵ + q²) + q³ + 1`. -/
def Goal : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (q d : ℕ) (F : MvPolynomial (Fin 5) K),
    2 ≤ q →
    Fintype.card K = q ^ 2 →
    1 ≤ d → d ≤ q →
    F ≠ 0 →
    F.IsHomogeneous d →
    (affineIntersection q F).card ≤ (q ^ 2 - 1) * (d * (q ^ 5 + q ^ 2) + q ^ 3 + 1)

end Boundless.Problems.Curated.EdoukouHermitianThreefold
