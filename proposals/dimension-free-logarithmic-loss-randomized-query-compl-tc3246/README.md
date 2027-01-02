# Dimension-Free Logarithmic-Loss Randomized Query Complexity Composition Lower Bound in Terms of Outer Complexity R(f)

## Question

Resolve the open problem **Dimension-Free Logarithmic-Loss Randomized Query Complexity Composition Lower Bound in Terms of Outer Complexity R(f)** in Query Complexity and Boolean Function Composition. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch747D4D6.Domain6.TC3246_TightLogRFCompositionLowerBound` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3246` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Samruddhi Pednekar, Supartha Podder (2026-11-05), arXiv:2611.08574v1 [cs.CC], Composition Theorem for Randomized Query Complexity (https://arxiv.org/abs/2611.08574) in Query Complexity and Boolean Function Composition.

Background from the primary source abstract: For bounded-error randomized query complexity, we resolve the composition conjecture up to logarithmic factors. The general upper bound $R(f\circ g) = O\!\left(R(f)R(g)\log(R(f)+1)\right)$ was already known. Although Meiburg recently disproved constant-factor multiplicative composition for total Boolean functions, the conjecture allowing polylogarithmic losses remained open. We settle this question by proving that, for all (possibly partial) Boolean functions $f$ and $g$, \[ R(f\circ g) = \Omega\!\left(\frac{R(f)R(g)}{\log(n+1)}\right), \] where $n$ is the input size for $f$.

Verbatim excerpt from the primary source abstract: "We settle this question by proving that, for all (possibly partial) Boolean functions $f$ and $g$, \[ R(f\circ g) = \Omega\!\left(\frac{R(f)R(g)}{\log(n+1)}\right), \] where $n$ is the input size for $f$."

## Sources

- [Composition Theorem for Randomized Query Complexity (arXiv:2611.08574)](https://arxiv.org/abs/2611.08574)
