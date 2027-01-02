# Tight Exponential Semidefinite Extension Complexity Lower Bound for Approximating Matroid Polytopes Below Factor Two

## Question

Resolve the open problem **Tight Exponential Semidefinite Extension Complexity Lower Bound for Approximating Matroid Polytopes Below Factor Two** in Extended Formulations and Optimization Complexity — Matroid Polytope Lower Bounds. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch752D4D6.Domain6.TC3266_TightExpMatroidSDPExtensionLowerBound` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3266` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Nico Pelleriti, Sebastian Pokutta (2026-12-21), arXiv:2612.35578v1 [cs.DS; math.CO; math.OC], Exponential lower bounds for linear and semidefinite formulations and their approximations via bounded independence (https://arxiv.org/abs/2612.35578) in Extended Formulations and Optimization Complexity — Matroid Polytope Lower Bounds.

Background from the primary source abstract: A linear or semidefinite formulation of an optimization problem represents every feasible solution by one fixed point of a convex set and every instance by an affine function that takes the exact objective value at these points. We give a new lower bounding technique for the size of such formulations, exact or approximate. It bounds the nonnegative and the positive semidefinite rank of slack matrices simultaneously and rests on a local-versus-global phenomenon. We encode the instances and a subset of selected solutions by strings that look uniformly random on every small set of coordinates. Nevertheless, the slack of each selected solution, a

Verbatim excerpt from the primary source abstract: "We also construct matroids with polynomial-time independence oracles whose formulations within any fixed factor below two have size $\exp(\Omega(N/((\log N)^{5/2}(\log\log N)^3)))$."

## Sources

- [Exponential lower bounds for linear and semidefinite formulations and their approximations via bounded independence (arXiv:2612.35578)](https://arxiv.org/abs/2612.35578)
