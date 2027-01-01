# Stationarity and Implicit Hypergradient Convergence for Joint Multi-Slot Spectrum Cartography, Beam-Hopping Scheduling, and Robust Power Control in LEO Satellite Networks

## Question

In beam-hopping Low Earth Orbit (LEO) satellite networks, spectrum cartography reconstructs spatial propagation gains and uncertainty maps from sparse ground measurements to guide interference-aware resource allocation. In *CartoPower* (arXiv:2612.48873), Tao and Tan formulate a single-slot bilevel decision-focused optimization problem in which the upper level trains a neural spectrum cartography model $\theta$ while the lower level maximizes Weighted Sum Rate (WSR) over continuous transmit powers $p$ subject to cartography-dependent robust spatial interference constraints. Because the learned cartography parameterizes the lower-level *feasible set* rather than only the objective, they introduce a smooth conservative approximation of the robust max gauge, a feasibility-preserving fixed-point solver, and a bordered KKT adjoint system to compute implicit hypergradients without unrolling.

However, operational LEO beam-hopping constellations evolve rapidly across $T$ time slots due to orbital motion, discrete beam-illumination schedules $b_t \in \{0, 1\}^M$ (coupled with per-satellite illumination budgets and cross-slot queue/energy constraints), and time-varying measurement arrival. Extending CartoPower from single-slot continuous power control to coupled multi-slot cartography, discrete beam scheduling, and power control introduces mixed-integer nonconvex lower-level dynamics where classical smooth bordered-KKT implicit differentiation breaks down. As the authors explicitly state:
> "Future work will extend CartoPower to joint multi-slot cartography, beam scheduling, and power control."

## Known

In beam-hopping Low Earth Orbit (LEO) satellite networks, spectrum cartography reconstructs spatial propagation gains and uncertainty maps from sparse ground measurements to guide interference-aware resource allocation. In *CartoPower* (arXiv:2612.48873), Tao and Tan formulate a single-slot bilevel decision-focused optimization problem in which the upper level trains a neural spectrum cartography model $\theta$ while the lower level maximizes Weighted Sum Rate (WSR) over continuous transmit powers $p$ subject to cartography-dependent robust spatial interference constraints. Because the learned cartography parameterizes the lower-level *feasible set* rather than only the objective, they introduce a smooth conservative approximation of the robust max gauge, a feasibility-preserving fixed-point solver, and a bordered KKT adjoint system to compute implicit hypergradients without unrolling.

However, operational LEO beam-hopping constellations evolve rapidly across $T$ time slots due to orbital motion, discrete beam-illumination schedules $b_t \in \{0, 1\}^M$ (coupled with per-satellite illumination budgets and cross-slot queue/energy constraints), and time-varying measurement arrival. Extending CartoPower from single-slot continuous power control to coupled multi-slot cartography, discrete beam scheduling, and power control introduces mixed-integer nonconvex lower-level dynamics where classical smooth bordered-KKT implicit differentiation breaks down. As the authors explicitly state:
> "Future work will extend CartoPower to joint multi-slot cartography, beam scheduling, and power control."

## Sources

- [Bilevel Decision-Focused Spectrum Cartography for Robust Power Control in LEO Satellite Networks (arXiv:2612.48873)](https://arxiv.org/abs/2612.48873)
