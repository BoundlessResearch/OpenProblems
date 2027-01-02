# Super-Linear Wire Complexity Lower Bounds for Constant-Depth Robust Polynomial-Weight Sigmoidal Circuits with Noticeable Separation

## Question

Resolve the open problem **Super-Linear Wire Complexity Lower Bounds for Constant-Depth Robust Polynomial-Weight Sigmoidal Circuits with Noticeable Separation** in Circuit Complexity and Neural Computation. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch746D4D6.Domain6.TC3241_ConstantDepthSigmoidSuperlinearWires` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3241` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Jiatu Li, Daniel Reichman, Ryan Williams, Tony Wu (MIT and WPI, 2026-11-16), arXiv:2611.21910v1 [cs.CC], New Gate, Weight and Wire Complexity Bounds for Sigmoid Neural Networks (https://arxiv.org/abs/2611.21910) in Circuit Complexity and Neural Computation.

Background from the primary source abstract: Feedforward neural networks with sigmoid activations are of fundamental importance in neural computation. However, our understanding of the circuit complexity of such networks for implementing Boolean functions remains limited. The analog output of the sigmoid, along with its transcendental nature, leads to unique mathematical challenges for proving lower bounds. Introducing new techniques, we establish new upper and lower bounds on the complexity of sigmoidal networks computing Boolean functions: We prove nearly tight bounds for the wire complexity of computing PARITY with such networks of constant depth and polynomial-bounded weights. We extend the size lower bound of Kane and Williams [STOC'16] against depth-$3$ threshold circuits, to depth-3 sigmoidal networks with polynomial weights, proving a $\Omega(n^{1.5}/(\log n)^{O(1)})$ size lower bound for computing an explicit function in $\mathsf{P}$. We prove that every symmetric function on $n$ bits can be computed by a depth-$3$ sigmoidal network with $O(n)$ wires and polynomial weights. This stands in stark contrast with threshold circuits of $d=O(1)$ depth, where $n^{1+\alpha_d}$-wire lower bounds are known for $\alpha_d > 0$. We also answer a few fundamental problems related to sigmoidal networks, including proving new simulations and separations between threshold circuits and sigmoidal networks. We establish these results using a variety of techniques, including random restrictions for sigmoid gates, analyzing the average sensitivity of networks with sigmoids, simulation arguments, and using tools from approximation theory, complex analysis, and algebraic geometry.

Verbatim excerpt from the primary source abstract: "We establish these results using a variety of techniques, including random restrictions for sigmoid gates, analyzing the average sensitivity of networks with sigmoids, simulation arguments, and using tools from approximation theory, complex analysis, and algebraic geometry."

## Sources

- [New Gate, Weight and Wire Complexity Bounds for Sigmoid Neural Networks (arXiv:2611.21910)](https://arxiv.org/abs/2611.21910)
