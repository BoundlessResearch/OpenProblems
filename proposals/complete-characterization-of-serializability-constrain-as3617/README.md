# Complete Characterization of Serializability Constraints for Network Coding on General Cyclic Graphs

## Question

In network coding over a general directed graph $G = (V, E)$ that may contain directed cycles, a valid network code must be serializable -- meaning the message-generation functions on edges allow an acyclic operational evaluation free of paradoxical circular dependencies. For directed acyclic graphs (DAGs), feasibility of a network coding instance reduces to optimization over the closure of the entropic cone $\overline{\Gamma^*}$ subject to well-understood graph-induced conditional-entropy constraints. Blasiak and Kleinberg (arXiv:1001.1373v1) initiate the systematic study of serializability on cyclic graphs, proving that serializability cannot be detected solely from the Shannon entropy profile of edge subsets while giving a polynomial-time algorithm to decide serializability of a given code and introducing information vortices as dual certificates. Classify and characterize the complete set of information-theoretic and combinatorial constraints imposed by serializability on achievable rate tuples in general cyclic directed networks, and determine whether the cyclic network coding feasibility region admits a finite or effectively enumerable characterization relative to the entropic region $\overline{\Gamma^*}$.

## Known

Cyclic communication topologies arise routinely in wireless mesh, peer-to-peer, and feedback-enabled data networks, yet extending the entropic-polytope characterization of DAG network coding to cyclic graphs requires capturing causal serializability. Blasiak and Kleinberg (arXiv:1001.1373v1) show Shannon entropies alone cannot detect serializability, leaving the complete classification of serializability constraints open.

As stated in the primary source: "In the case of directed acyclic graphs, these constraints are completely understood, but for general graphs the problem of enumerating them remains open: it is not known how to classify the constraints implied by a property that we call serializability, which refers to the absence of paradoxical circular dependencies in a network code."

## Sources

- [The Serializability of Network Codes (arXiv:1001.1373)](https://arxiv.org/abs/1001.1373)
