# The Mutually-Entangled-State (UBB) Conjecture in Every Local Dimension

## Question

Let $d \ge 2$ be an integer, and let $\mathcal{M}_d \subset \mathbb{CP}^{d^2-1}$ denote the locus of rays of maximally entangled pure states of a bipartite $d \times d$ quantum system $\mathbb{C}^d \otimes \mathbb{C}^d$, i.e., unit vectors $\psi \in \mathbb{C}^d \otimes \mathbb{C}^d$ whose reduced density matrix on the first subsystem satisfies
$$\rho_A(\psi) = \operatorname{Tr}_B |\psi\rangle\langle\psi| = \frac{1}{d} I_d.$$
Is it true that for every integer $d \ge 2$ and every global bipartite unitary $U \in U(d^2)$,
$$\mathcal{M}_d \cap U \mathcal{M}_d \neq \varnothing,$$
or equivalently, that every bipartite unitary maps at least one maximally entangled input state $\psi$ to a maximally entangled output state $U\psi$ (the *unitary-times-Bell-is-Bell* or UBB property)?

## Known

From the source abstract (arXiv:2612.09574):

> "We prove that for every unitary operator on a d-by-d bipartite system, there is a pure state that is maximally entangled both before and after the operator is applied."


In geometric terms, $\mathcal{M}_d \cong \mathrm{PSU}(d)$ embeds into $\mathbb{CP}^{d^2 - 1}$ as a compact homogeneous monotone Lagrangian submanifold of minimal Maslov number $2d$, and a unitary gate $U \in U(d^2)$ acts projectively by a Hamiltonian diffeomorphism. A failure of the intersection $\mathcal{M}_d \cap U\mathcal{M}_d \neq \varnothing$ would yield a bipartite gate imposing a strict entanglement ceiling from maximally entangled inputs.

In *Maximally entangled states are non-displaceable in prime-power local dimensions* (`arXiv:2612.09574v1`, Dec 2026, Theorem 1.1), Adam Sawicki, Aleksandra Borówka, and Karol Życzkowski prove the stronger symplectic non-displaceability statement $\mathcal{M}_d \cap \phi(\mathcal{M}_d) \neq \varnothing$ for every Hamiltonian diffeomorphism $\phi$ of $(\mathbb{CP}^{d^2-1}, \omega_{\mathrm{FS}})$ whenever $d = p^r$ is a prime power, via non-vanishing self-Floer cohomology $HF(\mathcal{M}_d, \mathcal{M}_d, \mathbb{F}_p) \neq 0$ (as well as an explicit KAK proof for $d = 2$). For composite non-prime-power local dimensions (starting at $d = 6$), Floer-theoretic obstructions over every field vanish, and the general case (**Conjecture 7.1**, Section 7.2 of `arXiv:2612.09574v1`) remains open.

## mathematical formulation

Formalized constructively in [the mathematical statement](../../Boundless/Problems/Curated/AS1579.lean) under [`AI4S.AS1579.AS1579_ubb_conjecture`](../../Boundless/Problems/Curated/AS1579.lean#L71-L75). Bipartite pure states are represented as [`BipartiteState`](../../Boundless/Problems/Curated/AS1579.lean#L42), with reduced density matrix [`reducedDensityA`](../../Boundless/Problems/Curated/AS1579.lean#L46-L47), maximal-entanglement predicate [`IsMaximallyEntangled`](../../Boundless/Problems/Curated/AS1579.lean#L51-L52), global unitary action [`applyBipartiteUnitary`](../../Boundless/Problems/Curated/AS1579.lean#L55-L57), generalized Bell state [`bellState`](../../Boundless/Problems/Curated/AS1579.lean#L60-L61), and computational basis product state [`productBasisState`](../../Boundless/Problems/Curated/AS1579.lean#L64-L65). Five proved sanity theorems verify unit normalization ([`isMaximallyEntangled_norm_sq_sum`](../../Boundless/Problems/Curated/AS1579.lean#L78-L92)), global phase invariance ([`isMaximallyEntangled_phase_invariant`](../../Boundless/Problems/Curated/AS1579.lean#L96-L107)), maximal entanglement of the generalized Bell state ([`bellState_isMaximallyEntangled`](../../Boundless/Problems/Curated/AS1579.lean#L111-L135)), satisfaction for the identity unitary ([`ubb_holds_for_identity`](../../Boundless/Problems/Curated/AS1579.lean#L138-L143)), and non-entanglement of $|0,0\rangle$ for $d \ge 2$ ([`productBasisState_not_isMaximallyEntangled`](../../Boundless/Problems/Curated/AS1579.lean#L147-L164)).

## Sources

- [Maximally entangled states are non-displaceable in prime-power local dimensions (Sawicki, Borówka, and Życzkowski, 2026, arXiv:2612.09574v1)](https://arxiv.org/abs/2612.09574)
