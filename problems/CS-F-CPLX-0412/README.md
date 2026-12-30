# Separation of P and NP ∩ coNP Relative to a Random Oracle

## Question

For a binary oracle $A \subseteq \{0, 1\}^*$ chosen uniformly at random (each bit $A(q) \in \{0, 1\}$ sampled independently and uniformly at random over $q \in \{0, 1\}^*$, i.e., equipped with the fair-coin product probability measure on Cantor space $\{0, 1\}^{\mathbb{N}}$), does
$$\mathsf{P}^A \neq \mathsf{NP}^A \cap \mathsf{coNP}^A$$
hold with probability $1$ (almost surely)? Equivalently, since $\mathsf{P}^A = \mathsf{NP}^A \cap \mathsf{coNP}^A$ is a tail event with measure $0$ or $1$ by Kolmogorov's $0$-$1$ law, does $\mathsf{P}^A = \mathsf{NP}^A \cap \mathsf{coNP}^A$ hold or fail relative to a random oracle $A$?

## Known

In their landmark 1981 paper *Relative to a Random Oracle $A$, $\mathsf{P}^A \neq \mathsf{NP}^A \neq \mathsf{coNP}^A$ with Probability $1$*, Charles H. Bennett and John Gill proved that $\mathsf{P}^A \neq \mathsf{NP}^A$ almost surely relative to a random oracle $A$, and that $\mathsf{P}^\pi \neq \mathsf{NP}^\pi \cap \mathsf{coNP}^\pi$ almost surely relative to a random permutation $\pi$, while leaving open whether $\mathsf{P}^A = \mathsf{NP}^A \cap \mathsf{coNP}^A$ relative to a random oracle $A$.

In *Random Permutations in Computational Complexity* (MFCS 2025, `LIPIcs.MFCS.2025.58`; `arXiv:2511.08786v1`, November 2025), **John M. Hitchcock, Adewale Sekoni, and Hadi Shafei** (note: the batch submission omitted first author John M. Hitchcock, which is restored here) introduced resource-bounded measure for permutations and proved that $\mathsf{P}^\pi \neq \mathsf{NP}^\pi \cap \mathsf{coNP}^\pi$ holds for every individually polynomial-time betting-game random permutation $\pi$, as well as implications linking the random-oracle question to resource-bounded measure hypotheses ($\mathsf{NP} \cap \mathsf{coNP} \not\subseteq_{\text{meas}} \mathsf{EXP}$ vs $\mathsf{BPP} \subseteq_{\text{meas}} \mathsf{EXP}$). As their abstract notes: *"Whether $\mathsf{P}^A = \mathsf{NP}^A \cap \mathsf{coNP}^A$ holds relative to a random oracle $A$ remains open."* (Distinct from the paper's random-permutation vs. random-oracle reducibility question and from `CS-F-CPLX-0032`, which tracks unrelativized $\mathsf{P} \neq \mathsf{NP} \cap \mathsf{coNP}$.)

## Lean statement

Re-formalized cleanly in [`TC1097.lean`](../../Boundless/Problems/Curated/TC1097.lean) as [`DriveCurated.Batch210.TC1097.BennettGillRandomOracle`](../../Boundless/Problems/Curated/TC1097.lean) (replacing the batch submission's free-field `decideWithOracle` decider, which collapsed `P^A = NP^A ∩ coNP^A`, and its non-measure `MatchesPrefix` proxy). Equips Cantor space `ℕ → Bool` with Mathlib's infinite i.i.d. fair-coin product probability measure `MeasureTheory.Measure.infinitePi` (`cantorMeasure`), connects streams `ω : ℕ → Bool` to binary string oracles `oracleOf ω : List Bool → Bool` via an explicit computable bijection `queryEquiv : List Bool ≃ ℕ` (proved inverse round-trips `decodeQuery_encodeQuery` and `encodeQuery_decodeQuery`), and defines genuine finite-state two-tape Oracle Turing machines (`OracleTable q`, work tape + query tape, local step transitions, polynomial step budget `polyBound c k x.length`) generating `InPOracle`, `InNPOracle`, and `InCoNPOracle`. States the open Bennett–Gill separation polarity `∀ᵐ ω ∂cantorMeasure, RelativizedPSeparatesNPInterCoNP (oracleOf ω)` (whose negation is the measure-1 equality polarity by Kolmogorov's 0-1 law), together with proved sanity theorems (`decodeQuery_encodeQuery`, `encodeQuery_decodeQuery`, `empty_in_POracle`, `inPOracle_subset_inNPOracle`, and `inPOracle_subset_inCoNPOracle`).

## Sources

- [Random Permutations in Computational Complexity (Hitchcock, Sekoni, and Shafei, MFCS 2025)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2025.58)
- [Random Permutations in Computational Complexity (Hitchcock, Sekoni, and Shafei, arXiv 2025)](https://arxiv.org/abs/2511.08786)
