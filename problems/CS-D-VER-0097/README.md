# Decidability of Bisimulation for History-Deterministic Vector Addition Systems with States

## Question

Is strong bisimulation decidable for pairs of $k$-dimensional Vector Addition Systems with States (VASS) over the same finite alphabet $\Sigma$ in either or both of the following promise regimes:

1. **History-deterministic vs. history-deterministic (HD vs. HD):** given two history-deterministic VASS $\mathcal{V}_1, \mathcal{V}_2$, decide whether their initial configurations are bisimilar in the induced infinite-state labeled transition system $(Q \times \mathbb{N}^k, c_0, \to)$.
2. **History-deterministic vs. nondeterministic (HD vs. ND):** given a history-deterministic VASS $\mathcal{V}_1$ and a general nondeterministic VASS $\mathcal{V}_2$, decide whether they are bisimilar.

(Because every history-deterministic VASS is nondeterministic, decidability of Case 2 implies decidability of Case 1.)

## Known

- Czerwiński and Orlikowski (*Language Equivalence is Undecidable in VASS with Restricted Nondeterminism*, `arXiv:2510.21514v1`, Section 4 *Future research*) pose these exact two cases as open problems: *"On the other hand one can ask about decidability of bisimulation in one of the following cases: 1. history-deterministic vs history-deterministic 2. history-deterministic vs non-deterministic."*
- Jančar showed that strong bisimulation for general nondeterministic VASS (Petri nets) is undecidable, whereas bisimulation is decidable whenever at least one of the two VASS is deterministic.
- By contrast, Czerwiński and Orlikowski prove (`arXiv:2510.21514v1`, Section 3, Theorem 1, Corollary 3, and Theorem 6) that language equivalence and two-sided simulation (which are coarser than bisimulation) are already undecidable between a deterministic 2-VASS and a history-deterministic 2-VASS.
- Bose, Purser, and Totzke (CONCUR 2023 / `arXiv:2305.01981v2`) showed that checking whether an input 2-VASS is itself history-deterministic is undecidable, so both bisimulation questions are properly posed as *promise* decision problems over valid HD inputs.

## Sources

- **Primary source:** Wojciech Czerwiński and Łukasz Orlikowski (2025), *Language Equivalence is Undecidable in VASS with Restricted Nondeterminism*, `arXiv:2510.21514v1`, Sections 1, 3, and 4 ([arXiv:2510.21514](https://arxiv.org/abs/2510.21514)).
- **Related context:** Sougata Bose, David Purser, and Patrick Totzke (2023), *History-deterministic Vector Addition Systems*, CONCUR 2023 ([arXiv:2305.01981](https://arxiv.org/abs/2305.01981)).
