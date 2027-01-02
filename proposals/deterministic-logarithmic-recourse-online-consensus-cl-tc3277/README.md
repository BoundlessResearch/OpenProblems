# Deterministic Logarithmic-Recourse Online Consensus Clustering Breaking the Four-Thirds Approximation Barrier

## Question

Resolve the open problem **Deterministic Logarithmic-Recourse Online Consensus Clustering Breaking the Four-Thirds Approximation Barrier** in Online and Dynamic Algorithms — Consensus Clustering. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch755D4D6.Domain6.TC3277_DetOnlineConsensusClusteringSub43` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3277` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Sk Ruhul Azgor, Diptarka Chakraborty, Kushagra Chatterjee, Debarati Das, Tien-Long Nguyen (2026-12-07), arXiv:2612.11343v1 [cs.DS], Consensus Clustering: Online and Fully Dynamic (https://arxiv.org/abs/2612.11343) in Online and Dynamic Algorithms — Consensus Clustering.

Background from the primary source abstract: Consensus clustering combines several clusterings of the same data set into a single partition that reflects the groupings shared by the inputs. In the \emph{median partition problem}, the goal is to find a partition that minimizes the total number of pairwise disagreements with the input clusterings. Wakabayashi [Resenhas 1998] showed that computing an exact median partition is NP-hard, and Ailon, Charikar, and Newman [STOC 2005] gave a $4/3$-approximation. In this work, we study consensus clustering in the online and fully dynamic settings. Our starting point is a new randomized offline algorithm that improves the two-decade-old approximati

Verbatim excerpt from the primary source abstract: "In $O(1)$ time, we can further report the cluster label of an active vertex or determine whether two active vertices belong to the same cluster."

## Sources

- [Consensus Clustering: Online and Fully Dynamic (arXiv:2612.11343)](https://arxiv.org/abs/2612.11343)
