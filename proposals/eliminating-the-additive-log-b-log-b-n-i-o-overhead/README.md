# Eliminating the Additive log_B log_B N I/O Overhead in External-Memory Lazy B-Trees

## Question

Does there exist an external-memory sorted dictionary in the $(M, B)$ I/O model using $O(N/B)$ blocks of space that matches the optimal internal-memory lazy search tree bounds without the additive $\log_B \log_B N$ I/O overhead on insertions, deletions, key changes, and element/rank queries?

## Known

From the source abstract (arXiv:2507.00277):

> "In this paper, we design lazy B-trees, a variant of lazy search trees suitable for external memory that generalizes the speedup of B-trees over binary search trees wrt."


Rysgaard and Wild (MFCS 2025 / arXiv:2507.00277v2, Theorem 1) construct *lazy B-trees* using $O(N/B)$ blocks of space that interpolate smoothly between external-memory B-trees and priority queues, supporting:
- $\mathrm{Construct}(S)$ in $O(|S|/B)$ worst-case I/Os;
- $\mathrm{Insert}$ in $O(\log_B(N/|\Delta_i|) + \log_B \log_B |\Delta_i|)$ worst-case I/Os;
- $\mathrm{Delete}$ in $O(\log_B(N/|\Delta_i|) + \frac{1}{B}\log_2|\Delta_i| + \log_B \log_B |\Delta_i|)$ amortized I/Os;
- $\mathrm{ChangeKey}$ in $O(\log_B \log_B |\Delta_i|)$ worst-case I/Os when moving toward the nearest queried element (and amortized $O(\frac{1}{B}\log_2|\Delta_i| + \log_B \log_B |\Delta_i|)$ otherwise);
- $\mathrm{QueryElement}$ and $\mathrm{QueryRank}$ in $O(\log_B \min\{N, q\} + \frac{1}{B}\log_2|\Delta_i| + \log_B \log_B |\Delta_i| + \frac{1}{B} x \log_2 c)$ amortized I/Os (splitting a gap of size $|\Delta_i|$ into pieces of sizes $x$ and $cx$ with $c \ge 1$, ignoring external pointer update costs as noted in the v2 erratum).

In internal memory, Sandlund and Zhang (SODA 2022) eliminated the corresponding $\log \log N$ additive term using soft-heap-based gap selection and bounded-fanout priority queues. Rysgaard and Wild identify two specific barriers to porting this removal to external memory (Section 1.1 & Section 5): known external-memory soft heaps (Bhushan–Gopalan 2012) only guarantee bounds for $N = O(B(M/B)^{M/2(B+\sqrt{M/B})})$, and combining Sandlund–Zhang's bounded-fanout priority-queue interface with external priority queues remains unresolved.

## Sources

- Casper Moldrup Rysgaard and Sebastian Wild, *Towards Lazy B-Trees*, MFCS 2025 / arXiv:2507.00277v2 (Dec 2025 erratum), Section 1.1 and Section 5, https://arxiv.org/abs/2507.00277
