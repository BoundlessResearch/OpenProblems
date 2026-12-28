# Sparse Paving Matroids Are Subsequence-Interchangeably Base Orderable (SIBO)

## Question

A matroid $M$ of rank $r$ is **sparse paving** if every two distinct non-basis $r$-element subsets (circuit-hyperplanes) intersect in at most $r - 2$ elements. A matroid $M$ of rank $r$ is **subsequence-interchangeably base orderable (SIBO)** if for every pair of bases $A, B$ of $M$, there exist orderings $a_1, \dots, a_r$ of $A$ and $b_1, \dots, b_r$ of $B$ such that
$$(B \setminus \{b_i, \dots, b_j\}) \cup \{a_i, \dots, a_j\}$$
is a basis of $M$ for every $1 \le i \le j \le r$.

Is every sparse paving matroid SIBO?

## Known

- Garamvölgyi, Mizutani, Oki, Schwarcz, and Yamaguchi (ICALP 2025) introduced the SIBO property in connection with the proximity conjecture for group-labeled matroids, proving that SIBO matroids satisfy strong proximity bounds.
- In Conjecture 6.1 (p. 85:14), they conjecture: *"Every sparse paving matroid is SIBO. We have checked the validity of the conjecture up to rank 6 using a SAT solver."*
- Sparse paving matroids are widely conjectured to constitute asymptotically almost all matroids; establishing that they are SIBO would settle the proximity conjecture for this central class of matroids.

## Sources

- Dániel Garamvölgyi, Ryuhei Mizutani, Taihei Oki, Tamás Schwarcz, and Yutaro Yamaguchi, *Towards the Proximity Conjecture on Group-Labeled Matroids*, ICALP 2025, LIPIcs Vol. 334, Article 85, pp. 85:1–85:17 ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.85/LIPIcs.ICALP.2025.85.pdf)).
