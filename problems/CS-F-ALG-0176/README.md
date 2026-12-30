# Polynomial-Time Exact Solvability of the Constant-d Unanimous Vote Problem

## Question

In the **$d$-ary Unanimous Vote problem**, we are given $n \ge 1$ independent random dice $X_0, \dots, X_{n-1}$, each taking values in a fixed set of $d$ colors $\{0, \dots, d-1\}$ with explicitly specified rational probabilities $p(i, c) \in \mathbb{Q}_{\ge 0}$ ($\sum_{c=0}^{d-1} p(i, c) = 1$). A schedule chooses a permutation $\pi \in S_n$ in which to roll the dice sequentially, stopping as soon as it is certain that the rolled dice are not unanimous (or after all $n$ dice have been rolled). Because roll $k+1$ (for $1 \le k \le n - 1$) occurs if and only if the first $k$ rolled dice agree on a common color, the exact expected number of rolls is
$$\mathbb{E}[\mathrm{rolls}(\pi)] = 1 + \sum_{k=1}^{n-1} \sum_{c=0}^{d-1} \prod_{j=0}^{k-1} p(\pi(j), c).$$

Given a rational threshold $B \in \mathbb{Q}$, does there exist for **every fixed constant $d \ge 3$** a deterministic polynomial-time algorithm deciding whether there exists a permutation $\pi \in S_n$ with $\mathbb{E}[\mathrm{rolls}(\pi)] \le B$?

## Known

The binary ($d = 2$) Unanimous Vote problem was shown to be solvable in polynomial time by F. D. Keles, L. Hellerstein, K. Marwaha, C. Musco, and X. Yang (*SOSA 2026*, `arXiv:2510.16678`). In *On Extensions of the Unanimous Vote Problem* (`arXiv:2609.36508v1`, September 2026), Evan J. R. Brody, Haya Diwan, Lisa Hellerstein, and Thomas Lidbetter analyze the $d$-ary generalization (Section 3): they design a polynomial-time approximation scheme (PTAS, Theorem 6) and prove that when $d$ is unbounded and part of the input, exact optimization is NP-hard via reduction from Exact Cover by 3-Sets (Appendix C.2). In Section 6, the authors explicitly highlight as open whether the exact $d$-ary problem can be solved in polynomial time for constant $d \ge 3$.

From the abstract of arXiv:2609.36508: "The Unanimous Vote problem is to determine a fixed order in which to flip each of $n$ biased coins, where each coin can be flipped only once, such that the expected number of flips until seeing both a head and a tail (or flipping all coins) is minimized."

## Lean statement

Formalized in [`TC1130.lean`](../../Boundless/Problems/Curated/TC1130.lean) as [`DriveCurated.Batch218.TC1130.ConstantDAryUnanimousVoteExactPoly`](../../Boundless/Problems/Curated/TC1130.lean#L169-L170). The file provides a standalone single-tape deterministic Turing machine model and complexity class [`InP`](../../Boundless/Problems/Curated/TC1130.lean#L108-L109), rational probability distributions [`UnanimousVoteInstance`](../../Boundless/Problems/Curated/TC1130.lean#L113-L118), exact expected roll count [`expectedRolls`](../../Boundless/Problems/Curated/TC1130.lean#L128-L129), canonical self-delimiting binary encoding [`encodeUnanimousVote`](../../Boundless/Problems/Curated/TC1130.lean#L150-L154), and threshold decision language [`UnanimousVoteLang`](../../Boundless/Problems/Curated/TC1130.lean#L162-L164). Sanity theorems verify [`expectedRolls_n_one`](../../Boundless/Problems/Curated/TC1130.lean#L173-L177) ($n=1 \mapsto 1$), [`expectedRolls_n_two`](../../Boundless/Problems/Curated/TC1130.lean#L180-L191) ($n=2 \mapsto 2$), and a concrete $d = 3, n = 3$ witness ([`sampleVoteInst_refl_eq`](../../Boundless/Problems/Curated/TC1130.lean#L222-L245), [`sampleVoteInst_swap_eq`](../../Boundless/Problems/Curated/TC1130.lean#L249-L283), [`sampleVoteInst_witness`](../../Boundless/Problems/Curated/TC1130.lean#L287-L292)).

## Sources

- [On Extensions of the Unanimous Vote Problem (Brody, Diwan, Hellerstein, Lidbetter, Sep 2026, arXiv:2609.36508v1)](https://arxiv.org/abs/2609.36508)
- [The Unanimous Vote Problem (Keles, Hellerstein, Marwaha, Musco, Yang, SOSA 2026, arXiv:2510.16678)](https://arxiv.org/abs/2510.16678)
