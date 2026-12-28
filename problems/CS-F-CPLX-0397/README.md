# Exact Complexity of Two-Action Iterated Weak Dominance and Matrix Elimination in Anonymous Games

## Question

Let $X \in \mathbb{N}^{m \times n}$ be a natural-number matrix. For an interval $[\mathrm{lo}, \mathrm{hi}] \subseteq \{1, \dots, m\}$, column $k \in \{1, \dots, n\}$ is *increasing* on $[\mathrm{lo}, \mathrm{hi}]$ if $x_{\mathrm{lo}, k} \le x_{\mathrm{lo}+1, k} \le \dots \le x_{\mathrm{hi}, k}$ with strict endpoint inequality $x_{\mathrm{lo}, k} < x_{\mathrm{hi}, k}$, and *decreasing* on $[\mathrm{lo}, \mathrm{hi}]$ if $x_{\mathrm{lo}, k} \ge x_{\mathrm{lo}+1, k} \ge \dots \ge x_{\mathrm{hi}, k}$ with $x_{\mathrm{lo}, k} > x_{\mathrm{hi}, k}$.

An *elimination sequence* of length $L = \min(m - 1, n)$ for $X$ is a pair $(c, r)$ consisting of pairwise distinct columns $c = (c_1, \dots, c_L) \in [n]^L$ and top/bottom flags $r = (r_1, \dots, r_L) \in \{0, 1\}^L$ such that at every step $t \in \{1, \dots, L\}$, on the surviving row interval
$$[\mathrm{lo}_t, \mathrm{hi}_t] = \bigl[\#\{s < t : r_s = 0\} + 1,\; m - \#\{s < t : r_s = 1\}\bigr],$$
column $c_t$ is increasing on $[\mathrm{lo}_t, \mathrm{hi}_t]$ if $r_t = 0$ (eliminating the top row), and decreasing on $[\mathrm{lo}_t, \mathrm{hi}_t]$ if $r_t = 1$ (eliminating the bottom row).

The **Matrix Elimination (`ME`)** decision problem asks whether a given matrix $X \in \mathbb{N}^{m \times n}$ admits an elimination sequence of length $\min(m - 1, n)$. Is `ME` solvable in deterministic polynomial time $\mathsf{P}$ (rather than being $\mathsf{NP}$-complete)?

## Known

Felix Brandt, Felix Fischer, and Markus Holzer (*On Iterated Dominance, Matrix Elimination, and Matched Paths*, STACS 2010 / LIPIcs Vol. 5, pp. 107–118; `arXiv:1001.0529`) proved that iterated weak dominance solvability (`IDS`) and eliminability (`IDE`) are $\mathsf{NP}$-complete for $3$-action self-anonymous games, while showing (Lemma 4.3) that stepwise `IDS` and `IDE` in $2$-action anonymous games reduce via disjunctive truth-table reductions to `ME` (and column eliminability `CE`, Lemma 4.2) on $(n + 1) \times n$ matrices. For general $X \in \mathbb{N}^{m \times n}$, `ME` lies in $\mathsf{NP}$ and reduces to Matched Path (`MP`) on layered grid graphs with directed-convex labelings (Lemma 5.4), yielding $\mathsf{NL}$ algorithms in forward- or backward-closed subcases (Theorem 5.6), whereas the general complexity of `ME` ($\mathsf{P}$ vs. $\mathsf{NP}$-complete) remains open:

> *"The two-action case can be reformulated as a natural elimination problem on a matrix, the complexity of which turns out to be surprisingly difficult to characterize and ultimately remains open."*

## Lean statement

Re-formalized faithfully from Definition 4.1 of `arXiv:1001.0529` in [`TC1104.lean`](../../Boundless/Problems/Curated/TC1104.lean) as [`DriveCurated.Batch211.TC1104.MatrixEliminationInP`](../../Boundless/Problems/Curated/TC1104.lean) (replacing the batch submission's Boolean matrix with arbitrary interior deletions lacking strict inequality, which collapsed to order-independent very-weak dominance in $\mathsf{P}$). Defines `MatrixElimInstance`, contiguous monotone/strict predicates `IsColIncreasing` and `IsColDecreasing`, top/bottom interval tracking `countFalseBefore` and `countTrueBefore`, injective-column sequences `IsElimSequence` of length `min (m - 1) n`, canonical prefix-free binary encoding `encodeMatrix`, and deterministic polynomial-time decidability `P MatrixElimLang` over a standalone Turing-machine model. Sanity theorems `fig1Matrix_elim_witness` and `fig1Matrix_solvable` verify that the $5 \times 4$ matrix in Figure 1 of `arXiv:1001.0529` admits the witness sequence $(b, a, c, d)$, and `encodeBinNat_length_pos` confirms non-empty binary number encoding.

## Sources

- [On Iterated Dominance, Matrix Elimination, and Matched Paths (Brandt, Fischer, and Holzer, 2010)](https://arxiv.org/abs/1001.0529)
