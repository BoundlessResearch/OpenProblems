# Fixed-parameter tractability of $P3 \mid \mathrm{prec}, p_j = 1 \mid C_{\max}$ parameterized by partial-order width

## Question

Is the unit-time precedence-constrained three-machine makespan scheduling problem $P3 \mid \mathrm{prec}, p_j = 1 \mid C_{\max}$ fixed-parameter tractable ($\mathsf{FPT}$, solvable in $f(w) \cdot \mathrm{poly}(N)$ time for a computable function $f$) when parameterized by the width $w$ (maximum antichain size) of the partial order induced by the precedence constraints?

## Known

From the source abstract (arXiv:1709.01670):

> "Machine scheduling problems are a long-time key domain of algorithms and complexity research."


- Determining the classical complexity ($\mathsf{P}$ vs. $\mathsf{NP}$-hard) of $P3 \mid \mathrm{prec}, p_j = 1 \mid C_{\max}$ is a classic open problem from Garey and Johnson (1979); a negative answer to the $\mathsf{FPT}$-by-$w$ question would rule out polynomial-time solvability under standard assumptions.
- By contrast, the slightly more general problems $P \mid \mathrm{prec}, p_j = 1 \mid C_{\max}$ (unbounded machines), $P2 \mid \mathrm{prec}, p_j \in \{1, 2\} \mid C_{\max}$, and $P3 \mid \mathrm{prec}, \mathrm{size}_j \in \{1, 2\} \mid C_{\max}$ are $\mathsf{W}[2]$-hard parameterized by width $w$ (Bodlaender and Fellows 1995; van Bevern et al. 2016).
- An $\mathsf{XP}$ dynamic programming algorithm runs in $n^{O(w)}$ time; recent $\mathsf{XNLP}$-completeness results (e.g., Bodlaender et al. 2024) parameterize by $m + w$ with unbounded number of machines $m$, leaving fixed $m = 3$ parameterized by $w$ open.

## Sources

- Matthias Mnich and René van Bevern, "Twelve lists of open problems in the parameterized complexity of scheduling", Computers & Operations Research 100 (2018), [arXiv:1709.01670](https://arxiv.org/abs/1709.01670), Jul 2018, Open Problem 10.
