# The Curling Number Conjecture for Finite Integer Sequences

## Question

For a finite nonempty sequence $S$ of integers, its *curling number* $k(S)$ is the largest positive integer $k$ such that $S$ can be written as $S = X Y^k$, where $X$ is a (possibly empty) sequence and $Y$ is a nonempty sequence repeated $k$ times consecutively. Starting from any finite nonempty integer sequence $S_0 = S$, define $S_{m+1} := S_m \, k(S_m)$ for $m \ge 0$ by repeatedly appending the curling number of the current sequence. Must there always exist $t \ge 0$ such that $k(S_t) = 1$ (so the sequence eventually appends $1$)?

## Known

- The conjecture was posed by van de Bult, Gijswijt, Linderman, Sloane, and Wilks (*J. Integer Sequences* 10, 2007, Art. 07.1.2) in their study of Gijswijt's sequence (OEIS `A090822`) and formulated as Conjecture 1 by Chaffin and Sloane (`arXiv:0912.2382v5`, Section 1).
- Chaffin and Sloane (`arXiv:0912.2382v5`) and Chaffin, Linderman, and Sloane (`arXiv:1212.6102v3`, *J. Integer Sequences* 16, 2013, Art. 13.4.3) exhaustively computed the maximal tail length $\Omega(n)$ before reaching $1$ over starting sequences of $n$ `2`'s and `3`'s for all $n \le 48$ ($\Omega(48) = 131$, OEIS `A160766`) and found starting sequences with tail lengths up to $173$ for $n = 77$ and $369$ for $n = 227$, yet the conjecture remains open even when $S_0$ consists only of `2`'s and `3`'s.
- Levi van de Pol (`arXiv:2209.04657`, *J. Integer Sequences* 28, 2025, Art. 25.4.6) notes that the Curling Number Conjecture remains open and proves conditional and unconditional upper bounds on the growth rate of Gijswijt's sequence.
- Caveney, Dong, and Shallit (`arXiv:2608.15670v1`, August 2026) study simultaneous repetition avoidance between a word and its prefix curling-number transform, leaving the Curling Number Conjecture itself open.

In the primary source ([arXiv:0912.2382](https://arxiv.org/abs/0912.2382)), the authors state verbatim: "The conjecture remains open, but we will report on some numerical results and conjectures in the case when S consists of only 2's and 3's."

## Sources

- Benjamin Chaffin and N. J. A. Sloane (2009/2010), *The Curling Number Conjecture* ([arXiv:0912.2382v5](https://arxiv.org/abs/0912.2382)), Abstract and Section 1, Conjecture 1.
- Benjamin Chaffin, John P. Linderman, and N. J. A. Sloane (2013), *On Curling Numbers of Integer Sequences*, *Journal of Integer Sequences* 16, Art. 13.4.3 ([arXiv:1212.6102v3](https://arxiv.org/abs/1212.6102)), Section 1 and Section 7.
- Levi van de Pol (2025), *Upper Bounds on the Growth Rate of Gijswijt's Sequence*, *Journal of Integer Sequences* 28, Art. 25.4.6 ([arXiv:2209.04657](https://arxiv.org/abs/2209.04657)).
