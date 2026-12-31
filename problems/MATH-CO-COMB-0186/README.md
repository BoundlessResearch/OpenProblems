# Local Factor Bound for First Occurrences of Lyndon Roots of Runs

## Question

Fix a finite linearly ordered alphabet $\Sigma$. A *run* (maximal repetition) in a word $x \in \Sigma^*$ of length $|x|$ is a maximal factor $x[r..s]$ ($0 \le r \le s < |x|$) whose minimal period $p$ satisfies $s - r + 1 \ge 2p$ and cannot be extended with the same period to $r - 1$ or $s + 1$. Each run has a unique cyclic rotation of its period-$p$ root that is a *Lyndon word* (strictly lexicographically smaller than all of its nonempty proper suffixes); its **first Lyndon root occurrence** ($\mathrm{LR}$) inside the run is the leftmost length-$p$ factor $[t..t+p-1] \subseteq [r..s]$ that is a Lyndon word.

Conjecture 1 (`pr:rep`) of Crochemore and Mercaş (`arXiv:1412.4646v3`, Abstract and Section 4):
For every word $x$ over a linearly ordered alphabet and every factor interval $[i..j]$ with $0 \le i \le j < |x|$, is the number of runs in $x$ whose first $\mathrm{LR}$ occurrence $[t..t+p-1]$ is wholly included in $[i..j]$ ($i \le t$ and $t + p - 1 \le j$) at most the factor length $j - i + 1$?

## Known

From the source abstract (arXiv:1412.4646):

> "The work takes another look at the number of runs that a string might contain and provides an alternative proof for the bound."


- **Implication for the global Runs Theorem**: Since every run's first $\mathrm{LR}$ occurrence lies inside $[0..|x|-1]$, Conjecture 1 immediately implies the celebrated global Runs Theorem $\rho(x) < |x|$ proved by Bannai et al. (because the full word has length $|x|$ and further edge constraints yield strict inequality).
- **Tight examples and structural belief**: Crochemore and Mercaş note that equality is achieved on factors of length $\ge 4$ (for example, $x = \mathtt{0110011011}$ achieves four first $\mathrm{LR}$ occurrences wholly included inside the length-$4$ factor $x[3..6] = \mathtt{0011}$) and additionally conjecture that any factor associated with an interval of length at least $4$ attaining the maximum number of included $\mathrm{LR}$s has the form $a(ab)^+b$ for two distinct letters $a, b$. Note that requiring *full inclusion* $[t..t+p-1] \subseteq [i..j]$ rather than merely starting inside $[i..j]$ is essential: in $x = \mathtt{001001}$, both runs $(0,1,1)$ and $(0,5,3)$ have first $\mathrm{LR}$ starting at position $0$, giving two starts in the length-$1$ factor $[0..0]$, whereas only one $\mathrm{LR}$ is included in $[0..0]$.
- **Status through December 2026**: Conjecture 1 of Crochemore and Mercaş (Theoretical Computer Science 656(B):234–240, 2016; `arXiv:1412.4646v3`) remains open. Recent combinatorics-on-words work grouping runs by Lyndon roots (such as `arXiv:2508.03930v2` on packed distinct squares) does not resolve the local factor bound, and exhaustive verification confirms zero counterexamples across all binary words of length $n \le 13$ and ternary words of length $n \le 9$.

## Sources

- Maxime Crochemore and Robert Mercaş, *On the density of Lyndon roots in factors*, Theoretical Computer Science 656, Part B (2016), pp. 234–240; [`arXiv:1412.4646v3`](https://arxiv.org/abs/1412.4646) (December 2015; Abstract and Section 4, Conjecture 1).
