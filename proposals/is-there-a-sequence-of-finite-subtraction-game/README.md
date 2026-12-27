# Is there a sequence of finite subtraction games whose eventual period grows exponentially in the largest move?

## Question

For a finite nonempty subtraction set $S\subseteq\{1,2,\dots\}$, the one-heap normal-play subtraction game has outcome sequence $o_S:\mathbb N\to\{\mathrm P,\mathrm N\}$, where $o_S(k)=\mathrm N$ (next player wins) iff there is $s\in S$ with $s\le k$ and $o_S(k-s)=\mathrm P$. Every such sequence is eventually periodic; let $p(S)$ be its minimal eventual period. Is there a sequence of finite subtraction sets $S_1,S_2,\dots$ with $\max(S_i)\to\infty$ whose minimal eventual periods grow exponentially in the largest move, i.e. $p(S_i)\ge c^{\max(S_i)}$ for some constant $c>1$ and all large $i$?

## Known

Larsson and Saha ("A brief conversation about subtraction games", arXiv:2405.20054v2) state this as Conjecture 1, attributing the observation to A. Flammenkamp (1997): "There exists a sequence of subtraction games on finite rulesets with an exponential eventual period length of the outcomes, with respect to the largest member of the subtraction set." They introduce it with "Let us state here the observation of Flammenkamp as a conjecture" and note it is open, running counter to Guy's classical expectation of short periods. Every finite subtraction game is eventually periodic, and the known general upper bound on the period is exponential in $\max(S)$; the conjecture asserts this bound is essentially attained infinitely often. The only surrounding 2025-26 progress is partial: Bhagat, Larsson, Manabe and Yamashita (arXiv:2601.18715) analyse only a special "sink" family and do not exhibit the exponential growth in general. Related but distinct site entries: CS-D-LANG-0126 cites this same survey as background for a different question (whether the winning positions of a finite word-subtraction game are recognised by a polynomial-size DFA), and the octal-game ultimate-periodicity entries CS-H-KR-0016 through CS-H-KR-0021 concern Guy's periodicity conjecture, not exponential period growth. arXiv and web searches in December 2026 found no resolution.

## Sources

- [A brief conversation about subtraction games](https://arxiv.org/abs/2405.20054)
