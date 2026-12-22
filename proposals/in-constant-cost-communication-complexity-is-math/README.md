# In constant-cost communication complexity, is $\mathsf{BPP}_0=\mathsf{P}_0^{\mathsf{RP}}$?

## Question

For a family $F=(F_n)$ of Boolean functions $F_n:\{0,1\}^n\times\{0,1\}^n\to\{0,1\}$, $F\in\mathsf{BPP}_0$ if the public-coin randomised communication cost with error at most $1/3$ is $O(1)$ uniformly in $n$. $F\in \mathsf{P}_0^{\mathsf{RP}}$ if $F_n$ is computed by deterministic protocols of cost $O(1)$ uniformly in $n$ that, besides sending bits, may at a node $v$ query $P_v(a_v(x),b_v(y))$ for a Boolean matrix $P_v$ and maps $a_v,b_v$, paying the one-sided-error randomised cost $\mathsf{R}^1(P_v)$. Is $\mathsf{BPP}_0= \mathsf{P}_0^{\mathsf{RP}}$?

## Known

Hatami and Hatami ("Structure in Communication Complexity and Constant-Cost Complexity Classes", `arXiv:2401.14623v2`, July 2026) define $\mathsf{P}^{\mathsf{RP}}$ like $\mathsf{P}^{\mathsf{NP}}$, *"except that the protocol is now charged $\mathsf{R}^1(P_v)$ for its oracle queries $P_v$ at a node $v$"*, note that $\mathsf{P}_0^{\mathsf{RP}} \subseteq \mathsf{BPP}_0$ is immediate, and ask in Section 5.2, Question 10: *"Is it true that $\mathsf{BPP}_0 = \mathsf{P}_0^{\mathsf{RP}}$?"* They observe that every problem in $\mathsf{P}_0^{\mathsf{RP}}$ has $\mathrm{wrect}(F) = \Omega(1)$ (Theorem 5.2), so a negative answer to their Question 8 (site entry `CS-F-CPLX-0316`) would give $\mathsf{BPP}_0 \not\subseteq \mathsf{P}_0^{\mathsf{RP}}$.

Two 2026 developments by Haoyu Wang and Pei Wu directly bear on this question:
- **Non-constant analogue (Question 9) resolved**: Wang and Wu ("Efficient Randomized Communication Without Large Monochromatic Rectangles", `arXiv:2609.20763`, 17 September 2026; ECCC TR26-190) construct a total function with $R(F_n) = O(\log n \log\log n)$, $\mathrm{rect}(F_n) \le 2^{-n^{\Omega(1)}}$, $\mathsf{P}^{\mathsf{NP}\;\mathrm{cc}}(F_n) \ge n^{\Omega(1)}$, and $\mathsf{P}^{\mathsf{RP}\;\mathrm{cc}}(F_n) \ge n^{\Omega(1)}$ (Corollary 1.3), separating $\mathsf{BPP}$ from $\mathsf{P}^{\mathsf{NP}}$ and $\mathsf{P}^{\mathsf{RP}}$.
- **Unreviewed December 2026 claimed refutation of the constant-cost question**: Wang and Wu ("Constant Margin, Small Monochromatic Rectangles, and Polynomial Sign-Rank", `hexagonmath.org/2612.02190v1`, 15 December 2026) construct a symmetric $2^n \times 2^n$ sign matrix of constant margin complexity with $\mathrm{rect}(F_n) = 2^{-\Theta(n^{1/10})}$ and sign-rank $\Omega(n^{3/5})$, claiming to separate $\mathsf{BPP}_0$ from $\mathrm{Rect}$ and hence from $\mathsf{P}^{\mathsf{NP}}$, $\mathsf{P}^{\mathsf{RP}}$, and $\mathsf{UPP}_0$. However, that manuscript is a preliminary, unreviewed, AI-assisted Hexagon preprint (*"preliminary version, prepared by AI tools and extensive manual edits"*, *"Human understanding: some parts"*, and Hexagon does not judge correctness), so it is not yet a confirmed refutation in the peer-reviewed literature; `status: open` is therefore retained pending independent verification.

Recent constant-cost results (e.g. `arXiv:2507.11162` on $\mathsf{BPP}_0$ versus $\mathsf{P}^{\mathsf{EQ}}$, `arXiv:2407.20204`) do not settle $\mathsf{P}_0^{\mathsf{RP}}$. Related questions from the same survey on the site: `CS-F-CPLX-0316` (Question 8), `CS-F-CPLX-0242` (Question 12, $\mathsf{BPP}_0 \subseteq \mathsf{UPP}_0$), and `CS-F-CPLX-0215`.

## Sources

- [Hatami & Hatami, Structure in Communication Complexity and Constant-Cost Complexity Classes (arXiv:2401.14623v2)](https://arxiv.org/abs/2401.14623)
- [Wang & Wu, Efficient Randomized Communication Without Large Monochromatic Rectangles (arXiv:2609.20763)](https://arxiv.org/abs/2609.20763)
- [Wang & Wu, Constant Margin, Small Monochromatic Rectangles, and Polynomial Sign-Rank (Hexagon preprint 2612.02190v1, unreviewed)](https://hexagonmath.org/2612.02190v1)
