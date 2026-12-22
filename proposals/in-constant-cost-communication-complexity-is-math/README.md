# In constant-cost communication complexity, is $\mathsf{BPP}_0=\mathsf{P}_0^{\mathsf{RP}}$?

## Question

For a family $F=(F_n)$ of Boolean functions $F_n:\{0,1\}^n\times\{0,1\}^n\to\{0,1\}$, $F\in\mathsf{BPP}_0$ if the public-coin randomised communication cost with error at most $1/3$ is $O(1)$ uniformly in $n$. $F\in \mathsf{P}_0^{\mathsf{RP}}$ if $F_n$ is computed by deterministic protocols of cost $O(1)$ uniformly in $n$ that, besides sending bits, may at a node $v$ query $P_v(a_v(x),b_v(y))$ for a Boolean matrix $P_v$ and maps $a_v,b_v$, paying the one-sided-error randomised cost $\mathsf{R}^1(P_v)$. Is $\mathsf{BPP}_0= \mathsf{P}_0^{\mathsf{RP}}$?

## Known

Hatami and Hatami (Structure in Communication Complexity and Constant-Cost Complexity Classes, arXiv:2401.14623v2, July 2026) define $\mathsf{P}^{\mathsf{RP}}$ like $\mathsf{P}^{\mathsf{NP}}$, "except that the protocol is now charged $\mathsf{R}^1(P_v)$ for its oracle queries $P_v$ at a node $v$", note that $\mathsf{P}_0^{\mathsf{RP}} \subseteq\mathsf{BPP}_0$ is immediate, and ask in Section 5.2, Question 10: "Is it true that $\mathsf{BPP}_0= \mathsf{P}_0^{\mathsf{RP}}$?" They observe that every problem in $\mathsf{P}_0^{\mathsf{RP}}$ has $\mathrm{wrect}(F)=\Omega(1)$ (their Theorem 5.2), so a negative answer to their Question 8 (site entry CS-F-CPLX-0316) would give $\mathsf{BPP}_0\not\subseteq\mathsf{P}_0^{\mathsf{RP}}$. The non-constant analogue is their Question 9 ($\mathsf{BPP}=\mathsf{P}^{\mathsf{RP}}$?). Recent constant-cost results (e.g. arXiv:2507.11162 on $\mathsf{BPP}_0$ versus $\mathsf{P}^{\mathsf{EQ}}$, arXiv:2407.20204) do not address $\mathsf{P}_0^{\mathsf{RP}}$; searches (December 2026) found no answer. Related questions from the same survey on the site: CS-F-CPLX-0316 (Question 8), CS-F-CPLX-0242 (Question 12, $\mathsf{BPP}_0\subseteq\mathsf{UPP}_0$), CS-F-CPLX-0215.

## Sources

- [Structure in Communication Complexity and Constant-Cost Complexity Classes](https://arxiv.org/abs/2401.14623)
