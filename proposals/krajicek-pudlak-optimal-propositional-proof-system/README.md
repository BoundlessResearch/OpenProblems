# Krajíček–Pudlák Conjecture: Existence of an Optimal Propositional Proof System

## Question

Does there exist a propositional proof system $P^*$ (a polynomial-time computable surjection $P^* : \{0,1\}^* \to \mathrm{TAUT}$) that is optimal (respectively, p-optimal), meaning that for every propositional proof system $Q$ there exists a polynomial $p$ such that every tautology $\varphi$ with a $Q$-proof of size $s$ admits a $P^*$-proof of size at most $p(s)$ (respectively, computable in polynomial time from the $Q$-proof)?

## Known

Introduced by Krajíček and Pudlák (1989), the existence of an optimal (or p-optimal) propositional proof system is equivalent to the existence of complete sets for certain promise classes (such as $\mathrm{NP} \cap \mathrm{Sparse}$ or disjoint NP-pairs under appropriate reductions) and has deep ties to $\mathrm{NE} = \mathrm{coNE}$. Neither existence nor non-existence is known unconditionally.

From the source abstract (arXiv:0908.2707):

> "The existence of a (p-)optimal propositional proof system is a major open question in (proof) complexity; many people conjecture that such systems do not exist."

Indexed in `BoundlessResearch/Awesome-Open-Problem-Lists` under **Krajíček Open Problems in Proof Complexity**.

## Sources

- [On optimal heuristic randomized semidecision procedures, with application to proof complexity](https://arxiv.org/abs/0908.2707) (arXiv:0908.2707)
- [Krajíček Open Problems in Proof Complexity](https://www2.karlin.mff.cuni.cz/~krajicek/problemy.html)
