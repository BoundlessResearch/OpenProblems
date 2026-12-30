# The FUS/FES conjecture: is every BDD, Core-Terminating theory uniformly BDD?

## Question

Let $\mathcal T$ be a finite set of single-head existential rules over a finite schema, and let $\mathit{Ch}_n(\mathcal T,\mathbb D)$ be the stages of the semi-oblivious Skolem chase. Write $\mathit{Enough}(n,\phi(\bar y),\mathbb D,\mathcal T)$ when $\mathit{Ch}(\mathcal T,\mathbb D)\models\phi(\bar a)\iff\mathit{Ch}_n(\mathcal T,\mathbb D)\models\phi(\bar a)$ for all tuples $\bar a$ from $\mathrm{dom}(\mathbb D)$. $\mathcal T$ is BDD if $\forall\phi\,\exists n\,\forall\mathbb D\;\mathit{Enough}(n,\phi,\mathbb D,\mathcal T)$. It is Core-Terminating if $\forall\mathbb D\,\exists n\,\forall\phi\;\mathit{Enough}(n,\phi,\mathbb D,\mathcal T)$. It is UBDD if $\exists c\,\forall\mathbb D\,\forall\phi\;\mathit{Enough}(c,\phi,\mathbb D,\mathcal T)$. Here $\phi$ ranges over conjunctive queries with answer variables. Is every BDD, Core-Terminating theory UBDD?

## Known

Ostropolski-Nalewaja, Marcinkowski, Carral and Rudolph (A Journey to the Frontiers of Query Rewritability, PODS 2022, arXiv:2012.11269v3, §6) state: "Conjecture 2 (The FUS/FES Conjecture). Each BDD theory which is Core-Terminating is also UBDD." An earlier proof was incorrect. Another paper proves the statement when Core-Termination is replaced by All-Instances Termination. The PODS paper proves the conjecture for local theories, and hence over binary signatures. The conjecture fails for infinite theories over infinite schemas (their Example 24). By their Observation 23, UBDD means that $\mathit{Core}(\mathcal T,\mathbb D)\subseteq\mathit{Ch}_c(\mathbb D)$ for one $c$ and all $\mathbb D$. The 2026 work of Larroque, Ostropolski-Nalewaja and Thomazo (arXiv:2603.09558) is about the different BDD/FC conjecture. Searches of arXiv (FUS/FES; BDD with existential rules; core termination with rules; titles with finite unification sets or bounded derivation depth) and a web search in December 2026 found no proof or counterexample. Related site entries: CS-E-DB-0018 (the BDD/FC conjecture).

## Sources

- [A Journey to the Frontiers of Query Rewritability](https://arxiv.org/abs/2012.11269)
