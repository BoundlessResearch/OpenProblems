# RTA Problem 13: is a left-linear rewriting system confluent when, for every critical pair $t\approx s$, either $s\to^{=}t$ or $t\to^{=}s$?

## Question

Let $R$ be a finite first-order term rewriting system that is left-linear (no variable occurs twice in a left-hand side), with non-variable left-hand sides and every right-hand variable occurring on the left. For a critical pair $t\approx s$ with $t=u[r\sigma]\leftarrow u[l\sigma]=g\tau\to d\tau=s$ (rules $l\to r$ and $g\to d$, the overlap of $l$ into $g$ at a non-variable position, with a most general unifier; the trivial root overlap of a rule with itself excluded), write $\to^{=}$ for the reflexive closure of one-step rewriting. Suppose that for every critical pair $t\approx s$ either $s\to^{=}t$ or $t\to^{=}s$. Must $R$ be confluent? No termination assumption is made.

## Known

The RTA List of Open Problems, problem #13 (originator Jean-Jacques Lévy, April 1991), recalls Huet's lemma (1980) that left-linear systems are confluent if every critical pair satisfies $t\to_{\|}s$ (Toyama 1988 relaxes this for root overlaps), and asks: "What if for every critical pair t ≈ s, either s →= t or t →= s? In the last case, especially, a confluence proof would be interesting; one would then have confluence after critical-pair completion without regard for termination." Counterexamples would have to be non-right-linear, non-terminating and non-orthogonal. Partial progress: Oyamaguchi and Ohta (A new parallel closed condition for Church-Rosser of left-linear term rewriting systems, RTA 1997), Okui (Simultaneous critical pairs and Church-Rosser property, RTA 1998), and Hirokawa, Nagele, van Oostrom and Oyamaguchi (Confluence by Critical Pair Analysis Revisited, arXiv:1905.11733, hot-decreasingness and critical-pair-closing systems); none of these settles the mixed case. Dershowitz's "Open. Closed. Open." (RTA 2005) tells the history. The RTALooP page carries no solved marker. Related RTA entries on the site: problems #8 (CS-D-LANG-0114), #21 (CS-D-LANG-0093), #79 (CS-F-LOG-0025) and de Vrijer's system (CS-F-LOG-0074); confluence of innermost terminating systems is CS-D-LANG-0117. arXiv searches (titles with "confluence" and abstracts with "critical pair"; left-linear with closed and confluence) and a web search in December 2026 found no resolution.

## Sources

- [RTA LooP Problem #13](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/13.html)
- [Confluence by Critical Pair Analysis Revisited (Extended Version)](https://arxiv.org/abs/1905.11733)
