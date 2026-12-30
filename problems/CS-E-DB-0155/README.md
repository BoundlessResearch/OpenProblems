# Existence of an FPRAS for Uniform Completion Counting over Codd Tables

## Question

For a self-join-free Boolean conjunctive query $q$ containing the pattern $R(x,x)$ or $R(x,y)$—and specifically for the canonical base queries $q_1 = \exists x\, R(x,x)$ and $q_2 = \exists x, y\, R(x,y)$—does the uniform completion counting problem $\#\mathrm{Comp}_u(q)$ restricted to **Codd tables** admit a fully polynomial-time randomized approximation scheme ($\mathrm{FPRAS}$), or does the non-existence of an $\mathrm{FPRAS}$ (unless $\mathrm{NP} = \mathrm{RP}$) continue to hold over Codd tables?

Formally, an input uniform Codd table $D = (T, \mathrm{dom})$ consists of a binary relation $T$ of facts over constants and labeled nulls—such that every null occurs **at most once** in $T$—together with a finite non-empty uniform domain $\mathrm{dom}$ for all nulls. Under closed-world set semantics, $\#\mathrm{Comp}_u(q)(D)$ counts the number of distinct *sets* of ground facts $\nu(T)$ satisfying $q$ obtained from valuations $\nu : \mathrm{nulls}(T) \to \mathrm{dom}$.

## Known

- Arenas, Barceló, and Monet (*Counting Problems over Incomplete Databases*, PODS 2020 / `arXiv:1912.11064v2`; extended version ACM TOCL 2021 / `arXiv:2011.06330v2`) prove a complete $\#\mathrm{P}$ vs. $\mathrm{FP}$ exact-counting dichotomy for uniform completion counting over both naive tables ($\#\mathrm{Comp}_u(q)$) and Codd tables ($\#\mathrm{Comp}_{u,\mathrm{Codd}}(q)$): both are $\#\mathrm{P}$-hard (and $\#\mathrm{P}$-complete on Codd tables) if $q$ has $R(x,x)$ or $R(x,y)$ as a pattern, and in $\mathrm{FP}$ otherwise.
- For **naive** tables, Proposition 6.6 (`prp:ucountcompls-Rxy-no-frpas`) rules out an $\mathrm{FPRAS}$ for $\#\mathrm{Comp}_u(R(x,x))$ and $\#\mathrm{Comp}_u(R(x,y))$ unless $\mathrm{NP} = \mathrm{RP}$ by a reduction from $3$-colorability relying crucially on repeated occurrences of the same null $\bot_u$.
- On **Codd** tables, repeated nulls are forbidden, and the $\#\mathrm{P}$-hardness proof (Proposition 4.10) reduces from counting induced pseudoforests ($\#\mathrm{PF}$, i.e., independent sets of the bicircular matroid of a bipartite graph). Because matroid independent-set counting admits an $\mathrm{FPRAS}$ (Anari–Liu–Oveis Gharan–Vinzant 2019), this reduction yields no approximation lower bound, leaving the existence of an $\mathrm{FPRAS}$ over Codd tables open (Section 6.2 & Section 8).

In the primary source ([arXiv:1912.11064](https://arxiv.org/abs/1912.11064)), the authors state verbatim: "We study the complexity of various fundamental counting problems that arise in the context of incomplete databases, i.e., relational databases that can contain unknown values in the form of labeled nulls."

## Sources

- **Primary source (PODS 2020):** Marcelo Arenas, Pablo Barceló, and Mikaël Monet, *Counting Problems over Incomplete Databases*, arXiv:1912.11064v2, Section 6.2 & Section 8 ([arXiv:1912.11064](https://arxiv.org/abs/1912.11064)).
- **Extended journal version (ACM TOCL 2021):** Marcelo Arenas, Pablo Barceló, and Mikaël Monet, *The Complexity of Counting Problems over Incomplete Databases*, arXiv:2011.06330v2, Section 6.2 & Section 8 ([arXiv:2011.06330](https://arxiv.org/abs/2011.06330)).
