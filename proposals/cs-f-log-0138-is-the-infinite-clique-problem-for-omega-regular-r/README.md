# Is the infinite clique problem for $\omega$-regular relations decidable?

## Question

A synchronous (length-preserving) $\omega$-regular binary relation $R\subseteq(\Sigma^\omega)^2$ is recognized by a nondeterministic Büchi automaton reading pairs of letters $(u_i,v_i)\in\Sigma\times\Sigma$ in lock-step. The infinite clique problem asks, given such an automaton, whether there is an infinite (countably infinite) set $S\subseteq\Sigma^\omega$ with $(u,v)\in R$ for all distinct $u,v\in S$ (the Ramsey quantifier $\exists^{\mathrm{ram}}x,y.\,R(x,y)$ over the $\omega$-automatic structure). Note that in the literature both directed ($i < j$) and symmetric/undirected ($i \neq j$) formulations appear; `Statement.lean` formalizes the symmetric infinite clique condition $(f\,i, f\,j) \in R$ for all $i \neq j$, while Kuske (STACS 2010) also discusses uncountable cliques alongside the countable clique framing of Bergsträßer (2025). Is this problem decidable?

## Known

Bergsträßer ("Ramsey Quantifiers in First-Order Logic: Complexity and Applications to Verification", PhD thesis, RPTU Kaiserslautern-Landau, 2025, p. 10 / PDF p. 22, doi:10.26204/KLUEDO/9049) states: “Decidability of the infinite clique problem for $\omega$-regular relations is a longstanding open problem [Kus10]” (citing Dietrich Kuske, *Is Ramsey's Theorem $\omega$-Automatic?*, STACS 2010).

Over finite words, decidability of the infinite clique problem for automatic relations was shown by Rubin (2008) and Kuske–Lohrey (2010), with $\mathsf{NL}$-completeness established by Barceló et al. (2019) and simplified in Bergsträßer, Ganardi, Lin, and Zetzsche (LICS 2022, arXiv:2205.09015). Over finite trees, decidability was shown by Kartzow (2011), an $\mathsf{EXP}$ upper bound by To (2010), and $\mathsf{EXP}$-completeness by Bergsträßer–Ganardi–Lin–Zetzsche (LICS 2022, Theorem 2.3). For $\omega$-regular co-equivalence relations (given an NBA for $\bar{E}$), the problem is $\mathsf{NL}$-complete by Bergsträßer and Ganardi (LICS 2023, arXiv:2304.11034, Theorem 5). For arbitrary synchronous $\omega$-regular relations, decidability remains open as of December 2026. CS-F-LOG-0020 (target discounted-sum) and the Büchi cluster are different problems.

## Sources

- [Ramsey Quantifiers in First-Order Logic: Complexity and Applications to Verification (PhD thesis, RPTU, 2025, doi:10.26204/KLUEDO/9049)](https://kluedo.ub.rptu.de/files/9049/PhD-Thesis-Pascal-Bergstraesser.pdf)
- [Bergsträßer, Ganardi, Lin & Zetzsche, LICS 2022](https://arxiv.org/abs/2205.09015)
- [Bergsträßer & Ganardi, LICS 2023](https://arxiv.org/abs/2304.11034)
