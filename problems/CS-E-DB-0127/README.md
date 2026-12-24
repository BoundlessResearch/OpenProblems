# Meyer–Starke conjecture: is a digraph strictly above st-Con exactly when its CSP is solved by almost symmetric linear monadic Datalog with path-shaped rules?

## Question

Let $B$ be a finite digraph. Write $A\le B$ if there is a minion homomorphism $\mathrm{Pol}(A)\to\mathrm{Pol}(B)$, and let st-Con be the structure on $\{s,t\}$ with source $\{s\}$, target $\{t\}$ and edges $(s,s),(s,t),(t,t)$. Is it true that st-Con $<B$ (that is, st-Con $\le B$ but not $B\le$ st-Con) if and only if there are $n,m$ and a linear monadic Datalog program over the edge relation that is $n$-almost symmetric, solves CSP$(B)$, and in which the canonical database of every rule body is a directed path of length at most $m$?

## Known

Conjecture 14.1 of Meyer and Starke (arXiv:2606.24711v3, November 2026; workshop version in *Datalog-2.0 2026*, CEUR-WS Vol-4302, paper 5, pp. 21–50, October 2026), stated there for arbitrary finite structures. Their main theorem: CSP$(B)$ is solved by $n$-almost symmetric linear arc monadic Datalog iff $B$ is pp-constructible from the transitive tournament $T_{n+2}$; the tournaments form the chain st-Con $<\dots<T_3<T_2<T_1$ (note `arXiv:2606.24711v1` §2.8 had a reversed `<` typo, corrected in the October 2026 workshop version). Example 12.3 gives a digraph strictly above st-Con that no $T_n$ pp-constructs, which motivates allowing path-shaped rule bodies. Carvalho, Dalmau and Krokhin characterised the CSPs solved by linear arc monadic Datalog; in the form of Bodirsky and Starke, these are exactly the CSPs of structures pp-constructible from st-Con. Read literally over all signatures the conjecture fails: a one-element structure with one empty unary relation is strictly above st-Con but its CSP needs a rule with a unary atom, which is not a directed path; the record therefore restricts to digraphs. Related entries: directed $s$-$t$ connectivity (CS-F-CPLX-0262) and Dalmau's linear Datalog conjecture (CS-E-DB-0097). arXiv and web searches in December 2026 found no resolution (`arXiv:2609.32463` studies conservative CSPs not pp-constructing st-Con or 3Lin2).

## Sources

- [Almost Symmetric Linear Arc Monadic Datalog and Transitive Tournaments](https://arxiv.org/abs/2606.24711)
