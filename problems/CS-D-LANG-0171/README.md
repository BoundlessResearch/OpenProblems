# Are the reachability sets of thin 1-GVAS semilinear with a computable representation?

## Question

A 1-GVAS has rules of three shapes over nonterminals: a terminal update $X\to z$ with $z\in\mathbb Z$, a unary rule $X\to z_1\,Y\,z_2$, and a binary (branching) rule $X\to Y\,Z$. A derivation from $X$ starting at counter value $a\in\mathbb N$ reaches $b\in\mathbb N$, written $a\to_X b$, if there is a derivation tree whose counter stays non-negative throughout and ends at $b$. For a fixed nonterminal $X$ and source value $a$, the reachability set is $R_X(a)=\{\,b\in\mathbb N \mid a\to_X b\,\}\subseteq\mathbb N$. A 1-GVAS is thin if no branching rule $X\to Y\,Z$ has both $Y$ and $Z$ in the strongly connected component of $X$ in the dependency graph. Is it true that for every thin 1-GVAS, every nonterminal $X$ and every source $a$, the reachability set $R_X(a)$ is semilinear (a finite union of linear subsets of $\mathbb N$), and moreover a semilinear representation can be computed uniformly from the system, $X$ and $a$?

## Known

The conjecture is Conjecture 29 of Clotilde Bizière and Wojciech Czerwiński (Reachability in One-Dimensional Pushdown Vector Addition Systems is Decidable, arXiv:2411.02386v1, 4 November 2024): "The reachability sets for thin 1-GVAS are semilinear and the semilinear representation is computable" (introduced with "We formulate the following conjecture about reachability sets in thin 1-GVAS"), followed by "Therefore, an interesting research direction is to prove or disprove Conjecture 29." The authors show the conjecture is a strengthening that would (via their Theorem 28) yield semilinear reachability relations for top-branching 1-GVAS. Crucially, the sets version is the correct object: the binary reachability RELATION $\{(a,b)\mid a\to_X b\}$ is NOT semilinear in general — the paper states "It was shown in [LPS14] that already thin 1-GVAS do not have a semilinear reachability relation" (Leroux, Praveen, Sutre). Thin 1-GVAS were introduced by Atig and Ganty (2011). This is distinct from the complexity of the 1-GVAS reachability decision problem, which Bizière and Czerwiński leave with an elementary-vs-nonelementary gap (recorded separately on the site). arXiv searches ("thin 1-GVAS semilinear reachability", title searches on grammar / pushdown VAS) and a web search (December 2026) found no resolution; later work on 1-GVAS (e.g. arXiv:2602.05315) only tightens the complexity of the decision problem.

## Sources

- [Reachability in One-Dimensional Pushdown Vector Addition Systems is Decidable](https://arxiv.org/abs/2411.02386v1)
