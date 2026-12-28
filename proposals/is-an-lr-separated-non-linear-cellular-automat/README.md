# Is an LR-separated non-linear cellular automaton over $\mathbb{Z}_p$ surjective iff $\gcd(q_\ell,p-1)=1$ or $\gcd(q_r,p-1)=1$?

## Question

Let $p\ge3$ be prime and consider cellular automata over the alphabet $\mathbb{Z}_p=\mathrm{ZMod}\,p$ whose global map $F\colon\mathbb{Z}_p^{\mathbb{Z}}\to\mathbb{Z}_p^{\mathbb{Z}}$ comes from an LR-separated local rule $f(x_0,\dots,x_{k+1})=a_\ell\,x_0^{q_\ell}+\pi(x_1,\dots,x_k)+a_r\,x_{k+1}^{q_r}$, with units $a_\ell,a_r\in(\mathbb{Z}_p)^\times$, inner rule $\pi$ and exponents $q_\ell,q_r\ge1$. Is it true that $F$ is surjective if and only if $\gcd(q_\ell,p-1)=1$ or $\gcd(q_r,p-1)=1$?

## Known

Ben Ramdhane, Dennunzio, Margara and Menara (arXiv:2504.15949v3, 28 November 2026, "Structural Properties of Non-Linear Cellular Automata: Permutivity, Surjectivity and Reversibility") state this as Conjecture 1: "Then $F$ is surjective if and only if either $\gcd(q_\ell,p-1)=1$ or $\gcd(q_r,p-1)=1$." Writing the separation as $r-\ell=k+1$, they prove it for small separation (Propositions 2 and 3) and note it "remains open only when $r-\ell\ge3$, neither extremal monomial is a permutation, and $\pi$ is balanced but is not a sum of maps of one variable"; Section 7 lists this as one of two problems still open. The criterion over $\mathbb{Z}_p$ requires $p$ prime: over the composite ring $\mathbb{Z}_4$ the paper gives a counterexample. The nearest site entry, MATH-AL-ALGB-0040 (Gottschalk's surjunctivity conjecture), concerns injective-implies-surjective for cellular automata over groups and is a different question.

## Sources

- [Structural Properties of Non-Linear Cellular Automata: Permutivity, Surjectivity and Reversibility](https://arxiv.org/abs/2504.15949v3)
