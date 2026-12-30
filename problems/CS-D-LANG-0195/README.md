# Decidability of the Existential Visibly Pushdown Language Membership Problem in Free Groups

## Question

Given a finite generating set $\Sigma$ for a free group $F$, partitioned into a visibly pushdown alphabet $\Sigma = \Sigma_c \sqcup \Sigma_r \sqcup \Sigma_{\mathrm{int}}$, is the $\mathbf{VPL}^\exists$ membership problem for $(F, \Sigma)$ decidable?

Specifically, for fixed $(F, \Sigma)$ and visibly pushdown partition of $\Sigma$, the $\mathbf{VPL}^\exists$ membership problem asks for an algorithm that, given a visibly pushdown automaton $\mathcal{A}$ over $\Sigma$ and a word $w \in \Sigma^*$, decides whether $\pi(w) \in \pi(L(\mathcal{A}))$, i.e., whether there exists $u \in L(\mathcal{A})$ representing the same element as $w$ under the canonical monoid epimorphism $\pi : \Sigma^* \to F$.

## Known

- By Benois's theorem, the rational subset membership problem ($\mathbf{REG}^\exists$) is decidable in every finitely generated free group independently of the choice of finite generating set, because rational languages in free groups are closed under free reduction.
- Context-free subset membership ($\mathbf{CF}^\exists$) in free groups is undecidable already when $F = F_2$, via encoding the Post Correspondence Problem.
- For visibly pushdown languages ($\mathbf{VPL}$), Ciobanu and Turaev (DLT 2026 / arXiv:2604.22375v1) show that the word problem of a finitely generated group is in $\mathbf{VPL}$ if and only if the group is finite, and that free reduction does not preserve $\mathbf{VPL}$, so $\mathbf{VPL}^\exists$, $\mathbf{VPL}^\forall$, and $\mathbf{VPL}_{\mathrm{red}}$ do not collapse as in Benois's or Herbst's theorems.
- Because $\mathbf{VPL}$ is not closed under morphisms or inverse morphisms, decidability of $\mathbf{VPL}^\exists$ membership in $(F, \Sigma)$ may depend on the choice of both the generating set $\Sigma$ and its visibly pushdown partition; Ciobanu and Turaev conjecture undecidability for certain non-trivial partitions/generating sets while leaving the general classification open.

In the primary source ([arXiv:2604.22375](https://arxiv.org/abs/2604.22375), Section 5, Question 3), the authors pose the problem of determining whether membership in $\mathbf{VPL}^\exists$ is decidable for free groups.

## Sources

- Laura Ciobanu and Daniel Turaev, *Visibly Pushdown Languages in Groups*, DLT 2026 / arXiv:2604.22375v1 (2026), Section 5 (Conclusions), Question 3, p. 16: https://arxiv.org/abs/2604.22375
