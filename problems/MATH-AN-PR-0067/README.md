# Flammant's finite-graph boundary-avoidance conjecture: is there a universal $\varphi$ with $\varphi(\varepsilon)\to1$ controlling boundary-event survival?

## Question

For a finite loopless multigraph $G$ with i.i.d. Bernoulli($p$) bond percolation, $p\in(0,1)$, an origin $o$ and a boundary set $B$, suppose every boundary vertex $b\in B$ carries an increasing event $E_b$ with $\mathbb P[E_b]\ge1-\varepsilon$. Does there exist a universal function $\varphi:(0,\infty)\to\mathbb R$, independent of $G$, $o$, $B$ and $p$, with $\varphi(\varepsilon)\to1$ as $\varepsilon\to0^+$, such that $\varphi(\varepsilon)\,\mathbb P[o\leftrightarrow B]\le\mathbb P[\exists b\in B:\ (o\leftrightarrow b)\wedge E_b]$?

## Known

Flammant (A finite-graph conjecture related to $\theta(p_c)=0$ for Bernoulli bond percolation on $\mathbb Z^d$, arXiv:2609.03492) states this as Conjecture 2.2 and proves it for finite planar graphs under a geometric assumption on the origin and the boundary, with explicit bound $\varphi(\varepsilon)=1-2\sqrt\varepsilon$: "While the general conjecture remains open, we prove it here for finite planar graphs under a geometric assumption on the origin and the boundary, with the explicit bound $1-2\sqrt{\varepsilon}$." The conjecture is a sufficient finite-graph condition that implies $\theta(p_c)=0$ for critical Bernoulli bond percolation on $\mathbb Z^d$ for every $d\ge2$, and overlaps the finite-graph program of Kozma and Nitzan. Value note: the targeted corollary $\theta(p_c)=0$ has itself been claimed resolved in 2026 (OpenAI mathematics release / Valency hub, DOI 10.83295/4d2x-yzc8; follow-up writeups arXiv:2610.10502 and arXiv:2610.30063; a Lean4 formalization), and that claim is recorded on the site as MATH-AN-PR-0001 (review pending). Because the implication runs one way, a proof of $\theta(p_c)=0$ by other means does not establish this strictly stronger finite-graph statement, which remains open and distinct — but its value is reduced since its main motivation may already be settled.

## Sources

- [A finite-graph conjecture related to $\theta(p_c)=0$ for Bernoulli bond percolation on $\mathbb{Z}^d$](https://arxiv.org/abs/2609.03492)
