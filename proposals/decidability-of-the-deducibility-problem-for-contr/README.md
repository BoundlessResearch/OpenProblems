# Decidability of the Deducibility Problem for Contraction-Free Substructural Logic $\mathrm{BCI}$

## Question

Is the deducibility problem for contraction-free substructural logic $\mathrm{BCI}$ (the implicational fragment $\{\multimap\}$ of intuitionistic linear logic $\mathrm{ILL}$ without weakening or contraction) decidable?

Formally, given a finite set $\Phi$ of implicational formulas (non-logical axioms, added as initial sequents $\vdash B$ for each $B \in \Phi$ in $\mathrm{BCI}[\Phi]$) and a target implicational formula $F$, is there an algorithm that decides whether $\vdash F$ is provable in $\mathrm{BCI}[\Phi]$?

## Known

- Provability in $\mathrm{BCI}$ (when $\Phi = \emptyset$) is $\mathrm{NP}$-complete.
- Tanaka (CSL 2023) established that the deducibility problem for $\mathrm{BCK}$ (the extension of $\mathrm{BCI}$ with weakening) and $\mathrm{FL}_{\mathrm{ew}}$ is $\mathrm{Tower}$-complete, whereas deducibility in $\mathrm{BCIW}$ (weakening restricted to the empty context) is decidable and $\text{2-}\mathrm{ExpTime}$-hard.
- By Corollary 31 of Tanaka (CSL 2023), building on the Ackermann-hardness of reachability for Vector Addition Systems with States (VASS) proved independently by Czerwiński–Orlikowski and Leroux and the reduction of de Groote–Guillaume–Salvati, deducibility in $\mathrm{BCI}$ is $\mathrm{Ackermann}$-hard under primitive recursive reductions (via a reduction from provability of $!$-prenex $\{\multimap\}$-sequents in $\mathrm{ILL}$).
- Whether deducibility in $\mathrm{BCI}$ is decidable remains a long-standing open problem (Tanaka, CSL 2023, Table 1 and Section 7, p. 34:16).

In the primary source ([arXiv:2201.02496](https://arxiv.org/abs/2201.02496)), the authors state verbatim: "More precisely, we show that this problem is complete for Tower, which is a non-elementary complexity class forming a part of the fast-growing complexity hierarchy introduced by Schmitz (2016)."

## Sources

- Hiromi Tanaka, "Tower-Complete Problems in Contraction-Free Substructural Logics", *31st EACSL Annual Conference on Computer Science Logic (CSL 2023)*, LIPIcs Vol. 252, Article 34, pp. 34:1–34:19 (`10.4230/LIPIcs.CSL.2023.34`), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol252-csl2023/LIPIcs.CSL.2023.34/LIPIcs.CSL.2023.34.pdf) and [`arXiv:2201.02496v3`](https://arxiv.org/abs/2201.02496).
