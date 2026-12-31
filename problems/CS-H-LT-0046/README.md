# Polynomial-Time Active Classification of Hypercube Halfspaces with Comparison Queries

## Question

Consider actively learning an unknown linear threshold function (halfspace) $h(x) = \operatorname{sign}(w \cdot x - \theta)$ over the Boolean hypercube $\{0, 1\}^N$ using two types of oracle queries: *label queries* (returning $h(x) \in \{-1, +1\}$ for any $x \in \{0, 1\}^N$) and *comparison queries* (given $x, y \in \{0, 1\}^N$, returning which point lies closer to the separating hyperplane, i.e., comparing $|w \cdot x - \theta|$ and $|w \cdot y - \theta|$). Kane, Lovett, Moran, and Zhang showed that $O(N^2 \log^2 N)$ queries are information-theoretically sufficient to uniquely determine all $2^N$ labels on $\{0, 1\}^N$.

**Open Problem (`arXiv:1704.03564v2`, Section 1.2):** Can all $2^N$ labels of an unknown halfspace over $\{0, 1\}^N$ be learned and predicted computationally efficiently in $\mathrm{poly}(N)$ total time using label and comparison queries (producing in $\mathrm{poly}(N)$ time a classifier that predicts every $x \in \{0, 1\}^N$ in $\mathrm{poly}(N)$ time)?

## Known

From the source abstract (arXiv:1704.03564):

> "We study an extension of active learning in which the learning algorithm may ask the annotator to compare the distances of two examples from the boundary of their label-class."


- By the inference dimension framework of Kane, Lovett, Moran, and Zhang (`arXiv:1704.03564v2`, FOCS 2017), bounded bit-complexity/integer-weight halfspaces—and in particular all halfspaces on $\{0, 1\}^N$—can be learned in $O(N^2 \log^2 N)$ queries; however, their inference step checks each unlabeled point individually and takes $\Omega(2^N)$ runtime.
- Under distributional assumptions (such as Gaussian or isotropic log-concave distributions), Hopkins, Kane, Lovett, and Mahajan (`arXiv:1907.03816` / `arXiv:2001.05497`, COLT 2020) achieved both query- and time-efficient learning with comparison queries.
- In the distribution-free setting over $\mathbb{R}^N$, Hopkins, Kane, Lovett, and Mahajan (`arXiv:2004.11380`, FOCS 2020) gave near-optimal linear decision trees when arbitrary synthetic points in $\mathbb{R}^N$ are allowed, and Black et al. (`arXiv:2509.20848`, COLT 2026) analyzed active halfspace learning without synthetic data in the known-direction regime, leaving $\mathrm{poly}(N)$-time active learning of arbitrary unknown halfspaces on $\{0, 1\}^N$ via comparison and label queries open.

## Sources

- Daniel M. Kane, Shachar Lovett, Shay Moran, and Jiapeng Zhang, "Active classification with comparison queries", [arXiv:1704.03564v2](https://arxiv.org/abs/1704.03564), Jun 2017 (FOCS 2017), Section 1.2 and Section 4.
- Max Hopkins, Daniel M. Kane, Shachar Lovett, and Gaurav Mahajan, "Point Location and Active Learning: Learning Halfspaces Almost Optimally", [arXiv:2004.11380v1](https://arxiv.org/abs/2004.11380), Apr 2020 (FOCS 2020).
