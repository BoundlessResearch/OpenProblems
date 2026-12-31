# Constant-Factor Polynomial-Time Approximation for Geometric Priority Set Cover with Arbitrary-Size Disks or Squares in the Plane

## Question

Does there exist a polynomial-time constant-factor approximation algorithm for the Geometric Priority Set Cover problem in the plane when the covering objects are disks of arbitrary size, or axis-aligned squares of arbitrary size?

In Priority Set Cover, we are given a finite set of points $P \subset \mathbb{R}^2$ with priorities $\pi(p)$ and a finite family $\mathcal{S}$ of geometric regions (disks or squares) with priorities $\pi(S)$, and we seek a minimum-cardinality subfamily $\mathcal{S}' \subseteq \mathcal{S}$ such that every point $p \in P$ is contained in at least one $S \in \mathcal{S}'$ satisfying $\pi(S) \ge \pi(p)$.

## Known

From the source abstract (DOI:10.4230/LIPIcs.ISAAC.2021.12):

> "We study the priority set cover problem for simple geometric set systems in the plane."


- Banik, Raman, and Ray (ISAAC 2021) obtain a PTAS via local search for pseudo-halfspaces in the plane and an LP-relative constant-factor approximation (even in the weighted setting) for unit disks via quasi-uniform sampling, as well as constant-factor approximations for unit squares and orthants.
- They prove that Geometric Priority Set Cover is APX-hard even for unit disks (and at least as hard to approximate as general-graph Vertex Cover for nearly-equal-size disks), ruling out a PTAS unless $\mathrm{P} = \mathrm{NP}$.
- Standard geometric set cover (without priorities) admits a PTAS for arbitrary-size disks and squares, but with priorities no polynomial-time constant-factor approximation algorithm is known for arbitrary-size disks or squares in the plane.

## Sources

- Aritra Banik, Rajiv Raman, and Saurabh Ray, *On Geometric Priority Set Cover Problems*, ISAAC 2021, LIPIcs Vol. 212, Article 12, Section 4 (p. 12:13). https://drops.dagstuhl.de/storage/00lipics/lipics-vol212-isaac2021/LIPIcs.ISAAC.2021.12/LIPIcs.ISAAC.2021.12.pdf
