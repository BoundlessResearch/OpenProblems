# Closing the O(log d) vs. Omega(log d / log log d) Approximation Gap for d-Dimensional Vector Bin Covering

## Question

In the $d$-dimensional Vector Bin Covering problem, we are given $n$ vectors $x_1, \dots, x_n \in [0, 1]^d$ (with dimension $d$ part of the input) and wish to partition them into the maximum number of bins such that in every bin the coordinatewise vector sum is at least $1$ in all $d$ coordinates. Can we close the gap between the known polynomial-time $O(\log d)$-approximation algorithm and the $\Omega(\log d / \log \log d)$ $\mathsf{NP}$-hardness of approximation?

## Known

From the source abstract (arXiv:2101.02854):

> "Multidimensional packing problems generalize the classical packing problems such as Bin Packing, Multiprocessor Scheduling by allowing the jobs to be $d$-dimensional vectors."


- Vector Bin Covering (dual vector packing) was introduced by Alon et al. (cited as `[AlonACESVW98]` in `arXiv:2101.02854v2`), who gave an $O(\log d)$-factor polynomial-time approximation algorithm (as well as a $d$-factor algorithm for small $d$).
- In *Almost Optimal Inapproximability of Multidimensional Packing Problems* (`arXiv:2101.02854v2`, January 2021, Section 5), Sai Sandeep proved that for sufficiently large constant $d$ (and uniformly when $d$ is part of the input), Vector Bin Covering has no polynomial-time $c \frac{\log d}{\log \log d}$-approximation algorithm unless $\mathsf{P} = \mathsf{NP}$ (or $\mathsf{NP} \subseteq \mathsf{BPP}$ depending on derandomization).
- For fixed $d = 2$, Ray (cited as `[ray2021aptas]` in `arXiv:2101.02854v2`, Section 1) established $\frac{998}{997}$ APX-hardness. Subsequent multidimensional packing work such as Khan, Sharma, and Sreenivas (`arXiv:2106.13951v1`) focused on Vector Bin Packing and geometric/2D packing, leaving the factor-$\Theta(\log \log d)$ gap between the $O(\log d)$ algorithm and $\Omega(\log d / \log \log d)$ hardness for Vector Bin Covering open (`arXiv:2101.02854v2`, Section 6, Problem 3).

## Sources

- Sai Sandeep (2021), *Almost Optimal Inapproximability of Multidimensional Packing Problems* ([arXiv:2101.02854v2](https://arxiv.org/abs/2101.02854)), Section 1, Section 5, and Section 6 (Problem 3).
