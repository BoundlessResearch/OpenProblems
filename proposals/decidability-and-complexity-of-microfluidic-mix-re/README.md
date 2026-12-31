# Decidability and Complexity of Microfluidic Mix-Reachability

## Question

In a droplet-based microfluidic chip, a **mixing graph** is a directed acyclic graph whose sources (in-degree $0$, out-degree $1$) receive input droplets with binary (dyadic) reactant concentrations $c / 2^d \in [0, 1]$, internal micro-mixer nodes (in-degree $2$, out-degree $2$) combine two incoming droplets of concentrations $a, b$ into two output droplets each of concentration $\frac{1}{2}(a + b)$, and sinks (in-degree $1$, out-degree $0$) collect the target droplets.

Given an input multiset $I$ and a target multiset $T$ of $n$ droplets with binary reactant concentrations, the **Mix-Reachability** problem asks whether there exists a mixing graph that converts $I$ into $T$. The **Mix-Producibility** special case restricts $I$ to pure buffer and reactant droplets ($0$ and $1$). What is the computational complexity of Mix-Reachability (and even Mix-Producibility), and in particular, are Mix-Reachability and Mix-Producibility decidable?

## Known

From the source abstract (arXiv:1806.08875):

> "Some microfluidic lab-on-chip devices contain modules whose function is to mix two fluids, called reactant and buffer, in desired proportions."


- Coviello Gonzalez and Chrobak (`arXiv:1806.08875v4`, CIAC 2019 / *Theoretical Computer Science* 2020) establish a complete characterization and polynomial-time algorithm for **perfect mixability** (where $T$ consists of $n$ identical copies of the average concentration $\mu$), constructing polynomial-size mixing graphs whenever a set is perfectly mixable.
- They prove that the fixed-depth restriction (**Depth-1 Mix-Reachability**, and constant depth $d \ge 1$) is $\mathbf{NP}$-hard via a reduction from Numerical 3D-Matching.
- Earlier work by Dinh et al. (2014) claimed a bounded-depth ILP reduction assuming precision $d$ requires mixing depth at most $d$, which Coviello Gonzalez and Chrobak refute by constructing target sets of precision $d$ requiring mixing depth strictly larger than $d$; as a result, even decidability of Mix-Producibility and Mix-Reachability remains open.

## Sources

- Miguel Coviello Gonzalez and Marek Chrobak (2019/2020), *Towards a Theory of Mixing Graphs: A Characterization of Perfect Mixability*, CIAC 2019 / *Theoretical Computer Science* 845:98–121 ([arXiv:1806.08875v4](https://arxiv.org/abs/1806.08875)), Abstract, Section 1, Section 2, and Section 8.
- Miguel Coviello Gonzalez and Marek Chrobak (2020), *A Waste-Efficient Algorithm for Single-Droplet Sample Preparation on Microfluidic Chips*, *ACM Journal of Experimental Algorithmics* 25:1–22 ([arXiv:1908.09618v3](https://arxiv.org/abs/1908.09618)).
- Basile Couëtoux, Bastien Gastaldi, and Guyslain Naves (2024), *The Steady-States of Splitter Networks*, FUN 2024, LIPIcs 291:9:1–9:14 ([arXiv:2404.05472v2](https://arxiv.org/abs/2404.05472)).
