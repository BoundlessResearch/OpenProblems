# Consistency of General DAG-Like Equational Derivations for Mutually Recursive Function Definitions in Bounded Arithmetic S^1_2

## Question

Determine whether Buss's bounded arithmetic theory $S^1_2$ proves the consistency of DAG-like equational derivations for general (not necessarily well-founded) recursively defined function symbols -- and whether $S^1_2$ proves the consistency of DAG-like proofs of $\mathbf{TRDS}(\mathrm{Ax})$ with whole-sequent substitution -- or establish an independence/separation barrier showing that stronger bounded arithmetic is required.

## Known

In proof theory and formal verification of polynomial-time reasoning, Beckmann proved that Buss's bounded arithmetic theory $S^1_2$ proves the consistency of the equational theory of closed terms built from recursively defined function symbols under tree-like derivations, leaving open whether $S^1_2$ also proves consistency for DAG-like derivations in which derived equations may be reused arbitrarily many times.

In `arXiv:2612.09010v1`, Yamagata resolves this question for well-founded sets $\mathrm{Ax}$ of recursive definitions (which include Cook's $\mathrm{PV}$ function symbols), proving in $S^1_2$ that no DAG-like derivation in $\mathbf{PET}(\mathrm{Ax})$ or $\mathbf{TRD}(\mathrm{Ax})$ derives $c = c'$ for distinct binary strings $c, c'$, and establishing consistency for tree-like proofs of $\mathbf{TRDS}(\mathrm{Ax})$ (which adds whole-sequent substitution). However, the full general case beyond well-founded dependency hierarchies -- as well as DAG-like proofs of $\mathbf{TRDS}(\mathrm{Ax})$ -- remains open.

Primary source open-problem quote: > "Beckmann proved that the theory S^1_2 of bounded arithmetic proves the consistency of the equational theory of closed terms built from recursively defined function symbols, with respect to tree-like derivations, and left open whether the same holds for DAG-like derivations, in which a derived equation can be used as a premise any number of times."

## Sources

- [Consistency of DAG-like equational derivations and of propositional logic with recursive definitions in bounded arithmetic (arXiv:2612.09010)](https://arxiv.org/abs/2612.09010)
