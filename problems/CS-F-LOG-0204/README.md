# Consistency of General DAG-Like Equational Derivations and Substitution Rules in Bounded Arithmetic S_2^1

## Question

Let $\mathrm{Ax}$ be a polynomial-time-presented system of recursive defining equations for function symbols in the style of Beckmann (building closed terms from the constructors $\epsilon, 0, 1$ and recursively defined symbols), and let $\mathrm{EqT}(\mathrm{Ax})$ denote the equational calculus over closed terms with rules for axioms, reflexivity, symmetry, transitivity, and congruence. In a *DAG-like* derivation, any derived equation (or sequent) may be reused as a premise arbitrarily many times, whereas a *tree-like* derivation restricts reuse to a tree.

Does Buss's bounded arithmetic theory $S^1_2$ prove the consistency $\mathrm{DCon}(\mathrm{EqT}(\mathrm{Ax}))$ of **DAG-like** equational derivations for general (not necessarily well-founded) Beckmann recursive axiom systems $\mathrm{Ax}$, and does $S^1_2$ prove the consistency of **DAG-like** derivations when a substitution rule on whole equations or sequents ($\mathbf{PETS}(\mathrm{Ax})$ / $\mathbf{TRDS}(\mathrm{Ax})$) is included?

## Known

From the source abstract (arXiv:2612.09010):

> "We partially answer this question, for recursive definitions that depend on each other in a well-founded way, which include the defining equations of the function symbols of Cook&#39;s $\mathrm{PV}$."


- Arnold Beckmann refuted Takeuti's conjecture by proving that $S^1_2$ proves the consistency of **tree-like** equational derivations $\mathrm{EqT}(\mathrm{Ax})$ of closed terms (and later of tree-like $\mathbf{PETS}(\mathrm{Ax})$ with a substitution rule and open terms), leaving open whether the same holds for **DAG-like** derivations (`arXiv:2612.09010v1`, Abstract & Introduction).
- In December 2026, Yoriyuki Yamagata (`arXiv:2612.09010v1`, Theorems 1–3) partially resolved Beckmann's question under a **well-foundedness** restriction on the axiom presentation (`Definition 2`: if symbol $g \neq f$ occurs in the defining equations of $f$, then $\operatorname{ind}(g) < \operatorname{ind}(f)$, covering systems such as Cook's $\mathrm{PV}$ function symbols):
  - $S^1_2$ proves DAG-like consistency $\mathrm{DCon}(\mathbf{PET}(\mathrm{Ax}))$ for closed pure equational logic without substitution (Theorem 1);
  - $S^1_2$ proves DAG-like consistency $\mathrm{DCon}(\mathbf{TRD}(\mathrm{Ax}))$ for classical propositional sequent calculus with Cut over closed equations (Theorem 2);
  - $S^1_2$ proves **tree-like** consistency $\mathrm{Con}(\mathbf{TRDS}(\mathrm{Ax}))$ when adding a whole-sequent substitution rule (Theorem 3).
- Consequently, two core parts of Beckmann's program remain open after Yamagata's December 2026 partial resolution:
  1. **Unrestricted (non-well-founded) recursive definitions:** DAG-like consistency in $S^1_2$ for general Beckmann nice recursive axiom systems where mutual or non-well-founded symbol dependencies are permitted (`arXiv:2612.09010v1`, Introduction);
  2. **DAG-like derivations with substitution:** Consistency in $S^1_2$ of DAG-like derivations in $\mathbf{PETS}(\mathrm{Ax})$ or $\mathbf{TRDS}(\mathrm{Ax})$ (the proof of Theorem 3 composes substitutions along root-to-node paths, which requires a tree structure).
- **Why prose-only:** Mathlib v4.36.0 currently lacks a formalization of Buss's bounded arithmetic $S^1_2$, Gödel coding of polynomial-time presentations, and $\Sigma^b_1$-induction, so the question cannot be formalized faithfully without ungrounded free `Prop` predicates (such as the rejected `BoundedArithmeticS12` wrapper in the batch file).

## Sources

- Yoriyuki Yamagata, *Consistency of DAG-like equational derivations and of propositional logic with recursive definitions in bounded arithmetic*, [arXiv:2612.09010](https://arxiv.org/abs/2612.09010) (v1, December 5, 2026, Abstract & Introduction, citing A. Beckmann 2006 / 2012).
