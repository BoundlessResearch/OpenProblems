# Separation of QNC0 and ACC0 for Total Search Problems

## Question

A *total search problem* is a relation family $\mathcal{R} \subseteq \bigcup_{n \ge 1} \bigl(\{0, 1\}^n \times \{0, 1\}^{m(n)}\bigr)$ such that every $n$-bit input $x \in \{0, 1\}^n$ has at least one valid output $y \in \{0, 1\}^{m(n)}$ with $(x, y) \in \mathcal{R}$.

Consider two bounded-depth circuit models:
- **$\mathsf{ACC}^0$ (constant-depth modular Boolean circuits):** polynomial-size, constant-depth families of acyclic Boolean circuits with unbounded fan-in $\mathrm{AND}$, $\mathrm{OR}$, and $\mathrm{MOD}_m$ gates ($2 \le m \le M$ for a fixed modulus bound $M$ independent of $n$) plus unary $\mathrm{NOT}$ gates.
- **$\mathsf{QNC}^0$ (constant-depth bounded-fan-in quantum circuits):** polynomial-size, constant-depth families of quantum circuits over a fixed finite gate set of single- and two-qubit unitaries (applied in at most $D = O(1)$ parallel layers of gates on disjoint target wires), acting on $w(n) \le \mathrm{poly}(n)$ qubits initialized to $\lvert x, 0^{w(n) - n}\rangle$ and followed by computational-basis measurement of $m(n)$ output wires under the Born rule.

Does there exist a total search problem $\mathcal{R}$ solvable in $\mathsf{QNC}^0$ (for instance, with bounded error $\ge 2/3$ on every input, or even with certainty) such that no polynomial-size constant-depth $\mathsf{ACC}^0$ circuit family solves $\mathcal{R}$ with average success probability at least $2/3$ over uniformly random $x \in \{0, 1\}^n$?

## Known

Michael de Oliveira and Min-Hsiu Hsieh (*Shallow quantum circuits beat prime modular circuits*, `arXiv:2612.06204`, December 2026) proved an unconditional separation between plain $\mathsf{QNC}^0$ and $\mathsf{AC}^0[p]$ for every fixed prime $p$: their rotating-board search games $\mathfrak{R}_p$ admit exact polynomial-time-uniform linear-size $\mathsf{QNC}^0$ circuits, whereas any randomized $\mathsf{AC}^0[p]$ circuit of depth $d$ and size at most $\exp(\gamma n^{1/(4d)})$ achieves average success at most $\exp(-\Omega(n^{1/(4d)}))$ over uniformly random inputs. Extending this search separation beyond fixed-prime $\mathsf{AC}^0[p]$ to composite-modulus $\mathsf{ACC}^0$ (or $\mathsf{TC}^0$) is left open in Section 1.4 (*Outlook*):

> *"How far can this separation be pushed? Can $\mathsf{QNC}^{0}$ outperform $\mathsf{ACC}^{0}$, $\mathsf{TC}^{0}$, or stronger classical circuit classes on a search problem? Known lower bounds against $\mathsf{ACC}^{0}$, such as those of [Wil14], do not directly yield a search problem that is hard for $\mathsf{ACC}^{0}$ yet solvable in $\mathsf{QNC}^{0}$."*

## Lean statement

Formalized cleanly in [`TC1106.lean`](../../Boundless/Problems/Curated/TC1106.lean) as [`DriveCurated.Batch212.TC1106.QNC0BeatsACC0Search`](../../Boundless/Problems/Curated/TC1106.lean) (replacing the batch submission's `NC^0` circuit class without modular gates and unconstrained oracle-like quantum solver). Classical `ACC^0` circuits are modeled via acyclic lists of `ACC0Gate`s (`input`, `const`, `not`, `and`, `or`, `modM` with global constant modulus bound `M ≥ 2`), constant depth `d`, and polynomial gate count; quantum `QNC^0` circuits are modeled via fixed finite sets of 1- and 2-qubit unitaries `Unitary1` / `Unitary2` acting on disjoint wires per layer over `Fin (2 ^ width) → ℂ`, initialized to `|x, 0^{w-n}⟩` and measured via Born marginal probabilities `bornProb`. Proved sanity theorems `unitary_preserves_normSq`, `apply1Q_preserves_normSq`, `apply2Q_preserves_normSq`, `initQState_normSq`, `bornProb_sum_eq_one`, `evalQNC0Prob_sum_eq_one`, and the concrete two-qubit SWAP witness `swapCircuit2_valid` / `swapLayer_bornProb_sum_eq_one` verify unitarity, state normalization, and Born probability conservation.

## Sources

- [Shallow quantum circuits beat prime modular circuits (de Oliveira and Hsieh, 2026)](https://arxiv.org/abs/2612.06204)
