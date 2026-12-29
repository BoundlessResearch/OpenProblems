# Constructing Quantum One-Way Puzzles from PP ≠ BQP

## Question

A **one-way puzzle (`OWPuzz`)** (Khurana and Tomer, STOC 2024; Definition 2.15 of Hiroka, Hsieh, and Morimae) is a pair $(\mathsf{Samp}, \mathsf{Vrfy})$ where:
- $\mathsf{Samp}(1^n)$ is a uniform quantum polynomial-time (QPT) algorithm outputting a pair of classical bitstrings $(\mathsf{ans}, \mathsf{puzz}) \in \{0, 1\}^* \times \{0, 1\}^*$;
- $\mathsf{Vrfy}(\mathsf{ans}', \mathsf{puzz}) \in [0, 1]$ is a (possibly unbounded) verification acceptance probability predicate,

satisfying:
1. **Correctness:** $\mathbb{E}_{(\mathsf{ans}, \mathsf{puzz}) \leftarrow \mathsf{Samp}(1^n)}[\mathsf{Vrfy}(\mathsf{ans}, \mathsf{puzz})] \ge 1 - \mathsf{negl}(n)$, and
2. **One-wayness:** for every uniform QPT adversary $\mathcal{A}$,
   $$\mathbb{E}_{(\mathsf{ans}, \mathsf{puzz}) \leftarrow \mathsf{Samp}(1^n),\, \mathsf{ans}' \leftarrow \mathcal{A}(1^n, \mathsf{puzz})}[\mathsf{Vrfy}(\mathsf{ans}', \mathsf{puzz})] \le \mathsf{negl}(n).$$

If $\mathbf{PP} \neq \mathbf{BQP}$, do quantum one-way puzzles necessarily exist?

## Known

The existence of one-way functions (OWFs) is the minimal assumption of classical cryptography, whereas in quantum cryptography ("Microcrypt") primitives such as one-way puzzles (`OWPuzzs`), one-way state generators, and `EFI` pairs may exist even if OWFs do not (Kretschmer 2021; Morimae and Yamakawa 2022; Ananth, Qian, and Yuen 2022; Khurana and Tomer, STOC 2024). Any `OWPuzz` can be broken with a $\mathbf{PP}$ oracle, so the existence of `OWPuzzs` unconditionally implies $\mathbf{PP} \neq \mathbf{BQP}$ (Cavalar, Goldin, Gray, Hall, Liu, and Pelecanos 2025). Conversely, Khurana and Tomer (STOC 2025) constructed `OWPuzzs` assuming $\mathbf{PP} \neq \mathbf{BQP}$ together with an additional quantum-advantage assumption (anti-concentration and average-case $\mathbf{\#P}$-hardness).

Taiga Hiroka, Min-Hsiu Hsieh, and Tomoyuki Morimae (*Hardness of Quantum Distribution Learning and Quantum Cryptography*, `arXiv:2507.01292v1`, July 2, 2025, Theorem 1.1 and Theorem 1.3) proved that `OWPuzzs` exist if and only if *proper* quantum distribution learning is average-case hard, while $\mathbf{PP} \neq \mathbf{BQP}$ is equivalent to worst-case hardness of *agnostic* quantum distribution learning with respect to KL divergence (and that a black-box worst-case $\mathbf{PP}$-hardness reduction for proper learning would derive $\mathbf{SampBQP} \neq \mathbf{SampBPP}$ from an infinite polynomial hierarchy). In the Abstract and Section 1, Hiroka, Hsieh, and Morimae highlight the central converse question (the quantum analogue of $\mathbf{P} \neq \mathbf{NP} \stackrel{?}{\implies} \text{OWFs}$):

> *"The existence of OWPuzzs implies $\mathbf{PP}\neq\mathbf{BQP}$ [Cavalar, Goldin, Gray, Hall, Liu, and Pelecanos 2025], while the converse remains an open question."*

Subsequent 2026 works by Atul Mantri (*EFI Pairs Without One-Way Puzzles: Oracle Separations from Communication Complexity*, `arXiv:2609.11901v1`, September 2026) and Morteza Saberikamarposhti (*Quantum Meta-Complexity Is All You Need: Characterizing One-Way Puzzles via Time-Bounded Kolmogorov Complexity*, `arXiv:2609.02687v1`, September 2026) analyze oracle separations against `OWPuzzs` and time-bounded quantum Kolmogorov characterizations, leaving $\mathbf{PP} \neq \mathbf{BQP} \implies \text{OWPuzzs}$ open.

## Lean statement

Formalized cleanly in [`SC1329.lean`](../../Boundless/Problems/Curated/SC1329.lean) as [`DriveCurated.Batch142.SC1329.PPNeqBQPImpliesOneWayPuzzles`](../../Boundless/Problems/Curated/SC1329.lean) (`(PP ≠ BQP) → ExistsOneWayPuzzle`). Classical probabilistic polynomial time with unbounded-error threshold acceptance `PP` (`InPP`) is defined via deterministic polynomial-time Turing machines over `(x, coins)` (`2 * count > 2 ^ rLen`), and uniform quantum polynomial-time algorithms `QPTMachine` (`IsValidQPT`, `InBQP`) are defined via deterministic polynomial-time circuit synthesis over `{H, T, CNOT}` gates acting on `|0^N⟩` under exact Born computational-basis probabilities. `ExistsOneWayPuzzle` follows Definition 2.15 of `arXiv:2507.01292` with an unbounded `[0, 1]`-valued verifier `Vrfy`, inverse-superpolynomial (`(n : ℝ) ^ (-(d : ℤ))`) correctness error, and inverse-superpolynomial security against every uniform `QPTMachine` adversary `Adv`. Proved sanity theorems establish `{H, T, CNOT}` unitarity, the `H` involution `apply1Q_gateH_involution`, circuit norm conservation (`applyCircuit_preserves_normSq`), initial-state normalization (`initZeroState_normSq`), `empty_in_PP`, and `empty_in_BQP`.

## Sources

- [Hardness of Quantum Distribution Learning and Quantum Cryptography (Hiroka, Hsieh, and Morimae, 2025)](https://arxiv.org/abs/2507.01292)
- [EFI Pairs Without One-Way Puzzles: Oracle Separations from Communication Complexity (Mantri, 2026)](https://arxiv.org/abs/2609.11901)
- [Quantum Meta-Complexity Is All You Need: Characterizing One-Way Puzzles via Time-Bounded Kolmogorov Complexity (Saberikamarposhti, 2026)](https://arxiv.org/abs/2609.02687)
