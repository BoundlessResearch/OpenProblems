# Efficient Randomized Polynomial Identity Testing for General Non-Commutative Arithmetic Circuits

## Question

Let $\mathbb{F}\langle x_1, \dots, x_n \rangle$ be the free non-commutative polynomial ring over a field $\mathbb{F}$ (where multiplication is associative, but $x_i x_j \neq x_j x_i$ for $i \neq j$). Given a general non-commutative arithmetic circuit $C$ of size $s$ computing a polynomial $f \in \mathbb{F}\langle x_1, \dots, x_n \rangle$ (whose formal degree can be up to $2^s$, either in the white-box model or via black-box evaluation over matrix algebras $M_d(\mathbb{F})$ or extension algebras), decide whether $f \equiv 0$ identically in $\mathbb{F}\langle x_1, \dots, x_n \rangle$.

Does there exist a randomized polynomial-time ($\mathrm{BPP}$ / $\mathrm{coRP}$) algorithm for Polynomial Identity Testing (PIT) of general non-commutative arithmetic circuits?

## Known

From the source abstract (arXiv:2509.11349):

> "We design the first efficient polynomial identity testing algorithms over the nonassociative polynomial algebra."


- **Degree-bounded randomized PIT vs. exponential formal degree (Bogdanov and Wee, CCC 2005):** Unlike commutative circuits where Schwartz--Zippel solves general randomized PIT in polynomial time, a general non-commutative circuit of size $s$ can compute a nonzero polynomial of degree $2^s$ that vanishes on all small matrix algebras. By the Amitsur--Levitzki theorem, Bogdanov and Wee (CCC 2005) obtain randomized polynomial-time PIT when the degree $d$ is polynomially bounded (evaluating in $M_{\lfloor d/2 \rfloor + 1}(\mathbb{F})$), which does not apply to general circuits of exponential degree. Highlighted at WACT 2016 as a core open problem in algebraic complexity.
- **Solved subclasses (ABPs, sparse, $+$-regular, constant-depth homogeneous):** Deterministic white-box polynomial-time PIT is known for non-commutative algebraic branching programs (Raz and Shpilka 2005), and quasipolynomial black-box PIT is known for non-commutative ABPs (Forbes and Shpilka 2013). Arvind, Joglekar, Mukhopadhyay, and Raja (STOC 2017 / *Theory Comput.* 2019; see also Arvind, Mukhopadhyay, and Raja 2016 and Lakhani and Mukhopadhyay, ECCC TR26-120, Jul. 2026) give randomized PIT for sparse exponential-degree polynomials and depth-3 $+$-regular circuits. Bharadwaj and Raja (FSTTCS 2025, `arXiv:2411.06569v2`) give an $s^{O(d^2)}$-time randomized black-box PIT for $+$-regular circuits of constant depth $d$, and Lakhani and Saxena (ECCC TR26-173, Sep. 2026) generalize this to constant-depth homogeneous non-commutative circuits of exponential size.
- **Nonassociative PIT (2025):** Ramya, Mukhopadhyay, and Shastri (`arXiv:2509.11349v1`, Sep. 2025) construct polynomial-time randomized black-box PIT (and deterministic white-box PIT) over *nonassociative* polynomial algebras $\mathbb{F}_{\bar{A}, C}[X]$ and $\mathbb{F}_{\bar{A}, \bar{C}}[X]$, while explicitly noting that PIT for general associative non-commutative circuits $\mathbb{F}\langle X \rangle$ remains open.
- **Relation to existing OpenProblems entries:** Distinct from `CS-F-CPLX-0047` (*Deterministic polynomial identity testing* for commutative circuits over $\mathbb{Z}/\mathbb{Q}$, where randomized PIT is already known via Schwartz--Zippel) and `CS-F-CPLX-0052` (noncommutative circuit lower bounds for the determinant).
- **Lean 4 formalization note:** Staged prose-only; the supplied `Domain6_TheoryCS.lean` (`tc1357_noncomm_pit_open`) restricts to `Int` circuits and depends on an unverified external `MachineModel.BPP` definition.

## Sources

- G. V. Sumukha Bharadwaj and S. Raja, *Randomized Black-Box PIT for Small Depth $+$-Regular Non-Commutative Circuits*, 45th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2025), LIPIcs Vol. 360, Article 51, pp. 51:1--51:16, DOI [`10.4230/LIPIcs.FSTTCS.2025.51`](https://doi.org/10.4230/LIPIcs.FSTTCS.2025.51), [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol360-fsttcs2025/LIPIcs.FSTTCS.2025.51/LIPIcs.FSTTCS.2025.51.pdf), [`arXiv:2411.06569v2`](https://arxiv.org/abs/2411.06569).
- Foram Lakhani and Nitin Saxena, *Matrix identities are hard: Fast blackbox PIT for noncommutative exponential-size constant-depth homogeneous circuits*, ECCC Report TR26-173 (Sep. 2026), [ECCC TR26-173](https://eccc.weizmann.ac.il/report/2026/173).
- C. Ramya, Partha Mukhopadhyay, and Pratik Shastri, *Efficient Polynomial Identity Testing Over Nonassociative Algebras*, [`arXiv:2509.11349v1`](https://arxiv.org/abs/2509.11349) (Sep. 2025).
- Andrej Bogdanov and Hoeteck Wee, *More on Noncommutative Polynomial Identity Testing*, 20th Annual IEEE Conference on Computational Complexity (CCC 2005), pp. 92--99, DOI [`10.1109/CCC.2005.13`](https://doi.org/10.1109/CCC.2005.13).
