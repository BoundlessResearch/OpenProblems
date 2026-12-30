# Machine-Independent Formal Characterization of the RKNL Strong Call-by-Need Strategy

## Question

The **RKNL abstract machine** (Biernacka, Charatonik, and Drab, *JFP* 2026) is an 11-rule environment-and-store abstract machine for full $\beta$-normalization derived mechanically via memoization and the functional correspondence from a normalization-by-evaluation (NbE) interpreter. Can the evaluation strategy realized by RKNL be formally characterized independently of its abstract-machine description (e.g., via a syntactic reduction semantics or explicit-substitution calculus), and formally related to existing Strong Call-by-Need calculi such as Balabonski et al. (ICFP 2017)?

**Open Problem (`arXiv:2603.21949v2`, Section 5.6):** *"A formal characterization of the strategy realized by RKNL independently of its machine description remains an open problem we identify as a natural direction for future work."*

## Known

- Biernacka, Charatonik, and Drab (`JFP` Vol. 36, 2026; `arXiv:2603.21949v2`) prove that RKNL is sound and complete with respect to normal-order reduction, simulates normal-order $\beta$-steps with bilinear step overhead (making it the first *reasonable* compact machine for Strong Call-by-Need), and conservatively extends Danvy and Zerny's lazy Krivine machine `KL` on closed terms.
- Balabonski, Barenbaum, Kesner, and Lombardi (ICFP 2017) gave an explicit-substitution reduction semantics for Strong Call-by-Need (`LIPIcs.FSCD.2019.8` derived an earlier 24-rule machine with exponential overhead), while Accattoli, Kesner, and coauthors have studied useful sharing (`CSL 2022`) and skeletal/fully-lazy call-by-need (`FSCD 2025`, `arXiv:2505.09242v3`). A direct correspondence between RKNL's store/closure strategy and a machine-independent reduction calculus remains open.

In the primary source ([arXiv:2603.21949](https://arxiv.org/abs/2603.21949)), the authors state verbatim: "Strong call-by-need combines full normalization with the sharing discipline of lazy evaluation, yet no prior implementation achieved both simplicity and efficiency."

## Sources

- Małgorzata Biernacka, Witold Charatonik, and Tomasz Drab, "A simple and efficient implementation of strong call by need by an abstract machine", *Journal of Functional Programming*, Vol. 36 (August 20, 2026), Art. 9 (`jfp:17808`), [doi:10.46298/jfp.17808](https://doi.org/10.46298/jfp.17808); [arXiv:2603.21949v2](https://arxiv.org/abs/2603.21949), Section 5.6 and Section 6.
- Thibaut Balabonski, Pablo Barenbaum, Delia Kesner, and Cristina Lombardi, "A Strong Call-by-Need Calculus", *ICFP 2017*.
