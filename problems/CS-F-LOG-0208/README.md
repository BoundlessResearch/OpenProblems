# Simulation of Long-Distance Q-Resolution and IRM by QBF Merge Resolution

## Question

Let $\mathrm{M\text{-}Res}$ denote Merge Resolution (without weakening) for prenex conjunctive normal form Quantified Boolean Formulas ($\mathrm{QBF}$s), let $\mathrm{LD\text{-}Q\text{-}Res}$ denote Long-Distance Q-Resolution, and let $\mathrm{IRM}$ denote the expansion-based Instantiation-Resolution-Merge calculus ($\mathrm{IRM\text{-}calc}$). Can $\mathrm{M\text{-}Res}$ simulate $\mathrm{LD\text{-}Q\text{-}Res}$, or even $\mathrm{IRM}$—that is, is there a computable transformation mapping every valid $\mathrm{LD\text{-}Q\text{-}Res}$ (respectively $\mathrm{IRM}$) refutation of a false $\mathrm{QBF}$ $\Phi$ to an $\mathrm{M\text{-}Res}$ refutation of $\Phi$ with at most polynomial blow-up in proof size?

## Known

From the source abstract (arXiv:2205.13428):

> "The Merge Resolution proof system (M-Res) for QBFs, proposed by Beyersdorff et al."


- Beyersdorff, Blinkhorn, and Mahajan (2020) introduced $\mathrm{M\text{-}Res}$ and proved that it polynomially simulates reductionless $\mathrm{LD\text{-}Q\text{-}Res}$ and is exponentially stronger than $\mathrm{Q\text{-}Res}$, $\mathrm{QU\text{-}Res}$, $\mathrm{Exp\text{-}Res}$, $\mathrm{IR}$, $\mathrm{QCP}$, and reductionless $\mathrm{LD\text{-}Q\text{-}Res}$.
- Mahajan and Sood (SAT 2022; LMCS 2024, `arXiv:2205.13428v5`) proved that $\mathrm{M\text{-}Res}$ achieves exponential separations over $\mathrm{LD\text{-}Q\text{-}Res}$, $\mathrm{LQU^+\text{-}Res}$ (using $\mathrm{MParity}$), and $\mathrm{IRM}$ (using $\mathrm{KBKF\text{-}lq\text{-}split}$).
- Conversely, $\mathrm{M\text{-}Res}$ cannot simulate $\mathrm{LQU\text{-}Res}$ or $\mathrm{LQU^+\text{-}Res}$ (witnessed by $\mathrm{KBKF\text{-}lq}$), making $\mathrm{M\text{-}Res}$ incomparable with $\mathrm{LQU\text{-}Res}$ and $\mathrm{LQU^+\text{-}Res}$, and $\mathrm{M\text{-}Res}$ is not closed under restrictions (distinct from `a related open problem` on closure of weakened $\mathrm{M\text{-}Res}$ under restrictions).
- Both $\mathrm{LQU^+\text{-}Res}$ and $\mathrm{IRM}$ polynomially simulate $\mathrm{LD\text{-}Q\text{-}Res}$, while $\mathrm{eFrege}+\forall\mathrm{red}$ polynomially simulates $\mathrm{M\text{-}Res}$ (even with weakenings). Thus simulation of $\mathrm{IRM}$ by $\mathrm{M\text{-}Res}$ implies simulation of $\mathrm{LD\text{-}Q\text{-}Res}$; whether $\mathrm{M\text{-}Res}$ simulates $\mathrm{LD\text{-}Q\text{-}Res}$ or $\mathrm{IRM}$ remains open.

## Sources

- Meena Mahajan and Gaurav Sood, "QBF Merge Resolution is powerful but unnatural", *Logical Methods in Computer Science* 20(3):22 (2024) / [arXiv:2205.13428v5](https://arxiv.org/abs/2205.13428), Section 5.
- Olaf Beyersdorff, Joshua Blinkhorn, and Meena Mahajan, "Building Strategies into QBF Proofs", *J. Automated Reasoning* 65(1):125–154 (2021).
- Olaf Beyersdorff, Leroy Chew, and Mikoláš Janota, "New Resolution-Based QBF Calculi and Their Proof Complexity", *ACM Trans. Comput. Theory* 11(4):26:1–26:42 (2019).
