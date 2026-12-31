# Equivalence of Finitary Inductive ($\mu\mathrm{MALL}_{\mathrm{ind}}$) and Circular ($\mu\mathrm{MALL}_\omega$) Proof Systems for Fixed-Point Linear Logic

## Question

Is the finitary inductive proof system $\mu\mathrm{MALL}_{\mathrm{ind}}$ (multiplicative-additive linear logic with least and greatest fixed points and Park's explicit coinduction rule) equivalent in provability strength to the circular proof system $\mu\mathrm{MALL}_\omega$ (regular non-wellfounded derivations satisfying the global progressing-thread validity condition)?

Equivalently, does every sequent provable in $\mu\mathrm{MALL}_\omega$ also admit a finite inductive proof in $\mu\mathrm{MALL}_{\mathrm{ind}}$?

## Known

From the source abstract (DOI:10.4230/LIPIcs.FSCD.2022.20):

> "Linear logic is an important logic for modelling resources and decomposing computational interpretations of proofs."


- Every finitary proof in $\mu\mathrm{MALL}_{\mathrm{ind}}$ translates straightforwardly into a valid circular proof in $\mu\mathrm{MALL}_\omega$, so $\mu\mathrm{MALL}_{\mathrm{ind}} \subseteq \mu\mathrm{MALL}_\omega$.
- The converse inclusion is the instantiation of the Brotherston–Simpson conjecture in fixed-point linear logic ($\mu\mathrm{MALL}$). While the Brotherston–Simpson conjecture was refuted in classical first-order logic with inductive definitions ($\mathrm{LKID}$), it remains a major open problem for $\mu\mathrm{MALL}$.
- Das, De, and Saurin (FSCD 2022) prove that provability in the least-fixed-point-only fragment $\mu\mathrm{MALL}^*$ (where all three systems coincide) is $\Sigma_1^0$-complete, and that the general non-wellfounded system $\mu\mathrm{MALL}_\infty$ is $\Pi_1^0$-hard and strictly stronger than $\mu\mathrm{MALL}_\omega$. Both $\mu\mathrm{MALL}_{\mathrm{ind}}$ and $\mu\mathrm{MALL}_\omega$ are recursively enumerable ($\Sigma_1^0$-complete), leaving their exact equivalence open.

## Sources

- Anupam Das, Abhishek De, and Alexis Saurin, *Decision Problems for Linear Logic with Least and Greatest Fixed Points*, FSCD 2022, LIPIcs Vol. 228, Article 20, Section 3.1 and Section 6. https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.20/LIPIcs.FSCD.2022.20.pdf
