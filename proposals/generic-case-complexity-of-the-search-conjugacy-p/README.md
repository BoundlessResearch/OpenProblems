# Generic-Case Complexity of the Search Conjugacy Problem in Polycyclic Groups

## Question

Let $G$ be a finitely generated infinite polycyclic group given by a consistent polycyclic presentation (or finite generating set $X$). In the *search conjugacy problem* (CSP) on $G$, one is given two conjugate elements $u, v \in G$ and asked to compute a conjugating element $w \in G$ such that $v = w^{-1} u w$.

Let $B_n$ denote the closed ball of radius $n$ in the Cayley graph of $G$ with respect to $X$ (words of length at most $n$ in $X^{\pm 1}$). For a subset $S \subseteq G$ (or $S \subseteq G \times G$ on pairs of elements in $B_n \times B_n$), its *asymptotic density* on Cayley balls is defined by
$$\rho(S) = \lim_{n \to \infty} \frac{|S \cap B_n|}{|B_n|}$$
(and analogously over pairs $(u, v)$ in product balls $B_n \times B_n$). A subset is *generic* if its asymptotic density equals $1$ (equivalently, its complement is negligible, having asymptotic density $0$). An algorithm solves CSP in *generic-case polynomial time* (or generic complexity $T(n)$) if it is a partial algorithm that never outputs an incorrect witness and halts within time $T(n)$ on a generic set of inputs.

Following **Section 11, Open Problem 6** of Benjamin Fine, Maggie Habeeb, Delaram Kahrobaei, and Gerhard Rosenberger (`arXiv:1103.4093v2`, March 2011): *What is the generic-case complexity of the search conjugacy problem in polycyclic groups?* Specifically, does CSP in arbitrary (or non-virtually-abelian) polycyclic groups admit a generic-case polynomial-time algorithm, or is it generically hard?

## Known

From the source abstract (arXiv:1103.4093):

> "Most common public key cryptosystems and public key exchange protocols presently in use, such as the RSA algorithm, Diffie-Hellman, and elliptic curve methods are number theory based and hence depend on the structure of abelian groups."


- **Cryptographic motivation:** Nonabelian group-based key-exchange and public-key protocols (initiated in braid groups by Ko–Lee et al. and Anshel–Anshel–Goldfeld, and adapted to polycyclic groups via Eick–Kahrobaei proposals using polycyclic presentations) rely on the hardness of the conjugacy search problem — in particular its *generic-case* difficulty for random keys drawn from Cayley balls (`arXiv:1103.4093v2`, Sections 8–9 and 11).
- **Worst-case vs. generic complexity:** While the conjugacy problem and search conjugacy problem in polycyclic groups are worst-case decidable (via polycyclic normal forms and Remeslennikov / Sarkisyan algorithms), worst-case solutions can be exponential or worse, and the generic-case complexity on Cayley-ball distributions remained unresolved in Fine, Habeeb, Kahrobaei, and Rosenberger's survey (`arXiv:1103.4093v2`, Section 11, Open Problem 6).
- **Continued open status in recent literature:** Follow-up cryptographic surveys and cryptanalysis papers confirm that the generic-case complexity of the search conjugacy problem in polycyclic groups remains open:
  - Delaram Kahrobaei, Ramón Flores, and Marialaura Noce (*Group-based Cryptography in the Quantum Era*, `arXiv:2202.05917` / *Notices Amer. Math. Soc.* 70(5), May 2023) review polycyclic-group platforms and conjugacy-based hardness assumptions without resolving generic-case CSP complexity.
  - Simran Tinani, Carlo Matteotti, and Joachim Rosenthal (*Cryptanalysis of some Nonabelian Group-Based Key Exchange Protocols*, `arXiv:2203.03525`, v2 October 2023) analyze attacks on nonabelian protocols without settling the generic-case complexity of the search conjugacy problem for general polycyclic groups.

## Sources

- Benjamin Fine, Maggie Habeeb, Delaram Kahrobaei, and Gerhard Rosenberger, *Aspects of Nonabelian Group Based Cryptography: A Survey and Open Problems*, [arXiv:1103.4093](https://arxiv.org/abs/1103.4093) (v2, March 2011, Sections 8, 9, and Section 11 Open Problem 6).
- Delaram Kahrobaei, Ramón Flores, and Marialaura Noce, *Group-based Cryptography in the Quantum Era*, [arXiv:2202.05917](https://arxiv.org/abs/2202.05917) (January 2023 / *Notices Amer. Math. Soc.* 70(5), May 2023).
- Simran Tinani, Carlo Matteotti, and Joachim Rosenthal, *Cryptanalysis of some Nonabelian Group-Based Key Exchange Protocols*, [arXiv:2203.03525](https://arxiv.org/abs/2203.03525) (v2, October 2023).
