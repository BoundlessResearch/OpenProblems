# Exact minimum block length and leading quadratic constant for single-logical-qubit permutation-invariant deletion codes

## Question

A permutation-invariant (PI) qubit code of block length $n$ and logical dimension $K = d_L = 2$ (encoding one logical qubit) is a $2$-dimensional subspace of the symmetric subspace of $(\mathbb{C}^2)^{\otimes n}$. Such a code has distance $d \ge 2$ (equivalently, corrects up to $d-1$ deletion errors, or up to $t = \lfloor(d-1)/2\rfloor$ arbitrary Pauli errors, by Ouyang's reduction of deletions to erasures on PI codes) if the Knill–Laflamme conditions hold for all weight-$(d-1)$ erasure/deletion patterns. Let $n_{\min}^{\mathrm{PI}}(d)$ denote the minimum physical block length $n$ of a $K = 2$ qubit PI code of distance $d$.

Bond, Minář, Ozols, Safavi-Naini, and Visnevskyi (arXiv:2603.10981, Conjecture 3.1) conjectured that for odd distance $d = 2t + 1$, $n_{\min}^{\mathrm{PI}}(2t+1) = 3t^2 + 3t + 1 = (3d^2 + 1)/4$ (with Pollatsek–Ruskai (PR) codes saturating the bound, and $\lceil (3d^2 + 1)/4 \rceil$ at even $d$, since $(3d^2+1)/4$ is non-integer for even $d$). While recent December 2026 work establishes $n_{\min}^{\mathrm{PI}}(d) = \Theta(d^2)$ (with Casimir lower bound $n > d(d+1)/2$) and unrefereed December 2026 preprints claim counterexamples strictly below $\lceil (3d^2+1)/4 \rceil$ starting at $d \ge 9$, what is the exact minimum block length $n_{\min}^{\mathrm{PI}}(d)$ (and in particular the exact optimal asymptotic leading constant $\liminf_{d \to \infty} n_{\min}^{\mathrm{PI}}(d)/d^2 \in [1/2, 1]$ (with $3/4$ conjectured and verified through $d \le 10$)) for $K = 2$ qubit PI codes?

## Known

Liam J. Bond, Jiří Minář, Māris Ozols, Arghavan Safavi-Naini, and Vladyslav Visnevskyi ("Permutation-invariant codes: a numerical study and qudit constructions", arXiv:2603.10981, 11 March 2026, §1.1 and Conjecture 3.1) performed numerical minimization of a Knill–Laflamme cost function (with random restarts) and checked PR-code scaling for $t = 1, \dots, 5$ in Table 1, noting verbatim that the optimality of prior analytic/semi-analytic constructions *"remains an open problem."* The deletion-correction framework builds on Ouyang (2014, 2021) and the PR code family of Pollatsek and Ruskai (2004).

Rigorous exact and asymptotic progress through December 2026:
- **$d = 2$**: The qubit minimum $n_{\min}^{\mathrm{PI}}(2) = 4$ was proved by Hagiwara and Nakayama (2020, arXiv:2001.08405; see also Aydin, Alekseyev, and Barg, *Quantum* 8, 1321, 2024, doi:10.22331/q-2024-04-30-1321). Kubischta and Teixeira (arXiv:2605.22439, v2 24 November 2026, accepted *IEEE Trans. Inf. Theory*) generalize $d=2$ to all qudit dimensions $K = q$ via $((4, q, 2))_q$ codes.
- **Small distances and LP certificates**: Giannisis Manes, Subramanian, and Jiang (arXiv:2610.00561, 30 September 2026) construct binary-polyhedral codes at $n_d = \lceil(3d^2+1)/4\rceil$ through $d = 10$ and establish exact MacWilliams–Farkas LP optimality certificates for 21 of 22 sectors ($4 \le n \le 25$, with codes through $d=9$ attaining fixed-$n$ LP bounds).
- **Asymptotic $\Theta(d^2)$ scaling**: Zhang and Chen (arXiv:2612.00683, 1 December 2026) prove $n_{\min}(K, q, d) = \Theta(d + d^2/(q-1))$ for fixed $K$; van Meer, Visnevskyi, Bond, Minář, Ozols, and Safavi-Naini (arXiv:2612.19024, 11 December 2026) prove $n_{\min}(K, q, t) = \Theta((1 + \frac{t}{q-1}) S_q(K, t))$ with the Casimir lower bound $n > \frac{(K-1)(t+1)(t+q)}{K(q-1)}$ (where $t = d - 1$ denotes correctable deletions, specializing to $n > d(d+1)/2$ at $K = q = 2$), establishing $\Omega(d^2)$ while leaving the exact leading constant open.
- **Unrefereed December 2026 Aqora preprints (pending peer review)**: Yuxuan Zhang (`aqora.io/papers/W7252462179`, companion `aqora.io/papers/W7252416192`) claims a $d = 9$ ($t = 4$) qubit PI code on $n = 59 < 61$ qubits (with dual bounds $52 \le n_{\min}(4) \le 59$); Rudra Tiwari claims odd-distance codes strictly below $3t^2+3t+1$ for $d = 11, \dots, 25$ (e.g., $n = 85 < 91$ at $d = 11$); Mark T. Short (14 December 2026, `aqora.io/papers/W7251836281`) claims independent certificates at Tiwari's lengths $85, 121, 161, 207, 259, 319, 383$ ($d = 11 \dots 23$) and even-distance codes strictly below $\lceil(3d^2+1)/4\rceil$ at $(n,d) = (108,12), (146,14), (190,16), (240,18)$; and Chucheng Xiang claims an exact rational certificate $n_{\min}^{\mathrm{PI}}(3) = 37$.

Because the exact minimum block length $n_{\min}^{\mathrm{PI}}(d)$ for general $d$ and the optimal quadratic leading constant in $[1/2, 1]$ (the proved infinite analytic families of Ouyang 2014 and Aydin–Alekseyev–Barg 2024 give leading constant $1$, while $3/4$ is verified only through $d \le 10$) remain unresolved (and the December 2026 counterexample preprints are unrefereed), the problem remains open.

## Sources

- [Permutation-invariant codes: a numerical study and qudit constructions (arXiv:2603.10981)](https://arxiv.org/abs/2603.10981)
- [Minimum-Length Permutation-Invariant Qudit Codes from Edge-Colorings of Complete Graphs (arXiv:2605.22439)](https://arxiv.org/abs/2605.22439)
- [Giannisis Manes, Subramanian & Jiang (arXiv:2610.00561)](https://arxiv.org/abs/2610.00561)
- [Zhang & Chen (arXiv:2612.00683)](https://arxiv.org/abs/2612.00683)
- [van Meer, Visnevskyi, Bond, Minář, Ozols & Safavi-Naini (arXiv:2612.19024)](https://arxiv.org/abs/2612.19024)
- [Hagiwara & Nakayama (arXiv:2001.08405)](https://arxiv.org/abs/2001.08405)
- [Aydin, Alekseyev & Barg (Quantum 8, 1321, 2024)](https://doi.org/10.22331/q-2024-04-30-1321)
