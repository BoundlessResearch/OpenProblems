# Can emptiness of symmetric difference automata (XNFA) over a fixed alphabet be decided in truly subcubic time in the number of states?

## Question

An XNFA with state set $Q$ ($|Q|=n$) over an alphabet $\Sigma$ is given by an initial vector $\lambda\in\mathrm{GF}(2)^n$, transition matrices $\Delta_a\in\mathrm{GF}(2)^{n\times n}$ ($a\in\Sigma$) and a final vector $\eta$; it accepts $w=w_1\cdots w_\ell$ iff $\lambda\Delta_{w_1}\cdots\Delta_{w_\ell}\eta^{\top}=1$. For a fixed alphabet size $k\ge2$, is there $\varepsilon>0$ and a deterministic algorithm (word RAM with $O(\log n)$-bit words) that decides whether a given $n$-state XNFA over $k$ letters accepts no word in time $O(n^{3-\varepsilon})$?

## Known

Chistikov, Piórkowski, Rino and van der Merwe (Algorithms and fine-grained complexity for nondeterministic and symmetric difference automata, arXiv:2607.00742v1, 1 July 2026, Sec. 1.2) recall that emptiness of weighted automata over a field, and hence XNFA emptiness and equivalence, can be decided with $O(|\Sigma|\,|Q|^3)$ field operations, and ask: "Is the cubic dependency of the running time on $|Q|$ optimal? It is open even for $|\Sigma|=O(1)$ whether, for XNFA, the dependency on $|Q|$ can be made subcubic." Randomised time $O(|Q|\cdot|\delta|)$ is possible, subcubic only for sparse automata. They give certificates for emptiness and non-emptiness verifiable in $O(|\Sigma|\,|Q|^\omega)$ time, so a SETH-based cubic lower bound via deterministic reductions would refute NSETH. Caveat: version v2 of the arXiv paper (27 November 2026, retitled "Evaluating Weighted Automata: From the Boolean Semiring to Finite Fields") no longer contains the emptiness and equivalence section; no reason is given and no answer was found, so v1 is cited and the status should be rechecked with the authors. The Lean statement asks, for each fixed $k\ge2$, for time $O(n^{3-1/q})$ with $q$ allowed to depend on $k$. arXiv searches (December 2026) found no subcubic algorithm.

## Sources

- [Algorithms and fine-grained complexity for nondeterministic and symmetric difference automata (arXiv v1)](https://arxiv.org/abs/2607.00742v1)
