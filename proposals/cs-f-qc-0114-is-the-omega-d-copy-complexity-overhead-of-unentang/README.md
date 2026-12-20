# Is the $\Omega(d)$ copy-complexity overhead of unentangled measurements optimal for quantum spectrum estimation?

## Question

Let $\rho$ be an unknown $d$-dimensional quantum state (a $d\times d$ density matrix). The spectrum estimation problem asks to output an estimate of the sorted eigenvalue multiset of $\rho$ to within total-variation error $\varepsilon$, using as few copies of $\rho$ as possible. Allowing arbitrary entangled (joint) measurements on all copies, the optimal copy complexity at constant $\varepsilon$ is $\tilde{\Theta}(d^2)$. If one is restricted to unentangled measurements (each copy measured separately, with the measurement chosen possibly adaptively from previous outcomes), there is an algorithm using $\tilde{O}(d^3)$ copies, an extra factor of $d$. Question: is this $\Omega(d)$ overhead optimal, i.e. does every unentangled-measurement algorithm that estimates the spectrum of a $d$-dimensional state to constant total-variation error require $\tilde{\Omega}(d^3)$ copies?

## Known

Bakshi, Singh and Tan (Optimal spectrum estimation, arXiv:2609.30171, September 2026) give, at constant accuracy, an entangled-measurement algorithm using $O(d^2/\log^4 d)$ copies (matching known lower bounds up to the $\log$ factor) and an unentangled-measurement algorithm using $O(d^3/\log^4 d)$ copies. They write (verbatim): "When restricted to unentangled measurements, we give an algorithm with an additional factor of $d$ in copy complexity, which we conjecture to be optimal." No matching unentangled lower bound is known: the best general lower bound for unentangled spectrum estimation is $d^{2-o(1)}$, leaving the extra factor of $d$ unproven. Pelecanos, Tan, Tang and Wright (Beating full state tomography for unentangled spectrum estimation, arXiv:2504.02785, April 2025) had earlier beaten full tomography with $O(d^3(\log\log d/\log d)^4)$ unentangled copies and noted that the true copy complexity in both the unentangled and entangled settings remained open. Searches of arXiv and the web in December 2026 found the conjecture stated but no matching unentangled lower bound and no refutation. Related site entry: CS-F-QC-0058 ($\mathsf{QMA}(2)$) is about unentangled proofs and is unrelated to this sample-complexity question.

## Sources

- [Optimal spectrum estimation](https://arxiv.org/abs/2609.30171)
- [Beating full state tomography for unentangled spectrum estimation](https://arxiv.org/abs/2504.02785)
