# Approximate Average-Case Hardness of Random Circuit Sampling for Quantum Computational Supremacy

## Question

For an $n$-qubit random quantum circuit $C$ drawn from the Haar-random circuit architecture $\mathcal{H}_{\mathcal{A}}$ (each two-qubit gate drawn independently from the Haar measure on $U(4)$), is it `#P`-hard to approximate output probabilities $p_0(C) = |\langle 0^n | C | 0^n \rangle|^2$ within additive error $O(2^{-n}/\operatorname{poly}(n))$ — or $1/\operatorname{poly}(n)$ multiplicative error — for a $1 - 1/\operatorname{poly}(n)$ fraction of circuits $C \sim \mathcal{H}_{\mathcal{A}}$ (so that, combined with anticoncentration, no classical randomized `poly(n)` algorithm can sample from $C|0^n\rangle$ within inverse-polynomial total variation distance unless the polynomial hierarchy collapses)?

## Known

Movassagh (*Efficient unitary paths and quantum computational supremacy: A proof of average-case hardness of Random Circuit Sampling*, arXiv:1810.04681v1, Section I & Section III.B, Conjectures 1–2) constructed a rational unitary path interpolation (`QR`-decomposition) and a rational Berlekamp–Welch algorithm to show that *exact* evaluation of output probabilities of random circuits is `#P`-hard on average (an alternative to Bouland–Fefferman–Nirkhe–Vazirani, arXiv:1803.04402). In Section I (p. 1) he notes: *"(Dis)Proving the quantum supremacy conjecture requires 'approximate' average case hardness; this remains an open problem for all quantum supremacy proposals."*

Recent progress (`arXiv:2411.04566v2`, Nov 2024) pushed average-case hardness of RCS and BosonSampling probabilities to inverse-exponential robustness $e^{-n\log n - n - O(n^\delta)}$ for any $\delta > 0$, yet bridging $O(n^\delta)$ down to $O(\log n)$ (additive $O(2^{-n}/\operatorname{poly}(n))$ error) remains open. Go, Oh, and Jeong (*Hardness and Complexity Transition of Noisy Random Circuit Sampling*, arXiv:2607.20804v1, July 2026) explicitly treat the ideal-RCS approximate average-case `#P`-hardness conjecture as an open foundational assumption. Distinct in the catalogue from `CS-F-QC-0014` and `CS-F-QC-0031` (BosonSampling Permanent-of-Gaussians).
## Sources

- [Efficient unitary paths and quantum computational supremacy: A proof of average-case hardness of Random Circuit Sampling (Movassagh, 2018)](https://arxiv.org/abs/1810.04681)
- [Exponential improvements to the average-case hardness of BosonSampling (2024)](https://arxiv.org/abs/2411.04566)
- [Hardness and Complexity Transition of Noisy Random Circuit Sampling (Go, Oh, and Jeong, 2026)](https://arxiv.org/abs/2607.20804)
