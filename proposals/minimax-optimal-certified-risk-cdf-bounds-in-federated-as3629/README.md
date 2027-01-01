# Minimax-Optimal Certified Risk-CDF Bounds in Federated Learning under Meta-Distributional Shifts with Sub-Logarithmic Client Samples, Local Privacy, and Byzantine Corruption

## Question

Consider a federated learning source network of $K$ clients whose local data distributions $P_1, \dots, P_K$ are drawn i.i.d. from a meta-distribution $\mu$, with client $i$ holding $m_i$ local samples, and an unseen target network governed by an unknown meta-distribution $\mu'$ satisfying $D(\mu, \mu') \le \rho$ in Wasserstein distance or an $f$-divergence. Najafi, Mahdizadeh Sani, and Farnia (arXiv:2410.20250v2, ICML 2025) derive asymptotically minimax-optimal uniform guarantees for both average loss and the client risk CDF via an adversarially robust Dvoretzky-Kiefer-Wolfowitz (DKW) inequality, establishing non-asymptotic convergence when $\min_i m_i = \Omega(\log K)$ under exact, honest client risk reports. Characterize the minimax-optimal certified risk-CDF estimation error and polynomial-time computable certificates when: (a) per-client sample sizes are sub-logarithmic ($m_i = O(1)$, where empirical client losses remain non-vanishingly noisy), or (b) clients simultaneously apply $(\epsilon, \delta)$-local differential privacy to their reported loss statistics and an $\alpha$-fraction of clients are Byzantine-corrupted.

## Known

Certifying federated model reliability on unseen client populations is critical for healthcare, edge sensing, and cross-institution AI4S deployments. Najafi et al. (arXiv:2410.20250v2, ICML 2025) establish sharp Wasserstein and $f$-divergence meta-shift risk-CDF certificates in the clean $\min_i m_i = \Omega(\log K)$ regime, leaving tight certified bounds under $O(1)$ per-client samples, local differential privacy noise, and Byzantine client corruption open.

## Sources

- [Certifiably Robust Model Evaluation in Federated Learning under Meta-Distributional Shifts (arXiv:2410.20250)](https://arxiv.org/abs/2410.20250)
