# Optimal Linear Non-Clifford Budget and Eigenbasis Tightness of Spectral CNOT Lower Bounds for Parameterized Quantum Circuits

## Question

1. **Optimal Linear Non-Clifford Gate Budget $\tau^{*}$**: For exact synthesis of $U_{*}(\theta) = e^{-i\theta H_{*}}$ with $\alpha > 1/2$, determine the exact asymptotic CNOT exponent $R_{*}(\tau) = \lim_{m \to \infty} m^{-1}\log_{2} K_{*}^{(\lfloor \tau m \rfloor)}(\alpha, L, 0)$ as a function of the per-qubit non-Clifford budget $\tau > 0$ at $\theta = 0$, and in particular determine the sharp critical threshold $\tau^{*} \in [2/\log_{2} 3,\, 8]$ at which polynomial CNOT synthesis becomes possible.
2. **Eigenbasis Tightness of the Spectral Bound**: For general nonscalar Hamiltonians $H$ (and across unitary basis changes $VHV^{\dagger}$), determine how closely the basis-independent spectral lower bound $k \ge [\chi(H) - m]_{+}/g(t)$ (Theorem 1) can be attained in arbitrary eigenbases, and characterize the spectral and eigenbasis invariants that govern the gap between $\chi(H)$ and the exact minimum CNOT count.

## Known

Consider an $m$-qubit parameterized quantum circuit $C(\theta)$ with a fixed ordered sequence of $k$ CNOT gates and variable single-qubit unitaries $V_{j}(\theta)$ implementing the unitary evolution $e^{-i\theta H}$ for all real angles $\theta \in \mathbb{R}$ (with $C(0)$ proportional to the identity $I$, no measurements, and aggregate local displacement $A(\theta) = \sum_{j} \rho(V_{j}(\theta), V_{j}(0)) \le L|\theta|^{\alpha}$ for regularity exponent $0 < \alpha \le 1$). Let $t_{0}$ count the single-qubit gates whose zero-angle settings $V_{j}(0)$ are non-Clifford, and let $K_{H}^{(t)}(\alpha, L, \epsilon)$ denote the minimum CNOT count subject to $t_{0} \le t$ and unitary error $\rho(C(\theta), e^{-i\theta H}) \le \epsilon$.

For any nonscalar Hermitian generator $H$ on dimension $D = 2^{m}$ with traceless part $H^{\circ} = H - I\operatorname{tr}(H)/D$ and shifted trace norm $\nu = \min_{a \in \mathbb{R}} \|H - aI\|_{1}$, Theorem 1 of `arXiv:2612.32160v1` defines the basis-independent spectral concentration parameter $\chi(H) = D\|H^{\circ}\|_{F}^{2}/\nu^{2}$ and proves that for every unitary basis change $V$ and exact synthesis ($\epsilon = 0$) with $\alpha > 1/2$ and $t_{0} \le t$:
$$k \ge \frac{[\chi(H) - m]_{+}}{g(t)}, \qquad g(t) = \frac{1}{t}\sum_{j=0}^{t-1} 3^{\min(j, t-j)} \text{ for } t \ge 1,\quad g(0) = 1.$$
For the conditional phase generator $H_{*} = Z \otimes |0^{m-1}\rangle\langle 0^{m-1}|$, one has $\chi(H_{*}) = 2^{m-1}$. Under Clifford initialization ($t = 0$) and $\alpha > 1/2$, the exact minimum is $k_{\min} = 2^{m-1}$ (and $2^{2n-1} + 4n - 4$ for an $n$th-order qubit excitation on $m = 2n$ qubits, even with clean ancillas, Theorem 5). For a linear non-Clifford gate budget $t = \tau m + o(m)$ per data qubit at zero ($\alpha > 1/2$, exact synthesis), Equation (25) proves the asymptotic lower bound
$$\liminf_{m \to \infty} \frac{\log_{2} K_{*}^{(t)}(\alpha, L, 0)}{m} \ge \left[1 - \frac{1}{2}\tau \log_{2} 3\right]_{+},$$
so achieving polynomial CNOT count requires at least $\tau \ge 2/\log_{2} 3 \approx 1.2619$ non-Clifford gates per qubit (and Theorem 4 sharpens this to $\tau \ge 4/\log_{2} 3 \approx 2.5237$ for structured circuits with small commuting components). Conversely, the reversible-test construction in Appendix G achieves $\lim\sup_{m \to \infty} m^{-1}\log_{2} K_{*}^{(t)}(\alpha, L, 0) \le [1 - \tau/8]_{+}$, yielding polynomial CNOT cost at $\tau = 8$ ($8m + O(1)$ non-Clifford gates at zero). A wide gap remains between $\tau_{\mathrm{lower}} = 2/\log_{2} 3$ and $\tau_{\mathrm{upper}} = 8$, as well as between the basis-independent spectral lower bound $k \ge [\chi(H) - m]_{+}/g(t)$ and achievable CNOT counts across general eigenbases $VHV^{\dagger}$.

Primary source open-problem quote: > "It remains open how closely the spectral bounds can be attained for other eigenbases and where the optimal linear gate budget lies in Fig. 4(b)."

## Sources

- [Exponential Separations in the Cost of Parameterized Quantum Circuits (arXiv:2612.32160)](https://arxiv.org/abs/2612.32160)
