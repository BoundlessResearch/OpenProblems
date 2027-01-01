# Native-Gate Twirling and Sample-Complexity Bounds for Estimating General Non-Pauli Error Channels via ACES on NISQ Hardware

## Question

Consider a noisy $n$-qubit quantum processor equipped with a finite native gate set $\mathcal{G}$ whose physical implementations suffer from general CPTP error channels $\Lambda_g$ (including coherent over-rotations, amplitude damping, and cross-talk) rather than diagonal Pauli noise. Pelaez et al. (arXiv:2403.12857v2) deploy Average Circuit Eigenvalue Sampling (ACES) on IBM hardware without twirling to characterize Pauli noise, and leave open the problem of estimating general error channels via hardware-native twirling. Establish: (1) necessary and sufficient algebraic conditions on a native gate set $\mathcal{G}$ and its compilation overhead under which randomized compiling / Pauli twirling combined with ACES yields unbiased, gauge-consistent estimators of the Pauli-twirled channel eigenvalues of every native gate without introducing unidentifiable twirling-gate error bias; and (2) tight shot-complexity and circuit-depth bounds for achieving $\ell_\infty$ eigenvalue error $\epsilon$ across $n$ qubits under realistic non-Markovian native-gate noise.

## Known

Scalable gate-level noise characterization is foundational for quantum error mitigation and fault-tolerant decoder calibration on near-term quantum hardware. Pelaez et al. (arXiv:2403.12857v2, Mar 2024) validate untwirled ACES on superconducting processors, leaving open how native-gate twirling can rigorously estimate general non-Pauli error channels on real devices.

As stated in the primary source: "The question of estimating general error channels through twirling techniques in real devices remains open, as it is dependent on a device's native gates, but simulations with the Clifford set show results in agreement with reported hardware data."

## Sources

- [Average circuit eigenvalue sampling on NISQ devices (arXiv:2403.12857)](https://arxiv.org/abs/2403.12857)
