# Non-Black-Box Construction of Oblivious Transfer from Weak Control Freak Fooling

## Question

Does there exist a (necessarily non-black-box) construction of semi-honest oblivious transfer (OT) from weak Control Freak Fooling (weak CFF) for uniform messages, or is weak CFF strictly weaker than OT even under non-black-box reductions (e.g., via a separation under standard complexity assumptions or by showing weak CFF is equivalent to key agreement)?

## Known

In the Control Freak model, a sender Alice and receiver Bob interact over a public setup $\Pi$ in the presence of an omniscient Controller $C$ who knows $\Pi$ and observes Alice's entire internal computation, environment $z$, transcript $\tau$, and the message $w \in \{0, 1\}^{n}$ sampled from a public distribution $D$. Only Bob possesses a uniform private key $k \in \{0, 1\}^{n}$. At the end of the protocol, Bob outputs either $w$ (indicating success, $b = 1$) or $\bot$ (indicating failure, $b = 0$).

A protocol satisfies **Control Freak Fooling (CFF)** (Definition 1 of `arXiv:2612.42223v1`) if it fulfills three properties:
1. **Balance**: For every $\Pi, k, z$,
   $$\left|\Pr_{w \leftarrow D}[b = 1] - \frac{1}{2}\right| \le \operatorname{negl}(n).$$
2. **Hiding**: For every efficient adversary $C^{*}$, even when given Bob's secret key $k$,
   $$\Pr[C^{*}(\Pi, z, \tau, k) = w \mid b = 0] \le \operatorname{negl}(n).$$
   In **weak CFF**, Bob's secret key $k$ is withheld from $C^{*}$:
   $$\Pr[C^{*}(\Pi, z, \tau) = w \mid b = 0] \le \operatorname{negl}(n).$$
3. **Obliviousness**: For every efficient Controller $C$,
   $$\Pr[C(\Pi, w, z, \tau) = b] \le \frac{1}{2} + \operatorname{negl}(n).$$

Naor and Rosen construct full CFF for uniform messages from lossy trapdoor functions (Theorem 1) and from two-message single-server PIR with short answers (Theorem 2), with deterministic Alice and information-theoretic hiding on failure. In Section 4 they map CFF onto the Minicrypt-to-Cryptomania hierarchy:
- **Full CFF implies semi-honest oblivious transfer (OT)** (Theorem 3), combining the Goldreich-Levin hard-core predicate with Crepeau's reduction from Rabin OT.
- **Weak CFF implies key agreement**, whereas Theorem 4 constructs an oracle $\Gamma$ (extending Gertner et al., FOCS 2000) relative to which weak CFF exists for uniform messages while semi-honest OT does not.

Thus, no fully black-box construction can build oblivious transfer from weak CFF, leaving open whether weak CFF is strictly weaker than OT in general or whether a non-black-box construction bridges the gap.

Primary source open-problem quote: > "We rule out a fully black-box construction of OT from weak CFF, but the general question remains open."

## Sources

- [The Control Freak Problem (arXiv:2612.42223)](https://arxiv.org/abs/2612.42223)
