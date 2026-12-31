# Scaling Strong Fairness in Multiparty Quantum Key Agreement Beyond Small Groups

## Question
Do there exist multiparty quantum key agreement (MQKA) protocols for arbitrary numbers of participants $n \ge 5$ that preserve strong fairness—ensuring that no non-trivial subset of colluding dishonest participants can unilaterally determine or bias the final shared key distribution—while scaling efficiently in quantum resources and communication rounds?

## Known
In multiparty quantum key agreement, $n \ge 3$ mutually distrustful parties collaborate so that every honest participant contributes equally to the agreed secret key. As surveyed by Mouaji and Al-Kuwari (arXiv:2603.03225, March 2026), existing strong-fairness constructions demonstrate feasibility only for small groups of $n = 3$ or $n = 4$ users; extending strong fairness to general $n$ without prohibitive entanglement or verification overhead remains open.

In the primary source ([arXiv:2603.03225](https://arxiv.org/abs/2603.03225)), the authors state verbatim: "We further identify open challenges in composable security frameworks, network native integration, device-independent implementations, and propose a research roadmap toward hybrid-resource, bosonic-code-encoded, and fairness-aware MQKA suitable for the future quantum internet deployments in the post-NISQ era."

## Sources
- Malik Mouaji and Saif Al-Kuwari, "Multiparty Quantum Key Agreement: Architectures, State-of-the-art, and Open Problems", arXiv:2603.03225v1, March 2026, Section V. https://arxiv.org/abs/2603.03225
