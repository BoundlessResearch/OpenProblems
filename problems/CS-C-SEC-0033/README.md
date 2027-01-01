# Formal Selective-Disclosure Claim-Matching Semantics and Computational Soundness for Task-Bound Agent-to-Agent Verifiable Presentations

## Question

1. **Formal Decidable DCQL Matching Semantics**: Define a complete operational and denotational semantics for $\mathsf{Match}(P, Q_t, n_t, \mathrm{aud}, \mathrm{ch})$ covering nested JSON/SD-JWT paths, disjunctions, and multi-credential claim sets, and prove exact decidability and polynomial-time complexity bounds for checking whether a minimal disclosure $\Delta$ simultaneously satisfies both the verifier query $Q_t$ and the signing component's allow-list policy $\Pi_{\mathcal{S}}$.
2. **Computational Soundness Beyond Symbolic ProVerif**: Establish a computational soundness theorem lifting the six symbolic ProVerif task-binding properties (including channel-bound presentation freshness and reasoning-component isolation) to the standard PPT cryptographic model under EUF-CMA signatures, collision-resistant selective-disclosure commitments, and TLS exporter channel bindings.
3. **Minimal-Disclosure Privacy Under Compromised Reasoning**: Prove tight bounds on the maximum attribute-leakage or cross-task linkability advantage achievable by an adversary controlling the agent's reasoning component $\mathcal{R}$ via adaptive sequences of step-up DCQL challenges across concurrent long-running tasks.

## Known

In the Agent2Agent (A2A) protocol, autonomous AI agents act as independent principals that invoke tools and delegate work across long-running, asynchronous tasks. Existing web authentication schemes (OAuth 2.0 Client Credentials, HTTP Message Signatures, x401, and AAuth) fail to simultaneously satisfy step-up authentication mid-task (R1), persistence of identity requirements across asynchronous long-running tasks (R2), and rich context-dependent identity claims (R3a, R3b). Comparin et al. (2026) proposed an in-protocol, task-bound, claim-rich Agent Client authentication mechanism in which the Agent Server embeds an identity challenge inside A2A messages and the Agent Client responds with a holder-bound Verifiable Presentation (including a Key-Binding JWT, KB-JWT) without runtime reliance on a third-party authorization server.

The authors formally verified six security properties in ProVerif for an unbounded number of sessions against an adversary with full control of the agent's reasoning component (assuming isolation of the signing component), uncovering a session-continuation takeover weakness upon presentation leakage that is mitigated via TLS channel binding. However, their symbolic ProVerif model abstracts away individual selective disclosures and Digital Credentials Query Language (DCQL) claim matching, omits privacy/unlinkability properties, and is symbolic rather than computational. Defining rigorous, sound, and privacy-preserving semantics for matching presented selective-disclosure credentials against required A2A claims remains open.

Primary source open-problem statement: "Open points remain, in particular the semantics of comparing presented credentials with the claims required, and a performance evaluation (Sections 11 and 12)."

## Sources

- [Task-Bound, Claim-Rich Authentication for Agent-to-Agent Communication (arXiv:2612.48473)](https://arxiv.org/abs/2612.48473)
