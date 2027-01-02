# Minimal Proof-Carrying Context Overhead and Partial-Mediation Soundness Boundaries for Authorization-Preserving Long-Horizon AI Agents

## Question

Let $(\mathcal{L}, \sqsubseteq, \sqcap, \top, \bot)$ be a bounded authorization-and-obligation meet-semilattice whose elements encode `(role_ceiling, scope, purpose, obligations, revocation_epoch)`. A long-horizon agent execution forms a directed acyclic transformation graph $G = (V, E)$ of depth $D$ and size $N = |V|$, where each leaf $v \in V_{\text{leaf}}$ carries an authenticated source fragment $(m_v, \ell_v)$ with label $\ell_v \in \mathcal{L}$, and each internal node $u$ applies a lossy text transformation (summarization, checkpointing, or handoff) combining parent set $\text{Pa}(u)$ into text $m_u$ with required label
$$\ell_u \sqsubseteq \bigsqcap_{v \in \text{Pa}(u)} \ell_v$$
and proof certificate $\pi_u$ attesting exhaustive coverage and freshness relative to a global revocation epoch $e_{\text{rev}}(t)$.

Consider an **asynchronous partial-mediation adversary** $\mathcal{A}$ controlling a subset $V_{\text{unmed}} \subseteq V$ of transformation nodes (e.g., untrusted remote model providers or unmediated sub-agents) that can drop fragments, splice stale fragments from epoch $e' < e_{\text{rev}}(t)$, or reorder tool outputs, while honest gateways mediate only nodes in $V \setminus V_{\text{unmed}}$.

**Open Problem**:
1. **Optimal Certificate Size for Lossy-DAG Lattice Meets**: Prove tight upper and lower bounds (as a function of DAG size $N$, depth $D$, lattice height $h(\mathcal{L})$, and revocation-epoch churn rate $r$) on the minimum bit-length $|\pi_u|$ and verification complexity required for a non-interactive proof-carrying context protocol to guarantee all five invariants (non-amplification, obligation preservation, scope-safe mobility, freshness, and effect confinement) without re-transmitting the entire raw leaf history $V_{\text{leaf}}$.
2. **Exact Partial-Mediation Soundness Boundary**: Characterize the exact graph-theoretic cut condition on $V_{\text{unmed}}$ (and synchrony bound $\Delta_{\text{rev}}$ on revocation-epoch propagation across federated runtimes) under which non-amplification and effect confinement remain enforceable against PPT adversaries, and prove an explicit attack/impossibility whenever an unmediated node sits on every path between a lossy summarization step and the effect-committing outbox gate without an end-to-end cryptographic commitment to the semantic obligation set.

## Known

Long-horizon AI agents assemble provider requests from heterogeneous context fragments -- system instructions, tool outputs, lossy summaries, checkpoints, and cross-agent handoffs. Even when individual sources are cryptographically authenticated, flattening fragments into unstructured text allows authorization defects: missing obligations, silent role elevation, cross-scope leakage, stale-revocation replay, or detached external side effects.

Zhu and Wang (2026, arXiv:2612.40743) formalize a request-complete authorization-preserving context lifecycle using typed context fragments carrying source authority, native-role ceilings, scope, purpose, validity, obligations, lineage, and revocation epochs outside lossy text. Proof-carrying context transformations preserve the lattice meet of authority and obligations; a current-state gate seals exhaustively covered requests and uniquely claimable outbox entries; and response/effect certificates bind local committed-state markers to claims. Under **complete-mediation assumptions**, their formal semantics prove non-amplification, obligation preservation, scope-safe mobility, freshness, and effect confinement, validated across $963$ transformations, $4,815$ field-removal controls, and $39$ mutants ($78$ rejected mutant traces).

However, two deep formal-security questions remain open beyond the paper's complete-mediation, single-runtime closed-world setting: (1) what is the **information-theoretic and cryptographic metadata/verification lower bound** for proof-carrying lattice meets over $T$-step lossy summarization DAGs of depth $D$? and (2) what exact **security degradation or impossibility** arises when mediation is partial (e.g., when an unmediated external provider re-summarizes or reorders context, or when revocation epochs advance asynchronously across federated runtimes)?

- **Self-Contained Mathematical Rigor**: All lattice invariants, transformation DAGs, partial-mediation adversarial capabilities, certificate-size metrics, and revocation synchrony bounds are formally defined above.
- **Unresolved Beyond Background Paper**: Zhu and Wang (2026, arXiv:2612.40743) establish the five safety invariants strictly under complete-mediation and closed-world logical-request assumptions (noting that the unique claim is not a network-send observation and the committed-state marker is not an external effect), without proving certificate-size lower bounds over arbitrary lossy DAGs or characterizing security boundaries under partial mediation and asynchronous cross-runtime revocation.
- **High Research Impact**: Defines the fundamental cryptographic and architectural limits for secure, scalable authorization in multi-provider long-horizon AI agent deployments.
- **Calibrated Difficulty**: `4.2 / 5.0` (combines lattice-based information-flow security, incremental proof-carrying data / accumulator lower bounds, and asynchronous distributed revocation).

## Sources

- [Authorization-Preserving Context for AI Agents (arXiv:2612.40743)](https://arxiv.org/abs/2612.40743)
