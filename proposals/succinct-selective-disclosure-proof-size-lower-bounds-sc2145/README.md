# Succinct Selective-Disclosure Proof Size Lower Bounds and Lineage Soundness for DAG-Structured Cooperative Agent Authorization Under Offline Attenuation and Granular Revocation

## Question

Let $\mathcal{P}$ be a finite universe of typed permissions equipped with a partial order of attenuation $\preceq$ (where $p' \preceq p$ means $p'$ restricts or preserves the authority of $p$). An **offline cooperative authorization DAG** is a rooted DAG $G = (V, E)$ with issuer root $v_0 \in V$ holding an initial grant set $A(v_0) \subseteq \mathcal{P}$ of size $N = |A(v_0)|$. Each non-root node $v \in V \setminus \{v_0\}$ represents an offline-derived authorization state produced by an agent holding parent states $\mathrm{Pred}(v) \subseteq V$, committing to a set $A(v) \subseteq \mathcal{P}$ such that every $p \in A(v)$ is authorized by a verifier-defined lineage policy $\Phi_v(\mathrm{Pred}(v), p)$ (supporting both disjunctive delegation and conjunctive multi-parent approval).

A **selective-disclosure DAG authorization scheme** with security parameter $\lambda$, revocation epoch set $R \subseteq V \times \mathcal{P}$ of size $r = |R|$, and request disclosure set $D \subseteq A(v^*)$ of size $k = |D|$ must satisfy:
1. **DAG Lineage Authenticity (Unforgeability):** No PPT adversary without a valid unrevoked lineage from $v_0$ to $v^*$ satisfying $\Phi$ can produce an accepting presentation for any $p \in D$ (except with probability $\mathrm{negl}(\lambda)$), even when corrupting an arbitrary subset of intermediate agents and attempting cross-branch splicing.
2. **Unrelated-Permission Hiding:** The presentation reveals no information beyond $(D, \text{minimal lineage topology})$ about $A(u) \setminus \mathrm{Anc}(D)$ for any node $u \in V$.
3. **Offline Granular Revocation:** Any specific permission $(u, p) \in R$ can be revoked using a compact verifier revocation state of size $O(\mathrm{poly}(\lambda, \log N))$ without invalidating sibling permissions in $A(u) \setminus \{p\}$.

**Open Questions:**
1. **Information-Theoretic and Cryptographic Proof-Size Lower Bound:** For a general authorization DAG $G$ of depth $L$, max in-degree $d_{\mathrm{in}}$, $N$ permissions per state, and $k$ disclosed request permissions, establish the tight asymptotic lower bound on serialized presentation size $|\pi(G, D)|$ as a function of $(\lambda, L, d_{\mathrm{in}}, N, k)$ under standard falsifiable assumptions (without SNARKs / trusted setup, vs. with transparent SNARKs), and determine whether the linear-in-$k$ disclosure blowup observed in SACT (where selective exceeds full presentation) is unavoidable for Merkle/commitment-based schemes.
2. **Optimal Trade-off Between Lineage Hiding and Granular Revocation:** Prove whether offline granular revocation of arbitrary internal DAG edges $(u, p) \in R$ with $O(1)$-size verifier state is achievable simultaneously with full unrelated-permission hiding and $O(L + k)$ presentation size, or prove a lower bound showing that revocation-checkable DAG lineages must leak at least $\Omega(\min(r, |E|))$ structural bits or incur $\Omega(\log r)$ proof overhead per hop.

## Known

Autonomous multi-agent protocols (such as MCP and A2A) require authorization tokens that evolve offline as agents delegate and attenuate permissions using runtime-discovered values, without contacting an online Authorization Server (AS) at every hop. In *SACT* (arXiv:2612.48687), Marques et al. separate authenticated linear state derivation from selective disclosure of committed permissions, reducing presentation size at 128 root permissions to 2.8 kB (vs. 9.6 kB for Biscuit and 10.0 kB for flat Delegate SD-JWT) and cutting multi-state evidence by roughly 90% at depth 9. However, SACT restricts derivations to linear chains, observes a crossover where disclosing many entries causes selective presentation size to exceed complete presentation size (74.4 kB vs. 31.5 kB at 128 disclosed entries), and leaves non-linear authorization structures (DAGs, fan-in merges / conjunctive multi-agent approvals) and fine-grained per-permission revocation open.

When cooperative agents form a general directed acyclic graph (DAG) of delegations -- for example, Agent C combining attenuated capabilities from both Agent A and Agent B, or intersecting policies across parallel sub-agent branches -- an adversary could attempt to splice permissions from incompatible branches or replay revoked sub-grants while hiding unrelated permissions from the verifier.

## Sources

- [SACT: Selective Authorization for Cooperative agenTs (arXiv:2612.48687)](https://arxiv.org/abs/2612.48687)
