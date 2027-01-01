# Succinct Selective-Disclosure Proof Size Lower Bounds and Lineage Soundness for DAG-Structured Cooperative Agent Authorization Under Offline Attenuation and Granular Revocation

## Question

Autonomous multi-agent protocols (such as MCP and A2A) require authorization tokens that evolve offline as agents delegate and attenuate permissions using runtime-discovered values, without contacting an online Authorization Server (AS) at every hop. In *SACT* (arXiv:2612.48687), Marques et al. separate authenticated linear state derivation from selective disclosure of committed permissions, reducing presentation size at 128 root permissions to 2.8 kB (vs. 9.6 kB for Biscuit and 10.0 kB for flat Delegate SD-JWT) and cutting multi-state evidence by roughly 90% at depth 9. However, SACT restricts derivations to linear chains, observes a crossover where disclosing many entries causes selective presentation size to exceed complete presentation size (74.4 kB vs. 31.5 kB at 128 disclosed entries), and leaves non-linear authorization structures (DAGs, fan-in merges / conjunctive multi-agent approvals) and fine-grained per-permission revocation open.

When cooperative agents form a general directed acyclic graph (DAG) of delegations -- for example, Agent C combining attenuated capabilities from both Agent A and Agent B, or intersecting policies across parallel sub-agent branches -- an adversary could attempt to splice permissions from incompatible branches or replay revoked sub-grants while hiding unrelated permissions from the verifier.

## Known

Autonomous multi-agent protocols (such as MCP and A2A) require authorization tokens that evolve offline as agents delegate and attenuate permissions using runtime-discovered values, without contacting an online Authorization Server (AS) at every hop. In *SACT* (arXiv:2612.48687), Marques et al. separate authenticated linear state derivation from selective disclosure of committed permissions, reducing presentation size at 128 root permissions to 2.8 kB (vs. 9.6 kB for Biscuit and 10.0 kB for flat Delegate SD-JWT) and cutting multi-state evidence by roughly 90% at depth 9. However, SACT restricts derivations to linear chains, observes a crossover where disclosing many entries causes selective presentation size to exceed complete presentation size (74.4 kB vs. 31.5 kB at 128 disclosed entries), and leaves non-linear authorization structures (DAGs, fan-in merges / conjunctive multi-agent approvals) and fine-grained per-permission revocation open.

When cooperative agents form a general directed acyclic graph (DAG) of delegations -- for example, Agent C combining attenuated capabilities from both Agent A and Agent B, or intersecting policies across parallel sub-agent branches -- an adversary could attempt to splice permissions from incompatible branches or replay revoked sub-grants while hiding unrelated permissions from the verifier.

## Sources

- [SACT: Selective Authorization for Cooperative agenTs (arXiv:2612.48687)](https://arxiv.org/abs/2612.48687)
