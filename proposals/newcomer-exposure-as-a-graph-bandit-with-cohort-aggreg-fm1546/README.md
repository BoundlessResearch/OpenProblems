# Newcomer Exposure as a Graph Bandit with Cohort-Aggregate Feedback under Sybil Re-Entry and Revocation

## Question

Formulate and determine the minimax regret and Sybil-resistance frontiers for newcomer exposure modeled as an online graph bandit on a dynamic attestation graph $G_t = (V_t, E_t)$ where the learner allocates exploration exposure to newly arriving arms (which may include cheap re-entering Sybils) while receiving only cohort-aggregate feedback (rather than individual arm-level rewards), characterizing when sublinear regret and zero-profit Sybil deterrence are simultaneously achievable.

## Known

In open agent marketplaces where creating a fresh identity costs only a few cents, platforms face a tension between exploring unrated newcomers and revoking fraudulent identities along with their attestation-graph backers. In `arXiv:2612.38047v1`, Choly et al. show on the REP Web attestation graph ($35{,}991$ accounts), $3.4\text{M}$ registered mini-app accounts, $1.23\text{M}$ ERC-8004 agent identities, and LLM-agent market simulations that combining newcomer exploration with backer revocation can amplify returning Sybil rings (from at most $4.4\%$ under either rule alone to $20.8\%$ under both) unless probation bounds newcomer selections relative to entry fees. Crucially, real platforms often observe only aggregated cohort-level outcomes rather than per-identity rewards.

Primary source open-problem quote: > "We pose an open problem: newcomer exposure as a graph bandit with only cohort aggregates as feedback."

## Sources

- [Liquid Reputation for a World of Agents: Newcomer Exploration, Revocation, and the Cost of Re-entry (arXiv:2612.38047)](https://arxiv.org/abs/2612.38047)
