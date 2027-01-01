# Cross-Node Transfer of Step-Time Laws and Adaptive Replication Margins for Wide Expert Parallelism in Mixture-of-Experts Serving

## Question

Establish a provable cross-node transfer law predicting MoE layer step time $T_{\mathrm{step}}(P, R, \mathcal{D})$ from single-node calibration routing statistics and inter-node collective communication parameters (bandwidth, latency, all-to-all skew), together with distribution-shift-resilient adaptive replication margins (replacing fixed margins that fail on skewed workloads such as code prompts) that bound worst-rank straggler latency across unseen prompt corpora and multi-node clusters.

## Known

Wide expert parallelism (EP) in Mixture-of-Experts (MoE) LLM serving distributes $E$ experts across $P$ GPU ranks, where every synchronous layer step stalls on the busiest rank's compute and communication latency. In `arXiv:2612.28236v1`, Lu et al. introduce RouteSizer to predict the excess load of the busiest rank and the number of distinct experts touched per rank from calibration routing statistics, validating the occupancy law on Qwen3-30B-A3B, OLMoE-1B-7B, and gpt-oss-20b across three corpora and an inference engine. However, cross-corpus calibration held within the frozen band on only $3$ of $18$ ordered corpus pairs, a fixed replication margin failed on code prompts for two of the three models, and the step-time law's transfer across multi-node interconnect topologies remains unestablished.

Primary source open-problem quote: > "A fixed replication margin failed on code prompts for two of the three models, and the cross-node transfer of the step-time law remains open; a ledger reports every criterion with its outcome, including failures."

## Sources

- [RouteSizer: Sizing Wide Expert Parallelism from Routing Statistics in Mixture-of-Experts Inference (arXiv:2612.28236)](https://arxiv.org/abs/2612.28236)
