# Exact Collision-Free Source-Port Reservation and Tail-Latency Bounds for Disaggregated LLM KV-Cache Transfers Over Stateless ECMP Fabrics

## Question

Motivated by ARK (Lin et al., ACM SIGCOMM 2026, arXiv:2610.41160v1), which coordinates sender source ports so stateless ECMP switch hashes map concurrent disaggregated LLM prefill-to-decode KV-cache elephant flows onto disjoint spine links without switch modifications or receiver packet reordering (cutting mean and P95 flow completion time by up to 27.3 percent and 34.0 percent and mean TTFT by up to 12.9 percent), model a Clos datacenter fabric with $S$ spine switches, $L$ leaf switches, pairwise unknown-seed CRC/hash ECMP tables, and asynchronous distributed KV-cache arrivals of heterogeneous layer sizes. Characterize the minimum coordination message complexity and probe budget needed to guarantee zero-collision (or $(1 + \varepsilon)$-competitive) spine-link load balancing under stale reservation state and dynamic link failures, and prove tight P99 flow-completion-time and TTFT tail bounds comparing port-pinned single-path reservation against packet-spraying schemes with bounded reorder buffers.

## Known

Disaggregated prefill-decode serving has made KV-cache transfer a primary network bottleneck for large-scale LLM inference clusters, making collision-free scheduling over commodity ECMP fabrics critical for predictable tail latency.

## Sources

- [ARK: Avoiding Routing Collisions for KV Cache Transfer in Disaggregated LLM Inference (arXiv:2610.41160)](https://arxiv.org/abs/2610.41160)
