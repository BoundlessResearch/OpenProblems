# Polynomial-Time Joint Peak-KV-Memory and Re-Prefill-Token Optimal Span Lifetime Scheduling in SpanIR

## Question

Resolve the open problem **Polynomial-Time Joint Peak-KV-Memory and Re-Prefill-Token Optimal Span Lifetime Scheduling in SpanIR** in Compilers and LLM Systems — Position-Independent KV Cache Compilation. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch753D4D6.Domain4.SE2185_OptimalSpanIRKVCacheSchedulePolyTime` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2185` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Leonardo Hernandez Cano, Jacob LoRocco, Hendrik Strobelt, Armando Solar-Lezama, Nathan Fulton (2026-12-17), arXiv:2612.28635v1 [cs.PL], A Compiler for Position-independent KV Cache Reuse (https://arxiv.org/abs/2612.28635) in Compilers and LLM Systems — Position-Independent KV Cache Compilation.

Background from the primary source abstract: We provide a programming languages foundation for writing and mechanically optimizing programs that call Language Models (LMs) capable of position-independent caching. The conventional mechanism to improve efficiency in programs that call LMs is the prefix KV cache. This was particularly effective and easy to exploit in early programs that use LMs, because they often followed the 'chatbot' pattern, where a user and a LM take turns extending a growing prefix. However, prefix KV caching is fundamentally limited in modern LM workloads, which exhibit more complex data dependencies. As a response, there is increasing research into generalizing pre

Verbatim excerpt from the primary source abstract: "When optimizing for latency, its effect is neutral, at 0.96 times the latency of the programs as written."

## Sources

- [A Compiler for Position-independent KV Cache Reuse (arXiv:2612.28635)](https://arxiv.org/abs/2612.28635)
