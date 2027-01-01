# Minimum Receiver-Local Tag Namespace Size and Interleaved Switching Latency Bounds for Deadlock-Free Temporal Reconfigurable Dataflow Architectures

## Question

Temporal Reconfigurable Dataflow Architectures (RDAs) time-multiplex multiple dataflow instructions onto shared processing elements (PEs) and bounded FIFO channels. Unlike spatial RDAs (which suffer utilization collapse and frequent reconfiguration swaps on large graphs), temporal RDAs must prevent two classic deadlock hazards: (i) bounded FIFOs starving lower-priority instructions, and (ii) shared input channels accumulating unmatched partial operands ("half-match stalls") that block arrival of the matching operand.

In *Ariadne* (arXiv:2612.48541), Kong et al. introduce a temporal RDA that guarantees deadlock-free forward progress via priority demotion on backpressure, tag-aware ingress admission, a receiver-local tag namespace with constant per-PE tag complexity, and non-blocking interleaved instruction switching across tiles. While Ariadne proves deadlock freedom for its specific runtime protocol and fixed tag/FIFO provisioning, the fundamental hardware-theoretic lower bounds on the minimum receiver-local tag namespace size $|\mathcal{T}_{\mathrm{loc}}|$ and minimum bounded FIFO capacity $B$ required to guarantee deadlock-free execution for an arbitrary mapped dynamic dataflow graph $G$ remain uncharacterized.

## Known

Temporal Reconfigurable Dataflow Architectures (RDAs) time-multiplex multiple dataflow instructions onto shared processing elements (PEs) and bounded FIFO channels. Unlike spatial RDAs (which suffer utilization collapse and frequent reconfiguration swaps on large graphs), temporal RDAs must prevent two classic deadlock hazards: (i) bounded FIFOs starving lower-priority instructions, and (ii) shared input channels accumulating unmatched partial operands ("half-match stalls") that block arrival of the matching operand.

In *Ariadne* (arXiv:2612.48541), Kong et al. introduce a temporal RDA that guarantees deadlock-free forward progress via priority demotion on backpressure, tag-aware ingress admission, a receiver-local tag namespace with constant per-PE tag complexity, and non-blocking interleaved instruction switching across tiles. While Ariadne proves deadlock freedom for its specific runtime protocol and fixed tag/FIFO provisioning, the fundamental hardware-theoretic lower bounds on the minimum receiver-local tag namespace size $|\mathcal{T}_{\mathrm{loc}}|$ and minimum bounded FIFO capacity $B$ required to guarantee deadlock-free execution for an arbitrary mapped dynamic dataflow graph $G$ remain uncharacterized.

## Sources

- [Ariadne: An Efficient Deadlock-Free Temporal RDA with Local Tags and Interleaved Switching (arXiv:2612.48541)](https://arxiv.org/abs/2612.48541)
