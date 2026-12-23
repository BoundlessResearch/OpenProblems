# Is parameterized state reachability under TSO decidable with a single leader process?

## Question

Processes are finite-state machines with instructions $\mathrm{rd}(x,d)$, $\mathrm{wr}(x,d)$, skip and memory fence over finitely many shared variables with finite data domain, executing under TSO: each process has an unbounded FIFO store buffer, writes are enqueued and flushed to memory nondeterministically in order, a read returns the latest pending own write to the variable if there is one and the memory value otherwise, and a fence requires an empty own buffer. Given a leader description, a contributor description and a target control state, is it decidable whether for some $n\ge1$ the system of one leader and $n$ contributor copies has a TSO run from the initial configuration reaching the target state?

## Known

Abdulla, Atig, Furbach, Godbole, Hendi, Krishna and Spengler, "Parameterized Verification under TSO with Data Types" (TACAS 2023; arXiv:2302.02163v3), Conclusion, quoted verbatim: "It is also interesting to re-consider the problem under the assumption of having distinguished processes (so-called leader processes). Adding leaders is known to make the parameterized verification problem harder. The complexity/decidability of parameterized verification under TSO with a single leader is open, even when the processes are finite-state." Without a leader, the finite-state problem is PSPACE-complete (Abdulla, Atig and Rezvan, POPL 2020; recovered in the TACAS paper with an empty data type), and the TACAS paper reduces the problem with abstract data types to register machines over the data type. arXiv queries (TSO with parameterized and leader; ti:"total store order" with parameterized) and a web search in December 2026 found no resolution.

## Sources

- [Parameterized Verification under TSO with Data Types](https://arxiv.org/abs/2302.02163)
