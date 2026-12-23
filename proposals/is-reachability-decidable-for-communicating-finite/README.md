# Is reachability decidable for communicating finite-state machines with the rational channel property?

## Question

A CFSM protocol consists of a finite directed communication graph, a finite-state machine at each node (with a home state) and an unbounded perfect FIFO channel on each edge; a machine may send a message on a channel leaving its node or receive the first message of a channel entering its node. The protocol has the rational channel property if, for every composite control state $S$, the set of channel contents $C$ with $(S,C)$ reachable from the initial global state (home states, empty channels) is a rational relation of $\prod_\xi M_\xi^*$. Is there an algorithm that, given a protocol with the rational channel property and a global state, decides whether the global state is reachable?

## Known

Pachl, "Reachability problems for communicating finite state machines" (University of Waterloo Research Report CS-82-12, "1982-05"; arXiv:cs/0306121v2, "2012-03-20"). Abstract, quoted verbatim: "Although simple reachability problems are undecidable for general protocols with unbounded channels, they are decidable for the protocols with the recognizable channel property. The decidability question is open for the protocols with the rational channel property." Section 11: "The key open question is whether reachability problems are algorithmically decidable for protocols with the rational channel property. The problem is answered in the affirmative for cyclic protocols in section 8, and for several other simple communication graphs in section 10." (Definition 8.2 defines the property; for cyclic protocols the rational and recognizable channel properties coincide, Theorem 8.3.) Later work on decidable subclasses of communicating automata, e.g. Bollig, Finkel and Suresh (arXiv:2105.06723) on input-bounded systems, does not address the rational channel property. Related site entry: CS-D-VER-0055 (synchronisability under mailbox semantics, a different question). arXiv queries ("rational channel", ti:"communicating finite state machines" with reachability) and a web search in December 2026 found no resolution.

## Sources

- [Reachability problems for communicating finite state machines](https://arxiv.org/abs/cs/0306121)
