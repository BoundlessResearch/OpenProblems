# Is there a universally truthful randomized single-item auction whose welfare-approximation factor depends only on $c$ under $c$-single-crossing interdependent values?

## Question

There are $n$ bidders competing for one item. Each bidder $i$ receives a signal from a finite alphabet of size $k$, and bidder $i$'s value $v_i(s)$ is a monotone nonnegative function of the whole signal profile $s$ (interdependent values). The instance is $c$-single-crossing ($c\ge1$) if raising bidder $i$'s signal raises $v_i$ by at least $1/c$ times the resulting increase in any other bidder's value. A randomized mechanism is universally truthful if it is a lottery over deterministic mechanisms each of which is ex-post individually rational and ex-post incentive compatible. Question: for every $c\ge1$, is there a factor $\alpha(c)$ depending only on $c$ (independent of $n$ and $k$) such that every $c$-single-crossing instance admits a universally truthful randomized mechanism whose expected social welfare is at least $\mathrm{OPT}/\alpha(c)$, where $\mathrm{OPT}=\max_i v_i(s)$ is the optimal single-item welfare?

## Known

The question is posed as open by Michal Feldman (arXiv:2612.01633, 1 December 2026), stated verbatim: "Whether a randomized mechanism can guarantee a factor depending only on c for arbitrary numbers of bidders and signal levels remains open." Earlier work (Eden, Feldman, Fiat, Goldner and others, 2018) gives a $2c$-approximation for the special case of concave $c$-single-crossing valuations; the general case, and in particular a bound independent of the number of bidders $n$ and the signal-alphabet size $k$ for arbitrary $c$-single-crossing values, is the open target. Searches of arXiv and the web in December 2026 found no resolution. Related site entry: CS-J-MECH-0005 (the submodular-over-signals welfare/revenue line) is related but distinct — it concerns a different structural assumption and objective, whereas this question is universally-truthful welfare approximation under single crossing.

## Sources

- [When Your Signal Matters to a Rival: Truthful Auctions with Interdependent Values](https://arxiv.org/abs/2612.01633)
