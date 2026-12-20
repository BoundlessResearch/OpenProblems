# Is the optimal metric distortion of randomized ordinal one-sided matching polylogarithmic in $n$?

## Question

$n$ agents and $n$ items lie in a common (pseudo)metric space. A randomized ordinal mechanism sees only each agent's ranking of the items by distance and outputs a random perfect matching. Its distortion is the supremum, over instances, of the ratio between its expected total agent–item distance and the minimum total distance of a perfect matching. Is there a randomized ordinal mechanism with distortion $O(\log^{k} n)$ for some constant $k$?

## Known

Anari, Charikar and Ramakrishnan proved an $\Omega(\log n)$ lower bound for all ordinal mechanisms. Charikar, Haqi, Hastings, Huang and Ramakrishnan (Sublinear Metric Distortion for Matching, arXiv:2611.05777, November 2026) give the first sublinear upper bound $O(n^{\log_4 3})$ and write: "Closing this gap has been a stubborn challenge [10, Open Problem 2] that Filos-Ratsikas, Gkatzelis, Latifian, Rewinski, and Voudouris [40] call 'quite possibly one of the most challenging open questions in the distortion literature.'"; their Section 8 restates the problem as closing "the gap between $\Omega(\log n)$ and $O(n^{\log_4 3})$". The source asks to determine the optimal distortion; this entry poses one side of that question, whether it is polylogarithmic. A positive answer settles the order up to polylogarithmic factors; a polynomial lower bound would refute it. As the source notes, Haqi and Oveis Gharan resolved the thin matching conjecture up to polylogarithmic factors, so randomized mechanisms can be made deterministic with little loss in distortion. Related entry: optimal distortion of randomized metric voting (CS-J-MECH-0049). arXiv searches (titles with distortion and matching; abstracts with "metric distortion" and one-sided) and a web search in December 2026 found no polylogarithmic mechanism or polynomial lower bound.

## Sources

- [Sublinear Metric Distortion for Matching](https://arxiv.org/abs/2611.05777)
