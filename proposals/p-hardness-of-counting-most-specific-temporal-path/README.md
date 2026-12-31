# #P-Hardness of Counting Most Specific Temporal Path Separators under Bounded Example Counts

## Question

Does some version of Theorem 22 in Jung, Ryzhikov, Wolter, and Zakharyaschev (2024) hold for counting **most specific** separators in $\mathcal{Q}_p[\bigcirc\Diamond]$ or $\mathcal{Q}_p[\Diamond]$?

Specifically, do there exist fixed constants $c_+, c_- \ge 1$ such that counting $|\mathrm{mss}(E, \mathcal{Q})|$ (the number of non-equivalent $\models$-minimal separating queries in $\mathcal{Q}$ evaluated strictly at timestamp $0$ over $(\mathbb{N}, <)$) is $\#\mathrm{P}$-hard under polynomial-time Turing reductions for example sets $E = (E^+, E^-)$ satisfying $|E^+| \le c_+$ and $|E^-| \le c_-$, where $\mathcal{Q}$ is either $\mathcal{Q}_p[\bigcirc\Diamond]$ (temporal path queries with conjunction, next $\bigcirc$, and strict eventually $\Diamond$) or $\mathcal{Q}_p[\Diamond]$ (path queries without $\bigcirc$)?

## Known

From the source abstract (arXiv:2405.03511):

> "The separation problem for a class Q of database queries is to find a query in Q that distinguishes between a given set of `positive&#39; and `negative&#39; data examples."


- Jung, Ryzhikov, Wolter, and Zakharyaschev (IJCAI 2024 / arXiv:2405.03511v2, Theorem 21) prove that counting most specific and most general separators is $\#\mathrm{P}$-complete in $\mathcal{Q}_p[\bigcirc\Diamond]$, $\mathcal{Q}_p[\Diamond]$, and $\mathcal{Q}_{\mathrm{in}}$ (and for most general separators in $\mathcal{Q}[\Diamond]$) when the numbers of positive and negative examples $|E^+|$ and $|E^-|$ are unbounded.
- Theorem 22 (`lem:consnew+`) shows that counting **most general** separators $|\mathrm{mgs}(E, \mathcal{Q})|$ remains $\#\mathrm{P}$-hard even when $|E^+| = 2$ and $|E^-| = 1$ for any class $\mathcal{Q} = \mathcal{Q}[\Diamond]$ or $\mathcal{Q} \subseteq \mathcal{Q}_p[\bigcirc\Diamond]$ containing all $\Diamond \rho$.
- In contrast, Theorem 22 fails for counting **most specific** separators in interval path queries $\mathcal{Q}_{\mathrm{in}}$, which is solvable in $\mathrm{PTime}$ whenever $|E^+|$ is bounded. Whether bounded-example $\#\mathrm{P}$-hardness holds for counting $\mathrm{mss}(E, \mathcal{Q}_p[\bigcirc\Diamond])$ or $\mathrm{mss}(E, \mathcal{Q}_p[\Diamond])$ remains open.

## Sources

- **Primary source:** Jean Christoph Jung, Vladislav Ryzhikov, Frank Wolter, and Michael Zakharyaschev, *Extremal Separation Problems for Temporal Instance Queries*, IJCAI 2024 (pp. 3448–3456) / arXiv:2405.03511v2, Section 6 ([arXiv:2405.03511](https://arxiv.org/abs/2405.03511)).
