# Exact Minimum Density of Identifying Codes in the Infinite Hexagonal Grid

## Question

Let $G = (V, E)$ be the infinite hexagonal grid (the $3$-regular Archimedean tiling $6^3$, where three regular hexagons meet at every vertex). An *identifying code* (idcode) of $G$ is a dominating set $C \subseteq V$ whose closed-neighborhood intersections $N[v] \cap C$ are pairwise distinct and nonempty for all $v \in V$ (where $N[v] = \{u \in V : d_G(u, v) \le 1\}$).

For any vertex $w \in V$ and integer radius $r \ge 0$, let $N_r[w] = \{u \in V : d_G(u, w) \le r\}$ be the closed graph ball of radius $r$ centered at $w$. As defined in Rudini M. Sampaio (`arXiv:2610.32192v4`, Section 2), the *density* of $C$ relative to $w$ and the overall *density* of $C$ are
$$d_w(C) = \limsup_{r \to \infty} \frac{|C \cap N_r[w]|}{|N_r[w]|}, \qquad d(C) = \inf_{w \in V} d_w(C).$$

What is the exact minimum density $d^*(6^3) = \inf \{ d(C) : C \text{ is an identifying code of } 6^3 \}$ of an identifying code in the infinite hexagonal grid?

## Known

- Among the three regular Euclidean tilings (which form the regular members of the eleven Archimedean grids), the exact minimum density of an identifying code is known to be $1/4$ for the triangular grid ($3^6$) and $7/20$ for the square grid ($4^4$), whereas the hexagonal grid ($6^3$) remains open.
- **Lower bound ($5/12$):** Cukierman and Yu (2013) proved that every identifying code in the infinite hexagonal grid has density at least $5/12 \approx 0.416667$, improving earlier discharging bounds.
- **Upper bound ($53/126$):** Salo and Törmä (2024) constructed an explicit periodic identifying code of density $53/126 \approx 0.420635$, narrowing the gap to $[5/12, 53/126]$. No conjectured exact value within $[5/12, 53/126]$ has been established.
- **Recent progress on Archimedean grids:** Sampaio (`arXiv:2610.32192v4`, November 2026) resolved the exact minimum density for five of the remaining non-regular Archimedean grids via the discharging method ($2/3$ for truncated hexagonal $3.12^2$, $3/7$ for truncated square $4.8^2$, and $1/3$ for trihexagonal/kagome $3.6.3.6$, elongated triangular $3^3.4^2$, and snub hexagonal $3^4.6$) and bounded three others, while noting that the hexagonal grid ($6^3$) minimum density remains open between $5/12$ and $53/126$.

From the abstract of arXiv:2610.32192: "It is known to be $1/4$ for the triangular grid and $7/20$ for the square grid, whereas for the hexagonal grid the problem is still open, between $5/12$ and $53/126$."

## Sources

- Rudini M. Sampaio, *Identifying codes of Archimedean grids*, [arXiv:2610.32192](https://arxiv.org/abs/2610.32192) (v4, November 2026; also citing Cukierman and Yu 2013 for the $5/12$ lower bound and Salo and Törmä 2024 for the $53/126$ upper bound).
