# Sub-Automaton Time Complexity for Missing Value Replacement in Strings Avoiding Forbidden Patterns

## Question

Determine whether the MVRS problem can be solved in time strictly faster than $\mathcal{O}(|u| + |v| + \|S\| \cdot |\Sigma|)$ on general (non-constant) integer alphabets -- for example, in $\tilde{\mathcal{O}}(|u| + |v| + \|S\|)$ time independent of the multiplicative $|\Sigma|$ factor -- by designing an implicit or suffix-tree/succinct-index technique that avoids explicit construction of the $\Theta(\|S\| \cdot |\Sigma|)$-edge forbidden-word DFA, or prove a matching conditional lower bound showing that the $\Theta(\|S\| \cdot |\Sigma|)$ term cannot be improved in the worst case.

## Known

Let $\Sigma = [1, |\Sigma|]$ be an integer alphabet of size polynomial in the input size (in the word RAM model with word size $w = \Theta(\log n)$). In the **Missing Value Replacement in Strings (MVRS)** problem, the input consists of two context strings $u, v \in \Sigma^{*}$ and a finite set $S \subset \Sigma^{*}$ of forbidden patterns of total length $\|S\| = \sum_{s \in S} |s|$. The output is a shortest string $x \in \Sigma^{*}$ such that $u$ is a prefix of $x$, $v$ is a suffix of $x$, and no $s \in S$ occurs as a substring of $x$ (or `FAIL` if no such $x$ exists). Replacing a missing symbol $\#$ in $u\#v$ by a shortest forbidden-pattern-free string $x$ minimizes the number of inserted symbols and the $k$-gram distance, and in the fixed-length case ($S = S_{k} \subset \Sigma^{k}$) reduces to finding a shortest path avoiding forbidden edges $S_{k}$ in the complete de Bruijn graph $G_{k}$ of order $k$ over $\Sigma$ without materializing its $\Theta(|\Sigma|^{k})$ edges.

After alphabet reduction to $|\Sigma| \le |u| + |v| + \|S\| + 1$ and anti-factorial pruning of $S$ via generalized suffix trees, Bernardini et al. construct the Crochemore-Mignosi-Restivo complete DFA $G(D, E)$ over the set $D$ of $S$-dangerous strings (the empty string $\varepsilon$ and all proper prefixes of strings in $S$), mark source and sink nodes in $\mathcal{O}(|u| + |v| + \|S\|)$ time using a generalized suffix tree of $S \cup \{v\}$, handle suffix/prefix overlaps of $u$ and $v$ in $\mathcal{O}(|u| + |v|)$ time, and run breadth-first search on $G(D, E)$ to solve MVRS in $\mathcal{O}(|u| + |v| + \|S\| \cdot |\Sigma|)$ time and space (Theorem 1). They further prove (Lemma 1) that $G(D, E)$ has $\Omega(\|S\|)$ states and $\Theta(\|S\| \cdot |\Sigma|)$ edges in the worst case (e.g., when $S = \{ww : w \in \Sigma^{k}\}$), so any algorithm that explicitly builds the complete forbidden-word DFA hits an inherent $\Omega(\|S\| \cdot |\Sigma|)$ barrier on non-constant alphabets. Applied iteratively to $d \le |w|$ missing symbols, this yields an $\mathcal{O}(|w| + d \cdot k |S_{k}| \cdot |\Sigma|)$-time algorithm for the Shortest Fully-Sanitized String (SFSS) problem (Theorem 3).

Primary source open-problem quote: > "The main open question is: Can the MVRS problem be solved faster than $\mathcal{O}(|u|+|v|+||S||\cdot|\Sigma|)$ time? One should perhaps design a fundamentally different technique that avoids the DFA construction, because, as we have shown, the latter has $\Omega(||S||)$ states and $\Omega(||S||\cdot|\Sigma|)$ edges."

## Sources

- [Missing Value Replacement in Strings and Applications (arXiv:2612.39154)](https://arxiv.org/abs/2612.39154)
