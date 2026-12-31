# Constant-Order Empirical-Entropy Optimal Parsing-Based Dictionary Compression

## Question

For a fixed constant context order $k \ge 1$ (and finite alphabet $\Sigma$ of size $\sigma \ge 2$), does there exist a constant $\lambda \ge 1$ and a parsing-based dictionary compression algorithm (in particular, a **natural parser** in the sense of Gańczorz 2019) that is $\lambda$-optimal with respect to the $k$-th order empirical entropy $H_k(S)$—that is, produces an encoding of size at most
$$\lambda |S| H_k(S) + o\bigl(|S| H_k(S)\bigr)$$
bits on all strings $S \in \Sigma^*$?

## Known

From the source abstract (arXiv:2411.11298):

> "The Burrows-Wheeler transform (BWT) is a reversible transform that converts a string $w$ into another string $\mathsf{BWT}(w)$."


- **Entropy definitions and natural parsers:** For a string $S$ over $\Sigma$ ($|\Sigma| = \sigma$), the $k$-th order empirical entropy is $H_k(S) = -\frac{1}{|S|} \sum_{|v|=k,\, a \in \Sigma} |S|_{va} \log_2 \frac{|S|_{va}}{|S|_v}$, and a parsing $Y_S = y_1 y_2 \cdots y_c$ ($y_i \neq \varepsilon$, concatenation $S$) is a *natural parser* (Gańczorz, CPM 2019, Definition 5) if every phrase $y = w a$ ($|a|=1$) satisfies either $|S|_w > 1$ or $|y| \le \log_\sigma |S|$ and the parsing is encoded in at least $|Y_S| H_0(Y_S)$ bits. Natural parsers capture LZ77, LZ78, Re-Pair, irreducible grammar compressors, and block-entropy succinct text representations.
- **Known negative and positive results:** Context- and BWT-based compressors (e.g., PPM, BW0) achieve $|S| H_k(S) + O(\sigma^k \log \sigma)$ bits, which is $1$-optimal even up to $k = \alpha \log_\sigma |S|$ ($\alpha < 1$). In contrast, Kosaraju and Manzini (1999/2000) proved that LZ77 and a variant of LZ78 are $\lambda$-optimal for $k = 0$ (e.g., LZ77 is $8$-optimal for $k = 0$), whereas LZ78 is not $\lambda$-optimal for any $k \ge 0$ and LZ77 fails $\lambda$-optimality for $k = 1$; they left open whether *any* parsing-based algorithm is $\lambda$-optimal for $k > 0$.
- **Super-constant vs. constant $k$:** Gańczorz (CPM 2019, Theorem 13 / Corollary 14) partially answered Kosaraju–Manzini's question in the negative for large context orders by constructing high-entropy de Bruijn-type strings proving that no natural parser achieves $\beta |S| H_k(S) + o(|S| \log \sigma)$ bits for $k = \alpha \log_\sigma |S|$ ($0 < \alpha < 1$) unless $\beta \ge \frac{1}{1-\alpha}$ (and in general loses $\Omega(|S| k \log \sigma / \log_\sigma |S|)$ bits). However, the constant-$k$ regime ($k \ge 1$ fixed) remains open—both for general parsing-based compressors / natural parsers and even for low-entropy strings and grammar compressors at $k = 0$.
- **Recent literature (2024–2026):** Recent work (`arXiv:2411.11298`, Nov 2024) studies BWT/BBWT repetitiveness relative to dictionary compression measures rather than $\lambda$-optimality of constant-$k$ parsing compressors; the constant-$k$ case remains open.

## Sources

- Michał Gańczorz, *"Entropy Lower Bounds for Dictionary Compression"*, 30th Annual Symposium on Combinatorial Pattern Matching (CPM 2019), LIPIcs Vol. 128, pp. 11:1–11:18 (`10.4230/LIPIcs.CPM.2019.11`), Section 1, Section 3 (Definition 5), and Section 5 (Conclusions and Open Problems, p. 11:13).
- S. Rao Kosaraju and Giovanni Manzini, *"Compression of Low Entropy Strings with Lempel-Ziv Algorithms"*, *SIAM J. Comput.* 29(3):893–911 (1999/2000).
