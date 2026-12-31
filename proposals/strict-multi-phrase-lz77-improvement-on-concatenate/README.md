# Strict Multi-Phrase LZ77 Improvement on Concatenated Substring Samples

## Question

Under the regular concatenated substring sample model $\mathrm{SCS}(S, m, d)$ with full letter coverage ($n = |S| \ge m \ge 2d > 0$ and $n \equiv m \pmod d$), where $\mathrm{SCS}(S, m, d)$ concatenates the $k = 1 + (n - m)/d$ substrings of length $m$ starting at positions $1, 1+d, 1+2d, \dots, n-m+1$ in $S$, does there exist an instance $(S, m, d)$ for which the size of the greedy self-overlapping LZ77 parsing strictly decreases by at least two phrases after sampling, i.e.,
$$|\mathrm{LZ77}(\mathrm{SCS}(S, m, d))| < |\mathrm{LZ77}(S)| - 1?$$

## Known

From the source abstract (DOI:10.4230/LIPIcs.CPM.2024.9):

> "We consider the problem of compressing a set of substrings sampled from a string and analyzing the size of the compression."


- **Tight upper bound:** Badkobeh, Giuliani, Lipták, and Puglisi (ICTCS 2022) initiated the study of $\mathrm{LZ77}$ compressibility of $\mathrm{SCS}(S, m, d)$ as an idealized model of short-read genome sequencing. Bille, Fuglsang, and Gørtz (CPM 2024) established the tight upper and worst-case lower bound
  $$|\mathrm{LZ77}(\mathrm{SCS}(S, m, d))| \le |\mathrm{LZ77}(S)| + \frac{2(n - m)}{d}.$$
- **One-phrase improvement:** Counterintuitively, even when every letter of $S$ is covered by at least one sample ($n \equiv m \pmod d$ and $m \ge 2d$), $|\mathrm{LZ77}(S)|$ is not a universal lower bound on $|\mathrm{LZ77}(\mathrm{SCS}(S, m, d))|$. Bille, Fuglsang, and Gørtz (CPM 2024, Theorem 3) constructed an infinite family of strings of length $n = 3m - d$ (for $d \ge 2$, $m \ge 2d$, $m \equiv 0 \pmod d$) achieving exact improvement by one phrase:
  $$|\mathrm{LZ77}(\mathrm{SCS}(S, m, d))| = |\mathrm{LZ77}(S)| - 1.$$
- **Open gap:** Whether $-1$ is the sharpest possible decrease under full-coverage regular sampling or whether an instance achieves $|\mathrm{LZ77}(\mathrm{SCS}(S, m, d))| \le |\mathrm{LZ77}(S)| - 2$ remains open (CPM 2024, Section 5, p. 9:12). Notice that the full-coverage hypothesis $n \equiv m \pmod d$ is essential, because otherwise trailing uncovered characters of $S$ vanish from $\mathrm{SCS}(S, m, d)$.

## Sources

- Philip Bille, Christian Mikkelsen Fuglsang, and Inge Li Gørtz, *"Tight Bounds for Compressing Substring Samples"*, 35th Annual Symposium on Combinatorial Pattern Matching (CPM 2024), LIPIcs Vol. 296, pp. 9:1–9:14 (`10.4230/LIPIcs.CPM.2024.9`), Section 1.1 (pp. 9:3–9:4), Theorem 3, and Section 5 (Concluding Remarks, p. 9:12).
