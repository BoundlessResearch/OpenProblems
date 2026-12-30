# Undecidability of Regularity of the Winning-Position Language for Strongly Terminating String-Rewriting Games

## Question

A *string-rewriting game* $\mathcal{G} = (\Sigma, R)$ consists of a finite nonempty alphabet $\Sigma$ and a finite set of rewrite rules $R \subseteq \Sigma^* \times \Sigma^*$. Two players alternate moves from a starting word $w \in \Sigma^*$; a move from $u$ to $v$ applies a rule $\ell \to r \in R$ at some factor occurrence ($u = p \ell s$ and $v = p r s$). The player who cannot make a move loses, and $\mathrm{Win}(\mathcal{G}) \subseteq \Sigma^*$ denotes the set of winning (first-player-win, $\mathcal{N}$-) positions. The game $\mathcal{G}$ is *strongly terminating* if every rule $\ell \to r \in R$ strictly decreases word length ($|\ell| > |r|$).

**Problem 34 (`arXiv:1902.07011v4`, Section 5.4):** Given a strongly terminating string-rewriting game $\mathcal{G}$, decide whether $\mathrm{Win}(\mathcal{G})$ forms a regular language.

**Conjecture 35 (`arXiv:1902.07011v4`, Section 5.4):** Problem 34 is undecidable.

## Known

- Duchêne, Marsault, Parreau, and Rigo (*Taking-and-merging games as rewrite games*, Discrete Mathematics & Theoretical Computer Science, vol. 22, no. 4, 2020 / `arXiv:1902.07011v4`, Section 5) introduce strongly terminating rewrite games (Definition 29) and show that while every individual position's Grundy value can be computed in worst-case exponential time, global language properties of $\mathrm{Win}(\mathcal{G})$ remain algorithmically intractable.
- In Theorem 32 (`wpwr-unde` in `arXiv:1902.07011v4`, Section 5), the authors prove that given a strongly terminating game $\mathcal{G}$ and a regular language $L$ of starting positions, deciding whether $L \cap \mathrm{Win}(\mathcal{G}) \neq \emptyset$ is undecidable—even when $L$ is restricted to a star-free regular language—by encoding halting runs of a deterministic Turing machine on the empty word.
- Problem 34 drops the auxiliary language $L$ and asks for the decidability of whether $\mathrm{Win}(\mathcal{G})$ itself is regular; Conjecture 35 posits that this problem is also undecidable.
- Recent 2025–2026 literature checks (including Kfoury's 2026 survey *String Rewriting Systems: Brief Introduction and Sample of Open Problems*, `arXiv:2608.19397v2`) reveal no resolution or counterexample to Conjecture 35.

In the primary source ([arXiv:1902.07011](https://arxiv.org/abs/1902.07011)), the authors state verbatim: "We formulate several related open questions in parallel with the famous conjecture of Guy about the periodicity of the Grundy function of octal games."

## Sources

- Eric Duchêne, Victor Marsault, Aline Parreau, and Michel Rigo (2020), *Taking-and-merging games as rewrite games*, Discrete Mathematics & Theoretical Computer Science, vol. 22, no. 4, dmtcs:5200 ([arXiv:1902.07011v4](https://arxiv.org/abs/1902.07011)), Section 5.4 (Problem 34 and Conjecture 35).
- Assaf Kfoury (2026), *String Rewriting Systems: Brief Introduction and Sample of Open Problems* ([arXiv:2608.19397v2](https://arxiv.org/abs/2608.19397)).
