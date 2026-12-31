# Decidability of Regular Language Closure under Maximal and Minimal Site-Directed Insertion

## Question

For strings $x, y \in \Sigma^*$, *site-directed insertion* (SDI) inserts $y = uzv$ into $x = x_1 u v x_2$ (with $u \neq \varepsilon$, $v \neq \varepsilon$) to produce $x_1 u z v x_2$. In *maximal site-directed insertion* ($x \stackrel{\mathrm{max\text{-}sdi}}{\longleftarrow} y$), the insertion guide $(u, v)$ cannot be extended into $x_1$ or $x_2$ at that occurrence in $x$; in *minimal site-directed insertion* ($x \stackrel{\mathrm{min\text{-}sdi}}{\longleftarrow} y$), $u$ and $v$ must be unbordered nonempty strings. Both operations extend to languages via $L_1 \odot L_2 = \bigcup_{x \in L_1,\, y \in L_2} (x \odot y)$.

**Open Problem (`arXiv:1804.11017v1`, Section 1 and Section 6, Problem 1):** Is there an algorithm that, given a regular language $L$, decides whether $L \stackrel{\mathrm{max\text{-}sdi}}{\longleftarrow} L \subseteq L$ (closure under maximal SDI), and respectively whether $L \stackrel{\mathrm{min\text{-}sdi}}{\longleftarrow} L \subseteq L$ (closure under minimal SDI)?

## Known

From the source abstract (arXiv:1804.11017):

> "Site-directed insertion is an overlapping insertion operation that can be viewed as analogous to the overlap assembly or chop operations that concatenate strings by overlapping a suffix and a prefix of the argument strings."


- Regular languages are closed under plain site-directed insertion, whereas they are *not* closed under $\mathrm{max\text{-}sdi}$ or $\mathrm{min\text{-}sdi}$ even when restricted to regular inputs (Cho, Han, Salomaa, and Smith, `arXiv:1804.11017v1` / *Theor. Comput. Sci.* 798:40–51, 2019).
- Using semantic shuffle and deletion along trajectories, linear one-variable language equations $X \stackrel{\mathrm{sdi}}{\longleftarrow} L = R$ and $L \stackrel{\mathrm{sdi}}{\longleftarrow} X = R$ over regular constants are decidable.
- For the related *alphabetic* site-directed insertion ($|u| = |v| = 1$), closure of regular languages is decidable via finite-state transductions, and its nondeterministic state complexity is tight; however, trajectory-based regularity preservation fails for general $\mathrm{max\text{-}sdi}$ and $\mathrm{min\text{-}sdi}$, leaving closure decidability for both variants open.

## Sources

- Da-Jung Cho, Yo-Sub Han, Kai Salomaa, and Taylor J. Smith, "Site-Directed Insertion: Decision Problems, Maximality and Minimality", [arXiv:1804.11017v1](https://arxiv.org/abs/1804.11017), Apr 2018 (extended in *Theoretical Computer Science* 798:40–51, Dec 2019), Section 4 and Section 6.
