# Automaticity of the Field of Real Numbers under Automata on Infinite Ordinal Words

## Question

For an ordinal $\alpha$, a Büchi/Muller $(\alpha)$-automaton reads words of length $\alpha$ using ordinary transition rules at successor positions and limit transitions determined by the set of cofinally visited states at limit ordinals $\beta \le \alpha$. A relational structure $\mathfrak{A}$ is *infinite-word $\alpha$-automatic* if its domain and relations can be represented (modulo an automaton-recognizable congruence) by synchronous tuples of full infinite $\alpha$-words $w : \alpha \to \Sigma$ (without a finite-support restriction) accepted by $(\alpha)$-automata.

**Open Problem (`arXiv:1410.5197v1`, Section 1):** Does there exist an ordinal $\alpha \ge \omega^2$ such that the field of real numbers $\mathfrak{R} = (\mathbb{R}, +, \cdot, 0, 1)$ is automatic with respect to automata that accept infinite $\alpha$-words?

## Known

- For finite words and finite trees, $(\mathbb{R}, +, \cdot, 0, 1)$ cannot be automatic by cardinality alone; for infinite $\omega$-words ($\alpha = \omega$), Zaid et al. (2014) proved that no infinite integral domain (and in particular $(\mathbb{R}, +, \cdot, 0, 1)$) is $\omega$-automatic.
- For *finite-support* $\alpha$-words ($\Sigma^{(\alpha)}$, having finitely many non-blank symbols), Kartzow (`arXiv:1410.5197v1`) lifted Delhommé's relative-growth-rate technique to prove that the random graph is not $\alpha$-automatic for any $\alpha$ and no infinite integral domain is $\alpha$-automatic for any $\alpha < \omega_1 + \omega^\omega$ (covering all countable $\alpha$ as well as uncountable ordinals below $\omega_1 + \omega^\omega$).
- By Finkel (2012), infinite-word $\omega^n$-automatic structures ($n \ge 2$) embed into $\omega$-tree-automatic structures (Muller/Rabin tree automata), for which representability of $(\mathbb{R}, +, \cdot, 0, 1)$ also remains open.

In the primary source ([arXiv:1410.5197](https://arxiv.org/abs/1410.5197)), the authors state verbatim: "Recently, Schlicht and Stephan lifted the notion of automatic-structures to the notion of (finite-word) ordinal-automatic structures."

## Sources

- Alexander Kartzow, "The field of the Reals and the Random Graph are not Finite-Word Ordinal-Automatic", [arXiv:1410.5197v1](https://arxiv.org/abs/1410.5197), Oct 2014, Sections 1 and 2.
