# Tightness of the Logarithmic Description-Complexity Penalty for Plain Analytic Expression Trees Approximating Lipschitz Functions

## Question

Let $\mathcal{E}$ be the formal language of plain finite expression trees built over the operator basis $\{+, -, \times, \div, \exp\}$ with input variables $x_1, \dots, x_d$ and rational constants (excluding DAG sharing or repetition constructs), and let $\mathrm{dc}(f)$ denote the binary description length of an expression tree $f \in \mathcal{E}$. For uniform approximation within error $\Delta \in (0, 1/2)$ of arbitrary $L$-Lipschitz functions $F : [0,1]^d \to [0,1]$, Vozmishchev (arXiv:2610.14893v1) proves the optimal worst-case description complexity $\Theta_d((L/\Delta)^d + \lg(1/\Delta + 2))$ when a single repetition construct is permitted, whereas plain expression trees in $\mathcal{E}$ currently incur an extra multiplicative logarithmic factor in the upper bound. Determine whether this additional logarithmic factor is necessary for plain expression trees: either prove a matching super-linear lower bound separating plain expression trees from repetition-augmented expressions over $\{+, -, \times, \div, \exp\}$, or construct a plain-tree approximation scheme achieving $O_d((L/\Delta)^d + \lg(1/\Delta + 2))$ bits.

## Known

Symbolic regression, program synthesis, and formal expression languages rely on tight links between syntactic tree length and analytic approximation power. Vozmishchev (arXiv:2610.14893v1, Oct 2026) establishes tight binary description-complexity bounds for Lipschitz approximation with a repetition construct, leaving open whether plain expression trees strictly require the extra logarithmic factor.

As stated in the primary source: "Without the repetition construct the upper bounds carry an additional logarithmic factor, whose necessity for plain expression trees is left open."

## Sources

- [Description Complexity Bounds for Analytic Approximations of Lipschitz Functions (arXiv:2610.14893)](https://arxiv.org/abs/2610.14893)
