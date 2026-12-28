# Is the undirected repetition threshold $\mathrm{URT}(k)=(k-1)/(k-2)$ for every alphabet size $k\ge 4$?

## Question

For a rational $1<r\le 2$, an undirected $r$-power is a word $xyx'$ with $x$ nonempty, $x'\in\{x,x^{R}\}$ ($x^{R}$ the reversal of $x$) and $|xyx'|/|xy|=r$. The undirected repetition threshold $\mathrm{URT}(k)$ is the infimum of the set of rationals $r$ such that undirected $r$-powers are avoidable on $k$ letters (i.e. some infinite $k$-ary word contains no undirected $r'$-power factor with $r'>r$). Is $\mathrm{URT}(k)=(k-1)/(k-2)$ for every $k\ge 4$? Equivalently, given that $\mathrm{URT}(k)\ge(k-1)/(k-2)$ is known, does there exist, for every $k\ge 4$ and every rational $r>(k-1)/(k-2)$, an infinite word over $k$ letters avoiding all undirected $r$-powers? (That is, the infinite word avoids all undirected $r'$-powers with $r'\ge r$.)

## Known

James D. Currie and Lucas Mol ("The undirected repetition threshold", arXiv:1904.10029, WORDS 2019) introduce $\mathrm{URT}(k)$ and state the open problem verbatim in the abstract: "We conjecture that $\mathrm{URT}(k)=\tfrac{k-1}{k-2}$ for all $k\ge 4$, and we confirm this conjecture for $k\in\{4,8,12\}$." They also prove $\mathrm{URT}(3)=\tfrac{7}{4}$ and the lower bound $\mathrm{URT}(k)\ge\tfrac{k-1}{k-2}$ for all $k\ge 4$. The lower bound holds for every $k$; only the matching upper bound (the construction of an avoiding word for each exponent above the threshold) is open in general, and it is the direction formalised here. The authors' extended follow-up ("The undirected repetition threshold and undirected pattern avoidance", arXiv:2006.07474, in Theoretical Computer Science 866 (2021), 56–69) confirms the conjectured equality for $k\in\{4,5,\ldots,21\}$ but leaves the general case open. The paper is by Currie and Mol only. arXiv title and abstract searches and a web search in December 2026 found no proof for all $k$.

## Sources

- [The undirected repetition threshold](https://arxiv.org/abs/1904.10029)
- [The undirected repetition threshold and undirected pattern avoidance](https://arxiv.org/abs/2006.07474)
