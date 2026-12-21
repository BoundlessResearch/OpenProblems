# Is the semigroup membership problem in the special affine group $\mathrm{SA}(2,\mathbb{Z})$ decidable?

## Question

Let $\mathrm{SA}(2,\mathbb{Z})=\mathrm{SL}(2,\mathbb{Z})\ltimes\mathbb{Z}^2$ be the group of affine transformations of $\mathbb{Z}^2$ whose linear part $\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ has determinant $1$, together with a translation vector $(t_x,t_y)\in\mathbb{Z}^2$, composed as affine maps. The semigroup membership problem asks: given a finite set $G\subseteq\mathrm{SA}(2,\mathbb{Z})$ and a target $M\in\mathrm{SA}(2,\mathbb{Z})$, is $M$ equal to a nonempty product $g_1 g_2\cdots g_k$ of elements of $G$ (repetitions allowed, no inverses)? Is this problem decidable?

## Known

Ruiwen Dong, "The Identity Problem in the special affine group of $\mathbb{Z}^2$" (*Logical Methods in Computer Science* 21(2:21), June 2025; `arXiv:2301.09502v8`), proves that both the Identity Problem and the Group Problem in $\mathrm{SA}(2,\mathbb{Z})$ are decidable (in fact NP-complete), building on the known decidability of the Group Membership problem in $\mathrm{SA}(2,\mathbb{Z})$. However, the Semigroup Membership problem in $\mathrm{SA}(2,\mathbb{Z})$ remains open, with Dong (2025) explicitly identifying semigroup membership in $\mathbb{Z}[\lambda]\rtimes_\lambda\mathbb{Z}$ for a quadratic integer $\lambda$ (`CS-F-LOG-0113`) as a remaining difficult subcase. Related site entries: `CS-F-LOG-0113` ($\mathbb{Z}[\lambda]\rtimes_\lambda\mathbb{Z}$), `CS-F-LOG-0057` (membership in finitely generated semigroups of $\mathrm{GL}(2,\mathbb{Q})$), `CS-F-LOG-0013` (identity problem for $\mathrm{SL}(3,\mathbb{Z})$), and `CS-D-VER-0015` ($2\times 2$ integer matrix mortality). arXiv and web searches in December 2026 found no resolution.

## Sources

- [The Identity Problem in the special affine group of $\mathbb{Z}^2$ (Dong, LMCS 2025 / arXiv:2301.09502v8)](https://arxiv.org/abs/2301.09502)
