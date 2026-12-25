# Telek–Feliu conjecture: if the multistationarity-allowing region of a reaction network is connected, is the multistationarity-enabling region connected?

## Question

Let $G$ be a reaction network with $n$ species and reactions $y_i\to y_i'$ ($i=1,\dots,r$), stoichiometric subspace $S=\operatorname{span}\{y_i'-y_i\}$ and mass-action system $\dot x=f_\kappa(x)=\sum_i\kappa_i x^{y_i}(y_i'-y_i)$. Let $W$ be a $d\times n$ matrix whose rows form a basis of $S^\perp$. The multistationarity-allowing region is $\Sigma=\{\kappa\in\mathbb R^r_{>0}: f_\kappa$ has two distinct positive zeros $x_1,x_2$ with $x_1-x_2\in S\}$, and the multistationarity-enabling region is $\widetilde\Sigma=\{(\kappa,c)\in\mathbb R^r_{>0}\times\mathbb R^d: f_\kappa$ has two distinct positive zeros $x_1,x_2$ with $Wx_1=Wx_2=c\}$. If $\Sigma$ is connected, must $\widetilde\Sigma$ be connected?

## Known

McClure and Shiu (arXiv:2303.03960v2) introduce the names multistationarity-allowing ($\Sigma$) and multistationarity-enabling ($\widetilde\Sigma$) region (Definition 4.2), prove that $\widetilde\Sigma$ connected implies $\Sigma$ connected (Corollary 4.5) and that the topology of $\widetilde\Sigma$ does not depend on $W$ (Proposition 4.7), and write in Remark 4.6: "Feliu and Telek conjectured that the following converse of Corollary 4.5 is true [27, §3]: If Σ is connected, then so is Σ̃. All results in this work are consistent with this conjecture." The conjecture is from Telek and Feliu (arXiv:2209.13936, PLoS Comput. Biol. 2023), who give an algorithm that can assert connectedness (inconclusive in some cases); McClure and Shiu note that for the $m$-site sequential distributive phosphorylation cycles $\Sigma$ is known to be connected while connectedness of $\widetilde\Sigma$ is unknown, and verify the conjecture for small networks. Kaihnsa and Wang (arXiv:2607.25456, July 2026) prove that $\Sigma_\kappa$ is connected for cascades of Goldbeter–Koshland loops with $n\ge2$ sites and conjecture (Conjecture 4.3) that for $n=2$ the region $\Sigma_{\kappa,d}$ in the full parameter space (rate constants and total concentrations) is disconnected; that would be a counterexample, so the answer may be "no". Related but distinct site entry: the global attractor conjecture CS-J-CB-0025. arXiv searches (abs: multistationarity with connected, ti: connectedness with multistationarity) and a web search in December 2026 found no proof or confirmed counterexample.

## Sources

- [On the connectedness of multistationarity regions of small reaction networks](https://arxiv.org/abs/2303.03960)
- [Topological descriptors of the parameter region of multistationarity: deciding upon connectivity](https://arxiv.org/abs/2209.13936)
- [Disconnectivity in Multistationarity Regions of Cascade of Goldbeter--Koshland Loops](https://arxiv.org/abs/2607.25456)
