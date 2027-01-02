# Can antipodal MaxSim on the two-sphere admit uniformly accurate inner products with polylogarithmic sparsity on both sides?

## Question

For a unit query vector $x$ in three real dimensions and a two-token document consisting of $y$ and $-y$ with $y$ also unit, MaxSim is $|\langle x,y\rangle|$.

Do there exist absolute constants $C,c>0$ such that for every $0<\varepsilon<1/4$ there are a finite integer $M$ and two maps $F,G:S^2\to\mathbb R^M$ satisfying

$$
\sup_{x,y\in S^2}\left|\langle F(x),G(y)\rangle-|\langle x,y\rangle|\right|\leq\varepsilon
$$

and

$$
\max\left\{\sup_{x\in S^2}\|F(x)\|_0,\sup_{y\in S^2}\|G(y)\|_0\right\}
\leq C(1+\log(1/\varepsilon))^c ?
$$

Here $S^2$ is the Euclidean unit sphere in $\mathbb R^3$ and the zero pseudo-norm counts nonzero coordinates. The maps can be different, discontinuous and signed, with unrestricted coefficient magnitudes. The dimension can depend arbitrarily on precision. A single pair of maps must work for every pair of inputs at that precision.

## Known

This original extension of CS-E-IR-0047 asks about simultaneous support costs. A query net of mesh $\varepsilon$ gives a one-hot query and a document table of $O(\varepsilon^{-2})$ responses by the Lipschitz inequality. Conversely, a rank lower bound alone cannot settle the question because the ambient dimension is free. The literature question in Killingback et al. concerns expressibility. The earlier catalog solution and the fixed-dimensional encodings of MUVERA do not supply the simultaneous support bound posed here. CS-E-IR-0061 concerns optimizing a centroid codebook under a different computational model.

A useful special case is the circle in two dimensions. Order an angular mesh of $O(1/\varepsilon)$ query representatives as the leaves of a balanced binary tree. Store the representative's two coordinates at every node on the query path. A document partitions the leaves into a constant number of sign intervals by its two orthogonality points. Each interval is a disjoint union of logarithmically many canonical subtrees. Store the signed document vector at each such root. Exactly one root contributes to the dot product, giving the absolute inner product at the representative with logarithmic support on both sides.

For the sphere, a great circle can cross many cells of a spatial hierarchy. For example a cubical grid projected onto the sphere gives a partial bound. On each cube face the sign boundary is a line. Subdivide only cells crossed by this line to depth $L$, storing the signed three-vector at sign-constant nodes and resolving terminal cells at a representative. There are $O(2^\ell)$ crossed cells at depth $\ell$ and hence $O(2^L)$ document entries, while a query needs $O(L)$ entries. A terminal sign mistake costs $O(2^{-L})$ by the cell diameter bound. This leaves a polynomial versus polylogarithmic gap. Lower bounds for a particular tree or for nonnegative encodings would leave arbitrary signed cancellation unresolved.

The question also controls general two-token documents in the unit ball, since the maximum of two scores is half their sum plus half their absolute difference. Normalize the difference vector when nonzero and absorb its length into the document map. Three extra coordinates implement the linear term. Thus even this restricted test decides whether both sides can be sparse for arbitrary pairs of document tokens in dimension three.

I found no resolution in the sources below or in searches for sparse factorizations of the absolute inner product, spherical range searching and sparse MaxSim approximations. This is a proposed open question, with no assertion of priority for the special cases.

## Sources

- [Killingback, Ingale, Zamani and Musco, Quantifying and Expanding the Theoretical Capacity of Late-Interaction Retrieval Models, p. 18](https://arxiv.org/abs/2607.05803).
- [Dhulipala et al., MUVERA](https://arxiv.org/abs/2405.19504).
- [CS-E-IR-0047, bounded uniform approximation](https://github.com/BoundlessResearch/OpenProblems/pull/1958).

Proposed by Bin Huang (@benny108). OpenAI Codex (GPT-6) assisted with formulation, mathematical arguments, literature search and drafting.
