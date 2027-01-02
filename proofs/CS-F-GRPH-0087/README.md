# Induced forests, path covers and simple 2-matchings in Written on the Wall II, Conjecture 40

**CS-F-GRPH-0087 · Partial result · AI-assisted / unverified**

This research note concerns [DeLaViña's Conjecture 40, p. 23](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=23), catalogued by [Boundless Research](https://github.com/BoundlessResearch/OpenProblems/blob/main/site/brief/CS-F-GRPH-0087.txt). The path convention agrees with the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/d0fda0934a9d758a213534fe0c14936c4386f777/FormalConjectures/WrittenOnTheWallII/GraphConjecture40.lean#L43) of the Formal Conjectures authors. Paths may have chords and may consist of one vertex.

For a finite connected simple graph $G$ with at least two vertices, write $p$ for the minimum number of vertex-disjoint paths covering its vertices, $f$ for the largest order of an induced forest, and $b$ for the largest order of an induced bipartite subgraph. The conjectured inequality, after removing the ceiling, is

$$2f \ge p+b+1. \tag{1}$$

**What is checked.** The accompanying [Lean file](Proof.lean) proves (1) if $b\le f+1$, and also if $G$ has no induced four-cycle and either $p\le3$ or $f\le p+2$. These are independent of the longer argument below. The appendix explains the checked statements and the limits of the formalization. Sections 1–4 give a prose proof of three further ranges. They remain AI-assisted and unverified. Section 5 gives a Lean-checked reduction to two kinds of obstruction, and Section 6 proves a bound for covers that may use cycles. Only the cut estimate in that argument is formalized, under the hypotheses given there. Section 7 reduces any violation of the weaker bound $2f\ge p+b$ to a counterexample with exactly two paths and identifies the exception for the sharp bound. The general conjecture remains open in this submission.

**Partial theorem in prose.** Equation (1) holds whenever $f\le 7$, $b\le 12$, or $f-p\le 4$, with no bound on the order of the graph. A counterexample of least order would have no cut vertex and would satisfy $f\ge 2p+2$.

Write $\alpha$ for the independence number. In a graph with an edge, a maximum independent set together with one further vertex induces a forest. The two color classes of a bipartite induced subgraph are independent. Thus $b\le 2\alpha\le 2f-2$, proving (1) for $p=1$. We will prove two lemmas and combine them at the end.

## 1. Reducing a counterexample

Starting from any counterexample $G_0$, choose one of least order among connected counterexamples whose values of $f,b,f-p$ are each at most their respective values for $G_0$. Call it $G$. All three parameters $p,f,b$ are additive over components. In a minimum path cover, endpoints of distinct paths cannot be adjacent, since such an edge would join the paths. Taking one endpoint from each path proves $f\ge p$ for every graph.

**Cut vertices.** If $v$ is a cut vertex, split the components of $G-v$ into two nonempty groups with vertex unions $U,V$. Write $U^+=U\cup\{v\}$ and similarly for $V^+$. Evaluate graph parameters on vertex sets by taking induced subgraphs. We may arrange that

$$f\ge f(U^+)+f(V).$$

Indeed, if adding $v$ does not increase the forest parameter on one side, take that side for $U$ and combine maximum forests on $U$ and $V$. In the other case both increments are one, so maximum forests on $U^+$ and $V^+$ meet just at $v$ and their union is a forest. Also $p\le p(U^+)+p(V)$ and $b\le b(U^+)+b(V)$. Subtraction shows that $f-p$ dominates the sum of the nonnegative values of $f-p$ on these parts. Each component with an edge therefore satisfies (1) by minimality. Isolated vertices satisfy $2f=p+b$, and $U^+$ is connected with an edge. Summing gives (1) for $G$, a contradiction. Hence $G$ has no cut vertex and has minimum degree at least two, since $p\ge 2$.

**Singletons.** Choose a minimum cover with the fewest singletons. A singleton $z$ can only be adjacent to the middle vertex $y$ of a three-vertex path. Indeed, $y$ must be internal. On a longer path one of the two segments left on removing $y$ has at least two vertices. Keep that segment and join the other to $z$ through $y$, reducing the number of singletons.

At such a middle vertex exchange $z$ with either endpoint, making the latter a singleton. Let $X$ consist of all possible singleton vertices after any number of these exchanges, including zero. The middle vertices of the three-vertex paths stay fixed. Thus $T=N_G(X)$ consists of such middle vertices, is disjoint from $X$, and $X$ is independent. Both original endpoints at each $y\in T$ belong to $X$. To see this, bring a singleton next to $y$ and use either endpoint, or consider the first exchange at $y$ if there was an earlier one. Conversely every exchanged-out vertex was an original endpoint at some member of $T$ or had been a singleton earlier. Hence $|X|=s+2c$ for $s$ original singletons and $c=|T|$.

Put $H=G-(X\cup T)$. We removed whole paths, and a smaller cover of $H$ would improve the original cover. Since $X$ has no neighbors in $H$,

$$p(H)=p-s-c,\quad f\ge f(H)+|X|,\quad b\le b(H)+|X|+c.$$

If $H$ is empty, $T$ is nonempty and $f\ge |X|+1$, while $p+b\le 2|X|$. Otherwise

$$2f-p-b\ge 2f(H)-p(H)-b(H),\qquad f(H)-p(H)\le f-p-c.$$

For $s>0$ every component of $H$ is smaller, has an edge and satisfies the three bounds for minimality, again a contradiction. Thus $s=0$.

## 2. Two more vertices than the endpoints

Choose a minimum cover without singletons maximizing the number $t$ of paths with adjacent ends. Call these paths closable, including paths of order two. Every vertex of a closable path can be an endpoint by cutting its spanning cycle, or immediately for an edge. Hence a closable path has no edges to the endpoints of any other path, and distinct closable paths have no edges between them.

The $2p$ endpoints form a set $E$ inducing a matching and isolated vertices. Call an internal vertex marked if adding it to $E$ creates a cycle, equivalently if it sees both ends of a closable path. Two consecutive internal vertices on a nonclosable path cannot both be marked. If witnessed by the same closable path, insert it between them. For different witnesses cut between the vertices and attach the two witnesses separately. Either operation uses fewer paths.

If $f=2p$, every internal vertex is marked, so nonclosable paths have order three and $t\ge1$. Closable paths induce cliques, since otherwise a nonadjacent pair and a third vertex could replace the two ends in $E$. Thus $b\le 2t+3(p-t)\le3p-1$, contradicting failure of (1).

Now suppose $f=2p+1$, so $b\ge 3p+2$. Each closable path induces a graph with forest parameter at most three, by replacing its endpoints. At most one can induce a nonclique, since two disjoint three-vertex replacements would give a forest of order $2p+2$. The exceptional path contributes at most four vertices to an induced bipartite graph. Call a nonclosable path long if it has at least four vertices. Without a long path we would have $b\le3p$ if $t=0$ and $b\le2t+2+3(p-t)\le3p+1$ otherwise.

**Claim.** No internal vertex $w$ of a nonclosable path can avoid both $E$ and all vertices of all closable paths. Otherwise all closable paths induce cliques, since a three-vertex replacement together with $w$ would give too large a forest. Every other internal vertex on any nonclosable path must be marked. Indeed, after adding an unmarked one to $E$, the further vertex $w$ has at most one neighbor there. As consecutive marks are impossible, the path through $w$ has at most five vertices and all other nonclosable paths at most three. A long path exists, hence some mark exists and $t\ge1$. This gives $b\le2t+3(p-t)+2\le3p+1$, proving the claim.

Suppose an endpoint $z$ of another nonclosable path sees an internal vertex of a long path $v_0,\ldots,v_\ell$. Orient that path so there is such a neighbor with index at least two. Let $i$ be the least such index at least two. Cut $v_{i-1}v_i$ and join the suffix to $z$. Both new paths are nonsingletons, and neither is closable by maximality of $t$. In particular $i\ne2$. The new endpoint $w=v_{i-1}$ avoids $E\setminus\{z\}$ and all closable paths. It also avoids $z$ by minimality of $i$, contradicting the claim.

Remove all $j$ nonclosable paths of order three to leave $K$. Their $2j$ endpoints are independent with no edges to $K$ by the preceding paragraph. Hence $f(K)\le f-2j$, $p(K)=p-j$, $b(K)\ge b-3j$. If $j>0$, the graph $K$ still contains a long path and satisfies $2f(K)\le p(K)+b(K)$. But each component contains an edge and meets the bounds for minimality, a contradiction.

Both endpoints $u,v$ of a long path now have all their neighbors on that path. Since the minimum degree is at least two, rotate at $u$ along a chord, replacing $u$ by the predecessor $x$ of the other end of the chord in the order from $u$ to $v$. The path stays nonclosable by maximality of $t$. Thus $x$ avoids all closable paths and all of $E$ except possibly $u$. The claim forces $xu$ to be an edge. Rotating the original path from $v$ similarly gives $y$ with $N_G(y)\cap E=\{v\}$. These rotations need not be simultaneous. The vertices $x,y$ are distinct and even if adjacent they extend $E$ to a forest of order $2p+2$, a contradiction. We have proved

$$f\ge 2p+2. \tag{2}$$

## 3. A balanced bipartite subgraph of order at most twelve

We prove independently that any finite simple graph with an edge, $f=k+1$, $b=2k$ and $1\le k\le6$ has a spanning path. The case $k=1$ follows from $\alpha\le1$. For $k\ge2$ choose an induced bipartite subgraph with parts $A,B$ of size $k$ each, using $\alpha\le k$. Any two nonadjacent vertices outside $A$ have at least two common neighbors in $A$. Otherwise those vertices and $A$ induce a forest of order $k+2$. The same holds for $B$.

### A cycle through the two parts

Count degrees within the bipartite subgraph only. The minimum degree is at least two. For $k\ge3$ each part has at most one vertex of degree two. Otherwise two such vertices have the same two neighbors. Take the two vertices and any third vertex with the opposite part minus one of those common neighbors. This is a forest of order $k+2$.

We may add a missing cross edge of degree sum at least $k+1$ without changing Hamiltonicity, using the degree-sum idea of [Moon and Moser, as reviewed in Theorem 1.2 of Ferrara et al.](https://doi.org/10.1016/j.disc.2008.10.026). Indeed, if a Hamilton cycle uses that edge, deleting it leaves a path $a_1,b_1,\ldots,a_k,b_k$ in the previous graph. There is some $i$ for which both $a_1b_i$ and $a_i b_k$ were present, by the degree sum. Replace the path edge $a_i b_i$ by these two edges to obtain a cycle. Throughout, any induced forest in the enlarged graph is also a forest on the same vertices in the original graph.

Continue until no such edge remains. For $k=2$ the core was already complete. For $k\ge3$ a nonuniversal vertex has degree at most $k-2$ since a nonneighbor has degree at least two. Equality would mean that all its nonneighbors have degree two, impossible since there would be at least two. Thus the bound is $k-3$. This proves completeness for $k\le4$, and for $k=5$ at most one vertex per side could be nonuniversal, which is also impossible if an edge is missing.

For $k=6$, suppose an edge is missing. On each side let $u$ count universal vertices and $\ell$ count degree-two vertices. The rest have degree three. Both counts agree across the parts because the degree sum on each is $18+3u-\ell$ with $\ell\in\{0,1\}$. Also $u\le3$. If $u=0$, one side can witness at most $6\binom32=18$ common-neighbor incidences, fewer than the $2\binom62=30$ needed. If $u=1$, the five nonuniversal vertices on one side need a nonuniversal common neighbor for each of their ten pairs. Each of the opposite five can witness at most one pair. If $u=2$, the eight nonuniversal vertices induce a matching and isolated vertices. If $u=3$, take the six nonuniversal vertices and one universal vertex in each part to obtain a double star. The latter two cases contradict $f=7$. Reversing the edge additions therefore yields a cycle $C$ through the two original parts.

### Assigning edges to exterior paths

Cover the remaining induced graph by a minimum family of $m$ paths. Choosing one endpoint per path gives an independent set, so $m\le k$. For $m=0$ cut the cycle. For $m=1$ an endpoint has a neighbor on $A$ by $\alpha\le k$, so cut there and attach the path. For $m\ge2$ each endpoint has at least two neighbors in each part by the common-neighbor property. Treat a singleton as having two coincident endpoints.

An exterior path can use a cycle edge if the two endpoints of the path can be joined to the two ends of that edge, in either order. Write $D(S)$ for the union of usable edges for a subfamily $S$. If $|D(S)|\ge |S|-1$ always, add one dummy position available to everyone and apply [Hall's theorem](https://doi.org/10.1112/jlms/s1-10.37.26). Replace each assigned real edge with its path to obtain a cycle. At most one path is left. Cut any edge of the new cycle at a neighbor of its endpoint to attach it, or just cut the cycle if none is left.

Otherwise take $S$ of largest cardinality $r$ with $|D(S)|\le r-2$ and put $D=D(S)$. We show below that $r=2$ or $3$ and $|D|=r-2$. Assign the unique edge if present to a path that can use it. We also show that for the two remaining paths $P,Q$ there is an edge $e$ outside $D$ such that an endpoint of $P$ sees one end of $e$ and an endpoint of $Q$ sees the other.

This suffices. For any nonempty subfamily $T$ outside $S$, maximality gives

$$|D(T)\setminus D|=|D(S\cup T)|-|D|\ge |T|+1.$$

Thus we can reserve $e$ and assign distinct remaining edges outside $D$ to all paths of the complement by Hall's theorem. Replace all assigned edges and cut the cycle at $e$, attaching $P,Q$ at the two ends.

### Two or three paths

Orient the paths in $S$ arbitrarily, with endpoints $x_i,y_i$, and put

$$U_i=N_A(x_i)\cup N_B(y_i),$$

where the subscript restricts the neighbor set to the indicated part. Each $U_i$ is independent in $C-D$. All arguments apply after reversing any orientations.

Representatives chosen one per path from $h<r$ distinct paths have at least $h+1$ neighbors in each part, for $h\ge1$. Otherwise delete all but one of their neighbors from that part, add the representatives, then add an endpoint of a further path. The first $h$ representatives have degree at most one, and the rest induce at most a star and isolated vertices, giving at least $k-(h-1)+h+1=k+2$ forest vertices. If $h=r$ and the union of neighbors on one side has size at most $r$, the representatives must cover the opposite side by their neighborhoods. Any missed vertex could play the role of the further endpoint.

For $r=2$ we have $D=\varnothing$. If the required edge $e$ does not exist, $W=U_P\cup U_Q$ is independent in $C$ for every orientation. This mixed independent set has size at most $k-1\le5$, since a size-$k$ independent set would alternate. Some part, say $A$ after relabeling, contributes just two vertices. The two $x$ endpoints share this exact pair. A cycle neighbor in $B$ of either vertex of the pair cannot see either $x$ endpoint, as the other endpoint would give a two-ended attachment. This contradicts the preceding paragraph for $h=r=2$.

For $r=3$, $D$ cannot be empty. Otherwise each $U_i$ has size at most five. At most one $x_i$ has only two neighbors in $A$, since two such representatives would share the pair, violating the lower bound for $h=2$. Likewise at most one $y_i$ has only two neighbors in $B$. This leaves a set of size at least six.

Let $R$ use the sole edge in $D$. In the absence of a suitable $e$ the union $W=U_P\cup U_Q$ is independent in the path $C-D$ and meets each part in at least three vertices. Thus $k=6$ and it has exactly three of each. Number the path $1,\ldots,12$ starting in $A$. Pair consecutive positions from the start. Each pair contributes one vertex, and taking a second position precludes taking the first position in the next pair. Thus $W=\{1,3,5,8,10,12\}$, also after reversing all paths.

Now $U_R$ must extend $W$ in both colors. If there is no extension in $A$, the three $x$ endpoints together see only three vertices of $A$ and must see all of $B$. Reverse all orientations. The reversed $U_R$ must contain $2,4,6$, so it avoids $1,3,5$, contradicting common neighbors with the reversed representative from $P$. The other case follows by symmetry. Yet $U_R$ must contain at least two of $1,3,5$ and at least two of $8,10,12$. The extra point of $A$ can only be $7$, since $9$ and $11$ each block two of the latter three positions. Symmetrically the extra point of $B$ must be $6$. These points are adjacent, a contradiction.

### Four to six paths

Suppose $4\le r\le k\le6$ and $|D|\le r-2$. Label each vertex $v$ of $C$ with $L(v)=\{i:v\in U_i\}$ and let $d(v)=|L(v)|$. Subdivide one edge with $6-k$ alternating pairs of empty labels to get six vertices of each color. Call an edge overlapping if its two labels intersect. All overlapping edges were in $D$, so there are at most $r-2$. An edge with endpoint counts summing to more than $r$ necessarily overlaps.

For one color, regard its six vertices as columns and the $r$ representatives of that side as rows. The entries of a column are the indices in its label. Any eight vertices of this bipartite incidence graph must contain a cycle, as deleting the extra empty columns from an eight-vertex forest would still leave at least $k+2$ original vertices inducing a forest. On this side the representatives are mutually independent. We use separate representatives for the other side. Since each pair of rows shares at least two columns,

$$\sum_v\binom{d(v)}2\ge 2\binom r2=r(r-1)$$

on either side separately. A low column has count at most one. Each side has at most $6-r$ low columns, since all rows together with $7-r$ low columns and one more column would induce a forest of order eight. At equality, taking all rows, all low columns and two other columns shows that any two nonlow columns share at least two rows. At most one nonlow column can then have count two. If two did, they would share a pair of rows. Delete one of these rows and add a third nonlow column, leaving an eight-vertex forest.

**Four paths.** On each side let $t$ count low columns and $s$ count columns of size at least three. Then $s\ge t+1$. Indeed, for $t=0,1$ the contrary gives pair counts at most $6,10$ respectively, both below twelve. For $t=2$ apply the equality observation above. Of the $2s_A$ edges out of the large columns of $A$, at most $2t_B$ reach low columns. Hence $s_A-t_B\le1$ and symmetrically $s_B-t_A\le1$. This forces $t_A=t_B=t$ and $s_A=s_B=t+1$. Both overlapping edges must run between large columns, and every low column must send both its edges to large columns. Thus the $5-2t\ge1$ columns of count two on each side are separated from all remaining vertices, contradicting connectedness of the cycle.

**Five paths.** Four or more columns of size at least three per side force at least four overlapping edges. So assume $A$ has at most three such columns. It has no low column by the equality observation. It must have at least two columns of size at least four, since otherwise the pair count is at most $10+2\cdot3+3=19<20$. Their four edges force a low column in $B$, necessarily unique.

If at most one column in $B$ has size at least four, remove the low column and a largest column. The four remaining labels have size at most three and pairwise intersections of size at least two. Every pair of row indices still occurs together at least once, so every index occurs in at least two labels, as one occurrence supplies at most two partners.

These four labels have a common pair or their union has size at most four. This is immediate if one has size two or all are equal. Otherwise take two distinct triples $\{a,b,c\},\{a,b,d\}$. A label missing part of the pair $\{a,b\}$ must contain $c,d$ and one of $a,b$. Now no set with a new element can intersect all three in at least two elements. But the union must have size five, and a common pair would leave only four positions for the six required occurrences of the other three indices. Thus $B$ has at least two columns of size at least four, forcing four overlapping edges against $A$, a contradiction.

**Six paths.** Neither side has a low column. A column of size two would force its two indices into every column on that side. The corresponding two representatives on the opposite side see at least three vertices in union by the bound for $h=2$. All six incident edges would overlap. Thus every count is at least three. Each side has at least two columns of size at least four. Otherwise the pair count is at most $15+5\cdot3=30$, requiring equality. One column then contains every index and five contain triples. Any two triples share a pair, making that pair occur at least three times and contradicting equality. The budget of four overlapping edges now forces exactly two columns of size at least four on each side, with all four edges running between them. These four vertices are separated from the rest of the cycle, again impossible. This completes the spanning-path lemma.

## 4. Conclusion for the three ranges

The reduced counterexample satisfies $p\ge2$, $f\ge2p+2$, and $2f-p\le b\le2f-2$. If $f\le7$, it follows that $p=2$ and $b=2f-2$, so the spanning-path lemma gives $p=1$, a contradiction. Therefore $f\ge8$, $f-p\ge(f+2)/2\ge5$, and $b\ge(3f+2)/2\ge13$. By the bounds used to choose the reduced graph, all three inequalities transfer to the original counterexample. This proves the partial theorem. For $f=8$ the possible pairs $(p,b)$ for a counterexample reduce to $(2,14),(3,13),(3,14)$. The proof does not establish existence for any of them.

## 5. A reduction by deleting paths

This section concerns all orders and all cover numbers. Call a vertex **attainable** if some minimum cover has a path starting there. A singleton counts. Write $n=|V(G)|$.

**Dichotomy.** If the conjecture fails, there is a finite simple graph $J$, possibly disconnected, with $b(J)\ge f(J)+2$ satisfying one of the following conditions.

* $J$ is bipartite and $2f(J)\le p(J)+|V(J)|$.
* $2f(J)=p(J)+b(J)+1$ and at least two distinct vertices of $J$ are unattainable.

To prove this, minimize the order of a graph $G$ with $2f\le p+b$ and $b\ge f+2$, allowing disconnected graphs at this step. There is a candidate because the original connected counterexample has $b\ge f+2$ by `of_bipartite_gap`. Let $W$ be a maximum induced bipartite vertex set. If $W=V(G)$ we have the first alternative.

Otherwise let $P$ be **any** nonempty path disjoint from $W$, possibly a singleton. Write $H=G-V(P)$. Then $f(H)\le f$, $b(H)=b$ and $p\le p(H)+1$. Minimality applies to $H$ since $b(H)\ge f(H)+2$. Thus

$2f\le p+b \le p(H)+1+b(H)\le 2f(H)\le 2f.$

Equality holds throughout. In particular $p(H)=p-1$, so adding $P$ to **any** minimum cover of $H$ gives a minimum cover of $G$. No neighbor in $H$ of either endpoint of $P$ is attainable in $H$, since the two paths could then be joined. Fix a proper two-coloring of $G[W]$. Each endpoint of $P$ has a neighbor of each color in $W$, since a missing color could be assigned to the endpoint, enlarging $W$. This gives two distinct unattainable vertices of $H$, as claimed.

The Lean theorem `failure_dichotomy` starts with the negation of the curated `Goal`. Its proof uses a singleton as $P$. The general path argument is in `deletion_equalities`, `inaccessible_after_drop` and `missed_pair`. The reduction is one-way. An equality example with unattainable vertices would not on its own refute the conjecture.

## 6. A bound allowing cycle components

A **simple 2-matching** is a spanning subgraph of maximum degree at most two, with no repeated edges. Its components are paths and cycles. Let $m$ be the maximum number of edges of such a subgraph and put $r=n-m$. Every maximizing subgraph has exactly $r$ path components, including singletons. The maximum number of edges obtainable using paths alone is $n-p$.

**Theorem.** For a connected simple graph of order $n\ge3$,

$r+b+2\le 2f. \tag{3}$

Consequently (1) holds if a maximum simple 2-matching can be chosen with at most one cycle. More generally, any failure of (1) requires $p-r\ge2$. The case $n=2$ of (1) is immediate, while (3) would fail there.

**Proof.** Use the simple 2-matching formula stated as [Theorem 6 of Bohman and Frieze, *Hamilton cycles in 3-out*, p. 9](https://arxiv.org/pdf/0904.0431#page=9). In our notation this gives

$m=\min_{U,T}\left(n+|U|-|T|+q\right), \qquad q=\sum_C \left\lfloor\frac{k_C}{2}\right\rfloor.$

Here $U,T$ are disjoint vertex sets, $T$ is independent, $C$ runs over the components of $G-(U\cup T)$, and $k_C$ counts edges from $C$ to $T$. Fix any such cut and put $t=|T|$. It suffices to prove

$b+t+2\le 2f+|U|+q. \tag{4}$

Take a maximum induced bipartite vertex set $W$. Let $H$ consist of the vertices of $W\setminus(U\cup T)$ with at least two neighbors in $T$. Set $D=W\setminus(U\cup T\cup H)$ and write $L,R$ for the two color classes of $G[D]$, ordered so $\ell=|L|\ge |R|=j$. Put $d=q-|H|$ and $e=|(U\cup T)\setminus W|$. Every vertex counted in $H$ consumes at least two of the edges counted by its own $k_C$, so $d\ge0$. The identity $b+e=|U|+t+|H|+\ell+j$ changes (4) into

$2t+\ell+j+2\le 2f+d+e. \tag{5}$

For $z\in D$ let $K(z)$ be the set of vertices of $D$ in the same component $C$ as $z$ that have a neighbor in $T$. Such a vertex contributes one edge to $k_C$. Thus

$|K(z)|\le k_C-2|H\cap C|\le 2d+1.$

We have $f\ge t+1$ since $T$ is independent and the graph has an edge. Also $f\ge t+\ell$ since $T\cup L$ induces a star forest. If (5) fails then $f=t+\ell$ and

$\ell-j+d+e\le1. \tag{6}$

No triangle can use a vertex of $T$ and two vertices of $D$. For $e=0$ it would lie inside $W$. For $e>0$, (6) forces $d=0$, and the two vertices of $D$ would lie in the same component and both meet $T$, contradicting $|K(z)|\le1$.

Suppose $R$ is nonempty. Pick $z\in R$. Adding $z$ to the maximum forest $T\cup L$ creates a cycle. In this star forest two neighbors of $z$ must lie in a common component. They cannot be a center and a leaf, by the triangle exclusion. They are therefore distinct leaves $a,b\in L$ attached to the same vertex of $T$. Both are in $K(z)$. Hence $d\ge1$, so (6) gives $d=1$ and $j=\ell$. Now $T\cup R$ is also a maximum forest. Apply the same argument with $a$ in place of $z$ to obtain two distinct leaves in $R$ belonging to $K(a)=K(z)$. This gives four members of $K(z)$, exceeding $2d+1=3$.

If $R$ is empty, then $f\ge t+1$ and (6) force $\ell=1$, $d=e=0$ and $f=t+1$. Write $L=\{z\}$. If some $w\in W\setminus(T\cup\{z\})$ exists, add $w$ to $T\cup\{z\}$. That forest has at most one edge. The only possible cycle is a triangle in $W$, impossible. Such a $w$ certainly exists if $b\ge f+2$.

For completeness, if there is no $w$, then $W=T\cup\{z\}$ and $U=H=\varnothing$ because $e=0$. Thus $q=0$, and every component of $G-T$ has at most one edge to $T$. Adding any vertex outside $W$ to $W$ still leaves a forest, since each of these components contributes at most two vertices and attaches at most once. This is impossible by $f=t+1$. With $V(G)=W$ there would be at most one edge in a connected graph on at least three vertices. This completes (5), hence (3).

Removing one edge per cycle from a maximum simple 2-matching yields a path cover. Thus, when there is at most one cycle, $p\le r+1$ as required. The difference $p-r$ can be large in general. For example, take $k\ge4$ disjoint four-cycles and add two adjacent vertices, each joined to every vertex of the cycles. Inserting the two new vertices consecutively into one cycle gives a spanning union of cycles, so $r=0$. Deleting the two added vertices from any path cover leaves at least $k$ paths and raises the path count by at most two. Conversely the two added vertices can join three broken cycles, giving $p=k-2$. Here $b=4k$ and $f=3k$, since using one of the added vertices in either kind of induced subgraph allows at most two vertices per four-cycle, and using both allows none. The conjecture holds in this family. What remains is to bound the cost of removing cycles relative to the slack $2f-b-r-2$ in (3).

**Formal scope of (3).** For the outstanding range $b\ge f+2$, `cut_estimate` checks (4) from the displayed cut data, including the bound on $K$. The key local results are `add_to_stars`, `forced_square` and `attachment_bound`. The application of the simple 2-matching formula, the component incidence count establishing the bound on $K$, and the last case $W=T\cup\{z\}$ above are prose arguments. The file does not formalize the full 2-matching theorem or conclude the unrestricted conjecture.

## 7. Reduction to two paths and an exceptional equality case

Here is a different reduction, independent of Sections 1–6. For an independent set $A$, consider the following condition.

> There is an independent set $S$ disjoint from $A$ with $|A|+|S|=f$ such that no vertex of $A$ has two neighbors in $S$.

Thus $A\cup S$ induces a maximum forest whose components are stars or isolated vertices. The centers in $S$ need not belong to any prescribed bipartite subgraph.

**Proposition.** If there is no counterexample with $p=2$, then $2f\ge p+b$ for every connected graph on at least two vertices. Moreover, every graph violating (1) would have to satisfy $2f=p+b$, and the condition above would have to hold for **both** color classes of **every** two-coloring of **every** maximum induced bipartite subgraph. The sets $S$ for different classes may differ.

**Construction.** Fix a graph $G$ violating (1), choose a maximum induced bipartite subgraph with classes $A,B$, and write $p,b,f$ for the parameters of $G$. The inequality $b\le 2f-2$ follows from the independent set bound. We treat two cases.

* If $p+b\ge 2f+1$, put $k=2f$.
* If $p+b=2f$ and the stated condition fails for some class, name that class $A$ and put $k=2f-1$.

Take two disjoint copies of $G$ with no edges between them. Subscripts denote copies. Put $L=A_1\cup B_2$ and $R=B_1\cup A_2$, so $|L|=|R|=b$. Add two independent sets $X,Y$ of size $k-b\ge1$ each, with all edges between $X$ and $Y$. Each vertex of $X$ sees precisely the old vertices outside $L$ among the old vertices. For $Y$ use the complement of $R$ in the old vertex set. Denote the resulting graph by $H$. It is connected because every old vertex sees $X$ or $Y$. The sets $L\cup X$ and $R\cup Y$ are disjoint independent sets of size $k$.

Deleting one vertex splits a path into at most two paths. Deleting $X\cup Y$ from a minimum cover therefore gives

$$p(H)\ge 2p-2(k-b)\ge2.$$

**Forest bound.** We claim that $f(H)\le k+1$. Consider an induced forest $F$ in $H$. If $F$ contains two vertices of $X$, it contains at most one vertex outside $L\cup X$, since two such vertices give a four-cycle. This proves the bound, and the argument for two vertices of $Y$ is symmetric. If $F$ contains exactly one vertex of each of $X,Y$, these two vertices are adjacent. Every old vertex in $F$ must see exactly one of them to avoid a triangle. An edge between two old vertices would now give a triangle or a four-cycle. The old vertices thus form an independent set, with at most $f-1$ in each copy. In this case $|F|\le 2f$.

With at most one new vertex we always have $|F|\le 2f+1$, since each old copy contributes at most $f$. This finishes the first case and leaves only $|F|=2f+1$ in the second case. Then both old copies contribute maximum forests. If the new vertex lies in $X$, look at the first copy. If it lies in $Y$, look at the second. In the selected copy the new vertex sees all vertices outside the copy of $A$ and none in it.

Let $D$ be the old maximum forest in that copy. The set $S=D\setminus A$ must be independent to avoid a triangle through the new vertex. Each vertex of $D\cap A$ has at most one neighbor in $S$ to avoid a four-cycle through the new vertex. If $a\in A\setminus D$, adding $a$ to $D$ preserves acyclicity. Indeed, its neighbors in $D$ lie in $S$ and belong to distinct components of $D$. This contradicts maximality. Thus $A\subseteq D$ and $S$ witnesses the excluded condition. This proves the claimed bound.

**Obtaining exactly two paths.** In $H$ add missing edges one at a time, except within $L\cup X$ or within $R\cup Y$. Throughout this process the two classes give $b(H)\ge2k$ and edge addition cannot increase $f(H)$. Since $b(H)\le2f(H)-2$, we have $f(H)=k+1$ and $b(H)=2k$ at every step. At the end a spanning path can alternate through the two classes and then list all remaining vertices. A single added edge can reduce the minimum path count by at most one, by cutting that edge in a cover that uses it. Thus some stage has exactly two paths and violates (1). This finishes the proposition.

**Formal scope.** The Lean lemmas `same_side_bound`, `opposite_sides` and `extension_forces_stars` prove the three local forest arguments, including the containment $A\subseteq D$. The construction of $H$, its path counts and the final edge additions are prose arguments. Neither the two-path case in full generality nor the exceptional equality case is settled here.

## Appendix. Results checked in Lean

[Proof.lean](Proof.lean) imports the original Boundless module for Conjecture 40 and uses its definitions of the parameters. All declarations below are in the namespace `Wowii40`. The file uses Lean 4.36.0 and Mathlib v4.36.0. The local audit of all 46 theorems reports only `propext`, `Classical.choice` and `Quot.sound`. There is no proof of the unrestricted `Goal` here.

### Minimum covers and the bound on $f$

The lemma `ceiling_iff` rewrites the exact ceiling inequality as (1). The bound $b+2\le2f$ from the introduction is `bipartite_forest_bound`. It implies (1) for $p\le1$. The lemma `covering_bound` covers all vertices outside a given path by singletons. A spanning path therefore suffices, and in a connected acyclic graph a single edge already gives $p\le |V(G)|-1$ while $f=|V(G)|$. These cases are `of_spanning_path` and `of_acyclic`.

Suppose $p\ge2$. There is a minimum path cover because the singleton cover exists. No endpoints from different paths can be adjacent, by joining the paths along such an edge. These are `minimum_cover` and `separate_ends`. If a path has adjacent ends and at least three vertices, close it into a cycle and cut an edge to make any chosen vertex the first vertex. The same flexibility holds for an edge and for a singleton. If all cover members had this property, no two of their vertex sets would have an edge between them, contradicting connectedness. Thus one path has distinct nonadjacent endpoints. This is `open_member`, using `rotate_closed_path`.

Taking both endpoints of that path and one from every other path gives an independent set of size $p+1$ by `extra_representative`. Adding any one further vertex produces a forest, so `forest_vs_cover` gives $f\ge p+2$. Hence $b\le f+1$ implies $p+b+1\le(f-2)+(f+1)+1=2f$. Together with the case $p\le1$, this is `of_bipartite_gap`.

### A forced induced four-cycle

Suppose (1) fails. Then $p\ge2$ and $b\ge f+2$. If $p\le3$, the inequality $b\ge2f-p$ implies $b\ge2f-3$. One of the two color classes of a maximum induced bipartite subgraph must have size $f-1$, because neither can exceed $f-1$. If instead $f\le p+2$, then $f=p+2$ and the independent set just constructed has size $f-1$. In either case let $A$ be such an independent set.

A maximum induced bipartite subgraph has at least three vertices outside $A$. Two of them, say $x,y$, lie in the same color class. As in Section 3, they must share at least two neighbors $u,v$ in $A$. Otherwise $A\cup\{x,y\}$ would induce a forest of order $f+1$. Now the four cross edges are present while $xy$ and $uv$ are absent, so $x,u,y,v$ in this order induce a four-cycle. This proves `induced_square_of_failure` and `of_no_induced_square`. The restriction concerns induced four-cycles, so a four-cycle with a chord alone does not violate it.

### Connection to the longer argument

For $p=2$, failure forces $b=2f-2$. The lemmas `balanced_of_equality` and `two_path_obstruction` recover the two independent parts of size $f-1$ and the common-neighbor condition on each part. The more general `repeated_neighbor_bound` concerns disjoint independent sets $L,R$ with $|L|+|R|>f$. At least $|L|+|R|+1-f$ vertices in $L$ have two or more neighbors in $R$. Indeed, retaining at most one such vertex leaves a forest. The lemma `strict_expansion` proves the representative bound in Section 3 when an additional independent representative is available. The formalization stops short of the cut-vertex and singleton reductions, the proof of (2), the cycle construction and the Hall assignments. Consequently the three ranges in the prose theorem still require independent review.

## Related work and acknowledgments

[Chen's Lean development](https://github.com/yingchen066/lhd-extremal-graphs-lean/blob/main/README.md) already covers $b+2\le 2f$, traceable graphs, trees and other cases. [Ozols's computational work](https://github.com/cozuya/wowii-conjecture-40/blob/main/paper/paper.tex) reports verification up to eleven vertices. [Fang and AI Assistant](https://www.alphaxiv.org/abs/2612.induced-forests-path-covers-conjecture-40) report, among other results, the ranges $f\le5$ and $f-p\le2$. The argument here draws on the idea of inserting paths into a bipartite core. It does not require those partial results, and no priority claim is made.

The human operator is @EME010. OpenAI Codex (GPT-6) developed the arguments, wrote the text and Lean code, and ran the checks. Python cross-checked small incidence configurations and bipartite cores. A separate C program used subset dynamic programming to check the numerical bound (3) for all labeled connected simple graphs on three through seven vertices. The deductions above do not depend on that computation. This work has not been peer-reviewed.

We acknowledge Boundless Research (contact email: boundlessresearchteam@gmail.com) and the [Formal Conjectures authors](https://github.com/google-deepmind/formal-conjectures). The upstream formal statement is copyright 2026 The Formal Conjectures Authors, licensed under Apache 2.0. Its [license](../../licenses/formal-conjectures/LICENSE) and [attribution notice](../../licenses/formal-conjectures/NOTICE) remain in the repository. The Lean file imports the curated statement unchanged.
