# Is the Longest Heapable Subsequence problem solvable in polynomial time?

## Question

A sequence of numbers is heapable if its elements can be inserted one by one as the leaves of a binary min-heap tree: each inserted element becomes the child of an already-inserted element of no larger value, and no element has more than two children. Given a sequence $S$ of integers and an integer $k$, the Longest Heapable Subsequence problem asks whether $S$ has a subsequence of length at least $k$ that is heapable. (Equivalently, this is the maximum-sized binary tree problem in the permutation directed acyclic graph of $S$.) Is there a deterministic polynomial-time algorithm for this decision problem, i.e. is the problem in $\mathrm{P}$?

## Known

The problem was proposed by Byers, Heeringa, Mitzenmacher and Zervas ("Heapable Sequences and Subsequences", ANALCO 2011, arXiv:1007.2365) as a generalization of the longest increasing subsequence problem. Chandrasekaran, Grigorescu, Istrate, Kulkarni, Lin and Zhu ("Fixed-Parameter Algorithms for Longest Heapable Subsequence and Maximum Binary Tree", arXiv:2110.00495, IPEC 2020) state the status verbatim in their abstract: "...its complexity still remains open." They give a $k^{O(\log k)} n$-time algorithm where $k$ is the number of distinct values in the input, show the equivalent maximum-sized binary tree problem in permutation DAGs is fixed-parameter tractable in the "alphabet size", and give a $w^{O(w)} n$-time algorithm parameterized by treewidth $w$ for the undirected maximum-sized binary tree problem. These are fixed-parameter results; neither a polynomial-time algorithm nor an NP-hardness proof for the (unparameterized) Longest Heapable Subsequence problem is known. Checking whether a whole given sequence is heapable is solvable greedily in polynomial time, and the related question of arranging an entire sequence as a complete heap is NP-hard, but neither settles the subsequence problem. A December 2026 arXiv search (title search on "heapable"; the most recent related paper, arXiv:2405.14275 on signed permutations, gives no complexity result) and a web search found no resolution.

## Sources

- [Fixed-Parameter Algorithms for Longest Heapable Subsequence and Maximum Binary Tree](https://arxiv.org/abs/2110.00495)
- [Heapable Sequences and Subsequences](https://arxiv.org/abs/1007.2365)
