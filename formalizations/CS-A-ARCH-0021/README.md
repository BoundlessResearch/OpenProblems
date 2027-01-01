# Offline general caching

[Catalogue](https://boundlessresearch.github.io/OpenProblems/brief/CS-A-ARCH-0021.txt) · [Folwarczný and Sgall, Question 1.3](https://arxiv.org/abs/1506.07905)

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted with formalization and checking.

The first question asks for a uniform ratio strictly below four. Any real ratio below four can be enlarged to a rational a/b still below four. Comparing against every feasible schedule avoids division by the optimum. A PTAS would suffice but is not required. APX-hardness alone would not rule out a constant below four.

The snapshot records the resident set at each service. Evict discarded pages before loading the requested page. Evictions immediately after service may instead be delayed until just before the next request, retaining a page on a hit if doing so saves a fault. Optional bypass is excluded. Clearing rational denominators separately for size and cost takes polynomial bit length since the product has at most the sum of denominator bit lengths.

Each numeral emits a true flag and one low bit per digit, ending with a false flag. Length-prefixed snapshots concatenate unambiguously. A fixed transition table sees only three stack tops, including empty markers. The first two stacks can simulate the two halves of a binary tape and the third can receive reversed output. Conversely standard tapes can simulate the stacks in polynomial time. The fuel polynomial uses encoded length, never the numeric capacity. No unrestricted function of the instance serves as the optimizer.
