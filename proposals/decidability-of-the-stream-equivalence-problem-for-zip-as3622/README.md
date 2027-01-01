# Decidability of the Stream Equivalence Problem for Zip-Mix Specifications

## Question

Consider infinite streams over a finite alphabet defined by productive recursive stream specifications using symbol prefixing (`:`), recursion variables, and interleaving operators `zip_k` (which interleave $k$ input streams cyclically element-by-element). Grabmayer, Endrullis, Hendriks, Klop, and Moss (arXiv:1201.3251v2) prove that fixed-arity `zip_k`-specifications correspond precisely to $k$-automatic sequences and have a decidable stream-equivalence problem via finite observation graphs and coalgebraic bisimilarity, whereas extending mixed-arity `zip-mix` specifications (which allow interleaving operators `zip_k` of multiple distinct arities $k$ within a single specification) with projection operators such as `even` and `odd` makes stream equivalence undecidable. Determine whether the stream equivalence problem for pure `zip-mix` specifications (without projection operators) is decidable or undecidable.

## Known

Equivalence checking of corecursive stream specifications is a canonical problem in formal verification, coalgebraic proof assistants, and reactive dataflow languages. Grabmayer et al. (arXiv:1201.3251v2) establish the exact boundary between fixed-arity `zip_k` (decidable) and projection-extended `zip-mix` (undecidable), leaving the decidability of pure `zip-mix` equivalence open.

As stated in the primary source: "However, it remains open whether zip-mix specifications have a decidable equivalence problem."

## Sources

- [Automatic Sequences and Zip-Specifications (arXiv:1201.3251)](https://arxiv.org/abs/1201.3251)
