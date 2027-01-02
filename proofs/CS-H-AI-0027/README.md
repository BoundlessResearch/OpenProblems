# CS-H-AI-0027 — universal head upper bound

Bin Huang (@benny108), ORCID 0009-0003-6759-8393. Assisted by OpenAI Codex.
This auxiliary result proves the entire curated Upper proposition. The
second conjunct Lower is open. No solution of OpenProblem is claimed.

[Catalogue](https://boundlessresearch.github.io/OpenProblems/brief/CS-H-AI-0027.txt) · [Curated statement](https://github.com/BoundlessResearch/OpenProblems/blob/main/Boundless/Problems/Curated/CS_H_AI_0027.lean) · [Rajaraman, Sundaram and Tesfaye, 2026](https://arxiv.org/abs/2609.04046v1), Definition 1, equation (1), Theorems 5 and 7.

The reference gives a universal construction with 2^n heads and a counting
lower bound of order 2^n/n². We use the joint embedding regime with positive
masses, arbitrary real values and a fixed query, exactly as in the imported
definition. This does not assert an additive embedding bound.

For each n≥1 let r=floor(log₂ n). Embed the 2^r binary r-tuples as
coordinate indices. Sum the labels of the active embedded coordinates
over the two-element field. Flipping the coordinate indexed by this sum
gives a word of label sum zero. Conversely toggling an embedded coordinate
of a zero-sum word recovers its label as the new sum. Thus pairs of labels
and zero-sum words inject into all words. The zero-sum centers cover every
input at distance exactly one, using k centers with n k ≤ 2·2^n.

Assign each input y a center and the unique mismatch coordinate i(y).
Choose a prime p≥n+2. At row x, column y put zero if x matches the center
at i(y), otherwise p/(p−1+D), with D the distance from x to that center.
Diagonal entries are one. Off the diagonal a nonzero entry has D≥2.
Clear denominators columnwise with products of p+e for 0<e<p. In the
prime field this gives a diagonal matrix with nonzero diagonal. Hence
the integer determinant is nonzero, and over the reals the matrix can
interpolate every signed truth table.

A head at each center uses baseline mass (p−1)/(n+1) at every token and
the query, with one added for each mismatch. Divide the assigned
numerator contributions by the corresponding mass to define the scalar
values. The total gap is the matrix product above and equals −1 on true
inputs and +1 on false inputs. Shell.upper proves the imported Upper
with C=2 and threshold 1. No assumptions about fixed weights are required
in the theorem statement.

Lean 4.36.0 verified this file locally. The audit of Shell.upper reports
only propext, Classical.choice and Quot.sound. The catalogue currently
exposes only the conjunction to the whole-problem comparator.
