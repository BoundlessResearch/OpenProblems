/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B190ai-AS1551): existence
of a Steiner system `S(2, 7, 127)`.

A Steiner system `S(2, 7, 127)` is a set of `7`-element blocks on `127` points such that every
pair of distinct points lies in exactly one block (a `(127, 7, 1)` balanced incomplete block
design). Hetman (arXiv:2511.20708, Section 1) states that the existence of `S(2, 7, 127)` and
`S(2, 7, 211)` is undecided. The arithmetic conditions hold (`6 ∣ 126` and `42 ∣ 127 · 126`;
`127 ≡ 1 mod 42`), giving `21` blocks through each point and `381` blocks in total.

This is an existence question implied by the `undecided` remark rather than a formally named
conjecture. `Goal` asserts that such a system exists.

Formalisation choices:
* Points are `Fin 127`; blocks are `Finset (Fin 127)` of cardinality `7`.
* Every pair `x ≠ y` lies in exactly one block of `B`; there is no degenerate witness.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic

open scoped Classical

namespace Boundless.Problems.Curated.SteinerSystemS27127

/-- There is a Steiner system `S(2, 7, 127)`. -/
def Goal : Prop :=
  ∃ B : Finset (Finset (Fin 127)),
    (∀ b ∈ B, b.card = 7) ∧
    ∀ x y : Fin 127, x ≠ y → (B.filter (fun b => x ∈ b ∧ y ∈ b)).card = 1

end Boundless.Problems.Curated.SteinerSystemS27127
