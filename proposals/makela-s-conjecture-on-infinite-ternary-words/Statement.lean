/-!
# TC1208: Makela's Conjecture on Infinite Ternary Words with Only Trivial Abelian Squares

Primary source:
  Gabriele Fici and Svetlana Puzynina,
  "Abelian Combinatorics on Words: a Survey",
  Computer Science Review 47 (2023), 100532 / arXiv:2207.09937v2 [cs.DM] (December 2022),
  Section 3.2 ("Avoidability of abelian powers"), Conjecture 20 (Makela).
  URL: https://arxiv.org/abs/2207.09937

Verbatim open quote (arXiv:2207.09937v2, `main.tex` L875-877):
  "Conjecture 20 (Makela, [85]). There exists an infinite ternary word whose only
   abelian squares are 00, 11, 22."
Immediately following sentence (`main.tex` L885-887):
  "Another conjecture stated by Makela was that there exists an infinite binary word
   containing only 000 and 111 as abelian cube factors, but this has been shown to be
   false in [Rao and Rosenfeld, Math. Comp. 2016]."

Formalization notes:
  - Self-contained formalization in core Lean 4 (no local batch imports), preserving
    the clean and faithful specification from Batch 237 `Domain6_TheoryCS.lean`.
-/

namespace DriveCurated.Batch237.TC1208

/-- Count of occurrences of letter `a ∈ Fin 3` in the factor `w[start .. start + len - 1]`. -/
def letterCount (w : Nat → Fin 3) (start : Nat) : Nat → Fin 3 → Nat
  | 0, _ => 0
  | len + 1, a =>
      (if w (start + len) = a then 1 else 0) + letterCount w start len a

/-- Two length-`L` factors of `w` starting at `i` and `j` are abelian equivalent
when they have the same Parikh vector over `{0, 1, 2}`. -/
def FactorAbelianEq (w : Nat → Fin 3) (i j L : Nat) : Prop :=
  ∀ a : Fin 3, letterCount w i L a = letterCount w j L a

/-- An abelian square of half-length `L ≥ 1` at position `i` is a factor `u v`
of length `2 L` with `|u| = |v| = L` and `Parikh(u) = Parikh(v)`.
When `L = 1`, the only abelian squares over `{0, 1, 2}` are `00`, `11`, `22`. -/
def HasAbelianSquareAt (w : Nat → Fin 3) (i L : Nat) : Prop :=
  L ≥ 1 ∧ FactorAbelianEq w i (i + L) L

/-- TC1208 Conjecture 20 (Makela, in Fici and Puzynina, `arXiv:2207.09937v2`, 2022):
There exists an infinite ternary word `w : Nat → Fin 3` whose only abelian squares
are `00`, `11`, and `22` (i.e., every abelian square in `w` has half-length `L = 1`). -/
def MakelaTernaryAbelianSquareConjecture : Prop :=
  ∃ w : Nat → Fin 3, ∀ i L : Nat, HasAbelianSquareAt w i L → L = 1

/-- Non-vacuity sanity witness for TC1208: the periodic ternary word `0, 1, 2, 0, 1, 2, ...`
contains an abelian square of half-length `3` at position `0` (`012 · 012`), confirming
our abelian-square predicate detects nontrivial abelian squares accurately. -/
theorem tc1208_sanity_witness :
    HasAbelianSquareAt (fun k => ⟨k % 3, Nat.mod_lt k (by omega)⟩) 0 3 := by
  refine ⟨by omega, ?_⟩
  intro a
  cases a with | mk av ah =>
    have : av = 0 ∨ av = 1 ∨ av = 2 := by omega
    rcases this with rfl | rfl | rfl <;> rfl

end DriveCurated.Batch237.TC1208
