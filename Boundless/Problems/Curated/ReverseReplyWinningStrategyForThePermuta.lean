import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Set.Insert
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Basic

/-!
# TC1158: Reverse-Reply Winning Strategy for the Permutation Avoidance Game PAP

Primary source:
  Henning Ulfarsson,
  "A Permutation Avoidance Game with Reverse Replies and Monotone Traps",
  arXiv:2603.16004v1 [math.CO] (16 Mar 2026), Definition 1.1 & Section 2 (Conjecture 2.9).
  URL: https://arxiv.org/abs/2603.16004

Verbatim open quote (arXiv:2603.16004v1, Section 2, Conjecture 2.9):
  "Conjecture 2.9. For every k ≥ 3, there exists n₀(k) such that the reverse strategy is a winning
  strategy for Player II on S_n for all n ≥ n₀(k). In particular, sg(S_n, k) = 0 for all such n."

Formalization notes:
  - Re-formalizes the genuine two-player impartial game `PAP` (`Permutations Avoiding Patterns`)
    on `S_n` (`Equiv.Perm (Fin n)`), replacing Batch 225 `Domain6_TheoryCS.lean`'s unrelated
    solitaire sequence game.
  - `ContainsPattern π p` models classical permutation pattern containment via a strictly
    increasing index embedding `Fin k → Fin n`.
  - `IsLegalMove F p` holds when some `π ∈ Av_n(F)` contains `p`.
  - `ReverseStrategyWinsFrom n k F` states inductively that for every legal move `p` by Player I
    from `F`, Player II's reverse reply `revPerm p` is legal from `insert p F` and preserves a
    winning continuation under normal play.
  - Sanity theorems prove `revPerm_involutive` and `legalMove_not_mem`.
-/

namespace DriveCurated.Batch225.TC1158

/-- A permutation `π ∈ S_n` contains a pattern `p ∈ S_k` iff there exists a strictly increasing
    selection of `k` positions whose values in `π` are order-isomorphic to `p`. -/
def ContainsPattern {n k : ℕ} (π : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin k)) : Prop :=
  ∃ idx : Fin k → Fin n, (∀ i j : Fin k, i < j → idx i < idx j) ∧
    ∀ i j : Fin k, p i < p j ↔ π (idx i) < π (idx j)

/-- Permutation `π ∈ Av_n(F)` avoids every forbidden pattern in `F`. -/
def AvoidsSet {n k : ℕ} (F : Set (Equiv.Perm (Fin k))) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ p ∈ F, ¬ ContainsPattern π p

/-- Pattern `p ∈ S_k` is a legal move in PAP from `Av_n(F)` (`arXiv:2603.16004v1`, Defs. 1.1 & 2.10). -/
def IsLegalMove {n k : ℕ} (F : Set (Equiv.Perm (Fin k))) (p : Equiv.Perm (Fin k)) : Prop :=
  ∃ π : Equiv.Perm (Fin n), AvoidsSet F π ∧ ContainsPattern π p

/-- Reversal `p^r` of a pattern `p ∈ S_k` in one-line notation. -/
def revPerm {k : ℕ} (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
  Fin.revPerm.trans p

/-- Player II's move-by-move reverse-reply strategy wins `PAP` on `S_n` from forbidden set `F`:
    whenever Player I makes any legal move `p`, the reverse pattern `revPerm p` is legal from
    `insert p F`, and Player II wins inductively from `insert (revPerm p) (insert p F)`. -/
inductive ReverseStrategyWinsFrom (n k : ℕ) : Set (Equiv.Perm (Fin k)) → Prop
  | mk (F : Set (Equiv.Perm (Fin k))) :
      (∀ p : Equiv.Perm (Fin k), IsLegalMove (n := n) F p →
        IsLegalMove (n := n) (insert p F) (revPerm p)) →
      (∀ p : Equiv.Perm (Fin k), IsLegalMove (n := n) F p →
        ReverseStrategyWinsFrom n k (insert (revPerm p) (insert p F))) →
      ReverseStrategyWinsFrom n k F

/-- TC1158 Open Conjecture (`arXiv:2603.16004v1`, Conjecture 2.9): For every `k ≥ 3`, there exists
    `n₀(k)` such that Player II's reverse-reply strategy wins `PAP` on `S_n` for all `n ≥ n₀(k)`. -/
def ReverseStrategyWinsPAP : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ReverseStrategyWinsFrom n k ∅

/-- Sanity theorem 1: `revPerm` is an involution (`(p^r)^r = p`). -/
theorem revPerm_involutive {k : ℕ} (p : Equiv.Perm (Fin k)) : revPerm (revPerm p) = p := by
  ext i
  simp [revPerm, Fin.rev_rev]

/-- Sanity theorem 2: Every legal move `p` from `F` is genuinely new (`p ∉ F`), ensuring
    `|F|` increases strictly at each move and all games terminate in at most `k!` plies. -/
theorem legalMove_not_mem {n k : ℕ} {F : Set (Equiv.Perm (Fin k))}
    {p : Equiv.Perm (Fin k)} (h : IsLegalMove (n := n) F p) : p ∉ F := by
  rcases h with ⟨π, hAv, hCont⟩
  intro hp
  exact hAv p hp hCont

end DriveCurated.Batch225.TC1158
