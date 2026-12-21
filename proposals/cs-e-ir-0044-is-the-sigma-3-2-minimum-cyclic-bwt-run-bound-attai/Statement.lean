/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B131db-DB687):
Is there, for every alphabet size σ ≥ 3, an exact-length (n = 2σ³) order-4 successor-bispecial
cyclic string over Fin σ whose cyclic BWT attains the minimum run count σ³ + 2?

Source: Vinicius Tikara Venturi Date, Leandro Miranda Zatesko, "Successor-bispecial strings with
minimum Burrows–Wheeler transform runs" (arXiv:2602.20949, v3, 2026), §7. The lower bound
r_c(S) ≥ σ^{k-1} + 2 is proved (Thm 1/3.1) in the exact-length regime; attainability at order
k = 4 is open, verbatim: "It is also open whether the k = 4 obstruction is only a failure of
Lσ,k or reflects a broader limitation on low-run constructions at order 4." Open as of 2026.

What `Goal` states (the ATTAINABLE / exists side): for every σ ≥ 3 there exists a successor-bispecial
cyclic string S : Fin (2σ³) → Fin σ of order 4 with numRuns (cyclicBWT S) = σ³ + 2.

Strength caveat: the paper frames the general open problem as "characterize the (σ,k) for which the
bound σ^{k-1}+2 is attainable"; `Goal` formalizes the k = 4, all-σ existence (attainability) side,
which the paper leaves open. If `Goal` is false it refutes attainability at order 4.

Modelling choices: cyclic strings are total functions `Fin n → Fin σ`; `cyclicBWT` sorts all n
rotations lexicographically (constructive insertion sort) and reads the last column; `numRuns`
counts maximal equal-symbol runs; `IsSuccessorBispecial` is Definition 1 (every (k−1)-gram u has
right-extension set {u[0], (u[0]+1) mod σ}). These custom definitions were validated on small cases.

Caveat: niche extremal-words problem in the χ ≤ 2r line; nearest site entry CS-E-IR-0026 (completely
unclustered binary BWTs) is distinct.
-/
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Positivity.Basic

namespace Boundless.Problems.Curated.Order4BispecialMinCBWTRuns

/-- Cyclic substring of length `len` starting at `pos` in a cyclic string `S : Fin n → Fin σ`. -/
def cyclicGram {σ n : Nat} (S : Fin n → Fin σ) (hn : 0 < n) (pos len : Nat) : List (Fin σ) :=
  (List.range len).map (fun j => S ⟨(pos + j) % n, Nat.mod_lt _ hn⟩)

/-- Lexicographic strict order on `List (Fin σ)` by `.val`. -/
def lexLt {σ : Nat} : List (Fin σ) → List (Fin σ) → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a.val < b.val then true
      else if b.val < a.val then false
      else lexLt as bs

/-- Constructive insertion of a list into a lexicographically sorted list of strings. -/
def insertLex {σ : Nat} (x : List (Fin σ)) : List (List (Fin σ)) → List (List (Fin σ))
  | [] => [x]
  | y :: ys => if lexLt x y then x :: y :: ys else y :: insertLex x ys

/-- Constructive lexicographic sort of a list of strings over `Fin σ`. -/
def sortLex {σ : Nat} : List (List (Fin σ)) → List (List (Fin σ))
  | [] => []
  | x :: xs => insertLex x (sortLex xs)

/-- Cyclic Burrows–Wheeler transform `cBWT(S)`:
    sort all `n` cyclic rotations of `S` lexicographically and read the last column. -/
def cyclicBWT {σ n : Nat} (hσ : 0 < σ) (hn : 0 < n) (S : Fin n → Fin σ) : List (Fin σ) :=
  let rots := (List.finRange n).map (fun i => cyclicGram S hn i.val n)
  (sortLex rots).map (fun r => r.getLastD ⟨0, hσ⟩)

/-- Number of maximal contiguous equal-symbol runs in a linear string. -/
def numRuns {α : Type} [DecidableEq α] : List α → Nat
  | [] => 0
  | [_] => 1
  | a :: b :: rest => (if a = b then 0 else 1) + numRuns (b :: rest)

/-- Exact Definition 1 of Date & Zatesko (2026, arXiv:2602.20949v3):
    a cyclic string `S` over `Fin σ` (`σ ≥ 2`) is successor-bispecial at order `k ≥ 2` if for
    every `(k - 1)`-gram `u`, its set of right-extensions in `S` is `{u[0], (u[0] + 1) mod σ}`. -/
def IsSuccessorBispecial (σ k n : Nat) (_hσ : 2 ≤ σ) (hk : 2 ≤ k) (hn : 0 < n)
    (S : Fin n → Fin σ) : Prop :=
  ∀ (u : Fin (k - 1) → Fin σ) (c : Fin σ),
    (∃ pos : Fin n, cyclicGram S hn pos.val k = (List.finRange (k - 1)).map u ++ [c]) ↔
    (c.val = (u ⟨0, by omega⟩).val ∨ c.val = ((u ⟨0, by omega⟩).val + 1) % σ)

/-- **DB687 (Date & Zatesko — 2026, arXiv:2602.20949v3, Section 7)**:
    for every alphabet size `σ ≥ 3`, does there exist an exact-length (`n = 2 σ³`)
    successor-bispecial cyclic string `S` of order `k = 4` over `Fin σ` attaining the
    Theorem 1 minimum cyclic BWT run count `r_c(S) = σ³ + 2`? -/
def Goal : Prop :=
  ∀ (σ : Nat) (hσ : 3 ≤ σ),
    ∃ (S : Fin (2 * σ ^ 3) → Fin σ),
      IsSuccessorBispecial σ 4 (2 * σ ^ 3) (by omega) (by omega)
        (by have h3 : 0 < σ ^ 3 := pow_pos (by omega) 3
            omega) S ∧
      numRuns (cyclicBWT (by omega)
        (by have h3 : 0 < σ ^ 3 := pow_pos (by omega) 3
            omega) S) = σ ^ 3 + 2

end Boundless.Problems.Curated.Order4BispecialMinCBWTRuns
