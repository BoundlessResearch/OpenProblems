import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Digits.Defs

/-!
# Open Problem CS-F-LOG-0050: The Ballier-Stein Conjecture

## Problem Statement
For a finitely generated group `G = ⟨S⟩`, the domino problem asks for an algorithm that,
given a finite set `A` of colors and a set `Θ ⊆ A × S × A` of allowed domino transitions,
decides whether there exists a global coloring `c : G → A` such that
`(c g, s, c (g * s)) ∈ Θ` for all `g ∈ G` and `s ∈ S`.

Ballier and Stein (2013, Conjecture 1.3) conjectured that the domino problem of a finitely
generated group `G` is decidable if and only if `G` is virtually free (i.e., contains a
free subgroup of finite index).

## References
- Alexis Ballier and Maya Stein,
  *The domino problem on groups of polynomial growth*,
  arXiv:1311.4222 (2013; Conjecture 1.3).
- Laurent Bartholdi,
  *The domino problem for hyperbolic groups*,
  arXiv:2305.06952 (2023).
-/

namespace Boundless.Curated.CS_F_LOG_0050

/-! ### Self-Delimiting Binary Encodings of Domino Instances -/

/-- Little-endian binary representation of a natural number. -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting bitstring encoding (`[true, b]` per bit, terminated by `[false, false]`). -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-- Canonical injective binary encoding of a domino instance `(k, allowed)` over `m`
generators: the number of colors `k` (self-delimited) followed by the `m * k * k`
transition bits `allowed i a b`. -/
def encodeDomino {m : ℕ} (k : ℕ) (allowed : Fin m → Fin k → Fin k → Bool) : List Bool :=
  encodeNat k ++
  (List.finRange m).flatMap fun i =>
    (List.finRange k).flatMap fun a =>
      (List.finRange k).map fun b => allowed i a b

/-! ### Deterministic Single-Tape Turing Machine -/

/-- A deterministic single-tape Turing machine over tape alphabet `Fin 3`
(`0` = blank, `1` = `false`, `2` = `true`), with `numStates ≥ 3` states
(`0` = start, `1` = accept, `2` = reject) where accept and reject are absorbing. -/
structure DetTM where
  numStates : ℕ
  hStates : 3 ≤ numStates
  step : Fin numStates → Fin 3 → Fin numStates × Fin 3 × Int
  hMove : ∀ q s, (step q s).2.2 = -1 ∨ (step q s).2.2 = 0 ∨ (step q s).2.2 = 1
  hAccept : ∀ s, (step ⟨1, by omega⟩ s).1 = ⟨1, by omega⟩
  hReject : ∀ s, (step ⟨2, by omega⟩ s).1 = ⟨2, by omega⟩

/-- Instantaneous configuration of `M`. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  head : Int
  tape : Int → Fin 3

/-- Initial configuration with binary input `x` placed at cells `0, ..., x.length - 1`. -/
def DetTM.initConfig (M : DetTM) (x : List Bool) : TMConfig M where
  state := ⟨0, by have := M.hStates; omega⟩
  head := 0
  tape := fun i =>
    if h : 0 ≤ i ∧ i.toNat < x.length then
      if x[i.toNat]'(h.2) then 2 else 1
    else
      0

/-- Single transition step of `M`. -/
def DetTM.tmStep (M : DetTM) (cfg : TMConfig M) : TMConfig M :=
  let (q', w, d) := M.step cfg.state (cfg.tape cfg.head)
  { state := q'
    head := cfg.head + d
    tape := fun i => if i = cfg.head then w else cfg.tape i }

/-- Configuration of `M` after `t` steps from `cfg`. -/
def DetTM.tmRun (M : DetTM) : ℕ → TMConfig M → TMConfig M
  | 0, cfg => cfg
  | t + 1, cfg => M.tmRun t (M.tmStep cfg)

/-- `M` accepts binary input `x` within `T` steps. -/
def DetTM.acceptsIn (M : DetTM) (x : List Bool) (T : ℕ) : Prop :=
  (M.tmRun T (M.initConfig x)).state = ⟨1, by have := M.hStates; omega⟩

/-- `M` rejects binary input `x` within `T` steps. -/
def DetTM.rejectsIn (M : DetTM) (x : List Bool) (T : ℕ) : Prop :=
  (M.tmRun T (M.initConfig x)).state = ⟨2, by have := M.hStates; omega⟩

/-! ### Domino Problem and Virtually Free Groups -/

/-- A domino instance `(k, allowed)` over generators `gens : Fin m → G` admits a valid global
coloring `c : G → Fin k` respecting all local edge constraints `(c g, i, c (g * gens i))`. -/
def hasValidColoring {G : Type} [Group G] {m k : ℕ}
    (gens : Fin m → G) (allowed : Fin m → Fin k → Fin k → Bool) : Prop :=
  ∃ c : G → Fin k, ∀ (g : G) (i : Fin m), allowed i (c g) (c (g * gens i)) = true

/-- The domino problem for `(G, gens)` is decidable by a deterministic Turing machine. -/
def dominoProblemDecidable {G : Type} [Group G] {m : ℕ} (gens : Fin m → G) : Prop :=
  ∃ M : DetTM, ∀ (k : ℕ) (allowed : Fin m → Fin k → Fin k → Bool),
    (hasValidColoring gens allowed → ∃ T : ℕ, M.acceptsIn (encodeDomino k allowed) T) ∧
    (¬ hasValidColoring gens allowed → ∃ T : ℕ, M.rejectsIn (encodeDomino k allowed) T)

/-- A group `G` is virtually free if it contains a finite-index subgroup isomorphic to a
finitely generated free group `FreeGroup (Fin r)`. (For a finitely generated group `G`,
Schreier's lemma ensures every finite-index subgroup is finitely generated.) -/
def isVirtuallyFree (G : Type) [Group G] : Prop :=
  ∃ (H : Subgroup G), H.FiniteIndex ∧ ∃ (r : ℕ), Nonempty (H ≃* FreeGroup (Fin r))

/-! ### Open Problem Statement -/

/-- **The Ballier-Stein Conjecture**:
For every finitely generated group `G = ⟨gens⟩`, the domino problem of `(G, gens)` is
decidable if and only if `G` is virtually free. -/
def OpenProblem : Prop :=
  ∀ (G : Type) [Group G] (m : ℕ) (gens : Fin m → G),
    Subgroup.closure (Set.range gens) = ⊤ →
    (dominoProblemDecidable gens ↔ isVirtuallyFree G)

end Boundless.Curated.CS_F_LOG_0050
