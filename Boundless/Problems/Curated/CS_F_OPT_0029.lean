import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Digits.Defs

/-!
# CS-F-OPT-0029 — Is there a PTAS for maximum independent set of axis-parallel rectangles?

Given $n$ axis-parallel rectangles in the plane (represented by integer coordinates
$(x_1, x_2) \times (y_1, y_2)$ with $x_1 < x_2$ and $y_1 < y_2$, without loss of
generality via coordinate compression), the Maximum Independent Set of Rectangles (MISR)
problem asks for a largest subfamily of pairwise non-overlapping rectangles. Does MISR
have a polynomial-time approximation scheme (PTAS), i.e., for every fixed
$\varepsilon \in (0, 1)$, a deterministic polynomial-time algorithm returning a
non-overlapping subfamily of size at least $(1 - \varepsilon) \cdot \mathrm{OPT}$?

## References
- Waldo Gálvez, Arindam Khan, Mathieu Mari, Tobias Mömke, Madhusudhan Reddy, and
  Andreas Wiese,
  *A $(2 + \varepsilon)$-Approximation Algorithm for Maximum Independent Set of Rectangles*,
  arXiv:2106.00623 (2021).
- Joseph S. B. Mitchell,
  *Approximating Maximum Independent Set for Rectangles in the Plane*,
  arXiv:2101.00326 (FOCS 2021).
- Rishikesh Gajjala, Rajiv Raman, and Saurabh Ray,
  *Guillotine Cuts for Rectangle Packings and Independent Sets*,
  arXiv:2612.06102 (2026).
-/

namespace Boundless.Curated.CS_F_OPT_0029

/-- An axis-parallel rectangle $(x_1, x_2) \times (y_1, y_2)$ with integer coordinates. -/
structure Rect where
  x₁ : ℤ
  x₂ : ℤ
  y₁ : ℤ
  y₂ : ℤ

/-- Non-degeneracy condition for a rectangle: $x_1 < x_2$ and $y_1 < y_2$. -/
def Rect.valid (R : Rect) : Prop :=
  R.x₁ < R.x₂ ∧ R.y₁ < R.y₂

/-- Two axis-parallel rectangles are non-overlapping (disjoint open interiors) if they
are separated along either the $x$-axis or the $y$-axis. -/
def Rect.disjoint (R R' : Rect) : Prop :=
  R.x₂ ≤ R'.x₁ ∨ R'.x₂ ≤ R.x₁ ∨ R.y₂ ≤ R'.y₁ ∨ R'.y₂ ≤ R.y₁

/-- Predicate asserting that `S` is a pairwise non-overlapping subfamily of `rects`. -/
def isIndepRects {n : ℕ} (rects : Fin n → Rect) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (rects i).disjoint (rects j)

/-- Exact maximum independent set size predicate for `rects`. -/
def isOptMISR {n : ℕ} (rects : Fin n → Rect) (opt : ℕ) : Prop :=
  (∃ S : Finset (Fin n), isIndepRects rects S ∧ S.card = opt) ∧
  (∀ S : Finset (Fin n), isIndepRects rects S → S.card ≤ opt)

/-- Little-endian binary encoding of a natural number using tape symbols `1` (bit 0) and
`2` (bit 1), with `[1]` representing `0`. -/
def encodeNatBin (m : ℕ) : List ℕ :=
  match Nat.digits 2 m with
  | [] => [1]
  | ds => ds.map (fun b => if b = 0 then 1 else 2)

/-- Signed binary encoding of an integer using `4` for the minus sign. -/
def encodeIntBin (z : ℤ) : List ℕ :=
  if z < 0 then 4 :: encodeNatBin z.natAbs else encodeNatBin z.natAbs

/-- Canonical binary encoding of a family of `n` axis-parallel rectangles using `3`
between coordinates and `5` after `n` (`0` is reserved for blank). -/
def encodeRects (n : ℕ) (rects : Fin n → Rect) : List ℕ :=
  encodeNatBin n ++ [5] ++
    (List.finRange n).flatMap fun i =>
      let R := rects i
      encodeIntBin R.x₁ ++ [3] ++ encodeIntBin R.x₂ ++ [3] ++
        encodeIntBin R.y₁ ++ [3] ++ encodeIntBin R.y₂ ++ [3]

/-- Indicator encoding of a subfamily `S : Finset (Fin n)` using `2` for membership and
`1` for non-membership. -/
def encodeSubset (n : ℕ) (S : Finset (Fin n)) : List ℕ :=
  (List.finRange n).map fun i => if i ∈ S then 2 else 1

/-- Tape head movement direction on a deterministic multitape Turing machine. -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Integer offset induced by a head movement. -/
def Move.delta : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A deterministic multitape Turing machine with tape alphabet `{0, ..., alphabetSize - 1}`,
where `0` is blank and `1..5` encode inputs and outputs. -/
structure DetTM where
  numTapes : ℕ
  hTapes : 0 < numTapes
  numStates : ℕ
  hStates : 0 < numStates
  alphabetSize : ℕ
  hAlpha : 6 ≤ alphabetSize
  initState : Fin numStates
  isHalt : Fin numStates → Bool
  transition :
    Fin numStates → (Fin numTapes → Fin alphabetSize) →
      Fin numStates × (Fin numTapes → Fin alphabetSize × Move)

/-- Runtime configuration of a deterministic multitape Turing machine. -/
structure Config (M : DetTM) where
  state : Fin M.numStates
  tapes : Fin M.numTapes → ℤ → ℕ
  heads : Fin M.numTapes → ℤ

/-- Initial configuration with `input` on tape `0` at cells `0, ..., input.length - 1` and
all other cells blank (`0`). -/
def DetTM.initConfig (M : DetTM) (input : List ℕ) : Config M where
  state := M.initState
  tapes := fun t pos =>
    if t.val = 0 then
      if 0 ≤ pos then
        match input[pos.toNat]? with
        | some sym => sym
        | none => 0
      else 0
    else 0
  heads := fun _ => 0

/-- Single deterministic step of `M` (idempotent once halted). -/
def DetTM.step (M : DetTM) (cfg : Config M) : Config M :=
  if M.isHalt cfg.state then
    cfg
  else
    let readSyms : Fin M.numTapes → Fin M.alphabetSize := fun t =>
      let sym := cfg.tapes t (cfg.heads t)
      if h : sym < M.alphabetSize then ⟨sym, h⟩ else ⟨0, by have := M.hAlpha; omega⟩
    let (nextState, actions) := M.transition cfg.state readSyms
    { state := nextState
      tapes := fun t pos =>
        if pos = cfg.heads t then (actions t).1.val else cfg.tapes t pos
      heads := fun t => cfg.heads t + (actions t).2.delta }

/-- Run `M` on `input` for `t` steps. -/
def DetTM.run (M : DetTM) (input : List ℕ) : ℕ → Config M
  | 0 => M.initConfig input
  | t + 1 => M.step (M.run input t)

/-- Check that tape `0` holds `target` at cells `0, ..., target.length - 1` followed by
blank `0` at cell `target.length`. -/
def tape0Matches (M : DetTM) (cfg : Config M) (target : List ℕ) : Bool :=
  (List.finRange target.length).all (fun i =>
    cfg.tapes ⟨0, M.hTapes⟩ (i.val : ℤ) == target[i.val]) &&
  (cfg.tapes ⟨0, M.hTapes⟩ (target.length : ℤ) == 0)

/--
Does Maximum Independent Set of Axis-Parallel Rectangles (MISR) have a PTAS?
For every fixed $\varepsilon \in (0, 1)$, there exist a deterministic multitape Turing
machine `M` and polynomial-time constants $C > 0, d \in \mathbb{N}$ (allowed to depend on
$\varepsilon$) such that, for every $n \ge 1$ and every family `rects` of `n` valid
axis-parallel rectangles, `M` halts within $C \cdot (|\mathrm{inp}| + 1)^d$ steps on
`encodeRects n rects` and outputs `encodeSubset n S` (followed by blank `0`) for a
pairwise non-overlapping subfamily `S` with $|S| \ge (1 - \varepsilon) \cdot \mathrm{opt}$
whenever `isOptMISR rects opt`.
-/
def OpenProblem : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ (M : DetTM) (C d : ℕ), 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ rects : Fin n → Rect,
          (∀ i : Fin n, (rects i).valid) →
          let inp := encodeRects n rects
          ∃ steps ≤ C * (inp.length + 1) ^ d,
            let cfg := M.run inp steps
            M.isHalt cfg.state = true ∧
            ∃ S : Finset (Fin n),
              isIndepRects rects S ∧
              tape0Matches M cfg (encodeSubset n S) = true ∧
              ∀ opt : ℕ, isOptMISR rects opt →
                (1 - ε) * (opt : ℝ) ≤ (S.card : ℝ)

end Boundless.Curated.CS_F_OPT_0029
