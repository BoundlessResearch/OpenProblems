import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Nat.Digits.Defs

/-!
# Open Problem CS-F-LOG-0046: Polynomial-Time Word Problem for One-Relator Groups

## Problem Statement
Let `G = <x_1, ..., x_m | r>` be a finitely generated one-relator group, defined as the
quotient of the free group `FreeGroup (Fin m)` by the normal closure of a single defining
relator `r`. Magnus proved in 1932 that the word problem for every one-relator group is
decidable, but his algorithm does not have a polynomial (or even primitive recursive)
time bound in general.

Is it true that for every one-relator presentation `G = <x_1, ..., x_m | r>`, there exists
a deterministic Turing machine deciding, in time polynomial in the input word length,
whether an input word `w` over `{x_1^{±1}, ..., x_m^{±1}}` represents the identity in `G`?

## References
- Wilhelm Magnus,
  *Das Identitatsproblem fur Gruppen mit einer definierenden Relation*,
  Mathematische Annalen 106 (1932), 295-307.
- Marco Linton and Carl-Fredrik Nyberg-Brodda,
  *The theory of one-relator groups: history and recent progress*,
  arXiv:2501.18306 (January 2025; Section 1.8.3).
-/

namespace Boundless.Curated.CS_F_LOG_0046

/-! ### Self-Delimiting Binary Encodings -/

/-- Little-endian binary representation of a natural number (empty list for 0). -/
def natToBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Self-delimiting encoding of a bitstring: each bit `b` is encoded as `[true, b]`,
terminated by `[false, false]`. -/
def delimitBits (bs : List Bool) : List Bool :=
  (bs.flatMap fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of a natural number. -/
def encodeNat (n : ℕ) : List Bool :=
  delimitBits (natToBits n)

/-- Canonical self-delimiting binary encoding of a word over `{x_1^±1, ..., x_m^±1}`,
represented as `List (Fin m × Bool)` (`true` = generator, `false` = inverse). -/
def encodeWord {m : ℕ} (w : List (Fin m × Bool)) : List Bool :=
  encodeNat w.length ++
  w.flatMap fun p => p.2 :: encodeNat p.1.val

/-! ### Word Problem in a One-Relator Group -/

/-- Predicate stating that word `w` represents the identity element in the one-relator
group `G = ⟨x_1, ..., x_m | r⟩ = FreeGroup (Fin m) ⧸ Subgroup.normalClosure {FreeGroup.mk r}`. -/
def isTrivialInOneRelator {m : ℕ} (r w : List (Fin m × Bool)) : Prop :=
  FreeGroup.mk w ∈ Subgroup.normalClosure ({FreeGroup.mk r} : Set (FreeGroup (Fin m)))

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

/-- Instantaneous configuration of a `DetTM`. -/
structure TMConfig (M : DetTM) where
  state : Fin M.numStates
  head : Int
  tape : Int → Fin 3

/-- Initial configuration with binary input `x` placed at cells `0, 1, ..., x.length - 1`. -/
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

/-! ### Open Problem Statement -/

/-- **Polynomial-Time Word Problem for One-Relator Groups**:
For every finitely generated one-relator group `G = ⟨x_1, ..., x_m | r⟩`, there exists a
deterministic Turing machine `M` and polynomial time bound `tC * (|w| + 1)^tD` such that
for every word `w` over `{x_1^±1, ..., x_m^±1}`, `M` accepts `encodeWord w` within
`tC * (|w| + 1)^tD` steps if `w = 1` in `G`, and rejects it within the same time bound
otherwise. -/
def OpenProblem : Prop :=
  ∀ (m : ℕ) (r : List (Fin m × Bool)),
    ∃ (M : DetTM) (tC tD : ℕ),
      ∀ (w : List (Fin m × Bool)),
        let T := tC * (w.length + 1) ^ tD
        (isTrivialInOneRelator r w → M.acceptsIn (encodeWord w) T) ∧
        (¬ isTrivialInOneRelator r w → M.rejectsIn (encodeWord w) T)

end Boundless.Curated.CS_F_LOG_0046
