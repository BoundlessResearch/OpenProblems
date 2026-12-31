/-!
# SE1136: Unconditional Decidability of the Big-O Problem for k-Ambiguous Weighted Automata

Source: Dmitry Chistikov, Stefan Kiefer, Andrzej S. Murawski, and David Purser,
"The Big-O Problem for Labelled Markov Chains and Weighted Automata",
31st International Conference on Concurrency Theory (CONCUR 2020),
LIPIcs Vol. 171, Article 41, pp. 41:1-41:19, Section 7 (p. 41:16);
journal version: Logical Methods in Computer Science 18(1):40 (2022).

Open problem: For every fixed ambiguity bound `k >= 2`, is the big-O problem for
`k`-ambiguous non-negative weighted automata decidable? (Clearing denominators reduces
non-negative rational weights to `Nat` weights with identical big-O relation.)
In LMCS 2022, the authors established decidability subject to Schanuel's conjecture;
unconditional decidability remains open.
-/

namespace Boundless.Problems.Curated.SE1136

/-! ### Deterministic one-tape Turing machines (total halting decidability) -/

/-- A tape cell; `none` is blank. -/
abbrev Cell := Option Bool

/-- Two-way infinite tape: cells to the left of the head (nearest first) and from the head on. -/
structure Tape where
  left : List Cell
  right : List Cell

/-- Write `write` under the head and move one cell. -/
def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

/-- Deterministic Turing machine instruction. -/
inductive Instruction (q : Nat) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

/-- Deterministic transition table. -/
abbrev Table (q : Nat) := Fin (q + 1) → Cell → Instruction q

/-- Run with fuel; returns `none` if fuel runs out, `some true` on accept, `some false` on reject. -/
def runOpt {q : Nat} (m : Table q) : Nat → Fin (q + 1) → Tape → Option Bool
  | 0, _, _ => none
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join with
    | .accept => some true
    | .reject => some false
    | .step next write dir => runOpt m fuel next (move tape write dir)

/-- Initial tape holding binary input `x`. -/
def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

/-- Little-endian binary encoding of a natural number (no trailing zero). -/
def binary : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: binary ((n + 1) / 2)
decreasing_by omega

/-- Prefix-free unary-length-prefixed encoding of a bitstring: `1^|x| 0 x`. -/
def encodeBits (x : List Bool) : List Bool :=
  List.replicate x.length true ++ [false] ++ x

/-- Lossless prefix-free binary encoding of an arbitrary natural number. -/
def encodeNatBin (n : Nat) : List Bool :=
  encodeBits (binary n)

/-- Lossless prefix-free encoding of a list of natural numbers. -/
def encodeNatList (xs : List Nat) : List Bool :=
  encodeNatBin xs.length ++ xs.flatMap encodeNatBin

/-! ### Weighted Automata over `Nat` and the Big-O Problem -/

/-- A weighted automaton over `Nat` with `q >= 1` states and alphabet `Fin sigma` (`sigma >= 1`). -/
structure WeightedAutomaton where
  q : Nat
  sigma : Nat
  q_pos : q ≥ 1
  sigma_pos : sigma ≥ 1
  init : Fin q → Nat
  final : Fin q → Nat
  trans : Fin sigma → Fin q → Fin q → Nat

/-- Advance a state weight vector by one letter `a`. -/
def stepVec (A : WeightedAutomaton) (v : Fin A.q → Nat) (a : Fin A.sigma) : Fin A.q → Nat :=
  fun t => (List.finRange A.q).foldl (fun acc s => acc + v s * A.trans a s t) 0

/-- State weight vector after reading word `w` from left to right. -/
def stateVec (A : WeightedAutomaton) (w : List (Fin A.sigma)) : Fin A.q → Nat :=
  w.foldl (stepVec A) A.init

/-- Total weight assigned by `A` to word `w`. -/
def evalWA (A : WeightedAutomaton) (w : List (Fin A.sigma)) : Nat :=
  let v := stateVec A w
  (List.finRange A.q).foldl (fun acc s => acc + v s * A.final s) 0

/-- Advance a support run-count vector by one letter `a`. -/
def stepRunCount (A : WeightedAutomaton) (v : Fin A.q → Nat) (a : Fin A.sigma) : Fin A.q → Nat :=
  fun t => (List.finRange A.q).foldl
    (fun acc s => acc + v s * (if A.trans a s t > 0 then 1 else 0)) 0

/-- Support run-count vector after reading word `w` from left to right. -/
def runCountVec (A : WeightedAutomaton) (w : List (Fin A.sigma)) : Fin A.q → Nat :=
  w.foldl (stepRunCount A) (fun s => if A.init s > 0 then 1 else 0)

/-- Total number of accepting (nonzero-weight) runs of `A` on word `w`. -/
def acceptingRunCount (A : WeightedAutomaton) (w : List (Fin A.sigma)) : Nat :=
  let v := runCountVec A w
  (List.finRange A.q).foldl (fun acc s => acc + v s * (if A.final s > 0 then 1 else 0)) 0

/-- `A` is `k`-ambiguous if every word has at most `k` accepting runs. -/
def IsKAmbiguous (k : Nat) (A : WeightedAutomaton) : Prop :=
  ∀ w : List (Fin A.sigma), acceptingRunCount A w ≤ k

/-- The Big-O relation between two weighted automata over the same alphabet `sigma`. -/
def BigORelation (A B : WeightedAutomaton) (hSig : A.sigma = B.sigma) : Prop :=
  ∃ C : Nat, C ≥ 1 ∧
    ∀ w : List (Fin A.sigma),
      evalWA A w ≤ C * evalWA B (w.map (fun a => ⟨a.val, hSig ▸ a.isLt⟩))

/-- Lossless prefix-free bit encoding of a weighted automaton (exact, zero truncation). -/
def encodeWA (A : WeightedAutomaton) : List Bool :=
  encodeNatList (
    [A.q, A.sigma] ++
    (List.finRange A.q).map A.init ++
    (List.finRange A.q).map A.final ++
    (List.finRange A.sigma).flatMap (fun a =>
      (List.finRange A.q).flatMap (fun s =>
        (List.finRange A.q).map (fun t => A.trans a s t))))

/--
**SE1136 (Chistikov, Kiefer, Murawski, Purser, CONCUR 2020, Sec. 7; LMCS 2022)**:
For every fixed ambiguity bound `k >= 2`, is the Big-O problem for `k`-ambiguous
weighted automata over `Nat` (equivalently `Q_{>= 0}`) decidable by a total-halting
deterministic Turing machine?
-/
def se1136_decidability_big_o_k_ambiguous_wa : Prop :=
  ∀ k : Nat, k ≥ 2 →
    ∃ (q : Nat) (m : Table q),
      ∀ (A B : WeightedAutomaton) (hSig : A.sigma = B.sigma),
        IsKAmbiguous k A →
        IsKAmbiguous k B →
        let inp := encodeWA A ++ encodeWA B
        ∃ (fuel : Nat) (ans : Bool),
          runOpt m fuel 0 (initTape inp) = some ans ∧
          (ans = true ↔ BigORelation A B hSig)

/-- Sanity witness: a 1-state 1-letter automaton with weight 1 is 2-ambiguous and Big-O bounded by itself. -/
theorem se1136_sanity_witness :
    ∃ A : WeightedAutomaton, IsKAmbiguous 2 A ∧ BigORelation A A rfl := by
  let A : WeightedAutomaton := {
    q := 1
    sigma := 1
    q_pos := Nat.le_refl 1
    sigma_pos := Nat.le_refl 1
    init := fun _ => 1
    final := fun _ => 1
    trans := fun _ _ _ => 1
  }
  have hstep : ∀ (v : Fin 1 → Nat) (a : Fin 1),
      v ⟨0, by decide⟩ = 1 → stepRunCount A v a ⟨0, by decide⟩ = 1 := by
    intro v a hv
    simp only [stepRunCount, A, List.finRange, List.ofFn]
    change 0 + v ⟨0, by decide⟩ * 1 = 1
    rw [hv]
  have hfold : ∀ (w : List (Fin 1)) (v : Fin 1 → Nat),
      v ⟨0, by decide⟩ = 1 → w.foldl (stepRunCount A) v ⟨0, by decide⟩ = 1 := by
    intro w
    induction w with
    | nil => intro v hv; exact hv
    | cons a ws ih =>
      intro v hv
      exact ih (stepRunCount A v a) (hstep v a hv)
  refine ⟨A, ?_, ?_⟩
  · intro w
    have hrc : runCountVec A w ⟨0, by decide⟩ = 1 := hfold w _ rfl
    change 0 + runCountVec A w ⟨0, by decide⟩ * 1 ≤ 2
    rw [hrc]
    decide
  · refine ⟨1, Nat.le_refl 1, ?_⟩
    intro w
    have hmap : w.map (fun a => (⟨a.val, a.isLt⟩ : Fin 1)) = w := by
      induction w with
      | nil => rfl
      | cons a ws ih => simp only [List.map_cons, ih]; rfl
    rw [hmap, Nat.one_mul]
    exact Nat.le_refl _

end Boundless.Problems.Curated.SE1136
