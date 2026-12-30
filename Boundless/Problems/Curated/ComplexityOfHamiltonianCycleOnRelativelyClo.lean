import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1147: Complexity of Hamiltonian Cycle on Relatively Closest Graphs

Primary source:
  Pascal Kunz, Till Fluschnik, Rolf Niedermeier, and Malte Renken,
  "Most Classic Problems Remain NP-hard on Relative Neighborhood Graphs and their Relatives",
  SWAT 2022 / arXiv:2107.04321v1 [cs.CC] (9 Jul 2021),
  Abstract, Section 1 (Table 1), Section 2 (Preliminaries), and Section 5.
  URL: https://arxiv.org/abs/2107.04321

Verbatim open quote (Abstract):
  "We prove that all of the problems remain NP-hard on these graphs, except for 3-Colorability
  and Hamiltonian Cycle on relatively closest graphs, where the former is trivial and the
  latter is left open."

Section 5 (Hamiltonian Cycle):
  "The computational complexity of Hamiltonian Cycle on RCGs and that of HC on RNGs and GGs
  with maximum degree three is left open."

Formalization notes:
  - Standalone deterministic one-tape Turing machine (`TM`, `run`, `initTape`) over binary strings
    `{false, true}*`.
  - Finite simple undirected graphs `BinGraph` (`adj : Fin n → Fin n → Bool`, loopless and
    symmetric) are serialized via self-delimiting prefix-free binary encoding `encodeGraphBin`,
    proved injective in `encodeGraphBin_injective`.
  - `IsRCG G` formalizes the closed-lune Euclidean Relatively Closest Graph definition of
    Section 2 (`arXiv:2107.04321` §2, lines 126–144): there exists an injective embedding
    `pts : Fin G.n → ℝ × ℝ` such that `{u, v}` is an edge iff `u ≠ v` and no third point
    `pts w` (`w ≠ u, v`) lies in the closed lune
    `R_RCG(pts u, pts v) = {p ∈ ℝ² | d(pts u, p) ≤ d(pts u, pts v) ∧ d(pts v, p) ≤ d(pts u, pts v)}`
    (expressed equivalently via squared Euclidean distance `distSq` without square roots).
  - `IsRNG G` contrasts the open-lune Relative Neighborhood Graph (`<` strict inequalities).
  - `HasHamiltonianCycle G` requires `3 ≤ G.n` and a bijective vertex ordering `π : Fin G.n → Fin G.n`
    such that `π i` is adjacent to `π ((i + 1) mod G.n)` for every `i : Fin G.n`.
  - `HamiltonianCycleOnRCGInP` states promise polynomial-time decidability: there exists a
    deterministic TM deciding `HasHamiltonianCycle G` within `c * (|encodeGraphBin G| + 1) ^ k`
    steps on every `G` satisfying `IsRCG G`.
  - Sanity theorems prove `encodeGraphBin_injective`, verify that `[(0,0), (5,0), (3,4)]`
    induces ONLY edge `{1, 2}` under closed-lune `RCG` (`edge12Graph_isRCG`, non-Hamiltonian)
    whereas open-lune `RNG` yields `K₃` (`k3Graph_isRNG`), and verify that `[(0,0), (2,0), (0,1), (2,1)]`
    induces the 4-cycle `C₄` as an `RCG` with a concrete Hamiltonian cycle (`c4Graph_isRCG`,
    `c4Graph_hasHamiltonianCycle`).
-/

namespace DriveCurated.Batch222.TC1147

/-! ### Standalone Deterministic One-Tape Turing Machine -/

/-- Binary decision language over `List Bool`. -/
abbrev Language := List Bool → Prop

/-- Single-tape cell alphabet. -/
inductive Cell where
  | blank
  | bit (b : Bool)
  deriving DecidableEq

/-- Two-way infinite tape represented by cells left of head, head cell, and cells right of head. -/
structure Tape where
  left : List Cell
  head : Cell
  right : List Cell

/-- Head movement direction. -/
inductive Dir where
  | stay
  | left
  | right
  deriving DecidableEq

/-- Move tape head by one step after writing the current cell. -/
def move (d : Dir) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
      match t.left with
      | [] => { left := [], head := .blank, right := t.head :: t.right }
      | c :: cs => { left := cs, head := c, right := t.head :: t.right }
  | .right =>
      match t.right with
      | [] => { left := t.head :: t.left, head := .blank, right := [] }
      | c :: cs => { left := t.head :: t.left, head := c, right := cs }

/-- Transition instruction for a deterministic `k`-state Turing machine. -/
structure Instruction (k : ℕ) where
  nextState : Fin k
  write : Cell
  dir : Dir

/-- Transition table indexed by state and scanned tape symbol. -/
abbrev Table (k : ℕ) := Fin k → Cell → Instruction k

/-- Deterministic one-tape Turing machine with distinct accept and reject halting states. -/
structure TM where
  numStates : ℕ
  start : Fin numStates
  accept : Fin numStates
  reject : Fin numStates
  accept_ne_reject : accept ≠ reject
  step : Table numStates

/-- Execute `M` for at most `fuel` steps. -/
def run (M : TM) : ℕ → Fin M.numStates → Tape → Option Bool
  | 0, _, _ => none
  | fuel + 1, s, t =>
      if s = M.accept then some true
      else if s = M.reject then some false
      else
        let ins := M.step s t.head
        run M fuel ins.nextState (move ins.dir { t with head := ins.write })

/-- Initial tape holding input `x : List Bool` starting at the first bit (or blank if empty). -/
def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := .blank, right := [] }
  | b :: bs => { left := [], head := .bit b, right := bs.map .bit }

/-! ### Finite Simple Graphs and Self-Delimiting Binary Encoding -/

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure BinGraph where
  n : ℕ
  adj : Fin n → Fin n → Bool
  loopless : ∀ v : Fin n, adj v v = false
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- A binary encoding `enc` is prefix-injective if `enc a ++ r₁ = enc b ++ r₂` forces `a = b` and
`r₁ = r₂`. -/
def PrefixInj {α : Type*} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

/-- Self-delimiting binary encoding of a natural number (`0 ↦ [true]`,
`n + 1 ↦ [false, lsb] ++ enc((n+1)/2)`). -/
def encodeNatPF : ℕ → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

/-- Prefix decoder inverse to `encodeNatPF`. -/
def decodeNatPF : List Bool → Option (ℕ × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : ℕ) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  refine Nat.strong_induction_on k fun k ih => ?_
  cases k with
  | zero =>
      simp [encodeNatPF, decodeNatPF]
  | succ n =>
      have ihm := ih ((n + 1) / 2) (by omega)
      have heq : encodeNatPF (n + 1) ++ rest =
          false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
        rw [encodeNatPF]
        rfl
      rw [heq, decodeNatPF, ihm]
      dsimp only
      by_cases hmod : (n + 1) % 2 = 1
      · simp [hmod]
        omega
      · have hmod0 : (n + 1) % 2 = 0 := by omega
        simp [hmod0]
        omega

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  simp only [Option.some.injEq, Prod.mk.injEq] at ha
  exact ha

/-- Single-bit prefix-injective encoding of a Boolean value. -/
def encodeBool (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBool : PrefixInj encodeBool := by
  intro a b r₁ r₂ heq
  simp only [encodeBool, List.cons_append, List.nil_append, List.cons.injEq] at heq
  exact heq

/-- Prefix-free encoding of a finite vector `Fin n → α`. -/
def encodeFinFun {α : Type*} (enc : α → List Bool) : ∀ n : ℕ, (Fin n → α) → List Bool
  | 0, _ => []
  | n + 1, f =>
      enc (f ⟨0, Nat.zero_lt_succ n⟩) ++
      encodeFinFun enc n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem prefixInj_encodeFinFun {α : Type*} {enc : α → List Bool} (h : PrefixInj enc) :
    ∀ n : ℕ, PrefixInj (encodeFinFun enc n)
  | 0, _, _, r₁, r₂, heq => by
      dsimp only [encodeFinFun, List.nil_append] at heq
      exact ⟨funext fun i => Fin.elim0 i, heq⟩
  | n + 1, f, g, r₁, r₂, heq => by
      dsimp only [encodeFinFun] at heq
      rw [List.append_assoc, List.append_assoc] at heq
      have h0 := h (f ⟨0, Nat.zero_lt_succ n⟩) (g ⟨0, Nat.zero_lt_succ n⟩) _ _ heq
      have hrest := prefixInj_encodeFinFun h n
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) r₁ r₂ h0.2
      refine ⟨funext fun i => ?_, hrest.2⟩
      rcases i with ⟨_ | m, hv⟩
      · exact h0.1
      · exact congrFun hrest.1 ⟨m, Nat.lt_of_succ_lt_succ hv⟩

/-- Self-delimiting binary encoding of a `BinGraph`: prefix-free vertex count `n` followed by
the `n × n` adjacency matrix. -/
def encodeGraphBin (G : BinGraph) : List Bool :=
  encodeNatPF G.n ++ encodeFinFun (encodeFinFun encodeBool G.n) G.n G.adj

theorem encodeGraphBin_injective : Function.Injective encodeGraphBin := by
  intro G₁ G₂ heq
  rcases G₁ with ⟨n₁, adj₁, loop₁, symm₁⟩
  rcases G₂ with ⟨n₂, adj₂, loop₂, symm₂⟩
  dsimp only [encodeGraphBin] at heq
  have hnEq := prefixInj_encodeNatPF n₁ n₂ _ _ heq
  have htail := hnEq.2
  have hne : n₁ = n₂ := hnEq.1
  subst hne
  have hadjEq : encodeFinFun (encodeFinFun encodeBool n₁) n₁ adj₁ ++ [] =
      encodeFinFun (encodeFinFun encodeBool n₁) n₁ adj₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact htail
  have hadj := (prefixInj_encodeFinFun
    (prefixInj_encodeFinFun prefixInj_encodeBool n₁) n₁ adj₁ adj₂ [] [] hadjEq).1
  subst hadj
  rfl

/-! ### Proximity Graphs (`RCG` vs `RNG`) and Hamiltonian Cycle (`arXiv:2107.04321v1` §2, §5) -/

/-- Squared Euclidean distance in `ℝ²`. -/
def distSq (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Closed lune region of influence for Relatively Closest Graphs (§2, lines 131–133):
`p₃ ∈ R_RCG(p₁, p₂)` iff `d(p₁, p₃) ≤ d(p₁, p₂)` and `d(p₂, p₃) ≤ d(p₁, p₂)`. -/
def InClosedLune (p₁ p₂ p₃ : ℝ × ℝ) : Prop :=
  distSq p₁ p₃ ≤ distSq p₁ p₂ ∧ distSq p₂ p₃ ≤ distSq p₁ p₂

/-- Open lune region of influence for Relative Neighborhood Graphs (§2, lines 134–136):
`p₃ ∈ R_RNG(p₁, p₂)` iff `d(p₁, p₃) < d(p₁, p₂)` and `d(p₂, p₃) < d(p₁, p₂)`. -/
def InOpenLune (p₁ p₂ p₃ : ℝ × ℝ) : Prop :=
  distSq p₁ p₃ < distSq p₁ p₂ ∧ distSq p₂ p₃ < distSq p₁ p₂

/-- `G` is a Relatively Closest Graph (`RCG`, §2) if it is realized by an injective planar
point embedding `pts : Fin G.n → ℝ × ℝ` with edges `{u, v}` (`u ≠ v`) precisely when no
third embedded point `pts w` lies in the closed lune `InClosedLune (pts u) (pts v)`. -/
def IsRCG (G : BinGraph) : Prop :=
  ∃ pts : Fin G.n → ℝ × ℝ,
    Function.Injective pts ∧
    ∀ u v : Fin G.n,
      G.adj u v = true ↔
        (u ≠ v ∧ ∀ w : Fin G.n, w ≠ u → w ≠ v → ¬ InClosedLune (pts u) (pts v) (pts w))

/-- `G` is a Relative Neighborhood Graph (`RNG`, §2) using the open lune `InOpenLune`. -/
def IsRNG (G : BinGraph) : Prop :=
  ∃ pts : Fin G.n → ℝ × ℝ,
    Function.Injective pts ∧
    ∀ u v : Fin G.n,
      G.adj u v = true ↔
        (u ≠ v ∧ ∀ w : Fin G.n, w ≠ u → w ≠ v → ¬ InOpenLune (pts u) (pts v) (pts w))

/-- `G` has a Hamiltonian cycle (§5, Problem 4): `G.n ≥ 3` and there exists a vertex
bijection `π : Fin G.n → Fin G.n` such that consecutive vertices along `π` (modulo `G.n`) are
adjacent in `G`. -/
def HasHamiltonianCycle (G : BinGraph) : Prop :=
  3 ≤ G.n ∧
  ∃ π : Fin G.n → Fin G.n,
    Function.Bijective π ∧
    ∀ i : Fin G.n,
      G.adj (π i) (π ⟨(i.val + 1) % G.n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = true

/--
**Open Problem (`arXiv:2107.04321v1`, Abstract, Table 1, and Section 5):**
Is Hamiltonian Cycle on Relatively Closest Graphs (`IsRCG`) decidable in deterministic
polynomial time (promise problem)?
-/
def HamiltonianCycleOnRCGInP : Prop :=
  ∃ (M : TM) (c k : ℕ),
    ∀ G : BinGraph, IsRCG G →
      let x := encodeGraphBin G
      let bound := c * (x.length + 1) ^ k
      (HasHamiltonianCycle G → run M bound M.start (initTape x) = some true) ∧
      (¬ HasHamiltonianCycle G → run M bound M.start (initTape x) = some false)

/-! ### Sanity Theorems (Closed-Lune `RCG` vs Open-Lune `RNG` and `C₄` Hamiltonian Witness) -/

private def distSqZ (p q : ℤ × ℤ) : ℤ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private def liftPt (p : ℤ × ℤ) : ℝ × ℝ :=
  ((p.1 : ℝ), (p.2 : ℝ))

private theorem liftPt_inj : Function.Injective liftPt := by
  intro p q h
  have h1 : (p.1 : ℝ) = (q.1 : ℝ) := congrArg Prod.fst h
  have h2 : (p.2 : ℝ) = (q.2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

private theorem distSq_liftPt (p q : ℤ × ℤ) :
    distSq (liftPt p) (liftPt q) = (distSqZ p q : ℝ) := by
  dsimp only [distSq, distSqZ, liftPt]
  push_cast
  ring

private theorem inClosedLune_liftPt (p q r : ℤ × ℤ) :
    InClosedLune (liftPt p) (liftPt q) (liftPt r) ↔
      (distSqZ p r ≤ distSqZ p q ∧ distSqZ q r ≤ distSqZ p q) := by
  simp only [InClosedLune, distSq_liftPt, Int.cast_le]

private theorem inOpenLune_liftPt (p q r : ℤ × ℤ) :
    InOpenLune (liftPt p) (liftPt q) (liftPt r) ↔
      (distSqZ p r < distSqZ p q ∧ distSqZ q r < distSqZ p q) := by
  simp only [InOpenLune, distSq_liftPt, Int.cast_lt]

/-- 3-point integer coordinates `[(0, 0), (5, 0), (3, 4)]`. -/
def pts3Z (i : Fin 3) : ℤ × ℤ :=
  match i.val with
  | 0 => (0, 0)
  | 1 => (5, 0)
  | _ => (3, 4)

/-- 3-point embedding `[(0, 0), (5, 0), (3, 4)]` where `d(p₀, p₁) = d(p₀, p₂) = 5` and
`d(p₁, p₂) = √20 < 5`, separating closed-lune `RCG` from open-lune `RNG`. -/
def pts3 (i : Fin 3) : ℝ × ℝ :=
  liftPt (pts3Z i)

theorem pts3_inj : Function.Injective pts3 :=
  liftPt_inj.comp (by decide : Function.Injective pts3Z)

/-- 3-vertex graph with only the single edge `{1, 2}`. -/
abbrev edge12Graph : BinGraph where
  n := 3
  adj u v := (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1)
  loopless v := by
    rcases v with ⟨_ | _ | _ | m, hv⟩
    · rfl
    · rfl
    · rfl
    · omega
  symm u v := by
    rcases u with ⟨_ | _ | _ | mu, hu⟩ <;> rcases v with ⟨_ | _ | _ | mv, hv⟩
    all_goals first | omega | rfl

/-- Complete 3-vertex graph `K₃`. -/
abbrev k3Graph : BinGraph where
  n := 3
  adj u v := !(u.val == v.val)
  loopless v := by
    rcases v with ⟨_ | _ | _ | m, hv⟩
    · rfl
    · rfl
    · rfl
    · omega
  symm u v := by
    rcases u with ⟨_ | _ | _ | mu, hu⟩ <;> rcases v with ⟨_ | _ | _ | mv, hv⟩
    all_goals first | omega | rfl

/-- Exact closed-lune `RCG` characterization of `pts3 = [(0,0), (5,0), (3,4)]`:
ONLY `{1, 2}` is an edge, because `p₂ = (3, 4)` blocks `{0, 1}` (`25 ≤ 25 ∧ 20 ≤ 25`) and
`p₁ = (5, 0)` blocks `{0, 2}` (`25 ≤ 25 ∧ 20 ≤ 25`). -/
theorem pts3_rcg_edges (u v : Fin 3) :
    edge12Graph.adj u v = true ↔
      (u ≠ v ∧ ∀ w : Fin 3, w ≠ u → w ≠ v → ¬ InClosedLune (pts3 u) (pts3 v) (pts3 w)) := by
  simp only [pts3, inClosedLune_liftPt]
  exact (by decide : ∀ u v : Fin 3,
    edge12Graph.adj u v = true ↔
      (u ≠ v ∧ ∀ w : Fin 3, w ≠ u → w ≠ v →
        ¬ (distSqZ (pts3Z u) (pts3Z w) ≤ distSqZ (pts3Z u) (pts3Z v) ∧
           distSqZ (pts3Z v) (pts3Z w) ≤ distSqZ (pts3Z u) (pts3Z v)))) u v

/-- Under closed-lune `RCG`, `[(0,0), (5,0), (3,4)]` induces `edge12Graph`. -/
theorem edge12Graph_isRCG : IsRCG edge12Graph :=
  ⟨pts3, pts3_inj, pts3_rcg_edges⟩

/-- Under open-lune `RNG`, `[(0,0), (5,0), (3,4)]` induces `K₃` (no strict blockers). -/
theorem k3Graph_isRNG : IsRNG k3Graph := by
  refine ⟨pts3, pts3_inj, fun (u v : Fin 3) => ?_⟩
  simp only [pts3, inOpenLune_liftPt]
  exact (by decide : ∀ u v : Fin 3,
    k3Graph.adj u v = true ↔
      (u ≠ v ∧ ∀ w : Fin 3, w ≠ u → w ≠ v →
        ¬ (distSqZ (pts3Z u) (pts3Z w) < distSqZ (pts3Z u) (pts3Z v) ∧
           distSqZ (pts3Z v) (pts3Z w) < distSqZ (pts3Z u) (pts3Z v)))) u v

/-- `edge12Graph` has no Hamiltonian cycle since vertex `0` is isolated. -/
theorem edge12Graph_not_hamiltonian : ¬ HasHamiltonianCycle edge12Graph := by
  rintro ⟨_, π, ⟨_, hsurj⟩, hadj⟩
  rcases hsurj ⟨0, by decide⟩ with ⟨i, hi⟩
  have h := hadj i
  rw [hi] at h
  have h0 : ∀ v : Fin 3, edge12Graph.adj ⟨0, by decide⟩ v = false := fun v => by
    rcases v with ⟨_ | _ | _ | mv, hv⟩
    · rfl
    · rfl
    · rfl
    · omega
  rw [h0 _] at h
  cases h

/-- 4-point integer coordinates `[(0, 0), (2, 0), (0, 1), (2, 1)]`. -/
def pts4Z (i : Fin 4) : ℤ × ℤ :=
  match i.val with
  | 0 => (0, 0)
  | 1 => (2, 0)
  | 2 => (0, 1)
  | _ => (2, 1)

/-- 4-point rectangle embedding `[(0, 0), (2, 0), (0, 1), (2, 1)]`. -/
def pts4 (i : Fin 4) : ℝ × ℝ :=
  liftPt (pts4Z i)

theorem pts4_inj : Function.Injective pts4 :=
  liftPt_inj.comp (by decide : Function.Injective pts4Z)

/-- 4-cycle `C₄` with edges `{0, 1}, {1, 3}, {3, 2}, {2, 0}`. -/
def c4Adj (u v : Fin 4) : Bool :=
  (u.val == 0 && (v.val == 1 || v.val == 2)) ||
  (u.val == 1 && (v.val == 0 || v.val == 3)) ||
  (u.val == 2 && (v.val == 0 || v.val == 3)) ||
  (u.val == 3 && (v.val == 1 || v.val == 2))

abbrev c4Graph : BinGraph where
  n := 4
  adj := c4Adj
  loopless v := by
    rcases v with ⟨_ | _ | _ | _ | m, hv⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  symm u v := by
    rcases u with ⟨_ | _ | _ | _ | mu, hu⟩ <;> rcases v with ⟨_ | _ | _ | _ | mv, hv⟩
    all_goals first | omega | rfl

/-- Under closed-lune `RCG`, `[(0,0), (2,0), (0,1), (2,1)]` induces `C₄`. -/
theorem c4Graph_isRCG : IsRCG c4Graph := by
  refine ⟨pts4, pts4_inj, fun (u v : Fin 4) => ?_⟩
  simp only [pts4, inClosedLune_liftPt]
  exact (by decide : ∀ u v : Fin 4,
    c4Graph.adj u v = true ↔
      (u ≠ v ∧ ∀ w : Fin 4, w ≠ u → w ≠ v →
        ¬ (distSqZ (pts4Z u) (pts4Z w) ≤ distSqZ (pts4Z u) (pts4Z v) ∧
           distSqZ (pts4Z v) (pts4Z w) ≤ distSqZ (pts4Z u) (pts4Z v)))) u v

/-- Concrete Hamiltonian cycle permutation `0 → 1 → 3 → 2 → 0` for `c4Graph`. -/
def c4CyclePerm (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨2, by decide⟩

/-- `C₄` possesses the concrete Hamiltonian cycle `0 → 1 → 3 → 2 → 0`. -/
theorem c4Graph_hasHamiltonianCycle : HasHamiltonianCycle c4Graph := by
  refine ⟨by decide, c4CyclePerm, ⟨?_, ?_⟩, ?_⟩
  · exact (by decide : Function.Injective c4CyclePerm)
  · exact (by decide : Function.Surjective c4CyclePerm)
  · exact (by decide : ∀ i : Fin 4,
      c4Graph.adj (c4CyclePerm i) (c4CyclePerm ⟨(i.val + 1) % 4, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = true)

end DriveCurated.Batch222.TC1147
