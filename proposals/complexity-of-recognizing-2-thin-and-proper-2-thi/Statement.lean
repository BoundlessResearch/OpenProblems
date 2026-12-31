import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Equiv.Defs

/-!
# TC1155: Complexity of Recognizing `2`-Thin and Proper `2`-Thin Graphs

Primary source:
  Flavia Bonomo-Braberman and Gastón Abel Brito,
  "Intersection models and forbidden pattern characterizations for 2-thin and proper 2-thin graphs",
  Discrete Applied Mathematics (2023) / arXiv:2104.03937v2 [cs.DM] (1 Apr 2023),
  Abstract & Sections 1.2–1.3.
  URL: https://arxiv.org/abs/2104.03937

Follow-up context confirming openness:
  - Flavia Bonomo-Braberman, Ignacio Maqueda, and Nina Pardal,
    "Trees with proper thinness 2", arXiv:2505.11382v1 (16 May 2025).
  - Barbara Rivero, Eric Brandwein, and Flavia Bonomo-Braberman,
    "Proper thinness at most 2: threshold and trivially perfect graphs",
    arXiv:2611.23576v1 (17 Nov 2026), noting proper thinness complexity remains open even for cographs.

Verbatim open quote (arXiv:2104.03937v2, Abstract):
  "The complexity of recognizing 2-thin and proper 2-thin graphs is still open."

Formalization notes:
  - Standalone deterministic one-tape Turing machine (`TM`, `run`, `initTape`, `polyBound`, `InP`)
    eliminating free `encode` functions and `logBound` Word-RAM truncation from batch `Domain6`.
  - `FinGraph` represents a finite simple graph (`adj` symmetric and irreflexive).
  - `IsConsistent n adj k ord part` encodes Mannino et al.'s consistent ordering/partition
    condition (`r < s < t` and `part (ord r) = part (ord s)` and `adj (ord t) (ord r)` implies
    `adj (ord t) (ord s)`).
  - `IsKThin` and `IsProperKThin` (`ord` and reverse `Fin.revPerm.trans ord` both consistent)
    capture `thin(G) ≤ k` and `pthin(G) ≤ k` (`arXiv:2104.03937v2`, Section 1.2).
  - `encodeFinGraph` uses self-delimiting prefix-free binary encoding proved injective in
    `encodeFinGraph_injective`.
  - `TwoThinRecognitionInP` (`InP TwoThinLang`) and companion `ProperTwoThinRecognitionInP`
    (`InP ProperTwoThinLang`) formalize polynomial-time recognition for `2`-thin and
    proper `2`-thin graphs respectively.
  - Sanity theorems verify `encodeFinGraph_injective`, `emptyGraph_is2Thin`, and
    `completeGraph_isProper2Thin`.
-/

namespace DriveCurated.Batch224.TC1155

/-! ### Standalone Deterministic One-Tape Turing Machine (`InP`) -/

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

/-- `M` decides language `L` within time bound `T`. -/
def TimeRecognized (M : TM) (T : ℕ → ℕ) (L : Language) : Prop :=
  ∀ x : List Bool,
    (L x → run M (T x.length) M.start (initTape x) = some true) ∧
    (¬ L x → run M (T x.length) M.start (initTape x) = some false)

/-- Polynomial time bound `T(n) ≤ c * (n + 1)^k`. -/
def polyBound (T : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, T n ≤ c * (n + 1) ^ k

/-- Polynomial-time decidable languages (`P`). -/
def InP (L : Language) : Prop :=
  ∃ (M : TM) (T : ℕ → ℕ), polyBound T ∧ TimeRecognized M T L

/-! ### Self-Delimiting Binary Encoding of `FinGraph` -/

/-- A binary encoding `enc` is prefix-injective if `enc a ++ r₁ = enc b ++ r₂` forces `a = b`
and `r₁ = r₂`. -/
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
  | zero => simp [encodeNatPF, decodeNatPF]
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

/-- Prefix-injective single-bit encoding of `Bool`. -/
def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r₁ r₂ h
  cases a <;> cases b <;> simp_all [encodeBoolPF]

/-- Prefix-free encoding of `Fin n → α` using a prefix-injective element encoding `enc`. -/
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

/-! ### `k`-Thin and Proper `k`-Thin Graphs (`arXiv:2104.03937v2`, §§1.2–1.3) -/

/-- Finite simple graph encoded via a symmetric irreflexive adjacency matrix `adj`. -/
structure FinGraph where
  n : ℕ
  adj : Fin n → Fin n → Bool
  adj_symm : ∀ u v : Fin n, adj u v = adj v u
  adj_irrefl : ∀ v : Fin n, adj v v = false

/-- Canonical binary encoding of a `FinGraph`. -/
def encodeFinGraph (g : FinGraph) : List Bool :=
  encodeNatPF g.n ++ encodeFinFun (encodeFinFun encodeBoolPF g.n) g.n g.adj

theorem encodeFinGraph_injective : Function.Injective encodeFinGraph := by
  intro g₁ g₂ heq
  rcases g₁ with ⟨n₁, adj₁, hs₁, hi₁⟩
  rcases g₂ with ⟨n₂, adj₂, hs₂, hi₂⟩
  dsimp only [encodeFinGraph] at heq
  have hnEq := prefixInj_encodeNatPF n₁ n₂ _ _ heq
  have hne : n₁ = n₂ := hnEq.1
  subst hne
  have hadj0 : encodeFinFun (encodeFinFun encodeBoolPF n₁) n₁ adj₁ ++ [] =
      encodeFinFun (encodeFinFun encodeBoolPF n₁) n₁ adj₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact hnEq.2
  have hadjEq :=
    (prefixInj_encodeFinFun (prefixInj_encodeFinFun prefixInj_encodeBoolPF n₁) n₁
      adj₁ adj₂ [] [] hadj0).1
  subst hadjEq
  rfl

/-- An ordering `ord` (`ord 0, ..., ord (n-1)`) and `k`-partition `part` of `Fin n` are
*consistent* for `adj` if for all triples `r < s < t` with `part (ord r) = part (ord s)`,
an edge `(ord t, ord r)` forces the edge `(ord t, ord s)` (`arXiv:2104.03937v2`, §1.2). -/
def IsConsistent (n : ℕ) (adj : Fin n → Fin n → Bool) (k : ℕ)
    (ord : Equiv.Perm (Fin n)) (part : Fin n → Fin k) : Prop :=
  ∀ r s t : Fin n, r < s → s < t →
    part (ord r) = part (ord s) →
    adj (ord t) (ord r) = true →
    adj (ord t) (ord s) = true

/-- `G` is `k`-thin (`thin(G) ≤ k`) if there exist a vertex ordering and a `k`-partition of its
vertices that are consistent. -/
def IsKThin (n : ℕ) (adj : Fin n → Fin n → Bool) (k : ℕ) : Prop :=
  ∃ (ord : Equiv.Perm (Fin n)) (part : Fin n → Fin k), IsConsistent n adj k ord part

/-- `G` is *proper* `k`-thin (`pthin(G) ≤ k`) if there exist a vertex ordering `ord` and a
`k`-partition `part` such that both `ord` and its reverse `Fin.revPerm.trans ord` are consistent
with `part` (strongly consistent). -/
def IsProperKThin (n : ℕ) (adj : Fin n → Fin n → Bool) (k : ℕ) : Prop :=
  ∃ (ord : Equiv.Perm (Fin n)) (part : Fin n → Fin k),
    IsConsistent n adj k ord part ∧ IsConsistent n adj k (Fin.revPerm.trans ord) part

/-- Binary decision language of `2`-thin graphs. -/
def TwoThinLang : Language := fun x =>
  ∃ g : FinGraph, x = encodeFinGraph g ∧ IsKThin g.n g.adj 2

/-- Binary decision language of proper `2`-thin graphs. -/
def ProperTwoThinLang : Language := fun x =>
  ∃ g : FinGraph, x = encodeFinGraph g ∧ IsProperKThin g.n g.adj 2

/--
**Open Problem (`arXiv:2104.03937v2`, Abstract & Section 1.3):**
Can `2`-thin graphs be recognized in deterministic polynomial time (`InP`)?
-/
def TwoThinRecognitionInP : Prop :=
  InP TwoThinLang

/--
**Companion Open Problem (`arXiv:2104.03937v2`, Abstract & Section 1.3):**
Can proper `2`-thin graphs be recognized in deterministic polynomial time (`InP`)?
-/
def ProperTwoThinRecognitionInP : Prop :=
  InP ProperTwoThinLang

/-! ### Sanity Theorems -/

/-- Empty graph on `n` vertices is `2`-thin (`0`-edge case). -/
theorem emptyGraph_is2Thin (n : ℕ) : IsKThin n (fun _ _ => false) 2 := by
  refine ⟨Equiv.refl (Fin n), fun _ => (0 : Fin 2), fun r s t _ _ _ hadj => ?_⟩
  exact Bool.noConfusion hadj

/-- Complete graph `Kₙ` is proper `2`-thin (`Fin.revPerm.trans (Equiv.refl _)` preserves
distinctness of endpoints). -/
theorem completeGraph_isProper2Thin (n : ℕ) :
    IsProperKThin n (fun u v => decide (u ≠ v)) 2 := by
  refine ⟨Equiv.refl (Fin n), fun _ => (0 : Fin 2), ?_, ?_⟩
  · intro r s t _ hst _ _
    exact decide_eq_true (Fin.ne_of_gt hst)
  · intro r s t _ hst _ _
    have hne : (Fin.revPerm.trans (Equiv.refl (Fin n))) t ≠
        (Fin.revPerm.trans (Equiv.refl (Fin n))) s := by
      intro heq
      have hts := (Fin.revPerm.trans (Equiv.refl (Fin n))).injective heq
      exact Fin.ne_of_gt hst hts
    exact decide_eq_true hne

end DriveCurated.Batch224.TC1155
