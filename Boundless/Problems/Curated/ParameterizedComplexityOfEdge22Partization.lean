import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Notation

/-!
# DB963: Parameterized Complexity of Edge (2,2)-Partization

Primary source:
  Sudeshna Kolay and Fahad Panolan,
  "Parameterized Algorithms for Deletion to (r, \ell)-graphs",
  FSTTCS 2015 (LIPIcs 45, 420–433) / arXiv:1504.08120v1 [cs.CC] (30 Apr 2015),
  Abstract, Section 1 & Figure 2.
  URL: https://arxiv.org/abs/1504.08120

Verbatim open quote (arXiv:1504.08120v1, Abstract):
  "We almost complete the parameterized complexity dichotomy for these problems. Only the
  parameterized complexity of Edge (2,2)-Partization remains open."

Formalization notes:
  - Standalone deterministic one-tape Turing machine (`TM`, `run`, `initTape`,
    `IsComputableNatFun`, `InFPT`) decides binary strings `{false, true}*` with explicit
    computable parameter overhead `f (param x) * (x.length + 1) ^ d + c`.
  - Eliminates the batch `Domain5` defects (free `encode` function and `logBound` workspace
    truncation) by defining a canonical self-delimiting binary encoding `encodeEdge22Inst`
    proved injective in `encodeEdge22Inst_injective`, with decoded parameter `k` certified by
    `decodeParam_encodeEdge22Inst`.
  - `IsTwoTwoGraph n adj` captures Definition 1 of `arXiv:1504.08120v1` for `(r, ℓ) = (2, 2)`:
    vertex partition into `2` independent sets (colors `0, 1`) and `2` cliques (colors `2, 3`).
  - `IsYesEdge22 inst` asks for a set `F` of at most `inst.k` edges of `inst` whose deletion
    yields a `(2,2)`-graph.
  - `Edge22PartizationInFPT` states whether `Edge (2,2)-Partization` parameterized by `k` lies
    in `FPT`.
  - Sanity theorems prove `encodeEdge22Inst_injective`, `decodeParam_encodeEdge22Inst`,
    `emptyGraph_isYesEdge22`, and `bipartite_isTwoTwoGraph`.
-/

namespace DriveCurated.Batch224.DB963

/-! ### Standalone Deterministic One-Tape Turing Machine (`InFPT`) -/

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

/-- Execute `M` for at most `fuel` steps, returning `some true` in accept, `some false` in
reject, or `none` if the fuel bound expires before halting. -/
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

/-! ### Self-Delimiting Prefix-Free Binary Encodings -/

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

/-- Read contiguous output bits rightward from the head until the first non-bit cell. -/
def readBitsRight (head : Cell) (right : List Cell) : List Bool :=
  match head with
  | .bit b =>
      b :: match right with
        | [] => []
        | c :: cs => readBitsRight c cs
  | .blank => []

/-- Run `M` up to `fuel` steps to compute a bitstring function output from its halting tape. -/
def runFun (M : TM) : ℕ → Fin M.numStates → Tape → Option (List Bool)
  | 0, _, _ => none
  | fuel + 1, s, t =>
      if s = M.accept then some (readBitsRight t.head t.right)
      else if s = M.reject then some []
      else
        let ins := M.step s t.head
        runFun M fuel ins.nextState (move ins.dir { t with head := ins.write })

/-- A function `f : ℕ → ℕ` is Turing-computable if some halting TM maps `encodeNatPF k` to
`encodeNatPF (f k)` for every `k : ℕ`. -/
def IsComputableNatFun (f : ℕ → ℕ) : Prop :=
  ∃ M : TM, ∀ k : ℕ, ∃ steps : ℕ,
    runFun M steps M.start (initTape (encodeNatPF k)) = some (encodeNatPF (f k))

/-- Fixed-parameter tractability (`FPT`) with respect to parameter extractor `param : List Bool → ℕ`:
there exist a deterministic TM `M`, a computable function `f : ℕ → ℕ`, and constants `c, d : ℕ`
such that `M` decides `L x` within `f (param x) * (x.length + 1) ^ d + c` steps. -/
def InFPT (L : Language) (param : List Bool → ℕ) : Prop :=
  ∃ (M : TM) (f : ℕ → ℕ) (c d : ℕ),
    IsComputableNatFun f ∧
    ∀ x : List Bool,
      let bound := f (param x) * (x.length + 1) ^ d + c
      (L x → run M bound M.start (initTape x) = some true) ∧
      (¬ L x → run M bound M.start (initTape x) = some false)

/-! ### `(2,2)`-Graphs and `Edge (2,2)-Partization` (`arXiv:1504.08120v1`, Def. 1 & §1) -/

/-- A simple graph on `Fin n` (given by a symmetric irreflexive adjacency matrix `adj`) is a
`(2,2)`-graph if `Fin n` partitions into `2` independent sets (`col = 0, 1`) and `2` cliques
(`col = 2, 3`). -/
def IsTwoTwoGraph (n : ℕ) (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ col : Fin n → Fin 4, ∀ u v : Fin n, u ≠ v →
    (((col u = 0 ∧ col v = 0) ∨ (col u = 1 ∧ col v = 1)) → adj u v = false) ∧
    (((col u = 2 ∧ col v = 2) ∨ (col u = 3 ∧ col v = 3)) → adj u v = true)

/-- Instance `(G, k)` of `Edge (2,2)-Partization`. -/
structure Edge22Inst where
  n : ℕ
  k : ℕ
  adj : Fin n → Fin n → Bool
  adj_symm : ∀ u v : Fin n, adj u v = adj v u
  adj_irrefl : ∀ v : Fin n, adj v v = false

/-- Positive decision predicate: there exists a set `F` of at most `inst.k` edges of `inst`
whose deletion produces a `(2,2)`-graph. -/
def IsYesEdge22 (inst : Edge22Inst) : Prop :=
  ∃ F : Finset (Sym2 (Fin inst.n)),
    F.card ≤ inst.k ∧
    (∀ e ∈ F, ∃ u v : Fin inst.n, e = s(u, v) ∧ inst.adj u v = true) ∧
    IsTwoTwoGraph inst.n (fun u v => inst.adj u v && decide (s(u, v) ∉ F))

/-- Canonical self-delimiting binary encoding of an `Edge22Inst` with parameter `k` first. -/
def encodeEdge22Inst (inst : Edge22Inst) : List Bool :=
  encodeNatPF inst.k ++ encodeNatPF inst.n ++
    encodeFinFun (encodeFinFun encodeBoolPF inst.n) inst.n inst.adj

theorem encodeEdge22Inst_injective : Function.Injective encodeEdge22Inst := by
  intro i₁ i₂ heq
  rcases i₁ with ⟨n₁, k₁, adj₁, hs₁, hi₁⟩
  rcases i₂ with ⟨n₂, k₂, adj₂, hs₂, hi₂⟩
  dsimp only [encodeEdge22Inst] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  have hkEq := prefixInj_encodeNatPF k₁ k₂ _ _ heq
  have hke : k₁ = k₂ := hkEq.1
  subst hke
  have hnEq := prefixInj_encodeNatPF n₁ n₂ _ _ hkEq.2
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

/-- Parameter extractor reading the leading prefix-free encoded `k` from a binary string. -/
def decodeParam (x : List Bool) : ℕ :=
  match decodeNatPF x with
  | some (k, _) => k
  | none => 0

theorem decodeParam_encodeEdge22Inst (inst : Edge22Inst) :
    decodeParam (encodeEdge22Inst inst) = inst.k := by
  dsimp only [decodeParam, encodeEdge22Inst]
  rw [List.append_assoc, decodeNatPF_encodeNatPF]

/-- Binary decision language for `Edge (2,2)-Partization`. -/
def Edge22Lang : Language := fun x =>
  ∃ inst : Edge22Inst, x = encodeEdge22Inst inst ∧ IsYesEdge22 inst

/--
**Open Problem (`arXiv:1504.08120v1`, Abstract, Section 1 & Figure 2):**
Is `Edge (2,2)-Partization` parameterized by `k` fixed-parameter tractable (`InFPT`)?
-/
def Edge22PartizationInFPT : Prop :=
  InFPT Edge22Lang decodeParam

/-! ### Sanity Theorems -/

/-- Empty graph on `n` vertices. -/
def emptyEdge22Inst (n k : ℕ) : Edge22Inst where
  n := n
  k := k
  adj := fun _ _ => false
  adj_symm _ _ := rfl
  adj_irrefl _ := rfl

/-- Every empty graph is a positive instance of `Edge (2,2)-Partization` for any `k ≥ 0`. -/
theorem emptyGraph_isYesEdge22 (n k : ℕ) : IsYesEdge22 (emptyEdge22Inst n k) := by
  refine ⟨∅, Nat.zero_le k, fun _ he => False.elim (Finset.notMem_empty _ he), ?_⟩
  refine ⟨fun _ => (0 : Fin 4), fun u v _ => ⟨fun _ => rfl, ?_⟩⟩
  rintro (⟨h2, _⟩ | ⟨h3, _⟩)
  · simp at h2
  · simp at h3

/-- Every `2`-colorable (bipartite) simple graph is a `(2,2)`-graph. -/
theorem bipartite_isTwoTwoGraph (n : ℕ) (adj : Fin n → Fin n → Bool)
    (hcol : ∃ c : Fin n → Bool, ∀ u v : Fin n, u ≠ v → c u = c v → adj u v = false) :
    IsTwoTwoGraph n adj := by
  rcases hcol with ⟨c, hc⟩
  refine ⟨fun v => if c v then (0 : Fin 4) else (1 : Fin 4), fun u v huv => ⟨?_, ?_⟩⟩
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
    · cases hcu : c u <;> cases hcv : c v
      · simp [hcu] at hu
      · simp [hcu] at hu
      · simp [hcv] at hv
      · exact hc u v huv (by rw [hcu, hcv])
    · cases hcu : c u <;> cases hcv : c v
      · exact hc u v huv (by rw [hcu, hcv])
      · simp [hcv] at hv
      · simp [hcu] at hu
      · simp [hcu] at hu
  · intro h23
    cases hcu : c u <;> rcases h23 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [hcu] at h

end DriveCurated.Batch224.DB963
