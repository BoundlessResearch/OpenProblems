import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.FinCases

/-!
# TC1160: Complexity of Minimizing Inverse Geodesic Length (MinIGL) on Trees

Primary source:
  Serge Gaspers and Joshua Lau,
  "Minimizing and Computing the Inverse Geodesic Length on Trees",
  arXiv:1811.03836v2 [cs.DS] (28 Sep 2019), Abstract and Sections 1–2.
  URL: https://arxiv.org/abs/1811.03836

Verbatim open quote (arXiv:1811.03836v2, Abstract):
  "While MinIGL is W[1]-hard for parameter treewidth, and cannot be solved in 2^{o(k+n+m)}
  time, even on bipartite graphs with n vertices and m edges, the complexity status of the problem
  remains open in the case where G is a tree."

Formalization notes:
  - Retains the exact tree predicate `IsTree`, vertex deletion `deleteVertices`, division-free `n!`-scaled
    inverse geodesic length bound `ScaledIGLAtMost`, and `MinIGLOnTreesYes` from Batch 225
    `Domain6_TheoryCS.lean`.
  - Eliminates the unconstrained free `decodeTreeInst` parameter by introducing a standalone
    deterministic one-tape Turing machine (`TM`, `run`, `polyBound`, `InP`) and concrete
    self-delimiting binary instance encoding `encodeMinIGLInst`, proved injective in
    `encodeMinIGLInst_injective`.
  - Sanity theorems prove `encodeMinIGLInst_injective` and `minIGL_K2_budget1`.
-/

namespace DriveCurated.Batch225.TC1160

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

/-- Initial tape holding input `x : List Bool`. -/
def initTape (x : List Bool) : Tape :=
  match x with
  | [] => { left := [], head := .blank, right := [] }
  | b :: bs => { left := [], head := .bit b, right := bs.map .bit }

/-- Polynomial time bound `c * (n + 1)^d + c`. -/
def polyBound (c d n : ℕ) : ℕ :=
  c * (n + 1) ^ d + c

/-- Polynomial-time decidability (`P`). -/
def InP (L : Language) : Prop :=
  ∃ (c d : ℕ) (M : TM), ∀ x : List Bool,
    (L x → run M (polyBound c d x.length) M.start (initTape x) = some true) ∧
    (¬ L x → run M (polyBound c d x.length) M.start (initTape x) = some false)

/-! ### Prefix-Free Binary Encodings -/

/-- A binary encoding `enc` is prefix-injective if `enc a ++ r₁ = enc b ++ r₂` forces
    `a = b` and `r₁ = r₂`. -/
def PrefixInj {α : Type*} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

/-- Self-delimiting binary encoding of `ℕ`. -/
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

/-- Prefix-free encoding of `Fin n → α`. -/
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

/-! ### MinIGL on Trees (`arXiv:1811.03836v2`, Abstract & §1–2) -/

/-- A finite simple undirected graph on `Fin n`. -/
structure UGraph (n : ℕ) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Cardinality of a vertex subset. -/
def subsetSize {n : ℕ} (S : Fin n → Bool) : ℕ :=
  ((List.finRange n).filter (fun v => S v)).length

/-- Factorial helper. -/
def fact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- Walk of length `d` between `u` and `v` in `G`. -/
def HasPathOfLen {n : ℕ} (G : UGraph n) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | d + 1, u, v => ∃ w : Fin n, G.adj u w = true ∧ HasPathOfLen G d w v

/-- Number of undirected edges in `G`. -/
def edgeCount {n : ℕ} (G : UGraph n) : ℕ :=
  ((List.finRange n).flatMap (fun u =>
    (List.finRange n).filter (fun v => decide (u.val < v.val) && G.adj u v))).length

/-- A simple graph on `Fin n` is a tree iff it is nonempty, connected, and has `n - 1` edges. -/
def IsTree {n : ℕ} (G : UGraph n) : Prop :=
  n ≥ 1 ∧
  edgeCount G + 1 = n ∧
  ∀ u v : Fin n, ∃ d : ℕ, HasPathOfLen G d u v

/-- Graph obtained from `G` by deleting vertices in `S`. -/
def deleteVertices {n : ℕ} (G : UGraph n) (S : Fin n → Bool) : UGraph n where
  adj := fun u v => if S u || S v then false else G.adj u v
  symm := fun u v => by
    by_cases hu : S u = true <;> by_cases hv : S v = true <;> simp [hu, hv, G.symm u v]
  loopless := fun u => by
    by_cases hu : S u = true <;> simp [hu, G.loopless u]

/-- Shortest-path distance predicate `dist(G, u, v) = d`. -/
def ShortestDistIs {n : ℕ} (G : UGraph n) (u v : Fin n) (d : ℕ) : Prop :=
  HasPathOfLen G d u v ∧ ∀ d', d' < d → ¬ HasPathOfLen G d' u v

/-- Exact, division-free integer check `IGL(H) ≤ num / den` scaled by `n!`. -/
def ScaledIGLAtMost {n : ℕ} (H : UGraph n) (S : Fin n → Bool) (num den : ℕ) : Prop :=
  den ≥ 1 ∧
  ∃ (distMat termMat : Fin n → Fin n → ℕ),
    (∀ u v : Fin n, u.val < v.val →
      if S u || S v then distMat u v = 0 ∧ termMat u v = 0
      else
        (distMat u v = 0 ∧ termMat u v = 0 ∧ ∀ d, ¬ HasPathOfLen H d u v) ∨
        (distMat u v ≥ 1 ∧ distMat u v < n ∧ ShortestDistIs H u v (distMat u v) ∧
         termMat u v * distMat u v = fact n)) ∧
    let scale := fact n
    let scaledSum :=
      (List.finRange n).foldl (fun acc u =>
        acc + (List.finRange n).foldl (fun acc2 v =>
          if u.val < v.val then acc2 + termMat u v else acc2) 0) 0
    scaledSum * den ≤ num * scale

/-- Positive decision predicate for `MinIGL on Trees`: `T` is a tree and some `S` with
    `|S| ≤ k` achieves `IGL(T - S) ≤ num / den`. -/
def MinIGLOnTreesYes {n : ℕ} (T : UGraph n) (k num den : ℕ) : Prop :=
  IsTree T ∧
  ∃ S : Fin n → Bool,
    subsetSize S ≤ k ∧
    ScaledIGLAtMost (deleteVertices T S) S num den

/-- Bundle of a `MinIGL on Trees` decision instance `(T, k, num, den)`. -/
structure MinIGLInst where
  n : ℕ
  T : UGraph n
  k : ℕ
  num : ℕ
  den : ℕ

/-- Concrete prefix-free binary encoding of a `MinIGLInst`. -/
def encodeMinIGLInst (inst : MinIGLInst) : List Bool :=
  encodeNatPF inst.n ++ (encodeNatPF inst.k ++ (encodeNatPF inst.num ++ (encodeNatPF inst.den ++
    encodeFinFun (encodeFinFun encodeBoolPF inst.n) inst.n inst.T.adj)))

theorem encodeMinIGLInst_injective : Function.Injective encodeMinIGLInst := by
  intro i₁ i₂ heq
  rcases i₁ with ⟨n₁, ⟨adj₁, hs₁, hl₁⟩, k₁, num₁, den₁⟩
  rcases i₂ with ⟨n₂, ⟨adj₂, hs₂, hl₂⟩, k₂, num₂, den₂⟩
  dsimp only [encodeMinIGLInst] at heq
  have hnEq := prefixInj_encodeNatPF n₁ n₂ _ _ heq
  have hne : n₁ = n₂ := hnEq.1
  subst hne
  have hkEq := prefixInj_encodeNatPF k₁ k₂ _ _ hnEq.2
  have hke : k₁ = k₂ := hkEq.1
  subst hke
  have hnumEq := prefixInj_encodeNatPF num₁ num₂ _ _ hkEq.2
  have hnume : num₁ = num₂ := hnumEq.1
  subst hnume
  have hdenEq := prefixInj_encodeNatPF den₁ den₂ _ _ hnumEq.2
  have hdene : den₁ = den₂ := hdenEq.1
  subst hdene
  have hadj0 : encodeFinFun (encodeFinFun encodeBoolPF n₁) n₁ adj₁ ++ [] =
      encodeFinFun (encodeFinFun encodeBoolPF n₁) n₁ adj₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact hdenEq.2
  have hadjEq :=
    (prefixInj_encodeFinFun (prefixInj_encodeFinFun prefixInj_encodeBoolPF n₁) n₁
      adj₁ adj₂ [] [] hadj0).1
  subst hadjEq
  rfl

/-- Concrete binary decision language for `MinIGL on Trees`. -/
def MinIGLTreesLang : Language :=
  fun inp => ∃ inst : MinIGLInst, inp = encodeMinIGLInst inst ∧
    MinIGLOnTreesYes inst.T inst.k inst.num inst.den

/-- TC1160 Open Problem (`arXiv:1811.03836v2`, Abstract): Is `MinIGL` solvable in polynomial
    time on trees? -/
def MinIGLOnTreesInP : Prop :=
  InP MinIGLTreesLang

/-- Sanity theorem: `K₂` is a tree and deleting `1` vertex yields `IGL = 0 ≤ 0 / 1`. -/
theorem minIGL_K2_budget1 :
    let K2 : UGraph 2 := {
      adj := fun u v => decide (u ≠ v)
      symm := fun u v => by
        by_cases h : u = v
        · subst h; simp
        · have h' : v ≠ u := Ne.symm h
          simp [h, h']
      loopless := fun u => by simp
    }
    MinIGLOnTreesYes K2 1 0 1 := by
  intro K2
  refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
  · intro u v
    by_cases h : u = v
    · subst h; exact ⟨0, rfl⟩
    · exact ⟨1, v, by simp [K2, h], rfl⟩
  · refine ⟨fun v => decide (v.val = 0), by decide, by decide, (fun _ _ => 0), (fun _ _ => 0),
      ?_, by decide⟩
    intro u v huv
    have hu0 : u.val = 0 := by omega
    simp [hu0]

end DriveCurated.Batch225.TC1160
