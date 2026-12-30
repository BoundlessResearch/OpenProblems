import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

/-!
# DB961: Polynomial-Time Solvability of Optimal Generalized Binary Split Trees

Primary source:
  Marek Chrobak, Mordecai Golin, J. Ian Munro, and Neal E. Young,
  "On Huang and Wong's algorithm for generalized binary split trees",
  Acta Informatica 59(6):687–708 (2022) / arXiv:1901.03783v4 [cs.DS] (14 Feb 2022),
  Abstract & Sections 1–2.
  URL: https://arxiv.org/abs/1901.03783

Follow-up context:
  Marek Chrobak and Neal E. Young,
  "Classification via Two-Way Comparisons",
  WADS 2023 / ACM Transactions on Algorithms (2025) / arXiv:2302.09692v2,
  solved the related 2-way comparison decision tree problem (2WDT) in O(n^4) time while
  noting that GBSPLIT remains open.
  URL: https://arxiv.org/abs/2302.09692

Verbatim open quote (Abstract of arXiv:1901.03783v4):
  "Huang and Wong [8] proposed a polynomial-time dynamic-programming algorithm for computing
  optimal generalized binary split trees. We show that their algorithm is incorrect. Thus,
  it remains open whether such trees can be computed in polynomial time."

Formalization notes:
  - Standalone deterministic one-tape Turing machine (`TM`, `TimeRecognized`, `polyBound`, `InP`)
    decides binary strings over `{false, true}*`.
  - `GBST n` formalizes Generalized Binary Split Trees on `n` ordered keys `Fin n` (§1–§2 of
    `arXiv:1901.03783v4`): each internal node stores an equality-test key `eqKey : Fin n` and a
    split key `splitKey : Fin n`. Searching for `v : Fin n` halts at the node if `v = eqKey`, and
    otherwise recurses left if `v < splitKey` or right if `¬ (v < splitKey)`.
  - `GBST.IsValid` enforces `nodeCount = n` and termination of every key `v : Fin n` at its
    equality node (`(t.searchDepth v).isSome = true`), ensuring a bijection between nodes and keys.
  - `GBST.searchCost t w` equals `∑ v : Fin n, w v * t.keyDepth v`, matching the exact node-visit
    cost of §1–§2 (`opt(I, H) = p(I \ H) + opt(left) + opt(right)`).
  - `encodeGBSTBin` uses self-delimiting prefix-free binary natural-number encoding (`encodeNatPF`,
    `encodeFinFun`) proved injective in `encodeGBSTBin_injective`, avoiding word-RAM `wordBits`
    collapse.
  - `OptimalGBSTInP` states polynomial-time decidability (`InP OptimalGBSTLang`).
  - Sanity theorems prove `encodeGBSTBin_injective` and verify a concrete `n = 2` witness
    (`sampleWeights2 = [3, 5]` has optimal cost `11`, achievable for `budget = 11` and
    impossible for `budget = 10`).
-/

namespace DriveCurated.Batch223.DB961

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

/-! ### Self-Delimiting Binary Encoding of `GBSTInstance` -/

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

/-- Prefix-free encoding of a finite vector `Fin n → α` using a prefix-injective element
encoding `enc`. -/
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

/-! ### Generalized Binary Split Trees (`arXiv:1901.03783v4`, §§1–2) -/

/-- Generalized binary split tree on `n` ordered keys `Fin n`. Each internal node holds an
equality-test key `eqKey` and a split key `splitKey`. -/
inductive GBST (n : ℕ) where
  | empty : GBST n
  | node (eqKey splitKey : Fin n) (left right : GBST n) : GBST n
  deriving DecidableEq, Repr

/-- Number of internal nodes in a `GBST`. -/
def GBST.nodeCount {n : ℕ} : GBST n → ℕ
  | .empty => 0
  | .node _ _ l r => l.nodeCount + r.nodeCount + 1

/-- Number of nodes visited when searching for query key `v : Fin n` (`none` if the search
reaches `.empty` without matching `v`). -/
def GBST.searchDepth {n : ℕ} (v : Fin n) : GBST n → Option ℕ
  | .empty => none
  | .node eqKey splitKey l r =>
      if v = eqKey then some 1
      else
        let sub := if v < splitKey then l.searchDepth v else r.searchDepth v
        sub.map (· + 1)

/-- Correctness of a `GBST` for `Fin n` (§1): `t` has exactly `n` nodes and the search for
every query key `v : Fin n` halts at a node whose equality-test key is `v`. -/
def GBST.IsValid {n : ℕ} (t : GBST n) : Prop :=
  t.nodeCount = n ∧ ∀ v : Fin n, (t.searchDepth v).isSome = true

/-- Node-visit depth of key `v` in `t` (`0` if unreachable). -/
def GBST.keyDepth {n : ℕ} (v : Fin n) (t : GBST n) : ℕ :=
  (t.searchDepth v).getD 0

/-- Exact weighted search cost `∑_{v < n} w(v) * depth(v)` (`arXiv:1901.03783v4`, §§1–2). -/
def GBST.searchCost {n : ℕ} (t : GBST n) (w : Fin n → ℕ) : ℕ :=
  ∑ v : Fin n, w v * t.keyDepth v

/-- Decision instance of Optimal Generalized Binary Split Tree (`GBSPLIT`): `n ≥ 1` ordered
keys with non-negative integer weights `weights : Fin n → ℕ` and cost budget `budget`. -/
structure GBSTInstance where
  n : ℕ
  hn : 1 ≤ n
  weights : Fin n → ℕ
  budget : ℕ

/-- Self-delimiting binary encoding of a `GBSTInstance`. -/
def encodeGBSTBin (inst : GBSTInstance) : List Bool :=
  encodeNatPF inst.n ++ encodeNatPF inst.budget ++
    encodeFinFun encodeNatPF inst.n inst.weights

theorem encodeGBSTBin_injective : Function.Injective encodeGBSTBin := by
  intro i₁ i₂ heq
  rcases i₁ with ⟨n₁, hn₁, w₁, b₁⟩
  rcases i₂ with ⟨n₂, hn₂, w₂, b₂⟩
  dsimp only [encodeGBSTBin] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  have hnEq := prefixInj_encodeNatPF n₁ n₂ _ _ heq
  have htail1 := hnEq.2
  have hne : n₁ = n₂ := hnEq.1
  subst hne
  have hbEq := prefixInj_encodeNatPF b₁ b₂ _ _ htail1
  have htail2 := hbEq.2
  have hbe : b₁ = b₂ := hbEq.1
  subst hbe
  have hwEq : encodeFinFun encodeNatPF n₁ w₁ ++ [] =
      encodeFinFun encodeNatPF n₁ w₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact htail2
  have hw := (prefixInj_encodeFinFun prefixInj_encodeNatPF n₁ w₁ w₂ [] [] hwEq).1
  subst hw
  rfl

/-- Decision predicate: there exists a valid `GBST` for `inst` of total search cost at most
`inst.budget`. -/
def HasOptimalGBSTLe (inst : GBSTInstance) : Prop :=
  ∃ t : GBST inst.n, t.IsValid ∧ t.searchCost inst.weights ≤ inst.budget

/-- Binary decision language for `GBSPLIT`. -/
def OptimalGBSTLang : Language := fun x =>
  ∃ inst : GBSTInstance, x = encodeGBSTBin inst ∧ HasOptimalGBSTLe inst

/--
**Open Problem (`arXiv:1901.03783v4`, Abstract):**
Can an optimal generalized binary split tree (`GBSPLIT`) be computed / decided in deterministic
polynomial time (`InP`)?
-/
def OptimalGBSTInP : Prop :=
  InP OptimalGBSTLang

/-! ### Sanity Theorems (`n = 2` Witness) -/

/-- Sample 2-key weights: `w(0) = 3`, `w(1) = 5`. -/
def sampleWeights2 : Fin 2 → ℕ :=
  fun i => if i.val = 0 then 3 else 5

/-- Sample 2-key `GBSPLIT` instance with budget `B`. -/
def sampleInst2 (budget : ℕ) : GBSTInstance where
  n := 2
  hn := by decide
  weights := sampleWeights2
  budget := budget

/-- Optimal 2-key `GBST` putting key `1` (weight `5`) at the root with split key `1` and
key `0` (weight `3`) as its left child. -/
def sampleTree2 : GBST 2 :=
  .node ⟨1, by decide⟩ ⟨1, by decide⟩
    (.node ⟨0, by decide⟩ ⟨0, by decide⟩ .empty .empty)
    .empty

theorem sampleTree2_valid : sampleTree2.IsValid := by
  refine ⟨rfl, fun v => ?_⟩
  rcases v with ⟨_ | _ | m, hm⟩
  · have hv : (⟨0, hm⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
    rw [hv]
    rfl
  · have hv : (⟨1, hm⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
    rw [hv]
    rfl
  · omega

theorem sampleTree2_cost : sampleTree2.searchCost sampleWeights2 = 11 := by
  dsimp only [GBST.searchCost]
  rw [Fin.sum_univ_two]
  have hw0 : sampleWeights2 0 = 3 := rfl
  have hw1 : sampleWeights2 1 = 5 := rfl
  have hd0 : sampleTree2.keyDepth 0 = 2 := rfl
  have hd1 : sampleTree2.keyDepth 1 = 1 := rfl
  rw [hw0, hw1, hd0, hd1]

/-- Sanity check 1: budget `11` is achievable on `sampleWeights2 = [3, 5]`. -/
theorem sampleInst2_budget11_yes : HasOptimalGBSTLe (sampleInst2 11) :=
  ⟨sampleTree2, sampleTree2_valid, le_of_eq sampleTree2_cost⟩

/-- Sanity check 2: no valid 2-key `GBST` on `sampleWeights2 = [3, 5]` has cost `≤ 10`. -/
theorem sampleInst2_budget10_no : ¬ HasOptimalGBSTLe (sampleInst2 10) := by
  rintro ⟨t, ⟨hcnt, hsome⟩, hcost⟩
  dsimp only [sampleInst2] at hcnt hsome hcost
  cases t with
  | empty =>
      dsimp [GBST.nodeCount] at hcnt
      omega
  | node eqKey splitKey l r =>
      have hsearchPos : ∀ (u : Fin 2) (sub : GBST 2) (d : ℕ),
          sub.searchDepth u = some d → 1 ≤ d := by
        intro u sub d hd
        cases sub with
        | empty =>
            dsimp only [GBST.searchDepth] at hd
            cases hd
        | node e s l' r' =>
            dsimp only [GBST.searchDepth] at hd
            by_cases he : u = e
            · simp [he] at hd
              omega
            · simp [he] at hd
              by_cases hlt : u < s
              · simp [hlt] at hd
                cases hsub : l'.searchDepth u with
                | none => simp [hsub] at hd
                | some m =>
                    simp [hsub] at hd
                    omega
              · simp [hlt] at hd
                cases hsub : r'.searchDepth u with
                | none => simp [hsub] at hd
                | some m =>
                    simp [hsub] at hd
                    omega
      have hdepthGe2 : ∀ u : Fin 2, u ≠ eqKey →
          2 ≤ (GBST.node eqKey splitKey l r).keyDepth u := by
        intro u hne
        have husome := hsome u
        cases hd : (GBST.node eqKey splitKey l r).searchDepth u with
        | none =>
            rw [hd] at husome
            cases husome
        | some d =>
            have hsearch := hd
            dsimp only [GBST.searchDepth] at hsearch
            simp [hne] at hsearch
            dsimp only [GBST.keyDepth]
            rw [hd]
            change 2 ≤ d
            by_cases hlt : u < splitKey
            · simp [hlt] at hsearch
              cases hsub : l.searchDepth u with
              | none => simp [hsub] at hsearch
              | some m =>
                  simp [hsub] at hsearch
                  have hm1 := hsearchPos u l m hsub
                  omega
            · simp [hlt] at hsearch
              cases hsub : r.searchDepth u with
              | none => simp [hsub] at hsearch
              | some m =>
                  simp [hsub] at hsearch
                  have hm1 := hsearchPos u r m hsub
                  omega
      have hdepthGe1 : ∀ u : Fin 2,
          1 ≤ (GBST.node eqKey splitKey l r).keyDepth u := by
        intro u
        have husome := hsome u
        cases hd : (GBST.node eqKey splitKey l r).searchDepth u with
        | none =>
            rw [hd] at husome
            cases husome
        | some d =>
            dsimp only [GBST.keyDepth]
            rw [hd]
            change 1 ≤ d
            exact hsearchPos u _ d hd
      dsimp only [GBST.searchCost] at hcost
      rw [Fin.sum_univ_two] at hcost
      have hw0 : sampleWeights2 0 = 3 := rfl
      have hw1 : sampleWeights2 1 = 5 := rfl
      rw [hw0, hw1] at hcost
      rcases eqKey with ⟨_ | _ | m, hm⟩
      · have h1ne : (1 : Fin 2) ≠ ⟨0, hm⟩ := fun h => by
          have hv := congrArg Fin.val h
          simp at hv
        have hd1 := hdepthGe2 1 h1ne
        have hd0 := hdepthGe1 0
        omega
      · have h0ne : (0 : Fin 2) ≠ ⟨1, hm⟩ := fun h => by
          have hv := congrArg Fin.val h
          simp at hv
        have hd0 := hdepthGe2 0 h0ne
        have hd1 := hdepthGe1 1
        omega
      · dsimp [sampleInst2] at hm
        omega

end DriveCurated.Batch223.DB961
