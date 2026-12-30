import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.NormNum

/-!
# DB956: Optimality of the Fourth-Root Exponent for Complete Minimum Quartet Inconsistency

Primary source:
  Chuang-Chieh Lin,
  "A logarithm-free subexponential algorithm for minimum quartet inconsistency",
  Information Processing Letters / arXiv:2611.01569v1 [cs.DS] (1 Nov 2026),
  Abstract, Section 1, Section 2.1, Section 5, and Section 6.
  URL: https://arxiv.org/abs/2611.01569

Verbatim open quote (Abstract):
  "We give a deterministic algorithm for complete, unweighted minimum quartet inconsistency
  (MQI) with time and space 2^{O(k^{1/4})} + n^{O(1)}, where n is the number of taxa and k
  is the allowed number of quartet disagreements. ... The optimality of the fourth-root
  exponent remains open."

Section 5 (Generic ETH consequences):
  "We leave open whether complete MQI has an algorithm with running time
  2^{o(k^{1/4})} n^{O(1)}."

Formalization notes:
  - Standalone deterministic one-tape Turing machine (`TM`, `run`, `initTape`) decides binary
    strings over `{false, true}*`.
  - `CompleteMQIInstance` represents complete unweighted MQI inputs on `n ≥ 4` taxa (`Fin n`),
    disagreement budget `k : ℕ`, and a full quartet table `Q` assigning a unique resolved
    topology (`QuartetTopo`: `ab | cd`, `ac | bd`, or `ad | bc`) to every ordered 4-subset
    `a < b < c < d`.
  - Unrooted binary phylogenetic trees on leaf set `Fin n` (`n ≥ 4`) are represented canonically
    via permanent outgroup `0` attached to the root of a full rooted binary tree `RootedBinTree n`
    whose leaf list is a permutation of `(List.finRange n).tail` (`{1, ..., n - 1}`), matching
    Section 2.1 of `arXiv:2611.01569`.
  - `treeDisplaysQuartet` checks the displayed 2|2 split on `{a, b, c, d}`, and
    `disagreementCount` counts the four-taxon subsets on which `Q` disagrees with the tree.
  - `encodeMQIBin` provides a self-delimiting prefix-free binary encoding proved injective in
    `encodeMQIBin_injective`.
  - `CompleteMQISubFourthRootTM` asks for a deterministic TM deciding `CompleteMQIYes` in
    `2^{o(k^{1/4})} * (|x| + 1)^{O(1)}` time (explicitly `c * 2^(g inst.k) * (x.length + 1)^d + c`
    with `∀ eps ≥ 1, ∃ K0, ∀ k ≥ K0, (eps * g k)^4 ≤ k`), and rejecting malformed bitstrings in
    polynomial time.
  - Sanity theorems prove `run_mono`, `encodeMQIBin_injective`, and concrete `n = 4` witnesses
    (`t4_ab_valid`, `t4_ad_valid`, `sampleInst4_ab_yes`, `sampleInst4_ad_yes`, and
    `sampleInst4_t4_ab_disagrees_ad`).
-/

namespace DriveCurated.Batch222.DB956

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

/-! ### Complete Unweighted MQI Instances and Unrooted Binary Phylogenetic Trees (§1, §2.1) -/

/-- The three resolved quartet topologies on a 4-taxon subset `{a, b, c, d}` (`a < b < c < d`). -/
inductive QuartetTopo where
  | ab_cd
  | ac_bd
  | ad_bc
  deriving DecidableEq, Repr

/-- Complete unweighted Minimum Quartet Inconsistency instance (`n ≥ 4` taxa, budget `k`, and
full quartet system `Q` assigning a unique topology to every 4-subset `a < b < c < d`). -/
structure CompleteMQIInstance where
  n : ℕ
  hn : 4 ≤ n
  k : ℕ
  Q : ∀ a b c d : Fin n, a < b → b < c → c < d → QuartetTopo

/-- Full rooted binary tree on leaf labels in `Fin n`. Pairing with permanent outgroup `0`
attached to the root gives a canonical representation of unrooted binary phylogenetic trees on
`Fin n` (`n ≥ 4`, matching `arXiv:2611.01569` §2.1). -/
inductive RootedBinTree (n : ℕ) where
  | leaf (x : Fin n) : RootedBinTree n
  | node (left right : RootedBinTree n) : RootedBinTree n
  deriving DecidableEq, Repr

/-- Left-to-right list of leaf labels of a `RootedBinTree`. -/
def RootedBinTree.leaves {n : ℕ} : RootedBinTree n → List (Fin n)
  | .leaf x => [x]
  | .node l r => l.leaves ++ r.leaves

/-- `t` (together with outgroup `0` attached to its root) is a valid unrooted binary phylogenetic
tree on `Fin n` iff `t.leaves` is a permutation of `(List.finRange n).tail` (`{1, ..., n - 1}`). -/
def IsValidTree {n : ℕ} (t : RootedBinTree n) : Prop :=
  t.leaves.Perm (List.finRange n).tail

/-- Check whether taxon `x` occurs in subtree `t`. -/
def RootedBinTree.contains {n : ℕ} (x : Fin n) : RootedBinTree n → Bool
  | .leaf y => x == y
  | .node l r => l.contains x || r.contains x

/-- Check whether `t` has a subtree containing both `x₁, x₂` and neither `y₁, y₂`. When `t` is
a valid tree with permanent outgroup `0` (`0 ∉ t.leaves`), the union of this condition and its
complement check characterizes displaying the 2|2 split `{x₁, x₂} | {y₁, y₂}`. -/
def RootedBinTree.hasCluster {n : ℕ} :
    RootedBinTree n → Fin n → Fin n → Fin n → Fin n → Bool
  | .leaf _, _, _, _, _ => false
  | .node l r, x₁, x₂, y₁, y₂ =>
      let here := (l.contains x₁ || r.contains x₁) && (l.contains x₂ || r.contains x₂) &&
        !(l.contains y₁ || r.contains y₁) && !(l.contains y₂ || r.contains y₂)
      here || l.hasCluster x₁ x₂ y₁ y₂ || r.hasCluster x₁ x₂ y₁ y₂

/-- `true` iff the unrooted binary tree `(0, t)` displays `topo` on `{a, b, c, d}`. -/
def treeDisplaysQuartet {n : ℕ} (t : RootedBinTree n) (a b c d : Fin n) : QuartetTopo → Bool
  | .ab_cd => t.hasCluster a b c d || t.hasCluster c d a b
  | .ac_bd => t.hasCluster a c b d || t.hasCluster b d a c
  | .ad_bc => t.hasCluster a d b c || t.hasCluster b c a d

/-- Total quartet disagreement `d(Q, T) = ∑_{a < b < c < d} 1[Q({a,b,c,d}) ≠ T|_{{a,b,c,d}}]`. -/
def disagreementCount (inst : CompleteMQIInstance) (t : RootedBinTree inst.n) : ℕ :=
  (List.finRange inst.n).foldl (fun acc a =>
    (List.finRange inst.n).foldl (fun acc b =>
      if hab : a < b then
        (List.finRange inst.n).foldl (fun acc c =>
          if hbc : b < c then
            (List.finRange inst.n).foldl (fun acc d =>
              if hcd : c < d then
                if treeDisplaysQuartet t a b c d (inst.Q a b c d hab hbc hcd) then acc
                else acc + 1
              else acc) acc
          else acc) acc
      else acc) acc) 0

/-- Yes-instance predicate for Complete Unweighted MQI: some unrooted binary phylogenetic tree
on `Fin inst.n` has at most `inst.k` quartet disagreements with `inst.Q`. -/
def CompleteMQIYes (inst : CompleteMQIInstance) : Prop :=
  ∃ t : RootedBinTree inst.n, IsValidTree t ∧ disagreementCount inst t ≤ inst.k

/-! ### Self-Delimiting Binary Encoding `encodeMQIBin` and Injectivity -/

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

/-- Fixed-length 2-bit encoding of a resolved quartet topology. -/
def encodeTopo : QuartetTopo → List Bool
  | .ab_cd => [false, false]
  | .ac_bd => [false, true]
  | .ad_bc => [true, false]

theorem prefixInj_encodeTopo : PrefixInj encodeTopo := by
  intro a b r₁ r₂ heq
  cases a <;> cases b <;> simp [encodeTopo] at heq
  · exact ⟨rfl, heq⟩
  · exact ⟨rfl, heq⟩
  · exact ⟨rfl, heq⟩

/-- Canonical concatenation of `Fin n`-indexed bitstrings. -/
def encodeFinIdx : ∀ n : ℕ, (Fin n → List Bool) → List Bool
  | 0, _ => []
  | n + 1, f =>
      f ⟨0, Nat.zero_lt_succ n⟩ ++
      encodeFinIdx n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem encodeFinIdx_prefix_eq :
    ∀ (n : ℕ) (f g : Fin n → List Bool) (P : Fin n → Prop) (r₁ r₂ : List Bool),
      (∀ i : Fin n, ∀ s₁ s₂ : List Bool, f i ++ s₁ = g i ++ s₂ → P i ∧ s₁ = s₂) →
      encodeFinIdx n f ++ r₁ = encodeFinIdx n g ++ r₂ →
      (∀ i : Fin n, P i) ∧ r₁ = r₂
  | 0, _, _, _, r₁, r₂, _, heq => by
      dsimp only [encodeFinIdx, List.nil_append] at heq
      exact ⟨fun i => Fin.elim0 i, heq⟩
  | n + 1, f, g, P, r₁, r₂, hstep, heq => by
      dsimp only [encodeFinIdx] at heq
      rw [List.append_assoc, List.append_assoc] at heq
      have h0 := hstep ⟨0, Nat.zero_lt_succ n⟩ _ _ heq
      have hrest := encodeFinIdx_prefix_eq n
        (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        r₁ r₂
        (fun i s₁ s₂ hs => hstep ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ s₁ s₂ hs)
        h0.2
      refine ⟨fun i => ?_, hrest.2⟩
      rcases i with ⟨_ | m, hv⟩
      · exact h0.1
      · exact hrest.1 ⟨m, Nat.lt_of_succ_lt_succ hv⟩

/-- Canonical bitstring encoding of a complete quartet table `Q` over `a < b < c < d`. -/
def encodeMQITable {n : ℕ}
    (Q : ∀ a b c d : Fin n, a < b → b < c → c < d → QuartetTopo) : List Bool :=
  encodeFinIdx n fun a =>
    encodeFinIdx n fun b =>
      encodeFinIdx n fun c =>
        encodeFinIdx n fun d =>
          if h : a < b ∧ b < c ∧ c < d then
            encodeTopo (Q a b c d h.1 h.2.1 h.2.2)
          else []

theorem encodeMQITable_injective {n : ℕ}
    (Q₁ Q₂ : ∀ a b c d : Fin n, a < b → b < c → c < d → QuartetTopo)
    (heq : encodeMQITable Q₁ = encodeMQITable Q₂) : Q₁ = Q₂ := by
  have heq' : encodeMQITable Q₁ ++ [] = encodeMQITable Q₂ ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  have hres :=
    encodeFinIdx_prefix_eq n _ _
      (fun a => ∀ b c d : Fin n, ∀ (hab : a < b) (hbc : b < c) (hcd : c < d),
        Q₁ a b c d hab hbc hcd = Q₂ a b c d hab hbc hcd)
      [] []
      (fun a s₁ s₂ hs₁ =>
        encodeFinIdx_prefix_eq n _ _
          (fun b => ∀ c d : Fin n, ∀ (hab : a < b) (hbc : b < c) (hcd : c < d),
            Q₁ a b c d hab hbc hcd = Q₂ a b c d hab hbc hcd)
          s₁ s₂
          (fun b t₁ t₂ ht₁ =>
            encodeFinIdx_prefix_eq n _ _
              (fun c => ∀ d : Fin n, ∀ (hab : a < b) (hbc : b < c) (hcd : c < d),
                Q₁ a b c d hab hbc hcd = Q₂ a b c d hab hbc hcd)
              t₁ t₂
              (fun c u₁ u₂ hu₁ =>
                encodeFinIdx_prefix_eq n _ _
                  (fun d => ∀ (hab : a < b) (hbc : b < c) (hcd : c < d),
                    Q₁ a b c d hab hbc hcd = Q₂ a b c d hab hbc hcd)
                  u₁ u₂
                  (fun d v₁ v₂ hv₁ => by
                    by_cases h : a < b ∧ b < c ∧ c < d
                    · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)] at hv₁
                      have ht := prefixInj_encodeTopo _ _ v₁ v₂ hv₁
                      exact ⟨fun _ _ _ => ht.1, ht.2⟩
                    · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h),
                        List.nil_append, List.nil_append] at hv₁
                      exact ⟨fun hab hbc hcd => False.elim (h ⟨hab, hbc, hcd⟩), hv₁⟩)
                  hu₁)
              ht₁)
          hs₁)
      heq'
  funext a b c d hab hbc hcd
  exact hres.1 a b c d hab hbc hcd

/-- Complete self-delimiting binary encoding of `(n, k, Q)`. -/
def encodeMQIBin (inst : CompleteMQIInstance) : List Bool :=
  encodeNatPF inst.n ++ encodeNatPF inst.k ++ encodeMQITable inst.Q

theorem encodeMQIBin_injective : Function.Injective encodeMQIBin := by
  intro i₁ i₂ heq
  rcases i₁ with ⟨n₁, hn₁, k₁, Q₁⟩
  rcases i₂ with ⟨n₂, hn₂, k₂, Q₂⟩
  dsimp only [encodeMQIBin] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  have hnEq := prefixInj_encodeNatPF n₁ n₂ _ _ heq
  have htail1 := hnEq.2
  have hne : n₁ = n₂ := hnEq.1
  subst hne
  have hkEq := prefixInj_encodeNatPF k₁ k₂ _ _ htail1
  have htail2 := hkEq.2
  have hke : k₁ = k₂ := hkEq.1
  subst hke
  have hQ : Q₁ = Q₂ := encodeMQITable_injective Q₁ Q₂ htail2
  subst hQ
  rfl

/-! ### Open Sub-Fourth-Root Complexity Question (`arXiv:2611.01569`, Abstract & §5) -/

/--
**Open Problem (`arXiv:2611.01569`, Abstract & Section 5):**
Does Complete Unweighted MQI possess a deterministic Turing machine running in time
`2^{o(k^{1/4})} * |x|^{O(1)}` (specifically, bounded by `c * 2^(g inst.k) * (x.length + 1)^d + c`
where `(eps * g k)^4 ≤ k` for all sufficiently large `k` and every integer `eps ≥ 1`) that decides
`CompleteMQIYes` on every valid encoding `encodeMQIBin inst` and rejects malformed binary strings
in polynomial time?
-/
def CompleteMQISubFourthRootTM : Prop :=
  ∃ (M : TM) (g : ℕ → ℕ) (c d : ℕ),
    1 ≤ c ∧
    (∀ eps : ℕ, 1 ≤ eps → ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k → (eps * g k) ^ 4 ≤ k) ∧
    (∀ inst : CompleteMQIInstance,
      let x := encodeMQIBin inst
      let bound := c * 2 ^ (g inst.k) * (x.length + 1) ^ d + c
      (CompleteMQIYes inst → run M bound M.start (initTape x) = some true) ∧
      (¬ CompleteMQIYes inst → run M bound M.start (initTape x) = some false)) ∧
    (∀ x : List Bool, (∀ inst : CompleteMQIInstance, x ≠ encodeMQIBin inst) →
      run M (c * (x.length + 1) ^ d + c) M.start (initTape x) = some false)

/-! ### Sanity Theorems -/

/-- Halting outputs of `run` are preserved under increasing step fuel. -/
theorem run_mono (M : TM) : ∀ (f₁ f₂ : ℕ) (s : Fin M.numStates) (t : Tape) (b : Bool),
    f₁ ≤ f₂ → run M f₁ s t = some b → run M f₂ s t = some b
  | 0, _, _, _, _, _, h => by simp [run] at h
  | _ + 1, 0, _, _, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, s, t, b, hle, h => by
      dsimp only [run] at h ⊢
      by_cases h1 : s = M.accept
      · simp [h1] at h ⊢
        exact h
      · by_cases h2 : s = M.reject
        · simp [h2] at h ⊢
          exact h
        · simp [h1, h2] at h ⊢
          exact run_mono M f₁ f₂ _ _ b (by omega) h

/-- Concrete `n = 4` complete MQI instance with constant topology `topo` and budget `k`. -/
def sampleInst4 (topo : QuartetTopo) (k : ℕ) : CompleteMQIInstance where
  n := 4
  hn := le_rfl
  k := k
  Q _ _ _ _ _ _ _ := topo

/-- Unrooted binary tree `(0, (1, (2, 3)))` on `Fin 4` displaying `0 1 | 2 3`. -/
def t4_ab : RootedBinTree 4 :=
  .node (.leaf ⟨1, by decide⟩) (.node (.leaf ⟨2, by decide⟩) (.leaf ⟨3, by decide⟩))

/-- Unrooted binary tree `(0, ((1, 2), 3))` on `Fin 4` displaying `0 3 | 1 2`. -/
def t4_ad : RootedBinTree 4 :=
  .node (.node (.leaf ⟨1, by decide⟩) (.leaf ⟨2, by decide⟩)) (.leaf ⟨3, by decide⟩)

theorem t4_ab_valid : IsValidTree t4_ab :=
  List.Perm.refl _

theorem t4_ad_valid : IsValidTree t4_ad :=
  List.Perm.refl _

theorem t4_ab_displays_ab_cd :
    treeDisplaysQuartet t4_ab ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ .ab_cd =
      true := by
  decide

theorem t4_ab_not_displays_ac_bd :
    treeDisplaysQuartet t4_ab ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ .ac_bd =
      false := by
  decide

theorem t4_ab_not_displays_ad_bc :
    treeDisplaysQuartet t4_ab ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ .ad_bc =
      false := by
  decide

theorem t4_ad_displays_ad_bc :
    treeDisplaysQuartet t4_ad ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ .ad_bc =
      true := by
  decide

/-- Concrete `n = 4` witness: `t4_ab` has zero disagreements on `sampleInst4 .ab_cd 0`. -/
theorem sampleInst4_ab_yes : CompleteMQIYes (sampleInst4 .ab_cd 0) :=
  ⟨t4_ab, t4_ab_valid, by decide⟩

/-- Concrete `n = 4` witness: `t4_ad` has zero disagreements on `sampleInst4 .ad_bc 0`. -/
theorem sampleInst4_ad_yes : CompleteMQIYes (sampleInst4 .ad_bc 0) :=
  ⟨t4_ad, t4_ad_valid, by decide⟩

/-- `t4_ab` disagrees with `sampleInst4 .ad_bc 0` on its single quartet. -/
theorem sampleInst4_t4_ab_disagrees_ad :
    disagreementCount (sampleInst4 .ad_bc 0) t4_ab = 1 := by
  decide

end DriveCurated.Batch222.DB956
