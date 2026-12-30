import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

/-!
# SE962: Polynomial-State Separation Automata for Parity Games (`EvenCycles_{n,d}` vs `OddCycles_{n,d}`)

Primary source:
  Alexander Kozachinskiy and Mikhail Vyalyi,
  "An application of communication complexity, Kolmogorov complexity and extremal combinatorics
  to parity games",
  arXiv:1902.07175v3 [cs.FL] (September 26, 2019), Abstract and Section 1.2.
  URL: https://arxiv.org/abs/1902.07175

Verbatim open quote (Abstract):
  "An explicit q-state separation automaton implies an algorithm for parity games with running
  time polynomial in q. It is open whether a polynomial-state separation automaton exists. A
  positive answer will lead to a polynomial-time algorithm for parity games, while a negative
  answer will at least demonstrate impossibility to construct such an algorithm using separation
  approach."

Formalization notes (`arXiv:1902.07175v3` §1.2):
  - `PriorityDigraph n d` represents a directed edge-labeled graph on at most `n` vertices
    (`Fin n`, where unused vertices have no outgoing edges) with edge priorities in `Fin d`,
    encoding `{1, ..., d}` via `p.val + 1` (so `p = 0` represents odd priority `1` and `p = 1`
    represents even priority `2`, matching Theorem 2 of §1.3).
  - `IsSimpleCycle G vs ps` captures simple directed cycles `v₀ → v₁ → ... → v_k → v₀` (`k + 1`
    distinct vertices), and `cycleMaxPrio ps` computes the maximum priority `max_i ((ps i).val + 1)`.
  - `IsEvenGraph G` (resp. `IsOddGraph G`) asserts that every simple cycle in `G` has even
    (resp. odd) maximum priority.
  - `EvenCycles n d` and `OddCycles n d` are the sets of infinite vertex-priority streams
    `w : ℕ → Fin n × Fin d` realized as infinite paths `(w t).1 -[(w t).2]→ (w (t + 1)).1`
    in some even (resp. odd) `PriorityDigraph n d`.
  - `DetSafetyAutomaton Q n d` models deterministic safety automata over `Fin n × Fin d`, and
    `PolyStateSeparationAutomatonExists` asks whether there exist constants `c, k : ℕ` such that
    for all `n ≥ 1, d ≥ 1`, some finite-state `DetSafetyAutomaton Q n d` with
    `Fintype.card Q ≤ c * (n + d)^k` separates `EvenCycles n d` from `OddCycles n d`.
  - Sanity theorems prove general disjointness `evenCycles_disjoint_oddCycles` for all `n, d`,
    non-emptiness of `EvenCycles 2 2` and `OddCycles 2 2`, and a complete proof that the 4-state
    counter automaton `countTwoAuto2` separates `EvenCycles 2 2` from `OddCycles 2 2`.
-/

namespace DriveCurated.Batch223.SE962

/-! ### Finite Priority Digraphs, Simple Cycles, and `EvenCycles` / `OddCycles` (`§1.2`) -/

/-- Directed graph on `≤ n` vertices (`Fin n`) whose edges carry priorities in `Fin d`
(encoding `{1, ..., d}` as `p.val + 1`). Unused vertices have no incident edges. -/
structure PriorityDigraph (n d : ℕ) where
  edge : Fin n → Fin n → Option (Fin d)

/-- Maximum natural number over a finite index `Fin m`. -/
def maxNatFin : ∀ {m : ℕ}, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f =>
      let a := f ⟨0, Nat.zero_lt_succ m⟩
      let b := maxNatFin (fun i : Fin m => f i.succ)
      if a ≤ b then b else a

theorem le_maxNatFin : ∀ {m : ℕ} (f : Fin m → ℕ) (i : Fin m), f i ≤ maxNatFin f
  | 0, _, i => i.elim0
  | m + 1, f, i => by
      rcases i with ⟨_ | k, hk⟩
      · dsimp only [maxNatFin]
        split_ifs <;> omega
      · have ih := le_maxNatFin (fun j : Fin m => f j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        rw [Fin.succ_mk] at ih
        dsimp only [maxNatFin]
        split_ifs <;> omega

theorem exists_eq_maxNatFin :
    ∀ {m : ℕ} (f : Fin (m + 1) → ℕ), ∃ i : Fin (m + 1), maxNatFin f = f i
  | 0, f => by
      have hb : maxNatFin (fun i : Fin 0 => f i.succ) = 0 := rfl
      refine ⟨⟨0, Nat.zero_lt_succ 0⟩, ?_⟩
      change (if f ⟨0, Nat.zero_lt_succ 0⟩ ≤ maxNatFin (fun i : Fin 0 => f i.succ) then
          maxNatFin (fun i : Fin 0 => f i.succ) else f ⟨0, Nat.zero_lt_succ 0⟩) =
        f ⟨0, Nat.zero_lt_succ 0⟩
      rw [hb]
      split_ifs <;> omega
  | m + 1, f => by
      rcases exists_eq_maxNatFin (fun j : Fin (m + 1) => f j.succ) with ⟨j, hj⟩
      change ∃ i : Fin (m + 2),
        (if f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ≤ maxNatFin (fun i : Fin (m + 1) => f i.succ) then
            maxNatFin (fun i : Fin (m + 1) => f i.succ)
          else f ⟨0, Nat.zero_lt_succ (m + 1)⟩) = f i
      split_ifs
      · exact ⟨j.succ, hj⟩
      · exact ⟨⟨0, Nat.zero_lt_succ (m + 1)⟩, rfl⟩

/-- Maximum priority in `{1, ..., d}` (`p.val + 1`) along a cycle of length `k + 1`. -/
def cycleMaxPrio {k d : ℕ} (ps : Fin (k + 1) → Fin d) : ℕ :=
  maxNatFin (fun i => (ps i).val + 1)

/-- A simple directed cycle of length `k + 1` in `G` consists of pairwise distinct vertices
`vs : Fin (k + 1) → Fin n` and edge priorities `ps` matching `G.edge` cyclically. -/
def IsSimpleCycle {n d : ℕ} (G : PriorityDigraph n d) {k : ℕ}
    (vs : Fin (k + 1) → Fin n) (ps : Fin (k + 1) → Fin d) : Prop :=
  Function.Injective vs ∧
  ∀ i : Fin (k + 1),
    G.edge (vs i) (vs ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩) = some (ps i)

/-- A priority digraph `G` is *even* iff every simple cycle has even maximum priority (`% 2 = 0`). -/
def IsEvenGraph {n d : ℕ} (G : PriorityDigraph n d) : Prop :=
  ∀ (k : ℕ) (vs : Fin (k + 1) → Fin n) (ps : Fin (k + 1) → Fin d),
    IsSimpleCycle G vs ps → cycleMaxPrio ps % 2 = 0

/-- A priority digraph `G` is *odd* iff every simple cycle has odd maximum priority (`% 2 = 1`). -/
def IsOddGraph {n d : ℕ} (G : PriorityDigraph n d) : Prop :=
  ∀ (k : ℕ) (vs : Fin (k + 1) → Fin n) (ps : Fin (k + 1) → Fin d),
    IsSimpleCycle G vs ps → cycleMaxPrio ps % 2 = 1

/-- An infinite vertex-priority stream `w : ℕ → Fin n × Fin d` corresponds to an infinite path
in `G` iff for every step `t`, `G` has an edge `(w t).1 → (w (t + 1)).1` labeled `(w t).2`. -/
def IsInfinitePathIn {n d : ℕ} (G : PriorityDigraph n d) (w : ℕ → Fin n × Fin d) : Prop :=
  ∀ t : ℕ, G.edge (w t).1 (w (t + 1)).1 = some (w t).2

/-- `EvenCycles_{n, d}`: infinite vertex-priority streams realized as paths in some even graph
with at most `n` vertices and `d` priorities. -/
def EvenCycles (n d : ℕ) : Set (ℕ → Fin n × Fin d) :=
  { w | ∃ G : PriorityDigraph n d, IsEvenGraph G ∧ IsInfinitePathIn G w }

/-- `OddCycles_{n, d}`: infinite vertex-priority streams realized as paths in some odd graph
with at most `n` vertices and `d` priorities. -/
def OddCycles (n d : ℕ) : Set (ℕ → Fin n × Fin d) :=
  { w | ∃ G : PriorityDigraph n d, IsOddGraph G ∧ IsInfinitePathIn G w }

/-! ### Deterministic Safety Automata and Separation Problem (`§1.2`) -/

/-- A deterministic safety automaton over alphabet `Fin n × Fin d` with finite state space `Q`,
initial state `q0`, accepting sink/target state `qaccept`, and transition function `delta`. -/
structure DetSafetyAutomaton (Q : Type) (n d : ℕ) where
  q0 : Q
  qaccept : Q
  delta : Q → Fin n × Fin d → Q

/-- Run deterministic automaton `A` for `t` steps along infinite word `w`. -/
def runAutomaton {Q : Type} {n d : ℕ} (A : DetSafetyAutomaton Q n d)
    (w : ℕ → Fin n × Fin d) : ℕ → Q
  | 0 => A.q0
  | t + 1 => A.delta (runAutomaton A w t) (w t)

/-- `A` reaches `qaccept` on some finite prefix of infinite word `w`. -/
def ReachesAccept {Q : Type} {n d : ℕ} (A : DetSafetyAutomaton Q n d)
    (w : ℕ → Fin n × Fin d) : Prop :=
  ∃ t : ℕ, runAutomaton A w t = A.qaccept

/-- `A` separates `EvenCycles n d` from `OddCycles n d` iff it reaches `qaccept` on all words in
`EvenCycles n d` and avoids `qaccept` forever on all words in `OddCycles n d`. -/
def Separates {Q : Type} (n d : ℕ) (A : DetSafetyAutomaton Q n d) : Prop :=
  (∀ w ∈ EvenCycles n d, ReachesAccept A w) ∧
  (∀ w ∈ OddCycles n d, ¬ ReachesAccept A w)

/--
**Open Problem (Kozachinskiy and Vyalyi, `arXiv:1902.07175v3`, Abstract & Section 1.2):**
Does there exist a polynomial-state family of deterministic safety automata separating
`EvenCycles_{n,d}` from `OddCycles_{n,d}`?
-/
def PolyStateSeparationAutomatonExists : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ d : ℕ, 1 ≤ d →
    ∃ (Q : Type) (instQ : Fintype Q) (A : DetSafetyAutomaton Q n d),
      @Fintype.card Q instQ ≤ c * (n + d) ^ k ∧ Separates n d A

/-! ### Sanity Theorems -/

private theorem pigeonhole_nat : ∀ (m : ℕ) (f : ℕ → ℕ),
    (∀ i, i ≤ m → f i < m) → ∃ i j : ℕ, i < j ∧ j ≤ m ∧ f i = f j
  | 0, f, hf => by
      have h0 := hf 0 (Nat.le_refl 0)
      omega
  | m + 1, f, hf => by
      by_cases hex : ∃ i, i ≤ m ∧ f i = m
      · rcases hex with ⟨i₀, hi₀, hfi₀⟩
        by_cases hex2 : ∃ j, j ≤ m + 1 ∧ j ≠ i₀ ∧ f j = m
        · rcases hex2 with ⟨j₀, hj₀, hne, hfj₀⟩
          by_cases hlt : i₀ < j₀
          · exact ⟨i₀, j₀, hlt, hj₀, hfi₀.trans hfj₀.symm⟩
          · exact ⟨j₀, i₀, by omega, by omega, hfj₀.trans hfi₀.symm⟩
        · have hf' : ∀ i, i ≤ m → (fun k => if k < i₀ then f k else f (k + 1)) i < m := by
            intro i hi
            by_cases hki : i < i₀
            · simp only [hki, ↓reduceIte]
              have hlt := hf i (by omega)
              have hne : f i ≠ m := fun he => hex2 ⟨i, by omega, by omega, he⟩
              omega
            · simp only [hki, ↓reduceIte]
              have hlt := hf (i + 1) (by omega)
              have hne : f (i + 1) ≠ m := fun he => hex2 ⟨i + 1, by omega, by omega, he⟩
              omega
          rcases pigeonhole_nat m (fun k => if k < i₀ then f k else f (k + 1)) hf' with
            ⟨a, b, hab, hbm, heq⟩
          by_cases ha : a < i₀ <;> by_cases hb : b < i₀
          · simp only [ha, hb, ↓reduceIte] at heq
            exact ⟨a, b, hab, by omega, heq⟩
          · simp only [ha, hb, ↓reduceIte] at heq
            exact ⟨a, b + 1, by omega, by omega, heq⟩
          · exfalso
            omega
          · simp only [ha, hb, ↓reduceIte] at heq
            exact ⟨a + 1, b + 1, by omega, by omega, heq⟩
      · have hf' : ∀ i, i ≤ m → f i < m := by
          intro i hi
          have hlt := hf i (by omega)
          have hne : f i ≠ m := fun he => hex ⟨i, hi, he⟩
          omega
        rcases pigeonhole_nat m f hf' with ⟨a, b, hab, hbm, heq⟩
        exact ⟨a, b, hab, by omega, heq⟩

private theorem exists_minimal_repeat (f : ℕ → ℕ)
    (h : ∃ L i : ℕ, 0 < L ∧ f i = f (i + L)) :
    ∃ L i : ℕ, 0 < L ∧ f i = f (i + L) ∧
      ∀ a b : ℕ, a < b → b < L → f (i + a) ≠ f (i + b) := by
  rcases h with ⟨L₀, i₀, hL₀, hi₀⟩
  induction L₀ using Nat.strong_induction_on generalizing i₀ with
  | ind L ih =>
      by_cases hdist : ∀ a b : ℕ, a < b → b < L → f (i₀ + a) ≠ f (i₀ + b)
      · exact ⟨L, i₀, hL₀, hi₀, hdist⟩
      · have hrep : ∃ a b : ℕ, a < b ∧ b < L ∧ f (i₀ + a) = f (i₀ + b) := by
          by_contra hnone
          apply hdist
          intro a b hab hb heq
          exact hnone ⟨a, b, hab, hb, heq⟩
        rcases hrep with ⟨a, b, hab, hb, heq⟩
        have hpos : 0 < b - a := by omega
        have hlt : b - a < L := by omega
        have hsum : i₀ + a + (b - a) = i₀ + b := by omega
        rw [← hsum] at heq
        exact ih (b - a) hlt (i₀ + a) hpos heq

private theorem path_contains_simple_cycle {n d : ℕ} {G : PriorityDigraph n d}
    {w : ℕ → Fin n × Fin d} (hw : IsInfinitePathIn G w) :
    ∃ (k : ℕ) (vs : Fin (k + 1) → Fin n) (ps : Fin (k + 1) → Fin d),
      IsSimpleCycle G vs ps := by
  have hpig := pigeonhole_nat n (fun t => (w t).1.val) (fun t _ => (w t).1.isLt)
  rcases hpig with ⟨i₀, j₀, hij, _, hval⟩
  have hrep : ∃ L i : ℕ, 0 < L ∧ (w i).1.val = (w (i + L)).1.val := by
    refine ⟨j₀ - i₀, i₀, by omega, ?_⟩
    have hsum : i₀ + (j₀ - i₀) = j₀ := by omega
    rw [hsum, hval]
  rcases exists_minimal_repeat (fun t => (w t).1.val) hrep with ⟨L, i, hL, hiL, hdist⟩
  cases L with
  | zero => omega
  | succ k =>
      let vs : Fin (k + 1) → Fin n := fun m => (w (i + m.val)).1
      let ps : Fin (k + 1) → Fin d := fun m => (w (i + m.val)).2
      refine ⟨k, vs, ps, ?_, ?_⟩
      · intro a b hab
        have hvalEq : (w (i + a.val)).1.val = (w (i + b.val)).1.val := congrArg Fin.val hab
        by_cases hlt : a.val < b.val
        · exact absurd hvalEq (hdist a.val b.val hlt b.isLt)
        · by_cases hgt : b.val < a.val
          · exact absurd hvalEq.symm (hdist b.val a.val hgt a.isLt)
          · exact Fin.ext (by omega)
      · intro m
        let next : Fin (k + 1) := ⟨(m.val + 1) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩
        have hnext : vs next = (w (i + m.val + 1)).1 := by
          dsimp only [vs, next]
          by_cases hlt : m.val + 1 < k + 1
          · rw [Nat.mod_eq_of_lt hlt, Nat.add_assoc]
          · have heq : m.val + 1 = k + 1 := by omega
            rw [heq, Nat.mod_self, Nat.add_zero, Nat.add_assoc, heq]
            exact Fin.ext hiL
        change G.edge (vs m) (vs next) = some (ps m)
        rw [hnext]
        exact hw (i + m.val)

/-- Sanity check 1: for all `n` and `d`, `EvenCycles n d` and `OddCycles n d` are disjoint. -/
theorem evenCycles_not_oddCycles {n d : ℕ} {w : ℕ → Fin n × Fin d}
    (he : w ∈ EvenCycles n d) (ho : w ∈ OddCycles n d) : False := by
  rcases he with ⟨G₁, hG₁, hp₁⟩
  rcases ho with ⟨G₂, hG₂, hp₂⟩
  have hpig := pigeonhole_nat n (fun t => (w t).1.val) (fun t _ => (w t).1.isLt)
  rcases hpig with ⟨i₀, j₀, hij, _, hval⟩
  have hrep : ∃ L i : ℕ, 0 < L ∧ (w i).1.val = (w (i + L)).1.val := by
    refine ⟨j₀ - i₀, i₀, by omega, ?_⟩
    have hsum : i₀ + (j₀ - i₀) = j₀ := by omega
    rw [hsum, hval]
  rcases exists_minimal_repeat (fun t => (w t).1.val) hrep with ⟨L, i, hL, hiL, hdist⟩
  cases L with
  | zero => omega
  | succ k =>
      let vs : Fin (k + 1) → Fin n := fun m => (w (i + m.val)).1
      let ps : Fin (k + 1) → Fin d := fun m => (w (i + m.val)).2
      have hinj : Function.Injective vs := by
        intro a b hab
        have hvalEq : (w (i + a.val)).1.val = (w (i + b.val)).1.val := congrArg Fin.val hab
        by_cases hlt : a.val < b.val
        · exact absurd hvalEq (hdist a.val b.val hlt b.isLt)
        · by_cases hgt : b.val < a.val
          · exact absurd hvalEq.symm (hdist b.val a.val hgt a.isLt)
          · exact Fin.ext (by omega)
      have hstep : ∀ {G : PriorityDigraph n d}, IsInfinitePathIn G w →
          ∀ m : Fin (k + 1),
            G.edge (vs m) (vs ⟨(m.val + 1) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩) =
              some (ps m) := by
        intro G hw m
        let next : Fin (k + 1) := ⟨(m.val + 1) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩
        have hnext : vs next = (w (i + m.val + 1)).1 := by
          dsimp only [vs, next]
          by_cases hlt : m.val + 1 < k + 1
          · rw [Nat.mod_eq_of_lt hlt, Nat.add_assoc]
          · have heq : m.val + 1 = k + 1 := by omega
            rw [heq, Nat.mod_self, Nat.add_zero, Nat.add_assoc, heq]
            exact Fin.ext hiL
        change G.edge (vs m) (vs next) = some (ps m)
        rw [hnext]
        exact hw (i + m.val)
      have heven := hG₁ k vs ps ⟨hinj, hstep hp₁⟩
      have hodd := hG₂ k vs ps ⟨hinj, hstep hp₂⟩
      omega

theorem evenCycles_disjoint_oddCycles (n d : ℕ) :
    Disjoint (EvenCycles n d) (OddCycles n d) := by
  intro S hS1 hS2 w hw
  exact evenCycles_not_oddCycles (hS1 hw) (hS2 hw)

/-- Concrete `n = 2, d = 2` even self-loop graph (`0 → 0` with priority `2`, i.e., `1 : Fin 2`). -/
def evenLoopGraph22 : PriorityDigraph 2 2 where
  edge u v := if u = 0 ∧ v = 0 then some 1 else none

/-- Concrete `n = 2, d = 2` odd self-loop graph (`0 → 0` with priority `1`, i.e., `0 : Fin 2`). -/
def oddLoopGraph22 : PriorityDigraph 2 2 where
  edge u v := if u = 0 ∧ v = 0 then some 0 else none

/-- Sanity check 2: for `n = 2, d = 2`, both `EvenCycles 2 2` and `OddCycles 2 2` are non-empty
and disjoint. -/
theorem cycles_2_2_nonempty_and_disjoint :
    (EvenCycles 2 2).Nonempty ∧
    (OddCycles 2 2).Nonempty ∧
    Disjoint (EvenCycles 2 2) (OddCycles 2 2) := by
  have hevenG : IsEvenGraph evenLoopGraph22 := by
    intro k vs ps ⟨_, hcyc⟩
    have hp0 : ∀ i : Fin (k + 1), ps i = 1 := by
      intro i
      have hi := hcyc i
      dsimp only [evenLoopGraph22] at hi
      by_cases hcond : vs i = 0 ∧
          vs ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩ = 0
      · simp only [hcond] at hi
        exact (Option.some.inj hi).symm
      · simp only [hcond] at hi
        cases hi
    rcases exists_eq_maxNatFin (fun i : Fin (k + 1) => (ps i).val + 1) with ⟨i, hi⟩
    change cycleMaxPrio ps = (ps i).val + 1 at hi
    rw [hi, hp0 i]
    decide
  have hoddG : IsOddGraph oddLoopGraph22 := by
    intro k vs ps ⟨_, hcyc⟩
    have hp0 : ∀ i : Fin (k + 1), ps i = 0 := by
      intro i
      have hi := hcyc i
      dsimp only [oddLoopGraph22] at hi
      by_cases hcond : vs i = 0 ∧
          vs ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩ = 0
      · simp only [hcond] at hi
        exact (Option.some.inj hi).symm
      · simp only [hcond] at hi
        cases hi
    rcases exists_eq_maxNatFin (fun i : Fin (k + 1) => (ps i).val + 1) with ⟨i, hi⟩
    change cycleMaxPrio ps = (ps i).val + 1 at hi
    rw [hi, hp0 i]
    decide
  refine ⟨⟨fun _ => (0, 1), evenLoopGraph22, hevenG, fun _ => rfl⟩,
          ⟨fun _ => (0, 0), oddLoopGraph22, hoddG, fun _ => rfl⟩,
          evenCycles_disjoint_oddCycles 2 2⟩

/-- Explicit `4`-state deterministic safety automaton (`(n + 2)` states for `n = 2, d = 2`)
from Kozachinskiy–Vyalyi §1.3 Theorem 2, accepting once `n + 1 = 3` occurrences of priority `2`
(`p = 1 : Fin 2`) have been seen. -/
def countTwoAuto2 : DetSafetyAutomaton (Fin 4) 2 2 where
  q0 := 0
  qaccept := 3
  delta q wp :=
    if wp.2 = 1 then
      match q.val with
      | 0 => 1
      | 1 => 2
      | _ => 3
    else q

private theorem step_between_two {f : ℕ → Fin 2} {u v : Fin 2} (hne : u ≠ v) :
    ∀ a b : ℕ, a ≤ b → f a = v → f b = u →
      ∃ s : ℕ, a ≤ s ∧ s < b ∧ f s = v ∧ f (s + 1) = u
  | a, 0, hab, ha, hb => by
      have ha0 : a = 0 := by omega
      subst ha0
      rw [ha] at hb
      exact absurd hb.symm hne
  | a, b + 1, hab, ha, hb => by
      by_cases heq : a = b + 1
      · subst heq
        rw [ha] at hb
        exact absurd hb.symm hne
      · have hle : a ≤ b := by omega
        by_cases hfb : f b = u
        · rcases step_between_two hne a b hle ha hfb with ⟨s, hs1, hs2, hs3, hs4⟩
          exact ⟨s, hs1, by omega, hs3, hs4⟩
        · have hfv : f b = v := by
            have hbu := (f b).isLt
            have hu := u.isLt
            have hv := v.isLt
            have hneU : (f b).val ≠ u.val := fun e => hfb (Fin.ext e)
            have hneUV : u.val ≠ v.val := fun e => hne (Fin.ext e)
            exact Fin.ext (by omega)
          exact ⟨b, hle, Nat.lt_succ_self b, hfv, hb⟩

/-- Sanity check 3: `countTwoAuto2` separates `EvenCycles 2 2` from `OddCycles 2 2`. -/
theorem countTwoAuto2_separates : Separates 2 2 countTwoAuto2 := by
  constructor
  · rintro w ⟨G, hG, hpath⟩
    have hblock : ∀ t : ℕ, (w t).2 = 1 ∨ (w (t + 1)).2 = 1 ∨ (w (t + 2)).2 = 1 := by
      intro t
      have hv0 := (w t).1.isLt
      have hv1 := (w (t + 1)).1.isLt
      have hv2 := (w (t + 2)).1.isLt
      by_cases h01 : (w t).1 = (w (t + 1)).1
      · let vs : Fin 1 → Fin 2 := fun _ => (w t).1
        let ps : Fin 1 → Fin 2 := fun _ => (w t).2
        have hcyc : IsSimpleCycle G vs ps := by
          refine ⟨fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun i => ?_⟩
          change G.edge (w t).1 (w t).1 = some (w t).2
          exact (congrArg (G.edge (w t).1) h01).trans (hpath t)
        have heven := hG 0 vs ps hcyc
        rcases exists_eq_maxNatFin (fun i : Fin 1 => (ps i).val + 1) with ⟨i, hi⟩
        change cycleMaxPrio ps = (ps i).val + 1 at hi
        rw [hi] at heven
        have hlt := (w t).2.isLt
        exact Or.inl (Fin.ext (by dsimp only [ps] at heven; omega))
      · by_cases h12 : (w (t + 1)).1 = (w (t + 2)).1
        · let vs : Fin 1 → Fin 2 := fun _ => (w (t + 1)).1
          let ps : Fin 1 → Fin 2 := fun _ => (w (t + 1)).2
          have hcyc : IsSimpleCycle G vs ps := by
            refine ⟨fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun i => ?_⟩
            change G.edge (w (t + 1)).1 (w (t + 1)).1 = some (w (t + 1)).2
            exact (congrArg (G.edge (w (t + 1)).1) h12).trans (hpath (t + 1))
          have heven := hG 0 vs ps hcyc
          rcases exists_eq_maxNatFin (fun i : Fin 1 => (ps i).val + 1) with ⟨i, hi⟩
          change cycleMaxPrio ps = (ps i).val + 1 at hi
          rw [hi] at heven
          have hlt := (w (t + 1)).2.isLt
          exact Or.inr (Or.inl (Fin.ext (by dsimp only [ps] at heven; omega)))
        · have h02 : (w t).1 = (w (t + 2)).1 := by
            have hne01 : (w t).1.val ≠ (w (t + 1)).1.val := fun e => h01 (Fin.ext e)
            have hne12 : (w (t + 1)).1.val ≠ (w (t + 2)).1.val := fun e => h12 (Fin.ext e)
            exact Fin.ext (by omega)
          let vs : Fin 2 → Fin 2 := fun i => if i.val = 0 then (w t).1 else (w (t + 1)).1
          let ps : Fin 2 → Fin 2 := fun i => if i.val = 0 then (w t).2 else (w (t + 1)).2
          have hcyc : IsSimpleCycle G vs ps := by
            refine ⟨?_, ?_⟩
            · intro a b hab
              rcases a with ⟨_ | _ | m, hm⟩ <;> rcases b with ⟨_ | _ | n, hn⟩
              · rfl
              · simp [vs] at hab; exact absurd hab h01
              · omega
              · simp [vs] at hab; exact absurd hab.symm h01
              · rfl
              · omega
              · omega
              · omega
              · omega
            · intro i
              rcases i with ⟨_ | _ | m, hm⟩
              · simp [vs, ps]
                exact hpath t
              · simp [vs, ps]
                rw [h02]
                exact hpath (t + 1)
              · omega
          have heven := hG 1 vs ps hcyc
          rcases exists_eq_maxNatFin (fun i : Fin 2 => (ps i).val + 1) with ⟨i, hi⟩
          change cycleMaxPrio ps = (ps i).val + 1 at hi
          rw [hi] at heven
          rcases i with ⟨_ | _ | m, hm⟩
          · have hlt := (w t).2.isLt
            simp [ps] at heven
            exact Or.inl (Fin.ext (by omega))
          · have hlt := (w (t + 1)).2.isLt
            simp [ps] at heven
            exact Or.inr (Or.inl (Fin.ext (by omega)))
          · omega
    have hmono : ∀ t, runAutomaton countTwoAuto2 w t = 3 →
        runAutomaton countTwoAuto2 w (t + 1) = 3 := by
      intro t ht
      change countTwoAuto2.delta (runAutomaton countTwoAuto2 w t) (w t) = 3
      rw [ht]
      dsimp only [countTwoAuto2]
      split_ifs <;> rfl
    have hstepLe : ∀ t, (runAutomaton countTwoAuto2 w t).val ≤
        (runAutomaton countTwoAuto2 w (t + 1)).val := by
      intro t
      dsimp only [runAutomaton]
      rcases hq : runAutomaton countTwoAuto2 w t with ⟨_ | _ | _ | _ | k, hk⟩
      · simp only [countTwoAuto2]; split_ifs <;> simp
      · simp only [countTwoAuto2]; split_ifs <;> simp
      · simp only [countTwoAuto2]; split_ifs <;> simp
      · simp only [countTwoAuto2]; split_ifs <;> simp
      · omega
    have hstepHit : ∀ t, (w t).2 = 1 →
        runAutomaton countTwoAuto2 w t = 3 ∨
        (runAutomaton countTwoAuto2 w (t + 1)).val =
          (runAutomaton countTwoAuto2 w t).val + 1 := by
      intro t hp
      dsimp only [runAutomaton]
      rcases hq : runAutomaton countTwoAuto2 w t with ⟨_ | _ | _ | _ | k, hk⟩
      · refine Or.inr ?_
        simp [countTwoAuto2, hp]
      · refine Or.inr ?_
        simp [countTwoAuto2, hp]
      · refine Or.inr ?_
        simp [countTwoAuto2, hp]
      · exact Or.inl rfl
      · omega
    have hblockInc : ∀ t,
        runAutomaton countTwoAuto2 w (t + 3) = 3 ∨
        (runAutomaton countTwoAuto2 w t).val + 1 ≤
          (runAutomaton countTwoAuto2 w (t + 3)).val := by
      intro t
      have hb := hblock t
      have h01 := hstepLe t
      have h12 := hstepLe (t + 1)
      have h23 := hstepLe (t + 2)
      rw [show t + 1 + 1 = t + 2 from rfl] at h12
      rw [show t + 2 + 1 = t + 3 from rfl] at h23
      rcases hb with ht0 | ht1 | ht2
      · rcases hstepHit t ht0 with hq | hinc
        · exact Or.inl (hmono (t + 2) (hmono (t + 1) (hmono t hq)))
        · exact Or.inr (by omega)
      · rcases hstepHit (t + 1) ht1 with hq | hinc
        · exact Or.inl (hmono (t + 2) (hmono (t + 1) hq))
        · rw [show t + 1 + 1 = t + 2 from rfl] at hinc
          exact Or.inr (by omega)
      · rcases hstepHit (t + 2) ht2 with hq | hinc
        · exact Or.inl (hmono (t + 2) hq)
        · rw [show t + 2 + 1 = t + 3 from rfl] at hinc
          exact Or.inr (by omega)
    rcases hblockInc 0 with h3 | hinc03
    · exact ⟨3, h3⟩
    · rcases hblockInc 3 with h6 | hinc36
      · exact ⟨6, h6⟩
      · rcases hblockInc 6 with h9 | hinc69
        · exact ⟨9, h9⟩
        · refine ⟨9, Fin.ext ?_⟩
          have hle3 := (runAutomaton countTwoAuto2 w 9).isLt
          have h0 : (runAutomaton countTwoAuto2 w 0).val = 0 := rfl
          have h03 : (0 + 3 : ℕ) = 3 := rfl
          have h36 : (3 + 3 : ℕ) = 6 := rfl
          have h69 : (6 + 3 : ℕ) = 9 := rfl
          simp only [h03, h36, h69] at hinc03 hinc36 hinc69
          change (runAutomaton countTwoAuto2 w 9).val = (3 : Fin 4).val
          have h3val : (3 : Fin 4).val = 3 := rfl
          omega
  · rintro w ⟨G, hG, hpath⟩ ⟨tacc, hacc⟩
    have hatMostOne : ∀ t₁ t₂ : ℕ, t₁ < t₂ → (w t₁).2 = 1 → (w t₂).2 = 1 → False := by
      intro t₁ t₂ hlt hp1 hp2
      have hne1 : (w t₁).1 ≠ (w (t₁ + 1)).1 := by
        intro heq
        let vs : Fin 1 → Fin 2 := fun _ => (w t₁).1
        let ps : Fin 1 → Fin 2 := fun _ => (w t₁).2
        have hcyc : IsSimpleCycle G vs ps := by
          refine ⟨fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun i => ?_⟩
          change G.edge (w t₁).1 (w t₁).1 = some (w t₁).2
          exact (congrArg (G.edge (w t₁).1) heq).trans (hpath t₁)
        have hodd := hG 0 vs ps hcyc
        rcases exists_eq_maxNatFin (fun i : Fin 1 => (ps i).val + 1) with ⟨i, hi⟩
        change cycleMaxPrio ps = (ps i).val + 1 at hi
        rw [hi] at hodd
        dsimp only [ps] at hodd
        rw [hp1] at hodd
        revert hodd; decide
      have hne2 : (w t₂).1 ≠ (w (t₂ + 1)).1 := by
        intro heq
        let vs : Fin 1 → Fin 2 := fun _ => (w t₂).1
        let ps : Fin 1 → Fin 2 := fun _ => (w t₂).2
        have hcyc : IsSimpleCycle G vs ps := by
          refine ⟨fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun i => ?_⟩
          change G.edge (w t₂).1 (w t₂).1 = some (w t₂).2
          exact (congrArg (G.edge (w t₂).1) heq).trans (hpath t₂)
        have hodd := hG 0 vs ps hcyc
        rcases exists_eq_maxNatFin (fun i : Fin 1 => (ps i).val + 1) with ⟨i, hi⟩
        change cycleMaxPrio ps = (ps i).val + 1 at hi
        rw [hi] at hodd
        dsimp only [ps] at hodd
        rw [hp2] at hodd
        revert hodd; decide
      let u := (w t₁).1
      let v := (w (t₁ + 1)).1
      have huv : u ≠ v := hne1
      have hret : ∃ s : ℕ, G.edge v u = some (w s).2 := by
        by_cases htu : (w t₂).1 = u
        · rcases step_between_two (f := fun t => (w t).1) huv (t₁ + 1) t₂ hlt rfl htu with
            ⟨s, _, _, hsv, hsu⟩
          refine ⟨s, ?_⟩
          rw [← hsv, ← hsu]
          exact hpath s
        · have htv : (w t₂).1 = v := by
            have ha := (w t₂).1.isLt
            have hu := u.isLt
            have hv := v.isLt
            have hneU : (w t₂).1.val ≠ u.val := fun e => htu (Fin.ext e)
            have hneUV : u.val ≠ v.val := fun e => huv (Fin.ext e)
            exact Fin.ext (by omega)
          have hnextU : (w (t₂ + 1)).1 = u := by
            have ha := (w (t₂ + 1)).1.isLt
            have hu := u.isLt
            have hv := v.isLt
            have hne2val : (w t₂).1.val ≠ (w (t₂ + 1)).1.val := fun e => hne2 (Fin.ext e)
            have htvval : (w t₂).1.val = v.val := congrArg Fin.val htv
            have hneUV : u.val ≠ v.val := fun e => huv (Fin.ext e)
            exact Fin.ext (by omega)
          refine ⟨t₂, ?_⟩
          rw [← htv, ← hnextU]
          exact hpath t₂
      rcases hret with ⟨s, hsedge⟩
      let vs : Fin 2 → Fin 2 := fun i => if i.val = 0 then u else v
      let ps : Fin 2 → Fin 2 := fun i => if i.val = 0 then 1 else (w s).2
      have hcyc : IsSimpleCycle G vs ps := by
        refine ⟨?_, ?_⟩
        · intro a b hab
          rcases a with ⟨_ | _ | m, hm⟩ <;> rcases b with ⟨_ | _ | n, hn⟩
          · rfl
          · simp [vs] at hab; exact absurd hab huv
          · omega
          · simp [vs] at hab; exact absurd hab.symm huv
          · rfl
          · omega
          · omega
          · omega
          · omega
        · intro i
          rcases i with ⟨_ | _ | m, hm⟩
          · simp [vs, ps]
            rw [← hp1]
            exact hpath t₁
          · simp [vs, ps]
            exact hsedge
          · omega
      have hodd := hG 1 vs ps hcyc
      have hge2 : 2 ≤ cycleMaxPrio ps := by
        have h0 := le_maxNatFin (fun i : Fin 2 => (ps i).val + 1) 0
        change (ps 0).val + 1 ≤ cycleMaxPrio ps at h0
        have hp0 : (ps 0).val + 1 = 2 := by simp [ps]
        omega
      have hle2 : cycleMaxPrio ps ≤ 2 := by
        rcases exists_eq_maxNatFin (fun i : Fin 2 => (ps i).val + 1) with ⟨i, hi⟩
        change cycleMaxPrio ps = (ps i).val + 1 at hi
        have hlt2 := (ps i).isLt
        omega
      have heq2 : cycleMaxPrio ps = 2 := by omega
      rw [heq2] at hodd
      omega
    have hbound : ∀ t : ℕ,
        ((runAutomaton countTwoAuto2 w t).val = 0 ∧ ∀ a < t, (w a).2 ≠ 1) ∨
        ((runAutomaton countTwoAuto2 w t).val = 1 ∧ ∃ a < t, (w a).2 = 1) := by
      intro t
      induction t with
      | zero =>
          exact Or.inl ⟨rfl, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
      | succ t ih =>
          rcases ih with ⟨ht0, hno⟩ | ⟨ht1, a, ha, hap⟩
          · by_cases hpt : (w t).2 = 1
            · refine Or.inr ⟨?_, t, Nat.lt_succ_self t, hpt⟩
              change (countTwoAuto2.delta (runAutomaton countTwoAuto2 w t) (w t)).val = 1
              have hq : runAutomaton countTwoAuto2 w t = 0 := Fin.ext ht0
              rw [hq]
              simp [countTwoAuto2, hpt]
            · refine Or.inl ⟨?_, fun k hk => ?_⟩
              · change (countTwoAuto2.delta (runAutomaton countTwoAuto2 w t) (w t)).val = 0
                have hq : runAutomaton countTwoAuto2 w t = 0 := Fin.ext ht0
                rw [hq]
                simp [countTwoAuto2, hpt]
              · by_cases hkt : k < t
                · exact hno k hkt
                · have heq : k = t := by omega
                  rw [heq]
                  exact hpt
          · have hpt : (w t).2 ≠ 1 := fun h => hatMostOne a t ha hap h
            refine Or.inr ⟨?_, a, Nat.lt_succ_of_lt ha, hap⟩
            change (countTwoAuto2.delta (runAutomaton countTwoAuto2 w t) (w t)).val = 1
            have hq : runAutomaton countTwoAuto2 w t = 1 := Fin.ext ht1
            rw [hq]
            simp [countTwoAuto2, hpt]
    have hvalAcc : (runAutomaton countTwoAuto2 w tacc).val = 3 := by
      have hv := congrArg Fin.val hacc
      exact hv
    rcases hbound tacc with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega

end DriveCurated.Batch223.SE962
