import Mathlib.Data.Fin.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# SE994: Expressiveness Equivalence Between Immediate-Observation and General Mediated Population Protocols

Primary source:
  Tobias Prehn and Myron Rotter,
  "Immediate Observation in Mediated Population Protocols",
  Proceedings EXPRESS/SOS 2019, EPTCS 300, pp. 102–113, arXiv:1908.08637v1.
  URL: https://arxiv.org/abs/1908.08637

Verbatim open quote (arXiv:1908.08637v1, Abstract & Section 4.4 Conjecture 1):
  "Furthermore, we illustrate how this approach could be utilized to prove our
   conjecture of IOMPP model being even as expressive as the MPP model."

Formalization notes:
  - Re-formalized faithfully against arXiv:1908.08637v1 (§2 Definition 4–6 & §3 Definition 7),
    fixing two defects in Batch 234 `Domain4_SoftwarePL.lean`:
    1. Models `trans` as a nondeterministic relation on `(Q × S) × (Q × S)` (with both
       directional edge states `edges i j` and `edges j i` per ordered pair `i ≠ j`),
       rather than a deterministic transition that drops the responder's edge state.
    2. Defines the immediate-observation mediated (`IsIOMPP`) restriction faithfully:
       for every transition `(p, s, q, r) → (p', s', q', r')`, the initiator leaves both
       its agent state `p` and its edge state `s` unchanged (`p' = p ∧ s' = s`), while the
       observer reads both `s = C_{i,j}` and `r = C_{j,i}` and may update `q'` and `r'`.
    3. Captures predicate computation over finite symmetric inputs `n ≥ 2` via fair
       executions and output stability.
-/

namespace DriveCurated.Batch234.SE994

/-- A mediated population protocol (MPP) with finite agent states `Fin Q`, finite input
    alphabet `Fin Sigma`, finite edge states `Fin S` initialized to `s0`, input map `inp`,
    Boolean output map `out`, and pairwise transition relation `trans` taking
    `(initiator_state, initiator_edge, observer_state, observer_edge)` to updated states. -/
structure MPP where
  Q : Nat
  Sigma : Nat
  S : Nat
  hQ : 0 < Q
  hSigma : 0 < Sigma
  hS : 0 < S
  s0 : Fin S
  inp : Fin Sigma → Fin Q
  out : Fin Q → Bool
  trans : (Fin Q × Fin S × Fin Q × Fin S) → (Fin Q × Fin S × Fin Q × Fin S) → Prop

/-- An MPP is an Immediate Observation MPP (`IOMPP`) iff every transition keeps both the
    initiator's agent state and its side of the directed edge state invariant. -/
def IsIOMPP (P : MPP) : Prop :=
  ∀ p s q r p' s' q' r',
    P.trans (p, s, q, r) (p', s', q', r') → p' = p ∧ s' = s

/-- Global configuration for an `n`-agent execution: each agent holds a state in `Fin P.Q`
    and each ordered pair `(i, j)` holds a directed edge state in `Fin P.S`. -/
structure Config (P : MPP) (n : Nat) where
  agents : Fin n → Fin P.Q
  edges : Fin n → Fin n → Fin P.S

/-- Initial configuration determined by an input vector `w : Fin n → Fin P.Sigma`. -/
def initConfig (P : MPP) {n : Nat} (w : Fin n → Fin P.Sigma) : Config P n where
  agents i := P.inp (w i)
  edges _ _ := P.s0

/-- Single global pairwise interaction `C → C'` between distinct agents `i ≠ j`. -/
def Step (P : MPP) {n : Nat} (C C' : Config P n) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧
    P.trans (C.agents i, C.edges i j, C.agents j, C.edges j i)
            (C'.agents i, C'.edges i j, C'.agents j, C'.edges j i) ∧
    (∀ k : Fin n, k ≠ i → k ≠ j → C'.agents k = C.agents k) ∧
    (∀ a b : Fin n, ¬ (a = i ∧ b = j) → ¬ (a = j ∧ b = i) → C'.edges a b = C.edges a b)

/-- Multi-step reachability relation `→*` on global configurations. -/
def Reachable (P : MPP) {n : Nat} : Config P n → Config P n → Prop :=
  Relation.ReflTransGen (Step P)

/-- Step relation allowing stuttering solely at deadlocked configurations (with no outgoing
    interactions) so every initial configuration admits an infinite execution. -/
def NextStep (P : MPP) {n : Nat} (C C' : Config P n) : Prop :=
  Step P C C' ∨ ((¬ ∃ D, Step P C D) ∧ C' = C)

/-- A configuration produces consensus output `b` if every agent outputs `b`. -/
def ConfigOutput (P : MPP) {n : Nat} (C : Config P n) (b : Bool) : Prop :=
  ∀ i : Fin n, P.out (C.agents i) = b

/-- A configuration is output stable with value `b` if every reachable successor outputs `b`. -/
def OutputStable (P : MPP) {n : Nat} (C : Config P n) (b : Bool) : Prop :=
  ∀ C' : Config P n, Reachable P C C' → ConfigOutput P C' b

/-- An infinite execution `e` is fair iff every configuration visited infinitely often
    eventually visits every enabled single-step successor infinitely often. -/
def FairExec (P : MPP) {n : Nat} (e : Nat → Config P n) : Prop :=
  (∀ t : Nat, NextStep P (e t) (e (t + 1))) ∧
  (∀ C C' : Config P n,
    (∀ N : Nat, ∃ t ≥ N, e t = C) →
    Step P C C' →
    (∀ N : Nat, ∃ t ≥ N, e t = C'))

/-- Permutation invariance of a predicate on fixed-length populations. -/
def SymmetricPred {Sigma : Nat} (pred : ∀ n : Nat, (Fin n → Fin Sigma) → Bool) : Prop :=
  ∀ (n : Nat) (σ : Equiv.Perm (Fin n)) (w : Fin n → Fin Sigma),
    pred n (fun i => w (σ i)) = pred n w

/-- Protocol `P` is well-specified and computes predicate `pred` on populations of size `n ≥ 2`. -/
def ComputesPredicate (P : MPP) (pred : ∀ n : Nat, (Fin n → Fin P.Sigma) → Bool) : Prop :=
  ∀ (n : Nat), 2 ≤ n → ∀ (w : Fin n → Fin P.Sigma) (e : Nat → Config P n),
    e 0 = initConfig P w →
    FairExec P e →
    ∃ t : Nat, OutputStable P (e t) (pred n w)

/--
**Open Problem SE994 (`arXiv:1908.08637v1`, Abstract, §4.4 Conjecture 1, & §5)**:
Every symmetric predicate computable by a general two-way Mediated Population Protocol (MPP)
is also computable by an Immediate-Observation Mediated Population Protocol (IOMPP).
-/
def IOMPPExpressivenessEquivalence : Prop :=
  ∀ (Sigma : Nat) (_hSig : 0 < Sigma)
    (pred : ∀ n : Nat, (Fin n → Fin Sigma) → Bool),
    SymmetricPred pred →
    (∃ (P : MPP) (hP : P.Sigma = Sigma),
      ComputesPredicate P (fun n w => pred n (fun i => Fin.cast hP (w i)))) →
    (∃ (P' : MPP) (hP' : P'.Sigma = Sigma),
      IsIOMPP P' ∧
      ComputesPredicate P' (fun n w => pred n (fun i => Fin.cast hP' (w i))))

/-- Trivial 1-state IOMPP computing the constant-`true` predicate. -/
private def constTrueIOMPP : MPP where
  Q := 1
  Sigma := 1
  S := 1
  hQ := Nat.zero_lt_one
  hSigma := Nat.zero_lt_one
  hS := Nat.zero_lt_one
  s0 := ⟨0, Nat.zero_lt_one⟩
  inp _ := ⟨0, Nat.zero_lt_one⟩
  out _ := true
  trans a b := b = a

theorem se994_sanity_constTrue :
    IsIOMPP constTrueIOMPP ∧
    ComputesPredicate constTrueIOMPP (fun _ _ => true) := by
  refine ⟨?_, ?_⟩
  · intro p s q r p' s' q' r' h
    simp [constTrueIOMPP] at h
    cases h
    exact ⟨rfl, rfl⟩
  · intro n _hn w e _he0 _hfair
    refine ⟨0, ?_⟩
    intro C' _hreach i
    rfl

end DriveCurated.Batch234.SE994
