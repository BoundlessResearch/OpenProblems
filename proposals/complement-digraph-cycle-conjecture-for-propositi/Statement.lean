import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-!
# SE1006 — Complement-Digraph Cycle Conjecture for Propositional Gossip Protocols

Source: Krzysztof R. Apt and Dominik Wojtczak (2019),
"Open Problems in a Logic of Gossips" (TARK 2019, arXiv:1907.09097v1),
Section 7 (Problem 5 / Conjecture).

Verbatim quote:
  "We conjecture that any digraph whose complement of its set of edges contains a
  directed cycle does not have this property."
-/

namespace DriveCurated.Batch238.SE1006

/-- A directed graph on `n` agents, where `G a b = true` allows call `ab`. -/
abbrev Digraph (n : Nat) := Fin n → Fin n → Bool

/-- Undirected reachability in a digraph (weak connectivity). -/
inductive SymmReach {n : Nat} (G : Digraph n) : Fin n → Fin n → Prop where
  | refl (u : Fin n) : SymmReach G u u
  | step {u v w : Fin n} :
      SymmReach G u v → (G v w = true ∨ G w v = true) → SymmReach G u w

/-- `G` is a loopless weakly connected digraph. -/
def IsConnectedDigraph {n : Nat} (G : Digraph n) : Prop :=
  (∀ v : Fin n, G v v = false) ∧ ∀ u v : Fin n, SymmReach G u v

/-- A directed cycle of length at least `2` in the complement digraph
`(a, b)` with `a ≠ b` and `G a b = false`. -/
def ComplementHasCycle {n : Nat} (G : Digraph n) : Prop :=
  ∃ (k : Nat) (c : Fin (k + 2) → Fin n),
    ∀ i : Fin (k + 2),
      let next : Fin (k + 2) := ⟨(i.val + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
      c i ≠ c next ∧ G (c i) (c next) = false

/-- Gossip state assigning to each agent `a` the Boolean vector of secrets `s` known by `a`. -/
abbrev GossipState (n : Nat) := Fin n → Fin n → Bool

/-- Initial gossip situation where each agent knows only its own secret. -/
def initState (n : Nat) : GossipState n :=
  fun a s => decide (a = s)

/-- Synchronous bidirectional secret exchange when agent `a` calls agent `b`. -/
def doCall {n : Nat} (st : GossipState n) (a b : Fin n) : GossipState n :=
  fun c s => if c = a ∨ c = b then st a s || st b s else st c s

/-- Caller-restricted propositional guard language `L_a`:
agent `caller` may only inspect atomic propositions `F_{caller} s` for secrets `s`. -/
inductive CallerGuard (n : Nat) (caller : Fin n) where
  | knows : Fin n → CallerGuard n caller
  | tt : CallerGuard n caller
  | not : CallerGuard n caller → CallerGuard n caller
  | and : CallerGuard n caller → CallerGuard n caller → CallerGuard n caller
  | or : CallerGuard n caller → CallerGuard n caller → CallerGuard n caller

/-- Evaluate a caller-guard formula at gossip state `st`. -/
def CallerGuard.eval {n : Nat} {caller : Fin n} (st : GossipState n) :
    CallerGuard n caller → Bool
  | .knows s => st caller s
  | .tt => true
  | .not g => !(CallerGuard.eval st g)
  | .and g₁ g₂ => CallerGuard.eval st g₁ && CallerGuard.eval st g₂
  | .or g₁ g₂ => CallerGuard.eval st g₁ || CallerGuard.eval st g₂

/-- A propositional gossip rule for component program `caller`, calling `callee` when `guard` holds. -/
structure PropGossipRule (n : Nat) where
  caller : Fin n
  callee : Fin n
  guard : CallerGuard n caller

/-- A distributed propositional gossip protocol is a finite list of caller-guarded rules. -/
abbrev GossipProtocol (n : Nat) := List (PropGossipRule n)

/-- Every rule of `P` corresponds to a directed edge `caller → callee` in `G`. -/
def RespectsDigraph {n : Nat} (G : Digraph n) (P : GossipProtocol n) : Prop :=
  ∀ r ∈ P, r.caller ≠ r.callee ∧ G r.caller r.callee = true

/-- One enabled rule execution step of protocol `P`. -/
def GossipStep {n : Nat} (P : GossipProtocol n) (st st' : GossipState n) : Prop :=
  ∃ r ∈ P, r.guard.eval st = true ∧ st' = doCall st r.caller r.callee

/-- Reachable gossip states along finite computations of `P`. -/
inductive Reachable {n : Nat} (P : GossipProtocol n) (st₀ : GossipState n) :
    GossipState n → Prop where
  | refl : Reachable P st₀ st₀
  | step {st₁ st₂ : GossipState n} :
      Reachable P st₀ st₁ → GossipStep P st₁ st₂ → Reachable P st₀ st₂

/-- A state is terminal for `P` iff no rule guard is enabled. -/
def IsTerminal {n : Nat} (P : GossipProtocol n) (st : GossipState n) : Prop :=
  ¬ ∃ st', GossipStep P st st'

/-- All agents know all secrets (`⋀_{a, s} F_a s`). -/
def AllExperts {n : Nat} (st : GossipState n) : Prop :=
  ∀ a s : Fin n, st a s = true

/-- A propositional gossip protocol is correct on `G` iff it respects `G`,
is partially correct (every reachable terminal state has all experts), and terminates
(no infinite execution starting from the initial state). -/
def IsCorrectProtocol {n : Nat} (G : Digraph n) (P : GossipProtocol n) : Prop :=
  RespectsDigraph G P ∧
  (∀ st, Reachable P (initState n) st → IsTerminal P st → AllExperts st) ∧
  (¬ ∃ seq : Nat → GossipState n,
    seq 0 = initState n ∧ ∀ t, GossipStep P (seq t) (seq (t + 1)))

/--
**Apt–Wojtczak Complement-Digraph Cycle Conjecture (TARK 2019, Problem 5):**
If a connected loopless digraph `G` has a directed cycle in its complement digraph,
then no correct propositional gossip protocol for `G` exists.
-/
def GossipComplementCycleConjecture : Prop :=
  ∀ (n : Nat) (G : Digraph n),
    2 ≤ n →
    IsConnectedDigraph G →
    ComplementHasCycle G →
    ¬ ∃ P : GossipProtocol n, IsCorrectProtocol G P

private theorem fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 => exfalso; omega

private def k2Graph : Digraph 2 := fun a b => a != b

private def k2Proto : GossipProtocol 2 :=
  [⟨0, 1, CallerGuard.not (CallerGuard.knows 1)⟩]

private theorem k2_step1_experts :
    AllExperts (doCall (initState 2) 0 1) := by
  intro a s
  rcases fin2_eq a with rfl | rfl <;> rcases fin2_eq s with rfl | rfl <;>
    simp [doCall, initState]

private theorem k2_reachable_cases (st : GossipState 2)
    (h : Reachable k2Proto (initState 2) st) :
    st = initState 2 ∨ AllExperts st := by
  induction h with
  | refl => exact Or.inl rfl
  | step _ hstep ih =>
      rcases hstep with ⟨r, hr, hguard, rfl⟩
      simp only [k2Proto, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst r
      rcases ih with rfl | hexp
      · exact Or.inr k2_step1_experts
      · exfalso
        have h01 : _ := hexp 0 1
        simp [CallerGuard.eval, h01] at hguard

/-- Sanity check: the complete digraph on 2 agents (`K_2`) is connected, has no
directed cycle in its complement, and admits a correct propositional gossip protocol. -/
theorem se1006_sanity_witness :
    IsConnectedDigraph k2Graph ∧
    ¬ ComplementHasCycle k2Graph ∧
    ∃ P : GossipProtocol 2, IsCorrectProtocol k2Graph P := by
  refine ⟨?_, ?_, k2Proto, ?_⟩
  · constructor
    · intro v
      rcases fin2_eq v with rfl | rfl <;> rfl
    · intro u v
      rcases fin2_eq u with rfl | rfl <;> rcases fin2_eq v with rfl | rfl
      · exact SymmReach.refl 0
      · exact SymmReach.step (SymmReach.refl 0) (Or.inl rfl)
      · exact SymmReach.step (SymmReach.refl 1) (Or.inl rfl)
      · exact SymmReach.refl 1
  · rintro ⟨k, c, hc⟩
    have h0 := hc 0
    simp only [Fin.val_zero, Nat.zero_add] at h0
    rcases fin2_eq (c 0) with hc0 | hc0 <;>
      rcases fin2_eq (c ⟨1 % (k + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩) with hc1 | hc1
    · exact h0.1 (hc0.trans hc1.symm)
    · have hg : k2Graph (c 0) (c ⟨1 % (k + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩) = false := h0.2
      rw [hc0, hc1] at hg
      have hg_true : k2Graph 0 1 = true := by decide
      rw [hg_true] at hg
      contradiction
    · have hg : k2Graph (c 0) (c ⟨1 % (k + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩) = false := h0.2
      rw [hc0, hc1] at hg
      have hg_true : k2Graph 1 0 = true := by decide
      rw [hg_true] at hg
      contradiction
    · exact h0.1 (hc0.trans hc1.symm)
  · refine ⟨?_, ?_, ?_⟩
    · intro r hr
      simp only [k2Proto, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst r
      exact ⟨by decide, rfl⟩
    · intro st hreach hterm
      rcases k2_reachable_cases st hreach with rfl | hexp
      · exfalso
        apply hterm
        refine ⟨doCall (initState 2) 0 1, ⟨0, 1, CallerGuard.not (CallerGuard.knows 1)⟩, ?_, ?_, rfl⟩
        · simp [k2Proto]
        · simp [CallerGuard.eval, initState]
      · exact hexp
    · rintro ⟨seq, h0, hstep⟩
      have hs1 : Reachable k2Proto (initState 2) (seq 1) :=
        Reachable.step (by rw [h0]; exact Reachable.refl) (hstep 0)
      rcases hstep 0 with ⟨r0, hr0, hg0, hseq1⟩
      simp only [k2Proto, List.mem_cons, List.not_mem_nil, or_false] at hr0
      subst r0
      have hexp1 : AllExperts (seq 1) := by
        rw [hseq1, h0]
        exact k2_step1_experts
      rcases hstep 1 with ⟨r1, hr1, hg1, _⟩
      simp only [k2Proto, List.mem_cons, List.not_mem_nil, or_false] at hr1
      subst r1
      have h01 := hexp1 0 1
      simp [CallerGuard.eval, h01] at hg1

end DriveCurated.Batch238.SE1006
