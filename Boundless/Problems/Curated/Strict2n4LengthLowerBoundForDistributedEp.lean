/-!
# SE1004: Strict 2n - 4 Length Lower Bound for Distributed Epistemic Gossip Protocols

Primary source:
  Krzysztof R. Apt and Dominik Wojtczak,
  "Open Problems in a Logic of Gossips",
  TARK 2019 (EPTCS 297, pp. 1-19) / arXiv:1907.09097v1 [cs.LO] (July 2019),
  Section 3, Section 5, and Section 7, Problem 6.
  URL: https://arxiv.org/abs/1907.09097

Verbatim open quote (arXiv:1907.09097v1, `tark19-final.tex` L1425-1431):
  "Prove that the lower bound 2n - 4 cannot be achieved for the gossip protocols.
   In other words, prove that every correct gossip protocol for n >= 4 agents generates
   computations of length > 2n - 4."
Immediately following sentence (`tark19-final.tex` L1432):
  "We show that this problem can be solved for n = 4."

Formalization notes:
  - Self-contained core Lean 4 formalization (no local batch imports).
  - Re-formalized faithfully against `tark19-final.tex` Definition 1 (`def:model`, L610-640)
    and Section 5 (L935-946), fixing two defects in Batch 237 `Domain4_SoftwarePL.lean`:
    1. Asynchronous epistemic indistinguishability `AgentIndist a` (`~_a`) is defined
       inductively as the smallest equivalence relation closed under adding/removing calls
       not involving `a` (`skipL`, `skipR`, allowing different call-sequence lengths) and
       preserving `a`'s known secrets after participating in the same call (`stepEq`).
       Batch 237 forced equal call-sequence lengths via synchronous list recursion.
    2. Component guards for caller `a` are restricted to sublanguage `L_a` (`InCallerGuard`):
       bare atomic secret queries outside `K_a` are restricted to `F_a b`, and modalities
       are restricted to non-nested `K_a φ` with arbitrary propositional `φ ∈ L_p` (`φ.noK`,
       allowing `F_b c` for `b ≠ a` inside `K_a`; `tark19-final.tex` L515-516, L944).
       Batch 237 allowed arbitrary formulas in `L` as guards.
-/

namespace DriveCurated.Batch237.SE1004

/-- A call between two distinct agents `caller` and `callee` in `{0, ..., n - 1}`. -/
structure GossipCall (n : Nat) where
  caller : Fin n
  callee : Fin n
  ne : caller ≠ callee
  deriving DecidableEq

/-- Epistemic gossip logic `L`: atomic `F_a b`, negation, conjunction, and `K_a φ`. -/
inductive GossipFormula (n : Nat) where
  | knowsSecret (a b : Fin n)
  | neg (φ : GossipFormula n)
  | and (φ ψ : GossipFormula n)
  | knows (a : Fin n) (φ : GossipFormula n)

/-- Propositional sublanguage `L_p`: no `K_a` modalities anywhere in the formula. -/
def GossipFormula.noK {n : Nat} : GossipFormula n → Prop
  | knowsSecret _ _ => True
  | neg φ => φ.noK
  | and φ ψ => φ.noK ∧ ψ.noK
  | knows _ _ => False

/-- Guard sublanguage constraint (`tark19-final.tex` L515-516, L944):
`ψ ∈ L_a` — bare atomic formulas outside `K_a` must have the form `F_a b`, while inside
`K_a φ` any propositional formula `φ ∈ L_p` (`φ.noK`, including `F_b c` for `b ≠ a`) is permitted. -/
def GossipFormula.InCallerGuard {n : Nat} (a : Fin n) : GossipFormula n → Prop
  | knowsSecret x _ => x = a
  | neg φ => φ.InCallerGuard a
  | and φ ψ => φ.InCallerGuard a ∧ ψ.InCallerGuard a
  | knows x φ => x = a ∧ φ.noK

/-- Secrets known by agent `a` after a call sequence `cs` (stored newest-first):
initially `a` knows only its own secret; each call `(u, v)` merges the secret sets
of `u` and `v`. -/
def knownSecrets {n : Nat} : List (GossipCall n) → Fin n → Fin n → Bool
  | [], a, s => decide (a = s)
  | c :: cs, a, s =>
      let prev := knownSecrets cs
      if a = c.caller ∨ a = c.callee then
        prev c.caller s || prev c.callee s
      else
        prev a s

/-- Epistemic indistinguishability `σ ~_a σ'` for agent `a`
(Definition 1 / `def:model` of Apt and Wojtczak, `arXiv:1907.09097v1`):
the smallest equivalence relation on finite call sequences closed under invisible
calls `a ∉ c` (`skipL`, `skipR`) and calls `c` involving `a` yielding identical
known-secret sets for `a` (`stepEq`). -/
inductive AgentIndist {n : Nat} (a : Fin n) :
    List (GossipCall n) → List (GossipCall n) → Prop where
  | refl (cs : List (GossipCall n)) : AgentIndist a cs cs
  | symm {cs1 cs2 : List (GossipCall n)} :
      AgentIndist a cs1 cs2 → AgentIndist a cs2 cs1
  | trans {cs1 cs2 cs3 : List (GossipCall n)} :
      AgentIndist a cs1 cs2 → AgentIndist a cs2 cs3 → AgentIndist a cs1 cs3
  | skipL {cs1 cs2 : List (GossipCall n)} (c : GossipCall n) :
      a ≠ c.caller → a ≠ c.callee →
      AgentIndist a cs1 cs2 →
      AgentIndist a (c :: cs1) cs2
  | skipR {cs1 cs2 : List (GossipCall n)} (c : GossipCall n) :
      a ≠ c.caller → a ≠ c.callee →
      AgentIndist a cs1 cs2 →
      AgentIndist a cs1 (c :: cs2)
  | stepEq {cs1 cs2 : List (GossipCall n)} (c : GossipCall n) :
      (a = c.caller ∨ a = c.callee) →
      AgentIndist a cs1 cs2 →
      (∀ s : Fin n, knownSecrets (c :: cs1) a s = knownSecrets (c :: cs2) a s) →
      AgentIndist a (c :: cs1) (c :: cs2)

/-- Semantics `cs ⊨ φ` of epistemic gossip logic `L`. -/
def evalGossip {n : Nat} : List (GossipCall n) → GossipFormula n → Prop
  | cs, GossipFormula.knowsSecret a b => knownSecrets cs a b = true
  | cs, GossipFormula.neg φ => ¬ evalGossip cs φ
  | cs, GossipFormula.and φ ψ => evalGossip cs φ ∧ evalGossip cs ψ
  | cs, GossipFormula.knows a φ =>
      ∀ cs' : List (GossipCall n), AgentIndist a cs cs' → evalGossip cs' φ

/-- A distributed epistemic gossip rule `(ψ, a, b)` with `a ≠ b` and local guard `ψ ∈ L_a`. -/
structure GossipRule (n : Nat) where
  caller : Fin n
  guard : GossipFormula n
  callee : Fin n
  ne : caller ≠ callee
  guard_valid : guard.InCallerGuard caller

/-- A distributed epistemic gossip protocol is a finite list of local guarded rules. -/
abbrev GossipProtocol (n : Nat) := List (GossipRule n)

/-- A call `c` is enabled at `cs` under `P` if some rule for `(c.caller, c.callee)`
has its guard satisfied at `cs`. -/
def GossipProtocol.enabled {n : Nat} (P : GossipProtocol n)
    (cs : List (GossipCall n)) (c : GossipCall n) : Prop :=
  ∃ r ∈ P, r.caller = c.caller ∧ r.callee = c.callee ∧ evalGossip cs r.guard

/-- Reachable finite computation (newest-first) of protocol `P`. -/
inductive GossipReachable {n : Nat} (P : GossipProtocol n) :
    List (GossipCall n) → Prop where
  | init : GossipReachable P []
  | step {cs : List (GossipCall n)} {c : GossipCall n} :
      GossipReachable P cs →
      P.enabled cs c →
      GossipReachable P (c :: cs)

/-- A reachable computation is terminal when no call is enabled. -/
def GossipTerminal {n : Nat} (P : GossipProtocol n) (cs : List (GossipCall n)) : Prop :=
  GossipReachable P cs ∧ ∀ c : GossipCall n, ¬ P.enabled cs c

/-- All agents are experts when every agent knows every agent's secret. -/
def AllExperts {n : Nat} (cs : List (GossipCall n)) : Prop :=
  ∀ a b : Fin n, knownSecrets cs a b = true

/-- A protocol `P` is correct when every terminal computation leaves all agents as experts
and `P` admits no infinite computation. -/
def GossipProtocol.Correct {n : Nat} (P : GossipProtocol n) : Prop :=
  (∀ cs, GossipTerminal P cs → AllExperts cs) ∧
  (¬ ∃ f : Nat → List (GossipCall n),
      f 0 = [] ∧ ∀ t, ∃ c, P.enabled (f t) c ∧ f (t + 1) = c :: f t)

/-- SE1004 Problem 6 (Apt and Wojtczak, `arXiv:1907.09097v1`, Section 7):
Every correct distributed epistemic gossip protocol for `n ≥ 4` agents generates a terminal
computation of length strictly greater than `2n - 4`. -/
def StrictGossipLengthLowerBound : Prop :=
  ∀ (n : Nat), n ≥ 4 → ∀ P : GossipProtocol n,
    P.Correct →
    ∃ cs : List (GossipCall n), GossipTerminal P cs ∧ cs.length > 2 * n - 4

/-- Sanity witness 1: for `n = 2`, agent `0` calling `1` under `¬ F_0 1` is a valid
local `L_0`-guarded protocol reaching an all-experts terminal state in 1 call. -/
theorem se1004_sanity_witness :
    ∃ (P : GossipProtocol 2) (cs : List (GossipCall 2)),
      GossipTerminal P cs ∧ AllExperts cs ∧ cs.length = 1 := by
  let a0 : Fin 2 := ⟨0, by omega⟩
  let a1 : Fin 2 := ⟨1, by omega⟩
  let h01 : a0 ≠ a1 := by decide
  let c01 : GossipCall 2 := ⟨a0, a1, h01⟩
  let r01 : GossipRule 2 :=
    ⟨a0, GossipFormula.neg (GossipFormula.knowsSecret a0 a1), a1, h01, rfl⟩
  let P : GossipProtocol 2 := [r01]
  refine ⟨P, [c01], ?_, ?_, rfl⟩
  · constructor
    · apply GossipReachable.step GossipReachable.init
      refine ⟨r01, by simp [P], rfl, rfl, ?_⟩
      simp only [evalGossip, r01]
      decide
    · intro c hen
      rcases hen with ⟨r, hr, _, _, hguard⟩
      simp only [P, List.mem_cons] at hr
      rcases hr with rfl | hnil
      · simp only [evalGossip, r01] at hguard
        exact hguard (by rfl)
      · cases hnil
  · intro a b
    cases a with | mk av ah =>
      cases b with | mk bv bh =>
        have ha : av = 0 ∨ av = 1 := by omega
        have hb : bv = 0 ∨ bv = 1 := by omega
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rfl

/-- Sanity witness 2: asynchronous `AgentIndist` relates call sequences of different lengths
when calls do not involve the observing agent (`[c12, c01] ~_0 [c01]`). -/
theorem se1004_asynchronous_indist_witness :
    ∃ c01 c12 : GossipCall 3,
      AgentIndist ⟨0, by omega⟩ [c12, c01] [c01] := by
  let a0 : Fin 3 := ⟨0, by omega⟩
  let a1 : Fin 3 := ⟨1, by omega⟩
  let a2 : Fin 3 := ⟨2, by omega⟩
  let c01 : GossipCall 3 := ⟨a0, a1, by decide⟩
  let c12 : GossipCall 3 := ⟨a1, a2, by decide⟩
  exact ⟨c01, c12, AgentIndist.skipL c12 (by decide) (by decide) (AgentIndist.refl [c01])⟩

/-- Sanity witness 3: epistemic guard `¬ K_0 (F_1 2)` is permitted in `L_0` (`InCallerGuard 0`),
matching Apt and Wojtczak's `F_i S ∧ ¬ K_i F_j S` protocol guards (`arXiv:1907.09097v1`, Section 6). -/
theorem se1004_epistemic_guard_witness :
    (GossipFormula.neg
      (GossipFormula.knows (⟨0, by omega⟩ : Fin 3)
        (GossipFormula.knowsSecret ⟨1, by omega⟩ ⟨2, by omega⟩))).InCallerGuard
      ⟨0, by omega⟩ :=
  ⟨rfl, True.intro⟩

end DriveCurated.Batch237.SE1004
