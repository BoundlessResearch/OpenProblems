import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.Basic

/-!
# AR1107: Polylogarithmic-Time Plurality Consensus with Constantly Many Additional States

Primary source:
  Gregor Bankhamer, Petra Berenbrink, Felix Biermeier, Robert Elsässer, Hamed Hosseinpour,
  Dominik Kaaser, and Peter Kling,
  "Fast Consensus via the Unconstrained Undecided State Dynamics",
  SODA 2022 (pp. 3417–3429), `arXiv:2103.10366v2` [cs.DC] (Nov 30, 2021),
  Section 2 ("Models and Results") and Section 2.2 ("Gossip Model", `30-gossip-model.tex` L41).
  URL: https://arxiv.org/abs/2103.10366

Verbatim open quote (Section 2.2, `30-gossip-model.tex` L41):
  "It is a more general open question whether plurality consensus can be solved in
   polylogarithmic time using only constantly many additional states."
Immediately following sentence (`30-gossip-model.tex` L42–43):
  "The proof of Theorem 2 follows along the same lines as the proof for the population model
   and can also be found in the appendix."

Formalization notes:
  - Self-contained standalone Lean 4 (`v4.36.0`) formalization (no local batch imports).
  - Re-formalized faithfully against `arXiv:2103.10366v2` Sections 2 & 2.2, replacing the
    Batch 178 `Module01_ArchitectureParallelStorage.lean` free-field witness struct:
    1. Models synchronous pull gossip on `n ≥ 2` agents with `k` unordered opinions (`2 ≤ k ≤ n`)
       and state space `AgentState k c := Fin k ⊕ Fin c` (`k` opinion states plus `c` additional
       non-opinion states, where constant `c` is independent of `n` and `k`).
    2. Enforces opinion symmetry (`OpinionEquivariant`) under all `Equiv.Perm (Fin k)` acting on
       opinion states while fixing additional states, preventing order-based tie-breaking or
       encoding extra bits in `Fin k` labels (`20-population-model.tex` L5).
    3. Captures `O(polylog n)` rounds via `T = cTime * (Nat.log 2 n + 1) ^ deg` over the
       exact uniform random pull-and-coin product space `Fin T → Fin n → Fin n × Fin b`,
       requiring failure probability `≤ 1 / n` both for converging to a significant opinion on
       arbitrary initial configurations and for converging to the initial plurality opinion when
       the initial additive bias is at least `Ω(sqrt (n * log n))` (Theorem 2).
-/

namespace DriveCurated.Batch178.AR1107

/-- Local agent state space consisting of `k` opinion states (`Sum.inl o`) and `c`
additional non-opinion states (`Sum.inr s`). -/
abbrev AgentState (k c : ℕ) := Fin k ⊕ Fin c

/-- Relabel opinions by a permutation `π : Equiv.Perm (Fin k)` while preserving additional states. -/
def mapState {k c : ℕ} (π : Equiv.Perm (Fin k)) : AgentState k c → AgentState k c
  | .inl o => .inl (π o)
  | .inr s => .inr s

/-- A pull-gossip transition rule using `k + c` persistent states per agent and `b` local
random outcomes per synchronous round (`b = 1` for deterministic pull rules). -/
structure PullGossipProtocol (k c b : ℕ) where
  step : AgentState k c → AgentState k c → Fin b → AgentState k c

/-- Anonymity / unordered-opinions equivariance: transition behavior commutes with every
relabeling of the `k` opinions (`arXiv:2103.10366v2`, Section 2). -/
def OpinionEquivariant {k c b : ℕ} (P : PullGossipProtocol k c b) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) (a a' : AgentState k c) (r : Fin b),
    P.step (mapState π a) (mapState π a') r = mapState π (P.step a a' r)

/-- Global configuration of `n` agents. -/
abbrev GossipConfig (n k c : ℕ) := Fin n → AgentState k c

/-- Initial configuration assigning each agent its initial opinion `x0 u`. -/
def initConfig {n k c : ℕ} (x0 : Fin n → Fin k) : GossipConfig n k c :=
  fun u => .inl (x0 u)

/-- One synchronous pull-gossip round: each agent `u` pulls from `(choices u).1` and applies
local random outcome `(choices u).2`. -/
def roundStep {n k c b : ℕ} (P : PullGossipProtocol k c b)
    (cfg : GossipConfig n k c) (choices : Fin n → Fin n × Fin b) : GossipConfig n k c :=
  fun u => P.step (cfg u) (cfg (choices u).1) (choices u).2

/-- Execution after `t ≤ T` synchronous rounds under schedule `sched`. -/
def runGossipAux {n k c b T : ℕ} (P : PullGossipProtocol k c b)
    (x0 : Fin n → Fin k) (sched : Fin T → Fin n → Fin n × Fin b) :
    (t : ℕ) → t ≤ T → GossipConfig n k c
  | 0, _ => initConfig x0
  | t + 1, ht =>
      roundStep P (runGossipAux P x0 sched t (Nat.le_of_succ_le ht)) (sched ⟨t, ht⟩)

/-- Configuration reached after `T` synchronous pull-gossip rounds. -/
def runGossip {n k c b : ℕ} (P : PullGossipProtocol k c b)
    (x0 : Fin n → Fin k) (T : ℕ) (sched : Fin T → Fin n → Fin n × Fin b) :
    GossipConfig n k c :=
  runGossipAux P x0 sched T (le_refl T)

/-- Initial support `x_o` of opinion `o` in configuration `x0`. -/
def opinionSupport {n k : ℕ} (x0 : Fin n → Fin k) (o : Fin k) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => x0 u = o)).card

/-- Boolean check that every agent in `cfg` holds decided opinion `o`. -/
def agreesOnBool {n k c : ℕ} (cfg : GossipConfig n k c) (o : Fin k) : Bool :=
  decide (∀ u : Fin n, cfg u = .inl o)

/-- Boolean check that opinion `o` is significant in `x0` within `sqrt (cSig * n * log2 n)`
of the maximum initial opinion support (`arXiv:2103.10366v2`, Section 2). -/
def isSignificantBool {n k : ℕ} (x0 : Fin n → Fin k) (cSig : ℕ) (o : Fin k) : Bool :=
  decide (∀ m : Fin k, (opinionSupport x0 m - opinionSupport x0 o) ^ 2 ≤ cSig * n * Nat.log 2 n)

/-- Boolean check that `cfg` reaches consensus on some significant opinion of `x0`. -/
def sigConsensusBool {n k c : ℕ} (x0 : Fin n → Fin k) (cSig : ℕ)
    (cfg : GossipConfig n k c) : Bool :=
  decide (∃ o : Fin k, agreesOnBool cfg o = true ∧ isSignificantBool x0 cSig o = true)

/-- Number of uniform pull-and-coin schedules of length `T` reaching significant-opinion
consensus from `x0`. -/
def sigConsensusCount {n k c b : ℕ} (P : PullGossipProtocol k c b)
    (x0 : Fin n → Fin k) (cSig T : ℕ) : ℕ :=
  (Finset.univ.filter (fun sched : Fin T → Fin n → Fin n × Fin b =>
    sigConsensusBool x0 cSig (runGossip P x0 T sched) = true)).card

/-- Number of uniform pull-and-coin schedules of length `T` reaching consensus on `p`. -/
def pluralityWinCount {n k c b : ℕ} (P : PullGossipProtocol k c b)
    (x0 : Fin n → Fin k) (p : Fin k) (T : ℕ) : ℕ :=
  (Finset.univ.filter (fun sched : Fin T → Fin n → Fin n × Fin b =>
    agreesOnBool (runGossip P x0 T sched) p = true)).card

/--
**Open Problem AR1107** (Bankhamer, Berenbrink, Biermeier, Elsässer, Hosseinpour, Kaaser,
and Kling, SODA 2022, `arXiv:2103.10366v2`, Section 2.2):
Does there exist a constant number of additional states `c` (so `k + c` states per agent for
`k` opinions) and an opinion-equivariant synchronous pull-gossip protocol solving plurality
consensus in polylogarithmic time `O((log n)^deg)` with high probability (`≥ 1 - 1/n`)—both
reaching a significant opinion from any initial configuration and agreeing on the initial
plurality opinion whenever the initial additive bias is at least `Ω(sqrt (n * log n))`?
-/
def ConstStatePolylogPluralityConsensus : Prop :=
  ∃ c deg cTime cSig cBias n0 : ℕ,
    1 ≤ deg ∧ 1 ≤ cTime ∧ 1 ≤ cSig ∧ 1 ≤ cBias ∧ 2 ≤ n0 ∧
    ∀ (n k : ℕ), n0 ≤ n → 2 ≤ k → k ≤ n →
      ∃ (b : ℕ) (_hb : 0 < b) (P : PullGossipProtocol k c b),
        OpinionEquivariant P ∧
        let T := cTime * (Nat.log 2 n + 1) ^ deg
        let total := Fintype.card (Fin T → Fin n → Fin n × Fin b)
        (∀ x0 : Fin n → Fin k,
          (total - sigConsensusCount P x0 cSig T) * n ≤ total) ∧
        (∀ (x0 : Fin n → Fin k) (p : Fin k),
          (∀ o : Fin k, o ≠ p →
            opinionSupport x0 o < opinionSupport x0 p ∧
            cBias * n * Nat.log 2 n ≤ (opinionSupport x0 p - opinionSupport x0 o) ^ 2) →
          (total - pluralityWinCount P x0 p T) * n ≤ total)

section Sanity

private theorem fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | _ + 2 => exfalso; omega

/-- Classical `(k + 1)`-state Undecided-State Dynamics (`c = 1` additional state `.inr 0`):
decided agents keep their opinion on agreement and become undecided on disagreement;
undecided agents adopt the first decided opinion they observe. -/
def usdProtocol (k : ℕ) : PullGossipProtocol k 1 1 where
  step a a' _ :=
    match a, a' with
    | .inl o, .inl o' => if o = o' then .inl o else .inr 0
    | .inl o, .inr _ => .inl o
    | .inr _, .inl o' => .inl o'
    | .inr _, .inr _ => .inr 0

/-- Sanity check 1: `usdProtocol k` is opinion-equivariant for every `k`. -/
theorem usdProtocol_equivariant (k : ℕ) : OpinionEquivariant (usdProtocol k) := by
  intro π a a' _r
  cases a with
  | inl o =>
      cases a' with
      | inl o' =>
          change (if π o = π o' then Sum.inl (π o) else Sum.inr 0) =
            mapState π (if o = o' then Sum.inl o else Sum.inr 0)
          by_cases h : o = o'
          · subst h
            simp [mapState]
          · have hne : π o ≠ π o' := fun heq => h (π.injective heq)
            simp [h, hne, mapState]
      | inr s' => rfl
  | inr s =>
      cases a' with
      | inl o' => rfl
      | inr s' => rfl

/-- Sanity check 2a: `sigConsensusCount` never exceeds the total schedule space cardinality. -/
theorem sanity_sigConsensusCount_le_total {n k c b : ℕ} (P : PullGossipProtocol k c b)
    (x0 : Fin n → Fin k) (cSig T : ℕ) :
    sigConsensusCount P x0 cSig T ≤ Fintype.card (Fin T → Fin n → Fin n × Fin b) :=
  Finset.card_le_univ _

/-- Sanity check 2b: `pluralityWinCount` never exceeds the total schedule space cardinality. -/
theorem sanity_pluralityWinCount_le_total {n k c b : ℕ} (P : PullGossipProtocol k c b)
    (x0 : Fin n → Fin k) (p : Fin k) (T : ℕ) :
    pluralityWinCount P x0 p T ≤ Fintype.card (Fin T → Fin n → Fin n × Fin b) :=
  Finset.card_le_univ _

private theorem usd_runGossipAux_monochromatic {n k : ℕ} (o : Fin k) (T : ℕ)
    (sched : Fin T → Fin n → Fin n × Fin 1) :
    ∀ (t : ℕ) (ht : t ≤ T),
      runGossipAux (usdProtocol k) (fun _ => o) sched t ht = initConfig (fun _ => o)
  | 0, _ => rfl
  | t + 1, ht => by
      have ih := usd_runGossipAux_monochromatic o T sched t (Nat.le_of_succ_le ht)
      change roundStep (usdProtocol k)
        (runGossipAux (usdProtocol k) (fun _ => o) sched t (Nat.le_of_succ_le ht))
        (sched ⟨t, ht⟩) = initConfig (fun _ => o)
      rw [ih]
      funext u
      simp [roundStep, initConfig, usdProtocol]

/-- Sanity check 3: From any monochromatic initial configuration `fun _ => o`,
`usdProtocol k` preserves agreement on `o` under every schedule and horizon `T`. -/
theorem sanity_usd_monochromatic_all_win {n k : ℕ} (o : Fin k) (T : ℕ) :
    pluralityWinCount (usdProtocol k) (fun _ : Fin n => o) o T =
      Fintype.card (Fin T → Fin n → Fin n × Fin 1) := by
  unfold pluralityWinCount
  have hfilt :
      (Finset.univ.filter (fun sched : Fin T → Fin n → Fin n × Fin 1 =>
        agreesOnBool (runGossip (usdProtocol k) (fun _ => o) T sched) o = true)) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro sched _
    simp only [agreesOnBool, decide_eq_true_eq]
    intro u
    have hrun : runGossip (usdProtocol k) (fun _ => o) T sched = initConfig (fun _ => o) :=
      usd_runGossipAux_monochromatic o T sched T (le_refl T)
    rw [hrun]
    rfl
  rw [hfilt, Finset.card_univ]

/-- Sanity check 4: For `n = 2, k = 2` starting from balanced opinions `(0, 1)`,
`usdProtocol 2` never reaches consensus on `0` after `T = 1` round. -/
theorem sanity_usd_balanced_two_one_round_zero :
    pluralityWinCount (usdProtocol 2) (fun i => i) 0 1 = 0 := by
  unfold pluralityWinCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro sched _ hagree
  simp only [agreesOnBool, decide_eq_true_eq] at hagree
  have h1 := hagree 1
  change roundStep (usdProtocol 2) (initConfig (fun i : Fin 2 => i)) (sched 0) 1 = .inl 0 at h1
  dsimp only [roundStep, initConfig, usdProtocol] at h1
  rcases fin2_eq (sched 0 1).1 with h | h
  · rw [h] at h1
    exact (by decide :
      (if (1 : Fin 2) = 0 then (Sum.inl (1 : Fin 2) : AgentState 2 1) else Sum.inr 0) ≠
        Sum.inl 0) h1
  · rw [h] at h1
    exact (by decide :
      (if (1 : Fin 2) = 1 then (Sum.inl (1 : Fin 2) : AgentState 2 1) else Sum.inr 0) ≠
        Sum.inl 0) h1

end Sanity

end DriveCurated.Batch178.AR1107
