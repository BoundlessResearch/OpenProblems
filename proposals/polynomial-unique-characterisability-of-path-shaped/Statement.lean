/-!
Open Problem DB1065 (`arXiv:2205.01651v1`, Section 1 and Section 6 Conclusions):
Are all path-shaped propositional LTL-until queries in `Q_p^sigma[U]` polynomially
uniquely characterisable within `Q_p^sigma[U]`?

Primary Source:
- Marie Fortin, Boris Konev, Vladislav Ryzhikov, Yury Savateev, Frank Wolter,
  and Michael Zakharyaschev,
  "Unique Characterisability and Learnability of Temporal Instance Queries",
  arXiv:2205.01651v1 [cs.LO], May 2022 (KR 2022), Sections 1, 2, 3, 4, and 6.
-/

namespace DriveCurated.Batch258.DB1065

/-- Polynomial bound `c * (n + 1) ^ deg`. -/
def polyBound (c deg n : Nat) : Nat := c * (n + 1) ^ deg

/-- A temporal data instance `D = (delta_0, ..., delta_n)` over finite signature
    `Fin sigSize` (`sigSize >= 1`), implicitly padded with empty sets `[]` beyond
    index `n` (`arXiv:2205.01651v1`, Section 2). -/
structure TempDataInst (sigSize : Nat) : Type where
  events : List (List (Fin sigSize))
  nonempty : 0 < events.length

/-- Size of a temporal data instance accounting for both timestamps and observed atoms. -/
def TempDataInst.size {sigSize : Nat} (D : TempDataInst sigSize) : Nat :=
  D.events.length + (D.events.map List.length).foldl (· + ·) 0

/-- Path-shaped propositional LTL-until query in `Q_p^sigma[U]`:
    `q = rho_0 /\ (lam_1 U (rho_1 /\ ... (lam_n U rho_n)...))`, where `rho_i` is a
    conjunction of atomic propositions and `lam_i` is either `none` (`bot`, strict next)
    or `some atoms` (conjunction of atoms; empty list = `top`). -/
inductive QPUQuery (sigSize : Nat) : Type where
  | base : List (Fin sigSize) → QPUQuery sigSize
  | untilStep : List (Fin sigSize) → Option (List (Fin sigSize)) →
      QPUQuery sigSize → QPUQuery sigSize

/-- Syntactic size `|q|` of a `QPUQuery`. -/
def QPUQuery.size {sigSize : Nat} : QPUQuery sigSize → Nat
  | .base rho => rho.length + 1
  | .untilStep rho lam rest =>
    rho.length + (match lam with | none => 1 | some xs => xs.length + 1) + rest.size

/-- Observation set at time `t` (empty beyond `D.events.length`, matching the
    paper's identification of `D` with `(delta_0, ..., delta_n, empty, ...)`). -/
def obsAt {sigSize : Nat} (D : TempDataInst sigSize) (t : Nat) : List (Fin sigSize) :=
  D.events.getD t []

def satConj {sigSize : Nat} (obs : List (Fin sigSize)) (atoms : List (Fin sigSize)) : Prop :=
  ∀ a ∈ atoms, a ∈ obs

def satOptConj {sigSize : Nat} (obs : List (Fin sigSize))
    (lam : Option (List (Fin sigSize))) : Prop :=
  match lam with
  | none => False
  | some atoms => satConj obs atoms

/-- Evaluation `D, t |= q` under strict until semantics (`arXiv:2205.01651v1`, Section 2):
    `D, t |= q1 U q2` iff there exists `t' > t` with `D, t' |= q2` and `D, s |= q1`
    for all `t < s < t'`. -/
def evalQPU {sigSize : Nat} (D : TempDataInst sigSize) : Nat → QPUQuery sigSize → Prop
  | t, .base rho => satConj (obsAt D t) rho
  | t, .untilStep rho lam rest =>
    satConj (obsAt D t) rho ∧
    ∃ t' : Nat, t < t' ∧ evalQPU D t' rest ∧
      ∀ s : Nat, t < s → s < t' → satOptConj (obsAt D s) lam

/-- Semantic equivalence `q1 equiv q2` over all finite data instances and time points. -/
def qpuEquiv {sigSize : Nat} (q1 q2 : QPUQuery sigSize) : Prop :=
  ∀ (D : TempDataInst sigSize) (t : Nat), evalQPU D t q1 ↔ evalQPU D t q2

/-- A finite example set `(E^+, E^-)` uniquely characterises `q` within `Q_p^sigma[U]` iff
    `D^+, 0 |= q` for all `D^+ in E^+`, `D^-, 0 |/= q` for all `D^- in E^-`, and every
    `q' in Q_p^sigma[U]` fitting `(E^+, E^-)` is semantically equivalent to `q`. -/
def UniquelyCharQPU {sigSize : Nat} (q : QPUQuery sigSize)
    (pos neg : List (TempDataInst sigSize)) : Prop :=
  (∀ D ∈ pos, evalQPU D 0 q) ∧
  (∀ D ∈ neg, ¬ evalQPU D 0 q) ∧
  ∀ q' : QPUQuery sigSize,
    (∀ D ∈ pos, evalQPU D 0 q') →
    (∀ D ∈ neg, ¬ evalQPU D 0 q') →
    qpuEquiv q q'

def exampleSetSize {sigSize : Nat} (exs : List (TempDataInst sigSize)) : Nat :=
  (exs.map TempDataInst.size).foldl (· + ·) 0

/--
Open Problem DB1065 (`arXiv:2205.01651v1`, Section 1 and Section 6 Conclusions):
For every fixed finite signature `sigma` (`sigSize >= 1`), is the class `Q_p^sigma[U]`
polynomially uniquely characterisable within `Q_p^sigma[U]`?
(Every `Q_p^sigma[U]`-query is known to be exponentially uniquely characterisable,
and all peerless `Q_p^sigma[U]`-queries are polynomially characterisable.)
-/
def DB1065_QPUPolyCharacterisable : Prop :=
  ∀ (sigSize : Nat), 0 < sigSize →
    ∃ c deg : Nat,
      ∀ (q : QPUQuery sigSize),
        ∃ (pos neg : List (TempDataInst sigSize)),
          UniquelyCharQPU q pos neg ∧
          exampleSetSize pos + exampleSetSize neg ≤ polyBound c deg q.size

-- =========================================================================
-- Non-Vacuity & Padding Semantics Sanity Checks
-- =========================================================================

private def instSingle0 : TempDataInst 1 :=
  { events := [[0]], nonempty := Nat.zero_lt_one }

private def instEmpty0 : TempDataInst 1 :=
  { events := [[]], nonempty := Nat.zero_lt_one }

theorem db1065_sanity_base_sep :
    evalQPU instSingle0 0 (.base [0]) ∧ ¬ evalQPU instEmpty0 0 (.base [0]) := by
  refine ⟨fun a ha => ?_, ?_⟩
  · change a ∈ [0] at ha
    cases ha with
    | head => exact List.Mem.head _
    | tail _ h => cases h
  · intro h
    have h0 : (0 : Fin 1) ∈ obsAt instEmpty0 0 := h 0 (List.Mem.head _)
    change (0 : Fin 1) ∈ [] at h0
    cases h0

theorem db1065_sanity_padding_next_top :
    evalQPU instSingle0 0 (.untilStep [0] none (.base [])) := by
  refine ⟨fun a ha => ?_, 1, Nat.zero_lt_one, fun a ha => ?_, fun s hs1 hs2 => ?_⟩
  · change a ∈ [0] at ha
    cases ha with
    | head => exact List.Mem.head _
    | tail _ h => cases h
  · change a ∈ [] at ha
    cases ha
  · omega

end DriveCurated.Batch258.DB1065
