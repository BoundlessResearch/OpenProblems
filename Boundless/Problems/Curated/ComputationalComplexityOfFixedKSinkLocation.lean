import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Notation

/-!
# DB964: Computational Complexity of Fixed-k Sink Location on Undirected Dynamic Networks

Primary source:
  Rémy Belmonte, Yuya Higashikawa, Naoki Katoh, and Yoshio Okamoto,
  "Polynomial-time approximability of the k-Sink Location problem",
  arXiv:1503.02835v1 [cs.DS] (10 Mar 2015), Abstract, Sections 1–2, Lemma 1, and Section 4 Problem 1.
  URL: https://arxiv.org/abs/1503.02835

Verbatim open quote (arXiv:1503.02835v1, Abstract):
  "However, the computational complexity of the k-Sink Location problem on general undirected graphs
  is still open."
Followed by:
  "In this paper, we show that the k-Sink Location problem admits a fully polynomial-time
  approximation scheme (FPTAS) for every fixed k, and that the problem is W[1]-hard when
  parameterized by k."
And Section 4, Problem 1:
  "Is k-Sink Location polynomial-time solvable when k is fixed?"

Formalization notes:
  - Re-formalized cleanly from `arXiv:1503.02835v1` eliminating the batch `Domain5` defects (free
    `encode` function and Word-RAM truncation).
  - Standalone deterministic one-tape Turing machine (`TM`, `run`, `initTape`, `polyBound`, `InP`)
    with prefix-free binary instance encoding `encodeSinkLocInst` proved injective in
    `encodeSinkLocInst_injective`.
  - `UndirEdge n` stores undirected simple graph edges (`u < v`) with capacity `cap` and positive
    integer transit time `transit > 0`; `SinkLocInst` keeps strictly sorted canonical edge lists,
    vertex supplies `supply`, and integer evacuation horizon `horizon`.
  - `SinkPlacement inst k` models up to `k` sinks placed at vertices (`vSinks`) or strictly
    interior edge splits (`EdgeSink` on distinct edges, splitting `(u, v)` into `tauU > 0` and
    `tauV > 0` with `tauU + tauV = e.transit`).
  - `subdivArcs` constructs the Lemma 1 subdivided directed network over
    `Fin inst.n ⊕ Fin pl.eSinks.length`, and `HasDynamicTransshipment` defines discrete-time integral
    Hoppe-Tardos dynamic flow conservation and horizon evacuation.
  - `FixedKSinkLocationUndirectedInP` asks whether for every fixed `k ≥ 1`, `FixedKSinkLocationLang k`
    is in `P`.
  - Sanity theorems prove `encodeSinkLocInst_injective`, `singleEdgeInst_hasEvacuation_one`
    (`n=2, cap=1, transit=2, supply=[1,1], horizon=1, k=1` evacuated by a midpoint edge sink), and
    `singleEdgeInst_noVertexOnlyEvacuation` (showing no vertex-only 1-sink evacuates it by time 1).
-/

namespace DriveCurated.Batch224.DB964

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

/-- Polynomial time step bound `(len + 1) ^ d + c`. -/
def polyBound (len c d : ℕ) : ℕ :=
  (len + 1) ^ d + c

/-- Deterministic polynomial time class `P` for binary languages. -/
def InP (L : Language) : Prop :=
  ∃ M : TM, ∃ c d : ℕ, ∀ x : List Bool,
    (L x → ∃ steps ≤ polyBound x.length c d,
      run M steps M.start (initTape x) = some true) ∧
    (¬ L x → ∃ steps ≤ polyBound x.length c d,
      run M steps M.start (initTape x) = some false)

/-! ### Self-Delimiting Prefix-Free Binary Encodings -/

/-- A binary encoding `enc` is prefix-injective if `enc a ++ r₁ = enc b ++ r₂` forces `a = b`
and `r₁ = r₂`. -/
def PrefixInj {α : Type*} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

/-- Self-delimiting binary encoding of a natural number. -/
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

theorem decodeNatPF_encodeNatPF (n : ℕ) (r : List Bool) :
    decodeNatPF (encodeNatPF n ++ r) = some (n, r) := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
      cases n with
      | zero => simp [encodeNatPF, decodeNatPF]
      | succ m =>
          have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
          have ih' := ih ((m + 1) / 2) hlt r
          simp only [encodeNatPF, List.cons_append, decodeNatPF, ih']
          have hdiv : 2 * ((m + 1) / 2) + (if (m + 1) % 2 = 1 then 1 else 0) = m + 1 := by
            by_cases hmod : (m + 1) % 2 = 1 <;> simp [hmod] <;> omega
          simpa [beq_iff_eq] using hdiv

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have h1 := decodeNatPF_encodeNatPF a r₁
  have h2 := decodeNatPF_encodeNatPF b r₂
  rw [h, h2] at h1
  cases h1
  exact ⟨rfl, rfl⟩

/-- Self-delimiting binary encoding of `Fin n`. -/
def encodeFinPF (n : ℕ) (x : Fin n) : List Bool :=
  encodeNatPF x.val

theorem prefixInj_encodeFinPF (n : ℕ) : PrefixInj (encodeFinPF n) := by
  intro a b r₁ r₂ h
  have hn := prefixInj_encodeNatPF a.val b.val r₁ r₂ h
  exact ⟨Fin.ext hn.1, hn.2⟩

/-- Self-delimiting binary encoding of a list of values. -/
def encodeListPF {α : Type*} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type*} {enc : α → List Bool} (henc : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs ys r₁ r₂ h
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil =>
          simp only [encodeListPF, List.cons_append, List.nil_append, List.cons.injEq,
            true_and] at h
          exact ⟨rfl, h⟩
      | cons y ys =>
          simp [encodeListPF] at h
  | cons x xs ih =>
      cases ys with
      | nil =>
          simp [encodeListPF] at h
      | cons y ys =>
          simp only [encodeListPF, List.cons_append, List.append_assoc, List.cons.injEq,
            true_and] at h
          have hx := henc x y _ _ h
          have hxy : x = y := hx.1
          subst hxy
          have hxs := ih ys hx.2
          have hxsEq : xs = ys := hxs.1
          subst hxsEq
          exact ⟨rfl, hxs.2⟩

/-- Self-delimiting binary encoding of a function on `Fin n`. -/
def encodeFinFun {α : Type*} (enc : α → List Bool) : (n : ℕ) → (Fin n → α) → List Bool
  | 0, _ => []
  | n + 1, f => enc (f 0) ++ encodeFinFun enc n (fun i => f i.succ)

theorem prefixInj_encodeFinFun {α : Type*} {enc : α → List Bool} (henc : PrefixInj enc)
    (n : ℕ) : PrefixInj (encodeFinFun enc n) := by
  induction n with
  | zero =>
      intro f g r₁ r₂ h
      simp only [encodeFinFun, List.nil_append] at h
      exact ⟨Subsingleton.elim f g, h⟩
  | succ n ih =>
      intro f g r₁ r₂ h
      simp only [encodeFinFun, List.append_assoc] at h
      have h0 := henc (f 0) (g 0) _ _ h
      have htl := ih (fun i => f i.succ) (fun i => g i.succ) r₁ r₂ h0.2
      refine ⟨funext (fun i => ?_), htl.2⟩
      refine Fin.cases h0.1 (fun j => ?_) i
      exact congrFun htl.1 j

/-! ### Undirected Dynamic Networks, Edge-Interior Sinks & Dynamic Transshipment (`arXiv:1503.02835v1`) -/

/-- Canonical undirected edge `e = {u, v}` with `u < v`, integer capacity `cap`,
and positive integer transit time `transit > 0` (`Section 2`). -/
structure UndirEdge (n : ℕ) where
  u : Fin n
  v : Fin n
  uv_lt : u.val < v.val
  cap : ℕ
  transit : ℕ
  transit_pos : 0 < transit
  deriving DecidableEq

/-- Strict lexicographic ordering on `(u, v)` ensuring simple duplicate-free edge lists. -/
def edgeLt {n : ℕ} (a b : UndirEdge n) : Bool :=
  decide (a.u.val < b.u.val ∨ (a.u.val = b.u.val ∧ a.v.val < b.v.val))

/-- An instance of the decision problem `k`-Sink Location on undirected dynamic networks:
`n` vertices, strictly sorted edge list `edges`, vertex supplies `supply`, and horizon `horizon`. -/
structure SinkLocInst where
  n : ℕ
  edges : List (UndirEdge n)
  edges_sorted : edges.Pairwise (fun a b => edgeLt a b = true)
  supply : Fin n → ℕ
  horizon : ℕ

/-- An edge-interior sink position `x = (e, tauU, tauV)` (`Section 2`) strictly splitting an
undirected edge `e = {u, v}` with positive integer transit distances `tauU + tauV = τ(e)`. -/
structure EdgeSink (inst : SinkLocInst) where
  eIdx : Fin inst.edges.length
  tauU : ℕ
  tauV : ℕ
  tauU_pos : 0 < tauU
  tauV_pos : 0 < tauV
  sum_eq : tauU + tauV = (inst.edges[eIdx]).transit
  deriving DecidableEq

/-- A `k`-sink placement on `inst` (`vSinks` on vertices plus distinct-edge strictly-interior
sinks `eSinks`, total at most `k`). Placing at most one interior sink per edge is without loss of
generality (`arXiv:1503.02835v1`, Lemma 1). -/
structure SinkPlacement (inst : SinkLocInst) (k : ℕ) where
  vSinks : Finset (Fin inst.n)
  eSinks : List (EdgeSink inst)
  eSinks_nodup : (eSinks.map EdgeSink.eIdx).Nodup
  card_le : vSinks.card + eSinks.length ≤ k

/-- Directed arc in the subdivided Hoppe-Tardos network `G' = (V', A')` of Lemma 1, where
`V' = Fin n ⊕ Fin m` combines original vertices with interior edge-sink nodes. -/
structure DirArc (n m : ℕ) where
  src : Fin n ⊕ Fin m
  dst : Fin n ⊕ Fin m
  cap : ℕ
  transit : ℕ
  transit_pos : 0 < transit
  deriving DecidableEq

/-- Predicate deciding whether a subdivided node `w : Fin inst.n ⊕ Fin pl.eSinks.length` is a
designated sink. -/
def isSinkNode (inst : SinkLocInst) {k : ℕ} (pl : SinkPlacement inst k) :
    Fin inst.n ⊕ Fin pl.eSinks.length → Bool
  | .inl v => decide (v ∈ pl.vSinks)
  | .inr _ => true

/-- Build the subdivided bidirectional arc list `A'` of Lemma 1 (`arXiv:1503.02835v1`, §2). -/
def subdivArcs (inst : SinkLocInst) {k : ℕ} (pl : SinkPlacement inst k) :
    List (DirArc inst.n pl.eSinks.length) :=
  (List.finRange inst.edges.length).flatMap fun ei =>
    let e := inst.edges[ei]
    match (List.finRange pl.eSinks.length).find? (fun j => decide ((pl.eSinks[j]).eIdx = ei)) with
    | none =>
        [ ⟨.inl e.u, .inl e.v, e.cap, e.transit, e.transit_pos⟩,
          ⟨.inl e.v, .inl e.u, e.cap, e.transit, e.transit_pos⟩ ]
    | some j =>
        let es := pl.eSinks[j]
        [ ⟨.inl e.u, .inr j, e.cap, es.tauU, es.tauU_pos⟩,
          ⟨.inr j, .inl e.u, e.cap, es.tauU, es.tauU_pos⟩,
          ⟨.inl e.v, .inr j, e.cap, es.tauV, es.tauV_pos⟩,
          ⟨.inr j, .inl e.v, e.cap, es.tauV, es.tauV_pos⟩ ]

/-- Initial supply at subdivided node `w`. -/
def initSupply (inst : SinkLocInst) (m : ℕ) : Fin inst.n ⊕ Fin m → ℕ
  | .inl v => inst.supply v
  | .inr _ => 0

/-- Total outflow departing node `w` at step `s`. -/
def stepOutflow {n m : ℕ} (arcs : List (DirArc n m)) (flow : Fin arcs.length → ℕ → ℕ)
    (w : Fin n ⊕ Fin m) (s : ℕ) : ℕ :=
  ∑ a : Fin arcs.length, if (arcs[a]).src = w then flow a s else 0

/-- Total inflow arriving at node `w` at step `s`. -/
def stepInflow {n m : ℕ} (arcs : List (DirArc n m)) (flow : Fin arcs.length → ℕ → ℕ)
    (w : Fin n ⊕ Fin m) (s : ℕ) : ℕ :=
  ∑ a : Fin arcs.length,
    if (arcs[a]).dst = w ∧ (arcs[a]).transit ≤ s then
      flow a (s - (arcs[a]).transit)
    else 0

/-- Discrete-time integral dynamic transshipment (`Hoppe-Tardos`, `arXiv:1503.02835v1`, §2 & Lemma 1):
all flows depart and arrive within `inst.horizon`, respect arc capacities, never exceed available
supply plus cumulative arrivals at any node (including sinks), and completely clear every non-sink
node by `inst.horizon`. -/
def HasDynamicTransshipment (inst : SinkLocInst) {k : ℕ} (pl : SinkPlacement inst k) : Prop :=
  let arcs := subdivArcs inst pl
  ∃ flow : Fin arcs.length → ℕ → ℕ,
    (∀ a : Fin arcs.length, ∀ t : ℕ, flow a t ≤ (arcs[a]).cap) ∧
    (∀ a : Fin arcs.length, ∀ t : ℕ, inst.horizon < t + (arcs[a]).transit → flow a t = 0) ∧
    (∀ w : Fin inst.n ⊕ Fin pl.eSinks.length, ∀ t : ℕ, t ≤ inst.horizon →
      (∑ s ∈ Finset.range (t + 1), stepOutflow arcs flow w s) ≤
        initSupply inst pl.eSinks.length w + ∑ s ∈ Finset.range (t + 1), stepInflow arcs flow w s) ∧
    (∀ w : Fin inst.n ⊕ Fin pl.eSinks.length, isSinkNode inst pl w = false →
      (∑ s ∈ Finset.range (inst.horizon + 1), stepOutflow arcs flow w s) =
        initSupply inst pl.eSinks.length w +
          ∑ s ∈ Finset.range (inst.horizon + 1), stepInflow arcs flow w s)

/-- `inst` admits an evacuation of all supplies to at most `k` sinks within `inst.horizon`. -/
def HasEvacuation (inst : SinkLocInst) (k : ℕ) : Prop :=
  ∃ pl : SinkPlacement inst k, HasDynamicTransshipment inst pl

/-- Prefix-free binary encoding of an `UndirEdge n`. -/
def encodeUndirEdge (n : ℕ) (e : UndirEdge n) : List Bool :=
  encodeFinPF n e.u ++ encodeFinPF n e.v ++ encodeNatPF e.cap ++ encodeNatPF e.transit

theorem prefixInj_encodeUndirEdge (n : ℕ) : PrefixInj (encodeUndirEdge n) := by
  intro e₁ e₂ r₁ r₂ heq
  dsimp only [encodeUndirEdge] at heq
  simp only [List.append_assoc] at heq
  have hu := prefixInj_encodeFinPF n e₁.u e₂.u _ _ heq
  have hue : e₁.u = e₂.u := hu.1
  have hv := prefixInj_encodeFinPF n e₁.v e₂.v _ _ hu.2
  have hve : e₁.v = e₂.v := hv.1
  have hc := prefixInj_encodeNatPF e₁.cap e₂.cap _ _ hv.2
  have hce : e₁.cap = e₂.cap := hc.1
  have ht := prefixInj_encodeNatPF e₁.transit e₂.transit r₁ r₂ hc.2
  have hte : e₁.transit = e₂.transit := ht.1
  cases e₁
  cases e₂
  dsimp only at hue hve hce hte
  subst hue hve hce hte
  exact ⟨rfl, ht.2⟩

/-- Canonical prefix-free binary encoding of `SinkLocInst`. -/
def encodeSinkLocInst (inst : SinkLocInst) : List Bool :=
  encodeNatPF inst.n ++
    encodeListPF (encodeUndirEdge inst.n) inst.edges ++
    encodeFinFun encodeNatPF inst.n inst.supply ++
    encodeNatPF inst.horizon

theorem encodeSinkLocInst_injective : Function.Injective encodeSinkLocInst := by
  intro i₁ i₂ heq
  rcases i₁ with ⟨n₁, e₁, es₁, s₁, h₁⟩
  rcases i₂ with ⟨n₂, e₂, es₂, s₂, h₂⟩
  dsimp only [encodeSinkLocInst] at heq
  simp only [List.append_assoc] at heq
  have hn := prefixInj_encodeNatPF n₁ n₂ _ _ heq
  have hne : n₁ = n₂ := hn.1
  subst hne
  have he := prefixInj_encodeListPF (prefixInj_encodeUndirEdge n₁) e₁ e₂ _ _ hn.2
  have hee : e₁ = e₂ := he.1
  subst hee
  have hs := prefixInj_encodeFinFun prefixInj_encodeNatPF n₁ s₁ s₂ _ _ he.2
  have hse : s₁ = s₂ := hs.1
  subst hse
  have hh := prefixInj_encodeNatPF h₁ h₂ [] [] (by simpa using hs.2)
  have hhe : h₁ = h₂ := hh.1
  subst hhe
  rfl

/-- Decision language for `k`-Sink Location (`arXiv:1503.02835v1`, Section 4 Problem 1) for a fixed
positive integer `k`. -/
def FixedKSinkLocationLang (k : ℕ) : Language := fun x =>
  ∃ inst : SinkLocInst, x = encodeSinkLocInst inst ∧ HasEvacuation inst k

/--
**Open Problem (`arXiv:1503.02835v1`, Abstract & Section 4 Problem 1):**
For every fixed integer `k ≥ 1`, is the `k`-Sink Location decision problem on general undirected
dynamic networks solvable in polynomial time (`P`)?
-/
def FixedKSinkLocationUndirectedInP : Prop :=
  ∀ k : ℕ, 0 < k → InP (FixedKSinkLocationLang k)

/-! ### Sanity Theorems -/

/-- Single undirected edge `0 — 1` with `cap = 1`, `transit = 2`. -/
def singleEdge : UndirEdge 2 where
  u := 0
  v := 1
  uv_lt := by decide
  cap := 1
  transit := 2
  transit_pos := by decide

/-- Two-vertex instance `n = 2`, `edges = [0—1 (cap=1, transit=2)]`, `supply = [1, 1]`,
`horizon = 1`. -/
def singleEdgeInst : SinkLocInst where
  n := 2
  edges := [singleEdge]
  edges_sorted := by simp
  supply := fun _ => 1
  horizon := 1

/-- Placing `1` midpoint sink (`tauU = 1, tauV = 1`) in the interior of `singleEdge`. -/
def singleEdgeMidpoint : SinkPlacement singleEdgeInst 1 where
  vSinks := ∅
  eSinks := [⟨⟨0, by decide⟩, 1, 1, by decide, by decide, rfl⟩]
  eSinks_nodup := by simp
  card_le := by simp

theorem singleEdgeInst_hasEvacuation_one : HasEvacuation singleEdgeInst 1 := by
  refine ⟨singleEdgeMidpoint, ?_⟩
  let arcs := subdivArcs singleEdgeInst singleEdgeMidpoint
  let flow : Fin arcs.length → ℕ → ℕ := fun a t =>
    if t = 0 ∧ (arcs[a]).dst = .inr ⟨0, by decide⟩ then 1 else 0
  refine ⟨flow, ?_, ?_, ?_, ?_⟩
  · intro a t
    by_cases ht : t = 0
    · subst ht; revert a; decide
    · simp [flow, ht]
  · intro a t ht
    by_cases ht0 : t = 0
    · subst ht0; revert a ht; decide
    · simp [flow, ht0]
  · intro w t ht
    change t ≤ 1 at ht
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · revert w; decide
    · revert w; decide
  · intro w hw
    revert w hw; decide

/-- By contrast, no vertex-only `1`-sink placement (`pl.eSinks = []`) can evacuate
`singleEdgeInst` within `horizon = 1`, illustrating why edge-interior sinks are essential. -/
theorem singleEdgeInst_noVertexOnlyEvacuation :
    ¬ ∃ pl : SinkPlacement singleEdgeInst 1, pl.eSinks = [] ∧ HasDynamicTransshipment singleEdgeInst pl := by
  rintro ⟨pl, heEmpty, flow, _, hhor, _, hclear⟩
  have hvcard : pl.vSinks.card ≤ 1 := by
    have h := pl.card_le
    rw [heEmpty] at h
    simpa using h
  have hex : ∃ v : Fin singleEdgeInst.n, v ∉ pl.vSinks := by
    by_cases h0 : (⟨0, by decide⟩ : Fin singleEdgeInst.n) ∈ pl.vSinks
    · refine ⟨⟨1, by decide⟩, fun h1 => ?_⟩
      have hne : (⟨0, by decide⟩ : Fin singleEdgeInst.n) ≠ ⟨1, by decide⟩ := by decide
      have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin singleEdgeInst.n)) ⊆ pl.vSinks := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard
      omega
    · exact ⟨⟨0, by decide⟩, h0⟩
  rcases hex with ⟨v, hv⟩
  have hs : isSinkNode singleEdgeInst pl (.inl v) = false := by
    simp [isSinkNode, hv]
  have heq := hclear (.inl v) hs
  have hzero : ∀ s ∈ Finset.range (singleEdgeInst.horizon + 1),
      stepOutflow (subdivArcs singleEdgeInst pl) flow (.inl v) s = 0 := by
    intro s _
    apply Finset.sum_eq_zero
    intro a _
    split_ifs with hsrc
    · have htr : 2 ≤ ((subdivArcs singleEdgeInst pl)[a]).transit := by
        have ha : (subdivArcs singleEdgeInst pl)[a] ∈ subdivArcs singleEdgeInst pl :=
          List.getElem_mem a.isLt
        dsimp only [subdivArcs] at ha ⊢
        rw [List.mem_flatMap] at ha
        rcases ha with ⟨ei, _, haei⟩
        have hnone : (List.finRange pl.eSinks.length).find?
            (fun j => decide ((pl.eSinks[j]).eIdx = ei)) = none := by
          cases hf : (List.finRange pl.eSinks.length).find?
              (fun j => decide ((pl.eSinks[j]).eIdx = ei)) with
          | none => rfl
          | some j =>
              have hlen : pl.eSinks.length = 0 := by rw [heEmpty]; rfl
              have hj := j.isLt
              omega
        rw [hnone] at haei
        have hei0 : ei = ⟨0, by decide⟩ :=
          Fin.ext (by have h : ei.val < 1 := ei.isLt; change ei.val = 0; omega)
        subst hei0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at haei
        rcases haei with haeq | haeq <;> (rw [haeq]; exact Nat.le_refl 2)
      exact hhor a s (by change 1 < s + _; omega)
    · rfl
  have hout0 : (∑ s ∈ Finset.range (singleEdgeInst.horizon + 1),
      stepOutflow (subdivArcs singleEdgeInst pl) flow (.inl v) s) = 0 :=
    Finset.sum_eq_zero hzero
  rw [hout0] at heq
  have hsup : initSupply singleEdgeInst pl.eSinks.length (.inl v) = 1 := rfl
  rw [hsup] at heq
  omega

end DriveCurated.Batch224.DB964
