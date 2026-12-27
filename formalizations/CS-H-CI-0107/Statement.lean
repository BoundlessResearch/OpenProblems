import Init

/-! CS-H-CI-0107. Fixed-budget causal graph discovery with a finite response
alphabet and a history-dependent rational answer law. -/
namespace Boundless.Curated.CS_H_CI_0107

abbrev Query := Nat × Nat × Nat
abbrev History := List (Query × Nat)

structure Protocol where
  nodes : Nat
  edge : Nat → Fin nodes → Fin nodes → Bool
  hypotheses : Nat
  prompts : Nat
  questions : Nat
  alphabet : Nat
  denominator : Nat
  weight : Nat → Nat
  likelihood : History → Query → Nat → Nat → Nat

def menu (m : Protocol) : List Query :=
  (List.range m.prompts).flatMap fun i =>
    (List.range m.questions).flatMap fun j =>
      (List.range m.hypotheses).map fun g => (i,j,g)

def valid (m : Protocol) : Prop :=
  0 < m.nodes ∧
  (∀ g < m.hypotheses, ∃ rank : Fin m.nodes → Nat,
    ∀ i j, m.edge g i j = true → rank i < rank j) ∧
  (∀ g < m.hypotheses, ∀ k < m.hypotheses, m.edge g = m.edge k → g = k) ∧
  0 < m.hypotheses ∧ 0 < m.prompts ∧ 0 < m.questions ∧
  0 < m.alphabet ∧ 0 < m.denominator ∧
  (∀ g < m.hypotheses, 0 < m.weight g) ∧
  ∀ h, ∀ q ∈ menu m, ∀ g < m.hypotheses,
    ((List.range m.alphabet).map (fun b => m.likelihood h q b g)).sum = m.denominator

def posterior (m : Protocol) (h : History) (q : Query) (b : Nat)
    (w : Nat → Nat) : Nat → Nat := fun g => w g * m.likelihood h q b g

def peak (xs : List Nat) := xs.foldl max 0

-- The second output counts terminal hypothesis evaluations without caching.
def compute (m : Protocol) : Nat → History → (Nat → Nat) → Nat × Nat
  | 0, _, w => (peak ((List.range m.hypotheses).map w),m.hypotheses)
  | t+1, h, w =>
    let rows := (menu m).map fun q =>
      let children := (List.range m.alphabet).map fun b =>
        compute m t ((q,b)::h) (posterior m h q b w)
      ((children.map Prod.fst).sum,(children.map Prod.snd).sum)
    (peak (rows.map Prod.fst),(rows.map Prod.snd).sum)

-- Policies see the transcript but cannot inspect the true graph index.
structure Policy where
  ask : History → Query
  guess : History → Nat

def legal (m : Protocol) (s : Policy) : Prop :=
  (∀ h, s.ask h ∈ menu m) ∧ ∀ h, s.guess h < m.hypotheses

def score (m : Protocol) (s : Policy) : Nat → History → (Nat → Nat) → Nat
  | 0,h,w => w (s.guess h)
  | t+1,h,w =>
    let q := s.ask h
    ((List.range m.alphabet).map fun b =>
      score m s t ((q,b)::h) (posterior m h q b w)).sum

/-- Exact success threshold, planner cost and a necessary transcript capacity
bound for any competing budget, under the same observation protocol. -/
def OpenProblem : Prop :=
  ∀ m : Protocol, valid m → ∀ t a b : Nat, 0 < b → a ≤ b →
    let mass := ((List.range m.hypotheses).map m.weight).sum
    let out := compute m t [] m.weight
    let target := a * mass * m.denominator ^ t
    (target ≤ b * out.1 ↔
      ∃ s, legal m s ∧ target ≤ b * score m s t [] m.weight) ∧
    out.2 = m.hypotheses *
      (m.prompts * m.questions * m.hypotheses * m.alphabet)^t ∧
    (target ≤ b * out.1 →
      a * mass ≤ b * m.alphabet^t * peak ((List.range m.hypotheses).map m.weight))

end Boundless.Curated.CS_H_CI_0107
