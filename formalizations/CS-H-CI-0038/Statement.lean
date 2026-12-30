import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Fintype.EquivFin

/-! CS-H-CI-0038 (TST-2). Screen-then-estimate discovery.
Bin Huang (@benny108), assisted by OpenAI Codex.
The observation records both stages and can encode sample reuse.
-/
namespace Boundless.Curated.CS_H_CI_0038
section
variable {X A I J : Type} [Fintype X] [Fintype A] [Fintype I] [Fintype J]

def score (K g : X → A → ℝ) := ∑ x, ∑ d, K x d * g x d

def rule (ok : X → A → Prop) (K : X → A → ℝ) :=
  (∀ x d, 0 ≤ K x d) ∧ (∀ x, ∑ d, K x d = 1) ∧
  (∀ x d, ¬ ok x d → K x d = 0)

def feasible (ok : X → A → Prop) (P : I → X → A → ℝ)
    (F : J → X → A → ℝ) (a t : ℝ) :=
  ∃ K, rule ok K ∧ (∀ i, t ≤ score K (P i)) ∧ (∀ j, score K (F j) ≤ a)

def mix (w : I → ℝ) (P : I → X → A → ℝ) (x : X) (d : A) :=
  ∑ i, w i * P i x d
noncomputable def costs (ok : X → A → Prop) (P : I → X → A → ℝ)
    (F : J → X → A → ℝ) (a : ℝ) : Set ℝ :=
  {c | ∃ (w : I → ℝ) (v : J → ℝ) (z : X → ℝ), (∀ i, 0 ≤ w i) ∧
      (∑ i, w i = 1) ∧ (∀ j, 0 ≤ v j) ∧
      (∀ x d, ok x d → mix w P x d ≤ z x + mix v F x d) ∧
      c = (∑ x, z x) + (∑ j, v j)*a}

end
variable {X L I J : Type} [Fintype X] [Fintype L] [DecidableEq L]
  [Fintype I] [Fintype J]

noncomputable def power (truth : I → Finset L) (law : I → X → ℝ) (i : I) (x : X) (d : Finset L) : ℝ :=
  law i x * ((d ∩ truth i).card : ℝ) / (truth i).card

noncomputable def fdr (truth : J → Finset L) (law : J → X → ℝ) (j : J) (x : X) (d : Finset L) : ℝ :=
  law j x * ((d \ truth j).card : ℝ) / (max 1 d.card : ℕ)

def valid (law : I → X → ℝ) :=
  (∀ i x, 0 ≤ law i x) ∧ (∀ i, ∑ x, law i x = 1)

structure Experiment (X L I J : Type) [Fintype X] where
  screen : X → Finset L
  signal : I → Finset L
  alt : I → X → ℝ
  truth : J → Finset L
  law : J → X → ℝ
  altLaw : valid alt
  allLaw : valid law
  nonempty : ∀ i, (signal i).Nonempty
  covered : ∀ i, ∃ j, truth j = signal i ∧ law j = alt i
  global : ∃ j, truth j = ∅

/-- Exact minimax recall for arbitrary finite experiments at each sample size. -/
def Frontier : Prop :=
  ∀ (X L I J : Type) [Fintype X] [Fintype L] [DecidableEq L]
    [Fintype I] [Fintype J] [Nonempty I] (e : Experiment X L I J)
    (a : ℝ), 0 ≤ a → a ≤ 1 →
    ∃ t, IsGreatest {r | feasible (fun x d => d ⊆ e.screen x) (power e.signal e.alt)
      (fdr e.truth e.law) a r} t ∧
      IsLeast (costs (fun x d => d ⊆ e.screen x) (power e.signal e.alt)
        (fdr e.truth e.law) a) t

/-- Under the global null, record the k screened labels and the labels
whose individual tests pass at level a/k, even for tests not reported.
No independence between the two sets is imposed. -/
abbrev Outcome (m : ℕ) := Finset (Fin m) × Finset (Fin m)
open scoped Classical
noncomputable def prob {m : ℕ} (p : Outcome m → ℝ) (E : Outcome m → Prop) :=
  ∑ x, if E x then p x else 0

def nullRates (m k : ℕ) (a : ℝ) : Set ℝ :=
  {r | ∃ p : Outcome m → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    (∀ x, p x ≠ 0 → x.1.card = k) ∧
    (∀ i, prob p (fun x => i ∈ x.2) ≤ a / k) ∧
    r = prob p (fun x => (x.1 ∩ x.2).Nonempty)}

/-- Sharp type I inflation with arbitrary dependence and selection. -/
def Inflation : Prop :=
  ∀ (m k : ℕ) (a : ℝ), 0 < k → k ≤ m → 0 ≤ a → a ≤ 1 →
    IsGreatest (nullRates m k a) (min 1 ((m : ℝ) * (a/k)))

-- none = failed screen, some false = passed with no response, some true = response
def ok (x : Option Bool) (d : Bool) : Prop := d = true → x ≠ none
def payoff (b r : ℝ) (_ : Unit) (x : Option Bool) (d : Bool) : ℝ :=
  if d then x.elim 0 (fun y => if y then b*(1-r) else b*r) else 0
def loss (b : ℝ) (j : Bool) (x : Option Bool) (d : Bool) : ℝ :=
  if j = false ∧ x = some false ∧ d = true then b else 0


/-- Matched observational laws. n+1 observational units, m validation
opportunities with conditional no-response probability q. -/
def MissRate : Prop :=
  ∀ (n m : ℕ) (a q : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ q → q < 1 →
    let e := (1/2 : ℝ)^n
    let b := 1-e
    IsLeast {l | feasible ok (payoff b (q^m)) (loss b) a (1-l)}
      (e + max (b-a) 0 * q^m)

def OpenProblem : Prop := Frontier ∧ Inflation ∧ MissRate
end Boundless.Curated.CS_H_CI_0038
