import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_A_SYS_0047
namespace Calibrate
variable {I H O R : Type} [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R]

-- obs is the exact queried tuple. U is the set of held-out configurations.
def covers (U : Finset I) (q : ℕ) (e : R) (obs : H → O) (s : H → I → R)
    (predict : O → I → R) :=
  ∀ h, ∃ a : Finset I, a ⊆ U ∧ q ≤ a.card ∧
    ∀ i ∈ a, s h i-e ≤ predict (obs h) i ∧ predict (obs h) i ≤ s h i+e

def compatible (U : Finset I) (q : ℕ) (e : R) (obs : H → O) (s : H → I → R)
    (a : H → Finset I) :=
  (∀ h, a h ⊆ U ∧ q ≤ (a h).card) ∧
  ∀ h g, obs h = obs g → ∀ i ∈ a h, i ∈ a g → s h i-s g i ≤ 2*e

noncomputable def estimator (e : R) (obs : H → O) (s : H → I → R)
    (a : H → Finset I) (o : O) (i : I) : R :=
  sSup {x | ∃ h, obs h = o ∧ i ∈ a h ∧ x = s h i-e}


def criterionGoal : Prop := ∀ {I H O R : Type} [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R] (U : Finset I) (q : ℕ) (e : R) (obs : H → O) (s : H → I → R),
    (∃ predict, covers U q e obs s predict) ↔ ∃ a, compatible U q e obs s a
def possible (U : Finset I) (q : ℕ) (obs : H → O) (s : H → I → R) :=
  {e : R | 0 ≤ e ∧ ∃ a, compatible U q e obs s a}


def attainGoal : Prop := ∀ {I H O R : Type} [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R] [Fintype I] (U : Finset I) (q : ℕ) (obs : H → O) (s : H → I → R)
    (_live : (possible U q obs s).Nonempty),
    sInf (possible U q obs s) ∈ possible U q obs s
def data (s : H → I → R) (K : Finset I) (h : H) (i : ↥K) := s h i.val

noncomputable def sizes [Fintype I] [DecidableEq I] (grid : Finset (Finset I))
    (q : Finset I → ℕ) (s : H → I → R) (e : R) : Finset ℕ := by
  classical
  exact (grid.filter fun K => ∃ a, compatible Kᶜ (q K) e (data s K) s a).image Finset.card


def thresholdGoal : Prop := ∀ {I H R : Type} [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R] [Fintype I] [DecidableEq I] (grid : Finset (Finset I))
    (q : Finset I → ℕ) (s : H → I → R) (e : R) (live : (sizes grid q s e).Nonempty),
    IsLeast {k | ∃ K ∈ grid, K.card = k ∧ ∃ f, covers Kᶜ (q K) e (data s K) s f}
      ((sizes grid q s e).min' live)

def minimaxGoal : Prop := ∀ {I H R : Type} [Field R] [ConditionallyCompleteLinearOrder R] [IsStrictOrderedRing R] [Fintype I] [DecidableEq I] (grid : Finset (Finset I))
    (q : Finset I → ℕ) (s : H → I → R) (_live : grid.Nonempty)
    (_valid : ∀ K ∈ grid, (possible Kᶜ (q K) (data s K) s).Nonempty),
    ∃ K ∈ grid, ∃ e : R, 0 ≤ e ∧ (∃ f, covers Kᶜ (q K) e (data s K) s f) ∧
      ∀ J ∈ grid, ∀ d : R, 0 ≤ d → (∃ f, covers Jᶜ (q J) d (data s J) s f) → e ≤ d
end Calibrate
namespace Exchange

def quad (a b c x : ℚ) := a*x*x+b*x+c

def determinant (A B C D x : ℚ) :=
  (A+(D-x)^2)*(C+x^2)-(B+(D-x)*x)^2


def improveGoal : Prop := ∀ (A B C D l x u : ℚ) (_pos : 0 < A+2*B+C)
    (_lo : l < x) (_hi : x < u),
    determinant A B C D x < determinant A B C D l ∨
    determinant A B C D x < determinant A B C D u

def obstructionGoal : Prop := ∀ {I : Type} (D : Finset I) (f g pred : I → ℚ)
    (e : ℚ) (m : ℕ) (_many : 2*m < D.card)
    (_sep : ∀ i ∈ D, f i - g i > 2*e)
    (badF badG : Finset I)
    (_okF : ∀ i ∈ D, i ∉ badF → f i - e ≤ pred i)
    (_okG : ∀ i ∈ D, i ∉ badG → pred i ≤ g i + e),
    m < badF.card ∨ m < badG.card
end Exchange

def OpenProblem : Prop :=
  Calibrate.criterionGoal ∧
  Calibrate.attainGoal ∧
  Calibrate.thresholdGoal ∧
  Calibrate.minimaxGoal ∧
  Exchange.improveGoal ∧
  Exchange.obstructionGoal
end Boundless.Curated.CS_A_SYS_0047
