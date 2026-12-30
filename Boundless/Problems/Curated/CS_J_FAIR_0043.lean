import Mathlib.Analysis.LocallyConvex.Separation

/-! CS-J-FAIR-0043, Fair OP-D5. Finite-sample minimax frontier of a
shared multi-task learner. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0043

-- One distinguished model and m alternatives. Every model acts on ALL tasks.
abbrev Model (m : ℕ) := Option (Fin m)
abbrev Kernel (S : Type) (m : ℕ) := S → Model m → ℝ
abbrev Budget (T : Type) := T × Bool → ℝ
abbrev Contrast (G Y : Type) := Y × G × G
abbrev Test (W T G Y O : Type) := W × T × Option (O → Contrast G Y)

variable {W S T G Y O : Type} {m : ℕ}

def valid (k : Kernel S m) : Prop :=
  (∀ s h, 0 ≤ k s h) ∧ ∀ s, ∑ h, k s h = 1

variable [Fintype S]

-- A world specifies a training-record distribution and population metrics.
-- Events may index multiple strata (e.g. positive and negative true labels).
structure Problem (W S T G Y O : Type) [Fintype S] (m : ℕ) where
  prob : W → S → ℝ
  nonneg : ∀ w s, 0 ≤ prob w s
  total : ∀ w, ∑ s, prob w s = 1
  err : W → T → Model m → ℝ
  errRange : ∀ w t h, err w t h ∈ Set.Icc (0 : ℝ) 1
  rate : W → T → Y → G → Model m → ℝ
  rateRange : ∀ w t y g h, rate w t y g h ∈ Set.Icc (0 : ℝ) 1
  report : S → Model m → O

variable (P : Problem W S T G Y O m)

def gap (w : W) (t : T) (c : Contrast G Y) (h : Model m) :=
  P.rate w t c.1 c.2.1 h - P.rate w t c.1 c.2.2 h

def avg (w : W) (k : Kernel S m) (f : Kernel S m) :=
  ∑ s, ∑ h, k s h * (P.prob w s * f s h)

variable [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype O] [DecidableEq O]

-- Sum of report masses times worst conditional disparities. A report
-- of zero probability contributes zero. Both orders of each pair are tested.
def disparity (w : W) (t : T) (k : Kernel S m) :=
  ∑ o : O, Finset.univ.sup' Finset.univ_nonempty fun c : Contrast G Y =>
    avg P w k fun s h => if P.report s h = o then gap P w t c h else 0

def reachable (b : Budget T) : Prop :=
  ∃ k : Kernel S m, valid k ∧ ∀ w t,
    avg P w k (fun _ => P.err w t) ≤ b (t,false) ∧ disparity P w t k ≤ b (t,true)

-- Each test chooses a world and task, then checks error or uses one
-- signed group contrast per report. Subtract its own target in each cell.
def excess (b : Budget T) (u : Test W T G Y O) (s : S) (h : Model m) : ℝ :=
  P.prob u.1 s * (match u.2.2 with
    | none => P.err u.1 u.2.1 h - b (u.2.1,false)
    | some f => gap P u.1 u.2.1 (f (P.report s h)) h - b (u.2.1,true))

-- The lower bound lets the learner respond separately to each record.
-- One prior may couple tests of different tasks, worlds and metrics.
def obstructed (b : Budget T) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : I → Test W T G Y O) (a : I → ℝ),
    Fintype.card I ≤ Fintype.card S * m + 1 ∧
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
    0 < ∑ s, Finset.univ.inf' Finset.univ_nonempty fun h : Model m =>
      ∑ i, a i * excess P b (u i) s h

def efficient (b : Budget T) : Prop :=
  reachable P b ∧ ∀ b' : Budget T, b' ≤ b → reachable P b' → b ≤ b'

def OpenProblem : Prop :=
  (∀ (W S T G Y O : Type) [Fintype S] [Fintype T] [Fintype G] [Nonempty G]
    [Fintype Y] [Nonempty Y] [Fintype O] [DecidableEq O],
    2 ≤ Fintype.card T → 2 ≤ Fintype.card G → ∀ (m : ℕ) (P : Problem W S T G Y O m),
      ∀ b : Budget T, (reachable P b ↔ ¬ obstructed P b) ∧
        (efficient P b ↔ ¬ obstructed P b ∧ ∀ b' : Budget T, b' < b → obstructed P b')) ∧
  -- Every smaller world subfamily can be learnable, even with just
  -- two tasks and two groups, when the full family is infeasible.
  ∀ n : ℕ, 0 < n → ∀ m : ℕ,
    ∃ (P : Problem (Option (Fin n × Fin m)) (Fin n) Bool Bool Unit Unit m) (b : Budget Bool),
      ¬ reachable P b ∧
      ∀ (I : Type) [Fintype I] (v : I → Option (Fin n × Fin m)), Fintype.card I < n * m + 1 →
        ∃ k : Kernel (Fin n) m, valid k ∧ ∀ i t,
          avg P (v i) k (fun _ => P.err (v i) t) ≤ b (t,false) ∧
          disparity P (v i) t k ≤ b (t,true)

end Boundless.Curated.CS_J_FAIR_0043
