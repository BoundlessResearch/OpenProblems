import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt

/- CS-A-ARCH-0043 (OP-AR1710). Exact snapshot rollback.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_A_ARCH_0043
open Finset
noncomputable section
open scoped Classical

abbrev Path := List ℕ
abbrev SetOfPaths := Finset Path

-- States label distinct bit patterns. Each allowed instruction takes one unit.
structure Device where
  n : ℕ
  start : Fin n
  step : Fin n → ℕ → Fin n
  allowed : Set Path
  single : ∀ x, [x] ∈ allowed

def state (d : Device) (v : Path) := v.foldl d.step d.start

def reaches (d : Device) (u v : Path) (r : ℕ) : Prop :=
  ∃ code : List Path, code.length ≤ r ∧ (∀ block ∈ code, block ∈ d.allowed) ∧
    code.flatten.foldl d.step (state d u) = state d v

def legal (T : SetOfPaths) (m : ℕ) (C : SetOfPaths) : Prop :=
  [] ∈ C ∧ C ⊆ T ∧ C.card ≤ m

def line (x : Path) := (range (x.length+1)).image (fun i => x.take i)

def covers (d : Device) (C : SetOfPaths) (v : Path) (r : ℕ) :=
  ∃ u ∈ C, reaches d u v r

-- Count placements by inclusion-exclusion over missed requests.
def candidates (T : SetOfPaths) (d : Device) (v : Path) (r : ℕ) :=
  T.filter (fun u => reaches d u v r)

def count (T V : SetOfPaths) (d : Device) (m : ℕ) (r : Path → ℕ) : ℤ :=
  ∑ S ∈ V.powerset, (-1:ℤ)^S.card *
    (if ∃ v ∈ S, reaches d [] v (r v) then 0 else
      ∑ j ∈ range m, (Nat.choose
        (((T.erase []) \ S.biUnion (fun v => candidates T d v (r v))).card) j : ℤ))

def FixedFrontier : Prop :=
  ∀ (T V : SetOfPaths) (d : Device) (m : ℕ) (r : Path → ℕ),
    [] ∈ T → V ⊆ T →
    count T V d m r = ((T.powerset.filter (fun C => legal T m C ∧
      ∀ v ∈ V, covers d C v (r v))).card : ℤ)

def chainOK (x : Path) (m r : ℕ) (d : Device) :=
  ∃ C, legal (line x) m C ∧ ∀ v ∈ line x, covers d C v r

def ordinary (d : Device) := ∀ b ∈ d.allowed, b.length = 1

-- A common state alphabet embedded in the token alphabet for hard examples.
def hard (d : Device) : Prop :=
  ordinary d ∧ (∃ x i j, i ≠ j ∧ d.step i x = d.step j x) ∧
  ∃ a b c : Fin d.n, d.step (d.step a b.val) c.val ≠ d.step a (d.step b c.val).val

def ChainFrontier : Prop :=
  (∀ (x : Path) (m r : ℕ), 1 ≤ m → m ≤ x.length →
    ((∀ d, chainOK x m r d) ↔ x.length / m ≤ r) ∧
    (∃ d, hard d ∧ ∀ j, chainOK x m j d ↔ x.length / m ≤ j)) ∧
  ∃ M : ℕ → ℕ, (∀ c : ℕ, ∃ N, ∀ k ≥ N, c * M k ≤ k) ∧
    ∀ x : Path, 0 < x.length → 1 ≤ M x.length ∧ M x.length ≤ x.length ∧
      ∀ d, chainOK x (M x.length) (max 1 (Nat.log 2 x.length)) d

def tree (T : SetOfPaths) := [] ∈ T ∧ ∀ v ∈ T, ∀ u : Path, u <+: v → u ∈ T
def leaves (T : SetOfPaths) := T.filter (fun v => ∀ w ∈ T, v <+: w → v = w)

-- A writer sees the full draft tree. There is no leaf signal at write time.
def online (T : SetOfPaths) (m : ℕ) (fee ratio : ℝ) (scale : Path → ℝ)
    (d : Device) : Prop :=
  ∃ write : Path → Bool, let C := T.filter (fun u => write u)
                         legal T m C ∧ ∀ v ∈ leaves T, ∃ r : ℕ,
                           covers d C v r ∧ fee*C.card + r ≤ ratio*scale v

def window (T : SetOfPaths) (v : Path) (budget : ℝ) :=
  T.filter (fun u => u <+: v ∧ ((v.length - u.length : ℕ) : ℝ) ≤ budget)

def packing (T : SetOfPaths) (m : ℕ) (fee ratio : ℝ) (scale : Path → ℝ) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧
    let W := fun v => window T v (ratio*scale v - fee*t)
    (∀ v ∈ leaves T, (W v).Nonempty) ∧
    ∀ S ⊆ leaves T, (∀ v ∈ S, [] ∉ W v) →
      (∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (W v) (W w)) → S.card < t

def oracle (m : ℕ) (fee : ℝ) (v : Path) :=
  fee + if m = 1 then (v.length : ℝ) else min fee v.length

def TreeFrontier : Prop :=
  ∀ T m (fee : ℝ), tree T → 1 ≤ m → m ≤ T.card → 0 < fee →
    (∀ (scale : Path → ℝ), (∀ v ∈ leaves T, 0 < scale v) → ∀ ratio : ℝ,
      (∀ d, online T m fee ratio scale d) ↔ packing T m fee ratio scale) ∧
    (∃ d, hard d ∧
      (∀ (scale : Path → ℝ), (∀ v ∈ leaves T, 0 < scale v) → ∀ ratio : ℝ,
        online T m fee ratio scale d ↔ packing T m fee ratio scale) ∧
      ∀ v ∈ leaves T, ∀ b : ℝ,
      (∃ C, legal T m C ∧ ∃ r : ℕ, covers d C v r ∧ fee*C.card + r ≤ b) ↔
        oracle m fee v ≤ b)

-- An explicit unnormalized replay intercept from the uncovered radius tails.
def intercept (d : Device) (x : Path) (q : ℝ) (C : SetOfPaths) :=
  ∑ v ∈ line x, q^v.length *
    ∑ r ∈ range v.length, (if Disjoint C (candidates (line x) d v r) then (1:ℝ) else 0)

def envelope (d : Device) (x : Path) (m : ℕ) (q fee : ℝ) :=
  let z := ∑ v ∈ line x, q^v.length
  let F := (line x).powerset.filter (legal (line x) m)
  F.filter (fun C => ∀ B ∈ F, intercept d x q C - intercept d x q B ≤
    fee*z*((B.card : ℝ) - C.card))

def achieves (d : Device) (x : Path) (m : ℕ) (q fee : ℝ) (C : SetOfPaths) (b : ℝ) :=
  legal (line x) m C ∧ ∃ r : Path → ℕ, (∀ v ∈ line x, covers d C v (r v)) ∧
    fee*C.card + (∑ v ∈ line x, q^v.length * r v) / (∑ v ∈ line x, q^v.length) ≤ b

def Geometric : Prop :=
  ∀ d x m (q fee : ℝ), 1 ≤ m → m ≤ List.length x → 0 < q → q < 1 → 0 < fee →
    (envelope d x m q fee).Nonempty ∧
    ∀ C, C ∈ envelope d x m q fee ↔ legal (line x) m C ∧
      ∀ B b, achieves d x m q fee B b → achieves d x m q fee C b

def OpenProblem : Prop := FixedFrontier ∧ ChainFrontier ∧ TreeFrontier ∧ Geometric
end
end Boundless.Curated.CS_A_ARCH_0043
