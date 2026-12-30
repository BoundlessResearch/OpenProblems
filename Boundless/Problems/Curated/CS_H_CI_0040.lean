import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
namespace Boundless.Curated.CS_H_CI_0040
-- Bin Huang, ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Mis
noncomputable section
abbrev Cell := Bool × Bool × Bool
-- Conditional joint law of treatment and outcome given a fair binary covariate.
structure Model where
  flip : ℝ
  mass : Bool → Bool → Bool → ℝ
def den (M : Model) (u a : Bool) := M.mass u a true + M.mass u a false
def valid (M : Model) (r : ℝ) :=
  0 ≤ M.flip ∧ 4*M.flip ≤ r ∧
  (∀ u a y, 0 ≤ M.mass u a y) ∧
  (∀ u, den M u true + den M u false = 1) ∧
  ∀ u a, 1/4 ≤ den M u a
def obs (M : Model) (x : Cell) :=
  ((1-M.flip)*M.mass x.1 x.2.1 x.2.2 + M.flip*M.mass (!x.1) x.2.1 x.2.2)/2
def effect (M : Model) (u : Bool) :=
  M.mass u true true / den M u true - M.mass u false true / den M u false
def ate (M : Model) := (effect M true + effect M false)/2
def prob (M : Model) (n : ℕ) (x : Fin n → Cell) := ∏ i, obs M (x i)
def risk (M : Model) (n : ℕ) (g : (Fin n → Cell) → ℝ) :=
  ∑ x, prob M n x * (g x - ate M)^2
end
end Mis
namespace Coarse
noncomputable section
open Mis
abbrev I := Bool × Bool
structure Law where
  x : I → ℝ
  p : I → ℝ
  w : I → Bool
  m : I → Bool → Bool → ℝ
def avg (L : Law) (f : I → ℝ) := ∑ i, L.p i * f i
def sign (b : Bool) : ℝ := if b then 1 else -1
def variance (L : Law) := avg L (fun i => (L.x i - avg L L.x)^2)
def noise (L : Law) := avg L (fun i => (sign (L.w i)-L.x i)^2)
def d (L : Law) (i : I) (a : Bool) := L.m i a true + L.m i a false
def ok (L : Law) (r : ℝ) :=
  Function.Injective L.x ∧ 0 < variance L ∧ noise L ≤ r * variance L ∧
  (∀ i, 0 ≤ L.p i) ∧ (∑ i, L.p i) = 1 ∧
  (∀ i a y, 0 ≤ L.m i a y) ∧ (∀ i, d L i true + d L i false = 1) ∧
  ∀ i a, 1/4 ≤ d L i a
def target (L : Law) := avg L fun i =>
  L.m i true true / d L i true - L.m i false true / d L i false
def dist (L : Law) (c : Cell) := avg L fun i =>
  if L.w i = c.1 then L.m i c.2.1 c.2.2 else 0
def mse (L : Law) (n : ℕ) (g : (Fin n → Cell) → ℝ) :=
  ∑ x, (∏ i, dist L (x i)) * (g x - target L)^2

end
end Coarse
open Mis Coarse
/-- Additional bounded experiments on the same observed alphabet. -/
structure Experiment where
  pmf : Cell → ℝ
  nn : ∀ c, 0 ≤ pmf c
  total : ∑ c, pmf c = 1
  effectSize : ℝ
  bounded : |effectSize| ≤ 1
noncomputable def loss (E : Experiment) (n : ℕ) (g : (Fin n → Cell) → ℝ) :=
  ∑ x, (∏ i, E.pmf (x i)) * (g x - E.effectSize)^2
/-- A26. Squared risk under a noise budget, with no validation observations. -/
def OpenProblem : Prop :=
  (∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ n : ℕ, 0 < n →
    (∃ g, ∀ M, valid M r → risk M n g ≤ 8192*(r^2+1/(n:ℝ))) ∧
    (∀ g, ∃ M, valid M r ∧ (r^2+1/(n:ℝ))/1056 ≤ risk M n g)) ∧
  (∀ r : ℝ, 0 < r → ∀ n : ℕ, 0 < n → ∀ extra : Set Experiment,
    (∃ g, (∀ L, ok L r → mse L n g ≤ 1) ∧ (∀ E ∈ extra, loss E n g ≤ 1)) ∧
    (∀ g, ∃ L, ok L r ∧ 1/144 ≤ mse L n g))
end Boundless.Curated.CS_H_CI_0040
