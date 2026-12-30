import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Bin Huang (@benny108), ORCID 0009-0003-6759-8393. OpenAI Codex assisted.
namespace Boundless.Curated.CS_H_CI_0074
variable {I : Type} [Fintype I]
def dot (u v : I → ℝ) := ∑ i, u i * v i
variable {Z W : Type} [Fintype Z] [Fintype W]
def compatible (P : Z → W → ℝ) (b r : Z → ℝ) :=
  ∃ h : W → ℝ, ∀ z, |b z - dot (P z) h| ≤ r z

def annihilates (P : Z → W → ℝ) (c : Z → ℝ) :=
  ∀ w, ∑ z, c z * P z w = 0

def bounded (P : Z → W → ℝ) (b r : Z → ℝ) (B : W → ℝ) :=
  ∃ h : W → ℝ, (∀ z, |b z - dot (P z) h| ≤ r z) ∧ ∀ w, |h w| ≤ B w

def score (P : Z → W → ℝ) (b r : Z → ℝ) (B : W → ℝ) (c : Z → ℝ) :=
  |dot c b| - (∑ z, |c z| * r z) - ∑ w, |∑ z, c z * P z w| * B w

def tolerance (d : Z → ℝ) (D : Z → W → ℝ) (B : W → ℝ) (z : Z) :=
  d z + ∑ w, D z w * B w

variable {Z W U : Type} [Fintype Z] [Fintype W] [Fintype U]
def rowLaw {I J : Type} [Fintype J] (P : I → J → ℝ) :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

-- L is the law of U given Z. R is the law of W given U, independent of Z.
-- The conditional mean of Y given U,Z is m(U).
structure Latent (U Z W : Type) [Fintype U] [Fintype W] where
  L : Z → U → ℝ
  R : U → W → ℝ
  m : U → ℝ
  h : W → ℝ
  lLaw : rowLaw L
  rLaw : rowLaw R
  bridge : ∀ u, m u = dot (R u) h

def matrix (e : Latent U Z W) (z : Z) (w : W) := ∑ u, e.L z u * e.R u w
def outcome (e : Latent U Z W) (z : Z) := dot (e.L z) e.m
variable {Ω K : Type} [Fintype Ω] [Fintype K]
open scoped Classical
def reject (Q : Z → W → ℝ) (y : Z → ℝ) (B : W → ℝ) (t : ℝ) :=
  ∃ c, 0 < score Q y (fun _ => t) B c

variable {Ω K Z W : Type} [Fintype Ω] [Fintype K] [Fintype Z] [Fintype W]
  [DecidableEq W] {n : ℕ}
open scoped Classical
noncomputable def empirical (w : K → Z → Ω → Fin n → W) (o : Ω) (k : K)
    (z : Z) (j : W) := (∑ i, if w k z o i = j then (1:ℝ) else 0) / n
noncomputable def response (y : K → Z → Ω → Fin n → ℝ) (o : Ω) (k : K)
    (z : Z) := (∑ i, y k z o i) / (n:ℝ)
noncomputable def kernel (i j : Bool) : ℝ := if i = j then 3/4 else 1/4
noncomputable def law (bad z u w y : Bool) : ℝ :=
  kernel z u * kernel u w / 2 +
    if bad && z then (if u = y then 1/64 else -1/64) else 0
noncomputable def obs (bad z w y : Bool) := ∑ u, law bad z u w y
noncomputable def valid (bad : Bool) : Prop :=
  ∀ u, ∃ m : ℝ, ∀ z, (∑ w, law bad z u w true) = kernel z u * m


/-- Finite negative-control proxy screening at fixed treatment and covariates. -/
def OpenProblem : Prop :=
  (∀ {Z W U : Type} [Fintype Z] [Fintype W] [Fintype U] (e : Latent U Z W) (z : Z),
    outcome e z = dot (matrix e z) e.h) ∧
  (∀ {Z W : Type} [Fintype Z] [Fintype W] (P : Z → W → ℝ) (b r : Z → ℝ) (_hr : ∀ z, 0 ≤ r z),
    compatible P b r ↔
    ∀ c : Z → ℝ, annihilates P c → |dot c b| ≤ ∑ z, |c z| * r z) ∧
  (∀ {Z W : Type} [Fintype Z] [Fintype W] (P : Z → W → ℝ) (b r : Z → ℝ) (B : W → ℝ)
    (_hr : ∀ z, 0 ≤ r z) (_hB : ∀ w, 0 ≤ B w),
    bounded P b r B ↔ ∀ c, score P b r B c ≤ 0) ∧
  (∀ {Z W : Type} [Fintype Z] [Fintype W] (P Q : Z → W → ℝ) (b y d : Z → ℝ) (D : Z → W → ℝ)
    (B h : W → ℝ) (_eq : ∀ z, b z = dot (P z) h) (_bh : ∀ w, |h w| ≤ B w)
    (_ey : ∀ z, |y z - b z| ≤ d z) (_ep : ∀ z w, |P z w - Q z w| ≤ D z w),
    ∀ c, score Q y (tolerance d D B) B c ≤ 0) ∧
  (∀ {Ω K Z W : Type} [Fintype Ω] [Fintype K] [Fintype Z] [Fintype W] [DecidableEq W] {n : ℕ} (μ : Ω → ℝ) (_pos : ∀ o, 0 ≤ μ o) (_hn : 0 < n)
    (w : K → Z → Ω → Fin n → W) (y : K → Z → Ω → Fin n → ℝ)
    (B h : K → W → ℝ) (_bh : ∀ k j, |h k j| ≤ B k j)
    (t : ℝ) (_ht : 0 < t) (V : K → Z → ℝ)
    (_diag : ∀ k z i, ∑ o, μ o * (y k z o i - h k (w k z o i))^2 ≤ V k z)
    (_off : ∀ k z i j, i ≠ j → ∑ o, μ o *
      ((y k z o i - h k (w k z o i)) * (y k z o j - h k (w k z o j))) = 0),
    (∑ o, if ∃ k, reject (empirical w o k) (response y o k) (B k) t then μ o else 0) ≤
      (∑ k, ∑ z, V k z / n) / t^2) ∧
    (∀ b z u w y, 0 < law b z u w y) ∧
    (∀ b z u w, ∑ y, law b z u w y = kernel z u * kernel u w) ∧
    (∀ b z, ∑ u, ∑ w, ∑ y, law b z u w y = 1) ∧
    obs false = obs true ∧ valid false ∧ ¬ valid true ∧
    ¬ ∃ rule : (Bool → Bool → Bool → ℝ) → Prop, ∀ b, rule (obs b) ↔ valid b
end Boundless.Curated.CS_H_CI_0074
