import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0004. Information loss under finite coarsening.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0004
open Finset
variable {S Y : Type} [Fintype S] [Fintype Y]

def prob (p : S → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
def path (p g : S → ℝ) := prob p ∧ (∀ i, |g i| ≤ 1) ∧ ∑ i, p i*g i = 0
def info (p g : S → ℝ) := ∑ i, p i*(g i)^2
def law (p g : S → ℝ) (t : ℝ) (i : S) := p i*(1+t*g i)
def kernel (K : S → Y → ℝ) := ∀ i, prob (K i)
def push (p : S → ℝ) (K : S → Y → ℝ) (j : Y) := ∑ i, p i*K i j
def slope (p g : S → ℝ) (K : S → Y → ℝ) (j : Y) := ∑ i, p i*K i j*g i
def post (p g : S → ℝ) (K : S → Y → ℝ) (j : Y) := slope p g K j / push p K j

def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

def risk (n : ℕ) (p g : S → ℝ) (t : ℝ) (T : (Fin n → S) → ℝ) :=
  ∑ x, iid n (law p g t) x * (T x-t)^2
def rate (n : ℕ) (p g : S → ℝ) :=
  if n*info p g ≤ 1 then 1 else 1/(n*info p g)
def estimate (n : ℕ) (p g : S → ℝ) (x : Fin n → S) :=
  if n*info p g ≤ 1 then 0 else (∑ i, g (x i))/(n*info p g)

def loss (n : ℕ) (p g : S → ℝ) (b c t : ℝ) (T : (Fin n → S) → ℝ) :=
  ∑ x, iid n (law p g t) x * (T x-(b+c*t))^2
def rule (n : ℕ) (p g : S → ℝ) (b c : ℝ) (x : Fin n → S) :=
  b+c*estimate n p g x

def reveal [DecidableEq S] (a : S → ℝ) (i : S) : Option S → ℝ
  | none => 1-a i
  | some j => if i = j then a i else 0

def disappears {A B : Type} [Fintype A] [Fintype B] (p g : A → ℚ) (K : A → B → ℚ) : Bool :=
  decide (∀ j, (∑ i, p i*K i j*g i) = 0)

/-- The same finite-sample risk certificate is used before and
after a channel. The estimand is b+c*t for |t| at most one. -/
def certificate (n : ℕ) (p g : S → ℝ) (b c : ℝ) :=
  (∀ t : ℝ, |t| ≤ 1 → loss n p g b c t (rule n p g b c) ≤ 2*c^2*rate n p g) ∧
  (∀ T R, (∀ t : ℝ, |t| ≤ 1 → loss n p g b c t T ≤ R) →
    3*c^2*rate n p g ≤ 256*R) ∧
  ((∃ T, ∀ t : ℝ, |t| ≤ 1 → loss n p g b c t T ≤ 0) ↔ c = 0) ∧
  (info p g = 0 →
    (∀ t : ℝ, |t| ≤ 1 → loss n p g b c t (fun _ => b) ≤ c^2) ∧
    ∀ T R, (∀ t : ℝ, |t| ≤ 1 → loss n p g b c t T ≤ R) → c^2 ≤ R)

/-- DRG-1 for one-dimensional finite affine paths and arbitrary
known finite coarsening channels, including selective nonresponse. -/
def OpenProblem : Prop :=
  (∀ {A B : Type} [Fintype A] [Fintype B] (p g : A → ℝ) (K : A → B → ℝ),
    path p g → kernel K →
      let q := push p K
      let f := post p g K
      path q f ∧ (∀ t, push (law p g t) K = law q f t) ∧
      info q f ≤ info p g ∧ (info q f = 0 ↔ ∀ j, slope p g K j = 0) ∧
      ∀ n b c, certificate n p g b c ∧ certificate n q f b c) ∧
  (∀ {A : Type} [Fintype A] [DecidableEq A] (p g a : A → ℝ),
    (∀ i, a i ∈ Set.Icc (0:ℝ) 1) → kernel (reveal a) ∧
    info (push p (reveal a)) (post p g (reveal a)) =
      (∑ i, p i*a i*(g i)^2) + (∑ i, p i*(1-a i)*g i)^2 / (∑ i, p i*(1-a i))) ∧
  ∀ {A B : Type} [Fintype A] [Fintype B] (u v : A → ℚ) (W : A → B → ℚ),
    path (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) →
    kernel (fun i j => (W i j : ℝ)) →
    (disappears u v W = true ↔
      info (push (fun i => (u i : ℝ)) (fun i j => (W i j : ℝ)))
        (post (fun i => (u i : ℝ)) (fun i => (v i : ℝ)) (fun i j => (W i j : ℝ))) = 0)

end Boundless.Curated.CS_H_CI_0004
