import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! CS-H-CI-0060. Causal B7. Width for pre-specified averages of treatment effects.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_H_CI_0060
open Finset
variable {S : Type} [Fintype S]
def missed (l h : S → ℝ) (x : ℝ) (P : S → ℝ) (s : S) :=
  if l s ≤ x ∧ x ≤ h s then 0 else P s
def width (l h P : S → ℝ) := ∑ s, P s * (h s - l s)

def iid (n : ℕ) (p : S → ℝ) (x : Fin n → S) := ∏ i, p (x i)

def row (μ f : S → ℝ) (x : S × Bool) :=
  μ x.1 / 2 * (1 + (if x.2 then f x.1 else -f x.1)/2)
def mean (ν f : S → ℝ) := ∑ x, ν x * f x
def honest (μ ν : S → ℝ) (F : Set (S → ℝ)) (n : ℕ) (α : ℝ)
    (l h : (Fin n → S × Bool) → ℝ) :=
  (∀ s, l s ≤ h s) ∧ ∀ f ∈ F, ∑ s, missed l h (mean ν f) (iid n (row μ f)) s ≤ α

def dot (n : ℕ) (μ h f : S → ℝ) := (n:ℝ) * ∑ i, μ i * h i * f i


def mass (μ : S → ℝ) (G : Finset S) := ∑ i ∈ G, μ i
open scoped Classical in
def weights (μ : S → ℝ) (G : Finset S) (i : S) :=
  if i ∈ G then μ i / mass μ G else 0
def smooth (d : S → S → ℝ) : Set (S → ℝ) :=
  {f | (∀ i, |f i| ≤ 1) ∧ ∀ i j, |f i - f j| ≤ d i j}

/-- G is the target, B is an averaging block, and D is a distance
to G measured in units of response variation. -/
def geometry (μ D : S → ℝ) (d : S → S → ℝ) (G B N : Finset S) (n : ℕ) (r : ℝ) :=
  0 < mass μ G ∧ G ⊆ B ∧ 0 < r ∧ r ≤ 1 ∧ n * mass μ B * r^2 = 1 ∧
  (B = G ∨ ∀ i ∈ G, ∀ j ∈ B, d i j ≤ 3*r) ∧
  (∀ i, 0 ≤ D i) ∧ (∀ i ∈ G, D i = 0) ∧ (∀ i j, |D i - D j| ≤ d i j) ∧
  (∀ i, D i < r/2 → i ∈ N) ∧ mass μ N ≤ 4 * mass μ B

def regionRate (μ : S → ℝ) (d : S → S → ℝ) (G : Finset S) (n : ℕ) (r α t : ℝ) :=
  (∀ l u, honest μ (weights μ G) (smooth d) n α l u →
    r/16 ≤ width l u (iid n (row μ 0))) ∧
  (∃ l u, honest μ (weights μ G) (smooth d) n α l u ∧
    ∀ s, u s - l s ≤ 6*(1+t)*r)

/-- For any linear average, all local directions bound the null expected
length from below. One local direction suffices for an attainable fixed
width. Set t = 4 / sqrt α for a fixed confidence level. -/
def modulusBounds : Prop :=
  ∀ (S : Type) [Fintype S] (μ ν : S → ℝ) (F : Set (S → ℝ)) (n : ℕ) (α t : ℝ),
    (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 → (0 : S → ℝ) ∈ F →
    IsCompact F → Convex ℝ F → (∀ f ∈ F, -f ∈ F) →
    (∀ f ∈ F, ∀ s, |f s| ≤ 1) → α ≤ 1/4 → 0 < t → 16 ≤ α*t^2 →
    (∀ f ∈ F, dot n μ f f ≤ 1 → ∀ l u, honest μ ν F n α l u →
      |mean ν f|/8 ≤ width l u (iid n (row μ 0))) ∧
    (∃ h ∈ F, dot n μ h h ≤ 1 ∧ ∃ l u, honest μ ν F n α l u ∧
      ∀ s, u s - l s ≤ 2*(1+t)*|mean ν h|)

/-- With smoothness measured by d, a region of effective mass μ(B)
has optimal width of order r = 1 / sqrt (n μ(B)). B can coincide
with G, or can be a larger local block in the smoothing regime. -/
def OpenProblem : Prop :=
  modulusBounds ∧
  ∀ (S : Type) [Fintype S] (μ D : S → ℝ) (d : S → S → ℝ) (G B N : Finset S)
    (n : ℕ) (r α t : ℝ), (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
    geometry μ D d G B N n r → α ≤ 1/4 → 0 < t → 16 ≤ α*t^2 →
    regionRate μ d G n r α t

end Boundless.Curated.CS_H_CI_0060
