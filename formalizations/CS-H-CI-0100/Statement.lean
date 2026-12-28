import Init

/-!
CS-H-CI-0100 (LLM-2). Sharp transport bounds for synthetic treatment effects.
Bin Huang (@benny108), assisted by OpenAI Codex. See README.md for the model and sources.
-/
namespace Boundless.Curated.CS_H_CI_0100

abbrev Vector (n : Nat) := Fin n → Rat
abbrev Surface (n : Nat) := Bool → Vector n
def total {n : Nat} (f : Vector n) := ((List.finRange n).map f).sum
def unit (x : Rat) := 0 ≤ x ∧ x ≤ 1
def law {n : Nat} (w : Vector n) := (∀ i, 0 ≤ w i) ∧ total w = 1
def distance (x y : Rat) := if x ≤ y then y-x else x-y

/-- Strata are pre-treatment text profiles. The calibration law covers
the whole source. The nominal real law is conditional on the requested group. -/
structure Study (n : Nat) where
  source : Vector n
  group : Fin n → Bool
  nominal : Vector n
  generated : Surface n
  budget : Bool → Rat
  contamination : Rat

variable {n : Nat}
def inGroup (d : Study n) (w : Vector n) :=
  law w ∧ ∀ i, d.group i = false → w i = 0

def valid (d : Study n) :=
  law d.source ∧ inGroup d d.nominal ∧ (∀ b i, unit (d.generated b i)) ∧
  (∀ b, unit (d.budget b)) ∧ unit d.contamination

def calibrated (d : Study n) (y : Surface n) :=
  (∀ b i, unit (y b i)) ∧
  ∀ b, total (fun i => d.source i * distance (y b i) (d.generated b i)) ≤ d.budget b

def mix (d : Study n) (v : Vector n) : Vector n :=
  fun i => (1-d.contamination)*d.nominal i + d.contamination*v i

def atom (j : Fin n) : Vector n := fun i => if i=j then 1 else 0

def contrast (w : Vector n) (y : Surface n) (b : Bool) :=
  total fun i => w i * (y b i - y (!b) i)

def bias (d : Study n) (estimate : Rat) (b : Bool) (v : Vector n) (y : Surface n) :=
  contrast (mix d v) y b - (if b then estimate else -estimate)

/-- Candidate prices depend only on the two profile laws. Zero-source
coordinates have no calibration cost and require no division. -/
def price (d : Study n) (w : Vector n) (r : Rat) :=
  r=0 ∨ ∃ i, 0 < d.source i ∧ r = w i / d.source i

def penalty (d : Study n) (w cap : Vector n) (r : Rat) :=
  total fun i => cap i * max 0 (w i-r*d.source i)

def certificate (d : Study n) (estimate : Rat) (b : Bool) (j : Fin n) (r t : Rat) :=
  let w := mix d (atom j)
  bias d estimate b (atom j) d.generated +
    r*d.budget b + penalty d w (fun i => 1-d.generated b i) r +
    t*d.budget (!b) + penalty d w (d.generated (!b)) t

/-- Each signed worst-case bias is attained. Its exact value is the
maximum over in-group vertices of the minimum over finite price pairs. -/
def OpenProblem : Prop :=
  ∀ (n : Nat) (d : Study n), valid d → ∀ (estimate : Rat) (b : Bool),
    ∃ (j : Fin n) (y : Surface n) (B : Rat),
      d.group j = true ∧ calibrated d y ∧ bias d estimate b (atom j) y = B ∧
      (∀ v z, inGroup d v → calibrated d z → bias d estimate b v z ≤ B) ∧
      (∀ i, d.group i = true →
        ∃ r t, price d (mix d (atom i)) r ∧ price d (mix d (atom i)) t ∧
          certificate d estimate b i r t ≤ B) ∧
      (∀ r t, price d (mix d (atom j)) r → price d (mix d (atom j)) t →
        B ≤ certificate d estimate b j r t)

end Boundless.Curated.CS_H_CI_0100
