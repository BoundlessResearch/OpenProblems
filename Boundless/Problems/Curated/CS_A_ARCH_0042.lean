import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-A-ARCH-0042.
namespace Boundless.Curated.CS_A_ARCH_0042
namespace Switch
variable {S A : Type}
def Safe (E : S → A → S → Bool → Prop) (H : ℕ) (s : S) :=
  ∃ W : S → ℕ → Prop, W s H ∧ ∀ u k, W u k → 0 < k ∧ k ≤ H ∧
    ∃ a, (∃ v b, E u a v b) ∧ ∀ v b, E u a v b → W v (if b then H else k-1)
def Ranked (E : S → A → S → Bool → Prop) (H : ℕ) (s : S) :=
  ∃ R : S → Prop, R s ∧ ∃ r : S → ℕ, ∀ u, R u → 0 < r u ∧ r u ≤ H ∧
    ∃ a, (∃ v b, E u a v b) ∧ ∀ v b, E u a v b → R v ∧ (b = false → r v < r u)
end Switch
namespace Receiver
variable {C I D Q : Type}
structure Plan (C I D Q : Type) where
  needs : C → I → D → Prop
  counts : Q → ℕ → ℕ → Prop

def Conflict (p : Plan C I D Q) (i j : I) :=
  ∃ c d e, p.needs c i d ∧ p.needs c j e ∧ d ≠ e

def Implement (p : Plan C I D Q) (T B : ℕ) :=
  (∃ tag : I → Fin T, ∃ decode : C → Fin T → Option D,
    ∀ c i d, p.needs c i d → decode c (tag i) = some d) ∧
  (∃ occ : Q → ℕ → ℕ → ℕ, ∀ q a r, p.counts q a r →
    r + occ q a r = a ∧ occ q a r ≤ B)

def Bound (p : Plan C I D Q) (T B : ℕ) :=
  (∃ color : I → Fin T, ∀ i j, Conflict p i j → color i ≠ color j) ∧
  (∀ q a r, p.counts q a r → r ≤ a ∧ a ≤ r+B)

end Receiver
namespace Joint
variable {S A C I D Q : Type}
structure Machine (S A C I D Q : Type) where
  edge : S → A → S → Bool → Prop
  need : S → A → C → I → D → Prop
  count : S → A → Q → ℕ → ℕ → Prop

variable (m : Machine S A C I D Q)
def enabled (B : ℕ) {T : ℕ} (tag : I → Fin T) (dec : C → Fin T → Option D)
    (s : S) (a : A) :=
  (∀ c i d, m.need s a c i d → dec c (tag i) = some d) ∧
  ∀ q x y, m.count s a q x y → ∃ z, y + z = x ∧ z ≤ B

def restrict (P : S → A → Prop) (s : S) (a : A) (v : S) (b : Bool) :=
  P s a ∧ m.edge s a v b

def summary (P : S → A → Prop) : Receiver.Plan C I D Q where
  needs c i d := ∃ s a, P s a ∧ m.need s a c i d
  counts q x y := ∃ s a, P s a ∧ m.count s a q x y

def Feasible (s : S) (T B H : ℕ) :=
  ∃ tag : I → Fin T, ∃ dec : C → Fin T → Option D,
    Switch.Safe (restrict m (enabled m B tag dec)) H s

def Certificate (s : S) (T B H : ℕ) :=
  ∃ P, Receiver.Bound (summary m P) T B ∧ Switch.Ranked (restrict m P) H s

end Joint
namespace Joint
def burst (n : ℕ) : Machine Unit Unit Unit Unit Unit Unit where
  edge _ _ _ b := b = true
  need _ _ _ i d := i = d
  count _ _ _ x y := (x ≤ n ∧ y = 0) ∨ (x = n ∧ y ≤ n)

end Joint
namespace Slots
def Feasible (n h t : ℕ) :=
  ∃ slot : Fin n → Fin h, ∃ tag : Fin n → Fin t,
    ∃ decode : Fin h → Fin t → Option (Fin n),
    ∀ i, decode (slot i) (tag i) = some i

end Slots

def OpenProblem : Prop :=
  (∀ (S A C I D Q : Type) (m : Joint.Machine S A C I D Q) (s : S) (T B H : ℕ),
    Joint.Feasible m s T B H ↔ Joint.Certificate m s T B H) ∧
  (∀ n B, Joint.Feasible (Joint.burst n) () 1 B 1 ↔ n ≤ B) ∧
  ∀ n h t, Slots.Feasible n h t ↔ n ≤ h*t
end Boundless.Curated.CS_A_ARCH_0042
