import Init

/-! CS-J-FAIR-0024, Fair OP-A2. Passive pairwise document ranking.
Bin Huang (@benny108), assisted by OpenAI Codex. -/
namespace Boundless.Curated.CS_J_FAIR_0024

def total {n : Nat} (f : Fin n → Rat) := ((List.finRange n).map f).sum

-- There are K = k*g displayed ranks and N = K*m documents.
-- Slot (r,j) denotes rank r*g+j. Only a document's group is protected.
abbrev Slot (g k : Nat) := Fin k × Fin g
abbrev Doc (g k m : Nat) := Slot g k × Fin m
variable {g k m : Nat}

def slots (f : Slot g k → Rat) := total fun r => total fun j => f (r,j)
def docs (f : Doc g k m → Rat) := slots fun b => total fun i => f (b,i)
def size (g k m : Nat) := k*g*m

structure Attention (g k : Nat) where
  weight : Slot g k → Rat
  spread : ∀ r, 1/2 ≤ weight r ∧ weight r ≤ 2
  normalized : slots weight = ((k*g:Nat):Rat)

-- The sample, including both identities and the preferred side, is public
-- to the learner. No choice of query is delegated to it.
structure Preference (g k m : Nat) where
  win : Doc g k m → Doc g k m → Rat
  prob : ∀ x y, 0 ≤ win x y ∧ win x y ≤ 1
  reciprocal : ∀ x y, win x y + win y x = 1

def borda (p : Preference g k m) (x : Doc g k m) :=
  docs (fun y => p.win x y) / size g k m

abbrev Data (g k m : Nat) := List (Doc g k m × Doc g k m × Bool)

def observe (p : Preference g k m) (f : Data g k m → Rat) : Nat → Data g k m → Rat
  | 0,s => f s
  | n+1,s =>
    (docs fun x => docs fun y =>
      p.win x y * observe p f n ((x,y,true)::s) +
      (1-p.win x y) * observe p f n ((x,y,false)::s)) / (size g k m:Rat)^2

-- The policy is an actual distribution on ordered lists without replacement.
structure Policy (g k m : Nat) where
  seeds : Nat
  prob : Fin seeds → Rat
  nonneg : ∀ t, 0 ≤ prob t
  normalized : total prob = 1
  rank : Fin seeds → Slot g k → Doc g k m
  distinct : ∀ t i j, rank t i = rank t j → i = j

def share (R : Policy g k m) (i : Slot g k) (a : Fin g) :=
  total fun t => if (R.rank t i).1.2 = a then R.prob t else 0

def fair (ε : Rat) (R : Policy g k m) :=
  ∀ i a, 1-ε ≤ (g:Rat)*share R i a ∧ (g:Rat)*share R i a ≤ 1+ε

def value (w : Attention g k) (p : Preference g k m) (R : Policy g k m) :=
  (total fun t => R.prob t * slots (fun i => w.weight i * borda p (R.rank t i))) / (k*g:Nat)

abbrev Learner (g k m : Nat) (ε : Rat) :=
  Data g k m → {R : Policy g k m // fair ε R}

def regret (w : Attention g k) (p : Preference g k m) {ε : Rat}
    (A : Learner g k m ε) (n : Nat) (R : Policy g k m) :=
  value w p R - observe p (fun s => value w p (A s).val) n []

-- Square the expected value gap, with saturation for small samples.
def rate (g k m n : Nat) : Rat :=
  min 1 (((size g k m * m.log2 : Nat):Rat) / n)

def interior (p : Preference g k m) :=
  ∀ x y, 1/4 ≤ p.win x y ∧ p.win x y ≤ 3/4

def OpenProblem : Prop :=
  ∃ c C : Rat, 0 < c ∧ c ≤ C ∧
    ∀ (g k m n : Nat), 2 ≤ g → 1 ≤ k → 2 ≤ m → 1 ≤ n →
    ∀ (ε : Rat), 0 ≤ ε → ∀ w : Attention g k,
    (∃ A : Learner g k m ε, ∀ p : Preference g k m, ∀ R : Policy g k m, fair ε R →
      (max (regret w p A n R) 0)^2 ≤ C * rate g k m n) ∧
    (∀ A : Learner g k m ε, ∃ p : Preference g k m, interior p ∧
      ∃ R : Policy g k m, fair 0 R ∧ fair ε R ∧
        (∀ Q : Policy g k m, value w p Q ≤ value w p R) ∧
        0 ≤ regret w p A n R ∧ c * rate g k m n ≤ (regret w p A n R)^2)

end Boundless.Curated.CS_J_FAIR_0024
