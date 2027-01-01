import Init

/-! CS-A-ARCH-0021. Offline general caching, forced loading.
Folwarczný and Sgall, arXiv:1506.07905, Question 1.3 (sub-four branch). -/
namespace Boundless.Curated.CS_A_ARCH_0021

structure Instance where
  capacity : Nat
  pages : List (Nat × Nat)
  requests : List Nat

def Valid (x : Instance) : Prop :=
  0 < x.capacity ∧ (∀ p ∈ x.pages, 0 < p.1 ∧ p.1 ≤ x.capacity) ∧
  ∀ i ∈ x.requests, i < x.pages.length

abbrev Cache := List Nat

def page (x : Instance) (i : Nat) := x.pages[i]?.getD (0,0)

inductive Serve (x : Instance) : Cache → List Nat → List Cache → Nat → Prop
  | done (s) : Serve x s [] [] 0
  | step {s t r trace cost i} (unique : List.Nodup t) (loaded : i ∈ t)
      (origin : ∀ j ∈ t, j = i ∨ j ∈ s)
      (fits : (t.map fun j => (page x j).1).sum ≤ x.capacity)
      (later : Serve x t r trace cost) :
      Serve x s (i :: r) (t :: trace)
        ((if i ∈ s then 0 else (page x i).2) + cost)

-- Self-delimiting binary numerals, least significant bit first.
def number (n : Nat) : List Bool :=
  if n = 0 then [false] else true :: (n % 2 == 1) :: number (n / 2)
termination_by n
decreasing_by omega

def vector (v : List Nat) := number v.length ++ v.flatMap number

def input (x : Instance) :=
  number x.capacity ++ number x.pages.length ++
  x.pages.flatMap (fun p => number p.1 ++ number p.2) ++ vector x.requests

inductive Move where
  | keep
  | pop
  | push (b : Bool)

def applyMove (s : List Bool) : Move → List Bool
  | .keep => s
  | .pop => s.drop 1
  | .push b => b :: s

abbrev Stack := Fin 3 → List Bool

structure Machine (q : Nat) where
  start : Fin q
  transition : Fin q → (Fin 3 → Option Bool) → Option (Fin q × (Fin 3 → Move))

def run {q : Nat} (m : Machine q) : Nat → Fin q → Stack → Option (List Bool)
  | 0, _, _ => none
  | fuel+1, state, s =>
    match m.transition state (fun j => (s j).head?) with
    | none => some (s 2)
    | some (next,action) =>
      run m fuel next (fun j => applyMove (s j) (action j))

def OpenProblem : Prop :=
  ∃ (q : Nat) (m : Machine q) (a b c d : Nat),
    0 < b ∧ b ≤ a ∧ a < 4*b ∧
    ∀ x : Instance, Valid x →
      ∃ (trace : List Cache) (paid : Nat),
        run m (c*((input x).length+1)^d+1) m.start
          (fun j => if j = 0 then input x else []) = some (trace.flatMap vector) ∧
        Serve x [] x.requests trace paid ∧
        ∀ other charge, Serve x [] x.requests other charge → b*paid ≤ a*charge

end Boundless.Curated.CS_A_ARCH_0021
