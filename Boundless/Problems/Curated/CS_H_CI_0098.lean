import Init

/-!
CS-H-CI-0098. Matched confounder judgments with a shared expert key.
Bin Huang (@benny108), assisted by OpenAI Codex. See README for the design.
-/
namespace Boundless.Curated.CS_H_CI_0098

structure Setting where
  assisted : Bool
  paraphrase : Bool
  factSupplied : Bool
  pathChecklist : Bool
  familiarNames : Bool

-- A text describes a three-node fork, chain or collider. There is no
-- other backdoor path. Only a common cause warrants adjustment.
structure Path where
  causesTreatment : Bool
  causesOutcome : Bool

def adjust (p : Path) := p.causesTreatment && p.causesOutcome

-- Two text renderings, two naming policies, and a verified first arrow.
-- The other arrow is withheld from the prompt and adjudicated separately.
structure Item where
  verified : Bool
  proxyOutcome : Bool
  reading : Bool → Bool → Path
  unaided : Bool → Bool → Bool → Bool
  veto : Bool → Bool → Bool
  independent : Bool → Bool → Path

def proxy (x : Item) := adjust ⟨x.verified,x.proxyOutcome⟩
def expert (x : Item) (hidden : Bool) := adjust ⟨x.verified,hidden⟩

def decision (x : Item) (c : Setting) : Bool :=
  let p := c.paraphrase
  let f := c.familiarNames
  let r := x.reading p f
  let arrow := if c.factSupplied then x.verified else r.causesTreatment
  let advice := if c.pathChecklist then adjust ⟨arrow,r.causesOutcome⟩ else x.unaided p f arrow
  if c.assisted && x.veto p f then adjust (x.independent p f) else advice

def correct (answer key : Bool) : Int := if answer = key then 1 else 0

abbrev V := Setting → Int
def zero : V := fun _ => 0
def add (x y : V) : V := fun i => x i + y i

-- Conditional change in each correct count if the shared proxy label flips.
def shift (x : Item) : V := fun c =>
  correct (decision x c) (!(proxy x)) - correct (decision x c) (proxy x)

-- All placements of k disagreements among the remaining items.
inductive Feasible : List V → Nat → V → Prop
| nil : Feasible [] 0 zero
| skip {xs k s} (x) : Feasible xs k s → Feasible (x::xs) k s
| take {xs k s} (x) : Feasible xs k s → Feasible (x::xs) (k+1) (add x s)

def settled (xs : List V) (P : Nat → Prop) :=
  ∀ n m s u, P n → P m → Feasible xs n s → Feasible xs m u → s = u

-- Both possible replies must permit exact recovery. An empty branch is settled.
def audit : Nat → List V → (Nat → Prop) → Prop
  | 0,xs,P => settled xs P
  | t+1,xs,P => settled xs P ∨ ∃ (l r : List V) (x : V), xs = l++x::r ∧
    audit t (l++r) P ∧ audit t (l++r) (fun n => P (n+1))

noncomputable def cost (xs : List V) (v : V) := by
  classical exact xs.countP (fun x => decide (x ≠ v))

def base : Setting := ⟨false,false,false,false,false⟩

-- Conditional main effects against the reference and all joint changes.
def contrast (x : Item) : V := fun c => shift x c - shift x base

def sensitive (x : Item) := ∃ c, decision x c ≠ decision x base
noncomputable def varying (xs : List Item) := by
  classical exact xs.countP (fun x => decide (sensitive x))

-- All expert keys are possible exactly on candidates with a verified
-- treatment arrow. The others have known adjustment status and are removed.
def eligible (xs : List Item) := xs.filter (fun x => x.verified)

/-- Full grading effects with count information and comparison-only
identification with no count information, on the same matched panel. -/
def OpenProblem : Prop :=
  (∀ x : Item, (∃ h, expert x h ≠ proxy x) ↔ x.verified = true) ∧
  (∀ (panel : List Item) (P : Nat → Prop) (t : Nat),
    let items := eligible panel
    (∀ k, P k → k ≤ items.length) →
    (∃ j, P j ∧ 0 < j ∧ j < items.length) →
    (audit t (items.map shift) P ↔
      (∃ v, cost (items.map shift) v ≤ t) ∧
      ∀ i j, P i → P j → i < j → items.length + i < j + t)) ∧
  (∀ (panel : List Item) (t : Nat),
    let items := eligible panel
    audit t (items.map contrast) (fun _ => True) ↔ varying items ≤ t) ∧
  (∀ (x : Item) (p f : Bool),
    let c : Setting := ⟨false,p,true,true,f⟩
    let h := {c with assisted := true}
    decision x h ≠ decision x c ↔
      x.veto p f = true ∧ adjust (x.independent p f) ≠
        (x.verified && (x.reading p f).causesOutcome))

  ∧ (∀ (x : Item) (f : Bool), x.verified = true →
    let c : Setting := ⟨false,false,true,true,f⟩
    let p := {c with paraphrase := true}
    decision x c ≠ decision x p ↔
      (x.reading false f).causesOutcome ≠ (x.reading true f).causesOutcome)
  ∧ (∀ (x : Item) (p f : Bool), x.verified = true →
    let c : Setting := ⟨false,p,false,true,f⟩
    decision x c ≠ decision x {c with factSupplied := true} ↔
      (x.reading p f).causesTreatment = false ∧ (x.reading p f).causesOutcome = true)

end Boundless.Curated.CS_H_CI_0098
