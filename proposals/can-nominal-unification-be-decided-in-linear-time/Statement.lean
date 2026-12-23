/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B146db-SE730): can nominal
unification be decided in linear time?

Source: C. Urban, A. M. Pitts and M. J. Gabbay, Nominal Unification (CSL 2003; Theoretical
Computer Science 323, 2004; https://gabbay.org.uk/papers/nomu.html), Conclusion: "In any case, it
remains to be investigated whether the swapping and freshness computations that we have added to
ordinary, first-order unification result in greater than linear-time complexity." Best known:
quadratic algorithms (Levy and Villaret, RTA 2010 / ACM TOCL 2012; Calvès and Fernández 2010) and
`O(n log n · α(n))` (Ma, Siek, Christiansen and Friedman, preprint 2018); first-order unification is
linear (Paterson–Wegman, Martelli–Montanari).

What `Goal` states: there are `c_w, c_t ≥ 1` and one deterministic word-RAM program which, on the
word encoding (length `n`) of every nominal unification problem whose symbols are numbered below
`n`, halts within `c_t (n + 1)` steps with words of `c_w (⌊log₂(n + 1)⌋ + 1)` bits and outputs a
nonzero word iff the problem has a solution.

Strength: `Goal` is the DECISION version (is there a solution `(∇, σ)`?). A linear-time algorithm
computing most general unifiers implies it; `Goal` does not require outputting a unifier.

Modelling choices:
* Terms and judgements as in Urban–Pitts–Gabbay (Fig. 2): atoms, suspensions `π · X` with `π` a
  list of swappings (applied right to left), abstractions `a.t`, and function symbols applied to
  argument lists (covering unit, pairs and `f t`). Freshness `∇ ⊢ a # t` and α-equivalence
  `∇ ⊢ t ≈ t'` are given by the syntax-directed rules; for suspensions `a # π·X` needs
  `π⁻¹(a) # X ∈ ∇`, and `π·X ≈ π'·X` needs `a # X ∈ ∇` for every `a` in the disagreement set.
  Substitution is capturing and acts on suspensions by `σ(π·X) = π·σ(X)`. A solution of a problem
  (equations `t ≈? t'` and freshness constraints `a #? t`) is a pair `(∇, σ)` satisfying all of
  them, exactly as defined in the source.
* Input: a prefix-free list of words (tags `0`–`3`, symbol numbers, list lengths), stored in
  `mem[0..n−1]` with `n` in `regs[0]`. Promise: every word is `< n`, i.e. atoms, variables and
  function symbols are numbered by integers below the input length (renaming symbols injectively
  preserves solvability). Since `2^w > n`, no input word is truncated: this repairs the supplied
  statement, whose decider had to be correct on arbitrary `List ℕ` inputs and so was refuted by
  out-of-range words aliasing in-range ones modulo `2^w`.
* Word RAM (as in `SubsetSumDeterministicNearLinear`): `w`-bit words, arithmetic and bitwise
  operations modulo `2^w`, shifts, indirect addressing, conditional jumps; `Θ(log n)`-bit words.
  The algorithm must be deterministic.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Forall2

namespace Boundless.Problems.Curated.NominalUnificationLinearTime

/-- Word-RAM instructions on `w`-bit words. -/
inductive Instr where
  | loadConst (dst val : Nat)
  | mov (dst src : Nat)
  | loadInd (dst addrReg : Nat)
  | storeInd (addrReg src : Nat)
  | add (dst a b : Nat)
  | sub (dst a b : Nat)
  | mul (dst a b : Nat)
  | div (dst a b : Nat)
  | bitAnd (dst a b : Nat)
  | bitOr (dst a b : Nat)
  | bitXor (dst a b : Nat)
  | shl (dst a b : Nat)
  | shr (dst a b : Nat)
  | jz (reg target : Nat)
  | jlt (a b target : Nat)
  | halt (outReg : Nat)

/-- A program is a fixed finite list of instructions. -/
abbrev Prog := List Instr

/-- Machine state. -/
structure State where
  pc : Nat
  regs : Nat → Nat
  mem : Nat → Nat
  halted : Bool
  output : Nat

/-- Truncate to a `w`-bit word. -/
def maskWord (w x : Nat) : Nat := x % 2 ^ w

/-- Initial state: input words in `mem[0..]`, their number in `regs[0]`. -/
def init (w : Nat) (input : List Nat) : State :=
  { pc := 0
    regs := fun r => if r = 0 then maskWord w input.length else 0
    mem := fun a => maskWord w (input.getD a 0)
    halted := false
    output := 0 }

/-- Update one register. -/
def setReg (st : State) (d v : Nat) : State :=
  { st with pc := st.pc + 1, regs := fun r => if r = d then v else st.regs r }

/-- One step (a missing instruction halts with output 0). -/
def step (w : Nat) (prog : Prog) (st : State) : State :=
  if st.halted then st
  else match prog[st.pc]? with
  | none => { st with halted := true, output := 0 }
  | some ins =>
    match ins with
    | .loadConst d v => setReg st d (maskWord w v)
    | .mov d s => setReg st d (st.regs s)
    | .loadInd d a => setReg st d (st.mem (st.regs a))
    | .storeInd a s =>
        { st with pc := st.pc + 1, mem := fun m => if m = st.regs a then st.regs s else st.mem m }
    | .add d a b => setReg st d (maskWord w (st.regs a + st.regs b))
    | .sub d a b => setReg st d (maskWord w (st.regs a - st.regs b))
    | .mul d a b => setReg st d (maskWord w (st.regs a * st.regs b))
    | .div d a b => setReg st d (maskWord w (if st.regs b = 0 then 0 else st.regs a / st.regs b))
    | .bitAnd d a b => setReg st d (maskWord w (st.regs a &&& st.regs b))
    | .bitOr d a b => setReg st d (maskWord w (st.regs a ||| st.regs b))
    | .bitXor d a b => setReg st d (maskWord w (st.regs a ^^^ st.regs b))
    | .shl d a b => setReg st d (maskWord w (st.regs a <<< min w (st.regs b)))
    | .shr d a b => setReg st d (maskWord w (st.regs a >>> min w (st.regs b)))
    | .jz r tgt => { st with pc := if st.regs r = 0 then tgt else st.pc + 1 }
    | .jlt a b tgt => { st with pc := if st.regs a < st.regs b then tgt else st.pc + 1 }
    | .halt o => { st with halted := true, output := st.regs o }

/-- Iterate `step`. -/
def runSteps (w : Nat) (prog : Prog) : Nat → State → State
  | 0, st => st
  | k + 1, st => runSteps w prog k (step w prog st)

/-- Run for `steps` steps from the initial state. -/
def run (w : Nat) (prog : Prog) (steps : Nat) (input : List Nat) : State :=
  runSteps w prog steps (init w input)

/-- A permutation of atoms as a list of swappings, applied right to left. -/
abbrev Perm := List (ℕ × ℕ)

/-- Swap `a` and `b` in atom `c`. -/
def swap (p : ℕ × ℕ) (c : ℕ) : ℕ := if c = p.1 then p.2 else if c = p.2 then p.1 else c

/-- Action of a permutation on an atom. -/
def act (π : Perm) (c : ℕ) : ℕ := π.foldr swap c

/-- Nominal terms: atoms, suspensions `π · X`, abstractions `a.t`, function applications. -/
inductive Term where
  | atom (a : ℕ)
  | susp (π : Perm) (X : ℕ)
  | abs (a : ℕ) (t : Term)
  | app (f : ℕ) (args : List Term)

mutual
  /-- Action of a permutation on a term. -/
  def Term.perm (π : Perm) : Term → Term
    | .atom a => .atom (act π a)
    | .susp π' X => .susp (π ++ π') X
    | .abs a t => .abs (act π a) (Term.perm π t)
    | .app f args => .app f (Term.permList π args)

  /-- Action of a permutation on a list of terms. -/
  def Term.permList (π : Perm) : List Term → List Term
    | [] => []
    | t :: ts => Term.perm π t :: Term.permList π ts
end

/-- Freshness environment: a finite list of assumptions `a # X`. -/
abbrev FreshEnv := List (ℕ × ℕ)

/-- Freshness judgement `∇ ⊢ a # t`. -/
inductive Fresh (env : FreshEnv) : ℕ → Term → Prop where
  | atom {a b : ℕ} : a ≠ b → Fresh env a (.atom b)
  | absSame {a : ℕ} {t : Term} : Fresh env a (.abs a t)
  | absDiff {a b : ℕ} {t : Term} : a ≠ b → Fresh env a t → Fresh env a (.abs b t)
  | app {a f : ℕ} {args : List Term} : (∀ t ∈ args, Fresh env a t) → Fresh env a (.app f args)
  | susp {a X : ℕ} {π : Perm} : (act π.reverse a, X) ∈ env → Fresh env a (.susp π X)

/-- α-equivalence judgement `∇ ⊢ t ≈ t'`. -/
inductive AlphaEq (env : FreshEnv) : Term → Term → Prop where
  | atom {a : ℕ} : AlphaEq env (.atom a) (.atom a)
  | absSame {a : ℕ} {t u : Term} : AlphaEq env t u → AlphaEq env (.abs a t) (.abs a u)
  | absDiff {a b : ℕ} {t u : Term} :
      a ≠ b → Fresh env a u → AlphaEq env t (Term.perm [(a, b)] u) →
      AlphaEq env (.abs a t) (.abs b u)
  | app {f : ℕ} {ts us : List Term} :
      List.Forall₂ (AlphaEq env) ts us → AlphaEq env (.app f ts) (.app f us)
  | susp {π π' : Perm} {X : ℕ} :
      (∀ a : ℕ, act π a ≠ act π' a → (a, X) ∈ env) → AlphaEq env (.susp π X) (.susp π' X)

mutual
  /-- Capturing substitution, with `σ(π·X) = π·σ(X)`. -/
  def Term.subst (σ : ℕ → Term) : Term → Term
    | .atom a => .atom a
    | .susp π X => Term.perm π (σ X)
    | .abs a t => .abs a (Term.subst σ t)
    | .app f args => .app f (Term.substList σ args)

  /-- Substitution on a list of terms. -/
  def Term.substList (σ : ℕ → Term) : List Term → List Term
    | [] => []
    | t :: ts => Term.subst σ t :: Term.substList σ ts
end

/-- A nominal unification problem: equations `t ≈? t'` and freshness constraints `a #? t`. -/
structure Problem where
  eqs : List (Term × Term)
  fresh : List (ℕ × Term)

/-- The problem has a solution `(∇, σ)`. -/
def Solvable (P : Problem) : Prop :=
  ∃ (env : FreshEnv) (σ : ℕ → Term),
    (∀ e ∈ P.eqs, AlphaEq env (Term.subst σ e.1) (Term.subst σ e.2)) ∧
    (∀ c ∈ P.fresh, Fresh env c.1 (Term.subst σ c.2))

mutual
  /-- Prefix-free word encoding of a term. -/
  def Term.encode : Term → List ℕ
    | .atom a => [0, a]
    | .susp π X => [1, X, π.length] ++ π.flatMap fun p => [p.1, p.2]
    | .abs a t => [2, a] ++ Term.encode t
    | .app f args => [3, f, args.length] ++ Term.encodeList args

  /-- Encoding of a list of terms (its length is stored by the caller). -/
  def Term.encodeList : List Term → List ℕ
    | [] => []
    | t :: ts => Term.encode t ++ Term.encodeList ts
end

/-- Word encoding of a problem. -/
def Problem.encode (P : Problem) : List ℕ :=
  [P.eqs.length] ++ P.eqs.flatMap (fun e => Term.encode e.1 ++ Term.encode e.2) ++
    [P.fresh.length] ++ P.fresh.flatMap (fun c => [c.1] ++ Term.encode c.2)

/-- Linear-time decision of nominal unification on the word RAM, on encodings whose words are
below the input length. -/
def Goal : Prop :=
  ∃ (prog : Prog) (cw ct : ℕ), 1 ≤ cw ∧ 1 ≤ ct ∧
    ∀ P : Problem, (∀ x ∈ P.encode, x < P.encode.length) →
      let n := P.encode.length
      let st := run (cw * (Nat.log2 (n + 1) + 1)) prog (ct * (n + 1)) P.encode
      st.halted = true ∧ (Solvable P ↔ st.output ≠ 0)

end Boundless.Problems.Curated.NominalUnificationLinearTime
