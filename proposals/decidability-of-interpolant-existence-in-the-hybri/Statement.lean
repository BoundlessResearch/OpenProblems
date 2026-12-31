/-!
Open Problem SE1057 (`arXiv:2602.15821v3`, LICS 2026 / LMCS, Section 7):
Is interpolant existence decidable in the hybrid `μ`-calculus (`H^μ`), i.e.,
the extension of hybrid modal logic `H` (with nominals, no `@`) by fixed points?

Primary Source:
- Jean Christoph Jung, Jędrzej Kołodziejski, and Frank Wolter,
  "Computation and Size of Interpolants for Hybrid Modal Logics",
  arXiv:2602.15821v3 [cs.LO], Dec 2026 (LICS 2026 / submitted to LMCS),
  Section 2 and Section 7.
-/

namespace DriveCurated.Batch255.SE1057

/-- Prefix-free property for binary encodings. -/
def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b r1 r2 : _, enc a ++ r1 = enc b ++ r2 → a = b ∧ r1 = r2

private theorem append_assoc_local {α : Type} :
    ∀ (xs ys zs : List α), (xs ++ ys) ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (append_assoc_local xs ys zs)

def natToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n => (if n % 2 = 1 then true else false) :: natToBitsAux fuel (n / 2)

def natToBits (n : Nat) : List Bool :=
  natToBitsAux (n + 1) n

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private theorem lt_two_pow_succ : ∀ n : Nat, n < 2 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
    have h := lt_two_pow_succ n
    change n + 1 < (2 ^ (n + 1)) * 2
    omega

private theorem bitsToNat_natToBitsAux :
    ∀ (k n : Nat), n < 2 ^ k → bitsToNat (natToBitsAux k n) = n
  | 0, n, hn => by
    change n < 1 at hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | _ + 1, 0, _ => rfl
  | k + 1, m + 1, hn => by
    have hdiv : (m + 1) / 2 < 2 ^ k := by
      change m + 1 < (2 ^ k) * 2 at hn
      omega
    have ih := bitsToNat_natToBitsAux k ((m + 1) / 2) hdiv
    simp only [natToBitsAux, bitsToNat]
    rw [ih]
    by_cases h : (m + 1) % 2 = 1 <;> simp [h] <;> omega

private theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n :=
  bitsToNat_natToBitsAux (n + 1) n (lt_two_pow_succ n)

def tagBits : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: tagBits bs

private theorem prefixInj_tagBits : PrefixInj tagBits := by
  intro bs1
  induction bs1 with
  | nil =>
    intro bs2 r1 r2 h
    cases bs2 with
    | nil =>
      dsimp [tagBits] at h
      injection h with _ hr
      exact ⟨rfl, hr⟩
    | cons _ _ =>
      dsimp [tagBits] at h
      cases h
  | cons b1 bs1 ih =>
    intro bs2 r1 r2 h
    cases bs2 with
    | nil =>
      dsimp [tagBits] at h
      cases h
    | cons b2 bs2 =>
      dsimp [tagBits] at h
      injection h with _ h1
      injection h1 with hb h2
      have res := ih bs2 r1 r2 h2
      have eq1 := res.1
      subst hb; subst eq1
      exact ⟨rfl, res.2⟩

def encodeNatPF (n : Nat) : List Bool :=
  tagBits (natToBits n)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r1 r2 h
  have res := prefixInj_tagBits (natToBits a) (natToBits b) r1 r2 h
  have ha := bitsToNat_natToBits a
  have hb := bitsToNat_natToBits b
  have hbits : bitsToNat (natToBits a) = bitsToNat (natToBits b) := congrArg bitsToNat res.1
  rw [ha, hb] at hbits
  exact ⟨hbits, res.2⟩

def encodePairPF {α β : Type} (ea : α → List Bool) (eb : β → List Bool) : α × β → List Bool
  | (a, b) => ea a ++ eb b

theorem prefixInj_encodePairPF {α β : Type} {ea : α → List Bool} {eb : β → List Bool}
    (ha : PrefixInj ea) (hb : PrefixInj eb) : PrefixInj (encodePairPF ea eb) := by
  intro p1 p2 r1 r2 h
  cases p1 with | mk a1 b1 =>
  cases p2 with | mk a2 b2 =>
  dsimp [encodePairPF] at h
  rw [append_assoc_local, append_assoc_local] at h
  have ra := ha a1 a2 (eb b1 ++ r1) (eb b2 ++ r2) h
  have rb := hb b1 b2 r1 r2 ra.2
  cases ra.1; cases rb.1
  exact ⟨rfl, rb.2⟩

/-- Deterministic single-tape Turing transducer (`SE1055`-style). -/
inductive Move : Type
  | left | stay | right
  deriving DecidableEq

def moveHead (h : Nat) : Move → Nat
  | .left => h - 1
  | .stay => h
  | .right => h + 1

def readTape : List (Option Bool) → Nat → Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: xs, k + 1 => readTape xs k

def writeTape : List (Option Bool) → Nat → Option Bool → List (Option Bool)
  | [], 0, v => [v]
  | [], k + 1, v => none :: writeTape [] k v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: writeTape xs k v

structure DetOutTM : Type where
  numStates : Nat
  start : Fin numStates
  step : Fin numStates → Option Bool → Option (Fin numStates × Option Bool × Move × Option Bool)

def runDetOutLoop (tm : DetOutTM) (q : Fin tm.numStates) (tape : List (Option Bool))
    (head : Nat) (out : List Bool) : Nat → Option (List Bool)
  | 0 => none
  | fuel + 1 =>
    match tm.step q (readTape tape head) with
    | none => some out
    | some (q', w, m, ob) =>
      let out' := match ob with | none => out | some b => out ++ [b]
      runDetOutLoop tm q' (writeTape tape head w) (moveHead head m) out' fuel

def runDetOut (tm : DetOutTM) (inp : List Bool) (fuel : Nat) : Option (List Bool) :=
  runDetOutLoop tm tm.start (inp.map some) 0 [] fuel

/-- Hybrid `μ`-calculus (`H^μ`) formulas: multi-modal hybrid logic `H` extended with `μ`. -/
inductive HMuFormula : Type
  | prop (p : Nat)
  | nom (i : Nat)
  | fvar (x : Nat)
  | neg (φ : HMuFormula)
  | and (φ ψ : HMuFormula)
  | diam (r : Nat) (φ : HMuFormula)
  | mu (x : Nat) (φ : HMuFormula)
  deriving DecidableEq

def encodeHMuPF : HMuFormula → List Bool
  | .prop p => encodeNatPF 0 ++ encodeNatPF p
  | .nom i => encodeNatPF 1 ++ encodeNatPF i
  | .fvar x => encodeNatPF 2 ++ encodeNatPF x
  | .neg φ => encodeNatPF 3 ++ encodeHMuPF φ
  | .and φ ψ => encodeNatPF 4 ++ (encodeHMuPF φ ++ encodeHMuPF ψ)
  | .diam r φ => encodeNatPF 5 ++ (encodeNatPF r ++ encodeHMuPF φ)
  | .mu x φ => encodeNatPF 6 ++ (encodeNatPF x ++ encodeHMuPF φ)

theorem prefixInj_encodeHMuPF : PrefixInj encodeHMuPF := by
  intro a
  induction a with
  | prop p =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeHMuPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case prop q =>
      have res := prefixInj_encodeNatPF p q r1 r2 ht.2
      rw [res.1]; exact ⟨rfl, res.2⟩
    all_goals cases ht.1
  | nom i =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeHMuPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case nom j =>
      have res := prefixInj_encodeNatPF i j r1 r2 ht.2
      rw [res.1]; exact ⟨rfl, res.2⟩
    all_goals cases ht.1
  | fvar x =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeHMuPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case fvar y =>
      have res := prefixInj_encodeNatPF x y r1 r2 ht.2
      rw [res.1]; exact ⟨rfl, res.2⟩
    all_goals cases ht.1
  | neg φ ih =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeHMuPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case neg ψ =>
      have res := ih ψ r1 r2 ht.2
      rw [res.1]; exact ⟨rfl, res.2⟩
    all_goals cases ht.1
  | and φ ψ ih1 ih2 =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeHMuPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case and φ' ψ' =>
      have hbody := ht.2
      (repeat rw [append_assoc_local] at hbody)
      have r1' := ih1 φ' (encodeHMuPF ψ ++ r1) (encodeHMuPF ψ' ++ r2) hbody
      have r2' := ih2 ψ' r1 r2 r1'.2
      rw [r1'.1, r2'.1]; exact ⟨rfl, r2'.2⟩
    all_goals cases ht.1
  | diam r φ ih =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeHMuPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case diam s ψ =>
      have hbody := ht.2
      (repeat rw [append_assoc_local] at hbody)
      have r1' := prefixInj_encodeNatPF r s (encodeHMuPF φ ++ r1) (encodeHMuPF ψ ++ r2) hbody
      have r2' := ih ψ r1 r2 r1'.2
      rw [r1'.1, r2'.1]; exact ⟨rfl, r2'.2⟩
    all_goals cases ht.1
  | mu x φ ih =>
    intro b r1 r2 h
    cases b <;> dsimp [encodeHMuPF] at h <;>
      (repeat rw [append_assoc_local] at h) <;>
      have ht := prefixInj_encodeNatPF _ _ _ _ h
    case mu y ψ =>
      have hbody := ht.2
      (repeat rw [append_assoc_local] at hbody)
      have r1' := prefixInj_encodeNatPF x y (encodeHMuPF φ ++ r1) (encodeHMuPF ψ ++ r2) hbody
      have r2' := ih ψ r1 r2 r1'.2
      rw [r1'.1, r2'.1]; exact ⟨rfl, r2'.2⟩
    all_goals cases ht.1

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => decide (y = x) || memNat x ys

def eraseNat (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y = x then eraseNat x ys else y :: eraseNat x ys

/-- Closedness and positive-occurrence syntactic check for `H^μ` formulas. -/
def wfHMu (posBound negBound : List Nat) : HMuFormula → Bool
  | .prop _ => true
  | .nom _ => true
  | .fvar x => memNat x posBound
  | .neg φ => wfHMu negBound posBound φ
  | .and φ ψ => wfHMu posBound negBound φ && wfHMu posBound negBound ψ
  | .diam _ φ => wfHMu posBound negBound φ
  | .mu x φ => wfHMu (x :: posBound) (eraseNat x negBound) φ

def WellFormedClosedHMu (φ : HMuFormula) : Bool :=
  wfHMu [] [] φ

def formulaProps : HMuFormula → List Nat
  | .prop p => [p]
  | .nom _ => []
  | .fvar _ => []
  | .neg φ => formulaProps φ
  | .and φ ψ => formulaProps φ ++ formulaProps ψ
  | .diam _ φ => formulaProps φ
  | .mu _ φ => formulaProps φ

def formulaNoms : HMuFormula → List Nat
  | .prop _ => []
  | .nom i => [i]
  | .fvar _ => []
  | .neg φ => formulaNoms φ
  | .and φ ψ => formulaNoms φ ++ formulaNoms ψ
  | .diam _ φ => formulaNoms φ
  | .mu _ φ => formulaNoms φ

def formulaRels : HMuFormula → List Nat
  | .prop _ => []
  | .nom _ => []
  | .fvar _ => []
  | .neg φ => formulaRels φ
  | .and φ ψ => formulaRels φ ++ formulaRels ψ
  | .diam r φ => r :: formulaRels φ
  | .mu _ φ => formulaRels φ

def listSubsetNat (xs ys : List Nat) : Bool :=
  xs.all (fun x => memNat x ys)

def SigInBoth (χ φ ψ : HMuFormula) : Bool :=
  listSubsetNat (formulaProps χ) (formulaProps φ) &&
  listSubsetNat (formulaProps χ) (formulaProps ψ) &&
  listSubsetNat (formulaNoms χ) (formulaNoms φ) &&
  listSubsetNat (formulaNoms χ) (formulaNoms ψ) &&
  listSubsetNat (formulaRels χ) (formulaRels φ) &&
  listSubsetNat (formulaRels χ) (formulaRels ψ)

/-- Hybrid Kripke model semantics with Knaster–Tarski least fixed points. -/
def evalHMu {W : Type} (rel : Nat → W → W → Prop) (pval : Nat → W → Prop)
    (nval : Nat → W) : HMuFormula → (Nat → W → Prop) → W → Prop
  | .prop p, _, w => pval p w
  | .nom i, _, w => nval i = w
  | .fvar x, env, w => env x w
  | .neg φ, env, w => ¬ evalHMu rel pval nval φ env w
  | .and φ ψ, env, w => evalHMu rel pval nval φ env w ∧ evalHMu rel pval nval ψ env w
  | .diam r φ, env, w => ∃ w', rel r w w' ∧ evalHMu rel pval nval φ env w'
  | .mu x φ, env, w =>
    ∀ S : W → Prop,
      (∀ u, evalHMu rel pval nval φ (fun y z => if y = x then S z else env y z) u → S u) → S w

def ValidHMuImplies (φ ψ : HMuFormula) : Prop :=
  ∀ (W : Type) (rel : Nat → W → W → Prop) (pval : Nat → W → Prop)
    (nval : Nat → W) (w : W),
    evalHMu rel pval nval φ (fun _ _ => False) w →
    evalHMu rel pval nval ψ (fun _ _ => False) w

def IsHMuInterpolant (φ ψ χ : HMuFormula) : Prop :=
  WellFormedClosedHMu χ = true ∧
  SigInBoth χ φ ψ = true ∧
  ValidHMuImplies φ χ ∧
  ValidHMuImplies χ ψ

/--
Open Problem SE1057 (`arXiv:2602.15821v3`, Section 7):
Does there exist a Turing decider `tm` that, given any pair `(φ, ψ)` of closed
well-formed hybrid `μ`-calculus (`H^μ`) formulas, halts and decides whether a
Craig interpolant `χ ∈ H^μ` exists for `φ → ψ`?
-/
def SE1057_HMuInterpolantExistenceDecidable : Prop :=
  ∃ tm : DetOutTM, ∀ φ ψ : HMuFormula,
    WellFormedClosedHMu φ = true → WellFormedClosedHMu ψ = true →
    ∃ (fuel : Nat) (b : Bool),
      runDetOut tm (encodePairPF encodeHMuPF encodeHMuPF (φ, ψ)) fuel = some [b] ∧
      (b = true ↔ ∃ χ : HMuFormula, IsHMuInterpolant φ ψ χ)

-- =========================================================================
-- Non-Vacuity & Exactness Sanity Checks
-- =========================================================================

theorem se1057_sanity_interpolant_witness :
    IsHMuInterpolant (.and (.prop 0) (.prop 1)) (.prop 0) (.prop 0) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro _ _ _ _ _ h
    exact h.1
  · intro _ _ _ _ _ h
    exact h

theorem se1057_sanity_reject_neg_mu :
    WellFormedClosedHMu (.mu 0 (.neg (.fvar 0))) = false := by
  rfl

theorem se1057_sanity_reject_open_fvar :
    WellFormedClosedHMu (.fvar 0) = false := by
  rfl

theorem se1057_sanity_accept_pos_mu :
    WellFormedClosedHMu (.mu 0 (.neg (.and (.neg (.prop 0)) (.neg (.diam 0 (.fvar 0)))))) = true := by
  rfl

end DriveCurated.Batch255.SE1057
