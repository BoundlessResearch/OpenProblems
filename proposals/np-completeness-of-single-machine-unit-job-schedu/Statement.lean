/-!
# TC1249 — NP-Completeness of Single-Machine Unit-Job Scheduling with Constant Minimum Precedence Delays

Primary source:
  Hans L. Bodlaender and Maher Mallem (2026),
  "The Parameterized Complexity of Scheduling with Precedence Delays:
   Shuffle Product and Directed Bandwidth",
  arXiv:2605.03727v1 [cs.DS] (May 2026), Section 2 & Section 5 ("Discussion").
  URL: https://arxiv.org/abs/2605.03727

Follow-up check:
  Claire Hanen, Alix Munier-Kordon, and Maher Mallem (2026),
  "Single Machine Scheduling with Precedence Constraints and Bounded Maximum Delay Value",
  Journal of Combinatorial Optimization 51(3) (2026), explicitly restates the unit-job case
  for constant `ℓ ≥ 3` as open while establishing XNLP-completeness for `p_j ∈ {1, 2}`.

Verbatim open quote (`arxiv-version.tex` Section 5 L968):
  "As such, it is still open whether $1|prec(\ell^{min}), \ell_{i,j} = \ell, p_j=1|C_{max} \le D$
   is NP-complete for constant $\ell \ge 3$."

Immediately following sentence (`arxiv-version.tex` L968):
  "In fact, following the relation with the parallel identical machine setting discussed in
   Section~\ref{subsection:sp_consequences}, this mirrors the longstanding open question about
   whether \SchedulingBaseProblem{} is NP-complete for a constant number of machines~$m \ge 3$~\cite{Ullman:75:NP-complete}."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 248 `Domain6_TheoryCS.lean`'s unary encoding of `D` (`MachineModel.encodeNat` was
    unary) and drops the batch `MachineModel` dependency.
  - Uses concrete prefix-free binary encodings (`encodeNatPF`, proved prefix-injective, and
    `encodeMinDelaySchedInst`, proved injective in `encodeMinDelaySchedInst_injective`),
    exact DAG precedence matrices `prec`, unit-job single-machine non-overlap schedules with
    minimum precedence delay `f i + 1 + l ≤ f j` (`arxiv-version.tex` L163), and standalone
    deterministic Turing machine `NP` and polynomial-time many-one `KarpReduces`.
  - Sanity proofs verify `encodeMinDelaySchedInst_injective`, a YES witness for `l = 3, D = 5`
    (`tc1249_sanity_yes`), and a NO witness for `l = 3, D = 4` (`tc1249_sanity_no`).
-/

namespace DriveCurated.Batch248.TC1249

/-! ### Standalone Deterministic Turing Machine Model, `NP`, and `KarpReduces` -/

abbrev Language := List Bool → Prop

abbrev Cell := Option Bool

inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

structure Tape where
  left : List Cell
  head : Cell
  right : List Cell
  deriving DecidableEq, Repr

def Tape.init : List Bool → Tape
  | [] => { left := [], head := none, right := [] }
  | b :: bs => { left := [], head := some b, right := bs.map some }

def Tape.move (t : Tape) (wr : Cell) : Dir → Tape
  | .stay => { t with head := wr }
  | .left =>
      match t.left with
      | [] => { left := [], head := none, right := wr :: t.right }
      | c :: cs => { left := cs, head := c, right := wr :: t.right }
  | .right =>
      match t.right with
      | [] => { left := wr :: t.left, head := none, right := [] }
      | c :: cs => { left := wr :: t.left, head := c, right := cs }

inductive DetAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir)
  | halt (acc : Bool)
  deriving DecidableEq, Repr

structure DetTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetAction q

def runDetSteps {q : Nat} (M : DetTM q) (x : List Bool) (steps : Nat) : Option Bool :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) : Option Bool :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt acc => some acc
        | .step next wr d => loop k' next (t.move wr d)
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x)

inductive DetOutAction (q : Nat) where
  | step (next : Fin (q + 1)) (wr : Cell) (d : Dir) (emit : Option Bool)
  | halt
  deriving DecidableEq, Repr

structure DetOutTM (q : Nat) where
  step : Fin (q + 1) → Cell → DetOutAction q

def runDetOutSteps {q : Nat} (M : DetOutTM q) (x : List Bool) (steps : Nat) : Option (List Bool) :=
  let rec loop (k : Nat) (st : Fin (q + 1)) (t : Tape) (revOut : List Bool) : Option (List Bool) :=
    match k with
    | 0 => none
    | k' + 1 =>
        match M.step st t.head with
        | .halt => some revOut.reverse
        | .step next wr d emit =>
            let revOut' := match emit with | some b => b :: revOut | none => revOut
            loop k' next (t.move wr d) revOut'
  loop steps ⟨0, Nat.zero_lt_succ q⟩ (Tape.init x) []

/-! ### Prefix-Free Injective Binary Encodings -/

def PrefixInj {α : Type} (enc : α → List Bool) : Prop :=
  ∀ a b : α, ∀ r₁ r₂ : List Bool, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂

def encodeNatPF : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: ((n + 1) % 2 == 1) :: encodeNatPF ((n + 1) / 2)
decreasing_by omega

def decodeNatPF : List Bool → Option (Nat × List Bool)
  | true :: rest => some (0, rest)
  | false :: b :: rest =>
      match decodeNatPF rest with
      | some (q, tail) => some (2 * q + (if b then 1 else 0), tail)
      | none => none
  | _ => none

theorem decodeNatPF_encodeNatPF (k : Nat) (rest : List Bool) :
    decodeNatPF (encodeNatPF k ++ rest) = some (k, rest) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [encodeNatPF, decodeNatPF]
    | succ n =>
        have ihm := ih ((n + 1) / 2) (by omega)
        have heq : encodeNatPF (n + 1) ++ rest =
            false :: ((n + 1) % 2 == 1) :: (encodeNatPF ((n + 1) / 2) ++ rest) := by
          rw [encodeNatPF]
          rfl
        rw [heq, decodeNatPF, ihm]
        dsimp only
        by_cases hmod : (n + 1) % 2 = 1
        · rw [hmod]
          have hb : (if (1 == 1 : Bool) then (1 : Nat) else 0) = 1 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)
        · have hmod0 : (n + 1) % 2 = 0 := by omega
          rw [hmod0]
          have hb : (if (0 == 1 : Bool) then (1 : Nat) else 0) = 0 := by decide
          rw [hb]
          exact congrArg (fun x => some (x, rest)) (by omega)

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro a b r₁ r₂ h
  have ha := congrArg decodeNatPF h
  rw [decodeNatPF_encodeNatPF a r₁, decodeNatPF_encodeNatPF b r₂] at ha
  injection ha with hpair
  injection hpair with hnum htail
  exact ⟨hnum, htail⟩

def encodeBoolPF (b : Bool) : List Bool := [b]

theorem prefixInj_encodeBoolPF : PrefixInj encodeBoolPF := by
  intro a b r₁ r₂ h
  dsimp only [encodeBoolPF] at h
  injection h with hab hr
  exact ⟨hab, hr⟩

def encodeListPF {α : Type} (enc : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (enc x ++ encodeListPF enc xs)

theorem prefixInj_encodeListPF {α : Type} {enc : α → List Bool} (h : PrefixInj enc) :
    PrefixInj (encodeListPF enc) := by
  intro xs ys r₁ r₂ heq
  induction xs generalizing ys r₁ r₂ with
  | nil =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | cons _ _ =>
          dsimp only [encodeListPF] at heq
          cases heq
  | cons x xs ih =>
      cases ys with
      | nil =>
          dsimp only [encodeListPF] at heq
          cases heq
      | cons y ys =>
          dsimp only [encodeListPF] at heq
          injection heq with _ htail
          change enc x ++ encodeListPF enc xs ++ r₁ = enc y ++ encodeListPF enc ys ++ r₂ at htail
          rw [List.append_assoc, List.append_assoc] at htail
          obtain ⟨rfl, hrest⟩ := h x y _ _ htail
          obtain ⟨rfl, hr⟩ := ih ys r₁ r₂ hrest
          exact ⟨rfl, hr⟩

def NP (L : Language) : Prop :=
  ∃ (q c d : Nat) (V : DetTM q), 1 ≤ c ∧ 1 ≤ d ∧
    ∀ x : List Bool, L x ↔
      ∃ cert : List Bool,
        cert.length ≤ c * (x.length + 1) ^ d ∧
        runDetSteps V (encodeListPF encodeBoolPF x ++ encodeListPF encodeBoolPF cert)
          (c * (x.length + 1) ^ d) = some true

def KarpReduces (A B : Language) : Prop :=
  ∃ (q c d : Nat) (M : DetOutTM q), 1 ≤ c ∧ 1 ≤ d ∧
    ∀ x : List Bool, ∃ y : List Bool,
      runDetOutSteps M x (c * (x.length + 1) ^ d) = some y ∧ (A x ↔ B y)

/-! ### `1 | prec(l_min), l_{i,j} = l, p_j = 1 | C_max <= D` -/

def allBool : List Bool → Bool
  | [] => true
  | b :: bs => b && allBool bs

def nthBool : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, k + 1 => nthBool xs k

def nthRowBool : List (List Bool) → Nat → List Bool
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => nthRowBool rs k

structure MinDelaySchedInst where
  n : Nat
  D : Nat
  prec : List (List Bool)
  deriving DecidableEq, Repr

def validSchedMatrix (inst : MinDelaySchedInst) : Bool :=
  decide (1 ≤ inst.n) &&
  decide (inst.prec.length = inst.n) &&
  allBool (inst.prec.map (fun row => decide (row.length = inst.n)))

def IsDAG (n : Nat) (prec : List (List Bool)) : Prop :=
  ∃ topo : Nat → Nat,
    ∀ i j : Nat, i < n → j < n → nthBool (nthRowBool prec i) j = true → topo i < topo j

def ValidMinDelaySchedule (l : Nat) (inst : MinDelaySchedInst) (f : Nat → Nat) : Prop :=
  (∀ j : Nat, j < inst.n → f j + 1 ≤ inst.D) ∧
  (∀ i j : Nat, i < inst.n → j < inst.n → f i = f j → i = j) ∧
  (∀ i j : Nat, i < inst.n → j < inst.n →
    nthBool (nthRowBool inst.prec i) j = true → f i + 1 + l ≤ f j)

def encodeMinDelaySchedInst (inst : MinDelaySchedInst) : List Bool :=
  encodeNatPF inst.n ++
  encodeNatPF inst.D ++
  encodeListPF (encodeListPF encodeBoolPF) inst.prec

theorem prefixInj_encodeMinDelaySchedInst : PrefixInj encodeMinDelaySchedInst := by
  intro a b r₁ r₂ heq
  rcases a with ⟨na, da, pa⟩
  rcases b with ⟨nb, db, pb⟩
  dsimp only [encodeMinDelaySchedInst] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  rw [List.append_assoc, List.append_assoc] at heq
  obtain ⟨rfl, h1⟩ := prefixInj_encodeNatPF na nb _ _ heq
  obtain ⟨rfl, h2⟩ := prefixInj_encodeNatPF da db _ _ h1
  obtain ⟨rfl, h3⟩ := prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeBoolPF) pa pb r₁ r₂ h2
  exact ⟨rfl, h3⟩

theorem encodeMinDelaySchedInst_injective : Function.Injective encodeMinDelaySchedInst := by
  intro a b heq
  have ha : encodeMinDelaySchedInst a ++ [] = encodeMinDelaySchedInst b ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact heq
  exact (prefixInj_encodeMinDelaySchedInst a b [] [] ha).1

def MinDelaySchedLang (l : Nat) : Language :=
  fun x =>
    ∃ inst : MinDelaySchedInst,
      validSchedMatrix inst = true ∧
      IsDAG inst.n inst.prec ∧
      encodeMinDelaySchedInst inst = x ∧
      ∃ f : Nat → Nat, ValidMinDelaySchedule l inst f

/--
**TC1249 (`arXiv:2605.03727v1`, Section 5):**
For every constant `l ≥ 3`, is `1 | prec(l_min), l_{i,j} = l, p_j = 1 | C_max ≤ D` NP-complete?
-/
def MinDelaySchedNPComplete : Prop :=
  ∀ l : Nat, 3 ≤ l →
    NP (MinDelaySchedLang l) ∧ ∀ B : Language, NP B → KarpReduces B (MinDelaySchedLang l)

/-! ### Non-Vacuity Sanity Witnesses -/

private def chain2Prec : List (List Bool) :=
  [[false, true], [false, false]]

private def schedYesInst : MinDelaySchedInst :=
  { n := 2, D := 5, prec := chain2Prec }

private def schedNoInst : MinDelaySchedInst :=
  { n := 2, D := 4, prec := chain2Prec }

private theorem chain2_isDAG : IsDAG 2 chain2Prec := by
  refine ⟨fun i => i, ?_⟩
  intro i j hi hj harc
  have hi_cases : i = 0 ∨ i = 1 := by omega
  have hj_cases : j = 0 ∨ j = 1 := by omega
  rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
  · cases harc
  · decide
  · cases harc
  · cases harc

/-- Sanity witness 1 (YES): `0 -> 1` with `l = 3` and `D = 5` is scheduled by `f(0) = 0, f(1) = 4`. -/
theorem tc1249_sanity_yes :
    validSchedMatrix schedYesInst = true ∧
    IsDAG schedYesInst.n schedYesInst.prec ∧
    ∃ f : Nat → Nat, ValidMinDelaySchedule 3 schedYesInst f := by
  refine ⟨rfl, chain2_isDAG, (fun i => if i = 0 then 0 else 4), ?_, ?_, ?_⟩
  · intro j hj
    have hjc : j = 0 ∨ j = 1 := by dsimp only [schedYesInst] at hj; omega
    rcases hjc with rfl | rfl <;> decide
  · intro i j hi hj heq
    have hic : i = 0 ∨ i = 1 := by dsimp only [schedYesInst] at hi; omega
    have hjc : j = 0 ∨ j = 1 := by dsimp only [schedYesInst] at hj; omega
    rcases hic with rfl | rfl <;> rcases hjc with rfl | rfl <;> simp at heq ⊢
  · intro i j hi hj harc
    have hic : i = 0 ∨ i = 1 := by dsimp only [schedYesInst] at hi; omega
    have hjc : j = 0 ∨ j = 1 := by dsimp only [schedYesInst] at hj; omega
    rcases hic with rfl | rfl <;> rcases hjc with rfl | rfl
    · cases harc
    · decide
    · cases harc
    · cases harc

/-- Sanity witness 2 (NO): `0 -> 1` with `l = 3` has no valid schedule with deadline `D = 4`. -/
theorem tc1249_sanity_no :
    validSchedMatrix schedNoInst = true ∧
    IsDAG schedNoInst.n schedNoInst.prec ∧
    ¬ ∃ f : Nat → Nat, ValidMinDelaySchedule 3 schedNoInst f := by
  refine ⟨rfl, chain2_isDAG, ?_⟩
  rintro ⟨f, hbound, _, hprec⟩
  have h01 : f 0 + 1 + 3 ≤ f 1 := hprec 0 1 (by decide) (by decide) rfl
  have hd1 : f 1 + 1 ≤ 4 := hbound 1 (by decide)
  omega

end DriveCurated.Batch248.TC1249
