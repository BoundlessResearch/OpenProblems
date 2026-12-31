import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TC1343 — Tight NP-Hardness of Concave Maximum Coverage ($\varphi$-MaxCoverage) when $\varphi(n) \neq o(n)$

Primary source:
  Siddharth Barman, Omar Fawzi, and Paul Fermé,
  "Tight Approximation Guarantees for Concave Coverage Problems",
  38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021),
  LIPIcs Vol. 187, Article 9, pp. 9:1-9:17 (`10.4230/LIPIcs.STACS.2021.9` /
  `arXiv:2010.00970v3`), Section 3 (Theorem 4) and Conclusion (p. 9:15).

Verbatim open quote (Conclusion, p. 9:15):
  "Another open question is whether the hardness result remains true even when φ(n) ̸= o(n)."

Immediately following sentence (Conclusion, p. 9:15):
  "A good example is given by φ(0) = 0 and φ(1 + t) = 1 + (1 − c)t with c ∈ (0, 1)."

Formalization notes:
  - Lean 4 `v4.36.0` + Mathlib formalization of the benchmark concave coverage hardness
    question for the canonical linearly-growing family `φ_c(0) = 0`, `φ_c(1 + t) = 1 + (1 - c)t`
    with rational parameter `c = p / q ∈ (0, 1)` (`0 < p < q`), where Barman, Fawzi, and
    Fermé achieve the approximation ratio `α_{φ_c} = 1 - c / e = 1 - c * exp(-1)` (matching
    curvature-based bounds, while tightness remains open).
  - Fixes the batch formalization's `(1 - c)` gap bug (which was provably false under `P ≠ NP`
    because `1 - c < 1 - c/e`) by using the exact threshold `1 - (p/q) * Real.exp (-1) + 1/r`
    and uses exact unit-weight instances matching Theorem 4.
  - Sanity proofs verify prefix-free injectivity `encodeCovInst_injective`, monotonicity and
    concavity of `scaledPhi`, exact evaluations on a 2-element witness, and positivity of
    `1 - (1/2) * Real.exp (-1)`.
-/

namespace DriveCurated.Batch271.TC1343

/-! ## Turing Machine Model (`NP`, `FP`, and Prefix-Free Instance Encoding) -/

abbrev Language := List Bool → Prop
abbrev Cell := Option Bool

structure Tape where
  left  : List Cell
  right : List Cell

def move (t : Tape) (write : Cell) (goRight : Bool) : Tape :=
  if goRight then ⟨write :: t.left, t.right.tail⟩
  else ⟨t.left.tail, t.left.head?.join :: write :: t.right.tail⟩

inductive Instruction (q : Nat) where
  | accept
  | reject
  | step (next : Fin (q + 1)) (write : Cell) (goRight : Bool)

abbrev Table (q : Nat) := Fin (q + 1) → Cell → Bool → Instruction q

def run {q : Nat} (m : Table q) (choose : Nat → Bool) :
    Nat → Fin (q + 1) → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match m state tape.right.head?.join (choose fuel) with
    | .accept => true
    | .reject => false
    | .step next write dir => run m choose fuel next (move tape write dir)

def initTape (x : List Bool) : Tape := ⟨[], x.map some⟩

def TimeRecognized (branching : Bool) (T : Nat → Nat) (L : Language) : Prop :=
  ∃ (q : Nat) (m : Table q), ∀ x,
    L x ↔ ∃ choices : Nat → Bool,
      run m (fun i => branching && choices i) (T x.length) ⟨0, Nat.zero_lt_succ q⟩ (initTape x) = true

def polyBound (c k n : Nat) : Nat := c * (n + 1) ^ k
def P (L : Language) : Prop := ∃ c k, TimeRecognized false (polyBound c k) L
def NP (L : Language) : Prop := ∃ c k, TimeRecognized true (polyBound c k) L

def pair (x y : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x ++ y

def binaryAux : Nat → Nat → List Bool
  | 0, _ => []
  | _, 0 => []
  | fuel + 1, n + 1 => ((n + 1) % 2 == 1) :: binaryAux fuel ((n + 1) / 2)

def binary (n : Nat) : List Bool := binaryAux (n + 1) n

def lengthLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ i < (f x).length

def bitLang (f : List Bool → List Bool) : Language :=
  fun z => ∃ x i, z = pair x (binary i) ∧ (f x).getD i false = true

def PolyLength (f : List Bool → List Bool) : Prop :=
  ∃ c k, ∀ x, (f x).length ≤ polyBound c k x.length

def FP (f : List Bool → List Bool) : Prop :=
  PolyLength f ∧ P (lengthLang f) ∧ P (bitLang f)

def PrefixInj {α : Type} (f : α → List Bool) : Prop :=
  ∀ x1 x2 s1 s2, f x1 ++ s1 = f x2 ++ s2 → x1 = x2 ∧ s1 = s2

def encodeNatAux : Nat → Nat → List Bool
  | 0, _ => [false]
  | _, 0 => [false]
  | fuel + 1, n + 1 =>
    true :: decide ((n + 1) % 2 = 1) :: encodeNatAux fuel ((n + 1) / 2)

def encodeNatPF (n : Nat) : List Bool :=
  encodeNatAux (n + 1) n

private theorem mod2_cases (k : Nat) : k % 2 = 0 ∨ k % 2 = 1 := by
  omega

private theorem prefixInj_encodeNatAux :
    ∀ f1 f2 n1 n2 s1 s2,
      n1 < f1 → n2 < f2 →
      encodeNatAux f1 n1 ++ s1 = encodeNatAux f2 n2 ++ s2 →
      n1 = n2 ∧ s1 = s2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n1 _ _ _ hn1 _ _
    omega
  | succ f1 ih =>
    intro f2 n1 n2 s1 s2 hn1 hn2 h
    cases f2 with
    | zero => omega
    | succ f2 =>
      cases n1 with
      | zero =>
        cases n2 with
        | zero =>
          simp [encodeNatAux] at h
          exact ⟨rfl, h⟩
        | succ n2 =>
          simp [encodeNatAux] at h
      | succ n1 =>
        cases n2 with
        | zero =>
          simp [encodeNatAux] at h
        | succ n2 =>
          dsimp [encodeNatAux] at h
          injection h with _ h1
          injection h1 with hb htail
          have hsub := ih f2 ((n1 + 1) / 2) ((n2 + 1) / 2) s1 s2 (by omega) (by omega) htail
          have hm1 : (n1 + 1) % 2 = 0 ∨ (n1 + 1) % 2 = 1 := mod2_cases (n1 + 1)
          have hm2 : (n2 + 1) % 2 = 0 ∨ (n2 + 1) % 2 = 1 := mod2_cases (n2 + 1)
          have hmod : (n1 + 1) % 2 = (n2 + 1) % 2 := by
            cases hm1 with
            | inl h01 =>
              cases hm2 with
              | inl h02 => omega
              | inr h12 => simp [h01, h12] at hb
            | inr h11 =>
              cases hm2 with
              | inl h02 => simp [h11, h02] at hb
              | inr h12 => omega
          exact ⟨by omega, hsub.2⟩

theorem prefixInj_encodeNatPF : PrefixInj encodeNatPF := by
  intro n1 n2 s1 s2 h
  exact prefixInj_encodeNatAux (n1 + 1) (n2 + 1) n1 n2 s1 s2
    (Nat.lt_succ_self n1) (Nat.lt_succ_self n2) h

def encodeListPF {α : Type} (f : α → List Bool) : List α → List Bool
  | [] => [false]
  | x :: xs => true :: (f x ++ encodeListPF f xs)

theorem prefixInj_encodeListPF {α : Type} {f : α → List Bool} (hf : PrefixInj f) :
    PrefixInj (encodeListPF f) := by
  intro xs1
  induction xs1 with
  | nil =>
    intro xs2 s1 s2 h
    cases xs2 with
    | nil =>
      simp [encodeListPF] at h
      exact ⟨rfl, h⟩
    | cons _ _ =>
      simp [encodeListPF] at h
  | cons x1 xs1 ih =>
    intro xs2 s1 s2 h
    cases xs2 with
    | nil =>
      simp [encodeListPF] at h
    | cons x2 xs2 =>
      dsimp [encodeListPF] at h
      injection h with _ h1
      rw [List.append_assoc, List.append_assoc] at h1
      have hfst := hf x1 x2 (encodeListPF f xs1 ++ s1) (encodeListPF f xs2 ++ s2) h1
      have hrest := ih xs2 s1 s2 hfst.2
      exact ⟨by rw [hfst.1, hrest.1], hrest.2⟩

def encodeCovInst (n k tau : Nat) (sets : List (List Nat)) : List Bool :=
  encodeNatPF n ++ encodeNatPF k ++ encodeNatPF tau ++
  encodeListPF (encodeListPF encodeNatPF) sets

theorem encodeCovInst_injective {n1 n2 k1 k2 t1 t2 : Nat} {s1 s2 : List (List Nat)}
    (h : encodeCovInst n1 k1 t1 s1 = encodeCovInst n2 k2 t2 s2) :
    n1 = n2 ∧ k1 = k2 ∧ t1 = t2 ∧ s1 = s2 := by
  dsimp [encodeCovInst] at h
  simp only [List.append_assoc] at h
  have h1 := prefixInj_encodeNatPF n1 n2 _ _ h
  have h2 := prefixInj_encodeNatPF k1 k2 _ _ h1.2
  have h3 := prefixInj_encodeNatPF t1 t2 _ _ h2.2
  have h4 := prefixInj_encodeListPF (prefixInj_encodeListPF prefixInj_encodeNatPF)
    s1 s2 [] [] (by simpa using h3.2)
  exact ⟨h1.1, h2.1, h3.1, h4.1⟩

/-! ## $\varphi_c$-MaxCoverage Problem and Gap Hardness Statement -/

/-- Exact `q`-scaled value `q * φ_c(t)` for `φ_c(0) = 0`, `φ_c(1 + t') = 1 + (1 - p/q) t'`
    (`0 < p < q`). -/
def scaledPhi (p q : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => (q - p) * (t + 1) + p

def memNatBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNatBool x ys

def selectedSets : List (List Nat) → List Bool → List (List Nat)
  | [], _ => []
  | _, [] => []
  | s :: ss, true :: bs => s :: selectedSets ss bs
  | _ :: ss, false :: bs => selectedSets ss bs

def covCount (sel : List (List Nat)) (a : Nat) : Nat :=
  sel.foldl (fun acc s => acc + if memNatBool a s then 1 else 0) 0

def sumPhiAux (p q : Nat) (sel : List (List Nat)) : Nat → Nat
  | 0 => 0
  | n + 1 => scaledPhi p q (covCount sel n) + sumPhiAux p q sel n

/-- Scaled unit-weight `φ_c`-coverage objective `q * ∑_{a < n} φ_c(|S|_a)`. -/
def scaledCovObj (p q n : Nat) (sets : List (List Nat)) (mask : List Bool) : Nat :=
  sumPhiAux p q (selectedSets sets mask) n

def countTrue : List Bool → Nat
  | [] => 0
  | true :: bs => 1 + countTrue bs
  | false :: bs => countTrue bs

def ValidCovInst (n k : Nat) (sets : List (List Nat)) : Prop :=
  0 < n ∧ k ≤ sets.length ∧ ∀ T ∈ sets, ∀ a ∈ T, a < n

def ValidSelection (sets : List (List Nat)) (k : Nat) (mask : List Bool) : Prop :=
  mask.length = sets.length ∧ countTrue mask = k

/--
**Open Problem TC1343 (Barman, Fawzi & Fermé, STACS 2021, Conclusion):**
Does the tight `(α_φ + ε)` NP-hardness of approximation from Theorem 4 hold even when
`φ(n) ≠ o(n)` — specifically for `φ_c(0) = 0`, `φ_c(1 + t) = 1 + (1 - c) t` with rational
`c = p / q ∈ (0, 1)`, where `α_{φ_c} = 1 - c / e`?
-/
def TC1343_ConcaveCovLinearHardness : Prop :=
  ∀ (p q r : Nat), 0 < p → p < q → 0 < r →
    (1 : ℝ) - ((p : ℝ) / (q : ℝ)) * Real.exp (-1) + (1 : ℝ) / (r : ℝ) < 1 →
    ∀ (L : Language), NP L →
      ∃ f : List Bool → List Bool, FP f ∧
        ∀ x : List Bool,
          ∃ (n k tau : Nat) (sets : List (List Nat)),
            ValidCovInst n k sets ∧ 0 < tau ∧
            f x = encodeCovInst n k tau sets ∧
            (L x → ∃ mask : List Bool,
              ValidSelection sets k mask ∧
              tau ≤ scaledCovObj p q n sets mask) ∧
            (¬ L x → ∀ mask : List Bool,
              ValidSelection sets k mask →
              (scaledCovObj p q n sets mask : ℝ) ≤
                ((1 : ℝ) - ((p : ℝ) / (q : ℝ)) * Real.exp (-1) + (1 : ℝ) / (r : ℝ)) * (tau : ℝ))

/-! ## Sanity Theorems -/

theorem sanity_scaledPhi_nondecreasing {p q t1 t2 : Nat} (h : t1 ≤ t2) :
    scaledPhi p q t1 ≤ scaledPhi p q t2 := by
  cases t1 with
  | zero =>
    cases t2 with
    | zero => dsimp [scaledPhi]; omega
    | succ t2' => dsimp [scaledPhi]; omega
  | succ t1' =>
    cases t2 with
    | zero => omega
    | succ t2' =>
      dsimp [scaledPhi]
      have h' : t1' + 1 ≤ t2' + 1 := h
      have hm := Nat.mul_le_mul_left (q - p) h'
      omega

theorem sanity_scaledPhi_concave (p q t : Nat) :
    scaledPhi p q t + scaledPhi p q (t + 2) ≤ 2 * scaledPhi p q (t + 1) := by
  cases t with
  | zero =>
    dsimp [scaledPhi]
    have hEq : 2 * ((q - p) * 1 + p) = ((q - p) * 2 + p) + p := by ring
    rw [hEq]
    omega
  | succ t' =>
    dsimp [scaledPhi]
    exact le_of_eq (by ring)

theorem sanity_cov_example_values :
    scaledCovObj 1 2 2 [[0, 1], [0], [1]] [true, true, false] = 5 ∧
    scaledCovObj 1 2 2 [[0, 1], [0], [1]] [false, true, true] = 4 := by
  exact ⟨rfl, rfl⟩

theorem sanity_ratio_pos :
    (0 : ℝ) < 1 - ((1 : ℝ) / 2) * Real.exp (-1) := by
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end DriveCurated.Batch271.TC1343
