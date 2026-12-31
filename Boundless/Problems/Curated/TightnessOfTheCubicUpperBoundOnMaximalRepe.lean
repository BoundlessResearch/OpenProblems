/-!
# DB1105 — Tightness of the Cubic Upper Bound on Maximal Repeats in LZ77-Compressed Strings Without High Powers

Primary source:
  Julian Pape-Lange, "On Maximal Repeats in Compressed Strings",
  30th Annual Symposium on Combinatorial Pattern Matching (CPM 2019),
  LIPIcs Vol. 128, Article 18, pp. 18:1-18:13 (`10.4230/LIPIcs.CPM.2019.18`),
  Section 1 (Theorems 1 and 2), Section 2, and Section 5 (Conclusion, p. 18:12).

Verbatim open quote (Section 5, p. 18:12):
  "It is an open question, whether the upper bound given by Theorem 1 is still tight up to
   constant for strings without high powers."

Immediately following sentence (Section 5, p. 18:12):
  "While the upper bound for the number of maximal repeats 3q(z + 1)^3 presented in this
   paper is tight up to a constant factor, the string \sigma_1 \sigma_2 \dots \sigma_{z-2}(\sigma_{z-1})^{q-1}
   has z LZ77-factors, no q-th power but a (q - 1)-power and has only the q - 2 maximal
   repeats (\sigma_{z-1})^i with 1 \le i \le q - 2."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization of Pape-Lange's open question on
    whether the `O(q z^3)` bound (`3q(z+1)^3 - 2` of Theorem 1) for the number of maximal
    repeats in a string with `z` self-referential LZ77-factors and no `q`-th powers remains
    tight up to an absolute constant factor when strings have no high powers (`3 ≤ q < z`,
    contrasting with Theorem 2 which requires `2000 ≤ z ≤ q` and Section 4's low-power
    construction yielding only `c p^3 z` maximal repeats).
  - Implements exact definitions from Section 2: sentinel-bounded maximal pairs `(n, m, l)`,
    maximal repeats, self-referential LZ77 factorizations `S = F_1 ... F_z`, and absence of
    `q`-th powers `W^q` (`W ≠ []`).
  - Sanity proofs verify the self-referential LZ77 factorization of `banana`, the maximal
    repeat `ana` of `banana`, and `3`-power-freeness of `[0, 1, 0, 2, 0]`.
-/

namespace DriveCurated.Batch271.DB1105

/-! ## Strings, Substrings, Maximal Pairs, and Maximal Repeats -/

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGetOpt xs n

def extractSub (S : List Nat) (start len : Nat) : List Nat :=
  (S.drop start).take len

/-- `(n, m, l)` with `n < m` and `1 ≤ l` is a maximal pair of `S` (with boundary sentinels
    `S[-1] = $` and `S[|S|] = $` distinct from alphabet symbols) iff `S[n..n+l-1] = S[m..m+l-1]`,
    `S[n-1] ≠ S[m-1]`, and `S[n+l] ≠ S[m+l]`. -/
def IsMaximalPair (S : List Nat) (n m l : Nat) : Prop :=
  1 ≤ l ∧ n < m ∧ m + l ≤ S.length ∧
  (∀ i, i < l → listGetOpt S (n + i) = listGetOpt S (m + i)) ∧
  (n = 0 ∨ listGetOpt S (n - 1) ≠ listGetOpt S (m - 1)) ∧
  (listGetOpt S (n + l) ≠ listGetOpt S (m + l))

/-- A string `P` is a maximal repeat of `S` iff `P = S[n..n+l-1]` for some maximal pair `(n, m, l)`. -/
def IsMaximalRepeat (S : List Nat) (P : List Nat) : Prop :=
  ∃ n m, IsMaximalPair S n m P.length ∧ extractSub S n P.length = P

/-! ## Self-Referential LZ77 Factorizations and Power-Freeness -/

def concatLists {α : Type} : List (List α) → List α
  | [] => []
  | x :: xs => x ++ concatLists xs

/-- Each factor `F` in `F_1 ... F_z` is either a single character or non-empty and occurs at an
    earlier starting index `j < |F_1 ... F_{i-1}|` inside `F_1 ... F_i` (not using the final
    character of `F_1 ... F_i`). -/
def ValidLZ77FactorsAux (pref : List Nat) : List (List Nat) → Prop
  | [] => True
  | F :: rest =>
    (F.length = 1 ∨ (1 ≤ F.length ∧ ∃ j, j < pref.length ∧ extractSub (pref ++ F) j F.length = F)) ∧
    ValidLZ77FactorsAux (pref ++ F) rest

def ValidLZ77 (S : List Nat) (factors : List (List Nat)) : Prop :=
  concatLists factors = S ∧ ValidLZ77FactorsAux [] factors

def repeatList : Nat → List Nat → List Nat
  | 0, _ => []
  | k + 1, w => w ++ repeatList k w

def HasPower (q : Nat) (S : List Nat) : Prop :=
  ∃ pre w suf, w ≠ [] ∧ S = pre ++ repeatList q w ++ suf

/-- `S` is `q`-power-free iff it contains no contiguous `q`-th power `w^q` (`w ≠ []`). -/
def IsPowerFree (q : Nat) (S : List Nat) : Prop :=
  ¬ HasPower q S

inductive AllDistinct {α : Type} : List α → Prop
  | nil : AllDistinct []
  | cons {x : α} {xs : List α} : x ∉ xs → AllDistinct xs → AllDistinct (x :: xs)

/--
**Open Problem DB1105 (Pape-Lange, CPM 2019, Section 5 Conclusion):**
Does the cubic-in-`z` upper bound `3q(z + 1)^3 - 2` of Theorem 1 remain tight up to an
absolute constant factor for strings without high powers (`3 ≤ q < z`)?
-/
def DB1105_TightMaxRepeatsLowPowers : Prop :=
  ∃ cNum cDen : Nat, 0 < cNum ∧ 0 < cDen ∧
    ∀ q z0 : Nat, 3 ≤ q →
      ∃ z : Nat, q < z ∧ z0 ≤ z ∧
        ∃ (S : List Nat) (factors : List (List Nat)) (repeats : List (List Nat)),
          IsPowerFree q S ∧
          ValidLZ77 S factors ∧ factors.length = z ∧
          AllDistinct repeats ∧ (∀ P ∈ repeats, IsMaximalRepeat S P) ∧
          cDen * repeats.length ≥ cNum * q * z ^ 3

/-! ## Sanity Theorems -/

theorem sanity_banana_lz77 :
    ValidLZ77 [1, 0, 2, 0, 2, 0] [[1], [0], [2], [0, 2, 0]] := by
  refine ⟨rfl, ?_⟩
  refine ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_, trivial⟩
  exact Or.inr ⟨by decide, 1, by decide, rfl⟩

theorem sanity_banana_max_repeat :
    IsMaximalRepeat [1, 0, 2, 0, 2, 0] [0, 2, 0] := by
  refine ⟨1, 3, ?_, rfl⟩
  refine ⟨by decide, by decide, by decide, ?_, Or.inr (by decide), by decide⟩
  intro i hi
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 =>
    change _ + 3 < 3 at hi
    omega

theorem sanity_abaca_cube_free :
    IsPowerFree 3 [0, 1, 0, 2, 0] := by
  rintro ⟨pre, w, suf, hw, heq⟩
  cases w with
  | nil => exact hw rfl
  | cons a w' =>
    cases w' with
    | cons b w'' =>
      have hlen := congrArg List.length heq
      simp [repeatList] at hlen
      omega
    | nil =>
      cases pre with
      | nil =>
        dsimp [repeatList] at heq
        injection heq with h0 t1
        injection t1 with h1 _
        omega
      | cons p0 pre1 =>
        cases pre1 with
        | nil =>
          dsimp [repeatList] at heq
          injection heq with _ t1
          injection t1 with h1 t2
          injection t2 with h2 _
          omega
        | cons p1 pre2 =>
          cases pre2 with
          | nil =>
            dsimp [repeatList] at heq
            injection heq with _ t1
            injection t1 with _ t2
            injection t2 with h2 t3
            injection t3 with h3 _
            omega
          | cons p2 pre3 =>
            have hlen := congrArg List.length heq
            simp [repeatList] at hlen
            omega

end DriveCurated.Batch271.DB1105
