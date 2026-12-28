/-!
# TC1373: Every Sparse Paving Matroid Is SIBO

Source: Daniel Garamvolgyi, Ryuhei Mizutani, Taihei Oki, Tamas Schwarcz, and Yutaro Yamaguchi,
"Towards the Proximity Conjecture on Group-Labeled Matroids",
52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025),
LIPIcs Vol. 334, Article 85, pp. 85:1-85:17.

Open Conjecture 6.1 (p. 85:14):
"Every sparse paving matroid is SIBO."

A matroid `M` of rank `r` is SIBO (subsequence-interchangeably base orderable) if
for every pair of bases `A, B` there exist orderings `a_1, ..., a_r` of `A` and
`b_1, ..., b_r` of `B` such that `(B \ {b_i, ..., b_j}) U {a_i, ..., a_j}` is a
basis for every `1 <= i <= j <= r`.
-/

namespace Boundless.Problems.Curated.TC1373

/-- Subset of `Fin n` represented as a Boolean characteristic function. -/
abbrev FinSet (n : Nat) := Fin n → Bool

/-- Cardinality of a subset of `Fin n`. -/
def finSetCard {n : Nat} (S : FinSet n) : Nat :=
  ((List.finRange n).filter (fun x => S x)).length

/-- Intersection cardinality of two subsets of `Fin n`. -/
def finSetInterCard {n : Nat} (A B : FinSet n) : Nat :=
  ((List.finRange n).filter (fun x => A x && B x)).length

/-- Swap a single element `x` out and `y` in. -/
def finSetSwap {n : Nat} (B : FinSet n) (x y : Fin n) : FinSet n :=
  fun z => if z = y then true else if z = x then false else B z

/-- A finite matroid on ground set `Fin n` of rank `r`, specified by its family of bases. -/
structure FinMatroid (n r : Nat) where
  isBasis : FinSet n → Prop
  nonempty : ∃ B, isBasis B
  rankEq : ∀ B, isBasis B → finSetCard B = r
  exchange : ∀ A B, isBasis A → isBasis B →
    ∀ x : Fin n, A x = true → B x = false →
      ∃ y : Fin n, B y = true ∧ A y = false ∧ isBasis (finSetSwap A x y)

/-- A matroid of rank `r` is sparse paving iff any two distinct non-basis `r`-element
    subsets (circuit-hyperplanes) intersect in at most `r - 2` elements. -/
def IsSparsePaving {n r : Nat} (M : FinMatroid n r) : Prop :=
  ∀ C1 C2 : FinSet n,
    finSetCard C1 = r → finSetCard C2 = r →
    ¬ M.isBasis C1 → ¬ M.isBasis C2 →
    C1 ≠ C2 →
    finSetInterCard C1 C2 + 2 ≤ r

/-- A bijection `e : Fin r -> Fin n` enumerating the elements of subset `S`. -/
def IsEnumeration {n r : Nat} (e : Fin r → Fin n) (S : FinSet n) : Prop :=
  (∀ i j, e i = e j → i = j) ∧
  (∀ x, S x = true ↔ ∃ i : Fin r, e i = x)

/-- Replace the contiguous block `{b_i, ..., b_j}` in `B` by `{a_i, ..., a_j}`. -/
def blockExchange {n r : Nat} (B : FinSet n) (a b : Fin r → Fin n) (i j : Nat) : FinSet n :=
  fun z =>
    let inA := (List.finRange r).any (fun k => decide (i ≤ k.val ∧ k.val ≤ j ∧ a k = z))
    let inB := (List.finRange r).any (fun k => decide (i ≤ k.val ∧ k.val ≤ j ∧ b k = z))
    if inA then true else if inB then false else B z

/-- A matroid is SIBO (subsequence-interchangeably base orderable) iff every pair of bases
    allows enumerations `a, b` where every contiguous interval exchange yields a basis. -/
def IsSIBO {n r : Nat} (M : FinMatroid n r) : Prop :=
  ∀ A B : FinSet n, M.isBasis A → M.isBasis B →
    ∃ (a b : Fin r → Fin n),
      IsEnumeration a A ∧ IsEnumeration b B ∧
      ∀ i j : Nat, i ≤ j → j < r → M.isBasis (blockExchange B a b i j)

/-- TC1373 Open Conjecture (Conjecture 6.1, ICALP 2025):
    Every sparse paving matroid is SIBO. -/
def tc1373_sparse_paving_is_sibo : Prop :=
  ∀ (n r : Nat) (M : FinMatroid n r), IsSparsePaving M → IsSIBO M

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  cases x with | mk v hv =>
    have : v = 0 ∨ v = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem finSetCard2_eq (S : FinSet 2) :
    finSetCard S = (if S 0 then 1 else 0) + (if S 1 then 1 else 0) := by
  unfold finSetCard
  change (List.filter (fun x => S x) [0, 1]).length = _
  cases h0 : S 0 <;> cases h1 : S 1 <;> simp [h0, h1]

/-- Non-vacuity witness: the uniform matroid `U_{1, 2}` is sparse paving and SIBO. -/
theorem tc1373_sanity_witness :
    ∃ M : FinMatroid 2 1, IsSparsePaving M ∧ IsSIBO M := by
  let M : FinMatroid 2 1 := {
    isBasis := fun S => finSetCard S = 1
    nonempty := ⟨fun i => decide (i = 0), by decide⟩
    rankEq := fun _ h => h
    exchange := by
      intro A B hA hB x hxA hxB
      rw [finSetCard2_eq] at hA hB
      rcases fin2_eq_zero_or_one x with rfl | rfl
      · refine ⟨1, ?_, ?_, ?_⟩
        · cases hB1 : B 1
          · simp [hxB, hB1] at hB
          · rfl
        · cases hA1 : A 1
          · rfl
          · simp [hxA, hA1] at hA
        · rw [finSetCard2_eq]; simp [finSetSwap]
      · refine ⟨0, ?_, ?_, ?_⟩
        · cases hB0 : B 0
          · simp [hxB, hB0] at hB
          · rfl
        · cases hA0 : A 0
          · rfl
          · simp [hxA, hA0] at hA
        · rw [finSetCard2_eq]; simp [finSetSwap]
  }
  refine ⟨M, ?_, ?_⟩
  · intro C1 _ h1 _ hn1
    exact False.elim (hn1 h1)
  · intro A B hA hB
    have hA' : (if A 0 then 1 else 0) + (if A 1 then 1 else 0) = 1 := by
      simpa [M, finSetCard2_eq] using hA
    have hB' : (if B 0 then 1 else 0) + (if B 1 then 1 else 0) = 1 := by
      simpa [M, finSetCard2_eq] using hB
    have exA : ∃ xa : Fin 2, ∀ z : Fin 2, A z = true ↔ z = xa := by
      cases h0 : A 0 <;> cases h1 : A 1
      · simp [h0, h1] at hA'
      · refine ⟨1, fun z => by rcases fin2_eq_zero_or_one z with rfl | rfl <;> simp [h0, h1]⟩
      · refine ⟨0, fun z => by rcases fin2_eq_zero_or_one z with rfl | rfl <;> simp [h0, h1]⟩
      · simp [h0, h1] at hA'
    have exB : ∃ xb : Fin 2, ∀ z : Fin 2, B z = true ↔ z = xb := by
      cases h0 : B 0 <;> cases h1 : B 1
      · simp [h0, h1] at hB'
      · refine ⟨1, fun z => by rcases fin2_eq_zero_or_one z with rfl | rfl <;> simp [h0, h1]⟩
      · refine ⟨0, fun z => by rcases fin2_eq_zero_or_one z with rfl | rfl <;> simp [h0, h1]⟩
      · simp [h0, h1] at hB'
    rcases exA with ⟨xa, hxa⟩
    rcases exB with ⟨xb, hxb⟩
    refine ⟨fun _ => xa, fun _ => xb, ?_, ?_, ?_⟩
    · refine ⟨fun i j _ => by cases i with | mk vi hvi => cases j with | mk vj hvj => congr; omega, fun z => ?_⟩
      rw [hxa]
      constructor
      · intro hz; exact ⟨0, hz.symm⟩
      · rintro ⟨_, hz⟩; exact hz.symm
    · refine ⟨fun i j _ => by cases i with | mk vi hvi => cases j with | mk vj hvj => congr; omega, fun z => ?_⟩
      rw [hxb]
      constructor
      · intro hz; exact ⟨0, hz.symm⟩
      · rintro ⟨_, hz⟩; exact hz.symm
    · intro i j hij hj
      have hi : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans hij (Nat.le_of_lt_succ hj))
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
      subst hi; subst hj0
      change finSetCard (blockExchange B (fun _ => xa) (fun _ => xb) 0 0) = 1
      rw [finSetCard2_eq]
      have hBval : ∀ z : Fin 2, B z = decide (z = xb) := by
        intro z
        cases hz : B z
        · symm; rw [decide_eq_false_iff_not]; intro heq
          have := (hxb z).mpr heq; rw [hz] at this; cases this
        · symm; rw [decide_eq_true_iff]; exact (hxb z).mp hz
      rcases fin2_eq_zero_or_one xa with rfl | rfl <;>
        rcases fin2_eq_zero_or_one xb with rfl | rfl <;>
        simp [blockExchange, hBval]

end Boundless.Problems.Curated.TC1373
