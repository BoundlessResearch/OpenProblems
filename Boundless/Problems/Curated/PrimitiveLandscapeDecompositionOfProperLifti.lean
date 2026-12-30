/-!
# SC1498 — Primitive Landscape Decomposition of Proper Liftings for Diameter k > 6

Primary source:
  Jan Kristian Haugland and Tron Omland (2026),
  "New classes of reversible cellular automata",
  Designs, Codes and Cryptography 94:131 (DOI: 10.1007/s10623-026-01869-z) /
  arXiv:2411.00721v2 [math.CO, cs.CR] (Nov 1, 2026 revision, manuscript dated Jan 30, 2026),
  Section 4 ("Discussion and further work", Problem (i)).
  URL: https://arxiv.org/abs/2411.00721

Verbatim open quote (`haugland-omland-reversible-v2.tex` L449-451, Section 4):
  "Some open problems:
   (i) For $k=6$ all proper liftings arise as compositions of primitive landscapes;
   does the same hold for larger diameters, and if not, what is the counterexample
   with smallest diameter?"

Next item (`haugland-omland-reversible-v2.tex` L453):
  "(ii) Prove structural bounds on classical cryptographic indicators for proper liftings
   of fixed diameter, e.g., upper bounds on $\operatorname{NL}(F)$ and lower bounds on
   $\Delta(f)$ or $\operatorname{DU}(F)$, and compare them with the best examples found
   computationally."

Formalization notes:
  - Zero-import standalone Lean 4 `v4.36.0` formalization.
  - Fixes Batch 184 `Module03_SecurityCryptoDP.lean` defects:
    1. Removes the free-field `ReversibleCALifting` structure and tautological `Or.inr`
       branch (`k = 7, nonPrimitiveDefect = 1`) that made `SC1498_OpenProblem` trivially
       true.
    2. Defines Boolean local rules `f : (Fin k → Bool) → Bool`, exact diameter `k`
       (`DependsOn` on both endpoints `0` and `k - 1`), shift-invariant cyclic induced maps
       `inducedMap` on `Fin n → Bool`, and proper liftings (`§1`).
    3. Formalizes primitive landscapes via Corollary 1.7 (`IsPrimitiveLandscape`: every
       fixed coordinate offset `d₁` admits `d₂` such that `d₂` and `d₁ + d₂` carry `{0, 1}`
       in some order) and finite compositions of primitive landscapes on `ℤ → Bool` up to
       shift and constant-bit complement (`ArisesFromPrimitiveLandscapes`, matching
       Definition 1.9, Remark 1.10, and Section 2 closure under elementary equivalence,
       since primitive landscapes are closed under coordinate reflection and complement).
    4. States the open conjecture (`§0`, `§3`, Problem (i)) that every proper lifting of
       diameter `k > 6` arises as a composition of primitive landscapes.
  - Non-vacuity sanity theorems:
    1. `sc1498_sanity_patt_proper` proves that Patt's diameter-4 rule `(0 * 10)` is
       genuinely a proper lifting for ALL `n ≥ 4`.
    2. `sc1498_sanity_patt_arises_from_primitive` proves `(0 * 10)` arises from the
       singleton primitive landscape list `[pattLandscape]`.
    3. `sc1498_sanity_xorTwo_not_proper` proves a concrete diameter-2 rule (`x₀ ⊕ x₁`)
       has diameter 2 yet fails to be a proper lifting (ruling out vacuous bijectivity).
-/

namespace DriveCurated.Batch184.SC1498

/-! ### Boolean Local Rules, Diameter, and Proper Liftings (§1) -/

/-- Flip coordinate `j` of a finite bit vector `x : Fin k → Bool`. -/
def flipCoord {k : Nat} (x : Fin k → Bool) (j : Fin k) : Fin k → Bool :=
  fun i => if i.val == j.val then !(x i) else x i

/-- `f : (Fin k → Bool) → Bool` genuinely depends on coordinate `j`. -/
def DependsOn {k : Nat} (f : (Fin k → Bool) → Bool) (j : Fin k) : Prop :=
  ∃ x : Fin k → Bool, f (flipCoord x j) ≠ f x

/-- Exact diameter `k` (`1 ≤ k`): `f` depends on both boundary coordinates `0` and `k - 1`. -/
def HasDiameter (k : Nat) (f : (Fin k → Bool) → Bool) : Prop :=
  ∃ hk : 1 ≤ k,
    DependsOn f ⟨0, hk⟩ ∧
    DependsOn f ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩

/-- Shift-invariant transformation `F : (Fin n → Bool) → (Fin n → Bool)` induced by
    `f : (Fin k → Bool) → Bool`: `F(x)_i = f(x_i, x_{i+1 mod n}, ..., x_{i+k-1 mod n})`. -/
def inducedMap (k n : Nat) (hn : 0 < n) (f : (Fin k → Bool) → Bool)
    (x : Fin n → Bool) : Fin n → Bool :=
  fun i => f (fun j => x ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩)

/-- Bijectivity of a self-map `F : α → α`. -/
def MapBijective {α : Type} (F : α → α) : Prop :=
  (∀ x y : α, F x = F y → x = y) ∧ (∀ y : α, ∃ x : α, F x = y)

/-- Proper lifting (`§1`): `f` has diameter `k ≥ 1` and induces a bijection on
    `Fin n → Bool` for every `n ≥ k`. -/
def IsProperLifting (k : Nat) (f : (Fin k → Bool) → Bool) : Prop :=
  ∃ hk : 1 ≤ k, HasDiameter k f ∧
    ∀ (n : Nat) (hkn : k ≤ n),
      MapBijective (inducedMap k n (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hk hkn)) f)

/-! ### Primitive Landscapes and Composition (§1, Corollary 1.7, Definition 1.9) -/

/-- Boolean conjunction over all `Fin k`. -/
def allFin : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => true
  | k + 1, p =>
      p ⟨k, Nat.lt_succ_self k⟩ &&
      allFin k (fun i => p ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

/-- A landscape string of width `k` with origin `*` at `s` (`0 < s`, `s + 1 < k`),
    wildcards `none` (`-`), fixed symbols `some false` (`0`) / `some true` (`1`),
    `sym s = none`, and fixed endpoints. -/
structure Landscape where
  k : Nat
  s : Nat
  hPosLeft : 0 < s
  hPosRight : s + 1 < k
  sym : Fin k → Option Bool
  hOriginNone : sym ⟨s, Nat.lt_trans (Nat.lt_succ_self s) hPosRight⟩ = none
  hLeftFixed :
    (sym ⟨0, Nat.lt_trans hPosLeft (Nat.lt_trans (Nat.lt_succ_self s) hPosRight)⟩).isSome = true
  hRightFixed :
    (sym ⟨k - 1, Nat.sub_lt (Nat.lt_trans (Nat.zero_lt_succ s) hPosRight) Nat.zero_lt_one⟩).isSome = true

/-- Primitive landscape condition (Corollary 1.7): for every fixed index `j₁`, there
    exist fixed indices `j₂, j₁₂` with relative offsets satisfying
    `(j₁ - s) + (j₂ - s) = (j₁₂ - s)` (i.e. `j₁ + j₂ = j₁₂ + s`) whose symbols
    are `0` and `1` in some order. -/
def IsPrimitiveLandscape (L : Landscape) : Prop :=
  ∀ j₁ : Fin L.k, (L.sym j₁).isSome = true →
    ∃ j₂ j₁₂ : Fin L.k,
      j₁.val + j₂.val = j₁₂.val + L.s ∧
      ((L.sym j₂ = some false ∧ L.sym j₁₂ = some true) ∨
       (L.sym j₂ = some true ∧ L.sym j₁₂ = some false))

/-- A certified primitive landscape rule. -/
structure PrimitiveLandscape where
  base : Landscape
  isPrim : IsPrimitiveLandscape base

/-- Match condition of landscape `L` centered at `i : Int` on `x : Int → Bool`. -/
def matchesLandscape (L : PrimitiveLandscape) (x : Int → Bool) (i : Int) : Bool :=
  allFin L.base.k fun j =>
    match L.base.sym j with
    | none => true
    | some b => x (i + (j.val : Int) - (L.base.s : Int)) == b

/-- Cellular automaton involution `P_L : (Int → Bool) → (Int → Bool)` induced by a
    primitive landscape `L`. -/
def primCA (L : PrimitiveLandscape) (x : Int → Bool) : Int → Bool :=
  fun i => xor (x i) (matchesLandscape L x i)

/-- Finite composition `(P_{L₁} ∘ ... ∘ P_{Lₘ})(x)` of primitive landscape automata. -/
def applyPrimList (ps : List PrimitiveLandscape) (x : Int → Bool) : Int → Bool :=
  ps.foldr primCA x

/-- `f : (Fin k → Bool) → Bool` arises from compositions of primitive landscapes
    (up to shift equivalence `σ^c` and optional constant complement `constFlip`, capturing
    elementary equivalence since primitive landscapes are closed under reversal and
    coordinate-complement conjugation). -/
def ArisesFromPrimitiveLandscapes (k : Nat) (f : (Fin k → Bool) → Bool) : Prop :=
  ∃ (ps : List PrimitiveLandscape) (shift : Int) (constFlip : Bool),
    ∀ x : Int → Bool,
      f (fun j => x (j.val : Int)) = xor constFlip (applyPrimList ps x shift)

/--
**SC1498 (`arXiv:2411.00721v2`, Section 4 Problem (i)):**
Does every proper lifting of diameter `k > 6` arise as a composition of primitive
landscapes?
-/
def AllLargerProperLiftingsArePrimitiveCompositions : Prop :=
  ∀ k : Nat, 6 < k →
    ∀ f : (Fin k → Bool) → Bool,
      IsProperLifting k f → ArisesFromPrimitiveLandscapes k f

/-! ### Non-Vacuity Sanity Witnesses -/

private theorem mapBijective_comp {α : Type} {g f : α → α}
    (hg : MapBijective g) (hf : MapBijective f) :
    MapBijective (fun x => g (f x)) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    exact hf.1 x y (hg.1 (f x) (f y) h)
  · intro z
    obtain ⟨w, hw⟩ := hg.2 z
    obtain ⟨x, hx⟩ := hf.2 w
    exact ⟨x, by dsimp only; rw [hx, hw]⟩

private theorem involutive_mapBijective {α : Type} {f : α → α}
    (hinv : ∀ x : α, f (f x) = x) : MapBijective f := by
  refine ⟨?_, ?_⟩
  · intro x y h
    have h2 := congrArg f h
    rw [hinv x, hinv y] at h2
    exact h2
  · intro y
    exact ⟨f y, hinv y⟩

private theorem mod_add_left_mod (a b n : Nat) : (a % n + b) % n = (a + b) % n := by
  rw [Nat.add_mod (a % n) b n, Nat.mod_mod, ← Nat.add_mod a b n]

private theorem add_self_mod (a n : Nat) : (a + n) % n = a % n := by
  rw [Nat.add_mod a n n, Nat.mod_self, Nat.add_zero, Nat.mod_mod]

private abbrev pattFn (x : Fin 4 → Bool) : Bool :=
  xor (x ⟨1, by decide⟩) (!(x ⟨0, by decide⟩) && x ⟨2, by decide⟩ && !(x ⟨3, by decide⟩))

private abbrev step1 (n : Nat) (hnPos : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hnPos⟩

private abbrev step2 (n : Nat) (hnPos : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 2) % n, Nat.mod_lt _ hnPos⟩

private abbrev stepM1 (n : Nat) (hnPos : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hnPos⟩

private theorem step1_stepM1 (n : Nat) (hn : 4 ≤ n) (i : Fin n) :
    step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)
      (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i) = i := by
  apply Fin.ext
  dsimp only [step1, stepM1]
  rw [mod_add_left_mod]
  have heq : i.val + (n - 1) + 1 = i.val + n := by omega
  rw [heq, add_self_mod, Nat.mod_eq_of_lt i.isLt]

private theorem stepM1_step1 (n : Nat) (hn : 4 ≤ n) (i : Fin n) :
    stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)
      (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i) = i := by
  apply Fin.ext
  dsimp only [stepM1, step1]
  rw [mod_add_left_mod]
  have heq : i.val + 1 + (n - 1) = i.val + n := by omega
  rw [heq, add_self_mod, Nat.mod_eq_of_lt i.isLt]

private theorem step1_step1 (n : Nat) (hn : 4 ≤ n) (i : Fin n) :
    step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)
      (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i) =
    step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i := by
  apply Fin.ext
  dsimp only [step1, step2]
  rw [mod_add_left_mod]

private theorem step2_stepM1 (n : Nat) (hn : 4 ≤ n) (i : Fin n) :
    step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)
      (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i) =
    step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i := by
  apply Fin.ext
  dsimp only [step2, stepM1, step1]
  rw [mod_add_left_mod]
  have heq : i.val + (n - 1) + 2 = i.val + 1 + n := by omega
  rw [heq, add_self_mod]

private theorem stepM1_step2 (n : Nat) (hn : 4 ≤ n) (i : Fin n) :
    stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)
      (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i) =
    step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i := by
  apply Fin.ext
  dsimp only [stepM1, step2, step1]
  rw [mod_add_left_mod]
  have heq : i.val + 2 + (n - 1) = i.val + 1 + n := by omega
  rw [heq, add_self_mod]

private theorem step2_step1_val (n : Nat) (i : Nat) :
    ((i + 1) % n + 2) % n = (i + 3) % n := by
  rw [mod_add_left_mod]

private abbrev shiftL (n : Nat) (hn : 4 ≤ n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i)

private abbrev shiftR (n : Nat) (hn : 4 ≤ n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => x (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i)

private theorem shiftL_mapBijective (n : Nat) (hn : 4 ≤ n) : MapBijective (shiftL n hn) := by
  refine ⟨?_, ?_⟩
  · intro x y h
    funext i
    have h' := congrFun h (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i)
    dsimp only [shiftL] at h'
    rw [step1_stepM1 n hn i] at h'
    exact h'
  · intro y
    refine ⟨shiftR n hn y, ?_⟩
    funext i
    dsimp only [shiftL, shiftR]
    rw [stepM1_step1 n hn i]

private abbrev pattTrig (n : Nat) (hn : 4 ≤ n) (x : Fin n → Bool) (i : Fin n) : Bool :=
  !(x (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i)) &&
  x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i) &&
  !(x (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i))

private abbrev pattInvMap (n : Nat) (hn : 4 ≤ n) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (x i) (pattTrig n hn x i)

private theorem and3_eq_true_parts {a b c : Bool} (h : (!a && b && !c) = true) :
    a = false ∧ b = true ∧ c = false := by
  cases a <;> cases b <;> cases c <;>
    (first | exact ⟨rfl, rfl, rfl⟩ | cases h)

private theorem and3_false_of_a {a b c : Bool} (ha : a = true) : (!a && b && !c) = false := by
  rw [ha]
  rfl

private theorem and3_false_of_b {a b c : Bool} (hb : b = false) : (!a && b && !c) = false := by
  rw [hb]
  cases a <;> rfl

private theorem and3_false_of_c {a b c : Bool} (hc : c = true) : (!a && b && !c) = false := by
  rw [hc]
  cases a <;> cases b <;> rfl

private theorem and3_of_parts {a b c : Bool} (ha : a = false) (hb : b = true) (hc : c = false) :
    (!a && b && !c) = true := by
  rw [ha, hb, hc]
  rfl

private theorem xor_cancel (a b : Bool) : xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private theorem xor_false_right (a : Bool) : xor a false = a := by
  cases a <;> rfl

private theorem pattTrig_false_at_neighbors (n : Nat) (hn : 4 ≤ n)
    (x : Fin n → Bool) (j : Fin n) (ht : pattTrig n hn x j = true) :
    pattTrig n hn x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false ∧
    pattTrig n hn x (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false ∧
    pattTrig n hn x (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
  obtain ⟨_, h1, h2⟩ := and3_eq_true_parts ht
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [pattTrig]
    rw [step1_step1 n hn j]
    exact and3_false_of_b h2
  · dsimp only [pattTrig]
    rw [stepM1_step2 n hn j]
    exact and3_false_of_a h1
  · dsimp only [pattTrig]
    rw [step2_stepM1 n hn j]
    exact and3_false_of_c h1

private theorem pattTrig_invMap_eq (n : Nat) (hn : 4 ≤ n)
    (x : Fin n → Bool) (j : Fin n) :
    pattTrig n hn (pattInvMap n hn x) j = pattTrig n hn x j := by
  by_cases hx : pattTrig n hn x j = true
  · obtain ⟨h0, h1, h2⟩ := and3_eq_true_parts hx
    obtain ⟨hf1, hf2, hfm1⟩ := pattTrig_false_at_neighbors n hn x j hx
    rw [hx]
    change (!(pattInvMap n hn x (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j)) &&
      pattInvMap n hn x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) &&
      !(pattInvMap n hn x (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j))) = true
    dsimp only [pattInvMap]
    rw [hfm1, hf1, hf2, h0, h1, h2]
    rfl
  · have hxf : pattTrig n hn x j = false := by
      cases hval : pattTrig n hn x j
      · rfl
      · exact False.elim (hx hval)
    rw [hxf]
    by_cases hy : pattTrig n hn (pattInvMap n hn x) j = true
    · obtain ⟨hy0, hy1, hy2⟩ := and3_eq_true_parts hy
      have hnm1 :
          pattTrig n hn x (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
        by_cases h :
            pattTrig n hn x (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = true
        · have hx1 : x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
            have := (and3_eq_true_parts h).2.2
            rw [step2_stepM1 n hn j] at this
            exact this
          have htf1 :
              pattTrig n hn x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
            have :=
              (pattTrig_false_at_neighbors n hn x
                (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) h).2.1
            rw [step2_stepM1 n hn j] at this
            exact this
          have hy1' :
              pattInvMap n hn x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
            dsimp only [pattInvMap]
            rw [hx1, htf1]
            rfl
          rw [hy1'] at hy1
          cases hy1
        · cases hval : pattTrig n hn x (stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j)
          · rfl
          · exact False.elim (h hval)
      have hn1 :
          pattTrig n hn x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
        by_cases h :
            pattTrig n hn x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = true
        · have hx2 : x (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = true := by
            have := (and3_eq_true_parts h).2.1
            rw [step1_step1 n hn j] at this
            exact this
          have htf2 :
              pattTrig n hn x (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
            have :=
              (pattTrig_false_at_neighbors n hn x
                (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) h).1
            rw [step1_step1 n hn j] at this
            exact this
          have hy2' :
              pattInvMap n hn x (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = true := by
            dsimp only [pattInvMap]
            rw [hx2, htf2]
            rfl
          rw [hy2'] at hy2
          cases hy2
        · cases hval : pattTrig n hn x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j)
          · rfl
          · exact False.elim (h hval)
      have hn2 :
          pattTrig n hn x (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
        by_cases h :
            pattTrig n hn x (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = true
        · have hx1 : x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
            have := (and3_eq_true_parts h).1
            rw [stepM1_step2 n hn j] at this
            exact this
          have htf1 :
              pattTrig n hn x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
            have :=
              (pattTrig_false_at_neighbors n hn x
                (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) h).2.2
            rw [stepM1_step2 n hn j] at this
            exact this
          have hy1' :
              pattInvMap n hn x (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j) = false := by
            dsimp only [pattInvMap]
            rw [hx1, htf1]
            rfl
          rw [hy1'] at hy1
          cases hy1
        · cases hval : pattTrig n hn x (step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) j)
          · rfl
          · exact False.elim (h hval)
      dsimp only [pattInvMap] at hy0 hy1 hy2
      rw [hnm1, xor_false_right] at hy0
      rw [hn1, xor_false_right] at hy1
      rw [hn2, xor_false_right] at hy2
      have hxt : pattTrig n hn x j = true := and3_of_parts hy0 hy1 hy2
      rw [hxt] at hxf
      cases hxf
    · cases hval : pattTrig n hn (pattInvMap n hn x) j
      · rfl
      · exact False.elim (hy hval)

private theorem pattInvMap_involutive (n : Nat) (hn : 4 ≤ n) (x : Fin n → Bool) :
    pattInvMap n hn (pattInvMap n hn x) = x := by
  funext j
  dsimp only [pattInvMap]
  rw [pattTrig_invMap_eq n hn x j, xor_cancel]

private theorem patt_induced_eq_comp (n : Nat) (hn : 4 ≤ n) (x : Fin n → Bool) :
    inducedMap 4 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) pattFn x =
    shiftL n hn (pattInvMap n hn x) := by
  funext i
  dsimp only [inducedMap, pattFn, shiftL, pattInvMap, pattTrig]
  have h0 : (⟨(i.val + 0) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)⟩ : Fin n) =
      stepM1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)
        (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i) := by
    rw [stepM1_step1 n hn i]
    apply Fin.ext
    dsimp only
    rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
  have h1 : (⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)⟩ : Fin n) =
      step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i := rfl
  have h2 : (⟨(i.val + 2) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)⟩ : Fin n) =
      step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)
        (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i) := by
    rw [step1_step1 n hn i]
  have h3 : (⟨(i.val + 3) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)⟩ : Fin n) =
      step2 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)
        (step1 n (Nat.lt_of_lt_of_le (by decide : 0 < 4) hn) i) := by
    apply Fin.ext
    dsimp only [step2, step1]
    rw [step2_step1_val n i.val]
  rw [h0, h1, h2, h3]

/-- Sanity theorem 1: Patt's rule `(0 * 10)` is genuinely a proper lifting for every `n ≥ 4`. -/
theorem sc1498_sanity_patt_proper : IsProperLifting 4 pattFn := by
  refine ⟨by decide, ⟨by decide, ?_, ?_⟩, ?_⟩
  · exact ⟨fun i => i.val == 2, by decide⟩
  · exact ⟨fun i => i.val == 2, by decide⟩
  · intro n hn
    have hcomp :
        inducedMap 4 n (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (by decide : 1 ≤ 4) hn)) pattFn =
        fun x => shiftL n hn (pattInvMap n hn x) := by
      funext x
      exact patt_induced_eq_comp n hn x
    rw [hcomp]
    exact mapBijective_comp (shiftL_mapBijective n hn) (involutive_mapBijective (pattInvMap_involutive n hn))

private abbrev pattSym (j : Fin 4) : Option Bool :=
  match j.val with
  | 0 => some false
  | 1 => none
  | 2 => some true
  | _ => some false

private abbrev pattBase : Landscape where
  k := 4
  s := 1
  hPosLeft := by decide
  hPosRight := by decide
  sym := pattSym
  hOriginNone := rfl
  hLeftFixed := rfl
  hRightFixed := rfl

private theorem patt_is_prim : IsPrimitiveLandscape pattBase := by
  intro j₁ hj₁
  rcases j₁ with ⟨_ | _ | _ | _ | m, hm⟩
  · exact ⟨⟨3, by decide⟩, ⟨2, by decide⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · change false = true at hj₁
    cases hj₁
  · exact ⟨⟨2, by decide⟩, ⟨3, by decide⟩, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · change m + 4 < 4 at hm
    omega

private abbrev pattLandscape : PrimitiveLandscape where
  base := pattBase
  isPrim := patt_is_prim

private theorem patt_eq_bool (b0 b1 b2 b3 : Bool) :
    xor b1 (!b0 && b2 && !b3) =
    xor false (xor b1 ((b3 == false) && ((b2 == true) && (true && ((b0 == false) && true))))) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem patt_lhs_eq (x : Int → Bool) :
    pattFn (fun j => x (j.val : Int)) = xor (x 1) (!(x 0) && x 2 && !(x 3)) :=
  rfl

private theorem patt_matches_eq (x : Int → Bool) :
    matchesLandscape pattLandscape x 1 =
    ((x 3 == false) && ((x 2 == true) && (true && ((x 0 == false) && true)))) :=
  rfl

/-- Sanity theorem 2: Patt's proper lifting `(0 * 10)` arises from `[pattLandscape]`. -/
theorem sc1498_sanity_patt_arises_from_primitive :
    ArisesFromPrimitiveLandscapes 4 pattFn := by
  refine ⟨[pattLandscape], 1, false, ?_⟩
  intro x
  rw [patt_lhs_eq x]
  change xor (x 1) (!(x 0) && x 2 && !(x 3)) =
    xor false (xor (x 1) (matchesLandscape pattLandscape x 1))
  rw [patt_matches_eq x]
  exact patt_eq_bool (x 0) (x 1) (x 2) (x 3)

private abbrev xorTwoFn (x : Fin 2 → Bool) : Bool :=
  xor (x ⟨0, by decide⟩) (x ⟨1, by decide⟩)

/-- Sanity theorem 3: `x₀ ⊕ x₁` has exact diameter 2 yet fails to be a proper lifting. -/
theorem sc1498_sanity_xorTwo_not_proper :
    HasDiameter 2 xorTwoFn ∧ ¬ IsProperLifting 2 xorTwoFn := by
  refine ⟨⟨by decide, ⟨fun _ => false, by decide⟩, ⟨fun _ => false, by decide⟩⟩, ?_⟩
  rintro ⟨_hk, _, hbij⟩
  have hneq :
      inducedMap 2 2 (by decide) xorTwoFn (fun _ => false) =
      inducedMap 2 2 (by decide) xorTwoFn (fun _ => true) := by
    funext i
    rcases i with ⟨_ | _ | m, hm⟩
    · rfl
    · rfl
    · change m + 2 < 2 at hm
      omega
  have hsame := (hbij 2 (Nat.le_refl 2)).1 (fun _ => false) (fun _ => true) hneq
  have hcontra := congrFun hsame ⟨0, by decide⟩
  cases hcontra

end DriveCurated.Batch184.SC1498
