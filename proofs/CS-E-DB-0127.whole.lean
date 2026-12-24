import Boundless.Problems.Curated.MeyerStarkeConjectureIsADigraphStrictlyAbove
import Mathlib.Tactic

namespace MeyerStarkeRefutation

open Boundless.Problems.Curated.AlmostSymmetricLinearMonadicDatalogStCon

/-!
### Part 1: The 8-vertex Counterexample Digraph `counterB`

`counterB` is the 8-vertex core of the Nešetřil–Tardif dual of the 10-vertex core triad `H`
formed by a directed 4-path `2 → 1 → 0 → 8 → 9` together with the oriented arm
`0 → 3 ← 4 → 5 → 6 → 7` attached at vertex `0`.
-/

/-- Adjacency predicate (Boolean) on `Nat` for the 8-vertex core DAG `counterB`. -/
def edgeNat : ℕ → ℕ → Bool
  | 0, 3 | 0, 4 | 0, 5 => true
  | 1, 4 | 1, 5 | 1, 6 | 1, 7 => true
  | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 => true
  | 3, 6 | 3, 7 => true
  | 4, 5 | 4, 7 => true
  | 6, 5 | 6, 7 => true
  | _, _ => false

/-- The 8-vertex counterexample digraph. -/
def counterB : Digraph (Fin 8) where
  Adj u v := edgeNat u.val v.val = true

instance : DecidableRel counterB.Adj := fun u v =>
  inferInstanceAs (Decidable (edgeNat u.val v.val = true))

lemma adj_out1 {u v : Fin 8} (h : counterB.Adj u v) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 6 := by
  revert u v h; decide

lemma adj_out2 {u v w : Fin 8} (h1 : counterB.Adj u v) (h2 : counterB.Adj v w) :
    u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by
  have hv : ∀ u v : Fin 8, counterB.Adj u v →
      (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 6) →
      (u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) := by decide
  exact hv u v h1 (adj_out1 h2)

lemma adj_out3 {u v w x : Fin 8} (h1 : counterB.Adj u v) (h2 : counterB.Adj v w)
    (h3 : counterB.Adj w x) : u = 0 ∨ u = 2 := by
  have hv : ∀ u v : Fin 8, counterB.Adj u v →
      (v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) → (u = 0 ∨ u = 2) := by decide
  exact hv u v h1 (adj_out2 h2 h3)

lemma adj_in2 {u v w : Fin 8} (h1 : counterB.Adj u v) (h2 : counterB.Adj v w) :
    w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by
  have h1' : ∀ u v : Fin 8, counterB.Adj u v →
      v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by decide
  have h2' : ∀ v w : Fin 8, counterB.Adj v w →
      (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7) →
      (w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7) := by decide
  exact h2' v w h2 (h1' u v h1)

lemma path4_unique {a b c d f : Fin 8}
    (h1 : counterB.Adj a b) (h2 : counterB.Adj b c)
    (h3 : counterB.Adj c d) (h4 : counterB.Adj d f) :
    a = 2 ∧ b = 0 ∧ c = 3 ∧ d = 6 ∧ (f = 5 ∨ f = 7) := by
  have hb := adj_out3 h2 h3 h4
  have hab : ∀ a b : Fin 8, counterB.Adj a b → (b = 0 ∨ b = 2) → a = 2 ∧ b = 0 := by decide
  obtain ⟨rfl, rfl⟩ := hab a b h1 hb
  have hc2 := adj_out2 h3 h4
  have hc : ∀ c : Fin 8, counterB.Adj 0 c → (c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) → c = 3 := by decide
  have hceq := hc c h2 hc2
  subst hceq
  have hd1 := adj_out1 h4
  have hd : ∀ d : Fin 8, counterB.Adj 3 d →
      (d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) → d = 6 := by decide
  have hdeq := hd d h3 hd1
  subst hdeq
  have hf : ∀ f : Fin 8, counterB.Adj 6 f → f = 5 ∨ f = 7 := by decide
  exact ⟨rfl, rfl, rfl, rfl, hf f h4⟩

/-- Every endomorphism of `counterB` is the identity. -/
lemma endo_eq_id (e : Pol counterB 0) (x : Fin 8) : e.1 (fun _ => x) = x := by
  let f : Fin 8 → Fin 8 := fun u => e.1 (fun _ => u)
  have hf : ∀ u v : Fin 8, counterB.Adj u v → counterB.Adj (f u) (f v) := fun u v huv =>
    e.2 (fun _ => u) (fun _ => v) (fun _ => huv)
  obtain ⟨hf2, hf0, hf3, hf6, hf5_or⟩ := path4_unique
    (hf 2 0 rfl) (hf 0 3 rfl) (hf 3 6 rfl) (hf 6 5 rfl)
  obtain ⟨_, _, _, _, hf7_or⟩ := path4_unique
    (hf 2 0 rfl) (hf 0 3 rfl) (hf 3 6 rfl) (hf 6 7 rfl)
  have hf5 : f 5 = 5 := by
    have h05 := hf 0 5 rfl
    rw [hf0] at h05
    have haux : ∀ y : Fin 8, counterB.Adj 0 y → (y = 5 ∨ y = 7) → y = 5 := by decide
    exact haux (f 5) h05 hf5_or
  have hf7 : f 7 = 7 := by
    have h37 := hf 3 7 rfl
    rw [hf3] at h37
    have haux : ∀ y : Fin 8, counterB.Adj 3 y → (y = 5 ∨ y = 7) → y = 7 := by decide
    exact haux (f 7) h37 hf7_or
  have hf4 : f 4 = 4 := by
    have h04 := hf 0 4 rfl
    have h45 := hf 4 5 rfl
    rw [hf0] at h04
    rw [hf5] at h45
    have haux : ∀ y : Fin 8, counterB.Adj 0 y → counterB.Adj y 5 → y = 4 := by decide
    exact haux (f 4) h04 h45
  have hf1 : f 1 = 1 := by
    have h14 := hf 1 4 rfl
    have h16 := hf 1 6 rfl
    rw [hf4] at h14
    rw [hf6] at h16
    have haux : ∀ y : Fin 8, counterB.Adj y 4 → counterB.Adj y 6 → y = 1 := by decide
    exact haux (f 1) h14 h16
  fin_cases x <;> assumption

/-!
### Part 2: `¬ StrictlyAboveStCon counterB` via Non-Existence of a 3-ary Majority Polymorphism
-/

/-- Unary identity polymorphism in `PolStCon 0`. -/
def idStCon : PolStCon 0 :=
  ⟨fun t => t 0, rfl, rfl, fun _ _ h => h 0⟩

/-- First binary projection in `PolStCon 1`. -/
def proj0StCon : PolStCon 1 :=
  ⟨fun t => t 0, rfl, rfl, fun _ _ h => h 0⟩

/-- Ternary Boolean majority polymorphism in `PolStCon 2`. -/
def majStCon : PolStCon 2 :=
  ⟨fun t => if t 0 = t 1 then t 0 else t 2, by decide, by decide, by
    intro x y h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    have haux : ∀ a0 a1 a2 b0 b1 b2 : Fin 2,
        a0 ≤ b0 → a1 ≤ b1 → a2 ≤ b2 →
        (if a0 = a1 then a0 else a2) ≤ (if b0 = b1 then b0 else b2) := by decide
    exact haux (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) h0 h1 h2⟩

lemma not_minionHomFrom : ¬ MinionHomFrom counterB := by
  rintro ⟨ξ, hξ⟩
  have hproj : ∀ t : Fin 2 → Fin 8, (ξ 1 proj0StCon).1 t = t 0 := by
    intro t
    have h1 := hξ 0 1 idStCon (fun _ => (0 : Fin 2)) proj0StCon (fun _ => rfl) t
    rw [h1]
    exact endo_eq_id (ξ 0 idStCon) (t 0)
  have hm0 : ∀ x y : Fin 8, (ξ 2 majStCon).1 ![x, x, y] = x := by
    intro x y
    have hmin : ∀ t : Fin 2 → Fin 2,
        proj0StCon.1 t = majStCon.1 (t ∘ (![0, 0, 1] : Fin 3 → Fin 2)) := by
      intro t; simp [proj0StCon, majStCon]
    have h1 := hξ 2 1 majStCon ![0, 0, 1] proj0StCon hmin ![x, y]
    have hcomp : (![x, y] ∘ (![0, 0, 1] : Fin 3 → Fin 2)) = ![x, x, y] := by
      funext i; fin_cases i <;> rfl
    rw [hcomp, hproj] at h1
    exact h1.symm
  have hm1 : ∀ x y : Fin 8, (ξ 2 majStCon).1 ![x, y, x] = x := by
    intro x y
    have hmin : ∀ t : Fin 2 → Fin 2,
        proj0StCon.1 t = majStCon.1 (t ∘ (![0, 1, 0] : Fin 3 → Fin 2)) := by
      intro t
      change t 0 = if t 0 = t 1 then t 0 else t 0
      split_ifs <;> rfl
    have h1 := hξ 2 1 majStCon ![0, 1, 0] proj0StCon hmin ![x, y]
    have hcomp : (![x, y] ∘ (![0, 1, 0] : Fin 3 → Fin 2)) = ![x, y, x] := by
      funext i; fin_cases i <;> rfl
    rw [hcomp, hproj] at h1
    exact h1.symm
  have hm2 : ∀ x y : Fin 8, (ξ 2 majStCon).1 ![y, x, x] = x := by
    intro x y
    have hmin : ∀ t : Fin 2 → Fin 2,
        proj0StCon.1 t = majStCon.1 (t ∘ (![1, 0, 0] : Fin 3 → Fin 2)) := by
      intro t
      change t 0 = if t 1 = t 0 then t 1 else t 0
      split_ifs with h
      · exact h.symm
      · rfl
    have h1 := hξ 2 1 majStCon ![1, 0, 0] proj0StCon hmin ![x, y]
    have hcomp : (![x, y] ∘ (![1, 0, 0] : Fin 3 → Fin 2)) = ![y, x, x] := by
      funext i; fin_cases i <;> rfl
    rw [hcomp, hproj] at h1
    exact h1.symm
  have h0w : counterB.Adj 0 ((ξ 2 majStCon).1 ![1, 3, 4]) := by
    have h := (ξ 2 majStCon).2 ![2, 0, 0] ![1, 3, 4] (by
      intro i; fin_cases i <;> rfl)
    rwa [hm2 0 2] at h
  have hw6 : counterB.Adj ((ξ 2 majStCon).1 ![1, 3, 4]) 6 := by
    have h := (ξ 2 majStCon).2 ![1, 3, 4] ![6, 6, 7] (by
      intro i; fin_cases i <;> rfl)
    rwa [hm0 6 7] at h
  have hw5 : counterB.Adj ((ξ 2 majStCon).1 ![1, 3, 4]) 5 := by
    have h := (ξ 2 majStCon).2 ![1, 3, 4] ![5, 7, 5] (by
      intro i; fin_cases i <;> rfl)
    rwa [hm1 5 7] at h
  have hkill : ∀ w : Fin 8, ¬ (counterB.Adj 0 w ∧ counterB.Adj w 6 ∧ counterB.Adj w 5) := by
    decide
  exact hkill ((ξ 2 majStCon).1 ![1, 3, 4]) ⟨h0w, hw6, hw5⟩

lemma not_strictlyAboveStCon : ¬ StrictlyAboveStCon counterB :=
  fun h => not_minionHomFrom h.1

/-!
### Part 3: Acyclic (`2`-Almost Symmetric) Path-Body Linear Monadic Datalog Program Solving `CSP(counterB)`
-/

def rule0 : Rule 3 := ⟨Head.idb 0 4, none, [(4, 5), (5, 6), (6, 7)]⟩
def rule1 : Rule 3 := ⟨Head.idb 1 3, some (0, 4), [(4, 3)]⟩
def rule2 : Rule 3 := ⟨Head.idb 2 0, some (1, 3), [(0, 3)]⟩
def rule3 : Rule 3 := ⟨Head.goal, some (2, 0), [(2, 1), (1, 0), (0, 8), (8, 9)]⟩

def counterProg : Program := ⟨3, [rule0, rule1, rule2, rule3]⟩

lemma mem_counterProg_rules {r : Rule 3} (hr : r ∈ counterProg.rules) :
    r = rule0 ∨ r = rule1 ∨ r = rule2 ∨ r = rule3 := by
  change r ∈ [rule0, rule1, rule2, rule3] at hr
  simpa only [List.mem_cons, List.not_mem_nil, or_false] using hr

lemma counterProg_almostSymmetric : AlmostSymmetric counterProg 2 := by
  refine ⟨fun p q => q ≤ p, fun _ => le_rfl, fun _ _ _ h1 h2 => le_trans h2 h1, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h01 := hc 0 1 (by decide)
    have h12 := hc 1 2 (by decide)
    have h23 := hc 2 3 (by decide)
    have hc0 : (c 0).val < 3 := (c 0).isLt
    have hc1 : (c 1).val < 3 := (c 1).isLt
    have hc2 : (c 2).val < 3 := (c 2).isLt
    have hc3 : (c 3).val < 3 := (c 3).isLt
    have h01' : (c 1).val < (c 0).val := lt_of_le_of_ne h01.1 (fun h => h01.2 (le_of_eq (Fin.ext h.symm)))
    have h12' : (c 2).val < (c 1).val := lt_of_le_of_ne h12.1 (fun h => h12.2 (le_of_eq (Fin.ext h.symm)))
    have h23' : (c 3).val < (c 2).val := lt_of_le_of_ne h23.1 (fun h => h23.2 (le_of_eq (Fin.ext h.symm)))
    omega
  · intro r hr p₀ x₀ p₁ x₁ hh hb
    rcases mem_counterProg_rules hr with rfl | rfl | rfl | rfl
    · simp [rule0] at hb
    · simp [rule1] at hh hb
      rcases hh with ⟨rfl, rfl⟩
      rcases hb with ⟨rfl, rfl⟩
      exact ⟨by decide, fun h => absurd h (by decide)⟩
    · simp [rule2] at hh hb
      rcases hh with ⟨rfl, rfl⟩
      rcases hb with ⟨rfl, rfl⟩
      exact ⟨by decide, fun h => absurd h (by decide)⟩
    · simp [rule3] at hh

lemma counterProg_bodyIsPath : ∀ r ∈ counterProg.rules, BodyIsPath r 4 := by
  intro r hr
  rcases mem_counterProg_rules hr with rfl | rfl | rfl | rfl
  · refine ⟨3, ![4, 5, 6, 7], by omega, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro v; constructor
      · rintro (⟨p, hp⟩ | ⟨e, he, hve⟩)
        · simp [rule0] at hp
        · simp only [rule0, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> rcases hve with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inr ⟨(4, 5), by simp [rule0], Or.inl rfl⟩
        · exact Or.inr ⟨(4, 5), by simp [rule0], Or.inr rfl⟩
        · exact Or.inr ⟨(5, 6), by simp [rule0], Or.inr rfl⟩
        · exact Or.inr ⟨(6, 7), by simp [rule0], Or.inr rfl⟩
    · intro u v; constructor
      · intro h; simp only [rule0, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
      · rintro ⟨i, rfl, rfl⟩; fin_cases i <;> simp [rule0]
  · refine ⟨1, ![4, 3], by omega, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro v; constructor
      · rintro (⟨p, hp⟩ | ⟨e, he, hve⟩)
        · cases hp; exact ⟨0, rfl⟩
        · simp [rule1] at he; subst he
          rcases hve with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inr ⟨(4, 3), by simp [rule1], Or.inl rfl⟩
        · exact Or.inr ⟨(4, 3), by simp [rule1], Or.inr rfl⟩
    · intro u v; constructor
      · intro h; simp [rule1] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨0, rfl, rfl⟩
      · rintro ⟨i, rfl, rfl⟩; fin_cases i; simp [rule1]
  · refine ⟨1, ![0, 3], by omega, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro v; constructor
      · rintro (⟨p, hp⟩ | ⟨e, he, hve⟩)
        · cases hp; exact ⟨1, rfl⟩
        · simp [rule2] at he; subst he
          rcases hve with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inr ⟨(0, 3), by simp [rule2], Or.inl rfl⟩
        · exact Or.inr ⟨(0, 3), by simp [rule2], Or.inr rfl⟩
    · intro u v; constructor
      · intro h; simp [rule2] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨0, rfl, rfl⟩
      · rintro ⟨i, rfl, rfl⟩; fin_cases i; simp [rule2]
  · refine ⟨4, ![2, 1, 0, 8, 9], by omega, ?_, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro v; constructor
      · rintro (⟨p, hp⟩ | ⟨e, he, hve⟩)
        · cases hp; exact ⟨2, rfl⟩
        · simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl <;> rcases hve with rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inr ⟨(2, 1), by simp [rule3], Or.inl rfl⟩
        · exact Or.inr ⟨(2, 1), by simp [rule3], Or.inr rfl⟩
        · exact Or.inr ⟨(1, 0), by simp [rule3], Or.inr rfl⟩
        · exact Or.inr ⟨(0, 8), by simp [rule3], Or.inr rfl⟩
        · exact Or.inr ⟨(8, 9), by simp [rule3], Or.inr rfl⟩
    · intro u v; constructor
      · intro h; simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
        · exact ⟨3, rfl, rfl⟩
      · rintro ⟨i, rfl, rfl⟩; fin_cases i <;> simp [rule3]

/-!
### Part 4: Exact Characterization of `DerivesGoal counterProg A` and Duality `Solves counterProg counterB`
-/

def in2 {K : ℕ} (A : Digraph (Fin K)) (v : Fin K) : Prop :=
  ∃ u w, A.Adj u w ∧ A.Adj w v

def out1 {K : ℕ} (A : Digraph (Fin K)) (v : Fin K) : Prop :=
  ∃ u, A.Adj v u

def out2 {K : ℕ} (A : Digraph (Fin K)) (v : Fin K) : Prop :=
  ∃ u w, A.Adj v u ∧ A.Adj u w

def out3 {K : ℕ} (A : Digraph (Fin K)) (v : Fin K) : Prop :=
  ∃ u w x, A.Adj v u ∧ A.Adj u w ∧ A.Adj w x

def back {K : ℕ} (A : Digraph (Fin K)) (v : Fin K) : Prop :=
  ∃ u, A.Adj u v ∧ out3 A u

def arm2 {K : ℕ} (A : Digraph (Fin K)) (v : Fin K) : Prop :=
  ∃ u, A.Adj v u ∧ back A u

lemma derives_0_iff {K : ℕ} (A : Digraph (Fin K)) (v : Fin K) :
    Derives counterProg A ⟨0, by decide⟩ v ↔ out3 A v := by
  constructor
  · intro h
    cases h with
    | rule r hr p x s hh he hb =>
      rcases mem_counterProg_rules hr with rfl | rfl | rfl | rfl
      · cases hh
        exact ⟨s 5, s 6, s 7, he (4, 5) (by simp [rule0]),
          he (5, 6) (by simp [rule0]), he (6, 7) (by simp [rule0])⟩
      · cases hh
      · cases hh
      · cases hh
  · rintro ⟨u, w, x, h1, h2, h3⟩
    let s : ℕ → Fin K := fun n =>
      match n with
      | 4 => v | 5 => u | 6 => w | 7 => x | _ => v
    have h := Derives.rule (prog := counterProg) (A := A) rule0
      (List.Mem.head _)
      ⟨0, by decide⟩ 4 s rfl
      (by
        intro e he
        simp only [rule0, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> assumption)
      (by intro q y hq; simp [rule0] at hq)
    simpa [s] using h

lemma derives_1_iff {K : ℕ} (A : Digraph (Fin K)) (v : Fin K) :
    Derives counterProg A ⟨1, by decide⟩ v ↔ back A v := by
  constructor
  · intro h
    cases h with
    | rule r hr p x s hh he hb =>
      rcases mem_counterProg_rules hr with rfl | rfl | rfl | rfl
      · cases hh
      · cases hh
        exact ⟨s 4, he (4, 3) (by simp [rule1]),
          (derives_0_iff A (s 4)).mp (hb ⟨0, by decide⟩ 4 rfl)⟩
      · cases hh
      · cases hh
  · rintro ⟨u, huv, hu3⟩
    let s : ℕ → Fin K := fun n =>
      match n with
      | 4 => u | 3 => v | _ => v
    have h := Derives.rule (prog := counterProg) (A := A) rule1
      (List.Mem.tail _ (List.Mem.head _))
      ⟨1, by decide⟩ 3 s rfl
      (by
        intro e he
        simp [rule1] at he; subst he; exact huv)
      (by
        intro q y hq; simp [rule1] at hq
        rcases hq with ⟨rfl, rfl⟩
        exact (derives_0_iff A u).mpr hu3)
    simpa [s] using h

lemma derives_2_iff {K : ℕ} (A : Digraph (Fin K)) (v : Fin K) :
    Derives counterProg A ⟨2, by decide⟩ v ↔ arm2 A v := by
  constructor
  · intro h
    cases h with
    | rule r hr p x s hh he hb =>
      rcases mem_counterProg_rules hr with rfl | rfl | rfl | rfl
      · cases hh
      · cases hh
      · cases hh
        exact ⟨s 3, he (0, 3) (by simp [rule2]),
          (derives_1_iff A (s 3)).mp (hb ⟨1, by decide⟩ 3 rfl)⟩
      · cases hh
  · rintro ⟨u, hvu, hub⟩
    let s : ℕ → Fin K := fun n =>
      match n with
      | 0 => v | 3 => u | _ => v
    have h := Derives.rule (prog := counterProg) (A := A) rule2
      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
      ⟨2, by decide⟩ 0 s rfl
      (by
        intro e he
        simp [rule2] at he; subst he; exact hvu)
      (by
        intro q y hq; simp [rule2] at hq
        rcases hq with ⟨rfl, rfl⟩
        exact (derives_1_iff A u).mpr hub)
    simpa [s] using h

lemma derivesGoal_iff {K : ℕ} (A : Digraph (Fin K)) :
    DerivesGoal counterProg A ↔ ∃ v : Fin K, in2 A v ∧ out2 A v ∧ arm2 A v := by
  constructor
  · rintro ⟨r, hr, hh, s, he, hb⟩
    rcases mem_counterProg_rules hr with rfl | rfl | rfl | rfl
    · cases hh
    · cases hh
    · cases hh
    · refine ⟨s 0,
        ⟨s 2, s 1, he (2, 1) (by simp [rule3]), he (1, 0) (by simp [rule3])⟩,
        ⟨s 8, s 9, he (0, 8) (by simp [rule3]), he (8, 9) (by simp [rule3])⟩,
        (derives_2_iff A (s 0)).mp (hb ⟨2, by decide⟩ 0 rfl)⟩
  · rintro ⟨v, ⟨v2, v1, h21, h10⟩, ⟨v8, v9, h08, h89⟩, harm⟩
    let s : ℕ → Fin K := fun n =>
      match n with
      | 2 => v2 | 1 => v1 | 0 => v | 8 => v8 | 9 => v9 | _ => v
    refine ⟨rule3, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, s, ?_, ?_⟩
    · intro e he
      simp only [rule3, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    · intro q y hq; simp [rule3] at hq
      rcases hq with ⟨rfl, rfl⟩
      exact (derives_2_iff A v).mpr harm

/-- `counterB` itself has no vertex satisfying `in2 ∧ out2 ∧ arm2`. -/
lemma counterB_no_triad (v : Fin 8) :
    ¬ (in2 counterB v ∧ out2 counterB v ∧ arm2 counterB v) := by
  rintro ⟨⟨u2, u1, h21, h10⟩, ⟨w1, w2, h01, h12⟩, ⟨y, hvy, ⟨z, hzy, ⟨a, b, c, hz1, hz2, hz3⟩⟩⟩⟩
  have hv_in := adj_in2 h21 h10
  have hv_out := adj_out2 h01 h12
  have hv3 : v = 3 := by
    rcases hv_in with rfl | rfl | rfl | rfl | rfl <;>
      rcases hv_out with h | h | h | h <;> first | rfl | cases h
  subst hv3
  have hz := adj_out3 hz1 hz2 hz3
  have hkill : ∀ y z : Fin 8, counterB.Adj 3 y → counterB.Adj z y → (z = 0 ∨ z = 2) → False := by
    decide
  exact hkill y z hvy hzy hz

open Classical in
/-- Explicit duality homomorphism `A → counterB` whenever `¬ DerivesGoal counterProg A`. -/
noncomputable def dualHom {K : ℕ} (A : Digraph (Fin K)) (a : Fin K) : Fin 8 :=
  if out3 A a then
    if back A a then 0 else 2
  else if out2 A a then
    if in2 A a ∧ back A a then 3 else 1
  else if out1 A a then
    if in2 A a ∧ ¬ back A a then 6 else 4
  else
    if in2 A a ∧ ¬ back A a then 7 else 5

lemma dualHom_exists {K : ℕ} (A : Digraph (Fin K))
    (hno : ¬ ∃ v : Fin K, in2 A v ∧ out2 A v ∧ arm2 A v) :
    HomExists A counterB := by
  classical
  refine ⟨dualHom A, ?_⟩
  intro a b hab
  have hno_a : ¬ (in2 A a ∧ out2 A a ∧ arm2 A a) := fun h => hno ⟨a, h⟩
  have hno_b : ¬ (in2 A b ∧ out2 A b ∧ arm2 A b) := fun h => hno ⟨b, h⟩
  have ha_out1 : out1 A a := ⟨b, hab⟩
  have hb_out1_imp : out1 A b → out2 A a := fun ⟨c, hbc⟩ => ⟨b, c, hab, hbc⟩
  have hb_out2_imp : out2 A b → out3 A a := fun ⟨c, d, hbc, hcd⟩ => ⟨b, c, d, hab, hbc, hcd⟩
  have ha_out3_imp_back : out3 A a → back A b := fun h3 => ⟨a, hab, h3⟩
  have hb_back_imp_arm2 : back A b → arm2 A a := fun hb => ⟨b, hab, hb⟩
  have ha_back_imp_in2b : back A a → in2 A b := fun ⟨u, hua, _⟩ => ⟨u, a, hua, hab⟩
  have ha_in2_imp_in2b : in2 A a → in2 A b := fun ⟨_, w, _, hwa⟩ => ⟨w, a, hwa, hab⟩
  have hb_out3_imp_out2 : out3 A b → out2 A b := fun ⟨u, w, _, h1, h2, _⟩ => ⟨u, w, h1, h2⟩
  have hb_out3_imp_arm2 : out3 A b → arm2 A b := by
    rintro ⟨u, w, x, h1, h2, h3⟩
    exact ⟨u, h1, ⟨b, h1, ⟨u, w, x, h1, h2, h3⟩⟩⟩
  unfold dualHom
  by_cases ha3 : out3 A a
  · have hb_back : back A b := ha_out3_imp_back ha3
    by_cases haback : back A a
    · have hb_in2 : in2 A b := ha_back_imp_in2b haback
      by_cases hb3 : out3 A b
      · exact absurd ⟨hb_in2, hb_out3_imp_out2 hb3, hb_out3_imp_arm2 hb3⟩ hno_b
      · by_cases hb2 : out2 A b
        · simp [ha3, haback, hb3, hb2, hb_in2, hb_back, counterB, edgeNat]
        · by_cases hb1 : out1 A b
          · simp [ha3, haback, hb3, hb2, hb1, hb_back, counterB, edgeNat]
          · simp [ha3, haback, hb3, hb2, hb1, hb_back, counterB, edgeNat]
    · by_cases hb3 : out3 A b
      · simp [ha3, haback, hb3, hb_back, counterB, edgeNat]
      · by_cases hb2 : out2 A b
        · by_cases hbin2 : in2 A b <;>
            simp [ha3, haback, hb3, hb2, hbin2, hb_back, counterB, edgeNat]
        · by_cases hb1 : out1 A b
          · simp [ha3, haback, hb3, hb2, hb1, hb_back, counterB, edgeNat]
          · simp [ha3, haback, hb3, hb2, hb1, hb_back, counterB, edgeNat]
  · have hb2 : ¬ out2 A b := fun h => ha3 (hb_out2_imp h)
    have hb3 : ¬ out3 A b := fun h => hb2 (hb_out3_imp_out2 h)
    by_cases ha2 : out2 A a
    · by_cases hain2 : in2 A a
      · have hb_in2 : in2 A b := ha_in2_imp_in2b hain2
        have hb_nback : ¬ back A b := fun hb => hno_a ⟨hain2, ha2, hb_back_imp_arm2 hb⟩
        by_cases haback : back A a
        · by_cases hb1 : out1 A b <;>
            simp [ha3, ha2, hain2, haback, hb3, hb2, hb1, hb_in2, hb_nback, counterB, edgeNat]
        · by_cases hb1 : out1 A b <;>
            simp [ha3, ha2, hain2, haback, hb3, hb2, hb1, hb_in2, hb_nback, counterB, edgeNat]
      · by_cases hb1 : out1 A b <;> by_cases hbin2 : in2 A b <;> by_cases hbback : back A b <;>
          simp [ha3, ha2, hain2, hb3, hb2, hb1, hbin2, hbback, counterB, edgeNat]
    · have hb1 : ¬ out1 A b := fun h => ha2 (hb_out1_imp h)
      by_cases hain2 : in2 A a <;> by_cases haback : back A a <;>
        by_cases hbin2 : in2 A b <;> by_cases hbback : back A b <;>
        simp [ha3, ha2, ha_out1, hain2, haback, hb3, hb2, hb1, hbin2, hbback, counterB, edgeNat]

lemma counterProg_solves : Solves counterProg counterB := by
  intro K A
  rw [derivesGoal_iff]
  constructor
  · rintro ⟨v, ⟨v2, v1, h21, h10⟩, ⟨v8, v9, h08, h89⟩, ⟨y, hvy, ⟨z, hzy, ⟨a, b, c, hz1, hz2, hz3⟩⟩⟩⟩
    rintro ⟨h, hh⟩
    exact counterB_no_triad (h v)
      ⟨⟨h v2, h v1, hh _ _ h21, hh _ _ h10⟩,
       ⟨h v8, h v9, hh _ _ h08, hh _ _ h89⟩,
       ⟨h y, hh _ _ hvy, ⟨h z, hh _ _ hzy, ⟨h a, h b, h c, hh _ _ hz1, hh _ _ hz2, hh _ _ hz3⟩⟩⟩⟩
  · intro hnhom
    by_contra hno
    exact hnhom (dualHom_exists A hno)

theorem refutation : ¬ Goal := by
  intro hGoal
  have hiff := hGoal 8 counterB (by omega)
  have hrhs :
      ∃ (n m : ℕ) (prog : Program),
        AlmostSymmetric prog n ∧ (∀ r ∈ prog.rules, BodyIsPath r m) ∧ Solves prog counterB :=
    ⟨2, 4, counterProg, counterProg_almostSymmetric, counterProg_bodyIsPath, counterProg_solves⟩
  exact not_strictlyAboveStCon (hiff.mpr hrhs)

end MeyerStarkeRefutation

theorem BR.solution :
    ¬ (Boundless.Problems.Curated.AlmostSymmetricLinearMonadicDatalogStCon.Goal) :=
  MeyerStarkeRefutation.refutation

theorem BR.disproof :
    ¬ (Boundless.Problems.Curated.AlmostSymmetricLinearMonadicDatalogStCon.Goal) :=
  MeyerStarkeRefutation.refutation
