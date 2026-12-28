import Boundless.Problems.Curated.CanTheCompactnessGapForAgnosticTransductiveL
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
A separation in sample size at fixed excess risk.

We use the finite-set centres of Asilis, Devic, Dughmi, Sharan and Teng
(arXiv:2402.10360, Section 3.2), scaling the distances by one half.
Four levels of function spaces allow four simultaneous diagonal choices.
Each prediction misses the held-out label even though it sees the other three.
-/

open Boundless.Problems.Curated.AgnosticTransductiveCompactnessGap

namespace FourLabels
noncomputable section
open Classical

abbrev L0 := Unit → ℕ
abbrev L1 := L0 → ℕ
abbrev L2 := L0 × L1 → ℕ
abbrev L3 := L0 × L1 × L2 → ℕ

inductive Atom where
  | a (x : L0)
  | b (y : L1)
  | c (z : L2)
  | d (w : L3)

abbrev Label := Atom ⊕ Finset Atom

def cover : Label → Finset Atom
  | .inl x => {x}
  | .inr s => s

def close : Label → Label → Prop
  | .inl x, .inl y => x = y
  | .inl x, .inr s => x ∈ s
  | .inr s, .inl x => x ∈ s
  | .inr _, .inr _ => True

def loss (x y : Label) : ℚ := if x = y then 0 else if close x y then 1/2 else 1

lemma loss_self (x : Label) : loss x x = 0 := ite_eq_left rfl

lemma loss_ge (x y : Label) (h : x ≠ y) : 1/2 ≤ loss x y := by
  rw [loss, ite_eq_right h]
  split <;> norm_num

lemma loss_le (x y : Label) : loss x y ≤ 1 := by
  unfold loss
  split
  · norm_num
  · split <;> norm_num

def space : MetricLossSpace where
  Y := Label
  dist := loss
  nonneg x y := by
    by_cases h : x = y
    · rw [h, loss_self]
    · linarith [loss_ge x y h]
  self_zero := loss_self
  eq_of_dist_zero x y h := by
    by_contra hne
    linarith [loss_ge x y hne]
  symm x y := by
    have eq : close x y ↔ close y x := by
      cases x <;> cases y <;> simp [close, eq_comm]
    simp only [loss, eq, eq_comm (a := x)]
  tri x y z := by
    by_cases h : x = y
    · rw [h, loss_self, zero_add]
    by_cases k : y = z
    · rw [k, loss_self, add_zero]
    linarith [loss_le x z, loss_ge x y h, loss_ge y z k]
  bounded_one := loss_le

lemma near_centre (s : Finset Atom) (y : Label) (h : cover y ⊆ s) :
    loss (.inr s) y ≤ 1/2 := by
  have hn : close (.inr s) y := by
    cases y with
    | inl x => exact h (Finset.mem_singleton_self _)
    | inr _ => trivial
  rw [loss, ite_eq_left hn]
  split <;> norm_num

lemma outside (x : Atom) (y : Label) (h : x ∉ cover y) : loss y (.inl x) = 1 := by
  have he : y ≠ .inl x := by
    rintro rfl
    exact h (Finset.mem_singleton_self x)
  have hf : ¬ close y (.inl x) := by
    cases y with
    | inl z => exact fun hz => he (congrArg Sum.inl hz)
    | inr _ => exact h
  rw [loss, ite_eq_right he, ite_eq_right hf]

/-- For each setting of the other labels, rule out all the finitely many
values covered by its prediction, using a fresh coordinate. -/
lemma diagonal {I : Type} (tag : (I → ℕ) → Atom) (proj : Atom → I → ℕ)
    (left : ∀ v, proj (tag v) = v) (guess : I → Label) :
    ∃ v, ∀ i, loss (guess i) (.inl (tag v)) = 1 := by
  have fresh (i : I) : ∃ n : ℕ, ∀ a ∈ cover (guess i), proj a i ≠ n := by
    refine ⟨(cover (guess i)).sup (fun a => proj a i) + 1, fun a ha => ?_⟩
    exact Nat.ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := fun b => proj b i) ha))
  choose v hv using fresh
  refine ⟨v, fun i => outside _ _ ?_⟩
  intro h
  exact hv i (tag v) h (congrFun (left v) i)

lemma compare_fold {I : Type} (f g : I → ℚ) (h : ∀ i, f i ≤ g i + 1/2)
    (l : List I) (x y : ℚ) :
    l.foldl (fun p i => p + f i) x - l.foldl (fun p i => p + g i) y ≤
      x - y + l.length / (2 : ℚ) := by
  induction l generalizing x y with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [ih (x + f i) (y + g i), h i]

abbrev Domain := Fin 4

def full : (Domain → space.Y) → Prop := fun _ => True

/-- The same constant rule works at every sample size, including
against labels outside the finite hypothesis class. -/
lemma finite_part (m : ℕ) : AllFiniteProjectionsAgnosticLearnable full m (1/2) := by
  intro k _ n F _
  let U : Finset Atom := Finset.univ.biUnion
    (fun ji : Fin n × Fin k => cover (F ji.1 ji.2))
  let centre : Label := .inr U
  refine ⟨fun _ _ => centre, ?_⟩
  rintro S _ _ ⟨j, rfl⟩
  have hnear (i : Fin k) : loss centre (F j i) ≤ 1/2 := by
    apply near_centre
    exact fun a ha => Finset.mem_biUnion.mpr ⟨(j,i), Finset.mem_univ _, ha⟩
  let f := fun i : Fin (m+1) => loss centre (S i).2
  let g := fun i : Fin (m+1) => loss (F j (S i).1) (S i).2
  have e (i) : f i ≤ g i + 1/2 := by
    have tr : f i ≤ loss centre (F j (S i).1) + g i :=
      space.tri centre (F j (S i).1) (S i).2
    linarith only [tr, hnear (S i).1]
  let l := List.finRange (m+1)
  let den : ℚ := ((m+1 : ℕ) : ℚ)
  change l.foldl (fun p i => p + f i) 0 / den ≤
    l.foldl (fun p i => p + g i) 0 / den + 1/2
  have hd : 0 < den := by unfold den; positivity
  have hh := compare_fold f g e l 0 0
  have len : (l.length : ℚ) = den := by simp [l, den]
  rw [len] at hh
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith only [hh]

def one (x : L0) : Domain × Label := (0, .inl (.a x))
def two (y : L1) : Domain × Label := (1, .inl (.b y))
def three (z : L2) : Domain × Label := (2, .inl (.c z))
def four (w : L3) : Domain × Label := (3, .inl (.d w))

def sample (x : L0) (y : L1) (z : L2) (w : L3) : Fin 4 → Domain × Label :=
  ![one x, two y, three z, four w]

def leaveOut (S : Fin 4 → Domain × Label) (i : Fin 4) (j : Fin 3) : Domain × Label :=
  if j.val < i.val then S ⟨j.val, by omega⟩ else S ⟨j.val + 1, by omega⟩

/-- Choose the fourth label to defeat all predictions from the first three.
Fix it, then proceed backwards. Later choices cannot spoil an earlier miss. -/
lemma all_missed (L : (Fin 3 → Domain × Label) → Domain → Label) :
    ∃ S : Fin 4 → Domain × Label, (∀ i, (S i).1 = i) ∧
      ∀ i, loss (L (leaveOut S i) (S i).1) (S i).2 = 1 := by
  let p3 : Atom → L3 := fun a => match a with | .d w => w | _ => 0
  let p2 : Atom → L2 := fun a => match a with | .c z => z | _ => 0
  let p1 : Atom → L1 := fun a => match a with | .b y => y | _ => 0
  let p0 : Atom → L0 := fun a => match a with | .a x => x | _ => 0
  obtain ⟨w, hw⟩ := diagonal Atom.d p3 (fun _ => rfl)
    (fun xyz => L (leaveOut (sample xyz.1 xyz.2.1 xyz.2.2 0) 3) 3)
  obtain ⟨z, hz⟩ := diagonal Atom.c p2 (fun _ => rfl)
    (fun xy => L (leaveOut (sample xy.1 xy.2 0 w) 2) 2)
  obtain ⟨y, hy⟩ := diagonal Atom.b p1 (fun _ => rfl)
    (fun x => L (leaveOut (sample x 0 z w) 1) 1)
  obtain ⟨x, hx⟩ := diagonal Atom.a p0 (fun _ => rfl)
    (fun _ => L (leaveOut (sample 0 y z w) 0) 0)
  refine ⟨sample x y z w, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  intro i
  fin_cases i
  · have e : leaveOut (sample x y z w) 0 = leaveOut (sample 0 y z w) 0 := by
      funext j; fin_cases j <;> rfl
    change loss (L (leaveOut (sample x y z w) 0) 0) (.inl (.a x)) = 1
    rw [e]
    exact hx ()
  · have e : leaveOut (sample x y z w) 1 = leaveOut (sample x 0 z w) 1 := by
      funext j; fin_cases j <;> rfl
    change loss (L (leaveOut (sample x y z w) 1) 1) (.inl (.b y)) = 1
    rw [e]
    exact hy x
  · have e : leaveOut (sample x y z w) 2 = leaveOut (sample x y 0 w) 2 := by
      funext j; fin_cases j <;> rfl
    change loss (L (leaveOut (sample x y z w) 2) 2) (.inl (.c z)) = 1
    rw [e]
    exact hz (x,y)
  · have e : leaveOut (sample x y z w) 3 = leaveOut (sample x y z 0) 3 := by
      funext j; fin_cases j <;> rfl
    change loss (L (leaveOut (sample x y z w) 3) 3) (.inl (.d w)) = 1
    rw [e]
    exact hw (x,y,z)

lemma impossible : ¬ AgnosticTransductiveLearnable full 3 (1/2) := by
  rintro ⟨L, hl⟩
  obtain ⟨S, hS, hm⟩ := all_missed L
  have h := hl S (fun i => (S i).2) trivial
  let f (i : Fin 4) := loss (L (leaveOut S i) (S i).1) (S i).2
  let g (i : Fin 4) := loss (S (S i).1).2 (S i).2
  have hf : ∀ i, f i = 1 := hm
  have hg (i) : g i = 0 := by unfold g; rw [hS, loss_self]
  change (List.finRange 4).foldl (fun p i => p + f i) 0 / (4 : ℚ) ≤
    (List.finRange 4).foldl (fun p i => p + g i) 0 / (4 : ℚ) + 1/2 at h
  have l : List.finRange 4 = [0,1,2,3] := by decide
  norm_num [l, hf, hg] at h
end
end FourLabels

theorem BR.solution : Boundless.Problems.Curated.AgnosticTransductiveCompactnessGap.Goal := by
  exact ⟨FourLabels.Domain, FourLabels.space, FourLabels.full, 1, 1/2, le_rfl,
    by norm_num, FourLabels.finite_part 1, FourLabels.impossible⟩
