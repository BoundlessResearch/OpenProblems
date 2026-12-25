import Boundless.Problems.Curated.IsTheHilbertStyleInfinitaryGDelLBCalculus
import Mathlib.Data.Nat.Pairing

namespace InfinitaryGlHilbertRefutation

open Boundless.Problems.Curated.InfinitaryGlHilbertCompleteness

/-!
### Part 1: Reverse Induction on Lists and Canonical Bijections
-/

@[elab_as_elim]
theorem listRevRecOn {α : Type*} {motive : List α → Prop} (l : List α)
    (nil : motive [])
    (snoc : ∀ (u : List α) (a : α), motive u → motive (u ++ [a])) :
    motive l := by
  have h : ∀ (r : List α), motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons a rs ih =>
      rw [List.reverse_cons]
      exact snoc rs.reverse a ih
  simpa using h l.reverse

def encList (l : List Nat) : Nat :=
  l.foldl (fun acc a => Nat.pair acc a + 1) 0

theorem encList_nil : encList [] = 0 := rfl

theorem encList_append_singleton (u : List Nat) (a : Nat) :
    encList (u ++ [a]) = Nat.pair (encList u) a + 1 := by
  simp [encList, List.foldl_append]

theorem encList_lt_append_singleton (u : List Nat) (a : Nat) :
    encList u < encList (u ++ [a]) := by
  rw [encList_append_singleton]
  have h := Nat.left_le_pair (encList u) a
  omega

def decList (n : Nat) : List Nat :=
  if h : n = 0 then []
  else
    have hlt : (Nat.unpair (n - 1)).1 < n := by
      have hle := Nat.unpair_left_le (n - 1)
      omega
    decList (Nat.unpair (n - 1)).1 ++ [(Nat.unpair (n - 1)).2]

theorem decList_zero : decList 0 = [] := by
  unfold decList; simp

theorem decList_encList (l : List Nat) : decList (encList l) = l := by
  induction l using listRevRecOn with
  | nil => exact decList_zero
  | snoc u a ih =>
    rw [encList_append_singleton]
    unfold decList
    simp [Nat.unpair_pair, ih]

theorem encList_decList (n : Nat) : encList (decList n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; rw [decList_zero, encList_nil]
    · unfold decList
      simp only [h, ↓reduceDIte]
      have hlt : (Nat.unpair (n - 1)).1 < n := by
        have hle := Nat.unpair_left_le (n - 1)
        omega
      rw [encList_append_singleton, ih _ hlt, Nat.pair_unpair]
      omega

theorem encList_injective : Function.Injective encList := by
  intro a b h
  have := congrArg decList h
  simpa [decList_encList] using this

def encPos (u v : List Nat) : Nat :=
  Nat.pair (encList u) (encList v)

def decPos (n : Nat) : List Nat × List Nat :=
  let p := Nat.unpair n
  (decList p.1, decList p.2)

theorem decPos_encPos (u v : List Nat) : decPos (encPos u v) = (u, v) := by
  simp [encPos, decPos, Nat.unpair_pair, decList_encList]

theorem encPos_decPos (n : Nat) : encPos (decPos n).1 (decPos n).2 = n := by
  simp [encPos, decPos, encList_decList, Nat.pair_unpair]

theorem pair_lt_pair_of_lt_lt {a₁ a₂ b₁ b₂ : Nat} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    Nat.pair a₁ b₁ < Nat.pair a₂ b₂ := by
  have hm : max a₁ b₁ + 1 ≤ max a₂ b₂ := by omega
  have h1 : Nat.pair a₁ b₁ < (max a₁ b₁ + 1) * (max a₁ b₁ + 1) := by
    rw [Nat.pair]
    split_ifs with h
    · have : max a₁ b₁ = b₁ := Nat.max_eq_right (Nat.le_of_lt h)
      rw [this]
      have hsq : (b₁ + 1) * (b₁ + 1) = b₁ * b₁ + 2 * b₁ + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    · have : max a₁ b₁ = a₁ := Nat.max_eq_left (Nat.le_of_not_lt h)
      rw [this]
      have hsq : (a₁ + 1) * (a₁ + 1) = a₁ * a₁ + 2 * a₁ + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
  have h2 : (max a₂ b₂) * (max a₂ b₂) ≤ Nat.pair a₂ b₂ := by
    rw [Nat.pair]
    split_ifs with h
    · have : max a₂ b₂ = b₂ := Nat.max_eq_right (Nat.le_of_lt h)
      rw [this]; omega
    · have : max a₂ b₂ = a₂ := Nat.max_eq_left (Nat.le_of_not_lt h)
      rw [this]; omega
  have h3 : (max a₁ b₁ + 1) * (max a₁ b₁ + 1) ≤ (max a₂ b₂) * (max a₂ b₂) :=
    Nat.mul_le_mul hm hm
  omega

theorem encPos_lt_append_singleton (u v : List Nat) (a b : Nat) :
    encPos u v < encPos (u ++ [a]) (v ++ [b]) :=
  pair_lt_pair_of_lt_lt (encList_lt_append_singleton u a) (encList_lt_append_singleton v b)

/-!
### Part 2: Formula Connectives and `Provable A → HasInv A`
-/

def fAnd (A B : Formula) : Formula := .neg (.imp A (.neg B))
def fOr (A B : Formula) : Formula := .imp (.neg A) B
def fDia (A : Formula) : Formula := .neg (.box (.neg A))
def fBoxPlus (A : Formula) : Formula := fAnd A (.box A)

@[simp] theorem sat_fAnd (M : KripkeModel) (w : M.W) (A B : Formula) :
    Sat M w (fAnd A B) ↔ Sat M w A ∧ Sat M w B := by
  simp only [fAnd, Sat]
  exact ⟨fun h => ⟨Classical.byContradiction (fun hna => h (fun ha => False.elim (hna ha))),
                   Classical.byContradiction (fun hnb => h (fun _ => hnb))⟩,
         fun ⟨ha, hb⟩ h => h ha hb⟩

@[simp] theorem sat_fOr (M : KripkeModel) (w : M.W) (A B : Formula) :
    Sat M w (fOr A B) ↔ Sat M w A ∨ Sat M w B := by
  classical
  simp only [fOr, Sat]
  exact ⟨fun h => if ha : Sat M w A then Or.inl ha else Or.inr (h ha),
         fun h hna => h.elim (fun ha => False.elim (hna ha)) id⟩

@[simp] theorem sat_fDia (M : KripkeModel) (w : M.W) (A : Formula) :
    Sat M w (fDia A) ↔ ∃ u, M.R w u ∧ Sat M u A := by
  simp only [fDia, Sat]
  constructor
  · intro h
    by_contra hex
    apply h
    intro u hru hua
    exact hex ⟨u, hru, hua⟩
  · rintro ⟨u, hru, hua⟩ hall
    exact hall u hru hua

@[simp] theorem sat_fBoxPlus (M : KripkeModel) (w : M.W) (A : Formula) :
    Sat M w (fBoxPlus A) ↔ Sat M w A ∧ ∀ u, M.R w u → Sat M u A := by
  rw [fBoxPlus, sat_fAnd]
  rfl

def ValidK4 (A : Formula) : Prop :=
  ∀ M : KripkeModel, (∀ x y z, M.R x y → M.R y z → M.R x z) → ∀ w, Sat M w A

def HasInv (A : Formula) : Prop :=
  ∃ δ : Formula, ValidK4 (.imp (.neg A) δ) ∧ ValidK4 (.imp δ (fDia δ))

theorem hasInv_of_validK4 {A : Formula} (h : ValidK4 A) : HasInv A := by
  refine ⟨.bot, ?_, ?_⟩
  · intro M hT w hnot
    exact hnot (h M hT w)
  · intro M _ w hbot
    exact False.elim hbot

theorem provable_hasInv {A : Formula} (h : Provable A) : HasInv A := by
  induction h with
  | ax1 A B => exact hasInv_of_validK4 (fun _ _ _ ha _ => ha)
  | ax2 A B => exact hasInv_of_validK4 (fun _ _ _ h ha => h ha ha)
  | ax3 A B C => exact hasInv_of_validK4 (fun _ _ _ h1 h2 ha => h2 (h1 ha))
  | ax4 A B => exact hasInv_of_validK4 (fun _ _ _ h1 hnb ha => hnb (h1 ha))
  | ax5 A => exact hasInv_of_validK4 (fun _ _ _ ha hna => hna ha)
  | ax6 A => exact hasInv_of_validK4 (fun _ _ _ hnna => Classical.byContradiction hnna)
  | @mp A B _ _ ihA ihAB =>
    rcases ihA with ⟨δ₁, h1, h1s⟩
    rcases ihAB with ⟨δ₂, h2, h2s⟩
    refine ⟨fOr δ₁ δ₂, ?_, ?_⟩
    · intro M hT w hnb
      rw [sat_fOr]
      by_cases ha : Sat M w A
      · right
        exact h2 M hT w (fun hab => hnb (hab ha))
      · left
        exact h1 M hT w ha
    · intro M hT w hor
      rw [sat_fOr] at hor
      rw [sat_fDia]
      rcases hor with hd1 | hd2
      · obtain ⟨u, hru, hu⟩ := (sat_fDia M w δ₁).mp (h1s M hT w hd1)
        exact ⟨u, hru, (sat_fOr M u δ₁ δ₂).mpr (Or.inl hu)⟩
      · obtain ⟨u, hru, hu⟩ := (sat_fDia M w δ₂).mp (h2s M hT w hd2)
        exact ⟨u, hru, (sat_fOr M u δ₁ δ₂).mpr (Or.inr hu)⟩
  | topIntro A => exact hasInv_of_validK4 (fun _ _ _ _ => trivial)
  | botElim B => exact hasInv_of_validK4 (fun _ _ _ hb => False.elim hb)
  | bigAndElim X n => exact hasInv_of_validK4 (fun _ _ _ h => h n)
  | bigOrIntro X n => exact hasInv_of_validK4 (fun _ _ _ h => ⟨n, h⟩)
  | bigAndIntro A X _ ih =>
    let δ : Nat → Formula := fun n => Classical.choose (ih n)
    have hδ1 : ∀ n, ValidK4 (.imp (.neg (.imp A (X n))) (δ n)) :=
      fun n => (Classical.choose_spec (ih n)).1
    have hδ2 : ∀ n, ValidK4 (.imp (δ n) (fDia (δ n))) :=
      fun n => (Classical.choose_spec (ih n)).2
    refine ⟨.bigOr δ, ?_, ?_⟩
    · intro M hT w hnot
      change ∃ n, Sat M w (δ n)
      by_contra hall
      apply hnot
      intro ha n
      by_contra hnx
      exact hall ⟨n, hδ1 n M hT w (fun hax => hnx (hax ha))⟩
    · intro M hT w ⟨n, hdn⟩
      rw [sat_fDia]
      obtain ⟨u, hru, hu⟩ := (sat_fDia M w (δ n)).mp (hδ2 n M hT w hdn)
      exact ⟨u, hru, ⟨n, hu⟩⟩
  | bigOrElim X B _ ih =>
    let δ : Nat → Formula := fun n => Classical.choose (ih n)
    have hδ1 : ∀ n, ValidK4 (.imp (.neg (.imp (X n) B)) (δ n)) :=
      fun n => (Classical.choose_spec (ih n)).1
    have hδ2 : ∀ n, ValidK4 (.imp (δ n) (fDia (δ n))) :=
      fun n => (Classical.choose_spec (ih n)).2
    refine ⟨.bigOr δ, ?_, ?_⟩
    · intro M hT w hnot
      change ∃ n, Sat M w (δ n)
      by_contra hall
      apply hnot
      intro ⟨n, hxn⟩
      by_contra hnb
      exact hall ⟨n, hδ1 n M hT w (fun hxb => hnb (hxb hxn))⟩
    · intro M hT w ⟨n, hdn⟩
      rw [sat_fDia]
      obtain ⟨u, hru, hu⟩ := (sat_fDia M w (δ n)).mp (hδ2 n M hT w hdn)
      exact ⟨u, hru, ⟨n, hu⟩⟩
  | nec _ ih =>
    rcases ih with ⟨δ, h1, h2⟩
    refine ⟨fDia δ, ?_, ?_⟩
    · intro M hT w hnot
      rw [sat_fDia]
      by_contra hall
      apply hnot
      intro u hru
      by_contra hna
      exact hall ⟨u, hru, h1 M hT u hna⟩
    · intro M hT w hdia
      rw [sat_fDia] at hdia ⊢
      rcases hdia with ⟨u, hru, hdu⟩
      exact ⟨u, hru, h2 M hT u hdu⟩
  | barcan X => exact hasInv_of_validK4 (fun _ _ _ h u hru n => h n u hru)
  | axK A B => exact hasInv_of_validK4 (fun _ _ _ hab ha u hru => hab u hru (ha u hru))
  | ax4Modal A => exact hasInv_of_validK4 (fun _ hT _ ha u hru v huv => ha v (hT _ _ _ hru huv))
  | loeb A =>
    let δ := fAnd (.box (.imp (.neg A) (fDia (.neg A)))) (fDia (.neg A))
    refine ⟨δ, ?_, ?_⟩
    · intro M _ w hnot
      rw [sat_fAnd]
      have hbox : Sat M w (.box (.imp (.box A) A)) := by
        by_contra hnb
        exact hnot (fun h => False.elim (hnb h))
      have hnbA : ¬ Sat M w (.box A) := fun hb => hnot (fun _ => hb)
      constructor
      · intro u hru hna
        rw [sat_fDia]
        by_contra hall
        exact hna (hbox u hru (fun v huv =>
          Classical.byContradiction (fun hnv => hall ⟨v, huv, hnv⟩)))
      · rw [sat_fDia]
        by_contra hall
        exact hnbA (fun u hru =>
          Classical.byContradiction (fun hnu => hall ⟨u, hru, hnu⟩))
    · intro M hT w hδ
      rw [sat_fAnd] at hδ
      rcases hδ with ⟨h1, h2⟩
      rw [sat_fDia] at h2 ⊢
      rcases h2 with ⟨u, hru, hna⟩
      refine ⟨u, hru, (sat_fAnd _ _ _ _).mpr ⟨?_, h1 u hru hna⟩⟩
      intro v huv
      exact h1 v (hT w u v hru huv)

theorem no_inv_in_cwf {δ : Formula} (hstep : ValidK4 (.imp δ (fDia δ)))
    (M : KripkeModel) (hT : ∀ x y z, M.R x y → M.R y z → M.R x z)
    (hWF : WellFounded (fun y x : M.W => M.R x y)) :
    ∀ w : M.W, ¬ Sat M w δ := by
  intro w
  refine hWF.induction (C := fun w => ¬ Sat M w δ) w ?_
  intro x ih hx
  obtain ⟨u, hxu, hu⟩ := (sat_fDia M x δ).mp (hstep M hT x hx)
  exact ih u hxu hu

/-!
### Part 3: Cantor Space, Finite Boolean Expressions, and Positive Borel Trees
-/

abbrev Cantor := Nat → Bool

def interleave (e₀ e₁ : Cantor) : Cantor :=
  fun i => if i % 2 = 0 then e₀ (i / 2) else e₁ (i / 2)

def halfBit (half : Bool) (i : Nat) : Nat :=
  if half then 2 * i + 1 else 2 * i

theorem interleave_halfBit_false (e₀ e₁ : Cantor) (i : Nat) :
    interleave e₀ e₁ (halfBit false i) = e₀ i := by
  simp [interleave, halfBit]

theorem interleave_halfBit_true (e₀ e₁ : Cantor) (i : Nat) :
    interleave e₀ e₁ (halfBit true i) = e₁ i := by
  have hm : (2 * i + 1) % 2 = 1 := by omega
  have hd : (2 * i + 1) / 2 = i := by omega
  simp [interleave, halfBit, hm, hd]

inductive BoolExpr where
  | btrue
  | bfalse
  | var (k : Nat)
  | bnot (a : BoolExpr)
  | band (a b : BoolExpr)
  | bor (a b : BoolExpr)

def BoolExpr.eval (e : Cantor) : BoolExpr → Prop
  | .btrue => True
  | .bfalse => False
  | .var k => e k = true
  | .bnot a => ¬ a.eval e
  | .band a b => a.eval e ∧ b.eval e
  | .bor a b => a.eval e ∨ b.eval e

def BoolExpr.bigAndFin : Nat → (Nat → BoolExpr) → BoolExpr
  | 0, _ => .btrue
  | m + 1, f => .band (bigAndFin m f) (f m)

theorem BoolExpr.eval_bigAndFin (e : Cantor) (m : Nat) (f : Nat → BoolExpr) :
    (BoolExpr.bigAndFin m f).eval e ↔ ∀ j < m, (f j).eval e := by
  induction m with
  | zero => simp [BoolExpr.bigAndFin, BoolExpr.eval]
  | succ m ih =>
    simp only [BoolExpr.bigAndFin, BoolExpr.eval, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      by_cases heq : j = m
      · subst heq; exact h2
      · exact h1 j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega), h m (by omega)⟩

inductive BTree where
  | btrue
  | bfalse
  | bitPos (k : Nat)
  | bitNeg (k : Nat)
  | bAnd (f : Nat → BTree)
  | bOr (f : Nat → BTree)

def BTree.eval (e : Cantor) : BTree → Prop
  | .btrue => True
  | .bfalse => False
  | .bitPos k => e k = true
  | .bitNeg k => e k = false
  | .bAnd f => ∀ n, (f n).eval e
  | .bOr f => ∃ n, (f n).eval e

def BTree.bAnd2 (a b : BTree) : BTree :=
  .bAnd (fun n => if n = 0 then a else b)

def BTree.bOr2 (a b : BTree) : BTree :=
  .bOr (fun n => if n = 0 then a else b)

theorem BTree.eval_bAnd2 (e : Cantor) (a b : BTree) :
    (BTree.bAnd2 a b).eval e ↔ a.eval e ∧ b.eval e := by
  constructor
  · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨ha, hb⟩ n
    by_cases hn : n = 0
    · simpa [hn] using ha
    · simpa [hn] using hb

theorem BTree.eval_bOr2 (e : Cantor) (a b : BTree) :
    (BTree.bOr2 a b).eval e ↔ a.eval e ∨ b.eval e := by
  constructor
  · rintro ⟨n, hn⟩
    by_cases h0 : n = 0
    · left; simpa [h0] using hn
    · right; simpa [h0] using hn
  · rintro (ha | hb)
    · exact ⟨0, by simpa using ha⟩
    · exact ⟨1, by simpa using hb⟩

def BoolExpr.toBTree : BoolExpr → BTree × BTree
  | .btrue => (.btrue, .bfalse)
  | .bfalse => (.bfalse, .btrue)
  | .var k => (.bitPos k, .bitNeg k)
  | .bnot a =>
    let p := a.toBTree
    (p.2, p.1)
  | .band a b =>
    let pa := a.toBTree
    let pb := b.toBTree
    (.bAnd2 pa.1 pb.1, .bOr2 pa.2 pb.2)
  | .bor a b =>
    let pa := a.toBTree
    let pb := b.toBTree
    (.bOr2 pa.1 pb.1, .bAnd2 pa.2 pb.2)

theorem BoolExpr.eval_toBTree (e : Cantor) (x : BoolExpr) :
    (x.toBTree.1.eval e ↔ x.eval e) ∧ (x.toBTree.2.eval e ↔ ¬ x.eval e) := by
  induction x with
  | btrue => simp [toBTree, BTree.eval, BoolExpr.eval]
  | bfalse => simp [toBTree, BTree.eval, BoolExpr.eval]
  | var k =>
    constructor
    · rfl
    · simp only [toBTree, BTree.eval, BoolExpr.eval]
      cases e k <;> simp
  | bnot a ih =>
    simp only [toBTree, BoolExpr.eval]
    exact ⟨ih.2, by rw [ih.1]; exact not_not.symm⟩
  | band a b iha ihb =>
    simp only [toBTree, BTree.eval_bAnd2, BTree.eval_bOr2, BoolExpr.eval]
    rw [iha.1, ihb.1, iha.2, ihb.2]
    exact ⟨Iff.rfl, not_and_or.symm⟩
  | bor a b iha ihb =>
    simp only [toBTree, BTree.eval_bAnd2, BTree.eval_bOr2, BoolExpr.eval]
    rw [iha.1, ihb.1, iha.2, ihb.2]
    exact ⟨Iff.rfl, not_or.symm⟩

/-!
### Part 4: Encoding `BTree` into `Cantor` and Open Game Trees `S_half(e)`
-/

def lastOrZero : List Nat → Nat
  | [] => 0
  | [x] => x
  | _ :: xs => lastOrZero xs

theorem lastOrZero_append_singleton (u : List Nat) (a : Nat) :
    lastOrZero (u ++ [a]) = a := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih

inductive NodeTag where
  | tagAnd
  | tagOr
  | tagTrue
  | tagFalse
  | tagTestPos
  | tagTestNeg
  deriving DecidableEq

def tagBits : NodeTag → Bool × Bool × Bool
  | .tagAnd => (false, false, false)
  | .tagOr => (false, false, true)
  | .tagTrue => (false, true, false)
  | .tagFalse => (false, true, true)
  | .tagTestPos => (true, false, false)
  | .tagTestNeg => (true, false, true)

inductive SubState where
  | tree (t : BTree)
  | leafPos
  | leafNeg
  | leafFalse

def subState (t : BTree) : List Nat → SubState
  | [] => .tree t
  | n :: rest =>
    match t with
    | .bAnd f => subState (f n) rest
    | .bOr f => subState (f n) rest
    | .bitPos k =>
      match rest with
      | [] => if n = k then .leafPos else .leafFalse
      | _ => .leafFalse
    | .bitNeg k =>
      match rest with
      | [] => if n = k then .leafNeg else .leafFalse
      | _ => .leafFalse
    | .btrue => .leafFalse
    | .bfalse => .leafFalse

def stateTag : SubState → NodeTag
  | .tree .btrue => .tagTrue
  | .tree .bfalse => .tagFalse
  | .tree (.bitPos _) => .tagOr
  | .tree (.bitNeg _) => .tagOr
  | .tree (.bAnd _) => .tagAnd
  | .tree (.bOr _) => .tagOr
  | .leafPos => .tagTestPos
  | .leafNeg => .tagTestNeg
  | .leafFalse => .tagFalse

def codeOf (t : BTree) : Cantor :=
  fun i =>
    let u := decList (i / 3)
    let bits := tagBits (stateTag (subState t u))
    if i % 3 = 0 then bits.1
    else if i % 3 = 1 then bits.2.1
    else bits.2.2

theorem codeOf_bits (t : BTree) (u : List Nat) :
    (codeOf t (3 * encList u), codeOf t (3 * encList u + 1), codeOf t (3 * encList u + 2)) =
      tagBits (stateTag (subState t u)) := by
  have h0 : (3 * encList u) / 3 = encList u := by omega
  have h1 : (3 * encList u + 1) / 3 = encList u := by omega
  have h2 : (3 * encList u + 2) / 3 = encList u := by omega
  have m0 : (3 * encList u) % 3 = 0 := by omega
  have m1 : (3 * encList u + 1) % 3 = 1 := by omega
  have m2 : (3 * encList u + 2) % 3 = 2 := by omega
  simp [codeOf, h0, h1, h2, m0, m1, m2, decList_encList]

def bitMatch (k : Nat) (val : Bool) : BoolExpr :=
  if val then .var k else .bnot (.var k)

def tagExpr (half : Bool) (u : List Nat) (tag : NodeTag) : BoolExpr :=
  let b := tagBits tag
  let i0 := halfBit half (3 * encList u)
  let i1 := halfBit half (3 * encList u + 1)
  let i2 := halfBit half (3 * encList u + 2)
  .band (bitMatch i0 b.1) (.band (bitMatch i1 b.2.1) (bitMatch i2 b.2.2))

def isAndExpr (half : Bool) (u : List Nat) : BoolExpr := tagExpr half u .tagAnd
def isOrExpr (half : Bool) (u : List Nat) : BoolExpr := tagExpr half u .tagOr

def isTrueLeafExpr (half : Bool) (u : List Nat) : BoolExpr :=
  .bor (tagExpr half u .tagTrue)
    (.bor (.band (tagExpr half u .tagTestPos) (.var (lastOrZero u)))
          (.band (tagExpr half u .tagTestNeg) (.bnot (.var (lastOrZero u)))))

theorem eval_bitMatch (e : Cantor) (k : Nat) (v : Bool) :
    (bitMatch k v).eval e ↔ e k = v := by
  cases v <;> simp [bitMatch, BoolExpr.eval]

theorem eval_tagExpr (e : Cantor) (half : Bool) (u : List Nat) (tag : NodeTag) :
    (tagExpr half u tag).eval e ↔
      (e (halfBit half (3 * encList u)),
       e (halfBit half (3 * encList u + 1)),
       e (halfBit half (3 * encList u + 2))) = tagBits tag := by
  simp only [tagExpr, BoolExpr.eval, eval_bitMatch]
  cases tagBits tag with
  | mk b0 rest =>
    cases rest with
    | mk b1 b2 => simp

theorem eval_tagExpr_codeOf (t₀ t₁ : BTree) (half : Bool) (u : List Nat) (tag : NodeTag) :
    (tagExpr half u tag).eval (interleave (codeOf t₀) (codeOf t₁)) ↔
      stateTag (subState (if half then t₁ else t₀) u) = tag := by
  rw [eval_tagExpr]
  cases half
  · simp only [interleave_halfBit_false, Bool.false_eq_true, ↓reduceIte, codeOf_bits]
    cases stateTag (subState t₀ u) <;> cases tag <;> decide
  · simp only [interleave_halfBit_true, ↓reduceIte, codeOf_bits]
    cases stateTag (subState t₁ u) <;> cases tag <;> decide

def reachedGExprAux (half : Bool) (w : List Nat) : List Nat → BoolExpr
  | [] => .btrue
  | a :: prev_rev =>
    let prev := prev_rev.reverse
    let idx := encList prev
    if idx < w.length then
      .band (reachedGExprAux half w prev_rev)
        (.bor (isOrExpr half prev)
          (.band (isAndExpr half prev) (if w.getD idx 0 = a then .btrue else .bfalse)))
    else .bfalse

def reachedGExpr (half : Bool) (w u : List Nat) : BoolExpr :=
  reachedGExprAux half w u.reverse

theorem reachedGExpr_nil (half : Bool) (w : List Nat) :
    reachedGExpr half w [] = .btrue := rfl

theorem reachedGExpr_append (half : Bool) (w prev : List Nat) (a : Nat) :
    reachedGExpr half w (prev ++ [a]) =
      if encList prev < w.length then
        .band (reachedGExpr half w prev)
          (.bor (isOrExpr half prev)
            (.band (isAndExpr half prev) (if w.getD (encList prev) 0 = a then .btrue else .bfalse)))
      else .bfalse := by
  simp [reachedGExpr, reachedGExprAux]

def memSExpr (half : Bool) (w : List Nat) : BoolExpr :=
  BoolExpr.bigAndFin w.length fun j =>
    .bor (.bnot (reachedGExpr half w (decList j))) (.bnot (isTrueLeafExpr half (decList j)))

theorem eval_memSExpr (e : Cantor) (half : Bool) (w : List Nat) :
    (memSExpr half w).eval e ↔
      ∀ j < w.length, (reachedGExpr half w (decList j)).eval e →
        ¬ (isTrueLeafExpr half (decList j)).eval e := by
  simp only [memSExpr, BoolExpr.eval_bigAndFin, BoolExpr.eval]
  constructor
  · intro h j hj hr ht
    rcases h j hj with hnr | hnt
    · exact hnr hr
    · exact hnt ht
  · intro h j hj
    by_cases hr : (reachedGExpr half w (decList j)).eval e
    · right; exact h j hj hr
    · left; exact hr

theorem getD_of_prefix {w₁ w₂ : List Nat} (hp : w₁ <+: w₂) {i : Nat} (hi : i < w₁.length) :
    w₁.getD i 0 = w₂.getD i 0 := by
  rcases hp with ⟨tail, rfl⟩
  simp [List.getD, List.getElem?_append_left hi]

theorem reachedGExpr_prefix_congr (e : Cantor) (half : Bool) {w₁ w₂ : List Nat}
    (hp : w₁ <+: w₂) (u : List Nat) (hu : encList u < w₁.length) :
    (reachedGExpr half w₁ u).eval e ↔ (reachedGExpr half w₂ u).eval e := by
  induction u using listRevRecOn with
  | nil => simp [reachedGExpr_nil, BoolExpr.eval]
  | snoc prev a ih =>
    have hprev : encList prev < w₁.length :=
      Nat.lt_trans (encList_lt_append_singleton prev a) hu
    have hlen : w₁.length ≤ w₂.length := List.IsPrefix.length_le hp
    have hprev2 : encList prev < w₂.length := Nat.lt_of_lt_of_le hprev hlen
    rw [reachedGExpr_append, reachedGExpr_append]
    simp only [hprev, hprev2, ↓reduceIte, BoolExpr.eval]
    rw [ih hprev, getD_of_prefix hp hprev]

def prefixSeq (f : Nat → Nat) (k : Nat) : List Nat :=
  (List.range k).map f

theorem prefixSeq_zero (f : Nat → Nat) : prefixSeq f 0 = [] := rfl

theorem prefixSeq_succ (f : Nat → Nat) (k : Nat) :
    prefixSeq f (k + 1) = prefixSeq f k ++ [f k] := by
  simp [prefixSeq, List.range_succ]

theorem prefixSeq_length (f : Nat → Nat) (k : Nat) : (prefixSeq f k).length = k := by
  simp [prefixSeq]

theorem prefixSeq_getD (f : Nat → Nat) {i k : Nat} (hi : i < k) :
    (prefixSeq f k).getD i 0 = f i := by
  simp [prefixSeq, List.getD, hi]

def HasBranch (T : List Nat → Prop) : Prop :=
  ∃ f : Nat → Nat, ∀ k, T (prefixSeq f k)

/-!
### Part 5: Connecting `BTree.eval` and `HasBranch (memSExpr)`
-/

def reachedGInfAux (e : Cantor) (half : Bool) (f : Nat → Nat) : List Nat → Prop
  | [] => True
  | a :: prev_rev =>
    let prev := prev_rev.reverse
    reachedGInfAux e half f prev_rev ∧
      ((isOrExpr half prev).eval e ∨ ((isAndExpr half prev).eval e ∧ f (encList prev) = a))

def reachedGInf (e : Cantor) (half : Bool) (f : Nat → Nat) (u : List Nat) : Prop :=
  reachedGInfAux e half f u.reverse

theorem reachedGInf_nil (e : Cantor) (half : Bool) (f : Nat → Nat) :
    reachedGInf e half f [] := trivial

theorem reachedGInf_append (e : Cantor) (half : Bool) (f : Nat → Nat) (prev : List Nat) (a : Nat) :
    reachedGInf e half f (prev ++ [a]) ↔
      reachedGInf e half f prev ∧
        ((isOrExpr half prev).eval e ∨ ((isAndExpr half prev).eval e ∧ f (encList prev) = a)) := by
  simp [reachedGInf, reachedGInfAux]

theorem reachedGInf_iff_fin (e : Cantor) (half : Bool) (f : Nat → Nat) (u : List Nat)
    {k : Nat} (hk : encList u < k) :
    reachedGInf e half f u ↔ (reachedGExpr half (prefixSeq f k) u).eval e := by
  induction u using listRevRecOn with
  | nil => simp [reachedGInf_nil, reachedGExpr_nil, BoolExpr.eval]
  | snoc prev a ih =>
    have hprev : encList prev < k := Nat.lt_trans (encList_lt_append_singleton prev a) hk
    rw [reachedGInf_append, reachedGExpr_append]
    simp only [prefixSeq_length, hprev, ↓reduceIte, BoolExpr.eval, prefixSeq_getD f hprev]
    rw [ih hprev]
    by_cases hfa : f (encList prev) = a
    · simp [hfa, BoolExpr.eval]
    · simp [hfa, BoolExpr.eval]

theorem subState_append (t : BTree) (u : List Nat) (a : Nat) :
    subState t (u ++ [a]) =
      match subState t u with
      | .tree (.bAnd f) => .tree (f a)
      | .tree (.bOr f) => .tree (f a)
      | .tree (.bitPos k) => if a = k then .leafPos else .leafFalse
      | .tree (.bitNeg k) => if a = k then .leafNeg else .leafFalse
      | _ => .leafFalse := by
  induction u generalizing t with
  | nil =>
    cases t <;> simp [subState]
  | cons x xs ih =>
    cases t with
    | bAnd f => simpa [subState] using ih (f x)
    | bOr f => simpa [subState] using ih (f x)
    | bitPos k =>
      cases xs with
      | nil => by_cases hxk : x = k <;> simp [subState, hxk]
      | cons _ _ => simp [subState]
    | bitNeg k =>
      cases xs with
      | nil => by_cases hxk : x = k <;> simp [subState, hxk]
      | cons _ _ => simp [subState]
    | btrue => simp [subState]
    | bfalse => simp [subState]

theorem no_branch_of_eval_true (t₀ t₁ : BTree) (half : Bool)
    (heval : (if half then t₁ else t₀).eval (interleave (codeOf t₀) (codeOf t₁))) :
    ¬ HasBranch (fun w => (memSExpr half w).eval (interleave (codeOf t₀) (codeOf t₁))) := by
  let e := interleave (codeOf t₀) (codeOf t₁)
  let T := if half then t₁ else t₀
  rintro ⟨f, hf⟩
  have hstep : ∀ (t : BTree) (u : List Nat),
      subState T u = .tree t → t.eval e → reachedGInf e half f u → False := by
    intro t
    induction t with
    | btrue =>
      intro u hsub _ hr
      have hk : (memSExpr half (prefixSeq f (encList u + 1))).eval e := hf (encList u + 1)
      rw [eval_memSExpr] at hk
      have hr' := (reachedGInf_iff_fin e half f u (Nat.lt_succ_self _)).mp hr
      apply hk (encList u) (by rw [prefixSeq_length]; omega)
      · simpa [decList_encList] using hr'
      · rw [decList_encList]
        simp only [isTrueLeafExpr, BoolExpr.eval]
        left
        change (tagExpr half u .tagTrue).eval (interleave (codeOf t₀) (codeOf t₁))
        rw [eval_tagExpr_codeOf]
        change stateTag (subState T u) = .tagTrue
        rw [hsub]; rfl
    | bfalse =>
      intro _ _ h _; exact h
    | bitPos k =>
      intro u hsub hek hr
      have hOr : (isOrExpr half u).eval e := by
        change (tagExpr half u .tagOr).eval (interleave (codeOf t₀) (codeOf t₁))
        rw [eval_tagExpr_codeOf]
        change stateTag (subState T u) = .tagOr
        rw [hsub]; rfl
      have hrk : reachedGInf e half f (u ++ [k]) :=
        (reachedGInf_append e half f u k).mpr ⟨hr, Or.inl hOr⟩
      have hsubk : subState T (u ++ [k]) = .leafPos := by
        rw [subState_append, hsub]; simp
      have hk : (memSExpr half (prefixSeq f (encList (u ++ [k]) + 1))).eval e :=
        hf (encList (u ++ [k]) + 1)
      rw [eval_memSExpr] at hk
      have hr' := (reachedGInf_iff_fin e half f (u ++ [k]) (Nat.lt_succ_self _)).mp hrk
      apply hk (encList (u ++ [k])) (by rw [prefixSeq_length]; omega)
      · simpa [decList_encList] using hr'
      · rw [decList_encList]
        simp only [isTrueLeafExpr, BoolExpr.eval]
        right; left
        refine ⟨?_, ?_⟩
        · change (tagExpr half (u ++ [k]) .tagTestPos).eval (interleave (codeOf t₀) (codeOf t₁))
          rw [eval_tagExpr_codeOf]
          change stateTag (subState T (u ++ [k])) = .tagTestPos
          rw [hsubk]; rfl
        · rw [lastOrZero_append_singleton]; exact hek
    | bitNeg k =>
      intro u hsub hek hr
      have hOr : (isOrExpr half u).eval e := by
        change (tagExpr half u .tagOr).eval (interleave (codeOf t₀) (codeOf t₁))
        rw [eval_tagExpr_codeOf]
        change stateTag (subState T u) = .tagOr
        rw [hsub]; rfl
      have hrk : reachedGInf e half f (u ++ [k]) :=
        (reachedGInf_append e half f u k).mpr ⟨hr, Or.inl hOr⟩
      have hsubk : subState T (u ++ [k]) = .leafNeg := by
        rw [subState_append, hsub]; simp
      have hk : (memSExpr half (prefixSeq f (encList (u ++ [k]) + 1))).eval e :=
        hf (encList (u ++ [k]) + 1)
      rw [eval_memSExpr] at hk
      have hr' := (reachedGInf_iff_fin e half f (u ++ [k]) (Nat.lt_succ_self _)).mp hrk
      apply hk (encList (u ++ [k])) (by rw [prefixSeq_length]; omega)
      · simpa [decList_encList] using hr'
      · rw [decList_encList]
        simp only [isTrueLeafExpr, BoolExpr.eval]
        right; right
        refine ⟨?_, ?_⟩
        · change (tagExpr half (u ++ [k]) .tagTestNeg).eval (interleave (codeOf t₀) (codeOf t₁))
          rw [eval_tagExpr_codeOf]
          change stateTag (subState T (u ++ [k])) = .tagTestNeg
          rw [hsubk]; rfl
        · rw [lastOrZero_append_singleton]
          intro ht
          have hf0 : e k = false := hek
          rw [hf0] at ht; cases ht
    | bAnd g ih =>
      intro u hsub hall hr
      have hAnd : (isAndExpr half u).eval e := by
        change (tagExpr half u .tagAnd).eval (interleave (codeOf t₀) (codeOf t₁))
        rw [eval_tagExpr_codeOf]
        change stateTag (subState T u) = .tagAnd
        rw [hsub]; rfl
      let n := f (encList u)
      have hrn : reachedGInf e half f (u ++ [n]) :=
        (reachedGInf_append e half f u n).mpr ⟨hr, Or.inr ⟨hAnd, rfl⟩⟩
      have hsubn : subState T (u ++ [n]) = .tree (g n) := by
        rw [subState_append, hsub]
      exact ih n (u ++ [n]) hsubn (hall n) hrn
    | bOr g ih =>
      intro u hsub ⟨n, hn⟩ hr
      have hOr : (isOrExpr half u).eval e := by
        change (tagExpr half u .tagOr).eval (interleave (codeOf t₀) (codeOf t₁))
        rw [eval_tagExpr_codeOf]
        change stateTag (subState T u) = .tagOr
        rw [hsub]; rfl
      have hrn : reachedGInf e half f (u ++ [n]) :=
        (reachedGInf_append e half f u n).mpr ⟨hr, Or.inl hOr⟩
      have hsubn : subState T (u ++ [n]) = .tree (g n) := by
        rw [subState_append, hsub]
      exact ih n (u ++ [n]) hsubn hn hrn
  exact hstep T [] (by simp [subState]) heval (reachedGInf_nil e half f)

theorem has_branch_of_eval_false (t₀ t₁ : BTree) (half : Bool)
    (hneval : ¬ (if half then t₁ else t₀).eval (interleave (codeOf t₀) (codeOf t₁))) :
    HasBranch (fun w => (memSExpr half w).eval (interleave (codeOf t₀) (codeOf t₁))) := by
  classical
  let e := interleave (codeOf t₀) (codeOf t₁)
  let T := if half then t₁ else t₀
  let f : Nat → Nat := fun idx =>
    match subState T (decList idx) with
    | .tree (.bAnd g) =>
      if h : ∃ n, ¬ (g n).eval e then Classical.choose h else 0
    | _ => 0
  refine ⟨f, ?_⟩
  have hinv : ∀ u : List Nat, reachedGInf e half f u →
      match subState T u with
      | .tree t => ¬ t.eval e
      | .leafPos => e (lastOrZero u) = false
      | .leafNeg => e (lastOrZero u) = true
      | .leafFalse => True := by
    intro u
    induction u using listRevRecOn with
    | nil =>
      intro _
      simpa [subState] using hneval
    | snoc prev a ih =>
      intro hr
      rw [reachedGInf_append] at hr
      rcases hr with ⟨hrp, hstep⟩
      have ihp := ih hrp
      rw [subState_append]
      cases hsub : subState T prev with
      | leafPos => trivial
      | leafNeg => trivial
      | leafFalse => trivial
      | tree t =>
        rw [hsub] at ihp
        cases t with
        | btrue => exact False.elim (ihp trivial)
        | bfalse => trivial
        | bitPos k =>
          by_cases hak : a = k
          · subst hak
            simp only [↓reduceIte]
            rw [lastOrZero_append_singleton]
            simp only [BTree.eval] at ihp
            cases hk : e a
            · rfl
            · exact False.elim (ihp hk)
          · simp [hak]
        | bitNeg k =>
          by_cases hak : a = k
          · subst hak
            simp only [↓reduceIte]
            rw [lastOrZero_append_singleton]
            simp only [BTree.eval] at ihp
            cases hk : e a
            · exact False.elim (ihp hk)
            · rfl
          · simp [hak]
        | bOr g =>
          intro hga
          exact ihp ⟨a, hga⟩
        | bAnd g =>
          rcases hstep with hOr | ⟨_, hfa⟩
          · change (tagExpr half prev .tagOr).eval (interleave (codeOf t₀) (codeOf t₁)) at hOr
            rw [eval_tagExpr_codeOf] at hOr
            change stateTag (subState T prev) = .tagOr at hOr
            rw [hsub] at hOr
            cases hOr
          · have hex : ∃ n, ¬ (g n).eval e := by
              by_contra hall
              exact ihp (fun n => Classical.byContradiction (fun hng => hall ⟨n, hng⟩))
            have hfval : f (encList prev) = Classical.choose hex := by
              simp [f, decList_encList, hsub, hex]
            rw [hfval] at hfa
            rw [← hfa]
            exact Classical.choose_spec hex
  intro k
  rw [eval_memSExpr]
  intro j hj hrfin ht
  have henc : encList (decList j) < k := by
    rw [encList_decList]; simpa [prefixSeq_length] using hj
  have hrinf : reachedGInf e half f (decList j) :=
    (reachedGInf_iff_fin e half f (decList j) henc).mpr hrfin
  have hi := hinv (decList j) hrinf
  simp only [isTrueLeafExpr, BoolExpr.eval] at ht
  rcases ht with hT | ⟨hP, hval⟩ | ⟨hN, hval⟩
  · change (tagExpr half (decList j) .tagTrue).eval (interleave (codeOf t₀) (codeOf t₁)) at hT
    rw [eval_tagExpr_codeOf] at hT
    change stateTag (subState T (decList j)) = .tagTrue at hT
    cases hsub : subState T (decList j) with
    | tree t =>
      rw [hsub] at hi hT
      cases t <;> simp [stateTag] at hT
      exact hi trivial
    | leafPos => rw [hsub] at hT; cases hT
    | leafNeg => rw [hsub] at hT; cases hT
    | leafFalse => rw [hsub] at hT; cases hT
  · change (tagExpr half (decList j) .tagTestPos).eval (interleave (codeOf t₀) (codeOf t₁)) at hP
    rw [eval_tagExpr_codeOf] at hP
    change stateTag (subState T (decList j)) = .tagTestPos at hP
    cases hsub : subState T (decList j) with
    | tree t => rw [hsub] at hP; cases t <;> simp [stateTag] at hP
    | leafPos =>
      rw [hsub] at hi
      change e (lastOrZero (decList j)) = true at hval
      rw [hi] at hval; cases hval
    | leafNeg => rw [hsub] at hP; cases hP
    | leafFalse => rw [hsub] at hP; cases hP
  · change (tagExpr half (decList j) .tagTestNeg).eval (interleave (codeOf t₀) (codeOf t₁)) at hN
    rw [eval_tagExpr_codeOf] at hN
    change stateTag (subState T (decList j)) = .tagTestNeg at hN
    cases hsub : subState T (decList j) with
    | tree t => rw [hsub] at hN; cases t <;> simp [stateTag] at hN
    | leafPos => rw [hsub] at hN; cases hN
    | leafNeg =>
      rw [hsub] at hi
      exact hval hi
    | leafFalse => rw [hsub] at hN; cases hN

/-!
### Part 6: Comparison Games and Disjoint Trees `T₀(e)` and `T₁(e)`
-/

def reached0ExprAux (s : List Nat) : List Nat → List Nat → BoolExpr
  | [], [] => .btrue
  | a :: u_rev, b :: v_rev =>
    let u := u_rev.reverse
    let v := v_rev.reverse
    let idx := encPos u v
    if idx < s.length ∧ s.getD idx 0 = a then
      .band (reached0ExprAux s u_rev v_rev)
        (.band (memSExpr false (u ++ [a])) (memSExpr true (v ++ [b])))
    else .bfalse
  | _, _ => .bfalse

def reached0Expr (s u v : List Nat) : BoolExpr :=
  reached0ExprAux s u.reverse v.reverse

def memT0Expr (s : List Nat) : BoolExpr :=
  BoolExpr.bigAndFin s.length fun idx =>
    let p := decPos idx
    .bor (.bnot (reached0Expr s p.1 p.2)) (memSExpr false (p.1 ++ [s.getD idx 0]))

def reached1ExprAux (s : List Nat) : List Nat → List Nat → BoolExpr
  | [], [a₀] => memSExpr false [a₀]
  | b :: v_rev, a :: u_rev =>
    if u_rev = [] then .bfalse
    else
      let v := v_rev.reverse
      let u := u_rev.reverse
      let idx := encPos v u
      if idx < s.length ∧ s.getD idx 0 = b then
        .band (reached1ExprAux s v_rev u_rev)
          (.band (memSExpr true (v ++ [b])) (memSExpr false (u ++ [a])))
      else .bfalse
  | _, _ => .bfalse

def reached1Expr (s v u : List Nat) : BoolExpr :=
  reached1ExprAux s v.reverse u.reverse

def memT1Expr (s : List Nat) : BoolExpr :=
  BoolExpr.bigAndFin s.length fun idx =>
    let p := decPos idx
    .bor (.bnot (reached1Expr s p.1 p.2)) (memSExpr true (p.1 ++ [s.getD idx 0]))

def memTExpr (b : Bool) (s : List Nat) : BoolExpr :=
  if b then memT1Expr s else memT0Expr s

theorem eval_memTExpr_nil (e : Cantor) (b : Bool) : (memTExpr b []).eval e := by
  cases b <;> simp [memTExpr, memT0Expr, memT1Expr, BoolExpr.bigAndFin, BoolExpr.eval]

theorem reached0Expr_prefix_congr (e : Cantor) {s₁ s₂ : List Nat} (hp : s₁ <+: s₂) :
    ∀ (u v : List Nat), encPos u v < s₁.length →
      ((reached0Expr s₁ u v).eval e ↔ (reached0Expr s₂ u v).eval e) := by
  intro u
  induction u using listRevRecOn with
  | nil =>
    intro v _
    simp only [reached0Expr, List.reverse_nil]
    cases hv : v.reverse <;> rfl
  | snoc u' a ih =>
    intro v hlt
    induction v using listRevRecOn with
    | nil => simp [reached0Expr, reached0ExprAux]
    | snoc v' b _ =>
      have hprev : encPos u' v' < s₁.length :=
        Nat.lt_trans (encPos_lt_append_singleton u' v' a b) hlt
      have hlen : s₁.length ≤ s₂.length := List.IsPrefix.length_le hp
      have hprev2 : encPos u' v' < s₂.length := Nat.lt_of_lt_of_le hprev hlen
      have hget : s₁.getD (encPos u' v') 0 = s₂.getD (encPos u' v') 0 :=
        getD_of_prefix hp hprev
      simp only [reached0Expr, List.reverse_append, List.reverse_singleton,
        List.singleton_append, reached0ExprAux, List.reverse_reverse]
      rw [hget]
      by_cases hmatch : s₂.getD (encPos u' v') 0 = a
      · rw [ite_eq_left ⟨hprev, hmatch⟩, ite_eq_left ⟨hprev2, hmatch⟩]
        simp only [BoolExpr.eval]
        have ih' : (reached0ExprAux s₁ u'.reverse v'.reverse).eval e ↔
            (reached0ExprAux s₂ u'.reverse v'.reverse).eval e := ih v' hprev
        rw [ih']
      · rw [ite_eq_right (fun h => hmatch h.2), ite_eq_right (fun h => hmatch h.2)]

theorem reached1Expr_prefix_congr (e : Cantor) {s₁ s₂ : List Nat} (hp : s₁ <+: s₂) :
    ∀ (v u : List Nat), encPos v u < s₁.length →
      ((reached1Expr s₁ v u).eval e ↔ (reached1Expr s₂ v u).eval e) := by
  intro v
  induction v using listRevRecOn with
  | nil =>
    intro u _
    simp only [reached1Expr, List.reverse_nil]
    cases hu : u.reverse with
    | nil => rfl
    | cons a₀ rest =>
      cases rest <;> rfl
  | snoc v' b ih =>
    intro u hlt
    induction u using listRevRecOn with
    | nil => simp [reached1Expr, reached1ExprAux]
    | snoc u' a _ =>
      have hprev : encPos v' u' < s₁.length :=
        Nat.lt_trans (encPos_lt_append_singleton v' u' b a) hlt
      have hlen : s₁.length ≤ s₂.length := List.IsPrefix.length_le hp
      have hprev2 : encPos v' u' < s₂.length := Nat.lt_of_lt_of_le hprev hlen
      have hget : s₁.getD (encPos v' u') 0 = s₂.getD (encPos v' u') 0 :=
        getD_of_prefix hp hprev
      simp only [reached1Expr, List.reverse_append, List.reverse_singleton,
        List.singleton_append, reached1ExprAux, List.reverse_reverse]
      by_cases hu : u'.reverse = []
      · simp [hu]
      · simp only [hu, ↓reduceIte]
        rw [hget]
        by_cases hmatch : s₂.getD (encPos v' u') 0 = b
        · rw [ite_eq_left ⟨hprev, hmatch⟩, ite_eq_left ⟨hprev2, hmatch⟩]
          simp only [BoolExpr.eval]
          have ih' : (reached1ExprAux s₁ v'.reverse u'.reverse).eval e ↔
              (reached1ExprAux s₂ v'.reverse u'.reverse).eval e := ih u' hprev
          rw [ih']
        · rw [ite_eq_right (fun h => hmatch h.2), ite_eq_right (fun h => hmatch h.2)]

theorem memT_prefix_closed (e : Cantor) (b : Bool) {s₁ s₂ : List Nat}
    (hp : s₁ <+: s₂) (h2 : (memTExpr b s₂).eval e) : (memTExpr b s₁).eval e := by
  have hlen : s₁.length ≤ s₂.length := List.IsPrefix.length_le hp
  cases b
  · simp only [memTExpr, Bool.false_eq_true, ↓reduceIte, memT0Expr, BoolExpr.eval_bigAndFin,
      BoolExpr.eval] at h2 ⊢
    intro idx hidx
    have hidx2 : idx < s₂.length := Nat.lt_of_lt_of_le hidx hlen
    have henc : encPos (decPos idx).1 (decPos idx).2 < s₁.length := by
      rw [encPos_decPos]; exact hidx
    rw [reached0Expr_prefix_congr e hp _ _ henc, getD_of_prefix hp hidx]
    exact h2 idx hidx2
  · simp only [memTExpr, ↓reduceIte, memT1Expr, BoolExpr.eval_bigAndFin,
      BoolExpr.eval] at h2 ⊢
    intro idx hidx
    have hidx2 : idx < s₂.length := Nat.lt_of_lt_of_le hidx hlen
    have henc : encPos (decPos idx).1 (decPos idx).2 < s₁.length := by
      rw [encPos_decPos]; exact hidx
    rw [reached1Expr_prefix_congr e hp _ _ henc, getD_of_prefix hp hidx]
    exact h2 idx hidx2

/-- Winning positions for Player 0 in `Cmp_≤(A, B)` (strictly positive, zero nested inductives). -/
inductive Win0 (A B : List Nat → Prop) : List Nat → List Nat → Prop where
  | mk {u v : List Nat} (chooseB : Nat → Nat)
      (hB : ∀ a, A (u ++ [a]) → B (v ++ [chooseB a]))
      (hnext : ∀ a, A (u ++ [a]) → Win0 A B (u ++ [a]) (v ++ [chooseB a])) :
      Win0 A B u v

theorem win0_of_forall {A B : List Nat → Prop} {u v : List Nat}
    (h : ∀ a, A (u ++ [a]) → ∃ b, B (v ++ [b]) ∧ Win0 A B (u ++ [a]) (v ++ [b])) :
    Win0 A B u v := by
  classical
  let chooseB : Nat → Nat := fun a =>
    if ha : A (u ++ [a]) then Classical.choose (h a ha) else 0
  refine Win0.mk chooseB ?_ ?_
  · intro a ha
    have : chooseB a = Classical.choose (h a ha) := dite_eq_left ha
    rw [this]; exact (Classical.choose_spec (h a ha)).1
  · intro a ha
    have : chooseB a = Classical.choose (h a ha) := dite_eq_left ha
    rw [this]; exact (Classical.choose_spec (h a ha)).2

theorem win0_disjoint {A B : List Nat → Prop} :
    ∀ {u v : List Nat}, Win0 A B u v → ∀ a, A (u ++ [a]) → ¬ Win0 B A v (u ++ [a]) := by
  intro u v h
  induction h with
  | mk chooseB hB _ ih =>
    intro a ha hrev
    have hb := hB a ha
    cases hrev with
    | mk chooseA hA hrev' =>
      exact ih a ha (chooseA (chooseB a)) (hA (chooseB a) hb) (hrev' (chooseB a) hb)

theorem win0_of_no_branch_T0 (e : Cantor)
    (hno : ¬ HasBranch (fun s => (memT0Expr s).eval e)) :
    Win0 (fun u => (memSExpr false u).eval e) (fun v => (memSExpr true v).eval e) [] [] := by
  classical
  let A := fun u => (memSExpr false u).eval e
  let B := fun v => (memSExpr true v).eval e
  by_contra hnw
  let f : Nat → Nat := fun idx =>
    let p := decPos idx
    if h : ∃ a, A (p.1 ++ [a]) ∧ ∀ b, B (p.2 ++ [b]) → ¬ Win0 A B (p.1 ++ [a]) (p.2 ++ [b])
    then Classical.choose h else 0
  have hinv : ∀ (k : Nat) (u v : List Nat), encPos u v < k →
      (reached0Expr (prefixSeq f k) u v).eval e → ¬ Win0 A B u v := by
    intro k u
    induction u using listRevRecOn with
    | nil =>
      intro v _ hr
      induction v using listRevRecOn with
      | nil => exact hnw
      | snoc _ _ _ => simp [reached0Expr, reached0ExprAux, BoolExpr.eval] at hr
    | snoc u' a ih =>
      intro v hlt hr
      induction v using listRevRecOn with
      | nil => simp [reached0Expr, reached0ExprAux, BoolExpr.eval] at hr
      | snoc v' b _ =>
        have hprev : encPos u' v' < k :=
          Nat.lt_trans (encPos_lt_append_singleton u' v' a b) hlt
        simp only [reached0Expr, List.reverse_append, List.reverse_singleton,
          List.singleton_append, reached0ExprAux, List.reverse_reverse, prefixSeq_length,
          hprev, prefixSeq_getD f hprev, true_and] at hr
        by_cases hfa : f (encPos u' v') = a
        · simp only [hfa, ↓reduceIte, BoolExpr.eval] at hr
          rcases hr with ⟨hr0, _, hvb⟩
          have hnw' : ¬ Win0 A B u' v' := ih v' hprev (by simpa [reached0Expr] using hr0)
          have hex : ∃ a', A (u' ++ [a']) ∧
              ∀ b', B (v' ++ [b']) → ¬ Win0 A B (u' ++ [a']) (v' ++ [b']) := by
            by_contra hall
            apply hnw'
            refine win0_of_forall fun a' ha' => ?_
            by_contra hnb
            exact hall ⟨a', ha', fun b' hb' hw => hnb ⟨b', hb', hw⟩⟩
          have hfval : f (encPos u' v') = Classical.choose hex := by
            simp only [f, decPos_encPos]
            exact dite_eq_left hex
          rw [hfval] at hfa
          rw [← hfa]
          exact (Classical.choose_spec hex).2 b hvb
        · simp [hfa, BoolExpr.eval] at hr
  apply hno
  refine ⟨f, ?_⟩
  intro k
  simp only [memT0Expr, BoolExpr.eval_bigAndFin, BoolExpr.eval, prefixSeq_length]
  intro idx hidx
  by_cases hr : (reached0Expr (prefixSeq f k) (decPos idx).1 (decPos idx).2).eval e
  · right
    have henc : encPos (decPos idx).1 (decPos idx).2 < k := by rw [encPos_decPos]; exact hidx
    have hnw_p := hinv k (decPos idx).1 (decPos idx).2 henc hr
    have hex : ∃ a', A ((decPos idx).1 ++ [a']) ∧
        ∀ b', B ((decPos idx).2 ++ [b']) →
          ¬ Win0 A B ((decPos idx).1 ++ [a']) ((decPos idx).2 ++ [b']) := by
      by_contra hall
      apply hnw_p
      refine win0_of_forall fun a' ha' => ?_
      by_contra hnb
      exact hall ⟨a', ha', fun b' hb' hw => hnb ⟨b', hb', hw⟩⟩
    rw [prefixSeq_getD f hidx]
    have hfval : f idx = Classical.choose hex := dite_eq_left hex
    rw [hfval]
    exact (Classical.choose_spec hex).1
  · left; exact hr

theorem win0_of_no_branch_T1 (e : Cantor)
    (hno : ¬ HasBranch (fun s => (memT1Expr s).eval e)) :
    ∃ a₀, (memSExpr false [a₀]).eval e ∧
      Win0 (fun v => (memSExpr true v).eval e) (fun u => (memSExpr false u).eval e) [] [a₀] := by
  classical
  let A := fun u => (memSExpr false u).eval e
  let B := fun v => (memSExpr true v).eval e
  by_contra hnw
  have hnw' : ∀ a₀, A [a₀] → ¬ Win0 B A [] [a₀] := fun a₀ ha₀ hw => hnw ⟨a₀, ha₀, hw⟩
  let f : Nat → Nat := fun idx =>
    let p := decPos idx
    if h : ∃ b, B (p.1 ++ [b]) ∧ ∀ a, A (p.2 ++ [a]) → ¬ Win0 B A (p.1 ++ [b]) (p.2 ++ [a])
    then Classical.choose h else 0
  have hinv : ∀ (k : Nat) (v u : List Nat), encPos v u < k →
      (reached1Expr (prefixSeq f k) v u).eval e → ¬ Win0 B A v u := by
    intro k v
    induction v using listRevRecOn with
    | nil =>
      intro u _ hr
      simp only [reached1Expr, List.reverse_nil] at hr
      cases hu : u.reverse with
      | nil =>
        rw [hu] at hr; simp [reached1ExprAux, BoolExpr.eval] at hr
      | cons a₀ rest =>
        cases rest with
        | nil =>
          have hu_eq : u = [a₀] := by rw [← List.reverse_reverse u, hu]; rfl
          rw [hu] at hr
          rw [hu_eq]
          exact hnw' a₀ hr
        | cons _ _ =>
          rw [hu] at hr; simp [reached1ExprAux, BoolExpr.eval] at hr
    | snoc v' b ih =>
      intro u hlt hr
      induction u using listRevRecOn with
      | nil => simp [reached1Expr, reached1ExprAux, BoolExpr.eval] at hr
      | snoc u' a _ =>
        have hprev : encPos v' u' < k :=
          Nat.lt_trans (encPos_lt_append_singleton v' u' b a) hlt
        simp only [reached1Expr, List.reverse_append, List.reverse_singleton,
          List.singleton_append, reached1ExprAux, List.reverse_reverse] at hr
        by_cases hu : u'.reverse = []
        · simp [hu, BoolExpr.eval] at hr
        · simp only [hu, ↓reduceIte, prefixSeq_length, hprev, prefixSeq_getD f hprev,
            true_and] at hr
          by_cases hfb : f (encPos v' u') = b
          · simp only [hfb, ↓reduceIte, BoolExpr.eval] at hr
            rcases hr with ⟨hr0, _, hua⟩
            have hnw_p : ¬ Win0 B A v' u' := ih u' hprev (by simpa [reached1Expr] using hr0)
            have hex : ∃ b', B (v' ++ [b']) ∧
                ∀ a', A (u' ++ [a']) → ¬ Win0 B A (v' ++ [b']) (u' ++ [a']) := by
              by_contra hall
              apply hnw_p
              refine win0_of_forall fun b' hb' => ?_
              by_contra hna
              exact hall ⟨b', hb', fun a' ha' hw => hna ⟨a', ha', hw⟩⟩
            have hfval : f (encPos v' u') = Classical.choose hex := by
              simp only [f, decPos_encPos]
              exact dite_eq_left hex
            rw [hfval] at hfb
            rw [← hfb]
            exact (Classical.choose_spec hex).2 a hua
          · simp [hfb, BoolExpr.eval] at hr
  apply hno
  refine ⟨f, ?_⟩
  intro k
  simp only [memT1Expr, BoolExpr.eval_bigAndFin, BoolExpr.eval, prefixSeq_length]
  intro idx hidx
  by_cases hr : (reached1Expr (prefixSeq f k) (decPos idx).1 (decPos idx).2).eval e
  · right
    have henc : encPos (decPos idx).1 (decPos idx).2 < k := by rw [encPos_decPos]; exact hidx
    have hnw_p := hinv k (decPos idx).1 (decPos idx).2 henc hr
    have hex : ∃ b', B ((decPos idx).1 ++ [b']) ∧
        ∀ a', A ((decPos idx).2 ++ [a']) →
          ¬ Win0 B A ((decPos idx).1 ++ [b']) ((decPos idx).2 ++ [a']) := by
      by_contra hall
      apply hnw_p
      refine win0_of_forall fun b' hb' => ?_
      by_contra hna
      exact hall ⟨b', hb', fun a' ha' hw => hna ⟨a', ha', hw⟩⟩
    rw [prefixSeq_getD f hidx]
    have hfval : f idx = Classical.choose hex := dite_eq_left hex
    rw [hfval]
    exact (Classical.choose_spec hex).1
  · left; exact hr

theorem T_disjoint_branch (e : Cantor) :
    HasBranch (fun s => (memT0Expr s).eval e) ∨ HasBranch (fun s => (memT1Expr s).eval e) := by
  by_contra h
  have h0 := win0_of_no_branch_T0 e (fun hb => h (Or.inl hb))
  obtain ⟨a₀, ha₀, h1⟩ := win0_of_no_branch_T1 e (fun hb => h (Or.inr hb))
  exact win0_disjoint h0 a₀ ha₀ h1

def playStep0 (f β : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let u := playStep0 f β k
    u ++ [f (encPos u (prefixSeq β k))]

theorem no_branch_T0_of_S (e : Cantor)
    (hS0 : ¬ HasBranch (fun u => (memSExpr false u).eval e))
    (hS1 : HasBranch (fun v => (memSExpr true v).eval e)) :
    ¬ HasBranch (fun s => (memT0Expr s).eval e) := by
  rcases hS1 with ⟨β, hβ⟩
  rintro ⟨f, hf⟩
  have hprop : ∀ k, (memSExpr false (playStep0 f β k)).eval e ∧
      ∀ N, encPos (playStep0 f β k) (prefixSeq β k) < N →
        (reached0Expr (prefixSeq f N) (playStep0 f β k) (prefixSeq β k)).eval e := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [playStep0, memSExpr, BoolExpr.bigAndFin, BoolExpr.eval], ?_⟩
      intro N _
      simp [playStep0, prefixSeq_zero, reached0Expr, reached0ExprAux, BoolExpr.eval]
    | succ k ih =>
      rcases ih with ⟨_, hreach⟩
      let u := playStep0 f β k
      let v := prefixSeq β k
      let idx := encPos u v
      let a := f idx
      have hreach_k : (reached0Expr (prefixSeq f (idx + 1)) u v).eval e :=
        hreach (idx + 1) (Nat.lt_succ_self _)
      have hmem_a : (memSExpr false (u ++ [a])).eval e := by
        have hfk := hf (idx + 1)
        simp only [memT0Expr, BoolExpr.eval_bigAndFin, BoolExpr.eval, prefixSeq_length] at hfk
        have hstep_k := hfk idx (Nat.lt_succ_self _)
        rw [decPos_encPos, prefixSeq_getD f (Nat.lt_succ_self _)] at hstep_k
        rcases hstep_k with hnr | hok
        · exact False.elim (hnr hreach_k)
        · exact hok
      refine ⟨hmem_a, ?_⟩
      intro N hN
      have hprev : encPos u v < N := by
        rw [prefixSeq_succ] at hN
        exact Nat.lt_trans (encPos_lt_append_singleton u v a (β k)) hN
      rw [prefixSeq_succ]
      change (reached0Expr (prefixSeq f N) (u ++ [a]) (v ++ [β k])).eval e
      simp only [reached0Expr, List.reverse_append, List.reverse_singleton,
        List.singleton_append, reached0ExprAux, List.reverse_reverse, prefixSeq_length]
      have hcond : encPos u v < N ∧ (prefixSeq f N).getD (encPos u v) 0 = a :=
        ⟨hprev, prefixSeq_getD f hprev⟩
      rw [ite_eq_left hcond]
      exact ⟨hreach N hprev, hmem_a, by rw [← prefixSeq_succ]; exact hβ (k + 1)⟩
  let α : Nat → Nat := fun k => f (encPos (playStep0 f β k) (prefixSeq β k))
  have hprefix_eq : ∀ k, prefixSeq α k = playStep0 f β k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [prefixSeq_succ, ih]; rfl
  apply hS0
  refine ⟨α, fun k => ?_⟩
  rw [hprefix_eq k]
  exact (hprop k).1

def playStep1 (f α : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let v := playStep1 f α k
    v ++ [f (encPos v (prefixSeq α (k + 1)))]

theorem no_branch_T1_of_S (e : Cantor)
    (hS0 : HasBranch (fun u => (memSExpr false u).eval e))
    (hS1 : ¬ HasBranch (fun v => (memSExpr true v).eval e)) :
    ¬ HasBranch (fun s => (memT1Expr s).eval e) := by
  rcases hS0 with ⟨α, hα⟩
  rintro ⟨f, hf⟩
  have hprop : ∀ k, (memSExpr true (playStep1 f α k)).eval e ∧
      ∀ N, encPos (playStep1 f α k) (prefixSeq α (k + 1)) < N →
        (reached1Expr (prefixSeq f N) (playStep1 f α k) (prefixSeq α (k + 1))).eval e := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [playStep1, memSExpr, BoolExpr.bigAndFin, BoolExpr.eval], ?_⟩
      intro N _
      have h1 := hα 1
      simpa [playStep1, prefixSeq_succ, prefixSeq_zero, reached1Expr, reached1ExprAux] using h1
    | succ k ih =>
      rcases ih with ⟨_, hreach⟩
      let v := playStep1 f α k
      let u := prefixSeq α (k + 1)
      let idx := encPos v u
      let b := f idx
      have hreach_k : (reached1Expr (prefixSeq f (idx + 1)) v u).eval e :=
        hreach (idx + 1) (Nat.lt_succ_self _)
      have hmem_b : (memSExpr true (v ++ [b])).eval e := by
        have hfk := hf (idx + 1)
        simp only [memT1Expr, BoolExpr.eval_bigAndFin, BoolExpr.eval, prefixSeq_length] at hfk
        have hstep_k := hfk idx (Nat.lt_succ_self _)
        rw [decPos_encPos, prefixSeq_getD f (Nat.lt_succ_self _)] at hstep_k
        rcases hstep_k with hnr | hok
        · exact False.elim (hnr hreach_k)
        · exact hok
      refine ⟨hmem_b, ?_⟩
      intro N hN
      have hprev : encPos v u < N := by
        rw [prefixSeq_succ α (k + 1)] at hN
        exact Nat.lt_trans (encPos_lt_append_singleton v u b (α (k + 1))) hN
      have hu_ne : u.reverse ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp [u, prefixSeq_length] at this
      rw [prefixSeq_succ α (k + 1)]
      change (reached1Expr (prefixSeq f N) (v ++ [b]) (u ++ [α (k + 1)])).eval e
      simp only [reached1Expr, List.reverse_append, List.reverse_singleton,
        List.singleton_append, reached1ExprAux, List.reverse_reverse, hu_ne, ↓reduceIte,
        prefixSeq_length]
      have hcond : encPos v u < N ∧ (prefixSeq f N).getD (encPos v u) 0 = b :=
        ⟨hprev, prefixSeq_getD f hprev⟩
      rw [ite_eq_left hcond]
      exact ⟨hreach N hprev, hmem_b, by rw [← prefixSeq_succ]; exact hα (k + 2)⟩
  let β : Nat → Nat := fun k => f (encPos (playStep1 f α k) (prefixSeq α (k + 1)))
  have hprefix_eq : ∀ k, prefixSeq β k = playStep1 f α k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [prefixSeq_succ, ih]; rfl
  apply hS1
  refine ⟨β, fun k => ?_⟩
  rw [hprefix_eq k]
  exact (hprop k).1

/-!
### Part 7: The Counterexample Formula `Φ`, Its Validity (`ValidGL Φ`), and Models `M(e)`
-/

def atomQ (n : Nat) : Nat := 4 * n
def atomC (b : Bool) : Nat := if b then 5 else 1
def atomP (s : List Nat) : Nat := 4 * encList s + 2

def BoolExpr.toFormula : BoolExpr → Formula
  | .btrue => .top
  | .bfalse => .bot
  | .var k => .atom (atomQ k)
  | .bnot a => .neg a.toFormula
  | .band a b => fAnd a.toFormula b.toFormula
  | .bor a b => fOr a.toFormula b.toFormula

theorem sat_toFormula (M : KripkeModel) (w : M.W) (e : Cantor)
    (hq : ∀ n, Sat M w (.atom (atomQ n)) ↔ e n = true) (x : BoolExpr) :
    Sat M w x.toFormula ↔ x.eval e := by
  induction x with
  | btrue => simp [BoolExpr.toFormula, Sat, BoolExpr.eval]
  | bfalse => simp [BoolExpr.toFormula, Sat, BoolExpr.eval]
  | var k => exact hq k
  | bnot a ih => simp [BoolExpr.toFormula, Sat, BoolExpr.eval, ih]
  | band a b iha ihb => simp [BoolExpr.toFormula, BoolExpr.eval, iha, ihb]
  | bor a b iha ihb => simp [BoolExpr.toFormula, BoolExpr.eval, iha, ihb]

def encStep (b : Bool) (s : List Nat) (k : Nat) : Nat :=
  Nat.pair (if b then 1 else 0) (Nat.pair (encList s) k)

def decStep (n : Nat) : Bool × List Nat × Nat :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  (p.1 ≠ 0, decList q.1, q.2)

theorem decStep_encStep (b : Bool) (s : List Nat) (k : Nat) :
    decStep (encStep b s k) = (b, s, k) := by
  cases b <;> simp [encStep, decStep, Nat.unpair_pair, decList_encList]

def negPhi : Formula :=
  fAnd
    (fAnd
      (Formula.bigAnd fun n =>
        fAnd (.imp (.atom (atomQ n)) (.box (.atom (atomQ n))))
             (.imp (.neg (.atom (atomQ n))) (.box (.neg (.atom (atomQ n))))))
      (fAnd (fDia (fAnd (.atom (atomC false)) (.atom (atomP []))))
            (fDia (fAnd (.atom (atomC true)) (.atom (atomP []))))))
    (fAnd
      (fBoxPlus (fAnd (.imp (.atom (atomC false)) (.box (.atom (atomC false))))
                      (.imp (.atom (atomC true)) (.box (.atom (atomC true))))))
      (fBoxPlus (Formula.bigAnd fun idx =>
        let p := decStep idx
        .imp (fAnd (fAnd (.atom (atomC p.1)) (.atom (atomP p.2.1)))
                   (memTExpr p.1 (p.2.1 ++ [p.2.2])).toFormula)
             (fDia (.atom (atomP (p.2.1 ++ [p.2.2])))))))

def targetPhi : Formula := .neg negPhi

theorem targetPhi_validGL : ValidGL targetPhi := by
  intro M hT hWF w₀ hneg
  have hneg' : Sat M w₀ negPhi := hneg
  unfold negPhi at hneg'
  rw [sat_fAnd, sat_fAnd, sat_fAnd, sat_fAnd, sat_fDia, sat_fDia, sat_fBoxPlus, sat_fBoxPlus] at hneg'
  rcases hneg' with ⟨⟨hf1, ⟨uF, hruF, hF⟩, ⟨uT, hruT, hT'⟩⟩, ⟨_, hf3b⟩, ⟨_, hf4b⟩⟩
  rw [sat_fAnd] at hF hT'
  rcases hF with ⟨hcF, hpF⟩
  rcases hT' with ⟨hcT, hpT⟩
  classical
  let e : Cantor := fun n => decide (Sat M w₀ (.atom (atomQ n)))
  have hq_succ : ∀ u, M.R w₀ u → ∀ n, Sat M u (.atom (atomQ n)) ↔ e n = true := by
    intro u hru n
    have hfn := hf1 n
    rw [sat_fAnd] at hfn
    by_cases h0 : Sat M w₀ (.atom (atomQ n))
    · simp only [e, h0, decide_true, iff_true]
      exact hfn.1 h0 u hru
    · simp only [e, h0, decide_false, Bool.false_eq_true, iff_false]
      exact hfn.2 h0 u hru
  have hbr : ∃ b : Bool, HasBranch (fun s => (memTExpr b s).eval e) := by
    rcases T_disjoint_branch e with h0 | h1
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
  rcases hbr with ⟨b, f, hf⟩
  have hstart : ∃ u : M.W, M.R w₀ u ∧ Sat M u (.atom (atomC b)) ∧ Sat M u (.atom (atomP [])) := by
    cases b
    · exact ⟨uF, hruF, hcF, hpF⟩
    · exact ⟨uT, hruT, hcT, hpT⟩
  have hnext : ∀ (k : Nat) (u : M.W),
      M.R w₀ u ∧ Sat M u (.atom (atomC b)) ∧ Sat M u (.atom (atomP (prefixSeq f k))) →
      ∃ v : M.W, M.R u v ∧ M.R w₀ v ∧ Sat M v (.atom (atomC b)) ∧
        Sat M v (.atom (atomP (prefixSeq f (k + 1)))) := by
    intro k u ⟨hru, hcb, hpk⟩
    have hstep_u := hf4b u hru (encStep b (prefixSeq f k) (f k))
    dsimp only at hstep_u
    rw [decStep_encStep] at hstep_u
    change Sat M u (fAnd (fAnd (.atom (atomC b)) (.atom (atomP (prefixSeq f k))))
      (memTExpr b (prefixSeq f k ++ [f k])).toFormula) →
      Sat M u (fDia (.atom (atomP (prefixSeq f k ++ [f k])))) at hstep_u
    rw [sat_fAnd, sat_fAnd, sat_fDia] at hstep_u
    have htau : Sat M u (memTExpr b (prefixSeq f k ++ [f k])).toFormula := by
      rw [sat_toFormula M u e (hq_succ u hru)]
      rw [← prefixSeq_succ]
      exact hf (k + 1)
    obtain ⟨v, huv, hpv⟩ := hstep_u ⟨⟨hcb, hpk⟩, htau⟩
    have hrv : M.R w₀ v := hT w₀ u v hru huv
    have hcv : Sat M v (.atom (atomC b)) := by
      have hf3u := hf3b u hru
      rw [sat_fAnd] at hf3u
      cases b
      · exact hf3u.1 hcb v huv
      · exact hf3u.2 hcb v huv
    rw [← prefixSeq_succ] at hpv
    exact ⟨v, huv, hrv, hcv, hpv⟩
  let State (k : Nat) := { u : M.W // M.R w₀ u ∧ Sat M u (.atom (atomC b)) ∧
    Sat M u (.atom (atomP (prefixSeq f k))) }
  let chain : ∀ k, State k := fun k =>
    Nat.rec (⟨Classical.choose hstart, Classical.choose_spec hstart⟩)
      (fun k cur =>
        let hnx := hnext k cur.1 cur.2
        ⟨Classical.choose hnx, (Classical.choose_spec hnx).2⟩) k
  have hchain_rel : ∀ k, M.R (chain k).1 (chain (k + 1)).1 := by
    intro k
    exact (Classical.choose_spec (hnext k (chain k).1 (chain k).2)).1
  have hacc : ∀ (w : M.W), (∃ k, (chain k).1 = w) → False := by
    intro w
    refine hWF.induction (C := fun w => (∃ k, (chain k).1 = w) → False) w ?_
    rintro x ih ⟨k, rfl⟩
    exact ih (chain (k + 1)).1 (hchain_rel k) ⟨k + 1, rfl⟩
  exact hacc (chain 0).1 ⟨0, rfl⟩

/-!
### Part 8: The Transitive Kripke Model `M(e)` and Its Well-Founded Submodels `M_b(e)`
-/

def modelVal (e : Cantor) (w : Option { p : Bool × List Nat // (memTExpr p.1 p.2).eval e }) (a : Nat) : Prop :=
  if a % 4 = 0 then e (a / 4) = true
  else
    match w with
    | none => False
    | some ⟨(b, s), _⟩ => a = atomC b ∨ a = atomP s

def modelOf (e : Cantor) : KripkeModel where
  W := Option { p : Bool × List Nat // (memTExpr p.1 p.2).eval e }
  R := fun w₁ w₂ =>
    match w₁, w₂ with
    | none, some _ => True
    | some ⟨(b₁, s₁), _⟩, some ⟨(b₂, s₂), _⟩ => b₁ = b₂ ∧ s₁ <+: s₂ ∧ s₁ ≠ s₂
    | _, none => False
  V := modelVal e

def modelRoot (e : Cantor) : (modelOf e).W := none

def modelNode (e : Cantor) (b : Bool) (s : List Nat) (hs : (memTExpr b s).eval e) :
    (modelOf e).W := some ⟨(b, s), hs⟩

theorem modelOf_trans (e : Cantor) :
    ∀ x y z, (modelOf e).R x y → (modelOf e).R y z → (modelOf e).R x z := by
  rintro (_ | ⟨⟨b₁, s₁⟩, _⟩) (_ | ⟨⟨b₂, s₂⟩, _⟩) (_ | ⟨⟨b₃, s₃⟩, _⟩) hxy hyz
  all_goals simp [modelOf] at hxy hyz ⊢
  rcases hxy with ⟨rfl, hp1, hne1⟩
  rcases hyz with ⟨rfl, hp2, hne2⟩
  refine ⟨rfl, hp1.trans hp2, ?_⟩
  intro heq
  have hl1 : s₁.length < s₂.length := by
    rcases hp1 with ⟨t, rfl⟩
    cases t with
    | nil => exact False.elim (hne1 (by simp))
    | cons _ _ => simp
  have hl2 : s₂.length ≤ s₃.length := hp2.length_le
  rw [heq] at hl1
  omega

theorem modelOf_atomQ (e : Cantor) (w : (modelOf e).W) (n : Nat) :
    Sat (modelOf e) w (.atom (atomQ n)) ↔ e n = true := by
  simp [modelOf, modelVal, Sat, atomQ]

theorem modelOf_atomC (e : Cantor) (b b' : Bool) (s : List Nat) (hs : (memTExpr b s).eval e) :
    Sat (modelOf e) (modelNode e b s hs) (.atom (atomC b')) ↔ b = b' := by
  have hmod : atomC b' % 4 ≠ 0 := by cases b' <;> decide
  simp only [modelOf, modelNode, modelVal, Sat, hmod, ↓reduceIte]
  constructor
  · rintro (h | h)
    · cases b <;> cases b' <;> simp [atomC] at h ⊢
    · have h1 : atomC b' % 4 = 1 := by cases b' <;> decide
      have h2 : atomP s % 4 = 2 := by simp [atomP]
      omega
  · rintro rfl; left; rfl

theorem modelOf_atomP (e : Cantor) (b : Bool) (s s' : List Nat) (hs : (memTExpr b s).eval e) :
    Sat (modelOf e) (modelNode e b s hs) (.atom (atomP s')) ↔ s = s' := by
  have hmod : atomP s' % 4 ≠ 0 := by simp [atomP]
  simp only [modelOf, modelNode, modelVal, Sat, hmod, ↓reduceIte]
  constructor
  · rintro (h | h)
    · have h1 : atomC b % 4 = 1 := by cases b <;> decide
      have h2 : atomP s' % 4 = 2 := by simp [atomP]
      omega
    · simp only [atomP] at h
      have henc : encList s' = encList s := by omega
      exact (encList_injective henc).symm
  · rintro rfl; right; rfl

theorem modelOf_sat_negPhi (e : Cantor) : Sat (modelOf e) (modelRoot e) negPhi := by
  unfold negPhi
  rw [sat_fAnd, sat_fAnd, sat_fAnd, sat_fAnd, sat_fDia, sat_fDia, sat_fBoxPlus, sat_fBoxPlus]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n
    rw [sat_fAnd]
    refine ⟨?_, ?_⟩
    · intro h u _
      exact (modelOf_atomQ e u n).mpr ((modelOf_atomQ e (modelRoot e) n).mp h)
    · intro h u _ hu
      exact h ((modelOf_atomQ e (modelRoot e) n).mpr ((modelOf_atomQ e u n).mp hu))
  · refine ⟨modelNode e false [] (eval_memTExpr_nil e false), trivial, ?_⟩
    rw [sat_fAnd, modelOf_atomC, modelOf_atomP]
    exact ⟨rfl, rfl⟩
  · refine ⟨modelNode e true [] (eval_memTExpr_nil e true), trivial, ?_⟩
    rw [sat_fAnd, modelOf_atomC, modelOf_atomP]
    exact ⟨rfl, rfl⟩
  · rw [sat_fAnd]
    simp [Sat, modelOf, modelRoot, modelVal, atomC]
  · intro u hru
    rcases u with _ | ⟨⟨b, s⟩, hs⟩
    · exact False.elim hru
    · change Sat (modelOf e) (modelNode e b s hs) _
      rw [sat_fAnd]
      simp only [Sat]
      constructor
      · intro hc v huv
        rcases v with _ | ⟨⟨b', s'⟩, hs'⟩
        · exact False.elim huv
        · simp only [modelOf] at huv
          change Sat (modelOf e) (modelNode e b s hs) (.atom (atomC false)) at hc
          change Sat (modelOf e) (modelNode e b' s' hs') (.atom (atomC false))
          rw [modelOf_atomC] at hc ⊢
          rw [← huv.1]; exact hc
      · intro hc v huv
        rcases v with _ | ⟨⟨b', s'⟩, hs'⟩
        · exact False.elim huv
        · simp only [modelOf] at huv
          change Sat (modelOf e) (modelNode e b s hs) (.atom (atomC true)) at hc
          change Sat (modelOf e) (modelNode e b' s' hs') (.atom (atomC true))
          rw [modelOf_atomC] at hc ⊢
          rw [← huv.1]; exact hc
  · intro idx
    change Sat (modelOf e) (modelRoot e)
      (fAnd (fAnd (.atom (atomC (decStep idx).1)) (.atom (atomP (decStep idx).2.1))) _) → _
    rw [sat_fAnd, sat_fAnd]
    rintro ⟨⟨hcb, _⟩, _⟩
    have hm : atomC (decStep idx).1 % 4 ≠ 0 := by cases (decStep idx).1 <;> decide
    simp [Sat, modelOf, modelRoot, modelVal, hm] at hcb
  · intro u hru idx
    rcases u with _ | ⟨⟨bu, su⟩, hsu⟩
    · exact False.elim hru
    · change Sat (modelOf e) (modelNode e bu su hsu)
        (fAnd (fAnd (.atom (atomC (decStep idx).1)) (.atom (atomP (decStep idx).2.1)))
          (memTExpr (decStep idx).1 ((decStep idx).2.1 ++ [(decStep idx).2.2])).toFormula) →
        Sat (modelOf e) (modelNode e bu su hsu)
          (fDia (.atom (atomP ((decStep idx).2.1 ++ [(decStep idx).2.2]))))
      rw [sat_fAnd, sat_fAnd, sat_fDia]
      rintro ⟨⟨hcb, hps⟩, htau⟩
      rw [modelOf_atomC] at hcb
      rw [modelOf_atomP] at hps
      rw [← hcb, ← hps] at htau
      rw [← hps]
      rw [sat_toFormula (modelOf e) _ e (modelOf_atomQ e _)] at htau
      refine ⟨modelNode e bu (su ++ [(decStep idx).2.2]) htau, ?_, ?_⟩
      · refine ⟨rfl, List.prefix_append su [(decStep idx).2.2], ?_⟩
        intro heq
        have := congrArg List.length heq
        simp at this
      · rw [modelOf_atomP]

def subModel (e : Cantor) (b : Bool) : KripkeModel where
  W := { s : List Nat // (memTExpr b s).eval e }
  R := fun s₁ s₂ => s₁.1 <+: s₂.1 ∧ s₁.1 ≠ s₂.1
  V := fun s a => modelVal e (some ⟨(b, s.1), s.2⟩) a

theorem subModel_trans (e : Cantor) (b : Bool) :
    ∀ x y z, (subModel e b).R x y → (subModel e b).R y z → (subModel e b).R x z := by
  rintro ⟨s₁, _⟩ ⟨s₂, _⟩ ⟨s₃, _⟩ ⟨hp1, hne1⟩ ⟨hp2, hne2⟩
  refine ⟨hp1.trans hp2, ?_⟩
  intro heq
  change s₁ = s₃ at heq
  have hl1 : s₁.length < s₂.length := by
    rcases hp1 with ⟨t, ht⟩
    change s₁ ++ t = s₂ at ht
    cases t with
    | nil => exact False.elim (hne1 (by simpa using ht))
    | cons _ _ =>
      have := congrArg List.length ht
      simp at this; omega
  have hl2 : s₂.length ≤ s₃.length := hp2.length_le
  rw [heq] at hl1
  omega

theorem sat_modelOf_iff_subModel (e : Cantor) (b : Bool) (F : Formula) :
    ∀ (s : List Nat) (hs : (memTExpr b s).eval e),
      Sat (modelOf e) (modelNode e b s hs) F ↔ Sat (subModel e b) ⟨s, hs⟩ F := by
  induction F with
  | atom p => intro _ _; rfl
  | top => intro _ _; rfl
  | bot => intro _ _; rfl
  | bigAnd X ih =>
    intro s hs; simp only [Sat]; exact forall_congr' (fun n => ih n s hs)
  | bigOr X ih =>
    intro s hs; simp only [Sat]; exact exists_congr (fun n => ih n s hs)
  | imp A B iha ihb =>
    intro s hs; simp only [Sat, iha s hs, ihb s hs]
  | neg A ih =>
    intro s hs; simp only [Sat, ih s hs]
  | box A ih =>
    intro s hs
    simp only [Sat]
    constructor
    · intro h ⟨t, ht⟩ ⟨hp, hne⟩
      exact (ih t ht).mp (h (modelNode e b t ht) ⟨rfl, hp, hne⟩)
    · intro h u hru
      rcases u with _ | ⟨⟨b', t⟩, ht⟩
      · exact False.elim hru
      · simp only [modelOf, modelNode] at hru
        rcases hru with ⟨rfl, hp, hne⟩
        exact (ih t ht).mpr (h ⟨t, ht⟩ ⟨hp, hne⟩)

theorem subModel_wf_of_no_branch (e : Cantor) (b : Bool)
    (hno : ¬ HasBranch (fun s => (memTExpr b s).eval e)) :
    WellFounded (fun y x : (subModel e b).W => (subModel e b).R x y) := by
  let Rel := fun y x : (subModel e b).W => (subModel e b).R x y
  by_contra hnotwf
  have hex0 : ∃ x : (subModel e b).W, ¬ Acc Rel x := by
    by_contra hall
    exact hnotwf (WellFounded.intro fun x =>
      Classical.byContradiction fun hna => hall ⟨x, hna⟩)
  have hstep : ∀ x : (subModel e b).W, ¬ Acc Rel x → ∃ y, Rel y x ∧ ¬ Acc Rel y := by
    intro x hna
    by_contra hall
    apply hna
    refine Acc.intro x fun y hyx => ?_
    exact Classical.byContradiction fun hny => hall ⟨y, hyx, hny⟩
  let seq : Nat → { x : (subModel e b).W // ¬ Acc Rel x } :=
    Nat.rec ⟨Classical.choose hex0, Classical.choose_spec hex0⟩
      (fun _ cur =>
        let hs := hstep cur.1 cur.2
        ⟨Classical.choose hs, (Classical.choose_spec hs).2⟩)
  have hrel : ∀ k, (seq k).1.1 <+: (seq (k + 1)).1.1 ∧ (seq k).1.1 ≠ (seq (k + 1)).1.1 := by
    intro k
    exact (Classical.choose_spec (hstep (seq k).1 (seq k).2)).1
  have hlen : ∀ k, k ≤ (seq k).1.1.length := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      have ⟨hp, hne⟩ := hrel k
      rcases hp with ⟨t, ht⟩
      cases t with
      | nil => exact False.elim (hne (by simpa using ht))
      | cons _ _ =>
        have := congrArg List.length ht
        simp at this
        omega
  let f : Nat → Nat := fun k => (seq (k + 1)).1.1.getD k 0
  have hpf : ∀ k, prefixSeq f k <+: (seq k).1.1 := by
    intro k
    induction k with
    | zero => exact List.nil_prefix
    | succ k ih =>
      have hk1 : k < (seq (k + 1)).1.1.length := by have := hlen (k + 1); omega
      have htake : prefixSeq f k = ((seq (k + 1)).1.1).take k := by
        have hp := ih.trans (hrel k).1
        rcases hp with ⟨t, ht⟩
        rw [← ht, List.take_left' (prefixSeq_length f k)]
      rw [prefixSeq_succ, htake]
      have hget : (seq (k + 1)).1.1[k]'hk1 = f k := by
        simp [f, List.getD, hk1]
      rw [← hget, ← List.take_succ_eq_append_getElem hk1]
      exact List.take_prefix _ _
  apply hno
  refine ⟨f, fun k => ?_⟩
  exact memT_prefix_closed e b (hpf k) (seq k).1.2

/-!
### Part 9: Expressing `Sat (modelOf e) (modelNode e b s hs) F` as a `BTree` and Final Diagonalization
-/

def formulaBTree (F : Formula) (b : Bool) (s : List Nat) : BTree × BTree :=
  match F with
  | .atom a =>
    if a % 4 = 0 then (.bitPos (a / 4), .bitNeg (a / 4))
    else if a = atomC b ∨ a = atomP s then (.btrue, .bfalse)
    else (.bfalse, .btrue)
  | .top => (.btrue, .bfalse)
  | .bot => (.bfalse, .btrue)
  | .neg A =>
    let p := formulaBTree A b s
    (p.2, p.1)
  | .imp A B =>
    let pA := formulaBTree A b s
    let pB := formulaBTree B b s
    (.bOr2 pA.2 pB.1, .bAnd2 pA.1 pB.2)
  | .bigAnd X =>
    (.bAnd (fun n => (formulaBTree (X n) b s).1),
     .bOr (fun n => (formulaBTree (X n) b s).2))
  | .bigOr X =>
    (.bOr (fun n => (formulaBTree (X n) b s).1),
     .bAnd (fun n => (formulaBTree (X n) b s).2))
  | .box A =>
    (.bAnd fun code =>
        let t := decList code
        if s <+: t ∧ s ≠ t then .bOr2 (memTExpr b t).toBTree.2 (formulaBTree A b t).1
        else .btrue,
     .bOr fun code =>
        let t := decList code
        if s <+: t ∧ s ≠ t then .bAnd2 (memTExpr b t).toBTree.1 (formulaBTree A b t).2
        else .bfalse)

theorem formulaBTree_spec (F : Formula) (e : Cantor) (b : Bool) :
    ∀ (s : List Nat),
      (∀ hs : (memTExpr b s).eval e,
        ((formulaBTree F b s).1.eval e ↔ Sat (modelOf e) (modelNode e b s hs) F)) ∧
      ((formulaBTree F b s).2.eval e ↔ ¬ (formulaBTree F b s).1.eval e) := by
  classical
  induction F with
  | atom a =>
    intro s
    by_cases hm : a % 4 = 0
    · constructor
      · intro _; simp [formulaBTree, hm, BTree.eval, modelOf, modelNode, modelVal, Sat]
      · simp only [formulaBTree, hm, ↓reduceIte, BTree.eval]
        cases e (a / 4) <;> simp
    · by_cases hc : a = atomC b ∨ a = atomP s
      · constructor
        · intro _; simp [formulaBTree, hm, hc, BTree.eval, modelOf, modelNode, modelVal, Sat]
        · simp [formulaBTree, hm, hc, BTree.eval]
      · constructor
        · intro _; simp [formulaBTree, hm, hc, BTree.eval, modelOf, modelNode, modelVal, Sat]
        · simp [formulaBTree, hm, hc, BTree.eval]
  | top =>
    intro s; simp [formulaBTree, BTree.eval, Sat]
  | bot =>
    intro s; simp [formulaBTree, BTree.eval, Sat]
  | neg A ih =>
    intro s
    rcases ih s with ⟨h1, h2⟩
    simp only [formulaBTree, Sat]
    exact ⟨fun hs => by rw [h2, h1 hs], by rw [h2]; exact not_not.symm⟩
  | imp A B iha ihb =>
    intro s
    rcases iha s with ⟨ha1, ha2⟩
    rcases ihb s with ⟨hb1, hb2⟩
    simp only [formulaBTree, BTree.eval_bOr2, BTree.eval_bAnd2, Sat]
    constructor
    · intro hs
      rw [ha2, ha1 hs, hb1 hs]
      exact ⟨fun h ha => h.elim (fun hna => False.elim (hna ha)) id,
             fun h => if ha : Sat (modelOf e) (modelNode e b s hs) A then Or.inr (h ha) else Or.inl ha⟩
    · rw [ha2, hb2]
      exact ⟨fun ⟨ha, hnb⟩ hor => hor.elim (fun hna => hna ha) hnb,
             fun hnor => ⟨Classical.byContradiction (fun hna => hnor (Or.inl hna)),
                          fun hb => hnor (Or.inr hb)⟩⟩
  | bigAnd X ih =>
    intro s
    simp only [formulaBTree, BTree.eval, Sat]
    constructor
    · intro hs; exact forall_congr' (fun n => (ih n s).1 hs)
    · simp only [not_forall]
      exact exists_congr (fun n => (ih n s).2)
  | bigOr X ih =>
    intro s
    simp only [formulaBTree, BTree.eval, Sat]
    constructor
    · intro hs; exact exists_congr (fun n => (ih n s).1 hs)
    · simp only [not_exists]
      exact forall_congr' (fun n => (ih n s).2)
  | box A ih =>
    intro s
    simp only [formulaBTree, BTree.eval, Sat]
    constructor
    · intro hs
      constructor
      · intro hall u hru
        rcases u with _ | ⟨⟨b', t⟩, ht⟩
        · exact False.elim hru
        · simp only [modelOf, modelNode] at hru
          rcases hru with ⟨rfl, hp, hne⟩
          have hc := hall (encList t)
          rw [decList_encList, ite_eq_left ⟨hp, hne⟩,
            BTree.eval_bOr2] at hc
          rcases hc with hnot | hok
          · exact False.elim (((BoolExpr.eval_toBTree e _).2.mp hnot) ht)
          · exact ((ih t).1 ht).mp hok
      · intro hbox code
        by_cases hpre : s <+: decList code ∧ s ≠ decList code
        · rw [ite_eq_left hpre, BTree.eval_bOr2]
          by_cases ht : (memTExpr b (decList code)).eval e
          · right
            exact ((ih (decList code)).1 ht).mpr
              (hbox (modelNode e b (decList code) ht) ⟨rfl, hpre.1, hpre.2⟩)
          · left
            exact (BoolExpr.eval_toBTree e _).2.mpr ht
        · rw [ite_eq_right hpre]; trivial
    · simp only [not_forall]
      refine exists_congr fun code => ?_
      by_cases hpre : s <+: decList code ∧ s ≠ decList code
      · rw [ite_eq_left hpre,
            ite_eq_left hpre,
            BTree.eval_bAnd2, BTree.eval_bOr2]
        rw [(BoolExpr.eval_toBTree e _).1, (BoolExpr.eval_toBTree e _).2, (ih (decList code)).2]
        exact ⟨fun ⟨hm, hna⟩ hor => hor.elim (fun hnm => hnm hm) hna,
               fun hnor => ⟨Classical.byContradiction (fun hnm => hnor (Or.inl hnm)),
                            fun ha => hnor (Or.inr ha)⟩⟩
      · rw [ite_eq_right hpre,
            ite_eq_right hpre]
        simp [BTree.eval]

theorem refutation : ¬ Goal := by
  classical
  intro hGoal
  have hprov : Provable targetPhi := hGoal targetPhi targetPhi_validGL
  obtain ⟨δ, hImpl, hStep⟩ := provable_hasInv hprov
  let t₀ : BTree := .bOr fun code =>
    .bAnd2 (memTExpr false (decList code)).toBTree.1 (formulaBTree δ false (decList code)).1
  let t₁ : BTree := .bAnd fun code =>
    .bOr2 (memTExpr false (decList code)).toBTree.2 (formulaBTree δ false (decList code)).2
  let e : Cantor := interleave (codeOf t₀) (codeOf t₁)
  have ht₀_iff : t₀.eval e ↔
      ∃ (s : List Nat) (hs : (memTExpr false s).eval e),
        Sat (modelOf e) (modelNode e false s hs) δ := by
    simp only [t₀, BTree.eval, BTree.eval_bAnd2, (BoolExpr.eval_toBTree e _).1]
    constructor
    · rintro ⟨code, hmem, hsat⟩
      exact ⟨decList code, hmem, ((formulaBTree_spec δ e false (decList code)).1 hmem).mp hsat⟩
    · rintro ⟨s, hs, hsat⟩
      refine ⟨encList s, ?_, ?_⟩
      · simpa [decList_encList] using hs
      · rw [decList_encList]
        exact ((formulaBTree_spec δ e false s).1 hs).mpr hsat
  have ht₁_iff : t₁.eval e ↔ ¬ t₀.eval e := by
    simp only [t₁, t₀, BTree.eval, BTree.eval_bOr2, BTree.eval_bAnd2, not_exists]
    refine forall_congr' fun code => ?_
    rw [(BoolExpr.eval_toBTree e _).1, (BoolExpr.eval_toBTree e _).2,
      (formulaBTree_spec δ e false (decList code)).2]
    exact ⟨fun hor ⟨hm, ha⟩ => hor.elim (fun hnm => hnm hm) (fun hna => hna ha),
           fun hnot => if hm : (memTExpr false (decList code)).eval e then
                         Or.inr (fun ha => hnot ⟨hm, ha⟩)
                       else Or.inl hm⟩
  have hroot_neg : Sat (modelOf e) (modelRoot e) (.neg targetPhi) := by
    simp only [targetPhi, Sat, not_not]
    exact modelOf_sat_negPhi e
  have hroot_δ : Sat (modelOf e) (modelRoot e) δ :=
    hImpl (modelOf e) (modelOf_trans e) (modelRoot e) hroot_neg
  obtain ⟨u, hru, huδ⟩ :=
    (sat_fDia (modelOf e) (modelRoot e) δ).mp
      (hStep (modelOf e) (modelOf_trans e) (modelRoot e) hroot_δ)
  rcases u with _ | ⟨⟨bu, su⟩, hsu⟩
  · exact False.elim hru
  · by_cases ht0 : t₀.eval e
    · have hS0 : ¬ HasBranch (fun w => (memSExpr false w).eval e) :=
        no_branch_of_eval_true t₀ t₁ false ht0
      have hS1 : HasBranch (fun w => (memSExpr true w).eval e) :=
        has_branch_of_eval_false t₀ t₁ true (fun h1 => ht₁_iff.mp h1 ht0)
      have hT0 : ¬ HasBranch (fun s => (memTExpr false s).eval e) :=
        no_branch_T0_of_S e hS0 hS1
      have hwf0 := subModel_wf_of_no_branch e false hT0
      obtain ⟨s0, hs0, hsat0⟩ := ht₀_iff.mp ht0
      exact no_inv_in_cwf hStep (subModel e false) (subModel_trans e false) hwf0 ⟨s0, hs0⟩
        ((sat_modelOf_iff_subModel e false δ s0 hs0).mp hsat0)
    · have hS0 : HasBranch (fun w => (memSExpr false w).eval e) :=
        has_branch_of_eval_false t₀ t₁ false ht0
      have hS1 : ¬ HasBranch (fun w => (memSExpr true w).eval e) :=
        no_branch_of_eval_true t₀ t₁ true (ht₁_iff.mpr ht0)
      have hT1 : ¬ HasBranch (fun s => (memTExpr true s).eval e) :=
        no_branch_T1_of_S e hS0 hS1
      have hwf1 := subModel_wf_of_no_branch e true hT1
      cases bu with
      | false => exact ht0 (ht₀_iff.mpr ⟨su, hsu, huδ⟩)
      | true =>
        exact no_inv_in_cwf hStep (subModel e true) (subModel_trans e true) hwf1 ⟨su, hsu⟩
          ((sat_modelOf_iff_subModel e true δ su hsu).mp huδ)

end InfinitaryGlHilbertRefutation

theorem BR.solution :
    ¬ (Boundless.Problems.Curated.InfinitaryGlHilbertCompleteness.Goal) :=
  InfinitaryGlHilbertRefutation.refutation

theorem BR.disproof :
    ¬ (Boundless.Problems.Curated.InfinitaryGlHilbertCompleteness.Goal) :=
  InfinitaryGlHilbertRefutation.refutation
