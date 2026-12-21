import Boundless.Problems.Curated.IdempotentSemiringCIConverse
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

open Boundless.Problems.Curated.IdempotentSemiringCIConverse Finset

namespace WeakUnion

inductive K
  | bot
  | unit
  | high
  deriving DecidableEq

open K

def plus : K → K → K
  | bot, b => b
  | unit, high => high
  | unit, _ => unit
  | high, _ => high

def times : K → K → K
  | bot, _ => bot
  | unit, b => b
  | high, bot => bot
  | high, _ => high

instance : CommSemiring K where
  zero := bot
  one := unit
  add := plus
  mul := times
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  nsmul := @nsmulRec K ⟨bot⟩ ⟨plus⟩
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_one := by intro a; cases a <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_mul := by intro a; cases a <;> rfl
  mul_zero := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl

instance : Nontrivial K := ⟨bot,unit,by decide⟩

theorem idem (a : K) : a + a = a := by cases a <;> rfl

def prem : CIStmt 3 where
  X := ∅
  Y := {0}
  Z := {1,2}
  disjXY := by decide
  disjXZ := by decide
  disjYZ := by decide

def concl : CIStmt 3 where
  X := {2}
  Y := {0}
  Z := {1}
  disjXY := by decide
  disjXZ := by decide
  disjYZ := by decide

theorem boolean : ImpliesB [prem] concl := by
  intro d _ R allP t
  have p := allP prem (by simp) t
  simp only [prem,concl,empty_union] at p ⊢
  constructor
  · rintro ⟨⟨u,hu,f⟩,_⟩
    constructor
    · exact ⟨u,hu, fun i hi => f i (by simp at hi ⊢; tauto)⟩
    · exact ⟨u,hu, fun i hi => f i (by simp at hi ⊢; tauto)⟩
  · rintro ⟨⟨u,hu,f⟩,⟨v,hv,g⟩⟩
    have e := p.mpr ⟨⟨u,hu, fun i hi => f i (by simp at hi ⊢; tauto)⟩,
      ⟨v,hv, fun i hi => g i (by simp at hi ⊢; tauto)⟩⟩
    obtain ⟨w,hw,h⟩ := e.1
    exact ⟨⟨w,hw, fun i hi => h i (by simp at hi ⊢; tauto)⟩,
      ⟨u,hu, fun i hi => f i (by simp at hi ⊢; tauto)⟩⟩

def rel (t : Fin 3 → Fin 2) : K :=
  if t 2 = 1 ∨ (t 0 = 0 ∧ t 1 = 0) then high else unit

set_option maxHeartbeats 4000000

theorem holds : SatisfiesK rel prem := by
  unfold SatisfiesK
  decide +kernel

theorem fails : ¬ SatisfiesK rel concl := by
  intro h
  have a := h (fun i => if i = 2 then 0 else 1)
  revert a
  decide +kernel

end WeakUnion

open WeakUnion

theorem BR.solution : ¬ (Boundless.Problems.Curated.IdempotentSemiringCIConverse.Goal) := by
  intro goal
  apply fails
  apply goal K idem 3 [prem] concl boolean 2 (by decide) rel
  intro s hs
  rw [List.mem_singleton.mp hs]
  exact holds
