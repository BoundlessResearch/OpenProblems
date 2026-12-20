/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B122db-SE658): completeness of
full concurrent Kleene algebra (CKA), with both the parallel star and the exchange law.

Source (Tobias Kappé, "An Elementary Proof of the FMP for Kleene Algebra", arXiv:2212.10931v4,
January 2026, Section 6): "Completeness for the full calculus of CKA, including both the parallel
star operator and the exchange law, remains an open question, and it is known that existing
techniques do not generalize to that setting." CKA is due to Hoare, Möller, Struth and Wehrman
(CONCUR 2009). Bi-Kleene algebra (parallel star, no exchange law) is complete for
series-parallel-rational pomset languages (Laurence–Struth 2014); weak CKA (exchange law, no
parallel star) is complete for downward-closed pomset languages (Kappé–Brunet–Silva–Zanasi,
ESOP 2018, arXiv:1710.02787).

What `Goal` states (the positive answer, completeness): over every finite nonempty alphabet
`Fin k`, if two CKA terms denote the same downward-closed series-parallel pomset language, then
their equality is derivable from the CKA axioms.

Modelling choices:
* Terms: `0`, `1`, letters, `+`, sequential `·`, parallel `∥`, sequential star and parallel star.
* `Provable e f` is the least congruence containing: `(+, 0)` an idempotent commutative monoid;
  `(·, 1)` a monoid with `0` annihilating and distributing over `+` on both sides; `(∥, 1)` a
  commutative monoid with `0` annihilating and distributing over `+`; for both stars the unfold
  axioms `1 + e e* ≤ e*` (left and right for `·`; one side for the commutative `∥`) and the least
  fixpoint induction rules `f + e g ≤ g → e* f ≤ g` (and right-hand version for `·`); and the
  exchange law `(e ∥ f)·(g ∥ h) ≤ (e·g) ∥ (f·h)`. Here `e ≤ f` abbreviates `e + f ≡ f`.
* Pomsets are finite labelled partial orders on `Fin size` (not quotiented by isomorphism; the
  semantics below is closed under isomorphism because `Subsumes` contains every isomorphism).
* `SemBKA e` is the series-parallel-rational pomset language of `e` (sequential and parallel
  composition, stars by finite iteration); `SemCKA e` is its downward closure under Gischer's
  subsumption: `P ⊑ Q` iff there is a label-preserving bijection `Q → P` mapping the order of `Q`
  into the order of `P` (so `P` is more sequential). This semantics validates the exchange law.
-/
import Mathlib.Data.Fin.Basic

namespace Boundless.Problems.Curated.FullConcurrentKleeneAlgebraCompleteness

/-- CKA terms over an alphabet `α`. -/
inductive Term (α : Type) where
  | zero : Term α
  | one : Term α
  | atom (a : α) : Term α
  | add (e f : Term α) : Term α
  | seq (e f : Term α) : Term α
  | par (e f : Term α) : Term α
  | seqStar (e : Term α) : Term α
  | parStar (e : Term α) : Term α

/-- Derivability `e ≡ f` from the CKA axioms (`e ≤ f` abbreviates `e + f ≡ f`). -/
inductive Provable {α : Type} : Term α → Term α → Prop where
  | refl (e) : Provable e e
  | symm {e f} : Provable e f → Provable f e
  | trans {e f g} : Provable e f → Provable f g → Provable e g
  | cong_add {e₁ e₂ f₁ f₂} : Provable e₁ e₂ → Provable f₁ f₂ →
      Provable (.add e₁ f₁) (.add e₂ f₂)
  | cong_seq {e₁ e₂ f₁ f₂} : Provable e₁ e₂ → Provable f₁ f₂ →
      Provable (.seq e₁ f₁) (.seq e₂ f₂)
  | cong_par {e₁ e₂ f₁ f₂} : Provable e₁ e₂ → Provable f₁ f₂ →
      Provable (.par e₁ f₁) (.par e₂ f₂)
  | cong_seqStar {e₁ e₂} : Provable e₁ e₂ → Provable (.seqStar e₁) (.seqStar e₂)
  | cong_parStar {e₁ e₂} : Provable e₁ e₂ → Provable (.parStar e₁) (.parStar e₂)
  | add_assoc (e f g) : Provable (.add (.add e f) g) (.add e (.add f g))
  | add_comm (e f) : Provable (.add e f) (.add f e)
  | add_idem (e) : Provable (.add e e) e
  | add_zero (e) : Provable (.add e .zero) e
  | seq_assoc (e f g) : Provable (.seq (.seq e f) g) (.seq e (.seq f g))
  | seq_one_left (e) : Provable (.seq .one e) e
  | seq_one_right (e) : Provable (.seq e .one) e
  | seq_zero_left (e) : Provable (.seq .zero e) .zero
  | seq_zero_right (e) : Provable (.seq e .zero) .zero
  | seq_distrib_left (e f g) : Provable (.seq e (.add f g)) (.add (.seq e f) (.seq e g))
  | seq_distrib_right (e f g) : Provable (.seq (.add e f) g) (.add (.seq e g) (.seq f g))
  | par_assoc (e f g) : Provable (.par (.par e f) g) (.par e (.par f g))
  | par_comm (e f) : Provable (.par e f) (.par f e)
  | par_one_left (e) : Provable (.par .one e) e
  | par_zero_left (e) : Provable (.par .zero e) .zero
  | par_distrib_left (e f g) : Provable (.par e (.add f g)) (.add (.par e f) (.par e g))
  | seqStar_unfold_left (e) :
      Provable (.add (.add .one (.seq e (.seqStar e))) (.seqStar e)) (.seqStar e)
  | seqStar_unfold_right (e) :
      Provable (.add (.add .one (.seq (.seqStar e) e)) (.seqStar e)) (.seqStar e)
  | seqStar_ind_left {e f g} :
      Provable (.add (.add f (.seq e g)) g) g → Provable (.add (.seq (.seqStar e) f) g) g
  | seqStar_ind_right {e f g} :
      Provable (.add (.add f (.seq g e)) g) g → Provable (.add (.seq f (.seqStar e)) g) g
  | parStar_unfold (e) :
      Provable (.add (.add .one (.par e (.parStar e))) (.parStar e)) (.parStar e)
  | parStar_ind {e f g} :
      Provable (.add (.add f (.par e g)) g) g → Provable (.add (.par (.parStar e) f) g) g
  | exchange (e f g h) :
      Provable (.add (.seq (.par e f) (.par g h)) (.par (.seq e g) (.seq f h)))
        (.par (.seq e g) (.seq f h))

/-- A finite labelled partial order (a pomset representative) over `α`. -/
structure LPoset (α : Type) where
  size : Nat
  le : Fin size → Fin size → Prop
  label : Fin size → α
  le_refl : ∀ x, le x x
  le_antisymm : ∀ x y, le x y → le y x → x = y
  le_trans : ∀ x y z, le x y → le y z → le x z

/-- The empty pomset. -/
def LPoset.empty {α : Type} : LPoset α where
  size := 0
  le := fun x _ => Fin.elim0 x
  label := fun x => Fin.elim0 x
  le_refl := fun x => Fin.elim0 x
  le_antisymm := fun x => Fin.elim0 x
  le_trans := fun x => Fin.elim0 x

/-- The one-event pomset labelled `a`. -/
def LPoset.single {α : Type} (a : α) : LPoset α where
  size := 1
  le := fun _ _ => True
  label := fun _ => a
  le_refl := fun _ => trivial
  le_antisymm := fun x y _ _ => by omega
  le_trans := fun _ _ _ _ _ => trivial

/-- Parallel composition: disjoint union, no order between the parts. -/
def LPoset.par {α : Type} (P Q : LPoset α) : LPoset α where
  size := P.size + Q.size
  le := fun x y =>
    if hx : x.val < P.size then
      if hy : y.val < P.size then P.le ⟨x.val, hx⟩ ⟨y.val, hy⟩ else False
    else
      if hy : y.val < P.size then False
      else Q.le ⟨x.val - P.size, by omega⟩ ⟨y.val - P.size, by omega⟩
  label := fun x =>
    if hx : x.val < P.size then P.label ⟨x.val, hx⟩
    else Q.label ⟨x.val - P.size, by omega⟩
  le_refl := fun x => by
    by_cases hx : x.val < P.size
    · simp [hx, P.le_refl]
    · simp [hx, Q.le_refl]
  le_antisymm := fun x y hxy hyx => by
    by_cases hx : x.val < P.size <;> by_cases hy : y.val < P.size
    · simp [hx, hy] at hxy hyx
      have h := P.le_antisymm ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy hyx
      have hv : x.val = y.val := congrArg (fun z : Fin P.size => z.val) h
      exact Fin.ext hv
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy hyx
      have h := Q.le_antisymm ⟨x.val - P.size, by omega⟩ ⟨y.val - P.size, by omega⟩ hxy hyx
      have hv : x.val - P.size = y.val - P.size := congrArg Fin.val h
      exact Fin.ext (by omega)
  le_trans := fun x y z hxy hyz => by
    by_cases hx : x.val < P.size <;> by_cases hy : y.val < P.size <;>
      by_cases hz : z.val < P.size
    · simp [hx, hy] at hxy; simp [hy, hz] at hyz; simp [hx, hz]
      exact P.le_trans _ _ _ hxy hyz
    · simp [hy, hz] at hyz
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · simp [hy, hz] at hyz
    · simp [hx, hy] at hxy; simp [hy, hz] at hyz; simp [hx, hz]
      exact Q.le_trans _ _ _ hxy hyz

/-- Sequential composition: every event of `P` precedes every event of `Q`. -/
def LPoset.seq {α : Type} (P Q : LPoset α) : LPoset α where
  size := P.size + Q.size
  le := fun x y =>
    if hx : x.val < P.size then
      if hy : y.val < P.size then P.le ⟨x.val, hx⟩ ⟨y.val, hy⟩ else True
    else
      if hy : y.val < P.size then False
      else Q.le ⟨x.val - P.size, by omega⟩ ⟨y.val - P.size, by omega⟩
  label := fun x =>
    if hx : x.val < P.size then P.label ⟨x.val, hx⟩
    else Q.label ⟨x.val - P.size, by omega⟩
  le_refl := fun x => by
    by_cases hx : x.val < P.size
    · simp [hx, P.le_refl]
    · simp [hx, Q.le_refl]
  le_antisymm := fun x y hxy hyx => by
    by_cases hx : x.val < P.size <;> by_cases hy : y.val < P.size
    · simp [hx, hy] at hxy hyx
      have h := P.le_antisymm ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy hyx
      have hv : x.val = y.val := congrArg (fun z : Fin P.size => z.val) h
      exact Fin.ext hv
    · simp [hx, hy] at hyx
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy hyx
      have h := Q.le_antisymm ⟨x.val - P.size, by omega⟩ ⟨y.val - P.size, by omega⟩ hxy hyx
      have hv : x.val - P.size = y.val - P.size := congrArg Fin.val h
      exact Fin.ext (by omega)
  le_trans := fun x y z hxy hyz => by
    by_cases hx : x.val < P.size <;> by_cases hy : y.val < P.size <;>
      by_cases hz : z.val < P.size
    · simp [hx, hy] at hxy; simp [hy, hz] at hyz; simp [hx, hz]
      exact P.le_trans _ _ _ hxy hyz
    · simp [hx, hz]
    · simp [hy, hz] at hyz
    · simp [hx, hz]
    · simp [hx, hy] at hxy
    · simp [hx, hy] at hxy
    · simp [hy, hz] at hyz
    · simp [hx, hy] at hxy; simp [hy, hz] at hyz; simp [hx, hz]
      exact Q.le_trans _ _ _ hxy hyz

/-- Gischer subsumption `P ⊑ Q`: a label-preserving bijection `Q → P` mapping the order of `Q`
into the order of `P` (`P` is more sequential than `Q`). -/
def Subsumes {α : Type} (P Q : LPoset α) : Prop :=
  ∃ (φ : Fin Q.size → Fin P.size) (ψ : Fin P.size → Fin Q.size),
    (∀ x, ψ (φ x) = x) ∧
    (∀ y, φ (ψ y) = y) ∧
    (∀ x, P.label (φ x) = Q.label x) ∧
    (∀ x y, Q.le x y → P.le (φ x) (φ y))

/-- Series-parallel-rational pomset language of a term (bi-Kleene algebra semantics). -/
inductive SemBKA {α : Type} : Term α → LPoset α → Prop where
  | one : SemBKA .one LPoset.empty
  | atom (a : α) : SemBKA (.atom a) (LPoset.single a)
  | add_left {e f P} : SemBKA e P → SemBKA (.add e f) P
  | add_right {e f P} : SemBKA f P → SemBKA (.add e f) P
  | seq {e f P Q} : SemBKA e P → SemBKA f Q → SemBKA (.seq e f) (LPoset.seq P Q)
  | par {e f P Q} : SemBKA e P → SemBKA f Q → SemBKA (.par e f) (LPoset.par P Q)
  | seqStar_zero (e) : SemBKA (.seqStar e) LPoset.empty
  | seqStar_step {e P Q} : SemBKA e P → SemBKA (.seqStar e) Q →
      SemBKA (.seqStar e) (LPoset.seq P Q)
  | parStar_zero (e) : SemBKA (.parStar e) LPoset.empty
  | parStar_step {e P Q} : SemBKA e P → SemBKA (.parStar e) Q →
      SemBKA (.parStar e) (LPoset.par P Q)

/-- CKA semantics: the downward closure of `SemBKA e` under subsumption. -/
def SemCKA {α : Type} (e : Term α) (P : LPoset α) : Prop :=
  ∃ Q : LPoset α, SemBKA e Q ∧ Subsumes P Q

/-- Completeness of full CKA: semantic equality implies derivability, over every finite
nonempty alphabet. -/
def Goal : Prop :=
  ∀ k : Nat, 1 ≤ k → ∀ e f : Term (Fin k),
    (∀ P : LPoset (Fin k), SemCKA e P ↔ SemCKA f P) → Provable e f

end Boundless.Problems.Curated.FullConcurrentKleeneAlgebraCompleteness
