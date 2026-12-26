import Boundless.Problems.Curated.RelevantLogicBCraigInterpolation

open Boundless.Problems.Curated.RelevantLogicBCraigInterpolation

namespace RelevantLogicBCraigInterpolationProof

section HilbertB

def Equiv (A B : Form) : Prop :=
  Prov (.imp A B) ∧ Prov (.imp B A)

theorem Equiv.refl (A : Form) : Equiv A A :=
  ⟨Prov.id A, Prov.id A⟩

theorem Equiv.symm {A B : Form} (h : Equiv A B) : Equiv B A :=
  ⟨h.2, h.1⟩

theorem imp_trans {A B C : Form} (h1 : Prov (.imp A B)) (h2 : Prov (.imp B C)) :
    Prov (.imp A C) :=
  Prov.mp h2 (Prov.affix h1 (Prov.id C))

theorem Equiv.trans {A B C : Form} (h1 : Equiv A B) (h2 : Equiv B C) : Equiv A C :=
  ⟨imp_trans h1.1 h2.1, imp_trans h2.2 h1.2⟩

theorem conjIntro_rule {A B C : Form} (h1 : Prov (.imp A B)) (h2 : Prov (.imp A C)) :
    Prov (.imp A (.conj B C)) :=
  Prov.mp (Prov.adj h1 h2) (Prov.conjIntro A B C)

theorem disjElim_rule {A B C : Form} (h1 : Prov (.imp A C)) (h2 : Prov (.imp B C)) :
    Prov (.imp (.disj A B) C) :=
  Prov.mp (Prov.adj h1 h2) (Prov.disjElim A B C)

theorem conj_mono {A B C D : Form} (h1 : Prov (.imp A C)) (h2 : Prov (.imp B D)) :
    Prov (.imp (.conj A B) (.conj C D)) :=
  conjIntro_rule (imp_trans (Prov.conjElimL A B) h1) (imp_trans (Prov.conjElimR A B) h2)

theorem disj_mono {A B C D : Form} (h1 : Prov (.imp A C)) (h2 : Prov (.imp B D)) :
    Prov (.imp (.disj A B) (.disj C D)) :=
  disjElim_rule (imp_trans h1 (Prov.disjIntroL C D)) (imp_trans h2 (Prov.disjIntroR C D))

theorem Equiv.conj {A B C D : Form} (h1 : Equiv A C) (h2 : Equiv B D) :
    Equiv (.conj A B) (.conj C D) :=
  ⟨conj_mono h1.1 h2.1, conj_mono h1.2 h2.2⟩

theorem Equiv.disj {A B C D : Form} (h1 : Equiv A C) (h2 : Equiv B D) :
    Equiv (.disj A B) (.disj C D) :=
  ⟨disj_mono h1.1 h2.1, disj_mono h1.2 h2.2⟩

theorem Equiv.neg {A B : Form} (h : Equiv A B) : Equiv (.neg A) (.neg B) :=
  ⟨Prov.contrap h.2, Prov.contrap h.1⟩

theorem conj_comm (A B : Form) : Prov (.imp (.conj A B) (.conj B A)) :=
  conjIntro_rule (Prov.conjElimR A B) (Prov.conjElimL A B)

theorem disj_comm (A B : Form) : Prov (.imp (.disj A B) (.disj B A)) :=
  disjElim_rule (Prov.disjIntroR B A) (Prov.disjIntroL B A)

theorem conj_assoc_lr (A B C : Form) :
    Prov (.imp (.conj (.conj A B) C) (.conj A (.conj B C))) :=
  conjIntro_rule
    (imp_trans (Prov.conjElimL (.conj A B) C) (Prov.conjElimL A B))
    (conjIntro_rule
      (imp_trans (Prov.conjElimL (.conj A B) C) (Prov.conjElimR A B))
      (Prov.conjElimR (.conj A B) C))

theorem conj_assoc_rl (A B C : Form) :
    Prov (.imp (.conj A (.conj B C)) (.conj (.conj A B) C)) :=
  conjIntro_rule
    (conjIntro_rule
      (Prov.conjElimL A (.conj B C))
      (imp_trans (Prov.conjElimR A (.conj B C)) (Prov.conjElimL B C)))
    (imp_trans (Prov.conjElimR A (.conj B C)) (Prov.conjElimR B C))

theorem disj_assoc_lr (A B C : Form) :
    Prov (.imp (.disj (.disj A B) C) (.disj A (.disj B C))) :=
  disjElim_rule
    (disjElim_rule
      (Prov.disjIntroL A (.disj B C))
      (imp_trans (Prov.disjIntroL B C) (Prov.disjIntroR A (.disj B C))))
    (imp_trans (Prov.disjIntroR B C) (Prov.disjIntroR A (.disj B C)))

theorem disj_assoc_rl (A B C : Form) :
    Prov (.imp (.disj A (.disj B C)) (.disj (.disj A B) C)) :=
  disjElim_rule
    (imp_trans (Prov.disjIntroL A B) (Prov.disjIntroL (.disj A B) C))
    (disjElim_rule
      (imp_trans (Prov.disjIntroR A B) (Prov.disjIntroL (.disj A B) C))
      (Prov.disjIntroR (.disj A B) C))

theorem distrib_left_equiv (A B C : Form) :
    Equiv (.conj A (.disj B C)) (.disj (.conj A B) (.conj A C)) :=
  ⟨Prov.distrib A B C,
   disjElim_rule
     (conj_mono (Prov.id A) (Prov.disjIntroL B C))
     (conj_mono (Prov.id A) (Prov.disjIntroR B C))⟩

theorem distrib_right_equiv (A B C : Form) :
    Equiv (.conj (.disj A B) C) (.disj (.conj A C) (.conj B C)) :=
  ⟨imp_trans (conj_comm (.disj A B) C)
     (imp_trans (Prov.distrib C A B) (disj_mono (conj_comm C A) (conj_comm C B))),
   disjElim_rule
     (conj_mono (Prov.disjIntroL A B) (Prov.id C))
     (conj_mono (Prov.disjIntroR A B) (Prov.id C))⟩

theorem neg_conj_to_disj_neg (A B : Form) :
    Prov (.imp (.neg (.conj A B)) (.disj (.neg A) (.neg B))) := by
  have h1 : Prov (.imp (.neg (.disj (.neg A) (.neg B))) A) :=
    imp_trans (Prov.contrap (Prov.disjIntroL (.neg A) (.neg B))) (Prov.dne A)
  have h2 : Prov (.imp (.neg (.disj (.neg A) (.neg B))) B) :=
    imp_trans (Prov.contrap (Prov.disjIntroR (.neg A) (.neg B))) (Prov.dne B)
  have h3 : Prov (.imp (.neg (.disj (.neg A) (.neg B))) (.conj A B)) :=
    conjIntro_rule h1 h2
  exact imp_trans (Prov.contrap h3) (Prov.dne (.disj (.neg A) (.neg B)))

theorem disj_neg_to_neg_conj (A B : Form) :
    Prov (.imp (.disj (.neg A) (.neg B)) (.neg (.conj A B))) :=
  disjElim_rule (Prov.contrap (Prov.conjElimL A B)) (Prov.contrap (Prov.conjElimR A B))

theorem neg_conj_equiv (A B : Form) :
    Equiv (.neg (.conj A B)) (.disj (.neg A) (.neg B)) :=
  ⟨neg_conj_to_disj_neg A B, disj_neg_to_neg_conj A B⟩

theorem neg_disj_to_conj_neg (A B : Form) :
    Prov (.imp (.neg (.disj A B)) (.conj (.neg A) (.neg B))) :=
  conjIntro_rule (Prov.contrap (Prov.disjIntroL A B)) (Prov.contrap (Prov.disjIntroR A B))

theorem conj_neg_to_neg_disj (A B : Form) :
    Prov (.imp (.conj (.neg A) (.neg B)) (.neg (.disj A B))) := by
  have h1 : Prov (.imp A (.neg (.conj (.neg A) (.neg B)))) :=
    imp_trans (Prov.dni A) (Prov.contrap (Prov.conjElimL (.neg A) (.neg B)))
  have h2 : Prov (.imp B (.neg (.conj (.neg A) (.neg B)))) :=
    imp_trans (Prov.dni B) (Prov.contrap (Prov.conjElimR (.neg A) (.neg B)))
  have h3 : Prov (.imp (.disj A B) (.neg (.conj (.neg A) (.neg B)))) :=
    disjElim_rule h1 h2
  exact imp_trans (Prov.dni (.conj (.neg A) (.neg B))) (Prov.contrap h3)

theorem neg_disj_equiv (A B : Form) :
    Equiv (.neg (.disj A B)) (.conj (.neg A) (.neg B)) :=
  ⟨neg_disj_to_conj_neg A B, conj_neg_to_neg_disj A B⟩

theorem neg_neg_equiv (A : Form) : Equiv (.neg (.neg A)) A :=
  ⟨Prov.dne A, Prov.dni A⟩

end HilbertB

section ListConnectives

def impDepth : Form → Nat
  | .atom _ => 0
  | .neg A => impDepth A
  | .conj A B => max (impDepth A) (impDepth B)
  | .disj A B => max (impDepth A) (impDepth B)
  | .imp A B => max (impDepth A) (impDepth B) + 1

theorem map_ne_nil {α β : Type} {f : α → β} {l : List α} (h : l ≠ []) : l.map f ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => exact List.cons_ne_nil _ _

theorem nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n :=
  fun n => Nat.strongRecOn n h

def conjForm : List Form → Form
  | [] => .atom 0
  | [A] => A
  | A :: B :: rest => .conj A (conjForm (B :: rest))

def disjForm : List Form → Form
  | [] => .atom 0
  | [A] => A
  | A :: B :: rest => .disj A (disjForm (B :: rest))

theorem conjForm_le_mem : ∀ {l : List Form} {A : Form}, A ∈ l → Prov (.imp (conjForm l) A)
  | [], _, h => nomatch h
  | [B], A, h => by
      simp only [List.mem_singleton] at h
      subst h
      exact Prov.id A
  | B :: C :: rest, A, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Prov.conjElimL A (conjForm (C :: rest))
      · exact imp_trans (Prov.conjElimR B (conjForm (C :: rest))) (conjForm_le_mem hmem)

theorem le_conjForm : ∀ {l : List Form} {X : Form},
    l ≠ [] → (∀ A ∈ l, Prov (.imp X A)) → Prov (.imp X (conjForm l))
  | [], _, hne, _ => absurd rfl hne
  | [A], _, _, h => h A (List.mem_cons_self ..)
  | A :: B :: rest, _, _, h =>
      conjIntro_rule
        (h A (List.mem_cons_self ..))
        (le_conjForm (List.cons_ne_nil B rest) (fun Y hY => h Y (List.mem_cons_of_mem A hY)))

theorem mem_le_disjForm : ∀ {l : List Form} {A : Form}, A ∈ l → Prov (.imp A (disjForm l))
  | [], _, h => nomatch h
  | [B], A, h => by
      simp only [List.mem_singleton] at h
      subst h
      exact Prov.id A
  | B :: C :: rest, A, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Prov.disjIntroL A (disjForm (C :: rest))
      · exact imp_trans (mem_le_disjForm hmem) (Prov.disjIntroR B (disjForm (C :: rest)))

theorem disjForm_le : ∀ {l : List Form} {X : Form},
    l ≠ [] → (∀ A ∈ l, Prov (.imp A X)) → Prov (.imp (disjForm l) X)
  | [], _, hne, _ => absurd rfl hne
  | [A], _, _, h => h A (List.mem_cons_self ..)
  | A :: B :: rest, _, _, h =>
      disjElim_rule
        (h A (List.mem_cons_self ..))
        (disjForm_le (List.cons_ne_nil B rest) (fun Y hY => h Y (List.mem_cons_of_mem A hY)))

theorem conjForm_atoms_subset : ∀ {l : List Form} {v : Nat},
    l ≠ [] → v ∈ (conjForm l).atoms → ∃ A ∈ l, v ∈ A.atoms
  | [], _, hne, _ => absurd rfl hne
  | [A], v, _, hv => ⟨A, List.mem_cons_self .., hv⟩
  | A :: B :: rest, v, _, hv => by
      simp only [conjForm, Form.atoms, List.mem_append] at hv
      rcases hv with hvA | hvRest
      · exact ⟨A, List.mem_cons_self .., hvA⟩
      · obtain ⟨Y, hY, hvY⟩ := conjForm_atoms_subset (List.cons_ne_nil B rest) hvRest
        exact ⟨Y, List.mem_cons_of_mem A hY, hvY⟩

theorem disjForm_atoms_subset : ∀ {l : List Form} {v : Nat},
    l ≠ [] → v ∈ (disjForm l).atoms → ∃ A ∈ l, v ∈ A.atoms
  | [], _, hne, _ => absurd rfl hne
  | [A], v, _, hv => ⟨A, List.mem_cons_self .., hv⟩
  | A :: B :: rest, v, _, hv => by
      simp only [disjForm, Form.atoms, List.mem_append] at hv
      rcases hv with hvA | hvRest
      · exact ⟨A, List.mem_cons_self .., hvA⟩
      · obtain ⟨Y, hY, hvY⟩ := disjForm_atoms_subset (List.cons_ne_nil B rest) hvRest
        exact ⟨Y, List.mem_cons_of_mem A hY, hvY⟩

theorem conjForm_impDepth_le : ∀ {l : List Form} {k : Nat},
    l ≠ [] → (∀ A ∈ l, impDepth A ≤ k) → impDepth (conjForm l) ≤ k
  | [], _, hne, _ => absurd rfl hne
  | [A], _, _, h => h A (List.mem_cons_self ..)
  | A :: B :: rest, k, _, h => by
      simp only [conjForm, impDepth]
      have h1 := h A (List.mem_cons_self ..)
      have h2 := conjForm_impDepth_le (List.cons_ne_nil B rest)
        (fun Y hY => h Y (List.mem_cons_of_mem A hY))
      omega

theorem disjForm_impDepth_le : ∀ {l : List Form} {k : Nat},
    l ≠ [] → (∀ A ∈ l, impDepth A ≤ k) → impDepth (disjForm l) ≤ k
  | [], _, hne, _ => absurd rfl hne
  | [A], _, _, h => h A (List.mem_cons_self ..)
  | A :: B :: rest, k, _, h => by
      simp only [disjForm, impDepth]
      have h1 := h A (List.mem_cons_self ..)
      have h2 := disjForm_impDepth_le (List.cons_ne_nil B rest)
        (fun Y hY => h Y (List.mem_cons_of_mem A hY))
      omega

theorem conjForm_append {l1 l2 : List Form} (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    Equiv (.conj (conjForm l1) (conjForm l2)) (conjForm (l1 ++ l2)) := by
  constructor
  · apply le_conjForm (by intro h; exact h1 (List.append_eq_nil_iff.mp h).1)
    intro A hA
    rcases List.mem_append.mp hA with hA1 | hA2
    · exact imp_trans (Prov.conjElimL _ _) (conjForm_le_mem hA1)
    · exact imp_trans (Prov.conjElimR _ _) (conjForm_le_mem hA2)
  · apply conjIntro_rule
    · apply le_conjForm h1
      intro A hA
      exact conjForm_le_mem (List.mem_append_left l2 hA)
    · apply le_conjForm h2
      intro A hA
      exact conjForm_le_mem (List.mem_append_right l1 hA)

theorem disjForm_append {l1 l2 : List Form} (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    Equiv (.disj (disjForm l1) (disjForm l2)) (disjForm (l1 ++ l2)) := by
  constructor
  · apply disjElim_rule
    · apply disjForm_le h1
      intro A hA
      exact mem_le_disjForm (List.mem_append_left l2 hA)
    · apply disjForm_le h2
      intro A hA
      exact mem_le_disjForm (List.mem_append_right l1 hA)
  · apply disjForm_le (by intro h; exact h1 (List.append_eq_nil_iff.mp h).1)
    intro A hA
    rcases List.mem_append.mp hA with hA1 | hA2
    · exact imp_trans (mem_le_disjForm hA1) (Prov.disjIntroL _ _)
    · exact imp_trans (mem_le_disjForm hA2) (Prov.disjIntroR _ _)

theorem neg_conjForm_equiv : ∀ {l : List Form}, l ≠ [] →
    Equiv (.neg (conjForm l)) (disjForm (l.map Form.neg))
  | [], hne => absurd rfl hne
  | [A], _ => Equiv.refl (.neg A)
  | A :: B :: rest, _ =>
      Equiv.trans (neg_conj_equiv A (conjForm (B :: rest)))
        (Equiv.disj (Equiv.refl (.neg A)) (neg_conjForm_equiv (List.cons_ne_nil B rest)))

theorem neg_disjForm_equiv : ∀ {l : List Form}, l ≠ [] →
    Equiv (.neg (disjForm l)) (conjForm (l.map Form.neg))
  | [], hne => absurd rfl hne
  | [A], _ => Equiv.refl (.neg A)
  | A :: B :: rest, _ =>
      Equiv.trans (neg_disj_equiv A (disjForm (B :: rest)))
        (Equiv.conj (Equiv.refl (.neg A)) (neg_disjForm_equiv (List.cons_ne_nil B rest)))

theorem conj_disjForm_left (A : Form) : ∀ {l : List Form}, l ≠ [] →
    Equiv (.conj A (disjForm l)) (disjForm (l.map (fun B => .conj A B)))
  | [], hne => absurd rfl hne
  | [B], _ => Equiv.refl (.conj A B)
  | B :: C :: rest, _ =>
      Equiv.trans (distrib_left_equiv A B (disjForm (C :: rest)))
        (Equiv.disj (Equiv.refl (.conj A B)) (conj_disjForm_left A (List.cons_ne_nil C rest)))

theorem conj_disjForm_right (B : Form) : ∀ {l : List Form}, l ≠ [] →
    Equiv (.conj (disjForm l) B) (disjForm (l.map (fun A => .conj A B)))
  | [], hne => absurd rfl hne
  | [A], _ => Equiv.refl (.conj A B)
  | A :: C :: rest, _ =>
      Equiv.trans (distrib_right_equiv A (disjForm (C :: rest)) B)
        (Equiv.disj (Equiv.refl (.conj A B)) (conj_disjForm_right B (List.cons_ne_nil C rest)))

theorem disjForm_map_equiv {α : Type} {f g : α → Form} :
    ∀ {l : List α}, l ≠ [] → (∀ a ∈ l, Equiv (f a) (g a)) →
      Equiv (disjForm (l.map f)) (disjForm (l.map g))
  | [], hne, _ => absurd rfl hne
  | [a], _, h => h a (List.mem_cons_self ..)
  | a :: b :: rest, _, h =>
      Equiv.disj (h a (List.mem_cons_self ..))
        (disjForm_map_equiv (List.cons_ne_nil b rest) (fun x hx => h x (List.mem_cons_of_mem a hx)))

theorem conjForm_map_equiv {α : Type} {f g : α → Form} :
    ∀ {l : List α}, l ≠ [] → (∀ a ∈ l, Equiv (f a) (g a)) →
      Equiv (conjForm (l.map f)) (conjForm (l.map g))
  | [], hne, _ => absurd rfl hne
  | [a], _, h => h a (List.mem_cons_self ..)
  | a :: b :: rest, _, h =>
      Equiv.conj (h a (List.mem_cons_self ..))
        (conjForm_map_equiv (List.cons_ne_nil b rest) (fun x hx => h x (List.mem_cons_of_mem a hx)))

end ListConnectives

section LiteralsAndNormalForms

inductive Lit where
  | posAtom (n : Nat)
  | negAtom (n : Nat)
  | posImp (X Y : Form)
  | negImp (X Y : Form)

def Lit.toForm : Lit → Form
  | .posAtom n => .atom n
  | .negAtom n => .neg (.atom n)
  | .posImp X Y => .imp X Y
  | .negImp X Y => .neg (.imp X Y)

def Lit.neg : Lit → Lit
  | .posAtom n => .negAtom n
  | .negAtom n => .posAtom n
  | .posImp X Y => .negImp X Y
  | .negImp X Y => .posImp X Y

theorem Lit.neg_equiv (l : Lit) : Equiv (.neg l.toForm) (Lit.neg l).toForm := by
  cases l with
  | posAtom n => exact Equiv.refl (.neg (.atom n))
  | negAtom n => exact neg_neg_equiv (.atom n)
  | posImp X Y => exact Equiv.refl (.neg (.imp X Y))
  | negImp X Y => exact neg_neg_equiv (.imp X Y)

theorem Lit.neg_atoms (l : Lit) : (Lit.neg l).toForm.atoms = l.toForm.atoms := by
  cases l <;> rfl

theorem Lit.neg_impDepth (l : Lit) : impDepth (Lit.neg l).toForm = impDepth l.toForm := by
  cases l <;> rfl

def clauseConj (Γ : List Lit) : Form := conjForm (Γ.map Lit.toForm)
def clauseDisj (Δ : List Lit) : Form := disjForm (Δ.map Lit.toForm)
def dnfForm (cs : List (List Lit)) : Form := disjForm (cs.map clauseConj)
def cnfForm (cs : List (List Lit)) : Form := conjForm (cs.map clauseDisj)

def crossAppend (xs ys : List (List Lit)) : List (List Lit) :=
  xs.flatMap (fun c1 => ys.map (fun c2 => c1 ++ c2))

def toDNF : Bool → Form → List (List Lit)
  | true, .atom n => [[.posAtom n]]
  | false, .atom n => [[.negAtom n]]
  | true, .imp X Y => [[.posImp X Y]]
  | false, .imp X Y => [[.negImp X Y]]
  | pol, .neg A => toDNF (!pol) A
  | true, .disj A B => toDNF true A ++ toDNF true B
  | false, .conj A B => toDNF false A ++ toDNF false B
  | true, .conj A B => crossAppend (toDNF true A) (toDNF true B)
  | false, .disj A B => crossAppend (toDNF false A) (toDNF false B)

def toCNF (F : Form) : List (List Lit) :=
  (toDNF false F).map (fun c => c.map Lit.neg)

theorem crossAppend_ne_nil {xs ys : List (List Lit)} (hx : xs ≠ []) (hy : ys ≠ []) :
    crossAppend xs ys ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hx
  | cons c1 rest =>
      cases ys with
      | nil => exact absurd rfl hy
      | cons c2 rest2 =>
          simp [crossAppend]

theorem mem_crossAppend {xs ys : List (List Lit)} {c : List Lit} :
    c ∈ crossAppend xs ys ↔ ∃ c1 ∈ xs, ∃ c2 ∈ ys, c = c1 ++ c2 := by
  simp only [crossAppend, List.mem_flatMap, List.mem_map]
  constructor
  · intro ⟨c1, hc1, c2, hc2, h⟩
    exact ⟨c1, hc1, c2, hc2, h.symm⟩
  · intro ⟨c1, hc1, c2, hc2, h⟩
    exact ⟨c1, hc1, c2, hc2, h.symm⟩

theorem toDNF_nonempty (pol : Bool) (F : Form) :
    toDNF pol F ≠ [] ∧ ∀ c ∈ toDNF pol F, c ≠ [] := by
  induction F generalizing pol with
  | atom n =>
      cases pol <;> simp [toDNF]
  | imp X Y =>
      cases pol <;> simp [toDNF]
  | neg A ih =>
      cases pol <;> exact ih _
  | conj A B ihA ihB =>
      cases pol with
      | true =>
          have hA := ihA true
          have hB := ihB true
          refine ⟨crossAppend_ne_nil hA.1 hB.1, ?_⟩
          intro c hc
          obtain ⟨c1, hc1, c2, _, rfl⟩ := mem_crossAppend.mp hc
          intro heq
          exact hA.2 c1 hc1 (List.append_eq_nil_iff.mp heq).1
      | false =>
          have hA := ihA false
          have hB := ihB false
          refine ⟨by intro h; exact hA.1 (List.append_eq_nil_iff.mp h).1, ?_⟩
          intro c hc
          rcases List.mem_append.mp hc with hcA | hcB
          · exact hA.2 c hcA
          · exact hB.2 c hcB
  | disj A B ihA ihB =>
      cases pol with
      | true =>
          have hA := ihA true
          have hB := ihB true
          refine ⟨by intro h; exact hA.1 (List.append_eq_nil_iff.mp h).1, ?_⟩
          intro c hc
          rcases List.mem_append.mp hc with hcA | hcB
          · exact hA.2 c hcA
          · exact hB.2 c hcB
      | false =>
          have hA := ihA false
          have hB := ihB false
          refine ⟨crossAppend_ne_nil hA.1 hB.1, ?_⟩
          intro c hc
          obtain ⟨c1, hc1, c2, _, rfl⟩ := mem_crossAppend.mp hc
          intro heq
          exact hA.2 c1 hc1 (List.append_eq_nil_iff.mp heq).1

theorem dnfForm_append {xs ys : List (List Lit)} (hx : xs ≠ []) (hy : ys ≠ []) :
    Equiv (.disj (dnfForm xs) (dnfForm ys)) (dnfForm (xs ++ ys)) := by
  simp only [dnfForm, List.map_append]
  exact disjForm_append (map_ne_nil hx) (map_ne_nil hy)

theorem clauseConj_append {c1 c2 : List Lit} (h1 : c1 ≠ []) (h2 : c2 ≠ []) :
    Equiv (.conj (clauseConj c1) (clauseConj c2)) (clauseConj (c1 ++ c2)) := by
  simp only [clauseConj, List.map_append]
  exact conjForm_append (map_ne_nil h1) (map_ne_nil h2)

theorem dnfForm_crossAppend_single (c1 : List Lit) (hc1 : c1 ≠ [])
    {ys : List (List Lit)} (hy : ys ≠ []) (hyne : ∀ c2 ∈ ys, c2 ≠ []) :
    Equiv (.conj (clauseConj c1) (dnfForm ys)) (dnfForm (ys.map (fun c2 => c1 ++ c2))) := by
  have h1 := conj_disjForm_left (clauseConj c1) (map_ne_nil (f := clauseConj) hy)
  simp only [List.map_map] at h1
  have h2 : Equiv (disjForm (ys.map (fun c2 => .conj (clauseConj c1) (clauseConj c2))))
      (disjForm (ys.map (fun c2 => clauseConj (c1 ++ c2)))) :=
    disjForm_map_equiv hy (fun c2 hc2 => clauseConj_append hc1 (hyne c2 hc2))
  simp only [dnfForm, List.map_map]
  exact Equiv.trans h1 h2

theorem dnfForm_crossAppend :
    ∀ {xs ys : List (List Lit)}, xs ≠ [] → (∀ c1 ∈ xs, c1 ≠ []) →
      ys ≠ [] → (∀ c2 ∈ ys, c2 ≠ []) →
      Equiv (.conj (dnfForm xs) (dnfForm ys)) (dnfForm (crossAppend xs ys))
  | [], _, hx, _, _, _ => absurd rfl hx
  | [c1], ys, _, hxne, hy, hyne => by
      have hc1 : c1 ≠ [] := hxne c1 (List.mem_cons_self ..)
      have h : crossAppend [c1] ys = ys.map (fun c2 => c1 ++ c2) := by
        simp [crossAppend]
      rw [h]
      exact dnfForm_crossAppend_single c1 hc1 hy hyne
  | c1 :: c2 :: rest, ys, _, hxne, hy, hyne => by
      have hc1 : c1 ≠ [] := hxne c1 (List.mem_cons_self ..)
      have hrest_ne : c2 :: rest ≠ [] := List.cons_ne_nil c2 rest
      have hrest_el : ∀ c ∈ c2 :: rest, c ≠ [] :=
        fun c hc => hxne c (List.mem_cons_of_mem c1 hc)
      have hstep : crossAppend (c1 :: c2 :: rest) ys =
          ys.map (fun y => c1 ++ y) ++ crossAppend (c2 :: rest) ys := by
        simp [crossAppend]
      rw [hstep]
      have h1 : Equiv (.conj (dnfForm (c1 :: c2 :: rest)) (dnfForm ys))
          (.disj (.conj (clauseConj c1) (dnfForm ys))
                 (.conj (dnfForm (c2 :: rest)) (dnfForm ys))) :=
        distrib_right_equiv (clauseConj c1) (dnfForm (c2 :: rest)) (dnfForm ys)
      have h2 := dnfForm_crossAppend_single c1 hc1 hy hyne
      have h3 := dnfForm_crossAppend hrest_ne hrest_el hy hyne
      have h4 := dnfForm_append
        (map_ne_nil (f := fun y => c1 ++ y) hy)
        (crossAppend_ne_nil hrest_ne hy)
      exact Equiv.trans h1 (Equiv.trans (Equiv.disj h2 h3) h4)

theorem toDNF_equiv (pol : Bool) (F : Form) :
    Equiv (if pol then F else .neg F) (dnfForm (toDNF pol F)) := by
  induction F generalizing pol with
  | atom n =>
      cases pol <;> exact Equiv.refl _
  | imp X Y =>
      cases pol <;> exact Equiv.refl _
  | neg A ih =>
      cases pol with
      | true => exact ih false
      | false => exact Equiv.trans (neg_neg_equiv A) (ih true)
  | disj A B ihA ihB =>
      cases pol with
      | true =>
          have hA := ihA true
          have hB := ihB true
          have hneA := (toDNF_nonempty true A).1
          have hneB := (toDNF_nonempty true B).1
          exact Equiv.trans (Equiv.disj hA hB) (dnfForm_append hneA hneB)
      | false =>
          have hA := ihA false
          have hB := ihB false
          have hneA := toDNF_nonempty false A
          have hneB := toDNF_nonempty false B
          exact Equiv.trans (neg_disj_equiv A B)
            (Equiv.trans (Equiv.conj hA hB) (dnfForm_crossAppend hneA.1 hneA.2 hneB.1 hneB.2))
  | conj A B ihA ihB =>
      cases pol with
      | true =>
          have hA := ihA true
          have hB := ihB true
          have hneA := toDNF_nonempty true A
          have hneB := toDNF_nonempty true B
          exact Equiv.trans (Equiv.conj hA hB) (dnfForm_crossAppend hneA.1 hneA.2 hneB.1 hneB.2)
      | false =>
          have hA := ihA false
          have hB := ihB false
          have hneA := (toDNF_nonempty false A).1
          have hneB := (toDNF_nonempty false B).1
          exact Equiv.trans (neg_conj_equiv A B)
            (Equiv.trans (Equiv.disj hA hB) (dnfForm_append hneA hneB))

theorem toDNF_atoms (pol : Bool) (F : Form) :
    ∀ c ∈ toDNF pol F, ∀ l ∈ c, ∀ v ∈ l.toForm.atoms, v ∈ F.atoms := by
  induction F generalizing pol with
  | atom n =>
      cases pol <;> intro c hc l hl v hv <;> simp_all [toDNF, Lit.toForm, Form.atoms]
  | imp X Y =>
      cases pol <;> intro c hc l hl v hv <;> simp_all [toDNF, Lit.toForm, Form.atoms]
  | neg A ih =>
      cases pol <;> exact ih _
  | disj A B ihA ihB =>
      cases pol with
      | true =>
          intro c hc l hl v hv
          simp only [Form.atoms, List.mem_append]
          rcases List.mem_append.mp hc with hcA | hcB
          · exact Or.inl (ihA true c hcA l hl v hv)
          · exact Or.inr (ihB true c hcB l hl v hv)
      | false =>
          intro c hc l hl v hv
          simp only [Form.atoms, List.mem_append]
          obtain ⟨c1, hc1, c2, hc2, rfl⟩ := mem_crossAppend.mp hc
          rcases List.mem_append.mp hl with hl1 | hl2
          · exact Or.inl (ihA false c1 hc1 l hl1 v hv)
          · exact Or.inr (ihB false c2 hc2 l hl2 v hv)
  | conj A B ihA ihB =>
      cases pol with
      | true =>
          intro c hc l hl v hv
          simp only [Form.atoms, List.mem_append]
          obtain ⟨c1, hc1, c2, hc2, rfl⟩ := mem_crossAppend.mp hc
          rcases List.mem_append.mp hl with hl1 | hl2
          · exact Or.inl (ihA true c1 hc1 l hl1 v hv)
          · exact Or.inr (ihB true c2 hc2 l hl2 v hv)
      | false =>
          intro c hc l hl v hv
          simp only [Form.atoms, List.mem_append]
          rcases List.mem_append.mp hc with hcA | hcB
          · exact Or.inl (ihA false c hcA l hl v hv)
          · exact Or.inr (ihB false c hcB l hl v hv)

theorem toDNF_impDepth (pol : Bool) (F : Form) :
    ∀ c ∈ toDNF pol F, ∀ l ∈ c, impDepth l.toForm ≤ impDepth F := by
  induction F generalizing pol with
  | atom n =>
      cases pol <;> intro c hc l hl <;> simp_all [toDNF, Lit.toForm, impDepth]
  | imp X Y =>
      cases pol <;> intro c hc l hl <;> simp_all [toDNF, Lit.toForm, impDepth]
  | neg A ih =>
      cases pol <;> exact ih _
  | disj A B ihA ihB =>
      cases pol with
      | true =>
          intro c hc l hl
          simp only [impDepth]
          rcases List.mem_append.mp hc with hcA | hcB
          · have h := ihA true c hcA l hl; omega
          · have h := ihB true c hcB l hl; omega
      | false =>
          intro c hc l hl
          simp only [impDepth]
          obtain ⟨c1, hc1, c2, hc2, rfl⟩ := mem_crossAppend.mp hc
          rcases List.mem_append.mp hl with hl1 | hl2
          · have h := ihA false c1 hc1 l hl1; omega
          · have h := ihB false c2 hc2 l hl2; omega
  | conj A B ihA ihB =>
      cases pol with
      | true =>
          intro c hc l hl
          simp only [impDepth]
          obtain ⟨c1, hc1, c2, hc2, rfl⟩ := mem_crossAppend.mp hc
          rcases List.mem_append.mp hl with hl1 | hl2
          · have h := ihA true c1 hc1 l hl1; omega
          · have h := ihB true c2 hc2 l hl2; omega
      | false =>
          intro c hc l hl
          simp only [impDepth]
          rcases List.mem_append.mp hc with hcA | hcB
          · have h := ihA false c hcA l hl; omega
          · have h := ihB false c hcB l hl; omega

theorem toCNF_nonempty (F : Form) :
    toCNF F ≠ [] ∧ ∀ c ∈ toCNF F, c ≠ [] := by
  have h := toDNF_nonempty false F
  refine ⟨map_ne_nil h.1, ?_⟩
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact map_ne_nil (h.2 c0 hc0)

theorem toCNF_equiv (F : Form) : Equiv F (cnfForm (toCNF F)) := by
  have hne := toDNF_nonempty false F
  have h1 : Equiv F (.neg (dnfForm (toDNF false F))) :=
    Equiv.trans (Equiv.symm (neg_neg_equiv F)) (Equiv.neg (toDNF_equiv false F))
  have h2 : Equiv (.neg (dnfForm (toDNF false F)))
      (conjForm ((toDNF false F).map (fun c => .neg (clauseConj c)))) := by
    have h := neg_disjForm_equiv (map_ne_nil (f := clauseConj) hne.1)
    simp only [List.map_map] at h
    exact h
  have h3 : Equiv (conjForm ((toDNF false F).map (fun c => .neg (clauseConj c))))
      (conjForm ((toDNF false F).map (fun c => clauseDisj (c.map Lit.neg)))) := by
    apply conjForm_map_equiv hne.1
    intro c hc
    have hne_c : c ≠ [] := hne.2 c hc
    have ha := neg_conjForm_equiv (map_ne_nil (f := Lit.toForm) hne_c)
    simp only [List.map_map] at ha
    have hb : Equiv (disjForm (c.map (fun l => Form.neg l.toForm)))
        (disjForm (c.map (fun l => (Lit.neg l).toForm))) :=
      disjForm_map_equiv hne_c (fun l _ => Lit.neg_equiv l)
    simp only [clauseConj, clauseDisj, List.map_map]
    exact Equiv.trans ha hb
  have h4 : conjForm ((toDNF false F).map (fun c => clauseDisj (c.map Lit.neg))) =
      cnfForm (toCNF F) := by
    simp [cnfForm, toCNF, List.map_map, Function.comp_def]
  rw [← h4]
  exact Equiv.trans h1 (Equiv.trans h2 h3)

theorem toCNF_atoms (F : Form) :
    ∀ c ∈ toCNF F, ∀ l ∈ c, ∀ v ∈ l.toForm.atoms, v ∈ F.atoms := by
  intro c hc l hl v hv
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
  rw [Lit.neg_atoms] at hv
  exact toDNF_atoms false F c0 hc0 l0 hl0 v hv

theorem toCNF_impDepth (F : Form) :
    ∀ c ∈ toCNF F, ∀ l ∈ c, impDepth l.toForm ≤ impDepth F := by
  intro c hc l hl
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hl
  rw [Lit.neg_impDepth]
  exact toDNF_impDepth false F c0 hc0 l0 hl0

end LiteralsAndNormalForms

section RoutleyMeyer

structure RMModel where
  W : Type
  le : W → W → Prop
  N : W → Prop
  R : W → W → W → Prop
  R_anti1 : ∀ u v x y, le u v → R v x y → R u x y
  star : W → W
  star_invol : ∀ w, star (star w) = w
  star_anti : ∀ u v, le u v → le (star v) (star u)
  R_N_le : ∀ o x y, N o → R o x y → le x y
  R_N_refl : ∀ x, ∃ o, N o ∧ R o x x
  V : Nat → W → Prop
  V_mono : ∀ p u v, le u v → V p u → V p v

def Sat (M : RMModel) : M.W → Form → Prop
  | w, .atom n => M.V n w
  | w, .neg A => ¬ Sat M (M.star w) A
  | w, .conj A B => Sat M w A ∧ Sat M w B
  | w, .disj A B => Sat M w A ∨ Sat M w B
  | w, .imp A B => ∀ x y, M.R w x y → Sat M x A → Sat M y B

theorem Sat_mono (M : RMModel) : ∀ F u v, M.le u v → Sat M u F → Sat M v F
  | .atom n, u, v, hle, h => M.V_mono n u v hle h
  | .neg A, u, v, hle, h => fun hsat => h (Sat_mono M A (M.star v) (M.star u) (M.star_anti u v hle) hsat)
  | .conj A B, u, v, hle, h => ⟨Sat_mono M A u v hle h.1, Sat_mono M B u v hle h.2⟩
  | .disj A B, u, v, hle, h => h.elim (fun h1 => Or.inl (Sat_mono M A u v hle h1))
      (fun h2 => Or.inr (Sat_mono M B u v hle h2))
  | .imp _ _, u, v, hle, h => fun x y hR hA => h x y (M.R_anti1 u v x y hle hR) hA

def Valid (M : RMModel) (F : Form) : Prop :=
  ∀ o, M.N o → Sat M o F

theorem valid_imp_iff (M : RMModel) (A B : Form) :
    Valid M (.imp A B) ↔ ∀ x, Sat M x A → Sat M x B := by
  constructor
  · intro h x hA
    obtain ⟨o, hNo, hR⟩ := M.R_N_refl x
    exact h o hNo x x hR hA
  · intro h o hNo x y hR hA
    exact h y (Sat_mono M A x y (M.R_N_le o x y hNo hR) hA)

theorem soundness (M : RMModel) {F : Form} (h : Prov F) : Valid M F := by
  induction h with
  | id A =>
      exact (valid_imp_iff M A A).mpr (fun _ hA => hA)
  | conjElimL A B =>
      exact (valid_imp_iff M _ _).mpr (fun _ h => h.1)
  | conjElimR A B =>
      exact (valid_imp_iff M _ _).mpr (fun _ h => h.2)
  | conjIntro A B C =>
      exact (valid_imp_iff M _ _).mpr (fun _ h x y hR hA => ⟨h.1 x y hR hA, h.2 x y hR hA⟩)
  | disjIntroL A B =>
      exact (valid_imp_iff M _ _).mpr (fun _ h => Or.inl h)
  | disjIntroR A B =>
      exact (valid_imp_iff M _ _).mpr (fun _ h => Or.inr h)
  | disjElim A B C =>
      exact (valid_imp_iff M _ _).mpr (fun _ h x y hR hAB =>
        hAB.elim (fun hA => h.1 x y hR hA) (fun hB => h.2 x y hR hB))
  | distrib A B C =>
      exact (valid_imp_iff M _ _).mpr (fun _ ⟨hA, hBC⟩ =>
        hBC.elim (fun hB => Or.inl ⟨hA, hB⟩) (fun hC => Or.inr ⟨hA, hC⟩))
  | dne A =>
      exact (valid_imp_iff M _ _).mpr (fun x h => by
        simp only [Sat, M.star_invol] at h
        exact Classical.byContradiction h)
  | dni A =>
      exact (valid_imp_iff M _ _).mpr (fun x h => by
        simp only [Sat, M.star_invol]
        exact fun hna => hna h)
  | mp _ _ ihA ihAB =>
      intro o hNo
      exact (valid_imp_iff M _ _).mp ihAB o (ihA o hNo)
  | adj _ _ ihA ihB =>
      intro o hNo
      exact ⟨ihA o hNo, ihB o hNo⟩
  | affix _ _ ih1 ih2 =>
      have h1 := (valid_imp_iff M _ _).mp ih1
      have h2 := (valid_imp_iff M _ _).mp ih2
      exact (valid_imp_iff M _ _).mpr (fun _ h x y hR hA => h2 y (h x y hR (h1 x hA)))
  | contrap _ ih =>
      have h1 := (valid_imp_iff M _ _).mp ih
      exact (valid_imp_iff M _ _).mpr (fun x h hA => h (h1 (M.star x) hA))

theorem Sat_conjForm_iff (M : RMModel) (w : M.W) :
    ∀ {l : List Form}, l ≠ [] → (Sat M w (conjForm l) ↔ ∀ A ∈ l, Sat M w A)
  | [], hne => absurd rfl hne
  | [A], _ => by simp [conjForm]
  | A :: B :: rest, _ => by
      simp only [conjForm, Sat]
      have ih := Sat_conjForm_iff M w (List.cons_ne_nil B rest)
      constructor
      · intro ⟨hA, hR⟩ X hX
        rcases List.mem_cons.mp hX with rfl | hX'
        · exact hA
        · exact ih.mp hR X hX'
      · intro h
        exact ⟨h A (List.mem_cons_self ..), ih.mpr (fun X hX => h X (List.mem_cons_of_mem A hX))⟩

theorem Sat_disjForm_iff (M : RMModel) (w : M.W) :
    ∀ {l : List Form}, l ≠ [] → (Sat M w (disjForm l) ↔ ∃ A ∈ l, Sat M w A)
  | [], hne => absurd rfl hne
  | [A], _ => by simp [disjForm]
  | A :: B :: rest, _ => by
      simp only [disjForm, Sat]
      have ih := Sat_disjForm_iff M w (List.cons_ne_nil B rest)
      constructor
      · intro h
        rcases h with hA | hR
        · exact ⟨A, List.mem_cons_self .., hA⟩
        · obtain ⟨X, hX, hSX⟩ := ih.mp hR
          exact ⟨X, List.mem_cons_of_mem A hX, hSX⟩
      · intro ⟨X, hX, hSX⟩
        rcases List.mem_cons.mp hX with rfl | hX'
        · exact Or.inl hSX
        · exact Or.inr (ih.mpr ⟨X, hX', hSX⟩)

end RoutleyMeyer

section CountableEnumeration

def pair2 (a b : Nat) : Nat := (2 ^ a) * (2 * b + 1)

theorem pow2_pos : ∀ a, 1 ≤ 2 ^ a
  | 0 => Nat.le_refl 1
  | a + 1 => by
      have ih := pow2_pos a
      have h : 2 ^ (a + 1) = 2 ^ a * 2 := rfl
      omega

theorem pair2_pos (a b : Nat) : 1 ≤ pair2 a b := by
  have h := pow2_pos a
  unfold pair2
  have h1 : 1 ≤ 2 * b + 1 := by omega
  exact Nat.le_trans h (Nat.le_mul_of_pos_right (2 ^ a) h1)

def unpair2 (n : Nat) : Nat × Nat :=
  if h : n = 0 then (0, 0)
  else if n % 2 = 0 then
    have : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
    let p := unpair2 (n / 2)
    (p.1 + 1, p.2)
  else
    (0, n / 2)
termination_by n

theorem unpair2_lt : ∀ n, 1 ≤ n → (unpair2 n).1 < n ∧ (unpair2 n).2 < n := by
  refine nat_strong_ind ?_
  intro n ih hn
  rw [unpair2]
  have hn0 : ¬ (n = 0) := by omega
  simp only [hn0, ↓reduceDIte]
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
    have hpos : 1 ≤ n / 2 := by omega
    have hrec := ih (n / 2) hlt hpos
    omega
  · simp only [hev, ↓reduceIte]
    omega

theorem unpair2_pair2 (a b : Nat) : unpair2 (pair2 a b) = (a, b) := by
  induction a with
  | zero =>
      rw [unpair2]
      have hp : pair2 0 b = 2 * b + 1 := by simp [pair2]
      rw [hp]
      have hne : ¬ (2 * b + 1 = 0) := by omega
      have hmod : ¬ ((2 * b + 1) % 2 = 0) := by omega
      simp only [hne, hmod, ↓reduceDIte, ↓reduceIte]
      have hdiv : (2 * b + 1) / 2 = b := by omega
      rw [hdiv]
  | succ a ih =>
      rw [unpair2]
      have hpos := pair2_pos (a + 1) b
      have hne : ¬ (pair2 (a + 1) b = 0) := by omega
      have hp : pair2 (a + 1) b = 2 * pair2 a b := by
        unfold pair2
        have h2 : 2 ^ (a + 1) = 2 ^ a * 2 := rfl
        rw [h2, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
      have hmod : pair2 (a + 1) b % 2 = 0 := by rw [hp]; omega
      have hdiv : pair2 (a + 1) b / 2 = pair2 a b := by rw [hp]; omega
      simp only [hne, hmod, ↓reduceDIte, ↓reduceIte, hdiv, ih]

def decodeForm (n : Nat) : Form :=
  if h0 : n % 5 = 0 then
    .atom (n / 5)
  else if h1 : n % 5 = 1 then
    have : n / 5 < n := Nat.div_lt_self (by omega) (by omega)
    .neg (decodeForm (n / 5))
  else if h2 : n % 5 = 2 then
    have hlt := unpair2_lt (n / 5 + 1) (by omega)
    have h1lt : (unpair2 (n / 5 + 1)).1 < n := by omega
    have h2lt : (unpair2 (n / 5 + 1)).2 < n := by omega
    .conj (decodeForm (unpair2 (n / 5 + 1)).1) (decodeForm (unpair2 (n / 5 + 1)).2)
  else if h3 : n % 5 = 3 then
    have hlt := unpair2_lt (n / 5 + 1) (by omega)
    have h1lt : (unpair2 (n / 5 + 1)).1 < n := by omega
    have h2lt : (unpair2 (n / 5 + 1)).2 < n := by omega
    .disj (decodeForm (unpair2 (n / 5 + 1)).1) (decodeForm (unpair2 (n / 5 + 1)).2)
  else
    have hlt := unpair2_lt (n / 5 + 1) (by omega)
    have h1lt : (unpair2 (n / 5 + 1)).1 < n := by omega
    have h2lt : (unpair2 (n / 5 + 1)).2 < n := by omega
    .imp (decodeForm (unpair2 (n / 5 + 1)).1) (decodeForm (unpair2 (n / 5 + 1)).2)
termination_by n

def encodeForm : Form → Nat
  | .atom k => 5 * k
  | .neg A => 5 * encodeForm A + 1
  | .conj A B => 5 * (pair2 (encodeForm A) (encodeForm B) - 1) + 2
  | .disj A B => 5 * (pair2 (encodeForm A) (encodeForm B) - 1) + 3
  | .imp A B => 5 * (pair2 (encodeForm A) (encodeForm B) - 1) + 4

theorem decodeForm_encodeForm (F : Form) : decodeForm (encodeForm F) = F := by
  induction F with
  | atom k =>
      rw [encodeForm, decodeForm]
      have hm : (5 * k) % 5 = 0 := by omega
      have hd : (5 * k) / 5 = k := by omega
      simp [hm, hd]
  | neg A ih =>
      rw [encodeForm, decodeForm]
      have hm1 : (5 * encodeForm A + 1) % 5 = 1 := by omega
      have hd : (5 * encodeForm A + 1) / 5 = encodeForm A := by omega
      simp [hm1, hd, ih]
  | conj A B ihA ihB =>
      rw [encodeForm, decodeForm]
      have hp := pair2_pos (encodeForm A) (encodeForm B)
      have hm2 : (5 * (pair2 (encodeForm A) (encodeForm B) - 1) + 2) % 5 = 2 := by omega
      have hd : (5 * (pair2 (encodeForm A) (encodeForm B) - 1) + 2) / 5 + 1 =
          pair2 (encodeForm A) (encodeForm B) := by omega
      simp [hm2, hd, unpair2_pair2, ihA, ihB]
  | disj A B ihA ihB =>
      rw [encodeForm, decodeForm]
      have hp := pair2_pos (encodeForm A) (encodeForm B)
      have hm3 : (5 * (pair2 (encodeForm A) (encodeForm B) - 1) + 3) % 5 = 3 := by omega
      have hd : (5 * (pair2 (encodeForm A) (encodeForm B) - 1) + 3) / 5 + 1 =
          pair2 (encodeForm A) (encodeForm B) := by omega
      simp [hm3, hd, unpair2_pair2, ihA, ihB]
  | imp A B ihA ihB =>
      rw [encodeForm, decodeForm]
      have hp := pair2_pos (encodeForm A) (encodeForm B)
      have hm4 : (5 * (pair2 (encodeForm A) (encodeForm B) - 1) + 4) % 5 = 4 := by omega
      have hd : (5 * (pair2 (encodeForm A) (encodeForm B) - 1) + 4) / 5 + 1 =
          pair2 (encodeForm A) (encodeForm B) := by omega
      simp [hm4, hd, unpair2_pair2, ihA, ihB]

end CountableEnumeration

section PrimeTheories

def IsTheory (T : Form → Prop) : Prop :=
  (∀ A B, Prov (.imp A B) → T A → T B) ∧
  (∀ A B, T A → T B → T (.conj A B))

def IsDisjClosed (U : Form → Prop) : Prop :=
  ∀ A B, U A → U B → U (.disj A B)

structure PrimeTheory where
  mem : Form → Prop
  closed_imp : ∀ A B, Prov (.imp A B) → mem A → mem B
  closed_conj : ∀ A B, mem A → mem B → mem (.conj A B)
  prime : ∀ A B, mem (.disj A B) → mem A ∨ mem B

theorem PrimeTheory.ext {T1 T2 : PrimeTheory} (h : ∀ F, T1.mem F ↔ T2.mem F) : T1 = T2 := by
  cases T1 with | mk m1 _ _ _ =>
  cases T2 with | mk m2 _ _ _ =>
  have heq : m1 = m2 := funext (fun F => propext (h F))
  subst heq
  rfl

def PrimeTheory.star (T : PrimeTheory) : PrimeTheory where
  mem A := ¬ T.mem (.neg A)
  closed_imp A B hAB hA hB := hA (T.closed_imp (.neg B) (.neg A) (Prov.contrap hAB) hB)
  closed_conj A B hA hB hAB := by
    have h1 := T.closed_imp _ _ (neg_conj_to_disj_neg A B) hAB
    rcases T.prime (.neg A) (.neg B) h1 with h | h
    · exact hA h
    · exact hB h
  prime A B hAB := by
    apply Classical.byContradiction
    intro h
    have hA : T.mem (.neg A) := Classical.byContradiction (fun hna => h (Or.inl hna))
    have hB : T.mem (.neg B) := Classical.byContradiction (fun hnb => h (Or.inr hnb))
    have hc := T.closed_conj (.neg A) (.neg B) hA hB
    exact hAB (T.closed_imp _ _ (conj_neg_to_neg_disj A B) hc)

theorem PrimeTheory.star_invol (T : PrimeTheory) : PrimeTheory.star (PrimeTheory.star T) = T := by
  apply PrimeTheory.ext
  intro F
  change (¬ ¬ T.mem (.neg (.neg F))) ↔ T.mem F
  constructor
  · intro h
    have hnn : T.mem (.neg (.neg F)) := Classical.byContradiction h
    exact T.closed_imp _ _ (Prov.dne F) hnn
  · intro h hneg
    exact hneg (T.closed_imp _ _ (Prov.dni F) h)

theorem PrimeTheory.mem_conjForm (T : PrimeTheory) :
    ∀ {l : List Form}, l ≠ [] → (∀ A ∈ l, T.mem A) → T.mem (conjForm l)
  | [], hne, _ => absurd rfl hne
  | [A], _, h => h A (List.mem_cons_self ..)
  | A :: B :: rest, _, h =>
      T.closed_conj A (conjForm (B :: rest))
        (h A (List.mem_cons_self ..))
        (PrimeTheory.mem_conjForm T (List.cons_ne_nil B rest)
          (fun X hX => h X (List.mem_cons_of_mem A hX)))

def addForm (T : Form → Prop) (F : Form) : Form → Prop :=
  fun C => T C ∨ Prov (.imp F C) ∨ ∃ A, T A ∧ Prov (.imp (.conj A F) C)

theorem addForm_isTheory {T : Form → Prop} (hT : IsTheory T) (F : Form) :
    IsTheory (addForm T F) := by
  refine ⟨?_, ?_⟩
  · intro C D hCD hC
    rcases hC with h1 | h2 | ⟨A, hA, h3⟩
    · exact Or.inl (hT.1 C D hCD h1)
    · exact Or.inr (Or.inl (imp_trans h2 hCD))
    · exact Or.inr (Or.inr ⟨A, hA, imp_trans h3 hCD⟩)
  · intro C D hC hD
    rcases hC with hC1 | hC2 | ⟨A1, hA1, hC3⟩
    · rcases hD with hD1 | hD2 | ⟨A2, hA2, hD3⟩
      · exact Or.inl (hT.2 C D hC1 hD1)
      · exact Or.inr (Or.inr ⟨C, hC1, conj_mono (Prov.id C) hD2⟩)
      · exact Or.inr (Or.inr ⟨.conj C A2, hT.2 C A2 hC1 hA2,
          conjIntro_rule
            (imp_trans (Prov.conjElimL _ _) (Prov.conjElimL C A2))
            (imp_trans (conj_mono (Prov.conjElimR C A2) (Prov.id F)) hD3)⟩)
    · rcases hD with hD1 | hD2 | ⟨A2, hA2, hD3⟩
      · exact Or.inr (Or.inr ⟨D, hD1,
          conjIntro_rule
            (imp_trans (Prov.conjElimR D F) hC2)
            (Prov.conjElimL D F)⟩)
      · exact Or.inr (Or.inl (conjIntro_rule hC2 hD2))
      · exact Or.inr (Or.inr ⟨A2, hA2,
          conjIntro_rule (imp_trans (Prov.conjElimR A2 F) hC2) hD3⟩)
    · rcases hD with hD1 | hD2 | ⟨A2, hA2, hD3⟩
      · exact Or.inr (Or.inr ⟨.conj A1 D, hT.2 A1 D hA1 hD1,
          conjIntro_rule
            (imp_trans (conj_mono (Prov.conjElimL A1 D) (Prov.id F)) hC3)
            (imp_trans (Prov.conjElimL _ _) (Prov.conjElimR A1 D))⟩)
      · exact Or.inr (Or.inr ⟨A1, hA1,
          conjIntro_rule hC3 (imp_trans (Prov.conjElimR A1 F) hD2)⟩)
      · exact Or.inr (Or.inr ⟨.conj A1 A2, hT.2 A1 A2 hA1 hA2,
          conjIntro_rule
            (imp_trans (conj_mono (Prov.conjElimL A1 A2) (Prov.id F)) hC3)
            (imp_trans (conj_mono (Prov.conjElimR A1 A2) (Prov.id F)) hD3)⟩)

theorem addForm_mono {T1 T2 : Form → Prop} (h : ∀ X, T1 X → T2 X) (F C : Form) :
    addForm T1 F C → addForm T2 F C := by
  intro hc
  rcases hc with h1 | h2 | ⟨A, hA, h3⟩
  · exact Or.inl (h C h1)
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨A, h A hA, h3⟩)

noncomputable def lindSeq (T0 U : Form → Prop) : Nat → (Form → Prop)
  | 0 => T0
  | n + 1 =>
      let Tn := lindSeq T0 U n
      let F := decodeForm n
      @ite _ (∃ C, addForm Tn F C ∧ U C) (Classical.propDecidable _) Tn (addForm Tn F)

theorem lindSeq_isTheory {T0 U : Form → Prop} (hT0 : IsTheory T0) :
    ∀ n, IsTheory (lindSeq T0 U n)
  | 0 => hT0
  | n + 1 => by
      have ih := lindSeq_isTheory (U := U) hT0 n
      unfold lindSeq
      by_cases h : ∃ C, addForm (lindSeq T0 U n) (decodeForm n) C ∧ U C
      · simp only [h, ↓reduceIte]; exact ih
      · simp only [h, ↓reduceIte]; exact addForm_isTheory ih (decodeForm n)

theorem lindSeq_disjoint {T0 U : Form → Prop} (hdisj : ∀ C, T0 C → ¬ U C) :
    ∀ n C, lindSeq T0 U n C → ¬ U C
  | 0 => hdisj
  | n + 1 => by
      have ih := lindSeq_disjoint hdisj n
      unfold lindSeq
      by_cases h : ∃ C, addForm (lindSeq T0 U n) (decodeForm n) C ∧ U C
      · simp only [h, ↓reduceIte]; exact ih
      · simp only [h, ↓reduceIte]
        intro C hC hUC
        exact h ⟨C, hC, hUC⟩

theorem lindSeq_step {T0 U : Form → Prop} (n : Nat) (C : Form) :
    lindSeq T0 U n C → lindSeq T0 U (n + 1) C := by
  intro hC
  unfold lindSeq
  by_cases h : ∃ D, addForm (lindSeq T0 U n) (decodeForm n) D ∧ U D
  · simp only [h, ↓reduceIte]; exact hC
  · simp only [h, ↓reduceIte]; exact Or.inl hC

theorem lindSeq_mono {T0 U : Form → Prop} {m n : Nat} (hmn : m ≤ n) :
    ∀ C, lindSeq T0 U m C → lindSeq T0 U n C := by
  induction hmn with
  | refl => intro _ h; exact h
  | step _ ih => intro C hC; exact lindSeq_step _ C (ih C hC)

theorem prime_extension {T0 U : Form → Prop}
    (hT0 : IsTheory T0) (hU : IsDisjClosed U) (hdisj : ∀ F, T0 F → ¬ U F) :
    ∃ P : PrimeTheory, (∀ F, T0 F → P.mem F) ∧ (∀ F, P.mem F → ¬ U F) := by
  let P : PrimeTheory := {
    mem := fun F => ∃ n, lindSeq T0 U n F
    closed_imp := fun A B hAB ⟨n, hn⟩ => ⟨n, (lindSeq_isTheory hT0 n).1 A B hAB hn⟩
    closed_conj := fun A B ⟨n1, h1⟩ ⟨n2, h2⟩ =>
      ⟨max n1 n2, (lindSeq_isTheory hT0 (max n1 n2)).2 A B
        (lindSeq_mono (Nat.le_max_left n1 n2) A h1)
        (lindSeq_mono (Nat.le_max_right n1 n2) B h2)⟩
    prime := fun A B ⟨n0, hAB⟩ => by
      apply Classical.byContradiction
      intro hnot
      have hnotA : ¬ ∃ n, lindSeq T0 U n A := fun h => hnot (Or.inl h)
      have hnotB : ¬ ∃ n, lindSeq T0 U n B := fun h => hnot (Or.inr h)
      have hfail : ∀ X, (¬ ∃ n, lindSeq T0 U n X) →
          ∃ n C, addForm (lindSeq T0 U n) X C ∧ U C := by
        intro X hnoX
        let k := encodeForm X
        by_cases h : ∃ C, addForm (lindSeq T0 U k) (decodeForm k) C ∧ U C
        · rw [decodeForm_encodeForm] at h
          obtain ⟨C, hC, hUC⟩ := h
          exact ⟨k, C, hC, hUC⟩
        · exfalso
          apply hnoX
          refine ⟨k + 1, ?_⟩
          unfold lindSeq
          simp only [h, ↓reduceIte]
          rw [decodeForm_encodeForm]
          exact Or.inr (Or.inl (Prov.id X))
      obtain ⟨n1, C1, hC1, hUC1⟩ := hfail A hnotA
      obtain ⟨n2, C2, hC2, hUC2⟩ := hfail B hnotB
      let m := max (max n0 n1) n2
      have hm0 : n0 ≤ m := Nat.le_trans (Nat.le_max_left n0 n1) (Nat.le_max_left _ n2)
      have hm1 : n1 ≤ m := Nat.le_trans (Nat.le_max_right n0 n1) (Nat.le_max_left _ n2)
      have hm2 : n2 ≤ m := Nat.le_max_right _ n2
      have hTm := lindSeq_isTheory (U := U) hT0 m
      have hTm_disj := lindSeq_disjoint hdisj m
      have hABm : lindSeq T0 U m (.disj A B) := lindSeq_mono hm0 _ hAB
      have hC1m : addForm (lindSeq T0 U m) A C1 := addForm_mono (lindSeq_mono hm1) A C1 hC1
      have hC2m : addForm (lindSeq T0 U m) B C2 := addForm_mono (lindSeq_mono hm2) B C2 hC2
      have hUC : U (.disj C1 C2) := hU C1 C2 hUC1 hUC2
      have hget : ∀ X Y, addForm (lindSeq T0 U m) X Y → U Y →
          ∃ W, lindSeq T0 U m W ∧ Prov (.imp (.conj W X) Y) := by
        intro X Y hXY hUY
        rcases hXY with h1 | h2 | ⟨W, hW, h3⟩
        · exact absurd hUY (hTm_disj Y h1)
        · exact ⟨.disj A B, hABm, imp_trans (Prov.conjElimR _ _) h2⟩
        · exact ⟨W, hW, h3⟩
      obtain ⟨W1, hW1, h1⟩ := hget A C1 hC1m hUC1
      obtain ⟨W2, hW2, h2⟩ := hget B C2 hC2m hUC2
      have hW : lindSeq T0 U m (.conj W1 W2) := hTm.2 W1 W2 hW1 hW2
      have hWAB : lindSeq T0 U m (.conj (.conj W1 W2) (.disj A B)) :=
        hTm.2 _ _ hW hABm
      have hstep1 : Prov (.imp (.conj (.conj W1 W2) (.disj A B))
          (.disj (.conj (.conj W1 W2) A) (.conj (.conj W1 W2) B))) :=
        Prov.distrib (.conj W1 W2) A B
      have hstep2 : Prov (.imp (.disj (.conj (.conj W1 W2) A) (.conj (.conj W1 W2) B))
          (.disj C1 C2)) :=
        disj_mono
          (imp_trans (conj_mono (Prov.conjElimL W1 W2) (Prov.id A)) h1)
          (imp_trans (conj_mono (Prov.conjElimR W1 W2) (Prov.id B)) h2)
      have hC : lindSeq T0 U m (.disj C1 C2) := hTm.1 _ _ (imp_trans hstep1 hstep2) hWAB
      exact hTm_disj (.disj C1 C2) hC hUC
  }
  exact ⟨P, fun F hF => ⟨0, hF⟩, fun F ⟨n, hn⟩ => lindSeq_disjoint hdisj n F hn⟩

end PrimeTheories

section LeafCompleteness

def BadSubset (P : List (Form × Form)) (D : Form) (S : List (Form × Form)) : Prop :=
  S ≠ [] ∧ (∀ p ∈ S, p ∈ P) ∧ Prov (.imp (conjForm (S.map Prod.snd)) D)

def ImpEntails (P : List (Form × Form)) (C D : Form) : Prop :=
  ∃ SS : List (List (Form × Form)),
    SS ≠ [] ∧
    (∀ S ∈ SS, BadSubset P D S) ∧
    Prov (.imp C (disjForm (SS.map (fun S => conjForm (S.map Prod.fst)))))

def posImps : List Lit → List (Form × Form)
  | [] => []
  | .posImp X Y :: rest => (X, Y) :: posImps rest
  | _ :: rest => posImps rest

def negImps : List Lit → List (Form × Form)
  | [] => []
  | .negImp X Y :: rest => (X, Y) :: negImps rest
  | _ :: rest => negImps rest

theorem mem_posImps_iff {L : List Lit} {X Y : Form} :
    (X, Y) ∈ posImps L ↔ Lit.posImp X Y ∈ L := by
  induction L with
  | nil => simp [posImps]
  | cons l rest ih =>
      cases l <;> simp [posImps, ih]

theorem mem_negImps_iff {L : List Lit} {X Y : Form} :
    (X, Y) ∈ negImps L ↔ Lit.negImp X Y ∈ L := by
  induction L with
  | nil => simp [negImps]
  | cons l rest ih =>
      cases l <;> simp [negImps, ih]

def LeafEntails (Γ Δ : List Lit) : Prop :=
  (∃ p, Lit.posAtom p ∈ Γ ∧ Lit.posAtom p ∈ Δ) ∨
  (∃ p, Lit.negAtom p ∈ Γ ∧ Lit.negAtom p ∈ Δ) ∨
  (∃ C D, Lit.posImp C D ∈ Δ ∧ ImpEntails (posImps Γ) C D) ∨
  (∃ U V, Lit.negImp U V ∈ Γ ∧ ImpEntails (negImps Δ) U V)

theorem imp_refute (P : List (Form × Form)) (C D : Form) (hnot : ¬ ImpEntails P C D) :
    ∃ T1 T2 : PrimeTheory,
      (∀ p ∈ P, T1.mem p.1 → T2.mem p.2) ∧ T1.mem C ∧ ¬ T2.mem D := by
  let T10 : Form → Prop := fun Z => Prov (.imp C Z)
  have hT10 : IsTheory T10 :=
    ⟨fun A B hAB hA => imp_trans hA hAB, fun A B hA hB => conjIntro_rule hA hB⟩
  let U1 : Form → Prop := fun Z => ImpEntails P Z D
  have hU1 : IsDisjClosed U1 := by
    intro Z1 Z2 ⟨SS1, hne1, hbad1, hZ1⟩ ⟨SS2, hne2, hbad2, hZ2⟩
    refine ⟨SS1 ++ SS2, by intro h; exact hne1 (List.append_eq_nil_iff.mp h).1, ?_, ?_⟩
    · intro S hS
      rcases List.mem_append.mp hS with h1 | h2
      · exact hbad1 S h1
      · exact hbad2 S h2
    · have happ := disjForm_append
          (map_ne_nil (f := fun S => conjForm (S.map Prod.fst)) hne1)
          (map_ne_nil (f := fun S => conjForm (S.map Prod.fst)) hne2)
      simp only [List.map_append]
      exact imp_trans (disj_mono hZ1 hZ2) happ.1
  have hdisj1 : ∀ Z, T10 Z → ¬ U1 Z := by
    intro Z hCZ ⟨SS, hne, hbad, hZ⟩
    exact hnot ⟨SS, hne, hbad, imp_trans hCZ hZ⟩
  obtain ⟨T1, hT1_sub, hT1_disj⟩ := prime_extension hT10 hU1 hdisj1
  have hT1C : T1.mem C := hT1_sub C (Prov.id C)
  let T20 : Form → Prop := fun W =>
    ∃ S : List (Form × Form), S ≠ [] ∧ (∀ p ∈ S, p ∈ P ∧ T1.mem p.1) ∧
      Prov (.imp (conjForm (S.map Prod.snd)) W)
  have hT20 : IsTheory T20 := by
    refine ⟨?_, ?_⟩
    · intro A B hAB ⟨S, hne, hS, hSA⟩
      exact ⟨S, hne, hS, imp_trans hSA hAB⟩
    · intro A B ⟨S1, hne1, hS1, h1⟩ ⟨S2, hne2, hS2, h2⟩
      refine ⟨S1 ++ S2, by intro h; exact hne1 (List.append_eq_nil_iff.mp h).1, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hS1 p hp1
        · exact hS2 p hp2
      · have happ := conjForm_append
          (map_ne_nil (f := Prod.snd) hne1) (map_ne_nil (f := Prod.snd) hne2)
        simp only [List.map_append]
        exact imp_trans happ.2 (conj_mono h1 h2)
  let U2 : Form → Prop := fun W => Prov (.imp W D)
  have hU2 : IsDisjClosed U2 := fun A B hA hB => disjElim_rule hA hB
  have hdisj2 : ∀ W, T20 W → ¬ U2 W := by
    intro W ⟨S, hne, hS, hSW⟩ hWD
    have hbad : BadSubset P D S := ⟨hne, fun p hp => (hS p hp).1, imp_trans hSW hWD⟩
    have hmem : T1.mem (conjForm (S.map Prod.fst)) := by
      apply T1.mem_conjForm (map_ne_nil hne)
      intro X hX
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hX
      exact (hS p hp).2
    have hu : U1 (conjForm (S.map Prod.fst)) := by
      refine ⟨[S], List.cons_ne_nil S [], ?_, ?_⟩
      · intro S' hS'
        simp only [List.mem_singleton] at hS'
        subst hS'
        exact hbad
      · exact Prov.id _
    exact hT1_disj _ hmem hu
  obtain ⟨T2, hT2_sub, hT2_disj⟩ := prime_extension hT20 hU2 hdisj2
  refine ⟨T1, T2, ?_, hT1C, fun hD => hT2_disj D hD (Prov.id D)⟩
  intro p hp hTp1
  apply hT2_sub p.2
  refine ⟨[p], List.cons_ne_nil p [], ?_, Prov.id p.2⟩
  intro q hq
  simp only [List.mem_singleton] at hq
  subst hq
  exact ⟨hp, hTp1⟩

inductive LeafWorld where
  | reg
  | wpos
  | wneg
  | canon (T : PrimeTheory)

def leafLe : LeafWorld → LeafWorld → Prop
  | .reg, .reg => True
  | .wpos, .wpos => True
  | .wneg, .wneg => True
  | .canon T1, .canon T2 => ∀ F, T1.mem F → T2.mem F
  | _, _ => False

def leafStar : LeafWorld → LeafWorld
  | .reg => .reg
  | .wpos => .wneg
  | .wneg => .wpos
  | .canon T => .canon (PrimeTheory.star T)

def leafR (Γ Δ : List Lit) : LeafWorld → LeafWorld → LeafWorld → Prop
  | .reg, x, y => leafLe x y
  | .wpos, .canon T1, .canon T2 => ∀ p ∈ posImps Γ, T1.mem p.1 → T2.mem p.2
  | .wneg, .canon T1, .canon T2 => ∀ p ∈ negImps Δ, T1.mem p.1 → T2.mem p.2
  | .canon T0, .canon T1, .canon T2 => ∀ X Y, T0.mem (.imp X Y) → T1.mem X → T2.mem Y
  | _, _, _ => False

def leafV (Γ Δ : List Lit) (p : Nat) : LeafWorld → Prop
  | .reg => False
  | .wpos => Lit.posAtom p ∈ Γ
  | .wneg => Lit.negAtom p ∈ Δ
  | .canon T => T.mem (.atom p)

def leafModel (Γ Δ : List Lit) : RMModel where
  W := LeafWorld
  le := leafLe
  N w := w = .reg
  R := leafR Γ Δ
  R_anti1 u v x y hle hR := by
    cases u <;> cases v <;> simp only [leafLe] at hle
    · exact hR
    · exact hR
    · exact hR
    · cases x <;> cases y <;> simp only [leafR] at hR ⊢
      intro X Y hXY hX
      exact hR X Y (hle (.imp X Y) hXY) hX
  star := leafStar
  star_invol w := by
    cases w with
    | reg => rfl
    | wpos => rfl
    | wneg => rfl
    | canon T => simp [leafStar, PrimeTheory.star_invol]
  star_anti u v hle := by
    cases u <;> cases v <;> simp only [leafLe, leafStar] at hle ⊢
    intro F hF hneg
    exact hF (hle (.neg F) hneg)
  R_N_le o x y hNo hR := by
    subst hNo
    exact hR
  R_N_refl x := by
    refine ⟨.reg, rfl, ?_⟩
    cases x <;> simp [leafR, leafLe]
  V := leafV Γ Δ
  V_mono p u v hle hV := by
    cases u <;> cases v <;> simp only [leafLe, leafV] at hle hV ⊢
    · exact hV
    · exact hV
    · exact hle (.atom p) hV

theorem canon_imp_refute (T : PrimeTheory) (A B : Form) (hnot : ¬ T.mem (.imp A B)) :
    ∃ T1 T2 : PrimeTheory,
      (∀ X Y, T.mem (.imp X Y) → T1.mem X → T2.mem Y) ∧ T1.mem A ∧ ¬ T2.mem B := by
  let T10 : Form → Prop := fun X => Prov (.imp A X)
  have hT10 : IsTheory T10 :=
    ⟨fun X Y hXY hX => imp_trans hX hXY, fun X Y hX hY => conjIntro_rule hX hY⟩
  let U1 : Form → Prop := fun X => T.mem (.imp X B)
  have hU1 : IsDisjClosed U1 := fun X1 X2 h1 h2 =>
    T.closed_imp _ _ (Prov.disjElim X1 X2 B) (T.closed_conj _ _ h1 h2)
  have hdisj1 : ∀ X, T10 X → ¬ U1 X := fun X hAX hXB =>
    hnot (T.closed_imp _ _ (Prov.affix hAX (Prov.id B)) hXB)
  obtain ⟨T1, hT1_sub, hT1_disj⟩ := prime_extension hT10 hU1 hdisj1
  let T20 : Form → Prop := fun Y => ∃ X, T1.mem X ∧ T.mem (.imp X Y)
  have hT20 : IsTheory T20 := by
    refine ⟨?_, ?_⟩
    · intro Y1 Y2 hY ⟨X, hX, hXY⟩
      exact ⟨X, hX, T.closed_imp _ _ (Prov.affix (Prov.id X) hY) hXY⟩
    · intro Y1 Y2 ⟨X1, hX1, h1⟩ ⟨X2, hX2, h2⟩
      refine ⟨.conj X1 X2, T1.closed_conj X1 X2 hX1 hX2, ?_⟩
      have ha := T.closed_imp _ _ (Prov.affix (Prov.conjElimL X1 X2) (Prov.id Y1)) h1
      have hb := T.closed_imp _ _ (Prov.affix (Prov.conjElimR X1 X2) (Prov.id Y2)) h2
      exact T.closed_imp _ _ (Prov.conjIntro (.conj X1 X2) Y1 Y2) (T.closed_conj _ _ ha hb)
  let U2 : Form → Prop := fun Y => Prov (.imp Y B)
  have hU2 : IsDisjClosed U2 := fun Y1 Y2 h1 h2 => disjElim_rule h1 h2
  have hdisj2 : ∀ Y, T20 Y → ¬ U2 Y := fun Y ⟨X, hX, hXY⟩ hYB =>
    hT1_disj X hX (T.closed_imp _ _ (Prov.affix (Prov.id X) hYB) hXY)
  obtain ⟨T2, hT2_sub, hT2_disj⟩ := prime_extension hT20 hU2 hdisj2
  exact ⟨T1, T2, fun X Y hXY hX => hT2_sub Y ⟨X, hX, hXY⟩,
    hT1_sub A (Prov.id A), fun hB => hT2_disj B hB (Prov.id B)⟩

theorem canon_truth (Γ Δ : List Lit) :
    ∀ F (T : PrimeTheory), Sat (leafModel Γ Δ) (.canon T) F ↔ T.mem F
  | .atom n, T => Iff.rfl
  | .neg A, T => by
      change (¬ Sat (leafModel Γ Δ) (.canon (PrimeTheory.star T)) A) ↔ T.mem (.neg A)
      rw [canon_truth Γ Δ A (PrimeTheory.star T)]
      change (¬ ¬ T.mem (.neg A)) ↔ T.mem (.neg A)
      exact ⟨Classical.byContradiction, fun h hn => hn h⟩
  | .conj A B, T => by
      change (Sat (leafModel Γ Δ) (.canon T) A ∧ Sat (leafModel Γ Δ) (.canon T) B) ↔
        T.mem (.conj A B)
      rw [canon_truth Γ Δ A T, canon_truth Γ Δ B T]
      exact ⟨fun ⟨hA, hB⟩ => T.closed_conj A B hA hB,
        fun h => ⟨T.closed_imp _ _ (Prov.conjElimL A B) h,
                  T.closed_imp _ _ (Prov.conjElimR A B) h⟩⟩
  | .disj A B, T => by
      change (Sat (leafModel Γ Δ) (.canon T) A ∨ Sat (leafModel Γ Δ) (.canon T) B) ↔
        T.mem (.disj A B)
      rw [canon_truth Γ Δ A T, canon_truth Γ Δ B T]
      exact ⟨fun h => h.elim
          (fun hA => T.closed_imp _ _ (Prov.disjIntroL A B) hA)
          (fun hB => T.closed_imp _ _ (Prov.disjIntroR A B) hB),
        T.prime A B⟩
  | .imp A B, T => by
      constructor
      · intro hsat
        apply Classical.byContradiction
        intro hnot
        obtain ⟨T1, T2, hR, hA, hB⟩ := canon_imp_refute T A B hnot
        have hsatA : Sat (leafModel Γ Δ) (.canon T1) A := (canon_truth Γ Δ A T1).mpr hA
        have hsatB : Sat (leafModel Γ Δ) (.canon T2) B := hsat (.canon T1) (.canon T2) hR hsatA
        exact hB ((canon_truth Γ Δ B T2).mp hsatB)
      · intro hAB x y hR hA
        cases x <;> cases y <;> simp only [leafModel, leafR] at hR
        rename_i T1 T2
        exact (canon_truth Γ Δ B T2).mpr (hR A B hAB ((canon_truth Γ Δ A T1).mp hA))

theorem leaf_completeness {Γ Δ : List Lit} (hΓ : Γ ≠ []) (hΔ : Δ ≠ [])
    (hprov : Prov (.imp (clauseConj Γ) (clauseDisj Δ))) : LeafEntails Γ Δ := by
  apply Classical.byContradiction
  intro hnot
  let M := leafModel Γ Δ
  have hval := (valid_imp_iff M (clauseConj Γ) (clauseDisj Δ)).mp (soundness M hprov) .wpos
  have hsatΓ : Sat M .wpos (clauseConj Γ) := by
    rw [clauseConj, Sat_conjForm_iff M .wpos (map_ne_nil hΓ)]
    intro F hF
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hF
    cases l with
    | posAtom p =>
        exact hl
    | negAtom p =>
        intro hneg
        exact hnot (Or.inr (Or.inl ⟨p, hl, hneg⟩))
    | posImp X Y =>
        intro x y hR hX
        cases x <;> cases y <;> simp only [M, leafModel, leafR] at hR
        rename_i T1 T2
        exact (canon_truth Γ Δ Y T2).mpr
          (hR (X, Y) (mem_posImps_iff.mpr hl) ((canon_truth Γ Δ X T1).mp hX))
    | negImp U V =>
        intro hsat
        have hnoUV : ¬ ImpEntails (negImps Δ) U V :=
          fun h => hnot (Or.inr (Or.inr (Or.inr ⟨U, V, hl, h⟩)))
        obtain ⟨T1, T2, hR, hU, hV⟩ := imp_refute (negImps Δ) U V hnoUV
        have hsatU : Sat M (.canon T1) U := (canon_truth Γ Δ U T1).mpr hU
        have hsatV : Sat M (.canon T2) V := hsat (.canon T1) (.canon T2) hR hsatU
        exact hV ((canon_truth Γ Δ V T2).mp hsatV)
  have hsatΔ := hval hsatΓ
  rw [clauseDisj, Sat_disjForm_iff M .wpos (map_ne_nil hΔ)] at hsatΔ
  obtain ⟨F, hF, hsatF⟩ := hsatΔ
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hF
  cases l with
  | posAtom p =>
      exact hnot (Or.inl ⟨p, hsatF, hl⟩)
  | negAtom p =>
      exact hsatF hl
  | posImp C D =>
      have hnoCD : ¬ ImpEntails (posImps Γ) C D :=
        fun h => hnot (Or.inr (Or.inr (Or.inl ⟨C, D, hl, h⟩)))
      obtain ⟨T1, T2, hR, hC, hD⟩ := imp_refute (posImps Γ) C D hnoCD
      have hsatC : Sat M (.canon T1) C := (canon_truth Γ Δ C T1).mpr hC
      have hsatD : Sat M (.canon T2) D := hsatF (.canon T1) (.canon T2) hR hsatC
      exact hD ((canon_truth Γ Δ D T2).mp hsatD)
  | negImp E F =>
      apply hsatF
      intro x y hR hE
      cases x <;> cases y <;> simp only [M, leafModel, leafStar, leafR] at hR
      rename_i T1 T2
      exact (canon_truth Γ Δ F T2).mpr
        (hR (E, F) (mem_negImps_iff.mpr hl) ((canon_truth Γ Δ E T1).mp hE))

end LeafCompleteness

section CraigInterpolation

theorem prov_imp_conj_list (G : Form) :
    ∀ {S : List (Form × Form)}, S ≠ [] →
      (∀ p ∈ S, Prov (.imp G (.imp p.1 p.2))) →
      Prov (.imp G (.imp (conjForm (S.map Prod.fst)) (conjForm (S.map Prod.snd))))
  | [], hne, _ => absurd rfl hne
  | [p], _, h => h p (List.mem_cons_self ..)
  | p :: q :: rest, _, h => by
      have hp := h p (List.mem_cons_self ..)
      have hrest := prov_imp_conj_list G (List.cons_ne_nil q rest)
        (fun x hx => h x (List.mem_cons_of_mem p hx))
      have h1 : Prov (.imp G (.imp (.conj p.1 (conjForm ((q :: rest).map Prod.fst))) p.2)) :=
        imp_trans hp (Prov.affix (Prov.conjElimL _ _) (Prov.id p.2))
      have h2 : Prov (.imp G
          (.imp (.conj p.1 (conjForm ((q :: rest).map Prod.fst)))
                (conjForm ((q :: rest).map Prod.snd)))) :=
        imp_trans hrest (Prov.affix (Prov.conjElimR _ _) (Prov.id _))
      exact imp_trans (conjIntro_rule h1 h2) (Prov.conjIntro _ _ _)

theorem prov_imp_disj_list (G J : Form) :
    ∀ {l : List Form}, l ≠ [] →
      (∀ P ∈ l, Prov (.imp G (.imp P J))) →
      Prov (.imp G (.imp (disjForm l) J))
  | [], hne, _ => absurd rfl hne
  | [P], _, h => h P (List.mem_cons_self ..)
  | P :: Q :: rest, _, h => by
      have hP := h P (List.mem_cons_self ..)
      have hrest := prov_imp_disj_list G J (List.cons_ne_nil Q rest)
        (fun X hX => h X (List.mem_cons_of_mem P hX))
      exact imp_trans (conjIntro_rule hP hrest) (Prov.disjElim _ _ J)

theorem combine_disj_interpolants {α : Type} {f : α → Form} {D : Form}
    {AtA AtB : Nat → Prop} :
    ∀ {l : List α}, l ≠ [] →
      (∀ a ∈ l, ∃ J : Form, Prov (.imp (f a) J) ∧ Prov (.imp J D) ∧
        ∀ v ∈ J.atoms, AtA v ∧ AtB v) →
      ∃ J : Form, (∀ a ∈ l, Prov (.imp (f a) J)) ∧ Prov (.imp J D) ∧
        ∀ v ∈ J.atoms, AtA v ∧ AtB v
  | [], hne, _ => absurd rfl hne
  | [a], _, h => by
      obtain ⟨J, h1, h2, h3⟩ := h a (List.mem_cons_self ..)
      refine ⟨J, ?_, h2, h3⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact h1
  | a :: b :: rest, _, h => by
      obtain ⟨J1, h1a, h1b, h1c⟩ := h a (List.mem_cons_self ..)
      obtain ⟨J2, h2a, h2b, h2c⟩ := combine_disj_interpolants (List.cons_ne_nil b rest)
        (fun x hx => h x (List.mem_cons_of_mem a hx))
      refine ⟨.disj J1 J2, ?_, disjElim_rule h1b h2b, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact imp_trans h1a (Prov.disjIntroL J1 J2)
        · exact imp_trans (h2a x hx') (Prov.disjIntroR J1 J2)
      · intro v hv
        simp only [Form.atoms, List.mem_append] at hv
        rcases hv with hv1 | hv2
        · exact h1c v hv1
        · exact h2c v hv2

theorem combine_conj_interpolants {α : Type} {f : α → Form} {A : Form}
    {AtA AtB : Nat → Prop} :
    ∀ {l : List α}, l ≠ [] →
      (∀ a ∈ l, ∃ J : Form, Prov (.imp A J) ∧ Prov (.imp J (f a)) ∧
        ∀ v ∈ J.atoms, AtA v ∧ AtB v) →
      ∃ J : Form, Prov (.imp A J) ∧ (∀ a ∈ l, Prov (.imp J (f a))) ∧
        ∀ v ∈ J.atoms, AtA v ∧ AtB v
  | [], hne, _ => absurd rfl hne
  | [a], _, h => by
      obtain ⟨J, h1, h2, h3⟩ := h a (List.mem_cons_self ..)
      refine ⟨J, h1, ?_, h3⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact h2
  | a :: b :: rest, _, h => by
      obtain ⟨J1, h1a, h1b, h1c⟩ := h a (List.mem_cons_self ..)
      obtain ⟨J2, h2a, h2b, h2c⟩ := combine_conj_interpolants (List.cons_ne_nil b rest)
        (fun x hx => h x (List.mem_cons_of_mem a hx))
      refine ⟨.conj J1 J2, conjIntro_rule h1a h2a, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact imp_trans (Prov.conjElimL J1 J2) h1b
        · exact imp_trans (Prov.conjElimR J1 J2) (h2b x hx')
      · intro v hv
        simp only [Form.atoms, List.mem_append] at hv
        rcases hv with hv1 | hv2
        · exact h1c v hv1
        · exact h2c v hv2

theorem cip_by_depth : ∀ d : Nat, ∀ A B : Form,
    max (impDepth A) (impDepth B) ≤ d →
    Prov (.imp A B) →
    ∃ C : Form, Prov (.imp A C) ∧ Prov (.imp C B) ∧ ∀ v ∈ C.atoms, v ∈ A.atoms ∧ v ∈ B.atoms := by
  refine nat_strong_ind ?_
  intro d ih A B hdepth hAB
  have hdnf_ne := toDNF_nonempty true A
  have hcnf_ne := toCNF_nonempty B
  have hdnf_eq : Equiv A (dnfForm (toDNF true A)) := toDNF_equiv true A
  have hcnf_eq : Equiv B (cnfForm (toCNF B)) := toCNF_equiv B
  have hleaf : ∀ Γ ∈ toDNF true A, ∀ Δ ∈ toCNF B,
      ∃ I : Form, Prov (.imp (clauseConj Γ) I) ∧ Prov (.imp I (clauseDisj Δ)) ∧
        ∀ v ∈ I.atoms, v ∈ A.atoms ∧ v ∈ B.atoms := by
    intro Γ hΓ Δ hΔ
    have hΓne : Γ ≠ [] := hdnf_ne.2 Γ hΓ
    have hΔne : Δ ≠ [] := hcnf_ne.2 Δ hΔ
    have hΓA : Prov (.imp (clauseConj Γ) A) :=
      imp_trans (mem_le_disjForm (List.mem_map_of_mem (f := clauseConj) hΓ)) hdnf_eq.2
    have hBΔ : Prov (.imp B (clauseDisj Δ)) :=
      imp_trans hcnf_eq.1 (conjForm_le_mem (List.mem_map_of_mem (f := clauseDisj) hΔ))
    have hΓΔ : Prov (.imp (clauseConj Γ) (clauseDisj Δ)) :=
      imp_trans hΓA (imp_trans hAB hBΔ)
    have hent := leaf_completeness hΓne hΔne hΓΔ
    rcases hent with ⟨p, hpΓ, hpΔ⟩ | ⟨p, hpΓ, hpΔ⟩ | ⟨C, D, hCD, SS, hSSne, hbad, hCimp⟩ |
        ⟨U, V, hUV, SS, hSSne, hbad, hUimp⟩
    · refine ⟨.atom p,
        conjForm_le_mem (List.mem_map_of_mem (f := Lit.toForm) hpΓ),
        mem_le_disjForm (List.mem_map_of_mem (f := Lit.toForm) hpΔ), ?_⟩
      intro v hv
      exact ⟨toDNF_atoms true A Γ hΓ (.posAtom p) hpΓ v hv,
             toCNF_atoms B Δ hΔ (.posAtom p) hpΔ v hv⟩
    · refine ⟨.neg (.atom p),
        conjForm_le_mem (List.mem_map_of_mem (f := Lit.toForm) hpΓ),
        mem_le_disjForm (List.mem_map_of_mem (f := Lit.toForm) hpΔ), ?_⟩
      intro v hv
      exact ⟨toDNF_atoms true A Γ hΓ (.negAtom p) hpΓ v hv,
             toCNF_atoms B Δ hΔ (.negAtom p) hpΔ v hv⟩
    · have hCD_depth := toCNF_impDepth B Δ hΔ (.posImp C D) hCD
      simp only [Lit.toForm, impDepth] at hCD_depth
      have hd_pos : 1 ≤ d := by omega
      have hC_depth : impDepth C ≤ d - 1 := by omega
      have hD_depth : impDepth D ≤ d - 1 := by omega
      let RHS1 := disjForm (SS.map (fun S => conjForm (S.map Prod.fst)))
      have hRHS1_depth : impDepth RHS1 ≤ d - 1 := by
        apply disjForm_impDepth_le (map_ne_nil hSSne)
        intro Q hQ
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hQ
        have hSb := hbad S hS
        apply conjForm_impDepth_le (map_ne_nil hSb.1)
        intro X hX
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hX
        have hpΓ : Lit.posImp p.1 p.2 ∈ Γ := mem_posImps_iff.mp (hSb.2.1 p hp)
        have hp_d := toDNF_impDepth true A Γ hΓ (.posImp p.1 p.2) hpΓ
        simp only [Lit.toForm, impDepth] at hp_d
        omega
      have hRHS1_atoms : ∀ v ∈ RHS1.atoms, v ∈ A.atoms := by
        intro v hv
        obtain ⟨Q, hQ, hvQ⟩ := disjForm_atoms_subset (map_ne_nil hSSne) hv
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hQ
        have hSb := hbad S hS
        obtain ⟨X, hX, hvX⟩ := conjForm_atoms_subset (map_ne_nil hSb.1) hvQ
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hX
        have hpΓ : Lit.posImp p.1 p.2 ∈ Γ := mem_posImps_iff.mp (hSb.2.1 p hp)
        exact toDNF_atoms true A Γ hΓ (.posImp p.1 p.2) hpΓ v
          (by simp [Lit.toForm, Form.atoms, hvX])
      obtain ⟨K, hCK, hKR, hKatoms⟩ :=
        ih (d - 1) (by omega) C RHS1 (by omega) hCimp
      have hJ_each : ∀ S ∈ SS, ∃ J : Form,
          Prov (.imp (conjForm (S.map Prod.snd)) J) ∧ Prov (.imp J D) ∧
          ∀ v ∈ J.atoms, v ∈ A.atoms ∧ v ∈ B.atoms := by
        intro S hS
        have hSb := hbad S hS
        have hS_depth : impDepth (conjForm (S.map Prod.snd)) ≤ d - 1 := by
          apply conjForm_impDepth_le (map_ne_nil hSb.1)
          intro Y hY
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hY
          have hpΓ : Lit.posImp p.1 p.2 ∈ Γ := mem_posImps_iff.mp (hSb.2.1 p hp)
          have hp_d := toDNF_impDepth true A Γ hΓ (.posImp p.1 p.2) hpΓ
          simp only [Lit.toForm, impDepth] at hp_d
          omega
        obtain ⟨J, hSJ, hJD, hJat⟩ :=
          ih (d - 1) (by omega) (conjForm (S.map Prod.snd)) D (by omega) hSb.2.2
        refine ⟨J, hSJ, hJD, ?_⟩
        intro v hv
        have ⟨hv1, hv2⟩ := hJat v hv
        refine ⟨?_, ?_⟩
        · obtain ⟨Y, hY, hvY⟩ := conjForm_atoms_subset (map_ne_nil hSb.1) hv1
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hY
          have hpΓ : Lit.posImp p.1 p.2 ∈ Γ := mem_posImps_iff.mp (hSb.2.1 p hp)
          exact toDNF_atoms true A Γ hΓ (.posImp p.1 p.2) hpΓ v
            (by simp [Lit.toForm, Form.atoms, hvY])
        · exact toCNF_atoms B Δ hΔ (.posImp C D) hCD v
            (by simp [Lit.toForm, Form.atoms, hv2])
      obtain ⟨J, hSJ_all, hJD, hJatoms⟩ :=
        combine_disj_interpolants (f := fun S => conjForm (S.map Prod.snd))
          (AtA := fun v => v ∈ A.atoms) (AtB := fun v => v ∈ B.atoms) hSSne hJ_each
      have hΓ_RHS1 : Prov (.imp (clauseConj Γ) (.imp RHS1 J)) := by
        apply prov_imp_disj_list (clauseConj Γ) J (map_ne_nil hSSne)
        intro Q hQ
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hQ
        have hSb := hbad S hS
        have hS_imp : Prov (.imp (clauseConj Γ)
            (.imp (conjForm (S.map Prod.fst)) (conjForm (S.map Prod.snd)))) := by
          apply prov_imp_conj_list (clauseConj Γ) hSb.1
          intro p hp
          have hpΓ : Lit.posImp p.1 p.2 ∈ Γ := mem_posImps_iff.mp (hSb.2.1 p hp)
          exact conjForm_le_mem (List.mem_map_of_mem (f := Lit.toForm) hpΓ)
        exact imp_trans hS_imp (Prov.affix (Prov.id _) (hSJ_all S hS))
      refine ⟨.imp K J,
        imp_trans hΓ_RHS1 (Prov.affix hKR (Prov.id J)),
        imp_trans (Prov.affix hCK hJD)
          (mem_le_disjForm (List.mem_map_of_mem (f := Lit.toForm) hCD)), ?_⟩
      intro v hv
      simp only [Form.atoms, List.mem_append] at hv
      rcases hv with hvK | hvJ
      · have ⟨hvC, hvR⟩ := hKatoms v hvK
        exact ⟨hRHS1_atoms v hvR,
          toCNF_atoms B Δ hΔ (.posImp C D) hCD v (by simp [Lit.toForm, Form.atoms, hvC])⟩
      · exact hJatoms v hvJ
    · have hUV_depth := toDNF_impDepth true A Γ hΓ (.negImp U V) hUV
      simp only [Lit.toForm, impDepth] at hUV_depth
      have hd_pos : 1 ≤ d := by omega
      have hU_depth : impDepth U ≤ d - 1 := by omega
      have hV_depth : impDepth V ≤ d - 1 := by omega
      let RHS1 := disjForm (SS.map (fun S => conjForm (S.map Prod.fst)))
      have hRHS1_depth : impDepth RHS1 ≤ d - 1 := by
        apply disjForm_impDepth_le (map_ne_nil hSSne)
        intro Q hQ
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hQ
        have hSb := hbad S hS
        apply conjForm_impDepth_le (map_ne_nil hSb.1)
        intro E hE
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hE
        have hpΔ : Lit.negImp p.1 p.2 ∈ Δ := mem_negImps_iff.mp (hSb.2.1 p hp)
        have hp_d := toCNF_impDepth B Δ hΔ (.negImp p.1 p.2) hpΔ
        simp only [Lit.toForm, impDepth] at hp_d
        omega
      have hRHS1_atoms : ∀ v ∈ RHS1.atoms, v ∈ B.atoms := by
        intro v hv
        obtain ⟨Q, hQ, hvQ⟩ := disjForm_atoms_subset (map_ne_nil hSSne) hv
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hQ
        have hSb := hbad S hS
        obtain ⟨E, hE, hvE⟩ := conjForm_atoms_subset (map_ne_nil hSb.1) hvQ
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hE
        have hpΔ : Lit.negImp p.1 p.2 ∈ Δ := mem_negImps_iff.mp (hSb.2.1 p hp)
        exact toCNF_atoms B Δ hΔ (.negImp p.1 p.2) hpΔ v
          (by simp [Lit.toForm, Form.atoms, hvE])
      obtain ⟨K, hUK, hKR, hKatoms⟩ :=
        ih (d - 1) (by omega) U RHS1 (by omega) hUimp
      have hJ_each : ∀ S ∈ SS, ∃ J : Form,
          Prov (.imp (conjForm (S.map Prod.snd)) J) ∧ Prov (.imp J V) ∧
          ∀ v ∈ J.atoms, v ∈ A.atoms ∧ v ∈ B.atoms := by
        intro S hS
        have hSb := hbad S hS
        have hS_depth : impDepth (conjForm (S.map Prod.snd)) ≤ d - 1 := by
          apply conjForm_impDepth_le (map_ne_nil hSb.1)
          intro F hF
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hF
          have hpΔ : Lit.negImp p.1 p.2 ∈ Δ := mem_negImps_iff.mp (hSb.2.1 p hp)
          have hp_d := toCNF_impDepth B Δ hΔ (.negImp p.1 p.2) hpΔ
          simp only [Lit.toForm, impDepth] at hp_d
          omega
        obtain ⟨J, hSJ, hJV, hJat⟩ :=
          ih (d - 1) (by omega) (conjForm (S.map Prod.snd)) V (by omega) hSb.2.2
        refine ⟨J, hSJ, hJV, ?_⟩
        intro v hv
        have ⟨hv1, hv2⟩ := hJat v hv
        refine ⟨?_, ?_⟩
        · exact toDNF_atoms true A Γ hΓ (.negImp U V) hUV v
            (by simp [Lit.toForm, Form.atoms, hv2])
        · obtain ⟨F, hF, hvF⟩ := conjForm_atoms_subset (map_ne_nil hSb.1) hv1
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hF
          have hpΔ : Lit.negImp p.1 p.2 ∈ Δ := mem_negImps_iff.mp (hSb.2.1 p hp)
          exact toCNF_atoms B Δ hΔ (.negImp p.1 p.2) hpΔ v
            (by simp [Lit.toForm, Form.atoms, hvF])
      obtain ⟨J, hSJ_all, hJV, hJatoms⟩ :=
        combine_disj_interpolants (f := fun S => conjForm (S.map Prod.snd))
          (AtA := fun v => v ∈ A.atoms) (AtB := fun v => v ∈ B.atoms) hSSne hJ_each
      have hnegΔ_RHS1 : Prov (.imp (.neg (clauseDisj Δ)) (.imp RHS1 J)) := by
        apply prov_imp_disj_list (.neg (clauseDisj Δ)) J (map_ne_nil hSSne)
        intro Q hQ
        obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hQ
        have hSb := hbad S hS
        have hS_imp : Prov (.imp (.neg (clauseDisj Δ))
            (.imp (conjForm (S.map Prod.fst)) (conjForm (S.map Prod.snd)))) := by
          apply prov_imp_conj_list (.neg (clauseDisj Δ)) hSb.1
          intro p hp
          have hpΔ : Lit.negImp p.1 p.2 ∈ Δ := mem_negImps_iff.mp (hSb.2.1 p hp)
          have h1 : Prov (.imp (.neg (.imp p.1 p.2)) (clauseDisj Δ)) :=
            mem_le_disjForm (List.mem_map_of_mem (f := Lit.toForm) hpΔ)
          exact imp_trans (Prov.contrap h1) (Prov.dne (.imp p.1 p.2))
        exact imp_trans hS_imp (Prov.affix (Prov.id _) (hSJ_all S hS))
      have hnegΔ_KJ : Prov (.imp (.neg (clauseDisj Δ)) (.imp K J)) :=
        imp_trans hnegΔ_RHS1 (Prov.affix hKR (Prov.id J))
      have hKJ_Δ : Prov (.imp (.neg (.imp K J)) (clauseDisj Δ)) :=
        imp_trans (Prov.contrap hnegΔ_KJ) (Prov.dne (clauseDisj Δ))
      have hΓ_KJ : Prov (.imp (clauseConj Γ) (.neg (.imp K J))) :=
        imp_trans
          (conjForm_le_mem (List.mem_map_of_mem (f := Lit.toForm) hUV))
          (Prov.contrap (Prov.affix hUK hJV))
      refine ⟨.neg (.imp K J), hΓ_KJ, hKJ_Δ, ?_⟩
      intro v hv
      simp only [Form.atoms, List.mem_append] at hv
      rcases hv with hvK | hvJ
      · have ⟨hvU, hvR⟩ := hKatoms v hvK
        exact ⟨toDNF_atoms true A Γ hΓ (.negImp U V) hUV v
            (by simp [Lit.toForm, Form.atoms, hvU]),
          hRHS1_atoms v hvR⟩
      · exact hJatoms v hvJ
  have hrow : ∀ Γ ∈ toDNF true A,
      ∃ I : Form, Prov (.imp (clauseConj Γ) I) ∧ Prov (.imp I B) ∧
        ∀ v ∈ I.atoms, v ∈ A.atoms ∧ v ∈ B.atoms := by
    intro Γ hΓ
    obtain ⟨I, hΓI, hIall, hIat⟩ :=
      combine_conj_interpolants (f := clauseDisj)
        (AtA := fun v => v ∈ A.atoms) (AtB := fun v => v ∈ B.atoms)
        hcnf_ne.1 (hleaf Γ hΓ)
    refine ⟨I, hΓI, ?_, hIat⟩
    have hIcnf : Prov (.imp I (cnfForm (toCNF B))) := by
      apply le_conjForm (map_ne_nil hcnf_ne.1)
      intro Q hQ
      obtain ⟨Δ, hΔ, rfl⟩ := List.mem_map.mp hQ
      exact hIall Δ hΔ
    exact imp_trans hIcnf hcnf_eq.2
  obtain ⟨C, hCall, hCB, hCat⟩ :=
    combine_disj_interpolants (f := clauseConj)
      (AtA := fun v => v ∈ A.atoms) (AtB := fun v => v ∈ B.atoms)
      hdnf_ne.1 hrow
  have hdnfC : Prov (.imp (dnfForm (toDNF true A)) C) := by
    apply disjForm_le (map_ne_nil hdnf_ne.1)
    intro Q hQ
    obtain ⟨Γ, hΓ, rfl⟩ := List.mem_map.mp hQ
    exact hCall Γ hΓ
  exact ⟨C, imp_trans hdnf_eq.1 hdnfC, hCB, hCat⟩

theorem goal_proof : Boundless.Problems.Curated.RelevantLogicBCraigInterpolation.Goal :=
  fun A B hAB => cip_by_depth (max (impDepth A) (impDepth B)) A B (Nat.le_refl _) hAB

end CraigInterpolation

end RelevantLogicBCraigInterpolationProof

theorem BR.solution : Boundless.Problems.Curated.RelevantLogicBCraigInterpolation.Goal :=
  RelevantLogicBCraigInterpolationProof.goal_proof
