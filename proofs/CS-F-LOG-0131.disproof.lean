import Boundless.Problems.Curated.HerFoCspNegativeConnected

namespace CS_F_LOG_0131_Disproof

open Boundless.Problems.Curated.HerFoCspNegativeConnected
attribute [local instance] Classical.propDecidable

/-! ### Core helpers (zero external Mathlib imports) -/

/-- Well-founded minimization on `Nat`. -/
theorem exists_min_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m < n, ¬ P m := by
  have haux : ∀ k, (∃ n ≤ k, P n) → ∃ n, P n ∧ ∀ m < n, ¬ P m := by
    intro k
    induction k with
    | zero =>
      rintro ⟨n, hn, hPn⟩
      have h0 : n = 0 := Nat.le_zero.mp hn
      subst h0
      exact ⟨0, hPn, fun _ hm => by omega⟩
    | succ k ih =>
      intro hex
      by_cases hle : ∃ n ≤ k, P n
      · exact ih hle
      · rcases hex with ⟨n, hn, hPn⟩
        have hnk : n = k + 1 := by
          apply Classical.byContradiction; intro hne
          exact hle ⟨n, by omega, hPn⟩
        subst hnk
        exact ⟨k + 1, hPn, fun m hm hPm => hle ⟨m, by omega, hPm⟩⟩
  rcases h with ⟨n, hPn⟩
  exact haux n ⟨n, Nat.le_refl n, hPn⟩

/-- Pigeonhole principle: any map `Fin (N + 1) → Fin N` has a collision. -/
theorem fin_pigeonhole : ∀ (N : Nat) (f : Fin (N + 1) → Fin N),
    ∃ i j : Fin (N + 1), i.val < j.val ∧ f i = f j := by
  intro N
  induction N with
  | zero =>
    intro f
    exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | succ N ih =>
    intro f
    by_cases hhit : ∃ i : Fin (N + 2), i.val < N + 1 ∧ f i = f ⟨N + 1, by omega⟩
    · rcases hhit with ⟨i, hi, heq⟩
      exact ⟨i, ⟨N + 1, by omega⟩, hi, heq⟩
    · let topVal := (f ⟨N + 1, by omega⟩).val
      let g : Fin (N + 1) → Fin N := fun i =>
        let fi := f ⟨i.val, by omega⟩
        if hlt : fi.val < topVal then ⟨fi.val, by omega⟩
        else ⟨fi.val - 1, by
          have hne : fi.val ≠ topVal := by
            intro heq
            apply hhit
            refine ⟨⟨i.val, by omega⟩, i.isLt, Fin.ext heq⟩
          have := fi.isLt
          omega⟩
      rcases ih g with ⟨i, j, hij, hge⟩
      have hfi_ne : (f ⟨i.val, by omega⟩).val ≠ topVal := by
        intro heq; exact hhit ⟨⟨i.val, by omega⟩, i.isLt, Fin.ext heq⟩
      have hfj_ne : (f ⟨j.val, by omega⟩).val ≠ topVal := by
        intro heq; exact hhit ⟨⟨j.val, by omega⟩, j.isLt, Fin.ext heq⟩
      have hval : (g i).val = (g j).val := congrArg Fin.val hge
      have hfeq : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := by
        apply Fin.ext
        dsimp only [g] at hval
        split at hval <;> split at hval <;> dsimp only at hval <;> omega
      exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, hij, hfeq⟩

/-- Given a list `xs` of elements in `Fin (2 * M)` with `xs.length < M`, there is an element
below `M` not in `xs`, and an element at least `M` not in `xs`. -/
theorem exists_fresh_in_range (M : Nat) (lo : Nat) (xs : List Nat) (hlen : xs.length < M) :
    ∃ v : Nat, lo ≤ v ∧ v < lo + M ∧ v ∉ xs := by
  apply Classical.byContradiction; intro hall
  have hmem : ∀ i : Fin M, lo + i.val ∈ xs := by
    intro i
    apply Classical.byContradiction; intro hnot
    exact hall ⟨lo + i.val, by omega, by omega, hnot⟩
  have haux : ∀ (L : List Nat) (k : Nat) (f : Fin k → Nat),
      (∀ i j, f i = f j → i = j) → (∀ i, f i ∈ L) → k ≤ L.length := by
    intro L
    induction L with
    | nil =>
      intro k f _ hmem'
      cases k with
      | zero => exact Nat.le_refl 0
      | succ k => cases hmem' ⟨0, Nat.zero_lt_succ k⟩
    | cons a rest ih =>
      intro k f hinj hmem'
      cases k with
      | zero => exact Nat.zero_le _
      | succ k =>
        by_cases ha : ∃ i0 : Fin (k + 1), f i0 = a
        · rcases ha with ⟨i0, hi0⟩
          let g : Fin k → Nat := fun j =>
            if j.val < i0.val then f ⟨j.val, by omega⟩ else f ⟨j.val + 1, by omega⟩
          have hginj : ∀ u v, g u = g v → u = v := by
            intro u v huv
            dsimp only [g] at huv
            split at huv <;> split at huv
            · have := congrArg Fin.val (hinj _ _ huv); exact Fin.ext (by dsimp at this; omega)
            · have := congrArg Fin.val (hinj _ _ huv); dsimp at this; omega
            · have := congrArg Fin.val (hinj _ _ huv); dsimp at this; omega
            · have := congrArg Fin.val (hinj _ _ huv); exact Fin.ext (by dsimp at this; omega)
          have hgmem : ∀ j : Fin k, g j ∈ rest := by
            intro j
            dsimp only [g]
            split
            · have hne : f ⟨j.val, by omega⟩ ≠ a := by
                intro heq
                have := congrArg Fin.val (hinj _ _ (heq.trans hi0.symm))
                dsimp at this; omega
              rcases List.mem_cons.mp (hmem' ⟨j.val, by omega⟩) with heq | hrest
              · exact False.elim (hne heq)
              · exact hrest
            · have hne : f ⟨j.val + 1, by omega⟩ ≠ a := by
                intro heq
                have := congrArg Fin.val (hinj _ _ (heq.trans hi0.symm))
                dsimp at this; omega
              rcases List.mem_cons.mp (hmem' ⟨j.val + 1, by omega⟩) with heq | hrest
              · exact False.elim (hne heq)
              · exact hrest
          have hle := ih k g hginj hgmem
          simp only [List.length_cons]
          omega
        · have hgmem : ∀ i : Fin (k + 1), f i ∈ rest := by
            intro i
            rcases List.mem_cons.mp (hmem' i) with heq | hrest
            · exact False.elim (ha ⟨i, heq⟩)
            · exact hrest
          have hle := ih (k + 1) f hinj hgmem
          simp only [List.length_cons]
          omega
  have hle := haux xs M (fun i => lo + i.val) (fun i j h => Fin.ext (by omega)) hmem
  omega

/-! ### Signature `{EQ, N}` and the CSP class `CSP(Nat, =, !=)` -/

def eqNSig : RelSig where
  numRels := 2
  arityPred := fun _ => 1

def rEQ : Fin eqNSig.numRels := ⟨0, by decide⟩
def rN : Fin eqNSig.numRels := ⟨1, by decide⟩

def fin2_0 {r : Fin eqNSig.numRels} : Fin (eqNSig.arityPred r + 1) :=
  ⟨0, Nat.zero_lt_succ _⟩

def fin2_1 {r : Fin eqNSig.numRels} : Fin (eqNSig.arityPred r + 1) :=
  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩

def pair2 {α : Type} {k : Nat} (a b : α) : Fin (k + 1) → α :=
  fun i => if i.val = 0 then a else b

@[simp] theorem fin2_0_val {r : Fin eqNSig.numRels} : (fin2_0 (r := r)).val = 0 := rfl
@[simp] theorem fin2_1_val {r : Fin eqNSig.numRels} : (fin2_1 (r := r)).val = 1 := rfl

@[simp] theorem pair2_apply {α : Type} {k : Nat} (a b : α) (i : Fin (k + 1)) :
    pair2 (k := k) a b i = if i.val = 0 then a else b := rfl

theorem map_pair2 {α β : Type} {k : Nat} (f : α → β) (a b : α) :
    (fun i : Fin (k + 1) => f (pair2 a b i)) = pair2 (k := k) (f a) (f b) := by
  funext i
  dsimp only [pair2]
  split <;> rfl

theorem pair2_eq_of_arity {α : Type} (r : Fin eqNSig.numRels)
    (t : Fin (eqNSig.arityPred r + 1) → α) :
    t = pair2 (t fin2_0) (t fin2_1) := by
  funext ⟨i, hi⟩
  have hi2 : i < 2 := hi
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => omega

/-- Undirected `EQ`-adjacency. -/
def eqAdj (A : FinStruct eqNSig) (u v : Fin (A.domPred + 1)) : Prop :=
  A.interp rEQ (pair2 u v) = true ∨ A.interp rEQ (pair2 v u) = true

theorem eqAdj_symm {A : FinStruct eqNSig} {u v : Fin (A.domPred + 1)} :
    eqAdj A u v → eqAdj A v u := fun h => h.elim Or.inr Or.inl

/-- Reachability along undirected `EQ`-edges. -/
inductive EqReach (A : FinStruct eqNSig) : Fin (A.domPred + 1) → Fin (A.domPred + 1) → Prop where
  | refl (u : Fin (A.domPred + 1)) : EqReach A u u
  | step {u v w : Fin (A.domPred + 1)} : eqAdj A u v → EqReach A v w → EqReach A u w

theorem eqReach_trans {A : FinStruct eqNSig} {u v w : Fin (A.domPred + 1)}
    (h1 : EqReach A u v) (h2 : EqReach A v w) : EqReach A u w := by
  induction h1 with
  | refl _ => exact h2
  | step hadj _ ih => exact .step hadj (ih h2)

theorem eqReach_symm {A : FinStruct eqNSig} {u v : Fin (A.domPred + 1)}
    (h : EqReach A u v) : EqReach A v u := by
  induction h with
  | refl u => exact .refl u
  | step hadj _ ih => exact eqReach_trans ih (.step (eqAdj_symm hadj) (.refl _))

theorem eqReach_hom {A B : FinStruct eqNSig} {h : Fin (A.domPred + 1) → Fin (B.domPred + 1)}
    (hhom : IsHom A B h) {u v : Fin (A.domPred + 1)} (hr : EqReach A u v) :
    EqReach B (h u) (h v) := by
  induction hr with
  | refl u => exact .refl (h u)
  | @step u v w hadj _ ih =>
    have hadj' : eqAdj B (h u) (h v) := by
      rcases hadj with h1 | h2
      · left
        have := hhom rEQ (pair2 u v) h1
        rw [map_pair2] at this
        exact this
      · right
        have := hhom rEQ (pair2 v u) h2
        rw [map_pair2] at this
        exact this
    exact .step hadj' ih

/-- Semantic characterization of `CSP(Nat, =, !=)`. -/
def InCSP (A : FinStruct eqNSig) : Prop :=
  ∀ u v : Fin (A.domPred + 1), EqReach A u v → A.interp rN (pair2 u v) = false

theorem allLeft_pair2 (r : Fin eqNSig.numRels) (nA a b : Nat) :
    allLeft nA (pair2 (k := eqNSig.arityPred r) a b) = true ↔ a < nA ∧ b < nA := by
  change allLeft nA (pair2 (k := 1) a b) = true ↔ a < nA ∧ b < nA
  simp [allLeft, List.finRange, pair2]

theorem allRight_pair2 (r : Fin eqNSig.numRels) (nA a b : Nat) :
    allRight nA (pair2 (k := eqNSig.arityPred r) a b) = true ↔ nA ≤ a ∧ nA ≤ b := by
  change allRight nA (pair2 (k := 1) a b) = true ↔ nA ≤ a ∧ nA ≤ b
  simp [allRight, List.finRange, pair2]

theorem disjointUnion_interp_pair2 (A B : FinStruct eqNSig) (r : Fin eqNSig.numRels)
    (u v : Fin ((disjointUnion A B).domPred + 1)) :
    (disjointUnion A B).interp r (pair2 u v) =
      if hu : u.val < A.domPred + 1 then
        if hv : v.val < A.domPred + 1 then A.interp r (pair2 ⟨u.val, hu⟩ ⟨v.val, hv⟩)
        else false
      else
        if hv : v.val < A.domPred + 1 then false
        else B.interp r (pair2 ⟨u.val - (A.domPred + 1), by have := u.isLt; dsimp [disjointUnion] at this; omega⟩
                               ⟨v.val - (A.domPred + 1), by have := v.isLt; dsimp [disjointUnion] at this; omega⟩) := by
  change (if allLeft (A.domPred + 1) (fun i => (pair2 u v i).val) = true then
            A.interp r (fun i => if h : (pair2 u v i).val < A.domPred + 1 then ⟨(pair2 u v i).val, h⟩ else ⟨0, Nat.zero_lt_succ _⟩)
          else if allRight (A.domPred + 1) (fun i => (pair2 u v i).val) = true then
            B.interp r (fun i => if h : (pair2 u v i).val - (A.domPred + 1) < B.domPred + 1 then ⟨(pair2 u v i).val - (A.domPred + 1), h⟩ else ⟨0, Nat.zero_lt_succ _⟩)
          else false) = _
  rw [map_pair2 Fin.val u v]
  by_cases hu : u.val < A.domPred + 1 <;> by_cases hv : v.val < A.domPred + 1
  · have hl : allLeft (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val) = true :=
      (allLeft_pair2 r _ _ _).mpr ⟨hu, hv⟩
    simp only [hl, ite_true, hu, hv, dite_true]
    congr 1; funext ⟨i, hi⟩
    have hi2 : i < 2 := hi
    cases i with | zero => simp [pair2, hu] | succ i => cases i with | zero => simp [pair2, hv] | succ i => omega
  · have hl : allLeft (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val) = false := by
      cases h : allLeft (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val)
      · rfl
      · exfalso; exact hv ((allLeft_pair2 r _ _ _).mp h).2
    have hr : allRight (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val) = false := by
      cases h : allRight (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val)
      · rfl
      · exfalso; have := ((allRight_pair2 r _ _ _).mp h).1; omega
    simp [hl, hr, hu, hv]
  · have hl : allLeft (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val) = false := by
      cases h : allLeft (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val)
      · rfl
      · exfalso; exact hu ((allLeft_pair2 r _ _ _).mp h).1
    have hr : allRight (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val) = false := by
      cases h : allRight (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val)
      · rfl
      · exfalso; have := ((allRight_pair2 r _ _ _).mp h).2; omega
    simp [hl, hr, hu, hv]
  · have hl : allLeft (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val) = false := by
      cases h : allLeft (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val)
      · rfl
      · exfalso; exact hu ((allLeft_pair2 r _ _ _).mp h).1
    have hr : allRight (A.domPred + 1) (pair2 (k := eqNSig.arityPred r) u.val v.val) = true :=
      (allRight_pair2 r _ _ _).mpr ⟨by omega, by omega⟩
    simp only [hl, hr, Bool.false_eq_true, ite_false, ite_true, hu, hv, dite_false]
    congr 1
    funext ⟨i, hi⟩
    have hi2 : i < 2 := hi
    have huLt := u.isLt; have hvLt := v.isLt
    dsimp [disjointUnion] at huLt hvLt
    cases i with
    | zero =>
      have h1 : u.val - (A.domPred + 1) < B.domPred + 1 := by omega
      simp [pair2, h1]
    | succ i =>
      cases i with
      | zero =>
        have h2 : v.val - (A.domPred + 1) < B.domPred + 1 := by omega
        simp [pair2, h2]
      | succ i => omega

theorem inCSP_isCSPClass : IsCSPClass InCSP := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨0, fun _ _ => false⟩, fun _ _ _ => rfl⟩
  · intro A B ⟨h, hhom⟩ hB u v hreach
    have hreachB := eqReach_hom hhom hreach
    have hfalseB := hB (h u) (h v) hreachB
    cases hA : A.interp rN (pair2 u v)
    · rfl
    · exfalso
      have htrueB := hhom rN (pair2 u v) hA
      rw [map_pair2] at htrueB
      rw [hfalseB] at htrueB
      cases htrueB
  · intro A B hA hB
    have hleft : ∀ u v : Fin ((disjointUnion A B).domPred + 1),
        EqReach (disjointUnion A B) u v →
        ∀ (hu : u.val < A.domPred + 1), ∃ (hv : v.val < A.domPred + 1), EqReach A ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
      intro u v hreach
      induction hreach with
      | refl u => intro hu; exact ⟨hu, .refl _⟩
      | @step u v w hadj _ ih =>
        intro hu
        have hv : v.val < A.domPred + 1 := by
          apply Classical.byContradiction; intro hnv
          rcases hadj with h1 | h2
          · rw [disjointUnion_interp_pair2] at h1
            simp only [hu, hnv, dite_true, dite_false] at h1
            cases h1
          · rw [disjointUnion_interp_pair2] at h2
            simp only [hu, hnv, dite_true, dite_false] at h2
            cases h2
        have hadjA : eqAdj A ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
          rcases hadj with h1 | h2
          · left; rw [disjointUnion_interp_pair2] at h1; simpa [hu, hv] using h1
          · right; rw [disjointUnion_interp_pair2] at h2; simpa [hu, hv] using h2
        rcases ih hv with ⟨hw, hrw⟩
        exact ⟨hw, .step hadjA hrw⟩
    have hright : ∀ u v : Fin ((disjointUnion A B).domPred + 1),
        EqReach (disjointUnion A B) u v →
        ∀ (hu : ¬ u.val < A.domPred + 1), ∃ (hv : ¬ v.val < A.domPred + 1),
          EqReach B ⟨u.val - (A.domPred + 1), by have := u.isLt; dsimp [disjointUnion] at this; omega⟩
                    ⟨v.val - (A.domPred + 1), by have := v.isLt; dsimp [disjointUnion] at this; omega⟩ := by
      intro u v hreach
      induction hreach with
      | refl u => intro hu; exact ⟨hu, .refl _⟩
      | @step u v w hadj _ ih =>
        intro hu
        have hv : ¬ v.val < A.domPred + 1 := by
          intro hvv
          rcases hadj with h1 | h2
          · rw [disjointUnion_interp_pair2] at h1
            simp only [hu, hvv, dite_true, dite_false] at h1
            cases h1
          · rw [disjointUnion_interp_pair2] at h2
            simp only [hu, hvv, dite_true, dite_false] at h2
            cases h2
        have hadjB : eqAdj B
            ⟨u.val - (A.domPred + 1), by have := u.isLt; dsimp [disjointUnion] at this; omega⟩
            ⟨v.val - (A.domPred + 1), by have := v.isLt; dsimp [disjointUnion] at this; omega⟩ := by
          rcases hadj with h1 | h2
          · left; rw [disjointUnion_interp_pair2] at h1; simpa [hu, hv] using h1
          · right; rw [disjointUnion_interp_pair2] at h2; simpa [hu, hv] using h2
        rcases ih hv with ⟨hw, hrw⟩
        exact ⟨hw, .step hadjB hrw⟩
    intro u v hreach
    rw [disjointUnion_interp_pair2]
    by_cases hu : u.val < A.domPred + 1
    · rcases hleft u v hreach hu with ⟨hv, hrA⟩
      simp only [hu, hv, dite_true]
      exact hA _ _ hrA
    · rcases hright u v hreach hu with ⟨hv, hrB⟩
      simp only [hu, hv, dite_false]
      exact hB _ _ hrB

/-! ### First-order sentence `phiCSP` with `Her phiCSP = InCSP` -/

def foRel2 (r : Fin eqNSig.numRels) (x y : Nat) : FOFormula eqNSig :=
  .rel r (pair2 x y)

def foNeq (x y : Nat) : FOFormula eqNSig :=
  .not (.eq x y)

def foImp (p q : FOFormula eqNSig) : FOFormula eqNSig :=
  foOr (.not p) q

def foAdj (x y : Nat) : FOFormula eqNSig :=
  .and (foNeq x y) (foOr (foRel2 rEQ x y) (foRel2 rEQ y x))

def foDeg1 (u w w' : Nat) : FOFormula eqNSig :=
  .ex w (.and (foAdj u w) (foForall w' (foImp (foAdj u w') (.eq w' w))))

def foDeg2 (u w1 w2 w' : Nat) : FOFormula eqNSig :=
  .ex w1 (.ex w2 (.and (foNeq w1 w2)
    (.and (foAdj u w1)
      (.and (foAdj u w2)
        (foForall w' (foImp (foAdj u w') (foOr (.eq w' w1) (.eq w' w2))))))))

def phiBad : FOFormula eqNSig :=
  foOr (.ex 0 (foRel2 rN 0 0))
    (.ex 0 (.ex 1 (.and (foNeq 0 1)
      (.and (foRel2 rN 0 1)
        (.and (foDeg1 0 3 5)
          (.and (foDeg1 1 3 5)
            (foForall 2 (foOr (.eq 2 0) (foOr (.eq 2 1) (foDeg2 2 3 4 5))))))))))

def phiCSP : FOFormula eqNSig := .not phiBad

theorem foOr_closedIn {sig : RelSig} {bound : List Nat} {p q : FOFormula sig}
    (hp : p.closedIn bound) (hq : q.closedIn bound) : (foOr p q).closedIn bound :=
  ⟨hp, hq⟩

theorem foForall_closedIn {sig : RelSig} {bound : List Nat} {x : Nat} {p : FOFormula sig}
    (hp : p.closedIn (x :: bound)) : (foForall x p).closedIn bound := hp

theorem foRel2_closedIn {bound : List Nat} {r : Fin eqNSig.numRels} {x y : Nat}
    (hx : x ∈ bound) (hy : y ∈ bound) : (foRel2 r x y).closedIn bound := by
  intro ⟨i, hi⟩
  have hi2 : i < 2 := hi
  cases i with
  | zero => exact hx
  | succ i => cases i with | zero => exact hy | succ i => omega

theorem phiCSP_isSentence : IsSentence phiCSP := by
  dsimp only [IsSentence, phiCSP, phiBad, foOr, foForall, foDeg1, foDeg2, foImp, foAdj, foNeq, FOFormula.closedIn]
  refine ⟨?_, ?_⟩
  · exact foRel2_closedIn (by simp) (by simp)
  · refine ⟨⟨by simp, by simp⟩, ⟨foRel2_closedIn (by simp) (by simp), ?_, ?_, ?_⟩⟩
    · exact ⟨⟨⟨by simp, by simp⟩, foRel2_closedIn (by simp) (by simp), foRel2_closedIn (by simp) (by simp)⟩,
        ⟨⟨⟨by simp, by simp⟩, foRel2_closedIn (by simp) (by simp), foRel2_closedIn (by simp) (by simp)⟩, ⟨by simp, by simp⟩⟩⟩
    · exact ⟨⟨⟨by simp, by simp⟩, foRel2_closedIn (by simp) (by simp), foRel2_closedIn (by simp) (by simp)⟩,
        ⟨⟨⟨by simp, by simp⟩, foRel2_closedIn (by simp) (by simp), foRel2_closedIn (by simp) (by simp)⟩, ⟨by simp, by simp⟩⟩⟩
    · refine ⟨⟨by simp, by simp⟩, ⟨⟨by simp, by simp⟩, ?_⟩⟩
      exact ⟨⟨by simp, by simp⟩,
        ⟨⟨⟨by simp, by simp⟩, foRel2_closedIn (by simp) (by simp), foRel2_closedIn (by simp) (by simp)⟩,
        ⟨⟨⟨by simp, by simp⟩, foRel2_closedIn (by simp) (by simp), foRel2_closedIn (by simp) (by simp)⟩,
        ⟨⟨⟨by simp, by simp⟩, foRel2_closedIn (by simp) (by simp), foRel2_closedIn (by simp) (by simp)⟩,
          ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩⟩⟩⟩⟩

@[simp] theorem evalFO_foOr {sig : RelSig} (A : FinStruct sig)
    (env : Nat → Fin (A.domPred + 1)) (p q : FOFormula sig) :
    evalFO A env (foOr p q) ↔ evalFO A env p ∨ evalFO A env q := by
  simp only [foOr, evalFO]
  by_cases hp : evalFO A env p <;> by_cases hq : evalFO A env q <;> simp [hp, hq]

@[simp] theorem evalFO_foForall {sig : RelSig} (A : FinStruct sig)
    (env : Nat → Fin (A.domPred + 1)) (x : Nat) (p : FOFormula sig) :
    evalFO A env (foForall x p) ↔ ∀ a : Fin (A.domPred + 1), evalFO A (updateEnv env x a) p := by
  simp only [foForall, evalFO]
  constructor
  · intro h a
    apply Classical.byContradiction; intro hn
    exact h ⟨a, hn⟩
  · rintro h ⟨a, hn⟩
    exact hn (h a)

@[simp] theorem evalFO_foImp (A : FinStruct eqNSig)
    (env : Nat → Fin (A.domPred + 1)) (p q : FOFormula eqNSig) :
    evalFO A env (foImp p q) ↔ (evalFO A env p → evalFO A env q) := by
  simp only [foImp, evalFO_foOr, evalFO]
  by_cases hp : evalFO A env p <;> simp [hp]

@[simp] theorem evalFO_foRel2 (A : FinStruct eqNSig)
    (env : Nat → Fin (A.domPred + 1)) (r : Fin eqNSig.numRels) (x y : Nat) :
    evalFO A env (foRel2 r x y) ↔ A.interp r (pair2 (env x) (env y)) = true := by
  simp only [foRel2, evalFO, map_pair2]

def adjNeq (A : FinStruct eqNSig) (u v : Fin (A.domPred + 1)) : Prop :=
  u ≠ v ∧ eqAdj A u v

theorem adjNeq_symm {A : FinStruct eqNSig} {u v : Fin (A.domPred + 1)} :
    adjNeq A u v → adjNeq A v u := fun ⟨hne, h⟩ => ⟨hne.symm, eqAdj_symm h⟩

def HasDeg1 (A : FinStruct eqNSig) (u : Fin (A.domPred + 1)) : Prop :=
  ∃ w, adjNeq A u w ∧ ∀ w', adjNeq A u w' → w' = w

def HasDeg2 (A : FinStruct eqNSig) (u : Fin (A.domPred + 1)) : Prop :=
  ∃ w₁ w₂, w₁ ≠ w₂ ∧ adjNeq A u w₁ ∧ adjNeq A u w₂ ∧
    ∀ w', adjNeq A u w' → w' = w₁ ∨ w' = w₂

@[simp] theorem evalFO_foAdj (A : FinStruct eqNSig)
    (env : Nat → Fin (A.domPred + 1)) (x y : Nat) :
    evalFO A env (foAdj x y) ↔ adjNeq A (env x) (env y) := by
  simp only [foAdj, foNeq, evalFO, evalFO_foOr, evalFO_foRel2, adjNeq, eqAdj]

theorem evalFO_foDeg1 (A : FinStruct eqNSig) (env : Nat → Fin (A.domPred + 1))
    {u w w' : Nat} (huw : u ≠ w) (huw' : u ≠ w') (hww' : w ≠ w') :
    evalFO A env (foDeg1 u w w') ↔ HasDeg1 A (env u) := by
  simp only [foDeg1, evalFO, evalFO_foAdj, evalFO_foForall, evalFO_foImp, HasDeg1]
  have h1 : ∀ a, updateEnv env w a u = env u := fun a => by simp [updateEnv, huw]
  have h2 : ∀ a b, updateEnv (updateEnv env w a) w' b u = env u := fun a b => by
    simp [updateEnv, huw', huw]
  have h3 : ∀ a b, updateEnv (updateEnv env w a) w' b w = a := fun a b => by
    simp [updateEnv, hww']
  have h4 : ∀ a b, updateEnv (updateEnv env w a) w' b w' = b := fun a b => by
    simp [updateEnv]
  have h5 : ∀ a, updateEnv env w a w = a := fun a => by simp [updateEnv]
  simp only [h1, h2, h3, h4, h5]

theorem evalFO_foDeg2 (A : FinStruct eqNSig) (env : Nat → Fin (A.domPred + 1))
    {u w1 w2 w' : Nat} (hu1 : u ≠ w1) (hu2 : u ≠ w2) (hu' : u ≠ w')
    (h12 : w1 ≠ w2) (h1' : w1 ≠ w') (h2' : w2 ≠ w') :
    evalFO A env (foDeg2 u w1 w2 w') ↔ HasDeg2 A (env u) := by
  simp only [foDeg2, foNeq, evalFO, evalFO_foAdj, evalFO_foForall, evalFO_foImp, evalFO_foOr, HasDeg2]
  have hu : ∀ a b, updateEnv (updateEnv env w1 a) w2 b u = env u := fun a b => by
    simp [updateEnv, hu2, hu1]
  have hu3 : ∀ a b c, updateEnv (updateEnv (updateEnv env w1 a) w2 b) w' c u = env u := fun a b c => by
    simp [updateEnv, hu', hu2, hu1]
  have h_w1 : ∀ a b, updateEnv (updateEnv env w1 a) w2 b w1 = a := fun a b => by
    simp [updateEnv, h12]
  have h_w2 : ∀ a b, updateEnv (updateEnv env w1 a) w2 b w2 = b := fun a b => by
    simp [updateEnv]
  have h_w1' : ∀ a b c, updateEnv (updateEnv (updateEnv env w1 a) w2 b) w' c w1 = a := fun a b c => by
    simp [updateEnv, h1', h12]
  have h_w2' : ∀ a b c, updateEnv (updateEnv (updateEnv env w1 a) w2 b) w' c w2 = b := fun a b c => by
    simp [updateEnv, h2']
  have h_w' : ∀ a b c, updateEnv (updateEnv (updateEnv env w1 a) w2 b) w' c w' = c := fun a b c => by
    simp [updateEnv]
  simp only [hu, hu3, h_w1, h_w2, h_w1', h_w2', h_w']

theorem evalFO_phiBad_iff (A : FinStruct eqNSig) (env : Nat → Fin (A.domPred + 1)) :
    evalFO A env phiBad ↔
      (∃ x, A.interp rN (pair2 x x) = true) ∨
      (∃ x y, x ≠ y ∧ A.interp rN (pair2 x y) = true ∧
        HasDeg1 A x ∧ HasDeg1 A y ∧ ∀ z, z = x ∨ z = y ∨ HasDeg2 A z) := by
  simp only [phiBad, foNeq, evalFO_foOr, evalFO, evalFO_foRel2, evalFO_foForall]
  constructor
  · rintro (⟨x, hx⟩ | ⟨x, y, hxy, hN, hd1x, hd1y, hall⟩)
    · left; refine ⟨x, ?_⟩; simpa [updateEnv] using hx
    · right
      have hne : x ≠ y := by simpa [updateEnv] using hxy
      have hN' : A.interp rN (pair2 x y) = true := by simpa [updateEnv] using hN
      have hx1 : HasDeg1 A x := by
        have := (evalFO_foDeg1 A (updateEnv (updateEnv env 0 x) 1 y)
          (by decide) (by decide) (by decide)).mp hd1x
        simpa [updateEnv] using this
      have hy1 : HasDeg1 A y := by
        have := (evalFO_foDeg1 A (updateEnv (updateEnv env 0 x) 1 y)
          (by decide) (by decide) (by decide)).mp hd1y
        simpa [updateEnv] using this
      refine ⟨x, y, hne, hN', hx1, hy1, fun z => ?_⟩
      have hz := hall z
      rcases hz with hzx | hzy | hd2
      · left; simpa [updateEnv] using hzx
      · right; left; simpa [updateEnv] using hzy
      · right; right
        have := (evalFO_foDeg2 A (updateEnv (updateEnv (updateEnv env 0 x) 1 y) 2 z)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mp hd2
        simpa [updateEnv] using this
  · rintro (⟨x, hx⟩ | ⟨x, y, hne, hN, hx1, hy1, hall⟩)
    · left; refine ⟨x, ?_⟩; simpa [updateEnv] using hx
    · right
      refine ⟨x, y, by simpa [updateEnv] using hne, by simpa [updateEnv] using hN, ?_, ?_, ?_⟩
      · exact (evalFO_foDeg1 A (updateEnv (updateEnv env 0 x) 1 y)
          (by decide) (by decide) (by decide)).mpr (by simpa [updateEnv] using hx1)
      · exact (evalFO_foDeg1 A (updateEnv (updateEnv env 0 x) 1 y)
          (by decide) (by decide) (by decide)).mpr (by simpa [updateEnv] using hy1)
      · intro z
        rcases hall z with rfl | rfl | hd2
        · left; simp [updateEnv]
        · right; left; simp [updateEnv]
        · right; right
          exact (evalFO_foDeg2 A (updateEnv (updateEnv (updateEnv env 0 x) 1 y) 2 z)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
            (by simpa [updateEnv] using hd2)

/-- Deterministic degree-1/2 walk lemma: if `x ≠ y` both have degree 1 and all other vertices
have degree 2, then `y` is reachable from `x`. -/
theorem eqReach_of_deg1_deg2 (B : FinStruct eqNSig) (x y : Fin (B.domPred + 1))
    (_hne : x ≠ y) (hx : HasDeg1 B x) (_hy : HasDeg1 B y)
    (hall : ∀ z, z = x ∨ z = y ∨ HasDeg2 B z) :
    EqReach B x y := by
  let nextVert (prev curr : Fin (B.domPred + 1)) : Fin (B.domPred + 1) :=
    if h : ∃ w, adjNeq B curr w ∧ w ≠ prev then Classical.choose h else curr
  have hnext_spec : ∀ prev curr, curr ≠ x → curr ≠ y → adjNeq B prev curr →
      adjNeq B curr (nextVert prev curr) ∧ nextVert prev curr ≠ prev := by
    intro prev curr hcx hcy _hadj
    have hd2 : HasDeg2 B curr := by
      rcases hall curr with rfl | rfl | hd2
      · exact False.elim (hcx rfl)
      · exact False.elim (hcy rfl)
      · exact hd2
    rcases hd2 with ⟨w₁, w₂, hwne, h1, h2, _⟩
    have hex : ∃ w, adjNeq B curr w ∧ w ≠ prev := by
      by_cases hp1 : prev = w₁
      · exact ⟨w₂, h2, fun h => hwne (hp1.symm.trans h.symm)⟩
      · exact ⟨w₁, h1, fun h => hp1 h.symm⟩
    simpa [nextVert, hex] using Classical.choose_spec hex
  have hdeg2_only_two : ∀ u a b c : Fin (B.domPred + 1),
      HasDeg2 B u → a ≠ b → adjNeq B u a → adjNeq B u b → adjNeq B u c →
      c = a ∨ c = b := by
    intro u a b c ⟨w₁, w₂, _, _, _, huniq⟩ hab ha hb hc
    rcases huniq a ha with rfl | rfl <;> rcases huniq b hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact huniq c hc
    · exact (huniq c hc).symm
    · exact False.elim (hab rfl)
  let x1 : Fin (B.domPred + 1) := Classical.choose hx
  have hx1_spec : adjNeq B x x1 ∧ ∀ w', adjNeq B x w' → w' = x1 := Classical.choose_spec hx
  let walkPair : Nat → Fin (B.domPred + 1) × Fin (B.domPred + 1) :=
    Nat.rec (x, x1) (fun _ pr => (pr.2, nextVert pr.1 pr.2))
  let p (k : Nat) : Fin (B.domPred + 1) := (walkPair k).1
  have hp0 : p 0 = x := rfl
  have hp1 : p 1 = x1 := rfl
  have hp_snd : ∀ k, (walkPair k).2 = p (k + 1) := fun _ => rfl
  have hp_step : ∀ k, p (k + 2) = nextVert (p k) (p (k + 1)) := fun _ => rfl
  apply Classical.byContradiction; intro hnotReach
  have hinv : ∀ m : Nat,
      (∀ i ≤ m, EqReach B x (p i)) ∧
      (∀ i < m, adjNeq B (p i) (p (i + 1))) ∧
      (∀ i j, i < j → j ≤ m → p i ≠ p j) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i hi => by have h0 : i = 0 := Nat.le_zero.mp hi; subst h0; exact .refl x,
        fun _ hi => by omega, fun _ _ hij hj => by omega⟩
    | succ m ih =>
      rcases ih with ⟨hreach_ih, hadj_ih, hdist_ih⟩
      cases m with
      | zero =>
        refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
        · by_cases h0 : i = 0
          · subst h0; exact .refl x
          · have h1 : i = 1 := by omega
            subst h1; exact .step hx1_spec.1.2 (.refl x1)
        · have h0 : i = 0 := by omega
          subst h0; exact hx1_spec.1
        · have h0 : i = 0 := by omega
          have h1 : j = 1 := by omega
          subst h0; subst h1; exact hx1_spec.1.1
      | succ k =>
        have hpk1_ney : p (k + 1) ≠ y := fun heq => hnotReach (heq ▸ hreach_ih (k + 1) (Nat.le_refl _))
        have hpk1_nex : p (k + 1) ≠ x := fun heq => hdist_ih 0 (k + 1) (by omega) (Nat.le_refl _) (hp0.trans heq.symm)
        have hpk_adj : adjNeq B (p k) (p (k + 1)) := hadj_ih k (by omega)
        have hstep := hnext_spec (p k) (p (k + 1)) hpk1_nex hpk1_ney hpk_adj
        rw [← hp_step k] at hstep
        refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
        · by_cases hlt : i ≤ k + 1
          · exact hreach_ih i hlt
          · have heq : i = k + 2 := by omega
            subst heq
            exact eqReach_trans (hreach_ih (k + 1) (Nat.le_refl _)) (.step hstep.1.2 (.refl _))
        · by_cases hlt : i < k + 1
          · exact hadj_ih i hlt
          · have heq : i = k + 1 := by omega
            subst heq; exact hstep.1
        · by_cases hjle : j ≤ k + 1
          · exact hdist_ih i j hij hjle
          · have hjeq : j = k + 2 := by omega
            subst hjeq
            intro heq
            by_cases hi0 : i = 0
            · subst hi0
              have hx_adj : adjNeq B x (p (k + 1)) := by
                rw [← hp0, heq]; exact adjNeq_symm hstep.1
              have hpk1_eq : p (k + 1) = p 1 := hx1_spec.2 (p (k + 1)) hx_adj
              by_cases hk0 : k = 0
              · subst hk0; exact hstep.2 heq.symm
              · exact hdist_ih 1 (k + 1) (by omega) (Nat.le_refl _) hpk1_eq.symm
            · by_cases hik1 : i = k + 1
              · subst hik1; exact hstep.1.1 heq
              · by_cases hik : i = k
                · subst hik; exact hstep.2 heq.symm
                · have hpi_nex : p i ≠ x := fun h => hdist_ih 0 i (by omega) (by omega) (hp0.trans h.symm)
                  have hpi_ney : p i ≠ y := fun h => hnotReach (h ▸ hreach_ih i (by omega))
                  have hd2 : HasDeg2 B (p i) := by
                    rcases hall (p i) with h | h | h
                    · exact False.elim (hpi_nex h)
                    · exact False.elim (hpi_ney h)
                    · exact h
                  have ha1 : adjNeq B (p i) (p (i - 1)) := by
                    have h1 := hadj_ih (i - 1) (by omega)
                    have hsub : i - 1 + 1 = i := by omega
                    rw [hsub] at h1
                    exact adjNeq_symm h1
                  have ha2 : adjNeq B (p i) (p (i + 1)) := hadj_ih i (by omega)
                  have ha3 : adjNeq B (p i) (p (k + 1)) := by
                    rw [heq]; exact adjNeq_symm hstep.1
                  have hne12 : p (i - 1) ≠ p (i + 1) := hdist_ih (i - 1) (i + 1) (by omega) (by omega)
                  rcases hdeg2_only_two (p i) (p (i - 1)) (p (i + 1)) (p (k + 1)) hd2 hne12 ha1 ha2 ha3 with h1 | h2
                  · exact hdist_ih (i - 1) (k + 1) (by omega) (Nat.le_refl _) h1.symm
                  · exact hdist_ih (i + 1) (k + 1) (by omega) (Nat.le_refl _) h2.symm
  have hfinal := hinv (B.domPred + 1)
  rcases fin_pigeonhole (B.domPred + 1) (fun i => p i.val) with ⟨i, j, hij, heq⟩
  exact hfinal.2.2 i.val j.val hij (by omega) heq

/-- Direct path of length `d` along `eqAdj`. -/
def HasPath (A : FinStruct eqNSig) (d : Nat) (u v : Fin (A.domPred + 1)) : Prop :=
  ∃ p : Fin (d + 1) → Fin (A.domPred + 1),
    p ⟨0, Nat.zero_lt_succ d⟩ = u ∧
    p ⟨d, Nat.lt_succ_self d⟩ = v ∧
    ∀ i (hi : i < d), eqAdj A (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩)

theorem eqReach_imp_hasPath {A : FinStruct eqNSig} {u v : Fin (A.domPred + 1)}
    (hr : EqReach A u v) : ∃ d, HasPath A d u v := by
  induction hr with
  | refl u =>
    exact ⟨0, fun _ => u, rfl, rfl, fun _ hi => by omega⟩
  | @step u v w hadj _ ih =>
    rcases ih with ⟨d, p, hp0, hpd, hsteps⟩
    refine ⟨d + 1, fun i => if h0 : i.val = 0 then u else p ⟨i.val - 1, by omega⟩, rfl, ?_, ?_⟩
    · have hne : ¬ (d + 1 = 0) := Nat.succ_ne_zero d
      simp only [hne, dite_false, Nat.add_sub_cancel]
      exact hpd
    · intro i hi
      cases i with
      | zero =>
        have hne : ¬ (1 = 0) := Nat.succ_ne_zero 0
        simp only [dite_true, hne, dite_false, Nat.sub_self]
        rw [hp0]; exact hadj
      | succ i =>
        have hne1 : ¬ (i + 1 = 0) := Nat.succ_ne_zero i
        have hne2 : ¬ (i + 1 + 1 = 0) := Nat.succ_ne_zero (i + 1)
        simp only [hne1, hne2, dite_false, Nat.add_sub_cancel]
        exact hsteps i (by omega)

/-- Equivalence `Her phiCSP A ↔ InCSP A`. -/
theorem her_phiCSP_iff_inCSP (A : FinStruct eqNSig) : Her phiCSP A ↔ InCSP A := by
  constructor
  · intro hHer
    apply Classical.byContradiction; intro hnot
    have hex_bad : ∃ d, ∃ u v, HasPath A d u v ∧ A.interp rN (pair2 u v) = true := by
      apply Classical.byContradiction; intro hnone
      apply hnot
      intro u v hreach
      cases hN : A.interp rN (pair2 u v)
      · rfl
      · exfalso
        rcases eqReach_imp_hasPath hreach with ⟨d, hpath⟩
        exact hnone ⟨d, u, v, hpath, hN⟩
    rcases exists_min_nat (fun d => ∃ u v, HasPath A d u v ∧ A.interp rN (pair2 u v) = true) hex_bad with
      ⟨d, ⟨u, v, ⟨p, hp0, hpd, hsteps⟩, hNuv⟩, hmin⟩
    cases d with
    | zero =>
      have huv : u = v := hp0.symm.trans hpd
      subst huv
      let emb : Fin 1 → Fin (A.domPred + 1) := fun _ => u
      have hinj : ∀ i j : Fin 1, emb i = emb j → i = j := fun ⟨i, hi⟩ ⟨j, hj⟩ _ => Fin.ext (by omega)
      have hsat := hHer 0 emb hinj
      simp only [phiCSP, evalFO, evalFO_phiBad_iff] at hsat
      apply hsat
      left
      refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
      dsimp only [inducedSubstruct]
      rw [map_pair2 emb ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩]
      exact hNuv
    | succ d =>
      -- `p` is injective (otherwise shortcut contradicts `hmin`).
      have hinj : ∀ i j : Fin (d + 2), p i = p j → i = j := by
        intro i j hij
        apply Classical.byContradiction; intro hne
        have hlt_or : i.val < j.val ∨ j.val < i.val := by
          have : i.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        suffices hshort : ∀ a b : Fin (d + 2), a.val < b.val → p a = p b → False by
          rcases hlt_or with h | h
          · exact hshort i j h hij
          · exact hshort j i h hij.symm
        intro a b hab hpab
        have haLt := a.isLt; have hbLt := b.isLt
        let d' := d + 1 - (b.val - a.val)
        have hd'_lt : d' < d + 1 := by omega
        let q : Fin (d' + 1) → Fin (A.domPred + 1) := fun t =>
          if ht : t.val ≤ a.val then p ⟨t.val, by omega⟩
          else p ⟨t.val + (b.val - a.val), by have := t.isLt; omega⟩
        apply hmin d' hd'_lt
        refine ⟨u, v, ⟨q, ?_, ?_, ?_⟩, hNuv⟩
        · dsimp only [q]
          have h0le : 0 ≤ a.val := Nat.zero_le _
          simp only [h0le, dite_true]; exact hp0
        · dsimp only [q]
          by_cases hle : d' ≤ a.val
          · have hba : b.val = d + 1 := by omega
            have hda : d' = a.val := by omega
            simp only [hle, dite_true]
            have h1 : (⟨d', by omega⟩ : Fin (d + 2)) = a := Fin.ext hda
            have h2 : b = ⟨d + 1, by omega⟩ := Fin.ext hba
            rw [h1, hpab, h2]; exact hpd
          · simp only [hle, dite_false]
            have heq : (⟨d' + (b.val - a.val), by omega⟩ : Fin (d + 2)) = ⟨d + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq]; exact hpd
        · intro t ht
          dsimp only [q]
          by_cases h1 : t < a.val
          · have h1' : t ≤ a.val := by omega
            have h2' : t + 1 ≤ a.val := by omega
            simp only [h1', h2', dite_true]
            exact hsteps t (by omega)
          · by_cases h2 : t = a.val
            · have hle : t ≤ a.val := by omega
              have hgt : ¬ (t + 1 ≤ a.val) := by omega
              simp only [hle, hgt, dite_true, dite_false]
              have haeq : (⟨t, by omega⟩ : Fin (d + 2)) = a := Fin.ext h2
              have hbeq : (⟨t + 1 + (b.val - a.val), by omega⟩ : Fin (d + 2)) = ⟨b.val + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [haeq, hpab, hbeq]
              exact hsteps b.val (by omega)
            · have hgt1 : ¬ (t ≤ a.val) := by omega
              have hgt2 : ¬ (t + 1 ≤ a.val) := by omega
              simp only [hgt1, hgt2, dite_false]
              have h1 := hsteps (t + (b.val - a.val)) (by omega)
              have heq2 : (⟨t + 1 + (b.val - a.val), by omega⟩ : Fin (d + 2)) =
                  ⟨t + (b.val - a.val) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq2]; exact h1
      -- No chords `eqAdj A (p a) (p b)` with `a.val + 2 ≤ b.val`.
      have hnochord : ∀ a b : Fin (d + 2), a.val + 2 ≤ b.val → ¬ eqAdj A (p a) (p b) := by
        intro a b hab hadj_ab
        have haLt := a.isLt; have hbLt := b.isLt
        let d' := d + 1 - (b.val - a.val - 1)
        have hd'_lt : d' < d + 1 := by omega
        let q : Fin (d' + 1) → Fin (A.domPred + 1) := fun t =>
          if ht : t.val ≤ a.val then p ⟨t.val, by omega⟩
          else p ⟨t.val + (b.val - a.val - 1), by have := t.isLt; omega⟩
        apply hmin d' hd'_lt
        refine ⟨u, v, ⟨q, ?_, ?_, ?_⟩, hNuv⟩
        · dsimp only [q]
          have h0le : 0 ≤ a.val := Nat.zero_le _
          simp only [h0le, dite_true]; exact hp0
        · dsimp only [q]
          have hnotle : ¬ (d' ≤ a.val) := by omega
          simp only [hnotle, dite_false]
          have heq : (⟨d' + (b.val - a.val - 1), by omega⟩ : Fin (d + 2)) = ⟨d + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact hpd
        · intro t ht
          dsimp only [q]
          by_cases h1 : t < a.val
          · have h1' : t ≤ a.val := by omega
            have h2' : t + 1 ≤ a.val := by omega
            simp only [h1', h2', dite_true]
            exact hsteps t (by omega)
          · by_cases h2 : t = a.val
            · have hle : t ≤ a.val := by omega
              have hgt : ¬ (t + 1 ≤ a.val) := by omega
              simp only [hle, hgt, dite_true, dite_false]
              have haeq : (⟨t, by omega⟩ : Fin (d + 2)) = a := Fin.ext h2
              have hbeq : (⟨t + 1 + (b.val - a.val - 1), by omega⟩ : Fin (d + 2)) = b :=
                Fin.ext (by dsimp; omega)
              rw [haeq, hbeq]; exact hadj_ab
            · have hgt1 : ¬ (t ≤ a.val) := by omega
              have hgt2 : ¬ (t + 1 ≤ a.val) := by omega
              simp only [hgt1, hgt2, dite_false]
              have h1 := hsteps (t + (b.val - a.val - 1)) (by omega)
              have heq2 : (⟨t + 1 + (b.val - a.val - 1), by omega⟩ : Fin (d + 2)) =
                  ⟨t + (b.val - a.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq2]; exact h1
      let B := inducedSubstruct A p
      have hB_adj : ∀ a b : Fin (d + 2), adjNeq B a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
        intro a b
        constructor
        · rintro ⟨hne, hadj⟩
          have hadjA : eqAdj A (p a) (p b) := by
            rcases hadj with h1 | h2
            · left; dsimp only [B, inducedSubstruct] at h1; rw [map_pair2] at h1; exact h1
            · right; dsimp only [B, inducedSubstruct] at h2; rw [map_pair2] at h2; exact h2
          apply Classical.byContradiction; intro hnot1
          have hne_val : a.val ≠ b.val := fun h => hne (Fin.ext h)
          have hcases : a.val + 2 ≤ b.val ∨ b.val + 2 ≤ a.val := by omega
          rcases hcases with h1 | h2
          · exact hnochord a b h1 hadjA
          · exact hnochord b a h2 (eqAdj_symm hadjA)
        · intro hstep
          have hne : a ≠ b := fun h => by have := congrArg Fin.val h; omega
          refine ⟨hne, ?_⟩
          rcases hstep with h1 | h2
          · have hst := hsteps a.val (by omega)
            have hbeq : (⟨a.val + 1, by omega⟩ : Fin (d + 2)) = b := Fin.ext h1
            rw [hbeq] at hst
            rcases hst with h | h
            · left; dsimp only [B, inducedSubstruct]; rw [map_pair2]; exact h
            · right; dsimp only [B, inducedSubstruct]; rw [map_pair2]; exact h
          · have hst := hsteps b.val (by omega)
            have haeq : (⟨b.val + 1, by omega⟩ : Fin (d + 2)) = a := Fin.ext h2
            rw [haeq] at hst
            rcases hst with h | h
            · right; dsimp only [B, inducedSubstruct]; rw [map_pair2]; exact h
            · left; dsimp only [B, inducedSubstruct]; rw [map_pair2]; exact h
      have hsat := hHer (d + 1) p hinj
      simp only [phiCSP, evalFO, evalFO_phiBad_iff] at hsat
      apply hsat
      right
      refine ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨d + 1, Nat.lt_succ_self _⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · dsimp only [inducedSubstruct]; rw [map_pair2, hp0, hpd]; exact hNuv
      · refine ⟨⟨1, by show 1 < d + 2; omega⟩, (hB_adj _ _).mpr (Or.inl rfl), fun w hw => ?_⟩
        have h := (hB_adj _ _).mp hw
        exact Fin.ext (by dsimp at h ⊢; omega)
      · refine ⟨⟨d, by show d < d + 2; omega⟩, (hB_adj _ _).mpr (Or.inr rfl), fun w hw => ?_⟩
        have hwLt : w.val < d + 2 := w.isLt
        have h := (hB_adj _ _).mp hw
        exact Fin.ext (by dsimp at h ⊢; omega)
      · intro z
        have hzLt : z.val < d + 2 := z.isLt
        by_cases hz0 : z.val = 0
        · left; exact Fin.ext hz0
        · by_cases hzd : z.val = d + 1
          · right; left; exact Fin.ext hzd
          · right; right
            refine ⟨⟨z.val - 1, by show z.val - 1 < d + 2; omega⟩,
              ⟨z.val + 1, by show z.val + 1 < d + 2; omega⟩, ?_,
              (hB_adj _ _).mpr (Or.inr (by dsimp; omega)),
              (hB_adj _ _).mpr (Or.inl rfl),
              fun w hw => ?_⟩
            · intro h; have := congrArg Fin.val h; dsimp at this; omega
            · have h := (hB_adj _ _).mp hw
              rcases h with h1 | h2
              · right; exact Fin.ext (by dsimp at h1 ⊢; omega)
              · left; exact Fin.ext (by dsimp at h2 ⊢; omega)
  · intro hCSP m emb _
    have hCSP_B : InCSP (inducedSubstruct A emb) := by
      have hhom : IsHom (inducedSubstruct A emb) A emb := fun _ _ h => h
      exact inCSP_isCSPClass.2.1 _ _ ⟨emb, hhom⟩ hCSP
    simp only [phiCSP, evalFO, evalFO_phiBad_iff]
    rintro (⟨x, hNxx⟩ | ⟨x, y, hne, hNxy, hx1, hy1, hall⟩)
    · have hf := hCSP_B x x (.refl x)
      rw [hf] at hNxx; cases hNxx
    · have hreach := eqReach_of_deg1_deg2 (inducedSubstruct A emb) x y hne hx1 hy1 hall
      have hf := hCSP_B x y hreach
      rw [hf] at hNxy; cases hNxy

/-! ### Isomorphism invariance of `evalFO` -/

theorem evalFO_iso {sig : RelSig} {A B : FinStruct sig}
    (f : Fin (A.domPred + 1) → Fin (B.domPred + 1))
    (g : Fin (B.domPred + 1) → Fin (A.domPred + 1))
    (hfg : ∀ b, f (g b) = b) (hgf : ∀ a, g (f a) = a)
    (hrel : ∀ r t, A.interp r t = B.interp r (fun i => f (t i))) :
    ∀ (φ : FOFormula sig) (env : Nat → Fin (A.domPred + 1)),
      evalFO A env φ ↔ evalFO B (fun x => f (env x)) φ := by
  intro φ
  induction φ with
  | eq x y =>
    intro env
    simp only [evalFO]
    constructor
    · intro h; rw [h]
    · intro h; have := congrArg g h; rw [hgf, hgf] at this; exact this
  | rel r args =>
    intro env
    simp only [evalFO]
    rw [hrel r (fun i => env (args i))]
  | not φ ih =>
    intro env
    simp only [evalFO, ih env]
  | and φ ψ ih1 ih2 =>
    intro env
    simp only [evalFO, ih1 env, ih2 env]
  | ex x φ ih =>
    intro env
    simp only [evalFO]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨f a, ?_⟩
      have hupd : (fun y => f (updateEnv env x a y)) = updateEnv (fun y => f (env y)) x (f a) := by
        funext y; simp only [updateEnv]; split <;> rfl
      rw [← hupd]
      exact (ih (updateEnv env x a)).mp ha
    · rintro ⟨b, hb⟩
      refine ⟨g b, ?_⟩
      have hupd : (fun y => f (updateEnv env x (g b) y)) = updateEnv (fun y => f (env y)) x b := by
        funext y; simp only [updateEnv]; split
        · exact hfg b
        · rfl
      rw [ih (updateEnv env x (g b)), hupd]
      exact hb

theorem evalFO_sentence_env_irrel {sig : RelSig} (A : FinStruct sig) :
    ∀ (φ : FOFormula sig) (bound : List Nat) (env₁ env₂ : Nat → Fin (A.domPred + 1)),
      φ.closedIn bound → (∀ x ∈ bound, env₁ x = env₂ x) →
      (evalFO A env₁ φ ↔ evalFO A env₂ φ) := by
  intro φ
  induction φ with
  | eq x y =>
    intro bound env₁ env₂ ⟨hx, hy⟩ hagree
    simp only [evalFO, hagree x hx, hagree y hy]
  | rel r args =>
    intro bound env₁ env₂ hcl hagree
    simp only [evalFO]
    have heq : (fun i => env₁ (args i)) = (fun i => env₂ (args i)) := by
      funext i; exact hagree (args i) (hcl i)
    rw [heq]
  | not φ ih =>
    intro bound env₁ env₂ hcl hagree
    simp only [evalFO, ih bound env₁ env₂ hcl hagree]
  | and φ ψ ih1 ih2 =>
    intro bound env₁ env₂ ⟨h1, h2⟩ hagree
    simp only [evalFO, ih1 bound env₁ env₂ h1 hagree, ih2 bound env₁ env₂ h2 hagree]
  | ex x φ ih =>
    intro bound env₁ env₂ hcl hagree
    simp only [evalFO]
    constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
    · exact (ih (x :: bound) (updateEnv env₁ x a) (updateEnv env₂ x a) hcl (fun y hy => by
        simp only [updateEnv]
        split
        · rfl
        · rcases List.mem_cons.mp hy with rfl | hrest
          · contradiction
          · exact hagree y hrest)).mp ha
    · exact (ih (x :: bound) (updateEnv env₁ x a) (updateEnv env₂ x a) hcl (fun y hy => by
        simp only [updateEnv]
        split
        · rfl
        · rcases List.mem_cons.mp hy with rfl | hrest
          · contradiction
          · exact hagree y hrest)).mpr ha

/-! ### The path obstruction `C_n` and the two-clique `InCSP` model `H_M` -/

/-- Path of `n + 1` vertices `0 .. n` with `EQ(i, i+1)` and `N(0, n)`. -/
def pathObs (n : Nat) : FinStruct eqNSig where
  domPred := n
  interp := fun r t =>
    if r = rEQ then decide ((t fin2_0).val + 1 = (t fin2_1).val)
    else decide ((t fin2_0).val = 0 ∧ (t fin2_1).val = n)

/-- Two disjoint `EQ`-cliques of size `M` with complete cross-`N` edges. -/
def twoClique (M : Nat) (_hM : 0 < M) : FinStruct eqNSig where
  domPred := 2 * M - 1
  interp := fun r t =>
    let a := (t fin2_0).val
    let b := (t fin2_1).val
    if r = rEQ then decide ((a < M ∧ b < M) ∨ (M ≤ a ∧ M ≤ b))
    else decide ((a < M ∧ M ≤ b) ∨ (M ≤ a ∧ b < M))

theorem pathObs_interp_pair2 (n : Nat) (r : Fin eqNSig.numRels)
    (u v : Fin ((pathObs n).domPred + 1)) :
    (pathObs n).interp r (pair2 u v) =
      if r = rEQ then decide (u.val + 1 = v.val)
      else decide (u.val = 0 ∧ v.val = n) := rfl

theorem induced_pathObs_interp_pair2 (n m : Nat) (emb : Fin (m + 1) → Fin (n + 1))
    (r : Fin eqNSig.numRels) (u v : Fin ((inducedSubstruct (pathObs n) emb).domPred + 1)) :
    (inducedSubstruct (pathObs n) emb).interp r (pair2 u v) =
      if r = rEQ then decide ((emb u).val + 1 = (emb v).val)
      else decide ((emb u).val = 0 ∧ (emb v).val = n) := rfl

theorem twoClique_interp_pair2 (M : Nat) (hM : 0 < M) (r : Fin eqNSig.numRels)
    (u v : Fin ((twoClique M hM).domPred + 1)) :
    (twoClique M hM).interp r (pair2 u v) =
      if r = rEQ then decide ((u.val < M ∧ v.val < M) ∨ (M ≤ u.val ∧ M ≤ v.val))
      else decide ((u.val < M ∧ M ≤ v.val) ∨ (M ≤ u.val ∧ v.val < M)) := rfl

theorem not_inCSP_pathObs (n : Nat) : ¬ InCSP (pathObs n) := by
  intro hCSP
  have hreach : ∀ k (hk : k ≤ n), EqReach (pathObs n) ⟨0, Nat.zero_lt_succ n⟩ ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hadj : eqAdj (pathObs n) ⟨k, by show k < n + 1; omega⟩ ⟨k + 1, by show k + 1 < n + 1; omega⟩ := by
        left; rw [pathObs_interp_pair2]; simp
      exact eqReach_trans hprev (.step hadj (.refl _))
  have hf := hCSP ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (hreach n (Nat.le_refl n))
  have hrne : rN ≠ rEQ := by decide
  rw [pathObs_interp_pair2] at hf
  simp [hrne] at hf

theorem inCSP_proper_sub_pathObs (n m : Nat) (emb : Fin (m + 1) → Fin (n + 1))
    (c : Fin (n + 1)) (hmiss : ∀ i : Fin (m + 1), emb i ≠ c) :
    InCSP (inducedSubstruct (pathObs n) emb) := by
  intro u v hreach
  by_cases hc0 : c.val = 0
  · have hrne : rN ≠ rEQ := by decide
    have hu_ne : (emb u).val ≠ 0 := fun h => hmiss u (Fin.ext (h.trans hc0.symm))
    rw [induced_pathObs_interp_pair2]
    simp [hrne, hu_ne]
  · by_cases hcn : c.val = n
    · have hrne : rN ≠ rEQ := by decide
      have hv_ne : (emb v).val ≠ n := fun h => hmiss v (Fin.ext (h.trans hcn.symm))
      rw [induced_pathObs_interp_pair2]
      simp [hrne, hv_ne]
    · have hside : ∀ a b : Fin ((inducedSubstruct (pathObs n) emb).domPred + 1),
          EqReach (inducedSubstruct (pathObs n) emb) a b →
          ((emb a).val < c.val ↔ (emb b).val < c.val) := by
        intro a b hr
        induction hr with
        | refl _ => rfl
        | @step a b d hadj _ ih =>
          have hab : (emb a).val < c.val ↔ (emb b).val < c.val := by
            have ha_ne : (emb a).val ≠ c.val := fun h => hmiss a (Fin.ext h)
            have hb_ne : (emb b).val ≠ c.val := fun h => hmiss b (Fin.ext h)
            rcases hadj with h1 | h2
            · rw [induced_pathObs_interp_pair2] at h1
              simp only [ite_true, decide_eq_true_eq] at h1
              constructor <;> intro h <;> omega
            · rw [induced_pathObs_interp_pair2] at h2
              simp only [ite_true, decide_eq_true_eq] at h2
              constructor <;> intro h <;> omega
          exact hab.trans ih
      have hs := hside u v hreach
      have hrne : rN ≠ rEQ := by decide
      rw [induced_pathObs_interp_pair2]
      simp only [hrne, ite_false, decide_eq_false_iff_not]
      rintro ⟨hu0, hvn⟩
      have h1 : (emb u).val < c.val := by omega
      have h2 : (emb v).val < c.val := hs.mp h1
      have hcLt : c.val < n + 1 := c.isLt
      omega

theorem inCSP_twoClique (M : Nat) (hM : 0 < M) : InCSP (twoClique M hM) := by
  have hside : ∀ u v : Fin ((twoClique M hM).domPred + 1),
      EqReach (twoClique M hM) u v → (u.val < M ↔ v.val < M) := by
    intro u v hr
    induction hr with
    | refl _ => rfl
    | @step u v w hadj _ ih =>
      have huv : u.val < M ↔ v.val < M := by
        rcases hadj with h1 | h2
        · rw [twoClique_interp_pair2] at h1
          simp only [ite_true, decide_eq_true_eq] at h1
          rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> (constructor <;> intro <;> omega)
        · rw [twoClique_interp_pair2] at h2
          simp only [ite_true, decide_eq_true_eq] at h2
          rcases h2 with ⟨hv, hu⟩ | ⟨hv, hu⟩ <;> (constructor <;> intro <;> omega)
      exact huv.trans ih
  intro u v hreach
  have hs := hside u v hreach
  have hrne : rN ≠ rEQ := by decide
  rw [twoClique_interp_pair2]
  simp only [hrne, ite_false, decide_eq_false_iff_not]
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
  · have := hs.mp hu; omega
  · have := hs.mpr hv; omega

/-! ### Positive Ehrenfeucht-Fraisse game from `pathObs n` to `twoClique M` -/

theorem closedIn_matrix_subset {sig : RelSig} (bound : List Nat) (mat : List (List (FOLit sig)))
    (hcl : (matrixToFO mat).closedIn bound) :
    ∀ C ∈ mat, ∀ l ∈ C, l.toFO.closedIn bound := by
  induction mat with
  | nil => intro _ hC; cases hC
  | cons C rest ih =>
    intro C' hC'
    have hclause : ∀ (C0 : List (FOLit sig)), (clauseToFO C0).closedIn bound →
        ∀ l ∈ C0, l.toFO.closedIn bound := by
      intro C0
      induction C0 with
      | nil => intro _ _ hl; cases hl
      | cons l ls ihC =>
        intro hC0 l' hl'
        cases ls with
        | nil =>
          simp only [List.mem_singleton] at hl'; subst hl'
          exact hC0
        | cons l2 ls2 =>
          simp only [clauseToFO, foOr, FOFormula.closedIn] at hC0
          rcases List.mem_cons.mp hl' with rfl | hrest
          · exact hC0.1
          · exact ihC hC0.2 l' hrest
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hC'; subst hC'
      exact hclause C' hcl
    | cons C2 rest2 =>
      simp only [matrixToFO, FOFormula.closedIn] at hcl
      rcases List.mem_cons.mp hC' with rfl | hrest
      · exact hclause C' hcl.1
      · exact ih hcl.2 C' hrest

theorem evalFO_foTrue {sig : RelSig} (A : FinStruct sig) (env : Nat → Fin (A.domPred + 1)) :
    evalFO A env foTrue := by
  simp [foTrue, evalFO]

theorem evalFO_foFalse {sig : RelSig} (A : FinStruct sig) (env : Nat → Fin (A.domPred + 1)) :
    ¬ evalFO A env foFalse := by
  simp [foFalse, evalFO, evalFO_foTrue]

theorem neg_matrix_transfer {n M : Nat} (hM : 0 < M)
    (mat : List (List (FOLit eqNSig))) (hneg : ∀ C ∈ mat, ∀ l ∈ C, l.IsNeg)
    (vars : List Nat) (hcl : (matrixToFO mat).closedIn vars)
    (envC : Nat → Fin ((pathObs n).domPred + 1))
    (envH : Nat → Fin ((twoClique M hM).domPred + 1))
    (hinj : ∀ x ∈ vars, ∀ y ∈ vars, envC x = envC y ↔ envH x = envH y)
    (hhom : ∀ (r : Fin eqNSig.numRels) (x y : Nat), x ∈ vars → y ∈ vars →
      (pathObs n).interp r (pair2 (envC x) (envC y)) = true →
      (twoClique M hM).interp r (pair2 (envH x) (envH y)) = true) :
    evalFO (twoClique M hM) envH (matrixToFO mat) →
    evalFO (pathObs n) envC (matrixToFO mat) := by
  have hlit : ∀ l : FOLit eqNSig, l.IsNeg → l.toFO.closedIn vars →
      evalFO (twoClique M hM) envH l.toFO → evalFO (pathObs n) envC l.toFO := by
    intro l hl hcl_l hev
    cases l with
    | posEq _ _ => cases hl
    | posRel _ _ => cases hl
    | negEq x y =>
      simp only [FOLit.toFO, FOFormula.closedIn] at hcl_l
      simp only [FOLit.toFO, evalFO] at hev ⊢
      intro heq
      exact hev ((hinj x hcl_l.1 y hcl_l.2).mp heq)
    | negRel r args =>
      simp only [FOLit.toFO, FOFormula.closedIn] at hcl_l
      simp only [FOLit.toFO, evalFO] at hev ⊢
      intro htrue
      apply hev
      have h0 : args fin2_0 ∈ vars := hcl_l fin2_0
      have h1 : args fin2_1 ∈ vars := hcl_l fin2_1
      have htC : (fun i => envC (args i)) = pair2 (envC (args fin2_0)) (envC (args fin2_1)) :=
        pair2_eq_of_arity r _
      have htH : (fun i => envH (args i)) = pair2 (envH (args fin2_0)) (envH (args fin2_1)) :=
        pair2_eq_of_arity r _
      rw [htC] at htrue
      rw [htH]
      exact hhom r _ _ h0 h1 htrue
  have hclause : ∀ C : List (FOLit eqNSig), (∀ l ∈ C, l.IsNeg) →
      (∀ l ∈ C, l.toFO.closedIn vars) →
      evalFO (twoClique M hM) envH (clauseToFO C) →
      evalFO (pathObs n) envC (clauseToFO C) := by
    intro C
    induction C with
    | nil =>
      intro _ _ hf
      exact False.elim (evalFO_foFalse _ _ hf)
    | cons l ls ih =>
      intro hnegC hclC hev
      cases ls with
      | nil =>
        exact hlit l (hnegC l (by simp)) (hclC l (by simp)) hev
      | cons l2 ls2 =>
        simp only [clauseToFO, evalFO_foOr] at hev ⊢
        rcases hev with h1 | h2
        · left; exact hlit l (hnegC l (by simp)) (hclC l (by simp)) h1
        · right; exact ih (fun x hx => hnegC x (by simp [hx])) (fun x hx => hclC x (by simp [hx])) h2
  have hmem_cl := closedIn_matrix_subset vars mat hcl
  clear hcl
  induction mat with
  | nil => intro _; exact evalFO_foTrue _ _
  | cons C rest ih =>
    intro hev
    cases rest with
    | nil =>
      exact hclause C (hneg C (by simp)) (hmem_cl C (by simp)) hev
    | cons C2 rest2 =>
      simp only [matrixToFO, evalFO] at hev ⊢
      exact ⟨hclause C (hneg C (by simp)) (hmem_cl C (by simp)) hev.1,
        ih (fun C' hC' => hneg C' (by simp [hC'])) (fun C' hC' => hmem_cl C' (by simp [hC'])) hev.2⟩

/-- Invariant for the `r`-round positive EF game from `pathObs n` to `twoClique M`. -/
def EFGood (n M : Nat) (hM : 0 < M) (r : Nat) (vars : List Nat)
    (envC : Nat → Fin ((pathObs n).domPred + 1))
    (envH : Nat → Fin ((twoClique M hM).domPred + 1))
    (L R : Nat) : Prop :=
  vars.length + r < M ∧
  L < R ∧ R ≤ n ∧ 4 * 2 ^ r ≤ R - L ∧
  (∀ y ∈ vars, ((envC y).val ≤ L ∧ (envH y).val < M) ∨ (R ≤ (envC y).val ∧ M ≤ (envH y).val)) ∧
  (∀ y ∈ vars, ∀ z ∈ vars, envC y = envC z ↔ envH y = envH z)

theorem neg_ef_transfer {n M : Nat} (hM : 0 < M)
    (mat : List (List (FOLit eqNSig))) (hneg : ∀ C ∈ mat, ∀ l ∈ C, l.IsNeg) :
    ∀ (qs : List (Bool × Nat)) (vars : List Nat)
      (envC : Nat → Fin ((pathObs n).domPred + 1))
      (envH : Nat → Fin ((twoClique M hM).domPred + 1)) (L R : Nat),
      EFGood n M hM qs.length vars envC envH L R →
      (wrapQuantifiers qs (matrixToFO mat)).closedIn vars →
      evalFO (twoClique M hM) envH (wrapQuantifiers qs (matrixToFO mat)) →
      evalFO (pathObs n) envC (wrapQuantifiers qs (matrixToFO mat)) := by
  intro qs
  induction qs with
  | nil =>
    intro vars envC envH L R hgood hcl hev
    rcases hgood with ⟨_, hLR, hRn, hgap, hpart, hinj⟩
    simp only [List.length_nil, Nat.pow_zero, Nat.mul_one] at hgap
    apply neg_matrix_transfer hM mat hneg vars hcl envC envH hinj _ hev
    intro r x y hx hy htrue
    have hpx := hpart x hx
    have hpy := hpart y hy
    by_cases hr : r = rEQ
    · subst hr
      rw [pathObs_interp_pair2] at htrue
      rw [twoClique_interp_pair2]
      simp only [ite_true, decide_eq_true_eq] at htrue ⊢
      rcases hpx with ⟨hxC, hxH⟩ | ⟨hxC, hxH⟩ <;> rcases hpy with ⟨hyC, hyH⟩ | ⟨hyC, hyH⟩
      · exact Or.inl ⟨hxH, hyH⟩
      · omega
      · omega
      · exact Or.inr ⟨hxH, hyH⟩
    · rw [pathObs_interp_pair2] at htrue
      rw [twoClique_interp_pair2]
      simp only [hr, ite_false, decide_eq_true_eq] at htrue ⊢
      rcases hpx with ⟨hxC, hxH⟩ | ⟨hxC, hxH⟩ <;> rcases hpy with ⟨hyC, hyH⟩ | ⟨hyC, hyH⟩
      · omega
      · exact Or.inl ⟨hxH, hyH⟩
      · omega
      · omega
  | cons q rest ih =>
    rcases q with ⟨isForall, x⟩
    intro vars envC envH L R hgood hcl hev
    rcases hgood with ⟨hlen, hLR, hRn, hgap, hpart, hinj⟩
    simp only [List.length_cons, Nat.pow_succ] at hlen hgap
    have hpow : 1 ≤ 2 ^ rest.length := Nat.one_le_two_pow
    let mid := (L + R) / 2
    have hLmid : L < mid := by omega
    have hmidR : mid < R := by omega
    have hgapL : 4 * 2 ^ rest.length ≤ mid - L := by omega
    have hgapR : 4 * 2 ^ rest.length ≤ R - mid := by omega
    cases isForall with
    | true =>
      simp only [wrapQuantifiers, evalFO_foForall] at hev ⊢
      intro a
      by_cases hex : ∃ y ∈ vars, envC y = a
      · rcases hex with ⟨y, hy, hya⟩
        let b := envH y
        have hgood' : EFGood n M hM rest.length (x :: vars)
            (updateEnv envC x a) (updateEnv envH x b) L mid := by
          refine ⟨by simp; omega, hLmid, by omega, hgapL, ?_, ?_⟩
          · intro u hu
            simp only [updateEnv]
            by_cases hux : u = x
            · simp only [hux, ite_true]
              rcases hpart y hy with ⟨hyC, hyH⟩ | ⟨hyC, hyH⟩
              · left; exact ⟨by rw [← hya]; exact hyC, hyH⟩
              · right; exact ⟨by rw [← hya]; omega, hyH⟩
            · simp only [hux, ite_false]
              have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
              rcases hpart u hu' with ⟨huC, huH⟩ | ⟨huC, huH⟩
              · left; exact ⟨huC, huH⟩
              · right; exact ⟨by omega, huH⟩
          · intro u hu v hv
            simp only [updateEnv]
            by_cases hux : u = x <;> by_cases hvx : v = x
            · simp [hux, hvx]
            · simp only [hux, hvx, ite_true, ite_false]
              have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
              rw [← hya]; exact hinj y hy v hv'
            · simp only [hux, hvx, ite_true, ite_false]
              have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
              rw [← hya]; exact hinj u hu' y hy
            · simp only [hux, hvx, ite_false]
              have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
              have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
              exact hinj u hu' v hv'
        exact ih (x :: vars) (updateEnv envC x a) (updateEnv envH x b) L mid hgood' hcl (hev b)
      · have hneC : ∀ u ∈ vars, envC u ≠ a := fun u hu h => hex ⟨u, hu, h⟩
        let usedVals : List Nat := vars.map (fun u => (envH u).val)
        have hused_len : usedVals.length < M := by simp [usedVals]; omega
        by_cases hamid : a.val ≤ mid
        · rcases exists_fresh_in_range M 0 usedVals hused_len with ⟨bv, _, hbvLt, hbvNot⟩
          let b : Fin ((twoClique M hM).domPred + 1) := ⟨bv, by dsimp [twoClique]; omega⟩
          have hneH : ∀ u ∈ vars, envH u ≠ b := fun u hu h =>
            hbvNot (List.mem_map.mpr ⟨u, hu, congrArg Fin.val h⟩)
          have hgood' : EFGood n M hM rest.length (x :: vars)
              (updateEnv envC x a) (updateEnv envH x b) mid R := by
            refine ⟨by simp; omega, hmidR, hRn, hgapR, ?_, ?_⟩
            · intro u hu
              simp only [updateEnv]
              by_cases hux : u = x
              · simp only [hux, ite_true]; left; exact ⟨hamid, by dsimp [b]; omega⟩
              · simp only [hux, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                rcases hpart u hu' with ⟨huC, huH⟩ | ⟨huC, huH⟩
                · left; exact ⟨by omega, huH⟩
                · right; exact ⟨huC, huH⟩
            · intro u hu v hv
              simp only [updateEnv]
              by_cases hux : u = x <;> by_cases hvx : v = x
              · simp [hux, hvx]
              · simp only [hux, hvx, ite_true, ite_false]
                have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
                constructor <;> intro h
                · exact False.elim (hneC v hv' h.symm)
                · exact False.elim (hneH v hv' h.symm)
              · simp only [hux, hvx, ite_true, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                constructor <;> intro h
                · exact False.elim (hneC u hu' h)
                · exact False.elim (hneH u hu' h)
              · simp only [hux, hvx, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
                exact hinj u hu' v hv'
          exact ih (x :: vars) (updateEnv envC x a) (updateEnv envH x b) mid R hgood' hcl (hev b)
        · rcases exists_fresh_in_range M M usedVals hused_len with ⟨bv, hbvGe, hbvLt, hbvNot⟩
          let b : Fin ((twoClique M hM).domPred + 1) := ⟨bv, by dsimp [twoClique]; omega⟩
          have hneH : ∀ u ∈ vars, envH u ≠ b := fun u hu h =>
            hbvNot (List.mem_map.mpr ⟨u, hu, congrArg Fin.val h⟩)
          have hgood' : EFGood n M hM rest.length (x :: vars)
              (updateEnv envC x a) (updateEnv envH x b) L mid := by
            refine ⟨by simp; omega, hLmid, by omega, hgapL, ?_, ?_⟩
            · intro u hu
              simp only [updateEnv]
              by_cases hux : u = x
              · simp only [hux, ite_true]; right; exact ⟨by omega, by dsimp [b]; omega⟩
              · simp only [hux, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                rcases hpart u hu' with ⟨huC, huH⟩ | ⟨huC, huH⟩
                · left; exact ⟨huC, huH⟩
                · right; exact ⟨by omega, huH⟩
            · intro u hu v hv
              simp only [updateEnv]
              by_cases hux : u = x <;> by_cases hvx : v = x
              · simp [hux, hvx]
              · simp only [hux, hvx, ite_true, ite_false]
                have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
                constructor <;> intro h
                · exact False.elim (hneC v hv' h.symm)
                · exact False.elim (hneH v hv' h.symm)
              · simp only [hux, hvx, ite_true, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                constructor <;> intro h
                · exact False.elim (hneC u hu' h)
                · exact False.elim (hneH u hu' h)
              · simp only [hux, hvx, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
                exact hinj u hu' v hv'
          exact ih (x :: vars) (updateEnv envC x a) (updateEnv envH x b) L mid hgood' hcl (hev b)
    | false =>
      simp only [wrapQuantifiers, evalFO] at hev ⊢
      rcases hev with ⟨b, hb⟩
      by_cases hex : ∃ y ∈ vars, envH y = b
      · rcases hex with ⟨y, hy, hyb⟩
        let a := envC y
        refine ⟨a, ?_⟩
        have hgood' : EFGood n M hM rest.length (x :: vars)
            (updateEnv envC x a) (updateEnv envH x b) L mid := by
          refine ⟨by simp; omega, hLmid, by omega, hgapL, ?_, ?_⟩
          · intro u hu
            simp only [updateEnv]
            by_cases hux : u = x
            · simp only [hux, ite_true]
              rcases hpart y hy with ⟨hyC, hyH⟩ | ⟨hyC, hyH⟩
              · left; exact ⟨hyC, by rw [← hyb]; exact hyH⟩
              · right; exact ⟨by omega, by rw [← hyb]; exact hyH⟩
            · simp only [hux, ite_false]
              have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
              rcases hpart u hu' with ⟨huC, huH⟩ | ⟨huC, huH⟩
              · left; exact ⟨huC, huH⟩
              · right; exact ⟨by omega, huH⟩
          · intro u hu v hv
            simp only [updateEnv]
            by_cases hux : u = x <;> by_cases hvx : v = x
            · simp [hux, hvx]
            · simp only [hux, hvx, ite_true, ite_false]
              have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
              rw [← hyb]; exact hinj y hy v hv'
            · simp only [hux, hvx, ite_true, ite_false]
              have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
              rw [← hyb]; exact hinj u hu' y hy
            · simp only [hux, hvx, ite_false]
              have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
              have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
              exact hinj u hu' v hv'
        exact ih (x :: vars) (updateEnv envC x a) (updateEnv envH x b) L mid hgood' hcl hb
      · have hneH : ∀ u ∈ vars, envH u ≠ b := fun u hu h => hex ⟨u, hu, h⟩
        let a : Fin ((pathObs n).domPred + 1) := ⟨mid, by dsimp [pathObs]; omega⟩
        have hneC : ∀ u ∈ vars, envC u ≠ a := by
          intro u hu heq
          have hval : (envC u).val = mid := congrArg Fin.val heq
          rcases hpart u hu with ⟨huC, _⟩ | ⟨huC, _⟩ <;> omega
        refine ⟨a, ?_⟩
        by_cases hbM : b.val < M
        · have hgood' : EFGood n M hM rest.length (x :: vars)
              (updateEnv envC x a) (updateEnv envH x b) mid R := by
            refine ⟨by simp; omega, hmidR, hRn, hgapR, ?_, ?_⟩
            · intro u hu
              simp only [updateEnv]
              by_cases hux : u = x
              · simp only [hux, ite_true]; left; exact ⟨by dsimp [a]; omega, hbM⟩
              · simp only [hux, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                rcases hpart u hu' with ⟨huC, huH⟩ | ⟨huC, huH⟩
                · left; exact ⟨by omega, huH⟩
                · right; exact ⟨huC, huH⟩
            · intro u hu v hv
              simp only [updateEnv]
              by_cases hux : u = x <;> by_cases hvx : v = x
              · simp [hux, hvx]
              · simp only [hux, hvx, ite_true, ite_false]
                have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
                constructor <;> intro h
                · exact False.elim (hneC v hv' h.symm)
                · exact False.elim (hneH v hv' h.symm)
              · simp only [hux, hvx, ite_true, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                constructor <;> intro h
                · exact False.elim (hneC u hu' h)
                · exact False.elim (hneH u hu' h)
              · simp only [hux, hvx, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
                exact hinj u hu' v hv'
          exact ih (x :: vars) (updateEnv envC x a) (updateEnv envH x b) mid R hgood' hcl hb
        · have hgood' : EFGood n M hM rest.length (x :: vars)
              (updateEnv envC x a) (updateEnv envH x b) L mid := by
            refine ⟨by simp; omega, hLmid, by omega, hgapL, ?_, ?_⟩
            · intro u hu
              simp only [updateEnv]
              by_cases hux : u = x
              · simp only [hux, ite_true]; right; exact ⟨by dsimp [a]; omega, by omega⟩
              · simp only [hux, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                rcases hpart u hu' with ⟨huC, huH⟩ | ⟨huC, huH⟩
                · left; exact ⟨huC, huH⟩
                · right; exact ⟨by omega, huH⟩
            · intro u hu v hv
              simp only [updateEnv]
              by_cases hux : u = x <;> by_cases hvx : v = x
              · simp [hux, hvx]
              · simp only [hux, hvx, ite_true, ite_false]
                have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
                constructor <;> intro h
                · exact False.elim (hneC v hv' h.symm)
                · exact False.elim (hneH v hv' h.symm)
              · simp only [hux, hvx, ite_true, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                constructor <;> intro h
                · exact False.elim (hneC u hu' h)
                · exact False.elim (hneH u hu' h)
              · simp only [hux, hvx, ite_false]
                have hu' : u ∈ vars := (List.mem_cons.mp hu).resolve_left hux
                have hv' : v ∈ vars := (List.mem_cons.mp hv).resolve_left hvx
                exact hinj u hu' v hv'
          exact ih (x :: vars) (updateEnv envC x a) (updateEnv envH x b) L mid hgood' hcl hb

/-- Refutation of `HerFoCspNegativeConnected.Goal`. -/
theorem refutation : ¬ Goal := by
  intro hGoal
  have hCSP_her : IsCSPClass (Her phiCSP) := by
    have heq : Her phiCSP = InCSP := funext (fun A => propext (her_phiCSP_iff_inCSP A))
    rw [heq]
    exact inCSP_isCSPClass
  rcases hGoal eqNSig phiCSP phiCSP_isSentence hCSP_her with ⟨ψ, hsent, hneg, _, hequiv⟩
  let k := ψ.prefixQ.length
  let n := 4 * 2 ^ k + 2
  let M := k + 2
  have hM : 0 < M := by omega
  -- 1. `twoClique M` is in `InCSP`, hence in `Her ψ.toFO`, hence satisfies `ψ.toFO`.
  have hHM_her : Her ψ.toFO (twoClique M hM) :=
    (hequiv (twoClique M hM)).mp ((her_phiCSP_iff_inCSP (twoClique M hM)).mpr (inCSP_twoClique M hM))
  have hHM_sat : evalFO (twoClique M hM) (fun _ => ⟨0, Nat.zero_lt_succ _⟩) ψ.toFO :=
    (evalFO_iso (A := inducedSubstruct (twoClique M hM) id) (B := twoClique M hM)
      id id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ψ.toFO _).mp
      (hHM_her (twoClique M hM).domPred id (fun _ _ h => h))
  -- 2. By the positive EF game, `pathObs n` also satisfies `ψ.toFO`.
  have hCn_sat : evalFO (pathObs n) (fun _ => ⟨0, Nat.zero_lt_succ n⟩) ψ.toFO := by
    have hgood0 : EFGood n M hM ψ.prefixQ.length []
        (fun _ => ⟨0, Nat.zero_lt_succ n⟩)
        (fun _ => ⟨0, Nat.zero_lt_succ _⟩) 0 n := by
      refine ⟨by dsimp [k, M]; omega, by dsimp [n]; omega, Nat.le_refl n, ?_,
        (fun _ h => by cases h), (fun _ h => by cases h)⟩
      dsimp only [n, k]; omega
    exact neg_ef_transfer hM ψ.matrix hneg ψ.prefixQ []
      (fun _ => ⟨0, Nat.zero_lt_succ n⟩) (fun _ => ⟨0, Nat.zero_lt_succ _⟩)
      0 n hgood0 hsent hHM_sat
  -- 3. Yet `pathObs n` is NOT in `InCSP`, so some induced substructure fails `ψ.toFO`.
  have hCn_notHer : ¬ Her ψ.toFO (pathObs n) := by
    intro h
    exact not_inCSP_pathObs n ((her_phiCSP_iff_inCSP (pathObs n)).mp ((hequiv (pathObs n)).mpr h))
  have hex_fail : ∃ (m : Nat) (emb : Fin (m + 1) → Fin (n + 1)),
      (∀ i j, emb i = emb j → i = j) ∧
      ¬ evalFO (inducedSubstruct (pathObs n) emb) (fun _ => ⟨0, Nat.zero_lt_succ m⟩) ψ.toFO := by
    apply Classical.byContradiction; intro hall
    apply hCn_notHer
    intro m emb hinj
    apply Classical.byContradiction; intro hnf
    exact hall ⟨m, emb, hinj, hnf⟩
  rcases hex_fail with ⟨m, emb, hinj, hnf⟩
  -- 4. Every non-surjective induced substructure is in `InCSP`, so `emb` must be surjective.
  have hsurj : ∀ c : Fin (n + 1), ∃ i : Fin (m + 1), emb i = c := by
    intro c
    apply Classical.byContradiction; intro hmiss
    have hmiss' : ∀ i : Fin (m + 1), emb i ≠ c := fun i h => hmiss ⟨i, h⟩
    have hsub_csp : InCSP (inducedSubstruct (pathObs n) emb) :=
      inCSP_proper_sub_pathObs n m emb c hmiss'
    have hsub_her : Her ψ.toFO (inducedSubstruct (pathObs n) emb) :=
      (hequiv _).mp ((her_phiCSP_iff_inCSP _).mpr hsub_csp)
    have hsub_sat : evalFO (inducedSubstruct (pathObs n) emb) (fun _ => ⟨0, Nat.zero_lt_succ m⟩) ψ.toFO :=
      (evalFO_iso (A := inducedSubstruct (inducedSubstruct (pathObs n) emb) id)
        (B := inducedSubstruct (pathObs n) emb)
        id id (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) ψ.toFO _).mp
        (hsub_her m id (fun _ _ h => h))
    exact hnf hsub_sat
  -- 5. Since `emb` is bijective, `inducedSubstruct (pathObs n) emb ≅ pathObs n`, contradiction!
  let inv : Fin (n + 1) → Fin (m + 1) := fun c => Classical.choose (hsurj c)
  have hfg : ∀ c, emb (inv c) = c := fun c => Classical.choose_spec (hsurj c)
  have hgf : ∀ i, inv (emb i) = i := fun i => hinj _ _ (hfg (emb i))
  have hiso := evalFO_iso (A := inducedSubstruct (pathObs n) emb) (B := pathObs n)
    emb inv hfg hgf (fun _ _ => rfl) ψ.toFO (fun _ => ⟨0, Nat.zero_lt_succ m⟩)
  have hsat_env : evalFO (pathObs n) (fun _ => emb ⟨0, Nat.zero_lt_succ m⟩) ψ.toFO :=
    (evalFO_sentence_env_irrel (pathObs n) ψ.toFO [] _ _ hsent (fun _ h => by cases h)).mp hCn_sat
  exact hnf (hiso.mpr hsat_env)

end CS_F_LOG_0131_Disproof

theorem BR.solution : ¬ Boundless.Problems.Curated.HerFoCspNegativeConnected.Goal :=
  CS_F_LOG_0131_Disproof.refutation

