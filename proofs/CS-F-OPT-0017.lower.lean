import Boundless.Problems.Zip.AtspIntegralityGap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset Boundless.Problems.Zip.AtspIntegralityGap

private inductive OpenV (r : ℕ) : ℕ → Type
  | base : OpenV r 0
  | s {k : ℕ} : OpenV r (k + 1)
  | t {k : ℕ} : OpenV r (k + 1)
  | sub {k : ℕ} (i : Fin r) (v : OpenV r k) : OpenV r (k + 1)
  deriving DecidableEq

private inductive ClosedV (r k : ℕ) : Type
  | root : ClosedV r k
  | sub (i : Fin r) (v : OpenV r k) : ClosedV r k
  deriving DecidableEq

private def openVZeroEquiv (r : ℕ) : OpenV r 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .base
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

private def openVSuccEquiv (r k : ℕ) :
    OpenV r (k + 1) ≃ Option (Option (Fin r × OpenV r k)) where
  toFun
    | .s => none
    | .t => some none
    | .sub i v => some (some (i, v))
  invFun
    | none => .s
    | some none => .t
    | some (some (i, v)) => .sub i v
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | none => rfl
    | some y => cases y <;> rfl

private def closedVEquiv (r k : ℕ) : ClosedV r k ≃ Option (Fin r × OpenV r k) where
  toFun
    | .root => none
    | .sub i v => some (i, v)
  invFun
    | none => .root
    | some (i, v) => .sub i v
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private instance instFintypeOpenV (r : ℕ) : ∀ k : ℕ, Fintype (OpenV r k)
  | 0 => Fintype.ofEquiv Unit (openVZeroEquiv r).symm
  | k + 1 =>
    let _ := instFintypeOpenV r k
    Fintype.ofEquiv (Option (Option (Fin r × OpenV r k))) (openVSuccEquiv r k).symm

private instance instFintypeClosedV (r k : ℕ) : Fintype (ClosedV r k) :=
  Fintype.ofEquiv (Option (Fin r × OpenV r k)) (closedVEquiv r k).symm

private lemma sum_openV_succ {α : Type*} [AddCommMonoid α] (r k : ℕ)
    (f : OpenV r (k + 1) → α) :
    ∑ v : OpenV r (k + 1), f v =
      f .s + f .t + ∑ i : Fin r, ∑ v : OpenV r k, f (.sub i v) := by
  rw [← Equiv.sum_comp (openVSuccEquiv r k).symm f]
  simp only [Fintype.sum_option, openVSuccEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  ac_rfl

private lemma sum_closedV {α : Type*} [AddCommMonoid α] (r k : ℕ) (f : ClosedV r k → α) :
    ∑ v : ClosedV r k, f v = f .root + ∑ i : Fin r, ∑ v : OpenV r k, f (.sub i v) := by
  rw [← Equiv.sum_comp (closedVEquiv r k).symm f]
  simp only [Fintype.sum_option, closedVEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]

private def srcV (r : ℕ) : ∀ k : ℕ, OpenV r k
  | 0 => .base
  | _ + 1 => .s

private def dstV (r : ℕ) : ∀ k : ℕ, OpenV r k
  | 0 => .base
  | _ + 1 => .t

private lemma srcV_succ (r k : ℕ) : srcV r (k + 1) = .s := rfl
private lemma dstV_succ (r k : ℕ) : dstV r (k + 1) = .t := rfl

private lemma sum_cut_eq_univ {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (f : V → V → ℕ) :
    (∑ u ∈ S, ∑ v ∈ univ \ S, f u v) =
      ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then f u v else 0 := by
  have h1 : ∀ u : V, (∑ v : V, if u ∈ S ∧ v ∉ S then f u v else 0) =
      if u ∈ S then ∑ v ∈ univ \ S, f u v else 0 := by
    intro u
    by_cases hu : u ∈ S
    · simp only [hu, true_and, ↓reduceIte]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext v; simp [Finset.mem_sdiff]) fun _ _ => rfl
    · simp [hu]
  simp_rw [h1, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext u; simp) fun _ _ => rfl

private def openEdgeB (r : ℕ) : ∀ k : ℕ, OpenV r k → OpenV r k → Bool
  | 0 => fun _ _ => false
  | k + 1 => fun u v =>
    match u, v with
    | .sub i u', .sub j v' =>
        (decide (i = j) && openEdgeB r k u' v') ||
        (decide (i.val + 1 = j.val) && decide (u' = srcV r k) && decide (v' = srcV r k)) ||
        (decide (j.val + 1 = i.val) && decide (u' = dstV r k) && decide (v' = dstV r k))
    | .s, .sub i v' => decide (i.val = 0) && decide (v' = srcV r k)
    | .sub i u', .t => decide (i.val + 1 = r) && decide (u' = srcV r k)
    | .t, .sub i v' => decide (i.val + 1 = r) && decide (v' = dstV r k)
    | .sub i u', .s => decide (i.val = 0) && decide (u' = dstV r k)
    | _, _ => false

private abbrev openEdge (r k : ℕ) (u v : OpenV r k) : Prop := openEdgeB r k u v = true

private def openWeight (r : ℕ) : ∀ k : ℕ, OpenV r k → OpenV r k → ℕ
  | 0 => fun _ _ => 1
  | k + 1 => fun u v =>
    match u, v with
    | .sub i u', .sub j v' => if i = j then openWeight r k u' v' else r ^ k
    | _, _ => r ^ k

private def closedEdgeB (r k : ℕ) : ClosedV r k → ClosedV r k → Bool
  | .sub i u', .sub j v' =>
      (decide (i = j) && openEdgeB r k u' v') ||
      (decide (i.val + 1 = j.val) && decide (u' = srcV r k) && decide (v' = srcV r k)) ||
      (decide (j.val + 1 = i.val) && decide (u' = dstV r k) && decide (v' = dstV r k))
  | .root, .sub i v' =>
      (decide (i.val = 0) && decide (v' = srcV r k)) ||
      (decide (i.val + 1 = r) && decide (v' = dstV r k))
  | .sub i u', .root =>
      (decide (i.val + 1 = r) && decide (u' = srcV r k)) ||
      (decide (i.val = 0) && decide (u' = dstV r k))
  | .root, .root => false

private abbrev closedEdge (r k : ℕ) (u v : ClosedV r k) : Prop := closedEdgeB r k u v = true

private def closedWeight (r k : ℕ) : ClosedV r k → ClosedV r k → ℕ
  | .sub i u, .sub j v => if i = j then openWeight r k u v else r ^ k
  | _, _ => r ^ k

private lemma openEdge_irrefl (r : ℕ) : ∀ k (u : OpenV r k), ¬ openEdge r k u u
  | 0, _, h => by simp [openEdge, openEdgeB] at h
  | k + 1, .s, h => by simp [openEdge, openEdgeB] at h
  | k + 1, .t, h => by simp [openEdge, openEdgeB] at h
  | k + 1, .sub i u, h => by
    simp only [openEdge, openEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨_, hu⟩ | ⟨h1, _⟩) | ⟨h1, _⟩
    · exact openEdge_irrefl r k u hu
    · omega
    · omega

private lemma closedEdge_irrefl (r k : ℕ) (u : ClosedV r k) : ¬ closedEdge r k u u := by
  cases u with
  | root => intro h; simp [closedEdge, closedEdgeB] at h
  | sub i u =>
    intro h
    simp only [closedEdge, closedEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨_, hu⟩ | ⟨h1, _⟩) | ⟨h1, _⟩
    · exact openEdge_irrefl r k u hu
    · omega
    · omega

private lemma openWeight_pos {r : ℕ} (hr : 1 ≤ r) :
    ∀ k (u v : OpenV r k), 1 ≤ openWeight r k u v
  | 0, _, _ => by simp [openWeight]
  | k + 1, .sub i u, .sub j v => by
    simp only [openWeight]
    split_ifs
    · exact openWeight_pos hr k u v
    · exact Nat.one_le_pow k r (by omega)
  | k + 1, .s, _ => Nat.one_le_pow k r (by omega)
  | k + 1, .t, _ => Nat.one_le_pow k r (by omega)
  | k + 1, .sub _ _, .s => Nat.one_le_pow k r (by omega)
  | k + 1, .sub _ _, .t => Nat.one_le_pow k r (by omega)

private lemma closedWeight_pos {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (u v : ClosedV r k) :
    1 ≤ closedWeight r k u v := by
  cases u <;> cases v <;> simp only [closedWeight]
  · exact Nat.one_le_pow k r (by omega)
  · exact Nat.one_le_pow k r (by omega)
  · exact Nat.one_le_pow k r (by omega)
  · split_ifs
    · exact openWeight_pos hr k _ _
    · exact Nat.one_le_pow k r (by omega)

private def fwdNode (r k : ℕ) (j : Fin (r + 2)) : OpenV r (k + 1) :=
  if h0 : j.val = 0 then .s
  else if hr : j.val ≤ r then .sub ⟨j.val - 1, by omega⟩ (srcV r k)
  else .t

private def bwdNode (r k : ℕ) (j : Fin (r + 2)) : OpenV r (k + 1) :=
  if h0 : j.val = 0 then .s
  else if hr : j.val ≤ r then .sub ⟨j.val - 1, by omega⟩ (dstV r k)
  else .t

private lemma openEdge_fwd {r k : ℕ} (hr : 1 ≤ r) (j : Fin (r + 1)) :
    openEdge r (k + 1) (fwdNode r k j.castSucc) (fwdNode r k j.succ) := by
  simp only [fwdNode, Fin.val_castSucc, Fin.val_succ]
  by_cases h0 : j.val = 0
  · simp [h0, hr, openEdge, openEdgeB]
  · by_cases hlt : j.val + 1 ≤ r
    · have hj : j.val ≤ r := by omega
      have hne : j.val + 1 ≠ 0 := by omega
      simp [h0, hj, hlt, openEdge, openEdgeB]
      omega
    · have hj : j.val ≤ r := by omega
      have hne : j.val + 1 ≠ 0 := by omega
      simp [h0, hj, hlt, openEdge, openEdgeB]
      omega

private lemma openEdge_bwd {r k : ℕ} (hr : 1 ≤ r) (j : Fin (r + 1)) :
    openEdge r (k + 1) (bwdNode r k j.succ) (bwdNode r k j.castSucc) := by
  simp only [bwdNode, Fin.val_castSucc, Fin.val_succ]
  by_cases h0 : j.val = 0
  · simp [h0, hr, openEdge, openEdgeB]
  · by_cases hlt : j.val + 1 ≤ r
    · have hj : j.val ≤ r := by omega
      have hne : j.val + 1 ≠ 0 := by omega
      simp [h0, hj, hlt, openEdge, openEdgeB]
      omega
    · have hj : j.val ≤ r := by omega
      have hne : j.val + 1 ≠ 0 := by omega
      simp [h0, hj, hlt, openEdge, openEdgeB]
      omega

private inductive DWalk {V : Type} (E : V → V → Prop) : V → V → Type
  | nil {u : V} : DWalk E u u
  | cons {u v w : V} (h : E u v) (p : DWalk E v w) : DWalk E u w

private def DWalk.append {V : Type} {E : V → V → Prop} {u v w : V} :
    DWalk E u v → DWalk E v w → DWalk E u w
  | .nil, q => q
  | .cons h p, q => .cons h (p.append q)

private def DWalk.map {V W : Type} {E : V → V → Prop} {F : W → W → Prop} (f : V → W)
    (hf : ∀ a b, E a b → F (f a) (f b)) {u v : V} : DWalk E u v → DWalk F (f u) (f v)
  | .nil => .nil
  | .cons h p => .cons (hf _ _ h) (p.map f hf)

private def DWalk.weight {V : Type} {E : V → V → Prop} (w : V → V → ℕ) {u v : V} :
    DWalk E u v → ℕ
  | .nil => 0
  | .cons (u := a) (v := b) _ p => w a b + p.weight w

private lemma DWalk.weight_append {V : Type} {E : V → V → Prop} (w : V → V → ℕ)
    {u v z : V} (p : DWalk E u v) (q : DWalk E v z) :
    (p.append q).weight w = p.weight w + q.weight w := by
  induction p with
  | nil => simp [DWalk.append, DWalk.weight]
  | cons _ _ ih => simp [DWalk.append, DWalk.weight, ih, Nat.add_assoc]

private lemma DWalk.exists_cut_edge {V : Type} [DecidableEq V] {E : V → V → Prop}
    {u v : V} (p : DWalk E u v) (S : Finset V) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b, b ∉ S ∧ E a b := by
  induction p with
  | nil => exact absurd hu hv
  | cons h p ih =>
    rename_i a b c
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, h⟩

private def DWalk.edgeMult {V : Type} [DecidableEq V] {E : V → V → Prop} {u v : V} :
    DWalk E u v → V → V → ℕ
  | .nil, _, _ => 0
  | .cons (u := a) (v := b) _ p, x, y => (if x = a ∧ y = b then 1 else 0) + p.edgeMult x y

private lemma DWalk.edgeMult_support {V : Type} [DecidableEq V] {E : V → V → Prop}
    {u v : V} (p : DWalk E u v) {x y : V} (hxy : ¬ E x y) : p.edgeMult x y = 0 := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [DWalk.edgeMult, ih, add_zero]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl⟩
      exact absurd h hxy
    · rfl

private lemma DWalk.edgeMult_weight {V : Type} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} (w : V → V → ℕ) {u v : V} (p : DWalk E u v) :
    ∑ x : V, ∑ y : V, p.edgeMult x y * w x y = p.weight w := by
  induction p with
  | nil => simp [DWalk.edgeMult, DWalk.weight]
  | cons h p ih =>
    rename_i a b c
    simp only [DWalk.edgeMult, DWalk.weight, Nat.add_mul, Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hyb; simp [hyb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro x _ hxa
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma DWalk.edgeMult_balance {V : Type} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} {u v : V} (p : DWalk E u v) (z : V) :
    (∑ y : V, p.edgeMult z y) + (if z = v then 1 else 0) =
      (∑ x : V, p.edgeMult x z) + (if z = u then 1 else 0) := by
  induction p with
  | nil => simp [DWalk.edgeMult]
  | cons h p ih =>
    rename_i a b c
    simp only [DWalk.edgeMult, Finset.sum_add_distrib]
    have h1 : ∑ y : V, (if z = a ∧ y = b then 1 else 0) = if z = a then 1 else 0 := by
      by_cases hza : z = a
      · subst hza; simp
      · simp [hza]
    have h2 : ∑ x : V, (if x = a ∧ z = b then 1 else 0) = if z = b then 1 else 0 := by
      by_cases hzb : z = b
      · subst hzb; simp
      · simp [hzb]
    rw [h1, h2]
    omega

private lemma DWalk.edgeMult_cut_pos {V : Type} [Fintype V] [DecidableEq V]
    {E : V → V → Prop} {u v : V} (p : DWalk E u v) (S : Finset V) (hu : u ∈ S) (hv : v ∉ S) :
    1 ≤ ∑ x ∈ S, ∑ y ∈ univ \ S, p.edgeMult x y := by
  induction p with
  | nil => exact absurd hu hv
  | cons h p ih =>
    rename_i a b c
    simp only [DWalk.edgeMult, Finset.sum_add_distrib]
    by_cases hb : b ∈ S
    · exact le_trans (ih hb hv) (Nat.le_add_left _ _)
    · have h1 : 1 ≤ ∑ x ∈ S, ∑ y ∈ univ \ S, if x = a ∧ y = b then 1 else 0 := by
        have hmem_b : b ∈ univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩
        have hle1 : (1 : ℕ) ≤ ∑ y ∈ univ \ S, if a = a ∧ y = b then 1 else 0 := by
          have h := Finset.single_le_sum (f := fun y => if a = a ∧ y = b then 1 else 0)
            (fun _ _ => Nat.zero_le _) hmem_b
          simpa using h
        have hle2 : (∑ y ∈ univ \ S, if a = a ∧ y = b then 1 else 0) ≤
            ∑ x ∈ S, ∑ y ∈ univ \ S, if x = a ∧ y = b then 1 else 0 :=
          Finset.single_le_sum (f := fun x => ∑ y ∈ univ \ S, if x = a ∧ y = b then 1 else 0)
            (fun _ _ => Nat.zero_le _) hu
        exact le_trans hle1 hle2
      exact le_trans h1 (Nat.le_add_right _ _)

private lemma openV_walk_fwd {r k : ℕ} (hr : 1 ≤ r) (a b : Fin (r + 2)) (hab : a.val ≤ b.val) :
    Nonempty (DWalk (openEdge r (k + 1)) (fwdNode r k a) (fwdNode r k b)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing a with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact ⟨.nil⟩
  | succ d ih =>
    have hlt : a.val < r + 1 := by omega
    let a' : Fin (r + 2) := ⟨a.val + 1, by omega⟩
    have hedge : openEdge r (k + 1) (fwdNode r k a) (fwdNode r k a') := by
      have ha : a = (⟨a.val, hlt⟩ : Fin (r + 1)).castSucc := Fin.ext rfl
      have ha' : a' = (⟨a.val, hlt⟩ : Fin (r + 1)).succ := Fin.ext rfl
      rw [ha, ha']
      exact openEdge_fwd hr ⟨a.val, hlt⟩
    obtain ⟨p⟩ := ih a' (by simp [a']; omega) (by simp [a']; omega)
    exact ⟨.cons hedge p⟩

private lemma openV_walk_bwd {r k : ℕ} (hr : 1 ≤ r) (a b : Fin (r + 2)) (hab : a.val ≤ b.val) :
    Nonempty (DWalk (openEdge r (k + 1)) (bwdNode r k b) (bwdNode r k a)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing a with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq
    exact ⟨.nil⟩
  | succ d ih =>
    have hlt : a.val < r + 1 := by omega
    let a' : Fin (r + 2) := ⟨a.val + 1, by omega⟩
    have hedge : openEdge r (k + 1) (bwdNode r k a') (bwdNode r k a) := by
      have ha : a = (⟨a.val, hlt⟩ : Fin (r + 1)).castSucc := Fin.ext rfl
      have ha' : a' = (⟨a.val, hlt⟩ : Fin (r + 1)).succ := Fin.ext rfl
      rw [ha, ha']
      exact openEdge_bwd hr ⟨a.val, hlt⟩
    obtain ⟨p⟩ := ih a' (by simp [a']; omega) (by simp [a']; omega)
    exact ⟨p.append (.cons hedge .nil)⟩

private lemma openV_strongly_connected {r : ℕ} (hr : 1 ≤ r) :
    ∀ k (u v : OpenV r k), Nonempty (DWalk (openEdge r k) u v)
  | 0, u, v => by
    cases u; cases v; exact ⟨.nil⟩
  | k + 1, u, v => by
    have hsub : ∀ (i : Fin r) (x y : OpenV r k),
        Nonempty (DWalk (openEdge r (k + 1)) (.sub i x) (.sub i y)) := by
      intro i x y
      obtain ⟨p⟩ := openV_strongly_connected hr k x y
      exact ⟨p.map (OpenV.sub i) (fun a b h => by
        simp [openEdge, openEdgeB, h])⟩
    have hsrc_to_dst : Nonempty (DWalk (openEdge r (k + 1)) .s .t) := by
      have h1 := openV_walk_fwd (k := k) hr ⟨0, by omega⟩ ⟨r + 1, by omega⟩ (by simp)
      have hs : fwdNode r k ⟨0, by omega⟩ = .s := by simp [fwdNode]
      have ht : fwdNode r k ⟨r + 1, by omega⟩ = .t := by
        simp only [fwdNode]
        have hle : ¬ (r + 1 ≤ r) := by omega
        simp [hle]
      rwa [hs, ht] at h1
    have hdst_to_src : Nonempty (DWalk (openEdge r (k + 1)) .t .s) := by
      have h1 := openV_walk_bwd (k := k) hr ⟨0, by omega⟩ ⟨r + 1, by omega⟩ (by simp)
      have hs : bwdNode r k ⟨0, by omega⟩ = .s := by simp [bwdNode]
      have ht : bwdNode r k ⟨r + 1, by omega⟩ = .t := by
        simp only [bwdNode]
        have hle : ¬ (r + 1 ≤ r) := by omega
        simp [hle]
      rwa [hs, ht] at h1
    have hfrom_s : ∀ x : OpenV r (k + 1), Nonempty (DWalk (openEdge r (k + 1)) .s x) := by
      intro x
      cases x with
      | s => exact ⟨.nil⟩
      | t => exact hsrc_to_dst
      | sub i x' =>
        have h1 := openV_walk_fwd (k := k) hr ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ (by simp)
        have hs : fwdNode r k ⟨0, by omega⟩ = .s := by simp [fwdNode]
        have hi : fwdNode r k ⟨i.val + 1, by omega⟩ = .sub i (srcV r k) := by
          simp only [fwdNode]
          have hle : i.val + 1 ≤ r := by omega
          simp [hle]
        rw [hs, hi] at h1
        obtain ⟨p1⟩ := h1
        obtain ⟨p2⟩ := hsub i (srcV r k) x'
        exact ⟨p1.append p2⟩
    have hto_s : ∀ x : OpenV r (k + 1), Nonempty (DWalk (openEdge r (k + 1)) x .s) := by
      intro x
      cases x with
      | s => exact ⟨.nil⟩
      | t => exact hdst_to_src
      | sub i x' =>
        have h1 := openV_walk_bwd (k := k) hr ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ (by simp)
        have hs : bwdNode r k ⟨0, by omega⟩ = .s := by simp [bwdNode]
        have hi : bwdNode r k ⟨i.val + 1, by omega⟩ = .sub i (dstV r k) := by
          simp only [bwdNode]
          have hle : i.val + 1 ≤ r := by omega
          simp [hle]
        rw [hs, hi] at h1
        obtain ⟨p1⟩ := hsub i x' (dstV r k)
        obtain ⟨p2⟩ := h1
        exact ⟨p1.append p2⟩
    obtain ⟨p1⟩ := hto_s u
    obtain ⟨p2⟩ := hfrom_s v
    exact ⟨p1.append p2⟩

private def projClosed {r k : ℕ} : OpenV r (k + 1) → ClosedV r k
  | .s => .root
  | .t => .root
  | .sub i v => .sub i v

private lemma closedEdge_of_openEdge {r k : ℕ} {u v : OpenV r (k + 1)}
    (h : openEdge r (k + 1) u v) : closedEdge r k (projClosed u) (projClosed v) := by
  cases u <;> cases v <;> simp_all [openEdge, openEdgeB, projClosed, closedEdge, closedEdgeB]

private lemma closedV_strongly_connected {r k : ℕ} (hr : 1 ≤ r) (u v : ClosedV r k) :
    Nonempty (DWalk (closedEdge r k) u v) := by
  let lift : ClosedV r k → OpenV r (k + 1) := fun x =>
    match x with
    | .root => .s
    | .sub i v => .sub i v
  have hproj : ∀ x, projClosed (lift x) = x := by intro x; cases x <;> rfl
  obtain ⟨p⟩ := openV_strongly_connected hr (k + 1) (lift u) (lift v)
  have hp := p.map projClosed (fun _ _ h => closedEdge_of_openEdge h)
  rw [hproj u, hproj v] at hp
  exact ⟨hp⟩

private noncomputable def closedDist {r k : ℕ} (u v : ClosedV r k) : ℕ :=
  sInf {d : ℕ | ∃ p : DWalk (closedEdge r k) u v, p.weight (closedWeight r k) = d}

private lemma closedDist_exists_walk {r k : ℕ} (hr : 1 ≤ r) (u v : ClosedV r k) :
    ∃ p : DWalk (closedEdge r k) u v, p.weight (closedWeight r k) = closedDist u v := by
  obtain ⟨p0⟩ := closedV_strongly_connected (k := k) hr u v
  exact Nat.sInf_mem
    (s := {d : ℕ | ∃ p : DWalk (closedEdge r k) u v, p.weight (closedWeight r k) = d})
    ⟨p0.weight (closedWeight r k), p0, rfl⟩

private lemma closedDist_self {r k : ℕ} (u : ClosedV r k) : closedDist u u = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨.nil, rfl⟩

private lemma closedDist_triangle {r k : ℕ} (hr : 1 ≤ r) (u v w : ClosedV r k) :
    closedDist u w ≤ closedDist u v + closedDist v w := by
  obtain ⟨p, hp⟩ := closedDist_exists_walk hr u v
  obtain ⟨q, hq⟩ := closedDist_exists_walk hr v w
  refine Nat.sInf_le ⟨p.append q, ?_⟩
  rw [DWalk.weight_append, hp, hq]

private lemma closedDist_le_edge {r k : ℕ} {u v : ClosedV r k} (h : closedEdge r k u v) :
    closedDist u v ≤ closedWeight r k u v :=
  Nat.sInf_le ⟨.cons h .nil, by simp [DWalk.weight]⟩

private lemma closedDist_pos_of_ne {r k : ℕ} (hr : 1 ≤ r) {u v : ClosedV r k} (hne : u ≠ v) :
    1 ≤ closedDist u v := by
  obtain ⟨p, hp⟩ := closedDist_exists_walk hr u v
  cases p with
  | nil => exact absurd rfl hne
  | cons h q =>
    rw [← hp, DWalk.weight]
    exact le_trans (closedWeight_pos hr k _ _) (Nat.le_add_right _ _)

private lemma openV_degrees {r : ℕ} (hr : 3 ≤ r) :
    ∀ k (u : OpenV r k),
      (∑ v : OpenV r k, if openEdge r k u v then (1 : ℕ) else 0) =
        (if k = 0 then 0 else if u = srcV r k ∨ u = dstV r k then 1 else 2) ∧
      (∑ v : OpenV r k, if openEdge r k v u then (1 : ℕ) else 0) =
        (if k = 0 then 0 else if u = srcV r k ∨ u = dstV r k then 1 else 2)
  | 0, .base => by
    constructor <;> simp [openEdgeB, openEdge]
  | k + 1, u => by
    cases u with
    | s =>
      constructor
      · rw [sum_openV_succ]
        simp only [openEdge, openEdgeB, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
          ↓reduceIte, srcV_succ, dstV_succ, true_or, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          zero_add]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
        · rw [Finset.sum_eq_single (srcV r k)]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun v _ => ?_
          have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [sum_openV_succ]
        simp only [openEdge, openEdgeB, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
          ↓reduceIte, srcV_succ, dstV_succ, true_or, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          zero_add]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
        · rw [Finset.sum_eq_single (dstV r k)]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun v _ => ?_
          have h0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
    | t =>
      constructor
      · rw [sum_openV_succ]
        simp only [openEdge, openEdgeB, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
          ↓reduceIte, srcV_succ, dstV_succ, or_true, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          zero_add]
        rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r)]
        · rw [Finset.sum_eq_single (dstV r k)]
          · simp [show r - 1 + 1 = r by omega]
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun v _ => ?_
          have hne : i.val + 1 ≠ r := fun h => hi (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [sum_openV_succ]
        simp only [openEdge, openEdgeB, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
          ↓reduceIte, srcV_succ, dstV_succ, or_true, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          zero_add]
        rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r)]
        · rw [Finset.sum_eq_single (srcV r k)]
          · simp [show r - 1 + 1 = r by omega]
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi
          refine Finset.sum_eq_zero fun v _ => ?_
          have hne : i.val + 1 ≠ r := fun h => hi (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    | sub i u' =>
      have ih := openV_degrees hr k u'
      have hsrc_dst : k = 0 ∨ srcV r k ≠ dstV r k := by
        cases k with
        | zero => left; rfl
        | succ m => right; simp [srcV, dstV]
      constructor
      · rw [sum_openV_succ]
        have hsplit : ∀ (j : Fin r) (v : OpenV r k),
            (if openEdge r (k + 1) (.sub i u') (.sub j v) then (1 : ℕ) else 0) =
              (if i = j ∧ openEdge r k u' v then 1 else 0) +
              (if i.val + 1 = j.val ∧ u' = srcV r k ∧ v = srcV r k then 1 else 0) +
              (if j.val + 1 = i.val ∧ u' = dstV r k ∧ v = dstV r k then 1 else 0) := by
          intro j v
          simp only [openEdge, openEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            and_assoc]
          by_cases h1 : i = j ∧ openEdge r k u' v
          · have h2 : ¬ (i.val + 1 = j.val) := by rcases h1 with ⟨rfl, _⟩; omega
            have h3 : ¬ (j.val + 1 = i.val) := by rcases h1 with ⟨rfl, _⟩; omega
            simp [h1]
          · by_cases h2 : i.val + 1 = j.val ∧ u' = srcV r k ∧ v = srcV r k
            · have hne : i ≠ j := fun h => by subst h; omega
              have h3 : ¬ (j.val + 1 = i.val) := by omega
              simp [h2, h3, hne]
            · by_cases h3 : j.val + 1 = i.val ∧ u' = dstV r k ∧ v = dstV r k
              · have hne : i ≠ j := fun h => by subst h; omega
                have h2' : ¬ (i.val + 1 = j.val) := by omega
                simp [h2', h3, hne]
              · simp [h1, h2, h3]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hA : ∑ j : Fin r, ∑ v : OpenV r k, (if i = j ∧ openEdge r k u' v then (1 : ℕ) else 0) =
            ∑ v : OpenV r k, if openEdge r k u' v then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hB : (if openEdge r (k + 1) (.sub i u') .t then (1 : ℕ) else 0) +
            ∑ j : Fin r, ∑ v : OpenV r k,
              (if i.val + 1 = j.val ∧ u' = srcV r k ∧ v = srcV r k then 1 else 0) =
            if u' = srcV r k then 1 else 0 := by
          by_cases hu : u' = srcV r k
          · subst hu
            by_cases hlast : i.val + 1 = r
            · have h0 : ∑ j : Fin r, ∑ v : OpenV r k,
                  (if i.val + 1 = j.val ∧ srcV r k = srcV r k ∧ v = srcV r k
                    then (1 : ℕ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
                have : i.val + 1 ≠ j.val := by omega
                simp [this]
              rw [h0]
              simp [openEdgeB, openEdge, hlast]
            · have hlt : i.val + 1 < r := by omega
              have hsum : ∑ j : Fin r, ∑ v : OpenV r k,
                  (if i.val + 1 = j.val ∧ srcV r k = srcV r k ∧ v = srcV r k
                    then (1 : ℕ) else 0) = 1 := by
                rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin r)]
                · rw [Finset.sum_eq_single (srcV r k)]
                  · simp
                  · intro v _ hv; simp [hv]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro j _ hj
                  refine Finset.sum_eq_zero fun v _ => ?_
                  have hne : i.val + 1 ≠ j.val := fun h => hj (Fin.ext h.symm)
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hsum]
              simp [openEdgeB, openEdge, hlast]
          · simp [openEdgeB, openEdge, hu]
        have hC : (if openEdge r (k + 1) (.sub i u') .s then (1 : ℕ) else 0) +
            ∑ j : Fin r, ∑ v : OpenV r k,
              (if j.val + 1 = i.val ∧ u' = dstV r k ∧ v = dstV r k then 1 else 0) =
            if u' = dstV r k then 1 else 0 := by
          by_cases hu : u' = dstV r k
          · subst hu
            by_cases hfirst : i.val = 0
            · have h0 : ∑ j : Fin r, ∑ v : OpenV r k,
                  (if j.val + 1 = i.val ∧ dstV r k = dstV r k ∧ v = dstV r k
                    then (1 : ℕ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
                have : j.val + 1 ≠ i.val := by omega
                simp [this]
              rw [h0]
              simp [openEdgeB, openEdge, hfirst]
            · have hsum : ∑ j : Fin r, ∑ v : OpenV r k,
                  (if j.val + 1 = i.val ∧ dstV r k = dstV r k ∧ v = dstV r k
                    then (1 : ℕ) else 0) = 1 := by
                rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin r)]
                · rw [Finset.sum_eq_single (dstV r k)]
                  · simp [show i.val - 1 + 1 = i.val by omega]
                  · intro v _ hv; simp [hv]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro j _ hj
                  refine Finset.sum_eq_zero fun v _ => ?_
                  have hne : j.val + 1 ≠ i.val := fun h => hj (Fin.ext (by dsimp; omega))
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hsum]
              simp [openEdgeB, openEdge, hfirst]
          · simp [openEdgeB, openEdge, hu]
        have htot : (if openEdge r (k + 1) (.sub i u') .s then (1 : ℕ) else 0) +
            (if openEdge r (k + 1) (.sub i u') .t then 1 else 0) +
            ((∑ j : Fin r, ∑ v : OpenV r k, if i = j ∧ openEdge r k u' v then 1 else 0) +
            (∑ j : Fin r, ∑ v : OpenV r k,
              if i.val + 1 = j.val ∧ u' = srcV r k ∧ v = srcV r k then 1 else 0) +
            (∑ j : Fin r, ∑ v : OpenV r k,
              if j.val + 1 = i.val ∧ u' = dstV r k ∧ v = dstV r k then 1 else 0)) =
            (∑ v : OpenV r k, if openEdge r k u' v then 1 else 0) +
            (if u' = srcV r k then 1 else 0) + (if u' = dstV r k then 1 else 0) := by
          omega
        rw [htot, ih.1]
        have hnot : ¬ (OpenV.sub i u' = srcV r (k + 1) ∨ OpenV.sub i u' = dstV r (k + 1)) := by
          simp [srcV_succ, dstV_succ]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnot]
        rcases hsrc_dst with rfl | hne
        · cases u'; simp [srcV, dstV]
        · have hk0 : k ≠ 0 := by
            intro h; subst h; exact hne rfl
          simp only [hk0, ↓reduceIte]
          by_cases hs : u' = srcV r k
          · have hd : u' ≠ dstV r k := by rwa [hs]
            simp [hs, hne]
          · by_cases hd : u' = dstV r k
            · simp [hd, hne.symm]
            · simp [hs, hd]
      · rw [sum_openV_succ]
        have hsplit : ∀ (j : Fin r) (v : OpenV r k),
            (if openEdge r (k + 1) (.sub j v) (.sub i u') then (1 : ℕ) else 0) =
              (if j = i ∧ openEdge r k v u' then 1 else 0) +
              (if j.val + 1 = i.val ∧ v = srcV r k ∧ u' = srcV r k then 1 else 0) +
              (if i.val + 1 = j.val ∧ v = dstV r k ∧ u' = dstV r k then 1 else 0) := by
          intro j v
          simp only [openEdge, openEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
            and_assoc]
          by_cases h1 : j = i ∧ openEdge r k v u'
          · have h2 : ¬ (j.val + 1 = i.val) := by rcases h1 with ⟨rfl, _⟩; omega
            have h3 : ¬ (i.val + 1 = j.val) := by rcases h1 with ⟨rfl, _⟩; omega
            simp [h1]
          · by_cases h2 : j.val + 1 = i.val ∧ v = srcV r k ∧ u' = srcV r k
            · have hne : j ≠ i := fun h => by subst h; omega
              have h3 : ¬ (i.val + 1 = j.val) := by omega
              simp [h2, h3, hne]
            · by_cases h3 : i.val + 1 = j.val ∧ v = dstV r k ∧ u' = dstV r k
              · have hne : j ≠ i := fun h => by subst h; omega
                have h2' : ¬ (j.val + 1 = i.val) := by omega
                simp [h2', h3, hne]
              · simp [h1, h2, h3]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hA : ∑ j : Fin r, ∑ v : OpenV r k, (if j = i ∧ openEdge r k v u' then (1 : ℕ) else 0) =
            ∑ v : OpenV r k, if openEdge r k v u' then 1 else 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hB : (if openEdge r (k + 1) .s (.sub i u') then (1 : ℕ) else 0) +
            ∑ j : Fin r, ∑ v : OpenV r k,
              (if j.val + 1 = i.val ∧ v = srcV r k ∧ u' = srcV r k then 1 else 0) =
            if u' = srcV r k then 1 else 0 := by
          by_cases hu : u' = srcV r k
          · subst hu
            by_cases hfirst : i.val = 0
            · have h0 : ∑ j : Fin r, ∑ v : OpenV r k,
                  (if j.val + 1 = i.val ∧ v = srcV r k ∧ srcV r k = srcV r k
                    then (1 : ℕ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
                have : j.val + 1 ≠ i.val := by omega
                simp [this]
              rw [h0]
              simp [openEdgeB, openEdge, hfirst]
            · have hsum : ∑ j : Fin r, ∑ v : OpenV r k,
                  (if j.val + 1 = i.val ∧ v = srcV r k ∧ srcV r k = srcV r k
                    then (1 : ℕ) else 0) = 1 := by
                rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin r)]
                · rw [Finset.sum_eq_single (srcV r k)]
                  · simp [show i.val - 1 + 1 = i.val by omega]
                  · intro v _ hv; simp [hv]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro j _ hj
                  refine Finset.sum_eq_zero fun v _ => ?_
                  have hne : j.val + 1 ≠ i.val := fun h => hj (Fin.ext (by dsimp; omega))
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hsum]
              simp [openEdgeB, openEdge, hfirst]
          · simp [openEdgeB, openEdge, hu]
        have hC : (if openEdge r (k + 1) .t (.sub i u') then (1 : ℕ) else 0) +
            ∑ j : Fin r, ∑ v : OpenV r k,
              (if i.val + 1 = j.val ∧ v = dstV r k ∧ u' = dstV r k then 1 else 0) =
            if u' = dstV r k then 1 else 0 := by
          by_cases hu : u' = dstV r k
          · subst hu
            by_cases hlast : i.val + 1 = r
            · have h0 : ∑ j : Fin r, ∑ v : OpenV r k,
                  (if i.val + 1 = j.val ∧ v = dstV r k ∧ dstV r k = dstV r k
                    then (1 : ℕ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
                have : i.val + 1 ≠ j.val := by omega
                simp [this]
              rw [h0]
              simp [openEdgeB, openEdge, hlast]
            · have hlt : i.val + 1 < r := by omega
              have hsum : ∑ j : Fin r, ∑ v : OpenV r k,
                  (if i.val + 1 = j.val ∧ v = dstV r k ∧ dstV r k = dstV r k
                    then (1 : ℕ) else 0) = 1 := by
                rw [Finset.sum_eq_single (⟨i.val + 1, hlt⟩ : Fin r)]
                · rw [Finset.sum_eq_single (dstV r k)]
                  · simp
                  · intro v _ hv; simp [hv]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro j _ hj
                  refine Finset.sum_eq_zero fun v _ => ?_
                  have hne : i.val + 1 ≠ j.val := fun h => hj (Fin.ext h.symm)
                  simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hsum]
              simp [openEdgeB, openEdge, hlast]
          · simp [openEdgeB, openEdge, hu]
        have htot : (if openEdge r (k + 1) .s (.sub i u') then (1 : ℕ) else 0) +
            (if openEdge r (k + 1) .t (.sub i u') then 1 else 0) +
            ((∑ j : Fin r, ∑ v : OpenV r k, if j = i ∧ openEdge r k v u' then 1 else 0) +
            (∑ j : Fin r, ∑ v : OpenV r k,
              if j.val + 1 = i.val ∧ v = srcV r k ∧ u' = srcV r k then 1 else 0) +
            (∑ j : Fin r, ∑ v : OpenV r k,
              if i.val + 1 = j.val ∧ v = dstV r k ∧ u' = dstV r k then 1 else 0)) =
            (∑ v : OpenV r k, if openEdge r k v u' then 1 else 0) +
            (if u' = srcV r k then 1 else 0) + (if u' = dstV r k then 1 else 0) := by
          omega
        rw [htot, ih.2]
        have hnot : ¬ (OpenV.sub i u' = srcV r (k + 1) ∨ OpenV.sub i u' = dstV r (k + 1)) := by
          simp [srcV_succ, dstV_succ]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hnot]
        rcases hsrc_dst with rfl | hne
        · cases u'; simp [srcV, dstV]
        · have hk0 : k ≠ 0 := by
            intro h; subst h; exact hne rfl
          simp only [hk0, ↓reduceIte]
          by_cases hs : u' = srcV r k
          · have hd : u' ≠ dstV r k := by rwa [hs]
            simp [hs, hne]
          · by_cases hd : u' = dstV r k
            · simp [hd, hne.symm]
            · simp [hs, hd]

private lemma closedV_degrees {r k : ℕ} (hr : 3 ≤ r) (u : ClosedV r k) :
    (∑ v : ClosedV r k, if closedEdge r k u v then (1 : ℕ) else 0) = 2 ∧
    (∑ v : ClosedV r k, if closedEdge r k v u then (1 : ℕ) else 0) = 2 := by
  have h01 : ∀ (i : Fin r), ¬ (i.val = 0 ∧ i.val + 1 = r) := fun i h => by omega
  cases u with
  | root =>
    constructor
    · rw [sum_closedV]
      have hsplit : ∀ (i : Fin r) (v : OpenV r k),
          (if closedEdge r k .root (.sub i v) then (1 : ℕ) else 0) =
            (if openEdge r (k + 1) .s (.sub i v) then 1 else 0) +
            (if openEdge r (k + 1) .t (.sub i v) then 1 else 0) := by
        intro i v
        simp only [closedEdge, closedEdgeB, openEdge, openEdgeB, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        by_cases h1 : i.val = 0 ∧ v = srcV r k
        · have h1r : 1 ≠ r := by omega
          simp [h1, h1r]
        · simp [h1]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hs := (openV_degrees hr (k + 1) .s).1
      have ht := (openV_degrees hr (k + 1) .t).1
      rw [sum_openV_succ] at hs ht
      simp only [closedEdge, closedEdgeB, openEdge, openEdgeB, Bool.false_eq_true, ↓reduceIte,
        srcV_succ, dstV_succ, true_or, or_true, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        zero_add] at hs ht ⊢
      omega
    · rw [sum_closedV]
      have hsplit : ∀ (i : Fin r) (v : OpenV r k),
          (if closedEdge r k (.sub i v) .root then (1 : ℕ) else 0) =
            (if openEdge r (k + 1) (.sub i v) .t then 1 else 0) +
            (if openEdge r (k + 1) (.sub i v) .s then 1 else 0) := by
        intro i v
        simp only [closedEdge, closedEdgeB, openEdge, openEdgeB, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        by_cases h1 : i.val + 1 = r ∧ v = srcV r k
        · have hi0 : i.val ≠ 0 := by omega
          simp [h1, hi0]
        · simp [h1]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hs := (openV_degrees hr (k + 1) .s).2
      have ht := (openV_degrees hr (k + 1) .t).2
      rw [sum_openV_succ] at hs ht
      simp only [closedEdge, closedEdgeB, openEdge, openEdgeB, Bool.false_eq_true, ↓reduceIte,
        srcV_succ, dstV_succ, true_or, or_true, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        zero_add] at hs ht ⊢
      omega
  | sub i u' =>
    have ho := openV_degrees hr (k + 1) (.sub i u')
    constructor
    · rw [sum_closedV]
      have hroot : (if closedEdge r k (.sub i u') .root then (1 : ℕ) else 0) =
          (if openEdge r (k + 1) (.sub i u') .s then 1 else 0) +
          (if openEdge r (k + 1) (.sub i u') .t then 1 else 0) := by
        simp only [closedEdge, closedEdgeB, openEdge, openEdgeB, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        by_cases h1 : i.val + 1 = r ∧ u' = srcV r k
        · have hi0 : i.val ≠ 0 := by omega
          simp [h1, hi0]
        · simp [h1]
      have hsub : ∑ j : Fin r, ∑ v : OpenV r k,
            (if closedEdge r k (.sub i u') (.sub j v) then (1 : ℕ) else 0) =
          ∑ j : Fin r, ∑ v : OpenV r k,
            (if openEdge r (k + 1) (.sub i u') (.sub j v) then 1 else 0) := rfl
      rw [hroot, hsub]
      have h1 := ho.1
      rw [sum_openV_succ] at h1
      simp only [srcV_succ, dstV_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte] at h1
      have hne : ¬ (OpenV.sub i u' = OpenV.s ∨ OpenV.sub i u' = OpenV.t) := by simp
      simp only [hne, ↓reduceIte] at h1
      exact h1
    · rw [sum_closedV]
      have hroot : (if closedEdge r k .root (.sub i u') then (1 : ℕ) else 0) =
          (if openEdge r (k + 1) .s (.sub i u') then 1 else 0) +
          (if openEdge r (k + 1) .t (.sub i u') then 1 else 0) := by
        simp only [closedEdge, closedEdgeB, openEdge, openEdgeB, Bool.or_eq_true,
          Bool.and_eq_true, decide_eq_true_eq]
        by_cases h1 : i.val = 0 ∧ u' = srcV r k
        · have h1r : 1 ≠ r := by omega
          simp [h1, h1r]
        · simp [h1]
      have hsub : ∑ j : Fin r, ∑ v : OpenV r k,
            (if closedEdge r k (.sub j v) (.sub i u') then (1 : ℕ) else 0) =
          ∑ j : Fin r, ∑ v : OpenV r k,
            (if openEdge r (k + 1) (.sub j v) (.sub i u') then 1 else 0) := rfl
      rw [hroot, hsub]
      have h2 := ho.2
      rw [sum_openV_succ] at h2
      simp only [srcV_succ, dstV_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte] at h2
      have hne : ¬ (OpenV.sub i u' = OpenV.s ∨ OpenV.sub i u' = OpenV.t) := by simp
      simp only [hne, ↓reduceIte] at h2
      exact h2

private lemma openV_edge_weight_sum {r : ℕ} (hr : 3 ≤ r) :
    ∀ k : ℕ,
      (∑ u : OpenV r k, ∑ v : OpenV r k,
        if openEdge r k u v then openWeight r k u v else 0) =
        if k = 0 then 0 else 2 * k * (r + 1) * r ^ (k - 1)
  | 0 => by simp [openEdgeB, openEdge]
  | k + 1 => by
    have ih := openV_edge_weight_sum hr k
    have hsum : (∑ u : OpenV r (k + 1), ∑ v : OpenV r (k + 1),
          if openEdge r (k + 1) u v then openWeight r (k + 1) u v else 0) =
        (∑ i : Fin r, ∑ u : OpenV r k, ∑ v : OpenV r k,
          if openEdge r k u v then openWeight r k u v else 0) +
        (∑ j : Fin (r + 1), r ^ k) + (∑ j : Fin (r + 1), r ^ k) := by
      rw [sum_openV_succ]
      simp_rw [sum_openV_succ]
      have hs : (if openEdge r (k + 1) .s .s then openWeight r (k + 1) .s .s else 0) +
          (if openEdge r (k + 1) .s .t then openWeight r (k + 1) .s .t else 0) +
          ∑ j : Fin r, ∑ v : OpenV r k,
            (if openEdge r (k + 1) .s (.sub j v) then openWeight r (k + 1) .s (.sub j v) else 0) =
          r ^ k := by
        simp only [openEdgeB, Bool.and_eq_true, decide_eq_true_eq,
          Bool.false_eq_true, openEdge, openWeight, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
        · rw [Finset.sum_eq_single (srcV r k)]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj
          refine Finset.sum_eq_zero fun v _ => ?_
          have h0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      have ht : (if openEdge r (k + 1) .t .s then openWeight r (k + 1) .t .s else 0) +
          (if openEdge r (k + 1) .t .t then openWeight r (k + 1) .t .t else 0) +
          ∑ j : Fin r, ∑ v : OpenV r k,
            (if openEdge r (k + 1) .t (.sub j v) then openWeight r (k + 1) .t (.sub j v) else 0) =
          r ^ k := by
        simp only [openEdgeB, Bool.and_eq_true, decide_eq_true_eq,
          Bool.false_eq_true, openEdge, openWeight, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r)]
        · rw [Finset.sum_eq_single (dstV r k)]
          · simp [show r - 1 + 1 = r by omega]
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj
          refine Finset.sum_eq_zero fun v _ => ?_
          have hne : j.val + 1 ≠ r := fun h => hj (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsub_tot : ∀ i : Fin r,
          ∑ u : OpenV r k,
            ((if openEdge r (k + 1) (.sub i u) .s then openWeight r (k + 1) (.sub i u) .s else 0) +
            (if openEdge r (k + 1) (.sub i u) .t then openWeight r (k + 1) (.sub i u) .t else 0) +
            ∑ j : Fin r, ∑ v : OpenV r k,
              if openEdge r (k + 1) (.sub i u) (.sub j v)
              then openWeight r (k + 1) (.sub i u) (.sub j v) else 0) =
          (∑ u : OpenV r k, ∑ v : OpenV r k,
            if openEdge r k u v then openWeight r k u v else 0) + 2 * r ^ k := by
        intro i
        have hsplit : ∀ (u : OpenV r k) (j : Fin r) (v : OpenV r k),
            (if openEdge r (k + 1) (.sub i u) (.sub j v)
             then openWeight r (k + 1) (.sub i u) (.sub j v) else 0) =
              (if i = j ∧ openEdge r k u v then openWeight r k u v else 0) +
              (if i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k then r ^ k else 0) +
              (if j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k then r ^ k else 0) := by
          intro u j v
          simp only [openEdge, openEdgeB, openWeight, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq, and_assoc]
          by_cases hij : i = j
          · subst hij
            have h1 : ¬ (i.val + 1 = i.val) := by omega
            simp
          · have hneq : ¬ (i = j ∧ openEdge r k u v) := fun h => hij h.1
            by_cases h1 : i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k
            · have h2 : ¬ (j.val + 1 = i.val) := by omega
              simp [hij, h1, h2]
            · by_cases h2 : j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k
              · have h1' : ¬ (i.val + 1 = j.val) := by omega
                simp [hij, h1', h2]
              · simp [hij, h1, h2]
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hA : ∑ u : OpenV r k, ∑ j : Fin r, ∑ v : OpenV r k,
              (if i = j ∧ openEdge r k u v then openWeight r k u v else 0) =
            ∑ u : OpenV r k, ∑ v : OpenV r k,
              if openEdge r k u v then openWeight r k u v else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hF : (∑ u : OpenV r k,
              if openEdge r (k + 1) (.sub i u) .t then openWeight r (k + 1) (.sub i u) .t else 0) +
            (∑ u : OpenV r k, ∑ j : Fin r, ∑ v : OpenV r k,
              if i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k then r ^ k else 0) = r ^ k := by
          by_cases hlast : i.val + 1 = r
          · have h1 : ∑ u : OpenV r k,
                (if openEdge r (k + 1) (.sub i u) .t
                 then openWeight r (k + 1) (.sub i u) .t else 0) = r ^ k := by
              rw [Finset.sum_eq_single (srcV r k)]
              · simp [openEdgeB, openEdge, openWeight, hlast]
              · intro u _ hu; simp [openEdgeB, openEdge, hu]
              · intro h; exact absurd (Finset.mem_univ _) h
            have h2 : ∑ u : OpenV r k, ∑ j : Fin r, ∑ v : OpenV r k,
                (if i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k then r ^ k else 0) = 0 := by
              refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun j _ =>
                Finset.sum_eq_zero fun v _ => ?_
              have : i.val + 1 ≠ j.val := by omega
              simp [this]
            rw [h1, h2, add_zero]
          · have h1 : ∑ u : OpenV r k,
                (if openEdge r (k + 1) (.sub i u) .t
                 then openWeight r (k + 1) (.sub i u) .t else 0) = 0 := by
              refine Finset.sum_eq_zero fun u _ => ?_
              simp [openEdgeB, openEdge, hlast]
            have h2 : ∑ u : OpenV r k, ∑ j : Fin r, ∑ v : OpenV r k,
                (if i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k then r ^ k else 0) = r ^ k := by
              rw [Finset.sum_eq_single (srcV r k)]
              · rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin r)]
                · rw [Finset.sum_eq_single (srcV r k)]
                  · simp
                  · intro v _ hv; simp [hv]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro j _ hj
                  refine Finset.sum_eq_zero fun v _ => ?_
                  have : i.val + 1 ≠ j.val := fun h => hj (Fin.ext h.symm)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u _ hu
                refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
                simp [hu]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, h2, zero_add]
        have hB : (∑ u : OpenV r k,
              if openEdge r (k + 1) (.sub i u) .s then openWeight r (k + 1) (.sub i u) .s else 0) +
            (∑ u : OpenV r k, ∑ j : Fin r, ∑ v : OpenV r k,
              if j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k then r ^ k else 0) = r ^ k := by
          by_cases hfirst : i.val = 0
          · have h1 : ∑ u : OpenV r k,
                (if openEdge r (k + 1) (.sub i u) .s
                 then openWeight r (k + 1) (.sub i u) .s else 0) = r ^ k := by
              rw [Finset.sum_eq_single (dstV r k)]
              · simp [openEdgeB, openEdge, openWeight, hfirst]
              · intro u _ hu; simp [openEdgeB, openEdge, hu]
              · intro h; exact absurd (Finset.mem_univ _) h
            have h2 : ∑ u : OpenV r k, ∑ j : Fin r, ∑ v : OpenV r k,
                (if j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k then r ^ k else 0) = 0 := by
              refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun j _ =>
                Finset.sum_eq_zero fun v _ => ?_
              have : j.val + 1 ≠ i.val := by omega
              simp [this]
            rw [h1, h2, add_zero]
          · have h1 : ∑ u : OpenV r k,
                (if openEdge r (k + 1) (.sub i u) .s
                 then openWeight r (k + 1) (.sub i u) .s else 0) = 0 := by
              refine Finset.sum_eq_zero fun u _ => ?_
              simp [openEdgeB, openEdge, hfirst]
            have h2 : ∑ u : OpenV r k, ∑ j : Fin r, ∑ v : OpenV r k,
                (if j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k then r ^ k else 0) = r ^ k := by
              rw [Finset.sum_eq_single (dstV r k)]
              · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin r)]
                · rw [Finset.sum_eq_single (dstV r k)]
                  · simp [show i.val - 1 + 1 = i.val by omega]
                  · intro v _ hv; simp [hv]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro j _ hj
                  refine Finset.sum_eq_zero fun v _ => ?_
                  have : j.val + 1 ≠ i.val := fun h => hj (Fin.ext (by dsimp; omega))
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u _ hu
                refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
                simp [hu]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, h2, zero_add]
        omega
      rw [hs, ht]
      simp_rw [hsub_tot, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      ring
    rw [hsum]
    simp_rw [ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    cases k with
    | zero => simp; ring
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring

private lemma closedV_edge_weight_sum {r k : ℕ} (hr : 3 ≤ r) :
    (∑ u : ClosedV r k, ∑ v : ClosedV r k,
      if closedEdge r k u v then closedWeight r k u v else 0) =
      2 * (k + 1) * (r + 1) * r ^ k := by
  have ho := openV_edge_weight_sum hr (k + 1)
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at ho
  rw [← ho, sum_closedV, sum_openV_succ]
  simp_rw [sum_closedV, sum_openV_succ]
  have h01 : ∀ (i : Fin r), ¬ (i.val = 0 ∧ i.val + 1 = r) := fun i h => by omega
  have hroot_out : ∑ i : Fin r, ∑ v : OpenV r k,
      (if closedEdge r k .root (.sub i v) then closedWeight r k .root (.sub i v) else 0) =
    (∑ i : Fin r, ∑ v : OpenV r k,
      if openEdge r (k + 1) .s (.sub i v) then openWeight r (k + 1) .s (.sub i v) else 0) +
    (∑ i : Fin r, ∑ v : OpenV r k,
      if openEdge r (k + 1) .t (.sub i v) then openWeight r (k + 1) .t (.sub i v) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [closedEdge, closedEdgeB, closedWeight, openEdge, openEdgeB, openWeight,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h1 : i.val = 0 ∧ v = srcV r k
    · have h1r : 1 ≠ r := by omega
      simp [h1, h1r]
    · simp [h1]
  have hsub_eq : ∀ (i : Fin r) (u : OpenV r k),
      (if closedEdge r k (.sub i u) .root then closedWeight r k (.sub i u) .root else 0) +
      (∑ j : Fin r, ∑ v : OpenV r k,
        if closedEdge r k (.sub i u) (.sub j v)
        then closedWeight r k (.sub i u) (.sub j v) else 0) =
      (if openEdge r (k + 1) (.sub i u) .s then openWeight r (k + 1) (.sub i u) .s else 0) +
      (if openEdge r (k + 1) (.sub i u) .t then openWeight r (k + 1) (.sub i u) .t else 0) +
      (∑ j : Fin r, ∑ v : OpenV r k,
        if openEdge r (k + 1) (.sub i u) (.sub j v)
        then openWeight r (k + 1) (.sub i u) (.sub j v) else 0) := by
    intro i u
    congr 1
    simp only [closedEdge, closedEdgeB, closedWeight, openEdge, openEdgeB, openWeight,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h1 : i.val + 1 = r ∧ u = srcV r k
    · have hi0 : i.val ≠ 0 := by omega
      simp [h1, hi0]
    · simp [h1]
  rw [hroot_out]
  simp_rw [hsub_eq]
  simp only [closedEdge, closedEdgeB, openEdge, openEdgeB, Bool.false_eq_true, ↓reduceIte,
    zero_add]

private lemma exists_step_out_fin {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P]
    (a b : Fin (n + 1)) (hab : a.val ≤ b.val) (ha : P a) (hb : ¬ P b) :
    ∃ j : Fin n, P j.castSucc ∧ ¬ P j.succ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing a with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    exact absurd (heq ▸ ha) hb
  | succ d ih =>
    have hlt : a.val < n := by omega
    let a' : Fin (n + 1) := ⟨a.val + 1, by omega⟩
    by_cases ha' : P a'
    · exact ih a' (by simp [a']; omega) ha' (by simp [a']; omega)
    · refine ⟨⟨a.val, hlt⟩, ?_, ?_⟩
      · rwa [show (⟨a.val, hlt⟩ : Fin n).castSucc = a from Fin.ext rfl]
      · rwa [show (⟨a.val, hlt⟩ : Fin n).succ = a' from Fin.ext rfl]

private lemma exists_step_back_fin {n : ℕ} (P : Fin (n + 1) → Prop) [DecidablePred P]
    (a b : Fin (n + 1)) (hab : a.val ≤ b.val) (hb : P b) (ha : ¬ P a) :
    ∃ j : Fin n, P j.succ ∧ ¬ P j.castSucc := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing a with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    exact absurd (heq ▸ hb) ha
  | succ d ih =>
    have hlt : a.val < n := by omega
    let a' : Fin (n + 1) := ⟨a.val + 1, by omega⟩
    by_cases ha' : P a'
    · refine ⟨⟨a.val, hlt⟩, ?_, ?_⟩
      · rwa [show (⟨a.val, hlt⟩ : Fin n).succ = a' from Fin.ext rfl]
      · rwa [show (⟨a.val, hlt⟩ : Fin n).castSucc = a from Fin.ext rfl]
    · exact ih a' (by simp [a']; omega) ha' (by simp [a']; omega)

private lemma openV_two_cut {r : ℕ} (hr : 3 ≤ r) :
    ∀ k (S : Finset (OpenV r k)), S.Nonempty → srcV r k ∉ S → dstV r k ∉ S →
      2 ≤ ∑ u ∈ S, ∑ v ∈ univ \ S, if openEdge r k u v then (1 : ℕ) else 0
  | 0, S, hne, hsrc, _ => by
    obtain ⟨x, hx⟩ := hne
    cases x
    exact absurd hx hsrc
  | k + 1, S, hne, hsrc, hdst => by
    have hs_not : OpenV.s ∉ S := hsrc
    have ht_not : OpenV.t ∉ S := hdst
    let subS : Fin r → Finset (OpenV r k) := fun i =>
      Finset.univ.filter fun v => OpenV.sub i v ∈ S
    have hsub_cut : ∀ i : Fin r,
        (∑ u ∈ subS i, ∑ v ∈ univ \ subS i, if openEdge r k u v then (1 : ℕ) else 0) ≤
          ∑ u ∈ S, ∑ v ∈ univ \ S, if openEdge r (k + 1) u v then 1 else 0 := by
      intro i
      let emb : OpenV r k ↪ OpenV r (k + 1) := ⟨OpenV.sub i, fun _ _ h => by cases h; rfl⟩
      have hsub1 : (subS i).map emb ⊆ S := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp hu).2
      have hsub2 : (univ \ subS i).map emb ⊆ univ \ S := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨v, hv, rfl⟩
        rw [Finset.mem_sdiff] at hv ⊢
        refine ⟨Finset.mem_univ _, fun hmem => hv.2 ?_⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      calc ∑ u ∈ subS i, ∑ v ∈ univ \ subS i, (if openEdge r k u v then (1 : ℕ) else 0)
          = ∑ u ∈ (subS i).map emb, ∑ v ∈ (univ \ subS i).map emb,
              if openEdge r (k + 1) u v then 1 else 0 := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun v _ => ?_
            have h1 : ¬ (i.val + 1 = i.val) := by omega
            have hiff : openEdge r (k + 1) (emb u) (emb v) ↔ openEdge r k u v := by
              change openEdge r (k + 1) (.sub i u) (.sub i v) ↔ openEdge r k u v
              simp [openEdge, openEdgeB]
            simp only [hiff]
        _ ≤ ∑ u ∈ S, ∑ v ∈ univ \ S, if openEdge r (k + 1) u v then 1 else 0 := by
            have hstep1 : (∑ u ∈ (subS i).map emb, ∑ v ∈ (univ \ subS i).map emb,
                  if openEdge r (k + 1) u v then (1 : ℕ) else 0) ≤
                ∑ u ∈ (subS i).map emb, ∑ v ∈ univ \ S, if openEdge r (k + 1) u v then 1 else 0 :=
              Finset.sum_le_sum fun u _ =>
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => Nat.zero_le _)
            exact le_trans hstep1
              (Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => Nat.zero_le _))
    have hex_nonempty : ∃ i : Fin r, (subS i).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      cases x with
      | s => exact absurd hx hs_not
      | t => exact absurd hx ht_not
      | sub i v => exact ⟨i, v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    by_cases hcase1 : ∃ i : Fin r, (subS i).Nonempty ∧ srcV r k ∉ subS i ∧ dstV r k ∉ subS i
    · rcases hcase1 with ⟨i, hne_i, hs_i, hd_i⟩
      exact le_trans (openV_two_cut hr k (subS i) hne_i hs_i hd_i) (hsub_cut i)
    · push Not at hcase1
      have hpair_distinct : ∀ (a b c d : OpenV r (k + 1)),
          (a, b) ≠ (c, d) → a ∈ S → b ∈ univ \ S → c ∈ S → d ∈ univ \ S →
          openEdge r (k + 1) a b → openEdge r (k + 1) c d →
          2 ≤ ∑ u ∈ S, ∑ v ∈ univ \ S, if openEdge r (k + 1) u v then (1 : ℕ) else 0 := by
        intro a b c d hne_pair ha hb hc hd hab hcd
        by_cases hac : a = c
        · subst hac
          have hbd : b ≠ d := fun h => hne_pair (by subst h; rfl)
          have hsub_v : ({b, d} : Finset (OpenV r (k + 1))) ⊆ univ \ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have h2 : 2 ≤ ∑ v ∈ univ \ S, if openEdge r (k + 1) a v then (1 : ℕ) else 0 := by
            calc 2 = ∑ v ∈ ({b, d} : Finset (OpenV r (k + 1))),
                  if openEdge r (k + 1) a v then 1 else 0 := by
                  rw [Finset.sum_pair hbd]
                  have h1 : (if openEdge r (k + 1) a b then (1 : ℕ) else 0) = 1 := by simp [hab]
                  have h2 : (if openEdge r (k + 1) a d then (1 : ℕ) else 0) = 1 := by simp [hcd]
                  rw [h1, h2]
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_v (fun _ _ _ => Nat.zero_le _)
          exact le_trans h2 (Finset.single_le_sum
            (f := fun u => ∑ v ∈ univ \ S, if openEdge r (k + 1) u v then (1 : ℕ) else 0)
            (fun _ _ => Nat.zero_le _) ha)
        · have hsub_u : ({a, c} : Finset (OpenV r (k + 1))) ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have ha1 : 1 ≤ ∑ v ∈ univ \ S, if openEdge r (k + 1) a v then (1 : ℕ) else 0 := by
            have h := Finset.single_le_sum
              (f := fun v => if openEdge r (k + 1) a v then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) hb
            have h1 : (if openEdge r (k + 1) a b then (1 : ℕ) else 0) = 1 := by simp [hab]
            rwa [h1] at h
          have hc1 : 1 ≤ ∑ v ∈ univ \ S, if openEdge r (k + 1) c v then (1 : ℕ) else 0 := by
            have h := Finset.single_le_sum
              (f := fun v => if openEdge r (k + 1) c v then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) hd
            have h1 : (if openEdge r (k + 1) c d then (1 : ℕ) else 0) = 1 := by simp [hcd]
            rwa [h1] at h
          calc 2 ≤ (∑ v ∈ univ \ S, if openEdge r (k + 1) a v then (1 : ℕ) else 0) +
                (∑ v ∈ univ \ S, if openEdge r (k + 1) c v then (1 : ℕ) else 0) := by omega
            _ = ∑ u ∈ ({a, c} : Finset (OpenV r (k + 1))),
                ∑ v ∈ univ \ S, if openEdge r (k + 1) u v then 1 else 0 :=
                (Finset.sum_pair (f := fun u =>
                  ∑ v ∈ univ \ S, if openEdge r (k + 1) u v then (1 : ℕ) else 0) hac).symm
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => Nat.zero_le _)
      have hfwd_edge : ∀ i : Fin r, srcV r k ∈ subS i →
          ∃ j : Fin (r + 1), fwdNode r k j.castSucc ∈ S ∧ fwdNode r k j.succ ∉ S := by
        intro i hi
        have hmem : fwdNode r k ⟨i.val + 1, by omega⟩ ∈ S := by
          have h0 : ¬ (i.val + 1 = 0) := by omega
          have hle : i.val + 1 ≤ r := by omega
          have hsub_mem : OpenV.sub i (srcV r k) ∈ S := (Finset.mem_filter.mp hi).2
          simpa [fwdNode, h0, hle] using hsub_mem
        have hnot : fwdNode r k ⟨r + 1, by omega⟩ ∉ S := by
          have h0 : ¬ (r + 1 = 0) := by omega
          have hle : ¬ (r + 1 ≤ r) := by omega
          simpa [fwdNode, h0, hle] using ht_not
        exact exists_step_out_fin (fun j => fwdNode r k j ∈ S)
          ⟨i.val + 1, by omega⟩ ⟨r + 1, by omega⟩ (by dsimp; omega) hmem hnot
      have hbwd_edge : ∀ i : Fin r, dstV r k ∈ subS i →
          ∃ j : Fin (r + 1), bwdNode r k j.succ ∈ S ∧ bwdNode r k j.castSucc ∉ S := by
        intro i hi
        have hmem : bwdNode r k ⟨i.val + 1, by omega⟩ ∈ S := by
          have h0 : ¬ (i.val + 1 = 0) := by omega
          have hle : i.val + 1 ≤ r := by omega
          have hsub_mem : OpenV.sub i (dstV r k) ∈ S := (Finset.mem_filter.mp hi).2
          simpa [bwdNode, h0, hle] using hsub_mem
        have hnot : bwdNode r k ⟨0, by omega⟩ ∉ S := by
          simpa [bwdNode] using hs_not
        exact exists_step_back_fin (fun j => bwdNode r k j ∈ S)
          ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ (by simp) hmem hnot
      obtain ⟨i₀, hne₀⟩ := hex_nonempty
      by_cases hsrc_ex : ∃ i : Fin r, srcV r k ∈ subS i
      · rcases hsrc_ex with ⟨i₁, hi₁⟩
        obtain ⟨jf, hjf_in, hjf_out⟩ := hfwd_edge i₁ hi₁
        have hef : openEdge r (k + 1) (fwdNode r k jf.castSucc) (fwdNode r k jf.succ) :=
          openEdge_fwd (by omega) jf
        by_cases hdst_ex : ∃ j : Fin r, dstV r k ∈ subS j
        · rcases hdst_ex with ⟨i₂, hi₂⟩
          obtain ⟨jb, hjb_in, hjb_out⟩ := hbwd_edge i₂ hi₂
          have heb : openEdge r (k + 1) (bwdNode r k jb.succ) (bwdNode r k jb.castSucc) :=
            openEdge_bwd (by omega) jb
          have hne_fb : (fwdNode r k jf.castSucc, fwdNode r k jf.succ) ≠
              (bwdNode r k jb.succ, bwdNode r k jb.castSucc) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            have hjf := jf.isLt
            have hjb := jb.isLt
            simp only [fwdNode, bwdNode, Fin.val_castSucc, Fin.val_succ] at h1 h2
            split_ifs at h1 h2
            all_goals (
              first
              | contradiction
              | omega
              | (injection h1 with _ hi1 _
                 injection h2 with _ hi2 _
                 have hv1 := congrArg Fin.val hi1
                 have hv2 := congrArg Fin.val hi2
                 dsimp at hv1 hv2
                 omega))
          exact hpair_distinct _ _ _ _ hne_fb
            hjf_in (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjf_out⟩)
            hjb_in (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjb_out⟩) hef heb
        · push Not at hdst_ex
          have hd_out : dstV r k ∉ subS i₁ := hdst_ex i₁
          obtain ⟨p⟩ := openV_strongly_connected (by omega) k (srcV r k) (dstV r k)
          obtain ⟨a, ha, b, hb, hab⟩ := p.exists_cut_edge (subS i₁) hi₁ hd_out
          have hne_fi : (fwdNode r k jf.castSucc, fwdNode r k jf.succ) ≠
              (OpenV.sub i₁ a, OpenV.sub i₁ b) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            have hjf := jf.isLt
            simp only [fwdNode, Fin.val_castSucc, Fin.val_succ] at h1 h2
            split_ifs at h1 h2
            injection h1 with _ hi1 _
            injection h2 with _ hi2 _
            have hv1 := congrArg Fin.val hi1
            have hv2 := congrArg Fin.val hi2
            dsimp at hv1 hv2
            omega
          exact hpair_distinct _ _ _ _ hne_fi
            hjf_in (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjf_out⟩)
            (Finset.mem_filter.mp ha).2
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
              hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩)
            hef (by simp [openEdge, openEdgeB, hab])
      · push Not at hsrc_ex
        have hs_out : srcV r k ∉ subS i₀ := hsrc_ex i₀
        have hd_in : dstV r k ∈ subS i₀ := hcase1 i₀ hne₀ hs_out
        obtain ⟨jb, hjb_in, hjb_out⟩ := hbwd_edge i₀ hd_in
        have heb : openEdge r (k + 1) (bwdNode r k jb.succ) (bwdNode r k jb.castSucc) :=
          openEdge_bwd (by omega) jb
        obtain ⟨p⟩ := openV_strongly_connected (by omega) k (dstV r k) (srcV r k)
        obtain ⟨a, ha, b, hb, hab⟩ := p.exists_cut_edge (subS i₀) hd_in hs_out
        have hne_bi : (bwdNode r k jb.succ, bwdNode r k jb.castSucc) ≠
            (OpenV.sub i₀ a, OpenV.sub i₀ b) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          have hjb := jb.isLt
          simp only [bwdNode, Fin.val_castSucc, Fin.val_succ] at h1 h2
          split_ifs at h1 h2
          · omega
          · injection h1 with _ hi1 _
            injection h2 with _ hi2 _
            have hv1 := congrArg Fin.val hi1
            have hv2 := congrArg Fin.val hi2
            dsimp at hv1 hv2
            omega
        exact hpair_distinct _ _ _ _ hne_bi
          hjb_in (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjb_out⟩)
          (Finset.mem_filter.mp ha).2
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
            hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩)
          heb (by simp [openEdge, openEdgeB, hab])

private lemma closedV_cut_compl {r k : ℕ} (hr : 3 ≤ r) (S : Finset (ClosedV r k)) :
    (∑ u ∈ S, ∑ v ∈ univ \ S, if closedEdge r k u v then (1 : ℕ) else 0) =
      ∑ u ∈ univ \ S, ∑ v ∈ S, if closedEdge r k u v then 1 else 0 := by
  have h1 : (∑ u ∈ S, ∑ v : ClosedV r k, if closedEdge r k u v then (1 : ℕ) else 0) =
      (∑ u ∈ S, ∑ v ∈ S, if closedEdge r k u v then 1 else 0) +
      (∑ u ∈ S, ∑ v ∈ univ \ S, if closedEdge r k u v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have h2 : (∑ v ∈ S, ∑ u : ClosedV r k, if closedEdge r k u v then (1 : ℕ) else 0) =
      (∑ v ∈ S, ∑ u ∈ S, if closedEdge r k u v then 1 else 0) +
      (∑ v ∈ S, ∑ u ∈ univ \ S, if closedEdge r k u v then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hdeg_out : (∑ u ∈ S, ∑ v : ClosedV r k, if closedEdge r k u v then (1 : ℕ) else 0) =
      2 * S.card := by
    simp_rw [(closedV_degrees hr _).1, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg_in : (∑ v ∈ S, ∑ u : ClosedV r k, if closedEdge r k u v then (1 : ℕ) else 0) =
      2 * S.card := by
    simp_rw [(closedV_degrees hr _).2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hswap1 : (∑ v ∈ S, ∑ u ∈ S, if closedEdge r k u v then (1 : ℕ) else 0) =
      ∑ u ∈ S, ∑ v ∈ S, if closedEdge r k u v then 1 else 0 := Finset.sum_comm
  have hswap2 : (∑ v ∈ S, ∑ u ∈ univ \ S, if closedEdge r k u v then (1 : ℕ) else 0) =
      ∑ u ∈ univ \ S, ∑ v ∈ S, if closedEdge r k u v then 1 else 0 := Finset.sum_comm
  omega

private lemma closedV_two_cut_of_apex_not_mem {r k : ℕ} (hr : 3 ≤ r)
    (S : Finset (ClosedV r k)) (hne : S.Nonempty) (hroot : ClosedV.root ∉ S) :
    2 ≤ ∑ u ∈ S, ∑ v ∈ univ \ S, if closedEdge r k u v then (1 : ℕ) else 0 := by
  let S' : Finset (OpenV r (k + 1)) := Finset.univ.filter fun u => projClosed u ∈ S
  have hne' : S'.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    cases x with
    | root => exact absurd hx hroot
    | sub i v => exact ⟨.sub i v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hs' : OpenV.s ∉ S' := fun h => hroot (Finset.mem_filter.mp h).2
  have ht' : OpenV.t ∉ S' := fun h => hroot (Finset.mem_filter.mp h).2
  have hcut := openV_two_cut hr (k + 1) S' hne' hs' ht'
  have h01 : ∀ (i : Fin r), ¬ (i.val = 0 ∧ i.val + 1 = r) := fun i h => by omega
  have heq : (∑ u ∈ S', ∑ v ∈ univ \ S', if openEdge r (k + 1) u v then (1 : ℕ) else 0) =
      ∑ u ∈ S, ∑ v ∈ univ \ S, if closedEdge r k u v then 1 else 0 := by
    rw [sum_cut_eq_univ S', sum_cut_eq_univ S, sum_openV_succ, sum_closedV]
    simp only [hs', ht', hroot, false_and, ↓reduceIte, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
    rw [sum_openV_succ, sum_closedV]
    have hmem_iff : OpenV.sub i u ∈ S' ↔ ClosedV.sub i u ∈ S := by
      dsimp only [S']; rw [Finset.mem_filter]; simp [projClosed]
    have hst : (if OpenV.sub i u ∈ S' ∧ OpenV.s ∉ S' then
          if openEdge r (k + 1) (.sub i u) .s then (1 : ℕ) else 0 else 0) +
        (if OpenV.sub i u ∈ S' ∧ OpenV.t ∉ S' then
          if openEdge r (k + 1) (.sub i u) .t then 1 else 0 else 0) =
        if ClosedV.sub i u ∈ S ∧ ClosedV.root ∉ S then
          if closedEdge r k (.sub i u) .root then 1 else 0 else 0 := by
      simp only [hmem_iff, hs', ht', hroot, not_false_eq_true, and_true, closedEdge, closedEdgeB,
        openEdge, openEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hm : ClosedV.sub i u ∈ S
      · simp only [hm, ↓reduceIte]
        by_cases h1 : i.val + 1 = r ∧ u = srcV r k
        · have hi0 : i.val ≠ 0 := by omega
          simp [h1, hi0]
        · simp [h1]
      · simp [hm]
    have hrest : (∑ j : Fin r, ∑ v : OpenV r k,
          if OpenV.sub i u ∈ S' ∧ OpenV.sub j v ∉ S'
          then if openEdge r (k + 1) (.sub i u) (.sub j v) then (1 : ℕ) else 0 else 0) =
        ∑ j : Fin r, ∑ v : OpenV r k,
          if ClosedV.sub i u ∈ S ∧ ClosedV.sub j v ∉ S
          then if closedEdge r k (.sub i u) (.sub j v) then 1 else 0 else 0 := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
      have hm2 : OpenV.sub j v ∉ S' ↔ ClosedV.sub j v ∉ S := by
        dsimp only [S']; rw [Finset.mem_filter]; simp [projClosed]
      simp only [hmem_iff, hm2]
      rfl
    rw [hst, hrest]
  omega

private lemma closedV_two_cut {r k : ℕ} (hr : 3 ≤ r) (S : Finset (ClosedV r k))
    (hne : S.Nonempty) (hproper : S ≠ univ) :
    2 ≤ ∑ u ∈ S, ∑ v ∈ univ \ S, if closedEdge r k u v then (1 : ℕ) else 0 := by
  by_cases hroot : ClosedV.root ∉ S
  · exact closedV_two_cut_of_apex_not_mem hr S hne hroot
  · push Not at hroot
    have hcompl_ne : (univ \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hproper (Finset.Subset.antisymm (Finset.subset_univ S) hempty)
    have hroot_compl : ClosedV.root ∉ univ \ S := by simp [hroot]
    have hcut := closedV_two_cut_of_apex_not_mem hr (univ \ S) hcompl_ne hroot_compl
    have hsdiff : univ \ (univ \ S) = S := by
      ext x; simp
    rw [hsdiff] at hcut
    rw [closedV_cut_compl hr S]
    exact hcut

private def OpenFlow (r k : ℕ) (m : OpenV r k → OpenV r k → ℕ) (d : ℤ) : Prop :=
  (∀ u v, ¬ openEdge r k u v → m u v = 0) ∧
  (∀ v, v ≠ srcV r k → v ≠ dstV r k →
    (∑ w : OpenV r k, m v w) = ∑ u : OpenV r k, m u v) ∧
  ((∑ w : OpenV r k, (m (srcV r k) w : ℤ)) - (∑ u : OpenV r k, (m u (srcV r k) : ℤ)) = d) ∧
  (∀ S : Finset (OpenV r k), S.Nonempty → srcV r k ∉ S → dstV r k ∉ S →
    1 ≤ ∑ u ∈ S, ∑ v ∈ univ \ S, m u v)

private def openFlowCost (r k : ℕ) (m : OpenV r k → OpenV r k → ℕ) : ℕ :=
  ∑ u : OpenV r k, ∑ v : OpenV r k, m u v * openWeight r k u v

private lemma diff_le_excess_zero (x y : ℕ) :
    (if x ≠ y then (1 : ℕ) else 0) ≤
      (x - 1) + (y - 1) + (if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) := by
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
    by_cases hx : x = 0
    · simp only [hx, ↓reduceIte]; omega
    · by_cases hy : y = 0
      · simp only [hy, ↓reduceIte]; omega
      · omega

private lemma diff_le_sum_nat (x y : ℕ) : (if x ≠ y then (1 : ℕ) else 0) ≤ x + y := by
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ne_eq, not_false_eq_true, ↓reduceIte]
    omega

private lemma telescoping_1d {r : ℕ} (hr : 3 ≤ r) (f b : Fin (r + 1) → ℕ) (d : ℤ)
    (hdiff : ∀ j, (f j : ℤ) - (b j : ℤ) = d)
    (hzero : ∀ j₁ j₂ : Fin (r + 1), j₁.val < j₂.val →
      1 ≤ f j₂ + b j₁) :
    (if d = 0 ∨ 2 ≤ Int.natAbs d then 2 * r - 2 else r + 1) +
      (∑ i : Fin r, if f i.castSucc ≠ f i.succ then 1 else 0) ≤
      ∑ j : Fin (r + 1), (f j + b j) := by
  have hsum_pair : ∀ g : Fin (r + 1) → ℕ,
      ∑ i : Fin r, (g i.castSucc + g i.succ) ≤ 2 * ∑ j : Fin (r + 1), g j := by
    intro g
    rw [Finset.sum_add_distrib]
    have h1 : ∑ i : Fin r, g i.castSucc ≤ ∑ j : Fin (r + 1), g j := by
      rw [Fin.sum_univ_castSucc]
      exact Nat.le_add_right _ _
    have h2 : ∑ i : Fin r, g i.succ ≤ ∑ j : Fin (r + 1), g j := by
      rw [Fin.sum_univ_succ]
      exact Nat.le_add_left _ _
    omega
  by_cases hd0 : d = 0
  · subst hd0
    have hfb : ∀ j, f j = b j := fun j => by have := hdiff j; omega
    have hle_step : ∑ i : Fin r, (if f i.castSucc ≠ f i.succ then (1 : ℕ) else 0) ≤
        2 * ∑ j : Fin (r + 1), ((f j - 1) + (if f j = 0 then 1 else 0)) := by
      calc ∑ i : Fin r, (if f i.castSucc ≠ f i.succ then (1 : ℕ) else 0)
          ≤ ∑ i : Fin r, (((f i.castSucc - 1) + (if f i.castSucc = 0 then 1 else 0)) +
              ((f i.succ - 1) + (if f i.succ = 0 then 1 else 0))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := diff_le_excess_zero (f i.castSucc) (f i.succ)
            omega
        _ ≤ 2 * ∑ j : Fin (r + 1), ((f j - 1) + (if f j = 0 then 1 else 0)) :=
            hsum_pair fun j => (f j - 1) + (if f j = 0 then 1 else 0)
    have hcard_zero : (∑ j : Fin (r + 1), if f j = 0 then (1 : ℕ) else 0) ≤ 1 := by
      have hcard : (Finset.univ.filter fun j : Fin (r + 1) => f j = 0).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
        have h1 : f j₁ = 0 := (Finset.mem_filter.mp hj₁).2
        have h2 : f j₂ = 0 := (Finset.mem_filter.mp hj₂).2
        by_contra hne
        rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
        · have hz := hzero j₁ j₂ hlt
          rw [h2, ← hfb j₁, h1] at hz
          omega
        · have hz := hzero j₂ j₁ hgt
          rw [h1, ← hfb j₂, h2] at hz
          omega
      simpa only [Finset.sum_boole, Nat.cast_id] using hcard
    have hident : ∀ j : Fin (r + 1),
        f j + b j + 2 * (if f j = 0 then 1 else 0) = 2 * (f j - 1) + 2 := by
      intro j
      rw [← hfb j]
      by_cases hj : f j = 0
      · simp [hj]
      · simp [hj]; omega
    have hsum_id : (∑ j : Fin (r + 1), (f j + b j)) +
        2 * (∑ j : Fin (r + 1), if f j = 0 then 1 else 0) =
        2 * (∑ j : Fin (r + 1), (f j - 1)) + 2 * (r + 1) := by
      have h := Finset.sum_congr rfl fun j (_ : j ∈ (univ : Finset (Fin (r + 1)))) => hident j
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul] at h
      rw [Finset.sum_add_distrib]
      omega
    simp only [true_or, ↓reduceIte]
    rw [Finset.sum_add_distrib] at hle_step
    omega
  · by_cases hd1 : Int.natAbs d = 1
    · have hcond : ¬ (d = 0 ∨ 2 ≤ Int.natAbs d) := by omega
      simp only [hcond, ↓reduceIte]
      rcases Int.natAbs_eq d with hpos | hneg
      · have hd_eq : d = 1 := by omega
        have hfb : ∀ j, f j = b j + 1 := fun j => by have := hdiff j; omega
        have hle_step : ∑ i : Fin r, (if f i.castSucc ≠ f i.succ then (1 : ℕ) else 0) ≤
            2 * ∑ j : Fin (r + 1), b j := by
          calc ∑ i : Fin r, (if f i.castSucc ≠ f i.succ then (1 : ℕ) else 0)
              = ∑ i : Fin r, (if b i.castSucc ≠ b i.succ then 1 else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [hfb]
            _ ≤ ∑ i : Fin r, (b i.castSucc + b i.succ) :=
                Finset.sum_le_sum fun i _ => diff_le_sum_nat _ _
            _ ≤ 2 * ∑ j : Fin (r + 1), b j := hsum_pair b
        have htot : ∑ j : Fin (r + 1), (f j + b j) = (r + 1) + 2 * ∑ j : Fin (r + 1), b j := by
          have h : ∀ j, f j + b j = 1 + 2 * b j := fun j => by have := hfb j; omega
          simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one]
        omega
      · have hd_eq : d = -1 := by omega
        have hfb : ∀ j, b j = f j + 1 := fun j => by have := hdiff j; omega
        have hle_step : ∑ i : Fin r, (if f i.castSucc ≠ f i.succ then (1 : ℕ) else 0) ≤
            2 * ∑ j : Fin (r + 1), f j := by
          calc ∑ i : Fin r, (if f i.castSucc ≠ f i.succ then (1 : ℕ) else 0)
              ≤ ∑ i : Fin r, (f i.castSucc + f i.succ) :=
                Finset.sum_le_sum fun i _ => diff_le_sum_nat _ _
            _ ≤ 2 * ∑ j : Fin (r + 1), f j := hsum_pair f
        have htot : ∑ j : Fin (r + 1), (f j + b j) = (r + 1) + 2 * ∑ j : Fin (r + 1), f j := by
          have h : ∀ j, f j + b j = 1 + 2 * f j := fun j => by have := hfb j; omega
          simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one]
        omega
    · have hd2 : 2 ≤ Int.natAbs d := by
        have hne0 : Int.natAbs d ≠ 0 := Int.natAbs_ne_zero.mpr hd0
        omega
      simp only [hd2, or_true, ↓reduceIte]
      by_cases hsign : 0 ≤ d
      · have hfb : ∀ j, f j = b j + Int.natAbs d := fun j => by
          have := hdiff j
          have habs : (Int.natAbs d : ℤ) = d := Int.natAbs_of_nonneg hsign
          omega
        have hle_step : ∑ i : Fin r, (if f i.castSucc ≠ f i.succ then (1 : ℕ) else 0) ≤
            2 * ∑ j : Fin (r + 1), b j := by
          calc ∑ i : Fin r, (if f i.castSucc ≠ f i.succ then (1 : ℕ) else 0)
              = ∑ i : Fin r, (if b i.castSucc ≠ b i.succ then 1 else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [hfb]
            _ ≤ ∑ i : Fin r, (b i.castSucc + b i.succ) :=
                Finset.sum_le_sum fun i _ => diff_le_sum_nat _ _
            _ ≤ 2 * ∑ j : Fin (r + 1), b j := hsum_pair b
        have htot : 2 * (r + 1) + 2 * ∑ j : Fin (r + 1), b j ≤
            ∑ j : Fin (r + 1), (f j + b j) := by
          calc 2 * (r + 1) + 2 * ∑ j : Fin (r + 1), b j
              = ∑ j : Fin (r + 1), (2 + 2 * b j) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul, mul_comm (r + 1) 2]
            _ ≤ ∑ j : Fin (r + 1), (f j + b j) :=
                Finset.sum_le_sum fun j _ => by have := hfb j; omega
        omega
      · have hfb : ∀ j, b j = f j + Int.natAbs d := fun j => by
          have := hdiff j
          have habs : (Int.natAbs d : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (by omega)
          omega
        have hle_step : ∑ i : Fin r, (if f i.castSucc ≠ f i.succ then (1 : ℕ) else 0) ≤
            2 * ∑ j : Fin (r + 1), f j := by
          calc ∑ i : Fin r, (if f i.castSucc ≠ f i.succ then (1 : ℕ) else 0)
              ≤ ∑ i : Fin r, (f i.castSucc + f i.succ) :=
                Finset.sum_le_sum fun i _ => diff_le_sum_nat _ _
            _ ≤ 2 * ∑ j : Fin (r + 1), f j := hsum_pair f
        have htot : 2 * (r + 1) + 2 * ∑ j : Fin (r + 1), f j ≤
            ∑ j : Fin (r + 1), (f j + b j) := by
          calc 2 * (r + 1) + 2 * ∑ j : Fin (r + 1), f j
              = ∑ j : Fin (r + 1), (2 + 2 * f j) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul, mul_comm (r + 1) 2]
            _ ≤ ∑ j : Fin (r + 1), (f j + b j) :=
                Finset.sum_le_sum fun j _ => by have := hfb j; omega
        omega

private def cgkA (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => ((k + 1) * (2 * r - 2) + 2) * r ^ k

private def cgkB (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => r + 1
  | k + 2 => ((k + 1) * (2 * r - 2) + r + 3) * r ^ (k + 1)

private lemma cgkA_sub_cgkB_le {r : ℕ} (hr : 3 ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    cgkB r k ≤ cgkA r k ∧ cgkA r k - cgkB r k ≤ r ^ k := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      simp only [cgkA, cgkB, zero_add, pow_zero, mul_one, one_mul, pow_one]
      omega
    | succ n =>
      simp only [cgkA, cgkB]
      have h1 : (n + 1) * (2 * r - 2) + r + 3 ≤ (n + 2) * (2 * r - 2) + 2 := by
        have : (n + 2) * (2 * r - 2) = (n + 1) * (2 * r - 2) + (2 * r - 2) := by ring
        omega
      have h2 : ((n + 2) * (2 * r - 2) + 2) - ((n + 1) * (2 * r - 2) + r + 3) ≤ r := by
        have : (n + 2) * (2 * r - 2) = (n + 1) * (2 * r - 2) + (2 * r - 2) := by ring
        omega
      constructor
      · exact Nat.mul_le_mul_right _ h1
      · rw [← Nat.sub_mul]
        calc (((n + 2) * (2 * r - 2) + 2) - ((n + 1) * (2 * r - 2) + r + 3)) * r ^ (n + 1)
            ≤ r * r ^ (n + 1) := Nat.mul_le_mul_right _ h2
          _ = r ^ (n + 2) := by ring

private lemma openFlow_decompose {r k : ℕ} (hr : 3 ≤ r)
    (m : OpenV r (k + 1) → OpenV r (k + 1) → ℕ) (d : ℤ)
    (hm : OpenFlow r (k + 1) m d) :
    let f : Fin (r + 1) → ℕ := fun j => m (fwdNode r k j.castSucc) (fwdNode r k j.succ)
    let b : Fin (r + 1) → ℕ := fun j => m (bwdNode r k j.succ) (bwdNode r k j.castSucc)
    (∀ j, (f j : ℤ) - (b j : ℤ) = d) ∧
    (∀ j₁ j₂ : Fin (r + 1), j₁.val < j₂.val → 1 ≤ f j₂ + b j₁) ∧
    (1 ≤ k → ∀ i : Fin r, OpenFlow r k (fun u v => m (.sub i u) (.sub i v))
      ((f i.castSucc : ℤ) - (f i.succ : ℤ))) ∧
    openFlowCost r (k + 1) m =
      (∑ i : Fin r, openFlowCost r k (fun u v => m (.sub i u) (.sub i v))) +
        r ^ k * ∑ j : Fin (r + 1), (f j + b j) := by
  rcases hm with ⟨hsupp, hcons, hnet, hcut⟩
  intro f b
  have hsub_out_s : ∀ (i : Fin r) (u : OpenV r k),
      m (.sub i u) .s = if i.val = 0 ∧ u = dstV r k then b ⟨0, by omega⟩ else 0 := by
    intro i u
    by_cases h : i.val = 0 ∧ u = dstV r k
    · rcases h with ⟨hi, rfl⟩
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      simp only [hi0, and_self, ↓reduceIte, b, bwdNode, Fin.val_succ,
        Fin.val_castSucc]
      have h1 : (0 : ℕ) + 1 ≤ r := by omega
      simp [h1]
    · simp only [h, ↓reduceIte]
      exact hsupp _ _ (by simp [openEdgeB, openEdge, h])
  have hsub_out_t : ∀ (i : Fin r) (u : OpenV r k),
      m (.sub i u) .t = if i.val + 1 = r ∧ u = srcV r k then f ⟨r, by omega⟩ else 0 := by
    intro i u
    by_cases h : i.val + 1 = r ∧ u = srcV r k
    · rcases h with ⟨hi, rfl⟩
      have hir : i = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hir, show r - 1 + 1 = r by omega, and_self, ↓reduceIte, f, fwdNode,
        Fin.val_succ, Fin.val_castSucc]
      have h0 : ¬ (r = 0) := by omega
      have hle : ¬ (r + 1 ≤ r) := by omega
      have h0' : ¬ (r + 1 = 0) := by omega
      simp [h0, hle]
    · simp only [h, ↓reduceIte]
      exact hsupp _ _ (by simp [openEdgeB, openEdge, h])
  have hs_out_sub : ∀ (i : Fin r) (v : OpenV r k),
      m .s (.sub i v) = if i.val = 0 ∧ v = srcV r k then f ⟨0, by omega⟩ else 0 := by
    intro i v
    by_cases h : i.val = 0 ∧ v = srcV r k
    · rcases h with ⟨hi, rfl⟩
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      simp only [hi0, and_self, ↓reduceIte, f, fwdNode, Fin.val_succ,
        Fin.val_castSucc]
      have h1 : (0 : ℕ) + 1 ≤ r := by omega
      simp [h1]
    · simp only [h, ↓reduceIte]
      exact hsupp _ _ (by simp [openEdgeB, openEdge, h])
  have ht_out_sub : ∀ (i : Fin r) (v : OpenV r k),
      m .t (.sub i v) = if i.val + 1 = r ∧ v = dstV r k then b ⟨r, by omega⟩ else 0 := by
    intro i v
    by_cases h : i.val + 1 = r ∧ v = dstV r k
    · rcases h with ⟨hi, rfl⟩
      have hir : i = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hir, show r - 1 + 1 = r by omega, and_self, ↓reduceIte, b, bwdNode,
        Fin.val_succ, Fin.val_castSucc]
      have h0 : ¬ (r = 0) := by omega
      have hle : ¬ (r + 1 ≤ r) := by omega
      have h0' : ¬ (r + 1 = 0) := by omega
      simp [h0, hle]
    · simp only [h, ↓reduceIte]
      exact hsupp _ _ (by simp [openEdgeB, openEdge, h])
  have hsub_sub_fwd : ∀ (i j : Fin r) (u v : OpenV r k),
      i.val + 1 = j.val → u = srcV r k → v = srcV r k →
      m (.sub i u) (.sub j v) = f i.succ := by
    intro i j u v hij rfl rfl
    have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij.symm
    rw [hj]
    simp only [f, fwdNode, Fin.val_castSucc, Fin.val_succ]
    have h1 : ¬ (i.val + 1 = 0) := by omega
    have h2 : i.val + 1 ≤ r := by omega
    have h3 : ¬ (i.val + 1 + 1 = 0) := by omega
    have h4 : i.val + 1 + 1 ≤ r := by omega
    simp [h2, h4]
  have hsub_sub_bwd : ∀ (i j : Fin r) (u v : OpenV r k),
      j.val + 1 = i.val → u = dstV r k → v = dstV r k →
      m (.sub i u) (.sub j v) = b i.castSucc := by
    intro i j u v hji rfl rfl
    have hj : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj]
    simp only [b, bwdNode, Fin.val_castSucc, Fin.val_succ]
    have h1 : ¬ (i.val + 1 = 0) := by omega
    have h2 : i.val + 1 ≤ r := by omega
    have h3 : ¬ (i.val = 0) := by omega
    have h4 : i.val ≤ r := by omega
    simp [h2, h3, h4]
  have hf0_eq : (∑ w : OpenV r (k + 1), m .s w) = f ⟨0, by omega⟩ := by
    rw [sum_openV_succ]
    have hss : m .s .s = 0 := hsupp _ _ (by simp [openEdgeB, openEdge])
    have hst : m .s .t = 0 := hsupp _ _ (by simp [openEdgeB, openEdge])
    rw [hss, hst, zero_add, zero_add]
    simp_rw [hs_out_sub]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
    · rw [Finset.sum_eq_single (srcV r k)]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun v _ => ?_
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hb0_eq : (∑ u : OpenV r (k + 1), m u .s) = b ⟨0, by omega⟩ := by
    rw [sum_openV_succ]
    have hss : m .s .s = 0 := hsupp _ _ (by simp [openEdgeB, openEdge])
    have hts : m .t .s = 0 := hsupp _ _ (by simp [openEdgeB, openEdge])
    rw [hss, hts, zero_add, zero_add]
    simp_rw [hsub_out_s]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin r)]
    · rw [Finset.sum_eq_single (dstV r k)]
      · simp
      · intro v _ hv; simp [hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun v _ => ?_
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hout_sub_eq : ∀ (i : Fin r) (u : OpenV r k),
      (∑ w : OpenV r (k + 1), m (.sub i u) w) =
        (∑ v : OpenV r k, m (.sub i u) (.sub i v)) +
        (if u = srcV r k then f i.succ else 0) +
        (if u = dstV r k then b i.castSucc else 0) := by
    intro i u
    rw [sum_openV_succ]
    have hsplit : ∀ (j : Fin r) (v : OpenV r k),
        m (.sub i u) (.sub j v) =
          (if i = j then m (.sub i u) (.sub i v) else 0) +
          (if i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k then f i.succ else 0) +
          (if j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k then b i.castSucc else 0) := by
      intro j v
      by_cases hij : i = j
      · subst hij
        have h1 : ¬ (i.val + 1 = i.val) := by omega
        simp
      · by_cases h1 : i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k
        · rcases h1 with ⟨h1a, rfl, rfl⟩
          have h2 : ¬ (j.val + 1 = i.val) := by omega
          simp only [hij, h1a, h2, and_self, false_and, ↓reduceIte, zero_add, add_zero]
          exact hsub_sub_fwd i j (srcV r k) (srcV r k) h1a rfl rfl
        · by_cases h2 : j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k
          · rcases h2 with ⟨h2a, rfl, rfl⟩
            have h1' : ¬ (i.val + 1 = j.val) := by omega
            simp only [hij, h1', h2a, and_self, false_and, ↓reduceIte, zero_add]
            exact hsub_sub_bwd i j (dstV r k) (dstV r k) h2a rfl rfl
          · simp only [hij, h1, h2, ↓reduceIte, zero_add]
            exact hsupp _ _ (by
              simp only [openEdge, openEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                decide_eq_true_eq, and_assoc]
              simp [hij, h1, h2])
    have hsplit_sum : ∑ j : Fin r, ∑ v : OpenV r k, m (.sub i u) (.sub j v) =
        (∑ j : Fin r, ∑ v : OpenV r k, if i = j then m (.sub i u) (.sub i v) else 0) +
        (∑ j : Fin r, ∑ v : OpenV r k,
          if i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k then f i.succ else 0) +
        (∑ j : Fin r, ∑ v : OpenV r k,
          if j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k then b i.castSucc else 0) := by
      calc ∑ j : Fin r, ∑ v : OpenV r k, m (.sub i u) (.sub j v)
          = ∑ j : Fin r, ∑ v : OpenV r k,
              ((if i = j then m (.sub i u) (.sub i v) else 0) +
               (if i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k then f i.succ else 0) +
               (if j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k then b i.castSucc else 0)) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => hsplit j v
        _ = _ := by simp only [Finset.sum_add_distrib]
    rw [hsplit_sum]
    have hA : ∑ j : Fin r, ∑ v : OpenV r k, (if i = j then m (.sub i u) (.sub i v) else 0) =
        ∑ v : OpenV r k, m (.sub i u) (.sub i v) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : m (.sub i u) .t +
        ∑ j : Fin r, ∑ v : OpenV r k,
          (if i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k then f i.succ else 0) =
        if u = srcV r k then f i.succ else 0 := by
      rw [hsub_out_t]
      by_cases hu : u = srcV r k
      · subst hu
        by_cases hlast : i.val + 1 = r
        · have h0 : ∑ j : Fin r, ∑ v : OpenV r k,
              (if i.val + 1 = j.val ∧ srcV r k = srcV r k ∧ v = srcV r k
               then f i.succ else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
            have : i.val + 1 ≠ j.val := by omega
            simp [this]
          have hieq : i.succ = ⟨r, by omega⟩ := Fin.ext hlast
          rw [h0]
          simp [hlast, hieq]
        · have hsum : ∑ j : Fin r, ∑ v : OpenV r k,
              (if i.val + 1 = j.val ∧ srcV r k = srcV r k ∧ v = srcV r k
               then f i.succ else 0) = f i.succ := by
            rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin r)]
            · rw [Finset.sum_eq_single (srcV r k)]
              · simp
              · intro v _ hv; simp [hv]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro j _ hj
              refine Finset.sum_eq_zero fun v _ => ?_
              have : i.val + 1 ≠ j.val := fun h => hj (Fin.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum]
          simp [hlast]
      · simp [hu]
    have hC : m (.sub i u) .s +
        ∑ j : Fin r, ∑ v : OpenV r k,
          (if j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k then b i.castSucc else 0) =
        if u = dstV r k then b i.castSucc else 0 := by
      rw [hsub_out_s]
      by_cases hu : u = dstV r k
      · subst hu
        by_cases hfirst : i.val = 0
        · have h0 : ∑ j : Fin r, ∑ v : OpenV r k,
              (if j.val + 1 = i.val ∧ dstV r k = dstV r k ∧ v = dstV r k
               then b i.castSucc else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
            have : j.val + 1 ≠ i.val := by omega
            simp [this]
          have hieq : i.castSucc = ⟨0, by omega⟩ := Fin.ext hfirst
          rw [h0]
          simp [hfirst, hieq]
        · have hsum : ∑ j : Fin r, ∑ v : OpenV r k,
              (if j.val + 1 = i.val ∧ dstV r k = dstV r k ∧ v = dstV r k
               then b i.castSucc else 0) = b i.castSucc := by
            rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin r)]
            · rw [Finset.sum_eq_single (dstV r k)]
              · simp [show i.val - 1 + 1 = i.val by omega]
              · intro v _ hv; simp [hv]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro j _ hj
              refine Finset.sum_eq_zero fun v _ => ?_
              have : j.val + 1 ≠ i.val := fun h => hj (Fin.ext (by dsimp; omega))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum]
          simp [hfirst]
      · simp [hu]
    omega
  have hin_sub_eq : ∀ (i : Fin r) (u : OpenV r k),
      (∑ w : OpenV r (k + 1), m w (.sub i u)) =
        (∑ v : OpenV r k, m (.sub i v) (.sub i u)) +
        (if u = srcV r k then f i.castSucc else 0) +
        (if u = dstV r k then b i.succ else 0) := by
    intro i u
    rw [sum_openV_succ]
    have hsplit : ∀ (j : Fin r) (v : OpenV r k),
        m (.sub j v) (.sub i u) =
          (if j = i then m (.sub i v) (.sub i u) else 0) +
          (if j.val + 1 = i.val ∧ v = srcV r k ∧ u = srcV r k then f i.castSucc else 0) +
          (if i.val + 1 = j.val ∧ v = dstV r k ∧ u = dstV r k then b i.succ else 0) := by
      intro j v
      by_cases hji : j = i
      · subst hji
        have h1 : ¬ (j.val + 1 = j.val) := by omega
        simp
      · by_cases h1 : j.val + 1 = i.val ∧ v = srcV r k ∧ u = srcV r k
        · rcases h1 with ⟨h1a, rfl, rfl⟩
          have h2 : ¬ (i.val + 1 = j.val) := by omega
          have hjeq : j.succ = i.castSucc := Fin.ext h1a
          simp only [hji, h1a, h2, and_self, false_and, ↓reduceIte, zero_add, add_zero]
          rw [← hjeq]
          exact hsub_sub_fwd j i (srcV r k) (srcV r k) h1a rfl rfl
        · by_cases h2 : i.val + 1 = j.val ∧ v = dstV r k ∧ u = dstV r k
          · rcases h2 with ⟨h2a, rfl, rfl⟩
            have h1' : ¬ (j.val + 1 = i.val) := by omega
            have hjeq : j.castSucc = i.succ := Fin.ext h2a.symm
            simp only [hji, h1', h2a, and_self, false_and, ↓reduceIte, zero_add]
            rw [← hjeq]
            exact hsub_sub_bwd j i (dstV r k) (dstV r k) h2a rfl rfl
          · simp only [hji, h1, h2, ↓reduceIte, zero_add]
            exact hsupp _ _ (by
              simp only [openEdge, openEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                decide_eq_true_eq, and_assoc]
              simp [hji, h1, h2])
    have hsplit_sum : ∑ j : Fin r, ∑ v : OpenV r k, m (.sub j v) (.sub i u) =
        (∑ j : Fin r, ∑ v : OpenV r k, if j = i then m (.sub i v) (.sub i u) else 0) +
        (∑ j : Fin r, ∑ v : OpenV r k,
          if j.val + 1 = i.val ∧ v = srcV r k ∧ u = srcV r k then f i.castSucc else 0) +
        (∑ j : Fin r, ∑ v : OpenV r k,
          if i.val + 1 = j.val ∧ v = dstV r k ∧ u = dstV r k then b i.succ else 0) := by
      calc ∑ j : Fin r, ∑ v : OpenV r k, m (.sub j v) (.sub i u)
          = ∑ j : Fin r, ∑ v : OpenV r k,
              ((if j = i then m (.sub i v) (.sub i u) else 0) +
               (if j.val + 1 = i.val ∧ v = srcV r k ∧ u = srcV r k then f i.castSucc else 0) +
               (if i.val + 1 = j.val ∧ v = dstV r k ∧ u = dstV r k then b i.succ else 0)) :=
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => hsplit j v
        _ = _ := by simp only [Finset.sum_add_distrib]
    rw [hsplit_sum]
    have hA : ∑ j : Fin r, ∑ v : OpenV r k, (if j = i then m (.sub i v) (.sub i u) else 0) =
        ∑ v : OpenV r k, m (.sub i v) (.sub i u) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hB : m .s (.sub i u) +
        ∑ j : Fin r, ∑ v : OpenV r k,
          (if j.val + 1 = i.val ∧ v = srcV r k ∧ u = srcV r k then f i.castSucc else 0) =
        if u = srcV r k then f i.castSucc else 0 := by
      rw [hs_out_sub]
      by_cases hu : u = srcV r k
      · subst hu
        by_cases hfirst : i.val = 0
        · have h0 : ∑ j : Fin r, ∑ v : OpenV r k,
              (if j.val + 1 = i.val ∧ v = srcV r k ∧ srcV r k = srcV r k
               then f i.castSucc else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
            have : j.val + 1 ≠ i.val := by omega
            simp [this]
          have hieq : i.castSucc = ⟨0, by omega⟩ := Fin.ext hfirst
          rw [h0]
          simp [hfirst, hieq]
        · have hsum : ∑ j : Fin r, ∑ v : OpenV r k,
              (if j.val + 1 = i.val ∧ v = srcV r k ∧ srcV r k = srcV r k
               then f i.castSucc else 0) = f i.castSucc := by
            rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin r)]
            · rw [Finset.sum_eq_single (srcV r k)]
              · simp [show i.val - 1 + 1 = i.val by omega]
              · intro v _ hv; simp [hv]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro j _ hj
              refine Finset.sum_eq_zero fun v _ => ?_
              have : j.val + 1 ≠ i.val := fun h => hj (Fin.ext (by dsimp; omega))
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum]
          simp [hfirst]
      · simp [hu]
    have hC : m .t (.sub i u) +
        ∑ j : Fin r, ∑ v : OpenV r k,
          (if i.val + 1 = j.val ∧ v = dstV r k ∧ u = dstV r k then b i.succ else 0) =
        if u = dstV r k then b i.succ else 0 := by
      rw [ht_out_sub]
      by_cases hu : u = dstV r k
      · subst hu
        by_cases hlast : i.val + 1 = r
        · have h0 : ∑ j : Fin r, ∑ v : OpenV r k,
              (if i.val + 1 = j.val ∧ v = dstV r k ∧ dstV r k = dstV r k
               then b i.succ else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
            have : i.val + 1 ≠ j.val := by omega
            simp [this]
          have hieq : i.succ = ⟨r, by omega⟩ := Fin.ext hlast
          rw [h0]
          simp [hlast, hieq]
        · have hsum : ∑ j : Fin r, ∑ v : OpenV r k,
              (if i.val + 1 = j.val ∧ v = dstV r k ∧ dstV r k = dstV r k
               then b i.succ else 0) = b i.succ := by
            rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin r)]
            · rw [Finset.sum_eq_single (dstV r k)]
              · simp
              · intro v _ hv; simp [hv]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro j _ hj
              refine Finset.sum_eq_zero fun v _ => ?_
              have : i.val + 1 ≠ j.val := fun h => hj (Fin.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum]
          simp [hlast]
      · simp [hu]
    omega
  have hstep_diff : ∀ i : Fin r,
      (f i.succ : ℤ) - (b i.succ : ℤ) = (f i.castSucc : ℤ) - (b i.castSucc : ℤ) := by
    intro i
    have hsum_eq : (∑ u : OpenV r k, ∑ w : OpenV r (k + 1), m (.sub i u) w) =
        ∑ u : OpenV r k, ∑ w : OpenV r (k + 1), m w (.sub i u) :=
      Finset.sum_congr rfl fun u _ => hcons (.sub i u) (by simp [srcV]) (by simp [dstV])
    simp_rw [hout_sub_eq, hin_sub_eq, Finset.sum_add_distrib] at hsum_eq
    have hswap : (∑ u : OpenV r k, ∑ v : OpenV r k, m (.sub i u) (.sub i v)) =
        ∑ u : OpenV r k, ∑ v : OpenV r k, m (.sub i v) (.sub i u) := Finset.sum_comm
    have h1 : (∑ u : OpenV r k, if u = srcV r k then f i.succ else 0) = f i.succ := by simp
    have h2 : (∑ u : OpenV r k, if u = dstV r k then b i.castSucc else 0) = b i.castSucc := by simp
    have h3 : (∑ u : OpenV r k, if u = srcV r k then f i.castSucc else 0) = f i.castSucc := by simp
    have h4 : (∑ u : OpenV r k, if u = dstV r k then b i.succ else 0) = b i.succ := by simp
    rw [hswap, h1, h2, h3, h4] at hsum_eq
    omega
  have hdiff_all : ∀ j : Fin (r + 1), (f j : ℤ) - (b j : ℤ) = d := by
    intro j
    rcases j with ⟨jv, hjv⟩
    induction jv with
    | zero =>
      simp only [srcV] at hnet
      have h1 : (∑ w : OpenV r (k + 1), (m .s w : ℤ)) = (f ⟨0, by omega⟩ : ℤ) := by
        exact_mod_cast hf0_eq
      have h2 : (∑ u : OpenV r (k + 1), (m u .s : ℤ)) = (b ⟨0, by omega⟩ : ℤ) := by
        exact_mod_cast hb0_eq
      omega
    | succ m ih =>
      have hprev := ih (by omega)
      have hst := hstep_diff ⟨m, by omega⟩
      exact hst.trans hprev
  have hzero_all : ∀ j₁ j₂ : Fin (r + 1), j₁.val < j₂.val → 1 ≤ f j₂ + b j₁ := by
    intro j₁ j₂ hlt
    let inRng : OpenV r (k + 1) → Bool := fun x =>
      match x with
      | .sub i _ => decide (j₁.val ≤ i.val ∧ i.val < j₂.val)
      | _ => false
    let S : Finset (OpenV r (k + 1)) := Finset.univ.filter fun x => inRng x = true
    have hmem_sub : ∀ (i : Fin r) (u : OpenV r k),
        OpenV.sub i u ∈ S ↔ j₁.val ≤ i.val ∧ i.val < j₂.val := by
      intro i u; simp [S, inRng]
    have hne : S.Nonempty :=
      ⟨.sub ⟨j₁.val, by omega⟩ (srcV r k), (hmem_sub _ _).mpr ⟨le_rfl, hlt⟩⟩
    have hs_not : srcV r (k + 1) ∉ S := by simp [S, inRng, srcV_succ]
    have hd_not : dstV r (k + 1) ∉ S := by simp [S, inRng, dstV_succ]
    have hcut_S := hcut S hne hs_not hd_not
    have hbound : (∑ u ∈ S, ∑ v ∈ univ \ S, m u v) ≤ f j₂ + b j₁ := by
      rw [sum_cut_eq_univ S, sum_openV_succ]
      simp only [show OpenV.s ∉ S from hs_not, show OpenV.t ∉ S from hd_not, false_and,
        ↓reduceIte, Finset.sum_const_zero, zero_add]
      have hrow : ∀ i : Fin r,
          (∑ u : OpenV r k, ∑ v : OpenV r (k + 1),
            if OpenV.sub i u ∈ S ∧ v ∉ S then m (.sub i u) v else 0) =
          (if i.val + 1 = j₂.val then f j₂ else 0) +
          (if i.val = j₁.val then b j₁ else 0) := by
        intro i
        by_cases hi : j₁.val ≤ i.val ∧ i.val < j₂.val
        · have hmem : ∀ u, OpenV.sub i u ∈ S := fun u => (hmem_sub i u).mpr hi
          have hterm : ∀ u : OpenV r k,
              (∑ v : OpenV r (k + 1), if OpenV.sub i u ∈ S ∧ v ∉ S then m (.sub i u) v else 0) =
              (if i.val + 1 = j₂.val ∧ u = srcV r k then f j₂ else 0) +
              (if i.val = j₁.val ∧ u = dstV r k then b j₁ else 0) := by
            intro u
            rw [sum_openV_succ]
            have hst1 : (if OpenV.sub i u ∈ S ∧ OpenV.s ∉ S then m (.sub i u) .s else 0) =
                if i.val = 0 ∧ u = dstV r k then b ⟨0, by omega⟩ else 0 := by
              simp [hmem u, show OpenV.s ∉ S from hs_not, hsub_out_s]
            have hst2 : (if OpenV.sub i u ∈ S ∧ OpenV.t ∉ S then m (.sub i u) .t else 0) =
                if i.val + 1 = r ∧ u = srcV r k then f ⟨r, by omega⟩ else 0 := by
              simp [hmem u, show OpenV.t ∉ S from hd_not, hsub_out_t]
            have hsub_s : ∀ (j : Fin r) (v : OpenV r k),
                (if OpenV.sub i u ∈ S ∧ OpenV.sub j v ∉ S then m (.sub i u) (.sub j v) else 0) =
                (if i.val + 1 = j.val ∧ i.val + 1 = j₂.val ∧ u = srcV r k ∧ v = srcV r k
                  then f j₂ else 0) +
                (if j.val + 1 = i.val ∧ i.val = j₁.val ∧ u = dstV r k ∧ v = dstV r k
                  then b j₁ else 0) := by
              intro j v
              by_cases hjS : OpenV.sub j v ∈ S
              · have hj_rng : j₁.val ≤ j.val ∧ j.val < j₂.val := (hmem_sub j v).mp hjS
                have hn1 : ¬ (i.val + 1 = j.val ∧ i.val + 1 = j₂.val ∧
                    u = srcV r k ∧ v = srcV r k) := by intro h; omega
                have hn2 : ¬ (j.val + 1 = i.val ∧ i.val = j₁.val ∧
                    u = dstV r k ∧ v = dstV r k) := by intro h; omega
                simp [hjS, hn1, hn2]
              · have hj_out : ¬ (j₁.val ≤ j.val ∧ j.val < j₂.val) := fun h =>
                  hjS ((hmem_sub j v).mpr h)
                have hneq : i ≠ j := fun h => hj_out (h ▸ hi)
                by_cases hf1 : i.val + 1 = j.val ∧ u = srcV r k ∧ v = srcV r k
                · rcases hf1 with ⟨hf1a, rfl, rfl⟩
                  have hj2 : i.val + 1 = j₂.val := by omega
                  have hjj2 : j.val = j₂.val := by omega
                  have hnb : ¬ (j₂.val + 1 = i.val) := by omega
                  have hfeq : f i.succ = f j₂ := congrArg f (Fin.ext hj2)
                  simp only [hmem (srcV r k), hjS, not_false_eq_true, and_self, ↓reduceIte, hf1a,
                    hjj2, hnb, false_and, add_zero]
                  rw [← hfeq]
                  exact hsub_sub_fwd i j (srcV r k) (srcV r k) hf1a rfl rfl
                · by_cases hb1 : j.val + 1 = i.val ∧ u = dstV r k ∧ v = dstV r k
                  · rcases hb1 with ⟨hb1a, rfl, rfl⟩
                    have hj1 : i.val = j₁.val := by omega
                    have hj1' : j.val + 1 = j₁.val := by omega
                    have hnf : ¬ (j₁.val + 1 = j.val) := by omega
                    have hbeq : b i.castSucc = b j₁ := congrArg b (Fin.ext hj1)
                    simp only [hmem (dstV r k), hjS, not_false_eq_true, and_self, ↓reduceIte, hb1a,
                      hj1, hnf, false_and, zero_add]
                    rw [← hbeq]
                    exact hsub_sub_bwd i j (dstV r k) (dstV r k) hb1a rfl rfl
                  · have hnf : ¬ (i.val + 1 = j.val ∧ i.val + 1 = j₂.val ∧
                        u = srcV r k ∧ v = srcV r k) := fun h => hf1 ⟨h.1, h.2.2⟩
                    have hnb : ¬ (j.val + 1 = i.val ∧ i.val = j₁.val ∧
                        u = dstV r k ∧ v = dstV r k) := fun h => hb1 ⟨h.1, h.2.2⟩
                    simp only [hmem u, hjS, not_false_eq_true, and_self, ↓reduceIte, hnf, hnb,
                      add_zero]
                    exact hsupp _ _ (by
                      simp only [openEdge, openEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                        decide_eq_true_eq, and_assoc]
                      simp [hneq, hf1, hb1])
            rw [hst1, hst2]
            simp_rw [hsub_s, Finset.sum_add_distrib]
            have hF : (if i.val + 1 = r ∧ u = srcV r k then f ⟨r, by omega⟩ else 0) +
                (∑ j : Fin r, ∑ v : OpenV r k,
                  if i.val + 1 = j.val ∧ i.val + 1 = j₂.val ∧ u = srcV r k ∧ v = srcV r k
                  then f j₂ else 0) =
                if i.val + 1 = j₂.val ∧ u = srcV r k then f j₂ else 0 := by
              by_cases hu : u = srcV r k
              · subst hu
                by_cases hl : i.val + 1 = r
                · have hj2 : i.val + 1 = j₂.val := by omega
                  have hj2_eq : j₂ = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
                  have h0 : ∑ j : Fin r, ∑ v : OpenV r k,
                      (if i.val + 1 = j.val ∧ i.val + 1 = j₂.val ∧
                          srcV r k = srcV r k ∧ v = srcV r k then f j₂ else 0) = 0 := by
                    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
                    have : i.val + 1 ≠ j.val := by omega
                    simp [this]
                  rw [h0]
                  simp [hl, hj2_eq]
                · by_cases hj2 : i.val + 1 = j₂.val
                  · have hsum : ∑ j : Fin r, ∑ v : OpenV r k,
                        (if i.val + 1 = j.val ∧ i.val + 1 = j₂.val ∧
                            srcV r k = srcV r k ∧ v = srcV r k then f j₂ else 0) = f j₂ := by
                      rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin r)]
                      · rw [Finset.sum_eq_single (srcV r k)]
                        · simp [hj2]
                        · intro v _ hv; simp [hv]
                        · intro h; exact absurd (Finset.mem_univ _) h
                      · intro j _ hj
                        refine Finset.sum_eq_zero fun v _ => ?_
                        have : i.val + 1 ≠ j.val := fun h => hj (Fin.ext h.symm)
                        simp [this]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    rw [hsum]
                    have hj2r : j₂.val ≠ r := by omega
                    simp [hj2, hj2r]
                  · simp [hl, hj2]
              · simp [hu]
            have hB : (if i.val = 0 ∧ u = dstV r k then b ⟨0, by omega⟩ else 0) +
                (∑ j : Fin r, ∑ v : OpenV r k,
                  if j.val + 1 = i.val ∧ i.val = j₁.val ∧ u = dstV r k ∧ v = dstV r k
                  then b j₁ else 0) =
                if i.val = j₁.val ∧ u = dstV r k then b j₁ else 0 := by
              by_cases hu : u = dstV r k
              · subst hu
                by_cases hf0 : i.val = 0
                · have hj1 : i.val = j₁.val := by omega
                  have hj1_eq : j₁ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                  have h0 : ∑ j : Fin r, ∑ v : OpenV r k,
                      (if j.val + 1 = i.val ∧ i.val = j₁.val ∧
                          dstV r k = dstV r k ∧ v = dstV r k then b j₁ else 0) = 0 := by
                    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun v _ => ?_
                    have : j.val + 1 ≠ i.val := by omega
                    simp [this]
                  rw [h0]
                  simp [hf0, hj1_eq]
                · by_cases hj1 : i.val = j₁.val
                  · have hsum : ∑ j : Fin r, ∑ v : OpenV r k,
                        (if j.val + 1 = i.val ∧ i.val = j₁.val ∧
                            dstV r k = dstV r k ∧ v = dstV r k then b j₁ else 0) = b j₁ := by
                      rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin r)]
                      · rw [Finset.sum_eq_single (dstV r k)]
                        · simp [hj1]; omega
                        · intro v _ hv; simp [hv]
                        · intro h; exact absurd (Finset.mem_univ _) h
                      · intro j _ hj
                        refine Finset.sum_eq_zero fun v _ => ?_
                        have : j.val + 1 ≠ i.val := fun h => hj (Fin.ext (by dsimp; omega))
                        simp [this]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    rw [hsum]
                    have hj10 : j₁.val ≠ 0 := by omega
                    simp [hj1, hj10]
                  · simp [hf0, hj1]
              · simp [hu]
            omega
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single (srcV r k)]
            · simp
            · intro u _ hu; simp [hu]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single (dstV r k)]
            · simp
            · intro u _ hu; simp [hu]
            · intro h; exact absurd (Finset.mem_univ _) h
        · have hnmem : ∀ u, OpenV.sub i u ∉ S := fun u h => hi ((hmem_sub i u).mp h)
          have hn1 : i.val + 1 ≠ j₂.val := by omega
          have hn2 : i.val ≠ j₁.val := by omega
          simp [hnmem, hn1, hn2]
      simp_rw [hrow, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin r, if i.val + 1 = j₂.val then f j₂ else 0) = f j₂ := by
        rw [Finset.sum_eq_single (⟨j₂.val - 1, by omega⟩ : Fin r)]
        · simp [show j₂.val - 1 + 1 = j₂.val by omega]
        · intro i _ hi
          have : i.val + 1 ≠ j₂.val := fun h => hi (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : (∑ i : Fin r, if i.val = j₁.val then b j₁ else 0) = b j₁ := by
        rw [Finset.sum_eq_single (⟨j₁.val, by omega⟩ : Fin r)]
        · simp
        · intro i _ hi
          have : i.val ≠ j₁.val := fun h => hi (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]
    omega
  have hsub_flow : 1 ≤ k → ∀ i : Fin r,
      OpenFlow r k (fun u v => m (.sub i u) (.sub i v))
        ((f i.castSucc : ℤ) - (f i.succ : ℤ)) := by
    intro hk i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v huv
      refine hsupp _ _ ?_
      simp only [openEdge, openEdgeB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have h1 : ¬ (i.val + 1 = i.val) := by omega
      simp [huv]
    · intro v hvs hvd
      have hc := hcons (.sub i v) (by simp [srcV_succ]) (by simp [dstV_succ])
      rw [hout_sub_eq i v, hin_sub_eq i v] at hc
      simp only [hvs, hvd, ↓reduceIte, add_zero] at hc
      exact hc
    · have hc := hcons (.sub i (srcV r k)) (by simp [srcV_succ]) (by simp [dstV_succ])
      rw [hout_sub_eq i (srcV r k), hin_sub_eq i (srcV r k)] at hc
      cases k with
      | zero => omega
      | succ k' =>
        have hne : srcV r (k' + 1) ≠ dstV r (k' + 1) := by simp [srcV_succ, dstV_succ]
        simp only [hne, ↓reduceIte, add_zero] at hc
        have hcZ : ((∑ v : OpenV r (k' + 1),
            m (.sub i (srcV r (k' + 1))) (.sub i v)) + f i.succ : ℤ) =
            (∑ v : OpenV r (k' + 1), m (.sub i v) (.sub i (srcV r (k' + 1)))) + f i.castSucc := by
          exact_mod_cast hc
        push_cast at hcZ
        dsimp only
        omega
    · intro Si hne_i hsi hdi
      let emb : OpenV r k ↪ OpenV r (k + 1) := ⟨OpenV.sub i, fun _ _ h => by cases h; rfl⟩
      let S : Finset (OpenV r (k + 1)) := Si.map emb
      have hne_S : S.Nonempty := hne_i.map
      have hs_S : srcV r (k + 1) ∉ S := by
        simp [S, emb, srcV_succ]
      have hd_S : dstV r (k + 1) ∉ S := by
        simp [S, emb, dstV_succ]
      have hcut_S := hcut S hne_S hs_S hd_S
      have hcut_eq : (∑ u ∈ S, ∑ v ∈ univ \ S, m u v) =
          ∑ u ∈ Si, ∑ v ∈ univ \ Si, m (.sub i u) (.sub i v) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hus : u ≠ srcV r k := fun h => hsi (h ▸ hu)
        have hud : u ≠ dstV r k := fun h => hdi (h ▸ hu)
        have hrew : (∑ v ∈ univ \ S, m (emb u) v) =
            ∑ v : OpenV r (k + 1), if v ∉ S then m (.sub i u) v else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext v; simp [Finset.mem_sdiff]) fun _ _ => rfl
        rw [hrew, sum_openV_succ]
        have hs0 : m (.sub i u) .s = 0 := by simp [hsub_out_s, hud]
        have ht0 : m (.sub i u) .t = 0 := by simp [hsub_out_t, hus]
        simp only [hs0, ht0, ite_self, zero_add]
        rw [Finset.sum_eq_single i]
        · have hrew2 : (∑ v ∈ univ \ Si, m (.sub i u) (.sub i v)) =
              ∑ v : OpenV r k, if v ∉ Si then m (.sub i u) (.sub i v) else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext v; simp [Finset.mem_sdiff]) fun _ _ => rfl
          rw [hrew2]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hmiff : OpenV.sub i v ∉ S ↔ v ∉ Si := by
            simp only [S, Finset.mem_map]
            constructor
            · intro h hv; exact h ⟨v, hv, rfl⟩
            · rintro hv ⟨x, hx, heq⟩; exact hv ((emb.injective heq) ▸ hx)
          simp [hmiff]
        · intro j _ hji
          refine Finset.sum_eq_zero fun v _ => ?_
          have hm0 : m (.sub i u) (.sub j v) = 0 :=
            hsupp _ _ (by
              simp only [openEdge, openEdgeB, Bool.or_eq_true, Bool.and_eq_true,
                decide_eq_true_eq, and_assoc]
              simp [hji.symm, hus, hud])
          simp [hm0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hcut_eq]
      exact hcut_S
  have hcost_eq : openFlowCost r (k + 1) m =
      (∑ i : Fin r, openFlowCost r k (fun u v => m (.sub i u) (.sub i v))) +
        r ^ k * ∑ j : Fin (r + 1), (f j + b j) := by
    unfold openFlowCost
    rw [sum_openV_succ]
    simp_rw [sum_openV_succ]
    have hs_cost : m .s .s * openWeight r (k + 1) .s .s +
        m .s .t * openWeight r (k + 1) .s .t +
        ∑ j : Fin r, ∑ v : OpenV r k, m .s (.sub j v) * openWeight r (k + 1) .s (.sub j v) =
        r ^ k * f ⟨0, by omega⟩ := by
      have hss : m .s .s = 0 := hsupp _ _ (by simp [openEdgeB, openEdge])
      have hst : m .s .t = 0 := hsupp _ _ (by simp [openEdgeB, openEdge])
      simp only [hss, hst, zero_mul, zero_add, openWeight]
      rw [show ∑ j : Fin r, ∑ v : OpenV r k, m .s (.sub j v) * r ^ k =
          (∑ j : Fin r, ∑ v : OpenV r k, m .s (.sub j v)) * r ^ k by
            simp_rw [← Finset.sum_mul]]
      have hsum : ∑ j : Fin r, ∑ v : OpenV r k, m .s (.sub j v) = f ⟨0, by omega⟩ := by
        have h1 := hf0_eq
        rw [sum_openV_succ, hss, hst, zero_add, zero_add] at h1
        exact h1
      rw [hsum, mul_comm]
    have ht_cost : m .t .s * openWeight r (k + 1) .t .s +
        m .t .t * openWeight r (k + 1) .t .t +
        ∑ j : Fin r, ∑ v : OpenV r k, m .t (.sub j v) * openWeight r (k + 1) .t (.sub j v) =
        r ^ k * b ⟨r, by omega⟩ := by
      have hts : m .t .s = 0 := hsupp _ _ (by simp [openEdgeB, openEdge])
      have htt : m .t .t = 0 := hsupp _ _ (by simp [openEdgeB, openEdge])
      simp only [hts, htt, zero_mul, zero_add, openWeight]
      rw [show ∑ j : Fin r, ∑ v : OpenV r k, m .t (.sub j v) * r ^ k =
          (∑ j : Fin r, ∑ v : OpenV r k, m .t (.sub j v)) * r ^ k by
            simp_rw [← Finset.sum_mul]]
      have hsum : ∑ j : Fin r, ∑ v : OpenV r k, m .t (.sub j v) = b ⟨r, by omega⟩ := by
        simp_rw [ht_out_sub]
        rw [Finset.sum_eq_single (⟨r - 1, by omega⟩ : Fin r)]
        · rw [Finset.sum_eq_single (dstV r k)]
          · simp [show r - 1 + 1 = r by omega]
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj
          refine Finset.sum_eq_zero fun v _ => ?_
          have : j.val + 1 ≠ r := fun h => hj (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, mul_comm]
    have hsub_cost : ∀ i : Fin r,
        (∑ u : OpenV r k,
          (m (.sub i u) .s * openWeight r (k + 1) (.sub i u) .s +
           m (.sub i u) .t * openWeight r (k + 1) (.sub i u) .t +
           ∑ j : Fin r, ∑ v : OpenV r k,
             m (.sub i u) (.sub j v) * openWeight r (k + 1) (.sub i u) (.sub j v))) =
        (∑ u : OpenV r k, ∑ v : OpenV r k, m (.sub i u) (.sub i v) * openWeight r k u v) +
          r ^ k * (f i.succ + b i.castSucc) := by
      intro i
      have hrow : ∀ u : OpenV r k,
          m (.sub i u) .s * openWeight r (k + 1) (.sub i u) .s +
          m (.sub i u) .t * openWeight r (k + 1) (.sub i u) .t +
          (∑ j : Fin r, ∑ v : OpenV r k,
            m (.sub i u) (.sub j v) * openWeight r (k + 1) (.sub i u) (.sub j v)) =
          (∑ v : OpenV r k, m (.sub i u) (.sub i v) * openWeight r k u v) +
          r ^ k * ((if u = srcV r k then f i.succ else 0) +
                   (if u = dstV r k then b i.castSucc else 0)) := by
        intro u
        have htot_w : (∑ w : OpenV r (k + 1), m (.sub i u) w) -
            (∑ v : OpenV r k, m (.sub i u) (.sub i v)) =
            (if u = srcV r k then f i.succ else 0) +
            (if u = dstV r k then b i.castSucc else 0) := by
          have := hout_sub_eq i u; omega
        have hsplit : ∑ j : Fin r, ∑ v : OpenV r k,
              m (.sub i u) (.sub j v) * openWeight r (k + 1) (.sub i u) (.sub j v) =
            (∑ v : OpenV r k, m (.sub i u) (.sub i v) * openWeight r k u v) +
            (∑ j : Fin r, if j = i then 0 else
              (∑ v : OpenV r k, m (.sub i u) (.sub j v)) * r ^ k) := by
          have h1 : ∀ j : Fin r, ∑ v : OpenV r k,
              m (.sub i u) (.sub j v) * openWeight r (k + 1) (.sub i u) (.sub j v) =
              (if j = i then ∑ v : OpenV r k, m (.sub i u) (.sub i v) * openWeight r k u v else 0) +
              (if j = i then 0 else (∑ v : OpenV r k, m (.sub i u) (.sub j v)) * r ^ k) := by
            intro j
            by_cases hji : j = i
            · subst hji; simp [openWeight]
            · simp only [hji, ↓reduceIte, zero_add, openWeight, Ne.symm hji, Finset.sum_mul]
          simp_rw [h1, Finset.sum_add_distrib]
          simp
        rw [hsplit]
        have houter : m (.sub i u) .s * openWeight r (k + 1) (.sub i u) .s +
            m (.sub i u) .t * openWeight r (k + 1) (.sub i u) .t +
            (∑ j : Fin r, if j = i then 0 else
              (∑ v : OpenV r k, m (.sub i u) (.sub j v)) * r ^ k) =
            r ^ k * ((if u = srcV r k then f i.succ else 0) +
                     (if u = dstV r k then b i.castSucc else 0)) := by
          simp only [openWeight]
          have hsum_all : m (.sub i u) .s + m (.sub i u) .t +
              (∑ j : Fin r, if j = i then 0 else ∑ v : OpenV r k, m (.sub i u) (.sub j v)) =
              (if u = srcV r k then f i.succ else 0) +
              (if u = dstV r k then b i.castSucc else 0) := by
            have h1 := hout_sub_eq i u
            rw [sum_openV_succ] at h1
            have h2 : ∑ j : Fin r, ∑ v : OpenV r k, m (.sub i u) (.sub j v) =
                (∑ v : OpenV r k, m (.sub i u) (.sub i v)) +
                ∑ j : Fin r, if j = i then 0 else ∑ v : OpenV r k, m (.sub i u) (.sub j v) := by
              have h3 : ∀ j : Fin r, (∑ v : OpenV r k, m (.sub i u) (.sub j v)) =
                  (if j = i then ∑ v : OpenV r k, m (.sub i u) (.sub i v) else 0) +
                  (if j = i then 0 else ∑ v : OpenV r k, m (.sub i u) (.sub j v)) := by
                intro j; by_cases h : j = i <;> simp [h]
              calc ∑ j : Fin r, ∑ v : OpenV r k, m (.sub i u) (.sub j v)
                  = ∑ j : Fin r, ((if j = i then ∑ v : OpenV r k, m (.sub i u) (.sub i v) else 0) +
                      (if j = i then 0 else ∑ v : OpenV r k, m (.sub i u) (.sub j v))) :=
                      Finset.sum_congr rfl fun j _ => h3 j
                _ = (∑ v : OpenV r k, m (.sub i u) (.sub i v)) +
                      ∑ j : Fin r, if j = i then 0 else
                        ∑ v : OpenV r k, m (.sub i u) (.sub j v) := by
                      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
                      simp
            omega
          have hmul : (∑ j : Fin r, if j = i then 0 else
                (∑ v : OpenV r k, m (.sub i u) (.sub j v)) * r ^ k) =
              (∑ j : Fin r, if j = i then 0 else
                ∑ v : OpenV r k, m (.sub i u) (.sub j v)) * r ^ k := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
          rw [hmul, ← hsum_all]
          ring
        omega
      simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : (∑ u : OpenV r k,
            ((if u = srcV r k then f i.succ else 0) +
             (if u = dstV r k then b i.castSucc else 0))) = f i.succ + b i.castSucc := by
        rw [Finset.sum_add_distrib]
        simp
      rw [h1]
    rw [hs_cost, ht_cost]
    simp_rw [hsub_cost, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hfb_sum : f ⟨0, by omega⟩ + b ⟨r, by omega⟩ +
        ∑ i : Fin r, (f i.succ + b i.castSucc) = ∑ j : Fin (r + 1), (f j + b j) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hf : ∑ j : Fin (r + 1), f j = f ⟨0, by omega⟩ + ∑ i : Fin r, f i.succ := by
        rw [Fin.sum_univ_succ]; rfl
      have hb : ∑ j : Fin (r + 1), b j = (∑ i : Fin r, b i.castSucc) + b ⟨r, by omega⟩ := by
        rw [Fin.sum_univ_castSucc]; rfl
      omega
    have hmul_eq : r ^ k * f ⟨0, by omega⟩ + r ^ k * b ⟨r, by omega⟩ +
        r ^ k * ∑ i : Fin r, (f i.succ + b i.castSucc) =
        r ^ k * ∑ j : Fin (r + 1), (f j + b j) := by
      rw [← hfb_sum]; ring
    rw [Finset.sum_add_distrib] at hmul_eq
    calc r ^ k * f ⟨0, by omega⟩ + r ^ k * b ⟨r, by omega⟩ +
          ((∑ x : Fin r, ∑ u : OpenV r k, ∑ v : OpenV r k,
              m (.sub x u) (.sub x v) * openWeight r k u v) +
           r ^ k * ∑ i : Fin r, (f i.succ + b i.castSucc))
        = (∑ x : Fin r, ∑ u : OpenV r k, ∑ v : OpenV r k,
            m (.sub x u) (.sub x v) * openWeight r k u v) +
          (r ^ k * f ⟨0, by omega⟩ + r ^ k * b ⟨r, by omega⟩ +
           r ^ k * ∑ i : Fin r, (f i.succ + b i.castSucc)) := by ring
      _ = _ := by rw [Finset.sum_add_distrib, hmul_eq, Finset.sum_add_distrib]
  exact ⟨hdiff_all, hzero_all, hsub_flow, hcost_eq⟩

private lemma openFlow_lower_bound {r : ℕ} (hr : 3 ≤ r) :
    ∀ k (m : OpenV r (k + 1) → OpenV r (k + 1) → ℕ) (d : ℤ),
      OpenFlow r (k + 1) m d →
      (if d = 0 ∨ 2 ≤ Int.natAbs d then cgkA r (k + 1) else cgkB r (k + 1)) ≤
        openFlowCost r (k + 1) m
  | 0, m, d, hm => by
    obtain ⟨hdiff, hzero, _, hcost⟩ := openFlow_decompose hr m d hm
    let f : Fin (r + 1) → ℕ := fun j => m (fwdNode r 0 j.castSucc) (fwdNode r 0 j.succ)
    let b : Fin (r + 1) → ℕ := fun j => m (bwdNode r 0 j.succ) (bwdNode r 0 j.castSucc)
    have hdiff' : ∀ j : Fin (r + 1), (f j : ℤ) - (b j : ℤ) = d := hdiff
    have hzero' : ∀ j₁ j₂ : Fin (r + 1), j₁.val < j₂.val → 1 ≤ f j₂ + b j₁ := hzero
    have hcost0 : openFlowCost r 1 m =
        (∑ i : Fin r, openFlowCost r 0 (fun u v => m (.sub i u) (.sub i v))) +
          ∑ j : Fin (r + 1), (f j + b j) := by
      simpa [f, b] using hcost
    rw [hcost0]
    have htel := telescoping_1d hr f b d hdiff' hzero'
    by_cases hd : d = 0 ∨ 2 ≤ Int.natAbs d
    · simp only [hd, ↓reduceIte, cgkA, zero_add, pow_zero, mul_one, one_mul] at htel ⊢
      rcases hd with rfl | hd2
      · have hfb : ∀ j : Fin (r + 1), f j = b j := fun j => by have := hdiff' j; omega
        have hcard : (Finset.univ.filter fun j : Fin (r + 1) => f j = 0).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
          have h1 : f j₁ = 0 := (Finset.mem_filter.mp hj₁).2
          have h2 : f j₂ = 0 := (Finset.mem_filter.mp hj₂).2
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hgt
          · have hz := hzero' j₁ j₂ hlt
            rw [h2, ← hfb j₁, h1] at hz; omega
          · have hz := hzero' j₂ j₁ hgt
            rw [h1, ← hfb j₂, h2] at hz; omega
        have hpos : ∀ j : Fin (r + 1),
            2 ≤ f j + b j + 2 * (if f j = 0 then 1 else 0) := by
          intro j
          rw [← hfb j]
          by_cases h0 : f j = 0
          · simp [h0]
          · simp [h0]; omega
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (r + 1)))) => hpos j
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, Finset.sum_boole, Nat.cast_id] at hsum
        rw [Finset.sum_add_distrib]
        omega
      · have hpos : ∀ j : Fin (r + 1), 2 ≤ f j + b j := by
          intro j
          have := hdiff' j
          omega
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (r + 1)))) => hpos j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
        omega
    · simp only [hd, ↓reduceIte, cgkB] at htel ⊢
      omega
  | k + 1, m, d, hm => by
    obtain ⟨hdiff, hzero, hsub, hcost⟩ := openFlow_decompose hr m d hm
    let f : Fin (r + 1) → ℕ := fun j => m (fwdNode r (k + 1) j.castSucc) (fwdNode r (k + 1) j.succ)
    let b : Fin (r + 1) → ℕ := fun j => m (bwdNode r (k + 1) j.succ) (bwdNode r (k + 1) j.castSucc)
    have hcost' : openFlowCost r (k + 2) m =
        (∑ i : Fin r, openFlowCost r (k + 1) (fun u v => m (.sub i u) (.sub i v))) +
          r ^ (k + 1) * ∑ j : Fin (r + 1), (f j + b j) := hcost
    have hab := cgkA_sub_cgkB_le hr (k + 1) (by omega)
    have hsub_lb : ∀ i : Fin r,
        cgkA r (k + 1) ≤ openFlowCost r (k + 1) (fun u v => m (.sub i u) (.sub i v)) +
          r ^ (k + 1) * (if f i.castSucc ≠ f i.succ then 1 else 0) := by
      intro i
      have hih := openFlow_lower_bound hr k (fun u v => m (.sub i u) (.sub i v))
        ((f i.castSucc : ℤ) - (f i.succ : ℤ)) (hsub (by omega) i)
      by_cases hfeq : f i.castSucc = f i.succ
      · have hd0 : (f i.castSucc : ℤ) - (f i.succ : ℤ) = 0 := by omega
        simp only [hfeq, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, add_zero]
        simp only [hd0, true_or, ↓reduceIte] at hih
        exact hih
      · simp only [hfeq, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
        by_cases hc : ((f i.castSucc : ℤ) - (f i.succ : ℤ) = 0) ∨
            2 ≤ Int.natAbs ((f i.castSucc : ℤ) - (f i.succ : ℤ))
        · simp only [hc, ↓reduceIte] at hih
          omega
        · simp only [hc, ↓reduceIte] at hih
          omega
    have hsum_sub := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin r))) => hsub_lb i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_sub
    have htel := telescoping_1d hr f b d hdiff hzero
    have htel_mul := Nat.mul_le_mul_left (r ^ (k + 1)) htel
    rw [Nat.mul_add] at htel_mul
    have hcomb : r * cgkA r (k + 1) +
        r ^ (k + 1) * (if d = 0 ∨ 2 ≤ Int.natAbs d then 2 * r - 2 else r + 1) ≤
        openFlowCost r (k + 2) m := by
      rw [hcost']
      omega
    by_cases hd : d = 0 ∨ 2 ≤ Int.natAbs d
    · simp only [hd, ↓reduceIte] at hcomb ⊢
      have heq : cgkA r (k + 2) = r * cgkA r (k + 1) + r ^ (k + 1) * (2 * r - 2) := by
        simp only [cgkA]
        ring
      rw [heq]
      exact hcomb
    · simp only [hd, ↓reduceIte] at hcomb ⊢
      have heq : cgkB r (k + 2) = r * cgkA r (k + 1) + r ^ (k + 1) * (r + 1) := by
        simp only [cgkA, cgkB]
        have h2r : 2 * r - 2 + 2 = 2 * r := by omega
        calc ((k + 1) * (2 * r - 2) + r + 3) * r ^ (k + 1)
            = ((k + 1) * (2 * r - 2) + 2 + (r + 1)) * r ^ (k + 1) := by ring
          _ = r * (((k + 1) * (2 * r - 2) + 2) * r ^ k) + r ^ (k + 1) * (r + 1) := by ring
      rw [heq]
      exact hcomb

private def liftClosedFlow (r k : ℕ) (mc : ClosedV r k → ClosedV r k → ℕ) :
    OpenV r (k + 1) → OpenV r (k + 1) → ℕ
  | .sub i u, .sub j v => mc (.sub i u) (.sub j v)
  | .s, .sub i v => if i.val = 0 ∧ v = srcV r k then mc .root (.sub i v) else 0
  | .sub i u, .t => if i.val + 1 = r ∧ u = srcV r k then mc (.sub i u) .root else 0
  | .t, .sub i v => if i.val + 1 = r ∧ v = dstV r k then mc .root (.sub i v) else 0
  | .sub i u, .s => if i.val = 0 ∧ u = dstV r k then mc (.sub i u) .root else 0
  | _, _ => 0

private lemma liftClosedFlow_spec {r k : ℕ} (hr : 3 ≤ r)
    (mc : ClosedV r k → ClosedV r k → ℕ)
    (hsupp : ∀ u v, ¬ closedEdge r k u v → mc u v = 0)
    (hcons : ∀ v, (∑ w : ClosedV r k, mc v w) = ∑ u : ClosedV r k, mc u v)
    (hcut : ∀ S : Finset (ClosedV r k), S.Nonempty → S ≠ univ →
      1 ≤ ∑ u ∈ S, ∑ v ∈ univ \ S, mc u v) :
    let m := liftClosedFlow r k mc
    OpenFlow r (k + 1) m
      ((∑ w : OpenV r (k + 1), (m .s w : ℤ)) - (∑ u : OpenV r (k + 1), (m u .s : ℤ))) ∧
    openFlowCost r (k + 1) m = ∑ u : ClosedV r k, ∑ v : ClosedV r k,
      mc u v * closedWeight r k u v := by
  intro m
  have h01 : ∀ (i : Fin r), ¬ (i.val = 0 ∧ i.val + 1 = r) := fun i h => by omega
  have hsub_st : ∀ (i : Fin r) (u : OpenV r k),
      m (.sub i u) .s + m (.sub i u) .t = mc (.sub i u) .root := by
    intro i u
    simp only [m, liftClosedFlow]
    by_cases h1 : i.val = 0 ∧ u = dstV r k
    · have h1r : 1 ≠ r := by omega
      simp [h1, h1r]
    · by_cases h2 : i.val + 1 = r ∧ u = srcV r k
      · have hi0 : i.val ≠ 0 := by omega
        simp [h2, hi0]
      · simp only [h1, h2, ↓reduceIte, add_zero]
        exact (hsupp _ _ (by simp [closedEdgeB, closedEdge, h1, h2])).symm
  have hst_sub : ∀ (i : Fin r) (v : OpenV r k),
      m .s (.sub i v) + m .t (.sub i v) = mc .root (.sub i v) := by
    intro i v
    simp only [m, liftClosedFlow]
    by_cases h1 : i.val = 0 ∧ v = srcV r k
    · have h1r : 1 ≠ r := by omega
      simp [h1, h1r]
    · by_cases h2 : i.val + 1 = r ∧ v = dstV r k
      · have hi0 : i.val ≠ 0 := by omega
        simp [h2, hi0]
      · simp only [h1, h2, ↓reduceIte, add_zero]
        exact (hsupp _ _ (by simp [closedEdgeB, closedEdge, h1, h2])).symm
  constructor
  · refine ⟨?_, ?_, rfl, ?_⟩
    · intro u v huv
      cases u <;> cases v
      · rfl
      · rfl
      · simp [m, liftClosedFlow]; intro h1 h2
        exact absurd (by simp [openEdge, openEdgeB, h1, h2]) huv
      · rfl
      · rfl
      · simp [m, liftClosedFlow]; intro h1 h2
        exact absurd (by simp [openEdge, openEdgeB, h1, h2]) huv
      · simp [m, liftClosedFlow]; intro h1 h2
        exact absurd (by simp [openEdge, openEdgeB, h1, h2]) huv
      · simp [m, liftClosedFlow]; intro h1 h2
        exact absurd (by simp [openEdge, openEdgeB, h1, h2]) huv
      · exact hsupp _ _ huv
    · intro v hvs hvd
      cases v with
      | s => exact absurd rfl hvs
      | t => exact absurd rfl hvd
      | sub i v' =>
        have hc := hcons (.sub i v')
        rw [sum_openV_succ, sum_openV_succ, hsub_st i v', hst_sub i v']
        rw [sum_closedV, sum_closedV] at hc
        exact hc
    · intro S hne hs hd
      let Sc : Finset (ClosedV r k) := S.image projClosed
      have hne_c : Sc.Nonempty := hne.image projClosed
      have hroot_not : ClosedV.root ∉ Sc := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨x, hx, hpx⟩
        cases x with
        | s => exact hs hx
        | t => exact hd hx
        | sub _ _ => cases hpx
      have hproper : Sc ≠ univ := fun h => hroot_not (h.symm ▸ Finset.mem_univ _)
      have hcut_c := hcut Sc hne_c hproper
      have heq : (∑ u ∈ S, ∑ v ∈ univ \ S, m u v) = ∑ u ∈ Sc, ∑ v ∈ univ \ Sc, mc u v := by
        rw [sum_cut_eq_univ S, sum_cut_eq_univ Sc, sum_openV_succ, sum_closedV]
        simp only [show OpenV.s ∉ S from hs, show OpenV.t ∉ S from hd, hroot_not, false_and,
          ↓reduceIte, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
        rw [sum_openV_succ, sum_closedV]
        have hmiff : ∀ (j : Fin r) (v : OpenV r k), OpenV.sub j v ∈ S ↔ ClosedV.sub j v ∈ Sc := by
          intro j v
          constructor
          · intro hv; exact Finset.mem_image.mpr ⟨.sub j v, hv, rfl⟩
          · intro hv
            rcases Finset.mem_image.mp hv with ⟨x, hx, hpx⟩
            cases x with
            | s => cases hpx
            | t => cases hpx
            | sub j' v' => injection hpx with hj hv'; subst hj; subst hv'; exact hx
        by_cases hu : OpenV.sub i u ∈ S
        · have huc : ClosedV.sub i u ∈ Sc := (hmiff i u).mp hu
          simp only [hu, huc, show OpenV.s ∉ S from hs, show OpenV.t ∉ S from hd, hroot_not,
            not_false_eq_true, and_self, ↓reduceIte, true_and, hsub_st i u]
          congr 1
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
          simp only [hmiff j v]
          rfl
        · have huc : ClosedV.sub i u ∉ Sc := fun h => hu ((hmiff i u).mpr h)
          simp [hu, huc]
      omega
  · unfold openFlowCost
    rw [sum_openV_succ, sum_closedV]
    simp_rw [sum_openV_succ, sum_closedV]
    have hroot_r : mc .root .root * closedWeight r k .root .root = 0 := by
      rw [hsupp _ _ (by simp [closedEdgeB, closedEdge]), zero_mul]
    have hst_zero : m .s .s = 0 ∧ m .s .t = 0 ∧ m .t .s = 0 ∧ m .t .t = 0 := by
      simp [m, liftClosedFlow]
    simp only [hroot_r, hst_zero.1, hst_zero.2.1, hst_zero.2.2.1, hst_zero.2.2.2,
      zero_mul, zero_add]
    have h1 : (∑ i : Fin r, ∑ v : OpenV r k, m .s (.sub i v) * openWeight r (k + 1) .s (.sub i v)) +
        (∑ i : Fin r, ∑ v : OpenV r k, m .t (.sub i v) * openWeight r (k + 1) .t (.sub i v)) =
        ∑ i : Fin r, ∑ v : OpenV r k, mc .root (.sub i v) * closedWeight r k .root (.sub i v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [openWeight, closedWeight]
      rw [← Nat.add_mul, hst_sub i v]
    have h2 : ∀ (i : Fin r) (u : OpenV r k),
        m (.sub i u) .s * openWeight r (k + 1) (.sub i u) .s +
        m (.sub i u) .t * openWeight r (k + 1) (.sub i u) .t =
        mc (.sub i u) .root * closedWeight r k (.sub i u) .root := by
      intro i u
      simp only [openWeight, closedWeight]
      rw [← Nat.add_mul, hsub_st i u]
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
    rw [h2 i u]
    rfl

private lemma cycle_has_exit {V : Type} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V)
    (hcyc : σ.IsCycle) (hsupp : σ.support = univ) (S : Finset V)
    (hne : S.Nonempty) (hproper : S ≠ univ) :
    ∃ u ∈ S, σ u ∉ S := by
  by_contra hall
  push Not at hall
  obtain ⟨a, ha⟩ := hne
  have hex : ∃ b : V, b ∉ S := by
    by_contra hnone
    push Not at hnone
    exact hproper (Finset.eq_univ_iff_forall.mpr hnone)
  obtain ⟨b, hb⟩ := hex
  have ha_supp : a ∈ σ.support := hsupp.symm ▸ Finset.mem_univ a
  have hb_supp : b ∈ σ.support := hsupp.symm ▸ Finset.mem_univ b
  have hsc : σ.SameCycle a b := hcyc.sameCycle (Equiv.Perm.mem_support.mp ha_supp)
    (Equiv.Perm.mem_support.mp hb_supp)
  obtain ⟨z, hz⟩ := hsc
  have hord : 0 < orderOf σ := orderOf_pos σ
  let p : ℕ := orderOf σ
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hord
  let n : ℕ := (z % (p : ℤ)).toNat
  have hpow_eq : σ ^ n = σ ^ z := by
    have hmod_nn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z hp_pos.ne'
    have hn_cast : (n : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hdiv : z = (p : ℤ) * (z / (p : ℤ)) + (n : ℤ) := by
      rw [hn_cast]; have := Int.emod_add_mul_ediv z (p : ℤ); omega
    rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul, zpow_natCast]
  have hn : (σ ^ n) a = b := by rw [hpow_eq]; exact hz
  have hmem : ∀ m : ℕ, (σ ^ m) a ∈ S := by
    intro m
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hall _ ih
  exact hb (hn ▸ hmem n)

private lemma tour_cost_lower_bound {r k : ℕ} (hr : 3 ≤ r) (hk : 1 ≤ k)
    (σ : Equiv.Perm (ClosedV r k)) (hcyc : σ.IsCycle) (hsupp : σ.support = univ) :
    cgkB r (k + 1) ≤ ∑ u : ClosedV r k, closedDist u (σ u) := by
  choose walk hwalk using fun u : ClosedV r k => closedDist_exists_walk (by omega) u (σ u)
  let mc : ClosedV r k → ClosedV r k → ℕ := fun x y => ∑ u : ClosedV r k, (walk u).edgeMult x y
  have hmc_supp : ∀ x y, ¬ closedEdge r k x y → mc x y = 0 := fun x y h =>
    Finset.sum_eq_zero fun u _ => (walk u).edgeMult_support h
  have hmc_cons : ∀ z, (∑ y : ClosedV r k, mc z y) = ∑ x : ClosedV r k, mc x z := by
    intro z
    have hbal := fun u : ClosedV r k => (walk u).edgeMult_balance z
    have hsum := Finset.sum_congr rfl fun u (_ : u ∈ (univ : Finset (ClosedV r k))) => hbal u
    simp only [Finset.sum_add_distrib] at hsum
    have h1 : (∑ u : ClosedV r k, if z = σ u then (1 : ℕ) else 0) = 1 := by
      rw [Finset.sum_eq_single (σ.symm z)]
      · simp
      · intro u _ hu
        have : z ≠ σ u := fun h => hu (by rw [h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : (∑ u : ClosedV r k, if z = u then (1 : ℕ) else 0) = 1 := by simp
    rw [h1, h2] at hsum
    have hsw1 : (∑ y : ClosedV r k, mc z y) =
        ∑ u : ClosedV r k, ∑ y : ClosedV r k, (walk u).edgeMult z y := Finset.sum_comm
    have hsw2 : (∑ x : ClosedV r k, mc x z) =
        ∑ u : ClosedV r k, ∑ x : ClosedV r k, (walk u).edgeMult x z := Finset.sum_comm
    omega
  have hmc_cut : ∀ S : Finset (ClosedV r k), S.Nonempty → S ≠ univ →
      1 ≤ ∑ x ∈ S, ∑ y ∈ univ \ S, mc x y := by
    intro S hne hproper
    obtain ⟨u₀, hu₀, hσu₀⟩ := cycle_has_exit σ hcyc hsupp S hne hproper
    have h1 := (walk u₀).edgeMult_cut_pos S hu₀ hσu₀
    have hle : (∑ x ∈ S, ∑ y ∈ univ \ S, (walk u₀).edgeMult x y) ≤
        ∑ x ∈ S, ∑ y ∈ univ \ S, mc x y := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      exact Finset.single_le_sum (f := fun u => (walk u).edgeMult x y)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ u₀)
    exact le_trans h1 hle
  have hmc_cost : (∑ x : ClosedV r k, ∑ y : ClosedV r k, mc x y * closedWeight r k x y) =
      ∑ u : ClosedV r k, closedDist u (σ u) := by
    calc ∑ x : ClosedV r k, ∑ y : ClosedV r k, mc x y * closedWeight r k x y
        = ∑ x : ClosedV r k, ∑ y : ClosedV r k, ∑ u : ClosedV r k,
            (walk u).edgeMult x y * closedWeight r k x y := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ u : ClosedV r k, ∑ x : ClosedV r k, ∑ y : ClosedV r k,
            (walk u).edgeMult x y * closedWeight r k x y := by
          calc ∑ x : ClosedV r k, ∑ y : ClosedV r k, ∑ u : ClosedV r k,
                (walk u).edgeMult x y * closedWeight r k x y
              = ∑ x : ClosedV r k, ∑ u : ClosedV r k, ∑ y : ClosedV r k,
                (walk u).edgeMult x y * closedWeight r k x y :=
                  Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ u : ClosedV r k, ∑ x : ClosedV r k, ∑ y : ClosedV r k,
                (walk u).edgeMult x y * closedWeight r k x y := Finset.sum_comm
      _ = ∑ u : ClosedV r k, closedDist u (σ u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [(walk u).edgeMult_weight, hwalk u]
  obtain ⟨hflow, hcost⟩ := liftClosedFlow_spec hr mc hmc_supp hmc_cons hmc_cut
  have hlb := openFlow_lower_bound hr k (liftClosedFlow r k mc) _ hflow
  have hab := cgkA_sub_cgkB_le hr (k + 1) (by omega)
  rw [hcost, hmc_cost] at hlb
  by_cases hc : ((∑ w : OpenV r (k + 1), (liftClosedFlow r k mc .s w : ℤ)) -
        (∑ u : OpenV r (k + 1), (liftClosedFlow r k mc u .s : ℤ)) = 0) ∨
      2 ≤ Int.natAbs ((∑ w : OpenV r (k + 1), (liftClosedFlow r k mc .s w : ℤ)) -
        (∑ u : OpenV r (k + 1), (liftClosedFlow r k mc u .s : ℤ)))
  · simp only [hc, ↓reduceIte] at hlb
    exact le_trans hab.1 hlb
  · simp only [hc, ↓reduceIte] at hlb
    exact hlb

theorem BR.solution : Boundless.Problems.Zip.AtspIntegralityGap.Lower := by
  intro ε hε
  obtain ⟨r, hr, hceil⟩ : ∃ r : ℕ, 3 ≤ r ∧ (5 / ε : ℝ) ≤ (r : ℝ) :=
    ⟨max 3 (Nat.ceil (5 / ε)), le_max_left _ _,
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 3 _)⟩
  have hεr : 5 ≤ ε * (r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hceil hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  let e : ClosedV r r ≃ Fin (Fintype.card (ClosedV r r)) := Fintype.equivFin (ClosedV r r)
  let n : ℕ := Fintype.card (ClosedV r r)
  let c : Fin n → Fin n → ℝ := fun i j => (closedDist (e.symm i) (e.symm j) : ℝ)
  let x : Fin n → Fin n → ℝ := fun i j =>
    if closedEdge r r (e.symm i) (e.symm j) then (1 / 2 : ℝ) else 0
  refine ⟨n, c, x, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : (ClosedV.root : ClosedV r r) ≠ ClosedV.sub ⟨0, by omega⟩ (srcV r r) := by simp
    have h2 : 2 ≤ Fintype.card (ClosedV r r) := by
      have hsub : ({ClosedV.root, ClosedV.sub ⟨0, by omega⟩ (srcV r r)} : Finset (ClosedV r r)) ⊆
          Finset.univ := Finset.subset_univ _
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne, Finset.card_univ] at hc
      exact hc
    exact h2
  · refine ⟨fun i j => Nat.cast_nonneg _, fun i => by simp [c, closedDist_self], fun i j l => ?_⟩
    change (closedDist (e.symm i) (e.symm l) : ℝ) ≤
      (closedDist (e.symm i) (e.symm j) : ℝ) + (closedDist (e.symm j) (e.symm l) : ℝ)
    exact_mod_cast closedDist_triangle (by omega) (e.symm i) (e.symm j) (e.symm l)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [x]
      split_ifs <;> norm_num
    · intro i
      simp [x, closedEdge_irrefl]
    · intro i
      have h1 : ∑ j : Fin n, x i j =
          ∑ v : ClosedV r r, if closedEdge r r (e.symm i) v then (1 / 2 : ℝ) else 0 := by
        simpa only [x] using Equiv.sum_comp e.symm
          (fun v => if closedEdge r r (e.symm i) v then (1 / 2 : ℝ) else 0)
      rw [h1]
      have h2 : (∑ v : ClosedV r r, if closedEdge r r (e.symm i) v then (1 / 2 : ℝ) else 0) =
          ((∑ v : ClosedV r r, if closedEdge r r (e.symm i) v then (1 : ℕ) else 0 : ℕ) : ℝ) *
            (1 / 2 : ℝ) := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [h2, (closedV_degrees hr (e.symm i)).1]
      norm_num
    · intro j
      have h1 : ∑ i : Fin n, x i j =
          ∑ u : ClosedV r r, if closedEdge r r u (e.symm j) then (1 / 2 : ℝ) else 0 := by
        simpa only [x] using Equiv.sum_comp e.symm
          (fun u => if closedEdge r r u (e.symm j) then (1 / 2 : ℝ) else 0)
      rw [h1]
      have h2 : (∑ u : ClosedV r r, if closedEdge r r u (e.symm j) then (1 / 2 : ℝ) else 0) =
          ((∑ u : ClosedV r r, if closedEdge r r u (e.symm j) then (1 : ℕ) else 0 : ℕ) : ℝ) *
            (1 / 2 : ℝ) := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
      rw [h2, (closedV_degrees hr (e.symm j)).2]
      norm_num
    · intro S hne hproper
      let Sc : Finset (ClosedV r r) := S.map e.symm.toEmbedding
      have hne_c : Sc.Nonempty := hne.map
      have hproper_c : Sc ≠ univ := by
        intro heq
        apply hproper
        ext i
        have hi : e.symm i ∈ Sc := heq.symm ▸ Finset.mem_univ _
        rcases Finset.mem_map.mp hi with ⟨j, hj, hji⟩
        have : j = i := e.symm.injective hji
        simpa [this] using hj
      have hcut_nat := closedV_two_cut hr Sc hne_c hproper_c
      have hcut_eq : (∑ i ∈ S, ∑ j ∈ univ \ S, x i j) =
          ((∑ u ∈ Sc, ∑ v ∈ univ \ Sc, if closedEdge r r u v then (1 : ℕ) else 0 : ℕ) : ℝ) *
            (1 / 2 : ℝ) := by
        have hsdiff : (univ \ S).map e.symm.toEmbedding = univ \ Sc := by
          ext v
          simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Equiv.toEmbedding_apply, Sc]
          constructor
          · rintro ⟨j, hj, rfl⟩ ⟨i, hi, hij⟩
            exact hj (e.symm.injective hij ▸ hi)
          · intro hv
            refine ⟨e v, fun h => hv ⟨e v, h, e.symm_apply_apply v⟩, e.symm_apply_apply v⟩
        have hmap : (∑ i ∈ S, ∑ j ∈ univ \ S, x i j) =
            ∑ u ∈ Sc, ∑ v ∈ univ \ Sc, if closedEdge r r u v then (1 / 2 : ℝ) else 0 := by
          rw [← hsdiff, Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_map]
          rfl
        rw [hmap]
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [hcut_eq]
      have hcut_r : (2 : ℝ) ≤
          ((∑ u ∈ Sc, ∑ v ∈ univ \ Sc, if closedEdge r r u v then (1 : ℕ) else 0 : ℕ) : ℝ) := by
        exact_mod_cast hcut_nat
      linarith
  · unfold lpCost
    let i0 : Fin n := e ClosedV.root
    let j0 : Fin n := e (ClosedV.sub ⟨0, by omega⟩ (srcV r r))
    have hedge : closedEdge r r (e.symm i0) (e.symm j0) := by
      simp [closedEdgeB, i0, j0, closedEdge]
    have hne : e.symm i0 ≠ e.symm j0 := by
      simp [i0, j0]
    have hdist : (1 : ℝ) ≤ c i0 j0 := by
      change (1 : ℝ) ≤ (closedDist (e.symm i0) (e.symm j0) : ℝ)
      exact_mod_cast closedDist_pos_of_ne (by omega) hne
    have hterm : (1 / 2 : ℝ) ≤ c i0 j0 * x i0 j0 := by
      have hx : x i0 j0 = (1 / 2 : ℝ) := by simp [x, hedge]
      rw [hx]
      linarith
    have hle1 : c i0 j0 * x i0 j0 ≤ ∑ j : Fin n, c i0 j * x i0 j :=
      Finset.single_le_sum (f := fun j => c i0 j * x i0 j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (by simp only [x]; split_ifs <;> norm_num))
        (Finset.mem_univ j0)
    have hle2 : (∑ j : Fin n, c i0 j * x i0 j) ≤ ∑ i : Fin n, ∑ j : Fin n, c i j * x i j :=
      Finset.single_le_sum (f := fun i => ∑ j : Fin n, c i j * x i j)
        (fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (Nat.cast_nonneg _) (by simp only [x]; split_ifs <;> norm_num))
        (Finset.mem_univ i0)
    linarith
  · intro σ ⟨hcyc, hsupp⟩
    have hlp_le : lpCost c x ≤ ((r + 1) * (r + 1) * r ^ r : ℝ) := by
      unfold lpCost
      have hrew : (∑ i : Fin n, ∑ j : Fin n, c i j * x i j) =
          ∑ u : ClosedV r r, ∑ v : ClosedV r r,
            (closedDist u v : ℝ) * (if closedEdge r r u v then (1 / 2 : ℝ) else 0) := by
        simp only [c, x]
        calc ∑ i : Fin n, ∑ j : Fin n,
              (closedDist (e.symm i) (e.symm j) : ℝ) *
                (if closedEdge r r (e.symm i) (e.symm j) then (1 / 2 : ℝ) else 0)
            = ∑ i : Fin n, ∑ v : ClosedV r r,
              (closedDist (e.symm i) v : ℝ) *
                (if closedEdge r r (e.symm i) v then (1 / 2 : ℝ) else 0) :=
              Finset.sum_congr rfl fun i _ =>
                Equiv.sum_comp e.symm (fun v : ClosedV r r =>
                  (closedDist (e.symm i) v : ℝ) *
                    (if closedEdge r r (e.symm i) v then (1 / 2 : ℝ) else 0))
          _ = _ := Equiv.sum_comp e.symm (fun u : ClosedV r r =>
              ∑ v : ClosedV r r,
                (closedDist u v : ℝ) * (if closedEdge r r u v then (1 / 2 : ℝ) else 0))
      rw [hrew]
      have hterm_le : ∀ u v : ClosedV r r,
          (closedDist u v : ℝ) * (if closedEdge r r u v then (1 / 2 : ℝ) else 0) ≤
            ((if closedEdge r r u v then closedWeight r r u v else 0 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
        intro u v
        by_cases h : closedEdge r r u v
        · have hd : (closedDist u v : ℝ) ≤ (closedWeight r r u v : ℝ) := by
            exact_mod_cast closedDist_le_edge h
          have h1 : (if closedEdge r r u v then (1 / 2 : ℝ) else 0) = 1 / 2 := by simp [h]
          have h2 : (if closedEdge r r u v then closedWeight r r u v else 0) =
              closedWeight r r u v := by simp [h]
          rw [h1, h2]
          linarith
        · have h1 : (if closedEdge r r u v then (1 / 2 : ℝ) else 0) = 0 := by simp [h]
          have h2 : (if closedEdge r r u v then closedWeight r r u v else 0) = 0 := by simp [h]
          rw [h1, h2]
          norm_num
      have hsum_le : (∑ u : ClosedV r r, ∑ v : ClosedV r r,
            (closedDist u v : ℝ) * (if closedEdge r r u v then (1 / 2 : ℝ) else 0)) ≤
          ((∑ u : ClosedV r r, ∑ v : ClosedV r r,
            if closedEdge r r u v then closedWeight r r u v else 0 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
        calc _ ≤ ∑ u : ClosedV r r, ∑ v : ClosedV r r,
              ((if closedEdge r r u v then closedWeight r r u v else 0 : ℕ) : ℝ) * (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm_le u v
          _ = _ := by
              push_cast
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
      rw [closedV_edge_weight_sum hr] at hsum_le
      have heq_r : ((2 * (r + 1) * (r + 1) * r ^ r : ℕ) : ℝ) * (1 / 2 : ℝ) =
          ((r + 1) * (r + 1) * r ^ r : ℝ) := by
        push_cast
        ring
      linarith
    let σc : Equiv.Perm (ClosedV r r) := e.symm.permCongr σ
    have hσc_apply : ∀ u : ClosedV r r, σc u = e.symm (σ (e u)) := by
      intro u
      simp [σc, Equiv.permCongr_apply]
    have hcyc_c : σc.IsCycle := by
      rcases hcyc with ⟨x0, hx0, hsame⟩
      refine ⟨e.symm x0, ?_, ?_⟩
      · rw [hσc_apply, e.apply_symm_apply]
        intro heq
        exact hx0 (e.symm.injective heq)
      · intro y hy
        have hσy : σ (e y) ≠ e y := by
          intro heq
          apply hy
          rw [hσc_apply, heq, e.symm_apply_apply]
        obtain ⟨z, hz⟩ := hsame hσy
        refine ⟨z, ?_⟩
        have hσc_inv : ∀ u : ClosedV r r, σc⁻¹ u = e.symm (σ⁻¹ (e u)) := by
          intro u
          have hc1 : σc (σc⁻¹ u) = u := by simp
          have hσ1 : σ (σ⁻¹ (e u)) = e u := by simp
          apply σc.injective
          rw [hc1, hσc_apply, e.apply_symm_apply, hσ1, e.symm_apply_apply]
        have hpow : ∀ m : ℤ, (σc ^ m) (e.symm x0) = e.symm ((σ ^ m) x0) := by
          intro m
          induction m using Int.induction_on with
          | zero => simp
          | succ k ih =>
            rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply,
              ih, hσc_apply, e.apply_symm_apply, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          | pred k ih =>
            rw [show -(k : ℤ) - 1 = (-1 : ℤ) + -(k : ℤ) by omega, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply, ih, hσc_inv, e.apply_symm_apply, zpow_add, zpow_neg_one,
              Equiv.Perm.mul_apply]
        rw [hpow z, hz, e.symm_apply_apply]
    have hsupp_c : σc.support = univ := by
      ext u
      simp only [Finset.mem_univ, iff_true, Equiv.Perm.mem_support, hσc_apply]
      intro hEq
      have h1 : σ (e u) = e u := by
        have := congrArg e hEq
        simpa using this
      have hm : e u ∈ σ.support := hsupp.symm ▸ Finset.mem_univ _
      exact Equiv.Perm.mem_support.mp hm h1
    have htour_nat := tour_cost_lower_bound hr (by omega) σc hcyc_c hsupp_c
    have htour_eq : tourCost c σ = ((∑ u : ClosedV r r, closedDist u (σc u) : ℕ) : ℝ) := by
      unfold tourCost
      push_cast
      have h1 := Equiv.sum_comp e (fun i => c i (σ i))
      rw [← h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [c, hσc_apply, Equiv.symm_apply_apply]
    have htour_lb : (cgkB r (r + 1) : ℝ) ≤ tourCost c σ := by
      rw [htour_eq]
      exact_mod_cast htour_nat
    have hcgkB_eq : (cgkB r (r + 1) : ℝ) = ((2 * (r : ℝ) ^ 2 - (r : ℝ) + 3) * (r : ℝ) ^ r) := by
      have hr2 : r + 1 = (r - 1) + 2 := by omega
      rw [hr2, cgkB, show r - 1 + 1 = r by omega]
      have hsub2 : ((2 * r - 2 : ℕ) : ℝ) = 2 * (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hsub2]
      push_cast
      ring
    have hlp_nonneg : 0 ≤ lpCost c x := by
      unfold lpCost
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (by simp only [x]; split_ifs <;> norm_num)
    by_cases h2ε : 2 - ε ≤ 0
    · have htour_nn : 0 ≤ tourCost c σ :=
        Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      have hmul_np : (2 - ε) * lpCost c x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2ε hlp_nonneg
      linarith
    · push Not at h2ε
      have hstep1 : (2 - ε) * lpCost c x ≤ (2 - ε) * ((r + 1) * (r + 1) * (r : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left hlp_le h2ε.le
      have hr_pos : (0 : ℝ) < (r : ℝ) ^ r := by positivity
      have hpoly : (2 - ε) * ((r + 1 : ℝ) * (r + 1)) ≤ 2 * (r : ℝ) ^ 2 - (r : ℝ) + 3 := by
        have hr_ge3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have h1 : 5 * (r : ℝ) - 1 ≤ ε * ((r : ℝ) + 1) * ((r : ℝ) + 1) := by nlinarith
        nlinarith
      have hstep2 : (2 - ε) * ((r + 1 : ℝ) * (r + 1) * (r : ℝ) ^ r) ≤
          (2 * (r : ℝ) ^ 2 - (r : ℝ) + 3) * (r : ℝ) ^ r := by
        calc (2 - ε) * ((r + 1 : ℝ) * (r + 1) * (r : ℝ) ^ r)
            = ((2 - ε) * ((r + 1 : ℝ) * (r + 1))) * (r : ℝ) ^ r := by ring
          _ ≤ (2 * (r : ℝ) ^ 2 - (r : ℝ) + 3) * (r : ℝ) ^ r :=
              mul_le_mul_of_nonneg_right hpoly hr_pos.le
      linarith
