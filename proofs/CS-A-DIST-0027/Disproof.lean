import Boundless.Problems.ReserveLean.W25ArchParityRadiusOne
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Sort
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Order.Monotone.Basic

namespace BRScratch0027
open Reserve.W25.ParityRadiusOne



/-! Infinite Ramsey for strictly increasing K-tuples, and finite multicolour triangle Ramsey. -/

theorem ramsey_inf (K : ℕ) : ∀ {C : Type} [Finite C] (col : (Fin K → ℕ) → C) (S : Set ℕ),
    S.Infinite → ∃ T ⊆ S, T.Infinite ∧ ∃ c : C, ∀ e : Fin K → ℕ, StrictMono e →
      (∀ i, e i ∈ T) → col e = c := by
  induction K with
  | zero =>
    intro C _ col S hS
    refine ⟨S, le_rfl, hS, col Fin.elim0, fun e _ _ => ?_⟩
    congr 1; funext i; exact i.elim0
  | succ K ih =>
    intro C _ col S hS
    classical
    -- one step: from an infinite set U, pick a = min U, then homogenise the link of a
    have step : ∀ U : {U : Set ℕ // U.Infinite}, ∃ a : ℕ, ∃ U' : {U : Set ℕ // U.Infinite},
        ∃ c : C, a ∈ U.1 ∧ U'.1 ⊆ U.1 ∧ (∀ x ∈ U'.1, a < x) ∧
        ∀ e : Fin K → ℕ, StrictMono e → (∀ i, e i ∈ U'.1) → col (Fin.cons a e) = c := by
      intro U
      obtain ⟨a, ha⟩ := U.2.nonempty
      have hU' : {x | x ∈ U.1 ∧ a < x}.Infinite := by
        have : {x | x ∈ U.1 ∧ a < x} = U.1 \ Set.Iic a := by
          ext x; simp [not_le]
        rw [this]; exact U.2.sdiff (Set.finite_Iic a)
      obtain ⟨T, hT, hTi, c, hc⟩ := ih (fun e => col (Fin.cons a e)) _ hU'
      exact ⟨a, ⟨T, hTi⟩, c, ha, fun x hx => (hT hx).1, fun x hx => (hT hx).2, hc⟩
    choose pt nxt clr hpt hsub hgt hcol using step
    let U : ℕ → {U : Set ℕ // U.Infinite} := fun n => nxt^[n] ⟨S, hS⟩
    have hUs : ∀ n, U (n+1) = nxt (U n) := fun n => Function.iterate_succ_apply' _ _ _
    let a : ℕ → ℕ := fun n => pt (U n)
    have hanti : ∀ n m, n ≤ m → (U m).1 ⊆ (U n).1 := by
      intro n m h
      induction h with
      | refl => exact le_rfl
      | step _ ih2 => rw [hUs]; exact (hsub _).trans ih2
    have hamono : StrictMono a := by
      apply strictMono_nat_of_lt_succ
      intro n
      have h1 : a (n+1) ∈ (U (n+1)).1 := hpt _
      rw [hUs] at h1
      exact hgt _ _ h1
    obtain ⟨c0, hc0⟩ := Finite.exists_infinite_fiber (fun n => clr (U n))
    let I : Set ℕ := (fun n => clr (U n)) ⁻¹' {c0}
    have hIinf : I.Infinite := Set.infinite_coe_iff.mp hc0
    refine ⟨a '' I, ?_, hIinf.image hamono.injective.injOn, c0, ?_⟩
    · rintro _ ⟨n, _, rfl⟩
      exact hanti 0 n (Nat.zero_le _) (hpt _)
    · intro e he hT
      obtain ⟨n, hnI, hn⟩ := hT 0
      have htail : ∀ i, Fin.tail e i ∈ (U (n+1)).1 := by
        intro i
        obtain ⟨m, _, hm⟩ := hT i.succ
        have hlt : a n < a m := by
          rw [hn, hm]; exact he (Fin.succ_pos i)
        have hnm : n + 1 ≤ m := hamono.lt_iff_lt.mp hlt
        have h5 := hanti _ _ hnm (hpt (U m))
        show e i.succ ∈ (U (n+1)).1
        rw [← hm]; exact h5
      have htm : StrictMono (Fin.tail e) := fun i j hij => he (Fin.succ_lt_succ_iff.mpr hij)
      have := hcol (U n) (Fin.tail e) htm (by rw [← hUs]; exact htail)
      rw [← Fin.cons_self_tail e, ← hn]
      rw [show (pt (U n)) = a n from rfl] at this
      rw [this]
      exact hnI

theorem ramsey_tri (C : ℕ) : ∃ N : ℕ, ∀ (P : Finset ℕ), P.card ≤ C → ∀ V : Finset ℕ, N ≤ V.card →
    ∀ col : ℕ → ℕ → ℕ, (∀ x ∈ V, ∀ y ∈ V, x < y → col x y ∈ P) →
    ∃ x ∈ V, ∃ y ∈ V, ∃ w ∈ V, x < y ∧ y < w ∧ col x y = col y w ∧ col x y = col x w := by
  induction C with
  | zero =>
    refine ⟨2, fun P hP V hV col hcol => ?_⟩
    have hP0 : P = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hP)
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < V.card)
    rcases lt_or_gt_of_ne hxy with h | h
    · have := hcol x hx y hy h; simp [hP0] at this
    · have := hcol y hy x hx h; simp [hP0] at this
  | succ C ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨(C+1) * N + 2, fun P hP V hV col hcol => ?_⟩
    classical
    have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
    set a0 := V.min' hVne
    set W := V.erase a0
    have hW : (C+1) * N + 1 ≤ W.card := by
      rw [Finset.card_erase_of_mem (V.min'_mem hVne)]; omega
    have hWgt : ∀ x ∈ W, a0 < x := by
      intro x hx
      exact lt_of_le_of_ne (V.min'_le x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm
    have hmaps : ∀ x ∈ W, col a0 x ∈ P := fun x hx =>
      hcol a0 (V.min'_mem hVne) x (Finset.mem_of_mem_erase hx) (hWgt x hx)
    have hPne : P.Nonempty := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      exact ⟨_, hmaps x hx⟩
    obtain ⟨c, hcP, hcF⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps hPne
      (by
        calc P.card * N ≤ (C+1) * N := Nat.mul_le_mul_right _ hP
          _ ≤ W.card := by omega)
    set F := W.filter fun x => col a0 x = c
    have hFV : F ⊆ V := fun x hx => Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
    by_cases hex : ∃ x ∈ F, ∃ y ∈ F, x < y ∧ col x y = c
    · obtain ⟨x, hx, y, hy, hxy, hc⟩ := hex
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      exact ⟨a0, V.min'_mem hVne, x, hFV hx, y, hFV hy, hWgt x hx'.1, hxy,
        by rw [hx'.2, hc], by rw [hx'.2, hy'.2]⟩
    · push Not at hex
      obtain ⟨x, hx, y, hy, w, hw, h1, h2, h3, h4⟩ := hN (P.erase c)
        (by rw [Finset.card_erase_of_mem hcP]; omega) F hcF col
        (fun x hx y hy hxy => Finset.mem_erase.mpr ⟨hex x hx y hy hxy,
          hcol x (hFV hx) y (hFV hy) hxy⟩)
      exact ⟨x, hFV hx, y, hFV hy, w, hFV hw, h1, h2, h3, h4⟩




noncomputable def canon (s : Finset (ℕ × ℕ)) : List (ℕ × ℕ) :=
  s.toList.mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem pairwise_lt_of_sorted {m : List (ℕ × ℕ)}
    (hs : m.Pairwise (fun a b => decide (a.1 ≤ b.1) = true)) (hk : (m.map Prod.fst).Nodup) :
    m.Pairwise (fun a b => a.1 < b.1) := by
  have hne : m.Pairwise (fun a b => a.1 ≠ b.1) := List.pairwise_map.mp hk
  exact (hs.and hne).imp fun h => lt_of_le_of_ne (of_decide_eq_true h.1) h.2

theorem mergeSort_eq_of_perm {l1 l2 : List (ℕ × ℕ)} (hp : l1.Perm l2)
    (hk : (l1.map Prod.fst).Nodup) :
    l1.mergeSort (fun a b => decide (a.1 ≤ b.1)) = l2.mergeSort (fun a b => decide (a.1 ≤ b.1)) := by
  have trans : ∀ a b c : ℕ × ℕ, decide (a.1 ≤ b.1) = true → decide (b.1 ≤ c.1) = true →
      decide (a.1 ≤ c.1) = true := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
  have total : ∀ a b : ℕ × ℕ, (!decide (a.1 ≤ b.1)) = true → decide (b.1 ≤ a.1) = true := by
    intro a b h; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at *
    omega
  have p1 := List.mergeSort_perm l1 (fun a b => decide (a.1 ≤ b.1))
  have p2 := List.mergeSort_perm l2 (fun a b => decide (a.1 ≤ b.1))
  have total' : ∀ a b : ℕ × ℕ, (decide (a.1 ≤ b.1) || decide (b.1 ≤ a.1)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have s1 := List.pairwise_mergeSort trans total' l1
  have s2 := List.pairwise_mergeSort trans total' l2
  have k1 : ((l1.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.fst).Nodup :=
    (p1.map Prod.fst).nodup_iff.mpr hk
  have k2 : ((l2.mergeSort (fun a b => decide (a.1 ≤ b.1))).map Prod.fst).Nodup :=
    ((p2.trans hp.symm).map Prod.fst).nodup_iff.mpr hk
  exact List.Perm.eq_of_pairwise (le := fun a b : ℕ × ℕ => a.1 < b.1)
    (fun a b _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _))
    (pairwise_lt_of_sorted s1 k1) (pairwise_lt_of_sorted s2 k2) (p1.trans (hp.trans p2.symm))

theorem mem_fi {α : Type} [Fintype α] [DecidableEq α] (F : α → Bool) (G : α → ℕ × ℕ)
    (p : ℕ × ℕ) : p ∈ (Finset.univ.filter fun w => F w = true).image G ↔
      ∃ w, F w = true ∧ G w = p := by
  simp

theorem rtg_map {α β : Type} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → p (f a) (f b)) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen p (f a) (f b) := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

theorem rtg_symm {α : Type} {r : α → α → Prop} (hs : ∀ a b, r a b → r b a) {a b : α}
    (hab : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih

def nbrs {n : ℕ} (g : Graph n) (ids labels : Fin n → ℕ) (u : Fin n) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun v => g.adj u v = true).image fun v => (ids v, labels v)

theorem view_eq {n : ℕ} (g : Graph n) (ids labels : Fin n → ℕ)
    (hinj : ∀ u v, ids u = ids v → u = v) (u : Fin n) :
    view g ids labels u = ⟨ids u, labels u, canon (nbrs g ids labels u)⟩ := by
  simp only [view, canon]
  congr 1
  have hkey : ((((List.finRange n).filter fun v => g.adj u v).map
      fun v => (ids v, labels v)).map Prod.fst).Nodup := by
    rw [List.map_map]
    exact ((List.nodup_finRange n).filter _).map (fun a b h => hinj a b h)
  apply mergeSort_eq_of_perm _ hkey
  apply List.perm_of_nodup_nodup_toFinset_eq (List.Nodup.of_map _ hkey) (Finset.nodup_toList _)
  ext p
  rw [List.mem_toFinset, List.mem_toFinset, Finset.mem_toList]
  simp only [nbrs]
  rw [mem_fi]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]

structure Inst where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  adj : V → V → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ u, adj u u = false
  id : V → ℕ
  id_inj : ∀ u v, id u = id v → u = v
  id_pos : ∀ u, 1 ≤ id u
  id_le : ∀ u, id u ≤ Fintype.card V ^ 3
  root : V
  conn : ∀ v, Relation.ReflTransGen (fun a b => adj a b = true) v root

instance instFintypeInstV (I : Inst) : Fintype I.V := I.fin
instance instDecEqInstV (I : Inst) : DecidableEq I.V := I.dec

def Inst.nbr (I : Inst) (lab : I.V → ℕ) (v : I.V) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun w => I.adj v w = true).image fun w => (I.id w, lab w)

def Acc (verify : Verifier) (I : Inst) (lab : I.V → ℕ) (v : I.V) : Prop :=
  verify ⟨I.id v, lab v, canon (I.nbr lab v)⟩ = true

theorem walk_of_rtg {n : ℕ} (g : Graph n) {u v : Fin n}
    (h : Relation.ReflTransGen (fun a b => g.adj a b = true) u v) :
    ∃ p : List (Fin n), p.head? = some u ∧ p.getLast? = some v ∧ Walk g p := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[v], rfl, rfl, trivial⟩
  | head hab _ ih =>
    obtain ⟨p, hh, hl, hw⟩ := ih
    match p, hh, hl, hw with
    | w :: rest, hh, hl, hw =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      refine ⟨_ :: w :: rest, rfl, ?_, ⟨hab, hw⟩⟩
      rw [List.getLast?_cons_cons]; exact hl

noncomputable def Inst.toGraph (I : Inst) : Graph (Fintype.card I.V) where
  adj u v := I.adj ((Fintype.equivFin I.V).symm u) ((Fintype.equivFin I.V).symm v)
  symmetric _ _ := I.symm _ _
  loopless _ := I.irrefl _

theorem Inst.connected (I : Inst) : Connected I.toGraph := by
  have hr : ∀ u, Relation.ReflTransGen (fun a b => I.toGraph.adj a b = true) u
      (Fintype.equivFin I.V I.root) := by
    intro u
    have := rtg_map (p := fun a b => I.toGraph.adj a b = true) (Fintype.equivFin I.V)
      (fun a b h => by
        show I.adj ((Fintype.equivFin I.V).symm (Fintype.equivFin I.V a))
          ((Fintype.equivFin I.V).symm (Fintype.equivFin I.V b)) = true
        simpa using h) (I.conn ((Fintype.equivFin I.V).symm u))
    simpa using this
  have hsymm : ∀ a b, I.toGraph.adj a b = true → I.toGraph.adj b a = true := by
    intro a b h; rw [I.toGraph.symmetric]; exact h
  intro u v
  exact walk_of_rtg _ ((hr u).trans (rtg_symm hsymm (hr v)))

theorem Inst.nbrs_eq (I : Inst) (labels : Fin (Fintype.card I.V) → ℕ)
    (u : Fin (Fintype.card I.V)) :
    nbrs I.toGraph (fun u => I.id ((Fintype.equivFin I.V).symm u)) labels u =
    I.nbr (fun v => labels (Fintype.equivFin I.V v)) ((Fintype.equivFin I.V).symm u) := by
  ext p
  simp only [nbrs, Inst.nbr]
  rw [mem_fi, mem_fi]
  constructor
  · rintro ⟨v, h, rfl⟩
    exact ⟨_, h, by simp⟩
  · rintro ⟨w, h, rfl⟩
    refine ⟨Fintype.equivFin I.V w, ?_, by simp⟩
    show I.adj ((Fintype.equivFin I.V).symm u) ((Fintype.equivFin I.V).symm
      (Fintype.equivFin I.V w)) = true
    simpa using h

theorem Inst.nbrs_eq2 (I : Inst) (lab : I.V → ℕ) (u : Fin (Fintype.card I.V)) :
    nbrs I.toGraph (fun u => I.id ((Fintype.equivFin I.V).symm u))
      (fun u => lab ((Fintype.equivFin I.V).symm u)) u = I.nbr lab ((Fintype.equivFin I.V).symm u) := by
  rw [Inst.nbrs_eq]
  congr 1
  funext v
  simp

def Body (c b : ℕ) (verify : Verifier) : Prop :=
  ∀ n : Nat, 1 ≤ n → ∀ g : Graph n, Connected g →
      ∀ ids : Fin n → Nat, Identifiers c ids →
        ((n % 2 = 0 → ∃ labels : Fin n → Nat,
            (∀ u, labels u < 2 ^ b) ∧
            ∀ u, verify (view g ids labels u) = true) ∧
         (n % 2 = 1 → ∀ labels : Fin n → Nat,
            ∃ u, verify (view g ids labels u) = false))

theorem interface (b : ℕ) (verify : Verifier) (h : Body 3 b verify) :
    (∀ I : Inst, Fintype.card I.V % 2 = 0 → ∃ lab : I.V → ℕ, (∀ v, lab v < 2 ^ b) ∧
        ∀ v, Acc verify I lab v) ∧
    (∀ I : Inst, Fintype.card I.V % 2 = 1 → ∀ lab : I.V → ℕ, ¬ ∀ v, Acc verify I lab v) := by
  have prep : ∀ I : Inst, 1 ≤ Fintype.card I.V ∧
      Identifiers 3 (fun u => I.id ((Fintype.equivFin I.V).symm u)) := by
    intro I
    refine ⟨Fintype.card_pos_iff.mpr ⟨I.root⟩, fun u => ⟨I.id_pos _, I.id_le _⟩, ?_⟩
    intro u v huv
    exact (Fintype.equivFin I.V).symm.injective (I.id_inj _ _ huv)
  have hinj : ∀ I : Inst, ∀ u v : Fin (Fintype.card I.V),
      I.id ((Fintype.equivFin I.V).symm u) = I.id ((Fintype.equivFin I.V).symm v) → u = v :=
    fun I u v huv => (Fintype.equivFin I.V).symm.injective (I.id_inj _ _ huv)
  constructor
  · intro I hev
    obtain ⟨labels, hlt, hacc⟩ := (h _ (prep I).1 I.toGraph I.connected _ (prep I).2).1 hev
    refine ⟨fun v => labels (Fintype.equivFin I.V v), fun v => hlt _, fun v => ?_⟩
    have := hacc (Fintype.equivFin I.V v)
    rw [view_eq _ _ _ (hinj I), Inst.nbrs_eq] at this
    simp only [Equiv.symm_apply_apply] at this
    exact this
  · intro I hodd lab hall
    obtain ⟨u, hu⟩ := (h _ (prep I).1 I.toGraph I.connected _ (prep I).2).2 hodd
      (fun u => lab ((Fintype.equivFin I.V).symm u))
    rw [view_eq _ _ _ (hinj I), Inst.nbrs_eq2 I lab] at hu
    have h3 := hall ((Fintype.equivFin I.V).symm u)
    simp only [Acc] at h3
    rw [show verify ⟨I.id ((Fintype.equivFin I.V).symm u), lab ((Fintype.equivFin I.V).symm u),
      canon (I.nbr lab ((Fintype.equivFin I.V).symm u))⟩ = false from hu] at h3
    exact Bool.noConfusion h3





section glue
variable (I1 I2 : Inst) (y1 : I1.V) (y2 : I2.V)

abbrev GV := I1.V ⊕ {w : I2.V // w ≠ y2}

def gadj : GV I1 I2 y2 → GV I1 I2 y2 → Bool
  | Sum.inl a, Sum.inl b => I1.adj a b
  | Sum.inr a, Sum.inr b => I2.adj a.1 b.1
  | Sum.inl a, Sum.inr b => decide (a = y1) && I2.adj y2 b.1
  | Sum.inr a, Sum.inl b => decide (b = y1) && I2.adj y2 a.1

def gid : GV I1 I2 y2 → ℕ
  | Sum.inl a => I1.id a
  | Sum.inr b => I2.id b.1

def glab (lab1 : I1.V → ℕ) (lab2 : I2.V → ℕ) : GV I1 I2 y2 → ℕ
  | Sum.inl a => lab1 a
  | Sum.inr b => lab2 b.1

theorem card_GV : Fintype.card (GV I1 I2 y2) = Fintype.card I1.V + (Fintype.card I2.V - 1) := by
  rw [Fintype.card_sum]
  congr 1
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

theorem card1_pos : 1 ≤ Fintype.card I1.V := Fintype.card_pos_iff.mpr ⟨I1.root⟩

def glue (hdisj : ∀ a b, I1.id a = I2.id b → a = y1 ∧ b = y2)
    (r2 : {w : I2.V // w ≠ y2}) (hr2 : I2.adj y2 r2.1 = true)
    (hc2 : ∀ b : {w : I2.V // w ≠ y2},
      Relation.ReflTransGen (fun a b : {w : I2.V // w ≠ y2} => I2.adj a.1 b.1 = true) b r2) :
    Inst where
  V := GV I1 I2 y2
  adj := gadj I1 I2 y1 y2
  symm := by
    rintro (a | a) (b | b) <;> simp [gadj, I1.symm, I2.symm]
  irrefl := by
    rintro (a | a) <;> simp [gadj, I1.irrefl, I2.irrefl]
  id := gid I1 I2 y2
  id_inj := by
    rintro (a | a) (b | b) h <;> simp only [gid] at h
    · rw [I1.id_inj _ _ h]
    · exact absurd (hdisj a b.1 h).2 b.2
    · exact absurd (hdisj b a.1 h.symm).2 a.2
    · rw [Subtype.ext (I2.id_inj _ _ h)]
  id_pos := by rintro (a | a) <;> simp only [gid] <;> apply Inst.id_pos
  id_le := by
    have h1 := card1_pos I1
    have h2 := card1_pos I2
    have hc := card_GV I1 I2 y2
    rintro (a | a) <;> simp only [gid]
    · exact (I1.id_le a).trans (Nat.pow_le_pow_left (by omega) 3)
    · exact (I2.id_le a.1).trans (Nat.pow_le_pow_left (by omega) 3)
  root := Sum.inl I1.root
  conn := by
    have hl : ∀ a, Relation.ReflTransGen (fun u v => gadj I1 I2 y1 y2 u v = true)
        (Sum.inl a) (Sum.inl I1.root) := fun a =>
      rtg_map (p := fun u v => gadj I1 I2 y1 y2 u v = true) Sum.inl (fun u v h => h) (I1.conn a)
    rintro (a | b)
    · exact hl a
    · have h1 := rtg_map (p := fun u v => gadj I1 I2 y1 y2 u v = true)
        (fun w => (Sum.inr w : GV I1 I2 y2)) (fun u v h => h) (hc2 b)
      refine h1.trans (Relation.ReflTransGen.head ?_ (hl y1))
      simp [gadj, hr2]

theorem nbr_inl (lab1 : I1.V → ℕ) (lab2 : I2.V → ℕ) (a : I1.V) (ha : a ≠ y1) :
    ((Finset.univ.filter fun w => gadj I1 I2 y1 y2 (Sum.inl a) w = true).image
      fun w => (gid I1 I2 y2 w, glab I1 I2 y2 lab1 lab2 w)) = I1.nbr lab1 a := by
  ext p
  simp only [Inst.nbr]
  rw [mem_fi, mem_fi]
  constructor
  · rintro ⟨w | w, h, rfl⟩
    · exact ⟨w, h, rfl⟩
    · simp [gadj, ha] at h
  · rintro ⟨w, h, rfl⟩; exact ⟨Sum.inl w, h, rfl⟩

theorem nbr_inr (lab1 : I1.V → ℕ) (lab2 : I2.V → ℕ) (hid : I1.id y1 = I2.id y2)
    (hlab : lab1 y1 = lab2 y2) (b : {w : I2.V // w ≠ y2}) :
    ((Finset.univ.filter fun w => gadj I1 I2 y1 y2 (Sum.inr b) w = true).image
      fun w => (gid I1 I2 y2 w, glab I1 I2 y2 lab1 lab2 w)) = I2.nbr lab2 b.1 := by
  ext p
  simp only [Inst.nbr]
  rw [mem_fi, mem_fi]
  constructor
  · rintro ⟨w | w, h, rfl⟩
    · simp only [gadj, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨y2, by rw [I2.symm]; exact h, by simp only [gid, glab]; rw [hid, hlab]⟩
    · exact ⟨w.1, h, rfl⟩
  · rintro ⟨w, h, rfl⟩
    by_cases hw : w = y2
    · subst hw
      refine ⟨Sum.inl y1, ?_, ?_⟩
      · simp only [gadj, decide_true, Bool.true_and]; rw [I2.symm]; exact h
      · simp only [gid, glab]; rw [hid, hlab]
    · exact ⟨Sum.inr ⟨w, hw⟩, h, rfl⟩

theorem nbr_y1 (lab1 : I1.V → ℕ) (lab2 : I2.V → ℕ) :
    ((Finset.univ.filter fun w => gadj I1 I2 y1 y2 (Sum.inl y1) w = true).image
      fun w => (gid I1 I2 y2 w, glab I1 I2 y2 lab1 lab2 w)) =
      I1.nbr lab1 y1 ∪ I2.nbr lab2 y2 := by
  ext p
  rw [Finset.mem_union]
  simp only [Inst.nbr]
  rw [mem_fi, mem_fi, mem_fi]
  constructor
  · rintro ⟨w | w, h, rfl⟩
    · left; exact ⟨w, h, rfl⟩
    · simp only [gadj, decide_true, Bool.true_and] at h
      right; exact ⟨w.1, h, rfl⟩
  · rintro (⟨w, h, rfl⟩ | ⟨w, h, rfl⟩)
    · exact ⟨Sum.inl w, h, rfl⟩
    · have hw : w ≠ y2 := by rintro rfl; rw [I2.irrefl] at h; exact Bool.noConfusion h
      exact ⟨Sum.inr ⟨w, hw⟩, by simp only [gadj, decide_true, Bool.true_and]; exact h, rfl⟩

end glue

theorem glue_false (verify : Verifier)
    (snd : ∀ I : Inst, Fintype.card I.V % 2 = 1 → ∀ lab : I.V → ℕ, ¬ ∀ v, Acc verify I lab v)
    (I1 I2 I3 : Inst) (y1 : I1.V) (y2 : I2.V) (y3 : I3.V)
    (lab1 : I1.V → ℕ) (lab2 : I2.V → ℕ) (lab3 : I3.V → ℕ)
    (acc1 : ∀ v, Acc verify I1 lab1 v) (acc2 : ∀ v, Acc verify I2 lab2 v)
    (acc3 : ∀ v, Acc verify I3 lab3 v)
    (hev1 : Fintype.card I1.V % 2 = 0) (hev2 : Fintype.card I2.V % 2 = 0)
    (hid : I1.id y1 = I2.id y2) (hdisj : ∀ a b, I1.id a = I2.id b → a = y1 ∧ b = y2)
    (hlab : lab1 y1 = lab2 y2)
    (h3id : I3.id y3 = I1.id y1) (h3lab : lab3 y3 = lab1 y1)
    (h3nbr : I3.nbr lab3 y3 = I1.nbr lab1 y1 ∪ I2.nbr lab2 y2)
    (r2 : {w : I2.V // w ≠ y2}) (hr2 : I2.adj y2 r2.1 = true)
    (hc2 : ∀ b : {w : I2.V // w ≠ y2},
      Relation.ReflTransGen (fun a b : {w : I2.V // w ≠ y2} => I2.adj a.1 b.1 = true) b r2) :
    False := by
  let H := glue I1 I2 y1 y2 hdisj r2 hr2 hc2
  have hcard : Fintype.card H.V % 2 = 1 := by
    have := card_GV I1 I2 y2
    have h2 := card1_pos I2
    show Fintype.card (GV I1 I2 y2) % 2 = 1
    omega
  apply snd H hcard (glab I1 I2 y2 lab1 lab2)
  rintro (a | b)
  · by_cases ha : a = y1
    · rw [ha]
      have h5 := acc3 y3
      simp only [Acc, h3id, h3lab, h3nbr] at h5
      show verify ⟨I1.id y1, lab1 y1, canon ((Finset.univ.filter fun w =>
        gadj I1 I2 y1 y2 (Sum.inl y1) w = true).image
        fun w => (gid I1 I2 y2 w, glab I1 I2 y2 lab1 lab2 w))⟩ = true
      rw [nbr_y1 I1 I2 y1 y2 lab1 lab2]
      exact h5
    · have h5 := acc1 a
      simp only [Acc] at h5
      show verify ⟨I1.id a, lab1 a, canon ((Finset.univ.filter fun w =>
        gadj I1 I2 y1 y2 (Sum.inl a) w = true).image
        fun w => (gid I1 I2 y2 w, glab I1 I2 y2 lab1 lab2 w))⟩ = true
      rw [nbr_inl I1 I2 y1 y2 lab1 lab2 a ha]
      exact h5
  · have h5 := acc2 b.1
    simp only [Acc] at h5
    show verify ⟨I2.id b.1, lab2 b.1, canon ((Finset.univ.filter fun w =>
      gadj I1 I2 y1 y2 (Sum.inr b) w = true).image
      fun w => (gid I1 I2 y2 w, glab I1 I2 y2 lab1 lab2 w))⟩ = true
    rw [nbr_inr I1 I2 y1 y2 lab1 lab2 hid hlab b]
    exact h5





section construction
variable (t : ℕ)

abbrev Role := Fin t ⊕ {p : Fin (t+1) × Fin (t+1) // p.1 < p.2}

def KK : ℕ := t + (t+1)*(t+1) + 1

def posN : Role t → ℕ
  | Sum.inl r => r.val
  | Sum.inr p => t + p.1.2.val * (t+1) + (p.1.2.val - p.1.1.val)

theorem posN_lt (ρ : Role t) : posN t ρ < KK t := by
  rcases ρ with r | ⟨⟨a, b⟩, hab⟩
  · simp only [posN, KK]; have := r.2; nlinarith
  · simp only [posN, KK]
    have hb := b.2
    have h1 : b.val * (t+1) ≤ t * (t+1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : b.val - a.val ≤ t := by omega
    nlinarith

theorem divmod_uniq {t x y u w : ℕ} (hu : u ≤ t) (hw : w ≤ t)
    (h : x*(t+1)+u = y*(t+1)+w) : x = y ∧ u = w := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have : (x+1)*(t+1) ≤ y*(t+1) := Nat.mul_le_mul_right _ hxy
    rw [Nat.succ_mul] at this; omega
  · omega
  · have : (y+1)*(t+1) ≤ x*(t+1) := Nat.mul_le_mul_right _ hxy
    rw [Nat.succ_mul] at this; omega

theorem posN_inj (ρ ρ' : Role t) (h : posN t ρ = posN t ρ') : ρ = ρ' := by
  rcases ρ with r | ⟨⟨a, b⟩, hab⟩ <;> rcases ρ' with r' | ⟨⟨a', b'⟩, hab'⟩ <;>
    simp only [posN] at h
  · rw [Fin.ext h]
  · have := r.2; omega
  · have := r'.2; omega
  · have hb := b.2; have hb' := b'.2
    have hab1 : a.val < b.val := hab
    have hab2 : a'.val < b'.val := hab'
    obtain ⟨h1, h2⟩ := divmod_uniq (t := t) (x := b.val) (y := b'.val) (u := b.val - a.val)
      (w := b'.val - a'.val) (by omega) (by omega) (by omega)
    have ea : a = a' := Fin.ext (by omega)
    have eb : b = b' := Fin.ext h1
    subst ea; subst eb; rfl

def posF (ρ : Role t) : Fin (KK t) := ⟨posN t ρ, posN_lt t ρ⟩

theorem KK_pos : 0 < KK t := by unfold KK; omega

def lastF : Fin (KK t) := ⟨KK t - 1, by have := KK_pos t; omega⟩
def zeroF : Fin (KK t) := ⟨0, KK_pos t⟩

def padN (e : Fin (KK t) → ℕ) : ℕ := 2 * e (lastF t) + 4 + Fintype.card (Role t) % 2

abbrev VV (e : Fin (KK t) → ℕ) := Role t ⊕ Fin (padN t e)

def fadj (e : Fin (KK t) → ℕ) : VV t e → VV t e → Bool
  | Sum.inl (Sum.inl r), Sum.inl (Sum.inr p) => decide (p.1.1.val ≤ r.val ∧ r.val < p.1.2.val)
  | Sum.inl (Sum.inr p), Sum.inl (Sum.inl r) => decide (p.1.1.val ≤ r.val ∧ r.val < p.1.2.val)
  | Sum.inl (Sum.inl r), Sum.inr _ => decide (r.val = 0)
  | Sum.inr _, Sum.inl (Sum.inl r) => decide (r.val = 0)
  | _, _ => false

def fid (e : Fin (KK t) → ℕ) : VV t e → ℕ
  | Sum.inl ρ => 2 * e (posF t ρ) + 2
  | Sum.inr q => 2 * Nat.pair (e (zeroF t)) q.val + 1

variable (ht : 1 ≤ t)

def X0 : Fin t := ⟨0, ht⟩
def Ytop : {p : Fin (t+1) × Fin (t+1) // p.1 < p.2} :=
  ⟨(⟨0, by omega⟩, ⟨t, by omega⟩), by show 0 < t; omega⟩

theorem card_VV (e : Fin (KK t) → ℕ) :
    Fintype.card (VV t e) = Fintype.card (Role t) + padN t e := by
  rw [Fintype.card_sum, Fintype.card_fin]

include ht in
theorem card_role_pos : 1 ≤ Fintype.card (Role t) :=
  Fintype.card_pos_iff.mpr ⟨Sum.inl (X0 t ht)⟩

def inst (e : Fin (KK t) → ℕ) (he : StrictMono e) : Inst where
  V := VV t e
  adj := fadj t e
  symm := by
    rintro ((r | p) | q) ((r' | p') | q') <;> simp [fadj]
  irrefl := by
    rintro ((r | p) | q) <;> simp [fadj]
  id := fid t e
  id_inj := by
    rintro (ρ | q) (ρ' | q') h <;> simp only [fid] at h
    · have h1 : e (posF t ρ) = e (posF t ρ') := by omega
      have h2 := he.injective h1
      rw [posN_inj t ρ ρ' (congrArg Fin.val h2)]
    · omega
    · omega
    · have h1 : Nat.pair (e (zeroF t)) q.val = Nat.pair (e (zeroF t)) q'.val := by omega
      rw [Nat.pair_eq_pair] at h1
      rw [Fin.ext h1.2]
  id_pos := by rintro (ρ | q) <;> simp only [fid] <;> omega
  id_le := by
    have hc := card_VV t e
    have hr := card_role_pos t ht
    have hlast : ∀ p, e p ≤ e (lastF t) := fun p => he.monotone (by
      show p.val ≤ KK t - 1; have := p.2; omega)
    have hP : 2 * e (lastF t) + 4 ≤ padN t e := by unfold padN; omega
    rintro (ρ | q) <;> simp only [fid]
    · have := hlast (posF t ρ)
      have h3 : Fintype.card (VV t e) ≤ Fintype.card (VV t e) ^ 3 :=
        Nat.le_self_pow (by norm_num) _
      omega
    · have hq := q.2
      have h0 := hlast (zeroF t)
      have hpair := Nat.pair_lt_max_add_one_sq (e (zeroF t)) q.val
      have hm : max (e (zeroF t)) q.val + 1 ≤ padN t e := by
        rcases le_total (e (zeroF t)) q.val with h | h
        · rw [max_eq_right h]; omega
        · rw [max_eq_left h]; omega
      have hsq : (max (e (zeroF t)) q.val + 1)^2 ≤ (padN t e)^2 := Nat.pow_le_pow_left hm 2
      have hcard : padN t e + 1 ≤ Fintype.card (VV t e) := by omega
      have hcube : (padN t e + 1)^3 ≤ Fintype.card (VV t e) ^ 3 := Nat.pow_le_pow_left hcard 3
      nlinarith
  root := Sum.inl (Sum.inl (X0 t ht))
  conn := by
    have hX : ∀ r : Fin t, Relation.ReflTransGen (fun a b => fadj t e a b = true)
        (Sum.inl (Sum.inl r)) (Sum.inl (Sum.inl (X0 t ht))) := by
      intro r
      refine Relation.ReflTransGen.head (b := Sum.inl (Sum.inr (Ytop t ht))) ?_
        (Relation.ReflTransGen.single ?_)
      · exact decide_eq_true ⟨Nat.zero_le _, r.2⟩
      · exact decide_eq_true ⟨Nat.le_refl 0, ht⟩
    rintro ((r | ⟨⟨a, b⟩, hab⟩) | q)
    · exact hX r
    · have ha : a.val < t := by have := b.2; have : a.val < b.val := hab; omega
      refine Relation.ReflTransGen.head (b := Sum.inl (Sum.inl ⟨a.val, ha⟩)) ?_ (hX _)
      simp [fadj]; exact hab
    · exact Relation.ReflTransGen.single (by simp [fadj, X0])

theorem inst_even (e : Fin (KK t) → ℕ) (he : StrictMono e) :
    Fintype.card (inst t ht e he).V % 2 = 0 := by
  show Fintype.card (VV t e) % 2 = 0
  rw [card_VV]; unfold padN; omega

theorem inst_adj (e : Fin (KK t) → ℕ) (he : StrictMono e) :
    (inst t ht e he).adj = fadj t e := rfl

theorem inst_id (e : Fin (KK t) → ℕ) (he : StrictMono e) :
    (inst t ht e he).id = fid t e := rfl

theorem inst_nbr_Y (e : Fin (KK t) → ℕ) (he : StrictMono e) (L : (inst t ht e he).V → ℕ)
    (p : {p : Fin (t+1) × Fin (t+1) // p.1 < p.2}) :
    (inst t ht e he).nbr L (Sum.inl (Sum.inr p)) =
      (Finset.univ.filter fun r : Fin t => p.1.1.val ≤ r.val ∧ r.val < p.1.2.val).image
        fun r => (2 * e (posF t (Sum.inl r)) + 2, L (Sum.inl (Sum.inl r))) := by
  ext x
  simp only [Inst.nbr]
  rw [mem_fi, Finset.mem_image]
  simp only [inst_adj, inst_id]
  constructor
  · rintro ⟨(r | p') | q, h, rfl⟩
    · simp only [fadj, decide_eq_true_eq] at h
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    · simp [fadj] at h
    · simp [fadj] at h
  · rintro ⟨r, hr, rfl⟩
    refine ⟨Sum.inl (Sum.inl r), ?_, rfl⟩
    simp only [fadj, decide_eq_true_eq]
    exact (Finset.mem_filter.mp hr).2

theorem ne_XY (e : Fin (KK t) → ℕ) (r : Fin t) (y : {p : Fin (t+1) × Fin (t+1) // p.1 < p.2}) :
    (Sum.inl (Sum.inl r) : VV t e) ≠ Sum.inl (Sum.inr y) :=
  fun h => Sum.inl_ne_inr (Sum.inl_injective h)

theorem adj_YX (e : Fin (KK t) → ℕ) (p : {p : Fin (t+1) × Fin (t+1) // p.1 < p.2}) (r : Fin t)
    (h : p.1.1.val ≤ r.val ∧ r.val < p.1.2.val) :
    fadj t e (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inl r)) = true := decide_eq_true h

include ht in
/-- removing a Y-node other than Ytop keeps every vertex connected to a given X-node. -/
theorem conn_minus (e : Fin (KK t) → ℕ)
    (y : {p : Fin (t+1) × Fin (t+1) // p.1 < p.2}) (hy : 1 ≤ y.1.1.val) (r0 : Fin t) :
    ∀ v : {w : VV t e // w ≠ Sum.inl (Sum.inr y)},
      Relation.ReflTransGen (fun a b : {w : VV t e // w ≠ Sum.inl (Sum.inr y)} =>
        fadj t e a.1 b.1 = true) v ⟨Sum.inl (Sum.inl r0), ne_XY t e r0 y⟩ := by
  have hYt : (Sum.inl (Sum.inr (Ytop t ht)) : VV t e) ≠ Sum.inl (Sum.inr y) := by
    intro h
    have := congrArg (fun p => p.1.1.val) (Sum.inr_injective (Sum.inl_injective h))
    simp [Ytop] at this; omega
  have hXX : ∀ r r' : Fin t, Relation.ReflTransGen
      (fun a b : {w : VV t e // w ≠ Sum.inl (Sum.inr y)} => fadj t e a.1 b.1 = true)
      ⟨Sum.inl (Sum.inl r), ne_XY t e r y⟩ ⟨Sum.inl (Sum.inl r'), ne_XY t e r' y⟩ := by
    intro r r'
    refine Relation.ReflTransGen.head (b := ⟨Sum.inl (Sum.inr (Ytop t ht)), hYt⟩) ?_
      (Relation.ReflTransGen.single ?_)
    · exact decide_eq_true ⟨Nat.zero_le _, r.2⟩
    · exact decide_eq_true ⟨Nat.zero_le _, r'.2⟩
  rintro ⟨((r | ⟨⟨a, b⟩, hab⟩) | q), hv⟩
  · exact hXX r r0
  · have ha : a.val < t := by have := b.2; have : a.val < b.val := hab; omega
    refine Relation.ReflTransGen.head (b := ⟨Sum.inl (Sum.inl ⟨a.val, ha⟩), ne_XY t e _ y⟩) ?_
      (hXX _ _)
    exact decide_eq_true ⟨le_rfl, hab⟩
  · refine Relation.ReflTransGen.head (b := ⟨Sum.inl (Sum.inl (X0 t ht)), ne_XY t e _ y⟩) ?_
      (hXX _ _)
    exact decide_eq_true rfl

end construction


section indices
variable (i j k Pij Pjk Pik : ℕ)

def iota1 (p : ℕ) : ℕ :=
  if i ≤ p ∧ p < j then 4*p else if p < Pij then 4*p+1 else if p = Pij then 4*Pik
  else 4*Pik + 4*(p-Pij) + 1

def iota2 (p : ℕ) : ℕ :=
  if j ≤ p ∧ p < k then 4*p else if p < Pjk then 4*p+2 else if p = Pjk then 4*Pik
  else 4*Pik + 4*(p-Pjk) + 2

structure Facts (t : ℕ) : Prop where
  h1 : i < j
  h2 : j < k
  h3 : k ≤ t
  h4 : t ≤ Pij
  h5 : t ≤ Pjk
  h6 : Pij < Pik
  h7 : Pjk < Pik

variable {i j k Pij Pjk Pik} {t : ℕ}

theorem iota1_mono (hf : Facts i j k Pij Pjk Pik t) : StrictMono (iota1 i j Pij Pik) := by
  cases hf
  exact strictMono_nat_of_lt_succ fun p => by unfold iota1; split_ifs <;> omega

theorem iota2_mono (hf : Facts i j k Pij Pjk Pik t) : StrictMono (iota2 j k Pjk Pik) := by
  cases hf
  exact strictMono_nat_of_lt_succ fun p => by unfold iota2; split_ifs <;> omega

theorem iota_disj (hf : Facts i j k Pij Pjk Pik t) (p p' : ℕ)
    (hp : iota1 i j Pij Pik p = iota2 j k Pjk Pik p') : p = Pij ∧ p' = Pjk := by
  cases hf
  unfold iota1 iota2 at hp; split_ifs at hp <;> omega

theorem iota_zero (hf : Facts i j k Pij Pjk Pik t) :
    iota1 i j Pij Pik 0 ≠ iota2 j k Pjk Pik 0 := by
  cases hf
  unfold iota1 iota2; split_ifs <;> omega

theorem iota1_Pij (hf : Facts i j k Pij Pjk Pik t) : iota1 i j Pij Pik Pij = 4 * Pik := by
  cases hf
  unfold iota1; split_ifs <;> omega

theorem iota2_Pjk (hf : Facts i j k Pij Pjk Pik t) : iota2 j k Pjk Pik Pjk = 4 * Pik := by
  cases hf
  unfold iota2; split_ifs <;> omega

end indices

theorem iota1_A (i j Pij Pik r : ℕ) (hr : i ≤ r ∧ r < j) : iota1 i j Pij Pik r = 4 * r := by
  unfold iota1; split_ifs; omega

theorem iota2_B (j k Pjk Pik r : ℕ) (hr : j ≤ r ∧ r < k) : iota2 j k Pjk Pik r = 4 * r := by
  unfold iota2; split_ifs; omega

theorem main (b : ℕ) (verify : Verifier) (h : Body 3 b verify) : False := by
  obtain ⟨cmp, snd⟩ := interface b verify h
  obtain ⟨N, hN⟩ := ramsey_tri (2^b)
  obtain ⟨t, ht, htN⟩ : ∃ t, 1 ≤ t ∧ N ≤ t + 1 := ⟨N + 1, by omega, by omega⟩
  have hlab : ∀ (e : Fin (KK t) → ℕ) (he : StrictMono e),
      ∃ L : (inst t ht e he).V → ℕ, (∀ v, L v < 2^b) ∧ ∀ v, Acc verify _ L v :=
    fun e he => cmp _ (inst_even t ht e he)
  choose L hLb hLacc using hlab
  have hpos : 0 < 2^b := by positivity
  let col : (Fin (KK t) → ℕ) → (Role t → Fin (2^b)) := fun e =>
    if he : StrictMono e then fun ρ => ⟨L e he (Sum.inl ρ), hLb e he _⟩ else fun _ => ⟨0, hpos⟩
  obtain ⟨T, -, hTinf, lam, hlam⟩ := ramsey_inf (KK t) col Set.univ Set.infinite_univ
  have hs : StrictMono (Nat.nth (· ∈ T)) := Nat.nth_strictMono hTinf
  have hsT : ∀ n, Nat.nth (· ∈ T) n ∈ T := Nat.nth_mem_of_infinite hTinf
  have hL : ∀ (e : Fin (KK t) → ℕ) (he : StrictMono e), (∀ p, e p ∈ T) →
      ∀ ρ, L e he (Sum.inl ρ) = (lam ρ).val := by
    intro e he hT ρ
    have h5 := congrFun (hlam e he hT) ρ
    simp only [col, he, ↓reduceDIte] at h5
    rw [← h5]
  let tc : ℕ → ℕ → ℕ := fun x y => if hxy : x < y ∧ y ≤ t then
    (lam (Sum.inr ⟨(⟨x, by omega⟩, ⟨y, by omega⟩), Fin.mk_lt_mk.mpr hxy.1⟩)).val else 0
  obtain ⟨i, hi, j, hj, k, hk, hij, hjk, hc1, hc2⟩ := hN (Finset.range (2^b)) (by simp)
    (Finset.range (t + 1)) (by rw [Finset.card_range]; omega) tc (by
      intro x _ y hy hxy
      simp only [Finset.mem_range] at hy ⊢
      simp only [tc]
      split_ifs with hh
      · exact Fin.isLt _
      · exact absurd ⟨hxy, by omega⟩ hh)
  simp only [Finset.mem_range] at hi hj hk
  have hkt : k ≤ t := by omega
  let Yij : {p : Fin (t+1) × Fin (t+1) // p.1 < p.2} :=
    ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), Fin.mk_lt_mk.mpr hij⟩
  let Yjk : {p : Fin (t+1) × Fin (t+1) // p.1 < p.2} :=
    ⟨(⟨j, by omega⟩, ⟨k, by omega⟩), Fin.mk_lt_mk.mpr hjk⟩
  let Yik : {p : Fin (t+1) × Fin (t+1) // p.1 < p.2} :=
    ⟨(⟨i, by omega⟩, ⟨k, by omega⟩), Fin.mk_lt_mk.mpr (hij.trans hjk)⟩
  have lij : tc i j = (lam (Sum.inr Yij)).val := by
    simp only [tc]; split_ifs with hh
    · rfl
    · exact absurd ⟨hij, by omega⟩ hh
  have ljk : tc j k = (lam (Sum.inr Yjk)).val := by
    simp only [tc]; split_ifs with hh
    · rfl
    · exact absurd ⟨hjk, hkt⟩ hh
  have lik : tc i k = (lam (Sum.inr Yik)).val := by
    simp only [tc]; split_ifs with hh
    · rfl
    · exact absurd ⟨hij.trans hjk, hkt⟩ hh
  obtain ⟨Pij, hPij⟩ : ∃ P, P = posN t (Sum.inr Yij) := ⟨_, rfl⟩
  obtain ⟨Pjk, hPjk⟩ : ∃ P, P = posN t (Sum.inr Yjk) := ⟨_, rfl⟩
  obtain ⟨Pik, hPik⟩ : ∃ P, P = posN t (Sum.inr Yik) := ⟨_, rfl⟩
  have ePij : Pij = t + j * (t+1) + (j - i) := hPij
  have ePjk : Pjk = t + k * (t+1) + (k - j) := hPjk
  have ePik : Pik = t + k * (t+1) + (k - i) := hPik
  have hmul : (j+1) * (t+1) ≤ k * (t+1) := Nat.mul_le_mul_right _ hjk
  rw [Nat.succ_mul] at hmul
  have hf : Facts i j k Pij Pjk Pik t := ⟨hij, hjk, hkt, by omega, by omega, by omega, by omega⟩
  let e1 : Fin (KK t) → ℕ := fun p => Nat.nth (· ∈ T) (iota1 i j Pij Pik p.val)
  let e2 : Fin (KK t) → ℕ := fun p => Nat.nth (· ∈ T) (iota2 j k Pjk Pik p.val)
  let e3 : Fin (KK t) → ℕ := fun p => Nat.nth (· ∈ T) (4 * p.val)
  have he1 : StrictMono e1 := fun a b hab =>
    hs (iota1_mono hf (Fin.lt_def.mp hab))
  have he2 : StrictMono e2 := fun a b hab =>
    hs (iota2_mono hf (Fin.lt_def.mp hab))
  have he3 : StrictMono e3 := fun a b hab => hs (by have := Fin.lt_def.mp hab; omega)
  have hL1 := hL e1 he1 (fun p => hsT _)
  have hL2 := hL e2 he2 (fun p => hsT _)
  have hL3 := hL e3 he3 (fun p => hsT _)
  let I1 := inst t ht e1 he1
  let I2 := inst t ht e2 he2
  let I3 := inst t ht e3 he3
  have hid1 : I1.id (Sum.inl (Sum.inr Yij)) = 2 * Nat.nth (· ∈ T) (4 * Pik) + 2 := by
    show 2 * e1 (posF t (Sum.inr Yij)) + 2 = _
    simp only [e1, posF]; rw [← hPij, iota1_Pij hf]
  have hid2 : I2.id (Sum.inl (Sum.inr Yjk)) = 2 * Nat.nth (· ∈ T) (4 * Pik) + 2 := by
    show 2 * e2 (posF t (Sum.inr Yjk)) + 2 = _
    simp only [e2, posF]; rw [← hPjk, iota2_Pjk hf]
  have hid3 : I3.id (Sum.inl (Sum.inr Yik)) = 2 * Nat.nth (· ∈ T) (4 * Pik) + 2 := by
    show 2 * e3 (posF t (Sum.inr Yik)) + 2 = _
    simp only [e3, posF]; rw [← hPik]
  have hdisj : ∀ a b, I1.id a = I2.id b → a = Sum.inl (Sum.inr Yij) ∧ b = Sum.inl (Sum.inr Yjk) := by
    rintro (ρ | q) (ρ' | q') hab
    · change 2 * e1 (posF t ρ) + 2 = 2 * e2 (posF t ρ') + 2 at hab
      have h' : e1 (posF t ρ) = e2 (posF t ρ') := by omega
      have h'' := iota_disj hf _ _ (hs.injective h')
      exact ⟨congrArg Sum.inl (posN_inj t _ _ (h''.1.trans hPij)),
        congrArg Sum.inl (posN_inj t _ _ (h''.2.trans hPjk))⟩
    · change 2 * e1 (posF t ρ) + 2 = 2 * Nat.pair (e2 (zeroF t)) q'.val + 1 at hab; omega
    · change 2 * Nat.pair (e1 (zeroF t)) q.val + 1 = 2 * e2 (posF t ρ') + 2 at hab; omega
    · change 2 * Nat.pair (e1 (zeroF t)) q.val + 1 = 2 * Nat.pair (e2 (zeroF t)) q'.val + 1 at hab
      have h' : Nat.pair (e1 (zeroF t)) q.val = Nat.pair (e2 (zeroF t)) q'.val := by omega
      rw [Nat.pair_eq_pair] at h'
      exact absurd (hs.injective h'.1) (iota_zero hf)
  have hnbr : I3.nbr (L e3 he3) (Sum.inl (Sum.inr Yik)) =
      I1.nbr (L e1 he1) (Sum.inl (Sum.inr Yij)) ∪ I2.nbr (L e2 he2) (Sum.inl (Sum.inr Yjk)) := by
    rw [inst_nbr_Y, inst_nbr_Y, inst_nbr_Y]
    have g1 : ∀ r ∈ (Finset.univ.filter fun r : Fin t => Yij.1.1.val ≤ r.val ∧ r.val < Yij.1.2.val),
        (2 * e1 (posF t (Sum.inl r)) + 2, L e1 he1 (Sum.inl (Sum.inl r))) =
        (2 * Nat.nth (· ∈ T) (4 * r.val) + 2, (lam (Sum.inl r)).val) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Yij] at hr
      simp only [e1, posF, posN, hL1, iota1_A i j Pij Pik r.val hr]
    have g2 : ∀ r ∈ (Finset.univ.filter fun r : Fin t => Yjk.1.1.val ≤ r.val ∧ r.val < Yjk.1.2.val),
        (2 * e2 (posF t (Sum.inl r)) + 2, L e2 he2 (Sum.inl (Sum.inl r))) =
        (2 * Nat.nth (· ∈ T) (4 * r.val) + 2, (lam (Sum.inl r)).val) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Yjk] at hr
      simp only [e2, posF, posN, hL2, iota2_B j k Pjk Pik r.val hr]
    have g3 : ∀ r ∈ (Finset.univ.filter fun r : Fin t => Yik.1.1.val ≤ r.val ∧ r.val < Yik.1.2.val),
        (2 * e3 (posF t (Sum.inl r)) + 2, L e3 he3 (Sum.inl (Sum.inl r))) =
        (2 * Nat.nth (· ∈ T) (4 * r.val) + 2, (lam (Sum.inl r)).val) := by
      intro r _
      simp only [e3, posF, posN, hL3]
    rw [Finset.image_congr g1, Finset.image_congr g2, Finset.image_congr g3,
      ← Finset.image_union, ← Finset.filter_or]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Yij, Yjk, Yik]
    omega
  have hjt : j < t := by omega
  exact glue_false verify snd I1 I2 I3 (Sum.inl (Sum.inr Yij)) (Sum.inl (Sum.inr Yjk))
    (Sum.inl (Sum.inr Yik)) (L e1 he1) (L e2 he2) (L e3 he3)
    (hLacc e1 he1) (hLacc e2 he2) (hLacc e3 he3) (inst_even t ht e1 he1) (inst_even t ht e2 he2)
    (hid1.trans hid2.symm) hdisj
    (by rw [hL1, hL2, ← lij, ← ljk, hc1])
    (hid3.trans hid1.symm)
    (by rw [hL3, hL1, ← lik, ← lij, hc2])
    hnbr
    ⟨Sum.inl (Sum.inl ⟨j, hjt⟩), ne_XY t e2 ⟨j, hjt⟩ Yjk⟩
    (adj_YX t e2 Yjk ⟨j, hjt⟩ ⟨le_refl j, hjk⟩)
    (conn_minus t ht e2 Yjk (by show 1 ≤ j; omega) ⟨j, hjt⟩)

end BRScratch0027

theorem BR.solution : ¬ Reserve.W25.ParityRadiusOne.ConstantRadiusOneParityForPolynomialIDs := by
  intro hall
  obtain ⟨b, verify, h⟩ := hall 3 (by norm_num)
  exact BRScratch0027.main b verify h
