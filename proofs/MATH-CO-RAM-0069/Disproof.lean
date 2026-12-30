import Boundless.Problems.Curated.GyarfasLehelBipartiteCover
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace GLBoard
open Boundless.Problems.Curated.GyarfasLehelBipartiteCover

def sym {a b k : ℕ} {σ : Type} (x : Fin a → Fin k → σ) (y : Fin b → Fin k → σ) :
    Fin a ⊕ Fin b → Fin k → σ
  | .inl i => x i
  | .inr j => y j

theorem sym_eq_of_reach {a b k : ℕ} {σ : Type} (x : Fin a → Fin k → σ) (y : Fin b → Fin k → σ)
    (χ : Fin a → Fin b → Fin k) (hχ : ∀ i j, x i (χ i j) = y j (χ i j)) (c : Fin k)
    {u v : Fin a ⊕ Fin b} (h : (mono χ c).Reachable u v) : sym x y u c = sym x y v c := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u w v hadj _ ih =>
    refine Eq.trans ?_ ih
    rw [mono, SimpleGraph.fromRel_adj] at hadj
    obtain ⟨-, h | h⟩ := hadj
    · rcases u with i | i <;> rcases w with j | j <;> simp at h
      subst h; exact hχ i j
    · rcases u with i | i <;> rcases w with j | j <;> simp at h
      subst h; exact (hχ j i).symm

theorem not_goal_of_words {k a b : ℕ} (hk : 6 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) {σ : Type}
    [DecidableEq σ] (x : Fin a → Fin k → σ) (y : Fin b → Fin k → σ)
    (hxy : ∀ i j, ∃ c, x i c = y j c)
    (hcov : ∀ S : Finset (Fin k × σ), (∀ i, ∃ c, (c, x i c) ∈ S) →
      (∀ j, ∃ c, (c, y j c) ∈ S) → 2 * k - 1 ≤ S.card) :
    ¬ Goal := by
  intro hG
  choose χ hχ using hxy
  obtain ⟨col, root, hcover⟩ := hG k hk a b ha hb χ
  let S : Finset (Fin k × σ) :=
    Finset.univ.image (fun t => (col t, sym x y (root t) (col t)))
  have hS : S.card ≤ 2 * k - 2 := by
    calc S.card ≤ (Finset.univ : Finset (Fin (2 * k - 2))).card := Finset.card_image_le
      _ = 2 * k - 2 := by simp
  have h1 : ∀ i, ∃ c, (c, x i c) ∈ S := by
    intro i
    obtain ⟨t, ht⟩ := hcover (.inl i)
    refine ⟨col t, Finset.mem_image.2 ⟨t, Finset.mem_univ _, ?_⟩⟩
    rw [sym_eq_of_reach x y χ hχ (col t) ht]; rfl
  have h2 : ∀ j, ∃ c, (c, y j c) ∈ S := by
    intro j
    obtain ⟨t, ht⟩ := hcover (.inr j)
    refine ⟨col t, Finset.mem_image.2 ⟨t, Finset.mem_univ _, ?_⟩⟩
    rw [sym_eq_of_reach x y χ hχ (col t) ht]; rfl
  have := hcov S h1 h2
  omega

theorem not_goal_of_families {k : ℕ} (hk : 6 ≤ k) {L R σ : Type} [Fintype L] [Fintype R]
    [Nonempty L] [Nonempty R] [DecidableEq σ] (x : L → Fin k → σ) (y : R → Fin k → σ)
    (hxy : ∀ l r, ∃ c, x l c = y r c)
    (hcov : ∀ S : Finset (Fin k × σ), (∀ l, ∃ c, (c, x l c) ∈ S) →
      (∀ r, ∃ c, (c, y r c) ∈ S) → 2 * k - 1 ≤ S.card) :
    ¬ Goal := by
  classical
  let eL := Fintype.equivFin L
  let eR := Fintype.equivFin R
  refine not_goal_of_words hk Fintype.card_pos Fintype.card_pos (fun i => x (eL.symm i))
    (fun j => y (eR.symm j)) (fun i j => hxy _ _) ?_
  intro S h1 h2
  refine hcov S (fun l => ?_) (fun r => ?_)
  · simpa using h1 (eL l)
  · simpa using h2 (eR r)

theorem arith (r j n : ℕ) (hjr : j ≤ r) (hn : n < j) : r ≤ j * (r - n) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hjr
  have h1 : e + 1 ≤ j + e - n := by omega
  have h2 : j + e ≤ j * (e + 1) := by nlinarith
  exact h2.trans (Nat.mul_le_mul_left _ h1)

theorem hall_cost {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hι : Fintype.card ι = n)
    (bad : ι → Fin n → Prop) [∀ u c, Decidable (bad u c)]
    (hblock : ∀ π : ι ≃ Fin n, ∃ u, bad u (π u)) :
    n ≤ (Finset.univ.filter (fun q : ι × Fin n => bad q.1 q.2)).card := by
  classical
  let t : ι → Finset (Fin n) := fun u => Finset.univ.filter (fun c => ¬ bad u c)
  have hnoHall : ¬ ∀ B : Finset ι, B.card ≤ (B.biUnion t).card := by
    intro hH
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hH
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hf, by simp [hι]⟩
    obtain ⟨u, hu⟩ := hblock (Equiv.ofBijective f hbij)
    have := hft u
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this hu
  push Not at hnoHall
  obtain ⟨B, hB⟩ := hnoHall
  set N := B.biUnion t with hN
  have hBn : B.card ≤ n := by
    calc B.card ≤ (Finset.univ : Finset ι).card := Finset.card_le_univ B
      _ = n := by simp [hι]
  have hfull : ∀ u ∈ B, ∀ c ∉ N, bad u c := by
    intro u hu c hc
    by_contra hnb
    apply hc
    rw [hN, Finset.mem_biUnion]
    exact ⟨u, hu, by simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnb⟩
  have hsub : B ×ˢ Nᶜ ⊆ Finset.univ.filter (fun q : ι × Fin n => bad q.1 q.2) := by
    intro q hq
    rw [Finset.mem_product, Finset.mem_compl] at hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfull q.1 hq.1 q.2 hq.2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_compl, Fintype.card_fin] at hcard
  exact (arith n B.card N.card hBn hB).trans hcard

theorem hall_violator {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hι : Fintype.card ι = n)
    (bad : ι → Fin n → Prop) [∀ u c, Decidable (bad u c)]
    (hblock : ∀ π : ι ≃ Fin n, ∃ u, bad u (π u)) :
    ∃ B : Finset ι, ∃ N : Finset (Fin n), N.card < B.card ∧ ∀ u ∈ B, ∀ c ∉ N, bad u c := by
  classical
  let t : ι → Finset (Fin n) := fun u => Finset.univ.filter (fun c => ¬ bad u c)
  have hnoHall : ¬ ∀ B : Finset ι, B.card ≤ (B.biUnion t).card := by
    intro hH
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hH
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hf, by simp [hι]⟩
    obtain ⟨u, hu⟩ := hblock (Equiv.ofBijective f hbij)
    have := hft u
    simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this hu
  push Not at hnoHall
  obtain ⟨B, hB⟩ := hnoHall
  refine ⟨B, B.biUnion t, hB, fun u hu c hc => ?_⟩
  by_contra hnb
  apply hc
  rw [Finset.mem_biUnion]
  exact ⟨u, hu, by simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]; exact hnb⟩

section Board
variable {V : Type} [Fintype V] [DecidableEq V]
variable (𝒳 𝒴 : Finset (Finset V)) (r s M : ℕ)

abbrev LeftWord := Σ x : 𝒳, (x.1 ≃ Fin r) × (V → Fin M)

abbrev RightWord := Σ y : 𝒴, (Fin r → (y.1 × Fin M ≃ Fin (s * M)))

def leftSym (w : LeftWord 𝒳 r M) (c : Fin r × Fin (s * M)) : V × Fin M :=
  ((w.2.1.symm c.1).1, w.2.2 (w.2.1.symm c.1).1)

def rightSym (w : RightWord 𝒴 r s M) (c : Fin r × Fin (s * M)) : V × Fin M :=
  (((w.2 c.1).symm c.2).1.1, ((w.2 c.1).symm c.2).2)

omit [Fintype V] in
theorem left_right_agree (horth : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, (x ∩ y).Nonempty)
    (wl : LeftWord 𝒳 r M) (wr : RightWord 𝒴 r s M) :
    ∃ c, leftSym 𝒳 r s M wl c = rightSym 𝒴 r s M wr c := by
  obtain ⟨⟨x, hx⟩, π, J⟩ := wl
  obtain ⟨⟨y, hy⟩, β⟩ := wr
  obtain ⟨v, hv⟩ := horth x hx y hy
  have hvx : v ∈ x := (Finset.mem_inter.1 hv).1
  have hvy : v ∈ y := (Finset.mem_inter.1 hv).2
  let i := π ⟨v, hvx⟩
  refine ⟨(i, β i (⟨v, hvy⟩, J v)), ?_⟩
  simp [leftSym, rightSym, i]

omit [Fintype V] in

theorem left_blocked (hM : 0 < M) (S : Finset ((Fin r × Fin (s * M)) × (V × Fin M)))
    (h : ∀ wl : LeftWord 𝒳 r M, ∃ c, (c, leftSym 𝒳 r s M wl c) ∈ S)
    (x : Finset V) (hx : x ∈ 𝒳) (π : x ≃ Fin r) :
    ∃ v : x, ∀ j : Fin M, ∃ l, ((π v, l), (v.1, j)) ∈ S := by
  classical
  by_contra hcon
  push Not at hcon
  choose J hJ using hcon
  let J' : V → Fin M := fun v => if hv : v ∈ x then J ⟨v, hv⟩ else ⟨0, hM⟩
  obtain ⟨c, hc⟩ := h ⟨⟨x, hx⟩, π, J'⟩
  have hv := (π.symm c.1).2
  apply hJ (π.symm c.1) c.2
  have e1 : J' (π.symm c.1).1 = J (π.symm c.1) := by simp [J']
  simpa [leftSym, e1] using hc

omit [Fintype V] [DecidableEq V] in

theorem right_blocked (S : Finset ((Fin r × Fin (s * M)) × (V × Fin M)))
    (h : ∀ wr : RightWord 𝒴 r s M, ∃ c, (c, rightSym 𝒴 r s M wr c) ∈ S)
    (y : Finset V) (hy : y ∈ 𝒴) :
    ∃ i : Fin r, ∀ β : y × Fin M ≃ Fin (s * M), ∃ p, ((i, β p), (p.1.1, p.2)) ∈ S := by
  by_contra hcon
  push Not at hcon
  choose β hβ using hcon
  obtain ⟨c, hc⟩ := h ⟨⟨y, hy⟩, β⟩
  apply hβ c.1 ((β c.1).symm c.2)
  simpa [rightSym] using hc

theorem right_cost (S : Finset ((Fin r × Fin (s * M)) × (V × Fin M)))
    (h : ∀ wr : RightWord 𝒴 r s M, ∃ c, (c, rightSym 𝒴 r s M wr c) ∈ S)
    (y : Finset V) (hy : y ∈ 𝒴) (hys : y.card = s) :
    ∃ i : Fin r, s * M ≤ (S.filter (fun q => q.1.1 = i ∧ q.2.1 ∈ y)).card := by
  classical
  obtain ⟨i, hi⟩ := right_blocked 𝒴 r s M S h y hy
  refine ⟨i, ?_⟩
  have hc : Fintype.card (y × Fin M) = s * M := by simp [hys]
  have key := hall_cost hc (fun p l => ((i, l), (p.1.1, p.2)) ∈ S) (fun β => hi β)
  let g : (y × Fin M) × Fin (s * M) → (Fin r × Fin (s * M)) × (V × Fin M) :=
    fun q => ((i, q.2), (q.1.1.1, q.1.2))
  have hg : Function.Injective g := by
    rintro ⟨⟨⟨a, ha⟩, j⟩, l⟩ ⟨⟨⟨b, hb⟩, j'⟩, l'⟩ hab
    simp only [g, Prod.mk.injEq] at hab
    obtain ⟨⟨-, rfl⟩, rfl, rfl⟩ := hab
    rfl
  refine key.trans (le_of_eq_of_le (Finset.card_image_of_injective _ hg).symm
    (Finset.card_le_card ?_))
  intro q hq
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  simp only [Finset.mem_filter, g]
  exact ⟨hp, by simp, p.1.1.2⟩

theorem left_cost (hM : 0 < M) (S : Finset ((Fin r × Fin (s * M)) × (V × Fin M)))
    (h : ∀ wl : LeftWord 𝒳 r M, ∃ c, (c, leftSym 𝒳 r s M wl c) ∈ S)
    (x : Finset V) (hx : x ∈ 𝒳) (hxr : x.card = r) :
    r ≤ (Finset.univ.filter (fun q : x × Fin r =>
      ∀ j : Fin M, ∃ l, ((q.2, l), (q.1.1, j)) ∈ S)).card := by
  classical
  have hc : Fintype.card x = r := by simp [hxr]
  exact hall_cost hc (fun v i => ∀ j : Fin M, ∃ l, ((i, l), (v.1, j)) ∈ S)
    (fun π => left_blocked 𝒳 r s M hM S h x hx π)

theorem not_goal_of_board (hk : 6 ≤ r * (s * M))
    (horth : ∀ x ∈ 𝒳, ∀ y ∈ 𝒴, (x ∩ y).Nonempty)
    [Nonempty (LeftWord 𝒳 r M)] [Nonempty (RightWord 𝒴 r s M)]
    (hcov : ∀ S : Finset ((Fin r × Fin (s * M)) × (V × Fin M)),
      (∀ wl : LeftWord 𝒳 r M, ∃ c, (c, leftSym 𝒳 r s M wl c) ∈ S) →
      (∀ wr : RightWord 𝒴 r s M, ∃ c, (c, rightSym 𝒴 r s M wr c) ∈ S) →
      2 * (r * (s * M)) - 1 ≤ S.card) :
    ¬ Goal := by
  classical
  let e : Fin r × Fin (s * M) ≃ Fin (r * (s * M)) := finProdFinEquiv
  let emb : (Fin (r * (s * M)) × (V × Fin M)) ↪ ((Fin r × Fin (s * M)) × (V × Fin M)) :=
    ⟨fun q => (e.symm q.1, q.2), by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl⟩
  refine not_goal_of_families hk (fun wl c => leftSym 𝒳 r s M wl (e.symm c))
    (fun wr c => rightSym 𝒴 r s M wr (e.symm c)) ?_ ?_
  · intro wl wr
    obtain ⟨c, hc⟩ := left_right_agree 𝒳 𝒴 r s M horth wl wr
    exact ⟨e c, by simpa using hc⟩
  · intro S' h1 h2
    have := hcov (S'.map emb)
      (fun wl => by
        obtain ⟨c, hc⟩ := h1 wl
        exact ⟨e.symm c, Finset.mem_map.2 ⟨_, hc, rfl⟩⟩)
      (fun wr => by
        obtain ⟨c, hc⟩ := h2 wr
        exact ⟨e.symm c, Finset.mem_map.2 ⟨_, hc, rfl⟩⟩)
    simpa using this

theorem colour_class_obstruction (hr : 0 < r) (hsM : 0 < s * M)
    (hcov : ∀ S : Finset ((Fin r × Fin (s * M)) × (V × Fin M)),
      (∀ wl : LeftWord 𝒳 r M, ∃ c, (c, leftSym 𝒳 r s M wl c) ∈ S) →
      (∀ wr : RightWord 𝒴 r s M, ∃ c, (c, rightSym 𝒴 r s M wr c) ∈ S) →
      2 * (r * (s * M)) - 1 ≤ S.card) :
    2 * (r * (s * M)) - 1 ≤ Fintype.card V * M := by
  classical
  let c0 : Fin r × Fin (s * M) := (⟨0, hr⟩, ⟨0, hsM⟩)
  let S : Finset ((Fin r × Fin (s * M)) × (V × Fin M)) :=
    (Finset.univ : Finset (V × Fin M)).image (fun q => (c0, q))
  have hS := hcov S (fun wl => ⟨c0, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩⟩)
    (fun wr => ⟨c0, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩⟩)
  have hcard : S.card = Fintype.card V * M := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
    simp
  omega

end Board
end GLBoard

namespace GLGap

theorem gap (r s j j' : ℕ) (hs : 1 ≤ s) (hr : 8 * s ≤ r) (hsum : j + j' = r + 1)
    (hj : 4 * s ≤ j) (hj' : 4 * s ≤ j') : 2 * r * s < j * j' := by
  have h1 : 4 * s * (j + j') ≤ j * j' + 16 * s * s := by
    nlinarith [Nat.mul_le_mul (Nat.sub_le_sub_right hj (4 * s)) (Nat.sub_le_sub_right hj' (4 * s)),
      Nat.sub_add_cancel hj, Nat.sub_add_cancel hj']
  rw [hsum] at h1
  nlinarith

end GLGap

namespace GLRows

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {r s M : ℕ}

abbrev CellB (V : Type) (r s M : ℕ) := (Fin r × Fin (s * M)) × (V × Fin M)

variable (S : Finset (CellB V r s M))

def sel (v : V) (i : Fin r) (j : Fin M) : ℕ :=
  (univ.filter (fun l : Fin (s * M) => ((i, l), (v, j)) ∈ S)).card

def trowsSet (v : V) : Finset (Fin r × Fin M) := univ.filter (fun ij => 0 < sel S v ij.1 ij.2)

def trows (v : V) : ℕ := (trowsSet S v).card

def blockedSet (v : V) : Finset (Fin r) := univ.filter (fun i => ∀ j, 0 < sel S v i j)

def q (v : V) : ℕ := (blockedSet S v).card

def denseSet (v : V) : Finset (Fin r × Fin M) :=
  univ.filter (fun ij => s * M ≤ sel S v ij.1 ij.2 + 4 * r)

def dn (v : V) : ℕ := (denseSet S v).card

def mden (v : V) : ℕ := ∑ ij ∈ denseSet S v, sel S v ij.1 ij.2

theorem sel_le (v : V) (i : Fin r) (j : Fin M) : sel S v i j ≤ s * M := by
  unfold sel
  calc _ ≤ (univ : Finset (Fin (s * M))).card := card_le_univ _
    _ = s * M := by simp

theorem card_eq_sum : S.card = ∑ v, ∑ ij : Fin r × Fin M, sel S v ij.1 ij.2 := by
  rw [card_eq_sum_card_fiberwise (f := fun c : CellB V r s M => (c.2.1, c.1.1, c.2.2))
    (t := univ) (fun _ _ => mem_univ _)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun v _ => sum_congr rfl (fun ij _ => ?_))
  obtain ⟨i, j⟩ := ij
  unfold sel
  refine card_bij (fun c _ => c.1.2) ?_ ?_ ?_
  · rintro ⟨⟨i', l⟩, ⟨v', j'⟩⟩ hc
    simp only [mem_filter, Prod.mk.injEq] at hc
    obtain ⟨hcS, rfl, rfl, rfl⟩ := hc
    simp only [mem_filter, mem_univ, true_and]
    exact hcS
  · rintro ⟨⟨i1, l⟩, ⟨v1, j1⟩⟩ hc ⟨⟨i1', l'⟩, ⟨v1', j1'⟩⟩ hc' h
    simp only [mem_filter, Prod.mk.injEq] at hc hc'
    obtain ⟨-, rfl, rfl, rfl⟩ := hc
    obtain ⟨-, rfl, rfl, rfl⟩ := hc'
    simp only at h
    subst h; rfl
  · intro l hl
    simp only [mem_filter, mem_univ, true_and] at hl
    exact ⟨((i, l), (v, j)), by simp [hl], rfl⟩

theorem board_lower (v : V) :
    mden S v + trows S v ≤ ∑ ij : Fin r × Fin M, sel S v ij.1 ij.2 + dn S v := by
  classical
  set f : Fin r × Fin M → ℕ := fun ij => sel S v ij.1 ij.2 with hf
  set p : Fin r × Fin M → Prop := fun ij => s * M ≤ f ij + 4 * r with hp
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin r × Fin M)) p f
  set A := (univ : Finset (Fin r × Fin M)).filter p
  set B := (univ : Finset (Fin r × Fin M)).filter (fun ij => ¬ p ij)
  have hmden : mden S v = ∑ ij ∈ A, f ij := rfl
  have hdn : dn S v = A.card := rfl
  have hT : trows S v ≤ A.card + (B.filter (fun ij => 0 < f ij)).card := by
    unfold trows trowsSet
    calc _ ≤ (A ∪ B.filter (fun ij => 0 < f ij)).card := by
            apply card_le_card
            intro ij hij
            simp only [mem_filter, mem_univ, true_and, mem_union, A, B] at hij ⊢
            by_cases h : p ij
            · exact Or.inl h
            · exact Or.inr ⟨h, hij⟩
      _ ≤ _ := card_union_le _ _
  have hND : (B.filter (fun ij => 0 < f ij)).card ≤ ∑ ij ∈ B, f ij := by
    rw [card_eq_sum_ones, sum_filter]
    apply sum_le_sum
    intro ij _
    split_ifs with h
    · exact h
    · exact Nat.zero_le _
  have hall : ∑ ij : Fin r × Fin M, sel S v ij.1 ij.2 = ∑ ij, f ij := rfl
  rw [hall]
  omega

theorem trows_ge (v : V) : M * q S v ≤ trows S v := by
  unfold trows q
  calc M * (blockedSet S v).card = ((blockedSet S v) ×ˢ (univ : Finset (Fin M))).card := by
        rw [card_product]; simp [mul_comm]
    _ ≤ _ := by
      apply card_le_card
      intro ij hij
      simp only [mem_product, blockedSet, mem_filter, mem_univ, true_and, and_true] at hij
      simp only [trowsSet, mem_filter, mem_univ, true_and]
      exact hij ij.2

theorem q_le (v : V) : q S v ≤ r := by
  unfold q
  calc _ ≤ (univ : Finset (Fin r)).card := card_le_univ _
    _ = r := by simp

theorem trows_le (v : V) : trows S v ≤ r * M := by
  unfold trows
  calc _ ≤ (univ : Finset (Fin r × Fin M)).card := card_le_univ _
    _ = r * M := by simp

theorem trows_complete (v : V) (h : q S v = r) : trows S v = r * M := by
  apply le_antisymm (trows_le S v)
  have := trows_ge S v
  rw [h] at this; linarith

theorem mden_ge (v : V) : dn S v * (s * M - 4 * r) ≤ mden S v := by
  unfold dn mden
  calc (denseSet S v).card * (s * M - 4 * r) = ∑ _ij ∈ denseSet S v, (s * M - 4 * r) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro ij hij
      simp only [denseSet, mem_filter, mem_univ, true_and] at hij
      omega

theorem trows_le_sel (v : V) : trows S v ≤ ∑ ij : Fin r × Fin M, sel S v ij.1 ij.2 := by
  unfold trows trowsSet
  rw [card_eq_sum_ones, sum_filter]
  apply sum_le_sum
  intro ij _
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

theorem sum_trows_le (B : Finset V) : ∑ v ∈ B, trows S v ≤ S.card := by
  rw [card_eq_sum]
  calc ∑ v ∈ B, trows S v ≤ ∑ v ∈ B, ∑ ij : Fin r × Fin M, sel S v ij.1 ij.2 :=
        sum_le_sum (fun v _ => trows_le_sel S v)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem sum_sel_le (R : Finset (V × (Fin r × Fin M))) :
    ∑ ρ ∈ R, sel S ρ.1 ρ.2.1 ρ.2.2 ≤ S.card := by
  calc ∑ ρ ∈ R, sel S ρ.1 ρ.2.1 ρ.2.2 ≤ ∑ ρ : V × (Fin r × Fin M), sel S ρ.1 ρ.2.1 ρ.2.2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ v, ∑ ij : Fin r × Fin M, sel S v ij.1 ij.2 := Fintype.sum_prod_type _
    _ = S.card := (card_eq_sum S).symm

end GLRows

namespace GLLeft

open Finset GLRows GLBoard

variable {V : Type} [Fintype V] [DecidableEq V] {r s M : ℕ}

theorem pos_sel_iff (S : Finset (CellB V r s M)) (v : V) (i : Fin r) (j : Fin M) :
    0 < sel S v i j ↔ ∃ l, ((i, l), (v, j)) ∈ S := by
  unfold sel
  rw [card_pos]
  constructor
  · rintro ⟨l, hl⟩; exact ⟨l, (mem_filter.1 hl).2⟩
  · rintro ⟨l, hl⟩; exact ⟨l, mem_filter.2 ⟨mem_univ _, hl⟩⟩

theorem left_star (𝒳 : Finset (Finset V)) (S : Finset (CellB V r s M))
    (hS : ∀ wl : LeftWord 𝒳 r M, ∃ c, (c, leftSym 𝒳 r s M wl c) ∈ S)
    (hM : 0 < M) (hs : 1 ≤ s) (hr : 8 * s ≤ r) (hSk : S.card < 2 * (r * (s * M)))
    (x : Finset V) (hx : x ∈ 𝒳) (hxr : x.card = r) :
    (∃ v ∈ x, q S v = r) ∨ (∃ v ∈ x, ∃ w ∈ x, v ≠ w ∧ r ≤ q S v + 4 * s ∧ r ≤ q S w + 4 * s) ∨
      (x.filter (fun v => q S v = 0)).card < 4 * s := by
  classical
  have hcx : Fintype.card x = r := by simp [hxr]
  obtain ⟨B, N, hNB, hbad⟩ := hall_violator hcx (fun (v : x) (i : Fin r) => ∀ j, 0 < sel S v.1 i j)
    (fun π => by
      obtain ⟨v, hv⟩ := left_blocked 𝒳 r s M hM S hS x hx π
      exact ⟨v, fun j => (pos_sel_iff S v.1 (π v) j).2 (hv j)⟩)
  set j := B.card with hj
  set n := N.card with hn
  have hBr : j ≤ r := by
    calc j ≤ (univ : Finset x).card := card_le_univ B
      _ = r := by rw [card_univ, hcx]
  have hNr : n ≤ r := by
    calc n ≤ (univ : Finset (Fin r)).card := card_le_univ N
      _ = r := by simp

  have hq : ∀ u ∈ B, r - n ≤ q S u.1 := by
    intro u hu
    unfold q
    calc r - n = Nᶜ.card := by rw [card_compl, Fintype.card_fin]
      _ ≤ _ := by
        apply card_le_card
        intro i hi
        simp only [blockedSet, mem_filter, mem_univ, true_and]
        exact hbad u hu i (mem_compl.1 hi)

  have hcount : j * ((r - n) * M) ≤ S.card := by
    calc j * ((r - n) * M) = ∑ _u ∈ B, (r - n) * M := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ B, trows S u.1 := sum_le_sum (fun u hu => by
          have := trows_ge S u.1
          have h2 := hq u hu
          calc (r - n) * M ≤ q S u.1 * M := Nat.mul_le_mul_right _ h2
            _ = M * q S u.1 := mul_comm _ _
            _ ≤ _ := this)
      _ = ∑ v ∈ B.map (Function.Embedding.subtype _), trows S v := by rw [sum_map]; rfl
      _ ≤ S.card := sum_trows_le S _
  have hsmall : j * (r + 1 - j) < 2 * r * s := by
    have h1 : j * (r + 1 - j) * M ≤ j * ((r - n) * M) := by
      rw [mul_assoc]; apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_right; omega
    have h2 : j * (r + 1 - j) * M < 2 * r * s * M := by
      calc _ ≤ S.card := h1.trans hcount
        _ < 2 * (r * (s * M)) := hSk
        _ = 2 * r * s * M := by ring
    exact Nat.lt_of_mul_lt_mul_right h2
  have hgap : j < 4 * s ∨ r + 1 < j + 4 * s := by
    by_contra hc
    push Not at hc
    have := GLGap.gap r s j (r + 1 - j) hs hr (by omega) hc.1 (by omega)
    have h' : 2 * r * s < j * (r + 1 - j) := this
    omega
  rcases hgap with hjs | hjr
  ·
    have hjpos : 1 ≤ j := by omega
    by_cases hj1 : j = 1
    · left
      obtain ⟨u, hu⟩ := card_pos.1 (show 0 < B.card by omega)
      have hn0 : n = 0 := by omega
      refine ⟨u.1, u.2, le_antisymm (q_le S u.1) ?_⟩
      have := hq u hu; omega
    · right; left
      obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.1 (show 1 < B.card by omega)
      refine ⟨u.1, u.2, w.1, w.2, fun h => huw (Subtype.ext h), ?_, ?_⟩
      · have := hq u hu; omega
      · have := hq w hw; omega
  ·
    right; right
    have hsub : x.filter (fun v => q S v = 0) ⊆ x \ B.map (Function.Embedding.subtype _) := by
      intro v hv
      simp only [mem_filter] at hv
      simp only [mem_sdiff, mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      refine ⟨hv.1, fun u hu huv => ?_⟩
      have := hq u hu
      rw [huv] at this
      omega
    have hc2 : (x \ B.map (Function.Embedding.subtype _)).card = r - j := by
      rw [card_sdiff_of_subset]
      · rw [card_map, hxr]
      · intro v hv
        obtain ⟨u, -, rfl⟩ := mem_map.1 hv
        exact u.2
    have := card_le_card hsub
    omega

end GLLeft

namespace GLRight

open Finset GLRows GLBoard

variable {V : Type} [Fintype V] [DecidableEq V] {r s M : ℕ}

theorem right_star (𝒴 : Finset (Finset V)) (S : Finset (CellB V r s M))
    (hS : ∀ wr : RightWord 𝒴 r s M, ∃ c, (c, rightSym 𝒴 r s M wr c) ∈ S)
    (hr1 : 1 ≤ r) (ha : 8 * r ≤ s * M) (hSk : S.card < 2 * (r * (s * M)))
    (y : Finset V) (hy : y ∈ 𝒴) (hys : y.card = s) :
    (∃ v ∈ y, ∃ i j, sel S v i j = s * M) ∨
    (∃ v ∈ y, ∃ i j, ∃ v' ∈ y, ∃ j', (v, j) ≠ (v', j') ∧
        s * M ≤ sel S v i j + 4 * r ∧ s * M ≤ sel S v' i j' + 4 * r) ∨
    (∀ v ∈ y, ∃ i : Fin r, M ≤ (univ.filter (fun j => 0 < sel S v i j)).card + 4 * r) := by
  classical
  obtain ⟨i, hi⟩ := right_blocked 𝒴 r s M S hS y hy
  have hc : Fintype.card (y × Fin M) = s * M := by simp [hys]
  obtain ⟨B, N, hNB, hbad⟩ := hall_violator hc
    (fun (p : y × Fin M) (l : Fin (s * M)) => ((i, l), (p.1.1, p.2)) ∈ S) (fun β => hi β)
  set p := B.card with hp
  set n := N.card with hn
  have hpa : p ≤ s * M := by
    calc p ≤ (univ : Finset (y × Fin M)).card := card_le_univ B
      _ = s * M := by rw [card_univ, hc]
  have hsel : ∀ ρ ∈ B, s * M - n ≤ sel S ρ.1.1 i ρ.2 := by
    intro ρ hρ
    unfold sel
    calc s * M - n = Nᶜ.card := by rw [card_compl, Fintype.card_fin]
      _ ≤ _ := by
        apply card_le_card
        intro l hl
        simp only [mem_filter, mem_univ, true_and]
        exact hbad ρ hρ l (mem_compl.1 hl)

  let emb : (y × Fin M) ↪ (V × (Fin r × Fin M)) :=
    ⟨fun ρ => (ρ.1.1, (i, ρ.2)), by
      rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨a', ha'⟩, b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h; rfl⟩
  have hcount : p * (s * M - n) ≤ S.card := by
    calc p * (s * M - n) = ∑ _ρ ∈ B, (s * M - n) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ ρ ∈ B, sel S ρ.1.1 i ρ.2 := sum_le_sum hsel
      _ = ∑ ρ ∈ B.map emb, sel S ρ.1 ρ.2.1 ρ.2.2 := by rw [sum_map]; rfl
      _ ≤ S.card := sum_sel_le S _
  have hsmall : p * (s * M + 1 - p) < 2 * (s * M) * r := by
    have h1 : p * (s * M + 1 - p) ≤ p * (s * M - n) := Nat.mul_le_mul_left _ (by omega)
    have : 2 * (r * (s * M)) = 2 * (s * M) * r := by ring
    omega
  have hgap : p < 4 * r ∨ s * M + 1 < p + 4 * r := by
    by_contra hcon
    push Not at hcon
    have := GLGap.gap (s * M) r p (s * M + 1 - p) hr1 ha (by omega) hcon.1 (by omega)
    omega
  rcases hgap with hp4 | hpbig
  · by_cases hp1 : p = 1
    · left
      obtain ⟨ρ, hρ⟩ := card_pos.1 (show 0 < B.card by omega)
      refine ⟨ρ.1.1, ρ.1.2, i, ρ.2, le_antisymm (sel_le S _ _ _) ?_⟩
      have := hsel ρ hρ; omega
    · right; left
      obtain ⟨ρ, hρ, ρ', hρ', hne⟩ := one_lt_card.1 (show 1 < B.card by omega)
      refine ⟨ρ.1.1, ρ.1.2, i, ρ.2, ρ'.1.1, ρ'.1.2, ρ'.2, ?_, ?_, ?_⟩
      · intro h
        apply hne
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) h.2
      · have := hsel ρ hρ; omega
      · have := hsel ρ' hρ'; omega
  · right; right
    intro v hv
    refine ⟨i, ?_⟩
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
      (fun j : Fin M => (⟨v, hv⟩, j) ∈ B)
    simp only [card_univ, Fintype.card_fin] at h2
    set J := univ.filter (fun j : Fin M => (⟨v, hv⟩, j) ∈ B)
    have hJt : J ⊆ univ.filter (fun j => 0 < sel S v i j) := by
      intro j hj
      simp only [J, mem_filter, mem_univ, true_and] at hj ⊢
      have := hsel _ hj; simp only at this; omega
    have hJc : M ≤ J.card + (s * M - p) := by
      have hsub : (univ.filter (fun j : Fin M => (⟨v, hv⟩, j) ∉ B)).map
          ⟨fun j => ((⟨v, hv⟩ : y), j), fun a b h => (Prod.mk.inj h).2⟩ ⊆ univ \ B := by
        intro ρ hρ
        obtain ⟨j, hj, rfl⟩ := mem_map.1 hρ
        simp only [mem_filter, mem_univ, true_and] at hj
        exact mem_sdiff.2 ⟨mem_univ _, hj⟩
      have h1 := card_le_card hsub
      rw [card_map, card_sdiff_of_subset (subset_univ _), card_univ, hc] at h1
      omega
    have := card_le_card hJt
    omega

end GLRight

namespace GLMain

open Finset GLRows

variable {V : Type} [Fintype V] [DecidableEq V] {r s M : ℕ} (S : Finset (CellB V r s M))

def Hs : Finset V := univ.filter (fun v => r ≤ q S v + 4 * s)

def VDs : Finset V := univ.filter (fun v => 0 < dn S v)

def dtot : ℕ := ∑ v, dn S v

def mtot : ℕ := ∑ v, mden S v

def AH : ℕ := ∑ v ∈ Hs S, trows S v

def AO : ℕ := ∑ v ∈ (Hs S)ᶜ, trows S v

theorem main_ineq : 2 * (AH S + AO S) + 2 * mtot S ≤ 2 * S.card + 2 * dtot S := by
  have h1 : AH S + AO S = ∑ v, trows S v := sum_add_sum_compl _ _
  have h2 : ∑ v, (mden S v + trows S v) ≤ ∑ v, (∑ ij : Fin r × Fin M, sel S v ij.1 ij.2 + dn S v) :=
    sum_le_sum (fun v _ => board_lower S v)
  rw [sum_add_distrib, sum_add_distrib, ← card_eq_sum] at h2
  unfold mtot dtot
  omega

theorem AH_ge : (Hs S).card * (r - 4 * s) * M ≤ AH S := by
  unfold AH
  calc (Hs S).card * (r - 4 * s) * M = ∑ _v ∈ Hs S, (r - 4 * s) * M := by
        rw [sum_const, smul_eq_mul, mul_assoc]
    _ ≤ ∑ v ∈ Hs S, trows S v := sum_le_sum (fun v hv => by
        simp only [Hs, mem_filter, mem_univ, true_and] at hv
        have := trows_ge S v
        calc (r - 4 * s) * M ≤ q S v * M := Nat.mul_le_mul_right _ (by omega)
          _ = M * q S v := mul_comm _ _
          _ ≤ _ := this)

theorem AH_le : AH S ≤ S.card := sum_trows_le S _

theorem AO_ge_active (U : Finset V) (hU : U ⊆ (Hs S)ᶜ) (hact : ∀ v ∈ U, 1 ≤ q S v) :
    U.card * M ≤ AO S := by
  unfold AO
  calc U.card * M = ∑ _v ∈ U, M := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ U, trows S v := sum_le_sum (fun v hv => by
        have := trows_ge S v; have := hact v hv; nlinarith)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => Nat.zero_le _)

theorem touched_le_trows (v : V) (i : Fin r) :
    (univ.filter (fun j => 0 < sel S v i j)).card ≤ trows S v := by
  unfold trows trowsSet
  rw [← card_map ⟨fun j : Fin M => (i, j), fun a b h => (Prod.mk.inj h).2⟩]
  apply card_le_card
  intro ij hij
  obtain ⟨j, hj, rfl⟩ := mem_map.1 hij
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact hj

theorem AO_ge_right (U : Finset V) (hU : U ⊆ (Hs S)ᶜ)
    (hpal : ∀ v ∈ U, ∃ i : Fin r, M ≤ (univ.filter (fun j => 0 < sel S v i j)).card + 4 * r) :
    U.card * (M - 4 * r) ≤ AO S := by
  unfold AO
  calc U.card * (M - 4 * r) = ∑ _v ∈ U, (M - 4 * r) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ U, trows S v := sum_le_sum (fun v hv => by
        obtain ⟨i, hi⟩ := hpal v hv
        have := touched_le_trows S v i
        omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => Nat.zero_le _)

theorem mtot_ge : dtot S * (s * M - 4 * r) ≤ mtot S := by
  unfold dtot mtot
  rw [sum_mul]
  exact sum_le_sum (fun v _ => mden_ge S v)

theorem mtot_le : mtot S ≤ S.card := by
  rw [card_eq_sum]
  unfold mtot
  apply sum_le_sum
  intro v _
  unfold mden
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

end GLMain

namespace GLMain

open Finset GLRows GLBoard

variable {V : Type} [Fintype V] [DecidableEq V] {r s M : ℕ}

def resid (𝒳 : Finset (Finset V)) (H : Finset V) : Finset V :=
  (𝒳.filter (fun x => Disjoint x H)).biUnion id

theorem mem_resid {𝒳 : Finset (Finset V)} {H : Finset V} {v : V} :
    v ∈ resid 𝒳 H ↔ ∃ x ∈ 𝒳, Disjoint x H ∧ v ∈ x := by
  simp [resid, and_assoc]

theorem H_card_le (S : Finset (CellB V r s M)) (hs : 1 ≤ s) (hr : 100 * s * s ≤ r)
    (hSk : S.card < 2 * (r * (s * M))) : (Hs S).card ≤ 2 * s := by
  by_contra hc
  push Not at hc
  have hr8 : 8 * s ≤ r := by nlinarith
  have h1 := AH_ge S
  have h2 := AH_le S
  have h3 : (2 * s + 1) * (r - 4 * s) * M ≤ (Hs S).card * (r - 4 * s) * M :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
  obtain ⟨t, ht⟩ : ∃ t, r = 4 * s + t := ⟨r - 4 * s, by omega⟩
  have ht' : r - 4 * s = t := by omega
  rw [ht'] at h3 h1
  have h4 : 2 * (r * (s * M)) ≤ (2 * s + 1) * t * M := by
    rw [ht]
    have : 8 * s * s + 4 * s ≤ t := by nlinarith
    have : 2 * ((4 * s + t) * s) ≤ (2 * s + 1) * t := by nlinarith
    calc 2 * ((4 * s + t) * (s * M)) = 2 * ((4 * s + t) * s) * M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  omega

theorem few_inactive (𝒳 : Finset (Finset V)) (S : Finset (CellB V r s M))
    (hS : ∀ wl : LeftWord 𝒳 r M, ∃ c, (c, leftSym 𝒳 r s M wl c) ∈ S)
    (hM : 0 < M) (hs : 1 ≤ s) (hr : 8 * s ≤ r) (hSk : S.card < 2 * (r * (s * M)))
    (x : Finset V) (hx : x ∈ 𝒳) (hxr : x.card = r) (v0 : V) (hv0 : q S v0 ≠ r)
    (hheavy : ∀ v ∈ x, r ≤ q S v + 4 * s → v = v0) :
    (x.filter (fun v => q S v = 0)).card < 4 * s := by
  rcases GLLeft.left_star 𝒳 S hS hM hs hr hSk x hx hxr with ⟨v, hv, hq⟩ | ⟨v, hv, w, hw, hvw, h1, h2⟩ | h
  · have := hheavy v hv (by omega); subst this; exact absurd hq hv0
  · have := hheavy v hv h1; have := hheavy w hw h2; subst_vars; exact absurd rfl hvw
  · exact h

theorem few_inactive' (𝒳 : Finset (Finset V)) (S : Finset (CellB V r s M))
    (hS : ∀ wl : LeftWord 𝒳 r M, ∃ c, (c, leftSym 𝒳 r s M wl c) ∈ S)
    (hM : 0 < M) (hs : 1 ≤ s) (hr : 8 * s ≤ r) (hSk : S.card < 2 * (r * (s * M)))
    (x : Finset V) (hx : x ∈ 𝒳) (hxr : x.card = r)
    (hheavy : ∀ v ∈ x, ¬ r ≤ q S v + 4 * s) :
    (x.filter (fun v => q S v = 0)).card < 4 * s := by
  rcases GLLeft.left_star 𝒳 S hS hM hs hr hSk x hx hxr with ⟨v, hv, hq⟩ | ⟨v, hv, w, hw, hvw, h1, h2⟩ | h
  · exact absurd (by omega) (hheavy v hv)
  · exact absurd h1 (hheavy v hv)
  · exact h

theorem left_part (𝒳 : Finset (Finset V)) (S : Finset (CellB V r s M))
    (hS : ∀ wl : LeftWord 𝒳 r M, ∃ c, (c, leftSym 𝒳 r s M wl c) ∈ S)
    (hXr : ∀ x ∈ 𝒳, x.card = r)
    (hXres : ∀ H Z : Finset V, H.card < s → (∀ x ∈ 𝒳, Disjoint x H → (x ∩ Z).card ≤ 4 * s) →
      9 * r * (s - H.card) ≤ (resid 𝒳 H \ Z).card)
    (hs : 1 ≤ s) (hr : 100 * s * s ≤ r) (hM : 100 * r * r ≤ M)
    (hSk : S.card < 2 * (r * (s * M))) :
    2 * (r * (s * M)) + 4 * r ≤ 2 * AH S + AO S ∨
      ((Hs S).card = s ∧ (∀ x ∈ 𝒳, (x ∩ Hs S).Nonempty) ∧ ∀ v ∈ Hs S, q S v = r) := by
  classical
  have hr1 : 1 ≤ r := by nlinarith
  have hr8 : 8 * s ≤ r := by nlinarith
  have hM0 : 0 < M := by nlinarith
  have hM4 : 4 * r ≤ M := by nlinarith
  set h := (Hs S).card with hh
  set Z := univ.filter (fun v => q S v = 0) with hZ
  have hAH := AH_ge S
  rw [← hh] at hAH
  obtain ⟨t, ht⟩ : ∃ t, r = 4 * s + t := ⟨r - 4 * s, by omega⟩
  have ht' : r - 4 * s = t := by omega
  rw [ht'] at hAH
  have htbig : 96 * s * s ≤ t := by nlinarith
  have hxZ : ∀ x : Finset V, x ∩ Z = x.filter (fun v => q S v = 0) := by
    intro x; ext v; simp [hZ]
  have hmemH : ∀ v, v ∈ Hs S ↔ r ≤ q S v + 4 * s := by intro v; simp [Hs]

  have goal_of : ∀ u : ℕ, 2 * r * s + 1 ≤ 2 * h * t + u → u * M ≤ AO S →
      2 * (r * (s * M)) + 4 * r ≤ 2 * AH S + AO S := by
    intro u hu hAO
    have : (2 * r * s + 1) * M ≤ (2 * h * t + u) * M := Nat.mul_le_mul_right _ hu
    have e1 : (2 * h * t + u) * M = 2 * (h * t * M) + u * M := by ring
    have e2 : (2 * r * s + 1) * M = 2 * (r * (s * M)) + M := by ring
    omega
  rcases lt_trichotomy h s with hlt | heq | hgt
  ·
    left
    have hres := hXres (Hs S) Z hlt (fun x hx hdisj => by
      rw [hxZ]
      have := few_inactive' 𝒳 S hS hM0 hs hr8 hSk x hx (hXr x hx) (fun v hv hvh =>
        Finset.disjoint_left.1 hdisj hv ((hmemH v).2 hvh))
      omega)
    have hAO := AO_ge_active S (resid 𝒳 (Hs S) \ Z) (by
      intro v hv
      rw [mem_sdiff, mem_resid] at hv
      obtain ⟨⟨x, -, hdisj, hvx⟩, -⟩ := hv
      exact mem_compl.2 (Finset.disjoint_left.1 hdisj hvx)) (by
      intro v hv
      simp only [mem_sdiff, hZ, mem_filter, mem_univ, true_and] at hv
      omega)
    refine goal_of _ ?_ ((Nat.mul_le_mul_right _ hres).trans hAO)
    obtain ⟨w, hw⟩ : ∃ w, s = h + w + 1 := ⟨s - h - 1, by omega⟩
    have : s - h = w + 1 := by omega
    rw [this, ht, hw]
    nlinarith
  ·
    by_cases hcov : ∀ x ∈ 𝒳, (x ∩ Hs S).Nonempty
    · by_cases hcomp : ∀ v ∈ Hs S, q S v = r
      · exact Or.inr ⟨heq, hcov, hcomp⟩
      · left
        push Not at hcomp
        obtain ⟨v0, hv0H, hv0⟩ := hcomp
        set H' := (Hs S).erase v0
        have hH' : H'.card = s - 1 := by rw [card_erase_of_mem hv0H]; omega
        have hres := hXres H' Z (by omega) (fun x hx hdisj => by
          rw [hxZ]
          have := few_inactive 𝒳 S hS hM0 hs hr8 hSk x hx (hXr x hx) v0 hv0 (fun v hv hvh => by
            by_contra hne
            exact Finset.disjoint_left.1 hdisj hv (mem_erase.2 ⟨hne, (hmemH v).2 hvh⟩))
          omega)
        rw [hH'] at hres
        have hAO := AO_ge_active S ((resid 𝒳 H' \ Z).erase v0) (by
          intro v hv
          rw [mem_erase, mem_sdiff, mem_resid] at hv
          obtain ⟨hne, ⟨x, -, hdisj, hvx⟩, -⟩ := hv
          refine mem_compl.2 (fun hvH => ?_)
          exact Finset.disjoint_left.1 hdisj hvx (mem_erase.2 ⟨hne, hvH⟩)) (by
          intro v hv
          simp only [mem_erase, mem_sdiff, hZ, mem_filter, mem_univ, true_and] at hv
          omega)
        have hc1 : (resid 𝒳 H' \ Z).card - 1 ≤ ((resid 𝒳 H' \ Z).erase v0).card := pred_card_le_card_erase
        refine goal_of (9 * r - 1) ?_ ((Nat.mul_le_mul_right _ (by
          have : s - (s - 1) = 1 := by omega
          rw [this] at hres; omega)).trans hAO)
        rw [heq, ht]
        have : 1 ≤ 9 * (4 * s + t) := by omega
        zify [this]
        push_cast
        nlinarith
    · left
      push Not at hcov
      obtain ⟨x, hx, hxH⟩ := hcov
      have hdisj : Disjoint x (Hs S) := by
        rw [Finset.disjoint_iff_inter_eq_empty]; exact hxH
      have hin := few_inactive' 𝒳 S hS hM0 hs hr8 hSk x hx (hXr x hx) (fun v hv hvh =>
        Finset.disjoint_left.1 hdisj hv ((hmemH v).2 hvh))
      have hsplit := card_filter_add_card_filter_not (s := x) (fun v => q S v = 0)
      rw [hXr x hx] at hsplit
      have hAO := AO_ge_active S (x.filter (fun v => ¬ q S v = 0)) (by
        intro v hv
        exact mem_compl.2 (Finset.disjoint_left.1 hdisj (mem_filter.1 hv).1)) (by
        intro v hv
        have := (mem_filter.1 hv).2
        omega)
      refine goal_of (r - 4 * s) ?_ ((Nat.mul_le_mul_right _ (by omega)).trans hAO)
      rw [heq, ht', ht]
      nlinarith
  ·
    left
    refine goal_of 0 ?_ (by simp)
    rw [ht]
    have : s + 1 ≤ h := hgt
    nlinarith

end GLMain

namespace GLMain

open Finset GLRows GLBoard

variable {V : Type} [Fintype V] [DecidableEq V] {r s M : ℕ}

theorem mem_dense {S : Finset (CellB V r s M)} {v : V} {i : Fin r} {j : Fin M} :
    (i, j) ∈ denseSet S v ↔ s * M ≤ sel S v i j + 4 * r := by
  simp [denseSet]

theorem mem_VDs {S : Finset (CellB V r s M)} {v : V} : v ∈ VDs S ↔ 0 < dn S v := by
  simp [VDs]

theorem VD_le_dtot (S : Finset (CellB V r s M)) : (VDs S).card ≤ dtot S := by
  unfold dtot
  calc (VDs S).card = ∑ _v ∈ VDs S, 1 := by simp
    _ ≤ ∑ v ∈ VDs S, dn S v := sum_le_sum (fun v hv => mem_VDs.1 hv)
    _ ≤ ∑ v, dn S v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem palette_cond (𝒴 : Finset (Finset V)) (S : Finset (CellB V r s M))
    (hS : ∀ wr : RightWord 𝒴 r s M, ∃ c, (c, rightSym 𝒴 r s M wr c) ∈ S)
    (hr1 : 1 ≤ r) (ha : 8 * r ≤ s * M) (hSk : S.card < 2 * (r * (s * M)))
    (y : Finset V) (hy : y ∈ 𝒴) (hys : y.card = s) (v1 : V)
    (hdense : ∀ v ∈ y, v ≠ v1 → dn S v = 0) (hv1 : dn S v1 ≤ 1)
    (hfull : ∀ i j, sel S v1 i j ≠ s * M) :
    ∀ v ∈ y, ∃ i : Fin r, M ≤ (univ.filter (fun j => 0 < sel S v i j)).card + 4 * r := by
  have hnod : ∀ v ∈ y, ∀ i j, s * M ≤ sel S v i j + 4 * r → v = v1 := by
    intro v hv i j hij
    by_contra hne
    have := hdense v hv hne
    unfold dn at this
    rw [card_eq_zero] at this
    have hm : (i, j) ∈ denseSet S v := mem_dense.2 hij
    rw [this] at hm; simp at hm
  rcases GLRight.right_star 𝒴 S hS hr1 ha hSk y hy hys with ⟨v, hv, i, j, hfl⟩ | ⟨v, hv, i, j, v', hv', j', hne, h1, h2⟩ | h
  · have := hnod v hv i j (by omega)
    subst this; exact absurd hfl (hfull i j)
  · have e1 := hnod v hv i j h1
    have e2 := hnod v' hv' i j' h2
    have hjj : j ≠ j' := fun h => hne (by rw [e1, e2, h])
    have h1' : s * M ≤ sel S v1 i j + 4 * r := e1 ▸ h1
    have h2' : s * M ≤ sel S v1 i j' + 4 * r := e2 ▸ h2
    have : 2 ≤ dn S v1 := by
      unfold dn
      have hsub : ({(i, j), (i, j')} : Finset (Fin r × Fin M)) ⊆ denseSet S v1 := by
        intro p hp
        rcases mem_insert.1 hp with rfl | hp
        · exact mem_dense.2 h1'
        · rw [mem_singleton.1 hp]; exact mem_dense.2 h2'
      have := card_le_card hsub
      rwa [card_pair (by intro h; exact hjj (Prod.mk.inj h).2)] at this
    omega
  · exact h

theorem dtot_le (S : Finset (CellB V r s M)) (hr1 : 1 ≤ r) (hM : 100 * r * r ≤ M) (hs : 1 ≤ s)
    (hSk : S.card < 2 * (r * (s * M))) : dtot S ≤ 2 * r := by
  by_contra hc
  push Not at hc
  have h1 := mtot_ge S
  have h2 := mtot_le S
  have hsM : M ≤ s * M := Nat.le_mul_of_pos_left M hs
  have h4r : 4 * r ≤ s * M := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, s * M = 4 * r + m := ⟨s * M - 4 * r, by omega⟩
  have hm' : s * M - 4 * r = m := by omega
  rw [hm'] at h1
  have h3 : (2 * r + 1) * m ≤ dtot S * m := Nat.mul_le_mul_right _ hc
  have h4 : 2 * (r * (s * M)) ≤ (2 * r + 1) * m := by
    rw [hm]; nlinarith
  omega

set_option maxHeartbeats 1000000 in
theorem right_part (𝒴 : Finset (Finset V)) (S : Finset (CellB V r s M))
    (hS : ∀ wr : RightWord 𝒴 r s M, ∃ c, (c, rightSym 𝒴 r s M wr c) ∈ S)
    (hYs : ∀ y ∈ 𝒴, y.card = s)
    (hYres : ∀ V' : Finset V, V'.card < r → 10 * s * (r - V'.card) ≤ (resid 𝒴 V').card)
    (hs : 1 ≤ s) (hr : 100 * s * s ≤ r) (hM : 100 * r * r ≤ M)
    (hSk : S.card < 2 * (r * (s * M))) :
    2 * (r * (s * M)) + 8 * r ≤ 2 * mtot S + AO S ∨
      (dtot S = r ∧ (VDs S).card = r ∧ (∀ v, dn S v ≤ 1) ∧
        (∀ v i j, s * M ≤ sel S v i j + 4 * r → sel S v i j = s * M) ∧ r * (s * M) ≤ mtot S) := by
  classical
  have hr1 : 1 ≤ r := by nlinarith
  have hsM : M ≤ s * M := Nat.le_mul_of_pos_left M hs
  have ha : 8 * r ≤ s * M := by nlinarith
  have hHc := H_card_le S hs hr hSk
  have hmt := mtot_ge S
  have hVD := VD_le_dtot S
  obtain ⟨m, hm⟩ : ∃ m, s * M = 4 * r + m := ⟨s * M - 4 * r, by omega⟩
  have hm' : s * M - 4 * r = m := by omega
  rw [hm'] at hmt
  have h4M : 4 * r ≤ M := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n, M = 4 * r + n := ⟨M - 4 * r, by omega⟩
  have hn' : M - 4 * r = n := by omega
  have hnbig : 96 * r * r ≤ n := by nlinarith
  have hmn : n ≤ m := by nlinarith
  have hmbig : 96 * r * r ≤ m := by omega
  set d := dtot S with hd
  set e := (VDs S).card with he

  have hres_bound : ∀ V' : Finset V, V'.card < r →
      (∀ y ∈ 𝒴, Disjoint y V' → ∀ v ∈ y, ∃ i : Fin r,
        M ≤ (univ.filter (fun j => 0 < sel S v i j)).card + 4 * r) →
      (10 * s * (r - V'.card) - 2 * s) * n ≤ AO S := by
    intro V' hV' hpal
    have h1 := hYres V' hV'
    have h2 := AO_ge_right S (resid 𝒴 V' \ Hs S) (by
      intro v hv; exact mem_compl.2 (mem_sdiff.1 hv).2) (by
      intro v hv
      obtain ⟨y, hy, hdisj, hvy⟩ := mem_resid.1 (mem_sdiff.1 hv).1
      exact hpal y hy hdisj v hvy)
    rw [hn'] at h2
    have h3 : (resid 𝒴 V').card - (Hs S).card ≤ (resid 𝒴 V' \ Hs S).card := le_card_sdiff _ _
    calc (10 * s * (r - V'.card) - 2 * s) * n ≤ (resid 𝒴 V' \ Hs S).card * n :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := h2
  by_cases hdbig : r + 1 ≤ d
  · left
    have : (r + 1) * m ≤ d * m := Nat.mul_le_mul_right _ hdbig
    have hAO0 : 0 ≤ AO S := Nat.zero_le _
    have e1 : 2 * (r * (s * M)) + 8 * r = 2 * r * m + 8 * r * r + 8 * r := by rw [hm]; ring
    rw [e1]; nlinarith
  push Not at hdbig
  by_cases helt : e < r
  · left
    have hb := hres_bound (VDs S) helt (by
      intro y hy hdisj v hv
      exact palette_cond 𝒴 S hS hr1 ha hSk y hy (hYs y hy) v
        (fun w hw hne => by
          by_contra h0
          exact Finset.disjoint_left.1 hdisj hw (mem_VDs.2 (Nat.pos_of_ne_zero h0)))
        (by
          by_contra h0
          exact Finset.disjoint_left.1 hdisj hv (mem_VDs.2 (by omega)))
        (fun i j hij => by
          have : s * M ≤ sel S v i j + 4 * r := by omega
          have hd1 : (i, j) ∈ denseSet S v := mem_dense.2 this
          exact Finset.disjoint_left.1 hdisj hv (mem_VDs.2 (card_pos.2 ⟨_, hd1⟩)))
        v hv)
    obtain ⟨t, ht⟩ : ∃ t, r = e + t + 1 := ⟨r - e - 1, by omega⟩
    have hrt : r - e = t + 1 := by omega
    rw [hrt] at hb
    have he_le : e ≤ d := hVD
    have h1 : e * m ≤ d * m := Nat.mul_le_mul_right _ he_le
    have h2 : 8 * s * (t + 1) * n ≤ (10 * s * (t + 1) - 2 * s) * n := by
      apply Nat.mul_le_mul_right
      have : 10 * s * (t + 1) - 2 * s = 8 * s * (t + 1) + 2 * s * t := by
        rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring
      omega
    have e1 : 2 * (r * (s * M)) + 8 * r = 2 * r * m + 8 * r * r + 8 * r := by rw [hm]; ring
    rw [e1]
    have hX : 1 ≤ s * (t + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hmsn : m + 4 * r = 4 * r * s + s * n := by
      have : s * M = s * (4 * r + n) := by rw [← hn]
      rw [hm] at this
      calc m + 4 * r = s * (4 * r + n) := by omega
        _ = _ := by ring
    have k1 : 2 * (t + 1) * m ≤ 8 * r * (s * (t + 1)) + 2 * n * (s * (t + 1)) := by
      have : 2 * (t + 1) * m ≤ 2 * (t + 1) * (4 * r * s + s * n) :=
        Nat.mul_le_mul_left _ (by omega)
      calc _ ≤ _ := this
        _ = _ := by ring
    have k2 : 8 * r * (s * (t + 1)) + 8 * r * r + 8 * r ≤ 6 * n * (s * (t + 1)) := by
      have : 96 * r * r * (s * (t + 1)) ≤ n * (s * (t + 1)) := Nat.mul_le_mul_right _ hnbig
      nlinarith
    have k3 : 2 * r * m = 2 * e * m + 2 * (t + 1) * m := by rw [ht]; ring
    have k4 : 8 * (s * (t + 1)) * n ≤ AO S := by
      calc 8 * (s * (t + 1)) * n = 8 * s * (t + 1) * n := by ring
        _ ≤ _ := h2.trans hb
    have k5 : e * m ≤ mtot S := h1.trans hmt
    nlinarith
  push Not at helt
  have hde : d = r := by omega
  have he_r : e = r := by omega

  have hdn1 : ∀ v, dn S v ≤ 1 := by
    intro v
    by_contra hc
    push Not at hc
    have : e + 1 ≤ d := by
      unfold dtot at hd
      have hsplit : ∑ w, dn S w = ∑ w ∈ VDs S, dn S w := by
        apply (sum_subset (subset_univ _) _).symm
        intro w _ hw
        simpa [VDs] using hw
      have hv : v ∈ VDs S := mem_VDs.2 (by omega)
      have : ∑ w ∈ VDs S, dn S w ≥ ∑ w ∈ VDs S, 1 + 1 := by
        rw [← add_sum_erase _ _ hv, ← add_sum_erase _ _ hv]
        have : ∑ w ∈ (VDs S).erase v, 1 ≤ ∑ w ∈ (VDs S).erase v, dn S w :=
          sum_le_sum (fun w hw => mem_VDs.1 (mem_of_mem_erase hw))
        omega
      simp at this
      omega
    omega
  by_cases hallfull : ∀ v i j, s * M ≤ sel S v i j + 4 * r → sel S v i j = s * M
  · right
    refine ⟨hde, he_r, hdn1, hallfull, ?_⟩
    have : ∀ v, mden S v = dn S v * (s * M) := by
      intro v
      unfold mden dn
      rw [sum_congr rfl (fun ij hij => hallfull v ij.1 ij.2 (mem_dense.1 hij)), sum_const,
        smul_eq_mul]
    unfold mtot
    rw [sum_congr rfl (fun v _ => this v), ← sum_mul]
    have : ∑ v, dn S v = r := hde
    rw [this]
  · left
    push Not at hallfull
    obtain ⟨v1, i1, j1, hd1, hnf⟩ := hallfull
    have hv1 : v1 ∈ VDs S := mem_VDs.2 (card_pos.2 ⟨(i1, j1), mem_dense.2 hd1⟩)
    have hb := hres_bound ((VDs S).erase v1) (by rw [card_erase_of_mem hv1]; omega) (by
      intro y hy hdisj v hv
      refine palette_cond 𝒴 S hS hr1 ha hSk y hy (hYs y hy) v1
        (fun w hw hne => by
          by_contra h0
          exact Finset.disjoint_left.1 hdisj hw (mem_erase.2 ⟨hne, mem_VDs.2 (Nat.pos_of_ne_zero h0)⟩))
        (hdn1 v1) (fun i j hij => ?_) v hv

      have hd2 : (i, j) ∈ denseSet S v1 := mem_dense.2 (by omega)
      have hd3 : (i1, j1) ∈ denseSet S v1 := mem_dense.2 hd1
      have : (i, j) = (i1, j1) := by
        by_contra hne
        have := hdn1 v1
        unfold dn at this
        have h2 := card_le_card (show ({(i, j), (i1, j1)} : Finset _) ⊆ denseSet S v1 by
          intro p hp
          rcases mem_insert.1 hp with rfl | hp
          · exact hd2
          · rw [mem_singleton.1 hp]; exact hd3)
        rw [card_pair hne] at h2
        omega
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact hnf hij)
    rw [card_erase_of_mem hv1, ← he, he_r] at hb
    have hrr : r - (r - 1) = 1 := by omega
    rw [hrr] at hb
    have h1 : r * m ≤ d * m := by rw [hde]
    have e1 : 2 * (r * (s * M)) + 8 * r = 2 * r * m + 8 * r * r + 8 * r := by rw [hm]; ring
    rw [e1]
    have e8 : 10 * s * 1 - 2 * s = 8 * s := by omega
    rw [e8] at hb
    have hsn : n ≤ s * n := Nat.le_mul_of_pos_left n hs
    have k : 8 * r * r + 8 * r ≤ 8 * s * n := by nlinarith
    have k2 : r * m ≤ mtot S := h1.trans hmt
    nlinarith

end GLMain

namespace GLMain

open Finset GLRows GLBoard

variable {V : Type} [Fintype V] [DecidableEq V] {r s M : ℕ}

theorem final_count (S : Finset (CellB V r s M)) (hsM : 4 * r < s * M)
    (hHc : ∀ v ∈ Hs S, q S v = r) (hdn1 : ∀ v, dn S v ≤ 1)
    (hfull : ∀ v i j, s * M ≤ sel S v i j + 4 * r → sel S v i j = s * M)
    (Ex : Finset V) (hEx : ∀ v ∈ Ex, v ∉ Hs S ∧ v ∉ VDs S ∧
      ∃ i : Fin r, M ≤ (univ.filter (fun j => 0 < sel S v i j)).card + 4 * r) :
    (Hs S).card * (r * M) + (VDs S).card * (s * M) + Ex.card * (M - 4 * r) ≤
      S.card + (Hs S ∩ VDs S).card := by
  classical
  have hb : ∀ v, (if v ∈ Hs S then r * M else 0) + (if v ∈ VDs S then s * M else 0) +
      (if v ∈ Ex then M - 4 * r else 0) ≤
      ∑ ij : Fin r × Fin M, sel S v ij.1 ij.2 + (if v ∈ Hs S ∩ VDs S then 1 else 0) := by
    intro v
    have hbl := board_lower S v
    have htl := trows_le_sel S v
    by_cases hvD : v ∈ VDs S
    · have hdn : dn S v = 1 := by have := mem_VDs.1 hvD; have := hdn1 v; omega
      have hmd : mden S v = s * M := by
        unfold mden
        rw [sum_congr rfl (fun ij hij => hfull v ij.1 ij.2 (mem_dense.1 hij)), sum_const,
          smul_eq_mul]
        unfold dn at hdn; rw [hdn, one_mul]
      have hvE : v ∉ Ex := fun h => (hEx v h).2.1 hvD
      by_cases hvH : v ∈ Hs S
      · have := trows_complete S v (hHc v hvH)
        simp only [hvH, hvD, hvE, mem_inter, and_self, if_true, if_false]
        omega
      · have ht1 : 1 ≤ trows S v := by
          obtain ⟨ij, hij⟩ := card_pos.1 (show 0 < (denseSet S v).card by unfold dn at hdn; omega)
          unfold trows
          apply card_pos.2
          refine ⟨ij, ?_⟩
          simp only [trowsSet, mem_filter, mem_univ, true_and]
          have := hfull v ij.1 ij.2 (mem_dense.1 hij)
          omega
        simp only [hvH, hvD, hvE, mem_inter, false_and, if_true, if_false]
        omega
    · by_cases hvH : v ∈ Hs S
      · have := trows_complete S v (hHc v hvH)
        have hvE : v ∉ Ex := fun h => (hEx v h).1 hvH
        simp only [hvH, hvD, hvE, mem_inter, and_false, if_true, if_false]
        omega
      · by_cases hvE : v ∈ Ex
        · obtain ⟨-, -, i, hi⟩ := hEx v hvE
          have := touched_le_trows S v i
          simp only [hvH, hvD, hvE, mem_inter, false_and, if_true, if_false]
          omega
        · simp only [hvH, hvD, hvE, mem_inter, false_and, if_false]
          omega
  have hsum := sum_le_sum (fun v (_ : v ∈ univ) => hb v)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← card_eq_sum] at hsum
  simp only [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, sum_boole, Nat.cast_id] at hsum
  linarith

theorem board_cover (𝒳 𝒴 : Finset (Finset V)) (hXr : ∀ x ∈ 𝒳, x.card = r)
    (hYs : ∀ y ∈ 𝒴, y.card = s)
    (hXres : ∀ H Z : Finset V, H.card < s → (∀ x ∈ 𝒳, Disjoint x H → (x ∩ Z).card ≤ 4 * s) →
      9 * r * (s - H.card) ≤ (resid 𝒳 H \ Z).card)
    (hYres : ∀ V' : Finset V, V'.card < r → 10 * s * (r - V'.card) ≤ (resid 𝒴 V').card)
    (hcross : ∀ H V' : Finset V, (∀ x ∈ 𝒳, (x ∩ H).Nonempty) → H.card = s →
      (∀ y ∈ 𝒴, (y ∩ V').Nonempty) → V'.card = r → (H ∩ V').card ≤ 1)
    (hs : 1 ≤ s) (hr : 100 * s * s ≤ r) (hM : 100 * r * r ≤ M)
    (S : Finset (CellB V r s M))
    (hL : ∀ wl : LeftWord 𝒳 r M, ∃ c, (c, leftSym 𝒳 r s M wl c) ∈ S)
    (hR : ∀ wr : RightWord 𝒴 r s M, ∃ c, (c, rightSym 𝒴 r s M wr c) ∈ S) :
    2 * (r * (s * M)) - 1 ≤ S.card := by
  classical
  by_contra hcon
  push Not at hcon
  have hr1 : 1 ≤ r := by nlinarith
  have hsMM : M ≤ s * M := Nat.le_mul_of_pos_left M hs
  have hsM : 4 * r < s * M := by nlinarith
  have hk : 1 ≤ r * (s * M) := by nlinarith
  have hSk : S.card < 2 * (r * (s * M)) := by omega
  have hS2 : S.card + 2 ≤ 2 * (r * (s * M)) := by omega
  have hmain := main_ineq S
  have hdt := dtot_le S hr1 hM hs hSk
  rcases left_part 𝒳 S hL hXr hXres hs hr hM hSk with hLne | ⟨hHs, hHcov, hHc⟩
  · rcases right_part 𝒴 S hR hYs hYres hs hr hM hSk with hRne | ⟨-, -, -, -, hmt⟩
    · omega
    · omega
  · have hAH : AH S = r * (s * M) := by
      unfold AH
      rw [sum_congr rfl (fun v hv => trows_complete S v (hHc v hv)), sum_const, smul_eq_mul, hHs]
      ring
    rcases right_part 𝒴 S hR hYs hYres hs hr hM hSk with hRne | ⟨hd, hVD, hdn1, hfull, hmt⟩
    · omega
    · by_cases hcovY : ∀ y ∈ 𝒴, (y ∩ VDs S).Nonempty
      · have hx := hcross (Hs S) (VDs S) hHcov hHs hcovY hVD
        have := final_count S hsM hHc hdn1 hfull ∅ (by simp)
        rw [hHs, hVD] at this
        simp only [card_empty, zero_mul, add_zero] at this
        have e : s * (r * M) + r * (s * M) = 2 * (r * (s * M)) := by ring
        omega
      · push Not at hcovY
        obtain ⟨y, hy, hyV⟩ := hcovY
        have hdisj : Disjoint y (VDs S) := by
          rw [Finset.disjoint_iff_inter_eq_empty]; exact hyV
        have hyne : y.Nonempty := card_pos.1 (by rw [hYs y hy]; omega)
        obtain ⟨v1, hv1⟩ := hyne
        have hdn0 : ∀ v ∈ y, dn S v = 0 := by
          intro v hv
          by_contra h0
          exact Finset.disjoint_left.1 hdisj hv (mem_VDs.2 (Nat.pos_of_ne_zero h0))
        have hpal := palette_cond 𝒴 S hR hr1 (by nlinarith) hSk y hy (hYs y hy) v1
          (fun v hv _ => hdn0 v hv) (hdn1 v1) (fun i j hij => by
            have h0 := hdn0 v1 hv1
            unfold dn at h0
            rw [card_eq_zero] at h0
            have : (i, j) ∈ denseSet S v1 := mem_dense.2 (by omega)
            rw [h0] at this; simp at this)
        by_cases hyH : y ⊆ Hs S
        · have hyeq : y = Hs S := eq_of_subset_of_card_le hyH (by rw [hYs y hy, hHs])
          have h0 : Hs S ∩ VDs S = ∅ := by
            rw [← hyeq]; exact Finset.disjoint_iff_inter_eq_empty.1 hdisj
          have := final_count S hsM hHc hdn1 hfull ∅ (by simp)
          rw [hHs, hVD, h0] at this
          simp only [card_empty, zero_mul, add_zero] at this
          have e : s * (r * M) + r * (s * M) = 2 * (r * (s * M)) := by ring
          omega
        · obtain ⟨v0, hv0y, hv0H⟩ := not_subset.1 hyH
          have := final_count S hsM hHc hdn1 hfull {v0} (by
            intro v hv
            rw [mem_singleton.1 hv]
            exact ⟨hv0H, Finset.disjoint_left.1 hdisj hv0y, hpal v0 hv0y⟩)
          rw [hHs, hVD, card_singleton, one_mul] at this
          have hint : (Hs S ∩ VDs S).card ≤ s :=
            (card_le_card inter_subset_left).trans (le_of_eq hHs)
          have e : s * (r * M) + r * (s * M) = 2 * (r * (s * M)) := by ring
          have hMr : s + 4 * r + 2 ≤ M := by nlinarith
          omega

end GLMain

namespace GLSubst

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

def prod (x : Finset V) (f : V → Finset W) : Finset (V × W) :=
  (x ×ˢ Finset.univ).filter (fun p => p.2 ∈ f p.1)

theorem mem_prod {x : Finset V} {f : V → Finset W} {p : V × W} :
    p ∈ prod x f ↔ p.1 ∈ x ∧ p.2 ∈ f p.1 := by
  simp [prod]

theorem prod_inter_card (x y : Finset V) (f g : V → Finset W) (hxy : (x ∩ y).card = 1)
    (hfg : ∀ v ∈ x ∩ y, (f v ∩ g v).card = 1) : (prod x f ∩ prod y g).card = 1 := by
  obtain ⟨v0, hv0⟩ := Finset.card_eq_one.1 hxy
  have hv0m : v0 ∈ x ∩ y := by rw [hv0]; exact Finset.mem_singleton_self v0
  obtain ⟨w0, hw0⟩ := Finset.card_eq_one.1 (hfg v0 hv0m)
  rw [Finset.card_eq_one]
  refine ⟨(v0, w0), ?_⟩
  ext ⟨v, w⟩
  simp only [Finset.mem_inter, mem_prod, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hvx, hwf⟩, hvy, hwg⟩
    have hv : v ∈ x ∩ y := Finset.mem_inter.2 ⟨hvx, hvy⟩
    rw [hv0, Finset.mem_singleton] at hv
    rw [hv] at hwf hwg
    have hw : w ∈ f v0 ∩ g v0 := Finset.mem_inter.2 ⟨hwf, hwg⟩
    rw [hw0, Finset.mem_singleton] at hw
    exact ⟨hv, hw⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    have hw : w0 ∈ f v0 ∩ g v0 := by rw [hw0]; exact Finset.mem_singleton_self w0
    exact ⟨⟨(Finset.mem_inter.1 hv0m).1, (Finset.mem_inter.1 hw).1⟩,
      (Finset.mem_inter.1 hv0m).2, (Finset.mem_inter.1 hw).2⟩

theorem prod_card (x : Finset V) (f : V → Finset W) (r c : ℕ) (hx : x.card = r)
    (hf : ∀ v ∈ x, (f v).card = c) : (prod x f).card = r * c := by
  have : prod x f = (x.sigma f).map ⟨fun p => (p.1, p.2), by
      rintro ⟨a, b⟩ ⟨a', b'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl⟩ := by
    ext ⟨v, w⟩
    simp only [prod, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_map, Finset.mem_sigma]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨v, w⟩, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, h⟩
      have h' : a = v ∧ b = w := Prod.mk.inj (show (a, b) = (v, w) from h)
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨h1, h2⟩
  rw [this, Finset.card_map, Finset.card_sigma, Finset.sum_congr rfl hf]
  simp [hx]

omit [Fintype V] [DecidableEq V] [DecidableEq W] in

theorem cover_outer (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (S : Finset (V × W))
    (hS : ∀ x ∈ 𝒳o, ∀ f : V → Finset W, (∀ v ∈ x, f v ∈ 𝒳i) → ∃ p ∈ S, p.1 ∈ x ∧ p.2 ∈ f p.1) :
    ∀ x ∈ 𝒳o, ∃ v ∈ x, ∀ z ∈ 𝒳i, ∃ w ∈ z, (v, w) ∈ S := by
  classical
  intro x hx
  by_contra hcon
  push Not at hcon
  choose g hg1 hg2 using hcon
  let f : V → Finset W := fun v => if h : v ∈ x then g v h else ∅
  obtain ⟨p, hpS, hpx, hpf⟩ := hS x hx f (fun v hv => by simp [f, hv, hg1])
  have : p.2 ∈ g p.1 hpx := by simpa [f, hpx] using hpf
  exact hg2 p.1 hpx p.2 this hpS

theorem cost_outer (𝒳i : Finset (Finset W)) (t : ℕ)
    (ht : ∀ T : Finset W, (∀ z ∈ 𝒳i, ∃ w ∈ z, w ∈ T) → t ≤ T.card) (S : Finset (V × W)) :
    (Finset.univ.filter (fun v => ∀ z ∈ 𝒳i, ∃ w ∈ z, (v, w) ∈ S)).card * t ≤ S.card := by
  classical
  set Q := Finset.univ.filter (fun v => ∀ z ∈ 𝒳i, ∃ w ∈ z, (v, w) ∈ S)
  have hfib : ∀ v ∈ Q, t ≤ (S.filter (fun p => p.1 = v)).card := by
    intro v hv
    have hv' : ∀ z ∈ 𝒳i, ∃ w ∈ z, (v, w) ∈ S := (Finset.mem_filter.1 hv).2
    let T := (S.filter (fun p => p.1 = v)).image Prod.snd
    have h1 : t ≤ T.card := ht T (fun z hz => by
      obtain ⟨w, hwz, hwS⟩ := hv' z hz
      exact ⟨w, hwz, Finset.mem_image.2 ⟨(v, w), Finset.mem_filter.2 ⟨hwS, rfl⟩, rfl⟩⟩)
    exact h1.trans Finset.card_image_le
  calc Q.card * t = ∑ _v ∈ Q, t := by simp
    _ ≤ ∑ v ∈ Q, (S.filter (fun p => p.1 = v)).card := Finset.sum_le_sum hfib
    _ ≤ ∑ v ∈ Finset.univ, (S.filter (fun p => p.1 = v)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = S.card := (Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)).symm

theorem tau_prod (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (tO ti : ℕ)
    (hto : ∀ T : Finset V, (∀ x ∈ 𝒳o, ∃ v ∈ x, v ∈ T) → tO ≤ T.card)
    (hti : ∀ T : Finset W, (∀ z ∈ 𝒳i, ∃ w ∈ z, w ∈ T) → ti ≤ T.card) (S : Finset (V × W))
    (hS : ∀ x ∈ 𝒳o, ∀ f : V → Finset W, (∀ v ∈ x, f v ∈ 𝒳i) → ∃ p ∈ S, p.1 ∈ x ∧ p.2 ∈ f p.1) :
    tO * ti ≤ S.card := by
  classical
  have hQ := hto (Finset.univ.filter (fun v => ∀ z ∈ 𝒳i, ∃ w ∈ z, (v, w) ∈ S)) (by
    intro x hx
    obtain ⟨v, hvx, hv⟩ := cover_outer 𝒳o 𝒳i S hS x hx
    exact ⟨v, hvx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩)
  exact (Nat.mul_le_mul_right ti hQ).trans (cost_outer 𝒳i ti hti S)

theorem residual_extend (𝒳i : Finset (Finset W)) (S : Finset (V × W)) (x : Finset V)
    (hx : ∀ v ∈ x, ∃ z ∈ 𝒳i, ∀ w ∈ z, (v, w) ∉ S) (v0 : V) (z0 : Finset W) (hz0i : z0 ∈ 𝒳i)
    (hz0 : ∀ w ∈ z0, (v0, w) ∉ S) :
    ∃ f : V → Finset W, (∀ v ∈ x, f v ∈ 𝒳i) ∧ (∀ p ∈ prod x f, p ∉ S) ∧ f v0 = z0 := by
  classical
  choose! g hg1 hg2 using hx
  refine ⟨fun v => if v = v0 then z0 else g v, ?_, ?_, by simp⟩
  · intro v hv
    by_cases h : v = v0
    · simp [h, hz0i]
    · simp [h, hg1 v hv]
  · rintro ⟨v, w⟩ hp
    rw [mem_prod] at hp
    obtain ⟨hv, hw⟩ := hp
    by_cases h : v = v0
    · subst h; rw [if_pos rfl] at hw; exact hz0 w hw
    · rw [if_neg h] at hw; exact hg2 v hv w hw

theorem residual_mem (𝒳i : Finset (Finset W)) (S : Finset (V × W)) (x : Finset V)
    (hx : ∀ v ∈ x, ∃ z ∈ 𝒳i, ∀ w ∈ z, (v, w) ∉ S) (v0 : V) (hv0 : v0 ∈ x) (z0 : Finset W)
    (hz0i : z0 ∈ 𝒳i) (hz0 : ∀ w ∈ z0, (v0, w) ∉ S) (w0 : W) (hw0 : w0 ∈ z0) :
    ∃ f : V → Finset W, (∀ v ∈ x, f v ∈ 𝒳i) ∧ (∀ p ∈ prod x f, p ∉ S) ∧ (v0, w0) ∈ prod x f := by
  obtain ⟨f, hf1, hf2, hf3⟩ := residual_extend 𝒳i S x hx v0 z0 hz0i hz0
  exact ⟨f, hf1, hf2, mem_prod.2 ⟨hv0, hf3 ▸ hw0⟩⟩

theorem residual_union_sub (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (S : Finset (V × W))
    (v0 : V) (w0 : W)
    (hv : ∃ x ∈ 𝒳o, v0 ∈ x ∧ ∀ v ∈ x, ∃ z ∈ 𝒳i, ∀ w ∈ z, (v, w) ∉ S)
    (hw : ∃ z ∈ 𝒳i, w0 ∈ z ∧ ∀ w ∈ z, (v0, w) ∉ S) :
    ∃ x ∈ 𝒳o, ∃ f : V → Finset W, (∀ v ∈ x, f v ∈ 𝒳i) ∧ (∀ p ∈ prod x f, p ∉ S) ∧
      (v0, w0) ∈ prod x f := by
  obtain ⟨x, hxo, hv0, hx⟩ := hv
  obtain ⟨z0, hz0i, hw0, hz0⟩ := hw
  exact ⟨x, hxo, residual_mem 𝒳i S x hx v0 hv0 z0 hz0i hz0 w0 hw0⟩

open Classical in

noncomputable def Uprod (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (S : Finset (V × W)) :
    Finset (V × W) :=
  Finset.univ.filter (fun p => ∃ x ∈ 𝒳o, ∃ f : V → Finset W, (∀ v ∈ x, f v ∈ 𝒳i) ∧
    (∀ q ∈ prod x f, q ∉ S) ∧ p ∈ prod x f)

open Classical in

noncomputable def Llow (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (S : Finset (V × W)) :
    Finset (V × W) :=
  Finset.univ.filter (fun p => (∃ x ∈ 𝒳o, p.1 ∈ x ∧ ∀ v ∈ x, ∃ z ∈ 𝒳i, ∀ w ∈ z, (v, w) ∉ S) ∧
    ∃ z ∈ 𝒳i, p.2 ∈ z ∧ ∀ w ∈ z, (p.1, w) ∉ S)

theorem Llow_card_le (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (S : Finset (V × W)) :
    (Llow 𝒳o 𝒳i S).card ≤ (Uprod 𝒳o 𝒳i S).card := by
  apply Finset.card_le_card
  rintro ⟨v, w⟩ hp
  simp only [Llow, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  simp only [Uprod, Finset.mem_filter, Finset.mem_univ, true_and]
  exact residual_union_sub 𝒳o 𝒳i S v w hp.1 hp.2

open Classical in

noncomputable def Uo (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (S : Finset (V × W)) :
    Finset V :=
  Finset.univ.filter (fun v => ∃ x ∈ 𝒳o, v ∈ x ∧ ∀ u ∈ x, ∃ z ∈ 𝒳i, ∀ w ∈ z, (u, w) ∉ S)

open Classical in

noncomputable def Ui (𝒳i : Finset (Finset W)) (S : Finset (V × W)) (v : V) : Finset W :=
  Finset.univ.filter (fun w => ∃ z ∈ 𝒳i, w ∈ z ∧ ∀ w' ∈ z, (v, w') ∉ S)

theorem Llow_card (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (S : Finset (V × W)) :
    (Llow 𝒳o 𝒳i S).card = ∑ v ∈ Uo 𝒳o 𝒳i S, (Ui 𝒳i S v).card := by
  classical
  have : Llow 𝒳o 𝒳i S = (Uo 𝒳o 𝒳i S).biUnion (fun v => (Ui 𝒳i S v).image (fun w => (v, w))) := by
    ext ⟨v, w⟩
    simp only [Llow, Uo, Ui, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨v, h1, w, h2, rfl, rfl⟩
    · rintro ⟨v', h1, w', h2, rfl, rfl⟩
      exact ⟨h1, h2⟩
  rw [this, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun v _ => ?_)
    exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
  · intro v _ v' _ hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨w', -, h⟩ := Finset.mem_image.1 hp'
    exact hne (Prod.mk.inj h).1.symm

open Classical in

noncomputable def Qb (𝒳i : Finset (Finset W)) (S : Finset (V × W)) : Finset V :=
  Finset.univ.filter (fun v => ∀ z ∈ 𝒳i, ∃ w ∈ z, (v, w) ∈ S)

theorem mem_Uo_iff (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (S : Finset (V × W))
    (v : V) : v ∈ Uo 𝒳o 𝒳i S ↔ ∃ x ∈ 𝒳o, v ∈ x ∧ Disjoint x (Qb 𝒳i S) := by
  classical
  simp only [Uo, Qb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_left]
  constructor
  · rintro ⟨x, hx, hvx, h⟩
    refine ⟨x, hx, hvx, fun u hu hQ => ?_⟩
    obtain ⟨z, hz, hzS⟩ := h u hu
    obtain ⟨w, hw, hwS⟩ := hQ z hz
    exact hzS w hw hwS
  · rintro ⟨x, hx, hvx, h⟩
    refine ⟨x, hx, hvx, fun u hu => ?_⟩
    have := h hu
    push Not at this
    exact this

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in

theorem sum_sub_ge {ι : Type} (U : Finset ι) (d : ℕ) (s : ι → ℕ) :
    d * U.card ≤ ∑ v ∈ U, (d - s v) + ∑ v ∈ U, s v := by
  rw [← Finset.sum_add_distrib]
  calc d * U.card = ∑ _v ∈ U, d := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ U, (d - s v + s v) := Finset.sum_le_sum (fun v _ => by omega)

theorem budget_split (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (t : ℕ)
    (ht : ∀ T : Finset W, (∀ z ∈ 𝒳i, ∃ w ∈ z, w ∈ T) → t ≤ T.card) (S : Finset (V × W)) :
    ∑ v ∈ Uo 𝒳o 𝒳i S, (S.filter (fun p => p.1 = v)).card + (Qb 𝒳i S).card * t ≤ S.card := by
  classical
  have hdisj : Disjoint (Uo 𝒳o 𝒳i S) (Qb 𝒳i S) := by
    rw [Finset.disjoint_left]
    intro v hv hQ
    obtain ⟨x, -, hvx, hx⟩ := (mem_Uo_iff 𝒳o 𝒳i S v).1 hv
    exact Finset.disjoint_left.1 hx hvx hQ
  have hQ : (Qb 𝒳i S).card * t ≤ ∑ v ∈ Qb 𝒳i S, (S.filter (fun p => p.1 = v)).card := by
    calc (Qb 𝒳i S).card * t = ∑ _v ∈ Qb 𝒳i S, t := by simp
      _ ≤ _ := Finset.sum_le_sum (fun v hv => by
        have hv' : ∀ z ∈ 𝒳i, ∃ w ∈ z, (v, w) ∈ S := by
          simpa [Qb] using hv
        refine (ht ((S.filter (fun p => p.1 = v)).image Prod.snd) (fun z hz => ?_)).trans
          Finset.card_image_le
        obtain ⟨w, hwz, hwS⟩ := hv' z hz
        exact ⟨w, hwz, Finset.mem_image.2 ⟨(v, w), Finset.mem_filter.2 ⟨hwS, rfl⟩, rfl⟩⟩)
  calc _ ≤ ∑ v ∈ Uo 𝒳o 𝒳i S, (S.filter (fun p => p.1 = v)).card +
        ∑ v ∈ Qb 𝒳i S, (S.filter (fun p => p.1 = v)).card := Nat.add_le_add_left hQ _
    _ = ∑ v ∈ Uo 𝒳o 𝒳i S ∪ Qb 𝒳i S, (S.filter (fun p => p.1 = v)).card :=
        (Finset.sum_union hdisj).symm
    _ ≤ ∑ v ∈ Finset.univ, (S.filter (fun p => p.1 = v)).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = S.card := (Finset.card_eq_sum_card_fiberwise (fun p _ => Finset.mem_univ p.1)).symm

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in

theorem inner_sum (U : Finset V) (s u : V → ℕ) (num c d den : ℕ)
    (h : ∀ v ∈ U, num * c * (d - s v) ≤ den * u v) :
    num * c * (d * U.card - ∑ v ∈ U, s v) ≤ den * ∑ v ∈ U, u v := by
  have h1 : d * U.card - ∑ v ∈ U, s v ≤ ∑ v ∈ U, (d - s v) := by
    have := sum_sub_ge U d s; omega
  calc num * c * (d * U.card - ∑ v ∈ U, s v) ≤ num * c * ∑ v ∈ U, (d - s v) :=
        Nat.mul_le_mul_left _ h1
    _ = ∑ v ∈ U, num * c * (d - s v) := by rw [Finset.mul_sum]
    _ ≤ ∑ v ∈ U, den * u v := Finset.sum_le_sum h
    _ = den * ∑ v ∈ U, u v := by rw [Finset.mul_sum]

theorem subst_residual (𝒳o : Finset (Finset V)) (𝒳i : Finset (Finset W)) (num c d den : ℕ)
    (ht : ∀ T : Finset W, (∀ z ∈ 𝒳i, ∃ w ∈ z, w ∈ T) → d ≤ T.card) (S : Finset (V × W))
    (hin : ∀ v, num * c * (d - (S.filter (fun p => p.1 = v)).card) ≤ den * (Ui 𝒳i S v).card) :
    num * c * (d * (Uo 𝒳o 𝒳i S).card - (S.card - d * (Qb 𝒳i S).card)) ≤
      den * (Uprod 𝒳o 𝒳i S).card := by
  have h1 := inner_sum (Uo 𝒳o 𝒳i S) (fun v => (S.filter (fun p => p.1 = v)).card)
    (fun v => (Ui 𝒳i S v).card) num c d den (fun v _ => hin v)
  have h2 := budget_split 𝒳o 𝒳i d ht S
  have h3 := Llow_card_le 𝒳o 𝒳i S
  rw [Llow_card] at h3
  have h4 : d * (Uo 𝒳o 𝒳i S).card - (S.card - d * (Qb 𝒳i S).card) ≤
      d * (Uo 𝒳o 𝒳i S).card - ∑ v ∈ Uo 𝒳o 𝒳i S, (S.filter (fun p => p.1 = v)).card := by
    rw [mul_comm d (Qb 𝒳i S).card]; omega
  calc _ ≤ num * c * (d * (Uo 𝒳o 𝒳i S).card -
        ∑ v ∈ Uo 𝒳o 𝒳i S, (S.filter (fun p => p.1 = v)).card) := Nat.mul_le_mul_left _ h4
    _ ≤ den * ∑ v ∈ Uo 𝒳o 𝒳i S, (Ui 𝒳i S v).card := h1
    _ ≤ den * (Uprod 𝒳o 𝒳i S).card := Nat.mul_le_mul_left _ h3

end GLSubst

namespace GLChain

theorem chain (A q w U a b c d no dO ni di : ℤ) (hq : q ≤ b) (hdq : d * q ≤ w) (hw : w ≤ b * d)
    (hA0 : 0 ≤ A) (hd : 0 ≤ d) (hni : 0 ≤ ni) (hc : 0 ≤ c) (hdo : 0 ≤ dO)
    (hout : no * a * (b - q) ≤ dO * A) (hla : dO ≤ no * a)
    (hprod : ni * c * (d * A - (w - d * q)) ≤ di * U) :
    ni * no * a * c * (b * d - w) ≤ di * dO * U := by
  have k1 : no * a * (b * d - w) ≤ dO * (d * A - (w - d * q)) := by
    have e1 : no * a * (b - q) * d ≤ dO * A * d := mul_le_mul_of_nonneg_right hout hd
    have e2 : dO * (w - d * q) ≤ no * a * (w - d * q) :=
      mul_le_mul_of_nonneg_right hla (by linarith)
    nlinarith
  have k2 : ni * c * (no * a * (b * d - w)) ≤ ni * c * (dO * (d * A - (w - d * q))) :=
    mul_le_mul_of_nonneg_left k1 (mul_nonneg hni hc)
  have k3 : dO * (ni * c * (d * A - (w - d * q))) ≤ dO * (di * U) :=
    mul_le_mul_of_nonneg_left hprod hdo
  nlinarith

end GLChain

namespace GLLoom

open Finset GLSubst

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def covers (F : Finset (Finset V)) (T : Finset V) : Prop := ∀ x ∈ F, (x ∩ T).Nonempty

structure IsLoom (X Y : Finset (Finset V)) (a b num den : ℕ) : Prop where
  orth : ∀ x ∈ X, ∀ y ∈ Y, (x ∩ y).card = 1
  hX : ∀ x ∈ X, x.card = a
  hY : ∀ y ∈ Y, y.card = b
  resX : ∀ T : Finset V, num * a * (b - T.card) ≤ den * (GLMain.resid X T).card
  resY : ∀ T : Finset V, num * b * (a - T.card) ≤ den * (GLMain.resid Y T).card
  cross : ∀ H T : Finset V, covers X H → H.card ≤ b → covers Y T → T.card ≤ a →
    (H ∩ T).card ≤ 1
  neX : X.Nonempty
  neY : Y.Nonempty
  num_pos : 0 < num
  den_pos : 0 < den
  den_le : den ≤ num
  a_pos : 0 < a
  b_pos : 0 < b

theorem resid_empty_of_covers {F : Finset (Finset V)} {T : Finset V} (h : covers F T) :
    GLMain.resid F T = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨x, hx, hdisj, -⟩ := GLMain.mem_resid.1 hv
  obtain ⟨w, hw⟩ := h x hx
  exact Finset.disjoint_left.1 hdisj (mem_inter.1 hw).1 (mem_inter.1 hw).2

theorem tau_of_res {F : Finset (Finset V)} {a b num den : ℕ} (hnum : 0 < num) (ha : 0 < a)
    (hres : ∀ T : Finset V, num * a * (b - T.card) ≤ den * (GLMain.resid F T).card)
    (T : Finset V) (hT : covers F T) : b ≤ T.card := by
  have := hres T
  rw [resid_empty_of_covers hT, card_empty, mul_zero] at this
  have hp : 0 < num * a := Nat.mul_pos hnum ha
  have : b - T.card = 0 := by
    by_contra h
    have : 0 < num * a * (b - T.card) := Nat.mul_pos hp (Nat.pos_of_ne_zero h)
    omega
  omega

open Classical in

noncomputable def prodFam (Fo : Finset (Finset V)) (Fi : Finset (Finset W)) :
    Finset (Finset (V × W)) :=
  ((Fo ×ˢ (univ : Finset (V → Finset W))).filter (fun p => ∀ v ∈ p.1, p.2 v ∈ Fi)).image
    (fun p => prod p.1 p.2)

theorem mem_prodFam {Fo : Finset (Finset V)} {Fi : Finset (Finset W)} {P : Finset (V × W)} :
    P ∈ prodFam Fo Fi ↔ ∃ x ∈ Fo, ∃ f : V → Finset W, (∀ v ∈ x, f v ∈ Fi) ∧ prod x f = P := by
  classical
  simp only [prodFam, mem_image, mem_filter, mem_product, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨x, f, ⟨hx, hf⟩, rfl⟩; exact ⟨x, hx, f, hf, rfl⟩
  · rintro ⟨x, hx, f, hf, rfl⟩; exact ⟨x, f, ⟨hx, hf⟩, rfl⟩

def fiber (S : Finset (V × W)) (v : V) : Finset W := (S.filter (fun p => p.1 = v)).image Prod.snd

theorem fiber_card (S : Finset (V × W)) (v : V) :
    (fiber S v).card = (S.filter (fun p => p.1 = v)).card := by
  unfold fiber
  apply card_image_of_injOn
  intro p hp q hq h
  simp only [coe_filter, Set.mem_setOf_eq] at hp hq
  exact Prod.ext (hp.2.trans hq.2.symm) h

theorem mem_fiber {S : Finset (V × W)} {v : V} {w : W} : w ∈ fiber S v ↔ (v, w) ∈ S := by
  unfold fiber
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨⟨v', w'⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(v, w), ⟨h, rfl⟩, rfl⟩

theorem Uprod_eq (Fo : Finset (Finset V)) (Fi : Finset (Finset W)) (S : Finset (V × W)) :
    Uprod Fo Fi S = GLMain.resid (prodFam Fo Fi) S := by
  classical
  ext z
  simp only [Uprod, mem_filter, mem_univ, true_and, GLMain.mem_resid, mem_prodFam]
  constructor
  · rintro ⟨x, hx, f, hf, havoid, hz⟩
    exact ⟨prod x f, ⟨x, hx, f, hf, rfl⟩, Finset.disjoint_left.2 (fun q hq hqS => havoid q hq hqS), hz⟩
  · rintro ⟨P, ⟨x, hx, f, hf, rfl⟩, hdisj, hz⟩
    exact ⟨x, hx, f, hf, fun q hq hqS => Finset.disjoint_left.1 hdisj hq hqS, hz⟩

theorem Ui_eq (Fi : Finset (Finset W)) (S : Finset (V × W)) (v : V) :
    Ui Fi S v = GLMain.resid Fi (fiber S v) := by
  classical
  ext w
  simp only [Ui, mem_filter, mem_univ, true_and, GLMain.mem_resid]
  constructor
  · rintro ⟨z, hz, hwz, hav⟩
    exact ⟨z, hz, Finset.disjoint_left.2 (fun w' hw' hf => hav w' hw' (mem_fiber.1 hf)), hwz⟩
  · rintro ⟨z, hz, hdisj, hwz⟩
    exact ⟨z, hz, hwz, fun w' hw' hS => Finset.disjoint_left.1 hdisj hw' (mem_fiber.2 hS)⟩

theorem Uo_eq (Fo : Finset (Finset V)) (Fi : Finset (Finset W)) (S : Finset (V × W)) :
    Uo Fo Fi S = GLMain.resid Fo (Qb Fi S) := by
  ext v
  rw [mem_Uo_iff, GLMain.mem_resid]
  constructor
  · rintro ⟨x, hx, hv, hd⟩; exact ⟨x, hx, hd, hv⟩
  · rintro ⟨x, hx, hd, hv⟩; exact ⟨x, hx, hv, hd⟩

theorem prod_res (Fo : Finset (Finset V)) (Fi : Finset (Finset W)) (a b c d no dO ni di : ℕ)
    (hFo : ∀ T : Finset V, no * a * (b - T.card) ≤ dO * (GLMain.resid Fo T).card)
    (hFi : ∀ T : Finset W, ni * c * (d - T.card) ≤ di * (GLMain.resid Fi T).card)
    (hla : dO ≤ no * a) (hni : 0 < ni) (hc : 0 < c) (S : Finset (V × W)) :
    ni * no * (a * c) * (b * d - S.card) ≤ di * dO * (GLMain.resid (prodFam Fo Fi) S).card := by
  classical
  have htau : ∀ T : Finset W, (∀ z ∈ Fi, ∃ w ∈ z, w ∈ T) → d ≤ T.card := by
    intro T hT
    exact tau_of_res hni hc hFi T (fun z hz => by
      obtain ⟨w, hwz, hwT⟩ := hT z hz; exact ⟨w, mem_inter.2 ⟨hwz, hwT⟩⟩)
  have hbud := budget_split Fo Fi d htau S
  by_cases hbig : b * d ≤ S.card
  · simp [Nat.sub_eq_zero_of_le hbig]
  push Not at hbig
  have hsub := subst_residual Fo Fi ni c d di htau S (fun v => by
    rw [Ui_eq, ← fiber_card]; exact hFi _)
  rw [Uprod_eq] at hsub
  have hout := hFo (Qb Fi S)
  rw [← Uo_eq] at hout
  set Q := (Qb Fi S).card
  set A := (Uo Fo Fi S).card
  set U := (GLMain.resid (prodFam Fo Fi) S).card
  set w := S.card
  have hdq : d * Q ≤ w := by
    have : Q * d ≤ w := le_trans (Nat.le_add_left _ _) hbud
    linarith [mul_comm Q d]
  have hq : Q ≤ b := by
    by_contra h
    push Not at h
    have : d * b ≤ d * Q := Nat.mul_le_mul_left _ h.le
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0] at hbig; simp at hbig
      · exact h0
    have : d * (b + 1) ≤ d * Q := Nat.mul_le_mul_left _ h
    nlinarith

  have key := GLChain.chain (A : ℤ) Q w U a b c d no dO ni di (by exact_mod_cast hq)
    (by exact_mod_cast hdq) (by exact_mod_cast (show w ≤ b * d by omega)) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by
      have : ((no * a * (b - Q) : ℕ) : ℤ) ≤ ((dO * A : ℕ) : ℤ) := by exact_mod_cast hout
      push_cast [Nat.cast_sub hq] at this; linarith)
    (by exact_mod_cast hla)
    (by
      by_cases hca : w - d * Q ≤ d * A
      · have : ((ni * c * (d * A - (w - d * Q)) : ℕ) : ℤ) ≤ ((di * U : ℕ) : ℤ) := by
          exact_mod_cast hsub
        push_cast [Nat.cast_sub hca, Nat.cast_sub hdq] at this; linarith
      · push Not at hca
        have h1 : (d : ℤ) * A - (w - d * Q) < 0 := by
          have : ((d * A : ℕ) : ℤ) < ((w - d * Q : ℕ) : ℤ) := by exact_mod_cast hca
          push_cast [Nat.cast_sub hdq] at this; linarith
        have h2 : (0 : ℤ) ≤ ni * c := by positivity
        have h3 : (0 : ℤ) ≤ di * U := by positivity
        nlinarith)
  have : ((ni * no * (a * c) * (b * d - w) : ℕ) : ℤ) ≤ ((di * dO * U : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub (show w ≤ b * d by omega)]
    linarith
  exact_mod_cast this

theorem covers_iff_hits {F : Finset (Finset V)} {T : Finset V} :
    covers F T ↔ ∀ x ∈ F, ∃ v ∈ x, v ∈ T := by
  unfold covers
  constructor
  · intro h x hx; obtain ⟨v, hv⟩ := h x hx; exact ⟨v, (mem_inter.1 hv).1, (mem_inter.1 hv).2⟩
  · intro h x hx; obtain ⟨v, hv, hvT⟩ := h x hx; exact ⟨v, mem_inter.2 ⟨hv, hvT⟩⟩

theorem mem_Qb {Fi : Finset (Finset W)} {S : Finset (V × W)} {v : V} :
    v ∈ Qb Fi S ↔ covers Fi (fiber S v) := by
  classical
  simp only [Qb, mem_filter, mem_univ, true_and, covers_iff_hits, mem_fiber]

theorem tight (Fo : Finset (Finset V)) (Fi : Finset (Finset W)) (bo d : ℕ) (hd : 0 < d)
    (htaui : ∀ T : Finset W, covers Fi T → d ≤ T.card)
    (htauo : ∀ T : Finset V, covers Fo T → bo ≤ T.card)
    (H : Finset (V × W)) (hH : covers (prodFam Fo Fi) H) (hHc : H.card ≤ bo * d) :
    covers Fo (Qb Fi H) ∧ (Qb Fi H).card ≤ bo ∧ (∀ v, v ∉ Qb Fi H → fiber H v = ∅) ∧
      ∀ v ∈ Qb Fi H, (fiber H v).card ≤ d := by
  classical
  have hcov : covers Fo (Qb Fi H) := by
    rw [covers_iff_hits]
    intro x hx
    obtain ⟨v, hvx, hv⟩ := cover_outer Fo Fi H (fun x hx f hf => by
      obtain ⟨p, hp⟩ := hH (prod x f) (mem_prodFam.2 ⟨x, hx, f, hf, rfl⟩)
      rw [mem_inter, mem_prod] at hp
      exact ⟨p, hp.2, hp.1.1, hp.1.2⟩) x hx
    refine ⟨v, hvx, mem_Qb.2 ?_⟩
    rw [covers_iff_hits]
    intro z hz
    obtain ⟨w, hwz, hw⟩ := hv z hz
    exact ⟨w, hwz, mem_fiber.2 hw⟩
  have hbo := htauo _ hcov
  have hsum : H.card = ∑ v, (fiber H v).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    exact sum_congr rfl (fun v _ => (fiber_card H v).symm)
  have hsplit := sum_add_sum_compl (Qb Fi H) (fun v => (fiber H v).card)
  have hQ : (Qb Fi H).card * d ≤ ∑ v ∈ Qb Fi H, (fiber H v).card := by
    calc (Qb Fi H).card * d = ∑ _v ∈ Qb Fi H, d := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum (fun v hv => htaui _ (mem_Qb.1 hv))
  have hbd : bo * d ≤ (Qb Fi H).card * d := Nat.mul_le_mul_right _ hbo
  refine ⟨hcov, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have h1 : (bo + 1) * d ≤ (Qb Fi H).card * d := Nat.mul_le_mul_right _ h
    have h3 : (bo + 1) * d = bo * d + d := by ring
    omega
  · intro v hv
    by_contra hne
    have hpos : 0 < (fiber H v).card := card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
    have : (fiber H v).card ≤ ∑ v ∈ (Qb Fi H)ᶜ, (fiber H v).card :=
      single_le_sum (f := fun v => (fiber H v).card) (fun _ _ => Nat.zero_le _) (mem_compl.2 hv)
    omega
  · intro v hv
    by_contra h
    push Not at h
    have h1 : ∑ w ∈ Qb Fi H, (fiber H w).card ≥ ((Qb Fi H).erase v).card * d + (d + 1) := by
      rw [← add_sum_erase _ _ hv]
      have : ((Qb Fi H).erase v).card * d ≤ ∑ w ∈ (Qb Fi H).erase v, (fiber H w).card := by
        calc ((Qb Fi H).erase v).card * d = ∑ _w ∈ (Qb Fi H).erase v, d := by
              rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum (fun w hw => htaui _ (mem_Qb.1 (mem_of_mem_erase hw)))
      omega
    rw [card_erase_of_mem hv] at h1
    have : ((Qb Fi H).card - 1) * d + d = (Qb Fi H).card * d := by
      have : 1 ≤ (Qb Fi H).card := card_pos.2 ⟨v, hv⟩
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel this]
    omega

theorem prod_cross (Xo Yo : Finset (Finset V)) (Xi Yi : Finset (Finset W)) (a b c d : ℕ)
    (hc : 0 < c) (hd : 0 < d)
    (htXo : ∀ T, covers Xo T → b ≤ T.card) (htYo : ∀ T, covers Yo T → a ≤ T.card)
    (htXi : ∀ T, covers Xi T → d ≤ T.card) (htYi : ∀ T, covers Yi T → c ≤ T.card)
    (hco : ∀ H T : Finset V, covers Xo H → H.card ≤ b → covers Yo T → T.card ≤ a →
      (H ∩ T).card ≤ 1)
    (hci : ∀ H T : Finset W, covers Xi H → H.card ≤ d → covers Yi T → T.card ≤ c →
      (H ∩ T).card ≤ 1)
    (H T : Finset (V × W)) (hH : covers (prodFam Xo Xi) H) (hHc : H.card ≤ b * d)
    (hT : covers (prodFam Yo Yi) T) (hTc : T.card ≤ a * c) : (H ∩ T).card ≤ 1 := by
  classical
  obtain ⟨hQc, hQs, hQout, hQin⟩ := tight Xo Xi b d hd htXi htXo H hH hHc
  obtain ⟨hPc, hPs, hPout, hPin⟩ := tight Yo Yi a c hc htYi htYo T hT hTc
  have houter := hco _ _ hQc hQs hPc hPs
  have hsum : (H ∩ T).card = ∑ v, (fiber (H ∩ T) v).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    exact sum_congr rfl (fun v _ => (fiber_card (H ∩ T) v).symm)
  have hfib : ∀ v, fiber (H ∩ T) v = fiber H v ∩ fiber T v := by
    intro v; ext w; simp [mem_fiber]
  have hle : ∀ v, (fiber (H ∩ T) v).card ≤ if v ∈ Qb Xi H ∩ Qb Yi T then 1 else 0 := by
    intro v
    rw [hfib]
    split_ifs with hv
    · obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
      exact hci _ _ (mem_Qb.1 hv1) (hQin v hv1) (mem_Qb.1 hv2) (hPin v hv2)
    · rw [mem_inter, not_and_or] at hv
      rcases hv with hv | hv
      · rw [hQout v hv]; simp
      · rw [hPout v hv]; simp
  calc (H ∩ T).card = ∑ v, (fiber (H ∩ T) v).card := hsum
    _ ≤ ∑ v, (if v ∈ Qb Xi H ∩ Qb Yi T then 1 else 0) := sum_le_sum (fun v _ => hle v)
    _ = (Qb Xi H ∩ Qb Yi T).card := by rw [sum_boole]; simp only [Nat.cast_id]; congr 1; ext v; simp
    _ ≤ 1 := houter

theorem prod_loom {Xo Yo : Finset (Finset V)} {Xi Yi : Finset (Finset W)}
    {a b no dO c d ni di : ℕ} (Lo : IsLoom Xo Yo a b no dO) (Li : IsLoom Xi Yi c d ni di) :
    IsLoom (prodFam Xo Xi) (prodFam Yo Yi) (a * c) (b * d) (ni * no) (di * dO) := by
  classical
  have htXo := tau_of_res Lo.num_pos Lo.a_pos Lo.resX
  have htYo := tau_of_res Lo.num_pos Lo.b_pos Lo.resY
  have htXi := tau_of_res Li.num_pos Li.a_pos Li.resX
  have htYi := tau_of_res Li.num_pos Li.b_pos Li.resY
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP Q hQ
    obtain ⟨x, hx, f, hf, rfl⟩ := mem_prodFam.1 hP
    obtain ⟨y, hy, g, hg, rfl⟩ := mem_prodFam.1 hQ
    exact prod_inter_card x y f g (Lo.orth x hx y hy) (fun v hv =>
      Li.orth _ (hf v (mem_inter.1 hv).1) _ (hg v (mem_inter.1 hv).2))
  · intro P hP
    obtain ⟨x, hx, f, hf, rfl⟩ := mem_prodFam.1 hP
    exact prod_card x f a c (Lo.hX x hx) (fun v hv => Li.hX _ (hf v hv))
  · intro P hP
    obtain ⟨y, hy, g, hg, rfl⟩ := mem_prodFam.1 hP
    exact prod_card y g b d (Lo.hY y hy) (fun v hv => Li.hY _ (hg v hv))
  · intro T
    have := prod_res Xo Xi a b c d no dO ni di Lo.resX Li.resX
      (Lo.den_le.trans (Nat.le_mul_of_pos_right _ Lo.a_pos)) Li.num_pos Li.a_pos T
    calc ni * no * (a * c) * (b * d - T.card) = ni * no * (a * c) * (b * d - T.card) := rfl
      _ ≤ _ := this
  · intro T
    have := prod_res Yo Yi b a d c no dO ni di Lo.resY Li.resY
      (Lo.den_le.trans (Nat.le_mul_of_pos_right _ Lo.b_pos)) Li.num_pos Li.b_pos T
    calc ni * no * (b * d) * (a * c - T.card) = ni * no * (b * d) * (a * c - T.card) := rfl
      _ ≤ _ := this
  · intro H T hH hHc hT hTc
    exact prod_cross Xo Yo Xi Yi a b c d Li.a_pos Li.b_pos htXo htYo htXi htYi Lo.cross Li.cross H T hH hHc hT hTc
  · obtain ⟨x, hx⟩ := Lo.neX
    obtain ⟨z, hz⟩ := Li.neX
    exact ⟨prod x (fun _ => z), mem_prodFam.2 ⟨x, hx, _, fun _ _ => hz, rfl⟩⟩
  · obtain ⟨x, hx⟩ := Lo.neY
    obtain ⟨z, hz⟩ := Li.neY
    exact ⟨prod x (fun _ => z), mem_prodFam.2 ⟨x, hx, _, fun _ _ => hz, rfl⟩⟩
  · exact Nat.mul_pos Li.num_pos Lo.num_pos
  · exact Nat.mul_pos Li.den_pos Lo.den_pos
  · exact Nat.mul_le_mul Li.den_le Lo.den_le
  · exact Nat.mul_pos Lo.a_pos Li.a_pos
  · exact Nat.mul_pos Lo.b_pos Li.b_pos

end GLLoom

namespace GLLoom

theorem iterate {C : Type} [Fintype C] [DecidableEq C] {X0 Y0 : Finset (Finset C)}
    {a b num den : ℕ} (L : IsLoom X0 Y0 a b num den) :
    ∀ n : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (X Y : Finset (Finset V)),
      IsLoom X Y (a ^ (n + 1)) (b ^ (n + 1)) (num ^ (n + 1)) (den ^ (n + 1)) := by
  intro n
  induction n with
  | zero => exact ⟨C, inferInstance, inferInstance, X0, Y0, by simpa using L⟩
  | succ n ih =>
    obtain ⟨V, hF, hD, X, Y, LV⟩ := ih
    refine ⟨V × C, inferInstance, inferInstance, prodFam X X0, prodFam Y Y0, ?_⟩
    have := prod_loom LV L
    rw [pow_succ a (n + 1), pow_succ b (n + 1), pow_succ num (n + 1), pow_succ den (n + 1),
      mul_comm (num ^ (n + 1)), mul_comm (den ^ (n + 1))]
    exact this

end GLLoom

namespace GLBlock

open Finset GLLoom

variable {V : Type} [Fintype V] [DecidableEq V] {B : ℕ}

def Xb (B : ℕ) (X : Finset (Finset V)) : Finset (Finset (V × Fin B)) :=
  X.image (fun x => x ×ˢ (univ : Finset (Fin B)))

def graph (y : Finset V) (g : V → Fin B) : Finset (V × Fin B) := y.image (fun v => (v, g v))

open Classical in
noncomputable def Yb (B : ℕ) (Y : Finset (Finset V)) : Finset (Finset (V × Fin B)) :=
  (Y ×ˢ (univ : Finset (V → Fin B))).image (fun p => graph p.1 p.2)

theorem mem_Xb {X : Finset (Finset V)} {P : Finset (V × Fin B)} :
    P ∈ Xb B X ↔ ∃ x ∈ X, x ×ˢ (univ : Finset (Fin B)) = P := by
  simp [Xb]

theorem mem_Yb {Y : Finset (Finset V)} {P : Finset (V × Fin B)} :
    P ∈ Yb B Y ↔ ∃ y ∈ Y, ∃ g : V → Fin B, graph y g = P := by
  classical
  simp only [Yb, mem_image, mem_product, mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨y, g, hy, rfl⟩; exact ⟨y, hy, g, rfl⟩
  · rintro ⟨y, hy, g, rfl⟩; exact ⟨y, g, hy, rfl⟩

theorem mem_graph {y : Finset V} {g : V → Fin B} {p : V × Fin B} :
    p ∈ graph y g ↔ p.1 ∈ y ∧ g p.1 = p.2 := by
  unfold graph
  simp only [mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨hv, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, by rw [h2]⟩

theorem card_graph (y : Finset V) (g : V → Fin B) : (graph y g).card = y.card :=
  card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)

theorem disj_block_iff (x : Finset V) (H : Finset (V × Fin B)) :
    Disjoint (x ×ˢ (univ : Finset (Fin B))) H ↔ Disjoint x (H.image Prod.fst) := by
  constructor
  · intro h; rw [Finset.disjoint_left]; intro v hv hvH
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hvH
    exact Finset.disjoint_left.1 h (mem_product.2 ⟨hv, mem_univ _⟩) hp
  · intro h; rw [Finset.disjoint_left]; intro p hp hpH
    exact Finset.disjoint_left.1 h (mem_product.1 hp).1 (mem_image.2 ⟨p, hpH, rfl⟩)

theorem resid_Xb (X : Finset (Finset V)) (H : Finset (V × Fin B)) :
    GLMain.resid (Xb B X) H = GLMain.resid X (H.image Prod.fst) ×ˢ (univ : Finset (Fin B)) := by
  ext ⟨v, i⟩
  simp only [GLMain.mem_resid, mem_product, mem_univ, and_true, mem_Xb]
  constructor
  · rintro ⟨P, ⟨x, hx, rfl⟩, hd, hv⟩
    exact ⟨x, hx, (disj_block_iff x H).1 hd, (mem_product.1 hv).1⟩
  · rintro ⟨x, hx, hd, hv⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (disj_block_iff x H).2 hd, mem_product.2 ⟨hv, mem_univ _⟩⟩

end GLBlock

namespace GLBlock

open Finset GLLoom

variable {V : Type} [Fintype V] [DecidableEq V] {B : ℕ}

theorem res10 {F : Finset (Finset V)} {a b num den : ℕ} (hden : 0 < den) (h10 : 10 * den ≤ num)
    (hres : ∀ T : Finset V, num * a * (b - T.card) ≤ den * (GLMain.resid F T).card)
    (T : Finset V) : 10 * a * (b - T.card) ≤ (GLMain.resid F T).card := by
  have h1 := hres T
  have h2 : den * (10 * a * (b - T.card)) ≤ num * a * (b - T.card) := by
    calc den * (10 * a * (b - T.card)) = (10 * den) * (a * (b - T.card)) := by ring
      _ ≤ num * (a * (b - T.card)) := Nat.mul_le_mul_right _ h10
      _ = num * a * (b - T.card) := by ring
  exact Nat.le_of_mul_le_mul_left (h2.trans h1) hden

theorem hX_card {X : Finset (Finset V)} {a : ℕ} (hX : ∀ x ∈ X, x.card = a) :
    ∀ P ∈ Xb B X, P.card = a * B := by
  intro P hP
  obtain ⟨x, hx, rfl⟩ := mem_Xb.1 hP
  rw [card_product, hX x hx, card_univ, Fintype.card_fin]

theorem hY_card {Y : Finset (Finset V)} {b : ℕ} (hY : ∀ y ∈ Y, y.card = b) :
    ∀ P ∈ Yb B Y, P.card = b := by
  intro P hP
  obtain ⟨y, hy, g, rfl⟩ := mem_Yb.1 hP
  rw [card_graph, hY y hy]

theorem hXres {X : Finset (Finset V)} {a b : ℕ}
    (hres : ∀ T : Finset V, 10 * a * (b - T.card) ≤ (GLMain.resid X T).card) (hB : 40 * b ≤ B)
    (H Z : Finset (V × Fin B)) (hH : H.card < b)
    (hZ : ∀ P ∈ Xb B X, Disjoint P H → (P ∩ Z).card ≤ 4 * b) :
    9 * (a * B) * (b - H.card) ≤ (GLMain.resid (Xb B X) H \ Z).card := by
  classical
  set H0 := H.image Prod.fst
  have hH0 : H0.card ≤ H.card := card_image_le
  set R := GLMain.resid X H0
  have hR := hres H0
  rw [resid_Xb]

  have hblock : ∀ v ∈ R, B - 4 * b ≤ (({v} ×ˢ (univ : Finset (Fin B))) \ Z).card := by
    intro v hv
    obtain ⟨x, hx, hd, hvx⟩ := GLMain.mem_resid.1 hv
    have hZx := hZ _ (mem_Xb.2 ⟨x, hx, rfl⟩) ((disj_block_iff x H).2 hd)
    have hsub : ({v} ×ˢ (univ : Finset (Fin B))) ∩ Z ⊆ (x ×ˢ univ) ∩ Z := by
      intro p hp
      rw [mem_inter, mem_product, mem_singleton] at hp
      rw [mem_inter, mem_product]
      exact ⟨⟨hp.1.1 ▸ hvx, mem_univ _⟩, hp.2⟩
    have h1 := card_le_card hsub
    have h2 := card_sdiff_add_card_inter ({v} ×ˢ (univ : Finset (Fin B))) Z
    rw [card_product, card_singleton, card_univ, Fintype.card_fin, one_mul] at h2
    omega
  have heq : (R ×ˢ (univ : Finset (Fin B))) \ Z =
      R.biUnion (fun v => ({v} ×ˢ (univ : Finset (Fin B))) \ Z) := by
    ext ⟨v, i⟩
    simp only [mem_sdiff, mem_product, mem_univ, and_true, mem_biUnion, mem_singleton]
    constructor
    · rintro ⟨hv, hz⟩; exact ⟨v, hv, rfl, hz⟩
    · rintro ⟨w, hw, rfl, hz⟩; exact ⟨hw, hz⟩
  rw [heq, card_biUnion]
  · have hsum : R.card * (B - 4 * b) ≤ ∑ v ∈ R, (({v} ×ˢ (univ : Finset (Fin B))) \ Z).card := by
      calc R.card * (B - 4 * b) = ∑ _v ∈ R, (B - 4 * b) := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hblock
    refine le_trans ?_ hsum
    have hRb : 10 * a * (b - H.card) ≤ R.card := le_trans (Nat.mul_le_mul_left _ (by omega)) hR
    have h4 : 9 * B ≤ 10 * (B - 4 * b) := by omega
    calc 9 * (a * B) * (b - H.card) = a * (b - H.card) * (9 * B) := by ring
      _ ≤ a * (b - H.card) * (10 * (B - 4 * b)) := Nat.mul_le_mul_left _ h4
      _ = 10 * a * (b - H.card) * (B - 4 * b) := by ring
      _ ≤ R.card * (B - 4 * b) := Nat.mul_le_mul_right _ hRb
  · intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    simp only [mem_sdiff, mem_product, mem_singleton] at hp hq
    exact hvw (hp.1.1.symm.trans hq.1.1)

end GLBlock

namespace GLBlock

open Finset GLLoom

variable {V : Type} [Fintype V] [DecidableEq V] {B : ℕ}

theorem graph_avoid (Y : Finset (Finset V)) (T : Finset (V × Fin B)) (y : Finset V)
    (hy : ∀ u ∈ y, ∃ i, (u, i) ∉ T) (v : V) (i : Fin B) (hvi : (v, i) ∉ T) :
    ∃ g : V → Fin B, Disjoint (graph y g) T ∧ g v = i := by
  classical
  have hy' : ∀ u, ∃ i' : Fin B, u ∈ y → (u, i') ∉ T := by
    intro u
    by_cases hu : u ∈ y
    · obtain ⟨i', hi'⟩ := hy u hu; exact ⟨i', fun _ => hi'⟩
    · exact ⟨i, fun h => absurd h hu⟩
  choose g0 hg0 using hy'
  refine ⟨fun u => if u = v then i else g0 u, ?_, by simp⟩
  rw [Finset.disjoint_left]
  intro p hp hpT
  rw [mem_graph] at hp
  obtain ⟨hpy, hpg⟩ := hp
  by_cases huv : p.1 = v
  · simp only [huv, if_true] at hpg
    apply hvi; rw [← huv, hpg]; exact hpT
  · simp only [huv, if_false] at hpg
    apply hg0 p.1 hpy; rw [hpg]; exact hpT

theorem hYres {Y : Finset (Finset V)} {a b : ℕ} (hb : 1 ≤ b) (hB : 0 < B)
    (hres : ∀ T : Finset V, 10 * b * (a - T.card) ≤ (GLMain.resid Y T).card)
    (T : Finset (V × Fin B)) (hT : T.card < a * B) :
    10 * b * (a * B - T.card) ≤ (GLMain.resid (Yb B Y) T).card := by
  classical
  set T0 := univ.filter (fun v => ∀ i : Fin B, (v, i) ∈ T) with hT0
  set R := GLMain.resid Y T0
  have hR := hres T0

  have hsub : (R ×ˢ (univ : Finset (Fin B))) \ T ⊆ GLMain.resid (Yb B Y) T := by
    intro p hp
    rw [mem_sdiff, mem_product] at hp
    obtain ⟨⟨hpR, -⟩, hpT⟩ := hp
    obtain ⟨y, hy, hd, hvy⟩ := GLMain.mem_resid.1 hpR
    have hyfree : ∀ u ∈ y, ∃ i, (u, i) ∉ T := by
      intro u hu
      by_contra h
      push Not at h
      exact Finset.disjoint_left.1 hd hu (by simp [hT0, h])
    obtain ⟨g, hg, hgv⟩ := graph_avoid Y T y hyfree p.1 p.2 hpT
    exact GLMain.mem_resid.2 ⟨graph y g, mem_Yb.2 ⟨y, hy, g, rfl⟩, hg, mem_graph.2 ⟨hvy, hgv⟩⟩
  have h1 := card_le_card hsub
  have h2 := card_sdiff_add_card_inter (R ×ˢ (univ : Finset (Fin B))) T
  rw [card_product, card_univ, Fintype.card_fin] at h2

  have h3 : ((R ×ˢ (univ : Finset (Fin B))) ∩ T).card + T0.card * B ≤ T.card := by
    have hd : Disjoint ((R ×ˢ (univ : Finset (Fin B))) ∩ T) (T0 ×ˢ (univ : Finset (Fin B))) := by
      rw [Finset.disjoint_left]
      intro p hp hp0
      rw [mem_inter, mem_product] at hp
      rw [mem_product] at hp0
      obtain ⟨y, -, hd, hvy⟩ := GLMain.mem_resid.1 hp.1.1
      exact Finset.disjoint_left.1 hd hvy hp0.1
    have hs : (R ×ˢ (univ : Finset (Fin B))) ∩ T ∪ T0 ×ˢ (univ : Finset (Fin B)) ⊆ T := by
      intro p hp
      rcases mem_union.1 hp with hp | hp
      · exact (mem_inter.1 hp).2
      · rw [mem_product] at hp
        have := (mem_filter.1 hp.1).2 p.2
        exact this
    have := card_le_card hs
    rwa [card_union_of_disjoint hd, card_product, card_univ, Fintype.card_fin] at this
  set ν := T0.card
  set ρ := T.card
  have hν : ν < a := by
    by_contra h
    push Not at h
    have : a * B ≤ ν * B := Nat.mul_le_mul_right _ h
    omega

  obtain ⟨t, ht⟩ : ∃ t, a = ν + t := ⟨a - ν, by omega⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, ρ = ν * B + δ := ⟨ρ - ν * B, by omega⟩
  have e1 : a * B = ν * B + t * B := by rw [ht]; ring
  have hδP : δ ≤ t * B := by omega
  have e2 : a * B - ρ = t * B - δ := by omega
  rw [e2]
  have e3 : a - ν = t := by omega
  rw [e3] at hR
  have k1 : 10 * b * (t * B - δ) + 10 * b * δ = 10 * b * (t * B) := by
    rw [← mul_add, Nat.sub_add_cancel hδP]
  have k2 : δ ≤ 10 * b * δ := Nat.le_mul_of_pos_left δ (by omega)
  have k3 : 10 * b * (t * B) ≤ R.card * B := by
    calc 10 * b * (t * B) = 10 * b * t * B := by ring
      _ ≤ R.card * B := Nat.mul_le_mul_right _ hR
  omega

end GLBlock

namespace GLBlock

open Finset GLLoom

variable {V : Type} [Fintype V] [DecidableEq V] {B : ℕ}

theorem hcross {X Y : Finset (Finset V)} {a b : ℕ} (hB : 0 < B)
    (htX : ∀ T, covers X T → b ≤ T.card) (htY : ∀ T, covers Y T → a ≤ T.card)
    (hc : ∀ H T : Finset V, covers X H → H.card ≤ b → covers Y T → T.card ≤ a →
      (H ∩ T).card ≤ 1)
    (H T : Finset (V × Fin B)) (hH : ∀ P ∈ Xb B X, (P ∩ H).Nonempty) (hHc : H.card = b)
    (hT : ∀ P ∈ Yb B Y, (P ∩ T).Nonempty) (hTc : T.card = a * B) : (H ∩ T).card ≤ 1 := by
  classical
  set H0 := H.image Prod.fst
  have hH0 : covers X H0 := by
    intro x hx
    obtain ⟨p, hp⟩ := hH _ (mem_Xb.2 ⟨x, hx, rfl⟩)
    rw [mem_inter, mem_product] at hp
    exact ⟨p.1, mem_inter.2 ⟨hp.1.1, mem_image.2 ⟨p, hp.2, rfl⟩⟩⟩
  have hH0c : H0.card = H.card := by
    have h1 := htX _ hH0
    have h2 : H0.card ≤ H.card := card_image_le
    omega
  have hinj : Set.InjOn Prod.fst (H : Set (V × Fin B)) := card_image_iff.1 hH0c
  set T0 := univ.filter (fun v => ∀ i : Fin B, (v, i) ∈ T) with hT0
  have hT0 : covers Y T0 := by
    intro y hy
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hyfree : ∀ u ∈ y, ∃ i, (u, i) ∉ T := by
      intro u hu
      by_contra h
      push Not at h
      have : u ∈ y ∩ T0 := mem_inter.2 ⟨hu, by simp [hT0, h]⟩
      rw [hne] at this; simp at this

    by_cases hyne : y.Nonempty
    · obtain ⟨v, hv⟩ := hyne
      obtain ⟨i, hi⟩ := hyfree v hv
      obtain ⟨g, hg, -⟩ := graph_avoid Y T y hyfree v i hi
      obtain ⟨p, hp⟩ := hT _ (mem_Yb.2 ⟨y, hy, g, rfl⟩)
      exact Finset.disjoint_left.1 hg (mem_inter.1 hp).1 (mem_inter.1 hp).2
    · rw [not_nonempty_iff_eq_empty] at hyne
      obtain ⟨p, hp⟩ := hT _ (mem_Yb.2 ⟨y, hy, fun _ => ⟨0, hB⟩, rfl⟩)
      rw [mem_inter, mem_graph, hyne] at hp
      simp at hp
  have hT0a := htY _ hT0
  have hsubT : T0 ×ˢ (univ : Finset (Fin B)) ⊆ T := by
    intro p hp
    rw [mem_product] at hp
    exact (mem_filter.1 hp.1).2 p.2
  have hcardT := card_le_card hsubT
  rw [card_product, card_univ, Fintype.card_fin] at hcardT
  have hT0c : T0.card ≤ a := by
    by_contra h
    push Not at h
    have : (a + 1) * B ≤ T0.card * B := Nat.mul_le_mul_right _ h
    nlinarith
  have hTeq : T = T0 ×ˢ (univ : Finset (Fin B)) := by
    symm
    apply eq_of_subset_of_card_le hsubT
    rw [card_product, card_univ, Fintype.card_fin, hTc]
    exact Nat.mul_le_mul_right _ hT0a
  have hbase := hc H0 T0 hH0 (by omega) hT0 hT0c
  calc (H ∩ T).card = ((H ∩ T).image Prod.fst).card := by
        rw [card_image_of_injOn (hinj.mono (by intro p hp; exact (mem_inter.1 hp).1))]
    _ ≤ (H0 ∩ T0).card := by
        apply card_le_card
        intro v hv
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
        rw [mem_inter] at hp ⊢
        refine ⟨mem_image.2 ⟨p, hp.1, rfl⟩, ?_⟩
        have := hp.2
        rw [hTeq, mem_product] at this
        exact this.1
    _ ≤ 1 := hbase

theorem horth {X Y : Finset (Finset V)} (hO : ∀ x ∈ X, ∀ y ∈ Y, (x ∩ y).card = 1) :
    ∀ P ∈ Xb B X, ∀ Q ∈ Yb B Y, (P ∩ Q).Nonempty := by
  intro P hP Q hQ
  obtain ⟨x, hx, rfl⟩ := mem_Xb.1 hP
  obtain ⟨y, hy, g, rfl⟩ := mem_Yb.1 hQ
  obtain ⟨v, hv⟩ := card_pos.1 (show 0 < (x ∩ y).card by rw [hO x hx y hy]; norm_num)
  refine ⟨(v, g v), mem_inter.2 ⟨mem_product.2 ⟨(mem_inter.1 hv).1, mem_univ _⟩, ?_⟩⟩
  exact mem_graph.2 ⟨(mem_inter.1 hv).2, rfl⟩

end GLBlock

namespace GLFinal

open Finset GLLoom GLBlock

theorem not_goal_of_loom {V : Type} [Fintype V] [DecidableEq V] {X Y : Finset (Finset V)}
    {a b num den : ℕ} (L : IsLoom X Y a b num den) (h10 : 10 * den ≤ num) (hba : b ≤ a) :
    ¬ Boundless.Problems.Curated.GyarfasLehelBipartiteCover.Goal := by
  classical
  set B := 100 * b with hBdef
  set r := a * B with hrdef
  set s := b with hsdef
  set M := 100 * r * r with hMdef
  have hb1 : 1 ≤ b := L.b_pos
  have ha1 : 1 ≤ a := L.a_pos
  have hB : 0 < B := by omega
  have hB40 : 40 * b ≤ B := by omega
  have hr1 : 1 ≤ r := Nat.mul_pos L.a_pos hB
  have hM1 : 1 ≤ M := by rw [hMdef]; exact Nat.mul_pos (Nat.mul_pos (by norm_num) hr1) hr1
  have hrs : 100 * s * s ≤ r := by
    rw [hrdef, hBdef]
    calc 100 * b * b = b * (100 * b) := by ring
      _ ≤ a * (100 * b) := Nat.mul_le_mul_right _ hba
  have htX := tau_of_res L.num_pos L.a_pos L.resX
  have htY := tau_of_res L.num_pos L.b_pos L.resY
  have hresX := res10 L.den_pos h10 L.resX
  have hresY := res10 L.den_pos h10 L.resY
  have hcov := GLMain.board_cover (V := V × Fin B) (r := r) (s := s) (M := M) (Xb B X) (Yb B Y)
    (hX_card L.hX) (hY_card L.hY)
    (fun H Z hH hZ => GLBlock.hXres hresX hB40 H Z hH hZ)
    (fun T hT => GLBlock.hYres hb1 hB hresY T hT)
    (fun H T hH hHc hT hTc => GLBlock.hcross hB htX htY L.cross H T hH hHc hT hTc)
    hb1 hrs le_rfl
  have : Nonempty (GLBoard.LeftWord (Xb B X) r M) := by
    obtain ⟨x, hx⟩ := L.neX
    have hxm : x ×ˢ (univ : Finset (Fin B)) ∈ Xb B X := mem_Xb.2 ⟨x, hx, rfl⟩
    have hc : Fintype.card (x ×ˢ (univ : Finset (Fin B))) = r := by
      rw [Fintype.card_coe]; exact hX_card L.hX _ hxm
    exact ⟨⟨⟨_, hxm⟩, Fintype.equivFinOfCardEq hc, fun _ => ⟨0, hM1⟩⟩⟩
  have : Nonempty (GLBoard.RightWord (Yb B Y) r s M) := by
    obtain ⟨y, hy⟩ := L.neY
    have hym : graph y (fun _ => (⟨0, hB⟩ : Fin B)) ∈ Yb B Y := mem_Yb.2 ⟨y, hy, _, rfl⟩
    have hc : Fintype.card ((graph y (fun _ => (⟨0, hB⟩ : Fin B))) × Fin M) = s * M := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hY_card L.hY _ hym]
    exact ⟨⟨⟨_, hym⟩, fun _ => Fintype.equivFinOfCardEq hc⟩⟩
  have hk : 6 ≤ r * (s * M) := by
    have h1 : 100 ≤ M := by
      rw [hMdef]; nlinarith
    have h2 : M ≤ s * M := Nat.le_mul_of_pos_left M hb1
    have h3 : s * M ≤ r * (s * M) := Nat.le_mul_of_pos_left _ hr1
    omega
  exact GLBoard.not_goal_of_board (Xb B X) (Yb B Y) r s M hk (horth L.orth)
    (fun S hL hR => hcov S hL hR)

theorem not_goal_of_seed
    (h : ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (X Y : Finset (Finset C)),
      IsLoom X Y 11 8 91 88) :
    ¬ Boundless.Problems.Curated.GyarfasLehelBipartiteCover.Goal := by
  obtain ⟨C, hF, hD, X, Y, L⟩ := h
  obtain ⟨V, hFV, hDV, X', Y', L'⟩ := iterate L 99
  exact not_goal_of_loom L' (by norm_num) (Nat.pow_le_pow_left (by norm_num) _)

end GLFinal

namespace GLSeed7

open Finset

abbrev Cell := (Fin 7 × Fin 7 × Fin 3) ⊕ (Fin 7 × Fin 2 × Fin 2)

def ea : Fin 21 → Fin 7 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5]
def eb : Fin 21 → Fin 7 := ![1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 3, 4, 5, 6, 4, 5, 6, 5, 6, 6]

def pm1 : Fin 7 → Fin 15 → Fin 21 := ![![6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10], ![1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5], ![0, 0, 0, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5], ![0, 0, 0, 1, 1, 1, 3, 3, 3, 4, 4, 4, 5, 5, 5], ![0, 0, 0, 1, 1, 1, 2, 2, 2, 4, 4, 4, 5, 5, 5], ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 5, 5, 5], ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4]]
def pm2 : Fin 7 → Fin 15 → Fin 21 := ![![15, 16, 17, 12, 13, 14, 11, 13, 14, 11, 12, 14, 11, 12, 13], ![15, 16, 17, 12, 13, 14, 11, 13, 14, 11, 12, 14, 11, 12, 13], ![15, 16, 17, 8, 9, 10, 7, 9, 10, 7, 8, 10, 7, 8, 9], ![12, 13, 14, 8, 9, 10, 6, 9, 10, 6, 8, 10, 6, 8, 9], ![11, 13, 14, 7, 9, 10, 6, 9, 10, 6, 7, 10, 6, 7, 9], ![11, 12, 14, 7, 8, 10, 6, 8, 10, 6, 7, 10, 6, 7, 8], ![11, 12, 13, 7, 8, 9, 6, 8, 9, 6, 7, 9, 6, 7, 8]]
def pm3 : Fin 7 → Fin 15 → Fin 21 := ![![20, 19, 18, 20, 19, 18, 20, 17, 16, 19, 17, 15, 18, 16, 15], ![20, 19, 18, 20, 19, 18, 20, 17, 16, 19, 17, 15, 18, 16, 15], ![20, 19, 18, 20, 19, 18, 20, 17, 16, 19, 17, 15, 18, 16, 15], ![20, 19, 18, 20, 19, 18, 20, 14, 13, 19, 14, 12, 18, 13, 12], ![20, 17, 16, 20, 17, 16, 20, 14, 13, 17, 14, 11, 16, 13, 11], ![19, 17, 15, 19, 17, 15, 19, 14, 12, 17, 14, 11, 15, 12, 11], ![18, 16, 15, 18, 16, 15, 18, 13, 12, 16, 13, 11, 15, 12, 11]]

def pmE (p : Fin 7) (i : Fin 15) : Fin 3 → Fin 21 := ![pm1 p i, pm2 p i, pm3 p i]

def ecells (f : Fin 21) : Finset Cell :=
  univ.image (fun k : Fin 3 => (.inl (ea f, eb f, k) : Cell))

def pcells (p : Fin 7) (t : Fin 2) : Finset Cell :=
  univ.image (fun k : Fin 2 => (.inr (p, t, k) : Cell))

def Xset (x : Fin 7 × Fin 15 × Fin 2) : Finset Cell :=
  ecells (pmE x.1 x.2.1 0) ∪ ecells (pmE x.1 x.2.1 1) ∪ ecells (pmE x.1 x.2.1 2) ∪ pcells x.1 x.2.2

def memY (q : Fin 7) (c : Fin 7 → Fin 3) (d : Fin 2 → Fin 2) : Cell → Prop
  | .inl (a, b, k) => a < b ∧ ((a = q ∧ k = c b) ∨ (b = q ∧ k = c a))
  | .inr (a, s, k) => a = q ∧ k = d s

instance (q : Fin 7) (c : Fin 7 → Fin 3) (d : Fin 2 → Fin 2) (z : Cell) : Decidable (memY q c d z) := by
  rcases z with ⟨a, b, k⟩ | ⟨a, s, k⟩ <;> unfold memY <;> infer_instance

def Yset (y : Fin 7 × (Fin 7 → Fin 3) × (Fin 2 → Fin 2)) : Finset Cell :=
  univ.filter (memY y.1 y.2.1 y.2.2)

def SX : Finset (Finset Cell) := univ.image Xset
def SY : Finset (Finset Cell) := univ.image Yset

theorem e_lt : ∀ f : Fin 21, ea f < eb f := by decide
theorem e_inj : ∀ f g : Fin 21, ea f = ea g → eb f = eb g → f = g := by decide
theorem pm_inj : ∀ p : Fin 7, ∀ i : Fin 15, ∀ k l : Fin 3, pmE p i k = pmE p i l → k = l := by
  decide +kernel

def at_ (p : Fin 7) (i : Fin 15) (q : Fin 7) : Fin 3 :=
  if ea (pm1 p i) = q ∨ eb (pm1 p i) = q then 0 else if ea (pm2 p i) = q ∨ eb (pm2 p i) = q then 1 else 2
theorem pm_cover : ∀ p : Fin 7, ∀ i : Fin 15, ∀ q : Fin 7, ∀ k : Fin 3,
    (ea (pmE p i k) = q ∨ eb (pmE p i k) = q) ↔ (q ≠ p ∧ k = at_ p i q) := by
  decide +kernel

theorem mem_ecells {f : Fin 21} {z : Cell} : z ∈ ecells f ↔ ∃ k, z = .inl (ea f, eb f, k) := by
  simp [ecells, eq_comm]

theorem mem_pcells {p : Fin 7} {t : Fin 2} {z : Cell} : z ∈ pcells p t ↔ ∃ k, z = .inr (p, t, k) := by
  simp [pcells, eq_comm]

theorem ecells_card (f : Fin 21) : (ecells f).card = 3 := by
  rw [ecells, card_image_of_injective _ (by intro x y h; simpa using h)]; simp

theorem pcells_card (p : Fin 7) (t : Fin 2) : (pcells p t).card = 2 := by
  rw [pcells, card_image_of_injective _ (by intro x y h; simpa using h)]; simp

theorem ecells_disj {f g : Fin 21} (h : f ≠ g) : Disjoint (ecells f) (ecells g) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨k, rfl⟩ := mem_ecells.1 hz
  obtain ⟨k', hk⟩ := mem_ecells.1 hz'
  simp only [Sum.inl.injEq, Prod.mk.injEq] at hk
  exact h (e_inj f g hk.1 hk.2.1)

theorem ep_disj (f : Fin 21) (p : Fin 7) (t : Fin 2) : Disjoint (ecells f) (pcells p t) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨k, rfl⟩ := mem_ecells.1 hz
  obtain ⟨k', hk⟩ := mem_pcells.1 hz'
  cases hk

theorem Xset_card (x : Fin 7 × Fin 15 × Fin 2) : (Xset x).card = 11 := by
  obtain ⟨p, i, t⟩ := x
  have h01 : pmE p i 0 ≠ pmE p i 1 := fun h => absurd (pm_inj p i 0 1 h) (by decide)
  have h02 : pmE p i 0 ≠ pmE p i 2 := fun h => absurd (pm_inj p i 0 2 h) (by decide)
  have h12 : pmE p i 1 ≠ pmE p i 2 := fun h => absurd (pm_inj p i 1 2 h) (by decide)
  unfold Xset
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · simp only [ecells_card, pcells_card]
  · exact ecells_disj h01
  · exact Finset.disjoint_union_left.2 ⟨ecells_disj h02, ecells_disj h12⟩
  · exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨ep_disj _ _ _, ep_disj _ _ _⟩,
      ep_disj _ _ _⟩

theorem mem_Xset {p : Fin 7} {i : Fin 15} {t : Fin 2} {z : Cell} :
    z ∈ Xset (p, i, t) ↔ (∃ k : Fin 3, ∃ k', z = .inl (ea (pmE p i k), eb (pmE p i k), k')) ∨
      ∃ k', z = .inr (p, t, k') := by
  unfold Xset
  simp only [mem_union, mem_ecells, mem_pcells]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl ⟨0, h⟩
    · exact Or.inl ⟨1, h⟩
    · exact Or.inl ⟨2, h⟩
    · exact Or.inr h
  · rintro (⟨k, h⟩ | h)
    · fin_cases k
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem orth (x : Fin 7 × Fin 15 × Fin 2) (y : Fin 7 × (Fin 7 → Fin 3) × (Fin 2 → Fin 2)) :
    (Xset x ∩ Yset y).card = 1 := by
  obtain ⟨p, i, t⟩ := x
  obtain ⟨q, c, d⟩ := y
  rw [card_eq_one]
  by_cases hqp : q = p
  · subst hqp
    refine ⟨.inr (q, t, d t), ?_⟩
    ext z
    simp only [mem_inter, mem_Xset, Yset, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨k, k', rfl⟩ | ⟨k', rfl⟩, hY⟩
      · obtain ⟨-, ⟨ha, -⟩ | ⟨hb, -⟩⟩ := hY
        · exact absurd ((pm_cover q i q k).1 (Or.inl ha)).1 (by simp)
        · exact absurd ((pm_cover q i q k).1 (Or.inr hb)).1 (by simp)
      · obtain ⟨-, rfl⟩ := hY; rfl
    · rintro rfl
      exact ⟨Or.inr ⟨_, rfl⟩, rfl, rfl⟩
  · set k0 := at_ p i q
    have hk0 := (pm_cover p i q k0).2 ⟨hqp, rfl⟩
    set f := pmE p i k0
    refine ⟨.inl (ea f, eb f, if ea f = q then c (eb f) else c (ea f)), ?_⟩
    ext z
    simp only [mem_inter, mem_Xset, Yset, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨k, k', rfl⟩ | ⟨k', rfl⟩, hY⟩
      · obtain ⟨hlt, ⟨ha, hk⟩ | ⟨hb, hk⟩⟩ := hY
        · have := ((pm_cover p i q k).1 (Or.inl ha)).2
          subst this
          simp [ha, hk, f, k0]
        · have := ((pm_cover p i q k).1 (Or.inr hb)).2
          subst this
          have hne : ea (pmE p i (at_ p i q)) ≠ q := by
            intro h; have := e_lt (pmE p i (at_ p i q)); rw [h, hb] at this; exact lt_irrefl _ this
          simp [hb, hk, hne, f, k0]
      · obtain ⟨h1, -⟩ := hY; exact absurd h1.symm hqp
    · rintro rfl
      refine ⟨Or.inl ⟨k0, _, rfl⟩, e_lt f, ?_⟩
      rcases hk0 with h | h
      · left; exact ⟨h, by simp [h]⟩
      · right
        have hne : ea f ≠ q := by
          intro h'; have := e_lt f; rw [h', h] at this; exact lt_irrefl _ this
        exact ⟨h, by simp [hne]⟩

end GLSeed7

namespace GLSeed7Y

open GLSeed7

open Classical in
noncomputable def U (W : Finset Cell) : Finset Cell :=
  Finset.univ.filter (fun z => ∃ q c d, memY q c d z ∧ ∀ z', memY q c d z' → z' ∉ W)

abbrev Tile := (Fin 7 × Fin 7) ⊕ (Fin 7 × Fin 2)

def tileOf : Cell → Tile
  | .inl (a, b, _) => .inl (a, b)
  | .inr (p, s, _) => .inr (p, s)

def cells (T : Tile) : Finset Cell := Finset.univ.filter (fun z => tileOf z = T)

def pts : Tile → Finset (Fin 7)
  | .inl (a, b) => {a, b}
  | .inr (q, _) => {q}

def valid : Tile → Prop
  | .inl (a, b) => a < b
  | .inr _ => True

instance (T : Tile) : Decidable (valid T) := by
  rcases T with ⟨a, b⟩ | ⟨q, s⟩ <;> unfold valid <;> infer_instance

def dead (W : Finset Cell) (q : Fin 7) : Prop := ∃ T, valid T ∧ q ∈ pts T ∧ cells T ⊆ W

theorem pair_free (W : Finset Cell) (q : Fin 7) (hq : ¬ dead W q) (u : Fin 7) (hu : u ≠ q) :
    ∃ k : Fin 3, (.inl (min q u, max q u, k) : Cell) ∉ W := by
  by_contra h
  push Not at h
  apply hq
  refine ⟨.inl (min q u, max q u), min_lt_max.2 (Ne.symm hu), ?_, ?_⟩
  · rcases le_total q u with h' | h'
    · simp [pts, min_eq_left h']
    · simp [pts, max_eq_left h']
  · intro z hz
    simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases z with ⟨a, b, k⟩ | ⟨p, s, k⟩
    · simp only [tileOf, Sum.inl.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact h k
    · simp [tileOf] at hz

theorem priv_free (W : Finset Cell) (q : Fin 7) (hq : ¬ dead W q) (s : Fin 2) :
    ∃ k : Fin 2, (.inr (q, s, k) : Cell) ∉ W := by
  by_contra h
  push Not at h
  apply hq
  refine ⟨.inr (q, s), trivial, by simp [pts], ?_⟩
  intro z hz
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  rcases z with ⟨a, b, k⟩ | ⟨p, s', k⟩
  · simp [tileOf] at hz
  · simp only [tileOf, Sum.inr.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact h k

theorem memU (W : Finset Cell) (q : Fin 7) (hq : ¬ dead W q) (T : Tile) (hT : valid T)
    (hqT : q ∈ pts T) (z : Cell) (hz : z ∈ cells T) (hzW : z ∉ W) : z ∈ U W := by
  classical
  simp only [cells, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  choose! c0 hc0 using pair_free W q hq
  choose d0 hd0 using priv_free W q hq
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases z with ⟨a, b, k⟩ | ⟨p, s, k⟩
  · subst hz
    have hab : a < b := hT
    have hq' : q = a ∨ q = b := by simpa [pts, tileOf] using hqT

    let u := if a = q then b else a
    refine ⟨q, Function.update c0 u k, d0, ?_, ?_⟩
    · refine ⟨hab, ?_⟩
      by_cases haq : a = q
      · left; exact ⟨haq, by simp [u, haq]⟩
      · right
        have hbq : b = q := by rcases hq' with h | h; exact absurd h.symm haq; exact h.symm
        exact ⟨hbq, by simp [u, haq]⟩
    · rintro (⟨a', b', k'⟩ | ⟨a', s', k'⟩) hm
      · obtain ⟨hab', ⟨rfl, hk⟩ | ⟨rfl, hk⟩⟩ := hm
        · by_cases hb' : b' = u
          ·
            have : k' = k := by rw [hk, hb']; simp
            subst this
            by_cases haq : a = a'
            · have hbu : b' = b := by rw [hb']; simp [u, haq]
              subst haq; subst hbu; exact hzW
            · have hbq : b = a' := by rcases hq' with h | h; exact absurd h.symm haq; exact h.symm
              have hua : u = a := by simp [u, haq]
              rw [hua] at hb'
              subst hb'; subst hbq
              exact absurd (lt_trans hab hab') (lt_irrefl _)
          · rw [hk, Function.update_of_ne hb']
            have := hc0 b' (ne_of_gt hab')
            simpa [min_eq_left hab'.le, max_eq_right hab'.le] using this
        · by_cases ha' : a' = u
          · have : k' = k := by rw [hk, ha']; simp
            subst this
            by_cases haq : a = b'
            · have hau : u = b := by simp [u, haq]
              rw [hau] at ha'
              subst ha'; subst haq
              exact absurd (lt_trans hab hab') (lt_irrefl _)
            · have hbq : b = b' := by rcases hq' with h | h; exact absurd h.symm haq; exact h.symm
              have hua : u = a := by simp [u, haq]
              rw [hua] at ha'
              subst ha'; subst hbq; exact hzW
          · rw [hk, Function.update_of_ne ha']
            have := hc0 a' (ne_of_lt hab')
            simpa [min_eq_right hab'.le, max_eq_left hab'.le] using this
      · obtain ⟨rfl, rfl⟩ := hm
        exact hd0 s'
  · subst hz
    have hpq : q = p := by simpa [pts, tileOf] using hqT
    subst hpq
    refine ⟨q, c0, Function.update d0 s k, ⟨rfl, by simp⟩, ?_⟩
    rintro (⟨a', b', k'⟩ | ⟨a', s', k'⟩) hm
    · obtain ⟨hab', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hm
      · have := hc0 b' (ne_of_gt hab')
        simpa [min_eq_left hab'.le, max_eq_right hab'.le] using this
      · have := hc0 a' (ne_of_lt hab')
        simpa [min_eq_right hab'.le, max_eq_left hab'.le] using this
    · obtain ⟨rfl, rfl⟩ := hm
      by_cases hs : s' = s
      · subst hs; simpa using hzW
      · rw [Function.update_of_ne hs]; exact hd0 s'

theorem mem_cells {T : Tile} {z : Cell} : z ∈ cells T ↔ tileOf z = T := by simp [cells]

theorem cells_disj {T T' : Tile} (h : T ≠ T') : Disjoint (cells T) (cells T') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  rw [mem_cells] at hz hz'
  exact h (hz.symm.trans hz')

theorem cells_inl (a b : Fin 7) :
    cells (.inl (a, b)) = Finset.univ.image (fun k : Fin 3 => (.inl (a, b, k) : Cell)) := by
  ext z
  rw [mem_cells, Finset.mem_image]
  rcases z with ⟨a', b', k⟩ | ⟨p, s, k⟩
  · simp only [tileOf, Sum.inl.injEq, Prod.mk.injEq, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨k, rfl, rfl, rfl⟩
    · rintro ⟨k', rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · simp [tileOf]

theorem cells_inr (q : Fin 7) (s : Fin 2) :
    cells (.inr (q, s)) = Finset.univ.image (fun k : Fin 2 => (.inr (q, s, k) : Cell)) := by
  ext z
  rw [mem_cells, Finset.mem_image]
  rcases z with ⟨a', b', k⟩ | ⟨p, s', k⟩
  · simp [tileOf]
  · simp only [tileOf, Sum.inr.injEq, Prod.mk.injEq, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨k, rfl, rfl, rfl⟩
    · rintro ⟨k', rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem card_inl (a b : Fin 7) : (cells (.inl (a, b))).card = 3 := by
  rw [cells_inl, Finset.card_image_of_injective _ (by intro x y h; simpa using h)]; simp

theorem card_inr (q : Fin 7) (s : Fin 2) : (cells (.inr (q, s))).card = 2 := by
  rw [cells_inr, Finset.card_image_of_injective _ (by intro x y h; simpa using h)]; simp

theorem card_inl' (p : Fin 7 × Fin 7) : (cells (.inl p)).card = 3 := by
  obtain ⟨a, b⟩ := p; exact card_inl a b

theorem card_inr' (p : Fin 7 × Fin 2) : (cells (.inr p)).card = 2 := by
  obtain ⟨a, b⟩ := p; exact card_inr a b

theorem card_eq_pts (T : Tile) (hT : valid T) : (cells T).card = (pts T).card + 1 := by
  rcases T with ⟨a, b⟩ | ⟨q, s⟩
  · have hab : a ≠ b := ne_of_lt hT
    rw [card_inl]; simp [pts, Finset.card_pair hab]
  · rw [card_inr]; simp [pts]

theorem pts_le_two (T : Tile) : (pts T).card ≤ 2 := by
  rcases T with ⟨a, b⟩ | ⟨q, s⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp [pts]

theorem pairs_in_le (D : Finset (Fin 7)) :
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
      (fun p => p.1 < p.2 ∧ p.1 ∈ D ∧ p.2 ∈ D)).card ≤ D.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun p => ({p.1, p.2} : Finset (Fin 7))) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt hp.1)⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hp.2.1
    · rw [Finset.mem_singleton.1 hx]; exact hp.2.2
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hp'
    simp only at h
    have ha : a ∈ ({a', b'} : Finset (Fin 7)) := h ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({a', b'} : Finset (Fin 7)) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have h1 := hp.1; have h2 := hp'.1
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd h1 (lt_irrefl _)
    · rfl
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (lt_irrefl _)

theorem all_pairs : ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => p.1 < p.2)).card = 21 := by
  decide

theorem residualY (W : Finset Cell) : 91 * (11 - W.card) ≤ 11 * (U W).card := by
  classical
  set D := Finset.univ.filter (fun q => dead W q) with hDdef
  have hmemD : ∀ q, q ∈ D ↔ dead W q := by intro q; simp [hDdef]
  set I := Finset.univ.filter (fun T : Tile => valid T ∧ ∃ q ∈ pts T, ¬ dead W q) with hIdef
  set A := I.biUnion cells with hAdef
  have hAU : A \ W ⊆ U W := by
    intro z hz
    rw [Finset.mem_sdiff] at hz
    obtain ⟨T, hT, hzT⟩ := Finset.mem_biUnion.1 hz.1
    simp only [hIdef, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    obtain ⟨hv, q, hq, hnd⟩ := hT
    exact memU W q hnd T hv hq z hzT hz.2
  have hsplitA := Finset.card_sdiff_add_card_inter A W
  have hAsum : A.card = ∑ T ∈ I, (cells T).card :=
    Finset.card_biUnion (fun T _ T' _ h => cells_disj h)
  have hF : ∀ q ∈ D, ∃ T, valid T ∧ q ∈ pts T ∧ cells T ⊆ W := by
    intro q hq; exact (hmemD q).1 hq
  choose! F hFv hFq hFW using hF
  set Fam := D.image F with hFam
  have hFamI : Disjoint (Fam.biUnion cells) A := by
    rw [Finset.disjoint_left]
    intro z hz hzA
    obtain ⟨T, hT, hzT⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨T', hT', hzT'⟩ := Finset.mem_biUnion.1 hzA
    have hTT' : T = T' := by rw [mem_cells] at hzT hzT'; exact hzT.symm.trans hzT'
    subst hTT'
    obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.1 hT
    simp only [hIdef, Finset.mem_filter, Finset.mem_univ, true_and] at hT'
    obtain ⟨-, r, hr, hnd⟩ := hT'
    exact hnd ⟨F q, hFv q hqD, hr, hFW q hqD⟩
  have hWbig : (Fam.biUnion cells).card + (A ∩ W).card ≤ W.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_right Finset.inter_subset_left hFamI)]
    apply Finset.card_le_card
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨T, hT, hzT⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨q, hqD, rfl⟩ := Finset.mem_image.1 hT
      exact hFW q hqD hzT
    · exact (Finset.mem_inter.1 hz).2
  have hFamsum : (Fam.biUnion cells).card = ∑ T ∈ Fam, (pts T).card + 1 * Fam.card := by
    rw [Finset.card_biUnion (fun T _ T' _ h => cells_disj h)]
    rw [Finset.sum_congr rfl (fun T hT => card_eq_pts T (by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hT; exact hFv q hq))]
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcov : D.card ≤ ∑ T ∈ Fam, (pts T).card := by
    calc D.card ≤ (Fam.biUnion pts).card := Finset.card_le_card (by
          intro q hq
          exact Finset.mem_biUnion.2 ⟨F q, Finset.mem_image_of_mem F hq, hFq q hq⟩)
      _ ≤ _ := Finset.card_biUnion_le
  have h2 : ∑ T ∈ Fam, (pts T).card ≤ 2 * Fam.card := by
    calc _ ≤ ∑ _T ∈ Fam, 2 := Finset.sum_le_sum (fun T _ => pts_le_two T)
      _ = 2 * Fam.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

  set P := ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => p.1 < p.2)).filter
    (fun p => ¬ (p.1 ∈ D ∧ p.2 ∈ D)) with hP
  set R := (Finset.univ.filter (fun q => q ∉ D)) ×ˢ (Finset.univ : Finset (Fin 2)) with hR
  have hsub : P.disjSum R ⊆ I := by
    intro T hT
    rw [Finset.mem_disjSum] at hT
    simp only [hIdef, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hT with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨hp.1, ?_⟩
      by_cases h1 : p.1 ∈ D
      · have h2' : p.2 ∉ D := fun h => hp.2 ⟨h1, h⟩
        exact ⟨p.2, by simp [pts], fun hd => h2' ((hmemD _).2 hd)⟩
      · exact ⟨p.1, by simp [pts], fun hd => h1 ((hmemD _).2 hd)⟩
    · simp only [hR, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        and_true] at hp
      exact ⟨trivial, p.1, by simp [pts], fun hd => hp ((hmemD _).2 hd)⟩
  have hSI : 3 * P.card + 2 * R.card ≤ ∑ T ∈ I, (cells T).card := by
    calc 3 * P.card + 2 * R.card = ∑ T ∈ P.disjSum R, (cells T).card := by
          rw [Finset.sum_disjSum, Finset.sum_const_nat (m := 3) (fun p _ => card_inl' p),
            Finset.sum_const_nat (m := 2) (fun p _ => card_inr' p), mul_comm 3, mul_comm 2]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hRc : R.card = (7 - D.card) * 2 := by
    rw [hR, Finset.card_product]
    have : (Finset.univ.filter (fun q => q ∉ D)) = Dᶜ := by ext q; simp
    rw [this, Finset.card_compl]; simp
  have hPc : 21 ≤ P.card + D.card.choose 2 := by
    have hall := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => p.1 < p.2))
      (fun p => p.1 ∈ D ∧ p.2 ∈ D)
    rw [all_pairs] at hall
    have e : ((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => p.1 < p.2)).filter
        (fun p => ¬ (p.1 ∈ D ∧ p.2 ∈ D)) = P := by ext p; simp [hP]
    rw [e] at hall
    have hin : (((Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => p.1 < p.2)).filter
        (fun p => p.1 ∈ D ∧ p.2 ∈ D)).card ≤ D.card.choose 2 := by
      rw [Finset.filter_filter]; exact pairs_in_le D
    omega
  have hd7 : D.card ≤ 7 := by
    calc D.card ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_univ D
      _ = 7 := by simp
  have hUc := Finset.card_le_card hAU
  rw [Nat.choose_two_right] at hPc
  generalize D.card = d at *
  interval_cases d <;> omega

end GLSeed7Y

namespace GLSeed7

set_option linter.constructorNameAsVariable false

open Finset GLLoom

theorem Yset_card (y : Fin 7 × (Fin 7 → Fin 3) × (Fin 2 → Fin 2)) : (Yset y).card = 8 := by
  obtain ⟨q, c, d⟩ := y
  set A : Finset Cell := (univ.erase q).image (fun u => (.inl (min q u, max q u, c u) : Cell))
  set Bs : Finset Cell := univ.image (fun s : Fin 2 => (.inr (q, s, d s) : Cell))
  have hY : Yset (q, c, d) = A ∪ Bs := by
    ext z
    simp only [Yset, mem_filter, mem_univ, true_and, mem_union, A, Bs, mem_image, mem_erase]
    rcases z with ⟨a, b, k⟩ | ⟨a, s, k⟩
    · simp only [memY, reduceCtorEq, and_false, exists_false, or_false, Sum.inl.injEq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨hab, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨b, ⟨ne_of_gt hab, trivial⟩, min_eq_left hab.le, max_eq_right hab.le, rfl⟩
        · exact ⟨a, ⟨ne_of_lt hab, trivial⟩, min_eq_right hab.le, max_eq_left hab.le, rfl⟩
      · rintro ⟨u, ⟨hu, -⟩, h1, h2, h3⟩
        rcases lt_or_gt_of_ne hu with h | h
        · rw [min_eq_right h.le] at h1; rw [max_eq_left h.le] at h2
          subst h1 h2 h3; exact ⟨h, Or.inr ⟨rfl, rfl⟩⟩
        · rw [min_eq_left h.le] at h1; rw [max_eq_right h.le] at h2
          subst h1 h2 h3; exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [memY, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨s, rfl, rfl, rfl⟩
      · rintro ⟨s', rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  rw [hY, card_union_of_disjoint]
  · have hA : A.card = 6 := by
      rw [card_image_of_injOn]
      · simp
      · intro u hu u' hu' h
        simp only [coe_erase, coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff,
          true_and] at hu hu'
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2, -⟩ := h
        rcases lt_or_gt_of_ne hu with hl | hl <;> rcases lt_or_gt_of_ne hu' with hl' | hl'
        · rw [min_eq_right hl.le, min_eq_right hl'.le] at h1; exact h1
        · rw [min_eq_right hl.le, min_eq_left hl'.le] at h1; omega
        · rw [min_eq_left hl.le, min_eq_right hl'.le] at h1; omega
        · rw [max_eq_right hl.le, max_eq_right hl'.le] at h2; exact h2
    have hB : Bs.card = 2 := by
      rw [card_image_of_injective _ (by intro x y h; simp only [Sum.inr.injEq, Prod.mk.injEq] at h; exact h.2.1)]; simp
    rw [hA, hB]
  · rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨u, -, rfl⟩ := mem_image.1 hz
    obtain ⟨s, -, h⟩ := mem_image.1 hz'
    cases h

theorem resid_SY (W : Finset Cell) : GLMain.resid SY W = GLSeed7Y.U W := by
  classical
  ext z
  simp only [GLMain.mem_resid, SY, mem_image, mem_univ, true_and, GLSeed7Y.U, mem_filter]
  constructor
  · rintro ⟨Ys, ⟨⟨q, c, d⟩, rfl⟩, hd, hz⟩
    simp only [Yset, mem_filter, mem_univ, true_and] at hz
    refine ⟨q, c, d, hz, fun z' hz' hzW => ?_⟩
    exact Finset.disjoint_left.1 hd (by simp [Yset, hz']) hzW
  · rintro ⟨q, c, d, hz, hav⟩
    refine ⟨Yset (q, c, d), ⟨(q, c, d), rfl⟩, ?_, by simp [Yset, hz]⟩
    rw [Finset.disjoint_left]
    intro z' hz' hW
    simp only [Yset, mem_filter, mem_univ, true_and] at hz'
    exact hav z' hz' hW

theorem SX_orth : ∀ x ∈ SX, ∀ y ∈ SY, (x ∩ y).card = 1 := by
  intro x hx y hy
  obtain ⟨x', -, hx'⟩ := mem_image.1 hx
  unfold SY at hy
  rw [mem_image] at hy
  obtain ⟨y', -, hy'⟩ := hy
  rw [← hx', ← hy']
  exact orth x' y'

theorem SX_card : ∀ x ∈ SX, x.card = 11 := by
  intro x hx
  obtain ⟨x', -, rfl⟩ := mem_image.1 hx
  exact Xset_card x'

theorem SY_card : ∀ y ∈ SY, y.card = 8 := by
  intro y hy
  unfold SY at hy
  rw [mem_image] at hy
  obtain ⟨y', -, hy'⟩ := hy
  rw [← hy']
  exact Yset_card y'

theorem SY_res : ∀ T : Finset Cell, 91 * 8 * (11 - T.card) ≤ 88 * (GLMain.resid SY T).card := by
  intro T
  have := GLSeed7Y.residualY T
  rw [resid_SY]
  calc 91 * 8 * (11 - T.card) = 8 * (91 * (11 - T.card)) := by ring
    _ ≤ 8 * (11 * (GLSeed7Y.U T).card) := Nat.mul_le_mul_left _ this
    _ = 88 * (GLSeed7Y.U T).card := by ring

theorem SX_ne : SX.Nonempty := ⟨Xset (0, 0, 0), mem_image_of_mem _ (mem_univ _)⟩

theorem SY_ne : SY.Nonempty := by
  unfold SY
  exact Finset.Nonempty.image Finset.univ_nonempty _

theorem seed_loom
    (hresX : ∀ T : Finset Cell, 91 * 11 * (8 - T.card) ≤ 88 * (GLMain.resid SX T).card)
    (hcross : ∀ H T : Finset Cell, covers SX H → H.card ≤ 8 → covers SY T → T.card ≤ 11 →
      (H ∩ T).card ≤ 1) :
    IsLoom SX SY 11 8 91 88 :=
  ⟨SX_orth, SX_card, SY_card, hresX, SY_res, hcross, SX_ne, SY_ne, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

theorem not_goal_of_seed7
    (hresX : ∀ T : Finset Cell, 91 * 11 * (8 - T.card) ≤ 88 * (GLMain.resid SX T).card)
    (hcross : ∀ H T : Finset Cell, covers SX H → H.card ≤ 8 → covers SY T → T.card ≤ 11 →
      (H ∩ T).card ≤ 1) :
    ¬ Boundless.Problems.Curated.GyarfasLehelBipartiteCover.Goal :=
  GLFinal.not_goal_of_seed ⟨Cell, inferInstance, inferInstance, SX, SY, seed_loom hresX hcross⟩

end GLSeed7

namespace GLSeed7

open Finset

def pmOK7 (e : Fin 21 → Bool) (p : Fin 7) (i : Fin 15) : Bool :=
  !e (pmE p i 0) && !e (pmE p i 1) && !e (pmE p i 2)

def hasPM7 (e : Fin 21 → Bool) (p : Fin 7) : Bool := (List.finRange 15).any (pmOK7 e p)

def alive7 (e : Fin 21 → Bool) (kk : Fin 7 → Bool) (p : Fin 7) : Bool := !kk p && hasPM7 e p

def usedB7 (e : Fin 21 → Bool) (kk : Fin 7 → Bool) (f : Fin 21) : Bool :=
  (List.finRange 7).any (fun p => (List.finRange 15).any (fun i =>
    alive7 e kk p && pmOK7 e p i && (pmE p i 0 == f || pmE p i 1 == f || pmE p i 2 == f)))

def cnt {n : ℕ} (g : Fin n → Bool) : ℕ := ((List.finRange n).filter g).length

def F7 (e : Fin 21 → Bool) (kk : Fin 7 → Bool) : ℕ :=
  24 * cnt (usedB7 e kk) + 32 * cnt (alive7 e kk) + 182 * cnt kk + 91 * cnt e

theorem cnt_eq {n : ℕ} (g : Fin n → Bool) :
    cnt g = (Finset.univ.filter (fun i => g i = true)).card := by
  rw [cnt, Fin.univ_def]
  simp [Finset.filter, List.filter]

theorem pcells_disj (q q' : Fin 7 × Fin 2) (h : q ≠ q') :
    Disjoint (pcells q.1 q.2) (pcells q'.1 q'.2) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨k, rfl⟩ := mem_pcells.1 hz
  obtain ⟨k', hk⟩ := mem_pcells.1 hz'
  simp only [Sum.inr.injEq, Prod.mk.injEq] at hk
  exact h (Prod.ext hk.1 hk.2.1)

section
variable (W : Finset Cell)

open Classical in
noncomputable def eW : Fin 21 → Bool := fun f => decide (¬ Disjoint (ecells f) W)

def tP (p : Fin 7) (s : Fin 2) : Prop := ¬ Disjoint (pcells p s) W

open Classical in
noncomputable def kW : Fin 7 → Bool := fun p => decide (tP W p 0 ∧ tP W p 1)

theorem eW_false {f : Fin 21} (h : eW W f = false) : Disjoint (ecells f) W := by
  simpa [eW] using h

theorem pmOK7_spec (p : Fin 7) (i : Fin 15) (h : pmOK7 (eW W) p i = true) :
    ∀ k : Fin 3, Disjoint (ecells (pmE p i k)) W := by
  simp only [pmOK7, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  intro k
  fin_cases k
  · exact eW_false W h0
  · exact eW_false W h1
  · exact eW_false W h2

theorem hasPM7_spec (p : Fin 7) (h : hasPM7 (eW W) p = true) : ∃ i, pmOK7 (eW W) p i = true := by
  rw [hasPM7, List.any_eq_true] at h
  obtain ⟨i, -, hi⟩ := h
  exact ⟨i, hi⟩

theorem Xset_disj (p : Fin 7) (i : Fin 15) (t : Fin 2) (hi : pmOK7 (eW W) p i = true)
    (ht : ¬ tP W p t) : Disjoint (Xset (p, i, t)) W := by
  have h := pmOK7_spec W p i hi
  simp only [tP, not_not] at ht
  simp only [Xset]
  exact Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
    ⟨Finset.disjoint_union_left.2 ⟨h 0, h 1⟩, h 2⟩, ht⟩

theorem Xset_mem_SX (x : Fin 7 × Fin 15 × Fin 2) : Xset x ∈ SX := by
  unfold SX; exact mem_image_of_mem Xset (mem_univ x)

theorem sub_resid (x : Fin 7 × Fin 15 × Fin 2) (hx : Disjoint (Xset x) W) :
    Xset x ⊆ GLMain.resid SX W := by
  intro z hz
  rw [GLMain.mem_resid]
  exact ⟨Xset x, Xset_mem_SX x, hx, hz⟩

theorem used_sub (f : Fin 21) (hf : usedB7 (eW W) (kW W) f = true) :
    ecells f ⊆ GLMain.resid SX W := by
  classical
  rw [usedB7, List.any_eq_true] at hf
  obtain ⟨p, -, hf⟩ := hf
  rw [List.any_eq_true] at hf
  obtain ⟨i, -, hpi⟩ := hf
  simp only [alive7, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpi
  obtain ⟨⟨⟨hk, -⟩, hok⟩, hf⟩ := hpi
  have : ∃ t, ¬ tP W p t := by
    by_contra hc
    push Not at hc
    have : kW W p = true := by simp [kW, hc 0, hc 1]
    rw [this] at hk; exact absurd hk (by decide)
  obtain ⟨t, ht⟩ := this
  refine Finset.Subset.trans ?_ (sub_resid W (p, i, t) (Xset_disj W p i t hok ht))
  simp only [Xset]
  rcases hf with (rfl | rfl) | rfl
  · exact subset_union_left.trans (subset_union_left.trans subset_union_left)
  · exact subset_union_right.trans (subset_union_left.trans subset_union_left)
  · exact subset_union_right.trans subset_union_left

theorem priv_sub (p : Fin 7) (s : Fin 2) (hp : hasPM7 (eW W) p = true) (hs : ¬ tP W p s) :
    pcells p s ⊆ GLMain.resid SX W := by
  obtain ⟨i, hi⟩ := hasPM7_spec W p hp
  refine Finset.Subset.trans ?_ (sub_resid W (p, i, s) (Xset_disj W p i s hi hs))
  simp only [Xset]
  exact subset_union_right

end

theorem pt_ineq (A B : Prop) [Decidable A] [Decidable B] (h : Bool) :
    32 * (if (!decide (A ∧ B) && h) = true then 1 else 0) +
      182 * (if decide (A ∧ B) = true then 1 else 0) ≤
    16 * ((if h = true ∧ ¬A then 1 else 0) + (if h = true ∧ ¬B then 1 else 0)) +
      91 * ((if A then 1 else 0) + (if B then 1 else 0)) := by
  cases h <;> by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

theorem resX_of_F7 (hF : ∀ e kk, 728 ≤ F7 e kk) (W : Finset Cell) :
    91 * 11 * (8 - W.card) ≤ 88 * (GLMain.resid SX W).card := by
  classical
  obtain ⟨R, hR⟩ : ∃ R, R = GLMain.resid SX W := ⟨_, rfl⟩
  rw [← hR]
  have hused : ∀ f, usedB7 (eW W) (kW W) f = true → ecells f ⊆ R := fun f hf => hR ▸ used_sub W f hf
  have hpriv : ∀ p s, hasPM7 (eW W) p = true → ¬ tP W p s → pcells p s ⊆ R :=
    fun p s hp hs => hR ▸ priv_sub W p s hp hs
  clear hR
  have hc := hF (eW W) (kW W)
  unfold F7 at hc
  rw [cnt_eq, cnt_eq, cnt_eq, cnt_eq] at hc
  set UF := Finset.univ.filter (fun f => usedB7 (eW W) (kW W) f = true) with hUF
  set LP := Finset.univ.filter
    (fun q : Fin 7 × Fin 2 => hasPM7 (eW W) q.1 = true ∧ ¬ tP W q.1 q.2) with hLP
  set TE := Finset.univ.filter (fun f => eW W f = true) with hTE
  set TP := Finset.univ.filter (fun q : Fin 7 × Fin 2 => tP W q.1 q.2) with hTP
  have hU : 3 * UF.card + 2 * LP.card ≤ R.card := by
    have hd1 : Disjoint (UF.biUnion ecells) (LP.biUnion (fun q => pcells q.1 q.2)) := by
      rw [Finset.disjoint_biUnion_left]; intro f _
      rw [Finset.disjoint_biUnion_right]; intro q _
      exact ep_disj f q.1 q.2
    have hsub : UF.biUnion ecells ∪ LP.biUnion (fun q => pcells q.1 q.2) ⊆ R := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · obtain ⟨f, hf, hzf⟩ := Finset.mem_biUnion.1 hz
        exact hused f (Finset.mem_filter.1 hf).2 hzf
      · obtain ⟨q, hq, hzq⟩ := Finset.mem_biUnion.1 hz
        have hq' := (Finset.mem_filter.1 hq).2
        exact hpriv q.1 q.2 hq'.1 hq'.2 hzq
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd1,
      Finset.card_biUnion (fun f _ f' _ h => ecells_disj h),
      Finset.card_biUnion (fun q _ q' _ h => pcells_disj q q' h),
      Finset.sum_const_nat (fun f _ => ecells_card f),
      Finset.sum_const_nat (fun q _ => pcells_card q.1 q.2)] at this
    omega
  have hW : TE.card + TP.card ≤ W.card := by
    have hd1 : Disjoint (TE.biUnion (fun f => ecells f ∩ W))
        (TP.biUnion (fun q => pcells q.1 q.2 ∩ W)) := by
      rw [Finset.disjoint_biUnion_left]; intro f _
      rw [Finset.disjoint_biUnion_right]; intro q _
      exact Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left (ep_disj f q.1 q.2))
    have hsub : TE.biUnion (fun f => ecells f ∩ W) ∪ TP.biUnion (fun q => pcells q.1 q.2 ∩ W)
        ⊆ W := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · obtain ⟨f, -, hzf⟩ := Finset.mem_biUnion.1 hz; exact (Finset.mem_inter.1 hzf).2
      · obtain ⟨q, -, hzq⟩ := Finset.mem_biUnion.1 hz; exact (Finset.mem_inter.1 hzq).2
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd1,
      Finset.card_biUnion (fun f _ f' _ h => Finset.disjoint_of_subset_left
        Finset.inter_subset_left (Finset.disjoint_of_subset_right Finset.inter_subset_left
        (ecells_disj h))),
      Finset.card_biUnion (fun q _ q' _ h => Finset.disjoint_of_subset_left
        Finset.inter_subset_left (Finset.disjoint_of_subset_right Finset.inter_subset_left
        (pcells_disj q q' h)))] at this
    have h1 : TE.card ≤ ∑ f ∈ TE, (ecells f ∩ W).card := by
      calc TE.card = ∑ _f ∈ TE, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun f hf => by
          have : eW W f = true := (Finset.mem_filter.1 hf).2
          simp only [eW, decide_eq_true_eq, Finset.not_disjoint_iff_nonempty_inter] at this
          exact Finset.card_pos.2 this)
    have h2 : TP.card ≤ ∑ q ∈ TP, (pcells q.1 q.2 ∩ W).card := by
      calc TP.card = ∑ _q ∈ TP, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun q hq => by
          have : tP W q.1 q.2 := (Finset.mem_filter.1 hq).2
          simp only [tP, Finset.not_disjoint_iff_nonempty_inter] at this
          exact Finset.card_pos.2 this)
    omega
  have hpt : 32 * (Finset.univ.filter (fun p => alive7 (eW W) (kW W) p = true)).card +
      182 * (Finset.univ.filter (fun p => kW W p = true)).card ≤ 16 * LP.card + 91 * TP.card := by
    rw [hLP, hTP, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    simp only [Fin.sum_univ_two, alive7, kW]
    exact pt_ineq _ _ _
  omega

end GLSeed7

namespace GLSeed7

theorem not_goal_of_F7 (hF : ∀ e kk, 728 ≤ F7 e kk)
    (hcross : ∀ H T : Finset Cell, GLLoom.covers SX H → H.card ≤ 8 → GLLoom.covers SY T →
      T.card ≤ 11 → (H ∩ T).card ≤ 1) :
    ¬ Boundless.Problems.Curated.GyarfasLehelBipartiteCover.Goal :=
  not_goal_of_seed7 (resX_of_F7 hF) hcross

end GLSeed7

namespace GLSeed7

open Finset

def avoids (p : Fin 7) (f : Fin 21) : Prop := ea f ≠ p ∧ eb f ≠ p

instance (p : Fin 7) (f : Fin 21) : Decidable (avoids p f) := by unfold avoids; infer_instance

def inPM (p : Fin 7) (i : Fin 15) (f : Fin 21) : Prop :=
  f = pmE p i 0 ∨ f = pmE p i 1 ∨ f = pmE p i 2

instance (p : Fin 7) (i : Fin 15) (f : Fin 21) : Decidable (inPM p i f) := by
  unfold inPM; infer_instance

def nb : Fin 7 → Fin 15 → Fin 6 → Fin 15 := ![![![1, 2, 3, 6, 11, 14], ![0, 2, 4, 8, 9, 13], ![0, 1, 5, 7, 10, 12], ![0, 4, 5, 6, 10, 13], ![1, 3, 5, 7, 9, 14], ![2, 3, 4, 8, 11, 12], ![0, 3, 7, 8, 9, 12], ![2, 4, 6, 8, 10, 14], ![1, 5, 6, 7, 11, 13], ![1, 4, 6, 10, 11, 12], ![2, 3, 7, 9, 11, 13], ![0, 5, 8, 9, 10, 14], ![2, 5, 6, 9, 13, 14], ![1, 3, 8, 10, 12, 14], ![0, 4, 7, 11, 12, 13]], ![![1, 2, 3, 6, 11, 14], ![0, 2, 4, 8, 9, 13], ![0, 1, 5, 7, 10, 12], ![0, 4, 5, 6, 10, 13], ![1, 3, 5, 7, 9, 14], ![2, 3, 4, 8, 11, 12], ![0, 3, 7, 8, 9, 12], ![2, 4, 6, 8, 10, 14], ![1, 5, 6, 7, 11, 13], ![1, 4, 6, 10, 11, 12], ![2, 3, 7, 9, 11, 13], ![0, 5, 8, 9, 10, 14], ![2, 5, 6, 9, 13, 14], ![1, 3, 8, 10, 12, 14], ![0, 4, 7, 11, 12, 13]], ![![1, 2, 3, 6, 11, 14], ![0, 2, 4, 8, 9, 13], ![0, 1, 5, 7, 10, 12], ![0, 4, 5, 6, 10, 13], ![1, 3, 5, 7, 9, 14], ![2, 3, 4, 8, 11, 12], ![0, 3, 7, 8, 9, 12], ![2, 4, 6, 8, 10, 14], ![1, 5, 6, 7, 11, 13], ![1, 4, 6, 10, 11, 12], ![2, 3, 7, 9, 11, 13], ![0, 5, 8, 9, 10, 14], ![2, 5, 6, 9, 13, 14], ![1, 3, 8, 10, 12, 14], ![0, 4, 7, 11, 12, 13]], ![![1, 2, 3, 6, 11, 14], ![0, 2, 4, 8, 9, 13], ![0, 1, 5, 7, 10, 12], ![0, 4, 5, 6, 10, 13], ![1, 3, 5, 7, 9, 14], ![2, 3, 4, 8, 11, 12], ![0, 3, 7, 8, 9, 12], ![2, 4, 6, 8, 10, 14], ![1, 5, 6, 7, 11, 13], ![1, 4, 6, 10, 11, 12], ![2, 3, 7, 9, 11, 13], ![0, 5, 8, 9, 10, 14], ![2, 5, 6, 9, 13, 14], ![1, 3, 8, 10, 12, 14], ![0, 4, 7, 11, 12, 13]], ![![1, 2, 3, 6, 11, 14], ![0, 2, 4, 8, 9, 13], ![0, 1, 5, 7, 10, 12], ![0, 4, 5, 6, 10, 13], ![1, 3, 5, 7, 9, 14], ![2, 3, 4, 8, 11, 12], ![0, 3, 7, 8, 9, 12], ![2, 4, 6, 8, 10, 14], ![1, 5, 6, 7, 11, 13], ![1, 4, 6, 10, 11, 12], ![2, 3, 7, 9, 11, 13], ![0, 5, 8, 9, 10, 14], ![2, 5, 6, 9, 13, 14], ![1, 3, 8, 10, 12, 14], ![0, 4, 7, 11, 12, 13]], ![![1, 2, 3, 6, 11, 14], ![0, 2, 4, 8, 9, 13], ![0, 1, 5, 7, 10, 12], ![0, 4, 5, 6, 10, 13], ![1, 3, 5, 7, 9, 14], ![2, 3, 4, 8, 11, 12], ![0, 3, 7, 8, 9, 12], ![2, 4, 6, 8, 10, 14], ![1, 5, 6, 7, 11, 13], ![1, 4, 6, 10, 11, 12], ![2, 3, 7, 9, 11, 13], ![0, 5, 8, 9, 10, 14], ![2, 5, 6, 9, 13, 14], ![1, 3, 8, 10, 12, 14], ![0, 4, 7, 11, 12, 13]], ![![1, 2, 3, 6, 11, 14], ![0, 2, 4, 8, 9, 13], ![0, 1, 5, 7, 10, 12], ![0, 4, 5, 6, 10, 13], ![1, 3, 5, 7, 9, 14], ![2, 3, 4, 8, 11, 12], ![0, 3, 7, 8, 9, 12], ![2, 4, 6, 8, 10, 14], ![1, 5, 6, 7, 11, 13], ![1, 4, 6, 10, 11, 12], ![2, 3, 7, 9, 11, 13], ![0, 5, 8, 9, 10, 14], ![2, 5, 6, 9, 13, 14], ![1, 3, 8, 10, 12, 14], ![0, 4, 7, 11, 12, 13]]]
def nbS : Fin 7 → Fin 15 → Fin 6 → Fin 3 := ![![![0, 0, 2, 2, 1, 1], ![0, 0, 2, 1, 2, 1], ![0, 0, 2, 1, 1, 2], ![2, 0, 0, 2, 1, 1], ![2, 0, 0, 1, 2, 1], ![2, 0, 0, 1, 1, 2], ![2, 2, 0, 0, 1, 1], ![2, 1, 0, 0, 2, 1], ![2, 1, 0, 0, 1, 2], ![2, 2, 1, 0, 0, 1], ![2, 1, 2, 0, 0, 1], ![2, 1, 1, 0, 0, 2], ![2, 2, 1, 1, 0, 0], ![2, 1, 2, 1, 0, 0], ![2, 1, 1, 2, 0, 0]], ![![0, 0, 2, 2, 1, 1], ![0, 0, 2, 1, 2, 1], ![0, 0, 2, 1, 1, 2], ![2, 0, 0, 2, 1, 1], ![2, 0, 0, 1, 2, 1], ![2, 0, 0, 1, 1, 2], ![2, 2, 0, 0, 1, 1], ![2, 1, 0, 0, 2, 1], ![2, 1, 0, 0, 1, 2], ![2, 2, 1, 0, 0, 1], ![2, 1, 2, 0, 0, 1], ![2, 1, 1, 0, 0, 2], ![2, 2, 1, 1, 0, 0], ![2, 1, 2, 1, 0, 0], ![2, 1, 1, 2, 0, 0]], ![![0, 0, 2, 2, 1, 1], ![0, 0, 2, 1, 2, 1], ![0, 0, 2, 1, 1, 2], ![2, 0, 0, 2, 1, 1], ![2, 0, 0, 1, 2, 1], ![2, 0, 0, 1, 1, 2], ![2, 2, 0, 0, 1, 1], ![2, 1, 0, 0, 2, 1], ![2, 1, 0, 0, 1, 2], ![2, 2, 1, 0, 0, 1], ![2, 1, 2, 0, 0, 1], ![2, 1, 1, 0, 0, 2], ![2, 2, 1, 1, 0, 0], ![2, 1, 2, 1, 0, 0], ![2, 1, 1, 2, 0, 0]], ![![0, 0, 2, 2, 1, 1], ![0, 0, 2, 1, 2, 1], ![0, 0, 2, 1, 1, 2], ![2, 0, 0, 2, 1, 1], ![2, 0, 0, 1, 2, 1], ![2, 0, 0, 1, 1, 2], ![2, 2, 0, 0, 1, 1], ![2, 1, 0, 0, 2, 1], ![2, 1, 0, 0, 1, 2], ![2, 2, 1, 0, 0, 1], ![2, 1, 2, 0, 0, 1], ![2, 1, 1, 0, 0, 2], ![2, 2, 1, 1, 0, 0], ![2, 1, 2, 1, 0, 0], ![2, 1, 1, 2, 0, 0]], ![![0, 0, 2, 2, 1, 1], ![0, 0, 2, 1, 2, 1], ![0, 0, 2, 1, 1, 2], ![2, 0, 0, 2, 1, 1], ![2, 0, 0, 1, 2, 1], ![2, 0, 0, 1, 1, 2], ![2, 2, 0, 0, 1, 1], ![2, 1, 0, 0, 2, 1], ![2, 1, 0, 0, 1, 2], ![2, 2, 1, 0, 0, 1], ![2, 1, 2, 0, 0, 1], ![2, 1, 1, 0, 0, 2], ![2, 2, 1, 1, 0, 0], ![2, 1, 2, 1, 0, 0], ![2, 1, 1, 2, 0, 0]], ![![0, 0, 2, 2, 1, 1], ![0, 0, 2, 1, 2, 1], ![0, 0, 2, 1, 1, 2], ![2, 0, 0, 2, 1, 1], ![2, 0, 0, 1, 2, 1], ![2, 0, 0, 1, 1, 2], ![2, 2, 0, 0, 1, 1], ![2, 1, 0, 0, 2, 1], ![2, 1, 0, 0, 1, 2], ![2, 2, 1, 0, 0, 1], ![2, 1, 2, 0, 0, 1], ![2, 1, 1, 0, 0, 2], ![2, 2, 1, 1, 0, 0], ![2, 1, 2, 1, 0, 0], ![2, 1, 1, 2, 0, 0]], ![![0, 0, 2, 2, 1, 1], ![0, 0, 2, 1, 2, 1], ![0, 0, 2, 1, 1, 2], ![2, 0, 0, 2, 1, 1], ![2, 0, 0, 1, 2, 1], ![2, 0, 0, 1, 1, 2], ![2, 2, 0, 0, 1, 1], ![2, 1, 0, 0, 2, 1], ![2, 1, 0, 0, 1, 2], ![2, 2, 1, 0, 0, 1], ![2, 1, 2, 0, 0, 1], ![2, 1, 1, 0, 0, 2], ![2, 2, 1, 1, 0, 0], ![2, 1, 2, 1, 0, 0], ![2, 1, 1, 2, 0, 0]]]
def nbA : Fin 7 → Fin 15 → Fin 6 → Fin 3 := ![![![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1]], ![![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1]], ![![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1]], ![![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1]], ![![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1]], ![![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1]], ![![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 1, 1]]]
def nbB : Fin 7 → Fin 15 → Fin 6 → Fin 3 := ![![![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![1, 2, 2, 1, 2, 2], ![1, 2, 2, 2, 1, 2], ![1, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 2, 2, 1, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 1, 2, 2]], ![![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![1, 2, 2, 1, 2, 2], ![1, 2, 2, 2, 1, 2], ![1, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 2, 2, 1, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 1, 2, 2]], ![![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![1, 2, 2, 1, 2, 2], ![1, 2, 2, 2, 1, 2], ![1, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 2, 2, 1, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 1, 2, 2]], ![![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![1, 2, 2, 1, 2, 2], ![1, 2, 2, 2, 1, 2], ![1, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 2, 2, 1, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 1, 2, 2]], ![![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![1, 2, 2, 1, 2, 2], ![1, 2, 2, 2, 1, 2], ![1, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 2, 2, 1, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 1, 2, 2]], ![![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![1, 2, 2, 1, 2, 2], ![1, 2, 2, 2, 1, 2], ![1, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 2, 2, 1, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 1, 2, 2]], ![![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![2, 2, 1, 1, 1, 1], ![1, 2, 2, 1, 2, 2], ![1, 2, 2, 2, 1, 2], ![1, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 2, 2, 1, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 1], ![1, 1, 2, 2, 2, 2], ![2, 2, 1, 2, 2, 2], ![2, 2, 2, 1, 2, 2]]]

def newE (p : Fin 7) (i : Fin 15) (ρ : Fin 6 × Fin 2) : Fin 21 :=
  if ρ.2 = 0 then pmE p (nb p i ρ.1) (nbA p i ρ.1) else pmE p (nb p i ρ.1) (nbB p i ρ.1)

theorem pm_avoid : ∀ p : Fin 7, ∀ i : Fin 15, ∀ k : Fin 3, avoids p (pmE p i k) := by
  decide +kernel

theorem nb_edges : ∀ p : Fin 7, ∀ i : Fin 15, ∀ r : Fin 6, ∀ k : Fin 3,
    pmE p (nb p i r) k = pmE p i (nbS p i r) ∨ pmE p (nb p i r) k = newE p i (r, 0) ∨
      pmE p (nb p i r) k = newE p i (r, 1) := by
  decide +kernel

theorem newE_inj : ∀ p : Fin 7, ∀ i : Fin 15, ∀ ρ ρ' : Fin 6 × Fin 2,
    newE p i ρ = newE p i ρ' → ρ = ρ' := by
  decide +kernel

theorem newE_notM : ∀ p : Fin 7, ∀ i : Fin 15, ∀ ρ : Fin 6 × Fin 2, ∀ k : Fin 3,
    newE p i ρ ≠ pmE p i k := by
  decide +kernel

theorem in3 : ∀ p : Fin 7, ∀ f : Fin 21,
    (univ.filter (fun i => inPM p i f)).card = if avoids p f then 3 else 0 := by
  decide +kernel

theorem pm_card3 : ∀ p : Fin 7, ∀ i : Fin 15, (univ.filter (fun f => inPM p i f)).card = 3 := by
  decide +kernel

theorem avoid5 : ∀ f : Fin 21, (univ.filter (fun p => avoids p f)).card = 5 := by
  decide +kernel

theorem disj_common : ∀ p : Fin 7, ∀ f g : Fin 21, avoids p f → avoids p g →
    ea f ≠ ea g → ea f ≠ eb g → eb f ≠ ea g → eb f ≠ eb g → ∃ i, inPM p i f ∧ inPM p i g := by
  decide +kernel

end GLSeed7

namespace GLSeed7

open Finset

def inc (c : Fin 7) (f : Fin 21) : Prop := ea f = c ∨ eb f = c

instance (c : Fin 7) (f : Fin 21) : Decidable (inc c f) := by unfold inc; infer_instance

theorem not_avoids_iff (p : Fin 7) (f : Fin 21) : ¬ avoids p f ↔ inc p f := by
  unfold avoids inc; tauto

theorem edge_eq_of_two {f g : Fin 21} {x y : Fin 7} (hxy : x ≠ y) (hxf : inc x f) (hyf : inc y f)
    (hxg : inc x g) (hyg : inc y g) : f = g := by
  have hf := e_lt f
  have hg := e_lt g
  unfold inc at *
  apply e_inj
  · rcases hxf with h1 | h1 <;> rcases hyf with h2 | h2 <;> rcases hxg with h3 | h3 <;>
      rcases hyg with h4 | h4 <;> simp only [Fin.lt_def] at hf hg <;>
      first | omega | (exfalso; apply hxy; omega) | (rw [Fin.ext_iff] at *; omega)
  · rcases hxf with h1 | h1 <;> rcases hyf with h2 | h2 <;> rcases hxg with h3 | h3 <;>
      rcases hyg with h4 | h4 <;> simp only [Fin.lt_def] at hf hg <;>
      first | omega | (exfalso; apply hxy; omega) | (rw [Fin.ext_iff] at *; omega)

theorem star_of_meet (S : Finset (Fin 21)) (hS : 4 ≤ S.card)
    (hmeet : ∀ f ∈ S, ∀ g ∈ S, ∃ c, inc c f ∧ inc c g) : ∃ c, ∀ f ∈ S, inc c f := by
  classical
  obtain ⟨f1, hf1, f2, hf2, h12⟩ := one_lt_card.1 (show 1 < S.card by omega)
  obtain ⟨v, hv1, hv2⟩ := hmeet f1 hf1 f2 hf2
  refine ⟨v, fun f hf => ?_⟩
  by_contra hvf

  have ha : ∃ a, a ≠ v ∧ inc a f1 := by
    unfold inc at hv1 ⊢
    have := e_lt f1
    rcases hv1 with h | h
    · exact ⟨eb f1, fun h' => by rw [h', ← h] at this; exact lt_irrefl _ this, Or.inr rfl⟩
    · exact ⟨ea f1, fun h' => by rw [h', ← h] at this; exact lt_irrefl _ this, Or.inl rfl⟩
  have hb : ∃ b, b ≠ v ∧ inc b f2 := by
    unfold inc at hv2 ⊢
    have := e_lt f2
    rcases hv2 with h | h
    · exact ⟨eb f2, fun h' => by rw [h', ← h] at this; exact lt_irrefl _ this, Or.inr rfl⟩
    · exact ⟨ea f2, fun h' => by rw [h', ← h] at this; exact lt_irrefl _ this, Or.inl rfl⟩
  obtain ⟨a, hav, ha1⟩ := ha
  obtain ⟨b, hbv, hb2⟩ := hb

  have endp1 : ∀ x, inc x f1 → x = v ∨ x = a := by
    intro x hx; by_contra h; push Not at h
    exact absurd (edge_eq_of_two hav ha1 hv1 ha1 hv1) (by
      intro _; exact h.1 (by
        have := e_lt f1; unfold inc at hx hv1 ha1
        rcases hx with hx | hx <;> rcases hv1 with h1 | h1 <;> rcases ha1 with h2 | h2 <;>
          simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega))
  have endp2 : ∀ x, inc x f2 → x = v ∨ x = b := by
    intro x hx; by_contra h; push Not at h
    apply h.1
    have := e_lt f2; unfold inc at hx hv2 hb2
    rcases hx with hx | hx <;> rcases hv2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;>
      simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  have hab : a ≠ b := by
    intro h; subst h
    exact h12 (edge_eq_of_two hav ha1 hv1 hb2 hv2)

  obtain ⟨c1, hc1f, hc1⟩ := hmeet f hf f1 hf1
  obtain ⟨c2, hc2f, hc2⟩ := hmeet f hf f2 hf2
  have hc1a : c1 = a := by
    rcases endp1 c1 hc1 with h | h
    · rw [h] at hc1f; exact absurd hc1f hvf
    · exact h
  have hc2b : c2 = b := by
    rcases endp2 c2 hc2 with h | h
    · rw [h] at hc2f; exact absurd hc2f hvf
    · exact h
  rw [hc1a] at hc1f
  rw [hc2b] at hc2f

  obtain ⟨g, hgS, hg⟩ : ∃ g ∈ S, g ≠ f1 ∧ g ≠ f2 ∧ g ≠ f := by
    have : ((S.erase f1).erase f2).erase f ⊆ S := fun x hx =>
      mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hx))
    have hc : 0 < (((S.erase f1).erase f2).erase f).card := by
      have h1 := pred_card_le_card_erase (s := S) (a := f1)
      have h2 := pred_card_le_card_erase (s := S.erase f1) (a := f2)
      have h3 := pred_card_le_card_erase (s := (S.erase f1).erase f2) (a := f)
      omega
    obtain ⟨g, hg⟩ := card_pos.1 hc
    simp only [mem_erase] at hg
    exact ⟨g, hg.2.2.2, hg.2.2.1, hg.2.1, hg.1⟩
  obtain ⟨d1, hd1g, hd1⟩ := hmeet g hgS f1 hf1
  obtain ⟨d2, hd2g, hd2⟩ := hmeet g hgS f2 hf2
  obtain ⟨d3, hd3g, hd3⟩ := hmeet g hgS f hf
  rcases endp1 d1 hd1 with rfl | rfl
  ·
    rcases (show d3 = a ∨ d3 = b ∨ (d3 ≠ a ∧ d3 ≠ b) by tauto) with rfl | rfl | ⟨h3a, h3b⟩
    · exact hg.1 (edge_eq_of_two hav hd3g hd1g ha1 hv1)
    · exact hg.2.1 (edge_eq_of_two hbv hd3g hd1g hb2 hv2)
    ·
      have : d3 = a ∨ d3 = b := by
        have := e_lt f; unfold inc at hd3 hc1f hc2f
        rcases hd3 with h | h <;> rcases hc1f with h1 | h1 <;> rcases hc2f with h2 | h2 <;>
          simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
      tauto
  ·
    rcases endp2 d2 hd2 with rfl | rfl
    · exact hg.1 (edge_eq_of_two hav hd1g hd2g ha1 hv1)
    · exact hg.2.2 (edge_eq_of_two hab hd1g hd2g hc1f hc2f)

end GLSeed7

namespace GLSeed7

open Finset

section
variable (e : Fin 21 → Bool) (kk : Fin 7 → Bool)

def Ep (p : Fin 7) : ℕ := (univ.filter (fun f => e f = true ∧ avoids p f)).card

def degE (c : Fin 7) : ℕ := (univ.filter (fun f => e f = true ∧ inc c f)).card

def usedP (p : Fin 7) (f : Fin 21) : Prop := ∃ i, pmOK7 e p i = true ∧ inPM p i f

open Classical in
noncomputable def Lp (p : Fin 7) : ℕ := (univ.filter (usedP e p)).card

theorem inPM_pmE (p : Fin 7) (i : Fin 15) (k : Fin 3) : inPM p i (pmE p i k) := by
  unfold inPM; fin_cases k <;> simp

theorem pmOK7_iff (p : Fin 7) (i : Fin 15) :
    pmOK7 e p i = true ↔ ∀ f, inPM p i f → e f = false := by
  simp only [pmOK7, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩ f (rfl | rfl | rfl) <;> assumption
  · intro h
    exact ⟨⟨h _ (inPM_pmE p i 0), h _ (inPM_pmE p i 1)⟩, h _ (inPM_pmE p i 2)⟩

theorem hasPM7_iff (p : Fin 7) : hasPM7 e p = true ↔ ∃ i, pmOK7 e p i = true := by
  rw [hasPM7, List.any_eq_true]
  constructor
  · rintro ⟨i, -, hi⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨i, List.mem_finRange i, hi⟩

theorem usedP_avoids {p : Fin 7} {f : Fin 21} (h : usedP e p f) : avoids p f := by
  obtain ⟨i, -, hf⟩ := h
  rcases hf with rfl | rfl | rfl <;> exact pm_avoid p i _

theorem newE_avoid (p : Fin 7) (i : Fin 15) (ρ : Fin 6 × Fin 2) : avoids p (newE p i ρ) := by
  unfold newE; split_ifs <;> exact pm_avoid _ _ _

theorem envelope (p : Fin 7) (h : hasPM7 e p = true) : 3 + 2 * (6 - Ep e p) ≤ Lp e p := by
  classical
  obtain ⟨i, hi⟩ := (hasPM7_iff e p).1 h
  have hM := (pmOK7_iff e p i).1 hi
  set good := univ.filter (fun r : Fin 6 => e (newE p i (r, 0)) = false ∧ e (newE p i (r, 1)) = false)
    with hgood
  set M := univ.filter (fun f => inPM p i f)
  set N := (good ×ˢ (univ : Finset (Fin 2))).image (newE p i)
  have hMc : M.card = 3 := pm_card3 p i
  have hNc : N.card = 2 * good.card := by
    rw [card_image_of_injective _ (fun a b h => newE_inj p i a b h), card_product, card_univ,
      Fintype.card_fin, mul_comm]
  have hMN : Disjoint M N := by
    rw [Finset.disjoint_left]
    intro f hfM hfN
    obtain ⟨ρ, -, rfl⟩ := mem_image.1 hfN
    have := (mem_filter.1 hfM).2
    rcases this with h | h | h <;> exact newE_notM p i ρ _ h
  have hsub : M ∪ N ⊆ univ.filter (usedP e p) := by
    intro f hf
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hf with hf | hf
    · exact ⟨i, hi, (mem_filter.1 hf).2⟩
    · obtain ⟨⟨r, s⟩, hrs, rfl⟩ := mem_image.1 hf
      have hr := (mem_filter.1 (mem_product.1 hrs).1).2
      refine ⟨nb p i r, (pmOK7_iff e p _).2 ?_, ?_⟩
      · intro g hg
        rcases hg with rfl | rfl | rfl <;>
        · rcases nb_edges p i r _ with h | h | h
          · rw [h]; exact hM _ (inPM_pmE p i _)
          · rw [h]; exact hr.1
          · rw [h]; exact hr.2
      · unfold newE
        split_ifs
        · exact inPM_pmE p _ _
        · exact inPM_pmE p _ _
  have hL : 3 + 2 * good.card ≤ Lp e p := by
    have := card_le_card hsub
    rw [card_union_of_disjoint hMN, hMc, hNc] at this
    exact this

  have hbad : (univ.filter (fun r : Fin 6 => ¬ (e (newE p i (r, 0)) = false ∧
      e (newE p i (r, 1)) = false))).card ≤ Ep e p := by
    unfold Ep
    refine card_le_card_of_injOn
      (fun r => if e (newE p i (r, 0)) = true then newE p i (r, 0) else newE p i (r, 1)) ?_ ?_
    · intro r hr
      have hr' := (mem_filter.1 (mem_coe.1 hr)).2
      apply mem_coe.2
      dsimp only
      by_cases h0 : e (newE p i (r, 0)) = true
      · rw [if_pos h0]
        exact mem_filter.2 ⟨mem_univ _, h0, newE_avoid p i _⟩
      · rw [if_neg h0]
        have h1 : e (newE p i (r, 1)) = true := by
          by_contra h1; exact hr' ⟨by simpa using h0, by simpa using h1⟩
        exact mem_filter.2 ⟨mem_univ _, h1, newE_avoid p i _⟩
    · intro r _ r' _ hrr
      simp only at hrr
      split_ifs at hrr <;> exact congrArg Prod.fst (newE_inj p i _ _ hrr)
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6)))
    (fun r : Fin 6 => e (newE p i (r, 0)) = false ∧ e (newE p i (r, 1)) = false)
  rw [card_univ, Fintype.card_fin, ← hgood] at hsplit
  omega

theorem sum_pm_inc (p : Fin 7) :
    ∑ i : Fin 15, (univ.filter (fun f => e f = true ∧ inPM p i f)).card = 3 * Ep e p := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  have : ∀ f : Fin 21, (∑ i : Fin 15, if e f = true ∧ inPM p i f then 1 else 0) =
      if e f = true ∧ avoids p f then 3 else 0 := by
    intro f
    by_cases hf : e f = true
    · simp only [hf, true_and]
      rw [← card_filter, in3]
    · simp [hf]
  rw [sum_congr rfl (fun f _ => this f), ← sum_filter, sum_const, smul_eq_mul, mul_comm]
  rfl

theorem noPM_five (p : Fin 7) (h : hasPM7 e p = false) : 5 ≤ Ep e p := by
  classical
  have hall : ∀ i, 1 ≤ (univ.filter (fun f => e f = true ∧ inPM p i f)).card := by
    intro i
    have : pmOK7 e p i = false := by
      by_contra hc
      have : hasPM7 e p = true := (hasPM7_iff e p).2 ⟨i, by simpa using hc⟩
      rw [h] at this; exact absurd this (by decide)
    have hn : ¬ ∀ f, inPM p i f → e f = false := fun hh => by
      rw [(pmOK7_iff e p i).2 hh] at this; exact absurd this (by decide)
    push Not at hn
    obtain ⟨f, hf, hef⟩ := hn
    exact card_pos.2 ⟨f, mem_filter.2 ⟨mem_univ _, by simpa using hef, hf⟩⟩
  have := sum_pm_inc e p
  have h15 : 15 ≤ ∑ i : Fin 15, (univ.filter (fun f => e f = true ∧ inPM p i f)).card := by
    calc 15 = ∑ _i : Fin 15, 1 := by simp
      _ ≤ _ := sum_le_sum (fun i _ => hall i)
  omega

theorem noPM_star (p : Fin 7) (h : hasPM7 e p = false) (h5 : Ep e p = 5) :
    ∃ c, 5 ≤ degE e c := by
  classical
  have hall : ∀ i, 1 ≤ (univ.filter (fun f => e f = true ∧ inPM p i f)).card := by
    intro i
    have : pmOK7 e p i = false := by
      by_contra hc
      have : hasPM7 e p = true := (hasPM7_iff e p).2 ⟨i, by simpa using hc⟩
      rw [h] at this; exact absurd this (by decide)
    have hn : ¬ ∀ f, inPM p i f → e f = false := fun hh => by
      rw [(pmOK7_iff e p i).2 hh] at this; exact absurd this (by decide)
    push Not at hn
    obtain ⟨f, hf, hef⟩ := hn
    exact card_pos.2 ⟨f, mem_filter.2 ⟨mem_univ _, by simpa using hef, hf⟩⟩
  have hsum := sum_pm_inc e p
  rw [h5] at hsum

  have hone : ∀ i, (univ.filter (fun f => e f = true ∧ inPM p i f)).card ≤ 1 := by
    intro i
    by_contra hc
    push Not at hc
    have : ∑ j : Fin 15, (univ.filter (fun f => e f = true ∧ inPM p j f)).card ≥ 16 := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      have : 14 ≤ ∑ j ∈ univ.erase i, (univ.filter (fun f => e f = true ∧ inPM p j f)).card := by
        calc 14 = ∑ _j ∈ univ.erase i, 1 := by simp
          _ ≤ _ := sum_le_sum (fun j _ => hall j)
      omega
    omega
  set S := univ.filter (fun f => e f = true ∧ avoids p f)
  have hS : S.card = 5 := h5
  have hmeet : ∀ f ∈ S, ∀ g ∈ S, ∃ c, inc c f ∧ inc c g := by
    intro f hf g hg
    obtain ⟨hef, hpf⟩ := (mem_filter.1 hf).2
    obtain ⟨heg, hpg⟩ := (mem_filter.1 hg).2
    by_cases hfg : f = g
    · subst hfg; exact ⟨ea f, Or.inl rfl, Or.inl rfl⟩
    by_contra hno
    push Not at hno
    have d1 : ea f ≠ ea g := fun h' => hno (ea f) (Or.inl rfl) (Or.inl h'.symm)
    have d2 : ea f ≠ eb g := fun h' => hno (ea f) (Or.inl rfl) (Or.inr h'.symm)
    have d3 : eb f ≠ ea g := fun h' => hno (eb f) (Or.inr rfl) (Or.inl h'.symm)
    have d4 : eb f ≠ eb g := fun h' => hno (eb f) (Or.inr rfl) (Or.inr h'.symm)
    obtain ⟨i, hfi, hgi⟩ := disj_common p f g hpf hpg d1 d2 d3 d4
    have h2 : 2 ≤ (univ.filter (fun f => e f = true ∧ inPM p i f)).card := by
      have : ({f, g} : Finset (Fin 21)) ⊆ univ.filter (fun f => e f = true ∧ inPM p i f) := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_filter.2 ⟨mem_univ _, hef, hfi⟩
        · rw [mem_singleton.1 hx]; exact mem_filter.2 ⟨mem_univ _, heg, hgi⟩
      have := card_le_card this
      rwa [card_pair hfg] at this
    have := hone i
    omega
  obtain ⟨c, hc⟩ := star_of_meet S (by omega) hmeet
  refine ⟨c, ?_⟩
  unfold degE
  calc 5 = S.card := hS.symm
    _ ≤ _ := card_le_card (fun f hf => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hf).2.1, hc f hf⟩)

theorem sum_Ep : ∑ p, Ep e p = 5 * (univ.filter (fun f => e f = true)).card := by
  classical
  unfold Ep
  simp only [card_filter]
  rw [sum_comm]
  have : ∀ f : Fin 21, (∑ p : Fin 7, if e f = true ∧ avoids p f then 1 else 0) =
      if e f = true then 5 else 0 := by
    intro f
    by_cases hf : e f = true
    · simp only [hf, true_and]; rw [← card_filter, avoid5]; simp
    · simp [hf]
  rw [sum_congr rfl (fun f _ => this f), ← sum_filter, sum_const, smul_eq_mul, mul_comm]
  rw [card_filter, sum_boole]

theorem Ep_add_deg (p : Fin 7) : Ep e p + degE e p = (univ.filter (fun f => e f = true)).card := by
  classical
  unfold Ep degE
  rw [← card_union_of_disjoint]
  · congr 1; ext f; simp only [mem_union, mem_filter, mem_univ, true_and, ← not_avoids_iff]; tauto
  · rw [Finset.disjoint_left]
    intro f h1 h2
    exact (not_avoids_iff p f).2 (mem_filter.1 h2).2.2 (mem_filter.1 h1).2.2

theorem Lp_le_used (p : Fin 7) (hp : alive7 e kk p = true) :
    Lp e p ≤ (univ.filter (fun f => usedB7 e kk f = true)).card := by
  classical
  unfold Lp
  apply card_le_card
  intro f hf
  obtain ⟨i, hi, hfi⟩ := (mem_filter.1 hf).2
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rw [usedB7, List.any_eq_true]
  refine ⟨p, List.mem_finRange p, ?_⟩
  rw [List.any_eq_true]
  refine ⟨i, List.mem_finRange i, ?_⟩
  simp only [hp, hi, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
  rcases hfi with rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr rfl

theorem sum_Lp_le (A : Finset (Fin 7)) (hA : ∀ p ∈ A, alive7 e kk p = true) :
    ∑ p ∈ A, Lp e p ≤ 5 * (univ.filter (fun f => usedB7 e kk f = true)).card := by
  classical
  have h1 : ∀ p ∈ A, Lp e p ≤
      (univ.filter (fun f => usedB7 e kk f = true ∧ avoids p f)).card := by
    intro p hp
    unfold Lp
    apply card_le_card
    intro f hf
    have huse := (mem_filter.1 hf).2
    have := Lp_le_used e kk p (hA p hp)
    refine mem_filter.2 ⟨mem_univ _, ?_, usedP_avoids e huse⟩
    obtain ⟨i, hi, hfi⟩ := huse
    rw [usedB7, List.any_eq_true]
    refine ⟨p, List.mem_finRange p, ?_⟩
    rw [List.any_eq_true]
    refine ⟨i, List.mem_finRange i, ?_⟩
    simp only [hA p hp, hi, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
    rcases hfi with rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  calc ∑ p ∈ A, Lp e p
      ≤ ∑ p ∈ A, (univ.filter (fun f => usedB7 e kk f = true ∧ avoids p f)).card := sum_le_sum h1
    _ ≤ ∑ p, (univ.filter (fun f => usedB7 e kk f = true ∧ avoids p f)).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 5 * (univ.filter (fun f => usedB7 e kk f = true)).card := by
        simp only [card_filter]
        rw [sum_comm]
        have : ∀ f : Fin 21, (∑ p : Fin 7, if usedB7 e kk f = true ∧ avoids p f then 1 else 0) =
            if usedB7 e kk f = true then 5 else 0 := by
          intro f
          by_cases hf : usedB7 e kk f = true
          · simp only [hf, true_and]; rw [← card_filter, avoid5]; simp
          · simp [hf]
        rw [sum_congr rfl (fun f _ => this f), ← sum_filter, sum_const, smul_eq_mul, mul_comm]
        rw [card_filter, sum_boole]

end

end GLSeed7

namespace GLSeed7

open Finset

theorem sum_split3 (A K D : Finset (Fin 7)) (hAK : Disjoint A K) (hAD : Disjoint A D)
    (hKD : Disjoint K D) (hU : A ∪ K ∪ D = univ) (h : Fin 7 → ℕ) :
    ∑ p, h p = ∑ p ∈ A, h p + ∑ p ∈ K, h p + ∑ p ∈ D, h p := by
  rw [← hU, sum_union (disjoint_union_left.2 ⟨hAD, hKD⟩), sum_union hAK]

theorem F7_bound (e : Fin 21 → Bool) (kk : Fin 7 → Bool) : 728 ≤ F7 e kk := by
  classical
  unfold F7
  rw [cnt_eq, cnt_eq, cnt_eq, cnt_eq]
  set u := (univ.filter (fun f => usedB7 e kk f = true)).card with hu
  set j := (univ.filter (fun f => e f = true)).card with hj
  set A := univ.filter (fun p => alive7 e kk p = true) with hA
  set K := univ.filter (fun p => kk p = true) with hK
  set D := univ.filter (fun p => kk p = false ∧ hasPM7 e p = false) with hD
  have memA : ∀ p, p ∈ A ↔ kk p = false ∧ hasPM7 e p = true := by
    intro p; simp [hA, alive7]
  have hAK : Disjoint A K := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [memA] at h1; have := (mem_filter.1 h2).2; rw [h1.1] at this; exact absurd this (by decide)
  have hAD : Disjoint A D := by
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [memA] at h1; have := (mem_filter.1 h2).2.2; rw [h1.2] at this; exact absurd this (by decide)
  have hKD : Disjoint K D := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have := (mem_filter.1 h2).2.1; rw [(mem_filter.1 h1).2] at this; exact absurd this (by decide)
  have hU : A ∪ K ∪ D = univ := by
    ext p
    simp only [mem_union, memA, hK, hD, mem_filter, mem_univ, true_and, iff_true]
    cases kk p <;> cases hasPM7 e p <;> simp
  have hsplit := sum_split3 A K D hAK hAD hKD hU
  have hcard : A.card + K.card + D.card = 7 := by
    have := hsplit (fun _ => 1); simpa using this.symm
  have hsumE : ∑ p ∈ A, Ep e p + ∑ p ∈ K, Ep e p + ∑ p ∈ D, Ep e p = 5 * j := by
    rw [← hsplit, sum_Ep]
  have hDfive : ∀ p ∈ D, 5 ≤ Ep e p := fun p hp => noPM_five e p (mem_filter.1 hp).2.2
  have hDsum : 5 * D.card ≤ ∑ p ∈ D, Ep e p := by
    calc 5 * D.card = ∑ _p ∈ D, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hDfive
  have hEj : ∀ p, Ep e p ≤ j := fun p => by have := Ep_add_deg e p; omega
  have halive : ∀ p ∈ A, alive7 e kk p = true := fun p hp => (mem_filter.1 hp).2
  have henv : ∀ p ∈ A, 3 + 2 * (6 - Ep e p) ≤ Lp e p :=
    fun p hp => envelope e p ((memA p).1 hp).2
  have havg := sum_Lp_le e kk A halive
  have hmax : ∀ p ∈ A, Lp e p ≤ u := fun p hp => Lp_le_used e kk p (halive p hp)
  have hpt : ∀ p ∈ A, 360 ≤ 24 * Lp e p + 91 * Ep e p := by
    intro p hp
    have := henv p hp
    omega
  have hAsum : 360 * A.card ≤ 24 * ∑ p ∈ A, Lp e p + 91 * ∑ p ∈ A, Ep e p := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    calc 360 * A.card = ∑ _p ∈ A, 360 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hpt
  by_cases hcase : 1 ≤ K.card ∨ D.card = 0
  ·
    have hK0 : 0 ≤ ∑ p ∈ K, Ep e p := Nat.zero_le _
    have hD6 : D.card ≤ 6 ∨ K.card = 0 := by omega
    omega
  · push Not at hcase
    obtain ⟨hk0, hn1⟩ := hcase
    have hk : K.card = 0 := by omega
    have hKe : K = ∅ := card_eq_zero.1 hk
    rw [hKe, sum_empty] at hsumE
    obtain ⟨p0, hp0⟩ := card_pos.1 (show 0 < D.card by omega)
    have hj5 : 5 ≤ j := (hDfive p0 hp0).trans (hEj p0)
    by_cases hj8 : 8 ≤ j
    · omega
    push Not at hj8
    by_cases hAe : A.card = 0
    ·
      exfalso
      have hDc : D.card = 7 := by omega
      have hDu : D = univ := eq_univ_of_card D (by simp [hDc])
      have hAe' : A = ∅ := card_eq_zero.1 hAe
      rw [hAe', sum_empty] at hsumE
      have hall5 : ∀ p, Ep e p = 5 := by
        intro p
        have hp : p ∈ D := by rw [hDu]; exact mem_univ p
        by_contra hne
        have h6 : 6 ≤ Ep e p := by have := hDfive p hp; omega
        have : 5 * (D.erase p).card + 6 ≤ ∑ q ∈ D, Ep e q := by
          rw [← add_sum_erase _ _ hp]
          have : 5 * (D.erase p).card ≤ ∑ q ∈ D.erase p, Ep e q := by
            calc 5 * (D.erase p).card = ∑ _q ∈ D.erase p, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum (fun q hq => hDfive q (mem_of_mem_erase hq))
          omega
        rw [card_erase_of_mem hp, hDc] at this
        omega
      obtain ⟨c, hc⟩ := noPM_star e p0 (mem_filter.1 hp0).2.2 (hall5 p0)
      have := Ep_add_deg e c
      rw [hall5 c] at this
      omega
    · obtain ⟨q, hqA, hqmin⟩ := exists_min_image A (fun p => Ep e p) (card_pos.1 (by omega))
      have hSA : A.card * Ep e q ≤ ∑ p ∈ A, Ep e p := by
        calc A.card * Ep e q = ∑ _p ∈ A, Ep e q := by rw [sum_const, smul_eq_mul]
          _ ≤ _ := sum_le_sum hqmin
      have hLq := henv q hqA
      have hu := hmax q hqA
      have ha7 : A.card ≤ 6 := by omega
      have ha1 : 1 ≤ A.card := by omega
      set a := A.card
      set Eq := Ep e q
      interval_cases a <;> omega

theorem seed_resX (T : Finset Cell) :
    91 * 11 * (8 - T.card) ≤ 88 * (GLMain.resid SX T).card :=
  resX_of_F7 F7_bound T

end GLSeed7

namespace GLSeed7

open Finset

theorem inc6 : ∀ q : Fin 7, (univ.filter (fun f => inc q f)).card = 6 := by decide

theorem graph_unique (e : Fin 21 → Bool) (kk : Fin 7 → Bool) (hA : ∀ p, alive7 e kk p = false)
    (hjk : (univ.filter (fun f => e f = true)).card + 2 * (univ.filter (fun p => kk p = true)).card
      ≤ 8) :
    ∃ q, (∀ p, kk p = true ↔ p = q) ∧ ∀ f, e f = true ↔ inc q f := by
  classical
  set j := (univ.filter (fun f => e f = true)).card with hj
  set K := univ.filter (fun p => kk p = true) with hK
  set D := univ.filter (fun p => kk p = false) with hD
  have hnoPM : ∀ p ∈ D, hasPM7 e p = false := by
    intro p hp
    have h1 := hA p
    have h2 := (mem_filter.1 hp).2
    simp only [alive7, h2, Bool.not_false, Bool.true_and] at h1
    exact h1
  have hDfive : ∀ p ∈ D, 5 ≤ Ep e p := fun p hp => noPM_five e p (hnoPM p hp)
  have hKD : K.card + D.card = 7 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 7))) (fun p => kk p = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at this
    exact this
  have hsum : ∑ p ∈ K, Ep e p + ∑ p ∈ D, Ep e p = 5 * j := by
    rw [← sum_Ep]
    have := sum_filter_add_sum_filter_not (univ : Finset (Fin 7)) (fun p => kk p = true) (Ep e)
    simp only [Bool.not_eq_true] at this
    exact this
  have hDsum : 5 * D.card ≤ ∑ p ∈ D, Ep e p := by
    calc 5 * D.card = ∑ _p ∈ D, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hDfive
  have hEj : ∀ p, Ep e p ≤ j := fun p => by have := Ep_add_deg e p; omega
  rcases Nat.lt_or_ge K.card 2 with hk | hk
  · interval_cases hkc : K.card
    ·
      exfalso
      have hDc : D.card = 7 := by omega
      have hDu : D = univ := eq_univ_of_card D (by simp [hDc])
      have hK0 : K = ∅ := card_eq_zero.1 hkc
      rw [hK0, sum_empty] at hsum
      have hj78 : j = 7 ∨ j = 8 := by omega
      by_cases hall : ∃ p, Ep e p = 5
      · obtain ⟨p, hp5⟩ := hall
        have hpD : p ∈ D := by rw [hDu]; exact mem_univ p
        obtain ⟨c, hc⟩ := noPM_star e p (hnoPM p hpD) hp5
        have hcD : c ∈ D := by rw [hDu]; exact mem_univ c
        have := Ep_add_deg e c
        have := hDfive c hcD
        omega
      · push Not at hall
        have h6 : ∀ p ∈ D, 6 ≤ Ep e p := fun p hp => by
          have := hDfive p hp; have := hall p; omega
        have : 6 * D.card ≤ ∑ p ∈ D, Ep e p := by
          calc 6 * D.card = ∑ _p ∈ D, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := sum_le_sum h6
        omega
    ·
      obtain ⟨q, hq⟩ := card_eq_one.1 hkc
      have hqK : q ∈ K := by rw [hq]; exact mem_singleton_self q
      rw [hq, sum_singleton] at hsum
      have hEq0 : Ep e q = 0 := by omega
      have hj6 : j = 6 := by omega
      have hdeg := Ep_add_deg e q
      rw [hEq0, zero_add] at hdeg
      refine ⟨q, fun p => ?_, fun f => ?_⟩
      · constructor
        · intro hp
          have : p ∈ K := mem_filter.2 ⟨mem_univ _, hp⟩
          rw [hq] at this; exact mem_singleton.1 this
        · rintro rfl; exact (mem_filter.1 hqK).2
      ·
        have hsub : univ.filter (fun f => e f = true ∧ inc q f) ⊆ univ.filter (fun f => inc q f) :=
          fun f hf => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hf).2.2⟩
        have heq : univ.filter (fun f => e f = true ∧ inc q f) = univ.filter (fun f => inc q f) :=
          eq_of_subset_of_card_le hsub (by rw [inc6]; unfold degE at hdeg; omega)
        have hE0 : univ.filter (fun f => e f = true ∧ avoids q f) = ∅ := card_eq_zero.1 hEq0
        constructor
        · intro hf
          by_contra hnf
          have : f ∈ univ.filter (fun f => e f = true ∧ avoids q f) :=
            mem_filter.2 ⟨mem_univ _, hf, by
              by_contra h; exact hnf ((not_avoids_iff q f).1 h)⟩
          rw [hE0] at this; simp at this
        · intro hf
          have : f ∈ univ.filter (fun f => e f = true ∧ inc q f) := by
            rw [heq]; exact mem_filter.2 ⟨mem_univ _, hf⟩
          exact (mem_filter.1 this).2.1
  · exfalso
    have hD1 : 1 ≤ D.card := by omega
    obtain ⟨p, hp⟩ := card_pos.1 (show 0 < D.card by omega)
    have := hDfive p hp
    have := hEj p
    omega

end GLSeed7

namespace GLSeed7

open Finset

theorem X_struct (H : Finset Cell) (hH : GLLoom.covers SX H) (hHc : H.card ≤ 8) :
    ∃ q, (∀ z ∈ H, (∃ f, inc q f ∧ z ∈ ecells f) ∨ (∃ s, z ∈ pcells q s)) ∧
      (∀ f, (ecells f ∩ H).card ≤ 1) ∧ (∀ p s, (pcells p s ∩ H).card ≤ 1) := by
  classical
  set e := eW H
  set kk := kW H
  have hA : ∀ p, alive7 e kk p = false := by
    intro p
    by_contra hc
    have hc' : alive7 e kk p = true := by simpa using hc
    simp only [alive7, Bool.and_eq_true, Bool.not_eq_true'] at hc'
    obtain ⟨hk, hp⟩ := hc'
    obtain ⟨i, hi⟩ := (hasPM7_iff e p).1 hp
    have : ∃ t, ¬ tP H p t := by
      by_contra hcon
      push Not at hcon
      have : kk p = true := by simp [kk, kW, hcon 0, hcon 1]
      rw [this] at hk; exact absurd hk (by decide)
    obtain ⟨t, ht⟩ := this
    have hd := Xset_disj H p i t hi ht
    obtain ⟨z, hz⟩ := hH _ (Xset_mem_SX (p, i, t))
    exact Finset.disjoint_left.1 hd (mem_inter.1 hz).1 (mem_inter.1 hz).2
  set TE := univ.filter (fun f => e f = true) with hTE
  set TP := univ.filter (fun q : Fin 7 × Fin 2 => tP H q.1 q.2) with hTP
  set P := TE.biUnion (fun f => ecells f ∩ H) ∪ TP.biUnion (fun q => pcells q.1 q.2 ∩ H) with hP
  have hd1 : Disjoint (TE.biUnion (fun f => ecells f ∩ H))
      (TP.biUnion (fun q => pcells q.1 q.2 ∩ H)) := by
    rw [Finset.disjoint_biUnion_left]; intro f _
    rw [Finset.disjoint_biUnion_right]; intro q _
    exact Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (ep_disj f q.1 q.2))
  have hPH : P ⊆ H := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨f, -, hzf⟩ := Finset.mem_biUnion.1 hz; exact (Finset.mem_inter.1 hzf).2
    · obtain ⟨q, -, hzq⟩ := Finset.mem_biUnion.1 hz; exact (Finset.mem_inter.1 hzq).2
  have hPc : P.card = ∑ f ∈ TE, (ecells f ∩ H).card + ∑ q ∈ TP, (pcells q.1 q.2 ∩ H).card := by
    rw [hP, Finset.card_union_of_disjoint hd1,
      Finset.card_biUnion (fun f _ f' _ h => Finset.disjoint_of_subset_left
        Finset.inter_subset_left (Finset.disjoint_of_subset_right Finset.inter_subset_left
        (ecells_disj h))),
      Finset.card_biUnion (fun q _ q' _ h => Finset.disjoint_of_subset_left
        Finset.inter_subset_left (Finset.disjoint_of_subset_right Finset.inter_subset_left
        (pcells_disj q q' h)))]
  have hposE : ∀ f ∈ TE, 1 ≤ (ecells f ∩ H).card := by
    intro f hf
    have : e f = true := (mem_filter.1 hf).2
    simp only [e, eW, decide_eq_true_eq, Finset.not_disjoint_iff_nonempty_inter] at this
    exact card_pos.2 this
  have hposP : ∀ q ∈ TP, 1 ≤ (pcells q.1 q.2 ∩ H).card := by
    intro q hq
    have : tP H q.1 q.2 := (mem_filter.1 hq).2
    simp only [tP, Finset.not_disjoint_iff_nonempty_inter] at this
    exact card_pos.2 this
  have hsE : TE.card ≤ ∑ f ∈ TE, (ecells f ∩ H).card := by
    calc TE.card = ∑ _f ∈ TE, 1 := by simp
      _ ≤ _ := sum_le_sum hposE
  have hsP : TP.card ≤ ∑ q ∈ TP, (pcells q.1 q.2 ∩ H).card := by
    calc TP.card = ∑ _q ∈ TP, 1 := by simp
      _ ≤ _ := sum_le_sum hposP
  have hPle := card_le_card hPH

  set K := univ.filter (fun p => kk p = true) with hK
  have hTPK : 2 * K.card ≤ TP.card := by
    have : K ×ˢ (univ : Finset (Fin 2)) ⊆ TP := by
      intro q hq
      rw [mem_product] at hq
      have hk : kk q.1 = true := (mem_filter.1 hq.1).2
      simp only [kk, kW, decide_eq_true_eq] at hk
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases Fin.exists_fin_two.1 ⟨q.2, rfl⟩ with h | h
      · rw [h]; exact hk.1
      · rw [h]; exact hk.2
    have := card_le_card this
    rw [card_product, card_univ, Fintype.card_fin, mul_comm] at this
    exact this
  obtain ⟨q, hkq, heq⟩ := graph_unique e kk hA (by rw [← hTE, ← hK]; omega)
  have hTE6 : TE.card = 6 := by
    have : TE = univ.filter (fun f => inc q f) := by
      ext f; simp only [hTE, mem_filter, mem_univ, true_and]; exact heq f
    rw [this, inc6]
  have hKq : K = {q} := by
    ext p; simp only [hK, mem_filter, mem_univ, true_and, mem_singleton]; exact hkq p
  rw [hKq, card_singleton] at hTPK
  have hq0 : (q, (0 : Fin 2)) ∈ TP := by
    have hk : kk q = true := (hkq q).2 rfl
    simp only [kk, kW, decide_eq_true_eq] at hk
    exact mem_filter.2 ⟨mem_univ _, hk.1⟩
  have hq1 : (q, (1 : Fin 2)) ∈ TP := by
    have hk : kk q = true := (hkq q).2 rfl
    simp only [kk, kW, decide_eq_true_eq] at hk
    exact mem_filter.2 ⟨mem_univ _, hk.2⟩
  have hTP2 : TP = {(q, 0), (q, 1)} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hq0
      · rw [mem_singleton.1 hx]; exact hq1
    · rw [card_pair (by simp)]; omega
  have hPeq : P = H := eq_of_subset_of_card_le hPH (by omega)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro z hz
    rw [← hPeq] at hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨f, hf, hzf⟩ := Finset.mem_biUnion.1 hz
      exact Or.inl ⟨f, (heq f).1 (mem_filter.1 hf).2, (Finset.mem_inter.1 hzf).1⟩
    · obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.1 hz
      rw [hTP2] at hx
      rcases mem_insert.1 hx with rfl | hx
      · exact Or.inr ⟨0, (Finset.mem_inter.1 hzx).1⟩
      · rw [mem_singleton.1 hx] at hzx; exact Or.inr ⟨1, (Finset.mem_inter.1 hzx).1⟩
  · intro f
    by_cases hf : f ∈ TE
    · by_contra h2
      push Not at h2
      have : TE.card + 1 ≤ ∑ g ∈ TE, (ecells g ∩ H).card := by
        rw [← add_sum_erase _ _ hf]
        have : (TE.erase f).card ≤ ∑ g ∈ TE.erase f, (ecells g ∩ H).card := by
          calc (TE.erase f).card = ∑ _g ∈ TE.erase f, 1 := by simp
            _ ≤ _ := sum_le_sum (fun g hg => hposE g (mem_of_mem_erase hg))
        rw [card_erase_of_mem hf] at this
        omega
      omega
    · have : e f = false := by simpa [hTE] using hf
      have hd : Disjoint (ecells f) H := eW_false H this
      rw [Finset.disjoint_iff_inter_eq_empty.1 hd]; simp
  · intro p s
    by_cases hps : (p, s) ∈ TP
    · by_contra h2
      push Not at h2
      have : TP.card + 1 ≤ ∑ x ∈ TP, (pcells x.1 x.2 ∩ H).card := by
        rw [← add_sum_erase _ _ hps]
        have : (TP.erase (p, s)).card ≤ ∑ x ∈ TP.erase (p, s), (pcells x.1 x.2 ∩ H).card := by
          calc (TP.erase (p, s)).card = ∑ _x ∈ TP.erase (p, s), 1 := by simp
            _ ≤ _ := sum_le_sum (fun x hx => hposP x (mem_of_mem_erase hx))
        rw [card_erase_of_mem hps] at this
        dsimp only at this ⊢
        omega
      omega
    · have : ¬ tP H p s := fun h => hps (mem_filter.2 ⟨mem_univ _, h⟩)
      simp only [tP, not_not] at this
      rw [Finset.disjoint_iff_inter_eq_empty.1 this]; simp

end GLSeed7

namespace GLSeed7

open Finset

theorem Y_struct (T : Finset Cell) (hT : GLLoom.covers SY T) (hTc : T.card ≤ 11)
    (q : Fin 7) (R R' : GLSeed7Y.Tile) (hR : GLSeed7Y.valid R) (hR' : GLSeed7Y.valid R')
    (hqR : q ∈ GLSeed7Y.pts R) (hqR' : q ∈ GLSeed7Y.pts R')
    (h1 : (GLSeed7Y.cells R ∩ T).Nonempty) (h2 : (GLSeed7Y.cells R' ∩ T).Nonempty) : R = R' := by
  classical
  have hU : GLSeed7Y.U T = ∅ := by rw [← resid_SY]; exact GLLoom.resid_empty_of_covers hT
  have hdead : ∀ p, GLSeed7Y.dead T p := by
    intro p
    by_contra hd
    have hsub : ¬ GLSeed7Y.cells (.inr (p, 0)) ⊆ T := fun h =>
      hd ⟨.inr (p, 0), (show GLSeed7Y.valid (.inr (p, 0)) from trivial), by simp [GLSeed7Y.pts], h⟩
    rw [not_subset] at hsub
    obtain ⟨z, hz, hzT⟩ := hsub
    have := GLSeed7Y.memU T p hd (.inr (p, 0)) trivial (by simp [GLSeed7Y.pts]) z hz hzT
    rw [hU] at this; simp at this
  choose F hFv hFq hFW using hdead
  obtain ⟨Fam, hFam⟩ : ∃ Fam : Finset GLSeed7Y.Tile, Fam = univ.image F := ⟨_, rfl⟩
  have hFamv : ∀ X ∈ Fam, GLSeed7Y.valid X := by
    intro X hX; rw [hFam] at hX; obtain ⟨p, -, rfl⟩ := mem_image.1 hX; exact hFv p
  have hsubT : Fam.biUnion GLSeed7Y.cells ⊆ T := by
    intro z hz
    obtain ⟨X, hX, hzX⟩ := mem_biUnion.1 hz
    rw [hFam] at hX
    obtain ⟨p, -, rfl⟩ := mem_image.1 hX
    exact hFW p hzX
  have hcardU : (Fam.biUnion GLSeed7Y.cells).card = ∑ X ∈ Fam, (GLSeed7Y.pts X).card + Fam.card := by
    rw [card_biUnion (fun X _ X' _ h => GLSeed7Y.cells_disj h)]
    rw [sum_congr rfl (fun X hX => GLSeed7Y.card_eq_pts X (hFamv X hX)), sum_add_distrib]
    simp

  have hdc : ∑ X ∈ Fam, (GLSeed7Y.pts X).card =
      ∑ p : Fin 7, (Fam.filter (fun X => p ∈ GLSeed7Y.pts X)).card := by
    have hc : ∀ X, (GLSeed7Y.pts X).card = ∑ p : Fin 7, if p ∈ GLSeed7Y.pts X then 1 else 0 := by
      intro X; rw [← card_filter]; congr 1; ext p; simp
    rw [sum_congr rfl (fun X _ => hc X), sum_comm]
    refine sum_congr rfl (fun p _ => ?_)
    rw [card_filter]
  have hge1 : ∀ p : Fin 7, 1 ≤ (Fam.filter (fun X => p ∈ GLSeed7Y.pts X)).card := by
    intro p
    exact card_pos.2 ⟨F p, mem_filter.2 ⟨by rw [hFam]; exact mem_image_of_mem F (mem_univ p), hFq p⟩⟩
  have h2F : ∑ X ∈ Fam, (GLSeed7Y.pts X).card ≤ 2 * Fam.card := by
    calc _ ≤ ∑ _X ∈ Fam, 2 := sum_le_sum (fun X _ => GLSeed7Y.pts_le_two X)
      _ = 2 * Fam.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have h7 : 7 ≤ ∑ X ∈ Fam, (GLSeed7Y.pts X).card := by
    rw [hdc]
    calc 7 = ∑ _p : Fin 7, 1 := by simp
      _ ≤ _ := sum_le_sum (fun p _ => hge1 p)
  have hle := card_le_card hsubT
  have hTeq : Fam.biUnion GLSeed7Y.cells = T := eq_of_subset_of_card_le hsubT (by omega)

  have inFam : ∀ X, (GLSeed7Y.cells X ∩ T).Nonempty → X ∈ Fam := by
    intro X ⟨z, hz⟩
    have hzT := (mem_inter.1 hz).2
    rw [← hTeq] at hzT
    obtain ⟨Y, hY, hzY⟩ := mem_biUnion.1 hzT
    have e1 := GLSeed7Y.mem_cells.1 (mem_inter.1 hz).1
    have e2 := GLSeed7Y.mem_cells.1 hzY
    rw [← e1, e2]; exact hY
  by_contra hne
  have h2q : 2 ≤ (Fam.filter (fun X => q ∈ GLSeed7Y.pts X)).card := by
    have : ({R, R'} : Finset GLSeed7Y.Tile) ⊆ Fam.filter (fun X => q ∈ GLSeed7Y.pts X) := by
      intro X hX
      rcases mem_insert.1 hX with rfl | hX
      · exact mem_filter.2 ⟨inFam _ h1, hqR⟩
      · rw [mem_singleton.1 hX]; exact mem_filter.2 ⟨inFam _ h2, hqR'⟩
    have := card_le_card this
    rwa [card_pair hne] at this
  have h8 : 8 ≤ ∑ X ∈ Fam, (GLSeed7Y.pts X).card := by
    rw [hdc, ← add_sum_erase _ _ (mem_univ q)]
    have : 6 ≤ ∑ p ∈ univ.erase q, (Fam.filter (fun X => p ∈ GLSeed7Y.pts X)).card := by
      calc 6 = ∑ _p ∈ univ.erase q, 1 := by simp [card_erase_of_mem (mem_univ q)]
        _ ≤ _ := sum_le_sum (fun p _ => hge1 p)
    omega
  omega

theorem ecells_eq (f : Fin 21) : ecells f = GLSeed7Y.cells (.inl (ea f, eb f)) := by
  rw [GLSeed7Y.cells_inl]; rfl

theorem pcells_eq (p : Fin 7) (s : Fin 2) : pcells p s = GLSeed7Y.cells (.inr (p, s)) := by
  rw [GLSeed7Y.cells_inr]; rfl

theorem seed_cross (H T : Finset Cell) (hH : GLLoom.covers SX H) (hHc : H.card ≤ 8)
    (hT : GLLoom.covers SY T) (hTc : T.card ≤ 11) : (H ∩ T).card ≤ 1 := by
  classical
  obtain ⟨q, hHq, hE1, hP1⟩ := X_struct H hH hHc

  have tile : ∀ z ∈ H, ∃ R, GLSeed7Y.valid R ∧ q ∈ GLSeed7Y.pts R ∧ z ∈ GLSeed7Y.cells R ∧
      (GLSeed7Y.cells R ∩ H).card ≤ 1 := by
    intro z hz
    rcases hHq z hz with ⟨f, hqf, hzf⟩ | ⟨s, hzs⟩
    · refine ⟨.inl (ea f, eb f), e_lt f, ?_, by rw [← ecells_eq]; exact hzf,
        by rw [← ecells_eq]; exact hE1 f⟩
      unfold inc at hqf
      simp only [GLSeed7Y.pts, mem_insert, mem_singleton]
      rcases hqf with h | h
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    · exact ⟨.inr (q, s), trivial, by simp [GLSeed7Y.pts], by rw [← pcells_eq]; exact hzs,
        by rw [← pcells_eq]; exact hP1 q s⟩
  by_contra h2
  push Not at h2
  obtain ⟨z1, hz1, z2, hz2, hz12⟩ := one_lt_card.1 h2
  obtain ⟨R1, hv1, hq1, hzR1, hc1⟩ := tile z1 (mem_inter.1 hz1).1
  obtain ⟨R2, hv2, hq2, hzR2, -⟩ := tile z2 (mem_inter.1 hz2).1
  have hR : R1 = R2 := Y_struct T hT hTc q R1 R2 hv1 hv2 hq1 hq2
    ⟨z1, mem_inter.2 ⟨hzR1, (mem_inter.1 hz1).2⟩⟩ ⟨z2, mem_inter.2 ⟨hzR2, (mem_inter.1 hz2).2⟩⟩
  rw [← hR] at hzR2
  have : ({z1, z2} : Finset Cell) ⊆ GLSeed7Y.cells R1 ∩ H := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_inter.2 ⟨hzR1, (mem_inter.1 hz1).1⟩
    · rw [mem_singleton.1 hx]; exact mem_inter.2 ⟨hzR2, (mem_inter.1 hz2).1⟩
  have := card_le_card this
  rw [card_pair hz12] at this
  omega

theorem not_goal : ¬ Boundless.Problems.Curated.GyarfasLehelBipartiteCover.Goal :=
  not_goal_of_seed7 seed_resX seed_cross

end GLSeed7

theorem BR.solution : ¬ Boundless.Problems.Curated.GyarfasLehelBipartiteCover.Goal :=
  GLSeed7.not_goal
