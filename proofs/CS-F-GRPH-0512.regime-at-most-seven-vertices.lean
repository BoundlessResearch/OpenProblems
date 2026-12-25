import Boundless.Problems.Curated.ProjectiveIndecomposableCores
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card

namespace Wave12ProjectiveCores

open Boundless.Problems.Curated.ProjectiveIndecomposableCores

private lemma isProjective_not_decomposable {V : Type} (H : SimpleGraph V) :
    IsProjective H → ¬ IsDecomposable H := by
  intro hproj ⟨A, B, hA, hB, RA, RB, _, _, e, hadj⟩
  let f : (Fin 2 → V) → V := fun x => e.symm ((e (x 0)).1, (e (x 1)).2)
  have hf_hom : ∀ x y : Fin 2 → V, (∀ i, H.Adj (x i) (y i)) → H.Adj (f x) (f y) := by
    intro x y hxy
    rw [hadj]
    simp only [f, Equiv.apply_symm_apply]
    exact ⟨((hadj (x 0) (y 0)).mp (hxy 0)).1, ((hadj (x 1) (y 1)).mp (hxy 1)).2⟩
  have hf_idem : ∀ v : V, f (fun _ => v) = v := by
    intro v
    simp [f]
  rcases hproj 2 le_rfl f hf_hom hf_idem with ⟨i, hi⟩
  rcases hA.exists_pair_ne with ⟨a1, a2, ha⟩
  rcases hB.exists_pair_ne with ⟨b1, b2, hb⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · let x : Fin 2 → V := fun j => if j = 0 then e.symm (a1, b1) else e.symm (a1, b2)
    have hfx := hi x
    have h1 : f x = e.symm (a1, b2) := by simp [f, x]
    have h2 : x 0 = e.symm (a1, b1) := by simp [x]
    rw [h1, h2] at hfx
    have hpair := e.symm.injective hfx
    exact hb (Prod.mk.inj hpair).2.symm
  · let x : Fin 2 → V := fun j => if j = 0 then e.symm (a1, b1) else e.symm (a2, b1)
    have hfx := hi x
    have h1 : f x = e.symm (a1, b1) := by simp [f, x]
    have h2 : x 1 = e.symm (a2, b1) := by simp [x]
    rw [h1, h2] at hfx
    have hpair := e.symm.injective hfx
    exact ha (Prod.mk.inj hpair).1

private lemma isProjective_of_iso {V W : Type} {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') (hp : IsProjective H') : IsProjective H := by
  intro m hm f hhom hidem
  let g : (Fin m → W) → W := fun x => e (f (fun i => e.symm (x i)))
  have hg_hom : ∀ x y : Fin m → W, (∀ i, H'.Adj (x i) (y i)) → H'.Adj (g x) (g y) := by
    intro x y hxy
    exact e.map_rel_iff.mpr (hhom _ _ (fun i => e.symm.map_rel_iff.mpr (hxy i)))
  have hg_idem : ∀ w : W, g (fun _ => w) = w := by
    intro w
    simp [g, hidem]
  rcases hp m hm g hg_hom hg_idem with ⟨i, hi⟩
  refine ⟨i, fun x => ?_⟩
  have h1 := hi (fun j => e (x j))
  have h2 : g (fun j => e (x j)) = e (f x) := by
    simp [g]
  rw [h2] at h1
  exact e.injective h1

private lemma isCore_of_iso {V W : Type} {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') (hc : IsCore H) : IsCore H' := by
  intro g
  let g' : H →g H := (e.symm.toHom.comp g).comp e.toHom
  have hbij : Function.Bijective g' := hc g'
  have hcomp : g = (e.toHom.comp g').comp e.symm.toHom := by
    ext w
    simp [g']
  rw [hcomp]
  exact (e.bijective.comp hbij).comp e.symm.bijective

private lemma connected_of_iso {V W : Type} {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') (hc : H.Connected) : H'.Connected := by
  have : Nonempty W := ⟨e hc.nonempty.some⟩
  refine ⟨fun u v => ?_⟩
  have hr : H.Reachable (e.symm u) (e.symm v) := hc (e.symm u) (e.symm v)
  have hr' : H'.Reachable (e (e.symm u)) (e (e.symm v)) := hr.map e.toHom
  simpa using hr'

private lemma core_no_domination {V : Type} {H : SimpleGraph V} (hc : IsCore H) {u v : V}
    (hdom : ∀ w, H.Adj u w → H.Adj v w) : u = v := by
  classical
  let f : H →g H :=
    { toFun := fun x => if x = u then v else x
      map_rel' := by
        intro a b hab
        by_cases ha : a = u
        · subst ha
          have hbu : b ≠ a := (H.ne_of_adj hab).symm
          simp only [↓reduceIte, hbu]
          exact hdom b hab
        · by_cases hb : b = u
          · subst hb
            simp only [ha, ↓reduceIte]
            exact (hdom a hab.symm).symm
          · simp only [ha, hb, ↓reduceIte]
            exact hab }
  have hinj := (hc f).1
  apply hinj
  simp [f]

private lemma core_not_k_colorable_of_clique {V : Type} [Fintype V] {H : SimpleGraph V}
    (hc : IsCore H) {k : ℕ} (hk : k < Fintype.card V)
    (q : Fin k → V) (hq : ∀ i j, i ≠ j → H.Adj (q i) (q j)) :
    ¬ ∃ col : V → Fin k, ∀ u v, H.Adj u v → col u ≠ col v := by
  rintro ⟨col, hcol⟩
  let f : H →g H :=
    { toFun := fun x => q (col x)
      map_rel' := fun {_ _} hab => hq _ _ (hcol _ _ hab) }
  have hbij := hc f
  have hcard : Fintype.card V ≤ Fintype.card (Fin k) := by
    have hinj : Function.Injective col := by
      intro a b hab
      apply hbij.1
      show q (col a) = q (col b)
      rw [hab]
    exact Fintype.card_le_of_injective col hinj
  rw [Fintype.card_fin] at hcard
  omega

private lemma core_not_bipartite {V : Type} [Fintype V] {H : SimpleGraph V}
    (hc : IsCore H) (hconn : H.Connected) (h3 : 3 ≤ Fintype.card V) :
    ¬ ∃ col : V → Bool, ∀ u v, H.Adj u v → col u ≠ col v := by
  have h1lt : 1 < Fintype.card V := by omega
  rcases Fintype.exists_pair_of_one_lt_card h1lt with ⟨u, v, huv⟩
  rcases hconn u v with ⟨p⟩
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ b _ hab _ =>
    let q : Fin 2 → V := fun i => if i = 0 then u else b
    have hq : ∀ i j : Fin 2, i ≠ j → H.Adj (q i) (q j) := by
      intro i j hij
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact absurd rfl hij
      · exact hab
      · exact hab.symm
      · exact absurd rfl hij
    intro ⟨col, hcol⟩
    apply core_not_k_colorable_of_clique hc (by omega : 2 < Fintype.card V) q hq
    refine ⟨fun x => if col x then 1 else 0, fun x y hxy => ?_⟩
    have hne' := hcol x y hxy
    cases hcx : col x <;> cases hcy : col y <;> simp_all

private lemma connected_has_neighbor {V : Type} [Fintype V] {H : SimpleGraph V}
    (hconn : H.Connected) (h2 : 2 ≤ Fintype.card V) (u : V) : ∃ w, H.Adj u w := by
  have h1lt : 1 < Fintype.card V := by omega
  rcases Fintype.exists_ne_of_one_lt_card h1lt u with ⟨v, hvu⟩
  rcases hconn u v with ⟨p⟩
  cases p with
  | nil => exact absurd rfl hvu
  | @cons _ b _ hab _ => exact ⟨b, hab⟩

private lemma clique_poly_mem {k m : ℕ} (f : (Fin m → Fin k) → Fin k)
    (hhom : ∀ x y : Fin m → Fin k, (∀ i, x i ≠ y i) → f x ≠ f y)
    (hidem : ∀ v, f (fun _ => v) = v) (x : Fin m → Fin k) :
    ∃ i : Fin m, f x = x i := by
  by_contra h
  push Not at h
  have hneq : ∀ i, x i ≠ f x := fun i => (h i).symm
  have hfx := hhom x (fun _ => f x) hneq
  rw [hidem] at hfx
  exact hfx rfl

private lemma clique_isProjective_two {k : ℕ} (hk : 3 ≤ k)
    (f : (Fin 2 → Fin k) → Fin k)
    (hhom : ∀ x y : Fin 2 → Fin k, (∀ i, x i ≠ y i) → f x ≠ f y)
    (hidem : ∀ v, f (fun _ => v) = v) :
    ∃ i : Fin 2, ∀ x, f x = x i := by
  let g : Fin k → Fin k → Fin k := fun a b => f (fun j => if j = 0 then a else b)
  have hg_hom : ∀ a b a' b', a ≠ a' → b ≠ b' → g a b ≠ g a' b' := by
    intro a b a' b' ha hb
    apply hhom
    intro j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [ha, hb]
  have hg_idem : ∀ a, g a a = a := by
    intro a
    have hfun : (fun j : Fin 2 => if j = 0 then a else a) = fun _ => a := by
      ext j
      split_ifs <;> rfl
    show f (fun j => if j = 0 then a else a) = a
    rw [hfun, hidem]
  have hg_mem : ∀ a b, g a b = a ∨ g a b = b := by
    intro a b
    rcases clique_poly_mem f hhom hidem (fun j => if j = 0 then a else b) with ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · left; simpa [g] using hi
    · right; simpa [g] using hi
  let a0 : Fin k := ⟨0, by omega⟩
  let b0 : Fin k := ⟨1, by omega⟩
  have hab0 : a0 ≠ b0 := by
    intro h
    have := congrArg Fin.val h
    simp [a0, b0] at this
  have hstep : ∀ (a b : Fin k), a ≠ b → g a b = a → ∀ x y, g x y = x := by
    intro a b hab hgab
    have hca_fn : ∀ c, c ≠ a → c ≠ b → g c a = c := by
      intro c hca hcb
      have hne : g a b ≠ g c a := hg_hom a b c a hca.symm hab.symm
      rw [hgab] at hne
      rcases hg_mem c a with h | h
      · exact h
      · exact absurd h.symm hne
    have hac : ∀ c, c ≠ a → c ≠ b → g a c = a := by
      intro c hca hcb
      have hne : g c a ≠ g a c := hg_hom c a a c hca hca.symm
      rw [hca_fn c hca hcb] at hne
      rcases hg_mem a c with h | h
      · exact h
      · exact absurd h.symm hne
    have hba : g b a = b := by
      have hex : ∃ c : Fin k, c ≠ a ∧ c ≠ b := by
        by_contra hall
        push Not at hall
        let c0 : Fin k := ⟨0, by omega⟩
        let c1 : Fin k := ⟨1, by omega⟩
        let c2 : Fin k := ⟨2, by omega⟩
        have h0 : c0 = a ∨ c0 = b := by
          by_cases h : c0 = a; exact Or.inl h; exact Or.inr (hall c0 h)
        have h1 : c1 = a ∨ c1 = b := by
          by_cases h : c1 = a; exact Or.inl h; exact Or.inr (hall c1 h)
        have h2 : c2 = a ∨ c2 = b := by
          by_cases h : c2 = a; exact Or.inl h; exact Or.inr (hall c2 h)
        have hc01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
        have hc02 : c0 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c0, c2] at this
        have hc12 : c1 ≠ c2 := fun h => by have := congrArg Fin.val h; simp [c1, c2] at this
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        all_goals
          first
          | exact hc01 (h0.trans h1.symm)
          | exact hc02 (h0.trans h2.symm)
          | exact hc12 (h1.trans h2.symm)
      rcases hex with ⟨c, hca, hcb⟩
      have hne : g a c ≠ g b a := hg_hom a c b a hab hca
      rw [hac c hca hcb] at hne
      rcases hg_mem b a with h | h
      · exact h
      · exact absurd h.symm hne
    have hxa : ∀ x, g x a = x := by
      intro x
      by_cases hxa : x = a
      · rw [hxa, hg_idem]
      · by_cases hxb : x = b
        · rw [hxb, hba]
        · exact hca_fn x hxa hxb
    intro x y
    by_cases hxy : x = y
    · rw [hxy, hg_idem]
    · by_cases hxa' : x = a
      · rw [hxa']
        by_cases hyb : y = b
        · rw [hyb, hgab]
        · exact hac y (fun h => hxy (hxa'.trans h.symm)) hyb
      · by_cases hya : y = a
        · rw [hya, hxa x]
        · have hne : g y a ≠ g x y := hg_hom y a x y (Ne.symm hxy) (Ne.symm hya)
          rw [hxa y] at hne
          rcases hg_mem x y with h | h
          · exact h
          · exact absurd h.symm hne
  rcases hg_mem a0 b0 with h0 | h1
  · refine ⟨0, fun x => ?_⟩
    have hfun : x = (fun j : Fin 2 => if j = 0 then x 0 else x 1) := by
      ext j
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
    conv_lhs => rw [hfun]
    exact hstep a0 b0 hab0 h0 (x 0) (x 1)
  · let f' : (Fin 2 → Fin k) → Fin k := fun x => f (fun j => x (if j = 0 then 1 else 0))
    have hf'_hom : ∀ x y : Fin 2 → Fin k, (∀ i, x i ≠ y i) → f' x ≠ f' y := by
      intro x y hxy
      apply hhom
      intro j
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [hxy 0, hxy 1]
    have hf'_idem : ∀ v, f' (fun _ => v) = v := fun v => hidem v
    let g' : Fin k → Fin k → Fin k := fun a b => f' (fun j => if j = 0 then a else b)
    have hg'_eq : ∀ a b, g' a b = g b a := by
      intro a b
      show f (fun j => if (if j = 0 then (1 : Fin 2) else 0) = 0 then a else b) =
        f (fun j => if j = 0 then b else a)
      congr 1
      ext j
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp
    have hg'_b0a0 : g' b0 a0 = b0 := by
      rw [hg'_eq, h1]
    have hg'_hom : ∀ a b a' b', a ≠ a' → b ≠ b' → g' a b ≠ g' a' b' := by
      intro a b a' b' ha hb
      rw [hg'_eq, hg'_eq]
      exact hg_hom b a b' a' hb ha
    have hg'_idem : ∀ a, g' a a = a := fun a => by rw [hg'_eq, hg_idem]
    have hg'_mem : ∀ a b, g' a b = a ∨ g' a b = b := fun a b => by
      rw [hg'_eq]
      exact (hg_mem b a).symm
    have hall : ∀ x y, g' x y = x := by
      have hca_fn : ∀ c, c ≠ b0 → c ≠ a0 → g' c b0 = c := by
        intro c hcb hca
        have hne := hg'_hom b0 a0 c b0 hcb.symm hab0
        rw [hg'_b0a0] at hne
        rcases hg'_mem c b0 with h | h
        · exact h
        · exact absurd h.symm hne
      have hac : ∀ c, c ≠ b0 → c ≠ a0 → g' b0 c = b0 := by
        intro c hcb hca
        have hne := hg'_hom c b0 b0 c hcb hcb.symm
        rw [hca_fn c hcb hca] at hne
        rcases hg'_mem b0 c with h | h
        · exact h
        · exact absurd h.symm hne
      have hba : g' a0 b0 = a0 := by
        let c2 : Fin k := ⟨2, by omega⟩
        have hc2b : c2 ≠ b0 := fun h => by have := congrArg Fin.val h; simp [c2, b0] at this
        have hc2a : c2 ≠ a0 := fun h => by have := congrArg Fin.val h; simp [c2, a0] at this
        have hne := hg'_hom b0 c2 a0 b0 hab0.symm hc2b
        rw [hac c2 hc2b hc2a] at hne
        rcases hg'_mem a0 b0 with h | h
        · exact h
        · exact absurd h.symm hne
      have hxb : ∀ x, g' x b0 = x := by
        intro x
        by_cases h1 : x = b0
        · rw [h1, hg'_idem]
        · by_cases h2 : x = a0
          · rw [h2, hba]
          · exact hca_fn x h1 h2
      intro x y
      by_cases hxy : x = y
      · rw [hxy, hg'_idem]
      · by_cases h1 : x = b0
        · rw [h1]
          by_cases h2 : y = a0
          · rw [h2, hg'_b0a0]
          · exact hac y (fun h => hxy (h1.trans h.symm)) h2
        · by_cases h2 : y = b0
          · rw [h2, hxb x]
          · have hne := hg'_hom y b0 x y (Ne.symm hxy) (Ne.symm h2)
            rw [hxb y] at hne
            rcases hg'_mem x y with h | h
            · exact h
            · exact absurd h.symm hne
    refine ⟨1, fun x => ?_⟩
    have hfun : x = (fun j : Fin 2 => if j = 0 then x 0 else x 1) := by
      ext j
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
    conv_lhs => rw [hfun]
    have hval := hall (x 1) (x 0)
    rw [hg'_eq] at hval
    exact hval

private lemma clique_isProjective_three {k : ℕ} (hk : 3 ≤ k)
    (f : (Fin 3 → Fin k) → Fin k)
    (hhom : ∀ x y : Fin 3 → Fin k, (∀ i, x i ≠ y i) → f x ≠ f y)
    (hidem : ∀ v, f (fun _ => v) = v) :
    ∃ i : Fin 3, ∀ x, f x = x i := by
  let t : Fin k → Fin k → Fin k → Fin k := fun a b c =>
    f (fun j => if j = 0 then a else if j = 1 then b else c)
  have ht_eq : ∀ x : Fin 3 → Fin k, f x = t (x 0) (x 1) (x 2) := by
    intro x
    show f x = f (fun j => if j = 0 then x 0 else if j = 1 then x 1 else x 2)
    congr 1
    ext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl
  have ht_hom : ∀ a b c a' b' c', a ≠ a' → b ≠ b' → c ≠ c' → t a b c ≠ t a' b' c' := by
    intro a b c a' b' c' ha hb hc
    apply hhom
    intro j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp [ha, hb, hc]
  have ht_idem : ∀ a, t a a a = a := by
    intro a
    rw [← ht_eq (fun _ => a), hidem]
  have hbin : ∀ (p : Fin 3 → Fin 2),
      ∃ r : Fin 2, ∀ a b : Fin k,
        f (fun j => if p j = 0 then a else b) = if r = 0 then a else b := by
    intro p
    let f2 : (Fin 2 → Fin k) → Fin k := fun x => f (fun j => x (p j))
    have hf2_hom : ∀ x y : Fin 2 → Fin k, (∀ i, x i ≠ y i) → f2 x ≠ f2 y :=
      fun x y hxy => hhom _ _ (fun j => hxy (p j))
    have hf2_idem : ∀ v, f2 (fun _ => v) = v := fun v => hidem v
    rcases clique_isProjective_two hk f2 hf2_hom hf2_idem with ⟨r, hr⟩
    refine ⟨r, fun a b => ?_⟩
    exact hr (fun i => if i = 0 then a else b)
  rcases hbin (fun j => if j = 0 then 1 else 0) with ⟨r0, hr0⟩
  rcases hbin (fun j => if j = 1 then 1 else 0) with ⟨r1, hr1⟩
  rcases hbin (fun j => if j = 2 then 1 else 0) with ⟨r2, hr2⟩
  have h0 : ∀ a b, t b a a = if r0 = 0 then a else b := by
    intro a b
    have := hr0 a b
    convert this using 1
    show f _ = f _
    congr 1
    ext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp
  have h1 : ∀ a b, t a b a = if r1 = 0 then a else b := by
    intro a b
    have := hr1 a b
    convert this using 1
    show f _ = f _
    congr 1
    ext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp
  have h2 : ∀ a b, t a a b = if r2 = 0 then a else b := by
    intro a b
    have := hr2 a b
    convert this using 1
    show f _ = f _
    congr 1
    ext j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> simp
  let v0 : Fin k := ⟨0, by omega⟩
  let v1 : Fin k := ⟨1, by omega⟩
  let v2 : Fin k := ⟨2, by omega⟩
  have h01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; simp [v0, v1] at this
  have h02 : v0 ≠ v2 := fun h => by have := congrArg Fin.val h; simp [v0, v2] at this
  have h12 : v1 ≠ v2 := fun h => by have := congrArg Fin.val h; simp [v1, v2] at this
  have hmem012 : t v0 v1 v2 = v0 ∨ t v0 v1 v2 = v1 ∨ t v0 v1 v2 = v2 := by
    rcases clique_poly_mem f hhom hidem
        (fun j => if j = 0 then v0 else if j = 1 then v1 else v2) with
      ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · left; simpa [t] using hi
    · right; left; simpa [t] using hi
    · right; right; simpa [t] using hi
  have hproj0 : (∀ a b, t b a a = b) → (∀ a b, t a b a = a) → (∀ a b, t a a b = a) →
      ∀ a b c, t a b c = a := by
    intro ha0 ha1 ha2 a b c
    by_cases hab : a = b
    · subst hab; exact ha2 a c
    · by_cases hac : a = c
      · subst hac; exact ha1 a b
      · by_cases hbc : b = c
        · subst hbc; exact ha0 b a
        · by_contra hne
          set d := t a b c
          by_cases hdb : d = b
          · have hneq := ht_hom a b c d a d (Ne.symm hne) (Ne.symm hab) (hdb ▸ Ne.symm hbc)
            rw [ha1 d a] at hneq
            exact hneq rfl
          · have hneq := ht_hom a b c d d a (Ne.symm hne) (Ne.symm hdb) (Ne.symm hac)
            rw [ha2 d a] at hneq
            exact hneq rfl
  rcases (show r0 = 0 ∨ r0 = 1 by omega) with hr0' | hr0' <;>
    rcases (show r1 = 0 ∨ r1 = 1 by omega) with hr1' | hr1' <;>
    rcases (show r2 = 0 ∨ r2 = 1 by omega) with hr2' | hr2'
  · exfalso
    have n0 : t v0 v1 v2 ≠ v0 := by
      have := ht_hom v0 v1 v2 v1 v0 v0 h01 h01.symm h02.symm
      simpa [h0, hr0'] using this
    have n1 : t v0 v1 v2 ≠ v1 := by
      have := ht_hom v0 v1 v2 v1 v2 v1 h01 h12 h12.symm
      simpa [h1, hr1'] using this
    have n2 : t v0 v1 v2 ≠ v2 := by
      have := ht_hom v0 v1 v2 v2 v2 v0 h02 h12 h02.symm
      simpa [h2, hr2'] using this
    rcases hmem012 with e | e | e <;> [exact n0 e; exact n1 e; exact n2 e]
  · refine ⟨2, fun x => ?_⟩
    rw [ht_eq]
    have hswap : ∀ c a b, t a b c = c := by
      intro c a b
      by_cases hcb : c = b
      · subst hcb; simp [h0, hr0']
      · by_cases hca : c = a
        · subst hca; simp [h1, hr1']
        · by_cases hab : a = b
          · subst hab; simp [h2, hr2']
          · by_contra hne
            set d := t a b c
            by_cases hdb : d = b
            · have hneq := ht_hom a b c d c d (hdb ▸ hab) (Ne.symm hcb) (Ne.symm hne)
              rw [h1 d c] at hneq; simp [hr1'] at hneq
              exact hneq rfl
            · have hneq := ht_hom a b c c d d (Ne.symm hca) (Ne.symm hdb) (Ne.symm hne)
              rw [h0 d c] at hneq; simp [hr0'] at hneq
              exact hneq rfl
    exact hswap (x 2) (x 0) (x 1)
  · refine ⟨1, fun x => ?_⟩
    rw [ht_eq]
    have hmid : ∀ a b c, t a b c = b := by
      intro a b c
      by_cases hba : b = a
      · subst hba; simp [h2, hr2']
      · by_cases hbc : b = c
        · subst hbc; simp [h0, hr0']
        · by_cases hac : a = c
          · subst hac; simp [h1, hr1']
          · by_contra hne
            set d := t a b c
            by_cases hda : d = a
            · have hneq := ht_hom a b c b d d (Ne.symm hba) (Ne.symm hne) (hda ▸ Ne.symm hac)
              rw [h0 d b] at hneq; simp [hr0'] at hneq
              exact hneq rfl
            · have hneq := ht_hom a b c d d b (Ne.symm hda) (Ne.symm hne) (Ne.symm hbc)
              rw [h2 d b] at hneq; simp [hr2'] at hneq
              exact hneq rfl
    exact hmid (x 0) (x 1) (x 2)
  · exfalso
    have n0 : t v0 v1 v2 ≠ v0 := by
      have := ht_hom v0 v1 v2 v1 v0 v0 h01 h01.symm h02.symm
      simpa [h0, hr0'] using this
    have n1 : t v0 v1 v2 ≠ v1 := by
      have := ht_hom v0 v1 v2 v2 v2 v1 h02 h12 h12.symm
      simpa [h2, hr2'] using this
    have n2 : t v0 v1 v2 ≠ v2 := by
      have := ht_hom v0 v1 v2 v1 v2 v1 h01 h12 h12.symm
      simpa [h1, hr1'] using this
    rcases hmem012 with e | e | e <;> [exact n0 e; exact n1 e; exact n2 e]
  · refine ⟨0, fun x => ?_⟩
    rw [ht_eq]
    exact hproj0 (fun a b => by simp [h0, hr0']) (fun a b => by simp [h1, hr1'])
      (fun a b => by simp [h2, hr2']) (x 0) (x 1) (x 2)
  · exfalso
    have n0 : t v0 v1 v2 ≠ v0 := by
      have := ht_hom v0 v1 v2 v2 v2 v0 h02 h12 h02.symm
      simpa [h2, hr2'] using this
    have n1 : t v0 v1 v2 ≠ v1 := by
      have := ht_hom v0 v1 v2 v1 v0 v0 h01 h01.symm h02.symm
      simpa [h0, hr0'] using this
    have n2 : t v0 v1 v2 ≠ v2 := by
      have := ht_hom v0 v1 v2 v2 v0 v0 h02 h01.symm h02.symm
      simpa [h0, hr0'] using this
    rcases hmem012 with e | e | e <;> [exact n0 e; exact n1 e; exact n2 e]
  · exfalso
    have n0 : t v0 v1 v2 ≠ v0 := by
      have := ht_hom v0 v1 v2 v1 v0 v1 h01 h01.symm h12.symm
      simpa [h1, hr1'] using this
    have n1 : t v0 v1 v2 ≠ v1 := by
      have := ht_hom v0 v1 v2 v1 v0 v0 h01 h01.symm h02.symm
      simpa [h0, hr0'] using this
    have n2 : t v0 v1 v2 ≠ v2 := by
      have := ht_hom v0 v1 v2 v2 v2 v0 h02 h12 h02.symm
      simpa [h2, hr2'] using this
    rcases hmem012 with e | e | e <;> [exact n0 e; exact n1 e; exact n2 e]
  · exfalso
    have n0 : t v0 v1 v2 ≠ v0 := by
      have := ht_hom v0 v1 v2 v1 v0 v1 h01 h01.symm h12.symm
      simpa [h1, hr1'] using this
    have n1 : t v0 v1 v2 ≠ v1 := by
      have := ht_hom v0 v1 v2 v2 v2 v1 h02 h12 h12.symm
      simpa [h2, hr2'] using this
    have n2 : t v0 v1 v2 ≠ v2 := by
      have := ht_hom v0 v1 v2 v2 v0 v0 h02 h01.symm h02.symm
      simpa [h0, hr0'] using this
    rcases hmem012 with e | e | e <;> [exact n0 e; exact n1 e; exact n2 e]

private lemma clique_isProjective_ge {k : ℕ} (hk : 3 ≤ k) :
    ∀ m : ℕ, 2 ≤ m → ∀ f : (Fin m → Fin k) → Fin k,
      (∀ x y : Fin m → Fin k, (∀ i, x i ≠ y i) → f x ≠ f y) →
      (∀ v, f (fun _ => v) = v) → ∃ i : Fin m, ∀ x, f x = x i := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro hm f hhom hidem
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm3
    · exact clique_isProjective_two hk f hhom hidem
    · exact clique_isProjective_three hk f hhom hidem
    · have hm2 : 2 ≤ m := by omega
      have hmerge : ∀ (p q : Fin (m + 1)), p ≠ q →
          ∃ c : Fin (m + 1), ∀ x : Fin (m + 1) → Fin k, x p = x q → f x = x c := by
        intro p q hpq
        let e : Fin m ≃ {t : Fin (m + 1) // t ≠ q} :=
          { toFun := fun i => ⟨q.succAbove i, q.succAbove_ne i⟩
            invFun := fun t =>
              if h : t.1.1 < q.1 then ⟨t.1.1, by omega⟩
              else ⟨t.1.1 - 1, by
                have hne : t.1.1 ≠ q.1 := fun heq => t.2 (Fin.ext heq)
                have hlt := t.1.2
                omega⟩
            left_inv := by
              intro i
              have hi := i.2
              have hq := q.2
              by_cases h : i.1 < q.1
              · have hs : (q.succAbove i).1 = i.1 := by
                  simp [Fin.succAbove, Fin.lt_def, h]
                ext
                simp [hs, h]
              · have hs : (q.succAbove i).1 = i.1 + 1 := by
                  simp [Fin.succAbove, Fin.lt_def, h]
                ext
                have hnot : ¬ (i.1 + 1 < q.1) := by omega
                simp [hs, hnot]
            right_inv := by
              intro ⟨t, ht⟩
              have hne : t.1 ≠ q.1 := fun heq => ht (Fin.ext heq)
              have hlt := t.2
              have hq := q.2
              ext
              by_cases h : t.1 < q.1
              · simp [h, Fin.succAbove, Fin.lt_def]
              · have hge : ¬ (t.1 - 1 < q.1) := by omega
                simp [h, Fin.succAbove, Fin.lt_def, hge]
                omega }
        let pull : (Fin m → Fin k) → (Fin (m + 1) → Fin k) := fun y t =>
          if h : t = q then y (e.symm ⟨p, hpq⟩) else y (e.symm ⟨t, h⟩)
        let f' : (Fin m → Fin k) → Fin k := fun y => f (pull y)
        have hf'_hom : ∀ x y : Fin m → Fin k, (∀ i, x i ≠ y i) → f' x ≠ f' y := by
          intro x y hxy
          apply hhom
          intro t
          by_cases h : t = q <;> simp [pull, h, hxy]
        have hf'_idem : ∀ v, f' (fun _ => v) = v := by
          intro v
          have hp : pull (fun _ => v) = fun _ => v := by
            ext t
            by_cases h : t = q <;> simp [pull, h]
          simp [f', hp, hidem]
        rcases ih hm2 f' hf'_hom hf'_idem with ⟨c0, hc0⟩
        refine ⟨(e c0).1, fun x hxpq => ?_⟩
        let y : Fin m → Fin k := fun i => x (e i).1
        have hpull : pull y = x := by
          ext t
          by_cases h : t = q
          · subst h
            simp [pull, y, hxpq]
          · simp [pull, h, y]
        have hval := hc0 y
        simp only [f', hpull] at hval
        exact hval
      let i0 : Fin (m + 1) := ⟨0, by omega⟩
      let i1 : Fin (m + 1) := ⟨1, by omega⟩
      let i2 : Fin (m + 1) := ⟨2, by omega⟩
      let i3 : Fin (m + 1) := ⟨3, by omega⟩
      have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
      have h23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i2, i3] at this
      have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
      have h03 : i0 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i0, i3] at this
      have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
      have h13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; simp [i1, i3] at this
      rcases hmerge i0 i1 h01 with ⟨c0, hc0⟩
      rcases hmerge i2 i3 h23 with ⟨c1, hc1⟩
      let v0 : Fin k := ⟨0, by omega⟩
      let v1 : Fin k := ⟨1, by omega⟩
      have hv01 : v0 ≠ v1 := fun h => by have := congrArg Fin.val h; simp [v0, v1] at this
      have hex_cand : ∃ i r s : Fin (m + 1), r ≠ s ∧ i ≠ r ∧ i ≠ s ∧
          ∀ x : Fin (m + 1) → Fin k, x r = x s → f x = x i := by
        by_cases h : c0 = i0 ∨ c0 = i1
        · have hc1_in : c1 = i0 ∨ c1 = i1 := by
            let x : Fin (m + 1) → Fin k := fun t => if t = i0 ∨ t = i1 then v0 else v1
            have hx01 : x i0 = x i1 := by simp [x]
            have hx23 : x i2 = x i3 := by simp [x, h02.symm, h12.symm, h03.symm, h13.symm]
            have heq : x c0 = x c1 := (hc0 x hx01).symm.trans (hc1 x hx23)
            have hxc0 : x c0 = v0 := by rcases h with rfl | rfl <;> simp [x]
            rw [hxc0] at heq
            by_contra hnot
            simp only [x, hnot, ↓reduceIte] at heq
            exact hv01 heq
          rcases hc1_in with h' | h'
          · exact ⟨i0, i2, i3, h23, h02, h03, fun x hx => h' ▸ hc1 x hx⟩
          · exact ⟨i1, i2, i3, h23, h12, h13, fun x hx => h' ▸ hc1 x hx⟩
        · push Not at h
          exact ⟨c0, i0, i1, h01, h.1, h.2, hc0⟩
      rcases hex_cand with ⟨i, r, s, hrs, hir, his, hbase⟩
      have hall_eq : ∀ p q : Fin (m + 1), p ≠ q →
          ∀ x : Fin (m + 1) → Fin k, x p = x q → f x = x i := by
        intro p q hpq
        rcases hmerge p q hpq with ⟨c, hc⟩
        by_cases hip : i = p
        · subst hip
          have hpair : ∃ u v : Fin (m + 1), u ≠ v ∧ i ≠ u ∧ i ≠ v ∧ u ≠ q ∧ v ≠ q := by
            let s' : Finset (Fin (m + 1)) := (Finset.univ.erase i).erase q
            have hcard : 2 ≤ s'.card := by
              have h1 : (Finset.univ.erase i).card = m := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
                omega
              have h2 : q ∈ Finset.univ.erase i :=
                Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
              rw [show s' = (Finset.univ.erase i).erase q from rfl,
                Finset.card_erase_of_mem h2, h1]
              omega
            rcases Finset.one_lt_card.mp (by omega : 1 < s'.card) with ⟨u, hu, v, hv, huv⟩
            have hu' := Finset.mem_erase.mp hu
            have hu'' := Finset.mem_erase.mp hu'.2
            have hv' := Finset.mem_erase.mp hv
            have hv'' := Finset.mem_erase.mp hv'.2
            exact ⟨u, v, huv, hu''.1.symm, hv''.1.symm, hu'.1, hv'.1⟩
          rcases hpair with ⟨u, v, huv, hiu, hiv, huq, hvq⟩
          rcases hmerge u v huv with ⟨cu, hcu⟩
          have hcu_eq : cu = i := by
            let x : Fin (m + 1) → Fin k := fun t => if t = i then v0 else v1
            have h1 := hbase x (by simp [x, hir.symm, his.symm])
            have h2 := hcu x (by simp [x, hiu.symm, hiv.symm])
            have heq : x cu = v0 := by simpa [x] using h2.symm.trans h1
            by_contra hne
            simp [x, hne] at heq
            exact hv01 heq.symm
          have hc_in : c = i ∨ c = q := by
            let x : Fin (m + 1) → Fin k := fun t => if t = i ∨ t = q then v0 else v1
            have h1 := hcu x (by simp [x, hiu.symm, hiv.symm, huq, hvq])
            have h2 := hc x (by simp [x])
            have heq : x c = v0 := by simpa [x, hcu_eq] using h2.symm.trans h1
            by_contra hnot
            simp only [x, hnot, ↓reduceIte] at heq
            exact hv01 heq.symm
          intro x hxpq
          rw [hc x hxpq]
          rcases hc_in with rfl | rfl
          · rfl
          · exact hxpq.symm
        · by_cases hiq : i = q
          · subst hiq
            have hpair : ∃ u v : Fin (m + 1), u ≠ v ∧ i ≠ u ∧ i ≠ v ∧ u ≠ p ∧ v ≠ p := by
              let s' : Finset (Fin (m + 1)) := (Finset.univ.erase i).erase p
              have hcard : 2 ≤ s'.card := by
                have h1 : (Finset.univ.erase i).card = m := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
                  omega
                have h2 : p ∈ Finset.univ.erase i :=
                  Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩
                rw [show s' = (Finset.univ.erase i).erase p from rfl,
                  Finset.card_erase_of_mem h2, h1]
                omega
              rcases Finset.one_lt_card.mp (by omega : 1 < s'.card) with ⟨u, hu, v, hv, huv⟩
              have hu' := Finset.mem_erase.mp hu
              have hu'' := Finset.mem_erase.mp hu'.2
              have hv' := Finset.mem_erase.mp hv
              have hv'' := Finset.mem_erase.mp hv'.2
              exact ⟨u, v, huv, hu''.1.symm, hv''.1.symm, hu'.1, hv'.1⟩
            rcases hpair with ⟨u, v, huv, hiu, hiv, hup, hvp⟩
            rcases hmerge u v huv with ⟨cu, hcu⟩
            have hcu_eq : cu = i := by
              let x : Fin (m + 1) → Fin k := fun t => if t = i then v0 else v1
              have h1 := hbase x (by simp [x, hir.symm, his.symm])
              have h2 := hcu x (by simp [x, hiu.symm, hiv.symm])
              have heq : x cu = v0 := by simpa [x] using h2.symm.trans h1
              by_contra hne
              simp [x, hne] at heq
              exact hv01 heq.symm
            have hc_in : c = i ∨ c = p := by
              let x : Fin (m + 1) → Fin k := fun t => if t = i ∨ t = p then v0 else v1
              have h1 := hcu x (by simp [x, hiu.symm, hiv.symm, hup, hvp])
              have h2 := hc x (by simp [x])
              have heq : x c = v0 := by simpa [x, hcu_eq] using h2.symm.trans h1
              by_contra hnot
              simp only [x, hnot, ↓reduceIte] at heq
              exact hv01 heq.symm
            intro x hxpq
            rw [hc x hxpq]
            rcases hc_in with rfl | rfl
            · rfl
            · exact hxpq
          · have hc_eq : c = i := by
              let x : Fin (m + 1) → Fin k := fun t => if t = i then v0 else v1
              have h1 := hbase x (by simp [x, hir.symm, his.symm])
              have h2 := hc x (by simp [x, Ne.symm hip, Ne.symm hiq])
              have heq : x c = v0 := by simpa [x] using h2.symm.trans h1
              by_contra hne
              simp [x, hne] at heq
              exact hv01 heq.symm
            intro x hxpq
            rw [hc x hxpq, hc_eq]
      refine ⟨i, fun x => ?_⟩
      by_contra hne
      set d := f x
      by_cases hex : ∃ j : Fin (m + 1), j ≠ i ∧ x j ≠ d
      · rcases hex with ⟨j, hji, hxd⟩
        have hpick : ∀ t : Fin (m + 1), ∃ w : Fin k, w ≠ x t := by
          intro t
          by_cases h0 : x t = v0
          · exact ⟨v1, by rw [h0]; exact hv01.symm⟩
          · exact ⟨v0, Ne.symm h0⟩
        choose w hw using hpick
        let y : Fin (m + 1) → Fin k := fun t => if t = i ∨ t = j then d else w t
        have hxy : ∀ t, x t ≠ y t := by
          intro t
          by_cases h1 : t = i
          · subst h1; simp [y, Ne.symm hne]
          · by_cases h2 : t = j
            · subst h2; simp [y, hxd]
            · simp [y, h1, h2, (hw t).symm]
        have hfy : f y = d := by
          have hyij : y i = y j := by simp [y]
          have := hall_eq i j hji.symm y hyij
          simpa [y] using this
        exact hhom x y hxy hfy.symm
      · push Not at hex
        have hxrs : x r = x s := (hex r hir.symm).trans (hex s his.symm).symm
        exact hne (hbase x hxrs)

private lemma clique_isProjective {k : ℕ} (hk : 3 ≤ k) :
    IsProjective (⊤ : SimpleGraph (Fin k)) := by
  intro m hm f hhom hidem
  exact clique_isProjective_ge hk m hm f (fun x y hxy => hhom x y hxy) hidem

private def ppRel {V : Type} (H : SimpleGraph V) (r : ℕ)
    (edges : List (Fin (r + 2) × Fin (r + 2))) (x y : V) : Prop :=
  ∃ a : Fin (r + 2) → V, a 0 = x ∧ a 1 = y ∧ ∀ e ∈ edges, H.Adj (a e.1) (a e.2)

private lemma ppRel_preserved {V : Type} {H : SimpleGraph V} {m r : ℕ}
    {edges : List (Fin (r + 2) × Fin (r + 2))}
    {f : (Fin m → V) → V}
    (hhom : ∀ x y : Fin m → V, (∀ i, H.Adj (x i) (y i)) → H.Adj (f x) (f y))
    {x y : Fin m → V} (h : ∀ i, ppRel H r edges (x i) (y i)) :
    ppRel H r edges (f x) (f y) := by
  choose a ha0 ha1 hae using h
  refine ⟨fun t => f (fun i => a i t), ?_, ?_, ?_⟩
  · simp [ha0]
  · simp [ha1]
  · intro e he
    exact hhom _ _ (fun i => hae i e he)

private lemma projective_of_pp_neq {V : Type} [Fintype V] {H : SimpleGraph V}
    (h3 : 3 ≤ Fintype.card V) (r : ℕ) (edges : List (Fin (r + 2) × Fin (r + 2)))
    (hiff : ∀ x y : V, ppRel H r edges x y ↔ x ≠ y) : IsProjective H := by
  intro m hm f hhom hidem
  have hneq : ∀ x y : Fin m → V, (∀ i, x i ≠ y i) → f x ≠ f y := by
    intro x y hxy
    exact (hiff _ _).mp (ppRel_preserved hhom (fun i => (hiff _ _).mpr (hxy i)))
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let g : (Fin m → Fin (Fintype.card V)) → Fin (Fintype.card V) :=
    fun x => e (f (fun i => e.symm (x i)))
  have hg_hom : ∀ x y : Fin m → Fin (Fintype.card V), (∀ i, x i ≠ y i) → g x ≠ g y := by
    intro x y hxy
    have h1 := hneq (fun i => e.symm (x i)) (fun i => e.symm (y i))
      (fun i h => hxy i (e.symm.injective h))
    intro h2
    exact h1 (e.injective h2)
  have hg_idem : ∀ v, g (fun _ => v) = v := fun v => by simp [g, hidem]
  rcases clique_isProjective_ge h3 m hm g hg_hom hg_idem with ⟨i, hi⟩
  refine ⟨i, fun x => ?_⟩
  have h1 := hi (fun j => e (x j))
  have h2 : g (fun j => e (x j)) = e (f x) := by simp [g]
  rw [h2] at h1
  exact e.injective h1

private def mkBoolGraph {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hlo : ∀ x, adj x x = false) (hsym : ∀ x y, adj x y = adj y x) : SimpleGraph (Fin n) where
  Adj x y := adj x y = true
  symm := ⟨fun x y h => by rwa [hsym y x]⟩
  loopless := ⟨fun x h => by rw [hlo x] at h; cases h⟩

private instance mkBoolGraph_decidable {n : ℕ} {adj : Fin n → Fin n → Bool} {hlo hsym} :
    DecidableRel (mkBoolGraph adj hlo hsym).Adj :=
  fun x y => inferInstanceAs (Decidable (adj x y = true))

private def vec5 (a0 a1 a2 a3 a4 : Fin 5) : Fin 5 → Fin 5
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4

private def vec6 (a0 a1 a2 a3 a4 a5 : Fin 6) : Fin 6 → Fin 6
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5

private def vec7 (a0 a1 a2 a3 a4 a5 a6 : Fin 7) : Fin 7 → Fin 7
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6

private def vec9 (a0 a1 a2 a3 a4 a5 a6 a7 a8 : Fin 7) : Fin 9 → Fin 7
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8

private def adjC5 (x y : Fin 5) : Bool :=
  (x.1 + 1) % 5 == y.1 || (y.1 + 1) % 5 == x.1

private def graphC5 : SimpleGraph (Fin 5) :=
  mkBoolGraph adjC5 (by decide) (by decide)
private instance graphC5_dec : DecidableRel graphC5.Adj := mkBoolGraph_decidable

private def adjC7 (x y : Fin 7) : Bool :=
  (x.1 + 1) % 7 == y.1 || (y.1 + 1) % 7 == x.1

private def graphC7 : SimpleGraph (Fin 7) :=
  mkBoolGraph adjC7 (by decide) (by decide)
private instance graphC7_dec : DecidableRel graphC7.Adj := mkBoolGraph_decidable

private def adjC7bar (x y : Fin 7) : Bool :=
  x != y && !adjC7 x y

private def graphC7bar : SimpleGraph (Fin 7) :=
  mkBoolGraph adjC7bar (by decide) (by decide)
private instance graphC7bar_dec : DecidableRel graphC7bar.Adj := mkBoolGraph_decidable

private def adjC5p1 (x y : Fin 6) : Bool :=
  if x.1 == 5 || y.1 == 5 then x != y
  else (x.1 + 1) % 5 == y.1 || (y.1 + 1) % 5 == x.1

private def graphC5p1 : SimpleGraph (Fin 6) :=
  mkBoolGraph adjC5p1 (by decide) (by decide)
private instance graphC5p1_dec : DecidableRel graphC5p1.Adj := mkBoolGraph_decidable

private def adjC5p2 (x y : Fin 7) : Bool :=
  if x.1 >= 5 || y.1 >= 5 then x != y
  else (x.1 + 1) % 5 == y.1 || (y.1 + 1) % 5 == x.1

private def graphC5p2 : SimpleGraph (Fin 7) :=
  mkBoolGraph adjC5p2 (by decide) (by decide)
private instance graphC5p2_dec : DecidableRel graphC5p2.Adj := mkBoolGraph_decidable

private def adjSporadic (eu uv cu cv du dv : Bool) (x y : Fin 7) : Bool :=
  let a := min x.1 y.1
  let b := max x.1 y.1
  match a, b with
  | 0, 1 | 1, 2 | 2, 3 | 3, 4 | 0, 4 | 0, 5 | 0, 6 | 1, 5 | 4, 6 => true
  | 4, 5 => eu
  | 5, 6 => uv
  | 2, 5 => cu
  | 2, 6 => cv
  | 3, 5 => du
  | 3, 6 => dv
  | _, _ => false

private def mkSporadic (eu uv cu cv du dv : Bool) : SimpleGraph (Fin 7) :=
  mkBoolGraph (adjSporadic eu uv cu cv du dv)
    (fun ⟨x, hx⟩ => by
      match x with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl)
    (fun x y => by simp [adjSporadic, Nat.min_comm, Nat.max_comm])

private def graphG1 : SimpleGraph (Fin 7) := mkSporadic false false true false false true
private def graphG2 : SimpleGraph (Fin 7) := mkSporadic false false true false true true
private def graphG3 : SimpleGraph (Fin 7) := mkSporadic false false true true true true
private def graphG4 : SimpleGraph (Fin 7) := mkSporadic false true true false false true
private def graphG5 : SimpleGraph (Fin 7) := mkSporadic true false false true true false
private def graphG6 : SimpleGraph (Fin 7) := mkSporadic true false false true true true

private instance mkSporadic_decidable {eu uv cu cv du dv : Bool} :
    DecidableRel (mkSporadic eu uv cu cv du dv).Adj :=
  fun x y => inferInstanceAs (Decidable (adjSporadic eu uv cu cv du dv x y = true))

private instance graphG1_dec : DecidableRel graphG1.Adj := mkSporadic_decidable
private instance graphG2_dec : DecidableRel graphG2.Adj := mkSporadic_decidable
private instance graphG3_dec : DecidableRel graphG3.Adj := mkSporadic_decidable
private instance graphG4_dec : DecidableRel graphG4.Adj := mkSporadic_decidable
private instance graphG5_dec : DecidableRel graphG5.Adj := mkSporadic_decidable
private instance graphG6_dec : DecidableRel graphG6.Adj := mkSporadic_decidable

private def edgesC5 : List (Fin 4 × Fin 4) := [(0, 2), (2, 3), (3, 1)]
private def edgesC7 : List (Fin 6 × Fin 6) := [(0, 2), (2, 3), (3, 4), (4, 5), (5, 1)]
private def edgesP4Apex : List (Fin 5 × Fin 5) :=
  [(0, 2), (2, 3), (3, 1), (4, 0), (4, 2), (4, 3), (4, 1)]
private def edgesP4Apex2 : List (Fin 6 × Fin 6) :=
  [(0, 2), (2, 3), (3, 1), (4, 0), (4, 2), (4, 3), (4, 1),
   (5, 0), (5, 2), (5, 3), (5, 1), (4, 5)]

private def edgesW5_11 : List (Fin 7 × Fin 7) :=
  [(2, 3), (3, 4), (4, 5), (5, 6), (6, 2), (0, 2), (0, 3), (1, 4), (1, 5), (1, 6)]
private def edgesW5_101 : List (Fin 7 × Fin 7) :=
  [(2, 3), (3, 4), (4, 5), (5, 6), (6, 2), (0, 2), (0, 4), (1, 3), (1, 5), (1, 6)]
private def edgesW5_111 : List (Fin 7 × Fin 7) :=
  [(2, 3), (3, 4), (4, 5), (5, 6), (6, 2), (0, 2), (0, 3), (0, 4), (1, 5), (1, 6)]
private def edgesW5_1011 : List (Fin 7 × Fin 7) :=
  [(2, 3), (3, 4), (4, 5), (5, 6), (6, 2), (0, 2), (0, 3), (0, 5), (1, 4), (1, 6)]
private def edgesW7_10011 : List (Fin 9 × Fin 9) :=
  [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 2),
   (0, 2), (0, 3), (0, 6), (1, 4), (1, 5), (1, 7), (1, 8)]
private def edgesW7_1011 : List (Fin 9 × Fin 9) :=
  [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 2),
   (0, 2), (0, 3), (0, 5), (1, 4), (1, 6), (1, 7), (1, 8)]

private lemma c5_isProjective : IsProjective graphC5 := by
  apply projective_of_pp_neq (by simp) 2 edgesC5
  intro x y
  constructor
  · rintro ⟨a, ha0, ha1, hae⟩
    intro hxy
    subst hxy
    have h02 : adjC5 x (a 2) = true := ha0 ▸ hae (0, 2) (by decide)
    have h23 : adjC5 (a 2) (a 3) = true := hae (2, 3) (by decide)
    have h30 : adjC5 (a 3) x = true := ha1 ▸ hae (3, 1) (by decide)
    have hno : ∀ u v w : Fin 5, ¬ (adjC5 u v = true ∧ adjC5 v w = true ∧ adjC5 w u = true) := by
      decide
    exact hno x (a 2) (a 3) ⟨h02, h23, h30⟩
  · intro hxy
    let d : ℕ := (y.1 + 5 - x.1) % 5
    let w : Fin 4 → Fin 5 :=
      if d = 1 then fun
        | 0 => x | 1 => y | 2 => y | 3 => x
      else if d = 2 then fun
        | 0 => x | 1 => y | 2 => ⟨(x.1 + 4) % 5, by omega⟩ | 3 => ⟨(x.1 + 3) % 5, by omega⟩
      else if d = 3 then fun
        | 0 => x | 1 => y | 2 => ⟨(x.1 + 1) % 5, by omega⟩ | 3 => ⟨(x.1 + 2) % 5, by omega⟩
      else fun
        | 0 => x | 1 => y | 2 => y | 3 => x
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [w]; split_ifs <;> rfl
    · simp only [w]; split_ifs <;> rfl
    · intro e he
      have hall : ∀ u v : Fin 5, u ≠ v →
          let dd := (v.1 + 5 - u.1) % 5
          let ww : Fin 4 → Fin 5 :=
            if dd = 1 then fun | 0 => u | 1 => v | 2 => v | 3 => u
            else if dd = 2 then fun
              | 0 => u | 1 => v | 2 => ⟨(u.1 + 4) % 5, by omega⟩
              | 3 => ⟨(u.1 + 3) % 5, by omega⟩
            else if dd = 3 then fun
              | 0 => u | 1 => v | 2 => ⟨(u.1 + 1) % 5, by omega⟩
              | 3 => ⟨(u.1 + 2) % 5, by omega⟩
            else fun | 0 => u | 1 => v | 2 => v | 3 => u
          ∀ e' ∈ edgesC5, adjC5 (ww e'.1) (ww e'.2) = true := by decide
      exact hall x y hxy e he

private lemma c7_isProjective : IsProjective graphC7 := by
  apply projective_of_pp_neq (by simp) 4 edgesC7
  intro x y
  constructor
  · rintro ⟨a, ha0, ha1, hae⟩
    intro hxy
    subst hxy
    have hstep : ∀ u v : Fin 7, adjC7 u v = true →
        (v.1 + 7 - u.1) % 7 = 1 ∨ (v.1 + 7 - u.1) % 7 = 6 := by decide
    have h02 := hstep x (a 2) (ha0 ▸ hae (0, 2) (by decide))
    have h23 := hstep (a 2) (a 3) (hae (2, 3) (by decide))
    have h34 := hstep (a 3) (a 4) (hae (3, 4) (by decide))
    have h45 := hstep (a 4) (a 5) (hae (4, 5) (by decide))
    have h50 := hstep (a 5) x (ha1 ▸ hae (5, 1) (by decide))
    omega
  · intro hxy
    let d : ℕ := (y.1 + 7 - x.1) % 7
    let add7 (k : ℕ) : Fin 7 := ⟨(x.1 + k) % 7, by omega⟩
    let w : Fin 6 → Fin 7 :=
      if d = 1 then fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => y | 5 => x
      else if d = 2 then fun
        | 0 => x | 1 => y | 2 => add7 6 | 3 => add7 5 | 4 => add7 4 | 5 => add7 3
      else if d = 3 then fun
        | 0 => x | 1 => y | 2 => add7 1 | 3 => add7 2 | 4 => y | 5 => add7 2
      else if d = 4 then fun
        | 0 => x | 1 => y | 2 => add7 6 | 3 => add7 5 | 4 => y | 5 => add7 5
      else if d = 5 then fun
        | 0 => x | 1 => y | 2 => add7 1 | 3 => add7 2 | 4 => add7 3 | 5 => add7 4
      else fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => y | 5 => x
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [w]; split_ifs <;> rfl
    · simp only [w]; split_ifs <;> rfl
    · intro e he
      have hall : ∀ u v : Fin 7, u ≠ v →
          let dd := (v.1 + 7 - u.1) % 7
          let a7 (k : ℕ) : Fin 7 := ⟨(u.1 + k) % 7, by omega⟩
          let ww : Fin 6 → Fin 7 :=
            if dd = 1 then fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => v | 5 => u
            else if dd = 2 then fun
              | 0 => u | 1 => v | 2 => a7 6 | 3 => a7 5 | 4 => a7 4 | 5 => a7 3
            else if dd = 3 then fun
              | 0 => u | 1 => v | 2 => a7 1 | 3 => a7 2 | 4 => v | 5 => a7 2
            else if dd = 4 then fun
              | 0 => u | 1 => v | 2 => a7 6 | 3 => a7 5 | 4 => v | 5 => a7 5
            else if dd = 5 then fun
              | 0 => u | 1 => v | 2 => a7 1 | 3 => a7 2 | 4 => a7 3 | 5 => a7 4
            else fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => v | 5 => u
          ∀ e' ∈ edgesC7, adjC7 (ww e'.1) (ww e'.2) = true := by decide
      exact hall x y hxy e he

private def nxt7 (s : Fin 7) : Fin 7 := ⟨(s.1 + 1) % 7, by omega⟩

private lemma c7bar_isProjective : IsProjective graphC7bar := by
  apply projective_of_pp_neq (by simp) 3 edgesP4Apex
  intro x y
  constructor
  · rintro ⟨a, ha0, ha1, hae⟩
    intro hxy
    subst hxy
    have h02 : adjC7bar x (a 2) = true := ha0 ▸ hae (0, 2) (by decide)
    have h23 : adjC7bar (a 2) (a 3) = true := hae (2, 3) (by decide)
    have h30 : adjC7bar (a 3) x = true := ha1 ▸ hae (3, 1) (by decide)
    have h40 : adjC7bar (a 4) x = true := ha0 ▸ hae (4, 0) (by decide)
    have h42 : adjC7bar (a 4) (a 2) = true := hae (4, 2) (by decide)
    have h43 : adjC7bar (a 4) (a 3) = true := hae (4, 3) (by decide)
    have hno : ∀ u v w z : Fin 7,
        ¬ (adjC7bar u v = true ∧ adjC7bar v w = true ∧ adjC7bar w u = true ∧
           adjC7bar z u = true ∧ adjC7bar z v = true ∧ adjC7bar z w = true) := by
      intro u v w z ⟨h1, h2, h3, h4, h5, h6⟩
      have hdisj : ∀ s t : Fin 7, adjC7bar s t = true →
          s ≠ t ∧ s ≠ nxt7 t ∧ nxt7 s ≠ t ∧ nxt7 s ≠ nxt7 t := by decide
      have hsn : ∀ s : Fin 7, s ≠ nxt7 s := by decide
      have d1 := hdisj _ _ h1; have d2 := hdisj _ _ h2; have d3 := hdisj _ _ h3
      have d4 := hdisj _ _ h4; have d5 := hdisj _ _ h5; have d6 := hdisj _ _ h6
      let S : Finset (Fin 7) := {u, nxt7 u, v, nxt7 v, w, nxt7 w, z, nxt7 z}
      have hc : S.card = 8 := by
        simp [S, Finset.card_insert_of_notMem, hsn,
          d1.1, d1.2.1, d1.2.2.1, d1.2.2.2,
          d2.1, d2.2.1, d2.2.2.1, d2.2.2.2,
          d3.1.symm, d3.2.1.symm, d3.2.2.1.symm, d3.2.2.2.symm,
          d4.1.symm, d4.2.1.symm, d4.2.2.1.symm, d4.2.2.2.symm,
          d5.1.symm, d5.2.1.symm, d5.2.2.1.symm, d5.2.2.2.symm,
          d6.1.symm, d6.2.1.symm, d6.2.2.1.symm, d6.2.2.2.symm]
      have hle : S.card ≤ 7 := by
        simpa using Finset.card_le_univ S
      omega
    exact hno x (a 2) (a 3) (a 4) ⟨h02, h23, h30, h40, h42, h43⟩
  · intro hxy
    let d : ℕ := (y.1 + 7 - x.1) % 7
    let a7 (k : ℕ) : Fin 7 := ⟨(x.1 + k) % 7, by omega⟩
    let w : Fin 5 → Fin 7 :=
      if d = 1 then fun | 0 => x | 1 => y | 2 => a7 2 | 3 => a7 6 | 4 => a7 4
      else if d = 2 then fun | 0 => x | 1 => y | 2 => a7 2 | 3 => x | 4 => a7 4
      else if d = 3 then fun | 0 => x | 1 => y | 2 => a7 2 | 3 => x | 4 => a7 5
      else if d = 4 then fun | 0 => x | 1 => y | 2 => a7 4 | 3 => x | 4 => a7 2
      else if d = 5 then fun | 0 => x | 1 => y | 2 => a7 4 | 3 => x | 4 => a7 2
      else fun | 0 => x | 1 => y | 2 => a7 5 | 3 => a7 1 | 4 => a7 3
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [w]; split_ifs <;> rfl
    · simp only [w]; split_ifs <;> rfl
    · intro e he
      have hall : ∀ u v : Fin 7, u ≠ v →
          let dd := (v.1 + 7 - u.1) % 7
          let s7 (k : ℕ) : Fin 7 := ⟨(u.1 + k) % 7, by omega⟩
          let ww : Fin 5 → Fin 7 :=
            if dd = 1 then fun | 0 => u | 1 => v | 2 => s7 2 | 3 => s7 6 | 4 => s7 4
            else if dd = 2 then fun | 0 => u | 1 => v | 2 => s7 2 | 3 => u | 4 => s7 4
            else if dd = 3 then fun | 0 => u | 1 => v | 2 => s7 2 | 3 => u | 4 => s7 5
            else if dd = 4 then fun | 0 => u | 1 => v | 2 => s7 4 | 3 => u | 4 => s7 2
            else if dd = 5 then fun | 0 => u | 1 => v | 2 => s7 4 | 3 => u | 4 => s7 2
            else fun | 0 => u | 1 => v | 2 => s7 5 | 3 => s7 1 | 4 => s7 3
          ∀ e' ∈ edgesP4Apex, adjC7bar (ww e'.1) (ww e'.2) = true := by decide
      exact hall x y hxy e he

private lemma c5p1_isProjective : IsProjective graphC5p1 := by
  apply projective_of_pp_neq (by simp) 3 edgesP4Apex
  intro x y
  constructor
  · rintro ⟨a, ha0, ha1, hae⟩
    intro hxy
    subst hxy
    have h02 : adjC5p1 x (a 2) = true := ha0 ▸ hae (0, 2) (by decide)
    have h23 : adjC5p1 (a 2) (a 3) = true := hae (2, 3) (by decide)
    have h30 : adjC5p1 (a 3) x = true := ha1 ▸ hae (3, 1) (by decide)
    have h40 : adjC5p1 (a 4) x = true := ha0 ▸ hae (4, 0) (by decide)
    have h42 : adjC5p1 (a 4) (a 2) = true := hae (4, 2) (by decide)
    have h43 : adjC5p1 (a 4) (a 3) = true := hae (4, 3) (by decide)
    have hno : ∀ u v w z : Fin 6,
        ¬ (adjC5p1 u v = true ∧ adjC5p1 v w = true ∧ adjC5p1 w u = true ∧
           adjC5p1 z u = true ∧ adjC5p1 z v = true ∧ adjC5p1 z w = true) := by
      intro u v w z ⟨h1, h2, h3, h4, h5, h6⟩
      have hd : ∀ s t : Fin 6, adjC5p1 s t = true → s.1 < 5 → t.1 < 5 →
          (s.1 + 1) % 5 = t.1 ∨ (t.1 + 1) % 5 = s.1 := by decide
      have hne : ∀ s t : Fin 6, adjC5p1 s t = true → s.1 ≠ t.1 := by decide
      have hu := u.2; have hv := v.2; have hw := w.2; have hz := z.2
      have n1 := hne _ _ h1; have n2 := hne _ _ h2; have n3 := hne _ _ h3
      have n4 := hne _ _ h4; have n5 := hne _ _ h5; have n6 := hne _ _ h6
      by_cases hu5 : u.1 = 5
      · have a1 := hd _ _ h2 (by omega) (by omega)
        have a2 := hd _ _ h5 (by omega) (by omega)
        have a3 := hd _ _ h6 (by omega) (by omega)
        omega
      · by_cases hv5 : v.1 = 5
        · have a1 := hd _ _ h3 (by omega) (by omega)
          have a2 := hd _ _ h4 (by omega) (by omega)
          have a3 := hd _ _ h6 (by omega) (by omega)
          omega
        · by_cases hw5 : w.1 = 5
          · have a1 := hd _ _ h1 (by omega) (by omega)
            have a2 := hd _ _ h4 (by omega) (by omega)
            have a3 := hd _ _ h5 (by omega) (by omega)
            omega
          · have a1 := hd _ _ h1 (by omega) (by omega)
            have a2 := hd _ _ h2 (by omega) (by omega)
            have a3 := hd _ _ h3 (by omega) (by omega)
            omega
    exact hno x (a 2) (a 3) (a 4) ⟨h02, h23, h30, h40, h42, h43⟩
  · intro hxy
    let a5 (u : Fin 6) (k : ℕ) : Fin 6 := ⟨(u.1 + k) % 5, by omega⟩
    let w : Fin 5 → Fin 6 :=
      if x.1 = 5 then fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => a5 y 1
      else if y.1 = 5 then fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => a5 x 1
      else if (y.1 + 5 - x.1) % 5 = 1 ∨ (y.1 + 5 - x.1) % 5 = 4 then
        fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => 5
      else if (y.1 + 5 - x.1) % 5 = 2 then
        fun | 0 => x | 1 => y | 2 => a5 x 4 | 3 => a5 x 3 | 4 => 5
      else fun | 0 => x | 1 => y | 2 => a5 x 1 | 3 => a5 x 2 | 4 => 5
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [w]; split_ifs <;> rfl
    · simp only [w]; split_ifs <;> rfl
    · intro e he
      have hall : ∀ u v : Fin 6, u ≠ v →
          let s5 (z : Fin 6) (k : ℕ) : Fin 6 := ⟨(z.1 + k) % 5, by omega⟩
          let ww : Fin 5 → Fin 6 :=
            if u.1 = 5 then fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => s5 v 1
            else if v.1 = 5 then fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => s5 u 1
            else if (v.1 + 5 - u.1) % 5 = 1 ∨ (v.1 + 5 - u.1) % 5 = 4 then
              fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => 5
            else if (v.1 + 5 - u.1) % 5 = 2 then
              fun | 0 => u | 1 => v | 2 => s5 u 4 | 3 => s5 u 3 | 4 => 5
            else fun | 0 => u | 1 => v | 2 => s5 u 1 | 3 => s5 u 2 | 4 => 5
          ∀ e' ∈ edgesP4Apex, adjC5p1 (ww e'.1) (ww e'.2) = true := by decide
      exact hall x y hxy e he

private lemma c5p2_isProjective : IsProjective graphC5p2 := by
  apply projective_of_pp_neq (by simp) 4 edgesP4Apex2
  intro x y
  constructor
  · rintro ⟨a, ha0, ha1, hae⟩
    intro hxy
    subst hxy
    have h02 : adjC5p2 x (a 2) = true := ha0 ▸ hae (0, 2) (by decide)
    have h23 : adjC5p2 (a 2) (a 3) = true := hae (2, 3) (by decide)
    have h30 : adjC5p2 (a 3) x = true := ha1 ▸ hae (3, 1) (by decide)
    have h40 : adjC5p2 (a 4) x = true := ha0 ▸ hae (4, 0) (by decide)
    have h42 : adjC5p2 (a 4) (a 2) = true := hae (4, 2) (by decide)
    have h43 : adjC5p2 (a 4) (a 3) = true := hae (4, 3) (by decide)
    have h50 : adjC5p2 (a 5) x = true := ha0 ▸ hae (5, 0) (by decide)
    have h52 : adjC5p2 (a 5) (a 2) = true := hae (5, 2) (by decide)
    have h53 : adjC5p2 (a 5) (a 3) = true := hae (5, 3) (by decide)
    have h45 : adjC5p2 (a 4) (a 5) = true := hae (4, 5) (by decide)
    have hno5 : ∀ u v w : Fin 7, u.1 < 5 → v.1 < 5 → w.1 < 5 →
        ¬ (adjC5p2 u v = true ∧ adjC5p2 v w = true ∧ adjC5p2 w u = true) := by decide
    have hcard : ({x, a 2, a 3, a 4, a 5} : Finset (Fin 7)).card = 5 := by
      have hne : ∀ s t : Fin 7, adjC5p2 s t = true → s ≠ t := fun s t h e => by
        subst e; exact graphC5p2.loopless.irrefl s h
      have h02' := hne _ _ h02
      have h03' := (hne _ _ h30).symm
      have h04' := (hne _ _ h40).symm
      have h05' := (hne _ _ h50).symm
      have h23' := hne _ _ h23
      have h24' := (hne _ _ h42).symm
      have h25' := (hne _ _ h52).symm
      have h34' := (hne _ _ h43).symm
      have h35' := (hne _ _ h53).symm
      have h45' := hne _ _ h45
      simp [Finset.card_insert_of_notMem, h02', h03', h04', h05', h23', h24', h25',
        h34', h35', h45']
    let S : Finset (Fin 7) := {x, a 2, a 3, a 4, a 5}
    have hScard : S.card = 5 := hcard
    let T : Finset (Fin 7) := S.filter (fun z => z.1 < 5)
    have hS5 : (S \ T).card ≤ 2 := by
      have hsub : S \ T ⊆ ({5, 6} : Finset (Fin 7)) := by
        intro z hz
        simp only [Finset.mem_sdiff, T, Finset.mem_filter, not_and, not_lt] at hz
        have hge := hz.2 hz.1
        have hlt := z.2
        have h56 : z = 5 ∨ z = 6 := by
          rcases (show z.1 = 5 ∨ z.1 = 6 by omega) with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h
        simp [h56]
      exact (Finset.card_le_card hsub).trans (by decide)
    have hT3 : 3 ≤ T.card := by
      have hu := Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun z : Fin 7 => z.1 < 5) S)
      have hsum : T.card + (S \ T).card = S.card := by rw [add_comm]; exact hu
      omega
    rcases Finset.two_lt_card.mp (by omega : 2 < T.card) with ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have hw' := Finset.mem_filter.mp hw
    have hadjS : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → adjC5p2 p q = true := by
      have hsym : ∀ u v, adjC5p2 u v = true → adjC5p2 v u = true :=
        fun u v h => graphC5p2.symm.symm u v h
      intro p hp q hq hpq
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact absurd rfl hpq
        | exact h02 | exact hsym _ _ h02
        | exact h23 | exact hsym _ _ h23
        | exact h30 | exact hsym _ _ h30
        | exact h40 | exact hsym _ _ h40
        | exact h42 | exact hsym _ _ h42
        | exact h43 | exact hsym _ _ h43
        | exact h50 | exact hsym _ _ h50
        | exact h52 | exact hsym _ _ h52
        | exact h53 | exact hsym _ _ h53
        | exact h45 | exact hsym _ _ h45
    exact hno5 u v w hu'.2 hv'.2 hw'.2
      ⟨hadjS u hu'.1 v hv'.1 huv, hadjS v hv'.1 w hw'.1 hvw, hadjS w hw'.1 u hu'.1 huw.symm⟩
  · intro hxy
    let a5 (u : Fin 7) (k : ℕ) : Fin 7 := ⟨(u.1 + k) % 5, by omega⟩
    let w : Fin 6 → Fin 7 :=
      if x.1 ≥ 5 ∧ y.1 ≥ 5 then fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => 0 | 5 => 1
      else if x.1 = 5 then fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => a5 y 1 | 5 => 6
      else if x.1 = 6 then fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => a5 y 1 | 5 => 5
      else if y.1 = 5 then fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => a5 x 1 | 5 => 6
      else if y.1 = 6 then fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => a5 x 1 | 5 => 5
      else if (y.1 + 5 - x.1) % 5 = 1 ∨ (y.1 + 5 - x.1) % 5 = 4 then
        fun | 0 => x | 1 => y | 2 => y | 3 => x | 4 => 5 | 5 => 6
      else if (y.1 + 5 - x.1) % 5 = 2 then
        fun | 0 => x | 1 => y | 2 => a5 x 4 | 3 => a5 x 3 | 4 => 5 | 5 => 6
      else fun | 0 => x | 1 => y | 2 => a5 x 1 | 3 => a5 x 2 | 4 => 5 | 5 => 6
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [w]; split_ifs <;> rfl
    · simp only [w]; split_ifs <;> rfl
    · intro e he
      have hall : ∀ u v : Fin 7, u ≠ v →
          let s5 (z : Fin 7) (k : ℕ) : Fin 7 := ⟨(z.1 + k) % 5, by omega⟩
          let ww : Fin 6 → Fin 7 :=
            if u.1 ≥ 5 ∧ v.1 ≥ 5 then fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => 0 | 5 => 1
            else if u.1 = 5 then fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => s5 v 1 | 5 => 6
            else if u.1 = 6 then fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => s5 v 1 | 5 => 5
            else if v.1 = 5 then fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => s5 u 1 | 5 => 6
            else if v.1 = 6 then fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => s5 u 1 | 5 => 5
            else if (v.1 + 5 - u.1) % 5 = 1 ∨ (v.1 + 5 - u.1) % 5 = 4 then
              fun | 0 => u | 1 => v | 2 => v | 3 => u | 4 => 5 | 5 => 6
            else if (v.1 + 5 - u.1) % 5 = 2 then
              fun | 0 => u | 1 => v | 2 => s5 u 4 | 3 => s5 u 3 | 4 => 5 | 5 => 6
            else fun | 0 => u | 1 => v | 2 => s5 u 1 | 3 => s5 u 2 | 4 => 5 | 5 => 6
          ∀ e' ∈ edgesP4Apex2, adjC5p2 (ww e'.1) (ww e'.2) = true := by decide
      exact hall x y hxy e he

private lemma bool_ne_step {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma no_w5_of_bipartite_nbr {H : SimpleGraph (Fin 7)} {x : Fin 7}
    (hbip : ∃ c : Fin 7 → Bool, ∀ u v, H.Adj x u → H.Adj x v → H.Adj u v → c u ≠ c v)
    (a : Fin 7 → Fin 7)
    (hcyc : H.Adj (a 2) (a 3) ∧ H.Adj (a 3) (a 4) ∧ H.Adj (a 4) (a 5) ∧
            H.Adj (a 5) (a 6) ∧ H.Adj (a 6) (a 2))
    (hall : H.Adj x (a 2) ∧ H.Adj x (a 3) ∧ H.Adj x (a 4) ∧ H.Adj x (a 5) ∧ H.Adj x (a 6)) :
    False := by
  rcases hbip with ⟨c, hc⟩
  have h23 := hc _ _ hall.1 hall.2.1 hcyc.1
  have h34 := hc _ _ hall.2.1 hall.2.2.1 hcyc.2.1
  have h45 := hc _ _ hall.2.2.1 hall.2.2.2.1 hcyc.2.2.1
  have h56 := hc _ _ hall.2.2.2.1 hall.2.2.2.2 hcyc.2.2.2.1
  have h62 := hc _ _ hall.2.2.2.2 hall.1 hcyc.2.2.2.2
  have h24 := bool_ne_step h23 h34
  have h46 := bool_ne_step h45 h56
  exact h62 (h24.trans h46).symm

private lemma no_w7_of_bipartite_nbr {H : SimpleGraph (Fin 7)} {x : Fin 7}
    (hbip : ∃ c : Fin 7 → Bool, ∀ u v, H.Adj x u → H.Adj x v → H.Adj u v → c u ≠ c v)
    (a : Fin 9 → Fin 7)
    (hcyc : H.Adj (a 2) (a 3) ∧ H.Adj (a 3) (a 4) ∧ H.Adj (a 4) (a 5) ∧
            H.Adj (a 5) (a 6) ∧ H.Adj (a 6) (a 7) ∧ H.Adj (a 7) (a 8) ∧ H.Adj (a 8) (a 2))
    (hall : H.Adj x (a 2) ∧ H.Adj x (a 3) ∧ H.Adj x (a 4) ∧ H.Adj x (a 5) ∧
            H.Adj x (a 6) ∧ H.Adj x (a 7) ∧ H.Adj x (a 8)) :
    False := by
  rcases hbip with ⟨c, hc⟩
  have h23 := hc _ _ hall.1 hall.2.1 hcyc.1
  have h34 := hc _ _ hall.2.1 hall.2.2.1 hcyc.2.1
  have h45 := hc _ _ hall.2.2.1 hall.2.2.2.1 hcyc.2.2.1
  have h56 := hc _ _ hall.2.2.2.1 hall.2.2.2.2.1 hcyc.2.2.2.1
  have h67 := hc _ _ hall.2.2.2.2.1 hall.2.2.2.2.2.1 hcyc.2.2.2.2.1
  have h78 := hc _ _ hall.2.2.2.2.2.1 hall.2.2.2.2.2.2 hcyc.2.2.2.2.2.1
  have h82 := hc _ _ hall.2.2.2.2.2.2 hall.1 hcyc.2.2.2.2.2.2
  have h24 := bool_ne_step h23 h34
  have h46 := bool_ne_step h45 h56
  have h68 := bool_ne_step h67 h78
  exact h82 ((h24.trans h46).trans h68).symm

private def maskCol (masks : Fin 7 → ℕ) (x u : Fin 7) : Bool :=
  (masks x >>> u.1) % 2 == 1


private def witG1 (x y : Fin 7) : Fin 7 → Fin 7 :=
  match x.1, y.1 with
  | 0, 1 => vec7 0 1 1 5 1 0 5
  | 0, 4 => vec7 0 4 4 6 4 0 6
  | 0, 5 => vec7 0 5 5 1 5 0 1
  | 0, 6 => vec7 0 6 6 4 6 0 4
  | 1, 0 => vec7 1 0 0 5 0 1 5
  | 1, 4 => vec7 1 4 0 5 2 3 6
  | 1, 5 => vec7 1 5 5 0 5 0 1
  | 1, 6 => vec7 1 6 0 5 2 3 4
  | 4, 0 => vec7 4 0 0 6 0 1 5
  | 4, 1 => vec7 4 1 0 6 3 2 5
  | 4, 5 => vec7 4 5 0 6 3 2 1
  | 4, 6 => vec7 4 6 6 0 6 0 4
  | 5, 0 => vec7 5 0 0 1 0 1 5
  | 5, 1 => vec7 5 1 1 0 1 0 5
  | 5, 4 => vec7 5 4 0 1 2 3 6
  | 5, 6 => vec7 5 6 0 1 2 3 4
  | 6, 0 => vec7 6 0 0 4 0 1 5
  | 6, 1 => vec7 6 1 0 4 3 2 5
  | 6, 4 => vec7 6 4 4 0 4 0 6
  | 6, 5 => vec7 6 5 0 4 3 2 1
  | _, _ => fun _ => 0

private def witG2 (x y : Fin 7) : Fin 9 → Fin 7 :=
  match x.1, y.1 with
  | 0, 1 => vec9 0 1 1 5 0 5 1 0 5
  | 0, 2 => vec9 0 2 4 6 3 5 1 5 3
  | 0, 3 => vec9 0 3 1 5 2 5 1 2 5
  | 0, 4 => vec9 0 4 1 5 0 6 4 6 0
  | 0, 5 => vec9 0 5 1 5 0 1 5 1 0
  | 0, 6 => vec9 0 6 1 5 0 4 6 4 0
  | 1, 0 => vec9 1 0 0 5 1 5 0 1 5
  | 1, 2 => vec9 1 2 0 5 1 5 0 1 5
  | 1, 3 => vec9 1 3 0 5 2 5 0 4 6
  | 1, 4 => vec9 1 4 2 5 0 6 0 6 3
  | 1, 5 => vec9 1 5 0 5 0 1 5 0 1
  | 1, 6 => vec9 1 6 2 5 0 4 0 4 3
  | 2, 0 => vec9 2 0 3 5 1 5 3 4 6
  | 2, 1 => vec9 2 1 1 5 0 5 1 0 5
  | 2, 3 => vec9 2 3 1 5 2 5 1 2 5
  | 2, 4 => vec9 2 4 1 5 0 6 3 6 0
  | 2, 5 => vec9 2 5 1 5 0 1 5 1 0
  | 2, 6 => vec9 2 6 1 5 0 4 3 4 0
  | 3, 0 => vec9 3 0 2 5 1 5 2 1 5
  | 3, 1 => vec9 3 1 4 6 0 5 2 5 0
  | 3, 2 => vec9 3 2 2 5 1 5 2 1 5
  | 3, 4 => vec9 3 4 2 5 0 6 4 6 3
  | 3, 5 => vec9 3 5 2 5 0 1 5 0 1
  | 3, 6 => vec9 3 6 2 5 0 4 6 4 3
  | 4, 0 => vec9 4 0 0 6 4 6 0 1 5
  | 4, 1 => vec9 4 1 0 6 0 5 3 2 5
  | 4, 2 => vec9 4 2 0 6 3 5 0 1 5
  | 4, 3 => vec9 4 3 0 6 4 6 0 4 6
  | 4, 5 => vec9 4 5 0 6 3 2 3 2 1
  | 4, 6 => vec9 4 6 0 6 0 4 6 0 4
  | 5, 0 => vec9 5 0 0 1 5 1 0 1 5
  | 5, 1 => vec9 5 1 0 1 0 5 1 0 5
  | 5, 2 => vec9 5 2 0 1 5 1 0 1 5
  | 5, 3 => vec9 5 3 0 1 2 5 0 4 6
  | 5, 4 => vec9 5 4 1 2 3 6 0 6 0
  | 5, 6 => vec9 5 6 1 2 3 4 0 4 0
  | 6, 0 => vec9 6 0 0 4 6 4 0 1 5
  | 6, 1 => vec9 6 1 0 4 0 5 3 2 5
  | 6, 2 => vec9 6 2 0 4 3 5 0 1 5
  | 6, 3 => vec9 6 3 0 4 6 4 0 4 6
  | 6, 4 => vec9 6 4 0 4 0 6 4 0 6
  | 6, 5 => vec9 6 5 0 4 3 2 3 2 1
  | _, _ => fun _ => 0

private def witG3 (x y : Fin 7) : Fin 7 → Fin 7 :=
  match x.1, y.1 with
  | 0, 1 => vec7 0 1 1 5 0 5 0
  | 0, 2 => vec7 0 2 4 6 3 5 3
  | 0, 3 => vec7 0 3 1 5 2 5 2
  | 0, 4 => vec7 0 4 1 5 0 6 0
  | 0, 5 => vec7 0 5 1 5 0 1 0
  | 0, 6 => vec7 0 6 1 5 0 4 0
  | 1, 0 => vec7 1 0 0 5 1 5 1
  | 1, 2 => vec7 1 2 0 5 1 5 1
  | 1, 3 => vec7 1 3 0 5 2 6 4
  | 1, 4 => vec7 1 4 2 5 0 6 3
  | 1, 5 => vec7 1 5 0 5 1 0 1
  | 1, 6 => vec7 1 6 0 5 2 3 4
  | 2, 0 => vec7 2 0 3 6 4 6 4
  | 2, 1 => vec7 2 1 1 5 0 5 0
  | 2, 3 => vec7 2 3 1 5 2 5 2
  | 2, 4 => vec7 2 4 1 5 0 6 0
  | 2, 5 => vec7 2 5 1 5 0 1 0
  | 2, 6 => vec7 2 6 1 5 0 4 0
  | 3, 0 => vec7 3 0 2 5 1 5 1
  | 3, 1 => vec7 3 1 4 6 0 5 0
  | 3, 2 => vec7 3 2 2 5 1 5 1
  | 3, 4 => vec7 3 4 2 5 0 6 3
  | 3, 5 => vec7 3 5 2 5 1 0 1
  | 3, 6 => vec7 3 6 2 5 0 4 3
  | 4, 0 => vec7 4 0 0 6 4 6 4
  | 4, 1 => vec7 4 1 3 6 0 5 2
  | 4, 2 => vec7 4 2 0 6 3 5 1
  | 4, 3 => vec7 4 3 0 6 2 6 4
  | 4, 5 => vec7 4 5 0 6 3 2 1
  | 4, 6 => vec7 4 6 0 6 2 3 4
  | 5, 0 => vec7 5 0 0 1 5 1 5
  | 5, 1 => vec7 5 1 0 1 5 0 5
  | 5, 2 => vec7 5 2 0 1 5 1 5
  | 5, 3 => vec7 5 3 0 1 2 6 4
  | 5, 4 => vec7 5 4 1 2 3 6 0
  | 5, 6 => vec7 5 6 0 1 2 3 4
  | 6, 0 => vec7 6 0 0 4 6 4 6
  | 6, 1 => vec7 6 1 2 3 5 0 5
  | 6, 2 => vec7 6 2 0 4 3 5 1
  | 6, 3 => vec7 6 3 0 4 6 2 5
  | 6, 4 => vec7 6 4 0 4 6 0 6
  | 6, 5 => vec7 6 5 0 4 3 2 1
  | _, _ => fun _ => 0

private def witG4 (x y : Fin 7) : Fin 9 → Fin 7 :=
  match x.1, y.1 with
  | 0, 1 => vec9 0 1 1 5 0 1 0 5 0
  | 0, 2 => vec9 0 2 6 4 3 6 5 1 5
  | 0, 3 => vec9 0 3 5 1 2 5 6 4 6
  | 0, 4 => vec9 0 4 1 5 0 1 0 6 0
  | 0, 5 => vec9 0 5 1 5 0 1 0 1 0
  | 0, 6 => vec9 0 6 1 5 0 1 0 4 0
  | 1, 0 => vec9 1 0 0 5 1 0 1 5 1
  | 1, 2 => vec9 1 2 0 5 1 0 1 5 1
  | 1, 3 => vec9 1 3 0 5 2 5 6 4 6
  | 1, 4 => vec9 1 4 0 5 0 5 6 0 6
  | 1, 5 => vec9 1 5 0 5 0 5 1 0 1
  | 1, 6 => vec9 1 6 2 5 0 5 0 4 3
  | 2, 0 => vec9 2 0 1 5 6 3 4 6 5
  | 2, 1 => vec9 2 1 1 5 0 1 0 5 0
  | 2, 3 => vec9 2 3 5 1 2 3 6 4 6
  | 2, 4 => vec9 2 4 1 5 0 1 0 6 0
  | 2, 5 => vec9 2 5 1 5 0 1 0 1 0
  | 2, 6 => vec9 2 6 1 5 0 1 0 4 0
  | 3, 0 => vec9 3 0 4 6 5 2 1 5 6
  | 3, 1 => vec9 3 1 4 6 0 4 0 5 0
  | 3, 2 => vec9 3 2 6 4 3 2 5 1 5
  | 3, 4 => vec9 3 4 4 6 0 4 0 6 0
  | 3, 5 => vec9 3 5 4 6 0 4 0 1 0
  | 3, 6 => vec9 3 6 4 6 0 4 0 4 0
  | 4, 0 => vec9 4 0 0 6 4 0 1 5 1
  | 4, 1 => vec9 4 1 0 6 0 6 5 0 5
  | 4, 2 => vec9 4 2 0 6 3 6 5 1 5
  | 4, 3 => vec9 4 3 0 6 4 0 4 6 4
  | 4, 5 => vec9 4 5 3 6 0 6 0 1 2
  | 4, 6 => vec9 4 6 0 6 0 6 4 0 4
  | 5, 0 => vec9 5 0 0 1 5 0 1 5 1
  | 5, 1 => vec9 5 1 0 1 0 1 5 0 5
  | 5, 2 => vec9 5 2 0 1 5 0 1 5 1
  | 5, 3 => vec9 5 3 0 6 4 0 4 6 4
  | 5, 4 => vec9 5 4 1 2 3 2 3 6 0
  | 5, 6 => vec9 5 6 0 1 0 1 5 0 4
  | 6, 0 => vec9 6 0 0 4 6 0 1 5 1
  | 6, 1 => vec9 6 1 3 4 0 4 0 5 2
  | 6, 2 => vec9 6 2 0 5 1 0 1 5 1
  | 6, 3 => vec9 6 3 0 4 6 0 4 6 4
  | 6, 4 => vec9 6 4 0 4 0 4 6 0 6
  | 6, 5 => vec9 6 5 0 4 0 4 6 0 1
  | _, _ => fun _ => 0

private def witG5 (x y : Fin 7) : Fin 7 → Fin 7 :=
  match x.1, y.1 with
  | 0, 1 => vec7 0 1 1 5 0 1 0
  | 0, 3 => vec7 0 3 1 5 4 6 2
  | 0, 4 => vec7 0 4 1 5 0 1 0
  | 0, 5 => vec7 0 5 1 5 0 1 0
  | 0, 6 => vec7 0 6 1 5 0 1 0
  | 1, 0 => vec7 1 0 0 5 1 0 1
  | 1, 3 => vec7 1 3 0 5 4 0 4
  | 1, 4 => vec7 1 4 0 5 3 2 6
  | 1, 5 => vec7 1 5 0 5 0 5 1
  | 1, 6 => vec7 1 6 0 5 0 5 4
  | 3, 0 => vec7 3 0 4 5 1 2 6
  | 3, 1 => vec7 3 1 4 5 0 4 0
  | 3, 4 => vec7 3 4 4 5 0 4 0
  | 3, 5 => vec7 3 5 4 5 0 4 0
  | 3, 6 => vec7 3 6 4 5 0 4 0
  | 4, 0 => vec7 4 0 0 5 1 0 1
  | 4, 1 => vec7 4 1 0 6 2 3 5
  | 4, 3 => vec7 4 3 0 5 4 0 4
  | 4, 5 => vec7 4 5 0 5 0 5 1
  | 4, 6 => vec7 4 6 0 5 0 5 4
  | 5, 0 => vec7 5 0 0 1 5 0 1
  | 5, 1 => vec7 5 1 0 1 0 1 5
  | 5, 3 => vec7 5 3 0 1 2 1 5
  | 5, 4 => vec7 5 4 0 1 0 1 5
  | 5, 6 => vec7 5 6 0 1 2 3 4
  | 6, 0 => vec7 6 0 0 4 5 0 1
  | 6, 1 => vec7 6 1 0 4 0 4 5
  | 6, 3 => vec7 6 3 0 4 5 0 4
  | 6, 4 => vec7 6 4 0 4 0 4 5
  | 6, 5 => vec7 6 5 0 4 3 2 1
  | _, _ => fun _ => 0

private def witG6 (x y : Fin 7) : Fin 7 → Fin 7 :=
  match x.1, y.1 with
  | 0, 1 => vec7 0 1 1 0 1 0 5
  | 0, 2 => vec7 0 2 4 3 4 3 6
  | 0, 3 => vec7 0 3 1 2 6 4 5
  | 0, 4 => vec7 0 4 1 0 1 0 5
  | 0, 5 => vec7 0 5 1 0 5 1 0
  | 0, 6 => vec7 0 6 1 0 4 3 2
  | 1, 0 => vec7 1 0 0 1 0 1 5
  | 1, 2 => vec7 1 2 0 1 2 3 6
  | 1, 3 => vec7 1 3 0 4 0 4 5
  | 1, 4 => vec7 1 4 0 6 2 3 5
  | 1, 5 => vec7 1 5 0 1 2 3 4
  | 1, 6 => vec7 1 6 0 4 5 0 4
  | 2, 0 => vec7 2 0 1 5 3 4 5
  | 2, 1 => vec7 2 1 1 0 1 0 5
  | 2, 3 => vec7 2 3 1 2 3 4 5
  | 2, 4 => vec7 2 4 1 0 1 0 5
  | 2, 5 => vec7 2 5 1 0 6 4 0
  | 2, 6 => vec7 2 6 1 0 6 3 2
  | 3, 0 => vec7 3 0 2 1 5 4 6
  | 3, 1 => vec7 3 1 4 0 4 0 5
  | 3, 2 => vec7 3 2 2 1 2 3 6
  | 3, 4 => vec7 3 4 2 3 2 3 6
  | 3, 5 => vec7 3 5 2 1 5 0 1
  | 3, 6 => vec7 3 6 2 3 5 4 3
  | 4, 0 => vec7 4 0 0 1 0 1 5
  | 4, 1 => vec7 4 1 3 2 6 0 5
  | 4, 2 => vec7 4 2 0 1 5 3 6
  | 4, 3 => vec7 4 3 0 4 0 4 5
  | 4, 5 => vec7 4 5 0 1 5 0 1
  | 4, 6 => vec7 4 6 0 4 5 0 4
  | 5, 0 => vec7 5 0 0 1 0 1 5
  | 5, 1 => vec7 5 1 0 5 1 0 5
  | 5, 2 => vec7 5 2 0 6 4 3 6
  | 5, 3 => vec7 5 3 0 4 0 4 5
  | 5, 4 => vec7 5 4 0 5 1 0 5
  | 5, 6 => vec7 5 6 1 0 4 3 2
  | 6, 0 => vec7 6 0 0 1 0 1 5
  | 6, 1 => vec7 6 1 0 5 4 0 5
  | 6, 2 => vec7 6 2 0 1 2 3 6
  | 6, 3 => vec7 6 3 0 4 0 4 5
  | 6, 4 => vec7 6 4 0 5 4 0 5
  | 6, 5 => vec7 6 5 0 1 2 3 4
  | _, _ => fun _ => 0

private lemma g2_isProjective : IsProjective graphG2 := by
  apply projective_of_pp_neq (by simp) 7 edgesW7_10011
  intro x y
  constructor
  · rintro ⟨a, ha0, ha1, hae⟩ hxy
    subst hxy
    have hbip : ∀ z : Fin 7, ∃ c : Fin 7 → Bool,
        ∀ u v, graphG2.Adj z u → graphG2.Adj z v → graphG2.Adj u v → c u ≠ c v := by
      intro z
      refine ⟨maskCol (fun | 0 => 18 | 1 => 5 | 2 => 10 | 3 => 20 | 4 => 9 | 5 => 5 | 6 => 9) z, ?_⟩
      revert z
      decide
    exact no_w7_of_bipartite_nbr (hbip x) a
      ⟨hae (2, 3) (by decide), hae (3, 4) (by decide), hae (4, 5) (by decide),
       hae (5, 6) (by decide), hae (6, 7) (by decide), hae (7, 8) (by decide),
       hae (8, 2) (by decide)⟩
      ⟨ha0 ▸ hae (0, 2) (by decide), ha0 ▸ hae (0, 3) (by decide),
       ha1 ▸ hae (1, 4) (by decide), ha1 ▸ hae (1, 5) (by decide),
       ha0 ▸ hae (0, 6) (by decide), ha1 ▸ hae (1, 7) (by decide),
       ha1 ▸ hae (1, 8) (by decide)⟩
  · intro hxy
    have hok : ∀ u v : Fin 7, u ≠ v →
        witG2 u v 0 = u ∧ witG2 u v 1 = v ∧
        ∀ e ∈ edgesW7_10011, graphG2.Adj (witG2 u v e.1) (witG2 u v e.2) := by decide
    exact ⟨witG2 x y, hok x y hxy⟩

private lemma g3_isProjective : IsProjective graphG3 := by
  apply projective_of_pp_neq (by simp) 5 edgesW5_11
  intro x y
  constructor
  · rintro ⟨a, ha0, ha1, hae⟩ hxy
    subst hxy
    have hbip : ∀ z : Fin 7, ∃ c : Fin 7 → Bool,
        ∀ u v, graphG3.Adj z u → graphG3.Adj z v → graphG3.Adj u v → c u ≠ c v := by
      intro z
      refine ⟨maskCol (fun | 0 => 18 | 1 => 5 | 2 => 10 | 3 => 20 | 4 => 9 | 5 => 5 | 6 => 9) z, ?_⟩
      revert z
      decide
    exact no_w5_of_bipartite_nbr (hbip x) a
      ⟨hae (2, 3) (by decide), hae (3, 4) (by decide), hae (4, 5) (by decide),
       hae (5, 6) (by decide), hae (6, 2) (by decide)⟩
      ⟨ha0 ▸ hae (0, 2) (by decide), ha0 ▸ hae (0, 3) (by decide),
       ha1 ▸ hae (1, 4) (by decide), ha1 ▸ hae (1, 5) (by decide),
       ha1 ▸ hae (1, 6) (by decide)⟩
  · intro hxy
    have hok : ∀ u v : Fin 7, u ≠ v →
        witG3 u v 0 = u ∧ witG3 u v 1 = v ∧
        ∀ e ∈ edgesW5_11, graphG3.Adj (witG3 u v e.1) (witG3 u v e.2) := by decide
    exact ⟨witG3 x y, hok x y hxy⟩

private lemma g4_isProjective : IsProjective graphG4 := by
  apply projective_of_pp_neq (by simp) 7 edgesW7_1011
  intro x y
  constructor
  · rintro ⟨a, ha0, ha1, hae⟩ hxy
    subst hxy
    have hbip : ∀ z : Fin 7, ∃ c : Fin 7 → Bool,
        ∀ u v, graphG4.Adj z u → graphG4.Adj z v → graphG4.Adj u v → c u ≠ c v := by
      intro z
      refine ⟨maskCol (fun | 0 => 48 | 1 => 5 | 2 => 2 | 3 => 16 | 4 => 9 | 5 => 5 | 6 => 9) z, ?_⟩
      revert z
      decide
    exact no_w7_of_bipartite_nbr (hbip x) a
      ⟨hae (2, 3) (by decide), hae (3, 4) (by decide), hae (4, 5) (by decide),
       hae (5, 6) (by decide), hae (6, 7) (by decide), hae (7, 8) (by decide),
       hae (8, 2) (by decide)⟩
      ⟨ha0 ▸ hae (0, 2) (by decide), ha0 ▸ hae (0, 3) (by decide),
       ha1 ▸ hae (1, 4) (by decide), ha0 ▸ hae (0, 5) (by decide),
       ha1 ▸ hae (1, 6) (by decide), ha1 ▸ hae (1, 7) (by decide),
       ha1 ▸ hae (1, 8) (by decide)⟩
  · intro hxy
    have hok : ∀ u v : Fin 7, u ≠ v →
        witG4 u v 0 = u ∧ witG4 u v 1 = v ∧
        ∀ e ∈ edgesW7_1011, graphG4.Adj (witG4 u v e.1) (witG4 u v e.2) := by decide
    exact ⟨witG4 x y, hok x y hxy⟩

private lemma g6_isProjective : IsProjective graphG6 := by
  apply projective_of_pp_neq (by simp) 5 edgesW5_101
  intro x y
  constructor
  · rintro ⟨a, ha0, ha1, hae⟩ hxy
    subst hxy
    have hbip : ∀ z : Fin 7, ∃ c : Fin 7 → Bool,
        ∀ u v, graphG6.Adj z u → graphG6.Adj z v → graphG6.Adj u v → c u ≠ c v := by
      intro z
      refine ⟨maskCol (fun | 0 => 18 | 1 => 1 | 2 => 8 | 3 => 20 | 4 => 9 | 5 => 9 | 6 => 9) z, ?_⟩
      revert z
      decide
    exact no_w5_of_bipartite_nbr (hbip x) a
      ⟨hae (2, 3) (by decide), hae (3, 4) (by decide), hae (4, 5) (by decide),
       hae (5, 6) (by decide), hae (6, 2) (by decide)⟩
      ⟨ha0 ▸ hae (0, 2) (by decide), ha1 ▸ hae (1, 3) (by decide),
       ha0 ▸ hae (0, 4) (by decide), ha1 ▸ hae (1, 5) (by decide),
       ha1 ▸ hae (1, 6) (by decide)⟩
  · intro hxy
    have hok : ∀ u v : Fin 7, u ≠ v →
        witG6 u v 0 = u ∧ witG6 u v 1 = v ∧
        ∀ e ∈ edgesW5_101, graphG6.Adj (witG6 u v e.1) (witG6 u v e.2) := by decide
    exact ⟨witG6 x y, hok x y hxy⟩

private def embG5 : Fin 6 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 6

private def projG5 : Fin 7 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5

private def embG1 : Fin 5 → Fin 7
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 6

private def projG1 : Fin 7 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 2 | 5 => 3 | 6 => 4

private lemma g5_isProjective : IsProjective graphG5 := by
  intro m hm f hhom hidem
  let R := ppRel graphG5 5 edgesW5_1011
  have hR_irrefl : ∀ x, ¬ R x x := by
    intro x ⟨a, ha0, ha1, hae⟩
    have hbip : ∀ z : Fin 7, ∃ c : Fin 7 → Bool,
        ∀ u v, graphG5.Adj z u → graphG5.Adj z v → graphG5.Adj u v → c u ≠ c v := by
      intro z
      refine ⟨maskCol (fun | 0 => 18 | 1 => 1 | 2 => 0 | 3 => 16 | 4 => 9 | 5 => 9 | 6 => 1) z, ?_⟩
      revert z
      decide
    exact no_w5_of_bipartite_nbr (hbip x) a
      ⟨hae (2, 3) (by decide), hae (3, 4) (by decide), hae (4, 5) (by decide),
       hae (5, 6) (by decide), hae (6, 2) (by decide)⟩
      ⟨ha0 ▸ hae (0, 2) (by decide), ha0 ▸ hae (0, 3) (by decide),
       ha1 ▸ hae (1, 4) (by decide), ha0 ▸ hae (0, 5) (by decide),
       ha1 ▸ hae (1, 6) (by decide)⟩
  have hR_no2 : ∀ y, ¬ R 2 y := by
    intro y ⟨a, ha0, _, hae⟩
    have h02 : graphG5.Adj 2 (a 2) := ha0 ▸ hae (0, 2) (by decide)
    have h03 : graphG5.Adj 2 (a 3) := ha0 ▸ hae (0, 3) (by decide)
    have h23 : graphG5.Adj (a 2) (a 3) := hae (2, 3) (by decide)
    have hnotri : ∀ u v : Fin 7,
        ¬ (graphG5.Adj 2 u ∧ graphG5.Adj 2 v ∧ graphG5.Adj u v) := by decide
    exact hnotri (a 2) (a 3) ⟨h02, h03, h23⟩
  have hR_wit : ∀ x y : Fin 7, x ≠ 2 → y ≠ 2 → x ≠ y → R x y := by
    have hok : ∀ u v : Fin 7, u ≠ 2 → v ≠ 2 → u ≠ v →
        witG5 u v 0 = u ∧ witG5 u v 1 = v ∧
        ∀ e ∈ edgesW5_1011, graphG5.Adj (witG5 u v e.1) (witG5 u v e.2) := by decide
    intro x y hx hy hxy
    exact ⟨witG5 x y, hok x y hx hy hxy⟩
  have hS_closed : ∀ x : Fin m → Fin 7, (∀ j, x j ≠ 2) → f x ≠ 2 := by
    intro x hx
    have hex : ∀ j, ∃ y : Fin 7, R (x j) y := by
      intro j
      by_cases h0 : x j = 0
      · exact ⟨1, hR_wit _ 1 (hx j) (by decide) (by rw [h0]; decide)⟩
      · exact ⟨0, hR_wit _ 0 (hx j) (by decide) h0⟩
    choose y hy using hex
    have hfy : R (f x) (f y) := ppRel_preserved hhom hy
    intro h2
    rw [h2] at hfy
    exact hR_no2 (f y) hfy
  have hemb_ne : ∀ i : Fin 6, embG5 i ≠ 2 := by decide
  have hemb_inj : Function.Injective embG5 := by decide
  have hpe : ∀ i : Fin 6, projG5 (embG5 i) = i := by decide
  have hep : ∀ x : Fin 7, x ≠ 2 → embG5 (projG5 x) = x := by decide
  let g : (Fin m → Fin 6) → Fin 6 := fun z => projG5 (f (fun j => embG5 (z j)))
  have hg_hom : ∀ x y : Fin m → Fin 6, (∀ j, x j ≠ y j) → g x ≠ g y := by
    intro x y hxy hEq
    have hRxy : ∀ j, R (embG5 (x j)) (embG5 (y j)) :=
      fun j => hR_wit _ _ (hemb_ne _) (hemb_ne _) (fun h => hxy j (hemb_inj h))
    have hRff : R (f (fun j => embG5 (x j))) (f (fun j => embG5 (y j))) := ppRel_preserved hhom hRxy
    have hff : f (fun j => embG5 (x j)) = f (fun j => embG5 (y j)) := by
      have h1 := hep _ (hS_closed _ (fun j => hemb_ne (x j)))
      have h2 := hep _ (hS_closed _ (fun j => hemb_ne (y j)))
      have h3 := congrArg embG5 hEq
      simpa [g, h1, h2] using h3
    rw [hff] at hRff
    exact hR_irrefl _ hRff
  have hg_idem : ∀ v : Fin 6, g (fun _ => v) = v := by
    intro v
    simp only [g, hidem, hpe]
  rcases clique_isProjective_ge (by omega : 3 ≤ 6) m hm g hg_hom hg_idem with ⟨i, hi⟩
  have hS_proj : ∀ x : Fin m → Fin 7, (∀ j, x j ≠ 2) → f x = x i := by
    intro x hx
    let z : Fin m → Fin 6 := fun j => projG5 (x j)
    have hxz : (fun j => embG5 (z j)) = x := funext (fun j => hep (x j) (hx j))
    have hgz := congrArg embG5 (hi z)
    have hfx2 := hep (f x) (hS_closed x hx)
    have hxi2 := hep (x i) (hx i)
    simpa [g, hxz, hfx2, z, hxi2] using hgz
  have hnbrS : ∀ u : Fin 7, ∃ w : Fin 7, w ≠ 2 ∧ graphG5.Adj u w := by decide
  have h2_proj : ∀ x : Fin m → Fin 7, x i = 2 → f x = 2 := by
    intro x hxi
    have hadj_w : ∀ w : Fin 7, w ≠ 2 → graphG5.Adj 2 w → graphG5.Adj (f x) w := by
      intro w hw2 h2w
      choose n hn2 hna using hnbrS
      let y : Fin m → Fin 7 := fun j => if j = i then w else n (x j)
      have hy2 : ∀ j, y j ≠ 2 := by
        intro j; by_cases hj : j = i <;> simp [y, hj, hw2, hn2]
      have hxy : ∀ j, graphG5.Adj (x j) (y j) := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [y, hxi, h2w]
        · simp [y, hj, hna]
      have hfy : f y = w := by
        rw [hS_proj y hy2]
        simp [y]
      rw [← hfy]
      exact hhom x y hxy
    have h1 := hadj_w 1 (by decide) (by decide)
    have h3 := hadj_w 3 (by decide) (by decide)
    have h6 := hadj_w 6 (by decide) (by decide)
    have huniq : ∀ u : Fin 7,
        graphG5.Adj u 1 → graphG5.Adj u 3 → graphG5.Adj u 6 → u = 2 := by decide
    exact huniq (f x) h1 h3 h6
  have hnbr : ∀ u : Fin 7, ∃ w : Fin 7, graphG5.Adj u w := by decide
  have hnodom : ∀ u v : Fin 7, (∀ w, graphG5.Adj u w → graphG5.Adj v w) → u = v := by decide
  refine ⟨i, fun x => ?_⟩
  symm
  apply hnodom (x i) (f x)
  intro w hxw
  by_cases hw2 : w = 2
  · subst hw2
    choose n hna using hnbr
    let y : Fin m → Fin 7 := fun j => if j = i then 2 else n (x j)
    have hxy : ∀ j, graphG5.Adj (x j) (y j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [y, hxw]
      · simp [y, hj, hna]
    have hfy : f y = 2 := h2_proj y (by simp [y])
    rw [← hfy]
    exact hhom x y hxy
  · choose n hn2 hna using hnbrS
    let y : Fin m → Fin 7 := fun j => if j = i then w else n (x j)
    have hy2 : ∀ j, y j ≠ 2 := by
      intro j; by_cases hj : j = i <;> simp [y, hj, hw2, hn2]
    have hxy : ∀ j, graphG5.Adj (x j) (y j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [y, hxw]
      · simp [y, hj, hna]
    have hfy : f y = w := by
      rw [hS_proj y hy2]
      simp [y]
    rw [← hfy]
    exact hhom x y hxy

private lemma g1_isProjective : IsProjective graphG1 := by
  intro m hm f hhom hidem
  let R := ppRel graphG1 5 edgesW5_111
  have hR_irrefl : ∀ x, ¬ R x x := by
    intro x ⟨a, ha0, ha1, hae⟩
    have hbip : ∀ z : Fin 7, ∃ c : Fin 7 → Bool,
        ∀ u v, graphG1.Adj z u → graphG1.Adj z v → graphG1.Adj u v → c u ≠ c v := by
      intro z
      refine ⟨maskCol (fun | 0 => 18 | 1 => 5 | 2 => 2 | 3 => 16 | 4 => 9 | 5 => 2 | 6 => 9) z, ?_⟩
      revert z
      decide
    exact no_w5_of_bipartite_nbr (hbip x) a
      ⟨hae (2, 3) (by decide), hae (3, 4) (by decide), hae (4, 5) (by decide),
       hae (5, 6) (by decide), hae (6, 2) (by decide)⟩
      ⟨ha0 ▸ hae (0, 2) (by decide), ha0 ▸ hae (0, 3) (by decide),
       ha0 ▸ hae (0, 4) (by decide), ha1 ▸ hae (1, 5) (by decide),
       ha1 ▸ hae (1, 6) (by decide)⟩
  have hR_2 : ∀ y, R 2 y → y = 1 ∨ y = 5 := by
    intro y ⟨a, ha0, ha1, hae⟩
    have h22 : graphG1.Adj 2 (a 2) := ha0 ▸ hae (0, 2) (by decide)
    have h23 : graphG1.Adj 2 (a 3) := ha0 ▸ hae (0, 3) (by decide)
    have h24 : graphG1.Adj 2 (a 4) := ha0 ▸ hae (0, 4) (by decide)
    have ha23 : graphG1.Adj (a 2) (a 3) := hae (2, 3) (by decide)
    have ha34 : graphG1.Adj (a 3) (a 4) := hae (3, 4) (by decide)
    have ha45 : graphG1.Adj (a 4) (a 5) := hae (4, 5) (by decide)
    have ha56 : graphG1.Adj (a 5) (a 6) := hae (5, 6) (by decide)
    have ha62 : graphG1.Adj (a 6) (a 2) := hae (6, 2) (by decide)
    have hy5 : graphG1.Adj y (a 5) := ha1 ▸ hae (1, 5) (by decide)
    have hy6 : graphG1.Adj y (a 6) := ha1 ▸ hae (1, 6) (by decide)
    have h2e : ∀ u : Fin 7, graphG1.Adj 2 u → u = 1 ∨ u = 3 ∨ u = 5 := by decide
    have h15 : ∀ u v w : Fin 7,
        (u = 1 ∨ u = 3 ∨ u = 5) → (v = 1 ∨ v = 3 ∨ v = 5) → (w = 1 ∨ w = 3 ∨ w = 5) →
        graphG1.Adj u v → graphG1.Adj v w → (u = 1 ∧ w = 1) ∨ (u = 5 ∧ w = 5) := by
      intro u v w hu hv hw huv hvw
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl
      all_goals
        first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr ⟨rfl, rfl⟩
        | (exfalso; revert huv hvw; decide)
    have htri1 : ∀ u v y' : Fin 7, graphG1.Adj 1 u → graphG1.Adj 1 v → graphG1.Adj u v →
        graphG1.Adj y' u → graphG1.Adj y' v → y' = 1 := by
      intro u v y' h1u h1v huv hyu hyv
      have hu : u = 0 ∨ u = 2 ∨ u = 5 := (by decide : ∀ t : Fin 7, graphG1.Adj 1 t →
        t = 0 ∨ t = 2 ∨ t = 5) u h1u
      have hv : v = 0 ∨ v = 2 ∨ v = 5 := (by decide : ∀ t : Fin 7, graphG1.Adj 1 t →
        t = 0 ∨ t = 2 ∨ t = 5) v h1v
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals
        first
        | (exfalso; revert huv; decide)
        | (revert y' hyu hyv; decide)
    have htri5 : ∀ u v y' : Fin 7, graphG1.Adj 5 u → graphG1.Adj 5 v → graphG1.Adj u v →
        graphG1.Adj y' u → graphG1.Adj y' v → y' = 5 := by
      intro u v y' h5u h5v huv hyu hyv
      have hu : u = 0 ∨ u = 1 ∨ u = 2 := (by decide : ∀ t : Fin 7, graphG1.Adj 5 t →
        t = 0 ∨ t = 1 ∨ t = 2) u h5u
      have hv : v = 0 ∨ v = 1 ∨ v = 2 := (by decide : ∀ t : Fin 7, graphG1.Adj 5 t →
        t = 0 ∨ t = 1 ∨ t = 2) v h5v
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals
        first
        | (exfalso; revert huv; decide)
        | (revert y' hyu hyv; decide)
    rcases h15 (a 2) (a 3) (a 4) (h2e _ h22) (h2e _ h23) (h2e _ h24) ha23 ha34 with
      ⟨h2e', h4e'⟩ | ⟨h2e', h4e'⟩
    · exact Or.inl (htri1 (a 5) (a 6) y (h4e' ▸ ha45) (h2e' ▸ ha62.symm) ha56 hy5 hy6)
    · exact Or.inr (htri5 (a 5) (a 6) y (h4e' ▸ ha45) (h2e' ▸ ha62.symm) ha56 hy5 hy6)
  have hR_3 : ∀ y, R 3 y → y = 4 ∨ y = 6 := by
    intro y ⟨a, ha0, ha1, hae⟩
    have h32 : graphG1.Adj 3 (a 2) := ha0 ▸ hae (0, 2) (by decide)
    have h33 : graphG1.Adj 3 (a 3) := ha0 ▸ hae (0, 3) (by decide)
    have h34 : graphG1.Adj 3 (a 4) := ha0 ▸ hae (0, 4) (by decide)
    have ha23 : graphG1.Adj (a 2) (a 3) := hae (2, 3) (by decide)
    have ha34 : graphG1.Adj (a 3) (a 4) := hae (3, 4) (by decide)
    have ha45 : graphG1.Adj (a 4) (a 5) := hae (4, 5) (by decide)
    have ha56 : graphG1.Adj (a 5) (a 6) := hae (5, 6) (by decide)
    have ha62 : graphG1.Adj (a 6) (a 2) := hae (6, 2) (by decide)
    have hy5 : graphG1.Adj y (a 5) := ha1 ▸ hae (1, 5) (by decide)
    have hy6 : graphG1.Adj y (a 6) := ha1 ▸ hae (1, 6) (by decide)
    have h3e : ∀ u : Fin 7, graphG1.Adj 3 u → u = 2 ∨ u = 4 ∨ u = 6 := by decide
    have h46 : ∀ u v w : Fin 7,
        (u = 2 ∨ u = 4 ∨ u = 6) → (v = 2 ∨ v = 4 ∨ v = 6) → (w = 2 ∨ w = 4 ∨ w = 6) →
        graphG1.Adj u v → graphG1.Adj v w → (u = 4 ∧ w = 4) ∨ (u = 6 ∧ w = 6) := by
      intro u v w hu hv hw huv hvw
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl
      all_goals
        first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr ⟨rfl, rfl⟩
        | (exfalso; revert huv hvw; decide)
    have htri4 : ∀ u v y' : Fin 7, graphG1.Adj 4 u → graphG1.Adj 4 v → graphG1.Adj u v →
        graphG1.Adj y' u → graphG1.Adj y' v → y' = 4 := by
      intro u v y' h4u h4v huv hyu hyv
      have hu : u = 0 ∨ u = 3 ∨ u = 6 := (by decide : ∀ t : Fin 7, graphG1.Adj 4 t →
        t = 0 ∨ t = 3 ∨ t = 6) u h4u
      have hv : v = 0 ∨ v = 3 ∨ v = 6 := (by decide : ∀ t : Fin 7, graphG1.Adj 4 t →
        t = 0 ∨ t = 3 ∨ t = 6) v h4v
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals
        first
        | (exfalso; revert huv; decide)
        | (revert y' hyu hyv; decide)
    have htri6 : ∀ u v y' : Fin 7, graphG1.Adj 6 u → graphG1.Adj 6 v → graphG1.Adj u v →
        graphG1.Adj y' u → graphG1.Adj y' v → y' = 6 := by
      intro u v y' h6u h6v huv hyu hyv
      have hu : u = 0 ∨ u = 3 ∨ u = 4 := (by decide : ∀ t : Fin 7, graphG1.Adj 6 t →
        t = 0 ∨ t = 3 ∨ t = 4) u h6u
      have hv : v = 0 ∨ v = 3 ∨ v = 4 := (by decide : ∀ t : Fin 7, graphG1.Adj 6 t →
        t = 0 ∨ t = 3 ∨ t = 4) v h6v
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals
        first
        | (exfalso; revert huv; decide)
        | (revert y' hyu hyv; decide)
    rcases h46 (a 2) (a 3) (a 4) (h3e _ h32) (h3e _ h33) (h3e _ h34) ha23 ha34 with
      ⟨h2e', h4e'⟩ | ⟨h2e', h4e'⟩
    · exact Or.inl (htri4 (a 5) (a 6) y (h4e' ▸ ha45) (h2e' ▸ ha62.symm) ha56 hy5 hy6)
    · exact Or.inr (htri6 (a 5) (a 6) y (h4e' ▸ ha45) (h2e' ▸ ha62.symm) ha56 hy5 hy6)
  have hR_wit : ∀ x y : Fin 7, x ≠ 2 → x ≠ 3 → y ≠ 2 → y ≠ 3 → x ≠ y → R x y := by
    have hok : ((List.finRange 7).all fun u => (List.finRange 7).all fun v =>
        if u != 2 && u != 3 && v != 2 && v != 3 && u != v then
          witG1 u v 0 == u && witG1 u v 1 == v &&
          edgesW5_111.all (fun e =>
            adjSporadic false false true false false true (witG1 u v e.1) (witG1 u v e.2))
        else true) = true := by decide
    intro x y hx2 hx3 hy2 hy3 hxy
    have hx := List.all_eq_true.mp hok x (List.mem_finRange x)
    have hxy' := List.all_eq_true.mp hx y (List.mem_finRange y)
    have hcond : (x != 2 && x != 3 && y != 2 && y != 3 && x != y) = true := by
      simp [hx2, hx3, hy2, hy3, hxy]
    simp only [hcond, ↓reduceIte] at hxy'
    simp only [Bool.and_eq_true, beq_iff_eq] at hxy'
    exact ⟨witG1 x y, hxy'.1.1, hxy'.1.2, fun e he => List.all_eq_true.mp hxy'.2 e he⟩
  have hS_closed : ∀ x : Fin m → Fin 7, (∀ j, x j ≠ 2 ∧ x j ≠ 3) → f x ≠ 2 ∧ f x ≠ 3 := by
    intro x hx
    have htri_in : ∀ j, ∃ a b c : Fin 7,
        R (x j) a ∧ R (x j) b ∧ R (x j) c ∧ R a b ∧ R a c ∧ R b c := by
      intro j
      have hj := hx j
      rcases (show x j = 0 ∨ x j = 1 ∨ x j = 4 ∨ x j = 5 ∨ x j = 6 by
        have hlt := (x j).2
        have h2 : (x j).1 ≠ 2 := fun e => hj.1 (Fin.ext e)
        have h3 : (x j).1 ≠ 3 := fun e => hj.2 (Fin.ext e)
        rcases (show (x j).1 = 0 ∨ (x j).1 = 1 ∨ (x j).1 = 4 ∨ (x j).1 = 5 ∨ (x j).1 = 6 by omega)
          with h | h | h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; left; exact Fin.ext h
        · right; right; right; left; exact Fin.ext h
        · right; right; right; right; exact Fin.ext h) with h | h | h | h | h
      · rw [h]
        exact ⟨1, 4, 5, hR_wit 0 1 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 0 4 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 0 5 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 1 4 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 1 5 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · rw [h]
        exact ⟨0, 4, 5, hR_wit 1 0 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 1 4 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 1 5 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 0 4 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 0 5 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · rw [h]
        exact ⟨0, 1, 5, hR_wit 4 0 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 4 1 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 4 5 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 0 1 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 0 5 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 1 5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · rw [h]
        exact ⟨0, 1, 4, hR_wit 5 0 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 5 1 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 5 4 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 0 1 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 0 4 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · rw [h]
        exact ⟨0, 1, 4, hR_wit 6 0 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 6 1 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 6 4 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 0 1 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 0 4 (by decide) (by decide) (by decide) (by decide) (by decide),
          hR_wit 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    choose a b c hxa hxb hxc hab hac hbc using htri_in
    have hfa := ppRel_preserved hhom hxa
    have hfb := ppRel_preserved hhom hxb
    have hfc := ppRel_preserved hhom hxc
    have hfab := ppRel_preserved hhom hab
    have hfac := ppRel_preserved hhom hac
    have hfbc := ppRel_preserved hhom hbc
    have hne_ab : f a ≠ f b := fun h => hR_irrefl _ (h ▸ hfab)
    have hne_ac : f a ≠ f c := fun h => hR_irrefl _ (h ▸ hfac)
    have hne_bc : f b ≠ f c := fun h => hR_irrefl _ (h ▸ hfbc)
    constructor
    · intro h2
      rw [h2] at hfa hfb hfc
      rcases hR_2 (f a) hfa with ea | ea <;> rcases hR_2 (f b) hfb with eb | eb <;>
        rcases hR_2 (f c) hfc with ec | ec
      all_goals
        first
        | exact hne_ab (ea.trans eb.symm)
        | exact hne_ac (ea.trans ec.symm)
        | exact hne_bc (eb.trans ec.symm)
    · intro h3
      rw [h3] at hfa hfb hfc
      rcases hR_3 (f a) hfa with ea | ea <;> rcases hR_3 (f b) hfb with eb | eb <;>
        rcases hR_3 (f c) hfc with ec | ec
      all_goals
        first
        | exact hne_ab (ea.trans eb.symm)
        | exact hne_ac (ea.trans ec.symm)
        | exact hne_bc (eb.trans ec.symm)
  have hemb_ne : ∀ i : Fin 5, embG1 i ≠ 2 ∧ embG1 i ≠ 3 := by decide
  have hemb_inj : Function.Injective embG1 := by decide
  have hpe : ∀ i : Fin 5, projG1 (embG1 i) = i := by decide
  have hep : ∀ x : Fin 7, x ≠ 2 ∧ x ≠ 3 → embG1 (projG1 x) = x := by decide
  let g : (Fin m → Fin 5) → Fin 5 := fun z => projG1 (f (fun j => embG1 (z j)))
  have hg_hom : ∀ x y : Fin m → Fin 5, (∀ j, x j ≠ y j) → g x ≠ g y := by
    intro x y hxy hEq
    have hRxy : ∀ j, R (embG1 (x j)) (embG1 (y j)) := fun j =>
      hR_wit _ _ (hemb_ne _).1 (hemb_ne _).2 (hemb_ne _).1 (hemb_ne _).2
        (fun h => hxy j (hemb_inj h))
    have hRff : R (f (fun j => embG1 (x j))) (f (fun j => embG1 (y j))) := ppRel_preserved hhom hRxy
    have hff : f (fun j => embG1 (x j)) = f (fun j => embG1 (y j)) := by
      have h1 := hep _ (hS_closed _ (fun j => hemb_ne (x j)))
      have h2 := hep _ (hS_closed _ (fun j => hemb_ne (y j)))
      have h3 := congrArg embG1 hEq
      simpa [g, h1, h2] using h3
    rw [hff] at hRff
    exact hR_irrefl _ hRff
  have hg_idem : ∀ v : Fin 5, g (fun _ => v) = v := by
    intro v
    simp only [g, hidem, hpe]
  rcases clique_isProjective_ge (by omega : 3 ≤ 5) m hm g hg_hom hg_idem with ⟨i, hi⟩
  have hS_proj : ∀ x : Fin m → Fin 7, (∀ j, x j ≠ 2 ∧ x j ≠ 3) → f x = x i := by
    intro x hx
    let z : Fin m → Fin 5 := fun j => projG1 (x j)
    have hxz : (fun j => embG1 (z j)) = x := funext (fun j => hep (x j) (hx j))
    have hgz := congrArg embG1 (hi z)
    have hfx2 := hep (f x) (hS_closed x hx)
    have hxi2 := hep (x i) (hx i)
    simpa [g, hxz, hfx2, z, hxi2] using hgz
  have hnbrS : ∀ u : Fin 7, ∃ w : Fin 7, w ≠ 2 ∧ w ≠ 3 ∧ graphG1.Adj u w := by decide
  have hadj_S : ∀ (x : Fin m → Fin 7) (w : Fin 7),
      w ≠ 2 → w ≠ 3 → graphG1.Adj (x i) w → graphG1.Adj (f x) w := by
    intro x w hw2 hw3 hxw
    choose n hn2 hn3 hna using hnbrS
    let y : Fin m → Fin 7 := fun j => if j = i then w else n (x j)
    have hyS : ∀ j, y j ≠ 2 ∧ y j ≠ 3 := by
      intro j; by_cases hj : j = i <;> simp [y, hj, hw2, hw3, hn2, hn3]
    have hxy : ∀ j, graphG1.Adj (x j) (y j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [y, hxw]
      · simp [y, hj, hna]
    have hfy : f y = w := by
      rw [hS_proj y hyS]
      simp [y]
    rw [← hfy]
    exact hhom x y hxy
  have h2_in : ∀ x : Fin m → Fin 7, x i = 2 → f x = 0 ∨ f x = 2 := by
    intro x hxi
    have h1 := hadj_S x 1 (by decide) (by decide) (by rw [hxi]; decide)
    have h5 := hadj_S x 5 (by decide) (by decide) (by rw [hxi]; decide)
    have hcn : ∀ u : Fin 7, graphG1.Adj u 1 → graphG1.Adj u 5 → u = 0 ∨ u = 2 := by decide
    exact hcn (f x) h1 h5
  have h3_in : ∀ x : Fin m → Fin 7, x i = 3 → f x = 0 ∨ f x = 3 := by
    intro x hxi
    have h4 := hadj_S x 4 (by decide) (by decide) (by rw [hxi]; decide)
    have h6 := hadj_S x 6 (by decide) (by decide) (by rw [hxi]; decide)
    have hcn : ∀ u : Fin 7, graphG1.Adj u 4 → graphG1.Adj u 6 → u = 0 ∨ u = 3 := by decide
    exact hcn (f x) h4 h6
  have hnbr : ∀ u : Fin 7, ∃ w : Fin 7, graphG1.Adj u w := by decide
  have h2_proj : ∀ x : Fin m → Fin 7, x i = 2 → f x = 2 := by
    intro x hxi
    choose n hna using hnbr
    let y : Fin m → Fin 7 := fun j => if j = i then 3 else n (x j)
    have hxy : ∀ j, graphG1.Adj (x j) (y j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [y, hxi]; decide
      · simp [y, hj, hna]
    have hfx := h2_in x hxi
    have hfy := h3_in y (by simp [y])
    have hadj := hhom x y hxy
    have hforce : ∀ u v : Fin 7, (u = 0 ∨ u = 2) → (v = 0 ∨ v = 3) → graphG1.Adj u v → u = 2 := by
      decide
    exact hforce (f x) (f y) hfx hfy hadj
  have h3_proj : ∀ x : Fin m → Fin 7, x i = 3 → f x = 3 := by
    intro x hxi
    choose n hna using hnbr
    let y : Fin m → Fin 7 := fun j => if j = i then 2 else n (x j)
    have hxy : ∀ j, graphG1.Adj (x j) (y j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [y, hxi]; decide
      · simp [y, hj, hna]
    have hfx := h3_in x hxi
    have hfy := h2_in y (by simp [y])
    have hadj := hhom x y hxy
    have hforce : ∀ u v : Fin 7, (u = 0 ∨ u = 3) → (v = 0 ∨ v = 2) → graphG1.Adj u v → u = 3 := by
      decide
    exact hforce (f x) (f y) hfx hfy hadj
  have hnodom : ∀ u v : Fin 7, (∀ w, graphG1.Adj u w → graphG1.Adj v w) → u = v := by decide
  refine ⟨i, fun x => ?_⟩
  symm
  apply hnodom (x i) (f x)
  intro w hxw
  by_cases hw2 : w = 2
  · subst hw2
    choose n hna using hnbr
    let y : Fin m → Fin 7 := fun j => if j = i then 2 else n (x j)
    have hxy : ∀ j, graphG1.Adj (x j) (y j) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [y, hxw]
      · simp [y, hj, hna]
    have hfy : f y = 2 := h2_proj y (by simp [y])
    rw [← hfy]
    exact hhom x y hxy
  · by_cases hw3 : w = 3
    · subst hw3
      choose n hna using hnbr
      let y : Fin m → Fin 7 := fun j => if j = i then 3 else n (x j)
      have hxy : ∀ j, graphG1.Adj (x j) (y j) := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [y, hxw]
        · simp [y, hj, hna]
      have hfy : f y = 3 := h3_proj y (by simp [y])
      rw [← hfy]
      exact hhom x y hxy
    · exact hadj_S x w hw2 hw3 hxw


private def complG {V : Type} (H : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ H.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ha => h.2 ha.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def complG_iso {V W : Type} {H : SimpleGraph V} {H' : SimpleGraph W}
    (e : H ≃g H') : complG H ≃g complG H' where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    show (e x ≠ e y ∧ ¬ H'.Adj (e x) (e y)) ↔ (x ≠ y ∧ ¬ H.Adj x y)
    simp only [e.injective.ne_iff, e.map_rel_iff]

private def HasClique {V : Type} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ q : Fin k → V, ∀ i j, i ≠ j → H.Adj (q i) (q j)

private def HasIndep {V : Type} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ q : Fin k → V, Function.Injective q ∧ ∀ i j, ¬ H.Adj (q i) (q j)

private def IsBipartite {V : Type} (H : SimpleGraph V) : Prop :=
  ∃ col : V → Bool, ∀ u v, H.Adj u v → col u ≠ col v

private def HasKCol {V : Type} (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ col : V → Fin k, ∀ u v, H.Adj u v → col u ≠ col v

private lemma hasClique_compl_iff {V : Type} {H : SimpleGraph V} {k : ℕ} :
    HasClique (complG H) k ↔ HasIndep H k := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, fun i j hij => ?_, fun i j hadj => ?_⟩
    · by_contra hne
      exact (hq i j hne).1 hij
    · by_cases hij : i = j
      · subst hij; exact H.loopless.irrefl _ hadj
      · exact (hq i j hij).2 hadj
  · rintro ⟨q, hinj, hno⟩
    exact ⟨q, fun i j hij => ⟨fun h => hij (hinj h), hno i j⟩⟩

private lemma hasIndep_compl_iff {V : Type} {H : SimpleGraph V} {k : ℕ} :
    HasIndep (complG H) k ↔ HasClique H k := by
  constructor
  · rintro ⟨q, hinj, hno⟩
    refine ⟨q, fun i j hij => ?_⟩
    by_contra hna
    exact hno i j ⟨fun h => hij (hinj h), hna⟩
  · rintro ⟨q, hq⟩
    refine ⟨q, fun i j hij => ?_, fun i j hna => ?_⟩
    · by_contra hne
      exact H.loopless.irrefl (q i) (hij ▸ hq i j hne)
    · by_cases hij : i = j
      · exact hna.1 (congrArg q hij)
      · exact hna.2 (hq i j hij)

private lemma clique_inj {V : Type} {H : SimpleGraph V} {k : ℕ}
    {q : Fin k → V} (hq : ∀ i j, i ≠ j → H.Adj (q i) (q j)) : Function.Injective q := by
  intro i j hij
  by_contra hne
  exact H.loopless.irrefl (q i) (hij ▸ hq i j hne)

private def iso_of_equiv {V W : Type} (H : SimpleGraph V) (H' : SimpleGraph W) (e : V ≃ W)
    (h : ∀ u v, H.Adj u v ↔ H'.Adj (e u) (e v)) : H ≃g H' :=
  { toEquiv := e, map_rel_iff' := fun {a b} => (h a b).symm }

private lemma isK_of_hasClique_card {n : ℕ} {H : SimpleGraph (Fin n)} (h : HasClique H n) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin n))) := by
  rcases h with ⟨q, hq⟩
  have hbij : Function.Bijective q := Finite.injective_iff_bijective.mp (clique_inj hq)
  let e : Fin n ≃ Fin n := Equiv.ofBijective q hbij
  refine ⟨(iso_of_equiv (⊤ : SimpleGraph (Fin n)) H e (fun i j => ?_)).symm⟩
  constructor
  · intro hij; exact hq i j hij
  · intro hadj h; exact H.loopless.irrefl (e i) (h ▸ hadj)

private lemma colorable_of_clique_plus_one {k : ℕ} {H : SimpleGraph (Fin (k + 1))}
    (hq : HasClique H k) (hno : ¬ HasClique H (k + 1)) : HasKCol H k := by
  classical
  rcases hq with ⟨q, hq⟩
  have hinj := clique_inj hq
  let S : Finset (Fin (k + 1)) := Finset.univ.image q
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hnotall : S ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    rw [hScard, Finset.card_fin] at this
    omega
  have hex_out : ∃ z : Fin (k + 1), z ∉ S := by
    by_contra h
    push Not at h
    exact hnotall (Finset.eq_univ_iff_forall.mpr h)
  rcases hex_out with ⟨z, hz⟩
  have hmiss : ∃ i : Fin k, ¬ H.Adj z (q i) := by
    by_contra hall
    push Not at hall
    apply hno
    let q' : Fin (k + 1) → Fin (k + 1) := fun j =>
      if h : j.1 < k then q ⟨j.1, h⟩ else z
    refine ⟨q', fun i j hij => ?_⟩
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [q', hi, hj, ↓reduceDIte]
      exact hq ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [q', hi, hj, ↓reduceDIte]
      exact (hall ⟨i.1, hi⟩).symm
    · simp only [q', hi, hj, ↓reduceDIte]
      exact hall ⟨j.1, hj⟩
    · exfalso
      have hi' := i.2; have hj' := j.2
      exact hij (Fin.ext (by omega))
  rcases hmiss with ⟨i0, hi0⟩
  have hcover : ∀ x : Fin (k + 1), x = z ∨ x ∈ S := by
    intro x
    by_contra h
    push Not at h
    have hcard_le : (insert z (insert x S)).card ≤ k + 1 := by
      simpa using Finset.card_le_univ (insert z (insert x S))
    have hxz : z ∉ insert x S := by
      simp [hz, Ne.symm h.1]
    rw [Finset.card_insert_of_notMem hxz, Finset.card_insert_of_notMem h.2, hScard] at hcard_le
    omega
  let col : Fin (k + 1) → Fin k := fun x =>
    if h : x ∈ S then (Finset.mem_image.mp h).choose else i0
  have hcol_q : ∀ j : Fin k, col (q j) = j := by
    intro j
    have hm : q j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    simp only [col, hm, ↓reduceDIte]
    exact hinj (Finset.mem_image.mp hm).choose_spec.2
  have hcol_z : col z = i0 := by simp [col, hz]
  refine ⟨col, fun u v huv => ?_⟩
  rcases hcover u with rfl | hu <;> rcases hcover v with rfl | hv
  · exact absurd huv (H.loopless.irrefl _)
  · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    rw [hcol_z, hcol_q]
    intro heq
    subst heq
    exact hi0 huv
  · rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    rw [hcol_z, hcol_q]
    intro heq
    subst heq
    exact hi0 huv.symm
  · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    rw [hcol_q, hcol_q]
    intro heq
    subst heq
    exact H.loopless.irrefl _ huv

private lemma colorable_of_clique_plus_two {k : ℕ} {H : SimpleGraph (Fin (k + 2))}
    (hq : HasClique H k) (hno : ¬ HasClique H (k + 1)) : HasKCol H k := by
  classical
  rcases hq with ⟨q, hq⟩
  have hinj := clique_inj hq
  let S : Finset (Fin (k + 2)) := Finset.univ.image q
  have hScard : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcomp_card : (Finset.univ \ S).card = 2 := by
    have hsub : S ⊆ Finset.univ := Finset.subset_univ S
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_fin, hScard] at this
    omega
  rcases Finset.card_eq_two.mp hcomp_card with ⟨z1, z2, hz12, hdiff⟩
  have hz1 : z1 ∉ S := by
    have : z1 ∈ Finset.univ \ S := by rw [hdiff]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hz2 : z2 ∉ S := by
    have : z2 ∈ Finset.univ \ S := by rw [hdiff]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hcover : ∀ x : Fin (k + 2), x = z1 ∨ x = z2 ∨ x ∈ S := by
    intro x
    by_cases hx : x ∈ S
    · exact Or.inr (Or.inr hx)
    · have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hdiff] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  have hmiss : ∀ z : Fin (k + 2), z ∉ S → ∃ i : Fin k, ¬ H.Adj z (q i) := by
    intro z hz
    by_contra hall
    push Not at hall
    apply hno
    let q' : Fin (k + 1) → Fin (k + 2) := fun j =>
      if h : j.1 < k then q ⟨j.1, h⟩ else z
    refine ⟨q', fun i j hij => ?_⟩
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [q', hi, hj, ↓reduceDIte]
      exact hq ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [q', hi, hj, ↓reduceDIte]
      exact (hall ⟨i.1, hi⟩).symm
    · simp only [q', hi, hj, ↓reduceDIte]
      exact hall ⟨j.1, hj⟩
    · exfalso; have := i.2; have := j.2; exact hij (Fin.ext (by omega))
  rcases hmiss z1 hz1 with ⟨i1, hi1⟩
  rcases hmiss z2 hz2 with ⟨i2, hi2⟩
  have hpair : ∃ j1 j2 : Fin k, ¬ H.Adj z1 (q j1) ∧ ¬ H.Adj z2 (q j2) ∧
      (H.Adj z1 z2 → j1 ≠ j2) := by
    by_cases hadj : H.Adj z1 z2
    · by_cases hne : i1 ≠ i2
      · exact ⟨i1, i2, hi1, hi2, fun _ => hne⟩
      · push Not at hne
        subst hne
        by_cases h1 : ∃ j1 : Fin k, j1 ≠ i1 ∧ ¬ H.Adj z1 (q j1)
        · rcases h1 with ⟨j1, hj1, hna⟩
          exact ⟨j1, i1, hna, hi2, fun _ => hj1⟩
        · by_cases h2 : ∃ j2 : Fin k, j2 ≠ i1 ∧ ¬ H.Adj z2 (q j2)
          · rcases h2 with ⟨j2, hj2, hna⟩
            exact ⟨i1, j2, hi1, hna, fun _ => hj2.symm⟩
          · push Not at h1 h2
            exfalso
            apply hno
            let q' : Fin (k + 1) → Fin (k + 2) := fun j =>
              if h : j.1 < k then
                if ⟨j.1, h⟩ = i1 then z1 else q ⟨j.1, h⟩
              else z2
            refine ⟨q', fun a b hab => ?_⟩
            by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
            · simp only [q', ha, hb, ↓reduceDIte]
              by_cases hai : ⟨a.1, ha⟩ = i1 <;> by_cases hbi : ⟨b.1, hb⟩ = i1
              · exfalso
                have hae : a.1 = i1.1 := congrArg Fin.val hai
                have hbe : b.1 = i1.1 := congrArg Fin.val hbi
                exact hab (Fin.ext (by omega))
              · simp only [hai, hbi, ↓reduceIte]
                exact h1 ⟨b.1, hb⟩ hbi
              · simp only [hai, hbi, ↓reduceIte]
                exact (h1 ⟨a.1, ha⟩ hai).symm
              · simp only [hai, hbi, ↓reduceIte]
                exact hq ⟨a.1, ha⟩ ⟨b.1, hb⟩
                  (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
            · simp only [q', ha, hb, ↓reduceDIte]
              by_cases hai : ⟨a.1, ha⟩ = i1
              · simp only [hai, ↓reduceIte]; exact hadj
              · simp only [hai, ↓reduceIte]; exact (h2 ⟨a.1, ha⟩ hai).symm
            · simp only [q', ha, hb, ↓reduceDIte]
              by_cases hbi : ⟨b.1, hb⟩ = i1
              · simp only [hbi, ↓reduceIte]; exact hadj.symm
              · simp only [hbi, ↓reduceIte]; exact h2 ⟨b.1, hb⟩ hbi
            · exfalso; have := a.2; have := b.2; exact hab (Fin.ext (by omega))
    · exact ⟨i1, i2, hi1, hi2, fun h => absurd h hadj⟩
  rcases hpair with ⟨j1, j2, hj1, hj2, hj12⟩
  let col : Fin (k + 2) → Fin k := fun x =>
    if h : x ∈ S then (Finset.mem_image.mp h).choose
    else if x = z1 then j1 else j2
  have hcol_q : ∀ j : Fin k, col (q j) = j := by
    intro j
    have hm : q j ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    simp only [col, hm, ↓reduceDIte]
    exact hinj (Finset.mem_image.mp hm).choose_spec.2
  have hcol_z1 : col z1 = j1 := by simp [col, hz1]
  have hcol_z2 : col z2 = j2 := by simp [col, hz2, Ne.symm hz12]
  refine ⟨col, fun u v huv => ?_⟩
  rcases hcover u with rfl | rfl | hu <;> rcases hcover v with rfl | rfl | hv
  · exact absurd huv (H.loopless.irrefl _)
  · rw [hcol_z1, hcol_z2]; exact hj12 huv
  · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    rw [hcol_z1, hcol_q]; intro heq; subst heq; exact hj1 huv
  · rw [hcol_z2, hcol_z1]; exact (hj12 huv.symm).symm
  · exact absurd huv (H.loopless.irrefl _)
  · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    rw [hcol_z2, hcol_q]; intro heq; subst heq; exact hj2 huv
  · rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    rw [hcol_q, hcol_z1]; intro heq; subst heq; exact hj1 huv.symm
  · rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    rw [hcol_q, hcol_z2]; intro heq; subst heq; exact hj2 huv.symm
  · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    rw [hcol_q, hcol_q]; intro heq; subst heq; exact H.loopless.irrefl _ huv

private def delVert {n : ℕ} (H : SimpleGraph (Fin (n + 1))) (v : Fin (n + 1)) :
    SimpleGraph (Fin n) where
  Adj i j := H.Adj (v.succAbove i) (v.succAbove j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩

private def predAboveNe {n : ℕ} (v u : Fin (n + 1)) (hu : u ≠ v) : Fin n :=
  if h : u.1 < v.1 then ⟨u.1, by have := v.2; omega⟩
  else ⟨u.1 - 1, by have := u.2; have : u.1 ≠ v.1 := fun e => hu (Fin.ext e); omega⟩

private lemma predAboveNe_succAbove {n : ℕ} (v : Fin (n + 1)) (i : Fin n) :
    predAboveNe v (v.succAbove i) (v.succAbove_ne i) = i := by
  have hi := i.2; have hv := v.2
  ext
  by_cases h : i.1 < v.1
  · have hlt : i.castSucc < v := h
    have hs : (v.succAbove i).1 = i.1 := by rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    simp only [predAboveNe, hs, h, ↓reduceDIte]
  · have hge : v ≤ i.castSucc := Nat.le_of_not_lt h
    have hs : (v.succAbove i).1 = i.1 + 1 := by rw [Fin.succAbove_of_le_castSucc _ _ hge]; rfl
    have hnot : ¬ (i.1 + 1 < v.1) := by omega
    simp only [predAboveNe, hs, hnot, ↓reduceDIte]
    omega

private lemma succAbove_predAboveNe {n : ℕ} (v u : Fin (n + 1)) (hu : u ≠ v) :
    v.succAbove (predAboveNe v u hu) = u := by
  have hu2 := u.2; have hv2 := v.2
  have hne : u.1 ≠ v.1 := fun e => hu (Fin.ext e)
  ext
  by_cases h : u.1 < v.1
  · have hp : (predAboveNe v u hu).1 = u.1 := by simp only [predAboveNe, h, ↓reduceDIte]
    have hlt : (predAboveNe v u hu).castSucc < v := by show (predAboveNe v u hu).1 < v.1; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; exact hp
  · have hp : (predAboveNe v u hu).1 = u.1 - 1 := by simp only [predAboveNe, h, ↓reduceDIte]
    have hge : v ≤ (predAboveNe v u hu).castSucc := by show v.1 ≤ (predAboveNe v u hu).1; omega
    rw [Fin.succAbove_of_le_castSucc _ _ hge]
    show (predAboveNe v u hu).1 + 1 = u.1
    omega


private lemma core_delete_universal {n : ℕ} (hn3 : 3 ≤ n) (hn6 : n ≤ 6)
    {H : SimpleGraph (Fin (n + 1))} (hc : IsCore H) (v : Fin (n + 1))
    (huniv : ∀ u, u ≠ v → H.Adj v u) :
    IsCore (delVert H v) ∧ (delVert H v).Connected := by
  classical
  let H' := delVert H v
  have hcore' : IsCore H' := by
    intro g
    let inv := predAboveNe v
    have hsi := predAboveNe_succAbove v
    have his := succAbove_predAboveNe v
    let gext : H →g H :=
      { toFun := fun u => if h : u = v then v else v.succAbove (g (inv u h))
        map_rel' := by
          intro a b hab
          by_cases ha : a = v
          · have hbv : b ≠ v := (H.ne_of_adj (ha ▸ hab)).symm
            simp only [ha, ↓reduceDIte, hbv]
            exact huniv _ (v.succAbove_ne _)
          · by_cases hb : b = v
            · simp only [ha, hb, ↓reduceDIte]
              exact (huniv _ (v.succAbove_ne _)).symm
            · simp only [ha, hb, ↓reduceDIte]
              have hab' : H'.Adj (inv a ha) (inv b hb) := by
                show H.Adj (v.succAbove (inv a ha)) (v.succAbove (inv b hb))
                rw [his a ha, his b hb]
                exact hab
              exact g.map_rel hab' }
    have hbij := hc gext
    apply Finite.injective_iff_bijective.mp
    intro i j hij
    have hgi : gext (v.succAbove i) = v.succAbove (g i) := by
      simp [gext, v.succAbove_ne i, inv, hsi]
    have hgj : gext (v.succAbove j) = v.succAbove (g j) := by
      simp [gext, v.succAbove_ne j, inv, hsi]
    have heq : v.succAbove i = v.succAbove j := hbij.1 (by rw [hgi, hgj, hij])
    exact Fin.succAbove_right_injective heq
  refine ⟨hcore', ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_contra hnotconn
  have hex : ∃ u0 u1 : Fin n, ¬ H'.Reachable u0 u1 := by
    by_contra hall
    push Not at hall
    exact hnotconn ⟨hall⟩
  rcases hex with ⟨u0, u1, hu01⟩
  let A : Finset (Fin n) := Finset.univ.filter (fun x => H'.Reachable u0 x)
  let B : Finset (Fin n) := Finset.univ \ A
  have hu0A : u0 ∈ A := by simp [A]
  have hu1B : u1 ∈ B := by simp [B, A, hu01]
  have hno_cross : ∀ a ∈ A, ∀ b ∈ B, ¬ H'.Adj a b := by
    intro a ha b hb hab
    have hreach : H'.Reachable u0 b :=
      (Finset.mem_filter.mp ha).2.trans hab.reachable
    have hbA : b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hreach⟩
    exact (Finset.mem_sdiff.mp hb).2 hbA
  have hno_iso : ∀ x : Fin n, ∃ y : Fin n, H'.Adj x y := by
    intro x
    by_contra hnone
    push Not at hnone
    have hex_ne : ∃ z : Fin n, z ≠ x := by
      rcases (show x.1 = 0 ∨ x.1 ≠ 0 by omega) with h0 | h0
      · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    rcases hex_ne with ⟨z, hzx⟩
    have hdom : ∀ w : Fin (n + 1), H.Adj (v.succAbove x) w → H.Adj (v.succAbove z) w := by
      intro w hxw
      by_cases hw : w = v
      · rw [hw]; exact (huniv _ (v.succAbove_ne z)).symm
      · have hsw := succAbove_predAboveNe v w hw
        rw [← hsw] at hxw
        exact absurd hxw (hnone (predAboveNe v w hw))
    have heq := core_no_domination hc hdom
    exact hzx (Fin.succAbove_right_injective heq).symm
  have hge2 : ∀ S : Finset (Fin n), S.Nonempty → (∀ a ∈ S, ∀ b ∉ S, ¬ H'.Adj a b) → 2 ≤ S.card := by
    intro S ⟨a, ha⟩ hsep
    rcases hno_iso a with ⟨b, hab⟩
    have hb : b ∈ S := by
      by_contra hnot
      exact hsep a ha b hnot hab
    have hne : a ≠ b := H'.ne_of_adj hab
    have hsub : ({a, b} : Finset (Fin n)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hne
    exact hc2 ▸ Finset.card_le_card hsub
  have hA_sep : ∀ a ∈ A, ∀ b ∉ A, ¬ H'.Adj a b := fun a ha b hb =>
    hno_cross a ha b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)
  have hB_sep : ∀ b ∈ B, ∀ a ∉ B, ¬ H'.Adj b a := by
    intro b hb a ha hba
    have haA : a ∈ A := by
      by_contra hnot
      exact ha (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hnot⟩)
    exact hno_cross a haA b hb hba.symm
  have hA2 : 2 ≤ A.card := hge2 A ⟨u0, hu0A⟩ hA_sep
  have hB2 : 2 ≤ B.card := hge2 B ⟨u1, hu1B⟩ hB_sep
  have hsum : A.card + B.card = n := by
    have h1 : (Finset.univ \ A).card + A.card = n := by
      simpa [Finset.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    show A.card + (Finset.univ \ A).card = n
    omega
  have hno_bip_side : ∀ (X Y : Finset (Fin n)), (∀ x ∈ X, ∀ y ∈ Y, ¬ H'.Adj x y) →
      (∀ z : Fin n, z ∈ X ∨ z ∈ Y) → Disjoint X Y → X.Nonempty → Y.Nonempty →
      (∃ col : Fin n → Bool, ∀ x ∈ X, ∀ y ∈ X, H'.Adj x y → col x ≠ col y) → False := by
    intro X Y hnc hcov hdisj ⟨x0, hx0⟩ ⟨y0, hy0⟩ ⟨col, hcol⟩
    rcases hno_iso y0 with ⟨y1, hy01⟩
    have hy1 : y1 ∈ Y := by
      rcases hcov y1 with hX | hY
      · exact absurd hy01.symm (hnc y1 hX y0 hy0)
      · exact hY
    let f : H' →g H' :=
      { toFun := fun z => if z ∈ X then (if col z then y0 else y1) else z
        map_rel' := by
          intro a b hab
          by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
          · simp only [ha, hb, ↓reduceIte]
            have hne := hcol a ha b hb hab
            cases hca : col a <;> cases hcb : col b <;> simp_all [hy01.symm]
          · exfalso
            rcases hcov b with hX | hY
            · exact hb hX
            · exact hnc a ha b hY hab
          · exfalso
            rcases hcov a with hX | hY
            · exact ha hX
            · exact hnc b hb a hY hab.symm
          · simp only [ha, hb, ↓reduceIte]; exact hab }
    have hsurj := (hcore' f).2
    rcases hsurj x0 with ⟨z, hz⟩
    change (if z ∈ X then (if col z then y0 else y1) else z) = x0 at hz
    by_cases hzx : z ∈ X
    · simp only [hzx, ↓reduceIte] at hz
      have hx0Y : x0 ∈ Y := by
        split_ifs at hz
        · exact hz ▸ hy0
        · exact hz ▸ hy1
      exact Finset.disjoint_left.mp hdisj hx0 hx0Y
    · simp only [hzx, ↓reduceIte] at hz
      exact hzx (hz ▸ hx0)
  have hle3_tri_or_bip : ∀ X : Finset (Fin n), X.card ≤ 3 →
      (∃ a b c, a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj c a) ∨
      (∃ col : Fin n → Bool, ∀ x ∈ X, ∀ y ∈ X, H'.Adj x y → col x ≠ col y) := by
    intro X hX3
    by_cases htri : ∃ a b c, a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ H'.Adj a b ∧ H'.Adj b c ∧ H'.Adj c a
    · exact Or.inl htri
    · right
      rcases (show X.card ≤ 2 ∨ X.card = 3 by omega) with h2 | h3
      · rcases (show X.card = 0 ∨ X.card = 1 ∨ X.card = 2 by omega) with h0 | h1 | h2'
        · refine ⟨fun _ => false, fun x hx => ?_⟩
          rw [Finset.card_eq_zero.mp h0] at hx; cases hx
        · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
          refine ⟨fun _ => false, fun x hx y hy hxy => ?_⟩
          simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy
          exact absurd hxy (H'.loopless.irrefl _)
        · rcases Finset.card_eq_two.mp h2' with ⟨a, b, hab, rfl⟩
          refine ⟨fun z => z == a, fun x hx y hy hxy => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd hxy (H'.loopless.irrefl _)
          · simp [hab.symm]
          · simp [hab.symm]
          · exact absurd hxy (H'.loopless.irrefl _)
      · rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
        by_cases h1 : H'.Adj a b
        · by_cases h2 : H'.Adj b c
          · have h3' : ¬ H'.Adj c a := fun h => htri ⟨a, b, c, by simp, by simp, by simp, h1, h2, h⟩
            refine ⟨fun z => z == b, fun x hx y hy hxy => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            all_goals
              first
              | exact absurd hxy (H'.loopless.irrefl _)
              | exact absurd hxy h3'
              | exact absurd hxy.symm h3'
              | (intro h; simp_all)
          · refine ⟨fun z => z == a, fun x hx y hy hxy => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            all_goals
              first
              | exact absurd hxy (H'.loopless.irrefl _)
              | exact absurd hxy h2
              | exact absurd hxy.symm h2
              | (intro h; simp_all)
        · refine ⟨fun z => z == c, fun x hx y hy hxy => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          all_goals
            first
            | exact absurd hxy (H'.loopless.irrefl _)
            | exact absurd hxy h1
            | exact absurd hxy.symm h1
            | (intro h; simp_all)
  have hcovAB : ∀ z : Fin n, z ∈ A ∨ z ∈ B := fun z =>
    if h : z ∈ A then Or.inl h else Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h⟩)
  have hdisjAB : Disjoint A B := Finset.disjoint_sdiff
  by_cases hA3 : A.card ≤ 3
  · rcases hle3_tri_or_bip A hA3 with ⟨a1, a2, a3, ha1, ha2, ha3, hab, hbc, hca⟩ | hbipA
    · have hA_eq3 : A.card = 3 := by
        have h12 : a1 ≠ a2 := H'.ne_of_adj hab
        have h13 : a1 ≠ a3 := (H'.ne_of_adj hca).symm
        have h23 : a2 ≠ a3 := H'.ne_of_adj hbc
        have hsub : ({a1, a2, a3} : Finset (Fin n)) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : ({a1, a2, a3} : Finset (Fin n)).card = 3 := by
          simp [Finset.card_insert_of_notMem, h12, h13, h23]
        have := Finset.card_le_card hsub
        omega
      have hB3 : B.card ≤ 3 := by omega
      rcases hle3_tri_or_bip B hB3 with ⟨b1, b2, b3, hb1, hb2, hb3, hb12, hb23, hb31⟩ | hbipB
      · have hB_eq3 : B.card = 3 := by
          have h12 : b1 ≠ b2 := H'.ne_of_adj hb12
          have h13 : b1 ≠ b3 := (H'.ne_of_adj hb31).symm
          have h23 : b2 ≠ b3 := H'.ne_of_adj hb23
          have hsub : ({b1, b2, b3} : Finset (Fin n)) ⊆ B := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hc3 : ({b1, b2, b3} : Finset (Fin n)).card = 3 := by
            simp [Finset.card_insert_of_notMem, h12, h13, h23]
          have := Finset.card_le_card hsub
          omega
        have hA_eq : A = {a1, a2, a3} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · have h12 : a1 ≠ a2 := H'.ne_of_adj hab
            have h13 : a1 ≠ a3 := (H'.ne_of_adj hca).symm
            have h23 : a2 ≠ a3 := H'.ne_of_adj hbc
            rw [hA_eq3]; simp [Finset.card_insert_of_notMem, h12, h13, h23]
        let f : H' →g H' :=
          { toFun := fun z =>
              if z = a1 then b1 else if z = a2 then b2 else if z = a3 then b3 else z
            map_rel' := by
              intro x y hxy
              by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
              · rw [hA_eq] at hx hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                have h12 : a1 ≠ a2 := H'.ne_of_adj hab
                have h13 : a1 ≠ a3 := (H'.ne_of_adj hca).symm
                have h23 : a2 ≠ a3 := H'.ne_of_adj hbc
                rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                · exact absurd hxy (H'.loopless.irrefl _)
                · simp only [↓reduceIte, h12.symm]; exact hb12
                · simp only [↓reduceIte, h13.symm, h23.symm]; exact hb31.symm
                · simp only [↓reduceIte, h12.symm]; exact hb12.symm
                · exact absurd hxy (H'.loopless.irrefl _)
                · simp only [↓reduceIte, h12.symm, h13.symm, h23.symm]; exact hb23
                · simp only [↓reduceIte, h13.symm, h23.symm]; exact hb31
                · simp only [↓reduceIte, h12.symm, h13.symm, h23.symm]; exact hb23.symm
                · exact absurd hxy (H'.loopless.irrefl _)
              · exfalso; rcases hcovAB y with h | h; exact hy h; exact hno_cross x hx y h hxy
              · exfalso; rcases hcovAB x with h | h; exact hx h; exact hno_cross y hy x h hxy.symm
              · rw [hA_eq] at hx hy
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
                simp [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2, hxy] }
        have hsurj := (hcore' f).2
        rcases hsurj a1 with ⟨z, hz⟩
        change (if z = a1 then b1 else if z = a2 then b2 else if z = a3 then b3 else z) = a1 at hz
        split_ifs at hz
        · exact Finset.disjoint_left.mp hdisjAB ha1 (hz ▸ hb1)
        · exact Finset.disjoint_left.mp hdisjAB ha1 (hz ▸ hb2)
        · exact Finset.disjoint_left.mp hdisjAB ha1 (hz ▸ hb3)
        · exact absurd hz (by assumption)
      · exact hno_bip_side B A (fun b hb a ha hba => hno_cross a ha b hb hba.symm)
          (fun z => (hcovAB z).symm) hdisjAB.symm ⟨u1, hu1B⟩ ⟨u0, hu0A⟩ hbipB
    · exact hno_bip_side A B hno_cross hcovAB hdisjAB ⟨u0, hu0A⟩ ⟨u1, hu1B⟩ hbipA
  · have hB3 : B.card ≤ 3 := by omega
    rcases hle3_tri_or_bip B hB3 with ⟨b1, b2, b3, hb1, hb2, hb3, hb12, hb23, hb31⟩ | hbipB
    · have hB_eq3 : B.card = 3 := by
        have h12 : b1 ≠ b2 := H'.ne_of_adj hb12
        have h13 : b1 ≠ b3 := (H'.ne_of_adj hb31).symm
        have h23 : b2 ≠ b3 := H'.ne_of_adj hb23
        have hsub : ({b1, b2, b3} : Finset (Fin n)) ⊆ B := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc3 : ({b1, b2, b3} : Finset (Fin n)).card = 3 := by
          simp [Finset.card_insert_of_notMem, h12, h13, h23]
        have := Finset.card_le_card hsub
        omega
      omega
    · exact hno_bip_side B A (fun b hb a ha hba => hno_cross a ha b hb hba.symm)
        (fun z => (hcovAB z).symm) hdisjAB.symm ⟨u1, hu1B⟩ ⟨u0, hu0A⟩ hbipB

private lemma iso_add_univ_C5 {H : SimpleGraph (Fin 6)} (v : Fin 6)
    (huniv : ∀ u, u ≠ v → H.Adj v u) (e : delVert H v ≃g graphC5) :
    Nonempty (H ≃g graphC5p1) := by
  let inv := predAboveNe v
  have his := succAbove_predAboveNe v
  let toF : Fin 6 → Fin 6 := fun u =>
    if h : u = v then 5 else ⟨(e (inv u h)).1, by have := (e (inv u h)).2; omega⟩
  have hinj : Function.Injective toF := by
    intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · exact ha.trans hb.symm
    · simp only [toF, ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val hab; have := (e (inv b hb)).2; dsimp at hval; omega
    · simp only [toF, ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val hab; have := (e (inv a ha)).2; dsimp at hval; omega
    · simp only [toF, ha, hb, ↓reduceDIte] at hab
      have heq : e (inv a ha) = e (inv b hb) := Fin.ext (by simpa using congrArg Fin.val hab)
      have hinv : predAboveNe v a ha = predAboveNe v b hb := e.injective heq
      rw [← his a ha, ← his b hb, hinv]
  let eqv : Fin 6 ≃ Fin 6 := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp hinj)
  refine ⟨iso_of_equiv H graphC5p1 eqv ?_⟩
  intro a b
  show H.Adj a b ↔ adjC5p1 (toF a) (toF b) = true
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb
    exact iff_of_false (H.loopless.irrefl _) (by simp [toF, adjC5p1])
  · subst ha
    have hlt := (e (inv b hb)).2
    have hne : (5 : Fin 6) ≠ ⟨(e (inv b hb)).1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [toF, hb, adjC5p1, hne, huniv b hb]
  · subst hb
    have hlt := (e (inv a ha)).2
    have hne : (⟨(e (inv a ha)).1, by omega⟩ : Fin 6) ≠ 5 := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [toF, ha, adjC5p1, hne, (huniv a ha).symm]
  · simp only [toF, ha, hb, ↓reduceDIte]
    have h1 : H.Adj a b ↔ (delVert H v).Adj (inv a ha) (inv b hb) := by
      show H.Adj a b ↔ H.Adj (v.succAbove (inv a ha)) (v.succAbove (inv b hb))
      rw [his a ha, his b hb]
    rw [h1, ← e.map_rel_iff]
    show adjC5 (e (inv a ha)) (e (inv b hb)) = true ↔
      adjC5p1 ⟨(e (inv a ha)).1, _⟩ ⟨(e (inv b hb)).1, _⟩ = true
    have ha5 := (e (inv a ha)).2
    have hb5 := (e (inv b hb)).2
    have ha_ne : (e (inv a ha)).1 ≠ 5 := by omega
    have hb_ne : (e (inv b hb)).1 ≠ 5 := by omega
    simp [adjC5, adjC5p1, ha_ne, hb_ne]

private lemma adjC5p1_eq_adjC5p2 : ∀ x y : Fin 6,
    adjC5p1 x y = adjC5p2 ⟨x.1, by omega⟩ ⟨y.1, by omega⟩ := by decide

private lemma iso_add_univ_C5p1 {H : SimpleGraph (Fin 7)} (v : Fin 7)
    (huniv : ∀ u, u ≠ v → H.Adj v u) (e : delVert H v ≃g graphC5p1) :
    Nonempty (H ≃g graphC5p2) := by
  let inv := predAboveNe v
  have his := succAbove_predAboveNe v
  let toF : Fin 7 → Fin 7 := fun u =>
    if h : u = v then 6 else ⟨(e (inv u h)).1, by have := (e (inv u h)).2; omega⟩
  have hinj : Function.Injective toF := by
    intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · exact ha.trans hb.symm
    · simp only [toF, ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val hab; have := (e (inv b hb)).2; dsimp at hval; omega
    · simp only [toF, ha, hb, ↓reduceDIte] at hab
      have hval := congrArg Fin.val hab; have := (e (inv a ha)).2; dsimp at hval; omega
    · simp only [toF, ha, hb, ↓reduceDIte] at hab
      have heq : e (inv a ha) = e (inv b hb) := Fin.ext (by simpa using congrArg Fin.val hab)
      have hinv : predAboveNe v a ha = predAboveNe v b hb := e.injective heq
      rw [← his a ha, ← his b hb, hinv]
  let eqv : Fin 7 ≃ Fin 7 := Equiv.ofBijective toF (Finite.injective_iff_bijective.mp hinj)
  refine ⟨iso_of_equiv H graphC5p2 eqv ?_⟩
  intro a b
  show H.Adj a b ↔ adjC5p2 (toF a) (toF b) = true
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb
    exact iff_of_false (H.loopless.irrefl _) (by simp [toF, adjC5p2])
  · subst ha
    have hlt := (e (inv b hb)).2
    have hne : (6 : Fin 7) ≠ ⟨(e (inv b hb)).1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [toF, hb, adjC5p2, hne, huniv b hb]
  · subst hb
    have hlt := (e (inv a ha)).2
    have hne : (⟨(e (inv a ha)).1, by omega⟩ : Fin 7) ≠ 6 := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [toF, ha, adjC5p2, hne, (huniv a ha).symm]
  · simp only [toF, ha, hb, ↓reduceDIte]
    have h1 : H.Adj a b ↔ (delVert H v).Adj (inv a ha) (inv b hb) := by
      show H.Adj a b ↔ H.Adj (v.succAbove (inv a ha)) (v.succAbove (inv b hb))
      rw [his a ha, his b hb]
    rw [h1, ← e.map_rel_iff]
    show adjC5p1 (e (inv a ha)) (e (inv b hb)) = true ↔
      adjC5p2 ⟨(e (inv a ha)).1, _⟩ ⟨(e (inv b hb)).1, _⟩ = true
    have ha6 := (e (inv a ha)).2
    have hb6 := (e (inv b hb)).2
    rw [adjC5p1_eq_adjC5p2]

private lemma iso_add_univ_K {n : ℕ} {H : SimpleGraph (Fin (n + 1))} (v : Fin (n + 1))
    (huniv : ∀ u, u ≠ v → H.Adj v u) (e : delVert H v ≃g (⊤ : SimpleGraph (Fin n))) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin (n + 1)))) := by
  refine ⟨iso_of_equiv H ⊤ (Equiv.refl _) ?_⟩
  intro a b
  show H.Adj a b ↔ a ≠ b
  constructor
  · exact H.ne_of_adj
  · intro hab
    by_cases ha : a = v
    · subst ha; exact huniv b hab.symm
    · by_cases hb : b = v
      · subst hb; exact (huniv a hab).symm
      · have hsa := succAbove_predAboveNe v a ha
        have hsb := succAbove_predAboveNe v b hb
        have hiab : predAboveNe v a ha ≠ predAboveNe v b hb := fun h =>
          hab (by rw [← hsa, ← hsb, h])
        have hadj : (delVert H v).Adj (predAboveNe v a ha) (predAboveNe v b hb) :=
          e.map_rel_iff.mp (e.injective.ne hiab)
        show H.Adj a b
        rw [← hsa, ← hsb]
        exact hadj

private lemma tri_free_4_bipartite {H : SimpleGraph (Fin 4)} (hnt : ¬ HasClique H 3) :
    IsBipartite H := by
  classical
  have hno3 : ∀ a b c : Fin 4, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) := by
    intro a b c ⟨h1, h2, h3⟩
    apply hnt
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else c, fun i j hij => ?_⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hij
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
      | exact h3
      | exact h3.symm
  by_cases he : ∃ u v : Fin 4, H.Adj u v
  · rcases he with ⟨u, v, huv⟩
    have huv_ne : u ≠ v := H.ne_of_adj huv
    have hrem : (Finset.univ \ ({u, v} : Finset (Fin 4))).card = 2 := by
      have hsub : ({u, v} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair huv_ne, Finset.card_fin] at this
      omega
    rcases Finset.card_eq_two.mp hrem with ⟨x, y, hxy, hdiff⟩
    have hmem : ∀ z : Fin 4, z = u ∨ z = v ∨ z = x ∨ z = y := by
      intro z
      by_cases h1 : z = u; · exact Or.inl h1
      by_cases h2 : z = v; · exact Or.inr (Or.inl h2)
      have : z ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by simp [h1, h2]
      rw [hdiff] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hxu : x ≠ u := fun h => by
      have : x ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by rw [hdiff]; simp
      simp [h] at this
    have hxv : x ≠ v := fun h => by
      have : x ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by rw [hdiff]; simp
      simp [h] at this
    have hyu : y ≠ u := fun h => by
      have : y ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by rw [hdiff]; simp
      simp [h] at this
    have hyv : y ≠ v := fun h => by
      have : y ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by rw [hdiff]; simp
      simp [h] at this
    have hmk : ∀ cx cy : Bool,
        (H.Adj x u → cx ≠ true) → (H.Adj x v → cx ≠ false) →
        (H.Adj y u → cy ≠ true) → (H.Adj y v → cy ≠ false) →
        (H.Adj x y → cx ≠ cy) → IsBipartite H := by
      intro cx cy h1 h2 h3 h4 h5
      refine ⟨fun z => if z = u then true else if z = v then false else if z = x then cx else cy,
        fun a b hab => ?_⟩
      have hval : (if a = u then true else if a = v then false else if a = x then cx else cy) ≠
          (if b = u then true else if b = v then false else if b = x then cx else cy) := by
        rcases hmem a with rfl | rfl | rfl | rfl <;> rcases hmem b with rfl | rfl | rfl | rfl
        · exact absurd hab (H.loopless.irrefl _)
        · simp [huv_ne.symm]
        · simp only [↓reduceIte, hxu, hxv]; exact (h1 hab.symm).symm
        · simp only [↓reduceIte, hyu, hyv, hxy.symm]; exact (h3 hab.symm).symm
        · simp [huv_ne.symm]
        · exact absurd hab (H.loopless.irrefl _)
        · simp only [↓reduceIte, huv_ne.symm, hxu, hxv]; exact (h2 hab.symm).symm
        · simp only [↓reduceIte, huv_ne.symm, hyu, hyv, hxy.symm]; exact (h4 hab.symm).symm
        · simp only [↓reduceIte, hxu, hxv]; exact h1 hab
        · simp only [↓reduceIte, huv_ne.symm, hxu, hxv]; exact h2 hab
        · exact absurd hab (H.loopless.irrefl _)
        · simp only [↓reduceIte, hxu, hxv, hyu, hyv, hxy.symm]; exact h5 hab
        · simp only [↓reduceIte, hyu, hyv, hxy.symm]; exact h3 hab
        · simp only [↓reduceIte, huv_ne.symm, hyu, hyv, hxy.symm]; exact h4 hab
        · simp only [↓reduceIte, hxu, hxv, hyu, hyv, hxy.symm]; exact (h5 hab.symm).symm
        · exact absurd hab (H.loopless.irrefl _)
      exact hval
    by_cases hadjxy : H.Adj x y
    · by_cases hxu' : H.Adj x u
      · have hxv' : ¬ H.Adj x v := fun h => hno3 u v x ⟨huv, h.symm, hxu'⟩
        have hyu' : ¬ H.Adj y u := fun h => hno3 u x y ⟨hxu'.symm, hadjxy, h⟩
        exact hmk false true (fun _ => by decide) (fun h => absurd h hxv')
          (fun h => absurd h hyu') (fun _ => by decide) (fun _ => by decide)
      · by_cases hxv' : H.Adj x v
        · have hyv' : ¬ H.Adj y v := fun h => hno3 v x y ⟨hxv'.symm, hadjxy, h⟩
          exact hmk true false (fun h => absurd h hxu') (fun _ => by decide)
            (fun _ => by decide) (fun h => absurd h hyv') (fun _ => by decide)
        · by_cases hyu' : H.Adj y u
          · have hyv' : ¬ H.Adj y v := fun h => hno3 u v y ⟨huv, h.symm, hyu'⟩
            exact hmk true false (fun h => absurd h hxu') (fun h => absurd h hxv')
              (fun _ => by decide) (fun h => absurd h hyv') (fun _ => by decide)
          · exact hmk false true (fun h => absurd h hxu') (fun h => absurd h hxv')
              (fun h => absurd h hyu') (fun _ => by decide) (fun _ => by decide)
    · refine hmk (if H.Adj x u then false else true) (if H.Adj y u then false else true)
        ?_ ?_ ?_ ?_ (fun h => absurd h hadjxy)
      · intro h; simp [h]
      · intro h; have hn : ¬ H.Adj x u := fun h' => hno3 u v x ⟨huv, h.symm, h'⟩; simp [hn]
      · intro h; simp [h]
      · intro h; have hn : ¬ H.Adj y u := fun h' => hno3 u v y ⟨huv, h.symm, h'⟩; simp [hn]
  · push Not at he
    exact ⟨fun _ => false, fun u v huv => absurd huv (he u v)⟩

private lemma induced_c5_of_cycle5 {n : ℕ} {H : SimpleGraph (Fin n)}
    (hnt : ¬ HasClique H 3) (c : Fin 5 → Fin n)
    (h01 : H.Adj (c 0) (c 1)) (h12 : H.Adj (c 1) (c 2)) (h23 : H.Adj (c 2) (c 3))
    (h34 : H.Adj (c 3) (c 4)) (h40 : H.Adj (c 4) (c 0)) :
    ∃ e : Fin 5 ↪ Fin n, ∀ i j, H.Adj (e i) (e j) ↔ graphC5.Adj i j := by
  have hno3 : ∀ a b d : Fin n, ¬ (H.Adj a b ∧ H.Adj b d ∧ H.Adj d a) := by
    intro a b d ⟨h1, h2, h3⟩
    apply hnt
    refine ⟨fun i => if i = 0 then a else if i = 1 then b else d, fun i j hij => ?_⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hij
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
      | exact h3
      | exact h3.symm
  have n02 : ¬ H.Adj (c 0) (c 2) := fun h => hno3 (c 0) (c 1) (c 2) ⟨h01, h12, h.symm⟩
  have n13 : ¬ H.Adj (c 1) (c 3) := fun h => hno3 (c 1) (c 2) (c 3) ⟨h12, h23, h.symm⟩
  have n24 : ¬ H.Adj (c 2) (c 4) := fun h => hno3 (c 2) (c 3) (c 4) ⟨h23, h34, h.symm⟩
  have n30 : ¬ H.Adj (c 3) (c 0) := fun h => hno3 (c 3) (c 4) (c 0) ⟨h34, h40, h.symm⟩
  have n41 : ¬ H.Adj (c 4) (c 1) := fun h => hno3 (c 4) (c 0) (c 1) ⟨h40, h01, h.symm⟩
  have hinj : Function.Injective c := by
    intro i j hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | rfl
      | (exfalso; simp only [hij] at h01 h12 h23 h34 h40 n02 n13 n24 n30 n41;
         first
         | exact H.loopless.irrefl _ h01 | exact H.loopless.irrefl _ h12
         | exact H.loopless.irrefl _ h23 | exact H.loopless.irrefl _ h34
         | exact H.loopless.irrefl _ h40
         | exact n02 h40.symm | exact n13 h01.symm | exact n24 h12.symm
         | exact n30 h23.symm | exact n41 h34.symm)
  refine ⟨⟨c, hinj⟩, fun i j => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact iff_of_true h01 (by decide) | exact iff_of_true h01.symm (by decide)
    | exact iff_of_true h12 (by decide) | exact iff_of_true h12.symm (by decide)
    | exact iff_of_true h23 (by decide) | exact iff_of_true h23.symm (by decide)
    | exact iff_of_true h34 (by decide) | exact iff_of_true h34.symm (by decide)
    | exact iff_of_true h40 (by decide) | exact iff_of_true h40.symm (by decide)
    | exact iff_of_false (H.loopless.irrefl _) (by decide)
    | exact iff_of_false n02 (by decide) | exact iff_of_false (fun h => n02 h.symm) (by decide)
    | exact iff_of_false n13 (by decide) | exact iff_of_false (fun h => n13 h.symm) (by decide)
    | exact iff_of_false n24 (by decide) | exact iff_of_false (fun h => n24 h.symm) (by decide)
    | exact iff_of_false n30 (by decide) | exact iff_of_false (fun h => n30 h.symm) (by decide)
    | exact iff_of_false n41 (by decide) | exact iff_of_false (fun h => n41 h.symm) (by decide)

private lemma walk_parity_bipartite {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v) {u v : V} (p : G.Walk u v) :
    (col u = col v ↔ Even p.length) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hne := hcol a b hab
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    constructor
    · intro hac
      have hbc : col b ≠ col c := fun h => hne (hac.trans h.symm)
      intro hev
      exact hbc (ih.mpr hev)
    · intro hnot
      have hbc : col b ≠ col c := fun h => hnot (ih.mp h)
      exact bool_ne_step hne hbc

private lemma tri_free_step_path {n : ℕ} {H : SimpleGraph (Fin (n + 1))}
    (hnt : ¬ HasClique H 3) (hnb : ¬ IsBipartite H) (v : Fin (n + 1))
    (hbip : IsBipartite (delVert H v)) :
    ∃ (a b : Fin n) (p : (delVert H v).Walk a b),
      H.Adj v (v.succAbove a) ∧ H.Adj v (v.succAbove b) ∧
      p.IsPath ∧ Odd p.length ∧ 3 ≤ p.length := by
  classical
  let H' := delVert H v
  rcases hbip with ⟨col, hcol⟩
  have hex : ∃ a b : Fin n, H.Adj v (v.succAbove a) ∧ H.Adj v (v.succAbove b) ∧
      col a = true ∧ col b = false ∧ H'.Reachable a b := by
    by_contra hno
    push Not at hno
    let col' : Fin n → Bool := fun x =>
      if ∃ a : Fin n, H.Adj v (v.succAbove a) ∧ col a = true ∧ H'.Reachable a x then !(col x)
      else col x
    have hcol'_ok : ∀ x y : Fin n, H'.Adj x y → col' x ≠ col' y := by
      intro x y hxy
      have heq : (∃ a : Fin n, H.Adj v (v.succAbove a) ∧ col a = true ∧ H'.Reachable a x) ↔
          (∃ a : Fin n, H.Adj v (v.succAbove a) ∧ col a = true ∧ H'.Reachable a y) := by
        constructor <;> rintro ⟨a, ha1, ha2, hr⟩
        · exact ⟨a, ha1, ha2, hr.trans hxy.reachable⟩
        · exact ⟨a, ha1, ha2, hr.trans hxy.symm.reachable⟩
      have hne := hcol x y hxy
      by_cases hx : ∃ a : Fin n, H.Adj v (v.succAbove a) ∧ col a = true ∧ H'.Reachable a x
      · have hy : ∃ a : Fin n, H.Adj v (v.succAbove a) ∧ col a = true ∧ H'.Reachable a y :=
          heq.mp hx
        simp only [col', hx, hy, ↓reduceIte]
        cases hcx : col x <;> cases hcy : col y <;> simp_all
      · have hy : ¬ ∃ a : Fin n, H.Adj v (v.succAbove a) ∧ col a = true ∧ H'.Reachable a y :=
          fun h => hx (heq.mpr h)
        simp only [col', hx, hy, ↓reduceIte]
        exact hne
    have hnbr_false : ∀ x : Fin n, H.Adj v (v.succAbove x) → col' x = false := by
      intro x hxv
      cases hcx : col x
      · have hnot : ¬ ∃ a : Fin n, H.Adj v (v.succAbove a) ∧ col a = true ∧ H'.Reachable a x := by
          rintro ⟨a, ha1, ha2, hr⟩
          exact hno a x ha1 hxv ha2 hcx hr
        simp [col', hnot, hcx]
      · have hex' : ∃ a : Fin n, H.Adj v (v.succAbove a) ∧ col a = true ∧ H'.Reachable a x :=
          ⟨x, hxv, hcx, SimpleGraph.Reachable.refl x⟩
        simp [col', hex', hcx]
    apply hnb
    let inv := predAboveNe v
    have his := succAbove_predAboveNe v
    refine ⟨fun u => if h : u = v then true else col' (inv u h), fun x y hxy => ?_⟩
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst hx; subst hy; exact absurd hxy (H.loopless.irrefl _)
    · simp only [hx, ↓reduceDIte, hy]
      have h1 : H.Adj v (v.succAbove (inv y hy)) := by rw [his y hy]; exact hx ▸ hxy
      rw [hnbr_false (inv y hy) h1]; decide
    · simp only [hx, hy, ↓reduceDIte]
      have h1 : H.Adj v (v.succAbove (inv x hx)) := by rw [his x hx]; exact (hy ▸ hxy).symm
      rw [hnbr_false (inv x hx) h1]; decide
    · simp only [hx, hy, ↓reduceDIte]
      apply hcol'_ok
      show H.Adj (v.succAbove (inv x hx)) (v.succAbove (inv y hy))
      rw [his x hx, his y hy]
      exact hxy
  rcases hex with ⟨a, b, hva, hvb, hca, hcb, hreach⟩
  rcases hreach.exists_isPath with ⟨p, hp⟩
  have hodd : Odd p.length := by
    rw [← Nat.not_even_iff_odd]
    intro hev
    have := (walk_parity_bipartite hcol p).mpr hev
    rw [hca, hcb] at this
    cases this
  have hge3 : 3 ≤ p.length := by
    rcases hodd with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · exfalso
      have hlen1 : p.length = 1 := by omega
      cases p with
      | nil => simp at hlen1
      | @cons _ c _ hac p' =>
        simp only [SimpleGraph.Walk.length_cons] at hlen1
        have hp'0 : p'.length = 0 := by omega
        cases p' with
        | nil =>
          apply hnt
          refine ⟨fun i => if i = 0 then v else if i = 1 then v.succAbove a else v.succAbove b,
            fun i j hij => ?_⟩
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          all_goals
            first
            | exact absurd rfl hij
            | exact hva
            | exact hva.symm
            | exact hvb
            | exact hvb.symm
            | exact hac
            | exact hac.symm
        | cons _ _ => simp at hp'0
    · omega
  exact ⟨a, b, p, hva, hvb, hp, hodd, hge3⟩

private lemma path_length_lt_card {n : ℕ} {G : SimpleGraph (Fin n)} {a b : Fin n}
    {p : G.Walk a b} (hp : p.IsPath) : p.length < n := by
  have hnodup : p.support.Nodup := hp.support_nodup
  have hle : p.support.length ≤ Fintype.card (Fin n) := hnodup.length_le_card
  rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
  omega

private lemma tri_free_5_nonbip_iso_C5 {H : SimpleGraph (Fin 5)}
    (hnt : ¬ HasClique H 3) (hnb : ¬ IsBipartite H) : Nonempty (H ≃g graphC5) := by
  have hnt' : ¬ HasClique (delVert H 0) 3 := by
    rintro ⟨q, hq⟩
    exact hnt ⟨fun i => (0 : Fin 5).succAbove (q i), hq⟩
  have hbip : IsBipartite (delVert H 0) := tri_free_4_bipartite hnt'
  rcases tri_free_step_path hnt hnb 0 hbip with ⟨a, b, p, hva, hvb, hp, _, hge3⟩
  have hlt : p.length < 4 := path_length_lt_card hp
  have hlen3 : p.length = 3 := by omega
  cases p with
  | nil => simp at hlen3
  | @cons _ u1 _ h1 p1 =>
    cases p1 with
    | nil => simp at hlen3
    | @cons _ u2 _ h2 p2 =>
      cases p2 with
      | nil => simp at hlen3
      | @cons _ u3 _ h3 p3 =>
        cases p3 with
        | nil =>
          let c : Fin 5 → Fin 5 := fun
            | 0 => 0
            | 1 => (0 : Fin 5).succAbove a
            | 2 => (0 : Fin 5).succAbove u1
            | 3 => (0 : Fin 5).succAbove u2
            | 4 => (0 : Fin 5).succAbove b
          rcases induced_c5_of_cycle5 hnt c hva h1 h2 h3 hvb.symm with ⟨e, he⟩
          have hbij : Function.Bijective e := Finite.injective_iff_bijective.mp e.injective
          exact ⟨(iso_of_equiv graphC5 H (Equiv.ofBijective e hbij)
            (fun i j => (he i j).symm)).symm⟩
        | cons _ _ => simp at hlen3

private lemma tri_free_6_nonbip_has_C5 {H : SimpleGraph (Fin 6)}
    (hnt : ¬ HasClique H 3) (hnb : ¬ IsBipartite H) :
    ∃ e : Fin 5 ↪ Fin 6, ∀ i j, H.Adj (e i) (e j) ↔ graphC5.Adj i j := by
  have hnt' : ¬ HasClique (delVert H 0) 3 := fun ⟨q, hq⟩ =>
    hnt ⟨fun i => (0 : Fin 6).succAbove (q i), hq⟩
  by_cases hbip : IsBipartite (delVert H 0)
  · rcases tri_free_step_path hnt hnb 0 hbip with ⟨a, b, p, hva, hvb, hp, hodd, hge3⟩
    have hlt : p.length < 5 := path_length_lt_card hp
    rcases hodd with ⟨k, hk⟩
    have hlen3 : p.length = 3 := by omega
    cases p with
    | nil => simp at hlen3
    | @cons _ u1 _ h1 p1 =>
      cases p1 with
      | nil => simp at hlen3
      | @cons _ u2 _ h2 p2 =>
        cases p2 with
        | nil => simp at hlen3
        | @cons _ u3 _ h3 p3 =>
          cases p3 with
          | nil =>
            let c : Fin 5 → Fin 6 := fun
              | 0 => 0
              | 1 => (0 : Fin 6).succAbove a
              | 2 => (0 : Fin 6).succAbove u1
              | 3 => (0 : Fin 6).succAbove u2
              | 4 => (0 : Fin 6).succAbove b
            exact induced_c5_of_cycle5 hnt c hva h1 h2 h3 hvb.symm
          | cons _ _ => simp at hlen3
  · rcases tri_free_5_nonbip_iso_C5 hnt' hbip with ⟨iso⟩
    refine ⟨⟨fun i => (0 : Fin 6).succAbove (iso.symm i),
      Fin.succAbove_right_injective.comp iso.symm.injective⟩, fun i j => ?_⟩
    exact iso.symm.map_rel_iff

private lemma tri_free_7_nonbip_C5_or_C7 {H : SimpleGraph (Fin 7)}
    (hnt : ¬ HasClique H 3) (hnb : ¬ IsBipartite H) :
    Nonempty (H ≃g graphC7) ∨
    ∃ e : Fin 5 ↪ Fin 7, ∀ i j, H.Adj (e i) (e j) ↔ graphC5.Adj i j := by
  classical
  have hnt' : ¬ HasClique (delVert H 0) 3 := fun ⟨q, hq⟩ =>
    hnt ⟨fun i => (0 : Fin 7).succAbove (q i), hq⟩
  by_cases hbip : IsBipartite (delVert H 0)
  · rcases tri_free_step_path hnt hnb 0 hbip with ⟨a, b, p, hva, hvb, hp, hodd, hge3⟩
    have hlt : p.length < 6 := path_length_lt_card hp
    rcases hodd with ⟨k, hk⟩
    rcases (show p.length = 3 ∨ p.length = 5 by omega) with hlen3 | hlen5
    · right
      cases p with
      | nil => simp at hlen3
      | @cons _ u1 _ h1 p1 =>
        cases p1 with
        | nil => simp at hlen3
        | @cons _ u2 _ h2 p2 =>
          cases p2 with
          | nil => simp at hlen3
          | @cons _ u3 _ h3 p3 =>
            cases p3 with
            | nil =>
              let c : Fin 5 → Fin 7 := fun
                | 0 => 0
                | 1 => (0 : Fin 7).succAbove a
                | 2 => (0 : Fin 7).succAbove u1
                | 3 => (0 : Fin 7).succAbove u2
                | 4 => (0 : Fin 7).succAbove b
              exact induced_c5_of_cycle5 hnt c hva h1 h2 h3 hvb.symm
            | cons _ _ => simp at hlen3
    · have hnodup : p.support.Nodup := hp.support_nodup
      cases p with
      | nil => simp at hlen5
      | @cons _ u1 _ h1 p1 =>
        cases p1 with
        | nil => simp at hlen5
        | @cons _ u2 _ h2 p2 =>
          cases p2 with
          | nil => simp at hlen5
          | @cons _ u3 _ h3 p3 =>
            cases p3 with
            | nil => simp at hlen5
            | @cons _ u4 _ h4 p4 =>
              cases p4 with
              | nil => simp at hlen5
              | @cons _ u5 _ h5 p5 =>
                cases p5 with
                | nil =>
                  let c : Fin 7 → Fin 7 := fun
                    | 0 => 0
                    | 1 => (0 : Fin 7).succAbove a
                    | 2 => (0 : Fin 7).succAbove u1
                    | 3 => (0 : Fin 7).succAbove u2
                    | 4 => (0 : Fin 7).succAbove u3
                    | 5 => (0 : Fin 7).succAbove u4
                    | 6 => (0 : Fin 7).succAbove b
                  have hc_adj : ∀ i : Fin 7, H.Adj (c i) (c (nxt7 i)) := by
                    intro i
                    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega)
                      with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact hva
                    · exact h1
                    · exact h2
                    · exact h3
                    · exact h4
                    · exact h5
                    · exact hvb.symm
                  have hsupp : [a, u1, u2, u3, u4, b].Nodup := by
                    simpa [SimpleGraph.Walk.support_cons] using hnodup
                  have hc_inj : Function.Injective c := by
                    have hne0 : ∀ x : Fin 6, (0 : Fin 7).succAbove x ≠ 0 :=
                      fun x => (0 : Fin 7).succAbove_ne x
                    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                      not_or] at hsupp
                    intro i j hij
                    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega)
                      with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega)
                        with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    all_goals
                      first
                      | rfl
                      | exact absurd hij.symm (hne0 _)
                      | exact absurd hij (hne0 _)
                      | (have he := Fin.succAbove_right_injective hij; simp_all)
                  by_cases hchord : ∃ i j : Fin 7, ¬ graphC7.Adj i j ∧ H.Adj (c i) (c j)
                  · right
                    rcases hchord with ⟨i, j, hnc7, hij⟩
                    have hne : i ≠ j := fun e => H.loopless.irrefl _ (e ▸ hij)
                    let d : ℕ := (j.1 + 7 - i.1) % 7
                    have hd : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
                      have hi := i.2; have hj := j.2
                      have hne' : i.1 ≠ j.1 := fun e => hne (Fin.ext e)
                      have h1' : (i.1 + 1) % 7 ≠ j.1 := fun e =>
                        hnc7 (by simp [graphC7, mkBoolGraph, adjC7, e])
                      have h2' : (j.1 + 1) % 7 ≠ i.1 := fun e =>
                        hnc7 (by simp [graphC7, mkBoolGraph, adjC7, e])
                      omega
                    have hadd : ∀ s : Fin 7, H.Adj (c s) (c ⟨(s.1 + 1) % 7, by omega⟩) := hc_adj
                    have hno_d2 : ∀ s : Fin 7, ¬ H.Adj (c s) (c ⟨(s.1 + 2) % 7, by omega⟩) := by
                      intro s hs
                      apply hnt
                      let s1 : Fin 7 := ⟨(s.1 + 1) % 7, by omega⟩
                      let s2 : Fin 7 := ⟨(s.1 + 2) % 7, by omega⟩
                      have h_01 : H.Adj (c s) (c s1) := hadd s
                      have h_12 : H.Adj (c s1) (c s2) := by
                        have eq2 : (⟨(s1.1 + 1) % 7, by omega⟩ : Fin 7) = s2 := by
                          ext; dsimp [s1, s2]; omega
                        rw [← eq2]; exact hadd s1
                      refine ⟨fun t => if t = 0 then c s else if t = 1 then c s1 else c s2,
                        fun x y hxy => ?_⟩
                      rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;>
                        rcases (show y = 0 ∨ y = 1 ∨ y = 2 by omega) with rfl | rfl | rfl
                      all_goals
                        first
                        | exact absurd rfl hxy
                        | exact h_01
                        | exact h_01.symm
                        | exact h_12
                        | exact h_12.symm
                        | exact hs
                        | exact hs.symm
                    have hmk5 : ∀ s : Fin 7, H.Adj (c s) (c ⟨(s.1 + 3) % 7, by omega⟩) →
                        ∃ e : Fin 5 ↪ Fin 7, ∀ x y, H.Adj (e x) (e y) ↔ graphC5.Adj x y := by
                      intro s hs3
                      let p0 := s
                      let p1 : Fin 7 := ⟨(s.1 + 3) % 7, by omega⟩
                      let p2 : Fin 7 := ⟨(s.1 + 4) % 7, by omega⟩
                      let p3 : Fin 7 := ⟨(s.1 + 5) % 7, by omega⟩
                      let p4 : Fin 7 := ⟨(s.1 + 6) % 7, by omega⟩
                      have eq12 : (⟨(p1.1 + 1) % 7, by omega⟩ : Fin 7) = p2 := by
                        ext; dsimp [p1, p2]; omega
                      have eq23 : (⟨(p2.1 + 1) % 7, by omega⟩ : Fin 7) = p3 := by
                        ext; dsimp [p2, p3]; omega
                      have eq34 : (⟨(p3.1 + 1) % 7, by omega⟩ : Fin 7) = p4 := by
                        ext; dsimp [p3, p4]; omega
                      have eq40 : (⟨(p4.1 + 1) % 7, by omega⟩ : Fin 7) = p0 := by
                        ext; dsimp [p4, p0]; omega
                      exact induced_c5_of_cycle5 hnt
                        (fun | 0 => c p0 | 1 => c p1 | 2 => c p2 | 3 => c p3 | 4 => c p4)
                        hs3 (eq12 ▸ hadd p1) (eq23 ▸ hadd p2) (eq34 ▸ hadd p3) (eq40 ▸ hadd p4)
                    have hi2 := i.2; have hj2 := j.2
                    rcases hd with h2' | h3' | h4' | h5'
                    · exfalso
                      have eqj : (⟨(i.1 + 2) % 7, by omega⟩ : Fin 7) = j := by
                        ext; dsimp only; dsimp only [d] at h2'; omega
                      exact hno_d2 i (eqj ▸ hij)
                    · have eqj : (⟨(i.1 + 3) % 7, by omega⟩ : Fin 7) = j := by
                        ext; dsimp only; dsimp only [d] at h3'; omega
                      exact hmk5 i (eqj ▸ hij)
                    · have eqi : (⟨(j.1 + 3) % 7, by omega⟩ : Fin 7) = i := by
                        ext; dsimp only; dsimp only [d] at h4'; omega
                      exact hmk5 j (eqi ▸ hij.symm)
                    · exfalso
                      have eqi : (⟨(j.1 + 2) % 7, by omega⟩ : Fin 7) = i := by
                        ext; dsimp only; dsimp only [d] at h5'; omega
                      exact hno_d2 j (eqi ▸ hij.symm)
                  · left
                    push Not at hchord
                    have hbij : Function.Bijective c := Finite.injective_iff_bijective.mp hc_inj
                    refine ⟨(iso_of_equiv graphC7 H (Equiv.ofBijective c hbij)
                      (fun i j => ?_)).symm⟩
                    constructor
                    · intro hc7
                      have hstep : (i.1 + 1) % 7 = j.1 ∨ (j.1 + 1) % 7 = i.1 := by
                        have := hc7
                        simp [graphC7, mkBoolGraph, adjC7] at this
                        exact this
                      rcases hstep with h1' | h2'
                      · have eqj : nxt7 i = j := Fin.ext h1'
                        exact eqj ▸ hc_adj i
                      · have eqi : nxt7 j = i := Fin.ext h2'
                        exact (eqi ▸ hc_adj j).symm
                    · intro hadj
                      by_contra hnc7
                      exact hchord i j hnc7 hadj
                | cons _ _ => simp at hlen5
  · right
    rcases tri_free_6_nonbip_has_C5 hnt' hbip with ⟨e, he⟩
    refine ⟨⟨fun i => (0 : Fin 7).succAbove (e i),
      Fin.succAbove_right_injective.comp e.injective⟩, fun i j => he i j⟩


private lemma hall_three {β : Type} [DecidableEq β] (R : Fin 3 → β → Prop) (B : Finset β)
    (h1 : ∀ i : Fin 3, ∃ b ∈ B, R i b)
    (h2 : ∀ i j : Fin 3, i ≠ j → ∀ b ∈ B, ∃ b' ∈ B, b' ≠ b ∧ (R i b' ∨ R j b'))
    (h3 : ∀ b1 b2 : β, b1 ∈ B → b2 ∈ B →
      ∃ b3 ∈ B, b3 ≠ b1 ∧ b3 ≠ b2 ∧ (R 0 b3 ∨ R 1 b3 ∨ R 2 b3)) :
    ∃ b0 b1 b2 : β, b0 ∈ B ∧ b1 ∈ B ∧ b2 ∈ B ∧ b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
      R 0 b0 ∧ R 1 b1 ∧ R 2 b2 := by
  have hmatch2 : ∃ x0 x1 : β, x0 ∈ B ∧ x1 ∈ B ∧ x0 ≠ x1 ∧ R 0 x0 ∧ R 1 x1 := by
    rcases h1 0 with ⟨b0, hb0, hr0⟩
    rcases h2 0 1 (by decide) b0 hb0 with ⟨b1, hb1, hb10, hr01⟩
    rcases hr01 with hr0_1 | hr1_1
    · rcases h1 1 with ⟨x, hxB, hrx⟩
      by_cases hxb0 : x = b0
      · subst hxb0; exact ⟨b1, x, hb1, hb0, hb10, hr0_1, hrx⟩
      · exact ⟨b0, x, hb0, hxB, Ne.symm hxb0, hr0, hrx⟩
    · exact ⟨b0, b1, hb0, hb1, hb10.symm, hr0, hr1_1⟩
  rcases hmatch2 with ⟨x0, x1, hx0, hx1, hx01, hr0, hr1⟩
  rcases h3 x0 x1 hx0 hx1 with ⟨x2, hx2, hx20, hx21, hr012⟩
  rcases hr012 with hr0_2 | hr1_2 | hr2_2
  · rcases h1 2 with ⟨y, hyB, hry⟩
    by_cases hy0 : y = x0
    · subst hy0; exact ⟨x2, x1, y, hx2, hx1, hx0, hx21, hx20, hx01.symm, hr0_2, hr1, hry⟩
    · by_cases hy1 : y = x1
      · subst hy1
        rcases h2 1 2 (by decide) y hx1 with ⟨z, hzB, hzy, hrz⟩
        rcases hrz with hr1z | hr2z
        · by_cases hz0 : z = x0
          · subst hz0; exact ⟨x2, z, y, hx2, hx0, hx1, hx20, hx21, hx01, hr0_2, hr1z, hry⟩
          · exact ⟨x0, z, y, hx0, hzB, hx1, Ne.symm hz0, hx01, hzy, hr0, hr1z, hry⟩
        · by_cases hz0 : z = x0
          · subst hz0; exact ⟨x2, y, z, hx2, hx1, hx0, hx21, hx20, hx01.symm, hr0_2, hr1, hr2z⟩
          · exact ⟨x0, y, z, hx0, hx1, hzB, hx01, Ne.symm hz0, hzy.symm, hr0, hr1, hr2z⟩
      · exact ⟨x0, x1, y, hx0, hx1, hyB, hx01, Ne.symm hy0, Ne.symm hy1, hr0, hr1, hry⟩
  · rcases h1 2 with ⟨y, hyB, hry⟩
    by_cases hy1 : y = x1
    · subst hy1; exact ⟨x0, x2, y, hx0, hx2, hx1, hx20.symm, hx01, hx21, hr0, hr1_2, hry⟩
    · by_cases hy0 : y = x0
      · subst hy0
        rcases h2 0 2 (by decide) y hx0 with ⟨z, hzB, hzy, hrz⟩
        rcases hrz with hr0z | hr2z
        · by_cases hz1 : z = x1
          · subst hz1; exact ⟨z, x2, y, hx1, hx2, hx0, hx21.symm, hx01.symm, hx20, hr0z, hr1_2, hry⟩
          · exact ⟨z, x1, y, hzB, hx1, hx0, hz1, hzy, hx01.symm, hr0z, hr1, hry⟩
        · by_cases hz1 : z = x1
          · subst hz1; exact ⟨y, x2, z, hx0, hx2, hx1, hx20.symm, hx01, hx21, hr0, hr1_2, hr2z⟩
          · exact ⟨y, x1, z, hx0, hx1, hzB, hx01, hzy.symm, Ne.symm hz1, hr0, hr1, hr2z⟩
      · exact ⟨x0, x1, y, hx0, hx1, hyB, hx01, Ne.symm hy0, Ne.symm hy1, hr0, hr1, hry⟩
  · exact ⟨x0, x1, x2, hx0, hx1, hx2, hx01, hx20.symm, hx21.symm, hr0, hr1, hr2_2⟩

private lemma bipartite_three_matching {n : ℕ} {G : SimpleGraph (Fin n)} (hn : n = 6 ∨ n = 7)
    (hbip : IsBipartite G) (hnoind : ¬ HasIndep G (n - 2))
    (hnoiso : ∀ v : Fin n, ∃ u : Fin n, G.Adj v u) :
    ∃ (a0 b0 a1 b1 a2 b2 : Fin n),
      G.Adj a0 b0 ∧ G.Adj a1 b1 ∧ G.Adj a2 b2 ∧
      ({a0, b0, a1, b1, a2, b2} : Finset (Fin n)).card = 6 := by
  classical
  rcases hbip with ⟨col, hcol⟩
  let A0 : Finset (Fin n) := Finset.univ.filter (fun x => col x = true)
  let B0 : Finset (Fin n) := Finset.univ.filter (fun x => col x = false)
  have hno_ind : ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → S.card ≤ n - 3 := by
    intro S hS
    by_contra hgt
    rcases Finset.exists_subset_card_eq (by omega : n - 2 ≤ S.card) with ⟨T, hTS, hTc⟩
    let e : Fin (n - 2) ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc])).symm
    apply hnoind
    exact ⟨fun i => (e i).1, fun i j hij => e.injective (Subtype.ext hij),
      fun i j => hS _ (hTS (e i).2) _ (hTS (e j).2)⟩
  have hdisj0 : Disjoint A0 B0 := by
    rw [Finset.disjoint_left]; intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hy).2
    rw [h1] at h2; cases h2
  have hunion0 : A0 ∪ B0 = Finset.univ := by
    ext x; simp only [A0, B0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases col x <;> simp
  have hsum0 : A0.card + B0.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj0, hunion0, Finset.card_fin]
  have hindA0 : ∀ x ∈ A0, ∀ y ∈ A0, ¬ G.Adj x y := fun x hx y hy hxy =>
    hcol x y hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hindB0 : ∀ x ∈ B0, ∀ y ∈ B0, ¬ G.Adj x y := fun x hx y hy hxy =>
    hcol x y hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hA0_le : A0.card ≤ n - 3 := hno_ind A0 hindA0
  have hB0_le : B0.card ≤ n - 3 := hno_ind B0 hindB0
  have hpart : ∃ (A B : Finset (Fin n)), A.card = 3 ∧ B.card = n - 3 ∧ Disjoint A B ∧
      A ∪ B = Finset.univ ∧ (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) := by
    by_cases hA3 : A0.card = 3
    · exact ⟨A0, B0, hA3, by omega, hdisj0, hunion0, hindA0, hindB0⟩
    · exact ⟨B0, A0, by omega, by omega, hdisj0.symm, by rw [Finset.union_comm, hunion0],
        hindB0, hindA0⟩
  rcases hpart with ⟨A, B, hA3, hBn, hdisj, hunion, hindA, hindB⟩
  rcases Finset.card_eq_three.mp hA3 with ⟨a0, a1, a2, ha01, ha02, ha12, hAeq⟩
  let fA : Fin 3 → Fin n := fun | 0 => a0 | 1 => a1 | 2 => a2
  have hfA_mem : ∀ i : Fin 3, fA i ∈ A := by
    intro i; rw [hAeq]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [fA]
  have hfA_inj : Function.Injective fA := by
    intro i j hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    all_goals
      first
      | rfl
      | exact absurd hij ha01
      | exact absurd hij ha02
      | exact absurd hij ha12
      | exact absurd hij.symm ha01
      | exact absurd hij.symm ha02
      | exact absurd hij.symm ha12
  have h1 : ∀ i : Fin 3, ∃ b ∈ B, G.Adj (fA i) b := by
    intro i
    rcases hnoiso (fA i) with ⟨b, hfb⟩
    have hbB : b ∈ B := by
      have : b ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ b
      rcases Finset.mem_union.mp this with hbA | hbB
      · exact absurd hfb (hindA _ (hfA_mem i) _ hbA)
      · exact hbB
    exact ⟨b, hbB, hfb⟩
  have h2 : ∀ i j : Fin 3, i ≠ j → ∀ b ∈ B,
      ∃ b' ∈ B, b' ≠ b ∧ (G.Adj (fA i) b' ∨ G.Adj (fA j) b') := by
    intro i j hij b hb
    by_contra hnone; push Not at hnone
    let S : Finset (Fin n) := {fA i, fA j} ∪ B.erase b
    have hS_ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
      intro x hx y hy hxy
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_erase] at hx hy
      rcases hx with (rfl | rfl) | ⟨hxb, hxB⟩ <;> rcases hy with (rfl | rfl) | ⟨hyb, hyB⟩
      all_goals
        first
        | exact hindA _ (hfA_mem _) _ (hfA_mem _) hxy
        | exact hindB _ hxB _ hyB hxy
        | exact (hnone _ hyB hyb).1 hxy | exact (hnone _ hyB hyb).2 hxy
        | exact (hnone _ hxB hxb).1 hxy.symm | exact (hnone _ hxB hxb).2 hxy.symm
    have hds : Disjoint ({fA i, fA j} : Finset (Fin n)) (B.erase b) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hzA : z ∈ A := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl <;> exact hfA_mem _
      exact Finset.disjoint_left.mp hdisj hzA (Finset.mem_erase.mp hz2).2
    have hSc : S.card = n - 2 := by
      rw [Finset.card_union_of_disjoint hds, Finset.card_pair (hfA_inj.ne hij),
        Finset.card_erase_of_mem hb, hBn]; omega
    have hle := hno_ind S hS_ind
    omega
  have h3 : ∀ b1 b2 : Fin n, b1 ∈ B → b2 ∈ B →
      ∃ b3 ∈ B, b3 ≠ b1 ∧ b3 ≠ b2 ∧ (G.Adj (fA 0) b3 ∨ G.Adj (fA 1) b3 ∨ G.Adj (fA 2) b3) := by
    intro b1 b2 hb1 hb2
    by_contra hnone; push Not at hnone
    let S : Finset (Fin n) := A ∪ ((B.erase b1).erase b2)
    have hS_ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
      intro x hx y hy hxy
      simp only [S, Finset.mem_union, Finset.mem_erase] at hx hy
      rcases hx with hxA | ⟨hxb2, hxb1, hxB⟩ <;> rcases hy with hyA | ⟨hyb2, hyb1, hyB⟩
      · exact hindA x hxA y hyA hxy
      · rw [hAeq] at hxA; simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
        have h := hnone y hyB hyb1 hyb2
        rcases hxA with rfl | rfl | rfl
        · exact h.1 hxy
        · exact h.2.1 hxy
        · exact h.2.2 hxy
      · rw [hAeq] at hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        have h := hnone x hxB hxb1 hxb2
        rcases hyA with rfl | rfl | rfl
        · exact h.1 hxy.symm
        · exact h.2.1 hxy.symm
        · exact h.2.2 hxy.symm
      · exact hindB x hxB y hyB hxy
    have hds : Disjoint A ((B.erase b1).erase b2) := by
      rw [Finset.disjoint_left]; intro z hzA hzB
      exact Finset.disjoint_left.mp hdisj hzA (Finset.mem_erase.mp (Finset.mem_erase.mp hzB).2).2
    have hrem : n - 5 ≤ ((B.erase b1).erase b2).card := by
      have h1' : (B.erase b1).card = n - 4 := by rw [Finset.card_erase_of_mem hb1, hBn]; omega
      by_cases hb2' : b2 ∈ B.erase b1
      · rw [Finset.card_erase_of_mem hb2', h1']; omega
      · rw [Finset.erase_eq_of_notMem hb2', h1']; omega
    have hSc : n - 2 ≤ S.card := by
      rw [Finset.card_union_of_disjoint hds, hA3]; omega
    have hle := hno_ind S hS_ind
    omega
  rcases hall_three (fun i b => G.Adj (fA i) b) B h1 h2 h3 with
    ⟨b0, b1, b2, hb0, hb1, hb2, hb01, hb02, hb12, he0, he1, he2⟩
  refine ⟨a0, b0, a1, b1, a2, b2, he0, he1, he2, ?_⟩
  have hAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hdisj hx (h ▸ hy)
  have ha0A : a0 ∈ A := hfA_mem 0
  have ha1A : a1 ∈ A := hfA_mem 1
  have ha2A : a2 ∈ A := hfA_mem 2
  simp [Finset.card_insert_of_notMem, ha01, ha02, ha12, hb01, hb02, hb12,
    hAB a0 ha0A b0 hb0, hAB a0 ha0A b1 hb1, hAB a0 ha0A b2 hb2,
    hAB a1 ha1A b1 hb1, hAB a1 ha1A b2 hb2, hAB a2 ha2A b2 hb2,
    (hAB a1 ha1A b0 hb0).symm, (hAB a2 ha2A b0 hb0).symm, (hAB a2 ha2A b1 hb1).symm]

private lemma no_common_nbr_of_no_k4 {n : ℕ} {H : SimpleGraph (Fin n)} (hno4 : ¬ HasClique H 4)
    {a b c : Fin n} (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a)
    (u : Fin n) : ¬ (H.Adj u a ∧ H.Adj u b ∧ H.Adj u c) := by
  rintro ⟨h1, h2, h3⟩; apply hno4
  refine ⟨fun | 0 => u | 1 => a | 2 => b | 3 => c, fun i j hij => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hij
    | exact h1 | exact h1.symm | exact h2 | exact h2.symm
    | exact h3 | exact h3.symm | exact hab | exact hab.symm
    | exact hbc | exact hbc.symm | exact hca | exact hca.symm

private lemma k4free_alpha3_not_two_adj {H : SimpleGraph (Fin 7)}
    (hno4 : ¬ HasClique H 4) (hno3c : ¬ HasKCol H 3)
    {I R : Finset (Fin 7)} (hR : R = Finset.univ \ I)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v)
    {a b c w : Fin 7} (hRcov : ∀ u ∈ R, u = a ∨ u = b ∨ u = c ∨ u = w)
    (hI_safe : ∀ t ∈ I, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ w)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) :
    ¬ (H.Adj w a ∧ H.Adj w b ∧ ¬ H.Adj w c) := by
  classical
  rintro ⟨hwa, hwb, hwc⟩
  have hno_abw := no_common_nbr_of_no_k4 hno4 hab hwb.symm hwa
  have hno_abc := no_common_nbr_of_no_k4 hno4 hab hbc hca
  have hab_ne : a ≠ b := H.ne_of_adj hab
  have hbc_ne : b ≠ c := H.ne_of_adj hbc
  have hca_ne : c ≠ a := H.ne_of_adj hca
  have hwa_ne : w ≠ a := H.ne_of_adj hwa
  have hwb_ne : w ≠ b := H.ne_of_adj hwb
  apply hno3c
  let col : Fin 7 → Fin 3 := fun u =>
    if u = a then 0
    else if u = b then 1
    else if u = c ∨ u = w then 2
    else if ¬ H.Adj u a then 0
    else if ¬ H.Adj u b then 1
    else 2
  have hcol_R : col a = 0 ∧ col b = 1 ∧ col c = 2 ∧ col w = 2 := by
    simp [col, hab_ne.symm, hca_ne, hbc_ne.symm, hwa_ne, hwb_ne]
  have hRI : ∀ u ∈ R, ∀ v ∈ I, H.Adj u v → col u ≠ col v := by
    intro u hu v hvI huv
    have hvs := hI_safe v hvI
    have hcv : col v = if ¬ H.Adj v a then 0 else if ¬ H.Adj v b then 1 else 2 := by
      simp [col, hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2]
    rcases hRcov u hu with rfl | rfl | rfl | rfl
    · rw [hcol_R.1, hcv]; simp [huv.symm]; split_ifs <;> decide
    · rw [hcol_R.2.1, hcv]; by_cases ha : H.Adj v a <;> simp [ha, huv.symm]
    · rw [hcol_R.2.2.1, hcv]
      by_cases ha : H.Adj v a
      · by_cases hb : H.Adj v b
        · exact absurd ⟨ha, hb, huv.symm⟩ (hno_abc v)
        · simp [ha, hb]
      · simp [ha]
    · rw [hcol_R.2.2.2, hcv]
      by_cases ha : H.Adj v a
      · by_cases hb : H.Adj v b
        · exact absurd ⟨ha, hb, huv.symm⟩ (hno_abw v)
        · simp [ha, hb]
      · simp [ha]
  refine ⟨col, fun u v huv => ?_⟩
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
  · rcases hRcov u hu with rfl | rfl | rfl | rfl <;>
      rcases hRcov v hv with rfl | rfl | rfl | rfl
    · exact absurd huv (H.loopless.irrefl _)
    · rw [hcol_R.1, hcol_R.2.1]; decide
    · rw [hcol_R.1, hcol_R.2.2.1]; decide
    · rw [hcol_R.1, hcol_R.2.2.2]; decide
    · rw [hcol_R.2.1, hcol_R.1]; decide
    · exact absurd huv (H.loopless.irrefl _)
    · rw [hcol_R.2.1, hcol_R.2.2.1]; decide
    · rw [hcol_R.2.1, hcol_R.2.2.2]; decide
    · rw [hcol_R.2.2.1, hcol_R.1]; decide
    · rw [hcol_R.2.2.1, hcol_R.2.1]; decide
    · exact absurd huv (H.loopless.irrefl _)
    · exact absurd huv.symm hwc
    · rw [hcol_R.2.2.2, hcol_R.1]; decide
    · rw [hcol_R.2.2.2, hcol_R.2.1]; decide
    · exact absurd huv hwc
    · exact absurd huv (H.loopless.irrefl _)
  · have hvI : v ∈ I := by
      by_contra h; exact hv (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
    exact hRI u hu v hvI huv
  · have huI : u ∈ I := by
      by_contra h; exact hu (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
    exact (hRI v hv u huI huv.symm).symm
  · have huI : u ∈ I := by
      by_contra h; exact hu (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
    have hvI : v ∈ I := by
      by_contra h; exact hv (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
    exact absurd huv (hind u huI v hvI)

private lemma k4free_alpha3_force {H : SimpleGraph (Fin 7)}
    (hno4 : ¬ HasClique H 4) (hno3c : ¬ HasKCol H 3)
    {I R : Finset (Fin 7)} (hR : R = Finset.univ \ I)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v)
    {a p q' w : Fin 7} (hRcov : ∀ u ∈ R, u = a ∨ u = p ∨ u = q' ∨ u = w)
    (hI_safe : ∀ t ∈ I, t ≠ a ∧ t ≠ p ∧ t ≠ q' ∧ t ≠ w)
    (hwa_ne : w ≠ a) (hwq_ne : w ≠ q')
    (hap : H.Adj a p) (hpq : H.Adj p q') (hqa : H.Adj q' a) (hnp : ¬ H.Adj w p) :
    ∃ u ∈ I, H.Adj u a ∧ H.Adj u q' ∧ ¬ H.Adj u p ∧ H.Adj u w := by
  classical
  by_contra hnone; push Not at hnone
  have hpq_ne : p ≠ q' := H.ne_of_adj hpq
  have hap_ne : a ≠ p := H.ne_of_adj hap
  have hqa_ne : q' ≠ a := H.ne_of_adj hqa
  have hno_apq := no_common_nbr_of_no_k4 hno4 hap hpq hqa
  apply hno3c
  let col : Fin 7 → Fin 3 := fun u =>
    if u = a then 0
    else if u = p ∨ u = w then 1
    else if u = q' then 2
    else if ¬ H.Adj u a then 0
    else if ¬ H.Adj u q' then 2
    else 1
  have hcol_R : col a = 0 ∧ col p = 1 ∧ col q' = 2 ∧ col w = 1 := by
    simp [col, hap_ne.symm, hqa_ne, hpq_ne.symm, hwq_ne.symm, hwa_ne]
  have hRI : ∀ u ∈ R, ∀ v ∈ I, H.Adj u v → col u ≠ col v := by
    intro u hu v hvI huv
    have hvs := hI_safe v hvI
    have hcv : col v = if ¬ H.Adj v a then 0 else if ¬ H.Adj v q' then 2 else 1 := by
      simp [col, hvs.1, hvs.2.1, hvs.2.2.1, hvs.2.2.2]
    rcases hRcov u hu with rfl | rfl | rfl | rfl
    · rw [hcol_R.1, hcv]; simp [huv.symm]; split_ifs <;> decide
    · rw [hcol_R.2.1, hcv]
      by_cases ha : H.Adj v a
      · by_cases hq' : H.Adj v q'
        · exact absurd ⟨ha, huv.symm, hq'⟩ (hno_apq v)
        · simp [ha, hq']
      · simp [ha]
    · rw [hcol_R.2.2.1, hcv]; by_cases ha : H.Adj v a <;> simp [ha, huv.symm]
    · rw [hcol_R.2.2.2, hcv]
      by_cases ha : H.Adj v a
      · by_cases hq' : H.Adj v q'
        · exact absurd huv.symm (hnone v hvI ha hq' (fun hpv => hno_apq v ⟨ha, hpv, hq'⟩))
        · simp [ha, hq']
      · simp [ha]
  refine ⟨col, fun u v huv => ?_⟩
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
  · rcases hRcov u hu with rfl | rfl | rfl | rfl <;>
      rcases hRcov v hv with rfl | rfl | rfl | rfl
    · exact absurd huv (H.loopless.irrefl _)
    · rw [hcol_R.1, hcol_R.2.1]; decide
    · rw [hcol_R.1, hcol_R.2.2.1]; decide
    · rw [hcol_R.1, hcol_R.2.2.2]; decide
    · rw [hcol_R.2.1, hcol_R.1]; decide
    · exact absurd huv (H.loopless.irrefl _)
    · rw [hcol_R.2.1, hcol_R.2.2.1]; decide
    · exact absurd huv.symm hnp
    · rw [hcol_R.2.2.1, hcol_R.1]; decide
    · rw [hcol_R.2.2.1, hcol_R.2.1]; decide
    · exact absurd huv (H.loopless.irrefl _)
    · rw [hcol_R.2.2.1, hcol_R.2.2.2]; decide
    · rw [hcol_R.2.2.2, hcol_R.1]; decide
    · exact absurd huv hnp
    · rw [hcol_R.2.2.2, hcol_R.2.2.1]; decide
    · exact absurd huv (H.loopless.irrefl _)
  · have hvI : v ∈ I := by
      by_contra h; exact hv (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
    exact hRI u hu v hvI huv
  · have huI : u ∈ I := by
      by_contra h; exact hu (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
    exact (hRI v hv u huI huv.symm).symm
  · have huI : u ∈ I := by
      by_contra h; exact hu (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
    have hvI : v ∈ I := by
      by_contra h; exact hv (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
    exact absurd huv (hind u huI v hvI)

private lemma finset_triple_perm {α : Type} [DecidableEq α] (a b c : α) :
    ({a, c, b} : Finset α) = {a, b, c} ∧ ({b, c, a} : Finset α) = {a, b, c} ∧
    ({c, a, b} : Finset α) = {a, b, c} := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

private lemma k4free_alpha3_finish {H : SimpleGraph (Fin 7)}
    (hno4 : ¬ HasClique H 4) (hno3c : ¬ HasKCol H 3)
    {I R : Finset (Fin 7)} (hR : R = Finset.univ \ I)
    (hindI : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v)
    {x y z w : Fin 7} (hxy : H.Adj x y) (hyz : H.Adj y z) (hzx : H.Adj z x)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hRcov : ∀ u ∈ R, u = x ∨ u = y ∨ u = z ∨ u = w)
    (hI_disj : ∀ u ∈ I, u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ u ≠ w) :
    ∃ e : Fin 5 ↪ Fin 7, ∀ i j, H.Adj (e i) (e j) ↔ graphC5.Adj i j := by
  have hno_k4_xyz := no_common_nbr_of_no_k4 hno4 hxy hyz hzx
  have hnot_two : ∀ (a b c : Fin 7),
      ({a, b, c} : Finset (Fin 7)) = {x, y, z} →
      H.Adj a b → H.Adj b c → H.Adj c a →
      ¬ (H.Adj w a ∧ H.Adj w b ∧ ¬ H.Adj w c) := by
    intro a b c hset hab hbc hca
    have hcov' : ∀ u ∈ R, u = a ∨ u = b ∨ u = c ∨ u = w := by
      intro u hu
      rcases hRcov u hu with rfl | rfl | rfl | rfl
      · have h : u ∈ ({a, b, c} : Finset (Fin 7)) := by rw [hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h <;> simp [h]
      · have h : u ∈ ({a, b, c} : Finset (Fin 7)) := by rw [hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h <;> simp [h]
      · have h : u ∈ ({a, b, c} : Finset (Fin 7)) := by rw [hset]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h <;> simp [h]
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hsafe' : ∀ t ∈ I, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ w := by
      intro t ht; have ht0 := hI_disj t ht
      have hma : a ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
      have hmb : b ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
      have hmc : c ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb hmc
      exact ⟨by rcases hma with rfl | rfl | rfl <;> simp [ht0],
        by rcases hmb with rfl | rfl | rfl <;> simp [ht0],
        by rcases hmc with rfl | rfl | rfl <;> simp [ht0], ht0.2.2.2⟩
    exact k4free_alpha3_not_two_adj hno4 hno3c hR hindI hcov' hsafe' hab hbc hca
  have hperm_xyz := finset_triple_perm x y z
  have htwo_non : ∃ (a b c : Fin 7), ({a, b, c} : Finset (Fin 7)) = {x, y, z} ∧
      H.Adj a b ∧ H.Adj b c ∧ H.Adj c a ∧ ¬ H.Adj w b ∧ ¬ H.Adj w c := by
    by_cases hwx' : H.Adj w x <;> by_cases hwy' : H.Adj w y <;> by_cases hwz' : H.Adj w z
    · exact absurd ⟨hwx', hwy', hwz'⟩ (hno_k4_xyz w)
    · exact absurd ⟨hwx', hwy', hwz'⟩ (hnot_two x y z rfl hxy hyz hzx)
    · exact absurd ⟨hwx', hwz', hwy'⟩
        (hnot_two x z y hperm_xyz.1 hzx.symm hyz.symm hxy.symm)
    · exact ⟨x, y, z, rfl, hxy, hyz, hzx, hwy', hwz'⟩
    · exact absurd ⟨hwy', hwz', hwx'⟩
        (hnot_two y z x hperm_xyz.2.1 hyz hzx hxy)
    · exact ⟨y, z, x, hperm_xyz.2.1, hyz, hzx, hxy, hwz', hwx'⟩
    · exact ⟨z, x, y, hperm_xyz.2.2, hzx, hxy, hyz, hwx', hwy'⟩
    · exact ⟨x, y, z, rfl, hxy, hyz, hzx, hwy', hwz'⟩
  rcases htwo_non with ⟨a, b, c, hset, hab, hbc, hca, hnb, hnc⟩
  have hRcov' : ∀ u ∈ R, u = a ∨ u = b ∨ u = c ∨ u = w := by
    intro u hu
    rcases hRcov u hu with rfl | rfl | rfl | rfl
    · have : u ∈ ({a, b, c} : Finset (Fin 7)) := by rw [hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h <;> simp [h]
    · have : u ∈ ({a, b, c} : Finset (Fin 7)) := by rw [hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h <;> simp [h]
    · have : u ∈ ({a, b, c} : Finset (Fin 7)) := by rw [hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h <;> simp [h]
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hI_safe' : ∀ t ∈ I, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ w := by
    intro t ht; have ht0 := hI_disj t ht
    have hma : a ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
    have hmb : b ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
    have hmc : c ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb hmc
    exact ⟨by rcases hma with rfl | rfl | rfl <;> simp [ht0],
      by rcases hmb with rfl | rfl | rfl <;> simp [ht0],
      by rcases hmc with rfl | rfl | rfl <;> simp [ht0], ht0.2.2.2⟩
  have hwa_ne : w ≠ a := by
    have : a ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hwb_ne : w ≠ b := by
    have : b ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> assumption
  have hwc_ne : w ≠ c := by
    have : c ∈ ({x, y, z} : Finset (Fin 7)) := by rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> assumption
  rcases k4free_alpha3_force hno4 hno3c hR hindI hRcov' hI_safe' hwa_ne hwc_ne
      hab hbc hca hnb with ⟨u, huI, _, huc, hnub, huw⟩
  have hRcov_sw : ∀ z' ∈ R, z' = a ∨ z' = c ∨ z' = b ∨ z' = w := by
    intro z' hz'; rcases hRcov' z' hz' with h | h | h | h <;> tauto
  have hI_safe_sw : ∀ t ∈ I, t ≠ a ∧ t ≠ c ∧ t ≠ b ∧ t ≠ w := by
    intro t ht; have h := hI_safe' t ht; exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩
  rcases k4free_alpha3_force hno4 hno3c hR hindI hRcov_sw hI_safe_sw hwa_ne hwb_ne
      hca.symm hbc.symm hab.symm hnc with ⟨v, hvI, _, hvb, hnvc, hvw⟩
  have hnuv : ¬ H.Adj u v := hindI u huI v hvI
  have huv_ne : u ≠ v := fun h => hnvc (h ▸ huc)
  let c5 : Fin 5 → Fin 7 := fun | 0 => u | 1 => c | 2 => b | 3 => v | 4 => w
  have hinj : Function.Injective c5 := by
    have hu_s := hI_safe' u huI
    have hv_s := hI_safe' v hvI
    have hcb : c ≠ b := (H.ne_of_adj hbc).symm
    intro i j hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | rfl
      | exact absurd hij hu_s.2.2.1 | exact absurd hij.symm hu_s.2.2.1
      | exact absurd hij hu_s.2.1 | exact absurd hij.symm hu_s.2.1
      | exact absurd hij huv_ne | exact absurd hij.symm huv_ne
      | exact absurd hij hu_s.2.2.2 | exact absurd hij.symm hu_s.2.2.2
      | exact absurd hij hcb | exact absurd hij.symm hcb
      | exact absurd hij hv_s.2.2.1.symm | exact absurd hij.symm hv_s.2.2.1.symm
      | exact absurd hij hwc_ne.symm | exact absurd hij.symm hwc_ne.symm
      | exact absurd hij hv_s.2.1.symm | exact absurd hij.symm hv_s.2.1.symm
      | exact absurd hij hwb_ne.symm | exact absurd hij.symm hwb_ne.symm
      | exact absurd hij hv_s.2.2.2 | exact absurd hij.symm hv_s.2.2.2
  refine ⟨⟨c5, hinj⟩, fun i j => ?_⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  all_goals
    first
    | exact iff_of_true huc (by decide) | exact iff_of_true huc.symm (by decide)
    | exact iff_of_true hbc (by decide) | exact iff_of_true hbc.symm (by decide)
    | exact iff_of_true hvb (by decide) | exact iff_of_true hvb.symm (by decide)
    | exact iff_of_true hvw (by decide) | exact iff_of_true hvw.symm (by decide)
    | exact iff_of_true huw (by decide) | exact iff_of_true huw.symm (by decide)
    | exact iff_of_false (H.loopless.irrefl _) (by decide)
    | exact iff_of_false hnub (by decide) | exact iff_of_false (fun h => hnub h.symm) (by decide)
    | exact iff_of_false hnuv (by decide) | exact iff_of_false (fun h => hnuv h.symm) (by decide)
    | exact iff_of_false hnvc (by decide) | exact iff_of_false (fun h => hnvc h.symm) (by decide)
    | exact iff_of_false hnc (by decide) | exact iff_of_false (fun h => hnc h.symm) (by decide)
    | exact iff_of_false hnb (by decide) | exact iff_of_false (fun h => hnb h.symm) (by decide)

private lemma k4free_alpha3_7_has_C5 {H : SimpleGraph (Fin 7)}
    (hno4 : ¬ HasClique H 4) (hno3c : ¬ HasKCol H 3) (hind3 : HasIndep H 3) :
    ∃ e : Fin 5 ↪ Fin 7, ∀ i j, H.Adj (e i) (e j) ↔ graphC5.Adj i j := by
  classical
  rcases hind3 with ⟨q, hqinj, hqind⟩
  let I : Finset (Fin 7) := Finset.univ.image q
  have hI3 : I.card = 3 := by rw [Finset.card_image_of_injective _ hqinj, Finset.card_fin]
  let R : Finset (Fin 7) := Finset.univ \ I
  have hR4 : R.card = 4 := by
    have h1 : (Finset.univ \ I).card + I.card = 7 := by
      simpa [Finset.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    show (Finset.univ \ I).card = 4; omega
  have hindI : ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v := by
    intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact hqind i j
  let eR : Fin 4 ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR4])).symm
  let HR : SimpleGraph (Fin 4) :=
    { Adj := fun i j => H.Adj (eR i).1 (eR j).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩ }
  have hHR_nbip : ¬ IsBipartite HR := by
    rintro ⟨colR, hcolR⟩
    apply hno3c
    let col : Fin 7 → Fin 3 := fun x =>
      if h : x ∈ R then (if colR (eR.symm ⟨x, h⟩) then 1 else 2) else 0
    refine ⟨col, fun u v huv => ?_⟩
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
    · simp only [col, hu, hv, ↓reduceDIte]
      have hadj : HR.Adj (eR.symm ⟨u, hu⟩) (eR.symm ⟨v, hv⟩) := by
        show H.Adj (eR (eR.symm ⟨u, hu⟩)).1 (eR (eR.symm ⟨v, hv⟩)).1
        simpa using huv
      have hne := hcolR _ _ hadj
      cases h1 : colR (eR.symm ⟨u, hu⟩) <;> cases h2 : colR (eR.symm ⟨v, hv⟩) <;> simp_all
    · simp only [col, hu, hv, ↓reduceDIte]; split_ifs <;> decide
    · simp only [col, hu, hv, ↓reduceDIte]; split_ifs <;> decide
    · exfalso
      have huI : u ∈ I := by
        by_contra h; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
      have hvI : v ∈ I := by
        by_contra h; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
      exact hindI u huI v hvI huv
  have hHR_tri : HasClique HR 3 := by
    by_contra hnt; exact hHR_nbip (tri_free_4_bipartite hnt)
  rcases hHR_tri with ⟨t, ht⟩
  have htinj := clique_inj ht
  let Tset : Finset (Fin 4) := Finset.univ.image t
  have hT3 : Tset.card = 3 := by rw [Finset.card_image_of_injective _ htinj, Finset.card_fin]
  have hrem1 : (Finset.univ \ Tset).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Tset)
    rw [Finset.card_fin, hT3] at this; omega
  rcases Finset.card_eq_one.mp hrem1 with ⟨w0, hw0⟩
  have hw0_not : w0 ∉ Tset := (Finset.mem_sdiff.mp (by rw [hw0]; simp)).2
  let x := (eR (t 0)).1
  let y := (eR (t 1)).1
  let z := (eR (t 2)).1
  let w := (eR w0).1
  have hxy : H.Adj x y := ht 0 1 (by decide)
  have hyz : H.Adj y z := ht 1 2 (by decide)
  have hzx : H.Adj z x := ht 2 0 (by decide)
  have hRcov : ∀ u ∈ R, u = x ∨ u = y ∨ u = z ∨ u = w := by
    intro u hu
    let k := eR.symm ⟨u, hu⟩
    have huk : (eR k).1 = u := by simp [k]
    by_cases hk : k ∈ Tset
    · rcases Finset.mem_image.mp hk with ⟨i, _, hi⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · left; rw [← huk, ← hi]
      · right; left; rw [← huk, ← hi]
      · right; right; left; rw [← huk, ← hi]
    · have : k ∈ Finset.univ \ Tset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩
      rw [hw0, Finset.mem_singleton] at this
      right; right; right; rw [← huk, this]
  have hwx : w ≠ x := fun h => hw0_not (by
    have he : w0 = t 0 := eR.injective (Subtype.ext h)
    rw [he]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)
  have hwy : w ≠ y := fun h => hw0_not (by
    have he : w0 = t 1 := eR.injective (Subtype.ext h)
    rw [he]; exact Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩)
  have hwz : w ≠ z := fun h => hw0_not (by
    have he : w0 = t 2 := eR.injective (Subtype.ext h)
    rw [he]; exact Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, rfl⟩)
  have hI_disj : ∀ u ∈ I, u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ u ≠ w := by
    intro u hu
    have huR : u ∉ R := fun hr => (Finset.mem_sdiff.mp hr).2 hu
    exact ⟨fun h => huR (h ▸ (eR (t 0)).2), fun h => huR (h ▸ (eR (t 1)).2),
      fun h => huR (h ▸ (eR (t 2)).2), fun h => huR (h ▸ (eR w0).2)⟩
  exact k4free_alpha3_finish hno4 hno3c rfl hindI hxy hyz hzx hwx hwy hwz hRcov hI_disj

private inductive Cert7
  | k4 (a b c d : Fin 7)
  | col3 (r : Fin 5) (c5v c6v : Fin 3)
  | dom (u v : Fin 7)
  | iso (gid : Fin 6) (p : Fin 7 → Fin 7)

private def cert70 (n5 n6 : Nat) (e56 : Bool) : Cert7 :=
  match n5, n6, e56 with
  | 7, 7, false => .col3 3 2 2
  | 7, 7, true => .k4 0 1 5 6
  | 7, 11, false => .col3 4 2 2
  | 7, 11, true => .k4 0 1 5 6
  | 7, 13, false => .col3 3 2 0
  | 7, 13, true => .col3 3 2 0
  | 7, 14, false => .col3 4 2 2
  | 7, 14, true => .k4 1 2 5 6
  | 7, 19, false => .col3 3 2 2
  | 7, 19, true => .k4 0 1 5 6
  | 7, 21, false => .col3 3 2 2
  | 7, 21, true => .col3 4 2 1
  | 7, 22, false => .col3 3 2 2
  | 7, 22, true => .k4 1 2 5 6
  | 7, 25, false => .iso 0 (vec7 0 1 2 3 4 5 6)
  | 7, 25, true => .iso 3 (vec7 0 1 2 3 4 5 6)
  | 7, 26, false => .col3 3 2 1
  | 7, 26, true => .col3 3 2 1
  | 7, 28, false => .iso 0 (vec7 2 1 0 4 3 5 6)
  | 7, 28, true => .iso 3 (vec7 2 1 0 4 3 5 6)
  | 11, 7, false => .col3 4 2 2
  | 11, 7, true => .k4 0 1 5 6
  | 11, 11, false => .col3 0 1 1
  | 11, 11, true => .k4 0 1 5 6
  | 11, 13, false => .col3 1 0 2
  | 11, 13, true => .col3 1 0 2
  | 11, 14, false => .col3 0 1 2
  | 11, 14, true => .col3 0 1 2
  | 11, 19, false => .col3 2 2 2
  | 11, 19, true => .k4 0 1 5 6
  | 11, 21, false => .col3 0 1 0
  | 11, 21, true => .col3 0 1 0
  | 11, 22, false => .col3 0 1 2
  | 11, 22, true => .col3 0 1 2
  | 11, 25, false => .col3 1 0 2
  | 11, 25, true => .col3 1 0 2
  | 11, 26, false => .col3 0 1 2
  | 11, 26, true => .col3 0 1 2
  | 11, 28, false => .col3 0 1 2
  | 11, 28, true => .col3 0 1 2
  | 15, 7, false => .col3 4 2 2
  | 15, 7, true => .k4 0 1 5 6
  | 15, 11, false => .col3 4 2 2
  | 15, 11, true => .k4 0 1 5 6
  | 15, 13, false => .col3 4 2 2
  | 15, 13, true => .k4 2 3 5 6
  | 15, 14, false => .col3 4 2 2
  | 15, 14, true => .k4 1 2 5 6
  | 15, 15, false => .col3 4 2 2
  | 15, 15, true => .k4 0 1 5 6
  | 15, 19, false => .iso 3 (vec7 5 0 4 3 2 6 1)
  | 15, 19, true => .k4 0 1 5 6
  | 15, 21, false => .col3 4 2 1
  | 15, 21, true => .col3 4 2 1
  | 15, 22, false => .iso 4 (vec7 1 0 4 3 2 5 6)
  | 15, 22, true => .k4 1 2 5 6
  | 15, 23, false => .iso 5 (vec7 0 4 3 2 1 6 5)
  | 15, 23, true => .k4 0 1 5 6
  | 15, 25, false => .iso 1 (vec7 0 1 2 3 4 5 6)
  | 15, 25, true => .dom 4 5
  | 15, 26, false => .col3 4 2 0
  | 15, 26, true => .col3 4 2 0
  | 15, 27, false => .iso 2 (vec7 2 3 4 0 1 6 5)
  | 15, 27, true => .k4 0 1 5 6
  | 15, 28, false => .iso 3 (vec7 2 1 0 6 3 5 4)
  | 15, 28, true => .k4 2 3 5 6
  | 15, 29, false => .iso 2 (vec7 0 1 2 3 4 5 6)
  | 15, 29, true => .k4 2 3 5 6
  | 15, 30, false => .iso 5 (vec7 1 0 4 3 2 5 6)
  | 15, 30, true => .k4 1 2 5 6
  | _, _, _ => .dom 0 0

private def adjC5Mask (n5 n6 : ℕ) (e56 : Bool) (x y : Fin 7) : Bool :=
  if x.1 < 5 && y.1 < 5 then
    (x.1 + 1) % 5 == y.1 || (y.1 + 1) % 5 == x.1
  else if x.1 == 5 && y.1 < 5 then (n5 >>> y.1) % 2 == 1
  else if y.1 == 5 && x.1 < 5 then (n5 >>> x.1) % 2 == 1
  else if x.1 == 6 && y.1 < 5 then (n6 >>> y.1) % 2 == 1
  else if y.1 == 6 && x.1 < 5 then (n6 >>> x.1) % 2 == 1
  else if (x.1 == 5 && y.1 == 6) || (x.1 == 6 && y.1 == 5) then e56
  else false

private def c5ColFn (r : Fin 5) (x : Fin 5) : Fin 3 :=
  let d := (x.1 + 5 - r.1) % 5
  if d == 0 then 2 else if d == 1 || d == 3 then 0 else 1

private def graphGById : Fin 6 → (Fin 7 → Fin 7 → Bool)
  | 0 => adjSporadic false false true false false true
  | 1 => adjSporadic false false true false true true
  | 2 => adjSporadic false false true true true true
  | 3 => adjSporadic false true true false false true
  | 4 => adjSporadic true false false true true false
  | 5 => adjSporadic true false false true true true

private def pop5 (m : ℕ) : ℕ :=
  (m % 2) + ((m >>> 1) % 2) + ((m >>> 2) % 2) + ((m >>> 3) % 2) + ((m >>> 4) % 2)

private def checkCert70 (n5 n6 : ℕ) (e56 : Bool) : Bool :=
  let adj := adjC5Mask n5 n6 e56
  match cert70 n5 n6 e56 with
  | .k4 a b c d =>
    adj a b && adj a c && adj a d && adj b c && adj b d && adj c d
  | .col3 r c5v c6v =>
    let col : Fin 7 → Fin 3 := fun x =>
      if h : x.1 < 5 then c5ColFn r ⟨x.1, h⟩ else if x.1 == 5 then c5v else c6v
    (List.finRange 7).all fun u => (List.finRange 7).all fun v =>
      !adj u v || col u != col v
  | .dom u v =>
    u != v && (List.finRange 7).all fun w => !adj u w || adj v w
  | .iso gid p =>
    let gadj := graphGById gid
    ((List.finRange 7).all fun u => (List.finRange 7).all fun v =>
      (u == v || p u != p v) && (adj u v == gadj (p u) (p v)))

private lemma cert70_all_ok :
    ([7, 11, 15].all fun n5 =>
      (List.finRange 32).all fun n6 =>
        let p5 := pop5 n5
        let p6 := pop5 n6.1
        if 3 ≤ p6 && p6 ≤ p5 then
          checkCert70 n5 n6.1 false && checkCert70 n5 n6.1 true
        else true) = true := by decide

private def d5Act (r : Fin 5) (fl : Bool) (i : Fin 5) : Fin 5 :=
  if fl then ⟨(r.1 + 5 - i.1) % 5, by omega⟩ else ⟨(i.1 + r.1) % 5, by omega⟩

private def d5ActMask (r : Fin 5) (fl : Bool) (m : ℕ) : ℕ :=
  let b (k : Fin 5) : ℕ := if (m >>> k.1) % 2 == 1 then 1 <<< (d5Act r fl k).1 else 0
  b 0 + b 1 + b 2 + b 3 + b 4

private lemma d5_norm_34 :
    ∀ m : Fin 32, (pop5 m.1 = 3 ∨ pop5 m.1 = 4) →
      ∃ (r : Fin 5) (fl : Bool),
        d5ActMask r fl m.1 = 7 ∨ d5ActMask r fl m.1 = 11 ∨ d5ActMask r fl m.1 = 15 := by decide

private lemma d5Act_bij (r : Fin 5) (fl : Bool) : Function.Bijective (d5Act r fl) := by
  have hinj : ∀ (r' : Fin 5) (fl' : Bool) (i j : Fin 5),
      d5Act r' fl' i = d5Act r' fl' j → i = j := by decide
  exact Finite.injective_iff_bijective.mp (hinj r fl)

private lemma d5Act_adj (r : Fin 5) (fl : Bool) (i j : Fin 5) :
    graphC5.Adj (d5Act r fl i) (d5Act r fl j) ↔ graphC5.Adj i j := by
  have h : ∀ (r' : Fin 5) (fl' : Bool) (i' j' : Fin 5),
      adjC5 (d5Act r' fl' i') (d5Act r' fl' j') = adjC5 i' j' := by decide
  show adjC5 (d5Act r fl i) (d5Act r fl j) = true ↔ adjC5 i j = true
  rw [h]

private lemma dom_c5_indep : ∀ S : Fin 5 → Bool,
    (∀ i : Fin 5, ¬ (S i = true ∧ S ⟨(i.1 + 1) % 5, by omega⟩ = true)) →
    ∃ v : Fin 5, ∀ i : Fin 5, S i = true → adjC5 v i = true := by decide

private lemma c5ColFn_ok : ∀ (r' i j : Fin 5),
    adjC5 i j = true → c5ColFn r' i ≠ c5ColFn r' j := by decide

private lemma c5ColFn_ne2 : ∀ (r' i : Fin 5), i ≠ r' → c5ColFn r' i ≠ 2 := by decide

private lemma c5ColFn_self : ∀ r' : Fin 5, c5ColFn r' r' = 2 := by decide

private lemma uniq_mid_c5 : ∀ s t : Fin 5, s ≠ t → adjC5 s t = false →
    ∃ m : Fin 5, (∀ r : Fin 5, r ≠ m → c5ColFn r s = c5ColFn r t ∨ r = s ∨ r = t) ∧
      (∀ k : Fin 5, adjC5 m k = true → k = s ∨ k = t) := by decide

private lemma d5_bit_ok : ∀ (r' : Fin 5) (fl' : Bool) (m' : Fin 32) (k' : Fin 5),
    ((d5ActMask r' fl' m'.1 >>> (d5Act r' fl' k').1) % 2 == 1) =
    ((m'.1 >>> k'.1) % 2 == 1) := by decide

private lemma d5_lt32 : ∀ (r' : Fin 5) (fl' : Bool) (m' : Fin 32),
    d5ActMask r' fl' m'.1 < 32 := by decide

private lemma fin32_ext_bits : ∀ a b : Fin 32,
    (∀ i : Fin 5, ((a.1 >>> i.1) % 2 == 1) = ((b.1 >>> i.1) % 2 == 1)) → a.1 = b.1 := by decide

private lemma d5_pop_pres : ∀ (r' : Fin 5) (fl' : Bool) (m' : Fin 32),
    pop5 (d5ActMask r' fl' m'.1) = pop5 m'.1 := by decide

private lemma c5_five_distinct : ∀ t : Fin 5,
    let t1 : Fin 5 := ⟨(t.1 + 1) % 5, by omega⟩
    let t2 : Fin 5 := ⟨(t.1 + 2) % 5, by omega⟩
    let t3 : Fin 5 := ⟨(t.1 + 3) % 5, by omega⟩
    let s4 : Fin 5 := ⟨(t.1 + 4) % 5, by omega⟩
    t ≠ t1 ∧ t ≠ t2 ∧ t ≠ t3 ∧ t ≠ s4 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t1 ≠ s4 ∧
    t2 ≠ t3 ∧ t2 ≠ s4 ∧ t3 ≠ s4 := by decide

private lemma adjC5_step12 : ∀ t : Fin 5,
    adjC5 ⟨(t.1 + 1) % 5, by omega⟩ ⟨(t.1 + 2) % 5, by omega⟩ = true := by decide

private lemma adjC5_step34 : ∀ t : Fin 5,
    adjC5 ⟨(t.1 + 3) % 5, by omega⟩ ⟨(t.1 + 4) % 5, by omega⟩ = true := by decide

private lemma adjC5_ne : ∀ p q : Fin 5, adjC5 p q = true → p ≠ q := by decide

private lemma c5_edge_avoid_two : ∀ s t : Fin 5, s ≠ t →
    ∃ p q : Fin 5, p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t ∧ adjC5 p q = true := by decide

private lemma c5_ret_tri_free : ∀ (S1 S2 : Fin 5 → Bool) (euv : Bool),
    (∀ i : Fin 5, ¬ (S1 i = true ∧ S1 ⟨(i.1 + 1) % 5, by omega⟩ = true)) →
    (∀ i : Fin 5, ¬ (S2 i = true ∧ S2 ⟨(i.1 + 1) % 5, by omega⟩ = true)) →
    (euv = true → ∀ i : Fin 5, ¬ (S1 i = true ∧ S2 i = true)) →
    ∃ a b : Fin 5, (∀ i : Fin 5, S1 i = true → adjC5 a i = true) ∧
      (∀ i : Fin 5, S2 i = true → adjC5 b i = true) ∧
      (euv = true → adjC5 a b = true) := by decide

private lemma c5_plus_two_projective {H : SimpleGraph (Fin 7)}
    (hc : IsCore H) (hno4 : ¬ HasClique H 4) (hno3c : ¬ HasKCol H 3)
    (eC5 : Fin 5 ↪ Fin 7) (heC5 : ∀ i j, H.Adj (eC5 i) (eC5 j) ↔ graphC5.Adj i j) :
    IsProjective H := by
  classical
  let S5 : Finset (Fin 7) := Finset.univ.image eC5
  have hS5c : S5.card = 5 := by
    rw [Finset.card_image_of_injective _ eC5.injective, Finset.card_fin]
  have hrem2 : (Finset.univ \ S5).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S5)
    rw [Finset.card_fin, hS5c] at this; omega
  rcases Finset.card_eq_two.mp hrem2 with ⟨u0, v0, huv0, hdiff⟩
  have hu0_not : u0 ∉ S5 := (Finset.mem_sdiff.mp (by rw [hdiff]; simp)).2
  have hv0_not : v0 ∉ S5 := (Finset.mem_sdiff.mp (by rw [hdiff]; simp)).2
  let fstd : Fin 7 → Fin 7 := fun i =>
    if h : i.1 < 5 then eC5 ⟨i.1, h⟩ else if i.1 = 5 then u0 else v0
  have hfstd_inj : Function.Injective fstd := by
    intro a b hab
    by_cases ha : a.1 < 5 <;> by_cases hb : b.1 < 5
    · simp only [fstd, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (eC5.injective hab))
    · simp only [fstd, ha, hb, ↓reduceDIte] at hab
      exfalso
      have hm : eC5 ⟨a.1, ha⟩ ∈ S5 :=
        Finset.mem_image.mpr ⟨⟨a.1, ha⟩, Finset.mem_univ _, rfl⟩
      split_ifs at hab <;> [exact hu0_not (hab ▸ hm); exact hv0_not (hab ▸ hm)]
    · simp only [fstd, ha, hb, ↓reduceDIte] at hab
      exfalso
      have hm : eC5 ⟨b.1, hb⟩ ∈ S5 :=
        Finset.mem_image.mpr ⟨⟨b.1, hb⟩, Finset.mem_univ _, rfl⟩
      split_ifs at hab <;> [exact hu0_not (hab.symm ▸ hm); exact hv0_not (hab.symm ▸ hm)]
    · simp only [fstd, ha, hb, ↓reduceDIte] at hab
      have ha' := a.2; have hb' := b.2
      by_cases ha5 : a.1 = 5 <;> by_cases hb5 : b.1 = 5
      · exact Fin.ext (by omega)
      · simp [ha5, hb5] at hab; exact absurd hab huv0
      · simp [ha5, hb5] at hab; exact absurd hab.symm huv0
      · exact Fin.ext (by omega)
  let eqv0 : Fin 7 ≃ Fin 7 := Equiv.ofBijective fstd (Finite.injective_iff_bijective.mp hfstd_inj)
  let H1 : SimpleGraph (Fin 7) :=
    { Adj := fun i j => H.Adj (eqv0 i) (eqv0 j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩ }
  let iso0 : H1 ≃g H := iso_of_equiv H1 H eqv0 (fun _ _ => Iff.rfl)
  apply isProjective_of_iso iso0.symm
  have hc1 : IsCore H1 := isCore_of_iso iso0.symm hc
  have hno4_1 : ¬ HasClique H1 4 := fun ⟨q, hq⟩ => hno4 ⟨fun i => eqv0 (q i), hq⟩
  have hno3c_1 : ¬ HasKCol H1 3 := fun ⟨col, hcol⟩ =>
    hno3c ⟨fun x => col (eqv0.symm x), fun u v huv =>
      hcol (eqv0.symm u) (eqv0.symm v) (by simpa [H1] using huv)⟩
  have hC5_1 : ∀ i j : Fin 5, H1.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ↔ graphC5.Adj i j := by
    intro i j
    show H.Adj (fstd ⟨i.1, by omega⟩) (fstd ⟨j.1, by omega⟩) ↔ graphC5.Adj i j
    simp only [fstd, i.2, j.2, ↓reduceDIte]
    exact heC5 i j
  have hno_deg5 : ∀ x y : Fin 7, (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 5) →
      ¬ (∀ i : Fin 5, H1.Adj x ⟨i.1, by omega⟩) := by
    intro x y hxy hall
    have hxy_ne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    by_cases hadj : H1.Adj x y
    · by_cases hedge : ∃ i : Fin 5,
          H1.Adj y ⟨i.1, by omega⟩ ∧ H1.Adj y ⟨(i.1 + 1) % 5, by omega⟩
      · rcases hedge with ⟨i, hi1, hi2⟩
        let vi : Fin 7 := ⟨i.1, by omega⟩
        let vj : Fin 7 := ⟨(i.1 + 1) % 5, by omega⟩
        have hvij : H1.Adj vi vj := (hC5_1 i ⟨(i.1 + 1) % 5, by omega⟩).mpr (by
          show adjC5 i ⟨(i.1 + 1) % 5, by omega⟩ = true; simp [adjC5])
        apply hno4_1
        refine ⟨fun | 0 => x | 1 => y | 2 => vi | 3 => vj, fun a b hab => ?_⟩
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl
        all_goals
          first
          | exact absurd rfl hab
          | exact hadj
          | exact hadj.symm
          | exact hall i
          | exact (hall i).symm
          | exact hall ⟨(i.1 + 1) % 5, by omega⟩
          | exact (hall ⟨(i.1 + 1) % 5, by omega⟩).symm
          | exact hi1
          | exact hi1.symm
          | exact hi2
          | exact hi2.symm
          | exact hvij
          | exact hvij.symm
      · push Not at hedge
        rcases dom_c5_indep (fun i => decide (H1.Adj y ⟨i.1, by omega⟩)) (by
          intro i ⟨h1, h2⟩
          exact hedge i (of_decide_eq_true h1) (of_decide_eq_true h2)) with ⟨v, hv⟩
        have hdom : ∀ w : Fin 7, H1.Adj y w → H1.Adj ⟨v.1, by omega⟩ w := by
          intro w hyw
          by_cases hw5 : w.1 < 5
          · have h1 : decide (H1.Adj y ⟨w.1, by omega⟩) = true := by
              have : (⟨w.1, by omega⟩ : Fin 7) = w := Fin.ext rfl
              rw [this]; exact decide_eq_true hyw
            have h2 := hv ⟨w.1, hw5⟩ h1
            have : (⟨w.1, by omega⟩ : Fin 7) = w := Fin.ext rfl
            rw [← this]
            exact (hC5_1 v ⟨w.1, hw5⟩).mpr h2
          · have hwx : w = x := by
              have hne_y : w ≠ y := (H1.ne_of_adj hyw).symm
              have hwlt := w.2
              rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have : w.1 ≠ 6 := fun h => hne_y (Fin.ext h); exact Fin.ext (by omega)
              · have : w.1 ≠ 5 := fun h => hne_y (Fin.ext h); exact Fin.ext (by omega)
            rw [hwx]
            exact (hall v).symm
        have heq := core_no_domination hc1 hdom
        have hvlt := v.2
        have := congrArg Fin.val heq
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at this <;> omega
    · have hdom : ∀ w : Fin 7, H1.Adj y w → H1.Adj x w := by
        intro w hyw
        by_cases hw5 : w.1 < 5
        · have : (⟨w.1, by omega⟩ : Fin 7) = w := Fin.ext rfl
          rw [← this]; exact hall ⟨w.1, hw5⟩
        · exfalso
          have hne_y : w ≠ y := (H1.ne_of_adj hyw).symm
          have hwlt := w.2
          have hwx : w = x := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have : w.1 ≠ 6 := fun h => hne_y (Fin.ext h); exact Fin.ext (by omega)
            · have : w.1 ≠ 5 := fun h => hne_y (Fin.ext h); exact Fin.ext (by omega)
          exact hadj (hwx ▸ hyw.symm)
      exact hxy_ne (core_no_domination hc1 hdom).symm
  have hge3_nbr : ∀ x y : Fin 7, (x = 5 ∧ y = 6) ∨ (x = 6 ∧ y = 5) →
      3 ≤ (Finset.univ.filter (fun i : Fin 5 => H1.Adj y ⟨i.1, by omega⟩)).card := by
    intro x y hxy
    have hxy_ne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hx_lt5 : ∃ r : Fin 5, ¬ H1.Adj x ⟨r.1, by omega⟩ := by
      by_contra hall; push Not at hall; exact hno_deg5 x y hxy hall
    by_contra hle2
    have hy_le2 : (Finset.univ.filter (fun i : Fin 5 => H1.Adj y ⟨i.1, by omega⟩)).card ≤ 2 := by
      omega
    have htry_col : ∀ r : Fin 5, ¬ H1.Adj x ⟨r.1, by omega⟩ →
        ∀ cy : Fin 3, (H1.Adj x y → cy ≠ 2) →
        (∀ i : Fin 5, H1.Adj y ⟨i.1, by omega⟩ → c5ColFn r i ≠ cy) → False := by
      intro r hxr cy hcy_x hcy_c5
      apply hno3c_1
      let col : Fin 7 → Fin 3 := fun u =>
        if h : u.1 < 5 then c5ColFn r ⟨u.1, h⟩ else if u = x then 2 else cy
      have hc5_ok := c5ColFn_ok
      have hc5_ne2 := c5ColFn_ne2
      refine ⟨col, fun a b hab => ?_⟩
      by_cases ha5 : a.1 < 5 <;> by_cases hb5 : b.1 < 5
      · simp only [col, ha5, hb5, ↓reduceDIte]
        have ha' : (⟨a.1, by omega⟩ : Fin 7) = a := Fin.ext rfl
        have hb' : (⟨b.1, by omega⟩ : Fin 7) = b := Fin.ext rfl
        exact hc5_ok r ⟨a.1, ha5⟩ ⟨b.1, hb5⟩
          ((hC5_1 ⟨a.1, ha5⟩ ⟨b.1, hb5⟩).mp (by rw [ha', hb']; exact hab))
      · simp only [col, ha5, hb5, ↓reduceDIte]
        have ha' : (⟨a.1, by omega⟩ : Fin 7) = a := Fin.ext rfl
        by_cases hbx : b = x
        · subst hbx
          simp only [↓reduceIte]
          have hne_r : (⟨a.1, ha5⟩ : Fin 5) ≠ r := fun h => hxr (by
            have : (⟨r.1, by omega⟩ : Fin 7) = a :=
              Fin.ext (by simpa using (congrArg Fin.val h).symm)
            rw [this]; exact hab.symm)
          exact hc5_ne2 r ⟨a.1, ha5⟩ hne_r
        · have hby : b = y := by
            have hblt := b.2
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have : b.1 ≠ 5 := fun h => hbx (Fin.ext h); exact Fin.ext (by omega)
            · have : b.1 ≠ 6 := fun h => hbx (Fin.ext h); exact Fin.ext (by omega)
          subst hby
          simp only [hbx, ↓reduceIte]
          exact hcy_c5 ⟨a.1, ha5⟩ (by rw [ha']; exact hab.symm)
      · simp only [col, ha5, hb5, ↓reduceDIte]
        have hb' : (⟨b.1, by omega⟩ : Fin 7) = b := Fin.ext rfl
        by_cases hax : a = x
        · subst hax
          simp only [↓reduceIte]
          have hne_r : (⟨b.1, hb5⟩ : Fin 5) ≠ r := fun h => hxr (by
            have : (⟨r.1, by omega⟩ : Fin 7) = b :=
              Fin.ext (by simpa using (congrArg Fin.val h).symm)
            rw [this]; exact hab)
          exact (hc5_ne2 r ⟨b.1, hb5⟩ hne_r).symm
        · have hay : a = y := by
            have halt := a.2
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have : a.1 ≠ 5 := fun h => hax (Fin.ext h); exact Fin.ext (by omega)
            · have : a.1 ≠ 6 := fun h => hax (Fin.ext h); exact Fin.ext (by omega)
          subst hay
          simp only [hax, ↓reduceIte]
          exact (hcy_c5 ⟨b.1, hb5⟩ (by rw [hb']; exact hab)).symm
      · simp only [col, ha5, hb5, ↓reduceDIte]
        have halt := a.2; have hblt := b.2
        have hpair : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
          have hab_ne := H1.ne_of_adj hab
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases (show a.1 = 5 ∨ a.1 = 6 by omega) with ha | ha <;>
              rcases (show b.1 = 5 ∨ b.1 = 6 by omega) with hb | hb
            · exact absurd (Fin.ext (by omega)) hab_ne
            · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
            · exact Or.inr ⟨Fin.ext ha, Fin.ext hb⟩
            · exact absurd (Fin.ext (by omega)) hab_ne
          · rcases (show a.1 = 5 ∨ a.1 = 6 by omega) with ha | ha <;>
              rcases (show b.1 = 5 ∨ b.1 = 6 by omega) with hb | hb
            · exact absurd (Fin.ext (by omega)) hab_ne
            · exact Or.inr ⟨Fin.ext ha, Fin.ext hb⟩
            · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
            · exact absurd (Fin.ext (by omega)) hab_ne
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hxy_ne.symm]; exact (hcy_x hab).symm
        · simp [hxy_ne.symm]; exact hcy_x hab.symm
    let Ny : Finset (Fin 5) := Finset.univ.filter (fun i : Fin 5 => H1.Adj y ⟨i.1, by omega⟩)
    by_cases hadjxy : H1.Adj x y
    · have hhit01 : ∀ r : Fin 5, ¬ H1.Adj x ⟨r.1, by omega⟩ →
          (∃ i ∈ Ny, c5ColFn r i = 0) ∧ (∃ j ∈ Ny, c5ColFn r j = 1) := by
        intro r hxr
        constructor
        · by_contra h0; push Not at h0
          exact htry_col r hxr 0 (fun _ => by decide)
            (fun i hi => h0 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
        · by_contra h1; push Not at h1
          exact htry_col r hxr 1 (fun _ => by decide)
            (fun i hi => h1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
      rcases hx_lt5 with ⟨r0, hr0⟩
      rcases hhit01 r0 hr0 with ⟨⟨a, haNy, ha0⟩, ⟨b, hbNy, hb1⟩⟩
      have hab_ne : a ≠ b := fun h => by rw [h, hb1] at ha0; cases ha0
      have hNy_eq : Ny = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_pair hab_ne]; exact hy_le2
      have hxa : H1.Adj x ⟨a.1, by omega⟩ := by
        by_contra hna
        rcases hhit01 a hna with ⟨⟨u, hu, hu0⟩, ⟨v, hv, hv1⟩⟩
        rw [hNy_eq] at hu hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        have ha2 := c5ColFn_self a
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        all_goals
          first
          | (rw [ha2] at hu0; cases hu0)
          | (rw [ha2] at hv1; cases hv1)
          | (rw [hu0] at hv1; cases hv1)
      have hxb : H1.Adj x ⟨b.1, by omega⟩ := by
        by_contra hnb
        rcases hhit01 b hnb with ⟨⟨u, hu, hu0⟩, ⟨v, hv, hv1⟩⟩
        rw [hNy_eq] at hu hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        have hb2 := c5ColFn_self b
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        all_goals
          first
          | (rw [hb2] at hu0; cases hu0)
          | (rw [hb2] at hv1; cases hv1)
          | (rw [hu0] at hv1; cases hv1)
      have hya : H1.Adj y ⟨a.1, by omega⟩ := (Finset.mem_filter.mp haNy).2
      have hyb : H1.Adj y ⟨b.1, by omega⟩ := (Finset.mem_filter.mp hbNy).2
      have hnab : ¬ graphC5.Adj a b := by
        intro habc; apply hno4_1
        let va : Fin 7 := ⟨a.1, by omega⟩
        let vb : Fin 7 := ⟨b.1, by omega⟩
        have hvab : H1.Adj va vb := (hC5_1 a b).mpr habc
        refine ⟨fun | 0 => x | 1 => y | 2 => va | 3 => vb, fun p q hpq => ?_⟩
        rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl <;>
          rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl
        all_goals
          first
          | exact absurd rfl hpq
          | exact hadjxy
          | exact hadjxy.symm
          | exact hxa
          | exact hxa.symm
          | exact hxb
          | exact hxb.symm
          | exact hya
          | exact hya.symm
          | exact hyb
          | exact hyb.symm
          | exact hvab
          | exact hvab.symm
      rcases uniq_mid_c5 a b hab_ne (by
        cases h : adjC5 a b; rfl; exact absurd h hnab) with ⟨m, hm_col, hm_nbr⟩
      have hxm : ¬ H1.Adj x ⟨m.1, by omega⟩ := by
        by_contra hxm'
        have hm_eq : m = r0 := by
          by_contra hmr
          rcases hm_col r0 (Ne.symm hmr) with heq | rfl | rfl
          · rw [ha0, hb1] at heq; cases heq
          · exact hr0 hxa
          · exact hr0 hxb
        exact hr0 (hm_eq ▸ hxm')
      have hym : ¬ H1.Adj y ⟨m.1, by omega⟩ := by
        intro hym'
        have : m ∈ Ny := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hym'⟩
        rw [hNy_eq] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · exact hxm hxa
        · exact hxm hxb
      have hdom : ∀ w : Fin 7, H1.Adj ⟨m.1, by omega⟩ w → H1.Adj y w := by
        intro w hmw
        by_cases hw5 : w.1 < 5
        · have hw' : (⟨w.1, by omega⟩ : Fin 7) = w := Fin.ext rfl
          have hadj5 : adjC5 m ⟨w.1, hw5⟩ = true := (hC5_1 m ⟨w.1, hw5⟩).mp (hw'.symm ▸ hmw)
          rcases hm_nbr ⟨w.1, hw5⟩ hadj5 with hwa | hwb
          · have hwa' : (⟨w.1, by omega⟩ : Fin 7) = ⟨a.1, by omega⟩ :=
              Fin.ext (by simpa using congrArg Fin.val hwa)
            rw [← hw', hwa']; exact hya
          · have hwb' : (⟨w.1, by omega⟩ : Fin 7) = ⟨b.1, by omega⟩ :=
              Fin.ext (by simpa using congrArg Fin.val hwb)
            rw [← hw', hwb']; exact hyb
        · exfalso
          have hwlt := w.2
          have hwx_or_y : w = x ∨ w = y := by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases (show w.1 = 5 ∨ w.1 = 6 by omega) with h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Fin.ext h)
            · rcases (show w.1 = 5 ∨ w.1 = 6 by omega) with h | h
              · exact Or.inr (Fin.ext h)
              · exact Or.inl (Fin.ext h)
          rcases hwx_or_y with rfl | rfl
          · exact hxm hmw.symm
          · exact hym hmw.symm
      have heq := core_no_domination hc1 hdom
      have hmlt := m.2
      have hv := congrArg Fin.val heq
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hv <;> omega
    · rcases hx_lt5 with ⟨r0, hr0⟩
      let used : Finset (Fin 3) := Ny.image (c5ColFn r0)
      have hule : used.card ≤ 2 := (Finset.card_image_le).trans hy_le2
      have hex_c : ∃ cy : Fin 3, cy ∉ used := by
        by_contra hall; push Not at hall
        have : used = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        have := congrArg Finset.card this
        rw [Finset.card_fin] at this
        omega
      rcases hex_c with ⟨cy, hcy⟩
      exact htry_col r0 hr0 cy (fun h => absurd h hadjxy) (fun i hi heq =>
        hcy (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, heq⟩))
  let maskOf (G : SimpleGraph (Fin 7)) (v : Fin 7) : ℕ :=
    (if G.Adj v 0 then 1 else 0) + (if G.Adj v 1 then 2 else 0) +
    (if G.Adj v 2 then 4 else 0) + (if G.Adj v 3 then 8 else 0) +
    (if G.Adj v 4 then 16 else 0)
  have hmask_bit : ∀ (G : SimpleGraph (Fin 7)) (v : Fin 7) (i : Fin 5),
      ((maskOf G v >>> i.1) % 2 == 1) = decide (G.Adj v ⟨i.1, by omega⟩) := by
    intro G v ⟨i, hi⟩
    dsimp [maskOf]
    by_cases h0 : G.Adj v 0 <;> by_cases h1 : G.Adj v 1 <;> by_cases h2 : G.Adj v 2 <;>
      by_cases h3 : G.Adj v 3 <;> by_cases h4 : G.Adj v 4 <;>
      match i with
      | 0 => simp [h0, h1, h2, h3, h4]
      | 1 => simp [h0, h1, h2, h3, h4]
      | 2 => simp [h0, h1, h2, h3, h4]
      | 3 => simp [h0, h1, h2, h3, h4]
      | 4 => simp [h0, h1, h2, h3, h4]
  have hmask_lt : ∀ (G : SimpleGraph (Fin 7)) (v : Fin 7), maskOf G v < 32 := by
    intro G v; dsimp [maskOf]; split_ifs <;> omega
  have hpop_eq : ∀ (G : SimpleGraph (Fin 7)) (v : Fin 7),
      pop5 (maskOf G v) =
      (Finset.univ.filter (fun i : Fin 5 => G.Adj v ⟨i.1, by omega⟩)).card := by
    intro G v
    have hcard_sum : (Finset.univ.filter (fun i : Fin 5 => G.Adj v ⟨i.1, by omega⟩)).card =
        ∑ i : Fin 5, if G.Adj v ⟨i.1, by omega⟩ then 1 else 0 := by
      rw [Finset.card_filter]
    have hsum5 : ∀ f : Fin 5 → ℕ, ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
      intro f
      have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
      rw [hu]; simp [Finset.sum_insert, add_assoc]
    rw [hcard_sum, hsum5]
    dsimp [pop5, maskOf]
    by_cases h0 : G.Adj v 0 <;> by_cases h1 : G.Adj v 1 <;> by_cases h2 : G.Adj v 2 <;>
      by_cases h3 : G.Adj v 3 <;> by_cases h4 : G.Adj v 4 <;> simp [h0, h1, h2, h3, h4]
  have hp5_ge3 : 3 ≤ pop5 (maskOf H1 5) := by
    rw [hpop_eq]; exact hge3_nbr 6 5 (Or.inr ⟨rfl, rfl⟩)
  have hp6_ge3 : 3 ≤ pop5 (maskOf H1 6) := by
    rw [hpop_eq]; exact hge3_nbr 5 6 (Or.inl ⟨rfl, rfl⟩)
  have hp5_le4 : pop5 (maskOf H1 5) ≤ 4 := by
    rw [hpop_eq]
    by_contra hgt
    have heq5 : (Finset.univ.filter (fun i : Fin 5 => H1.Adj 5 ⟨i.1, by omega⟩)) =
        Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_fin]; omega
    exact hno_deg5 5 6 (Or.inl ⟨rfl, rfl⟩) (fun i => by
      have hi : i ∈ Finset.univ.filter (fun j : Fin 5 => H1.Adj 5 ⟨j.1, by omega⟩) := by
        rw [heq5]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2)
  have hp6_le4 : pop5 (maskOf H1 6) ≤ 4 := by
    rw [hpop_eq]
    by_contra hgt
    have heq5 : (Finset.univ.filter (fun i : Fin 5 => H1.Adj 6 ⟨i.1, by omega⟩)) =
        Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_fin]; omega
    exact hno_deg5 6 5 (Or.inr ⟨rfl, rfl⟩) (fun i => by
      have hi : i ∈ Finset.univ.filter (fun j : Fin 5 => H1.Adj 6 ⟨j.1, by omega⟩) := by
        rw [heq5]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2)
  have hnorm_iso : ∃ (H2 : SimpleGraph (Fin 7)) (_ : H1 ≃g H2),
      (∀ i j : Fin 5, H2.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ↔ graphC5.Adj i j) ∧
      (maskOf H2 5 = 7 ∨ maskOf H2 5 = 11 ∨ maskOf H2 5 = 15) ∧
      3 ≤ pop5 (maskOf H2 6) ∧ pop5 (maskOf H2 6) ≤ pop5 (maskOf H2 5) := by
    let sw : Equiv.Perm (Fin 7) :=
      if pop5 (maskOf H1 5) < pop5 (maskOf H1 6) then Equiv.swap 5 6 else Equiv.refl _
    let Hs : SimpleGraph (Fin 7) :=
      { Adj := fun i j => H1.Adj (sw i) (sw j)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => H1.loopless.irrefl _ h⟩ }
    have hiso_s : H1 ≃g Hs := (iso_of_equiv Hs H1 sw (fun _ _ => Iff.rfl)).symm
    have hsw_lt5 : ∀ i : Fin 5, sw ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ := by
      intro i; have hi := i.2; dsimp [sw]; split_ifs
      · apply Equiv.swap_apply_of_ne_of_ne
        · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      · rfl
    have hHs_C5 : ∀ i j : Fin 5, Hs.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ↔ graphC5.Adj i j := by
      intro i j; show H1.Adj (sw _) (sw _) ↔ _; rw [hsw_lt5, hsw_lt5]; exact hC5_1 i j
    have hsw5 : sw 5 = if pop5 (maskOf H1 5) < pop5 (maskOf H1 6) then 6 else 5 := by
      dsimp [sw]; split_ifs <;> simp
    have hsw6 : sw 6 = if pop5 (maskOf H1 5) < pop5 (maskOf H1 6) then 5 else 6 := by
      dsimp [sw]; split_ifs <;> simp
    have hHs_m5 : maskOf Hs 5 = if pop5 (maskOf H1 5) < pop5 (maskOf H1 6) then
        maskOf H1 6 else maskOf H1 5 := by
      have h0 : sw 0 = 0 := hsw_lt5 0
      have h1 : sw 1 = 1 := hsw_lt5 1
      have h2 : sw 2 = 2 := hsw_lt5 2
      have h3 : sw 3 = 3 := hsw_lt5 3
      have h4 : sw 4 = 4 := hsw_lt5 4
      by_cases hlt : pop5 (maskOf H1 5) < pop5 (maskOf H1 6)
      · simp only [hlt, ↓reduceIte] at hsw5 ⊢
        simp only [maskOf, Hs, hsw5, h0, h1, h2, h3, h4]
      · simp only [hlt, ↓reduceIte] at hsw5 ⊢
        simp only [maskOf, Hs, hsw5, h0, h1, h2, h3, h4]
    have hHs_m6 : maskOf Hs 6 = if pop5 (maskOf H1 5) < pop5 (maskOf H1 6) then
        maskOf H1 5 else maskOf H1 6 := by
      have h0 : sw 0 = 0 := hsw_lt5 0
      have h1 : sw 1 = 1 := hsw_lt5 1
      have h2 : sw 2 = 2 := hsw_lt5 2
      have h3 : sw 3 = 3 := hsw_lt5 3
      have h4 : sw 4 = 4 := hsw_lt5 4
      by_cases hlt : pop5 (maskOf H1 5) < pop5 (maskOf H1 6)
      · simp only [hlt, ↓reduceIte] at hsw6 ⊢
        simp only [maskOf, Hs, hsw6, h0, h1, h2, h3, h4]
      · simp only [hlt, ↓reduceIte] at hsw6 ⊢
        simp only [maskOf, Hs, hsw6, h0, h1, h2, h3, h4]
    have hHs_p5 : pop5 (maskOf Hs 5) = 3 ∨ pop5 (maskOf Hs 5) = 4 := by
      rw [hHs_m5]; split_ifs <;> omega
    have hHs_p6 : 3 ≤ pop5 (maskOf Hs 6) ∧ pop5 (maskOf Hs 6) ≤ pop5 (maskOf Hs 5) := by
      rw [hHs_m5, hHs_m6]; split_ifs <;> omega
    rcases d5_norm_34 ⟨maskOf Hs 5, hmask_lt Hs 5⟩ hHs_p5 with ⟨r, fl, hnorm⟩
    let d5e : Fin 5 ≃ Fin 5 := Equiv.ofBijective (d5Act r fl) (d5Act_bij r fl)
    let perm : Fin 7 ≃ Fin 7 :=
      { toFun := fun x => if h : x.1 < 5 then ⟨(d5e.symm ⟨x.1, h⟩).1, by omega⟩ else x
        invFun := fun x => if h : x.1 < 5 then ⟨(d5e ⟨x.1, h⟩).1, by omega⟩ else x
        left_inv := by
          intro x; by_cases h : x.1 < 5
          · have h1 := (d5e.symm ⟨x.1, h⟩).2
            simp only [h, ↓reduceDIte, h1]; ext; simp
          · simp [h]
        right_inv := by
          intro x; by_cases h : x.1 < 5
          · have h1 := (d5e ⟨x.1, h⟩).2
            simp only [h, ↓reduceDIte, h1]; ext; simp
          · simp [h] }
    let H2 : SimpleGraph (Fin 7) :=
      { Adj := fun i j => Hs.Adj (perm i) (perm j)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => Hs.loopless.irrefl _ h⟩ }
    have hiso_2 : Hs ≃g H2 := (iso_of_equiv H2 Hs perm (fun _ _ => Iff.rfl)).symm
    have hperm_lt5 : ∀ i : Fin 5, perm ⟨i.1, by omega⟩ = ⟨(d5e.symm i).1, by omega⟩ := by
      intro i
      show (if h : i.1 < 5 then (⟨(d5e.symm ⟨i.1, h⟩).1, by omega⟩ : Fin 7) else _) = _
      simp only [i.2, ↓reduceDIte]
    have hH2_C5 : ∀ i j : Fin 5, H2.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ↔ graphC5.Adj i j := by
      intro i j
      show Hs.Adj (perm ⟨i.1, by omega⟩) (perm ⟨j.1, by omega⟩) ↔ graphC5.Adj i j
      rw [hperm_lt5 i, hperm_lt5 j, hHs_C5]
      have h1 : d5Act r fl (d5e.symm i) = i := d5e.apply_symm_apply i
      have h2 : d5Act r fl (d5e.symm j) = j := d5e.apply_symm_apply j
      have h3 := (d5Act_adj r fl (d5e.symm i) (d5e.symm j)).symm
      rw [h1, h2] at h3
      exact h3
    have hH2_m : ∀ v : Fin 7, v = 5 ∨ v = 6 → maskOf H2 v = d5ActMask r fl (maskOf Hs v) := by
      intro v hv
      have hperm_v : perm v = v := by rcases hv with rfl | rfl <;> simp [perm]
      have hbit_eq : ∀ i : Fin 5, ((maskOf H2 v >>> i.1) % 2 == 1) =
          ((d5ActMask r fl (maskOf Hs v) >>> i.1) % 2 == 1) := by
        intro i
        rw [hmask_bit H2 v i]
        have hspec := d5_bit_ok r fl ⟨maskOf Hs v, hmask_lt Hs v⟩ (d5e.symm i)
        have hd5_eq : d5Act r fl (d5e.symm i) = i := d5e.apply_symm_apply i
        rw [hd5_eq] at hspec
        rw [hspec, hmask_bit Hs v (d5e.symm i)]
        have hadj_iff : H2.Adj v ⟨i.1, by omega⟩ ↔ Hs.Adj v ⟨(d5e.symm i).1, by omega⟩ := by
          show Hs.Adj (perm v) (perm ⟨i.1, by omega⟩) ↔ Hs.Adj v ⟨(d5e.symm i).1, by omega⟩
          rw [hperm_v]; simp [perm, i.2]
        simp [hadj_iff]
      have hlt1 := hmask_lt H2 v
      have hlt2 : d5ActMask r fl (maskOf Hs v) < 32 := d5_lt32 r fl ⟨maskOf Hs v, hmask_lt Hs v⟩
      exact fin32_ext_bits ⟨maskOf H2 v, hlt1⟩ ⟨d5ActMask r fl (maskOf Hs v), hlt2⟩ hbit_eq
    have hpop_pres := d5_pop_pres
    refine ⟨H2, hiso_s.trans hiso_2, hH2_C5, ?_, ?_, ?_⟩
    · rw [hH2_m 5 (Or.inl rfl)]; exact hnorm
    · rw [hH2_m 6 (Or.inr rfl), hpop_pres r fl ⟨maskOf Hs 6, hmask_lt Hs 6⟩]; exact hHs_p6.1
    · rw [hH2_m 6 (Or.inr rfl), hH2_m 5 (Or.inl rfl),
          hpop_pres r fl ⟨maskOf Hs 6, hmask_lt Hs 6⟩,
          hpop_pres r fl ⟨maskOf Hs 5, hmask_lt Hs 5⟩]
      exact hHs_p6.2
  rcases hnorm_iso with ⟨H2, iso12, hH2_C5, hH2_m5, hH2_p6_ge, hH2_p6_le⟩
  apply isProjective_of_iso iso12
  have hc2 : IsCore H2 := isCore_of_iso iso12 hc1
  have hno4_2 : ¬ HasClique H2 4 := fun ⟨q, hq⟩ => hno4_1 ⟨fun i => iso12.symm (q i),
    fun i j hij => iso12.symm.map_rel_iff.mpr (hq i j hij)⟩
  have hno3c_2 : ¬ HasKCol H2 3 := fun ⟨col, hcol⟩ =>
    hno3c_1 ⟨fun x => col (iso12 x), fun u v huv => hcol _ _ (iso12.map_rel_iff.mpr huv)⟩
  let n5 := maskOf H2 5
  let n6 := maskOf H2 6
  let e56 := decide (H2.Adj 5 6)
  have hH2_adj_eq : ∀ u v : Fin 7, H2.Adj u v ↔ adjC5Mask n5 n6 e56 u v = true := by
    intro u v
    by_cases hu5 : u.1 < 5 <;> by_cases hv5 : v.1 < 5
    · have hu' : (⟨u.1, by omega⟩ : Fin 7) = u := Fin.ext rfl
      have hv' : (⟨v.1, by omega⟩ : Fin 7) = v := Fin.ext rfl
      have h := hH2_C5 ⟨u.1, hu5⟩ ⟨v.1, hv5⟩
      rw [hu', hv'] at h
      exact h.trans (by
        show adjC5 ⟨u.1, hu5⟩ ⟨v.1, hv5⟩ = true ↔ adjC5Mask n5 n6 e56 u v = true
        simp [adjC5, adjC5Mask, hu5, hv5])
    · have hu' : (⟨u.1, by omega⟩ : Fin 7) = u := Fin.ext rfl
      have hvlt := v.2
      rcases (show v = 5 ∨ v = 6 by
        rcases (show v.1 = 5 ∨ v.1 = 6 by omega) with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h) with rfl | rfl
      · have hb := hmask_bit H2 5 ⟨u.1, hu5⟩
        have hval : adjC5Mask n5 n6 e56 u 5 = ((n5 >>> u.1) % 2 == 1) := by
          simp [adjC5Mask, hu5]
        rw [hval]; dsimp only [n5]; rw [hb, hu']; simp [H2.adj_comm]
      · have hb := hmask_bit H2 6 ⟨u.1, hu5⟩
        have hval : adjC5Mask n5 n6 e56 u 6 = ((n6 >>> u.1) % 2 == 1) := by
          simp [adjC5Mask, hu5]
        rw [hval]; dsimp only [n6]; rw [hb, hu']; simp [H2.adj_comm]
    · have hv' : (⟨v.1, by omega⟩ : Fin 7) = v := Fin.ext rfl
      have hult := u.2
      rcases (show u = 5 ∨ u = 6 by
        rcases (show u.1 = 5 ∨ u.1 = 6 by omega) with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h) with rfl | rfl
      · have hb := hmask_bit H2 5 ⟨v.1, hv5⟩
        have hval : adjC5Mask n5 n6 e56 5 v = ((n5 >>> v.1) % 2 == 1) := by
          simp [adjC5Mask, hv5]
        rw [hval]; dsimp only [n5]; rw [hb, hv']; simp
      · have hb := hmask_bit H2 6 ⟨v.1, hv5⟩
        have hval : adjC5Mask n5 n6 e56 6 v = ((n6 >>> v.1) % 2 == 1) := by
          simp [adjC5Mask, hv5]
        rw [hval]; dsimp only [n6]; rw [hb, hv']; simp
    · have hult := u.2; have hvlt := v.2
      rcases (show u = 5 ∨ u = 6 by
        rcases (show u.1 = 5 ∨ u.1 = 6 by omega) with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h) with rfl | rfl <;>
        rcases (show v = 5 ∨ v = 6 by
          rcases (show v.1 = 5 ∨ v.1 = 6 by omega) with h | h
          · left; exact Fin.ext h
          · right; exact Fin.ext h) with rfl | rfl
      · simp [adjC5Mask]
      · simp [adjC5Mask, e56]
      · simp [adjC5Mask, e56, H2.adj_comm]
      · simp [adjC5Mask]
  have hcert_ok : checkCert70 n5 n6 e56 = true := by
    have hn5_mem : n5 ∈ [7, 11, 15] := by rcases hH2_m5 with h | h | h <;> simp [n5, h]
    have h1 := List.all_eq_true.mp cert70_all_ok n5 hn5_mem
    have h2 := List.all_eq_true.mp h1 ⟨n6, hmask_lt H2 6⟩ (List.mem_finRange _)
    have hcond : (3 ≤ pop5 n6 && pop5 n6 ≤ pop5 n5) = true := by
      dsimp only [n5, n6]
      simp [hH2_p6_ge, hH2_p6_le]
    simp only [hcond, ↓reduceIte] at h2
    simp only [Bool.and_eq_true] at h2
    cases e56
    · exact h2.1
    · exact h2.2
  dsimp [checkCert70] at hcert_ok
  cases hce : cert70 n5 n6 e56 with
  | k4 a b c d =>
    rw [hce] at hcert_ok
    simp only [Bool.and_eq_true] at hcert_ok
    exfalso; apply hno4_2
    refine ⟨fun | 0 => a | 1 => b | 2 => c | 3 => d, fun i j hij => ?_⟩
    have hab : H2.Adj a b := (hH2_adj_eq a b).mpr hcert_ok.1.1.1.1.1
    have hac : H2.Adj a c := (hH2_adj_eq a c).mpr hcert_ok.1.1.1.1.2
    have had : H2.Adj a d := (hH2_adj_eq a d).mpr hcert_ok.1.1.1.2
    have hbc : H2.Adj b c := (hH2_adj_eq b c).mpr hcert_ok.1.1.2
    have hbd : H2.Adj b d := (hH2_adj_eq b d).mpr hcert_ok.1.2
    have hcd : H2.Adj c d := (hH2_adj_eq c d).mpr hcert_ok.2
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hij
      | exact hab
      | exact hab.symm
      | exact hac
      | exact hac.symm
      | exact had
      | exact had.symm
      | exact hbc
      | exact hbc.symm
      | exact hbd
      | exact hbd.symm
      | exact hcd
      | exact hcd.symm
  | col3 r c5v c6v =>
    rw [hce] at hcert_ok
    exfalso; apply hno3c_2
    refine ⟨fun x => if h : x.1 < 5 then c5ColFn r ⟨x.1, h⟩ else if x.1 = 5 then c5v else c6v,
      fun u v huv => ?_⟩
    have h1 := List.all_eq_true.mp hcert_ok u (List.mem_finRange u)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    have hadj := (hH2_adj_eq u v).mp huv
    simp [hadj] at h2
    exact h2
  | dom u v =>
    rw [hce] at hcert_ok
    simp only [Bool.and_eq_true, bne_iff_ne] at hcert_ok
    exfalso
    have heq := core_no_domination hc2 (u := u) (v := v) (fun w huw => by
      have h1 := List.all_eq_true.mp hcert_ok.2 w (List.mem_finRange w)
      have hadj := (hH2_adj_eq u w).mp huw
      simp [hadj] at h1
      exact (hH2_adj_eq v w).mpr h1)
    exact hcert_ok.1 heq
  | iso gid p =>
    rw [hce] at hcert_ok
    have hinj : Function.Injective p := by
      intro u v hp
      have h1 := List.all_eq_true.mp hcert_ok u (List.mem_finRange u)
      have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
      simp [hp] at h2
      exact h2.1
    let eqv : Fin 7 ≃ Fin 7 := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj)
    have hrel : ∀ u v : Fin 7, H2.Adj u v ↔ graphGById gid (p u) (p v) = true := by
      intro u v
      rw [hH2_adj_eq u v]
      have h1 := List.all_eq_true.mp hcert_ok u (List.mem_finRange u)
      have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      rw [h2.2]
    rcases (show gid = 0 ∨ gid = 1 ∨ gid = 2 ∨ gid = 3 ∨ gid = 4 ∨ gid = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact isProjective_of_iso (iso_of_equiv H2 graphG1 eqv hrel) g1_isProjective
    · exact isProjective_of_iso (iso_of_equiv H2 graphG2 eqv hrel) g2_isProjective
    · exact isProjective_of_iso (iso_of_equiv H2 graphG3 eqv hrel) g3_isProjective
    · exact isProjective_of_iso (iso_of_equiv H2 graphG4 eqv hrel) g4_isProjective
    · exact isProjective_of_iso (iso_of_equiv H2 graphG5 eqv hrel) g5_isProjective
    · exact isProjective_of_iso (iso_of_equiv H2 graphG6 eqv hrel) g6_isProjective

private lemma core_3_iso_K3 {H : SimpleGraph (Fin 3)} (hc : IsCore H) (hconn : H.Connected) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin 3))) := by
  have hnb := core_not_bipartite hc hconn (by simp)
  have hcl : HasClique H 3 := by
    by_contra hnt
    apply hnb
    have hno3 : ¬ (H.Adj 0 1 ∧ H.Adj 1 2 ∧ H.Adj 2 0) := by
      intro ⟨h01, h12, h20⟩
      apply hnt
      refine ⟨id, fun i j hij => ?_⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      all_goals
        first
        | exact absurd rfl hij
        | exact h01
        | exact h01.symm
        | exact h12
        | exact h12.symm
        | exact h20
        | exact h20.symm
    by_cases h01 : H.Adj 0 1
    · by_cases h12 : H.Adj 1 2
      · have h20 : ¬ H.Adj 2 0 := fun h => hno3 ⟨h01, h12, h⟩
        refine ⟨fun i => i == 1, fun u v huv => ?_⟩
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
        all_goals
          first
          | exact absurd huv (H.loopless.irrefl _)
          | exact absurd huv h20
          | exact absurd huv.symm h20
          | decide
      · refine ⟨fun i => i == 0, fun u v huv => ?_⟩
        rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
        all_goals
          first
          | exact absurd huv (H.loopless.irrefl _)
          | exact absurd huv h12
          | exact absurd huv.symm h12
          | decide
    · refine ⟨fun i => i == 2, fun u v huv => ?_⟩
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
      all_goals
        first
        | exact absurd huv (H.loopless.irrefl _)
        | exact absurd huv h01
        | exact absurd huv.symm h01
        | decide
  exact isK_of_hasClique_card hcl

private lemma core_4_iso_K4 {H : SimpleGraph (Fin 4)} (hc : IsCore H) (hconn : H.Connected) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have hnb := core_not_bipartite hc hconn (by simp)
  by_cases h4 : HasClique H 4
  · exact isK_of_hasClique_card h4
  · by_cases h3 : HasClique H 3
    · rcases h3 with ⟨q, hq⟩
      exact absurd (colorable_of_clique_plus_one ⟨q, hq⟩ h4)
        (core_not_k_colorable_of_clique hc (by simp) q hq)
    · exact absurd (tri_free_4_bipartite h3) hnb

private lemma core_5_classify {H : SimpleGraph (Fin 5)} (hc : IsCore H) (hconn : H.Connected) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin 5))) ∨ Nonempty (H ≃g graphC5) := by
  have hnb := core_not_bipartite hc hconn (by simp)
  by_cases h5 : HasClique H 5
  · exact Or.inl (isK_of_hasClique_card h5)
  · by_cases h4 : HasClique H 4
    · rcases h4 with ⟨q, hq⟩
      exact absurd (colorable_of_clique_plus_one ⟨q, hq⟩ h5)
        (core_not_k_colorable_of_clique hc (by simp) q hq)
    · by_cases h3 : HasClique H 3
      · rcases h3 with ⟨q, hq⟩
        exact absurd (colorable_of_clique_plus_two ⟨q, hq⟩ h4)
          (core_not_k_colorable_of_clique hc (by simp) q hq)
      · exact Or.inr (tri_free_5_nonbip_iso_C5 h3 hnb)

private lemma core_6_classify {H : SimpleGraph (Fin 6)} (hc : IsCore H) (hconn : H.Connected) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin 6))) ∨ Nonempty (H ≃g graphC5p1) := by
  classical
  have hnb := core_not_bipartite hc hconn (by simp)
  by_cases h6 : HasClique H 6
  · exact Or.inl (isK_of_hasClique_card h6)
  · by_cases h5 : HasClique H 5
    · rcases h5 with ⟨q, hq⟩
      exact absurd (colorable_of_clique_plus_one ⟨q, hq⟩ h6)
        (core_not_k_colorable_of_clique hc (by simp) q hq)
    · by_cases h4 : HasClique H 4
      · rcases h4 with ⟨q, hq⟩
        exact absurd (colorable_of_clique_plus_two ⟨q, hq⟩ h5)
          (core_not_k_colorable_of_clique hc (by simp) q hq)
      · by_cases h3 : HasClique H 3
        · rcases h3 with ⟨q3, hq3⟩
          have hno3c : ¬ HasKCol H 3 := core_not_k_colorable_of_clique hc (by simp) q3 hq3
          by_cases ha3 : HasIndep H 3
          · exfalso
            rcases ha3 with ⟨qi, hqinj, hqind⟩
            let I : Finset (Fin 6) := Finset.univ.image qi
            have hI3 : I.card = 3 := by
              rw [Finset.card_image_of_injective _ hqinj, Finset.card_fin]
            let R : Finset (Fin 6) := Finset.univ \ I
            have hR3 : R.card = 3 := by
              have h1 : (Finset.univ \ I).card + I.card = 6 := by
                simpa [Finset.card_fin] using
                  Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
              show (Finset.univ \ I).card = 3; omega
            rcases Finset.card_eq_three.mp hR3 with ⟨r0, r1, r2, hr01, hr02, hr12, hReq⟩
            have hr0_not : r0 ∉ I := (Finset.mem_sdiff.mp (by show r0 ∈ R; rw [hReq]; simp)).2
            have hr1_not : r1 ∉ I := (Finset.mem_sdiff.mp (by show r1 ∈ R; rw [hReq]; simp)).2
            have hr2_not : r2 ∉ I := (Finset.mem_sdiff.mp (by show r2 ∈ R; rw [hReq]; simp)).2
            have hcov : ∀ u : Fin 6, u ∈ I ∨ u = r0 ∨ u = r1 ∨ u = r2 := by
              intro u; by_cases hu : u ∈ I; exact Or.inl hu
              have : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
              rw [hReq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
              exact Or.inr this
            by_cases htriR : H.Adj r0 r1 ∧ H.Adj r1 r2 ∧ H.Adj r2 r0
            · have hmiss : ∀ u : Fin 6, ∃ k : Fin 3,
                  ¬ H.Adj u (if k = 0 then r0 else if k = 1 then r1 else r2) := by
                intro u; by_contra hall; push Not at hall
                apply h4
                refine ⟨fun | 0 => u | 1 => r0 | 2 => r1 | 3 => r2, fun i j hij => ?_⟩
                have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
                simp at h0 h1 h2
                rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
                  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
                all_goals
                  first
                  | exact absurd rfl hij
                  | exact h0
                  | exact h0.symm
                  | exact h1
                  | exact h1.symm
                  | exact h2
                  | exact h2.symm
                  | exact htriR.1
                  | exact htriR.1.symm
                  | exact htriR.2.1
                  | exact htriR.2.1.symm
                  | exact htriR.2.2
                  | exact htriR.2.2.symm
              choose f hf using hmiss
              apply hno3c
              let col : Fin 6 → Fin 3 := fun u =>
                if u = r0 then 0 else if u = r1 then 1 else if u = r2 then 2 else f u
              have hcR : col r0 = 0 ∧ col r1 = 1 ∧ col r2 = 2 := by
                simp [col, hr01.symm, hr02.symm, hr12.symm]
              have hRI : ∀ u ∈ I, ∀ v : Fin 6, (v = r0 ∨ v = r1 ∨ v = r2) →
                  H.Adj u v → col u ≠ col v := by
                intro u hu v hv huv
                have h1 : u ≠ r0 := fun h => hr0_not (h ▸ hu)
                have h2 : u ≠ r1 := fun h => hr1_not (h ▸ hu)
                have h3 : u ≠ r2 := fun h => hr2_not (h ▸ hu)
                have hcu : col u = f u := by simp [col, h1, h2, h3]
                rw [hcu]
                rcases hv with rfl | rfl | rfl
                · rw [hcR.1]; intro h; have := hf u; rw [h] at this; simp at this; exact this huv
                · rw [hcR.2.1]; intro h; have := hf u; rw [h] at this; simp at this; exact this huv
                · rw [hcR.2.2]; intro h; have := hf u; rw [h] at this; simp at this; exact this huv
              refine ⟨col, fun u v huv => ?_⟩
              by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
              · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
                rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
                exact absurd huv (hqind i j)
              · exact hRI u hu v (by rcases hcov v with h | h <;> [exact absurd h hv; exact h]) huv
              · exact (hRI v hv u (by rcases hcov u with h | h <;> [exact absurd h hu; exact h])
                  huv.symm).symm
              · have huR : u = r0 ∨ u = r1 ∨ u = r2 := by
                  rcases hcov u with h | h <;> [exact absurd h hu; exact h]
                have hvR : v = r0 ∨ v = r1 ∨ v = r2 := by
                  rcases hcov v with h | h <;> [exact absurd h hv; exact h]
                rcases huR with rfl | rfl | rfl <;> rcases hvR with rfl | rfl | rfl
                · exact absurd huv (H.loopless.irrefl _)
                · rw [hcR.1, hcR.2.1]; decide
                · rw [hcR.1, hcR.2.2]; decide
                · rw [hcR.2.1, hcR.1]; decide
                · exact absurd huv (H.loopless.irrefl _)
                · rw [hcR.2.1, hcR.2.2]; decide
                · rw [hcR.2.2, hcR.1]; decide
                · rw [hcR.2.2, hcR.2.1]; decide
                · exact absurd huv (H.loopless.irrefl _)
            · apply hno3c
              have hcol_nonedge : ∀ a b c : Fin 6,
                  (∀ u : Fin 6, u ∈ I ∨ u = a ∨ u = b ∨ u = c) →
                  a ∉ I → b ∉ I → c ∉ I → a ≠ b → a ≠ c → b ≠ c →
                  ¬ H.Adj b c → HasKCol H 3 := by
                intro a b c hcv haI hbI hcI hab hac hbc hnbc
                let col : Fin 6 → Fin 3 := fun u =>
                  if u ∈ I then 0 else if u = a then 1 else 2
                refine ⟨col, fun u v huv => ?_⟩
                by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
                · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
                  rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
                  exact absurd huv (hqind i j)
                · simp [col, hu, hv]; split_ifs <;> decide
                · simp [col, hu, hv]; split_ifs <;> decide
                · have huR : u = a ∨ u = b ∨ u = c := by
                    rcases hcv u with h | h <;> [exact absurd h hu; exact h]
                  have hvR : v = a ∨ v = b ∨ v = c := by
                    rcases hcv v with h | h <;> [exact absurd h hv; exact h]
                  rcases huR with rfl | rfl | rfl <;> rcases hvR with rfl | rfl | rfl
                  · exact absurd huv (H.loopless.irrefl _)
                  · simp [col, haI, hbI, hab.symm]
                  · simp [col, haI, hcI, hac.symm]
                  · simp [col, haI, hbI, hab.symm]
                  · exact absurd huv (H.loopless.irrefl _)
                  · exact absurd huv hnbc
                  · simp [col, haI, hcI, hac.symm]
                  · exact absurd huv.symm hnbc
                  · exact absurd huv (H.loopless.irrefl _)
              by_cases e01 : H.Adj r0 r1
              · by_cases e12 : H.Adj r1 r2
                · exact hcol_nonedge r1 r2 r0
                    (fun u => by rcases hcov u with h | h | h | h <;> tauto)
                    hr1_not hr2_not hr0_not hr12 hr01.symm hr02.symm
                    (fun h => htriR ⟨e01, e12, h⟩)
                · exact hcol_nonedge r0 r1 r2 hcov hr0_not hr1_not hr2_not hr01 hr02 hr12 e12
              · exact hcol_nonedge r2 r0 r1 (fun u => by rcases hcov u with h | h | h | h <;> tauto)
                  hr2_not hr0_not hr1_not hr02.symm hr12.symm hr01 e01
          · have huniv : ∃ v : Fin 6, ∀ u : Fin 6, u ≠ v → H.Adj v u := by
              by_contra hno_u; push Not at hno_u
              have hnoiso : ∀ v : Fin 6, ∃ u : Fin 6, (complG H).Adj v u := by
                intro v; rcases hno_u v with ⟨u, huv, hna⟩; exact ⟨u, huv.symm, hna⟩
              have hno_m3 : ¬ ∃ (a0 b0 a1 b1 a2 b2 : Fin 6),
                  (complG H).Adj a0 b0 ∧ (complG H).Adj a1 b1 ∧ (complG H).Adj a2 b2 ∧
                  ({a0, b0, a1, b1, a2, b2} : Finset (Fin 6)).card = 6 := by
                rintro ⟨a0, b0, a1, b1, a2, b2, h0, h1, h2, hcard6⟩
                have huniv6 : ({a0, b0, a1, b1, a2, b2} : Finset (Fin 6)) = Finset.univ :=
                  Finset.eq_univ_of_card _ (by simpa using hcard6)
                apply hno3c
                let col : Fin 6 → Fin 3 := fun u =>
                  if u = a0 ∨ u = b0 then 0 else if u = a1 ∨ u = b1 then 1 else 2
                refine ⟨col, fun u v huv heq => ?_⟩
                have hu : u ∈ ({a0, b0, a1, b1, a2, b2} : Finset (Fin 6)) := by rw [huniv6]; simp
                have hv : v ∈ ({a0, b0, a1, b1, a2, b2} : Finset (Fin 6)) := by rw [huniv6]; simp
                dsimp [col] at heq
                by_cases h0u : u = a0 ∨ u = b0 <;> by_cases h0v : v = a0 ∨ v = b0
                · rcases h0u with rfl | rfl <;> rcases h0v with rfl | rfl
                  · exact H.loopless.irrefl _ huv
                  · exact h0.2 huv
                  · exact h0.2 huv.symm
                  · exact H.loopless.irrefl _ huv
                · simp only [h0u, h0v, ↓reduceIte] at heq; split_ifs at heq <;> cases heq
                · simp only [h0u, h0v, ↓reduceIte] at heq; split_ifs at heq <;> cases heq
                · simp only [h0u, h0v, ↓reduceIte] at heq
                  by_cases h1u : u = a1 ∨ u = b1 <;> by_cases h1v : v = a1 ∨ v = b1
                  · rcases h1u with rfl | rfl <;> rcases h1v with rfl | rfl
                    · exact H.loopless.irrefl _ huv
                    · exact h1.2 huv
                    · exact h1.2 huv.symm
                    · exact H.loopless.irrefl _ huv
                  · simp only [h1u, h1v, ↓reduceIte] at heq; cases heq
                  · simp only [h1u, h1v, ↓reduceIte] at heq; cases heq
                  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
                    have hu2 : u = a2 ∨ u = b2 := by
                      rcases hu with h | h | h | h | h | h
                      · exact absurd (Or.inl h) h0u
                      · exact absurd (Or.inr h) h0u
                      · exact absurd (Or.inl h) h1u
                      · exact absurd (Or.inr h) h1u
                      · exact Or.inl h
                      · exact Or.inr h
                    have hv2 : v = a2 ∨ v = b2 := by
                      rcases hv with h | h | h | h | h | h
                      · exact absurd (Or.inl h) h0v
                      · exact absurd (Or.inr h) h0v
                      · exact absurd (Or.inl h) h1v
                      · exact absurd (Or.inr h) h1v
                      · exact Or.inl h
                      · exact Or.inr h
                    rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl
                    · exact H.loopless.irrefl _ huv
                    · exact h2.2 huv
                    · exact h2.2 huv.symm
                    · exact H.loopless.irrefl _ huv
              have hc_nt : ¬ HasClique (complG H) 3 := fun h => ha3 (hasClique_compl_iff.mp h)
              have hc_ni4 : ¬ HasIndep (complG H) 4 := fun h => h4 (hasIndep_compl_iff.mp h)
              by_cases hbip : IsBipartite (complG H)
              · exact hno_m3 (bipartite_three_matching (Or.inl rfl) hbip hc_ni4 hnoiso)
              · rcases tri_free_6_nonbip_has_C5 hc_nt hbip with ⟨e5, he5⟩
                let S5 : Finset (Fin 6) := Finset.univ.image e5
                have hS5c : S5.card = 5 := by
                  rw [Finset.card_image_of_injective _ e5.injective, Finset.card_fin]
                have hrem1 : (Finset.univ \ S5).card = 1 := by
                  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S5)
                  rw [Finset.card_fin, hS5c] at this; omega
                rcases Finset.card_eq_one.mp hrem1 with ⟨w, hw⟩
                have hw_not : w ∉ S5 := (Finset.mem_sdiff.mp (by rw [hw]; simp)).2
                rcases hnoiso w with ⟨u, hwu⟩
                have hu_in : u ∈ S5 := by
                  by_contra h
                  have : u ∈ Finset.univ \ S5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩
                  rw [hw, Finset.mem_singleton] at this
                  exact (complG H).loopless.irrefl w (this ▸ hwu)
                rcases Finset.mem_image.mp hu_in with ⟨i, _, rfl⟩
                let i1 : Fin 5 := ⟨(i.1 + 1) % 5, by omega⟩
                let i2 : Fin 5 := ⟨(i.1 + 2) % 5, by omega⟩
                let i3 : Fin 5 := ⟨(i.1 + 3) % 5, by omega⟩
                let i4 : Fin 5 := ⟨(i.1 + 4) % 5, by omega⟩
                have he12 : (complG H).Adj (e5 i1) (e5 i2) := (he5 i1 i2).mpr (adjC5_step12 i)
                have he34 : (complG H).Adj (e5 i3) (e5 i4) := (he5 i3 i4).mpr (adjC5_step34 i)
                have hcard6 :
                    ({w, e5 i, e5 i1, e5 i2, e5 i3, e5 i4} : Finset (Fin 6)).card = 6 := by
                  have hne_w : ∀ k : Fin 5, w ≠ e5 k := fun k h =>
                    hw_not (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
                  have h5 := c5_five_distinct i
                  dsimp only [i1, i2, i3, i4] at h5 ⊢
                  simp [Finset.card_insert_of_notMem, hne_w,
                    h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1,
                    h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1,
                    h5.2.2.2.2.2.2.2.2.2]
                exact hno_m3 ⟨w, e5 i, e5 i1, e5 i2, e5 i3, e5 i4, hwu, he12, he34, hcard6⟩
            rcases huniv with ⟨v, hv⟩
            rcases core_delete_universal (by omega) (by omega) hc v hv with ⟨hc', hconn'⟩
            rcases core_5_classify hc' hconn' with ⟨⟨isoK⟩⟩ | ⟨⟨isoC5⟩⟩
            · exact Or.inl (iso_add_univ_K v hv isoK)
            · exact Or.inr (iso_add_univ_C5 v hv isoC5)
        · exfalso
          rcases tri_free_6_nonbip_has_C5 h3 hnb with ⟨e5, he5⟩
          let S5 : Finset (Fin 6) := Finset.univ.image e5
          have hS5c : S5.card = 5 := by
            rw [Finset.card_image_of_injective _ e5.injective, Finset.card_fin]
          have hrem1 : (Finset.univ \ S5).card = 1 := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S5)
            rw [Finset.card_fin, hS5c] at this; omega
          rcases Finset.card_eq_one.mp hrem1 with ⟨w, hw⟩
          have hw_not : w ∉ S5 := (Finset.mem_sdiff.mp (by rw [hw]; simp)).2
          have hno_adj : ∀ i : Fin 5,
              ¬ (H.Adj w (e5 i) ∧ H.Adj w (e5 ⟨(i.1 + 1) % 5, by omega⟩)) := by
            intro i ⟨h1, h2⟩; apply h3
            let j : Fin 5 := ⟨(i.1 + 1) % 5, by omega⟩
            have hij : H.Adj (e5 i) (e5 j) := (he5 i j).mpr (by
              show adjC5 i j = true; simp [adjC5, j])
            refine ⟨fun | 0 => w | 1 => e5 i | 2 => e5 j, fun a b hab => ?_⟩
            rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
              rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
            all_goals
              first
              | exact absurd rfl hab
              | exact h1
              | exact h1.symm
              | exact h2
              | exact h2.symm
              | exact hij
              | exact hij.symm
          rcases dom_c5_indep (fun i => decide (H.Adj w (e5 i))) (fun i ⟨h1, h2⟩ =>
            hno_adj i ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩) with ⟨v, hv⟩
          have hdom : ∀ u : Fin 6, H.Adj w u → H.Adj (e5 v) u := by
            intro u hwu
            have huS : u ∈ S5 := by
              by_contra h
              have : u ∈ Finset.univ \ S5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩
              rw [hw, Finset.mem_singleton] at this
              exact H.loopless.irrefl w (this ▸ hwu)
            rcases Finset.mem_image.mp huS with ⟨i, _, rfl⟩
            exact (he5 v i).mpr (hv i (decide_eq_true hwu))
          have heq := core_no_domination hc hdom
          exact hw_not (heq ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)

private lemma tri_free_7_c5_core_false {H : SimpleGraph (Fin 7)} (hc : IsCore H)
    (hnt : ¬ HasClique H 3) (e5 : Fin 5 ↪ Fin 7)
    (he5 : ∀ i j, H.Adj (e5 i) (e5 j) ↔ graphC5.Adj i j) : False := by
  classical
  let S5 : Finset (Fin 7) := Finset.univ.image e5
  have hS5c : S5.card = 5 := by
    rw [Finset.card_image_of_injective _ e5.injective, Finset.card_fin]
  have hrem2 : (Finset.univ \ S5).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S5)
    rw [Finset.card_fin, hS5c] at this; omega
  rcases Finset.card_eq_two.mp hrem2 with ⟨u, v, huv, hdiff⟩
  have hu_not : u ∉ S5 := (Finset.mem_sdiff.mp (by rw [hdiff]; simp)).2
  have hv_not : v ∉ S5 := (Finset.mem_sdiff.mp (by rw [hdiff]; simp)).2
  have hcov : ∀ z : Fin 7, z ∈ S5 ∨ z = u ∨ z = v := by
    intro z; by_cases hz : z ∈ S5; exact Or.inl hz
    have : z ∈ Finset.univ \ S5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
    rw [hdiff] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact Or.inr this
  have hret_ok := c5_ret_tri_free
  have hno_tri_u : ∀ i : Fin 5,
      ¬ (H.Adj u (e5 i) ∧ H.Adj u (e5 ⟨(i.1 + 1) % 5, by omega⟩)) := by
    intro i ⟨h1, h2⟩; apply hnt
    let j : Fin 5 := ⟨(i.1 + 1) % 5, by omega⟩
    have hij : H.Adj (e5 i) (e5 j) := (he5 i j).mpr (by show adjC5 i j = true; simp [adjC5, j])
    refine ⟨fun | 0 => u | 1 => e5 i | 2 => e5 j, fun a b hab => ?_⟩
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hab
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
      | exact hij
      | exact hij.symm
  have hno_tri_v : ∀ i : Fin 5,
      ¬ (H.Adj v (e5 i) ∧ H.Adj v (e5 ⟨(i.1 + 1) % 5, by omega⟩)) := by
    intro i ⟨h1, h2⟩; apply hnt
    let j : Fin 5 := ⟨(i.1 + 1) % 5, by omega⟩
    have hij : H.Adj (e5 i) (e5 j) := (he5 i j).mpr (by show adjC5 i j = true; simp [adjC5, j])
    refine ⟨fun | 0 => v | 1 => e5 i | 2 => e5 j, fun a b hab => ?_⟩
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hab
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
      | exact hij
      | exact hij.symm
  have hno_tri_uv : H.Adj u v → ∀ i : Fin 5, ¬ (H.Adj u (e5 i) ∧ H.Adj v (e5 i)) := by
    intro hadj i ⟨h1, h2⟩; apply hnt
    refine ⟨fun | 0 => u | 1 => v | 2 => e5 i, fun a b hab => ?_⟩
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | rfl
    all_goals
      first
      | exact absurd rfl hab
      | exact hadj
      | exact hadj.symm
      | exact h1
      | exact h1.symm
      | exact h2
      | exact h2.symm
  rcases hret_ok (fun i => decide (H.Adj u (e5 i))) (fun i => decide (H.Adj v (e5 i)))
      (decide (H.Adj u v))
      (fun i ⟨h1, h2⟩ => hno_tri_u i ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
      (fun i ⟨h1, h2⟩ => hno_tri_v i ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
      (fun he i ⟨h1, h2⟩ =>
        hno_tri_uv (of_decide_eq_true he) i ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
    with ⟨a, b, ha, hb, hab⟩
  let f : H →g H :=
    { toFun := fun z => if z = u then e5 a else if z = v then e5 b else z
      map_rel' := by
        intro x y hxy
        have hne_u : ∀ z ∈ S5, z ≠ u := fun z hz h => hu_not (h ▸ hz)
        have hne_v : ∀ z ∈ S5, z ≠ v := fun z hz h => hv_not (h ▸ hz)
        rcases hcov x with hx | hxu | hxv <;> rcases hcov y with hy | hyu | hyv
        · simp [hne_u x hx, hne_v x hx, hne_u y hy, hne_v y hy, hxy]
        · simp only [hne_u x hx, hne_v x hx, hyu, ↓reduceIte]
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact ((he5 a i).mpr (ha i (decide_eq_true (hyu ▸ hxy).symm))).symm
        · simp only [hne_u x hx, hne_v x hx, hyv, huv.symm, ↓reduceIte]
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact ((he5 b i).mpr (hb i (decide_eq_true (hyv ▸ hxy).symm))).symm
        · simp only [hxu, hne_u y hy, hne_v y hy, ↓reduceIte]
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          exact (he5 a i).mpr (ha i (decide_eq_true (hxu ▸ hxy)))
        · exact absurd (hxu ▸ hyu ▸ hxy) (H.loopless.irrefl _)
        · simp only [hxu, hyv, huv.symm, ↓reduceIte]
          exact (he5 a b).mpr (hab (decide_eq_true (hxu ▸ hyv ▸ hxy)))
        · simp only [hxv, huv.symm, hne_u y hy, hne_v y hy, ↓reduceIte]
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          exact (he5 b i).mpr (hb i (decide_eq_true (hxv ▸ hxy)))
        · simp only [hxv, hyu, huv.symm, ↓reduceIte]
          exact ((he5 a b).mpr (hab (decide_eq_true (hxv ▸ hyu ▸ hxy).symm))).symm
        · exact absurd (hxv ▸ hyv ▸ hxy) (H.loopless.irrefl _) }
  have hsurj := (hc f).2
  rcases hsurj u with ⟨z, hz⟩
  change (if z = u then e5 a else if z = v then e5 b else z) = u at hz
  by_cases hzu : z = u
  · simp only [hzu, ↓reduceIte] at hz
    exact hu_not (hz ▸ Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
  · simp only [hzu, ↓reduceIte] at hz
    by_cases hzv : z = v
    · simp only [hzv, ↓reduceIte] at hz
      exact hu_not (hz ▸ Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)
    · simp only [hzv, ↓reduceIte] at hz
      exact hzu hz

private lemma core_7_projective {H : SimpleGraph (Fin 7)} (hc : IsCore H) (hconn : H.Connected) :
    IsProjective H := by
  classical
  have hnb := core_not_bipartite hc hconn (by simp)
  by_cases h7 : HasClique H 7
  · rcases isK_of_hasClique_card h7 with ⟨iso⟩
    exact isProjective_of_iso iso (clique_isProjective (by omega))
  · by_cases h6 : HasClique H 6
    · rcases h6 with ⟨q, hq⟩
      exact absurd (colorable_of_clique_plus_one ⟨q, hq⟩ h7)
        (core_not_k_colorable_of_clique hc (by simp) q hq)
    · by_cases h5 : HasClique H 5
      · rcases h5 with ⟨q, hq⟩
        exact absurd (colorable_of_clique_plus_two ⟨q, hq⟩ h6)
          (core_not_k_colorable_of_clique hc (by simp) q hq)
      · by_cases h4 : HasClique H 4
        · rcases h4 with ⟨q4, hq4⟩
          have hno4c : ¬ HasKCol H 4 := core_not_k_colorable_of_clique hc (by simp) q4 hq4
          by_cases ha3 : HasIndep H 3
          · exfalso
            rcases ha3 with ⟨qi, hqinj, hqind⟩
            let I : Finset (Fin 7) := Finset.univ.image qi
            have hI3 : I.card = 3 := by
              rw [Finset.card_image_of_injective _ hqinj, Finset.card_fin]
            let R : Finset (Fin 7) := Finset.univ \ I
            have hR4 : R.card = 4 := by
              have h1 : (Finset.univ \ I).card + I.card = 7 := by
                simpa [Finset.card_fin] using
                  Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
              show (Finset.univ \ I).card = 4; omega
            let eR : Fin 4 ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR4])).symm
            by_cases hR_k4 : ∀ i j : Fin 4, i ≠ j → H.Adj (eR i).1 (eR j).1
            · have hmiss : ∀ u : Fin 7, ∃ k : Fin 4, ¬ H.Adj u (eR k).1 := by
                intro u; by_contra hall; push Not at hall
                apply h5
                refine ⟨fun i => if h : i.1 < 4 then (eR ⟨i.1, h⟩).1 else u, fun a b hab => ?_⟩
                by_cases ha : a.1 < 4 <;> by_cases hb : b.1 < 4
                · simp only [ha, hb, ↓reduceDIte]
                  exact hR_k4 ⟨a.1, ha⟩ ⟨b.1, hb⟩
                    (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
                · simp only [ha, hb, ↓reduceDIte]; exact (hall ⟨a.1, ha⟩).symm
                · simp only [ha, hb, ↓reduceDIte]; exact hall ⟨b.1, hb⟩
                · exfalso; have := a.2; have := b.2; exact hab (Fin.ext (by omega))
              choose f hf using hmiss
              apply hno4c
              refine ⟨fun u => if h : u ∈ R then eR.symm ⟨u, h⟩ else f u, fun u v huv => ?_⟩
              by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
              · simp only [hu, hv, ↓reduceDIte]
                intro heq
                have := congrArg (fun k => (eR k).1) heq
                simp at this
                exact H.loopless.irrefl u (this ▸ huv)
              · simp only [hu, hv, ↓reduceDIte]
                intro heq; have hfv := hf v; rw [← heq] at hfv; simp at hfv; exact hfv huv.symm
              · simp only [hu, hv, ↓reduceDIte]
                intro heq; have hfu := hf u; rw [heq] at hfu; simp at hfu; exact hfu huv
              · exfalso
                have huI : u ∈ I := by
                  by_contra h; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
                have hvI : v ∈ I := by
                  by_contra h; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
                rcases Finset.mem_image.mp huI with ⟨i, _, rfl⟩
                rcases Finset.mem_image.mp hvI with ⟨j, _, rfl⟩
                exact hqind i j huv
            · push Not at hR_k4
              rcases hR_k4 with ⟨i0, j0, hij0, hna⟩
              apply hno4c
              have hcol3_4 : ∃ c : Fin 4 → Fin 3, ∀ a b : Fin 4,
                  (a ≠ i0 ∨ b ≠ j0) → (a ≠ j0 ∨ b ≠ i0) → a ≠ b → c a ≠ c b := by
                let S2 : Finset (Fin 4) := Finset.univ \ {i0, j0}
                have hS2 : S2.card = 2 := by
                  have := Finset.card_sdiff_add_card_eq_card
                    (Finset.subset_univ ({i0, j0} : Finset (Fin 4)))
                  rw [Finset.card_pair hij0, Finset.card_fin] at this
                  dsimp only [S2]; omega
                rcases Finset.card_eq_two.mp hS2 with ⟨k1, k2, hk12, hS2eq⟩
                have hk1_ne : k1 ≠ i0 ∧ k1 ≠ j0 := by
                  have : k1 ∈ S2 := by rw [hS2eq]; simp
                  simp [S2] at this; exact this
                have hk2_ne : k2 ≠ i0 ∧ k2 ≠ j0 := by
                  have : k2 ∈ S2 := by rw [hS2eq]; simp
                  simp [S2] at this; exact this
                have hcov4 : ∀ a : Fin 4, a = i0 ∨ a = j0 ∨ a = k1 ∨ a = k2 := by
                  intro a
                  by_cases h1 : a = i0; exact Or.inl h1
                  by_cases h2 : a = j0; exact Or.inr (Or.inl h2)
                  have : a ∈ S2 := by simp [S2, h1, h2]
                  rw [hS2eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  exact Or.inr (Or.inr this)
                refine ⟨fun a => if a = i0 ∨ a = j0 then 0 else if a = k1 then 1 else 2,
                  fun a b h1 h2 hab => ?_⟩
                rcases hcov4 a with rfl | rfl | rfl | rfl <;>
                  rcases hcov4 b with rfl | rfl | rfl | rfl
                all_goals
                  first
                  | exact absurd rfl hab
                  | (exfalso; rcases h1 with h | h <;> exact h rfl)
                  | (exfalso; rcases h2 with h | h <;> exact h rfl)
                  | simp [hk1_ne.1, hk1_ne.2, hk2_ne.1, hk2_ne.2, hk12.symm]
              rcases hcol3_4 with ⟨c, hc4⟩
              refine ⟨fun u => if h : u ∈ R then ⟨(c (eR.symm ⟨u, h⟩)).1, by omega⟩ else 3,
                fun u v huv => ?_⟩
              by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
              · simp only [hu, hv, ↓reduceDIte]
                have hne_ab : eR.symm ⟨u, hu⟩ ≠ eR.symm ⟨v, hv⟩ := fun h =>
                  H.loopless.irrefl u (by
                    have := congrArg (fun k => (eR k).1) h
                    simp at this; exact this ▸ huv)
                have hnot1 : eR.symm ⟨u, hu⟩ ≠ i0 ∨ eR.symm ⟨v, hv⟩ ≠ j0 := by
                  by_contra h; push Not at h
                  have hu' : u = (eR i0).1 := by rw [← h.1]; simp
                  have hv' : v = (eR j0).1 := by rw [← h.2]; simp
                  exact hna (hu' ▸ hv' ▸ huv)
                have hnot2 : eR.symm ⟨u, hu⟩ ≠ j0 ∨ eR.symm ⟨v, hv⟩ ≠ i0 := by
                  by_contra h; push Not at h
                  have hu' : u = (eR j0).1 := by rw [← h.1]; simp
                  have hv' : v = (eR i0).1 := by rw [← h.2]; simp
                  exact hna (hu' ▸ hv' ▸ huv).symm
                have hne_c := hc4 _ _ hnot1 hnot2 hne_ab
                intro heq
                exact hne_c (Fin.ext (by simpa using congrArg Fin.val heq))
              · simp only [hu, hv, ↓reduceDIte]
                intro heq; have h1 := congrArg Fin.val heq; have h2 := (c (eR.symm ⟨u, hu⟩)).2
                dsimp at h1; omega
              · simp only [hu, hv, ↓reduceDIte]
                intro heq; have h1 := congrArg Fin.val heq; have h2 := (c (eR.symm ⟨v, hv⟩)).2
                dsimp at h1; omega
              · exfalso
                have huI : u ∈ I := by
                  by_contra h; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
                have hvI : v ∈ I := by
                  by_contra h; exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩)
                rcases Finset.mem_image.mp huI with ⟨i, _, rfl⟩
                rcases Finset.mem_image.mp hvI with ⟨j, _, rfl⟩
                exact hqind i j huv
          · have huniv : ∃ v : Fin 7, ∀ u : Fin 7, u ≠ v → H.Adj v u := by
              by_contra hno_u; push Not at hno_u
              have hnoiso : ∀ v : Fin 7, ∃ u : Fin 7, (complG H).Adj v u := by
                intro v; rcases hno_u v with ⟨u, huv, hna⟩; exact ⟨u, huv.symm, hna⟩
              have hno_m3 : ¬ ∃ (a0 b0 a1 b1 a2 b2 : Fin 7),
                  (complG H).Adj a0 b0 ∧ (complG H).Adj a1 b1 ∧ (complG H).Adj a2 b2 ∧
                  ({a0, b0, a1, b1, a2, b2} : Finset (Fin 7)).card = 6 := by
                rintro ⟨a0, b0, a1, b1, a2, b2, h0, h1, h2, hcard6⟩
                have hrem1 :
                    (Finset.univ \ ({a0, b0, a1, b1, a2, b2} : Finset (Fin 7))).card = 1 := by
                  have := Finset.card_sdiff_add_card_eq_card
                    (Finset.subset_univ ({a0, b0, a1, b1, a2, b2} : Finset (Fin 7)))
                  rw [Finset.card_fin, hcard6] at this; omega
                rcases Finset.card_eq_one.mp hrem1 with ⟨w, hw⟩
                apply hno4c
                let col : Fin 7 → Fin 4 := fun u =>
                  if u = a0 ∨ u = b0 then 0 else if u = a1 ∨ u = b1 then 1
                  else if u = a2 ∨ u = b2 then 2 else 3
                refine ⟨col, fun u v huv heq => ?_⟩
                dsimp [col] at heq
                by_cases h0u : u = a0 ∨ u = b0 <;> by_cases h0v : v = a0 ∨ v = b0
                · rcases h0u with rfl | rfl <;> rcases h0v with rfl | rfl
                  · exact H.loopless.irrefl _ huv
                  · exact h0.2 huv
                  · exact h0.2 huv.symm
                  · exact H.loopless.irrefl _ huv
                · simp only [h0u, h0v, ↓reduceIte] at heq; split_ifs at heq <;> cases heq
                · simp only [h0u, h0v, ↓reduceIte] at heq; split_ifs at heq <;> cases heq
                · simp only [h0u, h0v, ↓reduceIte] at heq
                  by_cases h1u : u = a1 ∨ u = b1 <;> by_cases h1v : v = a1 ∨ v = b1
                  · rcases h1u with rfl | rfl <;> rcases h1v with rfl | rfl
                    · exact H.loopless.irrefl _ huv
                    · exact h1.2 huv
                    · exact h1.2 huv.symm
                    · exact H.loopless.irrefl _ huv
                  · simp only [h1u, h1v, ↓reduceIte] at heq; split_ifs at heq <;> cases heq
                  · simp only [h1u, h1v, ↓reduceIte] at heq; split_ifs at heq <;> cases heq
                  · simp only [h1u, h1v, ↓reduceIte] at heq
                    by_cases h2u : u = a2 ∨ u = b2 <;> by_cases h2v : v = a2 ∨ v = b2
                    · rcases h2u with rfl | rfl <;> rcases h2v with rfl | rfl
                      · exact H.loopless.irrefl _ huv
                      · exact h2.2 huv
                      · exact h2.2 huv.symm
                      · exact H.loopless.irrefl _ huv
                    · simp only [h2u, h2v, ↓reduceIte] at heq; cases heq
                    · simp only [h2u, h2v, ↓reduceIte] at heq; cases heq
                    · have huw : u ∈ Finset.univ \ ({a0, b0, a1, b1, a2, b2} : Finset (Fin 7)) := by
                        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                          Finset.mem_singleton, true_and, not_or]
                        push Not at h0u h1u h2u
                        exact ⟨h0u.1, h0u.2, h1u.1, h1u.2, h2u.1, h2u.2⟩
                      have hvw : v ∈ Finset.univ \ ({a0, b0, a1, b1, a2, b2} : Finset (Fin 7)) := by
                        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                          Finset.mem_singleton, true_and, not_or]
                        push Not at h0v h1v h2v
                        exact ⟨h0v.1, h0v.2, h1v.1, h1v.2, h2v.1, h2v.2⟩
                      rw [hw, Finset.mem_singleton] at huw hvw
                      exact H.loopless.irrefl _ (huw.symm ▸ hvw.symm ▸ huv)
              have hc_nt : ¬ HasClique (complG H) 3 := fun h => ha3 (hasClique_compl_iff.mp h)
              have hc_ni5 : ¬ HasIndep (complG H) 5 := fun h => h5 (hasIndep_compl_iff.mp h)
              by_cases hbip : IsBipartite (complG H)
              · exact hno_m3 (bipartite_three_matching (Or.inr rfl) hbip hc_ni5 hnoiso)
              · rcases tri_free_7_nonbip_C5_or_C7 hc_nt hbip with ⟨⟨iso7⟩⟩ | ⟨e5, he5⟩
                · apply hno_m3
                  refine ⟨iso7.symm 0, iso7.symm 1, iso7.symm 2, iso7.symm 3,
                    iso7.symm 4, iso7.symm 5,
                    iso7.symm.map_rel_iff.mpr (by decide),
                    iso7.symm.map_rel_iff.mpr (by decide),
                    iso7.symm.map_rel_iff.mpr (by decide), ?_⟩
                  simp [Finset.card_insert_of_notMem]
                · let S5 : Finset (Fin 7) := Finset.univ.image e5
                  have hS5c : S5.card = 5 := by
                    rw [Finset.card_image_of_injective _ e5.injective, Finset.card_fin]
                  have hrem2 : (Finset.univ \ S5).card = 2 := by
                    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S5)
                    rw [Finset.card_fin, hS5c] at this; omega
                  rcases Finset.card_eq_two.mp hrem2 with ⟨u, v, huv, hdiff⟩
                  have hu_not : u ∉ S5 := (Finset.mem_sdiff.mp (by rw [hdiff]; simp)).2
                  have hv_not : v ∉ S5 := (Finset.mem_sdiff.mp (by rw [hdiff]; simp)).2
                  by_cases heuv : (complG H).Adj u v
                  · apply hno_m3
                    have hne_u : ∀ k : Fin 5, u ≠ e5 k := fun k h =>
                      hu_not (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
                    have hne_v : ∀ k : Fin 5, v ≠ e5 k := fun k h =>
                      hv_not (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
                    refine ⟨u, v, e5 0, e5 1, e5 2, e5 3, heuv,
                      (he5 0 1).mpr (by decide), (he5 2 3).mpr (by decide), ?_⟩
                    simp [Finset.card_insert_of_notMem, huv, hne_u, hne_v]
                  · rcases hnoiso u with ⟨xu, hux⟩
                    rcases hnoiso v with ⟨xv, hvx⟩
                    have hxuS : xu ∈ S5 := by
                      by_contra h
                      have : xu ∈ Finset.univ \ S5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ xu, h⟩
                      rw [hdiff] at this
                      simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      rcases this with hxuu | hxuv
                      · exact (complG H).loopless.irrefl u (hxuu ▸ hux)
                      · exact heuv (hxuv ▸ hux)
                    have hxvS : xv ∈ S5 := by
                      by_contra h
                      have : xv ∈ Finset.univ \ S5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ xv, h⟩
                      rw [hdiff] at this
                      simp only [Finset.mem_insert, Finset.mem_singleton] at this
                      rcases this with hxvu | hxvv
                      · exact heuv (hxvu ▸ hvx).symm
                      · exact (complG H).loopless.irrefl v (hxvv ▸ hvx)
                    rcases Finset.mem_image.mp hxuS with ⟨iu, _, rfl⟩
                    rcases Finset.mem_image.mp hxvS with ⟨iv, _, rfl⟩
                    have hdiff_i : ∀ i j : Fin 5, i ≠ j →
                        (complG H).Adj u (e5 i) → (complG H).Adj v (e5 j) → False := by
                      intro i j hij hui hvj
                      rcases c5_edge_avoid_two i j hij with ⟨p, q, hps, hpt, hqs, hqt, hpq⟩
                      have hne_u : ∀ k : Fin 5, u ≠ e5 k := fun k h =>
                        hu_not (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
                      have hne_v : ∀ k : Fin 5, v ≠ e5 k := fun k h =>
                        hv_not (h ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
                      have hpq_ne : p ≠ q := adjC5_ne p q hpq
                      exact hno_m3 ⟨u, e5 i, v, e5 j, e5 p, e5 q, hui, hvj, (he5 p q).mpr hpq, by
                        simp [Finset.card_insert_of_notMem, huv, hne_u, hne_v,
                          (hne_v i).symm, hij, hps.symm, hpt.symm,
                          hqs.symm, hqt.symm, hpq_ne]⟩
                    have heq_i : iu = iv := by
                      by_contra hne; exact hdiff_i iu iv hne hux hvx
                    subst heq_i
                    have hdom_H : ∀ w : Fin 7, H.Adj (e5 iu) w → H.Adj u w := by
                      intro w hiw
                      have hwS : w ∈ S5 := by
                        by_contra h
                        have : w ∈ Finset.univ \ S5 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, h⟩
                        rw [hdiff] at this
                        simp only [Finset.mem_insert, Finset.mem_singleton] at this
                        rcases this with hwu | hwv
                        · exact hux.2 (hwu ▸ hiw).symm
                        · exact hvx.2 (hwv ▸ hiw).symm
                      rcases Finset.mem_image.mp hwS with ⟨iw, _, rfl⟩
                      have hne_iw : iw ≠ iu := fun h => H.loopless.irrefl (e5 iu) (h ▸ hiw)
                      by_contra hnu
                      have hne_u : u ≠ e5 iw := fun h =>
                        hu_not (h ▸ Finset.mem_image.mpr ⟨iw, Finset.mem_univ iw, rfl⟩)
                      exact hdiff_i iw iu hne_iw ⟨hne_u, hnu⟩ hvx
                    exact hu_not (core_no_domination hc hdom_H ▸
                      Finset.mem_image.mpr ⟨iu, Finset.mem_univ iu, rfl⟩)
            rcases huniv with ⟨v, hv⟩
            rcases core_delete_universal (by omega) (by omega) hc v hv with ⟨hc', hconn'⟩
            rcases core_6_classify hc' hconn' with ⟨⟨isoK⟩⟩ | ⟨⟨isoC5p1⟩⟩
            · rcases iso_add_univ_K v hv isoK with ⟨iso⟩
              exact isProjective_of_iso iso (clique_isProjective (by omega))
            · rcases iso_add_univ_C5p1 v hv isoC5p1 with ⟨iso⟩
              exact isProjective_of_iso iso c5p2_isProjective
        · by_cases h3 : HasClique H 3
          · rcases h3 with ⟨q3, hq3⟩
            have hno3c : ¬ HasKCol H 3 := core_not_k_colorable_of_clique hc (by simp) q3 hq3
            by_cases ha3 : HasIndep H 3
            · rcases k4free_alpha3_7_has_C5 h4 hno3c ha3 with ⟨e5, he5⟩
              exact c5_plus_two_projective hc h4 hno3c e5 he5
            · have hc_nt : ¬ HasClique (complG H) 3 := fun h => ha3 (hasClique_compl_iff.mp h)
              have hc_nbip : ¬ IsBipartite (complG H) := by
                rintro ⟨col, hcol⟩
                let A : Finset (Fin 7) := Finset.univ.filter (fun x => col x = true)
                let B : Finset (Fin 7) := Finset.univ.filter (fun x => col x = false)
                have hsum : A.card + B.card = 7 := by
                  have hdisj : Disjoint A B := by
                    rw [Finset.disjoint_left]; intro x hx hy
                    have h1 := (Finset.mem_filter.mp hx).2
                    have h2 := (Finset.mem_filter.mp hy).2
                    rw [h1] at h2; cases h2
                  have hunion : A ∪ B = Finset.univ := by
                    ext x
                    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                    cases col x <;> simp
                  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
                have hbig : ∃ S : Finset (Fin 7),
                    4 ≤ S.card ∧ ∀ x ∈ S, ∀ y ∈ S, ¬ (complG H).Adj x y := by
                  by_cases hA4 : 4 ≤ A.card
                  · exact ⟨A, hA4, fun x hx y hy hxy => hcol x y hxy
                      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)⟩
                  · exact ⟨B, by omega, fun x hx y hy hxy => hcol x y hxy
                      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)⟩
                rcases hbig with ⟨S, hS4, hSind⟩
                rcases Finset.exists_subset_card_eq hS4 with ⟨T, hTS, hT4⟩
                let e4 : Fin 4 ≃ T :=
                  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT4])).symm
                apply h4
                exact hasIndep_compl_iff.mp ⟨fun i => (e4 i).1,
                  fun i j hij => e4.injective (Subtype.ext hij),
                  fun i j => hSind _ (hTS (e4 i).2) _ (hTS (e4 j).2)⟩
              rcases tri_free_7_nonbip_C5_or_C7 hc_nt hc_nbip with ⟨⟨iso7⟩⟩ | ⟨e5, he5⟩
              · have hiso_bar : H ≃g graphC7bar := by
                  refine iso_of_equiv H graphC7bar iso7.toEquiv (fun x y => ?_)
                  show H.Adj x y ↔ adjC7bar (iso7 x) (iso7 y) = true
                  have hc_iff : (complG H).Adj x y ↔ adjC7 (iso7 x) (iso7 y) = true :=
                    iso7.map_rel_iff.symm
                  simp only [complG, adjC7bar, Bool.and_eq_true, bne_iff_ne,
                    Bool.not_eq_true'] at hc_iff ⊢
                  by_cases hxy : x = y
                  · subst hxy; simp
                  · have hne : iso7 x ≠ iso7 y := iso7.injective.ne hxy
                    constructor
                    · intro hadj
                      refine ⟨hne, ?_⟩
                      cases h : adjC7 (iso7 x) (iso7 y)
                      · rfl
                      · exact absurd hadj (hc_iff.mpr h).2
                    · rintro ⟨_, hnot⟩
                      by_contra hna
                      have := hc_iff.mp ⟨hxy, hna⟩
                      rw [hnot] at this; cases this
                exact isProjective_of_iso hiso_bar c7bar_isProjective
              · let rot : Fin 5 → Fin 5 := fun i => ⟨(2 * i.1) % 5, by omega⟩
                have hrot_inj : Function.Injective rot := by decide
                have hrot_c5 : ∀ i j : Fin 5,
                    (i ≠ j ∧ adjC5 (rot i) (rot j) = false) ↔ adjC5 i j = true := by decide
                let e5' : Fin 5 ↪ Fin 7 := ⟨fun i => e5 (rot i), e5.injective.comp hrot_inj⟩
                have he5' : ∀ i j : Fin 5, H.Adj (e5' i) (e5' j) ↔ graphC5.Adj i j := by
                  intro i j
                  have hc_ij := he5 (rot i) (rot j)
                  show H.Adj (e5 (rot i)) (e5 (rot j)) ↔ adjC5 i j = true
                  rw [← hrot_c5 i j]
                  by_cases hij : i = j
                  · subst hij; simp
                  · have hne : e5 (rot i) ≠ e5 (rot j) := e5.injective.ne (hrot_inj.ne hij)
                    constructor
                    · intro hadj
                      refine ⟨hij, ?_⟩
                      cases h : adjC5 (rot i) (rot j)
                      · rfl
                      · exact absurd hadj (hc_ij.mpr h).2
                    · rintro ⟨_, hnot⟩
                      by_contra hna
                      have := hc_ij.mp ⟨hne, hna⟩
                      change adjC5 (rot i) (rot j) = true at this
                      rw [hnot] at this; cases this
                exact c5_plus_two_projective hc h4 hno3c e5' he5'
          · rcases tri_free_7_nonbip_C5_or_C7 h3 hnb with ⟨⟨iso7⟩⟩ | ⟨e5, he5⟩
            · exact isProjective_of_iso iso7 c7_isProjective
            · exact absurd (tri_free_7_c5_core_false hc h3 e5 he5) id

private lemma connected_core_le7_isProjective {V : Type} [Fintype V] (H : SimpleGraph V)
    (hle : Fintype.card V ≤ 7) (hge : 3 ≤ Fintype.card V)
    (hconn : H.Connected) (hc : IsCore H) : IsProjective H := by
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let H' : SimpleGraph (Fin n) :=
    { Adj := fun i j => H.Adj (e.symm i) (e.symm j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩ }
  let iso : H ≃g H' := iso_of_equiv H H' e (fun u v => by simp [H'])
  apply isProjective_of_iso iso
  have hconn' : H'.Connected := connected_of_iso iso hconn
  have hc' : IsCore H' := isCore_of_iso iso hc
  have hn : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hn with h3 | h4 | h5 | h6 | h7
  · let e3 : Fin n ≃ Fin 3 := Equiv.cast (by rw [h3])
    let H3 : SimpleGraph (Fin 3) :=
      { Adj := fun i j => H'.Adj (e3.symm i) (e3.symm j)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => H'.loopless.irrefl _ h⟩ }
    let i3 : H' ≃g H3 := iso_of_equiv H' H3 e3 (fun u v => by simp [H3])
    rcases core_3_iso_K3 (isCore_of_iso i3 hc') (connected_of_iso i3 hconn') with ⟨ik⟩
    exact isProjective_of_iso (i3.trans ik) (clique_isProjective (by omega))
  · let e4 : Fin n ≃ Fin 4 := Equiv.cast (by rw [h4])
    let H4 : SimpleGraph (Fin 4) :=
      { Adj := fun i j => H'.Adj (e4.symm i) (e4.symm j)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => H'.loopless.irrefl _ h⟩ }
    let i4 : H' ≃g H4 := iso_of_equiv H' H4 e4 (fun u v => by simp [H4])
    rcases core_4_iso_K4 (isCore_of_iso i4 hc') (connected_of_iso i4 hconn') with ⟨ik⟩
    exact isProjective_of_iso (i4.trans ik) (clique_isProjective (by omega))
  · let e5 : Fin n ≃ Fin 5 := Equiv.cast (by rw [h5])
    let H5 : SimpleGraph (Fin 5) :=
      { Adj := fun i j => H'.Adj (e5.symm i) (e5.symm j)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => H'.loopless.irrefl _ h⟩ }
    let i5 : H' ≃g H5 := iso_of_equiv H' H5 e5 (fun u v => by simp [H5])
    rcases core_5_classify (isCore_of_iso i5 hc') (connected_of_iso i5 hconn') with ⟨⟨ik⟩⟩ | ⟨⟨ic⟩⟩
    · exact isProjective_of_iso (i5.trans ik) (clique_isProjective (by omega))
    · exact isProjective_of_iso (i5.trans ic) c5_isProjective
  · let e6 : Fin n ≃ Fin 6 := Equiv.cast (by rw [h6])
    let H6 : SimpleGraph (Fin 6) :=
      { Adj := fun i j => H'.Adj (e6.symm i) (e6.symm j)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => H'.loopless.irrefl _ h⟩ }
    let i6 : H' ≃g H6 := iso_of_equiv H' H6 e6 (fun u v => by simp [H6])
    rcases core_6_classify (isCore_of_iso i6 hc') (connected_of_iso i6 hconn') with ⟨⟨ik⟩⟩ | ⟨⟨ic⟩⟩
    · exact isProjective_of_iso (i6.trans ik) (clique_isProjective (by omega))
    · exact isProjective_of_iso (i6.trans ic) c5p1_isProjective
  · let e7 : Fin n ≃ Fin 7 := Equiv.cast (by rw [h7])
    let H7 : SimpleGraph (Fin 7) :=
      { Adj := fun i j => H'.Adj (e7.symm i) (e7.symm j)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => H'.loopless.irrefl _ h⟩ }
    let i7 : H' ≃g H7 := iso_of_equiv H' H7 e7 (fun u v => by simp [H7])
    exact isProjective_of_iso i7
      (core_7_projective (isCore_of_iso i7 hc') (connected_of_iso i7 hconn'))

end Wave12ProjectiveCores

theorem BR.solution :
    Boundless.Problems.Curated.ProjectiveIndecomposableCores.AtMostSeven := by
  intro V _ H hle hge hconn hc
  constructor
  · exact Wave12ProjectiveCores.isProjective_not_decomposable H
  · intro _
    exact Wave12ProjectiveCores.connected_core_le7_isProjective H hle hge hconn hc
