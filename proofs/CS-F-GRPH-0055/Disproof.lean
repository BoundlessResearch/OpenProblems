import Boundless.Problems.FC.Erdos740

namespace E740

open Cardinal Function

abbrev W : Type := (Cardinal.aleph 1 : Cardinal.{0}).ord.ToType

theorem no_inj (f : W → ℕ) (hf : Injective f) : False := by
  have h1 : Cardinal.mk W = Cardinal.aleph 1 := by
    have := Ordinal.card_type (α := W) (· < ·)
    rw [Ordinal.type_toType, Cardinal.card_ord] at this
    exact this.symm
  have h2 := Cardinal.mk_le_of_injective hf
  rw [h1, Cardinal.mk_nat] at h2
  exact absurd h2 (not_le.mpr Cardinal.aleph0_lt_aleph_one)

def Good (g : Set (W × ℕ)) : Prop :=
  (∀ x n m, (x, n) ∈ g → (x, m) ∈ g → n = m) ∧
  (∀ x y n, (x, n) ∈ g → (y, n) ∈ g → x = y) ∧
  (∀ x y n, x ≤ y → (y, n) ∈ g → ∃ m, (x, m) ∈ g)

abbrev T : Type := {g : Set (W × ℕ) // Good g}

theorem exists_free (t : T) : ∃ x, ∀ n, (x, n) ∉ t.1 := by
  by_contra h
  push Not at h
  choose f hf using h
  exact no_inj f (fun x y hxy => t.2.2.1 x y (f x) (hf x) (hxy ▸ hf y))

noncomputable def pos (t : T) : W :=
  WellFounded.min wellFounded_lt {x | ∀ n, (x, n) ∉ t.1} (exists_free t)

theorem pos_spec (t : T) (n : ℕ) : (pos t, n) ∉ t.1 :=
  WellFounded.min_mem wellFounded_lt {x | ∀ n, (x, n) ∉ t.1} (exists_free t) n

theorem lt_pos {t : T} {x : W} {n : ℕ} (h : (x, n) ∈ t.1) : x < pos t := by
  by_contra hc
  obtain ⟨m, hm⟩ := t.2.2.2 (pos t) x n (not_lt.mp hc) h
  exact pos_spec t m hm

theorem dom_of_lt_pos {t : T} {y : W} (h : y < pos t) : ∃ n, (y, n) ∈ t.1 := by
  by_contra hc
  push Not at hc
  exact WellFounded.not_lt_min wellFounded_lt {x | ∀ n, (x, n) ∉ t.1} hc h

theorem pos_mem {a t : T} (hsub : a.1 ⊆ t.1) (hne : a ≠ t) : ∃ n, (pos a, n) ∈ t.1 := by
  have hss : a.1 ⊂ t.1 := LE.le.ssubset_of_ne hsub (fun h => hne (Subtype.ext h))
  obtain ⟨⟨x, n⟩, hpt, hpa⟩ := Set.exists_of_ssubset hss
  rcases lt_or_ge x (pos a) with hx | hx
  · obtain ⟨m, hm⟩ := dom_of_lt_pos hx
    have := t.2.1 x n m hpt (hsub hm)
    subst this
    exact absurd hm hpa
  · exact t.2.2.2 (pos a) x n hx hpt

theorem eq_of_pos {a b t : T} (ha : a.1 ⊆ t.1) (hb : b.1 ⊆ t.1) (h : pos a = pos b) : a = b := by
  have key : ∀ a b : T, a.1 ⊆ t.1 → b.1 ⊆ t.1 → pos a = pos b → a.1 ⊆ b.1 := by
    intro a b ha hb h p hp
    obtain ⟨x, n⟩ := p
    have hx := lt_pos hp
    rw [h] at hx
    obtain ⟨m, hm⟩ := dom_of_lt_pos hx
    have := t.2.1 x n m (ha hp) (hb hm)
    subst this
    exact hm
  exact Subtype.ext (Set.Subset.antisymm (key a b ha hb h) (key b a hb ha h.symm))

def G : SimpleGraph T := SimpleGraph.fromRel (fun s t : T => s.1 ⊆ t.1)

def restr (t : T) (x : W) : T :=
  ⟨{p | p ∈ t.1 ∧ p.1 < x},
    ⟨fun y n m hn hm => t.2.1 y n m hn.1 hm.1,
     fun y z n hy hz => t.2.2.1 y z n hy.1 hz.1,
     fun y z n hyz hz => by
       obtain ⟨m, hm⟩ := t.2.2.2 y z n hyz hz.1
       exact ⟨m, hm, lt_of_le_of_lt hyz hz.2⟩⟩⟩

theorem restr_sub (t : T) (x : W) : (restr t x).1 ⊆ t.1 := fun _ hp => hp.1

theorem restr_ne {t : T} {x : W} {n : ℕ} (h : (x, n) ∈ t.1) : restr t x ≠ t := by
  intro he
  have : (x, n) ∈ (restr t x).1 := by rw [he]; exact h
  exact lt_irrefl x this.2

theorem restr_eq {t u : T} (hsub : t.1 ⊆ u.1) {x : W} {n : ℕ} (h : (x, n) ∈ t.1) :
    restr t x = restr u x := by
  apply Subtype.ext
  ext ⟨y, k⟩
  constructor
  · intro hp; exact ⟨hsub hp.1, hp.2⟩
  · intro hp
    obtain ⟨k', hk'⟩ := t.2.2.2 y x n (le_of_lt hp.2) h
    have := u.2.1 y k k' hp.1 (hsub hk')
    subst this
    exact ⟨hk', hp.2⟩


/-- Claim A: the comparability graph has no colouring with colours in `ℕ`. -/
theorem no_nat_coloring (c : G.Coloring ℕ) : False := by
  let S : Set (Set (W × ℕ)) :=
    {g | ∃ h : Good g, ∀ x n, (x, n) ∈ g → n = c (restr ⟨g, h⟩ x)}
  obtain ⟨m, hmS, hmax⟩ := zorn_subset S (by
    intro C hCS hC
    have tot : ∀ g₁ ∈ C, ∀ g₂ ∈ C, g₁ ⊆ g₂ ∨ g₂ ⊆ g₁ := by
      intro g₁ h₁ g₂ h₂
      by_cases he : g₁ = g₂
      · exact Or.inl (he ▸ le_refl _)
      · exact hC h₁ h₂ he
    have gd : ∀ g ∈ C, Good g := fun g hg => (hCS hg).1
    have hgood : Good (⋃₀ C) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro x n k ⟨g₁, h₁, hn⟩ ⟨g₂, h₂, hk⟩
        rcases tot g₁ h₁ g₂ h₂ with hs | hs
        · exact (gd g₂ h₂).1 x n k (hs hn) hk
        · exact (gd g₁ h₁).1 x n k hn (hs hk)
      · rintro x y n ⟨g₁, h₁, hn⟩ ⟨g₂, h₂, hk⟩
        rcases tot g₁ h₁ g₂ h₂ with hs | hs
        · exact (gd g₂ h₂).2.1 x y n (hs hn) hk
        · exact (gd g₁ h₁).2.1 x y n hn (hs hk)
      · rintro x y n hxy ⟨g, hg, hn⟩
        obtain ⟨k, hk⟩ := (gd g hg).2.2 x y n hxy hn
        exact ⟨k, g, hg, hk⟩
    refine ⟨⋃₀ C, ⟨hgood, ?_⟩, fun g hg => Set.subset_sUnion_of_mem hg⟩
    rintro x n ⟨g, hg, hn⟩
    obtain ⟨hgg, hcode⟩ := hCS hg
    rw [hcode x n hn]
    congr 1
    exact restr_eq (t := ⟨g, hgg⟩) (u := ⟨⋃₀ C, hgood⟩)
      (Set.subset_sUnion_of_mem hg) hn)
  obtain ⟨hm, hcode⟩ := hmS
  let mt : T := ⟨m, hm⟩
  let x0 := pos mt
  have hfree : ∀ n, (x0, n) ∉ m := pos_spec mt
  let m' : Set (W × ℕ) := insert (x0, c mt) m
  have hm' : Good m' := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x n k (hn | hn) (hk | hk)
      · simp only [Prod.mk.injEq] at hn hk; rw [hn.2, hk.2]
      · simp only [Prod.mk.injEq] at hn; rw [hn.1] at hk; exact absurd hk (hfree k)
      · simp only [Prod.mk.injEq] at hk; rw [hk.1] at hn; exact absurd hn (hfree n)
      · exact hm.1 x n k hn hk
    · have bad : ∀ y, (y, c mt) ∈ m → False := by
        intro y hy
        have h1 := hcode y (c mt) hy
        have hadj : G.Adj (restr mt y) mt := by
          refine ⟨restr_ne (t := mt) hy, Or.inl (restr_sub mt y)⟩
        exact c.valid hadj h1.symm
      rintro x y n (hn | hn) (hk | hk)
      · simp only [Prod.mk.injEq] at hn hk; rw [hn.1, hk.1]
      · simp only [Prod.mk.injEq] at hn; rw [hn.2] at hk; exact (bad y hk).elim
      · simp only [Prod.mk.injEq] at hk; rw [hk.2] at hn; exact (bad x hn).elim
      · exact hm.2.1 x y n hn hk
    · rintro x y n hxy (hn | hn)
      · simp only [Prod.mk.injEq] at hn
        rw [hn.1] at hxy
        rcases lt_or_eq_of_le hxy with hlt | heq
        · obtain ⟨k, hk⟩ := dom_of_lt_pos (t := mt) hlt
          exact ⟨k, Or.inr hk⟩
        · exact ⟨c mt, Or.inl (by rw [heq])⟩
      · obtain ⟨k, hk⟩ := hm.2.2 x y n hxy hn
        exact ⟨k, Or.inr hk⟩
  have hsub : m ⊆ m' := Set.subset_insert _ _
  have hm'S : m' ∈ S := by
    refine ⟨hm', ?_⟩
    rintro x n (hn | hn)
    · simp only [Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      congr 1
      apply Subtype.ext
      ext ⟨y, k⟩
      constructor
      · intro hy
        exact ⟨Or.inr hy, lt_pos (t := mt) hy⟩
      · rintro ⟨hy | hy, hlt⟩
        · simp only [Prod.mk.injEq] at hy; rw [hy.1] at hlt; exact absurd hlt (lt_irrefl _)
        · exact hy
    · rw [hcode x n hn]
      congr 1
      exact restr_eq (t := mt) (u := ⟨m', hm'⟩) hsub hn
  have := hmax hm'S hsub
  exact hfree (c mt) (this (Or.inl rfl))

/-- `G` has no colouring by a countable colour type. -/
theorem aleph0_lt_chrom : ℵ₀ < Boundless.Problems.FC.Erdos740.chromaticCardinal G := by
  unfold Boundless.Problems.FC.Erdos740.chromaticCardinal
  have hne : {κ : Cardinal | ∃ (C : Type) (_ : Cardinal.mk C = κ), Nonempty (G.Coloring C)}.Nonempty :=
    ⟨_, T, rfl, ⟨G.selfColoring⟩⟩
  obtain ⟨C, hC, ⟨c⟩⟩ := csInf_mem hne
  rw [← hC]
  by_contra hle
  have : Countable C := Cardinal.mk_le_aleph0_iff.mp (not_lt.mp hle)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat C
  exact no_nat_coloring (SimpleGraph.Coloring.mk (fun v => f (c v))
    (fun h e => c.valid h (hf e)))


noncomputable def val (t : T) (x : W) : Option ℕ := by
  classical
  exact if h : ∃ n, (x, n) ∈ t.1 then some (Classical.choose h) else none

theorem val_spec {t : T} {x : W} {n : ℕ} (h : val t x = some n) : (x, n) ∈ t.1 := by
  unfold val at h
  split_ifs at h with hx
  · cases h; exact Classical.choose_spec hx

theorem val_of_mem {t : T} {x : W} {n : ℕ} (h : (x, n) ∈ t.1) : val t x = some n := by
  have hx : ∃ n, (x, n) ∈ t.1 := ⟨n, h⟩
  unfold val
  simp only [hx, ↓reduceDIte]
  rw [t.2.1 x _ n (Classical.choose_spec hx) h]

/-- Claim B: the colouring of a triangle-free subgraph. -/
noncomputable def col (H : G.Subgraph) (t : T) : Option (Option ℕ) := by
  classical
  exact if h : ∃ a : T, a.1 ⊆ t.1 ∧ H.Adj a t then some (val t (pos (Classical.choose h))) else none

theorem col_ne (H : G.Subgraph) (htf : ∀ a b d, H.Adj a b → H.Adj b d → H.Adj a d → False)
    {s t : T} (hst : s.1 ⊆ t.1) (hadj : H.Adj s t) : col H s ≠ col H t := by
  have ht : ∃ a : T, a.1 ⊆ t.1 ∧ H.Adj a t := ⟨s, hst, hadj⟩
  have hta := Classical.choose_spec ht
  unfold col
  simp only [ht, ↓reduceDIte]
  by_cases hs : ∃ b : T, b.1 ⊆ s.1 ∧ H.Adj b s
  · simp only [hs, ↓reduceDIte]
    have hsb := Classical.choose_spec hs
    intro heq
    have heq' := Option.some_injective _ heq
    obtain ⟨n, hn⟩ := pos_mem hsb.1 (H.adj_sub hsb.2).1
    rw [val_of_mem hn] at heq'
    have h1 := val_spec heq'.symm
    have h2 := t.2.2.1 _ _ n h1 (hst hn)
    have h3 := eq_of_pos hta.1 (fun p hp => hst (hsb.1 hp)) h2
    rw [← h3] at hsb
    exact htf _ s t hsb.2 hadj hta.2
  · simp only [hs, ↓reduceDIte]
    simp

theorem triangle_free (H : G.Subgraph) (hH : Boundless.Problems.FC.Erdos740.NoShortOddCycle H.coe 3) :
    ∀ a b d, H.Adj a b → H.Adj b d → H.Adj a d → False := by
  intro a b d hab hbd had
  let A : H.verts := ⟨a, H.edge_vert hab⟩
  let B : H.verts := ⟨b, H.edge_vert hbd⟩
  let D : H.verts := ⟨d, H.edge_vert hbd.symm⟩
  have hAB : H.coe.Adj A B := hab
  have hBD : H.coe.Adj B D := hbd
  have hDA : H.coe.Adj D A := had.symm
  have nAB : A ≠ B := H.coe.ne_of_adj hAB
  have nBD : B ≠ D := H.coe.ne_of_adj hBD
  have nDA : D ≠ A := H.coe.ne_of_adj hDA
  let c : H.coe.Walk A A := .cons hAB (.cons hBD (.cons hDA .nil))
  have hc : c.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    constructor
    · simp [SimpleGraph.Walk.cons_isPath_iff, nBD, nDA, nAB.symm]
    · simp [nAB, nAB.symm, nDA.symm, nBD]
  have hl : c.length = 3 := rfl
  have := hH A c hc (by rw [hl]; decide)
  rw [hl] at this
  exact absurd this (by decide)

theorem chrom_sub_le (H : G.Subgraph) (hH : Boundless.Problems.FC.Erdos740.NoShortOddCycle H.coe 3) :
    Boundless.Problems.FC.Erdos740.chromaticCardinal H.coe ≤ ℵ₀ := by
  have htf := triangle_free H hH
  let cH : H.coe.Coloring (Option (Option ℕ)) := SimpleGraph.Coloring.mk (fun v => col H v.1)
    (by
      intro u v huv
      have hG : G.Adj u.1 v.1 := H.adj_sub huv
      rcases hG.2 with h | h
      · exact col_ne H htf h huv
      · exact (col_ne H htf h (H.adj_symm huv)).symm)
  unfold Boundless.Problems.FC.Erdos740.chromaticCardinal
  exact le_trans (csInf_le' ⟨Option (Option ℕ), rfl, ⟨cH⟩⟩) Cardinal.mk_le_aleph0

end E740

theorem BR.solution : ¬ Boundless.Problems.FC.Erdos740.Goal := by
  intro hGoal
  obtain ⟨H, hEq, hNo⟩ := hGoal E740.T E740.G (le_of_lt E740.aleph0_lt_chrom) 3
  have h1 := E740.chrom_sub_le H hNo
  rw [hEq] at h1
  exact absurd E740.aleph0_lt_chrom (not_lt.mpr h1)
