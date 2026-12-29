import Boundless.Problems.FC.Erdos1032
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace BRSol1032
open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- `χ` respects the lists `D` on `W` and is proper on the edges of `G[W]` lying in `S`. -/
def Col (G : SimpleGraph V) (W : Finset V) (D : V → Finset (Fin 3)) (S : Finset (Sym2 V))
    (χ : V → Fin 3) : Prop :=
  (∀ x ∈ W, χ x ∈ D x) ∧ ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → s(x, y) ∈ S → χ x ≠ χ y

/-- No singleton list can still be propagated along an edge of `G[W]`. -/
def Closed (G : SimpleGraph V) (W : Finset V) (D : V → Finset (Fin 3)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ a, D x = {a} → a ∉ D y

/-- Total list size on `W`. -/
def sz (W : Finset V) (D : V → Finset (Fin 3)) : ℕ := ∑ x ∈ W, (D x).card

lemma Col.mono {W : Finset V} {D : V → Finset (Fin 3)} {S : Finset (Sym2 V)} {χ : V → Fin 3}
    (h : Col G W D S χ) {W' : Finset V} {S' : Finset (Sym2 V)} (hW : W' ⊆ W) (hS : S' ⊆ S) :
    Col G W' D S' χ :=
  ⟨fun x hx => h.1 x (hW hx), fun x hx y hy hxy he => h.2 x (hW hx) y (hW hy) hxy (hS he)⟩

lemma Col.dom {W : Finset V} {D : V → Finset (Fin 3)} {S : Finset (Sym2 V)} {χ : V → Fin 3}
    (h : Col G W D S χ) {D' : V → Finset (Fin 3)} (hD : ∀ x ∈ W, χ x ∈ D' x) :
    Col G W D' S χ := ⟨hD, h.2⟩

lemma sz_mono {W W' : Finset V} {D D' : V → Finset (Fin 3)} (hW : W ⊆ W')
    (hD : ∀ x ∈ W, (D x).card ≤ (D' x).card) : sz W D ≤ sz W' D' :=
  (Finset.sum_le_sum hD).trans (Finset.sum_le_sum_of_subset hW)

lemma sz_update [DecidableEq V] {W : Finset V} {D : V → Finset (Fin 3)} {x : V} (hx : x ∈ W)
    (A : Finset (Fin 3)) : sz W (Function.update D x A) + (D x).card = sz W D + A.card := by
  unfold sz
  rw [← Finset.add_sum_erase W _ hx, ← Finset.add_sum_erase W (fun y => (D y).card) hx]
  have h1 : ∑ y ∈ W.erase x, (Function.update D x A y).card = ∑ y ∈ W.erase x, (D y).card :=
    Finset.sum_congr rfl (fun y hy => by
      rw [Function.update_apply]; simp only [Finset.ne_of_mem_erase hy, ↓reduceIte])
  rw [h1, Function.update_apply]
  simp only [↓reduceIte]
  omega

lemma update_sub [DecidableEq V] {D : V → Finset (Fin 3)} {x : V} {c : Fin 3} (hc : c ∈ D x) (y : V) :
    Function.update D x {c} y ⊆ D y := by
  rw [Function.update_apply]
  split_ifs with h
  · subst h; exact Finset.singleton_subset_iff.mpr hc
  · exact subset_rfl

lemma update_card_le [DecidableEq V] {D : V → Finset (Fin 3)} (hne : ∀ x, (D x).Nonempty) (x : V) (c : Fin 3)
    (y : V) : (Function.update D x {c} y).card ≤ (D y).card := by
  rw [Function.update_apply]
  split_ifs with h
  · subst h; rw [Finset.card_singleton]; exact (hne y).card_pos
  · exact le_rfl

/-- Lemma 1: closure under singleton propagation, with an edge certificate. -/
theorem closure [Fintype V] [DecidableEq V] (W : Finset V) (D : V → Finset (Fin 3)) :
    ∃ D' : V → Finset (Fin 3), ∃ C : Finset (Sym2 V),
      (∀ x, D' x ⊆ D x) ∧ C.card + sz W D' ≤ sz W D ∧ Closed G W D' ∧
      ∀ χ, Col G W D C χ → ∀ x ∈ W, χ x ∈ D' x := by
  suffices H : ∀ m, ∀ D : V → Finset (Fin 3), sz W D = m →
      ∃ D' : V → Finset (Fin 3), ∃ C : Finset (Sym2 V),
      (∀ x, D' x ⊆ D x) ∧ C.card + sz W D' ≤ sz W D ∧ Closed G W D' ∧
      ∀ χ, Col G W D C χ → ∀ x ∈ W, χ x ∈ D' x from H _ D rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro D hm
  by_cases hc : Closed G W D
  · exact ⟨D, ∅, fun x => subset_rfl, by simp, hc, fun χ hχ => hχ.1⟩
  · have hc' : ∃ x ∈ W, ∃ y ∈ W, G.Adj x y ∧ ∃ a, D x = {a} ∧ a ∈ D y := by
      by_contra hh
      apply hc
      intro x hx y hy hxy a ha hay
      exact hh ⟨x, hx, y, hy, hxy, a, ha, hay⟩
    obtain ⟨x, hx, y, hy, hxy, a, hxa, hay⟩ := hc'
    have hs := sz_update (D := D) hy ((D y).erase a)
    rw [Finset.card_erase_of_mem hay] at hs
    have h1 : 1 ≤ (D y).card := Finset.card_pos.mpr ⟨a, hay⟩
    obtain ⟨D', C, hsub, hcard, hcl, htr⟩ :=
      ih (sz W (Function.update D y ((D y).erase a))) (by omega) _ rfl
    refine ⟨D', insert s(x, y) C, fun z => (hsub z).trans ?_, ?_, hcl, ?_⟩
    · rw [Function.update_apply]
      split_ifs with hz
      · subst hz; exact Finset.erase_subset _ _
      · exact subset_rfl
    · have := Finset.card_insert_le s(x, y) C
      omega
    · intro χ hχ
      apply htr
      refine ⟨fun z hz => ?_, fun u hu v hv huv he =>
        hχ.2 u hu v hv huv (Finset.mem_insert_of_mem he)⟩
      rw [Function.update_apply]
      split_ifs with hzy
      · subst hzy
        refine Finset.mem_erase.mpr ⟨?_, hχ.1 z hz⟩
        have hxa' : χ x = a := by
          have := hχ.1 x hx
          rw [hxa, Finset.mem_singleton] at this
          exact this
        have := hχ.2 x hx z hy hxy (Finset.mem_insert_self _ _)
        rw [hxa'] at this
        exact fun h => this h.symm
      · exact hχ.1 z hz

/-- Some element of a list (if nonempty). -/
noncomputable def pick (A : Finset (Fin 3)) : Fin 3 := if h : A.Nonempty then h.choose else 0

lemma pick_mem {A : Finset (Fin 3)} (h : A.Nonempty) : pick A ∈ A := by
  unfold pick; simp only [h, ↓reduceDIte]; exact h.choose_spec

lemma pick_singleton (a : Fin 3) : pick {a} = a :=
  Finset.mem_singleton.mp (pick_mem (Finset.singleton_nonempty a))

lemma card_le_two_sub {A B : Finset (Fin 3)} (hAB : A ⊆ B) (hB : B.card ≤ 2) (hA : A.Nonempty)
    (hne : A ≠ B) : ∃ b, A = {b} := by
  have h1 : A.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩)
  have h2 : A.card = 1 := by have := hA.card_pos; omega
  exact Finset.card_eq_one.mp h2

/-- Lemma 2: autarky for lists of size at most two. -/
theorem autarky {W : Finset V} {D σ : V → Finset (Fin 3)} {S : Finset (Sym2 V)} {χ : V → Fin 3}
    (hσ : ∀ x, σ x ⊆ D x) (hD : ∀ x ∈ W, (D x).card ≤ 2)
    (hne : ∀ x ∈ W, (σ x).Nonempty) (hcl : Closed G W σ) (h : Col G W D S χ) :
    ∃ χ', Col G W σ S χ' := by
  classical
  have key : ∀ x ∈ W, χ x ∉ σ x → ∃ b, σ x = {b} ∧ pick (σ x) = b := by
    intro x hx h1
    obtain ⟨b, hb⟩ := card_le_two_sub (hσ x) (hD x hx) (hne x hx)
      (fun e => h1 (e ▸ h.1 x hx))
    exact ⟨b, hb, by rw [hb, pick_singleton]⟩
  refine ⟨fun x => if χ x ∈ σ x then χ x else pick (σ x), fun x hx => ?_,
    fun x hx y hy hxy he => ?_⟩
  · by_cases h1 : χ x ∈ σ x
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]; exact pick_mem (hne x hx)
  · by_cases h1 : χ x ∈ σ x <;> by_cases h2 : χ y ∈ σ y <;> simp only [h1, h2, ↓reduceIte]
    · exact h.2 x hx y hy hxy he
    · obtain ⟨b, hb, hp⟩ := key y hy h2
      rw [hp]
      intro e
      exact hcl y hy x hx hxy.symm b hb (by rw [← e]; exact h1)
    · obtain ⟨b, hb, hp⟩ := key x hx h1
      rw [hp]
      intro e
      exact hcl x hx y hy hxy b hb (by rw [e]; exact h2)
    · obtain ⟨b, hb, hp⟩ := key x hx h1
      rw [hp]
      intro e
      exact hcl x hx y hy hxy b hb (by rw [e]; exact pick_mem (hne y hy))

/-- Lemma 3: unsatisfiable instances with lists of size at most two have linear certificates. -/
theorem caseA [Fintype V] [DecidableEq V] (W : Finset V) (m : ℕ) : ∀ D : V → Finset (Fin 3), sz W D = m →
    (∀ x ∈ W, (D x).card ≤ 2) → (∀ χ, ¬ Col G W D univ χ) →
    ∃ C : Finset (Sym2 V), C.card ≤ 2 * m ∧ ∀ χ, ¬ Col G W D C χ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro D hm hD2 hun
  obtain ⟨D', C0, hsub, hcard, hcl, htr⟩ := closure (G := G) W D
  have tr : ∀ S χ, Col G W D (C0 ∪ S) χ → Col G W D' S χ := fun S χ h =>
    ⟨htr χ (h.mono subset_rfl Finset.subset_union_left),
      fun x hx y hy hxy he => h.2 x hx y hy hxy (Finset.mem_union_right _ he)⟩
  by_cases hemp : ∃ x ∈ W, D' x = ∅
  · obtain ⟨x, hx, hx0⟩ := hemp
    refine ⟨C0, by omega, fun χ hχ => ?_⟩
    have := htr χ hχ x hx
    rw [hx0] at this
    simp at this
  have hne : ∀ x ∈ W, (D' x).Nonempty := fun x hx =>
    Finset.nonempty_of_ne_empty (fun h0 => hemp ⟨x, hx, h0⟩)
  have hD'2 : ∀ x ∈ W, (D' x).card ≤ 2 := fun x hx =>
    (Finset.card_le_card (hsub x)).trans (hD2 x hx)
  by_cases hall : ∀ x ∈ W, (D' x).card ≤ 1
  · exfalso
    have hs : ∀ x ∈ W, D' x = {pick (D' x)} := by
      intro x hx
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (le_antisymm (hall x hx) (hne x hx).card_pos)
      rw [hb, pick_singleton]
    apply hun (fun x => pick (D' x))
    refine ⟨fun x hx => hsub x (pick_mem (hne x hx)), fun x hx y hy hxy _ e => ?_⟩
    have := hcl x hx y hy hxy _ (hs x hx)
    exact this (by rw [show pick (D' x) = pick (D' y) from e]; exact pick_mem (hne y hy))
  have hall' : ∃ x ∈ W, 1 < (D' x).card := by
    by_contra hh
    exact hall (fun x hx => Nat.le_of_not_lt (fun h => hh ⟨x, hx, h⟩))
  obtain ⟨x, hx, hx2⟩ := hall'
  have hx2' : (D' x).card = 2 := le_antisymm (hD'2 x hx) hx2
  choose σ Cc hσsub hσcard hσcl hσtr using
    fun c : Fin 3 => closure (G := G) W (Function.update D' x {c})
  have hupd : ∀ c, sz W (Function.update D' x {c}) + 1 = sz W D' := by
    intro c
    have := sz_update (D := D') hx {c}
    rw [Finset.card_singleton, hx2'] at this
    omega
  by_cases hgood : ∃ c ∈ D' x, ∀ y ∈ W, (σ c y).Nonempty
  · obtain ⟨c, hc, hσne⟩ := hgood
    have hσD : ∀ y, σ c y ⊆ D' y := fun y => (hσsub c y).trans (update_sub hc y)
    have hlt : sz W (σ c) < m := by
      have := hσcard c; have := hupd c; omega
    obtain ⟨C1, hC1, hC1c⟩ := ih (sz W (σ c)) hlt (σ c) rfl
      (fun y hy => (Finset.card_le_card (hσD y)).trans (hD'2 y hy))
      (fun χ hχ => hun χ (hχ.dom (fun y hy => hsub y (hσD y (hχ.1 y hy)))))
    refine ⟨C0 ∪ C1, ?_, fun χ hχ => ?_⟩
    · have := Finset.card_union_le C0 C1
      have := hσcard c
      have := hupd c
      omega
    · obtain ⟨χ', hχ'⟩ := autarky hσD hD'2 hσne (hσcl c) (tr C1 χ hχ)
      exact hC1c χ' hχ'
  · have hgood' : ∀ c ∈ D' x, ∃ y ∈ W, ¬ (σ c y).Nonempty := by
      intro c hc
      by_contra hh
      exact hgood ⟨c, hc, fun y hy => by
        by_contra h3
        exact hh ⟨y, hy, h3⟩⟩
    refine ⟨C0 ∪ (D' x).biUnion Cc, ?_, fun χ hχ => ?_⟩
    · have h1 := Finset.card_union_le C0 ((D' x).biUnion Cc)
      have h2 : ((D' x).biUnion Cc).card ≤ 2 * sz W D' := by
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ c ∈ D' x, (Cc c).card ≤ ∑ _c ∈ D' x, sz W D' :=
              Finset.sum_le_sum (fun c _ => by have := hσcard c; have := hupd c; omega)
          _ = 2 * sz W D' := by rw [Finset.sum_const, hx2', smul_eq_mul]
      omega
    · have hχ' := tr _ χ hχ
      have hc : χ x ∈ D' x := hχ'.1 x hx
      obtain ⟨y, hy, hy0⟩ := hgood' (χ x) hc
      apply hy0
      refine ⟨χ y, hσtr (χ x) χ ⟨fun z hz => ?_, fun u hu v hv huv he =>
        hχ'.2 u hu v hv huv (Finset.mem_biUnion.mpr ⟨χ x, hc, he⟩)⟩ y hy⟩
      rw [Function.update_apply]
      split_ifs with h
      · subst h; exact Finset.mem_singleton_self _
      · exact hχ'.1 z hz

/-! ### Pair lemma -/

open Classical in
/-- The colouring built in the last case of the pair lemma. -/
noncomputable def mkCol (U : Finset V) (df : V → Fin 3) (σ : V → V → Finset (Fin 3))
    (τ : V → Fin 3) (x : V) : Fin 3 :=
  if x ∈ U then df x else
    if h : ∃ v ∈ U, (σ v x).card = 1 then pick (σ h.choose x) else τ x

theorem pair [Fintype V] [DecidableEq V] (D : V → Finset (Fin 3))
    (hne : ∀ x, (D x).Nonempty) (hun : ∀ χ, ¬ Col G univ D univ χ) (df : V → Fin 3)
    (U W : Finset V) (hU : U.Nonempty) (hW : ∀ x, x ∈ W ↔ x ∉ U)
    (hW2 : ∀ x ∈ W, (D x).card ≤ 2) (hU3 : ∀ v ∈ U, D v = univ)
    (τ : V → Fin 3) (hτ : Col G W D univ τ) :
    ∃ v ∈ U, ∃ v' ∈ U, ∃ P : Finset (Sym2 V), P.card ≤ 2 * sz univ D + 1 ∧
      ∀ χ, Col G univ D P χ → χ v = df v → χ v' = df v' → False := by
  choose σ Cv hσsub hσcard hσcl hσtr using
    fun v => closure (G := G) (insert v W) (Function.update D v {df v})
  have hCv : ∀ v, (Cv v).card ≤ sz univ D := fun v => by
    have h1 := hσcard v
    have h2 : sz (insert v W) (Function.update D v {df v}) ≤ sz univ D :=
      sz_mono (Finset.subset_univ _) (fun x _ => update_card_le hne v (df v) x)
    omega
  have tr : ∀ v P χ, Cv v ⊆ P → Col G univ D P χ → χ v = df v →
      ∀ x ∈ insert v W, χ x ∈ σ v x := by
    intro v P χ hP h hv
    refine hσtr v χ ⟨fun x _ => ?_, fun x _ y _ hxy he =>
      h.2 x (Finset.mem_univ _) y (Finset.mem_univ _) hxy (hP he)⟩
    rw [Function.update_apply]
    by_cases hx : x = v
    · subst hx; simp only [↓reduceIte]; rw [hv]; exact Finset.mem_singleton_self _
    · simp only [hx, ↓reduceIte]; exact h.1 x (Finset.mem_univ _)
  by_cases c1 : ∃ v ∈ U, ∃ x ∈ insert v W, σ v x = ∅
  · obtain ⟨v, hv, x, hx, h0⟩ := c1
    refine ⟨v, hv, v, hv, Cv v, by have := hCv v; omega, fun χ h hχv _ => ?_⟩
    have := tr v (Cv v) χ subset_rfl h hχv x hx
    rw [h0] at this
    simp at this
  by_cases c2 : ∃ v ∈ U, ∃ v' ∈ U, v' ≠ v ∧ ∃ x ∈ insert v W, G.Adj x v' ∧ σ v x = {df v'}
  · obtain ⟨v, hv, v', hv', -, x, hx, hadj, hσx⟩ := c2
    refine ⟨v, hv, v', hv', insert s(x, v') (Cv v), ?_, fun χ h hχv hχv' => ?_⟩
    · have := hCv v; have := Finset.card_insert_le s(x, v') (Cv v); omega
    · have := tr v _ χ (Finset.subset_insert _ _) h hχv x hx
      rw [hσx, Finset.mem_singleton] at this
      exact h.2 x (Finset.mem_univ _) v' (Finset.mem_univ _) hadj (Finset.mem_insert_self _ _)
        (this.trans hχv'.symm)
  by_cases c3 : ∃ v ∈ U, ∃ v' ∈ U, ∃ x ∈ W, Disjoint (σ v x) (σ v' x)
  · obtain ⟨v, hv, v', hv', x, hx, hdis⟩ := c3
    refine ⟨v, hv, v', hv', Cv v ∪ Cv v', ?_, fun χ h hχv hχv' => ?_⟩
    · have := hCv v; have := hCv v'; have := Finset.card_union_le (Cv v) (Cv v'); omega
    · have h1 := tr v _ χ Finset.subset_union_left h hχv x (Finset.mem_insert_of_mem hx)
      have h2 := tr v' _ χ Finset.subset_union_right h hχv' x (Finset.mem_insert_of_mem hx)
      exact Finset.disjoint_left.mp hdis h1 h2
  exfalso
  obtain ⟨v0, hv0⟩ := hU
  have hσne : ∀ v ∈ U, ∀ x ∈ insert v W, (σ v x).Nonempty := fun v hv x hx =>
    Finset.nonempty_of_ne_empty (fun h0 => c1 ⟨v, hv, x, hx, h0⟩)
  have hσv : ∀ v ∈ U, σ v v = {df v} := by
    intro v hv
    have h1 : σ v v ⊆ {df v} := by
      have := hσsub v v
      rw [Function.update_apply] at this
      simpa using this
    rcases Finset.subset_singleton_iff.mp h1 with h | h
    · exact absurd h (hσne v hv v (Finset.mem_insert_self _ _)).ne_empty
    · exact h
  have hσW : ∀ v ∈ U, ∀ x ∈ W, σ v x ⊆ D x := fun v hv x hx => by
    have hxv : x ≠ v := fun e => (hW x).mp hx (e ▸ hv)
    have := hσsub v x
    rw [Function.update_apply] at this
    simpa [hxv] using this
  have hχU : ∀ x ∈ U, mkCol U df σ τ x = df x := fun x hx => by
    unfold mkCol; simp only [hx, ↓reduceIte]
  have hχ1 : ∀ x, x ∉ U → ∀ h : ∃ v ∈ U, (σ v x).card = 1,
      mkCol U df σ τ x = pick (σ h.choose x) := fun x hx h => by
    unfold mkCol; simp only [hx, h, ↓reduceIte, ↓reduceDIte]
  have hχ2 : ∀ x, x ∉ U → (¬ ∃ v ∈ U, (σ v x).card = 1) → mkCol U df σ τ x = τ x :=
    fun x hx h => by unfold mkCol; simp only [hx, h, ↓reduceIte, ↓reduceDIte]
  have hsing : ∀ x, x ∉ U → ∀ h : ∃ v ∈ U, (σ v x).card = 1,
      σ h.choose x = {mkCol U df σ τ x} := fun x hx h => by
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h.choose_spec.2
    rw [hχ1 x hx h, hb, pick_singleton]
  have hA : ∀ x ∈ W, ∀ v ∈ U, mkCol U df σ τ x ∈ σ v x := by
    intro x hx v hv
    have hxU : x ∉ U := (hW x).mp hx
    by_cases h : ∃ v ∈ U, (σ v x).card = 1
    · have hb := hsing x hxU h
      obtain ⟨c, hc1, hc2⟩ := Finset.not_disjoint_iff.mp
        (fun hd => c3 ⟨v, hv, h.choose, h.choose_spec.1, x, hx, hd⟩)
      rw [hb, Finset.mem_singleton] at hc2
      rw [← hc2]; exact hc1
    · rw [hχ2 x hxU h]
      have hne' := hσne v hv x (Finset.mem_insert_of_mem hx)
      have heq : σ v x = D x := by
        by_contra hneq
        obtain ⟨b, hb⟩ := card_le_two_sub (hσW v hv x hx) (hW2 x hx) hne' hneq
        exact h ⟨v, hv, by rw [hb, Finset.card_singleton]⟩
      rw [heq]; exact hτ.1 x hx
  apply hun (mkCol U df σ τ)
  refine ⟨fun x _ => ?_, fun x _ y _ hxy _ => ?_⟩
  · by_cases hx : x ∈ U
    · rw [hU3 x hx]; exact Finset.mem_univ _
    · exact hσW v0 hv0 x ((hW x).mpr hx) (hA x ((hW x).mpr hx) v0 hv0)
  · -- closedness of σ v at v: a vertex of W adjacent to v avoids df v
    have hUW : ∀ u ∈ U, ∀ w ∈ W, G.Adj u w → mkCol U df σ τ w ≠ df u := by
      intro u hu w hw huw e
      have := hσcl u u (Finset.mem_insert_self _ _) w (Finset.mem_insert_of_mem hw) huw (df u)
        (hσv u hu)
      exact this (by rw [← e]; exact hA w hw u hu)
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · rw [hχU x hx, hχU y hy]
      intro e
      exact c2 ⟨x, hx, y, hy, (G.ne_of_adj hxy).symm, x, Finset.mem_insert_self _ _, hxy,
        by rw [hσv x hx, e]⟩
    · rw [hχU x hx]
      exact fun e => hUW x hx y ((hW y).mpr hy) hxy e.symm
    · rw [hχU y hy]
      exact hUW y hy x ((hW x).mpr hx) hxy.symm
    · have hxW := (hW x).mpr hx
      have hyW := (hW y).mpr hy
      by_cases h : ∃ v ∈ U, (σ v x).card = 1
      · have hb := hsing x hx h
        intro e
        have := hσcl h.choose x (Finset.mem_insert_of_mem hxW) y (Finset.mem_insert_of_mem hyW)
          hxy _ hb
        exact this (by rw [e]; exact hA y hyW _ h.choose_spec.1)
      · by_cases h' : ∃ v ∈ U, (σ v y).card = 1
        · have hb := hsing y hy h'
          intro e
          have := hσcl h'.choose y (Finset.mem_insert_of_mem hyW) x (Finset.mem_insert_of_mem hxW)
            hxy.symm _ hb
          exact this (by rw [← e]; exact hA x hxW _ h'.choose_spec.1)
        · rw [hχ2 x hx h, hχ2 y hy h']
          exact hτ.2 x hxW y hyW hxy (Finset.mem_univ _)

/-! ### Counting colours in a neighbourhood -/

/-- Number of neighbours of `v` whose list contains `a`. -/
def cnt [Fintype V] [DecidableRel G.Adj] (D : V → Finset (Fin 3)) (v : V) (a : Fin 3) : ℕ :=
  ((G.neighborFinset v).filter (fun w => a ∈ D w)).card

lemma sum_cnt [Fintype V] [DecidableRel G.Adj] (D : V → Finset (Fin 3)) (v : V) :
    ∑ a, cnt (G := G) D v a = ∑ w ∈ G.neighborFinset v, (D w).card := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Finset.card_filter]
  congr 1
  ext a
  simp

lemma one_default [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {D : V → Finset (Fin 3)}
    (hcl : Closed G univ D) (hne : ∀ x, (D x).Nonempty) {v : V} (hv : D v = univ) {k : ℕ}
    (hdeg : 2 * k ≤ G.degree v) (a b : Fin 3) (ha : cnt (G := G) D v a < k)
    (hb : cnt (G := G) D v b < k) : a = b := by
  by_contra hab
  have hsum := sum_cnt (G := G) D v
  have hge : 2 * G.degree v ≤ ∑ w ∈ G.neighborFinset v, (D w).card := by
    rw [← G.card_neighborFinset_eq_degree, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun w hw => ?_)
    have hw' : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    by_contra h
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (le_antisymm (by omega) (hne w).card_pos)
    exact hcl w (Finset.mem_univ _) v (Finset.mem_univ _) hw'.symm c hc
      (by rw [hv]; exact Finset.mem_univ _)
  have hle : ∀ c, cnt (G := G) D v c ≤ G.degree v := fun c => by
    unfold cnt; rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_filter_le _ _
  have hb' : b ∈ (univ : Finset (Fin 3)).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩
  have e1 := Finset.add_sum_erase univ (fun c => cnt (G := G) D v c) (Finset.mem_univ a)
  have e2 := Finset.add_sum_erase ((univ : Finset (Fin 3)).erase a)
    (fun c => cnt (G := G) D v c) hb'
  have hc : (((univ : Finset (Fin 3)).erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have e3 : ∑ c ∈ ((univ : Finset (Fin 3)).erase a).erase b, cnt (G := G) D v c ≤
      (((univ : Finset (Fin 3)).erase a).erase b).card * G.degree v := by
    rw [← smul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ (fun c _ => hle c)
  rw [hc] at e3
  omega

/-! ### The bound function -/

/-- Size bound used in the main recursion. -/
def F (k s : ℕ) : ℕ := 8 * (s + 1) * 5 ^ (s / k)

lemma F_mono (k : ℕ) {s t : ℕ} (h : s ≤ t) : F k s ≤ F k t := by
  unfold F
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right h))

lemma F_step (k : ℕ) (hk : 1 ≤ k) (s s' c0 : ℕ) (h1 : c0 + s' ≤ s) :
    c0 + 7 * s' + 1 + 4 * (if k ≤ s' then F k (s' - k) else 0) ≤ F k s := by
  by_cases hks : k ≤ s'
  · simp only [hks, ↓reduceIte]
    obtain ⟨t, rfl⟩ : ∃ t, s = t + k := ⟨s - k, by omega⟩
    have hF : F k (s' - k) ≤ F k t := F_mono k (by omega)
    have hq : (t + k) / k = t / k + 1 := Nat.add_div_right t (by omega)
    unfold F at hF ⊢
    rw [hq, pow_succ]
    have hq1 : 1 ≤ 5 ^ (t / k) := Nat.one_le_pow _ _ (by norm_num)
    have h2 := Nat.mul_le_mul_left (t + k + 1) hq1
    nlinarith
  · simp only [hks, ↓reduceIte]
    unfold F
    have hq1 : 1 ≤ 5 ^ (s / k) := Nat.one_le_pow _ _ (by norm_num)
    have h2 := Nat.mul_le_mul_left (s + 1) hq1
    nlinarith

open Classical in
/-- A non-hard colour at `v`, if there is one. -/
noncomputable def dflt [Fintype V] [DecidableRel G.Adj] (D : V → Finset (Fin 3)) (k : ℕ) (v : V) :
    Fin 3 :=
  if h : ∃ a, cnt (G := G) D v a < k then h.choose else 0

lemma dflt_spec [Fintype V] [DecidableRel G.Adj] (D : V → Finset (Fin 3)) (k : ℕ) (v : V)
    (h : ∃ a, cnt (G := G) D v a < k) : cnt (G := G) D v (dflt (G := G) D k v) < k := by
  unfold dflt
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- Lemma 5: the main recursion. -/
theorem main [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, 2 * k ≤ G.degree v) (m : ℕ) :
    ∀ D : V → Finset (Fin 3), sz univ D = m → (∀ χ, ¬ Col G univ D univ χ) →
    ∃ C : Finset (Sym2 V), C.card ≤ F k m ∧ ∀ χ, ¬ Col G univ D C χ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro D hm hun
  obtain ⟨D', C0, hsub, hcard, hcl, htr⟩ := closure (G := G) univ D
  have hun' : ∀ χ, ¬ Col G univ D' univ χ := fun χ h =>
    hun χ (h.dom (fun x hx => hsub x (h.1 x hx)))
  suffices H : ∃ C : Finset (Sym2 V), C.card ≤ 7 * sz univ D' + 1 +
      4 * (if k ≤ sz univ D' then F k (sz univ D' - k) else 0) ∧ ∀ χ, ¬ Col G univ D' C χ by
    obtain ⟨C, hC, hCc⟩ := H
    refine ⟨C0 ∪ C, ?_, fun χ hχ => hCc χ ⟨htr χ (hχ.mono subset_rfl Finset.subset_union_left),
      fun x hx y hy hxy he => hχ.2 x hx y hy hxy (Finset.mem_union_right _ he)⟩⟩
    have h1 := Finset.card_union_le C0 C
    have h2 := F_step k hk m (sz univ D') C0.card (by omega)
    omega
  obtain ⟨s', hs'⟩ : ∃ s', s' = sz univ D' := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (if k ≤ s' then F k (s' - k) else 0) := ⟨_, rfl⟩
  rw [← hs', ← hX]
  by_cases hemp : ∃ x, D' x = ∅
  · obtain ⟨x, hx⟩ := hemp
    refine ⟨∅, by simp, fun χ h => ?_⟩
    have := h.1 x (Finset.mem_univ _)
    rw [hx] at this
    simp at this
  have hne : ∀ x, (D' x).Nonempty := fun x =>
    Finset.nonempty_of_ne_empty (fun h0 => hemp ⟨x, h0⟩)
  have child : ∀ v a, ∃ Ca : Finset (Sym2 V),
      (a ∈ D' v ∧ k ≤ cnt (G := G) D' v a → Ca.card ≤ s' + X) ∧
      (a ∈ D' v ∧ k ≤ cnt (G := G) D' v a → ∀ χ, Col G univ D' Ca χ → χ v ≠ a) := by
    intro v a
    by_cases ha : a ∈ D' v ∧ k ≤ cnt (G := G) D' v a
    swap
    · exact ⟨∅, fun h => absurd h ha, fun h => absurd h ha⟩
    obtain ⟨hav, hka⟩ := ha
    obtain ⟨σ, Cc, hσsub, hσcard, hσcl, hσtr⟩ :=
      closure (G := G) univ (Function.update D' v {a})
    have hσD : ∀ x, σ x ⊆ D' x := fun x => (hσsub x).trans (update_sub hav x)
    have hupd_le : sz univ (Function.update D' v {a}) ≤ s' := by
      rw [hs']; exact sz_mono subset_rfl (fun x _ => update_card_le hne v a x)
    have hσtr' : ∀ S χ, Col G univ D' (Cc ∪ S) χ → χ v = a → Col G univ σ S χ := by
      intro S χ h hva
      refine ⟨hσtr χ ⟨fun x _ => ?_, fun x hx y hy hxy he =>
        h.2 x hx y hy hxy (Finset.mem_union_left _ he)⟩, fun x hx y hy hxy he =>
        h.2 x hx y hy hxy (Finset.mem_union_right _ he)⟩
      rw [Function.update_apply]
      by_cases hx : x = v
      · subst hx; simp only [↓reduceIte]; rw [hva]; exact Finset.mem_singleton_self _
      · simp only [hx, ↓reduceIte]; exact h.1 x (Finset.mem_univ _)
    by_cases hσe : ∃ x, σ x = ∅
    · obtain ⟨x, hx⟩ := hσe
      refine ⟨Cc, fun _ => by omega, fun _ χ h hva => ?_⟩
      have := (hσtr' ∅ χ (h.mono subset_rfl (by simp)) hva).1 x (Finset.mem_univ _)
      rw [hx] at this
      simp at this
    have hσne : ∀ x, (σ x).Nonempty := fun x =>
      Finset.nonempty_of_ne_empty (fun h0 => hσe ⟨x, h0⟩)
    have hσv : σ v = {a} := by
      have h1 : σ v ⊆ {a} := by
        have := hσsub v
        rw [Function.update_apply] at this
        simpa using this
      rcases Finset.subset_singleton_iff.mp h1 with h | h
      · exact absurd h (hσne v).ne_empty
      · exact h
    have hdrop : sz univ σ + cnt (G := G) D' v a ≤ s' := by
      have hcnt : cnt (G := G) D' v a = ∑ w, (if w ∈ (G.neighborFinset v).filter
          (fun w => a ∈ D' w) then 1 else 0) := by
        unfold cnt
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hcnt, hs']
      unfold sz
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun w _ => ?_)
      by_cases hw : w ∈ (G.neighborFinset v).filter (fun w => a ∈ D' w)
      · simp only [hw, ↓reduceIte]
        rw [Finset.mem_filter, G.mem_neighborFinset] at hw
        have hna : a ∉ σ w := hσcl v (Finset.mem_univ _) w (Finset.mem_univ _) hw.1 a hσv
        have : (σ w).card < (D' w).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hσD w, fun e => hna (by rw [e]; exact hw.2)⟩)
        omega
      · simp only [hw, ↓reduceIte]
        have := Finset.card_le_card (hσD w)
        omega
    have hsm : s' ≤ m := by omega
    obtain ⟨C1, hC1, hC1c⟩ := ih (sz univ σ) (by omega) σ rfl
      (fun χ h => hun' χ (h.dom (fun x _ => hσD x (h.1 x (Finset.mem_univ _)))))
    refine ⟨Cc ∪ C1, fun _ => ?_, fun _ χ h hva => hC1c χ (hσtr' C1 χ h hva)⟩
    have h1 := Finset.card_union_le Cc C1
    have h3 := F_mono k (show sz univ σ ≤ s' - k by omega)
    have hks : k ≤ s' := by omega
    rw [hX]
    simp only [hks, ↓reduceIte]
    omega
  choose Ca hCa1 hCa2 using child
  by_cases hI : ∀ v, (D' v).card ≤ 2
  · obtain ⟨C, hC, hCc⟩ := caseA (G := G) univ s' D' hs'.symm (fun x _ => hI x) hun'
    exact ⟨C, by omega, hCc⟩
  have hcard3 : ∀ v, (D' v).card ≤ 3 := fun v => by
    have := Finset.card_le_univ (D' v); simpa using this
  have huniv : ∀ v, (D' v).card = 3 → D' v = univ := fun v h =>
    Finset.eq_univ_of_card _ (by simpa using h)
  have hbu : ∀ v (A : Finset (Fin 3)), (∀ a ∈ A, a ∈ D' v ∧ k ≤ cnt (G := G) D' v a) →
      (A.biUnion (Ca v)).card ≤ A.card * (s' + X) := by
    intro v A hA
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ a ∈ A, (Ca v a).card ≤ ∑ _a ∈ A, (s' + X) :=
          Finset.sum_le_sum (fun a ha => hCa1 v a (hA a ha))
      _ = A.card * (s' + X) := by rw [Finset.sum_const, smul_eq_mul]
  by_cases hII : ∃ v, (D' v).card = 3 ∧ ∀ a, k ≤ cnt (G := G) D' v a
  · obtain ⟨v, hv3, hva⟩ := hII
    have hvu := huniv v hv3
    have hgd : ∀ a ∈ (univ : Finset (Fin 3)), a ∈ D' v ∧ k ≤ cnt (G := G) D' v a :=
      fun a _ => ⟨by rw [hvu]; exact Finset.mem_univ _, hva a⟩
    refine ⟨univ.biUnion (Ca v), ?_, fun χ h => ?_⟩
    · have := hbu v univ hgd
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    · exact hCa2 v (χ v) (hgd _ (Finset.mem_univ _)) χ
        (h.mono subset_rfl (Finset.subset_biUnion_of_mem (Ca v) (Finset.mem_univ _))) rfl
  have hdf : ∀ v, (D' v).card = 3 → ∃ a, cnt (G := G) D' v a < k := by
    intro v hv
    by_contra hh
    exact hII ⟨v, hv, fun a => Nat.le_of_not_lt (fun h => hh ⟨a, h⟩)⟩
  have hard : ∀ v, (D' v).card = 3 → ∀ a ∈ (univ : Finset (Fin 3)).erase (dflt (G := G) D' k v),
      a ∈ D' v ∧ k ≤ cnt (G := G) D' v a := by
    intro v hv a ha
    refine ⟨by rw [huniv v hv]; exact Finset.mem_univ _, Nat.le_of_not_lt (fun hlt => ?_)⟩
    exact (Finset.mem_erase.mp ha).1 (one_default hcl hne (huniv v hv) (hdeg v) a _ hlt
      (dflt_spec D' k v (hdf v hv)))
  have herase : ∀ c : Fin 3, ((univ : Finset (Fin 3)).erase c).card = 2 := fun c => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  let U : Finset V := univ.filter (fun v => (D' v).card = 3)
  let W : Finset V := univ.filter (fun v => (D' v).card ≠ 3)
  have hUm : ∀ v, v ∈ U ↔ (D' v).card = 3 := fun v => by simp [U]
  have hW : ∀ x, x ∈ W ↔ x ∉ U := fun x => by simp [U, W]
  have hW2 : ∀ x ∈ W, (D' x).card ≤ 2 := fun x hx => by
    have h1 : (D' x).card ≠ 3 := by simpa [W] using hx
    have := hcard3 x
    omega
  have hUne : U.Nonempty := by
    by_contra hh
    apply hI
    intro v
    by_contra hv
    exact hh ⟨v, (hUm v).mpr (by have := hcard3 v; omega)⟩
  by_cases hτ : ∃ τ, Col G W D' univ τ
  · obtain ⟨τ, hτ⟩ := hτ
    obtain ⟨v, hv, v', hv', P, hP, hPc⟩ := pair D' hne hun' (dflt (G := G) D' k) U W hUne hW hW2
      (fun v hv => huniv v ((hUm v).mp hv)) τ hτ
    have hv3 := (hUm v).mp hv
    have hv3' := (hUm v').mp hv'
    let B := ((univ : Finset (Fin 3)).erase (dflt (G := G) D' k v)).biUnion (Ca v)
    let B' := ((univ : Finset (Fin 3)).erase (dflt (G := G) D' k v')).biUnion (Ca v')
    refine ⟨P ∪ (B ∪ B'), ?_, fun χ h => ?_⟩
    · have e1 := hbu v _ (hard v hv3)
      have e2 := hbu v' _ (hard v' hv3')
      rw [herase] at e1 e2
      have e3 := Finset.card_union_le P (B ∪ B')
      have e4 := Finset.card_union_le B B'
      have e5 : B.card ≤ 2 * (s' + X) := e1
      have e6 : B'.card ≤ 2 * (s' + X) := e2
      rw [← hs'] at hP
      omega
    · by_cases e1 : χ v = dflt (G := G) D' k v
      · by_cases e2 : χ v' = dflt (G := G) D' k v'
        · exact hPc χ (h.mono subset_rfl Finset.subset_union_left) e1 e2
        · have hm : χ v' ∈ (univ : Finset (Fin 3)).erase (dflt (G := G) D' k v') :=
            Finset.mem_erase.mpr ⟨e2, Finset.mem_univ _⟩
          exact hCa2 v' (χ v') (hard v' hv3' _ hm) χ (h.mono subset_rfl (fun e he =>
            Finset.mem_union_right _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨χ v', hm, he⟩)))) rfl
      · have hm : χ v ∈ (univ : Finset (Fin 3)).erase (dflt (G := G) D' k v) :=
          Finset.mem_erase.mpr ⟨e1, Finset.mem_univ _⟩
        exact hCa2 v (χ v) (hard v hv3 _ hm) χ (h.mono subset_rfl (fun e he =>
          Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨χ v, hm, he⟩)))) rfl
  · obtain ⟨C, hC, hCc⟩ := caseA (G := G) W (sz W D') D' rfl hW2 (fun χ h => hτ ⟨χ, h⟩)
    have : sz W D' ≤ s' := by
      rw [hs']; exact sz_mono (Finset.subset_univ _) (fun x _ => le_rfl)
    exact ⟨C, by omega, fun χ h => hCc χ (h.mono (Finset.subset_univ _) subset_rfl)⟩

/-- Every non-3-colourable, 3-edge-critical graph with `δ ≥ 2k` has at most `F k (3|V|)` edges. -/
theorem edges_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn3 : ¬ G.Colorable 3) (hcol : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Colorable 3)
    (k : ℕ) (hk : 1 ≤ k) (hdeg : ∀ v, 2 * k ≤ G.degree v) :
    G.edgeFinset.card ≤ F k (3 * Fintype.card V) := by
  obtain ⟨C, hC, hCc⟩ := main (G := G) k hk hdeg _ (fun _ => univ) rfl
    (fun χ h => hn3 ⟨Coloring.mk χ (fun {v w} hvw =>
      h.2 v (Finset.mem_univ _) w (Finset.mem_univ _) hvw (Finset.mem_univ _))⟩)
  have hsz : sz univ (fun _ : V => (univ : Finset (Fin 3))) = 3 * Fintype.card V := by
    simp [sz, mul_comm]
  have hsub : G.edgeFinset ⊆ C := by
    intro e he
    by_contra heC
    rw [SimpleGraph.mem_edgeFinset] at he
    obtain ⟨col⟩ := hcol e he
    apply hCc col
    refine ⟨fun x _ => Finset.mem_univ _, fun x _ y _ hxy hxyC => col.valid ?_⟩
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hxy, fun h => heC (by rw [Set.mem_singleton_iff] at h; rw [← h]; exact hxyC)⟩
  calc G.edgeFinset.card ≤ C.card := Finset.card_le_card hsub
    _ ≤ _ := by rw [← hsz]; exact hC

end BRSol1032

open Boundless.Problems.FC.Erdos1032 in
theorem BR.solution : ¬ Boundless.Problems.FC.Erdos1032.Goal := by
  classical
  rintro ⟨c, hc, hfreq⟩
  obtain ⟨K, hK⟩ := Archimedean.arch (12 : ℝ) hc
  obtain ⟨N, hN⟩ := Archimedean.arch ((5 : ℝ) + 64 * 5 ^ K) hc
  rw [nsmul_eq_mul] at hK hN
  obtain ⟨n, hnN, G, hG, hdeg⟩ := hfreq.forall_exists_of_atTop N
  have hχ : G.chromaticNumber = ((4 : ℕ) : ℕ∞) := hG.1.1
  have hn3 : ¬ G.Colorable 3 := by
    intro h
    have h1 := h.chromaticNumber_le
    rw [hχ] at h1
    have := (Nat.cast_le (α := ℕ∞)).mp h1
    omega
  have hcol : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Colorable 3 := by
    intro e he
    have h := hG.2 e he
    unfold IsCriticalEdge IsCriticalEdges at h
    rw [hχ] at h
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
    generalize (G.deleteEdges {e}).chromaticNumber = x at h ⊢
    induction x using ENat.recTopCoe with
    | top => exact absurd h (not_lt.mpr le_top)
    | coe m =>
      have := (Nat.cast_lt (α := ℕ∞)).mp h
      exact Nat.cast_le.mpr (by omega)
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hnN
  have hpow : (0 : ℝ) ≤ 64 * 5 ^ K := by positivity
  have hcn : (5 : ℝ) + 64 * 5 ^ K ≤ c * n := by nlinarith
  have hδ5 : (5 : ℝ) + 64 * 5 ^ K ≤ G.minDegree := le_trans hcn hdeg
  have hδge : 5 ≤ G.minDegree := by
    have : (5 : ℝ) ≤ G.minDegree := by linarith
    exact_mod_cast this
  have hk : 1 ≤ G.minDegree / 2 := by omega
  have hdegv : ∀ v, 2 * (G.minDegree / 2) ≤ G.degree v := fun v => by
    have := G.minDegree_le_degree v
    omega
  have hE := BRSol1032.edges_bound G hn3 hcol (G.minDegree / 2) hk hdegv
  rw [Fintype.card_fin] at hE
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hnδ : n * G.minDegree ≤ ∑ v, G.degree v := by
    have : ∑ _v : Fin n, G.minDegree ≤ ∑ v, G.degree v :=
      Finset.sum_le_sum (fun v _ => G.minDegree_le_degree v)
    simpa using this
  have h3 : 3 * n ≤ (G.minDegree / 2) * K := by
    have h2k : G.minDegree ≤ 2 * (G.minDegree / 2) + 1 := by omega
    have h2kR : (G.minDegree : ℝ) ≤ 2 * ((G.minDegree / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2k
    have h4k : c * n ≤ 4 * ((G.minDegree / 2 : ℕ) : ℝ) := by linarith
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e1 := mul_le_mul_of_nonneg_right h4k hK0
    have e2 := mul_le_mul_of_nonneg_left hK hn0
    have : ((3 * n : ℕ) : ℝ) ≤ (((G.minDegree / 2) * K : ℕ) : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  have hq : 3 * n / (G.minDegree / 2) ≤ K := Nat.div_le_of_le_mul h3
  have hF : BRSol1032.F (G.minDegree / 2) (3 * n) ≤ 8 * (3 * n + 1) * 5 ^ K := by
    unfold BRSol1032.F
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hNn
    have : (N : ℝ) ≤ 0 := by simpa using hNn
    nlinarith
  have hmul := Nat.mul_le_mul_right (5 ^ K) (show 16 * (3 * n + 1) ≤ 64 * n by omega)
  have hfin : n * G.minDegree ≤ n * (64 * 5 ^ K) := by nlinarith
  have hδle : G.minDegree ≤ 64 * 5 ^ K := Nat.le_of_mul_le_mul_left hfin (by omega)
  have : (G.minDegree : ℝ) ≤ 64 * 5 ^ K := by exact_mod_cast hδle
  linarith
