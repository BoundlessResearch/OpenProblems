import Boundless.Problems.Curated.DoesVanBenthemSPreservationTheoremForSurjec
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# CS-F-LOG-0157: van Benthem's preservation theorem for surjective bounded morphisms
fails over finite frames

Witness: `phiGL`, the conjunction of transitivity and irreflexivity.

* Preservation (`preserved`). Transitivity transfers along back and forth. For
  irreflexivity, a reflexive point of the image would give a nonempty fibre in which every
  point has a successor; in a finite transitive irreflexive frame this is impossible, since
  the number of successors strictly decreases along an edge.
* Non-definability (`not_equiv`). Let `k` be the quantifier rank of a p-sentence `ψ` and
  `n = k + 1`. `TF n` is the complete `n`-ary tree of height `n` under the strict prefix
  order, a model of `phiGL`. `GF n` is `{0, ..., n}` where `i` sees `j` iff `j < i` or
  `i = n`; the top `n` carries a loop, so `GF n` is not a model. The generic lemma
  `transfer` shows that p-formulas of rank at most `j` transfer from one frame to another
  along any family of positions with the atomic, forth, back and bounded-back properties
  (`GameProps`). Duplicator's positions (`Good`) are lists of pairs lying on the graph of
  one global homomorphism `g` from the tree to `GF n` satisfying the invariant `J`.
  Existential moves are answered by `g` itself; universal and bounded universal moves are
  answered by redefining `g` on the subtree below a fresh child (`extend`).
-/

open Boundless.Problems.Curated.BoundedMorphismPreservationFailsFinite

namespace BR.Log0157

/-! ## Part 1: the witness sentence and its preservation -/

/-- transitive and irreflexive -/
def phiGL : FO :=
  .and (.all 0 (.all 1 (.all 2 (.not (.and (.and (.rel 0 1) (.rel 1 2)) (.not (.rel 0 2)))))))
       (.all 0 (.not (.rel 0 0)))

theorem phiGL_freeVars : phiGL.freeVars = [] := by decide

theorem phiGL_eval (F : Frame) (env : ℕ → Fin F.size) :
    phiGL.eval F env ↔
      (∀ a b c, F.rel a b = true → F.rel b c = true → F.rel a c = true) ∧
      (∀ a, ¬ F.rel a a = true) := by
  simp [phiGL, FO.eval, update]

theorem phiGL_holds (F : Frame) :
    phiGL.Holds F ↔
      (∀ a b c, F.rel a b = true → F.rel b c = true → F.rel a c = true) ∧
      (∀ a, ¬ F.rel a a = true) := by
  constructor
  · intro h
    exact (phiGL_eval F _).1 (h (fun _ => ⟨0, F.size_pos⟩))
  · intro h env
    exact (phiGL_eval F env).2 h

theorem preserved : PreservedFin phiGL := by
  intro F G ⟨f, hsurj, hforth, hback⟩ hF
  rw [phiGL_holds] at hF ⊢
  obtain ⟨htr, hirr⟩ := hF
  refine ⟨?_, ?_⟩
  · intro u v w huv hvw
    obtain ⟨x, rfl⟩ := hsurj u
    obtain ⟨y, rfl, hxy⟩ := hback x v huv
    obtain ⟨z, rfl, hyz⟩ := hback y w hvw
    exact hforth x z (htr x y z hxy hyz)
  · intro u huu
    -- every point of the fibre over `u` has a successor in the fibre; impossible
    have key : ∀ m : ℕ, ∀ x : Fin F.size,
        (Finset.univ.filter (fun z => F.rel x z = true)).card < m → f x ≠ u := by
      intro m
      induction m with
      | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
      | succ m ih =>
        intro x hx hfx
        obtain ⟨x', hx', hxx'⟩ := hback x u (by rw [hfx]; exact huu)
        have hsub : Finset.univ.filter (fun z => F.rel x' z = true) ⊂
            Finset.univ.filter (fun z => F.rel x z = true) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨x', by simp [hxx'], by simp [hirr x']⟩
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact htr x x' z hxx' hz
        have := Finset.card_lt_card hsub
        exact ih x' (by omega) hx'
    obtain ⟨x, hx⟩ := hsurj u
    exact key _ x (Nat.lt_succ_self _) hx

/-! ## Part 2: the generic transfer lemma for p-formulas -/

/-- quantifier rank of a p-formula -/
def rank : PF → ℕ
  | .bot | .top | .eq _ _ | .rel _ _ => 0
  | .and φ ψ | .or φ ψ => max (rank φ) (rank ψ)
  | .ex _ φ | .all _ φ | .bddAll _ _ _ φ => rank φ + 1

/-- Properties of a family of positions sufficient for transfer of p-formulas from `F1` to `F2`. -/
structure GameProps (F1 F2 : Frame) (Good : ℕ → List (Fin F1.size × Fin F2.size) → Prop) :
    Prop where
  eq : ∀ j P p q, Good j P → p ∈ P → q ∈ P → p.1 = q.1 → p.2 = q.2
  rel : ∀ j P p q, Good j P → p ∈ P → q ∈ P → F1.rel p.1 q.1 = true → F2.rel p.2 q.2 = true
  forth : ∀ j P a, Good (j + 1) P → ∃ b, Good j ((a, b) :: P)
  back : ∀ j P b, Good (j + 1) P → ∃ a, Good j ((a, b) :: P)
  bback : ∀ j P p b, Good (j + 1) P → p ∈ P → F2.rel p.2 b = true →
    ∃ a, F1.rel p.1 a = true ∧ Good j ((a, b) :: P)

theorem update_self {α : Type} (env : ℕ → α) (x : ℕ) (v : α) : update env x v x = v := by
  simp [update]

theorem update_ne {α : Type} (env : ℕ → α) (x z : ℕ) (v : α) (h : z ≠ x) :
    update env x v z = env z := by
  simp [update, h]

theorem fv_step {F1 F2 : Frame} (P : List (Fin F1.size × Fin F2.size))
    (e1 : ℕ → Fin F1.size) (e2 : ℕ → Fin F2.size) (x : ℕ) (w : Fin F1.size) (b : Fin F2.size)
    (L : List ℕ) (hfv : ∀ v ∈ L.filter (fun z => z != x), (e1 v, e2 v) ∈ P) :
    ∀ v ∈ L, (update e1 x w v, update e2 x b v) ∈ (w, b) :: P := by
  intro v hv
  by_cases hvx : v = x
  · subst hvx
    simp [update_self]
  · rw [update_ne _ _ _ _ hvx, update_ne _ _ _ _ hvx]
    exact List.mem_cons_of_mem _ (hfv v (by simp [hv, hvx]))

theorem transfer {F1 F2 : Frame} {Good : ℕ → List (Fin F1.size × Fin F2.size) → Prop}
    (hG : GameProps F1 F2 Good) (ψ : PF) :
    ∀ (j : ℕ) (P : List (Fin F1.size × Fin F2.size)) (e1 : ℕ → Fin F1.size)
      (e2 : ℕ → Fin F2.size), rank ψ ≤ j → Good j P →
      (∀ v ∈ ψ.freeVars, (e1 v, e2 v) ∈ P) → ψ.eval F1 e1 → ψ.eval F2 e2 := by
  induction ψ with
  | bot => intro _ _ _ _ _ _ _ h; exact h.elim
  | top => intro _ _ _ _ _ _ _ _; trivial
  | eq x y =>
    intro j P e1 e2 _ hP hfv h
    exact hG.eq j P (e1 x, e2 x) (e1 y, e2 y) hP (hfv x (by simp [PF.freeVars]))
      (hfv y (by simp [PF.freeVars])) h
  | rel x y =>
    intro j P e1 e2 _ hP hfv h
    exact hG.rel j P (e1 x, e2 x) (e1 y, e2 y) hP (hfv x (by simp [PF.freeVars]))
      (hfv y (by simp [PF.freeVars])) h
  | and φ ψ ih1 ih2 =>
    intro j P e1 e2 hr hP hfv h
    simp only [rank, max_le_iff] at hr
    exact ⟨ih1 j P e1 e2 hr.1 hP (fun v hv => hfv v (by simp [PF.freeVars, hv])) h.1,
      ih2 j P e1 e2 hr.2 hP (fun v hv => hfv v (by simp [PF.freeVars, hv])) h.2⟩
  | or φ ψ ih1 ih2 =>
    intro j P e1 e2 hr hP hfv h
    simp only [rank, max_le_iff] at hr
    rcases h with h | h
    · exact Or.inl (ih1 j P e1 e2 hr.1 hP (fun v hv => hfv v (by simp [PF.freeVars, hv])) h)
    · exact Or.inr (ih2 j P e1 e2 hr.2 hP (fun v hv => hfv v (by simp [PF.freeVars, hv])) h)
  | ex x φ ih =>
    intro j P e1 e2 hr hP hfv h
    simp only [rank] at hr
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨w, hw⟩ := h
    obtain ⟨b, hb⟩ := hG.forth j' P w hP
    exact ⟨b, ih j' _ _ _ (by omega) hb (fv_step P e1 e2 x w b _ hfv) hw⟩
  | all x φ ih =>
    intro j P e1 e2 hr hP hfv h
    simp only [rank] at hr
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    intro b
    obtain ⟨a, ha⟩ := hG.back j' P b hP
    exact ih j' _ _ _ (by omega) ha (fv_step P e1 e2 x a b _ hfv) (h a)
  | bddAll y x hne φ ih =>
    intro j P e1 e2 hr hP hfv h
    simp only [rank] at hr
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    intro b hb
    have hy : (e1 y, e2 y) ∈ P := hfv y (by simp [PF.freeVars])
    obtain ⟨a, ha, hgood⟩ := hG.bback j' P (e1 y, e2 y) b hP hy hb
    exact ih j' _ _ _ (by omega) hgood
      (fv_step P e1 e2 x a b _ (fun v hv => hfv v (by simp [PF.freeVars, hv]))) (h a ha)

/-! ## Part 3: the tree frame and the looped chain -/

/-- nodes of the complete `n`-ary tree of height `n`: words of length at most `n` -/
abbrev Node (n : ℕ) := {l : List (Fin n) // l.length ≤ n}

instance (n : ℕ) : Finite (Node n) := (List.finite_length_le (Fin n) n).to_subtype

instance (n : ℕ) : Nonempty (Node n) := ⟨⟨[], by simp⟩⟩

/-- height of a node -/
def ht {n : ℕ} (x : Node n) : ℕ := n - x.1.length

/-- strict prefix order -/
def TR {n : ℕ} (x y : Node n) : Prop := x.1 <+: y.1 ∧ x.1.length < y.1.length

theorem ht_le {n : ℕ} (x : Node n) : ht x ≤ n := Nat.sub_le _ _

theorem TR_ht {n : ℕ} {x y : Node n} (h : TR x y) : ht y < ht x := by
  unfold ht; have := y.2; have := h.2; omega

theorem pre_ht {n : ℕ} {x y : Node n} (h : x.1 <+: y.1) : ht y ≤ ht x := by
  unfold ht; have := h.length_le; omega

noncomputable def eqv (n : ℕ) : Node n ≃ Fin (Nat.card (Node n)) := Finite.equivFin (Node n)

/-- the tree as a frame -/
noncomputable def TF (n : ℕ) : Frame where
  size := Nat.card (Node n)
  size_pos := Nat.card_pos
  rel i j := @decide (TR ((eqv n).symm i) ((eqv n).symm j)) (Classical.propDecidable _)

/-- the node coded by a point of the tree frame -/
noncomputable def ofT (n : ℕ) (i : Fin (TF n).size) : Node n := (eqv n).symm i

/-- the point of the tree frame coding a node -/
noncomputable def toT (n : ℕ) (a : Node n) : Fin (TF n).size := eqv n a

@[simp] theorem ofT_toT (n : ℕ) (a : Node n) : ofT n (toT n a) = a :=
  (eqv n).symm_apply_apply a

theorem TF_rel (n : ℕ) (i j : Fin (TF n).size) :
    (TF n).rel i j = true ↔ TR (ofT n i) (ofT n j) := by
  simp [TF, ofT]

/-- `{0, ..., n}` where `i` sees `j` iff `j < i` or `i = n`: a descending chain whose
top `n` sees every point, itself included -/
def GF (n : ℕ) : Frame where
  size := n + 1
  size_pos := Nat.succ_pos n
  rel i j := decide (j.val < i.val ∨ i.val = n)

theorem GF_rel (n : ℕ) (i j : Fin (GF n).size) :
    (GF n).rel i j = true ↔ (j.val < i.val ∨ i.val = n) := by
  simp [GF]

/-! ## Part 4: Duplicator's invariant -/

/-- `g` is a global homomorphism from the tree into the looped chain; the loop `n` is only
used at height at least `j`, and chain points are used at heights not above their value
and exactly whenever the height is below `j`. -/
structure J (n j : ℕ) (g : Node n → ℕ) : Prop where
  bound : ∀ x, g x ≤ n
  hom : ∀ x y, TR x y → g y < g x ∨ g x = n
  top : ∀ x, g x = n → j ≤ ht x
  chain : ∀ x, g x < n → ht x ≤ g x ∧ min j (g x) ≤ ht x

theorem J.mono {n j : ℕ} {g : Node n → ℕ} (h : J n (j + 1) g) : J n j g where
  bound := h.bound
  hom := h.hom
  top x hx := by have := h.top x hx; omega
  chain x hx := by have := h.chain x hx; omega

/-- pigeonhole: some child of `l` has a subtree containing none of the listed words -/
theorem fresh {n : ℕ} (S : List (List (Fin n))) (hS : S.length < n) (l : List (Fin n)) :
    ∃ c : Fin n, ∀ p ∈ S, ¬ (l ++ [c]) <+: p := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset (Fin n)).image (fun c => some c) ⊆
      (S.map (fun p => p[l.length]?)).toFinset := by
    intro o ho
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ho
    obtain ⟨c, rfl⟩ := ho
    obtain ⟨p, hp, hpre⟩ := hcon c
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨p, hp, ?_⟩
    obtain ⟨t, rfl⟩ := hpre
    simp
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
    Fintype.card_fin] at h1
  have h2 := List.toFinset_card_le (S.map (fun p => p[l.length]?))
  rw [List.length_map] at h2
  omega

/-! ## Part 5: Duplicator's answer to a universal move -/

/-- an ancestor of a node in the subtree of `x ++ [c]` lying outside that subtree is an
ancestor of `x` or `x` itself -/
theorem split_lemma {n : ℕ} (x : Node n) (c : Fin n) (u w : Node n) (hR : TR u w)
    (hu : ¬ (x.1 ++ [c]) <+: u.1) (hw : (x.1 ++ [c]) <+: w.1) : u = x ∨ TR u x := by
  have h1 : u.1 <+: x.1 ++ [c] := by
    rcases List.prefix_or_prefix_of_prefix hR.1 hw with h | h
    · exact h
    · exact absurd h hu
  have h2 : u.1.length ≤ x.1.length := by
    by_contra hcon
    have heq : u.1 = x.1 ++ [c] := h1.eq_of_length_le (by simp; omega)
    exact hu (by simp [heq])
  have h3 : u.1 <+: x.1 := List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) h2
  rcases Nat.lt_or_ge u.1.length x.1.length with h | h
  · exact Or.inr ⟨h3, h⟩
  · exact Or.inl (Subtype.ext (h3.eq_of_length_le h))

/-- the redefined map satisfies the invariant with one round fewer -/
theorem extend_core {n j : ℕ} {g G' : Node n → ℕ} (hJ : J n (j + 1) g)
    (x x' a : Node n) (y θ m : ℕ) (hy : y ≤ n) (hxy : y < g x ∨ g x = n)
    (hsplit : ∀ u w, TR u w → ¬ x'.1 <+: u.1 → x'.1 <+: w.1 → u = x ∨ TR u x)
    (hhtx : ht x' + 1 = ht x)
    (hθ : θ = if g x = n then j else n)
    (hm : m = min (ht x') (min θ y))
    (hhta : ht a = m)
    (hout : ∀ w, ¬ x'.1 <+: w.1 → G' w = g w)
    (hina : G' a = y)
    (hin : ∀ w, x'.1 <+: w.1 → w ≠ a → G' w = if ht w < θ then ht w else n) :
    J n j G' := by
  have hgx := hJ.bound x
  have hxn := ht_le x
  have hxfacts : (g x = n ∧ θ = j ∧ j + 1 ≤ ht x) ∨
      (g x < n ∧ θ = n ∧ y < g x ∧ ht x ≤ g x ∧ min (j + 1) (g x) ≤ ht x) := by
    by_cases h : g x = n
    · exact Or.inl ⟨h, by rw [hθ, ite_eq_left h], hJ.top x h⟩
    · have hlt : g x < n := lt_of_le_of_ne hgx h
      have hc := hJ.chain x hlt
      refine Or.inr ⟨hlt, by rw [hθ, ite_eq_right h], ?_, hc.1, hc.2⟩
      rcases hxy with h' | h'
      · exact h'
      · exact absurd h' h
  have hinv : ∀ w, x'.1 <+: w.1 → w ≠ a →
      (ht w < θ ∧ G' w = ht w) ∨ (θ ≤ ht w ∧ G' w = n) := by
    intro w hw hwa
    rw [hin w hw hwa]
    by_cases h : ht w < θ
    · exact Or.inl ⟨h, by rw [ite_eq_left h]⟩
    · exact Or.inr ⟨by omega, by rw [ite_eq_right h]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- bound
    intro w
    by_cases hw : x'.1 <+: w.1
    · by_cases hwa : w = a
      · rw [hwa, hina]; exact hy
      · rcases hinv w hw hwa with ⟨_, h⟩ | ⟨_, h⟩
        · rw [h]; exact ht_le w
        · rw [h]
    · rw [hout w hw]; exact hJ.bound w
  · -- homomorphism
    intro u w hR
    have hlt := TR_ht hR
    by_cases hu : x'.1 <+: u.1
    · have hw : x'.1 <+: w.1 := hu.trans hR.1
      have hu' := pre_ht hu
      by_cases hwa : w = a
      · have hua : u ≠ a := fun h => by
          rw [h, ← hwa] at hlt; exact lt_irrefl _ hlt
        have hlt' : ht a < ht u := hwa ▸ hlt
        rw [hwa, hina]
        rcases hinv u hu hua with ⟨h1, h2⟩ | ⟨_, h2⟩
        · rw [h2]; left; omega
        · rw [h2]; right; rfl
      · by_cases hua : u = a
        · have hlt' : ht w < ht a := hua ▸ hlt
          rw [hua, hina]
          rcases hinv w hw hwa with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [h2]; left; omega
          · omega
        · rcases hinv u hu hua with ⟨h1, h2⟩ | ⟨_, h2⟩
          · rcases hinv w hw hwa with ⟨_, h3⟩ | ⟨h3, _⟩
            · rw [h2, h3]; left; exact hlt
            · omega
          · rw [h2]; right; rfl
    · by_cases hw : x'.1 <+: w.1
      · rw [hout u hu]
        have hval : G' w < g x ∨ g x = n := by
          rcases hxfacts with ⟨hgx', -, -⟩ | ⟨-, hθn, hyx, hhx, -⟩
          · exact Or.inr hgx'
          · left
            have hw' := pre_ht hw
            by_cases hwa : w = a
            · rw [hwa, hina]; exact hyx
            · rcases hinv w hw hwa with ⟨_, h⟩ | ⟨h1, _⟩
              · rw [h]; omega
              · omega
        rcases hsplit u w hR hu hw with rfl | hux
        · exact hval
        · have h1 := hJ.hom u x hux
          have h2 := hJ.bound u
          omega
      · rw [hout u hu, hout w hw]; exact hJ.hom u w hR
  · -- the loop is used only high up
    intro w hw
    by_cases hwx : x'.1 <+: w.1
    · have hw' := pre_ht hwx
      by_cases hwa : w = a
      · rw [hwa, hina] at hw
        rw [hwa, hhta, hm]
        rcases hxfacts with ⟨-, hθj, hjx⟩ | ⟨hgx', -, hyx, -, -⟩
        · rw [hθj]; omega
        · omega
      · rcases hinv w hwx hwa with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [h2] at hw; omega
        · rcases hxfacts with ⟨-, hθj, -⟩ | ⟨-, hθn, -, -, -⟩
          · omega
          · omega
    · rw [hout w hwx] at hw
      have := hJ.top w hw
      omega
  · -- chain points
    intro w hw
    by_cases hwx : x'.1 <+: w.1
    · by_cases hwa : w = a
      · rw [hwa, hina] at hw ⊢
        rw [hhta, hm]
        rcases hxfacts with ⟨-, hθj, hjx⟩ | ⟨-, hθn, hyx, hhx, hmx⟩
        · rw [hθj]; omega
        · rw [hθn]; omega
      · rcases hinv w hwx hwa with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; omega
        · rw [h2] at hw; omega
    · rw [hout w hwx] at hw ⊢
      have := hJ.chain w hw
      omega

/-- Duplicator's answer to a request `y` that is an `R`-successor of the image of `x`:
a fresh descendant `a` of `x` and a new map, unchanged on the listed nodes `S`. -/
theorem extend {n j : ℕ} {g : Node n → ℕ} (hJ : J n (j + 1) g) (S : List (Node n))
    (hS : S.length < n) (x : Node n) (y : ℕ) (hy : y ≤ n) (hxy : y < g x ∨ g x = n) :
    ∃ a : Node n, ∃ g' : Node n → ℕ, TR x a ∧ J n j g' ∧ (∀ p ∈ S, g' p = g p) ∧
      g' a = y := by
  classical
  have hx1 : 1 ≤ ht x := by
    rcases Nat.lt_or_ge (g x) n with h | h
    · have := hJ.chain x h
      rcases hxy with h' | h'
      · omega
      · omega
    · have := hJ.top x (le_antisymm (hJ.bound x) h); omega
  have hxlen : x.1.length < n := by unfold ht at hx1; omega
  obtain ⟨c, hc⟩ := fresh (S.map Subtype.val) (by simpa using hS) x.1
  obtain ⟨x', hx'⟩ : ∃ x' : Node n, x'.1 = x.1 ++ [c] :=
    ⟨⟨x.1 ++ [c], by simp; omega⟩, rfl⟩
  have hhtx : ht x' + 1 = ht x := by
    simp only [ht, hx', List.length_append, List.length_singleton]; omega
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ, θ = if g x = n then j else n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = min (ht x') (min θ y) := ⟨_, rfl⟩
  have hmle : m ≤ ht x' := by rw [hm]; exact min_le_left _ _
  have hx'2 := x'.2
  obtain ⟨a, ha⟩ : ∃ a : Node n, a.1 = x'.1 ++ List.replicate (ht x' - m) c :=
    ⟨⟨x'.1 ++ List.replicate (ht x' - m) c, by
      simp only [List.length_append, List.length_replicate]; unfold ht at hmle ⊢; omega⟩, rfl⟩
  have hhta : ht a = m := by
    simp only [ht, ha, List.length_append, List.length_replicate]; unfold ht at hmle; omega
  have hxa : x'.1 <+: a.1 := by rw [ha]; exact List.prefix_append _ _
  refine ⟨a, fun w => if x'.1 <+: w.1 then (if w = a then y else if ht w < θ then ht w else n)
    else g w, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [ha, hx', List.append_assoc]; exact List.prefix_append _ _
    · have := hxa.length_le
      rw [hx'] at this
      simp only [List.length_append, List.length_singleton] at this
      omega
  · refine extend_core hJ x x' a y θ m hy hxy ?_ hhtx hθ hm hhta ?_ ?_ ?_
    · intro u w hR hu hw
      rw [hx'] at hu hw
      exact split_lemma x c u w hR hu hw
    · intro w hw
      show (if x'.1 <+: w.1 then _ else g w) = g w
      rw [ite_eq_right hw]
    · show (if x'.1 <+: a.1 then (if a = a then y else _) else g a) = y
      rw [ite_eq_left hxa, ite_eq_left rfl]
    · intro w hw hwa
      show (if x'.1 <+: w.1 then (if w = a then y else _) else g w) = _
      rw [ite_eq_left hw, ite_eq_right hwa]
  · intro p hp
    have hnp : ¬ x'.1 <+: p.1 := by
      rw [hx']; exact hc p.1 (List.mem_map_of_mem hp)
    show (if x'.1 <+: p.1 then _ else g p) = g p
    rw [ite_eq_right hnp]
  · show (if x'.1 <+: a.1 then (if a = a then y else _) else g a) = y
    rw [ite_eq_left hxa, ite_eq_left rfl]

/-! ## Part 6: the game positions and the conclusion -/

/-- Duplicator's positions: at most `k - j` pairs, all on the graph of one map satisfying
the invariant -/
def Good (n k : ℕ) (j : ℕ) (P : List (Fin (TF n).size × Fin (GF n).size)) : Prop :=
  P.length + j ≤ k ∧ ∃ g : Node n → ℕ, J n j g ∧ ∀ p ∈ P, g (ofT n p.1) = p.2.val

/-- the root of the tree -/
def root (n : ℕ) : Node n := ⟨[], by simp⟩

theorem ht_root (n : ℕ) : ht (root n) = n := by
  simp [ht, root]

theorem J.at_root {n j : ℕ} {g : Node n → ℕ} (h : J n j g) : g (root n) = n := by
  rcases Nat.lt_or_ge (g (root n)) n with h1 | h1
  · have := (h.chain _ h1).1
    rw [ht_root] at this
    omega
  · exact le_antisymm (h.bound _) h1

theorem gameProps (n k : ℕ) (hk : k ≤ n) : GameProps (TF n) (GF n) (Good n k) where
  eq := by
    rintro j P p q ⟨-, g, -, hg⟩ hp hq hpq
    apply Fin.ext
    rw [← hg p hp, ← hg q hq, hpq]
  rel := by
    rintro j P p q ⟨-, g, hJ, hg⟩ hp hq hpq
    rw [TF_rel] at hpq
    rw [GF_rel, ← hg p hp, ← hg q hq]
    exact hJ.hom _ _ hpq
  forth := by
    rintro j P a ⟨hlen, g, hJ, hg⟩
    refine ⟨⟨g (ofT n a), Nat.lt_succ_of_le (hJ.bound _)⟩, ?_, g, hJ.mono, ?_⟩
    · simp only [List.length_cons]; omega
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact hg p hp
  back := by
    rintro j P b ⟨hlen, g, hJ, hg⟩
    have hb : b.val ≤ n := Nat.lt_succ_iff.mp b.2
    obtain ⟨a, g', -, hJ', hS, hga⟩ := extend hJ (P.map (fun p => ofT n p.1))
      (by simp only [List.length_map]; omega) (root n) b.val hb (Or.inr hJ.at_root)
    refine ⟨toT n a, ?_, g', hJ', ?_⟩
    · simp only [List.length_cons]; omega
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · simp [hga]
      · rw [hS _ (List.mem_map_of_mem hp)]; exact hg p hp
  bback := by
    rintro j P p b ⟨hlen, g, hJ, hg⟩ hp hpb
    have hb : b.val ≤ n := Nat.lt_succ_iff.mp b.2
    rw [GF_rel, ← hg p hp] at hpb
    obtain ⟨a, g', hxa, hJ', hS, hga⟩ := extend hJ (P.map (fun p => ofT n p.1))
      (by simp only [List.length_map]; omega) (ofT n p.1) b.val hb hpb
    refine ⟨toT n a, ?_, ?_, g', hJ', ?_⟩
    · rw [TF_rel]; simpa using hxa
    · simp only [List.length_cons]; omega
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · simp [hga]
      · rw [hS _ (List.mem_map_of_mem hq)]; exact hg q hq

theorem good_init (n k : ℕ) (hk : k ≤ n) : Good n k k [] := by
  refine ⟨by simp, ht, ?_, by simp⟩
  exact {
    bound := ht_le
    hom := fun _ _ h => Or.inl (TR_ht h)
    top := fun _ hx => by omega
    chain := fun _ _ => ⟨le_rfl, min_le_right _ _⟩ }

theorem TF_phiGL (n : ℕ) : phiGL.Holds (TF n) := by
  rw [phiGL_holds]
  refine ⟨fun a b c hab hbc => ?_, fun a h => ?_⟩
  · rw [TF_rel] at hab hbc ⊢
    exact ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  · rw [TF_rel] at h
    exact lt_irrefl _ h.2

theorem GF_not_phiGL (n : ℕ) : ¬ phiGL.Holds (GF n) := by
  rw [phiGL_holds]
  rintro ⟨-, hirr⟩
  exact hirr ⟨n, Nat.lt_succ_self n⟩ (by rw [GF_rel]; exact Or.inr rfl)

theorem not_equiv (ψ : PF) (hψ : ψ.freeVars = []) :
    ¬ ∀ F : Frame, (phiGL.Holds F ↔ ψ.Holds F) := by
  intro h
  apply GF_not_phiGL (rank ψ + 1)
  rw [h]
  intro eG
  have hT : ψ.Holds (TF (rank ψ + 1)) := (h _).1 (TF_phiGL _)
  exact transfer (gameProps (rank ψ + 1) (rank ψ) (Nat.le_succ _)) ψ (rank ψ) []
    (fun _ => ⟨0, (TF _).size_pos⟩) eG le_rfl (good_init _ _ (Nat.le_succ _))
    (by simp [hψ]) (hT _)

end BR.Log0157

theorem BR.solution : Boundless.Problems.Curated.BoundedMorphismPreservationFailsFinite.Goal :=
  ⟨BR.Log0157.phiGL, BR.Log0157.phiGL_freeVars, BR.Log0157.preserved, BR.Log0157.not_equiv⟩
