import Boundless.Problems.Curated.ThatteSConjectureIsEveryBijectionOfUnlabel
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.ModEq

-- === Basics.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open SimpleGraph
open scoped BigOperators

def hc {V W : Type} (A : SimpleGraph V) (B : SimpleGraph W) : ℕ := Nat.card (A →g B)

noncomputable instance homFinite {V W : Type} [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W) :
    Finite (A →g B) :=
  Finite.of_injective (fun h : A →g B => (h : V → W)) (fun _ _ h => DFunLike.coe_injective h)

def homCongr {V W V' W' : Type} {A : SimpleGraph V} {B : SimpleGraph W}
    {A' : SimpleGraph V'} {B' : SimpleGraph W'} (e : A ≃g A') (d : B ≃g B') :
    (A →g B) ≃ (A' →g B') where
  toFun h := d.toHom.comp (h.comp e.symm.toHom)
  invFun h := d.symm.toHom.comp (h.comp e.toHom)
  left_inv h := by ext v; simp
  right_inv h := by ext v; simp

theorem hc_congr {V W V' W' : Type} {A : SimpleGraph V} {B : SimpleGraph W}
    {A' : SimpleGraph V'} {B' : SimpleGraph W'} (e : A ≃g A') (d : B ≃g B') :
    hc A B = hc A' B' := Nat.card_congr (homCongr e d)

theorem homCount_congr {A B C D : FinGraph} (e : Iso A B) (d : Iso C D) :
    homCount A C = homCount B D := by
  rcases e with ⟨e⟩; rcases d with ⟨d⟩
  exact hc_congr e d

def emptyG : FinGraph := ⟨0, ⊥⟩
def oneG : FinGraph := ⟨1, ⊥⟩

def homFromBot {V W : Type} (B : SimpleGraph W) : ((⊥ : SimpleGraph V) →g B) ≃ (V → W) where
  toFun h := h
  invFun f := ⟨f, by simp⟩
  left_inv h := by ext; rfl
  right_inv f := rfl

theorem hc_bot {V W : Type} [Fintype V] [Fintype W] (B : SimpleGraph W) :
    hc (⊥ : SimpleGraph V) B = Fintype.card W ^ Fintype.card V := by
  classical
  rw [hc, Nat.card_congr (homFromBot B), Nat.card_eq_fintype_card, Fintype.card_fun]

theorem count_one (G : FinGraph) : homCount oneG G = G.1 := by
  change hc (⊥ : SimpleGraph (Fin 1)) G.2 = _
  simp [hc_bot]

theorem count_empty (G : FinGraph) : homCount emptyG G = 1 := by
  change hc (⊥ : SimpleGraph (Fin 0)) G.2 = _
  simp [hc_bot]

theorem order_preserved (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (G : FinGraph) :
    (f G).1 = G.1 := by
  have empty_order : (f emptyG).1 = 0 := by
    obtain ⟨U, hU⟩ := hs oneG
    have he : homCount (f emptyG) oneG = 1 := by
      calc
        _ = homCount (f emptyG) (f U) := (homCount_congr ⟨RelIso.refl _⟩ hU).symm
        _ = homCount emptyG U := (hp _ _).symm
        _ = 1 := count_empty _
    obtain ⟨Z,hZ⟩ := hs emptyG
    have he0 : homCount (f emptyG) emptyG = 1 := by
      calc
        _ = homCount (f emptyG) (f Z) := (homCount_congr ⟨RelIso.refl _⟩ hZ).symm
        _ = homCount emptyG Z := (hp _ _).symm
        _ = 1 := count_empty _
    by_contra hn
    have : IsEmpty ((f emptyG).2 →g emptyG.2) :=
      ⟨fun h => Fin.elim0 (h ⟨0, Nat.pos_of_ne_zero hn⟩)⟩
    simp [homCount, Nat.card_eq_zero] at he0
  have one_order : (f oneG).1 = 1 := by
    obtain ⟨U,hU⟩ := hs oneG
    have hu : ∀ H : FinGraph, homCount H oneG ≤ 1 := by
      intro H
      change hc H.2 (⊥ : SimpleGraph (Fin 1)) ≤ 1
      letI : Subsingleton (H.2 →g (⊥ : SimpleGraph (Fin 1))) :=
        ⟨fun h g => DFunLike.coe_injective (funext fun _ => Subsingleton.elim _ _)⟩
      by_cases hh : Nonempty (H.2 →g (⊥ : SimpleGraph (Fin 1)))
      · letI := hh; rw [hc, Nat.card_unique]
      · letI : IsEmpty (H.2 →g (⊥ : SimpleGraph (Fin 1))) := not_nonempty_iff.mp hh
        simp [hc]
    have hle : homCount oneG (f oneG) ≤ 1 := by
      calc
        _ = homCount (f U) (f oneG) := (homCount_congr hU ⟨RelIso.refl _⟩).symm
        _ = homCount U oneG := (hp _ _).symm
        _ ≤ 1 := hu U
    rw [count_one] at hle
    have hne : (f oneG).1 ≠ 0 := by
      intro h
      have he : homCount (f oneG) (f emptyG) = 1 := by
        haveI : IsEmpty (Fin (f oneG).1) := by rw [h]; infer_instance
        haveI : Unique ((f oneG).2 →g (f emptyG).2) :=
          { default := ⟨fun x => isEmptyElim x, fun {u _} _ => isEmptyElim u⟩
            uniq := fun _ => DFunLike.coe_injective (funext fun x => isEmptyElim x) }
        exact Nat.card_unique
      have h0 : homCount oneG emptyG = 0 := by rw [homCount, show oneG.2 = ⊥ from rfl]; exact (hc_bot emptyG.2).trans (by decide)
      rw [hp] at h0
      omega
    omega
  have hOne : Iso (f oneG) oneG := by
    have e : Fin (f oneG).1 ≃ Fin 1 := finCongr one_order
    refine ⟨⟨e, ?_⟩⟩
    intro a b
    have hab : a = b := e.injective (Subsingleton.elim _ _)
    subst b
    simp
  calc
    (f G).1 = homCount oneG (f G) := (count_one _).symm
    _ = homCount (f oneG) (f G) := (homCount_congr hOne ⟨RelIso.refl _⟩).symm
    _ = homCount oneG G := (hp _ _).symm
    _ = G.1 := count_one _

end
end Boundless.Problems.Curated.ThatteHomCountBijection


-- === Tests.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open SimpleGraph
open scoped BigOperators

def pack {V : Type} [Fintype V] (A : SimpleGraph V) : FinGraph :=
  ⟨Fintype.card V, A.overFin rfl⟩
def packIso {V : Type} [Fintype V] (A : SimpleGraph V) : A ≃g (pack A).2 :=
  A.overFinIso rfl

theorem hc_pack {V W : Type} [Fintype V] [Fintype W] (A : SimpleGraph V) (B : SimpleGraph W) :
    hc A B = homCount (pack A) (pack B) := hc_congr (packIso A) (packIso B)

abbrev twoG : FinGraph := ⟨2, ⊤⟩

theorem fixed_two (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) :
    Iso (f twoG) twoG := by
  classical
  have hn := order_preserved f hs hp twoG
  have hnotbot : ∃ a b : Fin (f twoG).1, (f twoG).2.Adj a b := by
    by_contra hnA
    push_neg at hnA
    have hbot : (f twoG).2 = ⊥ := by ext a b; simp [hnA a b]
    have H := hp twoG twoG
    have hH : homCount twoG twoG ≤ 2 := by
      -- every homomorphism of K₂ is identified by its image of vertex 0
      let g : (twoG.2 →g twoG.2) → Fin 2 := fun φ => φ 0
      have hi : Function.Injective g := by
        intro a b eq0
        apply DFunLike.coe_injective
        funext x
        fin_cases x
        · exact eq0
        · have ha : twoG.2.Adj (a 0) (a 1) := a.map_adj (by decide : (0 : Fin 2) ≠ 1)
          have hb : twoG.2.Adj (b 0) (b 1) := b.map_adj (by decide : (0 : Fin 2) ≠ 1)
          change a 0 ≠ a 1 at ha
          change b 0 ≠ b 1 at hb
          change a 0 = b 0 at eq0
          exact (by decide : ∀ a b c d : Fin 2, a ≠ b → c ≠ d → a = c → b = d) _ _ _ _ ha hb eq0
      haveI := Fintype.ofFinite (twoG.2 →g twoG.2)
      unfold homCount
      rw [Nat.card_eq_fintype_card]
      simpa using Fintype.card_le_of_injective g hi
    have hH' : homCount (f twoG) (f twoG) = 4 := by
      unfold homCount
      change hc (f twoG).2 (f twoG).2 = 4
      rw [hbot, hc_bot]
      simp [hn, twoG]
    omega
  obtain ⟨a,b,hab⟩ := hnotbot
  let e : Fin (f twoG).1 ≃ Fin 2 := finCongr hn
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  change e u ≠ e v ↔ (f twoG).2.Adj u v
  constructor
  · intro huv
    have ha : a ≠ b := (f twoG).2.ne_of_adj hab
    have huv' : u ≠ v := fun he => huv (congrArg e he)
    have hup : u = a ∨ u = b := by
      by_contra h
      push_neg at h
      have h1 := (show (e u).val ≠ (e a).val from fun h' => h.1 (e.injective (Fin.ext h')))
      have h2 := (show (e u).val ≠ (e b).val from fun h' => h.2 (e.injective (Fin.ext h')))
      have h3 := (show (e a).val ≠ (e b).val from fun h' => ha (e.injective (Fin.ext h')))
      have := (e u).isLt; have := (e a).isLt; have := (e b).isLt
      omega
    have hvp : v = a ∨ v = b := by
      by_contra h
      push_neg at h
      have h1 := (show (e v).val ≠ (e a).val from fun h' => h.1 (e.injective (Fin.ext h')))
      have h2 := (show (e v).val ≠ (e b).val from fun h' => h.2 (e.injective (Fin.ext h')))
      have h3 := (show (e a).val ≠ (e b).val from fun h' => ha (e.injective (Fin.ext h')))
      have := (e v).isLt; have := (e a).isLt; have := (e b).isLt
      omega
    rcases hup with rfl | rfl <;> rcases hvp with rfl | rfl
    · exact (huv' rfl).elim
    · exact hab
    · exact hab.symm
    · exact (huv' rfl).elim
  · intro h h'
    exact (f twoG).2.ne_of_adj h (e.injective h')

def homTwoEquiv {V : Type} (G : SimpleGraph V) :
    (twoG.2 →g G) ≃ (Σ v : V, G.neighborSet v) where
  toFun h := ⟨h 0, ⟨h 1, h.map_adj (by decide : (0 : Fin 2) ≠ 1)⟩⟩
  invFun p := ⟨fun i => if i = 0 then p.1 else p.2.1, by
    intro i j hij
    change i ≠ j at hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact p.2.2
    · exact p.2.2.symm
    · contradiction⟩
  left_inv h := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

def deg {V : Type} (G : SimpleGraph V) (v : V) : ℕ := Nat.card (G.neighborSet v)

theorem homTwo_count {V : Type} [Fintype V] (G : SimpleGraph V) :
    hc twoG.2 G = ∑ v, deg G v := by
  rw [hc, Nat.card_congr (homTwoEquiv G), Nat.card_sigma]
  rfl

theorem sumDegree_preserved (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (G : FinGraph) :
    (∑ v, deg G.2 v) = ∑ w, deg (f G).2 w := by
  classical
  rw [← homTwo_count, ← homTwo_count]
  calc
    _ = homCount twoG G := rfl
    _ = homCount (f twoG) (f G) := hp _ _
    _ = homCount twoG (f G) := homCount_congr (fixed_two f hs hp) ⟨RelIso.refl _⟩
    _ = _ := rfl

abbrev starType (p : Nat) := Unit ⊕ Fin p
def starT (p : Nat) : SimpleGraph (starType p) := completeBipartiteGraph Unit (Fin p)
def starHomEquiv {V : Type} (p : Nat) (G : SimpleGraph V) :
    (starT p →g G) ≃ (Σ v : V, Fin p → G.neighborSet v) where
  toFun h := ⟨h (.inl ()), fun i => ⟨h (.inr i), h.map_adj (by simp [starT])⟩⟩
  invFun x := ⟨Sum.elim (fun _ => x.1) fun i => (x.2 i).1, by
    intro a b hab
    cases a <;> cases b
    · simp [starT] at hab
    · exact (x.2 _).2
    · exact (x.2 _).2.symm
    · simp [starT] at hab⟩
  left_inv h := by ext a; cases a <;> rfl
  right_inv x := by cases x; rfl

theorem starCount {V : Type} [Fintype V] (G : SimpleGraph V) (p : Nat) :
    hc (starT p) G = ∑ v, deg G v ^ p := by
  rw [hc, Nat.card_congr (starHomEquiv p G), Nat.card_sigma]
  simp_rw [Nat.card_pi]
  simp [deg]

end
end Boundless.Problems.Curated.ThatteHomCountBijection


-- === Stars.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open SimpleGraph
open scoped BigOperators

def FixedGraph (f : FinGraph → FinGraph) {V : Type} [Fintype V] (A : SimpleGraph V) : Prop :=
  Nonempty ((f (pack A)).2 ≃g A)

theorem deg_eq_degree {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : deg G v = G.degree v := by
  rw [deg, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

theorem deg_iso {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    deg H (e v) = deg G v := by
  exact (Nat.card_congr (show G.neighborSet v ≃ H.neighborSet (e v) from
    { toFun := fun x => ⟨e x, e.map_adj_iff.mpr x.2⟩
      invFun := fun y => ⟨e.symm y, by
        change G.Adj v (e.symm y)
        apply e.map_adj_iff.mp
        change H.Adj (e v) (e (e.symm y))
        rw [RelIso.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp })).symm

theorem sum_degree_iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : Nat) :
    ∑ v, deg G v ^ p = ∑ w, deg H w ^ p := by
  classical
  apply Fintype.sum_equiv e.toEquiv
  intro v
  change deg G v ^ p = deg H (e v) ^ p
  rw [deg_iso e v]

theorem starT_eq_starGraph (p : Nat) : starT p = starGraph (Sum.inl () : starType p) := by
  ext a b
  cases a <;> cases b <;> simp [starT, starGraph_adj]

theorem star_deg_center (p : Nat) : deg (starT p) (.inl ()) = p := by
  rw [deg]
  let e : (starT p).neighborSet (.inl ()) ≃ Fin p :=
    { toFun := fun x => match x with
        | ⟨.inr i,_⟩ => i
        | ⟨.inl u,h⟩ => False.elim (by simpa [starT] using h)
      invFun := fun i => ⟨.inr i, by simp [starT]⟩
      left_inv := fun x => by
        rcases x with ⟨x,h⟩
        cases x
        · simp [starT] at h
        · rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fin]

theorem star_deg_leaf (p : Nat) (i : Fin p) : deg (starT p) (.inr i) = 1 := by
  rw [deg]
  letI : Unique ((starT p).neighborSet (.inr i)) :=
    { default := ⟨.inl (), by simp [starT]⟩
      uniq := fun x => by
        rcases x with ⟨x,hx⟩
        cases x
        · simp
        · simp [starT] at hx }
  exact Nat.card_unique

theorem star_sum_pow (p k : Nat) : (∑ v, deg (starT p) v ^ k) = p ^ k + p := by
  classical
  change ∑ v : Unit ⊕ Fin p, deg (starT p) v ^ k = _
  rw [Fintype.sum_sum_type]
  simp [star_deg_center, star_deg_leaf, Finset.sum_const, starType]

theorem order_pack (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) {V : Type} [Fintype V] (G : SimpleGraph V) :
    (f (pack G)).1 = Fintype.card V := order_preserved f hs hp _

theorem fixed_hc (f : FinGraph → FinGraph)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) {V : Type} [Fintype V]
    (G : SimpleGraph V) (h : FixedGraph f G) (H : FinGraph) :
    hc G H.2 = hc G (f H).2 := by
  obtain ⟨e⟩ := h
  calc
    _ = homCount (pack G) H := hc_congr (packIso G) (RelIso.refl _)
    _ = homCount (f (pack G)) (f H) := hp _ _
    _ = _ := hc_congr e (RelIso.refl _)

theorem degree_sum_pack (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H))
    {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∑ v, deg G v = ∑ w, deg (f (pack G)).2 w := by
  calc
    _ = hc twoG.2 G := (homTwo_count _).symm
    _ = homCount twoG (pack G) := hc_congr (RelIso.refl _) (packIso G)
    _ = _ := by
      rw [hp, homCount_congr (fixed_two f hs hp) ⟨RelIso.refl _⟩]
      exact homTwo_count _

theorem hc_toTwo_star (p : Nat) : hc (starT p) twoG.2 = 2 := by
  rw [starCount]
  classical
  have h : ∀ v : Fin 2, deg twoG.2 v = 1 := by
    intro v
    rw [deg_eq_degree]
    change (completeGraph (Fin 2)).degree v = 1
    simp [complete_graph_degree]
  simp [h]

def flip2 (x : Fin 2) : Fin 2 := if x = 0 then 1 else 0
theorem flip2_ne (x : Fin 2) : flip2 x ≠ x := by revert x; decide
theorem flip2_inj : Function.Injective flip2 := by decide

theorem isolated_four_homs {V : Type} [Fintype V] (G : SimpleGraph V)
    (v w : V) (hvw : v ≠ w) (hv : ∀ x, ¬ G.Adj v x)
    (h : G →g twoG.2) : 4 ≤ hc G twoG.2 := by
  classical
  let F : Fin 2 × Fin 2 → (G →g twoG.2) := fun ab =>
    ⟨fun x => if x = v then ab.1 else if ab.2 = 0 then h x else flip2 (h x), by
      intro x y hxy
      have hx : x ≠ v := fun he => hv y (he ▸ hxy)
      have hy : y ≠ v := fun he => hv x (he ▸ hxy.symm)
      have hm : h x ≠ h y := h.map_adj hxy
      change (if x = v then ab.1 else _) ≠ (if y = v then ab.1 else _)
      simp only [if_neg hx, if_neg hy]
      split <;> rename_i hh
      · simp [hh, hm]
      · simpa only [if_neg hh] using (fun he => hm (flip2_inj he) : flip2 (h x) ≠ flip2 (h y))⟩
  have hf : Function.Injective F := by
    intro a b hab
    have hv' := congrArg (fun φ : G →g twoG.2 => φ v) hab
    have hw' := congrArg (fun φ : G →g twoG.2 => φ w) hab
    have h1 : a.1 = b.1 := by simpa [F] using hv'
    have h2 : a.2 = b.2 := by
      change (if w = v then a.1 else if a.2 = 0 then h w else flip2 (h w)) =
        (if w = v then b.1 else if b.2 = 0 then h w else flip2 (h w)) at hw'
      simp only [if_neg hvw.symm] at hw'
      by_cases ha : a.2 = 0 <;> by_cases hb : b.2 = 0
      · exact ha.trans hb.symm
      · simp [ha,hb] at hw'; exact False.elim (flip2_ne _ hw'.symm)
      · simp [ha,hb] at hw'; exact False.elim (flip2_ne _ hw')
      · exact (by decide : ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 → a = b) _ _ ha hb
    exact Prod.ext h1 h2
  letI := Fintype.ofFinite (G →g twoG.2)
  rw [hc, Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective F hf

theorem all_deg_pos_of_two {n : Nat} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (h2 : hc G twoG.2 = 2) : ∀ v, 0 < deg G v := by
  classical
  intro v
  by_contra hnpos
  have hn0 : deg G v = 0 := by omega
  have hv : ∀ w, ¬ G.Adj v w := by
    intro w hw
    letI : Nonempty (G.neighborSet v) := ⟨⟨w,hw⟩⟩
    have hp : 0 < Nat.card (G.neighborSet v) := Nat.card_pos
    exact (Nat.ne_of_gt hp hn0).elim
  let w : Fin n := if v = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hvw : v ≠ w := by
    dsimp [w]; split <;> rename_i he
    · intro hab; have hh := congrArg Fin.val (he.symm.trans hab); simp at hh
    · exact he
  haveI : Nonempty (G →g twoG.2) := by
    by_contra h
    haveI : IsEmpty (G →g twoG.2) := not_nonempty_iff.mp h
    simp [hc] at h2
  have h := isolated_four_homs G v w hvw hv (Classical.choice inferInstance)
  omega

end
end Boundless.Problems.Curated.ThatteHomCountBijection


-- === Moments.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open scoped BigOperators
open Polynomial

theorem eval_moments {V W : Type} [Fintype V] [Fintype W]
    (a : V → ℕ) (b : W → ℕ) (w : V → ℚ) (z : W → ℚ)
    (h : ∀ k : ℕ, ∑ v, w v * (a v : ℚ)^k = ∑ u, z u * (b u : ℚ)^k)
    (P : ℚ[X]) :
    ∑ v, w v * P.eval (a v : ℚ) = ∑ u, z u * P.eval (b u : ℚ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | monomial k c =>
    simp only [eval_monomial]
    have ha : ∀ v, w v * (c * (a v : ℚ)^k) = c * (w v * (a v : ℚ)^k) := fun _ => by ring
    have hb : ∀ u, z u * (c * (b u : ℚ)^k) = c * (z u * (b u : ℚ)^k) := fun _ => by ring
    simp_rw [ha, hb, ← Finset.mul_sum, h k]

def indicatorPoly (N d : ℕ) : ℚ[X] := ∏ i ∈ (Finset.range N).erase d, (X - C (i : ℚ))

theorem indicatorPoly_diag (N d : ℕ) : (indicatorPoly N d).eval (d : ℚ) ≠ 0 := by
  classical
  simp only [indicatorPoly, eval_prod, eval_sub, eval_X, eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hi).1 (by exact_mod_cast he.symm))

theorem indicatorPoly_off {N d x : ℕ} (hx : x < N) (hne : x ≠ d) :
    (indicatorPoly N d).eval (x : ℚ) = 0 := by
  classical
  simp only [indicatorPoly, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne,Finset.mem_range.mpr hx⟩) (sub_self _)

theorem weighted_moment_fiber {V W : Type} [Fintype V] [Fintype W]
    (a : V → ℕ) (b : W → ℕ) (w : V → ℚ) (z : W → ℚ)
    (N : ℕ) (ha : ∀ v, a v < N) (hb : ∀ u, b u < N)
    (h : ∀ k : ℕ, ∑ v, w v * (a v : ℚ)^k = ∑ u, z u * (b u : ℚ)^k)
    (d : ℕ) :
    ∑ v, (if a v = d then w v else 0) = ∑ u, (if b u = d then z u else 0) := by
  classical
  let c := (indicatorPoly N d).eval (d : ℚ)
  have hc0 : c ≠ 0 := indicatorPoly_diag N d
  have hh := eval_moments a b w z h (indicatorPoly N d)
  have h1 : ∀ v, w v * (indicatorPoly N d).eval (a v : ℚ) = c * (if a v = d then w v else 0) := by
    intro v
    by_cases h' : a v = d
    · simp [h', c, mul_comm]
    · simp [h', indicatorPoly_off (ha v) h']
  have h2 : ∀ u, z u * (indicatorPoly N d).eval (b u : ℚ) = c * (if b u = d then z u else 0) := by
    intro u
    by_cases h' : b u = d
    · simp [h', c, mul_comm]
    · simp [h', indicatorPoly_off (hb u) h']
  simp_rw [h1, h2, ← Finset.mul_sum] at hh
  exact mul_left_cancel₀ hc0 hh

theorem moment_fibers_nat {V W : Type} [Fintype V] [Fintype W]
    (a : V → ℕ) (b : W → ℕ) (N : ℕ) (ha : ∀ v, a v < N) (hb : ∀ u, b u < N)
    (h : ∀ k : ℕ, ∑ v, a v ^ k = ∑ u, b u ^ k)
    (d : ℕ) :
    ({v | a v = d} : Finset V).card = ({u | b u = d} : Finset W).card := by
  classical
  have hcast : ∀ k : ℕ, ∑ v, (1 : ℚ) * (a v : ℚ)^k = ∑ u, (1 : ℚ) * (b u : ℚ)^k := by
    intro k; simp only [one_mul]; exact_mod_cast h k
  have hh := weighted_moment_fiber a b (fun _ => 1) (fun _ => 1) N ha hb hcast d
  rw [Finset.card_filter, Finset.card_filter]
  exact_mod_cast hh

end
end Boundless.Problems.Curated.ThatteHomCountBijection


-- === FixedStars.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open SimpleGraph
open scoped BigOperators

theorem deg_lt {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    deg G v < Fintype.card V := by
  classical
  rw [deg_eq_degree]
  exact degree_lt_card_verts (G := G) v

def starCenterEquiv {V : Type} [Fintype V] (p : ℕ) (hn : Fintype.card V = p+1) (v : V) :
    V ≃ starType p :=
  let e : V ≃ starType p := Fintype.equivOfCardEq (by simpa [starType, Nat.add_comm] using hn)
  e.trans (Equiv.swap (e v) (.inl ()))

theorem starCenterEquiv_apply {V : Type} [Fintype V] (p : ℕ)
    (hn : Fintype.card V = p+1) (v : V) :
    starCenterEquiv p hn v v = .inl () := by simp [starCenterEquiv]

def isoStarType {V : Type} [Fintype V] (p : ℕ) (hn : Fintype.card V = p+1) (v : V) :
    starGraph v ≃g starT p where
  toEquiv := starCenterEquiv p hn v
  map_rel_iff' := by
    intro a b
    have he := starCenterEquiv_apply p hn v
    rw [starT_eq_starGraph, starGraph_adj, starGraph_adj, ← he]
    simp

theorem star_from_hub {V : Type} [Fintype V] (G : SimpleGraph V) (p : ℕ)
    (hn : Fintype.card V = p+1) (hsum : ∑ v, deg G v = 2*p) (v : V) (hv : deg G v = p) :
    Nonempty (G ≃g starT p) := by
  classical
  let S := starGraph v
  have hu : G.IsUniversal v := by
    apply (degree_eq_card_sub_one G v).mp
    rw [← deg_eq_degree, hv, hn]; omega
  have hs : S ≤ G := starGraph_le_iff.mpr hu
  have hd : ∀ w : V, deg S w ≤ deg G w := by
    intro w
    rw [deg_eq_degree, deg_eq_degree]
    exact degree_le_of_le hs
  have hsumS : ∑ w, deg S w = 2*p := by
    have hh := sum_degree_iso (isoStarType p hn v) 1
    simpa [S, star_sum_pow, pow_one, two_mul] using hh.trans (star_sum_pow p 1)
  have hdeg : ∀ w : V, deg S w = deg G w := by
    intro w
    apply (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => hd i)).mp (hsumS.trans hsum.symm) w (Finset.mem_univ _)
  have hSG : S = G := by
    ext a b
    have hsub : S.neighborFinset a ⊆ G.neighborFinset a := by
      intro w hw; simpa using hs ((mem_neighborFinset S a w).mp hw)
    have heq : S.neighborFinset a = G.neighborFinset a := by
      apply Finset.eq_of_subset_of_card_le hsub
      simpa only [card_neighborFinset_eq_degree, ← deg_eq_degree] using (hdeg a).ge
    change b ∈ S.neighborSet a ↔ b ∈ G.neighborSet a
    exact (mem_neighborFinset S a b).symm.trans ((Finset.ext_iff.mp heq b).trans (mem_neighborFinset G a b))
  rw [← hSG]
  exact ⟨isoStarType p hn v⟩

theorem sum_degree_star_image (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (p : ℕ) :
    ∑ v, deg (f (pack (starT p))).2 v = 2*p := by
  rw [← degree_sum_pack f hs hp]
  simpa [two_mul] using star_sum_pow p 1

theorem star_image_order (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (p : ℕ) :
    (f (pack (starT p))).1 = p+1 := by
  simpa [starType, Nat.add_comm] using order_pack f hs hp (starT p)

theorem star_image_pos (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (p : ℕ) (h : 1 ≤ p) :
    ∀ v, 0 < deg (f (pack (starT p))).2 v := by
  apply all_deg_pos_of_two
  · rw [star_image_order f hs hp]; omega
  · calc
      _ = homCount (f (pack (starT p))) twoG := rfl
      _ = homCount (f (pack (starT p))) (f twoG) := (homCount_congr ⟨RelIso.refl _⟩ (fixed_two f hs hp)).symm
      _ = homCount (pack (starT p)) twoG := (hp _ _).symm
      _ = hc (starT p) twoG.2 := (hc_congr (packIso _) (RelIso.refl _)).symm
      _ = 2 := hc_toTwo_star p

theorem fixed_star_small (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (p : ℕ) (hle : p ≤ 2) :
    FixedGraph f (starT p) := by
  classical
  unfold FixedGraph
  let G := f (pack (starT p))
  have hn : G.1 = p+1 := star_image_order f hs hp p
  have hsum : ∑ v, deg G.2 v = 2*p := sum_degree_star_image f hs hp p
  have hbound : ∀ v : Fin G.1, deg G.2 v ≤ p := by
    intro v; have h := deg_lt G.2 v; simp only [Fintype.card_fin, hn] at h; omega
  have hhub : ∃ v : Fin G.1, deg G.2 v = p := by
    by_contra hh; push_neg at hh
    have he : Nonempty (Fin G.1) := by rw [hn]; infer_instance
    obtain ⟨v⟩ := he
    have hpos : p ≠ 0 := by
      intro h0; exact hh v (by have h := hbound v; omega)
    have hle' : ∑ v : Fin G.1, deg G.2 v ≤ ∑ _ : Fin G.1, (p-1) :=
      Finset.sum_le_sum fun i _ => by have := hbound i; have := hh i; omega
    simp [hn, Finset.sum_const, Finset.card_univ] at hle'
    interval_cases p <;> simp_all
  obtain ⟨v,hv⟩ := hhub
  exact star_from_hub G.2 p (by simpa) hsum v hv

theorem hub_from_moments {V : Type} [Fintype V] (d : V → ℕ) (p : ℕ)
    (hp : 2 ≤ p) (hn : Fintype.card V = p+1) (hb : ∀ v, 1 ≤ d v ∧ d v ≤ p)
    (h1 : ∑ v, d v = 2*p) (h2 : ∑ v, d v ^ 2 = p^2+p) :
    ∃ v, d v = p := by
  classical
  have hsub : ∑ v, (d v - 1) = p-1 := by
    have hh : ∑ v, (d v - 1 + 1) = ∑ v, d v := by
      apply Finset.sum_congr rfl
      intro v _; have := (hb v).1; omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hn, h1] at hh
    change (∑ v, (d v - 1)) + (p+1) = 2*p at hh
    omega
  have hcmp : ∀ v, d v ^ 2 ≤ d v + p*(d v-1) := by
    intro v
    have he : d v - 1 + 1 = d v := by have := (hb v).1; omega
    have hmul := Nat.mul_le_mul_right (d v-1) (hb v).2
    nlinarith
  have hsum : ∑ v, (d v + p*(d v-1)) = p^2+p := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, hsub]
    have h : p-1+1 = p := by omega
    nlinarith
  have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun v _ => hcmp v)).mp (h2.trans hsum.symm)
  have hv : ∃ v, 1 < d v := by
    by_contra hh
    push_neg at hh
    have ht : ∑ v, d v ≤ ∑ _ : V, 1 := Finset.sum_le_sum (fun i _ => hh i)
    simp [h1,hn] at ht
    omega
  obtain ⟨v,hv⟩ := hv
  refine ⟨v,?_⟩
  have h := heq v (Finset.mem_univ _)
  have hle := (hb v).2
  have h' : d v - 1 + 1 = d v := by omega
  by_contra hne
  have hlt : d v < p := by omega
  have hnz : 0 < d v - 1 := by omega
  have hmul := Nat.mul_lt_mul_of_pos_right hlt hnz
  nlinarith

theorem fixed_star (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (p : ℕ) :
    FixedGraph f (starT p) := by
  classical
  by_cases hsmall : p ≤ 2
  · exact fixed_star_small f hs hp p hsmall
  let G := f (pack (starT p))
  have hn : Fintype.card (Fin G.1) = p+1 := by simp [G,star_image_order f hs hp]
  have h1 : ∑ v, deg G.2 v = 2*p := sum_degree_star_image f hs hp p
  have h2 : ∑ v, deg G.2 v ^ 2 = p^2+p := by
    have hh := fixed_hc f hp (starT 2) (fixed_star_small f hs hp 2 (by decide)) (pack (starT p))
    rw [starCount, starCount] at hh
    have h := sum_degree_iso (packIso (starT p)) 2
    exact hh.symm.trans (h.symm.trans (star_sum_pow p 2))
  have hb : ∀ v, 1 ≤ deg G.2 v ∧ deg G.2 v ≤ p := by
    intro v
    have hpos : 0 < deg G.2 v := star_image_pos f hs hp p (by omega) v
    have hle := deg_lt G.2 v
    rw [hn] at hle
    omega
  obtain ⟨v,hv⟩ := hub_from_moments (deg G.2) p (by omega) hn hb h1 h2
  exact star_from_hub G.2 p hn h1 v hv

theorem degree_moments_preserved (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (G : FinGraph) (k : ℕ) :
    ∑ v, deg G.2 v ^ k = ∑ w, deg (f G).2 w ^ k := by
  rw [← starCount, ← starCount]
  exact fixed_hc f hp _ (fixed_star f hs hp k) _

theorem degree_fibers_preserved (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (G : FinGraph) (d : ℕ) :
    Nat.card {v : Fin G.1 // deg G.2 v = d} =
    Nat.card {v : Fin (f G).1 // deg (f G).2 v = d} := by
  classical
  have hn := order_preserved f hs hp G
  have h := moment_fibers_nat (deg G.2) (deg (f G).2) G.1
    (fun v => by simpa using deg_lt G.2 v)
    (fun v => by simpa [hn] using deg_lt (f G).2 v)
    (degree_moments_preserved f hs hp G) d
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_subtype] using h

end
end Boundless.Problems.Curated.ThatteHomCountBijection


-- === LeafCore.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open SimpleGraph
open scoped BigOperators

theorem deg_one_unique {V : Type} [Fintype V] {G : SimpleGraph V} {v : V}
    (h : deg G v = 1) : ∃! w, G.Adj v w := by
  classical
  rw [deg_eq_degree] at h
  exact degree_eq_one_iff_existsUnique_adj.mp h

theorem closed_region_four {V : Type} [Fintype V] (G : SimpleGraph V)
    (P : V → Prop) (v w : V) (hv : P v) (hw : ¬ P w)
    (hclosed : ∀ a b, G.Adj a b → (P a ↔ P b)) (h : G →g twoG.2) :
    4 ≤ hc G twoG.2 := by
  classical
  let F : Fin 2 × Fin 2 → (G →g twoG.2) := fun ab =>
    ⟨fun x => if (if P x then ab.1 else ab.2) = 0 then h x else flip2 (h x), by
      intro x y hxy
      have hm : h x ≠ h y := h.map_adj hxy
      by_cases hx : P x
      · have hy := (hclosed x y hxy).mp hx
        simp only [if_pos hx, if_pos hy, top_adj]
        split <;> rename_i ha
        · simp [ha,hm]
        · simpa only [if_neg ha] using (fun he => hm (flip2_inj he) : flip2 (h x) ≠ flip2 (h y))
      · have hy : ¬ P y := fun h => hx ((hclosed x y hxy).mpr h)
        simp only [if_neg hx, if_neg hy, top_adj]
        split <;> rename_i ha
        · simp [ha,hm]
        · simpa only [if_neg ha] using (fun he => hm (flip2_inj he) : flip2 (h x) ≠ flip2 (h y))⟩
  have hv' : ∀ a b : Fin 2, (if a = 0 then h v else flip2 (h v)) =
      (if b = 0 then h v else flip2 (h v)) → a = b := by
    intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ha.trans hb.symm
    · simp [ha,hb] at hab; exact False.elim (flip2_ne _ hab.symm)
    · simp [ha,hb] at hab; exact False.elim (flip2_ne _ hab)
    · exact (by decide : ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 → a = b) _ _ ha hb
  have hw' : ∀ a b : Fin 2, (if a = 0 then h w else flip2 (h w)) =
      (if b = 0 then h w else flip2 (h w)) → a = b := by
    intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ha.trans hb.symm
    · simp [ha,hb] at hab; exact False.elim (flip2_ne _ hab.symm)
    · simp [ha,hb] at hab; exact False.elim (flip2_ne _ hab)
    · exact (by decide : ∀ a b : Fin 2, a ≠ 0 → b ≠ 0 → a = b) _ _ ha hb
  have hf : Function.Injective F := by
    intro a b hab
    apply Prod.ext
    · apply hv'; simpa [F,hv] using congrArg (fun φ : G →g twoG.2 => φ v) hab
    · apply hw'; simpa [F,hw] using congrArg (fun φ : G →g twoG.2 => φ w) hab
  letI := Fintype.ofFinite (G →g twoG.2)
  rw [hc, Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective F hf

theorem hom_two_nonempty {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : hc G twoG.2 = 2) : Nonempty (G →g twoG.2) := by
  by_contra hn
  haveI : IsEmpty (G →g twoG.2) := not_nonempty_iff.mp hn
  simp [hc] at h

def Core {V : Type} (G : SimpleGraph V) := {v : V // 1 < deg G v}
def Leaves {V : Type} (G : SimpleGraph V) (c : Core G) :=
  {v : V // deg G v = 1 ∧ G.Adj c.val v}
def CoreNbr {V : Type} (G : SimpleGraph V) (c : Core G) :=
  {v : Core G // G.Adj c.val v.val}

abbrev NoLeafEdge {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v, G.Adj u v → 1 < deg G u ∨ 1 < deg G v
abbrev AllPos {V : Type} (G : SimpleGraph V) : Prop := ∀ v, 0 < deg G v

theorem no_leaf_edge_of_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hpos : AllPos G) (hn : 3 ≤ Fintype.card V) (h2 : hc G twoG.2 = 2) : NoLeafEdge G := by
  classical
  intro a b hab
  by_contra hh
  push_neg at hh
  have ha : deg G a = 1 := by have := hpos a; omega
  have hb : deg G b = 1 := by have := hpos b; omega
  have hw : ∃ w, w ≠ a ∧ w ≠ b := by
    by_contra he
    push_neg at he
    have he' : ∀ x, x = a ∨ x = b := fun x => by
      by_cases h : x = a
      · exact Or.inl h
      · exact Or.inr (he x h)
    let F : V → Fin 2 := fun x => if x = a then 0 else 1
    have hi : Function.Injective F := by
      intro x y hxy
      rcases he' x with hxa | hxb <;> rcases he' y with hya | hyb <;> subst x <;> subst y
      · rfl
      · simp [F, hab.ne.symm] at hxy
      · simp [F, hab.ne.symm] at hxy
      · rfl
    have h := Fintype.card_le_of_injective F hi
    simp at h
    omega
  obtain ⟨w,hwa,hwb⟩ := hw
  let P : V → Prop := fun x => x = a ∨ x = b
  have hcl : ∀ x y, G.Adj x y → (P x ↔ P y) := by
    have hh : ∀ x y, G.Adj x y → P x → P y := by
      intro x y hxy hx
      rcases hx with rfl | rfl
      · exact Or.inr ((deg_one_unique ha).unique hxy hab)
      · exact Or.inl ((deg_one_unique hb).unique hxy hab.symm)
    exact fun x y hxy => ⟨hh x y hxy, hh y x hxy.symm⟩
  have h := closed_region_four G P a w (Or.inl rfl) (by simp [P,hwa,hwb]) hcl
    (Classical.choice (hom_two_nonempty G h2))
  omega

def assemble {V : Type} (G : SimpleGraph V) :
    Core G ⊕ (Σ c : Core G, Leaves G c) → V
  | .inl c => c.val
  | .inr p => p.2.val

def decompose {V : Type} [Fintype V] (G : SimpleGraph V) (hpos : AllPos G) (hne : NoLeafEdge G) :
    (Core G ⊕ (Σ c : Core G, Leaves G c)) ≃ V :=
  Equiv.ofBijective (assemble G) (by
    constructor
    · intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Subtype.ext h)
        | inr b =>
          have h1 : 1 < deg G a.val := a.2
          have h2 : deg G b.2.val = 1 := b.2.2.1
          change a.val = b.2.val at h
          rw [h] at h1; omega
      | inr a =>
        cases b with
        | inl b =>
          have h1 : 1 < deg G b.val := b.2
          have h2 : deg G a.2.val = 1 := a.2.2.1
          change a.2.val = b.val at h
          rw [← h] at h1; omega
        | inr b =>
          change a.2.val = b.2.val at h
          have hA : G.Adj a.2.val a.1.val := a.2.2.2.symm
          have hB : G.Adj a.2.val b.1.val := by rw [h]; exact b.2.2.2.symm
          have he : a.1 = b.1 := Subtype.ext ((deg_one_unique a.2.2.1).unique hA hB)
          apply congrArg Sum.inr
          rcases a with ⟨a,aa⟩; rcases b with ⟨b,bb⟩
          dsimp at he h
          subst b; have hh : aa = bb := Subtype.ext h; subst bb; rfl
    · intro v
      by_cases h1 : 1 < deg G v
      · exact ⟨.inl ⟨v,h1⟩, rfl⟩
      · have hv : deg G v = 1 := by have := hpos v; omega
        obtain ⟨c,hc,_⟩ := deg_one_unique hv
        have hc' : 1 < deg G c := (hne v c hc).resolve_left h1
        exact ⟨.inr ⟨⟨c,hc'⟩,⟨v,hv,hc.symm⟩⟩,rfl⟩)

theorem leaf_adj_core_iff {V : Type} [Fintype V] {G : SimpleGraph V}
    (a c : Core G) (l : Leaves G c) :
    G.Adj a.val l.val ↔ a = c := by
  constructor
  · intro h; exact Subtype.ext ((deg_one_unique l.2.1).unique h.symm l.2.2.symm)
  · rintro rfl; exact l.2.2

def neighborDecomp {V : Type} [Fintype V] (G : SimpleGraph V) (hpos : AllPos G) (c : Core G) :
    CoreNbr G c ⊕ Leaves G c ≃ G.neighborSet c.val :=
  Equiv.ofBijective (fun x => match x with
    | .inl a => ⟨a.1.val,a.2⟩
    | .inr a => ⟨a.val,a.2.2⟩) (by
    constructor
    · intro a b h
      have he := congrArg Subtype.val h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Subtype.ext (Subtype.ext he))
        | inr b =>
          have ha := a.1.2; have hb := b.2.1
          change a.1.val = b.val at he
          rw [he] at ha; omega
      | inr a =>
        cases b with
        | inl b =>
          have ha := a.2.1; have hb := b.1.2
          change a.val = b.1.val at he
          rw [he] at ha; omega
        | inr b => exact congrArg Sum.inr (Subtype.ext he)
    · intro v
      by_cases h : 1 < deg G v
      · exact ⟨.inl ⟨⟨v,h⟩,v.2⟩,rfl⟩
      · exact ⟨.inr ⟨v,by have := hpos v; omega,v.2⟩,rfl⟩)

-- Finite types hidden under Core/Leaves definitions.
instance {V : Type} [Finite V] (G : SimpleGraph V) : Finite (Core G) :=
  Finite.of_injective Subtype.val Subtype.val_injective
instance {V : Type} [Finite V] (G : SimpleGraph V) (c : Core G) : Finite (Leaves G c) :=
  Finite.of_injective Subtype.val Subtype.val_injective
instance {V : Type} [Finite V] (G : SimpleGraph V) (c : Core G) : Finite (CoreNbr G c) :=
  Finite.of_injective Subtype.val Subtype.val_injective

theorem coreDegree_split {V : Type} [Fintype V] (G : SimpleGraph V) (hp : AllPos G) (c : Core G) :
    deg G c.val = Nat.card (CoreNbr G c) + Nat.card (Leaves G c) := by
  rw [deg, ← Nat.card_congr (neighborDecomp G hp c), Nat.card_sum]

def cardEquiv {V W : Type} [Finite V] [Finite W] (h : Nat.card V = Nat.card W) : V ≃ W := by
  letI := Fintype.ofFinite V; letI := Fintype.ofFinite W
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

def coreNbrEquiv {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : Core G ≃ Core H) (ha : ∀ a b, H.Adj (e a).val (e b).val ↔ G.Adj a.val b.val) (c : Core G) :
    CoreNbr G c ≃ CoreNbr H (e c) where
  toFun x := ⟨e x.1, (ha _ _).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (ha _ _).mp (by simpa using y.2)⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

def leafEquiv {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hg : AllPos G) (hh : AllPos H) (e : Core G ≃ Core H)
    (ha : ∀ a b, H.Adj (e a).val (e b).val ↔ G.Adj a.val b.val)
    (hd : ∀ a, deg H (e a).val = deg G a.val) (c : Core G) :
    Leaves G c ≃ Leaves H (e c) :=
  cardEquiv (by
    have h := hd c
    rw [coreDegree_split H hh, coreDegree_split G hg, ← Nat.card_congr (coreNbrEquiv e ha c)] at h
    omega)

def extendCoreIso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hg : AllPos G) (hgn : NoLeafEdge G) (hh : AllPos H) (hhn : NoLeafEdge H)
    (e : Core G ≃ Core H)
    (ha : ∀ a b, H.Adj (e a).val (e b).val ↔ G.Adj a.val b.val)
    (hd : ∀ a, deg H (e a).val = deg G a.val) : G ≃g H := by
  let E := (decompose G hg hgn).symm.trans
    ((Equiv.sumCongr e (Equiv.sigmaCongr e (leafEquiv hg hh e ha hd))).trans (decompose H hh hhn))
  refine ⟨E,?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := (decompose G hg hgn).surjective a
  obtain ⟨b,rfl⟩ := (decompose G hg hgn).surjective b
  simp only [E, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases a with
  | inl a =>
    cases b with
    | inl b => exact ha a b
    | inr b =>
      rcases b with ⟨c,l⟩
      change H.Adj (e a).val (leafEquiv hg hh e ha hd c l).val ↔ G.Adj a.val l.val
      rw [leaf_adj_core_iff,leaf_adj_core_iff]
      exact e.injective.eq_iff
  | inr a =>
    rcases a with ⟨c,l⟩
    cases b with
    | inl b =>
      change H.Adj (leafEquiv hg hh e ha hd c l).val (e b).val ↔ G.Adj l.val b.val
      rw [H.adj_comm, G.adj_comm, leaf_adj_core_iff,leaf_adj_core_iff]
      exact e.injective.eq_iff
    | inr b =>
      rcases b with ⟨d,m⟩
      change H.Adj (leafEquiv hg hh e ha hd c l).val (leafEquiv hg hh e ha hd d m).val ↔ G.Adj l.val m.val
      have hG : ¬ G.Adj l.val m.val := by
        intro h; rcases hgn _ _ h with hl | hm
        · rw [l.2.1] at hl; omega
        · rw [m.2.1] at hm; omega
      have hH : ¬ H.Adj (leafEquiv hg hh e ha hd c l).val (leafEquiv hg hh e ha hd d m).val := by
        intro h; rcases hhn _ _ h with hl | hm
        · rw [(leafEquiv hg hh e ha hd c l).2.1] at hl; omega
        · rw [(leafEquiv hg hh e ha hd d m).2.1] at hm; omega
      simp [hG,hH]

def degreeEquiv {V W : Type} [Finite V] [Finite W] (a : V → ℕ) (b : W → ℕ)
    (h : ∀ d, Nat.card {v // a v = d} = Nat.card {w // b w = d}) :
    V ≃ W := (Equiv.sigmaFiberEquiv a).symm.trans
      ((Equiv.sigmaCongrRight fun d => cardEquiv (h d)).trans (Equiv.sigmaFiberEquiv b))

theorem degreeEquiv_pres {V W : Type} [Finite V] [Finite W] (a : V → ℕ) (b : W → ℕ)
    (h : ∀ d, Nat.card {v // a v = d} = Nat.card {w // b w = d}) (v : V) :
    b (degreeEquiv a b h v) = a v := (cardEquiv (h (a v)) ⟨v,rfl⟩).2

def coreEquivOfDegree {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (hd : ∀ v, deg H (e v) = deg G v) : Core G ≃ Core H where
  toFun v := ⟨e v.val, by rw [hd]; exact v.2⟩
  invFun w := ⟨e.symm w.val, by rw [← hd]; simpa using w.2⟩
  left_inv v := by apply Subtype.ext; simp
  right_inv w := by apply Subtype.ext; simp

end
end Boundless.Problems.Curated.ThatteHomCountBijection


-- === Augment.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open SimpleGraph
open scoped BigOperators

abbrev AugV {V : Type} (m : V → ℕ) := V ⊕ (Σ v : V, Fin (m v))
def augAdj {V : Type} (G : SimpleGraph V) {m : V → ℕ} : AugV m → AugV m → Prop
  | .inl v, .inl w => G.Adj v w
  | .inl v, .inr w => v = w.1
  | .inr v, .inl w => v.1 = w
  | .inr _, .inr _ => False
def augment {V : Type} (G : SimpleGraph V) (m : V → ℕ) : SimpleGraph (AugV m) where
  Adj := augAdj G
  symm := ⟨by intro a b h; cases a <;> cases b; exacts [h.symm,h.symm,h.symm,h]⟩
  loopless := ⟨by intro a h; cases a; exacts [G.loopless.irrefl _ h,h]⟩

def augNeighborBase {V : Type} (G : SimpleGraph V) (m : V → ℕ) (v : V) :
    (augment G m).neighborSet (.inl v) ≃ (G.neighborSet v ⊕ Fin (m v)) where
  toFun x := match x with
    | ⟨.inl w, h⟩ => .inl ⟨w,h⟩
    | ⟨.inr ⟨w,i⟩,h⟩ => .inr (cast (congrArg (fun z => Fin (m z)) (show w = v from Eq.symm (show v = w from h))) i)
  invFun x := match x with
    | .inl w => ⟨.inl w.val,w.2⟩
    | .inr i => ⟨.inr ⟨v,i⟩,rfl⟩
  left_inv x := by
    rcases x with ⟨x,h⟩
    cases x with
    | inl w => rfl
    | inr w =>
      rcases w with ⟨w,i⟩
      change v = w at h; subst w; rfl
  right_inv x := by cases x <;> rfl

theorem aug_degree_base {V : Type} [Finite V] (G : SimpleGraph V) (m : V → ℕ) (v : V) :
    deg (augment G m) (.inl v) = deg G v + m v := by
  rw [deg, Nat.card_congr (augNeighborBase G m v), Nat.card_sum, Nat.card_fin, deg]

theorem aug_degree_leaf {V : Type} (G : SimpleGraph V) (m : V → ℕ) (v : V) (i : Fin (m v)) :
    deg (augment G m) (.inr ⟨v,i⟩) = 1 := by
  rw [deg]
  letI : Unique ((augment G m).neighborSet (.inr ⟨v,i⟩)) :=
    { default := ⟨.inl v,rfl⟩
      uniq := by
        rintro ⟨x,hx⟩
        cases x with
        | inl w => apply Subtype.ext; exact congrArg Sum.inl (show w = v from Eq.symm (show v = w from hx))
        | inr w => exact False.elim hx }
  exact Nat.card_unique

theorem aug_all_pos {V : Type} [Finite V] (G : SimpleGraph V) (m : V → ℕ)
    (hm : ∀ v, 0 < deg G v + m v) : AllPos (augment G m) := by
  intro v; cases v with
  | inl v => simpa [aug_degree_base] using hm v
  | inr p => rcases p with ⟨v,i⟩; simp [aug_degree_leaf]

theorem aug_no_leaf_edge {V : Type} [Finite V] (G : SimpleGraph V) (m : V → ℕ)
    (hm : ∀ v, 1 < deg G v + m v) : NoLeafEdge (augment G m) := by
  intro u v h
  cases u with
  | inl u => exact Or.inl (by simpa [aug_degree_base] using hm u)
  | inr u => cases v with
    | inl v => exact Or.inr (by simpa [aug_degree_base] using hm v)
    | inr v => exact False.elim h

def augCoreEquiv {V : Type} [Finite V] (G : SimpleGraph V) (m : V → ℕ)
    (hm : ∀ v, 1 < deg G v + m v) : V ≃ Core (augment G m) :=
  Equiv.ofBijective (fun v => ⟨.inl v,by rw [aug_degree_base]; exact hm v⟩) (by
    constructor
    · intro a b h; exact Sum.inl.inj (congrArg Subtype.val h)
    · rintro ⟨v,hv⟩
      cases v with
      | inl v => exact ⟨v,rfl⟩
      | inr v => rcases v with ⟨v,i⟩; rw [aug_degree_leaf] at hv; omega)

def augHomEquiv {V W : Type} (G : SimpleGraph V) (m : V → ℕ) (H : SimpleGraph W) :
    (augment G m →g H) ≃ (Σ h : G →g H, (v : V) → Fin (m v) → H.neighborSet (h v)) where
  toFun F := ⟨⟨fun v => F (.inl v), fun {_ _} h => F.map_adj h⟩,
    fun v i => ⟨F (.inr ⟨v,i⟩), F.map_adj (show (augment G m).Adj (.inl v) (.inr ⟨v,i⟩) from rfl)⟩⟩
  invFun p := ⟨fun z => match z with
    | .inl v => p.1 v
    | .inr ⟨v,i⟩ => (p.2 v i).1, by
      intro a b hab
      cases a with
      | inl a =>
        cases b with
        | inl b => exact p.1.map_adj hab
        | inr b =>
          rcases b with ⟨b,i⟩
          change a = b at hab; subst b; exact (p.2 a i).2
      | inr a =>
        rcases a with ⟨a,i⟩
        cases b with
        | inl b =>
          change a = b at hab; subst b; exact (p.2 a i).2.symm
        | inr b => exact False.elim hab⟩
  left_inv F := by ext z; cases z <;> rfl
  right_inv p := by rcases p with ⟨h,k⟩; rfl

noncomputable instance homFintype {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) : Fintype (G →g H) := Fintype.ofFinite _

theorem aug_hom_count {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (m : V → ℕ) (H : SimpleGraph W) :
    hc (augment G m) H =
      ∑ h : G →g H, ∏ v, deg H (h v) ^ m v := by
  classical
  rw [hc, Nat.card_congr (augHomEquiv G m H), Nat.card_sigma]
  simp_rw [Nat.card_pi]
  simp [deg]

-- Counting functions into the augmentation by collapsing a multiple of copies of each leaf.
def collapse {V : Type} (m : V → ℕ) (t : ℕ) : AugV (fun v => m v * t) → AugV m
  | .inl v => .inl v
  | .inr ⟨v,i⟩ => .inr ⟨v,⟨i.val / t, by
      have hi := i.isLt
      have ht : 0 < t := by
        by_contra h
        have hz : t = 0 := by omega
        simp [hz] at hi
      exact (Nat.div_lt_iff_lt_mul ht).mpr hi⟩⟩

theorem collapse_adj_iff {V : Type} (G : SimpleGraph V) (m : V → ℕ) (t : ℕ)
    (a b : AugV fun v => m v * t) :
    (augment G m).Adj (collapse m t a) (collapse m t b) ↔
    (augment G (fun v => m v * t)).Adj a b := by
  cases a <;> cases b <;> rfl

-- General "graph blow-up" count theorem: if adjacency is pulled back along a map, homs lift
-- independently at each vertex. No injectivity restriction on the original homs.
def graphProject {V W X : Type} (A : SimpleGraph V) (B : SimpleGraph W)
    (C : SimpleGraph X) (q : X → W) (hq : ∀ x y, B.Adj (q x) (q y) ↔ C.Adj x y) :
    (A →g C) → (A →g B) := fun F => ⟨q ∘ F, fun h => (hq _ _).mpr (F.map_adj h)⟩

def homPullbackFiberEquiv {V W X : Type} (A : SimpleGraph V) (B : SimpleGraph W)
    (C : SimpleGraph X) (q : X → W) (hq : ∀ x y, B.Adj (q x) (q y) ↔ C.Adj x y)
    (h : A →g B) :
    {F : A →g C // graphProject A B C q hq F = h} ≃ ((v : V) → {x : X // q x = h v}) where
  toFun F v := ⟨F.1 v, congrArg (fun g : A →g B => g v) F.2⟩
  invFun p := ⟨⟨fun v => (p v).1, by
    intro v w hvw
    apply (hq _ _).mp
    rw [(p v).2,(p w).2]
    exact h.map_adj hvw⟩, by ext v; exact (p v).2⟩
  left_inv F := by apply Subtype.ext; ext v; rfl
  right_inv p := by funext v; apply Subtype.ext; rfl

def homPullbackEquiv {V W X : Type} (A : SimpleGraph V) (B : SimpleGraph W)
    (C : SimpleGraph X) (q : X → W)
    (hq : ∀ x y, B.Adj (q x) (q y) ↔ C.Adj x y) :
    (A →g C) ≃ (Σ h : A →g B, (v : V) → {x : X // q x = h v}) :=
  (Equiv.sigmaFiberEquiv (graphProject A B C q hq)).symm.trans
    (Equiv.sigmaCongrRight (homPullbackFiberEquiv A B C q hq))

end
end Boundless.Problems.Curated.ThatteHomCountBijection


-- === Double.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open SimpleGraph
open scoped BigOperators

abbrev dm (p q : ℕ) (v : Fin 2) := if v = 0 then p else q
abbrev doubleT (p q : ℕ) := augment twoG.2 (dm p q)

theorem degree_fibers_pack (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H))
    {V : Type} [Fintype V] (A : SimpleGraph V) :
    ∀ d, Nat.card {v : V // deg A v = d} = Nat.card {v : Fin (f (pack A)).1 // deg (f (pack A)).2 v = d} := by
  intro d
  let e := packIso A
  have he : {v : V // deg A v = d} ≃ {v : Fin (pack A).1 // deg (pack A).2 v = d} :=
    { toFun := fun v => ⟨e v.1,by rw [deg_iso e]; exact v.2⟩
      invFun := fun v => ⟨e.symm v.1,by rw [← deg_iso e]; simpa using v.2⟩
      left_inv := fun v => by apply Subtype.ext; simp
      right_inv := fun v => by apply Subtype.ext; simp }
  exact (Nat.card_congr he).trans (degree_fibers_preserved f hs hp _ d)

theorem count_to_two_preserved (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H))
    {V : Type} [Fintype V] (A : SimpleGraph V) :
    hc (f (pack A)).2 twoG.2 = hc A twoG.2 := by
  calc
    _ = homCount (f (pack A)) (f twoG) := (homCount_congr ⟨RelIso.refl _⟩ (fixed_two f hs hp)).symm
    _ = homCount (pack A) twoG := (hp _ _).symm
    _ = _ := (hc_congr (packIso A) (RelIso.refl _)).symm

theorem K2_deg (v : Fin 2) : deg twoG.2 v = 1 := by
  classical
  rw [deg_eq_degree]
  exact complete_graph_degree v

theorem double_hom_to_two (p q : ℕ) : hc (doubleT p q) twoG.2 = 2 := by
  rw [aug_hom_count]
  have hdeg : ∀ v : Fin 2, deg (⊤ : SimpleGraph (Fin 2)) v = 1 := K2_deg
  simp only [hdeg, one_pow, Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hh := homTwo_count twoG.2
  have hc2 : hc twoG.2 twoG.2 = 2 := by simpa [hdeg] using hh
  exact (@Nat.card_eq_fintype_card (twoG.2 →g twoG.2) (homFintype twoG.2 twoG.2)).symm.trans hc2

theorem double_pos (p q : ℕ) : AllPos (doubleT p q) :=
  aug_all_pos _ _ (fun v => by rw [K2_deg]; omega)

theorem double_cores_le (p q : ℕ) : Nat.card (Core (doubleT p q)) ≤ 2 := by
  let F : Core (doubleT p q) → Fin 2 := fun c =>
    match c with
    | ⟨.inl v,_⟩ => v
    | ⟨.inr ⟨v,i⟩,h⟩ => False.elim (by rw [aug_degree_leaf] at h; omega)
  have hf : Function.Injective F := by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ he
    cases a with
    | inl a =>
      cases b with
      | inl b => exact Subtype.ext (congrArg Sum.inl he)
      | inr b => rcases b with ⟨v,i⟩; rw [aug_degree_leaf] at hb; omega
    | inr a => rcases a with ⟨v,i⟩; rw [aug_degree_leaf] at ha; omega
  simpa using Nat.card_le_card_of_injective F hf

theorem core_two_cases {V : Type} [Finite V] (G : SimpleGraph V)
    (h : Nat.card (Core G) ≤ 2) (a b : Core G) (hab : a ≠ b) (c : Core G) : c = a ∨ c = b := by
  classical
  by_contra hh
  have hca : c ≠ a := fun he => hh (Or.inl he)
  have hcb : c ≠ b := fun he => hh (Or.inr he)
  let E : Fin 3 → Core G := ![a,b,c]
  have hi : Function.Injective E := by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp [E] at he ⊢ <;> tauto
  have hc := Nat.card_le_card_of_injective E hi
  rw [Nat.card_fin] at hc
  omega

theorem core_complete_of_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hpos : AllPos G) (hle : Nat.card (Core G) ≤ 2) (h2 : hc G twoG.2 = 2) :
    ∀ a b : Core G, G.Adj a.val b.val ↔ a ≠ b := by
  intro a b
  constructor
  · intro h he; subst b; exact G.loopless.irrefl _ h
  · intro hab
    by_contra hnadj
    let P : V → Prop := fun v => v = a.val ∨ G.Adj a.val v
    have hp : P a.val := Or.inl rfl
    have hnp : ¬ P b.val := by
      rintro (he | he)
      · exact hab (Subtype.ext he.symm)
      · exact hnadj he
    have hclosure : ∀ u v, G.Adj u v → P u → P v := by
      intro u v huv hu
      rcases hu with rfl | hua
      · exact Or.inr huv
      · have hleaf : deg G u = 1 := by
          by_contra hn
          have hu : 1 < deg G u := by have := hpos u; omega
          rcases core_two_cases G hle a b hab ⟨u,hu⟩ with he | he
          · have h' := congrArg Subtype.val he
            exact G.loopless.irrefl _ (h' ▸ hua)
          · have h' := congrArg Subtype.val he
            exact hnadj (h' ▸ hua)
        exact Or.inl ((deg_one_unique hleaf).unique huv hua.symm)
    have h := closed_region_four G P a.val b.val hp hnp
      (fun u v huv => ⟨hclosure u v huv, hclosure v u huv.symm⟩)
      (Classical.choice (hom_two_nonempty G h2))
    omega

theorem fixed_double (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (p q : ℕ) :
    FixedGraph f (doubleT p q) := by
  classical
  let A := doubleT p q
  let H := f (pack A)
  have hpA : AllPos A := double_pos p q
  have hnA : Fintype.card (AugV (dm p q)) = 2+p+q := by
    simp [AugV, Fintype.card_sigma, Fin.sum_univ_two, dm, Nat.add_assoc]
  have horder : H.1 = Fintype.card (AugV (dm p q)) := order_pack f hs hp A
  have h2A : hc A twoG.2 = 2 := double_hom_to_two p q
  have h2H : hc H.2 twoG.2 = 2 := (count_to_two_preserved f hs hp A).trans h2A
  let e := degreeEquiv (deg A) (deg H.2) (degree_fibers_pack f hs hp A)
  have hd : ∀ v, deg H.2 (e v) = deg A v := degreeEquiv_pres (deg A) (deg H.2) (degree_fibers_pack f hs hp A)
  have hpH : AllPos H.2 := by
    intro w
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [hd]; exact hpA v
  by_cases hsmall : p+q = 0
  · have hna : Fintype.card (AugV (dm p q)) = 2 := by omega
    have hnh : Fintype.card (Fin H.1) = 2 := by simp [horder,hna]
    have hsumA : ∑ v, deg A v = 2*1 := by
      have ha : ∀ v, deg A v = 1 := fun v => by have := deg_lt A v; have := hpA v; omega
      simp [ha,hna]
    have hsumH : ∑ v, deg H.2 v = 2*1 := (degree_sum_pack f hs hp A).symm.trans hsumA
    let v : AugV (dm p q) := Sum.inl 0
    have hva : deg A v = 1 := by have := deg_lt A v; have := hpA v; omega
    obtain ⟨ea⟩ := star_from_hub A 1 hna hsumA v hva
    obtain ⟨eh⟩ := star_from_hub H.2 1 hnh hsumH (e v) (by rw [hd,hva])
    exact ⟨eh.trans ea.symm⟩
  have hna : 3 ≤ Fintype.card (AugV (dm p q)) := by omega
  have hnh : 3 ≤ Fintype.card (Fin H.1) := by rw [Fintype.card_fin,horder]; exact hna
  have hnA' := no_leaf_edge_of_two A hpA hna h2A
  have hnH' := no_leaf_edge_of_two H.2 hpH hnh h2H
  let ce := coreEquivOfDegree e hd
  have hleA := double_cores_le p q
  have hleH : Nat.card (Core H.2) ≤ 2 := (Nat.card_congr ce).symm.trans_le hleA
  have hA := core_complete_of_two A hpA hleA h2A
  have hH := core_complete_of_two H.2 hpH hleH h2H
  have hAdj : ∀ a b, H.2.Adj (ce a).val (ce b).val ↔ A.Adj a.val b.val := by
    intro a b
    rw [hA,hH]
    exact not_congr ce.injective.eq_iff
  exact ⟨(extendCoreIso hpA hnA' hpH hnH' ce hAdj (fun a => hd a.val)).symm⟩

theorem double_count {V : Type} [Fintype V] (G : SimpleGraph V) (p q : ℕ) :
    hc (doubleT p q) G =
      ∑ h : twoG.2 →g G, deg G (h 0)^p * deg G (h 1)^q := by
  rw [aug_hom_count]
  simp [Fin.prod_univ_two,dm]

theorem double_moments_preserved (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (G : FinGraph) (p q : ℕ) :
    ∑ h : twoG.2 →g G.2, deg G.2 (h 0)^p * deg G.2 (h 1)^q =
    ∑ h : twoG.2 →g (f G).2, deg (f G).2 (h 0)^p * deg (f G).2 (h 1)^q := by
  rw [← double_count, ← double_count]
  exact fixed_hc f hp _ (fixed_double f hs hp p q) _

end
end Boundless.Problems.Curated.ThatteHomCountBijection


-- === Joint.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open SimpleGraph
open scoped BigOperators

def JointFiber {V : Type} (G : SimpleGraph V) (d e : ℕ) :=
  {h : twoG.2 →g G // deg G (h 0) = d ∧ deg G (h 1) = e}

instance {V : Type} [Finite V] (G : SimpleGraph V) (d e : ℕ) : Finite (JointFiber G d e) :=
  Finite.of_injective Subtype.val Subtype.val_injective

theorem joint_fibers_preserved (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (G : FinGraph) (d e : ℕ) :
    Nat.card (JointFiber G.2 d e) = Nat.card (JointFiber (f G).2 d e) := by
  classical
  let H := f G
  have hn := order_preserved f hs hp G
  let a0 : (twoG.2 →g G.2) → ℕ := fun h => deg G.2 (h 0)
  let a1 : (twoG.2 →g G.2) → ℕ := fun h => deg G.2 (h 1)
  let b0 : (twoG.2 →g H.2) → ℕ := fun h => deg H.2 (h 0)
  let b1 : (twoG.2 →g H.2) → ℕ := fun h => deg H.2 (h 1)
  have ha0 : ∀ h, a0 h < G.1 := fun h => by simpa [a0] using deg_lt G.2 (h 0)
  have ha1 : ∀ h, a1 h < G.1 := fun h => by simpa [a1] using deg_lt G.2 (h 1)
  have hb0 : ∀ h, b0 h < G.1 := fun h => by simpa [b0,H,hn] using deg_lt H.2 (h 0)
  have hb1 : ∀ h, b1 h < G.1 := fun h => by simpa [b1,H,hn] using deg_lt H.2 (h 1)
  have h1 : ∀ q : ℕ, ∑ h, (if a0 h = d then (a1 h : ℚ)^q else 0) =
      ∑ h, (if b0 h = d then (b1 h : ℚ)^q else 0) := by
    intro q
    apply weighted_moment_fiber a0 b0 (fun h => (a1 h : ℚ)^q) (fun h => (b1 h : ℚ)^q) G.1 ha0 hb0
    intro p
    simp only [mul_comm]
    exact_mod_cast double_moments_preserved f hs hp G p q
  have h2 := weighted_moment_fiber a1 b1 (fun h => if a0 h = d then 1 else 0)
    (fun h => if b0 h = d then 1 else 0) G.1 ha1 hb1
    (fun q => by
      have hr := h1 q
      simpa only [ite_mul, one_mul, zero_mul] using hr) e
  have h3 : ∑ h : (twoG.2 →g G.2), (if a0 h = d ∧ a1 h = e then (1:ℚ) else 0) =
      ∑ h : (twoG.2 →g H.2), (if b0 h = d ∧ b1 h = e then (1:ℚ) else 0) := by
    simpa only [← ite_and, and_comm] using h2
  change Nat.card {h : twoG.2 →g G.2 // a0 h = d ∧ a1 h = e} =
    Nat.card {h : twoG.2 →g H.2 // b0 h = d ∧ b1 h = e}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
  exact_mod_cast h3

def jointFiberCongr {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (iso : G ≃g H) (d e : ℕ) : JointFiber G d e ≃ JointFiber H d e where
  toFun h := ⟨iso.toHom.comp h.1, by
    change deg H (iso (h.1 0)) = d ∧ deg H (iso (h.1 1)) = e
    rw [deg_iso iso,deg_iso iso]; exact h.2⟩
  invFun h := ⟨iso.symm.toHom.comp h.1, by
    change deg G (iso.symm (h.1 0)) = d ∧ deg G (iso.symm (h.1 1)) = e
    rw [deg_iso iso.symm,deg_iso iso.symm]; exact h.2⟩
  left_inv h := by apply Subtype.ext; ext v; simp
  right_inv h := by apply Subtype.ext; ext v; simp

theorem joint_fibers_pack (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H))
    {V : Type} [Fintype V] (A : SimpleGraph V) (d e : ℕ) :
    Nat.card (JointFiber A d e) = Nat.card (JointFiber (f (pack A)).2 d e) :=
  (Nat.card_congr (jointFiberCongr (packIso A) d e)).trans (joint_fibers_preserved f hs hp _ d e)

def homFromAdj {V : Type} {G : SimpleGraph V} {v w : V} (h : G.Adj v w) : twoG.2 →g G :=
  (homTwoEquiv G).symm ⟨v,⟨w,h⟩⟩

theorem fiber_nonempty_iff_adj {V : Type} [Finite V] {G : SimpleGraph V}
    (huni : Function.Injective (fun c : Core G => deg G c.val)) (a b : Core G) :
    Nonempty (JointFiber G (deg G a.val) (deg G b.val)) ↔ G.Adj a.val b.val := by
  constructor
  · rintro ⟨h⟩
    have ha : 1 < deg G (h.1 0) := by rw [h.2.1]; exact a.2
    have hb : 1 < deg G (h.1 1) := by rw [h.2.2]; exact b.2
    have h0 : ⟨h.1 0,ha⟩ = a := huni h.2.1
    have h1 : ⟨h.1 1,hb⟩ = b := huni h.2.2
    have hh := h.1.map_adj (by decide : (0 : Fin 2) ≠ 1)
    have h0' := congrArg Subtype.val h0
    have h1' := congrArg Subtype.val h1
    change h.1 0 = a.val at h0'
    change h.1 1 = b.val at h1'
    exact Eq.mp (congrArg₂ G.Adj h0' h1') hh
  · intro h
    exact ⟨⟨homFromAdj h, rfl,rfl⟩⟩

theorem same_card_nonempty {V W : Type} [Finite V] [Finite W] (h : Nat.card V = Nat.card W) :
    Nonempty V ↔ Nonempty W :=
  ⟨fun ⟨v⟩ => ⟨cardEquiv h v⟩,fun ⟨w⟩ => ⟨(cardEquiv h).symm w⟩⟩

theorem fixed_distinct_core (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) {V : Type} [Fintype V]
    (A : SimpleGraph V) (hpos : AllPos A) (hnoleaf : NoLeafEdge A)
    (huni : Function.Injective (fun c : Core A => deg A c.val)) : FixedGraph f A := by
  classical
  let H := f (pack A)
  let e := degreeEquiv (deg A) (deg H.2) (degree_fibers_pack f hs hp A)
  have hd : ∀ v, deg H.2 (e v) = deg A v := degreeEquiv_pres _ _ (degree_fibers_pack f hs hp A)
  have hposH : AllPos H.2 := by
    intro w; obtain ⟨v,rfl⟩ := e.surjective w; rw [hd]; exact hpos v
  have hnoleafH : NoLeafEdge H.2 := by
    intro u v huv
    by_contra h
    push_neg at h
    have hu : deg H.2 u = 1 := by have := hposH u; omega
    have hv : deg H.2 v = 1 := by have := hposH v; omega
    have hnon : Nonempty (JointFiber H.2 1 1) := ⟨⟨homFromAdj huv,hu,hv⟩⟩
    have hnonA : Nonempty (JointFiber A 1 1) :=
      (same_card_nonempty (joint_fibers_pack f hs hp A 1 1)).mpr hnon
    obtain ⟨hh⟩ := hnonA
    have hadj := hh.1.map_adj (by decide : (0:Fin 2) ≠ 1)
    rcases hnoleaf _ _ hadj with h0 | h1
    · rw [hh.2.1] at h0; omega
    · rw [hh.2.2] at h1; omega
  let ce := coreEquivOfDegree e hd
  have hcdeg : ∀ a : Core A, deg H.2 (ce a).val = deg A a.val := fun a => hd a.val
  have huniH : Function.Injective (fun c : Core H.2 => deg H.2 c.val) := by
    intro a b he
    obtain ⟨a,rfl⟩ := ce.surjective a
    obtain ⟨b,rfl⟩ := ce.surjective b
    change deg H.2 (ce a).val = deg H.2 (ce b).val at he
    rw [hcdeg,hcdeg] at he
    exact congrArg ce (huni he)
  have hAdj : ∀ a b, H.2.Adj (ce a).val (ce b).val ↔ A.Adj a.val b.val := by
    intro a b
    rw [← fiber_nonempty_iff_adj huni, ← fiber_nonempty_iff_adj huniH, hcdeg,hcdeg]
    exact (same_card_nonempty (joint_fibers_pack f hs hp A _ _)).symm
  exact ⟨(extendCoreIso hpos hnoleaf hposH hnoleafH ce hAdj hcdeg).symm⟩

end
end Boundless.Problems.Curated.ThatteHomCountBijection


-- === Separation.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open SimpleGraph
open scoped BigOperators

def SurjHom {V W : Type} (A : SimpleGraph V) (B : SimpleGraph W) :=
  {h : A →g B // Function.Surjective h}

instance {V W : Type} [Finite V] [Finite W] (A : SimpleGraph V) (B : SimpleGraph W) :
    Finite (SurjHom A B) := Finite.of_injective Subtype.val Subtype.val_injective

def imageFiberEquiv {V W : Type} (A : SimpleGraph V) (B : SimpleGraph W)
    (S : Set W) :
    {h : A →g B // Set.range h = S} ≃ SurjHom A (B.induce S) where
  toFun F := ⟨⟨fun v => ⟨F.1 v,Eq.mp (congrArg (fun s : Set W => F.1 v ∈ s) F.2) ⟨v,rfl⟩⟩, fun h => F.1.map_adj h⟩, by
    rintro ⟨x,hx⟩
    have hx' : x ∈ Set.range F.1 := Eq.mp (congrArg (fun s : Set W => x ∈ s) F.2.symm) hx
    obtain ⟨v,hv⟩ := hx'
    exact ⟨v,Subtype.ext hv⟩⟩
  invFun h := ⟨⟨fun v => (h.1 v).val, fun hvw => h.1.map_adj hvw⟩, by
    ext x; constructor
    · rintro ⟨v,rfl⟩; exact (h.1 v).2
    · intro hx
      obtain ⟨v,hv⟩ := h.2 ⟨x,hx⟩
      exact ⟨v,congrArg Subtype.val hv⟩⟩
  left_inv h := by apply Subtype.ext; ext; rfl
  right_inv h := by apply Subtype.ext; ext v; rfl

def homImageEquiv {V W : Type} (A : SimpleGraph V) (B : SimpleGraph W) :
    (A →g B) ≃ (Σ S : Set W, SurjHom A (B.induce S)) :=
  (Equiv.sigmaFiberEquiv (fun h : A →g B => Set.range h)).symm.trans
    (Equiv.sigmaCongrRight (imageFiberEquiv A B))

noncomputable instance setFintype {W : Type} [Finite W] : Fintype (Set W) := Fintype.ofFinite _

theorem hom_image_sum {V W : Type} [Fintype V] [Fintype W] (A : SimpleGraph V) (B : SimpleGraph W) :
    hc A B = ∑ S : Set W, Nat.card (SurjHom A (B.induce S)) := by
  rw [hc, Nat.card_congr (homImageEquiv A B), Nat.card_sigma]

def surjHomCongr {V W X : Type} (A : SimpleGraph V) {B : SimpleGraph W} {C : SimpleGraph X}
    (e : B ≃g C) : SurjHom A B ≃ SurjHom A C where
  toFun h := ⟨e.toHom.comp h.1, e.surjective.comp h.2⟩
  invFun h := ⟨e.symm.toHom.comp h.1, e.symm.surjective.comp h.2⟩
  left_inv h := by apply Subtype.ext; ext; simp
  right_inv h := by apply Subtype.ext; ext; simp

def induceUnivIso {V : Type} (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := by intro a b; rfl

theorem row_eq_surj {V V' : Type} [Fintype V] [Fintype V'] (A : SimpleGraph V) (A' : SimpleGraph V')
    (h : ∀ (W : Type) [Fintype W] (B : SimpleGraph W), hc A B = hc A' B) :
    ∀ (W : Type) [Fintype W] (B : SimpleGraph W),
      Nat.card (SurjHom A B) = Nat.card (SurjHom A' B) := by
  classical
  have main : ∀ n : ℕ, ∀ (W : Type) [Fintype W] (B : SimpleGraph W), Fintype.card W = n →
      Nat.card (SurjHom A B) = Nat.card (SurjHom A' B) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W inst B hn
      have H := h W B
      rw [hom_image_sum,hom_image_sum] at H
      have hless : ∀ S : Set W, S ≠ Set.univ →
          Nat.card (SurjHom A (B.induce S)) = Nat.card (SurjHom A' (B.induce S)) := by
        intro S hS
        letI : Fintype S := Fintype.ofFinite S
        have hlt : Fintype.card S < n := by
          rw [← hn]
          apply Fintype.card_lt_of_injective_not_surjective (fun x : S => x.val) Subtype.val_injective
          intro hs
          apply hS
          ext w; constructor
          · intro _; exact Set.mem_univ _
          · intro _
            obtain ⟨x,rfl⟩ := hs w
            exact x.2
        exact ih _ hlt S (B.induce S) rfl
      have hh : ∑ S ∈ (Finset.univ : Finset (Set W)).erase Set.univ, Nat.card (SurjHom A (B.induce S)) =
          ∑ S ∈ (Finset.univ : Finset (Set W)).erase Set.univ, Nat.card (SurjHom A' (B.induce S)) := by
        apply Finset.sum_congr rfl
        intro S hS; exact hless S (Finset.mem_erase.mp hS).1
      have hA := Finset.sum_erase_add (Finset.univ : Finset (Set W))
        (fun S => Nat.card (SurjHom A (B.induce S))) (Finset.mem_univ Set.univ)
      have hB := Finset.sum_erase_add (Finset.univ : Finset (Set W))
        (fun S => Nat.card (SurjHom A' (B.induce S))) (Finset.mem_univ Set.univ)
      have hU : Nat.card (SurjHom A (B.induce Set.univ)) = Nat.card (SurjHom A' (B.induce Set.univ)) := by omega
      simpa only [Nat.card_congr (surjHomCongr A (induceUnivIso B)),
        Nat.card_congr (surjHomCongr A' (induceUnivIso B))] using hU
  exact fun W inst B => main (Fintype.card W) W B rfl

theorem iso_of_row_eq {V V' : Type} [Fintype V] [Fintype V'] (A : SimpleGraph V) (A' : SimpleGraph V')
    (hn : Fintype.card V = Fintype.card V')
    (hedge : hc twoG.2 A = hc twoG.2 A')
    (h : ∀ (W : Type) [Fintype W] (B : SimpleGraph W), hc A B = hc A' B) :
    Nonempty (A ≃g A') := by
  classical
  have hcount := row_eq_surj A A' h V' A'
  have hnon : Nonempty (SurjHom A' A') := ⟨⟨Hom.id,fun v => ⟨v,rfl⟩⟩⟩
  obtain ⟨g⟩ := (same_card_nonempty hcount).mpr hnon
  have hi : Function.Injective g.1 :=
    (Fintype.bijective_iff_surjective_and_card g.1).mpr ⟨g.2,hn⟩ |>.1
  let e := Equiv.ofBijective g.1 ⟨hi,g.2⟩
  let lift : (twoG.2 →g A) → (twoG.2 →g A') := fun k => g.1.comp k
  have hlift : Function.Injective lift := by
    intro k k' he
    ext v
    apply hi
    exact congrArg (fun h : twoG.2 →g A' => h v) he
  have hcard : Fintype.card (twoG.2 →g A) = Fintype.card (twoG.2 →g A') := by
    simpa only [hc,Nat.card_eq_fintype_card] using hedge
  have hsurj : Function.Surjective lift := ((Fintype.bijective_iff_injective_and_card lift).mpr ⟨hlift,hcard⟩).2
  refine ⟨⟨e,?_⟩⟩
  intro a b
  change A'.Adj (g.1 a) (g.1 b) ↔ A.Adj a b
  constructor
  · intro hh
    obtain ⟨k,hk⟩ := hsurj (homFromAdj hh)
    have ha := hi (show g.1 (k 0) = g.1 a from congrArg (fun h : twoG.2 →g A' => h 0) hk)
    have hb := hi (show g.1 (k 1) = g.1 b from congrArg (fun h : twoG.2 →g A' => h 1) hk)
    have hab := k.map_adj (by decide : (0 : Fin 2) ≠ 1)
    exact ha ▸ hb ▸ hab
  · exact g.1.map_adj

end
end Boundless.Problems.Curated.ThatteHomCountBijection


-- === Marker.lean ===
namespace Boundless.Problems.Curated.ThatteHomCountBijection
noncomputable section
open SimpleGraph
open scoped BigOperators

def LiftType {V : Type} (m : V → ℕ) (t : ℕ) : AugV m → Type
  | .inl _ => Unit
  | .inr _ => Fin t

instance {V : Type} (m : V → ℕ) (t : ℕ) (w : AugV m) : Finite (LiftType m t w) := by
  cases w <;> unfold LiftType <;> infer_instance

def liftEquiv {V : Type} (m : V → ℕ) (t : ℕ) :
    (Σ w : AugV m, LiftType m t w) ≃ AugV (fun v => m v*t) where
  toFun z := match z with
    | ⟨.inl v,_⟩ => .inl v
    | ⟨.inr ⟨v,i⟩,j⟩ => .inr ⟨v,finProdFinEquiv (i,j)⟩
  invFun z := match z with
    | .inl v => ⟨.inl v,()⟩
    | .inr ⟨v,i⟩ => ⟨.inr ⟨v,(finProdFinEquiv.symm i).1⟩,(finProdFinEquiv.symm i).2⟩
  left_inv z := by
    rcases z with ⟨z,j⟩
    cases z with
    | inl v => cases j; rfl
    | inr z =>
      rcases z with ⟨v,i⟩
      change (⟨Sum.inr ⟨v,(finProdFinEquiv.symm (finProdFinEquiv (i,j))).1⟩,(finProdFinEquiv.symm (finProdFinEquiv (i,j))).2⟩ : Σ w : AugV m, LiftType m t w) = _
      rw [Equiv.symm_apply_apply]
  right_inv z := by
    cases z with
    | inl v => rfl
    | inr z =>
      rcases z with ⟨v,i⟩
      change (Sum.inr ⟨v,finProdFinEquiv (finProdFinEquiv.symm i)⟩ : AugV (fun v => m v*t)) = Sum.inr ⟨v,i⟩
      rw [Equiv.apply_symm_apply]

def liftedGraph {V : Type} (G : SimpleGraph V) (m : V → ℕ) (t : ℕ) :
    SimpleGraph (Σ w : AugV m, LiftType m t w) := (augment G m).comap Sigma.fst

def liftIso {V : Type} (G : SimpleGraph V) (m : V → ℕ) (t : ℕ) :
    liftedGraph G m t ≃g augment G (fun v => m v*t) where
  toEquiv := liftEquiv m t
  map_rel_iff' := by
    rintro ⟨x,i⟩ ⟨y,j⟩
    cases x <;> cases y <;> rfl

def liftHomEquiv {U V : Type} (A : SimpleGraph U) (G : SimpleGraph V) (m : V → ℕ) (t : ℕ) :
    (A →g liftedGraph G m t) ≃ (Σ h : A →g augment G m, (v : U) → LiftType m t (h v)) where
  toFun F := ⟨⟨fun v => (F v).1, fun h => F.map_adj h⟩,fun v => (F v).2⟩
  invFun p := ⟨fun v => ⟨p.1 v,p.2 v⟩,fun h => p.1.map_adj h⟩
  left_inv F := by apply DFunLike.coe_injective; funext v; exact Sigma.eta _
  right_inv p := by rcases p with ⟨h,k⟩; rfl

def IsBase {V : Type} {m : V → ℕ} : AugV m → Prop
  | .inl _ => True
  | .inr _ => False

instance {V : Type} {m : V → ℕ} (w : AugV m) : Decidable (IsBase w) := by cases w <;> unfold IsBase <;> infer_instance

theorem lift_card {V : Type} (m : V → ℕ) (t : ℕ) (w : AugV m) :
    Nat.card (LiftType m t w) = if IsBase w then 1 else t := by
  classical
  cases w <;> simp [LiftType,IsBase]

def baseVal {V : Type} {m : V → ℕ} (w : AugV m) (h : IsBase w) : V :=
  match w with
  | .inl v => v
  | .inr _ => False.elim h

theorem baseVal_inl {V : Type} {m : V → ℕ} (w : AugV m) (h : IsBase w) :
    Sum.inl (baseVal w h) = w := by cases w; rfl; exact h.elim

def baseHomEquiv {U V : Type} (A : SimpleGraph U) (G : SimpleGraph V) (m : V → ℕ) :
    (A →g G) ≃ {h : A →g augment G m // ∀ v, IsBase (h v)} where
  toFun F := ⟨⟨fun v => .inl (F v), fun h => F.map_adj h⟩, fun _ => trivial⟩
  invFun F := ⟨fun v => baseVal (F.1 v) (F.2 v), by
    intro v w hvw
    have hh := F.1.map_adj hvw
    change (augment G m).Adj (.inl (baseVal _ (F.2 v))) (.inl (baseVal _ (F.2 w)))
    rwa [baseVal_inl,baseVal_inl]⟩
  left_inv F := by ext v; rfl
  right_inv F := by apply Subtype.ext; ext v; exact baseVal_inl _ _

theorem aug_mod_count {U V : Type} [Fintype U] [Fintype V] (A : SimpleGraph U) (G : SimpleGraph V)
    (m : V → ℕ) (t : ℕ) :
    Nat.ModEq t (hc A (augment G (fun v => m v*t))) (hc A G) := by
  classical
  rw [← hc_congr (RelIso.refl _) (liftIso G m t), hc, Nat.card_congr (liftHomEquiv A G m t), Nat.card_sigma]
  simp_rw [Nat.card_pi, lift_card]
  have hbase : hc A G = ∑ h : A →g augment G m, if ∀ v, IsBase (h v) then 1 else 0 := by
    rw [hc, Nat.card_congr (baseHomEquiv A G m)]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [hbase]
  refine Nat.ModEq.sum (fun h _ => ?_)
  by_cases hb : ∀ v, IsBase (h v)
  · simpa [hb] using (Nat.ModEq.refl (n := t) 1)
  · push_neg at hb
    obtain ⟨v,hv⟩ := hb
    have h' : ¬ ∀ v, IsBase (h v) := fun hh => hv (hh v)
    rw [if_neg h', Nat.modEq_zero_iff_dvd]
    have hh := Finset.dvd_prod_of_mem (f := fun v => if IsBase (h v) then 1 else t) (Finset.mem_univ v)
    simpa [hv] using hh

def mark (n : ℕ) (v : Fin n) : ℕ := (n+1)*(v.val+2)

theorem mark_gt {n : ℕ} (t : ℕ) (ht : 0 < t) (G : SimpleGraph (Fin n)) (v : Fin n) :
    1 < deg G v + mark n v * t := by
  unfold mark
  have h : 2 ≤ v.val+2 := by omega
  have hm := Nat.mul_le_mul_left (n+1) h
  have ht' := Nat.le_mul_of_pos_right ((n+1)*(v.val+2)) ht
  omega

theorem mark_inj {n : ℕ} (t : ℕ) (ht : 0 < t) (G : SimpleGraph (Fin n)) :
    Function.Injective (fun v : Fin n => deg G v + mark n v * t) := by
  intro v w h
  let k := (n+1)*t
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : n < k := by
    have h := Nat.le_mul_of_pos_right (n+1) ht
    dsimp [k]; omega
  have hv := deg_lt G v
  have hw := deg_lt G w
  simp only [Fintype.card_fin] at hv hw
  have hv' : deg G v < k := hv.trans hk'
  have hw' : deg G w < k := hw.trans hk'
  have hmark : ∀ a : Fin n, mark n a * t = (a.val+2)*k := by
    intro a; dsimp [mark,k]; ring
  change deg G v + mark n v * t = deg G w + mark n w * t at h
  rw [hmark,hmark] at h
  have hh := congrArg (fun x : ℕ => x / k) h
  change (deg G v + (v.val+2)*k)/k = (deg G w + (w.val+2)*k)/k at hh
  rw [Nat.add_mul_div_right _ _ hk, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hv', Nat.div_eq_of_lt hw'] at hh
  exact Fin.ext (by omega)

theorem fixed_marked (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (G : FinGraph) (t : ℕ) (ht : 0 < t) :
    FixedGraph f (augment G.2 (fun v => mark G.1 v * t)) := by
  apply fixed_distinct_core f hs hp
  · apply aug_all_pos
    intro v; have := mark_gt t ht G.2 v; omega
  · exact aug_no_leaf_edge _ _ (mark_gt t ht G.2)
  · intro a b he
    rcases a with ⟨a,ha⟩; rcases b with ⟨b,hb⟩
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change deg (augment G.2 (fun v => mark G.1 v*t)) (.inl a) =
          deg (augment G.2 (fun v => mark G.1 v*t)) (.inl b) at he
        rw [aug_degree_base,aug_degree_base] at he
        exact Subtype.ext (congrArg Sum.inl (mark_inj t ht G.2 he))
      | inr b => rcases b with ⟨b,i⟩; rw [aug_degree_leaf] at hb; omega
    | inr a => rcases a with ⟨a,i⟩; rw [aug_degree_leaf] at ha; omega

theorem fixed_hc_right (f : FinGraph → FinGraph)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) {V : Type} [Fintype V]
    (G : SimpleGraph V) (h : FixedGraph f G) (H : FinGraph) :
    hc H.2 G = hc (f H).2 G := by
  obtain ⟨e⟩ := h
  calc
    _ = homCount H (pack G) := hc_congr (RelIso.refl _) (packIso G)
    _ = homCount (f H) (f (pack G)) := hp _ _
    _ = _ := hc_congr (RelIso.refl _) e

theorem all_rows_equal (f : FinGraph → FinGraph) (hs : SurjOnClasses f)
    (hp : ∀ G H, homCount G H = homCount (f G) (f H)) (G H : FinGraph) :
    hc G.2 H.2 = hc (f G).2 H.2 := by
  let t := hc G.2 H.2 + hc (f G).2 H.2 + 1
  have ht : 0 < t := by dsimp [t]; omega
  have hfixed := fixed_hc_right f hp _ (fixed_marked f hs hp H t ht) G
  have h1 := aug_mod_count G.2 H.2 (mark H.1) t
  have h2 := aug_mod_count (f G).2 H.2 (mark H.1) t
  rw [hfixed] at h1
  exact (h1.symm.trans h2).eq_of_lt_of_lt (by dsimp [t]; omega) (by dsimp [t]; omega)

theorem solved : Goal := by
  intro f _ hs _ hp G
  have hn : Fintype.card (Fin (f G).1) = Fintype.card (Fin G.1) := by
    simp [order_preserved f hs hp G]
  have hedge : hc twoG.2 (f G).2 = hc twoG.2 G.2 := by
    rw [homTwo_count,homTwo_count]
    exact (sumDegree_preserved f hs hp G).symm
  apply iso_of_row_eq (f G).2 G.2 hn hedge
  intro W inst B
  rw [hc_congr (RelIso.refl _) (packIso B), hc_congr (RelIso.refl _) (packIso B)]
  exact (all_rows_equal f hs hp G (pack B)).symm


end
end Boundless.Problems.Curated.ThatteHomCountBijection

theorem BR.solution : Boundless.Problems.Curated.ThatteHomCountBijection.Goal :=
  Boundless.Problems.Curated.ThatteHomCountBijection.solved
