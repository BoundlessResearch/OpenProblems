import Boundless.Problems.ReserveLean.W20CrossPopularMarriage
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-
Popular winning pairs with weak preferences and arbitrary nonnegative voter weights.
The argument uses a finite closed-cover lemma, an endogenous median score,
then a two-slot bipartite rounding which controls strict votes even at a tie.
See the accompanying report for the mathematical argument and references.
-/

namespace CoverLemma
open Finset
noncomputable section

/- The finite argument adapts Petri and Voorneveld's no-bullying proof
   (arXiv:1807.10906). Formal points turn the path argument into an incidence
   count between good sets of sizes n - 1 and n. For the passage to closed
   sets, compactness gives finitely many tests instead of a sequence of grids. -/

/-- A surjection with one excess element has exactly two possible deletions. -/
private theorem two_deletions {α β : Type} [DecidableEq α] (f : α → β)
    {a : Finset α} {b : Finset β} (hm : Set.MapsTo f ↑a ↑b) (hs : Set.SurjOn f ↑a ↑b)
    (hc : a.card = b.card + 1) :
    ∃ p ∈ a, ∃ q ∈ a, p ≠ q ∧ ∀ k ∈ a,
      Set.SurjOn f ↑(a.erase k) ↑b ↔ k = p ∨ k = q := by
  obtain ⟨p, hp, q, hq, hpq, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by omega) hm
  have drop (i j : α) (hj : j ∈ a) (hne : j ≠ i) (h : f i = f j) :
      Set.SurjOn f ↑(a.erase i) ↑b := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hs hy
    by_cases hi : x = i
    · exact ⟨j, mem_erase.mpr ⟨hne, hj⟩, ((congrArg f hi).trans h).symm⟩
    · exact ⟨x, mem_erase.mpr ⟨hi, hx⟩, rfl⟩
  refine ⟨p, hp, q, hq, hpq, fun k hk => ⟨?_, ?_⟩⟩
  · intro h
    by_contra! hn
    have hinj := injOn_of_surjOn_of_card_le f
      (s := a.erase k) (t := b) (fun _ hx => hm (mem_of_mem_erase hx)) h
      (by rw [card_erase_of_mem hk, hc]; omega)
    exact hpq (hinj (mem_erase.mpr ⟨Ne.symm hn.1, hp⟩) (mem_erase.mpr ⟨Ne.symm hn.2, hq⟩) he)
  · rintro (rfl | rfl)
    · exact drop _ _ hq hpq.symm he
    · exact drop _ _ hp hpq he.symm

/-- Counting the same incidences by rows and columns excludes a unique odd row
    if every column has size two. -/
private theorem parity {α : Type} [DecidableEq α] (a b : Finset (Finset α))
    {s₀ : Finset α} (hs₀ : s₀ ∈ a) (hone : (b.filter (s₀ ⊆ ·)).card = 1)
    (hrow : ∀ s ∈ a, s ≠ s₀ → (b.filter (s ⊆ ·)).card = 2)
    (hcol : ∀ t ∈ b, (a.filter (· ⊆ t)).card = 2) : False := by
  have eq : ∑ s ∈ a, (b.filter (s ⊆ ·)).card = ∑ t ∈ b, (a.filter (· ⊆ t)).card := by
    simp only [card_filter]
    exact sum_comm
  have hrest : ∑ s ∈ a.erase s₀, (b.filter (s ⊆ ·)).card = (a.erase s₀).card * 2 :=
    sum_const_nat fun s hs => hrow s (mem_of_mem_erase hs) (mem_erase.mp hs).1
  rw [← add_sum_erase _ _ hs₀, hone, hrest, sum_const_nat hcol] at eq
  omega

section Preferences
variable {ι T L : Type} [LinearOrder L] (r : ι → T → L)

/-- Index `i` ranks `x` at least as high as every member of `s`. -/
private def Sees (s : Finset T) (i : ι) (x : T) : Prop := ∀ y ∈ s, r i y ≤ r i x

/-- No point is ranked strictly below every index's favorite in `s`. -/
private def Good (s : Finset T) : Prop := ∀ x, ∃ i, Sees r s i x

private def Alone (s : Finset T) (i : ι) (x : T) : Prop :=
  Sees r s i x ∧ ∀ j, Sees r s j x → j = i

/-- Even without `i`, every member of `s` is someone's favorite. -/
private def Free (s : Finset T) (i : ι) : Prop :=
  ∀ y ∈ s, ∃ j, j ≠ i ∧ Sees r s j y

variable {r} {s : Finset T}

private theorem sees_unique (hi : ∀ i, Function.Injective (r i)) {i : ι} {x y : T}
    (hx : x ∈ s) (hy : y ∈ s) (h : Sees r s i x) (h' : Sees r s i y) : x = y :=
  hi i (le_antisymm (h' x hx) (h y hy))

/-- In a full set, each member has a unique index witnessing optimality. -/
private theorem full_alone [Fintype ι] (hi : ∀ i, Function.Injective (r i))
    (hs : Good r s) (hc : s.card = Fintype.card ι) {x : T} (hx : x ∈ s) :
    ∃ i, Alone r s i x := by
  choose f hf using hs
  have hinj : Set.InjOn f ↑s := by
    intro y hy z hz he
    exact sees_unique hi hy hz (hf y) (he.symm ▸ hf z)
  have hsur := surjOn_of_injOn_of_card_le f (s := s) (t := univ)
    (fun _ _ => mem_univ _) hinj (by rw [card_univ, hc])
  refine ⟨f x, hf x, fun j hj => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hsur (mem_univ j)
  exact congrArg f (sees_unique hi hy hx (hf y) hj)

variable [DecidableEq T]

private theorem sees_insert {x y : T} {i : ι} :
    Sees r (insert x s) i y ↔ r i x ≤ r i y ∧ Sees r s i y := by
  simp [Sees]

private theorem alone_insert {x : T} {i : ι} :
    Alone r (insert x s) i x ↔ Alone r s i x := by
  simp only [Alone, sees_insert, le_refl, true_and]

variable [Fintype T]

private def additions (r : ι → T → L) (s : Finset T) : Finset T := by
  classical
  exact univ.filter fun x => x ∉ s ∧ Good r (insert x s)

private theorem mem_additions {x : T} :
    x ∈ additions r s ↔ x ∉ s ∧ Good r (insert x s) := by
  classical
  simp [additions]

/-- Among points seen by `i` alone, add the one ranked lowest by `i`. -/
private theorem unique_addition (hi : ∀ i, Function.Injective (r i))
    (hs : Good r s) {i : ι} (hf : Free r s i) (hex : ∃ x, Alone r s i x) :
    ∃! x, x ∈ additions r s ∧ Alone r s i x := by
  classical
  let v := univ.filter (Alone r s i)
  have hv (x : T) : x ∈ v ↔ Alone r s i x := by simp [v]
  obtain ⟨u, hu⟩ := hex
  obtain ⟨x, hx, hmin⟩ := exists_min_image v (r i) ⟨u, (hv u).mpr hu⟩
  have ax := (hv x).mp hx
  refine ⟨x, ⟨mem_additions.mpr ⟨?_, ?_⟩, ax⟩, ?_⟩
  · intro h
    obtain ⟨j, hj, hy⟩ := hf x h
    exact hj (ax.2 j hy)
  · intro y
    by_cases h : ∃ j, j ≠ i ∧ Sees r s j y
    · obtain ⟨j, hj, hy⟩ := h
      refine ⟨j, sees_insert.mpr ⟨?_, hy⟩⟩
      by_contra! hlt
      exact hj (ax.2 j fun z hz => (hy z hz).trans hlt.le)
    · have hji : ∀ j, Sees r s j y → j = i := fun j hj =>
        by_contra fun ne => h ⟨j, ne, hj⟩
      obtain ⟨j, hj⟩ := hs y
      have hy : Sees r s i y := hji j hj ▸ hj
      exact ⟨i, sees_insert.mpr ⟨hmin y ((hv y).mpr ⟨hy, hji⟩), hy⟩⟩
  · rintro y ⟨hy, ay⟩
    obtain ⟨j, hj⟩ := (mem_additions.mp hy).2 x
    obtain ⟨hle, hsee⟩ := sees_insert.mp hj
    have := ax.2 j hsee
    subst j
    exact hi i (le_antisymm hle (hmin y ((hv y).mpr ay)))

private theorem addition_free [Fintype ι] (hi : ∀ i, Function.Injective (r i))
    (hc : s.card + 1 = Fintype.card ι) {x : T} (hx : x ∈ additions r s) :
    ∃ i, Alone r s i x ∧ Free r s i := by
  obtain ⟨hn, hg⟩ := mem_additions.mp hx
  obtain ⟨i, ha⟩ := full_alone hi hg (by rw [card_insert_of_notMem hn, hc]) (mem_insert_self x s)
  refine ⟨i, alone_insert.mp ha, fun y hy => ?_⟩
  obtain ⟨j, hj⟩ := hg y
  refine ⟨j, ?_, (sees_insert.mp hj).2⟩
  rintro rfl
  exact hn ((sees_unique hi (mem_insert_self x s) (mem_insert_of_mem hy) ha.1 hj).symm ▸ hy)

/-- A codimension-one set has two free indices, corresponding to the two
    indices that share a favorite. Each determines one extension. -/
private theorem two_additions [Fintype ι] (hi : ∀ i, Function.Injective (r i))
    (hs : Good r s) (hc : s.card + 1 = Fintype.card ι) (hne : s.Nonempty)
    (hex : ∀ i, ∃ x, Alone r s i x) : (additions r s).card = 2 := by
  classical
  choose f hf hmax using fun i => exists_max_image s (r i) hne
  have he (i : ι) (y : T) (hy : y ∈ s) : f i = y ↔ Sees r s i y := by
    constructor
    · rintro rfl
      exact hmax i
    · exact sees_unique hi (hf i) hy (hmax i)
  have hsur : Set.SurjOn f ↑(univ : Finset ι) ↑s := by
    intro y hy
    obtain ⟨i, h⟩ := hs y
    exact ⟨i, mem_univ _, (he i y hy).mpr h⟩
  obtain ⟨p, _, q, _, hpq, hdel⟩ := two_deletions f (fun i _ => hf i) hsur
    (by rw [card_univ, hc])
  have hfree (i : ι) : Free r s i ↔ i = p ∨ i = q := by
    rw [← hdel i (mem_univ _)]
    constructor
    · intro h y hy
      obtain ⟨j, hj, hsee⟩ := h y hy
      exact ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, (he j y hy).mpr hsee⟩
    · intro h y hy
      obtain ⟨j, hj, hxy⟩ := h hy
      exact ⟨j, (mem_erase.mp hj).1, (he j y hy).mp hxy⟩
  obtain ⟨x, ⟨hx, ax⟩, ux⟩ := unique_addition hi hs ((hfree p).mpr (.inl rfl)) (hex p)
  obtain ⟨y, ⟨hy, ay⟩, uy⟩ := unique_addition hi hs ((hfree q).mpr (.inr rfl)) (hex q)
  refine card_eq_two.mpr ⟨x, y, ?_, ?_⟩
  · rintro rfl
    exact hpq (ay.2 p ax.1)
  · ext z
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hz
      obtain ⟨i, ha, h⟩ := addition_free hi hc hz
      rcases (hfree i).mp h with rfl | rfl
      · exact Or.inl (ux z ⟨hz, ha⟩)
      · exact Or.inr (uy z ⟨hz, ha⟩)
    · rintro (rfl | rfl) <;> assumption

end Preferences

section Counting
variable {ι T L : Type} [LinearOrder L] [Fintype T]

/-- Good sets of a fixed size whose colors cover `b`. -/
private def layer (r : ι → T → L) (f : T → ι) (b : Finset ι) (n : ℕ) : Finset (Finset T) := by
  classical
  exact univ.filter fun s => Good r s ∧ s.card = n ∧ Set.SurjOn f ↑s ↑b

variable {r : ι → T → L} {f : T → ι} {b : Finset ι} {n : ℕ} {s : Finset T}

private theorem mem_layer :
    s ∈ layer r f b n ↔ Good r s ∧ s.card = n ∧ Set.SurjOn f ↑s ↑b := by
  classical
  simp [layer]

variable [DecidableEq T]

private theorem count_above (r : ι → T → L) (hc : s.card + 1 = n)
    (hs : Set.SurjOn f ↑s ↑b) :
    ((layer r f b n).filter (s ⊆ ·)).card = (additions r s).card := by
  symm
  refine card_bij (fun x _ => insert x s) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hn, hg⟩ := mem_additions.mp hx
    refine mem_filter.mpr ⟨mem_layer.mpr ⟨hg, (card_insert_of_notMem hn).trans hc, ?_⟩,
      subset_insert _ _⟩
    intro i hi
    obtain ⟨y, hy, h⟩ := hs hi
    exact ⟨y, mem_insert_of_mem hy, h⟩
  · intro x hx y _ he
    exact (Finset.insert_inj (mem_additions.mp hx).1).mp he
  · intro t ht
    obtain ⟨hl, hsub⟩ := mem_filter.mp ht
    obtain ⟨hg, ht', _⟩ := mem_layer.mp hl
    obtain ⟨x, hx, rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub, hc.trans ht'.symm⟩
    exact ⟨x, mem_additions.mpr ⟨hx, hg⟩, rfl⟩

private theorem count_below (hg : Good r s) (hc : s.card = b.card + 1)
    (hm : Set.MapsTo f ↑s ↑b) (hs : Set.SurjOn f ↑s ↑b) :
    ((layer r f b b.card).filter (· ⊆ s)).card = 2 := by
  obtain ⟨p, hp, q, hq, hpq, hdel⟩ := two_deletions f hm hs hc
  have lower (x : T) (hx : x ∈ s) (he : x = p ∨ x = q) :
      s.erase x ∈ (layer r f b b.card).filter (· ⊆ s) := by
    refine mem_filter.mpr ⟨mem_layer.mpr ⟨?_, ?_, (hdel x hx).mpr he⟩, erase_subset _ _⟩
    · intro y
      obtain ⟨i, h⟩ := hg y
      exact ⟨i, fun z hz => h z (mem_of_mem_erase hz)⟩
    · rw [card_erase_of_mem hx, hc, Nat.add_sub_cancel]
  refine card_eq_two.mpr ⟨s.erase p, s.erase q, mt (erase_inj s hp).mp hpq, ?_⟩
  ext t
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ht
    obtain ⟨hl, hsub⟩ := mem_filter.mp ht
    obtain ⟨_, ht', hsur⟩ := mem_layer.mp hl
    obtain ⟨x, hx, he⟩ := exists_eq_insert_iff.mpr ⟨hsub, by rw [ht', hc]⟩
    have hxs : x ∈ s := he ▸ mem_insert_self x t
    have he' : s.erase x = t := by rw [← he, erase_insert hx]
    rcases (hdel x hxs).mp (he'.symm ▸ hsur) with rfl | rfl
    · exact Or.inl he'.symm
    · exact Or.inr he'.symm
  · rintro (rfl | rfl)
    · exact lower p hp (.inl rfl)
    · exact lower q hq (.inr rfl)

end Counting

/-- Add a formal point for each index, ranked first by that index and below
    every ordinary point by the others. Only the face consisting of all formal
    points except the distinguished one has a single extension. -/
private theorem rainbow {ι A L : Type} [Fintype ι] [Nonempty ι] [Fintype A] [Nonempty A]
    [LinearOrder L] (r : ι → ι ⊕ A → L) (hi : ∀ i, Function.Injective (r i))
    (ht : ∀ i x, x ≠ .inl i → r i x < r i (.inl i))
    (hb : ∀ i j, i ≠ j → ∀ a, r i (.inl j) < r i (.inr a))
    (f : ι ⊕ A → ι) (hf : ∀ i, f (.inl i) = i) :
    ∃ s, Good r s ∧ ∀ i, ∃ x ∈ s, f x = i := by
  classical
  let c := Classical.arbitrary ι
  let b := univ.erase c
  let d : ι → ι ⊕ A := Sum.inl
  let s₀ := b.image d
  have hbc : b.card + 1 = Fintype.card ι := (card_erase_add_one (mem_univ c)).trans card_univ
  have hsize : s₀.card = b.card := card_image_of_injective _ Sum.inl_injective
  have hd (i : ι) (hne : i ≠ c) : d i ∈ s₀ :=
    mem_image_of_mem _ (mem_erase.mpr ⟨hne, mem_univ i⟩)
  have top (i : ι) : Sees r s₀ i (d i) := by
    intro y _
    by_cases he : y = d i
    · exact le_of_eq (congrArg (r i) he)
    · exact (ht i y he).le
  have sees (a : A) : Sees r s₀ c (.inr a) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact (hb c j (mem_erase.mp hj).1.symm a).le
  have good : Good r s₀ := by
    rintro (i | a)
    · exact ⟨i, top i⟩
    · exact ⟨c, sees a⟩
  have sur : Set.SurjOn f ↑s₀ ↑b := fun i h => ⟨d i, mem_image_of_mem _ h, hf i⟩
  have only (x : ι ⊕ A) (hx : x ∉ s₀) (i : ι) (h : Sees r s₀ i x) : i = c := by
    by_contra hn
    have ne : x ≠ d i := fun he => hx (he.symm ▸ hd i hn)
    exact (ht i x ne).not_ge (h (d i) (hd i hn))
  have one : (additions r s₀).card = 1 := by
    have free : Free r s₀ c := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      exact ⟨j, (mem_erase.mp hj).1, top j⟩
    let a := Classical.arbitrary A
    have na : Sum.inr a ∉ s₀ := by simp [s₀, d]
    obtain ⟨x, hx, hu⟩ := unique_addition hi good free ⟨.inr a, sees a, only _ na⟩
    refine card_eq_one.mpr ⟨x, ?_⟩
    ext y
    rw [Finset.mem_singleton]
    constructor
    · intro hy
      obtain ⟨i, ha, _⟩ := addition_free hi (by rw [hsize, hbc]) hy
      exact hu y ⟨hy, only y (mem_additions.mp hy).1 i ha.1 ▸ ha⟩
    · rintro rfl
      exact hx.1
  -- Require all colors except `c`. If no cell has `c`, every cell has two
  -- eligible faces, whereas the face `s₀` makes the incidence count odd.
  let faces := layer r f b b.card
  let cells := layer r f b (Fintype.card ι)
  suffices ∃ s ∈ cells, ∃ x ∈ s, f x = c by
    obtain ⟨s, hs, hx⟩ := this
    obtain ⟨hg, _, hsur⟩ := mem_layer.mp hs
    refine ⟨s, hg, fun i => ?_⟩
    by_cases he : i = c
    · exact he.symm ▸ hx
    · exact hsur (mem_erase.mpr ⟨he, mem_univ i⟩)
  by_contra! hbad
  refine parity faces cells (mem_layer.mpr ⟨good, hsize, sur⟩) ?_ ?_ ?_
  · exact (count_above r (by rw [hsize, hbc]) sur).trans one
  · intro s hs hn
    obtain ⟨hg, hc, hsur⟩ := mem_layer.mp hs
    have hcard : s.card + 1 = Fintype.card ι := by rw [hc, hbc]
    have real : ∃ a : A, Sum.inr a ∈ s := by
      by_contra! hno
      apply hn
      symm
      refine eq_of_subset_of_card_le ?_ (by rw [hc, hsize])
      intro y hy
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hy
      obtain ⟨x, hx, he⟩ := hsur hi'
      cases x with
      | inl j => rw [hf] at he; subst j; exact hx
      | inr a => exact (hno a hx).elim
    obtain ⟨a, ha⟩ := real
    refine (count_above r hcard hsur).trans (two_additions hi hg hcard ⟨_, ha⟩ ?_)
    intro i
    obtain ⟨j, hj⟩ := hg (d i)
    have hu (k : ι) (hk : Sees r s k (d i)) : k = i := by
      by_contra hne
      exact (hb k i hne a).not_ge (hk _ ha)
    exact ⟨d i, hu j hj ▸ hj, hu⟩
  · intro t ht'
    obtain ⟨hg, hc, hsur⟩ := mem_layer.mp ht'
    exact count_below hg (hc.trans hbc.symm)
      (fun x hx => mem_erase.mpr ⟨hbad t ht' x hx, mem_univ _⟩) hsur

section Simplex
variable {ι : Type} [Fintype ι]

private def simplex (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

private theorem simplex_le {x : ι → ℝ} (hx : x ∈ simplex ι) (i : ι) : x i ≤ 1 :=
  (single_le_sum (f := x) (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2

private theorem compact_simplex : IsCompact (simplex ι) := by
  have he : simplex ι = {x : ι → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} ∩
      {x | ∑ i, x i = 1} := by
    ext x
    exact ⟨fun hx => ⟨fun i => ⟨hx.1 i, simplex_le hx i⟩, hx.2⟩,
      fun hx => ⟨fun i => (hx.1 i).1, hx.2⟩⟩
  rw [he]
  exact (isCompact_pi_infinite (s := fun _ : ι => Set.Icc (0 : ℝ) 1)
    (fun _ => isCompact_Icc)).inter_right
    (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)

private def vertex [DecidableEq ι] (i : ι) : simplex ι :=
  ⟨fun j => if j = i then 1 else 0, by
    constructor
    · intro j
      by_cases h : j = i <;> simp [h]
    · simp⟩

/-- On a finite sample containing the vertices, the cover gives a point of
    each color. Every sample point dominates all of these in some positive
    coordinate. The second component of the rank only breaks ties. -/
private theorem finite_sample [Nonempty ι] {A : Type} [Fintype A] [Nonempty A]
    (v : A → simplex ι) (f : A → ι) (hpos : ∀ a, 0 < (v a).val (f a))
    (hvert : ∀ i, ∃ a, ∀ j, j ≠ i → (v a).val j = 0) :
    ∃ g : ι → A, (∀ i, f (g i) = i) ∧
      ∀ a, ∃ i, 0 < (v a).val i ∧ ∀ j, (v (g j)).val i ≤ (v a).val i := by
  classical
  let score : ι → ι ⊕ A → ℝ := fun i =>
    Sum.elim (fun j => if j = i then 2 else -1) (fun a => (v a).val i)
  let e := Fintype.equivFin (ι ⊕ A)
  let r := fun i x => toLex (score i x, e x)
  have hinj (i : ι) : Function.Injective (r i) := by
    intro x y h
    exact e.injective (congrArg Prod.snd (toLex.injective h))
  have strict (i : ι) {x y : ι ⊕ A} (h : score i x < score i y) : r i x < r i y :=
    Prod.Lex.toLex_lt_toLex.mpr (.inl h)
  have top (i : ι) (x : ι ⊕ A) (hx : x ≠ .inl i) : r i x < r i (.inl i) := by
    apply strict
    cases x with
    | inl j =>
      have ne : j ≠ i := fun h => hx (congrArg Sum.inl h)
      simp only [score, Sum.elim_inl, ite_eq_right ne, ↓reduceIte]
      exact (neg_lt_zero.mpr zero_lt_one).trans zero_lt_two
    | inr a =>
      simp only [score, Sum.elim_inl, Sum.elim_inr, ↓reduceIte]
      exact (simplex_le (v a).property i).trans_lt one_lt_two
  have low (i j : ι) (h : i ≠ j) (a : A) : r i (.inl j) < r i (.inr a) := by
    apply strict
    simp only [score, Sum.elim_inl, Sum.elim_inr, ite_eq_right h.symm]
    exact (neg_lt_zero.mpr zero_lt_one).trans_le ((v a).property.1 i)
  obtain ⟨s, hg, hcolors⟩ := rainbow r hinj top low (Sum.elim id f) (fun _ => rfl)
  have witness (a : A) : ∃ i, (∃ b, Sum.inr b ∈ s ∧ f b = i) ∧
      0 < (v a).val i ∧ ∀ b, Sum.inr b ∈ s → (v b).val i ≤ (v a).val i := by
    obtain ⟨i, hi⟩ := hg (.inr a)
    have le (b : A) (hb : Sum.inr b ∈ s) : (v b).val i ≤ (v a).val i :=
      le_of_not_gt fun h => (strict i (x := .inr a) (y := .inr b) h).not_ge (hi _ hb)
    obtain ⟨x, hx, he⟩ := hcolors i
    cases x with
    | inl j =>
      change j = i at he
      subst j
      exact ((top i (.inr a) (by simp)).not_ge (hi _ hx)).elim
    | inr b =>
      change f b = i at he
      have hp : 0 < (v b).val i := he ▸ hpos b
      exact ⟨i, ⟨b, hx, he⟩, hp.trans_le (le b hx), le⟩
  have all (i : ι) : ∃ b, Sum.inr b ∈ s ∧ f b = i := by
    obtain ⟨a, ha⟩ := hvert i
    obtain ⟨j, hj, hp, _⟩ := witness a
    have he : j = i := by_contra fun hn => hp.ne' (ha j hn)
    exact he ▸ hj
  choose g hmem hlabel using all
  refine ⟨g, hlabel, fun a => ?_⟩
  obtain ⟨i, _, hp, hle⟩ := witness a
  exact ⟨i, hp, fun j => hle (g j) (hmem j)⟩

/-- A test defeats a tuple of representatives if every positive coordinate
    of the test is strictly exceeded by some representative. -/
private def defeats (y : simplex ι) : Set (ι → ι → ℝ) :=
  {x | ∀ i, y.val i = 0 ∨ ∃ j, y.val i < x j i}

private theorem open_defeats (y : simplex ι) : IsOpen (defeats y) := by
  have he : defeats y = ⋂ i, {x : ι → ι → ℝ | y.val i = 0 ∨ ∃ j, y.val i < x j i} := by
    ext x
    simp [defeats]
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  by_cases h : y.val i = 0
  · simp [h]
  · simp only [h, false_or, Set.ofPred_exists]
    exact isOpen_iUnion fun j => isOpen_lt continuous_const
      ((continuous_apply i).comp (continuous_apply j))

/-- Normalize the coordinatewise maximum of two distinct representatives.
    Its mass before normalization is strictly greater than one. -/
private theorem defeats_pair {x : ι → ι → ℝ} (hx : ∀ j, x j ∈ simplex ι)
    {j k i : ι} (hlt : x j i < x k i) : ∃ y : simplex ι, x ∈ defeats y := by
  let m := fun l => max (x j l) (x k l)
  have h0 (l : ι) : 0 ≤ m l := ((hx j).1 l).trans (le_max_left _ _)
  have hsum : 1 < ∑ l, m l := calc
    1 = ∑ l, x j l := (hx j).2.symm
    _ < ∑ l, m l := sum_lt_sum (fun _ _ => le_max_left _ _)
        ⟨i, mem_univ _, hlt.trans_le (le_max_right _ _)⟩
  have hp := zero_lt_one.trans hsum
  let y : simplex ι := ⟨fun l => m l / ∑ t, m t,
    fun l => div_nonneg (h0 l) hp.le, by rw [← sum_div, div_self hp.ne']⟩
  refine ⟨y, fun l => ?_⟩
  change m l / (∑ t, m t) = 0 ∨ ∃ a, m l / (∑ t, m t) < x a l
  rcases (h0 l).eq_or_lt with he | h
  · exact Or.inl (by rw [← he, zero_div])
  · have hh := div_lt_self h hsum
    rcases lt_max_iff.mp hh with hj | hk
    · exact Or.inr ⟨j, hj⟩
    · exact Or.inr ⟨k, hk⟩

end Simplex

/-- Finite KKM for a closed cover with a positive-coordinate witness. -/
theorem kkm {ι : Type} [Fintype ι] [Nonempty ι] (C : ι → Set (ι → ℝ))
    (hc : ∀ i, IsClosed (C i))
    (cover : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∃ i, 0 < x i ∧ x ∈ C i) :
    ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, x ∈ C i := by
  classical
  by_contra no
  let K := {x : ι → ι → ℝ | ∀ i, x i ∈ simplex ι ∩ C i}
  have hK : IsCompact K := isCompact_pi_infinite (s := fun i => simplex ι ∩ C i)
    (fun i => compact_simplex.inter_right (hc i))
  -- If there is no common point, every tuple is defeated by some test.
  have tests : K ⊆ ⋃ y : simplex ι, defeats y := by
    intro x hx
    apply Set.mem_iUnion.mpr
    have diff : ∃ j k i, x j i < x k i := by
      by_contra! h
      let c := Classical.arbitrary ι
      refine no ⟨x c, (hx c).1.1, (hx c).1.2, fun i => ?_⟩
      have he : x i = x c := funext fun l => le_antisymm (h c i l) (h i c l)
      rw [← he]
      exact (hx i).2
    obtain ⟨j, k, i, h⟩ := diff
    exact defeats_pair (fun a => (hx a).1) h
  -- Finitely many tests suffice, but the finite lemma evades all of them.
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover defeats open_defeats tests
  let S := t ∪ univ.image (vertex (ι := ι))
  have hv (i : ι) : vertex i ∈ S := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  let : Nonempty ↥S := ⟨⟨_, hv (Classical.arbitrary ι)⟩⟩
  let v : ↥S → simplex ι := Subtype.val
  have axes (i : ι) : ∃ a : ↥S, ∀ j, j ≠ i → (v a).val j = 0 :=
    ⟨⟨_, hv i⟩, fun _ h => ite_eq_right h⟩
  choose f hpos hmem using fun a : ↥S => cover (v a).val (v a).property.1 (v a).property.2
  obtain ⟨g, hg, htest⟩ := finite_sample v f hpos axes
  let x := fun i => (v (g i)).val
  have hx : x ∈ K := by
    intro i
    have hm := hmem (g i)
    rw [hg i] at hm
    exact ⟨(v (g i)).property, hm⟩
  obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (ht hx)
  obtain ⟨i, hp, hle⟩ := htest ⟨y, mem_union_left _ hy⟩
  rcases hyx i with he | ⟨j, hj⟩
  · exact hp.ne' he
  · exact hj.not_ge (hle j)

end
end CoverLemma

/-! A supporting score at the upper median of a lottery. -/
namespace MedianVote
open Finset Filter Topology
noncomputable section
variable {X V : Type} [Fintype X] [Fintype V]

def coverProperty (X : Type) [Fintype X] : Prop :=
  ∀ C : X → Set (X → ℝ), (∀ i, IsClosed (C i)) →
    (∀ x : X → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 → ∃ i, 0 < x i ∧ x ∈ C i) →
      ∃ x : X → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, x ∈ C i

def upper (p : X → ℝ) (u : X → ℕ) (r : ℕ) : ℝ :=
  ∑ z ∈ univ.filter (fun z => r ≤ u z), p z

def total (w : V → ℝ) (m : X → V → V) (s : V → V → ℝ) (z : X) : ℝ :=
  ∑ i, w i * s i (m z i)

def approx (u : V → V → ℕ) (m : X → V → V) (k : ℕ) (p : X → ℝ) (i y : V) : ℝ :=
  max 0 (min 1 ((k : ℝ) * (1/2 - upper p (fun z => u i (m z i)) (u i y))))

theorem upper_mono {p : X → ℝ} (hp : ∀ z, 0 ≤ p z) (u : X → ℕ) {a b : ℕ} (h : a ≤ b) :
    upper p u b ≤ upper p u a :=
  sum_le_sum_of_subset_of_nonneg (fun _ hz => mem_filter.mpr
    ⟨mem_univ _, h.trans (mem_filter.mp hz).2⟩)
    (fun z _ _ => hp z)

lemma cover_average (p S : X → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ i, 0 < p i ∧ S i ≤ ∑ j, p j * S j := by
  let b := ∑ j, p j * S j
  obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
    by_contra! h
    have hz := sum_nonpos (s := univ) (fun i _ => h i)
    linarith
  by_contra! h
  have hlt : ∑ j, p j * b < ∑ j, p j * S j := by
    apply sum_lt_sum
    · intro j _
      rcases (hp j).eq_or_lt with e|e
      · simp [← e]
      exact mul_le_mul_of_nonneg_left (h j e).le (hp j)
    · exact ⟨i, mem_univ _, mul_lt_mul_of_pos_left (h i hi) hi⟩
  rw [← Finset.sum_mul, hs, one_mul] at hlt
  exact lt_irrefl b hlt

lemma at_scale (rule : coverProperty X) (w : V → ℝ) (u : V → V → ℕ) (m : X → V → V) (k : ℕ) :
    ∃ p : X → ℝ, (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧
      ∀ x, total w m (approx u m k p) x ≤ ∑ z, p z * total w m (approx u m k p) z := by
  let S := fun (p : X → ℝ) z => total w m (approx u m k p) z
  have c (z : X) : Continuous (fun p => S p z) := by
    unfold S total approx upper
    fun_prop
  apply rule (fun i => {p | S p i ≤ ∑ j, p j * S p j})
  · intro i
    exact isClosed_le (c i) (continuous_finsetSum _ fun j _ => (continuous_apply j).mul (c j))
  exact fun p hp hs => cover_average p (S p) hp hs

structure Supports (u : V → V → ℕ) (m : X → V → V) (p : X → ℝ) (s : V → V → ℝ) : Prop where
  nn : ∀ i y, 0 ≤ s i y
  le : ∀ i y, s i y ≤ 1
  eq : ∀ i y b, u i y = u i b → s i y = s i b
  top : ∀ i y, upper p (fun z => u i (m z i)) (u i y) < 1/2 → s i y = 1
  bot : ∀ i y, 1/2 < upper p (fun z => u i (m z i)) (u i y) → s i y = 0

lemma score_exists (rule : coverProperty X) (w : V → ℝ) (u : V → V → ℕ) (m : X → V → V) :
    ∃ (p : X → ℝ) (s : V → V → ℝ), (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1 ∧ Supports u m p s ∧
      ∀ x, total w m s x ≤ ∑ z, p z * total w m s z := by
  choose a ha hsum hstep using (at_scale rule w u m)
  let b := fun k => approx u m k (a k)
  have bounded (k : ℕ) : (a k,b k) ∈
      Set.Icc (0 : X → ℝ) 1 ×ˢ Set.Icc (0 : V → V → ℝ) 1 := by
    refine ⟨⟨ha k, fun z => ?_⟩, ⟨fun i j => le_max_left _ _, fun i j => ?_⟩⟩
    · exact (single_le_sum (f := a k) (fun i _ => ha k i) (mem_univ z)).trans_eq (hsum k)
    · exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨⟨p,s⟩, hm, φ, hφ, hh⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq bounded
  have hp : Tendsto (fun n => a (φ n)) atTop (𝓝 p) := hh.fst_nhds
  have hs : Tendsto (fun n => b (φ n)) atTop (𝓝 s) := hh.snd_nhds
  have hU (i y : V) : Tendsto (fun n => upper (a (φ n)) (fun z => u i (m z i)) (u i y)) atTop
      (𝓝 (upper p (fun z => u i (m z i)) (u i y))) :=
    tendsto_finsetSum _ (fun z _ => hp.apply_nhds z)
  have hS (z : X) : Tendsto (fun n => total w m (b (φ n)) z) atTop (𝓝 (total w m s z)) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((hs.apply_nhds i).apply_nhds (m z i))
  refine ⟨p, s, hm.1.1, ?_, ⟨hm.2.1, hm.2.2, ?_, ?_, ?_⟩, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finsetSum univ fun i _ => hp.apply_nhds i) tendsto_const_nhds
      (Eventually.of_forall fun n => hsum (φ n))
  · intro i y z e
    apply tendsto_nhds_unique_of_eventuallyEq ((hs.apply_nhds i).apply_nhds y)
      ((hs.apply_nhds i).apply_nhds z)
    exact Eventually.of_forall fun _ => by simp only [b, approx, e]
  · intro i y hy
    apply tendsto_nhds_unique_of_eventuallyEq ((hs.apply_nhds i).apply_nhds y) tendsto_const_nhds
    obtain ⟨q, hq, hq'⟩ := exists_between hy
    have hk : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
    have hz := hk.const_mul_atTop (sub_pos.mpr hq')
    filter_upwards [(hU i y).eventually (gt_mem_nhds hq), hz.eventually (eventually_ge_atTop 1)] with n hn hr
    change max 0 (min 1 ((φ n : ℝ) * (1/2 - upper (a (φ n)) (fun z => u i (m z i)) (u i y)))) = 1
    rw [mul_comm] at hr
    rw [min_eq_left (hr.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hn.le _) (by positivity))),
      max_eq_right zero_le_one]
  · intro i y hy
    apply tendsto_nhds_unique_of_eventuallyEq ((hs.apply_nhds i).apply_nhds y) tendsto_const_nhds
    filter_upwards [(hU i y).eventually (lt_mem_nhds hy)] with n hn
    exact max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (φ n)) (sub_nonpos.mpr hn.le)))
  · intro x
    exact le_of_tendsto_of_tendsto' (hS x)
      (tendsto_finsetSum _ fun z _ => (hp.apply_nhds z).mul (hS z)) (fun n => hstep (φ n) x)

end
end MedianVote

/-! Split the mass of any tie at the upper median. The lower half scores zero.
An alternative strictly better than an upper slot scores one. -/
namespace MedianVote
open Finset
noncomputable section
variable {X V : Type} [Fintype X]

lemma cutoff (p : X → ℝ) (ht : ∑ z, p z = 1) (r : X → ℕ) :
    ∃ c, (1:ℝ)/2 ≤ upper p r c ∧ upper p r (c+1) < 1/2 := by
  classical
  let d := univ.sup r
  have e : ∃ k : ℕ, upper p r (k+1) < 1/2 := by
    have h : ∀ z, ¬ (d+1 ≤ r z) := fun z => Nat.not_succ_le_self d ∘ (fun h => h.trans (le_sup (f := r) (mem_univ z)))
    exact ⟨d, by simp [upper,h]⟩
  refine ⟨Nat.find e, ?_, Nat.find_spec e⟩
  cases hn : Nat.find e with
  | zero => simp [upper, ht]; norm_num
  | succ k => exact le_of_not_gt (Nat.find_min e (show k < Nat.find e by omega))

lemma halve (p : X → ℝ) (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1) (r : X → ℕ) :
    ∃ g : X → Bool → ℝ, (∀ z b, 0 ≤ g z b) ∧ (∀ z, ∑ b, g z b = 1) ∧
      (∀ b, ∑ z, p z * g z b = 1/2) ∧
      (∀ z, 0 < g z true → upper p r (r z + 1) < 1/2) ∧
      (∀ z, 0 < p z → 0 < g z false → 1/2 < upper p r (r z)) := by
  obtain ⟨c,hc,hd⟩ := cutoff p ht r
  let a := upper p r c
  let b := upper p r (c+1)
  let f := (1/2-b)/(a-b)
  change 1/2 ≤ a at hc
  change b < 1/2 at hd
  have den : 0 < a-b := by linarith
  have fp : 0 ≤ f := div_nonneg (by linarith) den.le
  have fl : f ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  let u := fun z => (if c+1 ≤ r z then 1-f else 0) + (if c ≤ r z then f else 0)
  have hsum : ∑ z, p z * u z = 1/2 := by
    have h : f * (a-b) = 1/2-b := div_mul_cancel₀ _ den.ne'
    simp only [u, mul_add, mul_ite, mul_zero, sum_add_distrib, ← sum_filter, ← sum_mul]
    change b * (1-f) + a * f = 1/2
    linarith
  refine ⟨fun z i => if i then u z else 1-u z, ?_, ?_, ?_, ?_, ?_⟩
  · intro z i
    have h : 0 ≤ u z ∧ u z ≤ 1 := by
      unfold u
      split_ifs <;> constructor <;> linarith
    cases i
    · exact sub_nonneg.mpr h.2
    · exact h.1
  · intro z
    simp
  · intro i
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one, sum_sub_distrib, ht, hsum]
      norm_num
    · exact hsum
  · intro z hz
    change 0 < u z at hz
    have hz' : c ≤ r z := by
      by_contra! h
      simp [u, h.not_ge, not_lt.mpr h.le] at hz
    exact lt_of_le_of_lt (upper_mono hp r (Nat.succ_le_succ hz')) hd
  · intro z hpos hz
    change 0 < 1 - u z at hz
    by_cases h : c+1 ≤ r z
    · simp [u, show c < r z from h, show c ≤ r z by omega] at hz
    have hz' : r z ≤ c := by omega
    by_cases e : r z = c
    · have lt : f < 1 := by
        simp [u, e] at hz
        linarith
      have he := (div_lt_iff₀ den).mp lt
      change 1/2 < upper p r (r z)
      rw [e]
      change 1/2 < a
      linarith
    · classical
      have hne : z ∉ univ.filter (fun x => c ≤ r x) := by simp; omega
      have hle : p z + a ≤ upper p r (r z) := by
        unfold a upper
        rw [← sum_insert hne]
        apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hp x)
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · simp
        exact mem_filter.mpr ⟨mem_univ _, hz'.trans (mem_filter.mp hx).2⟩
      linarith

end
end MedianVote

/-! Two elementary consequences of Birkhoff's theorem. -/
namespace MedianVote
open Finset Matrix
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def mark (i j : V) : ℝ := if i = j then 1 else 0

def pay (σ : Equiv.Perm V) (f : V → V → ℝ) : ℝ := ∑ i, f i (σ i)

lemma select_perm (M : Matrix V V ℝ) (h : M ∈ doublyStochastic ℝ V) (f : V → V → ℝ) :
    ∃ π : Equiv.Perm V, (∀ i, 0 < M i (π i)) ∧
      (∑ i, ∑ j, M i j * f i j) ≤ pay π f := by
  obtain ⟨p, hp, ht, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic h
  have rep (i j : V) : M i j = ∑ σ, p σ * mark (σ i) j := by
    rw [← he, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, mark]
  obtain ⟨π,hπ,hu⟩ := cover_average p (fun σ => -pay σ f) hp ht
  refine ⟨π, fun i => ?_, ?_⟩
  · rw [rep]
    exact sum_pos' (fun σ _ => mul_nonneg (hp σ) (by unfold mark; split <;> norm_num))
      ⟨π, mem_univ _, by simpa [mark] using hπ⟩
  · simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff] at hu
    apply le_trans _ hu
    simp_rw [rep, Finset.sum_mul]
    rw [show (∑ σ, p σ * pay σ f) = ∑ i, ∑ σ, p σ * f i (σ i) by
      simp only [pay, Finset.mul_sum]; rw [sum_comm]]
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp [mark]

lemma both_ways (σ : Equiv.Perm (V × Bool)) (i j : V) :
    (∑ b, mark (σ (i,b)).1 j) = ∑ c, mark (σ.symm (j,c)).1 i := by
  calc
    _ = ∑ x, (if x.1 = i then mark (σ x).1 j else 0) := by
      rw [Fintype.sum_prod_type]; simp [sum_add_distrib]
    _ = ∑ y, (if y.1 = j then mark (σ.symm y).1 i else 0) := by
      apply Fintype.sum_equiv σ
      intro x
      simp only [Equiv.symm_apply_apply, mark]
      split_ifs <;> rfl
    _ = _ := by rw [Fintype.sum_prod_type]; simp [sum_add_distrib]

def twin (σ : Equiv.Perm (V × Bool)) (i j : V) := ∑ b, mark (σ (i,b)).1 j

lemma twin_row (σ : Equiv.Perm (V × Bool)) (i : V) : (∑ j, twin σ i j) = 2 := by
  unfold twin
  rw [sum_comm]
  simp [mark]

lemma twin_col (σ : Equiv.Perm (V × Bool)) (j : V) : (∑ i, twin σ i j) = 2 := by
  simp_rw [twin, both_ways σ]
  exact twin_row σ.symm j

omit [Fintype V] in
lemma split_aux (a b p q : V) (h : 0 < mark a p + mark b p)
    (k : 0 < mark a q + mark b q - mark p q) :
    (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  have e : a = p ∨ b = p := by
    by_contra! he
    simp [mark,he.1,he.2] at h
  rcases e with e|e
  · left; refine ⟨e.symm, ?_⟩
    rw [e, add_sub_cancel_left] at k
    by_contra hn
    simp [mark, Ne.symm hn] at k
  · right; refine ⟨e.symm, ?_⟩
    rw [e, add_sub_cancel_right] at k
    by_contra hn
    simp [mark, Ne.symm hn] at k

lemma split_perm (σ : Equiv.Perm (V × Bool)) :
    ∃ P Q : Equiv.Perm V,
      (∀ i, (P i = (σ (i,true)).1 ∧ Q i = (σ (i,false)).1) ∨
        (P i = (σ (i,false)).1 ∧ Q i = (σ (i,true)).1)) ∧
      (∀ j, (P.symm j = (σ.symm (j,true)).1 ∧ Q.symm j = (σ.symm (j,false)).1) ∨
        (P.symm j = (σ.symm (j,false)).1 ∧ Q.symm j = (σ.symm (j,true)).1)) := by
  let M : Matrix V V ℝ := Matrix.of fun i j => twin σ i j / 2
  have hn (i j : V) : 0 ≤ twin σ i j :=
    sum_nonneg (fun _ _ => by unfold mark; split <;> norm_num)
  have hM : M ∈ doublyStochastic ℝ V := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => div_nonneg (hn i j) (show (0 : ℝ) ≤ 2 by norm_num), ?_, ?_⟩
    · intro i; simp only [M, of_apply, ← sum_div, twin_row]; norm_num
    · intro j; simp only [M, of_apply, ← sum_div, twin_col]; norm_num
  obtain ⟨P,hP,_⟩ := select_perm M hM 0
  have ph (i : V) : 0 < twin σ i (P i) := by
    have := hP i; unfold M at this; rw [of_apply] at this; linarith
  let N : Matrix V V ℝ := Matrix.of fun i j => twin σ i j - mark (P i) j
  have hN : N ∈ doublyStochastic ℝ V := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨?_, ?_, ?_⟩
    · intro i j
      change 0 ≤ twin σ i j - mark (P i) j
      by_cases hj : P i = j
      · subst j
        have h := ph i
        simp only [twin, Fintype.sum_bool, mark, ↓reduceIte] at h ⊢
        split_ifs at * <;> norm_num at *
      · simpa [mark, hj] using hn i j
    · intro i; norm_num [N, sum_sub_distrib, twin_row, mark]
    · intro j; norm_num [N, sum_sub_distrib, twin_col, mark, ← P.eq_symm_apply]
  obtain ⟨Q,hQ,_⟩ := select_perm N hN 0
  refine ⟨P, Q, ?_, ?_⟩
  · intro i
    have h := ph i
    have k := hQ i
    simp only [N, of_apply, twin, Fintype.sum_bool] at h k
    exact split_aux _ _ _ _ h k
  · intro j
    have h := ph (P.symm j)
    have k := hQ (Q.symm j)
    simp only [N, of_apply, Equiv.apply_symm_apply, twin, both_ways σ, Fintype.sum_bool] at h k
    have he : mark (P (Q.symm j)) j = mark (P.symm j) (Q.symm j) := by
      simp [mark, ← P.eq_symm_apply, eq_comm]
    rw [he] at k
    exact split_aux _ _ _ _ h k

end
end MedianVote

/-! Couple the two halves at the ends of each arc, then round in two stages. -/
namespace MedianVote
open Finset Matrix
noncomputable section
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

structure Tags (p : X → ℝ) (g : V → X → Bool → ℝ) : Prop where
  nn : ∀ i x b, 0 ≤ g i x b
  pair : ∀ i x, ∑ b, g i x b = 1
  balance : ∀ i b, ∑ x, p x * g i x b = 1/2

def liftM (p : X → ℝ) (π : X → Equiv.Perm V) (g : V → X → Bool → ℝ) :
    Matrix (V × Bool) (V × Bool) ℝ := Matrix.of fun i j =>
  ∑ x, if π x i.1 = j.1 then 2 * p x * g i.1 x i.2 * g j.1 x j.2 else 0

omit [Fintype V] in
lemma lift_rev (p : X → ℝ) (π : X → Equiv.Perm V) (g : V → X → Bool → ℝ) (i j : V × Bool) :
    liftM p π g i j = liftM p (fun x => (π x).symm) g j i := by
  apply sum_congr rfl
  intro x _
  simp only [Equiv.symm_apply_eq, eq_comm (a := j.1)]
  split <;> ring

lemma lift_row {p : X → ℝ} (π : X → Equiv.Perm V) {g : V → X → Bool → ℝ}
    (hg : Tags p g) (i : V × Bool) (F : V → ℝ) :
    (∑ j, liftM p π g i j * F j.1) = ∑ x, 2 * p x * g i.1 x i.2 * F (π x i.1) := by
  simp only [liftM, Matrix.of_apply, Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  rw [sum_eq_single (π x i.1)]
  · simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, hg.pair, mul_one]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

lemma lift_ds {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (π : X → Equiv.Perm V)
    {g : V → X → Bool → ℝ} (hg : Tags p g) : liftM p π g ∈ doublyStochastic ℝ (V × Bool) := by
  have h (τ : X → Equiv.Perm V) (i : V × Bool) : ∑ j, liftM p τ g i j = 1 := by
    have he := lift_row τ hg i (fun _ => 1)
    simp only [mul_one, mul_assoc, ← Finset.mul_sum, hg.balance] at he
    linarith
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => ?_, h π, fun j => ?_⟩
  · apply sum_nonneg
    intro x _
    split
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hp x)) (hg.nn _ _ _)) (hg.nn _ _ _)
    · exact le_rfl
  · simp_rw [lift_rev p π g]
    exact h _ j

lemma lift_pay {p : X → ℝ} (π : X → Equiv.Perm V) {g : V → X → Bool → ℝ}
    (hg : Tags p g) (F : V → V → ℝ) :
    (∑ i, ∑ j, liftM p π g i j * F i.1 j.1) = 2 * ∑ x, p x * pay (π x) F := by
  simp_rw [lift_row π hg]
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hg.pair, one_mul, pay, mul_assoc]

omit [Fintype V] in
lemma lift_support {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) {π : X → Equiv.Perm V}
    {g : V → X → Bool → ℝ} (hg : Tags p g) {i j : V × Bool} (h : 0 < liftM p π g i j) :
    ∃ x, 0 < p x ∧ 0 < g i.1 x i.2 ∧ 0 < g j.1 x j.2 ∧ π x i.1 = j.1 := by
  by_contra! hn
  apply h.not_ge
  apply sum_nonpos
  intro x _
  split
  next e =>
    rcases (hp x).eq_or_lt with hz|hz
    · simp [← hz]
    rcases (hg.nn i.1 x i.2).eq_or_lt with ha|ha
    · simp [← ha]
    rcases (hg.nn j.1 x j.2).eq_or_lt with hb|hb
    · simp [← hb]
    exact (hn x hz ha hb e).elim
  · exact le_rfl

lemma round_perm {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (π : X → Equiv.Perm V)
    {g : V → X → Bool → ℝ} (hg : Tags p g) (F : V → V → ℝ) :
    ∃ P Q : Equiv.Perm V, 2 * (∑ x, p x * pay (π x) F) ≤ pay P F + pay Q F ∧
      (∀ i, ∃ t l, (0 < p t ∧ 0 < g i t true) ∧ (0 < p l ∧ 0 < g i l false) ∧
        ((P i = π t i ∧ Q i = π l i) ∨ (P i = π l i ∧ Q i = π t i))) ∧
      (∀ j, ∃ t l, (0 < p t ∧ 0 < g j t true) ∧ (0 < p l ∧ 0 < g j l false) ∧
        ((P.symm j = (π t).symm j ∧ Q.symm j = (π l).symm j) ∨
         (P.symm j = (π l).symm j ∧ Q.symm j = (π t).symm j))) := by
  obtain ⟨σ,hσ,hf⟩ := select_perm _ (lift_ds hp π hg) (fun i j => F i.1 j.1)
  obtain ⟨P,Q,hrow,hcol⟩ := split_perm σ
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · rw [← lift_pay π hg F]
    apply hf.trans_eq
    unfold pay
    rw [Fintype.sum_prod_type, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Fintype.sum_bool]
    rcases hrow i with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    · rw [a,b,add_comm]
  · intro i
    obtain ⟨t,ht,gt,_,et⟩ := lift_support hp hg (hσ (i,true))
    obtain ⟨l,hl,gl,_,el⟩ := lift_support hp hg (hσ (i,false))
    refine ⟨t,l,⟨ht,gt⟩,⟨hl,gl⟩,?_⟩
    simpa only [← et, ← el] using hrow i
  · intro j
    have hs (b : Bool) : 0 < liftM p (fun x => (π x).symm) g (j,b) (σ.symm (j,b)) := by
      have := hσ (σ.symm (j,b))
      rwa [Equiv.apply_symm_apply, lift_rev] at this
    obtain ⟨t,ht,gt,_,et⟩ := lift_support hp hg (hs true)
    obtain ⟨l,hl,gl,_,el⟩ := lift_support hp hg (hs false)
    refine ⟨t,l,⟨ht,gt⟩,⟨hl,gl⟩,?_⟩
    simpa only [← et, ← el] using hcol j

end
end MedianVote

/-! A bipartite matching can be padded to a permutation. Read forward on one side
and backward on the other. Fixed points represent unpaired vertices. -/
namespace MedianVote
open Finset Reserve.W20.PopularMarriage
noncomputable section
variable {n : ℕ} (I : Instance n)

def OK (P : Equiv.Perm (Fin n)) : Prop := ∀ i, P i = i ∨ I.adjacent i (P i) = true

abbrev Plan := {P : Equiv.Perm (Fin n) // OK I P}

instance : Nonempty (Plan I) := ⟨⟨Equiv.refl _, fun _ => Or.inl rfl⟩⟩

instance : Fintype (Plan I) := by classical exact Fintype.ofFinite _

def mate (P : Equiv.Perm (Fin n)) (i : Fin n) : Fin n := if I.side i then P i else P.symm i

def readPlan (P : Equiv.Perm (Fin n)) : Matching n := fun i =>
  if mate I P i = i then none else some (mate I P i)

def worth (i j : Fin n) : ℕ := if j = i then 0 else I.rank i j + 1

lemma legal (P : Equiv.Perm (Fin n)) (hP : OK I P) : Valid I (readPlan I P) := by
  intro i j h
  unfold readPlan at h
  split at h
  · contradiction
  next ne =>
    have eq := Option.some.inj h
    subst j
    have hstep : I.adjacent i (mate I P i) = true := by
      unfold mate at ne ⊢
      split_ifs at ne ⊢
      next => exact (hP i).resolve_left ne
      next =>
        have he := hP (P.symm i)
        rw [Equiv.apply_symm_apply] at he
        rw [I.symmetric]
        exact he.resolve_left (Ne.symm ne)
    refine ⟨hstep, ?_⟩
    have flip := I.bipartite _ _ hstep
    have inv : mate I P (mate I P i) = i := by
      cases h : I.side i <;> cases e : I.side (mate I P i) <;> try exact (flip (h.trans e.symm)).elim
      · unfold mate at e ⊢
        simp only [h, Bool.false_eq_true, ↓reduceIte] at e ⊢
        simp [e]
      · unfold mate at e ⊢
        simp only [h, ↓reduceIte] at e ⊢
        simp [e]
    simp [readPlan, inv, Ne.symm ne]

lemma utility_read (P : Equiv.Perm (Fin n)) (i : Fin n) :
    utility I (readPlan I P) i = worth I i (mate I P i) := by
  by_cases h : mate I P i = i <;> simp [readPlan, utility, worth, h]

lemma encode (M : Matching n) (hm : Valid I M) :
    ∃ x : Plan I, ∀ i, utility I M i = worth I i (mate I x.val i) := by
  let f := fun i => (M i).getD i
  have hf : Function.Involutive f := by
    intro i
    cases h : M i with
    | none => simp [f,h]
    | some j => simp [f,h,(hm i j h).2]
  let P : Equiv.Perm (Fin n) := ⟨f, f, hf, hf⟩
  have hok : OK I P := by
    intro i
    change f i = i ∨ I.adjacent i (f i) = true
    cases h : M i with
    | none => left; simp [f,h]
    | some j => right; simpa [f,h] using (hm i j h).1
  refine ⟨⟨P,hok⟩, fun i => ?_⟩
  have he : mate I P i = f i := by unfold mate; split <;> rfl
  change utility I M i = worth I i (mate I P i)
  rw [he]
  cases h : M i with
  | none => simp [utility,h,f,worth]
  | some j =>
    have hj : j ≠ i := fun e => I.bipartite _ _ (hm i j h).1 (congrArg I.side e.symm)
    simp [utility,h,f,worth,hj]

def wt (i : Fin n) : ℝ := I.weight i

def arc (w : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  (if I.side i then w i * s i j else 0) + (if I.side j then 0 else w j * s j i)

lemma pay_arc (w : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (P : Equiv.Perm (Fin n)) :
    pay P (arc I w s) = ∑ i, w i * s i (mate I P i) := by
  have he := Equiv.sum_comp P (fun j => if I.side j then 0 else w j * s j (P.symm j))
  simp only [Equiv.symm_apply_apply] at he
  unfold pay arc
  rw [sum_add_distrib, he, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases h : I.side i <;> simp [mate,h]

lemma vote_cast (f g : Fin n → ℕ) :
    (voteWeight I f g : ℝ) = ∑ i, if g i < f i then wt I i else 0 := by
  rw [voteWeight, ← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  split <;> simp [wt]

def diff (a b : ℕ) (w : ℝ) : ℝ := (if b < a then w else 0) - (if a < b then w else 0)

lemma per_vote {X : Type} [Fintype X] {m : X → Fin n → Fin n} {p : X → ℝ}
    {s : Fin n → Fin n → ℝ} (hs : Supports (worth I) m p s)
    {w : ℝ} (hw : 0 ≤ w) (i t l b : Fin n)
    (hi : ∀ y, worth I i t < worth I i y → s i y = 1) (lo : s i l = 0) :
    diff (worth I i b) (max (worth I i t) (worth I i l)) w ≤
      2 * (w * s i b) - (w * s i t + w * s i l) := by
  have h1 := mul_le_mul_of_nonneg_left (hs.le i t) hw
  have h0 := mul_nonneg hw (hs.nn i b)
  have h2 := mul_nonneg hw (hs.nn i t)
  have hh : worth I i l ≤ worth I i t := by
    by_contra! e
    linarith [hi l e]
  rw [max_eq_left hh, lo, mul_zero, add_zero]
  unfold diff
  rcases lt_trichotomy (worth I i t) (worth I i b) with h|h|h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, hi b h]
    linarith
  · rw [hs.eq i t b h, h, ite_eq_right (lt_irrefl _)]
    linarith
  · rw [ite_eq_left h, ite_eq_right h.not_gt]
    linarith

end
end MedianVote

namespace MedianVote
open Finset Reserve.W20.PopularMarriage
noncomputable section

/-- The real-weight version does not use the rational weights stored in `I`.
The graph, sides, ranks and admissible deviations are exactly those in `I`. -/
theorem popular_real {n : ℕ} (I : Instance n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ A B, Valid I A ∧ Valid I B ∧ ∀ M, Valid I M →
      (∑ i, if pairUtility I A B i < utility I M i then w i else 0) ≤
        ∑ i, if utility I M i < pairUtility I A B i then w i else 0 := by
  let π : Plan I → Equiv.Perm (Fin n) := Subtype.val
  let m := fun x => mate I (π x)
  obtain ⟨p,s,hp,ht,hs,hmax⟩ := score_exists CoverLemma.kkm w (worth I) m
  choose g gn gp gb gt gl using fun i => halve p hp ht (fun x => worth I i (m x i))
  obtain ⟨P,Q,hPQ,hr,hc⟩ := round_perm hp π (g := g) ⟨gn,gp,gb⟩ (arc I w s)
  have ok : OK I P ∧ OK I Q := by
    rw [OK, OK, ← forall_and]
    intro i
    obtain ⟨t,l,_,_,h⟩ := hr i
    rcases h with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f]; exact ⟨t.property i,l.property i⟩
    · rw [e,f]; exact ⟨l.property i,t.property i⟩
  refine ⟨readPlan I P,readPlan I Q,legal I P ok.1,legal I Q ok.2,?_⟩
  intro M hm
  obtain ⟨x,hx⟩ := encode I M hm
  have per (i : Fin n) :
      diff (utility I M i) (pairUtility I (readPlan I P) (readPlan I Q) i) (w i) ≤
      2 * (w i * s i (m x i)) -
        (w i * s i (mate I P i) + w i * s i (mate I Q i)) := by
    obtain ⟨t,l,htg,hlg,hh⟩ : ∃ t l, (0 < p t ∧ 0 < g i t true) ∧ (0 < p l ∧ 0 < g i l false) ∧
        ((mate I P i = m t i ∧ mate I Q i = m l i) ∨
         (mate I P i = m l i ∧ mate I Q i = m t i)) := by
      cases e : I.side i
      · simpa only [m, mate, e, Bool.false_eq_true, ↓reduceIte] using hc i
      · simpa only [m, mate, e, ↓reduceIte] using hr i
    have top (y : Fin n) (hy : worth I i (m t i) < worth I i y) : s i y = 1 := by
      apply hs.top
      exact lt_of_le_of_lt (upper_mono hp _ (Nat.succ_le_of_lt hy)) (gt i t htg.2)
    have low : s i (m l i) = 0 := hs.bot i _ (gl i l hlg.1 hlg.2)
    rw [hx, pairUtility, utility_read, utility_read]
    rcases hh with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f]; exact per_vote I hs (hw i) i _ _ _ top low
    · rw [e,f,max_comm,add_comm (w i * s i (m l i))]; exact per_vote I hs (hw i) i _ _ _ top low
  have key := sum_le_sum (s := univ) (fun i _ => per i)
  unfold diff at key
  rw [sum_sub_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_add_distrib] at key
  simp_rw [pay_arc] at hPQ
  have bound := hmax x
  unfold total at bound
  change 2 * (∑ z, p z * ∑ i, w i * s i (m z i)) ≤ _ at hPQ
  exact sub_nonpos.mp (key.trans (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left bound
    (by norm_num : (0:ℝ) ≤ 2)).trans hPQ)))

end
end MedianVote

theorem BR.solution : Reserve.W20.PopularMarriage.WeightedTiedMarriageDimensionAtMostTwo := by
  intro n I
  obtain ⟨A,B,ha,hb,h⟩ := MedianVote.popular_real I (MedianVote.wt I)
    (fun i => Rat.cast_nonneg.mpr (I.nonnegative i))
  refine ⟨A,B,ha,hb,fun M hm => ?_⟩
  rw [← Rat.cast_le (K := ℝ), MedianVote.vote_cast, MedianVote.vote_cast]
  exact h M hm
