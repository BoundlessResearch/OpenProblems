import Boundless.Problems.Curated.DGraphMotherVertexSet

namespace BR.DGraphCex

open Boundless.Problems.Curated.DGraphMotherVertexSet

/-- Membership of the sink `v` in the out-neighbourhood of source pair `p`
(sinks `6..9`, `10..13`, `14..17` form groups `A`, `B`, `C`; the pairs see `A ∪ B`, `B ∪ C`,
`A ∪ C`). -/
def inO (p v : ℕ) : Bool :=
  if p = 0 then 6 ≤ v && v ≤ 13
  else if p = 1 then 10 ≤ v
  else (6 ≤ v && v ≤ 9) || 14 ≤ v

/-- Adjacency: nodes `0..5` form three 2-cycles `{0,1}, {2,3}, {4,5}`; each such node points to
its partner and to the 8 sinks of its pair; nodes `6..17` are sinks. -/
def adj (u v : Fin 18) : Bool :=
  u.val < 6 && (v.val == (u.val ^^^ 1) || inO (u.val / 2) v.val)

def G (u v : Fin 18) : Prop := adj u v = true

instance : DecidableRel G := fun u v => inferInstanceAs (Decidable (adj u v = true))

lemma inDeg_G (v : Fin 18) :
    inDeg G v = (Finset.univ.filter fun u => adj u v = true).card := by
  unfold inDeg G; congr 1; ext; simp

lemma outDeg_G (v : Fin 18) :
    outDeg G v = (Finset.univ.filter fun u => adj v u = true).card := by
  unfold outDeg G; congr 1; ext; simp

lemma fwd {α : Type} {r : α → α → Prop} {S : Finset α}
    (hS : ∀ b c, r b c → b ∈ S → c ∈ S) {a b : α}
    (h : Relation.ReflTransGen r a b) (ha : a ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hS _ _ hbc ih

/-- Forward-closed sets: the reach sets of nodes `0`, `2`, `4`. -/
def R0 : Finset (Fin 18) := Finset.univ.filter fun v => v.val < 2 || inO 0 v.val
def R2 : Finset (Fin 18) := Finset.univ.filter fun v => v.val == 2 || v.val == 3 || inO 1 v.val
def R4 : Finset (Fin 18) := Finset.univ.filter fun v => v.val == 4 || v.val == 5 || inO 2 v.val

/-- Backward-closed sets: the source pairs. -/
def P0 : Finset (Fin 18) := Finset.univ.filter fun v => v.val < 2
def P1 : Finset (Fin 18) := Finset.univ.filter fun v => v.val == 2 || v.val == 3

lemma R0_closed : ∀ b c, G b c → b ∈ R0 → c ∈ R0 := by unfold G; decide
lemma R2_closed : ∀ b c, G b c → b ∈ R2 → c ∈ R2 := by unfold G; decide
lemma R4_closed : ∀ b c, G b c → b ∈ R4 → c ∈ R4 := by unfold G; decide
lemma P0_closed : ∀ b c, G c b → b ∈ P0 → c ∈ P0 := by unfold G; decide
lemma P1_closed : ∀ b c, G c b → b ∈ P1 → c ∈ P1 := by unfold G; decide

lemma no_common : ∀ x : Fin 18, x ∈ R0 → x ∈ R2 → x ∈ R4 → False := by decide
lemma P_disj : ∀ x : Fin 18, x ∈ P0 → x ∈ P1 → False := by decide

lemma card_two {I : Finset (Fin 18)} {x y : Fin 18} (hx : x ∈ I) (hy : y ∈ I) (hxy : x ≠ y) :
    2 ≤ I.card := by
  by_contra h
  exact hxy (Finset.card_le_one.mp (by omega) x hx y hy)

end BR.DGraphCex

open Boundless.Problems.Curated.DGraphMotherVertexSet BR.DGraphCex in
theorem BR.solution : ¬ Boundless.Problems.Curated.DGraphMotherVertexSet.Goal := by
  intro h
  obtain ⟨I, hI, hcard⟩ := h 18 9 (by decide) (by decide) G
    (by unfold G; decide)
    (by intro v; rw [inDeg_G]; revert v; decide)
    (by intro v; rw [outDeg_G]; revert v; decide)
    (by
      intro J hJ
      have key : ∀ u : Fin 18, outDeg G u ≠ 0 → ∀ S : Finset (Fin 18), u ∈ S →
          (∀ b c, G b c → b ∈ S → c ∈ S) → ∃ x ∈ J, x ∈ S := by
        intro u hu S huS hS
        by_cases huJ : u ∈ J
        · exact ⟨u, huJ, huS⟩
        · have hu' : inDeg (fun a b => G b a) u ≠ 0 := by
            simpa [inDeg, outDeg] using hu
          obtain ⟨v, hvJ, hv⟩ := hJ u huJ hu'
          exact ⟨v, hvJ, fwd hS (r := G) hv.swap huS⟩
      have o0 : outDeg G 0 ≠ 0 := by rw [outDeg_G]; decide
      have o2 : outDeg G 2 ≠ 0 := by rw [outDeg_G]; decide
      have o4 : outDeg G 4 ≠ 0 := by rw [outDeg_G]; decide
      obtain ⟨x, hxJ, hx⟩ := key 0 o0 R0 (by decide) R0_closed
      obtain ⟨y, hyJ, hy⟩ := key 2 o2 R2 (by decide) R2_closed
      obtain ⟨z, hzJ, hz⟩ := key 4 o4 R4 (by decide) R4_closed
      show 2 ≤ J.card
      by_cases hxy : x = y
      · subst hxy
        by_cases hxz : x = z
        · subst hxz; exact (no_common x hx hy hz).elim
        · exact card_two hxJ hzJ hxz
      · exact card_two hxJ hyJ hxy)
  have key : ∀ u : Fin 18, outDeg G u ≠ 0 → ∀ S : Finset (Fin 18), u ∈ S →
      (∀ b c, G c b → b ∈ S → c ∈ S) → ∃ x ∈ I, x ∈ S := by
    intro u hu S huS hS
    by_cases huI : u ∈ I
    · exact ⟨u, huI, huS⟩
    · obtain ⟨v, hvI, hv⟩ := hI u huI hu
      exact ⟨v, hvI, fwd (r := fun a b => G b a) hS hv.swap huS⟩
  have o0 : outDeg G 0 ≠ 0 := by rw [outDeg_G]; decide
  have o2 : outDeg G 2 ≠ 0 := by rw [outDeg_G]; decide
  obtain ⟨x, hxI, hx⟩ := key 0 o0 P0 (by decide) P0_closed
  obtain ⟨y, hyI, hy⟩ := key 2 o2 P1 (by decide) P1_closed
  have hxy : x ≠ y := fun e => P_disj x hx (e ▸ hy)
  have := card_two hxI hyI hxy
  have h1 : I.card ≤ 1 := hcard
  omega
