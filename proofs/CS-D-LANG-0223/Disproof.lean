import Boundless.Problems.Curated.CantorBendixsonPatternRankUpperBoundForGra

-- === Solution.lean ===

namespace PatternProductCounterexample
open DriveCurated.Batch262.SE1077

/-- The three-vertex loopless complete digraph (each undirected edge in both directions). -/
def triangle : CountableDiGraph where
  inV v := v < 3
  edge u v := u < 3 ∧ v < 3 ∧ u ≠ v
  edge_src _ _ h := h.1
  edge_dst _ _ h := h.2.1

theorem dec_le {G : CountableDiGraph} {k : Nat} {V : Fin k → Nat → Prop}
    {a b : Fin k} {x y : Nat} (h : DecPath G k V a x b y) :
    b.val ≤ a.val := by
  induction h with
  | step _ _ _ _ hle _ _ _ => exact hle
  | trans _ _ _ _ _ _ hle _ _ _ _ ih => omega

/-- A nonempty decreasing path in a component back to itself must begin in that component. -/
theorem first_edge_same {G : CountableDiGraph} {k : Nat} {V : Fin k → Nat → Prop}
    {a : Fin k} {x y : Nat} (h : DecPath G k V a x a y) :
    ∃ z, V a z ∧ G.edge x z := by
  have aux : ∀ {b c : Fin k} {u v : Nat}, DecPath G k V b u c v →
      b = c → ∃ z, V b z ∧ G.edge u z := by
    intro b c u v hp heq
    subst c
    cases hp
    case step => exact ⟨v, by assumption, by assumption⟩
    case trans =>
      rename_i μ z hm hle he hx hp
      have hbμ : b.val ≤ μ.val := dec_le hp
      have hm' : μ = b := Fin.ext (Nat.le_antisymm hle hbμ)
      subst μ
      exact ⟨z, hm, he⟩
  exact aux h rfl

theorem triangle_one : HasPattern triangle 1 := by
  refine ⟨fun _ v => v < 3, ?_, ?_, ?_, ?_⟩
  · intro _ _ hv; exact hv
  · intro _; exact ⟨0, by change 0 < 3; decide⟩
  · intro a b _ hne _ _
    apply hne
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    omega
  · intro a b hle v hv
    let w := if v = 0 then 1 else 0
    have hw : w < 3 := by dsimp [w]; split <;> omega
    have hn : v ≠ w := by dsimp [w]; split <;> omega
    exact ⟨w, hw, DecPath.step b a v w hle hv hw ⟨hv, hw, hn⟩⟩

theorem triangle_no_two : ¬ HasPattern triangle 2 := by
  rintro ⟨V, hV, hne, hd, hp⟩
  let a : Fin 2 := 0
  let b : Fin 2 := 1
  obtain ⟨x, hx⟩ := hne a
  obtain ⟨y, hy⟩ := hne b
  obtain ⟨_, _, hxP⟩ := hp a a (by omega) x hx
  obtain ⟨_, _, hyP⟩ := hp b b (by omega) y hy
  obtain ⟨x', hx', hex⟩ := first_edge_same hxP
  obtain ⟨y', hy', hey⟩ := first_edge_same hyP
  have hab : a ≠ b := by decide
  have hxy : x ≠ y := fun h => hd a b x hab hx (h ▸ hy)
  have hxy' : x ≠ y' := fun h => hd a b x hab hx (h ▸ hy')
  have hx'y : x' ≠ y := fun h => hd a b x' hab hx' (h ▸ hy)
  have hx'y' : x' ≠ y' := fun h => hd a b x' hab hx' (h ▸ hy')
  have hxx' := hex.2.2
  have hyy' := hey.2.2
  have hx0 : x < 3 := hV a x hx
  have hx'0 : x' < 3 := hV a x' hx'
  have hy0 : y < 3 := hV b y hy
  have hy'0 : y' < 3 := hV b y' hy'
  omega

theorem triangle_rank : HasRank triangle 1 := ⟨triangle_one, triangle_no_two⟩

-- Vertices in the blowup K_{2,2,2} encoded by 0..5 (base vertex is c / 2).
def leftEnd (i : Nat) := if i = 0 then 0 else if i = 1 then 1 else 3
def rightEnd (i : Nat) := if i = 0 then 2 else if i = 1 then 4 else 5

theorem ends_bound (i : Nat) (hi : i < 3) :
    leftEnd i < 6 ∧ rightEnd i < 6 ∧ leftEnd i / 2 ≠ rightEnd i / 2 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem ends_disjoint {i j c : Nat} (hi : i < 3) (hj : j < 3) (hne : i ≠ j)
    (hx : c = leftEnd i ∨ c = rightEnd i)
    (hy : c = leftEnd j ∨ c = rightEnd j) : False := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;>
    simp [leftEnd, rightEnd] at hx hy hne <;> omega

/-- All initial segments of the three disjoint pairs form genuine patterns. -/
theorem blowup_pattern (k : Nat) (hk : k ≤ 3) : HasPattern (prodClique triangle 2) k := by
  refine ⟨fun a c => c = leftEnd a.val ∨ c = rightEnd a.val, ?_, ?_, ?_, ?_⟩
  · intro a c hc
    have hb := ends_bound a.val (by omega)
    change 0 < 2 ∧ c / 2 < 3
    rcases hc with rfl | rfl <;> omega
  · intro a
    exact ⟨leftEnd a.val, Or.inl rfl⟩
  · intro a b c hne hx hy
    exact ends_disjoint (by omega) (by omega) (fun h => hne (Fin.ext h)) hx hy
  · intro a b hle c hc
    have ha := ends_bound a.val (by omega)
    have hb := ends_bound b.val (by omega)
    have hc6 : c < 6 := by rcases hc with rfl | rfl <;> omega
    let d := if c / 2 = leftEnd a.val / 2 then rightEnd a.val else leftEnd a.val
    have hd : d = leftEnd a.val ∨ d = rightEnd a.val := by
      dsimp [d]; split <;> simp
    have hd6 : d < 6 := by rcases hd with h | h <;> rw [h] <;> omega
    have hne : c / 2 ≠ d / 2 := by
      dsimp [d]; split <;> omega
    have he : (prodClique triangle 2).edge c d := by
      change 0 < 2 ∧ c / 2 < 3 ∧ d / 2 < 3 ∧ c / 2 ≠ d / 2
      exact ⟨by decide, by omega, by omega, hne⟩
    exact ⟨d, hd, DecPath.step b a c d hle hc hd he⟩

theorem three_pattern : HasPattern (prodClique triangle 2) 3 := blowup_pattern 3 (by decide)

end PatternProductCounterexample

theorem BR.solution : ¬ DriveCurated.Batch262.SE1077.SE1077_RankProductCliqueBound := by
  intro h
  obtain ⟨r, hr, hle⟩ := h PatternProductCounterexample.triangle 1 2
    PatternProductCounterexample.triangle_rank
  exact hr.2 (PatternProductCounterexample.blowup_pattern (r + 1) (by omega))

