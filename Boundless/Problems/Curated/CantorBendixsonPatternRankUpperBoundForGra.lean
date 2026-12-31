/-!
Open Problem SE1077 (`hal-05144847v1` / `LIPIcs.ICALP.2025.164`, Section 4.1):
For a countable directed graph `G` of finite pattern rank `k` and positive integer `n`,
does the synchronous product `G × K_n` (where `K_n` is the complete digraph with self-loops
on `n` vertices) always have pattern rank at most `k * n`?

Primary Source:
- Karoliina Lehtinen and Nathan Lhote,
  "A Collapse of the Parity Index Hierarchy of Tree Automata, Based on Cantor-Bendixson Ranks",
  52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025),
  LIPIcs Vol. 334, Article 164 (hal-05144847v1), Section 2 and Section 4.1 (before Lemma 17).
-/

namespace DriveCurated.Batch262.SE1077

-- =========================================================================
-- Countable Directed Graphs, Pattern Rank, and Synchronous Product `G x K_n`
-- =========================================================================

/-- A countable directed graph `G = (V, E)` with vertex predicate `inV` over `Nat`
    and directed edge relation `edge`. -/
structure CountableDiGraph : Type where
  inV : Nat → Prop
  edge : Nat → Nat → Prop
  edge_src : ∀ u v : Nat, edge u v → inV u
  edge_dst : ∀ u v : Nat, edge u v → inV v

/-- A non-empty index-decreasing directed path `u = v w v'` (of length `>= 1` edge)
    starting at `x` in component `δ` and ending at `z` in component `γ`, whose vertices
    remain within `⋃_{α < k} V α` with monotonically non-increasing component indices. -/
inductive DecPath (G : CountableDiGraph) (k : Nat) (V : Fin k → Nat → Prop) :
    Fin k → Nat → Fin k → Nat → Prop where
  | step (δ γ : Fin k) (x y : Nat) :
      γ.val ≤ δ.val →
      V δ x →
      V γ y →
      G.edge x y →
      DecPath G k V δ x γ y
  | trans (δ μ γ : Fin k) (x y z : Nat) :
      μ.val ≤ δ.val →
      V δ x →
      V μ y →
      G.edge x y →
      DecPath G k V μ y γ z →
      DecPath G k V δ x γ z

/-- Definition 5 (`hal-05144847v1`): `G` has a `k`-pattern (`k ∈ Nat`) if there is a
    family `(V α)_{α < k}` of pairwise disjoint non-empty subsets of `V(G)` such that
    for all `α ≤ β < k` and `v ∈ V β`, there is `v' ∈ V α` reachable from `v` via a
    non-empty index-decreasing path. -/
def HasPattern (G : CountableDiGraph) (k : Nat) : Prop :=
  ∃ V : Fin k → Nat → Prop,
    (∀ (α : Fin k) (x : Nat), V α x → G.inV x) ∧
    (∀ α : Fin k, ∃ x : Nat, V α x) ∧
    (∀ (α β : Fin k) (x : Nat), α ≠ β → V α x → ¬ V β x) ∧
    (∀ (α β : Fin k), α.val ≤ β.val → ∀ v : Nat, V β v →
      ∃ v' : Nat, V α v' ∧ DecPath G k V β v α v')

/-- Definition 6 (`hal-05144847v1`): `G` has finite rank `k` iff it possesses a
    `k`-pattern and does not possess a `(k + 1)`-pattern. -/
def HasRank (G : CountableDiGraph) (k : Nat) : Prop :=
  HasPattern G k ∧ ¬ HasPattern G (k + 1)

/-- Synchronous product `G × K_n` of `G` with the clique `K_n` on `[0..n-1]`
    with all edges `[0..n-1]^2` (including self-loops), encoding `(v, i)` as `v * n + i`. -/
def prodClique (G : CountableDiGraph) (n : Nat) : CountableDiGraph where
  inV c := 0 < n ∧ G.inV (c / n)
  edge c1 c2 := 0 < n ∧ G.edge (c1 / n) (c2 / n)
  edge_src c1 c2 h := ⟨h.1, G.edge_src (c1 / n) (c2 / n) h.2⟩
  edge_dst c1 c2 h := ⟨h.1, G.edge_dst (c1 / n) (c2 / n) h.2⟩

/-- Open Problem SE1077 (Lehtinen & Lhote, ICALP 2025, `hal-05144847v1`, Section 4.1):
    For every countable directed graph `G` of finite rank `k ∈ Nat` and every `n ∈ Nat`,
    does the synchronous product `G × K_n` have rank at most `k * n`?
    Equivalently, whenever `G` has rank `k`, does `G × K_n` possess a finite rank `r ≤ k * n`
    (equivalently no `(k * n + 1)`-pattern)? -/
def SE1077_RankProductCliqueBound : Prop :=
  ∀ (G : CountableDiGraph) (k n : Nat),
    HasRank G k →
    ∃ r : Nat, HasRank (prodClique G n) r ∧ r ≤ k * n

-- =========================================================================
-- Sanity Witnesses: Infinite Ray Has Rank 1, and `rayGraph x K_2` Has >= 2-Pattern
-- =========================================================================

def rayGraph : CountableDiGraph where
  inV _ := True
  edge u v := v = u + 1
  edge_src _ _ _ := trivial
  edge_dst _ _ _ := trivial

theorem rayGraph_has_one_pattern : HasPattern rayGraph 1 := by
  refine ⟨fun _ _ => True, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; trivial
  · intro _; exact ⟨0, trivial⟩
  · intro α β _ hne _ _
    rcases α with ⟨av, ha⟩
    rcases β with ⟨bv, hb⟩
    have ha0 : av = 0 := by omega
    have hb0 : bv = 0 := by omega
    subst ha0; subst hb0
    exact hne rfl
  · intro α β _ v _
    exact ⟨v + 1, trivial, DecPath.step β α v (v + 1) (by
      rcases α with ⟨av, ha⟩; rcases β with ⟨bv, hb⟩; omega) trivial trivial rfl⟩

private theorem decPath_ray_interval (V : Fin 2 → Nat → Prop) :
    ∀ (β a γ b : _) , DecPath rayGraph 2 V β a γ b →
      a < b ∧ (γ.val = 1 → β.val = 1 ∧ ∀ t : Nat, a ≤ t → t ≤ b → V ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ t) := by
  intro β a γ b hpath
  induction hpath with
  | step δ γ0 x y hle hdx hgy hedge =>
    have hy : y = x + 1 := hedge
    subst hy
    refine ⟨Nat.lt_succ_self x, ?_⟩
    intro hγ1
    have hδ1 : δ.val = 1 := by
      have hlt := δ.isLt
      omega
    have hδeq : δ = ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ := by
      rcases δ with ⟨dv, hdl⟩
      dsimp at hδ1
      subst hδ1
      rfl
    have hγeq : γ0 = ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ := by
      rcases γ0 with ⟨gv, hgl⟩
      dsimp at hγ1
      subst hγ1
      rfl
    subst hδeq
    subst hγeq
    refine ⟨rfl, ?_⟩
    intro t ht1 ht2
    have hcases : t = x ∨ t = x + 1 := by omega
    rcases hcases with rfl | rfl
    · exact hdx
    · exact hgy
  | trans δ μ γ0 x y z hle hdx hμy hedge _ ih =>
    have hy : y = x + 1 := hedge
    subst hy
    refine ⟨Nat.lt_trans (Nat.lt_succ_self x) ih.1, ?_⟩
    intro hγ1
    have ih1 := ih.2 hγ1
    have hδ1 : δ.val = 1 := by
      have hlt := δ.isLt
      have hμval := ih1.1
      omega
    have hδeq : δ = ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ := by
      rcases δ with ⟨dv, hdl⟩
      dsimp at hδ1
      subst hδ1
      rfl
    subst hδeq
    refine ⟨rfl, ?_⟩
    intro t ht1 ht2
    have hcases : t = x ∨ x + 1 ≤ t := by omega
    rcases hcases with rfl | hx1
    · exact hdx
    · exact ih1.2 t hx1 ht2

private theorem rayGraph_no_gap_step (V : Fin 2 → Nat → Prop)
    (hdisj : ∀ (α β : Fin 2) (x : Nat), α ≠ β → V α x → ¬ V β x)
    (hstep : ∀ (α β : Fin 2), α.val ≤ β.val → ∀ v : Nat, V β v →
      ∃ v' : Nat, V α v' ∧ DecPath rayGraph 2 V β v α v') :
    ∀ (d x y : Nat), x = y + d →
      V ⟨0, Nat.zero_lt_succ 1⟩ x →
      V ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ y →
      False := by
  intro d
  induction d with
  | zero =>
    intro x y hxy hx0 hy1
    have hEq : x = y := hxy
    subst hEq
    have hne : (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) ≠ ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ := by
      intro hc
      have hv := congrArg Fin.val hc
      cases hv
    exact hdisj ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ x hne hx0 hy1
  | succ d ih =>
    intro x y hxy hx0 hy1
    obtain ⟨y', hy'1, hp⟩ := hstep ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩
      ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ (Nat.le_refl 1) y hy1
    have hInt := (decPath_ray_interval V ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ y
      ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ y' hp)
    have hle : y < y' := hInt.1
    have hcov := (hInt.2 rfl).2
    by_cases hxy' : x ≤ y'
    · have hyx1 := hcov x (by omega) hxy'
      have hne : (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) ≠ ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ := by
        intro hc
        have hv := congrArg Fin.val hc
        cases hv
      exact hdisj ⟨0, Nat.zero_lt_succ 1⟩ ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ x hne hx0 hyx1
    · have hrem : ∃ y0, x = y0 + d ∧ V ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ y0 := by
        by_cases hy0lt : d ≤ x
        · refine ⟨x - d, by omega, hcov (x - d) (by omega) (by omega)⟩
        · exfalso; omega
      rcases hrem with ⟨y0, heq0, hy01⟩
      exact ih x y0 heq0 hx0 hy01

theorem se1077_sanity_ray_rank_one : HasRank rayGraph 1 := by
  refine ⟨rayGraph_has_one_pattern, ?_⟩
  rintro ⟨V, _, hne, hdisj, hstep⟩
  obtain ⟨y, hy1⟩ := hne ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩
  obtain ⟨x, hx0, hpx⟩ := hstep ⟨0, Nat.zero_lt_succ 1⟩
    ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ (Nat.zero_le 1) y hy1
  have hyltx := (decPath_ray_interval V ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩ y
    ⟨0, Nat.zero_lt_succ 1⟩ x hpx).1
  exact rayGraph_no_gap_step V hdisj hstep (x - y) x y (by omega) hx0 hy1

theorem se1077_sanity_prod_has_two_pattern : HasPattern (prodClique rayGraph 2) 2 := by
  refine ⟨fun α c => c % 2 = α.val, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; exact ⟨Nat.zero_lt_succ 1, trivial⟩
  · intro α
    exact ⟨α.val, Nat.mod_eq_of_lt α.isLt⟩
  · intro α β x hne hα hβ
    have hEq : α.val = β.val := by rw [← hα, hβ]
    apply hne
    rcases α with ⟨av, ha⟩
    rcases β with ⟨bv, hb⟩
    dsimp at hEq
    subst hEq
    rfl
  · intro α β hle v hβ
    have hlt : α.val < 2 := α.isLt
    have hmod : (((v / 2) + 1) * 2 + α.val) % 2 = α.val := by omega
    have hdiv : (((v / 2) + 1) * 2 + α.val) / 2 = v / 2 + 1 := by omega
    refine ⟨((v / 2) + 1) * 2 + α.val, hmod,
      DecPath.step β α v (((v / 2) + 1) * 2 + α.val) hle hβ hmod ?_⟩
    exact ⟨Nat.zero_lt_succ 1, hdiv⟩

end DriveCurated.Batch262.SE1077
