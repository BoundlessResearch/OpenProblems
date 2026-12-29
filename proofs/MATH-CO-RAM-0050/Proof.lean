import Boundless.Problems.Curated.OwingsSumsetColouring
import Mathlib.Combinatorics.Hindman
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.InductiveDimension.Classes

/-!
# Owings' sumset question (Erdős Problem #1199), two colours: affirmative answer

For every colouring `c : ℕ → Bool` there is an infinite set `A` of positive integers such that
`c (x + y)` is constant for all `x, y ∈ A` (including `x = y`).

The argument follows W. Huang, Z. Lian, S. Shao, R. Xiao, L. Xu, S. Zhang, "An affirmative
answer to Owings's sumset question", arXiv:2607.17333 (Section 3 and Appendix A with
`m = l = 1`), recast in the language of the Stone–Čech semigroup `Ultrafilter ℕ`:

* `U1`: a free ultrafilter `p` with `f (2x) = γ` along `p` and `f (x + y) = γ` along `p + p` gives an
  infinite monochromatic sumset (diagonal recursion).
* `thickT`: Hindman's theorem for a colouring with arbitrarily long blocks of one colour on
  the even numbers (paper Prop. A.2; the Ramsey steps are replaced by ultrafilter arguments).
* `F4` (key identity): under the counter-hypothesis, `Φ (p + p) = J (Φ (D p))` for every free `p`,
  where `Φ p` records the limits along `p` of all samplings `n ↦ c (2 (2^k n + R))`.
* `F6`: on a minimal left ideal `L`, the images `Φ L` and `J (Φ L)` are disjoint.
* `main`: a clopen set `G` with `J x ∈ G ↔ x ∉ G` and `Φ L ⊆ G` defines a new colouring `h`
  with long blocks of colour `true` on the evens but no monochromatic sumset, contradicting
  `thickT`.
-/

open Filter Topology

namespace OwingsAux

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- A free (nonprincipal) ultrafilter on `ℕ`. -/
def Free (p : Ultrafilter ℕ) : Prop := (p : Filter ℕ) ≤ cofinite

lemma free_ge {p : Ultrafilter ℕ} (hp : Free p) (n : ℕ) : ∀ᶠ x in (p : Filter ℕ), n ≤ x :=
  hp (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop n)

lemma free_of : Free (Ultrafilter.of (cofinite : Filter ℕ)) := Ultrafilter.of_le _

lemma free_map {p : Ultrafilter ℕ} (hp : Free p) (g : ℕ → ℕ) (hg : ∀ n, n ≤ g n) :
    Free (p.map g) := by
  unfold Free at *
  rw [Ultrafilter.coe_map]
  have ht : Tendsto g cofinite cofinite := by
    rw [Nat.cofinite_eq_atTop]; exact tendsto_atTop_mono hg tendsto_id
  exact (map_mono hp).trans ht

/-- Diagonal recursion: an ultrafilter witnessing both `f (2x) = γ` and `f (x + y) = γ`
yields an infinite set with monochromatic sumset. -/
lemma U1 (f : ℕ → Bool) (γ : Bool) (p : Ultrafilter ℕ) (hp : Free p) (S : Set ℕ) (hS : S ∈ p)
    (h2 : ∀ᶠ x in (p : Filter ℕ), f (2 * x) = γ)
    (hs : ∀ᶠ x in (p : Filter ℕ), ∀ᶠ y in (p : Filter ℕ), f (x + y) = γ) :
    ∃ V ⊆ S, V.Infinite ∧ ∀ x ∈ V, ∀ y ∈ V, f (x + y) = γ := by
  let T : Set ℕ := {x | x ∈ S ∧ f (2 * x) = γ ∧ ∀ᶠ y in (p : Filter ℕ), f (x + y) = γ}
  have hT : ∀ᶠ x in (p : Filter ℕ), x ∈ T :=
    (eventually_mem_set.2 hS).and (h2.and hs)
  let Good : Finset ℕ → Prop := fun F => (↑F : Set ℕ) ⊆ T ∧ ∀ x ∈ F, ∀ y ∈ F, f (x + y) = γ
  have step : ∀ F : Finset ℕ, Good F → ∃ v, v ∉ F ∧ Good (insert v F) := by
    intro F hF
    have hc : ∀ᶠ y in (p : Filter ℕ), y ∉ F := hp (F.finite_toSet.compl_mem_cofinite)
    have hall : ∀ᶠ y in (p : Filter ℕ), ∀ u ∈ F, f (u + y) = γ :=
      (eventually_all_finset F).2 (fun u hu => (hF.1 hu).2.2)
    obtain ⟨v, hv1, hv2, hv3⟩ := (hT.and (hc.and hall)).exists
    refine ⟨v, hv2, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hv1
      · exact hF.1 hx
    · intro x hx y hy
      rw [Finset.mem_insert] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy, ← two_mul]; exact hv1.2.1
      · rw [hx, add_comm]; exact hv3 y hy
      · rw [hy]; exact hv3 x hx
      · exact hF.2 x hx y hy
  choose nxt hnxt1 hnxt2 using step
  let seq : ℕ → {F : Finset ℕ // Good F} := fun n =>
    Nat.rec ⟨∅, by simp [Good]⟩ (fun _ F => ⟨insert (nxt F.1 F.2) F.1, hnxt2 F.1 F.2⟩) n
  have hseq_succ : ∀ n, (seq (n + 1)).1 = insert (nxt (seq n).1 (seq n).2) (seq n).1 :=
    fun n => rfl
  have hcard : ∀ n, (seq n).1.card = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hseq_succ, Finset.card_insert_of_notMem (hnxt1 _ _), ih]
  have hmono : Monotone (fun n => (seq n).1) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [hseq_succ]
    exact Finset.subset_insert _ _
  refine ⟨⋃ n, ↑(seq n).1, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    exact ((seq n).2.1 hn).1
  · intro hfin
    have hsub : (seq (hfin.toFinset.card + 1)).1 ⊆ hfin.toFinset := by
      intro x hx
      rw [Set.Finite.mem_toFinset]
      exact Set.mem_iUnion.2 ⟨hfin.toFinset.card + 1, (Finset.mem_coe (s := (seq (hfin.toFinset.card + 1)).1)).2 hx⟩
    have h1 := Finset.card_le_card hsub
    have h2 := hcard (hfin.toFinset.card + 1)
    omega
  · intro x hx y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hy
    have hx' : x ∈ (seq (max n m)).1 := hmono (le_max_left n m) hn
    have hy' : y ∈ (seq (max n m)).1 := hmono (le_max_right n m) hm
    exact (seq (max n m)).2.2 x hx' y hy'

/-- No infinite set has a monochromatic sumset. -/
def NoMono (f : ℕ → Bool) : Prop :=
  ∀ V : Set ℕ, V.Infinite → ∀ γ : Bool, ¬ ∀ x ∈ V, ∀ y ∈ V, f (x + y) = γ

lemma U1' (f : ℕ → Bool) (hf : NoMono f) (p : Ultrafilter ℕ) (hp : Free p) (γ : Bool)
    (h2 : ∀ᶠ x in (p : Filter ℕ), f (2 * x) = γ) :
    ∀ᶠ x in (p : Filter ℕ), ∀ᶠ y in (p : Filter ℕ), f (x + y) = !γ := by
  by_contra hc
  have hs : ∀ᶠ x in (p : Filter ℕ), ∀ᶠ y in (p : Filter ℕ), f (x + y) = γ := by
    have h1 := Ultrafilter.eventually_not.2 hc
    filter_upwards [h1] with x hx
    have h3 := Ultrafilter.eventually_not.2 hx
    filter_upwards [h3] with y hy
    cases h : f (x + y) <;> cases γ <;> simp_all
  obtain ⟨V, -, hV, hmono⟩ := U1 f γ p hp Set.univ univ_mem h2 hs
  exact hf V hV γ hmono

/-- Local lemma (paper Lemma A.1 with `m = l = 1`, no exceptional points). -/
lemma LL (f : ℕ → Bool) (hf : NoMono f) (j : Bool) :
    ∃ C, ∀ K M x : ℕ, (∀ s < M, f (2 * (K + s)) = j) → C < x → 2 * K < x →
      x + C < 2 * K + 2 * M → f (2 * x) = !j := by
  by_contra hcon
  simp only [not_exists, not_forall] at hcon
  choose K M x hblk hCx hKx hxM hfx using hcon
  have hfx' : ∀ C, f (2 * x C) = j := by
    intro C; have := hfx C; cases j <;> simpa using this
  let U : Ultrafilter ℕ := Ultrafilter.of cofinite
  have hU : Free U := free_of
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ, ∀ᶠ C in (U : Filter ℕ), x C % 2 = ε := by
    by_cases h : ∀ᶠ C in (U : Filter ℕ), x C % 2 = 0
    · exact ⟨0, h⟩
    · refine ⟨1, ?_⟩
      have := Ultrafilter.eventually_not.2 h
      filter_upwards [this] with C hC
      omega
  have hv : Free (U.map x) := free_map hU x (fun C => (hCx C).le)
  have hA : ∀ᶠ y in ((U.map x : Ultrafilter ℕ) : Filter ℕ), f (2 * y) = j := by
    rw [Ultrafilter.coe_map, eventually_map]
    exact Eventually.of_forall hfx'
  have hB : ∀ᶠ y in ((U.map x : Ultrafilter ℕ) : Filter ℕ),
      ∀ᶠ z in ((U.map x : Ultrafilter ℕ) : Filter ℕ), f (y + z) = j := by
    rw [Ultrafilter.coe_map, eventually_map]
    filter_upwards [hε] with C' hC'
    rw [eventually_map]
    filter_upwards [hε, free_ge hU (x C')] with C hC hle
    have hs := hblk C ((x C' + x C) / 2 - K C) (by have := hxM C; have := hKx C; omega)
    have e : 2 * (K C + ((x C' + x C) / 2 - K C)) = x C' + x C := by
      have := hKx C; omega
    rw [e] at hs
    exact hs
  obtain ⟨V, -, hVinf, hVm⟩ := U1 f j (U.map x) hv Set.univ univ_mem hA hB
  exact hf V hVinf j hVm

/-- Hindman's theorem for a colouring with arbitrarily long blocks of one colour on the
even numbers (paper Prop. A.2 with `m = l = 1`). -/
theorem thickT (f : ℕ → Bool) (j0 : Bool)
    (hblk : ∀ N n0 : ℕ, ∃ K, n0 ≤ K ∧ ∀ s < N, f (2 * (K + s)) = j0) :
    ∃ V : Set ℕ, V.Infinite ∧ ∃ γ, ∀ x ∈ V, ∀ y ∈ V, f (x + y) = γ := by
  classical
  by_contra hcon
  have hf : NoMono f := by
    intro V hV γ hm; exact hcon ⟨V, hV, γ, hm⟩
  obtain ⟨C0, hC0⟩ := LL f hf j0
  obtain ⟨C1, hC1⟩ := LL f hf (!j0)
  let good : ℕ → Prop := fun a => ∀ s < C1 + 1, f (2 * (a + s)) = !j0
  have stepA : ∀ K M, (∀ s < M, f (2 * (K + s)) = j0) → C1 + 1 + C0 ≤ M → C0 ≤ 2 * K →
      good (2 * K + 1) := by
    intro K M hK hM hC s hs
    exact hC0 K M (2 * K + 1 + s) hK (by omega) (by omega) (by omega)
  have stepB : ∀ a, good a → C1 ≤ a → ∀ s < C1 + 1, f (2 * (2 * a + 1 + s)) = j0 := by
    intro a ha hCa s hs
    have := hC1 a (C1 + 1) (2 * a + 1 + s) ha (by omega) (by omega) (by omega)
    simpa using this
  have blocks : ∀ m, ∃ K M K' M' : ℕ, (∀ s < M, f (2 * (K + s)) = j0) ∧ C1 + 1 + C0 ≤ M ∧
      m + C0 ≤ K ∧ (∀ s < M', f (2 * (K' + s)) = j0) ∧ 2 * K + 1 < K' ∧ m ≤ M' := by
    intro m
    obtain ⟨K, hK1, hK2⟩ := hblk (C1 + 1 + C0) (m + C0)
    obtain ⟨K', hK'1, hK'2⟩ := hblk m (2 * K + 2)
    exact ⟨K, C1 + 1 + C0, K', m, hK2, le_rfl, hK1, hK'2, by omega, le_rfl⟩
  choose K M K' M' hB1 hM hK hB2 hKK hM' using blocks
  let P : ℕ → ℕ → Prop := fun m a => good a ∧ a < K' m
  let a : ℕ → ℕ := fun m => Nat.findGreatest (P m) (K' m)
  have hPa : ∀ m, P m (2 * K m + 1) :=
    fun m => ⟨stepA (K m) (M m) (hB1 m) (hM m) (by have := hK m; omega), hKK m⟩
  have a_spec : ∀ m, good (a m) ∧ a m < K' m :=
    fun m => Nat.findGreatest_spec (P := P m) (hKK m).le (hPa m)
  have a_ge : ∀ m, 2 * K m + 1 ≤ a m :=
    fun m => Nat.le_findGreatest (P := P m) (hKK m).le (hPa m)
  have a_max : ∀ m k, a m < k → k ≤ K' m → ¬ P m k :=
    fun m k h1 h2 => Nat.findGreatest_is_greatest h1 h2
  let U : Ultrafilter ℕ := Ultrafilter.of cofinite
  have hU : Free U := free_of
  have stepC : ∀ s < C1 + 1, ∀ᶠ n in (U : Filter ℕ), ∀ᶠ m in (U : Filter ℕ),
      f (2 * (a n + a m + 1 + s)) = !j0 := by
    intro s hs
    have hw : Free (U.map (fun m => 2 * a m + 1 + s)) :=
      free_map hU _ (fun m => by have := a_ge m; have := hK m; omega)
    have h2 : ∀ᶠ y in ((U.map (fun m => 2 * a m + 1 + s)) : Filter ℕ), f (2 * y) = j0 := by
      rw [Ultrafilter.coe_map, eventually_map]
      filter_upwards [free_ge hU C1] with m hm
      exact stepB (a m) (a_spec m).1 (by have := a_ge m; have := hK m; omega) s hs
    have h3 := U1' f hf _ hw j0 h2
    rw [Ultrafilter.coe_map, eventually_map] at h3
    filter_upwards [h3] with n hn
    rw [eventually_map] at hn
    filter_upwards [hn] with m hm
    have e : 2 * a n + 1 + s + (2 * a m + 1 + s) = 2 * (a n + a m + 1 + s) := by ring
    rw [e] at hm
    exact hm
  have hC : ∀ᶠ n in (U : Filter ℕ), ∀ᶠ m in (U : Filter ℕ), good (a n + a m + 1) := by
    have h1 : ∀ᶠ n in (U : Filter ℕ), ∀ s ∈ Finset.range (C1 + 1), ∀ᶠ m in (U : Filter ℕ),
        f (2 * (a n + a m + 1 + s)) = !j0 :=
      (eventually_all_finset _).2 (fun s hs => stepC s (Finset.mem_range.1 hs))
    filter_upwards [h1] with n hn
    have h2 := (eventually_all_finset _).2 hn
    filter_upwards [h2] with m hm s hs
    exact hm s (Finset.mem_range.2 hs)
  obtain ⟨n, hn⟩ := hC.exists
  obtain ⟨m, hm1, hm2⟩ := (hn.and (free_ge hU (a n + 1))).exists
  have hgood : good (a m + (a n + 1)) := by
    have e : a n + a m + 1 = a m + (a n + 1) := by omega
    rw [← e]; exact hm1
  have hlt := (a_spec m).2
  by_cases hk : a m + (a n + 1) < K' m
  · exact a_max m _ (by omega) hk.le ⟨hgood, hk⟩
  · have h1 := hB2 m (a m + (a n + 1) - K' m) (by have := hM' m; omega)
    have h2 := hgood 0 (by omega)
    rw [show K' m + (a m + (a n + 1) - K' m) = a m + (a n + 1) + 0 by omega] at h1
    rw [h1] at h2
    cases j0 <;> simp at h2

/-! ## Part III -/

lemma free_add (u p : Ultrafilter ℕ) (hp : Free p) : Free (u + p) := by
  intro s hs
  rw [Nat.cofinite_eq_atTop, mem_atTop_sets] at hs
  obtain ⟨N, hN⟩ := hs
  show ∀ᶠ m in ((u + p : Ultrafilter ℕ) : Filter ℕ), m ∈ s
  rw [Ultrafilter.eventually_add]
  exact Eventually.of_forall (fun x => (free_ge hp N).mono (fun y hy => hN _ (by omega)))

lemma ult_bool (p : Ultrafilter ℕ) (g : ℕ → Bool) (γ : Bool) :
    (@decide (∀ᶠ n in (p : Filter ℕ), g n = true) (Classical.propDecidable _) = γ) ↔
      ∀ᶠ n in (p : Filter ℕ), g n = γ := by
  cases γ
  · rw [decide_eq_false_iff_not, ← Ultrafilter.eventually_not]
    simp
  · exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
      @decide_eq_true _ (Classical.propDecidable _)⟩

lemma bnot_eq (a c : Bool) : ((!a) = c) ↔ (a = !c) := by
  cases a <;> cases c <;> simp

/-- Points: functions `ℕ × ℕ → Bool`. -/
abbrev Pt := ℕ × ℕ → Bool

section
variable (b : ℕ → Bool)

def ψ (i : ℕ × ℕ) (n : ℕ) : Bool := b (2 ^ (i.1 + 1) * n + 2 * i.2)

noncomputable def Φ (p : Ultrafilter ℕ) : Pt :=
  fun i => @decide (∀ᶠ n in (p : Filter ℕ), ψ b i n = true) (Classical.propDecidable _)

lemma Φ_eq (p : Ultrafilter ℕ) (i : ℕ × ℕ) (γ : Bool) :
    Φ b p i = γ ↔ ∀ᶠ n in (p : Filter ℕ), ψ b i n = γ :=
  ult_bool p (ψ b i) γ

end

noncomputable def act (u : Ultrafilter ℕ) (x : Pt) : Pt :=
  fun i => @decide (∀ᶠ n in (u : Filter ℕ), x (i.1, i.2 + 2 ^ i.1 * n) = true)
    (Classical.propDecidable _)

lemma act_eq (u : Ultrafilter ℕ) (x : Pt) (i : ℕ × ℕ) (γ : Bool) :
    act u x i = γ ↔ ∀ᶠ n in (u : Filter ℕ), x (i.1, i.2 + 2 ^ i.1 * n) = γ :=
  ult_bool u _ γ

def J (x : Pt) : Pt := fun i => !x i

lemma J_apply (x : Pt) (i : ℕ × ℕ) : J x i = !x i := rfl

lemma J_J (x : Pt) : J (J x) = x := by
  funext i; simp [J]

lemma J_continuous : Continuous J :=
  continuous_pi fun i => continuous_of_discreteTopology.comp (continuous_apply i)

noncomputable def D (p : Ultrafilter ℕ) : Ultrafilter ℕ := p.map (fun n => 2 * n)

section
variable (b : ℕ → Bool)

lemma F1 (u p : Ultrafilter ℕ) : Φ b (u + p) = act u (Φ b p) := by
  funext i
  have key : ∀ n m, ψ b i (n + m) = ψ b (i.1, i.2 + 2 ^ i.1 * n) m := by
    intro n m; simp only [ψ]; congr 1; ring
  have h : ∀ γ, Φ b (u + p) i = γ ↔ act u (Φ b p) i = γ := by
    intro γ
    rw [Φ_eq, act_eq, Ultrafilter.eventually_add]
    simp only [Φ_eq, key]
  exact (h _).2 rfl

lemma F2 (u : Ultrafilter ℕ) (x : Pt) : act u (J x) = J (act u x) := by
  funext i
  have h : ∀ γ, act u (J x) i = γ ↔ J (act u x) i = γ := by
    intro γ
    rw [act_eq, J_apply, bnot_eq, act_eq]
    simp only [J_apply, bnot_eq]
  exact (h _).2 rfl

lemma F3 (p : Ultrafilter ℕ) (i : ℕ × ℕ) : Φ b (D p) i = Φ b p (i.1 + 1, i.2) := by
  have key : ∀ n, ψ b i (2 * n) = ψ b (i.1 + 1, i.2) n := by
    intro n; simp only [ψ]; congr 1; ring
  have h : ∀ γ, Φ b (D p) i = γ ↔ Φ b p (i.1 + 1, i.2) = γ := by
    intro γ
    rw [Φ_eq, Φ_eq, D, Ultrafilter.coe_map, eventually_map]
    simp only [key]
  exact (h _).2 rfl

/-- The standing hypothesis: no infinite set of positive integers has a monochromatic sumset. -/
def HypH : Prop :=
  ∀ A : Set ℕ, A.Infinite → (∀ x ∈ A, 0 < x) → ∀ γ : Bool, ¬ ∀ x ∈ A, ∀ y ∈ A, b (x + y) = γ

lemma F4 (hH : HypH b) (p : Ultrafilter ℕ) (hp : Free p) : Φ b (p + p) = J (Φ b (D p)) := by
  funext i
  rw [J_apply]
  by_contra hne
  obtain ⟨γ, h1, h2⟩ : ∃ γ, Φ b (p + p) i = γ ∧ Φ b (D p) i = γ := by
    refine ⟨_, ?_, rfl⟩
    revert hne; cases Φ b (p + p) i <;> cases Φ b (D p) i <;> simp
  rw [Φ_eq, Ultrafilter.eventually_add] at h1
  rw [Φ_eq, D, Ultrafilter.coe_map, eventually_map] at h2
  obtain ⟨V, hVS, hVinf, hVm⟩ := U1 (ψ b i) γ p hp {v | 1 ≤ v} (free_ge hp 1) h2 h1
  apply hH ((fun v => 2 ^ (i.1 + 1) * v + i.2) '' V) ?_ ?_ γ ?_
  · refine Set.Infinite.image (fun x _ y _ h => ?_) hVinf
    have h' : 2 ^ (i.1 + 1) * x = 2 ^ (i.1 + 1) * y := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h'
  · rintro _ ⟨v, hv, rfl⟩
    have h1v : 1 ≤ v := hVS hv
    have : 0 < 2 ^ (i.1 + 1) * v := Nat.mul_pos (Nat.two_pow_pos _) h1v
    show 0 < 2 ^ (i.1 + 1) * v + i.2
    omega
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    have := hVm v hv w hw
    simp only [ψ] at this
    rw [show 2 ^ (i.1 + 1) * v + i.2 + (2 ^ (i.1 + 1) * w + i.2)
      = 2 ^ (i.1 + 1) * (v + w) + 2 * i.2 by ring]
    exact this

end

def LeftIdeal (L : Set (Ultrafilter ℕ)) : Prop := ∀ u, ∀ p ∈ L, u + p ∈ L

lemma isCompact_range_add (q : Ultrafilter ℕ) :
    IsCompact (Set.range (fun u : Ultrafilter ℕ => u + q)) :=
  isCompact_range (Ultrafilter.continuous_add_left q)

lemma leftIdeal_range_add (q : Ultrafilter ℕ) :
    LeftIdeal (Set.range (fun u : Ultrafilter ℕ => u + q)) := by
  rintro u _ ⟨v, rfl⟩
  exact ⟨u + v, add_assoc u v q⟩

lemma exists_minimal : ∃ L : Set (Ultrafilter ℕ), L.Nonempty ∧ LeftIdeal L ∧
    (∀ p ∈ L, Free p) ∧ ∀ r ∈ L, L = Set.range (fun u => u + r) := by
  let q0 : Ultrafilter ℕ := Ultrafilter.of cofinite
  let L0 := Set.range (fun u : Ultrafilter ℕ => u + q0)
  let S : Set (Set (Ultrafilter ℕ)) :=
    {L | IsClosed L ∧ L.Nonempty ∧ LeftIdeal L ∧ L ⊆ L0}
  have hL0 : L0 ∈ S :=
    ⟨(isCompact_range_add q0).isClosed, ⟨q0 + q0, q0, rfl⟩, leftIdeal_range_add q0, le_rfl⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hch hcne
    refine ⟨⋂₀ c, ⟨isClosed_sInter (fun t ht => (hcS ht).1), ?_, ?_, ?_⟩,
      fun s hs => Set.sInter_subset_of_mem hs⟩
    · have : Nonempty c := hcne.to_subtype
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun x hx y hy => by
          rcases eq_or_ne x y with rfl | hne
          · exact ⟨x, hx, subset_rfl, subset_rfl⟩
          · rcases hch hx hy hne with h | h
            · exact ⟨x, hx, subset_rfl, h⟩
            · exact ⟨y, hy, h, subset_rfl⟩) (fun U hU => (hcS hU).2.1) (fun U hU => (hcS hU).1.isCompact)
        (fun U hU => (hcS hU).1)
    · intro u p hp
      rw [Set.mem_sInter] at hp ⊢
      intro t ht
      exact (hcS ht).2.2.1 u p (hp t ht)
    · obtain ⟨t, ht⟩ := hcne
      exact (Set.sInter_subset_of_mem ht).trans (hcS ht).2.2.2
  obtain ⟨L, -, hLmin⟩ := zorn_superset_nonempty S hchain L0 hL0
  obtain ⟨hLc, hLn, hLi, hLs⟩ := hLmin.prop
  refine ⟨L, hLn, hLi, fun p hp => ?_, fun r hr => ?_⟩
  · obtain ⟨u, rfl⟩ := hLs hp
    exact free_add u q0 free_of
  · have hsub : Set.range (fun u => u + r) ⊆ L := by
      rintro _ ⟨u, rfl⟩; exact hLi u r hr
    have hmem : Set.range (fun u => u + r) ∈ S :=
      ⟨(isCompact_range_add r).isClosed, ⟨r + r, r, rfl⟩, leftIdeal_range_add r,
        hsub.trans hLs⟩
    exact (hLmin.eq_of_subset hmem hsub).symm

section
variable (b : ℕ → Bool)

lemma F6 (hH : HypH b) (L : Set (Ultrafilter ℕ)) (hLi : LeftIdeal L) (hLf : ∀ p ∈ L, Free p)
    (hLm : ∀ r ∈ L, L = Set.range (fun u => u + r)) (e : Ultrafilter ℕ) (he : e ∈ L)
    (hee : e + e = e) (p q : Ultrafilter ℕ) (hp : p ∈ L) (hq : q ∈ L) :
    Φ b p ≠ J (Φ b q) := by
  intro hpq
  have he' : e ∈ Set.range (fun u => u + q) := hLm q hq ▸ he
  obtain ⟨u, hu⟩ := he'
  have hup : u + p ∈ Set.range (fun w => w + e) := hLm e he ▸ hLi u p hp
  obtain ⟨s, hs⟩ := hup
  simp only at hu hs
  have hJe : J (Φ b e) = Φ b (s + e) := by
    calc J (Φ b e) = J (Φ b (u + q)) := by rw [hu]
      _ = J (act u (Φ b q)) := by rw [F1]
      _ = act u (J (Φ b q)) := by rw [F2]
      _ = act u (Φ b p) := by rw [hpq]
      _ = Φ b (u + p) := by rw [F1]
      _ = Φ b (s + e) := by rw [hs]
  have hef : Free e := hLf e he
  have hq'f : Free (s + e) := free_add s e hef
  have hDe : Φ b (D e) = J (Φ b e) := by
    have := F4 b hH e hef
    rw [hee] at this
    rw [this, J_J]
  have hey : act e (Φ b e) = Φ b e := by rw [← F1, hee]
  have hqq : Φ b ((s + e) + (s + e)) = Φ b e := by
    rw [add_assoc, F1, F1, ← hJe, F2, hey, F2, ← F1, ← hJe, J_J]
  have hDq : Φ b (D (s + e)) = Φ b e := by
    funext i
    rw [F3, ← hJe, J_apply, ← F3 b e i, hDe, J_apply, Bool.not_not]
  have := F4 b hH (s + e) hq'f
  rw [hqq, hDq] at this
  have h0 := congrFun this (0, 0)
  rw [J_apply] at h0
  cases hc : Φ b e (0, 0) <;> rw [hc] at h0 <;> simp at h0

end

lemma clopen_sep {X : Type*} [TopologicalSpace X] [ZeroDimensionalSpace X] {K1 K2 : Set X}
    (h1 : IsCompact K1) (h2 : IsClosed K2) (hd : Disjoint K1 K2) :
    ∃ W, IsClopen W ∧ K1 ⊆ W ∧ Disjoint W K2 := by
  have : ∀ x ∈ K1, ∃ V, IsClopen V ∧ x ∈ V ∧ V ⊆ K2ᶜ := fun x hx =>
    exists_isClopen_mem_of_isOpen h2.isOpen_compl (Set.disjoint_left.1 hd hx)
  choose! V hV1 hV2 hV3 using this
  obtain ⟨t, ht, hcover⟩ := h1.elim_nhds_subcover V
    (fun x hx => (hV1 x hx).isOpen.mem_nhds (hV2 x hx))
  refine ⟨⋃ x ∈ t, V x, isClopen_biUnion_finset (fun x hx => hV1 x (ht x hx)), hcover, ?_⟩
  rw [Set.disjoint_iUnion_left]
  intro x
  rw [Set.disjoint_iUnion_left]
  intro hx
  exact Set.disjoint_left.2 (fun a ha hb => hV3 x (ht x hx) ha hb)

lemma Φ_cont (b : ℕ → Bool) : Continuous (Φ b) := by
  apply continuous_pi
  intro i
  rw [continuous_bool_rng true]
  have : (fun p : Ultrafilter ℕ => Φ b p i) ⁻¹' {true} =
      {p : Ultrafilter ℕ | {n | ψ b i n = true} ∈ p} := by
    ext p
    exact Φ_eq b p i true
  rw [this]
  exact ⟨ultrafilter_isClosed_basic _, ultrafilter_isOpen_basic _⟩

lemma ev_pure {F : Ultrafilter ℕ → Bool} (hF : Continuous F) (p : Ultrafilter ℕ) :
    ∀ᶠ n in (p : Filter ℕ), F (pure n) = F p := by
  have hO : F ⁻¹' {F p} ∈ 𝓝 p :=
    hF.continuousAt.preimage_mem_nhds ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
  obtain ⟨t, ⟨A, rfl⟩, hpt, hts⟩ := ultrafilterBasis_is_basis.mem_nhds_iff.1 hO
  filter_upwards [show A ∈ (p : Filter ℕ) from hpt] with n hn
  exact hts (show A ∈ (pure n : Ultrafilter ℕ) from hn)

theorem main (b : ℕ → Bool) (hH : HypH b) : False := by
  classical
  obtain ⟨L, hLn, hLi, hLf, hLm⟩ := exists_minimal
  obtain ⟨p0, hp0⟩ := hLn
  obtain ⟨e, he, hee⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left L ⟨p0, hp0⟩
    (by rw [hLm p0 hp0]; exact isCompact_range_add p0) (fun x _ y hy => hLi x y hy)
  have hLc : IsCompact L := by rw [hLm p0 hp0]; exact isCompact_range_add p0
  have hK1 : IsCompact (Φ b '' L) := hLc.image (Φ_cont b)
  have hK2 : IsCompact (J '' (Φ b '' L)) := hK1.image J_continuous
  have hd : Disjoint (Φ b '' L) (J '' (Φ b '' L)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hpq⟩
    exact F6 b hH L hLi hLf hLm e he hee p q hp hq hpq.symm
  obtain ⟨W, hWc, hW1, hW2⟩ := clopen_sep hK1 hK2.isClosed hd
  let G : Set Pt := (W \ J ⁻¹' W) ∪
    ({x | x (0, 0) = true} ∩ ((W ∩ J ⁻¹' W) ∪ (Wᶜ ∩ (J ⁻¹' W)ᶜ)))
  have hb0 : IsClopen {x : Pt | x (0, 0) = true} := by
    have : {x : Pt | x (0, 0) = true} = (fun x : Pt => x (0, 0)) ⁻¹' {true} := rfl
    rw [this]
    exact (continuous_bool_rng true).1 (continuous_apply _)
  have hWJ : IsClopen (J ⁻¹' W) := hWc.preimage J_continuous
  have hGc : IsClopen G :=
    (hWc.diff hWJ).union (hb0.inter ((hWc.inter hWJ).union (hWc.compl.inter hWJ.compl)))
  have hGJ : ∀ x, J x ∈ G ↔ x ∉ G := by
    intro x
    by_cases hx : x ∈ W <;> by_cases hjx : J x ∈ W <;> cases hb : x (0, 0) <;>
      simp [G, J_J, hx, hjx, hb, J_apply]
  have hMG : ∀ p ∈ L, Φ b p ∈ G := by
    intro p hp
    left
    refine ⟨hW1 ⟨p, hp, rfl⟩, fun h => Set.disjoint_left.1 hW2 h ⟨Φ b p, ⟨p, hp, rfl⟩, rfl⟩⟩
  let F : Ultrafilter ℕ → Bool := fun q => decide (Φ b q ∈ G)
  have hFc : Continuous F := by
    rw [continuous_bool_rng true]
    have : F ⁻¹' {true} = Φ b ⁻¹' G := by ext q; simp [F]
    rw [this]
    exact hGc.preimage (Φ_cont b)
  let h : ℕ → Bool := fun n => F (pure n)
  have hlim : ∀ (p : Ultrafilter ℕ) (γ : Bool), (∀ᶠ n in (p : Filter ℕ), h n = γ) → F p = γ := by
    intro p γ hp
    obtain ⟨n, hn1, hn2⟩ := (hp.and (ev_pure hFc p)).exists
    rw [← hn2]; exact hn1
  have hi : ∀ p : Ultrafilter ℕ, Free p → F (p + p) = !F (D p) := by
    intro p hp
    simp only [F, F4 b hH p hp, hGJ, decide_not]
  -- thickness of colour `true` on the evens
  have hthick : ∀ t, ∀ᶠ m in (p0 : Filter ℕ), h (t + m) = true := by
    intro t
    have h1 : F (pure t + p0) = true := by
      simp only [F, decide_eq_true_eq]; exact hMG _ (hLi _ _ hp0)
    have h2 := ev_pure hFc (pure t + p0)
    rw [h1, Ultrafilter.eventually_add] at h2
    exact h2
  have hblk : ∀ N n0 : ℕ, ∃ K, n0 ≤ K ∧ ∀ s < N, h (2 * (K + s)) = true := by
    intro N n0
    have h1 : ∀ᶠ m in (p0 : Filter ℕ), ∀ t ∈ Finset.range (2 * N + 2), h (t + m) = true :=
      (eventually_all_finset _).2 (fun t _ => hthick t)
    obtain ⟨m, hm1, hm2⟩ := (h1.and (free_ge (hLf p0 hp0) (2 * n0))).exists
    refine ⟨(m + 1) / 2, by omega, fun s hs => ?_⟩
    have := hm1 (2 * ((m + 1) / 2 + s) - m) (Finset.mem_range.2 (by omega))
    rwa [show 2 * ((m + 1) / 2 + s) - m + m = 2 * ((m + 1) / 2 + s) by omega] at this
  obtain ⟨V, hVinf, γ, hVm⟩ := thickT h true hblk
  have : NeBot (cofinite ⊓ 𝓟 V) := by
    rw [inf_principal_neBot_iff]
    intro U hU
    obtain ⟨x, hx1, hx2⟩ := (hVinf.sdiff hU).nonempty
    exact ⟨x, by simpa using hx2, hx1⟩
  let p : Ultrafilter ℕ := Ultrafilter.of (cofinite ⊓ 𝓟 V)
  have hple : (p : Filter ℕ) ≤ cofinite ⊓ 𝓟 V := Ultrafilter.of_le _
  have hpf : Free p := hple.trans inf_le_left
  have hVp : ∀ᶠ x in (p : Filter ℕ), x ∈ V := hple.trans inf_le_right (mem_principal_self V)
  have hD : F (D p) = γ := by
    apply hlim
    rw [D, Ultrafilter.coe_map, eventually_map]
    filter_upwards [hVp] with x hx
    rw [two_mul]; exact hVm x hx x hx
  have hS : F (p + p) = γ := by
    apply hlim
    rw [Ultrafilter.eventually_add]
    filter_upwards [hVp] with x hx
    filter_upwards [hVp] with y hy
    exact hVm x hx y hy
  have := hi p hpf
  rw [hS, hD] at this
  cases γ <;> simp at this

end OwingsAux

theorem BR.solution : Boundless.Problems.Curated.OwingsSumsetColouring.Goal := by
  intro c
  by_contra hne
  exact OwingsAux.main c (fun A hA hpos γ hm => hne ⟨A, hA, hpos, γ, hm⟩)
