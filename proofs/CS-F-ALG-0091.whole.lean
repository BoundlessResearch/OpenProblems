import Boundless.Problems.Curated.SeriesParallelSlowdownFourThirds
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset Boundless.Problems.Curated.SeriesParallelSlowdownFourThirds
namespace Six
def G : ActivityNetwork 6 where
  prec i j := i.val < 3 ∧ 3 ≤ j.val ∧ i.val + 3 ≤ j.val
  irrefl := by intro i; omega
  trans := by intro i j k; omega

def len (i : Fin 6) := if i.val < 3 then i.val+1 else 6-i.val
noncomputable def t (i : Fin 6) : ℝ := len i

theorem small (S : Finset (Fin 6)) (h : IsChain G S) : ∑ i ∈ S, t i ≤ 4 := by
  have two (x y : Fin 6) (hx : x ∈ S) (hy : y ∈ S) (p : G.prec x y) :
      ∑ i ∈ S, t i ≤ 4 := by
    have e : S = {x,y} := by
      ext z
      simp only [mem_insert,mem_singleton]
      constructor
      · intro hz
        by_contra! hn
        have h₁ := h x hx z hz (Ne.symm hn.1)
        have h₂ := h y hy z hz (Ne.symm hn.2)
        simp only [G] at p h₁ h₂
        omega
      · rintro (rfl|rfl) <;> assumption
    have ne : x ≠ y := by rintro rfl; exact G.irrefl _ p
    rw [e,sum_pair ne]
    unfold t
    exact_mod_cast (show len x + len y ≤ 4 by simp only [G] at p; unfold len; split_ifs <;> omega)
  by_cases hc : 1 < S.card
  · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hc
    exact (h x hx y hy ne).elim (two x y hx hy) (two y x hy hx)
  by_cases hz : S.card = 0
  · simp [card_eq_zero.mp hz]
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  rw [sum_singleton]
  unfold t
  exact_mod_cast (show len x ≤ 4 by unfold len; split <;> omega)

variable {H : ActivityNetwork 6} {a b c d : Fin 6}

theorem force (h : IsSeriesParallel H) (ac : H.prec a c) (ad : H.prec a d)
    (bd : H.prec b d) (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    H.prec a b ∨ H.prec b c ∨ H.prec c d := by
  by_contra! hn
  exact h ⟨a,b,c,d,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.1,ne.2.2.2.2.1,ne.2.2.2.2.2,
    ac,ad,bd,hn.1,fun ba => hn.2.1 (H.trans _ _ _ ba ac),hn.2.1,
    fun cb => hn.1 (H.trans _ _ _ ac cb),hn.2.2,fun dc => hn.2.1 (H.trans _ _ _ bd dc)⟩

theorem addFront {S : Finset (Fin 6)} (h : IsChain H S) (p : ∀ j ∈ S, H.prec a j) :
    IsChain H (insert a S) := by
  intro x hx y hy ne
  rcases mem_insert.mp hx with h₁|h₂ <;> rcases mem_insert.mp hy with h₃|h₄
  · exact (ne (h₁.trans h₃.symm)).elim
  · rw [h₁]; exact Or.inl (p y h₄)
  · rw [h₃]; exact Or.inr (p x h₂)
  · exact h _ h₂ _ h₄ ne

theorem pair (ab : H.prec a b) : IsChain H {a,b} := by
  refine addFront ?_ (by simpa using ab)
  simp [Boundless.Problems.Curated.SeriesParallelSlowdownFourThirds.IsChain]

theorem triple (ab : H.prec a b) (bc : H.prec b c) : IsChain H {a,b,c} := by
  apply addFront (pair bc)
  simp [ab,H.trans _ _ _ ab bc]

end Six
open Six
theorem BR.disproof : ¬ (Boundless.Problems.Curated.SeriesParallelSlowdownFourThirds.Goal) := by
  intro h
  have pos (v) : 0 < t v := by
    unfold t
    exact_mod_cast (show 0 < len v by unfold len; split <;> omega)
  obtain ⟨H,x,y,⟨ext,sp⟩,⟨_,S,hs,he⟩,⟨bound,_⟩,ratio⟩ := h 6 (by decide) G t pos
  have lt : y < 6 := by linarith [small S hs]
  have ad := ext 0 3 (by change _ < 3 ∧ 3 ≤ _ ∧ _ + 3 ≤ _; decide)
  have ae := ext 0 4 (by change _ < 3 ∧ 3 ≤ _ ∧ _ + 3 ≤ _; decide)
  have af := ext 0 5 (by change _ < 3 ∧ 3 ≤ _ ∧ _ + 3 ≤ _; decide)
  have be := ext 1 4 (by change _ < 3 ∧ 3 ≤ _ ∧ _ + 3 ≤ _; decide)
  have bf := ext 1 5 (by change _ < 3 ∧ 3 ≤ _ ∧ _ + 3 ≤ _; decide)
  have cf := ext 2 5 (by change _ < 3 ∧ 3 ≤ _ ∧ _ + 3 ≤ _; decide)
  have t0 : t 0 = 1 := by unfold t; exact_mod_cast (show len 0 = 1 by decide)
  have t1 : t 1 = 2 := by unfold t; exact_mod_cast (show len 1 = 2 by decide)
  have t2 : t 2 = 3 := by unfold t; exact_mod_cast (show len 2 = 3 by decide)
  have t3 : t 3 = 3 := by unfold t; exact_mod_cast (show len 3 = 3 by decide)
  have t4 : t 4 = 2 := by unfold t; exact_mod_cast (show len 4 = 2 by decide)
  have t5 : t 5 = 1 := by unfold t; exact_mod_cast (show len 5 = 1 by decide)
  have noBC (bc : H.prec 1 2) : False := by
    have := bound _ (triple bc cf)
    norm_num [t1,t2,t5] at this
    linarith
  have noCD (cd : H.prec 2 3) : False := by
    have := bound _ (pair cd)
    norm_num [t2,t3] at this
    linarith
  have noDE (de : H.prec 3 4) : False := by
    have := bound _ (triple ad de)
    norm_num [t0,t3,t4] at this
    linarith
  have noBD (bd : H.prec 1 3) : False := by
    have df := ((force sp bd bf cf (by decide)).resolve_left noBC).resolve_left noCD
    have := bound _ (triple bd df)
    norm_num [t1,t3,t5] at this
    linarith
  have noCE (ce : H.prec 2 4) : False := by
    have ac := (force sp ad ae ce (by decide)).resolve_right (fun o => o.elim noCD noDE)
    have := bound _ (triple ac ce)
    norm_num [t0,t2,t4] at this
    linarith
  have ab := (force sp ad ae be (by decide)).resolve_right (fun o => o.elim noBD noDE)
  have ef := ((force sp be bf cf (by decide)).resolve_left noBC).resolve_left noCE
  have := bound _ (addFront (a := 0) (triple be ef) (by simp [ab,ae,af]))
  norm_num [t0,t1,t4,t5] at this
  linarith

theorem BR.solution : ¬ (Boundless.Problems.Curated.SeriesParallelSlowdownFourThirds.Goal) := by
  exact BR.disproof
