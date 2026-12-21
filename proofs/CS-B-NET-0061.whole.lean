import Boundless.Problems.Curated.CirculantBandwidthOptimalBFBAllgather
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open Finset Boundless.Problems.Curated.CirculantBandwidthOptimalBFBAllgather
namespace MissingLink
abbrev V := Fin 12
def a (i : Fin 4) : ℕ := if i = 0 then 1 else i.val + 2
abbrev adj := circAdj 12 4 a
instance decAdj (u v : V) : Decidable (adj u v) := by
  unfold adj circAdj
  infer_instance

theorem valid : ValidSteps 12 4 a := by
  unfold ValidSteps
  decide +kernel

theorem cover : ∀ u v : V, u = v ∨ adj u v ∨ ∃ p, adj u p ∧ adj p v := by
  decide +kernel

theorem blocked : ∀ s : V, adj s 0 → s = 4 ∨ adj s 4 := by
  decide +kernel

theorem d0 (u : V) : IsDist a u u 0 := by
  refine ⟨⟨[u],trivial,rfl,rfl,rfl⟩,?_⟩
  rintro (_|⟨x,xs⟩) _ h _
  · cases h
  · simp

theorem d1 {u v : V} (hne : u ≠ v) (h : adj u v) : IsDist a u v 1 := by
  refine ⟨⟨[u,v],⟨h,trivial⟩,rfl,rfl,rfl⟩,?_⟩
  intro w _ hf hl
  match w with
  | [] => cases hf
  | [x] =>
    change some x = some u at hf
    change some x = some v at hl
    exact (hne ((Option.some.inj hf).symm.trans (Option.some.inj hl))).elim
  | _::_::_ => simp

theorem d2 {u v : V} (hne : u ≠ v) (h : ¬adj u v) : IsDist a u v 2 := by
  obtain ⟨p,hp,hv⟩ := ((cover u v).resolve_left hne).resolve_left h
  refine ⟨⟨[u,p,v],⟨hp,hv,trivial⟩,rfl,rfl,rfl⟩,?_⟩
  intro w hw hf hl
  match w with
  | [] => cases hf
  | [x] =>
    change some x = some u at hf
    change some x = some v at hl
    exact (hne ((Option.some.inj hf).symm.trans (Option.some.inj hl))).elim
  | [x,y] =>
    change some x = some u at hf
    change some y = some v at hl
    cases Option.some.inj hf
    cases Option.some.inj hl
    exact (h hw.1).elim
  | _::_::_::_ => simp

theorem connected : IsConnected 12 4 a := by
  intro u v
  by_cases he : u = v
  · subst v; exact ⟨0,d0 u⟩
  by_cases h : adj u v
  · exact ⟨1,d1 he h⟩
  exact ⟨2,d2 he h⟩

theorem uniq {u v : V} {i j : ℕ} (hi : IsDist a u v i) (hj : IsDist a u v j) : i=j := by
  obtain ⟨⟨w,hw,hf,hl,hc⟩,hli⟩ := hi
  obtain ⟨⟨z,hz,hf',hl',hc'⟩,hlj⟩ := hj
  have h1 := hli z hz hf' hl'
  have h2 := hlj w hw hf hl
  omega

theorem first {s : V} (h : IsDist a s 0 1) : adj s 0 := by
  by_cases h0 : s = 0
  · subst s; have := uniq h (d0 0); omega
  by_contra hn
  have := uniq h (d2 h0 hn)
  omega

theorem noTraffic {T : ℕ} (S : Schedule 12 4 T a) (bf : IsBFB S)
    (t : Fin T) (ht : t.val = 1) (s : V) : S.send t 0 4 s = 0 := by
  refine le_antisymm (le_of_not_gt ?_) (S.nonneg _ _ _ _)
  intro h
  obtain ⟨h0,h4⟩ := bf.1 t 0 4 s h
  rw [ht] at h0 h4
  rcases blocked s (first h0) with hs|hs
  · subst s; have := uniq h4 (d0 4); omega
  · by_cases he : s = 4
    · subst s; have := uniq h4 (d0 4); omega
    have := uniq h4 (d1 he hs)
    omega

theorem impossible {T : ℕ} (S : Schedule 12 4 T a) (bf : IsBFB S) (bw : IsBWOptimal S) : False := by
  have hd : IsDist a 0 2 2 := d2 (by decide) (by decide +kernel)
  have hh : ∀ t p, S.send t p 2 0 = 0 := by
    intro t p
    refine le_antisymm (le_of_not_gt ?_) (S.nonneg _ _ _ _)
    intro hp
    have ht := uniq (bf.1 t p 2 0 hp).2 hd
    obtain ⟨L,hl⟩ := bw.1 t
    have hL := hl 0 4 (by exact (show adj 0 4 by decide +kernel))
    rw [sum_eq_zero (fun s _ => noTraffic S bf t (by omega) s)] at hL
    have hle := single_le_sum (f := S.send t p 2) (fun i _ => S.nonneg t p 2 i) (mem_univ 0)
    rw [hl p 2 (S.onEdges t p 2 0 hp)] at hle
    exact hp.not_ge (hle.trans hL.ge)
  have he := bw.2.1 0 2 (by decide)
  simp [hh] at he
end MissingLink

theorem BR.solution : ¬ Boundless.Problems.Curated.CirculantBandwidthOptimalBFBAllgather.Goal := by
  intro h
  obtain ⟨_,S,_,bf,bw⟩ := h 12 4 MissingLink.a (by decide) (by decide) MissingLink.valid MissingLink.connected
  exact MissingLink.impossible S bf bw
