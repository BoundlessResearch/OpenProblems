import Boundless.Problems.Curated.RelaxedBroadcastPolynomialOverhead
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Function Boundless.Problems.Curated.RelaxedBroadcastPolynomialOverhead
-- Fraigniaud and Harutyunyan, Sparse Relaxed Broadcast Graphs,
-- arXiv:2607.07260, Section 5, Conjecture 1.
-- One schedule supplies a forest on the last L rounds. Every other
-- possible source must be near a root or an ancestor of a surplus edge.
namespace LastRounds
variable {n : ℕ} {G : SimpleGraph (Fin n)}
abbrev Plan (n : ℕ) := ℕ → Fin n → Fin n

theorem size_all (n : ℕ) : (Set.univ : Set (Fin n)).ncard = n := by
  simp

theorem growth (s : Fin n) (f : Plan n) (t : ℕ) :
    (informed G s f t).ncard ≤ 2^t := by
  induction t with
  | zero => simp [informed]
  | succ t ih =>
    let I := informed G s f t
    have h : informed G s f (t+1) ⊆ I ∪ (f t '' I) := by
      rw [informed]
      rintro x (hx|⟨u,hu,e,_⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨u,hu,e⟩
    have hi : I.ncard ≤ 2^t := ih
    rw [pow_succ]
    exact (Set.ncard_le_ncard h).trans ((Set.ncard_union_le _ _).trans (by
      have := Set.ncard_image_le (s := I) (f := f t)
      omega))

-- Removing a region with only one gateway leaves at most a doubling
-- of the population outside, if that gateway is counted from the start.
theorem escape (s u : Fin n) (f : Plan n) (A : Set (Fin n))
    (gate : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∨ y = u)
    (r : ℕ) (inside : informed G s f r ⊆ A ∪ {u}) (t : ℕ) :
    ((informed G s f (r+t) \ A) ∪ {u}).ncard ≤ 2^t := by
  induction t with
  | zero =>
    have h : (informed G s f (r+0) \ A) ∪ {u} ⊆ ({u} : Set (Fin n)) := by
      rintro x (⟨hx,hx'⟩|hx)
      · exact (inside hx).resolve_left hx'
      · exact hx
    exact (Set.ncard_le_ncard h).trans (by simp)
  | succ t ih =>
    let I := (informed G s f (r+t) \ A) ∪ {u}
    have h : (informed G s f (r+t.succ) \ A) ∪ {u} ⊆ I ∪ (f (r+t) '' I) := by
      rw [show r+t.succ=r+t+1 by omega, informed]
      rintro y (⟨hy,hn⟩|hy)
      · rcases hy with hy|⟨x,hx,he,ha⟩
        · exact Or.inl (Or.inl ⟨hy,hn⟩)
        by_cases hxa : x ∈ A
        · exact Or.inl (Or.inr ((gate x hxa y ha).resolve_left hn))
        exact Or.inr ⟨x,Or.inl ⟨hx,hxa⟩,he⟩
      · exact Or.inl (Or.inr hy)
    have hi : I.ncard ≤ 2^t := ih
    rw [pow_succ]
    exact (Set.ncard_le_ncard h).trans ((Set.ncard_union_le _ _).trans (by
      have := Set.ncard_image_le (s := I) (f := f (r+t))
      omega))

end LastRounds

open Function Boundless.Problems.Curated.RelaxedBroadcastPolynomialOverhead
namespace LastRounds
variable {n L B : ℕ} {G : SimpleGraph (Fin n)}
-- Height records first reception relative to the cutoff B.
structure Forest (G : SimpleGraph (Fin n)) (L B : ℕ) where
  p : Fin n → Fin n
  h : Fin n → ℕ
  calls : Fin L → Fin n → Fin n
  limit : ∀ x, h x ≤ L
  roots : {x | h x = 0}.ncard ≤ 2^B
  zero : ∀ x, h x = 0 → p x = x
  down : ∀ x, 0 < h x → h (p x) < h x ∧ G.Adj (p x) x ∧ ∃ i, calls i (p x) = x

theorem makeForest (s : Fin n) (f : Plan n) (hf : ∀ x, x ∈ informed G s f (B+L)) :
    Nonempty (Forest G L B) := by
  classical
  have hex : ∀ x, ∃ j, x ∈ informed G s f (B+j) := fun x => ⟨L,hf x⟩
  let h := fun x => Nat.find (hex x)
  have hlim : ∀ x, h x ≤ L := fun x => Nat.find_min' (hex x) (hf x)
  have hspec : ∀ x, x ∈ informed G s f (B+h x) := fun x => Nat.find_spec (hex x)
  have hpar : ∀ x, ∃ y, (h x = 0 → y = x) ∧ (0 < h x →
      h y < h x ∧ G.Adj y x ∧ ∃ i : Fin L, f (B+i.val) y = x) := by
    intro x
    rcases e : h x with _|j
    · exact ⟨x, fun _ => rfl, by omega⟩
    have hi := hspec x
    rw [e,show B+j.succ=B+j+1 by omega,informed] at hi
    rcases hi with hi|⟨y,hy,hyx,ha⟩
    · have hh : h x ≤ j := Nat.find_min' (hex x) hi
      omega
    have hh : h y ≤ j := Nat.find_min' (hex y) hy
    have hj := hlim x
    exact ⟨y,by omega,fun _ => ⟨by omega,ha,⟨⟨j,by omega⟩,hyx⟩⟩⟩
  choose p hp using hpar
  have hr : {x | h x = 0} ⊆ informed G s f B := by
    intro x hx
    change h x = 0 at hx
    simpa only [hx, Nat.add_zero] using hspec x
  exact ⟨⟨p,h,fun i => f (B+i.val),hlim,(Set.ncard_le_ncard hr).trans (growth _ _ _),
    fun x => (hp x).1,fun x => (hp x).2⟩⟩

namespace Forest
variable (F : Forest G L B)
def late : Set (Fin n) := {x | 0 < F.h x}
def edge (x : Fin n) := s(F.p x,x)
def tree := F.edge '' F.late
def extra := G.edgeSet \ F.tree
noncomputable def tips : Set (Fin n) :=
  ((fun e : Sym2 (Fin n) => e.out.1) '' F.extra) ∪ ((fun e : Sym2 (Fin n) => e.out.2) '' F.extra)

theorem edges : F.tree ⊆ G.edgeSet := by
  rintro _ ⟨x,hx,rfl⟩
  exact G.mem_edgeSet.mpr (F.down x hx).2.1

theorem tree_count : n ≤ F.tree.ncard + 2^B := by
  have hi : Set.InjOn F.edge F.late := by
    intro x hx y hy e
    rcases Sym2.eq_iff.mp e with h|⟨h1,h2⟩
    · exact h.2
    have h3 := (F.down x hx).1
    have h4 := (F.down y hy).1
    rw [h1] at h3
    rw [← h2] at h4
    omega
  have ht : (Set.univ : Set (Fin n)) ⊆ F.late ∪ {x | F.h x=0} := by
    intro x _
    exact (Nat.eq_zero_or_pos (F.h x)).symm
  unfold tree
  rw [hi.ncard_image]
  have h := (Set.ncard_le_ncard ht).trans (Set.ncard_union_le _ _)
  rw [size_all] at h
  exact h.trans (Nat.add_le_add_left F.roots _)

theorem tips_count : F.tips.ncard ≤ 2 * F.extra.ncard := by
  unfold tips
  rw [two_mul]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add Set.ncard_image_le Set.ncard_image_le)

theorem classify {x y : Fin n} (hx : x ∉ F.tips) (ha : G.Adj x y) :
    F.p x = y ∨ F.p y = x := by
  have he : s(x,y) ∈ F.tree := by
    by_contra h
    have h' : s(x,y) ∈ F.extra := ⟨G.mem_edgeSet.mpr ha,h⟩
    apply hx
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(x,y)) with h1|h1
    · exact Or.inl ⟨_,h',h1.1⟩
    · exact Or.inr ⟨_,h',h1.2⟩
  obtain ⟨z,_,hz⟩ := he
  rcases Sym2.eq_iff.mp hz with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact Or.inr e
  · exact Or.inl e

theorem depth (x : Fin n) (i : ℕ) (h : 0 < F.h (F.p^[i] x)) :
    F.h (F.p^[i] x) + i ≤ F.h x := by
  induction i generalizing x with
  | zero => exact le_rfl
  | succ i ih =>
    rw [iterate_succ_apply] at h ⊢
    have hh := ih (F.p x) h
    rcases Nat.eq_zero_or_pos (F.h x) with hx|hx
    · rw [F.zero x hx] at hh h
      omega
    have := (F.down x hx).1
    omega
end Forest
end LastRounds

open Function Boundless.Problems.Curated.RelaxedBroadcastPolynomialOverhead
namespace LastRounds.Forest
variable {n L B : ℕ} {G : SimpleGraph (Fin n)} (F : Forest G L B)
noncomputable def marked : Set (Fin n) :=
  {x | F.h x = 0} ∪ (fun t : Fin (L+1) × Fin n => F.p^[t.1.val] t.2) ''
    ((Set.univ : Set (Fin (L+1))) ×ˢ F.tips)

theorem marks : F.marked.ncard ≤ 2^B + (L+1)*(2*F.extra.ncard) := by
  unfold marked
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add F.roots (le_trans (Set.ncard_image_le (s := (Set.univ : Set (Fin (L+1))) ×ˢ F.tips)) ?_))
  rw [Set.ncard_prod,size_all]
  exact Nat.mul_le_mul_left _ F.tips_count

def below (u : Fin n) : Set (Fin n) := {x | ∃ j, 0 < j ∧ F.p^[j] x = u}

theorem shallow {u : Fin n} (hu : u ∉ F.marked) {x : Fin n} {j : ℕ}
    (hx : F.p^[j] x = u) : j ≤ L ∧ x ∉ F.tips := by
  have hp : 0 < F.h u := Nat.pos_of_ne_zero (fun e => hu (Or.inl e))
  have hh := F.depth x j (by rw [hx];exact hp)
  have hl := F.limit x
  have hj : j ≤ L := by omega
  exact ⟨hj,fun h => hu (Or.inr ⟨(⟨j,by omega⟩,x),⟨Set.mem_univ _,h⟩,hx⟩)⟩

theorem stepUp {u : Fin n} (hu : u ∉ F.marked) {x y : Fin n} {j : ℕ}
    (hj : 0 < j) (hx : F.p^[j] x = u) (hxy : G.Adj x y) :
    ∃ i, j ≤ i+1 ∧ F.p^[i] y = u := by
  rcases F.classify (F.shallow hu hx).2 hxy with ha|ha
  · cases j with
    | zero => omega
    | succ j =>
      rw [iterate_succ_apply,ha] at hx
      exact ⟨j,le_rfl,hx⟩
  · exact ⟨j+1,by omega,by rw [iterate_succ_apply,ha,hx]⟩

theorem barrier {u : Fin n} (hu : u ∉ F.marked) :
    ∀ x ∈ F.below u, ∀ y, G.Adj x y → y ∈ F.below u ∨ y = u := by
  rintro x ⟨j,hj,hx⟩ y ha
  obtain ⟨i,_,hi⟩ := F.stepUp hu hj hx ha
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · exact Or.inr hi
  exact Or.inl ⟨i,hp,hi⟩

theorem delay (s : Fin n) (f : Plan n) (r : ℕ) (hu : F.p^[r] s ∉ F.marked) :
    informed G s f r ⊆ F.below (F.p^[r] s) ∪ {F.p^[r] s} := by
  have claim : ∀ t, t ≤ r → ∀ x ∈ informed G s f t, ∃ j, r ≤ t+j ∧ F.p^[j] x = F.p^[r] s := by
    intro t
    induction t with
    | zero =>
      intro _ x hx
      rw [informed,Set.mem_singleton_iff] at hx
      exact ⟨r,by omega,by rw [hx]⟩
    | succ t ih =>
      intro ht x hx
      rw [informed] at hx
      rcases hx with hx|⟨v,hv,_,hadj⟩
      · obtain ⟨j,hj,h⟩ := ih (by omega) x hx
        exact ⟨j,by omega,h⟩
      obtain ⟨j,hj,h⟩ := ih (by omega) v hv
      obtain ⟨i,hi,he⟩ := F.stepUp hu (by omega : 0 < j) h hadj
      exact ⟨i,by omega,he⟩
  intro x hx
  obtain ⟨j,_,he⟩ := claim r le_rfl x hx
  rcases Nat.eq_zero_or_pos j with rfl|hp
  · exact Or.inr he
  exact Or.inl ⟨j,hp,he⟩


open Finset
noncomputable def hub : Set (Fin n) := F.marked ∪ {x | n < 2*(F.below x).ncard}

lemma hubUp {x : Fin n} (hx : x ∈ F.hub) : F.p x ∈ F.hub := by
  by_contra hn
  have out : F.p x ∉ F.marked := fun e => hn (Or.inl e)
  rcases hx with (hz | ⟨⟨j,y⟩,⟨_,hy⟩,he⟩) | h
  · exact out (Or.inl (by rw [F.zero x hz];exact hz))
  · change F.p^[j.val] y = x at he
    exact (F.shallow out (show F.p^[j.val+1] y = F.p x by
      rw [iterate_succ_apply',he])).2 hy
  have sub : F.below x ⊆ F.below (F.p x) := by
    rintro y ⟨j,_,he⟩
    exact ⟨j+1,by omega,by rw [iterate_succ_apply',he]⟩
  exact hn (Or.inr (lt_of_lt_of_le h (Nat.mul_le_mul_left 2 (Set.ncard_le_ncard sub))))

lemma hubSize : F.hub.ncard ≤ 2^B+(L+1)*(2*F.extra.ncard)+(L+1) := by
  classical
  let W := F.hub \ F.marked
  suffices W.ncard ≤ L+1 by
    have sub : F.hub ⊆ F.marked ∪ W := fun x hx => or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add F.marks this))
  by_cases emp : W = ∅
  · simp [emp]
  obtain ⟨y,hy⟩ := Set.nonempty_iff_ne_empty.mpr emp
  obtain ⟨z,hz,hm⟩ := exists_max_image (univ.filter fun z => z ∈ W) F.h
    ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have zw := (mem_filter.mp hz).2
  let path := fun j : Fin (L+1) => F.p^[j.val] z
  have sub : W ⊆ path '' Set.univ := by
    intro x hx
    have xx : n < 2*(F.below x).ncard := hx.1.resolve_left hx.2
    have zz : n < 2*(F.below z).ncard := zw.1.resolve_left zw.2
    have ne : ¬ Disjoint (F.below x) (F.below z) := by
      intro dj
      have h := Set.ncard_le_ncard (Set.subset_univ (F.below x ∪ F.below z))
      rw [size_all,Set.ncard_union_eq dj] at h
      omega
    obtain ⟨v,⟨i,_,hi⟩,⟨j,_,hj⟩⟩ := Set.not_disjoint_iff.mp ne
    rcases le_or_gt j i with le|lt
    · have eq : F.p^[i-j] z = x := by
        rw [← hj,← iterate_add_apply,Nat.sub_add_cancel le,hi]
      exact ⟨⟨i-j,Nat.lt_succ_of_le (F.shallow hx.2 eq).1⟩,Set.mem_univ _,eq⟩
    have eq : F.p^[j-i] x = z := by
      rw [← hi,← iterate_add_apply,Nat.sub_add_cancel lt.le,hj]
    have dep := F.depth x (j-i) (by rw [eq];exact Nat.pos_of_ne_zero (fun e => zw.2 (Or.inl e)))
    rw [eq] at dep
    have := hm x (mem_filter.mpr ⟨mem_univ _,hx⟩)
    omega
  exact (Set.ncard_le_ncard sub).trans (le_trans (Set.ncard_image_le (f := path) (s := Set.univ)) (by rw [size_all]))

def reaches (x : Fin n) (j : ℕ) := ∃ v, F.p^[j] v = x
open Classical in
noncomputable def tall (x : Fin n) := Nat.findGreatest (F.reaches x) L

lemma attains (x : Fin n) : ∃ v, F.p^[F.tall x] v = x := by
  classical
  exact Nat.findGreatest_spec (P := F.reaches x) (Nat.zero_le L) ⟨x,rfl⟩

lemma higher (x : Fin n) (h : F.p x ∉ F.hub) : F.tall x + 1 ≤ F.tall (F.p x) := by
  classical
  obtain ⟨v,hv⟩ := F.attains x
  have e : F.p^[F.tall x+1] v = F.p x := by rw [iterate_succ_apply',hv]
  exact Nat.le_findGreatest (F.shallow (fun he => h (Or.inl he)) e).1 ⟨v,e⟩

lemma golden : 1 < phi ∧ phi < 2 ∧ phi * phi = phi + 1 := by
  unfold phi
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have z := Real.sqrt_nonneg 5
  refine ⟨?_,?_,?_⟩ <;> nlinarith

noncomputable def mass (w : Fin n → ℝ) (S : Set (Fin n)) :=
  ∑ x ∈ (Set.toFinite S).toFinset, w x

lemma massBound {w : Fin n → ℝ} {S : Set (Fin n)} {C : ℝ}
    (h1 : ∀ x, 1 ≤ w x) (h2 : ∀ x, w x ≤ C) :
    (S.ncard : ℝ) ≤ mass w S ∧ mass w S ≤ S.ncard * C := by
  unfold mass
  rw [Set.ncard_eq_toFinset_card S]
  constructor
  · simpa using (sum_le_sum (s := (Set.toFinite S).toFinset) (f := fun _ => (1:ℝ))
      (g := w) (fun x _ => h1 x))
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul (Set.toFinite S).toFinset w C (fun x _ => h2 x)

lemma advance (w : Fin n → ℝ) (hw : ∀ x, 1 ≤ w x)
    (S U : Set (Fin n)) (f : Fin n → Fin n)
    (inc : S ⊆ U) (new : ∀ y ∈ U, y ∉ S → F.p y ∈ S ∧ f (F.p y) = y ∧
      phi * w y ≤ w (F.p y)) : mass w U ≤ phi * mass w S := by
  classical
  let A := (Set.toFinite S).toFinset
  let D := (Set.toFinite U).toFinset
  have ad : A ⊆ D := by
    intro x hx
    simpa [D] using inc (show x ∈ S by simpa [A] using hx)
  have hn (y) (hy : y ∈ D \ A) := new y (by simpa [D] using (mem_sdiff.mp hy).1)
    (by simpa [A] using (mem_sdiff.mp hy).2)
  have sum : ∑ y ∈ D \ A, phi * w y ≤ ∑ x ∈ A, w x := by
    apply sum_le_sum_of_injOn F.p
    · intro x hx y hy eq
      exact (hn x hx).2.1.symm.trans ((congrArg f eq).trans (hn y hy).2.1)
    · exact image_subset_iff.mpr fun y hy => by simpa [A] using (hn y hy).1
    · exact fun y hy => (hn y hy).2.2
    exact fun x _ _ => le_trans zero_le_one (hw x)
  rw [← mul_sum] at sum
  change ∑ y ∈ D, w y ≤ phi * ∑ x ∈ A, w x
  rw [← sum_sdiff ad]
  apply le_of_mul_le_mul_left _ (lt_trans zero_lt_one golden.1)
  rw [← mul_assoc phi phi, golden.2.2]
  linarith

noncomputable def view (s u : Fin n) (f : Plan n) (t : ℕ) :=
  F.hub ∪ ((informed G s f t \ F.below u) ∪ {u})

lemma flow (s u : Fin n) (f : Plan n) (r : ℕ)
    (hu : u ∉ F.hub) (par : F.p u ∈ F.hub)
    (start : informed G s f r ⊆ F.below u ∪ {u}) (t : ℕ) :
    (∀ x ∈ F.view s u f (r+t), F.p x ∈ F.view s u f (r+t)) ∧
    (∀ y ∈ F.view s u f (r+t+1), y ∉ F.view s u f (r+t) →
      F.p y ∈ F.view s u f (r+t) ∧ f (r+t) (F.p y) = y) := by
  have gate := F.barrier (show u ∉ F.marked from fun e => hu (Or.inl e))
  have step (j) (h : ∀ x ∈ F.view s u f j, F.p x ∈ F.view s u f j)
      (y) (hy : y ∈ F.view s u f (j+1)) (hn : y ∉ F.view s u f j) :
      F.p y ∈ F.view s u f j ∧ f j (F.p y) = y := by
    have out : y ∉ F.hub := fun e => hn (Or.inl e)
    obtain ⟨hi,ny⟩ := (hy.resolve_left out).resolve_right (fun e => hn (Or.inr (Or.inr e)))
    rw [informed] at hi
    obtain ⟨x,hx,eq,adj⟩ := hi.resolve_left (fun e => hn (Or.inr (Or.inl ⟨e,ny⟩)))
    have nx : x ∉ F.below u := fun e => hn (Or.inr (Or.inr ((gate x e y adj).resolve_left ny)))
    have xx : x ∈ F.view s u f j := Or.inr (Or.inl ⟨hx,nx⟩)
    have no : y ∉ F.tips := (F.shallow (show y ∉ F.marked from fun e => out (Or.inl e))
      (show F.p^[0] y = y from rfl)).2
    rcases F.classify no adj.symm with e|e
    · rw [e];exact ⟨xx,eq⟩
    exact False.elim (hn (e ▸ h x xx))
  suffices h : ∀ x ∈ F.view s u f (r+t), F.p x ∈ F.view s u f (r+t) from ⟨h,step _ h⟩
  induction t with
  | zero =>
    rintro x (hx|⟨hx,hx'⟩|hx)
    · exact Or.inl (F.hubUp hx)
    · rw [(start hx).resolve_left hx']; exact Or.inl par
    rw [Set.mem_singleton_iff.mp hx]; exact Or.inl par
  | succ t ih =>
    have sub : F.view s u f (r+t) ⊆ F.view s u f (r+t+1) := by
      unfold view
      rw [informed]
      exact Set.union_subset_union_right _ (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_left))
    intro x hx
    apply sub
    by_cases e : x ∈ F.view s u f (r+t)
    · exact ih x e
    exact (step _ ih x hx e).1

lemma clockBound {T b : ℕ} (ht : BroadcastTimeLe G T) (hL : L = T)
    (hb : F.hub.ncard ≤ 2^b) :
    (n : ℝ) * phi^b ≤ 8 * (2:ℝ)^b * phi^T := by
  classical
  subst L
  have pos := lt_trans zero_lt_one golden.1
  by_cases all : ∀ x, x ∈ F.hub
  · have he : F.hub = Set.univ := Set.eq_univ_of_forall all
    rw [he,size_all] at hb
    have hpow : n ≤ 2^T := by
      by_cases hn : 0 < n
      · obtain ⟨f,hf⟩ := ht ⟨0,hn⟩
        have h := growth (G := G) ⟨0,hn⟩ f T
        rw [Set.eq_univ_of_forall hf,size_all] at h
        exact h
      exact (show n = 0 by omega).le.trans (Nat.zero_le _)
    rcases le_total b T with le|le
    · have h : (n:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hb
      have p := pow_le_pow_right₀ golden.1.le le
      nlinarith [mul_le_mul h p (pow_nonneg pos.le b) (by positivity),
        show 0 ≤ (2:ℝ)^b * phi^T by positivity]
    obtain ⟨j,he⟩ := Nat.exists_eq_add_of_le le
    subst b
    rw [pow_add,pow_add]
    have h : (n:ℝ) ≤ (2:ℝ)^T := by exact_mod_cast hpow
    have p := pow_le_pow_left₀ pos.le golden.2.1.le j
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul h p (by positivity) (by positivity)) (pow_nonneg pos.le T)
    nlinarith [show 0 ≤ (2:ℝ)^T * 2^j * phi^T by positivity]
  push Not at all
  obtain ⟨v,hv⟩ := all
  obtain ⟨u,hu,hm⟩ := exists_max_image (univ.filter fun x => x ∉ F.hub) F.tall
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  have un := (mem_filter.mp hu).2
  let r := F.tall u
  have small : 2*(F.below u).ncard ≤ n := not_lt.mp (fun e => un (Or.inr e))
  have mx (x) (hx : x ∉ F.hub) : F.tall x ≤ r := hm x (mem_filter.mpr ⟨mem_univ _,hx⟩)
  have par : F.p u ∈ F.hub := by
    by_contra no
    exact Nat.not_succ_le_self _ ((F.higher u no).trans (mx _ no))
  obtain ⟨s,hs⟩ := F.attains u
  change F.p^[r] s = u at hs
  have out : u ∉ F.marked := fun e => un (Or.inl e)
  have hr : r ≤ T := (F.shallow out hs).1
  obtain ⟨f,hf⟩ := ht s
  have start : informed G s f r ⊆ F.below u ∪ {u} := by
    have h := F.delay s f r (by rw [hs];exact out)
    rwa [hs] at h
  let J := F.view s u f
  have esc := escape (G := G) s u f (F.below u) (F.barrier out) r start
  have half : n ≤ 2*(J T).ncard := by
    have sub : (Set.univ : Set (Fin n)) ⊆ F.below u ∪ J T := by
      intro x _
      by_cases h : x ∈ F.below u
      · exact Or.inl h
      exact Or.inr (Or.inr (Or.inl ⟨hf x,h⟩))
    have h := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
    rw [size_all] at h
    omega
  by_cases short : T ≤ r+b
  · have e := esc (T-r)
    rw [Nat.add_sub_of_le hr] at e
    have sub : (Set.univ : Set (Fin n)) ⊆ F.below u ∪ ((informed G s f T \ F.below u) ∪ {u}) := by
      intro x _
      by_cases h : x ∈ F.below u
      · exact Or.inl h
      exact Or.inr (Or.inl ⟨hf x,h⟩)
    have h := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
    rw [size_all] at h
    have hn : (n:ℝ) ≤ 2 * (2:ℝ)^(T-r) := by exact_mod_cast (by omega : n ≤ 2*2^(T-r))
    obtain ⟨j,he⟩ := Nat.exists_eq_add_of_le (by omega : T-r ≤ b)
    rw [he,pow_add,pow_add]
    have hj := pow_le_pow_left₀ pos.le golden.2.1.le j
    have ht' := pow_le_pow_right₀ golden.1.le (Nat.sub_le T r)
    calc
      _ ≤ (2 * (2:ℝ)^(T-r)) * (phi^T * 2^j) := mul_le_mul hn
        (mul_le_mul ht' hj (by positivity) (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [show 0 ≤ (2:ℝ)^(T-r) * 2^j * phi^T by positivity]
  let ht' := fun x => if x ∈ F.hub then r+1 else F.tall x
  let w := fun x => phi ^ ht' x
  have low (x) : 1 ≤ w x := one_le_pow₀ golden.1.le
  have high (x) : w x ≤ phi^(r+1) := by
    apply pow_le_pow_right₀ golden.1.le
    unfold ht'
    split
    · exact le_rfl
    exact Nat.le_succ_of_le (mx _ ‹_›)
  have step (j : ℕ) : mass w (J (r+j+1)) ≤ phi * mass w (J (r+j)) := by
    apply F.advance w low _ _ (f (r+j))
    · unfold J view
      rw [informed]
      exact Set.union_subset_union_right _ (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_left))
    intro y hy hn
    have e := (F.flow s u f r un par start j).2 y hy hn
    refine ⟨e.1,e.2,?_⟩
    have ny : y ∉ F.hub := fun h => hn (Or.inl h)
    unfold w ht'
    rw [ite_eq_right ny,← pow_succ']
    apply pow_le_pow_right₀ golden.1.le
    split
    · exact Nat.succ_le_succ (mx y ny)
    exact F.higher _ ‹_›
  have card : (J (r+b)).ncard ≤ 2 * 2^b :=
    (Set.ncard_union_le _ _).trans (by have := esc b;omega)
  have base := (massBound (S := J (r+b)) low high).2
  have go (j : ℕ) : mass w (J (r+(b+j))) ≤ phi^j * ((2 * 2^b : ℝ)*phi^(r+1)) := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul]
      exact base.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity))
    | succ j ih =>
      rw [← Nat.add_assoc b j 1,← Nat.add_assoc r (b+j) 1,pow_succ', mul_assoc phi (phi^j)]
      exact (step _).trans (mul_le_mul_of_nonneg_left ih pos.le)
  let j := T-(r+b)
  have eq : r+(b+j) = T := by unfold j;omega
  have he := go j
  rw [eq] at he
  have h := (massBound (S := J T) low high).1.trans he
  have hn : (n:ℝ) ≤ 2*((J T).ncard:ℝ) := by exact_mod_cast half
  calc
    _ ≤ (2 * (phi^j * ((2*2^b:ℝ)*phi^(r+1)))) * phi^b :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 4*(2:ℝ)^b * phi^(j+(r+1)+b) := by rw [pow_add,pow_add];ring
    _ ≤ _ := by
      rw [show j+(r+1)+b = T+1 by omega,pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left golden.2.1.le (show 0 ≤ (2:ℝ)^b * phi^T by positivity)]
end LastRounds.Forest

namespace LastRounds
open Boundless.Problems.Curated.RelaxedBroadcastPolynomialOverhead Real Filter
lemma lg : logb 2 2 = 1 := by
  rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

lemma rate : 0 < logb 2 phi ∧ logb 2 phi < 1 := by
  refine ⟨logb_pos (by norm_num) Forest.golden.1,?_⟩
  rw [← lg]
  exact logb_lt_logb (by norm_num) (zero_lt_one.trans Forest.golden.1) Forest.golden.2.1

noncomputable def factor := (2:ℝ) ^ (3 / (1 - logb 2 phi))
lemma factorPos : 0 < factor := by unfold factor;positivity

lemma transform (n T b : ℕ) (hn : 0 < (n:ℝ)) (ε : ℝ)
    (ht : (T:ℝ) ≤ (1+ε)*logb 2 n)
    (hc : (n : ℝ) * phi^b ≤ 8 * (2:ℝ)^b * phi^T) :
    (n:ℝ)^(1-ε/alpha) ≤ factor * 2^b := by
  have hp := zero_lt_one.trans Forest.golden.1
  have hf := factorPos
  have h := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hc
  have l8 : logb 2 8 = 3 := by
    rw [show (8:ℝ) = 2^(3:ℕ) by norm_num,logb_pow,lg]
    norm_num
  rw [logb_mul (by positivity) (by positivity),logb_pow,
    logb_mul (by positivity) (by positivity),logb_mul (by norm_num) (by positivity),
    l8,logb_pow,logb_pow,lg] at h
  apply (logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  rw [logb_rpow_eq_mul_logb_of_pos hn,logb_mul hf.ne' (by positivity),logb_pow,lg]
  unfold factor
  rw [logb_rpow (by norm_num) (by norm_num)]
  have hr := rate.1
  have hd := sub_pos.mpr rate.2
  have ha : ε / alpha = ε * logb 2 phi / (1-logb 2 phi) := by
    unfold alpha
    rw [div_sub_one hr.ne',div_div_eq_mul_div]
  rw [ha]
  apply le_of_mul_le_mul_left _ hd
  have e : (1-logb 2 phi)*(1-ε*logb 2 phi/(1-logb 2 phi)) = 1-logb 2 phi-ε*logb 2 phi := by
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hd.ne']
  rw [← mul_assoc,e,mul_add,mul_div_cancel₀ _ hd.ne']
  linarith [mul_le_mul_of_nonneg_right ht hr.le]

lemma finiteBound {n T : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (ε : ℝ) (ht : (T:ℝ) ≤ (1+ε)*logb 2 n) (hb : BroadcastTimeLe G T) :
    (n:ℝ)^(1-ε/alpha) ≤ (4*factor*(2+ε))*logb 2 n*((G.edgeSet.ncard:ℝ)+2-n) := by
  let s : Fin n := ⟨0,by omega⟩
  obtain ⟨f,hf⟩ := hb s
  obtain ⟨F⟩ := makeForest (G := G) (L := T) (B := 0) s f (by simpa using hf)
  let e := G.edgeSet.ncard
  have edge : F.tree.ncard ≤ e := Set.ncard_le_ncard F.edges
  have tree := F.tree_count
  rw [pow_zero] at tree
  let K := 2 * (T+1) * (e+2-n)
  have hK : 1 < K := by
    unfold K
    have h := Nat.mul_le_mul_left (2*(T+1)) (show 1 ≤ e+2-n by omega)
    omega
  let b := Nat.clog 2 K
  have hhub : F.hub.ncard ≤ 2^b := by
    apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) K)
    have h := F.hubSize
    unfold Forest.extra at h
    rw [Set.ncard_sdiff F.edges,pow_zero] at h
    have hi := Nat.mul_le_mul_left (T+1) (show 2*(e-F.tree.ncard)+2 ≤ 2*(e+2-n) by omega)
    unfold K
    change F.hub.ncard ≤ 1+(T+1)*(2*(e-F.tree.ncard))+(T+1) at h
    nlinarith
  have hpow : 2^b ≤ 2*K := by
    have hh := Nat.pow_pred_clog_lt_self 2 hK
    change 2^b.pred < K at hh
    calc
      _ ≤ 2^(b.pred+1) := Nat.pow_le_pow_right (by decide) (by rw [Nat.pred_eq_sub_one];omega)
      _ ≤ _ := by rw [pow_succ'];exact Nat.mul_le_mul_left _ hh.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lg1 : 1 ≤ logb 2 n := by
    rw [← lg]
    exact logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have ha : 0 ≤ (e:ℝ)+2-n := sub_nonneg.mpr (by exact_mod_cast (show n ≤ e+2 by omega))
  have eq : (K:ℝ) = 2*((T:ℝ)+1)*((e:ℝ)+2-n) := by
    unfold K
    rw [Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hh := transform n T b hn' ε ht (F.clockBound hb rfl hhub)
  calc
    _ ≤ factor * (2 * (K:ℝ)) := hh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hpow) factorPos.le)
    _ = 4*factor*((T:ℝ)+1)*((e:ℝ)+2-n) := by rw [eq];ring
    _ ≤ 4*factor*((2+ε)*logb 2 n)*((e:ℝ)+2-n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (by norm_num) factorPos.le)) ha
    _ = _ := by unfold e;ring

lemma absorb (p D : ℝ) (hp : 0 < p) (hd : 0 < D) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 4*D*logb 2 n ≤ (n:ℝ)^p := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (isLittleO_log_rpow_atTop hp).bound (show 0 < Real.log 2 / (4*D) by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N,fun n hn => ?_⟩
  have e := hN n hn
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) p)] at e
  rw [Real.logb,← mul_div_assoc,div_le_iff₀ l]
  have w := (le_abs_self _).trans e
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 4*D)] at w
  linarith
end LastRounds

open LastRounds Boundless.Problems.Curated.RelaxedBroadcastPolynomialOverhead
theorem BR.solution : Boundless.Problems.Curated.RelaxedBroadcastPolynomialOverhead.Goal := by
  intro ε he ha
  have hα := he.trans ha
  let p := 1-ε/alpha
  let D := 4*factor*(2+ε)
  have hd : 0 < D := by have := factorPos;unfold D;positivity
  have hp : 0 < p := sub_pos.mpr ((div_lt_one hα).mpr ha)
  obtain ⟨N,hN⟩ := absorb p D hp hd
  refine ⟨1/(2*D),1,max N 2,by positivity,?_⟩
  intro n hn G T ht hb
  have hn' : 2 ≤ n := by omega
  have hh : (n:ℝ)^p ≤ D*Real.logb 2 n*((G.edgeSet.ncard:ℝ)+2-n) := finiteBound G hn' ε ht hb
  have hm := hN n (by omega)
  have hl : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < n by omega))
  rw [pow_one,← le_sub_iff_add_le',div_le_iff₀ hl,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*D)]
  change 1*(n:ℝ)^p ≤ _
  linarith
