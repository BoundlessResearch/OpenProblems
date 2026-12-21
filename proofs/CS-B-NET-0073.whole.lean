import Boundless.Problems.Curated.RelaxedBroadcastGraphLinearOverhead
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Function Boundless.Problems.Curated.RelaxedBroadcastGraphLinearOverhead
-- Fraigniaud and Harutyunyan, Sparse Relaxed Broadcast Graphs,
-- arXiv:2607.07260, Section 5, Conjecture 2.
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

def spread (p : Fin n → Fin n) (S : Set (Fin n)) : ℕ → Set (Fin n)
  | 0 => S
  | j+1 => spread p S j ∪ p ⁻¹' (spread p S j)

theorem spread_mem {p : Fin n → Fin n} {S : Set (Fin n)} {x : Fin n} {j t : ℕ}
    (hj : j ≤ t) (hx : p^[j] x ∈ S) : x ∈ spread p S t := by
  induction t generalizing j x with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hj; exact hx
  | succ t ih =>
    rw [spread]
    cases j with
    | zero => exact Or.inl (ih (Nat.zero_le _) hx)
    | succ j => exact Or.inr (ih (Nat.le_of_succ_le_succ hj) (by rw [iterate_succ_apply] at hx; exact hx))

theorem spread_size {p : Fin n → Fin n} {L : ℕ}
    (f : Fin L → Fin n → Fin n)
    (hp : ∀ x, p x = x ∨ ∃ i, f i (p x) = x)
    (S : Set (Fin n)) (t : ℕ) : (spread p S t).ncard ≤ (L+1)^t * S.ncard := by
  induction t with
  | zero => simp [spread]
  | succ t ih =>
    let U := spread p S t
    let V := (Set.univ : Set (Fin L)) ×ˢ U
    let b := fun w : Fin L × Fin n => f w.1 w.2
    have h : spread p S (t+1) ⊆ U ∪ b '' V := by
      rw [spread]
      rintro x (h|h)
      · exact Or.inl h
      change p x ∈ U at h
      rcases hp x with he|⟨i,hi⟩
      · exact Or.inl (he ▸ h)
      · exact Or.inr ⟨(i,p x),⟨Set.mem_univ _,h⟩,hi⟩
    have hV : V.ncard = L * U.ncard := by rw [show V = _ from rfl, Set.ncard_prod,size_all]
    have hU : U.ncard ≤ (L+1)^t*S.ncard := ih
    calc
      _ ≤ _ := Set.ncard_le_ncard h
      _ ≤ _ := Set.ncard_union_le _ _
      _ ≤ U.ncard + V.ncard := Nat.add_le_add_left Set.ncard_image_le _
      _ = (L+1) * U.ncard := by rw [hV];ring
      _ ≤ _ := by rw [pow_succ',mul_assoc]; exact Nat.mul_le_mul_left _ hU
end LastRounds

open Function Boundless.Problems.Curated.RelaxedBroadcastGraphLinearOverhead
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

theorem branches : ∀ x, F.p x = x ∨ ∃ i, F.calls i (F.p x) = x := by
  intro x
  rcases Nat.eq_zero_or_pos (F.h x) with h|h
  · exact Or.inl (F.zero x h)
  · exact Or.inr (F.down x h).2.2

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

open Function Boundless.Problems.Curated.RelaxedBroadcastGraphLinearOverhead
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

theorem small {u : Fin n} (hu : u ∉ F.marked) :
    (F.below u).ncard ≤ (L+1)^L := by
  have h : F.below u ⊆ spread F.p {u} L := by
    rintro x ⟨j,_,hx⟩
    exact spread_mem (F.shallow hu hx).1 (show F.p^[j] x ∈ ({u} : Set (Fin n)) from hx)
  have hh := (Set.ncard_le_ncard h).trans (spread_size F.calls F.branches _ _)
  simpa using hh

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

-- Use a fresh schedule from each vertex s to rule out an unmarked
-- ancestor r steps above s. The small region below it has only one exit.
theorem count {T r : ℕ} (hr : r ≤ T) (hbig : (L+1)^L + 2^(T-r) < n)
    (ht : BroadcastTimeLe G T) :
    n ≤ (L+1)^r * (2^B + (L+1)*(2*F.extra.ncard)) := by
  have cover : (Set.univ : Set (Fin n)) ⊆ spread F.p F.marked r := by
    intro s _
    suffices F.p^[r] s ∈ F.marked from spread_mem le_rfl this
    by_contra hu
    obtain ⟨f,hf⟩ := ht s
    let u := F.p^[r] s
    have h := escape s u f (F.below u) (F.barrier hu) r (F.delay s f r hu) (T-r)
    rw [Nat.add_sub_of_le hr] at h
    have hsub : (Set.univ : Set (Fin n)) ⊆ F.below u ∪ ((informed G s f T \ F.below u) ∪ {u}) := by
      intro x _
      by_cases hx : x ∈ F.below u
      · exact Or.inl hx
      exact Or.inr (Or.inl ⟨hf x,hx⟩)
    have hh := (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (F.small hu) h))
    rw [size_all] at hh
    exact hbig.not_ge hh
  have hu := Set.ncard_le_ncard cover
  rw [size_all] at hu
  exact hu.trans ((spread_size F.calls F.branches _ _).trans
    (Nat.mul_le_mul_left _ F.marks))
end LastRounds.Forest

open Function Boundless.Problems.Curated.RelaxedBroadcastGraphLinearOverhead
namespace LastRounds

theorem square_le (k : ℕ) (hk : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul h h]

theorem length_choice (c r : ℕ) : ∃ L : ℕ, r ≤ L ∧
    2^(c+4) * (L+1)^(r+1) ≤ 2^L := by
  let k := r+c+8
  have hk : 4 ≤ k := by unfold k;omega
  have ht := Nat.lt_two_pow_self (n := k)
  refine ⟨2^k-1,by unfold k at *;omega,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2^k),← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  have hh := square_le k hk
  have he : c+4 + k*(r+1)+1 ≤ k*k := by unfold k; nlinarith
  omega

theorem arithmetic {n r L B e t : ℕ} (ht : n ≤ t+2^B) (he : t ≤ e)
    (hlarge : 8*(L+1)^(r+1)*2^B ≤ n)
    (h : n ≤ (L+1)^r * (2^B + (L+1)*(2*(e-t)))) :
    (4*(L+1)^(r+1)+1)*n ≤ 4*(L+1)^(r+1)*e := by
  let M := (L+1)^(r+1)
  have hM : (L+1)^r ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : n ≤ M*2^B + 2*M*(e-t) := by
    apply h.trans
    rw [mul_add]
    apply Nat.add_le_add (Nat.mul_le_mul_right _ hM)
    unfold M
    rw [pow_succ]
    exact le_of_eq (by ring)
  have h2 := Nat.mul_le_mul_left M ht
  have h3 := congrArg (fun x => M*x) (Nat.sub_add_cancel he)
  change 8*M*2^B ≤ n at hlarge
  change (4*M+1)*n ≤ 4*M*e
  linarith only [h1,h2,h3,hlarge,Nat.zero_le (M*2^B)]

theorem quantitative (c L r : ℕ) (hr : r=c+2) (hl : r ≤ L)
    (hsize : 2^(c+4)*(L+1)^(r+1) ≤ 2^L)
    (n : ℕ) (hn : 2^L + 2*(L+1)^L + 4 ≤ n)
    (G : SimpleGraph (Fin n)) (ht : BroadcastTimeLe G (Nat.clog 2 n+c)) :
    (4*(L+1)^(r+1)+1)*n ≤ 4*(L+1)^(r+1)*G.edgeSet.ncard := by
  let T := Nat.clog 2 n+c
  let B := T-L
  have hn' : 1 < n := by omega
  have hcl := Nat.clog_mono_right 2 (show 2^L ≤ n by omega)
  rw [Nat.clog_pow 2 L (by decide)] at hcl
  have he : B + L = T := Nat.sub_add_cancel (by unfold T;omega)
  have hp := Nat.pow_pred_clog_lt_self 2 hn'
  rw [Nat.pred_eq_sub_one] at hp
  have hpow : 2*2^(T-r) < n := by
    rw [← pow_succ', show T-r+1 = (Nat.clog 2 n-1) by unfold T;omega]
    exact hp
  have hbig : (L+1)^L+2^(T-r) < n := by omega
  have hh : 8*(L+1)^(r+1)*2^B ≤ n := by
    have hi := Nat.mul_le_mul_right (2^B) hsize
    rw [← pow_add, Nat.add_comm L B, he] at hi
    have hu : 2^T < 2^(c+1) * n := by
      rw [show T = c+1+(Nat.clog 2 n-1) by unfold T;omega, pow_add]
      exact Nat.mul_lt_mul_of_pos_left hp (by positivity)
    rw [show c+4=c+1+3 by omega, pow_add, mul_assoc, mul_assoc] at hi
    have hi' : 2^(c+1)*(8*(L+1)^(r+1)*2^B) ≤ 2^T := by
      apply le_of_eq_of_le _ hi
      norm_num
      ring
    exact (Nat.lt_of_mul_lt_mul_left (hi'.trans_lt hu)).le
  let s : Fin n := ⟨0,by omega⟩
  obtain ⟨f,hf⟩ := ht s
  obtain ⟨F⟩ := makeForest (G := G) (L := L) (B := B) s f (by rw [he];exact hf)
  have hcount := F.count (T := T) (r := r) (by omega) hbig ht
  unfold Forest.extra at hcount
  rw [Set.ncard_sdiff F.edges] at hcount
  exact arithmetic F.tree_count (Set.ncard_le_ncard F.edges) hh hcount
end LastRounds

theorem BR.solution : Boundless.Problems.Curated.RelaxedBroadcastGraphLinearOverhead.Goal := by
  intro c _
  obtain ⟨L,hl,hs⟩ := LastRounds.length_choice c (c+2)
  refine ⟨1,4*(L+1)^(c+2+1),2^L + 2*(L+1)^L + 4,le_rfl,?_,?_⟩
  · exact Nat.succ_le_of_lt (by positivity)
  · exact LastRounds.quantitative c L (c+2) rfl hl hs
