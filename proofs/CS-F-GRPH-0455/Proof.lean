import Boundless.Problems.ReserveLean.W21ArchDualcubeCist
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace BRAux
open Reserve.W21.DualCubeCIST

def Inner {V : Type} (T : Graph V) (v : V) : Prop := ∃ a b, a ≠ b ∧ T v a ∧ T v b

theorem internal_inner {V : Type} {T : Graph V} (hsym : ∀ u v, T u v → T v u) :
    ∀ (l : List V) (v : V), Walk T l → l.Nodup → v ∈ l → l.head? ≠ some v →
      l.getLast? ≠ some v → Inner T v
  | [], v, _, _, hv, _, _ => by simp at hv
  | [u], v, _, _, hv, hh, _ => by simp at hv; subst hv; simp at hh
  | u :: w :: rest, v, hw, hnd, hv, hh, hl => by
    obtain ⟨huw, hw'⟩ := hw
    have hvu : v ≠ u := by rintro rfl; simp at hh
    have hv' : v ∈ w :: rest := by
      rcases List.mem_cons.1 hv with h | h
      · exact absurd h hvu
      · exact h
    by_cases hvw : v = w
    · subst hvw
      cases rest with
      | nil => simp at hl
      | cons z rest' =>
        obtain ⟨hwz, _⟩ := hw'
        refine ⟨u, z, ?_, hsym _ _ huw, hwz⟩
        intro huz; subst huz; simp at hnd
    · refine internal_inner hsym (w :: rest) v hw' hnd.of_cons hv' ?_ ?_
      · simp only [List.head?_cons, ne_eq, Option.some.injEq]; exact fun h => hvw h.symm
      · rwa [List.getLast?_cons_cons] at hl

theorem path_cond_of_inner {V : Type} {k : Nat} (trees : Fin k → Graph V)
    (hsym : ∀ i u v, trees i u v → trees i v u)
    (hin : ∀ i j, i ≠ j → ∀ v, Inner (trees i) v → Inner (trees j) v → False) :
    ∀ i j, i ≠ j → ∀ x y, x ≠ y → ∀ p q,
      SimplePath (trees i) x y p → SimplePath (trees j) x y q →
      ∀ v, v ∈ p → v ∈ q → v = x ∨ v = y := by
  intro i j hij x y _ p q hp hq v hvp hvq
  by_contra h
  have hvx : v ≠ x := fun e => h (Or.inl e)
  have hvy : v ≠ y := fun e => h (Or.inr e)
  have h1 : ∀ (l : List V) (z : V), z ≠ v → l = l → (l.head? = some z → l.head? ≠ some v) := by
    intro l z hz _ h h'; rw [h] at h'; exact hz (Option.some.inj h')
  have h2 : ∀ (l : List V) (z : V), z ≠ v → (l.getLast? = some z → l.getLast? ≠ some v) := by
    intro l z hz h h'; rw [h] at h'; exact hz (Option.some.inj h')
  exact hin i j hij v
    (internal_inner (hsym i) p v hp.2.2.2 hp.2.2.1 hvp (h1 p x (Ne.symm hvx) rfl hp.1)
      (h2 p y (Ne.symm hvy) hp.2.1))
    (internal_inner (hsym j) q v hq.2.2.2 hq.2.2.1 hvq (h1 q x (Ne.symm hvx) rfl hq.1)
      (h2 q y (Ne.symm hvy) hq.2.1))

/-- Mathlib simple graph from a relation. -/
def toSG {V : Type} (T : Graph V) (h : SimpleGraph T) : _root_.SimpleGraph V where
  Adj := T
  symm := ⟨fun u v huv => (h.1 u v).1 huv⟩
  loopless := ⟨fun v => h.2 v⟩

theorem support_walk {V : Type} {G' : _root_.SimpleGraph V} :
    ∀ {x y : V} (w : G'.Walk x y), Walk G'.Adj w.support
  | _, _, .nil => trivial
  | _, _, .cons h .nil => ⟨h, trivial⟩
  | _, _, .cons h (.cons h' p') => ⟨h, support_walk (.cons h' p')⟩

theorem head?_support {V : Type} {G' : _root_.SimpleGraph V} {x y : V} (w : G'.Walk x y) :
    w.support.head? = some x := by
  cases w <;> rfl

theorem simplePath_of_isPath {V : Type} {G' : _root_.SimpleGraph V} {x y : V}
    (w : G'.Walk x y) (hw : w.IsPath) : SimplePath G'.Adj x y w.support := by
  refine ⟨head?_support w, ?_, (_root_.SimpleGraph.Walk.isPath_def w).1 hw, support_walk w⟩
  rw [List.getLast?_eq_some_getLast (w.support_ne_nil), _root_.SimpleGraph.Walk.getLast_support]

theorem walk_of_list {V : Type} {G' : _root_.SimpleGraph V} :
    ∀ (l : List V) (x y : V), Walk G'.Adj l → l.head? = some x → l.getLast? = some y →
      ∃ w : G'.Walk x y, w.support = l
  | [], x, y, _, h, _ => by simp at h
  | [u], x, y, _, hx, hy => by
    simp at hx hy; subst hx; subst hy; exact ⟨.nil, rfl⟩
  | u :: v :: rest, x, y, hw, hx, hy => by
    simp at hx; subst hx
    obtain ⟨huv, hw'⟩ := hw
    obtain ⟨w, hw⟩ := walk_of_list (v :: rest) v y hw' rfl
      (by rwa [List.getLast?_cons_cons] at hy)
    exact ⟨.cons huv w, by simp [hw]⟩

theorem isTree_of_spanning {V : Type} [Nonempty V] {G T : Graph V} (hS : SimpleGraph T)
    (h : SpanningTree G T) : (toSG T hS).IsTree := by
  apply _root_.SimpleGraph.isTree_iff_existsUnique_path.2
  refine ⟨inferInstance, fun v w => ?_⟩
  obtain ⟨p, hp, huniq⟩ := h.2.2 v w
  obtain ⟨wk, hwk⟩ := walk_of_list (G' := toSG T hS) p v w hp.2.2.2 hp.1 hp.2.1
  refine ⟨wk, ?_, ?_⟩
  · show wk.IsPath
    rw [_root_.SimpleGraph.Walk.isPath_def, hwk]; exact hp.2.2.1
  · intro q hq
    apply _root_.SimpleGraph.Walk.ext_support
    rw [hwk]; exact huniq _ (simplePath_of_isPath q hq)

theorem spanning_of_isTree {V : Type} {G : Graph V} (T : _root_.SimpleGraph V) (hT : T.IsTree)
    (hle : ∀ u v, T.Adj u v → G u v) : SpanningTree G T.Adj := by
  refine ⟨⟨fun u v => ⟨fun h => h.symm, fun h => h.symm⟩, fun v => T.irrefl⟩, hle,
    fun x y => ?_⟩
  obtain ⟨p, hp, huniq⟩ := hT.existsUnique_path x y
  refine ⟨p.support, simplePath_of_isPath p hp, fun q hq => ?_⟩
  obtain ⟨wq, hwq⟩ := walk_of_list (G' := T) q x y hq.2.2.2 hq.1 hq.2.1
  have : wq.IsPath := by rw [_root_.SimpleGraph.Walk.isPath_def, hwq]; exact hq.2.2.1
  rw [← hwq, huniq wq this]


section Hasunuma
open _root_.SimpleGraph

def Avoid {V : Type} (T : _root_.SimpleGraph V) (v x y : V) : Prop :=
  ∀ p : T.Walk x y, p.IsPath → v ∉ p.support

theorem avoid_symm {V : Type} {T : _root_.SimpleGraph V} {v x y : V} (h : Avoid T v x y) :
    Avoid T v y x := by
  intro p hp hv
  apply h p.reverse ((Walk.isPath_reverse_iff p).2 hp)
  rw [Walk.support_reverse, List.mem_reverse]; exact hv

theorem avoid_trans {V : Type} {T : _root_.SimpleGraph V} (hT : T.IsTree) {v x y z : V}
    (h1 : Avoid T v x y) (h2 : Avoid T v y z) : Avoid T v x z := by
  classical
  intro r hr hv
  obtain ⟨w1⟩ := hT.1.preconnected x y
  obtain ⟨w2⟩ := hT.1.preconnected y z
  have n1 := h1 w1.bypass w1.bypass_isPath
  have n2 := h2 w2.bypass w2.bypass_isPath
  let W := (w1.bypass.append w2.bypass).bypass
  have hW : W.IsPath := Walk.bypass_isPath _
  have hrW : r = W := (hT.existsUnique_path x z).unique hr hW
  have hsub := Walk.support_bypass_subset_support (w1.bypass.append w2.bypass)
  rw [hrW] at hv
  have := hsub hv
  rw [Walk.support_append, List.mem_append] at this
  rcases this with h | h
  · exact n1 h
  · exact n2 (List.mem_of_mem_tail h)

theorem inner_disjoint {V : Type} [Nonempty V] {G : Graph V} {k : Nat} {trees : Fin k → Graph V}
    (h : CISTFamily G k trees) (i j : Fin k) (hij : i ≠ j) (v : V)
    (hi : Inner (trees i) v) (hj : Inner (trees j) v) : False := by
  classical
  have hSi := (h.1 i).1
  have hSj := (h.1 j).1
  let A := toSG (trees i) hSi
  let B := toSG (trees j) hSj
  have hA : A.IsTree := isTree_of_spanning hSi (h.1 i)
  have hB : B.IsTree := isTree_of_spanning hSj (h.1 j)
  obtain ⟨a, b, hab, hva, hvb⟩ := hi
  obtain ⟨c, d, hcd, hvc, hvd⟩ := hj
  have ne_of_i : ∀ x, trees i v x → x ≠ v := by
    intro x hx e; subst e; exact hSi.2 x hx
  have ne_of_j : ∀ x, trees j v x → x ≠ v := by
    intro x hx e; subst e; exact hSj.2 x hx
  have dis : ∀ x y, trees i v x → trees j v y → x ≠ y := by
    intro x y hx hy e; subst e; exact h.2.1 i j hij v x hx hy
  have key : ∀ x y, x ≠ y → x ≠ v → y ≠ v → Avoid A v x y ∨ Avoid B v x y := by
    intro x y hxy hxv hyv
    by_contra hc
    simp only [not_or, Avoid, not_forall, not_not] at hc
    obtain ⟨⟨p, hp, hvp⟩, ⟨q, hq, hvq⟩⟩ := hc
    rcases h.2.2 i j hij x y hxy p.support q.support (simplePath_of_isPath p hp)
      (simplePath_of_isPath q hq) v hvp hvq with e | e
    · exact hxv e.symm
    · exact hyv e.symm
  have nA : ¬ Avoid A v a b := by
    intro hav
    have h1 : A.Adj a v := (hSi.1 v a).1 hva
    have h2 : A.Adj v b := hvb
    let p : A.Walk a b := Walk.cons h1 (Walk.cons h2 Walk.nil)
    have hp : p.IsPath := by
      rw [Walk.isPath_def]
      simp [p, hab, ne_of_i a hva, (ne_of_i b hvb).symm]
    exact hav p hp (by simp [p])
  have nB : ¬ Avoid B v c d := by
    intro hav
    have h1 : B.Adj c v := (hSj.1 v c).1 hvc
    have h2 : B.Adj v d := hvd
    let p : B.Walk c d := Walk.cons h1 (Walk.cons h2 Walk.nil)
    have hp : p.IsPath := by
      rw [Walk.isPath_def]
      simp [p, hcd, ne_of_j c hvc, (ne_of_j d hvd).symm]
    exact hav p hp (by simp [p])
  have ha := ne_of_i a hva
  have hb := ne_of_i b hvb
  have hc := ne_of_j c hvc
  have hd := ne_of_j d hvd
  by_cases hac : Avoid A v a c
  · have hbc : Avoid B v b c := by
      rcases key b c (dis b c hvb hvc) hb hc with e | e
      · exact absurd (avoid_trans hA hac (avoid_symm e)) nA
      · exact e
    have hbd : Avoid B v b d := by
      rcases key b d (dis b d hvb hvd) hb hd with e | e
      · exact absurd (avoid_trans hA hac (avoid_trans hA ((key c d hcd hc hd).resolve_right nB)
          (avoid_symm e))) nA
      · exact e
    exact nB (avoid_trans hB (avoid_symm hbc) hbd)
  · have hac' : Avoid B v a c := (key a c (dis a c hva hvc) ha hc).resolve_left hac
    have had' : Avoid B v a d := by
      rcases key a d (dis a d hva hvd) ha hd with e | e
      · exact absurd (avoid_trans hA e (avoid_symm ((key c d hcd hc hd).resolve_right nB))) hac
      · exact e
    exact nB (avoid_trans hB (avoid_symm hac') had')

end Hasunuma

section Cube

theorem walk_cross {V : Type} {R : Graph V} (P : V → Prop) :
    ∀ (l : List V) (x y : V), Walk R l → l.head? = some x → l.getLast? = some y → P x → ¬P y →
      ∃ u w, u ∈ l ∧ w ∈ l ∧ R u w ∧ P u ∧ ¬P w
  | [], x, y, _, h, _, _, _ => by simp at h
  | [u], x, y, _, hx, hy, px, py => by
    simp at hx hy; subst hx; subst hy; exact absurd px py
  | u :: w :: rest, x, y, hw, hx, hy, px, py => by
    simp at hx; subst hx
    obtain ⟨huw, hw'⟩ := hw
    by_cases pw : P w
    · obtain ⟨a, b, ha, hb, hab, pa, pb⟩ := walk_cross P (w :: rest) w y hw' rfl
        (by rwa [List.getLast?_cons_cons] at hy) pw py
      exact ⟨a, b, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hab, pa, pb⟩
    · exact ⟨u, w, by simp, by simp, huw, px, pw⟩

theorem path_start {V : Type} {T : Graph V} {u z : V} {l : List V} (hl : SimplePath T u z l)
    (hz : z ≠ u) : ∃ w rest, l = u :: w :: rest ∧ T u w := by
  obtain ⟨hh, hlast, _, hw⟩ := hl
  match l, hh, hlast, hw with
  | [a], hh, hlast, _ =>
    simp at hh hlast; exact absurd (hlast.symm.trans hh) hz
  | a :: w :: rest, hh, _, hw =>
    simp at hh; subst hh; exact ⟨w, rest, rfl, hw.1⟩

theorem mem_path_inner {V : Type} {T : Graph V} (hsym : ∀ u v, T u v → T v u) {x y : V}
    {l : List V} (hl : SimplePath T x y l) (hx : Inner T x) (hy : Inner T y) :
    ∀ z ∈ l, Inner T z := by
  intro z hz
  by_cases e1 : z = x
  · subst e1; exact hx
  by_cases e2 : z = y
  · subst e2; exact hy
  refine internal_inner hsym l z hl.2.2.2 hl.2.2.1 hz ?_ ?_
  · rw [hl.1]; intro e; exact e1 (Option.some.inj e).symm
  · rw [hl.2.1]; intro e; exact e2 (Option.some.inj e).symm

theorem leaf_nbr_inner {V : Type} {G T : Graph V} (hT : SpanningTree G T) {u w z : V}
    (hu : ¬ Inner T u) (huw : T u w) (hzu : z ≠ u) (hzw : z ≠ w) : Inner T w := by
  obtain ⟨l, hl, _⟩ := hT.2.2 u z
  obtain ⟨w', rest, rfl, huw'⟩ := path_start hl hzu
  have hww' : w' = w := by
    by_contra hne; exact hu ⟨w', w, hne, huw', huw⟩
  subst hww'
  obtain ⟨_, hlast, hnd, hwk⟩ := hl
  cases rest with
  | nil => simp at hlast; exact absurd hlast.symm hzw
  | cons z' rest' =>
    refine ⟨u, z', ?_, (hT.1.1 _ _).1 huw, hwk.2.1⟩
    intro e; subst e; simp at hnd

theorem oneBit_eq {n : Nat} {u x w : Bits n} {t : Fin n} (hx : OneBitApart u x) (hxt : u t ≠ x t)
    (hw : OneBitApart u w) (hwt : u t ≠ w t) : x = w := by
  obtain ⟨i, hi, hr⟩ := hx
  obtain ⟨i', hi', hr'⟩ := hw
  have e1 : i = t := by by_contra e; exact hxt (hr t (Ne.symm e))
  have e2 : i' = t := by by_contra e; exact hwt (hr' t (Ne.symm e))
  funext s
  by_cases hs : s = t
  · subst hs
    revert hxt hwt; cases u s <;> cases x s <;> cases w s <;> simp
  · rw [← hr s (by rw [e1]; exact hs), ← hr' s (by rw [e2]; exact hs)]

theorem oneBit_xor {n : Nat} {u w a b : Bits n} {t : Fin n} (huw : OneBitApart u w)
    (hut : u t ≠ w t) (hab : ∀ j, j ≠ t → a j = b j) (habt : a t ≠ b t) :
    ∀ s, xor (u s) (w s) = xor (a s) (b s) := by
  obtain ⟨i, hi, hr⟩ := huw
  have e1 : i = t := by by_contra e; exact hut (hr t (Ne.symm e))
  subst e1
  intro s
  by_cases hs : s = i
  · subst hs; revert hi habt; cases u s <;> cases w s <;> cases a s <;> cases b s <;> simp
  · rw [hr s hs, hab s hs]; simp

theorem exists_other {n : Nat} (hn : 2 ≤ n) (u w : Bits n) : ∃ z : Bits n, z ≠ u ∧ z ≠ w := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let z1 : Bits n := fun _ => false
  let z2 : Bits n := fun _ => true
  let z3 : Bits n := fun s => decide (s = i0)
  have d12 : z1 ≠ z2 := fun e => by simpa [z1, z2] using congrFun e i0
  have d13 : z1 ≠ z3 := fun e => by simpa [z1, z3] using congrFun e i0
  have d23 : z2 ≠ z3 := fun e => by
    have := congrFun e i1
    simp [z2, z3, i0, i1, Fin.ext_iff] at this
  by_contra hc0
  have hc : ∀ z : Bits n, z ≠ u → z = w := fun z hz => by
    by_contra hw; exact hc0 ⟨z, hz, hw⟩
  have h1 := hc z1
  have h2 := hc z2
  have h3 := hc z3
  by_cases a1 : z1 = u <;> by_cases a2 : z2 = u <;> by_cases a3 : z3 = u
  all_goals first
    | exact d12 (a1.trans a2.symm) | exact d13 (a1.trans a3.symm) | exact d23 (a2.trans a3.symm)
    | exact d12 ((h1 a1).trans (h2 a2).symm) | exact d13 ((h1 a1).trans (h3 a3).symm)
    | exact d23 ((h2 a2).trans (h3 a3).symm)

def flip {n : Nat} (x : Bits n) (t : Fin n) : Bits n := fun s => if s = t then !x t else x s

theorem flip_ne {n : Nat} (x : Bits n) (t : Fin n) : flip x t ≠ x := by
  intro e; have := congrFun e t; simp [flip] at this

theorem has_nbr {n : Nat} {T : Graph (Bits n)} (hT : SpanningTree (Hypercube n) T) (t : Fin n)
    (x : Bits n) : ∃ y, T x y := by
  obtain ⟨l, hl, _⟩ := hT.2.2 x (flip x t)
  obtain ⟨w, _, _, h⟩ := path_start hl (flip_ne x t)
  exact ⟨w, h⟩

theorem inner_cross {n k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k) {trees : Fin k → Graph (Bits n)}
    (h : CISTFamily (Hypercube n) k trees) (i : Fin k) (a b : Bits n) (hab : OneBitApart a b) :
    ∃ q q', Inner (trees i) q ∧ Inner (trees i) q' ∧ ∀ s, xor (q s) (q' s) = xor (a s) (b s) := by
  obtain ⟨t, habt, habr⟩ := hab
  have hT := h.1 i
  have hsym : ∀ u v, trees i u v → trees i v u := fun u v huv => (hT.1.1 u v).1 huv
  by_cases caseA : ∃ x y, Inner (trees i) x ∧ Inner (trees i) y ∧ x t ≠ y t
  · obtain ⟨x, y, hx, hy, hxy⟩ := caseA
    obtain ⟨l, hl, _⟩ := hT.2.2 x y
    obtain ⟨u, w, hu, hw, huw, pu, pw⟩ := walk_cross (fun z : Bits n => z t = x t) l x y hl.2.2.2
      hl.1 hl.2.1 rfl (fun e => hxy e.symm)
    have hut : u t ≠ w t := fun e => pw (e ▸ pu)
    exact ⟨u, w, mem_path_inner hsym hl hx hy u hu, mem_path_inner hsym hl hx hy w hw,
      oneBit_xor (hT.2.1 u w huw) hut habr habt⟩
  exfalso
  replace caseA : ∀ x y, Inner (trees i) x → Inner (trees i) y → x t = y t :=
    fun x y hx hy => by by_contra e; exact caseA ⟨x, y, hx, hy, e⟩
  -- another tree
  let m : Fin k := ⟨if i.val = 0 then 1 else 0, by split <;> omega⟩
  have him : i ≠ m := by
    intro e; have := congrArg Fin.val e; simp only [m] at this; split at this <;> omega
  have hTm := h.1 m
  obtain ⟨l, hl, _⟩ := hTm.2.2 (fun _ => false) (fun _ => true)
  obtain ⟨u, w, _, _, huw, pu, pw⟩ := walk_cross (fun z : Bits n => z t = false) l _ _ hl.2.2.2
    hl.1 hl.2.1 rfl (by simp)
  have hut : u t ≠ w t := fun e => pw (e ▸ pu)
  have hoUW : OneBitApart u w := hTm.2.1 u w huw
  have hoWU : OneBitApart w u := by
    obtain ⟨j, hj, hr⟩ := hoUW; exact ⟨j, Ne.symm hj, fun s hs => (hr s hs).symm⟩
  -- sublemma S
  have S : ∀ x y, OneBitApart x y → x t ≠ y t →
      trees i x y ∨ ∃ x3, Inner (trees i) x3 ∧ x3 t = x t := by
    intro x y hxy hxyt
    by_cases hx : Inner (trees i) x
    · exact Or.inr ⟨x, hx, rfl⟩
    obtain ⟨x3, hx3⟩ := has_nbr hT t x
    obtain ⟨z, hz1, hz2⟩ := exists_other hn x x3
    have hin := leaf_nbr_inner hT hx hx3 hz1 hz2
    by_cases e : x t = x3 t
    · exact Or.inr ⟨x3, hin, e.symm⟩
    · left; rw [← oneBit_eq (hT.2.1 x x3 hx3) e hxy hxyt]; exact hx3
  rcases S u w hoUW hut with h1 | ⟨u3, hu3, hu3t⟩
  · exact h.2.1 i m him u w h1 huw
  rcases S w u hoWU (Ne.symm hut) with h2 | ⟨w3, hw3, hw3t⟩
  · exact h.2.1 i m him u w (hsym _ _ h2) huw
  exact hut (hu3t ▸ hw3t ▸ caseA u3 w3 hu3 hw3)

theorem no_two_q1 {k : Nat} (hk : 2 ≤ k) {trees : Fin k → Graph (Bits 1)}
    (h : CISTFamily (Hypercube 1) k trees) : False := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  obtain ⟨y, hy⟩ := has_nbr (h.1 i0) 0 (fun _ => false)
  obtain ⟨y', hy'⟩ := has_nbr (h.1 i1) 0 (fun _ => false)
  have e : y = y' := by
    have a := (h.1 i0).2.1 _ _ hy
    have b := (h.1 i1).2.1 _ _ hy'
    obtain ⟨j, hj, _⟩ := a
    obtain ⟨j', hj', _⟩ := b
    funext s
    have : s = j := Subsingleton.elim _ _
    have : s = j' := Subsingleton.elim _ _
    subst_vars
    revert hj hj'; cases y s <;> cases y' s <;> simp
  subst e
  exact h.2.1 i0 i1 hne _ _ hy hy'

end Cube

section Dual
open _root_.SimpleGraph

def bxor {n : Nat} (a b : Bits n) : Bits n := fun s => xor (a s) (b s)
def pos {n : Nat} (v : DualVertex n) : Bits n := bxor v.low v.high

def Hrel {n : Nat} (T : Graph (Bits n)) (S : Bits n → Prop) : Graph (DualVertex n) := fun u v =>
  (u.classBit = v.classBit ∧ (u.classBit = false → u.high = v.high) ∧
    (u.classBit = true → u.low = v.low) ∧ T (pos u) (pos v)) ∨
  ((u.classBit ≠ v.classBit ∧ u.low = v.low ∧ u.high = v.high) ∧ S (pos u))

theorem Hrel_simple {n : Nat} {T : Graph (Bits n)} (hT : SimpleGraph T) (S : Bits n → Prop) :
    SimpleGraph (Hrel T S) := by
  constructor
  · have key : ∀ u v, Hrel T S u v → Hrel T S v u := by
      rintro u v (⟨h1, h2, h3, h4⟩ | ⟨⟨h1, h2, h3⟩, h4⟩)
      · left
        exact ⟨h1.symm, fun e => (h2 (h1.trans e)).symm, fun e => (h3 (h1.trans e)).symm,
          (hT.1 _ _).1 h4⟩
      · right
        refine ⟨⟨Ne.symm h1, h2.symm, h3.symm⟩, ?_⟩
        have : pos v = pos u := by simp [pos, h2, h3]
        rw [this]; exact h4
    exact fun u v => ⟨key u v, key v u⟩
  · rintro v (⟨_, _, _, h4⟩ | ⟨⟨h1, _, _⟩, _⟩)
    · exact hT.2 _ h4
    · exact h1 rfl

theorem oneBit_of_bxor {n : Nat} {a b c : Bits n} (h : OneBitApart (bxor a c) (bxor b c)) :
    OneBitApart a b := by
  obtain ⟨i, hi, hr⟩ := h
  refine ⟨i, fun e => hi (by simp [bxor, e]), fun j hj => ?_⟩
  have := hr j hj
  simp only [bxor] at this
  revert this; cases a j <;> cases b j <;> cases c j <;> simp

theorem oneBit_of_bxor' {n : Nat} {a b c : Bits n} (h : OneBitApart (bxor c a) (bxor c b)) :
    OneBitApart a b := by
  obtain ⟨i, hi, hr⟩ := h
  refine ⟨i, fun e => hi (by simp [bxor, e]), fun j hj => ?_⟩
  have := hr j hj
  simp only [bxor] at this
  revert this; cases a j <;> cases b j <;> cases c j <;> simp

theorem Hrel_le {n : Nat} {T : Graph (Bits n)} (hle : ∀ u v, T u v → Hypercube n u v)
    (S : Bits n → Prop) : ∀ u v, Hrel T S u v → DualCubeNext n u v := by
  rintro ⟨cu, lu, hu⟩ ⟨cv, lv, hv⟩ (⟨h1, h2, h3, h4⟩ | ⟨⟨h1, h2, h3⟩, _⟩)
  · have ho := hle _ _ h4
    simp only [pos] at ho h1 h2 h3
    subst h1
    cases cu
    · right; left
      have e := h2 rfl; subst e
      exact ⟨rfl, rfl, rfl, oneBit_of_bxor ho⟩
    · right; right
      have e := h3 rfl; subst e
      exact ⟨rfl, rfl, rfl, oneBit_of_bxor' ho⟩
  · left; exact ⟨h1, h2, h3⟩

def V0 {n : Nat} (c p : Bits n) : DualVertex n := ⟨false, bxor p c, c⟩
def V1 {n : Nat} (c p : Bits n) : DualVertex n := ⟨true, c, bxor p c⟩

theorem pos_V0 {n : Nat} (c p : Bits n) : pos (V0 c p) = p := by
  funext s; simp only [pos, V0, bxor]; cases p s <;> cases c s <;> rfl

theorem pos_V1 {n : Nat} (c p : Bits n) : pos (V1 c p) = p := by
  funext s; simp only [pos, V1, bxor]; cases p s <;> cases c s <;> rfl

theorem lift_reach {V W : Type} {T : Graph V} {G : _root_.SimpleGraph W} (f : V → W)
    (hf : ∀ u w, T u w → G.Reachable (f u) (f w)) :
    ∀ (l : List V) (x y : V), Walk T l → l.head? = some x → l.getLast? = some y →
      G.Reachable (f x) (f y)
  | [], x, y, _, h, _ => by simp at h
  | [u], x, y, _, hx, hy => by
    simp at hx hy; subst hx; subst hy; exact Reachable.refl _
  | u :: w :: rest, x, y, hw, hx, hy => by
    simp at hx; subst hx
    obtain ⟨huw, hw'⟩ := hw
    exact (hf u w huw).trans (lift_reach f hf (w :: rest) w y hw' rfl
      (by rwa [List.getLast?_cons_cons] at hy))

theorem tree_reach {n : Nat} {W : Type} {T : Graph (Bits n)} {G : _root_.SimpleGraph W}
    (hT : SpanningTree (Hypercube n) T) (f : Bits n → W)
    (hf : ∀ u w, T u w → G.Reachable (f u) (f w)) (x y : Bits n) : G.Reachable (f x) (f y) := by
  obtain ⟨l, hl, _⟩ := hT.2.2 x y
  exact lift_reach f hf l x y hl.2.2.2 hl.1 hl.2.1

def PS {n : Nat} (S : Bits n → Prop) : Prop :=
  ∀ a b : Bits n, OneBitApart a b → ∃ q q', S q ∧ S q' ∧ ∀ s, xor (q s) (q' s) = xor (a s) (b s)

theorem Hconn {n : Nat} (hn : 1 ≤ n) {T : Graph (Bits n)} (hT : SpanningTree (Hypercube n) T)
    {S : Bits n → Prop} (hS : PS S) (hSG : SimpleGraph (Hrel T S)) :
    (toSG (Hrel T S) hSG).Connected := by
  let G := toSG (Hrel T S) hSG
  have r0 : ∀ c p p', G.Reachable (V0 c p) (V0 c p') := by
    intro c p p'
    apply tree_reach hT (fun q => V0 c q)
    intro u w huw
    apply Adj.reachable
    left
    refine ⟨rfl, fun _ => rfl, fun e => absurd e (by simp [V0]), ?_⟩
    rw [pos_V0, pos_V0]; exact huw
  have r1 : ∀ c p p', G.Reachable (V1 c p) (V1 c p') := by
    intro c p p'
    apply tree_reach hT (fun q => V1 c q)
    intro u w huw
    apply Adj.reachable
    left
    refine ⟨rfl, fun e => absurd e (by simp [V1]), fun _ => rfl, ?_⟩
    rw [pos_V1, pos_V1]; exact huw
  have cr0 : ∀ c p, S p → G.Reachable (V0 c p) (V1 (bxor c p) p) := by
    intro c p hp
    apply Adj.reachable
    right
    refine ⟨⟨by simp [V0, V1], ?_, ?_⟩, by rw [pos_V0]; exact hp⟩
    · funext s; simp only [V0, V1, bxor]; cases p s <;> cases c s <;> rfl
    · funext s; simp only [V0, V1, bxor]; cases p s <;> cases c s <;> rfl
  have cr1 : ∀ d p, S p → G.Reachable (V1 d p) (V0 (bxor p d) p) := by
    intro d p hp
    apply Adj.reachable
    right
    refine ⟨⟨by simp [V0, V1], ?_, ?_⟩, by rw [pos_V1]; exact hp⟩
    · funext s; simp only [V0, V1, bxor]; cases p s <;> cases d s <;> rfl
    · rfl
  let i0 : Fin n := ⟨0, hn⟩
  have hab : OneBitApart (fun _ => false : Bits n) (flip (fun _ => false) i0) :=
    ⟨i0, by simp [flip], fun j hj => by simp [flip, hj]⟩
  obtain ⟨q0, _, hq0, _, _⟩ := hS _ _ hab
  have r3 : ∀ c c', T c c' → G.Reachable (V0 c q0) (V0 c' q0) := by
    intro c c' hcc
    obtain ⟨q, q', hq, hq', hx⟩ := hS c c' (hT.2.1 _ _ hcc)
    have e : bxor q' (bxor c q) = c' := by
      funext s; have := hx s; simp only [bxor]; revert this
      cases q s <;> cases q' s <;> cases c s <;> cases c' s <;> simp
    have := (r0 c q0 q).trans ((cr0 c q hq).trans ((r1 (bxor c q) q q').trans
      (cr1 (bxor c q) q' hq')))
    rw [e] at this
    exact this.trans (r0 c' q' q0)
  have r4 : ∀ c, G.Reachable (V0 (fun _ => false) q0) (V0 c q0) :=
    fun c => tree_reach hT (fun c => V0 c q0) r3 _ c
  have r5 : ∀ v, G.Reachable (V0 (fun _ => false) q0) v := by
    rintro ⟨b, l, h⟩
    cases b
    · have e : (⟨false, l, h⟩ : DualVertex n) = V0 h (bxor l h) := by
        simp only [V0, DualVertex.mk.injEq, true_and, and_true]
        funext s; simp only [bxor]; cases l s <;> cases h s <;> rfl
      rw [e]; exact (r4 h).trans (r0 h q0 _)
    · have e : (⟨true, l, h⟩ : DualVertex n) = V1 l (bxor h l) := by
        simp only [V1, DualVertex.mk.injEq, true_and]
        funext s; simp only [bxor]; cases l s <;> cases h s <;> rfl
      rw [e]
      exact (r4 (bxor q0 l)).trans ((cr1 l q0 hq0).symm.trans (r1 l q0 _))
  have : Nonempty (DualVertex n) := ⟨V0 (fun _ => false) q0⟩
  exact Connected.mk (fun u v => (r5 u).symm.trans (r5 v))

theorem same_cluster_eq {n : Nat} {a b : DualVertex n} (h1 : a.classBit = b.classBit)
    (h2 : a.classBit = false → a.high = b.high) (h3 : a.classBit = true → a.low = b.low)
    (hp : pos a = pos b) : a = b := by
  obtain ⟨ca, la, ha⟩ := a
  obtain ⟨cb, lb, hb⟩ := b
  simp only at h1 h2 h3
  subst h1
  cases ca
  · have e := h2 rfl; subst e
    have : la = lb := by
      funext s; have := congrFun hp s; simp only [pos, bxor] at this; revert this
      cases la s <;> cases lb s <;> cases ha s <;> simp
    subst this; rfl
  · have e := h3 rfl; subst e
    have : ha = hb := by
      funext s; have := congrFun hp s; simp only [pos, bxor] at this; revert this
      cases la s <;> cases hb s <;> cases ha s <;> simp
    subst this; rfl

theorem inner_Hrel {n : Nat} {T : Graph (Bits n)} {S : Bits n → Prop} {v : DualVertex n}
    (h : Inner (Hrel T S) v) : Inner T (pos v) ∨ S (pos v) := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  rcases ha with ⟨a1, a2, a3, a4⟩ | ⟨_, a5⟩
  · rcases hb with ⟨b1, b2, b3, b4⟩ | ⟨_, b5⟩
    · left
      refine ⟨pos a, pos b, ?_, a4, b4⟩
      intro e; apply hab
      exact same_cluster_eq (a1.symm.trans b1)
        (fun e' => (a2 (a1.trans e')).symm.trans (b2 (a1.trans e')))
        (fun e' => (a3 (a1.trans e')).symm.trans (b3 (a1.trans e'))) e
    · right; exact b5
  · right; exact a5

theorem main : HypercubeToDualCubeCISTTransfer := by
  intro n k hn hk hQ
  obtain ⟨trees, h⟩ := hQ
  classical
  have hn2 : k ≠ 1 → 2 ≤ n := by
    intro hk1
    by_contra hlt
    have : n = 1 := by omega
    subst this
    exact no_two_q1 (by omega) h
  let S : Fin k → Bits n → Prop := fun i q => Inner (trees i) q ∨ k = 1
  have hPS : ∀ i, PS (S i) := by
    intro i a b hab
    by_cases hk1 : k = 1
    · exact ⟨a, b, Or.inr hk1, Or.inr hk1, fun s => rfl⟩
    · obtain ⟨q, q', h1, h2, h3⟩ := inner_cross (hn2 hk1) (by omega) h i a b hab
      exact ⟨q, q', Or.inl h1, Or.inl h2, h3⟩
  have hSG : ∀ i, SimpleGraph (Hrel (trees i) (S i)) := fun i => Hrel_simple (h.1 i).1 (S i)
  have hconn : ∀ i, (toSG _ (hSG i)).Connected := fun i => Hconn hn (h.1 i) (hPS i) (hSG i)
  let TT : Fin k → _root_.SimpleGraph (DualVertex n) := fun i =>
    Classical.choose (hconn i).exists_isTree_le
  have hTT : ∀ i, TT i ≤ toSG _ (hSG i) ∧ (TT i).IsTree := fun i =>
    Classical.choose_spec (hconn i).exists_isTree_le
  have hsub : ∀ i u v, (TT i).Adj u v → Hrel (trees i) (S i) u v := fun i u v huv => (hTT i).1 huv
  have k1 : ∀ i j : Fin k, i ≠ j → k = 1 → False := by
    intro i j hij hk1; subst hk1; exact hij (Subsingleton.elim _ _)
  refine ⟨fun i => (TT i).Adj, fun i => spanning_of_isTree (TT i) (hTT i).2
    (fun u v huv => Hrel_le (h.1 i).2.1 (S i) u v (hsub i u v huv)), ?_, ?_⟩
  · intro i j hij u v hi hj
    rcases hsub i u v hi with ⟨a1, _, _, a4⟩ | ⟨⟨a1, _, _⟩, a5⟩ <;>
    rcases hsub j u v hj with ⟨b1, _, _, b4⟩ | ⟨⟨b1, _, _⟩, b5⟩
    · exact h.2.1 i j hij _ _ a4 b4
    · exact b1 a1
    · exact a1 b1
    · rcases a5 with a5 | a5
      · rcases b5 with b5 | b5
        · exact inner_disjoint h i j hij _ a5 b5
        · exact k1 i j hij b5
      · exact k1 i j hij a5
  · apply path_cond_of_inner
    · intro i u v huv; exact huv.symm
    · intro i j hij v hi hj
      have hi' : Inner (Hrel (trees i) (S i)) v := by
        obtain ⟨a, b, hab, ha, hb⟩ := hi; exact ⟨a, b, hab, hsub i v a ha, hsub i v b hb⟩
      have hj' : Inner (Hrel (trees j) (S j)) v := by
        obtain ⟨a, b, hab, ha, hb⟩ := hj; exact ⟨a, b, hab, hsub j v a ha, hsub j v b hb⟩
      have x := inner_Hrel hi'
      have y := inner_Hrel hj'
      have x' : Inner (trees i) (pos v) ∨ k = 1 := by
        rcases x with x | x
        · exact Or.inl x
        · exact x
      have y' : Inner (trees j) (pos v) ∨ k = 1 := by
        rcases y with y | y
        · exact Or.inl y
        · exact y
      rcases x' with x' | x'
      · rcases y' with y' | y'
        · exact inner_disjoint h i j hij _ x' y'
        · exact k1 i j hij y'
      · exact k1 i j hij x'

end Dual
end BRAux

theorem BR.solution : Reserve.W21.DualCubeCIST.HypercubeToDualCubeCISTTransfer := BRAux.main
