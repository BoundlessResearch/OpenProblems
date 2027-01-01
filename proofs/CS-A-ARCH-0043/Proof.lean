import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Boundless.Problems.Curated.CS_A_ARCH_0043

/- CS-A-ARCH-0043. Bin Huang (@benny108), ORCID 0009-0003-6759-8393.
   OpenAI Codex assisted. Full rollback proof for the proposed statement. -/
namespace Rollback
open Finset

def Covers (K M R : ℕ) : Prop :=
  ∃ C : Finset ℕ, 0 ∈ C ∧ C ⊆ range (K+1) ∧ C.card ≤ M ∧
    ∀ i ≤ K, ∃ c ∈ C, c ≤ i ∧ i ≤ c+R

theorem frontier (K M R : ℕ) : Covers K M R ↔ K < M*(R+1) := by
  constructor
  · rintro ⟨C,_,_,m,h⟩
    have sub : range (K+1) ⊆ (C ×ˢ range (R+1)).image (fun p => p.1+p.2) := by
      intro i hi
      obtain ⟨c,hc,a,b⟩ := h i (by simp at hi;omega)
      exact mem_image.mpr ⟨(c,i-c),mem_product.mpr ⟨hc,mem_range.mpr (by omega)⟩,
        Nat.add_sub_of_le a⟩
    have l := (card_le_card sub).trans card_image_le
    rw [card_range,card_product,card_range] at l
    exact l.trans (Nat.mul_le_mul_right _ m)
  · intro bound
    let f := fun i : ℕ => i*(R+1)
    refine ⟨(range (K/(R+1)+1)).image f,mem_image.mpr ⟨0,by simp,by simp [f]⟩,?_,?_,?_⟩
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega : 0 < R+1)).mp
        (Nat.le_of_lt_succ (mem_range.mp hi))))
    · apply card_image_le.trans
      rw [card_range]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < R+1)).mpr bound
    · intro i hi
      refine ⟨f (i/(R+1)),mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right hi)),rfl⟩,Nat.div_mul_le_self _ _,?_⟩
      have e := Nat.mod_add_div i (R+1)
      rw [Nat.mul_comm (R+1)] at e
      have := Nat.mod_lt i (by omega : 0 < R+1)
      unfold f
      omega

theorem optimalRadius (K M R : ℕ) (h : 0 < M) : Covers K M R ↔ K/M ≤ R := by
  rw [frontier,Nat.mul_comm,← Nat.div_lt_iff_lt_mul h]
  omega
end Rollback
namespace Boundless.Curated.CS_A_ARCH_0043
open Finset
noncomputable section
open scoped Classical

theorem rootRun (d : Device) (v : Path) : reaches d [] v v.length := by
  refine ⟨v.map (fun a => [a]),by simp,?_,?_⟩
  · intro block h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact d.single a
  · have eq : (v.map (fun a => [a])).flatten = v := by
      induction v with
      | nil => rfl
      | cons a v ih => simp [ih]
    rw [eq];rfl

def dist (d : Device) (C : SetOfPaths) (v : Path) : ℕ :=
  if h : ∃ r, covers d C v r then Nat.find h else v.length

theorem dist_iff {d : Device} {C : SetOfPaths} (root : [] ∈ C) (v : Path) (r : ℕ) :
    dist d C v ≤ r ↔ covers d C v r := by
  have e : ∃ j, covers d C v j := ⟨_,[],root,rootRun d v⟩
  rw [dist,dite_eq_left e]
  constructor
  · intro h
    obtain ⟨u,hu,code,l,p,f⟩ := Nat.find_spec e
    exact ⟨u,hu,code,l.trans h,p,f⟩
  · exact Nat.find_min' e

theorem tailCount {d : Device} {x : Path} {C : SetOfPaths} {m : ℕ}
    (h : legal (line x) m C) (v : Path) :
    (∑ r ∈ range v.length, if Disjoint C (candidates (line x) d v r) then (1:ℝ) else 0) =
      (dist d C v : ℝ) := by
  have le : dist d C v ≤ v.length := (dist_iff h.1 _ _).mpr ⟨[],h.1,rootRun d v⟩
  have e : (range v.length).filter (fun r => Disjoint C (candidates (line x) d v r)) =
      range (dist d C v) := by
    ext r
    rw [mem_filter,mem_range,mem_range]
    constructor
    · rintro ⟨_,a⟩
      by_contra! l
      obtain ⟨u,hu,b⟩ := (dist_iff h.1 _ _).mp l
      exact disjoint_left.mp a hu (mem_filter.mpr ⟨h.2.1 hu,b⟩)
    · intro l
      refine ⟨l.trans_le le,disjoint_left.mpr ?_⟩
      intro u hu b
      exact l.not_ge ((dist_iff h.1 _ _).mpr ⟨u,hu,(mem_filter.mp b).2⟩)
  rw [← sum_filter,e]
  simp

def mass (x : Path) (q : ℝ) := ∑ v ∈ line x, q^v.length
def price (d : Device) (x : Path) (q fee : ℝ) (C : SetOfPaths) :=
  fee*C.card + intercept d x q C / mass x q

theorem rootLine (x : Path) : [] ∈ line x :=
  mem_image.mpr ⟨0,by simp,by simp⟩

theorem massPos (x : Path) {q : ℝ} (hq : 0 < q) : 0 < mass x q :=
  sum_pos (fun _ _ => pow_pos hq _) ⟨[],rootLine x⟩

theorem price_iff {d : Device} {x : Path} {C : SetOfPaths} {m : ℕ}
    {q fee b : ℝ} (hq : 0 < q) (h : legal (line x) m C) :
    achieves d x m q fee C b ↔ price d x q fee C ≤ b := by
  unfold price intercept
  simp_rw [tailCount h]
  constructor
  · rintro ⟨_,r,p,l⟩
    apply le_trans _ l
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (massPos x hq).le
    apply sum_le_sum
    intro v hv
    apply mul_le_mul_of_nonneg_left _ (pow_pos hq _).le
    exact_mod_cast (dist_iff h.1 v _).mpr (p v hv)
  · intro l
    exact ⟨h,dist d C,fun v _ => (dist_iff h.1 v _).mp le_rfl,l⟩

theorem envelope_iff {d : Device} {x : Path} {C : SetOfPaths} {m : ℕ}
    {q fee : ℝ} (hq : 0 < q) :
    C ∈ envelope d x m q fee ↔ legal (line x) m C ∧
      ∀ B, legal (line x) m B → price d x q fee C ≤ price d x q fee B := by
  have mem (B : SetOfPaths) : B ∈ (line x).powerset.filter (legal (line x) m) ↔
      legal (line x) m B := by
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun h => ⟨h.2.1,h⟩⟩
  unfold envelope
  dsimp only
  rw [mem_filter,mem]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro B
  rw [mem]
  apply imp_congr_right
  intro _
  unfold price
  have z := massPos x hq
  conv_rhs => rw [← mul_le_mul_iff_left₀ z,add_mul,add_mul,div_mul_cancel₀ _ z.ne',div_mul_cancel₀ _ z.ne']
  unfold mass
  constructor <;> intro h <;> linarith

theorem geometricAnswer : Geometric := by
  intro d x m q fee hm _ hq _ _
  constructor
  · let F := (line x).powerset.filter (legal (line x) m)
    have h : F.Nonempty := by
      have sub : ({[]} : SetOfPaths) ⊆ line x := singleton_subset_iff.mpr (rootLine x)
      exact ⟨{[]},mem_filter.mpr ⟨mem_powerset.mpr sub,by simp,sub,by simpa using hm⟩⟩
    obtain ⟨C,hc,p⟩ := exists_min_image F (price d x q fee) h
    refine ⟨C,(envelope_iff hq).mpr ⟨(mem_filter.mp hc).2,?_⟩⟩
    exact fun B hb => p B (mem_filter.mpr ⟨mem_powerset.mpr hb.2.1,hb⟩)
  · intro C
    rw [envelope_iff hq]
    apply and_congr_right
    intro hc
    constructor
    · intro p B b hb
      exact (price_iff hq hc).mpr ((p B hb.1).trans ((price_iff hq hb.1).mp hb))
    · intro p B hb
      exact (price_iff hq hc).mp (p B _ ((price_iff hq hb).mpr le_rfl))
end
end Boundless.Curated.CS_A_ARCH_0043
namespace Boundless.Curated.CS_A_ARCH_0043
open Finset
noncomputable section
open scoped Classical

theorem sieve (F : Finset SetOfPaths) (V : SetOfPaths) (p : SetOfPaths → Path → Prop) :
    (∑ S ∈ V.powerset, (-1:ℤ)^S.card *
      ((F.filter (fun C => ∀ v ∈ S, ¬p C v)).card : ℤ)) =
      ((F.filter (fun C => ∀ v ∈ V, p C v)).card : ℤ) := by
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,
    mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro C _
  have eq : V.powerset.filter (fun S => ∀ v ∈ S, ¬ p C v) =
      (V.filter (fun v => ¬ p C v)).powerset := by
    ext S
    simp only [mem_filter,mem_powerset,subset_iff]
    grind
  have z : V.filter (fun v => ¬p C v) = ∅ ↔ ∀ v ∈ V, p C v := by
    simp [filter_eq_empty_iff]
  rw [← sum_filter,eq,sum_powerset_neg_one_pow_card,if_congr z rfl rfl]

def avoid (T S : SetOfPaths) (d : Device) (r : Path → ℕ) :=
  T.erase [] \ S.biUnion (fun v => candidates T d v (r v))

theorem missedCount (T S : SetOfPaths) (d : Device) (m : ℕ) (r : Path → ℕ)
    (ht : [] ∈ T) :
    ((((T.powerset.filter (legal T m)).filter
      (fun C => ∀ v ∈ S, ¬covers d C v (r v))).card) : ℤ) =
      if ∃ v ∈ S, reaches d [] v (r v) then 0 else
        ∑ j ∈ range m, ((avoid T S d r).card.choose j : ℤ) := by
  split
  · next h =>
      obtain ⟨v,hv,e⟩ := h
      rw [filter_eq_empty_iff.mpr (by
        intro C hc a
        exact a v hv ⟨[],(mem_filter.mp hc).2.1,e⟩),card_empty,Nat.cast_zero]
  · next h =>
      let F := (T.powerset.filter (legal T m)).filter
        (fun C => ∀ v ∈ S, ¬covers d C v (r v))
      have rangeOk : Set.MapsTo (fun C : SetOfPaths => (C.erase []).card) ↑F ↑(range m) := by
        intro C hc
        have l := (mem_filter.mp (mem_filter.mp hc).1).2
        have u := card_pos.mpr (show C.Nonempty from ⟨[],l.1⟩)
        simp only [SetLike.mem_coe,mem_range,card_erase_of_mem l.1]
        have := l.2.2
        omega
      rw [card_eq_sum_card_fiberwise rangeOk,Nat.cast_sum]
      refine sum_congr rfl ?_
      intro j hj
      rw [← card_powersetCard]
      congr 1
      apply card_bij (fun C _ => C.erase [])
      · intro C hc
        obtain ⟨a,b⟩ := mem_filter.mp hc
        obtain ⟨u,w⟩ := mem_filter.mp a
        have sub := (mem_filter.mp u).2.2.1
        refine mem_powersetCard.mpr ⟨?_,b⟩
        intro z hz
        obtain ⟨ne,mem⟩ := mem_erase.mp hz
        refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,sub mem⟩,?_⟩
        intro t
        obtain ⟨v,hv,e⟩ := mem_biUnion.mp t
        exact w v hv ⟨z,mem,(mem_filter.mp e).2⟩
      · intro A a B b eq
        have root (C : SetOfPaths) (hc : C ∈ F) : [] ∈ C :=
          (mem_filter.mp (mem_filter.mp hc).1).2.1
        rw [← insert_erase (root A (mem_filter.mp a).1),eq,insert_erase (root B (mem_filter.mp b).1)]
      · intro B hb
        obtain ⟨sub,size⟩ := mem_powersetCard.mp hb
        have cut (u) (hu : u ∈ B) := mem_sdiff.mp (sub hu)
        have nr : [] ∉ B := fun e => (mem_erase.mp (cut [] e).1).1 rfl
        have st : insert [] B ⊆ T :=
          insert_subset ht (fun u hu => (mem_erase.mp (cut u hu).1).2)
        have eq := erase_insert nr
        refine ⟨insert [] B,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_powerset.mpr st,mem_insert_self _ _,st,?_⟩,?_⟩,by rw [eq,size]⟩,eq⟩
        · rw [card_insert_of_notMem nr,size];exact mem_range.mp hj
        · rintro v hv ⟨u,hu,b⟩
          rcases mem_insert.mp hu with rfl|e
          · exact h ⟨v,hv,b⟩
          · exact (cut u e).2 (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨st hu,b⟩⟩)

theorem fixedAnswer : FixedFrontier := by
  intro T V d m r ht _
  have h := sieve (T.powerset.filter (legal T m)) V (fun C v => covers d C v (r v))
  simp_rw [missedCount T _ d m r ht] at h
  rw [filter_filter] at h
  exact h
end
end Boundless.Curated.CS_A_ARCH_0043
namespace Boundless.Curated.CS_A_ARCH_0043
open Finset
noncomputable section
open scoped Classical
abbrev Node (T : SetOfPaths) := Sum (↥T) (Fin 3)
def coord (T : SetOfPaths) := Fintype.equivFin (Node T)
def label (T : SetOfPaths) (u : Path) : Node T :=
  if h : u ∈ T then .inl ⟨u,h⟩ else .inr 0
def nextNode (T : SetOfPaths) (a : Node T) (x : ℕ) : Node T :=
  match a with
  | .inl u => label T (u.val ++ [x])
  | .inr i => .inr (if i = 2 then 1 else 0)

abbrev trie (T : SetOfPaths) : Device where
  n := Fintype.card (Node T)
  start := coord T (label T [])
  step i x := coord T (nextNode T ((coord T).symm i) x)
  allowed := {b | b.length = 1}
  single _ := rfl

theorem trieStep (T : SetOfPaths) (a : Node T) (x : ℕ) :
    (trie T).step (coord T a) x = coord T (nextNode T a x) := by
  change coord T (nextNode T ((coord T).symm (coord T a)) x) = _
  rw [Equiv.symm_apply_apply]

theorem trieHard (T : SetOfPaths) : hard (trie T) := by
  let t (i : Fin 3) := coord T (.inr i)
  refine ⟨fun _ h => h,⟨0,t 0,t 1,?_,?_⟩,t 2,t 0,t 0,?_⟩
  · exact fun e => (by decide : (0 : Fin 3) ≠ 1) (Sum.inr.inj ((coord T).injective e))
  · unfold t; rw [trieStep,trieStep];rfl
  · unfold t; simp only [trie,Equiv.symm_apply_apply]
    exact fun e => (by decide : (0 : Fin 3) ≠ 1) (Sum.inr.inj ((coord T).injective e))

theorem trieState {T : SetOfPaths} (ht : tree T) (u : Path) :
    state (trie T) u = coord T (label T u) := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x ih =>
    change List.foldl _ _ (u ++ [x]) = _
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    unfold state at ih
    rw [ih,trieStep]
    by_cases h : u ∈ T
    · simp [label,h,nextNode]
    · have b : u ++ [x] ∉ T := fun e => h (ht.2 _ e _ (List.prefix_append _ _))
      simp [label,h,b,nextNode]

theorem onlyPrefix {T : SetOfPaths} (ht : tree T) {v : Path} (hv : v ∈ T)
    {u : Path} {r : ℕ} (h : reaches (trie T) u v r) :
    u <+: v ∧ v.length-u.length ≤ r := by
  obtain ⟨code,l,p,e⟩ := h
  have a : state (trie T) (u ++ code.flatten) = state (trie T) v := by
    unfold state at *
    rw [List.foldl_append];exact e
  rw [trieState ht,trieState ht,Equiv.apply_eq_iff_eq] at a
  have hvv : label T v = .inl ⟨v,hv⟩ := by simp [label,hv]
  rw [hvv] at a
  have b : u ++ code.flatten = v := by
    unfold label at a
    split at a
    · exact congrArg Subtype.val (Sum.inl.inj a)
    · contradiction
  have len : code.flatten.length = code.length := by
    clear l e a b
    induction code with
    | nil => rfl
    | cons x xs ih =>
      have z := (trieHard T).1 x (p x (by simp))
      simp [z,ih (fun y hy => p y (by simp [hy])),Nat.add_comm]
  exact ⟨⟨_,b⟩,by rw [← b,List.length_append,len];omega⟩

theorem replayPrefix (d : Device) {u v : Path} (h : u <+: v) :
    reaches d u v (v.length-u.length) := by
  obtain ⟨w,rfl⟩ := h
  refine ⟨w.map (fun a => [a]),by simp,?_,?_⟩
  · intro block e
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp e
    exact d.single a
  · have eq : (w.map (fun a => [a])).flatten = w := by
      induction w with
      | nil => rfl
      | cons a w ih => simp [ih]
    rw [eq];unfold state;rw [List.foldl_append]
end
end Boundless.Curated.CS_A_ARCH_0043
namespace Boundless.Curated.CS_A_ARCH_0043
open Finset
noncomputable section
open scoped Classical

theorem before {u v w : Path} (a : u <+: w) (b : v <+: w) (l : u.length ≤ v.length) :
    u <+: v := by
  apply List.prefix_iff_eq_take.mpr
  nth_rw 1 [List.prefix_iff_eq_take.mp a]
  rw [List.prefix_iff_eq_take.mp b,List.take_take,min_eq_left l]

theorem lineMem {x u : Path} : u ∈ line x ↔ u <+: x := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact List.take_prefix _ _
  · intro h
    exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h.length_le),
      (List.prefix_iff_eq_take.mp h).symm⟩

theorem lineTree (x : Path) : tree (line x) :=
  ⟨lineMem.mpr ⟨x,rfl⟩,fun _ h _ e => lineMem.mpr (e.trans (lineMem.mp h))⟩

theorem liftCover {x : Path} {m r : ℕ} (p : Rollback.Covers x.length m r)
    (d : Device) : chainOK x m r d := by
  obtain ⟨A,z,_,sz,h⟩ := p
  refine ⟨A.image (fun i => x.take i),⟨mem_image.mpr ⟨0,z,rfl⟩,?_,card_image_le.trans sz⟩,?_⟩
  · intro u hu
    obtain ⟨_,_,rfl⟩ := mem_image.mp hu
    exact lineMem.mpr (List.take_prefix _ _)
  · intro v hv
    have b := lineMem.mp hv
    obtain ⟨i,hi,l,t⟩ := h v.length b.length_le
    have a : (x.take i).length = i := by rw [List.length_take,min_eq_left (l.trans b.length_le)]
    obtain ⟨code,c,f,g⟩ := replayPrefix d (before (List.take_prefix i x) b (a.le.trans l))
    exact ⟨_,mem_image.mpr ⟨i,hi,rfl⟩,code,by omega,f,g⟩

theorem projectCover {x : Path} {m r : ℕ} (p : chainOK x m r (trie (line x))) :
    Rollback.Covers x.length m r := by
  obtain ⟨C,⟨z,sub,sz⟩,h⟩ := p
  refine ⟨C.image List.length,mem_image.mpr ⟨[],z,rfl⟩,?_,card_image_le.trans sz,?_⟩
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (lineMem.mp (sub hu)).length_le)
  · intro i hi
    have hv := lineMem.mpr (List.take_prefix i x)
    obtain ⟨u,hu,b⟩ := h _ hv
    obtain ⟨pr,l⟩ := onlyPrefix (lineTree x) hv b
    have a := pr.length_le
    rw [List.length_take,min_eq_left hi] at a l
    exact ⟨_,mem_image.mpr ⟨u,hu,rfl⟩,a,by omega⟩

def slots (k : ℕ) := min k (k/(Nat.log 2 k+1)+1)

theorem sublinear (c : ℕ) : ∃ N, ∀ k ≥ N, c * slots k ≤ k := by
  refine ⟨max (2*c) (2^(2*c)),?_⟩
  intro k hk
  obtain ⟨b,l⟩ := max_le_iff.mp hk
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) l
  have t := (Nat.mul_le_mul_left (k/(Nat.log 2 k+1)) (Nat.le_succ_of_le h)).trans
    (Nat.div_mul_le_self _ _)
  apply le_trans (Nat.mul_le_mul_left c (min_le_right k _))
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm c]
  rw [← Nat.mul_assoc,mul_comm _ 2,mul_assoc] at t
  omega

theorem chainAnswer : ChainFrontier := by
  constructor
  · intro x m r hm _
    refine ⟨⟨fun h => (Rollback.optimalRadius _ _ _ hm).mp (projectCover (h _)),
      fun h => liftCover ((Rollback.optimalRadius _ _ _ hm).mpr h)⟩,
      trie (line x),trieHard _,fun j => ⟨fun h => (Rollback.optimalRadius _ _ _ hm).mp
        (projectCover h),fun h => liftCover ((Rollback.optimalRadius _ _ _ hm).mpr h) _⟩⟩
  · refine ⟨slots,sublinear,?_⟩
    intro x hx
    refine ⟨le_min hx (Nat.succ_pos _),min_le_left _ _,liftCover ((Rollback.frontier _ _ _).mpr ?_)⟩
    by_cases h : 2 ≤ x.length
    · have l := Nat.log_pos (by decide : 1 < 2) h
      rw [slots,min_eq_right (Nat.div_lt_self hx (by omega : 1 < Nat.log 2 x.length+1))]
      rw [max_eq_right l]
      exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
    · rw [show x.length = 1 by omega]
      decide
end
end Boundless.Curated.CS_A_ARCH_0043
namespace Boundless.Curated.CS_A_ARCH_0043
open Finset
noncomputable section
open scoped Classical
def separate (W : Path → SetOfPaths) (S : SetOfPaths) :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (W v) (W w)

theorem greedy (T V : SetOfPaths) (budget : Path → ℝ)
    (h : ∀ v ∈ V, (window T v (budget v)).Nonempty) :
    let W := fun v => window T v (budget v)
    ∃ C S : SetOfPaths, C ⊆ T ∧ S ⊆ V ∧ C.card ≤ S.card ∧
      separate W S ∧ ∀ v ∈ V, ∃ u ∈ C, u ∈ W v := by
  let W := fun v => window T v (budget v)
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases ne : V.Nonempty
    · have top : ∀ v : Path, ∃ u : Path, v ∈ V →
          u ∈ W v ∧ ∀ a ∈ W v, u.length ≤ a.length := by
        intro v
        by_cases hv : v ∈ V
        · obtain ⟨u,hu,m⟩ := exists_min_image (W v) List.length (h v hv)
          exact ⟨u,fun _ => ⟨hu,m⟩⟩
        · exact ⟨[],fun a => (hv a).elim⟩
      choose f hf using top
      obtain ⟨v,hv,mx⟩ := exists_max_image V (fun w => (f w).length) ne
      have p := (hf v hv).1
      let U := V.filter (fun w => f v ∉ W w)
      have sub : U ⊆ V := filter_subset _ _
      have nv : v ∉ U := fun q => (mem_filter.mp q).2 p
      have sep (w) (hw : w ∈ U) : Disjoint (W v) (W w) := by
        apply disjoint_left.mpr
        intro a ha hb
        have fw := hf w (sub hw)
        have va := before (mem_filter.mp p).2.1 (mem_filter.mp ha).2.1 ((hf v hv).2 a ha)
        have l : (f w).length ≤ (f v).length := mx w (sub hw)
        have le : w.length - (f v).length ≤ w.length - (f w).length := Nat.sub_le_sub_left l _
        exact (mem_filter.mp hw).2 (mem_filter.mpr ⟨(mem_filter.mp p).1,
          va.trans (mem_filter.mp hb).2.1,(Nat.cast_le.mpr le).trans (mem_filter.mp fw.1).2.2⟩)
      obtain ⟨C,S,a,b,c,d,e⟩ := ih U ⟨sub,fun q => nv (q hv)⟩ (fun w hw => h w (sub hw))
      refine ⟨insert (f v) C,insert v S,insert_subset (mem_filter.mp p).1 a,
        insert_subset hv (b.trans sub),?_,?_,?_⟩
      · rw [card_insert_of_notMem (show v ∉ S from fun t => nv (b t))]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right c _)
      · intro i hi j hj neq
        rcases mem_insert.mp hi with rfl|u <;> rcases mem_insert.mp hj with rfl|w
        · exact (neq rfl).elim
        · exact sep _ (b w)
        · exact (sep _ (b u)).symm
        · exact d i u j w neq
      · intro i hi
        by_cases u : f v ∈ W i
        · exact ⟨_,mem_insert_self _ _,u⟩
        obtain ⟨z,hz,t⟩ := e i (mem_filter.mpr ⟨hi,u⟩)
        exact ⟨z,mem_insert_of_mem hz,t⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,∅,empty_subset _,empty_subset _,le_rfl,by simp [separate],by simp⟩
end
end Boundless.Curated.CS_A_ARCH_0043
namespace Boundless.Curated.CS_A_ARCH_0043
open Finset
noncomputable section
open scoped Classical
theorem packUpper {T : SetOfPaths} (ht : tree T) {m : ℕ} {fee ratio : ℝ}
    (hf : 0 < fee) {scale : Path → ℝ} (p : packing T m fee ratio scale)
    (d : Device) : online T m fee ratio scale d := by
  obtain ⟨t,_,lim,allW,bound⟩ := p
  let B := fun v => ratio*scale v - fee*t
  let V := (leaves T).filter (fun v => [] ∉ window T v (B v))
  have sub : V ⊆ leaves T := filter_subset _ _
  obtain ⟨C,S,hc,hs,sz,sep,hit⟩ := greedy T V B (fun v hv => allW v (sub hv))
  have card := bound S (hs.trans sub) (fun _ hv => (mem_filter.mp (hs hv)).2) sep
  let A := insert ([] : Path) C
  have le : A.card ≤ t := (card_insert_le _ _).trans (Nat.succ_le_of_lt (sz.trans_lt card))
  have ha : A ⊆ T := insert_subset ht.1 hc
  have eq : T.filter (fun u => decide (u ∈ A)) = A := by
    ext u
    simp only [mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨ha h,h⟩⟩
  refine ⟨fun u => decide (u ∈ A),?_⟩
  dsimp only
  rw [eq]
  refine ⟨⟨mem_insert_self _ _,ha,le.trans lim⟩,?_⟩
  intro v hv
  have witness : ∃ u ∈ A, u ∈ window T v (B v) := by
    by_cases h : [] ∈ window T v (B v)
    · exact ⟨[],mem_insert_self _ _,h⟩
    obtain ⟨u,a,b⟩ := hit v (mem_filter.mpr ⟨hv,h⟩)
    exact ⟨u,mem_insert_of_mem a,b⟩
  obtain ⟨u,a,b⟩ := witness
  obtain ⟨_,pr,l⟩ := mem_filter.mp b
  refine ⟨_,⟨u,a,replayPrefix d pr⟩,?_⟩
  unfold B at l
  have k := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le : (A.card : ℝ) ≤ t) hf.le
  linarith

theorem packLower {T : SetOfPaths} (ht : tree T) {m : ℕ} {fee ratio : ℝ}
    {scale : Path → ℝ} (p : online T m fee ratio scale (trie T)) :
    packing T m fee ratio scale := by
  obtain ⟨write,⟨root,sub,lim⟩,h⟩ := p
  let C := T.filter (fun u => write u)
  let W := fun v => window T v (ratio*scale v - fee*C.card)
  have hp : ∀ v ∈ leaves T, ∃ u ∈ C, u ∈ W v := by
    intro v hv
    obtain ⟨r,⟨u,hu,b⟩,l⟩ := h v hv
    obtain ⟨pr,k⟩ := onlyPrefix ht (mem_filter.mp hv).1 b
    refine ⟨u,hu,mem_filter.mpr ⟨sub hu,pr,?_⟩⟩
    exact (Nat.cast_le.mpr k).trans (le_sub_iff_add_le'.mpr l)
  refine ⟨C.card,card_pos.mpr ⟨[],root⟩,lim,?_,?_⟩
  · intro v hv
    obtain ⟨u,_,b⟩ := hp v hv
    exact ⟨u,b⟩
  · intro S hs nr sep
    have pick (v : Path) : ∃ u, v ∈ S → u ∈ C ∧ u ∈ W v := by
      by_cases a : v ∈ S
      · obtain ⟨u,hc,b⟩ := hp v (hs a)
        exact ⟨u,fun _ => ⟨hc,b⟩⟩
      · exact ⟨[],fun e => (a e).elim⟩
    choose f hf using pick
    have k : S.card ≤ (C.erase []).card := by
      apply card_le_card_of_injOn f
      · intro v hv
        exact mem_erase.mpr ⟨fun e => nr v hv (e ▸ (hf v hv).2),(hf v hv).1⟩
      · intro v hv w hw e
        by_contra neq
        exact disjoint_left.mp (sep v hv w hw neq) (hf v hv).2 (e.symm ▸ (hf w hw).2)
    have z : (C.erase []).card+1 = C.card := card_erase_add_one root
    omega
end
end Boundless.Curated.CS_A_ARCH_0043
namespace Boundless.Curated.CS_A_ARCH_0043
open Finset
noncomputable section
open scoped Classical
theorem leafCost {T : SetOfPaths} (ht : tree T) {m : ℕ} (hm : 1 ≤ m)
    {fee : ℝ} (hf : 0 < fee) {v : Path} (hv : v ∈ leaves T) (b : ℝ) :
    (∃ C, legal T m C ∧ ∃ r : ℕ, covers (trie T) C v r ∧ fee*C.card + r ≤ b) ↔
      oracle m fee v ≤ b := by
  have vt := (mem_filter.mp hv).1
  unfold oracle
  constructor
  · rintro ⟨C,⟨z,_,k⟩,r,⟨u,hu,p⟩,l⟩
    have c : 0 < C.card := card_pos.mpr ⟨[],z⟩
    by_cases one : C.card ≤ 1
    · have eq := card_le_one.mp one u hu [] z
      subst u
      have a := (onlyPrefix ht vt p).2
      simp only [List.length_nil,Nat.sub_zero] at a
      have e : C.card = 1 := by omega
      rw [e,Nat.cast_one,mul_one] at l
      apply le_trans _ l
      gcongr
      split
      · exact_mod_cast a
      · exact (min_le_right _ _).trans (Nat.cast_le.mpr a)
    · rw [ite_eq_right (show m ≠ 1 by omega)]
      have a : (2:ℝ) ≤ C.card := by exact_mod_cast (show 2 ≤ C.card by omega)
      have f := mul_le_mul_of_nonneg_left a hf.le
      linarith [min_le_left fee (v.length : ℝ),Nat.cast_nonneg (α := ℝ) r]
  · intro h
    by_cases a : fee + v.length ≤ b
    · refine ⟨{[]},⟨by simp,singleton_subset_iff.mpr ht.1,by simpa using hm⟩,
        v.length,⟨[],by simp,?_⟩,by simpa using a⟩
      simpa using replayPrefix (trie T) (show ([] : Path) <+: v from ⟨v,rfl⟩)
    have n : m ≠ 1 := by intro e;rw [ite_eq_left e] at h;exact a h
    rw [ite_eq_right n,min_def] at h
    split at h
    · let C : SetOfPaths := insert [] {v}
      have l : C.card ≤ 2 := by simpa using card_insert_le ([] : Path) {v}
      refine ⟨C,⟨mem_insert_self _ _,insert_subset ht.1 (singleton_subset_iff.mpr vt),by omega⟩,
        0,⟨v,by simp [C],⟨[],le_rfl,by simp,rfl⟩⟩,?_⟩
      have e : (C.card : ℝ) ≤ 2 := by exact_mod_cast l
      simp only [Nat.cast_zero,add_zero]
      linarith [mul_le_mul_of_nonneg_left e hf.le]
    · exact (a h).elim

theorem treeAnswer : TreeFrontier := by
  intro T m fee ht hm _ hf
  exact ⟨fun _ _ _ => ⟨fun p => packLower ht (p _),packUpper ht hf⟩,
    trie T,trieHard T,fun _ _ _ => ⟨packLower ht,fun p => packUpper ht hf p _⟩,
    fun _ hv b => leafCost ht hm hf hv b⟩
end
end Boundless.Curated.CS_A_ARCH_0043

open Boundless.Curated.CS_A_ARCH_0043 in
theorem BR.solution : Boundless.Curated.CS_A_ARCH_0043.OpenProblem := by
  exact ⟨fixedAnswer,chainAnswer,treeAnswer,geometricAnswer⟩
