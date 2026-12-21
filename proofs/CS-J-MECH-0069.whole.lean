import Boundless.Problems.ReserveLean.W50CrossFiveOneMonotoneEf1
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

-- Cubical parity obstruction in dimension five over the field of two elements.
section
namespace Cube
abbrev Face := List (Option Bool)
abbrev Form := Face → Bool

def dim : Face → Nat
 | [] => 0
 | none :: l => dim l + 1
 | some _ :: l => dim l

def opp : Face → Face
 | [] => []
 | none :: l => none :: opp l
 | some b :: l => some (!b) :: opp l

def cut (f : Form) (i : Option Bool) : Form := fun l => f (i::l)

def delta (f : Form) : Form
 | [] => false
 | some s :: l => delta (cut f (some s)) l
 | none :: l => xor (xor (f (some true::l)) (f (some false::l))) (delta (cut f none) l)

def hemi : Nat → Nat → Bool → Form → Bool
 | 0, 0, _, f => f []
 | 0, _+1, _, _ => false
 | n+1, 0, s, f => hemi n 0 s (cut f (some s))
 | n+1, k+1, s, f => xor (hemi n (k+1) s (cut f (some s))) (hemi n k (!s) (cut f none))

theorem same {a b c d : Bool} (h : a = b) (g : c = d) : xor a c = xor b d := by rw [h,g]

theorem hemi_add (n k : Nat) (s : Bool) (f g : Form) :
    hemi n k s (fun l => xor (f l) (g l)) = xor (hemi n k s f) (hemi n k s g) := by
  induction n generalizing k s f g with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => exact ih _ _ _ _
    | succ k =>
      have ab (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide +revert
      rw [hemi,hemi,hemi]
      exact (same (ih (k+1) s (cut f (some s)) (cut g (some s)))
        (ih k (!s) (cut f none) (cut g none))).trans (ab _ _ _ _)

theorem hemi_congr (n k : Nat) (s : Bool) (f g : Form)
    (h : ∀ l : Face, l.length = n → dim l = k → f l = g l) :
    hemi n k s f = hemi n k s g := by
  induction n generalizing k s f g with
  | zero =>
    cases k
    · exact h [] rfl rfl
    · rfl
  | succ n ih =>
    cases k with
    | zero =>
      rw [hemi,hemi]
      exact ih _ _ _ _ (fun l hl hd => h (_ :: l) (by simp [hl]) hd)
    | succ k =>
      rw [hemi,hemi]
      exact same
        (ih _ _ _ _ (fun l hl hd => h (some s :: l) (by simp [hl]) hd))
        (ih _ _ _ _ (fun l hl hd => h (none :: l) (by simp [hl]) (by simp [dim,hd])))

theorem antipode (n k : Nat) (s : Bool) (f : Form) :
    hemi n k s (fun l => f (opp l)) = hemi n k (!s) f := by
  induction n generalizing k s f with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => exact ih 0 s (cut f (some (!s)))
    | succ k => exact same (ih (k+1) s (cut f (some (!s)))) (ih k (!s) (cut f none))

theorem boundary (n k : Nat) (s : Bool) (f : Form) :
    hemi n (k+1) s (delta f) = xor (hemi n k s f) (hemi n k (!s) f) := by
  induction n generalizing k s f with
  | zero => cases k <;> simp [hemi]
  | succ n ih =>
    rw [hemi]
    have h : cut (delta f) none = fun l =>
        xor (xor (cut f (some true) l) (cut f (some false) l)) (delta (cut f none) l) := by
      funext l; simp [cut,delta]
    have hs : cut (delta f) (some s) = delta (cut f (some s)) := by
      funext l; simp [cut,delta]
    rw [hs,ih,h,hemi_add,hemi_add]
    have hz (g : Form) (b : Bool) : hemi n 0 b (delta g) = false := by
      clear ih
      induction n generalizing g with
      | zero => rfl
      | succ n ih' =>
        rw [hemi, show cut (delta g) (some b) = delta (cut g (some b)) by funext l; simp [cut,delta]]
        exact ih' _
    cases k with
    | zero =>
      rw [hz,hemi,hemi]
      cases s <;> simp; grind
    | succ k =>
      rw [ih,hemi,hemi]
      cases s <;> simp <;> grind

theorem obstruction (n : Nat) (f : Nat → Form)
    (start : ∀ l : Face, l.length = n → dim l = 0 → xor (f 0 l) (f 0 (opp l)) = true)
    (step : ∀ k < 5, ∀ l : Face, l.length = n → dim l = k+1 →
      delta (f k) l = xor (f (k+1) l) (f (k+1) (opp l)))
    (stop : ∀ l : Face, l.length = n → dim l = 5 → f 5 l = false) : False := by
  have ha (k : Nat) (h : k ≤ 5) : xor (hemi n k true (f k)) (hemi n k false (f k)) = true := by
    induction k with
    | zero =>
      have he := hemi_congr n 0 true (fun l => xor (f 0 l) (f 0 (opp l))) (fun _ => true) start
      rw [hemi_add,antipode] at he
      have ht (j : Nat) : hemi j 0 true (fun _ => true) = true := by
        induction j with
        | zero => rfl
        | succ j ih => exact ih
      exact he.trans (ht _)
    | succ k ih =>
      have he := hemi_congr n (k+1) true (delta (f k))
        (fun l => xor (f (k+1) l) (f (k+1) (opp l))) (step k h)
      rw [boundary,hemi_add,antipode] at he
      exact he.symm.trans (ih (by omega))
  have hz (s : Bool) : hemi n 5 s (f 5) = false := by
    have hi := hemi_congr n 5 s (f 5) (fun _ => false) stop
    have h0 := hemi_add n 5 s (fun _ => false) (fun _ => false)
    rw [hi]
    change hemi n 5 s (fun _ => false) = xor _ _ at h0
    simpa using h0
  have hh := ha 5 (by decide)
  rw [hz,hz] at hh
  contradiction
end Cube
end

-- Five rejection families and the choice of the singleton agent.
section
open Finset BoundlessResearch.Round50.GroupFiveOne
namespace FiveClasses

variable {m : ℕ}
abbrev Goods (m : ℕ) := Finset (Fin m)
abbrev Profile (m : ℕ) := Fin 6 → Goods m → ℝ

def rejection (u : Profile m) (i : Fin 5) (S : Goods m) : Prop :=
  ∀ R ⊆ S, R.card ≤ 1 → u i.castSucc (univ \ S) < u i.castSucc (S \ R)

def Upward (H : Fin 5 → Goods m → Prop) :=
  ∀ i S T, S ⊆ T → H i S → H i T

def Intersect (H : Fin 5 → Goods m → Prop) :=
  ∀ i S T, H i S → H i T → 2 ≤ (S ∩ T).card

def Deletion : Prop :=
  ∀ (l : ℕ) (H : Fin 5 → Goods l → Prop), Upward H → Intersect H →
    ∃ X Y : Goods l, Disjoint X Y ∧ (univ \ (X ∪ Y)).card ≤ 1 ∧
      (∀ i, ¬ H i X) ∧ (∀ i, ¬ H i Y)

variable {u : Profile m}

theorem upward (hu : NormalizedMonotone u) : Upward (rejection u) := by
  intro i S T h hS R _ hc
  have h1 : univ \ T ⊆ (univ \ S : Goods m) := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun hs => (mem_sdiff.mp hx).2 (h hs)⟩
  have h2 : S \ (R ∩ S) ⊆ T \ R := by
    intro x hx
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨h hx',fun hr => hn (mem_inter.mpr ⟨hr,hx'⟩)⟩
  exact lt_of_le_of_lt (hu.2.2 _ _ _ h1)
    (lt_of_lt_of_le (hS (R ∩ S) inter_subset_right
      ((card_le_card inter_subset_left).trans hc)) (hu.2.2 _ _ _ h2))

theorem intersection (hu : NormalizedMonotone u) : Intersect (rejection u) := by
  intro i S T hS hT
  by_contra! h
  have f : S \ (S ∩ T) ⊆ univ \ T := by
    intro x hx
    obtain ⟨hs,hx'⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun ht => hx' (mem_inter.mpr ⟨hs,ht⟩)⟩
  have g : T \ (S ∩ T) ⊆ univ \ S := by
    intro x hx
    obtain ⟨ht,hx'⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun hs => hx' (mem_inter.mpr ⟨hs,ht⟩)⟩
  have a := lt_of_lt_of_le (hS _ inter_subset_left (by omega)) (hu.2.2 _ _ _ f)
  exact a.not_ge (le_of_lt (lt_of_lt_of_le (hT _ inter_subset_right (by omega)) (hu.2.2 _ _ _ g)))

theorem orient (hu : NormalizedMonotone u) {X Y : Goods m}
    (hg : (univ \ (X ∪ Y)).card ≤ 1)
    (hx : ∀ i, ¬ rejection u i X) (hp : u 5 Y ≤ u 5 X) :
    GroupEF1 u (univ \ X) := by
  have hc : (univ \ (univ \ X) : Goods m) = X := by ext; simp
  intro i
  by_cases hi : i.val < 5
  · let j : Fin 5 := ⟨i.val,hi⟩
    have hn := hx j
    unfold rejection at hn
    push Not at hn
    obtain ⟨R,hr,hc',hv⟩ := hn
    rw [Own,ite_eq_left hi,hc]
    exact ⟨R,hr,hc',hv⟩
  have he : i = 5 := by omega
  subst i
  rw [Own,ite_eq_right hi,hc]
  refine ⟨univ \ (X ∪ Y),?_,hg,le_trans (hu.2.2 _ _ Y ?_) hp⟩
  · intro g h
    exact mem_sdiff.mpr ⟨mem_univ _,fun h' => (mem_sdiff.mp h).2 (mem_union_left _ h')⟩
  · intro g h
    obtain ⟨h',hn⟩ := mem_sdiff.mp h
    by_contra hy
    exact hn (mem_sdiff.mpr ⟨mem_univ _,fun hc' =>
      (mem_union.mp hc').elim (mem_sdiff.mp h').2 hy⟩)

theorem reduction (h : Deletion) : MonotoneEF1Exists := by
  intro l v hv
  obtain ⟨X,Y,_,hg,hx,hy⟩ := h l (rejection v) (upward hv) (intersection hv)
  rcases le_total (v 5 Y) (v 5 X) with hp|hp
  · exact ⟨_,orient hv hg hx hp⟩
  · rw [union_comm] at hg
    exact ⟨_,orient hv hg hy hp⟩
end FiveClasses
end

-- Augmented chains evaluated on cochains of ordered lists, including the prism formula.
section
namespace Chains
variable {α : Type}
abbrev Co (α : Type) := List α → Bool
abbrev Ch (α : Type) := Co α → Bool
abbrev Fam (α : Type) := List α → Prop
def pre (a : α) (f : Co α) : Co α := fun l => f (a::l)
def d (f : Co α) : Co α
 | [] => false
 | a::l => xor (f l) (d (pre a f) l)
theorem dp (a : α) (f : Co α) :
    pre a (d f) = fun l => xor (f l) (d (pre a f) l) := by funext l; simp [pre,d]
theorem dadd (f g : Co α) (l : List α) :
    d (fun l => xor (f l) (g l)) l = xor (d f l) (d g l) := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [d,d,d,show pre a (fun l => xor (f l) (g l)) =
      (fun l => xor (pre a f l) (pre a g l)) from rfl,ih]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]
theorem dd (f : Co α) (l : List α) : d (d f) l = false := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => rw [d,dp,dadd,ih];simp
theorem dmap (r : α → α) (f : Co α) (l : List α) :
    d (fun l => f (l.map r)) l = d f (l.map r) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [d,List.map_cons,d]
    exact Cube.same rfl (ih (pre (r a) f))
theorem dcongr (f g : Co α) (l : List α)
    (h : ∀ u : List α, u.length+1 = l.length → u.Sublist l → f u = g u) : d f l = d g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [d,d,h l rfl ((List.Sublist.refl l).cons a)]
    exact Cube.same rfl (ih _ _ fun u hu hs => h (a::u) (by simp [hu]) (hs.cons_cons a))
structure Valid (K : Fam α) (k : Nat) (C : Ch α) : Prop where
  add : ∀ f g, C (fun l => xor (f l) (g l)) = xor (C f) (C g)
  congr : ∀ f g, (∀ l : List α, l.length = k → K l → f l = g l) → C f = C g
def cycle (C : Ch α) : Prop := ∀ f, C (d f) = false
def Fill (K : Fam α) (k : Nat) (C : Ch α) : Prop :=
  ∃ D : Ch α, Valid K (k+1) D ∧ ∀ f, D (d f) = C f

variable {K J : Fam α} {k : Nat} {C : Ch α}
theorem Valid.zero (h : Valid K k C) : C (fun _ => false) = false := by
  have a := h.add (fun _ => false) (fun _ => false)
  simpa using a
theorem Valid.sub (h : Valid K k C) (hs : ∀ l, K l → J l) : Valid J k C :=
  ⟨h.add, fun _ _ he => h.congr _ _ (fun l hl hk => he l hl (hs l hk))⟩
theorem cone (h : Valid K k C) (hc : cycle C) (a : α) (ha : ∀ l, K l → J (a::l)) :
    Fill J k C := by
  refine ⟨fun f => C (pre a f), ⟨fun f g => h.add (pre a f) (pre a g),?_⟩,?_⟩
  · exact fun f g he => h.congr _ _ (fun l hl hk => he (a::l) (by simp [hl]) (ha l hk))
  · intro f
    change C (pre a (d f)) = _
    rw [dp,h.add,hc];simp

def prism (r : α → α) (f : Co α) : Co α
 | [] => false
 | a::l => xor (f (a::r a::l.map r)) (prism r (pre a f) l)
theorem padd (r : α → α) (f g : Co α) (l : List α) :
    prism r (fun l => xor (f l) (g l)) l = xor (prism r f l) (prism r g l) := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [prism,prism,prism,show pre a (fun l => xor (f l) (g l)) =
      (fun l => xor (pre a f l) (pre a g l)) from rfl,ih]
    simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
theorem prism_id (r : α → α) (f : Co α) (l : List α) :
    prism r (d f) l = xor (xor (f l) (f (l.map r))) (d (prism r f) l) := by
  induction l generalizing f with
  | nil => simp [prism,d]
  | cons a l ih =>
    have he : pre a (prism r f) = fun l =>
        xor (pre (r a) (pre a f) (l.map r)) (prism r (pre a f) l) := by
      funext t; rw [pre,prism];rfl
    rw [prism,dp,padd,ih,List.map_cons,d,d,d,he,dadd,dmap]
    simp only [pre]
    simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]
    have cut2 (x y : Bool) : xor x (xor x y) = y := by decide +revert
    simp only [cut2]
theorem pcongr (r : α → α) (f g : Co α) (l : List α)
    (h : ∀ u : List α, u.length = l.length+1 → (∀ a ∈ u, a ∈ l ∨ a ∈ l.map r) → f u = g u) :
    prism r f l = prism r g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [prism,prism]
    refine Cube.same (h _ (by simp) ?_) (ih (pre a f) (pre a g) ?_)
    · intro b hb; simp at hb ⊢; grind
    · intro u hu hs
      apply h (a::u) (by simp [hu])
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hm
      · exact Or.inl (by simp)
      rcases hs b hm with hl|hl
      · exact Or.inl (List.mem_cons_of_mem _ hl)
      · exact Or.inr (by rw [List.map_cons];exact List.mem_cons_of_mem _ hl)

theorem project {L : Fam α} (h : Valid K k C) (hc : cycle C) (r : α → α)
    (hr : ∀ l, K l → J (l.map r))
    (hp : ∀ l, K l → ∀ u : List α, (∀ a ∈ u, a ∈ l ∨ a ∈ l.map r) → L u)
    (hf : ∀ E, Valid J k E → cycle E → Fill L k E) : Fill L k C := by
  let E : Ch α := fun f => C (fun l => f (l.map r))
  have hv : Valid J k E := ⟨fun f g => h.add (fun l => f (l.map r)) (fun l => g (l.map r)),
    fun f g he => h.congr _ _ (fun l hl hk => he _ (by simp [hl]) (hr l hk))⟩
  have hz : cycle E := by
    intro f
    unfold E
    exact (congrArg C (funext (dmap r f))).symm.trans (hc _)
  obtain ⟨D,hd,he⟩ := hf E hv hz
  refine ⟨fun f => xor (D f) (C (prism r f)),⟨?_,?_⟩,?_⟩
  · intro f g
    simp only [hd.add,show prism r (fun l => xor (f l) (g l)) =
      (fun l => xor (prism r f l) (prism r g l)) from funext (padd r f g),h.add]
    simp only [Bool.xor_assoc,Bool.xor_left_comm]
  · intro f g eq
    exact Cube.same (hd.congr _ _ eq) (h.congr _ _ fun l hl hk =>
      pcongr r f g l fun u hu hs => eq u (by omega) (hp l hk u hs))
  · intro f
    change xor (D (d f)) (C (prism r (d f))) = _
    rw [he,show prism r (d f) = _ from funext (prism_id r f),h.add,h.add,hc]
    unfold E
    simp only [Bool.xor_comm,Bool.xor_left_comm,Bool.xor_self,Bool.false_xor]
end Chains
end

-- Filling below the number of pairwise disjoint axes by successive coning.
section
namespace Chains
variable {α : Type} {K : Fam α} {k : Nat} {C : Ch α}

def hereditary (K : Fam α) := ∀ l, K l → ∀ u : List α, u ⊆ l → K u
def touch (q : α → Prop) (l : List α) := ∃ a ∈ l, q a
def wiped (C : Ch α) (q : α → Prop) :=
  ∀ f : Co α, (∀ l, touch q l → f l = false) → C f = false
noncomputable def cap (a : α) (q : α → Prop) (f : Co α) : Co α :=
  fun l => by classical exact if touch q l then false else f (a::l)

theorem dc0 (l : List α) : d (fun _ => false) l = false := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [d];exact (Bool.false_xor _).trans ih

theorem list_split_loss (u l : List α) (hu : u.length+1=l.length) (hs : u.Sublist l)
    (x : α) (hx : x ∈ l) (hx' : x ∉ u) (b : α) (hb : b ∈ l) (hbx : b ≠ x) : b ∈ u := by
  induction hs with
  | slnil => contradiction
  | @cons l₁ l₂ c h ih =>
    have eh := h.eq_of_length (by simp at hu;exact hu)
    subst l₁
    simp at hx hb
    grind
  | @cons_cons l₁ l₂ c h ih =>
    simp at hx hx' hb hu ⊢
    grind

theorem block (h : Valid K k C) (hc : cycle C) (hd : hereditary K)
    (a : α) (q : α → Prop) (ha : ∀ l, K l → ¬ touch q l → K (a::l)) :
    ∃ E, Valid K k E ∧ cycle E ∧ wiped E (fun v => v = a ∨ q v) ∧
      (∀ p, (∀ x, q x → ¬p x) → wiped C p → wiped E p) ∧ (Fill K k E → Fill K k C) := by
  classical
  let D : Ch α := fun f => C (cap a q f)
  have vd : Valid K (k+1) D := by
    constructor
    · intro f g
      unfold D
      rw [← h.add]
      apply congrArg C
      funext l
      unfold cap
      split <;> rfl
    · intro f g he
      exact h.congr _ _ fun l hl hk => by
        unfold cap
        split
        · rfl
        · exact he _ (by simp [hl]) (ha l hk (by assumption))
  let E : Ch α := fun f => xor (C f) (D (d f))
  have ve : Valid K k E := by
    constructor
    · intro f g
      unfold E
      rw [h.add,show d (fun l => xor (f l) (g l)) = _ from funext (dadd f g),vd.add]
      simp only [Bool.xor_assoc,Bool.xor_left_comm]
    · intro f g he
      exact Cube.same (h.congr _ _ he) (vd.congr _ _ fun l hl hk =>
        dcongr f g l fun u hu sub => he u (by omega) (hd l hk u sub.subset))
  refine ⟨E,ve,?_,?_,?_,?_⟩
  · intro f
    unfold E
    rw [hc,show d (d f) = _ from funext (dd f),vd.zero];rfl
  · intro f hf
    have h1 : pre a f = fun _ => false := funext fun l => hf (a::l) ⟨a,by simp,Or.inl rfl⟩
    have hh : (fun l => xor (f l) (cap a q (d f) l)) = fun _ => false := by
      funext l
      unfold cap
      split
      · rename_i ht
        obtain ⟨x,hx,hq⟩ := ht
        rw [hf l ⟨x,hx,Or.inr hq⟩];rfl
      · rw [d,h1,dc0];simp
    unfold E D
    rw [← h.add,hh,h.zero]
  · intro p hp hw f hf
    have hh : C (fun l => xor (cap a q (d f) l) (d (cap a q f) l)) = false := by
      apply hw
      intro l ht
      have h0 := hf l ht
      by_cases he : touch q l
      · have heq : d (cap a q f) l = false := by
          apply Eq.trans _ (dc0 l)
          apply dcongr
          intro u hu hs
          unfold cap
          split
          · rfl
          · rename_i hn
            obtain ⟨x,hx,hq⟩ := he
            obtain ⟨b,hb,hp'⟩ := ht
            have hbx : b ≠ x := fun e => hp x hq (e ▸ hp')
            have hx' : x ∉ u := fun h' => hn ⟨x,h',hq⟩
            have hm : b ∈ u := by
              have := list_split_loss u l hu hs x hx hx' b hb hbx
              exact this
            exact hf _ ⟨b,List.mem_cons_of_mem _ hm,hp'⟩
        rw [heq,cap,ite_eq_left he];rfl
      · have heq : d (cap a q f) l = d (pre a f) l := by
          apply dcongr
          intro u _ hs
          have hn : ¬ touch q u := fun ⟨x,hx,hq⟩ => he ⟨x,hs.subset hx,hq⟩
          simp [cap,hn,pre]
        rw [heq,cap,ite_eq_right he,d,h0];simp
    rw [h.add,hc] at hh
    unfold E D
    rw [hw f hf]
    simpa using hh
  · rintro ⟨F,vf,hf⟩
    refine ⟨fun f => xor (F f) (D f),⟨?_,?_⟩,?_⟩
    · intro f g
      rw [vf.add,vd.add]
      simp only [Bool.xor_assoc,Bool.xor_left_comm]
    · exact fun f g he => Cube.same (vf.congr f g he) (vd.congr f g he)
    · intro f
      change xor (F (d f)) (D (d f)) = _
      rw [hf];unfold E; simp

theorem vanish (h : Valid K k C) (ps : List (α → Prop))
    (hp : ∀ p ∈ ps, wiped C p) (f : Co α)
    (hf : ∀ l : List α, l.length = k → K l → (∀ p ∈ ps, touch p l) → f l = false) : C f = false := by
  classical
  induction ps generalizing f with
  | nil => exact (h.congr f _ fun l hl hk => hf l hl hk (by simp)).trans h.zero
  | cons p ps ih =>
    let g : Co α := fun l => if touch p l then f l else false
    have hz := hp p (by simp) (fun l => xor (f l) (g l)) (fun l h' => by simp [g,h'])
    have hg : C g = false := by
      apply ih (fun q hq => hp q (by simp [hq]))
      intro l hl hk ha
      unfold g
      split
      · exact hf l hl hk (by simp_all)
      rfl
    rw [h.add,hg] at hz
    simpa using hz

theorem axes (h : Valid K k C) (hc : cycle C) (hd : hereditary K)
    (ps : List (α → Prop)) (ht : ∀ p ∈ ps, ∃ a, p a ∧
      ∀ l, K l → ¬touch (fun x => p x ∧ x ≠ a) l → K (a::l))
    (hs : ps.Pairwise (fun p q => ∀ a, p a → ¬q a))
    (hn : k < ps.length) : Fill K k C := by
  classical
  suffices ∀ (qs : List (α → Prop)) (E : Ch α), Valid K k E → cycle E →
      (∀ q ∈ qs, wiped E q) → (qs ++ ps).Pairwise (fun p q => ∀ a, p a → ¬q a) →
      k < (qs ++ ps).length → Fill K k E by
    exact this [] C h hc (by simp) hs hn
  clear hs hn
  induction ps with
  | nil =>
    intro qs E he hz hw hp hlen
    simp only [List.append_nil] at hp hlen
    have small (rs : List (α → Prop)) (l : List α) (hr : rs.Pairwise (fun p q => ∀ a, p a → ¬q a))
        (hm : ∀ p ∈ rs, touch p l) : rs.length ≤ l.length := by
      induction rs generalizing l with
      | nil => simp
      | cons p rs ih =>
        obtain ⟨x,hx,hpx⟩ := hm p (by simp)
        obtain ⟨u,v,rfl⟩ := List.append_of_mem hx
        obtain ⟨hd',hr'⟩ := List.pairwise_cons.mp hr
        have hu := ih (u++v) hr' (by
          intro q hq
          obtain ⟨b,hb,hb'⟩ := hm q (by simp [hq])
          have ne : b ≠ x := fun e => hd' q hq x hpx (e ▸ hb')
          exact ⟨b,by simp at hb ⊢; grind,hb'⟩)
        simp at hu ⊢
        omega
    exact ⟨fun _ => false,⟨fun _ _ => rfl,fun _ _ _ => rfl⟩,fun f =>
      (vanish he qs hw f (fun l hl _ hh => by have := small qs l hp hh; omega)).symm⟩
  | cons p ps ih =>
    intro qs E he hz hw hp hlen
    obtain ⟨a,ha,hok⟩ := ht p (by simp)
    obtain ⟨D,vd,zd,wp,wo,hf⟩ := block he hz hd a _ hok
    have hh : wiped D p := by
      intro f hff
      apply wp
      rintro l ⟨x,hx,rfl|⟨hv,_⟩⟩
      · exact hff _ ⟨_,hx,ha⟩
      exact hff _ ⟨_,hx,hv⟩
    apply hf
    apply ih (fun q hq => ht q (by simp [hq])) (qs++[p]) D vd zd
    · intro q hq
      rcases List.mem_append.mp hq with hq'|hq'
      · apply wo q _ (hw q hq')
        intro x hx hqx
        exact (List.pairwise_append.mp hp).2.2 q hq' p (by simp) x hqx hx.1
      · rw [List.mem_singleton.mp hq'];exact hh
    · simpa
    · simpa using hlen
end Chains
end

-- Counting pair incidences in a five-element set and in complements.
section
open Finset FiveClasses
namespace LocalFive
variable {m : Nat}
abbrev Pairs (D : Goods m) := powersetCard 2 D
lemma total (D : Goods m) (U : Fin 5 → Goods m) (hs : ∀ i, U i ⊆ D) :
    ∑ e ∈ Pairs D, (univ.filter (fun i => e ⊆ U i)).card =
      ∑ i, (U i).card.choose 2 := by
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  have h : (Pairs D).filter (fun e => e ⊆ U i) = Pairs (U i) := by
    ext e
    simp only [Pairs,mem_filter,mem_powersetCard]
    exact ⟨fun ⟨⟨_,h⟩,s⟩ => ⟨s,h⟩, fun ⟨s,h⟩ => ⟨⟨Subset.trans s (hs i),h⟩,s⟩⟩
  rw [h]
  simp [Pairs,card_powersetCard]

lemma impossible (D : Goods m) (hd : D.card = 5)
    (U : Fin 5 → Goods m) (hs : ∀ i, U i ⊆ D)
    (hc : ∀ i, (U i).card = 2 ∨ (U i).card = 3)
    (hn : ∀ e ∈ Pairs D, ∃ i, e ⊆ D \ U i)
    (he : ∀ e ∈ Pairs D, (¬∃ i, e ⊆ U i) → ∀ t ∈ Pairs (D \ e), ∃ i, U i = t) : False := by
  let p := fun e : Goods m => (univ.filter fun i => e ⊆ U i).card
  let q := fun e : Goods m => (univ.filter fun i => e ⊆ D \ U i).card
  have hq (e) (h : e ∈ Pairs D) : 1 ≤ q e := by
    obtain ⟨i,hi⟩ := hn e h
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hm (e) (h : e ∈ Pairs D) (hz : p e = 0) : 3 ≤ q e := by
    have hno : ¬∃ i, e ⊆ U i := by
      rintro ⟨i,hi⟩
      have hh : 0 < p e := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      omega
    have sub : Pairs (D \ e) ⊆ (univ.filter (fun i => e ⊆ D \ U i)).image U := by
      intro t ht
      obtain ⟨i,rfl⟩ := he e h hno t ht
      refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_powersetCard.mp h).1 hx,fun hi =>
        (mem_sdiff.mp ((mem_powersetCard.mp ht).1 hi)).2 hx⟩
    have h1 := (card_le_card sub).trans card_image_le
    rw [Pairs,card_powersetCard,card_sdiff_of_subset (mem_powersetCard.mp h).1,hd,
      (mem_powersetCard.mp h).2] at h1
    exact h1
  have hh : ∑ e ∈ Pairs D, (p e + q e) = ∑ _e ∈ Pairs D, 2 := by
    unfold p q
    rw [sum_add_distrib,total D U hs,total D (fun i => D \ U i) (fun _ => sdiff_subset),
      ← sum_add_distrib]
    have h : ∀ i, (U i).card.choose 2 + (D \ U i).card.choose 2 = 4 := by
      intro i
      rw [card_sdiff_of_subset (hs i),hd]
      rcases hc i with e|e <;> rw [e] <;> decide
    simp only [h,sum_const,Pairs,card_powersetCard,hd,card_univ,Fintype.card_fin]
    decide
  have pt (e) (h : e ∈ Pairs D) : p e = 1 := by
    by_contra ne
    have hlt : ∑ _x ∈ Pairs D, 2 < ∑ x ∈ Pairs D, (p x + q x) := by
      refine sum_lt_sum (fun x hx => ?_) ⟨e,h,?_⟩
      · have := hq x hx
        have := hm x hx
        omega
      · have := hq e h
        have := hm e h
        omega
    exact hlt.ne hh.symm
  have h1 := total D U hs
  change ∑ e ∈ Pairs D, p e = _ at h1
  rw [sum_congr rfl pt,sum_const,Pairs,card_powersetCard,hd] at h1
  let b := fun i => if (U i).card = 3 then 1 else 0
  have eq (i) : (U i).card.choose 2 = 1+2*b i := by
    unfold b
    rcases hc i with e|e <;> rw [e] <;> decide
  simp only [eq,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h1
  change 10 * 1 = 5 * 1 + 2 * ∑ i, b i at h1
  omega
end LocalFive
end

-- One signed color is missing among the minimal patterns of a hard five-face.
section
open Finset FiveClasses
namespace LocalFive
variable {m : Nat}
abbrev Pat (m : Nat) := Bool → Fin 5 → Goods m → Prop
structure Rule (D : Goods m) (v : Pat m) : Prop where
  size : ∀ b i P, v b i P → P ⊆ D ∧ (P.card = 2 ∨ P.card = 3)
  anti : ∀ b i P j Q, v b i P → v b j Q → P ⊆ Q → P = Q
  cross : ∀ b i P Q, v b i P → v (!b) i Q → 2 ≤ (P ∩ Q).card
  many : ∀ b P, P ⊆ D → P.card = 3 → ∃ i Q, v b i Q ∧ Q ⊆ P
  split : ∀ b P Q, P ∈ Pairs D → Q ∈ Pairs (D \ P) → (∃ i, v b i P) ∨ (∃ i, v (!b) i Q)
variable {D : Goods m} {v : Pat m}
def Full (v : Pat m) : Prop := ∀ b i, ∃ P, v b i P
lemma includes {P Q : Goods m} (h : 2 ≤ (P ∩ Q).card) (hc : P.card = 2) : P ⊆ Q := by
  rw [← eq_of_subset_of_card_le (show P ∩ Q ⊆ P from inter_subset_left) (by omega)]
  exact inter_subset_right

lemma pure (hd : D.card = 5) (h : Rule D v) (hf : Full v)
    (b : Bool) (hp : ∀ i P, v b i P → P.card = 2) : False := by
  classical
  let U := fun i => D.filter (fun x => ∃ P, v b i P ∧ x ∈ P)
  have sub (i) : U i ⊆ D := filter_subset _ _
  have inside (i P) (hP : v b i P) : P ⊆ U i := fun x hx =>
    mem_filter.mpr ⟨(h.size b i P hP).1 hx,P,hP,hx⟩
  have other (i Q) (hQ : v (!b) i Q) : U i ⊆ Q := by
    intro x hx
    obtain ⟨P,hP,hx'⟩ := (mem_filter.mp hx).2
    exact includes (h.cross b i P Q hP hQ) (hp i P hP) hx'
  have sizes (i) : (U i).card = 2 ∨ (U i).card = 3 := by
    obtain ⟨P,hP⟩ := hf b i
    obtain ⟨Q,hQ⟩ := hf (!b) i
    have := card_le_card (inside i P hP)
    have := card_le_card (other i Q hQ)
    have := (h.size _ _ _ hQ).2
    have := hp i P hP
    omega
  apply impossible D hd U sub sizes
  · intro e he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    obtain ⟨i,Q,hQ,hsub⟩ := h.many (!b) (D \ e) sdiff_subset (by rw [card_sdiff_of_subset hs,hd,hc])
    exact ⟨i,fun x hx => mem_sdiff.mpr ⟨hs hx,fun hu => (mem_sdiff.mp (hsub (other i Q hQ hu))).2 hx⟩⟩
  · intro e he hn t ht
    rcases h.split b e t he ht with ⟨i,hi⟩|⟨i,hi⟩
    · exact False.elim (hn ⟨i,inside i e hi⟩)
    have := (mem_powersetCard.mp ht).2
    have := sizes i
    exact ⟨i,eq_of_subset_of_card_le (other i t hi) (by omega)⟩

lemma outside (h : Rule D v) {b : Bool} {U : Goods m} {i : Fin 5}
    (hu : v b i U) (hc : U.card = 3) (e : Goods m) (he : e ∈ Pairs D)
    (hn : ¬e ⊆ U) : ∃ j, v (!b) j e := by
  have hsmall : (U ∩ e).card < 2 := by
    by_contra! hbig
    rw [inter_comm] at hbig
    exact hn (includes hbig (mem_powersetCard.mp he).2)
  have := card_sdiff_add_card_inter U e
  obtain ⟨t,ht,ht'⟩ := exists_subset_card_eq (show 2 ≤ (U \ e).card by omega)
  have sub : t ⊆ U := Subset.trans ht sdiff_subset
  have hx : e ⊆ D \ t := by
    intro x hxe
    exact mem_sdiff.mpr ⟨(mem_powersetCard.mp he).1 hxe,fun hw => (mem_sdiff.mp (ht hw)).2 hxe⟩
  rcases h.split b t e (mem_powersetCard.mpr ⟨Subset.trans sub (h.size _ _ _ hu).1,ht'⟩)
      (mem_powersetCard.mpr ⟨hx,(mem_powersetCard.mp he).2⟩) with ⟨j,hj⟩|ok
  · have := h.anti b j t i U hj hu sub
    subst t;omega
  exact ok

lemma only (h : Rule D v) {b : Bool} {U W : Goods m} {i j : Fin 5}
    (hu : v b i U) (hc : U.card = 3) (hw : v (!b) j W) (hwc : W.card = 3) :
    W = U := by
  by_contra hne
  have hn : ¬W ⊆ U := fun hsub => hne (eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Goods m).card < W.card by rw [card_singleton];omega)
  have hxy : x ≠ y := Ne.symm (mem_singleton.not.mp hy')
  have he : ({x,y} : Goods m) ⊆ W := by intro z hz; simp at hz;rcases hz with rfl|rfl <;> assumption
  have hp : ({x,y} : Goods m).card = 2 := by simp [hxy]
  obtain ⟨k,hk⟩ := outside h hu hc {x,y}
    (mem_powersetCard.mpr ⟨Subset.trans he (h.size _ _ _ hw).1,hp⟩)
    (fun hs => hx' (hs (by simp)))
  have hh := h.anti _ _ _ _ _ hk hw he
  rw [hh] at hp
  omega

theorem missing (hd : D.card = 5) (h : Rule D v) : ∃ b i, ∀ P, ¬ v b i P := by
  classical
  by_contra! hf
  have ht (b : Bool) : ∃ i P, v b i P ∧ P.card = 3 := by
    by_contra! hno
    exact pure hd h hf b (fun i P hp => ((h.size b i P hp).2).resolve_right (hno i P hp))
  obtain ⟨i,U,hu,hc⟩ := ht true
  obtain ⟨j,W,hw,hwc⟩ := ht false
  have hwu := only h hu hc hw hwc
  let E := Pairs D \ Pairs U
  have sub : Pairs U ⊆ Pairs D := fun _ he =>
    mem_powersetCard.mpr ⟨Subset.trans (mem_powersetCard.mp he).1 (h.size _ _ _ hu).1,
      (mem_powersetCard.mp he).2⟩
  have hn : E.card = 7 := by
    unfold E
    rw [card_sdiff_of_subset sub,Pairs,Pairs,card_powersetCard,card_powersetCard,hd,hc]
    decide
  choose f hF using fun k => hf true k
  have cover : E ⊆ univ.image f := by
    intro e he
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have he2 := (mem_powersetCard.mp he).2
    have hns : ¬e ⊆ U := fun hsu => hn (mem_powersetCard.mpr ⟨hsu,he2⟩)
    obtain ⟨k,hk⟩ := outside h hu hc e he hns
    have hsub : e ⊆ f k := includes (h.cross false k e (f k) hk (hF k)) he2
    rcases (h.size true k _ (hF k)).2 with h2|h3
    · exact mem_image.mpr ⟨k,mem_univ _,(eq_of_subset_of_card_le hsub (by omega)).symm⟩
    have heq := only (b := false) h hw hwc (hF k) h3
    rw [heq,hwu] at hsub
    exact False.elim (hns hsub)
  have hle := (card_le_card cover).trans card_image_le
  rw [hn,card_univ,Fintype.card_fin] at hle
  omega
end LocalFive
end

-- Equivariant cochains on lists with no opposite labels of the same color.
section
namespace Signs
open Chains Finset
abbrev Hue := Bool × Fin 5
def flip (x : Hue) : Hue := (!x.1,x.2)
def safe (l : List Hue) := ∀ a ∈ l, ∀ b ∈ l, a.2 = b.2 → a.1 = b.1
def keys (l : List Hue) := (l.map Prod.snd).toFinset
noncomputable def pick (s : Finset (Fin 5)) : Fin 5 := if h : s.Nonempty then h.choose else 0
noncomputable def sign (l : List Hue) : Bool := decide ((true,pick (keys l)) ∈ l)

theorem rev (l : List Hue) (hn : l ≠ []) (h : safe l) :
    sign (l.map flip) = !(sign l) := by
  have he : keys (l.map flip) = keys l := by simp [keys,List.map_map,Function.comp_def,flip]
  have hne : (keys l).Nonempty := by cases l <;> simp_all [keys]
  have hp : pick (keys l) ∈ keys l := by simp only [pick,dite_eq_left hne]; exact hne.choose_spec
  obtain ⟨x,hx,hk⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  unfold sign
  rw [he,← hk]
  have E : (true,x.2) ∈ l.map flip ↔ (true,x.2) ∉ l := by
    constructor
    · intro hm ht
      obtain ⟨y,hy,hy'⟩ := List.mem_map.mp hm
      have h1 := congrArg Prod.snd hy'
      have h2 := congrArg Prod.fst hy'
      have h3 := h y hy (true,x.2) ht h1
      simp [flip,h3] at h2
    · intro hnot
      apply List.mem_map.mpr
      refine ⟨x,hx,?_⟩
      rcases x with ⟨b,i⟩
      cases b
      · rfl
      exact False.elim (hnot hx)
  simp [E]

noncomputable def flag : Nat → Co Hue
  | 0 => fun l => l.isEmpty
  | k+1 => fun l => sign l && d (flag k) l

theorem dual (k : Nat) (l : List Hue) (hl : l.length = k+1) (h : safe l) :
    xor (flag (k+1) l) (flag (k+1) (l.map flip)) = d (flag k) l := by
  have hi : d (flag k) (l.map flip) = d (flag k) l := by
    rw [← dmap]
    cases k with
    | zero =>
      apply dcongr
      intro u hu _
      simp [flag]
    | succ k =>
      have eq : d (fun u => flag (k+1) (u.map flip)) l =
          d (fun u => xor (flag (k+1) u) (d (flag k) u)) l := by
        apply dcongr
        intro u hu hs
        have hr := dual k u (by omega) (fun a ha b hb => h a (hs.subset ha) b (hs.subset hb))
        rw [← hr];simp
      rw [eq,dadd,dd];simp
  have hn : l ≠ [] := by intro e;subst l;simp at hl
  simp only [flag,rev l hn h,hi]
  cases sign l <;> simp

variable {α : Type}
def Symm (f : Co α) := ∀ l u, List.Perm l u → f l = f u
theorem dsymm (f : Co α) (h : Symm f) : Symm (d f) := by
  intro l u hp
  induction hp generalizing f with
  | nil => rfl
  | cons a hp ih =>
    rw [d,d,h _ _ hp]
    exact Cube.same rfl (ih _ (fun _ _ e => h _ _ (e.cons a)))
  | swap a b l =>
    rw [d,d,d,d]
    have he : pre a (pre b f) = pre b (pre a f) := by
      funext t; exact h _ _ (List.Perm.swap a b t)
    rw [he]
    simp only [pre,Bool.xor_left_comm,Bool.xor_comm,Bool.xor_assoc]
  | trans _ _ h1 h2 => exact (h1 f h).trans (h2 f h)

theorem sym (k : Nat) : Symm (flag k) := by
  induction k with
  | zero => intro l u h; have := h.length_eq; cases l <;> cases u <;> simp_all [flag]
  | succ k ih =>
    intro l u h
    have eq : keys l = keys u := by
      ext i
      simp only [keys,List.mem_toFinset]
      exact (h.map Prod.snd).mem_iff
    simp [flag,sign,eq,h.mem_iff,dsymm _ ih _ _ h]

def Deg (f : Co α) := ∀ l : List α, ¬l.Nodup → f l = false
theorem ddeg (f : Co α) (hs : Symm f) (hd : Deg f) : Deg (d f) := by
  classical
  intro l
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    intro hn
    by_cases ha : a ∈ l
    · have hp : (a::l).Perm (a::a::l.erase a) := (List.perm_cons_erase ha).cons _
      rw [dsymm f hs _ _ hp,d,d]
      have hz : d (pre a (pre a f)) (l.erase a) = false := by
        apply Eq.trans _ (dc0 (l.erase a))
        exact dcongr _ _ _ fun u _ _ => hd (a::a::u) (by simp)
      rw [hz];simp [pre]
    have hnl : ¬l.Nodup := fun hh => hn (List.nodup_cons.mpr ⟨ha,hh⟩)
    rw [d,hd l hnl,ih (pre a f) (fun _ _ e => hs _ _ (e.cons a))
      (fun u he => hd (a::u) (fun hh => he (List.nodup_cons.mp hh).2)) hnl];rfl

theorem deg (k : Nat) : Deg (flag k) := by
  induction k with
  | zero => intro l h;cases l <;> simp_all [flag]
  | succ k ih =>
    intro l h
    simp [flag,ddeg _ (sym k) ih l h]

theorem stop (l : List Hue) (hs : safe l) (hl : l.length = 6) : flag 6 l = false := by
  apply deg
  intro hn
  have ht := hn.map_on (f := Prod.snd) (fun a ha b hb he => Prod.ext (hs a ha b hb he) he)
  have hh := card_le_univ (l.map Prod.snd).toFinset
  rw [List.toFinset_card_of_nodup ht,List.length_map,hl,Fintype.card_fin] at hh
  omega
end Signs
end

-- Assembling the chain map, allowing the top level a larger target.
section
open Cube Chains
namespace Steps
inductive Facet : Face → Face → Prop where
 | top (l : Face) (s : Bool) : Facet (some s::l) (none::l)
 | tail {u l : Face} (s : Option Bool) : Facet u l → Facet (s::u) (s::l)
theorem size {u l : Face} (h : Facet u l) : u.length = l.length ∧ dim u+1 = dim l := by
  induction h with
  | top => exact ⟨rfl,rfl⟩
  | tail s _ ih => cases s <;> simp [dim,ih.1,← ih.2]

theorem drespect (f g : Form) (l : Face) (h : ∀ u, Facet u l → f u = g u) : delta f l = delta g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | some b => exact ih _ _ (fun u hu => h _ (.tail (some b) hu))
    | none =>
      rw [delta,delta]
      exact same (same (h _ (.top _ _)) (h _ (.top _ _))) (ih _ _ fun u hu => h _ (.tail none hu))

theorem da (f g : Form) (l : Face) :
    delta (fun l => xor (f l) (g l)) l = xor (delta f l) (delta g l) := by
  induction l generalizing f g with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | some b => exact ih (cut f (some b)) (cut g (some b))
    | none =>
      rw [delta,delta,delta,show cut (fun l => xor (f l) (g l)) none =
        (fun u => xor (cut f none u) (cut g none u)) from rfl,ih]
      simp only [Bool.xor_left_comm,Bool.xor_assoc,Bool.xor_comm]

theorem d2 (f : Form) (l : Face) : delta (delta f) l = false := by
  induction l generalizing f with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | some b => exact ih (cut f (some b))
    | none =>
      rw [delta,show cut (delta f) none = (fun l => xor (xor (cut f (some true) l)
        (cut f (some false) l)) (delta (cut f none) l)) from rfl,da,da,ih]
      change xor (xor (delta (cut f (some true)) l) (delta (cut f (some false)) l)) _ = _
      simp

theorem reflect (f : Form) (l : Face) : delta f (opp l) = delta (fun u => f (opp u)) l := by
  induction l generalizing f with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | some b => exact ih (cut f (some (!b)))
    | none =>
      rw [opp,delta,delta,ih]
      exact same (Bool.xor_comm _ _) rfl

theorem oo (l : Face) : opp (opp l) = l := by
  induction l with
  | nil => rfl
  | cons s l ih => cases s <;> simp [opp,ih]

theorem os (l : Face) : (opp l).length = l.length ∧ dim (opp l) = dim l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons s l ih => cases s <;> simp [opp,dim,ih.1,ih.2]

def side : Face → Bool
 | [] => true
 | none::l => side l
 | some b::_ => b
theorem toggle (l : Face) (h : dim l < l.length) : side (opp l) = !(side l) := by
  induction l with
  | nil => contradiction
  | cons s l ih =>
    cases s with
    | some b => rfl
    | none => exact ih (Nat.lt_of_succ_lt_succ h)

variable {α : Type} {n : Nat}
structure Model (α : Type) (n : Nat) where
  swap : α → α
  invol : ∀ a, swap (swap a) = a
  K : Face → Fam α
  base : Face → Fam α
  rev : ∀ l u, K l u → K (opp l) (u.map swap)
  sub : ∀ u l, Facet u l → dim l ≤ 5 → ∀ v, K u v → base l v
  void : ∀ l, base l []
  high : 5 < n
  fill : ∀ l, l.length = n → dim l ≤ 5 → ∀ E, Valid (base l) (dim l) E → cycle E → Fill (K l) (dim l) E

def bound (C : Face → Ch α) (l : Face) : Ch α := fun f => delta (fun u => C u f) l

def Level (M : Model α n) (k : Nat) (C : Face → Ch α) : Prop :=
  ∀ l : Face, l.length = n → dim l = k → Valid (M.K l) (k+1) (C l) ∧
    (∀ f, C (opp l) f = C l (fun u => f (u.map M.swap)))

def Initial (C : Face → Ch α) (n : Nat) : Prop :=
  ∀ l : Face, l.length = n → dim l = 0 → ∀ f, C l (d f) = f []

def Link (n k : Nat) (C D : Face → Ch α) : Prop :=
  ∀ l : Face, l.length = n → dim l = k+1 → ∀ f, D l (d f) = bound C l f

theorem generate (M : Model α n) (k : Nat) (hk : k ≤ 5) (E : Face → Ch α)
    (vs : ∀ l : Face, l.length = n → dim l = k → Valid (M.base l) k (E l) ∧ cycle (E l) ∧
       ∀ f, E (opp l) f = E l (fun u => f (u.map M.swap))) :
    ∃ D, Level M k D ∧ ∀ l : Face, l.length = n → dim l = k → ∀ f, D l (d f) = E l f := by
  classical
  have aux (l : Face) : ∃ c, l.length = n → dim l = k →
      Valid (M.K l) (k+1) c ∧ ∀ f, c (d f) = E l f := by
    by_cases h : l.length = n ∧ dim l = k
    · obtain ⟨v,z,_⟩ := vs l h.1 h.2
      have hf := M.fill l h.1 (by omega)
      rw [h.2] at hf
      obtain ⟨c,hc⟩ := hf _ v z
      exact ⟨c,fun _ _ => hc⟩
    exact ⟨fun _ => false,fun hn hd => False.elim (h ⟨hn,hd⟩)⟩
  let c := fun l => Classical.choose (aux l)
  have h (l) := Classical.choose_spec (aux l)
  let D : Face → Ch α := fun l f =>
    if side l then c l f else c (opp l) (fun u => f (u.map M.swap))
  have hm (l : List α) : (l.map M.swap).map M.swap = l := by
    simp [List.map_map,Function.comp_def,M.invol]
  have vv (l : Face) (hn : l.length = n) (hd : dim l = k) :
      Valid (M.K l) (k+1) (D l) ∧ ∀ f, D l (d f) = E l f := by
    obtain ⟨a,b⟩ := os l
    by_cases hh : side l = true
    · simpa [D,hh] using h l hn hd
    obtain ⟨v,z⟩ := h (opp l) (a.trans hn) (b.trans hd)
    simp only [D,ite_eq_right hh]
    refine ⟨⟨fun f g => v.add (fun u => f (u.map M.swap)) (fun u => g (u.map M.swap)),?_⟩,?_⟩
    · intro f g he
      apply v.congr
      intro u hu hs
      have ht := M.rev _ _ hs
      rw [oo] at ht
      exact he _ (by simp [hu]) ht
    · intro f
      change ∀ g, c (opp l) (d g) = E (opp l) g at z
      rw [← show d (fun u => f (u.map M.swap)) = _ from funext (dmap M.swap f),z,(vs l hn hd).2.2]
      simp only [hm]
  refine ⟨D,fun l hn hd => ⟨(vv l hn hd).1,?_⟩,fun l hn hd => (vv l hn hd).2⟩
  intro f
  have := M.high
  simp only [D,toggle l (by omega),oo,hm]
  cases side l <;> rfl

theorem next (M : Model α n) (k : Nat) (hk : k < 5) (C : Face → Ch α)
    (v : Level M k C) (z : ∀ l : Face, l.length = n → dim l = k+1 → cycle (bound C l)) :
    ∃ D, Level M (k+1) D ∧ Link n k C D := by
  apply generate M (k+1) hk (bound C)
  intro l hn hd
  refine ⟨⟨?_,?_⟩,z l hn hd,?_⟩
  · intro f g
    unfold bound
    rw [← da]
    exact drespect _ _ _ fun u hu =>
      (v u ((size hu).1.trans hn) (by have := (size hu).2;omega)).1.add f g
  · intro f g he
    exact drespect _ _ _ fun u hu =>
      (v u ((size hu).1.trans hn) (by have := (size hu).2;omega)).1.congr f g
        fun a ha hs => he a ha (M.sub u l hu (by omega) a hs)
  · intro f
    unfold bound
    rw [reflect]
    exact drespect _ _ _ fun u hu =>
      (v u ((size hu).1.trans hn) (by have := (size hu).2;omega)).2 f

theorem stages (M : Model α n) (r : Nat) (hr : r ≤ 5) :
    ∃ c : Nat → Face → Ch α, Initial (c 0) n ∧ (∀ j ≤ r, Level M j (c j)) ∧
      (∀ j < r, Link n j (c j) (c (j+1))) := by
  induction r with
  | zero =>
    obtain ⟨C,v,h⟩ := generate M 0 (by decide) (fun _ f => f [])
      (fun l _ _ => ⟨⟨fun _ _ => rfl,fun _ _ e => e [] rfl (M.void l)⟩,fun _ => rfl,fun _ => rfl⟩)
    exact ⟨fun _ => C,h,fun j hj => by { have e : j = 0 := (by omega); subst j; exact v },fun j hj => by omega⟩
  | succ r ih =>
    obtain ⟨c,h0,v,h⟩ := ih (by omega)
    have hz (l : Face) (hn : l.length = n) (hd : dim l = r+1) : cycle (bound (c r) l) := by
      intro f
      cases r with
      | zero =>
        have hh (b : Bool) (u : Face) : delta (fun _ => b) u = false := by
          induction u with
          | nil => rfl
          | cons s u ih =>
            cases s with
            | some => exact ih
            | none => rw [delta];change xor (xor b b) (delta (fun _ => b) u) = _;rw [ih];simp
        exact (drespect _ (fun _ => f []) l (fun u hu =>
          h0 u ((size hu).1.trans hn) (by have := (size hu).2;omega) f)).trans (hh _ l)
      | succ r =>
        exact (drespect _ (delta (fun u => c r u f)) l (fun u hu =>
          h r (by omega) u ((size hu).1.trans hn) (by have := (size hu).2;omega) f)).trans (d2 _ l)
    obtain ⟨D,vd,hd⟩ := next M r hr (c r) (v r (Nat.le_refl _)) hz
    refine ⟨fun j => if j = r+1 then D else c j,?_,?_,?_⟩
    · simpa
    · intro j hj
      by_cases e : j = r+1
      · subst j;simpa
      simpa [e] using v j (by omega)
    · intro j hj
      by_cases e : j = r
      · subst j;simpa
      simpa [show j ≠ r+1 by omega,e] using h j (by omega)
end Steps
end

-- Pulling back the signed cochains contradicts cubical parity.
section
namespace Steps
open Cube Chains Signs
variable {α : Type} {n : Nat}
theorem transfer (c : α → Hue) (f : Co Hue) (u : List α) :
    d (fun t => f (t.map c)) u = d f (u.map c) := by
  induction u generalizing f with
  | nil => rfl
  | cons a t ih =>
    rw [d,List.map_cons,d]
    exact same rfl (ih (pre (c a) f))

theorem impossible (M : Model α n) (c : α → Hue)
    (hc : ∀ a, c (M.swap a) = flip (c a))
    (hs : ∀ l u, M.K l u → safe (u.map c)) : False := by
  obtain ⟨C,h0,hv,hh⟩ := stages M 5 (by decide)
  let a := fun k (t : List α) => flag k (t.map c)
  have hmain (k : Nat) (hk : k ≤ 5) (l : Face) (hn : l.length = n) (hd : dim l = k) :
      xor (C k l (a (k+1))) (C k (opp l) (a (k+1))) = C k l (d (a k)) := by
    obtain ⟨v,h⟩ := hv k hk l hn hd
    rw [h,← v.add]
    apply v.congr
    intro u hu hK
    unfold a
    have he : (u.map M.swap).map c = (u.map c).map flip := by
      simp only [List.map_map,Function.comp_def,hc]
    rw [he,transfer]
    exact dual k _ (by simp [hu]) (hs l u hK)
  apply obstruction n (fun k l => C k l (a (k+1)))
  · intro l hn hd
    exact (hmain 0 (by decide) l hn hd).trans (h0 l hn hd (a 0))
  · intro k hk l hn hd
    exact (hh k hk l hn hd (a (k+1))).symm.trans (hmain (k+1) hk l hn hd).symm
  · intro l hn hd
    have v := (hv 5 (by decide) l hn hd).1
    exact (v.congr (a 6) _ fun u hu hK => stop _ (hs l u hK) (by simp [hu])).trans v.zero
end Steps
end

-- Faces, fixed and free goods, and the two support conditions.
section
open Cube Chains Signs Steps Finset FiveClasses LocalFive
namespace Boxes
variable {m : Nat} {H : Pat m} {l : Face}

def atN : Face → Nat → Option Bool
  | [],_ => none
  | x::t,i => if i = t.length then x else atN t i

lemma reverse (l : Face) (i : Nat) : atN (opp l) i = (atN l i).map Bool.not := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x <;> simp only [opp,atN,(os l).1,ih] <;> split <;> rfl
lemma extend {u l : Face} (h : Facet u l) (i : Nat) :
    atN l i = none ∨ atN u i = atN l i := by
  induction h with
  | top l s => simp only [atN];split <;> simp
  | @tail u l s h ih =>
    simp only [atN,(size h).1]
    split
    · exact Or.inr rfl
    exact ih

def stars : Face → Finset Nat
 | [] => ∅
 | none::t => insert t.length (stars t)
 | some _::t => stars t
lemma stars_le (l : Face) : (stars l).card ≤ dim l := by
  induction l with
  | nil => simp [stars]
  | cons x l ih =>
    cases x with
    | some => exact ih
    | none => exact (card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
lemma stars_mem (l : Face) (i : Nat) (h : i < l.length) (e : atN l i = none) : i ∈ stars l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [atN] at e
    simp only [List.length_cons] at h
    split at e
    · subst x
      simp [stars, *]
    have hh := ih (by omega) e
    cases x <;> simp [stars,hh]

def free (m : Nat) (l : Face) : Goods m := univ.filter fun x => atN l x.val = none
def core (m : Nat) (l : Face) (b : Bool) : Goods m := univ.filter fun x => atN l x.val = some b
lemma freedom (m : Nat) (l : Face) (hl : m ≤ l.length) : (free m l).card ≤ dim l := by
  apply le_trans _ (stars_le l)
  exact card_le_card_of_injOn Fin.val (fun x hx => stars_mem l _ (by omega) (mem_filter.mp hx).2)
    (fun _ _ _ _ e => Fin.ext e)

abbrev Vertex (m : Nat) := Hue × Goods m
def turn (x : Vertex m) : Vertex m := (flip x.1,x.2)
def fits (H : Pat m) (l : Face) (x : Vertex m) :=
  H x.1.1 x.1.2 x.2 ∧ ∀ i ∈ x.2, atN l i.val = none ∨ atN l i.val = some x.1.1
def allowed (u : List (Vertex m)) :=
  ∀ x ∈ u, ∀ y ∈ u, x.1.1 ≠ y.1.1 → (x.2 ∩ y.2).card ≤ 1
def carrier (H : Pat m) (l : Face) (u : List (Vertex m)) :=
  (∀ x ∈ u, fits H l x) ∧ allowed u
def finalK (H : Pat m) (l : Face) (u : List (Vertex m)) :=
  safe (u.map Prod.fst) ∧ (dim l < 5 → carrier H l u)

def paint (G : Fin 5 → Goods m → Prop) : Pat m := fun _ => G
def Strong (H : Pat m) :=
  ∀ b i S T, H b i S → H (!b) i T → 2 ≤ (S ∩ T).card

lemma secure (hi : Strong H) (u : List (Vertex m)) (h : carrier H l u) : safe (u.map Prod.fst) := by
  intro a ha b hb eq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  by_contra hn
  have he : y.1.1 = !x.1.1 := by cases h1 : x.1.1 <;> cases h2 : y.1.1 <;> simp_all
  have hh := (h.1 y hy).1
  rw [he,← eq] at hh
  have := hi _ _ _ _ (h.1 x hx).1 hh
  have := h.2 x hx y hy hn
  omega

lemma opposite (G : Fin 5 → Goods m → Prop) (l : Face) (u : List (Vertex m))
    (h : finalK (paint G) l u) : finalK (paint G) (opp l) (u.map turn) := by
  constructor
  · intro a ha b hb eq
    simp only [List.mem_map] at ha hb
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := ha
    obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hb
    exact congrArg Bool.not (h.1 x.1 (List.mem_map.mpr ⟨_,hx,rfl⟩)
      y.1 (List.mem_map.mpr ⟨_,hy,rfl⟩) eq)
  intro hd
  rw [(os l).2] at hd
  obtain ⟨hm,hk⟩ := h.2 hd
  constructor
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    refine ⟨(hm x hx).1,fun i hix => ?_⟩
    rw [reverse]
    rcases (hm x hx).2 i hix with he|he
    · rw [he];exact Or.inl rfl
    rw [he];exact Or.inr rfl
  intro x hx y hy hh
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  exact hk a ha b hb (fun e => hh (congrArg Bool.not e))

lemma larger (H : Pat m) (u l : Face) (hf : Facet u l) (hd : dim l ≤ 5) (t : List (Vertex m))
    (h : finalK H u t) : carrier H l t := by
  obtain ⟨hm,hk⟩ := h.2 (by have := (size hf).2;omega)
  refine ⟨fun x hx => ⟨(hm x hx).1,fun i hi => ?_⟩,hk⟩
  rcases extend hf i.val with e|e
  · exact Or.inl e
  rw [← e]
  exact (hm x hx).2 _ hi

lemma geometry {x y : Vertex m} (hx : fits H l x) (hy : fits H l y) (hn : x.1.1 ≠ y.1.1) :
    x.2 ∩ y.2 ⊆ free m l := by
  intro i hi
  obtain ⟨a,b⟩ := mem_inter.mp hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases hx.2 i a with h|h
  · exact h
  rcases hy.2 i b with g|g
  · exact g
  exact False.elim (hn (Option.some.inj (h.symm.trans g)))
end Boxes
end

-- Availability and inclusion-minimal patterns of free goods.
section
open Cube Chains Signs Steps Finset FiveClasses LocalFive
namespace Boxes
variable {m : Nat} {H : Pat m} {l : Face}

def hard (H : Pat m) (l : Face) := ∀ b i P, P ⊆ free m l → H b i (core m l b ∪ P) → 2 ≤ P.card
def covered (H : Pat m) (l : Face) := ∀ b (X Y : Goods m), X ⊆ free m l → Y ⊆ free m l →
  Disjoint X Y → (free m l \ (X ∪ Y)).card ≤ 1 →
  (∃ i, H b i (core m l b ∪ X)) ∨ (∃ i, H (!b) i (core m l (!b) ∪ Y))

def avail (H : Pat m) (l : Face) (b : Bool) (P : Goods m) := ∃ i, H b i (core m l b ∪ P)
def mini (H : Pat m) (l : Face) : Pat m := fun b i P =>
  P ⊆ free m l ∧ H b i (core m l b ∪ P) ∧
  ∀ Q ⊆ P, avail H l b Q → P ⊆ Q

lemma cover (G : Fin 5 → Goods m → Prop) (hh : ∀ X Y : Goods m,
    Disjoint X Y → (univ \ (X ∪ Y)).card ≤ 1 → (∃ i, G i X) ∨ (∃ i, G i Y)) :
    covered (paint G) l := by
  intro b X Y hx hy hd hc
  apply hh
  · apply disjoint_left.mpr
    intro i hi hj
    have h1 : i ∈ X → atN l i.val = none := fun h => (mem_filter.mp (hx h)).2
    have h2 : i ∈ Y → atN l i.val = none := fun h => (mem_filter.mp (hy h)).2
    simp only [mem_union,core,mem_filter] at hi hj
    have hdi : i ∈ X → i ∉ Y := fun x => disjoint_left.mp hd x
    cases b <;> grind
  · refine le_trans (card_le_card ?_) hc
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    simp only [core,mem_union,mem_filter,mem_univ,true_and] at hn
    simp only [mem_sdiff,free,mem_filter,mem_univ,true_and,mem_union]
    cases he : atN l i.val with
    | none => grind
    | some c => cases b <;> cases c <;> grind

lemma force (hh : hard H l) (hc : covered H l) (b : Bool) (P : Goods m)
    (hs : P ⊆ free m l) (hk : (free m l).card ≤ P.card + 2) : avail H l b P := by
  let W := free m l \ P
  have hw : W.card ≤ 2 := by unfold W;rw [card_sdiff_of_subset hs];omega
  obtain ⟨Y,hy,hyc⟩ := exists_subset_card_eq (show W.card-1 ≤ W.card by omega)
  have hd : Disjoint P Y := disjoint_left.mpr fun x hp h => (mem_sdiff.mp (hy h)).2 hp
  have hg : (free m l \ (P ∪ Y)).card ≤ 1 := by
    have he : free m l \ (P ∪ Y) = W \ Y := by
      ext x;simp [W];tauto
    rw [he,card_sdiff_of_subset hy];omega
  rcases hc b P Y hs (Subset.trans hy sdiff_subset) hd hg with h|⟨i,hi⟩
  · exact h
  have := hh (!b) i Y (Subset.trans hy sdiff_subset) hi
  omega

lemma atLeast (hh : hard H l) (hc : covered H l) : 4 ≤ (free m l).card := by
  by_contra! h
  obtain ⟨P,hs,he⟩ := exists_subset_card_eq (show (free m l).card - 2 ≤ (free m l).card by omega)
  obtain ⟨i,hi⟩ := force hh hc true P hs (by omega)
  have := hh true i P hs hi
  omega

lemma minimize {b : Bool} {P : Goods m} (hs : P ⊆ free m l) (ha : avail H l b P) :
    ∃ i Q, mini H l b i Q ∧ Q ⊆ P := by
  classical
  let T := P.powerset.filter (avail H l b)
  have hn : T.Nonempty := ⟨P,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ha⟩⟩
  obtain ⟨Q,hq,hmin⟩ := exists_min_image T Finset.card hn
  obtain ⟨hu,i,hi⟩ := mem_filter.mp hq
  have hsub := mem_powerset.mp hu
  refine ⟨i,Q,⟨Subset.trans hsub hs,hi,?_⟩,hsub⟩
  intro X hx he
  have hle := hmin X (mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans hx hsub),he⟩)
  exact (eq_of_subset_of_card_le hx hle).symm.subset

lemma pair_mini (hh : hard H l) {b i P} (hs : P ⊆ free m l) (he : P.card = 2)
    (h : H b i (core m l b ∪ P)) : mini H l b i P := by
  refine ⟨hs,h,?_⟩
  rintro Q hq ⟨j,hj⟩
  have := hh b j Q (Subset.trans hq hs) hj
  exact (eq_of_subset_of_card_le hq (by omega)).symm.subset

lemma meet (b : Bool) (P Q : Goods m) (hp : P ⊆ free m l) (hq : Q ⊆ free m l) :
    (core m l b ∪ P) ∩ (core m l (!b) ∪ Q) ⊆ P ∩ Q := by
  intro x hx
  have h1 : x ∈ P → atN l x.val = none := fun h => (mem_filter.mp (hp h)).2
  have h2 : x ∈ Q → atN l x.val = none := fun h => (mem_filter.mp (hq h)).2
  simp only [mem_inter,mem_union,core,mem_filter] at hx ⊢
  cases b <;> grind

lemma local_rule (hd : (free m l).card = 5) (hh : hard H l) (hc : covered H l) (hi : Strong H) :
    Rule (free m l) (mini H l) := by
  constructor
  · intro b i P hp
    have := hh b i P hp.1 hp.2.1
    refine ⟨hp.1,?_⟩
    by_cases h : 3 ≤ P.card
    · obtain ⟨Q,q,hq⟩ := exists_subset_card_eq h
      have ha := force hh hc b Q (Subset.trans q hp.1) (by omega)
      have := card_le_card (hp.2.2 Q q ha)
      omega
    omega
  · intro b i P j Q hp hq hs
    exact Subset.antisymm hs (hq.2.2 P hs ⟨i,hp.2.1⟩)
  · intro b i P Q hp hq
    exact (hi b i _ _ hp.2.1 hq.2.1).trans (card_le_card (meet b P Q hp.1 hq.1))
  · intro b P hs he
    exact minimize hs (force hh hc b P hs (by omega))
  · intro b P Q hp hq
    obtain ⟨p,x⟩ := mem_powersetCard.mp hp
    obtain ⟨q,y⟩ := mem_powersetCard.mp hq
    have s := Subset.trans q (show free m l \ P ⊆ free m l from sdiff_subset)
    have d : Disjoint P Q := disjoint_left.mpr fun i h h' => (mem_sdiff.mp (q h')).2 h
    have u : P ∪ Q ⊆ free m l := union_subset p s
    have e : (free m l \ (P ∪ Q)).card ≤ 1 := by
      rw [card_sdiff_of_subset u,card_union_of_disjoint d];omega
    rcases hc b P Q p s d e with ⟨i,hi'⟩|⟨i,hi'⟩
    · exact Or.inl ⟨i,pair_mini hh p x hi'⟩
    exact Or.inr ⟨i,pair_mini hh s y hi'⟩
end Boxes
end

-- Projection onto minimal patterns preserves all mixed simplices.
section
open Cube Chains Signs Steps Finset FiveClasses LocalFive
namespace Boxes
variable {m : Nat} {H : Pat m} {l : Face}

def tiny (H : Pat m) (l : Face) (x : Vertex m) :=
  ∃ P, mini H l x.1.1 x.1.2 P ∧ x.2 = core m l x.1.1 ∪ P

def reduced (H : Pat m) (l : Face) (u : List (Vertex m)) :=
  (∀ x ∈ u, tiny H l x) ∧ allowed u

def part (l : Face) (x : Vertex m) := x.2 ∩ free m l

lemma standard (b : Bool) (P : Goods m) (hs : P ⊆ free m l) :
    (core m l b ∪ P) ∩ free m l = P := by
  ext x
  simp only [mem_inter,mem_union,core,free,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨ha|ha,hx⟩
    · rw [ha] at hx;contradiction
    exact ha
  exact fun h => ⟨Or.inr h,(mem_filter.mp (hs h)).2⟩

lemma regular {x : Vertex m} (ht : tiny H l x) :
    mini H l x.1.1 x.1.2 (part l x) ∧ x.2 = core m l x.1.1 ∪ part l x := by
  obtain ⟨P,hp,he⟩ := ht
  have eq : part l x = P := by unfold part;rw [he,standard _ _ hp.1]
  rw [eq]
  exact ⟨hp,he⟩

lemma proper {b : Bool} {i : Fin 5} {P : Goods m} (hp : P ⊆ free m l)
    (ha : H b i (core m l b ∪ P)) : fits H l ((b,i),core m l b ∪ P) := by
  refine ⟨ha,fun x hx => ?_⟩
  rcases mem_union.mp hx with h|h
  · exact Or.inr (mem_filter.mp h).2
  exact Or.inl (mem_filter.mp (hp h)).2

lemma tinysub {x : Vertex m} (ht : tiny H l x) : fits H l x := by
  obtain ⟨P,hp,he⟩ := ht
  exact ⟨he.symm ▸ hp.2.1,fun i hi => by
    rw [he] at hi
    exact (proper hp.1 hp.2.1).2 i hi⟩

lemma restricts (H : Pat m) (l : Face) (u : List (Vertex m)) (h : reduced H l u) : carrier H l u :=
  ⟨fun _ hx => tinysub (h.1 _ hx),h.2⟩

lemma shrink (G : Fin 5 → Goods m → Prop) (hg : Upward G) (l : Face) :
    ∃ r : Vertex m → Vertex m, ∀ x, fits (paint G) l x →
      tiny (paint G) l (r x) ∧ (r x).1.1 = x.1.1 ∧ part l (r x) ⊆ part l x := by
  classical
  have h (x : Vertex m) : ∃ y : Vertex m, fits (paint G) l x →
      tiny (paint G) l y ∧ y.1.1 = x.1.1 ∧ part l y ⊆ part l x := by
    by_cases hx : fits (paint G) l x
    · have hs : x.2 ⊆ core m l x.1.1 ∪ part l x := by
        intro i hi
        rcases hx.2 i hi with he|he
        · exact mem_union_right _ (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he⟩)
      have ha : avail (paint G) l x.1.1 (part l x) := ⟨x.1.2,hg _ _ _ hs hx.1⟩
      obtain ⟨j,P,hp,he⟩ := minimize (show part l x ⊆ free m l from inter_subset_right) ha
      refine ⟨((x.1.1,j),core m l x.1.1 ∪ P),fun _ => ⟨⟨P,hp,rfl⟩,rfl,?_⟩⟩
      change (core m l x.1.1 ∪ P) ∩ free m l ⊆ _
      rw [standard _ _ hp.1]
      exact he
    exact ⟨x,fun hc => False.elim (hx hc)⟩
  exact ⟨fun x => Classical.choose (h x),fun x => Classical.choose_spec (h x)⟩

lemma compress (r : Vertex m → Vertex m)
    (hr : ∀ x, fits H l x → tiny H l (r x) ∧ (r x).1.1 = x.1.1 ∧ part l (r x) ⊆ part l x)
    (u : List (Vertex m)) (hu : carrier H l u) (v : List (Vertex m))
    (hv : ∀ a ∈ v, a ∈ u ∨ a ∈ u.map r) : carrier H l v := by
  have rep (x) (hx : x ∈ v) : fits H l x ∧ ∃ a ∈ u, x.1.1 = a.1.1 ∧ part l x ⊆ part l a := by
    rcases hv x hx with ha|ha
    · exact ⟨hu.1 x ha,x,ha,rfl,Subset.refl _⟩
    obtain ⟨a,hb,rfl⟩ := List.mem_map.mp ha
    have := hr a (hu.1 a hb)
    exact ⟨tinysub this.1,a,hb,this.2⟩
  have hh : carrier H l v := by
    refine ⟨fun x hx => (rep x hx).1,?_⟩
    intro x hx y hy ne
    obtain ⟨fx,a,ha,ex,sx⟩ := rep x hx
    obtain ⟨fy,b,hb,ey,sy⟩ := rep y hy
    have hg := geometry fx fy ne
    rw [ex,ey] at ne
    apply le_trans _ (hu.2 a ha b hb ne)
    apply card_le_card
    intro i h
    have hi' := hg h
    obtain ⟨ix,iy⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨(mem_inter.mp (sx (mem_inter.mpr ⟨ix,hi'⟩))).1,
      (mem_inter.mp (sy (mem_inter.mpr ⟨iy,hi'⟩))).1⟩
  exact hh
end Boxes
end

-- On four free goods the six pairs supply six axes.
section
open Cube Chains Signs Steps Finset FiveClasses LocalFive
namespace Boxes
variable {m : Nat} {H : Pat m} {l : Face}


lemma guard {a : Vertex m} {u : List (Vertex m)} (hu : allowed u)
    (h : ∀ y ∈ u, a.1.1 ≠ y.1.1 → (a.2 ∩ y.2).card ≤ 1) : allowed (a::u) := by
  intro x hx y hy ne
  rcases List.mem_cons.mp hx with rfl|hxu <;> rcases List.mem_cons.mp hy with rfl|hyu
  · exact False.elim (ne rfl)
  · exact h _ hyu ne
  · rw [inter_comm];exact h _ hxu (Ne.symm ne)
  exact hu _ hxu _ hyu ne

lemma overlap {x y : Vertex m} (hx : fits H l x) (hy : fits H l y) (hn : x.1.1 ≠ y.1.1) :
    x.2 ∩ y.2 ⊆ part l x := subset_inter inter_subset_left (geometry hx hy hn)

lemma four {k : Nat} {E : Ch (Vertex m)} (hd : (free m l).card = 4)
    (hh : hard H l) (hc : covered H l) (hk : k ≤ 5)
    (h : Valid (reduced H l) k E) (z : cycle E) : Fill (reduced H l) k E := by
  have sz (x : Vertex m) (hx : tiny H l x) : (part l x).card = 2 := by
    have hv := (regular hx).1
    have hlo := hh _ _ _ hv.1 hv.2.1
    obtain ⟨P,hp,he⟩ := exists_subset_card_eq hlo
    have := card_le_card (hv.2.2 P hp (force hh hc _ P (Subset.trans hp hv.1) (by omega)))
    omega
  let ps := (Pairs (free m l)).toList.map (fun P => fun x : Vertex m => part l x = P)
  refine axes h z ?_ ps ?_ ?_ ?_
  · exact fun u hu v hs => ⟨fun x hx => hu.1 x (hs hx),
      fun x hx y hy => hu.2 x (hs hx) y (hs hy)⟩
  · intro p hmem
    obtain ⟨P,hp,rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hs,he⟩ := mem_powersetCard.mp (mem_toList.mp hp)
    obtain ⟨i,hi⟩ := force hh hc true P hs (by omega)
    let a : Vertex m := ((true,i),core m l true ∪ P)
    have ha : tiny H l a := ⟨P,pair_mini hh hs he hi,rfl⟩
    have eq : part l a = P := standard _ _ hs
    refine ⟨a,eq,fun u hu hn => ⟨?_,guard hu.2 ?_⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ha
      exact hu.1 x hx
    · intro y hy ne
      have fy := hu.1 y hy
      by_contra! hb
      have ex := eq_of_subset_of_card_le (overlap (tinysub ha) (tinysub fy) ne)
        (by rw [eq,he];omega)
      have ey := eq_of_subset_of_card_le (overlap (tinysub fy) (tinysub ha) ne.symm)
        (by rw [sz y fy,inter_comm];omega)
      rw [inter_comm] at ey
      exact hn ⟨y,hy,ey.symm.trans (ex.trans eq),fun e => ne (congrArg (fun t : Vertex m => t.1.1) e.symm)⟩
  · apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun hne x hx hy => hne (hx.symm.trans hy)) (Pairs (free m l)).nodup_toList
  · simp only [ps,List.length_map,length_toList,Pairs,card_powersetCard,hd]
    exact Nat.lt_of_le_of_lt hk (by decide)
end Boxes
end

-- Top-dimensional filling, the deletion theorem, and the original target.
section
open Cube Chains Signs Steps Finset FiveClasses LocalFive
namespace Boxes
variable {m : Nat} {H : Pat m} {l : Face}


lemma liftK (hi : Strong H) (u : List (Vertex m)) (hu : carrier H l u) :
    finalK H l u := ⟨secure hi _ hu,fun _ => hu⟩

lemma topFace {E : Ch (Vertex m)} (hd : (free m l).card = 5) (hk : dim l = 5)
    (hh : hard H l) (hc : covered H l) (hi : Strong H)
    (h : Valid (reduced H l) (dim l) E) (z : cycle E) : Fill (finalK H l) (dim l) E := by
  obtain ⟨b,i,hn⟩ := missing hd (local_rule hd hh hc hi)
  let a : Vertex m := ((!b,i),∅)
  apply cone h z a
  intro u hu
  have hs := secure hi _ (restricts _ _ _ hu)
  have hv (x : Hue) (hx : x ∈ u.map Prod.fst) (he : x.2 = i) : x.1 = !b := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have ht := (regular (hu.1 y hy)).1
    rw [he] at ht
    have hne : y.1.1 ≠ b := by
      intro eq
      rw [eq] at ht
      exact hn _ ht
    cases b <;> cases he' : y.1.1 <;> simp_all
  refine ⟨?_,fun hlt => False.elim (by omega)⟩
  intro x hx y hy he
  rw [List.map_cons] at hx hy
  rcases List.mem_cons.mp hx with rfl|hxu <;> rcases List.mem_cons.mp hy with rfl|hyu
  · rfl
  · exact (hv _ hyu he.symm).symm
  · exact hv _ hxu he
  exact hs _ hxu _ hyu he

lemma extendCycle (G : Fin 5 → Goods m → Prop) (hg : Upward G)
    (hi : Strong (paint G)) (hc : covered (paint G) l)
    (hl : l.length = m + 6) (hk : dim l ≤ 5) (E : Ch (Vertex m))
    (h : Valid (carrier (paint G) l) (dim l) E) (z : cycle E) :
    Fill (finalK (paint G) l) (dim l) E := by
  by_cases hh : hard (paint G) l
  · obtain ⟨r,hr⟩ := shrink G hg l
    refine project (J := reduced (paint G) l) h z r ?_
      (fun u hu v hv => liftK hi _ (compress r hr u hu v hv)) ?_
    · intro u hu
      refine ⟨?_,(compress r hr u hu (u.map r) (fun _ ha => Or.inr ha)).2⟩
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact (hr y (hu.1 y hy)).1
    intro F v c
    have := atLeast hh hc
    have := freedom m l (by omega)
    by_cases hd : (free m l).card = 4
    · obtain ⟨C,vC,hC⟩ := four hd hh hc hk v c
      exact ⟨C,vC.sub (fun u hu => liftK hi _ (restricts _ _ _ hu)),hC⟩
    exact topFace (by omega) (by omega) hh hc hi v c
  unfold hard at hh
  push Not at hh
  obtain ⟨b,i,P,hp,ha,hs⟩ := hh
  let a : Vertex m := ((b,i),core m l b ∪ P)
  have fa : fits (paint G) l a := proper hp ha
  apply cone h z a
  intro u hu
  apply liftK hi
  refine ⟨?_,guard hu.2 ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hy
    · exact fa
    exact hu.1 x hy
  · intro y hy ne
    have eq : part l a = P := standard _ _ hp
    exact (card_le_card (overlap fa (hu.1 _ hy) ne)).trans (by rw [eq];omega)

theorem deletion : FiveClasses.Deletion := by
  classical
  intro m G hg hi
  by_contra hn
  have hc : ∀ X Y : Goods m, Disjoint X Y → (univ \ (X ∪ Y)).card ≤ 1 →
      (∃ i, G i X) ∨ (∃ i, G i Y) := by
    intro X Y hd he
    by_contra! ha
    exact hn ⟨X,Y,hd,he,ha⟩
  have hs : Strong (paint G) := fun _ => hi
  let M : Model (Vertex m) (m+6) := {
    swap := turn
    invol := fun x => by simp [turn,Signs.flip]
    K := finalK (paint G)
    base := carrier (paint G)
    rev := opposite G
    sub := larger (paint G)
    void := fun _ => by simp [carrier,allowed]
    high := by omega
    fill := fun _ => extendCycle G hg hs (cover G hc)
  }
  exact Steps.impossible M Prod.fst (fun _ => rfl) (fun _ _ h => h.1)
end Boxes

theorem BR.solution : BoundlessResearch.Round50.GroupFiveOne.MonotoneEF1Exists := by
  exact FiveClasses.reduction Boxes.deletion
end
