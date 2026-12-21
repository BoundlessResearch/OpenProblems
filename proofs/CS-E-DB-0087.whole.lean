import Boundless.Problems.Curated.FdIndependenceImplication
import Mathlib.Order.Filter.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.LinearAlgebra.Finsupp.LSum
namespace Three
open Filter Nat List.Vector
abbrev M := ℕ → ℕ
def good (L : List (M × M)) (r : M → M) :=
  r id = id ∧ ∀ p ∈ L, r (p.1 ∘ p.2) = r p.1 ∘ r p.2
def ev : Filter (M → M) where
  sets := {s | ∃ L, ∀ r, good L r → r ∈ s}
  univ_sets := ⟨[], fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨l,h⟩ hs
    exact ⟨l,fun r hr => hs (h r hr)⟩
  inter_sets := by
    rintro _ _ ⟨l,h⟩ ⟨m,g⟩
    exact ⟨l++m,fun r hr => ⟨h r ⟨hr.1, fun p hp => hr.2 p (List.mem_append_left _ hp)⟩,
      g r ⟨hr.1, fun p hp => hr.2 p (List.mem_append_right _ hp)⟩⟩⟩
theorem ident : ∀ᶠ r in ev, r id = id := ⟨[],fun _ h => h.1⟩
theorem actual {p : (M → M) → Prop} (h : ∀ᶠ r in ev, p r) : p id := by
  obtain ⟨_,h⟩ := h
  exact h id ⟨rfl,fun _ _ => rfl⟩
theorem cp (f g : M) : ∀ᶠ r in ev, ∀ x, r (f ∘ g) x = r f (r g x) :=
  ⟨[(f,g)],fun _ h => congrFun (h.2 (f,g) (by simp))⟩
theorem eq2 (a b c d : M) (h : ∀ x, a (b x) = c (d x)) :
    ∀ᶠ r in ev, ∀ x, r a (r b x) = r c (r d x) := by
  have he : a ∘ b = c ∘ d := funext h
  filter_upwards [cp a b, cp c d] with r p q x
  rw [← p, ← q, he]
def Z : M := pair 0
def S (x : ℕ) := pair ((unpair x).1+1) (unpair x).2
def D (x : ℕ) := (unpair x).2
def L (f : M) (x : ℕ) := pair (unpair x).1 (f (D x))
def W (x : ℕ) := pair (unpair (D x)).1 (pair (unpair x).1 (D (D x)))
def U (x : ℕ) := pair (unpair x).1 x
def push (r : M → M) : ℕ → M
 | 0 => r Z
 | n+1 => r S ∘ push r n
def stk (r : M → M) (v : List ℕ) (x : ℕ) := v.foldr (push r) x
theorem lifting (f : M) : ∀ᶠ r in ev, ∀ n x, r (L f) (push r n x) = push r n (r f x) := by
  filter_upwards [eq2 (L f) Z Z f (by simp [L,D,Z]),eq2 (L f) S S (L f)
    (by simp [L,D,S])] with r h g n x
  induction n with
  | zero => exact h x
  | succ n ih => simp only [push, Function.comp_apply,g,ih]
theorem dropping : ∀ᶠ r in ev, ∀ n x, r D (push r n x) = x := by
  have e : D ∘ Z = id := by funext x; simp [D,Z]
  have a : D ∘ S = D := by funext x; simp [S,D]
  filter_upwards [cp D Z, cp D S,ident] with r h g hi n x
  rw [e,hi] at h
  rw [a] at g
  induction n with
  | zero => exact (h x).symm
  | succ n ih => exact (g _).symm.trans ih
theorem swapping : ∀ᶠ r in ev, ∀ n m x,
    r W (push r n (push r m x)) = push r m (push r n x) := by
  have e : W ∘ Z = L Z := by funext x; simp [W,L,D,Z]
  filter_upwards [cp W Z,lifting Z,lifting S,eq2 W S (L S) W
    (by simp [L,D,S,W])] with r h l t a n m x
  rw [e] at h
  induction n with
  | zero => exact (h _).symm.trans (l m x)
  | succ n ih => simp only [push, Function.comp_apply,a,ih,t]
theorem copying : ∀ᶠ r in ev, ∀ n x,
    r U (push r n x) = push r n (push r n x) := by
  have e : U ∘ Z = Z ∘ Z := by funext x; simp [U,Z]
  filter_upwards [cp U Z,cp Z Z,lifting S,cp S (L S),eq2 U S (S ∘ L S) U
    (by simp [U,L,D,S])] with r h g t p a n x
  rw [e] at h
  induction n with
  | zero => exact (h _).symm.trans (g x)
  | succ n ih => simp only [push, Function.comp_apply,a,ih,p,t]

def Rep {n} (f : List.Vector ℕ n → ℕ) :=
  ∃ F, ∀ᶠ r in ev, ∀ (v : List.Vector ℕ n) x,
    r F (stk r v.toList x) = push r (f v) (stk r v.toList x)
theorem pc (r : M → M) (n) (l : List ℕ) x : stk r (n::l) x = push r n (stk r l x) := rfl
theorem headRep {n} : Rep (head (α := ℕ) (n := n)) := by
  refine ⟨U,?_⟩
  filter_upwards [copying] with r h v x
  cases v using List.Vector.casesOn with
  | cons a t => exact h a (stk r t.toList x)
theorem tailRep {n} {f : List.Vector ℕ n → ℕ} (hf : Rep f) :
    Rep (fun v : List.Vector ℕ (n+1) => f v.tail) := by
  obtain ⟨F,h⟩ := hf
  refine ⟨W ∘ L F,?_⟩
  filter_upwards [cp W (L F),lifting F,h,swapping] with r p q b c v x
  cases v using List.Vector.casesOn with
  | cons a t => simp only [toList_cons,pc,tail_cons,p,q,b,c]
theorem getRep {n} (i : Fin n) : Rep (fun v : List.Vector ℕ n => v.get i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => simpa using (headRep (n := n))
    | succ i => simpa [get_tail_succ] using tailRep (ih i)
theorem compRep {n m} {f : List.Vector ℕ n → ℕ}
    {g : Fin n → List.Vector ℕ m → ℕ} (h : Rep f) (hg : ∀ i, Rep (g i)) :
    Rep (fun a => f (ofFn fun i => g i a)) := by
  have build : ∀ k (u : Fin k → List.Vector ℕ m → ℕ), (∀ i, Rep (u i)) →
      ∃ F, ∀ᶠ r in ev, ∀ (v : List.Vector ℕ m) x,
      r F (stk r v.toList x) = stk r (ofFn fun i => u i v).toList (stk r v.toList x) := by
    intro k
    induction k with
    | zero =>
      intro u _
      refine ⟨id,?_⟩
      filter_upwards [ident] with r hi v x
      rw [hi]; rfl
    | succ k ih =>
      intro u hu
      obtain ⟨F,hF⟩ := ih (fun i => u i.succ) (fun i => hu i.succ)
      obtain ⟨G,hG⟩ := hu 0
      refine ⟨L F ∘ G,?_⟩
      filter_upwards [cp (L F) G,lifting F,hF,hG] with r p l a b v x
      rw [p,b,l,a]
      rfl
  have clean : ∀ k, ∃ F, ∀ᶠ r in ev, ∀ (v : List.Vector ℕ k) x, r F (stk r v.toList x) = x := by
    intro k
    induction k with
    | zero =>
      refine ⟨id,?_⟩
      filter_upwards [ident] with r hi v x
      rw [hi]; simp [stk]
    | succ k ih =>
      obtain ⟨F,hF⟩ := ih
      refine ⟨F ∘ D,?_⟩
      filter_upwards [cp F D,dropping,hF] with r p d a v x
      cases v using List.Vector.casesOn with
      | cons y t => rw [p,toList_cons,pc,d,a]
  obtain ⟨F,hf⟩ := h
  obtain ⟨G,hg'⟩ := build n g hg
  obtain ⟨K,hk⟩ := clean n
  refine ⟨L K ∘ F ∘ G,?_⟩
  filter_upwards [cp (L K) (F ∘ G),cp F G,hf,hg',hk,lifting K] with r p q a b c l v x
  rw [p,q,b,a,l,c]

def iter (A H : M) (x : ℕ) := H^[(unpair x).1] (A (D x))
theorem iterZ (A H : M) : iter A H ∘ Z = A := by funext x; simp [iter,D,Z]
theorem iterS (A H : M) : iter A H ∘ S = H ∘ iter A H := by
  funext x; simp [iter,D,S,Function.iterate_succ_apply']
theorem prRep {n} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Rep f) (hg : Rep g) : Rep (fun v : List.Vector ℕ (n+1) =>
      v.head.rec (f v.tail) fun y z => g (y ::ᵥ z ::ᵥ v.tail)) := by
  obtain ⟨F,ha⟩ := hf
  obtain ⟨G,hb⟩ := hg
  let A := L Z ∘ F
  let H := L S ∘ L (L D) ∘ G ∘ W
  refine ⟨iter A H,?_⟩
  filter_upwards [cp (iter A H) Z,cp (iter A H) S,cp H (iter A H),
    cp (L Z) F,cp (L S) (L (L D) ∘ G ∘ W),cp (L (L D)) (G ∘ W),cp G W,
    lifting Z,lifting S,lifting (L D),lifting D,swapping,dropping,ha,hb]
    with r iz is ih p q u w lz ls ld l s d a b v x
  rw [iterZ] at iz
  rw [iterS] at is
  cases v using List.Vector.casesOn with
  | cons y t =>
    simp only [toList_cons,pc,head_cons,tail_cons]
    induction y with
    | zero =>
      change r (iter A H) (r Z _) = _
      rw [← iz]
      unfold A
      rw [p,a,lz];rfl
    | succ y hy =>
      rw [push,Function.comp_apply,← is,ih,hy]
      unfold H
      rw [q,u,w,s]
      have h := b (y ::ᵥ (Nat.rec (f t) (fun i z => g (i ::ᵥ z ::ᵥ t)) y) ::ᵥ t) x
      simp only [toList_cons,pc] at h
      rw [h,ld,l,d,ls]
theorem represent {n} {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) : Rep f := by
  induction h with
  | zero =>
    refine ⟨Z,?_⟩
    exact Eventually.of_forall fun _ _ _ => rfl
  | succ =>
    refine ⟨S ∘ U,?_⟩
    filter_upwards [cp S U,copying] with r p c v x
    cases v using List.Vector.casesOn with
    | cons y t => rw [p,toList_cons,pc,c];rfl
  | get i => exact getRep i
  | comp g _ _ a b => exact compRep a b
  | prec _ _ a b => exact prRep a b

open Nat.Partrec.Code Denumerable
def test (v : List.Vector ℕ 2) : ℕ :=
  Option.casesOn (evaln v.head (ofNat Nat.Partrec.Code v.tail.head) 0) 1 (fun _ => 0)
theorem testRep : Rep test := by
  apply represent
  apply Nat.Primrec'.of_prim
  exact Primrec.option_casesOn (primrec_evaln.comp
    ((Primrec.vector_head.pair ((Primrec.ofNat _).comp
      (Primrec.vector_head.comp Primrec.vector_tail))).pair (Primrec.const 0)))
    (Primrec.const 1) (Primrec.const 0)
def halts (n : ℕ) := ((ofNat Nat.Partrec.Code n).eval 0).Dom
theorem testY (n) (hn : halts n) : ∃ k, test (k ::ᵥ n ::ᵥ nil) = 0 := by
  obtain ⟨k,h⟩ := evaln_complete.mp (Part.get_mem hn)
  exact ⟨k,by simp [test,Option.mem_def.mp h]⟩
theorem testN (k n) (h : ¬ halts n) : test (k ::ᵥ n ::ᵥ nil) = 1 := by
  cases e : evaln k (ofNat Nat.Partrec.Code n) 0 with
  | none => simp [test,e]
  | some y => exact (h (Part.dom_iff_mem.mpr ⟨y,evaln_sound e⟩)).elim
noncomputable def stop (x : ℕ) : ℕ := by
  classical
  exact if halts (unpair (D x)).1 then 0 else 1
def O : M := fun _ => 0
noncomputable def K (x : ℕ) := if (unpair x).1 = 0 then 0 else stop (S (D x))
theorem ps (n x) : push id n x = pair n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [push,ih,S]
theorem loop :
    ∀ᶠ r in ev, ∀ n, halts n → ∀ x, r stop (r Z (push r n x)) = r O x := by
  obtain ⟨F,h⟩ := testRep
  have eq : K ∘ F = stop := by
    funext x
    obtain ⟨a,b,ex⟩ : ∃ a b, x = Nat.pair a b := ⟨_,_,(pair_unpair x).symm⟩
    obtain ⟨n,y,ey⟩ : ∃ n y, b = Nat.pair n y := ⟨_,_,(pair_unpair b).symm⟩
    subst x b
    have hf := actual h (a ::ᵥ n ::ᵥ nil) y
    simp only [toList_cons,toList_nil,pc,ps,id_eq] at hf
    change F (pair a (pair n y)) = pair _ (pair a (pair n y)) at hf
    by_cases hn : halts n
    · simp [Function.comp_apply,hf,K,stop,D,S,hn]
    · simp [Function.comp_apply,hf,K,stop,D,S,hn,testN a n hn]
  have e : K ∘ Z = O := by funext x; simp [K,Z,O]
  have u : K ∘ S = stop ∘ S ∘ D := by funext x; simp [K,S,D]
  have oe : O ∘ S = O := rfl
  have oz : O ∘ Z = O := rfl
  filter_upwards [cp K F,cp K Z,cp K S,cp stop (S ∘ D),cp S D,cp O S,cp O Z,dropping,h]
    with r p q u' a b c d drop hf n hn x
  rw [eq] at p
  rw [e] at q
  rw [u] at u'
  rw [oe] at c
  rw [oz] at d
  have con : ∀ i y, r O (push r i y) = r O y := by
    intro i y
    induction i with
    | zero => exact (d _).symm
    | succ i ih => exact (c _).symm.trans ih
  have each (i) : r stop (push r i (push r n x)) =
      r K (push r (test (i ::ᵥ n ::ᵥ nil)) (push r i (push r n x))) := by
    rw [p]
    exact congrArg (r K) (hf (i ::ᵥ n ::ᵥ nil) x)
  obtain ⟨k,hk⟩ := testY n hn
  have main (j) : ∀ i, i + j = k → r stop (push r i (push r n x)) = r O x := by
    induction j with
    | zero =>
      intro i hi
      rw [Nat.add_zero] at hi
      subst i
      rw [each,hk,push,← q,con,con]
    | succ j ih =>
      intro i hi
      rw [each]
      cases et : test (i ::ᵥ n ::ᵥ nil) with
      | zero => rw [push,← q,con,con]
      | succ y =>
        rw [push,Function.comp_apply,← u',a,b,drop]
        exact ih (i+1) (by omega)
  exact main k 0 (by omega)

end Three

namespace Three
open Boundless.Problems.Curated.FdIndependenceImplication
abbrev Raw := Bool × List ℕ × List ℕ
abbrev Eqn := ℕ × ℕ × ℕ
abbrev Row (m : ℕ) := Fin (m+1) → ℕ
def ix (m i : ℕ) : Fin (m+1) := ⟨min i m, by omega⟩
def atN {m} (t : Row m) (i : ℕ) := t (ix m i)
def castA (m) (p : Raw) : Atom (m+1) := ⟨p.1,p.2.1.map (ix m),p.2.2.map (ix m)⟩
def fd (i j k : ℕ) : Raw := (false,[i,j],[k])
def ind (i j : ℕ) : Raw := (true,[i],[j])
def R (i : ℕ) := 5 + 3*i
def B (i : ℕ) := 6 + 3*i
def T (i : ℕ) := 7 + 3*i
def initA := [ind 0 1,(true,[0,1],[2]),fd 0 1 3, fd 1 2 4,
  ind 0 3, ind 1 3, ind 1 4, fd 1 3 0,fd 0 3 1, fd 1 4 2,fd 2 4 1, fd 3 3 (R 0)]
def cols (i : ℕ) := [ind 0 (R i),ind 1 (B i),fd 0 1 (R i),fd 1 2 (B i),
  fd 0 (R i) 1,fd 0 (T i) 2,fd (R i) 4 (T i),fd 3 (B i) (T i)]
def link (e : Eqn) := fd (R e.2.1) (B e.1) (T e.2.2)
def raw (N : ℕ) (E : List Eqn) := initA ++ (List.range N).flatMap cols ++ E.map link
def size (N : ℕ) := 7 + 3*N
def db (N : ℕ) (E : List Eqn) (a b : ℕ) : Instance :=
  ⟨size N + 1,(raw N E).map (castA (size N)),castA (size N) (fd (R a) (R a) (R b))⟩
variable {m : ℕ} {P : Row m → Prop}
def holds (P : Row m → Prop) (p : Raw) := Sat P (castA m p)
theorem hfd {i j k} : holds P (fd i j k) ↔ ∀ t u, P t → P u → atN t i = atN u i →
    atN t j = atN u j → atN t k = atN u k := by
  simp [holds,Sat,castA,fd,atN]
theorem hind {i j} : holds P (ind i j) ↔ ∀ t u, P t → P u →
    ∃ v, P v ∧ atN v i = atN t i ∧ atN v j = atN u j := by
  simp [holds,Sat,castA,ind,atN]
theorem prod {N E} (h : ∀ p ∈ raw N E, holds P p)
    {a b c} (ha : ∃ u, P u ∧ atN u 0 = a) (hb : ∃ u, P u ∧ atN u 1 = b)
    (hc : ∃ u, P u ∧ atN u 2 = c) :
    ∃ u, P u ∧ atN u 0 = a ∧ atN u 1 = b ∧ atN u 2 = c := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  obtain ⟨w,hw,rfl⟩ := hc
  obtain ⟨x,hx,h1,h2⟩ := hind.mp (h (ind 0 1) (by simp [raw,initA])) u v hu hv
  have hh := h (true,[0,1],[2]) (by simp [raw,initA])
  simp [holds,Sat,castA] at hh
  obtain ⟨y,hy,⟨h3,h4⟩,h5⟩ := hh x w hx hw
  exact ⟨y,hy,h3.trans h1,h4.trans h2,h5⟩
def Seen (P : Row m → Prop) (i x : ℕ) := ∃ t, P t ∧ atN t i = x
def Match (P : Row m → Prop) (o : Row m) (i j k a b : ℕ) :=
  ∃ t, P t ∧ atN t i = a ∧ atN t j = b ∧ atN t k = atN o k
theorem chooseArrow (o : Row m) (ho : P o) {i j k} (h : holds P (ind i k)) :
    ∃ f : M, ∀ x, Seen P i x → Match P o i j k x (f x) := by
  classical
  have h' : ∀ x, ∃ y, Seen P i x → Match P o i j k x y := by
    intro x
    by_cases hh : Seen P i x
    · obtain ⟨t,ht,rfl⟩ := hh
      obtain ⟨v,hv,a,b⟩ := hind.mp h t o ht ho
      exact ⟨_,fun _ => ⟨v,hv,a,rfl,b⟩⟩
    · exact ⟨0,fun a => (hh a).elim⟩
  choose f hf using h'
  exact ⟨f,hf⟩
theorem tri {N E} {o : Row m} (ho : P o) (h : ∀ p ∈ raw N E, holds P p)
    {i j k a b c} (hi : holds P (fd 0 1 i)) (hj : holds P (fd 1 2 j))
    (hk : holds P (fd i j k)) (ab : Match P o 0 1 i a b) (bc : Match P o 1 2 j b c) :
    Match P o 0 2 k a c := by
  obtain ⟨x,hx,rfl,rfl,xk⟩ := ab
  obtain ⟨y,hy,yb,rfl,yk⟩ := bc
  obtain ⟨u,hu,u0,u1,u2⟩ := prod h ⟨x,hx,rfl⟩ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨u,hu,u0,u2,hfd.mp hk u o hu ho ((hfd.mp hi u x hu hx u0 u1).trans xk)
    ((hfd.mp hj u y hu hy (u1.trans yb.symm) u2).trans yk)⟩

theorem uniq {o : Row m} {i j k a b c} (h : holds P (fd i k j))
    (x : Match P o i j k a b) (y : Match P o i j k a c) : b = c := by
  obtain ⟨t,ht,rfl,rfl,t1⟩ := x
  obtain ⟨u,hu,u1,rfl,u2⟩ := y
  exact hfd.mp h t u ht hu u1.symm (t1.trans u2.symm)
theorem revM {o : Row m} {i j k a b} (h : Match P o i j k a b) : Match P o j i k b a := by
  obtain ⟨t,ht,e,f,g⟩ := h
  exact ⟨t,ht,f,e,g⟩
theorem sn {o : Row m} {i j k a b} (h : Match P o i j k a b) : Seen P j b := by
  obtain ⟨t,ht,_,e,_⟩ := h
  exact ⟨t,ht,e⟩
def models (E : List Eqn) (f : ℕ → M) := ∀ e ∈ E, f e.1 ∘ f e.2.1 = f e.2.2
def Fits (N : ℕ) (E : List Eqn) := ∀ e ∈ E, e.1 < N ∧ e.2.1 < N ∧ e.2.2 < N
theorem forward {N E a b} (ok : Fits N E) (ha : a < N) (hb : b < N)
    (hyp : ∀ f, f 0 = id → models E f → f a = f b) : Implies (db N E a b) := by
  classical
  intro P hh
  change Row (size N) → Prop at P
  have h : ∀ p ∈ raw N E, holds P p := fun p hp => hh _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have i0 : ∀ p ∈ initA, holds P p := fun p hp => h p (by simp [raw,hp])
  have col (i) (hi : i < N) : ∀ p ∈ cols i, holds P p := fun p hp =>
    h p (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,List.mem_range.mpr hi,hp⟩)))
  change holds P (fd (R a) (R a) (R b))
  apply hfd.mpr
  intro t o ht ho he _
  obtain ⟨A,hA⟩ := chooseArrow o ho (j:=0) (i0 (ind 1 3) (by simp [initA]))
  obtain ⟨C,hC⟩ := chooseArrow o ho (j:=2) (i0 (ind 1 4) (by simp [initA]))
  have ex (i : ℕ) : ∃ f : M, ∀ x, i < N → Seen P 1 x →
      Match P o 0 1 (R i) (A x) (f x) := by
    by_cases hi : i < N
    · obtain ⟨g,hg⟩ := chooseArrow o ho (j:=1) (col i hi (ind 0 (R i)) (by simp [cols]))
      exact ⟨g ∘ A,fun x _ hx => hg _ (sn (hA x hx))⟩
    · exact ⟨id,fun _ hi' => (hi hi').elim⟩
  choose f hf using ex
  let r := fun i x => if Seen P 1 x then f i x else x
  have mr (i) (hi : i < N) (x) (hx : Seen P 1 x) :
      Match P o 0 1 (R i) (A x) (r i x) := by
    simpa only [r,ite_eq_left hx] using hf i x hi hx
  have mt (i) (hi : i < N) (x) (hx : Seen P 1 x) :
      Match P o 0 2 (T i) (A x) (C (r i x)) :=
    tri ho h (col i hi _ (by simp [cols])) (i0 _ (by simp [initA]))
      (col i hi _ (by simp [cols])) (mr i hi x hx) (hC _ (sn (mr i hi x hx)))
  have ms (i) (hi : i < N) (x) (hx : Seen P 1 x) :
      Match P o 1 2 (B i) x (C (r i x)) := by
    obtain ⟨g,hg⟩ := chooseArrow o ho (j:=2) (col i hi (ind 1 (B i)) (by simp [cols]))
    have p : Match P o 0 2 (T i) (A x) (g x) :=
      tri ho h (i0 _ (by simp [initA])) (col i hi _ (by simp [cols]))
        (col i hi _ (by simp [cols])) (revM (hA x hx)) (hg x hx)
    rw [← uniq (col i hi _ (by simp [cols])) p (mt i hi x hx)]
    exact hg x hx
  have hr : models E r := by
    rintro ⟨i,j,k⟩ heq
    obtain ⟨hi,hj,hk⟩ := ok _ heq
    change r i ∘ r j = r k
    funext x
    by_cases hx : Seen P 1 x
    · have hy := sn (mr j hj x hx)
      have p := tri ho h (col j hj _ (by simp [cols])) (col i hi _ (by simp [cols]))
        (show holds P (fd (R j) (B i) (T k)) from h (link (i,j,k))
          (List.mem_append_right _ (List.mem_map.mpr ⟨_,heq,rfl⟩)))
        (mr j hj x hx) (ms i hi _ hy)
      have eq := uniq (col k hk _ (by simp [cols])) p (mt k hk x hx)
      have z := revM (hC _ (sn (mr i hi _ hy)))
      rw [eq] at z
      exact uniq (i0 _ (by simp [initA])) z (revM (hC _ (sn (mr k hk x hx))))
    · simp [r,hx]
  obtain ⟨u,hu,hu0,hu3⟩ := hind.mp (i0 (ind 0 3) (by simp [initA])) t o ht ho
  have hu1 : Seen P 1 (atN u 1) := ⟨u,hu,rfl⟩
  have e := uniq (i0 (fd 1 3 0) (by simp [initA])) (hA _ hu1) ⟨u,hu,rfl,hu0,hu3⟩
  have ma := mr a ha _ hu1
  have mb := mr b hb _ hu1
  rw [e] at ma mb
  have rid : r 0 = id := by
    funext x
    by_cases hx : Seen P 1 x
    · have hz : 0 < N := by omega
      obtain ⟨w,hw,hw1,hw0,hw3⟩ := hA x hx
      exact uniq (col 0 hz _ (by simp [cols])) (mr 0 hz x hx)
        ⟨w,hw,hw0,hw1,hfd.mp (i0 (fd 3 3 (R 0)) (by simp [initA])) w o hw ho hw3 hw3⟩
    · simp [r,hx]
  rw [← hyp r rid hr] at mb
  have v := uniq (col a ha _ (by simp [cols])) ma ⟨t,ht,rfl,rfl,he⟩
  obtain ⟨w,hw,hw0,hw1,hw2⟩ := mb
  exact (hfd.mp (col b hb (fd 0 1 (R b)) (by simp [cols])) t w ht hw hw0.symm
    (hw1.trans v).symm).trans hw2

end Three

namespace Three
open Boundless.Problems.Curated.FdIndependenceImplication Finsupp Encodable
abbrev V := ℕ →₀ ℤ
def codeV (x : V) := Encodable.encode x
theorem inj {x y} : codeV x = codeV y ↔ x = y := Encodable.encode_injective.eq_iff
noncomputable def entry (f : ℕ → M) (x y z : V) : ℕ → V
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => y - x
  | 4 => z - y
  | n+5 =>
    if n%3 = 0 then y - mapDomain (f (n/3)) x
    else if n%3 = 1 then z - mapDomain (f (n/3)) y
    else z - mapDomain (f (n/3)) x
noncomputable def row (N : ℕ) (f : ℕ → M) (x y z : V) : Row (size N) :=
  fun i => codeV (entry f x y z i.val)
def rel (N : ℕ) (f : ℕ → M) (t : Row (size N)) := ∃ x y z, t = row N f x y z
variable {N : ℕ} {f : ℕ → M}
theorem e0 (x y z) : atN (row N f x y z) 0 = codeV x := rfl
theorem e1 (x y z) : atN (row N f x y z) 1 = codeV y := by simp [atN,row,ix,min_eq_left (show 1 ≤ size N by unfold size; omega),entry]
theorem e2 (x y z) : atN (row N f x y z) 2 = codeV z := by simp [atN,row,ix,min_eq_left (show 2 ≤ size N by unfold size; omega),entry]
theorem e3 (x y z) : atN (row N f x y z) 3 = codeV (y-x) := by simp [atN,row,ix,min_eq_left (show 3 ≤ size N by unfold size; omega),entry]
theorem e4 (x y z) : atN (row N f x y z) 4 = codeV (z-y) := by simp [atN,row,ix,min_eq_left (show 4 ≤ size N by unfold size; omega),entry]
theorem eR {i} (h : i < N) (x y z) : atN (row N f x y z) (R i) = codeV (y - mapDomain (f i) x) := by
  change codeV (entry f x y z (min (R i) (size N))) = _
  rw [min_eq_left (show R i ≤ size N by unfold R size; omega),
    show R i = (3*i)+5 by unfold R; omega,entry,
    show (3*i)%3 = 0 by omega,show (3*i)/3 = i by omega]
  rfl
theorem eB {i} (h : i < N) (x y z) : atN (row N f x y z) (B i) = codeV (z - mapDomain (f i) y) := by
  change codeV (entry f x y z (min (B i) (size N))) = _
  rw [min_eq_left (show B i ≤ size N by unfold B size; omega),
    show B i = (3*i+1)+5 by unfold B; omega,entry,
    show (3*i+1)%3 = 1 by omega,show (3*i+1)/3 = i by omega]
  rfl
theorem eT {i} (h : i < N) (x y z) : atN (row N f x y z) (T i) = codeV (z - mapDomain (f i) x) := by
  change codeV (entry f x y z (min (T i) (size N))) = _
  rw [min_eq_left (show T i ≤ size N by unfold T size; omega),
    show T i = (3*i+2)+5 by unfold T; omega,entry,
    show (3*i+2)%3 = 2 by omega,show (3*i+2)/3 = i by omega]
  rfl
theorem member (x y z) : rel N f (row N f x y z) := ⟨x,y,z,rfl⟩
theorem initH (hn : 0 < N) (h0 : f 0 = id) : ∀ a ∈ initA, holds (rel N f) a := by
  intro a ha
  simp only [initA,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply hind.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    exact ⟨_,member x b z,by rw [e0,e0],by rw [e1,e1]⟩
  · simp [holds,Sat,castA]
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    exact ⟨_,member x y c,⟨e0 x y c |>.trans (e0 x y z).symm,
      (e1 x y c).trans (e1 x y z).symm⟩,(e2 x y c).trans (e2 a b c).symm⟩
  · apply hfd.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    simp [e0,e1,e3,inj];grind
  · apply hfd.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    simp [e1,e2,e4,inj];grind
  · apply hind.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    exact ⟨_,member x (b-a+x) z,by rw [e0,e0],by simp [e3]⟩
  · apply hind.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    exact ⟨_,member (y-(b-a)) y z,by rw [e1,e1],by simp [e3]⟩
  · apply hind.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    exact ⟨_,member x y (c-b+y),by rw [e1,e1],by simp [e4]⟩
  all_goals
    apply hfd.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    simp only [e0,e1,e2,e3,e4,inj]
    first | (intro eq; subst_vars; solve | simp) | simp [eR hn,h0,inj]

theorem colH {i} (hi : i < N) : ∀ a ∈ cols i, holds (rel N f) a := by
  intro a ha
  simp only [cols,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply hind.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    exact ⟨_,member x (b-mapDomain (f i) a + mapDomain (f i) x) z,
      by rw [e0,e0],by simp [eR hi]⟩
  · apply hind.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    exact ⟨_,member x y (c-mapDomain (f i) b + mapDomain (f i) y),
      by rw [e1,e1],by simp [eB hi]⟩
  all_goals
    apply hfd.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    simp only [e0,e1,e2,e3,e4,eR hi,eB hi,eT hi,inj]
    intro h g
  · rw [h,g]
  · rw [h,g]
  · rw [h] at g; simpa using g
  · rw [h] at g; simpa using g
  · exact (sub_add_sub_cancel z y (mapDomain (f i) x)).symm.trans
      ((congrArg₂ (· + ·) g h).trans (sub_add_sub_cancel _ _ _))
  · have hh := congrArg (mapDomain (f i)) h
    rw [mapDomain_sub,mapDomain_sub] at hh
    exact (sub_add_sub_cancel z (mapDomain (f i) y) (mapDomain (f i) x)).symm.trans
      ((congrArg₂ (· + ·) g hh).trans (sub_add_sub_cancel _ _ _))
theorem back {E a b} (ok : Fits N E) (ha : a < N) (hb : b < N)
    (hyp : Implies (db N E a b)) (hid : f 0 = id) (hf : models E f) : f a = f b := by
  have h : ∀ p ∈ raw N E, holds (rel N f) p := by
    intro p hp
    simp only [raw,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map] at hp
    rcases hp with (h|⟨i,hi,h⟩)|⟨⟨i,j,k⟩,h,rfl⟩
    · exact initH (by omega) hid _ h
    · exact colH hi _ h
    obtain ⟨hi,hj,hk⟩ := ok _ h
    have hk' : f i ∘ f j = f k := hf _ h
    change holds _ (fd (R j) (B i) (T k))
    apply hfd.mpr
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨u,v,w,rfl⟩
    simp only [eR hj,eB hi,eT hk,inj,← hk',mapDomain_comp]
    intro e g
    have hh := congrArg (mapDomain (f i)) e
    rw [mapDomain_sub,mapDomain_sub] at hh
    exact (sub_add_sub_cancel z (mapDomain (f i) y) (mapDomain (f i) (mapDomain (f j) x))).symm.trans
      ((congrArg₂ (· + ·) g hh).trans (sub_add_sub_cancel _ _ _))
  have q : holds (rel N f) (fd (R a) (R a) (R b)) := by
    apply hyp (rel N f)
    intro p hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    exact h _ hu
  funext n
  have v := hfd.mp q _ _ (member (single n 1) (single (f a n) 1) 0) (member 0 0 0)
  simp only [eR ha,eR hb,inj,mapDomain_single,mapDomain_zero,sub_self,
    sub_eq_zero,forall_const] at v
  by_contra hn
  have w := DFunLike.congr_fun v (f a n)
  simp [hn] at w
end Three

namespace Three
open Boundless.Problems.Curated.FdIndependenceImplication Filter
noncomputable section
open Classical
def J := stop ∘ Z
def names (l : List (M × M)) : List M :=
  id :: S :: Z :: J :: O :: l.flatMap (fun p => [p.1,p.2,p.1 ∘ p.2])
def num (l : List (M × M)) (f : M) := (names l).idxOf f
def eqs (l : List (M × M)) : List Eqn :=
  l.map fun p => (num l p.1,num l p.2,num l (p.1 ∘ p.2))
def chain (d z s j n : ℕ) : List Eqn :=
  (0,z,d) :: (j,d+n,d+n+1) :: (List.range n).map (fun i => (s,d+i,d+i+1))
def inst (d z s j o : ℕ) (es : List Eqn) (n : ℕ) :=
  db (d+n+2) (es ++ chain d z s j n) (d+n+1) o
def make (l : List (M × M)) := inst (names l).length (num l Z) (num l S) (num l J) (num l O) (eqs l)
theorem nb {l : List (M × M)} {f} (h : f ∈ names l) : num l f < (names l).length :=
  List.idxOf_lt_length_of_mem h
theorem found {l : List (M × M)} {p} (hp : p ∈ l) :
    p.1 ∈ names l ∧ p.2 ∈ names l ∧ p.1 ∘ p.2 ∈ names l := by
  have h (f : M) (hf : f ∈ [p.1,p.2,p.1 ∘ p.2]) : f ∈ names l := by
    unfold names
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,hp,hf⟩)))))
  exact ⟨h _ (by simp),h _ (by simp),h _ (by simp)⟩
theorem valid (l : List (M × M)) (n) :
    Fits ((names l).length+n+2) (eqs l ++ chain (names l).length (num l Z) (num l S) (num l J) n) := by
  have hz : num l Z < (names l).length := nb (by simp [names])
  have hs : num l S < (names l).length := nb (by simp [names])
  have hj : num l J < (names l).length := nb (by simp [names])
  intro e he
  simp only [eqs,chain,List.mem_append,List.mem_cons,List.mem_map,List.mem_range] at he
  rcases he with ⟨p,hp,rfl⟩|rfl|rfl|⟨i,hi,rfl⟩
  · obtain ⟨a,b,c⟩ := found hp
    have := nb a
    have := nb b
    have := nb c
    dsimp only
    omega
  all_goals dsimp only; omega
theorem zeros (l : List (M × M)) : num l id = 0 := by simp [num,names]
def act (l : List (M × M)) (n i : ℕ) : M :=
  if h : i < (names l).length then (names l)[i]
  else if i = (names l).length+n+1 then J ∘ push id n
  else push id (i-(names l).length)
theorem named {l : List (M × M)} {f} (h : f ∈ names l) (n) : act l n (num l f) = f := by
  rw [act,dite_eq_left (nb h)]
  exact List.getElem_idxOf (nb h)
theorem acts (l : List (M × M)) (n i) (h : i ≤ n) :
    act l n ((names l).length+i) = push id i := by
  rw [act,dite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
theorem last (l : List (M × M)) (n) :
    act l n ((names l).length+n+1) = J ∘ push id n := by rw [act,dite_eq_right (by omega),ite_eq_left rfl]
theorem realModel (l : List (M × M)) (n) :
    models (eqs l ++ chain (names l).length (num l Z) (num l S) (num l J) n) (act l n) := by
  have z : act l n 0 = id := zeros l ▸ named (l:=l) (f:=id) (by simp [names]) n
  intro e he
  simp only [eqs,chain,List.mem_append,List.mem_cons,List.mem_map,List.mem_range] at he
  rcases he with ⟨p,hp,rfl⟩|rfl|rfl|⟨i,hi,rfl⟩
  · obtain ⟨a,b,c⟩ := found hp
    dsimp only
    rw [named a,named b,named c]
  · dsimp only
    rw [z,named (show Z ∈ names l by simp [names])]
    exact (acts l n 0 (by omega)).symm
  · dsimp only
    rw [named (show J ∈ names l by simp [names]),acts _ _ _ le_rfl,last]
  · dsimp only
    rw [named (show S ∈ names l by simp [names]),acts l n i (by omega),
      Nat.add_assoc,acts l n (i+1) hi]
    rfl

theorem bridge : ∃ l, ∀ n, halts n ↔ Implies (make l n) := by
  have jh : ∀ᶠ r in ev, ∀ n, halts n → ∀ x, r J (push r n x) = r O x := by
    filter_upwards [loop,cp stop Z] with r h p n hn x
    unfold J
    rw [p,h n hn]
  obtain ⟨l,hl⟩ := jh
  refine ⟨l,fun n => ?_⟩
  have ho := nb (show O ∈ names l by simp [names])
  constructor
  · intro hn
    apply forward (valid l n) (by omega) (by omega)
    intro f fi hf
    let r := f ∘ num l
    have hr : good l r := by
      refine ⟨by simp [r,zeros,fi],fun p hp => ?_⟩
      exact (hf (num l p.1,num l p.2,num l (p.1 ∘ p.2))
        (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩))).symm
    have eq : ∀ i, i ≤ n → f ((names l).length+i) = push r i := by
      intro i hi
      induction i with
      | zero =>
        have z := hf (0,num l Z,(names l).length) (List.mem_append_right _ (by simp [chain]))
        simp only [fi,Function.id_comp] at z
        exact z.symm
      | succ i ih =>
        have z := hf (num l S,(names l).length+i,(names l).length+i+1)
          (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))))
        dsimp only at z
        rw [ih (by omega)] at z
        exact z.symm
    have z := hf (num l J,(names l).length+n,(names l).length+n+1)
      (List.mem_append_right _ (by simp [chain]))
    dsimp only at z
    rw [eq n le_rfl] at z
    exact z.symm.trans (funext (hl r hr n hn))
  · intro h
    have e := back (valid l n) (by omega) (show num l O < _ by omega) h
      (by rw [← zeros l]; exact named (by simp [names]) n) (realModel l n)
    rw [last,named (show O ∈ names l by simp [names])] at e
    by_contra hh
    have q := congrFun e 0
    simp [J,stop,Z,D,O,ps,hh] at q
end
end Three

namespace Three
open Boundless.Problems.Curated.FdIndependenceImplication
abbrev Bits := List Bool
theorem unary {m n : ℕ} {a b : Bits} (h : encodeNat m ++ a = encodeNat n ++ b) :
    m = n ∧ a = b := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa [encodeNat] using h
    | succ n => simp [encodeNat,List.replicate_succ] at h
  | succ m ih =>
    cases n with
    | zero => simp [encodeNat,List.replicate_succ] at h
    | succ n =>
      apply And.imp_left (congrArg Nat.succ)
      apply ih
      simpa [encodeNat,List.replicate_succ] using h
theorem enInj : Function.Injective encodeNat := fun _ _ h =>
  (unary (congrArg (· ++ ([] : Bits)) h)).1
theorem pairInj {a b c d} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have eq : encodeNat a.length ++ (a ++ b) = encodeNat c.length ++ (c ++ d) := by
    simpa [encodeNat,pair,List.append_assoc] using h
  obtain ⟨el,ex⟩ := unary eq
  have t := congrArg (List.take a.length) ex
  simp only [List.take_left] at t
  rw [el,List.take_left] at t
  subst c
  exact ⟨rfl,List.append_cancel_left ex⟩
theorem listInj : Function.Injective encodeList := by
  intro l
  induction l with
  | nil => intro u;cases u <;> simp [encodeList]
  | cons x l ih =>
    intro u h
    cases u with
    | nil => simp [encodeList] at h
    | cons y u =>
      obtain ⟨rfl,he⟩ := pairInj (List.cons.inj h).2
      rw [ih he]
theorem mapInj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro l
  induction l with
  | nil => intro u;cases u <;> simp
  | cons a l ih =>
    intro u h
    cases u with
    | nil => simp at h
    | cons b u =>
      obtain ⟨h1,h2⟩ := List.cons.inj h
      rw [hf h1,ih h2]
theorem atomInj {m} : Function.Injective (@encodeAtom m) := by
  rintro ⟨i,l,r⟩ ⟨j,u,v⟩ h
  have e : Function.Injective (fun x : Fin m => encodeNat x.val) :=
    fun _ _ a => Fin.ext (enInj a)
  obtain ⟨rfl,h1⟩ := List.cons.inj h
  obtain ⟨h2,h3⟩ := pairInj h1
  dsimp only at h2 h3
  rw [mapInj e (listInj h2),mapInj e (listInj h3)]
theorem encodeInj : Function.Injective encode := by
  rintro ⟨m,l,r⟩ ⟨n,u,v⟩ h
  have e : m = n := enInj (pairInj h).1
  subst n
  obtain ⟨h2,h3⟩ := pairInj (pairInj h).2
  dsimp only at h2 h3
  rw [mapInj atomInj (listInj h2),atomInj h3]


open Primrec
theorem natP : Primrec encodeNat := by
  have h : Primrec (fun n => (List.range n).map fun _ => true) :=
    list_map list_range (const true).to₂
  exact (list_append.comp h (const [false])).of_eq fun n => by simp [encodeNat]
theorem pairP : Primrec₂ pair := by
  exact (list_append.comp (list_append.comp (natP.comp (list_length.comp fst)) fst) snd).to₂
theorem listP : Primrec encodeList := by
  have p : Primrec (fun l : List Bits => l.foldr (fun x s => true :: pair x s) [false]) :=
    list_foldr .id (const [false])
      (list_cons.comp (const true) (pairP.comp (fst.comp snd) (snd.comp snd))).to₂
  apply p.of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons,ih,encodeList]
variable {α : Type} [Primcodable α] {f g h : α → ℕ}
theorem fdP (a : Primrec f) (b : Primrec g) (c : Primrec h) :
    Primrec (fun x => fd (f x) (g x) (h x)) :=
  (const false).pair ((list_cons.comp a (list_cons.comp b (const []))).pair
    (list_cons.comp c (const [])))
theorem indP (a : Primrec f) (b : Primrec g) :
    Primrec (fun x => ind (f x) (g x)) :=
  (const true).pair ((list_cons.comp a (const [])).pair (list_cons.comp b (const [])))
theorem labelP (i : ℕ) : Primrec (fun x : ℕ => i + 3*x) :=
  nat_add.comp (const i) (nat_mul.comp (const 3) .id)
theorem colsP : Primrec cols := by
  have r : Primrec R := labelP 5
  have b : Primrec B := labelP 6
  have t : Primrec T := labelP 7
  exact (list_cons.comp (indP (const 0) r)
    (list_cons.comp (indP (const 1) b)
    (list_cons.comp (fdP (const 0) (const 1) r)
    (list_cons.comp (fdP (const 1) (const 2) b)
    (list_cons.comp (fdP (const 0) r (const 1))
    (list_cons.comp (fdP (const 0) t (const 2))
    (list_cons.comp (fdP r (const 4) t)
    (list_cons.comp (fdP (const 3) b t)
    (const [])))))))))
theorem linkP : Primrec link :=
  fdP ((labelP 5).comp (fst.comp snd)) ((labelP 6).comp fst) ((labelP 7).comp (snd.comp snd))
theorem rawP : Primrec₂ raw :=
  (list_append.comp
    (list_append.comp (const initA) (list_flatMap (list_range.comp fst) (colsP.comp snd).to₂))
    (list_map snd (linkP.comp snd).to₂)).to₂
theorem chainP (d z s j : ℕ) : Primrec (chain d z s j) := by
  have a : Primrec (fun n : ℕ => d+n) := nat_add.comp (const d) .id
  exact list_cons.comp (const (0,z,d)) (list_cons.comp ((const j).pair (a.pair (succ.comp a)))
    (list_map list_range ((const s).pair ((a.comp snd).pair (succ.comp (a.comp snd)))).to₂))
def sides (m : ℕ) (l : List ℕ) := encodeList (l.map fun i => encodeNat (min i m))
theorem sideP : Primrec₂ sides :=
  (listP.comp (list_map snd (natP.comp (nat_min.comp snd (fst.comp fst))).to₂)).to₂
def bitsA (m : ℕ) (p : Raw) :=
  p.1 :: pair (sides m p.2.1) (sides m p.2.2)
theorem bitsP : Primrec₂ bitsA :=
  (list_cons.comp (fst.comp snd) (pairP.comp
    (sideP.comp fst (fst.comp (snd.comp snd))) (sideP.comp fst (snd.comp (snd.comp snd))))).to₂
theorem bitsEq (m : ℕ) (p : Raw) : bitsA m p = encodeAtom (castA m p) := by
  simp [bitsA,encodeAtom,sides,castA,List.map_map,Function.comp_def,ix]
theorem dbP {N a b : ℕ → ℕ} {e : ℕ → List Eqn}
    (hn : Primrec N) (he : Primrec e) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun n => encode (db (N n) (e n) (a n) (b n))) := by
  have sm : Primrec (fun n => size (N n)) := (labelP 7).comp hn
  have ra : Primrec (fun n => R (a n)) := (labelP 5).comp ha
  have rb : Primrec (fun n => R (b n)) := (labelP 5).comp hb
  have p := pairP.comp (natP.comp (succ.comp sm)) (pairP.comp
    (listP.comp (list_map (rawP.comp hn he) (bitsP.comp (sm.comp fst) snd).to₂))
    (bitsP.comp sm (fdP ra ra rb)))
  apply p.of_eq
  intro n
  simp [db,encode,bitsEq,List.map_map,Function.comp_def]
theorem makeP (l) : Primrec (fun n => encode (make l n)) := by
  have a := nat_add.comp (const (names l).length) Primrec.id
  exact dbP (nat_add.comp a (const 2))
    (list_append.comp (const (eqs l)) (chainP _ _ _ _)) (succ.comp a) (const _)
end Three
open Three Boundless.Problems.Curated.FdIndependenceImplication
theorem BR.disproof : ¬ (Boundless.Problems.Curated.FdIndependenceImplication.Goal) := by
  intro h
  obtain ⟨l,hl⟩ := bridge
  obtain ⟨f,hf,he⟩ := ComputablePred.computable_iff.mp h.2
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨_,hf.comp ((makeP l).comp Primrec.encode).to_comp,?_⟩
  funext c
  apply propext
  have hn := hl (Encodable.encode c)
  rw [halts,Denumerable.ofNat_encode] at hn
  refine hn.trans ?_
  rw [← show _ ↔ f (encode (make l (Encodable.encode c))) = true from
    Iff.of_eq (congrFun he (encode (make l (Encodable.encode c))))]
  exact ⟨fun a => ⟨_,rfl,a⟩,fun ⟨_,b,d⟩ => encodeInj b ▸ d⟩
theorem BR.solution : ¬ (Boundless.Problems.Curated.FdIndependenceImplication.Goal) := by
  exact BR.disproof
