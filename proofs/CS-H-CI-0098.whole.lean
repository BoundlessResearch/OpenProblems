import Boundless.Problems.Curated.CS_H_CI_0098
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-H-CI-0098.
namespace Boundless.Curated.CS_H_CI_0098
def spaced (P : Nat → Prop) (d : Nat) :=
  ∀ i j, P i → P j → i < j → i+d ≤ j

def fixed (xs : List V) (k : Nat) :=
  ∀ s t, Feasible xs k s → Feasible xs k t → s = t

theorem fill (xs : List V) (k : Nat) (h : k ≤ xs.length) : ∃ s, Feasible xs k s := by
  induction xs generalizing k with
  | nil => have : k = 0 := by simpa using h
           subst k; exact ⟨_, .nil⟩
  | cons x xs ih =>
    cases k with
    | zero => obtain ⟨_,hs⟩ := ih 0 (Nat.zero_le _); exact ⟨_, .skip x hs⟩
    | succ k => obtain ⟨_,hs⟩ := ih k (by simpa using h); exact ⟨_, .take x hs⟩

theorem bound {xs k s} (h : Feasible xs k s) : k ≤ xs.length := by
  induction h <;> simp_all <;> omega

theorem same (xs : List V) (k : Nat) (lo : 0 < k) (hi : k < xs.length)
    (h : fixed xs k) : ∃ v, ∀ x ∈ xs, x = v := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    refine ⟨x, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hy
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨s,hs⟩ := fill (l++r) k (by simp at hi ⊢; omega)
      have ins : ∀ (a b : List V) (n : Nat) (u : V), Feasible (a++b) n u →
          Feasible (a++y::b) n u ∧ Feasible (a++y::b) (n+1) (add y u) := by
        intro a
        induction a with
        | nil => intro b n u f; exact ⟨.skip y f, .take y f⟩
        | cons z a ih =>
          intro b n u f
          simp only [List.cons_append] at *
          cases f with
          | skip _ g => exact ⟨.skip z (ih _ _ _ g).1, .skip z (ih _ _ _ g).2⟩
          | take _ g =>
            refine ⟨.take z (ih _ _ _ g).1, ?_⟩
            rw [show ∀ w, add y (add z w) = add z (add y w) from by
              intro w; funext i; simp [add]; omega]
            exact .take z (ih _ _ _ g).2
      obtain ⟨f,g⟩ := ins l r k s hs
      have e := h _ _ (.skip x g) (.take x f)
      funext i
      have ee := congrFun e i; simp [add] at ee; omega

def can : Nat → List V → Nat → Prop
  | 0,xs,k => fixed xs k
  | t+1,xs,k => fixed xs k ∨ ∃ (l r : List V) (x : V), xs = l++x::r ∧
    (k ≤ (l++r).length → can t (l++r) k) ∧
    (0 < k → can t (l++r) (k-1))

theorem enough (xs : List V) (v : V) (k : Nat) (h : cost xs v = 0) : fixed xs k := by
  classical
  have f : ∀ (a : List V) (n : Nat) (s : V), Feasible a n s → cost a v = 0 →
      ∀ i, s i = n * v i := by
    intro a n s g
    induction g with
    | nil => simp [zero]
    | skip x _ ih => simp [cost,List.countP_cons] at *; grind
    | take x _ ih =>
      simp [cost,List.countP_cons,add,Int.add_mul] at *
      grind
  intro s t a b
  funext i
  exact (f xs k s a h i).trans (f xs k t b h i).symm

theorem necessary (t : Nat) (xs : List V) (k : Nat) (lo : 0 < k) (hi : k < xs.length)
    (h : can t xs k) : ∃ v, cost xs v ≤ t := by
  classical
  have stop : ∀ (a : List V) (n u : Nat), 0 < n → n < a.length → fixed a n → ∃ v, cost a v ≤ u := by
    intro a n u h1 h2 g
    obtain ⟨v,hv⟩ := same a n h1 h2 g
    refine ⟨v, ?_⟩
    clear g h2
    induction a with
    | nil => simp [cost]
    | cons x a ih =>
      simp only [List.forall_mem_cons] at hv
      specialize ih hv.2
      simp [cost,hv.1] at ih ⊢; exact ih
  induction t generalizing xs k with
  | zero => exact stop _ _ _ lo hi h
  | succ t ih =>
    rw [can] at h
    rcases h with g | ⟨l,r,x,rfl,a,b⟩
    · exact stop _ _ _ lo hi g
    simp only [List.length_append,List.length_cons] at *
    by_cases small : l.length + r.length ≤ 1
    · refine ⟨x, ?_⟩
      unfold cost
      rw [List.countP_append,List.countP_cons]
      simp
      exact Nat.le_trans (Nat.add_le_add (List.countP_le_length ..) (List.countP_le_length ..)) (by omega)
    have step : ∃ v, cost (l++r) v ≤ t := by
      by_cases lt : k < l.length + r.length
      · exact ih _ k lo (by simp; omega) (a (by omega))
      · exact ih _ (k-1) (by omega) (by simp; omega) (b lo)
    obtain ⟨v,hv⟩ := step
    refine ⟨v, ?_⟩
    simp only [cost,List.countP_append,List.countP_cons] at hv ⊢
    split <;> omega

theorem known (xs : List V) (v : V) (P : Nat → Prop) (d : Nat)
    (h : cost xs v = 0) (gap : spaced P d) (sm : xs.length < d) : settled xs P := by
  intro i j s u a b f g
  have hi := bound f
  have hj := bound g
  have eq : i = j := by
    have := gap i j a b
    have := gap j i b a
    omega
  subst j
  exact enough xs v i h _ _ f g

theorem plan (t : Nat) (xs : List V) (v : V) (P : Nat → Prop) (d : Nat)
    (pos : 0 < d) (gap : spaced P d) (sm : xs.length < d+t) (h : cost xs v ≤ t) :
    audit t xs P := by
  classical
  induction t generalizing xs P with
  | zero => exact known xs v P d (by omega) gap (by omega)
  | succ t ih =>
    rw [audit]
    by_cases short : xs.length < d ∧ cost xs v = 0
    · exact Or.inl (known xs v P d short.2 gap short.1)
    have pick : ∃ (l r : List V) (x : V), xs = l++x::r ∧ cost (l++r) v ≤ t := by
      by_cases z : cost xs v = 0
      · cases xs with
        | nil => simp [pos,z] at short
        | cons x xs =>
          refine ⟨[],xs,x,rfl,?_⟩
          simp only [cost,List.countP_cons,List.nil_append] at z ⊢
          split at z <;> omega
      have other : ∃ x ∈ xs, x ≠ v := by
        apply Classical.byContradiction
        intro no
        have f : ∀ x ∈ xs, x = v := fun x hx => Classical.byContradiction fun ne => no ⟨x,hx,ne⟩
        clear no
        apply z
        clear h z short sm
        induction xs with
        | nil => rfl
        | cons x xs i =>
          simp only [List.forall_mem_cons] at f
          specialize i f.2
          simp [cost,f.1] at i ⊢
          exact i
      obtain ⟨x,hx,ne⟩ := other
      obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
      have b : cost (l++r) v ≤ t := by
        simp [cost,List.countP_append,ne] at h ⊢
        omega
      exact ⟨l,r,x,rfl,b⟩
    obtain ⟨l,r,x,rfl,b⟩ := pick
    have len : (l++r).length < d+t := by simp at sm ⊢; omega
    refine Or.inr ⟨l,r,x,rfl,ih _ P gap len b,ih _ _ ?_ len b⟩
    intro i j a c lt
    have := gap (i+1) (j+1) a c (by omega)
    omega

theorem restrictCount (t : Nat) (xs : List V) (P : Nat → Prop) (k : Nat)
    (a : P k) (g : audit t xs P) : can t xs k := by
  induction t generalizing xs P k with
  | zero => exact fun s u => (show settled xs P from g) k k s u a a
  | succ t ih =>
    rw [audit] at g
    rw [can]
    rcases g with f | ⟨l,r,x,rfl,u,v⟩
    · exact Or.inl (fun s w => f k k s w a a)
    refine Or.inr ⟨l,r,x,rfl,fun _ => ih _ P k a u,fun pos => ?_⟩
    exact ih _ (fun n => P (n+1)) (k-1) (by simpa [Nat.sub_add_cancel pos] using a) v


def c0 : Setting := ⟨false,false,false,false,false⟩
def signs (xs : List V) := ∀ x ∈ xs, x c0 = 1 ∨ x c0 = -1

theorem uniqueCount (xs : List V) (P : Nat → Prop) (i j : Nat)
    (s : signs xs) (a : P i) (b : P j) (lt : i < j) (le : j ≤ xs.length)
    (eq : settled xs P) (uni : ∃ v, ∀ x ∈ xs, x = v) : False := by
  obtain ⟨v,hv⟩ := uni
  have sv : v c0 = 1 ∨ v c0 = -1 := by
    cases xs with
    | nil => simp at le; omega
    | cons x l => rw [← hv x (by simp)]; exact s x (by simp)
  have f : ∀ l n u, Feasible l n u → (∀ x ∈ l, x = v) → u c0 = n * v c0 := by
    intro l n u g
    induction g with
    | nil => simp [zero]
    | skip x _ ih => intro h; exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    | take x _ ih =>
      intro h
      specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rw [h x (by simp)]
      simp [add,ih,Int.add_mul]
      omega
  obtain ⟨u,g⟩ := fill xs i (by omega)
  obtain ⟨w,h⟩ := fill xs j le
  have := eq i j u w a b g h
  subst w
  have z := f xs i u g hv
  have y := f xs j u h hv
  rcases sv with e | e <;> simp [e] at z y <;> omega

theorem uniform (xs : List V) (P : Nat → Prop) (i : Nat) (a : P i)
    (lo : 0 < i) (hi : i < xs.length) (g : settled xs P) :
    ∃ v, ∀ x ∈ xs, x = v :=
  same xs i lo hi (fun u w => g i i u w a a)

theorem spacing (t : Nat) (xs : List V) (P : Nat → Prop) (i j : Nat)
    (s : signs xs) (a : P i) (b : P j) (lt : i < j) (le : j ≤ xs.length)
    (g : audit t xs P) : xs.length + i < j + t ∨
      (t = 0 ∧ i = 0 ∧ j = xs.length ∧ ¬ ∃ v, ∀ x ∈ xs, x = v) := by
  induction t generalizing xs P i j with
  | zero =>
    have nu := uniqueCount xs P i j s a b lt le g
    have hi : i = 0 := by
      by_cases h : 0 < i
      · exact (nu (uniform xs P i a h (by omega) g)).elim
      omega
    have hj : j = xs.length := by
      by_cases h : j < xs.length
      · exact (nu (uniform xs P j b (by omega) h g)).elim
      omega
    exact Or.inr ⟨rfl,hi,hj,nu⟩
  | succ t ih =>
    rw [audit] at g
    rcases g with stop | ⟨l,r,x,rfl,u,v⟩
    · have nu := uniqueCount xs P i j s a b lt le stop
      by_cases h : 0 < i
      · exact (nu (uniform xs P i a h (by omega) stop)).elim
      by_cases k : j < xs.length
      · exact (nu (uniform xs P j b (by omega) k stop)).elim
      omega
    have ss : signs (l++r) := by
      intro y hy
      exact s y (by simp at hy ⊢; grind)
    have len : (l++x::r).length = (l++r).length + 1 := by simp; omega
    have big (nu : ¬ ∃ v, ∀ y ∈ (l++r), y = v) : 1 < (l++r).length := by
      generalize l++r = m at *
      cases m with
      | nil => exact (nu ⟨zero,by simp⟩).elim
      | cons y m =>
        cases m with
        | nil => exact (nu ⟨y,by simp⟩).elim
        | cons => simp
    left
    by_cases fit : j ≤ (l++r).length
    · rcases ih _ P i j ss a b lt fit u with z | ⟨e,_,hj,nu⟩
      · omega
      subst t
      have := big nu
      exact (nu (uniform _ (fun k => P (k+1)) (j-1)
        (by simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using b) (by omega) (by omega) v)).elim
    cases i with
    | zero => omega
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rcases ih _ (fun k => P (k+1)) i j ss a b (by omega) (by omega) v with z | ⟨e,hi,_,nu⟩
        · omega
        subst t
        have := big nu
        exact (nu (uniform _ P (i+1) a (by omega) (by omega) u)).elim

end Boundless.Curated.CS_H_CI_0098
open Boundless.Curated.CS_H_CI_0098

theorem fullBudget  : ∀ (items : List Item) (P : Nat → Prop) (t : Nat),
    (∀ k, P k → k ≤ items.length) →
    (∃ j, P j ∧ 0 < j ∧ j < items.length) →
    (audit t (items.map shift) P ↔
      (∃ v, cost (items.map shift) v ≤ t) ∧
      ∀ i j, P i → P j → i < j → items.length + i < j + t) := by
  intro items P t valid inside
  obtain ⟨k,hk,lo,hi⟩ := inside
  have s : signs (items.map shift) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    unfold shift
    cases decision x c0 <;> cases proxy x <;> decide
  have len := List.length_map (f := shift) (as := items)
  constructor
  · intro g
    refine ⟨necessary _ _ k lo (by omega) (restrictCount _ _ _ _ hk g),?_⟩
    intro i j a b lt
    rcases spacing t _ P i j s a b lt (by rw [len]; exact valid j b) g with z | ⟨e,_,_,nu⟩
    · omega
    subst t
    exact (nu (uniform _ P k hk lo (by omega) g)).elim
  · rintro ⟨⟨v,hv⟩,gap⟩
    apply plan t _ v P (max 1 (items.length+1-t)) (by omega) _ (by omega) hv
    intro i j a b lt
    have := gap i j a b lt
    omega

theorem contrastZero (x : Item) : contrast x = zero ↔ ¬ sensitive x := by
  unfold sensitive
  rw [not_exists]
  constructor
  · intro e c
    have u := congrFun e c
    unfold contrast shift zero at u
    cases hc : decision x c <;> cases hb : decision x base <;>
      cases hp : proxy x <;> simp [hc,hb,hp,correct] at u ⊢
  · intro h
    funext c
    simp [contrast,shift,zero,Classical.byContradiction (h c)]

theorem freeAudit (xs : List V) (t : Nat) :
    audit t xs (fun _ => True) ↔ cost xs zero ≤ t := by
  classical
  have stop (ys : List V) : settled ys (fun _ => True) ↔ cost ys zero = 0 := by
    have empty (l : List V) : Feasible l 0 zero := by
      induction l with
      | nil => exact .nil
      | cons x l ih => exact .skip x ih
    induction ys with
    | nil =>
      simp only [settled,cost,List.countP_nil,iff_true]
      intro n m s u _ _ a b
      cases a; cases b; rfl
    | cons x l ih =>
      constructor
      · intro e
        have q := e 1 0 _ _ trivial trivial (.take x (empty l)) (empty _)
        have eq : x = zero := by
          funext c
          simpa [add,zero] using congrFun q c
        have z := ih.mp (fun n m a b _ _ f g => e n m a b trivial trivial (.skip x f) (.skip x g))
        simp [cost,eq] at z ⊢
        exact z
      · intro h
        have eq : x = zero := by
          apply Classical.byContradiction; intro ne
          simp [cost,ne] at h
        have z : cost l zero = 0 := by simpa [eq,cost] using h
        have all (n a) (f : Feasible (x::l) n a) : a = zero := by
          cases f with
          | skip _ g => exact ih.mpr z _ _ _ _ trivial trivial g (empty l)
          | take _ g =>
            rw [eq,ih.mpr z _ _ _ _ trivial trivial g (empty l)]
            funext c; simp [add,zero]
        exact fun n m a b _ _ f g => (all n a f).trans (all m b g).symm
  induction t generalizing xs with
  | zero => simp [audit,stop]
  | succ t ih =>
    rw [audit,stop]
    constructor
    · rintro (h|⟨l,r,x,rfl,h,_⟩)
      · omega
      have b := (ih _).mp h
      by_cases e : x = zero <;> simp [cost,List.countP_append,e] at b ⊢ <;> omega
    · intro h
      by_cases e : ∃ x ∈ xs, x ≠ zero
      · obtain ⟨x,hx,ne⟩ := e
        obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
        have b : cost (l++r) zero ≤ t := by
          simp [cost,List.countP_append,ne] at h ⊢
          omega
        exact .inr ⟨l,r,x,rfl,(ih _).mpr b,(ih _).mpr b⟩
      · left
        clear h
        induction xs with
        | nil => rfl
        | cons x xs i =>
          have eq : x = zero := Classical.byContradiction fun ne => e ⟨x,by simp,ne⟩
          have z := i (fun ⟨y,hy,ne⟩ => e ⟨y,List.mem_cons_of_mem _ hy,ne⟩)
          simpa [cost,eq] using z

theorem BR.solution : OpenProblem := by
  classical
  refine ⟨?_,fun panel P t => fullBudget (eligible panel) P t,?_,?_,?_,?_⟩
  · intro x
    cases h : x.verified <;> cases p : x.proxyOutcome <;>
      simp [expert,proxy,adjust,h,p]
  · intro panel t items
    rw [freeAudit]
    simp [cost,varying,List.countP_map,Function.comp_def,contrastZero]
  · intro x p f
    simp only [decision]
    cases e : x.veto p f <;> simp [adjust]
  · intro x f h
    simp [decision,adjust,h]
  · intro x p f h
    simp [decision,adjust,h]
    cases (x.reading p f).causesTreatment <;> simp
#print axioms BR.solution
