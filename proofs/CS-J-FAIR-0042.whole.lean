import Boundless.Problems.Curated.CS_J_FAIR_0042

/- CS-J-FAIR-0042. Bin Huang (@benny108), assisted by OpenAI Codex. -/
noncomputable section
namespace Boundless.Curated.CS_J_FAIR_0042.Proof
open Rule
variable {G : Type}

inductive Dir where
  | up | down | flat
  deriving DecidableEq
open Dir

def rev : Dir → Dir
  | up => down
  | down => up
  | flat => flat

def dir (x : ℝ) := if x < 0 then down else if 0 < x then up else flat

theorem opposite (x y : ℝ) (e : x+y=0) : dir x = rev (dir y) := by
  unfold dir
  split_ifs <;> first | rfl | linarith

theorem parallel {x y z w : ℝ} (hx : 0 < x) (hz : 0 < z) (h : x*w = y*z) :
    dir (y-x) = dir (w-z) := by
  have eq : dir ((y-x)*z) = dir ((w-z)*x) := congrArg dir (by linarith)
  have scale (u v : ℝ) (hv : 0 < v) : dir (u*v) = dir u := by
    have b : u*v < 0 ↔ u < 0 := by simpa using (show u*v < 0*v ↔ u < 0 from mul_lt_mul_iff_left₀ hv)
    have a : 0 < u*v ↔ 0 < u := by simpa using (show 0*v < u*v ↔ 0 < u from mul_lt_mul_iff_left₀ hv)
    simp only [dir,b,a]
  rwa [scale _ _ hz,scale _ _ hx] at eq

def check (a b c d : Dir) : Rule → Bool
  | D => a == rev b && c == rev d
  | A => a == rev d && b == rev c
  | E => a == c
  | F => b == d
  | P => a == b
  | N => c == d
  | T => b == c

def mask (a b c d : Dir) :=
  ({D,A,E,F,P,N,T} : Finset Rule).filter fun r => check a b c d r = true

theorem restrict {x y : Table} {p q : ℝ} (hx : valid p x) (hy : valid q y)
    {S : Finset Rule} (e : ∀ r ∈ S, agrees x y r) :
    S ⊆ mask (dir (y.a-x.a)) (dir (y.b-x.b)) (dir (y.c-x.c)) (dir (y.d-x.d)) := by
  obtain ⟨a,b,c,d,h,k⟩ := hx
  obtain ⟨_,_,_,_,u,v⟩ := hy
  intro r hr
  refine Finset.mem_filter.mpr ⟨by cases r <;> simp,?_⟩
  have z := e r hr
  cases r <;> simp only [agrees] at z <;> simp only [check,Bool.and_eq_true,beq_iff_eq]
  · constructor <;> apply opposite <;> linarith
  · constructor <;> apply opposite <;> linarith
  · exact parallel a c z
  · exact parallel b d z
  · exact parallel a b z
  · exact parallel c d z
  exact parallel b c z

theorem different {u v w z : ℝ} (h : u+v+w+z=0) (ne : u+w ≠ 0) :
    ¬ (dir u = dir v ∧ dir v = dir w ∧ dir w = dir z) := by
  have upEq (a : ℝ) : dir a = up ↔ 0 < a := by
    unfold dir; split_ifs <;> simp_all; linarith
  have dnEq (a : ℝ) : dir a = down ↔ a < 0 := by
    unfold dir; split_ifs <;> simp_all
  rintro ⟨a,b,c⟩
  have l (s : Dir) : dir z = s → dir u = s ∧ dir v = s ∧ dir w = s ∧ dir z = s :=
    fun e => by rw [a,b,c,e]; simp
  cases f : dir z with
  | up => have t := l _ f; simp only [upEq] at t; linarith
  | down => have t := l _ f; simp only [dnEq] at t; linarith
  | flat =>
    have e (x : ℝ) (g : dir x = flat) : x=0 := by unfold dir at g; split_ifs at g; linarith
    exact ne (by rw [e _ (l _ f).1,e _ (l _ f).2.2.1,add_zero])

theorem noCoin {x y : Table} {p q : ℝ} (hx : valid p x) (hy : valid q y)
    (ne : q ≠ p) (sk : skill x) (ha : agrees x y D) (he : agrees x y E) (hf : agrees x y F) :
    False := by
  simp only [agrees] at ha he hf
  obtain ⟨_,_,_,_,u,v⟩ := hx
  obtain ⟨_,_,_,_,s,t⟩ := hy
  have a : x.a*q = y.a*p := by rw [← u,← s]; linarith
  have b : x.b*(1-q) = y.b*(1-p) := by rw [← v,← t]; linarith
  have e : (q-p)*(x.a*(1-p)-x.b*p) = 0 := by
    linear_combination (1-p)*a + p*b - p*(1-p)*ha
  have z := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne)
  rw [← v,← u] at z
  unfold skill at sk
  linarith

end Boundless.Curated.CS_J_FAIR_0042.Proof

namespace Boundless.Curated.CS_J_FAIR_0042.Proof
open Rule
variable {G : Type}

set_option maxHeartbeats 1600000 in
theorem checkCases (a b c d : Dir) :
    (a=b ∧ b=c ∧ c=d) ∨ covered (mask a b c d) ∨ mask a b c d ⊆ {D,A,E,F} := by
  unfold covered
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem subCovered {S R : Finset Rule} (h : S ⊆ R) (u : covered R) : covered S := by
  rcases u with e|e|e|e|e|e|e|e|e|e|e|e
  all_goals
    unfold covered
    repeat' first | exact h.trans e | exact Or.inl (h.trans e) | apply Or.inr

theorem upper {p : G → ℝ} {r : Bool} {S : Finset Rule} (ok : possible p r S) :
    (∀ i j, p i = p j) ∨ covered S ∨ (r = false ∧ S ⊆ {D,A,E,F}) := by
  obtain ⟨x,h,k,e⟩ := ok
  by_cases v : ∀ i j, p i = p j
  · exact Or.inl v
  right
  push Not at v
  obtain ⟨j,i,w⟩ := v
  have z := restrict (h i) (h j) (e i j)
  have u := h i
  have a := h j
  unfold valid at u a
  have ne := different (u:=(x j).a-(x i).a) (v:=(x j).b-(x i).b)
    (w:=(x j).c-(x i).c) (z:=(x j).d-(x i).d) (by linarith) (by intro l; apply w; linarith)
  rcases (checkCases _ _ _ _).resolve_left ne with f|f
  · exact Or.inl (subCovered z f)
  have l := z.trans f
  cases r with
  | false => exact Or.inr ⟨rfl,l⟩
  | true =>
    left
    by_cases d : D ∈ S
    · by_cases b : E ∈ S
      · have nf : F ∉ S := fun t => noCoin (h i) (h j) w (k rfl i)
          (e i j D d) (e i j E b) (e i j F t)
        apply Or.inl
        intro y hy
        have m := l hy
        simp only [Finset.mem_insert,Finset.mem_singleton] at m ⊢
        rcases m with rfl|rfl|rfl|rfl <;> simp_all
      apply Or.inr; apply Or.inl
      intro y hy
      have m := l hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at m ⊢
      rcases m with rfl|rfl|rfl|rfl <;> simp_all
    apply Or.inr; apply Or.inr; apply Or.inl
    intro y hy
    have m := l hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at m ⊢
    rcases m with rfl|rfl|rfl|rfl <;> simp_all

end Boundless.Curated.CS_J_FAIR_0042.Proof

namespace Boundless.Curated.CS_J_FAIR_0042.Proof
open Rule
variable {G : Type}

def mix (t p : ℝ) := (p-t)/(1-2*t)

structure Bounds (t p : ℝ) : Prop where
  pos : 0 < t
  p₀ : 0 < p
  q : 0 < 1-p
  a : 0 < p-t
  b : 0 < 1-p-t
  d : 0 < 1-2*t
  e : 0 < 1-p-t*p
  f : 0 < p-t*(1-p)
  g : 0 < 1-p-t*(p-t)
  h : 0 < p-t^2
  i : 0 < 1-p-t^2
  j : 0 < p*(1-p)-t^2
  k : 0 < t-t^2*(p-t)
  l : 0 < 1-p-t^2*(p-t)
  m : 0 < t^2
  u : 0 < 1-t
  v : 0 < 1-t^2
  w : 0 < t*(p-t)
  z : 0 < t^2*(p-t)
  r : 0 < (1-t)*p
  s : 0 < (1-t)*(1-p)
  x : 0 < mix t p
  y : 0 < 1-mix t p
  eq : (1-2*t)*mix t p = p-t

theorem bound {t p : ℝ} (ht : 0 < t) (hp : t < p) (hq : t < 1-p) : Bounds t p := by
  have u : 0 < 1-t := by linarith
  have a := sub_pos.mpr hp
  have b := sub_pos.mpr hq
  have v : 0 < 1-t^2 := by nlinarith
  have d : 0 < 1-2*t := by linarith
  have r : 0 < p := ht.trans hp
  have s : 0 < 1-p := ht.trans hq
  have z := pow_pos ht 2
  have f := mul_pos ht a
  have k : 0 < t-t^2*(p-t) := by nlinarith [mul_pos z s,pow_pos ht 3]
  refine ⟨ht,r,s,a,b,d,?_,?_,?_,?_,?_,?_,k,?_,z,u,v,f,mul_pos z a,mul_pos u r,
    mul_pos u s,div_pos a d,?_,mul_div_cancel₀ _ d.ne'⟩
  · nlinarith [mul_pos ht s]
  · nlinarith [mul_pos ht r]
  · nlinarith [mul_pos ht s]
  · nlinarith
  · nlinarith
  · nlinarith [mul_pos a s,mul_pos ht b]
  · linarith
  exact sub_pos.mpr ((div_lt_one d).mpr (by linarith))

def builds (S : Finset Rule) (f : ℝ → ℝ → Table) : Prop :=
  (∀ t p, Bounds t p → valid p (f t p) ∧ skill (f t p)) ∧
  ∀ t p q r, r ∈ S → agrees (f t p) (f t q) r

end Boundless.Curated.CS_J_FAIR_0042.Proof

namespace Boundless.Curated.CS_J_FAIR_0042.Proof
open Rule
variable {G : Type}
def tabDAE (t p : ℝ) : Table := ⟨p/2,(1-t-p)/2,p/2,(1+t-p)/2⟩

theorem buildDAE : builds {D,A,E} tabDAE := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabDAE]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.pos,h.a,h.b]
    simp only [skill,tabDAE]
    have val : 0 < p*t/2 := by linarith [mul_pos h.p₀ h.pos]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> simp only [agrees,tabDAE] <;> ring

def tabDAF (t p : ℝ) : Table := ⟨(p+t)/2,(1-p)/2,(p-t)/2,(1-p)/2⟩

theorem buildDAF : builds {D,A,F} tabDAF := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabDAF]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.pos,h.a,h.b]
    simp only [skill,tabDAF]
    have val : 0 < (1-p)*t/2 := by linarith [mul_pos h.q h.pos]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> simp only [agrees,tabDAF] <;> ring

def tabAEF (_ : ℝ) (p : ℝ) : Table := ⟨3*p/4,(1-p)/4,p/4,3*(1-p)/4⟩

theorem buildAEF : builds {A,E,F} tabAEF := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabAEF]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.p₀,h.q]
    simp only [skill,tabAEF]
    have val : 0 < p*(1-p)/2 := by linarith [mul_pos h.p₀ h.q]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> simp only [agrees,tabAEF] <;> ring

def tabAPN (t p : ℝ) : Table := ⟨(1-t)*mix t p,t*mix t p,t*(1-mix t p),(1-t)*(1-mix t p)⟩

theorem buildAPN : builds {A,P,N} tabAPN := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabAPN]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [mul_pos h.pos h.x,mul_pos h.pos h.y,mul_pos h.u h.x,mul_pos h.u h.y,h.eq]
    simp only [skill,tabAPN]
    have val : 0 < (1-2*t)*mix t p*(1-mix t p) := by linarith [mul_pos (mul_pos h.d h.x) h.y]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> simp only [agrees,tabAPN] <;> ring

def tabEPT (t p : ℝ) : Table := ⟨(1-t)*p,t*p,t*p,1-p-t*p⟩

theorem buildEPT : builds {E,P,T} tabEPT := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabEPT]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.r,h.e,mul_pos h.pos h.p₀]
    simp only [skill,tabEPT]
    have val : 0 < p*(1-p-t) := by linarith [mul_pos h.p₀ h.b]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> simp only [agrees,tabEPT] <;> ring

def tabFNT (t p : ℝ) : Table := ⟨p-t*(1-p),t*(1-p),t*(1-p),(1-t)*(1-p)⟩

theorem buildFNT : builds {F,N,T} tabFNT := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabFNT]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.s,h.f,mul_pos h.pos h.q]
    simp only [skill,tabFNT]
    have val : 0 < (1-p)*(p-t) := by linarith [mul_pos h.q h.a]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> simp only [agrees,tabFNT] <;> ring

end Boundless.Curated.CS_J_FAIR_0042.Proof

namespace Boundless.Curated.CS_J_FAIR_0042.Proof
open Rule
variable {G : Type}
def tabDP (t p : ℝ) : Table := ⟨t,t^2,p-t,1-p-t^2⟩

theorem buildDP : builds {D,P} tabDP := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabDP]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.pos,h.m,h.a,h.i]
    simp only [skill,tabDP]
    have val : 0 < t*(1-p-t*p) := by linarith [mul_pos h.pos h.e]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl <;> simp only [agrees,tabDP]

def tabDN (t p : ℝ) : Table := ⟨p-t^2,1-p-t,t^2,t⟩

theorem buildDN : builds {D,N} tabDN := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabDN]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.pos,h.m,h.b,h.h]
    simp only [skill,tabDN]
    have val : 0 < t*(p-t*(1-p)) := by linarith [mul_pos h.pos h.f]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl <;> simp only [agrees,tabDN]; ring

def tabDT (t p : ℝ) : Table := ⟨t-t^2*(p-t),t^2*(p-t),(1+t^2)*(p-t),1-p-t^2*(p-t)⟩

theorem buildDT : builds {D,T} tabDT := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabDT]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.z,h.a,h.k,h.l]
    simp only [skill,tabDT]
    have val : 0 < t*(1-p-t*(p-t)) := by linarith [mul_pos h.pos h.g]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl <;> simp only [agrees,tabDT] <;> ring

def tabAT (t p : ℝ) : Table := ⟨p-t^2,t^2,t^2,1-p-t^2⟩

theorem buildAT : builds {A,T} tabAT := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabAT]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.h,h.m,h.i]
    simp only [skill,tabAT]
    have val : 0 < p*(1-p)-t^2 := by linarith [h.j]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl <;> simp only [agrees,tabAT]; ring

def tabEN (t p : ℝ) : Table := ⟨(1-t^2)*p,1-p-t*p,t^2*p,t*p⟩

theorem buildEN : builds {E,N} tabEN := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabEN]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.e,mul_pos h.v h.p₀,mul_pos h.m h.p₀,mul_pos h.pos h.p₀]
    simp only [skill,tabEN]
    have val : 0 < t*p*(p-t*(1-p)) := by linarith [mul_pos (mul_pos h.pos h.p₀) h.f]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl <;> simp only [agrees,tabEN] <;> ring

def tabFP (t p : ℝ) : Table := ⟨t*(1-p),t^2*(1-p),p-t*(1-p),(1-t^2)*(1-p)⟩

theorem buildFP : builds {F,P} tabFP := by
  constructor
  · intro t p h
    constructor
    · simp only [valid,tabFP]
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      all_goals linarith only [h.f,mul_pos h.v h.q,mul_pos h.m h.q,mul_pos h.pos h.q]
    simp only [skill,tabFP]
    have val : 0 < t*(1-p)*(1-p-t*p) := by linarith [mul_pos (mul_pos h.pos h.q) h.e]
    linarith
  intro t p q r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl <;> simp only [agrees,tabFP] <;> ring

end Boundless.Curated.CS_J_FAIR_0042.Proof

namespace Boundless.Curated.CS_J_FAIR_0042.Proof
open Rule
variable {G : Type}

theorem shared [Fintype G] [Nonempty G] {p : G → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) : ∃ t, ∀ i, Bounds t (p i) := by
  let l := fun i => min (p i) (1-p i)
  obtain ⟨i,_,u⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  have h : 0 < l i := lt_min (hp i).1 (sub_pos.mpr (hp i).2)
  refine ⟨l i / 2,fun j => ?_⟩
  have v : l i / 2 < l j := lt_of_lt_of_le (by linarith) (u j (Finset.mem_univ _))
  exact bound (by linarith) (lt_min_iff.mp v).1 (lt_min_iff.mp v).2

theorem realize {p : G → ℝ} {t : ℝ} {S R : Finset Rule} {f : ℝ → ℝ → Table}
    (r : Bool) (h : ∀ i, Bounds t (p i)) (u : S ⊆ R) (w : builds R f) : possible p r S :=
  ⟨fun i => f t (p i),fun i => (w.1 t _ (h i)).1,fun _ i => (w.1 t _ (h i)).2,
    fun i j a ha => w.2 t (p i) (p j) a (u ha)⟩

theorem lower [Fintype G] [Nonempty G] {p : G → ℝ} (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1)
    (r : Bool) (S : Finset Rule)
    (e : (∀ i j, p i = p j) ∨ covered S ∨ (r = false ∧ S ⊆ {D,A,E,F})) :
    possible p r S := by
  obtain ⟨t,h⟩ := shared hp
  rcases e with all|u|⟨rfl,k⟩
  · refine ⟨fun i => tabAEF t (p i),fun i => (buildAEF.1 t _ (h i)).1,
      fun _ i => (buildAEF.1 t _ (h i)).2,?_⟩
    intro i j b _
    simp only [all i j]
    cases b <;> rfl
  · rcases u with l|l|l|l|l|l|l|l|l|l|l|l
    · exact realize r h l buildDAE
    · exact realize r h l buildDAF
    · exact realize r h l buildAEF
    · exact realize r h l buildAPN
    · exact realize r h l buildEPT
    · exact realize r h l buildFNT
    · exact realize r h l buildDP
    · exact realize r h l buildDN
    · exact realize r h l buildDT
    · exact realize r h l buildAT
    · exact realize r h l buildEN
    · exact realize r h l buildFP
  let x : G → Table := fun i => ⟨p i / 2,(1-p i)/2,p i/2,(1-p i)/2⟩
  refine ⟨x,?_,by simp,?_⟩
  · intro i
    have a := hp i
    simp only [valid,x]
    repeat' apply And.intro
    all_goals linarith [a.1,a.2]
  intro i j b hb
  have e := k hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at e
  rcases e with rfl|rfl|rfl|rfl <;> simp only [agrees,x] <;> ring

end Boundless.Curated.CS_J_FAIR_0042.Proof

namespace Boundless.Curated.CS_J_FAIR_0042.Proof
open Rule
variable {G : Type}

namespace Slack

def positiveRate (p t f : ℝ) := p*t + (1-p)*f

def achievable (p : G → ℝ) (a j e d : ℝ) : Prop :=
  ∃ t f : G → ℝ, (∀ i, a ≤ f i ∧ f i + j ≤ t i ∧ t i ≤ 1-a) ∧
    ∀ i k, t i - t k ≤ e ∧ f i - f k ≤ e ∧
      positiveRate (p i) (t i) (f i) - positiveRate (p k) (t k) (f k) ≤ d

theorem exactGap (p : G → ℝ) (l h : G) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ext : ∀ i, p l ≤ p i ∧ p i ≤ p h)
    (a j e d : ℝ) (_ha : 0 ≤ a) (hj : 0 ≤ j) (he : 0 ≤ e) (hd : 0 ≤ d)
    (fit : 2*a+j ≤ 1) :
    achievable p a j e d ↔ j*(p h-p l) ≤ d + min e (1-2*a-j) := by
  constructor
  · rintro ⟨t,f,b,c⟩
    have ht := (b h).2.1
    have hf := (b l).2.1
    have low := (b h).1
    have high := (b l).2.2
    obtain ⟨r,s,_⟩ := c l h
    have v := (c h l).2.2
    unfold positiveRate at v
    have z : j*(p h-p l) ≤ d + e := by
      have k := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (ext l).2)
      have z1 := mul_le_mul_of_nonneg_left r (hp l).1
      have z2 := mul_le_mul_of_nonneg_left s (sub_nonneg.mpr (hp l).2)
      linarith
    have y : j*(p h-p l) ≤ d + (1-2*a-j) := by
      have z1 := mul_le_mul_of_nonneg_left ht (hp h).1
      have z2 := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr (hp l).2)
      linarith
    rcases le_total e (1-2*a-j) with r|r
    · rwa [min_eq_left r]
    rwa [min_eq_right r]
  intro cap
  let b := min e (1-2*a-j)
  have hb : 0 ≤ b := le_min he (by linarith)
  have u : b ≤ e := min_le_left _ _
  have v : b ≤ 1-2*a-j := min_le_right _ _
  let shift := fun i => min b (j*(p h - p i))
  have bound (i : G) : 0 ≤ shift i ∧ shift i ≤ b :=
    ⟨le_min hb (mul_nonneg hj (sub_nonneg.mpr (ext i).2)),min_le_left _ _⟩
  let f := fun i => a + shift i
  let t := fun i => f i + j
  have hi (i : G) : positiveRate (p i) (t i) (f i) ≤ a + j*p h := by
    unfold positiveRate t f
    have r : shift i ≤ j*(p h-p i) := min_le_right _ _
    linarith
  have lo (i : G) : a + j*p h - d ≤ positiveRate (p i) (t i) (f i) := by
    unfold positiveRate t f shift
    change j*(p h-p l) ≤ d+b at cap
    rcases le_total b (j*(p h-p i)) with r|r
    · rw [min_eq_left r]
      linarith [mul_le_mul_of_nonneg_left (ext i).1 hj]
    rw [min_eq_right r]
    linarith
  refine ⟨t,f,?_,?_⟩
  · intro i
    exact ⟨le_add_of_nonneg_right (bound i).1,le_rfl,by unfold t f; linarith [(bound i).2]⟩
  intro i k
  refine ⟨?_,?_,by linarith [hi i,lo k]⟩
  · unfold t f; linarith [(bound i).2,(bound k).1]
  unfold f; linarith [(bound i).2,(bound k).1]

end Slack

end Boundless.Curated.CS_J_FAIR_0042.Proof

open Boundless.Curated.CS_J_FAIR_0042
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0042.OpenProblem := by
  intro G _ size p hp r S
  have : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  exact ⟨Proof.upper,Proof.lower hp r S⟩
#print axioms BR.solution
