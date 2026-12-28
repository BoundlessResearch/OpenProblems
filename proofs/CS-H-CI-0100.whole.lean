import Boundless.Problems.Curated.CS_H_CI_0100
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-H-CI-0100.
namespace Boundless.Curated.CS_H_CI_0100
variable {n : Nat}
theorem scale {x y z : Rat} (p : 0≤z) (h : x≤y) : z*x≤z*y := by
  have := Rat.mul_nonneg p (show 0≤y-x by grind)
  grind

theorem pointBound (w s r x c D : Rat) (hw : 0≤w) (hs : 0≤s) (hr : 0≤r)
    (hc : 0≤c) (hD : 0≤D) (a : x≤c) (b : x≤D) :
    w*x ≤ r*(s*D)+c*max 0 (w-r*s) := by
  have m0 := scale hc (show 0≤max 0 (w-r*s) by grind)
  have m1 := scale hc (show w-r*s≤max 0 (w-r*s) by grind)
  have p := Rat.mul_nonneg hr hs
  have h := scale p b
  by_cases e : 0≤w-r*s
  · have := scale e a
    grind
  · have j := scale hw b
    have := scale hD (show w≤r*s by grind)
    grind

theorem mono (f g : Vector n) (h : ∀ i, f i≤g i) : total f≤total g := by
  unfold total
  induction List.finRange n with
  | nil => exact Rat.le_refl
  | cons i xs ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]; have := h i; grind

theorem plus (f g : Vector n) :
    total (fun i => f i+g i)=total f+total g := by
  unfold total
  induction List.finRange n with
  | nil => simp; grind
  | cons i xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem mult (c : Rat) (f : Vector n) : total (fun i => c*f i)=c*total f := by
  unfold total
  induction List.finRange n with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem pricePos {d : Study n} {w : Vector n} {r : Rat}
    (hw : ∀ i, 0≤w i) (pr : price d w r) : 0≤r := by
  rcases pr with e|⟨i,hi,rfl⟩
  · grind
  · have := Rat.div_mul_cancel (a:=w i) (show d.source i ≠ 0 by grind)
    have h := hw i
    by_cases q : w i/d.source i < 0
    · have := Rat.mul_lt_mul_of_pos_left q hi; grind
    · grind

theorem weights {d : Study n} (hd : valid d) (j i : Fin n) :
    0≤mix d (atom j) i := by
  have t := hd.2.2.2.2
  have := Rat.mul_nonneg (show 0≤1-d.contamination by have := t.2; grind) (hd.2.1.1.1 i)
  have := Rat.mul_nonneg t.1 (show 0≤atom j i by unfold atom; grind)
  unfold mix
  grind

def cost (d : Study n) (y : Surface n) (b : Bool) (i : Fin n) :=
  d.source i * distance (y b i) (d.generated b i)

theorem weakDual {d : Study n} (hd : valid d) (estimate : Rat) (b : Bool)
    (j : Fin n) (y : Surface n) (hy : calibrated d y) (r t : Rat)
    (pr : price d (mix d (atom j)) r) (pt : price d (mix d (atom j)) t) :
    bias d estimate b (atom j) y ≤ certificate d estimate b j r t := by
  let w := mix d (atom j)
  let m := d.generated
  let A := fun i => (1-m b i)*max 0 (w i-r*d.source i)
  let B := fun i => m (!b) i*max 0 (w i-t*d.source i)
  have hr := pricePos (weights hd j) pr
  have ht := pricePos (weights hd j) pt
  have dx (x z : Rat) : 0≤distance x z ∧ x-z≤distance x z ∧ z-x≤distance x z := by
    unfold distance; grind
  have point (i : Fin n) : w i*(y b i-y (!b) i) ≤
      w i*(m b i-m (!b) i) + r*cost d y b i + A i + t*cost d y (!b) i + B i := by
    have hw : 0≤w i := weights hd j i
    have a : unit (m b i) := hd.2.2.1 b i
    have c : unit (m (!b) i) := hd.2.2.1 (!b) i
    have e := hy.1 b i
    have f := hy.1 (!b) i
    unfold unit at a c e f
    have x := pointBound (w i) _ r (y b i-m b i) (1-m b i) _ hw (hd.1.1 i) hr
      (by grind) (dx (y b i) (m b i)).1 (by grind) (dx _ _).2.1
    have z := pointBound (w i) _ t (m (!b) i-y (!b) i) (m (!b) i) _ hw (hd.1.1 i) ht
      c.1 (dx (y (!b) i) (m (!b) i)).1 (by grind) (dx _ _).2.2
    unfold A B cost
    unfold m at *
    grind
  have sum := mono _ _ point
  simp only [plus,mult] at sum
  have ar := scale hr (show total (cost d y b) ≤ d.budget b from hy.2 b)
  have at' := scale ht (show total (cost d y (!b)) ≤ d.budget (!b) from hy.2 (!b))
  change contrast w y b - _ ≤ contrast w m b - _ + r*d.budget b + total A + t*d.budget (!b) + total B
  unfold contrast
  grind
end Boundless.Curated.CS_H_CI_0100

namespace Boundless.Curated.CS_H_CI_0100
variable {n : Nat}
theorem single (j : Fin n) (f : Vector n) :
    total (fun i => atom j i*f i) = f j := by
  have h (l : List (Fin n)) (nd : l.Nodup) :
      (l.map (fun i => atom j i*f i)).sum = if j ∈ l then f j else 0 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨ni,d⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.sum_cons,ih d]
      by_cases e : i=j
      · subst i; simp [atom,ni]; grind
      · simp [atom,e,Ne.symm e]; grind
  unfold total
  rw [h _ (List.nodup_finRange n),ite_eq_left (by simp)]

theorem affine (d : Study n) (e : Rat) (b : Bool) (v : Vector n) (hv : law v)
    (y : Surface n) :
    bias d e b v y = total (fun i => v i * bias d e b (atom i) y) := by
  let F := fun i => y b i - y (!b) i
  let c := (1-d.contamination)*total (fun i => d.nominal i*F i) - (if b then e else -e)
  have eq (u : Vector n) : bias d e b u y = c + d.contamination*total (fun i => u i*F i) := by
    have z (i : Fin n) : mix d u i*F i =
        (1-d.contamination)*(d.nominal i*F i)+d.contamination*(u i*F i) := by
      unfold mix; grind
    change total (fun i => mix d u i*F i) - _ = _
    simp only [z,plus,mult]
    unfold c
    grind
  have z (i : Fin n) : v i * bias d e b (atom i) y =
      c*v i + d.contamination*(v i*F i) := by
    rw [eq,single]; grind
  rw [eq]
  simp only [z,plus,mult,hv.2,Rat.mul_one]

theorem robustBound {d : Study n} (hd : valid d) (e : Rat) (b : Bool) (B : Rat)
    (cert : ∀ i, d.group i = true →
        ∃ r t, price d (mix d (atom i)) r ∧ price d (mix d (atom i)) t ∧
          certificate d e b i r t ≤ B)
    (v : Vector n) (y : Surface n) (hv : inGroup d v) (hy : calibrated d y) :
    bias d e b v y ≤ B := by
  rw [affine d e b v hv.1 y]
  have z : total (fun i => B*v i)=B := by rw [mult,hv.1.2,Rat.mul_one]
  refine Rat.le_trans (mono _ _ ?_) (show total (fun i => B*v i) ≤ B by rw [z]; grind)
  intro i
  cases g : d.group i with
  | false => rw [hv.2 i g]; simp
  | true =>
    obtain ⟨r,t,pr,pt,u⟩ := cert i g
    have := scale (hv.1.1 i) (Rat.le_trans (weakDual hd e b i y hy r t pr pt) u)
    grind
end Boundless.Curated.CS_H_CI_0100

namespace Boundless.Curated.CS_H_CI_0100
variable {n : Nat}

theorem best {α : Type} (l : List α) (P : α → Prop) (f : α → Rat) (a : α) (ha : P a) :
    ∃ b, P b ∧ ∀ i ∈ l, P i → f i ≤ f b := by
  induction l with
  | nil => exact ⟨a,ha,by simp⟩
  | cons i xs ih =>
    obtain ⟨b,hb,ub⟩ := ih
    by_cases q : P i ∧ f b ≤ f i
    · refine ⟨i,q.1,?_⟩
      intro j hj h
      rcases List.mem_cons.mp hj with rfl|h'
      · exact Rat.le_refl
      · exact Rat.le_trans (ub j h' h) q.2
    · refine ⟨b,hb,?_⟩
      intro j hj h
      rcases List.mem_cons.mp hj with rfl|h'
      · grind
      · exact ub j h' h

theorem bestPrice (d : Study n) (w : Vector n) (P : Rat → Prop) (f : Rat → Rat)
    (a : Rat) (pa : price d w a) (ha : P a) :
    ∃ b, price d w b ∧ P b ∧ ∀ i, price d w i → P i → f i ≤ f b := by
  let xs := (0:Rat)::((List.finRange n).map fun i => w i / d.source i)
  obtain ⟨b,⟨pb,hb⟩,h⟩ := best xs (fun x => price d w x ∧ P x) f a ⟨pa,ha⟩
  refine ⟨b,pb,hb,?_⟩
  intro i pi t
  apply h i _ ⟨pi,t⟩
  rcases pi with rfl|⟨j,_,rfl⟩
  · simp [xs]
  · exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨j,by simp,rfl⟩))

def full (d : Study n) (w c : Vector n) (r : Rat) (i : Fin n) :=
  if r*d.source i < w i then c i else 0
def ties (d : Study n) (w c : Vector n) (r : Rat) (i : Fin n) :=
  if r*d.source i = w i then c i else 0
def spend (d : Study n) (x : Vector n) := total (fun i => d.source i*x i)

theorem zeroTotal : total (fun _ : Fin n => (0:Rat))=0 := by
  have t := mult (n:=n) 0 (fun _ => 0)
  simpa only [Rat.zero_mul] using t

theorem threshold {d : Study n} (hd : valid d) (w c : Vector n) (hw : ∀ i, 0≤w i) (hc : ∀ i, 0≤c i)
    (E : Rat) (he : 0≤E) :
    ∃ r, price d w r ∧ spend d (full d w c r) ≤ E ∧
      (r=0 ∨ E ≤ spend d (full d w c r) + spend d (ties d w c r)) := by
  let P := fun r => spend d (full d w c r) ≤ E
  have z : price d w 0 := Or.inl rfl
  obtain ⟨m,pm,_,hi⟩ := bestPrice d w (fun _ => True) id 0 z trivial
  have ok : P m := by
    have t (i : Fin n) : d.source i*full d w c m i=0 := by
      have h := hd.1.1 i
      by_cases e : 0<d.source i
      · have a : w i / d.source i ≤ m := hi _ (Or.inr ⟨i,e,rfl⟩) trivial
        have b := scale h a
        have := Rat.div_mul_cancel (a:=w i) (show d.source i≠0 by grind)
        unfold full
        grind
      · rw [show d.source i=0 by grind,Rat.zero_mul]
    unfold P spend
    simp only [t,zeroTotal]
    exact he
  obtain ⟨r,pr,hr,lo⟩ := bestPrice d w P (fun x => -x) m pm ok
  refine ⟨r,pr,hr,?_⟩
  by_cases e : r=0
  · exact Or.inl e
  right
  have rp : 0<r := by have := pricePos hw pr; grind
  obtain ⟨s,ps,sr,prev⟩ := bestPrice d w (fun x => x<r) id 0 z rp
  have bad : ¬P s := by intro a; have : -s≤ -r := lo s ps a; grind
  have le : spend d (full d w c s) ≤ spend d (full d w c r) + spend d (ties d w c r) := by
    unfold spend
    rw [← plus]
    apply mono
    intro i
    have h := hd.1.1 i
    have cp := hc i
    by_cases pos : 0<d.source i
    · have cmp : s*d.source i < w i → r*d.source i ≤ w i := by
        intro a
        have j := Rat.div_mul_cancel (a:=w i) (show d.source i≠0 by grind)
        by_cases f : w i/d.source i < r
        · have u : w i/d.source i ≤ s := prev _ (Or.inr ⟨i,pos,rfl⟩) f
          have := scale h u
          grind
        · have := scale h (show r≤w i/d.source i by grind)
          grind
      have := Rat.mul_nonneg h cp
      unfold full ties
      grind
    · simp [show d.source i=0 by grind]; grind
  unfold P at bad
  grind

theorem fraction (A B E r : Rat) (a : A≤E) (h : r=0 ∨ E≤A+B) :
    ∃ u, unit u ∧ A+u*B≤E ∧ r*(A+u*B)=r*E := by
  by_cases t : r=0 ∨ A=E
  · exact ⟨0,by unfold unit; grind,by grind,by grind⟩
  have b : 0<B := by grind
  have z := Rat.div_mul_cancel (a:=E-A) (show B≠0 by grind)
  have l : 0≤(E-A)/B := by
    by_cases e : (E-A)/B<0
    · have := Rat.mul_lt_mul_of_pos_left e b; grind
    · grind
  have g : (E-A)/B≤1 := by
    by_cases e : 1<(E-A)/B
    · have := Rat.mul_lt_mul_of_pos_left e b; grind
    · grind
  exact ⟨_,⟨l,g⟩,by grind,by grind⟩

theorem tight {d : Study n} (hd : valid d) (w c : Vector n) (hw : ∀ i, 0≤w i)
    (hc : ∀ i, 0≤c i) (E : Rat) (he : 0≤E) :
    ∃ (r : Rat) (x : Vector n), price d w r ∧ (∀ i, 0≤x i ∧ x i≤c i) ∧
      spend d x ≤ E ∧ total (fun i => w i*x i) = r*E+penalty d w c r := by
  obtain ⟨r,pr,low,high⟩ := threshold hd w c hw hc E he
  obtain ⟨u,hu,le,eq⟩ := fraction _ _ E r low high
  let x := fun i => full d w c r i + u*ties d w c r i
  have costEq : spend d x = spend d (full d w c r) + u*spend d (ties d w c r) := by
    unfold spend
    rw [← mult,← plus]
    apply congrArg total
    funext i
    unfold x
    grind
  rw [← costEq] at le eq
  refine ⟨r,x,pr,?_,le,?_⟩
  · intro i
    have a := hc i
    have b := Rat.mul_nonneg hu.1 a
    have z := scale a hu.2
    unfold x full ties
    split <;> split <;> grind
  · rw [← eq]
    unfold spend penalty
    rw [← mult,← plus]
    apply congrArg total
    funext i
    unfold x full ties
    by_cases a : r*d.source i<w i
    · rw [show max 0 (w i-r*d.source i)=w i-r*d.source i by grind]
      grind
    · rw [show max 0 (w i-r*d.source i)=0 by grind]
      grind

theorem vertex {d : Study n} (hd : valid d) (e : Rat) (b : Bool) (j : Fin n) :
    ∃ (y : Surface n) (r t : Rat), calibrated d y ∧ price d (mix d (atom j)) r ∧
      price d (mix d (atom j)) t ∧ bias d e b (atom j) y = certificate d e b j r t := by
  let w := mix d (atom j)
  let m := d.generated
  have a (i : Fin n) : unit (m b i) := hd.2.2.1 b i
  have c (i : Fin n) : unit (m (!b) i) := hd.2.2.1 (!b) i
  obtain ⟨r,x,pr,hx,sx,ex⟩ := tight hd w (fun i => 1-m b i) (weights hd j)
    (by intro i; have := (a i).2; grind) _ (hd.2.2.2.1 b).1
  obtain ⟨t,z,pt,hz,sz,ez⟩ := tight hd w (m (!b)) (weights hd j)
    (fun i => (c i).1) _ (hd.2.2.2.1 (!b)).1
  let y : Surface n := fun l i => if l=b then m b i+x i else m (!b) i-z i
  have up (i : Fin n) : y b i=m b i+x i := by simp [y]
  have dn (i : Fin n) : y (!b) i=m (!b) i-z i := by simp [y]
  have arms (l : Bool) : l=b ∨ l=(!b) := by cases b <;> cases l <;> simp
  refine ⟨y,r,t,⟨?_,?_⟩,pr,pt,?_⟩
  · intro l i
    have h := a i
    have g := c i
    have := hx i
    have := hz i
    unfold unit at *
    rcases arms l with rfl|rfl
    · rw [up]; grind
    · rw [dn]; grind
  · intro l
    have ua (i : Fin n) : distance (y b i) (d.generated b i)=x i := by
      rw [up]; have := (hx i).1; unfold m distance; grind
    have da (i : Fin n) : distance (y (!b) i) (d.generated (!b) i)=z i := by
      rw [dn]; have := (hz i).1; unfold m distance; grind
    rcases arms l with h|h
    · subst l; simp only [ua]; exact sx
    · subst l; simp only [da]; exact sz
  · have term (i : Fin n) : w i*(y b i-y (!b) i) =
        w i*(m b i-m (!b) i)+w i*x i+w i*z i := by rw [up,dn]; grind
    have eq : contrast w y b=contrast w m b +
        (r*d.budget b+penalty d w (fun i => 1-m b i) r) +
        (t*d.budget (!b)+penalty d w (m (!b)) t) := by
      unfold contrast
      simp only [term,plus,ex,ez]
    unfold certificate bias
    dsimp only
    unfold w m at eq
    rw [eq]
    grind

theorem occupied {d : Study n} (hd : valid d) : ∃ j, d.group j=true := by
  apply Classical.byContradiction
  intro h
  have z : d.nominal = fun _ => 0 := by
    funext i
    exact hd.2.1.2 i (by cases e : d.group i; rfl; exact False.elim (h ⟨i,e⟩))
  have a := hd.2.1.1.2
  rw [z,zeroTotal] at a
  grind

theorem solved : OpenProblem := by
  intro n d hd e b
  let y := fun i => Classical.choose (vertex hd e b i)
  have spec (i : Fin n) : ∃ r t, calibrated d (y i) ∧ price d (mix d (atom i)) r ∧
      price d (mix d (atom i)) t ∧ bias d e b (atom i) (y i)=certificate d e b i r t :=
    Classical.choose_spec (vertex hd e b i)
  let value := fun i => bias d e b (atom i) (y i)
  obtain ⟨a,ha⟩ := occupied hd
  obtain ⟨j,hj,top⟩ := best (List.finRange n) (fun i => d.group i=true) value a ha
  have cert (i : Fin n) (hi : d.group i=true) :
      ∃ r t, price d (mix d (atom i)) r ∧ price d (mix d (atom i)) t ∧
        certificate d e b i r t ≤ value j := by
    obtain ⟨r,t,_,pr,pt,eq⟩ := spec i
    exact ⟨r,t,pr,pt,by rw [← eq]; exact top i (by simp) hi⟩
  obtain ⟨_,_,hy,_⟩ := spec j
  exact ⟨j,y j,value j,hj,hy,rfl,robustBound hd e b _ cert,cert,
    fun r t pr pt => weakDual hd e b j (y j) hy r t pr pt⟩
end Boundless.Curated.CS_H_CI_0100

theorem BR.solution : Boundless.Curated.CS_H_CI_0100.OpenProblem := by
  exact Boundless.Curated.CS_H_CI_0100.solved
#print axioms BR.solution
