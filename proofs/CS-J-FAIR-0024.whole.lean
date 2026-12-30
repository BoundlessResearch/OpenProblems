import Boundless.Problems.Curated.CS_J_FAIR_0024

/- CS-J-FAIR-0024. Bin Huang (@benny108), assisted by OpenAI Codex. -/

namespace Boundless.Curated.CS_J_FAIR_0024
namespace Passive
variable {g k m n : Nat}
theorem split (f : Fin (m+1) → Rat) :
    total f = f 0 + total (fun i : Fin m => f i.succ) := by
  simp [total,List.finRange_succ,Function.comp_def]

theorem add (f g : Fin m → Rat) :
    total (fun i => f i + g i) = total f + total g := by
  induction m with
  | zero => simp [total]; grind
  | succ m ih =>
    rw [split,split f,split g,ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem scale (c : Rat) (f : Fin m → Rat) :
    total (fun i => c*f i) = c*total f := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [split,split f,ih (fun i => f i.succ)]; grind

theorem const (m : Nat) (c : Rat) : total (fun _ : Fin m => c) = m*c := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [split,ih,Rat.natCast_add]; grind

theorem mono (f g : Fin m → Rat) (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [split,split g]
    have := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    have := h 0
    grind

theorem swap (f : Fin m → Fin k → Rat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction m with
  | zero =>
    have e (g : Fin 0 → Rat) : total g = 0 := by simp [total]
    simp only [e,const,Rat.mul_zero]
  | succ m ih =>
    simp only [split (m:=m)]
    rw [add,ih (fun i => f i.succ)]

theorem pick (j : Fin m) (f : Fin m → Rat) :
    total (fun i => if i = j then f i else 0) = f j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [split]
    cases j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero,const,Rat.add_zero]
    | succ j =>
      simpa [show (0:Fin (m+1)) ≠ j.succ from (Fin.succ_ne_zero j).symm,Rat.zero_add]
        using ih j (fun i => f i.succ)


def spin (a b : Fin g) : Fin g :=
  ⟨if a.val+b.val < g then a.val+b.val else a.val+b.val-g,by split <;> omega⟩

theorem spinCancel (x y z : Fin g) (e : spin x z = spin y z) : x = y := by
  have h := congrArg Fin.val e
  simp only [spin] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

theorem uniqueSeed (x a : Fin g) :
    ∃ t : Fin g, ∀ j : Fin g, spin x j = a ↔ j = t := by
  let t : Fin g := ⟨if x.val ≤ a.val then a.val-x.val else g-x.val+a.val,by split <;> omega⟩
  refine ⟨t,?_⟩
  intro j
  rw [Fin.ext_iff,Fin.ext_iff (a:=j)]
  simp only [spin,t]
  split <;> split <;> omega

abbrev Key (g k m : Nat) := Slot g k → Fin m
def shift (t : Fin g) (i : Slot g k) : Slot g k := (i.1,spin i.2 t)

def oracle (hg : 0 < g) (a : Key g k m) : Policy g k m where
  seeds := g
  prob := fun _ => (g:Rat)⁻¹
  nonneg := fun _ => Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hg))
  normalized := by
    rw [const]; exact Rat.mul_inv_cancel _ (by have := Rat.natCast_pos.mpr hg; grind)
  rank := fun t i => (shift t i, a (shift t i))
  distinct := by
    intro t i j h
    have q := congrArg Prod.fst h
    have u : (shift t i).1 = (shift t j).1 := congrArg Prod.fst q
    have v : (shift t i).2 = (shift t j).2 := congrArg Prod.snd q
    exact Prod.ext u (spinCancel i.2 j.2 t v)

theorem oracleFair (hg : 0 < g) (a : Key g k m) (ε : Rat) (he : 0 ≤ ε) :
    fair ε (oracle hg a) := by
  intro i j
  obtain ⟨t,h⟩ := uniqueSeed i.2 j
  have z : share (oracle hg a) i j = (g:Rat)⁻¹ := by
    change total (fun r => if spin i.2 r = j then (g:Rat)⁻¹ else 0) = _
    simp only [h]
    exact pick t (fun _ => (g:Rat)⁻¹)
  rw [z,Rat.mul_inv_cancel _ (by have := Rat.natCast_pos.mpr hg; grind)]
  grind

def mark (a : Key g k m) (x : Doc g k m) : Rat :=
  if x.2 = a x.1 then 1 else 0

def tilt (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) : Preference g k m where
  win := fun x y => 1/2+δ*(mark a x-mark a y)
  prob := by intro x y; unfold mark; split <;> split <;> grind
  reciprocal := by intro x y; grind

theorem tiltInside (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) :
    interior (tilt a δ h) := by
  intro x y
  simp only [tilt,mark]
  split <;> split <;> grind

theorem docAffine (b c : Rat) (f : Doc g k m → Rat) :
    docs (fun x => b+c*f x) = (size g k m:Rat)*b + c*docs f := by
  simp only [docs,slots,add,scale,const,size,Rat.natCast_mul]
  grind

theorem sumMark (a : Key g k m) : docs (mark a) = ((k*g:Nat):Rat) := by
  have z (b : Slot g k) : total (fun i => mark a (b,i)) = 1 := pick (a b) (fun _ => 1)
  simp only [docs,slots,z,const,Rat.natCast_mul]
  grind

def base (δ : Rat) (m : Nat) := 1/2 - δ/(m:Rat)

theorem tiltBorda (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) (x : Doc g k m) :
    borda (tilt a δ h) x = base δ m + δ*mark a x := by
  have e : (fun y => (tilt a δ h).win x y) =
      fun y => (1/2+δ*mark a x)+(-δ)*mark a y := by funext y; simp only [tilt]; grind
  have z : 0 < (size g k m:Rat) := Rat.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos hk hg) hm)
  have y := Rat.mul_inv_cancel (size g k m:Rat) (by grind)
  have t := Rat.mul_inv_cancel (m:Rat) (by have := Rat.natCast_pos.mpr hm; grind)
  rw [borda,e,docAffine,sumMark,Rat.div_def]
  have v : (size g k m:Rat) * (m:Rat)⁻¹ = ((k*g:Nat):Rat) := by
    unfold size
    rw [Rat.natCast_mul,Rat.mul_assoc,t,Rat.mul_one]
  rw [← v]
  have a1 (d e b r s : Rat) (z : d*s = 1) :
      (d*e+b*(d*r))*s = e+b*r := by
    rw [show d*e+b*(d*r) = (e+b*r)*d by grind,Rat.mul_assoc,z,Rat.mul_one]
  rw [a1 _ _ _ _ _ y,base,Rat.div_def]; grind

def exposure (w : Attention g k) (R : Policy g k m) (f : Doc g k m → Rat) :=
  (total fun t => R.prob t * slots (fun i => w.weight i * f (R.rank t i))) / (k*g:Nat)

theorem exposureMono (hg : 0 < g) (hk : 0 < k) (w : Attention g k) (R : Policy g k m)
    (f u : Doc g k m → Rat) (h : ∀ x, f x ≤ u x) :
    exposure w R f ≤ exposure w R u := by
  have y := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos hk hg))
  unfold exposure slots
  rw [Rat.div_def,Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt y)
  apply mono
  intro t
  apply Rat.mul_le_mul_of_nonneg_left _ (R.nonneg t)
  apply mono
  intro r
  apply mono
  intro j
  exact Rat.mul_le_mul_of_nonneg_left (h _) (by have := w.spread (r,j); grind)

theorem exposureAffine (hg : 0 < g) (hk : 0 < k) (w : Attention g k) (R : Policy g k m)
    (b c : Rat) (f : Doc g k m → Rat) :
    exposure w R (fun x => b+c*f x) = b+c*exposure w R f := by
  have e (t : Fin R.seeds) :
      R.prob t * slots (fun i => w.weight i * (b+c*f (R.rank t i))) =
      (b*((k*g:Nat):Rat))*R.prob t + c*(R.prob t * slots (fun i => w.weight i * f (R.rank t i))) := by
    have z (i : Slot g k) : w.weight i * (b+c*f (R.rank t i)) =
        b*w.weight i + c*(w.weight i*f (R.rank t i)) := by grind
    have h := w.normalized
    simp only [z,slots,add,scale] at h ⊢
    rw [h]; grind
  have y := Rat.mul_inv_cancel ((k*g:Nat):Rat)
    (by have := Rat.natCast_pos.mpr (Nat.mul_pos hk hg); grind)
  unfold exposure
  simp only [e,add,scale,R.normalized,Rat.mul_one]
  rw [Rat.div_def,Rat.div_def,Rat.add_mul,Rat.mul_assoc b,y,Rat.mul_one,Rat.mul_assoc]

theorem exposureConst (hg : 0 < g) (hk : 0 < k) (w : Attention g k) (R : Policy g k m)
    (b : Rat) : exposure w R (fun _ => b) = b := by
  simpa only [Rat.zero_mul,Rat.add_zero] using exposureAffine hg hk w R b 0 (fun _ => 1)

theorem tiltValue (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (w : Attention g k)
    (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) (R : Policy g k m) :
    value w (tilt a δ h) R = base δ m + δ*exposure w R (mark a) := by
  change exposure w R (borda (tilt a δ h)) = _
  rw [funext (tiltBorda hg hk hm a δ h),exposureAffine hg hk]

theorem oracleMark (hg : 0 < g) (hk : 0 < k) (w : Attention g k) (a : Key g k m) :
    exposure w (oracle hg a) (mark a) = 1 := by
  have e (t : Fin (oracle hg a).seeds) (i : Slot g k) :
      mark a ((oracle hg a).rank t i) = 1 := by simp [oracle,mark]
  have u := exposureConst hg hk w (oracle hg a) 1
  unfold exposure at *
  simp only [e]
  exact u

theorem oracleOptimal (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (w : Attention g k)
    (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) (Q : Policy g k m) :
    value w (tilt a δ h) Q ≤ value w (tilt a δ h) (oracle hg a) := by
  have v := exposureMono hg hk w Q (mark a) (fun _ => 1)
    (by intro x; unfold mark; split <;> grind)
  rw [exposureConst hg hk] at v
  rw [tiltValue hg hk hm,tiltValue hg hk hm,oracleMark hg hk]
  have := Rat.mul_le_mul_of_nonneg_left v h.1
  grind

theorem docsScale (c : Rat) (f : Doc g k m → Rat) :
    docs (fun i => c*f i) = c*docs f := by simp only [docs,slots,scale]

theorem observeAffine (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (n : Nat) (s : Data g k m) (f : Data g k m → Rat) (b c : Rat) :
    observe p (fun t => b+c*f t) n s = b+c*observe p f n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let F := fun x y => p.win x y * observe p f n ((x,y,true)::s) +
      (1-p.win x y)*observe p f n ((x,y,false)::s)
    have e (x y : Doc g k m) :
        p.win x y * observe p (fun t => b+c*f t) n ((x,y,true)::s) +
        (1-p.win x y) * observe p (fun t => b+c*f t) n ((x,y,false)::s) =
        b+c*F x y := by rw [ih,ih]; unfold F; grind
    have pos := Rat.natCast_pos.mpr (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) hm)
    have z := Rat.mul_inv_cancel ((size g k m:Rat)^2)
      (by have := Rat.pow_pos (n:=2) pos; grind)
    have eq (x : Doc g k m) : docs (fun y => b+c*F x y) =
        (size g k m:Rat)*b + c*docs (F x) := docAffine _ _ _
    rw [observe,observe]
    simp only [e,eq]
    rw [docAffine _ _ (fun x => docs (F x)),Rat.div_def,Rat.div_def]
    rw [show (size g k m:Rat)*((size g k m:Rat)*b) = b*(size g k m:Rat)^2 by grind,
      Rat.add_mul,Rat.mul_assoc b,z,Rat.mul_one,Rat.mul_assoc]

theorem regretIdentity (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (w : Attention g k)
    (a : Key g k m) (δ : Rat) (h : 0 ≤ δ ∧ δ ≤ 1/4) {ε : Rat}
    (A : Learner g k m ε) (n : Nat) :
    regret w (tilt a δ h) A n (oracle hg a) =
      δ*(1-observe (tilt a δ h) (fun s => exposure w (A s).val (mark a)) n []) := by
  unfold regret
  simp only [tiltValue hg hk hm,oracleMark hg hk]
  rw [observeAffine hg hk hm _ _ _ (fun s => exposure w (A s).val (mark a))]
  grind
end Passive
end Boundless.Curated.CS_J_FAIR_0024
namespace Boundless.Curated.CS_J_FAIR_0024.Passive
namespace Few
variable {g k m n : Nat} {ε : Rat}

def key (i : Fin m) : Key g k m := fun _ => i
def law (i : Fin m) : Preference g k m := tilt (key i) (1/4) (by grind)

theorem marks (x : Doc g k m) :
    total (fun i => mark (key i) x) = 1 := by
  simpa only [mark,key,eq_comm] using pick x.2 (fun _ => 1)

theorem exchange {l : Nat} (f : Fin m → Fin l → Rat) :
    total (fun i => total (fun j => f i j)) = total (fun j => total (fun i => f i j)) :=
  swap f

theorem exchangeDocs (f : Fin m → Doc g k n → Rat) :
    total (fun i => docs (f i)) = docs (fun x => total (fun i => f i x)) := by
  unfold docs slots
  rw [exchange]
  congr 1
  funext r
  rw [exchange]
  congr 1
  funext j
  rw [exchange]

theorem divSum (f : Fin m → Rat) (d : Rat) :
    total (fun i => f i / d) = total f / d := by
  simp only [Rat.div_def, Rat.mul_comm _ d⁻¹,scale]

theorem budget (hg : 0 < g) (hk : 0 < k) (w : Attention g k) (R : Policy g k m) :
    total (fun i => exposure w R (mark (key i))) = 1 := by
  have h := exposureConst hg hk w R 1
  unfold exposure slots at *
  rw [divSum,exchange]
  refine Eq.trans ?_ h
  congr 2
  funext t
  rw [scale]
  congr 1
  rw [exchange]
  congr 1
  funext r
  rw [exchange]
  simp only [scale,marks]

theorem docMono (f u : Doc g k m → Rat) (h : ∀ x, f x ≤ u x) : docs f ≤ docs u := by
  apply mono
  intro r
  apply mono
  intro j
  exact mono _ _ fun i => h ((r,j),i)

def mean (f : Doc g k m → Doc g k m → Rat) :=
  (docs fun x => docs (f x)) / (size g k m:Rat)^2

theorem meanMono (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (f u : Doc g k m → Doc g k m → Rat) (h : ∀ x y, f x y ≤ u x y) :
    mean f ≤ mean u := by
  unfold mean
  rw [Rat.div_def,Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right
  · exact docMono _ _ fun x => docMono _ _ (h x)
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (Rat.natCast_pos.mpr (Nat.mul_pos (Nat.mul_pos hk hg) hm))))

theorem meanConst (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (b : Rat) :
    mean (g:=g) (k:=k) (m:=m) (fun _ _ => b) = b := by
  have pos := Rat.natCast_pos.mpr (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) hm)
  have z := Rat.mul_inv_cancel ((size g k m:Rat)^2)
    (by have := Rat.pow_pos (n:=2) pos; grind)
  have e (c : Rat) : docs (g:=g) (k:=k) (m:=m) (fun _ => c) = (size g k m:Rat)*c := by
    simp only [docs,slots,const,size,Rat.natCast_mul]; grind
  unfold mean
  rw [e,e,Rat.div_def,show (size g k m:Rat)*((size g k m:Rat)*b) =
      b*(size g k m:Rat)^2 by grind,Rat.mul_assoc,z,Rat.mul_one]

theorem meanSum (f : Fin n → Doc g k m → Doc g k m → Rat) :
    total (fun i => mean (f i)) = mean (fun x y => total (fun i => f i x y)) := by
  unfold mean
  rw [divSum,exchangeDocs]
  simp only [exchangeDocs]

def capture (w : Attention g k) (A : Learner g k m ε) (i : Fin m) (n : Nat) (s : Data g k m) :=
  observe (law i) (fun t => exposure w (A t).val (mark (key i))) n s

def nextVal (w : Attention g k) (A : Learner g k m ε) (i : Fin m) (n : Nat) (s : Data g k m)
    (x y : Doc g k m) :=
  (law i).win x y * capture w A i n ((x,y,true)::s) +
  (1-(law i).win x y) * capture w A i n ((x,y,false)::s)

theorem step (w : Attention g k) (A : Learner g k m ε) (i : Fin m) (n : Nat) (s : Data g k m) :
    capture w A i (n+1) s = mean (nextVal w A i n s) := by rfl

theorem bounded (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (w : Attention g k) (A : Learner g k m ε) (i : Fin m) (n : Nat) (s : Data g k m) :
    0 ≤ capture w A i n s ∧ capture w A i n s ≤ 1 := by
  induction n generalizing s with
  | zero =>
    have l := exposureMono hg hk w (A s).val (fun _ => 0) (mark (key i))
      (by intro x; unfold mark; split <;> grind)
    have u := exposureMono hg hk w (A s).val (mark (key i)) (fun _ => 1)
      (by intro x; unfold mark; split <;> grind)
    rw [exposureConst hg hk] at l u
    exact ⟨l,u⟩
  | succ n ih =>
    have e (x y : Doc g k m) : 0 ≤ nextVal w A i n s x y ∧ nextVal w A i n s x y ≤ 1 := by
      have := ih ((x,y,true)::s)
      have := ih ((x,y,false)::s)
      have := (law (g:=g) (k:=k) i).prob x y
      have c (p u v : Rat) (hp : 0 ≤ p ∧ p ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
          0 ≤ p*u + (1-p)*v ∧ p*u + (1-p)*v ≤ 1 := by
        have hq : 0 ≤ 1-p := by grind
        have := Rat.mul_le_mul_of_nonneg_left hu.1 hp.1
        have := Rat.mul_le_mul_of_nonneg_left hu.2 hp.1
        have := Rat.mul_le_mul_of_nonneg_left hv.1 hq
        have := Rat.mul_le_mul_of_nonneg_left hv.2 hq
        grind
      exact c _ _ _ this (ih _) (ih _)
    rw [step]
    have l := meanMono hg hk hm (fun _ _ => 0) _ (fun x y => (e x y).1)
    have u := meanMono hg hk hm _ (fun _ _ => 1) (fun x y => (e x y).2)
    rw [meanConst hg hk hm] at l
    rw [meanConst hg hk hm _] at u
    exact ⟨l,u⟩

theorem increment (a b u v : Rat) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) :
    (1/2+1/4*(a-b))*u+(1-(1/2+1/4*(a-b)))*v ≤
    1/2*u+1/2*v+1/4*a+1/4*b := by rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> grind

theorem mass (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (w : Attention g k) (A : Learner g k m ε) (n : Nat) (s : Data g k m) :
    total (fun i => capture w A i n s) ≤ 1+(n:Rat)/2 := by
  induction n generalizing s with
  | zero =>
    simp only [capture,observe,budget hg hk]
    grind
  | succ n ih =>
    simp only [step w A _ n s]
    rw [meanSum (fun i => nextVal w A i n s)]
    refine Rat.le_trans (meanMono hg hk hm _ (fun _ _ => 1+((n+1:Nat):Rat)/2) ?_)
      (by rw [meanConst hg hk hm]; exact Rat.le_refl)
    intro x y
    let U := fun i => capture w A i n ((x,y,true)::s)
    let V := fun i => capture w A i n ((x,y,false)::s)
    have e (i : Fin m) : nextVal w A i n s x y ≤
        1/2*U i+1/2*V i+1/4*mark (key i) x+1/4*mark (key i) y := by
      apply increment
      · unfold mark; split <;> grind
      · unfold mark; split <;> grind
      · exact bounded hg hk hm w A i n _
      · exact bounded hg hk hm w A i n _
    refine Rat.le_trans (mono _ _ e) ?_
    have u : total U ≤ 1+(n:Rat)/2 := ih _
    have v : total V ≤ 1+(n:Rat)/2 := ih _
    simp only [add,scale,marks,Rat.natCast_add]
    grind

theorem low (f : Fin m → Rat) (hm : 0 < m) (h : total f ≤ (m:Rat)*(3/4)) :
    ∃ i, f i ≤ 3/4 := by
  cases m with
  | zero => omega
  | succ l =>
    apply Classical.byContradiction
    intro bad
    have e (i : Fin (l+1)) : 3/4 < f i := by
      have b : ¬ f i ≤ 3/4 := fun z => bad ⟨i,z⟩
      grind
    have u := mono (fun _ : Fin l => 3/4) (fun i => f i.succ) (fun i => Rat.le_of_lt (e _))
    rw [const] at u
    rw [split,Rat.natCast_add] at h
    have := e 0
    grind

theorem fewPairs (hg : 0 < g) (hk : 0 < k) (hm : 2 ≤ m) (hn : 2*n ≤ m)
    (he : 0 ≤ ε) (w : Attention g k) (A : Learner g k m ε) :
    ∃ p : Preference g k m, interior p ∧
      ∃ R : Policy g k m, fair 0 R ∧ fair ε R ∧
        (∀ Q : Policy g k m, value w p Q ≤ value w p R) ∧
        1/16 ≤ regret w p A n R := by
  have mp : 0 < m := by omega
  have b := mass hg hk mp w A n []
  have m2 := Rat.natCast_le_natCast.mpr hm
  have n2 := Rat.natCast_le_natCast.mpr hn
  rw [Rat.natCast_mul] at n2
  obtain ⟨i,hi⟩ := low (fun i => capture w A i n []) mp (by grind)
  refine ⟨law i,tiltInside _ _ _,oracle hg (key i),oracleFair hg _ _ (by grind),
      oracleFair hg _ _ he,oracleOptimal hg hk mp _ _ _ _,?_⟩
  unfold capture law at hi
  unfold law
  rw [regretIdentity hg hk mp]
  grind

theorem scoreRange (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (x : Doc g k m) :
    0 ≤ borda p x ∧ borda p x ≤ 1 := by
  have e (c : Rat) : docs (g:=g) (k:=k) (m:=m) (fun _ => c) = (size g k m:Rat)*c := by
    simp only [docs,slots,const,size,Rat.natCast_mul]; grind
  have pos := Rat.natCast_pos.mpr (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) hm)
  have z := Rat.mul_inv_cancel (size g k m:Rat) (by grind)
  have l := docMono (fun _ => 0) (p.win x) (fun y => (p.prob x y).1)
  have u := docMono (p.win x) (fun _ => 1) (fun y => (p.prob x y).2)
  rw [e,Rat.mul_zero] at l
  rw [e,Rat.mul_one] at u
  have t := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  rw [borda,Rat.div_def]
  exact ⟨Rat.mul_nonneg l t,Rat.le_trans (Rat.mul_le_mul_of_nonneg_right u t) (by rw [z]; exact Rat.le_refl)⟩

theorem valueRange (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (w : Attention g k) (R : Policy g k m) :
    0 ≤ value w p R ∧ value w p R ≤ 1 := by
  have l := exposureMono hg hk w R (fun _ => 0) (borda p) (fun x => (scoreRange hg hk hm p x).1)
  have u := exposureMono hg hk w R (borda p) (fun _ => 1) (fun x => (scoreRange hg hk hm p x).2)
  rw [exposureConst hg hk] at l u
  exact ⟨l,u⟩

theorem saturated (hg : 0 < g) (hk : 0 < k) (hm : 2 ≤ m) (hn : 0 < n) (hs : n ≤ m) :
    rate g k m n = 1 := by
  have lg : 0 < m.log2 := by
    have t := Nat.log2_lt (n:=m) (k:=1) (by omega)
    omega
  have h : n ≤ size g k m * m.log2 :=
    Nat.le_trans hs (Nat.le_trans (Nat.le_mul_of_pos_left m (Nat.mul_pos hk hg))
      (Nat.le_mul_of_pos_right _ lg))
  have pos := Rat.natCast_pos.mpr hn
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  rw [Rat.mul_inv_cancel _ (by grind)] at u
  unfold rate
  rw [Rat.div_def]
  grind

theorem smallSample (g k m n : Nat) (hg : 2 ≤ g) (hk : 1 ≤ k) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hs : 2*n ≤ m) (ε : Rat) (he : 0 ≤ ε) (w : Attention g k) :
    (∃ A : Learner g k m ε, ∀ p : Preference g k m, ∀ R : Policy g k m, fair ε R →
      (max (regret w p A n R) 0)^2 ≤ 1 * rate g k m n) ∧
    (∀ A : Learner g k m ε, ∃ p : Preference g k m, interior p ∧
      ∃ R : Policy g k m, fair 0 R ∧ fair ε R ∧
        (∀ Q : Policy g k m, value w p Q ≤ value w p R) ∧
        0 ≤ regret w p A n R ∧ 1/256 * rate g k m n ≤ (regret w p A n R)^2) := by
  have gp : 0 < g := by omega
  have mp : 0 < m := by omega
  rw [saturated gp hk hm hn (by omega)]
  constructor
  · let a : Key g k m := key ⟨0,mp⟩
    let Q := oracle gp a
    refine ⟨fun _ => ⟨Q,oracleFair gp a ε he⟩,?_⟩
    intro p R _
    have e : observe p (fun _ => value w p Q) n [] = value w p Q := by
      simpa only [Rat.zero_mul,Rat.add_zero] using
        observeAffine gp hk mp p n [] (fun _ => 1) (value w p Q) 0
    change (max (value w p R - observe p (fun _ => value w p Q) n []) 0)^2 ≤ _
    rw [e]
    have h : (max (value w p R - value w p Q) 0) ≤ 1 := by
      have := valueRange gp hk mp p w R
      have := valueRange gp hk mp p w Q
      grind
    have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ max (value w p R - value w p Q) 0 by grind)
    grind
  · intro A
    obtain ⟨p,hp,R,h0,hε,hQ,hr⟩ := fewPairs gp hk hm hs he w A
    refine ⟨p,hp,R,h0,hε,hQ,by grind,?_⟩
    have := Rat.mul_le_mul_of_nonneg_right hr (show 0 ≤ regret w p A n R by grind)
    grind
end Few
end Boundless.Curated.CS_J_FAIR_0024.Passive
namespace Boundless.Curated.CS_J_FAIR_0024.Passive
namespace Lower
open Few
variable {g k m n : Nat} {ε : Rat}
theorem sq (x : Rat) : 0 ≤ x^2 := by
  rw [Rat.pow_succ,Rat.pow_one]
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
  grind

-- The terminal comparison for a statistic in [0,2].
def price (d : Rat) := d+d^2/8
def cost (r T : Rat) := 4*(r^2*T - 2*r + 1)

theorem terminal (d r f : Rat) (hf : 0 ≤ f ∧ f ≤ 2) :
    d*r*f ≤ price d*f + cost r 1 := by
  have a := Rat.mul_le_mul_of_nonneg_left hf.2 (sq (r-1))
  have b := Rat.mul_nonneg (sq (d-4*(r-1))) hf.1
  unfold price cost
  grind

theorem single (p q r T : Rat) (hq : 1/4 ≤ q) (ht : 0 ≤ T) :
    q*cost (r*p/q) T ≤
      4*(r^2*T*(2*p-q+4*(p-q)^2) - 2*r*p + q) := by
  let v := r*p/q
  have e : q*v = r*p := by
    unfold v
    rw [Rat.div_def,Rat.mul_comm q,Rat.mul_assoc,Rat.mul_comm _ q,
      Rat.mul_inv_cancel _ (by grind),Rat.mul_one]
  have y := Rat.mul_le_mul_of_nonneg_right hq (sq (v-r))
  have z := congrArg (fun x : Rat => x*x) (show q*(v-r) = r*(p-q) by grind)
  have h : q*(v-r)^2 ≤ 4*r^2*(p-q)^2 := by
    have u := Rat.mul_le_mul_of_nonneg_left y (show 0 ≤ q by grind)
    grind
  have := Rat.mul_le_mul_of_nonneg_right h ht
  have := congrArg (fun a : Rat => a*(r*T)) e
  change q*cost v T ≤ _
  unfold cost
  grind

theorem branch (p q r d T u v a b : Rat) (hq : 1/4 ≤ q ∧ q ≤ 3/4) (ht : 0 ≤ T)
    (hu : d*(r*p/q)*u ≤ price d*a + cost (r*p/q) T)
    (hv : d*(r*(1-p)/(1-q))*v ≤ price d*b + cost (r*(1-p)/(1-q)) T) :
    d*r*(p*u+(1-p)*v) ≤ price d*(q*a+(1-q)*b) + cost r (T*(1+8*(p-q)^2)) := by
  have aux (x y f z : Rat) (hy : 1/4 ≤ y)
      (h : d*(r*x/y)*f ≤ price d*z + cost (r*x/y) T) :
      d*r*x*f ≤ price d*(y*z) + 4*(r^2*T*(2*x-y+4*(x-y)^2)-2*r*x+y) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ y by grind)
    have h2 := single x y r T hy ht
    have e : y*(r*x/y) = r*x := by
      rw [Rat.div_def,Rat.mul_comm y,Rat.mul_assoc,Rat.mul_comm _ y,
        Rat.mul_inv_cancel _ (by grind),Rat.mul_one]
    have h3 := congrArg (fun a : Rat => d*a*f) e
    grind
  have h1 := aux p q u a hq.1 hu
  have h2 := aux (1-p) (1-q) v b (by grind) hv
  unfold cost
  grind

theorem docsAdd (f u : Doc g k m → Rat) :
    docs (fun x => f x + u x) = docs f + docs u := by simp only [docs,slots,add]

theorem meanAdd (f u : Doc g k m → Doc g k m → Rat) :
    mean (fun x y => f x y + u x y) = mean f + mean u := by
  simp only [mean,docsAdd,Rat.div_def,Rat.add_mul]

theorem meanMul (b : Rat) (f : Doc g k m → Doc g k m → Rat) :
    mean (fun x y => b*f x y) = b*mean f := by
  simp only [mean,docsScale,Rat.div_def,Rat.mul_assoc b]
def drift (p q : Preference g k m) :=
  mean (fun x y => 1 + 8*(p.win x y - q.win x y)^2)

def after (p : Preference g k m) (f : Data g k m → Rat) (n : Nat) (s : Data g k m)
    (x y : Doc g k m) :=
  p.win x y * observe p f n ((x,y,true)::s) +
    (1-p.win x y)*observe p f n ((x,y,false)::s)

theorem meanCost (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (r T : Rat)
    (u : Doc g k m → Doc g k m → Rat) :
    mean (fun x y => cost r (T*u x y)) = cost r (T*mean u) := by
  have e (v : Rat) : cost r (T*v) = (4-8*r)+(4*r^2*T)*v := by unfold cost; grind
  simp only [e,meanAdd,meanMul,meanConst hg hk hm]

-- A quadratic comparison of two n-sample experiments. No real-valued logs are needed.
theorem transfer (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p q : Preference g k m) (hq : interior q)
    (B : Rat) (hp : 0 < B) (hB : drift p q ≤ B) (d : Rat)
    (f : Data g k m → Rat) (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 2)
    (n : Nat) (s : Data g k m) (r : Rat) :
    d*r*observe p f n s ≤ price d*observe q f n s + cost r (B^n) := by
  induction n generalizing s r with
  | zero => rw [Rat.pow_zero]; exact terminal d r (f s) (hf s)
  | succ n ih =>
    have ht := Rat.le_of_lt (Rat.pow_pos (n:=n) hp)
    let U := fun x y => 1+8*(p.win x y-q.win x y)^2
    have t (x y : Doc g k m) : d*r*after p f n s x y ≤
        price d*after q f n s x y + cost r (B^n*U x y) :=
      branch _ _ _ _ _ _ _ _ _ (hq x y) ht (ih _ _) (ih _ _)
    have e := meanMono hg hk hm _ _ t
    rw [meanMul,meanAdd,meanMul,meanCost hg hk hm] at e
    have h := Rat.mul_le_mul_of_nonneg_left hB ht
    have l := Rat.mul_le_mul_of_nonneg_left h (sq r)
    change r^2 * (B^n * mean U) ≤ _ at l
    change d*r*mean (after p f n s) ≤ price d*mean (after q f n s) + cost r (B^(n+1))
    rw [Rat.pow_succ]
    unfold cost at *
    grind

def point (z x : Doc g k m) : Rat := if x = z then 1 else 0

theorem pointMass (z : Doc g k m) : docs (point z) = 1 := by
  have e (x : Doc g k m) : point z x =
      if x.1.1 = z.1.1 then (if x.1.2 = z.1.2 then (if x.2 = z.2 then 1 else 0) else 0) else 0 := by
    unfold point; split <;> grind
  have a (b : Slot g k) :
      total (fun i => point z (b,i)) = if b=z.1 then 1 else 0 := by
    by_cases hb : b=z.1
    · subst b
      simp only [e, ↓reduceIte]
      exact pick z.2 (fun _ => 1)
    · simp [point,Prod.ext_iff,hb,const]
  have b (r : Fin k) : total (fun j : Fin g => if (r,j)=z.1 then (1:Rat) else 0) =
      if r=z.1.1 then 1 else 0 := by
    by_cases hr : r=z.1.1
    · subst r
      simp only [Prod.ext_iff, true_and,↓reduceIte]
      exact pick z.1.2 (fun _ => 1)
    · simp [Prod.ext_iff,hr,const]
  simp only [docs,slots,a,b]
  exact pick z.1.1 (fun _ => 1)

theorem pointMean (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (z : Doc g k m) :
    mean (fun x (_ : Doc g k m) => point z x) = (size g k m:Rat)⁻¹ ∧
    mean (fun (_ : Doc g k m) y => point z y) = (size g k m:Rat)⁻¹ := by
  have e (c : Rat) : docs (g:=g) (k:=k) (m:=m) (fun _ => c) = (size g k m:Rat)*c := by
    simp only [docs,slots,const,size,Rat.natCast_mul]; grind
  have pos := Rat.natCast_pos.mpr (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) hm)
  have z1 := Rat.mul_inv_cancel (size g k m:Rat) (by grind)
  have z2 := Rat.mul_inv_cancel ((size g k m:Rat)^2) (by have := Rat.pow_pos (n:=2) pos; grind)
  have h := congrArg (fun a : Rat => a*(size g k m:Rat)⁻¹) z2
  have j := congrArg (fun a : Rat => a*((size g k m:Rat)*((size g k m:Rat)^2)⁻¹)) z1
  simp only [mean,e,docsScale,pointMass,Rat.div_def]
  grind

def replace (a : Key g k m) (b : Slot g k) (j : Fin m) : Key g k m :=
  fun u => if u = b then j else a u

theorem diff (a : Key g k m) (b : Slot g k) (j : Fin m) (x : Doc g k m) :
    mark (replace a b j) x - mark a x = point (b,j) x - point (b,a b) x := by
  have e (i : Fin m) : x = (b,i) ↔ x.1 = b ∧ x.2=i := Prod.ext_iff
  by_cases h : x.1=b <;> simp [point,mark,replace,e,h] <;> grind

def factor (N : Nat) (δ : Rat) := 1+128*δ^2*(N:Rat)⁻¹

theorem localDrift (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (a : Key g k m) (b : Slot g k) (j : Fin m) (δ : Rat) (hd : 0 ≤ δ ∧ δ ≤ 1/4) :
    drift (tilt (replace a b j) δ hd) (tilt a δ hd) ≤ factor (size g k m) δ := by
  let z := (b,j)
  let u := (b,a b)
  have aux (v w s t : Rat) (hv : v = 0 ∨ v = 1) (hw : w = 0 ∨ w = 1)
      (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1) :
      (v-w-s+t)^2 ≤ 4*(v+w+s+t) := by
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> rcases hs with rfl|rfl <;>
      rcases ht with rfl|rfl <;> grind
  have bit (x y : Doc g k m) : point x y = 0 ∨ point x y = 1 := by unfold point; split <;> grind
  have c (x y : Doc g k m) :
      1 + 8*((tilt (replace a b j) δ hd).win x y - (tilt a δ hd).win x y)^2 ≤
      1 + 32*δ^2*(point z x + point u x + point z y + point u y) := by
    have e : (tilt (replace a b j) δ hd).win x y - (tilt a δ hd).win x y =
        δ*(point z x - point u x - point z y + point u y) := by
      have hx := diff a b j x
      have hy := diff a b j y
      simp only [tilt,z,u]
      grind
    rw [e]
    have := Rat.mul_le_mul_of_nonneg_left (aux _ _ _ _ (bit z x) (bit u x) (bit z y) (bit u y)) (sq δ)
    grind
  refine Rat.le_trans (meanMono hg hk hm _ _ c) ?_
  simp only [meanAdd,meanConst hg hk hm,meanMul,(pointMean hg hk hm _).1,(pointMean hg hk hm _).2,factor]
  grind
theorem powLinear (i : Nat) (x : Rat) (hx : 0 ≤ x) (h : 2*i*x ≤ 1) :
    (1+x)^i ≤ 1+2*i*x := by
  induction i with
  | zero => simp [Rat.pow_zero]; grind
  | succ i ih =>
    rw [Rat.natCast_add] at h
    have a := ih (by grind)
    have v := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ 1+x by grind)
    have u := Rat.mul_le_mul_of_nonneg_right (show 2*i*x ≤ 1 by grind) hx
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

theorem monoPow (x y : Rat) (a : 0 ≤ x) (b : x ≤ y) (n : Nat) : x^n ≤ y^n := by
  induction n with
  | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    have u : 0 ≤ y^n := by
      by_cases h : 0 < y
      · have : 0 < y^n := Rat.pow_pos h
        grind
      have e : y = 0 := by grind
      subst y
      cases n <;> simp [Rat.pow_succ,Rat.pow_zero] <;> grind
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a) (Rat.mul_le_mul_of_nonneg_left b u)

theorem expMono (x : Rat) (h : 1 ≤ x) (n m : Nat) (a : n ≤ m) : x^n ≤ x^m := by
  induction m with
  | zero => rw [show n = 0 by omega]; exact Rat.le_refl
  | succ m ih =>
    by_cases v : n = m+1
    · subst n; exact Rat.le_refl
    have q := ih (by omega)
    have u : 0 < x^m := Rat.pow_pos (by grind)
    have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ x^m by grind)
    rw [Rat.pow_succ]
    grind

theorem expProd (x : Rat) (n m : Nat) : x^(n*m) = (x^n)^m := by
  have add (i j : Nat) : x^(i+j) = x^i*x^j := by
    induction j with
    | zero => simp [Rat.pow_zero,Rat.mul_one]
    | succ j ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ x j]; grind
  induction m with
  | zero => simp [Rat.pow_zero]
  | succ m ih => rw [Nat.mul_succ,add,ih,Rat.pow_succ]

theorem blockSize (n l : Nat) (hn : 0 < n) (hl : 0 < l) :
    ∃ t : Nat, 0 < t ∧ n ≤ t^2*l ∧ (t = 1 ∨ t^2*l ≤ 4*n) := by
  have aux (m : Nat) (bound : n ≤ m^2*l) :
      ∃ t : Nat, 0 < t ∧ n ≤ t^2*l ∧ (t = 1 ∨ t^2*l ≤ 4*n) := by
    induction m with
    | zero => simp at bound; omega
    | succ m ih =>
      by_cases h : n ≤ m^2*l
      · exact ih h
      refine ⟨m+1,by omega,bound,?_⟩
      by_cases z : m = 0
      · left; omega
      right
      have a := Nat.mul_le_mul (show m+1 ≤ 2*m by omega) (show m+1 ≤ 2*m by omega)
      have u : (m+1)^2 ≤ 4*m^2 := by
        rw [Nat.pow_two,Nat.pow_two]
        exact Nat.le_trans a (by rw [Nat.mul_mul_mul_comm]; exact Nat.le_refl _)
      have c := Nat.mul_le_mul_right l u
      rw [Nat.mul_assoc 4] at c
      omega
  apply aux n
  have a := Nat.mul_le_mul_left n hn
  have u := Nat.mul_le_mul_left (n^2) hl
  rw [Nat.pow_two] at *
  omega


theorem bern (x : Rat) (h : 1 ≤ x) (i : Nat) : 1+i*(x-1) ≤ x^i := by
  induction i with
  | zero => simp [Rat.pow_zero]; grind
  | succ i ih =>
    have z := expMono x h 0 i (by omega)
    rw [Rat.pow_zero] at z
    have := Rat.mul_le_mul_of_nonneg_right z (show 0 ≤ x-1 by grind)
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

theorem factorGe {N : Nat} (hp : 0 < N) (δ : Rat) : 1 ≤ factor N δ := by
  have := Rat.mul_nonneg (sq δ) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hp)))
  unfold factor; grind

theorem scaleGrowth {N t : Nat} {δ : Rat} (hp : 0 < N) (hm : 2 ≤ m)
    (hn : n ≤ t^2*(N*m.log2)) (hd : 16384*(t:Rat)^2*δ^2 = 1) :
    32*((factor N δ)^n-1) ≤ (m:Rat) := by
  have h := factorGe hp δ
  have y : (factor N δ)^(t^2*N*32) ≤ 2 := by
    let x := 128*δ^2*(N:Rat)⁻¹
    have hx : 0 ≤ x := by change 1 ≤ 1+x at h; grind
    have u : 2*((t^2*N*32:Nat):Rat)*x ≤ 1 := by
      have a := Rat.mul_inv_cancel (N:Rat) (by have := Rat.natCast_pos.mpr hp; grind)
      have e : 2*((t^2*N*32:Nat):Rat)*x = 1/2*(16384*(t:Rat)^2*δ^2)*((N:Rat)*(N:Rat)⁻¹) := by
        unfold x; simp only [Rat.natCast_mul,Rat.natCast_pow]; grind
      rw [e,hd,a]; grind
    have v := powLinear _ _ hx u
    change (1+x)^(t^2*N*32) ≤ 2
    grind
  have step := expMono _ h (n*32) ((t^2*N*32)*m.log2) (by
    rw [Nat.mul_assoc (t^2*N),Nat.mul_comm 32]
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right 32 hn)
  rw [expProd _ n, expProd _ (t^2*N*32)] at step
  have z := expMono _ h 0 n (by omega)
  rw [Rat.pow_zero] at z
  have b := bern _ z 32
  have v := monoPow _ _ (Rat.le_of_lt (Rat.pow_pos (by grind))) y m.log2
  have a := Rat.natCast_le_natCast.mpr (Nat.log2_self_le (show m ≠ 0 by omega))
  rw [Rat.natCast_pow] at a
  grind

theorem tune (hg : 0 < g) (hk : 0 < k) (hm : 2 ≤ m) (hn : 0 < n) :
    ∃ δ : Rat, (0 ≤ δ ∧ δ ≤ 1/4) ∧ 32*((factor (size g k m) δ)^n-1) ≤ (m:Rat) ∧
      rate g k m n ≤ 65536*δ^2 := by
  let N := size g k m
  have hp : 0 < N := Nat.mul_pos (Nat.mul_pos hk hg) (by omega)
  have l : 1 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr hm
  obtain ⟨t,ht,h,v⟩ := blockSize n (N*m.log2) hn (Nat.mul_pos hp l)
  have tp := Rat.natCast_pos.mpr ht
  have p : 0 < 128*(t:Rat) := by grind
  let δ := (128*(t:Rat))⁻¹
  have s : 0 < δ := Rat.inv_pos.mpr p
  have u : 128*(t:Rat)*δ = 1 := Rat.mul_inv_cancel _ (by grind)
  have eq : 16384*(t:Rat)^2*δ^2 = 1 := by
    have a := congrArg (fun y : Rat => y^2) u
    grind
  have a := Rat.natCast_le_natCast.mpr (show 1 ≤ t by omega)
  have := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt s)
  refine ⟨δ,by grind,scaleGrowth hp hm h eq,?_⟩
  have b : (t:Rat)^2*rate g k m n ≤ 4 := by
    rcases v with rfl|v
    · unfold rate; grind
    have z := Rat.natCast_le_natCast.mpr v
    rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_mul 4] at z
    have w := Rat.mul_le_mul_of_nonneg_right z (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hn)))
    rw [Rat.mul_assoc ((4:Nat):Rat),Rat.mul_inv_cancel _ (by have := Rat.natCast_pos.mpr hn; grind)] at w
    have q : rate g k m n ≤ ((N*m.log2:Nat):Rat) / n := by unfold rate N; grind
    have r := Rat.mul_le_mul_of_nonneg_left q (sq (t:Rat))
    rw [Rat.div_def] at r
    grind
  have w := Rat.mul_le_mul_of_nonneg_right b (sq δ)
  have a := congrArg (fun y : Rat => y * rate g k m n) eq
  grind
end Lower
end Boundless.Curated.CS_J_FAIR_0024.Passive
namespace Boundless.Curated.CS_J_FAIR_0024.Passive
namespace Lower
open Few
variable {g k m n l : Nat} {ε : Rat}

theorem slotsPick (b : Slot g k) (f : Slot g k → Rat) :
    slots (fun i => if i = b then f i else 0) = f b := by
  have e (r : Fin k) : total (fun j : Fin g => if (r,j) = b then f (r,j) else 0) =
      if r = b.1 then f (r,b.2) else 0 := by
    by_cases h : r = b.1
    · simp only [Prod.ext_iff,h,true_and,↓reduceIte]
      exact pick b.2 (fun j => f (b.1,j))
    · simp [Prod.ext_iff,h,const]
  simp only [slots,e]
  exact pick b.1 (fun r => f (r,b.2))

def hit (w : Attention g k) (R : Policy g k m) (x : Doc g k m) :=
  total fun t => R.prob t * slots (fun i => w.weight i * point x (R.rank t i))

theorem hitRange (w : Attention g k) (R : Policy g k m) (x : Doc g k m) :
    0 ≤ hit w R x ∧ hit w R x ≤ 2 := by
  let z := fun t => slots (fun i => w.weight i * point x (R.rank t i))
  have e (t : Fin R.seeds) : 0 ≤ z t ∧ z t ≤ 2 := by
    by_cases h : ∃ i, R.rank t i = x
    · obtain ⟨i,hi⟩ := h
      have a (j : Slot g k) : w.weight j * point x (R.rank t j) =
          if j=i then w.weight j else 0 := by
        have u : R.rank t j = x ↔ j=i := ⟨fun b => R.distinct t j i (b.trans hi.symm),by grind⟩
        simp [point,u]; split <;> grind
      unfold z
      simp only [a,slotsPick]
      have := w.spread i
      grind
    · have a (i : Slot g k) : R.rank t i ≠ x := fun h1 => h ⟨i,h1⟩
      simp [z,slots,point,a,const]; grind
  have a := mono (fun _ => 0) (fun t => R.prob t * z t) (by
    intro t; exact Rat.mul_nonneg (R.nonneg t) (e t).1)
  have b := mono (fun t => R.prob t * z t) (fun t => 2*R.prob t) (by
    intro t; rw [Rat.mul_comm 2]; exact Rat.mul_le_mul_of_nonneg_left (e t).2 (R.nonneg t))
  rw [const,Rat.mul_zero] at a
  rw [scale,R.normalized,Rat.mul_one] at b
  exact ⟨a,b⟩

theorem sumHit (w : Attention g k) (R : Policy g k m) (z : Fin l → Doc g k m) :
    total (fun i => hit w R (z i)) =
    total (fun t => R.prob t * slots (fun r => w.weight r * total (fun i => point (z i) (R.rank t r)))) := by
  unfold hit slots
  rw [exchange]
  congr 1
  funext t
  rw [scale]
  congr 1
  rw [exchange]
  congr 1
  funext r
  rw [exchange]
  simp only [scale]

theorem spaceSwap (f : Fin l → Slot g k → Rat) :
    total (fun t => slots (f t)) = slots (fun i => total (fun t => f t i)) := by
  unfold slots
  rw [exchange]
  congr 1
  funext r
  rw [exchange]

theorem hitMark (w : Attention g k) (R : Policy g k m) (a : Key g k m) :
    slots (fun b => hit w R (b,a b)) =
    total (fun t => R.prob t * slots (fun r => w.weight r * mark a (R.rank t r))) := by
  have e (x : Doc g k m) : slots (fun b => point (b,a b) x) = mark a x := by
    have h (b : Slot g k) : point (b,a b) x = if b = x.1 then mark a x else 0 := by
      unfold point mark; by_cases e : b = x.1 <;> grind
    simp only [h]
    exact slotsPick x.1 (fun _ => mark a x)
  have aux {l : Nat} (f : Slot g k → Fin l → Rat) :
      slots (fun b => total (f b)) = total (fun t => slots (fun b => f b t)) :=
    (spaceSwap (fun t b => f b t)).symm
  have mv (f : Slot g k → Slot g k → Rat) :
      slots (fun b => slots (f b)) = slots (fun i => slots (fun b => f b i)) := by
    change slots (fun b => total (fun r => total (fun j => f b (r,j)))) = _
    rw [aux]
    unfold slots
    congr 1
    funext r
    exact aux (fun b j => f b (r,j))
  have sl (c : Rat) (f : Slot g k → Rat) :
      slots (fun b => c*f b) = c * slots f := by simp only [slots,scale]
  unfold hit
  rw [aux]
  congr 1
  funext t
  rw [sl,mv]
  simp only [sl,e]

theorem totalHit (w : Attention g k) (R : Policy g k m) :
    docs (hit w R) = ((k*g:Nat):Rat) := by
  have e (i : Fin m) : slots (fun b => hit w R (b,i)) =
      total (fun t => R.prob t * slots (fun r => w.weight r * mark (key i) (R.rank t r))) :=
    hitMark w R (key i)
  unfold docs
  rw [← spaceSwap (fun (i : Fin m) b => hit w R (b,i))]
  simp only [e]
  rw [exchange]
  have u (t : Fin R.seeds) :
      total (fun i => R.prob t * slots (fun r => w.weight r * mark (key i) (R.rank t r))) =
        ((k*g:Nat):Rat)*R.prob t := by
    rw [scale,spaceSwap]
    simp only [scale,marks,Rat.mul_one,w.normalized]; rw [Rat.mul_comm]
  simp only [u,scale,R.normalized,Rat.mul_one]

theorem obsTotal (p : Preference g k m) (f : Fin l → Data g k m → Rat)
    (n : Nat) (s : Data g k m) :
    total (fun i => observe p (f i) n s) = observe p (fun t => total (fun i => f i t)) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change total (fun i => mean (after p (f i) n s)) = mean (after p (fun t => total (fun i => f i t)) n s)
    rw [meanSum]
    simp only [after,add,scale,ih]; rfl

theorem obsSlots (p : Preference g k m) (f : Slot g k → Data g k m → Rat)
    (n : Nat) (s : Data g k m) :
    slots (fun i => observe p (f i) n s) = observe p (fun t => slots (fun i => f i t)) n s := by
  simp only [slots,obsTotal]

def score (w : Attention g k) (A : Learner g k m ε) (n : Nat)
    (p : Preference g k m) (x : Doc g k m) :=
  observe p (fun s => hit w (A s).val x) n []

theorem scoreBudget (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (w : Attention g k) (A : Learner g k m ε) (n : Nat) (p : Preference g k m) :
    docs (score w A n p) = ((k*g:Nat):Rat) := by
  have e (R : Policy g k m) := totalHit w R
  unfold docs slots at e ⊢
  simp only [score,obsTotal,e]
  simpa only [Rat.zero_mul,Rat.add_zero] using
    observeAffine hg hk hm p n [] (fun _ => 1) ((k*g:Nat):Rat) 0

theorem captureScore (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (w : Attention g k) (A : Learner g k m ε) (n : Nat) (p : Preference g k m) (a : Key g k m) :
    slots (fun b => score w A n p (b,a b)) =
    ((k*g:Nat):Rat)*observe p (fun s => exposure w (A s).val (mark a)) n [] := by
  unfold score
  rw [obsSlots]
  have e (s : Data g k m) : slots (fun b => hit w (A s).val (b,a b)) =
      0 + ((k*g:Nat):Rat)*exposure w (A s).val (mark a) := by
    have z := Rat.mul_inv_cancel ((k*g:Nat):Rat)
      (by have := Rat.natCast_pos.mpr (Nat.mul_pos hk hg); grind)
    rw [hitMark,exposure,Rat.div_def,Rat.zero_add,Rat.mul_comm ((k*g:Nat):Rat),
      Rat.mul_assoc,Rat.mul_comm _ ((k*g:Nat):Rat),z,Rat.mul_one]
  simp only [e]
  rw [observeAffine hg hk hm,Rat.zero_add]

-- Sum over independent preferred indices, one for each block.
def pool : List (Slot g k) → (Key g k m → Rat) → Key g k m → Rat
  | [],f,a => f a
  | b::bs,f,a => total fun j => pool bs f (replace a b j)

theorem poolSlots (bs : List (Slot g k)) (f : Key g k m → Slot g k → Rat) (a : Key g k m) :
    pool bs (fun u => slots (f u)) a = slots (fun b => pool bs (fun u => f u b) a) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [pool,ih,spaceSwap]

theorem poolTotal (bs : List (Slot g k)) (f : Key g k m → Fin l → Rat) (a : Key g k m) :
    pool bs (fun u => total (f u)) a = total (fun j => pool bs (fun u => f u j) a) := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [pool,ih]
    rw [exchange]

theorem outside (bs : List (Slot g k)) (b : Slot g k) (h : b ∉ bs)
    (f : Key g k m → Rat) (a : Key g k m) (i : Fin m) :
    pool bs (fun u => f (replace u b i)) a = pool bs f (replace a b i) := by
  induction bs generalizing a with
  | nil => rfl
  | cons c bs ih =>
    have eq : b ≠ c := by grind
    have e (j : Fin m) : replace (replace a c j) b i = replace (replace a b i) c j := by
      funext t; unfold replace; split <;> split <;> grind
    simp only [pool,ih (by grind : b ∉ bs),e]

theorem redraw (bs : List (Slot g k)) (b : Slot g k) (h : b ∈ bs)
    (f : Key g k m → Rat) (a : Key g k m) :
    pool bs (fun u => total (fun j => f (replace u b j))) a = (m:Rat)*pool bs f a := by
  induction bs generalizing a with
  | nil => simp at h
  | cons c bs ih =>
    by_cases q : b ∈ bs
    · simp only [pool,ih q,scale]
    have : b=c := by grind
    subst c
    have e (j i : Fin m) : replace (replace a b j) b i = replace a b i := by
      funext t; simp only [replace]; split <;> rfl
    simp only [pool,poolTotal,outside bs b q,e,const]

theorem strict (hm : 0 < m) (f u : Fin m → Rat) (h : ∀ i, f i < u i) :
    total f < total u := by
  cases m with
  | zero => omega
  | succ m =>
    have := mono (fun i : Fin m => f i.succ) (fun i => u i.succ) (fun i => Rat.le_of_lt (h i.succ))
    rw [split,split u]
    have := h 0
    grind

theorem poolStrict (hm : 0 < m) (bs : List (Slot g k)) (f u : Key g k m → Rat)
    (h : ∀ a, f a < u a) (a : Key g k m) :
    pool bs f a < pool bs u a := by
  induction bs generalizing a with
  | nil => exact h a
  | cons c bs ih => exact strict hm _ _ fun _ => ih _

theorem poolMono (bs : List (Slot g k)) (f u : Key g k m → Rat)
    (h : ∀ a, f a ≤ u a) (a : Key g k m) :
    pool bs f a ≤ pool bs u a := by
  induction bs generalizing a with
  | nil => exact h a
  | cons c bs ih => exact mono _ _ fun _ => ih _

theorem poolScale (bs : List (Slot g k)) (f : Key g k m → Rat) (d : Rat) (a : Key g k m) :
    pool bs (fun u => d*f u) a = d*pool bs f a := by
  induction bs generalizing a with
  | nil => rfl
  | cons c bs ih => simp only [pool,ih,scale]

theorem someKey (hm : 0 < m) (f : Key g k m → Slot g k → Rat) (d : Rat)
    (h : ∀ a, slots (fun b => total (fun j => f (replace a b j) b)) ≤ m*d) :
    ∃ a, slots (f a) ≤ d := by
  let bs := (List.finRange k).flatMap fun r => (List.finRange g).map fun j => (r,j)
  have all (b : Slot g k) : b ∈ bs := by
    exact List.mem_flatMap.mpr ⟨b.1,by simp,List.mem_map.mpr ⟨b.2,by simp,rfl⟩⟩
  let a := key (g:=g) (k:=k) (m:=m) ⟨0,hm⟩
  have y := poolMono bs _ _ h a
  have e (b : Slot g k) :
      pool bs (fun u => total (fun j => f (replace u b j) b)) a =
        m*pool bs (fun u => f u b) a := redraw bs b (all b) (fun u => f u b) a
  rw [poolSlots,poolScale bs (fun _ => d)] at y
  have z : pool bs (fun u => slots (f u)) a ≤ pool bs (fun _ => d) a := by
    rw [poolSlots]
    apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hm)
    simp only [e,slots,scale] at y
    exact y
  apply Classical.byContradiction
  intro bad
  have r := poolStrict hm bs (fun _ => d) (fun u => slots (f u))
    (by intro u; have : ¬ slots (f u) ≤ d := fun b => bad ⟨u,b⟩; grind) a
  grind

theorem scarce (hg : 0 < g) (hk : 0 < k) (hm : 2 ≤ m) (w : Attention g k)
    (A : Learner g k m ε) (n : Nat) (δ : Rat) (hd : 0 ≤ δ ∧ δ ≤ 1/4)
    (ht : 32*((factor (size g k m) δ)^n-1) ≤ (m:Rat)) :
    ∃ a : Key g k m,
      observe (tilt a δ hd) (fun s => exposure w (A s).val (mark a)) n [] ≤ 3/4 := by
  have mp : 0 < m := by omega
  have nm := Rat.natCast_pos.mpr mp
  have kp := Rat.natCast_pos.mpr (Nat.mul_pos hk hg)
  have fp : 0 < factor (size g k m) δ := by
    have := factorGe (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) mp) δ
    grind
  let f := fun (a : Key g k m) (b : Slot g k) => score w A n (tilt a δ hd) (b,a b)
  have h (a : Key g k m) (b : Slot g k) (j : Fin m) :
      m*f (replace a b j) b ≤
        price m*score w A n (tilt a δ hd) (b,j) + (m:Rat)/8 := by
    have e := transfer hg hk mp _ _ (tiltInside _ _ _) _ fp
      (localDrift hg hk mp a b j δ hd) m
      (fun s => hit w (A s).val (b,j)) (fun _ => hitRange _ _ _) n [] 1
    have u : replace a b j b = j := by simp [replace]
    unfold f score
    rw [u]
    unfold cost at e
    grind
  have bound (a : Key g k m) :
      slots (fun b => total (fun j => f (replace a b j) b)) ≤
        (m:Rat)*(((k*g:Nat):Rat)*(3/4)) := by
    have t := docMono (fun x : Doc g k m => m*f (replace a x.1 x.2) x.1)
      (fun x => price m*score w A n (tilt a δ hd) x + (m:Rat)/8) (fun x => h a x.1 x.2)
    rw [docsScale,docsAdd,docsScale,scoreBudget hg hk mp] at t
    have e : docs (g:=g) (k:=k) (m:=m) (fun _ => (m:Rat)/8) =
        ((k*g:Nat):Rat)*(m:Rat)^2/8 := by
      simp only [docs,slots,const,Rat.natCast_mul]; grind
    rw [e] at t
    have z := Rat.natCast_le_natCast.mpr hm
    have y := Rat.mul_le_mul_of_nonneg_right z (Rat.le_of_lt (Rat.mul_pos nm kp))
    apply Rat.le_of_mul_le_mul_left _ nm
    unfold docs price at t
    grind
  obtain ⟨a,ha⟩ := someKey mp f _ bound
  unfold f at ha
  rw [captureScore hg hk mp] at ha
  exact ⟨a,Rat.le_of_mul_le_mul_left ha kp⟩

theorem fullLower (g k m n : Nat) (hg : 2 ≤ g) (hk : 1 ≤ k) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ε : Rat) (he : 0 ≤ ε) (w : Attention g k) (A : Learner g k m ε) :
    ∃ p : Preference g k m, interior p ∧
      ∃ R : Policy g k m, fair 0 R ∧ fair ε R ∧
        (∀ Q : Policy g k m, value w p Q ≤ value w p R) ∧
        0 ≤ regret w p A n R ∧ 1/1048576 * rate g k m n ≤ (regret w p A n R)^2 := by
  have gp : 0 < g := by omega
  have mp : 0 < m := by omega
  obtain ⟨δ,hd,ht,hr⟩ := tune gp hk hm hn
  obtain ⟨a,ha⟩ := scarce gp hk hm w A n δ hd ht
  refine ⟨tilt a δ hd,tiltInside _ _ _,oracle gp a,oracleFair gp a 0 (by grind),
    oracleFair gp a ε he,oracleOptimal gp hk mp _ _ _ _,?_⟩
  have b : δ/4 ≤ regret w (tilt a δ hd) A n (oracle gp a) := by
    rw [regretIdentity gp hk mp]
    have := Rat.mul_le_mul_of_nonneg_left ha hd.1
    grind
  have u := Rat.mul_le_mul_of_nonneg_right b (show 0 ≤ regret w (tilt a δ hd) A n (oracle gp a) by grind)
  have v := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ δ/4 by grind)
  grind
end Lower
end Boundless.Curated.CS_J_FAIR_0024.Passive

namespace Boundless.Curated.CS_J_FAIR_0024.Passive
namespace Upper
open Few Lower
variable {g k m n l : Nat} {ε : Rat}

-- Rational power potential and degree bounds adapted from Bin Huang's
-- supporting proof for CS-J-FAIR-0032 (OpenAI Codex assisted).
theorem quadraticPower (n : Nat) (x : Rat) (lo : -1 ≤ x) (hi : (n:Rat)*x ≤ 1) :
    (1+x)^n ≤ 1 + (n:Rat)*x + ((n:Rat)*x)^2 := by
  induction n with
  | zero => simp [Rat.pow_zero]; grind
  | succ n ih =>
    rw [Rat.natCast_add] at hi
    have h : (n:Rat)*x ≤ 1 := by
      by_cases a : 0 ≤ x
      · grind
      have := Rat.mul_nonneg (show (0:Rat) ≤ n by grind) (show 0 ≤ -x by grind)
      grind
    have a := Rat.mul_le_mul_of_nonneg_right (ih h) (show 0 ≤ 1+x by grind)
    have b := Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat) ≤ n by grind) (sq x))
      (show 0 ≤ 1-(n:Rat)*x by grind)
    have := sq x
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

theorem powProduct (a b : Rat) (n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Rat.pow_succ,ih,Rat.pow_succ a n,Rat.pow_succ b n]
    grind

theorem powerStep (d : Nat) (y x η z : Rat) (hy : 1/2 ≤ y)
    (gain : -2 ≤ z ∧ z ≤ 2) (small : 0 ≤ η ∧ η ≤ 1/32)
    (step : ((d+1:Nat):Rat)*x = η*z - 18*η^2) :
    (y+x)^(d+1) ≤ y^(d+1) + η*(y^d*z) := by
  let N : Rat := ((d+1:Nat):Rat)
  let D := η*z - 18*η^2
  have bound : -3*η ≤ D ∧ D ≤ 3*η := by
    have := Rat.mul_le_mul_of_nonneg_left small.2 (show 0 ≤ η by grind)
    have := Rat.mul_le_mul_of_nonneg_left gain.1 (show 0 ≤ η by grind)
    have := Rat.mul_le_mul_of_nonneg_left gain.2 (show 0 ≤ η by grind)
    have := sq η
    unfold D; grind
  have ny : 1 ≤ N := by unfold N; rw [Rat.natCast_add]; grind
  let r := x/y
  have eq : r*y = x := Rat.div_mul_cancel (by grind)
  have u : N*r*y = D := by rw [Rat.mul_assoc,eq]; exact step
  have a : -1 ≤ r := by
    by_cases h : -1 ≤ r
    · exact h
    have e := Rat.mul_le_mul_of_nonneg_left (show r ≤ -1 by grind) (show 0 ≤ N by grind)
    have f := Rat.mul_le_mul_of_nonneg_right e (show 0 ≤ y by grind)
    have := Rat.mul_le_mul_of_nonneg_right ny (show 0 ≤ y by grind)
    grind
  have b : N*r ≤ 1 := by
    by_cases h : N*r ≤ 1
    · exact h
    have := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ N*r by grind) (show 0 ≤ y by grind)
    grind
  have c : D^2 ≤ 9*η^2 := by
    have := Rat.mul_nonneg (show 0 ≤ 3*η-D by grind) (show 0 ≤ 3*η+D by grind)
    grind
  have t : y*(N*r)^2 ≤ 18*η^2 := by
    have v := Rat.mul_le_mul_of_nonneg_right hy
      (Rat.mul_nonneg (show 0 ≤ y by grind) (sq (N*r)))
    rw [show y*(y*(N*r)^2) = (N*r*y)^2 by grind, u] at v
    have aux (A B C : Rat) (l : 1/2*A ≤ B) (t : B ≤ 9*C) : A ≤ 18*C := by grind
    exact aux _ _ _ v c
  have f := Rat.mul_le_mul_of_nonneg_left (quadraticPower (d+1) r a b) (show 0 ≤ y by grind)
  have h : y*(1+r)^(d+1) ≤ y + η*z := by
    change y*(1+r)^(d+1) ≤ y*(1+N*r+(N*r)^2) at f
    unfold D at u
    grind
  have pos : 0 < y^d := Rat.pow_pos (by grind)
  have h' := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ y^d by grind)
  rw [show y+x=y*(1+r) by grind,powProduct,Rat.pow_succ y d]
  grind

theorem bernoulli (x : Rat) (hx : 0 ≤ x) (n : Nat) : 1 + (n:Rat)*x ≤ (1+x)^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; grind
  | succ n ih =>
    have := Rat.mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+x by grind)
    have := Rat.mul_nonneg (show (0:Rat) ≤ n by grind) (sq x)
    rw [Rat.pow_succ,Rat.natCast_add]
    grind

def degree (n m : Nat) := (n+1)*(m.log2+1)-1
theorem degEq (n m : Nat) : degree n m + 1 = (n+1)*(m.log2+1) := by
  have := Nat.mul_pos (show 0 < n+1 by omega) (show 0 < m.log2+1 by omega)
  unfold degree; omega
theorem degLarge (n m : Nat) : n ≤ degree n m + 1 := by
  rw [degEq,Nat.mul_add]; omega


def tax (η : Rat) := η+40*η^2
def fine (η : Rat) := 0 < η ∧ η ≤ 1/128

def pot (d : Nat) (s : Rat) := (1+s/((d+1:Nat):Rat))^(d+1)

theorem pay (η μ : Rat) (h : fine η) (hu : 0 ≤ μ ∧ μ ≤ 1) :
    0 ≤ tax η * μ ∧ tax η * μ ≤ 1/2 := by
  unfold fine at h
  have := Rat.mul_le_mul_of_nonneg_left h.2 (Rat.le_of_lt h.1)
  have := sq η
  have a : 0 ≤ tax η ∧ tax η ≤ 1/2 := by unfold tax; grind
  have := Rat.mul_le_mul_of_nonneg_left hu.2 a.1
  exact ⟨Rat.mul_nonneg a.1 hu.1,by grind⟩

theorem alg (x q w f b c : Rat) (hw : 0 < w) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hu : b ≤ f+x*(w*(1+18*x-q-40*x*q)))
    (hv : c ≤ f+x*q*(w*(-1-40*x+18*x*q))) :
    q*b+(1-q)*c ≤ f := by
  have u := Rat.mul_nonneg (Rat.mul_nonneg (sq x) hq) (Rat.le_of_lt hw)
  have v := Rat.mul_nonneg (Rat.mul_nonneg (sq x) (sq q)) (Rat.le_of_lt hw)
  have z := Rat.mul_le_mul_of_nonneg_right hq1 u
  have z2 := Rat.mul_nonneg v hq
  have s1 := Rat.mul_le_mul_of_nonneg_left hu hq
  have s2 := Rat.mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-q by grind)
  grind

theorem potentialStep (d : Nat) (s η μ : Rat) (h : fine η) (hu : 0 ≤ μ ∧ μ ≤ 1)
    (hy : 1/2 ≤ 1+s/((d+1:Nat):Rat)) :
    μ*pot d (s+η-tax η*μ)+(1-μ)*pot d (s-tax η*μ) ≤ pot d s := by
  let D : Rat := ((d+1:Nat):Rat)
  let y := 1+s/D
  have dp : 0 < D := Rat.natCast_pos.mpr (by omega)
  have one (e z a : Rat) (he : 0 ≤ e ∧ e ≤ 1/32) (hz : -2 ≤ z ∧ z ≤ 2)
      (ha : a = s+e*z-18*e^2) :
      pot d a ≤ pot d s + e*(y^d*z) := by
    have eq : D*((a-s)/D) = e*z-18*e^2 := by
      rw [Rat.mul_comm, Rat.div_mul_cancel (by grind)]; grind
    have t := powerStep d y ((a-s)/D) e z hy hz he eq
    have b : y+(a-s)/D = 1+a/D := by unfold y; simp only [Rat.div_def]; grind
    rw [b] at t
    exact t
  unfold fine at h
  have mul := Rat.mul_le_mul_of_nonneg_left hu.2 (Rat.le_of_lt h.1)
  have mp := Rat.mul_nonneg (Rat.le_of_lt h.1) hu.1
  let z1 := 1+18*η-μ-40*η*μ
  let z0 := -1-40*η+18*η*μ
  have a := one η z1 (s+η-tax η*μ) (by grind) (by unfold z1; grind) (by unfold z1 tax; grind)
  have b := one (η*μ) z0 (s-tax η*μ) (by grind) (by unfold z0; grind) (by unfold z0 tax; grind)
  have yp : 0 < y^d := Rat.pow_pos (show 0 < y by change 1/2 ≤ y at hy; grind)

  exact alg η μ _ _ _ _ yp hu.1 hu.2 a b

theorem level (d : Nat) (s : Rat) (hs : -((d+1:Nat):Rat)/2 ≤ s) :
    1/2 ≤ 1+s/((d+1:Nat):Rat) := by
  have dp := Rat.natCast_pos.mpr (show 0 < d+1 by omega)
  have e := Rat.mul_inv_cancel ((d+1:Nat):Rat) (by grind)
  have := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt (Rat.inv_pos.mpr dp))
  rw [Rat.div_def]; grind

def span (m : Nat) : Rat := ((m.log2+1:Nat):Rat)

theorem cap (n m : Nat) (hm : 0 < m) (s : Rat)
    (hs : -((degree n m+1:Nat):Rat)/2 ≤ s) :
    (m:Rat)*s ≤ (m:Rat)*span m + 2*span m*pot (degree n m) s := by
  let d := degree n m
  let x := s/((d+1:Nat):Rat)
  let U := (1+x)^(n+1)
  have l : 0 < span m := Rat.natCast_pos.mpr (by omega)
  have v := Rat.natCast_pos.mpr (show 0 < d+1 by omega)
  have xp : 0 < 1+x := by have := level d s hs; unfold x; grind
  have up : 0 < U := Rat.pow_pos xp
  have pp : 0 < pot d s := Rat.pow_pos xp
  have mp := Rat.natCast_pos.mpr hm
  by_cases c : s ≤ span m
  · have := Rat.mul_le_mul_of_nonneg_left c (Rat.le_of_lt mp)
    have := Rat.mul_pos l pp
    change m*s ≤ m*span m + 2*span m*pot d s
    grind
  have a : 0 ≤ x := by
    unfold x; rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr v))
  have e : x*((d+1:Nat):Rat) = s := Rat.div_mul_cancel (by grind)
  rw [show d+1 = (n+1)*(m.log2+1) from degEq n m,Rat.natCast_mul] at e
  have t := bernoulli x a (n+1)
  change 1+((n+1:Nat):Rat)*x ≤ U at t
  have z : span m+s ≤ span m*U := by
    have := Rat.mul_le_mul_of_nonneg_left t (Rat.le_of_lt l)
    unfold span at *; grind
  have r : 2 ≤ U := by apply Rat.le_of_mul_le_mul_left _ l; grind
  have b := monoPow 2 U (by grind) r m.log2
  have h := Rat.natCast_lt_natCast.mpr
    ((Nat.log2_lt (show m ≠ 0 by omega) (k:=m.log2+1)).mp (by omega))
  rw [Rat.natCast_pow,Rat.pow_succ] at h
  have q : (m:Rat) ≤ 2*U^m.log2 := by grind
  have j := Rat.mul_le_mul_of_nonneg_left z (Rat.le_of_lt mp)
  have p := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt (Rat.mul_pos l up))
  have eq : pot d s = U^m.log2 * U := by
    change (1+x)^(d+1) = _
    rw [show d+1 = (n+1)*(m.log2+1) from degEq n m,expProd,Rat.pow_succ]
  change m*s ≤ m*span m + 2*span m*pot d s
  rw [eq]
  have := Rat.mul_pos mp l
  grind
end Upper
end Boundless.Curated.CS_J_FAIR_0024.Passive

namespace Boundless.Curated.CS_J_FAIR_0024.Passive
namespace Upper
open Few Lower
variable {g k m n l : Nat} {ε : Rat}

def wins (x : Doc g k m) : Data g k m → Rat
  | [] => 0
  | (u,_,b)::s => (if u=x ∧ b=true then 1 else 0) + wins x s

theorem winsRange (x : Doc g k m) (s : Data g k m) :
    0 ≤ wins x s ∧ wins x s ≤ (s.length:Rat) := by
  induction s with
  | nil => simp [wins]
  | cons t s ih =>
    obtain ⟨u,v,b⟩ := t
    rw [wins,List.length_cons,Rat.natCast_add]
    split <;> grind

def chance (p : Preference g k m) (x : Doc g k m) : Rat :=
  borda p x / size g k m

theorem chanceRange (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (p : Preference g k m)
    (x : Doc g k m) : 0 ≤ chance p x ∧ chance p x ≤ 1 := by
  have a := scoreRange hg hk hm p x
  have pos : 1 ≤ size g k m := Nat.mul_pos (Nat.mul_pos hk hg) hm
  have b := Rat.natCast_le_natCast.mpr pos
  have c := Rat.natCast_pos.mpr pos
  have u := Rat.le_of_lt (Rat.inv_pos.mpr c)
  have t := Rat.mul_inv_cancel (size g k m:Rat) (by grind)
  have := Rat.mul_le_mul_of_nonneg_right (show borda p x ≤ size g k m by grind) u
  rw [chance,Rat.div_def]
  exact ⟨Rat.mul_nonneg a.1 u,by grind⟩

def coin (p : Preference g k m) (x : Doc g k m) (a b : Rat) (u v : Doc g k m) :=
  p.win u v * (if u=x then a else b) + (1-p.win u v)*b

theorem coinMean (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (p : Preference g k m)
    (x : Doc g k m) (a b : Rat) :
    mean (coin p x a b) = chance p x*a + (1-chance p x)*b := by
  have e : coin p x a b = fun u v => b+(a-b)*(point x u*p.win x v) := by
    funext u v
    unfold coin point
    split <;> grind
  have w : mean (fun u v => point x u*p.win x v) = chance p x := by
    have f : (fun u => docs (fun v => point x u*p.win x v)) =
        fun u => docs (p.win x)*point x u := by
      funext u; rw [docsScale,Rat.mul_comm]
    unfold mean
    rw [f,docsScale,pointMass,Rat.mul_one]
    have pos := Rat.natCast_pos.mpr (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) hm)
    have z := Rat.mul_inv_cancel (size g k m:Rat) (by grind)
    have c : ((size g k m:Rat)^2)⁻¹ = (size g k m:Rat)⁻¹*(size g k m:Rat)⁻¹ := by
      apply Rat.le_antisymm
      all_goals
        apply Rat.le_of_mul_le_mul_left _ (Rat.pow_pos (n:=2) pos)
        rw [Rat.mul_inv_cancel _ (by have := Rat.pow_pos (n:=2) pos; grind)]
        rw [show ∀ y v : Rat, y^2*(v*v) = (y*v)^2 from by intros; grind,z]; grind
    simp only [chance,borda,Rat.div_def,c,Rat.mul_assoc]
  rw [e,meanAdd,meanConst hg hk hm,meanMul,w]
  grind

theorem expectedWins (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (p : Preference g k m)
    (x : Doc g k m) (n : Nat) (s : Data g k m) :
    observe p (wins x) n s = wins x s + n*chance p x := by
  induction n generalizing s with
  | zero => simp [observe,Rat.add_zero]
  | succ n ih =>
    change mean (after p (wins x) n s) = _
    let z := wins x s + n*chance p x
    have eq : after p (wins x) n s = coin p x (1+z) z := by
      funext u v
      simp only [after,ih,wins,coin,z]
      by_cases h : u=x <;> simp [h] <;> grind
    rw [eq,coinMean hg hk hm,Rat.natCast_add]
    unfold z; grind

theorem obsMono (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (p : Preference g k m)
    (f u : Data g k m → Rat) (n : Nat) (s : Data g k m)
    (h : ∀ t, t.length = n+s.length → f t ≤ u t) :
    observe p f n s ≤ observe p u n s := by
  induction n generalizing s with
  | zero => exact h s (by omega)
  | succ n ih =>
    change mean (after p f n s) ≤ mean (after p u n s)
    apply meanMono hg hk hm
    intro x y
    have e (b : Bool) := ih ((x,y,b)::s) (by intro t h1; apply h; simp at h1; omega)
    have a := Rat.mul_le_mul_of_nonneg_left (e true) (p.prob x y).1
    have b := Rat.mul_le_mul_of_nonneg_left (e false) (show 0 ≤ 1-p.win x y by have := p.prob x y; grind)
    unfold after; grind

def balance (p : Preference g k m) (η : Rat) (x : Doc g k m) (s : Data g k m) :=
  η*wins x s - s.length*(tax η*chance p x)

def wealth (p : Preference g k m) (η : Rat) (d : Nat) (x : Doc g k m) (s : Data g k m) :=
  pot d (balance p η x s)

theorem floorBound (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (η : Rat) (h : fine η) (x : Doc g k m)
    (s : Data g k m) (d : Nat) (hd : s.length ≤ d+1) :
    -((d+1:Nat):Rat)/2 ≤ balance p η x s := by
  have := Rat.mul_le_mul_of_nonneg_left (pay η _ h (chanceRange hg hk hm p x)).2
    (show (0:Rat) ≤ s.length by grind)
  have := Rat.natCast_le_natCast.mpr hd
  have := Rat.mul_nonneg (Rat.le_of_lt h.1) (winsRange x s).1
  unfold balance; grind

theorem expectedWealth (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (η : Rat) (h : fine η) (d : Nat) (x : Doc g k m)
    (n : Nat) (s : Data g k m) (hd : n+s.length ≤ d+1) :
    observe p (wealth p η d x) n s ≤ wealth p η d x s := by
  induction n generalizing s with
  | zero => exact Rat.le_refl
  | succ n ih =>
    let r := balance p η x s
    let μ := chance p x
    let a := pot d (r+η-tax η*μ)
    let b := pot d (r-tax η*μ)
    have e (u v : Doc g k m) : after p (wealth p η d x) n s u v ≤ coin p x a b u v := by
      have t := ih ((u,v,true)::s) (by simp; omega)
      have f := ih ((u,v,false)::s) (by simp; omega)
      have ht : wealth p η d x ((u,v,true)::s) = if u=x then a else b := by
        unfold wealth a b r μ balance
        rw [wins,List.length_cons,Rat.natCast_add]
        by_cases q : u=x <;> simp [q] <;> congr 1 <;> grind
      have hf : wealth p η d x ((u,v,false)::s) = b := by
        unfold wealth b r μ balance
        rw [wins,List.length_cons,Rat.natCast_add]
        simp; congr 1; grind
      rw [ht] at t
      rw [hf] at f
      have := Rat.mul_le_mul_of_nonneg_left t (p.prob u v).1
      have := Rat.mul_le_mul_of_nonneg_left f (show 0 ≤ 1-p.win u v by have := p.prob u v; grind)
      unfold after coin; grind
    refine Rat.le_trans (meanMono hg hk hm _ _ e) ?_
    rw [coinMean hg hk hm]
    exact potentialStep d r η μ h (chanceRange hg hk hm p x)
      (level _ _ (floorBound hg hk hm p η h x s d (by omega)))

theorem obsAdd (p : Preference g k m) (f u : Data g k m → Rat) (n : Nat) (s : Data g k m) :
    observe p (fun t => f t + u t) n s = observe p f n s + observe p u n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change mean (after p (fun t => f t + u t) n s) = mean (after p f n s) + mean (after p u n s)
    rw [← meanAdd]
    congr 1
    funext x y
    simp only [after,ih]; grind

theorem obsScale (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (p : Preference g k m)
    (c : Rat) (f : Data g k m → Rat) (n : Nat) (s : Data g k m) :
    observe p (fun t => c*f t) n s = c*observe p f n s := by
  simpa only [Rat.zero_add] using observeAffine hg hk hm p n s f 0 c

theorem obsConst (hg : 0 < g) (hk : 0 < k) (hm : 0 < m) (p : Preference g k m)
    (c : Rat) (n : Nat) (s : Data g k m) :
    observe p (fun _ => c) n s = c := by
  simpa only [Rat.zero_mul,Rat.add_zero] using observeAffine hg hk hm p n s (fun _ => 1) c 0

def potAll (p : Preference g k m) (η : Rat) (n : Nat) (s : Data g k m) :=
  docs (fun x => wealth p η (degree n m) x s)

theorem potBudget (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (η : Rat) (h : fine η) (n : Nat) :
    observe p (potAll p η n) n [] ≤ size g k m := by
  have b (x : Doc g k m) : observe p (wealth p η (degree n m) x) n [] ≤ 1 := by
    refine Rat.le_trans (expectedWealth hg hk hm p η h _ x n [] (degLarge n m)) ?_
    have z : balance p η x [] = 0 := by simp [balance,wins]; grind
    have pow (l : Nat) : (1:Rat)^l = 1 := by
      induction l with
      | zero => rw [Rat.pow_zero]
      | succ l ih => rw [Rat.pow_succ,ih,Rat.mul_one]
    rw [wealth,pot,z,Rat.div_def,Rat.zero_mul,Rat.add_zero,pow]; exact Rat.le_refl
  have z := docMono _ _ b
  have e : docs (g:=g) (k:=k) (m:=m) (fun _ => 1) = (size g k m:Rat) := by
    simp only [docs,slots,const,size,Rat.natCast_mul]; grind
  rw [e] at z
  unfold docs slots at z
  simp only [obsTotal] at z
  exact z
end Upper
end Boundless.Curated.CS_J_FAIR_0024.Passive

namespace Boundless.Curated.CS_J_FAIR_0024.Passive
namespace Upper
open Few Lower
variable {g k m n l : Nat} {ε : Rat}

theorem sel (x : Doc g k m) (f : Doc g k m → Rat) :
    docs (fun y => point y x*f y) = f x := by
  have e (y : Doc g k m) : point y x*f y = f x*point x y := by
    unfold point; by_cases h : y=x <;> simp [h,Ne.symm]
  simp only [e,docsScale,pointMass,Rat.mul_one]

theorem docSwitch (f : Doc g k m → Fin l → Rat) :
    docs (fun x => total (f x)) = total (fun t => docs (fun x => f x t)) :=
  (exchangeDocs (fun t x => f x t)).symm

def merit (w : Attention g k) (R : Policy g k m) (f : Doc g k m → Rat) :=
  docs (fun x => hit w R x*f x)

theorem expand (w : Attention g k) (R : Policy g k m) (f : Doc g k m → Rat) :
    merit w R f = total (fun t => R.prob t*slots (fun i => w.weight i * f (R.rank t i))) := by
  have mul {l : Nat} (a : Fin l → Rat) (b : Rat) :
      total a*b = total (fun i => a i*b) := by
    rw [Rat.mul_comm,←scale]
    congr 1; funext i; rw [Rat.mul_comm]
  have u (t : Fin R.seeds) (x : Doc g k m) :
      R.prob t * slots (fun i => w.weight i * point x (R.rank t i)) * f x =
      R.prob t * slots (fun i => w.weight i * (point x (R.rank t i)*f x)) := by
    rw [Rat.mul_assoc]
    simp only [slots,mul,Rat.mul_assoc]
  unfold merit hit
  simp only [mul,u]
  rw [docSwitch]
  congr 1
  funext t
  rw [docsScale]
  congr 1
  unfold slots
  rw [docSwitch]
  congr 1; funext r
  rw [docSwitch]
  simp only [docsScale,sel]

theorem pop (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (w : Attention g k) (R : Policy g k m) (p : Preference g k m) :
    (size g k m:Rat)*merit w R (chance p) = ((k*g:Nat):Rat)*value w p R := by
  have kp := Rat.natCast_pos.mpr (Nat.mul_pos hk hg)
  have np := Rat.natCast_pos.mpr (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) hm)
  have e (x : Doc g k m) : (size g k m:Rat)*(hit w R x*chance p x) = hit w R x*borda p x := by
    rw [Rat.mul_comm,Rat.mul_assoc,chance,Rat.div_mul_cancel (by grind)]
  unfold merit
  rw [← docsScale]
  simp only [e]
  change merit w R (borda p) = _
  rw [expand,value,Rat.mul_comm ((k*g:Nat):Rat),Rat.div_mul_cancel (by grind)]

def empirical (w : Attention g k) (R : Policy g k m) (s : Data g k m) :=
  (m:Rat)*merit w R (fun x => wins x s)

theorem empiricalBound (w : Attention g k) (R : Policy g k m) (s : Data g k m) :
    0 ≤ empirical w R s ∧ empirical w R s ≤ ((m*(k*g)*s.length:Nat):Rat) := by
  have a := docMono (fun _ => 0) (fun x => hit w R x*wins x s)
    (fun x => Rat.mul_nonneg (hitRange w R x).1 (winsRange x s).1)
  have b := docMono (fun x => hit w R x*wins x s) (fun x => s.length*hit w R x)
    (by intro x; rw [Rat.mul_comm (s.length:Rat)]; exact Rat.mul_le_mul_of_nonneg_left (winsRange x s).2 (hitRange w R x).1)
  rw [docsScale,totalHit] at b
  have z : docs (g:=g) (k:=k) (m:=m) (fun _ => 0) = 0 := by simp [docs,slots,const]
  rw [z] at a
  have u := Rat.mul_le_mul_of_nonneg_left b (Rat.natCast_nonneg (a:=m))
  unfold empirical merit
  rw [Rat.natCast_mul,Rat.natCast_mul]
  exact ⟨Rat.mul_nonneg Rat.natCast_nonneg a,by grind⟩

theorem near {α : Type} (x : α) (f : α → Rat) (b : Nat)
    (h : ∀ t, 0 ≤ f t ∧ f t ≤ (b:Rat)) :
    ∃ a, ∀ t, f t ≤ f a + 1 := by
  apply Classical.byContradiction
  intro bad
  have aux (n : Nat) : ∃ a, (n:Rat) ≤ f a := by
    induction n with
    | zero => exact ⟨x,by have := (h x).1; grind⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      apply Classical.byContradiction
      intro q
      apply bad
      refine ⟨a,?_⟩
      intro t
      have : ¬ ((n+1:Nat):Rat) ≤ f t := fun v => q ⟨t,v⟩
      rw [Rat.natCast_add] at this
      grind
  obtain ⟨a,ha⟩ := aux (b+1)
  rw [Rat.natCast_add] at ha
  have := (h a).2
  grind

theorem learn (hg : 0 < g) (hm : 0 < m) (he : 0 ≤ ε) (w : Attention g k) :
    ∃ A : Learner g k m ε, ∀ s R, fair ε R →
      empirical w R s ≤ empirical w (A s).val s + 1 := by
  let a : Key g k m := key ⟨0,hm⟩
  let x : {R : Policy g k m // fair ε R} := ⟨oracle hg a,oracleFair hg a ε he⟩
  have h (s : Data g k m) := near x (fun R => empirical w R.val s) (m*(k*g)*s.length)
    (fun R => empiricalBound w R.val s)
  exact ⟨fun s => (h s).choose,fun s R hR => (h s).choose_spec ⟨R,hR⟩⟩

theorem empiricalMean (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (w : Attention g k) (R : Policy g k m) (n : Nat) :
    observe p (empirical w R) n [] = (m:Rat)*n*merit w R (chance p) := by
  change observe p (fun s => (m:Rat)*docs (fun x => hit w R x*wins x s)) n [] = _
  rw [obsScale hg hk hm,Rat.mul_assoc]
  congr 1
  unfold merit
  rw [← docsScale]
  have e (x : Doc g k m) :
      observe p (fun s => hit w R x*wins x s) n [] = n*(hit w R x*chance p x) := by
    rw [obsScale hg hk hm,expectedWins hg hk hm,wins]; grind
  unfold docs slots
  simp only [← obsTotal,e]

theorem upperOne (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (w : Attention g k) (R : Policy g k m)
    (η : Rat) (h : fine η) (n : Nat) (s : Data g k m) (hs : s.length=n) :
    η*empirical w R s ≤
      (m:Rat)*span m*((k*g:Nat):Rat)+4*span m*potAll p η n s +
      ((m:Rat)*n*tax η)*merit w R (chance p) := by
  have e (x : Doc g k m) :
      (η*m)*(hit w R x*wins x s) ≤
      ((m:Rat)*span m)*hit w R x + (4*span m)*wealth p η (degree n m) x s +
      ((m:Rat)*n*tax η)*(hit w R x*chance p x) := by
    have z := floorBound hg hk hm p η h x s (degree n m) (by rw [hs]; exact degLarge n m)
    have pp : 0 < wealth p η (degree n m) x s := by
      have := level _ _ z
      unfold wealth pot
      exact Rat.pow_pos (by grind)
    have sl : 0 < span m := Rat.natCast_pos.mpr (by omega)
    have a := Rat.mul_le_mul_of_nonneg_right (cap n m hm _ z) (hitRange w R x).1
    have b := Rat.mul_le_mul_of_nonneg_right (hitRange w R x).2 (Rat.le_of_lt (Rat.mul_pos sl pp))
    change (m:Rat)*balance p η x s*hit w R x ≤
      ((m:Rat)*span m+2*span m*wealth p η (degree n m) x s)*hit w R x at a
    unfold balance at a; rw [hs] at a
    grind
  have q := docMono _ _ e
  rw [docsScale,docsAdd,docsAdd,docsScale,docsScale,docsScale,totalHit] at q
  unfold empirical
  rw [← Rat.mul_assoc]
  exact q

theorem empiricalRisk (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (w : Attention g k) (R : Policy g k m)
    (A : Learner g k m ε) (ha : ∀ s, empirical w R s ≤ empirical w (A s).val s + 1)
    (η : Rat) (h : fine η) (n : Nat) :
    η*((m:Rat)*n*merit w R (chance p)) ≤
      5*span m*(size g k m:Rat) + ((m:Rat)*n*tax η)*
      observe p (fun s => merit w (A s).val (chance p)) n [] + η := by
  let c := (m:Rat)*span m*((k*g:Nat):Rat)
  let f := fun s => merit w (A s).val (chance p)
  have e (s : Data g k m) (hs : s.length=n+([]:Data g k m).length) :
      η*empirical w R s ≤ c + 4*span m*potAll p η n s + ((m:Rat)*n*tax η)*f s + η := by
    have b := Rat.mul_le_mul_of_nonneg_left (ha s) (Rat.le_of_lt h.1)
    have t := upperOne hg hk hm p w (A s).val η h n s (by simpa using hs)
    unfold c f
    grind
  have q := obsMono hg hk hm p _ _ n [] e
  rw [obsScale hg hk hm,empiricalMean hg hk hm,obsAdd,obsAdd,obsAdd,
    obsConst hg hk hm,obsConst hg hk hm,obsScale hg hk hm,obsScale hg hk hm] at q
  have a := Rat.mul_le_mul_of_nonneg_left (potBudget hg hk hm p η h n)
    (show 0 ≤ span m by exact Rat.natCast_nonneg)
  have z : c = span m*(size g k m:Rat) := by unfold c size; rw [Rat.natCast_mul]; grind
  rw [z] at q
  unfold f at q
  grind

theorem risk (hg : 0 < g) (hk : 0 < k) (hm : 0 < m)
    (p : Preference g k m) (w : Attention g k) (R : Policy g k m)
    (A : Learner g k m ε) (ha : ∀ s, empirical w R s ≤ empirical w (A s).val s + 1)
    (η : Rat) (h : fine η) (n : Nat) :
    η*n*regret w p A n R ≤ 5*span m*(size g k m:Rat) + η + 40*η^2*n := by
  have np := Rat.natCast_pos.mpr (show 0 < size g k m from Nat.mul_pos (Nat.mul_pos hk hg) hm)
  let U := fun s => value w p (A s).val
  let M := fun s => merit w (A s).val (chance p)
  have a : observe p U n [] ≤ 1 := by
    have t := obsMono hg hk hm p U (fun _ => 1) n []
      (fun s _ => (valueRange hg hk hm p w (A s).val).2)
    rw [obsConst hg hk hm] at t; exact t
  have b : (size g k m:Rat)*observe p M n [] = ((k*g:Nat):Rat)*observe p U n [] := by
    rw [← obsScale hg hk hm,← obsScale hg hk hm]
    unfold M U
    simp only [pop hg hk hm]
  have id (x y : Rat) (e : (size g k m:Rat)*x = ((k*g:Nat):Rat)*y) :
      (m:Rat)*x = y := by
    apply Rat.le_antisymm
    all_goals
      apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (Nat.mul_pos hk hg))
      unfold size at e
      rw [Rat.natCast_mul] at e
      grind
  have z := id _ _ b
  have t := id _ _ (pop hg hk hm w R p)
  have v := empiricalRisk hg hk hm p w R A ha η h n
  have q := Rat.mul_le_mul_of_nonneg_left a (Rat.mul_nonneg (sq η)
    (show 0 ≤ (n:Rat) from Rat.natCast_nonneg))
  have d := congrArg (fun x : Rat => η*n*x) t
  have e := congrArg (fun x : Rat => (n:Rat)*tax η*x) z
  unfold M U tax at *
  unfold regret
  grind
end Upper
end Boundless.Curated.CS_J_FAIR_0024.Passive

namespace Boundless.Curated.CS_J_FAIR_0024.Passive
namespace Upper
open Few Lower
variable {g k m n : Nat} {ε : Rat}

theorem optimize (n D : Nat) (hp : 0 < D) (hn : D ≤ n) (r : Rat)
    (h : ∀ η, fine η → η*n*r ≤ 10*(D:Rat) + η + 40*η^2*n) :
    (max r 0)^2 ≤ 9437184*((D:Rat)/n) := by
  have dn := Rat.natCast_pos.mpr hp
  have nn := Rat.natCast_pos.mpr (show 0 < n by omega)
  obtain ⟨t,ht,h1,h2⟩ := blockSize n D (by omega) hp
  have up : t^2*D ≤ 4*n := by
    rcases h2 with rfl|h2
    · simp; omega
    · exact h2
  have a := Rat.natCast_le_natCast.mpr h1
  have b := Rat.natCast_le_natCast.mpr up
  rw [Rat.natCast_mul,Rat.natCast_pow] at a
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_mul 4] at b
  have tp := Rat.natCast_pos.mpr ht
  let η := (128*(t:Rat))⁻¹
  have ep : 0 < η := Rat.inv_pos.mpr (by grind)
  have e : 128*(t:Rat)*η = 1 := Rat.mul_inv_cancel _ (by grind)
  have small : fine η := by
    have u := Rat.natCast_le_natCast.mpr (show 1 ≤ t by omega)
    have := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt ep)
    unfold fine; grind
  have v : η^2*n ≤ (D:Rat)/16384 := by
    have z := Rat.mul_le_mul_of_nonneg_left a (sq η)
    have := congrArg (fun x : Rat => x^2*D) e
    grind
  have k : η*n*max r 0 ≤ 12*(D:Rat) := by
    have y := h η small
    have z := Rat.natCast_le_natCast.mpr (show 1 ≤ D by omega)
    unfold fine at small
    rw [Rat.max_def]; split <;> grind
  have j : (n:Rat)*max r 0 ≤ 1536*t*D := by
    have z := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt tp)
    have := congrArg (fun x : Rat => x*n*max r 0) e
    grind
  have q := monoPow _ _ (Rat.mul_nonneg (Rat.le_of_lt nn) (show 0 ≤ max r 0 by grind)) j 2
  have y := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt dn)
  apply Rat.le_of_mul_le_mul_left _ nn
  rw [show (n:Rat)*(9437184*((D:Rat)/n)) = 9437184*D by
    rw [Rat.mul_comm, Rat.mul_assoc,Rat.div_mul_cancel (by grind)]]
  apply Rat.le_of_mul_le_mul_left _ nn
  grind

theorem fullUpper (g k m n : Nat) (hg : 2 ≤ g) (hk : 1 ≤ k) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (ε : Rat) (he : 0 ≤ ε) (w : Attention g k) :
    ∃ A : Learner g k m ε, ∀ p : Preference g k m, ∀ R : Policy g k m, fair ε R →
      (max (regret w p A n R) 0)^2 ≤ 9437184 * rate g k m n := by
  have gp : 0 < g := by omega
  have mp : 0 < m := by omega
  have np := Rat.natCast_pos.mpr hn
  have sz : 0 < size g k m := Nat.mul_pos (Nat.mul_pos hk gp) mp
  have lg : 1 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr hm
  let D := size g k m * m.log2
  have dp : 0 < D := Nat.mul_pos sz lg
  obtain ⟨A,hA⟩ := learn gp mp he w
  refine ⟨A,?_⟩
  intro p R hR
  change (max (regret w p A n R) 0)^2 ≤ 9437184 * min 1 ((D:Rat)/n)
  by_cases h : D ≤ n
  · have eq : (D:Rat)/n ≤ 1 := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
        (Rat.le_of_lt (Rat.inv_pos.mpr np))
      rw [Rat.mul_inv_cancel _ (by grind)] at this
      rw [Rat.div_def]; exact this
    rw [show min 1 ((D:Rat)/n) = (D:Rat)/n by grind]
    apply optimize n D dp h
    intro η hη
    have t := risk gp hk mp p w R A (fun s => hA s R hR) η hη n
    have a := Rat.natCast_le_natCast.mpr lg
    have b : span m ≤ 2*(m.log2:Rat) := by unfold span; rw [Rat.natCast_add]; grind
    have := Rat.mul_le_mul_of_nonneg_right b (Rat.natCast_nonneg (a:=size g k m))
    unfold D
    rw [Rat.natCast_mul]
    grind
  · have eq : 1 ≤ (D:Rat)/n := by
      have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (show n ≤ D by omega))
        (Rat.le_of_lt (Rat.inv_pos.mpr np))
      rw [Rat.mul_inv_cancel _ (by grind)] at this
      rw [Rat.div_def]; exact this
    have l := obsMono gp hk mp p (fun _ => 0) (fun s => value w p (A s).val) n []
      (fun s _ => (valueRange gp hk mp p w (A s).val).1)
    rw [obsConst gp hk mp] at l
    have r : max (regret w p A n R) 0 ≤ 1 := by
      have := valueRange gp hk mp p w R
      unfold regret; grind
    have := monoPow _ _ (show 0 ≤ max (regret w p A n R) 0 by grind) r 2
    grind
end Upper
end Boundless.Curated.CS_J_FAIR_0024.Passive

open Boundless.Curated.CS_J_FAIR_0024
theorem BR.solution : Boundless.Curated.CS_J_FAIR_0024.OpenProblem := by
  refine ⟨1/1048576,9437184,by grind,by grind,?_⟩
  intro g k m n hg hk hm hn ε he w
  exact ⟨Passive.Upper.fullUpper g k m n hg hk hm hn ε he w,
    Passive.Lower.fullLower g k m n hg hk hm hn ε he w⟩
#print axioms BR.solution
