import Boundless.Problems.Curated.CS_H_CI_0102
-- Bin Huang (@benny108), assisted by OpenAI Codex. CS-H-CI-0102, Boundless Research TST-4.


namespace Boundless.Curated.CS_H_CI_0102
variable {n : Nat}

theorem factor (d : Panel n) (p : World) :
    sufficient d p ↔ ∀ i, effect d p i = 0 := by
  constructor
  · rintro ⟨f,h⟩ i
    unfold effect
    rw [h,h,(d.collision i true i false).mpr rfl]
    grind
  · intro h
    classical
    let hit (r : Nat) := ∃ i, d.repr (d.text i false) = r
    refine ⟨fun r => if e : hit r then p (d.text (Classical.choose e) false) else 0,?_⟩
    intro i a
    have v : hit (d.repr (d.text i a)) := ⟨i,(d.collision i false i a).mpr rfl⟩
    simp only [dite_eq_left v]
    have eq := (d.collision _ false i a).mp (Classical.choose_spec v)
    rw [eq]
    cases a with
    | false => rfl
    | true => have e := h i; unfold effect at e; grind

theorem separated (d : Panel n) (p : World) (h : alternative d false p)
    (i : Fin n) : ¬ sufficient d p := by
  intro null
  obtain ⟨s,h⟩ := h
  have u := h i
  rw [(factor d p).mp null i] at u
  have pos := (d.signal i).1
  cases e : s (d.block i) <;> simp [e] at u <;> grind

theorem bitLaw (d : Panel n) (p : World) (i : Fin n) (z : Bool) :
    (bern (!z) (p (d.text i false)) + bern z (p (d.text i true)))/2 =
      if z then (1+effect d p i)/2 else (1-effect d p i)/2 := by
  cases z <;> simp [bern,effect,Rat.div_def] <;> grind

theorem centeredStrong (d : Panel n) (s : Bits n) :
    ∃ p, valid p ∧ (∀ i, (if s (d.block i) then effect d p i else -effect d p i) = d.gap i) ∧ alternative d false p ∧
      ∀ i, p (d.text i true) + p (d.text i false) = 1 := by
  classical
  let hit (x : Text) := ∃ u : Fin n × Bool, d.text u.1 u.2 = x
  let q (u : Fin n × Bool) :=
    if u.2 = s (d.block u.1) then (1+d.gap u.1)/2 else (1-d.gap u.1)/2
  let p : World := fun x => if e : hit x then q (Classical.choose e) else 0
  have read (i : Fin n) (a : Bool) : p (d.text i a) = q (i,a) := by
    have v : hit (d.text i a) := ⟨(i,a),rfl⟩
    unfold p
    simp only [dite_eq_left v]
    have e := d.distinct _ _ i a (Classical.choose_spec v)
    rw [show Classical.choose v = (i,a) from Prod.ext e.1 e.2]
  refine ⟨p,?_,?_,⟨s,?_⟩,?_⟩
  · intro x
    unfold p
    split
    · rename_i e
      have h := d.signal (Classical.choose e).1
      unfold q
      split <;> unfold prob <;> grind
    · unfold prob; grind
  all_goals
    intro i
    cases e : s (d.block i) <;> simp [effect,read,q,e] <;> grind
end Boundless.Curated.CS_H_CI_0102

namespace Boundless.Curated.CS_H_CI_0102
variable {n m : Nat}

theorem linear (f g : Bits n → Rat) :
    sumBits n (fun i => f i + g i) = sumBits n f + sumBits n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBits,ih]
    grind

theorem scale (c : Rat) (f : Bits n → Rat) :
    sumBits n (fun i => c * f i) = c * sumBits n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumBits,ih,Rat.mul_add]

theorem swap (f : Bits n → Bits m → Rat) :
    sumBits n (fun i => sumBits m (f i)) =
      sumBits m (fun j => sumBits n (fun i => f i j)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumBits,linear]
    rw [ih (fun i => f (Fin.cases false i)),ih (fun i => f (Fin.cases true i))]

def twist (u x : Bits n) : Bits n := fun i => xor (u i) (x i)

theorem permute (u : Bits n) (f : Bits n → Rat) :
    sumBits n (fun x => f (twist u x)) = sumBits n f := by
  induction n with
  | zero =>
    have h : twist u (fun _ => false) = (fun _ => false) := by
      funext i; exact Fin.elim0 i
    simp only [sumBits,h]
  | succ n ih =>
    have h (b : Bool) (x : Bits n) :
        twist u (Fin.cases b x) = Fin.cases (xor (u 0) b) (twist (u ∘ Fin.succ) x) := by
      funext i
      cases i using Fin.cases <;> simp [twist]
    simp only [sumBits,h]
    rw [ih (u ∘ Fin.succ) (fun x => f (Fin.cases (xor (u 0) false) x)),
        ih (u ∘ Fin.succ) (fun x => f (Fin.cases (xor (u 0) true) x))]
    cases u 0 <;> simp [Rat.add_comm]

theorem splitProd (f : Fin (n+1) → Rat) :
    product f = f 0 * product (fun i : Fin n => f i.succ) := by
  simp [product,List.finRange_succ,Function.comp_def]

theorem tensor (f : Fin n → Bool → Rat) :
    sumBits n (fun x => product fun i => f i (x i)) / 2^n =
      product (fun i => (f i false + f i true)/2) := by
  induction n with
  | zero => simp [product,sumBits,Rat.pow_zero]; grind
  | succ n ih =>
    rw [sumBits,splitProd]
    simp only [splitProd (n:=n),Fin.cases_zero,Fin.cases_succ,scale]
    rw [← ih (fun i => f i.succ),Rat.pow_succ]
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind

def decode (x z : Bits n) : Bits n := twist (fun i => !(x i)) z

def signLaw (d : Panel n) (p : World) (z : Bits n) :=
  product fun i => if z i then (1+effect d p i)/2 else (1-effect d p i)/2

theorem residual (d : Panel n) (p : World) (f : Bits n → Rat) :
    reject d p (fun x y => f (decode x y)) =
      sumBits n (fun z => f z * signLaw d p z) := by
  let mass (x y : Bits n) := product fun i => bern (y i) (p (d.text i (x i)))
  have flip (x : Bits n) :
      sumBits n (fun y => f (decode x y) * mass x y) =
        sumBits n (fun z => f z * mass x (decode x z)) := by
    have inv (z : Bits n) : decode x (decode x z) = z := by
      funext i; simp [decode,twist]
    rw [← permute (fun i => !(x i)) (fun y => f (decode x y) * mass x y)]
    change sumBits n (fun z => f (decode x (decode x z)) * mass x (decode x z)) = _
    simp only [inv]
  have dist (z : Bits n) :
      sumBits n (fun x => mass x (decode x z)) / 2^n = signLaw d p z := by
    unfold mass decode twist
    rw [tensor (fun i b => bern (xor (!b) (z i)) (p (d.text i b)))]
    unfold signLaw
    congr 1
    funext i
    simpa using bitLaw d p i (z i)
  change sumBits n (fun x => sumBits n (fun y => f (decode x y) * mass x y)) / 2^n = _
  simp only [flip]
  rw [swap (fun x z => f z * mass x (decode x z))]
  simp only [scale,← dist,Rat.div_def]
  rw [Rat.mul_comm,← scale]
  congr 1
  funext i
  grind

def oriented (d : Panel n) (s z : Bits n) :=
  product fun i => if z i = s (d.block i) then (1+d.gap i)/2 else (1-d.gap i)/2

def act (d : Panel n) (u z : Bits n) := twist (u ∘ d.block) z

theorem equivariant (d : Panel n) (s u z : Bits n) :
    oriented d (twist u s) (act d u z) = oriented d s z := by
  unfold oriented
  congr 1
  funext i
  simp [act,twist]

theorem invariant (d : Panel n) (u z : Bits n) :
    mixture d (act d u z) = mixture d z := by
  change sumBits n (fun s => oriented d s (act d u z)) / 2^n =
    sumBits n (fun s => oriented d s z) / 2^n
  rw [← permute u (fun s => oriented d s (act d u z))]
  simp only [equivariant]

def threshold (d : Panel n) (z : Bits n) : Rat :=
  if 1/2^n ≤ mixture d z then 1 else 0

theorem samePower (d : Panel n) (s t : Bits n) :
    sumBits n (fun z => threshold d z * oriented d s z) =
      sumBits n (fun z => threshold d z * oriented d t z) := by
  let u := twist s t
  have e : twist u t = s := by funext i; simp [u,twist]
  rw [← permute (u ∘ d.block) (fun z => threshold d z * oriented d s z)]
  change sumBits n (fun z => threshold d (act d u z) * oriented d s (act d u z)) = _
  rw [← e]
  simp only [equivariant,threshold,invariant]

theorem exactLaw (d : Panel n) (p : World) (h : alternative d true p) :
    ∃ s, signLaw d p = oriented d s := by
  obtain ⟨s,h⟩ := h
  refine ⟨s,?_⟩
  funext z
  unfold signLaw oriented
  congr 1
  funext i
  specialize h i
  cases e : s (d.block i) <;> cases b : z i <;> simp [e] at h ⊢ <;> grind

theorem uniformLaw (d : Panel n) (p : World) (h : sufficient d p) (z : Bits n) :
    signLaw d p z = 1/2^n := by
  have aux (m : Nat) : product (fun _ : Fin m => (1:Rat)/2) = 1/2^m := by
    induction m with
    | zero => simp [product,Rat.pow_zero]; grind
    | succ m ih =>
      rw [splitProd,ih,Rat.pow_succ]
      simp only [Rat.div_def,Rat.inv_mul_rev]
      grind
  rw [← aux]
  unfold signLaw
  congr 1
  funext i
  rw [(factor d p).mp h]
  split <;> grind

theorem constSum (n : Nat) (c : Rat) : sumBits n (fun _ => c) = 2^n*c := by
  induction n with
  | zero => simp [sumBits,Rat.pow_zero]
  | succ n ih => rw [sumBits,ih,Rat.pow_succ]; grind

theorem sumLe (f g : Bits n → Rat) (h : ∀ i, f i ≤ g i) : sumBits n f ≤ sumBits n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [sumBits,sumBits]
    have a := ih _ _ (fun i => h (Fin.cases false i))
    have b := ih _ _ (fun i => h (Fin.cases true i))
    grind

def avg (f : Bits n → Rat) := sumBits n f / 2^n

theorem avgConst (n : Nat) (c : Rat) : avg (n:=n) (fun _ => c) = c := by
  have h : (0:Rat) < 2^n := Rat.pow_pos (by grind)
  have u := Rat.mul_inv_cancel ((2:Rat)^n) (by grind)
  rw [avg,constSum,Rat.div_def]
  grind

theorem avgLe (f g : Bits n → Rat) (h : ∀ i, f i ≤ g i) : avg f ≤ avg g := by
  have pos : (0:Rat) < ((2:Rat)^n)⁻¹ := Rat.inv_pos.mpr (Rat.pow_pos (by grind))
  unfold avg
  rw [Rat.div_def,Rat.div_def,Rat.mul_comm,Rat.mul_comm (sumBits n g)]
  exact Rat.mul_le_mul_of_nonneg_left (sumLe _ _ h) (by grind)

theorem avgSwap (f : Bits n → Bits m → Rat) :
    avg (fun i => sumBits m (f i)) = sumBits m (fun j => avg (fun i => f i j)) := by
  unfold avg
  rw [swap f,Rat.div_def,Rat.mul_comm,← scale]
  congr 1
  funext j
  rw [Rat.div_def,Rat.mul_comm]

theorem avgScale (a : Rat) (f : Bits n → Rat) :
    avg (fun x => a*f x) = a*avg f := by
  unfold avg
  rw [scale,Rat.div_def,Rat.div_def]
  grind

def reduced (t : Test n) (z : Bits n) := avg (fun x => t x (decode x z))

theorem reduction (d : Panel n) (p : World)
    (h : ∀ i, p (d.text i true) + p (d.text i false) = 1) (t : Test n) :
    reject d p t = sumBits n (fun z => signLaw d p z * reduced t z) := by
  have point (x z : Bits n) :
      product (fun i => bern (decode x z i) (p (d.text i (x i)))) = signLaw d p z := by
    unfold signLaw
    congr 1
    funext i
    specialize h i
    cases hx : x i <;> cases hz : z i <;> simp [decode,twist,bern,hx,hz,effect,Rat.div_def] <;> grind
  let F (x z : Bits n) := signLaw d p z * t x (decode x z)
  have e (x : Bits n) :
      sumBits n (fun y => t x y * product (fun i => bern (y i) (p (d.text i (x i))))) =
        sumBits n (F x) := by
    rw [← permute (fun i => !(x i)) (fun y => t x y * product (fun i => bern (y i) (p (d.text i (x i)))))]
    congr 1
    funext z
    change t x (decode x z) * product (fun i => bern (decode x z i) (p (d.text i (x i)))) = _
    rw [point,Rat.mul_comm]
  simp only [reject,e]
  exact (avgSwap F).trans (by simp only [F,avgScale,reduced])

theorem normalized (d : Panel n) : sumBits n (mixture d) = 1 := by
  change sumBits n (fun z => avg (fun s => oriented d s z)) = _
  rw [← avgSwap (fun s z => oriented d s z)]
  have each (s : Bits n) : sumBits n (oriented d s) = 1 := by
    let f (i : Fin n) (b : Bool) := if b = s (d.block i) then (1+d.gap i)/2 else (1-d.gap i)/2
    have e : (fun i => (f i false + f i true)/2) = fun _ => (1:Rat)/2 := by
      funext i
      cases h : s (d.block i) <;> simp [f,h,Rat.div_def] <;> grind
    have u := tensor f
    rw [e] at u
    have w : product (fun _ : Fin n => (1:Rat)/2) = 1/2^n := by
      apply Eq.trans _ (uniformLaw d (fun _ => 1/2) ⟨fun _ => 1/2,fun _ _ => rfl⟩ (fun _ => false))
      unfold signLaw
      congr 1
      funext i
      simp [effect]; grind
    rw [w] at u
    have a : (0:Rat) < 2^n := Rat.pow_pos (by grind)
    have b := congrArg (fun x : Rat => x*2^n) u
    simp only [Rat.div_mul_cancel (show (2:Rat)^n ≠ 0 by grind)] at b
    exact b
  simp only [each,avgConst]

theorem mixtureMean (d : Panel n) (f : Bits n → Rat) :
    avg (fun s => sumBits n (fun z => f z * oriented d s z)) =
      sumBits n (fun z => f z * mixture d z) := by
  rw [avgSwap (fun s z => f z * oriented d s z)]
  simp only [avgScale]
  rfl

theorem exactRisk (d : Panel n) :
    minimax d (alternative d true) (overlap d) := by
  constructor
  · let f := threshold d
    let t : Test n := fun x y => f (decode x y)
    let a := sumBits n (fun z => f z * (1/2^n))
    let pow := sumBits n (fun z => f z * mixture d z)
    refine ⟨t,a,1-pow,⟨?_,?_,?_⟩,?_⟩
    · intro x y
      unfold t f threshold prob
      split <;> grind
    · intro p _ h
      unfold t a
      rw [residual]
      simp only [uniformLaw d p h]
      grind
    · intro p _ h
      obtain ⟨s,e⟩ := exactLaw d p h
      have u : pow = sumBits n (fun z => f z * oriented d s z) := by
        unfold pow
        rw [← mixtureMean]
        have v (i : Bits n) := samePower d i s
        unfold f
        simp only [v,avgConst]
      unfold t
      rw [residual,e,u]
      grind
    · have point (z : Bits n) :
          f z * (1/2^n) + mixture d z =
          min (1/2^n) (mixture d z) + f z * mixture d z := by
        unfold f threshold
        split <;> grind
      have e := congrArg (sumBits n) (funext point)
      rw [linear,linear,normalized] at e
      unfold a pow overlap
      grind
  · intro t a b h
    let r := reduced t
    have legalR (z : Bits n) : prob (r z) := by
      have lo := avgLe (fun _ => 0) (fun x => t x (decode x z)) (fun x => (h.1 x _).1)
      have hi := avgLe (fun x => t x (decode x z)) (fun _ => 1) (fun x => (h.1 x _).2)
      rw [avgConst] at lo hi
      exact ⟨lo,hi⟩
    have size : sumBits n (fun z => r z * (1/2^n)) ≤ a := by
      let p : World := fun _ => 1/2
      have null : sufficient d p := ⟨p ∘ (fun _ => []),fun _ _ => rfl⟩
      have u := h.2.1 p (by intro x; unfold prob p; grind) null
      rw [reduction d p (by intro i; unfold p; grind)] at u
      simp only [uniformLaw d p null,Rat.mul_comm (1/2^n)] at u
      exact u
    have power (s : Bits n) : 1-b ≤ sumBits n (fun z => r z * oriented d s z) := by
      obtain ⟨p,hp,hs,_,hc⟩ := centeredStrong d s
      have u := h.2.2 p hp ⟨s,hs⟩
      have eq : signLaw d p = oriented d s := by
        funext z
        unfold signLaw oriented
        congr 1
        funext i
        specialize hs i
        cases e : s (d.block i) <;> cases z i <;> simp [e] at hs ⊢ <;> grind
      rw [reduction d p hc,eq] at u
      simp only [Rat.mul_comm (oriented d s _)] at u
      unfold r
      grind
    have v := avgLe (fun _ => 1-b) (fun s => sumBits n (fun z => r z * oriented d s z)) power
    rw [avgConst,mixtureMean] at v
    have point (z : Bits n) : min (1/2^n) (mixture d z) + r z * mixture d z ≤
        r z * (1/2^n) + mixture d z := by
      obtain ⟨l,u⟩ := legalR z
      by_cases e : (1:Rat)/2^n ≤ mixture d z
      · have m := Rat.mul_nonneg (show 0 ≤ 1-r z by grind) (show 0 ≤ mixture d z - 1/2^n by grind)
        grind
      · have m := Rat.mul_nonneg l (show 0 ≤ 1/2^n - mixture d z by grind)
        grind
    have w := sumLe _ _ point
    rw [linear,linear,normalized] at w
    unfold overlap
    grind
end Boundless.Curated.CS_H_CI_0102

namespace Boundless.Curated.CS_H_CI_0102
variable {n : Nat}

theorem singletonFlat (d : Panel n) (inj : ∀ i j, d.block i = d.block j → i = j)
    (z : Bits n) : mixture d z = 1/2^n := by
  classical
  have uniform (y : Bits n) : mixture d y = mixture d z := by
    let u : Bits n := fun b =>
      if h : ∃ i, d.block i = b then twist y z (Classical.choose h) else false
    have e : act d u z = y := by
      funext i
      have hi : ∃ j, d.block j = d.block i := ⟨i,rfl⟩
      have eq : Classical.choose hi = i := inj _ _ (Classical.choose_spec hi)
      simp only [act,twist,Function.comp_apply,u,dite_eq_left hi,eq]
      cases y i <;> cases z i <;> rfl
    exact (congrArg (mixture d) e.symm).trans (invariant d u z)
  have v := normalized d
  have e : mixture d = fun _ => mixture d z := funext uniform
  rw [e,constSum] at v
  have h : (0:Rat) < 2^n := Rat.pow_pos (by grind)
  have a := Rat.mul_inv_cancel ((2:Rat)^n) (by grind)
  rw [Rat.div_def]
  calc
    _ = ((2:Rat)^n * mixture d z) * ((2:Rat)^n)⁻¹ := by
      rw [Rat.mul_comm ((2:Rat)^n),Rat.mul_assoc,a,Rat.mul_one]
    _ = _ := by rw [v]

theorem singletonOverlap (d : Panel n) (inj : ∀ i j, d.block i = d.block j → i = j) :
    overlap d = 1 := by
  have h (z : Bits n) : min (1/2^n) (mixture d z) = mixture d z := by
    rw [singletonFlat d inj]
    grind
  simp only [overlap,h,normalized]

theorem zeroTest (d : Panel n) (alt : World → Prop) :
    controls d alt (fun _ _ => 0) 0 1 := by
  have zero (p : World) : reject d p (fun _ _ => 0) = 0 := by
    simp only [reject,Rat.zero_mul,constSum,Rat.mul_zero,Rat.div_def]
  refine ⟨fun _ _ => ?_,?_,?_⟩
  · unfold prob; grind
  · intro p _ _; rw [zero]; grind
  · intro p _ _; rw [zero]; grind

theorem exactSubset (d : Panel n) (p : World) (h : alternative d true p) :
    alternative d false p := by
  obtain ⟨s,h⟩ := h
  refine ⟨s,fun i => ?_⟩
  specialize h i
  simp only [Bool.false_eq_true,ite_false,ite_true] at h ⊢
  grind

theorem singletonRisk (d : Panel n) (inj : ∀ i j, d.block i = d.block j → i = j) :
    minimax d (alternative d false) 1 := by
  refine ⟨⟨_,_,_,zeroTest d _,by grind⟩,?_⟩
  intro t a b h
  rw [← singletonOverlap d inj]
  exact (exactRisk d).2 t a b ⟨h.1,h.2.1,fun p v e => h.2.2 p v (exactSubset d p e)⟩

theorem unrestricted (d : Panel n) (hn : 0 < n) :
    minimax d (fun p => ¬ sufficient d p) 1 := by
  refine ⟨⟨_,_,_,zeroTest d _,by grind⟩,?_⟩
  intro t a b h
  let independent : Panel n := {d with block := id}
  apply (singletonRisk independent (fun _ _ e => e)).2 t a b
  exact ⟨h.1,h.2.1,fun p v e => h.2.2 p v (separated independent p e ⟨0,hn⟩)⟩

end Boundless.Curated.CS_H_CI_0102

namespace Boundless.Curated.CS_H_CI_0102
variable {n : Nat}

def chi (d : Panel n) :=
  sumBits n (fun z => (2:Rat)^n * (mixture d z - 1/2^n)^2)

theorem localChi (N u x : Rat) (pos : 0<N) (one : N*u=1) :
    u+x ≤ 2*min u x + (N*(x-u)^2+u/4) := by
  have sq (v : Rat) : 0 ≤ v^2 := by
    rw [Rat.pow_succ,Rat.pow_one]
    by_cases h : 0≤v
    · exact Rat.mul_nonneg h h
    have := Rat.mul_nonneg (show 0≤ -v by grind) (show 0≤ -v by grind)
    grind
  have expand (y : Rat) : N*(y-u/2)^2 = N*y^2-y+u/4 := by
    calc
      _ = N*y^2 - (N*u)*y + (N*u)*u/4 := by grind
      _ = _ := by rw [one]; grind
  have le (y : Rat) : y ≤ N*y^2+u/4 := by
    have h := Rat.mul_nonneg (show 0≤N by grind) (sq (y-u/2))
    rw [expand] at h
    grind
  have a := le (x-u)
  have b := le (u-x)
  rw [show (u-x)^2=(x-u)^2 by grind] at b
  by_cases h : u ≤ x <;> grind

theorem chiBound (d : Panel n) (small : chi d ≤ 1/4) : 3/4 ≤ overlap d := by
  let u : Rat := 1/2^n
  have pos : (0:Rat) < 2^n := Rat.pow_pos (by grind)
  have one : (2:Rat)^n * u = 1 := by
    unfold u
    rw [Rat.div_def,Rat.one_mul,Rat.mul_inv_cancel _ (by grind)]
  have pt (z : Bits n) :
      u + mixture d z ≤ 2 * min u (mixture d z) +
        ((2:Rat)^n * (mixture d z - u)^2 + u/4) := by
    exact localChi _ _ _ pos one
  have b := sumLe _ _ pt
  rw [linear,linear,scale,linear,constSum,normalized,constSum] at b
  have e : (2:Rat)^n * (u/4) = 1/4 := by rw [Rat.div_def,Rat.div_def,← Rat.mul_assoc,one]
  rw [one,e] at b
  change 1 + 1 ≤ 2 * overlap d + (chi d + 1/4) at b
  grind

theorem weakFromChi (d : Panel n) (small : chi d ≤ 1/4)
    (t : Test n) (a b : Rat) (h : controls d (alternative d false) t a b) :
    3/4 ≤ a+b := by
  have low := chiBound d small
  have x := (exactRisk d).2 t a b ⟨h.1,h.2.1,fun p v e => h.2.2 p v (exactSubset d p e)⟩
  grind
end Boundless.Curated.CS_H_CI_0102

namespace Boundless.Curated.CS_H_CI_0102
variable {n : Nat}

theorem crossTensor (f g : Fin n → Bool → Rat) :
    2^n * sumBits n (fun z => (product fun i => f i (z i)) * (product fun i => g i (z i))) =
    product (fun i => 2*(f i false*g i false+f i true*g i true)) := by
  induction n with
  | zero => simp [product,sumBits,Rat.pow_zero]
  | succ n ih =>
    rw [sumBits,splitProd]
    simp only [splitProd (n:=n),Fin.cases_zero,Fin.cases_succ]
    simp only [show ∀ a b c d : Rat, a*b*(c*d)=a*c*(b*d) from fun _ _ _ _ => by grind,scale]
    rw [← ih (fun i => f i.succ) (fun i => g i.succ),Rat.pow_succ]
    grind

def moment (d : Panel n) := avg (fun s => product fun i =>
  if s (d.block i) then 1-d.gap i^2 else 1+d.gap i^2)

theorem crossLaw (d : Panel n) (s : Bits n) :
    2^n * sumBits n (fun z => oriented d (fun _ => false) z * oriented d s z) =
    product (fun i => if s (d.block i) then 1-d.gap i^2 else 1+d.gap i^2) := by
  let f (t : Bits n) (i : Fin n) (b : Bool) :=
    if b = t (d.block i) then (1+d.gap i)/2 else (1-d.gap i)/2
  refine (crossTensor (f (fun _ => false)) (f s)).trans ?_
  congr 1
  funext i
  cases h : s (d.block i) <;> simp [f,h] <;> grind

theorem momentLaw (d : Panel n) : moment d =
    2^n * sumBits n (fun z => mixture d z * mixture d z) := by
  have same (s : Bits n) :
      sumBits n (fun z => mixture d z * oriented d s z) =
      sumBits n (fun z => mixture d z * oriented d (fun _ => false) z) := by
    have e : twist s (fun _ => false) = s := by funext i; simp [twist]
    rw [← permute (s ∘ d.block) (fun z => mixture d z * oriented d s z)]
    have eq (z : Bits n) : oriented d s (act d s z) = oriented d (fun _ => false) z :=
      by have q := equivariant d (fun _ => false) s z; rw [e] at q; exact q
    change sumBits n (fun z => mixture d (act d s z) * oriented d s (act d s z)) = _
    simp only [invariant,eq]
  rw [← mixtureMean d (mixture d)]
  simp only [same,avgConst]
  unfold moment
  simp only [← crossLaw d]
  rw [avgScale,mixtureMean]
  simp only [Rat.mul_comm]

theorem chiMoment (d : Panel n) : chi d + 1 = moment d := by
  let N : Rat := 2^n
  let u : Rat := 1/N
  have pos : 0 < N := Rat.pow_pos (by grind)
  have one : N*u = 1 := by
    unfold u
    rw [Rat.div_def,Rat.one_mul,Rat.mul_inv_cancel _ (by grind)]
  have exp (x : Rat) : N*(x-u)^2 = N*(x*x) + ((-2)*x + u) := by
    calc
      _ = N*(x*x) + ((-2)*(N*u)*x + (N*u)*u) := by grind
      _ = _ := by rw [one]; grind
  rw [momentLaw]
  change sumBits n (fun z => N*(mixture d z-u)^2) + 1 = _
  simp only [exp,linear,scale,constSum,normalized]
  change N * _ + ((-2)*1 + N*u) + 1 = N * _
  rw [one]
  grind
end Boundless.Curated.CS_H_CI_0102

namespace Boundless.Curated.CS_H_CI_0102
variable {n m : Nat}
def wt (b : Fin m → Fin n) (w : Fin m → Rat) (s : Bits n) :=
  product fun i => if s (b i) then 1-w i else 1+w i
def mass (b : Fin m → Fin n) (w : Fin m → Rat) (k : Fin n) :=
  total fun i => if k = b i then w i else 0
def flipAt (k : Fin n) : Bits n := fun j => decide (k = j)
theorem splitTotal (f : Fin (m+1) → Rat) :
    total f = f 0 + total (fun i : Fin m => f i.succ) := by
  simp [total,List.finRange_succ,Function.comp_def]
def balanced (x y a : Rat) := 0 ≤ a ∧ 0 ≤ y ∧ y ≤ x ∧ x-y ≤ a*(x+y)
theorem stepSame (x y a w : Rat) (h : balanced x y a) (p : prob w) :
    balanced ((1+w)*x) ((1-w)*y) (w+a) := by
  unfold balanced at *
  unfold prob at p
  have u := Rat.mul_nonneg (show 0 ≤ 1-w by grind) (show 0 ≤ y by grind)
  have v := Rat.mul_nonneg p.1 (show 0 ≤ x+y by grind)
  have z := Rat.mul_nonneg (show 0 ≤ w+a by grind)
    (Rat.mul_nonneg p.1 (show 0 ≤ x-y by grind))
  grind
theorem stepOther (x y a c : Rat) (h : balanced x y a) (p : 0 ≤ c) :
    balanced (c*x) (c*y) (0+a) := by
  rcases h with ⟨ha,hy,hx,hd⟩
  have u := Rat.mul_nonneg p hy
  have v := Rat.mul_le_mul_of_nonneg_left hx p
  have z := Rat.mul_le_mul_of_nonneg_left hd p
  unfold balanced
  grind
theorem paired (b : Fin m → Fin n) (w : Fin m → Rat) (p : ∀ i, prob (w i))
    (k : Fin n) (s : Bits n) (hs : s k = false) :
    balanced (wt b w s) (wt b w (twist (flipAt k) s)) (mass b w k) := by
  induction m with
  | zero => simp [balanced,wt,product,mass,total]; grind
  | succ m ih =>
    have h := ih (fun i => b i.succ) (fun i => w i.succ) (fun i => p i.succ)
    unfold wt mass at *
    rw [splitProd,splitProd,splitTotal]
    by_cases e : k = b 0
    · have q : s (b 0) = false := e ▸ hs
      have r : twist (flipAt k) s (b 0) = true := by simp [twist,flipAt,e,q]
      rw [q,r]; simp only [Bool.false_eq_true,ite_false,ite_true,e] at h ⊢
      exact stepSame _ _ _ _ h (p 0)
    · have r : twist (flipAt k) s (b 0) = s (b 0) := by simp [twist,flipAt,e]
      rw [r]; simp only [e,ite_false]
      apply stepOther _ _ _ _ h
      have u := p 0
      unfold prob at u
      grind
theorem avgAdd (f g : Bits n → Rat) :
    avg (fun s => f s + g s) = avg f + avg g := by
  unfold avg
  rw [linear]
  simp only [Rat.div_def]
  grind
theorem doubleAvg (f : Bits n → Rat) (k : Fin n) :
    avg (fun s => f s + f (twist (flipAt k) s)) = avg f + avg f := by
  rw [avgAdd,avg,avg,permute]
theorem tiltBound (b : Fin m → Fin n) (w : Fin m → Rat) (p : ∀ i, prob (w i))
    (k : Fin n) (v : Rat) (pv : 0 ≤ v) :
    avg (fun s => (if s k then 1-v else 1+v)*wt b w s) ≤
      (1+v*mass b w k)*avg (wt b w) := by
  let f (s : Bits n) := (if s k then 1-v else 1+v)*wt b w s
  let t := twist (flipAt k)
  have aux (s : Bits n) (hs : s k = false) :
      f s + f (t s) ≤ (1+v*mass b w k)*(wt b w s + wt b w (t s)) := by
    have h := Rat.mul_le_mul_of_nonneg_left (paired b w p k s hs).2.2.2 pv
    have ht : t s k = true := by simp [t,twist,flipAt,hs]
    unfold f
    rw [hs,ht]
    unfold t
    grind
  have pt (s : Bits n) :
      f s + f (t s) ≤ (1+v*mass b w k)*(wt b w s + wt b w (t s)) := by
    cases h : s k
    · exact aux s h
    · have u := aux (t s) (by simp [t,twist,flipAt,h])
      rw [show t (t s) = s by funext i; simp [t,twist]] at u
      grind
  have a := avgLe _ _ pt
  unfold t at a
  rw [doubleAvg,avgScale,doubleAvg] at a
  change avg f ≤ _
  grind
end Boundless.Curated.CS_H_CI_0102

namespace Boundless.Curated.CS_H_CI_0102
variable {n m : Nat}
def cost (b : Fin m → Fin n) (w : Fin m → Rat) :=
  total fun i => total fun j =>
    if i.val < j.val ∧ b i = b j then w i*w j else 0
theorem totalScale (c : Rat) (f : Fin m → Rat) :
    total (fun i => c*f i) = c*total f := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [splitTotal,splitTotal f,ih (fun i => f i.succ)]
    grind
theorem costStep (b : Fin (m+1) → Fin n) (w : Fin (m+1) → Rat) :
    cost b w = w 0 * mass (fun i : Fin m => b i.succ) (fun i => w i.succ) (b 0) +
      cost (fun i : Fin m => b i.succ) (fun i => w i.succ) := by
  unfold cost mass
  rw [splitTotal,← totalScale]
  simp only [splitTotal (m:=m),Fin.val_zero,Fin.val_succ,Nat.not_lt_zero,
    Nat.zero_lt_succ,Nat.succ_lt_succ_iff,false_and,true_and,ite_false,Rat.zero_add]
  congr 2; funext i; split <;> grind
theorem massPos (b : Fin m → Fin n) (w : Fin m → Rat) (p : ∀ i, prob (w i))
    (k : Fin n) : 0 ≤ mass b w k := by
  induction m with
  | zero => simp [mass,total]
  | succ m ih =>
    have h := ih (fun i => b i.succ) (fun i => w i.succ) (fun i => p i.succ)
    unfold mass at *
    rw [splitTotal]
    have := (p 0).1
    grind
theorem costBound (b : Fin m → Fin n) (w : Fin m → Rat) (p : ∀ i, prob (w i)) :
    0 ≤ cost b w ∧ (cost b w ≤ 1/16 → avg (wt b w) ≤ 1+2*cost b w) := by
  induction m with
  | zero =>
    have h : wt b w = fun _ => 1 := by funext s; simp [wt,product]
    rw [h,avgConst]
    simp [cost,total]; grind
  | succ m ih =>
    let B := fun i : Fin m => b i.succ
    let W := fun i : Fin m => w i.succ
    have q : ∀ i, prob (W i) := fun i => p i.succ
    have h := ih B W q
    have a := Rat.mul_nonneg (p 0).1 (massPos B W q (b 0))
    rw [costStep]
    change 0 ≤ w 0*mass B W (b 0) + cost B W ∧ _
    constructor
    · grind
    intro small
    change w 0*mass B W (b 0) + cost B W ≤ 1/16 at small
    have u := tiltBound B W q (b 0) (w 0) (p 0).1
    have v := Rat.mul_le_mul_of_nonneg_left (h.2 (by grind))
      (show 0 ≤ 1+w 0*mass B W (b 0) by grind)
    have z := Rat.mul_le_mul_of_nonneg_left (show 1+2*cost B W ≤ 2 by grind) a
    have e : wt b w = fun s => (if s (b 0) then 1-w 0 else 1+w 0)*wt B W s := by
      funext s
      exact splitProd _
    rw [e]
    change _ ≤ 1+2*(w 0*mass B W (b 0) + cost B W)
    apply Rat.le_trans u; apply Rat.le_trans v; grind

theorem weakSignal (d : Panel n) (small : information d ≤ 1/16)
    (t : Test n) (a b : Rat) (h : controls d (alternative d false) t a b) :
    3/4 ≤ a+b := by
  let w := fun i => d.gap i ^ 2
  have p (i) : prob (w i) := by
    have u := d.signal i
    have v : 0 ≤ d.gap i := by grind
    have l := Rat.mul_nonneg v v
    have r := Rat.mul_le_mul_of_nonneg_left u.2 v
    unfold prob w
    rw [Rat.pow_succ,Rat.pow_one]
    grind
  have e : information d = cost d.block w := by
    unfold information pairs cost w
    congr 1
    funext i
    congr 1
    funext j
    split <;> grind
  rw [e] at small
  have u := (costBound d.block w p).2 small
  change moment d ≤ 1+2*cost d.block w at u
  rw [← chiMoment] at u
  exact weakFromChi d (by grind) t a b h
end Boundless.Curated.CS_H_CI_0102

namespace Boundless.Curated.CS_H_CI_0102
variable {n m : Nat}
def spin (z : Bits n) (i : Fin n) : Rat := if z i then 1 else -1
def E (d : Panel n) (p : World) (f : Bits n → Rat) :=
  sumBits n (fun z => f z * signLaw d p z)
theorem prodMove (i : Fin n) (f g : Fin n → Rat) (a b : Rat)
    (same : ∀ j, i ≠ j → f j = g j) (eq : a*f i = b*g i) :
    a*product f = b*product g := by
  induction n generalizing a b with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [splitProd,splitProd,← Rat.mul_assoc,← Rat.mul_assoc]
    cases i using Fin.cases with
    | zero =>
      rw [eq]
      have h : (fun j : Fin n => f j.succ) = fun j => g j.succ :=
        funext fun j => same _ (Fin.succ_ne_zero j).symm
      rw [h]
    | succ i =>
      apply ih i
      · exact fun j h => same _ (by simp [h])
      · have u := same 0 (Fin.succ_ne_zero i)
        grind

theorem removeSpin (d : Panel n) (p : World) (i : Fin n) (f : Bits n → Rat)
    (h : ∀ z, f (twist (flipAt i) z) = f z) :
    E d p (fun z => spin z i*f z) = effect d p i * E d p f := by
  let g := fun z => (spin z i-effect d p i)*f z*signLaw d p z
  have cancel (z : Bits n) : g (twist (flipAt i) z) = (-1)*g z := by
    have a : (spin (twist (flipAt i) z) i-effect d p i)*signLaw d p (twist (flipAt i) z) =
        (effect d p i-spin z i)*signLaw d p z := by
      apply prodMove i
      · intro j ne
        simp [twist,flipAt,ne]
      · cases e : z i <;> simp [spin,twist,flipAt,e] <;> grind
    unfold g
    rw [h]
    have := congrArg (fun x => x*f z) a
    grind
  have u := permute (flipAt i) g
  simp only [cancel,scale] at u
  have v : sumBits n g = 0 := by grind
  have eq : g = fun z => spin z i*f z*signLaw d p z +
      (-effect d p i)*(f z*signLaw d p z) := by funext z; unfold g; grind
  rw [eq,linear,scale] at v
  unfold E
  grind

theorem eOne (d : Panel n) (p : World) : E d p (fun _ => 1) = 1 := by
  let f (i : Fin n) (b : Bool) := if b then (1+effect d p i)/2 else (1-effect d p i)/2
  have e : (fun i => (f i false + f i true)/2) = fun _ => (1:Rat)/2 := by
    funext i; simp [f]; grind
  have w : product (fun _ : Fin n => (1:Rat)/2) = 1/2^n := by
    apply Eq.trans _ (uniformLaw d (fun _ => 1/2) ⟨fun _ => 1/2,fun _ _ => rfl⟩ (fun _ => false))
    unfold signLaw
    congr 1
    funext i
    simp [effect]; grind
  have u := tensor f
  rw [e,w] at u
  have a : (0:Rat) < 2^n := Rat.pow_pos (by grind)
  have r := congrArg (fun x : Rat => x*2^n) u
  simp only [Rat.div_mul_cancel (show (2:Rat)^n ≠ 0 by grind)] at r
  simp only [E,Rat.one_mul]
  exact r

theorem eScale (d : Panel n) (p : World) (c : Rat) (f : Bits n → Rat) :
    E d p (fun z => c*f z) = c*E d p f := by
  simp only [E,Rat.mul_assoc,scale]
theorem eAdd (d : Panel n) (p : World) (f g : Bits n → Rat) :
    E d p (fun z => f z + g z) = E d p f + E d p g := by
  simp only [E,Rat.add_mul,linear]
theorem eTotal (d : Panel n) (p : World) (f : Bits n → Fin m → Rat) :
    E d p (fun z => total (f z)) = total (fun i => E d p (fun z => f z i)) := by
  induction m with
  | zero =>
    have h := eScale d p 0 (fun _ => 1)
    simpa [total] using h
  | succ m ih =>
    simp only [splitTotal (m:=m),eAdd]
    rw [ih (fun z i => f z i.succ)]

theorem ePairs (d : Panel n) (p : World) (f : Bits n → Fin n → Fin n → Rat)
    (g : Fin n → Fin n → Rat)
    (h : ∀ i j, i.val < j.val → d.block i = d.block j → E d p (fun z => f z i j) = g i j) :
    E d p (fun z => pairs d (f z)) = pairs d g := by
  unfold pairs
  simp only [eTotal]
  congr 1
  funext i
  congr 1
  funext j
  by_cases a : i.val < j.val ∧ d.block i = d.block j
  · simp only [a]; exact h i j a.1 a.2
  · have u := eScale d p 0 (fun _ => 1)
    simpa [a] using u

def score (d : Panel n) (z : Bits n) :=
  pairs d (fun i j => d.gap i*d.gap j*spin z i*spin z j)
def mu (d : Panel n) (p : World) :=
  pairs d (fun i j => d.gap i*d.gap j*effect d p i*effect d p j)

theorem meanScore (d : Panel n) (p : World) : E d p (score d) = mu d p := by
  unfold score mu
  apply ePairs
  intro i j lt _
  have ne : i ≠ j := by omega
  have a := removeSpin d p i (fun z => spin z j) (by intro z; simp [spin,twist,flipAt,ne])
  have b := removeSpin d p j (fun _ => 1) (by intro; rfl)
  simp only [Rat.mul_one,eOne] at b
  simp only [Rat.mul_assoc,eScale,a,b]

theorem totalLe (f g : Fin m → Rat) (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [splitTotal,splitTotal g]
    have u := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    have := h 0
    grind

theorem nullMean (d : Panel n) (p : World) (h : sufficient d p) :
    E d p (score d) = 0 := by
  have z (m : Nat) : total (fun _ : Fin m => 0) = 0 := by
    induction m with
    | zero => simp [total]
    | succ m ih => rw [splitTotal,ih,Rat.zero_add]
  rw [meanScore]
  simp [mu,pairs,(factor d p).mp h,z]

theorem signalMean (d : Panel n) (p : World) (h : alternative d false p) :
    information d ≤ E d p (score d) := by
  rw [meanScore]
  obtain ⟨s,h⟩ := h
  unfold information mu pairs
  apply totalLe
  intro i
  apply totalLe
  intro j
  split
  · next a =>
      let u := fun k => if s (d.block k) then effect d p k else -effect d p k
      have hu (k) : d.gap k ≤ u k := h k
      have pi := (d.signal i).1
      have pj := (d.signal j).1
      have w := Rat.mul_nonneg (show 0 ≤ d.gap i by grind) (show 0 ≤ d.gap j by grind)
      have l := Rat.mul_le_mul_of_nonneg_left (hu j) (show 0 ≤ d.gap i by grind)
      have r := Rat.mul_le_mul_of_nonneg_left (hu i) (show 0 ≤ u j by have := hu j; grind)
      have v := Rat.mul_le_mul_of_nonneg_left (show d.gap i*d.gap j ≤ u i*u j by grind) w
      have e : u i*u j = effect d p i * effect d p j := by
        unfold u
        rw [a.2]
        split <;> grind
      rw [e] at v
      grind
  · exact Rat.le_refl
end Boundless.Curated.CS_H_CI_0102

namespace Boundless.Curated.CS_H_CI_0102
variable {n : Nat}
def edge (d : Panel n) (z : Bits n) (i j : Fin n) :=
  d.gap i*d.gap j*spin z i*spin z j
def center (d : Panel n) (p : World) (i j : Fin n) :=
  d.gap i*d.gap j*effect d p i*effect d p j
def cov (d : Panel n) (p : World) (i j k l : Fin n) :=
  E d p (fun z => edge d z i j * edge d z k l) - center d p i j * center d p k l

theorem twoSpin (d : Panel n) (p : World) (i j : Fin n) (ne : i ≠ j) :
    E d p (fun z => spin z i*spin z j) = effect d p i*effect d p j := by
  have b := removeSpin d p j (fun _ => 1) (by intro; rfl)
  simp only [Rat.mul_one,eOne] at b
  rw [removeSpin d p i (fun z => spin z j) (by intro z; simp [spin,twist,flipAt,ne]),b]

theorem covDisjoint (d : Panel n) (p : World) (i j k l : Fin n)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    cov d p i j k l = 0 := by
  have e : (fun z => edge d z i j*edge d z k l) =
      fun z => (d.gap i*d.gap j*d.gap k*d.gap l)*(spin z i*(spin z j*(spin z k*spin z l))) := by
    funext z; unfold edge; grind
  unfold cov center
  rw [e,eScale,removeSpin d p i (fun z => spin z j*(spin z k*spin z l))
    (by intro z; simp [spin,twist,flipAt,ij,ik,il]),
    removeSpin d p j (fun z => spin z k*spin z l)
    (by intro z; simp [spin,twist,flipAt,jk,jl]),twoSpin d p k l kl]
  grind

theorem covShared (d : Panel n) (p : World) (i j k : Fin n) (jk : j ≠ k) :
    cov d p i j i k = d.gap i^2*(1-effect d p i^2)*center d p j k := by
  have e : (fun z => edge d z i j*edge d z i k) =
      fun z => (d.gap i^2*d.gap j*d.gap k)*(spin z j*spin z k) := by
    funext z
    have a : spin z i = 1 ∨ spin z i = -1 := by unfold spin; grind
    unfold edge; grind
  unfold cov center
  rw [e,eScale,twoSpin d p j k jk]
  grind

theorem covSelf (d : Panel n) (p : World) (i j : Fin n) :
    cov d p i j i j = (d.gap i*d.gap j)^2 - center d p i j^2 := by
  have e : (fun z => edge d z i j*edge d z i j) =
      fun _ : Bits n => (d.gap i*d.gap j)^2*1 := by
    funext z
    unfold edge spin
    split <;> split <;> grind
  unfold cov
  rw [e,eScale,eOne]
  grind

theorem pairsScale (d : Panel n) (c : Rat) (f : Fin n → Fin n → Rat) :
    pairs d (fun i j => c*f i j) = c*pairs d f := by
  unfold pairs
  rw [← totalScale]
  congr 1
  funext i
  rw [← totalScale]
  congr 1
  funext j
  split <;> grind

theorem totalSub {m : Nat} (f g : Fin m → Rat) :
    total (fun i => f i-g i) = total f-total g := by
  induction m with
  | zero => simp [total]; grind
  | succ m ih =>
    rw [splitTotal,splitTotal f,splitTotal g,ih (fun i => f i.succ) (fun i => g i.succ)]
    grind

theorem pairsSub (d : Panel n) (f g : Fin n → Fin n → Rat) :
    pairs d (fun i j => f i j-g i j) = pairs d f-pairs d g := by
  unfold pairs
  rw [← totalSub]
  congr 1
  funext i
  rw [← totalSub]
  congr 1
  funext j
  split <;> grind

theorem pairsSquare (d : Panel n) (f : Fin n → Fin n → Rat) :
    (pairs d f)^2 = pairs d (fun i j => pairs d (fun k l => f i j*f k l)) := by
  simp only [pairsScale]
  have h : (fun i j => f i j*pairs d f) = fun i j => pairs d f*f i j := by
    funext i j; grind
  rw [h,pairsScale]
  grind

theorem variancePairs (d : Panel n) (p : World) :
    E d p (fun z => (score d z)^2) - (mu d p)^2 =
      pairs d (fun i j => pairs d (fun k l => cov d p i j k l)) := by
  change E d p (fun z => (pairs d (edge d z))^2) - (pairs d (center d p))^2 = _
  simp only [cov,pairsSub,pairsSquare]
  congr 1
  apply ePairs
  intro i j _ _
  apply ePairs
  intros
  rfl
end Boundless.Curated.CS_H_CI_0102

namespace Boundless.Curated.CS_H_CI_0102
variable {n m : Nat}

theorem massSquare (b : Fin m → Fin n) (w : Fin m → Rat) (p : ∀ i, prob (w i))
    (k : Fin n) : mass b w k ^ 2 ≤ mass b w k + 2*cost b w := by
  induction m with
  | zero => simp [cost,mass,total]; grind
  | succ m ih =>
    let B := fun i : Fin m => b i.succ
    let W := fun i : Fin m => w i.succ
    have q : ∀ i, prob (W i) := fun i => p i.succ
    have h := ih B W q
    have u := Rat.mul_nonneg (p 0).1 (massPos B W q (b 0))
    have v := Rat.mul_le_mul_of_nonneg_left (p 0).2 (p 0).1
    have e : mass b w k = (if k = b 0 then w 0 else 0) + mass B W k := by
      unfold mass
      rw [splitTotal]
    rw [e,costStep]
    change _ ≤ _ + 2*(w 0*mass B W (b 0)+cost B W)
    by_cases a : k = b 0
    · subst k; simp only [ite_true]; grind
    · simp only [a,ite_false]; grind

def blockMass (d : Panel n) (k : Fin n) := mass d.block (fun i => d.gap i^2) k

theorem blockBound (d : Panel n) (big : 4096 ≤ information d) (k : Fin n) :
    blockMass d k ≤ information d/40 := by
  let w := fun i => d.gap i ^ 2
  have p (i) : prob (w i) := by
    have u := d.signal i
    have v : 0 ≤ d.gap i := by grind
    have l := Rat.mul_nonneg v v
    have r := Rat.mul_le_mul_of_nonneg_left u.2 v
    unfold prob w
    rw [Rat.pow_succ,Rat.pow_one]
    grind
  have e : information d = cost d.block w := by
    unfold information pairs cost w
    congr 1
    funext i
    congr 1
    funext j
    split <;> grind
  have h := massSquare d.block w p k
  rw [← e] at h
  change blockMass d k ^ 2 ≤ blockMass d k + 2*information d at h
  by_cases a : blockMass d k ≤ 100
  · grind
  have u := Rat.mul_le_mul_of_nonneg_left (show 100 ≤ blockMass d k by grind)
    (show 0 ≤ blockMass d k by grind)
  grind

theorem totalAdd (f g : Fin m → Rat) :
    total (fun i => f i+g i) = total f+total g := by
  induction m with
  | zero => simp [total]; grind
  | succ m ih =>
    rw [splitTotal,splitTotal f,splitTotal g,ih (fun i => f i.succ) (fun i => g i.succ)]
    grind
theorem totalNil (m : Nat) : total (fun _ : Fin m => 0) = 0 := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [splitTotal,ih,Rat.zero_add]
theorem totalSwap (f : Fin n → Fin m → Rat) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction n with
  | zero => simp [show ∀ g : Fin 0 → Rat, total g = 0 by intro g; simp [total],totalNil]
  | succ n ih =>
    simp only [splitTotal (m:=n)]
    rw [totalAdd,ih (fun i => f i.succ)]

theorem pick (i : Fin n) (f : Fin n → Rat) :
    total (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [splitTotal]
    cases i using Fin.cases with
    | zero => simp [show ∀ j : Fin n, (0 : Fin (n+1)) ≠ j.succ from fun j => (Fin.succ_ne_zero j).symm,totalNil,Rat.add_zero]
    | succ i => simpa [Fin.succ_ne_zero,Rat.zero_add] using ih i (fun j => f j.succ)

def adjacent (d : Panel n) (i j : Fin n) := i ≠ j ∧ d.block i = d.block j
instance (d : Panel n) (i j : Fin n) : Decidable (adjacent d i j) := by
  unfold adjacent; infer_instance
def ordered (d : Panel n) (f : Fin n → Fin n → Rat) :=
  total fun i => total fun j => if adjacent d i j then f i j else 0

theorem doublePairs (d : Panel n) (f : Fin n → Fin n → Rat) (sym : ∀ i j, f i j = f j i) :
    ordered d f = 2*pairs d f := by
  let g := fun i j : Fin n => if i.val < j.val ∧ d.block i = d.block j then f i j else 0
  have e : (fun i j => if adjacent d i j then f i j else 0) =
      fun i j => g i j + g j i := by
    funext i j
    have := sym i j
    unfold adjacent g
    grind
  unfold ordered
  have u := congrArg (fun h : Fin n → Fin n → Rat => total (fun i => total (h i))) e
  refine u.trans ?_
  simp only [totalAdd]
  rw [← totalSwap g]
  change pairs d f + pairs d f = _
  grind

def triple (d : Panel n) (p : World) (i j l : Fin n) :=
  if d.block j = d.block i then
    if adjacent d j l then d.gap i^2 * center d p j l else 0
  else 0

theorem tripleBound (d : Panel n) (p : World) (big : 4096 ≤ information d)
    (pos : ∀ j l, adjacent d j l → 0 ≤ center d p j l) :
    total (fun i => total (fun j => total (fun l => triple d p i j l))) ≤
      (information d/40)*(2*mu d p) := by
  have sym (i j) : center d p i j = center d p j i := by unfold center; grind
  change _ ≤ (information d/40)*(2*pairs d (center d p))
  rw [← doublePairs d _ sym,totalSwap (fun i j => total (fun l => triple d p i j l))]
  unfold ordered
  rw [← totalScale]
  apply totalLe
  intro j
  rw [totalSwap (fun i l => triple d p i j l),← totalScale]
  apply totalLe
  intro l
  by_cases h : adjacent d j l
  · have e : (fun i => triple d p i j l) =
        fun i => center d p j l*(if d.block j = d.block i then d.gap i^2 else 0) := by
      funext i
      unfold triple
      grind
    rw [e,totalScale,ite_eq_left_of_eq_true _ _ (eq_true h),Rat.mul_comm]
    exact Rat.mul_le_mul_of_nonneg_right (blockBound d big (d.block j)) (pos j l h)
  · simp [triple,h,totalNil]
end Boundless.Curated.CS_H_CI_0102

namespace Boundless.Curated.CS_H_CI_0102
variable {n : Nat} (d : Panel n) (p : World)

theorem sqPos (v : Rat) : 0 ≤ v^2 := by
  rw [Rat.pow_succ,Rat.pow_one]
  by_cases h : 0 ≤ v
  · exact Rat.mul_nonneg h h
  have := Rat.mul_nonneg (show 0 ≤ -v by grind) (show 0 ≤ -v by grind)
  grind

theorem covLeft (i j k l : Fin n) : cov d p i j k l = cov d p j i k l := by
  have a : (fun z => edge d z i j) = fun z => edge d z j i := by funext z; unfold edge; grind
  have b : center d p i j = center d p j i := by unfold center; grind
  unfold cov
  rw [b]
  congr 2
  funext z
  rw [congrFun a z]

theorem covRight (i j k l : Fin n) : cov d p i j k l = cov d p i j l k := by
  have a (z) : edge d z k l = edge d z l k := by unfold edge; grind
  have b : center d p k l = center d p l k := by unfold center; grind
  unfold cov
  simp only [a,b]

def positive := ∀ j l, adjacent d j l → 0 ≤ center d p j l
def diagW (i j : Fin n) := (d.gap i*d.gap j)^2
def charge (i j l : Fin n) :=
  (if j = l then diagW d i j else 0) + triple d p i j l
def firstHit (i j k l : Fin n) :=
  (if i = k then charge d p i j l else 0) + (if j = k then charge d p j i l else 0)

theorem triplePos (pos : positive d p) (i j l : Fin n) : 0 ≤ triple d p i j l := by
  unfold triple
  split
  · split
    · next h => exact Rat.mul_nonneg (sqPos _) (pos _ _ h)
    · exact Rat.le_refl
  · exact Rat.le_refl

theorem chargePos (pos : positive d p) (i j l : Fin n) : 0 ≤ charge d p i j l := by
  have a : 0 ≤ diagW d i j := sqPos _
  have b := triplePos d p pos i j l
  unfold charge
  grind

theorem hitPos (pos : positive d p) (i j k l : Fin n) : 0 ≤ firstHit d p i j k l := by
  have a := chargePos d p pos i j l
  have b := chargePos d p pos j i l
  unfold firstHit
  grind

theorem chargeBound (pos : positive d p) (i j l : Fin n)
    (ij : adjacent d i j) (il : adjacent d i l) :
    cov d p i j i l ≤ charge d p i j l := by
  unfold charge
  by_cases h : j = l
  · subst l
    rw [covSelf]
    have := sqPos (center d p i j)
    have := triplePos d p pos i j j
    unfold diagW
    grind
  have a : adjacent d j l := ⟨h,ij.2.symm.trans il.2⟩
  have b := Rat.mul_nonneg (Rat.mul_nonneg (sqPos (d.gap i)) (sqPos (effect d p i))) (pos j l a)
  rw [covShared d p i j l h]
  simp only [triple,ij.2.symm,a,h,ite_false,ite_true,Rat.zero_add]
  grind

theorem hitBound (pos : positive d p) (i j k l : Fin n)
    (ij : adjacent d i j) (kl : adjacent d k l) (eq : i = k ∨ j = k) :
    cov d p i j k l ≤ firstHit d p i j k l := by
  unfold firstHit
  rcases eq with rfl | rfl
  · have := chargeBound d p pos i j l ij kl
    have := chargePos d p pos j i l
    grind
  · rw [covLeft]
    have := chargeBound d p pos j i l ⟨ij.1.symm,ij.2.symm⟩ kl
    have := chargePos d p pos i j l
    grind

theorem eachBound (pos : positive d p) (i j k l : Fin n) (ij : adjacent d i j) :
    (if adjacent d k l then cov d p i j k l else 0) ≤
      firstHit d p i j k l + firstHit d p i j l k := by
  have a := hitPos d p pos i j k l
  have b := hitPos d p pos i j l k
  split
  · next kl =>
      by_cases h : i = k ∨ j = k
      · have := hitBound d p pos i j k l ij kl h
        grind
      by_cases u : i = l ∨ j = l
      · rw [covRight]
        have := hitBound d p pos i j l k ij ⟨kl.1.symm,kl.2.symm⟩ u
        grind
      rw [covDisjoint d p i j k l ij.1 (by grind) (by grind) (by grind) (by grind) kl.1]
      grind
  · grind

def row (i j : Fin n) := total (triple d p i j)
theorem hitTotal (i j : Fin n) :
    total (fun k => total (firstHit d p i j k)) =
      2*diagW d i j + (row d p i j + row d p j i) := by
  rw [totalSwap (firstHit d p i j)]
  have e (l : Fin n) : total (fun k => firstHit d p i j k l) =
      charge d p i j l + charge d p j i l := by
    unfold firstHit
    rw [totalAdd,pick i (fun _ => charge d p i j l),pick j (fun _ => charge d p j i l)]
  simp only [e,totalAdd,charge]
  rw [pick j (fun _ => diagW d i j),pick i (fun _ => diagW d j i)]
  have h : diagW d j i = diagW d i j := by unfold diagW; grind
  unfold row
  grind

theorem rowBound (pos : positive d p) (i j : Fin n) (ij : adjacent d i j) :
    pairs d (cov d p i j) ≤ 2*diagW d i j + (row d p i j + row d p j i) := by
  have h : ordered d (cov d p i j) ≤
      total (fun k => total (fun l => firstHit d p i j k l + firstHit d p i j l k)) := by
    apply totalLe
    intro k
    exact totalLe _ _ (fun l => eachBound d p pos i j k l ij)
  rw [doublePairs d _ (covRight d p i j)] at h
  simp only [totalAdd] at h
  rw [← totalSwap (firstHit d p i j),hitTotal] at h
  grind

theorem pairsLe (f g : Fin n → Fin n → Rat)
    (h : ∀ i j, adjacent d i j → f i j ≤ g i j) : pairs d f ≤ pairs d g := by
  unfold pairs
  apply totalLe
  intro i
  apply totalLe
  intro j
  split
  · next a => exact h i j ⟨by have := a.1; omega,a.2⟩
  · exact Rat.le_refl

theorem pairsAdd (f g : Fin n → Fin n → Rat) :
    pairs d (fun i j => f i j + g i j) = pairs d f + pairs d g := by
  unfold pairs
  rw [← totalAdd]
  congr 1
  funext i
  rw [← totalAdd]
  congr 1
  funext j
  split <;> grind

theorem bothRows (f : Fin n → Fin n → Rat) :
    pairs d (fun i j => f i j + f j i) = ordered d f := by
  let g := fun i j => f i j + f j i
  have u := doublePairs d g (by intro i j; unfold g; grind)
  let t := fun i j => if adjacent d i j then f i j else 0
  have e (i j) : (if adjacent d i j then g i j else 0) = t i j + t j i := by
    unfold t g adjacent
    grind
  unfold ordered at u
  simp only [e,totalAdd] at u
  rw [← totalSwap t] at u
  change ordered d f + ordered d f = 2*pairs d g at u
  change pairs d g = _
  grind

theorem varianceBound (big : 4096 ≤ information d) (pos : positive d p) :
    E d p (fun z => (score d z)^2) - (mu d p)^2 ≤
    2*information d + (information d/40)*(2*mu d p) := by
  rw [variancePairs]
  apply Rat.le_trans (pairsLe d _ _ (rowBound d p pos))
  rw [pairsAdd,pairsScale,bothRows]
  have a : ordered d (row d p) ≤ total (fun i => total (row d p i)) := by
    apply totalLe
    intro i
    apply totalLe
    intro j
    have v : 0 ≤ row d p i j := by
      rw [← totalNil n]
      exact totalLe _ _ (triplePos d p pos i j)
    split <;> grind
  have b := Rat.le_trans a (tripleBound d p big pos)
  change 2*information d + ordered d (row d p) ≤ _
  grind

theorem signalPositive (h : alternative d false p) : positive d p := by
  obtain ⟨s,h⟩ := h
  let u := fun k => if s (d.block k) then effect d p k else -effect d p k
  have hu (k) : 0 ≤ u k := by
    have a : d.gap k ≤ u k := h k
    have := (d.signal k).1
    grind
  have g (k) : 0 ≤ d.gap k := by have := (d.signal k).1; grind
  intro i j a
  have v := Rat.mul_nonneg (Rat.mul_nonneg (g i) (g j)) (Rat.mul_nonneg (hu i) (hu j))
  have e : u i*u j = effect d p i * effect d p j := by
    unfold u
    rw [a.2]
    split <;> grind
  rw [e] at v
  unfold center
  grind

theorem prodPos {m : Nat} (f : Fin m → Rat) (h : ∀ i, 0 ≤ f i) : 0 ≤ product f := by
  induction m with
  | zero => simp [product]; grind
  | succ m ih =>
    rw [splitProd]
    exact Rat.mul_nonneg (h 0) (ih _ (fun i => h i.succ))

theorem eLe (v : valid p) (f g : Bits n → Rat) (h : ∀ z, f z ≤ g z) : E d p f ≤ E d p g := by
  apply sumLe
  intro z
  apply Rat.mul_le_mul_of_nonneg_right (h z)
  apply prodPos
  intro i
  have a := v (d.text i true)
  have b := v (d.text i false)
  unfold prob at a b
  unfold effect
  split <;> grind

def indicator (z : Bits n) : Rat := if information d ≤ 2*score d z then 1 else 0

theorem testLaw : reject d p (quadratic d) = E d p (indicator d) := by
  have h : quadratic d = fun x y => indicator d (decode x y) := by
    funext x y
    have e : signed x y = spin (decode x y) := by
      funext i
      cases a : x i <;> cases b : y i <;> simp [signed,spin,decode,twist,a,b]
    unfold quadratic indicator score
    rw [e]
  rw [h,residual]
  rfl

theorem concentration (v : valid p) (big : 4096 ≤ information d) (pos : positive d p)
    (f : Bits n → Rat) (r : Rat)
    (pt : ∀ z, r^2 * f z ≤ 4*(score d z - mu d p)^2) :
    r^2 * E d p f ≤ 8*information d + information d*mu d p/5 := by
  have a := eLe d p v _ _ pt
  have b := varianceBound d p big pos
  have e : (fun z => (score d z - mu d p)^2) =
      fun z => (score d z)^2 + ((-2*mu d p)*score d z + (mu d p)^2*1) := by
    funext z; grind
  rw [eScale,eScale,e,eAdd,eAdd,eScale,eScale,eOne,meanScore] at a
  grind

theorem cancelSq (x a b : Rat) (hx : 0 < x) (h : x^2*a ≤ x^2*b) : a ≤ b := by
  by_cases e : a ≤ b
  · exact e
  have := Rat.mul_pos (Rat.mul_pos hx hx) (show 0 < a-b by grind)
  grind

theorem falseAlarm (big : 4096 ≤ information d) (v : valid p) (h : sufficient d p) :
    reject d p (quadratic d) ≤ 1/256 := by
  have pos : positive d p := by
    intro i j _
    simp [center,(factor d p).mp h]
  have m := nullMean d p h
  rw [meanScore] at m
  rw [testLaw]
  apply cancelSq (information d) _ _ (by grind)
  apply Rat.le_trans (concentration d p v big pos (indicator d) (information d) ?_)
  · rw [m]
    have := Rat.mul_le_mul_of_nonneg_left big (show 0 ≤ information d by grind)
    grind
  intro z
  rw [m]
  unfold indicator
  split
  · next a =>
      have := Rat.mul_nonneg (show 0 ≤ 2*score d z-information d by grind)
        (show 0 ≤ 2*score d z+information d by grind)
      grind
  · have := sqPos (score d z)
    grind

theorem missed (big : 4096 ≤ information d) (v : valid p) (h : alternative d false p) :
    1-reject d p (quadratic d) ≤ 7/32 := by
  have m := signalMean d p h
  rw [meanScore] at m
  let f := fun z => 1 + (-1)*indicator d z
  have e : E d p f = 1-reject d p (quadratic d) := by
    unfold f
    rw [eAdd,eOne,eScale,testLaw]
    grind
  rw [← e]
  apply cancelSq (mu d p) _ _ (by grind)
  apply Rat.le_trans (concentration d p v big (signalPositive d p h) f (mu d p) ?_)
  · have a := Rat.mul_le_mul_of_nonneg_left big (show 0 ≤ information d by grind)
    have b := Rat.mul_le_mul_of_nonneg_left m (show 0 ≤ information d by grind)
    have c := Rat.mul_le_mul_of_nonneg_left m (show 0 ≤ mu d p by grind)
    grind
  intro z
  unfold f indicator
  split
  · have := sqPos (score d z - mu d p)
    grind
  · next a =>
      have := Rat.mul_nonneg (show 0 ≤ mu d p - 2*score d z by grind)
        (show 0 ≤ 3*mu d p - 2*score d z by grind)
      grind

theorem solved : OpenProblem := by
  intro n hn d
  refine ⟨factor d, unrestricted d hn, exactRisk d, singletonRisk d, weakSignal d, ?_⟩
  intro big
  refine ⟨1/256,7/32,⟨?_, fun p => falseAlarm d p big, fun p => missed d p big⟩,by grind⟩
  intro x y
  unfold quadratic prob
  dsimp
  split <;> grind
end Boundless.Curated.CS_H_CI_0102

theorem BR.solution : Boundless.Curated.CS_H_CI_0102.OpenProblem := by
  exact Boundless.Curated.CS_H_CI_0102.solved

#print axioms BR.solution
