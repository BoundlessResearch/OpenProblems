import Boundless.Problems.Curated.ExpressivenessEquivalenceBetweenImmediateObse
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

-- === Sim.lean ===

namespace Handshake
open DriveCurated.Batch234.SE994

abbrev A (P : MPP) := Fin 4 × Fin P.Q
abbrev E (P : MPP) := Fin 4 × Fin P.S × Fin P.Q × Fin P.S

def astate {P : MPP} (m : Fin 4) (q : Fin P.Q) : A P := (m,q)
def estate {P : MPP} (m : Fin 4) (r : Fin P.S) : E P :=
  (m,r,⟨0,P.hQ⟩,P.s0)
def ackE {P : MPP} (s : Fin P.S) (q : Fin P.Q) (r : Fin P.S) : E P := (2,s,q,r)
abbrev modeA {P : MPP} (a : A P) := a.1
abbrev valA {P : MPP} (a : A P) := a.2
abbrev modeE {P : MPP} (e : E P) := e.1
abbrev valE {P : MPP} (e : E P) := e.2.1
abbrev nextQ {P : MPP} (e : E P) := e.2.2.1
abbrev nextS {P : MPP} (e : E P) := e.2.2.2

structure Cfg (P : MPP) (n : Nat) where
  a : Fin n → A P
  e : Fin n → Fin n → E P

@[ext] theorem Cfg.ext' {P : MPP} {n} {C D : Cfg P n}
    (ha : ∀ i, C.a i = D.a i) (he : ∀ i j, C.e i j = D.e i j) : C = D := by
  cases C; cases D; congr <;> funext i <;> first | exact ha i | funext j; exact he i j

def change {P : MPP} {n} (C : Cfg P n) (i j : Fin n) (a : A P) (e : E P) : Cfg P n :=
  ⟨fun k => if k=i then a else C.a k,
   fun k l => if k=i ∧ l=j then e else C.e k l⟩

def active {P : MPP} {n} (C : Cfg P n) (i j : Fin n) : Prop :=
  modeE (C.e i j) = 1 ∧ modeE (C.e j i) = 2

instance {P : MPP} {n} (C : Cfg P n) (i j : Fin n) : Decidable (active C i j) := by
  unfold active; infer_instance

def clean {P : MPP} {n} (D : Config P n) : Cfg P n :=
  ⟨fun i => astate 0 (D.agents i), fun i j => estate 0 (D.edges i j)⟩

-- Every edge in a clean configuration has the canonical payload. Non-ack tags
-- are always canonical in well-formed configurations.
def canonical {P : MPP} (e : E P) : Prop :=
  modeE e ≠ 2 → e = estate (modeE e) (valE e)

def pairOK (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
  (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
  (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
  (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)

structure Good {P : MPP} {n} (C : Cfg P n) : Prop where
  diag : ∀ i, modeE (C.e i i) = 0
  owned : ∀ i j, modeE (C.e i j) ≠ 0 →
    modeA (C.a i) = modeE (C.e i j) ∧ ∀ k, k ≠ j → modeE (C.e i k) = 0
  marked : ∀ i, modeA (C.a i) ≠ 0 → ∃ j, modeE (C.e i j) = modeA (C.a i)
  pair : ∀ i j, pairOK (modeE (C.e i j)) (modeE (C.e j i))
  canon : ∀ i j, canonical (C.e i j)

structure Rep {P : MPP} {n} (C : Cfg P n) (D : Config P n) : Prop where
  localVal : ∀ i, (∀ j, ¬ active C i j) → D.agents i = valA (C.a i)
  pendingVal : ∀ i j, active C i j → D.agents i = nextQ (C.e j i)
  edges : ∀ i j, D.edges i j = if active C i j then nextS (C.e j i) else valE (C.e i j)

-- Observer is the first agent in these local rules. Only its state and
-- its directed edge are updated.
inductive Rule (P : MPP) : A P → E P → A P → E P → A P → E P → Prop
| request (p q : Fin P.Q) (s r : Fin P.S) :
    Rule P (astate 0 p) (estate 0 s) (astate 0 q) (estate 0 r) (astate 1 p) (estate 1 s)
| acknowledge (p q : Fin P.Q) (s r : Fin P.S) (p' q' : Fin P.Q) (s' r' : Fin P.S)
    (h : P.trans (p,s,q,r) (p',s',q',r')) :
    Rule P (astate 0 p) (estate 0 s) (astate 1 q) (estate 1 r) (astate 2 p') (ackE s' q' r')
| commit (p q : Fin P.Q) (s r : Fin P.S) (q' : Fin P.Q) (s' : Fin P.S) :
    Rule P (astate 1 q) (estate 1 r) (astate 2 p) (ackE s q' s') (astate 3 q') (estate 3 s')
| release (p q q' : Fin P.Q) (s r' s' : Fin P.S) :
    Rule P (astate 2 p) (ackE s q' s') (astate 3 q) (estate 3 r') (astate 0 p) (estate 0 s)
| finish (p q : Fin P.Q) (s r' : Fin P.S) (m : Fin 4) :
    Rule P (astate 3 q) (estate 3 r') (astate m p) (estate 0 s) (astate 0 q) (estate 0 r')
| cancel (p q : Fin P.Q) (s r : Fin P.S) (m : Fin 4) :
    Rule P (astate 1 q) (estate 1 r) (astate m p) (estate 0 s) (astate 0 q) (estate 0 r)

def SStep {P : MPP} {n} (C D : Cfg P n) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ∃ a e,
    Rule P (C.a i) (C.e i j) (C.a j) (C.e j i) a e ∧ D = change C i j a e

abbrev SReach {P : MPP} {n} := @Relation.ReflTransGen (Cfg P n) SStep

theorem clean_good {P : MPP} {n} (D : Config P n) : Good (clean D) := by
  constructor <;> simp [clean,astate,estate,canonical,pairOK]

theorem clean_rep {P : MPP} {n} (D : Config P n) : Rep (clean D) D := by
  constructor <;> simp [clean,astate,estate,active,modeE,modeA,valA,valE,nextQ,nextS]

theorem no_active_of_not_req {P : MPP} {n} {C : Cfg P n} (G : Good C) {i : Fin n}
    (h : modeA (C.a i) ≠ 1) : ∀ j, ¬ active C i j := by
  intro j hact
  exact h ((G.owned i j (by rw [hact.1]; decide)).1.trans hact.1)

theorem active_only {P : MPP} {n} {C : Cfg P n} (G : Good C) {i j k : Fin n}
    (h : modeE (C.e i j) ≠ 0) (hk : k ≠ j) : ¬ active C i k := by
  intro ha
  have hz := (G.owned i j h).2 k hk
  exact (by decide : (0 : Fin 4) ≠ 1) (hz.symm.trans ha.1)

end Handshake

-- === FiniteFair.lean ===

namespace FairFinite
open Relation

variable {α : Type} [Fintype α] (r : α → α → Prop)

def next (a b : α) : Prop := r a b ∨ ((¬ ∃ c, r a c) ∧ b=a)
abbrev reach := ReflTransGen r

structure Path (a b : α) where
  len : Nat
  walk : Nat → α
  first : walk 0 = a
  last : walk len = b
  valid : ∀ k, k < len → next r (walk k) (walk (k+1))

def nilPath (a : α) : Path r a a := ⟨0, fun _ => a,rfl,rfl,by omega⟩

def onePath {a b : α} (h : next r a b) : Path r a b where
  len := 1
  walk k := if k=0 then a else b
  first := rfl
  last := rfl
  valid k hk := by
    have : k=0 := by omega
    subst k
    simpa using h

def appendPath {a b c : α} (p : Path r a b) (q : Path r b c) : Path r a c where
  len := p.len + q.len
  walk k := if k ≤ p.len then p.walk k else q.walk (k-p.len)
  first := by simp [p.first]
  last := by
    by_cases h : q.len=0
    · simp [h,p.last,← q.last,h,q.first]
    · have hp : ¬ p.len + q.len ≤ p.len := by omega
      simpa [hp] using q.last
  valid k hk := by
    by_cases h1 : k < p.len
    · have h2 : k+1 ≤ p.len := by omega
      simpa [h1.le,h2] using p.valid k h1
    · have hp : p.len ≤ k := by omega
      have hq : k-p.len < q.len := by omega
      have hs : k+1-p.len = k-p.len+1 := by omega
      have h2 : ¬ k+1 ≤ p.len := by omega
      by_cases he : k=p.len
      · subst k
        simp only [le_refl,if_true,h2,if_false,p.last,Nat.add_sub_cancel_left]
        simpa [q.first] using q.valid 0 (by omega)
      · have h3 : ¬ k ≤ p.len := by omega
        simpa [h3,h2,hs] using q.valid (k-p.len) hq

lemma next_reach {a b : α} (h : next r a b) : reach r a b := by
  rcases h with h | ⟨_,rfl⟩
  · exact .single h
  · exact .refl

lemma pathOfReach {a b : α} (h : reach r a b) : Nonempty (Path r a b) := by
  induction h with
  | refl => exact ⟨nilPath r a⟩
  | tail h h' ih =>
    exact ⟨appendPath r ih.some (onePath r (.inl h'))⟩

lemma path_reaches {a b : α} (p : Path r a b) (k : Nat) (hk : k ≤ p.len) :
    reach r a (p.walk k) := by
  induction k with
  | zero => rw [p.first]
  | succ k ih => exact (ih (by omega)).trans (next_reach r (p.valid k (by omega)))

noncomputable def reachableSet (a : α) : Finset α := by
  classical
  exact Finset.univ.filter fun b => reach r a b

lemma mem_set {a b : α} : b ∈ reachableSet r a ↔ reach r a b := by
  classical
  simp [reachableSet]

lemma terminal (a : α) : ∃ b, reach r a b ∧ ∀ c, reach r b c → reach r c b := by
  classical
  let R := reachableSet r a
  have hn : R.Nonempty := ⟨a,(mem_set r).2 .refl⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image R (fun c => (reachableSet r c).card) hn
  refine ⟨b,(mem_set r).1 hb,?_⟩
  intro c hbc
  have hc : c ∈ R := (mem_set r).2 (((mem_set r).1 hb).trans hbc)
  have hsub : reachableSet r c ⊆ reachableSet r b := fun d hd =>
    (mem_set r).2 (hbc.trans ((mem_set r).1 hd))
  have heq := Finset.eq_of_subset_of_card_le hsub (hmin c hc)
  apply (mem_set r).1
  rw [heq]
  exact (mem_set r).2 .refl

lemma tour (b : α) (xs : List α)
    (h : ∀ c ∈ xs, reach r b c ∧ reach r c b) :
    ∃ p : Path r b b, ∀ c ∈ xs, ∃ k, k ≤ p.len ∧ p.walk k = c := by
  classical
  induction xs with
  | nil => exact ⟨nilPath r b, by simp⟩
  | cons c cs ih =>
    have hc := h c (by simp)
    obtain ⟨p,hp⟩ := ih (fun v hv => h v (by simp [hv]))
    let a := (pathOfReach r hc.1).some
    let z := (pathOfReach r hc.2).some
    let leg := appendPath r a z
    let t := appendPath r leg p
    refine ⟨t,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · refine ⟨a.len,by simp [t,leg,appendPath]; omega,?_⟩
      simp [t,leg,appendPath,a.last]
    · obtain ⟨k,hk,he⟩ := hp u hu
      refine ⟨leg.len+k,by simp [t,appendPath,hk],?_⟩
      by_cases hz : k=0
      · subst k
        simpa [t,appendPath,leg.last,p.first] using he
      · have hng : ¬ leg.len+k ≤ leg.len := by omega
        simpa [t,appendPath,hng] using he

lemma serial (b : α) : ∃ c, next r b c := by
  classical
  by_cases h : ∃ c, r b c
  · obtain ⟨c,hc⟩ := h
    exact ⟨c,Or.inl hc⟩
  · exact ⟨b,Or.inr ⟨h,rfl⟩⟩

-- A positive-length cycle visiting every vertex reachable from a terminal root.
lemma fullCycle (b : α) (hb : ∀ c, reach r b c → reach r c b) :
    ∃ p : Path r b b, 0 < p.len ∧ ∀ c, reach r b c → ∃ k, k < p.len ∧ p.walk k=c := by
  classical
  let xs := (reachableSet r b).toList
  obtain ⟨p,hp⟩ := tour r b xs (fun c hc => by
    have hh : reach r b c := (mem_set r).1 (Finset.mem_toList.mp hc)
    exact ⟨hh,hb c hh⟩)
  obtain ⟨c,hc⟩ := serial r b
  let q := appendPath r (onePath r hc) (pathOfReach r (hb c (next_reach r hc))).some
  let t := appendPath r p q
  have hq : 0 < q.len := by simp [q,appendPath,onePath]; omega
  refine ⟨t,by simp [t,appendPath]; omega,?_⟩
  intro u hu
  obtain ⟨k,hk,he⟩ := hp u (Finset.mem_toList.mpr ((mem_set r).2 hu))
  exact ⟨k,by simp [t,appendPath]; omega,by simpa [t,appendPath,hk] using he⟩

def repeatWalk {a b : α} (p : Path r a b) (q : Path r b b) (t : Nat) : α :=
  if t < p.len then p.walk t else q.walk ((t-p.len) % q.len)

lemma repeat_first {a b : α} (p : Path r a b) (q : Path r b b) :
    repeatWalk r p q 0 = a := by
  by_cases h : p.len=0
  · have hab : a=b := by simpa [h,p.first] using p.last
    simp [repeatWalk,h,q.first,hab]
  · simp [repeatWalk,show 0<p.len by omega,p.first]

lemma repeat_step {a b : α} (p : Path r a b) (q : Path r b b)
    (hq : 0 < q.len) (t : Nat) :
    next r (repeatWalk r p q t) (repeatWalk r p q (t+1)) := by
  by_cases ht : t < p.len
  · by_cases ht1 : t+1 < p.len
    · simpa [repeatWalk,ht,ht1] using p.valid t ht
    · have he : t+1=p.len := by omega
      simpa [repeatWalk,ht,ht1,he,q.first,p.last] using p.valid t ht
  · have ht1 : ¬ t+1 < p.len := by omega
    let k := (t-p.len) % q.len
    have hk : k < q.len := Nat.mod_lt _ hq
    have hs : t+1-p.len = t-p.len+1 := by omega
    have hm : (t+1-p.len) % q.len = (k+1) % q.len := by
      rw [hs,Nat.add_mod]
      simp [k,← Nat.add_mod]
    have hv := q.valid k hk
    simp only [repeatWalk,ht,ht1,if_false,hm]
    change next r (q.walk k) (q.walk ((k+1)%q.len))
    by_cases hlt : k+1 < q.len
    · rwa [Nat.mod_eq_of_lt hlt]
    · have he : k+1 = q.len := by omega
      rw [he,Nat.mod_self,q.first]
      simpa [he,q.last] using hv

def InfSeen (e : Nat → α) (c : α) : Prop := ∀ N, ∃ t ≥ N, e t = c

def Fair (e : Nat → α) : Prop :=
  (∀ t, next r (e t) (e (t+1))) ∧
  ∀ c d, InfSeen e c → r c d → InfSeen e d

lemma repeat_fair {a b : α} (p : Path r a b) (q : Path r b b)
    (hq : 0 < q.len)
    (hv : ∀ c, reach r b c → ∃ k, k < q.len ∧ q.walk k=c) :
    Fair r (repeatWalk r p q) := by
  refine ⟨repeat_step r p q hq,?_⟩
  intro c d hc hcd N
  obtain ⟨t,ht,hct⟩ := hc p.len
  have hnot : ¬ t<p.len := by omega
  have hpath := path_reaches r q ((t-p.len)%q.len) (Nat.mod_lt _ hq).le
  rw [show q.walk ((t-p.len)%q.len)=c by simpa [repeatWalk,hnot] using hct] at hpath
  obtain ⟨k,hk,he⟩ := hv d (hpath.tail hcd)
  let t' := p.len + (N+1)*q.len+k
  have hle : N ≤ t' := by
    have hm := Nat.le_mul_of_pos_right (N+1) hq
    omega
  have hnot' : ¬ t' < p.len := by dsimp [t']; omega
  have hmod : (t'-p.len)%q.len=k := by
    have hs : t'-p.len=(N+1)*q.len+k := by dsimp [t']; omega
    rw [hs,Nat.add_mod]
    simp [Nat.mod_eq_of_lt hk]
  exact ⟨t',hle,by simpa [repeatWalk,hnot',hmod] using he⟩

theorem fair_extension (a c : α) (hc : reach r a c) :
    ∃ e : Nat → α, e 0=a ∧ Fair r e ∧ ∃ t, e t=c := by
  classical
  obtain ⟨b,hcb,hb⟩ := terminal r c
  obtain ⟨q,hq,hv⟩ := fullCycle r b hb
  let p₁ := (pathOfReach r hc).some
  let p₂ := (pathOfReach r hcb).some
  let p := appendPath r p₁ p₂
  refine ⟨repeatWalk r p q,repeat_first r p q,repeat_fair r p q hq hv,p₁.len,?_⟩
  by_cases h : p₂.len=0
  · have hcb' : c=b := by simpa [h,p₂.first] using p₂.last
    simpa [repeatWalk,p,appendPath,h,q.first] using hcb'.symm
  · simp [repeatWalk,p,appendPath,p₁.last,show p₁.len < p₁.len+p₂.len by omega]

end FairFinite

-- === Invariant.lean ===

namespace Handshake
open DriveCurated.Batch234.SE994

variable {P : MPP} {n : Nat} {C : Cfg P n} {i j : Fin n}

lemma other_free (G : Good C) (h : modeA (C.a i) = modeE (C.e i j))
    (k : Fin n) (hk : k ≠ j) : modeE (C.e i k) = 0 := by
  by_cases h0 : modeE (C.e i j) = 0
  · by_contra h1
    have hh := (G.owned i k h1).1
    rw [h,h0] at hh
    exact h1 hh.symm
  · exact (G.owned i j h0).2 k hk

lemma pair_symm {a b : Fin 4} (h : pairOK a b) : pairOK b a := by
  unfold pairOK at *
  tauto

lemma change_good (G : Good C) (hij : i ≠ j)
    (a : A P) (e : E P)
    (hOld : modeA (C.a i) = modeE (C.e i j))
    (hNew : modeA a = modeE e)
    (hPair : pairOK (modeE e) (modeE (C.e j i)))
    (hCanon : canonical e) : Good (change C i j a e) := by
  have hOther := other_free G hOld
  constructor
  · intro k
    simp only [change]
    split
    · rename_i h
      exact (hij (h.1.symm.trans h.2)).elim
    · exact G.diag k
  · intro k l h
    by_cases hki : k = i
    · subst k
      by_cases hlj : l = j
      · subst l
        refine ⟨by simp [change,hNew], fun k hk => ?_⟩
        simpa [change,hk] using hOther k hk
      · have hz : modeE ((change C i j a e).e i l) = 0 := by
          simp [change,hlj,hOther l hlj]
        exact (h hz).elim
    · have hkl : modeE (C.e k l) ≠ 0 := by simpa [change,hki] using h
      simpa [change,hki] using G.owned k l hkl
  · intro k h
    by_cases hki : k = i
    · subst k
      exact ⟨j, by simp [change,hNew]⟩
    · simpa [change,hki] using G.marked k (by simpa [change,hki] using h)
  · intro k l
    by_cases hkl : k = i ∧ l = j
    · obtain ⟨rfl,rfl⟩ := hkl
      simpa [change,hij.symm] using hPair
    · by_cases hlk : l = i ∧ k = j
      · obtain ⟨rfl,rfl⟩ := hlk
        simpa [change,hij.symm] using pair_symm hPair
      · simpa [change,hkl,hlk] using G.pair k l
  · intro k l
    by_cases hkl : k = i ∧ l = j
    · simp [change,hkl,hCanon]
    · simpa [change,hkl] using G.canon k l

lemma rule_modes {a : A P} {e : E P} {b : A P} {f : E P} {a' : A P} {e' : E P}
    (h : Rule P a e b f a' e') :
    modeA a = modeE e ∧ modeA a' = modeE e' ∧ pairOK (modeE e') (modeE f) ∧ canonical e' := by
  cases h <;> simp [astate,estate,ackE,pairOK,canonical] 

lemma step_good {D : Cfg P n} (G : Good C) (h : SStep C D) : Good D := by
  obtain ⟨i,j,hij,a,e,hR,rfl⟩ := h
  obtain ⟨hOld,hNew,hPair,hCanon⟩ := rule_modes hR
  exact change_good G hij a e hOld hNew hPair hCanon

lemma rep_agent_at {D : Config P n} (G : Good C) (R : Rep C D) (h : modeE (C.e i j) ≠ 0) :
    D.agents i = if active C i j then nextQ (C.e j i) else valA (C.a i) := by
  classical
  split_ifs with hh
  · exact R.pendingVal i j hh
  · apply R.localVal
    intro k
    by_cases hk : k = j
    · simpa [hk] using hh
    · exact active_only G h hk

lemma rep_idle {D : Config P n} (G : Good C) (R : Rep C D) (h : modeA (C.a i) ≠ 1) :
    D.agents i = valA (C.a i) := R.localVal i (no_active_of_not_req G h)

end Handshake

-- === Projection.lean ===

namespace Handshake
open DriveCurated.Batch234.SE994
variable {P : MPP} {n : Nat} {C : Cfg P n} {D : Config P n} {i j : Fin n}

noncomputable def aproj (C : Cfg P n) (i j : Fin n) : Fin P.Q := by
  classical
  exact if active C i j then nextQ (C.e j i) else valA (C.a i)

noncomputable def eproj (C : Cfg P n) (i j : Fin n) : Fin P.S := by
  classical
  exact if active C i j then nextS (C.e j i) else valE (C.e i j)

lemma act_change_other (a : A P) (e : E P) {k l : Fin n}
    (h1 : ¬ (k = i ∧ l = j)) (h2 : ¬ (l = i ∧ k = j)) :
    active (change C i j a e) k l ↔ active C k l := by
  simp [active,change,h1,h2]

lemma rep_edges (R : Rep C D) (i j : Fin n) : D.edges i j = eproj C i j := R.edges i j

lemma aproj_nonreq (G : Good C) (R : Rep C D)
    (h : modeA (C.a i) ≠ 1) : D.agents i = aproj C i j := by
  classical
  simp [aproj,no_active_of_not_req G h j,rep_idle G R h]

lemma aproj_marked (G : Good C) (R : Rep C D) (h : modeE (C.e i j) ≠ 0) :
    D.agents i = aproj C i j := rep_agent_at G R h

lemma rep_change (G : Good C) (R : Rep C D) (hij : i ≠ j)
    (a : A P) (e : E P) (D' : Config P n)
    (hOld : modeA (C.a i) = modeE (C.e i j))
    (hNew : modeA a = modeE e)
    (hi : D'.agents i = aproj (change C i j a e) i j)
    (hj : if modeE (C.e j i) ≠ 0 then
        D'.agents j = aproj (change C i j a e) j i
      else D'.agents j = D.agents j)
    (ha : ∀ k, k ≠ i → k ≠ j → D'.agents k = D.agents k)
    (he1 : D'.edges i j = eproj (change C i j a e) i j)
    (he2 : D'.edges j i = eproj (change C i j a e) j i)
    (he : ∀ k l, ¬ (k=i ∧ l=j) → ¬ (k=j ∧ l=i) → D'.edges k l = D.edges k l) :
    Rep (change C i j a e) D' := by
  classical
  let C' := change C i j a e
  change Rep C' D'
  have hOther : ∀ k, k ≠ j → modeE (C'.e i k) = 0 := by
    intro k hk
    simp [C',change,hk,other_free G hOld k hk]
  have hOtherJ : ∀ k, k ≠ i → modeE (C.e j i) ≠ 0 → modeE (C'.e j k) = 0 := by
    intro k hk hmark
    simpa [C',change,hij.symm] using (G.owned j i hmark).2 k hk
  have unchanged : ∀ k l, ¬ (k=i ∧ l=j) → ¬ (k=j ∧ l=i) →
      (active C' k l ↔ active C k l) := by
    intro k l h1 h2
    exact act_change_other a e h1 (by tauto)
  have hfreeJ : modeE (C.e j i) = 0 → ¬ active C j i ∧ ¬ active C' j i := by
    intro h
    simp [active,C',change,hij.symm,h]
  constructor
  · intro k hk
    by_cases hki : k = i
    · subst k
      simpa [C',aproj,hk j] using hi
    · by_cases hkj : k = j
      · subst k
        by_cases hmark : modeE (C.e j i) ≠ 0
        · rw [if_pos hmark] at hj
          unfold aproj at hj
          rw [if_neg (hk i)] at hj
          simpa [C',change,hij.symm] using hj
        · have hh : D'.agents j = D.agents j := by simpa [hmark] using hj
          rw [hh]
          have h0 : ∀ l, ¬ active C j l := by
            intro l
            by_cases hl : l=i
            · subst l
              exact (hfreeJ (not_ne_iff.mp hmark)).1
            · exact fun h => hk l ((unchanged j l (by tauto) (by tauto)).2 h)
          simpa [C',change,hij.symm] using R.localVal j h0
      · rw [ha k hki hkj]
        have h0 : ∀ l, ¬ active C k l := by
          intro l
          exact fun h => hk l ((unchanged k l (by tauto) (by tauto)).2 h)
        simpa [C',change,hki] using R.localVal k h0
  · intro k l hkl
    by_cases hki : k = i
    · subst k
      have hlj : l=j := by
        by_contra hh
        have hz := hOther l hh
        exact (by decide : (0 : Fin 4) ≠ 1) (hz.symm.trans hkl.1)
      subst l
      simpa [C',aproj,hkl] using hi
    · by_cases hkj : k = j
      · subst k
        by_cases hli : l = i
        · subst l
          have hmark : modeE (C.e j i) ≠ 0 := by
            have hh : modeE (C.e j i) = 1 := by simpa [C',change,hij.symm] using hkl.1
            rw [hh]
            decide
          simpa [C',aproj,hkl,hmark] using hj
        · have hn : ¬ (modeE (C.e j i) ≠ 0) := by
            intro hmark
            have hz := hOtherJ l hli hmark
            exact (by decide : (0 : Fin 4) ≠ 1) (hz.symm.trans hkl.1)
          have hh : D'.agents j = D.agents j := by simpa [hn] using hj
          rw [hh]
          have hOldActive := (unchanged j l (by tauto) (by tauto)).1 hkl
          simpa [C',change,hli] using R.pendingVal j l hOldActive
      · rw [ha k hki hkj]
        have hOldActive := (unchanged k l (by tauto) (by tauto)).1 hkl
        have eh : C'.e l k = C.e l k := by
          simp [C',change,hkj]
        simpa only [eh] using R.pendingVal k l hOldActive
  · intro k l
    by_cases h1 : k=i ∧ l=j
    · obtain ⟨rfl,rfl⟩ := h1
      exact he1
    · by_cases h2 : k=j ∧ l=i
      · obtain ⟨rfl,rfl⟩ := h2
        exact he2
      · rw [he k l h1 h2,rep_edges R]
        change eproj C k l = eproj C' k l
        have hh := unchanged k l h1 h2
        have ha : C'.e k l = C.e k l := by simp [C',change,h1]
        have hb : C'.e l k = C.e l k := by simp [C',change,show ¬ (l=i ∧ k=j) by tauto]
        simp [eproj,hh,ha,hb]

end Handshake

-- === Soundness.lean ===

namespace Handshake
open DriveCurated.Batch234.SE994
variable {P : MPP} {n : Nat} {C : Cfg P n} {D : Config P n} {i j : Fin n}

def srcUpdate (D : Config P n) (i j : Fin n) (p q : Fin P.Q) (s r : Fin P.S) : Config P n :=
  ⟨fun k => if k=i then p else if k=j then q else D.agents k,
   fun k l => if k=i ∧ l=j then s else if k=j ∧ l=i then r else D.edges k l⟩

-- Each local transition either preserves the projection or is a single original
-- two-way step. Outputs of the physical agent states remain safe when both
-- endpoints of the projected step have a stable common output.
lemma rule_sound (G : Good C) (R : Rep C D) (hij : i ≠ j)
    {a : A P} {e : E P} (hR : Rule P (C.a i) (C.e i j) (C.a j) (C.e j i) a e) :
    ∃ D' : Config P n, (D'=D ∨ Step P D D') ∧
      Rep (change C i j a e) D' ∧
      (∀ b : Bool, ConfigOutput P D b → ConfigOutput P D' b →
        ((∀ k, P.out (valA (C.a k)) = b) → ∀ k, P.out (valA ((change C i j a e).a k)) = b)) := by
  classical
  have modes := rule_modes hR
  have ei := rep_edges R i j
  have ej := rep_edges R j i
  have ai := fun h : modeA (C.a i) ≠ 1 => rep_idle G R h
  have aj := fun h : modeA (C.a j) ≠ 1 => rep_idle G R h
  have aim := fun h : modeE (C.e i j) ≠ 0 => aproj_marked G R h
  have ajm := fun h : modeE (C.e j i) ≠ 0 => aproj_marked G R h
  generalize hai : C.a i = aa at hR
  generalize hei : C.e i j = ee at hR
  generalize haj : C.a j = bb at hR
  generalize hej : C.e j i = ff at hR
  cases hR with
  | request p q s r =>
    refine ⟨D, Or.inl rfl, ?_, ?_⟩
    · apply rep_change G R hij _ _ D
      · exact modes.1
      · exact modes.2.1
      · have h := ai (by simp [hai,astate,modeA])
        simpa [aproj,active,change,hij.symm,hai,hej,astate,estate,modeE,valA] using h
      · simp [hej,estate,modeE]
      · simp
      · simpa [eproj,active,change,hij.symm,hei,hej,estate,modeE,valE] using ei
      · simpa [eproj,active,change,hij.symm,hei,hej,estate,modeE,valE] using ej
      · simp
    · intro b _ _ hprev k
      by_cases hk : k=i
      · subst k
        simpa [change,astate,hai,valA] using hprev i
      · simpa [change,hk] using hprev k
  | acknowledge p q s r p' q' s' r' ht =>
    let D' := srcUpdate D i j p' q' s' r'
    have hp : D.agents i = p := by
      simpa [hai,astate,valA] using ai (by simp [hai,astate,modeA])
    have hq : D.agents j = q := by
      simpa [aproj,active,haj,hei,hej,astate,estate,modeE,valA] using
        ajm (by simp [hej,estate,modeE])
    have hs : D.edges i j = s := by simpa [eproj,active,hei,hej,estate,modeE,valE] using ei
    have hr : D.edges j i = r := by simpa [eproj,active,hei,hej,estate,modeE,valE] using ej
    refine ⟨D', Or.inr ?_, ?_, ?_⟩
    · refine ⟨i,j,hij,?_,?_,?_⟩
      · simpa [D',srcUpdate,hij,hij.symm,hp,hq,hs,hr] using ht
      · intro k hk hl
        simp [D',srcUpdate,hk,hl]
      · intro k l hk hl
        simp [D',srcUpdate,hk,hl]
    · apply rep_change G R hij _ _ D'
      · exact modes.1
      · exact modes.2.1
      · simp [D',srcUpdate,aproj,active,change,hij.symm,astate,ackE,modeE,valA]
      · simp [D',srcUpdate,aproj,active,change,hij.symm,hej,estate,ackE,modeE,nextQ]
      · intro k hk hl; simp [D',srcUpdate,hk,hl]
      · simp [D',srcUpdate,eproj,active,change,hij.symm,ackE,modeE,valE]
      · simp [D',srcUpdate,eproj,active,change,hij.symm,hej,estate,ackE,modeE,nextS]
      · intro k l hk hl; simp [D',srcUpdate,hk,hl]
    · intro b _ ha' hprev k
      by_cases hk : k=i
      · subst k
        simpa [D',srcUpdate,change,astate,valA] using ha' i
      · simpa [change,hk] using hprev k
  | commit p q s r q' s' =>
    refine ⟨D, Or.inl rfl, ?_, ?_⟩
    · apply rep_change G R hij _ _ D
      · exact modes.1
      · exact modes.2.1
      · have h := aim (by simp [hei,estate,modeE])
        simpa [aproj,active,change,hij.symm,hei,hej,estate,ackE,modeE,nextQ,astate,valA] using h
      · have h := ajm (by simp [hej,ackE,modeE])
        simpa [aproj,active,change,hij.symm,hei,hej,haj,estate,ackE,modeE,astate,valA] using h
      · simp
      · simpa [eproj,active,change,hij.symm,hei,hej,estate,ackE,modeE,nextS,valE] using ei
      · simpa [eproj,active,change,hij.symm,hei,hej,estate,ackE,modeE,valE] using ej
      · simp
    · intro b ha _ hprev k
      by_cases hk : k=i
      · subst k
        have h : D.agents i = q' := by
          simpa [aproj,active,hei,hej,estate,ackE,modeE,nextQ] using
            aim (by simp [hei,estate,modeE])
        simpa [change,astate,valA,← h] using ha i
      · simpa [change,hk] using hprev k
  | release p q q' s r' s' =>
    refine ⟨D, Or.inl rfl, ?_, ?_⟩
    · apply rep_change G R hij _ _ D
      · exact modes.1
      · exact modes.2.1
      · have h := aim (by simp [hei,ackE,modeE])
        simpa [aproj,active,change,hij.symm,hai,hei,hej,astate,estate,ackE,modeE,valA] using h
      · have h := ajm (by simp [hej,estate,modeE])
        simpa [aproj,active,change,hij.symm,hei,hej,estate,ackE,modeE] using h
      · simp
      · simpa [eproj,active,change,hij.symm,hei,hej,estate,ackE,modeE,valE] using ei
      · simpa [eproj,active,change,hij.symm,hei,hej,estate,ackE,modeE,valE] using ej
      · simp
    · intro b _ _ hprev k
      by_cases hk : k=i
      · subst k
        simpa [change,astate,hai,valA] using hprev i
      · simpa [change,hk] using hprev k
  | finish p q s r' m =>
    refine ⟨D, Or.inl rfl, ?_, ?_⟩
    · apply rep_change G R hij _ _ D
      · exact modes.1
      · exact modes.2.1
      · have h := aim (by simp [hei,estate,modeE])
        simpa [aproj,active,change,hij.symm,hai,hei,hej,astate,estate,modeE,valA] using h
      · simp [hej,estate,modeE]
      · simp
      · simpa [eproj,active,change,hij.symm,hei,hej,estate,modeE,valE] using ei
      · simpa [eproj,active,change,hij.symm,hei,hej,estate,modeE,valE] using ej
      · simp
    · intro b _ _ hprev k
      by_cases hk : k=i
      · subst k
        simpa [change,astate,hai,valA] using hprev i
      · simpa [change,hk] using hprev k
  | cancel p q s r m =>
    refine ⟨D, Or.inl rfl, ?_, ?_⟩
    · apply rep_change G R hij _ _ D
      · exact modes.1
      · exact modes.2.1
      · have h := aim (by simp [hei,estate,modeE])
        simpa [aproj,active,change,hij.symm,hai,hei,hej,astate,estate,modeE,valA] using h
      · simp [hej,estate,modeE]
      · simp
      · simpa [eproj,active,change,hij.symm,hei,hej,estate,modeE,valE] using ei
      · simpa [eproj,active,change,hij.symm,hei,hej,estate,modeE,valE] using ej
      · simp
    · intro b _ _ hprev k
      by_cases hk : k=i
      · subst k
        simpa [change,astate,hai,valA] using hprev i
      · simpa [change,hk] using hprev k

end Handshake

-- === Progress.lean ===

namespace Handshake
open DriveCurated.Batch234.SE994
open BigOperators
variable {P : MPP} {n : Nat} {C : Cfg P n} {D : Config P n} {i j : Fin n}

def phaseWeight (m : Fin 4) : Nat := if m=0 then 0 else 4-m.val
def weight (C : Cfg P n) : Nat := ∑ i : Fin n, phaseWeight (modeA (C.a i))

lemma weight_decreases (C : Cfg P n) (a : A P) (e : E P)
    (i j : Fin n) (h : phaseWeight (modeA a) < phaseWeight (modeA (C.a i))) :
    weight (change C i j a e) < weight C := by
  unfold weight
  apply Finset.sum_lt_sum
  · intro k _
    by_cases hk : k=i
    · subst k
      simpa [change] using h.le
    · simp [change,hk]
  · exact ⟨i,Finset.mem_univ _,by simpa [change] using h⟩

lemma states_eq {a : A P} {m : Fin 4} (h : modeA a=m) : a=astate m (valA a) := by
  cases a; simp_all [astate,modeA,valA]

lemma edges_eq (G : Good C) {m : Fin 4} (h : modeE (C.e i j)=m) (hm : m≠2) :
    C.e i j = estate m (valE (C.e i j)) := by
  have hne : modeE (C.e i j) ≠ 2 := by rwa [h]
  simpa [h] using G.canon i j hne

lemma ack_eq {e : E P} (h : modeE e=2) : e=ackE (valE e) (nextQ e) (nextS e) := by
  rcases e with ⟨m,s,q,r⟩
  simp [modeE] at h
  simp [ackE,h]

lemma pair_cases_req {m : Fin 4} (h : pairOK 1 m) : m=0 ∨ m=2 := by
  simpa [pairOK] using h
lemma pair_cases_ack {m : Fin 4} (h : pairOK 2 m) : m=1 ∨ m=3 := by
  simpa [pairOK] using h
lemma pair_cases_done {m : Fin 4} (h : pairOK 3 m) : m=2 ∨ m=0 := by
  simpa [pairOK,or_comm] using h

lemma cancel_possible (G : Good C) (hij : i≠j)
    (h1 : modeE (C.e i j)=1) (h0 : modeE (C.e j i)=0) :
    ∃ C', SStep C C' ∧ weight C'<weight C := by
  have hm := (G.owned i j (by rw [h1]; decide)).1.trans h1
  let a := astate 0 (valA (C.a i))
  let e := estate 0 (valE (C.e i j))
  refine ⟨change C i j a e,⟨i,j,hij,a,e,?_,rfl⟩,weight_decreases C a e i j (by simp [a,astate,hm,modeA,phaseWeight])⟩
  have hRule : Rule P (astate 1 (valA (C.a i))) (estate 1 (valE (C.e i j)))
      (astate (modeA (C.a j)) (valA (C.a j))) (estate 0 (valE (C.e j i))) a e := .cancel _ _ _ _ _
  simpa only [← states_eq hm,← edges_eq G h1 (by decide),← states_eq (rfl : modeA (C.a j)=modeA (C.a j)),← edges_eq G h0 (by decide)] using hRule

lemma commit_possible (G : Good C) (hij : i≠j)
    (h1 : modeE (C.e i j)=1) (h2 : modeE (C.e j i)=2) :
    ∃ C', SStep C C' ∧ weight C'<weight C := by
  have hm := (G.owned i j (by rw [h1]; decide)).1.trans h1
  have hn := (G.owned j i (by rw [h2]; decide)).1.trans h2
  let a := astate 3 (nextQ (C.e j i))
  let e := estate 3 (nextS (C.e j i))

  refine ⟨change C i j a e,⟨i,j,hij,a,e,?_,rfl⟩,weight_decreases C a e i j (by simp [a,astate,hm,modeA,phaseWeight])⟩
  have hRule : Rule P (astate 1 (valA (C.a i))) (estate 1 (valE (C.e i j)))
      (astate 2 (valA (C.a j))) (ackE (valE (C.e j i)) (nextQ (C.e j i)) (nextS (C.e j i))) a e := .commit _ _ _ _ _ _
  exact hRule |> fun h => by
    simpa only [← states_eq hm,← edges_eq G h1 (by decide),← states_eq hn,← ack_eq h2] using h

lemma release_possible (G : Good C) (hij : i≠j)
    (h2 : modeE (C.e i j)=2) (h3 : modeE (C.e j i)=3) :
    ∃ C', SStep C C' ∧ weight C'<weight C := by
  have hm := (G.owned i j (by rw [h2]; decide)).1.trans h2
  have hn := (G.owned j i (by rw [h3]; decide)).1.trans h3
  let a := astate 0 (valA (C.a i))
  let e := estate 0 (valE (C.e i j))
  refine ⟨change C i j a e,⟨i,j,hij,a,e,?_,rfl⟩,weight_decreases C a e i j (by simp [a,astate,hm,modeA,phaseWeight])⟩
  have hRule : Rule P (astate 2 (valA (C.a i))) (ackE (valE (C.e i j)) (nextQ (C.e i j)) (nextS (C.e i j)))
      (astate 3 (valA (C.a j))) (estate 3 (valE (C.e j i))) a e := .release _ _ _ _ _ _
  simpa only [← states_eq hm,← ack_eq h2,← states_eq hn,← edges_eq G h3 (by decide)] using hRule

lemma finish_possible (G : Good C) (hij : i≠j)
    (h3 : modeE (C.e i j)=3) (h0 : modeE (C.e j i)=0) :
    ∃ C', SStep C C' ∧ weight C'<weight C := by
  have hm := (G.owned i j (by rw [h3]; decide)).1.trans h3
  let a := astate 0 (valA (C.a i))
  let e := estate 0 (valE (C.e i j))
  refine ⟨change C i j a e,⟨i,j,hij,a,e,?_,rfl⟩,weight_decreases C a e i j (by simp [a,astate,hm,modeA,phaseWeight])⟩
  have hRule : Rule P (astate 3 (valA (C.a i))) (estate 3 (valE (C.e i j)))
      (astate (modeA (C.a j)) (valA (C.a j))) (estate 0 (valE (C.e j i))) a e := .finish _ _ _ _ _
  simpa only [← states_eq hm,← edges_eq G h3 (by decide),← states_eq (rfl : modeA (C.a j)=modeA (C.a j)),← edges_eq G h0 (by decide)] using hRule

lemma reducing (G : Good C) (hi : modeA (C.a i) ≠ 0) :
    ∃ C', SStep C C' ∧ weight C' < weight C := by
  obtain ⟨j,hj⟩ := G.marked i hi
  have hne : i≠j := by
    intro h
    subst j
    exact hi (hj.symm.trans (G.diag i))
  have hpair := G.pair i j
  have hm : modeE (C.e i j)=1 ∨ modeE (C.e i j)=2 ∨ modeE (C.e i j)=3 := by
    have hz : modeE (C.e i j) ≠ 0 := by rwa [hj]
    generalize h : modeE (C.e i j)=m at *
    fin_cases m <;> simp_all
  rcases hm with h1|h2|h3
  · have h := pair_cases_req (by simpa [h1] using hpair)
    rcases h with hz|ha
    · exact cancel_possible G hne h1 hz
    · exact commit_possible G hne h1 ha
  · have h := pair_cases_ack (by simpa [h2] using hpair)
    rcases h with hr|hd
    · exact commit_possible G hne.symm hr h2
    · exact release_possible G hne h2 hd
  · have h := pair_cases_done (by simpa [h3] using hpair)
    rcases h with ha|hz
    · exact release_possible G hne.symm ha h3
    · exact finish_possible G hne h3 hz

lemma clean_of_idle (G : Good C) (h : ∀ i, modeA (C.a i)=0) :
    ∃ D : Config P n, C=clean D := by
  refine ⟨⟨fun i => valA (C.a i), fun i j => valE (C.e i j)⟩,?_⟩
  apply Cfg.ext'
  · intro i
    exact states_eq (h i)
  · intro i j
    have he : modeE (C.e i j)=0 := by
      by_contra hn
      exact hn ((G.owned i j hn).1.symm.trans (h i))
    exact edges_eq G he (by decide)

lemma cleanable (C : Cfg P n) (G : Good C) : ∃ D : Config P n, SReach C (clean D) := by
  classical
  by_cases h : ∀ i, modeA (C.a i)=0
  · obtain ⟨D,rfl⟩ := clean_of_idle G h
    exact ⟨D,.refl⟩
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨C',hs,hw⟩ := reducing G hi
    obtain ⟨D,hD⟩ := cleanable C' (step_good G hs)
    exact ⟨D,(Relation.ReflTransGen.single hs).trans hD⟩
termination_by weight C
decreasing_by exact hw

lemma sim_complete (D D' : Config P n) (h : Step P D D') : SReach (clean D) (clean D') := by
  obtain ⟨i,j,hij,ht,ha,he⟩ := h
  let C0 := clean D
  let C1 := change C0 j i (astate 1 (D.agents j)) (estate 1 (D.edges j i))
  let C2 := change C1 i j (astate 2 (D'.agents i)) (ackE (D'.edges i j) (D'.agents j) (D'.edges j i))
  let C3 := change C2 j i (astate 3 (D'.agents j)) (estate 3 (D'.edges j i))
  let C4 := change C3 i j (astate 0 (D'.agents i)) (estate 0 (D'.edges i j))
  let C5 := change C4 j i (astate 0 (D'.agents j)) (estate 0 (D'.edges j i))
  have h1 : SStep C0 C1 := by
    refine ⟨j,i,hij.symm,_,_,?_,rfl⟩
    exact .request _ _ _ _
  have h2 : SStep C1 C2 := by
    refine ⟨i,j,hij,_,_,?_,rfl⟩
    simpa [C1,C0,change,clean,hij] using Rule.acknowledge _ _ _ _ _ _ _ _ ht
  have h3 : SStep C2 C3 := by
    refine ⟨j,i,hij.symm,_,_,?_,rfl⟩
    simpa [C2,C1,C0,change,clean,hij.symm] using
      (Rule.commit (D'.agents i) (D.agents j) (D'.edges i j) (D.edges j i) (D'.agents j) (D'.edges j i))
  have h4 : SStep C3 C4 := by
    refine ⟨i,j,hij,_,_,?_,rfl⟩
    simpa [C3,C2,C1,C0,change,clean,hij] using
      (Rule.release (D'.agents i) (D'.agents j) (D'.agents j) (D'.edges i j) (D'.edges j i) (D'.edges j i))
  have h5 : SStep C4 C5 := by
    refine ⟨j,i,hij.symm,_,_,?_,rfl⟩
    simpa [C4,C3,C2,C1,C0,change,clean,hij.symm] using
      (Rule.finish (D'.agents i) (D'.agents j) (D'.edges i j) (D'.edges j i) 0)
  have hend : C5=clean D' := by
    apply Cfg.ext'
    · intro k
      by_cases hki : k=i
      · subst k; simp [C5,C4,C3,C2,C1,C0,clean,change,hij]
      · by_cases hkj : k=j
        · subst k; simp [C5,C4,C3,C2,C1,C0,clean,change,hij.symm]
        · simp [C5,C4,C3,C2,C1,C0,clean,change,hki,hkj,ha k hki hkj]
    · intro k l
      by_cases hk : k=i ∧ l=j
      · obtain ⟨rfl,rfl⟩ := hk
        simp [C5,C4,C3,C2,C1,C0,clean,change,hij]
      · by_cases hl : k=j ∧ l=i
        · obtain ⟨rfl,rfl⟩ := hl
          simp [C5,C4,C3,C2,C1,C0,clean,change,hij.symm]
        · simp [C5,C4,C3,C2,C1,C0,clean,change,hk,hl,he k l hk hl]
  rw [← hend]
  exact ((((Relation.ReflTransGen.single h1).tail h2).tail h3).tail h4).tail h5

lemma sim_complete_reach (D D' : Config P n) (h : Reachable P D D') :
    SReach (clean D) (clean D') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.trans (sim_complete _ _ hs)

end Handshake

-- === Encoding.lean ===

namespace Handshake
open DriveCurated.Batch234.SE994
variable (P : MPP)

noncomputable def aCode : A P ≃ Fin (Fintype.card (A P)) := Fintype.equivFin _
noncomputable def eCode : E P ≃ Fin (Fintype.card (E P)) := Fintype.equivFin _

instance : Nonempty (A P) := ⟨astate 0 ⟨0,P.hQ⟩⟩
instance : Nonempty (E P) := ⟨estate 0 P.s0⟩

noncomputable def simP : MPP where
  Q := Fintype.card (A P)
  Sigma := P.Sigma
  S := Fintype.card (E P)
  hQ := Fintype.card_pos
  hSigma := P.hSigma
  hS := Fintype.card_pos
  s0 := eCode P (estate 0 P.s0)
  inp x := aCode P (astate 0 (P.inp x))
  out x := P.out (valA ((aCode P).symm x))
  trans x y :=
    y.1 = x.1 ∧ y.2.1 = x.2.1 ∧
      Rule P ((aCode P).symm x.2.2.1) ((eCode P).symm x.2.2.2)
        ((aCode P).symm x.1) ((eCode P).symm x.2.1)
        ((aCode P).symm y.2.2.1) ((eCode P).symm y.2.2.2)

lemma sim_isIO : IsIOMPP (simP P) := by
  intro p s q r p' s' q' r' h
  exact ⟨h.1,h.2.1⟩

noncomputable def pack {n : Nat} (C : Cfg P n) : Config (simP P) n :=
  ⟨fun i => aCode P (C.a i), fun i j => eCode P (C.e i j)⟩

noncomputable def unpack {n : Nat} (C : Config (simP P) n) : Cfg P n :=
  ⟨fun i => (aCode P).symm (C.agents i), fun i j => (eCode P).symm (C.edges i j)⟩

@[simp] lemma unpack_pack {n : Nat} (C : Cfg P n) : unpack P (pack P C) = C := by
  apply Cfg.ext' <;> simp [pack,unpack]

@[simp] lemma pack_unpack {n : Nat} (C : Config (simP P) n) : pack P (unpack P C) = C := by
  cases C
  simp only [pack,unpack]
  congr 1
  · funext i; exact (aCode P).apply_symm_apply _
  · funext i j; exact (eCode P).apply_symm_apply _

@[simp] lemma pack_init {n : Nat} (w : Fin n → Fin P.Sigma) :
    pack P (clean (initConfig P w)) = initConfig (simP P) w := rfl

lemma pack_output {n : Nat} (C : Cfg P n) (b : Bool) :
    ConfigOutput (simP P) (pack P C) b ↔ ∀ k, P.out (valA (C.a k)) = b := by
  simp [ConfigOutput,pack,simP]

lemma pack_step {n : Nat} (C D : Cfg P n) :
    Step (simP P) (pack P C) (pack P D) ↔ SStep C D := by
  constructor
  · intro h
    obtain ⟨j,i,hji,ht,ha,he⟩ := h
    change (aCode P (D.a j) = aCode P (C.a j)) ∧
      (eCode P (D.e j i) = eCode P (C.e j i)) ∧
      Rule P ((aCode P).symm (aCode P (C.a i))) ((eCode P).symm (eCode P (C.e i j)))
        ((aCode P).symm (aCode P (C.a j))) ((eCode P).symm (eCode P (C.e j i)))
        ((aCode P).symm (aCode P (D.a i))) ((eCode P).symm (eCode P (D.e i j))) at ht
    simp only [Equiv.apply_eq_iff_eq,Equiv.symm_apply_apply] at ht
    refine ⟨i,j,hji.symm,D.a i,D.e i j,ht.2.2,?_⟩
    apply Cfg.ext'
    · intro k
      by_cases hk : k=i
      · subst k
        simp [change]
      · by_cases hl : k=j
        · subst k
          simpa [change,hji] using ht.1
        · have h := (aCode P).injective (ha k hl hk)
          simpa [change,hk] using h
    · intro k l
      by_cases hk : k=i ∧ l=j
      · obtain ⟨rfl,rfl⟩ := hk
        simp [change]
      · by_cases hl : k=j ∧ l=i
        · obtain ⟨rfl,rfl⟩ := hl
          simpa [change,hji] using ht.2.1
        · have h := (eCode P).injective (he k l hl hk)
          simpa [change,hk] using h
  · rintro ⟨i,j,hij,a,e,hr,rfl⟩
    refine ⟨j,i,hij.symm,?_,?_,?_⟩
    · change aCode P ((change C i j a e).a j) = aCode P (C.a j) ∧
        eCode P ((change C i j a e).e j i) = eCode P (C.e j i) ∧
        Rule P ((aCode P).symm (aCode P (C.a i))) ((eCode P).symm (eCode P (C.e i j)))
          ((aCode P).symm (aCode P (C.a j))) ((eCode P).symm (eCode P (C.e j i)))
          ((aCode P).symm (aCode P ((change C i j a e).a i)))
          ((eCode P).symm (eCode P ((change C i j a e).e i j)))
      simpa [change,hij.symm] using hr
    · intro k hk hl
      simp [pack,change,hl] <;> rfl
    · intro k l hk hl
      simp [pack,change,hl] <;> rfl

lemma pack_reach {n : Nat} {C D : Cfg P n} (h : SReach C D) :
    Reachable (simP P) (pack P C) (pack P D) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ((pack_step P _ _).2 hs)

lemma unpack_reach {n : Nat} {C D : Config (simP P) n}
    (h : Reachable (simP P) C D) : SReach (unpack P C) (unpack P D) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    apply ih.tail
    apply (pack_step P _ _).1
    simpa using hs

end Handshake

-- === Solve.lean ===

namespace Handshake
open DriveCurated.Batch234.SE994

noncomputable instance configFintype (P : MPP) (n : Nat) : Fintype (Config P n) :=
  Fintype.ofEquiv ((Fin n → Fin P.Q) × (Fin n → Fin n → Fin P.S))
    { toFun := fun x => ⟨x.1,x.2⟩
      invFun := fun c => (c.agents,c.edges)
      left_inv := by intro x; cases x; rfl
      right_inv := by intro x; cases x; rfl }

lemma cfg_eq {P : MPP} {n} {C D : Config P n}
    (ha : ∀ i, C.agents i=D.agents i) (he : ∀ i j,C.edges i j=D.edges i j) : C=D := by
  cases C; cases D; congr
  · exact funext ha
  · exact funext (fun i => funext (he i))

lemma trace_reach {P : MPP} {n} {e : Nat → Config P n}
    (hf : ∀ t, NextStep P (e t) (e (t+1))) (t u : Nat) (h : t≤u) :
    Reachable P (e t) (e u) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp; exact .refl
  | succ k ih =>
    have hs := hf (t+k)
    exact (ih (by omega)).trans (FairFinite.next_reach (Step P) hs)

lemma stable_reach {P : MPP} {n} {C D : Config P n} {b : Bool}
    (h : OutputStable P C b) (hr : Reachable P C D) : OutputStable P D b :=
  fun E he => h E (hr.trans he)

lemma stable_dense {P : MPP} {pred} (hp : ComputesPredicate P pred)
    {n : Nat} (hn : 2 ≤ n) (w : Fin n → Fin P.Sigma)
    {D : Config P n} (hD : Reachable P (initConfig P w) D) :
    ∃ E, Reachable P D E ∧ OutputStable P E (pred n w) := by
  obtain ⟨e,he0,hfair,tC,htC⟩ :=
    FairFinite.fair_extension (Step P) (initConfig P w) D hD
  have hf : FairExec P e := hfair
  obtain ⟨t,ht⟩ := hp n hn w e he0 hf
  by_cases h : t≤tC
  · refine ⟨D,.refl,?_⟩
    rw [← htC]
    exact stable_reach ht (trace_reach hf.1 t tC h)
  · refine ⟨e t,?_,ht⟩
    rw [← htC]
    exact trace_reach hf.1 tC t (by omega)

lemma recurrent {P : MPP} {n} (e : Nat → Config P n) :
    ∃ C, FairFinite.InfSeen e C := by
  classical
  by_contra hh
  have hn : ∀ c, ∃ N, ∀ t, N ≤ t → e t ≠ c := by
    intro c
    have hnc : ¬ FairFinite.InfSeen e c := fun h => hh ⟨c,h⟩
    unfold FairFinite.InfSeen at hnc
    push Not at hnc
    exact hnc
  choose N hN using hn
  let t := (Finset.univ : Finset (Config P n)).sup N
  have hle : N (e t) ≤ t := Finset.le_sup (f := N) (Finset.mem_univ _)
  exact hN (e t) t hle rfl

lemma recurrent_reaches {P : MPP} {n} {e : Nat → Config P n}
    (hf : FairExec P e) {C D : Config P n} (h : FairFinite.InfSeen e C)
    (hr : Reachable P C D) : FairFinite.InfSeen e D := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact hf.2 _ _ ih hs

lemma clean_unique {P : MPP} {n} {D E : Config P n} (R : Rep (clean E) D) : D=E := by
  apply cfg_eq
  · intro i
    simpa [clean,astate,valA] using R.localVal i (by simp [clean,estate,active,modeE])
  · intro i j
    simpa [clean,estate,active,modeE,valE] using R.edges i j

lemma sim_sound_reach {P : MPP} {n} {C E : Cfg P n} {D : Config P n}
    (G : Good C) (R : Rep C D) (hr : SReach C E) :
    ∃ D', Reachable P D D' ∧ Good E ∧ Rep E D' := by
  induction hr with
  | refl => exact ⟨D,.refl,G,R⟩
  | tail _ hs ih =>
    obtain ⟨D₁,hD₁,hG₁,hR₁⟩ := ih
    obtain ⟨i,j,hij,a,e,hRule,rfl⟩ := hs
    obtain ⟨D₂,hD₂,hrep,_⟩ := rule_sound hG₁ hR₁ hij hRule
    refine ⟨D₂,?_,step_good hG₁ ⟨i,j,hij,a,e,hRule,rfl⟩,hrep⟩
    rcases hD₂ with rfl | hs
    · exact hD₁
    · exact hD₁.tail hs

lemma sim_preserve_stable {P : MPP} {n} (D : Config P n) (b : Bool)
    (h : OutputStable P D b) :
    OutputStable (simP P) (pack P (clean D)) b := by
  intro E hr
  have hreach := unpack_reach P hr
  simp only [unpack_pack] at hreach
  suffices ∀ X : Cfg P n, SReach (clean D) X →
      ∀ k, P.out (valA (X.a k)) = b by
    have hp := (pack_output P (unpack P E) b).2 (this _ hreach)
    simpa using hp
  intro X hx
  have hInv : ∃ Y : Config P n, Reachable P D Y ∧ Good X ∧ Rep X Y ∧
      (∀ k, P.out (valA (X.a k)) = b) := by
    induction hx with
    | refl =>
      exact ⟨D,.refl,clean_good D,clean_rep D,by
        intro k; exact h D .refl k⟩
    | tail _ hs ih =>
      obtain ⟨Y,hY,hG,hR,hOut⟩ := ih
      obtain ⟨i,j,hij,a,e,hRule,rfl⟩ := hs
      obtain ⟨Y',hY',hR',hOutput⟩ := rule_sound hG hR hij hRule
      have hr' : Reachable P D Y' := by
        rcases hY' with rfl | hs
        · exact hY
        · exact hY.tail hs
      exact ⟨Y',hr',step_good hG ⟨i,j,hij,a,e,hRule,rfl⟩,hR',hOutput b (h Y hY) (h Y' hr') hOut⟩
  obtain ⟨_,_,_,_,hOut⟩ := hInv
  exact hOut

lemma sim_computes (P : MPP) (pred : ∀ n : Nat, (Fin n → Fin P.Sigma) → Bool)
    (hp : ComputesPredicate P pred) :
    ComputesPredicate (simP P) pred := by
  intro n hn w e he0 hf
  change (Fin n → Fin P.Sigma) at w
  obtain ⟨C,hC⟩ := recurrent e
  obtain ⟨t,_,ht⟩ := hC 0
  have hr : Reachable (simP P) (pack P (clean (initConfig P w))) C := by
    rw [← ht,pack_init,← he0]
    exact trace_reach hf.1 0 t (Nat.zero_le _)
  have hsim := unpack_reach P hr
  simp only [unpack_pack] at hsim
  obtain ⟨_,_,hG,_⟩ := sim_sound_reach (clean_good (initConfig P w)) (clean_rep _) hsim
  obtain ⟨D,hclean⟩ := cleanable (unpack P C) hG
  have hreachClean : Reachable (simP P) C (pack P (clean D)) := by
    simpa using pack_reach P hclean
  have hrecClean := recurrent_reaches hf hC hreachClean
  obtain ⟨E,hE,_,hRep⟩ := sim_sound_reach (clean_good (initConfig P w)) (clean_rep _) (hsim.trans hclean)
  have heq := clean_unique hRep
  rw [heq] at hE
  obtain ⟨Dstable,hstableReach,hstable⟩ := stable_dense hp hn w hE
  have hrecStable := recurrent_reaches hf hrecClean (pack_reach P (sim_complete_reach _ _ hstableReach))
  obtain ⟨t,_,ht⟩ := hrecStable 0
  exact ⟨t,ht ▸ sim_preserve_stable Dstable _ hstable⟩

end Handshake

section BR_Export
open DriveCurated.Batch234.SE994
theorem BR.solution : IOMPPExpressivenessEquivalence := by
  intro Sigma hSigma pred _ h
  obtain ⟨P,hP,hcomp⟩ := h
  refine ⟨Handshake.simP P,hP,Handshake.sim_isIO P,?_⟩
  exact Handshake.sim_computes P _ hcomp
end BR_Export
