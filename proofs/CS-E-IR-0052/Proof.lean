import Boundless.Problems.Curated.TightAsymptoticMaximumNumberOfMaximal2String
import Mathlib.Tactic



namespace DriveCurated.Batch273.DB1111
namespace Proof
abbrev Word := List Nat
def sym (s : Word) (i : Nat) : Nat := s[i]?.getD 0

def Match (s t : Word) (i j len : Nat) : Prop :=
  ∀ k<len, sym s (i+k)=sym t (j+k)

def Per (s : Word) (i len d : Nat) : Prop :=
  ∀ k, k+d<len → sym s (i+k)=sym s (i+k+d)

def MinPer (s : Word) (i len d : Nat) : Prop :=
  0<d ∧ Per s i len d ∧ ∀ e, 0<e → e<d → ¬ Per s i len e

def Start (s t : Word) (i p : Nat) : Prop :=
  isTwoStrTR s t i p=true ∧ (i=0 ∨ isTwoStrTR s t (i-1) p=false)

theorem sym_subStr (s : Word) (i l k : Nat) (hk : k<l) :
    sym (subStr s i l) k = sym s (i+k) := by
  simp [sym,subStr,List.getElem?_take,hk,List.getElem?_drop]

theorem sym_eq_getElem {s : Word} {i : Nat} (h : i<s.length) : sym s i=s[i] := by
  simp [sym,List.getElem?_eq_getElem h]

theorem subStr_length {s : Word} {i l : Nat} (h : i+l≤s.length) :
    (subStr s i l).length=l := by
  simp [subStr,List.length_take,List.length_drop]
  omega

theorem match_iff_substr {s t : Word} {i j l : Nat} (hi : i+l≤s.length)
    (hj : j+l≤t.length) :
    Match s t i j l ↔ subStr s i l=subStr t j l := by
  constructor
  · intro h
    have hs := subStr_length hi
    have ht := subStr_length hj
    apply List.ext_getElem (hs.trans ht.symm)
    intro k hk hk'
    rw [← sym_eq_getElem hk,← sym_eq_getElem hk',
      sym_subStr _ _ _ _ (by omega),sym_subStr _ _ _ _ (by omega)]
    exact h k (by omega)
  · intro h k hk
    rw [← sym_subStr s i l k hk,← sym_subStr t j l k hk,h]

theorem tr_iff {s t : Word} {i p : Nat} :
    isTwoStrTR s t i p=true ↔
      0<p ∧ i+2*p≤s.length ∧ s.length=t.length ∧ Match s t i (i+p) p := by
  simp only [isTwoStrTR,decide_eq_true_eq]
  constructor
  · rintro ⟨hp,hi,hl,he⟩
    exact ⟨hp,hi,hl,(match_iff_substr (by omega) (by omega)).mpr he⟩
  · rintro ⟨hp,hi,hl,hm⟩
    exact ⟨hp,hi,hl,(match_iff_substr (by omega) (by omega)).mp hm⟩

theorem start_data {s t : Word} {i p : Nat} (h : Start s t i p) :
    0<p ∧ i+2*p≤s.length ∧ s.length=t.length ∧ Match s t i (i+p) p ∧
      (i=0 ∨ sym s (i-1)≠sym t (i+p-1)) := by
  obtain ⟨hp,hn,hl,hm⟩ := tr_iff.mp h.1
  refine ⟨hp,hn,hl,hm,?_⟩
  rcases h.2 with h0|hprev
  · exact Or.inl h0
  · by_cases hi : i=0
    · exact Or.inl hi
    · right
      intro he
      have htr : isTwoStrTR s t (i-1) p=true := by
        apply tr_iff.mpr
        refine ⟨hp,by omega,hl,?_⟩
        intro k hk
        cases k with
        | zero => simpa [show i-1+p=i+p-1 by omega] using he
        | succ k =>
          have h1 := hm k (by omega)
          have he1 : i-1+(k+1)=i+k := by omega
          have he2 : i-1+p+(k+1)=i+p+k := by omega
          simpa [he1,he2] using h1
      simp_all

theorem match_sub {s t : Word} {i j len off a : Nat}
    (h : Match s t i j len) (ha : off+a≤len) : Match s t (i+off) (j+off) a := by
  intro k hk
  simpa [Nat.add_assoc] using h (off+k) (by omega)

theorem match_symm {s t : Word} {i j l : Nat} (h : Match s t i j l) :
    Match t s j i l := fun k hk => (h k hk).symm

theorem match_per {s t : Word} {i j l d : Nat} (hm : Match s t i j l)
    (hp : Per s i l d) : Per t j l d := by
  intro k hk
  rw [← hm k (by omega),← show j+(k+d)=j+k+d by omega,
      ← hm (k+d) (by omega)]
  simpa [Nat.add_assoc] using hp k hk

theorem match_minPer {s t : Word} {i j l d : Nat} (hm : Match s t i j l)
    (hp : MinPer s i l d) : MinPer t j l d := by
  refine ⟨hp.1,match_per hm hp.2.1,?_⟩
  intro e he hed h
  exact hp.2.2 e he hed (match_per (match_symm hm) h)

theorem per_sub {s : Word} {i len d off a : Nat}
    (h : Per s i len d) (ha : off+a≤len) : Per s (i+off) a d := by
  intro k hk
  simpa [Nat.add_assoc] using h (off+k) (by omega)

theorem per_reduce {s : Word} {i len d k : Nat} (hd : 0<d)
    (hp : Per s i len d) (hk : k<len) :
    sym s (i+k)=sym s (i+k%d) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hkd : k<d
    · rw [Nat.mod_eq_of_lt hkd]
    · have hsmall : k-d<k := by omega
      have he := hp (k-d) (by omega)
      have he1 : i+(k-d)+d=i+k := by omega
      rw [he1] at he
      have h2 := ih (k-d) hsmall (by omega)
      have hm : (k-d)%d=k%d := by
        have he : (k-d)+d=k := by omega
        rw [← he,Nat.add_mod_right]
        exact Nat.add_sub_cancel _ _ ▸ rfl
      rw [he.symm,h2,hm]

theorem per_eq_same_residue {s : Word} {i len d a b : Nat} (hd : 0<d)
    (hp : Per s i len d) (ha : a<len) (hb : b<len)
    (hm : a%d=b%d) : sym s (i+a)=sym s (i+b) := by
  rw [per_reduce hd hp ha,per_reduce hd hp hb,hm]

-- Two nearby overlapping copies of a common word force its short period.
theorem overlap_period {s t : Word} {i j k len : Nat}
    (h1 : Match s t i j len) (h2 : Match s t i k len) (hj : j<k) :
    Per s i len (k-j) := by
  intro h hh
  have h1' := h1 (h+(k-j)) hh
  have h2' := h2 h (by omega)
  rw [show j+(h+(k-j))=k+h by omega] at h1'
  exact by rw [show i+(h+(k-j))=i+h+(k-j) by omega] at h1'; exact h2'.trans h1'.symm

-- A short period on an aligned block of two full periods implies a short
-- period of the entire original periodic interval (no Fine–Wilf needed).
theorem short_on_two_cycles {s : Word} {i len d e : Nat} (hd : 0<d) (he : 0<e)
    (hed : e<d) (h2d : 2*d≤len) (hp : Per s i len d) (hs : Per s i (2*d) e) :
    Per s i len e := by
  intro h hh
  let r := h%d
  have hr : r<d := Nat.mod_lt _ hd
  have he2 : r+e<2*d := by omega
  have hper := hs r he2
  have h1 := per_reduce hd hp (k:=h) (by omega)
  have h2 := per_reduce hd hp (k:=h+e) hh
  have h3 := per_reduce hd hp (k:=r+e) (by omega)
  have hr1 : h%d=r := rfl
  have hr2 : (h+e)%d=(r+e)%d := by rw [← Nat.mod_add_mod h d]
  rw [Nat.add_assoc i h e,h1,h2,hr2,← h3]
  simpa [r,Nat.add_assoc] using hper

end Proof
end DriveCurated.Batch273.DB1111


namespace DriveCurated.Batch273.DB1111
namespace Proof

structure Run (s : Word) where
  l : Nat
  len : Nat
  d : Nat
  minper : MinPer s l len d
  long : 4*d ≤ len
  bound : l+len ≤ s.length
  leftMax : l = 0 ∨ sym s (l-1) ≠ sym s (l-1+d)
  rightMax : l+len = s.length ∨ sym s (l+len-d) ≠ sym s (l+len)

theorem per_extend_left {s : Word} {l len d : Nat} (hl : 0 < l) (hd : 0 < d)
    (hp : Per s l len d) (he : sym s (l-1) = sym s (l-1+d)) :
    Per s (l-1) (len+1) d := by
  intro k hk
  cases k with
  | zero  => simpa using he
  | succ k  =>
    have h := hp k (by omega)
    have h1 : l-1+(k+1) = l+k := by omega
    simpa [h1] using h

theorem per_extend_right {s : Word} {l len d : Nat} (hd : d ≤ len)
    (hp : Per s l len d) (he : sym s (l+len-d) = sym s (l+len)) :
    Per s l (len+1) d := by
  intro k hk
  by_cases h : k+d < len
  · exact hp k h
  · have h1 : l+k = l+len-d := by omega
    have h2 : l+k+d = l+len := by omega
    rw [h2,h1]; exact he

-- Maximal periodic extension of any long least-periodic prefix.
theorem extend_run {s : Word} {i l d : Nat} (hbound : i+l ≤ s.length)
    (hp : MinPer s i l d) (hlong : 4*d ≤ l) :
    ∃ r : Run s, r.d = d ∧ r.l ≤ i ∧ i+l ≤ r.l+r.len := by
  classical
  let ok (m : Nat) := ∃ a, a ≤ i ∧ i+l ≤ a+m ∧ a+m ≤ s.length ∧ Per s a m d
  have h0 : ok l := ⟨i,le_rfl,le_rfl,hbound,hp.2.1⟩
  let m := Nat.findGreatest ok s.length
  have hm : ok m := Nat.findGreatest_spec (by omega : l ≤ s.length) h0
  have hml : l ≤ m := Nat.le_findGreatest (by omega : l ≤ s.length) h0
  obtain ⟨a,ha,ham,hbound',hper⟩ := hm
  have hmin : MinPer s a m d := by
    refine ⟨hp.1,hper,?_⟩
    intro e he hed h
    have hsub := per_sub (off:=i-a) (a:=l) h (by omega)
    have hshift : a+(i-a) = i := by omega
    rw [hshift] at hsub
    exact hp.2.2 e he hed hsub
  have hlong' : 4*d ≤ m := by omega
  have hleft : a = 0 ∨ sym s (a-1) ≠ sym s (a-1+d) := by
    by_cases h : a = 0
    · exact Or.inl h
    · right
      intro he
      have hh : ok (m+1) := ⟨a-1,by omega,by omega,by omega,
        per_extend_left (by omega) hp.1 hper he⟩
      have hgt : m+1 ≤ Nat.findGreatest ok s.length :=
        Nat.le_findGreatest (by omega) hh
      change m+1 ≤ m at hgt
      omega
  have hright : a+m = s.length ∨ sym s (a+m-d) ≠ sym s (a+m) := by
    by_cases h : a+m = s.length
    · exact Or.inl h
    · right
      intro he
      have hh : ok (m+1) := ⟨a,ha,by omega,by omega,
        per_extend_right (by omega) hper he⟩
      have hgt : m+1 ≤ Nat.findGreatest ok s.length :=
        Nat.le_findGreatest (by omega) hh
      change m+1 ≤ m at hgt
      omega
  exact ⟨⟨a,m,d,hmin,hlong',hbound',hleft,hright⟩,rfl,ha,ham⟩

theorem Run.eq_of_fields {s : Word} {r r' : Run s}
    (hl : r.l = r'.l) (hm : r.len = r'.len) (hd : r.d = r'.d) : r = r' := by
  cases r
  cases r'
  simp_all

-- Two maximal d-periodic intervals overlapping at least d positions coincide.
theorem Run.eq_of_overlap {s : Word} {r r' : Run s}
    (hd : r.d = r'.d) (h1 : r.l+r.d ≤ r'.l+r'.len)
    (h2 : r'.l+r.d ≤ r.l+r.len) : r = r' := by
  have hl : r.l = r'.l := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hleft := r'.leftMax
      have hper := r.minper.2.1 (r'.l-1-r.l) (by omega)
      have h1' : r.l+(r'.l-1-r.l) = r'.l-1 := by omega
      rw [h1',hd] at hper
      exact hleft.elim (by omega) (fun h  => h hper)
    · have hleft := r.leftMax
      have hper := r'.minper.2.1 (r.l-1-r'.l) (by omega)
      have h1' : r'.l+(r.l-1-r'.l) = r.l-1 := by omega
      rw [h1',← hd] at hper
      exact hleft.elim (by omega) (fun h  => h hper)
  have hlen : r.len = r'.len := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hright := r.rightMax
      have hb := r'.bound
      have hper := r'.minper.2.1 (r.len-r.d) (by omega)
      have h1' : r'.l+(r.len-r.d) = r.l+r.len-r.d := by
        have := r.long
        omega
      have h2' : r'.l+(r.len-r.d)+r'.d = r.l+r.len := by
        have := r.long
        omega
      rw [h1',show r.l+r.len-r.d+r'.d = r.l+r.len by have := r.long; omega] at hper
      exact hright.elim (by omega) (fun h  => h hper)
    · have hright := r'.rightMax
      have hb := r.bound
      have hper := r.minper.2.1 (r'.len-r'.d) (by omega)
      have h1' : r.l+(r'.len-r'.d) = r'.l+r'.len-r'.d := by
        have := r'.long
        omega
      rw [h1',show r'.l+r'.len-r'.d+r.d = r'.l+r'.len by have := r'.long; omega] at hper
      exact hright.elim (by omega) (fun h  => h hper)
  exact r.eq_of_fields hl hlen hd

-- A positive period of a long prefix can be chosen least without loss.
theorem least_period {s : Word} {i len e : Nat} (he:0 < e)
    (h : Per s i len e) :
    ∃ d, d ≤ e ∧ MinPer s i len d := by
  classical
  let P (d : Nat) := 0 < d ∧ Per s i len d
  have hex : ∃ d, P d := ⟨e,he,h⟩
  let d := Nat.find hex
  have hp := Nat.find_spec hex
  have hle := Nat.find_min' hex (show P e from ⟨he,h⟩)
  refine ⟨d,hle,hp.1,hp.2,?_⟩
  intro a ha had hper
  have hmin : d ≤ a := Nat.find_min' hex (show P a from ⟨ha,hper⟩)
  omega

def PeriodicStart (s : Word) (i p : Nat) : Prop :=
  ∃ l d, l ≤ p ∧ p ≤ 2*l ∧ 4*d ≤ l ∧ MinPer s i l d

theorem periodic_of_period {s : Word} {i p l e : Nat}
    (hl : l ≤ p) (hhalf : p ≤ 2*l) (he : 0 < e) (hfour : 4*e ≤ l) (hp : Per s i l e) :
    PeriodicStart s i p := by
  obtain ⟨d,hd,hmin⟩ := least_period he hp
  exact ⟨l,d,hl,hhalf,by omega,hmin⟩

-- A periodic start is generated by a run starting at the first character of
-- at least one arm. Left-maximality forces this boundary condition.
theorem periodic_charge_exists {s t : Word} {i p : Nat} (h : Start s t i p)
    (hP : PeriodicStart s i p) :
    (∃ r : Run s, r.l = i ∧ p ≤ 2*r.len ∧
       Match s t i (i+p) (2*r.d)) ∨
    (∃ r : Run t, r.l = i+p ∧ p ≤ 2*r.len ∧
       Match t s (i+p) i (2*r.d)) := by
  obtain ⟨hp,hn,hl,hm,hleft⟩ := start_data h
  obtain ⟨l,d,hlp,hhalf,h4,hmin⟩ := hP
  have hM : Match s t i (i+p) l := by
    intro k hk
    exact hm k (by omega)
  obtain ⟨r,hrd,hrl,hre⟩ := extend_run (by omega : i+l ≤ s.length) hmin h4
  obtain ⟨r',hrd',hrl',hre'⟩ := extend_run (by omega : i+p+l ≤ t.length)
    (match_minPer hM hmin) h4
  have hlen1 : l ≤ r.len := by omega
  have hlen2 : l ≤ r'.len := by omega
  by_cases h1 : r.l = i
  · left
    refine ⟨r,h1,by omega,?_⟩
    intro k hk
    exact hM k (by omega)
  · by_cases h2 : r'.l = i+p
    · right
      refine ⟨r',h2,by omega,?_⟩
      intro k hk
      exact (hM k (by omega)).symm
    · exfalso
      have hpos : 0 < i := by omega
      have he1 := r.minper.2.1 (i-1-r.l) (by omega)
      have he2 := r'.minper.2.1 (i+p-1-r'.l) (by omega)
      rw [show r.l+(i-1-r.l) = i-1 by omega,hrd] at he1
      rw [show r'.l+(i+p-1-r'.l) = i+p-1 by omega,hrd'] at he2
      have he3 := hM (d-1) (by have := hmin.1; omega)
      rw [show i+(d-1) = i-1+d by have := hmin.1; omega,
          show i+p+(d-1) = i+p-1+d by have := hmin.1; omega] at he3
      exact hleft.elim (by omega) (fun h  => h (he1.trans (he3.trans he2.symm)))

end Proof
end DriveCurated.Batch273.DB1111


namespace DriveCurated.Batch273.DB1111
namespace Proof

def SLt (o : Bool) (a b : Nat) : Prop := if o then a < b else b < a

theorem slt_ne {o : Bool} {a b : Nat} (h : SLt o a b) : a≠b := by
  cases o <;> simp [SLt] at h ⊢ <;> omega

theorem slt_trans {o : Bool} {a b c : Nat} (h : SLt o a b) (h' : SLt o b c) :
    SLt o a c := by cases o <;> simp [SLt] at * <;> omega

theorem slt_total {o : Bool} {a b : Nat} (hne : a≠b) : SLt o a b ∨ SLt o b a := by
  cases o <;> simp [SLt] <;> omega

-- Lexicographic order under either alphabet order, with a proper prefix smaller.
def WLess (o : Bool) (a b : Word) : Prop :=
  (∃ i, i<a.length ∧ i<b.length ∧ (∀ j < i,sym a j=sym b j) ∧ SLt o (sym a i) (sym b i)) ∨
  (a.length<b.length ∧ ∀ j<a.length,sym a j=sym b j)

theorem wless_irrefl (o : Bool) (a : Word) : ¬ WLess o a a := by
  rintro (⟨i,_,_,_,h⟩|⟨h,_⟩)
  · exact slt_ne h rfl
  · omega

theorem wless_trans {o : Bool} {a b c : Word} (h : WLess o a b) (h' : WLess o b c) :
    WLess o a c := by
  rcases h with ⟨i,hia,hib,he,hlt⟩ | ⟨hlab,hab⟩
  · rcases h' with ⟨j,hjb,hjc,he',hlt'⟩ | ⟨hlbc,hbc⟩
    · by_cases hij : i < j
      · exact Or.inl ⟨i,hia,by omega,fun k hk => (he k hk).trans (he' k (by omega)),
          by rw [← he' i hij]; exact hlt⟩
      · by_cases hji : j < i
        · exact Or.inl ⟨j,by omega,hjc,fun k hk => (he k (by omega)).trans (he' k hk),
            by rw [he j hji]; exact hlt'⟩
        · have h : i=j := by omega
          subst j
          exact Or.inl ⟨i,hia,hjc,fun k hk => (he k hk).trans (he' k hk),slt_trans hlt hlt'⟩
    · exact Or.inl ⟨i,hia,by omega,fun k hk => (he k hk).trans (hbc k (by omega)),
        by rw [← hbc i hib]; exact hlt⟩
  · rcases h' with ⟨j,hjb,hjc,he',hlt'⟩ | ⟨hlbc,hbc⟩
    · by_cases hja : j<a.length
      · exact Or.inl ⟨j,hja,hjc,fun k hk => (hab k (by omega)).trans (he' k hk),
          by rw [hab j hja]; exact hlt'⟩
      · exact Or.inr ⟨by omega,fun k hk => (hab k hk).trans (he' k (by omega))⟩
    · exact Or.inr ⟨by omega,fun k hk => (hab k hk).trans (hbc k (by omega))⟩

theorem wless_asymm {o : Bool} {a b : Word} (h : WLess o a b) :
    ¬ WLess o b a := fun hb => wless_irrefl o a (wless_trans h hb)

theorem wless_trichotomy (o : Bool) (a b : Word) :
    a=b ∨ WLess o a b ∨ WLess o b a := by
  classical
  by_cases h : ∃ i, i<a.length ∧ i<b.length ∧ sym a i≠sym b i
  · let i := Nat.find h
    obtain ⟨hia,hib,hne⟩ := Nat.find_spec h
    have he (j : Nat) (hj : j < i) : sym a j=sym b j := by
      by_contra hneq
      have hmin : i ≤ j := Nat.find_min' h ⟨by omega,by omega,hneq⟩
      omega
    rcases slt_total (o:=o) hne with hlt|hlt
    · exact Or.inr (Or.inl (Or.inl ⟨i,hia,hib,he,hlt⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨i,hib,hia,fun j hj => (he j hj).symm,hlt⟩))
  · have he (i : Nat) (ha : i<a.length) (hb : i<b.length) : sym a i=sym b i := by
      by_contra hn
      exact h ⟨i,ha,hb,hn⟩
    rcases lt_trichotomy a.length b.length with hl|hl|hl
    · exact Or.inr (Or.inl (Or.inr ⟨hl,fun j hj => he j hj (by omega)⟩))
    · left
      apply List.ext_getElem hl
      intro j ha hb
      rw [← sym_eq_getElem ha,← sym_eq_getElem hb]
      exact he j ha hb
    · exact Or.inr (Or.inr (Or.inr ⟨hl,fun j hj => (he j (by omega) hj).symm⟩))

theorem min_word (o : Bool) (xs : List Word) (h : xs≠[]) :
    ∃ a∈xs, ∀ b∈xs, a=b ∨ WLess o a b := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases hxs : xs=[]
    · subst xs
      exact ⟨a,by simp,fun b hb => Or.inl ((show b=a from by simpa using hb).symm)⟩
    · obtain ⟨b,hb,hmin⟩ := ih hxs
      rcases wless_trichotomy o a b with he|hl|hl
      · subst b
        refine ⟨a,by simp,?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact Or.inl rfl
        · exact hmin w hw
      · refine ⟨a,by simp,?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact Or.inl rfl
        · rcases hmin w hw with rfl|h
          · exact Or.inr hl
          · exact Or.inr (wless_trans hl h)
      · refine ⟨b,by simp [hb],?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact Or.inr hl
        · exact hmin w hw

theorem sym_drop (s : Word) (i k : Nat) : sym (s.drop i) k=sym s (i+k) := by
  simp [sym,List.getElem?_drop]

-- If equal-length prefixes have a strict mismatch, the full suffixes inherit it.
theorem prefix_order_lifts {o : Bool} {s : Word} {i j d : Nat}
    (hi : i+d≤s.length) (hj : j+d≤s.length)
    (h : WLess o (subStr s i d) (subStr s j d)) :
    WLess o (s.drop i) (s.drop j) := by
  have hlen1 := subStr_length hi
  have hlen2 := subStr_length hj
  rcases h with ⟨k,h1,h2,he,hlt⟩|⟨h,_⟩
  · have hk : k < d := by omega
    left
    refine ⟨k,by simp; omega,by simp; omega,?_ ,?_⟩
    · intro a ha
      have he' := he a ha
      rw [sym_subStr _ _ _ _ (by omega),sym_subStr _ _ _ _ (by omega)] at he'
      simpa [sym_drop] using he'
    · rw [sym_subStr _ _ _ _ hk,sym_subStr _ _ _ _ hk] at hlt
      simpa [sym_drop] using hlt
  · omega

end Proof
end DriveCurated.Batch273.DB1111


namespace DriveCurated.Batch273.DB1111
namespace Proof

def Run.root {s : Word} (r : Run s) (u : Nat) := subStr s (r.l+u) r.d

theorem Run.root_eq_period {s : Word} (r : Run s) {u v : Nat}
    (huv : u < v) (hv : v < r.d) (h : r.root u=r.root v) :
    Per s r.l r.len (v-u) := by
  have hd := r.minper.1
  have hlong := r.long
  have hb := r.bound
  have hmat : Match s s (r.l+u) (r.l+v) r.d :=
    (match_iff_substr (by omega) (by omega)).mpr h
  intro k hk
  let z := k%r.d
  have hz : z < r.d := Nat.mod_lt _ hd
  have hu : u < r.d := by omega
  let off := if u≤z then z-u else z+r.d-u
  have hoff : off < r.d := by unfold off; split <;> omega
  have heq : (u+off)%r.d=z := by
    unfold off
    split
    · rw [show u+(z-u)=z by omega,Nat.mod_eq_of_lt hz]
    · rw [show u+(z+r.d-u)=z+r.d by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hz]
  have hmod1 : k%r.d=(u+off)%r.d := heq.symm
  have hmod2 : (k+(v-u))%r.d=(v+off)%r.d := by
    have hmod : k ≡ (u+off) [MOD r.d] := hmod1
    have H := hmod.add_right (v-u)
    rwa [show u+off+(v-u)=v+off by omega] at H
  have ha := per_eq_same_residue hd r.minper.2.1 (a:=k) (b:=u+off) (by omega) (by omega) hmod1
  have hb' := per_eq_same_residue hd r.minper.2.1 (a:=k+(v-u)) (b:=v+off)
    hk (by omega) hmod2
  have hc := hmat off hoff
  simpa [Nat.add_assoc] using ha.trans ((by simpa [Nat.add_assoc] using hc : sym s (r.l+(u+off))=sym s (r.l+(v+off))).trans hb'.symm)

theorem Run.root_injective {s : Word} (r : Run s) {u v : Nat}
    (hu : u < r.d) (hv : v < r.d) (h : r.root u=r.root v) : u=v := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact r.minper.2.2 (v-u) (by omega) (by omega) (r.root_eq_period hlt hv h)
  · exact r.minper.2.2 (u-v) (by omega) (by omega) (r.root_eq_period hlt hu h.symm)

def Run.order {s : Word} (r : Run s) : Bool :=
  if r.l+r.len<s.length then decide (sym s (r.l+r.len)<sym s (r.l+r.len-r.d)) else true

theorem Run.order_boundary {s : Word} (r : Run s) (h : r.l+r.len<s.length) :
    SLt r.order (sym s (r.l+r.len)) (sym s (r.l+r.len-r.d)) := by
  have hne : sym s (r.l+r.len)≠sym s (r.l+r.len-r.d) :=
    fun he => r.rightMax.elim (by omega) (fun h => h he.symm)
  unfold Run.order SLt
  simp only [h,ite_true,decide_eq_true_eq]
  split <;> omega

theorem Run.exists_root_min {s : Word} (r : Run s) :
    ∃ u, u < r.d ∧ ∀ v, v < r.d → u≠v → WLess r.order (r.root u) (r.root v) := by
  let xs := (List.range r.d).map r.root
  have hd := r.minper.1
  have hne : xs≠[] := by
    have hm : r.root 0∈xs := List.mem_map.mpr ⟨0,List.mem_range.mpr hd,rfl⟩
    intro he
    rw [he] at hm
    simp at hm
  obtain ⟨a,ha,hmin⟩ := min_word r.order xs hne
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  have hu' := List.mem_range.mp hu
  refine ⟨u,hu',?_⟩
  intro v hv hne
  have hm : r.root v∈xs := List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩
  rcases hmin (r.root v) hm with h|h
  · exact False.elim (hne (r.root_injective hu' hv h))
  · exact h

noncomputable def Run.offset {s : Word} (r : Run s) : Nat :=
  Classical.choose r.exists_root_min

theorem Run.offset_lt {s : Word} (r : Run s) : r.offset<r.d :=
  (Classical.choose_spec r.exists_root_min).1

theorem Run.root_min {s : Word} (r : Run s) {v : Nat} (hv : v < r.d)
    (hne : r.offset≠v) :
    WLess r.order (r.root r.offset) (r.root v) :=
  (Classical.choose_spec r.exists_root_min).2 v hv hne

theorem Run.block_same_residue {s : Word} (r : Run s) {a b : Nat}
    (ha : a+r.d≤r.len) (hb : b+r.d≤r.len) (hmod : a%r.d=b%r.d) :
    subStr s (r.l+a) r.d=subStr s (r.l+b) r.d := by
  have hd := r.minper.1
  have hbound := r.bound
  apply (match_iff_substr (by omega) (by omega)).mp
  intro k hk
  have hm := (show a ≡ b [MOD r.d] from hmod).add_right k
  simpa [Nat.add_assoc] using
    per_eq_same_residue hd r.minper.2.1 (a:=a+k) (b:=b+k) (by omega) (by omega) hm

-- Roots of minimal alphabet order in the periodic window are strictly smaller
-- suffixes than every position up to (but not including) one period ahead.
theorem Run.no_smaller_before {s : Word} (r : Run s) {a q : Nat}
    (ha : a+2*r.d≤r.len) (hmod : a%r.d=r.offset)
    (hq : 0 < q) (hqd : q < r.d) :
    WLess r.order (s.drop (r.l+a)) (s.drop (r.l+a+q)) := by
  have hd := r.minper.1
  have ho := r.offset_lt
  let v := (a+q)%r.d
  have hv : v < r.d := Nat.mod_lt _ hd
  have hneq : r.offset≠v := by
    intro h
    have he : (a+q)%r.d=a%r.d := by rw [hmod,h]
    have hm : (a+q) ≡ a [MOD r.d] := he
    have hh := Nat.ModEq.sub (by omega : a≤a+q) (Nat.le_refl a) hm (Nat.ModEq.refl a)
    have h' : q%r.d=0 := by simpa [Nat.ModEq] using hh
    rw [Nat.mod_eq_of_lt hqd] at h'
    omega
  have hroot := r.root_min hv hneq
  have hleft := r.block_same_residue (a:=a) (b:=r.offset) (by omega) (by have := r.long; omega)
    (by rw [hmod,Nat.mod_eq_of_lt ho])
  have hright := r.block_same_residue (a:=a+q) (b:=v) (by omega) (by have := r.long; omega)
    (by rw [Nat.mod_eq_of_lt hv])
  have hbound := r.bound
  apply prefix_order_lifts (d:=r.d) (by omega) (by omega)
  rw [hleft,show r.l+a+q=r.l+(a+q) by omega,hright]
  exact hroot

-- The suffix at precisely one period ahead is smaller, due to the chosen
-- comparison direction at the right maximal boundary.
theorem Run.smaller_at_period {s : Word} (r : Run s) {a : Nat} (ha : a+2*r.d≤r.len) :
    WLess r.order (s.drop (r.l+a+r.d)) (s.drop (r.l+a)) := by
  have hd := r.minper.1
  have hbound := r.bound
  by_cases h : r.l+r.len=s.length
  · right
    refine ⟨by simp; omega,?_⟩
    intro k hk
    simp only [List.length_drop] at hk
    rw [sym_drop,sym_drop]
    have hper := r.minper.2.1 (a+k) (by omega)
    simpa [Nat.add_assoc,Nat.add_comm r.d k] using hper.symm
  · left
    let k := r.len-a-r.d
    have hlt : r.l+r.len<s.length := by omega
    refine ⟨k,by simp [k]; omega,by simp [k]; omega,?_,?_⟩
    · intro j hj
      rw [sym_drop,sym_drop]
      have hper := r.minper.2.1 (a+j) (by omega)
      simpa [Nat.add_assoc,Nat.add_comm r.d j] using hper.symm
    · rw [sym_drop,sym_drop,show r.l+a+r.d+k=r.l+r.len by dsimp [k]; omega,
        show r.l+a+k=r.l+r.len-r.d by dsimp [k]; omega]
      exact r.order_boundary hlt

-- A certified point is any root position with two entire periods remaining.
def Run.Certified {s : Word} (r : Run s) (t : Nat) : Prop :=
  r.l≤t ∧ t+2*r.d≤r.l+r.len ∧ (t-r.l)%r.d=r.offset

theorem Run.cert_smaller_period {s : Word} (r : Run s) {t : Nat} (h : r.Certified t) :
    WLess r.order (s.drop (t+r.d)) (s.drop t) := by
  have h' := r.smaller_at_period (a:=t-r.l) (by have := h.1; have := h.2.1; omega)
  rwa [show r.l+(t-r.l)=t by have := h.1; omega] at h'

theorem Run.cert_no_smaller {s : Word} (r : Run s) {t q : Nat} (h : r.Certified t)
    (hq : 0 < q) (hqd : q < r.d) :
    ¬ WLess r.order (s.drop (t+q)) (s.drop t) := by
  have h' := r.no_smaller_before (a:=t-r.l)
    (by have := h.1; have := h.2.1; omega) h.2.2 hq hqd
  rw [show r.l+(t-r.l)=t by have := h.1; omega] at h'
  exact wless_asymm h'

theorem Run.cert_unique {s : Word} {r r' : Run s} {t : Nat} (h : r.Certified t)
    (h' : r'.Certified t) (ho : r.order=r'.order) :
    r=r' := by
  have hd : r.d=r'.d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have hs := r.cert_smaller_period h
      rw [ho] at hs
      exact r'.cert_no_smaller h' r.minper.1 hlt hs
    · have hs := r'.cert_smaller_period h'
      rw [← ho] at hs
      exact r.cert_no_smaller h r'.minper.1 hlt hs
  obtain ⟨ha,hb,_⟩ := h
  obtain ⟨ha',hb',_⟩ := h'
  exact r.eq_of_overlap hd (by omega) (by omega)

end Proof
end DriveCurated.Batch273.DB1111


namespace DriveCurated.Batch273.DB1111
namespace Proof

noncomputable def Run.anchor {s : Word} (r : Run s) (p : Nat) :=
  r.l+r.offset+(p/r.d/6)*r.d

theorem Run.anchor_cert {s : Word} (r : Run s) {p : Nat} (hp : p≤2*r.len) :
    r.Certified (r.anchor p) := by
  let q := r.len/r.d
  have hd := r.minper.1
  have hlong := r.long
  have hq : 4≤q := (Nat.le_div_iff_mul_le hd).mpr hlong
  have hdiv := Nat.div_add_mod r.len r.d
  have hlt := Nat.mod_lt r.len hd
  have h1 : r.len < (q+1)*r.d := by
    rw [Nat.add_mul,Nat.one_mul]
    change r.d*q+r.len%r.d=r.len at hdiv
    rw [Nat.mul_comm r.d q] at hdiv
    omega
  have h2 : p < (2*(q+1))*r.d := by
    rw [Nat.mul_assoc]
    omega
  have h3 : p/r.d < 2*(q+1) := (Nat.div_lt_iff_lt_mul hd).mpr h2
  have h4 : p/r.d < 6*(q-2) := by omega
  have h5 : p/r.d/6<q-2 := (Nat.div_lt_iff_lt_mul (by decide : 0<6)).mpr (by omega)
  have h6 : p/r.d/6+3≤q := by omega
  have hprod := Nat.mul_le_mul_right r.d h6
  have hprod2 := Nat.div_mul_le_self r.len r.d
  change q*r.d≤r.len at hprod2
  rw [Nat.add_mul] at hprod
  have ho := r.offset_lt
  refine ⟨by unfold Run.anchor; omega,?_,?_⟩
  · unfold Run.anchor
    omega
  · unfold Run.anchor
    rw [show r.l+r.offset+(p/r.d/6)*r.d-r.l=r.offset+(p/r.d/6)*r.d by omega,
      Nat.mul_comm (p/r.d/6) r.d,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ho]

theorem Run.anchor_bound {s : Word} (r : Run s) {p : Nat} (hp : p≤2*r.len) :
    r.anchor p<s.length := by
  have hc := r.anchor_cert hp
  have hd := r.minper.1
  have hb := r.bound
  have h := hc.2.1
  omega

theorem Run.anchor_div_eq {s : Word} (r : Run s) {p q : Nat}
    (h : r.anchor p=r.anchor q) : p/r.d/6=q/r.d/6 := by
  unfold Run.anchor at h
  have hmul : (p/r.d/6)*r.d=(q/r.d/6)*r.d := by omega
  exact Nat.mul_right_cancel r.minper.1 hmul

theorem Run.close_copies_eq {s t : Word} (r : Run s) {j k : Nat}
    (h1 : Match s t r.l j (2*r.d)) (h2 : Match s t r.l k (2*r.d))
    (hj : j<k+r.d) (hk : k<j+r.d) : j=k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · have hper := overlap_period h1 h2 h
    exact r.minper.2.2 (k-j) (by omega) (by omega)
      (short_on_two_cycles r.minper.1 (by omega) (by omega) (by have := r.long; omega) r.minper.2.1 hper)
  · have hper := overlap_period h2 h1 h
    exact r.minper.2.2 (j-k) (by omega) (by omega)
      (short_on_two_cycles r.minper.1 (by omega) (by omega) (by have := r.long; omega) r.minper.2.1 hper)

theorem div_eq_close {p q d : Nat} (hd : 0<d) (h : p/d=q/d) :
    p<q+d ∧ q<p+d := by
  have hp := Nat.div_add_mod p d
  have hq := Nat.div_add_mod q d
  have h1 := Nat.mod_lt p hd
  have h2 := Nat.mod_lt q hd
  rw [h] at hp
  omega

structure SideData (s t : Word) (i j p : Nat) where
  r : Run s
  start_eq : r.l=i
  bound_p : p≤2*r.len
  copy : Match s t i j (2*r.d)

abbrev Charge (s t : Word) (i p : Nat) :=
  Sum (SideData s t i (i+p) p) (SideData t s (i+p) i p)

theorem charge_exists {s t : Word} {i p : Nat} (h : Start s t i p)
    (hp : PeriodicStart s i p) : Nonempty (Charge s t i p) := by
  rcases periodic_charge_exists h hp with ⟨r,hl,hp,hm⟩|⟨r,hl,hp,hm⟩
  · exact ⟨Sum.inl ⟨r,hl,hp,hm⟩⟩
  · exact ⟨Sum.inr ⟨r,hl,hp,hm⟩⟩

noncomputable def SideData.code {s t : Word} {i j p : Nat} (a : SideData s t i j p) :
    Bool × Nat × Nat := (a.r.order,a.r.anchor p,(p/a.r.d)%6)

theorem SideData.code_eq {s t : Word} {i j p i' j' q : Nat}
    (a : SideData s t i j p) (b : SideData s t i' j' q) (h : a.code=b.code) :
    a.r=b.r ∧ p/a.r.d=q/a.r.d := by
  have ho : a.r.order=b.r.order := congrArg Prod.fst h
  have ht : a.r.anchor p=b.r.anchor q := congrArg (fun x => x.2.1) h
  have hm : (p/a.r.d)%6=(q/b.r.d)%6 := congrArg (fun x => x.2.2) h
  have hca := a.r.anchor_cert a.bound_p
  have hcb := b.r.anchor_cert b.bound_p
  rw [← ht] at hcb
  have hr := Run.cert_unique hca hcb ho
  have ht' : a.r.anchor p=a.r.anchor q := by simpa [← hr] using ht
  have hd := a.r.anchor_div_eq ht'
  have hj1 := Nat.div_add_mod (p/a.r.d) 6
  have hj2 := Nat.div_add_mod (q/a.r.d) 6
  rw [← hr] at hm
  exact ⟨hr,by omega⟩

theorem SideData.forward_eq {s t : Word} {i p i' q : Nat}
    (a : SideData s t i (i+p) p) (b : SideData s t i' (i'+q) q)
    (he : a.code=b.code) : (i,p)=(i',q) := by
  obtain ⟨hr,hd⟩ := a.code_eq b he
  have hi : i=i' := a.start_eq.symm.trans (hr ▸ b.start_eq)
  subst i'
  have hm1 : Match s t a.r.l (i+p) (2*a.r.d) := by rw [a.start_eq]; exact a.copy
  have hm2 : Match s t a.r.l (i+q) (2*a.r.d) := by rw [hr,b.start_eq]; exact b.copy
  obtain ⟨h1,h2⟩ := div_eq_close a.r.minper.1 hd
  have he' := a.r.close_copies_eq hm1 hm2 (by omega) (by omega)
  have hpq : p=q := by omega
  rw [hpq]

theorem SideData.backward_eq {s t : Word} {i p i' q : Nat}
    (a : SideData t s (i+p) i p) (b : SideData t s (i'+q) i' q)
    (he : a.code=b.code) : (i,p)=(i',q) := by
  obtain ⟨hr,hd⟩ := a.code_eq b he
  have hi : i+p=i'+q := a.start_eq.symm.trans (hr ▸ b.start_eq)
  have hm1 : Match t s a.r.l i (2*a.r.d) := by rw [a.start_eq]; exact a.copy
  have hm2 : Match t s a.r.l i' (2*a.r.d) := by rw [hr,b.start_eq]; exact b.copy
  obtain ⟨h1,h2⟩ := div_eq_close a.r.minper.1 hd
  have he' := a.r.close_copies_eq hm1 hm2 (by omega) (by omega)
  have hpq : p=q := by omega
  simp [he',hpq]

noncomputable def chargeCode {s t : Word} {i p : Nat} (a : Charge s t i p) : Bool × Bool × Nat × Nat :=
  match a with
  | .inl a => (false,a.code)
  | .inr a => (true,a.code)

theorem chargeCode_inj {s t : Word} {i p i' q : Nat}
    (a : Charge s t i p) (b : Charge s t i' q)
    (h : chargeCode a=chargeCode b) : (i,p)=(i',q) := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact a.forward_eq b (congrArg Prod.snd h)
    | inr b => simp [chargeCode] at h
  | inr a =>
    cases b with
    | inl b => simp [chargeCode] at h
    | inr b => exact a.backward_eq b (congrArg Prod.snd h)

theorem chargeCode_bound {s t : Word} {i p n : Nat} (hs : s.length=n) (ht : t.length=n)
    (a : Charge s t i p) : (chargeCode a).2.2.1<n ∧ (chargeCode a).2.2.2<6 := by
  cases a with
  | inl a =>
    have hb := a.r.anchor_bound a.bound_p
    exact ⟨by simpa [chargeCode,SideData.code,hs] using hb,Nat.mod_lt _ (by decide)⟩
  | inr a =>
    have hb := a.r.anchor_bound a.bound_p
    exact ⟨by simpa [chargeCode,SideData.code,ht] using hb,Nat.mod_lt _ (by decide)⟩

theorem periodic_count {s t : Word} {n : Nat} (hs : s.length=n) (ht : t.length=n)
    (A : Finset (Nat×Nat))
    (hA : ∀ x∈A, Start s t x.1 x.2 ∧ PeriodicStart s x.1 x.2) :
    A.card≤24*n := by
  classical
  let choose (x : ↥A) : Charge s t x.val.1 x.val.2 :=
    Classical.choice (charge_exists (hA x.val x.property).1 (hA x.val x.property).2)
  let code (x : ↥A) : Bool×Bool×Fin n×Fin 6 :=
    let c:=chargeCode (choose x)
    (c.1,c.2.1,⟨c.2.2.1,(chargeCode_bound hs ht (choose x)).1⟩,
      ⟨c.2.2.2,(chargeCode_bound hs ht (choose x)).2⟩)
  have hinj : Function.Injective code := by
    intro a b he
    have hc := congrArg (fun x : Bool×Bool×Fin n×Fin 6 => (x.1,x.2.1,x.2.2.1.val,x.2.2.2.val)) he
    change chargeCode (choose a)=chargeCode (choose b) at hc
    exact Subtype.ext (chargeCode_inj _ _ hc)
  have h := Fintype.card_le_of_injective code hinj
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

end Proof
end DriveCurated.Batch273.DB1111


namespace DriveCurated.Batch273.DB1111
namespace Proof

-- Each scale uses bins of width b, with periods in [8b,16b).
def exponent (p : Nat) := p.log2-3
def width (p : Nat) := 2^(exponent p)

theorem width_pos (p : Nat) : 0 < width p := by
  unfold width
  positivity

theorem scale_bounds {p : Nat} (hp : 8 ≤ p) : 8*width p ≤ p ∧ p < 16*width p := by
  have hl : 3 ≤ p.log2 := by
    by_contra h
    have h' : p.log2  <  3 := by omega
    have hh := (Nat.log2_lt (by omega : p ≠ 0)).mp h'
    norm_num at hh
    omega
  have hh := (Nat.log2_eq_iff (by omega : p ≠ 0)).mp (rfl : p.log2=p.log2)
  have h1 : p.log2 = exponent p+3 := by unfold exponent; omega
  rw [h1,Nat.pow_add] at hh
  norm_num at hh
  unfold width
  constructor
  · nlinarith [hh.1]
  · have h2 := hh.2
    rw [show exponent p+3+1=exponent p+4 by omega,Nat.pow_add] at h2
    norm_num at h2
    nlinarith

theorem odd_scale_unique {h k a b : Nat} (he : 2^h*(2*a+1)=2^k*(2*b+1)) :
    h=k := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · have hdiff : k=h+(k-h) := by omega
    conv at he => rhs; rw [hdiff,Nat.pow_add,Nat.mul_assoc]
    have he' := Nat.mul_left_cancel (by positivity : 0 < 2^h) he
    have hdiff' : k-h=(k-h-1)+1 := by omega
    rw [hdiff',Nat.pow_succ] at he'
    rw [mul_right_comm] at he'
    omega
  · have hdiff : h=k+(h-k) := by omega
    conv at he => lhs; rw [hdiff,Nat.pow_add,Nat.mul_assoc]
    have he' := Nat.mul_left_cancel (by positivity : 0 < 2^k) he
    have hdiff' : h-k=(h-k-1)+1 := by omega
    rw [hdiff',Nat.pow_succ] at he'
    rw [mul_right_comm] at he'
    omega

-- Two starts in the same bin imply periodicity of one arm, unless identical.
theorem bin_collision_ordered {s t : Word} {i j p q b : Nat}
    (hb : 0 < b) (hp : 8*b ≤ p) (hq : 8*b ≤ q)
    (hi : i ≤ j) (hd : j  <  i+b) (hpq : p  <  q+b) (hqp : q  <  p+b)
    (h1 : Start s t i p) (h2 : Start s t j q)
    (ha : ¬PeriodicStart s j q) :
    (i,p)=(j,q) := by
  obtain ⟨hp0,hn,hl,hm,hleft⟩ := start_data h1
  obtain ⟨hq0,hn',hl',hm',hleft'⟩ := start_data h2
  by_cases he : p=q
  · subst q
    by_cases hij : i=j
    · subst j; rfl
    · have hh := hm (j-1-i) (by omega)
      rw [show i+(j-1-i)=j-1 by omega,show i+p+(j-1-i)=j+p-1 by omega] at hh
      exact False.elim (hleft'.elim (by omega) (fun hn=>hn hh))
  · exfalso
    let l := min (i+p-j) q
    have hlq : l ≤ q := min_le_right _ _
    have hll : l ≤ i+p-j := min_le_left _ _
    have hlow : 7*b ≤ l := by
      apply le_min <;> omega
    have hhalf : q ≤ 2*l := by
      dsimp [l]
      omega
    have hm1 : Match s t j (j+p) l := by
      have hh := match_sub hm (off:=j-i) (a:=l) (by omega)
      rw [show i+(j-i)=j by omega,show i+p+(j-i)=j+p by omega] at hh
      exact hh
    have hm2 : Match s t j (j+q) l := fun k hk => hm' k (by omega)
    rcases lt_or_gt_of_ne he with h|h
    · have hper := overlap_period hm1 hm2 (by omega : j+p  <  j+q)
      rw [show j+q-(j+p)=q-p by omega] at hper
      exact ha (periodic_of_period hlq hhalf (by omega) (by omega) hper)
    · have hper := overlap_period hm2 hm1 (by omega : j+q  <  j+p)
      rw [show j+p-(j+q)=p-q by omega] at hper
      exact ha (periodic_of_period hlq hhalf (by omega) (by omega) hper)

def binCode (i p : Nat) : Nat×Nat :=
  (width p*(2*(i/width p)+1),p/width p)

theorem binCode_inj {s t : Word} {i j p q : Nat}
    (hp : 8 ≤ p) (hq : 8 ≤ q) (h1 : Start s t i p) (h2 : Start s t j q)
    (ha : ¬PeriodicStart s i p) (hb : ¬PeriodicStart s j q)
    (he : binCode i p=binCode j q) :
    (i,p)=(j,q) := by
  have he1 := congrArg Prod.fst he
  have he2 := congrArg Prod.snd he
  change width p*(2*(i/width p)+1)=width q*(2*(j/width q)+1) at he1
  change p/width p=q/width q at he2
  have he3 : exponent p=exponent q := odd_scale_unique he1
  have hw : width p=width q := congrArg (fun x : Nat=>2^x) he3
  rw [← hw] at he1 he2
  have hd := width_pos p
  have he4 := Nat.mul_left_cancel hd he1
  have he5 : i/width p=j/width p := by omega
  obtain ⟨hi,hj⟩ := div_eq_close hd he5
  obtain ⟨hp',hq'⟩ := div_eq_close hd he2
  have hpa := (scale_bounds hp).1
  have hqa := (scale_bounds hq).1
  rw [← hw] at hqa
  by_cases h : i ≤ j
  · exact bin_collision_ordered hd hpa hqa h hj hp' hq' h1 h2 hb
  · exact (bin_collision_ordered hd hqa hpa (by omega) hi hq' hp' h2 h1 ha).symm

theorem binCode_bound {s t : Word} {n i p : Nat} (hs : s.length=n)
    (hp : 8 ≤ p) (h : Start s t i p) :
    (binCode i p).1 < 3*n+1 ∧ (binCode i p).2 < 16 := by
  have hn := (start_data h).2.1
  rw [hs] at hn
  have hd := width_pos p
  obtain ⟨hb,hu⟩ := scale_bounds hp
  have hprod := Nat.div_mul_le_self i (width p)
  have hw : width p ≤ n := by omega
  constructor
  · unfold binCode
    dsimp
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm (width p) 2,Nat.mul_assoc,Nat.mul_comm (width p) (i/width p)]
    omega
  · exact (Nat.div_lt_iff_lt_mul hd).mpr hu

theorem aperiodic_large_count {s t : Word} {n : Nat} (hs : s.length=n)
    (A : Finset (Nat×Nat))
    (hA : ∀ x∈A, Start s t x.1 x.2 ∧ ¬PeriodicStart s x.1 x.2 ∧ 8 ≤ x.2) :
    A.card ≤ (3*n+1)*16 := by
  classical
  let code (x : ↥A) : Fin (3*n+1)×Fin 16 :=
    (⟨(binCode x.val.1 x.val.2).1,(binCode_bound hs (hA x.val x.property).2.2 (hA x.val x.property).1).1⟩,
     ⟨(binCode x.val.1 x.val.2).2,(binCode_bound hs (hA x.val x.property).2.2 (hA x.val x.property).1).2⟩)
  have hinj : Function.Injective code := by
    intro a b he
    have hh := congrArg (fun x : Fin (3*n+1)×Fin 16 => (x.1.val,x.2.val)) he
    change binCode a.val.1 a.val.2=binCode b.val.1 b.val.2 at hh
    exact Subtype.ext (binCode_inj (hA a.val a.property).2.2 (hA b.val b.property).2.2
      (hA a.val a.property).1 (hA b.val b.property).1
      (hA a.val a.property).2.1 (hA b.val b.property).2.1 hh)
  have hh := Fintype.card_le_of_injective code hinj
  simpa using hh

theorem small_count {s t : Word} {n : Nat} (hs : s.length=n)
    (A : Finset (Nat×Nat))
    (hA : ∀ x∈A, Start s t x.1 x.2 ∧ x.2 < 8) :
    A.card ≤ 8*n := by
  let code (x : ↥A) : Fin n×Fin 8 :=
    (⟨x.val.1,by
      have hp := (start_data (hA x.val x.property).1).1
      have hn := (start_data (hA x.val x.property).1).2.1
      omega⟩,⟨x.val.2,(hA x.val x.property).2⟩)
  have hinj : Function.Injective code := by
    intro a b he
    exact Subtype.ext (congrArg (fun x : Fin n×Fin 8 => (x.1.val,x.2.val)) he)
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective code hinj

theorem aperiodic_count {s t : Word} {n : Nat} (hs : s.length=n)
    (A : Finset (Nat×Nat))
    (hA : ∀ x∈A, Start s t x.1 x.2 ∧ ¬PeriodicStart s x.1 x.2) :
    A.card ≤ 56*n+16 := by
  classical
  have h1 := small_count hs (A.filter fun x=> x.2 < 8) (by
    intro x hx
    have h := Finset.mem_filter.mp hx
    exact ⟨(hA x h.1).1,h.2⟩)
  have h2 := aperiodic_large_count hs (A.filter fun x=> ¬x.2 < 8) (by
    intro x hx
    have h := Finset.mem_filter.mp hx
    exact ⟨(hA x h.1).1,(hA x h.1).2,by omega⟩)
  have h3 := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun x=> x.2 < 8)
  omega

theorem all_start_count {s t : Word} {n : Nat} (hs : s.length=n) (ht : t.length=n)
    (A : Finset (Nat×Nat))
    (hA : ∀ x∈A, Start s t x.1 x.2) :
    A.card ≤ 80*n+16 := by
  classical
  have h1 := periodic_count hs ht (A.filter fun x=>PeriodicStart s x.1 x.2) (by
    intro x hx
    have h := Finset.mem_filter.mp hx
    exact ⟨hA x h.1,h.2⟩)
  have h2 := aperiodic_count hs (A.filter fun x=>¬PeriodicStart s x.1 x.2) (by
    intro x hx
    have h := Finset.mem_filter.mp hx
    exact ⟨hA x h.1,h.2⟩)
  have h3 := Finset.card_filter_add_card_filter_not (s:=A) (p:=fun x=>PeriodicStart s x.1 x.2)
  omega

end Proof
end DriveCurated.Batch273.DB1111


namespace DriveCurated.Batch273.DB1111
namespace Proof

theorem maximal_data {s t : Word} {i j p : Nat}
    (h : isMaximalTwoStrRun s t i j p=true) :
    Start s t i p ∧ isTwoStrTR s t (j+1) p=false ∧
      ∀ k, i ≤ k → k ≤ j → isTwoStrTR s t k p=true := by
  simp only [isMaximalTwoStrRun,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨hr,hl⟩,hright⟩ := h
  simp only [isTwoStrRun,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hr
  obtain ⟨⟨hij,hp⟩,hall⟩ := hr
  have htr : ∀ k, i ≤ k → k ≤ j → isTwoStrTR s t k p=true := by
    intro k hki hkj
    have h := hall (k-i) (List.mem_range.mpr (by omega))
    simpa [show i+(k-i)=k by omega] using h
  refine ⟨⟨htr i (by omega) hij,?_⟩,by simpa using hright,htr⟩
  rcases hl with h0|hprev
  · left
    simpa using h0
  · right; simpa using hprev

theorem maximal_end_unique {s t : Word} {i p a b : Nat}
    (h1 : isMaximalTwoStrRun s t i (i+a) p=true)
    (h2 : isMaximalTwoStrRun s t i (i+b) p=true) : a=b := by
  obtain ⟨_,he1,hm1⟩ := maximal_data h1
  obtain ⟨_,he2,hm2⟩ := maximal_data h2
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have hh := hm2 (i+a+1) (by omega) (by omega)
    simp [he1] at hh
  · have hh := hm1 (i+b+1) (by omega) (by omega)
    simp [he2] at hh

def countAt (s t : Word) (i p : Nat) :=
  (List.range (s.length-i)).countP (fun off=>isMaximalTwoStrRun s t i (i+off) p)

theorem countAt_le (s t : Word) (i p : Nat) [Decidable (Start s t i p)] :
    countAt s t i p ≤ if Start s t i p then 1 else 0 := by
  let P := fun off=>isMaximalTwoStrRun s t i (i+off) p
  let L := (List.range (s.length-i)).filter P
  have hnodup : L.Nodup := List.Nodup.filter _ List.nodup_range
  have hm : ∀ a∈L.toFinset, P a=true := by
    intro a ha
    exact (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
  unfold countAt
  rw [List.countP_eq_length_filter]
  change L.length ≤ _
  rw [←List.toFinset_card_of_nodup hnodup]
  split_ifs with h
  · exact Finset.card_le_one.mpr (fun a ha b hb=>maximal_end_unique (hm a ha) (hm b hb))
  · have he : L.toFinset=∅ := by
      ext a
      simp only [Finset.notMem_empty,iff_false]
      intro ha
      exact h (maximal_data (hm a ha)).1
    simp [he]

theorem foldl_sum_map {α : Type} (xs : List α) (f : α→Nat) (a : Nat) :
    xs.foldl (fun acc x=> acc+f x) a=a+(xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

theorem foldl_range (n : Nat) (f : Nat→Nat) :
    (List.range n).foldl (fun acc x=>acc+f x) 0=∑ x ∈ Finset.range n, f x := by
  rw [foldl_sum_map,Nat.zero_add,←List.sum_toFinset f List.nodup_range,List.toFinset_range]

def startEmbedding : Nat×Nat ↪ Nat×Nat :=
  ⟨fun x=>(x.2,x.1+1), by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (by simpa using h2) h1⟩

theorem count_le (s t : Word) (n : Nat) (hs : s.length=n) (ht : t.length=n) :
    countMaximalTwoStrRuns s t ≤ 80*n+16 := by
  classical
  let B := ((Finset.range (n/2)).product (Finset.range n)).map startEmbedding
  let A := B.filter (fun x=>Start s t x.1 x.2)
  have ha := all_start_count hs ht A (by
    intro x hx
    exact (Finset.mem_filter.mp hx).2)
  have he : A.card=∑ p0 ∈ Finset.range (n/2), ∑ i ∈ Finset.range n,
      if Start s t i (p0+1) then 1 else 0 := by
    unfold A B
    rw [Finset.card_filter,Finset.sum_map]
    exact Finset.sum_product _ _ (fun x=> if Start s t x.2 (x.1+1) then 1 else 0)
  have hh : countMaximalTwoStrRuns s t ≤ A.card := by
    unfold countMaximalTwoStrRuns
    change (List.range (s.length/2)).foldl (fun acc p0=>acc+
      (List.range s.length).foldl (fun a i=>a+countAt s t i (p0+1)) 0) 0 ≤ A.card
    rw [hs,foldl_range,he]
    apply Finset.sum_le_sum
    intro p0 hp
    rw [foldl_range]
    apply Finset.sum_le_sum
    intro i hi
    exact countAt_le s t i (p0+1)
  omega

end Proof

/-- Linear upper bound on the exact original two-string run count. -/
theorem db1111_solution : db1111_open_problem := by
  refine ⟨80,by decide,?_⟩
  intro n s1 s2 h1 h2
  have h := Proof.count_le s1 s2 n h1 h2
  omega


end DriveCurated.Batch273.DB1111

theorem BR.solution : DriveCurated.Batch273.DB1111.db1111_open_problem :=
  DriveCurated.Batch273.DB1111.db1111_solution
