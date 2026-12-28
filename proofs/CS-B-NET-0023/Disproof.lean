import Boundless.Problems.ReserveLean.W10NetSourceSkipping

namespace BRW10

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def litSat (σ : Nat → Bool) (l : Lit) : Bool := σ l.1 == l.2
def clauseSat (σ : Nat → Bool) (C : Clause) : Prop := ∃ l ∈ C, litSat σ l = true

def litVal (A : List Lit) (l : Lit) : Option Bool :=
  match A.find? (fun x => x.1 == l.1) with
  | some x => some (x.2 == l.2)
  | none => none

inductive Res where
  | conflict
  | unit (l : Lit)
  | fail

def evalClause (A : List Lit) (D : Clause) : Res :=
  if D.any (fun l => litVal A l == some true) then Res.fail
  else match D.filter (fun l => litVal A l == none) with
    | [] => Res.conflict
    | l :: rest => if rest.all (fun x => x == l) then Res.unit l else Res.fail

def negLit (l : Lit) : Lit := (l.1, !l.2)

def Consistent (σ : Nat → Bool) (A : List Lit) : Prop := ∀ l ∈ A, σ l.1 = l.2

theorem litVal_sound {σ : Nat → Bool} {A : List Lit} {l : Lit} {b : Bool}
    (hA : Consistent σ A) (h : litVal A l = some b) : litSat σ l = b := by
  unfold litVal at h
  split at h
  · rename_i x hx
    have hmem := List.mem_of_find?_eq_some hx
    have hk := List.find?_some hx
    have hx2 := hA x hmem
    simp only [beq_iff_eq] at hk
    simp only [Option.some.injEq] at h
    subst h
    simp only [litSat, ← hk, hx2]
  · simp at h

theorem eval_sound {σ : Nat → Bool} {A : List Lit} {D : Clause}
    (hA : Consistent σ A) (hD : clauseSat σ D) :
    evalClause A D ≠ Res.conflict ∧ ∀ l, evalClause A D = Res.unit l → litSat σ l = true := by
  obtain ⟨l0, hl0, hs⟩ := hD
  unfold evalClause
  by_cases hany : D.any (fun l => litVal A l == some true) = true
  · simp only [hany, ↓reduceIte]
    exact ⟨(by intro h; cases h), (by intro l h; cases h)⟩
  · simp only [hany, Bool.false_eq_true, ↓reduceIte]
    have hnone : litVal A l0 = none := by
      cases hv : litVal A l0 with
      | none => rfl
      | some b =>
        have := litVal_sound hA hv
        rw [hs] at this
        subst this
        exfalso; apply hany
        rw [List.any_eq_true]
        exact ⟨l0, hl0, by simp [hv]⟩
    have hin : l0 ∈ D.filter (fun l => litVal A l == none) := by
      rw [List.mem_filter]; exact ⟨hl0, by simp [hnone]⟩
    generalize hF : D.filter (fun l => litVal A l == none) = F at hin ⊢
    match F, hin with
    | l :: rest, hin =>
      dsimp only
      by_cases hr : rest.all (fun x => x == l) = true
      · simp only [hr, ↓reduceIte]
        refine ⟨(by intro h; cases h), ?_⟩
        intro l' h
        cases h
        have : l0 = l := by
          simp only [List.mem_cons] at hin
          rcases hin with h1 | h1
          · exact h1
          · rw [List.all_eq_true] at hr
            have := hr l0 h1
            simpa using this
        subst this; exact hs
      · simp only [hr, Bool.false_eq_true, ↓reduceIte]
        exact ⟨(by intro h; cases h), (by intro l h; cases h)⟩

inductive CTree where
  | leaf
  | node (k : Nat) (c : Clause) (l r : CTree)

def CTree.get : CTree → Nat → Option Clause
  | CTree.leaf, _ => none
  | CTree.node k c l r, i => if i = k then some c else if i < k then l.get i else r.get i

def CTree.toList : CTree → List Clause
  | CTree.leaf => []
  | CTree.node _ c l r => l.toList ++ c :: r.toList

theorem CTree.get_mem : ∀ (t : CTree) (i : Nat) (c : Clause), t.get i = some c → c ∈ t.toList := by
  intro t
  induction t with
  | leaf => intro i c h; simp [CTree.get] at h
  | node k c' l r ihl ihr =>
    intro i c h
    simp only [CTree.get] at h
    simp only [CTree.toList, List.mem_append, List.mem_cons]
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact Or.inr (Or.inl rfl)
    · split at h
      · exact Or.inl (ihl i c h)
      · exact Or.inr (Or.inr (ihr i c h))

def fetch (T0 T1 : CTree) (n0 bound h : Nat) : Option Clause :=
  if h < n0 then T0.get h else if h - n0 < bound then T1.get (h - n0) else none

def rupCheck (T0 T1 : CTree) (n0 bound : Nat) : List Lit → List Nat → Bool
  | _, [] => false
  | A, h :: hs => match fetch T0 T1 n0 bound h with
    | none => false
    | some D => match evalClause A D with
      | Res.conflict => true
      | Res.unit l => rupCheck T0 T1 n0 bound (l :: A) hs
      | Res.fail => false

def checkLemmas (T0 T1 : CTree) (n0 : Nat) : List (List Nat) → Nat → Bool
  | [], _ => false
  | hs :: rest, k => match T1.get k with
    | none => false
    | some C => rupCheck T0 T1 n0 k (C.map negLit) hs &&
        (C.isEmpty || checkLemmas T0 T1 n0 rest (k + 1))

theorem rup_sound {σ : Nat → Bool} {T0 T1 : CTree} {n0 bound : Nat}
    (hdb : ∀ h D, fetch T0 T1 n0 bound h = some D → clauseSat σ D) :
    ∀ (hs : List Nat) (A : List Lit), Consistent σ A →
      rupCheck T0 T1 n0 bound A hs = true → False := by
  intro hs
  induction hs with
  | nil => intro A _ h; simp [rupCheck] at h
  | cons h hs ih =>
    intro A hA hc
    simp only [rupCheck] at hc
    split at hc
    · simp at hc
    · rename_i D hD
      have hDsat := hdb h D hD
      have hev := eval_sound hA hDsat
      split at hc
      · rename_i heq; exact hev.1 heq
      · rename_i l heq
        have hl := hev.2 l heq
        apply ih (l :: A) _ hc
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simpa [litSat] using hl
        · exact hA x hx
      · simp at hc

theorem rup_implies {σ : Nat → Bool} {T0 T1 : CTree} {n0 bound : Nat}
    (hdb : ∀ h D, fetch T0 T1 n0 bound h = some D → clauseSat σ D)
    (C : Clause) (hs : List Nat) (h : rupCheck T0 T1 n0 bound (C.map negLit) hs = true) :
    clauseSat σ C := by
  apply Classical.byContradiction
  intro hC
  apply rup_sound hdb hs (C.map negLit) _ h
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨l, hl, rfl⟩ := hx
  have : litSat σ l = false := by
    cases h' : litSat σ l
    · rfl
    · exact absurd ⟨l, hl, h'⟩ hC
  simp only [litSat, negLit] at this ⊢
  cases h1 : σ l.1 <;> cases h2 : l.2 <;> simp_all

theorem checkLemmas_sound {σ : Nat → Bool} {T0 T1 : CTree} {n0 : Nat}
    (h0 : ∀ D ∈ T0.toList, clauseSat σ D) :
    ∀ (L : List (List Nat)) (k : Nat), checkLemmas T0 T1 n0 L k = true →
      (∀ j < k, ∀ D, T1.get j = some D → clauseSat σ D) → False := by
  intro L
  induction L with
  | nil => intro k h; simp [checkLemmas] at h
  | cons hs rest ih =>
    intro k h hk
    simp only [checkLemmas] at h
    split at h
    · simp at h
    · rename_i C hC
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have hdb : ∀ h D, fetch T0 T1 n0 k h = some D → clauseSat σ D := by
        intro h D hf
        simp only [fetch] at hf
        split at hf
        · exact h0 D (CTree.get_mem T0 h D hf)
        · split at hf
          · exact hk (h - n0) (by omega) D hf
          · simp at hf
      have hCs := rup_implies hdb C hs h1
      rcases h2 with h2 | h2
      · rw [List.isEmpty_iff] at h2
        subst h2
        obtain ⟨l, hl, _⟩ := hCs
        cases hl
      · apply ih (k + 1) h2
        intro j hj D hD
        by_cases hjk : j = k
        · subst hjk; rw [hC] at hD; simp only [Option.some.injEq] at hD; subst hD; exact hCs
        · exact hk j (by omega) D hD

open Reserve.W10Net.SourceSkipping

/-! The graph: K6 minus the links {2,5} and {3,5}. -/

def adjMaskN : Nat → Nat
  | 0 => 62
  | 1 => 61
  | 2 => 27
  | 3 => 23
  | 4 => 47
  | 5 => 19
  | _ => 0

def adjB (u v : Fin 6) : Bool := (adjMaskN u.val).testBit v.val

def G : Graph 6 := ⟨adjB, by decide, by decide⟩

/-- link codes `6u+v` with `u<v`, in the fixed link order. -/
def eidxN : Nat → Nat → Nat
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 0, 4 | 4, 0 => 3
  | 0, 5 | 5, 0 => 4
  | 1, 2 | 2, 1 => 5
  | 1, 3 | 3, 1 => 6
  | 1, 4 | 4, 1 => 7
  | 1, 5 | 5, 1 => 8
  | 2, 3 | 3, 2 => 9
  | 2, 4 | 4, 2 => 10
  | 3, 4 | 4, 3 => 11
  | 4, 5 | 5, 4 => 12
  | _, _ => 13

def edgeList : List (Fin 6 × Fin 6) :=
  [(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,3), (2,4), (3,4), (4,5)]

/-- the failure function encoded by a 13-entry boolean vector. -/
def fL (l : List Bool) : Failure 6 := fun u v => adjB u v && l.getD (eidxN u.val v.val) false

theorem eidxN_comm (u v : Nat) : eidxN u v = eidxN v u := by
  rcases u with _|_|_|_|_|_|u <;> rcases v with _|_|_|_|_|_|v <;> rfl

theorem fL_valid (l : List Bool) : FailureValid G (fL l) := by
  refine ⟨fun u v => ?_, fun u v h => ?_⟩
  · have h1 : adjB u v = adjB v u := G.symmetric u v
    simp only [fL, h1, eidxN_comm u.val v.val]
  · simp only [fL, Bool.and_eq_true] at h
    exact h.1

theorem edge_lookup : ∀ u v : Fin 6, adjB u v = true →
    eidxN u.val v.val < 13 ∧
    (edgeList.getD (eidxN u.val v.val) (0,0) = (u, v) ∨
     edgeList.getD (eidxN u.val v.val) (0,0) = (v, u)) := by decide

def bitsL (f : Failure 6) : List Bool := edgeList.map (fun e => f e.1 e.2)

theorem getD_map_lt {α β : Type} (g : α → β) (d : α) (d' : β) :
    ∀ (l : List α) (i : Nat), i < l.length → (l.map g).getD i d' = g (l.getD i d) := by
  intro l
  induction l with
  | nil => intro i h; simp at h
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih i (by simp at h; omega)

theorem fL_bits {f : Failure 6} (hf : FailureValid G f) (u v : Fin 6) :
    (G.adj u v && f u v) = (G.adj u v && fL (bitsL f) u v) := by
  cases ha : G.adj u v
  · simp
  · have ha' : adjB u v = true := ha
    obtain ⟨hlt, hcase⟩ := edge_lookup u v ha'
    simp only [fL, ha', Bool.true_and, bitsL]
    rw [getD_map_lt (fun e => f e.1 e.2) (0,0) false edgeList _ (by simpa [edgeList] using hlt)]
    rcases hcase with h | h
    · rw [h]
    · rw [h]; exact hf.1 u v

theorem localMask_bits {f : Failure 6} (hf : FailureValid G f) :
    localMask G f = localMask G (fL (bitsL f)) := by
  funext v w
  exact fL_bits hf v w

theorem live_bits {f : Failure 6} (hf : FailureValid G f) (u v : Fin 6) :
    live G f u v = live G (fL (bitsL f)) u v := by
  have h := fL_bits hf u v
  simp only [live]
  cases ha : G.adj u v
  · simp
  · rw [ha] at h; simp only [Bool.true_and] at h; simp [h]

theorem run_congr {t s : Fin 6} {r : Rule 6} {f f' : Failure 6}
    (h : localMask G f = localMask G f') : ∀ k, run G t s r f k = run G t s r f' k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [run, ih]
    unfold advance
    rw [h]

theorem reaches_congr {f f' : Failure 6} (h : ∀ u v, live G f u v = live G f' u v)
    {a b : Fin 6} (hr : Reaches G f a b) : Reaches G f' a b := by
  induction hr with
  | refl => exact Reaches.refl _
  | extend _ hl ih => exact Reaches.extend ih (by rw [← h]; exact hl)

theorem reaches_cons {f : Failure 6} {x y z : Fin 6} (hl : live G f x y = true)
    (hr : Reaches G f y z) : Reaches G f x z := by
  induction hr with
  | refl => exact Reaches.extend (Reaches.refl x) hl
  | extend _ hl2 ih => exact Reaches.extend ih hl2

def pathOK (l : List Bool) : List (Fin 6) → Bool
  | [] => false
  | [x] => x == 5
  | x :: y :: r => live G (fL l) x y && pathOK l (y :: r)

theorem reaches_of_path (l : List Bool) : ∀ (path : List (Fin 6)) (x : Fin 6),
    pathOK l (x :: path) = true → Reaches G (fL l) x 5 := by
  intro path
  induction path with
  | nil =>
    intro x h
    simp only [pathOK, beq_iff_eq] at h
    subst h; exact Reaches.refl _
  | cons y r ih =>
    intro x h
    simp only [pathOK, Bool.and_eq_true] at h
    exact reaches_cons h.1 (ih y h.2)

theorem reaches_closed {f : Failure 6} {R : List (Fin 6)}
    (hc : ∀ v ∈ R, ∀ w, live G f v w = true → w ∈ R) {a b : Fin 6} (ha : a ∈ R)
    (h : Reaches G f a b) : b ∈ R := by
  induction h with
  | refl => exact ha
  | extend _ hl ih => exact hc _ ih _ hl

theorem find_of_min {l : List (Fin 6)} {P : Fin 6 → Bool} {w : Fin 6} (hw : w ∈ l)
    (hP : P w = true) (hmin : ∀ u ∈ l, P u = true → l.idxOf w ≤ l.idxOf u) :
    l.find? P = some w := by
  induction l with
  | nil => cases hw
  | cons x xs ih =>
    by_cases hx : x = w
    · subst hx; simp [hP]
    · have hxw : (x == w) = false := by simpa using hx
      have hPx : P x = false := by
        cases hpx : P x
        · rfl
        · have := hmin x (List.mem_cons_self) hpx
          rw [List.idxOf_cons, hxw, List.idxOf_cons_self] at this
          simp at this
      rw [List.find?_cons_of_neg (by simp [hPx])]
      have hw' : w ∈ xs := by
        rcases List.mem_cons.mp hw with h | h
        · exact absurd h.symm hx
        · exact h
      apply ih hw'
      intro u hu hPu
      have := hmin u (List.mem_cons_of_mem _ hu) hPu
      have hxu : (x == u) = false := by
        have : x ≠ u := by intro e; subst e; rw [hPx] at hPu; cases hPu
        simpa using this
      rw [List.idxOf_cons, hxw, List.idxOf_cons, hxu] at this
      simp at this
      omega

theorem skip_legal {p : Priorities 6} (hp : PriorityValid G p) : Legal G (skipRule p) := by
  intro v s prev mask
  unfold skipRule
  split
  · rename_i h
    intro w hw
    rw [List.find?_eq_none] at h
    have hm : w ∈ p v s prev := ((hp v s prev).2 w).2 hw
    have := h w hm
    simpa using this
  · rename_i w h
    have hm := List.mem_of_find?_eq_some h
    have hs := List.find?_some h
    refine ⟨((hp v s prev).2 w).1 hm, ?_⟩
    simpa using hs

def allF : List (Fin 6) := [0, 1, 2, 3, 4, 5]

theorem mem_allF (x : Fin 6) : x ∈ allF := by
  revert x; decide

/-! Part B: no skipping table is perfect (source 2, destination 5). -/

def pcode : Option (Fin 6) → Nat
  | none => 6
  | some x => x.val

theorem pcode_lt (pr : Option (Fin 6)) : pcode pr < 7 := by
  cases pr with
  | none => simp [pcode]
  | some x => simp only [pcode]; omega

def enc (v : Fin 6) (pr : Option (Fin 6)) (a b : Fin 6) : Nat :=
  ((v.val * 7 + pcode pr) * 6 + a.val) * 6 + b.val + 1

def ordLit (v : Fin 6) (pr : Option (Fin 6)) (a b : Fin 6) : Lit :=
  if a.val < b.val then (enc v pr a b, true) else (enc v pr b a, false)

def finOf (x : Nat) : Fin 6 := ⟨x % 6, Nat.mod_lt _ (by decide)⟩

def prevOf (x : Nat) : Option (Fin 6) := if h : x < 6 then some ⟨x, h⟩ else none

def sig (p : Priorities 6) (n : Nat) : Bool :=
  decide (((p (finOf ((n - 1) / 252)) 2 (prevOf ((n - 1) / 36 % 7))).idxOf (finOf ((n - 1) / 6)))
    < ((p (finOf ((n - 1) / 252)) 2 (prevOf ((n - 1) / 36 % 7))).idxOf (finOf (n - 1))))

theorem sig_enc (p : Priorities 6) (v : Fin 6) (pr : Option (Fin 6)) (a b : Fin 6) :
    sig p (enc v pr a b) = decide ((p v 2 pr).idxOf a < (p v 2 pr).idxOf b) := by
  have hc := pcode_lt pr
  have hv : finOf ((enc v pr a b - 1) / 252) = v := by
    apply Fin.ext; simp only [finOf, enc]; omega
  have ha : finOf ((enc v pr a b - 1) / 6) = a := by
    apply Fin.ext; simp only [finOf, enc]; omega
  have hb : finOf (enc v pr a b - 1) = b := by
    apply Fin.ext; simp only [finOf, enc]; omega
  have hp : prevOf ((enc v pr a b - 1) / 36 % 7) = pr := by
    have e : (enc v pr a b - 1) / 36 % 7 = pcode pr := by simp only [enc]; omega
    rw [e]
    cases pr with
    | none => simp [prevOf, pcode]
    | some x =>
      simp [prevOf, pcode, x.isLt]
  simp only [sig, hv, ha, hb, hp]

theorem litSat_neg (σ : Nat → Bool) (l : Lit) : litSat σ (negLit l) = !(litSat σ l) := by
  obtain ⟨x, b⟩ := l
  simp only [litSat, negLit]
  cases σ x <;> cases b <;> rfl

theorem ordLit_val (p : Priorities 6) (v : Fin 6) (pr : Option (Fin 6)) (x y : Fin 6) :
    litSat (sig p) (ordLit v pr x y) =
      if x.val < y.val then decide ((p v 2 pr).idxOf x < (p v 2 pr).idxOf y)
      else !decide ((p v 2 pr).idxOf y < (p v 2 pr).idxOf x) := by
  unfold ordLit
  split
  · simp [litSat, sig_enc]
  · simp [litSat, sig_enc]

theorem ordLit_le {p : Priorities 6} {v : Fin 6} {pr : Option (Fin 6)} {x y : Fin 6}
    (h : litSat (sig p) (ordLit v pr x y) = true) : (p v 2 pr).idxOf x ≤ (p v 2 pr).idxOf y := by
  rw [ordLit_val] at h
  split at h
  · simp at h; omega
  · simp at h; omega

def transClause (d : Fin 6 × Option (Fin 6) × Fin 6 × Fin 6 × Fin 6) : Clause :=
  [negLit (ordLit d.1 d.2.1 d.2.2.1 d.2.2.2.1), negLit (ordLit d.1 d.2.1 d.2.2.2.1 d.2.2.2.2),
   ordLit d.1 d.2.1 d.2.2.1 d.2.2.2.2]

theorem trans_sat (p : Priorities 6) (d : Fin 6 × Option (Fin 6) × Fin 6 × Fin 6 × Fin 6) :
    clauseSat (sig p) (transClause d) := by
  obtain ⟨v, pr, a, b, c⟩ := d
  simp only [transClause, clauseSat, List.mem_cons, List.mem_nil_iff, or_false]
  cases h1 : litSat (sig p) (ordLit v pr a b)
  · exact ⟨_, Or.inl rfl, by rw [litSat_neg, h1]; rfl⟩
  cases h2 : litSat (sig p) (ordLit v pr b c)
  · exact ⟨_, Or.inr (Or.inl rfl), by rw [litSat_neg, h2]; rfl⟩
  refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
  rw [ordLit_val] at h1 h2 ⊢
  split at h1 <;> split at h2 <;> split <;> simp_all <;> omega

def liveB (l : List Bool) (v u : Fin 6) : Bool := live G (fL l) v u

def blockClause (l : List Bool) (st : List (Fin 6 × Option (Fin 6) × Fin 6)) : Clause :=
  st.flatMap (fun s => (allF.filter (fun u => liveB l s.1 u && u != s.2.2)).map
    (fun u => negLit (ordLit s.1 s.2.1 s.2.2 u)))

def certOK (c : List Bool × List (Fin 6 × Option (Fin 6) × Fin 6) × List (Fin 6)) : Bool :=
  c.2.1.any (fun s => s.2.1 == none && s.1 == 2) &&
  c.2.1.all (fun s => s.1 != 5 && liveB c.1 s.1 s.2.2 &&
    c.2.1.any (fun s' => s'.1 == s.2.2 && s'.2.1 == some s.1)) &&
  c.2.2.head? == some 2 && pathOK c.1 c.2.2

theorem block_sat {p : Priorities 6} (hp : PriorityValid G p) (hperf : Perfect G 5 (skipRule p))
    (c : List Bool × List (Fin 6 × Option (Fin 6) × Fin 6) × List (Fin 6))
    (hc : certOK c = true) : clauseSat (sig p) (blockClause c.1 c.2.1) := by
  obtain ⟨l, st, path⟩ := c
  simp only [certOK, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨hinit, hsteps⟩, hhead⟩, hpath⟩ := hc
  apply Classical.byContradiction
  intro hn
  have hall : ∀ x ∈ blockClause l st, litSat (sig p) x = false := by
    intro x hx
    cases h : litSat (sig p) x
    · rfl
    · exact absurd ⟨x, hx, h⟩ hn
  have hstep : ∀ s ∈ st, skipRule p s.1 2 s.2.1 (localMask G (fL l) s.1) = some s.2.2 := by
    rintro ⟨v, pr, w⟩ hs
    obtain ⟨⟨_, hlive⟩, _⟩ := hsteps (v, pr, w) hs
    have hlive' : G.adj v w = true ∧ fL l v w = false := by
      simp only [liveB, live, Bool.and_eq_true, Bool.not_eq_true'] at hlive
      exact hlive
    show (p v 2 pr).find? (fun u => !(localMask G (fL l) v u)) = some w
    apply find_of_min
    · exact ((hp v 2 pr).2 w).2 hlive'.1
    · simp only [localMask, hlive'.1, hlive'.2, Bool.and_false, Bool.not_false]
    · intro u hu hPu
      by_cases huw : u = w
      · subst huw; exact Nat.le_refl _
      · have hadj : G.adj v u = true := ((hp v 2 pr).2 u).1 hu
        have hfu : fL l v u = false := by
          simp only [localMask, hadj, Bool.true_and, Bool.not_eq_true'] at hPu
          exact hPu
        have hlu : liveB l v u = true := by
          simp only [liveB, live, hadj, hfu, Bool.not_false, Bool.and_self]
        have hmem : negLit (ordLit v pr w u) ∈ blockClause l st := by
          simp only [blockClause, List.mem_flatMap, List.mem_map, List.mem_filter]
          refine ⟨(v, pr, w), hs, u, ⟨mem_allF u, ?_⟩, rfl⟩
          simp only [hlu, Bool.true_and, bne_iff_ne, ne_eq]
          exact huw
        have h1 := hall _ hmem
        rw [litSat_neg] at h1
        have h2 : litSat (sig p) (ordLit v pr w u) = true := by
          cases h : litSat (sig p) (ordLit v pr w u)
          · rw [h] at h1; cases h1
          · rfl
        exact ordLit_le h2
  have hinv : ∀ k, ∃ s ∈ st, run G 5 2 (skipRule p) (fL l) k = some (s.2.1, s.1) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨s, hs, h⟩ := hinit
      refine ⟨s, hs, ?_⟩
      simp only [beq_iff_eq] at h
      simp only [run, h.1, h.2]
    | succ k ih =>
      obtain ⟨s, hs, hk⟩ := ih
      obtain ⟨⟨h5, _⟩, ⟨s', hs', hn⟩⟩ := hsteps s hs
      refine ⟨s', hs', ?_⟩
      have h5' : s.1 ≠ 5 := by simpa using h5
      simp only [beq_iff_eq] at hn
      simp only [run, hk, advance, h5', ↓reduceIte, hstep s hs, hn.1, hn.2]
  have hreach : Reaches G (fL l) 2 5 := by
    cases path with
    | nil => simp at hhead
    | cons x rest =>
      have hx : x = 2 := by simpa using hhead
      subst hx
      exact reaches_of_path l rest 2 hpath
  obtain ⟨k, prev, hk⟩ := hperf.2 (fL l) (fL_valid l) 2 hreach
  obtain ⟨s, hs, hs2⟩ := hinv k
  rw [hk] at hs2
  have h55 : s.1 = 5 := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hs2
    exact hs2.2.symm
  obtain ⟨⟨h5, _⟩, _⟩ := hsteps s hs
  rw [h55] at h5
  simp at h5

set_option maxRecDepth 100000
def transData : List (Fin 6 × Option (Fin 6) × Fin 6 × Fin 6 × Fin 6) :=
  [(0, (some 1), 1, 2, 3),
   (0, (some 2), 1, 3, 4),
   (0, (some 2), 1, 4, 3),
   (0, (some 3), 1, 2, 4),
   (0, (some 3), 1, 3, 2),
   (0, (some 3), 1, 4, 2),
   (0, (some 3), 1, 4, 3),
   (0, (some 3), 2, 4, 3),
   (0, (some 4), 2, 3, 4),
   (1, (some 0), 0, 2, 3),
   (1, (some 2), 0, 3, 4),
   (1, (some 2), 0, 4, 3),
   (1, (some 3), 0, 3, 2),
   (1, (some 3), 2, 4, 3),
   (1, (some 4), 2, 3, 4),
   (2, (some 0), 0, 3, 1),
   (2, (some 0), 0, 4, 1),
   (2, (some 0), 0, 4, 3),
   (2, (some 1), 0, 1, 3),
   (2, (some 1), 0, 3, 1),
   (2, (some 1), 0, 3, 4),
   (2, (some 1), 0, 4, 1),
   (2, (some 1), 1, 3, 4),
   (2, (some 1), 1, 4, 3),
   (2, (some 3), 0, 1, 3),
   (2, (some 3), 0, 1, 4),
   (2, (some 3), 0, 3, 1),
   (2, (some 3), 0, 3, 4),
   (2, (some 3), 0, 4, 3),
   (2, (some 3), 1, 3, 4),
   (2, (some 3), 1, 4, 3),
   (2, (some 4), 0, 3, 4),
   (2, (some 4), 0, 4, 3),
   (2, (some 4), 1, 4, 3),
   (2, none, 0, 1, 3),
   (2, none, 0, 1, 4),
   (2, none, 0, 3, 1),
   (2, none, 0, 3, 4),
   (2, none, 0, 4, 1),
   (2, none, 0, 4, 3),
   (2, none, 1, 3, 4),
   (2, none, 1, 4, 3),
   (3, (some 0), 0, 1, 2),
   (3, (some 0), 0, 2, 1),
   (3, (some 0), 0, 4, 1),
   (3, (some 0), 1, 2, 4),
   (3, (some 0), 1, 4, 2),
   (3, (some 1), 0, 1, 2),
   (3, (some 1), 0, 2, 4),
   (3, (some 1), 0, 4, 2),
   (3, (some 1), 1, 2, 0),
   (3, (some 1), 1, 2, 4),
   (3, (some 2), 0, 1, 4),
   (3, (some 2), 0, 4, 1),
   (3, (some 4), 0, 1, 2),
   (3, (some 4), 0, 1, 4),
   (3, (some 4), 0, 2, 1),
   (3, (some 4), 0, 4, 1),
   (3, (some 4), 0, 4, 2),
   (3, (some 4), 1, 0, 2),
   (3, (some 4), 1, 4, 2),
   (4, (some 0), 0, 2, 3),
   (4, (some 1), 1, 2, 3),
   (4, (some 2), 0, 1, 3),
   (4, (some 2), 0, 3, 1),
   (4, (some 2), 0, 3, 2),
   (4, (some 2), 1, 0, 2),
   (4, (some 2), 1, 3, 2),
   (4, (some 3), 0, 1, 2),
   (4, (some 3), 0, 1, 3),
   (4, (some 3), 0, 2, 1),
   (4, (some 3), 0, 2, 3),
   (4, (some 3), 0, 3, 2),
   (4, (some 3), 1, 3, 2)]

def certData : List (List Bool × List (Fin 6 × Option (Fin 6) × Fin 6) × List (Fin 6)) :=
  [([false, false, true, true, true, true, false, false, false, true, true, false, false], [(2, none, 0), (0, (some 2), 2), (2, (some 0), 0)], [2, 0, 1, 5]),
   ([true, false, false, true, true, true, false, false, false, true, true, false, false], [(2, none, 0), (0, (some 2), 2), (2, (some 0), 0)], [2, 0, 3, 4, 5]),
   ([false, true, true, false, false, true, false, false, false, false, true, true, false], [(2, none, 3), (3, (some 2), 2), (2, (some 3), 3)], [2, 3, 1, 5]),
   ([true, true, false, false, false, false, false, true, true, true, true, false, false], [(2, none, 1), (1, (some 2), 2), (2, (some 1), 1)], [2, 1, 3, 4, 5]),
   ([true, false, true, false, false, true, false, true, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 3), (3, (some 1), 1)], [2, 0, 5]),
   ([false, true, true, false, false, true, true, false, false, false, true, false, false], [(2, none, 3), (3, (some 2), 2), (2, (some 3), 3)], [2, 3, 4, 5]),
   ([true, false, false, true, true, true, true, false, false, false, false, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 3), (3, (some 0), 2), (2, (some 3), 0), (0, (some 2), 3)], [2, 4, 5]),
   ([true, false, false, true, true, true, false, false, false, true, true, true, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 0), (0, (some 3), 2), (2, (some 0), 0)], [2, 0, 3, 1, 5]),
   ([false, true, true, false, false, true, true, false, false, false, false, true, false], [(2, none, 3), (3, (some 2), 2), (2, (some 3), 3)], [2, 4, 5]),
   ([false, true, false, false, false, false, true, true, true, true, true, false, false], [(2, none, 1), (1, (some 2), 2), (2, (some 1), 1)], [2, 1, 0, 5]),
   ([true, false, true, true, true, false, false, false, false, true, true, false, false], [(2, none, 0), (0, (some 2), 2), (2, (some 0), 0)], [2, 1, 5]),
   ([false, false, true, true, true, true, false, true, true, true, true, false, false], [(2, none, 0), (0, (some 2), 1), (1, (some 0), 0), (0, (some 1), 2), (2, (some 0), 0)], [2, 0, 1, 3, 4, 5]),
   ([false, false, true, true, true, true, false, true, true, true, true, false, false], [(2, none, 0), (0, (some 2), 1), (1, (some 0), 0), (0, (some 1), 1)], [2, 0, 1, 3, 4, 5]),
   ([false, true, true, false, false, false, true, false, false, false, true, true, false], [(2, none, 3), (3, (some 2), 2), (2, (some 3), 3)], [2, 1, 5]),
   ([true, false, true, true, true, false, false, true, true, false, true, false, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 2), (2, (some 1), 0), (0, (some 2), 2), (2, (some 0), 0)], [2, 3, 4, 5]),
   ([false, true, false, false, true, true, false, true, true, false, true, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 1), (1, (some 0), 3), (3, (some 1), 2), (2, (some 3), 3)], [2, 3, 0, 4, 5]),
   ([true, false, false, true, true, true, true, false, false, false, false, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 2), (2, (some 0), 0), (0, (some 2), 3), (3, (some 0), 2), (2, (some 3), 0)], [2, 4, 5]),
   ([false, true, false, true, true, true, false, true, true, false, true, false, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 1), (1, (some 0), 3), (3, (some 1), 2), (2, (some 3), 3)], [2, 3, 4, 5]),
   ([false, true, false, true, true, false, true, true, true, true, true, false, false], [(2, none, 1), (1, (some 2), 0), (0, (some 1), 1), (1, (some 0), 2), (2, (some 1), 1)], [2, 1, 0, 3, 4, 5]),
   ([true, true, true, false, false, true, false, false, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 3), (3, (some 1), 2), (2, (some 3), 3)], [2, 3, 1, 4, 5]),
   ([false, true, true, false, false, true, false, true, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 3), (3, (some 1), 2), (2, (some 3), 3)], [2, 3, 1, 0, 5]),
   ([true, false, true, true, true, true, false, false, false, false, true, false, false], [(2, none, 0), (0, (some 2), 2), (2, (some 0), 0)], [2, 3, 4, 5]),
   ([true, true, false, false, false, false, false, true, true, true, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 1), (1, (some 3), 2), (2, (some 1), 1)], [2, 1, 3, 0, 5]),
   ([false, true, false, true, true, true, false, true, true, false, true, false, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 0), (0, (some 1), 3), (3, (some 0), 2), (2, (some 3), 3)], [2, 3, 4, 5]),
   ([true, false, false, true, true, true, true, false, false, true, true, false, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 0), (0, (some 3), 3)], [2, 0, 3, 4, 5]),
   ([true, false, false, true, true, true, true, false, false, true, true, false, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 0), (0, (some 3), 2), (2, (some 0), 0)], [2, 0, 3, 4, 5]),
   ([false, true, false, true, true, false, true, true, true, true, true, false, false], [(2, none, 1), (1, (some 2), 0), (0, (some 1), 1), (1, (some 0), 0)], [2, 1, 0, 3, 4, 5]),
   ([true, true, false, false, false, false, true, true, true, false, true, false, false], [(2, none, 1), (1, (some 2), 2), (2, (some 1), 1)], [2, 3, 4, 5]),
   ([false, false, true, true, true, false, true, true, true, false, true, false, false], [(2, none, 1), (1, (some 2), 0), (0, (some 1), 2), (2, (some 0), 0), (0, (some 2), 1), (1, (some 0), 2), (2, (some 1), 0)], [2, 3, 4, 5]),
   ([false, false, true, true, true, false, true, true, true, false, true, false, false], [(2, none, 1), (1, (some 2), 0), (0, (some 1), 1), (1, (some 0), 2), (2, (some 1), 0), (0, (some 2), 1)], [2, 3, 4, 5]),
   ([false, true, false, false, false, true, true, false, false, false, true, true, false], [(2, none, 3), (3, (some 2), 2), (2, (some 3), 3)], [2, 3, 0, 5]),
   ([false, true, true, false, false, true, false, true, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 3), (3, (some 1), 1)], [2, 3, 1, 0, 5]),
   ([true, false, true, false, true, true, false, false, false, true, true, false, false], [(2, none, 0), (0, (some 2), 2), (2, (some 0), 0)], [2, 0, 4, 5]),
   ([false, false, true, true, false, true, true, true, false, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 3)], [2, 0, 5]),
   ([true, true, false, false, true, true, true, false, false, false, true, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 3), (3, (some 0), 0)], [2, 3, 0, 4, 5]),
   ([true, true, false, false, true, true, true, false, false, false, true, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 3), (3, (some 0), 2), (2, (some 3), 3)], [2, 3, 0, 4, 5]),
   ([false, true, false, true, true, true, false, true, true, false, true, false, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 0), (0, (some 1), 3), (3, (some 0), 1)], [2, 3, 4, 5]),
   ([false, true, true, true, true, false, true, true, true, false, true, false, false], [(2, none, 1), (1, (some 2), 0), (0, (some 1), 1), (1, (some 0), 0)], [2, 3, 4, 5]),
   ([true, false, true, false, false, false, false, true, true, true, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 1), (1, (some 3), 3)], [2, 0, 5]),
   ([true, false, false, false, true, true, true, false, false, false, true, true, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 0), (0, (some 3), 2), (2, (some 0), 3), (3, (some 2), 0)], [2, 0, 4, 5]),
   ([true, false, false, false, true, true, true, false, false, false, true, true, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 2), (2, (some 3), 0)], [2, 0, 4, 5]),
   ([true, false, false, false, true, true, true, false, false, false, true, true, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 2), (2, (some 3), 3), (3, (some 2), 0), (0, (some 3), 2), (2, (some 0), 3)], [2, 0, 4, 5]),
   ([false, true, false, true, true, false, false, true, true, true, true, false, false], [(2, none, 1), (1, (some 2), 0), (0, (some 1), 3), (3, (some 0), 1), (1, (some 3), 2), (2, (some 1), 1)], [2, 1, 3, 4, 5]),
   ([false, true, false, true, true, true, true, false, false, false, true, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 3), (3, (some 0), 0)], [2, 3, 0, 1, 5]),
   ([false, true, false, true, true, true, true, false, false, false, true, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 3), (3, (some 0), 2), (2, (some 3), 3)], [2, 3, 0, 1, 5]),
   ([false, true, false, true, false, true, true, true, false, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 4)], [2, 3, 0, 5]),
   ([true, false, false, false, true, false, false, true, true, true, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 0), (0, (some 3), 2), (2, (some 0), 1)], [2, 0, 4, 5]),
   ([true, false, false, false, true, true, true, false, false, false, true, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 2), (2, (some 0), 3)], [2, 0, 4, 5]),
   ([true, false, false, false, true, true, true, false, false, false, true, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 2), (2, (some 0), 0), (0, (some 2), 3), (3, (some 0), 2), (2, (some 3), 0)], [2, 0, 4, 5]),
   ([true, true, false, false, false, false, true, true, true, true, false, false, false], [(2, none, 1), (1, (some 2), 2), (2, (some 1), 1)], [2, 4, 5]),
   ([true, false, true, true, true, false, false, false, true, false, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 2), (2, (some 3), 0), (0, (some 2), 2), (2, (some 0), 0)], [2, 1, 4, 5]),
   ([true, true, true, false, false, false, false, false, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 2), (2, (some 1), 1), (1, (some 2), 3), (3, (some 1), 2), (2, (some 3), 1)], [2, 1, 4, 5]),
   ([true, false, true, false, false, false, false, true, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 2), (2, (some 1), 1), (1, (some 2), 3), (3, (some 1), 2), (2, (some 3), 1)], [2, 0, 5]),
   ([false, false, false, true, true, true, false, true, true, true, true, false, false], [(2, none, 0), (0, (some 2), 1), (1, (some 0), 3), (3, (some 1), 0), (0, (some 3), 2), (2, (some 0), 0)], [2, 0, 3, 4, 5]),
   ([false, false, false, true, true, true, false, true, true, true, true, false, false], [(2, none, 0), (0, (some 2), 1), (1, (some 0), 3), (3, (some 1), 0), (0, (some 3), 1)], [2, 0, 3, 4, 5]),
   ([false, false, true, true, true, false, true, true, true, false, true, false, false], [(2, none, 0), (0, (some 2), 1), (1, (some 0), 0), (0, (some 1), 2), (2, (some 0), 1), (1, (some 2), 0)], [2, 3, 4, 5]),
   ([false, false, false, true, true, true, false, true, true, true, true, false, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 1), (1, (some 3), 0), (0, (some 1), 2), (2, (some 0), 0)], [2, 0, 3, 4, 5]),
   ([true, false, false, false, true, false, true, true, true, false, true, true, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 2), (2, (some 3), 1), (1, (some 2), 2), (2, (some 1), 1)], [2, 0, 4, 5]),
   ([false, false, true, true, true, false, true, true, true, false, true, false, false], [(2, none, 0), (0, (some 2), 1), (1, (some 0), 2), (2, (some 1), 1), (1, (some 2), 0), (0, (some 1), 2), (2, (some 0), 1)], [2, 3, 4, 5]),
   ([true, true, false, false, false, false, false, true, true, true, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 1), (1, (some 3), 3)], [2, 1, 3, 0, 5]),
   ([true, false, false, true, true, false, true, false, false, false, true, true, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 0), (0, (some 3), 2), (2, (some 0), 3), (3, (some 2), 0)], [2, 1, 5]),
   ([true, true, true, false, false, false, false, false, true, false, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 2), (2, (some 3), 1)], [2, 1, 4, 5]),
   ([false, true, false, false, true, false, false, true, true, true, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 0), (0, (some 3), 1), (1, (some 0), 2), (2, (some 1), 1)], [2, 1, 0, 4, 5]),
   ([true, true, true, false, false, false, false, false, true, false, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 1), (1, (some 3), 2), (2, (some 1), 3), (3, (some 2), 1)], [2, 1, 4, 5]),
   ([false, true, false, true, true, true, false, false, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 0), (0, (some 1), 3), (3, (some 0), 1)], [2, 3, 1, 4, 5]),
   ([true, true, true, false, false, true, false, false, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 3), (3, (some 1), 1)], [2, 3, 1, 4, 5]),
   ([false, true, false, false, true, true, false, true, true, false, true, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 1), (1, (some 0), 3), (3, (some 1), 0)], [2, 3, 0, 4, 5]),
   ([true, false, true, false, false, false, false, true, true, false, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 2), (2, (some 3), 1)], [2, 0, 5]),
   ([true, false, true, false, false, false, false, true, true, false, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 2), (2, (some 3), 3), (3, (some 2), 1), (1, (some 3), 2), (2, (some 1), 3)], [2, 0, 5]),
   ([true, true, false, false, false, false, true, false, true, true, true, false, false], [(2, none, 1), (1, (some 2), 2), (2, (some 1), 1)], [2, 1, 4, 5]),
   ([false, false, false, true, true, true, false, true, true, true, true, false, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 1), (1, (some 3), 0), (0, (some 1), 3)], [2, 0, 3, 4, 5]),
   ([true, true, false, false, false, false, false, true, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 3), (3, (some 1), 2), (2, (some 3), 1), (1, (some 2), 3)], [2, 3, 0, 5]),
   ([false, false, false, false, true, true, false, true, true, true, true, true, false], [(2, none, 0), (0, (some 2), 1), (1, (some 0), 3), (3, (some 1), 0), (0, (some 3), 2), (2, (some 0), 0)], [2, 0, 4, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 4), (4, (some 3), 2), (2, (some 4), 3), (3, (some 2), 4)], [2, 4, 0, 5]),
   ([true, true, false, true, true, true, true, false, false, false, false, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 3), (3, (some 0), 0)], [2, 4, 5]),
   ([false, true, false, true, true, true, false, false, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 0), (0, (some 1), 3), (3, (some 0), 2), (2, (some 3), 3)], [2, 3, 1, 4, 5]),
   ([true, false, false, true, true, true, false, false, false, true, true, true, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 0), (0, (some 3), 3)], [2, 0, 3, 1, 5]),
   ([false, false, true, true, false, true, true, true, false, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 3)], [2, 0, 5]),
   ([false, true, true, true, false, true, true, false, false, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 3)], [2, 4, 1, 5]),
   ([true, false, true, true, true, true, false, false, false, true, false, false, false], [(2, none, 0), (0, (some 2), 2), (2, (some 0), 0)], [2, 4, 5]),
   ([true, true, false, true, false, true, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 1)], [2, 3, 0, 5]),
   ([false, false, false, true, true, true, false, true, true, false, false, true, false], [(2, none, 0), (0, (some 2), 1), (1, (some 0), 3), (3, (some 1), 0), (0, (some 3), 2), (2, (some 0), 3), (3, (some 2), 0)], [2, 4, 5]),
   ([false, true, false, false, true, false, false, true, true, true, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 0), (0, (some 3), 1), (1, (some 0), 3)], [2, 1, 0, 4, 5]),
   ([true, true, true, false, false, false, false, false, true, false, true, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 2), (2, (some 3), 3), (3, (some 2), 1), (1, (some 3), 2), (2, (some 1), 3)], [2, 1, 4, 5]),
   ([true, true, true, false, false, false, false, true, true, false, true, false, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 2), (2, (some 3), 1)], [2, 3, 4, 5]),
   ([false, true, false, true, true, true, false, true, true, false, true, false, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 1), (1, (some 0), 3), (3, (some 1), 0)], [2, 3, 4, 5]),
   ([true, false, false, true, true, false, true, false, false, true, true, true, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 0), (0, (some 3), 3)], [2, 1, 5]),
   ([true, false, false, false, true, false, false, true, true, true, true, true, false], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 1), (1, (some 3), 2), (2, (some 1), 0)], [2, 0, 4, 5]),
   ([false, true, false, true, false, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 2), (2, (some 4), 4)], [2, 4, 3, 1, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 4)], [2, 4, 0, 5]),
   ([true, true, true, false, false, false, false, true, true, false, true, false, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 2), (2, (some 1), 3)], [2, 3, 4, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 3)], [2, 4, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 4), (4, (some 2), 1), (1, (some 4), 2), (2, (some 1), 4)], [2, 4, 3, 0, 5]),
   ([false, true, false, false, true, true, false, true, false, false, true, false, true], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 4), (4, (some 0), 3), (3, (some 4), 0)], [2, 3, 1, 5]),
   ([false, true, false, true, true, false, false, true, true, true, false, true, false], [(2, none, 1), (1, (some 2), 0), (0, (some 1), 3), (3, (some 0), 1), (1, (some 3), 0)], [2, 4, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 4)], [2, 4, 0, 5]),
   ([true, true, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 0), (0, (some 4), 3), (3, (some 0), 4), (4, (some 3), 2), (2, (some 4), 4)], [2, 4, 3, 1, 5]),
   ([true, true, true, false, false, false, false, true, true, false, true, false, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 2), (2, (some 3), 3), (3, (some 2), 1), (1, (some 3), 2), (2, (some 1), 3)], [2, 3, 4, 5]),
   ([true, true, false, true, false, false, true, false, true, true, true, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 1), (1, (some 4), 2), (2, (some 1), 1)], [2, 1, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, true, false, true, false, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 2), (2, (some 4), 4), (4, (some 2), 1), (1, (some 4), 4)], [2, 3, 0, 5]),
   ([true, false, false, true, true, true, true, false, false, false, false, true, false], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 2), (2, (some 0), 3)], [2, 4, 5]),
   ([false, false, false, false, true, true, false, true, true, true, true, true, false], [(2, none, 0), (0, (some 2), 1), (1, (some 0), 3), (3, (some 1), 0), (0, (some 3), 1)], [2, 0, 4, 5]),
   ([false, false, true, true, false, true, true, true, false, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 4)], [2, 0, 5]),
   ([true, true, true, false, false, false, false, true, true, true, true, false, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 1), (1, (some 3), 2), (2, (some 1), 1)], [2, 1, 3, 4, 5]),
   ([false, true, false, true, false, true, false, true, false, false, false, true, true], [(2, none, 4), (4, (some 2), 2), (2, (some 4), 4)], [2, 3, 1, 5]),
   ([false, false, true, true, true, false, true, true, true, true, false, false, false], [(2, none, 1), (1, (some 2), 0), (0, (some 1), 2), (2, (some 0), 1)], [2, 4, 5]),
   ([false, true, false, true, false, true, true, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 4), (4, (some 3), 2), (2, (some 4), 4)], [2, 4, 3, 0, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 4), (4, (some 2), 3), (3, (some 4), 4)], [2, 4, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 2), (2, (some 4), 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 2), (2, (some 1), 4)], [2, 4, 3, 0, 5]),
   ([true, false, true, false, true, true, false, true, false, true, true, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 0), (0, (some 4), 2), (2, (some 0), 0)], [2, 0, 4, 3, 1, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 3), (3, (some 4), 4)], [2, 4, 0, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 3), (3, (some 4), 2), (2, (some 3), 4), (4, (some 2), 3)], [2, 4, 0, 5]),
   ([false, true, false, false, true, true, false, true, false, false, true, false, true], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 4), (4, (some 0), 3), (3, (some 4), 2), (2, (some 3), 3)], [2, 3, 1, 5]),
   ([true, false, true, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 2), (2, (some 4), 4), (4, (some 2), 0), (0, (some 4), 4)], [2, 4, 3, 1, 5]),
   ([true, false, true, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 2), (2, (some 4), 0)], [2, 4, 3, 1, 5]),
   ([true, true, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 0), (0, (some 4), 3), (3, (some 0), 4), (4, (some 3), 0)], [2, 4, 3, 1, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 2), (2, (some 4), 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4)], [2, 4, 3, 0, 5]),
   ([false, false, true, true, true, true, true, true, true, true, false, false, false], [(2, none, 0), (0, (some 2), 1), (1, (some 0), 0), (0, (some 1), 1)], [2, 4, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 4), (4, (some 3), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 3)], [2, 4, 3, 1, 5]),
   ([true, true, true, false, false, true, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 2), (2, (some 3), 4)], [2, 4, 0, 5]),
   ([true, false, true, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 2), (2, (some 4), 4), (4, (some 2), 0), (0, (some 4), 2), (2, (some 0), 4)], [2, 4, 3, 1, 5]),
   ([true, true, false, true, false, true, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 3), (3, (some 2), 4)], [2, 3, 0, 5]),
   ([true, true, true, false, false, false, true, true, true, false, false, false, true], [(2, none, 1), (1, (some 2), 2), (2, (some 1), 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 4)], [2, 4, 0, 5]),
   ([false, true, false, true, false, true, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 4)], [2, 4, 3, 0, 5]),
   ([true, false, true, true, true, true, true, false, false, false, false, false, true], [(2, none, 0), (0, (some 2), 2), (2, (some 0), 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 4)], [2, 4, 1, 5]),
   ([true, true, false, true, false, true, false, false, true, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4)], [2, 3, 0, 5]),
   ([true, true, true, false, false, false, false, true, true, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 1), (1, (some 2), 3), (3, (some 1), 4)], [2, 4, 0, 5]),
   ([false, true, true, true, false, false, true, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 4), (4, (some 3), 2), (2, (some 4), 1)], [2, 1, 0, 5]),
   ([true, true, true, false, false, false, false, true, true, true, true, false, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 1), (1, (some 3), 3)], [2, 1, 3, 4, 5]),
   ([false, true, true, true, false, false, true, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 4), (4, (some 3), 3)], [2, 1, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 2), (2, (some 4), 4)], [2, 4, 3, 1, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 3)], [2, 4, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 2), (2, (some 4), 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 1)], [2, 4, 3, 0, 5]),
   ([false, true, true, true, false, false, true, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 4), (4, (some 3), 2), (2, (some 4), 4)], [2, 1, 5]),
   ([true, false, false, true, true, true, true, false, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 2), (2, (some 0), 4)], [2, 4, 1, 5]),
   ([true, false, false, true, true, true, true, false, false, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 0), (0, (some 2), 3), (3, (some 0), 4)], [2, 4, 1, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 1), (1, (some 4), 2), (2, (some 1), 4), (4, (some 2), 1)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 1), (1, (some 4), 2), (2, (some 1), 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 4)], [2, 4, 3, 0, 5]),
   ([false, true, true, true, false, true, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 3), (3, (some 2), 1)], [2, 4, 1, 0, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 2), (2, (some 4), 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4)], [2, 4, 3, 1, 5]),
   ([false, true, false, true, false, true, true, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 4), (4, (some 3), 3)], [2, 4, 3, 0, 5]),
   ([true, false, false, true, true, true, true, false, false, false, false, false, true], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 3), (3, (some 0), 4), (4, (some 3), 2), (2, (some 4), 0), (0, (some 2), 3)], [2, 4, 1, 5]),
   ([true, false, false, true, true, true, true, false, false, false, false, false, true], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 2), (2, (some 0), 0), (0, (some 2), 3), (3, (some 0), 4), (4, (some 3), 2), (2, (some 4), 0)], [2, 4, 1, 5]),
   ([true, true, false, false, true, false, true, true, false, false, false, false, true], [(2, none, 3), (3, (some 2), 0), (0, (some 3), 4), (4, (some 0), 3), (3, (some 4), 0)], [2, 1, 5]),
   ([true, true, false, false, true, false, true, true, false, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 0), (0, (some 4), 3), (3, (some 0), 4)], [2, 1, 5]),
   ([false, true, true, true, false, true, false, false, true, false, false, false, true], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 4)], [2, 4, 1, 0, 5]),
   ([true, false, false, false, true, false, false, true, true, false, true, true, false], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 3), (3, (some 1), 0), (0, (some 3), 2), (2, (some 0), 1), (1, (some 2), 3)], [2, 0, 4, 5]),
   ([false, true, true, true, false, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 4), (4, (some 3), 2), (2, (some 4), 4)], [2, 4, 3, 1, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 4), (4, (some 3), 0), (0, (some 4), 2), (2, (some 0), 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 2), (2, (some 4), 4)], [2, 4, 3, 1, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 2), (2, (some 4), 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 2), (2, (some 0), 4)], [2, 4, 3, 1, 5]),
   ([true, false, false, true, true, false, false, true, true, true, false, true, false], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 0), (0, (some 3), 3), (3, (some 0), 1), (1, (some 3), 2), (2, (some 1), 0), (0, (some 2), 3)], [2, 4, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 4)], [2, 4, 3, 0, 5]),
   ([false, true, false, false, true, true, true, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 3)], [2, 4, 0, 1, 5]),
   ([true, true, false, false, true, false, true, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 3)], [2, 1, 5]),
   ([true, true, false, false, true, true, false, false, false, false, true, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 0), (0, (some 4), 3), (3, (some 0), 2), (2, (some 3), 3)], [2, 3, 1, 5]),
   ([true, false, true, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 1), (1, (some 4), 2), (2, (some 1), 4), (4, (some 2), 1)], [2, 0, 5]),
   ([false, false, true, true, false, true, true, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 4), (4, (some 3), 3)], [2, 0, 5]),
   ([true, true, false, true, false, false, true, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 2), (2, (some 4), 4), (4, (some 2), 1), (1, (some 4), 2), (2, (some 1), 4)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, true, false, false, true, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 1), (1, (some 4), 3), (3, (some 1), 2), (2, (some 3), 4), (4, (some 2), 1)], [2, 3, 0, 5]),
   ([true, true, false, true, false, true, false, false, true, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 2), (2, (some 3), 4)], [2, 3, 0, 5]),
   ([true, false, false, true, true, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 2), (2, (some 0), 4)], [2, 4, 3, 1, 5]),
   ([false, true, true, true, false, true, true, false, false, false, true, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 3), (3, (some 4), 2), (2, (some 3), 3)], [2, 3, 4, 1, 5]),
   ([true, true, false, true, false, true, false, false, true, true, false, true, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 4), (4, (some 1), 2), (2, (some 4), 4)], [2, 4, 1, 3, 0, 5]),
   ([true, true, false, true, false, true, false, false, true, true, false, true, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 4), (4, (some 1), 1)], [2, 4, 1, 3, 0, 5]),
   ([false, true, true, true, false, true, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 3)], [2, 4, 1, 0, 5]),
   ([false, true, true, true, false, true, true, false, false, false, false, true, true], [(2, none, 3), (3, (some 2), 2), (2, (some 3), 4), (4, (some 2), 2), (2, (some 4), 4)], [2, 4, 1, 5]),
   ([false, true, true, true, false, true, true, false, false, false, false, true, true], [(2, none, 3), (3, (some 2), 2), (2, (some 3), 4), (4, (some 2), 2), (2, (some 4), 3)], [2, 4, 1, 5]),
   ([true, true, false, false, true, false, true, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 0), (0, (some 4), 3), (3, (some 0), 4), (4, (some 3), 0)], [2, 1, 5]),
   ([false, true, true, true, false, true, true, false, false, false, false, true, true], [(2, none, 4), (4, (some 2), 2), (2, (some 4), 3), (3, (some 2), 2), (2, (some 3), 3)], [2, 4, 1, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 3), (3, (some 4), 0), (0, (some 3), 2), (2, (some 0), 4), (4, (some 2), 3)], [2, 4, 3, 1, 5]),
   ([true, true, false, true, false, false, true, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 2), (2, (some 4), 1)], [2, 4, 3, 0, 5]),
   ([false, true, false, true, false, true, false, false, true, false, true, false, true], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 4), (4, (some 1), 3), (3, (some 4), 2), (2, (some 3), 3)], [2, 3, 0, 5]),
   ([false, true, false, true, false, true, false, false, true, false, true, false, true], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 4), (4, (some 1), 3), (3, (some 4), 1)], [2, 3, 0, 5]),
   ([true, true, false, false, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 1), (1, (some 2), 3)], [2, 4, 0, 5]),
   ([true, true, false, false, true, true, true, false, false, true, false, false, true], [(2, none, 4), (4, (some 2), 0), (0, (some 4), 3), (3, (some 0), 4), (4, (some 3), 2), (2, (some 4), 4)], [2, 4, 1, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 1), (1, (some 2), 4), (4, (some 1), 2)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, true, true, true, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 1), (1, (some 2), 2), (2, (some 1), 1)], [2, 3, 0, 5]),
   ([true, false, true, true, true, true, true, false, false, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 0), (0, (some 2), 2), (2, (some 0), 0)], [2, 4, 1, 5]),
   ([false, false, true, true, false, true, true, true, false, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 4), (4, (some 3), 2), (2, (some 4), 3), (3, (some 2), 4)], [2, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 2), (2, (some 4), 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 2)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 4), (4, (some 2), 1), (1, (some 4), 3)], [2, 4, 3, 0, 5]),
   ([false, true, false, false, true, true, true, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 2), (2, (some 4), 4)], [2, 4, 0, 1, 5]),
   ([true, true, false, true, false, false, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 2), (2, (some 1), 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 2)], [2, 3, 0, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 2), (2, (some 0), 0), (0, (some 2), 4), (4, (some 0), 2), (2, (some 4), 0)], [2, 4, 3, 1, 5]),
   ([true, false, false, true, true, true, true, false, false, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 2), (2, (some 0), 3), (3, (some 2), 0)], [2, 4, 1, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 2), (2, (some 4), 0), (0, (some 2), 3), (3, (some 0), 4), (4, (some 3), 0), (0, (some 4), 2), (2, (some 0), 0)], [2, 4, 3, 1, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 2), (2, (some 1), 1), (1, (some 2), 4), (4, (some 1), 2), (2, (some 4), 1)], [2, 4, 3, 0, 5]),
   ([true, true, false, false, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 2), (2, (some 1), 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 1)], [2, 4, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 2), (2, (some 1), 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 4)], [2, 4, 3, 0, 5]),
   ([true, true, true, false, false, false, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 2), (2, (some 1), 3), (3, (some 2), 1), (1, (some 3), 2)], [2, 4, 0, 5]),
   ([true, true, true, false, false, true, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 3), (3, (some 2), 4)], [2, 4, 0, 5]),
   ([true, false, true, true, true, true, false, true, false, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 0), (0, (some 2), 2), (2, (some 0), 0)], [2, 3, 1, 5]),
   ([true, false, true, true, false, false, false, false, true, false, true, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 4)], [2, 0, 5]),
   ([true, false, true, true, false, false, false, false, true, false, true, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 2), (2, (some 1), 3), (3, (some 2), 1)], [2, 0, 5]),
   ([false, true, true, true, false, true, true, false, false, false, false, true, true], [(2, none, 4), (4, (some 2), 2), (2, (some 4), 3), (3, (some 2), 2), (2, (some 3), 4)], [2, 4, 1, 5]),
   ([true, true, true, false, false, true, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 1)], [2, 4, 0, 5]),
   ([false, false, true, false, true, true, true, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 3), (3, (some 4), 4), (4, (some 3), 3)], [2, 0, 1, 5]),
   ([true, true, true, false, false, true, false, false, true, false, true, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 1), (1, (some 4), 3), (3, (some 1), 2), (2, (some 3), 3)], [2, 3, 4, 0, 5]),
   ([true, true, true, false, false, true, false, false, true, false, true, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 1), (1, (some 4), 3), (3, (some 1), 4)], [2, 3, 4, 0, 5]),
   ([false, false, true, false, true, true, true, true, false, false, true, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 3), (3, (some 4), 2), (2, (some 3), 0)], [2, 0, 1, 5]),
   ([true, true, false, false, true, true, false, false, false, false, true, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 0), (0, (some 4), 3), (3, (some 0), 4)], [2, 3, 1, 5]),
   ([false, true, false, true, false, true, false, false, true, false, false, true, true], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 3)], [2, 4, 1, 0, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, true, true], [(2, none, 3), (3, (some 2), 2), (2, (some 3), 4), (4, (some 2), 2), (2, (some 4), 3)], [2, 4, 0, 5]),
   ([true, false, true, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 1), (1, (some 4), 3)], [2, 0, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, true, true], [(2, none, 3), (3, (some 2), 2), (2, (some 3), 4), (4, (some 2), 2), (2, (some 4), 4)], [2, 4, 0, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 3), (3, (some 4), 0), (0, (some 3), 4)], [2, 4, 3, 1, 5]),
   ([false, true, true, true, false, false, true, true, false, false, true, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 3), (3, (some 4), 4)], [2, 1, 5]),
   ([true, false, false, false, true, false, true, true, false, true, true, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 3), (3, (some 4), 0), (0, (some 3), 4)], [2, 1, 5]),
   ([true, true, false, true, false, false, true, false, true, true, true, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 1), (1, (some 4), 4)], [2, 1, 4, 3, 0, 5]),
   ([true, true, false, false, true, true, false, true, false, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 3)], [2, 3, 1, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, true, true], [(2, none, 4), (4, (some 2), 2), (2, (some 4), 3), (3, (some 2), 2), (2, (some 3), 4)], [2, 4, 0, 5]),
   ([true, true, false, true, false, true, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 2), (2, (some 3), 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 3)], [2, 3, 0, 5]),
   ([true, true, false, true, false, true, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 3)], [2, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 1), (1, (some 4), 2), (2, (some 1), 4)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 1), (1, (some 4), 2), (2, (some 1), 1)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 2), (2, (some 1), 1), (1, (some 2), 4), (4, (some 1), 2), (2, (some 4), 1)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 2), (2, (some 1), 4)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 2), (2, (some 1), 4)], [2, 4, 3, 0, 5]),
   ([false, false, true, false, true, true, true, true, false, false, false, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 3), (3, (some 4), 2), (2, (some 3), 3), (3, (some 2), 4), (4, (some 3), 2), (2, (some 4), 3)], [2, 0, 1, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 2), (2, (some 1), 1)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 2), (2, (some 1), 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 4)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 2), (2, (some 1), 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 1)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 2), (2, (some 1), 4), (4, (some 2), 1), (1, (some 4), 2)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 1), (1, (some 4), 3)], [2, 4, 3, 0, 5]),
   ([false, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 1)], [2, 4, 3, 0, 5]),
   ([false, true, true, true, false, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 4), (4, (some 3), 3)], [2, 4, 3, 1, 5]),
   ([false, true, true, true, false, true, false, false, true, false, false, false, true], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 4), (4, (some 2), 3), (3, (some 4), 1)], [2, 4, 1, 0, 5]),
   ([true, false, true, false, true, true, false, true, false, true, true, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 0), (0, (some 4), 4)], [2, 0, 4, 3, 1, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 1), (1, (some 2), 4)], [2, 4, 3, 0, 5]),
   ([false, true, true, true, false, true, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 3), (3, (some 2), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 3)], [2, 4, 1, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 2), (2, (some 4), 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 1), (1, (some 4), 3)], [2, 4, 3, 0, 5]),
   ([false, true, true, true, false, true, true, false, false, false, true, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 3), (3, (some 4), 4)], [2, 3, 4, 1, 5]),
   ([true, true, false, true, false, true, false, false, true, false, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 2), (2, (some 3), 3), (3, (some 2), 4), (4, (some 3), 1)], [2, 3, 0, 5]),
   ([true, true, false, true, false, true, false, false, true, false, false, false, true], [(2, none, 3), (3, (some 2), 4), (4, (some 3), 1), (1, (some 4), 3), (3, (some 1), 4)], [2, 3, 0, 5]),
   ([true, true, false, false, true, true, false, true, false, true, false, true, true], [(2, none, 4), (4, (some 2), 0), (0, (some 4), 4), (4, (some 0), 0)], [2, 4, 0, 3, 1, 5]),
   ([true, true, false, false, true, true, false, true, false, true, false, true, true], [(2, none, 4), (4, (some 2), 0), (0, (some 4), 4), (4, (some 0), 2), (2, (some 4), 4)], [2, 4, 0, 3, 1, 5]),
   ([true, false, true, true, false, true, false, false, true, false, false, false, true], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 4), (4, (some 1), 3), (3, (some 4), 1)], [2, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 2), (2, (some 1), 4), (4, (some 2), 3)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 3)], [2, 4, 3, 0, 5]),
   ([true, true, true, false, false, false, false, true, true, false, false, false, true], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 2), (2, (some 1), 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 1)], [2, 4, 0, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 4), (4, (some 3), 0), (0, (some 4), 3)], [2, 4, 3, 1, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 3), (3, (some 0), 4), (4, (some 3), 0), (0, (some 4), 2), (2, (some 0), 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 3)], [2, 4, 3, 1, 5]),
   ([true, true, true, false, false, false, true, true, true, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 1), (1, (some 2), 2), (2, (some 1), 1)], [2, 4, 0, 5]),
   ([true, true, true, false, false, false, true, true, true, false, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 2), (2, (some 3), 1), (1, (some 2), 2), (2, (some 1), 4)], [2, 4, 0, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 2), (2, (some 4), 0), (0, (some 2), 4)], [2, 4, 3, 1, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 2), (2, (some 4), 0), (0, (some 2), 3), (3, (some 0), 4), (4, (some 3), 0), (0, (some 4), 3)], [2, 4, 3, 1, 5]),
   ([true, false, false, false, true, true, false, true, false, true, false, false, true], [(2, none, 4), (4, (some 2), 3), (3, (some 4), 0), (0, (some 3), 4), (4, (some 0), 2), (2, (some 4), 0), (0, (some 2), 3), (3, (some 0), 4), (4, (some 3), 0), (0, (some 4), 2), (2, (some 0), 4)], [2, 4, 3, 1, 5]),
   ([true, false, true, true, false, false, false, false, true, false, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 2), (2, (some 3), 4), (4, (some 2), 1), (1, (some 4), 2), (2, (some 1), 3), (3, (some 2), 1), (1, (some 3), 4)], [2, 0, 5]),
   ([true, false, true, true, false, false, false, false, true, false, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 2), (2, (some 3), 4), (4, (some 2), 1), (1, (some 4), 2), (2, (some 1), 3), (3, (some 2), 1), (1, (some 3), 2)], [2, 0, 5]),
   ([true, false, true, true, false, false, false, false, true, false, false, false, true], [(2, none, 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 2), (2, (some 3), 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 1)], [2, 0, 5]),
   ([true, true, false, false, true, true, true, false, false, true, false, false, true], [(2, none, 4), (4, (some 2), 0), (0, (some 4), 3), (3, (some 0), 4), (4, (some 3), 0)], [2, 4, 1, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 1), (1, (some 2), 3), (3, (some 1), 4), (4, (some 3), 1), (1, (some 4), 2), (2, (some 1), 4), (4, (some 2), 3), (3, (some 4), 1), (1, (some 3), 4), (4, (some 1), 3)], [2, 4, 3, 0, 5]),
   ([true, true, true, false, false, false, false, true, true, false, false, false, true], [(2, none, 3), (3, (some 2), 1), (1, (some 3), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 1), (1, (some 2), 3)], [2, 4, 0, 5]),
   ([false, false, true, false, true, true, true, true, false, true, false, false, true], [(2, none, 0), (0, (some 2), 4), (4, (some 0), 3), (3, (some 4), 4), (4, (some 3), 2), (2, (some 4), 0)], [2, 0, 1, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 2), (2, (some 1), 4)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 1)], [2, 4, 3, 0, 5]),
   ([true, true, false, true, false, false, false, false, true, true, false, false, true], [(2, none, 4), (4, (some 2), 1), (1, (some 4), 3), (3, (some 1), 4), (4, (some 3), 2), (2, (some 4), 1), (1, (some 2), 4), (4, (some 1), 3), (3, (some 4), 1), (1, (some 3), 4)], [2, 4, 3, 0, 5]),
   ([false, false, false, true, true, false, true, false, true, false, true, true, false], [(2, none, 1), (1, (some 2), 0), (0, (some 1), 3), (3, (some 0), 2), (2, (some 3), 0), (0, (some 2), 3)], [2, 1, 4, 5]),
   ([false, true, true, false, false, true, true, true, false, false, false, true, true], [(2, none, 4), (4, (some 2), 2), (2, (some 4), 3), (3, (some 2), 2), (2, (some 3), 3)], [2, 4, 0, 5])]

def T0 : CTree :=
(CTree.node 166 [(731, false), (340, true), (347, false), (797, true), (803, true), (1125, true), (1132, false), (659, true), (1089, false), (1090, false), (412, false), (413, false), (551, true)]
 (CTree.node 83 [(327, true)]
 (CTree.node 41 [(731, false), (743, true), (730, true)]
 (CTree.node 20 [(544, false), (563, false), (545, true)]
 (CTree.node 10 [(328, false), (347, false), (329, true)]
 (CTree.node 5 [(119, false), (125, true), (117, true)]
 (CTree.node 2 [(83, false), (95, true), (82, true)]
 (CTree.node 1 [(82, false), (95, false), (83, true)]
 (CTree.node 0 [(45, false), (52, false), (46, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 4 [(118, false), (124, true), (117, true)]
 (CTree.node 3 [(117, false), (125, false), (119, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 8 [(160, false), (167, false), (161, true)]
 (CTree.node 7 [(125, false), (131, true), (124, true)]
 (CTree.node 6 [(119, false), (131, true), (118, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 9 [(255, false), (268, false), (256, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 15 [(508, false), (514, true), (506, true)]
 (CTree.node 13 [(377, false), (383, true), (376, true)]
 (CTree.node 12 [(364, false), (376, true), (363, true)]
 (CTree.node 11 [(329, false), (347, true), (328, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 14 [(412, false), (419, false), (413, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 18 [(542, false), (550, false), (544, true)]
 (CTree.node 17 [(509, false), (527, true), (508, true)]
 (CTree.node 16 [(509, false), (515, true), (506, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 19 [(544, false), (550, true), (542, true)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 31 [(652, false), (671, false), (653, true)]
 (CTree.node 26 [(616, false), (622, true), (614, true)]
 (CTree.node 23 [(551, false), (563, true), (550, true)]
 (CTree.node 22 [(550, false), (563, false), (551, true)]
 (CTree.node 21 [(545, false), (551, true), (542, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 25 [(614, false), (623, false), (617, true)]
 (CTree.node 24 [(614, false), (622, false), (616, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 29 [(622, false), (635, false), (623, true)]
 (CTree.node 28 [(617, false), (635, true), (616, true)]
 (CTree.node 27 [(616, false), (635, false), (617, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 30 [(623, false), (635, true), (622, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 36 [(724, false), (730, true), (722, true)]
 (CTree.node 34 [(722, false), (730, false), (724, true)]
 (CTree.node 33 [(659, false), (671, true), (658, true)]
 (CTree.node 32 [(653, false), (671, true), (652, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 35 [(722, false), (731, false), (725, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 39 [(725, false), (743, true), (724, true)]
 (CTree.node 38 [(725, false), (731, true), (722, true)]
 (CTree.node 37 [(724, false), (743, false), (725, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 40 [(730, false), (743, false), (731, true)]
 CTree.leaf
 CTree.leaf)))))
 (CTree.node 62 [(1053, false), (1060, false), (1054, true)]
 (CTree.node 52 [(830, false), (839, false), (833, true)]
 (CTree.node 47 [(794, false), (801, false), (795, true)]
 (CTree.node 44 [(761, false), (767, true), (758, true)]
 (CTree.node 43 [(759, false), (765, true), (758, true)]
 (CTree.node 42 [(758, false), (765, false), (759, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 46 [(767, false), (773, true), (765, true)]
 (CTree.node 45 [(765, false), (773, false), (767, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 50 [(801, false), (795, true), (794, false)]
 (CTree.node 49 [(797, false), (809, true), (795, true)]
 (CTree.node 48 [(795, false), (809, false), (797, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 51 [(801, false), (809, false), (803, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 57 [(905, false), (911, true), (902, true)]
 (CTree.node 55 [(902, false), (911, false), (905, true)]
 (CTree.node 54 [(902, false), (909, false), (903, true)]
 (CTree.node 53 [(833, false), (839, true), (830, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 56 [(903, false), (909, true), (902, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 60 [(911, false), (917, true), (909, true)]
 (CTree.node 59 [(902, true), (903, false), (909, true)]
 (CTree.node 58 [(905, false), (917, true), (903, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 61 [(1011, false), (1024, false), (1012, true)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 73 [(1126, false), (1132, true), (1125, true)]
 (CTree.node 68 [(1118, false), (1125, false), (1119, true)]
 (CTree.node 65 [(1084, false), (1096, true), (1083, true)]
 (CTree.node 64 [(1084, false), (1090, true), (1082, true)]
 (CTree.node 63 [(1082, false), (1090, false), (1084, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 67 [(1090, false), (1096, true), (1089, true)]
 (CTree.node 66 [(1082, true), (1083, false), (1089, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 71 [(1119, false), (1132, false), (1120, true)]
 (CTree.node 70 [(1119, false), (1125, true), (1118, true)]
 (CTree.node 69 [(1118, false), (1126, false), (1120, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 72 [(1120, false), (1132, true), (1119, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 78 [(724, true), (837, false), (801, false)]
 (CTree.node 76 [(837, true)]
 (CTree.node 75 [(88, false)]
 (CTree.node 74 [(81, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 77 [(340, false)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 81 [(88, true), (758, false), (124, false)]
 (CTree.node 80 [(724, true), (743, false), (831, false), (124, true), (759, true), (616, false), (617, false), (88, true)]
 (CTree.node 79 [(845, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 82 [(743, false), (635, false)]
 CTree.leaf
 CTree.leaf))))))
 (CTree.node 125 [(730, true), (837, false), (376, false), (377, false), (550, false), (340, true), (347, false), (801, true), (622, false)]
 (CTree.node 104 [(831, true)]
 (CTree.node 94 [(837, false), (364, true), (801, true)]
 (CTree.node 89 [(830, false), (831, false), (118, false), (119, false), (256, true), (795, true), (801, true)]
 (CTree.node 86 [(81, false), (256, false), (45, false)]
 (CTree.node 85 [(81, false), (256, false), (45, true)]
 (CTree.node 84 [(722, false), (506, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 88 [(724, true), (730, true), (837, false), (839, false), (376, false), (542, false), (544, false), (506, false), (508, false)]
 (CTree.node 87 [(730, true), (622, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 92 [(327, false), (46, false), (255, true)]
 (CTree.node 91 [(830, false), (831, false), (833, false), (118, false), (256, true), (795, true), (801, true), (809, false)]
 (CTree.node 90 [(724, true), (743, false), (831, false), (124, false), (508, false), (509, false), (88, true), (759, true), (616, false), (617, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 93 [(837, false), (383, false), (801, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 99 [(88, true), (761, false), (124, false)]
 (CTree.node 97 [(830, true), (837, false), (839, false), (364, false), (46, true), (759, true), (765, true), (773, false)]
 (CTree.node 96 [(340, true), (794, true), (376, false)]
 (CTree.node 95 [(724, false), (508, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 98 [(88, true), (761, false), (124, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 102 [(722, true), (730, false), (327, false), (45, true), (506, false), (508, false), (81, false), (255, true), (542, false), (544, false)]
 (CTree.node 101 [(730, false), (550, false)]
 (CTree.node 100 [(327, false), (46, false), (255, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 103 [(722, true), (730, false), (327, false), (45, false), (255, true), (542, false), (544, false), (81, false)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 115 [(724, false), (88, true), (95, false), (759, true), (616, true), (831, false), (124, false), (125, false), (508, true)]
 (CTree.node 110 [(830, true), (837, false), (839, false), (364, false), (46, true), (758, true), (765, false), (767, false)]
 (CTree.node 107 [(725, true), (743, true), (1096, true), (917, false), (616, true), (635, false), (845, true), (1132, false), (652, true), (671, false)]
 (CTree.node 106 [(89, false)]
 (CTree.node 105 [(837, false), (364, true), (801, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 109 [(831, false), (131, false), (759, true)]
 (CTree.node 108 [(831, false), (131, false), (759, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 113 [(724, false), (88, true), (95, false), (759, false), (124, false), (125, false), (508, true), (831, false)]
 (CTree.node 112 [(722, true), (340, true), (376, true)]
 (CTree.node 111 [(730, false), (327, false), (255, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 114 [(724, false), (88, true), (95, false), (759, true), (616, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 120 [(722, true), (340, true), (794, false), (124, false), (125, false), (506, true)]
 (CTree.node 118 [(831, false), (118, true), (759, true)]
 (CTree.node 117 [(831, false), (118, true), (759, false)]
 (CTree.node 116 [(327, false), (328, false), (46, true), (758, true), (767, false), (363, true), (376, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 119 [(743, true), (1096, true), (903, true), (917, false), (635, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 123 [(731, false), (551, false)]
 (CTree.node 122 [(724, true), (831, false), (124, false), (125, false), (508, false), (88, true), (95, false), (759, true), (616, false)]
 (CTree.node 121 [(724, true), (831, false), (124, false), (125, false), (508, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 124 [(722, true), (730, false), (340, true), (347, false), (801, true), (614, false), (616, false), (506, false), (508, false)]
 CTree.leaf
 CTree.leaf)))))
 (CTree.node 146 [(81, false), (82, false), (83, false), (256, true), (794, false), (117, true), (124, false), (125, false)]
 (CTree.node 136 [(328, true), (340, true), (794, false), (118, false), (119, false), (255, true), (268, false)]
 (CTree.node 131 [(722, false), (724, false), (88, true), (95, false), (759, true), (614, true), (622, false), (542, true), (550, false)]
 (CTree.node 128 [(81, false), (82, false), (256, true), (794, false), (797, false), (117, false), (118, false)]
 (CTree.node 127 [(81, false), (82, false), (256, true), (794, false), (797, false), (117, true), (124, false)]
 (CTree.node 126 [(724, true), (730, true), (837, false), (376, false), (542, true), (550, false), (340, true), (801, true), (614, true), (622, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 130 [(82, true), (88, true), (758, true), (767, false), (364, false), (45, true), (52, false)]
 (CTree.node 129 [(722, false), (724, false), (81, false), (255, false), (45, true), (506, true), (514, false), (327, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 134 [(722, false), (724, false), (88, true), (759, false), (124, false), (508, true), (514, true), (831, false)]
 (CTree.node 133 [(340, true), (794, true), (376, true)]
 (CTree.node 132 [(722, false), (724, false), (81, false), (255, true), (542, true), (550, false), (327, false), (45, true), (506, true), (514, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 135 [(730, false), (340, true), (347, false), (801, true), (622, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 141 [(722, true), (730, false), (340, true), (801, true), (614, true), (622, false)]
 (CTree.node 139 [(837, false), (383, false), (801, false)]
 (CTree.node 138 [(830, true), (837, false), (364, false), (365, false), (46, true), (758, true), (765, false)]
 (CTree.node 137 [(730, false), (340, true), (347, false), (801, false), (376, false), (377, false), (550, true), (837, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 140 [(830, false), (831, false), (118, false), (119, false), (256, true), (794, false), (795, false)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 144 [(82, true), (88, true), (758, true), (767, false), (364, false), (46, true), (52, true)]
 (CTree.node 143 [(341, false)]
 (CTree.node 142 [(722, true), (730, false), (340, true), (801, true), (616, true), (622, true), (837, false), (376, false), (544, true), (550, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 145 [(730, true), (830, true), (837, false), (376, true), (795, true), (801, true), (622, false), (340, true)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 156 [(328, true), (340, true), (794, false), (118, false), (119, false), (256, true), (268, true)]
 (CTree.node 151 [(724, true), (743, false), (845, true), (1132, false), (652, true), (671, false)]
 (CTree.node 149 [(830, true), (837, false), (364, false), (365, false), (46, true), (759, true), (765, true)]
 (CTree.node 148 [(743, false), (831, false), (759, false)]
 (CTree.node 147 [(743, true), (1084, true), (1096, true), (917, true), (1119, true), (1132, false), (671, false), (845, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 150 [(88, true), (758, false), (124, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 154 [(743, true), (1089, false), (1090, false), (419, false), (797, true), (803, true), (809, true), (1125, false), (1126, false)]
 (CTree.node 153 [(725, false), (509, false)]
 (CTree.node 152 [(743, false), (845, true), (1125, true), (1132, false), (671, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 155 [(724, false), (725, false), (81, false), (82, false), (256, true), (794, false), (795, false), (117, true), (124, false), (508, true), (527, false), (830, false), (831, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 161 [(722, false), (88, true), (95, false), (758, true), (376, false), (542, false)]
 (CTree.node 159 [(830, false), (831, false), (833, false), (118, false), (256, true), (794, false), (795, false), (797, false)]
 (CTree.node 158 [(730, false), (340, true), (801, true), (809, false), (622, false)]
 (CTree.node 157 [(730, false), (340, true), (347, false), (801, true), (622, true), (837, false), (376, false), (377, false), (550, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 160 [(722, false), (88, true), (124, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 164 [(730, true), (837, false), (839, false), (376, false), (550, true)]
 (CTree.node 163 [(743, true), (1084, true), (1096, true), (917, false), (635, true)]
 (CTree.node 162 [(1096, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 165 [(743, true), (1084, true), (1096, true), (917, false), (635, false), (845, true), (1119, true), (1132, false), (671, false)]
 CTree.leaf
 CTree.leaf)))))))
 (CTree.node 250 [(731, true), (743, true), (1096, true), (903, true), (917, false), (622, false), (623, false), (550, false), (551, false)]
 (CTree.node 208 [(725, true), (1090, true), (1096, true), (905, false), (124, false), (509, true)]
 (CTree.node 187 [(725, false), (89, true), (1011, true), (1024, false), (653, true), (1083, false), (1084, false), (161, true)]
 (CTree.node 177 [(340, true), (803, false), (376, false)]
 (CTree.node 172 [(341, true), (1054, false), (413, false)]
 (CTree.node 169 [(743, false), (845, true), (1119, true), (1132, false), (671, true), (1084, true), (1096, true), (917, false), (635, true)]
 (CTree.node 168 [(731, false), (327, false), (328, false), (46, true), (758, true), (363, false), (364, false)]
 (CTree.node 167 [(830, false), (831, false), (833, false), (119, true), (131, true), (1012, true), (902, false), (903, false), (905, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 171 [(730, false), (340, true), (801, true), (809, false), (622, true), (837, false), (839, false), (376, false), (550, true)]
 (CTree.node 170 [(1083, false), (1084, false), (167, false), (761, true), (767, true), (1119, true), (1132, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 175 [(81, false), (82, false), (83, false), (256, true), (794, false), (117, false), (118, false), (119, false)]
 (CTree.node 174 [(724, true), (743, false), (831, false), (124, false), (508, true), (527, false)]
 (CTree.node 173 [(730, false), (731, false), (341, true), (1053, true), (1060, false), (659, true), (671, true), (1089, false), (1090, false), (413, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 176 [(724, true), (743, false), (845, true), (1132, false), (653, true), (671, true), (1096, true), (917, false), (617, true), (635, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 182 [(731, false), (341, true), (347, true), (1053, true), (1060, false), (659, true), (1090, true), (1096, true), (902, true), (911, false), (376, false), (377, false), (551, true)]
 (CTree.node 180 [(1096, true), (905, true), (1132, false)]
 (CTree.node 179 [(722, true), (731, false), (327, false), (45, true), (506, true), (515, false)]
 (CTree.node 178 [(743, true), (671, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 181 [(743, false), (845, true), (1119, true), (1132, false), (671, true), (1084, true), (1096, true), (917, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 185 [(743, false), (845, true), (1120, true), (1132, true), (917, false), (635, true), (1084, true), (1096, true)]
 (CTree.node 184 [(743, false), (845, true), (1120, true), (1132, true), (917, true)]
 (CTree.node 183 [(89, true), (1012, false), (161, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 186 [(830, false), (831, false), (833, false), (119, true), (131, true), (1012, true), (903, true), (909, true), (917, false)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 198 [(724, false), (725, false), (509, true), (527, true), (1090, true), (1096, true), (917, false), (617, true), (635, true)]
 (CTree.node 193 [(743, true), (1082, true), (1089, false), (1090, false), (419, false), (801, true), (809, false), (635, true)]
 (CTree.node 190 [(731, false), (341, true), (347, true), (1053, true), (1060, false), (659, true), (1090, true), (1096, true), (902, true), (911, false), (377, true), (383, true)]
 (CTree.node 189 [(1083, false), (1084, false), (167, false), (761, true), (767, true), (1119, false), (1120, false)]
 (CTree.node 188 [(725, false), (89, true), (1011, true), (1024, false), (653, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 192 [(725, false), (88, true), (95, false), (761, true), (767, true), (1120, true), (1132, true), (902, false), (905, false), (125, true), (131, true), (1012, true), (1024, true)]
 (CTree.node 191 [(725, false), (81, false), (45, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 196 [(730, false), (731, false), (551, true), (563, true), (1084, true), (1096, true), (917, false), (623, true), (635, true)]
 (CTree.node 195 [(743, true), (1089, false), (1090, false), (419, false), (797, true), (803, true), (809, true), (1125, true), (1132, false), (671, false), (833, true), (839, true), (845, true)]
 (CTree.node 194 [(725, false), (89, true), (1011, true), (1024, false), (653, true), (1083, false), (1084, false), (161, false), (509, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 197 [(1090, true), (1096, true), (902, true), (911, false), (365, true), (383, true), (1053, true), (1060, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 203 [(731, true), (1096, true), (1132, true)]
 (CTree.node 201 [(731, false), (329, true), (341, true), (1054, true), (1060, true), (1125, true), (1132, false), (659, false)]
 (CTree.node 200 [(730, true), (743, false), (839, true), (845, true), (1119, true), (1132, false), (658, false), (659, false), (340, true), (803, true), (809, true)]
 (CTree.node 199 [(743, false), (833, true), (839, true), (845, true), (1125, true), (1132, false), (671, true), (1089, false), (1090, false), (419, false), (797, true), (803, true), (809, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 202 [(340, true), (803, false), (376, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 206 [(731, false), (341, true), (347, true), (1053, true), (1060, false), (659, true), (1089, false), (1090, false), (412, true), (419, false), (797, true), (803, true), (1125, false), (1126, false)]
 (CTree.node 205 [(743, false), (845, true), (1119, true), (1132, false), (671, false)]
 (CTree.node 204 [(725, true), (1084, true), (1096, true), (902, false), (905, false), (125, true), (131, true), (1011, true), (1024, false), (653, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 207 [(731, true), (1096, true), (1132, false), (659, true)]
 CTree.leaf
 CTree.leaf)))))
 (CTree.node 229 [(722, true), (731, false), (340, true), (347, false), (803, true), (1125, false), (1126, false), (412, false), (413, false), (545, true), (551, true), (1089, false), (1090, false)]
 (CTree.node 219 [(743, false), (837, false), (839, false), (365, true), (383, true), (1053, true), (1060, false), (671, true), (1090, true), (1096, true), (909, true), (917, false), (635, true)]
 (CTree.node 214 [(1096, true), (905, true), (1132, true)]
 (CTree.node 211 [(731, false), (340, true), (347, false), (797, true), (803, true), (1125, false), (1126, false), (412, false), (413, false), (551, true), (1090, true), (1096, true), (902, true), (911, false), (377, true), (383, true), (1053, true), (1060, false), (659, true)]
 (CTree.node 210 [(731, false), (340, true), (347, false), (797, true), (803, true), (1125, false), (1126, false), (412, false), (413, false), (551, true), (1089, false), (1090, false)]
 (CTree.node 209 [(724, true), (743, false), (833, true), (845, true), (1125, true), (1132, false), (652, false), (653, false), (88, true), (761, true), (773, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 213 [(725, false), (89, true), (95, true), (1011, true), (1024, false), (653, true), (1084, true), (1096, true), (902, false), (905, false), (125, true), (131, true)]
 (CTree.node 212 [(743, true), (1090, true), (1096, true), (909, false), (911, false), (365, true), (383, true), (1053, true), (1060, false), (671, false), (837, false), (839, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 217 [(730, true), (743, false), (831, false), (833, false), (131, true), (1012, true), (1024, true), (903, false), (905, false)]
 (CTree.node 216 [(724, true), (743, false), (831, false), (833, false), (124, false), (508, false), (509, false), (88, true), (761, true), (773, true), (1125, true), (1132, false), (652, false), (653, false)]
 (CTree.node 215 [(724, true), (743, false), (831, false), (833, false), (124, true), (761, true), (773, true), (1125, true), (1132, false), (652, false), (653, false), (88, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 218 [(730, true), (743, false), (833, true), (845, true), (1119, false), (1120, false), (167, false), (761, true), (773, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 224 [(722, true), (731, false), (340, true), (794, false), (124, true), (758, true), (376, false), (542, false), (545, false), (88, true)]
 (CTree.node 222 [(725, false), (88, true), (95, false), (761, true), (767, true), (1119, false), (1120, false), (160, false), (161, false), (509, true), (1084, true), (1096, true), (902, false), (905, false), (125, true), (131, true), (1011, true), (1024, false), (653, true)]
 (CTree.node 221 [(1096, true), (911, true), (1132, false)]
 (CTree.node 220 [(724, true), (730, true), (830, true), (837, false), (376, true), (794, false), (795, false), (124, false), (125, false), (506, true), (514, false), (340, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 223 [(725, false), (89, true), (95, true), (1011, true), (1024, false), (653, true), (1084, true), (1096, true), (902, false), (905, false), (124, false), (125, false), (509, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 227 [(731, true), (1084, true), (1096, true), (905, false), (131, true), (1012, true), (1024, true)]
 (CTree.node 226 [(1084, true), (1096, true), (905, false), (119, true), (131, true), (1012, true), (1024, true)]
 (CTree.node 225 [(731, false), (341, true), (347, true), (1054, true), (1060, true), (902, true), (911, false), (377, true), (383, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 228 [(833, true), (839, true), (845, true), (1118, false), (1120, false), (167, false), (759, true), (765, true), (773, false)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 240 [(743, false), (635, true), (1089, true), (671, false)]
 (CTree.node 235 [(845, true), (1126, true), (917, false)]
 (CTree.node 232 [(743, false), (833, true), (839, true), (845, true), (1125, false), (1126, false), (419, false), (795, true), (801, true), (809, false), (635, true), (1089, false), (1090, false)]
 (CTree.node 231 [(731, false), (341, true), (1053, true), (1060, false), (659, true), (1089, false), (1090, false), (413, false), (551, true)]
 (CTree.node 230 [(725, true), (1096, true), (1132, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 234 [(725, true), (1096, true), (902, false), (905, false), (124, false), (509, true)]
 (CTree.node 233 [(743, false), (833, true), (839, true), (845, true), (1125, true), (1132, false), (671, true), (1089, false), (1090, false), (419, false), (795, true), (801, true), (809, false), (635, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 238 [(1090, true), (1096, true), (911, false), (365, true), (383, true), (1054, true), (1060, true)]
 (CTree.node 237 [(1089, false), (419, true), (1053, false)]
 (CTree.node 236 [(1089, false), (419, true), (1053, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 239 [(743, false), (635, true), (1089, true), (671, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 245 [(830, true), (837, false), (839, false), (365, true), (383, true), (1054, true), (903, true), (909, true), (917, false)]
 (CTree.node 243 [(725, false), (89, true), (95, true), (1012, true), (1024, true), (902, false), (905, false), (124, false), (125, false), (509, true), (1084, true), (1096, true)]
 (CTree.node 242 [(743, true), (1089, true), (671, false), (635, false)]
 (CTree.node 241 [(731, true), (1083, false), (1084, false), (167, false), (761, true), (1119, false), (1120, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 244 [(731, false), (341, true), (1053, true), (1060, false), (659, false)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 248 [(1082, false), (1083, false), (1084, false), (167, false), (761, true), (1119, true), (1125, true), (1132, false)]
 (CTree.node 247 [(731, true), (1082, true), (1089, false), (1090, false), (412, true), (419, false), (797, true), (803, true), (1119, true), (1125, true), (1132, false), (659, false), (340, true), (347, false)]
 (CTree.node 246 [(830, true), (837, false), (839, false), (365, true), (383, true), (1054, true), (902, true), (909, false), (911, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 249 [(731, true), (1089, false), (1090, false), (412, true), (419, false), (797, true), (803, true), (1125, true), (1132, false), (659, false), (341, true), (347, true), (1053, true), (1060, false)]
 CTree.leaf
 CTree.leaf))))))
 (CTree.node 292 [(724, false), (725, false), (83, true), (89, true), (1012, true), (1024, true), (917, false), (616, true), (635, false), (845, true), (1119, true), (1132, false), (652, true), (671, false)]
 (CTree.node 271 [(839, true), (845, true), (1118, true), (1126, false), (419, false), (801, true), (809, false)]
 (CTree.node 261 [(731, true), (1082, true), (1089, false), (1090, false), (412, false), (413, false), (551, false), (340, true), (347, false), (797, true), (803, true), (1119, true), (1125, true), (1132, false), (659, false)]
 (CTree.node 256 [(731, true), (743, true), (1089, false), (1090, false), (412, false), (413, false), (550, false), (551, false), (341, true), (347, true), (1054, true), (1060, true), (902, true), (909, false), (911, false), (376, false), (377, false)]
 (CTree.node 253 [(731, false), (341, true), (347, true), (1053, true), (1060, false), (659, true), (1089, false), (1090, false), (412, true), (419, false), (797, true), (803, true), (1125, true), (1132, false)]
 (CTree.node 252 [(725, true), (743, true), (1096, true), (917, true), (1132, false), (652, true), (671, false), (845, true)]
 (CTree.node 251 [(725, true), (743, true), (1090, true), (1096, true), (917, false), (616, false), (617, false), (508, false), (509, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 255 [(1084, true), (1096, true), (905, false), (119, true), (131, true), (1011, true), (1024, false)]
 (CTree.node 254 [(731, false), (340, true), (347, false), (797, true), (803, true), (1125, true), (1132, false), (659, true), (1089, false), (1090, false), (412, true), (419, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 259 [(725, true), (1084, true), (1096, true), (902, false), (905, false), (125, true), (131, true), (1011, true), (1024, false), (653, false), (88, true), (95, false), (761, true), (767, true), (1119, false), (1120, false), (160, false), (161, false), (509, false)]
 (CTree.node 258 [(725, true), (743, true), (1090, true), (1096, true), (903, false), (905, false), (124, false), (508, true), (527, false), (831, false), (833, false)]
 (CTree.node 257 [(725, true), (1084, true), (1096, true), (902, false), (905, false), (124, false), (125, false), (509, false), (89, true), (95, true), (1011, true), (1024, false), (653, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 260 [(731, true), (1089, false), (1090, false), (412, false), (413, false), (551, false), (341, true), (347, true), (1053, true), (1060, false), (659, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 266 [(722, true), (730, false), (341, true), (347, true), (1054, true), (909, false), (911, false), (377, true), (383, true)]
 (CTree.node 264 [(743, true), (1082, true), (1089, false), (1090, false), (419, false), (803, true), (809, true), (1119, true), (1125, true), (1132, false), (671, false), (839, true), (845, true)]
 (CTree.node 263 [(731, true), (743, true), (1082, true), (1089, false), (1090, false), (412, false), (413, false), (550, true), (563, false), (837, false), (839, false), (376, false), (377, false)]
 (CTree.node 262 [(731, true), (1089, false), (1090, false), (412, false), (413, false), (551, false), (341, true), (347, true), (1054, true), (1060, true), (902, true), (911, false), (377, true), (383, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 265 [(725, true), (743, true), (1096, true), (909, true), (917, false), (616, false), (617, false), (508, false), (509, false)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 269 [(743, true), (1082, true), (1089, false), (1090, false), (419, false), (803, true), (809, true), (1118, true), (1125, false), (1126, false)]
 (CTree.node 268 [(743, true), (1089, true), (671, false), (635, true)]
 (CTree.node 267 [(722, true), (730, false), (341, true), (347, true), (1054, true), (909, false), (911, false), (376, false), (377, false), (544, true), (550, true), (837, false), (839, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 270 [(725, false), (83, true), (89, true), (1012, true), (1024, true), (1120, true), (1132, true)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 282 [(341, true), (1054, false), (413, true)]
 (CTree.node 277 [(722, true), (731, false), (340, true), (347, false), (803, true), (1125, false), (1126, false), (412, true), (419, false)]
 (CTree.node 274 [(833, true), (839, true), (845, true), (1118, false), (1120, false), (167, false), (761, true), (767, true), (773, true)]
 (CTree.node 273 [(724, false), (83, true), (89, true), (1012, true), (917, false), (616, false)]
 (CTree.node 272 [(839, true), (845, true), (1118, true), (1126, false), (419, false), (803, true), (809, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 276 [(743, false), (635, true), (1083, true), (671, false)]
 (CTree.node 275 [(743, false), (830, true), (837, false), (365, true), (383, true), (1053, true), (671, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 280 [(730, true), (845, true), (917, true)]
 (CTree.node 279 [(725, false), (89, true), (95, true), (1012, true), (1024, true), (902, false), (905, false), (125, true), (131, true)]
 (CTree.node 278 [(743, false), (635, true), (1083, true), (671, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 281 [(722, false), (89, true), (95, true), (1012, true), (905, false), (125, true), (131, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 287 [(731, true), (1090, true), (1096, true), (902, true), (911, false), (377, true), (383, true), (1053, true), (1060, false), (659, false), (340, true), (347, false), (797, true), (803, true), (1125, false), (1126, false), (412, false), (413, false), (551, true)]
 (CTree.node 285 [(743, true), (1089, false), (1090, false), (419, false), (795, true), (801, true), (809, false), (635, false), (833, true), (839, true), (845, true), (1125, true), (1132, false), (671, false)]
 (CTree.node 284 [(743, true), (1083, true), (671, false), (635, true)]
 (CTree.node 283 [(743, true), (1084, true), (1096, true), (902, false), (903, false), (905, false), (131, true), (1012, true), (1024, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 286 [(743, true), (1090, true), (1096, true), (902, true), (909, false), (911, false), (383, true), (1054, true), (1060, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 290 [(731, true), (1090, true), (1096, true), (902, true), (911, false), (376, false), (377, false), (551, true)]
 (CTree.node 289 [(731, true), (1090, true), (1096, true), (902, true), (911, false), (376, false), (377, false), (551, false), (341, true), (347, true), (1053, true), (1060, false), (659, false)]
 (CTree.node 288 [(731, true), (1090, true), (1096, true), (902, true), (911, false), (377, true), (383, true), (1053, true), (1060, false), (659, false), (340, true), (347, false), (797, true), (803, true), (1125, false), (1126, false), (412, false), (413, false), (551, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 291 [(731, true), (1089, false), (1090, false), (412, true), (419, false), (797, true), (803, true), (1125, true), (1132, false), (659, false), (341, true), (347, true), (1054, true), (1060, true), (902, true), (911, false), (376, false), (377, false), (551, true)]
 CTree.leaf
 CTree.leaf)))))
 (CTree.node 313 [(730, true), (743, false), (837, false), (839, false), (376, false), (550, false), (551, false), (340, true), (803, true), (809, true), (1119, true), (1132, false), (658, false), (659, false)]
 (CTree.node 303 [(743, true), (1090, true), (1096, true), (909, true), (917, false), (635, false), (837, false), (839, false), (365, true), (383, true), (1053, true), (1060, false), (671, false)]
 (CTree.node 298 [(731, false), (328, true), (340, true), (347, false), (797, true), (803, true), (1125, true), (1132, false), (659, false)]
 (CTree.node 295 [(731, false), (341, true), (347, true), (1054, true), (1060, true), (902, true), (911, false), (376, false), (377, false), (551, true), (1089, false), (1090, false), (412, true), (419, false), (797, true), (803, true), (1125, false), (1126, false)]
 (CTree.node 294 [(731, false), (341, true), (347, true), (1054, true), (1060, true), (902, true), (911, false), (376, false), (377, false), (551, true), (1089, false), (1090, false), (412, true), (419, false), (797, true), (803, true), (1125, true), (1132, false), (659, true)]
 (CTree.node 293 [(731, true), (1089, false), (1090, false), (412, true), (419, false), (797, true), (803, true), (1125, true), (1132, false), (659, false), (341, true), (347, true), (1054, true), (1060, true), (902, true), (911, false), (376, false), (377, false), (551, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 297 [(731, false), (340, true), (347, false), (797, true), (803, true), (1125, false), (1126, false), (412, true), (419, false)]
 (CTree.node 296 [(731, false), (341, true), (347, true), (1054, true), (1060, true), (902, true), (911, false), (376, false), (377, false), (551, true), (1089, false), (1090, false), (412, false), (413, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 301 [(89, true), (1012, false), (161, true)]
 (CTree.node 300 [(743, false), (837, false), (839, false), (365, true), (383, true), (1053, true), (1060, false), (671, true), (1090, true), (1096, true), (909, false), (911, false)]
 (CTree.node 299 [(1096, true), (911, true), (1132, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 302 [(731, true), (1090, true), (1096, true), (902, true), (911, false), (377, true), (383, true), (1053, true), (1060, false), (659, false), (341, true), (347, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 308 [(1083, false), (167, true), (1011, false)]
 (CTree.node 306 [(743, true), (1089, false), (1090, false), (419, false), (795, true), (801, true), (809, false), (635, false), (833, true), (839, true), (845, true), (1125, false), (1126, false)]
 (CTree.node 305 [(845, true), (1126, true), (917, true)]
 (CTree.node 304 [(731, true), (1090, true), (1096, true), (902, true), (911, false), (377, true), (383, true), (1053, true), (1060, false), (659, false), (340, true), (347, false), (797, true), (803, true), (1125, false), (1126, false), (412, true), (419, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 307 [(743, false), (833, true), (839, true), (845, true), (1125, false), (1126, false), (419, false), (797, true), (803, true), (809, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 311 [(731, false), (341, true), (347, true), (1054, true), (1060, true), (902, true), (911, false), (376, false), (377, false), (551, true), (1090, true), (1096, true)]
 (CTree.node 310 [(724, true), (743, false), (837, false), (839, false), (383, true), (1054, true), (1060, true), (909, false), (911, false)]
 (CTree.node 309 [(1083, false), (167, true), (1011, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 312 [(731, true), (1090, true), (1096, true), (902, true), (911, false), (377, true), (383, true), (1054, true), (1060, true)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 323 [(722, true), (730, false), (731, false), (341, true), (347, true), (1054, true), (1060, true), (909, true), (917, false), (617, true), (623, true), (635, true), (1089, false), (1090, false), (412, true), (419, false), (803, true), (809, true), (1125, false), (1126, false)]
 (CTree.node 318 [(725, true), (1084, true), (1096, true), (902, false), (905, false), (125, true), (131, true), (1011, true), (1024, false), (653, false), (89, true), (95, true)]
 (CTree.node 316 [(731, true), (743, true), (1084, true), (1096, true), (917, false), (622, false), (623, false), (550, false), (551, false)]
 (CTree.node 315 [(725, false), (88, true), (95, false), (761, true), (767, true), (1119, false), (1120, false), (160, false), (161, false), (509, true), (1084, true), (1096, true), (902, false), (905, false), (125, true), (131, true), (1012, true), (1024, true)]
 (CTree.node 314 [(725, false), (88, true), (95, false), (761, true), (767, true), (1119, false), (1120, false), (160, true), (167, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 317 [(731, true), (743, true), (1084, true), (1096, true), (917, false), (622, false), (623, false), (551, true), (563, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 321 [(722, true), (730, false), (731, false), (341, true), (347, true), (1054, true), (1060, true), (909, true), (917, false), (617, true), (623, true), (635, true), (1089, false), (1090, false), (412, false), (413, false), (544, true), (550, true), (563, false), (837, false), (839, false), (377, true), (383, true)]
 (CTree.node 320 [(725, true), (1084, true), (1096, true), (902, false), (905, false), (125, true), (131, true), (1011, true), (1024, false), (653, false), (88, true), (95, false), (761, true), (767, true), (1119, false), (1120, false), (160, false), (161, false), (509, true)]
 (CTree.node 319 [(725, true), (1084, true), (1096, true), (902, false), (905, false), (125, true), (131, true), (1011, true), (1024, false), (653, false), (88, true), (95, false), (761, true), (767, true), (1119, false), (1120, false), (160, true), (167, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 322 [(722, true), (730, false), (731, false), (341, true), (347, true), (1054, true), (1060, true), (909, true), (917, false), (617, true), (623, true), (635, true), (1089, false), (1090, false), (412, false), (413, false), (544, true), (550, true), (563, false), (837, false), (839, false), (376, false), (377, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 328 [(731, true), (1089, false), (1090, false), (412, false), (413, false), (551, true)]
 (CTree.node 326 [(730, true), (743, false), (837, false), (839, false), (376, true), (803, true), (809, true), (1119, true), (1132, false), (658, false), (659, false), (340, true)]
 (CTree.node 325 [(731, false), (340, true), (347, false), (797, true), (803, true), (1125, false), (1126, false), (412, false), (413, false), (551, true), (1090, true), (1096, true), (902, true), (911, false), (377, true), (383, true), (1054, true), (1060, true)]
 (CTree.node 324 [(1082, false), (1083, false), (1084, false), (167, false), (761, true), (1118, false), (1119, false), (1120, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 327 [(725, false), (83, true), (89, true), (1012, true), (1024, true), (1119, true), (1132, false), (653, false)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 331 [(722, true), (730, false), (327, false), (329, false), (46, true), (52, true), (759, true), (614, false), (616, false), (82, true), (88, true)]
 (CTree.node 330 [(731, true), (1089, false), (1090, false), (412, true), (419, false), (797, true), (803, true), (1125, true), (1132, false), (659, false), (341, true), (347, true), (1054, true), (1060, true), (902, true), (911, false), (377, true), (383, true)]
 (CTree.node 329 [(731, true), (1089, false), (1090, false), (412, true), (419, false), (797, true), (803, true), (1125, false), (1126, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 332 [(743, true), (1083, true), (671, false), (635, false)]
 CTree.leaf
 CTree.leaf))))))))

def T1 : CTree :=
(CTree.node 169 [(671, false), (909, true), (617, true), (722, true), (730, false), (731, false), (839, false), (376, false), (917, false), (419, false), (508, false), (506, false), (801, true), (1084, true), (830, true), (743, false), (1132, false)]
 (CTree.node 84 [(328, false), (767, false), (364, false), (731, false), (376, false), (46, true)]
 (CTree.node 42 [(419, false), (671, true), (743, false), (797, true), (803, true), (809, true), (833, true), (839, true), (1089, false), (1090, false), (1125, true), (1132, false)]
 (CTree.node 21 [(45, true), (52, false), (82, true), (364, false), (758, true), (767, false)]
 (CTree.node 10 [(131, false), (759, true)]
 (CTree.node 5 [(46, false), (255, true)]
 (CTree.node 2 [(45, true), (256, false)]
 (CTree.node 1 [(124, false), (758, false)]
 (CTree.node 0 [(124, true), (616, false), (617, false), (724, true), (743, false), (759, true), (831, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 4 [(124, false), (508, false), (509, false), (616, false), (617, false), (724, true), (743, false), (759, true), (831, false)]
 (CTree.node 3 [(376, false), (506, false), (508, false), (542, false), (544, false), (724, true), (730, true), (839, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 8 [(45, false), (255, true), (542, false), (544, false), (722, true), (730, false)]
 (CTree.node 7 [(124, false), (761, false)]
 (CTree.node 6 [(376, false), (794, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 9 [(616, true), (635, false), (652, true), (671, false), (725, true), (743, true), (917, false), (1096, true), (1132, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 16 [(347, false), (506, false), (508, false), (614, false), (616, false), (722, true), (730, false), (801, true)]
 (CTree.node 13 [(124, false), (125, false), (506, true), (722, true), (794, false)]
 (CTree.node 12 [(118, true), (759, true)]
 (CTree.node 11 [(46, true), (328, false), (363, true), (376, false), (758, true), (767, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 15 [(95, false), (124, false), (125, false), (508, false), (616, false), (724, true), (759, true)]
 (CTree.node 14 [(124, false), (125, false), (508, true), (724, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 19 [(82, false), (117, true), (124, false), (256, true), (794, false), (797, false)]
 (CTree.node 18 [(376, false), (542, true), (550, false), (614, true), (622, false), (724, true), (730, true), (801, true)]
 (CTree.node 17 [(347, false), (376, false), (377, false), (550, false), (622, false), (730, true), (801, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 20 [(45, true), (255, false), (506, true), (514, false), (722, false), (724, false)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 32 [(635, true), (743, true), (917, false), (1084, true)]
 (CTree.node 27 [(82, false), (83, false), (117, true), (124, false), (125, false), (256, true), (794, false)]
 (CTree.node 24 [(118, false), (119, false), (255, true), (268, false), (328, true), (794, false)]
 (CTree.node 23 [(347, false), (622, false), (730, false), (801, true)]
 (CTree.node 22 [(45, true), (255, true), (506, true), (514, false), (542, true), (550, false), (722, false), (724, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 26 [(614, true), (622, false), (722, true), (730, false), (801, true)]
 (CTree.node 25 [(46, true), (364, false), (365, false), (758, true), (765, false), (830, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 30 [(671, false), (743, false), (1125, true), (1132, false)]
 (CTree.node 29 [(743, false), (759, false)]
 (CTree.node 28 [(671, false), (743, true), (917, true), (1084, true), (1096, true), (1119, true), (1132, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 31 [(95, false), (376, false), (542, false), (722, false), (758, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 37 [(124, false), (508, true), (527, false), (724, true), (743, false)]
 (CTree.node 35 [(635, true), (671, true), (743, false), (917, false), (1084, true), (1119, true), (1132, false)]
 (CTree.node 34 [(635, false), (671, false), (743, true), (917, false), (1084, true), (1119, true), (1132, false)]
 (CTree.node 33 [(376, false), (550, true), (730, true), (839, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 36 [(413, true), (659, true), (671, true), (730, false), (731, false), (1053, true), (1060, false), (1089, false), (1090, false)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 40 [(45, false), (725, false)]
 (CTree.node 39 [(671, true), (743, false), (917, true), (1084, true), (1119, true), (1132, false)]
 (CTree.node 38 [(905, true), (1132, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 41 [(365, true), (383, true), (902, true), (911, false), (1053, true), (1060, false), (1090, true)]
 CTree.leaf
 CTree.leaf)))))
 (CTree.node 63 [(347, true), (376, false), (377, false), (412, true), (419, false), (551, false), (659, false), (731, true), (797, true), (803, true), (902, true), (911, false), (1054, true), (1060, true), (1089, false), (1090, false), (1125, true), (1132, false)]
 (CTree.node 53 [(365, true), (383, true), (830, true), (839, false), (903, true), (909, true), (917, false), (1054, true)]
 (CTree.node 48 [(167, false), (759, true), (765, true), (773, false), (833, true), (839, true), (1118, false), (1120, false)]
 (CTree.node 45 [(911, true), (1132, false)]
 (CTree.node 44 [(131, true), (730, true), (743, false), (833, false), (903, false), (905, false), (1012, true), (1024, true)]
 (CTree.node 43 [(347, false), (412, false), (413, false), (551, true), (731, false), (797, true), (803, true), (1089, false), (1090, false), (1125, false), (1126, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 47 [(131, true), (731, true), (905, false), (1012, true), (1024, true), (1084, true)]
 (CTree.node 46 [(95, false), (125, true), (131, true), (160, false), (161, false), (509, true), (653, true), (725, false), (761, true), (767, true), (902, false), (905, false), (1011, true), (1024, false), (1084, true), (1119, false), (1120, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 51 [(419, false), (635, true), (743, false), (795, true), (801, true), (809, false), (833, true), (839, true), (1089, false), (1090, false), (1125, false), (1126, false)]
 (CTree.node 50 [(413, false), (551, true), (659, true), (731, false), (1053, true), (1060, false), (1089, false), (1090, false)]
 (CTree.node 49 [(347, false), (412, false), (413, false), (545, true), (551, true), (722, true), (731, false), (803, true), (1089, false), (1090, false), (1125, false), (1126, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 52 [(917, false), (1126, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 58 [(365, true), (383, true), (671, false), (743, false), (830, true), (1053, true)]
 (CTree.node 56 [(419, false), (801, true), (809, false), (839, true), (1118, true), (1126, false)]
 (CTree.node 55 [(347, true), (377, true), (383, true), (412, false), (413, false), (551, false), (731, true), (902, true), (911, false), (1054, true), (1060, true), (1089, false), (1090, false)]
 (CTree.node 54 [(550, false), (551, false), (622, false), (623, false), (731, true), (743, true), (903, true), (917, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 57 [(83, true), (616, false), (724, false), (917, false), (1012, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 61 [(347, true), (376, false), (377, false), (412, true), (419, false), (551, true), (659, false), (731, true), (797, true), (803, true), (902, true), (911, false), (1054, true), (1060, true), (1089, false), (1090, false), (1125, true), (1132, false)]
 (CTree.node 60 [(347, true), (376, false), (377, false), (551, false), (659, false), (731, true), (902, true), (911, false), (1053, true), (1060, false), (1090, true)]
 (CTree.node 59 [(347, false), (377, true), (383, true), (412, false), (413, false), (551, true), (659, false), (731, true), (797, true), (803, true), (902, true), (911, false), (1053, true), (1060, false), (1090, true), (1125, false), (1126, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 62 [(83, true), (616, true), (635, false), (652, true), (671, false), (724, false), (725, false), (917, false), (1012, true), (1024, true), (1119, true), (1132, false)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 74 [(1012, false)]
 (CTree.node 69 [(347, true), (376, false), (377, false), (412, false), (413, false), (544, true), (550, true), (563, false), (617, true), (623, true), (635, true), (722, true), (730, false), (731, false), (839, false), (909, true), (917, false), (1054, true), (1060, true), (1089, false), (1090, false)]
 (CTree.node 66 [(550, false), (551, false), (622, false), (623, false), (731, true), (743, true), (917, false), (1084, true)]
 (CTree.node 65 [(376, false), (550, false), (551, false), (658, false), (659, false), (730, true), (743, false), (803, true), (809, true), (839, false), (1119, true), (1132, false)]
 (CTree.node 64 [(347, true), (376, false), (377, false), (412, true), (419, false), (551, true), (731, false), (797, true), (803, true), (902, true), (911, false), (1054, true), (1060, true), (1089, false), (1090, false), (1125, false), (1126, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 68 [(347, true), (377, true), (383, true), (412, false), (413, false), (544, true), (550, true), (563, false), (617, true), (623, true), (635, true), (722, true), (730, false), (731, false), (839, false), (909, true), (917, false), (1054, true), (1060, true), (1089, false), (1090, false)]
 (CTree.node 67 [(551, true), (563, true), (622, false), (623, false), (731, true), (743, true), (917, false), (1084, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 72 [(383, false)]
 (CTree.node 71 [(1089, true), (743, true)]
 (CTree.node 70 [(1126, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 73 [(131, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 79 [(1054, false)]
 (CTree.node 77 [(1084, true), (905, false), (119, true)]
 (CTree.node 76 [(758, false)]
 (CTree.node 75 [(830, true), (365, false), (364, false), (46, true), (759, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 78 [(419, true), (1089, false)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 82 [(1090, false), (839, true), (743, true), (809, true), (803, true), (1089, false), (833, true), (797, true), (1132, false)]
 (CTree.node 81 [(767, true), (1120, false), (1084, false), (167, false), (761, true), (1132, false)]
 (CTree.node 80 [(767, false), (82, true), (364, false), (46, true), (45, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 83 [(1119, true), (839, true), (809, true), (743, true), (1089, false), (803, true), (1090, false), (1125, true), (1132, false), (761, true), (1084, false), (167, false)]
 CTree.leaf
 CTree.leaf))))))
 (CTree.node 127 [(743, true), (1119, true), (1084, true), (1132, false)]
 (CTree.node 106 [(730, false), (839, false), (377, false), (731, true), (412, false), (1082, true), (1089, false), (1090, false)]
 (CTree.node 95 [(46, false)]
 (CTree.node 90 [(743, false), (1090, false), (801, true), (809, false), (833, true), (839, true), (1089, false), (795, true), (1125, false)]
 (CTree.node 87 [(909, true), (833, false), (119, true), (830, false), (902, true), (911, false)]
 (CTree.node 86 [(902, false), (833, false), (119, true), (830, false), (905, false)]
 (CTree.node 85 [(1132, false), (767, true), (167, false), (761, true), (1084, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 89 [(767, true), (1118, false), (167, false), (761, true), (833, true), (839, true), (765, false)]
 (CTree.node 88 [(833, false), (797, false), (256, true), (801, true), (830, false), (118, false), (794, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 93 [(743, true), (795, true), (1090, false), (801, true), (809, false), (833, true), (839, true), (1082, true), (1125, true)]
 (CTree.node 92 [(1082, false), (1118, false), (1084, false), (167, false), (761, true), (1125, true)]
 (CTree.node 91 [(1125, false), (795, true), (801, true), (809, false), (833, true), (839, true), (1089, false), (1084, false), (761, true), (167, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 94 [(833, false), (1125, false), (830, false), (256, true), (412, true), (731, false), (118, false), (376, false), (1060, true), (1089, false), (347, true), (905, false), (119, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 101 [(347, false), (412, false), (731, false), (797, true), (803, true), (1125, true), (328, true), (1089, false), (1090, false)]
 (CTree.node 98 [(1090, false), (1060, true), (797, true), (803, true), (1125, true), (412, true), (1089, false), (364, false), (902, true), (731, false), (767, false)]
 (CTree.node 97 [(376, false), (1090, false), (797, true), (803, true), (1125, true), (412, true), (1089, false), (731, false), (1060, true), (902, true), (767, false), (364, false)]
 (CTree.node 96 [(347, true), (376, false), (412, true), (1125, true), (731, false), (797, true), (803, true), (1090, false), (1060, true), (1089, false), (902, true), (328, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 100 [(328, false), (731, false), (767, false), (364, false)]
 (CTree.node 99 [(1082, false), (1084, false), (1125, true), (167, false), (761, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 104 [(731, false), (902, true), (1090, false), (1089, false), (797, true), (803, true), (1125, true), (364, false), (767, false)]
 (CTree.node 103 [(412, true), (731, false), (797, true), (803, true), (1089, false), (1090, false), (1125, true), (364, false), (902, true), (767, false)]
 (CTree.node 102 [(412, false), (377, true), (1089, false), (1090, false), (902, true), (731, false), (797, true), (803, true), (1125, true), (328, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 105 [(1060, false), (412, false), (347, true), (659, false), (731, true), (1089, false), (1090, false)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 117 [(412, true), (731, true), (797, true), (803, true), (902, true), (1089, false), (1090, false), (1125, true), (1082, true), (1119, true)]
 (CTree.node 112 [(839, true), (731, true), (809, true), (1125, true), (803, true), (761, true), (1084, false), (167, false)]
 (CTree.node 109 [(743, false), (730, true), (376, false), (551, false), (659, false), (803, true), (809, true), (1119, true), (1125, true)]
 (CTree.node 108 [(1118, true), (412, false), (809, true), (1125, true), (731, true), (902, true), (803, true), (347, true), (1089, false), (1090, false), (1082, true)]
 (CTree.node 107 [(743, true), (622, false), (731, true), (550, false), (917, false), (902, true), (412, false), (347, true), (911, false), (1060, true), (1089, false), (1090, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 111 [(412, false), (347, true), (803, true), (1125, true), (761, true), (1084, false), (167, false), (731, true), (902, true), (809, true)]
 (CTree.node 110 [(730, true), (412, false), (803, true), (1125, true), (761, true), (1084, false), (167, false), (731, true), (902, true), (809, true), (347, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 115 [(1060, false), (347, true), (797, true), (803, true), (731, true), (412, true), (1089, false), (1090, false), (1125, true)]
 (CTree.node 114 [(412, false), (551, true), (731, true), (1089, false), (1090, false)]
 (CTree.node 113 [(1119, false), (731, true), (1084, false), (167, false), (761, true), (1132, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 116 [(551, true), (731, true), (797, true), (803, true), (902, true), (1089, false), (1090, false), (1125, true), (1082, true), (1119, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 122 [(830, false), (903, false), (902, false), (119, true), (905, false), (839, false)]
 (CTree.node 120 [(119, false), (328, true), (794, false)]
 (CTree.node 119 [(256, false)]
 (CTree.node 118 [(902, true), (1084, false), (803, true), (1125, true), (761, true), (797, true), (167, false), (809, true), (364, false), (767, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 121 [(830, true), (365, false), (364, false)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 125 [(364, true)]
 (CTree.node 124 [(830, false), (839, false), (902, false), (905, false), (794, false)]
 (CTree.node 123 [(830, true), (364, false), (839, false), (767, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 126 [(1084, false), (1132, false), (767, true)]
 CTree.leaf
 CTree.leaf)))))
 (CTree.node 148 [(830, false), (801, true), (119, false)]
 (CTree.node 138 [(794, true)]
 (CTree.node 133 [(725, false), (95, false), (724, false), (767, true), (902, false), (905, false), (731, true)]
 (CTree.node 130 [(167, false), (125, true), (95, false), (725, false), (767, true), (902, false), (905, false), (1024, false), (1084, true), (1119, false), (1120, false)]
 (CTree.node 129 [(95, true), (124, false), (725, false), (902, false), (905, false), (1024, false), (1084, true)]
 (CTree.node 128 [(1119, true), (1084, true), (1132, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 132 [(1083, true), (743, true)]
 (CTree.node 131 [(743, false), (731, true), (902, false), (905, false), (724, false), (767, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 136 [(125, true), (95, true), (902, false), (905, false), (1084, true), (731, true)]
 (CTree.node 135 [(95, false), (731, true), (902, false), (905, false), (724, false), (767, true)]
 (CTree.node 134 [(125, false), (95, false), (724, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 137 [(794, false), (83, false), (119, false), (82, false), (125, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 143 [(839, false), (365, true), (671, true), (909, false), (730, false), (743, false), (911, false), (724, true)]
 (CTree.node 141 [(743, true), (616, true), (725, true), (1084, true), (653, true)]
 (CTree.node 140 [(724, false), (725, true), (83, true), (1084, true), (653, true)]
 (CTree.node 139 [(83, false), (119, false), (125, false), (95, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 142 [(671, false), (743, false), (724, true), (1132, false), (653, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 146 [(1118, false), (839, true), (167, false), (1120, false), (759, true), (833, true), (761, true), (767, true)]
 (CTree.node 145 [(1090, false), (833, true), (801, true), (671, true), (743, false), (839, true), (1132, false), (797, true), (803, true)]
 (CTree.node 144 [(1125, false), (1090, false), (801, true), (833, true), (839, true), (1089, false), (797, true), (743, false), (803, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 147 [(830, true), (167, false), (1120, false), (761, true), (767, true), (671, true), (909, false), (730, false), (743, false), (911, false), (724, true)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 159 [(725, true), (809, true), (761, true), (902, false), (905, false), (1084, true), (1024, true), (724, false)]
 (CTree.node 154 [(167, false), (767, true), (761, true), (833, true), (839, true), (1118, false), (1120, false)]
 (CTree.node 151 [(797, false), (82, false), (124, false), (118, false)]
 (CTree.node 150 [(743, false), (1120, false), (328, false), (830, true), (724, true), (653, true), (1132, false), (509, false), (508, false), (124, false), (1011, true)]
 (CTree.node 149 [(617, false), (743, false), (509, false), (508, false), (724, true), (124, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 153 [(1024, false), (725, true), (125, false), (95, true), (902, false), (905, false), (653, false), (1084, true)]
 (CTree.node 152 [(653, true), (508, false), (1090, true), (725, true), (743, true), (509, false), (635, false), (1132, false), (1084, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 157 [(830, false), (119, false)]
 (CTree.node 156 [(1118, true), (839, true), (419, false), (803, true)]
 (CTree.node 155 [(167, true), (1083, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 158 [(1024, false), (724, false), (1084, true), (125, false), (95, true), (902, false), (905, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 164 [(773, false), (839, false), (830, true), (767, true), (759, true)]
 (CTree.node 162 [(903, true), (839, false), (830, true), (902, false), (905, false)]
 (CTree.node 161 [(839, true), (419, false), (767, true), (167, false), (1120, false), (761, true), (803, true), (830, true)]
 (CTree.node 160 [(725, false), (905, false), (95, true), (902, false), (125, false), (1084, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 163 [(730, false), (809, false), (376, false), (839, false), (801, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 167 [(544, false), (730, false), (506, false), (722, true), (508, false)]
 (CTree.node 166 [(1090, true), (909, true), (743, false), (839, false), (917, false), (830, true), (911, false)]
 (CTree.node 165 [(730, true), (743, false), (761, true), (167, false), (773, true), (1119, false), (1120, false), (1024, true), (903, false), (905, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 168 [(622, false), (1060, true), (376, false), (617, true), (635, true), (722, true), (730, false), (731, false), (839, false), (909, true), (917, false), (544, true), (1090, false), (419, false), (1125, false), (1084, true), (801, true)]
 CTree.leaf
 CTree.leaf)))))))
 (CTree.node 254 [(917, true), (125, false), (724, true)]
 (CTree.node 212 [(830, true), (1132, false), (1090, false), (839, true), (743, true)]
 (CTree.node 191 [(803, true), (767, true), (830, true), (839, true)]
 (CTree.node 180 [(377, false), (347, false), (730, false), (376, false)]
 (CTree.node 175 [(911, true)]
 (CTree.node 172 [(909, false), (743, false), (830, true), (724, true), (839, false), (911, false), (1120, false), (761, true), (767, true), (167, false), (730, false)]
 (CTree.node 171 [(909, true), (833, true), (730, false), (617, true), (722, true), (839, false), (376, false), (917, false), (419, false), (508, false), (506, false), (801, true), (1084, true), (724, true), (743, false), (761, true), (773, true), (731, false), (1132, false), (830, true)]
 (CTree.node 170 [(1060, true), (909, true), (617, true), (635, true), (722, true), (730, false), (731, false), (839, false), (376, false), (917, false), (1090, false), (419, false), (1125, false), (508, false), (506, false), (801, true), (1084, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 174 [(1089, true)]
 (CTree.node 173 [(419, false), (167, false), (508, false), (506, false), (801, true), (1084, true), (124, false), (509, false), (724, true), (1132, false), (722, true), (1024, true), (905, false), (902, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 178 [(347, true), (544, true), (722, true), (909, false), (839, false), (730, false)]
 (CTree.node 177 [(905, true)]
 (CTree.node 176 [(909, true), (839, false), (743, false), (1090, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 179 [(506, false), (508, false), (730, false), (722, true), (801, true), (909, false), (839, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 186 [(839, false), (917, false), (830, true), (902, true)]
 (CTree.node 183 [(118, true)]
 (CTree.node 182 [(761, false)]
 (CTree.node 181 [(797, false), (118, false), (833, false), (830, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 185 [(809, false), (830, false), (833, false), (801, true)]
 (CTree.node 184 [(731, false), (797, true), (1125, false), (1090, false), (347, false), (722, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 189 [(767, false), (82, true)]
 (CTree.node 188 [(82, false), (797, false)]
 (CTree.node 187 [(839, false), (830, true), (902, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 190 [(1083, true)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 202 [(724, false), (902, false), (1084, true), (82, false), (743, false), (730, true)]
 (CTree.node 197 [(795, true), (730, true), (376, true), (830, true)]
 (CTree.node 194 [(125, false), (724, true), (376, true), (730, true), (795, false), (830, true)]
 (CTree.node 193 [(1125, false), (376, true), (830, true), (743, false), (839, true)]
 (CTree.node 192 [(803, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 196 [(795, false), (1084, true), (1024, false), (839, true), (743, false), (376, true), (730, true), (830, true)]
 (CTree.node 195 [(125, true), (119, false), (82, false), (722, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 200 [(809, true), (1084, false), (839, true), (833, true), (797, true), (743, false)]
 (CTree.node 199 [(376, true), (743, false), (839, true), (830, true)]
 (CTree.node 198 [(731, true), (376, true), (743, false), (839, true), (830, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 201 [(1084, false), (743, false), (839, true), (797, true), (833, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 207 [(1090, false), (1084, true), (1132, false), (830, true), (839, true)]
 (CTree.node 205 [(801, true), (743, false), (1132, false), (797, true), (833, true), (1090, false), (839, true)]
 (CTree.node 204 [(1090, true), (1084, true), (82, false), (731, true), (1120, false), (830, true), (743, false)]
 (CTree.node 203 [(125, false), (724, true), (1120, false), (1132, false), (830, true), (743, false), (1090, true), (1024, false), (1084, true), (82, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 206 [(743, false), (830, true), (839, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 210 [(1084, true), (119, false), (830, true), (839, true)]
 (CTree.node 209 [(125, true), (902, false), (119, false), (82, false), (1084, true), (731, true)]
 (CTree.node 208 [(125, false), (724, false), (1024, false), (902, false), (1084, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 211 [(119, false), (839, true)]
 CTree.leaf
 CTree.leaf)))))
 (CTree.node 233 [(730, false), (724, true), (809, false)]
 (CTree.node 223 [(1084, false), (797, true), (1125, true)]
 (CTree.node 218 [(1024, false), (653, true), (725, false), (1084, false)]
 (CTree.node 215 [(1090, false), (743, true), (839, true)]
 (CTree.node 214 [(1132, false), (1090, false), (743, true), (839, true)]
 (CTree.node 213 [(809, false), (1132, false), (1090, false), (839, true), (743, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 217 [(809, false), (833, false), (830, false)]
 (CTree.node 216 [(1082, false), (1118, false), (1084, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 221 [(1125, false), (839, true)]
 (CTree.node 220 [(347, false), (731, false), (1090, false), (1125, false), (797, true)]
 (CTree.node 219 [(1060, false), (731, false), (1125, false), (797, true), (1090, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 222 [(839, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 228 [(653, false), (743, false), (902, false), (1125, true), (773, true), (833, false), (1024, false)]
 (CTree.node 226 [(1024, false), (725, false), (653, false)]
 (CTree.node 225 [(509, false), (724, true), (743, false), (1125, true), (773, true), (653, false), (833, false)]
 (CTree.node 224 [(725, true), (124, false), (724, true), (743, false), (1084, true), (653, true), (1024, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 227 [(1024, true), (743, false), (833, false), (809, false), (1084, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 231 [(509, true), (671, true), (743, false), (1132, false), (653, true), (1024, false), (1084, true)]
 (CTree.node 230 [(125, true), (725, false), (1024, false), (1084, true), (1119, false), (1120, false), (653, true)]
 (CTree.node 229 [(725, true), (509, true), (653, true), (1024, false), (1084, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 232 [(743, false), (809, false), (1125, true), (833, false), (1084, true)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 244 [(124, true), (743, false), (1125, true), (724, true), (773, true), (833, false), (917, false)]
 (CTree.node 239 [(125, true), (724, false), (1119, false), (1120, false), (809, true), (1084, true)]
 (CTree.node 236 [(653, false), (95, true), (125, true), (1024, false), (1084, true)]
 (CTree.node 235 [(731, true), (724, false), (1084, true)]
 (CTree.node 234 [(730, true), (743, true), (1084, true), (635, false), (795, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 238 [(1024, false), (125, true), (1084, true), (1119, false), (1120, false)]
 (CTree.node 237 [(95, true), (1024, false), (125, true), (1084, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 242 [(509, false), (743, false), (724, true), (917, false), (1125, true), (773, true), (833, false)]
 (CTree.node 241 [(125, false), (95, true), (722, true), (724, true), (1132, false), (1024, true), (1084, true)]
 (CTree.node 240 [(724, false), (809, true), (1084, true), (1119, false), (1120, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 243 [(617, false), (124, true), (724, true), (743, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 249 [(653, true), (724, true), (1084, true), (725, true), (1132, false), (1024, false)]
 (CTree.node 247 [(725, false), (1024, false), (1084, true), (1125, true), (724, true)]
 (CTree.node 246 [(1024, true), (724, true), (1084, true), (1125, true), (833, false)]
 (CTree.node 245 [(95, true), (1024, true), (725, false), (722, true), (724, true), (1132, false), (1084, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 248 [(722, true), (743, true), (917, false), (1084, true), (909, false), (801, true), (508, false), (125, false)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 252 [(622, false), (909, true), (743, true), (725, true), (508, false), (509, false), (917, false), (730, false), (801, true), (722, true), (635, false)]
 (CTree.node 251 [(730, true), (376, false), (743, true), (1084, true)]
 (CTree.node 250 [(722, false), (917, false), (743, true), (1084, true), (724, true), (125, false), (725, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 253 [(917, false), (743, true), (725, true), (1084, true), (125, false), (724, true)]
 CTree.leaf
 CTree.leaf))))))
 (CTree.node 297 [(95, true), (83, false), (902, false), (1024, true), (725, false)]
 (CTree.node 276 [(1024, false), (725, false), (1084, false)]
 (CTree.node 265 [(377, false), (376, false), (731, false), (797, true), (830, false), (730, false)]
 (CTree.node 260 [(653, false), (724, true), (743, false), (1125, true), (773, true), (833, true)]
 (CTree.node 257 [(743, true), (1084, true), (1119, false), (1120, false)]
 (CTree.node 256 [(833, false), (1084, true), (1125, true)]
 (CTree.node 255 [(724, true), (833, false), (1125, true), (1084, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 259 [(725, false), (125, true), (1084, true), (1119, false), (1120, false)]
 (CTree.node 258 [(125, false), (724, true), (1084, true), (833, true), (1132, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 263 [(1125, true)]
 (CTree.node 262 [(1084, true), (1125, true)]
 (CTree.node 261 [(724, true), (1084, true), (1125, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 264 [(1060, true), (347, true), (376, false), (731, false), (377, false), (830, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 271 [(347, true), (377, false), (731, false), (1090, true), (830, false)]
 (CTree.node 268 [(377, true), (731, false), (902, true), (797, true)]
 (CTree.node 267 [(1090, true), (377, true), (797, true), (731, false), (902, true)]
 (CTree.node 266 [(347, true), (1090, true), (731, false), (902, true), (377, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 270 [(1090, false), (731, false), (830, false), (797, true)]
 (CTree.node 269 [(730, false), (797, true), (830, false), (743, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 274 [(1090, false), (731, true), (551, true), (797, true)]
 (CTree.node 273 [(731, false), (82, false), (725, false), (724, false), (635, true), (830, false), (759, true), (730, true)]
 (CTree.node 272 [(95, false), (550, false), (622, false), (722, false), (724, false), (759, true), (376, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 275 [(1132, false), (743, false), (1084, false), (724, false)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 287 [(83, true), (725, false), (82, false), (1090, true), (724, false), (671, false), (1024, true), (1119, true), (1060, false), (731, true), (902, true)]
 (CTree.node 282 [(743, false), (724, false), (1084, false)]
 (CTree.node 279 [(830, false), (743, false), (1084, false), (724, false)]
 (CTree.node 278 [(830, true), (1090, true), (743, false)]
 (CTree.node 277 [(902, true), (797, true), (724, false), (1084, false), (743, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 281 [(95, false), (902, false), (724, false), (1024, true), (767, true), (1120, true), (725, false), (1132, true)]
 (CTree.node 280 [(1120, false), (767, true), (1084, false), (1132, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 285 [(377, false), (117, true), (725, false), (724, false), (82, false), (1090, true), (83, true), (671, false), (1024, true), (1119, true), (1060, false), (731, true), (902, true)]
 (CTree.node 284 [(731, false), (902, true), (743, true)]
 (CTree.node 283 [(902, false), (724, false), (1084, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 286 [(377, true), (902, true), (1090, true), (731, true), (1060, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 292 [(1060, true), (1090, true), (902, true), (724, true)]
 (CTree.node 290 [(724, false), (1084, false)]
 (CTree.node 289 [(725, false), (724, false), (1084, false)]
 (CTree.node 288 [(95, false), (45, true), (550, false), (722, false), (724, false), (622, false), (376, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 291 [(1060, false), (376, false), (801, true), (731, true), (902, true), (1090, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 295 [(902, true), (1084, false)]
 (CTree.node 294 [(731, true), (902, true), (1084, false)]
 (CTree.node 293 [(1090, true), (731, true), (902, true), (724, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 296 [(95, false), (730, true), (724, true), (376, false), (902, false), (1024, true), (1120, true), (1132, true)]
 CTree.leaf
 CTree.leaf)))))
 (CTree.node 318 [(95, false), (724, true), (376, false), (730, false)]
 (CTree.node 308 [(1132, true), (125, true), (724, true), (730, false)]
 (CTree.node 303 [(508, false), (509, false), (730, false), (622, false), (376, false), (1024, true), (724, true), (1132, false), (124, false)]
 (CTree.node 300 [(125, false), (759, true), (616, false), (95, false), (724, true)]
 (CTree.node 299 [(1084, false)]
 (CTree.node 298 [(730, true), (724, true), (902, false), (1024, true), (1120, true), (1132, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 302 [(1060, false), (743, false), (730, false), (731, false)]
 (CTree.node 301 [(1132, true), (125, true), (95, false), (1024, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 306 [(1132, false), (616, false), (95, false), (724, true), (1024, false)]
 (CTree.node 305 [(1024, true), (622, false), (730, false), (376, false), (724, true), (95, false)]
 (CTree.node 304 [(124, false), (1024, true), (730, false), (622, false), (376, false), (724, true), (1132, false), (725, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 307 [(622, false), (95, false), (724, true), (730, false), (376, false)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 313 [(508, true), (509, false), (724, true), (124, false), (743, false)]
 (CTree.node 311 [(347, false), (52, true), (614, false), (616, false), (722, true), (730, false), (759, true), (1090, false), (731, false)]
 (CTree.node 310 [(347, true), (377, true), (544, true), (617, true), (623, true), (635, true), (722, true), (730, false), (731, false), (909, true), (1060, true), (1090, false), (809, true)]
 (CTree.node 309 [(544, false), (45, false), (722, true), (730, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 312 [(508, false), (614, false), (623, true), (730, false), (376, false), (616, false), (509, false), (1024, true), (724, true), (1132, false), (124, false)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 316 [(545, false), (124, true), (376, false), (722, true), (731, false)]
 (CTree.node 315 [(347, true), (544, true), (376, false), (617, true), (623, true), (635, true), (722, true), (730, false), (731, false), (909, true), (1060, true), (1090, false), (809, true)]
 (CTree.node 314 [(124, false), (1024, true), (376, false), (730, false), (724, true), (1132, false), (622, true), (725, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 317 [(125, true), (622, true), (730, false), (724, true), (376, false)]
 CTree.leaf
 CTree.leaf))))
 (CTree.node 329 [(1132, true), (809, true), (125, true)]
 (CTree.node 324 [(1024, true), (724, false)]
 (CTree.node 321 [(725, true), (544, true), (724, true), (376, false), (730, false)]
 (CTree.node 320 [(1024, false), (725, true), (95, true), (724, true)]
 (CTree.node 319 [(743, true), (95, true), (724, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 323 [(724, true), (376, false), (730, false)]
 (CTree.node 322 [(725, false), (95, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf))
 (CTree.node 327 [(809, false), (376, false), (730, false)]
 (CTree.node 326 [(1120, false), (725, false), (125, true), (1132, true)]
 (CTree.node 325 [(1120, true), (743, false), (1132, true)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 328 [(1090, false), (1118, true), (809, true), (743, true)]
 CTree.leaf
 CTree.leaf)))
 (CTree.node 334 [(1132, true)]
 (CTree.node 332 [(1132, false), (125, true)]
 (CTree.node 331 [(730, false)]
 (CTree.node 330 [(376, false), (730, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 333 [(125, true)]
 CTree.leaf
 CTree.leaf))
 (CTree.node 337 [(376, false)]
 (CTree.node 336 [(731, false)]
 (CTree.node 335 [(725, false)]
 CTree.leaf
 CTree.leaf)
 CTree.leaf)
 (CTree.node 338 []
 CTree.leaf
 CTree.leaf))))))))

def hintsLit : List (List Nat) :=
  [[75, 80],
   [75, 81],
   [74, 85],
   [76, 88],
   [75, 90],
   [83, 92],
   [77, 96],
   [75, 99],
   [74, 83, 103],
   [79, 107],
   [104, 109],
   [83, 116],
   [104, 118],
   [77, 120],
   [104, 121],
   [75, 104, 122],
   [77, 124],
   [76, 77, 125],
   [76, 77, 126],
   [74, 127],
   [74, 83, 129],
   [75, 130],
   [74, 83, 132],
   [77, 135],
   [77, 136],
   [76, 138],
   [77, 141],
   [74, 146],
   [79, 147],
   [104, 148],
   [79, 152],
   [75, 161],
   [162, 163],
   [76, 164],
   [79, 162, 165],
   [79, 162, 169],
   [143, 173],
   [104, 174],
   [162, 180],
   [79, 162, 181],
   [74, 191],
   [162, 197],
   [79, 199],
   [77, 210],
   [104, 217],
   [162, 221],
   [75, 162, 222],
   [162, 227],
   [79, 228],
   [77, 229],
   [143, 231],
   [79, 232],
   [79, 235],
   [76, 245],
   [162, 250],
   [143, 262],
   [79, 271],
   [106, 273],
   [76, 275],
   [77, 162, 287],
   [143, 162, 289],
   [143, 291],
   [79, 106, 292],
   [143, 293],
   [143, 295],
   [76, 77, 313],
   [162, 316],
   [162, 317],
   [76, 143, 321],
   [76, 143, 322],
   [79, 235, 305],
   [178, 242, 268],
   [76, 93, 139],
   [104, 108, 109],
   [106, 183, 301],
   [76, 149, 358, 42],
   [75, 81, 150],
   [162, 406, 407, 226, 255, 61],
   [236, 237],
   [143, 172, 282],
   [75, 409, 130, 144],
   [162, 65, 170, 189],
   [79, 178, 403, 411, 154, 195],
   [79, 162, 178, 411, 65, 248, 264],
   [83, 409, 116, 168],
   [162, 414, 65, 71, 170],
   [104, 406, 407, 167, 54, 58, 186],
   [56, 60, 104, 406, 407, 186],
   [104, 159, 49, 91],
   [45, 79, 274, 403, 69],
   [79, 82, 403, 411, 232],
   [79, 162, 403, 411, 65, 271, 68, 69, 324, 64, 423, 193, 306],
   [162, 403, 65, 69, 73, 248, 324],
   [79, 178, 403, 404, 411, 73, 193, 285],
   [77, 96, 104, 123, 143, 162, 177, 403, 405, 411, 412, 419, 57, 225, 311, 397, 421, 47, 159],
   [83, 92, 100],
   [11, 123, 143, 162, 403, 405, 411, 412, 73, 201, 221, 225, 294],
   [77, 403, 411, 428, 73, 417, 429, 254, 298],
   [77, 83, 143, 162, 403, 405, 409, 411, 412, 428, 430, 12, 13, 73, 168, 221, 225, 254, 298],
   [162, 403, 425, 65, 70, 73, 248],
   [83, 409, 428, 168, 344, 12],
   [77, 123, 403, 411, 14, 73, 166, 298],
   [123, 143, 162, 403, 405, 411, 412, 434, 14, 73, 221, 225, 62, 231, 244],
   [77, 143, 403, 411, 412, 431, 62, 73, 244, 253, 254],
   [123, 143, 162, 403, 405, 411, 412, 433, 436, 14, 73, 221, 434, 435, 13, 296, 62, 231, 244],
   [143, 411, 412, 14, 62, 260, 328],
   [40, 76, 101, 405, 411, 13, 14, 263, 328, 23],
   [143, 162, 405, 411, 412, 14, 328, 388, 13, 256, 56, 119, 250, 29],
   [70, 76, 77, 79, 162, 203, 207, 221, 403, 405, 411, 412, 438, 14, 272, 328, 388, 439, 13, 87, 164, 280, 440, 152, 313, 33],
   [76, 77, 79, 123, 162, 203, 205, 33, 200, 313, 366],
   [79, 87, 162, 203, 207, 221, 280, 385, 405, 412, 432, 64, 65, 66, 411, 438, 441, 14, 69, 241, 328, 388, 13, 442, 178, 264, 366, 440],
   [79, 162, 203, 207, 221, 403, 405, 412, 432, 443, 40, 64, 65, 66, 178, 411, 438, 441, 14, 69, 241, 264, 328, 388, 439],
   [77, 79, 162, 203, 207, 403, 432, 64, 65, 66, 411, 272, 69, 241, 416, 40, 152, 200, 33],
   [71, 162, 241, 65],
   [328, 411, 14],
   [143, 162, 203, 207, 411, 412, 62, 249],
   [77, 143, 162, 203, 207, 221, 405, 411, 412, 447, 247, 448, 330, 394, 13],
   [77, 143, 162, 203, 207, 221, 405, 411, 412, 449, 247, 448, 330, 396, 13],
   [77, 162, 403, 432, 64, 65, 66, 73, 411, 437, 446, 449, 450, 14, 207, 261, 444],
   [74, 85, 86],
   [77, 406, 452, 6, 156, 357, 9],
   [76, 409, 428, 138, 149, 43],
   [52, 419],
   [76, 409, 428, 110, 43, 46, 97],
   [52, 104, 406, 419, 452, 6, 140, 47, 89],
   [76, 94, 105],
   [162, 409, 44, 65, 418, 308, 309],
   [162, 178, 361, 365, 367],
   [79, 460, 82, 205, 368, 372],
   [106, 153, 162, 406, 407, 61, 188, 213, 223],
   [75, 106, 153, 406, 407, 409, 44, 61, 188, 314, 379, 8],
   [37, 38, 75, 82, 95, 104, 148, 160, 162, 203, 343, 407, 459, 461, 71, 227, 462, 61, 114, 115, 463, 309, 276, 278],
   [178, 284, 332],
   [38, 75, 95, 104, 160, 162, 203, 406, 407, 459, 461, 464, 465, 71, 227, 61, 309, 463, 113, 114, 115],
   [75, 95, 104, 406, 7, 113, 114, 115],
   [75, 162, 203, 406, 407, 409, 459, 461, 464, 465, 466, 467, 44, 71, 227, 61, 204, 309, 319, 8, 259, 320],
   [106, 162, 406, 407, 227, 281, 38, 61, 204, 318],
   [74, 406, 452, 6, 7, 146, 175],
   [77, 96, 133],
   [2, 470, 471],
   [37, 79, 106, 162, 178, 230, 407, 31, 252, 273, 342, 365],
   [79, 162, 178, 230, 31, 252, 342, 365],
   [31, 79, 151],
   [40, 76, 78, 82, 93, 123, 143, 162, 239, 412, 310, 62, 244, 300, 369, 383],
   [79, 82, 403, 411, 307, 384, 48],
   [79, 82, 239, 411, 477, 199, 233, 48],
   [79, 274, 381, 422],
   [34, 76, 77, 78, 79, 82, 83, 94, 104, 111, 112, 148, 177, 239, 338, 403, 408, 411, 476, 53, 479, 271, 272],
   [104, 406, 452, 471, 6, 89, 140],
   [82, 104, 148, 337, 28],
   [75, 76, 77, 78, 79, 81, 82, 83, 94, 99, 162, 221, 428, 475, 482, 176, 278, 280, 309, 34, 40, 60, 112, 168, 344, 480],
   [74, 452, 471, 127, 128],
   [79, 162, 178, 474, 27, 31, 251, 252],
   [106, 162, 406, 407, 7, 61, 234, 257],
   [409, 422, 479, 43],
   [308, 309],
   [79, 403, 272, 389, 51],
   [104, 406, 452, 471, 481, 6, 47, 140],
   [406, 410, 472, 7, 462, 473, 486],
   [37, 76, 77, 79, 83, 162, 230, 403, 404, 405, 406, 407, 409, 410, 411, 412, 428, 458, 460, 465, 471, 488, 490, 71, 227, 283, 453, 454, 35, 54, 58, 112, 168, 177, 245, 272, 344, 487, 53],
   [106, 153, 162, 406, 407, 7, 243, 462],
   [53, 487, 489],
   [54, 58, 76, 405, 412, 458, 245, 454],
   [76, 77, 101, 158, 171],
   [45, 76, 428, 458, 97],
   [79, 104, 148, 218, 343, 377, 407],
   [76, 82, 104, 148, 162, 405, 412, 428, 458, 408, 238, 62, 219, 275],
   [74, 83, 101, 111, 19, 102, 103],
   [76, 77, 79, 93, 101, 123, 135, 141, 143, 158, 162, 177, 235, 412, 25, 67, 196, 323, 14, 321, 322],
   [76, 77, 79, 82, 83, 93, 94, 101, 104, 111, 123, 143, 148, 152, 162, 177, 221, 235, 240, 338, 408, 412, 496, 499, 500, 275, 62, 501, 30, 142, 196, 26, 124, 323, 14, 321, 322],
   [76, 77, 79, 93, 101, 123, 143, 162, 177, 235, 412, 496, 500, 501, 30, 67, 142, 196, 26, 124, 323, 14, 321, 322],
   [75, 79, 82, 123, 143, 162, 221, 412, 499, 502, 67, 176, 32, 209, 503, 62, 244, 369, 383],
   [76, 78, 83, 93, 94, 104, 111, 148, 338, 408, 412, 476, 275, 310, 62],
   [75, 76, 77, 79, 94, 99, 104, 112, 143, 162, 177, 221, 339, 406, 407, 410, 412, 428, 453, 461, 481, 71, 227, 417, 494, 495, 123, 283, 362, 482, 497, 498, 505, 60, 82, 499, 502, 504, 67, 176, 32, 216, 503, 62, 244, 369, 383],
   [404, 82, 239, 240],
   [162, 221, 299],
   [104, 148, 343, 407, 508, 60, 499, 52, 490, 186, 420, 455, 55],
   [162, 180, 214],
   [76, 77, 101, 112, 143, 405, 412, 508, 266, 267],
   [76, 77, 101, 112, 500, 511, 135, 142, 349, 26],
   [76, 77, 101, 137, 157, 356],
   [104, 452, 471, 159, 421, 47],
   [75, 98, 99],
   [104, 117, 118],
   [77, 112, 123, 177, 403, 507, 411, 277, 376, 14],
   [104, 452, 471, 516, 91, 159, 48],
   [76, 405, 412, 458, 508, 454, 246, 386, 56],
   [76, 405, 412, 458, 508, 510, 519, 58, 59, 246, 454],
   [74, 452, 471, 516, 128, 352, 4],
   [75, 409, 428, 458, 144, 354, 0],
   [465, 82, 276, 278],
   [403, 507, 515, 523, 411, 488, 489, 494, 69],
   [77, 177, 202],
   [53, 75, 76, 77, 79, 83, 104, 112, 133, 148, 160, 202, 334, 340, 345, 403, 428, 458, 507, 510, 523, 524, 12, 411, 488, 522, 484, 307, 48, 50, 424, 410, 453, 168, 40, 87, 145],
   [75, 76, 77, 112, 133, 160, 347, 84, 220, 15],
   [5, 74, 106, 406, 407, 452, 471, 510, 516, 175, 281, 1],
   [53, 75, 77, 79, 104, 106, 112, 133, 148, 160, 162, 202, 280, 343, 345, 385, 405, 407, 412, 428, 458, 507, 508, 510, 524, 526, 61, 73, 152, 255, 408, 411, 522, 528, 470, 484, 527, 1, 37, 48, 153, 188, 199, 223, 238, 374, 62],
   [76, 77, 87, 133, 145, 47],
   [40, 75, 77, 79, 104, 112, 148, 160, 162, 202, 203, 207, 280, 340, 343, 345, 371, 385, 407, 507, 523, 524, 526, 530, 152, 411, 488, 489, 522, 33, 69, 484, 48, 200, 241, 380, 529],
   [53, 74, 75, 77, 79, 83, 104, 112, 133, 148, 160, 202, 334, 340, 345, 403, 428, 458, 507, 510, 523, 524, 526, 531, 12, 35, 73, 152, 168, 191, 411, 413, 453, 484, 488, 489, 410, 425, 64, 199, 478, 47, 48],
   [79, 403, 507, 515, 523, 525, 411, 488, 489, 307, 425, 64, 73, 152, 199],
   [79, 82, 403, 471, 507, 515, 523, 525, 533, 48, 50, 411, 488, 489, 424, 425, 64, 73, 152, 233],
   [36, 37, 510, 410, 528, 467, 493],
   [76, 78, 93, 94, 104, 148, 162, 180, 221, 343, 407, 410, 412, 454, 471, 7, 61, 121, 238, 453, 470, 1, 62, 197, 462, 486, 208, 483],
   [40, 74, 104, 148, 162, 203, 221, 343, 345, 371, 405, 407, 410, 412, 428, 452, 458, 471, 227, 408, 238, 62, 197, 535, 536, 5, 175, 469, 1],
   [79, 507, 525, 477, 478, 152],
   [53, 79, 83, 162, 403, 409, 428, 458, 471, 507, 510, 525, 532, 411, 489, 524, 69, 522, 521, 534, 410, 453, 116, 168, 203, 537, 538, 47, 48, 307, 363, 375],
   [53, 63, 79, 403, 461, 471, 507, 515, 523, 525, 539, 71, 178, 411, 488, 494, 522, 521, 415, 48, 50, 193, 285, 306],
   [467, 491, 510],
   [5, 74, 162, 203, 371, 452, 469, 471, 516, 1, 175],
   [79, 104, 106, 162, 405, 406, 407, 412, 458, 471, 508, 510, 525, 539, 178, 453, 454, 524, 433, 522, 203, 227, 540, 61, 238, 62, 197, 542, 7, 470, 541, 1, 39, 121, 208, 257, 485, 31, 163, 252],
   [79, 162, 403, 458, 471, 490, 507, 515, 523, 525, 539, 543, 53, 178, 411, 453, 488, 489, 524, 69, 433, 522, 203, 241, 521, 68, 248, 445, 48, 50, 64, 193, 285],
   [53, 404, 411, 465, 471, 488, 515, 525, 540, 418, 489, 522, 521, 415, 48, 50, 424, 425, 426],
   [79, 162, 180, 403, 404, 411, 465, 488, 515, 525, 544, 545, 51, 271, 410, 418, 518, 522, 521, 48, 424, 425, 426],
   [79, 162, 178, 180, 403, 404, 411, 458, 465, 488, 515, 525, 544, 545, 546, 410, 418, 522, 521, 154, 195, 419, 437, 445],
   [79, 162, 403, 404, 411, 428, 458, 465, 471, 488, 510, 515, 525, 544, 547, 73, 230, 373, 410, 489, 68, 69, 189, 324, 413, 521, 154, 48, 50, 193, 306, 518, 53],
   [403, 515, 523, 69, 488, 324, 425, 68],
   [518, 525, 51],
   [106, 153, 407, 523, 61, 187, 194],
   [77, 123, 143, 403, 412, 507, 525, 62, 236, 244, 383, 14, 206, 297],
   [77, 123, 403, 507, 525, 411, 297, 376, 14],
   [143, 403, 405, 412, 507, 508, 510, 515, 523, 525, 544, 410, 411, 488, 489, 549, 64, 68, 69, 189, 241, 522, 548, 123, 521, 534, 539, 552, 553, 419, 225, 13, 295, 296, 14],
   [403, 458, 507, 510, 515, 523, 525, 544, 554, 73, 410, 411, 459, 488, 489, 522, 549, 64, 521, 547, 534, 539, 550, 419, 437, 445],
   [403, 458, 471, 510, 515, 523, 525, 555, 73, 459, 488, 456, 457, 52, 451, 550],
   [76, 78, 104, 148, 162, 230, 343, 371, 407, 410, 461, 471, 481, 539, 61, 71, 453, 520, 204, 234, 347, 483],
   [75, 104, 153, 162, 230, 363, 515, 32, 215, 216, 370, 17],
   [106, 188, 407, 61],
   [83, 104, 148, 162, 343, 407, 409, 428, 458, 471, 510, 525, 550, 555, 51, 226, 227, 453, 520, 168, 495, 12, 217, 496],
   [75, 79, 104, 162, 403, 510, 515, 559, 37, 73, 152, 558, 32, 215, 234],
   [162, 230, 371, 406, 407, 410, 490, 543, 61, 520, 204, 234, 7],
   [106, 162, 406, 407, 458, 510, 523, 555, 61, 255, 309, 490, 520, 213, 456, 463],
   [75, 79, 82, 104, 106, 148, 162, 180, 221, 343, 407, 410, 428, 458, 461, 490, 539, 562, 61, 71, 408, 520, 563, 7, 223, 467, 121, 122, 28, 176, 280, 476, 60],
   [79, 104, 148, 162, 343, 403, 407, 458, 510, 550, 555, 560, 61, 73, 152, 456, 497, 520, 561, 564, 153, 204, 541, 557, 7],
   [34, 76, 77, 78, 101, 112, 158, 171, 555],
   [41, 76, 79, 87, 162, 203, 280, 371, 410, 490, 530, 543, 29, 164, 316, 317, 22],
   [162, 203, 371, 406, 407, 410, 458, 490, 543, 227, 456, 520, 541, 468, 469],
   [106, 162, 406, 407, 510, 555, 559, 61, 255, 318, 490, 520],
   [106, 162, 406, 407, 510, 555, 569, 61, 255, 490, 520, 204, 213],
   [75, 162, 406, 407, 458, 510, 515, 523, 555, 570, 61, 255, 309, 490, 520, 456, 463, 204, 319, 8, 259, 320],
   [75, 106, 162, 406, 407, 458, 471, 510, 515, 523, 555, 568, 571, 226, 453, 488, 490, 520, 433, 492, 153, 279, 314, 315, 8],
   [510, 515, 555, 572, 410, 467, 490, 520, 541, 492, 493],
   [76, 77, 78, 104, 112, 162, 180, 339, 406, 410, 481, 507, 523, 543, 7, 120, 121, 411, 488, 520, 493, 506, 234],
   [75, 79, 82, 104, 148, 153, 162, 230, 363, 558, 176, 28, 80, 90, 174, 17],
   [82, 104, 148, 333, 28],
   [75, 79, 82, 98, 104, 162, 235, 576, 73, 152, 176, 215, 32],
   [39, 76, 78, 104, 106, 148, 162, 180, 343, 407, 410, 481, 539, 574, 279, 520],
   [75, 76, 77, 78, 83, 94, 162, 403, 406, 407, 409, 428, 471, 508, 510, 515, 523, 555, 73, 226, 227, 453, 461, 481, 488, 520, 71, 168, 433, 454, 495, 12, 283, 362, 363, 377, 476, 497, 34, 60, 101, 575, 577, 234, 578, 314, 8, 315, 346, 347, 348, 500, 142, 359, 24],
   [39, 79, 153, 403, 559, 73, 152, 564],
   [76, 77, 112, 162, 163, 339, 406, 555, 7, 120, 512, 41, 87, 164, 29, 316, 317, 22],
   [76, 77, 78, 79, 104, 162, 180, 406, 407, 410, 461, 471, 481, 543, 562, 61, 71, 453, 571, 7, 121, 483, 178, 474, 31, 252, 365, 27, 265, 581, 34, 35, 84, 87, 567, 15, 29, 220, 366, 399, 400, 22],
   [34, 35, 75, 76, 77, 78, 84, 87, 160, 162, 163, 203, 347, 371, 410, 471, 481, 543, 567, 15, 29, 220, 366, 399, 400, 22],
   [41, 76, 79, 87, 162, 203, 280, 365, 371, 410, 490, 543, 29, 164, 316, 317, 22],
   [29, 77, 141, 162, 24, 25, 265],
   [76, 77, 78, 104, 162, 163, 230, 371, 406, 410, 471, 481, 543, 583, 7, 112, 120, 121, 519, 581, 584, 101, 234, 500, 585, 142, 265, 27],
   [76, 77, 78, 79, 104, 280, 406, 471, 508, 555, 7, 34, 60, 120, 121, 512],
   [76, 78, 94, 104, 162, 403, 406, 407, 510, 555, 579, 580, 61, 73, 255, 461, 481, 520, 582, 71, 456, 571, 587, 7, 234, 586, 148, 497, 558],
   [83, 403, 409, 428, 458, 471, 510, 525, 555, 588, 73, 410, 453, 461, 568, 71, 168, 573, 12, 51, 496, 565, 584],
   [162, 406, 407, 510, 555, 410, 490, 520, 495, 283, 571, 541, 587, 39, 586],
   [75, 76, 77, 78, 79, 94, 104, 106, 162, 180, 221, 406, 407, 410, 461, 471, 481, 507, 515, 523, 543, 587, 7, 71, 121, 411, 456, 488, 519, 590, 82, 148, 497, 218, 505, 34, 40, 112, 120, 504, 28, 90, 122, 234, 243, 462],
   [75, 106, 153, 162, 406, 407, 458, 471, 510, 515, 523, 555, 571, 226, 227, 453, 488, 490, 520, 279, 433, 314, 315, 8],
   [75, 79, 403, 515, 73, 152, 209, 32],
   [76, 78, 79, 94, 104, 162, 403, 508, 510, 515, 523, 555, 588, 52, 73, 456, 461, 488, 520, 591, 71, 495, 571, 590, 592, 82, 148, 152, 497, 498, 505, 593, 60, 176, 576, 28, 234, 337, 370, 17],
   [83, 104, 403, 409, 428, 458, 471, 510, 515, 523, 525, 555, 589, 594, 52, 73, 410, 453, 456, 461, 488, 520, 568, 71, 168, 495, 573, 590, 12, 37, 51, 148, 496, 497, 498, 541, 559, 563],
   [403, 595, 73, 459, 522, 556, 521],
   [123, 143, 162, 412, 452, 490, 507, 508, 510, 516, 555, 596, 52, 411, 419, 427, 14, 296, 311],
   [123, 143, 162, 412, 490, 508, 510, 513, 555, 596, 597, 52, 62, 244, 419, 552, 182],
   [143, 162, 405, 412, 508, 225, 62, 190, 244],
   [77, 123, 143, 162, 403, 405, 412, 507, 508, 525, 596, 599, 411, 297, 14, 325, 62, 211, 244],
   [143, 405, 412, 508, 596, 600, 552, 553, 225],
   [40, 405, 490, 510, 555, 52, 419, 601, 13, 598],
   [405, 490, 510, 555, 596, 52, 419, 552, 553, 601, 13, 597],
   [123, 143, 162, 405, 412, 490, 508, 510, 555, 13, 52, 419, 597, 62, 182, 244],
   [75, 114, 160, 334, 364, 24, 131],
   [36, 74, 75, 76, 79, 87, 95, 104, 106, 109, 118, 153, 160, 162, 191, 280, 335, 405, 407, 471, 484, 490, 510, 555, 603, 52, 419, 600, 604, 13, 164, 350, 605, 47, 281, 3, 146, 155, 198, 273, 28],
   [403, 507, 525, 596, 411, 447, 329],
   [37, 76, 77, 79, 82, 104, 143, 148, 162, 180, 221, 403, 405, 412, 458, 459, 471, 507, 515, 522, 523, 525, 555, 596, 411, 456, 457, 488, 521, 602, 606, 52, 207, 446, 550, 205, 33, 326, 366, 398, 607, 290, 312, 62, 302, 304, 392, 14],
   [551, 559],
   [37, 74, 76, 82, 104, 106, 148, 162, 191, 405, 407, 428, 458, 515, 523, 555, 608, 609, 203, 488, 520, 601, 602, 606, 13, 36, 87, 164, 413, 605, 2, 270, 72, 189],
   [76, 104, 148, 162, 405, 412, 428, 458, 508, 539, 408, 509, 238, 62, 275, 300],
   [104, 148, 345, 490, 510, 555, 52, 419, 514, 610],
   [72, 515, 523, 189, 308, 309],
   [75, 162, 214, 406, 407, 467, 515, 192],
   [37, 74, 104, 106, 148, 191, 335, 343, 345, 407, 458, 471, 510, 555, 608, 609, 612, 456, 520, 613, 614, 270, 279, 472, 2, 3, 4, 146],
   [74, 106, 162, 406, 407, 452, 458, 471, 510, 516, 555, 457, 456, 459, 613, 230, 609, 614, 270, 279, 472, 2, 3, 4, 146],
   [41, 76, 77, 101, 405, 516, 555, 520, 52, 514, 601, 603, 604, 13, 137, 157, 356],
   [38, 74, 75, 76, 79, 95, 104, 106, 153, 160, 162, 191, 203, 207, 221, 335, 405, 407, 412, 458, 471, 555, 13, 62, 197, 290, 327, 393, 454, 513, 31, 87, 164, 280, 350, 390, 395, 28, 47, 155, 198],
   [77, 143, 162, 203, 207, 221, 403, 405, 412, 458, 507, 516, 525, 555, 596, 62, 197, 236, 302, 454, 52, 514, 304, 14, 287, 288],
   [1, 38, 106, 162, 203, 221, 371, 405, 406, 407, 412, 458, 619, 62, 197, 281, 454, 490, 618, 3],
   [75, 84, 95, 104, 160, 334, 364, 605, 134, 353, 355],
   [74, 75, 76, 106, 162, 191, 335, 403, 405, 406, 407, 412, 471, 507, 508, 510, 515, 516, 523, 525, 555, 596, 609, 615, 616, 617, 38, 160, 178, 203, 207, 411, 459, 488, 520, 522, 52, 446, 484, 490, 550, 154, 420, 286, 619, 620, 13, 62, 290, 393, 513, 87, 164, 621, 281, 360, 3],
   [75, 76, 79, 95, 104, 162, 403, 405, 412, 507, 508, 510, 516, 525, 555, 596, 615, 616, 617, 622, 203, 207, 411, 520, 52, 490, 514, 550, 154, 420, 286, 619, 13, 62, 290, 393, 513, 36, 87, 160, 164, 208, 280, 17, 258, 387, 29, 119],
   [76, 77, 162, 203, 207, 221, 412, 555, 619, 62, 290, 393, 513, 87, 125, 164],
   [76, 78, 93, 94, 162, 412, 508, 555, 238, 454, 481, 52, 420, 286, 310],
   [76, 78, 93, 625, 619, 624, 13],
   [76, 77, 79, 162, 203, 207, 403, 458, 459, 507, 515, 522, 523, 525, 555, 596, 623, 626, 78, 411, 456, 488, 521, 607, 52, 446, 518, 154, 205, 602, 33, 326, 366, 398],
   [76, 77, 405, 452, 471, 516, 555, 623, 627, 78, 520, 617, 52, 421, 601, 602, 603, 604, 13, 87, 125, 164],
   [75, 76, 77, 78, 87, 94, 96, 104, 162, 214, 230, 406, 407, 409, 515, 555, 39, 148, 164, 457, 456, 192, 7, 121, 122, 24, 126, 161, 346, 18, 88],
   [2, 74, 106, 191, 335, 406, 407, 471, 510, 516, 279, 470, 3, 4, 146],
   [75, 76, 77, 78, 87, 94, 106, 162, 214, 230, 406, 407, 471, 515, 555, 270, 457, 630, 456, 629, 145, 192, 527],
   [75, 76, 77, 104, 106, 162, 406, 407, 458, 471, 510, 515, 555, 623, 628, 78, 457, 456, 459, 613, 230, 609, 631, 34, 39, 101, 112, 148, 270, 630, 192, 7, 120, 121, 122, 500, 142, 359, 24],
   [75, 104, 109, 7, 121, 122],
   [75, 162, 203, 214, 230, 406, 407, 458, 471, 515, 555, 632, 226, 453, 490, 520, 433, 192, 592, 72],
   [83, 104, 111, 123, 143, 148, 338, 405, 412, 458, 507, 510, 632, 62, 244, 410, 490, 611, 231, 369, 391, 408],
   [34, 74, 76, 77, 78, 83, 93, 101, 104, 111, 141, 162, 180, 221, 406, 407, 412, 507, 523, 555, 596, 632, 24, 226, 227, 411, 461, 481, 488, 520, 71, 506, 590, 611, 635, 16, 82, 148, 179, 310, 337, 60, 501, 19, 103],
   [76, 78, 104, 162, 180, 406, 407, 555, 632, 226, 461, 481, 520, 71, 234, 590, 636, 17, 174],
   [34, 75, 76, 77, 78, 93, 96, 101, 104, 141, 162, 406, 407, 409, 412, 507, 508, 510, 555, 596, 632, 24, 226, 227, 411, 481, 520, 123, 495, 283, 362, 611, 633, 634, 635, 82, 310, 461, 60, 71, 592, 637, 80, 501, 19, 25, 196, 224, 20],
   [104, 632, 461, 71, 571, 590, 633, 148],
   [34, 76, 77, 78, 79, 83, 93, 94, 96, 104, 111, 141, 162, 338, 406, 407, 412, 508, 510, 523, 555, 632, 638, 24, 61, 255, 309, 453, 481, 520, 639, 203, 230, 417, 39, 82, 148, 633, 635, 310, 60, 185, 463, 72],
   [76, 78, 79, 93, 162, 203, 230, 299, 412, 555, 632, 39, 82, 635, 310, 60, 185, 592, 72],
   [83, 101, 111, 341, 19],
   [77, 101, 112, 123, 143, 162, 177, 403, 405, 412, 507, 508, 555, 596, 632, 60, 196, 411, 323, 401, 14],
   [75, 77, 83, 111, 112, 338, 339, 510, 596, 632, 410, 453, 517, 521, 10, 331],
   [34, 76, 77, 78, 83, 93, 101, 104, 111, 143, 162, 177, 180, 221, 338, 403, 406, 407, 412, 507, 523, 555, 566, 596, 632, 226, 227, 411, 461, 481, 488, 520, 71, 123, 506, 590, 611, 635, 16, 82, 148, 179, 310, 337, 642, 0, 60, 196, 644, 323, 643, 14, 322],
   [17, 104, 174],
   [34, 76, 77, 78, 83, 101, 162, 180, 406, 407, 507, 523, 555, 632, 226, 227, 411, 461, 481, 488, 520, 71, 234, 590, 646, 82, 506, 16, 30, 179, 642, 142, 645, 26],
   [77, 101, 123, 143, 162, 177, 403, 412, 507, 508, 555, 596, 632, 643, 60, 196, 411, 323, 402, 14],
   [75, 77, 96, 123, 150, 224, 21],
   [34, 76, 77, 78, 94, 162, 177, 403, 507, 508, 510, 515, 523, 555, 566, 596, 632, 641, 410, 411, 461, 481, 488, 71, 456, 571, 590, 592, 611, 647, 40, 82, 123, 505, 576, 635, 649, 30, 60, 196, 20, 648, 277, 382, 14],
   [34, 76, 77, 78, 96, 101, 104, 406, 632, 640, 650, 7, 120, 121, 500, 587, 142, 348, 362, 586, 39],
   [39, 162, 230, 632, 460, 590, 71],
   [76, 78, 106, 162, 230, 371, 406, 407, 555, 632, 61, 255, 481, 520, 570, 582, 7, 234, 257],
   [34, 75, 76, 77, 78, 93, 104, 162, 230, 371, 378, 406, 407, 412, 507, 555, 596, 632, 651, 652, 653, 40, 82, 148, 226, 411, 481, 574, 611, 635, 650, 141, 310, 637, 24, 60, 80, 501],
   [106, 406, 407, 510, 555, 632, 410, 490, 520, 493, 570, 279],
   [34, 75, 76, 77, 78, 93, 104, 162, 412, 508, 555, 632, 651, 652, 655, 40, 82, 123, 148, 230, 635, 653, 654, 310, 574, 650, 60, 141, 637, 649, 20, 24, 80, 196, 25],
   [162, 406, 407, 510, 555, 623, 226, 490, 520, 495, 283, 37, 655, 467, 634, 461, 592, 71],
   [79, 82, 162, 184, 185, 632],
   [72, 592, 632],
   [76, 77, 101, 177, 555, 51, 158, 171],
   [403, 404, 411, 525, 596, 632, 63, 269],
   [76, 162, 214, 230, 299, 403, 405, 412, 458, 555, 632, 659, 69, 410, 490, 658, 661, 178, 454, 238, 62, 212, 60, 163, 303],
   [162, 406, 407, 510, 555, 632, 656, 657, 660, 61, 255, 490, 520, 541, 662, 461, 571, 71],
   [77, 83, 111, 162, 338, 406, 407, 409, 458, 471, 510, 555, 632, 663, 12, 112, 410, 453, 490, 520, 34, 168, 227, 456, 468, 469, 491],
   [79, 104, 162, 180, 406, 407, 458, 515, 523, 555, 632, 664, 280, 410, 461, 488, 490, 519, 71, 456, 495, 571, 590, 148, 217, 218, 497],
   [79, 162, 632, 664, 665, 203, 230, 280, 659, 41, 82, 185],
   [76, 77, 83, 104, 162, 203, 214, 230, 406, 409, 428, 458, 471, 555, 632, 655, 664, 666, 7, 41, 87, 148, 410, 453, 467, 633, 24, 78, 121, 168, 12, 164, 351, 364, 18, 88, 120],
   [79, 104, 153, 458, 510, 515, 523, 555, 632, 655, 664, 666, 667, 280, 410, 461, 467, 488, 490, 519, 39, 71, 148, 456, 495, 497, 498, 559, 564, 31, 151],
   [75, 76, 77, 79, 83, 104, 406, 409, 428, 458, 471, 510, 515, 523, 555, 632, 664, 666, 667, 668, 7, 35, 36, 41, 78, 87, 112, 120, 121, 148, 164, 280, 410, 453, 461, 481, 488, 519, 71, 168, 344, 495, 497, 498, 653, 122, 24, 126, 336, 18],
   [75, 76, 77, 79, 96, 104, 162, 406, 407, 409, 510, 555, 632, 663, 666, 668, 669, 7, 87, 164, 227, 280, 410, 490, 519, 541, 584, 653, 78, 121, 148, 348, 24, 126, 161, 346, 18, 88],
   [79, 162, 406, 407, 510, 555, 632, 664, 666, 669, 670, 227, 280, 410, 490, 519, 530, 541, 527]]

def n0 : Nat := 333

theorem db_eq : T0.toList = transData.map transClause ++ certData.map (fun c => blockClause c.1 c.2.1) := by
  decide +kernel

theorem certs_ok : certData.all certOK = true := by decide +kernel

theorem proof_ok : checkLemmas T0 T1 n0 hintsLit 0 = true := by decide +kernel

theorem noSkip (p : Priorities 6) (hp : PriorityValid G p) : ¬ Perfect G 5 (skipRule p) := by
  intro hperf
  have hdb : ∀ D ∈ T0.toList, clauseSat (sig p) D := by
    rw [db_eq]
    intro D hD
    rcases List.mem_append.mp hD with h | h
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact trans_sat p x
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact block_sat hp hperf c (List.all_eq_true.mp certs_ok c hc)
  exact checkLemmas_sound hdb hintsLit 0 proof_ok (fun j hj => absurd hj (Nat.not_lt_zero j))

def P0 : Priorities 6 := fun v s prev =>
  match v.val, s.val, pcode prev with
  | 0, 0, 1 => [5, 4, 2, 1, 3]
  | 0, 0, 2 => [5, 1, 4, 2, 3]
  | 0, 0, 3 => [5, 4, 1, 2, 3]
  | 0, 0, 6 => [5, 3, 4, 1, 2]
  | 0, 1, 1 => [5, 4, 3, 2, 1]
  | 0, 1, 2 => [5, 4, 1, 3, 2]
  | 0, 1, 3 => [5, 4, 2, 1, 3]
  | 0, 1, 4 => [5, 2, 1, 3, 4]
  | 0, 2, 1 => [5, 4, 3, 1, 2]
  | 0, 2, 2 => [5, 1, 3, 4, 2]
  | 0, 2, 3 => [5, 4, 1, 3, 2]
  | 0, 2, 4 => [5, 1, 3, 2, 4]
  | 0, 3, 1 => [5, 4, 2, 3, 1]
  | 0, 3, 2 => [5, 4, 1, 3, 2]
  | 0, 3, 3 => [5, 1, 2, 4, 3]
  | 0, 3, 4 => [5, 1, 3, 2, 4]
  | 0, 4, 1 => [5, 4, 3, 1, 2]
  | 0, 4, 2 => [5, 1, 3, 2, 4]
  | 0, 4, 3 => [5, 1, 2, 4, 3]
  | 0, 4, 4 => [5, 1, 2, 3, 4]
  | 0, _, _ => [1, 2, 3, 4, 5]
  | 1, 0, 0 => [5, 4, 2, 3, 0]
  | 1, 0, 2 => [5, 4, 3, 2, 0]
  | 1, 0, 3 => [5, 4, 2, 0, 3]
  | 1, 0, 4 => [5, 0, 3, 2, 4]
  | 1, 1, 0 => [5, 4, 0, 2, 3]
  | 1, 1, 2 => [5, 0, 2, 3, 4]
  | 1, 1, 3 => [5, 2, 0, 3, 4]
  | 1, 1, 4 => [5, 0, 3, 2, 4]
  | 1, 1, 6 => [5, 4, 3, 2, 0]
  | 1, 2, 0 => [5, 4, 2, 3, 0]
  | 1, 2, 2 => [5, 4, 3, 0, 2]
  | 1, 2, 3 => [5, 0, 2, 4, 3]
  | 1, 2, 4 => [5, 0, 3, 2, 4]
  | 1, 3, 0 => [5, 4, 2, 0, 3]
  | 1, 3, 2 => [5, 0, 3, 4, 2]
  | 1, 3, 3 => [5, 4, 2, 0, 3]
  | 1, 3, 4 => [5, 0, 2, 3, 4]
  | 1, 4, 0 => [5, 3, 4, 2, 0]
  | 1, 4, 2 => [5, 0, 4, 3, 2]
  | 1, 4, 3 => [5, 0, 2, 4, 3]
  | 1, 4, 4 => [5, 0, 3, 2, 4]
  | 1, _, _ => [0, 2, 3, 4, 5]
  | 2, 0, 0 => [4, 1, 3, 0]
  | 2, 0, 1 => [4, 3, 1, 0]
  | 2, 0, 3 => [1, 4, 0, 3]
  | 2, 0, 4 => [1, 3, 4, 0]
  | 2, 1, 0 => [4, 3, 1, 0]
  | 2, 1, 1 => [0, 3, 4, 1]
  | 2, 1, 3 => [4, 0, 1, 3]
  | 2, 2, 0 => [3, 1, 0, 4]
  | 2, 2, 1 => [3, 0, 4, 1]
  | 2, 2, 3 => [0, 3, 1, 4]
  | 2, 2, 4 => [1, 3, 0, 4]
  | 2, 2, 6 => [4, 1, 3, 0]
  | 2, 3, 0 => [1, 3, 4, 0]
  | 2, 3, 1 => [4, 3, 0, 1]
  | 2, 3, 3 => [0, 1, 4, 3]
  | 2, 3, 4 => [0, 3, 1, 4]
  | 2, 4, 0 => [1, 3, 0, 4]
  | 2, 4, 1 => [0, 3, 4, 1]
  | 2, 4, 3 => [0, 4, 1, 3]
  | 2, 4, 4 => [1, 0, 3, 4]
  | 2, _, _ => [0, 1, 3, 4]
  | 3, 0, 0 => [1, 2, 4, 0]
  | 3, 0, 1 => [4, 2, 0, 1]
  | 3, 0, 2 => [4, 0, 1, 2]
  | 3, 0, 4 => [1, 0, 2, 4]
  | 3, 1, 0 => [4, 1, 2, 0]
  | 3, 1, 1 => [4, 2, 0, 1]
  | 3, 1, 2 => [0, 1, 4, 2]
  | 3, 1, 4 => [0, 2, 1, 4]
  | 3, 2, 0 => [1, 4, 0, 2]
  | 3, 2, 1 => [4, 2, 0, 1]
  | 3, 2, 2 => [0, 1, 4, 2]
  | 3, 2, 4 => [2, 0, 1, 4]
  | 3, 3, 0 => [1, 0, 4, 2]
  | 3, 3, 1 => [0, 4, 1, 2]
  | 3, 3, 2 => [4, 0, 1, 2]
  | 3, 3, 4 => [0, 1, 4, 2]
  | 3, 3, 6 => [2, 4, 1, 0]
  | 3, 4, 0 => [1, 2, 4, 0]
  | 3, 4, 1 => [0, 4, 2, 1]
  | 3, 4, 2 => [1, 4, 0, 2]
  | 3, 4, 4 => [0, 2, 1, 4]
  | 3, _, _ => [0, 1, 2, 4]
  | 4, 0, 0 => [5, 1, 3, 2, 0]
  | 4, 0, 1 => [5, 3, 1, 2, 0]
  | 4, 0, 2 => [5, 1, 0, 3, 2]
  | 4, 0, 3 => [5, 1, 2, 0, 3]
  | 4, 1, 0 => [5, 1, 0, 3, 2]
  | 4, 1, 1 => [5, 0, 2, 3, 1]
  | 4, 1, 2 => [5, 0, 3, 1, 2]
  | 4, 1, 3 => [5, 0, 1, 2, 3]
  | 4, 2, 0 => [5, 1, 3, 2, 0]
  | 4, 2, 1 => [5, 0, 2, 3, 1]
  | 4, 2, 2 => [5, 0, 3, 1, 2]
  | 4, 2, 3 => [5, 1, 2, 0, 3]
  | 4, 3, 0 => [5, 1, 2, 3, 0]
  | 4, 3, 1 => [5, 0, 3, 2, 1]
  | 4, 3, 2 => [5, 1, 3, 0, 2]
  | 4, 3, 3 => [5, 0, 2, 1, 3]
  | 4, 4, 0 => [1, 5, 2, 0, 3]
  | 4, 4, 1 => [5, 0, 3, 2, 1]
  | 4, 4, 2 => [5, 0, 2, 1, 3]
  | 4, 4, 3 => [5, 2, 0, 3, 1]
  | 4, 4, 6 => [5, 1, 3, 2, 0]
  | 4, _, _ => [0, 1, 2, 3, 5]
  | 5, _, _ => [0, 1, 4]
  | _, _, _ => []

theorem P0_valid_none : ∀ v s : Fin 6,
    (P0 v s none).Nodup ∧ ∀ w, w ∈ P0 v s none ↔ G.adj v w = true := by decide +kernel

theorem P0_valid_some : ∀ v s x : Fin 6,
    (P0 v s (some x)).Nodup ∧ ∀ w, w ∈ P0 v s (some x) ↔ G.adj v w = true := by decide +kernel

theorem P0_valid : PriorityValid G P0 := by
  intro v s prev
  cases prev with
  | none => exact P0_valid_none v s
  | some x => exact P0_valid_some v s x

def exLookup (v s : Fin 6) (prev : Option (Fin 6)) (mask : Fin 6 → Bool) : Option (Fin 6) :=
  match v.val, s.val, prev with
  | 3, 2, some ⟨4, _⟩ =>
    if !mask 0 && !mask 2 && !mask 4 then
      if !mask 1 then some 1 else some 4
    else none
  | 2, 3, some ⟨3, _⟩ =>
    if !mask 0 && mask 1 && !mask 3 && !mask 4 then some 4 else none
  | 2, 3, some ⟨4, _⟩ =>
    if !mask 0 && !mask 1 && !mask 3 && !mask 4 then some 4 else none
  | _, _, _ => none

def rA : Rule 6 := fun v s prev mask =>
  match exLookup v s prev mask with
  | some w => if G.adj v w && !(mask w) then some w else skipRule P0 v s prev mask
  | none => skipRule P0 v s prev mask

theorem rA_cases (v s : Fin 6) (prev : Option (Fin 6)) (mask : Fin 6 → Bool) :
    rA v s prev mask = skipRule P0 v s prev mask ∨
    ∃ w, rA v s prev mask = some w ∧ G.adj v w = true ∧ mask w = false := by
  unfold rA
  split
  · rename_i w _
    by_cases h : (G.adj v w && !(mask w)) = true
    · right
      refine ⟨w, by simp only [h, ↓reduceIte], ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h
    · left; simp only [h, Bool.false_eq_true, ↓reduceIte]
  · left; rfl

theorem rA_legal : Legal G rA := by
  intro v s prev mask
  rcases rA_cases v s prev mask with h | ⟨w, h, h1, h2⟩
  · have hs := skip_legal P0_valid v s prev mask
    rw [h]; exact hs
  · rw [h]; exact ⟨h1, h2⟩

structure FVec where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool

def fV (m : FVec) : Failure 6 := fun u v =>
  match u.val, v.val with
  | 0, 1 | 1, 0 => m.b0
  | 0, 2 | 2, 0 => m.b1
  | 0, 3 | 3, 0 => m.b2
  | 0, 4 | 4, 0 => m.b3
  | 0, 5 | 5, 0 => m.b4
  | 1, 2 | 2, 1 => m.b5
  | 1, 3 | 3, 1 => m.b6
  | 1, 4 | 4, 1 => m.b7
  | 1, 5 | 5, 1 => m.b8
  | 2, 3 | 3, 2 => m.b9
  | 2, 4 | 4, 2 => m.b10
  | 3, 4 | 4, 3 => m.b11
  | 4, 5 | 5, 4 => m.b12
  | _, _ => false

def fvecOf (f : Failure 6) : FVec :=
  ⟨f 0 1, f 0 2, f 0 3, f 0 4, f 0 5, f 1 2, f 1 3, f 1 4, f 1 5, f 2 3, f 2 4, f 3 4, f 4 5⟩

theorem fV_of {f : Failure 6} (hf : FailureValid G f) (u v : Fin 6) :
    fV (fvecOf f) u v = f u v := by
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  have hsym := hf.1
  have hadj := hf.2
  have hfalse : ∀ a b : Fin 6, adjB a b = false → f a b = false := by
    intro a b hab
    cases h : f a b with
    | false => rfl
    | true =>
      have := hadj a b h
      simp [G, hab] at this
  match u, hu, v, hv with
  | 0, _, 0, _ => exact (hfalse 0 0 rfl).symm
  | 0, _, 1, _ => rfl
  | 0, _, 2, _ => rfl
  | 0, _, 3, _ => rfl
  | 0, _, 4, _ => rfl
  | 0, _, 5, _ => rfl
  | 1, _, 0, _ => exact (hsym 0 1).symm
  | 1, _, 1, _ => exact (hfalse 1 1 rfl).symm
  | 1, _, 2, _ => rfl
  | 1, _, 3, _ => rfl
  | 1, _, 4, _ => rfl
  | 1, _, 5, _ => rfl
  | 2, _, 0, _ => exact (hsym 0 2).symm
  | 2, _, 1, _ => exact (hsym 1 2).symm
  | 2, _, 2, _ => exact (hfalse 2 2 rfl).symm
  | 2, _, 3, _ => rfl
  | 2, _, 4, _ => rfl
  | 2, _, 5, _ => exact (hfalse 2 5 rfl).symm
  | 3, _, 0, _ => exact (hsym 0 3).symm
  | 3, _, 1, _ => exact (hsym 1 3).symm
  | 3, _, 2, _ => exact (hsym 2 3).symm
  | 3, _, 3, _ => exact (hfalse 3 3 rfl).symm
  | 3, _, 4, _ => rfl
  | 3, _, 5, _ => exact (hfalse 3 5 rfl).symm
  | 4, _, 0, _ => exact (hsym 0 4).symm
  | 4, _, 1, _ => exact (hsym 1 4).symm
  | 4, _, 2, _ => exact (hsym 2 4).symm
  | 4, _, 3, _ => exact (hsym 3 4).symm
  | 4, _, 4, _ => exact (hfalse 4 4 rfl).symm
  | 4, _, 5, _ => rfl
  | 5, _, 0, _ => exact (hsym 0 5).symm
  | 5, _, 1, _ => exact (hsym 1 5).symm
  | 5, _, 2, _ => exact (hfalse 5 2 rfl).symm
  | 5, _, 3, _ => exact (hfalse 5 3 rfl).symm
  | 5, _, 4, _ => exact (hsym 4 5).symm
  | 5, _, 5, _ => exact (hfalse 5 5 rfl).symm
  | _ + 6, hu, _, _ => absurd hu (by omega)
  | _, _, _ + 6, hv => absurd hv (by omega)

theorem localMask_fV {f : Failure 6} (hf : FailureValid G f) :
    ∀ v, localMask G (fV (fvecOf f)) v = localMask G f v := by
  intro v; funext w; simp only [localMask, fV_of hf]

theorem live_fV {f : Failure 6} (hf : FailureValid G f) (u v : Fin 6) :
    live G (fV (fvecOf f)) u v = live G f u v := by
  simp only [live, fV_of hf]

def delivOf : Option (Packet 6) → Bool
  | some (_, v) => v == 5
  | none => false

theorem delivOf_sound : ∀ o : Option (Packet 6), delivOf o = true → ∃ prev, o = some (prev, 5)
  | some (prev, v), h => ⟨prev, by simp only [delivOf, beq_iff_eq] at h; rw [h]⟩
  | none, h => by simp [delivOf] at h

def delivLoopV (m : FVec) (s : Fin 6) : Nat → Option (Packet 6) → Bool
  | 0, o => delivOf o
  | _ + 1, none => false
  | k + 1, some (prev, v) =>
    if v == 5 then true
    else delivLoopV m s k (advance G 5 s rA (fV m) (some (prev, v)))

theorem delivLoopV_sound (m : FVec) (s : Fin 6) :
    ∀ (msteps k : Nat), delivLoopV m s msteps (run G 5 s rA (fV m) k) = true →
      ∃ k' prev, run G 5 s rA (fV m) k' = some (prev, 5)
  | 0, k, h => let ⟨prev, hp⟩ := delivOf_sound _ h; ⟨k, prev, hp⟩
  | msteps + 1, k, h => by
    cases hr : run G 5 s rA (fV m) k with
    | none => rw [hr] at h; simp [delivLoopV] at h
    | some pv =>
      rcases pv with ⟨prev, v⟩
      rw [hr] at h
      simp only [delivLoopV] at h
      by_cases hv : v == 5
      · exact ⟨k, prev, by simp only [beq_iff_eq] at hv; rw [← hv]; exact hr⟩
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
        have hstep : advance G 5 s rA (fV m) (some (prev, v)) = run G 5 s rA (fV m) (k + 1) := by
          simp [run, hr]
        rw [hstep] at h
        exact delivLoopV_sound m s msteps (k + 1) h

def delivV (m : FVec) (s : Fin 6) : Bool := delivLoopV m s 12 (some (none, s))

def reachStepV (m : FVec) (R : List (Fin 6)) : List (Fin 6) :=
  allF.filter (fun w => R.contains w || R.any (fun v => live G (fV m) v w))

def reachSetV (m : FVec) (s : Fin 6) : List (Fin 6) :=
  reachStepV m (reachStepV m (reachStepV m (reachStepV m (reachStepV m [s]))))

def closedBV (m : FVec) (R : List (Fin 6)) : Bool :=
  R.all (fun v => allF.all (fun w => !(live G (fV m) v w) || R.contains w))

def okV (m : FVec) (s : Fin 6) : Bool :=
  s == 5 || delivV m s ||
    (let R := reachSetV m s
     R.contains s && !(R.contains 5) && closedBV m R)

def allBool (p : Bool → Bool) : Bool := p false && p true

theorem allBool_sound {p : Bool → Bool} (h : allBool p = true) (b : Bool) : p b = true := by
  cases b
  · exact (Bool.and_eq_true _ _ |>.mp h).1
  · exact (Bool.and_eq_true _ _ |>.mp h).2

def chunkV (b0 b1 b2 b3 : Bool) (s : Fin 6) : Bool :=
  allBool fun b4 => allBool fun b5 => allBool fun b6 =>
  allBool fun b7 => allBool fun b8 => allBool fun b9 =>
  allBool fun b10 => allBool fun b11 => allBool fun b12 =>
    okV ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ s

theorem chunk_0000_0 : chunkV false false false false 0 = true := by decide +kernel
theorem chunk_0000_1 : chunkV false false false false 1 = true := by decide +kernel
theorem chunk_0000_2 : chunkV false false false false 2 = true := by decide +kernel
theorem chunk_0000_3 : chunkV false false false false 3 = true := by decide +kernel
theorem chunk_0000_4 : chunkV false false false false 4 = true := by decide +kernel
theorem chunk_0001_0 : chunkV false false false true 0 = true := by decide +kernel
theorem chunk_0001_1 : chunkV false false false true 1 = true := by decide +kernel
theorem chunk_0001_2 : chunkV false false false true 2 = true := by decide +kernel
theorem chunk_0001_3 : chunkV false false false true 3 = true := by decide +kernel
theorem chunk_0001_4 : chunkV false false false true 4 = true := by decide +kernel
theorem chunk_0010_0 : chunkV false false true false 0 = true := by decide +kernel
theorem chunk_0010_1 : chunkV false false true false 1 = true := by decide +kernel
theorem chunk_0010_2 : chunkV false false true false 2 = true := by decide +kernel
theorem chunk_0010_3 : chunkV false false true false 3 = true := by decide +kernel
theorem chunk_0010_4 : chunkV false false true false 4 = true := by decide +kernel
theorem chunk_0011_0 : chunkV false false true true 0 = true := by decide +kernel
theorem chunk_0011_1 : chunkV false false true true 1 = true := by decide +kernel
theorem chunk_0011_2 : chunkV false false true true 2 = true := by decide +kernel
theorem chunk_0011_3 : chunkV false false true true 3 = true := by decide +kernel
theorem chunk_0011_4 : chunkV false false true true 4 = true := by decide +kernel
theorem chunk_0100_0 : chunkV false true false false 0 = true := by decide +kernel
theorem chunk_0100_1 : chunkV false true false false 1 = true := by decide +kernel
theorem chunk_0100_2 : chunkV false true false false 2 = true := by decide +kernel
theorem chunk_0100_3 : chunkV false true false false 3 = true := by decide +kernel
theorem chunk_0100_4 : chunkV false true false false 4 = true := by decide +kernel
theorem chunk_0101_0 : chunkV false true false true 0 = true := by decide +kernel
theorem chunk_0101_1 : chunkV false true false true 1 = true := by decide +kernel
theorem chunk_0101_2 : chunkV false true false true 2 = true := by decide +kernel
theorem chunk_0101_3 : chunkV false true false true 3 = true := by decide +kernel
theorem chunk_0101_4 : chunkV false true false true 4 = true := by decide +kernel
theorem chunk_0110_0 : chunkV false true true false 0 = true := by decide +kernel
theorem chunk_0110_1 : chunkV false true true false 1 = true := by decide +kernel
theorem chunk_0110_2 : chunkV false true true false 2 = true := by decide +kernel
theorem chunk_0110_3 : chunkV false true true false 3 = true := by decide +kernel
theorem chunk_0110_4 : chunkV false true true false 4 = true := by decide +kernel
theorem chunk_0111_0 : chunkV false true true true 0 = true := by decide +kernel
theorem chunk_0111_1 : chunkV false true true true 1 = true := by decide +kernel
theorem chunk_0111_2 : chunkV false true true true 2 = true := by decide +kernel
theorem chunk_0111_3 : chunkV false true true true 3 = true := by decide +kernel
theorem chunk_0111_4 : chunkV false true true true 4 = true := by decide +kernel
theorem chunk_1000_0 : chunkV true false false false 0 = true := by decide +kernel
theorem chunk_1000_1 : chunkV true false false false 1 = true := by decide +kernel
theorem chunk_1000_2 : chunkV true false false false 2 = true := by decide +kernel
theorem chunk_1000_3 : chunkV true false false false 3 = true := by decide +kernel
theorem chunk_1000_4 : chunkV true false false false 4 = true := by decide +kernel
theorem chunk_1001_0 : chunkV true false false true 0 = true := by decide +kernel
theorem chunk_1001_1 : chunkV true false false true 1 = true := by decide +kernel
theorem chunk_1001_2 : chunkV true false false true 2 = true := by decide +kernel
theorem chunk_1001_3 : chunkV true false false true 3 = true := by decide +kernel
theorem chunk_1001_4 : chunkV true false false true 4 = true := by decide +kernel
theorem chunk_1010_0 : chunkV true false true false 0 = true := by decide +kernel
theorem chunk_1010_1 : chunkV true false true false 1 = true := by decide +kernel
theorem chunk_1010_2 : chunkV true false true false 2 = true := by decide +kernel
theorem chunk_1010_3 : chunkV true false true false 3 = true := by decide +kernel
theorem chunk_1010_4 : chunkV true false true false 4 = true := by decide +kernel
theorem chunk_1011_0 : chunkV true false true true 0 = true := by decide +kernel
theorem chunk_1011_1 : chunkV true false true true 1 = true := by decide +kernel
theorem chunk_1011_2 : chunkV true false true true 2 = true := by decide +kernel
theorem chunk_1011_3 : chunkV true false true true 3 = true := by decide +kernel
theorem chunk_1011_4 : chunkV true false true true 4 = true := by decide +kernel
theorem chunk_1100_0 : chunkV true true false false 0 = true := by decide +kernel
theorem chunk_1100_1 : chunkV true true false false 1 = true := by decide +kernel
theorem chunk_1100_2 : chunkV true true false false 2 = true := by decide +kernel
theorem chunk_1100_3 : chunkV true true false false 3 = true := by decide +kernel
theorem chunk_1100_4 : chunkV true true false false 4 = true := by decide +kernel
theorem chunk_1101_0 : chunkV true true false true 0 = true := by decide +kernel
theorem chunk_1101_1 : chunkV true true false true 1 = true := by decide +kernel
theorem chunk_1101_2 : chunkV true true false true 2 = true := by decide +kernel
theorem chunk_1101_3 : chunkV true true false true 3 = true := by decide +kernel
theorem chunk_1101_4 : chunkV true true false true 4 = true := by decide +kernel
theorem chunk_1110_0 : chunkV true true true false 0 = true := by decide +kernel
theorem chunk_1110_1 : chunkV true true true false 1 = true := by decide +kernel
theorem chunk_1110_2 : chunkV true true true false 2 = true := by decide +kernel
theorem chunk_1110_3 : chunkV true true true false 3 = true := by decide +kernel
theorem chunk_1110_4 : chunkV true true true false 4 = true := by decide +kernel
theorem chunk_1111_0 : chunkV true true true true 0 = true := by decide +kernel
theorem chunk_1111_1 : chunkV true true true true 1 = true := by decide +kernel
theorem chunk_1111_2 : chunkV true true true true 2 = true := by decide +kernel
theorem chunk_1111_3 : chunkV true true true true 3 = true := by decide +kernel
theorem chunk_1111_4 : chunkV true true true true 4 = true := by decide +kernel

theorem chunk_all (b0 b1 b2 b3 : Bool) (s : Fin 6) (hs : s ≠ 5) : chunkV b0 b1 b2 b3 s = true := by
  rcases s with ⟨sv, hlt⟩
  match b0, b1, b2, b3, sv, hlt with
  | false, false, false, false, 0, _ => exact chunk_0000_0
  | false, false, false, false, 1, _ => exact chunk_0000_1
  | false, false, false, false, 2, _ => exact chunk_0000_2
  | false, false, false, false, 3, _ => exact chunk_0000_3
  | false, false, false, false, 4, _ => exact chunk_0000_4
  | false, false, false, true, 0, _ => exact chunk_0001_0
  | false, false, false, true, 1, _ => exact chunk_0001_1
  | false, false, false, true, 2, _ => exact chunk_0001_2
  | false, false, false, true, 3, _ => exact chunk_0001_3
  | false, false, false, true, 4, _ => exact chunk_0001_4
  | false, false, true, false, 0, _ => exact chunk_0010_0
  | false, false, true, false, 1, _ => exact chunk_0010_1
  | false, false, true, false, 2, _ => exact chunk_0010_2
  | false, false, true, false, 3, _ => exact chunk_0010_3
  | false, false, true, false, 4, _ => exact chunk_0010_4
  | false, false, true, true, 0, _ => exact chunk_0011_0
  | false, false, true, true, 1, _ => exact chunk_0011_1
  | false, false, true, true, 2, _ => exact chunk_0011_2
  | false, false, true, true, 3, _ => exact chunk_0011_3
  | false, false, true, true, 4, _ => exact chunk_0011_4
  | false, true, false, false, 0, _ => exact chunk_0100_0
  | false, true, false, false, 1, _ => exact chunk_0100_1
  | false, true, false, false, 2, _ => exact chunk_0100_2
  | false, true, false, false, 3, _ => exact chunk_0100_3
  | false, true, false, false, 4, _ => exact chunk_0100_4
  | false, true, false, true, 0, _ => exact chunk_0101_0
  | false, true, false, true, 1, _ => exact chunk_0101_1
  | false, true, false, true, 2, _ => exact chunk_0101_2
  | false, true, false, true, 3, _ => exact chunk_0101_3
  | false, true, false, true, 4, _ => exact chunk_0101_4
  | false, true, true, false, 0, _ => exact chunk_0110_0
  | false, true, true, false, 1, _ => exact chunk_0110_1
  | false, true, true, false, 2, _ => exact chunk_0110_2
  | false, true, true, false, 3, _ => exact chunk_0110_3
  | false, true, true, false, 4, _ => exact chunk_0110_4
  | false, true, true, true, 0, _ => exact chunk_0111_0
  | false, true, true, true, 1, _ => exact chunk_0111_1
  | false, true, true, true, 2, _ => exact chunk_0111_2
  | false, true, true, true, 3, _ => exact chunk_0111_3
  | false, true, true, true, 4, _ => exact chunk_0111_4
  | true, false, false, false, 0, _ => exact chunk_1000_0
  | true, false, false, false, 1, _ => exact chunk_1000_1
  | true, false, false, false, 2, _ => exact chunk_1000_2
  | true, false, false, false, 3, _ => exact chunk_1000_3
  | true, false, false, false, 4, _ => exact chunk_1000_4
  | true, false, false, true, 0, _ => exact chunk_1001_0
  | true, false, false, true, 1, _ => exact chunk_1001_1
  | true, false, false, true, 2, _ => exact chunk_1001_2
  | true, false, false, true, 3, _ => exact chunk_1001_3
  | true, false, false, true, 4, _ => exact chunk_1001_4
  | true, false, true, false, 0, _ => exact chunk_1010_0
  | true, false, true, false, 1, _ => exact chunk_1010_1
  | true, false, true, false, 2, _ => exact chunk_1010_2
  | true, false, true, false, 3, _ => exact chunk_1010_3
  | true, false, true, false, 4, _ => exact chunk_1010_4
  | true, false, true, true, 0, _ => exact chunk_1011_0
  | true, false, true, true, 1, _ => exact chunk_1011_1
  | true, false, true, true, 2, _ => exact chunk_1011_2
  | true, false, true, true, 3, _ => exact chunk_1011_3
  | true, false, true, true, 4, _ => exact chunk_1011_4
  | true, true, false, false, 0, _ => exact chunk_1100_0
  | true, true, false, false, 1, _ => exact chunk_1100_1
  | true, true, false, false, 2, _ => exact chunk_1100_2
  | true, true, false, false, 3, _ => exact chunk_1100_3
  | true, true, false, false, 4, _ => exact chunk_1100_4
  | true, true, false, true, 0, _ => exact chunk_1101_0
  | true, true, false, true, 1, _ => exact chunk_1101_1
  | true, true, false, true, 2, _ => exact chunk_1101_2
  | true, true, false, true, 3, _ => exact chunk_1101_3
  | true, true, false, true, 4, _ => exact chunk_1101_4
  | true, true, true, false, 0, _ => exact chunk_1110_0
  | true, true, true, false, 1, _ => exact chunk_1110_1
  | true, true, true, false, 2, _ => exact chunk_1110_2
  | true, true, true, false, 3, _ => exact chunk_1110_3
  | true, true, true, false, 4, _ => exact chunk_1110_4
  | true, true, true, true, 0, _ => exact chunk_1111_0
  | true, true, true, true, 1, _ => exact chunk_1111_1
  | true, true, true, true, 2, _ => exact chunk_1111_2
  | true, true, true, true, 3, _ => exact chunk_1111_3
  | true, true, true, true, 4, _ => exact chunk_1111_4
  | _, _, _, _, 5, _ => exact absurd rfl hs
  | _, _, _, _, _ + 6, hlt => exact absurd hlt (by omega)

theorem okV_all (m : FVec) (s : Fin 6) : okV m s = true := by
  by_cases hs : s = 5
  · subst hs; simp [okV]
  rcases m with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩
  have h := chunk_all b0 b1 b2 b3 s hs
  unfold chunkV at h
  exact allBool_sound (allBool_sound (allBool_sound (allBool_sound (allBool_sound
    (allBool_sound (allBool_sound (allBool_sound (allBool_sound h b4) b5) b6)
    b7) b8) b9) b10) b11) b12

theorem rA_perfect : Perfect G 5 rA := by
  refine ⟨rA_legal, ?_⟩
  intro f hf source hreach
  have hm := localMask_fV hf
  have hr : Reaches G (fV (fvecOf f)) source 5 := reaches_congr (live_fV hf) hreach
  have hok := okV_all (fvecOf f) source
  simp only [okV, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
  rcases hok with (h5 | hd) | ⟨⟨hs, h5n⟩, hc⟩
  · subst h5; exact ⟨0, none, rfl⟩
  · obtain ⟨k', prev, hrun⟩ := delivLoopV_sound (fvecOf f) source 12 0 hd
    exact ⟨k', prev, by rw [run_congr hm]; exact hrun⟩
  · exfalso
    have hclosed : ∀ v ∈ reachSetV (fvecOf f) source, ∀ w,
        live G (fV (fvecOf f)) v w = true → w ∈ reachSetV (fvecOf f) source := by
      intro v hv w hw
      simp only [closedBV, List.all_eq_true] at hc
      have h1 := hc v hv w (mem_allF w)
      simp only [hw, Bool.not_true, Bool.false_or] at h1
      exact List.contains_iff_mem.mp h1
    have h2 := reaches_closed hclosed (List.contains_iff_mem.mp hs) hr
    have h3 := List.contains_iff_mem.mpr h2
    rw [h5n] at h3
    cases h3

theorem refutation : ¬ SourceMatchedSkippingQuestion := by
  intro hQ
  obtain ⟨p, hp, hperf⟩ := hQ 6 G 5 ⟨rA, rA_perfect⟩
  exact noSkip p hp hperf

end BRW10

theorem BR.solution : ¬ Reserve.W10Net.SourceSkipping.SourceMatchedSkippingQuestion :=
  BRW10.refutation
