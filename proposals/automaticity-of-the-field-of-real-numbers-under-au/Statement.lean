/-!
Open Problem SE1067 (`arXiv:1410.5197v1`, Section 1):
Is the field of real numbers `R = (R, +, *, 0, 1)` automatic with respect to Büchi/Muller
ordinal automata accepting infinite `alpha`-words for some ordinal `alpha >= omega^2`?

Primary Source:
- Alexander Kartzow,
  "The field of the Reals and the Random Graph are not Finite-Word Ordinal-Automatic",
  arXiv:1410.5197v1 [cs.FL], Oct 2014, Section 1 and Section 2.
-/

namespace DriveCurated.Batch258.SE1067

-- =========================================================================
-- Constructive Dedekind Reals over Exact Rationals (`RatQ`)
-- =========================================================================

structure RatQ : Type where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq

def RatQ.zero : RatQ := ⟨0, 1, Nat.zero_lt_one⟩
def RatQ.one : RatQ := ⟨1, 1, Nat.zero_lt_one⟩

def RatQ.neg (a : RatQ) : RatQ := ⟨-a.num, a.den, a.den_pos⟩

def RatQ.add (a b : RatQ) : RatQ :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
   a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatQ.mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

abbrev RatQ.eqv (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

abbrev RatQ.lt (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

structure DedekindReal : Type where
  cut : RatQ → Prop
  respects_eqv : ∀ a b, RatQ.eqv a b → (cut a ↔ cut b)
  nonempty : ∃ a, cut a
  bounded : ∃ b, ¬ cut b
  downward : ∀ a b, cut b → RatQ.lt a b → cut a
  no_max : ∀ a, cut a → ∃ b, cut b ∧ RatQ.lt a b

def DedekindReal.eqv (x y : DedekindReal) : Prop :=
  ∀ q, x.cut q ↔ y.cut q

def DedekindReal.isZero (x : DedekindReal) : Prop :=
  ∀ q, x.cut q ↔ RatQ.lt q RatQ.zero

def DedekindReal.isOne (x : DedekindReal) : Prop :=
  ∀ q, x.cut q ↔ RatQ.lt q RatQ.one

def DedekindReal.isSum (x y z : DedekindReal) : Prop :=
  ∀ q, z.cut q ↔ ∃ a b, x.cut a ∧ y.cut b ∧ RatQ.lt q (RatQ.add a b)

def DedekindReal.isNeg (x y : DedekindReal) : Prop :=
  ∀ q, y.cut q ↔ ∃ r, RatQ.lt q (RatQ.neg r) ∧ ¬ x.cut r

def DedekindReal.nonneg (x : DedekindReal) : Prop :=
  ∀ q, RatQ.lt q RatQ.zero → x.cut q

def DedekindReal.isProdNonneg (x y z : DedekindReal) : Prop :=
  x.nonneg ∧ y.nonneg ∧ z.nonneg ∧
  ∀ q, RatQ.lt RatQ.zero q →
    (z.cut q ↔ ∃ a b, RatQ.lt RatQ.zero a ∧ RatQ.lt RatQ.zero b ∧
      x.cut a ∧ y.cut b ∧ RatQ.lt q (RatQ.mul a b))

/-- Full multiplication relation `x * y = z` across all signs on `DedekindReal`. -/
def DedekindReal.isProd (x y z : DedekindReal) : Prop :=
  ∃ nx ny nz : DedekindReal,
    x.isNeg nx ∧ y.isNeg ny ∧ z.isNeg nz ∧
    ((x.nonneg ∧ y.nonneg ∧ DedekindReal.isProdNonneg x y z) ∨
     (x.nonneg ∧ ny.nonneg ∧ DedekindReal.isProdNonneg x ny nz) ∨
     (nx.nonneg ∧ y.nonneg ∧ DedekindReal.isProdNonneg nx y nz) ∨
     (nx.nonneg ∧ ny.nonneg ∧ DedekindReal.isProdNonneg nx ny z))

-- =========================================================================
-- Ordinals `>= omega^2`, Infinite `alpha`-Words, and Büchi/Muller Ordinal Automata
-- =========================================================================

def lexLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- A well-ordered index set representing an ordinal `alpha >= omega^2` via an
    order-preserving embedding of `(Nat x Nat, lexLt)`. -/
structure OrdWellOrder : Type 1 where
  carrier : Type
  lt : carrier → carrier → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z
  trich : ∀ x y, lt x y ∨ x = y ∨ lt y x
  wf : ∀ P : carrier → Prop, (∃ x, P x) → ∃ m, P m ∧ ∀ y, lt y m → ¬ P y
  embed : Nat × Nat → carrier
  embed_mono : ∀ p q, lexLt p q → lt (embed p) (embed q)

def isMin (α : OrdWellOrder) (x : α.carrier) : Prop :=
  ∀ y, ¬ α.lt y x

def isSucc (α : OrdWellOrder) (y x : α.carrier) : Prop :=
  α.lt y x ∧ ∀ z, α.lt y z → ¬ α.lt z x

def isLimitPt (α : OrdWellOrder) (x : α.carrier) : Prop :=
  (∃ y, α.lt y x) ∧ ¬ ∃ y, isSucc α y x

/-- Full infinite `alpha`-word over `Fin alphaSize` (no finite-support restriction). -/
abbrev OrdWord (carrier : Type) (alphaSize : Nat) := carrier → Fin alphaSize

/-- Büchi/Muller ordinal automaton (`arXiv:1410.5197v1`, Section 2.3 Definition 4):
    transitions at successor ordinals via `succStep`, and at limit ordinals `<= alpha`
    via `limitStep` from the cofinally visited state set `lim_beta r`. -/
structure OrdAutomaton (alphaSize : Nat) : Type where
  numStates : Nat
  numStates_pos : 0 < numStates
  init : Fin numStates → Bool
  succStep : Fin numStates → Fin alphaSize → Fin numStates → Bool
  limitStep : (Fin numStates → Bool) → Fin numStates → Bool
  accept : Fin numStates → Bool

/-- Accepting run `r : alpha + 1 -> Q` (with `some x` for `x < alpha` and `none` for `alpha`)
    matching Definition 4 of `arXiv:1410.5197v1`. -/
def HasAcceptingOrdRun (α : OrdWellOrder) {alphaSize : Nat} (A : OrdAutomaton alphaSize)
    (w : OrdWord α.carrier alphaSize) : Prop :=
  ∃ r : Option α.carrier → Fin A.numStates,
    (∀ x : α.carrier, isMin α x → A.init (r (some x)) = true) ∧
    (∀ y x : α.carrier, isSucc α y x →
      A.succStep (r (some y)) (w y) (r (some x)) = true) ∧
    (∀ x : α.carrier, isLimitPt α x →
      ∃ S : Fin A.numStates → Bool,
        (∀ q, S q = true ↔ ∀ y, α.lt y x →
          ∃ z, (y = z ∨ α.lt y z) ∧ α.lt z x ∧ r (some z) = q) ∧
        A.limitStep S (r (some x)) = true) ∧
    ((∃ m : α.carrier, (∀ z, z = m ∨ α.lt z m) ∧
        A.succStep (r (some m)) (w m) (r none) = true) ∨
     ((∀ y : α.carrier, ∃ z, α.lt y z) ∧
       ∃ Sfinal : Fin A.numStates → Bool,
         (∀ q, Sfinal q = true ↔ ∀ y, ∃ z, (y = z ∨ α.lt y z) ∧ r (some z) = q) ∧
         A.limitStep Sfinal (r none) = true)) ∧
    A.accept (r none) = true

def conv2 {carrier : Type} {k : Nat} (u v : OrdWord carrier k) : OrdWord carrier (k * k) :=
  fun i => ⟨(u i).val * k + (v i).val, by
    have hu := (u i).isLt; have hv := (v i).isLt
    calc (u i).val * k + (v i).val
        < (u i).val * k + k := Nat.add_lt_add_left hv _
      _ = ((u i).val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ k * k := Nat.mul_le_mul_right k hu⟩

def conv3 {carrier : Type} {k : Nat} (u v w : OrdWord carrier k) :
    OrdWord carrier (k * k * k) :=
  fun i =>
    let uv := conv2 u v i
    ⟨uv.val * k + (w i).val, by
      have huv := uv.isLt; have hw := (w i).isLt
      calc uv.val * k + (w i).val
          < uv.val * k + k := Nat.add_lt_add_left hw _
        _ = (uv.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ (k * k) * k := Nat.mul_le_mul_right k huv⟩

/-- An infinite-word `alpha`-automatic presentation of the field of real numbers
    `R = (R, +, *, 0, 1)`. -/
structure OrdAutoReals (α : OrdWellOrder) : Type where
  k : Nat
  k_pos : 0 < k
  domAut : OrdAutomaton k
  eqAut : OrdAutomaton (k * k)
  addAut : OrdAutomaton (k * k * k)
  mulAut : OrdAutomaton (k * k * k)
  zeroAut : OrdAutomaton k
  oneAut : OrdAutomaton k
  decode : OrdWord α.carrier k → DedekindReal
  surj : ∀ r : DedekindReal, ∃ w : OrdWord α.carrier k,
    HasAcceptingOrdRun α domAut w ∧ DedekindReal.eqv (decode w) r
  eq_corr : ∀ u v, HasAcceptingOrdRun α domAut u → HasAcceptingOrdRun α domAut v →
    (HasAcceptingOrdRun α eqAut (conv2 u v) ↔ DedekindReal.eqv (decode u) (decode v))
  add_corr : ∀ u v w,
    HasAcceptingOrdRun α domAut u → HasAcceptingOrdRun α domAut v →
    HasAcceptingOrdRun α domAut w →
    (HasAcceptingOrdRun α addAut (conv3 u v w) ↔
      DedekindReal.isSum (decode u) (decode v) (decode w))
  mul_corr : ∀ u v w,
    HasAcceptingOrdRun α domAut u → HasAcceptingOrdRun α domAut v →
    HasAcceptingOrdRun α domAut w →
    (HasAcceptingOrdRun α mulAut (conv3 u v w) ↔
      DedekindReal.isProd (decode u) (decode v) (decode w))
  zero_corr : ∀ u, HasAcceptingOrdRun α domAut u →
    (HasAcceptingOrdRun α zeroAut u ↔ (decode u).isZero)
  one_corr : ∀ u, HasAcceptingOrdRun α domAut u →
    (HasAcceptingOrdRun α oneAut u ↔ (decode u).isOne)

/--
Open Problem SE1067 (`arXiv:1410.5197v1`, Section 1):
Does there exist an ordinal `alpha >= omega^2` such that the field of real numbers
`R = (R, +, *, 0, 1)` admits an `alpha`-automatic presentation over automata
accepting full infinite `alpha`-words?
-/
def SE1067_RealsOrdAutomatic : Prop :=
  ∃ (α : OrdWellOrder), Nonempty (OrdAutoReals α)

-- =========================================================================
-- Non-Vacuity Witness: `omega^2` Well-Order and 1-State `OrdAutomaton` Run
-- =========================================================================

private theorem nat_wf (Q : Nat → Prop) :
    ∀ n : Nat, (∃ x, x ≤ n ∧ Q x) → ∃ m, Q m ∧ ∀ y, y < m → ¬ Q y
  | 0, ⟨x, hx, hqx⟩ =>
    ⟨0, by
      have h0 : x = 0 := by omega
      rw [← h0]
      exact hqx,
     fun _ hy => by omega⟩
  | n + 1, ⟨x, hx, hqx⟩ => by
    by_cases hle : ∃ x', x' ≤ n ∧ Q x'
    · exact nat_wf Q n hle
    · refine ⟨n + 1, ?_, fun y hy => ?_⟩
      · have hxn : ¬ x ≤ n := fun hle_x => hle ⟨x, hle_x, hqx⟩
        have hnp : x = n + 1 := by omega
        rw [← hnp]; exact hqx
      · intro hqy; exact hle ⟨y, by omega, hqy⟩

private def omegaSqOrd : OrdWellOrder :=
  { carrier := Nat × Nat
  , lt := lexLt
  , irrefl := fun p h => by rcases h with hlt | ⟨_, hlt⟩ <;> omega
  , trans := fun p q r hpq hqr => by
      rcases hpq with h1 | ⟨e1, h1⟩ <;> rcases hqr with h2 | ⟨e2, h2⟩
      · exact Or.inl (Nat.lt_trans h1 h2)
      · exact Or.inl (by rw [← e2]; exact h1)
      · exact Or.inl (by rw [e1]; exact h2)
      · exact Or.inr ⟨e1.trans e2, Nat.lt_trans h1 h2⟩
  , trich := fun p q => by
      by_cases h1 : p.1 < q.1
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : q.1 < p.1
        · exact Or.inr (Or.inr (Or.inl h2))
        · have he1 : p.1 = q.1 := by omega
          by_cases h3 : p.2 < q.2
          · exact Or.inl (Or.inr ⟨he1, h3⟩)
          · by_cases h4 : q.2 < p.2
            · exact Or.inr (Or.inr (Or.inr ⟨he1.symm, h4⟩))
            · have he2 : p.2 = q.2 := by omega
              exact Or.inr (Or.inl (Prod.ext he1 he2))
  , wf := fun P ⟨⟨a, b⟩, hp⟩ => by
      rcases nat_wf (fun x => ∃ y, P (x, y)) a ⟨a, Nat.le_refl a, b, hp⟩ with ⟨m1, ⟨b1, hpb1⟩, hmin1⟩
      rcases nat_wf (fun y => P (m1, y)) b1 ⟨b1, Nat.le_refl b1, hpb1⟩ with ⟨m2, hpm, hmin2⟩
      refine ⟨(m1, m2), hpm, fun ⟨y1, y2⟩ hy hpy => ?_⟩
      rcases hy with hlt1 | ⟨heq1, hlt2⟩
      · exact hmin1 y1 hlt1 ⟨y2, hpy⟩
      · change y1 = m1 at heq1
        subst heq1
        exact hmin2 y2 hlt2 hpy
  , embed := fun p => p
  , embed_mono := fun _ _ h => h }

private theorem fin1_eq (x y : Fin 1) : x = y := by
  rcases x with ⟨a, ha⟩
  rcases y with ⟨b, hb⟩
  have : a = b := by omega
  subst this
  rfl

theorem se1067_sanity_omega_sq_ord_accept :
    let A : OrdAutomaton 1 :=
      { numStates := 1
      , numStates_pos := Nat.zero_lt_one
      , init := fun _ => true
      , succStep := fun _ _ _ => true
      , limitStep := fun _ _ => true
      , accept := fun _ => true }
    HasAcceptingOrdRun omegaSqOrd A (fun _ => 0) := by
  intro A
  refine ⟨fun _ => 0, fun _ _ => rfl, fun _ _ _ => rfl, ?_, Or.inr ⟨?_, ?_⟩, rfl⟩
  · intro x hlim
    refine ⟨fun _ => true, fun q => ?_, rfl⟩
    have hq : q = 0 := fin1_eq q 0
    subst hq
    refine ⟨fun _ y hy => ?_, fun _ => rfl⟩
    rcases hlim with ⟨⟨y0, hy0⟩, hnosucc⟩
    by_cases hle : y.1 < x.1
    · refine ⟨(y.1, y.2 + 1), Or.inr (Or.inr ⟨rfl, Nat.lt_succ_self y.2⟩), Or.inl hle, rfl⟩
    · have he1 : y.1 = x.1 := by
        rcases hy with h1 | ⟨e1, _⟩
        · exact False.elim (hle h1)
        · exact e1
      have hsucc : x.2 ≠ 0 → isSucc omegaSqOrd (x.1, x.2 - 1) x := by
        intro hnz
        refine ⟨Or.inr ⟨rfl, by omega⟩, fun z hz hlt => ?_⟩
        rcases hz with h1 | ⟨e1, h1⟩ <;> rcases hlt with h2 | ⟨e2, h2⟩ <;> omega
      have hx0 : x.2 = 0 := by
        by_cases hz : x.2 = 0
        · exact hz
        · exact False.elim (hnosucc ⟨(x.1, x.2 - 1), hsucc hz⟩)
      rcases hy with h1 | ⟨_, h2⟩
      · exact False.elim (hle h1)
      · omega
  · intro y
    exact ⟨(y.1, y.2 + 1), Or.inr ⟨rfl, Nat.lt_succ_self y.2⟩⟩
  · refine ⟨fun _ => true, fun q => ?_, rfl⟩
    have hq : q = 0 := fin1_eq q 0
    subst hq
    exact ⟨fun _ y => ⟨y, Or.inl rfl, rfl⟩, fun _ => rfl⟩

end DriveCurated.Batch258.SE1067
