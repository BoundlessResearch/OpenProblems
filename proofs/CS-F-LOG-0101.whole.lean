import Boundless.Problems.Curated.GirardAlgebraNoSplitting

namespace GirardAlgebraNoSplittingProof

open Boundless.Problems.Curated.GirardAlgebraNoSplitting

section BasicGirard

variable {α : Type} (A : GirardAlgebra α)

def gneg (x : α) : α := A.imp x A.zero

theorem one_mul (x : α) : A.mul A.one x = x := by
  rw [A.mul_comm, A.mul_one]

theorem mul_le_mul_right {x y : α} (h : A.le x y) (z : α) : A.le (A.mul x z) (A.mul y z) := by
  rw [A.residuation]
  exact A.le_trans _ _ _ h ((A.residuation y z (A.mul y z)).mp (A.le_refl _))

theorem mul_le_mul_left (z : α) {x y : α} (h : A.le x y) : A.le (A.mul z x) (A.mul z y) := by
  rw [A.mul_comm z x, A.mul_comm z y]
  exact mul_le_mul_right A h z

theorem mul_le_mul {x₁ x₂ y₁ y₂ : α} (hx : A.le x₁ x₂) (hy : A.le y₁ y₂) :
    A.le (A.mul x₁ y₁) (A.mul x₂ y₂) :=
  A.le_trans _ _ _ (mul_le_mul_right A hx y₁) (mul_le_mul_left A x₂ hy)

theorem mul_bot (x : α) : A.mul x A.bot = A.bot := by
  apply A.le_antisymm _ _ _ (A.bot_le _)
  rw [A.mul_comm, A.residuation]
  exact A.bot_le _

theorem bot_mul (x : α) : A.mul A.bot x = A.bot := by
  rw [A.mul_comm, mul_bot]

theorem one_le_imp_iff (x y : α) : A.le A.one (A.imp x y) ↔ A.le x y := by
  rw [← A.residuation, one_mul]

theorem imp_le_imp {x₁ x₂ y₁ y₂ : α} (hx : A.le x₂ x₁) (hy : A.le y₁ y₂) :
    A.le (A.imp x₁ y₁) (A.imp x₂ y₂) := by
  rw [← A.residuation]
  exact A.le_trans _ _ _ (mul_le_mul_left A _ hx)
    (A.le_trans _ _ _ ((A.residuation _ _ _).mpr (A.le_refl _)) hy)

theorem mul_imp_le (x y : α) : A.le (A.mul (A.imp x y) x) y :=
  (A.residuation _ _ _).mpr (A.le_refl _)

theorem imp_mul_le (x y : α) : A.le (A.mul x (A.imp x y)) y := by
  rw [A.mul_comm]
  exact mul_imp_le A x y

theorem imp_curry (x y z : α) : A.imp (A.mul x y) z = A.imp x (A.imp y z) := by
  apply A.le_antisymm
  · rw [← A.residuation, ← A.residuation, A.mul_assoc, A.mul_comm x y]
    exact A.le_trans _ _ _ (by rw [A.mul_comm y x]; exact A.le_refl _) (mul_imp_le A (A.mul x y) z)
  · rw [← A.residuation, ← A.mul_assoc]
    exact A.le_trans _ _ _ (mul_le_mul_right A (mul_imp_le A x (A.imp y z)) y) (mul_imp_le A y z)

theorem imp_meet (x y z : α) : A.imp x (A.meet y z) = A.meet (A.imp x y) (A.imp x z) := by
  apply A.le_antisymm
  · exact A.le_meet _ _ _
      (imp_le_imp A (A.le_refl x) (A.meet_le_left y z))
      (imp_le_imp A (A.le_refl x) (A.meet_le_right y z))
  · rw [← A.residuation]
    exact A.le_meet _ _ _
      (A.le_trans _ _ _ (mul_le_mul_right A (A.meet_le_left _ _) x) (mul_imp_le A x y))
      (A.le_trans _ _ _ (mul_le_mul_right A (A.meet_le_right _ _) x) (mul_imp_le A x z))

theorem mul_join (x y z : α) : A.mul x (A.join y z) = A.join (A.mul x y) (A.mul x z) := by
  apply A.le_antisymm
  · rw [A.mul_comm, A.residuation]
    apply A.join_le
    · rw [← A.residuation, A.mul_comm]
      exact A.le_join_left _ _
    · rw [← A.residuation, A.mul_comm]
      exact A.le_join_right _ _
  · exact A.join_le _ _ _
      (mul_le_mul_left A x (A.le_join_left y z))
      (mul_le_mul_left A x (A.le_join_right y z))

theorem join_mul (x y z : α) : A.mul (A.join x y) z = A.join (A.mul x z) (A.mul y z) := by
  rw [A.mul_comm, mul_join, A.mul_comm z x, A.mul_comm z y]

theorem one_imp (x : α) : A.imp A.one x = x := by
  apply A.le_antisymm
  · have h := mul_imp_le A A.one x
    rwa [A.mul_one] at h
  · rw [← A.residuation, A.mul_one]
    exact A.le_refl x

theorem gneg_gneg (x : α) : gneg A (gneg A x) = x := A.involutive x

theorem gneg_le_gneg {x y : α} (h : A.le x y) : A.le (gneg A y) (gneg A x) :=
  imp_le_imp A h (A.le_refl A.zero)

theorem gneg_one : gneg A A.one = A.zero := one_imp A A.zero

theorem gneg_zero : gneg A A.zero = A.one := by
  have h := A.involutive A.one
  change gneg A (gneg A A.one) = A.one at h
  rwa [gneg_one] at h

theorem imp_top (x : α) : A.imp x A.top = A.top := by
  apply A.le_antisymm _ _ (A.le_top _)
  rw [← A.residuation]
  exact A.le_top _

theorem bot_imp (x : α) : A.imp A.bot x = A.top := by
  apply A.le_antisymm _ _ (A.le_top _)
  rw [← A.residuation, mul_bot]
  exact A.bot_le _

theorem gneg_bot : gneg A A.bot = A.top := bot_imp A A.zero

theorem gneg_top : gneg A A.top = A.bot := by
  have h := A.involutive A.bot
  change gneg A (gneg A A.bot) = A.bot at h
  rwa [gneg_bot] at h

theorem imp_eq_gneg_mul_gneg (x y : α) : A.imp x y = gneg A (A.mul x (gneg A y)) := by
  apply A.le_antisymm
  · rw [gneg, ← A.residuation, ← A.mul_assoc]
    exact A.le_trans _ _ _ (mul_le_mul_right A (mul_imp_le A x y) (gneg A y)) (imp_mul_le A y A.zero)
  · rw [← A.residuation]
    have h1 : A.le (A.mul (A.mul (gneg A (A.mul x (gneg A y))) x) (gneg A y)) A.zero := by
      rw [A.mul_assoc]
      exact mul_imp_le A (A.mul x (gneg A y)) A.zero
    have h2 : A.le (A.mul (gneg A (A.mul x (gneg A y))) x) (gneg A (gneg A y)) :=
      (A.residuation _ _ _).mp h1
    rwa [gneg_gneg] at h2

theorem gneg_join (x y : α) : gneg A (A.join x y) = A.meet (gneg A x) (gneg A y) := by
  apply A.le_antisymm
  · exact A.le_meet _ _ _
      (gneg_le_gneg A (A.le_join_left x y))
      (gneg_le_gneg A (A.le_join_right x y))
  · change A.le (A.meet (gneg A x) (gneg A y)) (A.imp (A.join x y) A.zero)
    rw [← A.residuation, mul_join]
    exact A.join_le _ _ _
      (A.le_trans _ _ _ (mul_le_mul_right A (A.meet_le_left _ _) x) (mul_imp_le A x A.zero))
      (A.le_trans _ _ _ (mul_le_mul_right A (A.meet_le_right _ _) y) (mul_imp_le A y A.zero))

theorem gneg_meet (x y : α) : gneg A (A.meet x y) = A.join (gneg A x) (gneg A y) := by
  have h := gneg_join A (gneg A x) (gneg A y)
  rw [gneg_gneg, gneg_gneg] at h
  have h2 := congrArg (gneg A) h
  rw [gneg_gneg] at h2
  exact h2.symm

theorem gneg_imp_gneg (x y : α) : A.imp (gneg A y) (gneg A x) = A.imp x y := by
  rw [imp_eq_gneg_mul_gneg, imp_eq_gneg_mul_gneg, gneg_gneg, A.mul_comm]

theorem mul_top_le_zero_iff (a : α) : A.le (A.mul a A.top) A.zero ↔ a = A.bot := by
  constructor
  · intro h
    rw [A.mul_comm, A.residuation] at h
    have h1 : gneg A a = A.top := A.le_antisymm _ _ (A.le_top _) h
    have h2 := congrArg (gneg A) h1
    rwa [gneg_gneg, gneg_top] at h2
  · intro h
    rw [h, bot_mul]
    exact A.bot_le _

theorem mul_zero_le_zero_iff (a : α) : A.le (A.mul a A.zero) A.zero ↔ A.le a A.one := by
  rw [A.residuation]
  change A.le a (gneg A A.zero) ↔ A.le a A.one
  rw [gneg_zero]

theorem zero_eq_bot_iff : A.zero = A.bot ↔ A.one = A.top := by
  constructor
  · intro h
    have h1 := congrArg (gneg A) h
    rwa [gneg_zero, gneg_bot] at h1
  · intro h
    have h1 := congrArg (gneg A) h
    rwa [gneg_one, gneg_top] at h1

theorem top_mul_top : A.mul A.top A.top = A.top := by
  apply A.le_antisymm _ _ (A.le_top _)
  have h := mul_le_mul_left A A.top (A.le_top A.one)
  rwa [A.mul_one] at h

theorem one_ne_bot (hnt : A.bot ≠ A.top) : A.one ≠ A.bot := by
  intro h
  apply hnt
  have h1 := A.mul_one A.top
  rw [h, mul_bot] at h1
  exact h1

theorem not_top_le_zero (hnt : A.bot ≠ A.top) : ¬ A.le A.top A.zero := by
  intro h
  have h1 : A.zero = A.top := A.le_antisymm _ _ (A.le_top _) h
  have h2 := congrArg (gneg A) h1
  rw [gneg_zero, gneg_top] at h2
  exact one_ne_bot A hnt h2

def mulPow (x : α) : Nat → α
  | 0 => A.one
  | k + 1 => A.mul (mulPow x k) x

theorem mulPow_one (k : Nat) : mulPow A A.one k = A.one := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change A.mul (mulPow A A.one k) A.one = A.one
      rw [ih, A.mul_one]

theorem mulPow_top (k : Nat) : mulPow A A.top (k + 1) = A.top := by
  induction k with
  | zero =>
      change A.mul A.one A.top = A.top
      exact one_mul A A.top
  | succ k ih =>
      change A.mul (mulPow A A.top (k + 1)) A.top = A.top
      rw [ih, top_mul_top]

theorem meet_self (x : α) : A.meet x x = x :=
  A.le_antisymm _ _ (A.meet_le_left _ _) (A.le_meet _ _ _ (A.le_refl _) (A.le_refl _))

theorem meet_eq_left {x y : α} (h : A.le x y) : A.meet x y = x :=
  A.le_antisymm _ _ (A.meet_le_left _ _) (A.le_meet _ _ _ (A.le_refl _) h)

theorem meet_eq_right {x y : α} (h : A.le y x) : A.meet x y = y :=
  A.le_antisymm _ _ (A.meet_le_right _ _) (A.le_meet _ _ _ h (A.le_refl _))

end BasicGirard

section TermUtils

def termNeg (t : Term) : Term := Term.imp t Term.zero

def termPow (t : Term) : Nat → Term
  | 0 => Term.one
  | k + 1 => Term.mul (termPow t k) t

def termDepth : Term → Nat
  | .var _ => 0
  | .zero => 0
  | .one => 0
  | .top => 0
  | .bot => 0
  | .meet s t => max (termDepth s) (termDepth t) + 1
  | .join s t => max (termDepth s) (termDepth t) + 1
  | .mul s t => max (termDepth s) (termDepth t) + 1
  | .imp s t => max (termDepth s) (termDepth t) + 1

theorem eval_termPow {α : Type} (A : GirardAlgebra α) (env : Nat → α) (t : Term) :
    ∀ k, (termPow t k).eval A env = mulPow A (t.eval A env) k
  | 0 => rfl
  | k + 1 => by
      change A.mul ((termPow t k).eval A env) (t.eval A env) =
        A.mul (mulPow A (t.eval A env) k) (t.eval A env)
      rw [eval_termPow A env t k]

theorem pow_six_pos (m : Nat) : 1 ≤ 6 ^ m := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
      rw [Nat.pow_succ]
      omega

theorem pow_six_mono {a b : Nat} (h : a ≤ b) : 6 ^ a ≤ 6 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem mul_pow_six_step (L m : Nat) : 2 * (L * 6 ^ m) + 4 * L ≤ L * 6 ^ (m + 1) := by
  have hp : 1 ≤ 6 ^ m := pow_six_pos m
  have h1 : 4 * L ≤ 4 * (L * 6 ^ m) := by
    have hL : L ≤ L * 6 ^ m := Nat.le_mul_of_pos_right L hp
    omega
  rw [Nat.pow_succ]
  have h2 : L * (6 ^ m * 6) = 6 * (L * 6 ^ m) := by
    rw [Nat.mul_comm (6 ^ m) 6, ← Nat.mul_assoc, Nat.mul_comm L 6, Nat.mul_assoc]
  rw [h2]
  omega

end TermUtils

section PhaseSpace

structure CMonoid (μ : Type) where
  mul : μ → μ → μ
  one : μ
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  mul_one : ∀ x, mul x one = x

theorem CMonoid.one_mul {μ : Type} (M : CMonoid μ) (x : μ) : M.mul M.one x = x := by
  rw [M.mul_comm, M.mul_one]

variable {μ : Type} (M : CMonoid μ) (P : μ → Prop)

def perp (X : μ → Prop) : μ → Prop :=
  fun b => ∀ a, X a → P (M.mul a b)

theorem perp_antitone {X Y : μ → Prop} (h : ∀ a, X a → Y a) :
    ∀ b, perp M P Y b → perp M P X b :=
  fun _ hb a ha => hb a (h a ha)

theorem subset_perp_perp (X : μ → Prop) : ∀ a, X a → perp M P (perp M P X) a := by
  intro a ha b hb
  rw [M.mul_comm]
  exact hb a ha

theorem perp_perp_perp (X : μ → Prop) : perp M P (perp M P (perp M P X)) = perp M P X := by
  funext b
  apply propext
  constructor
  · intro h
    exact perp_antitone M P (subset_perp_perp M P X) b h
  · exact subset_perp_perp M P (perp M P X) b

theorem closure_le_of_subset {X Y : μ → Prop} (hY : perp M P (perp M P Y) = Y)
    (hXY : ∀ a, X a → Y a) : ∀ a, perp M P (perp M P X) a → Y a := by
  intro a ha
  rw [← hY]
  exact perp_antitone M P (perp_antitone M P hXY) a ha

def Fact := { X : μ → Prop // perp M P (perp M P X) = X }

theorem Fact.ext {X Y : Fact M P} (h : ∀ a, X.val a ↔ Y.val a) : X = Y := by
  cases X with | mk Xv Xh =>
  cases Y with | mk Yv Yh =>
  have heq : Xv = Yv := funext (fun a => propext (h a))
  subst heq
  rfl

theorem perp_P_closed : perp M P (perp M P P) = P := by
  have hP : P = perp M P (fun a => a = M.one) := by
    funext b
    apply propext
    constructor
    · intro hb a ha
      subst ha
      rwa [M.one_mul]
    · intro h
      have h1 := h M.one rfl
      rwa [M.one_mul] at h1
  have h3 := perp_perp_perp M P (fun a => a = M.one)
  rw [← hP] at h3
  exact h3

theorem imp_closed (X Y : Fact M P) :
    perp M P (perp M P (fun c => ∀ a, X.val a → Y.val (M.mul c a))) =
      (fun c => ∀ a, X.val a → Y.val (M.mul c a)) := by
  have hEq : (fun c => ∀ a, X.val a → Y.val (M.mul c a)) =
      perp M P (fun u => ∃ a b, X.val a ∧ perp M P Y.val b ∧ M.mul a b = u) := by
    funext c
    apply propext
    constructor
    · intro hc u hu
      obtain ⟨a, b, ha, hb, rfl⟩ := hu
      have hca : Y.val (M.mul c a) := hc a ha
      have h1 : P (M.mul (M.mul c a) b) := hb (M.mul c a) hca
      have h2 : M.mul (M.mul a b) c = M.mul (M.mul c a) b := by
        rw [M.mul_comm (M.mul a b) c, M.mul_assoc]
      rwa [h2]
    · intro hc a ha
      rw [← Y.property]
      intro b hb
      have h1 := hc (M.mul a b) ⟨a, b, ha, hb, rfl⟩
      have h2 : M.mul (M.mul a b) c = M.mul b (M.mul c a) := by
        rw [M.mul_comm a b, M.mul_assoc, M.mul_comm a c]
      rwa [h2] at h1
  rw [hEq, perp_perp_perp]

theorem meet_closed (X Y : Fact M P) :
    perp M P (perp M P (fun a => X.val a ∧ Y.val a)) = (fun a => X.val a ∧ Y.val a) := by
  funext a
  apply propext
  constructor
  · intro ha
    exact ⟨closure_le_of_subset M P X.property (fun _ h => h.1) a ha,
           closure_le_of_subset M P Y.property (fun _ h => h.2) a ha⟩
  · exact subset_perp_perp M P (fun a => X.val a ∧ Y.val a) a

def phaseMulRaw (X Y : μ → Prop) : μ → Prop :=
  fun c => ∃ a b, X a ∧ Y b ∧ M.mul a b = c

def phaseAlgebra : GirardAlgebra (Fact M P) where
  le X Y := ∀ a, X.val a → Y.val a
  meet X Y := ⟨fun a => X.val a ∧ Y.val a, meet_closed M P X Y⟩
  join X Y := ⟨perp M P (perp M P (fun a => X.val a ∨ Y.val a)), perp_perp_perp M P _⟩
  mul X Y := ⟨perp M P (perp M P (phaseMulRaw M X.val Y.val)), perp_perp_perp M P _⟩
  imp X Y := ⟨fun c => ∀ a, X.val a → Y.val (M.mul c a), imp_closed M P X Y⟩
  zero := ⟨P, perp_P_closed M P⟩
  one := ⟨perp M P P, perp_perp_perp M P P⟩
  top := ⟨fun _ => True, by
    funext a; apply propext; constructor
    · intro _; trivial
    · intro _; exact subset_perp_perp M P (fun _ => True) a trivial⟩
  bot := ⟨perp M P (fun _ => True), perp_perp_perp M P _⟩
  le_refl _ _ h := h
  le_antisymm _ _ h1 h2 := Fact.ext M P (fun a => ⟨h1 a, h2 a⟩)
  le_trans _ _ _ h1 h2 a ha := h2 a (h1 a ha)
  meet_le_left _ _ _ h := h.1
  meet_le_right _ _ _ h := h.2
  le_meet _ _ _ h1 h2 a ha := ⟨h1 a ha, h2 a ha⟩
  le_join_left X Y a ha := subset_perp_perp M P _ a (Or.inl ha)
  le_join_right X Y a ha := subset_perp_perp M P _ a (Or.inr ha)
  join_le Z X Y hX hY := closure_le_of_subset M P Z.property (fun a ha => ha.elim (hX a) (hY a))
  mul_assoc X Y Z := by
    apply Fact.ext M P
    have hLR : ∀ (U V W : Fact M P),
        ∀ c, perp M P (perp M P (phaseMulRaw M (perp M P (perp M P (phaseMulRaw M U.val V.val))) W.val)) c →
             perp M P (perp M P (phaseMulRaw M U.val (perp M P (perp M P (phaseMulRaw M V.val W.val))))) c := by
      intro U V W
      apply closure_le_of_subset M P (perp_perp_perp M P _)
      intro c hc
      obtain ⟨u, w, hu, hw, rfl⟩ := hc
      intro d hd
      have h1 : perp M P (phaseMulRaw M U.val V.val) (M.mul w d) := by
        intro ab hab
        obtain ⟨a, b, ha, hb, rfl⟩ := hab
        have hbw : perp M P (perp M P (phaseMulRaw M V.val W.val)) (M.mul b w) :=
          subset_perp_perp M P _ _ ⟨b, w, hb, hw, rfl⟩
        have h2 := hd (M.mul a (M.mul b w)) ⟨a, M.mul b w, ha, hbw, rfl⟩
        have h3 : M.mul (M.mul a b) (M.mul w d) = M.mul (M.mul a (M.mul b w)) d := by
          rw [M.mul_assoc a b (M.mul w d), ← M.mul_assoc b w d, ← M.mul_assoc a (M.mul b w) d]
        rwa [h3]
      have h2 := hu (M.mul w d) h1
      have h3 : M.mul d (M.mul u w) = M.mul (M.mul w d) u := by
        rw [M.mul_comm (M.mul w d) u, M.mul_comm d (M.mul u w), M.mul_assoc]
      rw [h3]
      exact h2
    have hRL : ∀ (U V W : Fact M P),
        ∀ c, perp M P (perp M P (phaseMulRaw M U.val (perp M P (perp M P (phaseMulRaw M V.val W.val))))) c →
             perp M P (perp M P (phaseMulRaw M (perp M P (perp M P (phaseMulRaw M U.val V.val))) W.val)) c := by
      intro U V W
      apply closure_le_of_subset M P (perp_perp_perp M P _)
      intro c hc
      obtain ⟨u, vw, hu, hvw, rfl⟩ := hc
      intro d hd
      have h1 : perp M P (phaseMulRaw M V.val W.val) (M.mul u d) := by
        intro bc hbc
        obtain ⟨b, w, hb, hw, rfl⟩ := hbc
        have hub : perp M P (perp M P (phaseMulRaw M U.val V.val)) (M.mul u b) :=
          subset_perp_perp M P _ _ ⟨u, b, hu, hb, rfl⟩
        have h2 := hd (M.mul (M.mul u b) w) ⟨M.mul u b, w, hub, hw, rfl⟩
        have h3 : M.mul (M.mul b w) (M.mul u d) = M.mul (M.mul (M.mul u b) w) d := by
          rw [M.mul_comm (M.mul b w) (M.mul u d), M.mul_assoc u d (M.mul b w),
              M.mul_comm d (M.mul b w), ← M.mul_assoc u (M.mul b w) d, ← M.mul_assoc u b w]
        rwa [h3]
      have h2 := hvw (M.mul u d) h1
      have h3 : M.mul d (M.mul u vw) = M.mul (M.mul u d) vw := by
        rw [M.mul_comm d (M.mul u vw), M.mul_assoc, M.mul_comm vw d, ← M.mul_assoc]
      rw [h3]
      exact h2
    intro c
    exact ⟨hLR X Y Z c, hRL X Y Z c⟩
  mul_comm X Y := by
    apply Fact.ext M P
    have hEq : phaseMulRaw M X.val Y.val = phaseMulRaw M Y.val X.val := by
      funext c; apply propext; constructor
      · intro ⟨a, b, ha, hb, h⟩; exact ⟨b, a, hb, ha, by rw [M.mul_comm, h]⟩
      · intro ⟨b, a, hb, ha, h⟩; exact ⟨a, b, ha, hb, by rw [M.mul_comm, h]⟩
    intro c
    rw [hEq]
  mul_one X := by
    apply Fact.ext M P
    intro c
    constructor
    · apply closure_le_of_subset M P X.property
      intro _ ⟨a, b, ha, hb, h⟩
      subst h
      rw [← X.property]
      intro d hd
      have h1 : P (M.mul a d) := hd a ha
      have h2 : P (M.mul (M.mul a d) b) := hb (M.mul a d) h1
      have h3 : M.mul d (M.mul a b) = M.mul (M.mul a d) b := by
        rw [M.mul_comm d (M.mul a b), M.mul_assoc, M.mul_comm b d, ← M.mul_assoc]
      rwa [h3]
    · intro hc
      apply subset_perp_perp M P
      refine ⟨c, M.one, hc, ?_, M.mul_one c⟩
      intro a ha
      rwa [M.mul_one]
  residuation X Y Z := by
    constructor
    · intro h a ha b hb
      exact h (M.mul a b) (subset_perp_perp M P _ _ ⟨a, b, ha, hb, rfl⟩)
    · intro h
      apply closure_le_of_subset M P Z.property
      intro _ ⟨a, b, ha, hb, heq⟩
      subst heq
      exact h a ha b hb
  involutive X := by
    apply Fact.ext M P
    intro c
    change (∀ a, (∀ b, X.val b → P (M.mul a b)) → P (M.mul c a)) ↔ X.val c
    have h3 : (∀ a, (∀ b, X.val b → P (M.mul a b)) → P (M.mul c a)) ↔
        perp M P (perp M P X.val) c := by
      constructor
      · intro h a ha
        rw [M.mul_comm]
        exact h a (fun b hb => by rw [M.mul_comm]; exact ha b hb)
      · intro h a ha
        rw [M.mul_comm]
        exact h a (fun b hb => by rw [M.mul_comm]; exact ha b hb)
    rw [h3, X.property]
  bot_le X := by
    intro a ha
    rw [← X.property]
    intro b _
    exact ha b trivial
  le_top _ _ _ := trivial

theorem phase_gneg_val (X : Fact M P) (b : μ) :
    (gneg (phaseAlgebra M P) X).val b ↔ perp M P X.val b := by
  change (∀ a, X.val a → P (M.mul b a)) ↔ (∀ a, X.val a → P (M.mul a b))
  constructor
  · intro h a ha; rw [M.mul_comm]; exact h a ha
  · intro h a ha; rw [M.mul_comm]; exact h a ha

theorem phase_one_mem : (phaseAlgebra M P).one.val M.one := by
  intro a ha
  rwa [M.mul_one]

theorem phase_one_le_iff (X : Fact M P) :
    (phaseAlgebra M P).le (phaseAlgebra M P).one X ↔ X.val M.one := by
  constructor
  · intro h
    exact h M.one (phase_one_mem M P)
  · intro h a ha
    rw [← X.property]
    intro b hb
    have h1 : P (M.mul M.one b) := hb M.one h
    rw [M.one_mul] at h1
    exact ha b h1

end PhaseSpace

section ShiftMonoid

variable {α : Type} (A : GirardAlgebra α)

def MA := { p : α × Nat // p = (A.one, 0) ∨ 1 ≤ p.2 }

def mkMA (a : α) (i : Nat) (hi : 1 ≤ i) : MA A := ⟨(a, i), Or.inr hi⟩

def oneMA : MA A := ⟨(A.one, 0), Or.inl rfl⟩

def mulMA (p q : MA A) : MA A :=
  ⟨(A.mul p.val.1 q.val.1, p.val.2 + q.val.2), by
    cases p.property with
    | inl hp =>
        cases q.property with
        | inl hq =>
            left
            rw [hp, hq]
            simp [A.mul_one]
        | inr hq => right; omega
    | inr hp => right; omega⟩

def monoidMA : CMonoid (MA A) where
  mul := mulMA A
  one := oneMA A
  mul_assoc x y z := by
    apply Subtype.ext
    apply Prod.ext
    · exact A.mul_assoc _ _ _
    · exact Nat.add_assoc _ _ _
  mul_comm x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact A.mul_comm _ _
    · exact Nat.add_comm _ _
  mul_one x := by
    apply Subtype.ext
    apply Prod.ext
    · exact A.mul_one _
    · exact Nat.add_zero _

def pole (L n : Nat) (p : MA A) : Prop :=
  p.val.1 = A.bot ∨ (A.le p.val.1 A.zero ∧ L ≤ p.val.2) ∨ n + 1 ≤ p.val.2

theorem pole_mono (L n : Nat) {p₁ p₂ : MA A}
    (ha : A.le p₁.val.1 p₂.val.1) (hi : p₂.val.2 ≤ p₁.val.2)
    (hp : pole A L n p₂) : pole A L n p₁ := by
  rcases hp with hbot | ⟨hzero, hL⟩ | hbig
  · left
    exact A.le_antisymm _ _ (by rw [← hbot]; exact ha) (A.bot_le _)
  · right; left
    exact ⟨A.le_trans _ _ _ ha hzero, Nat.le_trans hL hi⟩
  · right; right
    exact Nat.le_trans hbig hi

abbrev Cn (L n : Nat) := phaseAlgebra (monoidMA A) (pole A L n)

def Band (L n k : Nat) (x : α) (X : Fact (monoidMA A) (pole A L n)) : Prop :=
  (∀ a i (hi : 1 ≤ i), A.le a x → k ≤ i → X.val (mkMA A a i hi)) ∧
  (∀ p : MA A, X.val p → p.val.2 + k ≤ n → A.le p.val.1 x)

theorem Band_mono {L n k₁ k₂ : Nat} {x : α} {X : Fact (monoidMA A) (pole A L n)}
    (hk : k₁ ≤ k₂) (h : Band A L n k₁ x X) : Band A L n k₂ x X := by
  refine ⟨?_, ?_⟩
  · intro a i hi hax hki
    exact h.1 a i hi hax (Nat.le_trans hk hki)
  · intro p hp hle
    exact h.2 p hp (by omega)

theorem band_bot (L n : Nat) (hL : 1 ≤ L) :
    Band A L n L A.bot (Cn A L n).bot := by
  refine ⟨?_, ?_⟩
  · intro a i hi hbot _
    have ha : a = A.bot := A.le_antisymm _ _ hbot (A.bot_le _)
    intro q _
    left
    change A.mul q.val.1 a = A.bot
    rw [ha, mul_bot]
  · intro p hp hle
    have htest : pole A L n (mulMA A (mkMA A A.top 1 (Nat.le_refl 1)) p) :=
      hp (mkMA A A.top 1 (Nat.le_refl 1)) trivial
    have hlt : ¬ (n + 1 ≤ 1 + p.val.2) := by omega
    rcases htest with h1 | ⟨h2, _⟩ | h3
    · have h0 : A.le (A.mul p.val.1 A.top) A.zero := by
        change A.mul A.top p.val.1 = A.bot at h1
        rw [A.mul_comm, h1]
        exact A.bot_le _
      rw [(mul_top_le_zero_iff A p.val.1).mp h0]
      exact A.le_refl _
    · change A.le (A.mul A.top p.val.1) A.zero at h2
      rw [A.mul_comm] at h2
      rw [(mul_top_le_zero_iff A p.val.1).mp h2]
      exact A.le_refl _
    · change n + 1 ≤ 1 + p.val.2 at h3
      exact absurd h3 hlt

theorem band_zero (L n : Nat) :
    Band A L n L A.zero (Cn A L n).zero := by
  refine ⟨?_, ?_⟩
  · intro a i hi hle hL
    right; left
    exact ⟨hle, hL⟩
  · intro p hp hle
    have hlt : ¬ (n + 1 ≤ p.val.2) := by omega
    rcases hp with hbot | ⟨hzero, _⟩ | hbig
    · rw [hbot]; exact A.bot_le _
    · exact hzero
    · exact absurd hbig hlt

theorem band_one (L n : Nat) (hL : 1 ≤ L) :
    Band A L n L A.one (Cn A L n).one := by
  refine ⟨?_, ?_⟩
  · intro a i hi ha _
    intro q hq
    apply pole_mono A L n (p₂ := q) _ _ hq
    · change A.le (A.mul q.val.1 a) q.val.1
      have h1 := mul_le_mul_left A q.val.1 ha
      rwa [A.mul_one] at h1
    · change q.val.2 ≤ q.val.2 + i
      exact Nat.le_add_right _ _
  · intro p hp hle
    have hzero : pole A L n (mkMA A A.zero L hL) := by
      right; left; exact ⟨A.le_refl _, Nat.le_refl _⟩
    have htest := hp (mkMA A A.zero L hL) hzero
    have hlt : ¬ (n + 1 ≤ L + p.val.2) := by omega
    rcases htest with hbot | ⟨h2, _⟩ | hbig
    · change A.mul A.zero p.val.1 = A.bot at hbot
      have h0 : A.le (A.mul p.val.1 A.zero) A.zero := by
        rw [A.mul_comm, hbot]; exact A.bot_le _
      exact (mul_zero_le_zero_iff A p.val.1).mp h0
    · change A.le (A.mul A.zero p.val.1) A.zero at h2
      rw [A.mul_comm] at h2
      exact (mul_zero_le_zero_iff A p.val.1).mp h2
    · change n + 1 ≤ L + p.val.2 at hbig
      exact absurd hbig hlt

theorem band_top (L n : Nat) :
    Band A L n L A.top (Cn A L n).top :=
  ⟨fun _ _ _ _ _ => trivial, fun _ _ _ => A.le_top _⟩

def principalFact (L n : Nat) (hL : 1 ≤ L) (x : α) : Fact (monoidMA A) (pole A L n) :=
  ⟨perp (monoidMA A) (pole A L n) (perp (monoidMA A) (pole A L n) (fun p => p = mkMA A x L hL)),
   perp_perp_perp (monoidMA A) (pole A L n) _⟩

theorem band_principalFact (L n : Nat) (hL : 1 ≤ L) (x : α) :
    Band A L n L x (principalFact A L n hL x) := by
  refine ⟨?_, ?_⟩
  · intro a i hi hax hLi b hb
    have h1 : pole A L n (mulMA A (mkMA A x L hL) b) := hb (mkMA A x L hL) rfl
    apply pole_mono A L n (p₂ := mulMA A (mkMA A x L hL) b) _ _ h1
    · change A.le (A.mul b.val.1 a) (A.mul x b.val.1)
      rw [A.mul_comm b.val.1 a]
      exact mul_le_mul_right A hax b.val.1
    · change L + b.val.2 ≤ b.val.2 + i
      omega
  · intro p hp hle
    have hmem : perp (monoidMA A) (pole A L n) (fun q => q = mkMA A x L hL)
        (mkMA A (gneg A x) L hL) := by
      intro q hq
      subst hq
      right; left
      refine ⟨?_, ?_⟩
      · exact imp_mul_le A x A.zero
      · change L ≤ L + L; omega
    have htest := hp (mkMA A (gneg A x) L hL) hmem
    have hlt : ¬ (n + 1 ≤ L + p.val.2) := by omega
    rcases htest with hbot | ⟨h2, _⟩ | hbig
    · change A.mul (gneg A x) p.val.1 = A.bot at hbot
      have h0 : A.le (A.mul p.val.1 (gneg A x)) A.zero := by
        rw [A.mul_comm, hbot]; exact A.bot_le _
      have h1 := (A.residuation p.val.1 (gneg A x) A.zero).mp h0
      change A.le p.val.1 (gneg A (gneg A x)) at h1
      rwa [gneg_gneg] at h1
    · change A.le (A.mul (gneg A x) p.val.1) A.zero at h2
      rw [A.mul_comm] at h2
      have h1 := (A.residuation p.val.1 (gneg A x) A.zero).mp h2
      change A.le p.val.1 (gneg A (gneg A x)) at h1
      rwa [gneg_gneg] at h1
    · change n + 1 ≤ L + p.val.2 at hbig
      exact absurd hbig hlt

theorem band_meet {L n k : Nat} {x y : α} {X Y : Fact (monoidMA A) (pole A L n)}
    (hX : Band A L n k x X) (hY : Band A L n k y Y) :
    Band A L n k (A.meet x y) ((Cn A L n).meet X Y) := by
  refine ⟨?_, ?_⟩
  · intro a i hi hle hki
    exact ⟨hX.1 a i hi (A.le_trans _ _ _ hle (A.meet_le_left _ _)) hki,
           hY.1 a i hi (A.le_trans _ _ _ hle (A.meet_le_right _ _)) hki⟩
  · intro p hp hle
    exact A.le_meet _ _ _ (hX.2 p hp.1 hle) (hY.2 p hp.2 hle)

theorem band_gneg {L n k : Nat} {x : α} {X : Fact (monoidMA A) (pole A L n)}
    (hL : 1 ≤ L) (hkL : L ≤ k) (hX : Band A L n k x X) :
    Band A L n (k + L) (gneg A x) (gneg (Cn A L n) X) := by
  refine ⟨?_, ?_⟩
  · intro b j hj hb hjk
    rw [phase_gneg_val]
    intro p hp
    by_cases hle : p.val.2 + k ≤ n
    · have hax : A.le p.val.1 x := hX.2 p hp hle
      right; left
      refine ⟨?_, ?_⟩
      · exact A.le_trans _ _ _ (mul_le_mul A hax hb) (imp_mul_le A x A.zero)
      · change L ≤ p.val.2 + j; omega
    · right; right
      change n + 1 ≤ p.val.2 + j
      omega
  · intro q hq hle
    rw [phase_gneg_val] at hq
    have hk1 : 1 ≤ k := Nat.le_trans hL hkL
    have hxk : X.val (mkMA A x k hk1) := hX.1 x k hk1 (A.le_refl x) (Nat.le_refl k)
    have htest := hq (mkMA A x k hk1) hxk
    have hlt : ¬ (n + 1 ≤ k + q.val.2) := by omega
    rcases htest with hbot | ⟨h2, _⟩ | hbig
    · change A.mul x q.val.1 = A.bot at hbot
      rw [gneg, ← A.residuation, A.mul_comm, hbot]
      exact A.bot_le _
    · change A.le (A.mul x q.val.1) A.zero at h2
      rw [gneg, ← A.residuation, A.mul_comm]
      exact h2
    · change n + 1 ≤ k + q.val.2 at hbig
      exact absurd hbig hlt

theorem band_mul {L n k : Nat} {x y : α} {X Y : Fact (monoidMA A) (pole A L n)}
    (hL : 1 ≤ L) (hkL : L ≤ k)
    (hX : Band A L n k x X) (hY : Band A L n k y Y) :
    Band A L n (2 * k + L) (A.mul x y) ((Cn A L n).mul X Y) := by
  have hk1 : 1 ≤ k := Nat.le_trans hL hkL
  refine ⟨?_, ?_⟩
  · intro c r hr hle hkr b hb
    have hxk : X.val (mkMA A x k hk1) := hX.1 x k hk1 (A.le_refl x) (Nat.le_refl k)
    have hyk : Y.val (mkMA A y k hk1) := hY.1 y k hk1 (A.le_refl y) (Nat.le_refl k)
    have hxy : phaseMulRaw (monoidMA A) X.val Y.val (mkMA A (A.mul x y) (k + k) (by omega)) :=
      ⟨mkMA A x k hk1, mkMA A y k hk1, hxk, hyk, rfl⟩
    have h1 := hb (mkMA A (A.mul x y) (k + k) (by omega)) hxy
    apply pole_mono A L n (p₂ := mulMA A (mkMA A (A.mul x y) (k + k) (by omega)) b) _ _ h1
    · change A.le (A.mul b.val.1 c) (A.mul (A.mul x y) b.val.1)
      rw [A.mul_comm b.val.1 c]
      exact mul_le_mul_right A hle b.val.1
    · change (k + k) + b.val.2 ≤ b.val.2 + r
      omega
  · intro q hq hle
    have hmem : perp (monoidMA A) (pole A L n) (phaseMulRaw (monoidMA A) X.val Y.val)
        (mkMA A (gneg A (A.mul x y)) (2 * k + L) (by omega)) := by
      intro _ ⟨p₁, p₂, hp₁, hp₂, heq⟩
      subst heq
      by_cases h1 : p₁.val.2 + k ≤ n
      · by_cases h2 : p₂.val.2 + k ≤ n
        · have hx1 := hX.2 p₁ hp₁ h1
          have hy2 := hY.2 p₂ hp₂ h2
          right; left
          refine ⟨?_, ?_⟩
          · exact A.le_trans _ _ _ (mul_le_mul_right A (mul_le_mul A hx1 hy2) _)
              (imp_mul_le A (A.mul x y) A.zero)
          · change L ≤ p₁.val.2 + p₂.val.2 + (2 * k + L); omega
        · right; right
          change n + 1 ≤ p₁.val.2 + p₂.val.2 + (2 * k + L)
          omega
      · right; right
        change n + 1 ≤ p₁.val.2 + p₂.val.2 + (2 * k + L)
        omega
    have htest := hq (mkMA A (gneg A (A.mul x y)) (2 * k + L) (by omega)) hmem
    have hlt : ¬ (n + 1 ≤ (2 * k + L) + q.val.2) := by omega
    rcases htest with hbot | ⟨h2, _⟩ | hbig
    · change A.mul (gneg A (A.mul x y)) q.val.1 = A.bot at hbot
      have h0 : A.le (A.mul q.val.1 (gneg A (A.mul x y))) A.zero := by
        rw [A.mul_comm, hbot]; exact A.bot_le _
      have h1 := (A.residuation q.val.1 (gneg A (A.mul x y)) A.zero).mp h0
      change A.le q.val.1 (gneg A (gneg A (A.mul x y))) at h1
      rwa [gneg_gneg] at h1
    · change A.le (A.mul (gneg A (A.mul x y)) q.val.1) A.zero at h2
      rw [A.mul_comm] at h2
      have h1 := (A.residuation q.val.1 (gneg A (A.mul x y)) A.zero).mp h2
      change A.le q.val.1 (gneg A (gneg A (A.mul x y))) at h1
      rwa [gneg_gneg] at h1
    · change n + 1 ≤ (2 * k + L) + q.val.2 at hbig
      exact absurd hbig hlt

theorem band_join {L n k : Nat} {x y : α} {X Y : Fact (monoidMA A) (pole A L n)}
    (hL : 1 ≤ L) (hkL : L ≤ k)
    (hX : Band A L n k x X) (hY : Band A L n k y Y) :
    Band A L n (k + 2 * L) (A.join x y) ((Cn A L n).join X Y) := by
  have h1 := band_gneg A hL hkL hX
  have h2 := band_gneg A hL hkL hY
  have h3 := band_meet A h1 h2
  have h4 := band_gneg A hL (by omega) h3
  have heqA : gneg A (A.meet (gneg A x) (gneg A y)) = A.join x y := by
    rw [gneg_meet, gneg_gneg, gneg_gneg]
  have heqB : gneg (Cn A L n) ((Cn A L n).meet (gneg (Cn A L n) X) (gneg (Cn A L n) Y)) =
      (Cn A L n).join X Y := by
    rw [gneg_meet, gneg_gneg, gneg_gneg]
  rw [heqA, heqB] at h4
  exact Band_mono A (by omega) h4

theorem band_imp {L n k : Nat} {x y : α} {X Y : Fact (monoidMA A) (pole A L n)}
    (hL : 1 ≤ L) (hkL : L ≤ k)
    (hX : Band A L n k x X) (hY : Band A L n k y Y) :
    Band A L n (2 * k + 4 * L) (A.imp x y) ((Cn A L n).imp X Y) := by
  have hY' := band_gneg A hL hkL hY
  have hX' := Band_mono A (by omega : k ≤ k + L) hX
  have hm := band_mul A hL (by omega) hX' hY'
  have hg := band_gneg A hL (by omega) hm
  have heqA : gneg A (A.mul x (gneg A y)) = A.imp x y := (imp_eq_gneg_mul_gneg A x y).symm
  have heqB : gneg (Cn A L n) ((Cn A L n).mul X (gneg (Cn A L n) Y)) = (Cn A L n).imp X Y :=
    (imp_eq_gneg_mul_gneg (Cn A L n) X Y).symm
  rw [heqA, heqB] at hg
  exact Band_mono A (by omega) hg

theorem eval_in_band (L n : Nat) (hL : 1 ≤ L) (env : Nat → α) (t : Term) :
    Band A L n (L * 6 ^ termDepth t) (t.eval A env)
      (t.eval (Cn A L n) (fun v => principalFact A L n hL (env v))) := by
  induction t with
  | var v =>
      simpa [termDepth, Term.eval] using band_principalFact A L n hL (env v)
  | zero =>
      simpa [termDepth, Term.eval] using band_zero A L n
  | one =>
      simpa [termDepth, Term.eval] using band_one A L n hL
  | top =>
      simpa [termDepth, Term.eval] using band_top A L n
  | bot =>
      simpa [termDepth, Term.eval] using band_bot A L n hL
  | meet s t ihs iht =>
      let m := max (termDepth s) (termDepth t)
      have hs : Band A L n (L * 6 ^ m) (s.eval A env) _ :=
        Band_mono A (Nat.mul_le_mul_left L (pow_six_mono (Nat.le_max_left _ _))) ihs
      have ht : Band A L n (L * 6 ^ m) (t.eval A env) _ :=
        Band_mono A (Nat.mul_le_mul_left L (pow_six_mono (Nat.le_max_right _ _))) iht
      have hstep := mul_pow_six_step L m
      exact Band_mono A (by omega : L * 6 ^ m ≤ L * 6 ^ (m + 1)) (band_meet A hs ht)
  | join s t ihs iht =>
      let m := max (termDepth s) (termDepth t)
      have hs : Band A L n (L * 6 ^ m) (s.eval A env) _ :=
        Band_mono A (Nat.mul_le_mul_left L (pow_six_mono (Nat.le_max_left _ _))) ihs
      have ht : Band A L n (L * 6 ^ m) (t.eval A env) _ :=
        Band_mono A (Nat.mul_le_mul_left L (pow_six_mono (Nat.le_max_right _ _))) iht
      have hkL : L ≤ L * 6 ^ m := Nat.le_mul_of_pos_right L (pow_six_pos m)
      have hstep := mul_pow_six_step L m
      exact Band_mono A (by omega : L * 6 ^ m + 2 * L ≤ L * 6 ^ (m + 1)) (band_join A hL hkL hs ht)
  | mul s t ihs iht =>
      let m := max (termDepth s) (termDepth t)
      have hs : Band A L n (L * 6 ^ m) (s.eval A env) _ :=
        Band_mono A (Nat.mul_le_mul_left L (pow_six_mono (Nat.le_max_left _ _))) ihs
      have ht : Band A L n (L * 6 ^ m) (t.eval A env) _ :=
        Band_mono A (Nat.mul_le_mul_left L (pow_six_mono (Nat.le_max_right _ _))) iht
      have hkL : L ≤ L * 6 ^ m := Nat.le_mul_of_pos_right L (pow_six_pos m)
      have hstep := mul_pow_six_step L m
      exact Band_mono A (by omega : 2 * (L * 6 ^ m) + L ≤ L * 6 ^ (m + 1)) (band_mul A hL hkL hs ht)
  | imp s t ihs iht =>
      let m := max (termDepth s) (termDepth t)
      have hs : Band A L n (L * 6 ^ m) (s.eval A env) _ :=
        Band_mono A (Nat.mul_le_mul_left L (pow_six_mono (Nat.le_max_left _ _))) ihs
      have ht : Band A L n (L * 6 ^ m) (t.eval A env) _ :=
        Band_mono A (Nat.mul_le_mul_left L (pow_six_mono (Nat.le_max_right _ _))) iht
      have hkL : L ≤ L * 6 ^ m := Nat.le_mul_of_pos_right L (pow_six_pos m)
      have hstep := mul_pow_six_step L m
      exact Band_mono A hstep (band_imp A hL hkL hs ht)

theorem band_sep {L n k : Nat} {x y : α} {X Y : Fact (monoidMA A) (pole A L n)}
    (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n)
    (hX : Band A L n k x X) (hY : Band A L n k y Y)
    (heq : X = Y) : x = y := by
  subst heq
  have h1 : X.val (mkMA A x k hk1) := hX.1 x k hk1 (A.le_refl x) (Nat.le_refl k)
  have h2 : X.val (mkMA A y k hk1) := hY.1 y k hk1 (A.le_refl y) (Nat.le_refl k)
  have hkn' : k + k ≤ n := by omega
  exact A.le_antisymm _ _ (hY.2 _ h1 hkn') (hX.2 _ h2 hkn')

theorem not_satisfies_Cn (L n : Nat) (hL : 1 ≤ L) (e : Term × Term)
    (hn : 2 * (L * 6 ^ max (termDepth e.1) (termDepth e.2)) ≤ n)
    (hfail : ¬ Satisfies A e) : ¬ Satisfies (Cn A L n) e := by
  intro hsat
  apply hfail
  intro env
  let envC := fun v => principalFact A L n hL (env v)
  have h1 := eval_in_band A L n hL env e.1
  have h2 := eval_in_band A L n hL env e.2
  let k := L * 6 ^ max (termDepth e.1) (termDepth e.2)
  have h1' : Band A L n k (e.1.eval A env) (e.1.eval (Cn A L n) envC) :=
    Band_mono A (Nat.mul_le_mul_left L (pow_six_mono (Nat.le_max_left _ _))) h1
  have h2' : Band A L n k (e.2.eval A env) (e.2.eval (Cn A L n) envC) :=
    Band_mono A (Nat.mul_le_mul_left L (pow_six_mono (Nat.le_max_right _ _))) h2
  have hk1 : 1 ≤ k := Nat.le_trans hL (Nat.le_mul_of_pos_right L (pow_six_pos _))
  exact band_sep A hk1 hn h1' h2' (hsat envC)

theorem cn_mem_ge_one_of_not_one_le {L n : Nat} {X : Fact (monoidMA A) (pole A L n)}
    (h : ¬ (Cn A L n).le (Cn A L n).one X) :
    ∀ p : MA A, X.val p → 1 ≤ p.val.2 := by
  intro p hp
  rcases p.property with heq | hge
  · exfalso
    apply h
    rw [phase_one_le_iff]
    have hp1 : p = (monoidMA A).one := Subtype.ext heq
    rw [← hp1]
    exact hp
  · exact hge

theorem cn_pow_le_level {L n : Nat} {X : Fact (monoidMA A) (pole A L n)}
    (hX : ∀ p : MA A, X.val p → 1 ≤ p.val.2) :
    ∀ k, ∀ p : MA A, (mulPow (Cn A L n) X k).val p →
      perp (monoidMA A) (pole A L n)
        (perp (monoidMA A) (pole A L n) (fun q : MA A => k ≤ q.val.2)) p := by
  intro k
  induction k with
  | zero =>
      intro p _
      exact subset_perp_perp (monoidMA A) (pole A L n) _ p (Nat.zero_le _)
  | succ k ih =>
      apply closure_le_of_subset (monoidMA A) (pole A L n) (perp_perp_perp _ _ _)
      intro c ⟨p, q, hp, hq, heq⟩
      subst heq
      have hq1 : 1 ≤ q.val.2 := hX q hq
      have hp' := ih p hp
      intro d hd
      have hd' : perp (monoidMA A) (pole A L n) (fun r : MA A => k ≤ r.val.2) (mulMA A q d) := by
        intro r hr
        have h1 : k + 1 ≤ (mulMA A r q).val.2 := by
          change k + 1 ≤ r.val.2 + q.val.2
          omega
        have h2 := hd (mulMA A r q) h1
        have h3 : (monoidMA A).mul r ((monoidMA A).mul q d) =
            (monoidMA A).mul ((monoidMA A).mul r q) d := ((monoidMA A).mul_assoc r q d).symm
        change pole A L n ((monoidMA A).mul r ((monoidMA A).mul q d))
        rw [h3]
        exact h2
      have hres := hp' (mulMA A q d) hd'
      have h4 : (monoidMA A).mul d ((monoidMA A).mul p q) =
          (monoidMA A).mul ((monoidMA A).mul q d) p := by
        rw [(monoidMA A).mul_comm ((monoidMA A).mul q d) p,
            (monoidMA A).mul_comm d ((monoidMA A).mul p q), (monoidMA A).mul_assoc]
      change pole A L n ((monoidMA A).mul d ((monoidMA A).mul p q))
      rw [h4]
      exact hres

theorem cn_not_one_le_pow_bot {L n : Nat} {X : Fact (monoidMA A) (pole A L n)}
    (h : ¬ (Cn A L n).le (Cn A L n).one X) :
    mulPow (Cn A L n) X (n + 1) = (Cn A L n).bot := by
  apply (Cn A L n).le_antisymm _ _ _ ((Cn A L n).bot_le _)
  intro p hp
  have h1 := cn_pow_le_level A (cn_mem_ge_one_of_not_one_le A h) (n + 1) p hp
  apply closure_le_of_subset (monoidMA A) (pole A L n) ((Cn A L n).bot.property) _ p h1
  intro q hq r _
  right; right
  change n + 1 ≤ r.val.2 + q.val.2
  omega

theorem cn_satisfies_H (L n : Nat) (hL : 1 ≤ L) (hnt : A.bot ≠ A.top) :
    Satisfies (Cn A L n) (termPow (Term.meet Term.zero Term.one) (n + 1), Term.bot) := by
  intro env
  rw [eval_termPow]
  simp only [Term.eval]
  apply cn_not_one_le_pow_bot
  intro h
  have h0 : (Cn A L n).le (Cn A L n).one (Cn A L n).zero :=
    (Cn A L n).le_trans _ _ _ h ((Cn A L n).meet_le_left _ _)
  rw [phase_one_le_iff] at h0
  rcases h0 with hbot | ⟨_, hLe⟩ | hbig
  · exact one_ne_bot A hnt hbot
  · change L ≤ 0 at hLe; omega
  · change n + 1 ≤ 0 at hbig; omega

theorem cn_satisfies_G (L n : Nat) (hn : 1 ≤ n) (hnt : A.bot ≠ A.top) :
    Satisfies (Cn A L n)
      (termPow (Term.meet (Term.mul (Term.var 0) Term.top) Term.one) (n + 1),
       termPow (Term.meet (Term.var 0) Term.one) (n + 1)) := by
  intro env
  rw [eval_termPow, eval_termPow]
  simp only [Term.eval]
  let X := env 0
  by_cases h : (Cn A L n).le (Cn A L n).one X
  · have htop : (Cn A L n).le (Cn A L n).one ((Cn A L n).mul X (Cn A L n).top) := by
      have h1 := mul_le_mul (Cn A L n) h ((Cn A L n).le_top (Cn A L n).one)
      rwa [(Cn A L n).mul_one] at h1
    rw [meet_eq_right (Cn A L n) h, meet_eq_right (Cn A L n) htop, mulPow_one]
  · have hX1 : ∀ p : MA A, X.val p → 1 ≤ p.val.2 := cn_mem_ge_one_of_not_one_le A h
    have hnot : ¬ (Cn A L n).le (Cn A L n).one ((Cn A L n).mul X (Cn A L n).top) := by
      intro hle
      rw [phase_one_le_iff] at hle
      have hmem : perp (monoidMA A) (pole A L n)
          (phaseMulRaw (monoidMA A) X.val (Cn A L n).top.val)
          (mkMA A A.top n hn) := by
        intro _ ⟨p, q, hp, _, heq⟩
        subst heq
        right; right
        have hp1 := hX1 p hp
        change n + 1 ≤ p.val.2 + q.val.2 + n
        omega
      have htest := hle (mkMA A A.top n hn) hmem
      have hlt : ¬ (n + 1 ≤ n + 0) := by omega
      rcases htest with hbot | ⟨hzero, _⟩ | hbig
      · change A.mul A.top A.one = A.bot at hbot
        rw [A.mul_one] at hbot
        exact hnt hbot.symm
      · change A.le (A.mul A.top A.one) A.zero at hzero
        rw [A.mul_one] at hzero
        exact not_top_le_zero A hnt hzero
      · change n + 1 ≤ n + 0 at hbig
        exact absurd hbig hlt
    have hL1 : ¬ (Cn A L n).le (Cn A L n).one ((Cn A L n).meet X (Cn A L n).one) :=
      fun h1 => h ((Cn A L n).le_trans _ _ _ h1 ((Cn A L n).meet_le_left _ _))
    have hL2 : ¬ (Cn A L n).le (Cn A L n).one
        ((Cn A L n).meet ((Cn A L n).mul X (Cn A L n).top) (Cn A L n).one) :=
      fun h1 => hnot ((Cn A L n).le_trans _ _ _ h1 ((Cn A L n).meet_le_left _ _))
    rw [cn_not_one_le_pow_bot A hL1, cn_not_one_le_pow_bot A hL2]

theorem cn_satisfies_v_pow (n : Nat) (hn : 2 ≤ n) (hz : A.zero ≠ A.bot) :
    Satisfies (Cn A 1 n)
      (termPow (Term.meet (Term.imp Term.top Term.one) Term.one) (n + 1), Term.bot) := by
  intro env
  rw [eval_termPow]
  simp only [Term.eval]
  apply cn_not_one_le_pow_bot
  intro h
  have hv : (Cn A 1 n).le (Cn A 1 n).one ((Cn A 1 n).imp (Cn A 1 n).top (Cn A 1 n).one) :=
    (Cn A 1 n).le_trans _ _ _ h ((Cn A 1 n).meet_le_left _ _)
  rw [one_le_imp_iff] at hv
  have htop1 : (Cn A 1 n).one.val (mkMA A A.top 1 (Nat.le_refl 1)) := hv _ trivial
  have hband := band_one A 1 n (Nat.le_refl 1)
  have hle : A.le A.top A.one := hband.2 _ htop1 (by change 1 + 1 ≤ n; omega)
  have hone : A.one = A.top := A.le_antisymm _ _ (A.le_top _) hle
  exact hz ((zero_eq_bot_iff A).mpr hone)

theorem cn_v_mem (L n : Nat) :
    ((Cn A L n).imp (Cn A L n).top (Cn A L n).one).val
      (mkMA A (A.imp A.top A.one) 1 (Nat.le_refl 1)) := by
  intro q _ r hr
  apply pole_mono A L n (p₂ := r) _ _ hr
  · change A.le (A.mul r.val.1 (A.mul (A.imp A.top A.one) q.val.1)) r.val.1
    have h1 : A.le (A.mul (A.imp A.top A.one) q.val.1) A.one :=
      A.le_trans _ _ _ (mul_le_mul_left A _ (A.le_top q.val.1)) (mul_imp_le A A.top A.one)
    have h2 := mul_le_mul_left A r.val.1 h1
    rwa [A.mul_one] at h2
  · change r.val.2 ≤ r.val.2 + (1 + q.val.2)
    omega

theorem cn_v_pow_mem (L n : Nat) :
    ∀ k, (hk : 1 ≤ k) →
      (mulPow (Cn A L n) ((Cn A L n).imp (Cn A L n).top (Cn A L n).one) k).val
        (mkMA A (mulPow A (A.imp A.top A.one) k) k hk)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
      have hv := cn_v_mem A L n
      have h1 : mulPow (Cn A L n) ((Cn A L n).imp (Cn A L n).top (Cn A L n).one) 1 =
          (Cn A L n).imp (Cn A L n).top (Cn A L n).one := one_mul (Cn A L n) _
      have h2 : mulPow A (A.imp A.top A.one) 1 = A.imp A.top A.one := one_mul A _
      rw [h1, h2]
      exact hv
  | k + 2, _ => by
      have ih := cn_v_pow_mem L n (k + 1) (by omega)
      have hv := cn_v_mem A L n
      apply subset_perp_perp (monoidMA A) (pole A L n)
      exact ⟨mkMA A (mulPow A (A.imp A.top A.one) (k + 1)) (k + 1) (by omega),
             mkMA A (A.imp A.top A.one) 1 (Nat.le_refl 1), ih, hv, rfl⟩

theorem cn_satisfies_K (k n : Nat) (hk : 1 ≤ k) (hn : 2 * (k + 1) ≤ n)
    (hvne : mulPow A (A.imp A.top A.one) k ≠ A.bot) :
    Satisfies (Cn A (k + 1) n)
      (termPow
        (Term.meet
          (Term.imp (termPow (Term.imp Term.top Term.one) k) (Term.mul Term.zero Term.top))
          Term.one)
        (n + 1),
       Term.bot) := by
  intro env
  rw [eval_termPow]
  simp only [Term.eval, eval_termPow]
  apply cn_not_one_le_pow_bot
  intro h
  have himp : (Cn A (k + 1) n).le (Cn A (k + 1) n).one
      ((Cn A (k + 1) n).imp
        (mulPow (Cn A (k + 1) n) ((Cn A (k + 1) n).imp (Cn A (k + 1) n).top (Cn A (k + 1) n).one) k)
        ((Cn A (k + 1) n).mul (Cn A (k + 1) n).zero (Cn A (k + 1) n).top)) :=
    (Cn A (k + 1) n).le_trans _ _ _ h ((Cn A (k + 1) n).meet_le_left _ _)
  rw [one_le_imp_iff] at himp
  have hmemv := cn_v_pow_mem A (k + 1) n k hk
  have hmemu := himp _ hmemv
  have hperp : perp (monoidMA A) (pole A (k + 1) n)
      (phaseMulRaw (monoidMA A) (Cn A (k + 1) n).zero.val (Cn A (k + 1) n).top.val)
      (mkMA A A.top (n - k) (by omega)) := by
    intro _ ⟨p, q, hp, _, heq⟩
    subst heq
    rcases hp with hbot | ⟨_, hLk⟩ | hbig
    · left
      change A.mul (A.mul p.val.1 q.val.1) A.top = A.bot
      rw [hbot, bot_mul, bot_mul]
    · right; right
      change n + 1 ≤ p.val.2 + q.val.2 + (n - k)
      omega
    · right; right
      change n + 1 ≤ p.val.2 + q.val.2 + (n - k)
      omega
  have htest := hmemu (mkMA A A.top (n - k) (by omega)) hperp
  have hlt : ¬ (n + 1 ≤ (n - k) + k) := by omega
  rcases htest with hbot | ⟨hzero, _⟩ | hbig
  · change A.mul A.top (mulPow A (A.imp A.top A.one) k) = A.bot at hbot
    have h0 : A.le (A.mul (mulPow A (A.imp A.top A.one) k) A.top) A.zero := by
      rw [A.mul_comm, hbot]; exact A.bot_le _
    exact hvne ((mul_top_le_zero_iff A _).mp h0)
  · change A.le (A.mul A.top (mulPow A (A.imp A.top A.one) k)) A.zero at hzero
    rw [A.mul_comm] at hzero
    exact hvne ((mul_top_le_zero_iff A _).mp hzero)
  · change n + 1 ≤ (n - k) + k at hbig
    exact absurd hbig hlt

end ShiftMonoid

section TwistIntegral

variable {β : Type} (L : GirardAlgebra β)

def TwistCarrier (r : β) := { p : β × β // L.le (L.mul p.1 p.2) r }

theorem TwistCarrier.ext {r : β} {x y : TwistCarrier L r} (h1 : x.val.1 = y.val.1)
    (h2 : x.val.2 = y.val.2) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

theorem meet3_symm {a b c : β} :
    L.meet (L.imp (L.mul a b) c) (L.meet (L.imp b (L.imp a c)) (L.imp c (L.imp a b))) =
    L.meet (L.imp (L.mul a b) c) (L.meet (L.imp b (L.imp a c)) (L.imp c (L.imp a b))) := rfl

def twistAlg (hzero : L.zero = L.bot) (hone : L.one = L.top) (r : β) :
    GirardAlgebra (TwistCarrier L r) where
  le x y := L.le x.val.1 y.val.1 ∧ L.le y.val.2 x.val.2
  meet x y := ⟨(L.meet x.val.1 y.val.1, L.join x.val.2 y.val.2), by
    dsimp only
    rw [mul_join]
    exact L.join_le _ _ _
      (L.le_trans _ _ _ (mul_le_mul_right L (L.meet_le_left _ _) _) x.property)
      (L.le_trans _ _ _ (mul_le_mul_right L (L.meet_le_right _ _) _) y.property)⟩
  join x y := ⟨(L.join x.val.1 y.val.1, L.meet x.val.2 y.val.2), by
    dsimp only
    rw [join_mul]
    exact L.join_le _ _ _
      (L.le_trans _ _ _ (mul_le_mul_left L _ (L.meet_le_left _ _)) x.property)
      (L.le_trans _ _ _ (mul_le_mul_left L _ (L.meet_le_right _ _)) y.property)⟩
  mul x y := ⟨(L.mul x.val.1 y.val.1, L.meet (L.imp x.val.1 y.val.2) (L.imp y.val.1 x.val.2)), by
    dsimp only
    refine L.le_trans _ _ _ (mul_le_mul_left L _ (L.meet_le_left _ _)) ?_
    rw [L.mul_comm x.val.1 y.val.1, L.mul_assoc]
    exact L.le_trans _ _ _ (mul_le_mul_left L _ (imp_mul_le L x.val.1 y.val.2)) y.property⟩
  imp x y := ⟨(L.meet (L.imp x.val.1 y.val.1) (L.imp y.val.2 x.val.2), L.mul x.val.1 y.val.2), by
    dsimp only
    refine L.le_trans _ _ _ (mul_le_mul_right L (L.meet_le_left _ _) _) ?_
    rw [← L.mul_assoc]
    exact L.le_trans _ _ _ (mul_le_mul_right L (mul_imp_le L x.val.1 y.val.1) _) y.property⟩
  zero := ⟨(r, L.one), by dsimp only; rw [L.mul_one]; exact L.le_refl r⟩
  one := ⟨(L.one, r), by dsimp only; rw [one_mul]; exact L.le_refl r⟩
  top := ⟨(L.one, L.zero), by dsimp only; rw [one_mul, hzero]; exact L.bot_le r⟩
  bot := ⟨(L.zero, L.one), by dsimp only; rw [L.mul_one, hzero]; exact L.bot_le r⟩
  le_refl _ := ⟨L.le_refl _, L.le_refl _⟩
  le_antisymm _ _ h1 h2 := TwistCarrier.ext L (L.le_antisymm _ _ h1.1 h2.1) (L.le_antisymm _ _ h2.2 h1.2)
  le_trans _ _ _ h1 h2 := ⟨L.le_trans _ _ _ h1.1 h2.1, L.le_trans _ _ _ h2.2 h1.2⟩
  meet_le_left _ _ := ⟨L.meet_le_left _ _, L.le_join_left _ _⟩
  meet_le_right _ _ := ⟨L.meet_le_right _ _, L.le_join_right _ _⟩
  le_meet _ _ _ h1 h2 := ⟨L.le_meet _ _ _ h1.1 h2.1, L.join_le _ _ _ h1.2 h2.2⟩
  le_join_left _ _ := ⟨L.le_join_left _ _, L.meet_le_left _ _⟩
  le_join_right _ _ := ⟨L.le_join_right _ _, L.meet_le_right _ _⟩
  join_le _ _ _ h1 h2 := ⟨L.join_le _ _ _ h1.1 h2.1, L.le_meet _ _ _ h1.2 h2.2⟩
  mul_assoc x y z := by
    let a1 := x.val.1; let a2 := x.val.2
    let b1 := y.val.1; let b2 := y.val.2
    let c1 := z.val.1; let c2 := z.val.2
    apply TwistCarrier.ext L
    · exact L.mul_assoc a1 b1 c1
    · change L.meet (L.imp (L.mul a1 b1) c2) (L.imp c1 (L.meet (L.imp a1 b2) (L.imp b1 a2))) =
        L.meet (L.imp a1 (L.meet (L.imp b1 c2) (L.imp c1 b2))) (L.imp (L.mul b1 c1) a2)
      rw [imp_meet L, imp_meet L, ← imp_curry L c1 a1 b2, ← imp_curry L c1 b1 a2,
          ← imp_curry L a1 b1 c2, ← imp_curry L a1 c1 b2,
          L.mul_comm c1 a1, L.mul_comm c1 b1]
      apply L.le_antisymm
      · refine L.le_meet _ _ _ (L.le_meet _ _ _ (L.meet_le_left _ _)
          (L.le_trans _ _ _ (L.meet_le_right _ _) (L.meet_le_left _ _)))
          (L.le_trans _ _ _ (L.meet_le_right _ _) (L.meet_le_right _ _))
      · refine L.le_meet _ _ _ (L.le_trans _ _ _ (L.meet_le_left _ _) (L.meet_le_left _ _))
          (L.le_meet _ _ _ (L.le_trans _ _ _ (L.meet_le_left _ _) (L.meet_le_right _ _))
          (L.meet_le_right _ _))
  mul_comm x y := by
    apply TwistCarrier.ext L
    · exact L.mul_comm _ _
    · exact L.le_antisymm _ _
        (L.le_meet _ _ _ (L.meet_le_right _ _) (L.meet_le_left _ _))
        (L.le_meet _ _ _ (L.meet_le_right _ _) (L.meet_le_left _ _))
  mul_one x := by
    apply TwistCarrier.ext L
    · exact L.mul_one _
    · dsimp only
      rw [one_imp]
      have h : L.le x.val.2 (L.imp x.val.1 r) := by
        rw [← L.residuation, L.mul_comm]
        exact x.property
      exact meet_eq_right L h
  residuation x y z := by
    let a1 := x.val.1; let a2 := x.val.2
    let b1 := y.val.1; let b2 := y.val.2
    let c1 := z.val.1; let c2 := z.val.2
    change (L.le (L.mul a1 b1) c1 ∧ L.le c2 (L.meet (L.imp a1 b2) (L.imp b1 a2))) ↔
      (L.le a1 (L.meet (L.imp b1 c1) (L.imp c2 b2)) ∧ L.le (L.mul b1 c2) a2)
    constructor
    · intro ⟨h1, h2⟩
      have h2l : L.le c2 (L.imp a1 b2) := L.le_trans _ _ _ h2 (L.meet_le_left _ _)
      have h2r : L.le c2 (L.imp b1 a2) := L.le_trans _ _ _ h2 (L.meet_le_right _ _)
      refine ⟨L.le_meet _ _ _ ((L.residuation a1 b1 c1).mp h1) ?_, ?_⟩
      · rw [← L.residuation, L.mul_comm]
        exact (L.residuation c2 a1 b2).mpr h2l
      · rw [L.mul_comm]
        exact (L.residuation c2 b1 a2).mpr h2r
    · intro ⟨h1, h2⟩
      have h1l : L.le a1 (L.imp b1 c1) := L.le_trans _ _ _ h1 (L.meet_le_left _ _)
      have h1r : L.le a1 (L.imp c2 b2) := L.le_trans _ _ _ h1 (L.meet_le_right _ _)
      refine ⟨(L.residuation a1 b1 c1).mpr h1l, L.le_meet _ _ _ ?_ ?_⟩
      · rw [← L.residuation, L.mul_comm]
        exact (L.residuation a1 c2 b2).mpr h1r
      · rw [← L.residuation, L.mul_comm]
        exact h2
  involutive x := by
    have hneg : ∀ w : TwistCarrier L r,
        L.meet (L.imp w.val.1 r) (L.imp L.one w.val.2) = w.val.2 := by
      intro w
      rw [one_imp]
      have h : L.le w.val.2 (L.imp w.val.1 r) := by
        rw [← L.residuation, L.mul_comm]
        exact w.property
      exact meet_eq_right L h
    let nx : TwistCarrier L r :=
      ⟨(L.meet (L.imp x.val.1 r) (L.imp L.one x.val.2), L.mul x.val.1 L.one), by
        dsimp only
        refine L.le_trans _ _ _ (mul_le_mul_right L (L.meet_le_left _ _) _) ?_
        rw [L.mul_one]
        exact mul_imp_le L x.val.1 r⟩
    have hnx1 : nx.val.1 = x.val.2 := hneg x
    have hnx2 : nx.val.2 = x.val.1 := L.mul_one x.val.1
    apply TwistCarrier.ext L
    · change L.meet (L.imp nx.val.1 r) (L.imp L.one nx.val.2) = x.val.1
      rw [hneg nx, hnx2]
    · change L.mul nx.val.1 L.one = x.val.2
      rw [L.mul_one, hnx1]
  bot_le x := ⟨by dsimp only; rw [hzero]; exact L.bot_le _, by dsimp only; rw [hone]; exact L.le_top _⟩
  le_top x := ⟨by dsimp only; rw [hone]; exact L.le_top _, by dsimp only; rw [hzero]; exact L.bot_le _⟩

theorem twist_pow_eq (hzero : L.zero = L.bot) (hone : L.one = L.top) (r : β)
    (u : β) (hu : L.le (L.mul u r) r) :
    ∀ k, (mulPow (twistAlg L hzero hone r) ⟨(u, r), hu⟩ (k + 1)).val =
      (mulPow L u (k + 1), L.imp (mulPow L u k) r)
  | 0 => by
      let w : TwistCarrier L r := ⟨(u, r), hu⟩
      change ((twistAlg L hzero hone r).mul (twistAlg L hzero hone r).one w).val =
        (L.mul L.one u, L.imp L.one r)
      rw [one_mul (twistAlg L hzero hone r), one_mul L, one_imp L]
  | k + 1 => by
      have ih := twist_pow_eq hzero hone r u hu k
      change ((twistAlg L hzero hone r).mul
        (mulPow (twistAlg L hzero hone r) ⟨(u, r), hu⟩ (k + 1)) ⟨(u, r), hu⟩).val = _
      apply Prod.ext
      · change L.mul (mulPow (twistAlg L hzero hone r) ⟨(u, r), hu⟩ (k + 1)).val.1 u =
          L.mul (mulPow L u (k + 1)) u
        rw [ih]
      · change L.meet
            (L.imp (mulPow (twistAlg L hzero hone r) ⟨(u, r), hu⟩ (k + 1)).val.1 r)
            (L.imp u (mulPow (twistAlg L hzero hone r) ⟨(u, r), hu⟩ (k + 1)).val.2) =
          L.imp (L.mul (mulPow L u k) u) r
        rw [ih]
        dsimp only
        rw [← imp_curry, L.mul_comm u (mulPow L u k)]
        exact meet_self L _

theorem cn_integral_zero_eq_bot {α : Type} (A : GirardAlgebra α) (hz : A.zero = A.bot) (n : Nat) :
    (Cn A 1 n).zero = (Cn A 1 n).bot := by
  apply Fact.ext (monoidMA A) (pole A 1 n)
  intro p
  constructor
  · intro hp q _
    rcases hp with hbot | ⟨hle, _⟩ | hbig
    · left
      change A.mul q.val.1 p.val.1 = A.bot
      rw [hbot, mul_bot]
    · left
      change A.mul q.val.1 p.val.1 = A.bot
      rw [hz] at hle
      rw [A.le_antisymm _ _ hle (A.bot_le _), mul_bot]
    · right; right
      change n + 1 ≤ q.val.2 + p.val.2
      omega
  · intro hp
    have h1 := hp (oneMA A) trivial
    change pole A 1 n ((monoidMA A).mul (monoidMA A).one p) at h1
    rwa [(monoidMA A).one_mul] at h1

theorem cn_integral_one_eq_top {α : Type} (A : GirardAlgebra α) (hz : A.zero = A.bot) (n : Nat) :
    (Cn A 1 n).one = (Cn A 1 n).top :=
  (zero_eq_bot_iff (Cn A 1 n)).mp (cn_integral_zero_eq_bot A hz n)

def rElem {α : Type} (A : GirardAlgebra α) (hz : A.zero = A.bot) (n : Nat) (hn : 1 ≤ n) :
    Fact (monoidMA A) (pole A 1 (2 * n)) :=
  ⟨fun p => p.val.1 = A.bot ∨ 2 * n ≤ p.val.2, by
    have honeA : A.one = A.top := (zero_eq_bot_iff A).mp hz
    have hperp : perp (monoidMA A) (pole A 1 (2 * n))
        (fun p : MA A => p.val.1 = A.bot ∨ 2 * n ≤ p.val.2) =
        (fun q : MA A => q.val.1 = A.bot ∨ 1 ≤ q.val.2) := by
      funext q
      apply propext
      constructor
      · intro hq
        have htest := hq (mkMA A A.top (2 * n) (by omega)) (Or.inr (Nat.le_refl _))
        rcases htest with h1 | ⟨h2, _⟩ | h3
        · left
          change A.mul A.top q.val.1 = A.bot at h1
          rwa [← honeA, one_mul] at h1
        · left
          change A.le (A.mul A.top q.val.1) A.zero at h2
          rw [← honeA, one_mul, hz] at h2
          exact A.le_antisymm _ _ h2 (A.bot_le _)
        · right
          change 2 * n + 1 ≤ 2 * n + q.val.2 at h3
          omega
      · intro hq p hp
        rcases hq with hqb | hq1
        · left
          change A.mul p.val.1 q.val.1 = A.bot
          rw [hqb, mul_bot]
        · rcases hp with hpb | hp2n
          · left
            change A.mul p.val.1 q.val.1 = A.bot
            rw [hpb, bot_mul]
          · right; right
            change 2 * n + 1 ≤ p.val.2 + q.val.2
            omega
    rw [hperp]
    funext p
    apply propext
    constructor
    · intro hp
      have htest := hp (mkMA A A.top 1 (Nat.le_refl 1)) (Or.inr (Nat.le_refl 1))
      rcases htest with h1 | ⟨h2, _⟩ | h3
      · left
        change A.mul A.top p.val.1 = A.bot at h1
        rwa [← honeA, one_mul] at h1
      · left
        change A.le (A.mul A.top p.val.1) A.zero at h2
        rw [← honeA, one_mul, hz] at h2
        exact A.le_antisymm _ _ h2 (A.bot_le _)
      · right
        change 2 * n + 1 ≤ 1 + p.val.2 at h3
        omega
    · intro hp q hq
      rcases hq with hqb | hq1
      · left
        change A.mul q.val.1 p.val.1 = A.bot
        rw [hqb, bot_mul]
      · rcases hp with hpb | hp2n
        · left
          change A.mul q.val.1 p.val.1 = A.bot
          rw [hpb, mul_bot]
        · right; right
          change 2 * n + 1 ≤ q.val.2 + p.val.2
          omega⟩

def TBand {α : Type} (A : GirardAlgebra α) (hz : A.zero = A.bot) (n : Nat) (hn : 1 ≤ n)
    (k : Nat) (x : α) (p : TwistCarrier (Cn A 1 (2 * n)) (rElem A hz n hn)) : Prop :=
  Band A 1 (2 * n) k x p.val.1 ∧ Band A 1 (2 * n) k (gneg A x) p.val.2

theorem TBand_mono {α : Type} (A : GirardAlgebra α) (hz : A.zero = A.bot) (n : Nat) (hn : 1 ≤ n)
    {k₁ k₂ : Nat} {x : α} {p : TwistCarrier (Cn A 1 (2 * n)) (rElem A hz n hn)}
    (hk : k₁ ≤ k₂) (h : TBand A hz n hn k₁ x p) : TBand A hz n hn k₂ x p :=
  ⟨Band_mono A hk h.1, Band_mono A hk h.2⟩

def twistPrincipal {α : Type} (A : GirardAlgebra α) (hz : A.zero = A.bot) (n : Nat) (hn : 1 ≤ n)
    (x : α) : TwistCarrier (Cn A 1 (2 * n)) (rElem A hz n hn) :=
  ⟨(principalFact A 1 (2 * n) (Nat.le_refl 1) x,
    principalFact A 1 (2 * n) (Nat.le_refl 1) (gneg A x)), by
    apply closure_le_of_subset (monoidMA A) (pole A 1 (2 * n)) (rElem A hz n hn).property
    intro _ ⟨p, q, hp, hq, heq⟩
    subst heq
    by_cases hp1 : p.val.2 + 1 ≤ 2 * n
    · by_cases hq1 : q.val.2 + 1 ≤ 2 * n
      · left
        have hx := (band_principalFact A 1 (2 * n) (Nat.le_refl 1) x).2 p hp hp1
        have hnx := (band_principalFact A 1 (2 * n) (Nat.le_refl 1) (gneg A x)).2 q hq hq1
        have h0 : A.le (A.mul p.val.1 q.val.1) A.bot := by
          rw [← hz]
          exact A.le_trans _ _ _ (mul_le_mul A hx hnx) (imp_mul_le A x A.zero)
        exact A.le_antisymm _ _ h0 (A.bot_le _)
      · right
        change 2 * n ≤ p.val.2 + q.val.2
        omega
    · right
      change 2 * n ≤ p.val.2 + q.val.2
      omega⟩

theorem eval_in_TBand {α : Type} (A : GirardAlgebra α) (hz : A.zero = A.bot) (n : Nat) (hn : 1 ≤ n)
    (env : Nat → α) (t : Term) :
    let T := twistAlg (Cn A 1 (2 * n))
      (cn_integral_zero_eq_bot A hz (2 * n))
      (cn_integral_one_eq_top A hz (2 * n))
      (rElem A hz n hn)
    TBand A hz n hn (6 ^ termDepth t) (t.eval A env)
      (t.eval T (fun v => twistPrincipal A hz n hn (env v))) := by
  have honeA : A.one = A.top := (zero_eq_bot_iff A).mp hz
  have hband_r : Band A 1 (2 * n) 1 A.bot (rElem A hz n hn) := by
    refine ⟨?_, ?_⟩
    · intro a i hi hle _
      left
      exact A.le_antisymm _ _ hle (A.bot_le _)
    · intro p hp hle
      rcases hp with hbot | h2n
      · rw [hbot]; exact A.le_refl _
      · omega
  induction t with
  | var v =>
      exact ⟨band_principalFact A 1 (2 * n) (Nat.le_refl 1) (env v),
             band_principalFact A 1 (2 * n) (Nat.le_refl 1) (gneg A (env v))⟩
  | zero =>
      refine ⟨?_, ?_⟩
      · change Band A 1 (2 * n) 1 A.zero (rElem A hz n hn)
        rw [hz]; exact hband_r
      · change Band A 1 (2 * n) 1 (gneg A A.zero) (Cn A 1 (2 * n)).one
        rw [gneg_zero]; exact band_one A 1 (2 * n) (Nat.le_refl 1)
  | one =>
      refine ⟨?_, ?_⟩
      · change Band A 1 (2 * n) 1 A.one (Cn A 1 (2 * n)).one
        exact band_one A 1 (2 * n) (Nat.le_refl 1)
      · change Band A 1 (2 * n) 1 (gneg A A.one) (rElem A hz n hn)
        rw [gneg_one, hz]; exact hband_r
  | top =>
      refine ⟨?_, ?_⟩
      · change Band A 1 (2 * n) 1 A.top (Cn A 1 (2 * n)).one
        rw [← honeA]; exact band_one A 1 (2 * n) (Nat.le_refl 1)
      · change Band A 1 (2 * n) 1 (gneg A A.top) (Cn A 1 (2 * n)).zero
        rw [gneg_top, ← hz]; exact band_zero A 1 (2 * n)
  | bot =>
      refine ⟨?_, ?_⟩
      · change Band A 1 (2 * n) 1 A.bot (Cn A 1 (2 * n)).zero
        rw [← hz]; exact band_zero A 1 (2 * n)
      · change Band A 1 (2 * n) 1 (gneg A A.bot) (Cn A 1 (2 * n)).one
        rw [gneg_bot, ← honeA]; exact band_one A 1 (2 * n) (Nat.le_refl 1)
  | meet s t ihs iht =>
      let m := max (termDepth s) (termDepth t)
      have hs : TBand A hz n hn (6 ^ m) _ _ :=
        TBand_mono A hz n hn (pow_six_mono (Nat.le_max_left (termDepth s) (termDepth t))) ihs
      have ht : TBand A hz n hn (6 ^ m) _ _ :=
        TBand_mono A hz n hn (pow_six_mono (Nat.le_max_right (termDepth s) (termDepth t))) iht
      have hpow : 1 ≤ 6 ^ m := pow_six_pos m
      have h1 := band_meet A hs.1 ht.1
      have h2 := band_join A (Nat.le_refl 1) hpow hs.2 ht.2
      rw [← gneg_meet] at h2
      have hstep := mul_pow_six_step 1 m
      simp only [Nat.one_mul, Nat.mul_one] at hstep
      change TBand A hz n hn (6 ^ (m + 1)) _ _
      exact ⟨Band_mono A (by omega) h1, Band_mono A (by omega) h2⟩
  | join s t ihs iht =>
      let m := max (termDepth s) (termDepth t)
      have hs : TBand A hz n hn (6 ^ m) _ _ :=
        TBand_mono A hz n hn (pow_six_mono (Nat.le_max_left (termDepth s) (termDepth t))) ihs
      have ht : TBand A hz n hn (6 ^ m) _ _ :=
        TBand_mono A hz n hn (pow_six_mono (Nat.le_max_right (termDepth s) (termDepth t))) iht
      have hpow : 1 ≤ 6 ^ m := pow_six_pos m
      have h1 := band_join A (Nat.le_refl 1) hpow hs.1 ht.1
      have h2 := band_meet A hs.2 ht.2
      rw [← gneg_join] at h2
      have hstep := mul_pow_six_step 1 m
      simp only [Nat.one_mul, Nat.mul_one] at hstep
      change TBand A hz n hn (6 ^ (m + 1)) _ _
      exact ⟨Band_mono A (by omega) h1, Band_mono A (by omega) h2⟩
  | mul s t ihs iht =>
      let m := max (termDepth s) (termDepth t)
      have hs : TBand A hz n hn (6 ^ m) _ _ :=
        TBand_mono A hz n hn (pow_six_mono (Nat.le_max_left (termDepth s) (termDepth t))) ihs
      have ht : TBand A hz n hn (6 ^ m) _ _ :=
        TBand_mono A hz n hn (pow_six_mono (Nat.le_max_right (termDepth s) (termDepth t))) iht
      have hpow : 1 ≤ 6 ^ m := pow_six_pos m
      have h1 := band_mul A (Nat.le_refl 1) hpow hs.1 ht.1
      have h2a := band_imp A (Nat.le_refl 1) hpow hs.1 ht.2
      have h2b := band_imp A (Nat.le_refl 1) hpow ht.1 hs.2
      have h2 := band_meet A h2a h2b
      have heq1 : A.imp (s.eval A env) (gneg A (t.eval A env)) =
          gneg A (A.mul (s.eval A env) (t.eval A env)) := by
        rw [imp_eq_gneg_mul_gneg, gneg_gneg]
      have heq2 : A.imp (t.eval A env) (gneg A (s.eval A env)) =
          gneg A (A.mul (s.eval A env) (t.eval A env)) := by
        rw [imp_eq_gneg_mul_gneg, gneg_gneg, A.mul_comm]
      rw [heq1, heq2, meet_self] at h2
      have hstep := mul_pow_six_step 1 m
      simp only [Nat.one_mul, Nat.mul_one] at hstep
      change TBand A hz n hn (6 ^ (m + 1)) _ _
      exact ⟨Band_mono A (by omega) h1, Band_mono A (by omega) h2⟩
  | imp s t ihs iht =>
      let m := max (termDepth s) (termDepth t)
      have hs : TBand A hz n hn (6 ^ m) _ _ :=
        TBand_mono A hz n hn (pow_six_mono (Nat.le_max_left (termDepth s) (termDepth t))) ihs
      have ht : TBand A hz n hn (6 ^ m) _ _ :=
        TBand_mono A hz n hn (pow_six_mono (Nat.le_max_right (termDepth s) (termDepth t))) iht
      have hpow : 1 ≤ 6 ^ m := pow_six_pos m
      have h1a := band_imp A (Nat.le_refl 1) hpow hs.1 ht.1
      have h1b := band_imp A (Nat.le_refl 1) hpow ht.2 hs.2
      have h1 := band_meet A h1a h1b
      rw [gneg_imp_gneg, meet_self] at h1
      have h2 := band_mul A (Nat.le_refl 1) hpow hs.1 ht.2
      have heq2 : A.mul (s.eval A env) (gneg A (t.eval A env)) =
          gneg A (A.imp (s.eval A env) (t.eval A env)) := by
        rw [imp_eq_gneg_mul_gneg, gneg_gneg]
      rw [heq2] at h2
      have hstep := mul_pow_six_step 1 m
      simp only [Nat.one_mul, Nat.mul_one] at hstep
      change TBand A hz n hn (6 ^ (m + 1)) _ _
      exact ⟨Band_mono A (by omega) h1, Band_mono A (by omega) h2⟩

theorem integral_case_sep {α : Type} (A : GirardAlgebra α) (hz : A.zero = A.bot)
    (hnt : A.bot ≠ A.top) (e₀ : Term × Term) (hfail : ¬ Satisfies A e₀) :
    ∃ (β : Type) (B : GirardAlgebra β) (e₁ : Term × Term),
      ¬ Satisfies B e₀ ∧ Satisfies B e₁ ∧ ¬ Satisfies A e₁ := by
  let d := max (termDepth e₀.1) (termDepth e₀.2)
  let n := 6 ^ d
  have hn : 1 ≤ n := pow_six_pos d
  let L := Cn A 1 (2 * n)
  have hLz : L.zero = L.bot := cn_integral_zero_eq_bot A hz (2 * n)
  have hLo : L.one = L.top := cn_integral_one_eq_top A hz (2 * n)
  let r := rElem A hz n hn
  let T := twistAlg L hLz hLo r
  let e₁ : Term × Term := (termPow (termNeg (Term.mul Term.zero Term.top)) (2 * n + 1), Term.bot)
  refine ⟨TwistCarrier L r, T, e₁, ?_, ?_, ?_⟩
  · intro hsat
    apply hfail
    intro env
    have h1 := eval_in_TBand A hz n hn env e₀.1
    have h2 := eval_in_TBand A hz n hn env e₀.2
    have h1' := TBand_mono A hz n hn (pow_six_mono (Nat.le_max_left (termDepth e₀.1) (termDepth e₀.2))) h1
    have h2' := TBand_mono A hz n hn (pow_six_mono (Nat.le_max_right (termDepth e₀.1) (termDepth e₀.2))) h2
    have heq := congrArg (fun x => x.val.1) (hsat (fun v => twistPrincipal A hz n hn (env v)))
    exact band_sep A hn (Nat.le_refl (2 * n)) h1'.1 h2'.1 heq
  · intro env
    rw [eval_termPow]
    simp only [Term.eval, termNeg]
    let u : Fact (monoidMA A) (pole A 1 (2 * n)) := gneg L r
    have hur : L.le (L.mul u r) r := by
      rw [L.mul_comm]
      exact L.le_trans _ _ _ (imp_mul_le L r L.zero) (by rw [hLz]; exact L.bot_le r)
    have hru : L.le (L.mul r u) r := by
      rw [L.mul_comm]; exact hur
    have h0top : T.mul T.zero T.top = ⟨(r, u), hru⟩ := by
      apply TwistCarrier.ext L
      · exact L.mul_one r
      · change L.meet (L.imp r L.zero) (L.imp L.one L.one) = L.imp r L.zero
        rw [one_imp, hLo]
        exact meet_eq_left L (L.le_top _)
    have hneg0top : T.imp (T.mul T.zero T.top) T.zero = ⟨(u, r), hur⟩ := by
      rw [h0top]
      apply TwistCarrier.ext L
      · change L.meet (L.imp r r) (L.imp L.one u) = u
        rw [one_imp]
        have hrr : L.le L.one (L.imp r r) := (one_le_imp_iff L r r).mpr (L.le_refl r)
        have htop : L.imp r r = L.top := L.le_antisymm _ _ (L.le_top _) (hLo ▸ hrr)
        rw [htop]
        exact meet_eq_right L (L.le_top _)
      · exact L.mul_one r
    rw [hneg0top]
    have hpow := twist_pow_eq L hLz hLo r u hur (2 * n)
    have hnot1u : ¬ L.le L.one u := by
      intro h1
      rw [phase_one_le_iff] at h1
      have h1' : perp (monoidMA A) (pole A 1 (2 * n)) r.val (oneMA A) :=
        (phase_gneg_val (monoidMA A) (pole A 1 (2 * n)) r (oneMA A)).mp h1
      have htest := h1' (mkMA A A.top (2 * n) (by omega)) (Or.inr (Nat.le_refl _))
      have hlt : ¬ (2 * n + 1 ≤ 2 * n + 0) := by omega
      rcases htest with hbot | ⟨h2, _⟩ | hbig
      · change A.mul A.top A.one = A.bot at hbot
        rw [A.mul_one] at hbot
        exact hnt hbot.symm
      · change A.le (A.mul A.top A.one) A.zero at h2
        rw [A.mul_one, hz] at h2
        exact hnt (A.le_antisymm _ _ h2 (A.bot_le _)).symm
      · change 2 * n + 1 ≤ 2 * n + 0 at hbig
        exact absurd hbig hlt
    apply TwistCarrier.ext L
    · rw [congrArg Prod.fst hpow]
      change mulPow L u (2 * n + 1) = L.zero
      rw [hLz]
      exact cn_not_one_le_pow_bot A hnot1u
    · rw [congrArg Prod.snd hpow]
      change L.imp (mulPow L u (2 * n)) r = L.one
      apply L.le_antisymm _ _ (hLo ▸ L.le_top _)
      rw [one_le_imp_iff]
      have hu1 : ∀ p : MA A, u.val p → 1 ≤ p.val.2 := cn_mem_ge_one_of_not_one_le A hnot1u
      intro p hp
      have hlev := cn_pow_le_level A hu1 (2 * n) p hp
      exact closure_le_of_subset (monoidMA A) (pole A 1 (2 * n)) r.property
        (fun q hq => Or.inr hq) p hlev
  · intro hsat
    have h := hsat (fun _ => A.bot)
    dsimp only [e₁] at h
    rw [eval_termPow] at h
    simp only [Term.eval, termNeg] at h
    have h0 : A.mul A.zero A.top = A.bot := by rw [hz, bot_mul]
    rw [h0] at h
    change mulPow A (gneg A A.bot) (2 * n + 1) = A.bot at h
    rw [gneg_bot, mulPow_top] at h
    exact hnt h.symm

end TwistIntegral

section MainTheorem

theorem exists_nilpotent_step {α : Type} (A : GirardAlgebra α) (v : α) :
    ∀ m, 1 ≤ m → mulPow A v 1 ≠ A.bot → mulPow A v m = A.bot →
      ∃ k, 1 ≤ k ∧ mulPow A v k ≠ A.bot ∧ mulPow A v (k + 1) = A.bot := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
      intro _ h1 hm1
      by_cases hm : m = 0
      · subst hm; exact absurd hm1 h1
      · by_cases hvm : mulPow A v m = A.bot
        · exact ih (by omega) h1 hvm
        · exact ⟨m, by omega, hvm, hm1⟩

theorem exists_separating_algebra {α : Type} (A : GirardAlgebra α) (e₀ : Term × Term)
    (hfail : ¬ Satisfies A e₀) :
    ∃ (β : Type) (B : GirardAlgebra β) (e₁ : Term × Term),
      ¬ Satisfies B e₀ ∧ Satisfies B e₁ ∧ ¬ Satisfies A e₁ := by
  have hnt : A.bot ≠ A.top := by
    intro h
    apply hfail
    intro env
    have hall : ∀ x : α, x = A.bot := fun x =>
      A.le_antisymm _ _ (h ▸ A.le_top x) (A.bot_le x)
    rw [hall (e₀.1.eval A env), hall (e₀.2.eval A env)]
  by_cases hz : A.zero = A.bot
  · exact integral_case_sep A hz hnt e₀ hfail
  · let d := max (termDepth e₀.1) (termDepth e₀.2)
    let n₀ := 2 * (1 * 6 ^ d)
    have hn₀ : 2 ≤ n₀ := by
      have : 1 ≤ 6 ^ d := pow_six_pos d
      omega
    let eH : Term × Term := (termPow (Term.meet Term.zero Term.one) (n₀ + 1), Term.bot)
    let eG : Term × Term :=
      (termPow (Term.meet (Term.mul (Term.var 0) Term.top) Term.one) (n₀ + 1),
       termPow (Term.meet (Term.var 0) Term.one) (n₀ + 1))
    by_cases hH : Satisfies A eH
    · by_cases hG : Satisfies A eG
      · let vA : α := A.imp A.top A.one
        have hvA_le : A.le vA A.one := by
          have h1 := mul_le_mul_left A vA (A.le_top A.one)
          rw [A.mul_one] at h1
          exact A.le_trans _ _ _ h1 (mul_imp_le A A.top A.one)
        have hvA_ne_bot : vA ≠ A.bot := by
          intro hvb
          have huA : A.mul A.zero A.top = A.top := by
            have h1 : gneg A (A.mul A.zero A.top) = vA := by
              rw [gneg, A.mul_comm, imp_curry]
              change A.imp A.top (gneg A A.zero) = A.imp A.top A.one
              rw [gneg_zero]
            have h2 := congrArg (gneg A) h1
            rw [gneg_gneg, hvb, gneg_bot] at h2
            exact h2
          have hG0 := hG (fun _ => A.zero)
          have hH0 := hH (fun _ => A.zero)
          rw [eval_termPow, eval_termPow] at hG0
          rw [eval_termPow] at hH0
          simp only [Term.eval] at hG0 hH0
          rw [huA, meet_eq_right A (A.le_top A.one), mulPow_one, hH0] at hG0
          exact one_ne_bot A hnt hG0
        let eV : Term × Term :=
          (termPow (Term.meet (Term.imp Term.top Term.one) Term.one) (n₀ + 1), Term.bot)
        by_cases hV : Satisfies A eV
        · have hvpow_bot : mulPow A vA (n₀ + 1) = A.bot := by
            have hV0 := hV (fun _ => A.bot)
            rw [eval_termPow] at hV0
            simp only [Term.eval] at hV0
            change mulPow A (A.meet vA A.one) (n₀ + 1) = A.bot at hV0
            rwa [meet_eq_left A hvA_le] at hV0
          have hv1 : mulPow A vA 1 ≠ A.bot := by
            simpa [mulPow, one_mul] using hvA_ne_bot
          obtain ⟨k, hk1, hvk_ne, hvk1_bot⟩ :=
            exists_nilpotent_step A vA (n₀ + 1) (by omega) hv1 hvpow_bot
          let L := k + 1
          let n := 2 * (L * 6 ^ d)
          have hn2L : 2 * L ≤ n := by
            have hp : 1 ≤ 6 ^ d := pow_six_pos d
            have h1 : L ≤ L * 6 ^ d := Nat.le_mul_of_pos_right L hp
            omega
          let eK : Term × Term :=
            (termPow
              (Term.meet
                (Term.imp (termPow (Term.imp Term.top Term.one) k) (Term.mul Term.zero Term.top))
                Term.one)
              (n + 1),
             Term.bot)
          refine ⟨Fact (monoidMA A) (pole A L n), Cn A L n, eK,
            not_satisfies_Cn A L n (by omega) e₀ (Nat.le_refl n) hfail,
            cn_satisfies_K A k n hk1 hn2L hvk_ne, ?_⟩
          intro hKsat
          have hK0 := hKsat (fun _ => A.bot)
          rw [eval_termPow] at hK0
          simp only [Term.eval, eval_termPow] at hK0
          have hle_u : A.le (mulPow A vA k) (A.mul A.zero A.top) := by
            have hneg_v : gneg A vA = A.mul A.zero A.top := by
              have h1 : gneg A (A.mul A.zero A.top) = vA := by
                rw [gneg, A.mul_comm, imp_curry]
                change A.imp A.top (gneg A A.zero) = A.imp A.top A.one
                rw [gneg_zero]
              have h2 := congrArg (gneg A) h1
              rw [gneg_gneg] at h2
              exact h2.symm
            rw [← hneg_v, gneg, ← A.residuation]
            change A.le (mulPow A vA (k + 1)) A.zero
            rw [hvk1_bot]
            exact A.bot_le _
          have h1le : A.le A.one (A.imp (mulPow A vA k) (A.mul A.zero A.top)) :=
            (one_le_imp_iff A _ _).mpr hle_u
          change mulPow A (A.meet (A.imp (mulPow A vA k) (A.mul A.zero A.top)) A.one) (n + 1) = A.bot at hK0
          rw [meet_eq_right A h1le, mulPow_one] at hK0
          exact one_ne_bot A hnt hK0
        · exact ⟨Fact (monoidMA A) (pole A 1 n₀), Cn A 1 n₀, eV,
            not_satisfies_Cn A 1 n₀ (Nat.le_refl 1) e₀ (Nat.le_refl n₀) hfail,
            cn_satisfies_v_pow A n₀ hn₀ hz, hV⟩
      · exact ⟨Fact (monoidMA A) (pole A 1 n₀), Cn A 1 n₀, eG,
          not_satisfies_Cn A 1 n₀ (Nat.le_refl 1) e₀ (Nat.le_refl n₀) hfail,
          cn_satisfies_G A 1 n₀ (by omega) hnt, hG⟩
    · exact ⟨Fact (monoidMA A) (pole A 1 n₀), Cn A 1 n₀, eH,
        not_satisfies_Cn A 1 n₀ (Nat.le_refl 1) e₀ (Nat.le_refl n₀) hfail,
        cn_satisfies_H A 1 n₀ (Nat.le_refl 1) hnt, hH⟩

end MainTheorem

end GirardAlgebraNoSplittingProof

theorem BR.solution : Boundless.Problems.Curated.GirardAlgebraNoSplitting.Goal := by
  intro ⟨V, W, hnotle, hsplit⟩
  have hex : ∃ (α : Type) (A : Boundless.Problems.Curated.GirardAlgebraNoSplitting.GirardAlgebra α)
      (e₀ : Boundless.Problems.Curated.GirardAlgebraNoSplitting.Term ×
            Boundless.Problems.Curated.GirardAlgebraNoSplitting.Term),
      (∀ e, W e → Boundless.Problems.Curated.GirardAlgebraNoSplitting.Satisfies A e) ∧
      V e₀ ∧ ¬ Boundless.Problems.Curated.GirardAlgebraNoSplitting.Satisfies A e₀ := by
    apply Classical.byContradiction
    intro h
    apply hnotle
    intro α A hW e₀ hV
    apply Classical.byContradiction
    intro hfail
    exact h ⟨α, A, e₀, hW, hV, hfail⟩
  obtain ⟨α, A, e₀, hAW, hVe₀, hAfail⟩ := hex
  obtain ⟨β, B, e₁, hBfail, hBe₁, hAfail₁⟩ :=
    GirardAlgebraNoSplittingProof.exists_separating_algebra A e₀ hAfail
  let U : Boundless.Problems.Curated.GirardAlgebraNoSplitting.Subvariety :=
    fun e => Boundless.Problems.Curated.GirardAlgebraNoSplitting.Satisfies B e
  cases hsplit U with
  | inl hUV => exact hBfail (hUV β B (fun _ h => h) e₀ hVe₀)
  | inr hWU => exact hAfail₁ (hWU α A hAW e₁ hBe₁)
