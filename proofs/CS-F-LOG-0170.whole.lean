import Boundless.Problems.Curated.DoesIntuitionisticModalLogicWithTheMasterMo

namespace IMCraigCounterexample

open Boundless.Problems.Curated.IMCraigInterpolation

/-- Intuitionistic negation `¬φ := φ → ⊥`. -/
def neg (φ : IMFormula) : IMFormula := .imp φ .bot

/-- Alternation formula forcing variable `x` to hold at even `R`-distances from the current world
    and its negation to hold at odd `R`-distances. -/
def alt (x : Nat) : IMFormula :=
  .conj (.var x)
    (.master (.conj
      (.imp (.var x) (.box (neg (.var x))))
      (.imp (neg (.var x)) (.box (.var x)))))

/-- Antecedent formula `φ(p, r)` using variables `0` (`p`) and `2` (`r`). -/
def phi : IMFormula :=
  .conj (alt 0) (.master (.imp (.var 0) (.var 2)))

/-- Consequent formula `ψ(q, r)` using variables `1` (`q`) and `2` (`r`). -/
def psi : IMFormula :=
  .imp (alt 1) (.master (.imp (.var 1) (.var 2)))

/-- Persistence of `imForces` along `M.le`. -/
lemma imForces_mono (M : IMModel) :
    ∀ {α : IMFormula} {u v : M.W}, M.le u v → imForces M u α → imForces M v α
  | .bot, _, _, _, h => h
  | .var p, _, _, hle, h => M.hPersist _ _ p hle h
  | .conj _ _, _, _, hle, ⟨h1, h2⟩ => ⟨imForces_mono M hle h1, imForces_mono M hle h2⟩
  | .disj _ _, _, _, hle, h => h.elim (Or.inl ∘ imForces_mono M hle) (Or.inr ∘ imForces_mono M hle)
  | .imp _ _, _, _, hle, h => fun w' hle' hα => h w' (M.hTrans _ _ _ hle hle') hα
  | .box _, _, _, hle, h => fun w' v' hle' hR => h w' v' (M.hTrans _ _ _ hle hle') hR
  | .master _, _, _, hle, h => fun w' v' hle' hR => h w' v' (M.hTrans _ _ _ hle hle') hR

/-- Lifting `M.hCompat` (`≤ ∘ R ⊆ R ∘ ≤`) to `Relation.ReflTransGen M.R`. -/
lemma compat_rtc (M : IMModel) {a b c : M.W}
    (hle : M.le a b) (hR : Relation.ReflTransGen M.R b c) :
    ∃ c', Relation.ReflTransGen M.R a c' ∧ M.le c' c := by
  induction hR using Relation.ReflTransGen.head_induction_on generalizing a with
  | refl =>
    exact ⟨a, .refl, hle⟩
  | @head x y hxy _ ih =>
    obtain ⟨y', hay', hy'y⟩ := M.hCompat a x y hle hxy
    obtain ⟨c', hy'c', hc'c⟩ := ih hy'y
    exact ⟨c', .head hay' hy'c', hc'c⟩

/-- Along any `R`-path starting at a world forcing `alt 0` and `alt 1`, the two variables stay
    in lockstep parity: either both hold, or both negations hold. -/
lemma parity_lockstep (M : IMModel) {w u : M.W}
    (h0 : imForces M w (alt 0)) (h1 : imForces M w (alt 1))
    (hR : Relation.ReflTransGen M.R w u) :
    (imForces M u (.var 0) ∧ imForces M u (.var 1)) ∨
      (imForces M u (neg (.var 0)) ∧ imForces M u (neg (.var 1))) := by
  induction hR with
  | refl =>
    exact Or.inl ⟨h0.1, h1.1⟩
  | @tail v v' hwv hvv' ih =>
    have hv0 := h0.2 w v (M.hRefl w) hwv
    have hv1 := h1.2 w v (M.hRefl w) hwv
    rcases ih with ⟨hp0, hp1⟩ | ⟨hn0, hn1⟩
    · refine Or.inr ⟨?_, ?_⟩
      · exact hv0.1 v (M.hRefl v) hp0 v v' (M.hRefl v) hvv'
      · exact hv1.1 v (M.hRefl v) hp1 v v' (M.hRefl v) hvv'
    · refine Or.inl ⟨?_, ?_⟩
      · exact hv0.2 v (M.hRefl v) hn0 v v' (M.hRefl v) hvv'
      · exact hv1.2 v (M.hRefl v) hn1 v v' (M.hRefl v) hvv'

/-- The implication `phi → psi` is IM-valid. -/
theorem phi_imp_psi_valid : IMValid (.imp phi psi) := by
  intro M w w₁ _ hφ w₂ hle₂ halt1 w₃ u hle₃ hR u' hleu hu1
  have hφ₂ : imForces M w₂ phi := imForces_mono M hle₂ hφ
  obtain ⟨u₀, hw₂u₀, hu₀u⟩ := compat_rtc M hle₃ hR
  have hu₀u' : M.le u₀ u' := M.hTrans u₀ u u' hu₀u hleu
  rcases parity_lockstep M hφ₂.1 halt1 hw₂u₀ with ⟨hu₀0, _⟩ | ⟨_, hu₀n1⟩
  · have himp := hφ₂.2 w₂ u₀ (M.hRefl w₂) hw₂u₀
    exact himp u' hu₀u' (M.hPersist u₀ u' 0 hu₀u' hu₀0)
  · exact False.elim (hu₀n1 u' hu₀u' hu1)

/-- Common variables of `phi` and `psi` contain only variable `2`. -/
lemma common_vars_eq : imVars phi ∩ imVars psi = {2} := by
  decide

/-- Classical backward-counting chain model `M₀` on `ℕ` with `m R n ↔ m = n + 1`, discrete
    intuitionistic order `le = Eq`, `val n 0 ↔ n % 2 = 1`, `val n 1 ↔ n % 2 = 0`, and
    `val n p ↔ n ≠ 0` for all `p ≥ 2`. -/
def chainModel : IMModel where
  W := ℕ
  le := Eq
  hRefl _ := rfl
  hTrans _ _ _ h1 h2 := h1.trans h2
  R m n := m = n + 1
  hCompat _ _ v₁ hle hR := ⟨v₁, hle ▸ hR, rfl⟩
  val n p :=
    match p with
    | 0 => n % 2 = 1
    | 1 => n % 2 = 0
    | _ + 2 => n ≠ 0
  hPersist _ _ _ hle h := hle ▸ h

lemma chainModel_rtc_iff (m n : ℕ) :
    Relation.ReflTransGen chainModel.R m n ↔ n ≤ m := by
  constructor
  · intro h
    induction h with
    | refl => exact Nat.le_refl _
    | @tail b c _ hbc ih =>
      change b = c + 1 at hbc
      change b ≤ m at ih
      omega
  · intro hle
    induction m with
    | zero =>
      have : n = 0 := by omega
      subst this
      exact .refl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact .refl
      · exact .head (show chainModel.R (k + 1) k from rfl) (ih (by omega))

/-- Modal depth bound for stabilization on `chainModel`. -/
def depth : IMFormula → ℕ
  | .bot => 0
  | .var _ => 1
  | .conj α β => max (depth α) (depth β)
  | .disj α β => max (depth α) (depth β)
  | .imp α β => max (depth α) (depth β)
  | .box α => depth α + 1
  | .master α => depth α

/-- Every formula whose variables all equal `2` has constant truth value on `chainModel` at all
    worlds `n ≥ depth θ`. -/
lemma chainModel_stabilizes :
    ∀ (θ : IMFormula), (∀ p ∈ imVars θ, p = 2) →
      ∀ n m : ℕ, depth θ ≤ n → depth θ ≤ m →
        (imForces chainModel n θ ↔ imForces chainModel m θ)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .var p, hvars, n, m, hn, hm => by
    have hp : p = 2 := hvars p (by simp [imVars])
    subst hp
    have hn0 : n ≠ 0 := by dsimp [depth] at hn; omega
    have hm0 : m ≠ 0 := by dsimp [depth] at hm; omega
    simp [imForces, chainModel, hn0, hm0]
  | .conj α β, hvars, n, m, hn, hm => by
    have hα := chainModel_stabilizes α (fun p hp => hvars p (by simp [imVars, hp])) n m
      (le_trans (Nat.le_max_left _ _) hn) (le_trans (Nat.le_max_left _ _) hm)
    have hβ := chainModel_stabilizes β (fun p hp => hvars p (by simp [imVars, hp])) n m
      (le_trans (Nat.le_max_right _ _) hn) (le_trans (Nat.le_max_right _ _) hm)
    exact and_congr hα hβ
  | .disj α β, hvars, n, m, hn, hm => by
    have hα := chainModel_stabilizes α (fun p hp => hvars p (by simp [imVars, hp])) n m
      (le_trans (Nat.le_max_left _ _) hn) (le_trans (Nat.le_max_left _ _) hm)
    have hβ := chainModel_stabilizes β (fun p hp => hvars p (by simp [imVars, hp])) n m
      (le_trans (Nat.le_max_right _ _) hn) (le_trans (Nat.le_max_right _ _) hm)
    exact or_congr hα hβ
  | .imp α β, hvars, n, m, hn, hm => by
    have hα := chainModel_stabilizes α (fun p hp => hvars p (by simp [imVars, hp])) n m
      (le_trans (Nat.le_max_left _ _) hn) (le_trans (Nat.le_max_left _ _) hm)
    have hβ := chainModel_stabilizes β (fun p hp => hvars p (by simp [imVars, hp])) n m
      (le_trans (Nat.le_max_right _ _) hn) (le_trans (Nat.le_max_right _ _) hm)
    constructor
    · intro h w' hle hma
      have hw : m = w' := hle
      subst hw
      exact hβ.mp (h n rfl (hα.mpr hma))
    · intro h w' hle hna
      have hw : n = w' := hle
      subst hw
      exact hβ.mpr (h m rfl (hα.mp hna))
  | .box α, hvars, n, m, hn, hm => by
    dsimp [depth] at hn hm
    have hα := chainModel_stabilizes α (fun p hp => hvars p (by simp [imVars, hp]))
      (n - 1) (m - 1) (by omega) (by omega)
    constructor
    · intro h (w' : ℕ) (v : ℕ) hle hR
      change m = w' at hle
      change w' = v + 1 at hR
      have hv : v = m - 1 := by omega
      subst hv
      exact hα.mp (h n (n - 1) rfl (by show n = n - 1 + 1; omega))
    · intro h (w' : ℕ) (v : ℕ) hle hR
      change n = w' at hle
      change w' = v + 1 at hR
      have hv : v = n - 1 := by omega
      subst hv
      exact hα.mpr (h m (m - 1) rfl (by show m = m - 1 + 1; omega))
  | .master α, hvars, n, m, hn, hm => by
    dsimp [depth] at hn hm
    have hα := chainModel_stabilizes α (fun p hp => hvars p (by simp [imVars, hp]))
    constructor
    · intro h (w' : ℕ) (v : ℕ) hle hR
      change m = w' at hle
      subst hle
      have hvm : v ≤ m := (chainModel_rtc_iff m v).mp hR
      by_cases hvd : v ≤ depth α
      · exact h n v rfl ((chainModel_rtc_iff n v).mpr (le_trans hvd hn))
      · have hdv : depth α ≤ v := by omega
        exact (hα (depth α) v (le_refl _) hdv).mp
          (h n (depth α) rfl ((chainModel_rtc_iff n (depth α)).mpr hn))
    · intro h (w' : ℕ) (v : ℕ) hle hR
      change n = w' at hle
      subst hle
      have hvn : v ≤ n := (chainModel_rtc_iff n v).mp hR
      by_cases hvd : v ≤ depth α
      · exact h m v rfl ((chainModel_rtc_iff m v).mpr (le_trans hvd hm))
      · have hdv : depth α ≤ v := by omega
        exact (hα (depth α) v (le_refl _) hdv).mp
          (h m (depth α) rfl ((chainModel_rtc_iff m (depth α)).mpr hm))

lemma chainModel_forces_phi_odd (k : ℕ) : imForces chainModel (2 * k + 1) phi := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show (2 * k + 1) % 2 = 1
    omega
  · intro (w' : ℕ) (v : ℕ) _ _
    refine ⟨?_, ?_⟩
    · intro (v' : ℕ) hle hv' (u' : ℕ) (u : ℕ) hle' hR (u'' : ℕ) hle'' hu0
      change v = v' at hle
      change v' = u' at hle'
      change u' = u + 1 at hR
      change u = u'' at hle''
      change v' % 2 = 1 at hv'
      change u'' % 2 = 1 at hu0
      omega
    · intro (v' : ℕ) hle hnv (u' : ℕ) (u : ℕ) hle' hR
      change v = v' at hle
      change v' = u' at hle'
      change u' = u + 1 at hR
      have hnot : v' % 2 ≠ 1 := fun h1 => hnv v' rfl h1
      show u % 2 = 1
      omega
  · intro (w' : ℕ) (v : ℕ) _ _ (v' : ℕ) hle hv0
    change v' % 2 = 1 at hv0
    show v' ≠ 0
    omega

lemma chainModel_not_forces_psi_even (k : ℕ) : ¬ imForces chainModel (2 * k + 2) psi := by
  intro hpsi
  have halt1 : imForces chainModel (2 * k + 2) (alt 1) := by
    refine ⟨?_, ?_⟩
    · show (2 * k + 2) % 2 = 0
      omega
    · intro (w' : ℕ) (v : ℕ) _ _
      refine ⟨?_, ?_⟩
      · intro (v' : ℕ) hle hv' (u' : ℕ) (u : ℕ) hle' hR (u'' : ℕ) hle'' hu1
        change v = v' at hle
        change v' = u' at hle'
        change u' = u + 1 at hR
        change u = u'' at hle''
        change v' % 2 = 0 at hv'
        change u'' % 2 = 0 at hu1
        omega
      · intro (v' : ℕ) hle hnv (u' : ℕ) (u : ℕ) hle' hR
        change v = v' at hle
        change v' = u' at hle'
        change u' = u + 1 at hR
        have hnot : v' % 2 ≠ 0 := fun h1 => hnv v' rfl h1
        show u % 2 = 0
        omega
  have hmaster := hpsi (2 * k + 2) rfl halt1
  have h0 := hmaster (2 * k + 2) (0 : ℕ) rfl ((chainModel_rtc_iff (2 * k + 2) 0).mpr (Nat.zero_le _))
  have h0ne : (0 : ℕ) ≠ 0 := h0 (0 : ℕ) rfl (by show (0 : ℕ) % 2 = 0; omega)
  exact h0ne rfl

/-- Refutation of Craig interpolation for IM (`¬ Goal`). -/
theorem refutation : ¬ Goal := by
  intro hGoal
  obtain ⟨θ, hvars, hφθ, hθψ⟩ := hGoal phi psi phi_imp_psi_valid
  have hvars2 : ∀ p ∈ imVars θ, p = 2 := by
    intro p hp
    have hmem : p ∈ imVars phi ∩ imVars psi := hvars hp
    rw [common_vars_eq] at hmem
    simpa using hmem
  let d := depth θ
  have hodd_phi : imForces chainModel (2 * d + 1) phi := chainModel_forces_phi_odd d
  have hodd_θ : imForces chainModel (2 * d + 1) θ :=
    hφθ chainModel (2 * d + 1) (2 * d + 1) rfl hodd_phi
  have heven_θ : imForces chainModel (2 * d + 2) θ :=
    (chainModel_stabilizes θ hvars2 (2 * d + 1) (2 * d + 2) (by omega) (by omega)).mp hodd_θ
  have heven_psi : imForces chainModel (2 * d + 2) psi :=
    hθψ chainModel (2 * d + 2) (2 * d + 2) rfl heven_θ
  exact chainModel_not_forces_psi_even d heven_psi

end IMCraigCounterexample

theorem BR.solution :
    ¬ (Boundless.Problems.Curated.IMCraigInterpolation.Goal) :=
  IMCraigCounterexample.refutation

theorem BR.disproof :
    ¬ (Boundless.Problems.Curated.IMCraigInterpolation.Goal) :=
  IMCraigCounterexample.refutation
