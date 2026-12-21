/-
Boundless Curated (literature; Curated Formal Open Problems (Drive), B135fm-ID466): is Klein's
condition (KC) equivalent to strong subadditivity (SSA) for the 1-dimensional PMI rays (extreme
rays) of the subadditivity cone?

Source: Temple He, Veronika E. Hubeny, Massimiliano Rota, "On the relation between the
subadditivity cone and the quantum entropy cone", arXiv:2211.11858 (JHEP 08 (2023) 018),
Conjecture 1 and §2.2–§2.3, §5.

Conjecture (verbatim, abstract): "For the special case of 1-dimensional PMIs, we conjecture that KC
and SSA are in fact equivalent." Formal form (verbatim, §4): "Conjecture 1. For any N, all
KC-compatible extreme rays of the SAC_N satisfy SSA."

SETUP (faithful to §2). An N-party quantum system is purified by an ancillary party 0 (the
"purifier"), giving N+1 parties `Fin (N+1)`. An entropy vector assigns to each subset
`I ⊆ {0,…,N}` a real number `S I`. The purification symmetry (eq. 2.6) together with the pure
global state make the entropy vector satisfy `S ∅ = 0` and `S I = S Iᶜ` (`IsPure`). The mutual
information of two disjoint subsystems is `MI S I K = S I + S K − S (I ∪ K)` (eq. 2.10). The
subadditivity cone SAC_N (Def. 2) is the set of pure entropy vectors with `MI ≥ 0` for every pair
of disjoint nonempty subsystems (subadditivity, eq. 2.8; with the purifier built in this already
contains the Araki–Lieb instances). Strong subadditivity (eq. 2.9, which contains weak monotonicity
via the purifier) is `S (I∪K) + S (J∪K) ≥ S K + S (I∪J∪K)` for pairwise-disjoint `I, J, K`.

A pattern of marginal independence (PMI, Def. 3) is the linear span of a face of SAC_N; a
"1-dimensional PMI" (`dim P = 1`, the set `R` of §5) is the span of an EXTREME RAY of the cone (a
1-dimensional face). `ExtremeRayGen v` says the pure vector `v ≠ 0` lies in SAC_N and generates an
extreme ray: every way of writing `v = a + b` with `a, b ∈ SAC_N` forces `a` (hence `b`) to be a
nonnegative multiple of `v`.

For a 1-dimensional PMI `P = span v`, the vectors sent to `P` by the map `π` (eq. 2.25: the
lowest-dimensional PMI containing a vector) are exactly the relative-interior points `t·v` with
`t > 0` of the ray. Hence, since the SSA inequalities are homogeneous, `P` is SSA-COMPATIBLE
(Def. 5: `∃ S, π S = P ∧ S` satisfies all SSA) iff its generator `v` satisfies all instances of SSA
(`SatisfiesSSA v`). This is the modelling translation of Def. 5 to 1-dimensional PMIs used here; no
explicit face/`π` machinery is formalised. KC-COMPATIBILITY of `P` (Def. 6 / Lemma 2) is the
requirement that the set `E₀(v)` of mutual-information instances vanishing at `v` be a down-set: if
`MI v I K = 0` then `MI v I' K' = 0` for all nonempty `I' ⊆ I`, `K' ⊆ K` (`KCcompatible v`).

What `Goal` states: for every number of parties `N` and every extreme-ray generator `v` of SAC_N,
`v` is KC-compatible iff `v` satisfies all instances of SSA — i.e. KC ⟺ SSA on the 1-dimensional
PMI rays. The reverse implication (SSA ⟹ KC) is an elementary theorem (KC follows from monotonicity
of mutual information, eq. 2.30), so the open content of the equivalence is exactly Conjecture 1:
every KC-compatible extreme ray of SAC_N satisfies SSA.

Caveat: the authors verify the equivalence for N ≤ 5 and (partially) N = 6, and cite in-preparation
work on SSA-compatible extreme rays (now arXiv:2412.15364, N = 6). As of 2026 no proof for general
N has appeared; the conjecture is open.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

namespace Boundless.Problems.Curated.KleinConditionSSAOneDimPMI

/-- Mutual information of two (disjoint) subsystems: `I(I:K) = S_I + S_K − S_{I∪K}` (eq. 2.10). -/
def MI {n : ℕ} (S : Finset (Fin n) → ℝ) (I K : Finset (Fin n)) : ℝ :=
  S I + S K - S (I ∪ K)

/-- Purity from the purification symmetry (eq. 2.6): `S ∅ = 0` and `S_I = S_{Iᶜ}` for every `I`. -/
def IsPure {n : ℕ} (S : Finset (Fin n) → ℝ) : Prop :=
  S ∅ = 0 ∧ ∀ I : Finset (Fin n), S I = S Iᶜ

/-- Membership in the subadditivity cone SAC (Def. 2): a pure entropy vector whose mutual
information is nonnegative for every pair of disjoint nonempty subsystems (subadditivity, eq. 2.8;
the Araki–Lieb instances are included through the purifier). -/
def InSAC {n : ℕ} (S : Finset (Fin n) → ℝ) : Prop :=
  IsPure S ∧
    ∀ I K : Finset (Fin n), Disjoint I K → I.Nonempty → K.Nonempty → 0 ≤ MI S I K

/-- `v` generates an extreme ray (a 1-dimensional face) of SAC — equivalently, `span v` is a
1-dimensional PMI: `v` is a nonzero cone vector, and in any decomposition `v = a + b` into cone
vectors `a` is a nonnegative multiple of `v` (so `b = v − a` is too). -/
def ExtremeRayGen {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  InSAC v ∧ (∃ I : Finset (Fin n), v I ≠ 0) ∧
    ∀ a b : Finset (Fin n) → ℝ, InSAC a → InSAC b → (∀ I, v I = a I + b I) →
      ∃ s : ℝ, 0 ≤ s ∧ ∀ I, a I = s * v I

/-- `v` satisfies all instances of strong subadditivity (eq. 2.9; weak monotonicity is included via
the purifier): `S_{I∪K} + S_{J∪K} ≥ S_K + S_{I∪J∪K}` for pairwise-disjoint `I, J, K`. -/
def SatisfiesSSA {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  ∀ I J K : Finset (Fin n), Disjoint I J → Disjoint I K → Disjoint J K →
    v K + v (I ∪ J ∪ K) ≤ v (I ∪ K) + v (J ∪ K)

/-- Klein's condition for the 1-dimensional PMI spanned by `v` (Def. 6 / Lemma 2): the set `E₀(v)`
of vanishing mutual-information instances is a down-set — if `I(I:K) = 0` then `I(I':K') = 0` for
all nonempty `I' ⊆ I`, `K' ⊆ K`. -/
def KCcompatible {n : ℕ} (v : Finset (Fin n) → ℝ) : Prop :=
  ∀ I K I' K' : Finset (Fin n), Disjoint I K → I' ⊆ I → K' ⊆ K →
    I'.Nonempty → K'.Nonempty → MI v I K = 0 → MI v I' K' = 0

/-- **He–Hubeny–Rota, arXiv:2211.11858, Conjecture 1.** For every number of parties `N`, Klein's
condition and strong subadditivity are equivalent on the 1-dimensional PMI rays of the subadditivity
cone: every extreme-ray generator `v` of SAC_N (with `N+1` parties, the purifier included) is
KC-compatible iff it satisfies all instances of SSA. The nontrivial direction (KC ⟹ SSA) is
Conjecture 1. -/
def Goal : Prop :=
  ∀ N : ℕ, ∀ v : Finset (Fin (N + 1)) → ℝ,
    ExtremeRayGen v → (KCcompatible v ↔ SatisfiesSSA v)

end Boundless.Problems.Curated.KleinConditionSSAOneDimPMI
