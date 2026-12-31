import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible

/-!
# FM591: Abelianness of [N, G] When Minimal G-Invariant Character Degrees Are {1, p^a}

Source: María José Felipe, Iris Gilabert, and Lucia Sanus,
"On degrees of minimal invariant characters", arXiv:2606.14333v1 [math.GR] (12 Jun 2026),
Abstract and Conjecture B (reconfirmed open in the authors' survey
"Linking conjugacy classes and minimal invariant characters of normal subgroups",
arXiv:2606.20379v1, 18 Jun 2026).

Let `G` be a finite group and `N ⊴ G` a normal subgroup. The group `G` acts by
conjugation on the set `Irr(N)` of irreducible complex characters of `N`. For each
`θ ∈ Irr(N)`, the *minimal `G`-invariant character* associated to `θ` is the sum
`θ̂ = ∑_{i=1}^{t_θ} θ^{g_i}` over the `G`-orbit of `θ`, whose degree is
`θ̂(1) = |Orb_G(θ)| · θ(1) = [G : I_G(θ)] · θ(1)`. Let `Mcd_G(N) = { θ̂(1) | θ ∈ Irr(N) }`.

Felipe, Gilabert, and Sanus proved that if `Mcd_G(N) = {1, f}` for an integer `f > 1`,
then `N` is solvable (Theorem A), and either `f` is a prime power or `[N, G]` is abelian
(Theorem C); furthermore `[N, G]` is abelian when `f = p` is prime (Theorem D).
Whether `[N, G]` is abelian when `f = p^a` is a prime power (`a ≥ 2`) remains open
(and is equivalent to full Conjecture B).
-/

namespace DriveCurated.Batch197.FM591

/-- Conjugation action of `g : G` on class functions `θ : N → ℂ` for a normal subgroup `N ⊴ G`. -/
def conjChar {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal]
    (θ : N → ℂ) (g : G) : N → ℂ :=
  fun n => θ ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩

/-- The set `Mcd_G(N) = { |Orb_G(θ)| * θ(1) | θ ∈ Irr(N) }` of degrees of minimal
    `G`-invariant complex characters of a normal subgroup `N ⊴ G`. Every finite-dimensional
    irreducible complex representation of a finite group `N` is isomorphic to one on
    `Fin d → ℂ` with `d = θ(1)`, and `Representation.character` is isomorphism-invariant. -/
noncomputable def Mcd (G : Type*) [Group G] [Fintype G] (N : Subgroup G) [N.Normal] : Set Nat :=
  {m | ∃ (d : Nat) (ρ : Representation ℂ N (Fin d → ℂ)),
    ρ.IsIrreducible ∧
    m = Nat.card (Set.range (conjChar (N := N) ρ.character)) * d}

/-- **Open Problem FM591** (Felipe, Gilabert & Sanus `arXiv:2606.14333v1`, Conjecture B,
    remaining open prime-power case `f = p^a` with `a ≥ 2`):
    If `N ⊴ G` is a normal subgroup of a finite group `G` and `Mcd_G(N) = {1, p^a}`
    for a prime `p` and `a ≥ 2`, then the commutator subgroup `[N, G]` is abelian. -/
def MinimalInvariantCharDegCommutatorAbelian : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (N : Subgroup G) [N.Normal] (p a : Nat),
    Nat.Prime p → 2 ≤ a →
    Mcd G N = {1, p ^ a} →
    IsMulCommutative ↥⁅N, (⊤ : Subgroup G)⁆

/-- Sanity check: For any abelian group `G` and subgroup `N`, `[N, G]` is trivially abelian
    (in fact trivial). -/
theorem sanity_comm_group_commutator_abelian
    (G : Type) [CommGroup G] (N : Subgroup G) :
    IsMulCommutative ↥⁅N, (⊤ : Subgroup G)⁆ :=
  ⟨⟨fun x y => Subtype.ext (mul_comm x.1 y.1)⟩⟩

end DriveCurated.Batch197.FM591
