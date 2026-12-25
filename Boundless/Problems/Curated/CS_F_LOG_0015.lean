/-!
# Open Problem CS-F-LOG-0015: The Madlener-Otto Conjecture

## Problem Statement
A group is **plain** if it is isomorphic to the free product of finitely many finite
groups and finitely many copies of `ℤ`. Every plain group has a finite, complete
(confluent and terminating), length-reducing string-rewriting presentation.

The Madlener-Otto conjecture (1987; highlighted as Open Problem 41 in Kfoury,
arXiv:2608.19397, and studied in Elder and Piggott, arXiv:2106.03445) asks the converse:
if a group `G` can be presented by a finite confluent length-reducing string-rewriting
system (every rule `ℓ → r` satisfies `|r| < |ℓ|`, which automatically guarantees
termination), must `G` be plain?

## References
- Klaus Madlener and Friedrich Otto,
  *Groups presented by certain classes of finite length-reducing string-rewriting systems*,
  RTA 1987, LNCS 256 (1987), 133-144.
- Murray Elder and Adam Piggott,
  *On groups presented by inverse-closed finite convergent length-reducing rewriting systems*,
  arXiv:2106.03445 (2021).
- Assaf Kfoury,
  *String Rewriting Systems: Brief Introduction and Sample of Open Problems*,
  arXiv:2608.19397 (2026), Open Problem 41.
-/

namespace Boundless.Curated.CS_F_LOG_0015

/-! ### Finite String-Rewriting Systems and Thue Congruence -/

/-- A finite string-rewriting system over a finite alphabet `Fin alphabetSize`. -/
structure FiniteSRS where
  alphabetSize : Nat
  rules : List (List (Fin alphabetSize) × List (Fin alphabetSize))

/-- Every rule `ℓ → r` strictly reduces word length (`|r| < |ℓ|`), which also ensures
termination (Noetherianity). -/
def isLengthReducing (S : FiniteSRS) : Prop :=
  ∀ rule ∈ S.rules, rule.2.length < rule.1.length

/-- One-step rewriting `u →_S v`. -/
def RewriteStep (S : FiniteSRS) (u v : List (Fin S.alphabetSize)) : Prop :=
  ∃ (p s l r : List (Fin S.alphabetSize)),
    (l, r) ∈ S.rules ∧ u = p ++ l ++ s ∧ v = p ++ r ++ s

/-- Reflexive-transitive closure `u →*_S v` of `RewriteStep S`. -/
inductive RewriteStar (S : FiniteSRS) :
    List (Fin S.alphabetSize) → List (Fin S.alphabetSize) → Prop where
  | refl (u : List (Fin S.alphabetSize)) : RewriteStar S u u
  | tail {u v w : List (Fin S.alphabetSize)} :
      RewriteStar S u v → RewriteStep S v w → RewriteStar S u w

/-- Confluence of `S`: any two reductions from `u` can be joined. -/
def isConfluent (S : FiniteSRS) : Prop :=
  ∀ u v₁ v₂ : List (Fin S.alphabetSize),
    RewriteStar S u v₁ → RewriteStar S u v₂ →
    ∃ w : List (Fin S.alphabetSize), RewriteStar S v₁ w ∧ RewriteStar S v₂ w

/-- Symmetric-reflexive-transitive closure (Thue congruence `↔*_S`). -/
inductive ThueCong (S : FiniteSRS) :
    List (Fin S.alphabetSize) → List (Fin S.alphabetSize) → Prop where
  | refl (u : List (Fin S.alphabetSize)) : ThueCong S u u
  | step {u v : List (Fin S.alphabetSize)} : RewriteStep S u v → ThueCong S u v
  | symm {u v : List (Fin S.alphabetSize)} : ThueCong S u v → ThueCong S v u
  | trans {u v w : List (Fin S.alphabetSize)} :
      ThueCong S u v → ThueCong S v w → ThueCong S u w

/-- The monoid presented by `S` is a group: every word has a two-sided inverse modulo
`ThueCong S`. -/
def presentsGroup (S : FiniteSRS) : Prop :=
  ∀ u : List (Fin S.alphabetSize), ∃ v : List (Fin S.alphabetSize),
    ThueCong S (u ++ v) [] ∧ ThueCong S (v ++ u) []

/-! ### Plain Groups: Free Products of Finitely Many Finite Groups and Copies of `ℤ` -/

/-- A finite group on carrier `Fin card` (`1 ≤ card`). -/
structure FinGroupFactor where
  card : Nat
  hCard : 1 ≤ card
  one : Fin card
  mul : Fin card → Fin card → Fin card
  inv : Fin card → Fin card
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Generators of the free product `(*_{i} factors[i]) * F_r`, where `F_r` is the free
group of rank `r` (a free product of `r` copies of `ℤ`). -/
inductive PlainLetter (factors : List FinGroupFactor) (r : Nat) : Type where
  | finElem (i : Fin factors.length) (x : Fin (factors[i]).card) : PlainLetter factors r
  | zGen (j : Fin r) (pos : Bool) : PlainLetter factors r

/-- Exact free-product congruence on words over `PlainLetter factors r`:
identities in each finite factor `factors[i]` reduce to `[]`, adjacent elements from the
same finite factor multiply inside `factors[i]`, and inverse generators of each `ℤ`
factor cancel. -/
inductive PlainCong (factors : List FinGroupFactor) (r : Nat) :
    List (PlainLetter factors r) → List (PlainLetter factors r) → Prop where
  | refl (w : List (PlainLetter factors r)) : PlainCong factors r w w
  | symm {u v} : PlainCong factors r u v → PlainCong factors r v u
  | trans {u v w} :
      PlainCong factors r u v → PlainCong factors r v w → PlainCong factors r u w
  | ctx (p s : List (PlainLetter factors r)) {u v} :
      PlainCong factors r u v → PlainCong factors r (p ++ u ++ s) (p ++ v ++ s)
  | finOne (i : Fin factors.length) :
      PlainCong factors r [.finElem i (factors[i]).one] []
  | finMul (i : Fin factors.length) (x y : Fin (factors[i]).card) :
      PlainCong factors r
        [.finElem i x, .finElem i y]
        [.finElem i ((factors[i]).mul x y)]
  | zCancelPos (j : Fin r) :
      PlainCong factors r [.zGen j true, .zGen j false] []
  | zCancelNeg (j : Fin r) :
      PlainCong factors r [.zGen j false, .zGen j true] []

/-- The group presented by `S` is isomorphic to the plain group
`(*_{i} factors[i]) * F_r`. -/
def isIsoToPlain (S : FiniteSRS) (factors : List FinGroupFactor) (r : Nat) : Prop :=
  ∃ (f : List (Fin S.alphabetSize) → List (PlainLetter factors r))
    (g : List (PlainLetter factors r) → List (Fin S.alphabetSize)),
    (∀ u v, ThueCong S u v → PlainCong factors r (f u) (f v)) ∧
    PlainCong factors r (f []) [] ∧
    (∀ u v, PlainCong factors r (f (u ++ v)) (f u ++ f v)) ∧
    (∀ u v, PlainCong factors r u v → ThueCong S (g u) (g v)) ∧
    ThueCong S (g []) [] ∧
    (∀ u v, ThueCong S (g (u ++ v)) (g u ++ g v)) ∧
    (∀ u, ThueCong S (g (f u)) u) ∧
    (∀ w, PlainCong factors r (f (g w)) w)

/-- The group presented by `S` is plain. -/
def isPlainGroup (S : FiniteSRS) : Prop :=
  ∃ (factors : List FinGroupFactor) (r : Nat), isIsoToPlain S factors r

/-! ### Open Problem Statement -/

/-- **The Madlener-Otto Conjecture**:
Every group presented by a finite, confluent, length-reducing (hence complete)
string-rewriting system is a plain group (a free product of finitely many finite groups
and finitely many copies of `ℤ`). -/
def OpenProblem : Prop :=
  ∀ S : FiniteSRS, isLengthReducing S → isConfluent S → presentsGroup S → isPlainGroup S

end Boundless.Curated.CS_F_LOG_0015
