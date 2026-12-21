# CS-H-CI-0099 — What can a response panel identify?

AI-assisted / unverified partial progress. Bin Huang (@benny108), with OpenAI Codex. No empirical claims.

## Obstruction

On a finite prompt domain, compare an online graph evaluator with a table storing its answers for every prompt. They agree on the first query and, by induction on the transcript, on every adaptive query. Storing conditional response distributions gives the stochastic analogue. The fraction of queries computed by online graph traversal can be one or zero with identical observations. Thus unrestricted black-box answers cannot uniquely identify a decomposition that distinguishes online computation from memorization. This does not preclude identification under architectural restrictions.

## A narrower estimand

Ask whether Z is a common cause of X and Y. Cross three binary cues: a background card suggesting answer k, a stipulated graph giving answer r (Z→X and Z→Y versus X→Z and Z→Y), and names eliciting default answer p in independent no-card/no-graph pilots. Instruct subjects to follow the graph. Counterbalance wording and answer position. If the pilot fails, interpret p only as a name manipulation. These are proxies, not measurements of internal mechanisms.

For a random base item with fixed deterministic decoding, write Y(s) for its binary response at s=(k,r,p). For a prespecified pattern f define θ(f)=Pr[for every s, Y(s)=f(s)]. The three projections k,r,p are disjoint response types. Keep the remainder unclassified. Under uniform conditions their contributions to accuracy are θ(k)/2, θ(r), θ(p)/2 respectively, plus the residual group's unconditional mass of correct answers. This follows by counting agreements with r in each pattern.

## Sharp marginal bounds

Given only q(s)=Pr[Y(s)=f(s)], the exact range of θ(f) is

    [max(0, sum_s q(s) - 7), min_s q(s)].

This applies the classical Fréchet intersection bounds (M. Fréchet, “Sur les tableaux de corrélation dont les marges sont données”, 1951). Containment and the union bound give necessity. On the uniform unit interval use nested match intervals of lengths q(s) for the upper endpoint. For the lower endpoint lay consecutive failure intervals of lengths 1-q(s) starting at zero and project modulo one. Their union has measure min(1,sum_s(1-q(s))). Return f(s) on matches and its complement otherwise. Mixing the constructions fills the interval. Endpoints are sharp separately, not necessarily jointly.

For n equally weighted items, suppose every old intersection count between l and u is attainable. Adding a match set of size a permits exactly max(0,l+a-n) through min(u,a). For target x choose old count t=max(l,x), then select x old matches and a-x other items. The four cell counts below certify feasibility. Start with l=u=n and iterate eight times.

Thus eight 90% graph accuracies permit 20% to 90% strict graph followers. Retaining paired eight-bit vectors identifies the behavioral shares directly by counting 00001111, 00110011 and 01010101 in lexicographic order. Stochastic decoding requires a specified coupling. Sampling uncertainty is separate.

Related empirical setting: [Kıcıman et al.](https://arxiv.org/abs/2305.00050). The companion CS-H-CI-0098 note concerns scoring and workflow effects.

## Reproducible arithmetic checks

The following standalone Lean snippet checks only integer lemmas for both notes. It does not define or solve a curated target. In exclusive, a through h count positive responses in lexicographic order.

```lean
import Std
namespace Identification
-- Counts in synchronized finite panels. Moving a successes into the
-- overlap with b successes in a panel of n fixes all four cells.
theorem feasible (n a b x : Int) :
    (0 ≤ x ∧ 0 ≤ a-x ∧ 0 ≤ b-x ∧ 0 ≤ n-a-b+x) ↔
    (max 0 (a+b-n) ≤ x ∧ x ≤ min a b) := by omega

-- An intersection of t old matches and a new set of size a.
-- Every target in the updated interval has an old witness.
theorem extendRange (n l u a x : Int) (h : 0 ≤ l ∧ l ≤ u ∧ u ≤ n)
    (ha : 0 ≤ a ∧ a ≤ n) :
    (∃ t : Int, l ≤ t ∧ t ≤ u ∧ 0 ≤ x ∧ 0 ≤ t-x ∧
      0 ≤ a-x ∧ 0 ≤ n-t-a+x) ↔
    (max 0 (l+a-n) ≤ x ∧ x ≤ min u a) := by
  constructor
  · rintro ⟨t, ht⟩
    omega
  · intro hx
    exact ⟨max l x, by omega⟩

-- 8 conditions, order 000,001,010,011,100,101,110,111.
-- Lower endpoints for the K and R patterns cannot both be positive.
theorem exclusive (n a b c d e f g h : Int)
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : g ≤ n) (hh : h ≤ n) :
    (n-a)+(n-b)+(n-c)+(n-d)+e+f+g+h ≤ 7*n ∨
    (n-a)+(n-b)+c+d+(n-e)+(n-f)+g+h ≤ 7*n := by omega

-- Exact decomposition of a diagonal contrast in scoring, role, wording.
theorem diagonal (a b c d e f g h : Int) :
    h-a = (e-a)+(c-a)+(b-a)+(g-e-c+a)+(f-e-b+a)+(d-c-b+a)
          +(h-g-f-d+e+c+b-a) := by omega
end Identification

namespace Identification
-- On disputed binary labels, x predictions agree with the expert
-- and d-x agree with the proxy. Both scores share c other successes.
theorem scoring (c d x : Int) (hx : 0 ≤ x ∧ x ≤ d) :
    (c+x)-(c+(d-x)) = 2*x-d ∧
    -d ≤ (c+x)-(c+(d-x)) ∧ (c+x)-(c+(d-x)) ≤ d := by omega
end Identification
#print axioms Identification.feasible
#print axioms Identification.extendRange
#print axioms Identification.exclusive
#print axioms Identification.diagonal
#print axioms Identification.scoring
```
