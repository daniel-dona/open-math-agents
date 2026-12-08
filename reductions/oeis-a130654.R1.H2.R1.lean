import OMAReductions.R_oeis_a130654_R1
import Mathlib

/-!
# Reduction oeis-a130654.R1.H2.R1: the diagonal valuation bound, split by the size of 2m

The step `H2` of `reductions/oeis-a130654.R1.lean` is the remaining Adamchuk valuation
inequality on the diagonal irregular branch: for a prime `p ≥ 5` and `m > 0`, with
`l = 2m mod (p - 1)` positive and `B_{pl}/(pl)` of p-adic valuation at least `2`, the
valuation of `B_{2pm}` plus that of `4^{pm} - 1` is at most the p-adic valuation of
`(2pm)!`.

The step splits at the concrete comparison `2m < p - 1`, which is exactly where the
reduction `l = 2m mod (p - 1)` changes behaviour:

* `H1` is the inequality in the case `2m < p - 1`, where `l = 2m` and the Bernoulli index
  `p * l` is the minimal one on the branch. It is strictly weaker than the step: it ignores
  every pair with `2m ≥ p - 1`.
* `H2` is the inequality in the case `p - 1 ≤ 2m`, where `l` is a genuine residue and the
  lifting-the-exponent bookkeeping differs. It is strictly weaker than the step: it ignores
  every pair with `2m < p - 1`.

Neither hypothesis is the step; each is the step on one side of a concrete comparison.
`main` assembles them by the case split at `2m < p - 1`.
-/

namespace OMA.R_oeis_a130654_R1_H2_R1

/-- The diagonal valuation inequality when `2m < p - 1`, so that `l = 2m`. -/
def H1 : Prop := ∀ p m : ℕ, p.Prime → 5≤p → 0 < m → 2*m < p-1 →
    let l := 2*m%(p-1)
    0<l → 2 ≤ padicValRat p (bernoulli (p*l) / ((p*l:ℕ):ℚ)) →
      padicValRat p (bernoulli (2*(p*m))) + padicValNat p (4^(p*m)-1) ≤
        padicValNat p (2*(p*m)).factorial

/-- The diagonal valuation inequality when `p - 1 ≤ 2m`, a genuine residue `l`. -/
def H2 : Prop := ∀ p m : ℕ, p.Prime → 5≤p → 0 < m → p-1 ≤ 2*m →
    let l := 2*m%(p-1)
    0<l → 2 ≤ padicValRat p (bernoulli (p*l) / ((p*l:ℕ):ℚ)) →
      padicValRat p (bernoulli (2*(p*m))) + padicValNat p (4^(p*m)-1) ≤
        padicValNat p (2*(p*m)).factorial

theorem main : H1 → H2 → OMA.R_oeis_a130654_R1.H2 := by
  intro h1 h2 p m hp hpm hm
  by_cases c : 2*m < p-1
  · exact h1 p m hp hpm hm c
  · have hc' : p - 1 ≤ 2*m := by omega
    exact h2 p m hp hpm hm hc'

end OMA.R_oeis_a130654_R1_H2_R1