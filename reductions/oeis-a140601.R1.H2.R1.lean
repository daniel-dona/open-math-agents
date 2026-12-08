import OMAReductions.R_oeis_a140601_R1
import Mathlib

/-!
# Reduction oeis-a140601.R1.H2.R1: the bounded-window stabilisation, small and large limits

The step `H2` of `reductions/oeis-a140601.R1.lean` asks whether the smaller column `a` of a
successful finite test can be kept in a bounded window above each prescribed lower limit
`K`, at arbitrarily high precision `t`: there is a ceiling `A` so that every successful test
with lower limit `K` has a witness with `a ≤ A` and `m` below the explicit cutoff
`max (2A + (4A)^(2A)) (2^(2A+1) (2A+1)!)`.

The step splits the lower limits at the concrete value `2`:

* `H1` is the stabilisation for the small limits `K ≤ 2`, where the witness columns are
  tiny and the window can be read off the finitely many small tests. It is strictly weaker
  than the step: it ignores every limit `K > 2`.
* `H2` is the stabilisation for the limits `K > 2`, where the ceiling has to grow with `K`
  and the row-counting argument genuinely runs. It is strictly weaker than the step: it
  ignores the small limits.

Neither hypothesis is the step; each is the step on a disjoint set of limits `K`.
`main` assembles them by the case split at `K ≤ 2`.
-/

namespace OMA.R_oeis_a140601_R1_H2_R1

/-- The bounded-window stabilisation for the small limits `K ≤ 2`. -/
def H1 : Prop := ∀ K : ℕ, K ≤ 2 → ∃ A : ℕ, ∀ t : ℕ,
    (∃ a b m : ℕ, K < a ∧ a < b ∧ a+2*b < m ∧
      (b.descFactorial (b-a)+(m-b+1).ascFactorial (b-a) ∣ b.descFactorial (b-a)*
        ∏ i ∈ Finset.range a, (b.descFactorial (b-a)+(i+1).ascFactorial (b-a))) ∧
      (m.choose a + m.choose b).gcd t.factorial ∣ m.choose (a+b)) →
    ∃ a b m : ℕ, K < a ∧ a ≤ A ∧ a < b ∧ a+b ≤ m ∧
      m < max (2*A+(4*A)^(2*A)) (2^(2*A+1)*(2*A+1).factorial) ∧
      (m.choose a + m.choose b).gcd t.factorial ∣ m.choose (a+b)

/-- The bounded-window stabilisation for the limits `K > 2`. -/
def H2 : Prop := ∀ K : ℕ, 2 < K → ∃ A : ℕ, ∀ t : ℕ,
    (∃ a b m : ℕ, K < a ∧ a < b ∧ a+2*b < m ∧
      (b.descFactorial (b-a)+(m-b+1).ascFactorial (b-a) ∣ b.descFactorial (b-a)*
        ∏ i ∈ Finset.range a, (b.descFactorial (b-a)+(i+1).ascFactorial (b-a))) ∧
      (m.choose a + m.choose b).gcd t.factorial ∣ m.choose (a+b)) →
    ∃ a b m : ℕ, K < a ∧ a ≤ A ∧ a < b ∧ a+b ≤ m ∧
      m < max (2*A+(4*A)^(2*A)) (2^(2*A+1)*(2*A+1).factorial) ∧
      (m.choose a + m.choose b).gcd t.factorial ∣ m.choose (a+b)

theorem main : H1 → H2 → OMA.R_oeis_a140601_R1.H2 := by
  intro h1 h2 K
  by_cases c : K ≤ 2
  · exact h1 K c
  · exact h2 K (by omega)

end OMA.R_oeis_a140601_R1_H2_R1