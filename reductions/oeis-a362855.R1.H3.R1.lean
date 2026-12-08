import OMAReductions.R_oeis_a362855_R1
import Mathlib

/-!
# oeis-a362855.R1.H3.R1: the mex statement, split at squarefreeness

The parent reduction `oeis-a362855.R1` keeps the injectivity of the sequence (`H1`), the permutation
conjecture (`H2`) and this step, the shape of the smallest missing number

    H3 : ∀ n, 1 ≤ n → (mex n).Prime ∨ Powerful (mex n)

where `mex n = sInf {m > 0 | ∀ i, 1 ≤ i ≤ n, a i ≠ m}` is the least positive integer missing from the
first `n` terms and `Powerful m` means every prime dividing `m` divides it squared
(Scott R. Shannon's conjecture on A362855). The expression for `mex n` is written out in full in
each hypothesis, since a reduction file may declare no definition other than its `H`s.

A prime is squarefree, and a powerful number that is squarefree can only be `1`. So the two
alternatives of the step live on the two sides of the squarefree dichotomy, and this step splits
there:

* `H1`: when `mex n` is **not** squarefree, it is powerful;
* `H2`: when `mex n` **is** squarefree, it is prime or equal to `1`.

Each hypothesis speaks about one side of the dichotomy only, so neither is the step. `main` splits on
`Classical.em (Squarefree (mex n))`: in the squarefree case `H2` gives a prime, or the value `1`,
which is powerful because no prime divides `1`; in the non-squarefree case `H1` applies directly.
-/

namespace OMA.R_oeis_a362855_R1_H3_R1

open OMA.S_oeis_a362855

/-- Non-squarefree mex is powerful. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ¬ Squarefree (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m}) →
      Powerful (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m})

/-- Squarefree mex is prime or `1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Squarefree (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m}) →
      (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m}).Prime ∨
        sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m} = 1

theorem powerful_one_step : Powerful 1 := by
  intro p hp hpd
  exact absurd hpd (Nat.Prime.not_dvd_one hp)

theorem main : H1 → H2 → OMA.R_oeis_a362855_R1.H3 := by
  intro h1 h2 n hn
  show (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m}).Prime ∨
    Powerful (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m})
  rcases Classical.em (Squarefree (sInf {m : ℕ | 0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≠ m}))
      with hs | hns
  · rcases h2 n hn hs with hp | h1'
    · exact Or.inl hp
    · exact Or.inr (by rw [h1']; exact powerful_one_step)
  · exact Or.inr (h1 n hn hns)

end OMA.R_oeis_a362855_R1_H3_R1