import OMAReductions.R_oeis_a010048_R1
import Mathlib

/-!
# Reduction oeis-a010048.R1.H2.R1: the even degrees split by residue mod 4

The step `H2` of `reductions/oeis-a010048.R1.lean` is the open irreducibility half of
the A010048 conjecture (OEIS comment): the row polynomial
`P_n(x) = Sum_{k=0..n} C_F(n, k) x^k` of Fibonomial coefficients is irreducible over
`ℚ` for every even degree `n ≥ 4`.

The even degrees split into the two concrete residue classes mod 4:

* `H1` is the class `n ≡ 0 (mod 4)`, i.e. the doubling degrees `n = 4k`. Here the
  half-degree `m = n / 2` is even.
* `H2` is the class `n ≡ 2 (mod 4)`, i.e. the doubling degrees `n = 2m` with `m` odd.

Every row polynomial is palindromic (`C_F(n, k) = C_F(n, n - k)`), so `P_{2m}(x)` is
`x^m` times a polynomial `Q_m` in `y = x + 1/x` of degree `m`; the parity of `m` is
what distinguishes the two classes and is the first structural invariant on which the
two classes can be attacked differently. Neither hypothesis is equivalent to the step:
each ignores the other residue class, and together they only re-cover the even degrees
`≥ 4` (the same shape as the accepted residue split for `oeis-a094739.R1.H3`).
`main` assembles the two by the case split on `n % 4 = 0` versus `n % 4 = 2`, using
`Even n` to exclude the odd residues.
-/

namespace OMA.R_oeis_a010048_R1_H2_R1

open OMA.S_oeis_a010048 Polynomial

/-- The class `n ≡ 0 (mod 4)`: the Fibonomial row polynomial is irreducible for every
even degree `n ≥ 4` with `n % 4 = 0`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → n % 4 = 0 → Irreducible (fibPoly n)

/-- The class `n ≡ 2 (mod 4)`: the Fibonomial row polynomial is irreducible for every
even degree `n ≥ 4` with `n % 4 = 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → n % 4 = 2 → Irreducible (fibPoly n)

theorem main : H1 → H2 → OMA.R_oeis_a010048_R1.H2 := by
  rintro mod0 mod2 n ⟨k, hk⟩ h4
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · -- n = k + k with k even: residue 0 mod 4
    exact mod0 n ⟨k, hk⟩ h4 (by omega)
  · -- n = k + k with k odd: residue 2 mod 4
    exact mod2 n ⟨k, hk⟩ h4 (by omega)

end OMA.R_oeis_a010048_R1_H2_R1