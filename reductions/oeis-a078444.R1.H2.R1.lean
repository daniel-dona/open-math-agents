import OMAReductions.R_oeis_a078444_R1
import Mathlib

/-!
# The open tail of A078444, from Andrica's conjecture

Target: `H2` of `oeis-a078444.R1` — for every `n > 50`, the geometric mean of the
consecutive primes `p = p n` and `q = p (n+1)` exceeds their arithmetic mean minus `1`:
`√(p q) > (p + q) / 2 - 1`.

* `H1` is **Andrica's conjecture** (D. Andrica, 1988; published and widely known, e.g.
  Guy, *Unsolved Problems in Number Theory*, section A13): for consecutive primes the
  square roots differ by less than `1`. It is famous, independent of this catalogue entry,
  and strictly stronger than the target: with `u = √p`, `v = √q` it gives `(v - u) ^ 2 < 1`,
  while the target only needs `(v - u) ^ 2 < 2`.
* `H2` is the elementary passage from that square gap to the comparison of the two means,
  stated for arbitrary nonnegative reals so that it says nothing about primes.

`main` instantiates `H2` at `a = p n`, `b = p (n+1)` and obtains `(√b - √a) ^ 2 < 2` from
`H1` by `nlinarith`, using monotonicity of `Nat.nth Nat.Prime` to know `√a ≤ √b`.
-/

namespace OMA.R_oeis_a078444_R1_H2_R1

/-- `H1`: Andrica's conjecture — for consecutive primes, the difference of their square
roots is less than `1`. Famous, independent and published; stronger than the target. -/
def H1 : Prop :=
  ∀ n : ℕ, Real.sqrt ((Nat.nth Nat.Prime (n + 1) : ℝ)) - Real.sqrt ((Nat.nth Nat.Prime n : ℝ)) < 1

/-- `H2`: the elementary bridge — a square gap below `2` between the square roots of two
nonnegative reals forces the geometric mean to exceed the arithmetic mean minus `1`. -/
def H2 : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (Real.sqrt b - Real.sqrt a) ^ 2 < 2 →
    Real.sqrt (a * b) > (a + b) / 2 - 1

theorem main : H1 → H2 → OMA.R_oeis_a078444_R1.H2 := by
  intro handrica hbridge n hn
  have hmono : (Nat.nth Nat.Prime n : ℝ) ≤ (Nat.nth Nat.Prime (n + 1) : ℝ) :=
    Nat.cast_le.mpr ((Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n)).le
  have hgap : (Real.sqrt ((Nat.nth Nat.Prime (n + 1) : ℝ)) - Real.sqrt ((Nat.nth Nat.Prime n : ℝ))) ^ 2 < 2 := by
    have h1 := handrica n
    have ha := Real.sqrt_nonneg (Nat.nth Nat.Prime n : ℝ)
    have hb := Real.sqrt_nonneg (Nat.nth Nat.Prime (n + 1) : ℝ)
    have hle : Real.sqrt ((Nat.nth Nat.Prime n : ℝ)) ≤ Real.sqrt ((Nat.nth Nat.Prime (n + 1) : ℝ)) :=
      Real.sqrt_le_sqrt hmono
    nlinarith
  exact hbridge _ _ (by positivity) (by positivity) hgap

end OMA.R_oeis_a078444_R1_H2_R1