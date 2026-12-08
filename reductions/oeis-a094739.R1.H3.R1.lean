import OMAReductions.R_oeis_a094739_R1
import Mathlib

/-!
# Reduction oeis-a094739.R1.H3.R1: the squarefree residual split by residue mod 8

The step `H3` of `reductions/oeis-a094739.R1.lean` is the open residual of Lehmer's claim
about numbers with a unique partition into three squares: a squarefree `m > 427` with
`m % 8 ≠ 7` has two different partitions `m = a^2 + b^2 + c^2`, `0 ≤ a ≤ b ≤ c`.

Per the OEIS note (Arno), the proof of this residual runs through Gauss's class-number
formula for `r_3(m)` and the class-number tables, and it genuinely splits by residue:

* `H1` is the case `m ≡ 3 (mod 8)`. There `-m` is a fundamental discriminant, Gauss gives
  `r_3(m) = 24 h(-m)`, one partition accounts for at most 48 signed ordered
  representations, so uniqueness forces `h(-m) ≤ 2`; the class numbers one and two are
  exhausted by the Heegner–Stark theorem and its Baker–Stark computations, which force
  `m ≤ 427`, a contradiction.
* `H2` is the remaining case `m ≡ 1, 2 (mod 4)`, i.e. `m % 8 ∈ {1, 2, 5, 6}`. Here the
  discriminant is `-4m`, Gauss gives `r_3(m) = 12 h(-4m)`, uniqueness forces
  `h(-4m) ≤ 4`, and the class-number tables up to four (Arno 1992; Watkins 2004 for all
  `h ≤ 100`) again force `m ≤ 427`.

The two hypotheses are the step restricted to disjoint residues; neither is equivalent to
the step (each ignores the other residue class, and together they only re-cover it), and
`main` assembles them by the case split on `m % 8 = 3`.
-/

namespace OMA.R_oeis_a094739_R1_H3_R1

/-- The case `m ≡ 3 (mod 8)`: a squarefree `m > 427` with `m % 8 = 3` has two different
partitions into three squares. -/
def H1 : Prop :=
  ∀ m : ℕ, Squarefree m → 427 < m → m % 8 = 3 →
    ∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a' ^ 2 + b' ^ 2 + c' ^ 2 = m ∧ (a, b, c) ≠ (a', b', c')

/-- The case `m ≡ 1, 2 (mod 4)`: a squarefree `m > 427` with `m % 8 ∈ {1, 2, 5, 6}` has two
different partitions into three squares. -/
def H2 : Prop :=
  ∀ m : ℕ, Squarefree m → 427 < m → m % 8 ≠ 3 → m % 8 ≠ 7 →
    ∃ a b c a' b' c' : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = m ∧
      a' ≤ b' ∧ b' ≤ c' ∧ a' ^ 2 + b' ^ 2 + c' ^ 2 = m ∧ (a, b, c) ≠ (a', b', c')

theorem main : H1 → H2 → OMA.R_oeis_a094739_R1.H3 := by
  intro h1 h2 m hsq hm h7
  by_cases hc : m % 8 = 3
  · -- the `m ≡ 3 (mod 8)` branch: the discriminant is `-m`, `r₃(m) = 24 h(-m)`
    exact h1 m hsq hm hc
  · -- the `m ≡ 1, 2 (mod 4)` branch: the discriminant is `-4m`, `r₃(m) = 12 h(-4m)`
    exact h2 m hsq hm hc h7

end OMA.R_oeis_a094739_R1_H3_R1