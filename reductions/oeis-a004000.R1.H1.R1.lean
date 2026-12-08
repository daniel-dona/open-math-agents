import OMAReductions.R_oeis_a004000_R1
import Mathlib

/-!
# Reduction oeis-a004000.R1.H1.R1: the RATS core split by residue mod 3

The step `H1` of `reductions/oeis-a004000.R1.lean` is the open core of the RATS
conjecture (OEIS A004000, `rats n = sortDigits (n + rev n)`): the orbit of every
`m ≥ 1` either meets the orbit of `1` or is bounded.

RATS preserves the residue doubling `rats n ≡ 2 * n [MOD 9]` (reverse and digit-sort
preserve the digit sum), and `3 ∣ n ↔ 3 ∣ rats n`. The orbit of `1` therefore visits
only the residues `2^k (mod 9) ∈ {1, 2, 4, 8, 7, 5}`, none divisible by 3: a multiple
of 3 can never meet the orbit of `1`, and the merged reduction `oeis-a004000.R3`
records that "multiples of three can only satisfy the periodic alternative". The
conjecture thus decouples along the invariant `m % 3`:

* `H1` is the class `m % 3 ≠ 0`: the orbit of every such `m ≥ 1` meets the orbit of
  `1`. This is strictly stronger than the step on this class (the bounded alternative,
  which cannot be the outcome here, is dropped) and carries the whole growth difficulty.
* `H2` is the class `m % 3 = 0`: the orbit of every such `m ≥ 1` is bounded. Again
  strictly stronger than the step on this class (the meeting alternative is impossible
  here, by the mod-9 invariant above), and strictly weaker than eventual periodicity;
  the merged step `oeis-a004000.R1.H2` (bounded implies eventually periodic) upgrades
  it to the full conclusion.

`main` performs the case analysis on `m % 3 = 0` and feeds each class to its
hypothesis; neither hypothesis is equivalent to the step, and together the two concrete
residue classes re-cover all `m ≥ 1`.
-/

namespace OMA.R_oeis_a004000_R1_H1_R1

/-- The class `m % 3 ≠ 0`: the RATS orbit of every `m ≥ 1` not divisible by 3 meets the
orbit of `1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m % 3 ≠ 0 →
    ∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1

/-- The class `m % 3 = 0`: the RATS orbit of every `m ≥ 1` divisible by 3 is bounded. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m % 3 = 0 →
    ∃ B : ℕ, ∀ i : ℕ, (OMA.S_oeis_a004000.rats)^[i] m ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a004000_R1.H1 := by
  intro meet bound m hm
  by_cases h3 : m % 3 = 0
  · -- multiples of 3 never meet the orbit of 1: only boundedness can hold
    exact Or.inr (bound m hm h3)
  · exact Or.inl (meet m hm h3)

end OMA.R_oeis_a004000_R1_H1_R1