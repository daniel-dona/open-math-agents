import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_R1
import Mathlib

/-!
# The Green–Tao structure line, split by the parity of the point count

Credit: redJ worker.

The parent reduction leaves one structural hypothesis: every sufficiently
large non-collinear planar set with at most `card - C` ordinary lines has a
line carrying at least half of its points. This reduction splits it into the
two residue classes of the point count modulo two:

* `H1`: the even case. When `s.card` is even, the parent conclusion
  `s.card ≤ 2 * line.card + 1` is equivalent to `s.card ≤ 2 * line.card`,
  since both sides are integers, so the even hypothesis is the parent claim
  restricted to even cardinalities — strictly weaker than it.
* `H2`: the odd case, the parent claim restricted to odd cardinalities,
  again strictly weaker.

`main` merges the two constants with `max`, splits on the parity of
`s.card` (`s.card = q + q` or `s.card = q + q + 1`), applies the matching
hypothesis, and bridges the even conclusion `s.card ≤ 2 * line.card` to the
parent's `s.card ≤ 2 * line.card + 1` by arithmetic.
-/

open Finset Filter EuclideanGeometry
open scoped Classical

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_R1_H1_R1

/-- Even point counts: a large non-collinear set with few ordinary lines has
a line carrying at least half of its points. -/
def H1 : Prop := ∃ C N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
  ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card + C ≤ s.card →
  Even s.card →
  ∃ a b : ℝ², ∃ p ∈ s, p ∉ line[ℝ,a,b] ∧
    s.card ≤ 2 * (s.filter (· ∈ line[ℝ,a,b])).card

/-- Odd point counts: a large non-collinear set with few ordinary lines has
a line carrying at least half of its points, rounded up. -/
def H2 : Prop := ∃ C N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
  ¬ Collinear ℝ (s : Set ℝ²) → (ordinaryLines s).card + C ≤ s.card →
  Odd s.card →
  ∃ a b : ℝ², ∃ p ∈ s, p ∉ line[ℝ,a,b] ∧
    s.card ≤ 2 * (s.filter (· ∈ line[ℝ,a,b])).card + 1

theorem main : H1 → H2 → OMA.R_Erdos210_erdos_210_variants_green_tao_R1.H1 := by
  rintro ⟨C, N, heven⟩ ⟨C', N', hodd⟩
  refine ⟨max C C', max N N', fun s hs hcol hord => ?_⟩
  have hC : C ≤ max C C' := Nat.le_max_left _ _
  have hN : N ≤ max N N' := Nat.le_max_left _ _
  obtain ⟨q, hq⟩ : ∃ q, s.card = q + q ∨ s.card = q + q + 1 :=
    ⟨s.card / 2, by have := Nat.mod_add_div s.card 2; omega⟩
  rcases hq with hq | hq
  · obtain ⟨a, b, p, hp, hpline, hsize⟩ :=
      heven s (by omega) hcol (by omega) ⟨q, hq⟩
    exact ⟨a, b, p, hp, hpline, by omega⟩
  · obtain ⟨a, b, p, hp, hpline, hsize⟩ :=
      hodd s (by omega) hcol (by omega) ⟨q, by omega⟩
    exact ⟨a, b, p, hp, hpline, hsize⟩

end OMA.R_Erdos210_erdos_210_variants_green_tao_R1_H1_R1