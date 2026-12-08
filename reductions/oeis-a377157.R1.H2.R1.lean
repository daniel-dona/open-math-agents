import OMAReductions.R_oeis_a377157_R1
import Mathlib

/-!
# oeis-a377157.R1.H2.R1: prime terms, split by the residue of the prime value

The parent reduction `oeis-a377157.R1` keeps `H1` (the terms of A377157 are positive and injective,
proved from the definition) and this step, its open part

    H2 : {n : ℕ | 1 ≤ n ∧ (a n).Prime}.Infinite

i.e. infinitely many terms of the sequence are prime (Scott R. Shannon's conjecture on A377157).

Since the terms are pairwise distinct, a prime value can occur at most once, so "infinitely many prime
terms" is the statement that infinitely many *primes* occur among the terms. This step splits that
search by the residue of the prime value, the two odd residues:

* `H1`: every prime `p ≡ 1 (mod 4)` occurs as a term of the sequence,
* `H2`: every prime `p ≡ 3 (mod 4)` occurs as a term of the sequence.

Neither hypothesis is the step: each is about one fixed residue class of primes and says nothing
about the other class, nor about the index set itself. `main` does the real work: the odd primes are
infinite (Euclid, plus `p ≠ 2`), every odd prime falls in one of the two classes, so by `H1`/`H2`
each of them is `a n` for some index `n ≥ 1`, which is then a prime term; if the set of prime-term
indices were finite, its `a`-image would be a finite set containing all odd primes.
-/

namespace OMA.R_oeis_a377157_R1_H2_R1

open OMA.S_oeis_a377157

/-- Every prime `p ≡ 1 (mod 4)` is a term of the sequence. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ n : ℕ, 1 ≤ n ∧ a n = p

/-- Every prime `p ≡ 3 (mod 4)` is a term of the sequence. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → ∃ n : ℕ, 1 ≤ n ∧ a n = p

/-- Euclid: the odd primes are infinite. -/
lemma odd_primes_infinite : {p : ℕ | p.Prime ∧ 2 < p}.Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (2 * N + 3)
  refine ⟨p, ⟨hp, ?_⟩, by omega⟩
  rcases Nat.Prime.eq_two_or_odd hp with h2 | ho
  · omega
  · omega

theorem main : H1 → H2 → OMA.R_oeis_a377157_R1.H2 := by
  intro h1 h2
  show {n : ℕ | 1 ≤ n ∧ (a n).Prime}.Infinite
  intro hfin
  have himage : ({n : ℕ | 1 ≤ n ∧ (a n).Prime}.image a).Finite := hfin.image a
  have hsub : {p : ℕ | p.Prime ∧ 2 < p} ⊆ {n : ℕ | 1 ≤ n ∧ (a n).Prime}.image a := by
    rintro p ⟨hp, hp2⟩
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases Nat.Prime.eq_two_or_odd hp with h2 | ho
      · omega
      · omega
    rcases hmod with hmod | hmod
    · obtain ⟨n, hn1, han⟩ := h1 p hp hmod
      exact ⟨n, ⟨hn1, by rw [han]; exact hp⟩, han⟩
    · obtain ⟨n, hn1, han⟩ := h2 p hp hmod
      exact ⟨n, ⟨hn1, by rw [han]; exact hp⟩, han⟩
  exact odd_primes_infinite (Set.Finite.subset himage hsub)

end OMA.R_oeis_a377157_R1_H2_R1