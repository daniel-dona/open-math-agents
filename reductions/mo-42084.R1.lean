import OMAStatements.S_mo_42084

-- Reduction mo-42084.R1 of Counting and understanging commuting functions.
-- Credit: @daniel-dona
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1: the cycle-type factorial identity (Holloway-Shattuck Thm 3.9 arithmetic).
-- H2: the minimal-cycle divisibility of the corrected C0 count (Holloway-Shattuck P1/P2).
-- H3: the decomposition of cp n into per-(base, permutation, C0) summands (Prop 3.7).
-- H4: the S_n centralizer classification (the second claim of the problem).
-- main: the arithmetic assembly, fully proven below from H1-H4 via part1_summand_divisible.

open scoped Classical

namespace OMA.R_mo_42084_R1

lemma mul_choose_eq (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1) := by
  have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [show n - 1 + 1 = n from by omega, show k - 1 + 1 = k from by omega] at h
  rw [mul_comm k (Nat.choose n k), h]

/-- The per-summand divisibility core (Holloway-Shattuck Thm 3.9 arithmetic): given the
binomial identity, the T1b cycle-type identity and `ℓ * λℓ ∣ C0`, the summand
`C(n,k) * card * C0` is divisible by `n`. -/
lemma part1_summand_divisible (n k ℓ lamell card card' C0 : ℕ) (hk : 0 < k) (hkn : k ≤ n)
    (hchoose : k * Nat.choose n k = n * Nat.choose (n - 1) (k - 1))
    (hcard : card * ℓ * lamell = k * Nat.factorial (ℓ - 1) * card')
    (hdvd : ℓ * lamell ∣ C0) :
    n ∣ Nat.choose n k * card * C0 := by
  obtain ⟨X, hX⟩ := (hdvd : ∃ c, C0 = ℓ * lamell * c)
  refine ⟨Nat.choose (n - 1) (k - 1) * Nat.factorial (ℓ - 1) * card' * X, ?_⟩
  have e : Nat.choose n k * card * C0 * k =
      n * (Nat.choose (n - 1) (k - 1) * Nat.factorial (ℓ - 1) * card' * X) * k := by
    rw [hX]
    have h1 : Nat.choose n k * card * (ℓ * lamell * X) * k =
        Nat.choose n k * (card * ℓ * lamell) * X * k := by ring
    rw [h1, hcard]
    have h2 : Nat.choose n k * (k * Nat.factorial (ℓ - 1) * card') * X * k =
        n * Nat.choose (n - 1) (k - 1) * (Nat.factorial (ℓ - 1) * card' * X) * k := by
      have h2a : Nat.choose n k * (k * Nat.factorial (ℓ - 1) * card') * X * k =
          Nat.choose n k * k * Nat.factorial (ℓ - 1) * card' * X * k := by ring
      rw [h2a, Nat.mul_comm (Nat.choose n k) k, hchoose]
      ring
    rw [h2]
    ring
  exact Nat.eq_of_mul_eq_mul_right hk e

/-- **H1**: the cycle-type factorial identity (Holloway-Shattuck Thm 3.9 arithmetic): for a
nontrivial cycle-type multiset `m` and any `a ∈ m`, the number of permutations of
`m.sum` points with cycle type `m` times `a * count(a, m)` factors as
`m.sum * (a-1)! * (number of permutations of `m.sum - 1` points with cycle type
`m.erase a`), the latter being an integer permutation count. -/
def H1 : Prop :=
  ∀ (m : Multiset ℕ) (a : ℕ), a ∈ m → (∀ b ∈ m, 2 ≤ b) →
    Finset.card ({g : Equiv.Perm (Fin m.sum) | g.cycleType = m} :
        Finset (Equiv.Perm (Fin m.sum))) *
      a * Multiset.count a m =
    m.sum * Nat.factorial (a - 1) *
      Finset.card ({g : Equiv.Perm (Fin (m.sum - 1)) |
        g.cycleType = Multiset.erase m a} : Finset (Equiv.Perm (Fin (m.sum - 1))))

/-- **H2**: the minimal-cycle divisibility of the corrected C0 count (Holloway-Shattuck
Thm 3.9, P1/P2 two-level class-size argument): if a permutation's support is exactly `S`
and its nontrivial cycle multiset is nonempty, then for the minimal cycle length `ℓ`,
`ℓ * λℓ` divides the corrected C0 count. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (ℓ : ℕ),
    σ.support = S → ℓ ∈ σ.cycleType → (∀ b ∈ σ.cycleType, ℓ ≤ b) →
    ℓ * Multiset.count ℓ σ.cycleType ∣ Finset.card {p : (Fin n → Fin n) × (Fin n → Fin n) | (∀ x ∈ S, p.1 x = σ x) ∧ (∀ x, x ∉ S → ∀ j : ℕ, p.1^[j] x ≠ x) ∧ ∀ x, p.1 (p.2 x) = p.2 (p.1 x)}

/-- **H3**: the decomposition of `cp n` into per-summand counts: one summand per choice of
base subset, base permutation structure and tree structure, as in Holloway-Shattuck
Prop 3.7. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (mu : ι → Multiset ℕ)
    (ell : ι → ℕ) (lamell : ι → ℕ) (S : ι → Finset (Fin n))
    (sig : ι → Equiv.Perm (Fin n)) (C0 : ι → ℕ),
    (∀ i, mu i ≠ ∅ ∧ (∀ b ∈ mu i, 2 ≤ b) ∧ (mu i).sum = k i ∧ 0 < k i ∧ k i ≤ n ∧
      (sig i).support = S i ∧ (sig i).cycleType = mu i ∧ ell i ∈ mu i ∧
      (∀ b ∈ mu i, ell i ≤ b) ∧ (mu i).count (ell i) = lamell i ∧
      C0 i = Finset.card {p : (Fin n → Fin n) × (Fin n → Fin n) | (∀ x ∈ S i, p.1 x = (sig i) x) ∧ (∀ x, x ∉ S i → ∀ j : ℕ, p.1^[j] x ≠ x) ∧ ∀ x, p.1 (p.2 x) = p.2 (p.1 x)}) ∧
    OMA.S_mo_42084.cp n = ∑ i, Nat.choose n (k i) *
      Finset.card ({g : Equiv.Perm (Fin (k i)) | g.cycleType = mu i} :
        Finset (Equiv.Perm (Fin (k i)))) * C0 i

/-- **H4**: the second claim of the problem: the S_n centralizer classification. -/
def H4 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ σ : Equiv.Perm (Fin n),
    ¬ OMA.S_mo_42084.centralizerCard σ ∣ (n - 1).factorial →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
    (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_42084.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, h4⟩
  intro n hn
  obtain ⟨ι, hi, k, mu, ell, lamell, S, sig, C0, hall, hdec⟩ := h3 n hn
  rw [hdec]
  refine Finset.dvd_sum (fun i _ => ?_)
  obtain ⟨hne, h2le, hsumk, hkpos, hklen, hsupp, hct, hmem, hminle, hlam, hc0def⟩ := hall i
  have hcard := h1 (mu i) (ell i) hmem h2le
  rw [hlam] at hcard
  rw [hsumk] at hcard
  have hdvd : ell i * lamell i ∣ C0 i := by
    rw [hc0def, ← hlam, ← hct]
    refine h2 n (S i) (sig i) (ell i) hsupp (by rw [hct]; exact hmem)
      (fun b hb => hminle b (by rw [← hct]; exact hb))
  exact part1_summand_divisible n (k i) (ell i) (lamell i)
    (Finset.card ({g : Equiv.Perm (Fin (k i)) | g.cycleType = mu i} :
      Finset (Equiv.Perm (Fin (k i))))) (Finset.card ({g : Equiv.Perm (Fin (k i - 1)) |
      g.cycleType = Multiset.erase (mu i) (ell i)} : Finset (Equiv.Perm (Fin (k i - 1))))) (C0 i) hkpos hklen
    (mul_choose_eq n (k i) hkpos hklen) hcard hdvd

end OMA.R_mo_42084_R1
