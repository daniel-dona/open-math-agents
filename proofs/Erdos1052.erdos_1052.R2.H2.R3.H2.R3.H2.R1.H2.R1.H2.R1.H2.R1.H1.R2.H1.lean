import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

/-!
Step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1.R2.H1:
hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R1.H2.R1.H1.R2.
Credit: @daniel-dona

H1: in the residue dynamics 1 + g j = M j * g (j + 1) with M j in {128, 2048}, along the
forced pattern (M i, M i+1, M i+2, M i+3, M i+4) = (a, b, b, a, b) with {a, b} =
{128, 2048}, the residues mod 7 of g i, ..., g (i+5) are pinned: (2, 5, 5, 5, 3, 1) when
M i = 128 and (4, 3, 2, 5, 5, 3) when M i = 2048.  Every other starting residue x in
[1, 6] forces some g j with j <= i + 6 < L to be divisible by 7, contradicting the
hypothesis that no g j with j < L is divisible by 7.

Arithmetic: 128 = 18 * 7 + 2 and 2048 = 292 * 7 + 4, the inverses of 2 and 4 mod 7 are
4 and 2, and every wrong starting residue x reaches 0 mod 7 within six steps.
-/

namespace OMA.Erdos1052Mod7

theorem inv2mod7 {v c : ℕ} (h : (2 * v) % 7 = c) : v % 7 = (4 * c) % 7 := by omega

theorem inv4mod7 {v c : ℕ} (h : (4 * v) % 7 = c) : v % 7 = (2 * c) % 7 := by omega

theorem step128mod7 {u v : ℕ} (heq : 1 + u = 128 * v) :
    v % 7 = (4 * ((1 + u % 7) % 7)) % 7 := by omega

theorem step2048mod7 {u v : ℕ} (heq : 1 + u = 2048 * v) :
    v % 7 = (2 * ((1 + u % 7) % 7)) % 7 := by omega

theorem step128mod7' {u v : ℕ} (heq : 1 + u = 128 * v) (hu : u % 7 = 6) : v % 7 = 0 := by omega

theorem step2048mod7' {u v : ℕ} (heq : 1 + u = 2048 * v) (hu : u % 7 = 6) : v % 7 = 0 := by omega

theorem mod7_nonzero_cases (x : ℕ) (hx : x ≠ 0) (hx7 : x < 7) :
    x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega

end OMA.Erdos1052Mod7

set_option maxHeartbeats 10000000 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro L g M hnz heq i hi h1 h2 h3 h4
  obtain ⟨e0, hm0⟩ := heq i (by omega)
  obtain ⟨e1, hm1⟩ := heq (i + 1) (by omega)
  obtain ⟨e2, hm2⟩ := heq (i + 2) (by omega)
  obtain ⟨e3, hm3⟩ := heq (i + 3) (by omega)
  obtain ⟨e4, hm4⟩ := heq (i + 4) (by omega)
  obtain ⟨e5, hm5⟩ := heq (i + 5) (by omega)
  have off1 : (i:ℕ) + 1 + 1 = i + 2 := by omega
  have off2 : (i:ℕ) + 2 + 1 = i + 3 := by omega
  have off3 : (i:ℕ) + 3 + 1 = i + 4 := by omega
  have off4 : (i:ℕ) + 4 + 1 = i + 5 := by omega
  have off5 : (i:ℕ) + 5 + 1 = i + 6 := by omega
  have hx0 : g i % 7 ≠ 0 := hnz i (by omega)
  have hx7 : g i % 7 < 7 := Nat.mod_lt _ (by omega)
  rcases hm0 with hM0 | hM0
  · -- hM0 : M i = 128.  The pattern forces M (i+1) = M (i+2) = 2048, M (i+3) = 128,
    -- M (i+4) = 2048.
    rcases hm1 with c1 | c1
    · exact absurd (hM0.trans c1.symm) h1
    · -- c1 : M (i+1) = 2048
      have M2 : M (i+2) = 2048 := (c1.symm.trans h2).symm
      rcases hm3 with c3 | c3
      · -- c3 : M (i+3) = 128
        rcases hm4 with c4 | c4
        · exact absurd (c3.trans c4.symm) h4
        · -- c4 : M (i+4) = 2048
          have E0 : 1 + g i = 128 * g (i+1) := by rw [← hM0]; exact e0
          have E1 : 1 + g (i+1) = 2048 * g (i+2) := by rw [← c1, ← off1]; exact e1
          have E2 : 1 + g (i+2) = 2048 * g (i+3) := by rw [← M2, ← off2]; exact e2
          have E3 : 1 + g (i+3) = 128 * g (i+4) := by rw [← c3, ← off3]; exact e3
          have E4 : 1 + g (i+4) = 2048 * g (i+5) := by rw [← c4, ← off4]; exact e4
          rcases OMA.Erdos1052Mod7.mod7_nonzero_cases (g i % 7) hx0 hx7 with
            hx | hx | hx | hx | hx | hx
          · -- x = 1: chain (1, 1, 4, 3, 2, 6), zero at i+6
            have r1 : g (i+1) % 7 = 1 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E0, hx]
            have r2 : g (i+2) % 7 = 4 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E1, r1]
            have r3 : g (i+3) % 7 = 3 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E2, r2]
            have r4 : g (i+4) % 7 = 2 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E3, r3]
            have r5 : g (i+5) % 7 = 6 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E4, r4]
            rcases hm5 with c5 | c5
            · exact absurd (OMA.Erdos1052Mod7.step128mod7' (by rw [← c5, ← off5]; exact e5) r5)
                (hnz (i+6) (by omega))
            · exact absurd (OMA.Erdos1052Mod7.step2048mod7' (by rw [← c5, ← off5]; exact e5) r5)
                (hnz (i+6) (by omega))
          · -- x = 2: the good case, chain (2, 5, 5, 5, 3, 1)
            have r1 : g (i+1) % 7 = 5 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E0, hx]
            have r2 : g (i+2) % 7 = 5 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E1, r1]
            have r3 : g (i+3) % 7 = 5 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E2, r2]
            have r4 : g (i+4) % 7 = 3 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E3, r3]
            have r5 : g (i+5) % 7 = 1 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E4, r4]
            exact Or.inl ⟨hM0, hx, r1, r2, r3, r4, r5⟩
          · -- x = 3: chain (3, 2, 6, 0), zero at i+3
            have r1 : g (i+1) % 7 = 2 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E0, hx]
            have r2 : g (i+2) % 7 = 6 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E1, r1]
            have r3 : g (i+3) % 7 = 0 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E2, r2]
            exact absurd r3 (hnz (i+3) (by omega))
          · -- x = 4: chain (4, 6, 0), zero at i+2
            have r1 : g (i+1) % 7 = 6 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E0, hx]
            have r2 : g (i+2) % 7 = 0 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E1, r1]
            exact absurd r2 (hnz (i+2) (by omega))
          · -- x = 5: chain (5, 3, 1, 4, 6, 0), zero at i+5
            have r1 : g (i+1) % 7 = 3 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E0, hx]
            have r2 : g (i+2) % 7 = 1 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E1, r1]
            have r3 : g (i+3) % 7 = 4 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E2, r2]
            have r4 : g (i+4) % 7 = 6 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E3, r3]
            have r5 : g (i+5) % 7 = 0 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E4, r4]
            exact absurd r5 (hnz (i+5) (by omega))
          · -- x = 6: zero at i+1
            have r1 : g (i+1) % 7 = 0 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E0, hx]
            exact absurd r1 (hnz (i+1) (by omega))
      · -- c3 : M (i+3) = 2048 contradicts M (i+2) = 2048
        exact absurd (M2.trans c3.symm) h3
  · -- hM0 : M i = 2048.  The pattern forces M (i+1) = M (i+2) = 128, M (i+3) = 2048,
    -- M (i+4) = 128.
    rcases hm1 with c1 | c1
    · -- c1 : M (i+1) = 128
      have M2 : M (i+2) = 128 := (c1.symm.trans h2).symm
      rcases hm3 with c3 | c3
      · exact absurd (M2.trans c3.symm) h3
      · -- c3 : M (i+3) = 2048
        rcases hm4 with c4 | c4
        · -- c4 : M (i+4) = 128
          have E0 : 1 + g i = 2048 * g (i+1) := by rw [← hM0]; exact e0
          have E1 : 1 + g (i+1) = 128 * g (i+2) := by rw [← c1, ← off1]; exact e1
          have E2 : 1 + g (i+2) = 128 * g (i+3) := by rw [← M2, ← off2]; exact e2
          have E3 : 1 + g (i+3) = 2048 * g (i+4) := by rw [← c3, ← off3]; exact e3
          have E4 : 1 + g (i+4) = 128 * g (i+5) := by rw [← c4, ← off4]; exact e4
          rcases OMA.Erdos1052Mod7.mod7_nonzero_cases (g i % 7) hx0 hx7 with
            hx | hx | hx | hx | hx | hx
          · -- x = 1: chain (1, 4, 6, 0), zero at i+3
            have r1 : g (i+1) % 7 = 4 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E0, hx]
            have r2 : g (i+2) % 7 = 6 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E1, r1]
            have r3 : g (i+3) % 7 = 0 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E2, r2]
            exact absurd r3 (hnz (i+3) (by omega))
          · -- x = 2: zero at i+2
            have r1 : g (i+1) % 7 = 6 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E0, hx]
            have r2 : g (i+2) % 7 = 0 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E1, r1]
            exact absurd r2 (hnz (i+2) (by omega))
          · -- x = 3: chain (3, 1, 1, 4, 6), zero at i+6
            have r1 : g (i+1) % 7 = 1 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E0, hx]
            have r2 : g (i+2) % 7 = 1 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E1, r1]
            have r3 : g (i+3) % 7 = 1 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E2, r2]
            have r4 : g (i+4) % 7 = 4 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E3, r3]
            have r5 : g (i+5) % 7 = 6 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E4, r4]
            rcases hm5 with c5 | c5
            · exact absurd (OMA.Erdos1052Mod7.step128mod7' (by rw [← c5, ← off5]; exact e5) r5)
                (hnz (i+6) (by omega))
            · exact absurd (OMA.Erdos1052Mod7.step2048mod7' (by rw [← c5, ← off5]; exact e5) r5)
                (hnz (i+6) (by omega))
          · -- x = 4: the good case, chain (4, 3, 2, 5, 5, 3)
            have r1 : g (i+1) % 7 = 3 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E0, hx]
            have r2 : g (i+2) % 7 = 2 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E1, r1]
            have r3 : g (i+3) % 7 = 5 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E2, r2]
            have r4 : g (i+4) % 7 = 5 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E3, r3]
            have r5 : g (i+5) % 7 = 3 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E4, r4]
            exact Or.inr ⟨hM0, hx, r1, r2, r3, r4, r5⟩
          · -- x = 5: chain (5, 5, 3, 2, 6, 0), zero at i+5
            have r1 : g (i+1) % 7 = 5 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E0, hx]
            have r2 : g (i+2) % 7 = 3 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E1, r1]
            have r3 : g (i+3) % 7 = 2 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E2, r2]
            have r4 : g (i+4) % 7 = 6 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E3, r3]
            have r5 : g (i+5) % 7 = 0 := by
              rw [OMA.Erdos1052Mod7.step128mod7 E4, r4]
            exact absurd r5 (hnz (i+5) (by omega))
          · -- x = 6: zero at i+1
            have r1 : g (i+1) % 7 = 0 := by
              rw [OMA.Erdos1052Mod7.step2048mod7 E0, hx]
            exact absurd r1 (hnz (i+1) (by omega))
        · exact absurd (c3.trans c4.symm) h4
    · -- c1 : M (i+1) = 2048 contradicts M i = 2048
      exact absurd (hM0.trans c1.symm) h1
