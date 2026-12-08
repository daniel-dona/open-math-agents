import OMAReductions.R_opg_fractional_hadwiger_R1

/-!
# Fractional Hadwiger part (a) follows from Hadwiger's conjecture

The step targeted here is part (a) of the fractional Hadwiger conjecture
(Reed–Seymour; Harvey–Wood; Pedersen): `χ_f(G) ≤ had(G)` for every finite
simple graph `G`, where `had(G)` is the largest order of a complete minor.

* `H1` is Hadwiger's conjecture itself (Hadwiger 1943), the famous, independent,
  published open problem `χ(G) ≤ had(G)`. It is strictly stronger than the
  target: together with the classical inequality `χ_f(G) ≤ χ(G)` it yields
  `χ_f(G) ≤ had(G)`, while the target does not imply it (the fractional bound
  ignores complete-minor structure beyond what colourings see).
* `H2` is the classical inequality `χ_f(G) ≤ χ(G)`: an optimal proper colouring
  with `χ(G)` colours gives the fractional colouring that puts weight `1` on
  each colour class. It is strictly weaker than the target: it mentions no
  Hadwiger number at all.

`main` chains the two inequalities: `χ_f(G) ≤ χ(G) ≤ had(G)`.
-/

namespace OMA.R_opg_fractional_hadwiger_R1_H2_R1

open OMA.S_opg_fractional_hadwiger

/-- Hadwiger's conjecture (Hadwiger 1943): the chromatic number is at most the
largest order of a complete minor. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), chi G ≤ (had G : ℝ)

/-- The classical bound: the fractional chromatic number is at most the chromatic number. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), chif G ≤ chi G

theorem main : H1 → H2 → OMA.R_opg_fractional_hadwiger_R1.H2 := by
  intro hHadwiger hBridge
  exact fun V _ _ G => (hBridge V G).trans (hHadwiger V G)

end OMA.R_opg_fractional_hadwiger_R1_H2_R1