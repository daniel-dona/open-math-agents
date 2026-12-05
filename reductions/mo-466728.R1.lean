import OMAStatements.S_mo_466728

-- Reduction mo-466728.R1 of Finite approximability of graphs with finitely many automorphisms
-- Credit: @daniel-dona
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split (verified sound by the derivation `main` below; everything is pinned to the single
-- universe `Type` = `Type 0`, which `main`'s countability hypothesis licenses via the transport
-- to ℕ done inside the derivation):
-- * H1 (the mathematical core): EPPA for one partial automorphism (Hrushovski, Combinatorica
--   1992; the argument HJRW cited on MathOverflow question 466728). For a finite set `F` of
--   vertices of a graph on `ℕ` and a permutation `φ` of `ℕ` that preserves adjacency, there is
--   a finite faithful extension whose automorphism agrees with `φ` on `{v ∈ F | φ v ∈ F}`. (Every
--   isomorphism between induced subgraphs of `K` extends to such a permutation of ℕ, so this is
--   exactly the single-partial-isometry extension statement. The adjacency hypothesis is
--   necessary: an automorphism of the extension agreeing with `φ` on `ι`-images forces `φ` to
--   preserve adjacency on `{v ∈ F | φ v ∈ F}`, so without it the statement is false — e.g. `K` =
--   the single edge `0 — 1`, `F = {0, 1, 2}`, `φ = Equiv.swap 1 2`.)
-- * H2 (assembly): per-automorphism extension gadgets for `F ⊆ ℕ` glue, along the shared copy of
--   `F`, into one finite graph with all `n` automorphisms and `V₀ : Type`.

namespace OMA.R_mo_466728_R1

/-- **EPPA for one partial automorphism** (Hrushovski 1992). For a graph `K` on `ℕ`, a finite
vertex set `F`, and a permutation `φ` of `ℕ` that preserves the adjacency of `K`, there is a
finite graph `K'`, a faithful embedding `ι` of `↥F` (adjacency on `F` preserved both ways), and
an automorphism `σ` of `K'` that agrees with `φ` at every `v ∈ F` with `φ v ∈ F`. The adjacency
hypothesis is necessary: faithfulness of `ι` and the automorphism property of `σ` force `φ` to
preserve adjacency on `{v ∈ F | φ v ∈ F}` (a permutation of ℕ need not do that). No relation
between the `σ`s for different `φ`s is needed anywhere downstream. -/
def H1 : Prop :=
  ∀ (K : SimpleGraph ℕ) (F : Finset ℕ) (φ : ℕ ≃ ℕ),
    (∀ a b : ℕ, K.Adj a b ↔ K.Adj (φ a) (φ b)) →
    ∃ (β : Type) (_ : Finite β) (K' : SimpleGraph β) (ι : ↥F ↪ β) (σ : K' ≃g K'),
      (∀ x y : ↥F, K.Adj ↑x ↑y ↔ K'.Adj (ι x) (ι y)) ∧
      (∀ v : ↥F, (h : φ ↑v ∈ F) → σ (ι v) = ι ⟨φ ↑v, h⟩)

/-- **Assembly.** Given, for each `i`, an extension gadget for the single partial map
`φ i ↾ {v ∈ F | φ i v ∈ F}` — a finite faithful extension `K'` of the graph on `ℕ` whose
automorphism `σ` moves `ι v` to `ι (φ i v)` whenever `φ i v ∈ F` — the finite approximation exists
with `V₀ : Type`. This is the gluing step: the gadgets share one copy of `F` (`ι`-identified),
edges between different gadgets' private parts are dropped, and each `σ` fixes the other gadgets'
private parts. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph ℕ) (F : Finset ℕ) (n : ℕ) (φ : Fin n → (G ≃g G)),
    (∀ i : Fin n, ∃ (β : Type) (_ : Finite β) (K' : SimpleGraph β) (ι : ↥F ↪ β) (σ : K' ≃g K'),
      (∀ x y : ↥F, G.Adj ↑x ↑y ↔ K'.Adj (ι x) (ι y)) ∧
      (∀ v : ↥F, (h : φ i ↑v ∈ F) → σ (ι v) = ι ⟨φ i ↑v, h⟩)) →
    ∃ (V₀ : Type) (_ : Finite V₀) (G₀ : SimpleGraph V₀) (ι : ↥F ↪ V₀) (ψ : Fin n → (G₀ ≃g G₀)),
      (∀ v₁ v₂ : ↥F, G.Adj ↑v₁ ↑v₂ ↔ G₀.Adj (ι v₁) (ι v₂)) ∧
      (∀ (i : Fin n) (v : ↥F) (h : φ i ↑v ∈ F), ψ i (ι v) = ι ⟨φ i ↑v, h⟩)

/-- The reduction is sound. Countability of `V` gives an injection `f : V → ℕ`; the whole problem
transports along `f` to a graph on `ℕ` (automorphisms included, extended by the identity off the
range of `f`), where H2 fed by H1 solves it, and the result transports back unchanged because the
transport preserves adjacency and the values of the partial maps. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_466728.main := by
  intro h1 h2 V _ G F n φ
  classical
  -- Transport `V` into `ℕ`.
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat V
  -- The transported graph on ℕ: two points are adjacent iff they are `f`-images of adjacent ones.
  set G' : SimpleGraph ℕ :=
    { Adj := fun a b => ∃ v w, f v = a ∧ f w = b ∧ G.Adj v w
      symm := ⟨fun {_a _b} h =>
        h.elim (fun v ⟨w, hv, hw, hadj⟩ => ⟨w, v, hw, hv, G.symm.symm v w hadj⟩)⟩
      loopless := ⟨fun {_a} h =>
        h.elim (fun v ⟨w, hv, hw, hadj⟩ => by
          have hvw : v = w := hf (hv.trans hw.symm)
          rw [hvw] at hadj
          exact G.loopless.irrefl w hadj)⟩ } with hG'
  have tGA : ∀ v w : V, G'.Adj (f v) (f w) ↔ G.Adj v w := by
    intro v w
    constructor
    · rintro ⟨v', w', hv', hw', h'⟩
      rw [hf hv', hf hw'] at h'
      exact h'
    · exact fun h => ⟨v, w, rfl, rfl, h⟩
  -- The transported automorphisms: act by `φ i` on the range of `f`, by the identity outside.
  set F' : Finset ℕ := F.image f with hF'
  have memF' : ∀ v : ↥F, f ↑v ∈ F' := fun v => Finset.mem_image.mpr ⟨↑v, v.2, rfl⟩
  set peF : Fin n → ℕ → ℕ :=
    fun i m => if h : ∃ v, f v = m then f ((φ i).toEquiv h.choose) else m with hpeF
  have hinj : ∀ i : Fin n, Function.Injective (peF i) := by
    intro i a b hab
    simp only [hpeF] at hab
    by_cases ha : ∃ v, f v = a
    · by_cases hb : ∃ v, f v = b
      · rw [dif_pos ha, dif_pos hb] at hab
        have hφ : (φ i).toEquiv ha.choose = (φ i).toEquiv hb.choose := hf hab
        have h2 : ha.choose = hb.choose := (φ i).toEquiv.injective hφ
        have h9 : a = b := by rw [← ha.choose_spec, ← hb.choose_spec, h2]
        exact h9
      · rw [dif_pos ha, dif_neg hb] at hab
        exact absurd ⟨(φ i).toEquiv ha.choose, hab⟩ hb
    · by_cases hb : ∃ v, f v = b
      · rw [dif_neg ha, dif_pos hb] at hab
        exact absurd ⟨(φ i).toEquiv hb.choose, hab.symm⟩ ha
      · rw [dif_neg ha, dif_neg hb] at hab
        exact hab
  have hsurj : ∀ i : Fin n, Function.Surjective (peF i) := by
    intro i b
    by_cases hb : ∃ v, f v = b
    · obtain ⟨v, rfl⟩ := hb
      refine ⟨f ((φ i).toEquiv.symm v), ?_⟩
      have hR : ∃ v', f v' = f ((φ i).toEquiv.symm v) := ⟨(φ i).toEquiv.symm v, rfl⟩
      simp only [hpeF]
      rw [dif_pos hR, hf hR.choose_spec, (φ i).toEquiv.apply_symm_apply]
    · exact ⟨b, dif_neg hb⟩
  set pe : Fin n → (ℕ ≃ ℕ) := fun i => Equiv.ofBijective (peF i) ⟨hinj i, hsurj i⟩ with hpe
  have hpeF_apply : ∀ (i : Fin n) (m : ℕ), pe i m = peF i m := fun i m => rfl
  have peval : ∀ (i : Fin n) (v : V), pe i (f v) = f (φ i (v : V)) := by
    intro i v
    have hF : ∃ v', f v' = f v := ⟨v, rfl⟩
    simp only [hpeF_apply i (f v), hpeF, dif_pos hF]
    rw [hf hF.choose_spec]
    rfl
  have pevalNeg : ∀ (i : Fin n) (m : ℕ), m ∉ Set.range f → pe i m = m := by
    intro i m hm
    simp only [hpeF_apply i m, hpeF, dif_neg (fun hv => hm (Set.mem_range.mpr hv))]
  have peAdj : ∀ (i : Fin n) (a b : ℕ), G'.Adj a b ↔ G'.Adj (pe i a) (pe i b) := by
    intro i a b
    by_cases ha : a ∈ Set.range f
    · obtain ⟨v, rfl⟩ := Set.mem_range.mp ha
      by_cases hb : b ∈ Set.range f
      · obtain ⟨w, rfl⟩ := Set.mem_range.mp hb
        have hFv : ∃ v', f v' = f v := ⟨v, rfl⟩
        have hFw : ∃ w', f w' = f w := ⟨w, rfl⟩
        simp only [hpeF_apply i (f v), hpeF, dif_pos hFv, hf hFv.choose_spec, hpeF_apply i (f w),
          hpeF, dif_pos hFw, hf hFw.choose_spec]
        rw [tGA v w, tGA ((φ i).toEquiv v) ((φ i).toEquiv w)]
        exact (φ i).map_rel_iff'.symm
      · rw [pevalNeg i b (fun hv => hb (Set.mem_range.mpr hv))]
        have hna : ¬ G'.Adj (f v) b := by
          rintro ⟨v', w', hv', hw', -⟩
          exact hb ⟨w', hw'⟩
        have hna' : ¬ G'.Adj (f ((φ i).toEquiv v)) b := by
          rintro ⟨v', w', hv', hw', -⟩
          exact hb ⟨w', hw'⟩
        have hFv : ∃ v', f v' = f v := ⟨v, rfl⟩
        have hpeval' : pe i (f v) = f ((φ i).toEquiv v) := by
          simp only [hpeF_apply i (f v), hpeF, dif_pos hFv]
          rw [hf hFv.choose_spec]
        rw [show pe i (f v) = f ((φ i).toEquiv v) from hpeval']
        exact ⟨fun h => absurd h hna, fun h => absurd h hna'⟩
    · rw [pevalNeg i a ha]
      have hna : ¬ G'.Adj a b := by
        rintro ⟨v', w', hv', _, _⟩
        exact ha ⟨v', hv'⟩
      have hna' : ¬ G'.Adj a (pe i b) := by
        rintro ⟨v', w', hv', _, _⟩
        exact ha ⟨v', hv'⟩
      exact ⟨fun h => absurd h hna, fun h => absurd h hna'⟩
  set φ' : Fin n → (G' ≃g G') := fun i => ⟨pe i, fun {a b} => (peAdj i a b).symm⟩ with hφ'
  -- Solve the transported problem with H2, whose per-`i` gadgets are exactly H1 applied to
  -- (G', F', pe i); `peAdj i` is exactly H1's adjacency hypothesis for the permutation `pe i`.
  obtain ⟨V₀, hV₀, G₀, ι', ψ', hadj', hcond2'⟩ :=
    h2 G' F' n φ' (fun i => h1 G' F' (pe i) (peAdj i))
  -- Transport the result back along `f`.
  refine ⟨V₀, hV₀, G₀,
    ⟨fun v => ι' ⟨f ↑v, memF' v⟩, fun v w hvw => Subtype.ext (hf (Subtype.ext_iff.1 (ι'.injective hvw)))⟩,
    ψ', ?_, ?_⟩
  · intro v₁ v₂
    constructor
    · intro h
      exact (hadj' ⟨f ↑v₁, memF' v₁⟩ ⟨f ↑v₂, memF' v₂⟩).mp ((tGA ↑v₁ ↑v₂).mpr h)
    · intro h
      exact (tGA ↑v₁ ↑v₂).mp ((hadj' ⟨f ↑v₁, memF' v₁⟩ ⟨f ↑v₂, memF' v₂⟩).mpr h)
  · intro i v h
    have hmem : f (φ i (v : V)) ∈ F' := memF' ⟨φ i (v : V), h⟩
    have hpe : φ' i (f (v : V)) = f (φ i (v : V)) := peval i (v : V)
    have hmem' : φ' i (f (v : V)) ∈ F' := by
      rw [hpe]
      exact hmem
    have key : ι' ⟨φ' i (f (v : V)), hmem'⟩ = ι' ⟨f (φ i (v : V)), hmem⟩ :=
      congrArg ι' (Subtype.ext hpe)
    have h2v := hcond2' i ⟨f (v : V), memF' v⟩ hmem'
    exact h2v.trans key

end OMA.R_mo_466728_R1
