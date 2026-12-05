module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Lluis Godo, Paula
   Menchón, Ricardo O. Rodriguez, "Algebras and relational frames for G\"{o}del modal logic and
   some of its extensions", arXiv:2110.02528, https://arxiv.org/abs/2110.02528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02528.Defs
public import Papers.arxiv_2110_02528.SeparatingExamples
public import Mathlib.Order.Fin.Basic

import Mathlib.Tactic.FinCases

/-!
# Counterexample Witnesses for Statement Discrepancies (`arXiv:2110.02528`)

This module formalizes five finite counterexamples on canonical Gödel algebras and forest frames
satisfying all standing hypotheses of Flaminio, Godo, Menchón, and Rodriguez, *Algebras and
relational frames for Gödel modal logic and some of its extensions* (`arXiv:2110.02528`). All
proofs are checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. On `Fin 2` with `box _ = ⊤` and `diamond _ = ⊥` (`erratum1Algebra`), the principal prime
   filter `↑⊤` has empty `diamondPreimage`, which fails `IsCoFilter`
   (`erratum_propBasic_not_isCoFilter`).
2. On `FigFSnotD`, the canonical relations `canonicalBoxRel`, `canonicalDiamondRel`, and
   `canonicalRel` swap the positions of `pfZ = ↑c` and `pfK = ↑d` relative to the listed pair
   sets (`erratum_figFSnotD_boxRel_discrepancy`, `erratum_figFSnotD_diamondRel_discrepancy`,
   `erratum_figFSnotD_rel_discrepancy`).
3. On `(Fin 2, erratum3Rel)` (`IsFSForestFrame`), the canonical relation on the complex algebra
   `LowerSet (Fin 2)` is universal, preventing a frame isomorphism (`erratum_fsp1_not_iso`).
4. On `(Fin 2, erratum4Rel)` (`IsCJForestFrame`), the relation
   `erratum4RelPrime = (erratum4Rel ∘r (· ≥ ·)) ⊓ (erratum4Rel ∘r (· ≤ ·))` fails `(FS2)`
   (`erratum_cjp2_iii_not_fs2`).
5. On `(Fin 3, erratum5Rel)` (`IsFSDForestFrame`), the prime filter corresponding to `1` becomes
   self-related in the canonical frame of `LowerSet (Fin 3)`, preventing a frame isomorphism
   (`erratum_fsd_not_iso`).

## Main declarations

- `Papers.arxiv_2110_02528.erratum1Algebra`, `Papers.arxiv_2110_02528.erratum1_isGodelAlgebra`,
  `Papers.arxiv_2110_02528.erratum_propBasic_not_isCoFilter`
- `Papers.arxiv_2110_02528.erratum_figFSnotD_boxRel_discrepancy`,
  `Papers.arxiv_2110_02528.erratum_figFSnotD_diamondRel_discrepancy`,
  `Papers.arxiv_2110_02528.erratum_figFSnotD_rel_discrepancy`
- `Papers.arxiv_2110_02528.erratum3Rel`, `Papers.arxiv_2110_02528.erratum3Rel_isFSForestFrame`,
  `Papers.arxiv_2110_02528.erratum3_canonicalRel_all`,
  `Papers.arxiv_2110_02528.erratum_fsp1_not_iso`
- `Papers.arxiv_2110_02528.erratum4Rel`, `Papers.arxiv_2110_02528.erratum4Rel_isCJForestFrame`,
  `Papers.arxiv_2110_02528.erratum4RelPrime`, `Papers.arxiv_2110_02528.erratum_cjp2_iii_not_fs2`
- `Papers.arxiv_2110_02528.erratum5Rel`,
  `Papers.arxiv_2110_02528.erratum5Rel_isFSDForestFrame`,
  `Papers.arxiv_2110_02528.erratum5_canonicalRel_one_one`,
  `Papers.arxiv_2110_02528.erratum_fsd_not_iso`

## Source correspondence

- `Capitulov2_6.tex` (`arXiv:2110.02528`, lines 1–2158):
  - Section 3 (``, line 277): `erratum1Algebra`,
    `erratum_propBasic_not_isCoFilter`.
  - Section 5 (``, lines 1354–1366): `erratum_figFSnotD_boxRel_discrepancy`,
    `erratum_figFSnotD_diamondRel_discrepancy`, `erratum_figFSnotD_rel_discrepancy`.
  - Section 6 (``, line 1472): `erratum3Rel`, `erratum3Rel_isFSForestFrame`,
    `erratum_fsp1_not_iso`.
  - Section 6 (``, line 1628): `erratum4Rel`, `erratum4Rel_isCJForestFrame`,
    `erratum4RelPrime`, `erratum_cjp2_iii_not_fs2`.
  - Section 6 (line 1753): `erratum5Rel`, `erratum5Rel_isFSDForestFrame`,
    `erratum_fsd_not_iso`.
-/

@[expose] public section

namespace Papers.arxiv_2110_02528

open HeytingAlgebra HeytingModalAlgebra

private lemma exists_fin2_iff {p : Fin 2 → Prop} : (∃ x : Fin 2, p x) ↔ p 0 ∨ p 1 :=
  ⟨fun ⟨x, hx⟩ ↦ by fin_cases x <;> [exact Or.inl hx; exact Or.inr hx],
    fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩)⟩

private lemma exists_fin3_iff {p : Fin 3 → Prop} :
    (∃ x : Fin 3, p x) ↔ p 0 ∨ p 1 ∨ p 2 :=
  ⟨fun ⟨x, hx⟩ ↦ by
      fin_cases x <;> [exact Or.inl hx; exact Or.inr (Or.inl hx); exact Or.inr (Or.inr hx)],
    fun h ↦ by rcases h with h0 | h1 | h2 <;> exact ⟨_, ‹_›⟩⟩

private lemma orderIso_fin3_eq_id (φ : Fin 3 ≃o Fin 3) (x : Fin 3) : φ x = x := by
  have h01 : (φ 0).val < (φ 1).val := φ.lt_iff_lt.mpr (by decide)
  have h12 : (φ 1).val < (φ 2).val := φ.lt_iff_lt.mpr (by decide)
  have hlt2 : (φ 2).val < 3 := (φ 2).isLt
  have h0 : φ 0 = 0 := Fin.ext (by omega)
  have h1 : φ 1 = 1 := Fin.ext (by omega)
  have h2 : φ 2 = 2 := Fin.ext (by omega)
  fin_cases x
  · exact h0
  · exact h1
  · exact h2

/-! ### Witness 1: empty diamond preimage of a prime filter on `Fin 2` -/

/-- Two-element Heyting modal algebra on `Fin 2` with constant necessity `⊤` and constant
possibility `⊥`. -/
@[instance_reducible]
def erratum1Algebra : HeytingModalAlgebra (Fin 2) where
  toHeytingAlgebra := inferInstance
  box := fun _ ↦ ⊤
  diamond := fun _ ↦ ⊥
  box_top := rfl
  box_inf _ _ := rfl
  diamond_bot := rfl
  diamond_sup _ _ := rfl

/-- Necessity in `erratum1Algebra` maps every element to `⊤`. -/
@[simp, grind =]
lemma erratum1Algebra_box (a : Fin 2) :
    @HeytingModalAlgebra.box (Fin 2) erratum1Algebra a = ⊤ := rfl

/-- Possibility in `erratum1Algebra` maps every element to `⊥`. -/
@[simp, grind =]
lemma erratum1Algebra_diamond (a : Fin 2) :
    @HeytingModalAlgebra.diamond (Fin 2) erratum1Algebra a = ⊥ := rfl

/-- The two-element chain `Fin 2` satisfies prelinearity (`IsGodelAlgebra`). -/
theorem erratum1_isGodelAlgebra : HeytingAlgebra.IsGodelAlgebra (Fin 2) :=
  HeytingAlgebra.isGodelAlgebra_of_total le_total

/-- On `Fin 2` equipped with `erratum1Algebra`, the principal filter `↑⊤` is prime yet has empty
`diamondPreimage`, which therefore fails `IsCoFilter`. -/
theorem erratum_propBasic_not_isCoFilter :
    let P : Order.PFilter (Fin 2) := Order.PFilter.principal (⊤ : Fin 2)
    P.IsPrime ∧
      @diamondPreimage (Fin 2) erratum1Algebra (P : Set (Fin 2)) = ∅ ∧
      ¬ IsCoFilter (Fin 2) (@diamondPreimage (Fin 2) erratum1Algebra (P : Set (Fin 2))) := by
  let P : Order.PFilter (Fin 2) := Order.PFilter.principal (⊤ : Fin 2)
  have hTopSupIrred : SupIrred (⊤ : Fin 2) :=
    ⟨fun h ↦ absurd (h (by decide : (0 : Fin 2) ≤ ⊤)) (by decide),
      fun b c h ↦ by revert b c h; decide⟩
  have hPrime : P.IsPrime := Order.PFilter.isPrime_principal_of_supIrred hTopSupIrred
  have hEmpty : @diamondPreimage (Fin 2) erratum1Algebra (P : Set (Fin 2)) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hmem : (⊥ : Fin 2) ∈ P := (@mem_diamondPreimage_iff (Fin 2) erratum1Algebra _ x).mp hx
    exact absurd (Order.PFilter.mem_principal.mp hmem) (by decide)
  refine ⟨hPrime, hEmpty, fun hcof ↦ ?_⟩
  rw [hEmpty, isCoFilter_iff] at hcof
  exact Set.not_nonempty_empty hcof.1

/-! ### Witness 2: canonical relation discrepancies on `FigFSnotD` -/

/-- In `FigFSnotD`, `canonicalBoxRel` omits `(pfY, pfZ)` and includes `(pfY, pfK)` under
`pfZ = ↑c` and `pfK = ↑d`. -/
theorem erratum_figFSnotD_boxRel_discrepancy :
    ¬ canonicalBoxRel FigFSnotD FigFSnotD.pfY FigFSnotD.pfZ ∧
      canonicalBoxRel FigFSnotD FigFSnotD.pfY FigFSnotD.pfK := by
  rw [FigFSnotD.canonicalBoxRel_iff, FigFSnotD.canonicalBoxRel_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    FigFSnotD.pfX_ne_pfY.symm, FigFSnotD.pfX_ne_pfZ.symm, FigFSnotD.pfX_ne_pfK.symm,
    FigFSnotD.pfY_ne_pfZ, FigFSnotD.pfY_ne_pfZ.symm, FigFSnotD.pfY_ne_pfK,
    FigFSnotD.pfY_ne_pfK.symm, FigFSnotD.pfZ_ne_pfK]
  decide

/-- In `FigFSnotD`, `canonicalDiamondRel` omits `(pfK, pfK)` and includes `(pfZ, pfZ)` under
`pfZ = ↑c` and `pfK = ↑d`. -/
theorem erratum_figFSnotD_diamondRel_discrepancy :
    ¬ canonicalDiamondRel FigFSnotD FigFSnotD.pfK FigFSnotD.pfK ∧
      canonicalDiamondRel FigFSnotD FigFSnotD.pfZ FigFSnotD.pfZ := by
  rw [FigFSnotD.canonicalDiamondRel_iff, FigFSnotD.canonicalDiamondRel_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    FigFSnotD.pfX_ne_pfZ.symm, FigFSnotD.pfX_ne_pfK.symm, FigFSnotD.pfY_ne_pfZ.symm,
    FigFSnotD.pfY_ne_pfK.symm, FigFSnotD.pfZ_ne_pfK, FigFSnotD.pfZ_ne_pfK.symm]
  decide

/-- In `FigFSnotD`, `canonicalRel` omits `(pfY, pfZ)` and includes `(pfY, pfK)` under
`pfZ = ↑c` and `pfK = ↑d`. -/
theorem erratum_figFSnotD_rel_discrepancy :
    ¬ canonicalRel FigFSnotD FigFSnotD.pfY FigFSnotD.pfZ ∧
      canonicalRel FigFSnotD FigFSnotD.pfY FigFSnotD.pfK := by
  rw [FigFSnotD.canonicalRel_iff, FigFSnotD.canonicalRel_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    FigFSnotD.pfX_ne_pfY.symm, FigFSnotD.pfX_ne_pfZ.symm, FigFSnotD.pfX_ne_pfK.symm,
    FigFSnotD.pfY_ne_pfZ, FigFSnotD.pfY_ne_pfZ.symm, FigFSnotD.pfY_ne_pfK.symm,
    FigFSnotD.pfZ_ne_pfK]
  decide

/-! ### Witness 3: non-isomorphic canonical frame of a two-element FS-forest frame -/

/-- Accessibility relation on `Fin 2` relating every pair except `(1, 1)`. -/
def erratum3Rel (x y : Fin 2) : Prop := ¬ (x = 1 ∧ y = 1)

/-- Membership characterization for `erratum3Rel`. -/
@[simp, grind =]
lemma erratum3Rel_iff {x y : Fin 2} : erratum3Rel x y ↔ ¬ (x = 1 ∧ y = 1) := Iff.rfl

/-- `erratum3Rel` satisfies condition `(FS1)` on `Fin 2`. -/
theorem erratum3Rel_hasFS1 : HasFS1 erratum3Rel := by
  intro x y h
  rw [relComp_iff, exists_fin2_iff] at h ⊢
  simp only [erratum3Rel_iff] at h ⊢
  revert x y h
  decide

/-- `erratum3Rel` satisfies condition `(FS2)` on `Fin 2`. -/
theorem erratum3Rel_hasFS2 : HasFS2 erratum3Rel := by
  intro x y _
  exact ⟨0, Fin.zero_le x, fun h ↦ absurd h.1 (by decide)⟩

/-- `(Fin 2, erratum3Rel)` is an FS-forest frame. -/
theorem erratum3Rel_isFSForestFrame : IsFSForestFrame (Fin 2) erratum3Rel :=
  ⟨Order.IsForestPoset.of_linearOrder (Fin 2), erratum3Rel_hasFS1, erratum3Rel_hasFS2⟩

/-- The composition `(· ≥ ·) ∘r erratum3Rel` is the universal relation on `Fin 2`. -/
theorem erratum3_geRel_comp_eq_top (x y : Fin 2) : ((· ≥ ·) ∘r erratum3Rel) x y :=
  ⟨0, Fin.zero_le x, fun h ↦ absurd h.1 (by decide)⟩

/-- The canonical single accessibility relation induced by `erratum3Rel` on `LowerSet (Fin 2)`
is universal on prime filters. -/
theorem erratum3_canonicalRel_all (P Q : (HeytingSpectrum (LowerSet (Fin 2)))ᵒᵈ) :
    @canonicalRel (LowerSet (Fin 2))
      (complexHeytingModalAlgebra (hasP1_geRel_comp erratum3Rel)
        erratum3Rel_isFSForestFrame.2.1) P Q := by
  let inst := complexHeytingModalAlgebra (hasP1_geRel_comp erratum3Rel)
    erratum3Rel_isFSForestFrame.2.1
  rw [canonicalRel_iff, canonicalBoxRel_iff, canonicalDiamondRel_iff]
  refine ⟨fun u huP ↦ ?_, fun v hvQ ↦ ?_⟩
  · by_cases huTop : u = ⊤
    · exact huTop ▸ (OrderDual.ofDual Q).top_mem
    · exfalso
      have hBot : @HeytingModalAlgebra.box (LowerSet (Fin 2)) inst u = ⊥ := by
        ext x
        refine ⟨fun hx ↦ ?_, False.elim⟩
        exfalso
        apply huTop
        ext y
        exact ⟨fun _ ↦ LowerSet.mem_top, fun _ ↦ hx y (erratum3_geRel_comp_eq_top x y)⟩
      rw [hBot] at huP
      exact (OrderDual.ofDual P).bot_notMem huP
  · have hvTop : @HeytingModalAlgebra.diamond (LowerSet (Fin 2)) inst v = ⊤ := by
      ext x
      refine ⟨fun _ ↦ LowerSet.mem_top, fun _ ↦ ?_⟩
      have hvNeBot : v ≠ ⊥ := fun h ↦ (OrderDual.ofDual Q).bot_notMem (h ▸ hvQ)
      have h0 : (0 : Fin 2) ∈ v := by
        by_contra h0Not
        apply hvNeBot
        ext y
        exact ⟨fun hy ↦ absurd (v.lower (Fin.zero_le y) hy) h0Not, False.elim⟩
      exact ⟨0, h0, fun h ↦ absurd h.2 (by decide)⟩
    rw [hvTop]
    exact (OrderDual.ofDual P).top_mem

/-- The finite FS-forest frame `(Fin 2, erratum3Rel)` is not isomorphic to the canonical frame of
its complex FS-algebra `LowerSet (Fin 2)`. -/
theorem erratum_fsp1_not_iso :
    ¬ Nonempty (RelFrameIso erratum3Rel
      (@canonicalRel (LowerSet (Fin 2))
        (complexHeytingModalAlgebra (hasP1_geRel_comp erratum3Rel)
          erratum3Rel_isFSForestFrame.2.1))) := by
  rintro ⟨e⟩
  have h11 : erratum3Rel 1 1 := (e.map_acc_iff).mp (erratum3_canonicalRel_all (e 1) (e 1))
  exact h11 ⟨rfl, rfl⟩

/-! ### Witness 4: failure of `(FS2)` for `R'` on a two-element CJ-forest frame -/

/-- Accessibility relation on `Fin 2` relating every element exclusively to `1`. -/
def erratum4Rel (_ y : Fin 2) : Prop := y = 1

/-- Membership characterization for `erratum4Rel`. -/
@[simp, grind =]
lemma erratum4Rel_iff {x y : Fin 2} : erratum4Rel x y ↔ y = 1 := Iff.rfl

/-- `erratum4Rel` satisfies condition `(CJ1)` on `Fin 2`. -/
theorem erratum4Rel_hasCJ1 : HasCJ1 erratum4Rel := by
  intro x y h
  rw [relComp_iff, exists_fin2_iff] at h ⊢
  simp only [erratum4Rel_iff] at h ⊢
  revert x y h
  decide

/-- `erratum4Rel` satisfies condition `(CJ2)` on `Fin 2`. -/
theorem erratum4Rel_hasCJ2 : HasCJ2 erratum4Rel := by
  intro x y h
  rw [relComp_iff, exists_fin2_iff] at h ⊢
  simp only [ge_iff_le, erratum4Rel_iff] at h ⊢
  revert x y h
  decide

/-- `(Fin 2, erratum4Rel)` is a CJ-forest frame. -/
theorem erratum4Rel_isCJForestFrame : IsCJForestFrame (Fin 2) erratum4Rel :=
  ⟨Order.IsForestPoset.of_linearOrder (Fin 2), erratum4Rel_hasCJ1, erratum4Rel_hasCJ2⟩

/-- The intersected closure `(erratum4Rel ∘r (· ≥ ·)) ⊓ (erratum4Rel ∘r (· ≤ ·))` on `Fin 2`. -/
def erratum4RelPrime : Fin 2 → Fin 2 → Prop :=
  (erratum4Rel ∘r (· ≥ ·)) ⊓ (erratum4Rel ∘r (· ≤ ·))

/-- Membership characterization for `erratum4RelPrime`. -/
@[simp, grind =]
lemma erratum4RelPrime_iff {x y : Fin 2} : erratum4RelPrime x y ↔ y = 1 := by
  change ((erratum4Rel ∘r (· ≥ ·)) x y ∧ (erratum4Rel ∘r (· ≤ ·)) x y) ↔ y = 1
  simp only [relComp_iff, ge_iff_le, exists_fin2_iff, erratum4Rel_iff]
  revert x y
  decide

/-- On the CJ-forest frame `(Fin 2, erratum4Rel)`, `erratum4RelPrime` fails condition `(FS2)`. -/
theorem erratum_cjp2_iii_not_fs2 : ¬ HasFS2 erratum4RelPrime := by
  intro h
  obtain ⟨z, _, hz⟩ := h 1 0 ⟨1, erratum4RelPrime_iff.mpr rfl, Fin.zero_le 1⟩
  exact absurd (erratum4RelPrime_iff.mp hz) (by decide)

/-! ### Witness 5: non-isomorphic canonical frame of a three-element FSD-forest frame -/

/-- Accessibility relation `{(0, 0), (0, 1), (1, 0), (1, 2), (2, 2)}` on `Fin 3`. -/
def erratum5Rel (x y : Fin 3) : Prop :=
  (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 2)

/-- Decidability of `erratum5Rel`. -/
instance instDecidableRelErratum5Rel : DecidableRel erratum5Rel := fun x y ↦
  inferInstanceAs (Decidable
    ((x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 2)))

/-- Membership characterization for `erratum5Rel`. -/
@[simp, grind =]
lemma erratum5Rel_iff {x y : Fin 3} :
    erratum5Rel x y ↔
      (x, y) ∈ ([(0, 0), (0, 1), (1, 0), (1, 2), (2, 2)] : List (Fin 3 × Fin 3)) := by
  revert x y
  decide

/-- `erratum5Rel` satisfies condition `(FS1)` on `Fin 3`. -/
theorem erratum5Rel_hasFS1 : HasFS1 erratum5Rel := by
  intro x y h
  rw [relComp_iff, exists_fin3_iff] at h ⊢
  revert x y h
  decide

/-- `erratum5Rel` satisfies condition `(FS2)` on `Fin 3`. -/
theorem erratum5Rel_hasFS2 : HasFS2 erratum5Rel := by
  intro x y h
  rw [relComp_iff, exists_fin3_iff] at h ⊢
  simp only [ge_iff_le] at h ⊢
  revert x y h
  decide

/-- `erratum5Rel` satisfies condition `(CJ2)` on `Fin 3`. -/
theorem erratum5Rel_hasCJ2 : HasCJ2 erratum5Rel := by
  intro x y h
  rw [relComp_iff, exists_fin3_iff] at h ⊢
  simp only [ge_iff_le] at h ⊢
  revert x y h
  decide

/-- `(Fin 3, erratum5Rel)` is an FSD-forest frame. -/
theorem erratum5Rel_isFSDForestFrame : IsFSDForestFrame (Fin 3) erratum5Rel :=
  ⟨Order.IsForestPoset.of_linearOrder (Fin 3),
    erratum5Rel_hasFS1, erratum5Rel_hasFS2, erratum5Rel_hasCJ2⟩

/-- In the canonical frame of the complex algebra of `(Fin 3, erratum5Rel)`, the prime filter
corresponding to `1` is self-related. -/
theorem erratum5_canonicalRel_one_one :
    @canonicalRel (LowerSet (Fin 3))
      (complexHeytingModalAlgebra
        (hasCJ2_iff_hasP1.mp erratum5Rel_isFSDForestFrame.2.2.2)
        (hasFS1_iff_hasP2.mp erratum5Rel_isFSDForestFrame.2.1))
      (LowerSet.toSpectrumDual 1) (LowerSet.toSpectrumDual 1) := by
  let _ : HeytingModalAlgebra (LowerSet (Fin 3)) := complexHeytingModalAlgebra
    (hasCJ2_iff_hasP1.mp erratum5Rel_isFSDForestFrame.2.2.2)
    (hasFS1_iff_hasP2.mp erratum5Rel_isFSDForestFrame.2.1)
  rw [canonicalRel_iff, canonicalBoxRel_iff, canonicalDiamondRel_iff]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [LowerSet.mem_toSpectrumDual_iff]
    rw [LowerSet.mem_toSpectrumDual_iff] at hu
    have h2 : (2 : Fin 3) ∈ u := hu 2 (by decide)
    exact u.lower (by decide : (1 : Fin 3) ≤ 2) h2
  · rw [LowerSet.mem_toSpectrumDual_iff]
    rw [LowerSet.mem_toSpectrumDual_iff] at hv
    exact ⟨0, v.lower (Fin.zero_le 1) hv, by decide⟩

/-- The finite FSD-forest frame `(Fin 3, erratum5Rel)` is not isomorphic to the canonical frame
of its complex algebra `LowerSet (Fin 3)`. -/
theorem erratum_fsd_not_iso :
    ¬ Nonempty (RelFrameIso erratum5Rel
      (@canonicalRel (LowerSet (Fin 3))
        (complexHeytingModalAlgebra
          (hasCJ2_iff_hasP1.mp erratum5Rel_isFSDForestFrame.2.2.2)
          (hasFS1_iff_hasP2.mp erratum5Rel_isFSDForestFrame.2.1)))) := by
  rintro ⟨e⟩
  let φ : Fin 3 ≃o Fin 3 := e.toRelIso.trans (LowerSet.orderIsoSpectrumDual (Fin 3)).symm
  have hφ1 : φ 1 = 1 := orderIso_fin3_eq_id φ 1
  have he1 : e 1 = LowerSet.toSpectrumDual 1 := by
    calc
      e 1 = (LowerSet.orderIsoSpectrumDual (Fin 3)) (φ 1) :=
        ((LowerSet.orderIsoSpectrumDual (Fin 3)).apply_symm_apply (e 1)).symm
      _ = LowerSet.toSpectrumDual 1 := by rw [hφ1, LowerSet.orderIsoSpectrumDual_apply]
  have h11 : erratum5Rel 1 1 := (e.map_acc_iff).mp (by
    rw [he1]
    exact erratum5_canonicalRel_one_one)
  exact absurd h11 (by decide)

end Papers.arxiv_2110_02528
