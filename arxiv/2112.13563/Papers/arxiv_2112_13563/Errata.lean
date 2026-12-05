/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soon-Mo Jung, "Extension of isometries in
   real Hilbert spaces", arXiv:2112.13563 (v1), https://arxiv.org/abs/2112.13563. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13563.FiniteDimApp

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2112.13563v1`

This module formalizes concrete Lean 4 counterexamples on genuine `MaSpace a ha` and
`EuclideanSpace ℝ (Fin 2)` carriers satisfying every standing assumption of Soon-Mo Jung,
*"Extension of isometries in real Hilbert spaces"* (`arXiv:2112.13563v1`), documenting why each
repaired theorem in the formalization supplies an explicit coordinate-product closure assumption
(`IsCoordProd` / `IsCoordProdFin`).

## Main declarations

* `Papers.arxiv_2112_13563.diagTwoPointSet_subset_unitCube`,
  `Papers.arxiv_2112_13563.errata_lem_doolset`: refutation of the unguarded $(\Rightarrow)$
  direction of Lemma 3.2 (`lem:doolset`) on the bounded nontrivial diagonal two-point set
  `{0, e₀ + e₁} ⊆ [0, 1]^ℕ ∩ M_a`.
* `Papers.arxiv_2112_13563.errata_thm_3_7`: refutation of the unguarded series characterization
  in Theorem 6.2 (`thm:3.7`) on `{0, e₀ + e₁}`.
* `Papers.arxiv_2112_13563.errata_lem_8_1`: refutation of unguarded completeness in Lemma 8.1
  (`lem:8.1`) on `E₁ = E₂ = {0, e₀ + e₁}` with `f = id`.
* `Papers.arxiv_2112_13563.errata_thm_3_17`: refutation of the unguarded whole-space extension
  statement in Theorem 8.3 (`thm:3.17`) on `E₁ = E₂ = {0, e₀ + e₁}`, covering `Λ = ∅`, strict
  intermediate `Λ = {0}`, and `Λ = Set.univ`.
* `Papers.arxiv_2112_13563.errata_geomHalfWeight_counterexamples`: simultaneous instantiation of
  all four infinite-dimensional counterexamples on `WeightedLp.geomHalfWeight` with
  `Summable (fun i ↦ WeightedLp.geomHalfWeight i ^ 2)`.
* `Papers.arxiv_2112_13563.diagTwoPointSetFin2`,
  `Papers.arxiv_2112_13563.errata_thm_9_1`: refutation of the unguarded finite-dimensional
  extension statement in Theorem 9.1 (`thm:9.1`) in `EuclideanSpace ℝ (Fin 2)`, covering
  `Λ = ∅`, `Λ = {0}`, and `Λ = Finset.univ`.

## Source correspondence

* `main.tex` (`arXiv:2112.13563v1`):
  - `lem:doolset` (`lines 544–580`): `errata_lem_doolset`
  - `thm:3.7` (`lines 2002–2109`): `errata_thm_3_7`
  - `lem:8.1` (`lines 3057–3150`): `errata_lem_8_1`
  - `thm:3.17` (`lines 3325–3588`): `errata_thm_3_17`
  - `thm:9.1` (`lines 3662–3683`): `errata_thm_9_1`

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context and prose discussion.
-/

@[expose] public noncomputable section

open Filter Set SequenceSpace
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2112_13563

section InfiniteDimCounterexamples

variable {a : ℕ → ℝ} {ha : ∀ i, 0 < a i}

/-- The diagonal two-point set `diagTwoPointSet a ha = {0, e₀ + e₁}` lies inside the Hilbert
cube `unitCube a ha`. -/
theorem diagTwoPointSet_subset_unitCube : diagTwoPointSet a ha ⊆ unitCube a ha := by
  rintro x (rfl | rfl) i
  · exact ⟨le_rfl, zero_le_one⟩
  · rw [WeightedLp.add_apply, basisVec_apply, basisVec_apply]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · rcases eq_or_ne i 1 with rfl | hi1
      · simp
      · simp [hi0, hi1]

/-- Helper: `e₀ + e₁ ∈ diagTwoPointSet a ha`. -/
private lemma diagTwoPoint_mem_diagTwoPointSet :
    basisVec a ha 0 + basisVec a ha 1 ∈ diagTwoPointSet a ha :=
  Set.mem_insert_of_mem _ rfl

/-- Helper: `0 ∉ indexSet (diagTwoPointSet a ha)`. -/
private lemma zero_notMem_indexSet_diagTwoPointSet :
    (0 : ℕ) ∉ indexSet (diagTwoPointSet a ha) := by
  rintro ⟨x, hx, α, hα, hx'⟩
  rcases hx with rfl | rfl
  · rcases hx' with hx0 | hx1
    · have hc0 := congrArg (fun z : MaSpace a ha ↦ z 0) hx0
      simp only [zero_add, WeightedLp.smul_apply, basisVec_apply, ite_true, smul_eq_mul,
        mul_one, WeightedLp.zero_apply] at hc0
      exact hα hc0
    · have hc1 := congrArg (fun z : MaSpace a ha ↦ z 1) hx1
      simp only [zero_add, WeightedLp.smul_apply, WeightedLp.add_apply, basisVec_apply,
        show (1 : ℕ) ≠ 0 by decide, ite_false, smul_eq_mul, mul_zero, ite_true] at hc1
      linarith
  · rcases hx' with hx0 | hx1
    · have hc1 := congrArg (fun z : MaSpace a ha ↦ z 1) hx0
      simp only [WeightedLp.add_apply, WeightedLp.smul_apply, basisVec_apply,
        show (1 : ℕ) ≠ 0 by decide, ite_false, zero_add, smul_eq_mul, mul_zero, add_zero,
        ite_true, WeightedLp.zero_apply] at hc1
      linarith
    · have hsmul : α • basisVec a ha 0 = 0 := add_eq_left.mp hx1
      have hc0 := congrArg (fun z : MaSpace a ha ↦ z 0) hsmul
      simp only [WeightedLp.smul_apply, basisVec_apply, ite_true, smul_eq_mul, mul_one,
        WeightedLp.zero_apply] at hc0
      exact hα hc0

/-- For `E = diagTwoPointSet a ha = {0, e₀ + e₁}` (bounded, nontrivial, contained in
`unitCube a ha`, with `0 ∈ E`), we have `0 ∉ indexSet E`, yet `e₀ + e₁ ∈ genSpan E 0` has
`0`-th coordinate `1 ≠ 0`, refuting the unguarded forward coordinate-characterization equivalence.
-/
theorem errata_lem_doolset :
    (0 : MaSpace a ha) ∈ diagTwoPointSet a ha ∧
      diagTwoPointSet a ha ⊆ unitCube a ha ∧
      Bornology.IsBounded (diagTwoPointSet a ha) ∧
      (diagTwoPointSet a ha).Nontrivial ∧
      (0 : ℕ) ∉ indexSet (diagTwoPointSet a ha) ∧
      (basisVec a ha 0 + basisVec a ha 1) ∈ genSpan (diagTwoPointSet a ha) 0 ∧
      (basisVec a ha 0 + basisVec a ha 1) 0 ≠ (0 : MaSpace a ha) 0 ∧
      ¬ ((0 : ℕ) ∉ indexSet (diagTwoPointSet a ha) ↔
        ∀ x ∈ genSpan (diagTwoPointSet a ha) 0, x 0 = (0 : MaSpace a ha) 0) := by
  have hmem_gs : basisVec a ha 0 + basisVec a ha 1 ∈ genSpan (diagTwoPointSet a ha) 0 :=
    subset_genSpan zero_mem_diagTwoPointSet diagTwoPoint_mem_diagTwoPointSet
  have hneq : (basisVec a ha 0 + basisVec a ha 1) 0 ≠ (0 : MaSpace a ha) 0 := by
    simp [WeightedLp.add_apply, WeightedLp.zero_apply, basisVec_apply]
  refine ⟨zero_mem_diagTwoPointSet, diagTwoPointSet_subset_unitCube,
    isBounded_diagTwoPointSet, nontrivial_diagTwoPointSet,
    zero_notMem_indexSet_diagTwoPointSet, hmem_gs, hneq, ?_⟩
  intro hiff
  exact hneq (hiff.mp zero_notMem_indexSet_diagTwoPointSet _ hmem_gs)

/-- On `E = diagTwoPointSet a ha = {0, e₀ + e₁}` (bounded, nontrivial, contained in
`unitCube a ha`, with `0 ∈ E`), `indexSet (genSpanTwo E 0) = ∅`, so the unguarded series
inclusion for `genSpanTwo E 0` fails. -/
theorem errata_thm_3_7 :
    (0 : MaSpace a ha) ∈ diagTwoPointSet a ha ∧
      diagTwoPointSet a ha ⊆ unitCube a ha ∧
      Bornology.IsBounded (diagTwoPointSet a ha) ∧
      (diagTwoPointSet a ha).Nontrivial ∧
      indexSet (genSpanTwo (diagTwoPointSet a ha) 0) = ∅ ∧
      ¬ genSpanTwo (diagTwoPointSet a ha) 0 ⊆
        {u : MaSpace a ha | ∃ α : ℕ → ℝ,
          HasSum (fun i ↦ @ite _ (i ∈ indexSet (genSpanTwo (diagTwoPointSet a ha) 0))
            (Classical.propDecidable _) (α i • basisVec a ha i) 0) (u - 0)} :=
  ⟨zero_mem_diagTwoPointSet, diagTwoPointSet_subset_unitCube, isBounded_diagTwoPointSet,
    nontrivial_diagTwoPointSet, indexSet_genSpanTwo_diagTwoPointSet,
    not_genSpanTwo_subset_series_diagTwoPointSet.1⟩

/-- On `E₁ = E₂ = diagTwoPointSet a ha = {0, e₀ + e₁}` with `p = 0`, `f = id`, and
`q = id 0 = 0`, every boundedness, nontriviality, and isometry hypothesis holds, yet
`e₀ + e₁ ∈ genSpanTwoSubmodule E₂ 0 _` is nonzero and orthogonal to all vectors of the empty index
family `indexSet (genSpanTwo E₁ 0) = ∅`, so the orthogonal complement of its span is not `⊥`. -/
theorem errata_lem_8_1 :
    let E := diagTwoPointSet a ha
    let hp : (0 : MaSpace a ha) ∈ E := zero_mem_diagTwoPointSet
    let hf : IsDaIsometry E E id := ⟨Set.mapsTo_id _, fun _ _ _ _ ↦ rfl⟩
    E ⊆ unitCube a ha ∧
      Bornology.IsBounded E ∧
      E.Nontrivial ∧
      Set.SurjOn id E E ∧
      (∃ v : genSpanTwoSubmodule E (id 0) (hf.1 hp), v ≠ 0 ∧
        ∀ i : indexSet (genSpanTwo E 0),
          ⟪v.1, (a i.1)⁻¹ • (translation (-id 0) ∘ extTwo E 0 id ∘ translation 0)
            (basisVec a ha i.1)⟫_ℝ = 0) ∧
      (Submodule.span ℝ (Set.range (fun i : indexSet (genSpanTwo E 0) ↦
        (⟨(a i.1)⁻¹ • (translation (-id 0) ∘ extTwo E 0 id ∘ translation 0)
            (basisVec a ha i.1),
          extTwo_translated_basisVec_mem_genSpanTwoSubmodule hp hf (Set.surjOn_id _)
            i.2⟩ : genSpanTwoSubmodule E (id 0) (hf.1 hp)))))ᗮ ≠ ⊥ := by
  intro E hp hf
  have hv_mem : basisVec a ha 0 + basisVec a ha 1 ∈
      genSpanTwoSubmodule E (id 0) (hf.1 hp) := by
    rw [mem_genSpanTwoSubmodule_iff, id_eq, zero_add]
    exact subset_genSpanTwo zero_mem_diagTwoPointSet diagTwoPoint_mem_diagTwoPointSet
  let v : genSpanTwoSubmodule E (id 0) (hf.1 hp) := ⟨basisVec a ha 0 + basisVec a ha 1, hv_mem⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have hc := congrArg (fun z : genSpanTwoSubmodule E (id 0) (hf.1 hp) ↦ z.1 0) h0
    simp only [v, ZeroMemClass.coe_zero, WeightedLp.zero_apply, WeightedLp.add_apply,
      basisVec_apply, ite_true, show (0 : ℕ) ≠ 1 by decide, ite_false, add_zero] at hc
    exact one_ne_zero hc
  have hv_orth : ∀ i : indexSet (genSpanTwo E 0),
      ⟪v.1, (a i.1)⁻¹ • (translation (-id 0) ∘ extTwo E 0 id ∘ translation 0)
        (basisVec a ha i.1)⟫_ℝ = 0 := by
    rintro ⟨i, hi⟩
    rw [indexSet_genSpanTwo_diagTwoPointSet] at hi
    exact False.elim hi
  refine ⟨diagTwoPointSet_subset_unitCube, isBounded_diagTwoPointSet, nontrivial_diagTwoPointSet,
    Set.surjOn_id _, ⟨v, hv_ne, hv_orth⟩, ?_⟩
  intro hbot
  have hv_in : v ∈ (Submodule.span ℝ (Set.range (fun i : indexSet (genSpanTwo E 0) ↦
      (⟨(a i.1)⁻¹ • (translation (-id 0) ∘ extTwo E 0 id ∘ translation 0)
          (basisVec a ha i.1),
        extTwo_translated_basisVec_mem_genSpanTwoSubmodule hp hf (Set.surjOn_id _)
          i.2⟩ : genSpanTwoSubmodule E (id 0) (hf.1 hp)))))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      rw [Submodule.coe_inner, real_inner_comm]
      exact hv_orth i
    | zero => exact inner_zero_left v
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [hbot, Submodule.mem_bot] at hv_in
  exact hv_ne hv_in

/-- Helper evaluating `wholeSpaceExt Λ 0 0 (fun i ↦ -basisVec a ha i) (e₀ + e₁)`. -/
private lemma wholeSpaceExt_neg_basis_diagTwoPoint (Λ : Set ℕ) :
    wholeSpaceExt Λ (0 : MaSpace a ha) 0 (fun i ↦ -basisVec a ha i)
        (basisVec a ha 0 + basisVec a ha 1) =
      -(@ite _ ((0 : ℕ) ∈ Λ) (Classical.propDecidable _) (basisVec a ha 0) 0 +
        @ite _ ((1 : ℕ) ∈ Λ) (Classical.propDecidable _) (basisVec a ha 1) 0) := by
  classical
  let f : ℕ → MaSpace a ha := fun k ↦
    @ite _ (k ∈ Λ) (Classical.propDecidable _)
      (⟪(basisVec a ha 0 + basisVec a ha 1) - 0, orthonormalBasisVec a ha k⟫_ℝ •
        ((a k)⁻¹ • (-basisVec a ha k)))
      0
  have hinner : ∀ k : ℕ, ⟪(basisVec a ha 0 + basisVec a ha 1) - 0, orthonormalBasisVec a ha k⟫_ℝ =
      a k * ((if k = 0 then (1 : ℝ) else 0) + if k = 1 then (1 : ℝ) else 0) := by
    intro k
    rw [sub_zero, inner_orthonormalBasisVec_right, WeightedLp.add_apply, basisVec_apply,
      basisVec_apply]
  have hf0 : f 0 = @ite _ ((0 : ℕ) ∈ Λ) (Classical.propDecidable _) (-basisVec a ha 0) 0 := by
    dsimp only [f]
    split_ifs with h0
    · rw [hinner 0]
      simp only [ite_true, show (0 : ℕ) ≠ 1 by decide, ite_false, add_zero, mul_one,
        smul_neg, smul_smul, mul_inv_cancel₀ (ha 0).ne', one_smul]
    · rfl
  have hf1 : f 1 = @ite _ ((1 : ℕ) ∈ Λ) (Classical.propDecidable _) (-basisVec a ha 1) 0 := by
    dsimp only [f]
    split_ifs with h1
    · rw [hinner 1]
      simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true, zero_add, mul_one,
        smul_neg, smul_smul, mul_inv_cancel₀ (ha 1).ne', one_smul]
    · rfl
  have hf_ge : ∀ k ∉ ({0, 1} : Finset ℕ), f k = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := fun h ↦ hk (h ▸ Finset.mem_insert_self _ _)
    have hk1 : k ≠ 1 := fun h ↦ hk (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
    dsimp only [f]
    split_ifs
    · rw [hinner k]
      simp [hk0, hk1]
    · rfl
  rw [wholeSpaceExt_def, zero_add]
  have htsum : (∑' k : ℕ, f k) = ∑ k ∈ ({0, 1} : Finset ℕ), f k := tsum_eq_sum hf_ge
  change (∑' k : ℕ, f k) = _
  rw [htsum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hf0, hf1]
  split_ifs <;> abel

/-- On `E₁ = E₂ = diagTwoPointSet a ha = {0, e₀ + e₁}` with `p = 0`, `q = 0`, `f = id`, and
`e' i = -basisVec a ha i`, every unguarded whole-space extension hypothesis holds (for any positive
weight `a`, including square-summable weights) across `Λ = ∅`, strict intermediate `Λ = {0}`, and
`Λ = Set.univ`, yet `wholeSpaceExt Λ 0 0 e'` fails to extend `extTwo E₁ 0 id` and `id` at
`e₀ + e₁`. -/
theorem errata_thm_3_17 :
    let E := diagTwoPointSet a ha
    let e' : ℕ → MaSpace a ha := fun i ↦ -basisVec a ha i
    (0 : MaSpace a ha) ∈ E ∧
      E ⊆ unitCube a ha ∧
      Bornology.IsBounded E ∧
      E.Nontrivial ∧
      IsDaIsometry E E id ∧
      Set.SurjOn id E E ∧
      (Set.univ \ indexSet (genSpanTwo E 0)).Nonempty ∧
      (∀ Λ : Set ℕ,
        indexSet (genSpanTwo E 0) ⊆ Λ ∧
        Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1) ∧
        (∀ i ∈ indexSet (genSpanTwo E 0),
          e' i = (translation (-id 0) ∘ extTwo E 0 id ∘ translation 0) (basisVec a ha i))) ∧
      (∅ ⊂ ({0} : Set ℕ) ∧ ({0} : Set ℕ) ⊂ Set.univ) ∧
      (∀ Λ ∈ ({∅, {0}, Set.univ} : Set (Set ℕ)),
        wholeSpaceExt Λ 0 (id (0 : MaSpace a ha)) e' (basisVec a ha 0 + basisVec a ha 1) ≠
          extTwo E 0 id (basisVec a ha 0 + basisVec a ha 1) ∧
        wholeSpaceExt Λ 0 (id (0 : MaSpace a ha)) e' (basisVec a ha 0 + basisVec a ha 1) ≠
          id (basisVec a ha 0 + basisVec a ha 1)) := by
  intro E e'
  have hf : IsDaIsometry E E id := ⟨Set.mapsTo_id _, fun _ _ _ _ ↦ rfl⟩
  have hcompl : (Set.univ \ indexSet (genSpanTwo E 0)).Nonempty := by
    rw [indexSet_genSpanTwo_diagTwoPointSet]
    exact ⟨0, Set.mem_sdiff_of_mem (Set.mem_univ _) (Set.notMem_empty _)⟩
  have hhyps : ∀ Λ : Set ℕ,
      indexSet (genSpanTwo E 0) ⊆ Λ ∧
      Orthonormal ℝ (fun i : Λ ↦ (a i.1)⁻¹ • e' i.1) ∧
      (∀ i ∈ indexSet (genSpanTwo E 0),
        e' i = (translation (-id 0) ∘ extTwo E 0 id ∘ translation 0) (basisVec a ha i)) := by
    intro Λ
    refine ⟨?_, ?_, ?_⟩
    · rw [indexSet_genSpanTwo_diagTwoPointSet]
      exact Set.empty_subset _
    · rw [orthonormal_iff_ite]
      intro i j
      have hi : (a i.1)⁻¹ • e' i.1 = -orthonormalBasisVec a ha i.1 := by
        simp [e', orthonormalBasisVec_eq_smul]
      have hj : (a j.1)⁻¹ • e' j.1 = -orthonormalBasisVec a ha j.1 := by
        simp [e', orthonormalBasisVec_eq_smul]
      rw [hi, hj, inner_neg_neg]
      have h0 := (orthonormal_iff_ite.mp (@orthonormal_orthonormalBasisVec a ha)) i.1 j.1
      simpa [Subtype.ext_iff] using h0
    · intro i hi
      rw [indexSet_genSpanTwo_diagTwoPointSet] at hi
      exact False.elim hi
  have hstrict : (∅ ⊂ ({0} : Set ℕ) ∧ ({0} : Set ℕ) ⊂ Set.univ) := by
    refine ⟨⟨Set.empty_subset _, fun h ↦ ?_⟩, ⟨Set.subset_univ _, fun h ↦ ?_⟩⟩
    · have h0 : (0 : ℕ) ∈ (∅ : Set ℕ) := h (Set.mem_singleton 0)
      exact h0
    · have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := h (Set.mem_univ 1)
      simp at h1
  refine ⟨zero_mem_diagTwoPointSet, diagTwoPointSet_subset_unitCube, isBounded_diagTwoPointSet,
    nontrivial_diagTwoPointSet, hf, Set.surjOn_id _, hcompl, hhyps, hstrict, ?_⟩
  have hext : extTwo E 0 id (basisVec a ha 0 + basisVec a ha 1) =
      basisVec a ha 0 + basisVec a ha 1 := by
    simpa only [id_eq] using
      extTwo_apply_of_mem zero_mem_diagTwoPointSet hf.2 diagTwoPoint_mem_diagTwoPointSet
  intro Λ hΛ
  have hne_id : wholeSpaceExt Λ 0 0 e' (basisVec a ha 0 + basisVec a ha 1) ≠
      basisVec a ha 0 + basisVec a ha 1 := by
    rw [wholeSpaceExt_neg_basis_diagTwoPoint Λ]
    intro heq
    have hc0 := congrArg (fun z : MaSpace a ha ↦ z 0) heq
    rcases hΛ with rfl | rfl | rfl
    · simp only [Set.mem_empty_iff_false, ite_false, add_zero, neg_zero, WeightedLp.zero_apply,
        WeightedLp.add_apply, basisVec_apply, ite_true, show (0 : ℕ) ≠ 1 by decide] at hc0
      linarith
    · simp only [Set.mem_singleton_iff, ite_true, show (1 : ℕ) ≠ 0 by decide,
        show (0 : ℕ) ≠ 1 by decide, ite_false, add_zero, WeightedLp.neg_apply,
        WeightedLp.add_apply, basisVec_apply] at hc0
      linarith
    · simp only [Set.mem_univ, ite_true, WeightedLp.neg_apply, WeightedLp.add_apply,
        basisVec_apply, show (0 : ℕ) ≠ 1 by decide, ite_false, add_zero] at hc0
      linarith
  refine ⟨?_, ?_⟩
  · simpa only [id_eq, hext] using hne_id
  · simpa only [id_eq] using hne_id

/-- Simultaneous instantiation of all four infinite-dimensional counterexamples on the
square-summable positive weight `WeightedLp.geomHalfWeight`. -/
theorem errata_geomHalfWeight_counterexamples :
    Summable (fun i ↦ WeightedLp.geomHalfWeight i ^ 2) ∧
      (∀ i, 0 < WeightedLp.geomHalfWeight i) ∧
      ((0 : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) ∈
          diagTwoPointSet WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos ∧
        diagTwoPointSet WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos ⊆
          unitCube WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos ∧
        Bornology.IsBounded
          (diagTwoPointSet WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) ∧
        (diagTwoPointSet WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos).Nontrivial) ∧
      ¬ ((0 : ℕ) ∉ indexSet
          (diagTwoPointSet WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) ↔
        ∀ x ∈ genSpan (diagTwoPointSet WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) 0,
          x 0 = (0 : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) 0) ∧
      ¬ genSpanTwo (diagTwoPointSet WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) 0 ⊆
        {u : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos | ∃ α : ℕ → ℝ,
          HasSum (fun i ↦ @ite _ (i ∈ indexSet (genSpanTwo
              (diagTwoPointSet WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) 0))
            (Classical.propDecidable _)
            (α i • basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos i) 0)
            (u - 0)} ∧
      (let E := diagTwoPointSet WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos
       let hp : (0 : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos) ∈ E :=
         zero_mem_diagTwoPointSet
       let hf : IsDaIsometry E E id := ⟨Set.mapsTo_id _, fun _ _ _ _ ↦ rfl⟩
       (Submodule.span ℝ (Set.range (fun i : indexSet (genSpanTwo E 0) ↦
         (⟨(WeightedLp.geomHalfWeight i.1)⁻¹ •
             (translation (-id 0) ∘ extTwo E 0 id ∘ translation 0)
               (basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos i.1),
           extTwo_translated_basisVec_mem_genSpanTwoSubmodule hp hf (Set.surjOn_id _)
             i.2⟩ : genSpanTwoSubmodule E (id 0) (hf.1 hp)))))ᗮ ≠ ⊥) ∧
      (∀ Λ ∈ ({∅, {0}, Set.univ} : Set (Set ℕ)),
        wholeSpaceExt Λ 0
            (id (0 : MaSpace WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos))
            (fun i ↦ -basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos i)
            (basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos 0 +
              basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos 1) ≠
          id (basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos 0 +
            basisVec WeightedLp.geomHalfWeight WeightedLp.geomHalfWeight_pos 1)) :=
  ⟨WeightedLp.summable_geomHalfWeight_sq,
    WeightedLp.geomHalfWeight_pos,
    ⟨zero_mem_diagTwoPointSet, diagTwoPointSet_subset_unitCube,
      isBounded_diagTwoPointSet, nontrivial_diagTwoPointSet⟩,
    errata_lem_doolset.2.2.2.2.2.2.2,
    errata_thm_3_7.2.2.2.2.2,
    errata_lem_8_1.2.2.2.2.2,
    fun Λ hΛ ↦ (errata_thm_3_17.2.2.2.2.2.2.2.2.2 Λ hΛ).2⟩

end InfiniteDimCounterexamples

section FiniteDimCounterexample

/-- Two-dimensional bounded diagonal two-point set `{0, e₀ + e₁} ⊆ [0, 1]^2` in
`EuclideanSpace ℝ (Fin 2)`. -/
def diagTwoPointSetFin2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}

/-- Membership of `0` in `diagTwoPointSetFin2`. -/
theorem zero_mem_diagTwoPointSetFin2 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ diagTwoPointSetFin2 :=
  Set.mem_insert _ _

/-- `diagTwoPointSetFin2` lies in `unitCubeFin 2`. -/
theorem diagTwoPointSetFin2_subset_unitCubeFin : diagTwoPointSetFin2 ⊆ unitCubeFin 2 := by
  rintro x (rfl | rfl) i
  · exact ⟨le_rfl, zero_le_one⟩
  · fin_cases i <;> simp

/-- `diagTwoPointSetFin2` is bounded and nontrivial. -/
theorem isBounded_and_nontrivial_diagTwoPointSetFin2 :
    Bornology.IsBounded diagTwoPointSetFin2 ∧ diagTwoPointSetFin2.Nontrivial := by
  refine ⟨((Set.finite_singleton _).insert _).isBounded,
    ⟨0, zero_mem_diagTwoPointSetFin2,
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      Set.mem_insert_of_mem _ rfl, fun h ↦ ?_⟩⟩
  have hc0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  simp at hc0

/-- Image of `diagTwoPointSetFin2` under `finEmb 2` is `diagTwoPointSet`. -/
private lemma finEmb_image_diagTwoPointSetFin2 :
    finEmb 2 (finExtendWeight_pos 2) (finExtendWeight_eq_one 2) '' diagTwoPointSetFin2 =
      diagTwoPointSet (finExtendWeight 2) (finExtendWeight_pos 2) := by
  let emb := finEmb 2 (finExtendWeight_pos 2) (finExtendWeight_eq_one 2)
  ext z
  constructor
  · rintro ⟨x, (rfl | rfl), rfl⟩
    · rw [map_zero]
      exact zero_mem_diagTwoPointSet
    · rw [map_add, finEmb_single, finEmb_single]
      exact diagTwoPoint_mem_diagTwoPointSet
  · rintro (rfl | rfl)
    · exact ⟨0, zero_mem_diagTwoPointSetFin2, emb.map_zero⟩
    · refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ), Set.mem_insert_of_mem _ rfl, ?_⟩
      rw [map_add, finEmb_single, finEmb_single]
      rfl

/-- `indexSetFin (genSpanTwoFin diagTwoPointSetFin2 0) = ∅`. -/
private lemma indexSetFin_genSpanTwoFin_diagTwoPointSetFin2 :
    indexSetFin (genSpanTwoFin diagTwoPointSetFin2 0) = ∅ := by
  ext i
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hi
  have hmem : (i.1 : ℕ) ∈ indexSet
      (finEmb 2 (finExtendWeight_pos 2) (finExtendWeight_eq_one 2) ''
        genSpanTwoFin diagTwoPointSetFin2 0) := by
    rw [indexSet_finEmb_image]
    exact ⟨i, hi, rfl⟩
  rw [finEmb_image_genSpanTwoFin, finEmb_image_diagTwoPointSetFin2, map_zero,
    indexSet_genSpanTwo_diagTwoPointSet] at hmem
  exact hmem

/-- On `E₁ = E₂ = diagTwoPointSetFin2 = {0, e₀ + e₁} ⊆ [0, 1]^2` in `EuclideanSpace ℝ (Fin 2)`
with `p = 0`, `q = 0`, `f = id`, and `e' i = -EuclideanSpace.single i (1 : ℝ)`, every unguarded
finite-dimensional extension hypothesis holds across `Λ = ∅`, strict intermediate `Λ = {0}`, and
`Λ = Finset.univ`, yet `wholeSpaceExtFin Λ 0 0 e'` fails to extend `extTwoFin E₁ 0 id` and `id`
at `e₀ + e₁`. -/
theorem errata_thm_9_1 :
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let E := diagTwoPointSetFin2
    let e' : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ -EuclideanSpace.single i (1 : ℝ)
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ E ∧
      E ⊆ unitCubeFin 2 ∧
      Bornology.IsBounded E ∧
      E.Nontrivial ∧
      IsEucIsometry E E id ∧
      Set.SurjOn id E E ∧
      indexSetFin (genSpanTwoFin E 0) = ∅ ∧
      (∀ Λ : Finset (Fin 2),
        indexSetFin (genSpanTwoFin E 0) ⊆ (Λ : Set (Fin 2)) ∧
        Orthonormal ℝ (fun i : Λ ↦ e' i.1) ∧
        (∀ i ∈ indexSetFin (genSpanTwoFin E 0),
          e' i = (translationFin (-id (0 : EuclideanSpace ℝ (Fin 2))) ∘
            extTwoFin E 0 id ∘ translationFin 0) (EuclideanSpace.single i (1 : ℝ)))) ∧
      ((∅ : Finset (Fin 2)) ⊂ {0} ∧ ({0} : Finset (Fin 2)) ⊂ Finset.univ) ∧
      (∀ Λ ∈ ({∅, {0}, Finset.univ} : Finset (Finset (Fin 2))),
        wholeSpaceExtFin Λ 0 (id (0 : EuclideanSpace ℝ (Fin 2))) e' (e₀ + e₁) ≠
          extTwoFin E 0 id (e₀ + e₁) ∧
        wholeSpaceExtFin Λ 0 (id (0 : EuclideanSpace ℝ (Fin 2))) e' (e₀ + e₁) ≠ id (e₀ + e₁)) := by
  intro e₀ e₁ E e'
  have hiso : IsEucIsometry E E id := ⟨Set.mapsTo_id _, fun _ _ _ _ ↦ rfl⟩
  have hhyps : ∀ Λ : Finset (Fin 2),
      indexSetFin (genSpanTwoFin E 0) ⊆ (Λ : Set (Fin 2)) ∧
      Orthonormal ℝ (fun i : Λ ↦ e' i.1) ∧
      (∀ i ∈ indexSetFin (genSpanTwoFin E 0),
        e' i = (translationFin (-id (0 : EuclideanSpace ℝ (Fin 2))) ∘
          extTwoFin E 0 id ∘ translationFin 0) (EuclideanSpace.single i (1 : ℝ))) := by
    intro Λ
    refine ⟨?_, ?_, ?_⟩
    · rw [indexSetFin_genSpanTwoFin_diagTwoPointSetFin2]
      exact Set.empty_subset _
    · rw [orthonormal_iff_ite]
      intro i j
      simp only [e', inner_neg_neg, EuclideanSpace.inner_single_left]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro i hi
      rw [indexSetFin_genSpanTwoFin_diagTwoPointSetFin2] at hi
      exact False.elim hi
  have hstrict : ((∅ : Finset (Fin 2)) ⊂ {0} ∧ ({0} : Finset (Fin 2)) ⊂ Finset.univ) := by
    refine ⟨⟨Finset.empty_subset _, fun h ↦ ?_⟩, ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
    · have h0 : (0 : Fin 2) ∈ (∅ : Finset (Fin 2)) := h (Finset.mem_singleton_self 0)
      exact Finset.notMem_empty 0 h0
    · have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h (Finset.mem_univ 1)
      simp at h1
  have hext : extTwoFin E 0 id (e₀ + e₁) = e₀ + e₁ := by
    let emb := finEmb 2 (finExtendWeight_pos 2) (finExtendWeight_eq_one 2)
    have hmem_span : e₀ + e₁ ∈ genSpanTwoFin E 0 := by
      have hM : emb (e₀ + e₁) ∈ genSpanTwo (emb '' E) (emb 0) :=
        subset_genSpanTwo (⟨0, zero_mem_diagTwoPointSetFin2, rfl⟩ : emb 0 ∈ emb '' E)
          ⟨e₀ + e₁, Set.mem_insert_of_mem _ rfl, rfl⟩
      rw [← finEmb_image_genSpanTwoFin] at hM
      obtain ⟨w, hw, hweq⟩ := hM
      rwa [← emb.injective hweq]
    have hid : emb (extTwoFin E 0 id (e₀ + e₁)) = emb (e₀ + e₁) := by
      rw [finEmb_extTwoFin (finExtendWeight_pos 2) (finExtendWeight_eq_one 2)
        zero_mem_diagTwoPointSetFin2 hiso.2 hmem_span]
      have h1 : emb (e₀ + e₁) ∈ emb '' E :=
        ⟨e₀ + e₁, Set.mem_insert_of_mem _ rfl, rfl⟩
      rw [extTwo_apply_of_mem (⟨0, zero_mem_diagTwoPointSetFin2, rfl⟩ : emb 0 ∈ emb '' E)
        ((isDaIsometryOn_finEmb_iff _ _ _ _).mpr hiso.2) h1]
      dsimp only [Function.comp_def, id_eq, emb]
      rw [finProj_finEmb]
    exact emb.injective hid
  refine ⟨zero_mem_diagTwoPointSetFin2, diagTwoPointSetFin2_subset_unitCubeFin,
    isBounded_and_nontrivial_diagTwoPointSetFin2.1,
    isBounded_and_nontrivial_diagTwoPointSetFin2.2, hiso, Set.surjOn_id _,
    indexSetFin_genSpanTwoFin_diagTwoPointSetFin2, hhyps, hstrict, ?_⟩
  intro Λ hΛ
  have hne_id : wholeSpaceExtFin Λ 0 0 e' (e₀ + e₁) ≠ e₀ + e₁ := by
    intro heq
    have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    rw [wholeSpaceExtFin_def, zero_add, sub_zero] at hc0
    rcases Finset.mem_insert.mp hΛ with rfl | hΛ'
    · simp only [Finset.sum_empty, PiLp.zero_apply] at hc0
      simp only [e₀, e₁, PiLp.add_apply, PiLp.single_apply, Fin.isValue] at hc0
      norm_num at hc0
    · rcases Finset.mem_insert.mp hΛ' with rfl | hΛ''
      · simp only [Finset.sum_singleton, inner_add_left, EuclideanSpace.inner_single_right,
          PiLp.smul_apply, smul_eq_mul, e', e₀, e₁, PiLp.add_apply, PiLp.neg_apply,
          PiLp.single_apply, Fin.isValue] at hc0
        norm_num at hc0
      · rw [Finset.mem_singleton.mp hΛ''] at hc0
        simp only [Fin.sum_univ_two, inner_add_left, EuclideanSpace.inner_single_right,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e', e₀, e₁, PiLp.neg_apply,
          PiLp.single_apply, Fin.isValue] at hc0
        norm_num at hc0
  refine ⟨?_, ?_⟩
  · simpa only [id_eq, hext] using hne_id
  · simpa only [id_eq] using hne_id

end FiniteDimCounterexample

end Papers.arxiv_2112_13563
