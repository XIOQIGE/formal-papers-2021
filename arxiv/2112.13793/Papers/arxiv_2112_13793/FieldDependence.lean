module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gubkin, "On unique tensor rank
   decomposition of 3-tensors", arXiv:2112.13793, https://arxiv.org/abs/2112.13793. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2112_13793.NecessaryCondition

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Field Dependence of Condition U and Condition W Counterexample (`arXiv:2112.13793`)

This module formalizes the Section 3 field-dependence example of Pavel Gubkin, *On unique tensor
rank decomposition of 3-tensors* (`main.tex`, `arXiv:2112.13793v1`,
eqs. (4)–(6), lines 385–408), together with the finite-field
sharpness counterexample to Section 1 Remark 2 on Condition W (lines 172–174):

1. Over `ZMod 2`, the binary family `a ⊗ a`, `b ⊗ b`, `(a + b) ⊗ (a + b)` satisfies the exact
   rank identity (eq. (4)), yielding Condition U, unique tensor rank decomposition, and tensor
   rank `3` for `a ⊗ a ⊗ a + b ⊗ b ⊗ b + c ⊗ (a + b) ⊗ (a + b)` (eq. (6)).
2. Over any characteristic-`2` field containing `ξ` with `ξ ^ 2 = ξ + 1` (in particular
   `GaloisField 2 2`), the combination `(1 + ξ) • (a ⊗ a) + b ⊗ b + ξ • ((a + b) ⊗ (a + b))`
   collapses to `(a + ξ • b) ⊗ (a + ξ • b)` (eq. (5)), falsifying Condition U and uniqueness
   of eq. (6) (via `isUniqueTensorRankDecomp_iff_isConditionU_of_finrank_eq`).
3. Over `ZMod 2`, Section 1 Remark 2 claiming without a field-size hypothesis that Condition W
   suffices in place of Condition U fails when `n - d₀ + 2 > |K|` (`n = 3`, `d₀ = 2`,
   `|ZMod 2| = 2`).

## Main declarations

- `Papers.arxiv_2112_13793.tmulRank_zmod2_example_eq_min`: binary rank formula (eq. (4)) over
  `ZMod 2`.
- `Papers.arxiv_2112_13793.char2_xi_tmul_comb_eq`,
  `Papers.arxiv_2112_13793.tmulRank_char2_xi_comb_eq_one`,
  `Papers.arxiv_2112_13793.exists_sq_eq_add_one_galoisField_two_two`: rank-`1` collapse
  (eq. (5)) over characteristic-`2` quadratic extensions and `GaloisField 2 2`.
- `Papers.arxiv_2112_13793.exampleThreeTuple`,
  `Papers.arxiv_2112_13793.exampleThreeTuple_def`,
  `Papers.arxiv_2112_13793.exampleThreeTuple_zero`,
  `Papers.arxiv_2112_13793.exampleThreeTuple_one`,
  `Papers.arxiv_2112_13793.exampleThreeTuple_two`: the 3-tensor family (eq. (6)).
- `Papers.arxiv_2112_13793.threeTensor_zmod2_isConditionU`,
  `Papers.arxiv_2112_13793.threeTensor_zmod2_isUniqueTensorRankDecomp`,
  `Papers.arxiv_2112_13793.threeTensor_zmod2_tensorRank_eq_three`,
  `Papers.arxiv_2112_13793.threeTensor_zmod2_fin3_isConditionU`,
  `Papers.arxiv_2112_13793.threeTensor_zmod2_fin3_isUniqueTensorRankDecomp`,
  `Papers.arxiv_2112_13793.threeTensor_zmod2_fin3_tensorRank_eq_three`: positive
  eq. (6) results over `ZMod 2` and `Fin 3 → ZMod 2`.
- `Papers.arxiv_2112_13793.threeTensor_char2_xi_not_isConditionU`,
  `Papers.arxiv_2112_13793.threeTensor_char2_xi_not_isUniqueTensorRankDecomp`,
  `Papers.arxiv_2112_13793.threeTensor_gf4_not_isConditionU`,
  `Papers.arxiv_2112_13793.threeTensor_gf4_not_isUniqueTensorRankDecomp`: negative
  eq. (6) results over characteristic-`2` fields with `ξ ^ 2 = ξ + 1` and
  `GaloisField 2 2`.
- `Papers.arxiv_2112_13793.isConditionW_not_isUnique_zmod2`: explicit `n = 3`, `d₀ = 2`
  counterexample over `ZMod 2` satisfying `IsConditionW` and mode-`0` nonvanishing/non-parallelism
  yet admitting two inequivalent rank-`3` decompositions.

## Source correspondence

From `main.tex` (`arXiv:2112.13793v1`):
- Section 3, Example (eqs. (4)–(6), lines 385–408):
  `tmulRank_zmod2_example_eq_min`, `char2_xi_tmul_comb_eq`, `tmulRank_char2_xi_comb_eq_one`,
  `exists_sq_eq_add_one_galoisField_two_two`, `exampleThreeTuple`,
  `threeTensor_zmod2_isConditionU`, `threeTensor_zmod2_isUniqueTensorRankDecomp`,
  `threeTensor_zmod2_tensorRank_eq_three`, `threeTensor_char2_xi_not_isConditionU`,
  `threeTensor_char2_xi_not_isUniqueTensorRankDecomp`, `threeTensor_gf4_not_isConditionU`,
  `threeTensor_gf4_not_isUniqueTensorRankDecomp`.
- Section 1, Remark 2 (lines 172–174): `isConditionW_not_isUnique_zmod2` (see
  `README.md#formalization-notes`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2112_13793

open PiTensorProduct

section Helpers

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  calc x + x
      = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • x := (add_smul _ _ _).symm
    _ = 0 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private lemma two_le_tmulRank_of_mem_range_dualEvalLeft {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {a b : V} (hli : LinearIndependent K ![a, b])
    {T : V ⊗[K] V}
    (ha : a ∈ LinearMap.range (TensorProduct.dualEvalLeft K V V T))
    (hb : b ∈ LinearMap.range (TensorProduct.dualEvalLeft K V V T)) :
    2 ≤ TensorProduct.tmulRank K V V T := by
  rw [TensorProduct.tmulRank_eq_finrank_range_dualEvalLeft]
  have hfin : FiniteDimensional K (LinearMap.range (TensorProduct.dualEvalLeft K V V T)) :=
    TensorProduct.finiteDimensional_range_dualEvalLeft T
  have hle : Submodule.span K (Set.range ![a, b]) ≤
      LinearMap.range (TensorProduct.dualEvalLeft K V V T) :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by fin_cases i <;> assumption)
  have hdim : Module.finrank K (Submodule.span K (Set.range ![a, b])) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact hdim ▸ Submodule.finrank_mono hle

private lemma tmulRank_eq_two_of_mem_range_dualEvalLeft {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {a b : V} (hli : LinearIndependent K ![a, b])
    {T : V ⊗[K] V} (hle : TensorProduct.tmulRank K V V T ≤ 2)
    (ha : a ∈ LinearMap.range (TensorProduct.dualEvalLeft K V V T))
    (hb : b ∈ LinearMap.range (TensorProduct.dualEvalLeft K V V T)) :
    TensorProduct.tmulRank K V V T = 2 :=
  le_antisymm hle (two_le_tmulRank_of_mem_range_dualEvalLeft hli ha hb)

private lemma linearIndependent_init_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {a b c : V} (hli : LinearIndependent K ![a, b, c]) :
    LinearIndependent K ![a, b] := by
  have hsub := hli.comp Fin.castSucc (Fin.castSucc_injective 2)
  convert hsub using 1
  ext i
  fin_cases i <;> rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

end Helpers

section Section3Example

/-- For linearly independent vectors `a, b` in a `ZMod 2`-vector space `V` and coefficients
`α : Fin 3 → ZMod 2`, the binary tensor rank of
`α 0 • (a ⊗ₜ a) + α 1 • (b ⊗ₜ b) + α 2 • ((a + b) ⊗ₜ (a + b))` equals `min {i | α i ≠ 0}.ncard 2`.
-/
theorem tmulRank_zmod2_example_eq_min {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {a b : V} (hli : LinearIndependent (ZMod 2) ![a, b]) (α : Fin 3 → ZMod 2) :
    TensorProduct.tmulRank (ZMod 2) V V
        (α 0 • (a ⊗ₜ[ZMod 2] a) + α 1 • (b ⊗ₜ[ZMod 2] b) +
          α 2 • ((a + b) ⊗ₜ[ZMod 2] (a + b))) =
      min {i : Fin 3 | α i ≠ 0}.ncard 2 := by
  obtain ⟨φ, hφ⟩ := hli.exists_dual_forall_apply_eq_ite
  have hφ00 : φ 0 a = 1 := by simpa using hφ 0 0
  have hφ01 : φ 0 b = 0 := by simpa using hφ 0 1
  have hφ10 : φ 1 a = 0 := by simpa using hφ 1 0
  have hφ11 : φ 1 b = 1 := by simpa using hφ 1 1
  have ha0 : a ≠ 0 := hli.ne_zero 0
  have hb0 : b ≠ 0 := hli.ne_zero 1
  have hab0 : a + b ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [hφ00, hφ01] using (congrArg (φ 0) h).symm)
  have hncard : {i : Fin 3 | α i ≠ 0}.ncard =
      (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [hncard]
  rcases zmod2_eq_zero_or_one (α 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (α 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (α 2) with h2 | h2
  · have hc : (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0).card = 0 := by
      rw [Finset.filter_eq_empty_iff.mpr (fun i _ ↦ by fin_cases i <;> simp [h0, h1, h2]),
        Finset.card_empty]
    simp [h0, h1, h2, hc]
  · have hc : (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0).card = 1 := by
      rw [show (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0) = {2} by
        ext i; fin_cases i <;> simp [h0, h1, h2]]
      simp
    simp only [h0, h1, h2, zero_smul, one_smul, zero_add, hc]
    exact tmulRank_tmul_eq_one_of_ne_zero hab0 hab0
  · have hc : (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0).card = 1 := by
      rw [show (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0) = {1} by
        ext i; fin_cases i <;> simp [h0, h1, h2]]
      simp
    simp only [h0, h1, h2, zero_smul, one_smul, zero_add, add_zero, hc]
    exact tmulRank_tmul_eq_one_of_ne_zero hb0 hb0
  · have hc : (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0).card = 2 := by
      rw [show (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0) = {1, 2} by
        ext i; fin_cases i <;> simp [h0, h1, h2]]
      decide
    simp only [h0, h1, h2, zero_smul, one_smul, zero_add, hc]
    have ha_mem : a ∈ LinearMap.range
        (TensorProduct.dualEvalLeft (ZMod 2) V V
          (b ⊗ₜ[ZMod 2] b + (a + b) ⊗ₜ[ZMod 2] (a + b))) := by
      refine ⟨φ 1, ?_⟩
      simp only [TensorProduct.dualEvalLeft_add, TensorProduct.dualEvalLeft_tmul,
        LinearMap.add_apply, map_add, hφ10, hφ11, zero_add, one_smul]
      rw [add_left_comm, zmod2_add_self, add_zero]
    have hab_mem : a + b ∈ LinearMap.range
        (TensorProduct.dualEvalLeft (ZMod 2) V V
          (b ⊗ₜ[ZMod 2] b + (a + b) ⊗ₜ[ZMod 2] (a + b))) :=
      ⟨φ 0, by simp [hφ00, hφ01]⟩
    have hb_mem : b ∈ LinearMap.range
        (TensorProduct.dualEvalLeft (ZMod 2) V V
          (b ⊗ₜ[ZMod 2] b + (a + b) ⊗ₜ[ZMod 2] (a + b))) := by
      have hmem := Submodule.add_mem _ ha_mem hab_mem
      rwa [← add_assoc, zmod2_add_self, zero_add] at hmem
    exact tmulRank_eq_two_of_mem_range_dualEvalLeft hli
      (TensorProduct.tmulRank_le_iff.mpr ⟨![b, a + b], ![b, a + b], by simp [Fin.sum_univ_two]⟩)
      ha_mem hb_mem
  · have hc : (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0).card = 1 := by
      rw [show (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0) = {0} by
        ext i; fin_cases i <;> simp [h0, h1, h2]]
      simp
    simp only [h0, h1, h2, zero_smul, one_smul, add_zero, hc]
    exact tmulRank_tmul_eq_one_of_ne_zero ha0 ha0
  · have hc : (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0).card = 2 := by
      rw [show (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0) = {0, 2} by
        ext i; fin_cases i <;> simp [h0, h1, h2]]
      decide
    simp only [h0, h1, h2, zero_smul, one_smul, add_zero, hc]
    have hb_mem : b ∈ LinearMap.range
        (TensorProduct.dualEvalLeft (ZMod 2) V V
          (a ⊗ₜ[ZMod 2] a + (a + b) ⊗ₜ[ZMod 2] (a + b))) := by
      refine ⟨φ 0, ?_⟩
      simp only [TensorProduct.dualEvalLeft_add, TensorProduct.dualEvalLeft_tmul,
        LinearMap.add_apply, map_add, hφ00, hφ01, add_zero, one_smul]
      rw [← add_assoc, zmod2_add_self, zero_add]
    have hab_mem : a + b ∈ LinearMap.range
        (TensorProduct.dualEvalLeft (ZMod 2) V V
          (a ⊗ₜ[ZMod 2] a + (a + b) ⊗ₜ[ZMod 2] (a + b))) :=
      ⟨φ 1, by simp [hφ10, hφ11]⟩
    have ha_mem : a ∈ LinearMap.range
        (TensorProduct.dualEvalLeft (ZMod 2) V V
          (a ⊗ₜ[ZMod 2] a + (a + b) ⊗ₜ[ZMod 2] (a + b))) := by
      have hmem := Submodule.add_mem _ hab_mem hb_mem
      rwa [add_assoc, zmod2_add_self, add_zero] at hmem
    exact tmulRank_eq_two_of_mem_range_dualEvalLeft hli
      (TensorProduct.tmulRank_le_iff.mpr ⟨![a, a + b], ![a, a + b], by simp [Fin.sum_univ_two]⟩)
      ha_mem hb_mem
  · have hc : (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0).card = 2 := by
      rw [show (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0) = {0, 1} by
        ext i; fin_cases i <;> simp [h0, h1, h2]]
      decide
    simp only [h0, h1, h2, zero_smul, one_smul, add_zero, hc]
    exact tmulRank_eq_two_of_mem_range_dualEvalLeft hli
      (TensorProduct.tmulRank_le_iff.mpr ⟨![a, b], ![a, b], by simp [Fin.sum_univ_two]⟩)
      ⟨φ 0, by simp [hφ00, hφ01]⟩ ⟨φ 1, by simp [hφ10, hφ11]⟩
  · have hc : (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0).card = 3 := by
      rw [show (Finset.univ.filter fun i : Fin 3 ↦ α i ≠ 0) = Finset.univ by
        ext i; fin_cases i <;> simp [h0, h1, h2]]
      decide
    simp only [h0, h1, h2, one_smul, hc]
    have hrewrite : a ⊗ₜ[ZMod 2] a + b ⊗ₜ[ZMod 2] b + (a + b) ⊗ₜ[ZMod 2] (a + b) =
        a ⊗ₜ[ZMod 2] b + b ⊗ₜ[ZMod 2] a := by
      calc a ⊗ₜ[ZMod 2] a + b ⊗ₜ[ZMod 2] b + (a + b) ⊗ₜ[ZMod 2] (a + b)
          = (a ⊗ₜ[ZMod 2] a + a ⊗ₜ[ZMod 2] a) + (b ⊗ₜ[ZMod 2] b + b ⊗ₜ[ZMod 2] b) +
              (a ⊗ₜ[ZMod 2] b + b ⊗ₜ[ZMod 2] a) := by
            simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
            abel
        _ = a ⊗ₜ[ZMod 2] b + b ⊗ₜ[ZMod 2] a := by
            rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]
    rw [hrewrite]
    exact tmulRank_eq_two_of_mem_range_dualEvalLeft hli
      (TensorProduct.tmulRank_le_iff.mpr ⟨![a, b], ![b, a], by simp [Fin.sum_univ_two]⟩)
      ⟨φ 1, by simp [hφ10, hφ11]⟩ ⟨φ 0, by simp [hφ00, hφ01]⟩

/-- Over any characteristic-`2` field `K` containing `ξ` with `ξ ^ 2 = ξ + 1`,
`(1 + ξ) • (a ⊗ₜ a) + b ⊗ₜ b + ξ • ((a + b) ⊗ₜ (a + b)) = (a + ξ • b) ⊗ₜ (a + ξ • b)`. -/
theorem char2_xi_tmul_comb_eq {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] {ξ : K} (hξ : ξ ^ 2 = ξ + 1) (a b : V) :
    (1 + ξ) • (a ⊗ₜ[K] a) + b ⊗ₜ[K] b + ξ • ((a + b) ⊗ₜ[K] (a + b)) =
      (a + ξ • b) ⊗ₜ[K] (a + ξ • b) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hadd_self : ∀ r : K, r + r = 0 := fun r ↦ by
    calc r + r = (2 : K) * r := (two_mul r).symm
      _ = 0 := by rw [h2, zero_mul]
  calc (1 + ξ) • (a ⊗ₜ[K] a) + b ⊗ₜ[K] b + ξ • ((a + b) ⊗ₜ[K] (a + b))
      = (1 + ξ + ξ) • (a ⊗ₜ[K] a) + (1 + ξ) • (b ⊗ₜ[K] b) +
          ξ • (a ⊗ₜ[K] b) + ξ • (b ⊗ₜ[K] a) := by
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, smul_add, add_smul, one_smul]
        abel
    _ = a ⊗ₜ[K] a + (ξ ^ 2) • (b ⊗ₜ[K] b) + ξ • (a ⊗ₜ[K] b) + ξ • (b ⊗ₜ[K] a) := by
        rw [add_assoc 1 ξ ξ, hadd_self ξ, add_zero, one_smul, add_comm 1 ξ, ← hξ]
    _ = (a + ξ • b) ⊗ₜ[K] (a + ξ • b) := by
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, smul_add, smul_smul, ← sq]
        abel_nf

/-- Over a characteristic-`2` field `K` with `ξ ^ 2 = ξ + 1` and linearly independent `a, b`, the
binary tensor `(1 + ξ) • (a ⊗ₜ a) + b ⊗ₜ b + ξ • ((a + b) ⊗ₜ (a + b))` has `tmulRank` equal
to `1`. -/
theorem tmulRank_char2_xi_comb_eq_one {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] {ξ : K} (hξ : ξ ^ 2 = ξ + 1) {a b : V}
    (hli : LinearIndependent K ![a, b]) :
    TensorProduct.tmulRank K V V
        ((1 + ξ) • (a ⊗ₜ[K] a) + b ⊗ₜ[K] b + ξ • ((a + b) ⊗ₜ[K] (a + b))) = 1 := by
  rw [char2_xi_tmul_comb_eq hξ a b]
  have hne : a + ξ • b ≠ 0 := fun h ↦ by
    have hc : ∑ i : Fin 2, (![1, ξ] i) • (![a, b] i) = 0 := by
      simpa [Fin.sum_univ_two] using h
    have h0 := Fintype.linearIndependent_iff.mp hli ![1, ξ] hc 0
    exact one_ne_zero h0
  exact tmulRank_tmul_eq_one_of_ne_zero hne hne

/-- The four-element field `GaloisField 2 2` contains an element `ξ` satisfying `ξ ^ 2 = ξ + 1`. -/
theorem exists_sq_eq_add_one_galoisField_two_two :
    ∃ ξ : GaloisField 2 2, ξ ^ 2 = ξ + 1 := by
  classical
  have hft : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (n := 2) two_ne_zero]
    norm_num
  have hlt : ({0, 1} : Finset (GaloisField 2 2)).card <
      (Finset.univ : Finset (GaloisField 2 2)).card := by
    rw [Finset.card_univ, hcard]
    exact Finset.card_le_two.trans_lt (by decide)
  obtain ⟨ξ, _, hξ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hξ0 : ξ ≠ 0 := fun h ↦ hξ_not (h ▸ Finset.mem_insert_self _ _)
  have hξ1 : ξ ≠ 1 := fun h ↦ hξ_not (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let u : (GaloisField 2 2)ˣ := Units.mk0 ξ hξ0
  have hucard : Fintype.card (GaloisField 2 2)ˣ = 3 := by
    have h := Fintype.card_units (GaloisField 2 2)
    omega
  have hu3 : u ^ 3 = 1 := by
    rw [← hucard]
    exact pow_card_eq_one
  have hξ3 : ξ ^ 3 = 1 := congrArg Units.val hu3
  have hfac : (ξ - 1) * (ξ ^ 2 + ξ + 1) = 0 := by
    calc (ξ - 1) * (ξ ^ 2 + ξ + 1) = ξ ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hξ3
  have hquad : ξ ^ 2 + ξ + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hξ1)
  have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
  have hadd_self : ∀ r : GaloisField 2 2, r + r = 0 := fun r ↦ by
    calc r + r = (2 : GaloisField 2 2) * r := (two_mul r).symm
      _ = 0 := by rw [h2, zero_mul]
  refine ⟨ξ, ?_⟩
  calc ξ ^ 2 = ξ ^ 2 + 0 := (add_zero _).symm
    _ = ξ ^ 2 + (ξ + ξ) + (1 + 1) := by rw [hadd_self ξ, hadd_self 1, add_zero, add_zero]
    _ = (ξ ^ 2 + ξ + 1) + (ξ + 1) := by abel
    _ = ξ + 1 := by rw [hquad, zero_add]

/-- Tripartite factor family associated to `a, b, c : V`:
`0 ↦ ![a, a, a]`, `1 ↦ ![b, b, b]`, `2 ↦ ![c, a + b, a + b]`. -/
def exampleThreeTuple {V : Type*} [Add V] (a b c : V) : Fin 3 → ∀ _ : Fin 3, V
  | ⟨0, _⟩ => ![a, a, a]
  | ⟨1, _⟩ => ![b, b, b]
  | ⟨2, _⟩ => ![c, a + b, a + b]

/-- Unfolding equation for `exampleThreeTuple`. -/
theorem exampleThreeTuple_def {V : Type*} [Add V] (a b c : V) :
    exampleThreeTuple a b c = fun i : Fin 3 ↦
      match i with
      | ⟨0, _⟩ => ![a, a, a]
      | ⟨1, _⟩ => ![b, b, b]
      | ⟨2, _⟩ => ![c, a + b, a + b] := by
  rfl

@[simp]
theorem exampleThreeTuple_zero {V : Type*} [Add V] (a b c : V) :
    exampleThreeTuple a b c 0 = ![a, a, a] := by rfl

@[simp]
theorem exampleThreeTuple_one {V : Type*} [Add V] (a b c : V) :
    exampleThreeTuple a b c 1 = ![b, b, b] := by rfl

@[simp]
theorem exampleThreeTuple_two {V : Type*} [Add V] (a b c : V) :
    exampleThreeTuple a b c 2 = ![c, a + b, a + b] := by rfl

private lemma exampleThreeTuple_mode0_eq {V : Type*} [Add V] (a b c : V) :
    (fun i : Fin 3 ↦ exampleThreeTuple a b c i 0) = ![a, b, c] := by
  ext i
  fin_cases i <;> simp

/-- Over `ZMod 2`, `exampleThreeTuple a b c` satisfies `IsConditionU` whenever `a, b, c` are
`ZMod 2`-linearly independent. -/
theorem threeTensor_zmod2_isConditionU {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {a b c : V} (hli : LinearIndependent (ZMod 2) ![a, b, c]) :
    IsConditionU (ZMod 2) (fun _ : Fin 3 ↦ V) (exampleThreeTuple a b c) := by
  rw [isConditionU_iff]
  have hdim : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun i ↦ exampleThreeTuple a b c i 0)) = 3 := by
    rw [exampleThreeTuple_mode0_eq, finrank_span_eq_card hli, Fintype.card_fin]
  intro α
  rw [hdim]
  have hsum : ∑ i : Fin 3, α i • (exampleThreeTuple a b c i 1 ⊗ₜ[ZMod 2]
      exampleThreeTuple a b c i 2) =
      α 0 • (a ⊗ₜ[ZMod 2] a) + α 1 • (b ⊗ₜ[ZMod 2] b) +
        α 2 • ((a + b) ⊗ₜ[ZMod 2] (a + b)) := by
    simp [Fin.sum_univ_three]
  rw [hsum, tmulRank_zmod2_example_eq_min (linearIndependent_init_two hli) α]

/-- Over `ZMod 2`, the 3-tensor associated to linearly independent `a, b, c` via
`exampleThreeTuple a b c` has a unique tensor rank decomposition. -/
theorem threeTensor_zmod2_isUniqueTensorRankDecomp {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {a b c : V} (hli : LinearIndependent (ZMod 2) ![a, b, c]) :
    IsUniqueTensorRankDecomp (ZMod 2) (V := fun _ : Fin 3 ↦ V)
      (fun i ↦ ⨂ₜ[ZMod 2] j, exampleThreeTuple a b c i j) := by
  have h0 := nonzero_and_nonparallel_of_linearIndependent hli
  rw [← exampleThreeTuple_mode0_eq a b c] at h0
  exact isUniqueTensorRankDecomp_of_isConditionU h0.1 h0.2 (threeTensor_zmod2_isConditionU hli)

/-- Over `ZMod 2`, the 3-tensor associated to linearly independent `a, b, c` via
`exampleThreeTuple a b c` has tensor rank `3`. -/
theorem threeTensor_zmod2_tensorRank_eq_three {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {a b c : V} (hli : LinearIndependent (ZMod 2) ![a, b, c]) :
    tensorRank (ZMod 2) (fun _ : Fin 3 ↦ V)
        (∑ i : Fin 3, ⨂ₜ[ZMod 2] j, exampleThreeTuple a b c i j) = 3 := by
  simpa using (threeTensor_zmod2_isUniqueTensorRankDecomp hli).tensorRank_eq_card

private lemma stdBasisFin3_linearIndependent (K : Type*) [Field K] :
    LinearIndependent K
      (![Pi.single (0 : Fin 3) (1 : K), Pi.single (1 : Fin 3) (1 : K),
        Pi.single (2 : Fin 3) (1 : K)] : Fin 3 → Fin 3 → K) := by
  convert (Pi.basisFun K (Fin 3)).linearIndependent using 1
  ext i j
  fin_cases i <;> simp [Pi.basisFun_apply]

/-- Concrete instantiation on `Fin 3 → ZMod 2`: the standard-basis `exampleThreeTuple` family
satisfies `IsConditionU`. -/
theorem threeTensor_zmod2_fin3_isConditionU :
    IsConditionU (ZMod 2) (fun _ : Fin 3 ↦ Fin 3 → ZMod 2)
      (exampleThreeTuple (Pi.single (0 : Fin 3) (1 : ZMod 2))
        (Pi.single (1 : Fin 3) 1) (Pi.single (2 : Fin 3) 1)) :=
  threeTensor_zmod2_isConditionU (stdBasisFin3_linearIndependent (ZMod 2))

/-- Concrete instantiation on `Fin 3 → ZMod 2`: the standard-basis `exampleThreeTuple` tensor has a
unique tensor rank decomposition. -/
theorem threeTensor_zmod2_fin3_isUniqueTensorRankDecomp :
    IsUniqueTensorRankDecomp (ZMod 2) (V := fun _ : Fin 3 ↦ Fin 3 → ZMod 2)
      (fun i ↦ ⨂ₜ[ZMod 2] j,
        exampleThreeTuple (Pi.single (0 : Fin 3) (1 : ZMod 2))
          (Pi.single (1 : Fin 3) 1) (Pi.single (2 : Fin 3) 1) i j) :=
  threeTensor_zmod2_isUniqueTensorRankDecomp (stdBasisFin3_linearIndependent (ZMod 2))

/-- Concrete instantiation on `Fin 3 → ZMod 2`: the standard-basis `exampleThreeTuple` tensor has
tensor rank `3`. -/
theorem threeTensor_zmod2_fin3_tensorRank_eq_three :
    tensorRank (ZMod 2) (fun _ : Fin 3 ↦ Fin 3 → ZMod 2)
        (∑ i : Fin 3, ⨂ₜ[ZMod 2] j,
          exampleThreeTuple (Pi.single (0 : Fin 3) (1 : ZMod 2))
            (Pi.single (1 : Fin 3) 1) (Pi.single (2 : Fin 3) 1) i j) = 3 :=
  threeTensor_zmod2_tensorRank_eq_three (stdBasisFin3_linearIndependent (ZMod 2))

/-- Over any characteristic-`2` field `K` containing `ξ` with `ξ ^ 2 = ξ + 1`,
`exampleThreeTuple a b c` fails `IsConditionU` whenever `a, b, c` are `K`-linearly independent. -/
theorem threeTensor_char2_xi_not_isConditionU {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] {ξ : K} (hξ : ξ ^ 2 = ξ + 1) {a b c : V}
    (hli : LinearIndependent K ![a, b, c]) :
    ¬ IsConditionU K (fun _ : Fin 3 ↦ V) (exampleThreeTuple a b c) := by
  intro hU
  have hξ_ne : ξ ≠ 0 := fun h ↦ by simp [h] at hξ
  have h1ξ_ne : 1 + ξ ≠ 0 := fun h ↦ by
    have hξ_eq : ξ = -1 := eq_neg_of_add_eq_zero_right h
    have h1eq : (1 : K) = 0 := by
      have : (-1 : K) ^ 2 = -1 + 1 := hξ_eq ▸ hξ
      simp at this
    exact one_ne_zero h1eq
  let α : Fin 3 → K := ![1 + ξ, 1, ξ]
  have hbound := (isConditionU_iff.mp hU) α
  have hdim : Module.finrank K
      (Submodule.span K (Set.range fun i ↦ exampleThreeTuple a b c i 0)) = 3 := by
    rw [exampleThreeTuple_mode0_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hncard : {i : Fin 3 | α i ≠ 0}.ncard = 3 := by
    rw [show {i : Fin 3 | α i ≠ 0} = Set.univ by
      ext i; fin_cases i <;> simp [α, h1ξ_ne, hξ_ne]]
    simp
  have hsum : ∑ i : Fin 3, α i • (exampleThreeTuple a b c i 1 ⊗ₜ[K]
      exampleThreeTuple a b c i 2) =
      (1 + ξ) • (a ⊗ₜ[K] a) + b ⊗ₜ[K] b + ξ • ((a + b) ⊗ₜ[K] (a + b)) := by
    simp [Fin.sum_univ_three, α]
  rw [hdim, hncard, hsum, tmulRank_char2_xi_comb_eq_one hξ (linearIndependent_init_two hli)]
    at hbound
  omega

/-- Over any characteristic-`2` field `K` containing `ξ` with `ξ ^ 2 = ξ + 1`, the 3-tensor
associated to linearly independent `a, b, c` via `exampleThreeTuple a b c` does not have a unique
tensor rank decomposition. -/
theorem threeTensor_char2_xi_not_isUniqueTensorRankDecomp {K V : Type*} [Field K] [CharP K 2]
    [AddCommGroup V] [Module K V] {ξ : K} (hξ : ξ ^ 2 = ξ + 1) {a b c : V}
    (hli : LinearIndependent K ![a, b, c]) :
    ¬ IsUniqueTensorRankDecomp K (V := fun _ : Fin 3 ↦ V)
      (fun i ↦ ⨂ₜ[K] j, exampleThreeTuple a b c i j) := by
  have hdim : Module.finrank K
      (Submodule.span K (Set.range fun i ↦ exampleThreeTuple a b c i 0)) = 3 := by
    rw [exampleThreeTuple_mode0_eq, finrank_span_eq_card hli, Fintype.card_fin]
  rw [isUniqueTensorRankDecomp_iff_isConditionU_of_finrank_eq hdim]
  exact threeTensor_char2_xi_not_isConditionU hξ hli

/-- Concrete instantiation on `Fin 3 → GaloisField 2 2`: the standard-basis `exampleThreeTuple`
family fails `IsConditionU`. -/
theorem threeTensor_gf4_not_isConditionU :
    ¬ IsConditionU (GaloisField 2 2) (fun _ : Fin 3 ↦ Fin 3 → GaloisField 2 2)
      (exampleThreeTuple (Pi.single (0 : Fin 3) (1 : GaloisField 2 2))
        (Pi.single (1 : Fin 3) 1) (Pi.single (2 : Fin 3) 1)) := by
  obtain ⟨ξ, hξ⟩ := exists_sq_eq_add_one_galoisField_two_two
  exact threeTensor_char2_xi_not_isConditionU hξ (stdBasisFin3_linearIndependent (GaloisField 2 2))

/-- Concrete instantiation on `Fin 3 → GaloisField 2 2`: the standard-basis `exampleThreeTuple`
tensor does not have a unique tensor rank decomposition. -/
theorem threeTensor_gf4_not_isUniqueTensorRankDecomp :
    ¬ IsUniqueTensorRankDecomp (GaloisField 2 2) (V := fun _ : Fin 3 ↦ Fin 3 → GaloisField 2 2)
      (fun i ↦ ⨂ₜ[GaloisField 2 2] j,
        exampleThreeTuple (Pi.single (0 : Fin 3) (1 : GaloisField 2 2))
          (Pi.single (1 : Fin 3) 1) (Pi.single (2 : Fin 3) 1) i j) := by
  obtain ⟨ξ, hξ⟩ := exists_sq_eq_add_one_galoisField_two_two
  exact threeTensor_char2_xi_not_isUniqueTensorRankDecomp hξ
    (stdBasisFin3_linearIndependent (GaloisField 2 2))

end Section3Example

section ConditionWCounterexample

private lemma isConditionW_zmod2_rankTwo {e₀ e₁ : Fin 2 → ZMod 2}
    (he_li : LinearIndependent (ZMod 2) ![e₀, e₁])
    (hdim : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range fun a : Fin 3 ↦ ![e₀, e₁, e₀ + e₁] a)) = 2) :
    IsConditionW (ZMod 2) (fun _ : Fin 3 ↦ Fin 2 → ZMod 2)
      (fun a _ ↦ ![e₀, e₁, e₀ + e₁] a) := by
  rw [isConditionW_iff]
  intro η
  rw [hdim]
  let v : Fin 3 → Fin 2 → ZMod 2 := ![e₀, e₁, e₀ + e₁]
  let α : Fin 3 → ZMod 2 := fun a ↦ η (v a)
  have hα2 : α 2 = α 0 + α 1 := by
    have hv2 : v 2 = v 0 + v 1 := rfl
    change η (v 2) = η (v 0) + η (v 1)
    rw [hv2, map_add]
  have hsum_eq : ∑ a : Fin 3, η (v a) • (v a ⊗ₜ[ZMod 2] v a) =
      α 0 • (e₀ ⊗ₜ[ZMod 2] e₀) + α 1 • (e₁ ⊗ₜ[ZMod 2] e₁) +
        α 2 • ((e₀ + e₁) ⊗ₜ[ZMod 2] (e₀ + e₁)) := by
    simp [Fin.sum_univ_three, α, v]
  change min {a : Fin 3 | α a ≠ 0}.ncard (3 - 2 + 2) ≤ _
  rw [hsum_eq, tmulRank_zmod2_example_eq_min he_li α]
  have hncard_le : {a : Fin 3 | α a ≠ 0}.ncard ≤ 2 := by
    have hset : {a : Fin 3 | α a ≠ 0} =
        ((Finset.univ.filter fun a : Fin 3 ↦ α a ≠ 0 : Finset (Fin 3)) : Set (Fin 3)) := by
      ext a; simp
    rw [hset, Set.ncard_coe_finset]
    rcases zmod2_eq_zero_or_one (α 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (α 1) with h1 | h1
    · have h2 : α 2 = 0 := by rw [hα2, h0, h1, add_zero]
      rw [show (Finset.univ.filter fun a : Fin 3 ↦ α a ≠ 0) = ∅ by
        ext a; fin_cases a <;> simp [h0, h1, h2]]
      simp
    · have h2 : α 2 = 1 := by rw [hα2, h0, h1, zero_add]
      rw [show (Finset.univ.filter fun a : Fin 3 ↦ α a ≠ 0) = {1, 2} by
        ext a; fin_cases a <;> simp [h0, h1, h2]]
      decide
    · have h2 : α 2 = 1 := by rw [hα2, h0, h1, add_zero]
      rw [show (Finset.univ.filter fun a : Fin 3 ↦ α a ≠ 0) = {0, 2} by
        ext a; fin_cases a <;> simp [h0, h1, h2]]
      decide
    · have h2 : α 2 = 0 := by rw [hα2, h0, h1]; decide
      rw [show (Finset.univ.filter fun a : Fin 3 ↦ α a ≠ 0) = {0, 1} by
        ext a; fin_cases a <;> simp [h0, h1, h2]]
      decide
  omega

/-- Over `ZMod 2`, the rank-`3` tensor
`e₀ ⊗ e₀ ⊗ e₀ + e₁ ⊗ e₁ ⊗ e₁ + (e₀ + e₁) ⊗ (e₀ + e₁) ⊗ (e₀ + e₁)` in `(Fin 2 → ZMod 2)^⊗3`
(`n = 3`, `d₀ = 2`, `|ZMod 2| = 2 < n - d₀ + 2 = 3`) satisfies mode-`0` nonvanishing, pairwise
non-parallelism, and `IsConditionW`, yet fails `IsConditionU` and admits the inequivalent rank-`3`
decomposition `e₀ ⊗ e₁ ⊗ (e₀ + e₁) + e₁ ⊗ (e₀ + e₁) ⊗ e₀ + (e₀ + e₁) ⊗ e₀ ⊗ e₁`. -/
theorem isConditionW_not_isUnique_zmod2 :
    ∃ x y : Fin 3 → ∀ _ : Fin 3, (Fin 2 → ZMod 2),
      (∀ i, x i 0 ≠ 0) ∧
      (∀ i j, i ≠ j → x i 0 ∉ Submodule.span (ZMod 2) {x j 0}) ∧
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a ↦ x a 0)) = 2 ∧
      IsConditionW (ZMod 2) (fun _ : Fin 3 ↦ Fin 2 → ZMod 2) x ∧
      ¬ IsConditionU (ZMod 2) (fun _ : Fin 3 ↦ Fin 2 → ZMod 2) x ∧
      (∀ b, (⨂ₜ[ZMod 2] j, y b j) ∈
        puncturedSegreCone (ZMod 2) (fun _ : Fin 3 ↦ Fin 2 → ZMod 2)) ∧
      ∑ b : Fin 3, (⨂ₜ[ZMod 2] j, y b j) = ∑ a : Fin 3, (⨂ₜ[ZMod 2] j, x a j) ∧
      (¬ ∃ σ : Equiv.Perm (Fin 3), ∀ b, (⨂ₜ[ZMod 2] j, y b j) = ⨂ₜ[ZMod 2] j, x (σ b) j) ∧
      ¬ IsUniqueTensorRankDecomp (ZMod 2) (fun a ↦ ⨂ₜ[ZMod 2] j, x a j) := by
  let e₀ : Fin 2 → ZMod 2 := ![1, 0]
  let e₁ : Fin 2 → ZMod 2 := ![0, 1]
  let e₂ : Fin 2 → ZMod 2 := e₀ + e₁
  have he_li : LinearIndependent (ZMod 2) ![e₀, e₁] := by
    convert (Pi.basisFun (ZMod 2) (Fin 2)).linearIndependent using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e₀, e₁, Pi.basisFun_apply]
  let v : Fin 3 → Fin 2 → ZMod 2 := ![e₀, e₁, e₂]
  let x : Fin 3 → ∀ _ : Fin 3, (Fin 2 → ZMod 2) := fun a _ ↦ v a
  let y : Fin 3 → ∀ _ : Fin 3, (Fin 2 → ZMod 2) :=
    ![![e₀, e₁, e₂], ![e₁, e₂, e₀], ![e₂, e₀, e₁]]
  have hv_nz : ∀ i : Fin 3, v i ≠ 0 := fun i h ↦ by
    fin_cases i
    · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v, e₀] using congrFun h 0)
    · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v, e₁] using congrFun h 1)
    · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v, e₂, e₀, e₁] using congrFun h 0)
  have hx0 : ∀ i, x i 0 ≠ 0 := hv_nz
  have hx_np : ∀ i j, i ≠ j → x i 0 ∉ Submodule.span (ZMod 2) {x j 0} := fun i j hij hmem ↦ by
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    change c • v j = v i at hc
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc
      exact hv_nz i hc.symm
    · rw [one_smul] at hc
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v, e₀, e₁] using congrFun hc 0)
      · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v, e₀, e₂, e₁] using congrFun hc 1)
      · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v, e₁, e₀] using congrFun hc 0)
      · exact hij rfl
      · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v, e₁, e₂, e₀] using congrFun hc 0)
      · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v, e₂, e₀, e₁] using congrFun hc 1)
      · exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [v, e₂, e₀, e₁] using congrFun hc 0)
      · exact hij rfl
  have hspan_top : Submodule.span (ZMod 2) (Set.range fun a ↦ x a 0) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w = w 0 • x 0 0 + w 1 • x 1 0 := by
      ext k
      fin_cases k <;> simp [x, v, e₀, e₁]
    rw [hw]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range fun a ↦ x a 0)) = 2 := by
    rw [hspan_top, finrank_top, Module.finrank_fin_fun]
  have hW : IsConditionW (ZMod 2) (fun _ : Fin 3 ↦ Fin 2 → ZMod 2) x :=
    isConditionW_zmod2_rankTwo he_li hdim
  have hnU : ¬ IsConditionU (ZMod 2) (fun _ : Fin 3 ↦ Fin 2 → ZMod 2) x := by
    intro hU
    let α : Fin 3 → ZMod 2 := ![1, 1, 1]
    have hbound := (isConditionU_iff.mp hU) α
    rw [hdim] at hbound
    have hncard : {a : Fin 3 | α a ≠ 0}.ncard = 3 := by
      rw [show {a : Fin 3 | α a ≠ 0} = Set.univ by
        ext a; fin_cases a <;> simp [α]]
      simp
    have hsum_eq : ∑ a : Fin 3, α a • (x a 1 ⊗ₜ[ZMod 2] x a 2) =
        α 0 • (e₀ ⊗ₜ[ZMod 2] e₀) + α 1 • (e₁ ⊗ₜ[ZMod 2] e₁) +
          α 2 • ((e₀ + e₁) ⊗ₜ[ZMod 2] (e₀ + e₁)) := by
      simp [Fin.sum_univ_three, x, α, v, e₂]
    rw [hsum_eq, tmulRank_zmod2_example_eq_min he_li α, hncard] at hbound
    omega
  have hy_mem : ∀ b, (⨂ₜ[ZMod 2] j, y b j) ∈
      puncturedSegreCone (ZMod 2) (fun _ : Fin 3 ↦ Fin 2 → ZMod 2) := by
    intro b
    refine mem_puncturedSegreCone_iff.mpr ⟨y b, fun j ↦ ?_, rfl⟩
    fin_cases b <;> fin_cases j <;> simp only [y]
    · exact hv_nz 0
    · exact hv_nz 1
    · exact hv_nz 2
    · exact hv_nz 1
    · exact hv_nz 2
    · exact hv_nz 0
    · exact hv_nz 2
    · exact hv_nz 0
    · exact hv_nz 1
  have hsum_eq : ∑ b : Fin 3, (⨂ₜ[ZMod 2] j, y b j) = ∑ a : Fin 3, (⨂ₜ[ZMod 2] j, x a j) := by
    apply (piFunEquiv (R := ZMod 2) (fun _ : Fin 3 ↦ Fin 2)).injective
    rw [map_sum, map_sum]
    simp only [piFunEquiv_tprod_eq_coordSegreMap]
    ext p
    simp only [Finset.sum_apply, coordSegreMap_apply, Fin.sum_univ_three, Fin.prod_univ_three]
    rcases zmod2_eq_zero_or_one (p 0) with hp0 | hp0 <;>
      rcases zmod2_eq_zero_or_one (p 1) with hp1 | hp1 <;>
      rcases zmod2_eq_zero_or_one (p 2) with hp2 | hp2 <;>
      · rw [hp0, hp1, hp2]
        dsimp only [x, y, v, e₂, e₀, e₁]
        decide
  have hno_perm :
      ¬ ∃ σ : Equiv.Perm (Fin 3), ∀ b, (⨂ₜ[ZMod 2] j, y b j) = ⨂ₜ[ZMod 2] j, x (σ b) j := by
    rintro ⟨σ, hσ⟩
    have hy0_nz : y 0 ∈ NonzeroFactors (fun _ : Fin 3 ↦ Fin 2 → ZMod 2) := fun j ↦ by
      fin_cases j <;> simp only [y]
      · exact hv_nz 0
      · exact hv_nz 1
      · exact hv_nz 2
    rcases (tprod_eq_tprod_iff_segreScaleEquiv hy0_nz).mp (hσ 0) with ⟨μ, hμ_prod, hμ⟩
    have hμ0 : μ 0 = 1 := by
      rcases zmod2_eq_zero_or_one (μ 0) with h0 | h0
      · rw [Fin.prod_univ_three, h0, zero_mul, zero_mul] at hμ_prod
        exact False.elim (zero_ne_one hμ_prod)
      · exact h0
    have hμ1 : μ 1 = 1 := by
      rcases zmod2_eq_zero_or_one (μ 1) with h1 | h1
      · rw [Fin.prod_univ_three, h1, mul_zero, zero_mul] at hμ_prod
        exact False.elim (zero_ne_one hμ_prod)
      · exact h1
    have heq0 : e₀ = v (σ 0) := by
      simpa [y, x, hμ0] using hμ 0
    have heq1 : e₁ = v (σ 0) := by
      simpa [y, x, hμ1] using hμ 1
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0)
      (by simpa [e₀, e₁] using congrFun (heq0.trans heq1.symm) 0)
  have hnuniq : ¬ IsUniqueTensorRankDecomp (ZMod 2) (fun a ↦ ⨂ₜ[ZMod 2] j, x a j) := by
    intro huniq
    obtain ⟨σ, hσ⟩ := (isUniqueTensorRankDecomp_iff.mp huniq).2 3
      (fun b ↦ ⨂ₜ[ZMod 2] j, y b j) (by simp) hy_mem hsum_eq
    exact hno_perm ⟨σ, hσ⟩
  exact ⟨x, y, hx0, hx_np, hdim, hW, hnU, hy_mem, hsum_eq, hno_perm, hnuniq⟩

end ConditionWCounterexample

end Papers.arxiv_2112_13793
