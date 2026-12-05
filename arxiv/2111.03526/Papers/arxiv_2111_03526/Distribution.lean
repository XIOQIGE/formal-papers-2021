module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.CaseConstantP
public import Papers.arxiv_2111_03526.CaseDenseP
public import Papers.arxiv_2111_03526.CaseSparseP
public import Papers.arxiv_2111_03526.RucinskiGraph

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2111_03526.BlockDiag

/-!
# Main Limiting Distributions, Corollaries, Necessity, and Section 4 Analysis

Formalizes the main theorems and Section 4 discussion of
`solutions-systems-draft_06.tex` under standard Lean axioms:

1. **Meta theorem (`\label{thm:distribution}`)**:
   `tendstoInDistribution_stdRV_typeSolCount` and `tendstoInDistribution_stdRV_ncard_typeSolSet`,
   combining Cases 1–3 via `[0, 1]`-compactness subsequence reduction.
2. **Proper solutions (`\label{thm:distProper}`)**: `systemDensity_reindex`,
   `tendstoInDistribution_stdRV_proper`, and `tendstoInDistribution_stdRV_ncard_properSolSet`.
3. **Strictly balanced homogeneous systems (`\label{thm:distHomStrictBal}`)**:
   `tendstoInDistribution_stdRV_nonTrivial_strictlyBalanced`,
   `tendstoInDistribution_stdRV_ncard_nonTrivialSolSet`, and
   `erratum_distHomStrictBal_line502_witness` refuting the line-502 claim that
   `(properSolSet (contractedMatrix A P) 0).Nonempty` implies `P ∈ posPartSet A`.
4. **Section 4 (`\label{sec:conclusion}`) necessity and concentration**:
   `tendsto_mul_one_sub_of_tendstoInDistribution_typeSolCount` (and `Set.ncard` form) showing
   `n * (1 - p n) → ∞` is necessary for Gaussian convergence,
   `erratum_conclusion_not_tendsto_dirac_zero` refuting line-914 concentration to `Dirac 0` under
   `¬ Tendsto (n * (1 - p n)) atTop atTop` via `p n = 1 - 1 / (n + 2)` on 3-APs,
   `tendstoInDistribution_dirac_zero_of_tendsto_mul_one_sub_zero` proving concentration to
   `Measure.dirac 0` under the sharpened hypothesis `n * (1 - p n) → 0`, and the 3-periodic
   joint non-vacuity witness `threeAPMatrix_oscillating_tendstoInDistribution_stdRV`.
-/

public section

namespace Papers.arxiv_2111_03526

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ENNReal Finset Matrix Nat ProbabilityTheory Topology

/-! ### 1. Meta theorem (`\label{thm:distribution}`) -/

section MetaTheorem

/-- **Main meta theorem (`\label{thm:distribution}`):** if `A` is positive and abundant,
`(solSet A b).Nonempty`, `⊥ ∈ Pset ⊆ validPartSet A`, every `P ∈ Pset` with nonempty
contracted proper solution set lies in `posPartSet A`, `n * (1 - p n) → ∞`, and
`n * (p n) ^ systemDensity (contractedMatrix A P) → ∞` whenever `(typeSolSet A {P} b).Nonempty`,
then `stdRV (typeSolCount A Pset b n) (randIntSet n (p n))` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_stdRV_typeSolCount
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset)
    (hval : Pset ⊆ validPartSet A)
    (hpos : ∀ P ∈ Pset, (properSolSet (contractedMatrix A P) b).Nonempty → P ∈ posPartSet A)
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop)
    (hdens : ∀ P ∈ Pset, (typeSolSet A {P} b).Nonempty →
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity (contractedMatrix A P))
        atTop atTop) :
    TendstoInDistribution (fun n ↦ stdRV (typeSolCount A Pset b n) (randIntSet n (p n)))
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1) :=
  tendstoInDistribution_gaussianReal_of_cases_Icc p
    (fun n ↦ stdRV (typeSolCount A Pset b n) (randIntSet n (p n)))
    (fun n ↦ (measurable_stdRV (measurable_typeSolCount A Pset b n) _).aemeasurable)
    (fun _ hψ _ ha0 ha1 hp ↦
      tendstoInDistribution_stdRV_typeSolCount_of_tendsto_Ioo p hA hAb hb hbot hpos hψ ha0 ha1 hp)
    (fun _ hψ hp ↦
      tendstoInDistribution_stdRV_typeSolCount_of_tendsto_one p hA hAb hb hbot hpos hψ hp hnq)
    (fun _ hψ hp ↦
      tendstoInDistribution_stdRV_typeSolCount_of_tendsto_zero hψ hp hA hAb hb hbot hval hpos hdens)

/-- Literal `Set.ncard` form of `tendstoInDistribution_stdRV_typeSolCount`. -/
theorem tendstoInDistribution_stdRV_ncard_typeSolSet
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset)
    (hval : Pset ⊆ validPartSet A)
    (hpos : ∀ P ∈ Pset, (properSolSet (contractedMatrix A P) b).Nonempty → P ∈ posPartSet A)
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop)
    (hdens : ∀ P ∈ Pset, (typeSolSet A {P} b).Nonempty →
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity (contractedMatrix A P))
        atTop atTop) :
    TendstoInDistribution
      (fun n ↦ stdRV (fun S ↦ ({x ∈ typeSolSet A Pset b | ∀ j, x j ∈ S}.ncard : ℝ))
        (randIntSet n (p n)))
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1) :=
  tendstoInDistribution_stdRV_congr_ae (fun n ↦ typeSolCount_ae_eq_ncard A Pset b n (p n))
    (tendstoInDistribution_stdRV_typeSolCount p hA hAb hb hbot hval hpos hnq hdens)

end MetaTheorem

/-! ### 2. Proper solutions theorem (`\label{thm:distProper}`) -/

section ProperSolutions

private lemma colDropRank_reindex {r r' m m' : ℕ} (e₁ : Fin r ≃ Fin r') (e₂ : Fin m ≃ Fin m')
    (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m')) :
    colDropRank (A.reindex e₁ e₂) Q = colDropRank A (Q.image e₂.symm) := by
  classical
  let eQ : ↥Qᶜ ≃ ↥(Q.image e₂.symm)ᶜ :=
    { toFun := fun j ↦ ⟨e₂.symm j.1, Finset.mem_compl.mpr fun hm ↦ by
        obtain ⟨y, hyQ, hy⟩ := Finset.mem_image.mp hm
        exact Finset.mem_compl.mp j.2 (e₂.symm.injective hy ▸ hyQ)⟩
      invFun := fun j ↦ ⟨e₂ j.1, Finset.mem_compl.mpr fun hm ↦
        Finset.mem_compl.mp j.2 (Finset.mem_image.mpr ⟨e₂ j.1, hm, e₂.symm_apply_apply _⟩)⟩
      left_inv := fun j ↦ Subtype.ext (e₂.apply_symm_apply j.1)
      right_inv := fun j ↦ Subtype.ext (e₂.symm_apply_apply j.1) }
  have hsub : colSubmatrix (A.reindex e₁ e₂) Qᶜ =
      (colSubmatrix A (Q.image e₂.symm)ᶜ).submatrix e₁.symm eQ := by
    ext i j; simp [colSubmatrix_apply, reindex_apply, eQ]
  rw [colDropRank_def, colDropRank_def, intRank_reindex, hsub, intRank_submatrix]

/-- System density `systemDensity` is invariant under row and column reindexing. -/
theorem systemDensity_reindex {r r' m m' : ℕ} (e₁ : Fin r ≃ Fin r') (e₂ : Fin m ≃ Fin m')
    (A : Matrix (Fin r) (Fin m) ℤ) :
    systemDensity (A.reindex e₁ e₂) = systemDensity A := by
  classical
  rw [systemDensity_def, systemDensity_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q.image e₂.symm, Finset.image_nonempty.mpr hQ, ?_⟩
    rw [Finset.card_image_of_injective Q e₂.symm.injective, colDropRank_reindex]
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨Q.image e₂, Finset.image_nonempty.mpr hQ, ?_⟩
    have himg : (Q.image e₂).image e₂.symm = Q := by
      ext j
      simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, ha'⟩ ↦ (e₂.symm_apply_apply a ▸ ha') ▸ ha,
        fun hj ↦ ⟨e₂ j, ⟨j, hj, rfl⟩, e₂.symm_apply_apply j⟩⟩
    rw [Finset.card_image_of_injective Q e₂.injective, colDropRank_reindex, himg]

private lemma systemDensity_contractedMatrix_bot {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) :
    systemDensity (contractedMatrix A (⊥ : Finpartition (Finset.univ : Finset (Fin m)))) =
      systemDensity A := by
  have h := congrArg systemDensity (contractedMatrix_bot A)
  rwa [systemDensity_reindex] at h

/-- **Proper solutions CLT (`\label{thm:distProper}`):** if `A` is positive and abundant,
`(solSet A b).Nonempty`, `n * (1 - p n) → ∞`, and `n * (p n) ^ systemDensity A → ∞`, then
`stdRV (typeSolCount A {⊥} b n) (randIntSet n (p n)) →^d gaussianReal 0 1`. -/
theorem tendstoInDistribution_stdRV_proper
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ}
    (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (p : ℕ → unitInterval)
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop)
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity A) atTop atTop) :
    TendstoInDistribution (fun n ↦ stdRV (typeSolCount A {⊥} b n) (randIntSet n (p n)))
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1) := by
  refine tendstoInDistribution_stdRV_typeSolCount p hA hAb hb (Finset.mem_singleton_self ⊥)
    (Finset.singleton_subset_iff.mpr (bot_mem_validPartSet A))
    (fun P hP _ ↦ (Finset.mem_singleton.mp hP) ▸ bot_mem_posPartSet hA) hnq fun P hP _ ↦ ?_
  rw [Finset.mem_singleton.mp hP, systemDensity_contractedMatrix_bot]
  exact hdens

/-- Literal `Set.ncard` form of `tendstoInDistribution_stdRV_proper` on `properSolSet A b`. -/
theorem tendstoInDistribution_stdRV_ncard_properSolSet
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} {b : Fin r → ℤ}
    (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (p : ℕ → unitInterval)
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop)
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity A) atTop atTop) :
    TendstoInDistribution
      (fun n ↦ stdRV (fun S ↦ ({x ∈ properSolSet A b | ∀ j, x j ∈ S}.ncard : ℝ))
        (randIntSet n (p n)))
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1) := by
  rw [← typeSolSet_singleton_bot A b]
  exact tendstoInDistribution_stdRV_congr_ae (fun n ↦ typeSolCount_ae_eq_ncard A {⊥} b n (p n))
    (tendstoInDistribution_stdRV_proper hA hAb hb p hnq hdens)

end ProperSolutions

/-! ### 3. Strictly balanced homogeneous theorem (`\label{thm:distHomStrictBal}`) -/

section StrictlyBalancedHomogeneous

private lemma typeSolFinset_posPartSet_eq_validPartSet {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ) (n : ℕ) :
    typeSolFinset A (posPartSet A) 0 n = typeSolFinset A (validPartSet A) 0 n := by
  ext x
  have hhom := posPartSet_nonTrivialSolSet_hom_eq_of_pos A (T := (intInterval n : Set ℤ))
    fun _ hz ↦ pos_of_mem_intInterval hz
  have hx_mem {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} :
      x ∈ typeSolFinset A Pset 0 n ↔ x ∈ typeSolSet A Pset 0 ∧ ∀ j, x j ∈ intInterval n := by
    simp [mem_typeSolFinset, mem_typeSolSet, mem_intInterval, and_assoc]
  rw [hx_mem, hx_mem]
  have heq : (x ∈ typeSolSet A (posPartSet A) 0 ∧ ∀ j, x j ∈ (intInterval n : Set ℤ)) ↔
      (x ∈ nonTrivialSolSet A 0 ∧ ∀ j, x j ∈ (intInterval n : Set ℤ)) :=
    Set.ext_iff.mp hhom x
  simpa [typeSolSet_validPartSet, Finset.mem_coe] using heq

/-- **Strictly balanced homogeneous CLT (`\label{thm:distHomStrictBal}`):** if `A` is strictly
balanced and abundant, `(solSet A 0).Nonempty`, `n * (1 - p n) → ∞`, and
`n * (p n) ^ systemDensity A → ∞`, then the standardized non-trivial homogeneous count
`stdRV (typeSolCount A (validPartSet A) 0 n) (randIntSet n (p n))` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_stdRV_nonTrivial_strictlyBalanced
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    (hSb : IsStrictlyBalanced A) (hAb : IsAbundant A) (hb : (solSet A 0).Nonempty)
    (p : ℕ → unitInterval)
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop)
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity A) atTop atTop) :
    TendstoInDistribution
      (fun n ↦ stdRV (typeSolCount A (validPartSet A) 0 n) (randIntSet n (p n)))
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1) := by
  have hmain : TendstoInDistribution
      (fun n ↦ stdRV (typeSolCount A (posPartSet A) 0 n) (randIntSet n (p n)))
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1) := by
    refine tendstoInDistribution_stdRV_typeSolCount p hSb.isPositive hAb hb
      (bot_mem_posPartSet hSb.isPositive) (posPartSet_subset_validPartSet A)
      (fun _ hP _ ↦ hP) hnq fun P hP _ ↦ ?_
    by_cases hbot : P = ⊥
    · subst hbot
      rw [systemDensity_contractedMatrix_bot]
      exact hdens
    · have hlt : systemDensity (contractedMatrix A P) < systemDensity A :=
        hSb.contractedMatrix_systemDensity_lt hP hbot
      have hne_parts : 0 < #P.parts := by
        have hm := hSb.cols_pos
        have hu : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        exact (P.parts_nonempty hu.ne_empty).card_pos
      have hcP_pos : 0 < systemDensity (contractedMatrix A P) :=
        lt_of_lt_of_le zero_lt_one (one_le_systemDensity (mem_posPartSet.mp hP).2 hne_parts)
      have hcA_pos : 0 < systemDensity A := hcP_pos.trans hlt
      refine tendsto_atTop_mono (fun n ↦ ?_) hdens
      by_cases hp0 : (p n : ℝ) = 0
      · simp [hp0, hcP_pos.ne', hcA_pos.ne']
      · have hp_pos : 0 < (p n : ℝ) := lt_of_le_of_ne (p n).2.1 (Ne.symm hp0)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hp_pos (p n).2.2 hlt.le) (Nat.cast_nonneg n)
  have hcount : ∀ n, typeSolCount A (posPartSet A) 0 n = typeSolCount A (validPartSet A) 0 n :=
    fun n ↦ by ext S; simp only [typeSolCount_def, typeSolFinset_posPartSet_eq_validPartSet]
  have hcongr : (fun n ↦ stdRV (typeSolCount A (posPartSet A) 0 n) (randIntSet n (p n))) =
      (fun n ↦ stdRV (typeSolCount A (validPartSet A) 0 n) (randIntSet n (p n))) :=
    funext fun n ↦ by rw [hcount n]
  rwa [← hcongr]

/-- Literal `Set.ncard` form of `tendstoInDistribution_stdRV_nonTrivial_strictlyBalanced` on
`nonTrivialSolSet A 0`. -/
theorem tendstoInDistribution_stdRV_ncard_nonTrivialSolSet
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    (hSb : IsStrictlyBalanced A) (hAb : IsAbundant A) (hb : (solSet A 0).Nonempty)
    (p : ℕ → unitInterval)
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop)
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity A) atTop atTop) :
    TendstoInDistribution
      (fun n ↦ stdRV (fun S ↦ ({x ∈ nonTrivialSolSet A 0 | ∀ j, x j ∈ S}.ncard : ℝ))
        (randIntSet n (p n)))
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1) := by
  rw [← typeSolSet_validPartSet A 0]
  exact tendstoInDistribution_stdRV_congr_ae
    (fun n ↦ typeSolCount_ae_eq_ncard A (validPartSet A) 0 n (p n))
    (tendstoInDistribution_stdRV_nonTrivial_strictlyBalanced hSb hAb hb p hnq hdens)

private lemma intRank_eq_two_of_det_ne_zero {κ : Type*} [Fintype κ]
    (B : Matrix (Fin 2) κ ℤ) (j₀ j₁ : κ) (hdet : B 0 j₀ * B 1 j₁ - B 0 j₁ * B 1 j₀ ≠ 0) :
    intRank B = 2 := by
  let f : Fin 2 → κ := ![j₀, j₁]
  let M : Matrix (Fin 2) (Fin 2) ℚ := (B.submatrix id f).map ((↑) : ℤ → ℚ)
  have hMdet : IsUnit M.det := by
    rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
    have hq : ((B 0 j₀ * B 1 j₁ - B 0 j₁ * B 1 j₀ : ℤ) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr hdet
    simpa [M, f] using hq
  have hinj : Function.Injective M.mulVecLin :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr hMdet)
  have hMrank : M.rank = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact h
  have hle2 : intRank B ≤ 2 := (intRank_le_card_rows B).trans_eq (Fintype.card_fin 2)
  have h2le : 2 ≤ intRank B := by
    have hsub := intRank_submatrix_le B id f
    rw [intRank_def] at hsub
    exact hMrank.symm.trans_le hsub
  exact le_antisymm hle2 h2le

private lemma intRank_add_one_le_card_cols_of_exists_ne_zero {r : Type*} {κ : Type*} [Fintype κ]
    (B : Matrix r κ ℤ) (hy : ∃ y : κ → ℤ, B *ᵥ y = 0 ∧ y ≠ 0) :
    intRank B + 1 ≤ Fintype.card κ := by
  obtain ⟨y, hy0, hyne⟩ := hy
  let Bℚ : Matrix r κ ℚ := B.map ((↑) : ℤ → ℚ)
  let yℚ : κ → ℚ := fun k ↦ (y k : ℚ)
  have hyℚ_ker : yℚ ∈ LinearMap.ker Bℚ.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext i
    have hi : ((B *ᵥ y) i : ℚ) = (Bℚ *ᵥ yℚ) i := by
      simp only [mulVec, dotProduct, Bℚ, map_apply, yℚ, Int.cast_sum, Int.cast_mul]
    rw [mulVecLin_apply, ← hi, hy0, Pi.zero_apply, Int.cast_zero, Pi.zero_apply]
  have hyℚ_ne : yℚ ≠ 0 := by
    intro h0
    apply hyne
    ext k
    exact Int.cast_injective (α := ℚ) (congrFun h0 k)
  have hker_ne : LinearMap.ker Bℚ.mulVecLin ≠ ⊥ := fun hbot ↦
    hyℚ_ne (by simpa [hbot] using hyℚ_ker)
  have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker Bℚ.mulVecLin) :=
    Nat.pos_of_ne_zero fun h0 ↦ hker_ne (Submodule.finrank_eq_zero.mp h0)
  have h := LinearMap.finrank_range_add_finrank_ker Bℚ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  change intRank B + Module.finrank ℚ (LinearMap.ker Bℚ.mulVecLin) = Fintype.card κ at h
  omega

private lemma card_parts_le_two_of_three_le_card_part {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) {a : Fin m}
    (h3 : 3 ≤ #(P.part a)) (hm : m = 4) : #P.parts ≤ 2 := by
  have huniq : #(partReps P ∩ P.part a) ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    rw [Finset.mem_inter, mem_partReps] at hu hv
    have hpu : P.part u = P.part a := P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ a)) hu.2
    have hpv : P.part v = P.part a := P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ a)) hv.2
    have huv : u ≤ v := hu.1 v (hpu.symm ▸ hv.2)
    have hvu : v ≤ u := hv.1 u (hpv.symm ▸ hu.2)
    exact le_antisymm huv hvu
  have hsdiff : #(partReps P \ P.part a) ≤ #(Finset.univ \ P.part a) :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)
  have hcomp : #(Finset.univ \ P.part a) = m - #(P.part a) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hsplit := Finset.card_sdiff_add_card_inter (partReps P) (P.part a)
  rw [card_partReps] at hsplit
  omega

/-- **Counterexample to the line-502 proof claim of `\label{thm:distHomStrictBal}`:**
for the `2 × 4` integer matrix `A = !![1, -3, -3, -3; 0, -3, 1, 2]` and the partition
`P = solFinpartition ![-3, -3, 13, -11]`, `A` is positive, abundant, and strictly balanced with
`systemDensity A = 2` and `posPartSet A = {⊥}`, `(solSet A 0).Nonempty`, `P ∈ validPartSet A`,
and `![-3, 13, -11]` (indexed over `Fin P.parts.card`) lies in
`properSolSet (contractedMatrix A P) 0`, yet `P ∉ posPartSet A`. -/
theorem erratum_distHomStrictBal_line502_witness :
    let A : Matrix (Fin 2) (Fin 4) ℤ := !![1, -3, -3, -3; 0, -3, 1, 2]
    let P : Finpartition (Finset.univ : Finset (Fin 4)) := solFinpartition ![-3, -3, 13, -11]
    IsPositive A ∧ IsAbundant A ∧ IsStrictlyBalanced A ∧ systemDensity A = 2 ∧
      posPartSet A = {⊥} ∧ (solSet A 0).Nonempty ∧ P ∈ validPartSet A ∧
      (∃ hcard : P.parts.card = 3,
        ((![-3, 13, -11] : Fin 3 → ℤ) ∘ Fin.cast hcard) ∈
          properSolSet (contractedMatrix A P) 0) ∧
      P ∉ posPartSet A := by
  intro A P
  have hA_row0 (x : Fin 4 → ℤ) : (A *ᵥ x) 0 = x 0 - 3 * x 1 - 3 * x 2 - 3 * x 3 := by
    simp only [A, mulVec, dotProduct, Fin.sum_univ_four, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hA_row1 (x : Fin 4 → ℤ) : (A *ᵥ x) 1 = -3 * x 1 + x 2 + 2 * x 3 := by
    simp only [A, mulVec, dotProduct, Fin.sum_univ_four, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hker_eq (x : Fin 4 → ℤ) :
      A *ᵥ x = 0 ↔ x 0 - 3 * x 1 - 3 * x 2 - 3 * x 3 = 0 ∧ -3 * x 1 + x 2 + 2 * x 3 = 0 := by
    constructor
    · intro h
      exact ⟨(hA_row0 x).symm.trans (congrFun h 0), (hA_row1 x).symm.trans (congrFun h 1)⟩
    · rintro ⟨h0, h1⟩
      ext i; fin_cases i
      · exact (hA_row0 x).trans h0
      · exact (hA_row1 x).trans h1
  have hpos_vec : A *ᵥ ![24, 3, 1, 4] = 0 := (hker_eq _).mpr (by decide)
  have hA_pos : IsPositive A :=
    ⟨⟨![24, 3, 1, 4], hpos_vec, fun j ↦ by fin_cases j <;> norm_num⟩,
      fun i j hij ↦ ⟨![24, 3, 1, 4], hpos_vec, by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide⟩⟩
  have hA_rk : intRank A = 2 := intRank_eq_two_of_det_ne_zero A 0 2 (by decide)
  have htwo_rk (S : Finset (Fin 4)) (hS : #S = 2) : intRank (colSubmatrix A S) = 2 := by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    refine intRank_eq_two_of_det_ne_zero (colSubmatrix A {a, b})
      ⟨a, Finset.mem_insert_self a {b}⟩ ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
      ?_
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hA_ab : IsAbundant A := by
    refine ⟨by omega, fun Q hQ ↦ ?_⟩
    obtain ⟨S, hSQ, hS2⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ #Q)
    refine le_antisymm (intRank_colSubmatrix_le A Q) ?_
    calc intRank A = 2 := hA_rk
      _ = intRank (colSubmatrix A S) := (htwo_rk S hS2).symm
      _ ≤ intRank (colSubmatrix A Q) := intRank_colSubmatrix_mono A hSQ
  have hdrop (Q : Finset (Fin 4)) (hQ : Q.Nonempty) :
      (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ)) ≤ 2 ∧
        (Q ≠ Finset.univ → (#Q : ℝ) / ((#Q : ℝ) - (colDropRank A Q : ℝ)) < 2) := by
    have hcard_le4 : #Q ≤ 4 := (Finset.card_le_univ Q).trans_eq (Fintype.card_fin 4)
    have hcard_pos : 0 < #Q := hQ.card_pos
    have hcompl_card : #Qᶜ = 4 - #Q := by rw [Finset.card_compl, Fintype.card_fin]
    rcases (by omega : #Q = 1 ∨ #Q = 2 ∨ #Q = 3 ∨ #Q = 4) with h1 | h2 | h3 | h4
    · have hrk : intRank (colSubmatrix A Qᶜ) = intRank A := hA_ab.2 Qᶜ (by omega)
      have hcd : colDropRank A Q = 0 := by rw [colDropRank_def, hrk, Nat.sub_self]
      rw [h1, hcd]; refine ⟨by norm_num, fun _ ↦ by norm_num⟩
    · have hrk : intRank (colSubmatrix A Qᶜ) = intRank A := hA_ab.2 Qᶜ (by omega)
      have hcd : colDropRank A Q = 0 := by rw [colDropRank_def, hrk, Nat.sub_self]
      rw [h2, hcd]; refine ⟨by norm_num, fun _ ↦ by norm_num⟩
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by omega : #Qᶜ = 1)
      have hnz : A 0 j₀ ≠ 0 ∨ A 1 j₀ ≠ 0 := by fin_cases j₀ <;> decide
      have hrk_pos : 0 < intRank (colSubmatrix A Qᶜ) := by
        have hj₀c : j₀ ∈ Qᶜ := by rw [hj₀]; exact Finset.mem_singleton_self j₀
        rcases hnz with h0 | h1
        · exact intRank_pos_of_col_ne_zero (a := 0) (j := ⟨j₀, hj₀c⟩) h0
        · exact intRank_pos_of_col_ne_zero (a := 1) (j := ⟨j₀, hj₀c⟩) h1
      have hrk_le : intRank (colSubmatrix A Qᶜ) ≤ 1 :=
        (intRank_le_card_cols _).trans (by simp [h3])
      have hrk1 : intRank (colSubmatrix A Qᶜ) = 1 := by omega
      have hcd : colDropRank A Q = 1 := by rw [colDropRank_def, hA_rk, hrk1]
      rw [h3, hcd]; refine ⟨by norm_num, fun _ ↦ by norm_num⟩
    · have hQu : Q = Finset.univ := Finset.eq_univ_of_card Q (by simpa using h4)
      subst hQu
      rw [Finset.card_univ, Fintype.card_fin, colDropRank_univ, hA_rk]
      refine ⟨by norm_num, fun hne ↦ absurd rfl hne⟩
  have hdens : systemDensity A = 2 := by
    refine le_antisymm ?_ ?_
    · rw [systemDensity_le_iff A (by norm_num)]
      exact fun Q hQ ↦ (hdrop Q hQ).1
    · have hle := div_le_systemDensity A
        (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
      rw [Finset.card_univ, Fintype.card_fin, colDropRank_univ, hA_rk] at hle
      norm_num at hle; exact hle
  have hposPart : posPartSet A = {⊥} := by
    ext P'
    rw [Finset.mem_singleton]
    refine ⟨fun hP' ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ bot_mem_posPartSet hA_pos⟩
    obtain ⟨hval', hpos'⟩ := mem_posPartSet.mp hP'
    have hlt4 : #P'.parts < 4 := card_parts_lt_of_ne_bot P' hne
    have hle_cols : intRank (contractedMatrix A P') + 1 ≤ #P'.parts := by
      obtain ⟨y, hy0, hypos⟩ := hpos'.1
      have h0_pos : 0 < #P'.parts :=
        (P'.parts_nonempty (Finset.univ_nonempty (α := Fin 4)).ne_empty).card_pos
      have hy_ne : y ≠ 0 := fun h0 ↦ by
        have hlt := hypos ⟨0, h0_pos⟩
        rw [h0, Pi.zero_apply] at hlt
        exact lt_irrefl 0 hlt
      simpa [Fintype.card_fin] using intRank_add_one_le_card_cols_of_exists_ne_zero
        (contractedMatrix A P') ⟨y, hy0, hy_ne⟩
    have hrk' : intRank (contractedMatrix A P') = 2 := (mem_validPartSet.mp hval').trans hA_rk
    have hcard3 : #P'.parts = 3 := by omega
    have hex_pair : ∃ a b : Fin 4, a < b ∧ b ∈ P'.part a := by
      by_contra hnone
      push Not at hnone
      apply hne
      refine Finpartition.ext_of_part fun i _ ↦ ?_
      ext j
      rw [Finpartition.part_bot (Finset.mem_univ i), Finset.mem_singleton]
      refine ⟨fun hj ↦ by_contra fun hji ↦ ?_,
        fun h ↦ by rw [h]; exact P'.mem_part (Finset.mem_univ i)⟩
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact hnone j i hlt (Finpartition.mem_part_comm.mp hj)
      · exact hnone i j hgt hj
    obtain ⟨a, b, hab, hba⟩ := hex_pair
    have hmul_lift (y : Fin P'.parts.card → ℤ) (hy : contractedMatrix A P' *ᵥ y = 0) :
        A *ᵥ (fun j ↦ y (indexOf P' j)) = 0 ∧ y (indexOf P' a) = y (indexOf P' b) := by
      refine ⟨?_, ?_⟩
      · ext i
        have hi := congrFun hy i
        simp only [mulVec, dotProduct, contractedMatrix_apply, Pi.zero_apply] at hi ⊢
        rw [← sum_partByIndex P' fun j ↦ A i j * y (indexOf P' j)]
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hi
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [indexOf_eq_iff.mpr hj]
      · exact congrArg y ((indexOf_eq_indexOf_iff P').mpr hba)
    obtain ⟨y₁, hy₁, hy₁_pos⟩ := hpos'.1
    have hx₁ := hmul_lift y₁ hy₁
    have h0₁ := (hker_eq _).mp hx₁.1
    have hpos_lift : ∀ j : Fin 4, 0 < y₁ (indexOf P' j) := fun j ↦ hy₁_pos _
    have hne_idx (c : Fin 4) (hca : c ≠ a) (hcb : c ≠ b) : indexOf P' c ≠ indexOf P' a := by
      intro heq
      have hca_mem : c ∈ P'.part a :=
        Finpartition.mem_part_comm.mp ((indexOf_eq_indexOf_iff P').mp heq)
      have hsub : ({a, b, c} : Finset (Fin 4)) ⊆ P'.part a := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact P'.mem_part (Finset.mem_univ z)
        · exact hba
        · exact hca_mem
      have h3 : 3 ≤ #(P'.part a) := by
        calc 3 = #({a, b, c} : Finset (Fin 4)) := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]
              simp [hab.ne, hca.symm]
          _ ≤ #(P'.part a) := Finset.card_le_card hsub
      have hle2 := card_parts_le_two_of_three_le_card_part P' h3 rfl
      omega
    have hsep_ab (c : Fin 4) (hca : c ≠ a) (hcb : c ≠ b) :
        ∃ x : Fin 4 → ℤ, A *ᵥ x = 0 ∧ x a = x b ∧ x c ≠ x a := by
      obtain ⟨y₂, hy₂, hy₂_ne⟩ := hpos'.2 (indexOf P' c) (indexOf P' a) (hne_idx c hca hcb)
      exact ⟨fun j ↦ y₂ (indexOf P' j), (hmul_lift y₂ hy₂).1, (hmul_lift y₂ hy₂).2, hy₂_ne⟩
    have hdisj : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
        (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
      have ha4 : a.1 < 4 := a.isLt
      have hb4 : b.1 < 4 := b.isLt
      have ha_lt : a.1 < b.1 := hab
      have h0v : (0 : Fin 4).1 = 0 := rfl
      have h1v : (1 : Fin 4).1 = 1 := rfl
      have h2v : (2 : Fin 4).1 = 2 := rfl
      have h3v : (3 : Fin 4).1 = 3 := rfl
      simp only [Fin.ext_iff, h0v, h1v, h2v, h3v]
      omega
    have h0 := hpos_lift 0; have h1 := hpos_lift 1
    have h2 := hpos_lift 2; have h3 := hpos_lift 3
    rcases hdisj with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hx₁.2; omega
    · have := hx₁.2; omega
    · have := hx₁.2; omega
    · obtain ⟨x₂, hx₂, hx₂_ab, hx₂_ca⟩ := hsep_ab 3 (by decide) (by decide)
      have := (hker_eq x₂).mp hx₂; omega
    · obtain ⟨x₂, hx₂, hx₂_ab, hx₂_ca⟩ := hsep_ab 2 (by decide) (by decide)
      have := (hker_eq x₂).mp hx₂; omega
    · obtain ⟨x₂, hx₂, hx₂_ab, hx₂_ca⟩ := hsep_ab 1 (by decide) (by decide)
      have := (hker_eq x₂).mp hx₂; omega
  have hA_sb : IsStrictlyBalanced A := by
    refine ⟨by norm_num, hA_pos, ?_, fun Q hQ hQu ↦ ?_, fun P' hP' hne ↦ ?_⟩
    · rw [hdens, hA_rk]; norm_num
    · rw [hdens]; exact (hdrop Q hQ).2 hQu
    · rw [hposPart, Finset.mem_singleton] at hP'
      exact absurd hP' hne
  have hreps : partReps P = {0, 2, 3} := by
    ext j
    simp only [mem_partReps, Finset.mem_insert, Finset.mem_singleton]
    fin_cases j
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ k _ ↦ Fin.zero_le k⟩
    · exact ⟨fun h ↦ absurd (h 0 (mem_part_solFinpartition.mpr rfl)) (by decide),
        fun h ↦ by rcases h with h | h | h <;> exact absurd h (by decide)⟩
    · refine ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ k hk ↦ ?_⟩
      rw [mem_part_solFinpartition] at hk
      fin_cases k
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · decide
      · decide
    · refine ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ k hk ↦ ?_⟩
      rw [mem_part_solFinpartition] at hk
      fin_cases k
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · decide
  have hcard : P.parts.card = 3 := by rw [← card_partReps P, hreps]; decide
  let f : Fin P.parts.card → Fin 4 := fun k ↦ ![0, 2, 3] (Fin.cast hcard k)
  have hemb_eq : ⇑(partRepsEmb P) = f :=
    (Finset.orderEmbOfFin_unique (card_partReps P) (f := f)
      (fun k ↦ by
        rcases k with ⟨k, hk⟩
        rw [hcard] at hk
        interval_cases k <;> simp [f, hreps])
      (fun k₁ k₂ hk ↦ by
        have hk_nat : k₁.1 < k₂.1 := hk
        rcases k₁ with ⟨k₁, hk₁⟩; rcases k₂ with ⟨k₂, hk₂⟩
        rw [hcard] at hk₁ hk₂
        dsimp only at hk_nat
        interval_cases k₁ <;> interval_cases k₂ <;> first
          | omega
          | (dsimp [f]; rw [Fin.lt_def]; simp))).symm
  have hpart0 : ∀ k : Fin P.parts.card, k.1 = 0 → partByIndex P k = {0, 1} := fun k hk ↦ by
    rw [partByIndex_def, hemb_eq]
    ext j; fin_cases j <;> simp [f, hk, P, Fin.cast]
  have hpart1 : ∀ k : Fin P.parts.card, k.1 = 1 → partByIndex P k = {2} := fun k hk ↦ by
    rw [partByIndex_def, hemb_eq]
    ext j; fin_cases j <;> simp [f, hk, P, Fin.cast]
  have hpart2 : ∀ k : Fin P.parts.card, k.1 = 2 → partByIndex P k = {3} := fun k hk ↦ by
    rw [partByIndex_def, hemb_eq]
    ext j; fin_cases j <;> simp [f, hk, P, Fin.cast]
  let k0 : Fin P.parts.card := ⟨0, by omega⟩
  let k1 : Fin P.parts.card := ⟨1, by omega⟩
  let k2 : Fin P.parts.card := ⟨2, by omega⟩
  have hB00 : contractedMatrix A P 0 k0 = -2 := by simp [contractedMatrix_apply, hpart0 k0 rfl, A]
  have hB01 : contractedMatrix A P 0 k1 = -3 := by simp [contractedMatrix_apply, hpart1 k1 rfl, A]
  have hB02 : contractedMatrix A P 0 k2 = -3 := by simp [contractedMatrix_apply, hpart2 k2 rfl, A]
  have hB10 : contractedMatrix A P 1 k0 = -3 := by simp [contractedMatrix_apply, hpart0 k0 rfl, A]
  have hB11 : contractedMatrix A P 1 k1 = 1 := by simp [contractedMatrix_apply, hpart1 k1 rfl, A]
  have hB12 : contractedMatrix A P 1 k2 = 2 := by simp [contractedMatrix_apply, hpart2 k2 rfl, A]
  have hB_rk : intRank (contractedMatrix A P) = 2 :=
    intRank_eq_two_of_det_ne_zero (contractedMatrix A P) k0 k1
      (by rw [hB00, hB01, hB10, hB11]; norm_num)
  have hP_val : P ∈ validPartSet A := mem_validPartSet.mpr (hB_rk.trans hA_rk.symm)
  have hy_prop : ((![-3, 13, -11] : Fin 3 → ℤ) ∘ Fin.cast hcard) ∈
      properSolSet (contractedMatrix A P) 0 := by
    refine ⟨?_, fun a b hab ↦ ?_⟩
    · ext i
      have huniv3 : (Finset.univ : Finset (Fin P.parts.card)) = {k0, k1, k2} := by
        ext k; simp [k0, k1, k2, Fin.ext_iff]; omega
      simp only [mulVec, dotProduct, huniv3, Function.comp_apply, Pi.zero_apply]
      rw [Finset.sum_insert (by simp [k0, k1, k2, Fin.ext_iff]),
        Finset.sum_pair (by simp [k1, k2, Fin.ext_iff])]
      have hv0 : (![-3, 13, -11] : Fin 3 → ℤ) (Fin.cast hcard k0) = -3 := rfl
      have hv1 : (![-3, 13, -11] : Fin 3 → ℤ) (Fin.cast hcard k1) = 13 := rfl
      have hv2 : (![-3, 13, -11] : Fin 3 → ℤ) (Fin.cast hcard k2) = -11 := rfl
      rcases i with ⟨i, hi⟩
      interval_cases i
      · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, hB00, hB01, hB02, hv0, hv1, hv2]; norm_num
      · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, hB10, hB11, hB12, hv0, hv1, hv2]; norm_num
    · have hab' : (![-3, 13, -11] : Fin 3 → ℤ) (Fin.cast hcard a) =
          (![-3, 13, -11] : Fin 3 → ℤ) (Fin.cast hcard b) := hab
      have hcast_eq : Fin.cast hcard a = Fin.cast hcard b := by
        generalize Fin.cast hcard a = x at hab'
        generalize Fin.cast hcard b = y at hab'
        fin_cases x <;> fin_cases y <;> simp_all
      exact Fin.cast_injective hcard hcast_eq
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective (![-3, -3, 13, -11] : Fin 4 → ℤ) :=
      solFinpartition_eq_bot_iff_injective.mp hbot
    exact absurd (hinj (by decide : (![-3, -3, 13, -11] : Fin 4 → ℤ) 0 =
      (![-3, -3, 13, -11] : Fin 4 → ℤ) 1)) (by decide)
  have hP_not_pos : P ∉ posPartSet A := by
    rw [hposPart, Finset.mem_singleton]; exact hP_ne_bot
  exact ⟨hA_pos, hA_ab, hA_sb, hdens, hposPart, ⟨0, by simp [mem_solSet]⟩, hP_val,
    ⟨hcard, hy_prop⟩, hP_not_pos⟩

end StrictlyBalancedHomogeneous

/-! ### 4. Section 4 (`\label{sec:conclusion}`), necessity, and concentration -/

section ConclusionAndNecessity

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have hexp : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have hquad : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have hmul : 1 ≤ (1 - t) * Real.exp (2 * t) :=
    hquad.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
  have hcancel : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; norm_num
  calc Real.exp (-2 * t) = Real.exp (-2 * t) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-2 * t) * ((1 - t) * Real.exp (2 * t)) :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
    _ = (1 - t) * (Real.exp (-2 * t) * Real.exp (2 * t)) := by ring
    _ = 1 - t := by rw [hcancel, mul_one]

private lemma exists_strictMono_bound_of_not_tendsto_atTop {a : ℕ → ℝ}
    (hnot : ¬ Tendsto a atTop atTop) :
    ∃ (B : ℝ) (ψ : ℕ → ℕ), 1 ≤ B ∧ StrictMono ψ ∧
      ∀ k, 2 * B ≤ (ψ k : ℝ) ∧ a (ψ k) ≤ B := by
  rw [Filter.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨C, hfreq⟩ := hnot
  let B : ℝ := max C 1
  have hB1 : 1 ≤ B := le_max_right C 1
  obtain ⟨ψ₀, hψ₀, hle⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 * B)
  refine ⟨B, fun k ↦ ψ₀ (k + N₀), hB1, hψ₀.comp (strictMono_id.add_const N₀), fun k ↦ ?_⟩
  have hid : k + N₀ ≤ ψ₀ (k + N₀) := hψ₀.id_le (k + N₀)
  have hN_le : (2 * B : ℝ) ≤ (ψ₀ (k + N₀) : ℝ) :=
    hN₀.trans (by exact_mod_cast (Nat.le_add_left N₀ k).trans hid)
  exact ⟨hN_le, (hle (k + N₀)).le.trans (le_max_left C 1)⟩

/-- **Necessity of `n * (1 - p n) → ∞` (Section 4, `\label{sec:conclusion}`):** if an arbitrary
affine normalization of `typeSolCount A Pset b n` under `randIntSet n (p n)` converges in
distribution to `gaussianReal 0 1`, then `(n : ℝ) * (1 - (p n : ℝ)) → ∞`. -/
theorem tendsto_mul_one_sub_of_tendstoInDistribution_typeSolCount
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (p : ℕ → unitInterval) (m_seq s_seq : ℕ → ℝ)
    (hconv : TendstoInDistribution
      (fun n S ↦ (typeSolCount A Pset b n S - m_seq n) / s_seq n)
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop := by
  by_contra hnot
  obtain ⟨B, ψ, hB1, hψ, hbound⟩ := exists_strictMono_bound_of_not_tendsto_atTop hnot
  let Z : (n : ℕ) → Set ℤ → ℝ := fun n S ↦ (typeSolCount A Pset b n S - m_seq n) / s_seq n
  let c : ℕ → ℝ := fun k ↦
    ((#(typeSolFinset A Pset b (ψ k)) : ℝ) - m_seq (ψ k)) / s_seq (ψ k)
  refine not_tendstoInDistribution_gaussianReal_of_atom_ge
    (α := Real.exp (-2 * B)) (Real.exp_pos _) hψ (c := c) (fun k ↦ ?_) hconv
  let n := ψ k
  obtain ⟨hn_ge, hn_ub⟩ := hbound k
  have ht_nonneg : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
  have ht_half : 1 - (p n : ℝ) ≤ 1 / 2 := by nlinarith
  have hexp_le_p : Real.exp (-2 * (1 - (p n : ℝ))) ≤ (p n : ℝ) := by
    linarith [exp_neg_two_mul_le_one_sub ht_nonneg ht_half]
  have hexp_pow : Real.exp (-2 * B) ≤ (p n : ℝ) ^ n := by
    calc Real.exp (-2 * B)
        ≤ Real.exp (-2 * ((n : ℝ) * (1 - (p n : ℝ)))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp ((n : ℕ) * (-2 * (1 - (p n : ℝ)))) := by ring_nf
      _ = (Real.exp (-2 * (1 - (p n : ℝ)))) ^ n := Real.exp_nat_mul _ _
      _ ≤ (p n : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_le_p n
  have hprob : (randIntSet n (p n)).real {S : Set ℤ | (intInterval n : Set ℤ) ⊆ S} =
      (p n : ℝ) ^ n := by
    rw [randIntSet_def, setBernoulli_real_subset_finset (p n) Set.Subset.rfl, card_intInterval]
  have hsub : {S : Set ℤ | (intInterval n : Set ℤ) ⊆ S} ⊆ {S | Z n S = c k} := by
    intro S hS
    have hcount : typeSolCount A Pset b n S = (#(typeSolFinset A Pset b n) : ℝ) := by
      rw [typeSolCount_def]
      calc ∑ x ∈ typeSolFinset A Pset b n, solSetInd x S
          = ∑ _x ∈ typeSolFinset A Pset b n, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x hx ↦ solSetInd_of_subset ?_
            exact (solImg_subset_intInterval.mpr (mem_typeSolFinset.mp hx).2.2).trans hS
        _ = (#(typeSolFinset A Pset b n) : ℝ) := by simp
    simp [Z, c, n, hcount]
  calc Real.exp (-2 * B) ≤ (p n : ℝ) ^ n := hexp_pow
    _ = (randIntSet n (p n)).real {S : Set ℤ | (intInterval n : Set ℤ) ⊆ S} := hprob.symm
    _ ≤ (randIntSet n (p n)).real {S | Z n S = c k} := measureReal_mono hsub

/-- Literal `Set.ncard` form of `tendsto_mul_one_sub_of_tendstoInDistribution_typeSolCount`. -/
theorem tendsto_mul_one_sub_of_tendstoInDistribution_ncard_typeSolSet
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))) (b : Fin r → ℤ)
    (p : ℕ → unitInterval) (m_seq s_seq : ℕ → ℝ)
    (hconv : TendstoInDistribution
      (fun n S ↦ (({x ∈ typeSolSet A Pset b | ∀ j, x j ∈ S}.ncard : ℝ) - m_seq n) / s_seq n)
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop := by
  have hconv' : TendstoInDistribution
      (fun n S ↦ (typeSolCount A Pset b n S - m_seq n) / s_seq n)
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1) := by
    refine hconv.congr (fun n ↦ ?_) EventuallyEq.rfl
    filter_upwards [typeSolCount_ae_eq_ncard A Pset b n (p n)] with S hS
    simp only [hS]
  exact tendsto_mul_one_sub_of_tendstoInDistribution_typeSolCount A Pset b p m_seq s_seq hconv'

private lemma exists_pos_mul_pow_le_card_goodTupleFinset_two_local {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))}
    {b : Fin r → ℤ} (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ (2 * (m - intRank A - 1) + 1) ≤ (#(goodTupleFinset A Pset b n 2) : ℝ) := by
  have hm3 : 3 ≤ m := hAb.three_le_cols
  have hrk2 : intRank A + 2 ≤ m := by
    have hle := hAb.intRank_le_compl_add_sub_two (Q := Finset.univ)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    rw [Finset.compl_univ, intRank_colSubmatrix_empty, Finset.card_univ, Fintype.card_fin,
      zero_add] at hle
    omega
  let q₀ : Fin m := ⟨0, by omega⟩
  let Q : Finset (Fin m) := {q₀}
  have hQ1 : #Q = 1 := Finset.card_singleton q₀
  have hcomp_pos : IsPositive (compoundedSelf A Q) :=
    isPositive_compoundedSelf_of_isAbundant_card_eq_one hA hAb hQ1
  have hcomp_ne : (solSet (compoundedSelf A Q) (Fin.append b b)).Nonempty :=
    nonempty_solSet_compoundedSelf hb Q
  obtain ⟨c, hc0, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_properSolFinset hcomp_pos hcomp_ne
  have hrk_compl : intRank (colSubmatrix A Qᶜ) = intRank A := by
    have hcompl : Qᶜ = Finset.univ.erase q₀ := by ext j; simp [Q]
    rw [hcompl, hA.intRank_erase_eq q₀]
  have hrk_comp : intRank (compoundedSelf A Q) = 2 * intRank A := by
    rw [intRank_compoundedSelf, hrk_compl]; ring
  have hexp : Fintype.card (Fin (m + m - #Q)) - intRank (compoundedSelf A Q) =
      2 * (m - intRank A - 1) + 1 := by
    calc Fintype.card (Fin (m + m - #Q)) - intRank (compoundedSelf A Q)
        = (m + m - #Q) - 2 * intRank A := by rw [Fintype.card_fin, hrk_comp]
      _ = 2 * (m - intRank A - 1) + 1 := by rw [hQ1]; omega
  rw [hexp] at hN₀
  refine ⟨c, hc0, N₀, fun n hn ↦ (hN₀ n hn).trans ?_⟩
  let idQ : ↥Q ↪ Fin m := Function.Embedding.subtype _
  let e := compoundedProperSolEquiv A A Q idQ b b (intInterval n : Set ℤ)
  let toPair : (Fin (m + m - #Q) → ℤ) → (Fin 2 → Fin m → ℤ) := fun z i ↦
    if i = 0 then z ∘ compLeftEmb Q idQ else z ∘ compRightEmb Q idQ
  have hmaps : Set.MapsTo toPair (properSolFinset (compoundedSelf A Q) (Fin.append b b) n)
      (goodTupleFinset A Pset b n 2) := by
    intro z hz
    rw [Finset.mem_coe, mem_properSolFinset] at hz
    have hz_prop : z ∈ properSolSet (compounded A A Q idQ) (Fin.append b b) := by
      rw [← compoundedSelf_def]; exact mem_properSolSet.mpr ⟨hz.1, hz.2.1⟩
    have hz_int : ∀ k, z k ∈ (intInterval n : Set ℤ) := fun k ↦
      Finset.mem_coe.mpr (mem_intInterval.mpr (hz.2.2 k))
    let pxy := e ⟨z, hz_prop, hz_int⟩
    have hpxy_eq : pxy.1 = (z ∘ compLeftEmb Q idQ, z ∘ compRightEmb Q idQ) := by simp [pxy, e]
    have hx_prop : (z ∘ compLeftEmb Q idQ) ∈ properSolSet A b := by
      have h := pxy.2.1; rwa [hpxy_eq] at h
    have hy_prop : (z ∘ compRightEmb Q idQ) ∈ properSolSet A b := by
      have h := pxy.2.2.1; rwa [hpxy_eq] at h
    have hx_int : ∀ j, (z ∘ compLeftEmb Q idQ) j ∈ (intInterval n : Set ℤ) := by
      have h := pxy.2.2.2.1; rwa [hpxy_eq] at h
    have hy_int : ∀ j, (z ∘ compRightEmb Q idQ) j ∈ (intInterval n : Set ℤ) := by
      have h := pxy.2.2.2.2.1; rwa [hpxy_eq] at h
    have hovl : ¬ Disjoint (solImg (z ∘ compLeftEmb Q idQ)) (solImg (z ∘ compRightEmb Q idQ)) := by
      have hmatch := pxy.2.2.2.2.2
      rw [hpxy_eq] at hmatch
      have heq_q0 : (z ∘ compLeftEmb Q idQ) q₀ = (z ∘ compRightEmb Q idQ) q₀ :=
        (hmatch q₀ q₀).mpr ⟨Finset.mem_singleton_self q₀, rfl⟩
      exact Finset.not_disjoint_iff.mpr ⟨(z ∘ compLeftEmb Q idQ) q₀,
        mem_solImg.mpr ⟨q₀, rfl⟩, mem_solImg.mpr ⟨q₀, heq_q0.symm⟩⟩
    rw [Finset.mem_coe, mem_goodTupleFinset]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · simp only [toPair, mem_typeSolFinset]
        exact ⟨hx_prop.1, (solFinpartition_eq_bot_iff_injective.mpr hx_prop.2).symm ▸ hbot,
          fun j ↦ mem_intInterval.mp (Finset.mem_coe.mp (hx_int j))⟩
      · simp only [toPair, mem_typeSolFinset]
        exact ⟨hy_prop.1, (solFinpartition_eq_bot_iff_injective.mpr hy_prop.2).symm ▸ hbot,
          fun j ↦ mem_intInterval.mp (Finset.mem_coe.mp (hy_int j))⟩
    · fin_cases i
      · exact ⟨1, by decide, by simpa [toPair] using hovl⟩
      · exact ⟨0, by decide, by simpa [toPair] using fun h ↦ hovl h.symm⟩
  have hinj : Set.InjOn toPair (properSolFinset (compoundedSelf A Q) (Fin.append b b) n) := by
    intro z₁ hz₁ z₂ hz₂ hpair
    rw [Finset.mem_coe, mem_properSolFinset] at hz₁ hz₂
    have hz₁_prop : z₁ ∈ properSolSet (compounded A A Q idQ) (Fin.append b b) := by
      rw [← compoundedSelf_def]; exact mem_properSolSet.mpr ⟨hz₁.1, hz₁.2.1⟩
    have hz₂_prop : z₂ ∈ properSolSet (compounded A A Q idQ) (Fin.append b b) := by
      rw [← compoundedSelf_def]; exact mem_properSolSet.mpr ⟨hz₂.1, hz₂.2.1⟩
    have hL : z₁ ∘ compLeftEmb Q idQ = z₂ ∘ compLeftEmb Q idQ := by
      simpa [toPair] using congrFun hpair 0
    have hR : z₁ ∘ compRightEmb Q idQ = z₂ ∘ compRightEmb Q idQ := by
      simpa [toPair] using congrFun hpair 1
    have he_eq : e ⟨z₁, hz₁_prop, fun k ↦ Finset.mem_coe.mpr (mem_intInterval.mpr (hz₁.2.2 k))⟩ =
        e ⟨z₂, hz₂_prop, fun k ↦ Finset.mem_coe.mpr (mem_intInterval.mpr (hz₂.2.2 k))⟩ := by
      apply Subtype.ext; simp only [e, compoundedProperSolEquiv_apply, hL, hR]
    exact congrArg Subtype.val (e.injective he_eq)
  exact_mod_cast Finset.card_le_card_of_injOn toPair hmaps hinj

/-- **Counterexample to the Section 4 (`\label{sec:conclusion}`, `.tex:914`) limit claim:**
for `threeAPMatrix = [[1, -2, 1]]`,
`Pset = {⊥}`, `b = 0`, and `p n = 1 - 1 / (n + 2)`, we have `n * (1 - p n) → 1` (hence
`¬ Tendsto (n * (1 - p n)) atTop atTop`), yet `stdRV (typeSolCount threeAPMatrix {⊥} 0 n)` does
not converge in distribution to `Measure.dirac 0`. -/
theorem erratum_conclusion_not_tendsto_dirac_zero :
    let p : ℕ → unitInterval := fun n ↦
      ⟨1 - 1 / ((n : ℝ) + 2),
        sub_nonneg.mpr (div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])),
        sub_le_self 1 (by positivity)⟩
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop ∧
      ¬ TendstoInDistribution
          (fun n ↦ stdRV (typeSolCount threeAPMatrix {⊥} 0 n) (randIntSet n (p n)))
          atTop id (fun n ↦ randIntSet n (p n)) (Measure.dirac 0) := by
  intro p
  have h1p (n : ℕ) : 1 - (p n : ℝ) = 1 / ((n : ℝ) + 2) := by dsimp only [p]; ring
  have hnq_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 1) := by
    have hrew : (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) =
        fun n : ℕ ↦ 1 - 2 / ((n : ℝ) + 2) := by
      ext n; rw [h1p n]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      field_simp [hpos.ne']; ring
    rw [hrew]
    have hinv : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hnq_not : ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop := by
    intro htop
    have hev1 := hnq_lim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    have hev2 := htop.eventually (eventually_ge_atTop (2 : ℝ))
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    linarith
  refine ⟨hnq_lim, hnq_not, fun hconv ↦ ?_⟩
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := exists_pos_mul_pow_le_card_properSolFinset
    isPositive_threeAPMatrix (b := (0 : Fin 1 → ℤ)) ⟨0, by simp [mem_solSet]⟩
  rw [Fintype.card_fin, intRank_threeAPMatrix] at hN₀
  have hN₀' : ∀ n ≥ N₀, c₀ * (n : ℝ) ^ 2 ≤ (#(properSolFinset threeAPMatrix 0 n) : ℝ) := by
    simpa using hN₀
  let δ : ℝ := c₀ / 12
  have hδ_pos : 0 < δ := by positivity
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hconv.tendsto
    (isClosed_Ici (a := δ))
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at hport
  have hdirac_zero : (Measure.dirac (0 : ℝ)) (Set.Ici δ) = 0 := by
    rw [Measure.dirac_apply' (0 : ℝ) (isClosed_Ici (a := δ)).measurableSet]
    simp [Set.indicator_of_notMem (show (0 : ℝ) ∉ Set.Ici δ by simpa using hδ_pos)]
  rw [hdirac_zero] at hport
  have hev_lb : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-2)) ≤
        ((randIntSet n (p n)).map (stdRV (typeSolCount threeAPMatrix {⊥} 0 n) (randIntSet n (p n))))
          (Set.Ici δ) := by
    filter_upwards [eventually_ge_atTop (max N₀ 4)] with n hn
    have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn4 : 4 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hM_lb : c₀ * (n : ℝ) ^ 2 ≤ (#(properSolFinset threeAPMatrix 0 n) : ℝ) := hN₀' n hnN₀
    have hp_pos : 0 < (p n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      dsimp only [p]; linarith
    have hp_lt : (p n : ℝ) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      dsimp only [p]; linarith
    have hvar_pos : 0 < Var[typeSolCount threeAPMatrix {⊥} 0 n; randIntSet n (p n)] := by
      let χ₀ : Fin 2 → Fin 3 → ℤ := ![ ![1, 2, 3], ![2, 3, 4] ]
      have hnd01 : ¬ Disjoint (solImg (χ₀ 0)) (solImg (χ₀ 1)) :=
        Finset.not_disjoint_iff.mpr ⟨2, mem_solImg.mpr ⟨1, rfl⟩, mem_solImg.mpr ⟨0, rfl⟩⟩
      have hχ₀_mem : χ₀ ∈ goodTupleFinset threeAPMatrix {⊥} 0 n 2 := by
        rw [mem_goodTupleFinset]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · rw [mem_typeSolFinset, Finset.mem_singleton, solFinpartition_eq_bot_iff_injective]
          refine ⟨?_, fun a b hab ↦ ?_, fun j ↦ ?_⟩
          · ext r; fin_cases r; fin_cases i <;>
              simp [χ₀, threeAPMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
          · fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [χ₀]
          · have h4 : 1 ≤ χ₀ i j ∧ χ₀ i j ≤ (4 : ℤ) := by fin_cases i <;> fin_cases j <;> decide
            exact ⟨h4.1, h4.2.trans (by exact_mod_cast hn4)⟩
        · fin_cases i
          · exact ⟨1, by decide, hnd01⟩
          · exact ⟨0, by decide, fun h ↦ hnd01 h.symm⟩
      have hcov_pos : 0 < pairCov (p n) (solImg (χ₀ 0)) (solImg (χ₀ 1)) :=
        pairCov_pos hp_pos hp_lt hnd01
      have hsum := sum_le_variance_typeSolCount (p n) (Finset.singleton_subset_iff.mpr hχ₀_mem)
      rw [Finset.sum_singleton] at hsum
      exact hcov_pos.trans_le hsum
    have hcard_good : #(goodTupleFinset threeAPMatrix {⊥} 0 n 2) ≤ 9 * n ^ 3 := by
      classical
      let T : Finset (Sigma fun _ : Fin 3 → ℤ ↦ Fin 3 → ℤ) :=
        (typeSolFinset threeAPMatrix {⊥} 0 n).sigma fun x ↦
          (typeSolFinset threeAPMatrix {⊥} 0 n).filter fun y ↦ ∃ j, y j ∈ solImg x
      have hmaps : Set.MapsTo
          (fun χ : Fin 2 → Fin 3 → ℤ ↦ (⟨χ 0, χ 1⟩ : Sigma fun _ : Fin 3 → ℤ ↦ Fin 3 → ℤ))
          (goodTupleFinset threeAPMatrix {⊥} 0 n 2) T := by
        intro χ hχ
        rw [Finset.mem_coe, mem_goodTupleFinset] at hχ
        obtain ⟨j, hj0, hndj⟩ := hχ.2 0
        have hj1 : j = 1 := by fin_cases j <;> simp_all
        rw [hj1] at hndj
        obtain ⟨z, hz0, hz1⟩ := Finset.not_disjoint_iff.mp hndj
        obtain ⟨c, rfl⟩ := mem_solImg.mp hz1
        exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hχ.1 0,
          Finset.mem_filter.mpr ⟨hχ.1 1, c, hz0⟩⟩)
      have hinj : Set.InjOn
          (fun χ : Fin 2 → Fin 3 → ℤ ↦ (⟨χ 0, χ 1⟩ : Sigma fun _ : Fin 3 → ℤ ↦ Fin 3 → ℤ))
          (goodTupleFinset threeAPMatrix {⊥} 0 n 2) := by
        intro χ₁ _ χ₂ _ heq
        ext i j
        fin_cases i
        · exact congrFun (congrArg Sigma.fst heq) j
        · exact congrFun (eq_of_heq (Sigma.ext_iff.mp heq).2) j
      have hcard_le := (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq
        (Finset.card_sigma (typeSolFinset threeAPMatrix {⊥} 0 n) _)
      have hfilter_le (x : Fin 3 → ℤ) :
          #((typeSolFinset threeAPMatrix {⊥} 0 n).filter fun y ↦ ∃ j, y j ∈ solImg x) ≤ 9 * n := by
        have hle := card_filter_typeSolFinset_singleton_inter_nonempty_le
          (bot_mem_posPartSet isPositive_threeAPMatrix) 0 n (solImg x)
        have hparts : #(⊥ : Finpartition (Finset.univ : Finset (Fin 3))).parts = 3 := by
          rw [Finpartition.card_bot, Finset.card_fin]
        have himg : #(solImg x) ≤ 3 := by simpa [Fintype.card_fin] using card_solImg_le x
        rw [hparts, intRank_threeAPMatrix] at hle
        calc #((typeSolFinset threeAPMatrix {⊥} 0 n).filter fun y ↦ ∃ j, y j ∈ solImg x)
            ≤ 3 * #(solImg x) * n ^ (3 - 1 - 1) := hle
          _ ≤ 3 * 3 * n ^ 1 := by gcongr
          _ = 9 * n := by ring
      have hbot_le : #(typeSolFinset threeAPMatrix {⊥} 0 n) ≤ n ^ 2 := by
        rw [typeSolFinset_singleton_bot]
        simpa [Fintype.card_fin, intRank_threeAPMatrix] using
          card_properSolFinset_le threeAPMatrix 0 n
      calc #(goodTupleFinset threeAPMatrix {⊥} 0 n 2)
          ≤ ∑ x ∈ typeSolFinset threeAPMatrix {⊥} 0 n,
              #((typeSolFinset threeAPMatrix {⊥} 0 n).filter
                fun y ↦ ∃ j, y j ∈ solImg x) := hcard_le
        _ ≤ ∑ _x ∈ typeSolFinset threeAPMatrix {⊥} 0 n, 9 * n :=
            Finset.sum_le_sum fun x _ ↦ hfilter_le x
        _ = #(typeSolFinset threeAPMatrix {⊥} 0 n) * (9 * n) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ n ^ 2 * (9 * n) := Nat.mul_le_mul_right _ hbot_le
        _ = 9 * n ^ 3 := by ring
    have hvar_ub : Var[typeSolCount threeAPMatrix {⊥} 0 n; randIntSet n (p n)] ≤
        27 * (n : ℝ) ^ 2 := by
      rw [variance_typeSolCount_eq_sum_goodTupleFinset_two]
      have hterm (χ : Fin 2 → Fin 3 → ℤ) :
          pairCov (p n) (solImg (χ 0)) (solImg (χ 1)) ≤ 3 / ((n : ℝ) + 2) := by
        have h1 := pairCov_le_card_inter_mul_one_sub (p n) (solImg (χ 0)) (solImg (χ 1))
        have hinter : (#(solImg (χ 0) ∩ solImg (χ 1)) : ℝ) ≤ 3 := by
          exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans
            (by simpa [Fintype.card_fin] using card_solImg_le (χ 0))
        rw [h1p n] at h1
        calc pairCov (p n) (solImg (χ 0)) (solImg (χ 1))
            ≤ (#(solImg (χ 0) ∩ solImg (χ 1)) : ℝ) * (1 / ((n : ℝ) + 2)) := h1
          _ ≤ 3 * (1 / ((n : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_right hinter (by positivity)
          _ = 3 / ((n : ℝ) + 2) := by ring
      have hn_div : (n : ℝ) / ((n : ℝ) + 2) ≤ 1 :=
        (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by linarith)
      calc ∑ χ ∈ goodTupleFinset threeAPMatrix {⊥} 0 n 2,
              pairCov (p n) (solImg (χ 0)) (solImg (χ 1))
          ≤ ∑ _χ ∈ goodTupleFinset threeAPMatrix {⊥} 0 n 2, (3 / ((n : ℝ) + 2)) :=
            Finset.sum_le_sum fun χ _ ↦ hterm χ
        _ = (#(goodTupleFinset threeAPMatrix {⊥} 0 n 2) : ℝ) * (3 / ((n : ℝ) + 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (9 * (n : ℝ) ^ 3) * (3 / ((n : ℝ) + 2)) := by
            have hgood_r : (#(goodTupleFinset threeAPMatrix {⊥} 0 n 2) : ℝ) ≤ 9 * (n : ℝ) ^ 3 := by
              exact_mod_cast hcard_good
            exact mul_le_mul_of_nonneg_right hgood_r (by positivity)
        _ = 27 * (n : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) + 2)) := by ring
        _ ≤ 27 * (n : ℝ) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hn_div (by positivity)
        _ = 27 * (n : ℝ) ^ 2 := mul_one _
    have hsqrt_pos : 0 < Real.sqrt Var[typeSolCount threeAPMatrix {⊥} 0 n; randIntSet n (p n)] :=
      Real.sqrt_pos.mpr hvar_pos
    have hsqrt_ub : Real.sqrt Var[typeSolCount threeAPMatrix {⊥} 0 n; randIntSet n (p n)] ≤
        6 * (n : ℝ) := by
      have hle36 : Var[typeSolCount threeAPMatrix {⊥} 0 n; randIntSet n (p n)] ≤
          (6 * (n : ℝ)) ^ 2 := by nlinarith
      simpa [Real.sqrt_sq (by positivity : 0 ≤ 6 * (n : ℝ))] using Real.sqrt_le_sqrt hle36
    have hex_eq : ∫ T, typeSolCount threeAPMatrix {⊥} 0 n T ∂randIntSet n (p n) =
        (#(properSolFinset threeAPMatrix 0 n) : ℝ) * (p n : ℝ) ^ 3 := by
      rw [integral_typeSolCount, typeSolFinset_singleton_bot]
      calc ∑ x ∈ properSolFinset threeAPMatrix 0 n, (p n : ℝ) ^ #(solImg x)
          = ∑ _x ∈ properSolFinset threeAPMatrix 0 n, (p n : ℝ) ^ 3 := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [card_solImg_eq_of_injective (mem_properSolFinset.mp hx).2.1, Fintype.card_fin]
        _ = (#(properSolFinset threeAPMatrix 0 n) : ℝ) * (p n : ℝ) ^ 3 := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsub_event : {S : Set ℤ | (intInterval n : Set ℤ) ⊆ S} ⊆
        stdRV (typeSolCount threeAPMatrix {⊥} 0 n) (randIntSet n (p n)) ⁻¹' Set.Ici δ := by
      intro S hS
      have hX_eq : typeSolCount threeAPMatrix {⊥} 0 n S =
          (#(properSolFinset threeAPMatrix 0 n) : ℝ) := by
        rw [typeSolCount_def, typeSolFinset_singleton_bot]
        calc ∑ x ∈ properSolFinset threeAPMatrix 0 n, solSetInd x S
            = ∑ _x ∈ properSolFinset threeAPMatrix 0 n, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun x hx ↦ solSetInd_of_subset ?_
              exact (solImg_subset_intInterval.mpr (mem_properSolFinset.mp hx).2.2).trans hS
          _ = (#(properSolFinset threeAPMatrix 0 n) : ℝ) := by simp
      have h1p3 : 1 - (p n : ℝ) ≤ 1 - (p n : ℝ) ^ 3 := by
        have hpow : (p n : ℝ) ^ 3 ≤ (p n : ℝ) := by
          simpa using pow_le_pow_of_le_one (p n).2.1 (p n).2.2 (by norm_num : 1 ≤ 3)
        linarith
      have hdiff_lb : (c₀ / 2) * (n : ℝ) ≤
          typeSolCount threeAPMatrix {⊥} 0 n S -
            ∫ T, typeSolCount threeAPMatrix {⊥} 0 n T ∂randIntSet n (p n) := by
        rw [hX_eq, hex_eq]
        have hn_ratio : (1 / 2 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ 2 / ((n : ℝ) + 2) := by
          have hn2 : (n : ℝ) + 2 ≤ 2 * (n : ℝ) := by
            have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
            linarith
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
          nlinarith
        calc (c₀ / 2) * (n : ℝ)
            = c₀ * ((1 / 2 : ℝ) * (n : ℝ)) := by ring
          _ ≤ c₀ * ((n : ℝ) ^ 2 / ((n : ℝ) + 2)) := mul_le_mul_of_nonneg_left hn_ratio hc₀.le
          _ = (c₀ * (n : ℝ) ^ 2) * (1 - (p n : ℝ)) := by rw [h1p n]; ring
          _ ≤ (#(properSolFinset threeAPMatrix 0 n) : ℝ) * (1 - (p n : ℝ)) :=
              mul_le_mul_of_nonneg_right hM_lb (sub_nonneg.mpr (p n).2.2)
          _ ≤ (#(properSolFinset threeAPMatrix 0 n) : ℝ) * (1 - (p n : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left h1p3 (Nat.cast_nonneg _)
          _ = (#(properSolFinset threeAPMatrix 0 n) : ℝ) -
                (#(properSolFinset threeAPMatrix 0 n) : ℝ) * (p n : ℝ) ^ 3 := by ring
      change δ ≤ stdRV (typeSolCount threeAPMatrix {⊥} 0 n) (randIntSet n (p n)) S
      rw [stdRV_def]
      calc δ = ((c₀ / 2) * (n : ℝ)) / (6 * (n : ℝ)) := by
            dsimp only [δ]; field_simp [hn_pos.ne']; ring
        _ ≤ (typeSolCount threeAPMatrix {⊥} 0 n S -
              ∫ T, typeSolCount threeAPMatrix {⊥} 0 n T ∂randIntSet n (p n)) / (6 * (n : ℝ)) :=
            div_le_div_of_nonneg_right hdiff_lb (by positivity)
        _ ≤ (typeSolCount threeAPMatrix {⊥} 0 n S -
              ∫ T, typeSolCount threeAPMatrix {⊥} 0 n T ∂randIntSet n (p n)) /
              Real.sqrt Var[typeSolCount threeAPMatrix {⊥} 0 n; randIntSet n (p n)] :=
            div_le_div_of_nonneg_left ((by positivity : 0 ≤ (c₀ / 2) * (n : ℝ)).trans hdiff_lb)
              hsqrt_pos hsqrt_ub
    have hexp_n : Real.exp (-2) ≤ (p n : ℝ) ^ n := by
      have h0 : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
      have h12 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hexp1 := exp_neg_two_mul_le_one_sub h0 h12
      have hexp1' : Real.exp (-2 * (1 / ((n : ℝ) + 2))) ≤ (p n : ℝ) := by
        have hp_eq : 1 - 1 / ((n : ℝ) + 2) = (p n : ℝ) := by rw [← h1p n]; ring
        exact hexp1.trans_eq hp_eq
      have hdiv_le : -2 ≤ -2 * (n : ℝ) * (1 / ((n : ℝ) + 2)) := by
        rw [← sub_nonneg]
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have heq : -2 * (n : ℝ) * (1 / ((n : ℝ) + 2)) - (-2) = 4 / ((n : ℝ) + 2) := by
          field_simp [hpos.ne']; ring
        rw [heq]; positivity
      calc Real.exp (-2)
          ≤ Real.exp (-2 * (n : ℝ) * (1 / ((n : ℝ) + 2))) := Real.exp_le_exp.mpr hdiv_le
        _ = Real.exp ((n : ℕ) * (-2 * (1 / ((n : ℝ) + 2)))) := by ring_nf
        _ = (Real.exp (-2 * (1 / ((n : ℝ) + 2)))) ^ n := Real.exp_nat_mul _ _
        _ ≤ (p n : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_nonneg _) hexp1' n
    have hm_sub : ENNReal.ofReal (Real.exp (-2)) ≤
        (randIntSet n (p n)) {S : Set ℤ | (intInterval n : Set ℤ) ⊆ S} := by
      have hprob : (randIntSet n (p n)).real {S : Set ℤ | (intInterval n : Set ℤ) ⊆ S} =
          (p n : ℝ) ^ n := by
        rw [randIntSet_def, setBernoulli_real_subset_finset (p n) Set.Subset.rfl, card_intInterval]
      have hle := ENNReal.ofReal_le_ofReal (hexp_n.trans_eq hprob.symm)
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hle
    rw [Measure.map_apply_of_aemeasurable
      (measurable_stdRV (measurable_typeSolCount threeAPMatrix {⊥} 0 n) _).aemeasurable
      isClosed_Ici.measurableSet]
    exact hm_sub.trans (measure_mono hsub_event)
  have hlim_le : ENNReal.ofReal (Real.exp (-2)) ≤
      atTop.limsup (fun n ↦
        ((randIntSet n (p n)).map
          (stdRV (typeSolCount threeAPMatrix {⊥} 0 n) (randIntSet n (p n)))) (Set.Ici δ)) := by
    rw [← Filter.limsup_const (f := (atTop : Filter ℕ)) (ENNReal.ofReal (Real.exp (-2)))]
    exact Filter.limsup_le_limsup hev_lb
  exact absurd (hlim_le.trans hport) (not_le.mpr (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))

/-- **Repaired positive concentration theorem (Section 4):** if `A` is positive and abundant,
`(solSet A b).Nonempty`, `⊥ ∈ Pset`, and `n * (1 - p n) → 0`, then
`stdRV (typeSolCount A Pset b n) (randIntSet n (p n))` converges in distribution to
`Measure.dirac 0`. -/
theorem tendstoInDistribution_dirac_zero_of_tendsto_mul_one_sub_zero
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Pset : Finset (Finpartition (Finset.univ : Finset (Fin m)))} {b : Fin r → ℤ}
    (p : ℕ → unitInterval) (hA : IsPositive A) (hAb : IsAbundant A) (hb : (solSet A b).Nonempty)
    (hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin m))) ∈ Pset)
    (hnq0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ↦ stdRV (typeSolCount A Pset b n) (randIntSet n (p n)))
      atTop id (fun n ↦ randIntSet n (p n)) (Measure.dirac 0) := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (measurable_stdRV (measurable_typeSolCount A Pset b n) _).aemeasurable)
    aemeasurable_id]
  intro f
  rw [MeasureTheory.integral_dirac]
  have hm3 : 3 ≤ m := hAb.three_le_cols
  have hrk2 : intRank A + 2 ≤ m := by
    have hle := hAb.intRank_le_compl_add_sub_two (Q := Finset.univ)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    rw [Finset.compl_univ, intRank_colSubmatrix_empty, Finset.card_univ, Fintype.card_fin,
      zero_add] at hle
    omega
  let d : ℕ := m - intRank A - 1
  have hm_rk : m - intRank A = d + 1 := by omega
  obtain ⟨c_lb, hc_lb, N₀, hN₀⟩ :=
    exists_pos_mul_pow_le_card_goodTupleFinset_two_local hA hAb hb hbot
  let c_v : ℝ := (1 / 2 : ℝ) ^ (2 * m) * c_lb
  have hc_v : 0 < c_v := by positivity
  have hp_one : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 1) := by
    have hq0 : Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa only [norm_zero] using hnq0.norm)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (p n).2.2),
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (p n).2.2))]
      exact le_mul_of_one_le_left (sub_nonneg.mpr (p n).2.2) hn1
    simpa only [sub_zero, sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hq0
  let K : ℝ := (m : ℝ) / Real.sqrt c_v
  have hK_nn : 0 ≤ K := by positivity
  have hstd_bound : ∀ᶠ n in atTop, ∀ S : Set ℤ, (intInterval n : Set ℤ) ⊆ S →
      |stdRV (typeSolCount A Pset b n) (randIntSet n (p n)) S| ≤
        K * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ))) := by
    filter_upwards [eventually_ge_atTop (max N₀ 1),
      hp_one.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hpn S hS
    have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hX_eq : typeSolCount A Pset b n S = (#(typeSolFinset A Pset b n) : ℝ) := by
      rw [typeSolCount_def]
      calc ∑ x ∈ typeSolFinset A Pset b n, solSetInd x S
          = ∑ _x ∈ typeSolFinset A Pset b n, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x hx ↦ solSetInd_of_subset ?_
            exact (solImg_subset_intInterval.mpr (mem_typeSolFinset.mp hx).2.2).trans hS
        _ = (#(typeSolFinset A Pset b n) : ℝ) := by simp
    have hnum_nn : 0 ≤ typeSolCount A Pset b n S -
        ∫ T, typeSolCount A Pset b n T ∂randIntSet n (p n) := by
      rw [hX_eq, integral_typeSolCount]
      calc (0 : ℝ) ≤ ∑ x ∈ typeSolFinset A Pset b n, (1 - (p n : ℝ) ^ #(solImg x)) :=
            Finset.sum_nonneg fun x _ ↦ sub_nonneg.mpr (pow_le_one₀ (p n).2.1 (p n).2.2)
        _ = (#(typeSolFinset A Pset b n) : ℝ) -
              ∑ x ∈ typeSolFinset A Pset b n, (p n : ℝ) ^ #(solImg x) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnum_ub : typeSolCount A Pset b n S -
        ∫ T, typeSolCount A Pset b n T ∂randIntSet n (p n) ≤
        (m : ℝ) * (n : ℝ) ^ d * ((n : ℝ) * (1 - (p n : ℝ))) := by
      rw [hX_eq, integral_typeSolCount]
      have hcard_le : #(typeSolFinset A Pset b n) ≤ n ^ (d + 1) := by
        rw [← hm_rk]
        refine (Finset.card_le_card fun x hx ↦ ?_).trans
          (by simpa [Fintype.card_fin] using card_solFinset_le A b n)
        rw [mem_typeSolFinset] at hx
        exact mem_solFinset.mpr ⟨hx.1, hx.2.2⟩
      have hcard_r : (#(typeSolFinset A Pset b n) : ℝ) ≤ (n : ℝ) ^ (d + 1) := by
        exact_mod_cast hcard_le
      calc (#(typeSolFinset A Pset b n) : ℝ) -
              ∑ x ∈ typeSolFinset A Pset b n, (p n : ℝ) ^ #(solImg x)
          = ∑ x ∈ typeSolFinset A Pset b n, (1 - (p n : ℝ) ^ #(solImg x)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ _x ∈ typeSolFinset A Pset b n, (1 - (p n : ℝ) ^ m) := by
            refine Finset.sum_le_sum fun x _ ↦ sub_le_sub_left ?_ 1
            exact pow_le_pow_of_le_one (p n).2.1 (p n).2.2
              (by simpa [Fintype.card_fin] using card_solImg_le x)
        _ = (#(typeSolFinset A Pset b n) : ℝ) * (1 - (p n : ℝ) ^ m) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ (d + 1) * ((m : ℝ) * (1 - (p n : ℝ))) :=
            mul_le_mul hcard_r (one_sub_pow_le_nat_mul_one_sub (p n) m)
              (sub_nonneg.mpr (pow_le_one₀ (p n).2.1 (p n).2.2)) (by positivity)
        _ = (m : ℝ) * (n : ℝ) ^ d * ((n : ℝ) * (1 - (p n : ℝ))) := by
            rw [pow_succ]; ring
    by_cases hp1 : (p n : ℝ) = 1
    · have hzero_num : typeSolCount A Pset b n S -
          ∫ T, typeSolCount A Pset b n T ∂randIntSet n (p n) = 0 := by
        rw [hp1, sub_self, mul_zero] at hnum_ub
        linarith
      rw [stdRV_def, hzero_num, zero_div, abs_zero]
      positivity
    · have hq_pos : 0 < 1 - (p n : ℝ) := sub_pos.mpr (lt_of_le_of_ne (p n).2.2 hp1)
      have hvar_lb : c_v * (n : ℝ) ^ (2 * d + 1) * (1 - (p n : ℝ)) ≤
          Var[typeSolCount A Pset b n; randIntSet n (p n)] := by
        have hgood_lb := hN₀ n hnN₀
        change c_lb * (n : ℝ) ^ (2 * d + 1) ≤ (#(goodTupleFinset A Pset b n 2) : ℝ) at hgood_lb
        have hcov_lb : (1 / 2 : ℝ) ^ (2 * m) * (1 - (p n : ℝ)) *
            (#(goodTupleFinset A Pset b n 2) : ℝ) ≤
            Var[typeSolCount A Pset b n; randIntSet n (p n)] := by
          rw [variance_typeSolCount_eq_sum_goodTupleFinset_two]
          calc (1 / 2 : ℝ) ^ (2 * m) * (1 - (p n : ℝ)) * (#(goodTupleFinset A Pset b n 2) : ℝ)
              = ∑ _χ ∈ goodTupleFinset A Pset b n 2, (1 / 2 : ℝ) ^ (2 * m) * (1 - (p n : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ χ ∈ goodTupleFinset A Pset b n 2,
                  pairCov (p n) (solImg (χ 0)) (solImg (χ 1)) := by
                refine Finset.sum_le_sum fun χ hχ ↦ ?_
                obtain ⟨j, hj0, hdj⟩ := (mem_goodTupleFinset.mp hχ).2 0
                have hj1 : j = 1 := by fin_cases j <;> simp_all
                rw [hj1] at hdj
                have hcov := pow_mul_one_sub_le_pairCov (p n) hdj
                have hcard : #(solImg (χ 0)) + #(solImg (χ 1)) - 1 ≤ 2 * m := by
                  have h0 : #(solImg (χ 0)) ≤ m := by
                    simpa [Fintype.card_fin] using card_solImg_le (χ 0)
                  have h1 : #(solImg (χ 1)) ≤ m := by
                    simpa [Fintype.card_fin] using card_solImg_le (χ 1)
                  omega
                have hpow : (1 / 2 : ℝ) ^ (2 * m) ≤
                    (p n : ℝ) ^ (#(solImg (χ 0)) + #(solImg (χ 1)) - 1) :=
                  (pow_le_pow_left₀ (by norm_num) hpn (2 * m)).trans
                    (pow_le_pow_of_le_one (p n).2.1 (p n).2.2 hcard)
                exact (mul_le_mul_of_nonneg_right hpow hq_pos.le).trans hcov
        calc c_v * (n : ℝ) ^ (2 * d + 1) * (1 - (p n : ℝ))
            = (1 / 2 : ℝ) ^ (2 * m) * (1 - (p n : ℝ)) * (c_lb * (n : ℝ) ^ (2 * d + 1)) := by
              dsimp only [c_v]; ring
          _ ≤ (1 / 2 : ℝ) ^ (2 * m) * (1 - (p n : ℝ)) *
                (#(goodTupleFinset A Pset b n 2) : ℝ) :=
              mul_le_mul_of_nonneg_left hgood_lb (by positivity)
          _ ≤ Var[typeSolCount A Pset b n; randIntSet n (p n)] := hcov_lb
      have hsqrt_lb : Real.sqrt c_v * (n : ℝ) ^ d * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ))) ≤
          Real.sqrt Var[typeSolCount A Pset b n; randIntSet n (p n)] := by
        have heq_sq : (Real.sqrt c_v * (n : ℝ) ^ d * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ)))) ^ 2 =
            c_v * (n : ℝ) ^ (2 * d + 1) * (1 - (p n : ℝ)) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hc_v.le, Real.sq_sqrt (by positivity),
            ← pow_mul, show d * 2 = 2 * d by ring, pow_succ]
          ring
        rw [← Real.sqrt_sq (by positivity :
          0 ≤ Real.sqrt c_v * (n : ℝ) ^ d * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ))))]
        exact Real.sqrt_le_sqrt (heq_sq.symm ▸ hvar_lb)
      have hden_pos : 0 < Real.sqrt c_v * (n : ℝ) ^ d * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ))) :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr hc_v) (pow_pos hn_pos d))
          (Real.sqrt_pos.mpr (mul_pos hn_pos hq_pos))
      have hsqrt_pos : 0 < Real.sqrt Var[typeSolCount A Pset b n; randIntSet n (p n)] :=
        hden_pos.trans_le hsqrt_lb
      rw [stdRV_def, abs_div, abs_of_nonneg hnum_nn, abs_of_pos hsqrt_pos]
      calc (typeSolCount A Pset b n S -
              ∫ T, typeSolCount A Pset b n T ∂randIntSet n (p n)) /
              Real.sqrt Var[typeSolCount A Pset b n; randIntSet n (p n)]
          ≤ ((m : ℝ) * (n : ℝ) ^ d * ((n : ℝ) * (1 - (p n : ℝ)))) /
              Real.sqrt Var[typeSolCount A Pset b n; randIntSet n (p n)] :=
            div_le_div_of_nonneg_right hnum_ub hsqrt_pos.le
        _ ≤ ((m : ℝ) * (n : ℝ) ^ d * ((n : ℝ) * (1 - (p n : ℝ)))) /
              (Real.sqrt c_v * (n : ℝ) ^ d * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ)))) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hsqrt_lb
        _ = K * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ))) := by
            have hnq_pos : 0 < (n : ℝ) * (1 - (p n : ℝ)) := mul_pos hn_pos hq_pos
            have hsq : (n : ℝ) * (1 - (p n : ℝ)) =
                Real.sqrt ((n : ℝ) * (1 - (p n : ℝ))) * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ))) :=
              (Real.mul_self_sqrt hnq_pos.le).symm
            rw [eq_comm]; dsimp only [K]
            rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
            calc (m : ℝ) * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ))) *
                  (Real.sqrt c_v * (n : ℝ) ^ d * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ))))
                = (m : ℝ) * (n : ℝ) ^ d *
                    (Real.sqrt ((n : ℝ) * (1 - (p n : ℝ))) *
                      Real.sqrt ((n : ℝ) * (1 - (p n : ℝ)))) * Real.sqrt c_v := by ring
              _ = (m : ℝ) * (n : ℝ) ^ d * ((n : ℝ) * (1 - (p n : ℝ))) * Real.sqrt c_v := by
                    rw [← hsq]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_cont⟩ :=
    Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := 0)) (ε / 2) (half_pos hε)
  have hK_tend : Tendsto (fun n : ℕ ↦ K * Real.sqrt ((n : ℝ) * (1 - (p n : ℝ)))) atTop (𝓝 0) := by
    have hsqrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * (1 - (p n : ℝ)))) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hnq0.sqrt
    simpa only [mul_zero] using hsqrt_tend.const_mul K
  have hcompl_tend : Tendsto (fun n : ℕ ↦ 2 * (‖f‖ + 1) * (1 - (p n : ℝ) ^ n)) atTop (𝓝 0) := by
    have h1pn : Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnq0
        (Eventually.of_forall fun n ↦ sub_nonneg.mpr (pow_le_one₀ (p n).2.1 (p n).2.2))
        (Eventually.of_forall fun n ↦ one_sub_pow_le_nat_mul_one_sub (p n) n)
    simpa only [mul_zero] using h1pn.const_mul (2 * (‖f‖ + 1))
  refine eventually_atTop.mp ?_
  filter_upwards [hstd_bound, hK_tend.eventually (gt_mem_nhds hδ_pos),
    hcompl_tend.eventually (gt_mem_nhds (half_pos hε))] with n hn_std hK_lt hcomp_lt
  let Y : Set ℤ → ℝ := stdRV (typeSolCount A Pset b n) (randIntSet n (p n))
  let E : Set (Set ℤ) := {S : Set ℤ | (intInterval n : Set ℤ) ⊆ S}
  have hmE : MeasurableSet E := measurableSet_subset_finset (intInterval n)
  have hmY : Measurable Y := measurable_stdRV (measurable_typeSolCount A Pset b n) _
  have hmfY : Measurable (fun S ↦ f (Y S)) := f.continuous.measurable.comp hmY
  have hf_int : Integrable (fun S ↦ |f (Y S) - f 0|) (randIntSet n (p n)) := by
    refine Integrable.of_bound ?_ (2 * ‖f‖) (ae_of_all _ fun S ↦ ?_)
    · exact (continuous_abs.measurable.comp (hmfY.sub measurable_const)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      calc |f (Y S) - f 0| ≤ |f (Y S)| + |f 0| := abs_sub _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := by ring
  have hf_int' : Integrable (fun S ↦ f (Y S) - f 0) (randIntSet n (p n)) := by
    refine Integrable.of_bound ?_ (2 * ‖f‖) (ae_of_all _ fun S ↦ ?_)
    · exact (hmfY.sub measurable_const).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      calc |f (Y S) - f 0| ≤ |f (Y S)| + |f 0| := abs_sub _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := by ring
  have hfY_int : Integrable (fun S ↦ f (Y S)) (randIntSet n (p n)) := by
    refine Integrable.of_bound ?_ ‖f‖ (ae_of_all _ fun S ↦ ?_)
    · exact hmfY.aestronglyMeasurable
    · exact f.norm_coe_le_norm _
  have hint_sub : ∫ S, f (Y S) ∂randIntSet n (p n) - f 0 =
      ∫ S, (f (Y S) - f 0) ∂randIntSet n (p n) := by
    rw [integral_sub hfY_int (integrable_const _), integral_const, probReal_univ, one_smul]
  simp only [id_eq]
  rw [Real.dist_eq, hint_sub]
  have hsplit : ∫ S, |f (Y S) - f 0| ∂randIntSet n (p n) =
      (∫ S in E, |f (Y S) - f 0| ∂randIntSet n (p n)) +
        (∫ S in Eᶜ, |f (Y S) - f 0| ∂randIntSet n (p n)) :=
    (integral_add_compl hmE hf_int).symm
  have hE_int : ∫ S in E, |f (Y S) - f 0| ∂randIntSet n (p n) ≤ ε / 2 := by
    calc ∫ S in E, |f (Y S) - f 0| ∂randIntSet n (p n)
        ≤ ∫ _S in E, (ε / 2) ∂randIntSet n (p n) := by
          refine setIntegral_mono_on hf_int.integrableOn (integrableOn_const) hmE fun S hS ↦ ?_
          have hYS : dist (Y S) 0 < δ := by
            rw [Real.dist_eq, sub_zero]
            exact (hn_std S hS).trans_lt hK_lt
          exact (hδ_cont hYS).le
      _ = (randIntSet n (p n)).real E * (ε / 2) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
          ((measureReal_mono (Set.subset_univ E)).trans_eq probReal_univ) (by positivity)
      _ = ε / 2 := one_mul _
  have hEc_int : ∫ S in Eᶜ, |f (Y S) - f 0| ∂randIntSet n (p n) < ε / 2 := by
    have hprob_c : (randIntSet n (p n)).real Eᶜ = 1 - (p n : ℝ) ^ n := by
      rw [probReal_compl_eq_one_sub hmE, randIntSet_def,
        setBernoulli_real_subset_finset (p n) Set.Subset.rfl, card_intInterval]
    calc ∫ S in Eᶜ, |f (Y S) - f 0| ∂randIntSet n (p n)
        ≤ ∫ _S in Eᶜ, (2 * (‖f‖ + 1)) ∂randIntSet n (p n) := by
          refine setIntegral_mono_on hf_int.integrableOn (integrableOn_const) hmE.compl
            fun S _ ↦ ?_
          calc |f (Y S) - f 0| ≤ |f (Y S)| + |f 0| := abs_sub _ _
            _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
            _ ≤ 2 * (‖f‖ + 1) := by linarith
      _ = (randIntSet n (p n)).real Eᶜ * (2 * (‖f‖ + 1)) := by rw [setIntegral_const, smul_eq_mul]
      _ = 2 * (‖f‖ + 1) * (1 - (p n : ℝ) ^ n) := by rw [hprob_c]; ring
      _ < ε / 2 := hcomp_lt
  calc |∫ S, (f (Y S) - f 0) ∂randIntSet n (p n)|
      ≤ ∫ S, |f (Y S) - f 0| ∂randIntSet n (p n) := abs_integral_le_integral_abs
    _ = (∫ S in E, |f (Y S) - f 0| ∂randIntSet n (p n)) +
          (∫ S in Eᶜ, |f (Y S) - f 0| ∂randIntSet n (p n)) := hsplit
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hE_int hEc_int
    _ = ε := add_halves ε

/-- **Joint 3-periodic oscillating witness:** for `threeAPMatrix = [[1, -2, 1]]`, `Pset = {⊥}`,
`b = 0`, and the 3-periodic sequence `p n` cycling through `1 / 2`, `1 - (n + 2)^(-1/2)`, and
`(n + 2)^(-1/2)`, every hypothesis of `tendstoInDistribution_stdRV_proper` holds simultaneously
even though `p` visits all three limit regimes `a = 1/2`, `a = 1`, and `a = 0`. -/
theorem threeAPMatrix_oscillating_tendstoInDistribution_stdRV :
    let p : ℕ → unitInterval := fun n ↦
      if n % 3 = 0 then ⟨1 / 2, by norm_num, by norm_num⟩
      else if n % 3 = 1 then
        ⟨1 - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)),
          sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast (by omega : 1 ≤ n + 2)) (by norm_num)),
          sub_le_self 1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
      else
        ⟨((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)),
          Real.rpow_nonneg (Nat.cast_nonneg _) _,
          Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast (by omega : 1 ≤ n + 2)) (by norm_num)⟩
    TendstoInDistribution (fun n ↦ stdRV (typeSolCount threeAPMatrix {⊥} 0 n) (randIntSet n (p n)))
      atTop id (fun n ↦ randIntSet n (p n)) (gaussianReal 0 1) := by
  intro p
  have hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h4 : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 2)
    have h1_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_half : (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    have hrpow_half : ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
      have hsq : ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by push_cast; nlinarith
      calc ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
          = Real.sqrt ((n + 2 : ℕ) : ℝ) := Real.sqrt_eq_rpow _ |>.symm
        _ ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
    have hrem : ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      have hhalf4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h4 (by norm_num)
        _ = 1 / 2 := hhalf4
    change (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) * (1 - (p n : ℝ))
    dsimp only [p]
    split_ifs with h0 h1
    · change (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) * (1 - (1 / 2 : ℝ))
      linarith
    · have hrpow : ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
          ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_one_add' h1_pos.le (by norm_num)]; norm_num
      change (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
        (n : ℝ) * (1 - (1 - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))))
      rw [show 1 - (1 - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
          ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) by ring, hrpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hn_half (Real.rpow_nonneg h1_pos.le _)
    · change (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
        (n : ℝ) * (1 - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
      have h12 : (1 / 2 : ℝ) ≤ 1 - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
      calc (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
          ≤ (n : ℝ) * (1 / 2 : ℝ) := by linarith
        _ ≤ (n : ℝ) * (1 - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg n)
  have hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ systemDensity threeAPMatrix)
      atTop atTop := by
    rw [systemDensity_threeAPMatrix]
    refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h4 : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 2)
    have h1_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_half : (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    have hrem : ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      have hhalf4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h4 (by norm_num)
        _ = 1 / 2 := hhalf4
    have hrpow_quarter : ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) =
        ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_mul h1_pos.le, ← Real.rpow_one_add' h1_pos.le (by norm_num)]; norm_num
    have hpow_half : (((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ) ≤
        (1 / 2 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg h1_pos.le _) hrem (by norm_num)
    change (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ (n : ℝ) * (p n : ℝ) ^ (3 / 2 : ℝ)
    dsimp only [p]
    split_ifs with h0 h1
    · change (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
        (n : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)
      rw [hrpow_quarter, ← mul_assoc]
      exact mul_le_mul hn_half hpow_half (Real.rpow_nonneg (Real.rpow_nonneg h1_pos.le _) _)
        (Nat.cast_nonneg n)
    · change (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
        (n : ℝ) * (1 - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ)
      have hp_half : (1 / 2 : ℝ) ≤ 1 - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
      have hpow_p : (((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ) ≤
          (1 - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ) :=
        hpow_half.trans (Real.rpow_le_rpow (by norm_num) hp_half (by norm_num))
      rw [hrpow_quarter, ← mul_assoc]
      exact mul_le_mul hn_half hpow_p (Real.rpow_nonneg (Real.rpow_nonneg h1_pos.le _) _)
        (Nat.cast_nonneg n)
    · change (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤
        (n : ℝ) * (((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (3 / 2 : ℝ)
      rw [hrpow_quarter, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hn_half
        (Real.rpow_nonneg (Real.rpow_nonneg h1_pos.le _) _)
  exact tendstoInDistribution_stdRV_proper isPositive_threeAPMatrix isAbundant_threeAPMatrix
    ⟨0, by simp [mem_solSet]⟩ p hnq hdens

end ConclusionAndNecessity

end Papers.arxiv_2111_03526
