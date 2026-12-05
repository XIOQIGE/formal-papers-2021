module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.CoordChain

/-!
# Post-Magnetization Couplings: Construction, Marginals, and Absorption

This module constructs the literal and zero-discrepancy-absorbed post-magnetization couplings
from Lemma `\thlabel{postmagcoupling}` in Section 4 of Heejune Kim, *Cutoff phenomenon of the
Glauber dynamics for the Ising model on complete multipartite graphs in the high temperature regime*
(`arXiv:2102.05279`), proving their exact Glauber marginals and path-space absorption properties.

## Main declarations

- **Interior overlap region and coordinate discrepancy**:
  `InThetaBlock`, `InTheta`, `coordDiffR`, `coordV_sub_eq_coordDiffR`, `coordDiffR_eq_zero_iff`.
- **Literal and absorbed post-magnetization couplings**:
  `matchedCount`, `sitePairStep`, `zeroDiffBlockPerm`, `postMagMatrix`, `postMagRowStochastic`,
  `postMagKernel`, `postMagAbsorbedMatrix`, `postMagAbsorbedRowStochastic`, `postMagAbsorbedKernel`,
  `sum_postMagMatrix_snd_eq_glauberMatrix`, `sum_postMagMatrix_fst_eq_glauberMatrix`,
  `isStochasticMatrix_postMagMatrix`, `markovChainLaw_postMagKernel_marginals`,
  `sum_postMagAbsorbedMatrix_snd_eq_glauberMatrix`,
  `sum_postMagAbsorbedMatrix_fst_eq_glauberMatrix`, `isStochasticMatrix_postMagAbsorbedMatrix`,
  `markovChainLaw_postMagAbsorbedKernel_marginals`.
- **Part (i) absorption**:
  `postMagMatrix_eq_zero_of_mag_ne`, `postMagAbsorbedMatrix_eq_zero_of_mag_ne`,
  `postMagAbsorbedMatrix_eq_zero_of_coordDiffR_ne`, `ae_configToMagState_eq_postMagKernel`,
  `ae_coordDiffR_eq_zero_postMagAbsorbedKernel`.

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Interior overlap region $\Theta_i$, $\Theta$ (lines 906–910): `InThetaBlock`, `InTheta`.
- Coordinate discrepancy $R^{(i)}$: `coordDiffR`.
- `\thlabel{postmagcoupling}` coupling construction, marginals, and part (i) absorption:
  `postMagMatrix`, `postMagKernel`, `postMagAbsorbedMatrix`, `postMagAbsorbedKernel`,
  `markovChainLaw_postMagKernel_marginals`, `markovChainLaw_postMagAbsorbedKernel_marginals`,
  `ae_configToMagState_eq_postMagKernel`, `ae_coordDiffR_eq_zero_postMagAbsorbedKernel`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05279

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal

section PostMagSetup

/-- Per-block interior overlap region $\Theta_i$ relative to reference configuration `ref`. -/
def InThetaBlock {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (σ : Config sizes) : Prop :=
  (sizes i : ℝ) / 16 ≤ (coordU sizes ref σ i : ℝ) ∧
    (sizes i : ℝ) / 16 ≤ (posSpinCount sizes ref i : ℝ) - (coordU sizes ref σ i : ℝ) ∧
    (sizes i : ℝ) / 16 ≤ (coordV sizes ref σ i : ℝ) ∧
    (sizes i : ℝ) / 16 ≤ (negSpinCount sizes ref i : ℝ) - (coordV sizes ref σ i : ℝ)

theorem inThetaBlock_def {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (σ : Config sizes) :
    InThetaBlock sizes ref i σ =
      ((sizes i : ℝ) / 16 ≤ (coordU sizes ref σ i : ℝ) ∧
        (sizes i : ℝ) / 16 ≤ (posSpinCount sizes ref i : ℝ) - (coordU sizes ref σ i : ℝ) ∧
        (sizes i : ℝ) / 16 ≤ (coordV sizes ref σ i : ℝ) ∧
        (sizes i : ℝ) / 16 ≤ (negSpinCount sizes ref i : ℝ) - (coordV sizes ref σ i : ℝ)) := rfl

@[simp, grind =]
theorem inThetaBlock_iff {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes) (i : Fin m)
    (σ : Config sizes) :
    InThetaBlock sizes ref i σ ↔
      (sizes i : ℝ) / 16 ≤ (coordU sizes ref σ i : ℝ) ∧
        (sizes i : ℝ) / 16 ≤ (posSpinCount sizes ref i : ℝ) - (coordU sizes ref σ i : ℝ) ∧
        (sizes i : ℝ) / 16 ≤ (coordV sizes ref σ i : ℝ) ∧
        (sizes i : ℝ) / 16 ≤ (negSpinCount sizes ref i : ℝ) - (coordV sizes ref σ i : ℝ) := Iff.rfl

/-- Global interior overlap region $\Theta = \bigcap_{i=1}^m \Theta_i$. -/
def InTheta {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) : Prop :=
  ∀ i : Fin m, InThetaBlock sizes ref i σ

theorem inTheta_def {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) :
    InTheta sizes ref σ = ∀ i : Fin m, InThetaBlock sizes ref i σ := rfl

@[simp, grind =]
theorem inTheta_iff {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) :
    InTheta sizes ref σ ↔ ∀ i : Fin m, InThetaBlock sizes ref i σ := Iff.rfl

/-- Coordinate discrepancy $R^{(i)}(\sigma, \sigma') = U_i(\sigma') - U_i(\sigma)$. -/
def coordDiffR {m : ℕ} (sizes : Fin m → ℕ) (ref σ σ' : Config sizes) (i : Fin m) : ℝ :=
  (coordU sizes ref σ' i : ℝ) - (coordU sizes ref σ i : ℝ)

theorem coordDiffR_def {m : ℕ} (sizes : Fin m → ℕ) (ref σ σ' : Config sizes) (i : Fin m) :
    coordDiffR sizes ref σ σ' i = (coordU sizes ref σ' i : ℝ) - (coordU sizes ref σ i : ℝ) := rfl

@[simp, grind =]
theorem coordDiffR_self {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes) (i : Fin m) :
    coordDiffR sizes ref σ σ i = 0 := by simp [coordDiffR_def]

theorem coordDiffR_neg {m : ℕ} (sizes : Fin m → ℕ) (ref σ σ' : Config sizes) (i : Fin m) :
    coordDiffR sizes ref σ' σ i = -coordDiffR sizes ref σ σ' i := by simp [coordDiffR_def]

/-- When `configToMagState sizes σ = configToMagState sizes σ'`,
$V_i(\sigma') - V_i(\sigma) = R^{(i)}(\sigma, \sigma')$. -/
theorem coordV_sub_eq_coordDiffR {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes)
    {σ σ' : Config sizes} (hmag : configToMagState sizes σ = configToMagState sizes σ')
    (i : Fin m) :
    (coordV sizes ref σ' i : ℝ) - (coordV sizes ref σ i : ℝ) = coordDiffR sizes ref σ σ' i := by
  have hu : (posSpinCount sizes σ i : ℝ) = (posSpinCount sizes σ' i : ℝ) := by
    exact_mod_cast congrArg (fun x : Fin (sizes i + 1) ↦ x.1) (congrFun hmag i)
  have hs := congrArg (Nat.cast (R := ℝ)) (posSpinCount_eq_coordU_add sizes ref σ i)
  have hs' := congrArg (Nat.cast (R := ℝ)) (posSpinCount_eq_coordU_add sizes ref σ' i)
  rw [Nat.cast_add, Nat.cast_sub (coordV_le_negSpinCount sizes ref σ i)] at hs
  rw [Nat.cast_add, Nat.cast_sub (coordV_le_negSpinCount sizes ref σ' i)] at hs'
  rw [coordDiffR_def]; linarith

/-- Under equal magnetizations, `coordDiffR sizes ref σ σ' i = 0` iff both `(coordU, coordV)`
coordinates match on block `i`. -/
theorem coordDiffR_eq_zero_iff {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes)
    {σ σ' : Config sizes} (hmag : configToMagState sizes σ = configToMagState sizes σ')
    (i : Fin m) :
    coordDiffR sizes ref σ σ' i = 0 ↔
      coordU sizes ref σ i = coordU sizes ref σ' i ∧
        coordV sizes ref σ i = coordV sizes ref σ' i := by
  have hV := coordV_sub_eq_coordDiffR sizes ref hmag i
  constructor
  · intro h0
    have hU : (coordU sizes ref σ' i : ℝ) = (coordU sizes ref σ i : ℝ) := by
      rw [coordDiffR_def] at h0; linarith
    have hVr : (coordV sizes ref σ' i : ℝ) = (coordV sizes ref σ i : ℝ) := by linarith
    exact ⟨(Nat.cast_inj (R := ℝ)).mp hU.symm, (Nat.cast_inj (R := ℝ)).mp hVr.symm⟩
  · rintro ⟨hU, _⟩; simp [coordDiffR_def, hU]

theorem inThetaBlock_upper_bounds {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) {ref : Config sizes} (href : IsGoodConfig sizes ref)
    {i : Fin m} {σ : Config sizes} (hσ : InThetaBlock sizes ref i σ) :
    (coordU sizes ref σ i : ℝ) ≤ 11 * (sizes i : ℝ) / 16 ∧
      (posSpinCount sizes ref i : ℝ) - (coordU sizes ref σ i : ℝ) ≤ 11 * (sizes i : ℝ) / 16 ∧
      (coordV sizes ref σ i : ℝ) ≤ 11 * (sizes i : ℝ) / 16 ∧
      (negSpinCount sizes ref i : ℝ) - (coordV sizes ref σ i : ℝ) ≤ 11 * (sizes i : ℝ) / 16 := by
  have hu_le := posSpinCount_le_three_quarters_of_isGoodConfig hn href i
  have hv_le := negSpinCount_le_three_quarters_of_isGoodConfig hn href i
  rcases hσ with ⟨hU, hB, hV, hC⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Number of sites `w` in block `i` where `σ' ⟨i, w⟩ = σ ⟨i, v⟩`. -/
def matchedCount {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes)
    (i : Fin m) (v : Fin (sizes i)) : ℕ :=
  (Finset.univ.filter fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩).card

theorem matchedCount_def {m : ℕ} (sizes : Fin m → ℕ) (σ σ' : Config sizes)
    (i : Fin m) (v : Fin (sizes i)) :
    matchedCount sizes σ σ' i v =
      (Finset.univ.filter fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩).card := rfl

theorem matchedCount_pos_of_mag_eq {m : ℕ} (sizes : Fin m → ℕ) {σ σ' : Config sizes}
    (hmag : configToMagState sizes σ = configToMagState sizes σ') (i : Fin m)
    (v : Fin (sizes i)) : 0 < matchedCount sizes σ σ' i v := by
  have hpos_eq : posSpinCount sizes σ' i = posSpinCount sizes σ i := by
    exact_mod_cast (congrArg (fun x : Fin (sizes i + 1) ↦ x.1) (congrFun hmag i)).symm
  have hneg_eq : negSpinCount sizes σ' i = negSpinCount sizes σ i := by
    rw [negSpinCount_def, negSpinCount_def, hpos_eq]
  cases hbv : σ ⟨i, v⟩
  · have hm : matchedCount sizes σ σ' i v = negSpinCount sizes σ' i := by
      simp [matchedCount, negSpinCount_eq_card_filter, hbv]
    rw [hm, hneg_eq, negSpinCount_eq_card_filter]
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hbv⟩⟩
  · have hm : matchedCount sizes σ σ' i v = posSpinCount sizes σ' i := by
      simp [matchedCount, posSpinCount_eq_card_filter, hbv]
    rw [hm, hpos_eq, posSpinCount_eq_card_filter]
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hbv⟩⟩

theorem matchedCount_eq_pos_or_neg {m : ℕ} (sizes : Fin m → ℕ) {σ σ' : Config sizes}
    (hmag : configToMagState sizes σ = configToMagState sizes σ') (i : Fin m)
    (v : Fin (sizes i)) :
    (matchedCount sizes σ σ' i v : ℝ) =
      if σ ⟨i, v⟩ then (posSpinCount sizes σ i : ℝ) else (negSpinCount sizes σ i : ℝ) := by
  have hpos_eq : posSpinCount sizes σ' i = posSpinCount sizes σ i := by
    exact_mod_cast (congrArg (fun x : Fin (sizes i + 1) ↦ x.1) (congrFun hmag i)).symm
  have hneg_eq : negSpinCount sizes σ' i = negSpinCount sizes σ i := by
    rw [negSpinCount_def, negSpinCount_def, hpos_eq]
  cases hbv : σ ⟨i, v⟩
  · have h1 : (Finset.univ.filter fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = false).card =
        negSpinCount sizes σ' i := (negSpinCount_eq_card_filter sizes σ' i).symm
    simp only [matchedCount, hbv, Bool.false_eq_true, ↓reduceIte, h1, hneg_eq]
  · have h1 : (Finset.univ.filter fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = true).card =
        posSpinCount sizes σ' i := (posSpinCount_eq_card_filter sizes σ' i).symm
    simp only [matchedCount, hbv, ↓reduceIte, h1, hpos_eq]

/-- One-step coupled weight at site `⟨i, v⟩` of `σ` and site `⟨i, w⟩` of `σ'`. -/
noncomputable def sitePairStep {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ τ' : Config sizes) : ℝ :=
  (totalVertices sizes : ℝ)⁻¹ *
    ((if τ = Function.update σ ⟨i, v⟩ true ∧ τ' = Function.update σ' ⟨i, w⟩ true then
        rPlus β (meanField sizes σ i) else 0) +
      (if τ = Function.update σ ⟨i, v⟩ false ∧ τ' = Function.update σ' ⟨i, w⟩ false then
        rMinus β (meanField sizes σ i) else 0))

theorem sitePairStep_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ τ' : Config sizes) :
    sitePairStep sizes β σ σ' i v w τ τ' =
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ = Function.update σ ⟨i, v⟩ true ∧ τ' = Function.update σ' ⟨i, w⟩ true then
            rPlus β (meanField sizes σ i) else 0) +
          (if τ = Function.update σ ⟨i, v⟩ false ∧ τ' = Function.update σ' ⟨i, w⟩ false then
            rMinus β (meanField sizes σ i) else 0)) := rfl

theorem sitePairStep_nonneg {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ τ' : Config sizes) :
    0 ≤ sitePairStep sizes β σ σ' i v w τ τ' := by
  dsimp only [sitePairStep]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (add_nonneg ?_ ?_)
  · split_ifs
    · exact (rPlus_pos β _).le
    · exact le_rfl
  · split_ifs
    · exact (rMinus_pos β _).le
    · exact le_rfl

private lemma glauberMatrix_eq_sum_siteUpdate {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ τ : Config sizes) :
    glauberMatrix sizes β σ τ =
      (totalVertices sizes : ℝ)⁻¹ * ∑ i : Fin m, ∑ v : Fin (sizes i),
        ((if τ = Function.update σ ⟨i, v⟩ true then rPlus β (meanField sizes σ i) else 0) +
          (if τ = Function.update σ ⟨i, v⟩ false then rMinus β (meanField sizes σ i) else 0)) := by
  have hn0 : (totalVertices sizes : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [glauberMatrix_def, Matrix.uniformizedChain_apply]
  have h1 : (1 : Matrix (Config sizes) (Config sizes) ℝ) σ τ = (totalVertices sizes : ℝ)⁻¹ *
      ∑ _u : MultipartiteVertex sizes, if τ = σ then (1 : ℝ) else 0 := by
    by_cases hst : σ = τ
    · subst hst; simp only [Matrix.one_apply_eq, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        card_multipartiteVertex, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn0]
    · simp only [Matrix.one_apply_ne hst, Ne.symm hst, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  have hgen : (totalVertices sizes : ℝ)⁻¹ *
        isingGlauberGenerator β (multipartiteCoupling sizes) 0 σ τ =
      (totalVertices sizes : ℝ)⁻¹ *
        ∑ u : MultipartiteVertex sizes,
          isingSingleSiteGenerator β (multipartiteCoupling sizes) 0 u σ τ := by
    rw [isingGlauberGenerator_apply]
  rw [h1, hgen, ← mul_add, ← Finset.sum_add_distrib, Fintype.sum_sigma]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [isingSingleSiteGenerator_apply, isingGlauberFlipRate_multipartite]
  cases hσ : σ ⟨i, v⟩
  · have hup_f : Function.update σ ⟨i, v⟩ false = σ := by
      ext u; by_cases hu : u = ⟨i, v⟩
      · subst hu; simp [hσ]
      · simp [hu]
    have hup_t : Function.update σ ⟨i, v⟩ true = isingFlipSite σ ⟨i, v⟩ := by
      ext u; by_cases hu : u = ⟨i, v⟩
      · subst hu; simp [isingFlipSite_same, hσ]
      · simp [hu]
    rw [hup_f, hup_t]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hflip : τ = isingFlipSite σ ⟨i, v⟩
    · subst hflip; simp only [↓reduceIte, isingFlipSite_ne_self σ ⟨i, v⟩, add_zero, zero_add]
    · by_cases heq : τ = σ
      · subst heq; simp only [hflip, ↓reduceIte, zero_add]
        linarith [rPlus_add_rMinus β (meanField sizes τ i)]
      · simp [hflip, heq]
  · have hup_t : Function.update σ ⟨i, v⟩ true = σ := by
      ext u; by_cases hu : u = ⟨i, v⟩
      · subst hu; simp [hσ]
      · simp [hu]
    have hup_f : Function.update σ ⟨i, v⟩ false = isingFlipSite σ ⟨i, v⟩ := by
      ext u; by_cases hu : u = ⟨i, v⟩
      · subst hu; simp [isingFlipSite_same, hσ]
      · simp [hu]
    rw [hup_t, hup_f]; simp only [↓reduceIte]
    by_cases hflip : τ = isingFlipSite σ ⟨i, v⟩
    · subst hflip; simp only [↓reduceIte, isingFlipSite_ne_self σ ⟨i, v⟩, zero_add]
    · by_cases heq : τ = σ
      · subst heq; simp only [hflip, ↓reduceIte, add_zero]
        linarith [rPlus_add_rMinus β (meanField sizes τ i)]
      · simp [hflip, heq]

/-- Helper bijection witnessing equal `(U_i, V_i)` on block `i`. -/
noncomputable def zeroDiffBlockPerm {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes)
    (σ σ' : Config sizes) (i : Fin m) : Equiv.Perm (Fin (sizes i)) := by
  classical
  exact if h : coordU sizes ref σ i = coordU sizes ref σ' i ∧
      coordV sizes ref σ i = coordV sizes ref σ' i
    then
      let σ₀ : Config sizes := fun u ↦ if u.1 = i then σ' u else σ u
      have hcoord : configToTwoMCoord sizes ref σ₀ = configToTwoMCoord sizes ref σ := by
        rw [configToTwoMCoord_eq_iff]; intro j
        by_cases hj : j = i
        · subst hj; exact ⟨(by simp [coordU_def, σ₀] :
              coordU sizes ref σ₀ j = coordU sizes ref σ' j).trans h.1.symm,
            (by simp [coordV_def, σ₀] :
              coordV sizes ref σ₀ j = coordV sizes ref σ' j).trans h.2.symm⟩
        · exact ⟨by simp [coordU_def, σ₀, hj], by simp [coordV_def, σ₀, hj]⟩
      (Classical.choose (exists_blockPermConfig_eq_of_configToTwoMCoord_eq sizes hcoord)) i
    else Equiv.refl (Fin (sizes i))

theorem zeroDiffBlockPerm_spec {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes)
    {σ σ' : Config sizes} (hmag : configToMagState sizes σ = configToMagState sizes σ')
    {i : Fin m} (hR : coordDiffR sizes ref σ σ' i = 0) (v : Fin (sizes i)) :
    ref ⟨i, zeroDiffBlockPerm sizes ref σ σ' i v⟩ = ref ⟨i, v⟩ ∧
      σ' ⟨i, zeroDiffBlockPerm sizes ref σ σ' i v⟩ = σ ⟨i, v⟩ := by
  classical
  have huv := (coordDiffR_eq_zero_iff sizes ref hmag i).mp hR
  dsimp only [zeroDiffBlockPerm]
  split_ifs
  set σ₀ : Config sizes := fun u ↦ if u.1 = i then σ' u else σ u
  have hcoord : configToTwoMCoord sizes ref σ₀ = configToTwoMCoord sizes ref σ := by
    rw [configToTwoMCoord_eq_iff]; intro j
    by_cases hj : j = i
    · subst hj
      exact ⟨(by simp [coordU_def, σ₀] : coordU sizes ref σ₀ j = coordU sizes ref σ' j).trans
          huv.1.symm,
        (by simp [coordV_def, σ₀] : coordV sizes ref σ₀ j = coordV sizes ref σ' j).trans
          huv.2.symm⟩
    · exact ⟨by simp [coordU_def, σ₀, hj], by simp [coordV_def, σ₀, hj]⟩
  have hspec := Classical.choose_spec
    (exists_blockPermConfig_eq_of_configToTwoMCoord_eq sizes hcoord)
  have h1 := congrFun hspec.1 ⟨i, v⟩
  have h2 := congrFun hspec.2 ⟨i, v⟩
  simp only [blockPermConfig_apply, σ₀, ↓reduceIte] at h1 h2; exact ⟨h1, h2⟩

/-- **Literal post-magnetization coupling transition matrix** from `\thlabel{postmagcoupling}`. -/
noncomputable def postMagMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ :=
  Matrix.of fun p q ↦
    if configToMagState sizes p.1 = configToMagState sizes p.2 then
      ∑ i : Fin m, ∑ v : Fin (sizes i),
        ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ p.2 ⟨i, w⟩ = p.1 ⟨i, v⟩),
          (matchedCount sizes p.1 p.2 i v : ℝ)⁻¹ *
            sitePairStep sizes β p.1 p.2 i v w q.1 q.2
    else
      glauberMatrix sizes β p.1 q.1 * glauberMatrix sizes β p.2 q.2

theorem postMagMatrix_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) :
    postMagMatrix sizes β = Matrix.of fun p q ↦
      if configToMagState sizes p.1 = configToMagState sizes p.2 then
        ∑ i : Fin m, ∑ v : Fin (sizes i),
          ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ p.2 ⟨i, w⟩ = p.1 ⟨i, v⟩),
            (matchedCount sizes p.1 p.2 i v : ℝ)⁻¹ *
              sitePairStep sizes β p.1 p.2 i v w q.1 q.2
      else
        glauberMatrix sizes β p.1 q.1 * glauberMatrix sizes β p.2 q.2 := rfl

/-- **Absorbed post-magnetization coupling transition matrix** used in `\thlabel{upperbound}`. -/
noncomputable def postMagAbsorbedMatrix {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (ref : Config sizes) :
    Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ :=
  Matrix.of fun p q ↦
    if configToMagState sizes p.1 = configToMagState sizes p.2 then
      ∑ i : Fin m, ∑ v : Fin (sizes i),
        if coordDiffR sizes ref p.1 p.2 i = 0 then
          sitePairStep sizes β p.1 p.2 i v (zeroDiffBlockPerm sizes ref p.1 p.2 i v) q.1 q.2
        else
          ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ p.2 ⟨i, w⟩ = p.1 ⟨i, v⟩),
            (matchedCount sizes p.1 p.2 i v : ℝ)⁻¹ *
              sitePairStep sizes β p.1 p.2 i v w q.1 q.2
    else
      glauberMatrix sizes β p.1 q.1 * glauberMatrix sizes β p.2 q.2

theorem postMagAbsorbedMatrix_def {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ) (ref : Config sizes) :
    postMagAbsorbedMatrix sizes β ref = Matrix.of fun p q ↦
      if configToMagState sizes p.1 = configToMagState sizes p.2 then
        ∑ i : Fin m, ∑ v : Fin (sizes i),
          if coordDiffR sizes ref p.1 p.2 i = 0 then
            sitePairStep sizes β p.1 p.2 i v (zeroDiffBlockPerm sizes ref p.1 p.2 i v) q.1 q.2
          else
            ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ p.2 ⟨i, w⟩ = p.1 ⟨i, v⟩),
              (matchedCount sizes p.1 p.2 i v : ℝ)⁻¹ *
                sitePairStep sizes β p.1 p.2 i v w q.1 q.2
      else
        glauberMatrix sizes β p.1 q.1 * glauberMatrix sizes β p.2 q.2 := rfl

private lemma sum_sitePairStep_left {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ' : Config sizes) :
    ∑ τ : Config sizes, sitePairStep sizes β σ σ' i v w τ τ' =
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ' = Function.update σ' ⟨i, w⟩ true then rPlus β (meanField sizes σ i) else 0) +
          (if τ' = Function.update σ' ⟨i, w⟩ false then
              rMinus β (meanField sizes σ i) else 0)) := by
  simp only [sitePairStep, ← Finset.mul_sum]; congr 1
  simp only [ite_and, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_sitePairStep_right {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (σ σ' : Config sizes) (i : Fin m) (v w : Fin (sizes i)) (τ : Config sizes) :
    ∑ τ' : Config sizes, sitePairStep sizes β σ σ' i v w τ τ' =
      (totalVertices sizes : ℝ)⁻¹ *
        ((if τ = Function.update σ ⟨i, v⟩ true then rPlus β (meanField sizes σ i) else 0) +
          (if τ = Function.update σ ⟨i, v⟩ false then
              rMinus β (meanField sizes σ i) else 0)) := by
  simp only [sitePairStep, ← Finset.mul_sum]; congr 1
  have h1 (b : Bool) (r : ℝ) :
      (∑ τ' : Config sizes,
        if τ = Function.update σ ⟨i, v⟩ b ∧ τ' = Function.update σ' ⟨i, w⟩ b then r else 0) =
      if τ = Function.update σ ⟨i, v⟩ b then r else 0 := by
    by_cases hτ : τ = Function.update σ ⟨i, v⟩ b <;> simp [hτ]
  simp only [Finset.sum_add_distrib, h1]

private lemma sum_matched_inv_sitePairStep_left {m : ℕ} (sizes : Fin m → ℕ)
    {σ σ' : Config sizes} (hmag : configToMagState sizes σ = configToMagState sizes σ')
    (i : Fin m) (w : Fin (sizes i)) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
        (matchedCount sizes σ σ' i v : ℝ)⁻¹ = 1 := by
  have hfilt : (Finset.univ.filter fun v : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩).card =
      matchedCount sizes σ' σ i w := by simp [matchedCount, eq_comm]
  have hpos := matchedCount_pos_of_mag_eq sizes hmag.symm i w
  have hm_eq : ∀ v ∈ Finset.univ.filter (fun v : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
      matchedCount sizes σ σ' i v = matchedCount sizes σ' σ i w := fun v hv ↦ by
    have hvw : σ' ⟨i, w⟩ = σ ⟨i, v⟩ := (Finset.mem_filter.mp hv).2
    have hpos_eq : posSpinCount sizes σ' i = posSpinCount sizes σ i := by
      exact_mod_cast (congrArg (fun x : Fin (sizes i + 1) ↦ x.1) (congrFun hmag i)).symm
    have hneg_eq : negSpinCount sizes σ' i = negSpinCount sizes σ i := by
      rw [negSpinCount_def, negSpinCount_def, hpos_eq]
    cases hbw : σ' ⟨i, w⟩
    · have h1 : (Finset.univ.filter fun u : Fin (sizes i) ↦ σ' ⟨i, u⟩ = false).card =
          negSpinCount sizes σ' i := (negSpinCount_eq_card_filter sizes σ' i).symm
      have h2 : (Finset.univ.filter fun u : Fin (sizes i) ↦ σ ⟨i, u⟩ = false).card =
          negSpinCount sizes σ i := (negSpinCount_eq_card_filter sizes σ i).symm
      simp only [matchedCount, hbw, hvw.symm.trans hbw, h1, h2, hneg_eq]
    · have h1 : (Finset.univ.filter fun u : Fin (sizes i) ↦ σ' ⟨i, u⟩ = true).card =
          posSpinCount sizes σ' i := (posSpinCount_eq_card_filter sizes σ' i).symm
      have h2 : (Finset.univ.filter fun u : Fin (sizes i) ↦ σ ⟨i, u⟩ = true).card =
          posSpinCount sizes σ i := (posSpinCount_eq_card_filter sizes σ i).symm
      simp only [matchedCount, hbw, hvw.symm.trans hbw, h1, h2, hpos_eq]
  rw [Finset.sum_congr rfl fun v hv ↦ congrArg (fun n : ℕ ↦ (n : ℝ)⁻¹) (hm_eq v hv),
    Finset.sum_const, hfilt, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr hpos).ne'

/-- First marginal of `postMagMatrix sizes β` equals `glauberMatrix sizes β`. -/
theorem sum_postMagMatrix_snd_eq_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' τ : Config sizes) :
    ∑ τ' : Config sizes, postMagMatrix sizes β (σ, σ') (τ, τ') = glauberMatrix sizes β σ τ := by
  have hP := isStochasticMatrix_glauberMatrix hn β
  rw [postMagMatrix_def]; simp only [Matrix.of_apply]
  by_cases hmag : configToMagState sizes σ = configToMagState sizes σ'
  · simp only [hmag, ↓reduceIte]; rw [Finset.sum_comm]
    have hinner (i : Fin m) :
        ∑ τ' : Config sizes, ∑ v : Fin (sizes i),
            ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
              (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w τ τ' =
          ∑ v : Fin (sizes i), (totalVertices sizes : ℝ)⁻¹ *
            ((if τ = Function.update σ ⟨i, v⟩ true then rPlus β (meanField sizes σ i) else 0) +
              (if τ = Function.update σ ⟨i, v⟩ false then
                  rMinus β (meanField sizes σ i) else 0)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.sum_comm]
      have hterm :
          ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
              ∑ τ' : Config sizes,
                (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w τ τ' =
            ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
              (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
                ((totalVertices sizes : ℝ)⁻¹ *
                  ((if τ = Function.update σ ⟨i, v⟩ true then
                      rPlus β (meanField sizes σ i) else 0) +
                    (if τ = Function.update σ ⟨i, v⟩ false then
                      rMinus β (meanField sizes σ i) else 0))) :=
        Finset.sum_congr rfl fun w _ ↦ by rw [← Finset.mul_sum, sum_sitePairStep_right]
      rw [hterm, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      change (matchedCount sizes σ σ' i v : ℝ) * (matchedCount sizes σ σ' i v : ℝ)⁻¹ * _ = _
      rw [mul_inv_cancel₀ (Nat.cast_pos.mpr (matchedCount_pos_of_mag_eq sizes hmag i v)).ne',
        one_mul]
    simp_rw [hinner]; rw [glauberMatrix_eq_sum_siteUpdate hn β σ τ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  · simp only [hmag, ↓reduceIte, ← Finset.mul_sum, hP.row_sum σ', mul_one]

/-- Second marginal of `postMagMatrix sizes β` equals `glauberMatrix sizes β`. -/
theorem sum_postMagMatrix_fst_eq_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (σ σ' τ' : Config sizes) :
    ∑ τ : Config sizes, postMagMatrix sizes β (σ, σ') (τ, τ') = glauberMatrix sizes β σ' τ' := by
  have hP := isStochasticMatrix_glauberMatrix hn β
  rw [postMagMatrix_def]; simp only [Matrix.of_apply]
  by_cases hmag : configToMagState sizes σ = configToMagState sizes σ'
  · simp only [hmag, ↓reduceIte]; rw [Finset.sum_comm]
    have hmf (i : Fin m) : meanField sizes σ i = meanField sizes σ' i := by
      rw [← meanFieldOfState_configToMagState sizes σ i,
        ← meanFieldOfState_configToMagState sizes σ' i, hmag]
    have hinner (i : Fin m) :
        ∑ τ : Config sizes, ∑ v : Fin (sizes i),
            ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
              (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w τ τ' =
          ∑ w : Fin (sizes i), (totalVertices sizes : ℝ)⁻¹ *
            ((if τ' = Function.update σ' ⟨i, w⟩ true then
                rPlus β (meanField sizes σ' i) else 0) +
              (if τ' = Function.update σ' ⟨i, w⟩ false then
                rMinus β (meanField sizes σ' i) else 0)) := by
      rw [Finset.sum_comm]
      have hswap :
          ∑ v : Fin (sizes i), ∑ τ : Config sizes,
              ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w τ τ' =
            ∑ v : Fin (sizes i),
              ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
                  ((totalVertices sizes : ℝ)⁻¹ *
                    ((if τ' = Function.update σ' ⟨i, w⟩ true then
                        rPlus β (meanField sizes σ' i) else 0) +
                      (if τ' = Function.update σ' ⟨i, w⟩ false then
                        rMinus β (meanField sizes σ' i) else 0))) :=
        Finset.sum_congr rfl fun v _ ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ ↦ by
            rw [← Finset.mul_sum, sum_sitePairStep_left, hmf i]
      rw [hswap]
      have hcomm :
          ∑ v : Fin (sizes i),
              ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
                  ((totalVertices sizes : ℝ)⁻¹ *
                    ((if τ' = Function.update σ' ⟨i, w⟩ true then
                        rPlus β (meanField sizes σ' i) else 0) +
                      (if τ' = Function.update σ' ⟨i, w⟩ false then
                        rMinus β (meanField sizes σ' i) else 0))) =
            ∑ w : Fin (sizes i),
              ∑ v ∈ Finset.univ.filter (fun v : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
                  ((totalVertices sizes : ℝ)⁻¹ *
                    ((if τ' = Function.update σ' ⟨i, w⟩ true then
                        rPlus β (meanField sizes σ' i) else 0) +
                      (if τ' = Function.update σ' ⟨i, w⟩ false then
                        rMinus β (meanField sizes σ' i) else 0))) := by
        simp_rw [Finset.sum_filter]; exact Finset.sum_comm
      rw [hcomm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.sum_mul, sum_matched_inv_sitePairStep_left sizes hmag i w, one_mul]
    simp_rw [hinner]; rw [glauberMatrix_eq_sum_siteUpdate hn β σ' τ', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  · simp only [hmag, ↓reduceIte, ← Finset.sum_mul, hP.row_sum σ, one_mul]

/-- `postMagMatrix sizes β` is row-stochastic whenever `0 < totalVertices sizes`. -/
theorem isStochasticMatrix_postMagMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsStochasticMatrix (postMagMatrix sizes β) := by
  have hP := isStochasticMatrix_glauberMatrix hn β
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · rw [postMagMatrix_def, Matrix.of_apply]; split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sitePairStep_nonneg sizes β _ _ _ _ _ _ _)
    · exact mul_nonneg (hP.nonneg p.1 q.1) (hP.nonneg p.2 q.2)
  · rw [Fintype.sum_prod_type]
    simp_rw [sum_postMagMatrix_snd_eq_glauberMatrix hn β p.1 p.2]; exact hP.row_sum p.1

/-- First marginal of `postMagAbsorbedMatrix sizes β ref` equals `glauberMatrix sizes β`. -/
theorem sum_postMagAbsorbedMatrix_snd_eq_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref σ σ' τ : Config sizes) :
    ∑ τ' : Config sizes, postMagAbsorbedMatrix sizes β ref (σ, σ') (τ, τ') =
      glauberMatrix sizes β σ τ := by
  have hP := isStochasticMatrix_glauberMatrix hn β
  rw [postMagAbsorbedMatrix_def]; simp only [Matrix.of_apply]
  by_cases hmag : configToMagState sizes σ = configToMagState sizes σ'
  · simp only [hmag, ↓reduceIte]; rw [Finset.sum_comm]
    have hinner (i : Fin m) :
        ∑ τ' : Config sizes, ∑ v : Fin (sizes i),
            (if coordDiffR sizes ref σ σ' i = 0 then
              sitePairStep sizes β σ σ' i v (zeroDiffBlockPerm sizes ref σ σ' i v) τ τ'
            else
              ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w τ τ') =
          ∑ v : Fin (sizes i), (totalVertices sizes : ℝ)⁻¹ *
            ((if τ = Function.update σ ⟨i, v⟩ true then rPlus β (meanField sizes σ i) else 0) +
              (if τ = Function.update σ ⟨i, v⟩ false then
                  rMinus β (meanField sizes σ i) else 0)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hR : coordDiffR sizes ref σ σ' i = 0
      · simp only [hR, ↓reduceIte, sum_sitePairStep_right]
      · simp only [hR, ↓reduceIte]; rw [Finset.sum_comm]
        have hterm :
            ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                ∑ τ' : Config sizes,
                  (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w τ τ' =
              ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
                  ((totalVertices sizes : ℝ)⁻¹ *
                    ((if τ = Function.update σ ⟨i, v⟩ true then
                        rPlus β (meanField sizes σ i) else 0) +
                      (if τ = Function.update σ ⟨i, v⟩ false then
                        rMinus β (meanField sizes σ i) else 0))) :=
          Finset.sum_congr rfl fun w _ ↦ by rw [← Finset.mul_sum, sum_sitePairStep_right]
        rw [hterm, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        change (matchedCount sizes σ σ' i v : ℝ) * (matchedCount sizes σ σ' i v : ℝ)⁻¹ * _ = _
        rw [mul_inv_cancel₀ (Nat.cast_pos.mpr (matchedCount_pos_of_mag_eq sizes hmag i v)).ne',
          one_mul]
    simp_rw [hinner]; rw [glauberMatrix_eq_sum_siteUpdate hn β σ τ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  · simp only [hmag, ↓reduceIte, ← Finset.mul_sum, hP.row_sum σ', mul_one]

/-- Second marginal of `postMagAbsorbedMatrix sizes β ref` equals `glauberMatrix sizes β`. -/
theorem sum_postMagAbsorbedMatrix_fst_eq_glauberMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref σ σ' τ' : Config sizes) :
    ∑ τ : Config sizes, postMagAbsorbedMatrix sizes β ref (σ, σ') (τ, τ') =
      glauberMatrix sizes β σ' τ' := by
  have hP := isStochasticMatrix_glauberMatrix hn β
  rw [postMagAbsorbedMatrix_def]; simp only [Matrix.of_apply]
  by_cases hmag : configToMagState sizes σ = configToMagState sizes σ'
  · simp only [hmag, ↓reduceIte]; rw [Finset.sum_comm]
    have hmf (i : Fin m) : meanField sizes σ i = meanField sizes σ' i := by
      rw [← meanFieldOfState_configToMagState sizes σ i,
        ← meanFieldOfState_configToMagState sizes σ' i, hmag]
    have hinner (i : Fin m) :
        ∑ τ : Config sizes, ∑ v : Fin (sizes i),
            (if coordDiffR sizes ref σ σ' i = 0 then
              sitePairStep sizes β σ σ' i v (zeroDiffBlockPerm sizes ref σ σ' i v) τ τ'
            else
              ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w τ τ') =
          ∑ w : Fin (sizes i), (totalVertices sizes : ℝ)⁻¹ *
            ((if τ' = Function.update σ' ⟨i, w⟩ true then
                rPlus β (meanField sizes σ' i) else 0) +
              (if τ' = Function.update σ' ⟨i, w⟩ false then
                rMinus β (meanField sizes σ' i) else 0)) := by
      rw [Finset.sum_comm]
      by_cases hR : coordDiffR sizes ref σ σ' i = 0
      · simp only [hR, ↓reduceIte]; simp_rw [sum_sitePairStep_left, hmf i]
        exact Fintype.sum_equiv (zeroDiffBlockPerm sizes ref σ σ' i) _ _ fun _ ↦ rfl
      · simp only [hR, ↓reduceIte]
        have hswap :
            ∑ v : Fin (sizes i), ∑ τ : Config sizes,
                ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                  (matchedCount sizes σ σ' i v : ℝ)⁻¹ * sitePairStep sizes β σ σ' i v w τ τ' =
              ∑ v : Fin (sizes i),
                ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                  (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
                    ((totalVertices sizes : ℝ)⁻¹ *
                      ((if τ' = Function.update σ' ⟨i, w⟩ true then
                          rPlus β (meanField sizes σ' i) else 0) +
                        (if τ' = Function.update σ' ⟨i, w⟩ false then
                          rMinus β (meanField sizes σ' i) else 0))) :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun w _ ↦ by
              rw [← Finset.mul_sum, sum_sitePairStep_left, hmf i]
        rw [hswap]
        have hcomm :
            ∑ v : Fin (sizes i),
                ∑ w ∈ Finset.univ.filter (fun w : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                  (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
                    ((totalVertices sizes : ℝ)⁻¹ *
                      ((if τ' = Function.update σ' ⟨i, w⟩ true then
                          rPlus β (meanField sizes σ' i) else 0) +
                        (if τ' = Function.update σ' ⟨i, w⟩ false then
                          rMinus β (meanField sizes σ' i) else 0))) =
              ∑ w : Fin (sizes i),
                ∑ v ∈ Finset.univ.filter (fun v : Fin (sizes i) ↦ σ' ⟨i, w⟩ = σ ⟨i, v⟩),
                  (matchedCount sizes σ σ' i v : ℝ)⁻¹ *
                    ((totalVertices sizes : ℝ)⁻¹ *
                      ((if τ' = Function.update σ' ⟨i, w⟩ true then
                          rPlus β (meanField sizes σ' i) else 0) +
                        (if τ' = Function.update σ' ⟨i, w⟩ false then
                          rMinus β (meanField sizes σ' i) else 0))) := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
        rw [hcomm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.sum_mul, sum_matched_inv_sitePairStep_left sizes hmag i w, one_mul]
    simp_rw [hinner]; rw [glauberMatrix_eq_sum_siteUpdate hn β σ' τ', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  · simp only [hmag, ↓reduceIte, ← Finset.sum_mul, hP.row_sum σ, one_mul]

/-- `postMagAbsorbedMatrix sizes β ref` is row-stochastic whenever `0 < totalVertices sizes`. -/
theorem isStochasticMatrix_postMagAbsorbedMatrix {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    IsStochasticMatrix (postMagAbsorbedMatrix sizes β ref) := by
  have hP := isStochasticMatrix_glauberMatrix hn β
  refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
  · rw [postMagAbsorbedMatrix_def, Matrix.of_apply]; split_ifs
    · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun v _ ↦ by
        split_ifs
        · exact sitePairStep_nonneg sizes β _ _ _ _ _ _ _
        · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (sitePairStep_nonneg sizes β _ _ _ _ _ _ _)
    · exact mul_nonneg (hP.nonneg p.1 q.1) (hP.nonneg p.2 q.2)
  · rw [Fintype.sum_prod_type]
    simp_rw [sum_postMagAbsorbedMatrix_snd_eq_glauberMatrix hn β ref p.1 p.2]; exact hP.row_sum p.1

/-- `ℝ≥0`-valued row-stochastic matrix for `postMagMatrix sizes β`. -/
noncomputable def postMagRowStochastic {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    Matrix.rowStochastic ℝ≥0 (Config sizes × Config sizes) :=
  ⟨Matrix.of fun p q ↦ Real.toNNReal (postMagMatrix sizes β p q),
    mem_rowStochastic_toNNReal (isStochasticMatrix_postMagMatrix hn β)⟩

@[simp, grind =]
theorem postMagRowStochastic_val_coe {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (p q : Config sizes × Config sizes) :
    ((postMagRowStochastic hn β).val p q : ℝ) = postMagMatrix sizes β p q :=
  Real.coe_toNNReal _ ((isStochasticMatrix_postMagMatrix hn β).nonneg p q)

/-- Markov kernel on `Config sizes × Config sizes` for the literal post-magnetization coupling. -/
noncomputable def postMagKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    Kernel (Config sizes × Config sizes) (Config sizes × Config sizes) :=
  Matrix.rowStochastic.toKernel (postMagRowStochastic hn β)

theorem postMagKernel_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) :
    postMagKernel hn β = Matrix.rowStochastic.toKernel (postMagRowStochastic hn β) := rfl

instance instIsMarkovKernelPostMagKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) : IsMarkovKernel (postMagKernel hn β) := by
  rw [postMagKernel_def]; infer_instance

@[simp, grind =]
theorem postMagKernel_apply_singleton {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (p q : Config sizes × Config sizes) :
    postMagKernel hn β p {q} = ENNReal.ofReal (postMagMatrix sizes β p q) := by
  rw [postMagKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal ((isStochasticMatrix_postMagMatrix hn β).nonneg p q)]
  congr 1; apply NNReal.coe_injective; simp

/-- `ℝ≥0`-valued row-stochastic matrix for `postMagAbsorbedMatrix sizes β ref`. -/
noncomputable def postMagAbsorbedRowStochastic {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    Matrix.rowStochastic ℝ≥0 (Config sizes × Config sizes) :=
  ⟨Matrix.of fun p q ↦ Real.toNNReal (postMagAbsorbedMatrix sizes β ref p q),
    mem_rowStochastic_toNNReal (isStochasticMatrix_postMagAbsorbedMatrix hn β ref)⟩

@[simp, grind =]
theorem postMagAbsorbedRowStochastic_val_coe {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes)
    (p q : Config sizes × Config sizes) :
    ((postMagAbsorbedRowStochastic hn β ref).val p q : ℝ) =
      postMagAbsorbedMatrix sizes β ref p q :=
  Real.coe_toNNReal _ ((isStochasticMatrix_postMagAbsorbedMatrix hn β ref).nonneg p q)

/-- Markov kernel on `Config sizes × Config sizes` for `postMagAbsorbedMatrix`. -/
noncomputable def postMagAbsorbedKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    Kernel (Config sizes × Config sizes) (Config sizes × Config sizes) :=
  Matrix.rowStochastic.toKernel (postMagAbsorbedRowStochastic hn β ref)

theorem postMagAbsorbedKernel_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    postMagAbsorbedKernel hn β ref =
      Matrix.rowStochastic.toKernel (postMagAbsorbedRowStochastic hn β ref) := rfl

instance instIsMarkovKernelPostMagAbsorbedKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) :
    IsMarkovKernel (postMagAbsorbedKernel hn β ref) := by
  rw [postMagAbsorbedKernel_def]; infer_instance

@[simp, grind =]
theorem postMagAbsorbedKernel_apply_singleton {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes)
    (p q : Config sizes × Config sizes) :
    postMagAbsorbedKernel hn β ref p {q} =
      ENNReal.ofReal (postMagAbsorbedMatrix sizes β ref p q) := by
  rw [postMagAbsorbedKernel_def, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal ((isStochasticMatrix_postMagAbsorbedMatrix hn β ref).nonneg p q)]
  congr 1; apply NNReal.coe_injective; simp

private lemma markovChainLaw_map_prod_marginals {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ)
    (κ : Kernel (Config sizes × Config sizes) (Config sizes × Config sizes))
    [IsMarkovKernel κ]
    (h1 : ∀ p τ, (κ p).map Prod.fst {τ} = ENNReal.ofReal (glauberMatrix sizes β p.1 τ))
    (h2 : ∀ p τ', (κ p).map Prod.snd {τ'} = ENNReal.ofReal (glauberMatrix sizes β p.2 τ'))
    (ν : Measure (Config sizes × Config sizes)) [IsFiniteMeasure ν] :
    (markovChainLaw ν κ).map (fun ω n ↦ (ω n).1) =
        markovChainLaw (ν.map Prod.fst) (glauberKernel hn β) ∧
      (markovChainLaw ν κ).map (fun ω n ↦ (ω n).2) =
        markovChainLaw (ν.map Prod.snd) (glauberKernel hn β) := by
  refine ⟨Measure.markovChainLaw_map_comp ν κ (glauberKernel hn β) (measurable_of_finite _)
      fun p ↦ Measure.ext_of_singleton fun τ ↦ ?_,
    Measure.markovChainLaw_map_comp ν κ (glauberKernel hn β) (measurable_of_finite _)
      fun p ↦ Measure.ext_of_singleton fun τ' ↦ ?_⟩
  · rw [glauberKernel_apply_singleton]; exact h1 p τ
  · rw [glauberKernel_apply_singleton]; exact h2 p τ'

/-- **Exact Glauber marginals for `postMagKernel`**. -/
theorem markovChainLaw_postMagKernel_marginals {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ν : Measure (Config sizes × Config sizes))
    [IsFiniteMeasure ν] :
    (markovChainLaw ν (postMagKernel hn β)).map (fun ω n ↦ (ω n).1) =
        markovChainLaw (ν.map Prod.fst) (glauberKernel hn β) ∧
      (markovChainLaw ν (postMagKernel hn β)).map (fun ω n ↦ (ω n).2) =
        markovChainLaw (ν.map Prod.snd) (glauberKernel hn β) := by
  refine markovChainLaw_map_prod_marginals hn β (postMagKernel hn β) (fun p τ ↦ ?_)
    (fun p τ' ↦ ?_) ν
  · rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ)]
    have hpre : Prod.fst ⁻¹' {τ} =
        ⋃ τ' : Config sizes, ({(τ, τ')} : Set (Config sizes × Config sizes)) := by
      ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨q.2, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    rw [hpre, measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      fun _ ↦ measurableSet_singleton _]
    simp_rw [postMagKernel_apply_singleton]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun τ' _ ↦
      (isStochasticMatrix_postMagMatrix hn β).nonneg p (τ, τ')),
      sum_postMagMatrix_snd_eq_glauberMatrix hn β p.1 p.2 τ]
  · rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ')]
    have hpre : Prod.snd ⁻¹' {τ'} =
        ⋃ τ : Config sizes, ({(τ, τ')} : Set (Config sizes × Config sizes)) := by
      ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨q.1, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    rw [hpre, measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      fun _ ↦ measurableSet_singleton _]
    simp_rw [postMagKernel_apply_singleton]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦
      (isStochasticMatrix_postMagMatrix hn β).nonneg p (τ, τ')),
      sum_postMagMatrix_fst_eq_glauberMatrix hn β p.1 p.2 τ']

/-- **Exact Glauber marginals for `postMagAbsorbedKernel`**. -/
theorem markovChainLaw_postMagAbsorbedKernel_marginals {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes)
    (ν : Measure (Config sizes × Config sizes)) [IsFiniteMeasure ν] :
    (markovChainLaw ν (postMagAbsorbedKernel hn β ref)).map (fun ω n ↦ (ω n).1) =
        markovChainLaw (ν.map Prod.fst) (glauberKernel hn β) ∧
      (markovChainLaw ν (postMagAbsorbedKernel hn β ref)).map (fun ω n ↦ (ω n).2) =
        markovChainLaw (ν.map Prod.snd) (glauberKernel hn β) := by
  refine markovChainLaw_map_prod_marginals hn β (postMagAbsorbedKernel hn β ref) (fun p τ ↦ ?_)
    (fun p τ' ↦ ?_) ν
  · rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ)]
    have hpre : Prod.fst ⁻¹' {τ} =
        ⋃ τ' : Config sizes, ({(τ, τ')} : Set (Config sizes × Config sizes)) := by
      ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨q.2, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
    rw [hpre, measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      fun _ ↦ measurableSet_singleton _]
    simp_rw [postMagAbsorbedKernel_apply_singleton]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun τ' _ ↦
      (isStochasticMatrix_postMagAbsorbedMatrix hn β ref).nonneg p (τ, τ')),
      sum_postMagAbsorbedMatrix_snd_eq_glauberMatrix hn β ref p.1 p.2 τ]
  · rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ')]
    have hpre : Prod.snd ⁻¹' {τ'} =
        ⋃ τ : Config sizes, ({(τ, τ')} : Set (Config sizes × Config sizes)) := by
      ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨q.1, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
    rw [hpre, measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      fun _ ↦ measurableSet_singleton _]
    simp_rw [postMagAbsorbedKernel_apply_singleton]
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦
      (isStochasticMatrix_postMagAbsorbedMatrix hn β ref).nonneg p (τ, τ')),
      sum_postMagAbsorbedMatrix_fst_eq_glauberMatrix hn β ref p.1 p.2 τ']

theorem configToMagState_update_eq_of_eq {m : ℕ} (sizes : Fin m → ℕ)
    {σ σ' : Config sizes} (hmag : configToMagState sizes σ = configToMagState sizes σ')
    {i : Fin m} {v w : Fin (sizes i)} (hvw : σ' ⟨i, w⟩ = σ ⟨i, v⟩) (b : Bool) :
    configToMagState sizes (Function.update σ ⟨i, v⟩ b) =
      configToMagState sizes (Function.update σ' ⟨i, w⟩ b) := by
  have hcount (η : Config sizes) (x : Fin (sizes i)) :
      (Finset.univ.filter fun u : Fin (sizes i) ↦ Function.update η ⟨i, x⟩ b ⟨i, u⟩ = true).card =
        (Finset.univ.filter fun u : Fin (sizes i) ↦ η ⟨i, u⟩ = true).card +
          (if b = true then 1 else 0) - (if η ⟨i, x⟩ = true then 1 else 0) := by
    cases hη : η ⟨i, x⟩ <;> cases b
    · have hf : (Finset.univ.filter fun u ↦ Function.update η ⟨i, x⟩ false ⟨i, u⟩ = true) =
          Finset.univ.filter fun u ↦ η ⟨i, u⟩ = true := by
        ext u; by_cases hu : u = x
        · subst hu; simp [hη]
        · simp [hu]
      simp [hf]
    · have hf : (Finset.univ.filter fun u ↦ Function.update η ⟨i, x⟩ true ⟨i, u⟩ = true) =
          insert x (Finset.univ.filter fun u ↦ η ⟨i, u⟩ = true) := by
        ext u; by_cases hu : u = x
        · subst hu; simp
        · simp [hu]
      have hnot : x ∉ Finset.univ.filter fun u ↦ η ⟨i, u⟩ = true := by simp [hη]
      rw [hf, Finset.card_insert_of_notMem hnot]; simp
    · have hf : (Finset.univ.filter fun u ↦ Function.update η ⟨i, x⟩ false ⟨i, u⟩ = true) =
          (Finset.univ.filter fun u ↦ η ⟨i, u⟩ = true).erase x := by
        ext u; by_cases hu : u = x
        · subst hu; simp
        · simp [hu]
      have hmem : x ∈ Finset.univ.filter fun u ↦ η ⟨i, u⟩ = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hη⟩
      rw [hf]; have hc := Finset.card_erase_add_one hmem; simp; omega
    · have hf : (Finset.univ.filter fun u ↦ Function.update η ⟨i, x⟩ true ⟨i, u⟩ = true) =
          Finset.univ.filter fun u ↦ η ⟨i, u⟩ = true := by
        ext u; by_cases hu : u = x
        · subst hu; simp [hη]
        · simp [hu]
      simp [hf]
  ext j
  by_cases hj : j = i
  · subst hj
    change (Finset.univ.filter fun u ↦ Function.update σ ⟨j, v⟩ b ⟨j, u⟩ = true).card =
      (Finset.univ.filter fun u ↦ Function.update σ' ⟨j, w⟩ b ⟨j, u⟩ = true).card
    have hm := congrArg (fun x : Fin (sizes j + 1) ↦ x.1) (congrFun hmag j)
    simp only [configToMagState_def] at hm; rw [hcount σ v, hcount σ' w, hm, hvw]
  · simp only [configToMagState_def]
    have hne (u : Fin (sizes j)) : (⟨j, u⟩ : MultipartiteVertex sizes) ≠ ⟨i, v⟩ :=
      fun h ↦ hj (congrArg Sigma.fst h)
    have hne' (u : Fin (sizes j)) : (⟨j, u⟩ : MultipartiteVertex sizes) ≠ ⟨i, w⟩ :=
      fun h ↦ hj (congrArg Sigma.fst h)
    have h1 : (Finset.univ.filter fun u : Fin (sizes j) ↦
        Function.update σ ⟨i, v⟩ b ⟨j, u⟩ = true) = Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true := by
      ext u; simp [Function.update_of_ne (hne u)]
    have h2 : (Finset.univ.filter fun u : Fin (sizes j) ↦
        Function.update σ' ⟨i, w⟩ b ⟨j, u⟩ = true) =
        Finset.univ.filter fun u ↦ σ' ⟨j, u⟩ = true := by
      ext u; simp [Function.update_of_ne (hne' u)]
    rw [h1, h2]; exact congrArg (fun x : Fin (sizes j + 1) ↦ x.1) (congrFun hmag j)

theorem coordU_update_eq {m : ℕ} (sizes : Fin m → ℕ) (ref σ : Config sizes)
    (i j : Fin m) (v : Fin (sizes j)) (b : Bool) :
    (coordU sizes ref (Function.update σ ⟨j, v⟩ b) i : ℝ) =
      (coordU sizes ref σ i : ℝ) +
        if j = i then
          if ref ⟨j, v⟩ = true then
            (if b = true then 1 else 0) - (if σ ⟨j, v⟩ = true then 1 else 0)
          else 0
        else 0 := by
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]
    cases hb : b <;> cases hs : σ ⟨j, v⟩ <;> cases hr : ref ⟨j, v⟩
    · have hf : (Finset.univ.filter fun u ↦
          Function.update σ ⟨j, v⟩ false ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true) =
          Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true := by
        ext u; by_cases hu : u = v
        · subst hu; simp [hs]
        · simp [hu]
      simp [coordU_def, hf]
    · have hf : (Finset.univ.filter fun u ↦
          Function.update σ ⟨j, v⟩ false ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true) =
          Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true := by
        ext u; by_cases hu : u = v
        · subst hu; simp [hs]
        · simp [hu]
      simp [coordU_def, hf]
    · have hf : (Finset.univ.filter fun u ↦
          Function.update σ ⟨j, v⟩ false ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true) =
          Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true := by
        ext u; by_cases hu : u = v
        · subst hu; simp [hr]
        · simp [hu]
      simp [coordU_def, hf]
    · have hf : (Finset.univ.filter fun u ↦
          Function.update σ ⟨j, v⟩ false ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true) =
          (Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true).erase v := by
        ext u; by_cases hu : u = v
        · subst hu; simp
        · simp [hu]
      have hmem : v ∈ Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hs, hr⟩
      have hcard := Finset.card_erase_add_one hmem
      have hr2 : (((Finset.univ.filter fun u ↦
          σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true).erase v).card : ℝ) =
          ((Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true).card : ℝ) - 1 := by
        have hsub : ((Finset.univ.filter fun u ↦
            σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true).erase v).card =
            (Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true).card - 1 := by omega
        have hle : 1 ≤ (Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true).card := by
          omega
        rw [hsub, Nat.cast_sub hle, Nat.cast_one]
      simp only [coordU_def, hf, Bool.false_eq_true, ↓reduceIte, hr2]; ring
    · have hf : (Finset.univ.filter fun u ↦
          Function.update σ ⟨j, v⟩ true ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true) =
          Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true := by
        ext u; by_cases hu : u = v
        · subst hu; simp [hr]
        · simp [hu]
      simp [coordU_def, hf]
    · have hf : (Finset.univ.filter fun u ↦
          Function.update σ ⟨j, v⟩ true ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true) =
          insert v (Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true) := by
        ext u; by_cases hu : u = v
        · subst hu; simp [hr]
        · simp [hu]
      have hnot : v ∉ Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true := by
        simp [hs]
      simp only [coordU_def, hf, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one,
        ↓reduceIte, Bool.false_eq_true]; ring
    · have hf : (Finset.univ.filter fun u ↦
          Function.update σ ⟨j, v⟩ true ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true) =
          Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true := by
        ext u; by_cases hu : u = v
        · subst hu; simp [hr]
        · simp [hu]
      simp [coordU_def, hf]
    · have hf : (Finset.univ.filter fun u ↦
          Function.update σ ⟨j, v⟩ true ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true) =
          Finset.univ.filter fun u ↦ σ ⟨j, u⟩ = true ∧ ref ⟨j, u⟩ = true := by
        ext u; by_cases hu : u = v
        · subst hu; simp [hs]
        · simp [hu]
      simp [coordU_def, hf]
  · have hne (u : Fin (sizes i)) : (⟨i, u⟩ : MultipartiteVertex sizes) ≠ ⟨j, v⟩ :=
      fun h ↦ hji (congrArg Sigma.fst h).symm
    have hf : (Finset.univ.filter fun u : Fin (sizes i) ↦
        Function.update σ ⟨j, v⟩ b ⟨i, u⟩ = true ∧ ref ⟨i, u⟩ = true) =
        Finset.univ.filter fun u ↦ σ ⟨i, u⟩ = true ∧ ref ⟨i, u⟩ = true := by
      ext u; simp [Function.update_of_ne (hne u)]
    simp [coordU_def, hf, hji]

theorem coordDiffR_update_pair {m : ℕ} (sizes : Fin m → ℕ) (ref : Config sizes)
    {σ σ' : Config sizes} (i j : Fin m) (v w : Fin (sizes j))
    (hvw : σ' ⟨j, w⟩ = σ ⟨j, v⟩) (b : Bool) :
    coordDiffR sizes ref (Function.update σ ⟨j, v⟩ b) (Function.update σ' ⟨j, w⟩ b) i =
      coordDiffR sizes ref σ σ' i +
        if j = i then
          ((if ref ⟨j, w⟩ = true then 1 else 0) - (if ref ⟨j, v⟩ = true then 1 else 0)) *
            ((if b = true then 1 else 0) - (if σ ⟨j, v⟩ = true then 1 else 0))
        else 0 := by
  rw [coordDiffR_def, coordDiffR_def, coordU_update_eq, coordU_update_eq, hvw]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte]
    cases ref ⟨j, w⟩ <;> cases ref ⟨j, v⟩ <;> cases b <;> cases σ ⟨j, v⟩ <;> simp <;> ring
  · simp [hji]

/-- **Part (i) of Lemma `\thlabel{postmagcoupling}` for `postMagMatrix`**: equal magnetization
states form an absorbing set under `postMagMatrix sizes β`. -/
theorem postMagMatrix_eq_zero_of_mag_ne {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    {σ σ' τ τ' : Config sizes} (hmag : configToMagState sizes σ = configToMagState sizes σ')
    (hne : configToMagState sizes τ ≠ configToMagState sizes τ') :
    postMagMatrix sizes β (σ, σ') (τ, τ') = 0 := by
  rw [postMagMatrix_def, Matrix.of_apply]; simp only [hmag, ↓reduceIte]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w hw ↦ ?_
  have hvw : σ' ⟨i, w⟩ = σ ⟨i, v⟩ := (Finset.mem_filter.mp hw).2
  have hstep : sitePairStep sizes β σ σ' i v w τ τ' = 0 := by
    dsimp only [sitePairStep]
    have hbt (b : Bool) :
        ¬ (τ = Function.update σ ⟨i, v⟩ b ∧ τ' = Function.update σ' ⟨i, w⟩ b) := by
      rintro ⟨rfl, rfl⟩; exact hne (configToMagState_update_eq_of_eq sizes hmag hvw b)
    simp [hbt true, hbt false]
  rw [hstep, mul_zero]

theorem postMagAbsorbedMatrix_eq_zero_of_mag_ne {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (ref : Config sizes) {σ σ' τ τ' : Config sizes}
    (hmag : configToMagState sizes σ = configToMagState sizes σ')
    (hne : configToMagState sizes τ ≠ configToMagState sizes τ') :
    postMagAbsorbedMatrix sizes β ref (σ, σ') (τ, τ') = 0 := by
  rw [postMagAbsorbedMatrix_def, Matrix.of_apply]; simp only [hmag, ↓reduceIte]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  have hcheck (w : Fin (sizes j)) (hvw : σ' ⟨j, w⟩ = σ ⟨j, v⟩) :
      sitePairStep sizes β σ σ' j v w τ τ' = 0 := by
    dsimp only [sitePairStep]
    have hbt (b : Bool) :
        ¬ (τ = Function.update σ ⟨j, v⟩ b ∧ τ' = Function.update σ' ⟨j, w⟩ b) := by
      rintro ⟨rfl, rfl⟩; exact hne (configToMagState_update_eq_of_eq sizes hmag hvw b)
    simp [hbt true, hbt false]
  split_ifs with hRj
  · exact hcheck _ (zeroDiffBlockPerm_spec sizes ref hmag hRj v).2
  · refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [hcheck w (Finset.mem_filter.mp hw).2, mul_zero]

/-- **Part (i) of Lemma `\thlabel{postmagcoupling}` for `postMagAbsorbedMatrix`**: equal
magnetizations and zero coordinate discrepancy on block `i` are jointly preserved in one step. -/
theorem postMagAbsorbedMatrix_eq_zero_of_coordDiffR_ne {m : ℕ} (sizes : Fin m → ℕ) (β : ℝ)
    (ref : Config sizes) {σ σ' τ τ' : Config sizes}
    (hmag : configToMagState sizes σ = configToMagState sizes σ')
    (i : Fin m) (hR : coordDiffR sizes ref σ σ' i = 0)
    (hne : configToMagState sizes τ ≠ configToMagState sizes τ' ∨
      coordDiffR sizes ref τ τ' i ≠ 0) :
    postMagAbsorbedMatrix sizes β ref (σ, σ') (τ, τ') = 0 := by
  rw [postMagAbsorbedMatrix_def, Matrix.of_apply]; simp only [hmag, ↓reduceIte]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  have hcheck (w : Fin (sizes j)) (hvw : σ' ⟨j, w⟩ = σ ⟨j, v⟩)
      (hzero_if : j = i → ref ⟨j, w⟩ = ref ⟨j, v⟩) :
      sitePairStep sizes β σ σ' j v w τ τ' = 0 := by
    dsimp only [sitePairStep]
    have hbt (b : Bool) :
        ¬ (τ = Function.update σ ⟨j, v⟩ b ∧ τ' = Function.update σ' ⟨j, w⟩ b) := by
      rintro ⟨rfl, rfl⟩
      rcases hne with hm | hneR
      · exact hm (configToMagState_update_eq_of_eq sizes hmag hvw b)
      · apply hneR; rw [coordDiffR_update_pair sizes ref i j v w hvw b]
        by_cases hji : j = i
        · subst hji; simp [hR, hzero_if rfl]
        · simp [hji, hR]
    simp [hbt true, hbt false]
  split_ifs with hRj
  · have hperm := zeroDiffBlockPerm_spec sizes ref hmag hRj v
    exact hcheck _ hperm.2 (fun _ ↦ hperm.1)
  · refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hji : j ≠ i := fun h ↦ hRj (h ▸ hR)
    rw [hcheck w (Finset.mem_filter.mp hw).2 (fun h ↦ (hji h).elim), mul_zero]

/-- Almost-sure pathwise invariance of an absorbing subset `A` under `markovChainLaw ν κ` on a
finite state space whenever `ν Aᶜ = 0`. -/
theorem markovChainLaw_ae_eq_of_absorbing {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (A : Set S) (habs : ∀ x ∈ A, ∀ y, y ∉ A → κ x {y} = 0)
    (ν : Measure S) (hν : ν Aᶜ = 0) (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw ν κ), ω t ∈ A := by
  classical
  let _instFin : Fintype S := Fintype.ofFinite S
  induction t with
  | zero =>
    have hzero : markovChainLaw ν κ {ω | ω 0 ∉ A} = 0 := by
      have hsub : {ω : ℕ → S | ω 0 ∉ A} = (fun ω ↦ ω 0) ⁻¹' Aᶜ := rfl
      rw [hsub, ← Measure.map_apply (measurable_pi_apply 0) (.of_discrete),
        markovChainLaw_map_eval_zero, hν]
    exact ae_iff.mpr hzero
  | succ t ih =>
    have hstep : markovChainLaw ν κ {ω | ω t ∈ A ∧ ω (t + 1) ∉ A} = 0 := by
      have hev : {ω : ℕ → S | ω t ∈ A ∧ ω (t + 1) ∉ A} =
          ((fun (ω : ℕ → S) (k : Fin (t + 1)) ↦ ω k.1) ⁻¹'
            {w : Fin (t + 1) → S | w (Fin.last t) ∈ A}) ∩
          (fun ω : ℕ → S ↦ ω (t + 1)) ⁻¹' Aᶜ := by ext ω; simp [Fin.val_last]
      have hB : MeasurableSet[Filtration.piLE t]
          ((fun (ω : ℕ → S) (k : Fin (t + 1)) ↦ ω k.1) ⁻¹'
            {w : Fin (t + 1) → S | w (Fin.last t) ∈ A}) := by
        rw [Filtration.piLE_eq_comap_prefix]; exact ⟨_, .of_discrete, rfl⟩
      have hB' : MeasurableSet
          ((fun (ω : ℕ → S) (k : Fin (t + 1)) ↦ ω k.1) ⁻¹'
            {w : Fin (t + 1) → S | w (Fin.last t) ∈ A}) :=
        Filtration.le _ t _ hB
      rw [hev, Measure.markovChainLaw_inter_preimage_eval_succ ν κ t hB .of_discrete]
      refine setLIntegral_eq_zero hB' fun ω hω ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.val_last] at hω
      have hsum : κ (ω t) Aᶜ = ∑ y ∈ Finset.univ.filter (· ∉ A), κ (ω t) {y} := by
        have hpre : Aᶜ = ⋃ y ∈ Finset.univ.filter (· ∉ A), ({y} : Set S) := by ext y; simp
        rw [hpre, measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
          fun _ _ ↦ measurableSet_singleton _]
      rw [hsum]; exact Finset.sum_eq_zero fun y hy ↦ habs (ω t) hω y (Finset.mem_filter.mp hy).2
    have hcompl : markovChainLaw ν κ {ω | ω (t + 1) ∉ A} = 0 := by
      have hle : markovChainLaw ν κ {ω | ω (t + 1) ∉ A} ≤
          markovChainLaw ν κ {ω | ω t ∉ A} +
            markovChainLaw ν κ {ω | ω t ∈ A ∧ ω (t + 1) ∉ A} :=
        (measure_mono fun ω hω ↦ by
          by_cases ht : ω t ∈ A
          · exact Or.inr ⟨ht, hω⟩
          · exact Or.inl ht).trans
          (measure_union_le _ _)
      rw [ae_iff.mp ih, hstep, add_zero] at hle; exact nonpos_iff_eq_zero.mp hle
    exact ae_iff.mpr hcompl

/-- **Part (i) path-space absorption for `postMagKernel`**: if `S₀ = S₀'`, then `S_t = S_t'`
almost surely for all `t : ℕ`. -/
theorem ae_configToMagState_eq_postMagKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) {σ₀ σ₀' : Config sizes}
    (hmag : configToMagState sizes σ₀ = configToMagState sizes σ₀') (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac (σ₀, σ₀')) (postMagKernel hn β)),
      configToMagState sizes (ω t).1 = configToMagState sizes (ω t).2 := by
  refine markovChainLaw_ae_eq_of_absorbing (postMagKernel hn β)
    {p | configToMagState sizes p.1 = configToMagState sizes p.2}
    (fun p hp q hq ↦ by
      rw [postMagKernel_apply_singleton, postMagMatrix_eq_zero_of_mag_ne sizes β hp hq,
        ENNReal.ofReal_zero])
    _ (by rw [Measure.dirac_apply]; simp [hmag]) t

/-- **Part (i) path-space absorption for `postMagAbsorbedKernel`**: if `S₀ = S₀'` and
`R₀^{(i)} = 0`, then `S_t = S_t'` and `R_t^{(i)} = 0` almost surely for all `t : ℕ`. -/
theorem ae_coordDiffR_eq_zero_postMagAbsorbedKernel {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (ref : Config sizes) {σ₀ σ₀' : Config sizes}
    (hmag : configToMagState sizes σ₀ = configToMagState sizes σ₀') (i : Fin m)
    (hR : coordDiffR sizes ref σ₀ σ₀' i = 0) (t : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac (σ₀, σ₀')) (postMagAbsorbedKernel hn β ref)),
      configToMagState sizes (ω t).1 = configToMagState sizes (ω t).2 ∧
        coordDiffR sizes ref (ω t).1 (ω t).2 i = 0 := by
  refine markovChainLaw_ae_eq_of_absorbing (postMagAbsorbedKernel hn β ref)
    {p | configToMagState sizes p.1 = configToMagState sizes p.2 ∧
      coordDiffR sizes ref p.1 p.2 i = 0}
    (fun p hp q hq ↦ by
      rw [postMagAbsorbedKernel_apply_singleton,
        postMagAbsorbedMatrix_eq_zero_of_coordDiffR_ne sizes β ref hp.1 i hp.2
          (by by_cases hm : configToMagState sizes q.1 = configToMagState sizes q.2
              · exact Or.inr fun hr ↦ hq ⟨hm, hr⟩
              · exact Or.inl hm),
        ENNReal.ofReal_zero])
    _ (by rw [Measure.dirac_apply]; simp [hmag, hR]) t

end PostMagSetup

end Papers.arxiv_2102_05279
