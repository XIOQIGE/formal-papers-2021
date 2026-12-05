module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alicja Dembczak-Kołodziejczyk and Anna Lytova,
"On the empirical spectral distribution for certain models related to sample covariance matrices
with different correlations", arXiv:2103.03204 (v1), https://arxiv.org/abs/2103.03204. Original
paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_03204.SparseBlockModels
public import Papers.arxiv_2103_03204.StieltjesAsymptotics

import Mathlib.Probability.Independence.Integration

/-!
# Rank-Two Woodbury Perturbations and Complex Block Covariance Algebra (`arXiv:2103.03204v1`)

This module develops the complex block cross-covariance trace algebra, rank-two Woodbury resolvent
identities for sparse block adjacency matrices `blockAdjacencyMatrix`, and leave-one-out
measurability and factorization helpers for `arXiv:2103.03204v1`.

## Main declarations

* `Papers.«arxiv-2103.03204».blockCrossCovℂ`,
  `Papers.«arxiv-2103.03204».trace_blockCrossCovℂ_mul_eq`,
  `Papers.«arxiv-2103.03204».norm_trace_blockCrossCovℂ_mul_le`,
  `Papers.«arxiv-2103.03204».sum_trace_blockCrossCovℂ_self_mul`,
  `Papers.«arxiv-2103.03204».trace_blockCrossCovℂ_mul_blockAdjacency_mul`,
  `Papers.«arxiv-2103.03204».inv_card_sum_norm_trace_blockCrossCovℂ_mul_le`.
* `Papers.«arxiv-2103.03204».pairLeft`, `Papers.«arxiv-2103.03204».pairRight`,
  `Papers.«arxiv-2103.03204».pairLeftBlock`, `Papers.«arxiv-2103.03204».pairRightBlock`,
  `Papers.«arxiv-2103.03204».woodburyNum`,
  `Papers.«arxiv-2103.03204».woodburyNum_self_div_eq`,
  `Papers.«arxiv-2103.03204».woodbury_blockAdjacency_bilinear`,
  `Papers.«arxiv-2103.03204».norm_woodburyNum_le`,
  `Papers.«arxiv-2103.03204».norm_trace_blockCrossCovℂ_mul_resolvent_sub_erase_le`.

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`): `\eqref{ort}`, `\eqref{fn4}`,
  `\eqref{VarA}`, `\eqref{GklGlk}`, `\eqref{fn5}`.

## Formalization notes

None.
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

/-! ### 1. Bernoulli indicators, isotropic block moments, and complex `blockCrossCov` algebra -/

section BlockHelpers

/-- Fourth-moment integrability and first/second moments of an a.e. `{0, 1}`-valued random
variable `ξ` with `P(ξ = 1) = p`. -/
theorem bernoulli_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ_meas : AEMeasurable ξ P) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : P (ξ ⁻¹' {1}) = ENNReal.ofReal p)
    (h01 : ∀ᵐ ω ∂P, ξ ω ∈ ({0, 1} : Set ℝ)) :
    MemLp ξ 4 P ∧ (∫ ω, ξ ω ∂P = p) ∧ (∫ ω, ξ ω ^ 2 ∂P = p) := by
  let ξ' : Ω → ℝ := hξ_meas.mk ξ
  have hξ'_meas : Measurable ξ' := hξ_meas.measurable_mk
  have hae : ξ =ᵐ[P] ξ' := hξ_meas.ae_eq_mk
  have h01' : ∀ᵐ ω ∂P, ξ' ω ∈ ({0, 1} : Set ℝ) :=
    (h01.and hae).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1
  have hpre : P (ξ' ⁻¹' {1}) = ENNReal.ofReal p := by
    rw [← hp1]
    have hnull : P {ω | ξ ω ≠ ξ' ω} = 0 := hae
    exact measure_congr (ae_eq_set.mpr
      ⟨measure_mono_null (t := {ω | ξ ω ≠ ξ' ω})
        (fun ω hx (h_eq : ξ ω = ξ' ω) ↦ hx.2 (h_eq.trans hx.1)) hnull,
       measure_mono_null (t := {ω | ξ ω ≠ ξ' ω})
        (fun ω hx (h_eq : ξ ω = ξ' ω) ↦ hx.2 (h_eq.symm.trans hx.1)) hnull⟩)
  let S : Set Ω := ξ' ⁻¹' {1}
  have hS : MeasurableSet S := hξ'_meas (measurableSet_singleton 1)
  have hind_ae : ξ' =ᵐ[P] S.indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [h01'] with ω hω
    rcases mem_insert_iff.mp hω with h0 | h1
    · have hnot : ω ∉ S := by simp [S, h0]
      rw [h0, Set.indicator_of_notMem hnot]
    · have h1' : ξ' ω = 1 := mem_singleton_iff.mp h1
      have hmem : ω ∈ S := by simp [S, h1']
      rw [h1', Set.indicator_of_mem hmem]
  have hmem4 : MemLp ξ 4 P :=
    (MemLp.of_bound hξ'_meas.aestronglyMeasurable 1 (h01'.mono fun ω hω ↦ by
      rcases mem_insert_iff.mp hω with h0 | h1
      · simp [h0]
      · have h1' : ξ' ω = 1 := mem_singleton_iff.mp h1
        simp [h1'])).ae_eq hae.symm
  have hint1 : ∫ ω, ξ ω ∂P = p := by
    rw [integral_congr_ae (hae.trans hind_ae), integral_indicator_const 1 hS, smul_eq_mul, mul_one,
      measureReal_def, hpre, ENNReal.toReal_ofReal hp0]
  have hint2 : ∫ ω, ξ ω ^ 2 ∂P = p := by
    have hsq_ae : (fun ω ↦ ξ ω ^ 2) =ᵐ[P] ξ :=
      h01.mono fun ω hω ↦ by
        rcases mem_insert_iff.mp hω with h0 | h1
        · simp [h0]
        · have h1' : ξ ω = 1 := mem_singleton_iff.mp h1
          simp [h1']
    rw [integral_congr_ae hsq_ae, hint1]
  exact ⟨hmem4, hint1, hint2⟩

/-- Cross-moment matrix of single-block embeddings `blockUnitVec k u` and `blockUnitVec ℓ u` for
an isotropic random vector `u` (`E[u uᵀ] = D⁻¹ • 1`). -/
theorem crossMomentMatrix_blockUnitVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R D : ℕ} (k ℓ : Fin R) {u : Ω → Fin D → ℝ}
    (hu : MemLp (fun ω ↦ WithLp.toLp 2 (u ω)) 2 P)
    (hiso : secondMomentMatrix P u = (D : ℝ)⁻¹ • 1) :
    crossMomentMatrix P (fun ω ↦ blockUnitVec k (u ω)) (fun ω ↦ blockUnitVec ℓ (u ω)) =
      blockCrossCov D k ℓ := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [crossMomentMatrix_apply, blockUnitVec_apply, blockCrossCov_apply]
  have hint : Integrable (fun ω ↦ u ω α * u ω β) P :=
    (hu.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj α)).integrable_mul
      (hu.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj β))
  have hrewrite :
      (fun ω ↦ ((if i = k then (1 : ℝ) else 0) * u ω α) *
        ((if j = ℓ then (1 : ℝ) else 0) * u ω β)) =
      fun ω ↦ ((if i = k then (1 : ℝ) else 0) * (if j = ℓ then (1 : ℝ) else 0)) *
        (u ω α * u ω β) := funext fun _ ↦ by ring
  rw [hrewrite, integral_const_mul]
  have hentry : ∫ ω, u ω α * u ω β ∂P = (D : ℝ)⁻¹ * (if α = β then 1 else 0) := by
    have h := congrFun (congrFun hiso α) β
    simpa [secondMomentMatrix_apply, Matrix.smul_apply, Matrix.one_apply] using h
  rw [hentry]; ring

/-- Complexification `(blockCrossCov D p q).map Complex.ofReal` of the block cross-covariance. -/
def blockCrossCovℂ {R : ℕ} (D : ℕ) (p q : Fin R) :
    Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
  (blockCrossCov D p q).map Complex.ofReal

theorem blockCrossCovℂ_def {R : ℕ} (D : ℕ) (p q : Fin R) :
    blockCrossCovℂ D p q = (blockCrossCov D p q).map Complex.ofReal := by rfl

@[simp, grind =]
theorem blockCrossCovℂ_apply {R : ℕ} (D : ℕ) (p q : Fin R) (q₁ q₂ : Fin R × Fin D) :
    blockCrossCovℂ D p q q₁ q₂ = ((blockCrossCov D p q q₁ q₂ : ℝ) : ℂ) := by rfl

/-- Transpose of `blockCrossCovℂ D p q` swaps the block indices `p` and `q`. -/
theorem transpose_blockCrossCovℂ {R : ℕ} (D : ℕ) (p q : Fin R) :
    (blockCrossCovℂ D p q)ᵀ = blockCrossCovℂ D q p := by
  ext q₁ q₂
  simp only [blockCrossCovℂ_def, Matrix.transpose_apply, Matrix.map_apply]
  exact congrArg Complex.ofReal
    (congrFun (congrFun (transpose_blockCrossCov D p q) q₁) q₂)

/-- Euclidean operator norm bound `‖blockCrossCovℂ D p q‖ ≤ D⁻¹`. -/
theorem l2_opNorm_blockCrossCovℂ_le {R : ℕ} (D : ℕ) (p q : Fin R) :
    ‖blockCrossCovℂ D p q‖ ≤ (D : ℝ)⁻¹ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsq : ‖WithLp.toLp 2 (blockCrossCovℂ D p q *ᵥ x.ofLp)‖ ^ 2 ≤ ((D : ℝ)⁻¹ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hrow (i : Fin R) :
        ∑ α : Fin D, ‖(blockCrossCovℂ D p q *ᵥ x.ofLp) (i, α)‖ ^ 2 =
          if i = p then ((D : ℝ)⁻¹) ^ 2 * ∑ α : Fin D, ‖x.ofLp (q, α)‖ ^ 2 else 0 := by
      by_cases hip : i = p
      · subst hip; simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hval : (blockCrossCovℂ D i q *ᵥ x.ofLp) (i, α) =
            ((D : ℕ) : ℂ)⁻¹ * x.ofLp (q, α) := by
          simp only [blockCrossCovℂ_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
            Matrix.map_apply, blockCrossCov_apply, ↓reduceIte, one_mul]
          rw [Finset.sum_eq_single q]
          · rw [Finset.sum_eq_single α]
            · simp
            · intro β _ hβ; simp [Ne.symm hβ]
            · intro h; exact absurd (Finset.mem_univ α) h
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ q) h
        rw [hval, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
      · simp only [hip, ↓reduceIte]
        exact Finset.sum_eq_zero fun α _ ↦ by
          simp [Matrix.mulVec, dotProduct, hip]
    simp_rw [hrow]
    have hsum_p : (∑ i : Fin R, if i = p then
        ((D : ℝ)⁻¹) ^ 2 * ∑ α : Fin D, ‖x.ofLp (q, α)‖ ^ 2 else 0) =
        ((D : ℝ)⁻¹) ^ 2 * ∑ α : Fin D, ‖x.ofLp (q, α)‖ ^ 2 := by
      rw [Finset.sum_eq_single p]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ p) h
    rw [hsum_p, mul_pow]
    have hblock : ∑ α : Fin D, ‖x.ofLp (q, α)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun j : Fin R ↦ ∑ α : Fin D, ‖x.ofLp (j, α)‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
    exact mul_le_mul_of_nonneg_left hblock (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Explicit trace formula `tr(Q^{pq} M) = D⁻¹ ∑ α M_{(q, α), (p, α)}`. -/
theorem trace_blockCrossCovℂ_mul_eq {R D : ℕ} (p q : Fin R)
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ) :
    (blockCrossCovℂ D p q * M).trace = ((D : ℕ) : ℂ)⁻¹ * ∑ α : Fin D, M (q, α) (p, α) := by
  rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockCrossCovℂ_def,
      Matrix.map_apply, blockCrossCov_apply, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβ; simp [Ne.symm hβ]
      · intro h; exact absurd (Finset.mem_univ α) h
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ q) h
  · intro i _ hi; exact Finset.sum_eq_zero fun α _ ↦ by
      simp [blockCrossCovℂ_def, Matrix.mul_apply, hi]
  · intro h; exact absurd (Finset.mem_univ p) h

/-- Operator-norm trace bound `‖tr(Q^{pq} M)‖ ≤ ‖M‖` for `1 ≤ D`. -/
theorem norm_trace_blockCrossCovℂ_mul_le {R D : ℕ} (hD : 1 ≤ D) (p q : Fin R)
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ) :
    ‖(blockCrossCovℂ D p q * M).trace‖ ≤ ‖M‖ := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [trace_blockCrossCovℂ_mul_eq, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ α : Fin D, M (q, α) (p, α)‖ ≤ (D : ℝ) * ‖M‖ :=
    (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun α _ ↦ Matrix.norm_apply_le_l2_opNorm M (q, α) (p, α)).trans_eq
        (by simp)
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hD_pos.le)).trans_eq
    (by field_simp [hD_pos.ne'])

/-- Complex partition-of-unity trace identity `∑ k, tr(Q^{kk} M) = D⁻¹ tr M`. -/
theorem sum_trace_blockCrossCovℂ_self_mul {R D : ℕ}
    (M : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ) :
    ∑ k : Fin R, (blockCrossCovℂ D k k * M).trace = ((D : ℕ) : ℂ)⁻¹ * M.trace := by
  simp_rw [trace_blockCrossCovℂ_mul_eq, ← Finset.mul_sum]
  rw [Matrix.trace, Fintype.sum_prod_type]; rfl

/-- Action of `blockCrossCovℂ D p q` on `vecOfReal (blockUnitVec k u)`. -/
theorem blockCrossCovℂ_mulVec_vecOfReal_blockUnitVec {R D : ℕ} (p q k : Fin R)
    (u : Fin D → ℝ) :
    blockCrossCovℂ D p q *ᵥ vecOfReal (blockUnitVec k u) =
      if k = q then ((D : ℕ) : ℂ)⁻¹ • vecOfReal (blockUnitVec p u) else 0 := by
  ext ⟨i, α⟩
  simp only [blockCrossCovℂ_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.map_apply, blockCrossCov_apply, vecOfReal_apply, blockUnitVec_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single α]
    · by_cases hkq : k = q
      · subst hkq; by_cases hip : i = p <;> simp [hip]
      · simp [hkq]
    · intro β _ hβ; simp [Ne.symm hβ]
    · intro h; exact absurd (Finset.mem_univ α) h
  · intro m _ hm; simp [hm]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Exact expansion of `tr(Q^{pq} * blockAdjacencyMatrix ξ v * G)` over upper-triangular pairs
for a symmetric complex matrix `G` (`Gᵀ = G`). -/
theorem trace_blockCrossCovℂ_mul_blockAdjacency_mul {R D : ℕ}
    (p q : Fin R) (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ)
    {G : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ} (hGT : Gᵀ = G) :
    (blockCrossCovℂ D p q *
        ((blockAdjacencyMatrix ξ v).map Complex.ofReal * G)).trace =
      ((D : ℕ) : ℂ)⁻¹ * ∑ a : UpperPair R, (ξ a : ℂ) *
        ((if q = a.1.1 then
            vecOfReal (blockUnitVec p (v a)) ⬝ᵥ
              (G *ᵥ vecOfReal (blockUnitVec a.1.2 (v a))) else 0) +
         (if q = a.1.2 then
            vecOfReal (blockUnitVec p (v a)) ⬝ᵥ
              (G *ᵥ vecOfReal (blockUnitVec a.1.1 (v a))) else 0)) := by
  let X : UpperPair R → Fin R × Fin D → ℝ := fun a ↦ blockUnitVec a.1.1 (v a)
  let Y : UpperPair R → Fin R × Fin D → ℝ := fun a ↦ blockUnitVec a.1.2 (v a)
  have hadj : (blockAdjacencyMatrix ξ v).map Complex.ofReal =
      ∑ a : UpperPair R, (ξ a : ℂ) •
        (vecMulVec (vecOfReal (Y a)) (vecOfReal (X a)) +
         vecMulVec (vecOfReal (X a)) (vecOfReal (Y a))) := by
    rw [blockAdjacencyMatrix_eq_symmetricRankTwoSum]
    ext q₁ q₂
    simp only [Matrix.map_apply, symmetricRankTwoSum_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, vecOfReal_apply, smul_eq_mul, X, Y]
    push_cast; rfl
  have htr_vv (u₁ u₂ : Fin R × Fin D → ℂ) :
      (blockCrossCovℂ D p q * (vecMulVec u₁ u₂ * G)).trace =
        (blockCrossCovℂ D p q *ᵥ u₁) ⬝ᵥ (G *ᵥ u₂) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => enter [2, x]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
      Finset.sum_congr rfl fun y _ ↦ ?_
    have hG := congrFun (congrFun hGT x) y
    simp only [Matrix.transpose_apply] at hG
    rw [hG]; ring
  rw [hadj]
  have hmul_sum :
      (blockCrossCovℂ D p q *
          ((∑ a : UpperPair R, (ξ a : ℂ) •
            (vecMulVec (vecOfReal (Y a)) (vecOfReal (X a)) +
              vecMulVec (vecOfReal (X a)) (vecOfReal (Y a)))) * G)).trace =
        ∑ a : UpperPair R,
          (blockCrossCovℂ D p q *
            ((ξ a : ℂ) •
              ((vecMulVec (vecOfReal (Y a)) (vecOfReal (X a)) +
                vecMulVec (vecOfReal (X a)) (vecOfReal (Y a))) * G))).trace := by
    rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.smul_mul]
  rw [hmul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, htr_vv, htr_vv]
  have hX : blockCrossCovℂ D p q *ᵥ vecOfReal (X a) =
      if a.1.1 = q then ((D : ℕ) : ℂ)⁻¹ • vecOfReal (blockUnitVec p (v a)) else 0 :=
    blockCrossCovℂ_mulVec_vecOfReal_blockUnitVec p q a.1.1 (v a)
  have hY : blockCrossCovℂ D p q *ᵥ vecOfReal (Y a) =
      if a.1.2 = q then ((D : ℕ) : ℂ)⁻¹ • vecOfReal (blockUnitVec p (v a)) else 0 :=
    blockCrossCovℂ_mulVec_vecOfReal_blockUnitVec p q a.1.2 (v a)
  rw [hX, hY]
  have hne : a.1.1 ≠ a.1.2 := ne_of_lt a.2
  by_cases hq1 : q = a.1.1
  · subst hq1; simp [hne, hne.symm, X, Y]; ring
  · by_cases hq2 : q = a.1.2
    · subst hq2; simp [hne, hne.symm, X, Y]; ring
    · simp [hq1, Ne.symm hq1, hq2, Ne.symm hq2]

private lemma sq_sum_finset_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ i ∈ s, ∑ _j ∈ s, f i ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h2 : ∑ _i ∈ s, ∑ j ∈ s, f j ^ 2 = (s.card : ℝ) * ∑ j ∈ s, f j ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : ∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [h1, h2, h3]; ring
  linarith

/-- Column-averaged trace bound `R⁻¹ ∑ k ‖tr(Q^{kq} G)‖ ≤ (√R)⁻¹ ‖G‖` (`\text{(vi')}`). -/
theorem inv_card_sum_norm_trace_blockCrossCovℂ_mul_le {R D : ℕ}
    (hR : 1 ≤ R) (hD : 1 ≤ D) (q : Fin R) {G : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ}
    (hGT : Gᵀ = G) :
    (R : ℝ)⁻¹ * ∑ k : Fin R, ‖(blockCrossCovℂ D k q * G).trace‖ ≤
      (Real.sqrt R)⁻¹ * ‖G‖ := by
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hterm (k : Fin R) :
      ‖(blockCrossCovℂ D k q * G).trace‖ ≤ (D : ℝ)⁻¹ * ∑ α : Fin D, ‖G (q, α) (k, α)‖ := by
    rw [trace_blockCrossCovℂ_mul_eq, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hD_pos.le)
  have hcs :
      (∑ k : Fin R, ∑ α : Fin D, ‖G (q, α) (k, α)‖) ^ 2 ≤
        ((R : ℝ) * (D : ℝ)) * ∑ k : Fin R, ∑ α : Fin D, ‖G (q, α) (k, α)‖ ^ 2 := by
    have h1 := sq_sum_finset_le_card_mul_sum_sq
      (Finset.univ : Finset (Fin R × Fin D)) (fun x ↦ ‖G (q, x.2) (x.1, x.2)‖)
    simpa [Fintype.sum_prod_type, Nat.cast_mul] using h1
  have hcol (α : Fin D) : ∑ k : Fin R, ‖G (q, α) (k, α)‖ ^ 2 ≤ ‖G‖ ^ 2 := by
    let e : EuclideanSpace ℂ (Fin R × Fin D) := PiLp.single 2 (q, α) (1 : ℂ)
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hmul : ∑ k : Fin R, ‖G (q, α) (k, α)‖ ^ 2 ≤ ‖WithLp.toLp 2 (G *ᵥ e.ofLp)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hent : (G *ᵥ e.ofLp) (k, α) = G (q, α) (k, α) := by
        have hsym := congrFun (congrFun hGT (k, α)) (q, α)
        simpa [e, Matrix.mulVec, dotProduct, PiLp.single_apply, Matrix.transpose_apply]
          using hsym.symm
      rw [← hent]
      exact Finset.single_le_sum (f := fun β : Fin D ↦ ‖(G *ᵥ e.ofLp) (k, β)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
    have hb := G.l2_opNorm_mulVec e
    rw [he, mul_one] at hb
    exact hmul.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb)
  have hsq_all :
      (∑ k : Fin R, ∑ α : Fin D, ‖G (q, α) (k, α)‖) ^ 2 ≤
        ((R : ℝ) * (D : ℝ) ^ 2) * ‖G‖ ^ 2 := by
    have hsum_col : ∑ k : Fin R, ∑ α : Fin D, ‖G (q, α) (k, α)‖ ^ 2 ≤ (D : ℝ) * ‖G‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact (Finset.sum_le_sum fun α _ ↦ hcol α).trans_eq (by simp)
    calc
      (∑ k : Fin R, ∑ α : Fin D, ‖G (q, α) (k, α)‖) ^ 2
          ≤ ((R : ℝ) * (D : ℝ)) * ∑ k : Fin R, ∑ α : Fin D, ‖G (q, α) (k, α)‖ ^ 2 := hcs
      _ ≤ ((R : ℝ) * (D : ℝ)) * ((D : ℝ) * ‖G‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_col (by positivity)
      _ = ((R : ℝ) * (D : ℝ) ^ 2) * ‖G‖ ^ 2 := by ring
  have hlin : ∑ k : Fin R, ∑ α : Fin D, ‖G (q, α) (k, α)‖ ≤
      Real.sqrt R * (D : ℝ) * ‖G‖ := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (by positivity)).mp ?_
    calc
      (∑ k : Fin R, ∑ α : Fin D, ‖G (q, α) (k, α)‖) ^ 2
          ≤ ((R : ℝ) * (D : ℝ) ^ 2) * ‖G‖ ^ 2 := hsq_all
      _ = (Real.sqrt R * (D : ℝ) * ‖G‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hR_pos.le]
  calc
    (R : ℝ)⁻¹ * ∑ k : Fin R, ‖(blockCrossCovℂ D k q * G).trace‖
        ≤ (R : ℝ)⁻¹ * ∑ k : Fin R, (D : ℝ)⁻¹ * ∑ α : Fin D, ‖G (q, α) (k, α)‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k) (by positivity)
    _ = ((R : ℝ) * (D : ℝ))⁻¹ * ∑ k : Fin R, ∑ α : Fin D, ‖G (q, α) (k, α)‖ := by
          rw [← Finset.mul_sum]; ring
    _ ≤ ((R : ℝ) * (D : ℝ))⁻¹ * (Real.sqrt R * (D : ℝ) * ‖G‖) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = (Real.sqrt R)⁻¹ * ‖G‖ := by
          have hsqR : Real.sqrt R * Real.sqrt R = (R : ℝ) := Real.mul_self_sqrt hR_pos.le
          have hsqR_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR_pos).ne'
          calc
            ((R : ℝ) * (D : ℝ))⁻¹ * (Real.sqrt R * (D : ℝ) * ‖G‖)
                = ((Real.sqrt R * Real.sqrt R) * (D : ℝ))⁻¹ * (Real.sqrt R * (D : ℝ) * ‖G‖) := by
                  rw [hsqR]
            _ = (Real.sqrt R)⁻¹ * ‖G‖ := by field_simp [hsqR_ne, hD_pos.ne']

end BlockHelpers

/-! ### 2. Rank-two Woodbury expansion and leave-one-out trace perturbations -/

section BlockWoodbury

/-- First orientation vector `X^{a.1.1}` (`s = true`) or `X^{a.1.2}` (`s = false`) of pair `a`. -/
def pairLeft {R D : ℕ} (v : UpperPair R → Fin D → ℝ) (a : UpperPair R) (s : Bool) :
    Fin R × Fin D → ℝ :=
  if s then blockUnitVec a.1.1 (v a) else blockUnitVec a.1.2 (v a)

theorem pairLeft_def {R D : ℕ} (v : UpperPair R → Fin D → ℝ) (a : UpperPair R) (s : Bool) :
    pairLeft v a s = if s then blockUnitVec a.1.1 (v a) else blockUnitVec a.1.2 (v a) := by rfl

@[simp, grind =]
theorem pairLeft_apply {R D : ℕ} (v : UpperPair R → Fin D → ℝ) (a : UpperPair R) (s : Bool)
    (q : Fin R × Fin D) :
    pairLeft v a s q =
      (if s then blockUnitVec a.1.1 (v a) else blockUnitVec a.1.2 (v a)) q := by rfl

/-- Second orientation vector `X^{a.1.2}` (`s = true`) or `X^{a.1.1}` (`s = false`) of pair `a`. -/
def pairRight {R D : ℕ} (v : UpperPair R → Fin D → ℝ) (a : UpperPair R) (s : Bool) :
    Fin R × Fin D → ℝ :=
  if s then blockUnitVec a.1.2 (v a) else blockUnitVec a.1.1 (v a)

theorem pairRight_def {R D : ℕ} (v : UpperPair R → Fin D → ℝ) (a : UpperPair R) (s : Bool) :
    pairRight v a s = if s then blockUnitVec a.1.2 (v a) else blockUnitVec a.1.1 (v a) := by rfl

@[simp, grind =]
theorem pairRight_apply {R D : ℕ} (v : UpperPair R → Fin D → ℝ) (a : UpperPair R) (s : Bool)
    (q : Fin R × Fin D) :
    pairRight v a s q =
      (if s then blockUnitVec a.1.2 (v a) else blockUnitVec a.1.1 (v a)) q := by rfl

/-- Active block index `a.1.1` (`s = true`) or `a.1.2` (`s = false`) of `pairLeft`. -/
def pairLeftBlock {R : ℕ} (a : UpperPair R) (s : Bool) : Fin R :=
  if s then a.1.1 else a.1.2

theorem pairLeftBlock_def {R : ℕ} (a : UpperPair R) (s : Bool) :
    pairLeftBlock a s = if s then a.1.1 else a.1.2 := by rfl

/-- Partner block index `a.1.2` (`s = true`) or `a.1.1` (`s = false`) of `pairRight`. -/
def pairRightBlock {R : ℕ} (a : UpperPair R) (s : Bool) : Fin R :=
  if s then a.1.2 else a.1.1

theorem pairRightBlock_def {R : ℕ} (a : UpperPair R) (s : Bool) :
    pairRightBlock a s = if s then a.1.2 else a.1.1 := by rfl

theorem pairLeft_eq_blockUnitVec {R D : ℕ} (v : UpperPair R → Fin D → ℝ)
    (a : UpperPair R) (s : Bool) :
    pairLeft v a s = blockUnitVec (pairLeftBlock a s) (v a) := by
  cases s <;> rfl

theorem pairRight_eq_blockUnitVec {R D : ℕ} (v : UpperPair R → Fin D → ℝ)
    (a : UpperPair R) (s : Bool) :
    pairRight v a s = blockUnitVec (pairRightBlock a s) (v a) := by
  cases s <;> rfl

/-- Numerator `(w, G₀ u₁)(1 + (u₁, G₀ u₂)) - (u₁, G₀ u₁)(w, G₀ u₂)` in the rank-two Woodbury
bilinear expansion (`\eqref{ranktwo}`). -/
def woodburyNum {ι : Type*} [Fintype ι] (G₀ : Matrix ι ι ℂ) (w u₁ u₂ : ι → ℝ) : ℂ :=
  (vecOfReal w ⬝ᵥ (G₀ *ᵥ vecOfReal u₁)) * (1 + vecOfReal u₁ ⬝ᵥ (G₀ *ᵥ vecOfReal u₂)) -
    (vecOfReal u₁ ⬝ᵥ (G₀ *ᵥ vecOfReal u₁)) * (vecOfReal w ⬝ᵥ (G₀ *ᵥ vecOfReal u₂))

theorem woodburyNum_def {ι : Type*} [Fintype ι] (G₀ : Matrix ι ι ℂ) (w u₁ u₂ : ι → ℝ) :
    woodburyNum G₀ w u₁ u₂ =
      (vecOfReal w ⬝ᵥ (G₀ *ᵥ vecOfReal u₁)) * (1 + vecOfReal u₁ ⬝ᵥ (G₀ *ᵥ vecOfReal u₂)) -
        (vecOfReal u₁ ⬝ᵥ (G₀ *ᵥ vecOfReal u₁)) * (vecOfReal w ⬝ᵥ (G₀ *ᵥ vecOfReal u₂)) := by
  rfl

/-- Leave-one-out decomposition of `blockAdjacencyMatrix` using oriented pair vectors. -/
theorem blockAdjacencyMatrix_eq_erase_add_pair {R D : ℕ}
    (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) (a : UpperPair R) (s : Bool) :
    blockAdjacencyMatrix ξ v =
      symmetricRankTwoSumErase ξ
        (fun b ↦ blockUnitVec b.1.1 (v b)) (fun b ↦ blockUnitVec b.1.2 (v b)) a +
      ξ a • (vecMulVec (pairRight v a s) (pairLeft v a s) +
        vecMulVec (pairLeft v a s) (pairRight v a s)) := by
  rw [blockAdjacencyMatrix_eq_symmetricRankTwoSum, symmetricRankTwoSum_eq_erase_add _ _ _ a,
    pairLeft_def, pairRight_def]
  cases s with
  | false => simp [add_comm]
  | true => simp

/-- Orientation invariance of `rankTwoDenom` for symmetric `G₀`. -/
theorem rankTwoDenom_pair_eq {R D : ℕ} (G₀ : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ)
    (hG₀ : G₀ᵀ = G₀) (c : ℝ) (v : UpperPair R → Fin D → ℝ) (a : UpperPair R) (s : Bool) :
    rankTwoDenom G₀ c (pairLeft v a s) (pairRight v a s) =
      rankTwoDenom G₀ c (blockUnitVec a.1.1 (v a)) (blockUnitVec a.1.2 (v a)) := by
  cases s
  · exact rankTwoDenom_comm hG₀ c _ _
  · rfl

/-- Self-paired Woodbury cancellation `woodburyNum G₀ u₂ u₁ u₂ / Δ = 1 - (1 + (u₁, G₀ u₂)) / Δ`. -/
theorem woodburyNum_self_div_eq {ι : Type*} [Fintype ι]
    {G₀ : Matrix ι ι ℂ} (hG₀ : G₀ᵀ = G₀) (u₁ u₂ : ι → ℝ)
    (hden : rankTwoDenom G₀ 1 u₁ u₂ ≠ 0) :
    woodburyNum G₀ u₂ u₁ u₂ / rankTwoDenom G₀ 1 u₁ u₂ =
      1 - (1 + vecOfReal u₁ ⬝ᵥ (G₀ *ᵥ vecOfReal u₂)) / rankTwoDenom G₀ 1 u₁ u₂ := by
  have hsym : vecOfReal u₂ ⬝ᵥ (G₀ *ᵥ vecOfReal u₁) = vecOfReal u₁ ⬝ᵥ (G₀ *ᵥ vecOfReal u₂) :=
    dotProduct_mulVec_vecOfReal_symm hG₀ u₂ u₁
  apply mul_right_cancel₀ hden
  rw [div_mul_cancel₀ _ hden, sub_mul, one_mul, div_mul_cancel₀ _ hden,
    woodburyNum_def, rankTwoDenom_def, hsym]
  simp only [Complex.ofReal_one, one_mul, one_pow]; ring

/-- Woodbury expansion of `ξ_a * (w, G pairLeft_a)` in terms of the leave-one-out resolvent `G₀`. -/
theorem woodbury_blockAdjacency_bilinear {R D : ℕ}
    (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) (a : UpperPair R) (s : Bool)
    {C₀ : ℝ} (hv : ‖WithLp.toLp 2 (v a)‖ ^ 2 ≤ C₀)
    {z : ℂ} (hz : z.im ≠ 0) (hη : 6 * C₀ ≤ z.im) (hξ01 : ξ a ∈ ({0, 1} : Set ℝ))
    (w : Fin R × Fin D → ℝ) :
    let G : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
      ((blockAdjacencyMatrix ξ v).map Complex.ofReal - z • 1)⁻¹
    let G₀ : Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
      ((symmetricRankTwoSumErase ξ
        (fun b ↦ blockUnitVec b.1.1 (v b)) (fun b ↦ blockUnitVec b.1.2 (v b)) a).map
        Complex.ofReal - z • 1)⁻¹
    (ξ a : ℂ) * (vecOfReal w ⬝ᵥ (G *ᵥ vecOfReal (pairLeft v a s))) =
      (ξ a : ℂ) * (woodburyNum G₀ w (pairLeft v a s) (pairRight v a s) /
        rankTwoDenom G₀ 1 (pairLeft v a s) (pairRight v a s)) := by
  intro G G₀
  rcases mem_insert_iff.mp hξ01 with h0 | h1
  · simp [h0]
  · rw [mem_singleton_iff] at h1
    have hC₀ : 0 ≤ C₀ := (sq_nonneg _).trans hv
    have hS : (symmetricRankTwoSumErase ξ
        (fun b ↦ blockUnitVec b.1.1 (v b)) (fun b ↦ blockUnitVec b.1.2 (v b)) a).IsHermitian :=
      isHermitian_symmetricRankTwoSumErase ξ
        (fun b ↦ blockUnitVec b.1.1 (v b)) (fun b ↦ blockUnitVec b.1.2 (v b)) a
    have hl : ‖WithLp.toLp 2 (pairLeft v a s)‖ ^ 2 ≤ C₀ := by
      cases s <;> simpa [pairLeft_def] using hv
    have hr : ‖WithLp.toLp 2 (pairRight v a s)‖ ^ 2 ≤ C₀ := by
      cases s <;> simpa [pairRight_def] using hv
    have hz_pos : 0 < z.im :=
      lt_of_le_of_ne ((by positivity : (0 : ℝ) ≤ 6 * C₀).trans hη) (Ne.symm hz)
    have hη' : 6 * |(1 : ℝ)| * C₀ ≤ |z.im| := by
      rw [abs_one, mul_one, abs_of_pos hz_pos]; exact hη
    have hden := IsHermitian.rankTwoDenom_ne_zero hS hl hr hz hη'
    have hG_eq : G = ((symmetricRankTwoSumErase ξ
        (fun b ↦ blockUnitVec b.1.1 (v b)) (fun b ↦ blockUnitVec b.1.2 (v b)) a +
        (1 : ℝ) • (vecMulVec (pairRight v a s) (pairLeft v a s) +
          vecMulVec (pairLeft v a s) (pairRight v a s))).map Complex.ofReal - z • 1)⁻¹ := by
      dsimp only [G]; rw [blockAdjacencyMatrix_eq_erase_add_pair ξ v a s, h1]
    rw [h1, Complex.ofReal_one, one_mul, one_mul, hG_eq,
      IsHermitian.inv_map_ofReal_add_smul_symmVecMulVec_mulVec hS 1 _ _ hz hden,
      dotProduct_smul, smul_eq_mul, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_comm, woodburyNum_def]
    dsimp only [G₀]; simp only [Complex.ofReal_one, one_mul]; ring

/-- Operator-norm bound on `woodburyNum G₀ w u₁ u₂`. -/
theorem norm_woodburyNum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G₀ : Matrix ι ι ℂ} {C₀ η₀ : ℝ} (hη₀ : 1 ≤ η₀) (hG₀ : ‖G₀‖ ≤ η₀⁻¹)
    {w u₁ u₂ : ι → ℝ} (hw : ‖WithLp.toLp 2 w‖ ^ 2 ≤ C₀)
    (hu₁ : ‖WithLp.toLp 2 u₁‖ ^ 2 ≤ C₀) (hu₂ : ‖WithLp.toLp 2 u₂‖ ^ 2 ≤ C₀) :
    ‖woodburyNum G₀ w u₁ u₂‖ ≤ 2 * (C₀ / η₀) * (1 + C₀ / η₀) := by
  have hC₀ : 0 ≤ C₀ := (sq_nonneg _).trans hw
  have hform (x y : ι → ℝ) (hx : ‖WithLp.toLp 2 x‖ ^ 2 ≤ C₀) (hy : ‖WithLp.toLp 2 y‖ ^ 2 ≤ C₀) :
      ‖vecOfReal x ⬝ᵥ (G₀ *ᵥ vecOfReal y)‖ ≤ C₀ / η₀ := by
    have hxy : ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ ≤ C₀ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 x), norm_nonneg (WithLp.toLp 2 y),
        sq_nonneg (‖WithLp.toLp 2 x‖ - ‖WithLp.toLp 2 y‖)]
    calc
      ‖vecOfReal x ⬝ᵥ (G₀ *ᵥ vecOfReal y)‖
          ≤ ‖G₀‖ * (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) := by
            linarith [norm_dotProduct_mulVec_vecOfReal_le G₀ x y]
      _ ≤ η₀⁻¹ * C₀ := mul_le_mul hG₀ hxy (by positivity) (by positivity)
      _ = C₀ / η₀ := by ring
  have h1 := hform w u₁ hw hu₁
  have h2 := hform u₁ u₂ hu₁ hu₂
  have h3 := hform u₁ u₁ hu₁ hu₁
  have h4 := hform w u₂ hw hu₂
  rw [woodburyNum_def]
  calc
    ‖(vecOfReal w ⬝ᵥ (G₀ *ᵥ vecOfReal u₁)) * (1 + vecOfReal u₁ ⬝ᵥ (G₀ *ᵥ vecOfReal u₂)) -
        (vecOfReal u₁ ⬝ᵥ (G₀ *ᵥ vecOfReal u₁)) * (vecOfReal w ⬝ᵥ (G₀ *ᵥ vecOfReal u₂))‖
        ≤ ‖vecOfReal w ⬝ᵥ (G₀ *ᵥ vecOfReal u₁)‖ * ‖1 + vecOfReal u₁ ⬝ᵥ (G₀ *ᵥ vecOfReal u₂)‖ +
          ‖vecOfReal u₁ ⬝ᵥ (G₀ *ᵥ vecOfReal u₁)‖ * ‖vecOfReal w ⬝ᵥ (G₀ *ᵥ vecOfReal u₂)‖ :=
      (norm_sub_le _ _).trans (by simp)
    _ ≤ (C₀ / η₀) * (1 + C₀ / η₀) + (C₀ / η₀) * (C₀ / η₀) := by
      gcongr
      exact (norm_add_le _ _).trans (by simpa using add_le_add_left h2 1)
    _ ≤ 2 * (C₀ / η₀) * (1 + C₀ / η₀) := by nlinarith [div_nonneg hC₀ (zero_le_one.trans hη₀)]

/-- Leave-one-out trace perturbation `‖tr(Q^{pq} (G - G^{(a)}))‖ ≤ 2 |ξ_a| C₀ / (D (Im z)²)`. -/
theorem norm_trace_blockCrossCovℂ_mul_resolvent_sub_erase_le {R D : ℕ} (hD : 1 ≤ D)
    (p q : Fin R) (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) (a : UpperPair R)
    {C₀ : ℝ} (hv : ‖WithLp.toLp 2 (v a)‖ ^ 2 ≤ C₀) {z : ℂ} (hz : z.im ≠ 0) :
    ‖(blockCrossCovℂ D p q *
        (((blockAdjacencyMatrix ξ v).map Complex.ofReal - z • 1)⁻¹ -
         ((symmetricRankTwoSumErase ξ
           (fun b ↦ blockUnitVec b.1.1 (v b)) (fun b ↦ blockUnitVec b.1.2 (v b)) a).map
           Complex.ofReal - z • 1)⁻¹)).trace‖ ≤
      2 * |ξ a| * C₀ / ((D : ℝ) * z.im ^ 2) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [blockAdjacencyMatrix_eq_symmetricRankTwoSum, symmetricRankTwoSum_eq_erase_add _ _ _ a]
  have h1 := IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_symmVecMulVec_sub_le
    (isHermitian_symmetricRankTwoSumErase ξ
      (fun b ↦ blockUnitVec b.1.1 (v b)) (fun b ↦ blockUnitVec b.1.2 (v b)) a)
    (blockCrossCovℂ D p q) (ξ a) (blockUnitVec a.1.1 (v a)) (blockUnitVec a.1.2 (v a)) hz
  rw [norm_toLp_blockUnitVec, norm_toLp_blockUnitVec] at h1
  refine h1.trans ?_
  have hq_sq : ‖blockCrossCovℂ D p q‖ * ‖WithLp.toLp 2 (v a)‖ ^ 2 ≤ (D : ℝ)⁻¹ * C₀ :=
    mul_le_mul (l2_opNorm_blockCrossCovℂ_le D p q) hv (sq_nonneg _) (by positivity)
  have hnum : 2 * |ξ a| * ‖blockCrossCovℂ D p q‖ * ‖WithLp.toLp 2 (v a)‖ *
      ‖WithLp.toLp 2 (v a)‖ ≤ 2 * |ξ a| * ((D : ℝ)⁻¹ * C₀) := by
    nlinarith [abs_nonneg (ξ a)]
  exact (div_le_div_of_nonneg_right hnum (sq_nonneg z.im)).trans_eq (by field_simp [hD_pos.ne'])

end BlockWoodbury

/-! ### 3. Shared leave-one-out measurability and Bernoulli factorization helpers -/

section BlockMeasurabilityHelpers

private lemma aemeasurable_inv_map_ofReal_sub_smul {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {M : Ω → Matrix ι ι ℝ} (hM : AEMeasurable M P) (z : ℂ) :
    AEMeasurable (fun ω ↦ ((M ω).map Complex.ofReal - z • 1)⁻¹) P := by
  refine TauCeti.measurable_matrix_inv.comp_aemeasurable
    (aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_)
  simp only [Matrix.sub_apply, Matrix.map_apply]
  exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
    ((Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hM)).sub aemeasurable_const

theorem aemeasurable_inv_blockAdjacency {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R D : ℕ} {ξ : UpperPair R → Ω → ℝ} (hξ : ∀ b, AEMeasurable (ξ b) P)
    {v : UpperPair R → Ω → Fin D → ℝ} (hv : ∀ b, AEMeasurable (v b) P) (z : ℂ) :
    AEMeasurable (fun ω ↦
      ((blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)).map Complex.ofReal - z • 1)⁻¹) P := by
  have hA : AEMeasurable (fun ω ↦ blockAdjacencyMatrix (fun b ↦ ξ b ω) (fun b ↦ v b ω)) P := by
    refine aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_
    simp only [blockAdjacencyMatrix_apply]
    split_ifs
    · exact (hξ _).mul (((measurable_pi_apply i.2).comp_aemeasurable (hv _)).mul
        ((measurable_pi_apply j.2).comp_aemeasurable (hv _)))
    · exact (hξ _).mul (((measurable_pi_apply i.2).comp_aemeasurable (hv _)).mul
        ((measurable_pi_apply j.2).comp_aemeasurable (hv _)))
    · exact aemeasurable_const
  exact aemeasurable_inv_map_ofReal_sub_smul hA z

theorem aemeasurable_inv_blockAdjacencyErase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R D : ℕ} {ξ : UpperPair R → Ω → ℝ} (hξ : ∀ b, AEMeasurable (ξ b) P)
    {v : UpperPair R → Ω → Fin D → ℝ} (hv : ∀ b, AEMeasurable (v b) P)
    (a : UpperPair R) (z : ℂ) :
    AEMeasurable (fun ω ↦
      ((symmetricRankTwoSumErase (fun b ↦ ξ b ω)
        (fun b ↦ blockUnitVec b.1.1 (v b ω)) (fun b ↦ blockUnitVec b.1.2 (v b ω)) a).map
        Complex.ofReal - z • 1)⁻¹) P := by
  have hS : AEMeasurable (fun ω ↦ symmetricRankTwoSumErase (fun b ↦ ξ b ω)
      (fun b ↦ blockUnitVec b.1.1 (v b ω)) (fun b ↦ blockUnitVec b.1.2 (v b ω)) a) P := by
    refine aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ ?_
    simp only [symmetricRankTwoSumErase_apply, blockUnitVec_apply]
    refine Finset.aemeasurable_fun_sum (Finset.univ.erase a) fun b _ ↦ (hξ b).mul ?_
    have hv1 : AEMeasurable (fun ω ↦ v b ω i.2) P :=
      (measurable_pi_apply i.2).comp_aemeasurable (hv b)
    have hv2 : AEMeasurable (fun ω ↦ v b ω j.2) P :=
      (measurable_pi_apply j.2).comp_aemeasurable (hv b)
    exact (((aemeasurable_const (b := (if i.1 = b.1.2 then (1 : ℝ) else 0))).mul hv1).mul
        ((aemeasurable_const (b := (if j.1 = b.1.1 then (1 : ℝ) else 0))).mul hv2)).add
      (((aemeasurable_const (b := (if i.1 = b.1.1 then (1 : ℝ) else 0))).mul hv1).mul
        ((aemeasurable_const (b := (if j.1 = b.1.2 then (1 : ℝ) else 0))).mul hv2))
  exact aemeasurable_inv_map_ofReal_sub_smul hS z

/-- Leave-one-out resolvent `G^{(a)}` as a function of the erased tuple `(ξ_b, v_b)_{b ≠ a}`. -/
def eraseResolventOfTuple {R D : ℕ} (a : UpperPair R) (z : ℂ)
    (w : ∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) :
    Matrix (Fin R × Fin D) (Fin R × Fin D) ℂ :=
  ((∑ b : {b : UpperPair R // b ≠ a}, (w b).1 •
    (vecMulVec (blockUnitVec b.1.1.2 (w b).2) (blockUnitVec b.1.1.1 (w b).2) +
     vecMulVec (blockUnitVec b.1.1.1 (w b).2) (blockUnitVec b.1.1.2 (w b).2))).map
    Complex.ofReal - z • 1)⁻¹

theorem eraseResolventOfTuple_def {R D : ℕ} (a : UpperPair R) (z : ℂ)
    (w : ∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) :
    eraseResolventOfTuple a z w =
      ((∑ b : {b : UpperPair R // b ≠ a}, (w b).1 •
        (vecMulVec (blockUnitVec b.1.1.2 (w b).2) (blockUnitVec b.1.1.1 (w b).2) +
         vecMulVec (blockUnitVec b.1.1.1 (w b).2) (blockUnitVec b.1.1.2 (w b).2))).map
        Complex.ofReal - z • 1)⁻¹ := by rfl

private lemma continuous_blockUnitVec {R D : ℕ} (k : Fin R) :
    Continuous (blockUnitVec (R := R) (D := D) k) :=
  continuous_pi fun q ↦ by simp only [blockUnitVec_apply]; fun_prop

attribute [local fun_prop] continuous_blockUnitVec in
theorem measurable_eraseResolventOfTuple {R D : ℕ} (a : UpperPair R) (z : ℂ) :
    Measurable (eraseResolventOfTuple (D := D) a z) := by
  rw [show eraseResolventOfTuple (D := D) a z = fun w ↦
      ((∑ b : {b : UpperPair R // b ≠ a}, (w b).1 •
        (vecMulVec (blockUnitVec b.1.1.2 (w b).2) (blockUnitVec b.1.1.1 (w b).2) +
         vecMulVec (blockUnitVec b.1.1.1 (w b).2) (blockUnitVec b.1.1.2 (w b).2))).map
        Complex.ofReal - z • 1)⁻¹ from funext (eraseResolventOfTuple_def a z)]
  refine TauCeti.measurable_matrix_inv.comp (Continuous.measurable ?_)
  fun_prop

theorem eraseResolventOfTuple_apply {R D : ℕ}
    (ξ : UpperPair R → ℝ) (v : UpperPair R → Fin D → ℝ) (a : UpperPair R) (z : ℂ) :
    eraseResolventOfTuple a z (fun b : {b : UpperPair R // b ≠ a} ↦ (ξ b.1, v b.1)) =
      ((symmetricRankTwoSumErase ξ
        (fun b ↦ blockUnitVec b.1.1 (v b)) (fun b ↦ blockUnitVec b.1.2 (v b)) a).map
        Complex.ofReal - z • 1)⁻¹ := by
  rw [eraseResolventOfTuple_def]; congr 3; ext i j
  rw [symmetricRankTwoSumErase_apply, Matrix.sum_apply]
  refine Finset.sum_bij (fun (b : {b : UpperPair R // b ≠ a}) _ ↦ b.1)
    (fun b _ ↦ Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ by simp [vecMulVec_apply])

/-- Factorization `E[ξ_a * Φ(v_a, (ξ_b, v_b)_{b ≠ a})] = p * E[Φ(...)]` for Bernoulli `ξ_a`. -/
theorem integral_xi_mul_of_indep_erase {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R D : ℕ}
    {ξ : UpperPair R → Ω → ℝ} (hξ : ∀ b, AEMeasurable (ξ b) P) (hiξ : iIndepFun ξ P)
    {v : UpperPair R → Ω → Fin D → ℝ} (hv : ∀ b, AEMeasurable (v b) P) (hiv : iIndepFun v P)
    (hξv : IndepFun (fun ω b ↦ ξ b ω) (fun ω b ↦ v b ω) P)
    (a : UpperPair R) {p : ℝ} (hp0 : 0 ≤ p)
    (hξ_bern : P (ξ a ⁻¹' {1}) = ENNReal.ofReal p ∧ ∀ᵐ ω ∂P, ξ a ω ∈ ({0, 1} : Set ℝ))
    {Φ : (Fin D → ℝ) × (∀ _ : {b : UpperPair R // b ≠ a}, ℝ × (Fin D → ℝ)) → ℂ}
    (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable (fun ω ↦ Φ (v a ω, fun b ↦ (ξ b.1 ω, v b.1 ω))) P) :
    ∫ ω, (ξ a ω : ℂ) * Φ (v a ω, fun b ↦ (ξ b.1 ω, v b.1 ω)) ∂P =
      (p : ℂ) * ∫ ω, Φ (v a ω, fun b ↦ (ξ b.1 ω, v b.1 ω)) ∂P := by
  have hind_ξ : IndepFun (fun ω ↦ (ξ a ω : ℂ))
      (fun ω ↦ Φ (v a ω, fun b : {b : UpperPair R // b ≠ a} ↦ (ξ b.1 ω, v b.1 ω))) P :=
    (indepFun_fst_snd_erase hξ hiξ hv hiv hξv a).comp Complex.continuous_ofReal.measurable hΦ_meas
  have hm := bernoulli_moments (hξ a) hp0 hξ_bern.1 hξ_bern.2
  have hξc_int : Integrable (fun ω ↦ (ξ a ω : ℂ)) P :=
    (hm.1.integrable (by norm_num)).ofReal
  rw [hind_ξ.integral_fun_mul_eq_mul_integral
    hξc_int.aestronglyMeasurable hΦ_int.aestronglyMeasurable,
    integral_complex_ofReal, hm.2.1]

end BlockMeasurabilityHelpers

end Papers.arxiv_2103_03204
