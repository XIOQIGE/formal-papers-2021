module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Jingkang Yang, Fangshuo
   Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis,
   "GIST: Distributed Training for Large-Scale Graph Convolutional Networks", ICML 2022 /
   arXiv:2102.10424 (updated 2022-03-14), https://arxiv.org/abs/2102.10424. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10424.LocalConvergence

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Global Step Error Decomposition, Mask Variance, and Duhamel Contraction

Global prediction error decomposition, subnetwork deviation identity, conditional mask variance
and pointwise deviation bounds, `ζ`-step NTK Duhamel linearization contraction, and deterministic
one-round global regression loss contraction for ICML 2022 / `arXiv:2102.10424`.

- **Main declarations**: `extendMaskSeq`, `extendMaskSeq_def`, `extendMaskSeq_val`,
  `extendMaskSeq_lt`, `subGcnPred_gistGlobalIter_succ_eq`, `gcnOneLayerPred_gistGlobalIter_succ`,
  `sum_sub_mean_sq_eq_pairwise`, `norm_sub_mean_sq_eq`, `global_error_decompose`,
  `subnetwork_deviation`, `integral_singleMask_subGcnPred_sub_sq_le`,
  `norm_sq_gcnOneLayerPred_sub_subGcnPred_le`, `norm_duhamelMatrix_pow_mulVec_le`,
  `one_sub_le_sqrt_one_sub_half_cube`, `norm_duhamel_zeta_residual_le`,
  `norm_sq_add_mul_contraction_le`, `norm_sq_gcnOneLayerPred_succ_sub_le`.
- **Source correspondence**: `example_paper.tex`
  (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14) Appendix C.5
  (`example_paper.tex:1255-1288`), Lemma 3 (`1265-1271`), Lemma 4 (`1272-1278`), plus NTK
  Duhamel `ζ`-step contraction bypassing Lemma 5.
- **Formalization Notes**: Appendix C.5 (`example_paper.tex:1287`) states conditional variance
  factor `4 n (m - 1) / m^2` instead of
  `((m - 1) / m^2) * aggSquaredL11 G * (d_1⁻¹ ∑_r ‖θ_r‖^2)`; false Lemma 5 (`1316-1323`) is
  bypassed via `norm_duhamel_zeta_residual_le` and `norm_sq_gcnOneLayerPred_succ_sub_le`.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_10424
open MeasureTheory Real
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Mask Extension, Prediction Averaging, Lemma 3, and Lemma 4 -/

section GlobalDecompose

/-- Periodic `ℕ`-indexed extension of a finite `T`-round mask sequence `m_seq`. -/
def extendMaskSeq {T d₁ m : ℕ} (hT : 0 < T) (m_seq : Fin T → Fin d₁ → Fin m) (t : ℕ) :
    Fin d₁ → Fin m :=
  fun r ↦ m_seq ⟨t % T, Nat.mod_lt t hT⟩ r

/-- Definitional expansion of `extendMaskSeq`. -/
theorem extendMaskSeq_def {T d₁ m : ℕ} (hT : 0 < T) (m_seq : Fin T → Fin d₁ → Fin m) (t : ℕ) :
    extendMaskSeq hT m_seq t = fun r ↦ m_seq ⟨t % T, Nat.mod_lt t hT⟩ r := by rfl

/-- Evaluation of `extendMaskSeq` on an index `t : Fin T`. -/
@[simp]
theorem extendMaskSeq_val {T d₁ m : ℕ} (hT : 0 < T) (m_seq : Fin T → Fin d₁ → Fin m) (t : Fin T) :
    extendMaskSeq hT m_seq t.val = m_seq t := by
  funext r; rw [extendMaskSeq_def]; simp [Nat.mod_eq_of_lt t.isLt]

/-- Evaluation of `extendMaskSeq` on `t < T`. -/
theorem extendMaskSeq_lt {T d₁ m : ℕ} (hT : 0 < T) (m_seq : Fin T → Fin d₁ → Fin m) {t : ℕ}
    (ht : t < T) : extendMaskSeq hT m_seq t = m_seq ⟨t, ht⟩ :=
  extendMaskSeq_val hT m_seq ⟨t, ht⟩

/-- On each subnetwork `j`, the masked prediction at the synchronized iterate `t + 1` agrees with
the local prediction after `ζ` steps on worker `j`. -/
theorem subGcnPred_gistGlobalIter_succ_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ) (m_seq : ℕ → Fin d₁ → Fin m)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (j : Fin m) :
    subGcnPred G X a (m_seq t) j (gistGlobalIter G X y a η ζ m_seq θ₀ (t + 1)) =
      subGcnPred G X a (m_seq t) j (gistLocalIter G X y a η ζ m_seq θ₀ t ζ j) := by
  apply WithLp.ofLp_injective 2; ext i
  change subGcnPred G X a (m_seq t) j (gistGlobalIter G X y a η ζ m_seq θ₀ (t + 1)) i =
    subGcnPred G X a (m_seq t) j (gistLocalIter G X y a η ζ m_seq θ₀ t ζ j) i
  simp only [subGcnPred_apply]; congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : m_seq t r = j
  · have hloc := gistGlobalIter_succ_eq_local G X y a η ζ m_seq θ₀ t r; rw [hr] at hloc; rw [hloc]
  · simp [show maskEntry (m_seq t) j r = 0 by
      rw [maskEntry_def, ite_eq_right_iff]; exact fun h ↦ absurd h hr]

/-- The scaled global prediction at step `t + 1` equals the average over workers `j` of the local
subnetwork predictions after `ζ` steps. -/
theorem gcnOneLayerPred_gistGlobalIter_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ) (m_seq : ℕ → Fin d₁ → Fin m)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gcnOneLayerPred G m X a (gistGlobalIter G X y a η ζ m_seq θ₀ (t + 1)) =
      (m : ℝ)⁻¹ • ∑ j : Fin m,
        subGcnPred G X a (m_seq t) j (gistLocalIter G X y a η ζ m_seq θ₀ t ζ j) := by
  rw [← inv_card_smul_sum_subGcnPred G X a (m_seq t)]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
    subGcnPred_gistGlobalIter_succ_eq G X y a η ζ m_seq θ₀ t j)

/-- General real inner-product-space variance identity relating squared deviations from the mean
to pairwise squared differences. -/
theorem sum_sub_mean_sq_eq_pairwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 0 < m) (u : Fin m → E) :
    ∑ j : Fin m, ‖((m : ℝ)⁻¹ • ∑ k : Fin m, u k) - u j‖ ^ 2 =
      (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ j' ∈ Finset.univ.filter (· < j), ‖u j - u j'‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let S : E := ∑ k : Fin m, u k; let μ : E := (m : ℝ)⁻¹ • S
  have hmean : ∑ j : Fin m, ‖μ - u j‖ ^ 2 = ∑ j : Fin m, ‖u j‖ ^ 2 - (m : ℝ)⁻¹ * ‖S‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ norm_sub_sq_real μ (u j)]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
    change (m : ℝ) * ‖μ‖ ^ 2 - 2 * ⟪μ, S⟫_ℝ + ∑ j : Fin m, ‖u j‖ ^ 2 = _
    dsimp only [μ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp [hm_ne]; ring
  have hall : ∑ j : Fin m, ∑ j' : Fin m, ‖u j - u j'‖ ^ 2 =
      2 * (m : ℝ) * ∑ j : Fin m, ‖u j‖ ^ 2 - 2 * ‖S‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
      norm_sub_sq_real (u j) (u j')]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, ← sum_inner]
    change (m : ℝ) * ∑ j : Fin m, ‖u j‖ ^ 2 - 2 * ⟪S, S⟫_ℝ + (m : ℝ) * ∑ j' : Fin m, ‖u j'‖ ^ 2 = _
    rw [real_inner_self_eq_norm_sq]; ring
  have htri : ∑ j : Fin m, ∑ j' : Fin m, ‖u j - u j'‖ ^ 2 =
      2 * ∑ j : Fin m, ∑ j' ∈ Finset.univ.filter (· < j), ‖u j - u j'‖ ^ 2 := by
    have hsplit : ∀ j j' : Fin m, ‖u j - u j'‖ ^ 2 =
        (if j' < j then ‖u j - u j'‖ ^ 2 else 0) + (if j < j' then ‖u j' - u j‖ ^ 2 else 0) :=
      fun j j' ↦ by
        rcases lt_trichotomy j' j with h | rfl | h
        · simp only [h, ↓reduceIte, not_lt_of_gt h, add_zero]
        · simp only [lt_irrefl, ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero]
        · simp only [h, ↓reduceIte, not_lt_of_gt h, zero_add, norm_sub_rev]
    have hsum_split : ∑ j : Fin m, ∑ j' : Fin m, ‖u j - u j'‖ ^ 2 =
        (∑ j : Fin m, ∑ j' : Fin m, if j' < j then ‖u j - u j'‖ ^ 2 else 0) +
          (∑ j : Fin m, ∑ j' : Fin m, if j < j' then ‖u j' - u j‖ ^ 2 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ hsplit j j'
    have hswap : (∑ j : Fin m, ∑ j' : Fin m, if j < j' then ‖u j' - u j‖ ^ 2 else 0) =
        ∑ j : Fin m, ∑ j' : Fin m, if j' < j then ‖u j - u j'‖ ^ 2 else 0 := Finset.sum_comm
    rw [hsum_split, hswap, ← two_mul]; simp_rw [← Finset.sum_filter]
  exact ((by rw [hmean, hall]; field_simp [hm_ne] : ∑ j : Fin m, ‖μ - u j‖ ^ 2 =
    (2 * (m : ℝ))⁻¹ * (∑ j : Fin m, ∑ j' : Fin m, ‖u j - u j'‖ ^ 2)).trans (by
    rw [htri]; field_simp [hm_ne]))

/-- Bias–variance decomposition for the squared error of an empirical average. -/
theorem norm_sub_mean_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 0 < m) (y : E) (u : Fin m → E) :
    ‖y - (m : ℝ)⁻¹ • ∑ k : Fin m, u k‖ ^ 2 =
      (m : ℝ)⁻¹ * ∑ j : Fin m, ‖y - u j‖ ^ 2 -
        (m : ℝ)⁻¹ ^ 2 * ∑ j : Fin m, ∑ j' ∈ Finset.univ.filter (· < j), ‖u j - u j'‖ ^ 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  let μ : E := (m : ℝ)⁻¹ • ∑ k : Fin m, u k
  have hsum_diff : ∑ j : Fin m, (μ - u j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [μ]; rw [smul_smul, mul_inv_cancel₀ hm_ne, one_smul, sub_self]
  have hsum_sq : ∑ j : Fin m, ‖y - u j‖ ^ 2 =
      (m : ℝ) * ‖y - μ‖ ^ 2 + ∑ j : Fin m, ‖μ - u j‖ ^ 2 := by
    have hexp : ∑ j : Fin m, ‖y - u j‖ ^ 2 =
        ∑ j : Fin m, (‖y - μ‖ ^ 2 + 2 * ⟪y - μ, μ - u j⟫_ℝ + ‖μ - u j‖ ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← norm_add_sq_real (y - μ) (μ - u j), sub_add_sub_cancel]
    rw [hexp]; simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
    rw [hsum_diff, inner_zero_right, mul_zero, add_zero]
  have hdiv : ‖y - μ‖ ^ 2 =
      (m : ℝ)⁻¹ * ∑ j : Fin m, ‖y - u j‖ ^ 2 - (m : ℝ)⁻¹ * ∑ j : Fin m, ‖μ - u j‖ ^ 2 := by
    field_simp [hm_ne]; linarith
  rw [hdiv, sum_sub_mean_sq_eq_pairwise hm u]; ring

/-- **Lemma 3 (`\label{global_error_decompose}`)**: exact bias–variance decomposition of the
global squared error after round `t + 1`. -/
theorem global_error_decompose {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (hm : 0 < m) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ) (m_seq : ℕ → Fin d₁ → Fin m)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ‖y - gcnOneLayerPred G m X a (gistGlobalIter G X y a η ζ m_seq θ₀ (t + 1))‖ ^ 2 =
      (m : ℝ)⁻¹ * ∑ j : Fin m,
        ‖y - subGcnPred G X a (m_seq t) j (gistLocalIter G X y a η ζ m_seq θ₀ t ζ j)‖ ^ 2 -
        (m : ℝ)⁻¹ ^ 2 * ∑ j : Fin m, ∑ j' ∈ Finset.univ.filter (· < j),
          ‖subGcnPred G X a (m_seq t) j (gistLocalIter G X y a η ζ m_seq θ₀ t ζ j) -
            subGcnPred G X a (m_seq t) j' (gistLocalIter G X y a η ζ m_seq θ₀ t ζ j')‖ ^ 2 := by
  rw [gcnOneLayerPred_gistGlobalIter_succ]; exact norm_sub_mean_sq_eq hm y _

/-- **Lemma 4 (`\label{subnetwork_deviation}`)**: exact identity for the total squared deviation
of the initial round-`t` subnetworks from the global prediction. -/
theorem subnetwork_deviation {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (hm : 0 < m) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ) (m_seq : ℕ → Fin d₁ → Fin m)
    (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∑ j : Fin m,
        ‖gcnOneLayerPred G m X a (gistGlobalIter G X y a η ζ m_seq θ₀ t) -
          subGcnPred G X a (m_seq t) j (gistLocalIter G X y a η ζ m_seq θ₀ t 0 j)‖ ^ 2 =
      (m : ℝ)⁻¹ * ∑ j : Fin m, ∑ j' ∈ Finset.univ.filter (· < j),
        ‖subGcnPred G X a (m_seq t) j (gistLocalIter G X y a η ζ m_seq θ₀ t 0 j) -
          subGcnPred G X a (m_seq t) j' (gistLocalIter G X y a η ζ m_seq θ₀ t 0 j')‖ ^ 2 := by
  have hmean : gcnOneLayerPred G m X a (gistGlobalIter G X y a η ζ m_seq θ₀ t) =
      (m : ℝ)⁻¹ • ∑ k : Fin m,
        subGcnPred G X a (m_seq t) k (gistLocalIter G X y a η ζ m_seq θ₀ t 0 k) := by
    simp_rw [gistLocalIter_zero]
    exact (inv_card_smul_sum_subGcnPred G X a (m_seq t)
      (gistGlobalIter G X y a η ζ m_seq θ₀ t)).symm
  rw [hmean]; exact sum_sub_mean_sq_eq_pairwise hm _
end GlobalDecompose

/-! ### 2. Conditional `M_t`-Variance Bound and Pointwise Deviation Bound -/
section MaskVarianceAndPointwise

private def neuronFeatureVec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (a : Fin d₁ → ℝ)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (r : Fin d₁) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i ↦ (Real.sqrt d₁)⁻¹ *
    ∑ i' : V, aggMatrix G i i' * a r * Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ

private lemma subGcnPred_sub_gcnOneLayerPred_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    subGcnPred G X a m_t j θ - gcnOneLayerPred G m X a θ =
      ∑ r : Fin d₁, (maskEntry m_t j r - (m : ℝ)⁻¹) • neuronFeatureVec G X a θ r := by
  apply WithLp.ofLp_injective 2; rw [WithLp.ofLp_sub, WithLp.ofLp_sum]; ext i
  rw [Pi.sub_apply, Finset.sum_apply]
  change subGcnPred G X a m_t j θ i - gcnOneLayerPred G m X a θ i =
    ∑ r : Fin d₁, (maskEntry m_t j r - (m : ℝ)⁻¹) * neuronFeatureVec G X a θ r i
  rw [subGcnPred_apply, gcnOneLayerPred_apply]
  have h1 :
      (Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r : Fin d₁,
          aggMatrix G i i' * maskEntry m_t j r * a r *
            Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ =
        ∑ r : Fin d₁, maskEntry m_t j r * neuronFeatureVec G X a θ r i := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [neuronFeatureVec]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  have h2 :
      (m : ℝ)⁻¹ * ((Real.sqrt d₁)⁻¹ * ∑ i' : V, ∑ r : Fin d₁,
          aggMatrix G i i' * a r * Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ) =
        ∑ r : Fin d₁, (m : ℝ)⁻¹ * neuronFeatureVec G X a θ r i := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ rfl
  rw [h1, h2, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma norm_sq_neuronFeatureVec_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ : ℕ} (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| ≤ 1) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (r : Fin d₁) :
    ‖neuronFeatureVec G X a θ r‖ ^ 2 ≤ (d₁ : ℝ)⁻¹ * aggSquaredL11 G * ‖θ r‖ ^ 2 := by
  have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ i : V, (neuronFeatureVec G X a θ r i) ^ 2 ≤
      (d₁ : ℝ)⁻¹ * (∑ i' : V, aggMatrix G i i') ^ 2 * ‖θ r‖ ^ 2 := fun i ↦ by
    have habs : |∑ i' : V, aggMatrix G i i' * a r * Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ| ≤
        (∑ i' : V, aggMatrix G i i') * ‖θ r‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i' _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm)
      have hA := aggMatrix_nonneg G i i'
      rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg (Real.relu_nonneg _)]
      have hrelu : Real.relu ⟪transformedFeature G X i', θ r⟫_ℝ ≤ ‖θ r‖ :=
        (Real.relu_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right (hxhat_le i') (norm_nonneg _)).trans_eq (one_mul _)))
      exact mul_le_mul (mul_le_of_le_one_right hA (ha r)) hrelu (Real.relu_nonneg _) hA
    have hvi : |neuronFeatureVec G X a θ r i| ≤
        (Real.sqrt d₁)⁻¹ * ((∑ i' : V, aggMatrix G i i') * ‖θ r‖) := by
      dsimp [neuronFeatureVec]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (Real.sqrt_nonneg _))
    exact ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hvi 2)).trans_eq (by
      rw [mul_pow, inv_pow, Real.sq_sqrt hd1_pos.le, mul_pow]; ring)
  exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [sum_sq_sum_aggMatrix_eq])

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map f) := by rwa [hf.map_eq]
  rw [← integral_map hf.measurable.aemeasurable hg', hf.map_eq]

/-- Exact conditional expectation bound over a single round mask `M_t`:
`E_{M_t}[‖ŷ(t) - ŷ^{(j)}(t, 0)‖²] ≤ ((m - 1) / m²) ‖\bar{A}²‖_{1,1} d₁⁻¹ ‖Θ‖_F²`. -/
theorem integral_singleMask_subGcnPred_sub_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (hm : 0 < m) (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| ≤ 1) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    ∫ m_t : Fin d₁ → Fin m,
        ‖gcnOneLayerPred G m X a θ - subGcnPred G X a m_t j θ‖ ^ 2
        ∂(Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m) ≤
      ((m : ℝ) - 1) / (m : ℝ) ^ 2 * aggSquaredL11 G * ((d₁ : ℝ)⁻¹ * initWeightFrobSq θ) := by
  have : NeZero m := ⟨hm.ne'⟩; have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  let μ := Measure.pi fun _ : Fin d₁ ↦ uniformMaskMeasure m
  let v := neuronFeatureVec G X a θ
  let f : Fin m → ℝ := fun z ↦ (if z = j then (1 : ℝ) else 0) - (m : ℝ)⁻¹
  let c : (Fin d₁ → Fin m) → Fin d₁ → ℝ := fun m_t r ↦ f (m_t r)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hind : (fun z : Fin m ↦ if z = j then (1 : ℝ) else 0) = ({j} : Set (Fin m)).indicator 1 :=
    by ext z; simp [Set.indicator_apply, eq_comm]
  have hf_int_zero : ∫ z : Fin m, f z ∂uniformMaskMeasure m = 0 := by
    have hsplit : f = fun z ↦ (if z = j then (1 : ℝ) else 0) - (m : ℝ)⁻¹ := rfl
    rw [hsplit, integral_sub Integrable.of_finite (integrable_const _), hind,
      integral_indicator_one (measurableSet_singleton j), uniformMaskMeasure_real_singleton hm j,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hf_sq_int : ∫ z : Fin m, (f z) ^ 2 ∂uniformMaskMeasure m = ((m : ℝ) - 1) / (m : ℝ) ^ 2 := by
    have hsq_eq : (fun z : Fin m ↦ (f z) ^ 2) =
        fun z ↦ (1 - 2 * (m : ℝ)⁻¹) * (if z = j then (1 : ℝ) else 0) + (m : ℝ)⁻¹ ^ 2 := by
      funext z; dsimp only [f]; split_ifs <;> ring
    rw [hsq_eq, integral_add (Integrable.of_finite.const_mul _) (integrable_const _),
      integral_const_mul, hind, integral_indicator_one (measurableSet_singleton j),
      uniformMaskMeasure_real_singleton hm j, integral_const, probReal_univ, smul_eq_mul, one_mul]
    field_simp [hm_ne]; ring
  have hcov : ∀ r₁ r₂ : Fin d₁,
      ∫ m_t : Fin d₁ → Fin m, c m_t r₁ * c m_t r₂ ∂μ =
        if r₁ = r₂ then ((m : ℝ) - 1) / (m : ℝ) ^ 2 else 0 := fun r₁ r₂ ↦ by
    by_cases h : r₁ = r₂
    · subst h; simp only [↓reduceIte, ← sq]
      exact (integral_comp_mp (measurePreserving_eval (fun _ : Fin d₁ ↦ uniformMaskMeasure m) r₁)
        (hf_meas.pow_const 2).aestronglyMeasurable).trans hf_sq_int
    · simp only [h, ↓reduceIte]
      have hpair := TauCeti.measurePreserving_eval_pair (fun _ : Fin d₁ ↦ uniformMaskMeasure m) h
      have hg : AEStronglyMeasurable (fun p : Fin m × Fin m ↦ f p.1 * f p.2)
          ((uniformMaskMeasure m).prod (uniformMaskMeasure m)) :=
        ((hf_meas.comp measurable_fst).mul (hf_meas.comp measurable_snd)).aestronglyMeasurable
      exact (integral_comp_mp (g := fun p : Fin m × Fin m ↦ f p.1 * f p.2) hpair hg).trans
        (by rw [integral_prod_mul (f := f) (g := f), hf_int_zero, mul_zero])
  have hexpand : ∀ m_t : Fin d₁ → Fin m,
      ‖gcnOneLayerPred G m X a θ - subGcnPred G X a m_t j θ‖ ^ 2 =
        ∑ r₁ : Fin d₁, ∑ r₂ : Fin d₁, (c m_t r₁ * c m_t r₂) * ⟪v r₁, v r₂⟫_ℝ := fun m_t ↦ by
    rw [norm_sub_rev, subGcnPred_sub_gcnOneLayerPred_eq]
    have hc_eq : ∀ r : Fin d₁, maskEntry m_t j r - (m : ℝ)⁻¹ = c m_t r :=
      fun r ↦ by rw [maskEntry_def]
    simp_rw [hc_eq, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hint_eq :
      ∫ m_t : Fin d₁ → Fin m, ‖gcnOneLayerPred G m X a θ - subGcnPred G X a m_t j θ‖ ^ 2 ∂μ =
        ((m : ℝ) - 1) / (m : ℝ) ^ 2 * ∑ r : Fin d₁, ‖v r‖ ^ 2 := by
    simp_rw [hexpand]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    have hswap : ∑ r₁ : Fin d₁, ∫ m_t : Fin d₁ → Fin m,
          (∑ r₂ : Fin d₁, (c m_t r₁ * c m_t r₂) * ⟪v r₁, v r₂⟫_ℝ) ∂μ =
        ∑ r₁ : Fin d₁, ∑ r₂ : Fin d₁,
          (∫ m_t : Fin d₁ → Fin m, c m_t r₁ * c m_t r₂ ∂μ) * ⟪v r₁, v r₂⟫_ℝ :=
      Finset.sum_congr rfl fun r₁ _ ↦ by
        rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        exact Finset.sum_congr rfl fun r₂ _ ↦ integral_mul_const _ _
    rw [hswap]; simp only [hcov, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, real_inner_self_eq_norm_sq,
      ← Finset.mul_sum]
  have hvar_nn : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) ^ 2 :=
    div_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hm)) (sq_nonneg _)
  have hsum_v_le : ∑ r : Fin d₁, ‖v r‖ ^ 2 ≤ aggSquaredL11 G * ((d₁ : ℝ)⁻¹ * initWeightFrobSq θ) :=
    (Finset.sum_le_sum fun r _ ↦ norm_sq_neuronFeatureVec_le G hd₁ X hxhat_le ha θ r).trans_eq
      (by rw [initWeightFrobSq_def, ← Finset.mul_sum]; ring)
  rw [hint_eq]; exact (mul_le_mul_of_nonneg_left hsum_v_le hvar_nn).trans_eq (by ring)

/-- Deterministic pointwise squared deviation bound between global and subnetwork predictions. -/
theorem norm_sq_gcnOneLayerPred_sub_subGcnPred_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (hm : 0 < m) (hd₁ : 0 < d₁)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1)
    {a : Fin d₁ → ℝ} (ha : ∀ r, |a r| ≤ 1) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ‖gcnOneLayerPred G m X a θ - subGcnPred G X a m_t j θ‖ ^ 2 ≤
      aggSquaredL11 G * initWeightFrobSq θ := by
  have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hinv_le : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hm)
  have hinv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  let v := neuronFeatureVec G X a θ
  have hnorm_le : ‖gcnOneLayerPred G m X a θ - subGcnPred G X a m_t j θ‖ ≤ ∑ r : Fin d₁, ‖v r‖ := by
    rw [norm_sub_rev, subGcnPred_sub_gcnOneLayerPred_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hcoeff : |maskEntry m_t j r - (m : ℝ)⁻¹| ≤ 1 := by
      have hm0 := maskEntry_nonneg m_t j r; have hm1 := maskEntry_le_one m_t j r
      rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)).trans_eq (one_mul _)
  have hcs : (∑ r : Fin d₁, ‖v r‖) ^ 2 ≤ (d₁ : ℝ) * ∑ r : Fin d₁, ‖v r‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d₁))
      (fun _ ↦ (1 : ℝ)) (fun r ↦ ‖v r‖)
  have hsum_v : ∑ r : Fin d₁, ‖v r‖ ^ 2 ≤ (d₁ : ℝ)⁻¹ * aggSquaredL11 G * initWeightFrobSq θ :=
    (Finset.sum_le_sum fun r _ ↦ norm_sq_neuronFeatureVec_le G hd₁ X hxhat_le ha θ r).trans_eq
      (by rw [initWeightFrobSq_def, ← Finset.mul_sum])
  exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs).trans
    ((mul_le_mul_of_nonneg_left hsum_v hd1_pos.le).trans_eq (by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd1_pos.ne', one_mul]))

end MaskVarianceAndPointwise

/-! ### 3. `ζ`-Step NTK Duhamel Telescope and Global Step Contraction -/

section DuhamelAndGlobalStep

private lemma toEuclideanLin_mul {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Matrix V V ℝ) (v : EuclideanSpace ℝ V) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2
  change (A * B) *ᵥ v.ofLp = A *ᵥ (B *ᵥ v.ofLp); rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one {V : Type*} [Fintype V] [DecidableEq V]
    (v : EuclideanSpace ℝ V) : (1 : Matrix V V ℝ).toEuclideanLin v = v := by
  apply WithLp.ofLp_injective 2
  change (1 : Matrix V V ℝ) *ᵥ v.ofLp = v.ofLp; rw [Matrix.one_mulVec]

/-- Iterated operator-norm contraction bound for `(duhamelMatrix G m X η) ^ k`. -/
theorem norm_duhamelMatrix_pow_mulVec_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G))
    (k : ℕ) (v : EuclideanSpace ℝ V) :
    ‖((duhamelMatrix G m X η) ^ k).toEuclideanLin v‖ ≤
      (1 - η * (isHermitian_gistKInf G m X).minEigenvalue) ^ k * ‖v‖ := by
  obtain ⟨_, hD_norm, hD_mul⟩ := norm_duhamelMatrix_mulVec_le G hm X hxhat_ne hxhat_le hη0 hη
  have h1_nn : 0 ≤ 1 - η * (isHermitian_gistKInf G m X).minEigenvalue :=
    (norm_nonneg (duhamelMatrix G m X η)).trans hD_norm
  induction k with
  | zero => rw [pow_zero, pow_zero, one_mul, toEuclideanLin_one]
  | succ k ih =>
    rw [pow_succ', toEuclideanLin_mul, pow_succ']
    exact (hD_mul _).trans ((mul_le_mul_of_nonneg_left ih h1_nn).trans_eq (by ring))

/-- Algebraic inequality `1 - x ≤ (√(1 - x / 2)) ^ 3` on `[0, 1]`. -/
theorem one_sub_le_sqrt_one_sub_half_cube {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x ≤ (Real.sqrt (1 - x / 2)) ^ 3 := by
  have hx_half : 0 ≤ 1 - x / 2 := by linarith
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hx_half]
  have hpoly : 0 ≤ 4 - 2 * x - x ^ 2 := by nlinarith
  linarith [mul_nonneg (div_nonneg hx0 (by norm_num : (0 : ℝ) ≤ 8)) hpoly,
    (by ring : (1 - x / 2) ^ 3 - (1 - x) ^ 2 = x / 8 * (4 - 2 * x - x ^ 2))]

private lemma s0_nonneg_of_kernelGoodEvent {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d d₁ m T : ℕ} (hm : 0 < m)
    {X : V → EuclideanSpace ℝ (Fin d)} {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    {m_seq : Fin T → Fin d₁ → Fin m} (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq)
    (t : Fin T) : 0 ≤ s₀ := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  exact (abs_nonneg _).trans
    (((kernelGoodEvent_iff G X s₀ rTraj θ₀ m_seq).mp hgood).1 t ⟨0, hm⟩ u₀ u₀)

private lemma rTraj_nonneg_of_good {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁)
    {X : V → EuclideanSpace ℝ (Fin d)} {s₀ rTraj : ℝ} {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)}
    {m_seq : Fin T → Fin d₁ → Fin m} (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq)
    (t : Fin T) (j : Fin m) : 0 ≤ rTraj := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have h3 := ((kernelGoodEvent_iff G X s₀ rTraj θ₀ m_seq).mp hgood).2.2 t j u₀
  have hsum_nn : 0 ≤ ∑ r : Fin d₁, maskEntry (m_seq t) j r *
      (if |⟪transformedFeature G X u₀, θ₀ r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u₀‖
      then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (maskEntry_nonneg _ _ _) (by split_ifs <;> norm_num)
  by_contra hlt; push Not at hlt
  linarith [hsum_nn.trans h3, (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 3 / 2)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hd₁) hlt)
      (Nat.cast_pos.mpr j.pos)))]

private lemma eta_mul_minEigenvalue_le_quarter {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d m : ℕ} (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) {η : ℝ}
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G)) :
    η * (isHermitian_gistKInf G m X).minEigenvalue ≤ 1 / 4 := by
  have hlam0_nn : 0 ≤ (isHermitian_gistKInf G m X).minEigenvalue :=
    (isHermitian_gistKInf G m X).posSemidef_iff_minEigenvalue_nonneg.mp (posSemidef_gistKInf G m X)
  have hlam0_le : (isHermitian_gistKInf G m X).minEigenvalue ≤ 2 :=
    (minEigenvalue_gistKInf_le_two_div_m G hm X hxhat_ne hxhat_le).trans
      (div_le_self (by norm_num) (Nat.one_le_cast.mpr hm))
  have hn_ge : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  have hagg_ge : (1 : ℝ) ≤ aggSquaredL11 G := hn_ge.trans (aggSquaredL11_ge_card G)
  have hη_le : η ≤ 1 / 8 := hη.trans ((div_le_div₀ (by norm_num) hlam0_le (by norm_num)
    (by nlinarith : (16 : ℝ) ≤ 16 * (Fintype.card V : ℝ) * aggSquaredL11 G)).trans_eq
    (by norm_num))
  nlinarith

private lemma gistLocalTrajectory_zero_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m)
    (θ_init : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ∀ k : ℕ, gistLocalTrajectory G X y a 0 m_t j θ_init k = θ_init
  | 0 => gistLocalTrajectory_zero G X y a 0 m_t j θ_init
  | k + 1 => by
      rw [gistLocalTrajectory_succ]; simp [gistLocalTrajectory_zero_step G X y a m_t j θ_init k]

/-- `ζ`-step NTK Duhamel linearization residual bound along a local trajectory. -/
theorem norm_duhamel_zeta_residual_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁) (hm : 0 < m)
    (X : V → EuclideanSpace ℝ (Fin d)) (hagg : AggMatrixNonzeroMinEig G)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (y : EuclideanSpace ℝ V) {a : Fin d₁ → ℝ}
    (ha : ∀ r, |a r| = 1) {η : ℝ} (hη0 : 0 ≤ η) {s₀ rTraj : ℝ}
    {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T) (j : Fin m)
    (θ_init : Fin d₁ → EuclideanSpace ℝ (Fin d)) {ζ : ℕ} (hζ : 0 < ζ)
    (hpert : 4 * (Fintype.card V : ℝ) * s₀ + 12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) ≤
      (isHermitian_gistKInf G m X).minEigenvalue / 2)
    (hrTraj_le : rTraj ≤
      (isHermitian_gistKInf G m X).minEigenvalue / (96 * (Fintype.card V : ℝ)))
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G))
    (hbudget : ∀ r : Fin d₁, ‖θ_init r - θ₀ r‖ +
      2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
        ‖y - subGcnPred G X a (m_seq t) j θ_init‖ ≤ rTraj) :
    ‖(y - subGcnPred G X a (m_seq t) j
        (gistLocalTrajectory G X y a η (m_seq t) j θ_init ζ)) -
      ((duhamelMatrix G m X η) ^ ζ).toEuclideanLin
        (y - subGcnPred G X a (m_seq t) j θ_init)‖ ≤
      (3 * (4 * (Fintype.card V : ℝ) * s₀ + 24 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)) /
          (isHermitian_gistKInf G m X).minEigenvalue) *
        (Real.sqrt (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2)) ^ ζ *
        (1 - (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ ζ) *
        ‖y - subGcnPred G X a (m_seq t) j θ_init‖ := by
  by_cases hη_zero : η = 0
  · rw [hη_zero, gistLocalTrajectory_zero_step, duhamelMatrix_def, zero_smul, sub_zero, one_pow,
      toEuclideanLin_one, sub_self, norm_zero]; simp
  · let lam0 := (isHermitian_gistKInf G m X).minEigenvalue
    let δ_G := 4 * (Fintype.card V : ℝ) * s₀ + 24 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)
    let q := Real.sqrt (1 - η * lam0 / 2); let ρ := q ^ ζ; let D := duhamelMatrix G m X η
    let θ := gistLocalTrajectory G X y a η (m_seq t) j θ_init
    let e : ℕ → EuclideanSpace ℝ V := fun k ↦ y - subGcnPred G X a (m_seq t) j (θ k)
    have he0 : e 0 = y - subGcnPred G X a (m_seq t) j θ_init := by
      dsimp [e, θ]; rw [gistLocalTrajectory_zero]
    have hlam0_pos : 0 < lam0 := minEigenvalue_gistKInf_pos G hm X hagg hnp hxhat_ne
    have hs0_nn := s0_nonneg_of_kernelGoodEvent hm hgood t
    have hrTraj_nn := rTraj_nonneg_of_good hd₁ hgood t j
    have hδ_nn : 0 ≤ δ_G := by positivity
    have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη_zero)
    have hηlam_pos : 0 < η * lam0 := mul_pos hη_pos hlam0_pos
    have hηlam_le := eta_mul_minEigenvalue_le_quarter G hm X hxhat_ne hxhat_le hη
    have hq_sq : q ^ 2 = 1 - η * lam0 / 2 := Real.sq_sqrt (by linarith)
    have hq_pos : 0 < q := Real.sqrt_pos.mpr (by linarith)
    have h1_nn : 0 ≤ 1 - η * lam0 := by linarith
    have hconv := gistLocalTrajectory_converge G hd₁ hm X hagg hnp hxhat_ne hxhat_le y ha hη0
      hgood t j θ_init ζ hpert hrTraj_le hη hbudget
    have he_le : ∀ i ≤ ζ, ‖e i‖ ≤ q ^ i * ‖e 0‖ := fun i hi ↦ by
      have hloss : ‖e i‖ ^ 2 ≤ (1 - η * lam0 / 2) ^ i * ‖e 0‖ ^ 2 := by
        simpa only [gistLoss_def, he0] using (hconv i hi).2.2.1
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        (hloss.trans_eq (by rw [← hq_sq, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 i]))
    obtain ⟨_, _, hD_mul⟩ := norm_duhamelMatrix_mulVec_le G hm X hxhat_ne hxhat_le hη0 hη
    have hind : ∀ k ≤ ζ, ‖e k - (D ^ k).toEuclideanLin (e 0)‖ ≤
        (∑ i ∈ Finset.range k, (1 - η * lam0) ^ (k - 1 - i) * η * δ_G * q ^ i) * ‖e 0‖ := by
      intro k hk; induction k with
      | zero => simp [pow_zero]
      | succ k ih =>
        have hstep := (norm_duhamel_step_residual_le G hd₁ hm X hagg hnp hxhat_ne hxhat_le y ha
          hη0 hgood t j θ_init ζ hpert hrTraj_le hη hbudget hk).trans
          (mul_le_mul_of_nonneg_left (he_le k (Nat.le_of_succ_le hk)) (by positivity))
        have hdecomp : e (k + 1) - (D ^ (k + 1)).toEuclideanLin (e 0) =
            (e (k + 1) - D.toEuclideanLin (e k)) +
              D.toEuclideanLin (e k - (D ^ k).toEuclideanLin (e 0)) := by
          rw [pow_succ', toEuclideanLin_mul, map_sub D.toEuclideanLin (e k)]; abel
        have hsum_eq : ∑ i ∈ Finset.range (k + 1),
              (1 - η * lam0) ^ (k + 1 - 1 - i) * η * δ_G * q ^ i =
            η * δ_G * q ^ k + (1 - η * lam0) *
              ∑ i ∈ Finset.range k, (1 - η * lam0) ^ (k - 1 - i) * η * δ_G * q ^ i := by
          rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, add_comm]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          rw [show k - i = (k - 1 - i) + 1 by omega, pow_succ']; ring
        rw [hsum_eq, hdecomp]
        exact (norm_add_le _ _).trans ((add_le_add hstep
          ((hD_mul _).trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) h1_nn))).trans_eq
          (by ring))
    have hcube : 1 - η * lam0 ≤ q ^ 3 :=
      one_sub_le_sqrt_one_sub_half_cube hηlam_pos.le (by linarith)
    have hsum_bound : ∑ i ∈ Finset.range ζ, (1 - η * lam0) ^ (ζ - 1 - i) * η * δ_G * q ^ i ≤
        η * δ_G * q ^ (ζ - 1) * ∑ i ∈ Finset.range ζ, (q ^ 2) ^ (ζ - 1 - i) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiζ : i < ζ := Finset.mem_range.mp hi
      have hterm : (1 - η * lam0) ^ (ζ - 1 - i) * η * δ_G * q ^ i ≤
          (q ^ 3) ^ (ζ - 1 - i) * (η * δ_G * q ^ i) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ h1_nn hcube (ζ - 1 - i)) (by positivity)
      have hexp : 3 * (ζ - 1 - i) + i = (ζ - 1) + 2 * (ζ - 1 - i) := by omega
      refine hterm.trans_eq ?_
      rw [← pow_mul, show q ^ (3 * (ζ - 1 - i)) * (η * δ_G * q ^ i) =
        η * δ_G * (q ^ (3 * (ζ - 1 - i)) * q ^ i) by ring, ← pow_add, hexp, pow_add, pow_mul]
      ring
    have hgeom : ∑ i ∈ Finset.range ζ, (q ^ 2) ^ (ζ - 1 - i) =
        (1 - (1 - η * lam0 / 2) ^ ζ) / (η * lam0 / 2) := by
      rw [Finset.sum_range_reflect (fun s ↦ (q ^ 2) ^ s) ζ]
      have hgs := geom_sum_mul (q ^ 2) ζ; rw [hq_sq] at hgs
      simp_rw [hq_sq]; exact (eq_div_iff (by linarith)).mpr (by linarith)
    have h2_div_q : 2 / q ≤ 3 := by
      have hq_ge := le_of_pow_le_pow_left₀ two_ne_zero hq_pos.le (by rw [hq_sq]; linarith :
        (2 / 3 : ℝ) ^ 2 ≤ q ^ 2)
      rw [div_le_iff₀ hq_pos]; linarith
    have hq_zeta : q * q ^ (ζ - 1) = ρ := by
      dsimp only [ρ]; rw [← pow_succ', Nat.sub_add_cancel hζ]
    have hcoef_le : ∑ i ∈ Finset.range ζ, (1 - η * lam0) ^ (ζ - 1 - i) * η * δ_G * q ^ i ≤
        (3 * δ_G / lam0) * ρ * (1 - (1 - η * lam0 / 2) ^ ζ) := by
      have h1mp_nn : 0 ≤ 1 - (1 - η * lam0 / 2) ^ ζ :=
        sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
      have hsum_eq : η * δ_G * q ^ (ζ - 1) * ∑ i ∈ Finset.range ζ, (q ^ 2) ^ (ζ - 1 - i) =
          (2 / q) * (δ_G / lam0 * ρ * (1 - (1 - η * lam0 / 2) ^ ζ)) := by
        rw [hgeom, ← hq_zeta]; field_simp [hη_pos.ne', hlam0_pos.ne', hq_pos.ne']
      exact (hsum_bound.trans_eq hsum_eq).trans
        ((mul_le_mul_of_nonneg_right h2_div_q (by positivity)).trans_eq (by ring))
    simpa only [he0] using
      (hind ζ le_rfl).trans (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _))

/-- Pure real algebraic contraction inequality used to combine the principal NTK decay and the
Duhamel remainder with the subnetwork variance. -/
theorem norm_sq_add_mul_contraction_le {γ ρ c x y : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4) (_hx : 0 ≤ x) (_hy : 0 ≤ y) :
    (ρ * ((ρ ^ 2 + c * (1 - ρ ^ 2)) * x + c * (1 - ρ ^ 2) * y)) ^ 2 ≤
      (γ + (1 - γ) * ρ ^ 2) * x ^ 2 + (3 / (1 - γ)) * c ^ 2 * (1 - ρ ^ 2) * y ^ 2 := by
  let w : ℝ := 1 - ρ ^ 2; let s : ℝ := 1 - γ
  have hs0 : 0 < s := sub_pos.mpr hγ1; have hs1 : s < 1 := by dsimp [s]; linarith
  have hw_nn : 0 ≤ w := sub_nonneg.mpr (pow_le_one₀ hρ0 hρ1)
  have hw_le : w ≤ 1 := by dsimp [w]; nlinarith
  by_cases hw0 : w = 0
  · have hρ_eq : ρ = 1 := by nlinarith
    rw [hρ_eq]; norm_num
  · have hw_pos : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
    let ε : ℝ := s * w / 2; have hε_pos : 0 < ε := by positivity
    let A : ℝ := ρ * (ρ ^ 2 + c * w) * x; let B : ℝ := ρ * c * w * y
    have hsplit : (A + B) ^ 2 ≤ (1 + ε) * A ^ 2 + (1 + ε⁻¹) * B ^ 2 := by
      have hsq : 0 ≤ (ε * A - B) ^ 2 := sq_nonneg _
      nlinarith [(by field_simp [hε_pos.ne']; ring :
        ε * ((1 + ε) * A ^ 2 + (1 + ε⁻¹) * B ^ 2 - (A + B) ^ 2) = (ε * A - B) ^ 2)]
    have hx_coef : (1 + ε) * (ρ ^ 2 * (ρ ^ 2 + c * w) ^ 2) ≤ 1 - s * w := by
      have hbase_le : ρ ^ 2 + c * w ≤ 1 - (3 / 4 : ℝ) * w := by
        have := mul_le_mul_of_nonneg_right hc1 hw_nn; dsimp [w] at *; linarith
      have hsq_le : (ρ ^ 2 + c * w) ^ 2 ≤ 1 - 3 * w / 4 :=
        (pow_le_pow_left₀ (by positivity) hbase_le 2).trans (by nlinarith)
      have hprod_le : (1 + ε) * (ρ ^ 2 * (ρ ^ 2 + c * w) ^ 2) ≤
          (1 + s * w / 2) * (1 - w) * (1 - 3 * w / 4) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg ρ))
          (by positivity)).trans_eq (by dsimp [w, ε]; ring)
      have hrem : 0 ≤ w * ((1 - w) * (7 / 4 - 3 * s / 2) + w * γ + (3 * s / 8) * w * (1 - w)) :=
        mul_nonneg hw_nn (add_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg hw_nn hγ0.le)) (mul_nonneg (mul_nonneg (by positivity) hw_nn) (by linarith)))
      linarith [(by dsimp [s]; ring : (1 - s * w) - (1 + s * w / 2) * (1 - w) * (1 - 3 * w / 4) =
        w * ((1 - w) * (7 / 4 - 3 * s / 2) + w * γ + (3 * s / 8) * w * (1 - w)))]
    have hy_coef : (1 + ε⁻¹) * (ρ ^ 2 * c ^ 2 * w ^ 2) ≤ (3 / s) * c ^ 2 * w := by
      have hw_inv : (1 + ε⁻¹) * w ≤ 3 / s := by
        have hsimp : (1 + ε⁻¹) * w = w + 2 / s := by dsimp [ε]; field_simp [hs0.ne', hw_pos.ne']
        linarith [add_le_add (hw_le.trans (one_le_one_div hs0 hs1.le)) (le_refl (2 / s)),
          (by ring : 1 / s + 2 / s = 3 / s)]
      exact (by ring : (1 + ε⁻¹) * (ρ ^ 2 * c ^ 2 * w ^ 2) =
        ρ ^ 2 * (c ^ 2 * w * ((1 + ε⁻¹) * w))).trans_le
        ((mul_le_mul (pow_le_one₀ hρ0 hρ1) (mul_le_mul_of_nonneg_left hw_inv (by positivity))
          (by positivity) zero_le_one).trans_eq (by ring))
    have hmain : (A + B) ^ 2 ≤ (1 - s * w) * x ^ 2 + (3 / s) * c ^ 2 * w * y ^ 2 :=
      hsplit.trans ((add_le_add (mul_le_mul_of_nonneg_right hx_coef (sq_nonneg x))
        (mul_le_mul_of_nonneg_right hy_coef (sq_nonneg y))).trans_eq' (by dsimp [A, B]; ring))
    exact (by dsimp [A, B, w]; ring :
      ρ * ((ρ ^ 2 + c * (1 - ρ ^ 2)) * x + c * (1 - ρ ^ 2) * y) = A + B) ▸
      hmain.trans_eq (by dsimp [s, w]; ring)

/-- Global one-round squared regression error contraction and trajectory-radius bound at step
`t : Fin T` along `extendMaskSeq hT m_seq`. -/
theorem norm_sq_gcnOneLayerPred_succ_sub_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd₁ : 0 < d₁) (hm : 0 < m)
    (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d)) (hagg : AggMatrixNonzeroMinEig G)
    (hnp : TransformedNonParallel G X) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (y : EuclideanSpace ℝ V) {a : Fin d₁ → ℝ}
    (ha : ∀ r, |a r| = 1) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {s₀ rTraj : ℝ}
    {θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)} {m_seq : Fin T → Fin d₁ → Fin m}
    (hgood : KernelGoodEvent G X s₀ rTraj θ₀ m_seq) (t : Fin T) {ζ : ℕ} (hζ : 0 < ζ)
    (hpert : 4 * (Fintype.card V : ℝ) * s₀ + 12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) ≤
      (isHermitian_gistKInf G m X).minEigenvalue / 2)
    (hrTraj_le : rTraj ≤
      (isHermitian_gistKInf G m X).minEigenvalue / (96 * (Fintype.card V : ℝ)))
    (hc_le : 3 * (4 * (Fintype.card V : ℝ) * s₀ + 24 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)) /
      (isHermitian_gistKInf G m X).minEigenvalue ≤ 1 / 4)
    (hbudget : ∀ j : Fin m, ∀ r : Fin d₁,
      ‖gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ t.val r - θ₀ r‖ +
        2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
          ‖y - subGcnPred G X a (m_seq t) j
            (gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ t.val)‖ ≤ rTraj) :
    ‖y - gcnOneLayerPred G m X a
        (gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ (t.val + 1))‖ ^ 2 ≤
      (γ + (1 - γ) * (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ ζ) *
        ‖y - gcnOneLayerPred G m X a
          (gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ t.val)‖ ^ 2 +
        (3 / (1 - γ)) *
          (3 * (4 * (Fintype.card V : ℝ) * s₀ + 24 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)) /
            (isHermitian_gistKInf G m X).minEigenvalue) ^ 2 *
          (1 - (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ ζ) *
          ((m : ℝ)⁻¹ * ∑ j : Fin m,
            ‖gcnOneLayerPred G m X a
                (gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ t.val) -
              subGcnPred G X a (m_seq t) j
                (gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ t.val)‖ ^ 2) ∧
      (∀ r : Fin d₁,
        ‖gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ (t.val + 1) r - θ₀ r‖ ≤
          ‖gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ t.val r - θ₀ r‖ +
            2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
              ‖y - subGcnPred G X a (m_seq t) (m_seq t r)
                (gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ t.val)‖) ∧
      (∀ r : Fin d₁,
        ‖gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ (t.val + 1) r - θ₀ r‖ ≤ rTraj) := by
  let m_ext := extendMaskSeq hT m_seq
  let θ_t := gistGlobalIter G X y a η ζ m_ext θ₀ t.val
  let θ_next := gistGlobalIter G X y a η ζ m_ext θ₀ (t.val + 1)
  let lam0 := (isHermitian_gistKInf G m X).minEigenvalue
  let c := 3 * (4 * (Fintype.card V : ℝ) * s₀ + 24 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)) / lam0
  let q := Real.sqrt (1 - η * lam0 / 2); let ρ := q ^ ζ; let D := duhamelMatrix G m X η
  let e_t := y - gcnOneLayerPred G m X a θ_t; let e_next := y - gcnOneLayerPred G m X a θ_next
  let e_loc : Fin m → EuclideanSpace ℝ V := fun j ↦
    y - subGcnPred G X a (m_seq t) j (gistLocalTrajectory G X y a η (m_seq t) j θ_t ζ)
  let e_init : Fin m → EuclideanSpace ℝ V := fun j ↦ y - subGcnPred G X a (m_seq t) j θ_t
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hlam0_pos : 0 < lam0 := minEigenvalue_gistKInf_pos G hm X hagg hnp hxhat_ne
  have hs0_nn := s0_nonneg_of_kernelGoodEvent hm hgood t
  have hrTraj_nn := rTraj_nonneg_of_good hd₁ hgood t ⟨0, hm⟩
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hq_sq : q ^ 2 = 1 - η * lam0 / 2 :=
    Real.sq_sqrt (one_sub_step_eig_nonneg G hm X hxhat_ne hxhat_le hη0 hη)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := Real.sqrt_le_one.mpr (one_sub_step_eig_le_one G m X hη0)
  have hρ0 : 0 ≤ ρ := pow_nonneg hq0 ζ; have hρ1 : ρ ≤ 1 := pow_le_one₀ hq0 hq1
  have hρ_sq : ρ ^ 2 = (1 - η * lam0 / 2) ^ ζ := by
    dsimp [ρ]; rw [← pow_mul, mul_comm ζ 2, pow_mul, hq_sq]
  have hρ_nn : 0 ≤ c * ρ * (1 - ρ ^ 2) :=
    mul_nonneg (mul_nonneg hc0 hρ0) (sub_nonneg.mpr (pow_le_one₀ hρ0 hρ1))
  have hηlam_le1 : η * lam0 ≤ 1 :=
    (eta_mul_minEigenvalue_le_quarter G hm X hxhat_ne hxhat_le hη).trans (by norm_num)
  have hm_ext_t : m_ext t.val = m_seq t := extendMaskSeq_val hT m_seq t
  have he_init_avg : (m : ℝ)⁻¹ • ∑ j : Fin m, e_init j = e_t := by
    dsimp [e_init, e_t]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hm_ne, one_smul,
      inv_card_smul_sum_subGcnPred]
  have he_next_avg : e_next = (m : ℝ)⁻¹ • ∑ j : Fin m, e_loc j := by
    dsimp [e_next, e_loc]
    rw [show gcnOneLayerPred G m X a θ_next = _ from
      gcnOneLayerPred_gistGlobalIter_succ G X y a η ζ m_ext θ₀ t.val]
    simp_rw [gistLocalIter_def, hm_ext_t, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      inv_mul_cancel₀ hm_ne, one_smul]; rfl
  have he_decomp : e_next = (D ^ ζ).toEuclideanLin e_t +
      (m : ℝ)⁻¹ • ∑ j : Fin m, (e_loc j - (D ^ ζ).toEuclideanLin (e_init j)) := by
    rw [he_next_avg, ← he_init_avg, map_smul, map_sum, ← smul_add, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by abel)
  have hterm1 : ‖(D ^ ζ).toEuclideanLin e_t‖ ≤ ρ ^ 3 * ‖e_t‖ :=
    (norm_duhamelMatrix_pow_mulVec_le G hm X hxhat_ne hxhat_le hη0 hη ζ e_t).trans
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith)
        (one_sub_le_sqrt_one_sub_half_cube (mul_nonneg hη0 hlam0_pos.le) hηlam_le1) ζ).trans_eq
        (by dsimp [ρ]; rw [← pow_mul, mul_comm 3 ζ, pow_mul])) (norm_nonneg _))
  let dev : Fin m → ℝ := fun j ↦ ‖gcnOneLayerPred G m X a θ_t - subGcnPred G X a (m_seq t) j θ_t‖
  let y_rms : ℝ := Real.sqrt ((m : ℝ)⁻¹ * ∑ j : Fin m, dev j ^ 2)
  have hvar_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, dev j ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hdev_cs : (m : ℝ)⁻¹ * ∑ j : Fin m, dev j ≤ y_rms := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (fun _ ↦ (1 : ℝ)) dev
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, one_mul] at hcs
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt hvar_nn, mul_pow]; exact (mul_le_mul_of_nonneg_left hcs
        (sq_nonneg _)).trans_eq (by field_simp [hm_ne]))
  have hterm2 : ‖(m : ℝ)⁻¹ • ∑ j : Fin m, (e_loc j - (D ^ ζ).toEuclideanLin (e_init j))‖ ≤
      c * ρ * (1 - ρ ^ 2) * (‖e_t‖ + y_rms) := by
    have hrem_j : ∀ j : Fin m, ‖e_loc j - (D ^ ζ).toEuclideanLin (e_init j)‖ ≤
        c * ρ * (1 - ρ ^ 2) * (‖e_t‖ + dev j) := fun j ↦ by
      have hres := norm_duhamel_zeta_residual_le G hd₁ hm X hagg hnp hxhat_ne hxhat_le y ha hη0
        hgood t j θ_t hζ hpert hrTraj_le hη (hbudget j)
      have htri : ‖e_init j‖ ≤ ‖e_t‖ + dev j :=
        (show e_init j = e_t + (gcnOneLayerPred G m X a θ_t -
          subGcnPred G X a (m_seq t) j θ_t) by dsimp [e_init, e_t]; abel) ▸ norm_add_le _ _
      rw [← hρ_sq] at hres; exact hres.trans (mul_le_mul_of_nonneg_left htri hρ_nn)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hrem_j j)) (inv_nonneg.mpr hm_pos.le)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact (by field_simp [hm_ne] : _ = c * ρ * (1 - ρ ^ 2) * (‖e_t‖ + (m : ℝ)⁻¹ *
      ∑ j : Fin m, dev j)).trans_le (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdev_cs) hρ_nn)
  have hnorm_next : ‖e_next‖ ≤
      ρ * ((ρ ^ 2 + c * (1 - ρ ^ 2)) * ‖e_t‖ + c * (1 - ρ ^ 2) * y_rms) :=
    ((he_decomp ▸ norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm_next 2).trans
    (norm_sq_add_mul_contraction_le hγ0 hγ1 hρ0 hρ1 hc0 hc_le (norm_nonneg _)
      (Real.sqrt_nonneg _))
  rw [hρ_sq, Real.sq_sqrt hvar_nn] at hsq
  have hdisp : ∀ r : Fin d₁,
      ‖θ_next r - θ₀ r‖ ≤ ‖θ_t r - θ₀ r‖ +
        2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
          ‖y - subGcnPred G X a (m_seq t) (m_seq t r) θ_t‖ := fun r ↦ by
    have hconv_r := (gistLocalTrajectory_converge G hd₁ hm X hagg hnp hxhat_ne hxhat_le y ha hη0
      hgood t (m_seq t r) θ_t ζ hpert hrTraj_le hη (hbudget (m_seq t r)) ζ le_rfl).1 r
    rw [← show θ_next r = gistLocalTrajectory G X y a η (m_seq t) (m_seq t r) θ_t ζ r by
      dsimp [θ_next, θ_t]; rw [gistGlobalIter_succ_eq_local, gistLocalIter_def, hm_ext_t]]
      at hconv_r
    linarith [norm_sub_le_norm_sub_add_norm_sub (θ_next r) (θ_t r) (θ₀ r)]
  exact ⟨hsq, hdisp, fun r ↦ (hdisp r).trans (hbudget (m_seq t r) r)⟩
end DuhamelAndGlobalStep
end Papers.arxiv_2102_10424
end
