module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.ChannelMoments.VectorMoments
public import Papers.arxiv_2103_08871.SystemModel.AqnmSignal

/-!
# MRT Trace Cancellation and AQNM Quantization Noise Moments

This module formalizes the deterministic MRT trace-cancellation identity for
$\mathbf{W} = \mathbf{F} / \sqrt{T_r}$ (Eq. (10)) and the integrability and exact expectation
of the AQNM quantization noise term
$I_k^{\mathrm{DAC}} = \mathbb{E}[T_r \mathbf{f}_k^H \mathbf{R}_{\mathbf{n}_q \mathbf{n}_q}
\mathbf{f}_k]$ under independent standard proper complex Gaussian small-scale scattering
(`arXiv:2103.08871v2`, Section III, Eqs. (10), (17), and (20)). All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_08871.mrt_aqnmQuantCov_quadraticForm` — deterministic trace-cancellation
  identity for MRT precoding $\mathbf{W} = \mathbf{F} / \sqrt{T_r}$.
* `Papers.arxiv_2103_08871.integrable_aqnmQuantNoise_term` and
  `Papers.arxiv_2103_08871.expectation_aqnmQuantNoise_term` — integrability and exact AQNM
  quantization noise expectation $I_k^{\mathrm{DAC}}$ (Eqs. (17) and (20)).

## Formalization notes

* In Eq. (17) (``) and Eq. (20) (``,
  `IRS-DAC.tex:393–411, 455–457`) of `arXiv:2103.08871v2`, Eq. (20) factors the cross-user
  expectation $\mathbb{E}[|\mathbf{f}_{km}|^2 |\mathbf{f}_{im}|^2]$ for $i \neq k$ as
  $\mathbb{E}[|\mathbf{f}_{km}|^2]\mathbb{E}[|\mathbf{f}_{im}|^2]$ despite the shared
  BS-to-RIS channel $\mathbf{G}$, and Eq. (17) omits the resulting cross-user covariance terms
  (`expectation_aqnmQuantNoise_term`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix

private lemma trace_conjTranspose_mul_self_re {M K : ℕ} (F : Matrix (Fin M) (Fin K) ℂ) :
    ((Fᴴ * F).trace).re = ∑ k : Fin K, ∑ m : Fin M, ‖F m k‖ ^ 2 := by
  have h1 : (Fᴴ * F).trace = ∑ k : Fin K, ∑ m : Fin M, ((‖F m k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.conjTranspose_apply, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ ↦ Complex.ofReal_re _

/-! ### MRT Trace Cancellation and AQNM Quantization Noise Expectation -/

/-- Deterministic trace-cancellation identity for MRT precoding `W = F / √T_r` with
`T_r = ((Fᴴ * F).trace).re` and `f_k = fun m ↦ F m k`:
`T_r * (star f_k ⬝ᵥ (aqnmQuantCov α W *ᵥ f_k)).re =
  α (1 - α) (∑ m, ‖F_{mk}‖^4 + ∑_{i ≠ k} ∑ m, ‖F_{mk}‖^2 ‖F_{mi}‖^2)`. -/
theorem mrt_aqnmQuantCov_quadraticForm {M K : ℕ} (α : ℝ) (F : Matrix (Fin M) (Fin K) ℂ)
    (k : Fin K) :
    let T_r : ℝ := ((Fᴴ * F).trace).re
    let W : Matrix (Fin M) (Fin K) ℂ := ((1 / Real.sqrt T_r : ℝ) : ℂ) • F
    let f_k : Fin M → ℂ := fun m ↦ F m k
    T_r * (star f_k ⬝ᵥ ((aqnmQuantCov α W) *ᵥ f_k)).re =
      α * (1 - α) * (∑ m : Fin M, ‖F m k‖ ^ 4 +
        ∑ i ∈ Finset.univ.erase k, ∑ m : Fin M, ‖F m k‖ ^ 2 * ‖F m i‖ ^ 2) := by
  intro T_r W f_k
  have hTr_eq : T_r = ∑ i : Fin K, ∑ m : Fin M, ‖F m i‖ ^ 2 :=
    trace_conjTranspose_mul_self_re F
  have hTr_nonneg : 0 ≤ T_r := by
    rw [hTr_eq]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hTr_nonneg with h0 | hpos
  · rw [← h0, zero_mul]
    have hzero_row (m : Fin M) : ‖F m k‖ = 0 := by
      have hsum0 : ∑ i : Fin K, ∑ m : Fin M, ‖F m i‖ ^ 2 = 0 := hTr_eq.symm.trans h0.symm
      have hk0 : ∑ m : Fin M, ‖F m k‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
          Finset.sum_nonneg fun m _ ↦ sq_nonneg _)).mp hsum0 k (Finset.mem_univ k)
      have hm0 : ‖F m k‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ sq_nonneg _)).mp hk0 m (Finset.mem_univ m)
      exact sq_eq_zero_iff.mp hm0
    simp [hzero_row]
  · have hquad :
        (star f_k ⬝ᵥ ((aqnmQuantCov α W) *ᵥ f_k)).re =
          α * (1 - α) * (1 / T_r) *
            ∑ m : Fin M, ‖F m k‖ ^ 2 * (∑ i : Fin K, ‖F m i‖ ^ 2) := by
      have hdot :
          star f_k ⬝ᵥ ((aqnmQuantCov α W) *ᵥ f_k) =
            ∑ m : Fin M, ((α * (1 - α) * (1 / T_r) *
              (‖F m k‖ ^ 2 * (∑ i : Fin K, ‖F m i‖ ^ 2)) : ℝ) : ℂ) := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Pi.star_apply]
        have hmul : ((aqnmQuantCov α W) *ᵥ f_k) m = aqnmQuantCov α W m m * f_k m := by
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single m]
          · intro m₂ _ hm₂; simp [aqnmQuantCov_apply_of_ne α W hm₂.symm]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        have hW_norm (i : Fin K) : ‖W m i‖ ^ 2 = (1 / T_r) * ‖F m i‖ ^ 2 := by
          change ‖((1 / Real.sqrt T_r : ℝ) : ℂ) * F m i‖ ^ 2 = _
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            mul_pow, one_div, inv_pow, Real.sq_sqrt hTr_nonneg, one_div]
        have hfk_sq : star (f_k m) * f_k m = ((‖F m k‖ ^ 2 : ℝ) : ℂ) := by
          change star (F m k) * F m k = _
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        rw [hmul, ← mul_assoc, mul_comm (star (f_k m)) (aqnmQuantCov α W m m), mul_assoc,
          hfk_sq, aqnmQuantCov_apply_same]
        have hsum_i :
            (∑ i : Fin K, ((‖W m i‖ ^ 2 : ℝ) : ℂ)) =
              ((1 / T_r : ℝ) : ℂ) * ∑ i : Fin K, ((‖F m i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hW_norm i, Complex.ofReal_mul]
        rw [hsum_i]; push_cast; ring
      have hcomplex :
          star f_k ⬝ᵥ ((aqnmQuantCov α W) *ᵥ f_k) =
            ((α * (1 - α) * (1 / T_r) *
              ∑ m : Fin M, ‖F m k‖ ^ 2 * (∑ i : Fin K, ‖F m i‖ ^ 2) : ℝ) : ℂ) := by
        rw [hdot, ← Complex.ofReal_sum]
        congr 1
        rw [← Finset.mul_sum]
      rw [hcomplex, Complex.ofReal_re]
    rw [hquad]
    have hsplit :
        (∑ m : Fin M, ‖F m k‖ ^ 2 * (∑ i : Fin K, ‖F m i‖ ^ 2)) =
          ∑ m : Fin M, ‖F m k‖ ^ 4 +
            ∑ i ∈ Finset.univ.erase k, ∑ m : Fin M, ‖F m k‖ ^ 2 * ‖F m i‖ ^ 2 := by
      have hterm (m : Fin M) :
          ‖F m k‖ ^ 2 * (∑ i : Fin K, ‖F m i‖ ^ 2) =
            ‖F m k‖ ^ 4 + ∑ i ∈ Finset.univ.erase k, ‖F m k‖ ^ 2 * ‖F m i‖ ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), mul_add, Finset.mul_sum]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    rw [hsplit]
    have hTne : T_r ≠ 0 := hpos.ne'
    field_simp [hTne]

private lemma aqnmQuantNoise_realizedCascadedChannelF_eq
    {M N K : ℕ} (α ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (h : Fin K → Fin N → ℂ) (k : Fin K) :
    (let F := cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u) (Matrix.of fun n k ↦ h k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G);
      let T_r : ℝ := ((Fᴴ * F).trace).re;
      let W : Matrix (Fin M) (Fin K) ℂ := ((1 / Real.sqrt T_r : ℝ) : ℂ) • F;
      let f_k : Fin M → ℂ := cascadedUserVecF
        (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ h k n) n k)
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G);
      T_r * (star f_k ⬝ᵥ ((aqnmQuantCov α W) *ᵥ f_k)).re) =
      let F := cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u) (Matrix.of fun n k ↦ h k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G);
      α * (1 - α) * (∑ m : Fin M, ‖F m k‖ ^ 4 +
        ∑ i ∈ Finset.univ.erase k, ∑ m : Fin M, ‖F m k‖ ^ 2 * ‖F m i‖ ^ 2) := by
  dsimp only
  rw [← cascadedChannelF_col_eq_cascadedUserVecF]
  exact mrt_aqnmQuantCov_quadraticForm α _ k

/-- Integrability of the AQNM quantization noise term
`T_r * (star f_k ⬝ᵥ (aqnmQuantCov α W *ᵥ f_k)).re` under MRT precoding `W = F / √T_r`. -/
theorem integrable_aqnmQuantNoise_term
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (α ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (k : Fin K) :
    Integrable (fun ω ↦
      let F := cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))
      let T_r : ℝ := ((Fᴴ * F).trace).re
      let W : Matrix (Fin M) (Fin K) ℂ := ((1 / Real.sqrt T_r : ℝ) : ℂ) • F
      let f_k : Fin M → ℂ := cascadedUserVecF
        (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n) n k)
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))
      T_r * (star f_k ⬝ᵥ ((aqnmQuantCov α W) *ᵥ f_k)).re) P := by
  simp_rw [aqnmQuantNoise_realizedCascadedChannelF_eq]
  exact ((integrable_finsetSum Finset.univ fun m _ ↦
      integrable_norm_pow_four_cascadedChannelF_entry
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k m).add
    (integrable_finsetSum (Finset.univ.erase k) fun i _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦
        integrable_norm_sq_mul_norm_sq_cascadedChannelF_entry
          ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k i m)).const_mul _

/-- Exact AQNM quantization noise expectation `I_k^{DAC}` under MRT precoding, retaining the sum
over `i ≠ k`, the exact `δ_k^2` diagonal fourth-moment coefficients, and the cross-user covariance
terms induced by the shared BS-to-RIS channel `G`. -/
theorem expectation_aqnmQuantNoise_term
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (α ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (hindGH : IndepFun Gtilde htilde P)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) P)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k)
    (k : Fin K) :
    let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
    let γ := fun i ↦ star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ losUserVec N spacingRatio (φ_u i)
    ∫ ω,
      (let F := cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))
      let T_r : ℝ := ((Fᴴ * F).trace).re
      let W : Matrix (Fin M) (Fin K) ℂ := ((1 / Real.sqrt T_r : ℝ) : ℂ) • F
      let f_k : Fin M → ℂ := cascadedUserVecF
        (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n) n k)
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))
      T_r * (star f_k ⬝ᵥ ((aqnmQuantCov α W) *ᵥ f_k)).re) ∂P =
      α * (1 - α) * M *
        (deltaFactor ε (β k) K_G (K_u k) ^ 2 *
          ((K_G * K_u k * ‖ψ k‖ ^ 2) ^ 2 +
            4 * K_G * K_u k * N * ‖ψ k‖ ^ 2 * (K_G + K_u k + 1) +
            8 * K_G * K_u k * ‖ψ k‖ ^ 2 +
            2 * N ^ 2 * (K_G + K_u k + 1) ^ 2 +
            2 * N * (2 * K_G + 2 * K_u k + 1)) +
        ∑ i ∈ Finset.univ.erase k,
          deltaFactor ε (β k) K_G (K_u k) * deltaFactor ε (β i) K_G (K_u i) *
            ((K_G * K_u k * ‖ψ k‖ ^ 2 + N * (K_G + K_u k + 1)) *
              (K_G * K_u i * ‖ψ i‖ ^ 2 + N * (K_G + K_u i + 1)) +
            2 * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ i).re +
            2 * K_G * K_u k * ‖ψ k‖ ^ 2 +
            2 * K_G * K_u i * ‖ψ i‖ ^ 2 +
            2 * K_G * N +
            K_u k * K_u i * ‖γ i‖ ^ 2 +
            N * (K_u k + K_u i + 1))) := by
  intro ψ γ
  simp_rw [aqnmQuantNoise_realizedCascadedChannelF_eq]
  have hdiag_int :
      Integrable (fun ω ↦
        ∑ m : Fin M,
          ‖cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 4) P :=
    integrable_finsetSum Finset.univ fun m _ ↦
      integrable_norm_pow_four_cascadedChannelF_entry
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k m
  have hoff_int :
      Integrable (fun ω ↦
        ∑ i ∈ Finset.univ.erase k, ∑ m : Fin M,
          ‖cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 2 *
          ‖cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m i‖ ^ 2) P :=
    integrable_finsetSum (Finset.univ.erase k) fun i _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦
        integrable_norm_sq_mul_norm_sq_cascadedChannelF_entry
          ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k i m
  rw [integral_const_mul, integral_add hdiag_int hoff_int,
    integral_finsetSum Finset.univ fun m _ ↦
      integrable_norm_pow_four_cascadedChannelF_entry
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k m,
    integral_finsetSum (Finset.univ.erase k) fun i _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦
        integrable_norm_sq_mul_norm_sq_cascadedChannelF_entry
          ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k i m]
  simp_rw [expectation_norm_pow_four_cascadedChannelF_entry
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh hindGH hindh hε hβ hKG hKu k,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hoff_sum :
      (∑ i ∈ Finset.univ.erase k,
        ∫ ω, ∑ m : Fin M,
          ‖cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k‖ ^ 2 *
          ‖cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m i‖ ^ 2 ∂P) =
      (M : ℝ) * ∑ i ∈ Finset.univ.erase k,
        deltaFactor ε (β k) K_G (K_u k) * deltaFactor ε (β i) K_G (K_u i) *
          ((K_G * K_u k * ‖ψ k‖ ^ 2 + N * (K_G + K_u k + 1)) *
            (K_G * K_u i * ‖ψ i‖ ^ 2 + N * (K_G + K_u i + 1)) +
          2 * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ i).re +
          2 * K_G * K_u k * ‖ψ k‖ ^ 2 +
          2 * K_G * K_u i * ‖ψ i‖ ^ 2 +
          2 * K_G * N +
          K_u k * K_u i * ‖γ i‖ ^ 2 +
          N * (K_u k + K_u i + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    rw [integral_finsetSum Finset.univ fun m _ ↦
      integrable_norm_sq_mul_norm_sq_cascadedChannelF_entry
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k i m]
    simp_rw [expectation_norm_sq_mul_norm_sq_cascadedChannelF_entry
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh hindGH hindh hε hβ hKG hKu hik,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [ψ, γ]
  rw [hoff_sum]; dsimp only [ψ, γ]; ring

end Papers.arxiv_2103_08871
