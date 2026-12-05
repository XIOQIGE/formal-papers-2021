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

public import Papers.arxiv_2103_08871.ChannelMoments.EntryMoments

import Papers.arxiv_2103_08871.ChannelMoments.QuadraticForms

/-!
# Vector and Trace Moments of Rician Cascaded Channels

This module formalizes integrability and exact fourth-order desired-signal, multi-user
interference, and Gram-trace expectations of the Rician cascaded channel
$\mathbf{F} = (\mathbf{H}^H \mathbf{\Phi} \mathbf{G})^H \in \mathbb{C}^{M \times K}$ under
independent standard proper complex Gaussian small-scale scattering (`arXiv:2103.08871v2`,
Section III, Eqs. (15), (16), (18), and (23)). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_08871.integrable_norm_pow_four_cascadedUserVecF` and
  `Papers.arxiv_2103_08871.expectation_norm_pow_four_cascadedUserVecF` — integrability and
  exact desired-signal fourth-moment expectation $E_k^{\mathrm{signal}} =
  \mathbb{E}[\|\mathbf{f}_k\|^4]$
  (Eq. (15)).
* `Papers.arxiv_2103_08871.integrable_norm_sq_dotProduct_cascadedUserVecF` and
  `Papers.arxiv_2103_08871.expectation_norm_sq_dotProduct_cascadedUserVecF` — integrability and
  exact multi-user interference expectation $I_{ki} = \mathbb{E}[|\mathbf{f}_k^H \mathbf{f}_i|^2]$
  for $i \neq k$ (Eq. (16)).
* `Papers.arxiv_2103_08871.integrable_trace_cascadedChannelF` and
  `Papers.arxiv_2103_08871.expectation_trace_cascadedChannelF` — integrability and exact trace
  expectation $E_k^{\mathrm{noise}} = \mathbb{E}[\mathrm{Tr}(\mathbf{F}^H \mathbf{F})]$
  (Eqs. (18) and (23)).

## Formalization notes

* In Eq. (15) (``, `IRS-DAC.tex:370`, `arXiv:2103.08871v2`), $E_k^{\mathrm{signal}}$
  writes $K_G^2$ in place of $K_k^2$ in the $N^2(K_G^2 + 2 K_G K_k + 2 K_G + 2 K_k + 1)$ term
  (`expectation_norm_pow_four_cascadedUserVecF`).
* In Eq. (16) (``, `IRS-DAC.tex:383, 385`, `arXiv:2103.08871v2`), the third
  term writes $|\psi_k(\mathbf{\Phi})|^2$ in place of $|\psi_i(\mathbf{\Phi})|^2$
  (`IRS-DAC.tex:383`) and the sixth term writes $|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i^H|^2$
  in place of $|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i|^2$ (`IRS-DAC.tex:385`)
  (`expectation_norm_sq_dotProduct_cascadedUserVecF`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

private lemma star_ofReal' (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

private lemma sum_norm_sq_cascadedUserVecF_eq
    {M N K : ℕ} (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (h : Fin K → Fin N → ℂ) (k : Fin K) :
    (∑ m : Fin M,
      ‖cascadedUserVecF
        (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ h k n) n k)
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G) m‖ ^ 2) =
      ∑ m : Fin M,
        ‖cascadedChannelF
          (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ h k n))
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G) m k‖ ^ 2 := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← cascadedChannelF_col_eq_cascadedUserVecF]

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

private lemma trace_realizedCascadedChannelF_eq
    {M N K : ℕ} (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (h : Fin K → Fin N → ℂ) :
    (let F := cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u) (Matrix.of fun n k ↦ h k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G);
      ((Fᴴ * F).trace).re) =
      ∑ k : Fin K, ∑ m : Fin M,
        ‖cascadedChannelF
          (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u) (Matrix.of fun n k ↦ h k n))
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) G) m k‖ ^ 2 :=
  trace_conjTranspose_mul_self_re _

/-! ### Desired-Signal, Interference, and Gram-Trace Moments -/

/-- Integrability of the squared Euclidean norm squared `(∑ m, ‖f_k m‖ ^ 2) ^ 2` of the `k`-th
user's cascaded channel vector `f_k`. -/
theorem integrable_norm_pow_four_cascadedUserVecF
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (k : Fin K) :
    Integrable (fun ω ↦
      (∑ m : Fin M,
        ‖cascadedUserVecF
          (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ htilde ω k n) n k)
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t)
            (Gtilde ω)) m‖ ^ 2) ^ 2) P := by
  simp_rw [sum_norm_sq_cascadedUserVecF_eq]
  have h2 :
      MemLp (fun ω ↦
        ∑ m : Fin M,
          ‖cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t)
              (Gtilde ω)) m k‖ ^ 2) 2 P :=
    memLp_finsetSum Finset.univ fun m _ ↦
      memLp_two_norm_sq_cascadedChannelF_entry
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ Gtilde htilde hG hh m k
  exact (h2.integrable_mul h2).congr (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)

/-- Exact desired-signal fourth-moment expectation `E_k^{signal} = 𝔼[(∑ m, ‖f_k m‖ ^ 2) ^ 2]`. -/
theorem expectation_norm_pow_four_cascadedUserVecF
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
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
    let ψ_k := effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ
    ∫ ω,
      (∑ m : Fin M,
        ‖cascadedUserVecF
          (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ htilde ω k n) n k)
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m‖ ^ 2) ^ 2 ∂P =
      M * deltaFactor ε (β k) K_G (K_u k) ^ 2 *
        (M * (K_G * K_u k) ^ 2 * ‖ψ_k‖ ^ 4 +
          2 * K_G * K_u k * ‖ψ_k‖ ^ 2 *
            (2 * M * N * K_G + M * N * K_u k + M * N + N * K_u k + N + 2 * M + 2) +
          M * N ^ 2 * (2 * K_G ^ 2 + 2 * K_G * K_u k + (K_u k) ^ 2 + 2 * K_G + 2 * K_u k + 1) +
          N ^ 2 * ((K_u k) ^ 2 + 2 * K_u k + 2 * K_G * K_u k + 2 * K_G + 1) +
          (M + 1) * N * (2 * K_G + 2 * K_u k + 1)) := by
  intro ψ_k
  simp_rw [sum_norm_sq_cascadedUserVecF_eq]
  have h2_prod :
      MemLp (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ∑ m : Fin M, ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2)
        2 ((stdMatMeasure N M).prod (stdUsersMeasure N K)) :=
    memLp_finsetSum Finset.univ fun m _ ↦
      memLp_two_norm_sq_normCascadedEntry_prod spacingRatio φ_r φ_t φ_u θ K_G K_u k m
  have hint_prod :
      Integrable (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        (∑ m : Fin M,
          ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2) ^ 2)
        ((stdMatMeasure N M).prod (stdUsersMeasure N K)) :=
    (h2_prod.integrable_mul h2_prod).congr (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)
  have hscale :
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        (∑ m : Fin M,
          ‖(normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)‖ ^ 2) ^ 2) =
      fun gh ↦ deltaFactor ε (β k) K_G (K_u k) ^ 2 *
        (∑ m : Fin M,
          ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2) ^ 2 := by
    ext gh
    have hsum :
        (∑ m : Fin M,
          ‖(normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)‖ ^ 2) =
        deltaFactor ε (β k) K_G (K_u k) *
          ∑ m : Fin M,
            ‖normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow, sq_abs,
        normScaleFactor_sq hε (hβ k) hKG (hKu k)]
    rw [hsum, mul_pow]
  have hΦ : AEStronglyMeasurable
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        (∑ m : Fin M,
          ‖(normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)‖ ^ 2) ^ 2)
      ((stdMatMeasure N M).prod (stdUsersMeasure N K)) := by
    rw [hscale]; exact hint_prod.aestronglyMeasurable.const_mul _
  rw [expectation_F_eq_prod ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
    hG hh hindGH hindh hKG hKu
    (Φ := fun F : Fin M → Fin K → ℂ ↦ (∑ m : Fin M, ‖F m k‖ ^ 2) ^ 2) hΦ,
    hscale, integral_const_mul,
    integral_sum_norm_sq_sq_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u hKG hKu k]
  dsimp only [ψ_k]; ring

/-- Integrability of the multi-user interference squared modulus `‖star f_k ⬝ᵥ f_i‖ ^ 2`
under arbitrary proper complex Gaussian scattering laws. -/
theorem integrable_norm_sq_dotProduct_cascadedUserVecF
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (k i : Fin K) :
    Integrable (fun ω ↦
      ‖star (cascadedUserVecF
          (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ htilde ω k n) n k)
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))) ⬝ᵥ
        cascadedUserVecF
          (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ htilde ω k n) n i)
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))‖ ^ 2) P := by
  have heq :
      (fun ω ↦
        ‖star (cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n) n k)
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))) ⬝ᵥ
          cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n) n i)
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))‖ ^ 2) =
      fun ω ↦
        ‖∑ m : Fin M,
          star (cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k) *
          cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m i‖ ^ 2 := by
    ext ω
    rw [← cascadedChannelF_col_eq_cascadedUserVecF, ← cascadedChannelF_col_eq_cascadedUserVecF,
      dotProduct]
    rfl
  rw [heq]
  have htriple : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have h2 :
      MemLp (fun ω ↦
        ∑ m : Fin M,
          star (cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k) *
          cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m i) 2 P :=
    memLp_finsetSum Finset.univ fun m _ ↦
      (memLp_four_cascadedChannelF_entry
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh m k).star.fun_mul
        (memLp_four_cascadedChannelF_entry
          ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh m i)
  exact (h2.norm.integrable_mul h2.norm).congr (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)

/-- Exact multi-user interference expectation `I_{ki} = 𝔼[‖star f_k ⬝ᵥ f_i‖ ^ 2]` for `i ≠ k`. -/
theorem expectation_norm_sq_dotProduct_cascadedUserVecF
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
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
    {i k : Fin K} (hik : i ≠ k) :
    let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
    let γ : ℂ := star (losUserVec N spacingRatio (φ_u k)) ⬝ᵥ losUserVec N spacingRatio (φ_u i)
    ∫ ω,
      ‖star (cascadedUserVecF
          (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ htilde ω k n) n k)
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))) ⬝ᵥ
        cascadedUserVecF
          (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
            (Matrix.of fun n k ↦ htilde ω k n) n i)
          (risPhaseMatrix θ)
          (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))‖ ^ 2 ∂P =
      M * deltaFactor ε (β k) K_G (K_u k) * deltaFactor ε (β i) K_G (K_u i) *
        (M * K_G ^ 2 * K_u k * K_u i * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 +
          K_G * K_u k * ‖ψ k‖ ^ 2 * (K_G * M * N + N * K_u i + N + 2 * M) +
          K_G * K_u i * ‖ψ i‖ ^ 2 * (K_G * M * N + N * K_u k + N + 2 * M) +
          N ^ 2 * (M * K_G ^ 2 + K_G * (K_u k + K_u i + 2) + (K_u k + 1) * (K_u i + 1)) +
          M * N * (2 * K_G + K_u k + K_u i + 1) +
          M * K_u k * K_u i * ‖γ‖ ^ 2 +
          2 * M * K_G * K_u k * K_u i * (ψ k * star (ψ i) * γ).re) := by
  intro ψ γ
  have heq :
      (fun ω ↦
        ‖star (cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n) n k)
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))) ⬝ᵥ
          cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n) n i)
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))‖ ^ 2) =
      fun ω ↦
        ‖∑ m : Fin M,
          star (cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m k) *
          cascadedChannelF
            (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ htilde ω k n))
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω)) m i‖ ^ 2 := by
    ext ω
    rw [← cascadedChannelF_col_eq_cascadedUserVecF, ← cascadedChannelF_col_eq_cascadedUserVecF,
      dotProduct]
    rfl
  rw [heq]
  have htriple : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have h2_prod :
      MemLp (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ∑ m : Fin M,
          normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m))
        2 ((stdMatMeasure N M).prod (stdUsersMeasure N K)) :=
    memLp_finsetSum Finset.univ fun m _ ↦
      (memLp_four_normCascadedEntry_prod spacingRatio φ_r φ_t φ_u θ K_G K_u k m).fun_mul
        (memLp_four_normCascadedEntry_prod spacingRatio φ_r φ_t φ_u θ K_G K_u i m).star
  have hint_prod :
      Integrable (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖∑ m : Fin M,
          normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m)‖ ^ 2)
        ((stdMatMeasure N M).prod (stdUsersMeasure N K)) :=
    (h2_prod.norm.integrable_mul h2_prod.norm).congr
      (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)
  have hscale :
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖∑ m : Fin M,
          star ((normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
              star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)) *
            ((normScaleFactor ε (β i) K_G (K_u i) : ℂ) *
              star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m))‖ ^ 2) =
      fun gh ↦ (deltaFactor ε (β k) K_G (K_u k) * deltaFactor ε (β i) K_G (K_u i)) *
        ‖∑ m : Fin M,
          normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m *
            star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m)‖ ^ 2 := by
    ext gh
    have hsum :
        (∑ m : Fin M,
          star ((normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
              star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)) *
            ((normScaleFactor ε (β i) K_G (K_u i) : ℂ) *
              star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m))) =
        ((normScaleFactor ε (β k) K_G (K_u k) * normScaleFactor ε (β i) K_G (K_u i) : ℝ) : ℂ) *
          ∑ m : Fin M,
            normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m *
              star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_mul', star_star, star_ofReal']; push_cast; ring
    rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
      normScaleFactor_sq hε (hβ k) hKG (hKu k), normScaleFactor_sq hε (hβ i) hKG (hKu i)]
  have hΦ : AEStronglyMeasurable
      (fun gh : (Fin N × Fin M → ℂ) × (Fin K → Fin N → ℂ) ↦
        ‖∑ m : Fin M,
          star ((normScaleFactor ε (β k) K_G (K_u k) : ℂ) *
              star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 k m)) *
            ((normScaleFactor ε (β i) K_G (K_u i) : ℂ) *
              star (normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u gh.1 gh.2 i m))‖ ^ 2)
      ((stdMatMeasure N M).prod (stdUsersMeasure N K)) := by
    rw [hscale]; exact hint_prod.aestronglyMeasurable.const_mul _
  rw [expectation_F_eq_prod ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
    hG hh hindGH hindh hKG hKu
    (Φ := fun F : Fin M → Fin K → ℂ ↦ ‖∑ m : Fin M, star (F m k) * F m i‖ ^ 2) hΦ,
    hscale, integral_const_mul,
    integral_norm_sq_dotProduct_normCascadedEntry spacingRatio φ_r φ_t φ_u θ K_G K_u hKG hKu hik]
  dsimp only [ψ, γ]; ring

/-- Integrability of the real trace `((Fᴴ * F).trace).re` of the Rician cascaded channel Gram
matrix under arbitrary proper complex Gaussian scattering laws. -/
theorem integrable_trace_cascadedChannelF
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P) :
    Integrable (fun ω ↦
      let F := cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))
      ((Fᴴ * F).trace).re) P := by
  simp_rw [trace_realizedCascadedChannelF_eq]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_finsetSum Finset.univ fun m _ ↦
      integrable_norm_sq_cascadedChannelF_entry
        ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k m

/-- Exact trace expectation `E_k^{noise} = 𝔼[((Fᴴ * F).trace).re]` (Eqs. (18) and (23)). -/
theorem expectation_trace_cascadedChannelF
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ) (K_u : Fin K → ℝ)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (hindGH : IndepFun Gtilde htilde P)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) P)
    (hε : 0 ≤ ε) (hβ : ∀ k, 0 ≤ β k) (hKG : 0 ≤ K_G) (hKu : ∀ k, 0 ≤ K_u k) :
    ∫ ω,
      (let F := cascadedChannelF
        (ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
          (Matrix.of fun n k ↦ htilde ω k n))
        (risPhaseMatrix θ)
        (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t) (Gtilde ω))
      ((Fᴴ * F).trace).re) ∂P =
      M * ∑ k : Fin K, deltaFactor ε (β k) K_G (K_u k) *
        (K_G * K_u k * ‖effectiveLoSCoeff N spacingRatio φ_r (φ_u k) θ‖ ^ 2 +
          N * (K_G + K_u k + 1)) := by
  simp_rw [trace_realizedCascadedChannelF_eq]
  rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦
        integrable_norm_sq_cascadedChannelF_entry
          ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh k m]
  simp_rw [integral_finsetSum Finset.univ fun m _ ↦
    integrable_norm_sq_cascadedChannelF_entry
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh _ m,
    expectation_norm_sq_cascadedChannelF_entry
      ε β K_G K_u spacingRatio φ_r φ_t φ_u θ hG hh hindGH hindh hε hβ hKG hKu,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

end Papers.arxiv_2103_08871
