module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2103_03316.BasisAdaptation

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Law Preservation and Truncation Energy in Basis Adaptation (`arXiv:2103.03316`, §3)

Gaussian subspace invariance, reduced-dimension Hermite polynomial chaos orthonormality,
Karhunen–Loève truncation energy bounds, and time-dependent vs. fixed basis separation from
Section 3 (`main.tex` lines 129–191) of Tipireddy, Stinis, and Tartakovsky, *Time-dependent
stochastic basis adaptation for uncertainty quantification* (`arXiv:2103.03316`, 2021-03-04),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `isGaussianProcess_subdomainRestrict_linearPC`, `HilbertKLBasis.adaptedVar_mean_zero_gaussian`,
  `HilbertKLBasis.covariance_adaptedVar_eq_delta_gaussian`,
  `HilbertKLBasis.covariance_reducedAdapt_eq_delta`: Gaussian process property for `u_g^s` and
  zero-mean / Kronecker-delta covariance corollaries for adapted variables.
- `HilbertKLBasis.reducedAdaptMatrix_mul_transpose`, `map_rowOrthonormal_pi_gaussianReal`,
  `hasLaw_mulVec_pi_gaussianReal`, `HilbertKLBasis.hasLaw_reducedAdapt_pi_gaussianReal`:
  pushforward invariance of `\bigotimes_{j=1}^d \mathcal{N}(0, 1)` under `B.reducedAdaptMatrix hr`.
- `HilbertKLBasis.hasLaw_reducedAdapt_hermite_orthonormal` and
  `HilbertKLBasis.orthonormal_reducedAdapt_hermite`: orthonormal multivariate Hermite PC basis on
  `\boldsymbol{\eta}^s(t)`.
- `HilbertKLBasis.truncation_energy_eq_tail_sum`, `HilbertKLBasis.truncation_energy_le_tail_sum`,
  `HilbertKLBasis.kl_reduced_error_norm_sq`, `HilbertKLBasis.integral_kl_reduced_error_norm_sq`,
  `HilbertKLBasis.integral_kl_reduced_error_norm_sq_gaussian`: deterministic and stochastic `r`-mode
  KL reconstruction error identities.
- `timeVarying_vs_fixed_basis_separation` and `timeVarying_vs_fixed_basis_separation_hilbertKL`.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2103_03316

/-- When `ξ` has the `d`-dimensional product standard Gaussian law, the subdomain-restricted
linear PC field `u_g^s(t, ·, ξ)` is a Gaussian process (`ProbabilityTheory.IsGaussianProcess`). -/
theorem isGaussianProcess_subdomainRestrict_linearPC {T X Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (D_s : Set X) (u₀ : T → X → ℝ) (u : Fin d → T → X → ℝ)
    {ξ : Ω → Fin d → ℝ} (hξ : HasLaw ξ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P)
    (t : T) :
    IsGaussianProcess
      (fun x ω ↦ subdomainRestrict D_s (fun y ↦ linearPC u₀ u t y (ξ ω)) x) P := by
  have heq :
      (fun x ω ↦ subdomainRestrict D_s (fun y ↦ linearPC u₀ u t y (ξ ω)) x) =
        fun x ω ↦ truncatedKL (subdomainRestrict D_s (u₀ t)) (fun _ ↦ (1 : ℝ))
          (fun i ↦ subdomainRestrict D_s (u i t)) (ξ ω) x := by
    ext x ω
    by_cases hx : x ∈ D_s
    · simp [subdomainRestrict_of_mem hx, linearPC_def, truncatedKL_def]
    · simp [subdomainRestrict_of_notMem hx, truncatedKL_def]
  rw [heq]
  exact isGaussianProcess_truncatedKL (subdomainRestrict D_s (u₀ t)) (fun _ ↦ 1)
    (fun i ↦ subdomainRestrict D_s (u i t)) hξ

section GaussianAndTruncation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If the top `r` KL eigenvalues are strictly positive (`∀ i : Fin r, 0 < B.eigval (castLE hr i)`),
then the reduced `r × d` adaptation matrix `B.reducedAdaptMatrix hr` satisfies `A * Aᵀ = 1`. -/
theorem HilbertKLBasis.reducedAdaptMatrix_mul_transpose {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {r : ℕ} (hr : r ≤ d)
    (hpos : ∀ i : Fin r, 0 < B.eigval (Fin.castLE hr i)) :
    B.reducedAdaptMatrix hr * (B.reducedAdaptMatrix hr)ᵀ = 1 := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, reducedAdaptMatrix_apply, Matrix.one_apply]
  rw [B.adaptMatrix_row_orthonormal (hpos i) (hpos k)]
  by_cases hik : i = k
  · subst hik; simp
  · have hne : Fin.castLE hr i ≠ Fin.castLE hr k := fun h ↦
      hik (Fin.ext (by simpa using congrArg Fin.val h))
    simp [hik, hne]

/-- **Rotational / Subspace Invariance of Standard Product Gaussian Measure**:
pushing forward the `d`-dimensional product standard Gaussian law under any row-orthonormal
`r × d` matrix `A` (`A * Aᵀ = 1`) yields the `r`-dimensional product standard Gaussian law. -/
theorem map_rowOrthonormal_pi_gaussianReal {r d : ℕ} (A : Matrix (Fin r) (Fin d) ℝ)
    (hA : A * Aᵀ = 1) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map A.mulVec =
      Measure.pi fun _ : Fin r ↦ gaussianReal 0 1 := by
  have h1 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
    (0 : EuclideanSpace ℝ (Fin d))
  have h2 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi
    (0 : EuclideanSpace ℝ (Fin r))
  simp only [PiLp.zero_apply] at h1 h2
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one A 0
  simp only [map_zero, add_zero, Matrix.mul_one, hA] at haff
  have hmeas_toLp_d : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  have hmeas_toLp_r : Measurable (WithLp.toLp 2 : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r)) :=
    (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable
  have hmeas_ofLp_r : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin r) → (Fin r → ℝ)) :=
    (EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable
  have hmeas_lin : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin x) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hlhs :
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).map
        (fun x ↦ A.toEuclideanLin x)).map WithLp.ofLp =
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map A.mulVec := by
    rw [h1, Measure.map_map hmeas_lin hmeas_toLp_d,
      Measure.map_map hmeas_ofLp_r (hmeas_lin.comp hmeas_toLp_d)]
    refine congrArg (fun f ↦ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map f) ?_
    funext x; ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.toLin'_apply]
  have hrhs :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) 1).map WithLp.ofLp =
        Measure.pi fun _ : Fin r ↦ gaussianReal 0 1 := by
    rw [h2, Measure.map_map hmeas_ofLp_r hmeas_toLp_r]; simp [Function.comp_def]
  rw [← hlhs, haff, hrhs]

/-- If `ξ : Ω → Fin d → ℝ` has the `d`-dimensional product standard Gaussian law and `A` is a
row-orthonormal `r × d` matrix (`A * Aᵀ = 1`), then the reduced random vector
`ω ↦ A.mulVec (ξ ω)` has the `r`-dimensional product standard Gaussian law (and hence feeds
directly into `StochasticExpansions.truncatedPC`). -/
theorem hasLaw_mulVec_pi_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r d : ℕ} {ξ : Ω → Fin d → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P)
    (A : Matrix (Fin r) (Fin d) ℝ) (hA : A * Aᵀ = 1) :
    HasLaw (fun ω ↦ A.mulVec (ξ ω)) (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) P := by
  have hmeasA : Measurable (A.mulVec : (Fin d → ℝ) → (Fin r → ℝ)) :=
    (Matrix.mulVecLin A).toContinuousLinearMap.continuous.measurable
  exact (HasLaw.mk hmeasA.aemeasurable (map_rowOrthonormal_pi_gaussianReal A hA)).comp hξ

/-- **Gaussian Law Preservation for Reduced Adapted Variables (`\boldsymbol{\eta}^s(t)`)**:
when the top `r` KL eigenvalues of `B : HilbertKLBasis u` are strictly positive and `ξ` has the
`d`-dimensional product standard Gaussian law, the `r`-dimensional adapted vector
`\boldsymbol{\eta}^s(t, \omega) = A_r^s(t) \boldsymbol{\xi}(\omega)` has the `r`-dimensional
product standard Gaussian law `⨂_{i=1}^r N(0, 1)`, enabling reduced-dimension Hermite polynomial
chaos expansions `truncatedPC` on subdomain `D_s`. -/
theorem HilbertKLBasis.hasLaw_reducedAdapt_pi_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u)
    {r : ℕ} (hr : r ≤ d) (hpos : ∀ i : Fin r, 0 < B.eigval (Fin.castLE hr i))
    {ξ : Ω → Fin d → ℝ} (hξ : HasLaw ξ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (B.reducedAdaptMatrix hr).mulVec (ξ ω))
      (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) P :=
  hasLaw_mulVec_pi_gaussianReal hξ (B.reducedAdaptMatrix hr)
    (B.reducedAdaptMatrix_mul_transpose hr hpos)

/-- Measurability of the reduced `r`-dimensional adapted random vector
`\boldsymbol{\eta}^s(t, \omega) = A_r^s(t) \boldsymbol{\xi}(\omega)`. -/
theorem HilbertKLBasis.measurable_reducedAdapt {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u)
    {r : ℕ} (hr : r ≤ d) {ξ : Ω → Fin d → ℝ} (hmeas : Measurable ξ) :
    Measurable (fun ω ↦ (B.reducedAdaptMatrix hr).mulVec (ξ ω)) :=
  (Matrix.mulVecLin (B.reducedAdaptMatrix hr)).toContinuousLinearMap.continuous.measurable.comp
    hmeas

/-- **Orthonormal Multivariate Hermite PC Basis on Reduced Adapted Coordinates**:
when the top `r` KL eigenvalues of `B : HilbertKLBasis u` are strictly positive and
`\boldsymbol{\xi}` has the `d`-dimensional product standard Gaussian law, the reduced
`r`-dimensional adapted vector `\boldsymbol{\eta}^s(t) = A_r^s(t) \boldsymbol{\xi}` induces an
orthonormal multivariate Hermite polynomial chaos basis `\Psi_{\alpha}(\boldsymbol{\eta}^s)`
in `L^2(P)` for `\alpha, \beta \in \mathbb{N}^r`. -/
theorem HilbertKLBasis.hasLaw_reducedAdapt_hermite_orthonormal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u)
    {r : ℕ} (hr : r ≤ d) (hpos : ∀ i : Fin r, 0 < B.eigval (Fin.castLE hr i))
    {ξ : Ω → Fin d → ℝ} (hξ : HasLaw ξ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P)
    (hmeas : Measurable ξ) (α β : Fin r → ℕ) :
    inner ℝ
      (HasLaw.gaussianVectorHermite (B.hasLaw_reducedAdapt_pi_gaussianReal hr hpos hξ)
        (B.measurable_reducedAdapt hr hmeas) α)
      (HasLaw.gaussianVectorHermite (B.hasLaw_reducedAdapt_pi_gaussianReal hr hpos hξ)
        (B.measurable_reducedAdapt hr hmeas) β) =
      if α = β then 1 else 0 := by
  simpa using inner_gaussianVectorHermite_eq_delta
    (B.hasLaw_reducedAdapt_pi_gaussianReal hr hpos hξ)
    (B.measurable_reducedAdapt hr hmeas) α β

/-- `Orthonormal ℝ` family form of `HilbertKLBasis.hasLaw_reducedAdapt_hermite_orthonormal`:
the multivariate Hermite polynomials along `\boldsymbol{\eta}^s(t) = A_r^s(t) \boldsymbol{\xi}`
form an orthonormal family in `L^2(P)`. -/
theorem HilbertKLBasis.orthonormal_reducedAdapt_hermite
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u)
    {r : ℕ} (hr : r ≤ d) (hpos : ∀ i : Fin r, 0 < B.eigval (Fin.castLE hr i))
    {ξ : Ω → Fin d → ℝ} (hξ : HasLaw ξ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P)
    (hmeas : Measurable ξ) :
    Orthonormal ℝ
      (HasLaw.gaussianVectorHermite (B.hasLaw_reducedAdapt_pi_gaussianReal hr hpos hξ)
        (B.measurable_reducedAdapt hr hmeas)) :=
  HasLaw.orthonormal_gaussianVectorHermite
    (B.hasLaw_reducedAdapt_pi_gaussianReal hr hpos hξ)
    (B.measurable_reducedAdapt hr hmeas)

/-- Mean-square error of the `r`-term truncated Hilbert KL expansion (`0 \le r \le d`) for
orthonormal input variables `\xi`: the total spatial-stochastic residual energy equals the tail
eigenvalue sum `\sum_{i \ge r} \mu_i`. -/
theorem HilbertKLBasis.truncation_energy_eq_tail_sum {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) (r : ℕ) :
    ∑ j : Fin d, ‖u j - ∑ i : Fin d,
        (if i.val < r then Real.sqrt (B.eigval i) * B.adaptMatrix i j else 0) •
          B.eigenfun i‖ ^ 2 =
      ∑ i : Fin d, if r ≤ i.val then B.eigval i else 0 := by
  have hdiff : ∀ j : Fin d,
      u j - ∑ i : Fin d,
          (if i.val < r then Real.sqrt (B.eigval i) * B.adaptMatrix i j else 0) •
            B.eigenfun i =
        ∑ i : Fin d,
          (if r ≤ i.val then Real.sqrt (B.eigval i) * B.adaptMatrix i j else 0) •
            B.eigenfun i := fun j ↦ by
    conv_lhs => rw [B.coeff_eq_sum_eigenfun j]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hlt : i.val < r
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, not_lt.mp hlt]
  simp_rw [hdiff]
  have hnorm_j : ∀ j : Fin d,
      ‖∑ i : Fin d, (if r ≤ i.val then Real.sqrt (B.eigval i) * B.adaptMatrix i j else 0) •
          B.eigenfun i‖ ^ 2 =
        ∑ i : Fin d, if r ≤ i.val then B.eigval i * (B.adaptMatrix i j) ^ 2 else 0 := by
    intro j
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    by_cases hir : r ≤ i.val
    · simp only [hir, ↓reduceIte]
      rcases (B.eigval_nonneg i).eq_or_lt with h0 | hi
      · simp [← h0]
      · rw [Finset.sum_eq_single i]
        · simp only [hir, ↓reduceIte, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            B.inner_eigenfun hi hi, ↓reduceIte, mul_one]
          have hsq := Real.mul_self_sqrt hi.le
          linear_combination (B.adaptMatrix i j) ^ 2 * hsq
        · intro k _ hki
          by_cases hkr : r ≤ k.val
          · simp only [hkr, ↓reduceIte]
            rcases (B.eigval_nonneg k).eq_or_lt with hk0 | hk
            · simp [← hk0]
            · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
                B.inner_eigenfun hi hk]
              simp [hki.symm]
          · simp [hkr]
        · intro h; exact (h (Finset.mem_univ i)).elim
    · simp [hir]
  simp_rw [hnorm_j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hir : r ≤ i.val
  · simp only [hir, ↓reduceIte, ← Finset.mul_sum]
    rcases (B.eigval_nonneg i).eq_or_lt with h0 | hi
    · simp [← h0]
    · have hrow := B.adaptMatrix_row_orthonormal hi hi
      simp only [↓reduceIte, ← sq] at hrow
      rw [hrow, mul_one]
  · simp [hir]

/-- Upper bound on the `r`-term Hilbert KL truncation error by the tail eigenvalue sum:
`\sum_{j=1}^d ‖u_j - \sum_{i < r} \sqrt{\mu_i} a_{ij} \phi_i‖^2 \le \sum_{i \ge r} \mu_i`. -/
theorem HilbertKLBasis.truncation_energy_le_tail_sum {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) (r : ℕ) :
    ∑ j : Fin d, ‖u j - ∑ i : Fin d,
        (if i.val < r then Real.sqrt (B.eigval i) * B.adaptMatrix i j else 0) •
          B.eigenfun i‖ ^ 2 ≤
      ∑ i : Fin d, if r ≤ i.val then B.eigval i else 0 :=
  (B.truncation_energy_eq_tail_sum r).le

/-- For a standard Gaussian input vector `\xi`, every adapted variable
`\eta_i = \sum_j a_{ij} \xi_j` has zero mean. -/
theorem HilbertKLBasis.adaptedVar_mean_zero_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u) {ξ : Ω → Fin d → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P)
    (hmeas : Measurable ξ) (i : Fin d) :
    ∫ ω, (∑ j : Fin d, B.adaptMatrix i j * ξ ω j) ∂P = 0 := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  exact B.adaptedVar_mean_zero ξ
    (fun j ↦ (memLp_coord_of_hasLaw_pi_gaussianReal hξ hmeas j).integrable one_le_two)
    (fun j ↦ integral_coord_of_hasLaw_pi_gaussianReal hξ hmeas j) i

/-- For a standard Gaussian input vector `\xi` and positive eigenvalues `\mu_i, \mu_m > 0`,
the adapted variables satisfy `cov[\eta_i, \eta_m; P] = \delta_{im}`. -/
theorem HilbertKLBasis.covariance_adaptedVar_eq_delta_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u) {ξ : Ω → Fin d → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P) (hmeas : Measurable ξ)
    {i m : Fin d} (hi : 0 < B.eigval i) (hm : 0 < B.eigval m) :
    cov[fun ω ↦ ∑ j : Fin d, B.adaptMatrix i j * ξ ω j,
        fun ω ↦ ∑ k : Fin d, B.adaptMatrix m k * ξ ω k; P] =
      if i = m then 1 else 0 := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  exact B.covariance_adaptedVar_eq_delta ξ
    (fun j ↦ memLp_coord_of_hasLaw_pi_gaussianReal hξ hmeas j)
    (fun j ↦ integral_coord_of_hasLaw_pi_gaussianReal hξ hmeas j)
    (fun j k ↦ integral_coord_mul_of_hasLaw_pi_gaussianReal hξ hmeas j k) hi hm

/-- Covariance between coordinates of the reduced `r`-dimensional adapted Gaussian vector
`\boldsymbol{\eta}^s(t) = A_r^s(t) \boldsymbol{\xi}` equals `\delta_{im}` when the top `r`
KL eigenvalues are strictly positive. -/
theorem HilbertKLBasis.covariance_reducedAdapt_eq_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u)
    {r : ℕ} (hr : r ≤ d) (hpos : ∀ i : Fin r, 0 < B.eigval (Fin.castLE hr i))
    {ξ : Ω → Fin d → ℝ} (hξ : HasLaw ξ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P)
    (hmeas : Measurable ξ) (i m : Fin r) :
    cov[fun ω ↦ (B.reducedAdaptMatrix hr).mulVec (ξ ω) i,
        fun ω ↦ (B.reducedAdaptMatrix hr).mulVec (ξ ω) m; P] =
      if i = m then 1 else 0 := by
  simp only [Matrix.mulVec, dotProduct, reducedAdaptMatrix_apply]
  rw [B.covariance_adaptedVar_eq_delta_gaussian hξ hmeas (hpos i) (hpos m)]
  by_cases him : i = m
  · subst him; simp
  · have hne : Fin.castLE hr i ≠ Fin.castLE hr m := fun h ↦
      him (Fin.ext (by simpa using congrArg Fin.val h))
    simp [him, hne]

private lemma sum_castLE_eq_sum_ite {M : Type*} [AddCommMonoid M] {r d : ℕ} (hr : r ≤ d)
    (f : Fin d → M) :
    (∑ i : Fin r, f (Fin.castLE hr i)) = ∑ i : Fin d, if i.val < r then f i else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ Fin.castLE hr i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg (Fin.val : Fin d → ℕ) h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma integrable_and_integral_finset_sum_bg {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun i t hit ih hf ↦ ?_
  obtain ⟨h_int, h_eq⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hi : Integrable (f i) P := hf i (Finset.mem_insert_self i t)
  simp_rw [Finset.sum_insert hit]
  exact ⟨hi.add h_int, by rw [integral_add hi h_int, h_eq]⟩

/-- Pointwise Hilbert-space reconstruction error of the `r`-mode reduced KL approximation
`\sum_{i < r} \sqrt{\mu_i} \eta_i \phi_i` with `\eta = A_r \xi`. -/
theorem HilbertKLBasis.kl_reduced_error_norm_sq {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {r : ℕ} (hr : r ≤ d) (ξ : Fin d → ℝ) :
    ‖(∑ j : Fin d, ξ j • u j) -
        ∑ i : Fin r, (Real.sqrt (B.eigval (Fin.castLE hr i)) *
          (B.reducedAdaptMatrix hr).mulVec ξ i) • B.eigenfun (Fin.castLE hr i)‖ ^ 2 =
      ∑ i : Fin d, if r ≤ i.val then
        B.eigval i * (∑ j : Fin d, B.adaptMatrix i j * ξ j) ^ 2 else 0 := by
  let η : Fin d → ℝ := fun i ↦ ∑ j : Fin d, B.adaptMatrix i j * ξ j
  have htrunc :
      (∑ i : Fin r, (Real.sqrt (B.eigval (Fin.castLE hr i)) *
          (B.reducedAdaptMatrix hr).mulVec ξ i) • B.eigenfun (Fin.castLE hr i)) =
        ∑ i : Fin d, (if i.val < r then Real.sqrt (B.eigval i) * η i else 0) •
          B.eigenfun i := by
    simp only [Matrix.mulVec, dotProduct, reducedAdaptMatrix_apply]
    rw [sum_castLE_eq_sum_ite hr
      (fun i ↦ (Real.sqrt (B.eigval i) * η i) • B.eigenfun i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hir : i.val < r <;> simp [hir, η]
  have hdiff :
      (∑ j : Fin d, ξ j • u j) -
          ∑ i : Fin r, (Real.sqrt (B.eigval (Fin.castLE hr i)) *
            (B.reducedAdaptMatrix hr).mulVec ξ i) • B.eigenfun (Fin.castLE hr i) =
        ∑ i : Fin d, (if r ≤ i.val then Real.sqrt (B.eigval i) * η i else 0) •
          B.eigenfun i := by
    rw [htrunc, B.kl_reconstruction ξ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hir : i.val < r
    · simp [hir, not_le.mpr hir, η]
    · simp [hir, not_lt.mp hir, η]
  rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  by_cases hir : r ≤ i.val
  · simp only [hir, ↓reduceIte]
    rcases (B.eigval_nonneg i).eq_or_lt with h0 | hi
    · simp [← h0]
    · rw [Finset.sum_eq_single i]
      · simp only [hir, ↓reduceIte, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          B.inner_eigenfun hi hi, ↓reduceIte, mul_one]
        have hsq := Real.mul_self_sqrt hi.le
        linear_combination (η i) ^ 2 * hsq
      · intro k _ hki
        by_cases hkr : r ≤ k.val
        · simp only [hkr, ↓reduceIte]
          rcases (B.eigval_nonneg k).eq_or_lt with hk0 | hk
          · simp [← hk0]
          · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, B.inner_eigenfun hi hk]
            simp [hki.symm]
        · simp [hkr]
      · intro h; exact (h (Finset.mem_univ i)).elim
  · simp [hir]

/-- Expected Hilbert-space mean-square reconstruction error of the `r`-mode reduced KL
approximation for `L^2(P)`-orthonormal random inputs `\xi`:
`\mathbb{E}[\|\sum_j \xi_j u_j - \sum_{i < r} \sqrt{\mu_i} \eta_i \phi_i\|^2] =
  \sum_{i \ge r} \mu_i`. -/
theorem HilbertKLBasis.integral_kl_reduced_error_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u)
    {r : ℕ} (hr : r ≤ d) (ξ : Ω → Fin d → ℝ)
    (hProdInt : ∀ j k, Integrable (fun ω ↦ ξ ω j * ξ ω k) P)
    (hOrth : ∀ j k, ∫ ω, ξ ω j * ξ ω k ∂P = if j = k then 1 else 0) :
    ∫ ω, ‖(∑ j : Fin d, ξ ω j • u j) -
        ∑ i : Fin r, (Real.sqrt (B.eigval (Fin.castLE hr i)) *
          (B.reducedAdaptMatrix hr).mulVec (ξ ω) i) •
            B.eigenfun (Fin.castLE hr i)‖ ^ 2 ∂P =
      ∑ i : Fin d, if r ≤ i.val then B.eigval i else 0 := by
  simp_rw [B.kl_reduced_error_norm_sq hr]
  have hint_sq : ∀ i : Fin d,
      Integrable (fun ω ↦ (∑ j : Fin d, B.adaptMatrix i j * ξ ω j) ^ 2) P := fun i ↦ by
    have hpt : (fun ω ↦ (∑ j : Fin d, B.adaptMatrix i j * ξ ω j) ^ 2) =
        fun ω ↦ ∑ j : Fin d, ∑ k : Fin d,
          (B.adaptMatrix i j * B.adaptMatrix i k) * (ξ ω j * ξ ω k) := by
      ext ω; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpt]
    exact (integrable_and_integral_finset_sum_bg P Finset.univ _ fun j _ ↦
      (integrable_and_integral_finset_sum_bg P Finset.univ _ fun k _ ↦
        (hProdInt j k).const_mul _).1).1
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ω ↦ if r ≤ i.val then
        B.eigval i * (∑ j : Fin d, B.adaptMatrix i j * ξ ω j) ^ 2 else 0) P := fun i _ ↦ by
    by_cases hir : r ≤ i.val
    · simpa [hir] using (hint_sq i).const_mul (B.eigval i)
    · simp [hir]
  rw [(integrable_and_integral_finset_sum_bg P Finset.univ _ hint_term).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hir : r ≤ i.val
  · simp only [hir, ↓reduceIte, integral_const_mul]
    rcases (B.eigval_nonneg i).eq_or_lt with h0 | hi
    · simp [← h0]
    · have hsq : ∫ ω, (∑ j : Fin d, B.adaptMatrix i j * ξ ω j) ^ 2 ∂P = 1 := by
        simp_rw [sq]
        simpa using B.adaptedVar_orthonormal_L2 ξ hProdInt hOrth hi hi
      rw [hsq, mul_one]
  · simp [hir]

/-- Expected Hilbert-space mean-square reconstruction error of the `r`-mode reduced KL
approximation when `\xi` has the `d`-dimensional product standard Gaussian law. -/
theorem HilbertKLBasis.integral_kl_reduced_error_norm_sq_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {u : Fin d → H} (B : HilbertKLBasis u)
    {r : ℕ} (hr : r ≤ d) {ξ : Ω → Fin d → ℝ}
    (hξ : HasLaw ξ (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) P)
    (hmeas : Measurable ξ) :
    ∫ ω, ‖(∑ j : Fin d, ξ ω j • u j) -
        ∑ i : Fin r, (Real.sqrt (B.eigval (Fin.castLE hr i)) *
          (B.reducedAdaptMatrix hr).mulVec (ξ ω) i) •
            B.eigenfun (Fin.castLE hr i)‖ ^ 2 ∂P =
      ∑ i : Fin d, if r ≤ i.val then B.eigval i else 0 :=
  B.integral_kl_reduced_error_norm_sq hr ξ
    (fun j k ↦ (memLp_coord_of_hasLaw_pi_gaussianReal hξ hmeas j).integrable_mul
      (memLp_coord_of_hasLaw_pi_gaussianReal hξ hmeas k))
    (fun j k ↦ integral_coord_mul_of_hasLaw_pi_gaussianReal hξ hmeas j k)

end GaussianAndTruncation

/-! ### Time-dependent vs. time-independent basis adaptation separation -/

/-- Exact analytical separation between time-dependent and fixed (time-independent) basis
adaptation (motivating Section 3.1): for a two-mode time-evolving linear PC field
`u_0(t) = \cos(t) e_0`, `u_1(t) = \sin(t) e_0` in `\mathbb{R}`, the 1-mode basis adapted at
`t = 0` is `a^{\mathrm{fixed}} = (1, 0)` and captures variance `\cos^2(t)` (which drops to `0` at
`t = \pi/2`, leaving `100%` error), whereas the time-dependent 1-mode basis
`a(t) = (\cos(t), \sin(t))` captures `100%` of the total variance (`0` error) at every time `t`. -/
theorem timeVarying_vs_fixed_basis_separation :
    let u : ℝ → Fin 2 → ℝ := fun t j ↦ if j = 0 then Real.cos t else Real.sin t
    let aFixed : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let aTime : ℝ → Fin 2 → ℝ := fun t j ↦ if j = 0 then Real.cos t else Real.sin t
    (∀ t, ∑ j : Fin 2, (aTime t j) ^ 2 = 1) ∧
    (∀ t, (∑ j : Fin 2, (u t j) ^ 2) - (∑ j : Fin 2, aTime t j * u t j) ^ 2 = 0) ∧
    (∑ j : Fin 2, (u (Real.pi / 2) j) ^ 2) -
      (∑ j : Fin 2, aFixed j * u (Real.pi / 2) j) ^ 2 = 1 := by
  dsimp only
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · rw [Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ← sq,
      Real.cos_sq_add_sin_sq, one_pow, sub_self]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma twoMode_hilbertKL_eigvals (t : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let u : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ (if j = 0 then Real.cos t else Real.sin t) • e₀
    ∀ (B : HilbertKLBasis u), B.eigval 0 = 1 ∧ B.eigval 1 = 0 := by
  intro e₀ u B
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he0_inner : inner ℝ e₀ e₀ = 1 := by simp [e₀]
  have hnorm_sum : ∑ j : Fin 2, ‖u j‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp only [u, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, norm_smul,
      Real.norm_eq_abs, sq_abs, he0_norm, mul_one]
    exact Real.cos_sq_add_sin_sq t
  have hsum_eig : B.eigval 0 + B.eigval 1 = 1 := by
    have htr := B.sum_norm_sq_eq_sum_eigval
    rw [hnorm_sum, Fin.sum_univ_two] at htr; exact htr.symm
  have hinner_u : ∀ j k : Fin 2,
      inner ℝ (u j) (u k) =
        (if j = 0 then Real.cos t else Real.sin t) *
        (if k = 0 then Real.cos t else Real.sin t) := fun j k ↦ by
    simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real, he0_inner, mul_one]; ring
  let s : Fin 2 → ℝ := fun i ↦ Real.cos t * B.gramVec i 0 + Real.sin t * B.gramVec i 1
  have hsq_eig : ∀ i : Fin 2, B.eigval i ^ 2 = s i ^ 2 := fun i ↦ by
    have hs0 : Real.cos t * s i = B.eigval i * B.gramVec i 0 := by
      have h := B.gram_eig i 0; rw [Fin.sum_univ_two] at h
      simp only [hinner_u, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h
      linear_combination h
    have hs1 : Real.sin t * s i = B.eigval i * B.gramVec i 1 := by
      have h := B.gram_eig i 1; rw [Fin.sum_univ_two] at h
      simp only [hinner_u, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h
      linear_combination h
    have horth := B.gramVec_orthonormal i i; rw [Fin.sum_univ_two] at horth
    simp only [↓reduceIte] at horth
    linear_combination -(B.eigval i ^ 2) * horth + s i ^ 2 * Real.cos_sq_add_sin_sq t -
      (B.eigval i * B.gramVec i 0 + Real.cos t * s i) * hs0 -
      (B.eigval i * B.gramVec i 1 + Real.sin t * s i) * hs1
  have hc00 := B.gramVec_col_orthonormal 0 0
  have hc01 := B.gramVec_col_orthonormal 0 1
  have hc11 := B.gramVec_col_orthonormal 1 1
  rw [Fin.sum_univ_two] at hc00 hc01 hc11
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [↓reduceIte, h01] at hc00 hc01 hc11
  have hs_sum : s 0 ^ 2 + s 1 ^ 2 = 1 := by
    calc
      s 0 ^ 2 + s 1 ^ 2
          = Real.cos t ^ 2 * (B.gramVec 0 0 * B.gramVec 0 0 + B.gramVec 1 0 * B.gramVec 1 0) +
            2 * Real.cos t * Real.sin t *
              (B.gramVec 0 0 * B.gramVec 0 1 + B.gramVec 1 0 * B.gramVec 1 1) +
            Real.sin t ^ 2 * (B.gramVec 0 1 * B.gramVec 0 1 + B.gramVec 1 1 * B.gramVec 1 1) := by
            simp only [s]; ring
      _ = 1 := by rw [hc00, hc01, hc11]; linear_combination Real.cos_sq_add_sin_sq t
  have hsq_sum : B.eigval 0 ^ 2 + B.eigval 1 ^ 2 = 1 := by rw [hsq_eig 0, hsq_eig 1, hs_sum]
  have hnonneg : 0 ≤ B.eigval 1 := B.eigval_nonneg 1
  have hanti : B.eigval 1 ≤ B.eigval 0 := B.eigval_antitone (Fin.zero_le 1)
  have hprod : B.eigval 0 * B.eigval 1 = 0 := by nlinarith
  have he1 : B.eigval 1 = 0 := by nlinarith
  exact ⟨by linarith, he1⟩

/-- **`HilbertKLBasis` Separation Between Time-Varying and Fixed Basis Adaptation**:
for the two-mode time-evolving field `u_0(t) = \cos(t) e_0, u_1(t) = \sin(t) e_0` in
`H = EuclideanSpace ℝ (Fin 1)`:
1. At every time `t` (in particular `t = 0` and `t = \pi / 2`), any `HilbertKLBasis (u t)` has
   `B.eigval 0 = 1`, `B.eigval 1 = 0`, and `0` rank-1 truncation error via
   `B.truncation_energy_eq_tail_sum 1`.
2. For any fixed basis `B₀ : HilbertKLBasis (u 0)` adapted at `t = 0`, evaluating its rank-1
   adaptation weights `B₀.adaptMatrix 0` at `t = \pi / 2` leaves `1` (`100%`) residual error. -/
theorem timeVarying_vs_fixed_basis_separation_hilbertKL :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let u : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun t j ↦ (if j = 0 then Real.cos t else Real.sin t) • e₀
    (∀ t (B : HilbertKLBasis (u t)),
      B.eigval 0 = 1 ∧ B.eigval 1 = 0 ∧
      ∑ j : Fin 2, ‖u t j - ∑ i : Fin 2,
        (if i.val < 1 then Real.sqrt (B.eigval i) * B.adaptMatrix i j else 0) •
          B.eigenfun i‖ ^ 2 = 0) ∧
    (∀ (B₀ : HilbertKLBasis (u 0)),
      ∑ j : Fin 2, ‖u (Real.pi / 2) j‖ ^ 2 = 1 ∧
      ∑ j : Fin 2, ‖u (Real.pi / 2) j - B₀.adaptMatrix 0 j •
        (∑ k : Fin 2, B₀.adaptMatrix 0 k • u (Real.pi / 2) k)‖ ^ 2 = 1) := by
  intro e₀ u
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨fun t B ↦ ?_, fun B₀ ↦ ?_⟩
  · obtain ⟨he0, he1⟩ := twoMode_hilbertKL_eigvals t B
    refine ⟨he0, he1, ?_⟩
    rw [B.truncation_energy_eq_tail_sum 1, Fin.sum_univ_two]; simp [he1]
  · obtain ⟨he0, _⟩ := twoMode_hilbertKL_eigvals 0 B₀
    have hpos0 : 0 < B₀.eigval 0 := by linarith
    have hgram1 : B₀.gramVec 0 1 = 0 := by
      have h := B₀.gram_eig 0 1
      have hu01 : u 0 1 = 0 := by simp [u]
      simp only [hu01, inner_zero_left, zero_mul, Finset.sum_const_zero, he0, one_mul] at h
      exact h.symm
    have hadapt1 : B₀.adaptMatrix 0 1 = 0 := by
      rw [B₀.adaptMatrix_eq_gramVec hpos0 1, hgram1]
    have hu_half0 : u (Real.pi / 2) 0 = 0 := by simp [u]
    have hu_half1 : u (Real.pi / 2) 1 = e₀ := by simp [u]
    have hproj : ∑ k : Fin 2, B₀.adaptMatrix 0 k • u (Real.pi / 2) k = 0 := by
      rw [Fin.sum_univ_two, hu_half0, hu_half1, hadapt1, smul_zero, zero_smul, add_zero]
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_two, hu_half0, hu_half1, norm_zero, he0_norm]; norm_num
    · rw [Fin.sum_univ_two, hproj, smul_zero, smul_zero, sub_zero, sub_zero,
        hu_half0, hu_half1, norm_zero, he0_norm]; norm_num

end Papers.arxiv_2103_03316
