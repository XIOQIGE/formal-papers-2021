module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Kou, Aurelio Hurtado-de-Mendoza,
   Saumitra Joshi, Soledad Le Clainche, Esteban Ferrer, "Eigensolution analysis of immersed
   boundary method based on volume penalization: applications to high-order schemes",
   arXiv:2107.10155 (v1), https://arxiv.org/abs/2107.10155, DOI:
   https://doi.org/10.1016/j.jcp.2021.110817. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2107_10155.FluxReconstruction

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Non-Modal Short-Term Diffusion Analysis and Rayleigh Quotient (`arxiv-2107.10155`)

Formalization of Section 3.2 (Eqs. (16)–(17), ``) of Jiaqing Kou,
Aurelio Hurtado-de-Mendoza, Saumitra Joshi, Soledad Le Clainche, and Esteban Ferrer,
*Eigensolution analysis of immersed boundary method based on volume penalization: applications to
high-order schemes* (`arXiv:2107.10155v1`, `ms.tex`,
lines 235–245).

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_10155`:

* **Non-dimensional convective time and Rayleigh quotient**: `nondimTime`, `physTimeOfNondim`,
  `nondimTime_physTimeOfNondim`, `physTimeOfNondim_nondimTime`, `hasDerivAt_physTimeOfNondim`,
  `complexRayleighQuotient`, `complexRayleighQuotient_re_eq`,
  `complexRayleighQuotient_re_eq_clm_rayleighQuotient`, `complexRayleighQuotient_smul`,
  `complexRayleighQuotient_of_eigenvector`.
* **Short-term diffusion rate (exact Eq. (16) and unscaled Eq. (17))**:
  `shortTermDiffusionExact`, `shortTermDiffusionPaperEq17`, `hasDerivAt_norm_sq_exp_smul_complex`,
  `hasDerivAt_log_norm_exp_smul_complex`, `hasDerivAt_log_norm_nondim`.
* **Modal consistency and diagonal volume-penalization shift**:
  `shortTermDiffusionExact_eq_modal_of_eigenvector`, `shortTermDiffusionExact_degZero_eq`,
  `shortTermDiffusionExact_sub_diagonal`, `shortTermDiffusionExact_sub_diagonal_le`,
  `shortTermDiffusionExact_le_zero_iff`.
* **One-element FR matrix and Eq. (17) scaling discrepancy witness**: `frElemMatrix`,
  `frElemMatrix_zero_upwind`, `shortTermDiffusionExact_eq_ratio_mul_paperEq17`,
  `shortTermDiffusionPaperEq17_eq_exact_iff`, `paperEq17_ne_shortTermDiffusionExact_witness`,
  `witness_nonmodal_transient_growth`.

## Source correspondence

* `ms.tex` (`arXiv:2107.10155v1`, Section 3.2, lines 235–245):
  - Non-dimensional time $\tau^* = t c (P + 1) / h$ (line 240):
    `nondimTime`, `physTimeOfNondim`, `nondimTime_physTimeOfNondim`, `physTimeOfNondim_nondimTime`.
  - Short-term diffusion parameter $\tilde{\omega}^* = (d \log \|u_n\| / d\tau^*)_{\tau^* = 0}$,
    Eq. (16) (line 238): `complexRayleighQuotient`, `shortTermDiffusionExact`,
    `hasDerivAt_norm_sq_exp_smul_complex`, `hasDerivAt_log_norm_exp_smul_complex`,
    `hasDerivAt_log_norm_nondim`.
  - Stability criterion $\tilde{\omega}^* \le 0$ (line 240): `shortTermDiffusionExact_le_zero_iff`.
  - Literal Rayleigh-quotient formula Eq. (17) (``, line 242):
    `shortTermDiffusionPaperEq17`, `shortTermDiffusionExact_eq_ratio_mul_paperEq17`,
    `shortTermDiffusionPaperEq17_eq_exact_iff`.
  - Consistency with von Neumann eigensolution analysis for eigenvectors and for $P = 0$ (line 244):
    `shortTermDiffusionExact_eq_modal_of_eigenvector`, `shortTermDiffusionExact_degZero_eq`.
  - Diagonal volume-penalization damping contribution: `shortTermDiffusionExact_sub_diagonal`,
    `shortTermDiffusionExact_sub_diagonal_le`.
  - Single-element FR upwind witness for the scaling discrepancy: `frElemMatrix`,
    `frElemMatrix_zero_upwind`, `paperEq17_ne_shortTermDiffusionExact_witness`.

## Formalization Notes

* `ms.tex` (`arXiv:2107.10155v1`, Section 3.2, Eq. (17),
  ``, line 242): Under the semi-discrete ODE $d\boldsymbol{u}_n / dt =
  \boldsymbol{M}\boldsymbol{u}_n$ and the non-dimensional time $\tau^* = t c (P + 1) / h$
  (line 240), the chain rule gives
  `shortTermDiffusionExact h c P M u₀ = (h / (c * ((P : ℝ) + 1))) *`
  `(complexRayleighQuotient M u₀).re` for the exact derivative `(d/d\tau^* log ‖u_n‖)_{\tau^* = 0}`
  (`hasDerivAt_log_norm_nondim`). Literal Eq. (17) (`shortTermDiffusionPaperEq17`) writes
  `1 / (P + 1)` in place of `h / (c * (P + 1))`, omitting the factor `h / c`
  (`shortTermDiffusionExact_eq_ratio_mul_paperEq17`). Thus Eq. (17) agrees with the exact
  derivative if and only if `h = c` or the real part of the Rayleigh quotient vanishes
  (`shortTermDiffusionPaperEq17_eq_exact_iff`). For the paper's `P = 0` upwind FR setup
  (`c = 1`, `N = 40`, `h = 2 / 40 = 0.05`, `k h = \pi`), the exact short-term diffusion rate is
  `-2` (matching the `P = 0` von Neumann modified wavenumber), whereas literal Eq. (17) yields
  `-40` (`paperEq17_ne_shortTermDiffusionExact_witness`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2107_10155

/-! ### 1. Non-Dimensional Time and Complex Rayleigh Quotient -/

section NondimTimeAndRayleigh

/-- Non-dimensional convective time per degree of freedom `τ* = t * c * (P + 1) / h`. -/
noncomputable def nondimTime (h c : ℝ) (P : ℕ) (t : ℝ) : ℝ :=
  t * c * ((P : ℝ) + 1) / h

/-- Definitional equality for `nondimTime`. -/
theorem nondimTime_def (h c : ℝ) (P : ℕ) :
    nondimTime h c P = fun t ↦ t * c * ((P : ℝ) + 1) / h := rfl

/-- Pointwise evaluation formula for `nondimTime`. -/
@[simp, grind =]
theorem nondimTime_apply (h c : ℝ) (P : ℕ) (t : ℝ) :
    nondimTime h c P t = t * c * ((P : ℝ) + 1) / h := rfl

/-- Physical time `t = (h / (c * (P + 1))) * τ*` recovered from non-dimensional time `τ*`. -/
noncomputable def physTimeOfNondim (h c : ℝ) (P : ℕ) (tauStar : ℝ) : ℝ :=
  h / (c * ((P : ℝ) + 1)) * tauStar

/-- Definitional equality for `physTimeOfNondim`. -/
theorem physTimeOfNondim_def (h c : ℝ) (P : ℕ) :
    physTimeOfNondim h c P = fun tauStar ↦ h / (c * ((P : ℝ) + 1)) * tauStar := rfl

/-- Pointwise evaluation formula for `physTimeOfNondim`. -/
@[simp, grind =]
theorem physTimeOfNondim_apply (h c : ℝ) (P : ℕ) (tauStar : ℝ) :
    physTimeOfNondim h c P tauStar = h / (c * ((P : ℝ) + 1)) * tauStar := rfl

/-- Converting from non-dimensional time to physical time and back recovers `tauStar` whenever
`h ≠ 0` and `c ≠ 0`. -/
theorem nondimTime_physTimeOfNondim {h c : ℝ} (hh : h ≠ 0) (hc : c ≠ 0) (P : ℕ)
    (tauStar : ℝ) :
    nondimTime h c P (physTimeOfNondim h c P tauStar) = tauStar := by
  rw [nondimTime_apply, physTimeOfNondim_apply]
  have hP : (P : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hh, hc, hP]

/-- Converting from physical time to non-dimensional time and back recovers `t` whenever
`h ≠ 0` and `c ≠ 0`. -/
theorem physTimeOfNondim_nondimTime {h c : ℝ} (hh : h ≠ 0) (hc : c ≠ 0) (P : ℕ) (t : ℝ) :
    physTimeOfNondim h c P (nondimTime h c P t) = t := by
  rw [physTimeOfNondim_apply, nondimTime_apply]
  have hP : (P : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hh, hc, hP]

/-- Analytic derivative of `physTimeOfNondim h c P` with respect to `τ*`. -/
theorem hasDerivAt_physTimeOfNondim (h c : ℝ) (P : ℕ) (tauStar : ℝ) :
    HasDerivAt (physTimeOfNondim h c P) (h / (c * ((P : ℝ) + 1))) tauStar := by
  rw [physTimeOfNondim_def]
  simpa using (hasDerivAt_id tauStar).const_mul (h / (c * ((P : ℝ) + 1)))

/-- Complex Rayleigh quotient `⟪u, M u⟫_ℂ / ⟪u, u⟫_ℂ` of a complex square matrix `M` at `u`. -/
noncomputable def complexRayleighQuotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) : ℂ :=
  ⟪u, M.toEuclideanLin u⟫_ℂ / ⟪u, u⟫_ℂ

/-- Definitional equality for `complexRayleighQuotient`. -/
theorem complexRayleighQuotient_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    complexRayleighQuotient M = fun u ↦ ⟪u, M.toEuclideanLin u⟫_ℂ / ⟪u, u⟫_ℂ := rfl

/-- Pointwise evaluation formula for `complexRayleighQuotient`. -/
@[simp, grind =]
theorem complexRayleighQuotient_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    complexRayleighQuotient M u = ⟪u, M.toEuclideanLin u⟫_ℂ / ⟪u, u⟫_ℂ := rfl

/-- Real part of `complexRayleighQuotient M u` equals `Re ⟪u, M u⟫_ℂ / ‖u‖ ^ 2`. -/
theorem complexRayleighQuotient_re_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    (complexRayleighQuotient M u).re = (⟪u, M.toEuclideanLin u⟫_ℂ).re / ‖u‖ ^ 2 := by
  rw [complexRayleighQuotient_apply, ← inner_self_ofReal_re (𝕜 := ℂ) u,
    ← norm_sq_eq_re_inner (𝕜 := ℂ) u, ← RCLike.re_eq_complex_re,
    RCLike.div_re_ofReal, RCLike.re_eq_complex_re]

/-- Compatibility with Mathlib's `ContinuousLinearMap.rayleighQuotient`: the real part of
`complexRayleighQuotient M u` coincides with
`(Matrix.toEuclideanCLM (𝕜 := ℂ) M).rayleighQuotient u`. -/
theorem complexRayleighQuotient_re_eq_clm_rayleighQuotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (u : EuclideanSpace ℂ ι) :
    (complexRayleighQuotient M u).re =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) M).rayleighQuotient u := by
  rw [complexRayleighQuotient_re_eq, ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_eq_complex_re,
    ← inner_conj_symm, Complex.conj_re]
  rfl

/-- Scale invariance of `complexRayleighQuotient` under a nonzero complex scalar multiple. -/
theorem complexRayleighQuotient_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {a : ℂ} (ha : a ≠ 0) (u : EuclideanSpace ℂ ι) :
    complexRayleighQuotient M (a • u) = complexRayleighQuotient M u := by
  simp only [complexRayleighQuotient_apply, map_smul, inner_smul_left, inner_smul_right]
  have hmul : a * (starRingEnd ℂ) a ≠ 0 := mul_ne_zero ha ((map_ne_zero (starRingEnd ℂ)).mpr ha)
  rw [← mul_assoc a ((starRingEnd ℂ) a) _, ← mul_assoc a ((starRingEnd ℂ) a) _,
    mul_div_mul_left _ _ hmul]

/-- At any nonzero eigenvector `v` of `M` with eigenvalue `lam`, `complexRayleighQuotient M v`
equals `lam`. -/
theorem complexRayleighQuotient_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) {lam : ℂ}
    (hEig : M *ᵥ v.ofLp = lam • v.ofLp) :
    complexRayleighQuotient M v = lam := by
  have hlin : M.toEuclideanLin v = lam • v := by
    apply PiLp.ext
    intro i
    change (M *ᵥ v.ofLp) i = (lam • v) i
    rw [hEig]
    rfl
  have hnorm : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  rw [complexRayleighQuotient_apply, hlin, inner_smul_right, mul_div_cancel_right₀ _ hnorm]

/-- Exact short-term diffusion rate `(h / (c * (P + 1))) * Re(⟪u₀, M u₀⟫_ℂ / ⟪u₀, u₀⟫_ℂ)`
corresponding to `(d / dτ* log ‖u(τ*)‖)|_{τ*=0}` for `du/dt = M u`. -/
noncomputable def shortTermDiffusionExact {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h c : ℝ) (P : ℕ) (M : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) : ℝ :=
  (h / (c * ((P : ℝ) + 1))) * (complexRayleighQuotient M u₀).re

/-- Definitional equality for `shortTermDiffusionExact`. -/
theorem shortTermDiffusionExact_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h c : ℝ) (P : ℕ) (M : Matrix ι ι ℂ) :
    shortTermDiffusionExact h c P M =
      fun u₀ ↦ (h / (c * ((P : ℝ) + 1))) * (complexRayleighQuotient M u₀).re := rfl

/-- Pointwise evaluation formula for `shortTermDiffusionExact`. -/
@[simp, grind =]
theorem shortTermDiffusionExact_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h c : ℝ) (P : ℕ) (M : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) :
    shortTermDiffusionExact h c P M u₀ =
      (h / (c * ((P : ℝ) + 1))) * (complexRayleighQuotient M u₀).re := rfl

/-- Unscaled Rayleigh-quotient formula `(1 / (P + 1)) * Re(⟪u₀, M u₀⟫_ℂ / ⟪u₀, u₀⟫_ℂ)`
omitting the physical-to-nondimensional factor `h / c`. -/
noncomputable def shortTermDiffusionPaperEq17 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℕ) (M : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) : ℝ :=
  (1 / ((P : ℝ) + 1)) * (complexRayleighQuotient M u₀).re

/-- Definitional equality for `shortTermDiffusionPaperEq17`. -/
theorem shortTermDiffusionPaperEq17_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℕ) (M : Matrix ι ι ℂ) :
    shortTermDiffusionPaperEq17 P M =
      fun u₀ ↦ (1 / ((P : ℝ) + 1)) * (complexRayleighQuotient M u₀).re := rfl

/-- Pointwise evaluation formula for `shortTermDiffusionPaperEq17`. -/
@[simp, grind =]
theorem shortTermDiffusionPaperEq17_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ℕ) (M : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) :
    shortTermDiffusionPaperEq17 P M u₀ =
      (1 / ((P : ℝ) + 1)) * (complexRayleighQuotient M u₀).re := rfl

end NondimTimeAndRayleigh

/-! ### 2. Derivative of the Matrix Exponential Norm and Short-Term Diffusion Rate -/

section MatrixExponentialDerivative

private lemma toEuclideanCLM_exp_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℂ) M) := by
  have h1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • M ^ k) (NormedSpace.exp M) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M
  have h2 := h1.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAddMonoidHom
    (Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℂ))
  refine (h2.congr_fun fun k ↦ ?_).unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) _)
  change (k.factorial⁻¹ : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) M ^ k =
    Matrix.toEuclideanCLM (𝕜 := ℂ) ((k.factorial⁻¹ : ℂ) • M ^ k)
  rw [map_smul, map_pow]

private lemma toEuclideanCLM_exp_smul_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂ) (M : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (z • M)) =
      NormedSpace.exp (z • Matrix.toEuclideanCLM (𝕜 := ℂ) M) := by
  rw [toEuclideanCLM_exp_complex, map_smul]

/-- Time derivative of the squared `L²` norm `s ↦ ‖exp(s M) u₀‖^2` for any complex matrix `M`
and initial vector `u₀`. -/
theorem hasDerivAt_norm_sq_exp_smul_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ ‖(NormedSpace.exp ((s : ℂ) • M)).toEuclideanLin u₀‖ ^ 2)
      (2 * (⟪(NormedSpace.exp ((t : ℂ) • M)).toEuclideanLin u₀,
        M.toEuclideanLin ((NormedSpace.exp ((t : ℂ) • M)).toEuclideanLin u₀)⟫_ℂ).re)
      t := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) M
  let w : ℝ → EuclideanSpace ℂ ι := fun s ↦ NormedSpace.exp ((s : ℂ) • L) u₀
  have hw_eq : ∀ s : ℝ, (NormedSpace.exp ((s : ℂ) • M)).toEuclideanLin u₀ = w s := fun s ↦ by
    change Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((s : ℂ) • M)) u₀ = _
    rw [toEuclideanCLM_exp_smul_complex]
  have hCLM_c :
      HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • L))
        (L * NormedSpace.exp ((t : ℂ) • L)) (t : ℂ) :=
    hasDerivAt_exp_smul_const' L (t : ℂ)
  have hw_c :
      HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • L) u₀)
        (L (NormedSpace.exp ((t : ℂ) • L) u₀)) (t : ℂ) := by
    have h1 := hCLM_c.clm_apply (hasDerivAt_const (t : ℂ) u₀)
    rw [ContinuousLinearMap.mul_def] at h1
    simpa [ContinuousLinearMap.comp_apply] using h1
  have hcoord_c : ∀ i : ι,
      HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • L) u₀ i) (L (w t) i) (t : ℂ) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt.comp_hasDerivAt (t : ℂ) hw_c
  have hterm : ∀ i : ι,
      HasDerivAt (fun s : ℝ ↦ (w s i).re ^ 2 + (w s i).im ^ 2)
        (2 * (w t i).re * (L (w t) i).re + 2 * (w t i).im * (L (w t) i).im) t := fun i ↦ by
    have hcoord_r : HasDerivAt (fun s : ℝ ↦ w s i) (L (w t) i) t :=
      (hcoord_c i).comp_ofReal
    have hre : HasDerivAt (fun s : ℝ ↦ (w s i).re) (L (w t) i).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcoord_r
    have him : HasDerivAt (fun s : ℝ ↦ (w s i).im) (L (w t) i).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcoord_r
    simpa [mul_assoc] using (hre.fun_pow 2).fun_add (him.fun_pow 2)
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ i : ι, ((w s i).re ^ 2 + (w s i).im ^ 2))
        (∑ i : ι, (2 * (w t i).re * (L (w t) i).re + 2 * (w t i).im * (L (w t) i).im)) t :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hnorm_fun :
      (fun s : ℝ ↦ ‖(NormedSpace.exp ((s : ℂ) • M)).toEuclideanLin u₀‖ ^ 2) =
        fun s : ℝ ↦ ∑ i : ι, ((w s i).re ^ 2 + (w s i).im ^ 2) := by
    ext s
    rw [hw_eq s, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have hderiv_eq :
      (∑ i : ι, (2 * (w t i).re * (L (w t) i).re + 2 * (w t i).im * (L (w t) i).im)) =
        2 * (⟪(NormedSpace.exp ((t : ℂ) • M)).toEuclideanLin u₀,
          M.toEuclideanLin ((NormedSpace.exp ((t : ℂ) • M)).toEuclideanLin u₀)⟫_ℂ).re := by
    rw [hw_eq t, PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hLwt : M.toEuclideanLin (w t) = L (w t) := rfl
    rw [hLwt, RCLike.inner_apply]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hnorm_fun, ← hderiv_eq]
  exact hsum

/-- Derivative at `t = 0` of `s ↦ Real.log ‖exp(s M) u₀‖` for any nonzero `u₀`. -/
theorem hasDerivAt_log_norm_exp_smul_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) {u₀ : EuclideanSpace ℂ ι} (hu₀ : u₀ ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦ Real.log ‖(NormedSpace.exp ((s : ℂ) • M)).toEuclideanLin u₀‖)
      (complexRayleighQuotient M u₀).re
      0 := by
  have hw0 : (NormedSpace.exp (((0 : ℝ) : ℂ) • M)).toEuclideanLin u₀ = u₀ := by
    simp [Matrix.toEuclideanLin]
  have hsq_pos : ‖(NormedSpace.exp (((0 : ℝ) : ℂ) • M)).toEuclideanLin u₀‖ ^ 2 ≠ 0 := by
    rw [hw0]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₀)
  have hlog_sq :
      HasDerivAt (fun s : ℝ ↦ Real.log (‖(NormedSpace.exp ((s : ℂ) • M)).toEuclideanLin u₀‖ ^ 2))
        ((2 * (⟪u₀, M.toEuclideanLin u₀⟫_ℂ).re) / ‖u₀‖ ^ 2) 0 := by
    have hd := (hasDerivAt_norm_sq_exp_smul_complex M u₀ 0).log hsq_pos
    simpa only [hw0] using hd
  have hlog_half := hlog_sq.const_mul (1 / 2 : ℝ)
  have hfn :
      (fun s : ℝ ↦ (1 / 2 : ℝ) *
        Real.log (‖(NormedSpace.exp ((s : ℂ) • M)).toEuclideanLin u₀‖ ^ 2)) =
        fun s : ℝ ↦ Real.log ‖(NormedSpace.exp ((s : ℂ) • M)).toEuclideanLin u₀‖ := by
    ext s
    rw [Real.log_pow]
    norm_num
    ring
  rw [hfn] at hlog_half
  refine hlog_half.congr_deriv ?_
  rw [complexRayleighQuotient_re_eq]
  ring

/-- Derivative with respect to non-dimensional time `τ*` at `τ* = 0` of
`τ* ↦ Real.log ‖exp((physTimeOfNondim h c P τ*) M) u₀‖` equals `shortTermDiffusionExact h c P M u₀`
for every nonzero initial vector `u₀`. -/
theorem hasDerivAt_log_norm_nondim {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h c : ℝ) (P : ℕ) (M : Matrix ι ι ℂ) {u₀ : EuclideanSpace ℂ ι} (hu₀ : u₀ ≠ 0) :
    HasDerivAt
      (fun tauStar : ℝ ↦
        Real.log ‖(NormedSpace.exp ((physTimeOfNondim h c P tauStar : ℂ) • M)).toEuclideanLin u₀‖)
      (shortTermDiffusionExact h c P M u₀)
      0 := by
  have hcomp :=
    (hasDerivAt_log_norm_exp_smul_complex M hu₀).comp_of_eq 0
      (hasDerivAt_physTimeOfNondim h c P 0) (by simp)
  refine hcomp.congr_deriv ?_
  rw [shortTermDiffusionExact_apply, mul_comm]

/-- For positive element size `h > 0` and positive wave speed `c > 0`, the short-term stability
condition `shortTermDiffusionExact h c P M u₀ ≤ 0` is equivalent to nonpositivity of the quadratic
form real part `Re ⟪u₀, M u₀⟫_ℂ ≤ 0`. -/
theorem shortTermDiffusionExact_le_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (P : ℕ) (M : Matrix ι ι ℂ)
    {u₀ : EuclideanSpace ℂ ι} (hu₀ : u₀ ≠ 0) :
    shortTermDiffusionExact h c P M u₀ ≤ 0 ↔ (⟪u₀, M.toEuclideanLin u₀⟫_ℂ).re ≤ 0 := by
  have hfac : 0 < h / (c * ((P : ℝ) + 1)) := div_pos hh (mul_pos hc (by positivity))
  have hnorm : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
  rw [shortTermDiffusionExact_apply, complexRayleighQuotient_re_eq, mul_nonpos_iff]
  constructor
  · rintro (⟨_, hdiv⟩ | ⟨hle, _⟩)
    · rcases div_nonpos_iff.mp hdiv with ⟨_, hden⟩ | ⟨hre, _⟩
      · linarith
      · exact hre
    · linarith
  · intro hre
    exact Or.inl ⟨hfac.le, div_nonpos_of_nonpos_of_nonneg hre hnorm.le⟩

end MatrixExponentialDerivative

/-! ### 3. Modal Consistency and Diagonal Volume-Penalization Shift -/

section ModalConsistencyAndDiagonal

/-- When the initial condition `v ≠ 0` is an eigenvector of `M` with eigenvalue
`lam = -i c k*` (`c ≠ 0`), `shortTermDiffusionExact` reduces to the modal dissipation
`Im(k*) * h / (P + 1)`. -/
theorem shortTermDiffusionExact_eq_modal_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ℝ) {c : ℝ} (hc : c ≠ 0) (P : ℕ) (M : Matrix ι ι ℂ)
    {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) {lam kStar : ℂ}
    (hEig : M *ᵥ v.ofLp = lam • v.ofLp)
    (hLam : lam = -Complex.I * (c : ℂ) * kStar) :
    shortTermDiffusionExact h c P M v = kStar.im * h / ((P : ℝ) + 1) := by
  rw [shortTermDiffusionExact_apply, complexRayleighQuotient_of_eigenvector M hv hEig, hLam]
  have hre : (-Complex.I * (c : ℂ) * kStar).re = c * kStar.im := by
    simp [Complex.mul_re]
  rw [hre]
  have hP : (P : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hc, hP]

/-- At polynomial degree `P = 0` (`ι = Fin 1`), `shortTermDiffusionExact` is independent of the
nonzero initial vector `u₀` and equals `Re(M 0 0) * h / c`. -/
theorem shortTermDiffusionExact_degZero_eq (h c : ℝ)
    (M : Matrix (Fin 1) (Fin 1) ℂ) {u₀ : EuclideanSpace ℂ (Fin 1)} (hu₀ : u₀ ≠ 0) :
    shortTermDiffusionExact h c 0 M u₀ = (M 0 0).re * h / c := by
  have heig : M *ᵥ u₀.ofLp = M 0 0 • u₀.ofLp := by
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  rw [shortTermDiffusionExact_apply, complexRayleighQuotient_of_eigenvector M hu₀ heig]
  norm_num
  ring

/-- Subtracting a real diagonal volume-penalization term `diag(d)` shifts
`shortTermDiffusionExact` downward by `(h / (c * (P + 1))) * (∑ i, d i * ‖u₀ i‖^2) / ‖u₀‖^2`. -/
theorem shortTermDiffusionExact_sub_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h c : ℝ) (P : ℕ) (M : Matrix ι ι ℂ) (d : ι → ℝ) (u₀ : EuclideanSpace ℂ ι) :
    shortTermDiffusionExact h c P (M - Matrix.diagonal (fun i ↦ (d i : ℂ))) u₀ =
      shortTermDiffusionExact h c P M u₀ -
        (h / (c * ((P : ℝ) + 1))) * ((∑ i, d i * ‖u₀ i‖ ^ 2) / ‖u₀‖ ^ 2) := by
  have hdiag :
      (⟪u₀, (Matrix.diagonal fun i ↦ (d i : ℂ)).toEuclideanLin u₀⟫_ℂ).re =
        ∑ i, d i * ‖u₀ i‖ ^ 2 := by
    have htau := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℂ) d u₀
    rw [RCLike.re_eq_complex_re, ← inner_conj_symm, Complex.conj_re] at htau
    change (⟪u₀, (Matrix.diagonal fun i ↦ (d i : ℂ)).toEuclideanLin u₀⟫_ℂ).re =
      ∑ i, ‖u₀ i‖ ^ 2 * d i at htau
    rw [htau]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hsub :
      (⟪u₀, (M - Matrix.diagonal fun i ↦ (d i : ℂ)).toEuclideanLin u₀⟫_ℂ).re =
        (⟪u₀, M.toEuclideanLin u₀⟫_ℂ).re - ∑ i, d i * ‖u₀ i‖ ^ 2 := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re, hdiag]
  rw [shortTermDiffusionExact_apply, complexRayleighQuotient_re_eq, hsub, sub_div, mul_sub,
    ← complexRayleighQuotient_re_eq, ← shortTermDiffusionExact_apply]

/-- A nonnegative real diagonal penalty decreases `shortTermDiffusionExact` when `0 < h`, `0 < c`,
and `u₀ ≠ 0`. -/
theorem shortTermDiffusionExact_sub_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h c : ℝ} (hh : 0 < h) (hc : 0 < c) (P : ℕ) (M : Matrix ι ι ℂ) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) {u₀ : EuclideanSpace ℂ ι} (hu₀ : u₀ ≠ 0) :
    shortTermDiffusionExact h c P (M - Matrix.diagonal (fun i ↦ (d i : ℂ))) u₀ ≤
      shortTermDiffusionExact h c P M u₀ := by
  rw [shortTermDiffusionExact_sub_diagonal]
  have hfac : 0 ≤ h / (c * ((P : ℝ) + 1)) := div_nonneg hh.le (mul_pos hc (by positivity)).le
  have hnum : 0 ≤ ∑ i, d i * ‖u₀ i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)
  have hden : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀)
  exact sub_le_self _ (mul_nonneg hfac (div_nonneg hnum hden.le))

end ModalConsistencyAndDiagonal

/-! ### 4. Single-Element FR Matrix and Eq. (17) Discrepancy Witness -/

section ElemMatrixAndErratum

/-- Single-element semi-discrete Bloch operator
`exp(-i k h) • L + C + exp(i k h) • R` assembled from real FR local matrices `(L, C, R)`. -/
noncomputable def frElemMatrix {P : ℕ} (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ)
    (h k : ℝ) : Matrix (Fin (P + 1)) (Fin (P + 1)) ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (h : ℂ)) • L.map Complex.ofReal +
    C.map Complex.ofReal +
    Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) • R.map Complex.ofReal

/-- Definitional equality for `frElemMatrix`. -/
theorem frElemMatrix_def {P : ℕ} (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ) :
    frElemMatrix L C R = fun (h k : ℝ) ↦
      Complex.exp (-Complex.I * (k : ℂ) * (h : ℂ)) • L.map Complex.ofReal +
        C.map Complex.ofReal +
        Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) • R.map Complex.ofReal := rfl

/-- Entrywise evaluation formula for `frElemMatrix`. -/
@[simp, grind =]
theorem frElemMatrix_apply {P : ℕ} (L C R : Matrix (Fin (P + 1)) (Fin (P + 1)) ℝ)
    (h k : ℝ) (i j : Fin (P + 1)) :
    frElemMatrix L C R h k i j =
      Complex.exp (-Complex.I * (k : ℂ) * (h : ℂ)) * (L i j : ℂ) +
        (C i j : ℂ) +
        Complex.exp (Complex.I * (k : ℂ) * (h : ℂ)) * (R i j : ℂ) := by
  rw [frElemMatrix_def]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply]

/-- Exact relationship between `shortTermDiffusionExact` and `shortTermDiffusionPaperEq17`:
`shortTermDiffusionExact h c P M u₀ = (h / c) * shortTermDiffusionPaperEq17 P M u₀`. -/
theorem shortTermDiffusionExact_eq_ratio_mul_paperEq17 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h c : ℝ) (P : ℕ) (M : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) :
    shortTermDiffusionExact h c P M u₀ =
      (h / c) * shortTermDiffusionPaperEq17 P M u₀ := by
  rw [shortTermDiffusionExact_apply, shortTermDiffusionPaperEq17_apply, div_mul_eq_div_div]
  ring

/-- For `c ≠ 0`, `shortTermDiffusionPaperEq17 P M u₀` equals `shortTermDiffusionExact h c P M u₀`
if and only if `h = c` or `(complexRayleighQuotient M u₀).re = 0`. -/
theorem shortTermDiffusionPaperEq17_eq_exact_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {h c : ℝ} (hc : c ≠ 0) (P : ℕ) (M : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) :
    shortTermDiffusionPaperEq17 P M u₀ = shortTermDiffusionExact h c P M u₀ ↔
      h = c ∨ (complexRayleighQuotient M u₀).re = 0 := by
  rw [shortTermDiffusionExact_eq_ratio_mul_paperEq17, shortTermDiffusionPaperEq17_apply]
  have hP : (1 / ((P : ℝ) + 1)) ≠ 0 := by positivity
  constructor
  · intro heq
    have hmul : (1 - h / c) * ((1 / ((P : ℝ) + 1)) * (complexRayleighQuotient M u₀).re) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with hhc | hrest
    · left
      have h1 : h / c = 1 := by linarith
      exact (div_eq_one_iff_eq hc).mp h1
    · right
      exact (mul_eq_zero.mp hrest).resolve_left hP
  · rintro (rfl | hre)
    · rw [div_self hc, one_mul]
    · rw [hre, mul_zero, mul_zero]

/-- For the `P = 0` upwind FR discretization (`lam = 1`, `0 ≤ c`) on Gauss solution nodes,
`frElemMatrix` reduces to the `1 × 1` matrix with entry `(c / h) * (exp(-i k h) - 1)`. -/
theorem frElemMatrix_zero_upwind (h : ℝ) {c : ℝ} (hc : 0 ≤ c) (k : ℝ) :
    frElemMatrix
        (frLocalL h
          (radauLeftPoly 0) c 1
          (gaussSolutionNodes 0))
        (frLocalC h
          (radauLeftPoly 0)
          (radauRightPoly 0) c 1
          (gaussSolutionNodes 0))
        (frLocalR h
          (radauRightPoly 0) c 1
          (gaussSolutionNodes 0))
        h k =
      Matrix.of (fun _ _ : Fin 1 ↦
        ((c / h : ℝ) : ℂ) * (Complex.exp (-Complex.I * (k : ℂ) * (h : ℂ)) - 1)) := by
  ext i j
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 0 := Fin.ext (by omega)
  subst hi hj
  rw [frElemMatrix_apply,
    frLocalL_zero_upwind h hc,
    frLocalC_zero_upwind h hc,
    frLocalR_eq_zero_of_upwind h _ hc _,
    Matrix.zero_apply, Matrix.of_apply]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_neg]
  ring

/-- Concrete FR discrepancy witness: for the `P = 0` upwind FR scheme with `c = 1`, `h = 2 / 40`
(`N = 40` elements on `[-1, 1]`), wavenumber `k = π / h` (`k * h = π`), and nonzero initial vector
`u₀ = EuclideanSpace.single 0 1`, the exact derivative of `τ* ↦ log ‖u(τ*)‖` at `τ* = 0` equals
`-2` (`shortTermDiffusionExact h 1 0 M u₀ = -2`), whereas the unscaled Rayleigh-quotient expression
`shortTermDiffusionPaperEq17 0 M u₀` evaluates to `-40`, so the two disagree. -/
theorem paperEq17_ne_shortTermDiffusionExact_witness :
    let h : ℝ := 2 / 40
    let k : ℝ := Real.pi / h
    let M : Matrix (Fin 1) (Fin 1) ℂ :=
      frElemMatrix
        (frLocalL h
          (radauLeftPoly 0) 1 1
          (gaussSolutionNodes 0))
        (frLocalC h
          (radauLeftPoly 0)
          (radauRightPoly 0) 1 1
          (gaussSolutionNodes 0))
        (frLocalR h
          (radauRightPoly 0) 1 1
          (gaussSolutionNodes 0))
        h k
    let u₀ : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
    u₀ ≠ 0 ∧
      HasDerivAt
        (fun tauStar : ℝ ↦
          Real.log ‖(NormedSpace.exp ((physTimeOfNondim h 1 0 tauStar : ℂ) • M)).toEuclideanLin u₀‖)
        (-2) 0 ∧
      shortTermDiffusionExact h 1 0 M u₀ = -2 ∧
      shortTermDiffusionPaperEq17 0 M u₀ = -40 ∧
      shortTermDiffusionPaperEq17 0 M u₀ ≠ shortTermDiffusionExact h 1 0 M u₀ := by
  intro h k M u₀
  have hh : h ≠ 0 := by norm_num [h]
  have hu₀ : u₀ ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) h0
    simp [u₀] at h00
  have hM :
      M = Matrix.of (fun _ _ : Fin 1 ↦
        ((1 / h : ℝ) : ℂ) * (Complex.exp (-Complex.I * (k : ℂ) * (h : ℂ)) - 1)) :=
    frElemMatrix_zero_upwind h zero_le_one k
  have hexp_arg : -Complex.I * (k : ℂ) * (h : ℂ) = -(Real.pi * Complex.I) := by
    have hkh : k * h = Real.pi := by simp [k, hh]
    have hkhC : (k : ℂ) * (h : ℂ) = (Real.pi : ℂ) := by exact_mod_cast hkh
    calc
      -Complex.I * (k : ℂ) * (h : ℂ) = -Complex.I * ((k : ℂ) * (h : ℂ)) := by ring
      _ = -Complex.I * (Real.pi : ℂ) := by rw [hkhC]
      _ = -(Real.pi * Complex.I) := by ring
  have hM00 : M 0 0 = (-40 : ℂ) := by
    rw [hM, Matrix.of_apply, hexp_arg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num [h]
  have hexact : shortTermDiffusionExact h 1 0 M u₀ = -2 := by
    rw [shortTermDiffusionExact_degZero_eq h 1 M hu₀, hM00]
    norm_num [h]
  have hp17 : shortTermDiffusionPaperEq17 0 M u₀ = -40 := by
    have hrel := shortTermDiffusionExact_eq_ratio_mul_paperEq17 h 1 0 M u₀
    rw [hexact] at hrel
    linarith [show h = 1 / 20 by norm_num [h]]
  have hd :
      HasDerivAt
        (fun tauStar : ℝ ↦
          Real.log ‖(NormedSpace.exp ((physTimeOfNondim h 1 0 tauStar : ℂ) • M)).toEuclideanLin u₀‖)
        (-2) 0 := by
    simpa only [hexact] using hasDerivAt_log_norm_nondim h 1 0 M hu₀
  refine ⟨hu₀, hd, hexact, hp17, ?_⟩
  rw [hp17, hexact]
  norm_num

/-- Non-modal transient-growth witness (`P = 1` / `Fin 2`): for the upper-triangular matrix
`M = diag(-1, -1) + 4 e₀₁`, both eigenvalues equal `-1 < 0`, yet at `u₀ = !₂[1, 1]` the
short-term diffusion rate is positive (`1 > 0`), showing that non-modal growth can occur initially
even when all eigenmodes decay. -/
theorem witness_nonmodal_transient_growth :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (-1 : ℂ) else if i < j then 4 else 0)
    let u₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    u₀ ≠ 0 ∧
      HasDerivAt
        (fun tauStar : ℝ ↦
          Real.log ‖(NormedSpace.exp ((physTimeOfNondim 1 1 0 tauStar : ℂ) • M)).toEuclideanLin u₀‖)
        1 0 ∧
      0 < shortTermDiffusionExact 1 1 0 M u₀ := by
  intro M u₀
  have hu₀ : u₀ ≠ 0 := by
    intro h0
    have h00 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
    simp [u₀] at h00
  have hinner : (⟪u₀, M.toEuclideanLin u₀⟫_ℂ).re = 2 := by
    simp only [u₀, M, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply]
    norm_num
  have hnorm : ‖u₀‖ ^ 2 = 2 := by
    simp only [u₀, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hexact : shortTermDiffusionExact 1 1 0 M u₀ = 1 := by
    rw [shortTermDiffusionExact_apply, complexRayleighQuotient_re_eq, hinner, hnorm]
    norm_num
  have hd :
      HasDerivAt
        (fun tauStar : ℝ ↦
          Real.log ‖(NormedSpace.exp ((physTimeOfNondim 1 1 0 tauStar : ℂ) • M)).toEuclideanLin u₀‖)
        1 0 := by
    simpa only [hexact] using hasDerivAt_log_norm_nondim 1 1 0 M hu₀
  refine ⟨hu₀, hd, ?_⟩
  linarith [hexact]

end ElemMatrixAndErratum

end Papers.arxiv_2107_10155
