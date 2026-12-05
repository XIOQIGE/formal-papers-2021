module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Breda, Simone De Reggi, Francesca
   Scarabel, Rossana Vermiglio, and Jianhong Wu, "Bivariate collocation for computing R_0 in
   epidemic models with two structures", arXiv:2109.03206v1 (2021-09-07),
   https://arxiv.org/abs/2109.03206. Original paper copyright (c) 2021 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2109_03206.AgeImmunityNGO

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spectral Radius $R_0 = k(\beta \bar s)$ and Analytical Examples for the Age-Immunity Model

This module formalizes the explicit rank-one eigenpair characterization, uniqueness of the nonzero
eigenvalue, spectral radius formula $R_0 = k(\beta \bar s)$, strict positivity criterion from
Section 5.3 (`\eqref{kbsbar}`, lines 619–628), and the closed-form and positivity analyses for
Examples 6 and 7 from Section 5.4 (`\label{s_ai_tests}`, lines 629–655) of Dimitri Breda, Simone
De Reggi, Francesca Scarabel, Rossana Vermiglio, and Jianhong Wu, *Bivariate collocation for
computing $R_0$ in epidemic models with two structures* (`arXiv:2109.03206v1`).

## Main declarations

- **Explicit eigenvalue, uniqueness, $R_0 = k(\beta \bar s)$, and positivity**:
  `ageImmunityNGO_eigenfun`, `ageImmunityNGOCLM_eigenfun`, `ageImmunityNGO_eigenpair_unique`,
  `basicReprodNum_ageImmunityNGOCLM`, `ageImmunityInfectivityFunctional_pos`.
- **Examples 6 and 7 (`\label{s_ai_tests}`)**: `example6R0`, `example6Eigenfun`,
  `ageImmunityMortalityInv_example6`, `example6_r0_eq`, `example6R0_bounds`,
  `example6_genEigen`, `example7R0`, `example7R0_pos`.

## Source correspondence

- `R02_CAMWA.tex` (`arXiv:2109.03206v1`):
  - Equation `\eqref{kbsbar}` (lines 619–627): `ageImmunityNGO_eigenfun`,
    `ageImmunityNGOCLM_eigenfun`, `ageImmunityNGO_eigenpair_unique`,
    `basicReprodNum_ageImmunityNGOCLM`, `ageImmunityInfectivityFunctional_pos`.
  - Section 5.4 (`\label{s_ai_tests}`, lines 629–655): `example6R0`, `example6Eigenfun`,
    `ageImmunityMortalityInv_example6`, `example6_r0_eq`, `example6R0_bounds`,
    `example6_genEigen`, `example7R0`, `example7R0_pos`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2109_03206

/-! ### 4. Explicit Eigenvalue, Uniqueness, $R_0 = k(\beta \bar s)$, and Positivity -/

section EigenvalueR0

/-- **Equation `\eqref{kbsbar}` (pointwise eigenfunction identity)**:
$\psi(a, w) = \beta(w)\bar s(a, w)$ is an eigenfunction of $BM^{-1}$ with eigenvalue
$\lambda = k(\beta \bar s)$. -/
theorem ageImmunityNGO_eigenfun (aBar : ℝ) (μ : ℝ → ℝ) (γ : ℝ)
    (β ν : ℝ → ℝ) (sBar : ℝ → ℝ → ℝ) (a w : ℝ) :
    ageImmunityNGO aBar μ γ β ν sBar (fun a' w' ↦ β w' * sBar a' w') a w =
      ageImmunityInfectivityFunctional aBar μ γ ν (fun a' w' ↦ β w' * sBar a' w') *
        (β w * sBar a w) := by
  rw [ageImmunityNGO_apply]; ring

/-- `AgeImmunityL1` eigenfunction identity `ageImmunityNGOCLM ... mode = k(β sBar) • mode`. -/
theorem ageImmunityNGOCLM_eigenfun {aBar Mβ Mν : ℝ} {μ β ν : ℝ → ℝ} {γ : ℝ}
    {sBar : ℝ → ℝ → ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc 0 1)))
    (hβ : ∀ᵐ w ∂(volume.restrict (Icc 0 1)), |β w| ≤ Mβ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (hsBar : IntegrableOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1) volume) :
    ageImmunityNGOCLM haBar hγ hMν hμ_nonneg hμ_int hβ_meas hβ hν_meas hν hsBar
        (ageImmunityModeL1 hβ_meas hβ hsBar) =
      ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ β w * sBar a w) •
        ageImmunityModeL1 hβ_meas hβ hsBar := by
  rw [ageImmunityNGOCLM_apply]; congr 1
  exact ageImmunityInfectivityFunctional_congr_ae haBar
    (coeFn_ageImmunityModeL1 hβ_meas hβ hsBar)

/-- **Uniqueness of the nonzero eigenvalue and eigenfunction (lines 623–627)**: if
$(BM^{-1}\psi)(a, w) = \lambda \psi(a, w)$ for all $(a, w)$ with $\lambda \neq 0$ and $\psi$
not identically zero, then necessarily $\lambda = k(\beta \bar s)$ and $\psi$ is a nonzero scalar
multiple of $\beta \bar s$. -/
theorem ageImmunityNGO_eigenpair_unique {aBar : ℝ} {μ : ℝ → ℝ} {γ : ℝ}
    {β ν : ℝ → ℝ} {sBar ψ : ℝ → ℝ → ℝ} {lam : ℝ}
    (hEig : ∀ a w, ageImmunityNGO aBar μ γ β ν sBar ψ a w = lam * ψ a w)
    (hlam : lam ≠ 0) (hψ : ∃ a₀ w₀, ψ a₀ w₀ ≠ 0) :
    lam = ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ β w * sBar a w) ∧
      ∃ c : ℝ, c ≠ 0 ∧ ∀ a w, ψ a w = c * (β w * sBar a w) := by
  let κ : ℝ := ageImmunityInfectivityFunctional aBar μ γ ν ψ
  obtain ⟨a₀, w₀, hψ₀⟩ := hψ
  have hκ_ne : κ ≠ 0 := by
    intro hκ0; have h0 := hEig a₀ w₀; rw [ageImmunityNGO_apply] at h0
    change β w₀ * sBar a₀ w₀ * κ = lam * ψ a₀ w₀ at h0
    rw [hκ0, mul_zero] at h0; exact mul_ne_zero hlam hψ₀ h0.symm
  have hψ_eq : ∀ a w, ψ a w = (κ / lam) * (β w * sBar a w) := by
    intro a w; have h0 := hEig a w; rw [ageImmunityNGO_apply] at h0
    change β w * sBar a w * κ = lam * ψ a w at h0
    field_simp [hlam] at h0 ⊢; linarith
  have hκ_rel : κ = (κ / lam) *
      ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ β w * sBar a w) := by
    have hfn : ψ = fun a w ↦ (κ / lam) * (β w * sBar a w) := funext fun a ↦ funext (hψ_eq a)
    calc
      κ = ageImmunityInfectivityFunctional aBar μ γ ν ψ := rfl
      _ = ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ (κ / lam) * (β w * sBar a w)) := by
          rw [hfn]
      _ = (κ / lam) * ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ β w * sBar a w) :=
          ageImmunityInfectivityFunctional_const_mul aBar μ γ ν (κ / lam) _
  have hlam_eq : lam = ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ β w * sBar a w) := by
    field_simp [hlam] at hκ_rel; exact hκ_rel
  exact ⟨hlam_eq, κ / lam, div_ne_zero hκ_ne hlam, hψ_eq⟩

private lemma spectralRadius_smulRight_of_nonneg {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (c : X →L[ℝ] ℝ) (x₀ : X) (hcx : 0 ≤ c x₀) :
    spectralRadius ℝ (c.smulRight x₀) = ENNReal.ofReal (c x₀) := by
  let K : X →L[ℝ] X := c.smulRight x₀
  let lam : ℝ := c x₀
  have hpow : ∀ n : ℕ, ∀ ψ : X, (K ^ (n + 1)) ψ = (lam ^ n * c ψ) • x₀ := by
    intro n; induction n with
    | zero => intro ψ; simp [K, ContinuousLinearMap.smulRight_apply]
    | succ n ih =>
      intro ψ; rw [pow_succ, mul_apply_eq_comp, ih]
      simp only [K, lam, ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul]
      congr 1; ring
  have hnorm_pow : ∀ n : ℕ, ‖K ^ (n + 1)‖ ≤ lam ^ n * (‖c‖ * ‖x₀‖) := by
    intro n; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
    rw [hpow, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hcx n)]
    calc
      lam ^ n * |c ψ| * ‖x₀‖ ≤ lam ^ n * (‖c‖ * ‖ψ‖) * ‖x₀‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (c.le_opNorm ψ) (pow_nonneg hcx n)) (norm_nonneg x₀)
      _ = lam ^ n * (‖c‖ * ‖x₀‖) * ‖ψ‖ := by ring
  have hupper : spectralRadius ℝ K ≤ ENNReal.ofReal lam := by
    rcases eq_or_lt_of_le hcx with h0 | hpos
    · have hK2 : K ^ 2 = 0 := by ext ψ; simpa [lam, ← h0] using hpow 1 ψ
      have hle := spectrum.spectralRadius_le_pow_nnNorm_pow_one_div (𝕜 := ℝ) K 1
      rw [hK2, nnNorm_zero, ENNReal.coe_zero,
        ENNReal.zero_rpow_of_pos (by norm_num), zero_mul] at hle
      simpa [lam, ← h0] using hle
    · have hM_pos : 0 < ‖c‖ * ‖x₀‖ := lt_of_lt_of_le hpos
        (by simpa [lam, Real.norm_eq_abs, abs_of_pos hpos] using c.le_opNorm x₀)
      refine ge_of_tendsto' (x := (atTop : Filter ℕ)) (f := fun n : ℕ ↦
          ENNReal.ofReal ((lam ^ n * (‖c‖ * ‖x₀‖)) ^ (1 / (n + 1 : ℝ))))
        ?_ fun n ↦ ?_
      · have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          rw [sub_zero] at h1
          refine h1.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hn]; ring
        have h_lim : Tendsto (fun n : ℕ ↦
            lam ^ ((n : ℝ) / ((n : ℝ) + 1)) * (‖c‖ * ‖x₀‖) ^ ((1 : ℝ) / ((n : ℝ) + 1)))
            atTop (𝓝 (lam ^ (1 : ℝ) * (‖c‖ * ‖x₀‖) ^ (0 : ℝ))) :=
          (tendsto_const_nhds.rpow ht1 (Or.inl hpos.ne')).mul
            (tendsto_const_nhds.rpow (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              (Or.inl hM_pos.ne'))
        rw [Real.rpow_one, Real.rpow_zero] at h_lim
        have h_eq : (fun n : ℕ ↦ (lam ^ n * (‖c‖ * ‖x₀‖)) ^ (1 / (n + 1 : ℝ))) =
            fun n : ℕ ↦
              lam ^ ((n : ℝ) / ((n : ℝ) + 1)) * (‖c‖ * ‖x₀‖) ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
          ext n
          rw [Real.mul_rpow (pow_nonneg hcx n) hM_pos.le, ← Real.rpow_natCast lam n,
            ← Real.rpow_mul hpos.le, mul_one_div]
        rw [mul_one] at h_lim
        exact (ENNReal.tendsto_ofReal h_lim).congr fun n ↦
          congrArg ENNReal.ofReal (congrFun h_eq n).symm
      · have hle := spectrum.spectralRadius_le_pow_nnNorm_pow_one_div (𝕜 := ℝ) K n
        have h1_pow : ((‖(1 : X →L[ℝ] X)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ))) ≤ 1 := by
          calc
            ((‖(1 : X →L[ℝ] X)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ))) ≤
                (1 : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) :=
              ENNReal.rpow_le_rpow (by exact_mod_cast ContinuousLinearMap.norm_id_le)
                (by positivity)
            _ = 1 := ENNReal.one_rpow _
        have hK_le : (‖K ^ (n + 1)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (lam ^ n * (‖c‖ * ‖x₀‖)) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
          exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hnorm_pow n)
        calc
          spectralRadius ℝ K ≤
              (‖K ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) *
                (‖(1 : X →L[ℝ] X)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) := hle
          _ ≤ (‖K ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left h1_pow (by positivity)
          _ = (‖K ^ (n + 1)‖₊ : ℝ≥0∞) ^ (1 / (n + 1 : ℝ)) := mul_one _
          _ ≤ (ENNReal.ofReal (lam ^ n * (‖c‖ * ‖x₀‖))) ^ (1 / (n + 1 : ℝ)) :=
            ENNReal.rpow_le_rpow hK_le (by positivity)
          _ = ENNReal.ofReal ((lam ^ n * (‖c‖ * ‖x₀‖)) ^ (1 / (n + 1 : ℝ))) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
  have hlower : ENNReal.ofReal lam ≤ spectralRadius ℝ K := by
    rcases eq_or_lt_of_le hcx with h0 | hpos
    · simp [lam, ← h0]
    · have hx₀_ne : x₀ ≠ 0 := by intro hx0; simp [hx0] at hpos
      have hmem_spec : lam ∈ spectrum ℝ K := by
        rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
        have hker : (algebraMap ℝ (X →L[ℝ] X) lam - K) x₀ = 0 := by
          simp [K, lam, ContinuousLinearMap.smulRight_apply, Algebra.algebraMap_eq_smul_one]
        have h1 : (↑u⁻¹ * (algebraMap ℝ (X →L[ℝ] X) lam - K)) x₀ = x₀ := by
          rw [← hu, Units.inv_mul]; rfl
        rw [mul_apply_eq_comp, hker, map_zero] at h1
        exact hx₀_ne h1.symm
      have hcoe : ENNReal.ofReal lam = (‖lam‖₊ : ℝ≥0∞) := by
        rw [ENNReal.ofReal_eq_coe_nnreal hpos.le, Real.nnNorm_of_nonneg hpos.le]
      rw [spectralRadius_eq_of_unital, hcoe]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℝ K) ↦ (‖k‖₊ : ℝ≥0∞)) lam hmem_spec
  exact le_antisymm hupper hlower

/-- **Basic reproduction number formula (`\eqref{kbsbar}`, lines 624–627)**: when
$k(\beta \bar s) \ge 0$, the spectral radius $R_0 = \rho(BM^{-1})$ equals $k(\beta \bar s)$. -/
theorem basicReprodNum_ageImmunityNGOCLM {aBar Mβ Mν : ℝ} {μ β ν : ℝ → ℝ} {γ : ℝ}
    {sBar : ℝ → ℝ → ℝ}
    (haBar : 0 ≤ aBar) (hγ : 0 ≤ γ) (hMν : 0 ≤ Mν)
    (hμ_nonneg : ∀ σ ∈ Icc 0 aBar, 0 ≤ μ σ)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc 0 1)))
    (hβ : ∀ᵐ w ∂(volume.restrict (Icc 0 1)), |β w| ≤ Mβ)
    (hν_meas : AEStronglyMeasurable ν (volume.restrict (Icc 0 1)))
    (hν : ∀ᵐ ω ∂(volume.restrict (Icc 0 1)), |ν ω| ≤ Mν)
    (hsBar : IntegrableOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1) volume)
    (hk_nonneg : 0 ≤ ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ β w * sBar a w)) :
    basicReprodNum
        (ageImmunityNGOCLM haBar hγ hMν hμ_nonneg hμ_int hβ_meas hβ hν_meas hν hsBar)
        (ContinuousLinearMap.id ℝ (AgeImmunityL1 aBar)) =
      ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ β w * sBar a w) := by
  have hk_eq : ageImmunityInfectivityCLM haBar hγ hMν hμ_nonneg hμ_int hν_meas hν
      (ageImmunityModeL1 hβ_meas hβ hsBar) =
      ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ β w * sBar a w) := by
    rw [ageImmunityInfectivityCLM_apply]
    exact ageImmunityInfectivityFunctional_congr_ae haBar (coeFn_ageImmunityModeL1 hβ_meas hβ hsBar)
  have hng_id : nextGenOp
      (ageImmunityNGOCLM haBar hγ hMν hμ_nonneg hμ_int hβ_meas hβ hν_meas hν hsBar)
      (ContinuousLinearMap.id ℝ (AgeImmunityL1 aBar)) =
      ageImmunityNGOCLM haBar hγ hMν hμ_nonneg hμ_int hβ_meas hβ hν_meas hν hsBar := by
    ext ψ; simp [nextGenOp_def]
  rw [basicReprodNum_def, hng_id, ageImmunityNGOCLM_def,
    spectralRadius_smulRight_of_nonneg _ _ (hk_eq ▸ hk_nonneg), hk_eq,
    ENNReal.toReal_ofReal hk_nonneg]

/-- **Strict positivity of $R_0 = k(\beta \bar s)$ (line 627)**: if $\nu$, $\beta$, and $\bar s$ are
continuous and nonnegative on $[0, \bar a] \times [0, 1]$ and strictly positive at some interior
point $(a_0, \omega_0) \in (0, \bar a) \times (0, 1)$, then $k(\beta \bar s) > 0$. -/
theorem ageImmunityInfectivityFunctional_pos {aBar : ℝ} {μ β ν : ℝ → ℝ} {γ : ℝ}
    {sBar : ℝ → ℝ → ℝ}
    (haBar : 0 < aBar)
    (hμ_int : IntervalIntegrable μ volume 0 aBar)
    (hν_cont : ContinuousOn ν (Icc 0 1)) (hν_nonneg : ∀ ω ∈ Icc 0 1, 0 ≤ ν ω)
    (hβ_cont : ContinuousOn β (Icc 0 1)) (hβ_nonneg : ∀ w ∈ Icc 0 1, 0 ≤ β w)
    (hsBar_cont : ContinuousOn (Function.uncurry sBar) (rectDomain 0 aBar 0 1))
    (hsBar_nonneg : ∀ a ∈ Icc 0 aBar, ∀ w ∈ Icc 0 1, 0 ≤ sBar a w)
    {a₀ ω₀ : ℝ} (ha₀ : a₀ ∈ Ioo 0 aBar) (hω₀ : ω₀ ∈ Ioo 0 1)
    (hν₀ : 0 < ν ω₀) (hβ₀ : 0 < β ω₀) (hsBar₀ : 0 < sBar a₀ ω₀) :
    0 < ageImmunityInfectivityFunctional aBar μ γ ν (fun a w ↦ β w * sBar a w) := by
  rw [rectDomain_def] at hsBar_cont
  let f : ℝ → ℝ → ℝ := fun ω ξ ↦ ageImmunityMortalityInv μ γ (fun a w ↦ β w * sBar a w) ξ ω
  have hf_nonneg : ∀ ω ∈ Icc 0 1, ∀ ξ ∈ Icc 0 aBar, 0 ≤ f ω ξ := fun ω hω ξ hξ ↦ by
    dsimp only [f]; rw [ageImmunityMortalityInv_apply]
    exact intervalIntegral.integral_nonneg hξ.1 fun b hb ↦ mul_nonneg
      (ageImmunityPropagator_pos μ γ ξ b).le
      (mul_nonneg (hβ_nonneg ω hω) (hsBar_nonneg b ⟨hb.1, hb.2.trans hξ.2⟩ ω hω))
  have hT_cont := continuousOn_ageImmunityPropagator_prod (μ := μ) (γ := γ) haBar.le hμ_int
  obtain ⟨pT, _, hpT_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(0, 0), ⟨left_mem_Icc.mpr haBar.le, left_mem_Icc.mpr haBar.le⟩⟩ hT_cont
  let cT : ℝ := ageImmunityPropagator μ γ pT.1 pT.2
  have hcT_pos : 0 < cT := ageImmunityPropagator_pos _ _ _ _
  let g : ℝ × ℝ → ℝ := fun p ↦ ν p.2 * (β p.2 * sBar p.1 p.2)
  have hg_cont : ContinuousOn g (Icc 0 aBar ×ˢ Icc 0 1) :=
    (hν_cont.comp continuous_snd.continuousOn (fun p (hp : p ∈ Icc 0 aBar ×ˢ Icc 0 1) ↦ hp.2)).mul
      ((hβ_cont.comp continuous_snd.continuousOn
        (fun p (hp : p ∈ Icc 0 aBar ×ˢ Icc 0 1) ↦ hp.2)).mul hsBar_cont)
  let c₁ : ℝ := g (a₀, ω₀) / 2
  have hc₁_pos : 0 < c₁ := half_pos (mul_pos hν₀ (mul_pos hβ₀ hsBar₀))
  have hg_at : ContinuousAt g (a₀, ω₀) :=
    hg_cont.continuousAt (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨ha₀, hω₀⟩)
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.continuousAt_iff.mp hg_at c₁ hc₁_pos
  let δ : ℝ := min (min (r / 4) (min a₀ (aBar - a₀) / 2)) (min ω₀ (1 - ω₀) / 2)
  have hδ_pos : 0 < δ := by
    have := sub_pos.mpr ha₀.2; have := sub_pos.mpr hω₀.2; have := ha₀.1; have := hω₀.1; positivity
  have hδ_r : δ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_a1 : δ ≤ a₀ / 2 := (min_le_left _ _).trans
    ((min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two))
  have hδ_a2 : δ ≤ (aBar - a₀) / 2 := (min_le_left _ _).trans
    ((min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two))
  have hδ_w1 : δ ≤ ω₀ / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have hδ_w2 : δ ≤ (1 - ω₀) / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hg_box : ∀ b ∈ Icc (a₀ - δ) (a₀ + δ), ∀ ω ∈ Icc (ω₀ - δ) (ω₀ + δ), c₁ ≤ g (b, ω) := by
    intro b hb ω hω
    have hdist : dist (b, ω) (a₀, ω₀) < r := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor <;> rw [Real.dist_eq, abs_lt] <;> constructor <;>
        linarith [hb.1, hb.2, hω.1, hω.2]
    have h1 := hr_bound hdist; rw [Real.dist_eq, abs_lt] at h1; dsimp only [c₁] at h1 ⊢; linarith
  have hfω_cont : ∀ ω ∈ Icc (0 : ℝ) 1, ContinuousOn (f ω) (Icc 0 aBar) := fun ω hω ↦
    continuousOn_ageImmunityMortalityInv_snd (γ := γ)
      (φ := fun a w ↦ β w * sBar a w) haBar.le hμ_int
      ((continuousOn_const (c := β ω)).mul
        (hsBar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun b (hb : b ∈ Icc 0 aBar) ↦ ⟨hb, hω⟩)))
  have hinner_low : ∀ ω ∈ Icc (ω₀ - δ) (ω₀ + δ), ∀ ξ ∈ Icc (a₀ + δ) aBar,
      cT * c₁ * (2 * δ) ≤ ν ω * f ω ξ := by
    intro ω hω ξ hξ
    have hω_icc : ω ∈ Icc 0 1 := ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hf_cont_b : ContinuousOn (fun b ↦ ageImmunityPropagator μ γ ξ b * (β ω * sBar b ω))
        (Icc 0 aBar) :=
      (hT_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun b (hb : b ∈ Icc 0 aBar) ↦ by dsimp; exact ⟨⟨by linarith [hξ.1], hξ.2⟩, hb⟩)).mul
        (continuousOn_const.mul
          (hsBar_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun b (hb : b ∈ Icc 0 aBar) ↦ by dsimp; exact ⟨hb, hω_icc⟩)))
    have hf_ii_b : IntervalIntegrable
        (fun b ↦ ageImmunityPropagator μ γ ξ b * (β ω * sBar b ω)) volume 0 aBar := by
      rw [← uIcc_of_le haBar.le] at hf_cont_b; exact hf_cont_b.intervalIntegrable
    have hsub_le : (∫ b in (a₀ - δ)..(a₀ + δ), ageImmunityPropagator μ γ ξ b * (β ω * sBar b ω)) ≤
        f ω ξ := by
      dsimp only [f]; rw [ageImmunityMortalityInv_apply]
      exact intervalIntegral.integral_mono_interval (by linarith [ha₀.1]) (by linarith) hξ.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun b hb ↦ mul_nonneg
          (ageImmunityPropagator_pos _ _ _ _).le
          (mul_nonneg (hβ_nonneg ω hω_icc) (hsBar_nonneg b ⟨hb.1.le, hb.2.trans hξ.2⟩ ω hω_icc)))
        (hf_ii_b.mono_set (by
          rw [uIcc_of_le haBar.le, uIcc_of_le (by linarith [ha₀.1, hξ.1] : (0 : ℝ) ≤ ξ)]
          exact Icc_subset_Icc_right hξ.2))
    calc
      cT * c₁ * (2 * δ) = ∫ _ in (a₀ - δ)..(a₀ + δ), cT * c₁ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ b in (a₀ - δ)..(a₀ + δ), ν ω * (ageImmunityPropagator μ γ ξ b * (β ω * sBar b ω)) := by
          refine intervalIntegral.integral_mono_on (a := a₀ - δ) (b := a₀ + δ)
            (by linarith) intervalIntegrable_const
            (((hf_cont_b.mono (Icc_subset_Icc (by linarith [ha₀.1] : (0 : ℝ) ≤ a₀ - δ)
              (by linarith [hξ.2] : a₀ + δ ≤ aBar))).const_mul
              (ν ω)).intervalIntegrable_of_Icc (by linarith))
            fun b hb ↦ ?_
          have hb_aBar : b ∈ Icc (0, 0).2 aBar :=
            ⟨by linarith [hb.1, ha₀.1], hb.2.trans (by linarith [hξ.2])⟩
          have hξ_aBar : ξ ∈ Icc (0, 0).1 aBar := ⟨by linarith [hξ.1], hξ.2⟩
          calc
            cT * c₁ ≤ ageImmunityPropagator μ γ ξ b * g (b, ω) :=
              mul_le_mul (hpT_min (a := (ξ, b)) ⟨hξ_aBar, hb_aBar⟩)
                (hg_box b hb ω hω) hc₁_pos.le (ageImmunityPropagator_pos _ _ _ _).le
            _ = ν ω * (ageImmunityPropagator μ γ ξ b * (β ω * sBar b ω)) := by dsimp only [g]; ring
      _ = ν ω * ∫ b in (a₀ - δ)..(a₀ + δ), ageImmunityPropagator μ γ ξ b * (β ω * sBar b ω) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ ν ω * f ω ξ := mul_le_mul_of_nonneg_left hsub_le (hν_nonneg ω hω_icc)
  have hmid_low : ∀ ω ∈ Icc (ω₀ - δ) (ω₀ + δ),
      cT * c₁ * (2 * δ) * (aBar - (a₀ + δ)) ≤ ν ω * ∫ ξ in (0 : ℝ)..aBar, f ω ξ := by
    intro ω hω
    have hω_icc : ω ∈ Icc 0 1 := ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hsub_ξ : (∫ ξ in (a₀ + δ)..aBar, f ω ξ) ≤ ∫ ξ in (0 : ℝ)..aBar, f ω ξ :=
      intervalIntegral.integral_mono_interval (by linarith [ha₀.1]) (by linarith) le_rfl
        (ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ ↦
          hf_nonneg ω hω_icc ξ (Ioc_subset_Icc_self hξ))
        (by
          have hc := hfω_cont ω hω_icc
          rw [← uIcc_of_le haBar.le] at hc; exact hc.intervalIntegrable)
    calc
      cT * c₁ * (2 * δ) * (aBar - (a₀ + δ)) = ∫ _ in (a₀ + δ)..aBar, cT * c₁ * (2 * δ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ ξ in (a₀ + δ)..aBar, ν ω * f ω ξ :=
        intervalIntegral.integral_mono_on (a := a₀ + δ) (b := aBar)
          (by linarith) intervalIntegrable_const
          ((((hfω_cont ω hω_icc).mono (Icc_subset_Icc (by linarith [ha₀.1]) le_rfl)).const_mul
            (ν ω)).intervalIntegrable_of_Icc (by linarith))
          fun ξ hξ ↦ hinner_low ω hω ξ hξ
      _ = ν ω * ∫ ξ in (a₀ + δ)..aBar, f ω ξ := intervalIntegral.integral_const_mul _ _
      _ ≤ ν ω * ∫ ξ in (0 : ℝ)..aBar, f ω ξ :=
        mul_le_mul_of_nonneg_left hsub_ξ (hν_nonneg ω hω_icc)
  let K : ℝ × ℝ × ℝ → ℝ := fun p ↦ ageImmunityPropagator μ γ p.2.1 p.2.2 * (β p.1 * sBar p.2.2 p.1)
  have hK_uc : UniformContinuousOn K (Icc 0 1 ×ˢ (Icc 0 aBar ×ˢ Icc 0 aBar)) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
      ((hT_cont.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)).continuousOn
        (fun p (hp : p ∈ Icc 0 1 ×ˢ (Icc 0 aBar ×ˢ Icc 0 aBar)) ↦ ⟨hp.2.1, hp.2.2⟩)).mul
        ((hβ_cont.comp continuous_fst.continuousOn
          (fun p (hp : p ∈ Icc 0 1 ×ˢ (Icc 0 aBar ×ˢ Icc 0 aBar)) ↦ hp.1)).mul
          (hsBar_cont.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst).continuousOn
            (fun p (hp : p ∈ Icc 0 1 ×ˢ (Icc 0 aBar ×ˢ Icc 0 aBar)) ↦ ⟨hp.2.2, hp.1⟩))))
  have hint_cont : ContinuousOn (fun ω ↦ ∫ ξ in (0 : ℝ)..aBar, f ω ξ) (Icc 0 1) := by
    rw [Metric.continuousOn_iff]; intro ω hω ε hε
    let D : ℝ := aBar * aBar + 1
    have hD_pos : 0 < D := by positivity
    obtain ⟨δ', hδ'_pos, hδ'_bound⟩ := Metric.uniformContinuousOn_iff.mp hK_uc
      (ε / D) (div_pos hε hD_pos)
    refine ⟨δ', hδ'_pos, fun ω' hω' hdist ↦ ?_⟩
    rw [Real.dist_eq, ← intervalIntegral.integral_sub
      (by have hc := hfω_cont ω' hω'; rw [← uIcc_of_le haBar.le] at hc; exact hc.intervalIntegrable)
      (by have hc := hfω_cont ω hω; rw [← uIcc_of_le haBar.le] at hc; exact hc.intervalIntegrable)]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := aBar)
      (f := fun ξ ↦ f ω' ξ - f ω ξ) (C := (ε / D) * aBar) fun ξ hξ ↦ by
        rw [uIoc_of_le haBar.le] at hξ; have hξ_icc := Ioc_subset_Icc_self hξ
        have hsub_eq : f ω' ξ - f ω ξ = ∫ b in (0 : ℝ)..ξ, (K (ω', ξ, b) - K (ω, ξ, b)) := by
          dsimp only [f]; rw [ageImmunityMortalityInv_apply, ageImmunityMortalityInv_apply]
          exact (intervalIntegral.integral_sub
            (f := fun b ↦ K (ω', ξ, b)) (g := fun b ↦ K (ω, ξ, b))
            ((hK_uc.continuousOn.comp (continuous_const.prodMk
              (continuous_const.prodMk continuous_id)).continuousOn
              (fun b (hb : b ∈ uIcc 0 ξ) ↦ by
                rw [uIcc_of_le hξ_icc.1] at hb
                exact ⟨hω', hξ_icc, ⟨hb.1, hb.2.trans hξ_icc.2⟩⟩)).intervalIntegrable)
            ((hK_uc.continuousOn.comp (continuous_const.prodMk
              (continuous_const.prodMk continuous_id)).continuousOn
              (fun b (hb : b ∈ uIcc 0 ξ) ↦ by
                rw [uIcc_of_le hξ_icc.1] at hb
                exact ⟨hω, hξ_icc, ⟨hb.1, hb.2.trans hξ_icc.2⟩⟩)).intervalIntegrable)).symm
        rw [hsub_eq]
        have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ξ)
          (f := fun b ↦ K (ω', ξ, b) - K (ω, ξ, b)) (C := ε / D) fun b hb ↦ by
            rw [uIoc_of_le hξ_icc.1] at hb; have hb_icc := Ioc_subset_Icc_self hb
            have hb_aBar : b ∈ Icc 0 aBar := ⟨hb_icc.1, hb_icc.2.trans hξ_icc.2⟩
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            exact (hδ'_bound (ω', ξ, b) ⟨hω', hξ_icc, hb_aBar⟩ (ω, ξ, b) ⟨hω, hξ_icc, hb_aBar⟩
              (by simpa [Prod.dist_eq] using hdist)).le
        rw [sub_zero, abs_of_nonneg hξ_icc.1] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left hξ_icc.2 (by positivity))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg haBar.le] at h1
    have hmul : (ε / D) * aBar * aBar = ε * (aBar * aBar / D) := by ring
    have hlt1 : aBar * aBar / D < 1 := (div_lt_one hD_pos).mpr (by dsimp only [D]; linarith)
    calc
      |∫ ξ in (0 : ℝ)..aBar, (f ω' ξ - f ω ξ)| ≤ (ε / D) * aBar * aBar := h1
      _ < ε := by rw [hmul]; nlinarith
  have houter_ii : IntervalIntegrable (fun ω ↦ ν ω * ∫ ξ in (0 : ℝ)..aBar, f ω ξ) volume 0 1 := by
    have hc := hν_cont.mul hint_cont
    rw [← uIcc_of_le zero_le_one] at hc; exact hc.intervalIntegrable
  rw [ageImmunityInfectivityFunctional_def]
  have hfinal_low : (∫ ω in (ω₀ - δ)..(ω₀ + δ), cT * c₁ * (2 * δ) * (aBar - (a₀ + δ))) ≤
      ∫ ω in (0 : ℝ)..1, ν ω * ∫ ξ in (0 : ℝ)..aBar, f ω ξ :=
    (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (houter_ii.mono_set (by
        rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc (by linarith [hω₀.1]) (by linarith [hω₀.2])))
      hmid_low).trans
      (intervalIntegral.integral_mono_interval (by linarith [hω₀.1]) (by linarith)
        (by linarith [hω₀.2])
        (ae_restrict_of_forall_mem measurableSet_Ioc fun ω hω ↦
          mul_nonneg (hν_nonneg ω (Ioc_subset_Icc_self hω))
            (intervalIntegral.integral_nonneg haBar.le fun ξ hξ ↦
              hf_nonneg ω (Ioc_subset_Icc_self hω) ξ hξ))
        houter_ii)
  have hpos_rhs : 0 < ∫ ω in (ω₀ - δ)..(ω₀ + δ), cT * c₁ * (2 * δ) * (aBar - (a₀ + δ)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : 0 < aBar - (a₀ + δ) := by linarith [ha₀.2]
    have : 0 < ω₀ + δ - (ω₀ - δ) := by linarith
    positivity
  exact hpos_rhs.trans_le hfinal_low

end EigenvalueR0

/-! ### 5. Computation of $R_0$: Examples 6 and 7 (`\label{s_ai_tests}`) -/

section Examples6And7

/-- Basic reproduction number $R_0 = k(\beta \bar s)$ for **Example 6** ($\bar a = 2$,
$c = \gamma = \bar\mu = 1$, $\beta(w) = \nu(w) = 1 - w$). -/
noncomputable def example6R0 : ℝ :=
  ageImmunityInfectivityFunctional 2 (fun _ ↦ 1) 1 (fun w ↦ 1 - w)
    (fun a w ↦ (1 - w) * example4DFE 1 1 1 a w)

/-- Explicit eigenfunction $\phi(a, w) = \frac{1}{2}(1 - w)^3 e^{-2a}(1 - e^{-2a})$ of Example 6
(line 638). -/
noncomputable def example6Eigenfun (a w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - w) ^ 3 * Real.exp (-2 * a) * (1 - Real.exp (-2 * a))

/-- Explicit action of $M^{-1}$ on $\beta \bar s$ in Example 6:
$(M^{-1}(\beta \bar s))(a, w) = \frac{1}{2}(1 - w)^3 e^{-2a}(1 - e^{-2a})$ for $w \le 1$. -/
theorem ageImmunityMortalityInv_example6 {a w : ℝ} (hw : w ≤ 1) :
    ageImmunityMortalityInv (fun _ ↦ (1 : ℝ)) 1
        (fun a' w' ↦ (1 - w') * example4DFE 1 1 1 a' w') a w =
      example6Eigenfun a w := by
  rw [ageImmunityMortalityInv_apply]
  have hint : (∫ ξ in (0 : ℝ)..a,
      ageImmunityPropagator (fun _ ↦ (1 : ℝ)) 1 a ξ *
        ((1 - w) * example4DFE 1 1 1 ξ w)) =
      (1 - w) ^ 3 * Real.exp (-2 * a) * ∫ ξ in (0 : ℝ)..a, Real.exp (-2 * ξ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ξ _ ↦ ?_)
    rw [ageImmunityPropagator_def, example4DFE_c_eq_one 1 1 ξ hw]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have hexp : Real.exp (-((a - ξ) * (1 + 1))) * Real.exp (-(3 * 1 + 1) * ξ) =
        Real.exp (-2 * a) * Real.exp (-2 * ξ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-((a - ξ) * (1 + 1))) * ((1 - w) * ((1 - w) ^ 2 * Real.exp (-(3 * 1 + 1) * ξ))) =
          (1 - w) ^ 3 * (Real.exp (-((a - ξ) * (1 + 1))) * Real.exp (-(3 * 1 + 1) * ξ)) := by ring
      _ = (1 - w) ^ 3 * Real.exp (-2 * a) * Real.exp (-2 * ξ) := by rw [hexp]; ring
  have hftc : ∫ ξ in (0 : ℝ)..a, Real.exp (-2 * ξ) = (1 / 2 : ℝ) * (1 - Real.exp (-2 * a)) := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) a,
        HasDerivAt (fun ξ : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * ξ)) (Real.exp (-2 * x)) x := by
      intro x _
      convert (((hasDerivAt_id x).const_mul (-2 : ℝ)).exp).const_mul (-(1 / 2 : ℝ)) using 1
      · ext ξ; simp [id_eq]
      · simp [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun ξ : ℝ ↦ Real.exp (-2 * ξ)).intervalIntegrable 0 a)]
    simp only [mul_zero, Real.exp_zero]; ring
  rw [hint, hftc, example6Eigenfun]; ring

/-- **Exact closed form of $R_0$ in Example 6 (line 633)**:
$R_0 = \frac{1}{20}\left[\frac{1}{2} e^{-8} - e^{-4} + \frac{1}{2}\right]$. -/
theorem example6_r0_eq :
    example6R0 = (1 / 20 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-8) - Real.exp (-4) + 1 / 2) := by
  rw [example6R0, ageImmunityInfectivityFunctional_def]
  have h_inner_w : ∀ ω ∈ uIoc (0 : ℝ) 1,
      (1 - ω) * ∫ ξ in (0 : ℝ)..2,
        ageImmunityMortalityInv (fun _ ↦ (1 : ℝ)) 1
          (fun a' w' ↦ (1 - w') * example4DFE 1 1 1 a' w') ξ ω =
      (1 - ω) ^ 4 * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-8) - Real.exp (-4) + 1 / 2)) := by
    intro ω hω; rw [uIoc_of_le zero_le_one] at hω
    have hξ_eq : (∫ ξ in (0 : ℝ)..2,
        ageImmunityMortalityInv (fun _ ↦ (1 : ℝ)) 1
          (fun a' w' ↦ (1 - w') * example4DFE 1 1 1 a' w') ξ ω) =
        (1 - ω) ^ 3 *
          ((1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..2, (Real.exp (-2 * ξ) - Real.exp (-4 * ξ))) := by
      have h_inner_ξ : ∀ ξ : ℝ,
          ageImmunityMortalityInv (fun _ ↦ (1 : ℝ)) 1
            (fun a' w' ↦ (1 - w') * example4DFE 1 1 1 a' w') ξ ω =
          ((1 - ω) ^ 3 * (1 / 2 : ℝ)) * (Real.exp (-2 * ξ) - Real.exp (-4 * ξ)) := by
        intro ξ
        rw [ageImmunityMortalityInv_example6 hω.2, example6Eigenfun]
        have hexp : Real.exp (-2 * ξ) * Real.exp (-2 * ξ) = Real.exp (-4 * ξ) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          (1 / 2 : ℝ) * (1 - ω) ^ 3 * Real.exp (-2 * ξ) * (1 - Real.exp (-2 * ξ)) =
              ((1 - ω) ^ 3 * (1 / 2 : ℝ)) *
                (Real.exp (-2 * ξ) - Real.exp (-2 * ξ) * Real.exp (-2 * ξ)) := by ring
          _ = ((1 - ω) ^ 3 * (1 / 2 : ℝ)) * (Real.exp (-2 * ξ) - Real.exp (-4 * ξ)) := by rw [hexp]
      simp_rw [h_inner_ξ]
      rw [intervalIntegral.integral_const_mul, mul_assoc]
    have hξ_val : ∫ ξ in (0 : ℝ)..2, (Real.exp (-2 * ξ) - Real.exp (-4 * ξ)) =
        (1 / 4 : ℝ) * Real.exp (-8) - (1 / 2 : ℝ) * Real.exp (-4) + 1 / 4 := by
      have hd : ∀ x ∈ uIcc (0 : ℝ) 2,
          HasDerivAt
            (fun ξ : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * ξ) + (1 / 4 : ℝ) * Real.exp (-4 * ξ))
            (Real.exp (-2 * x) - Real.exp (-4 * x)) x := by
        intro x _
        convert ((((hasDerivAt_id x).const_mul (-2 : ℝ)).exp).const_mul (-(1 / 2 : ℝ))).add
          ((((hasDerivAt_id x).const_mul (-4 : ℝ)).exp).const_mul ((1 / 4 : ℝ))) using 1
        · ext ξ; simp [id_eq]
        · simp [id_eq]; ring
      have hint_xi : IntervalIntegrable
          (fun ξ : ℝ ↦ Real.exp (-2 * ξ) - Real.exp (-4 * ξ)) volume 0 2 :=
        (by fun_prop : Continuous fun ξ : ℝ ↦
          Real.exp (-2 * ξ) - Real.exp (-4 * ξ)).intervalIntegrable 0 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_xi]
      norm_num; ring
    rw [hξ_eq, hξ_val]; ring
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall h_inner_w),
    intervalIntegral.integral_mul_const
      ((1 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-8) - Real.exp (-4) + 1 / 2))
      (fun ω : ℝ ↦ (1 - ω) ^ 4)]
  have hω_val : ∫ ω in (0 : ℝ)..1, (1 - ω) ^ 4 = 1 / 5 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun ω : ℝ ↦ -(1 - ω) ^ 5 / 5) ((1 - x) ^ 4) x := by
      intro x _
      convert ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow 5).div_const
        (5 : ℝ)).neg using 1
      · ext ω; simp [id_eq]; ring
      · simp [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun ω : ℝ ↦ (1 - ω) ^ 4).intervalIntegrable 0 1)]; norm_num
  rw [hω_val]; ring

/-- Rigorous numerical enclosure for Example 6's reference value $R_0 \approx 0.024092604621261$
(line 634). -/
theorem example6R0_bounds :
    (24092604 / 1000000000 : ℝ) < example6R0 ∧
      example6R0 < (24092605 / 1000000000 : ℝ) := by
  have he_lo : (∑ i ∈ Finset.range 15, (1 : ℝ) ^ i / i.factorial) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg zero_le_one 15
  have he_hi : Real.exp 1 ≤ (∑ i ∈ Finset.range 15, (1 : ℝ) ^ i / i.factorial) +
      (1 : ℝ) ^ 15 * (15 + 1) / (((15 : ℕ).factorial : ℝ) * 15) :=
    Real.exp_bound' zero_le_one le_rfl (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he_lo he_hi
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp4 : Real.exp (-4) = (Real.exp 1)⁻¹ ^ 4 := by
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, this, inv_pow]
  have hexp8 : Real.exp (-8) = (Real.exp 1)⁻¹ ^ 8 := by
    have : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, this, inv_pow]
  have hinv_lo : (1000000000000 / 2718281828460 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) he_pos]; linarith
  have hinv_hi : (Real.exp 1)⁻¹ ≤ (1000000000000 / 2718281828458 : ℝ) := by
    rw [inv_le_comm₀ he_pos (by norm_num)]; linarith
  have hinv_nonneg : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.mpr he_pos.le
  have h4_lo : (1000000000000 / 2718281828460 : ℝ) ^ 4 ≤ Real.exp (-4) := by
    rw [hexp4]; exact pow_le_pow_left₀ (by norm_num) hinv_lo 4
  have h4_hi : Real.exp (-4) ≤ (1000000000000 / 2718281828458 : ℝ) ^ 4 := by
    rw [hexp4]; exact pow_le_pow_left₀ hinv_nonneg hinv_hi 4
  have h8_lo : (1000000000000 / 2718281828460 : ℝ) ^ 8 ≤ Real.exp (-8) := by
    rw [hexp8]; exact pow_le_pow_left₀ (by norm_num) hinv_lo 8
  have h8_hi : Real.exp (-8) ≤ (1000000000000 / 2718281828458 : ℝ) ^ 8 := by
    rw [hexp8]; exact pow_le_pow_left₀ hinv_nonneg hinv_hi 8
  rw [example6_r0_eq]; constructor <;> linarith

/-- Verification that `example6Eigenfun` belongs to $D(M)$ and satisfies the generalized
eigenvalue equation $B\phi = R_0 M\phi$ on $[0, 2] \times [0, 1]$ (lines 636–639). -/
theorem example6_genEigen :
    InAgeImmunityDomain 2 example6Eigenfun ∧
      ∀ a : ℝ, ∀ w ≤ (1 : ℝ),
        ageImmunityBirthOp 2 (fun w' ↦ 1 - w') (fun w' ↦ 1 - w') (example4DFE 1 1 1)
            example6Eigenfun a w =
          example6R0 * ageImmunityMortalityOp (fun _ ↦ 1) 1 example6Eigenfun a w := by
  have hd_age : ∀ a w : ℝ,
      HasDerivAt (fun a' ↦ example6Eigenfun a' w)
        ((1 - w) ^ 3 * Real.exp (-4 * a) - 2 * example6Eigenfun a w) a := by
    intro a w
    let c : ℝ := (1 / 2 : ℝ) * (1 - w) ^ 3
    have h1 := (((hasDerivAt_id a).const_mul (-2 : ℝ)).exp).const_mul c
    have h2 := ((hasDerivAt_const a (1 : ℝ)).sub (((hasDerivAt_id a).const_mul (-2 : ℝ)).exp))
    convert h1.mul h2 using 1
    · ext a'; simp [example6Eigenfun, c, id_eq]
    · simp only [example6Eigenfun, c, id_eq, Pi.sub_apply]
      have hexp : Real.exp (-(a * 2)) ^ 2 = Real.exp (-(a * 4)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      ring_nf; rw [hexp]; ring
  have hcont_joint : Continuous (Function.uncurry example6Eigenfun) := by
    change Continuous fun p : ℝ × ℝ ↦
      (1 / 2 : ℝ) * (1 - p.2) ^ 3 * Real.exp (-2 * p.1) * (1 - Real.exp (-2 * p.1))
    fun_prop
  have hcont_deriv : Continuous (fun z : ℝ × ℝ ↦ deriv (fun a' ↦ example6Eigenfun a' z.2) z.1) := by
    have heq : (fun z : ℝ × ℝ ↦ deriv (fun a' ↦ example6Eigenfun a' z.2) z.1) =
        fun z : ℝ × ℝ ↦ (1 - z.2) ^ 3 * Real.exp (-4 * z.1) - 2 * example6Eigenfun z.1 z.2 := by
      ext z; exact (hd_age z.1 z.2).deriv
    rw [heq]; fun_prop
  refine ⟨inAgeImmunityDomain_iff.mpr
    ⟨hcont_joint.continuousOn.integrableOn_compact (isCompact_rectDomain 0 2 0 1),
      fun a _ w _ ↦ (hd_age a w).differentiableAt,
      hcont_deriv.continuousOn.integrableOn_compact (isCompact_rectDomain 0 2 0 1),
      fun w _ ↦ by simp [example6Eigenfun],
      fun a _ ↦ by simp [example6Eigenfun]⟩, ?_⟩
  intro a w hw
  have hM : ageImmunityMortalityOp (fun _ ↦ 1) 1 example6Eigenfun a w =
      (1 - w) * example4DFE 1 1 1 a w := by
    rw [ageImmunityMortalityOp_apply, (hd_age a w).deriv, example4DFE_c_eq_one 1 1 a hw]
    dsimp only [example6Eigenfun]; ring_nf
  rw [hM, ageImmunityBirthOp_apply, example6R0, ageImmunityInfectivityFunctional_def]
  have h_int_eq : (∫ ω in (0 : ℝ)..1, (1 - ω) * ∫ ξ in (0 : ℝ)..2, example6Eigenfun ξ ω) =
      ∫ ω in (0 : ℝ)..1, (1 - ω) * ∫ ξ in (0 : ℝ)..2,
        ageImmunityMortalityInv (fun _ ↦ (1 : ℝ)) 1
          (fun a' w' ↦ (1 - w') * example4DFE 1 1 1 a' w') ξ ω := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ω hω ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hω; congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun ξ _ ↦ ?_)
    exact (ageImmunityMortalityInv_example6 hω.2).symm
  rw [h_int_eq]; ring

/-- Basic reproduction number $R_0 = k(\beta \bar s)$ for **Example 7** ($\bar a = 2$,
$\mu(a) = 1 / (\bar a - a)^2$, $\gamma = 1$, $\beta(w) = \nu(w) = 1 - w$, $\bar s$ from
`\eqref{sbar2}`, line 650). -/
noncomputable def example7R0 : ℝ :=
  ageImmunityInfectivityFunctional 2 (example5Mortality 2) 1 (fun w ↦ 1 - w)
    (fun a w ↦ (1 - w) * example5DFE 2 a w)

/-- Strict positivity $R_0 > 0$ for Example 7 (lines 650–654). -/
theorem example7R0_pos : 0 < example7R0 := by
  rw [example7R0, ageImmunityInfectivityFunctional_def]
  let f : ℝ → ℝ → ℝ := fun ω ξ ↦
    ageImmunityMortalityInv (example5Mortality 2) 1 (fun a w ↦ (1 - w) * example5DFE 2 a w) ξ ω
  have hμ_int_sub : ∀ {ξ : ℝ}, ξ < 2 → IntervalIntegrable (example5Mortality 2) volume 0 ξ := by
    intro ξ hξ
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (2 - x) ^ 2) (uIcc 0 ξ) := by
      refine (continuousOn_const (c := (1 : ℝ))).div
        ((continuousOn_const.sub continuousOn_id).pow 2) ?_
      intro x hx
      have hx_lt : x < 2 := by
        rcases le_total 0 ξ with h0 | h0
        · rw [uIcc_of_le h0] at hx; linarith [hx.2, hξ]
        · rw [uIcc_of_ge h0] at hx; linarith [hx.2, hξ]
      exact pow_ne_zero 2 (sub_ne_zero.mpr hx_lt.ne')
    exact (hcont.congr fun x _ ↦ example5Mortality_apply 2 x).intervalIntegrable
  have hf_nonneg : ∀ ω ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ Icc (0 : ℝ) 2, 0 ≤ f ω ξ := by
    intro ω hω ξ hξ; dsimp only [f]; rw [ageImmunityMortalityInv_apply]
    exact intervalIntegral.integral_nonneg hξ.1 fun b _ ↦
      mul_nonneg (ageImmunityPropagator_pos _ _ ξ b).le
        (mul_nonneg (sub_nonneg.mpr hω.2) (example5DFE_nonneg 2 b ω))
  have hs_le_bound : ∀ b ∈ Icc (0 : ℝ) 2, ∀ ω ∈ Icc (0 : ℝ) 1,
      (1 - ω) * example5DFE 2 b ω ≤ Real.exp 2 * Real.exp (1 / 2) := by
    intro b hb ω hω
    calc
      (1 - ω) * example5DFE 2 b ω ≤ 1 * (Real.exp 2 * Real.exp (1 / 2)) :=
        mul_le_mul (by linarith [hω.1])
          (example5DFE_le_bound (by norm_num : (0 : ℝ) < 2) ⟨hb, hω⟩)
          (example5DFE_nonneg 2 b ω) zero_le_one
      _ = Real.exp 2 * Real.exp (1 / 2) := one_mul _
  have hf_le_bound : ∀ ω ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ Icc (0 : ℝ) 2,
      f ω ξ ≤ 2 * (Real.exp 2 * Real.exp (1 / 2)) := by
    intro ω hω ξ hξ; dsimp only [f]; rw [ageImmunityMortalityInv_apply]
    have hT_le : ∀ b ∈ Icc 0 ξ, ageImmunityPropagator (example5Mortality 2) 1 ξ b ≤ 1 := by
      intro b hb; refine ageImmunityPropagator_le_one hb.2 fun σ _ ↦ ?_
      have : 0 ≤ example5Mortality 2 σ := by rw [example5Mortality_apply]; positivity
      linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ξ)
      (f := fun b ↦ ageImmunityPropagator (example5Mortality 2) 1 ξ b *
        ((1 - ω) * example5DFE 2 b ω)) (C := Real.exp 2 * Real.exp (1 / 2)) fun b hb ↦ by
      rw [uIoc_of_le hξ.1] at hb; have hb_icc := Ioc_subset_Icc_self hb
      have hnonneg : 0 ≤ ageImmunityPropagator (example5Mortality 2) 1 ξ b *
          ((1 - ω) * example5DFE 2 b ω) :=
        mul_nonneg (ageImmunityPropagator_pos _ _ ξ b).le
          (mul_nonneg (sub_nonneg.mpr hω.2) (example5DFE_nonneg 2 b ω))
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc
        ageImmunityPropagator (example5Mortality 2) 1 ξ b * ((1 - ω) * example5DFE 2 b ω) ≤
            1 * (Real.exp 2 * Real.exp (1 / 2)) :=
          mul_le_mul (hT_le b hb_icc)
            (hs_le_bound b ⟨hb_icc.1, hb_icc.2.trans hξ.2⟩ ω hω)
            (mul_nonneg (sub_nonneg.mpr hω.2) (example5DFE_nonneg 2 b ω)) zero_le_one
        _ = Real.exp 2 * Real.exp (1 / 2) := one_mul _
    have hnonneg_b : 0 ≤ ∫ b in (0 : ℝ)..ξ, ageImmunityPropagator (example5Mortality 2) 1 ξ b *
        ((1 - ω) * example5DFE 2 b ω) :=
      intervalIntegral.integral_nonneg hξ.1 fun b _ ↦
        mul_nonneg (ageImmunityPropagator_pos _ _ ξ b).le
          (mul_nonneg (sub_nonneg.mpr hω.2) (example5DFE_nonneg 2 b ω))
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg_b, sub_zero, abs_of_nonneg hξ.1] at h1
    calc
      ∫ b in (0 : ℝ)..ξ, ageImmunityPropagator (example5Mortality 2) 1 ξ b *
          ((1 - ω) * example5DFE 2 b ω) ≤ (Real.exp 2 * Real.exp (1 / 2)) * ξ := h1
      _ ≤ (Real.exp 2 * Real.exp (1 / 2)) * 2 := mul_le_mul_of_nonneg_left hξ.2 (by positivity)
      _ = 2 * (Real.exp 2 * Real.exp (1 / 2)) := by ring
  have hf_ii2 : ∀ ω ∈ Icc (0 : ℝ) 1, IntervalIntegrable (f ω) volume 0 2 := by
    intro ω hω
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have hmeas_io : AEStronglyMeasurable (f ω) (volume.restrict (Ioo 0 2)) := by
      have hunion : Ioo (0 : ℝ) 2 = ⋃ n : ℕ, Ioo (0 : ℝ) (2 - 1 / ((n : ℝ) + 1)) := by
        ext x; constructor
        · intro hx; obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 - x))
          refine mem_iUnion.mpr ⟨n, hx.1, ?_⟩
          have h2x : 0 < 2 - x := sub_pos.mpr hx.2
          have hn1 : 1 / (2 - x) < (n : ℝ) + 1 := lt_trans hn (by linarith)
          rw [div_lt_iff₀ h2x] at hn1
          have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hn_pos]; linarith
        · intro hx; obtain ⟨n, hx'⟩ := mem_iUnion.mp hx
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          exact ⟨hx'.1, by linarith [hx'.2]⟩
      rw [hunion]
      refine aestronglyMeasurable_iUnion_iff.mpr fun n ↦ ?_
      let bₙ : ℝ := 2 - 1 / ((n : ℝ) + 1)
      have hbₙ_lt : bₙ < 2 := sub_lt_self 2 (by positivity)
      rcases le_total bₙ 0 with hbₙ0 | hbₙ0
      · rw [Ioo_eq_empty (by linarith), Measure.restrict_empty]
        exact aestronglyMeasurable_zero_measure _
      · have hμb : IntervalIntegrable (example5Mortality 2) volume 0 bₙ := hμ_int_sub hbₙ_lt
        have hE_on : ContinuousOn (fun ξ ↦ ageImmunityPropagator (example5Mortality 2) 1 ξ 0)
            (uIcc 0 bₙ) := continuousOn_ageImmunityPropagator_zero hμb
        have hE_inv_on : ContinuousOn
            (fun b ↦ (ageImmunityPropagator (example5Mortality 2) 1 b 0)⁻¹) (uIcc 0 bₙ) :=
          hE_on.inv₀ fun b _ ↦ (ageImmunityPropagator_pos _ _ b 0).ne'
        have hs_on : ContinuousOn (fun b ↦ (1 - ω) * example5DFE 2 b ω) (Icc 0 bₙ) :=
          continuousOn_const.mul ((continuousOn_uncurry_example5DFE 2).comp
            (continuous_id.prodMk continuous_const).continuousOn
            (fun b (hb : b ∈ Icc 0 bₙ) ↦ ⟨⟨hb.1, hb.2.trans hbₙ_lt.le⟩, hω⟩))
        have hg_ii : IntervalIntegrable
            (fun b ↦ (ageImmunityPropagator (example5Mortality 2) 1 b 0)⁻¹ *
              ((1 - ω) * example5DFE 2 b ω)) volume 0 bₙ := by
          rw [← uIcc_of_le hbₙ0] at hs_on; exact (hE_inv_on.mul hs_on).intervalIntegrable
        have hprim_on := intervalIntegral.continuousOn_primitive_interval' hg_ii left_mem_uIcc
        have hprod_on : ContinuousOn (fun ξ ↦ ageImmunityPropagator (example5Mortality 2) 1 ξ 0 *
            ∫ b in (0 : ℝ)..ξ, (ageImmunityPropagator (example5Mortality 2) 1 b 0)⁻¹ *
              ((1 - ω) * example5DFE 2 b ω)) (Icc 0 bₙ) := by
          rw [← uIcc_of_le hbₙ0]; exact hE_on.mul hprim_on
        have hf_on : ContinuousOn (f ω) (Icc 0 bₙ) := by
          refine hprod_on.congr fun ξ hξ ↦ ?_
          dsimp only [f]; rw [ageImmunityMortalityInv_apply, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun b hb ↦ ?_)
          rw [uIoc_of_le hξ.1] at hb; have hb_icc := Ioc_subset_Icc_self hb
          have hξ0 := hμ_int_sub (lt_of_le_of_lt hξ.2 hbₙ_lt)
          have hb0 := hμ_int_sub (lt_of_le_of_lt (hb_icc.2.trans hξ.2) hbₙ_lt)
          rw [ageImmunityPropagator_eq_div hξ0 hb0]; ring
        exact (hf_on.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
    have hmeas_ioc : AEStronglyMeasurable (f ω) (volume.restrict (Ioc 0 2)) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hmeas_io
    have hdom : IntegrableOn (fun _ : ℝ ↦ 2 * (Real.exp 2 * Real.exp (1 / 2))) (Ioc 0 2) volume :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    refine hdom.mono' hmeas_ioc (ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ ↦ ?_)
    have hξ_icc := Ioc_subset_Icc_self hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg ω hω ξ hξ_icc)]
    exact hf_le_bound ω hω ξ hξ_icc
  have houter_ii : IntervalIntegrable (fun ω ↦ (1 - ω) * ∫ ξ in (0 : ℝ)..2, f ω ξ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hdom : IntegrableOn (fun _ : ℝ ↦ 4 * (Real.exp 2 * Real.exp (1 / 2))) (Ioc 0 1) volume :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hmeas_outer : AEStronglyMeasurable (fun ω ↦ (1 - ω) * ∫ ξ in (0 : ℝ)..2, f ω ξ)
        (volume.restrict (Ioc 0 1)) := by
      have hmeas_sub : ∀ n : ℕ, AEStronglyMeasurable
          (fun ω : ℝ ↦ (1 - ω) * ∫ ξ in (0 : ℝ)..(2 - 1 / ((n : ℝ) + 1)), f ω ξ)
          (volume.restrict (Ioc 0 1)) := by
        intro n
        let bₙ : ℝ := 2 - 1 / ((n : ℝ) + 1)
        have hbₙ_pos : 0 < bₙ := by
          dsimp only [bₙ]; have : 1 / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        have hbₙ_lt : bₙ < 2 := sub_lt_self 2 (by positivity)
        have hT_sub := continuousOn_ageImmunityPropagator_prod (μ := example5Mortality 2) (γ := 1)
          hbₙ_pos.le (hμ_int_sub hbₙ_lt)
        let K : ℝ × ℝ × ℝ → ℝ := fun p ↦
          ageImmunityPropagator (example5Mortality 2) 1 p.2.1 p.2.2 *
            ((1 - p.1) * example5DFE 2 p.2.2 p.1)
        have hK_uc : UniformContinuousOn K (Icc 0 1 ×ˢ (Icc 0 bₙ ×ˢ Icc 0 bₙ)) :=
          (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
            ((hT_sub.comp ((continuous_fst.comp continuous_snd).prodMk
              (continuous_snd.comp continuous_snd)).continuousOn
              (fun p (hp : p ∈ Icc 0 1 ×ˢ (Icc 0 bₙ ×ˢ Icc 0 bₙ)) ↦ ⟨hp.2.1, hp.2.2⟩)).mul
              ((continuousOn_const.sub continuous_fst.continuousOn).mul
                ((continuousOn_uncurry_example5DFE 2).comp
                  ((continuous_snd.comp continuous_snd).prodMk continuous_fst).continuousOn
                  (fun p (hp : p ∈ Icc 0 1 ×ˢ (Icc 0 bₙ ×ˢ Icc 0 bₙ)) ↦
                    ⟨⟨hp.2.2.1, hp.2.2.2.trans hbₙ_lt.le⟩, hp.1⟩))))
        have hf_on_bₙ : ∀ ω ∈ Icc (0 : ℝ) 1, ContinuousOn (f ω) (uIcc 0 bₙ) := by
          intro ω hω; rw [uIcc_of_le hbₙ_pos.le]
          exact continuousOn_ageImmunityMortalityInv_snd (γ := 1)
            (φ := fun a w ↦ (1 - w) * example5DFE 2 a w) hbₙ_pos.le (hμ_int_sub hbₙ_lt)
            ((continuousOn_const (c := 1 - ω)).mul ((continuousOn_uncurry_example5DFE 2).comp
              (continuous_id.prodMk continuous_const).continuousOn
              (fun b (hb : b ∈ Icc 0 bₙ) ↦ ⟨⟨hb.1, hb.2.trans hbₙ_lt.le⟩, hω⟩)))
        have hint_cont : ContinuousOn (fun ω ↦ ∫ ξ in (0 : ℝ)..bₙ, f ω ξ) (Icc 0 1) := by
          rw [Metric.continuousOn_iff]; intro ω hω ε hε
          let D : ℝ := bₙ * bₙ + 1
          have hD_pos : 0 < D := by positivity
          obtain ⟨δ, hδ_pos, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp hK_uc
            (ε / D) (div_pos hε hD_pos)
          refine ⟨δ, hδ_pos, fun ω' hω' hdist ↦ ?_⟩
          rw [Real.dist_eq, ← intervalIntegral.integral_sub
            ((hf_on_bₙ ω' hω').intervalIntegrable) ((hf_on_bₙ ω hω).intervalIntegrable)]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := bₙ)
            (f := fun ξ ↦ f ω' ξ - f ω ξ) (C := (ε / D) * bₙ) fun ξ hξ ↦ by
              rw [uIoc_of_le hbₙ_pos.le] at hξ; have hξ_icc := Ioc_subset_Icc_self hξ
              have hsub_eq : f ω' ξ - f ω ξ = ∫ b in (0 : ℝ)..ξ, (K (ω', ξ, b) - K (ω, ξ, b)) := by
                dsimp only [f]; rw [ageImmunityMortalityInv_apply, ageImmunityMortalityInv_apply]
                exact (intervalIntegral.integral_sub
                  (f := fun b ↦ K (ω', ξ, b)) (g := fun b ↦ K (ω, ξ, b))
                  ((hK_uc.continuousOn.comp (continuous_const.prodMk
                    (continuous_const.prodMk continuous_id)).continuousOn
                    (fun b (hb : b ∈ uIcc 0 ξ) ↦ by
                      rw [uIcc_of_le hξ_icc.1] at hb
                      exact ⟨hω', hξ_icc, ⟨hb.1, hb.2.trans hξ_icc.2⟩⟩)).intervalIntegrable)
                  ((hK_uc.continuousOn.comp (continuous_const.prodMk
                    (continuous_const.prodMk continuous_id)).continuousOn
                    (fun b (hb : b ∈ uIcc 0 ξ) ↦ by
                      rw [uIcc_of_le hξ_icc.1] at hb
                      exact ⟨hω, hξ_icc, ⟨hb.1, hb.2.trans hξ_icc.2⟩⟩)).intervalIntegrable)).symm
              rw [hsub_eq]
              have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ξ)
                (f := fun b ↦ K (ω', ξ, b) - K (ω, ξ, b)) (C := ε / D) fun b hb ↦ by
                  rw [uIoc_of_le hξ_icc.1] at hb; have hb_icc := Ioc_subset_Icc_self hb
                  have hb_bₙ : b ∈ Icc 0 bₙ := ⟨hb_icc.1, hb_icc.2.trans hξ_icc.2⟩
                  rw [Real.norm_eq_abs, ← Real.dist_eq]
                  exact (hδ_bound (ω', ξ, b) ⟨hω', hξ_icc, hb_bₙ⟩ (ω, ξ, b) ⟨hω, hξ_icc, hb_bₙ⟩
                    (by simpa [Prod.dist_eq] using hdist)).le
              rw [sub_zero, abs_of_nonneg hξ_icc.1] at h2
              exact h2.trans (mul_le_mul_of_nonneg_left hξ_icc.2 (by positivity))
          rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hbₙ_pos.le] at h1
          have hmul : (ε / D) * bₙ * bₙ = ε * (bₙ * bₙ / D) := by ring
          have hlt1 : bₙ * bₙ / D < 1 := (div_lt_one hD_pos).mpr (by dsimp only [D]; linarith)
          calc
            |∫ ξ in (0 : ℝ)..bₙ, (f ω' ξ - f ω ξ)| ≤ (ε / D) * bₙ * bₙ := h1
            _ < ε := by rw [hmul]; nlinarith
        exact (((continuousOn_const.sub continuousOn_id).mul hint_cont).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      let Mf : ℝ := 2 * (Real.exp 2 * Real.exp (1 / 2))
      have hMf_pos : 0 < Mf := by positivity
      refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_sub ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun ω hω ↦ ?_
      have hω_icc := Ioc_subset_Icc_self hω
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((Mf + 1) / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      let bₙ : ℝ := 2 - 1 / ((n : ℝ) + 1)
      have hbₙ_pos : 0 < bₙ := by
        dsimp only [bₙ]
        have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hbₙ_lt : bₙ < 2 := sub_lt_self 2 (by positivity)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (IntervalIntegrable.mono_set (a := 0) (b := 2) (c := 0) (d := bₙ) (hf_ii2 ω hω_icc) (by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2), uIcc_of_le hbₙ_pos.le]
          exact Icc_subset_Icc_right hbₙ_lt.le))
        (IntervalIntegrable.mono_set (a := 0) (b := 2) (c := bₙ) (d := 2) (hf_ii2 ω hω_icc) (by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2), uIcc_of_le hbₙ_lt.le]
          exact Icc_subset_Icc_left hbₙ_pos.le))
      have htail : |∫ ξ in bₙ..2, f ω ξ| ≤ Mf * (1 / ((n : ℝ) + 1)) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := bₙ) (b := 2)
          (f := f ω) (C := Mf) fun ξ hξ ↦ by
            rw [uIoc_of_le hbₙ_lt.le] at hξ; have hξ_icc := Ioc_subset_Icc_self hξ
            have hξ_mem : ξ ∈ Icc 0 2 := ⟨hbₙ_pos.le.trans hξ_icc.1, hξ_icc.2⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg ω hω_icc ξ hξ_mem)]
            exact hf_le_bound ω hω_icc ξ hξ_mem
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hbₙ_lt.le)] at h1
        have hdiff : (2 : ℝ) - bₙ = 1 / ((n : ℝ) + 1) := by dsimp only [bₙ]; ring
        rwa [hdiff] at h1
      rw [Real.dist_eq]
      have heq_diff : (1 - ω) * (∫ ξ in (0 : ℝ)..bₙ, f ω ξ) -
          (1 - ω) * (∫ ξ in (0 : ℝ)..2, f ω ξ) = -(1 - ω) * ∫ ξ in bₙ..2, f ω ξ := by
        rw [← hsplit]; ring
      rw [heq_diff, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hω_icc.2)]
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn_lt : (Mf + 1) / ε < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
      rw [div_lt_iff₀ hε] at hn_lt
      calc
        (1 - ω) * |∫ ξ in bₙ..2, f ω ξ| ≤ 1 * (Mf * (1 / ((n : ℝ) + 1))) :=
          mul_le_mul (by linarith [hω.1]) htail (abs_nonneg _) zero_le_one
        _ = Mf / ((n : ℝ) + 1) := by ring
        _ < ε := by rw [div_lt_iff₀ hn1_pos]; nlinarith
    refine hdom.mono' hmeas_outer (ae_restrict_of_forall_mem measurableSet_Ioc fun ω hω ↦ ?_)
    have hω_icc := Ioc_subset_Icc_self hω
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2)
      (f := f ω) (C := 2 * (Real.exp 2 * Real.exp (1 / 2))) fun ξ hξ ↦ by
        rw [uIoc_of_le (by norm_num)] at hξ
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg ω hω_icc ξ (Ioc_subset_Icc_self hξ))]
        exact hf_le_bound ω hω_icc ξ (Ioc_subset_Icc_self hξ)
    have hnonneg_int : 0 ≤ ∫ ξ in (0 : ℝ)..2, f ω ξ :=
      intervalIntegral.integral_nonneg (by norm_num) fun ξ hξ ↦ hf_nonneg ω hω_icc ξ hξ
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hnonneg_int] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hω_icc.2),
      abs_of_nonneg hnonneg_int]
    calc
      (1 - ω) * (∫ ξ in (0 : ℝ)..2, f ω ξ) ≤ 1 * (2 * (Real.exp 2 * Real.exp (1 / 2)) * 2) :=
        mul_le_mul (by linarith [hω.1]) h1 hnonneg_int zero_le_one
      _ = 4 * (Real.exp 2 * Real.exp (1 / 2)) := by ring
  have hT_cont := continuousOn_ageImmunityPropagator_prod (μ := example5Mortality 2) (γ := 1)
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (hμ_int_sub (by norm_num))
  obtain ⟨pT, _, hpT_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩⟩ hT_cont
  let c₀ : ℝ := ageImmunityPropagator (example5Mortality 2) 1 pT.1 pT.2
  have hc₀_pos : 0 < c₀ := ageImmunityPropagator_pos _ _ _ _
  have hs_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - p.2) * example5DFE 2 p.1 p.2)
      (Icc (1 / 8) (3 / 8) ×ˢ Icc (1 / 8) (3 / 8)) :=
    (continuousOn_const.sub continuous_snd.continuousOn).mul
      ((continuousOn_uncurry_example5DFE 2).comp continuous_id.continuousOn
        fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
          ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
  obtain ⟨ps, hps, hps_min⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(1 / 8, 1 / 8), ⟨by norm_num, by norm_num⟩⟩ hs_cont
  let m₀ : ℝ := (1 - ps.2) * example5DFE 2 ps.1 ps.2
  have hm₀_pos : 0 < m₀ := by
    have ha1 : 0 ≤ ps.1 := by linarith [hps.1.1]
    have ha2 : ps.1 ≤ 3 / 8 := hps.1.2
    have hw1 : 0 ≤ ps.2 := by linarith [hps.2.1]
    have hw2 : ps.2 ≤ 3 / 8 := hps.2.2
    have hexp_le : Real.exp ps.1 ≤ 8 / 5 := by
      have h1 := Real.exp_bound_div_one_sub_of_interval ha1 (by linarith : ps.1 < 1)
      have h2 : 1 / (1 - ps.1) ≤ 8 / 5 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    have h_sep : ps.2 ≤ Real.exp (-ps.1) := by
      have hpos2 : (0 : ℝ) < ps.2 := by linarith [hps.2.1]
      have hinv : (8 / 3 : ℝ) ≤ ps.2⁻¹ := by
        rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 8 / 3) hpos2]; linarith [hps.2.2]
      rw [Real.exp_neg, le_inv_comm₀ hpos2 (Real.exp_pos ps.1)]; linarith
    dsimp only [m₀]
    rw [example5DFE_of_lt_of_le (by linarith : ps.1 < 2) h_sep]
    have h1 : 0 < 1 - ps.2 * Real.exp ps.1 := by nlinarith [Real.exp_pos ps.1]
    have h2 : 0 < 1 - ps.2 := by linarith
    positivity
  have hmid_low : ∀ ω ∈ Icc (1 / 8 : ℝ) (3 / 8),
      (5 / 8 : ℝ) * ((1 / 4 : ℝ) * (c₀ * m₀)) ≤ (1 - ω) * ∫ ξ in (0 : ℝ)..2, f ω ξ := by
    intro ω hω
    have hω_icc : ω ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hf_sub : ∀ ξ ∈ Icc (1 / 2 : ℝ) (3 / 2), (1 / 4 : ℝ) * (c₀ * m₀) ≤ f ω ξ := by
      intro ξ hξ; dsimp only [f]; rw [ageImmunityMortalityInv_apply]
      have hT_b : ContinuousOn (fun b ↦ ageImmunityPropagator (example5Mortality 2) 1 ξ b)
          (Icc 0 (3 / 2)) :=
        hT_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun b hb ↦ ⟨⟨by linarith [hξ.1], hξ.2⟩, hb⟩
      have hs_b : ContinuousOn (fun b ↦ (1 - ω) * example5DFE 2 b ω) (Icc 0 (3 / 2)) :=
        continuousOn_const.mul ((continuousOn_uncurry_example5DFE 2).comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun b (hb : b ∈ Icc 0 (3 / 2)) ↦ by
            dsimp; exact ⟨⟨hb.1, by linarith [hb.2]⟩, hω_icc⟩))
      have h_ii_sub : IntervalIntegrable
          (fun b ↦ ageImmunityPropagator (example5Mortality 2) 1 ξ b *
            ((1 - ω) * example5DFE 2 b ω)) volume 0 ξ :=
        ((hT_b.mul hs_b).mono (Icc_subset_Icc_right hξ.2)).intervalIntegrable_of_Icc
          (by linarith [hξ.1])
      have hmono := intervalIntegral.integral_mono_interval (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8) (by linarith [hξ.1] : (3 / 8 : ℝ) ≤ ξ)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun b _ ↦ mul_nonneg
          (ageImmunityPropagator_pos _ _ _ _).le
          (mul_nonneg (sub_nonneg.mpr hω_icc.2) (example5DFE_nonneg 2 b ω)))
        h_ii_sub
      have hconst : (1 / 4 : ℝ) * (c₀ * m₀) ≤
          ∫ b in (1 / 8 : ℝ)..(3 / 8), ageImmunityPropagator (example5Mortality 2) 1 ξ b *
            ((1 - ω) * example5DFE 2 b ω) := by
        have hc_eq : (1 / 4 : ℝ) * (c₀ * m₀) = ∫ _ in (1 / 8 : ℝ)..(3 / 8), c₀ * m₀ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
        rw [hc_eq]
        refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
          (((hT_b.mul hs_b).mono
            (Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc
            (by norm_num))
          fun b hb ↦ mul_le_mul
            (hpT_min (a := (ξ, b))
              ⟨⟨by linarith [hξ.1], hξ.2⟩, ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩)
            (hps_min (a := (b, ω)) ⟨hb, hω⟩) hm₀_pos.le (ageImmunityPropagator_pos _ _ _ _).le
      exact hconst.trans hmono
    have hξ_mono := intervalIntegral.integral_mono_interval (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) ≤ 2)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ ↦
        hf_nonneg ω hω_icc ξ (Ioc_subset_Icc_self hξ))
      (hf_ii2 ω hω_icc)
    have hξ_const : (1 / 4 : ℝ) * (c₀ * m₀) ≤ ∫ ξ in (1 / 2 : ℝ)..(3 / 2), f ω ξ := by
      have hc_eq : (1 / 4 : ℝ) * (c₀ * m₀) =
          ∫ _ in (1 / 2 : ℝ)..(3 / 2), (1 / 4 : ℝ) * (c₀ * m₀) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      rw [hc_eq]
      exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((hf_ii2 ω hω_icc).mono_set (by
          rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
          exact Icc_subset_Icc (by norm_num) (by norm_num)))
        hf_sub
    calc
      (5 / 8 : ℝ) * ((1 / 4 : ℝ) * (c₀ * m₀)) ≤ (1 - ω) * ∫ ξ in (1 / 2 : ℝ)..(3 / 2), f ω ξ :=
        mul_le_mul (by linarith [hω.2]) hξ_const (by positivity) (by linarith [hω.2])
      _ ≤ (1 - ω) * ∫ ξ in (0 : ℝ)..2, f ω ξ :=
        mul_le_mul_of_nonneg_left hξ_mono (sub_nonneg.mpr hω_icc.2)
  have hfinal := (intervalIntegral.integral_mono_on (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8)
    intervalIntegrable_const
    (houter_ii.mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc (by norm_num) (by norm_num)))
    hmid_low).trans
    (intervalIntegral.integral_mono_interval (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) ≤ 3 / 8) (by norm_num : (3 / 8 : ℝ) ≤ 1)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun ω hω ↦
        mul_nonneg (sub_nonneg.mpr hω.2)
          (intervalIntegral.integral_nonneg (by norm_num) fun ξ hξ ↦
            hf_nonneg ω (Ioc_subset_Icc_self hω) ξ hξ))
      houter_ii)
  have hpos_lhs : 0 < ∫ _ in (1 / 8 : ℝ)..(3 / 8), (5 / 8 : ℝ) * ((1 / 4 : ℝ) * (c₀ * m₀)) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; positivity
  exact hpos_lhs.trans_le hfinal

end Examples6And7

end Papers.arxiv_2109_03206

end
