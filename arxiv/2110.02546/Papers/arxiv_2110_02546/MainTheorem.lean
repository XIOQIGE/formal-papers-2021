module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alp Arslan Kıraç, Fatma Ylmaz, "Inverse
   Problem For Dirichlet Boundary Value Problems", arXiv:2110.02546,
   https://arxiv.org/abs/2110.02546. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02546.Defs
public import Papers.arxiv_2110_02546.FourierCosine
public import Papers.arxiv_2110_02546.SpectralAsymptotics
public import Papers.arxiv_2110_02546.SeriesExpansion
public import Papers.arxiv_2110_02546.OffDiagonalEstimates
public import Papers.arxiv_2110_02546.MainEstimates

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Main Inverse Spectral Theorem (`Theorem \ref{maintheorem}`) for `arXiv:2110.02546`

Formalizes `Theorem \ref{maintheorem}` (`makale.tex:139-143`, proof at `makale.tex:537-551`) from
`arXiv:2110.02546` (*Inverse Problem For Dirichlet Boundary Value Problems*, Alp Arslan Kıraç and
Fatma Yılmaz): if `q ∈ W^{2,1}(0, 1)` satisfies `q(0) = q(1)` and `q'(0) = q'(1)`, and the
unperturbed Dirichlet spectrum `{(n π)² : n ≥ 1}` is contained in the Dirichlet spectrum of
`-y'' + q y` on `(0, 1)`, then `q = 0` almost everywhere on `(0, 1)` (equivalently `funW21 q = 0`
everywhere on `[0, 1]` and `toIntervalL2W21 q = 0`).

## Main declarations

* `Papers.arxiv_2110_02546.dirichletOdeSpectrum_funW21_eq_dirichletSpectrumL2`,
  `Papers.arxiv_2110_02546.dirichletOdeSpectrum_value_eq_dirichletSpectrumL2`: equivalence between
  the Carathéodory ODE Dirichlet spectrum and the `L²(0, 1)` variational Dirichlet spectrum for
  `q ∈ W^{2,1}(0, 1)`.
* `Papers.arxiv_2110_02546.eigval_eq_pi_sq_eventually_and_c0_zero`: Step 1 of the proof,
  deducing `c₀ = 0` and `λ_m = (m π)²` for all sufficiently large `m`.
* `Papers.arxiv_2110_02546.maintheorem`, `Papers.arxiv_2110_02546.maintheorem_ode`,
  `Papers.arxiv_2110_02546.maintheorem_ode_value`: `Theorem \ref{maintheorem}` in both `L²` and
  ODE spectral formulations.
* `Papers.arxiv_2110_02546.maintheorem_nonvacuous`,
  `Papers.arxiv_2110_02546.maintheorem_nontrivial_witness`: joint standing-hypothesis non-vacuity
  via `q = 0` and non-trivial `HasPeriodicJetW21` + `c₀ = 0` witness `q(x) = cos(2 π x)`.

## Source correspondence

Corresponds to `Theorem \ref{maintheorem}` (`makale.tex:139-143`) and its proof
(`makale.tex:537-551`), using the repaired asymptotic series from `SeriesExpansion.lean`
(see `Papers/arxiv_2110_02546/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Real Topology

namespace Papers.arxiv_2110_02546

/-! ### 1. ODE and `L²` Spectrum Equivalence for `W^{2,1}(0, 1)` Potentials -/

section Helpers

private lemma isDirichletEigenpair_congr_ae {q₁ q₂ : ℝ → ℝ}
    (hq : q₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] q₂)
    (hq₂ : IntegrableOn q₂ (Ioo (0 : ℝ) 1) volume) {lam : ℝ} {u u' : ℝ → ℝ}
    (h : IsDirichletEigenpair q₁ lam u u') :
    IsDirichletEigenpair q₂ lam u u' := by
  rw [isDirichletEigenpair_iff] at h ⊢
  obtain ⟨hsol, hu0, hu1, hu'0⟩ := h
  refine ⟨⟨hsol.1, hsol.2.1, hq₂, hsol.2.2.2.1, fun t ht ↦ ?_⟩, hu0, hu1, hu'0⟩
  rw [hsol.2.2.2.2 t ht]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : q₁ =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] q₂ := by rwa [← restrict_Ioo_eq_restrict_Ioc]
  rw [uIoc_of_le ht.1]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae] with s hs hst
  rw [hs ⟨hst.1, hst.2.trans ht.2⟩]

private lemma isNormalizedDirichletEigenpair_congr_ae {q₁ q₂ : ℝ → ℝ}
    (hq : q₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] q₂)
    (hq₂ : IntegrableOn q₂ (Ioo (0 : ℝ) 1) volume) {lam : ℝ} {u u' : ℝ → ℝ} {m : ℕ}
    (h : IsNormalizedDirichletEigenpair q₁ lam u u' m) :
    IsNormalizedDirichletEigenpair q₂ lam u u' m := by
  rw [isNormalizedDirichletEigenpair_iff] at h ⊢
  exact ⟨isDirichletEigenpair_congr_ae hq hq₂ h.1, h.2⟩

private lemma log_div_nat_tendsto :
    Tendsto (fun m : ℕ ↦ Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 / ε) ^ 2)
  refine ⟨max 1 N, fun m hmm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 N).trans hmm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hrt_pos : 0 < Real.sqrt (Real.sqrt (m : ℝ)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm_pos)
  have hlog_eq : Real.log (m : ℝ) = 4 * Real.log (Real.sqrt (Real.sqrt (m : ℝ))) := by
    have h1 := Real.log_pow (Real.sqrt (m : ℝ)) 2
    have h2 := Real.log_pow (Real.sqrt (Real.sqrt (m : ℝ))) 2
    rw [Real.sq_sqrt hm_pos.le] at h1
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at h2
    simp only [Nat.cast_ofNat] at h1 h2
    linarith
  have hlog_ub : Real.log (m : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (m : ℝ)) := by
    linarith [Real.log_le_sub_one_of_pos hrt_pos, hlog_eq]
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hm1)
  have hrr_le : Real.sqrt (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt hm_pos.le, hsqrt_ge1])
  have hdiv_ub : Real.log (m : ℝ) / (m : ℝ) ≤ 4 / Real.sqrt (m : ℝ) := by
    rw [div_le_div_iff₀ hm_pos (Real.sqrt_pos.mpr hm_pos)]
    calc Real.log (m : ℝ) * Real.sqrt (m : ℝ)
        ≤ (4 * Real.sqrt (Real.sqrt (m : ℝ))) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_ub (Real.sqrt_nonneg _)
      _ ≤ (4 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrr_le (by norm_num))
            (Real.sqrt_nonneg _)
      _ = 4 * (m : ℝ) := by rw [mul_assoc, ← sq, Real.sq_sqrt hm_pos.le]
  have hsqrt_gt : 4 / ε < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / ε)]
    exact Real.sqrt_lt_sqrt (by positivity)
      (hN.trans_le (by exact_mod_cast (le_max_right 1 N).trans hmm))
  have hlt : 4 / Real.sqrt (m : ℝ) < ε :=
    (div_lt_iff₀ (Real.sqrt_pos.mpr hm_pos)).mpr (by linarith [(div_lt_iff₀ hε).mp hsqrt_gt])
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hm_pos.le)]
  exact hdiv_ub.trans_lt hlt

private lemma log_cube_div_nat_tendsto :
    Tendsto (fun m : ℕ ↦ (Real.log (m : ℝ)) ^ 3 / (m : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((512 / ε) ^ 2)
  refine ⟨max 1 N, fun m hmm ↦ ?_⟩
  have hm1 : 1 ≤ m := (le_max_left 1 N).trans hmm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let r : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (m : ℝ)))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm_pos))
  have hr2 : r ^ 2 = Real.sqrt (Real.sqrt (m : ℝ)) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr4 : r ^ 4 = Real.sqrt (m : ℝ) := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hr8 : r ^ 8 = (m : ℝ) := by
    rw [show r ^ 8 = (r ^ 4) ^ 2 by ring, hr4, Real.sq_sqrt hm_pos.le]
  have hr_ge1 : 1 ≤ r := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have h2 : 1 ≤ Real.sqrt (m : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    have h3 : 1 ≤ Real.sqrt (Real.sqrt (m : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h2
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h3
  have hlog_eq : Real.log (m : ℝ) = 8 * Real.log r := by
    have h := Real.log_pow r 8
    rw [hr8] at h
    simpa only [Nat.cast_ofNat] using h
  have hlog_ub : Real.log (m : ℝ) ≤ 8 * r := by
    linarith [Real.log_le_sub_one_of_pos hr_pos, hlog_eq]
  have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
  have hcube_ub : (Real.log (m : ℝ)) ^ 3 ≤ 512 * Real.sqrt (m : ℝ) := by
    have h1 := pow_le_pow_left₀ hlog_nn hlog_ub 3
    have hr3_le : r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr_ge1 (by norm_num)
    rw [mul_pow, show (8 : ℝ) ^ 3 = 512 by norm_num] at h1
    calc (Real.log (m : ℝ)) ^ 3 ≤ 512 * r ^ 3 := h1
      _ ≤ 512 * r ^ 4 := by gcongr
      _ = 512 * Real.sqrt (m : ℝ) := by rw [hr4]
  have hdiv_ub : (Real.log (m : ℝ)) ^ 3 / (m : ℝ) ≤ 512 / Real.sqrt (m : ℝ) := by
    rw [div_le_div_iff₀ hm_pos (Real.sqrt_pos.mpr hm_pos)]
    calc (Real.log (m : ℝ)) ^ 3 * Real.sqrt (m : ℝ)
        ≤ (512 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right hcube_ub (Real.sqrt_nonneg _)
      _ = 512 * (m : ℝ) := by rw [mul_assoc, ← sq, Real.sq_sqrt hm_pos.le]
  have hsqrt_gt : 512 / ε < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 512 / ε)]
    exact Real.sqrt_lt_sqrt (by positivity)
      (hN.trans_le (by exact_mod_cast (le_max_right 1 N).trans hmm))
  have hlt : 512 / Real.sqrt (m : ℝ) < ε :=
    (div_lt_iff₀ (Real.sqrt_pos.mpr hm_pos)).mpr (by linarith [(div_lt_iff₀ hε).mp hsqrt_gt])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg hlog_nn 3) hm_pos.le)]
  exact hdiv_ub.trans_lt hlt

end Helpers

section SpectrumEquiv

/-- For `q ∈ W^{2,1}(0, 1)`, the Carathéodory ODE Dirichlet spectrum of `funW21 q` agrees with the
`L²(0, 1)` variational Dirichlet spectrum of `toIntervalL2W21 q`. -/
theorem dirichletOdeSpectrum_funW21_eq_dirichletSpectrumL2 (q : W21Unit) :
    dirichletOdeSpectrum (funW21 q) = dirichletSpectrumL2 (toIntervalL2W21 q) := by
  rw [← dirichletOdeSpectrum_eq_dirichletSpectrumL2 (toIntervalL2W21 q)]
  have := Real.isFiniteMeasure_restrict_Ioo 0 1
  have hL2_int : IntegrableOn (toIntervalL2W21 q : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (MeasureTheory.Lp.memLp (toIntervalL2W21 q)).integrable one_le_two
  ext lam; simp only [mem_dirichletOdeSpectrum_iff]
  constructor
  · rintro ⟨u, u', h⟩
    exact ⟨u, u', isDirichletEigenpair_congr_ae (toIntervalL2W21_ae q).symm hL2_int h⟩
  · rintro ⟨u, u', h⟩
    exact ⟨u, u', isDirichletEigenpair_congr_ae (toIntervalL2W21_ae q) (integrableOn_funW21 q) h⟩

/-- For `q ∈ W^{2,1}(0, 1)`, the Carathéodory ODE Dirichlet spectrum of the `Lp` representative
`TauCeti.Wkp.value 2 q` agrees with the `L²(0, 1)` variational Dirichlet spectrum of
`toIntervalL2W21 q`. -/
theorem dirichletOdeSpectrum_value_eq_dirichletSpectrumL2 (q : W21Unit) :
    dirichletOdeSpectrum (TauCeti.Wkp.value 2 q : ℝ → ℝ) =
      dirichletSpectrumL2 (toIntervalL2W21 q) := by
  rw [← dirichletOdeSpectrum_funW21_eq_dirichletSpectrumL2 q]
  have := Real.isFiniteMeasure_restrict_Ioo 0 1
  have hval_int : IntegrableOn (TauCeti.Wkp.value 2 q : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    (MeasureTheory.Lp.memLp (TauCeti.Wkp.value 2 q)).integrable le_rfl
  ext lam; simp only [mem_dirichletOdeSpectrum_iff]
  constructor
  · rintro ⟨u, u', h⟩
    exact ⟨u, u', isDirichletEigenpair_congr_ae (value_ae_eq_funW21 q) (integrableOn_funW21 q) h⟩
  · rintro ⟨u, u', h⟩
    exact ⟨u, u', isDirichletEigenpair_congr_ae (value_ae_eq_funW21 q).symm hval_int h⟩

end SpectrumEquiv

/-! ### 2. Step 1 (`makale.tex:539-541`): `c₀ = 0` and Asymptotic Index Alignment -/

section MainTheoremProof

/-- If `{(n π)² : n ≥ 1}` is contained in the Dirichlet spectrum of `q ∈ W^{2,1}(0, 1)`, then
`c₀ = ∫₀¹ q(x) dx = 0` and `λ_n = ((n + 1) π)²` for all sufficiently large `n` (generalizing
`HasPeriodicJetW21`). -/
theorem eigval_eq_pi_sq_eventually_and_c0_zero (q : W21Unit)
    (hspec : {(((n : ℝ) + 1) * Real.pi) ^ 2 | n : ℕ} ⊆
      dirichletSpectrumL2 (toIntervalL2W21 q)) :
    cosCoeff (funW21 q) 0 = 0 ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        SturmLiouville.eigval zero_lt_one 0 0 (toIntervalL2W21 q) n =
          (((n : ℝ) + 1) * Real.pi) ^ 2 := by
  let μ : ℕ → ℝ := SturmLiouville.eigval zero_lt_one 0 0 (toIntervalL2W21 q)
  let c₀ : ℝ := cosCoeff (funW21 q) 0
  have hμ_first : Tendsto (fun j : ℕ ↦ μ j - (((j : ℝ) + 1) * Real.pi) ^ 2) atTop (𝓝 c₀) := by
    obtain ⟨m₀, C, hC_nn, _, hasymp⟩ := eigval_first_order_asymptotic (integrableOn_funW21 q)
    have hc2m : Tendsto (fun j : ℕ ↦ cosCoeff (funW21 q) (2 * (j + 1 : ℕ))) atTop (𝓝 0) := by
      have hrl := (tendsto_integral_mul_cos_pi_atTop (integrableOn_funW21 q)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩ :
          Tendsto (fun j : ℕ ↦ 2 * (j + 1)) atTop atTop)
      exact hrl.congr fun j ↦ by simp [Function.comp_apply, cosCoeff_def]
    have hlog : Tendsto (fun j : ℕ ↦ C * (Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hcomp := (log_div_nat_tendsto.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩ :
          Tendsto (fun j : ℕ ↦ j + 1) atTop atTop)).const_mul C
      simpa only [Function.comp_apply, mul_zero] using hcomp
    have hbd : ∀ᶠ j : ℕ in atTop,
        |μ j - (((j : ℝ) + 1) * Real.pi) ^ 2 - c₀| ≤
          |cosCoeff (funW21 q) (2 * (j + 1 : ℕ))| +
            C * (Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      filter_upwards [eventually_ge_atTop m₀] with j hj
      have hnorm : IsNormalizedDirichletEigenpair (funW21 q) (μ j)
          (fun t ↦ SturmLiouville.energyRepL zero_lt_one 0 0
            (SturmLiouville.eigvec zero_lt_one 0 0 (toIntervalL2W21 q) j)
            (Set.projIcc 0 1 zero_le_one t))
          (fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one
            (SturmLiouville.eigvecWkp zero_lt_one 0 0 (toIntervalL2W21 q) j)
            (Set.projIcc 0 1 zero_le_one t))
          (j + 1) :=
        isNormalizedDirichletEigenpair_congr_ae (toIntervalL2W21_ae q) (integrableOn_funW21 q)
          (eigval_isNormalizedDirichletEigenpair (toIntervalL2W21 q) j)
      have h1 := hasymp (by omega : m₀ ≤ j + 1) hnorm
      have hc_eq : cosCoeff (funW21 q) (2 * ((j + 1 : ℕ) : ℤ)) =
          cosCoeff (funW21 q) (2 * (j + 1 : ℕ)) := rfl
      rw [hc_eq] at h1
      change |μ j - ((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + c₀ -
        cosCoeff (funW21 q) (2 * (j + 1 : ℕ)))| ≤ _ at h1
      have hrew : μ j - (((j : ℝ) + 1) * Real.pi) ^ 2 - c₀ =
          (μ j - ((((j + 1 : ℕ) : ℝ) * Real.pi) ^ 2 + c₀ -
            cosCoeff (funW21 q) (2 * (j + 1 : ℕ)))) -
            cosCoeff (funW21 q) (2 * (j + 1 : ℕ)) := by
        push_cast; ring
      rw [hrew]
      exact (abs_sub _ _).trans (by linarith [h1])
    have herr : Tendsto (fun j : ℕ ↦
        |cosCoeff (funW21 q) (2 * (j + 1 : ℕ))| +
          C * (Real.log ((j + 1 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa only [abs_zero, add_zero] using hc2m.abs.add hlog
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := c₀)).sub herr)
      (by simpa only [add_zero] using (tendsto_const_nhds (x := c₀)).add herr)
      (hbd.mono fun j hj ↦ by linarith [(abs_le.mp hj).1])
      (hbd.mono fun j hj ↦ by linarith [(abs_le.mp hj).2])
  have hex : ∀ n : ℕ, ∃ k : ℕ, μ k = (((n : ℝ) + 1) * Real.pi) ^ 2 := fun n ↦
    (mem_dirichletSpectrumL2_iff _ _).mp (hspec ⟨n, rfl⟩)
  choose k hk_eq using hex
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (μ b))
    refine ⟨N, fun n hn ↦ ?_⟩
    by_contra hkb
    have hk_lt : k n ≤ b := (not_le.mp hkb).le
    have hμ_le : μ (k n) ≤ μ b :=
      SturmLiouville.monotone_eigval zero_lt_one 0 0 (toIntervalL2W21 q) hk_lt
    have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hn_ge : (n : ℝ) + 1 ≤ (((n : ℝ) + 1) * Real.pi) ^ 2 := by
      have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) * Real.pi :=
        le_mul_of_one_le_right (by positivity) hpi_ge
      have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) * Real.pi :=
        le_trans (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1) h1
      exact h1.trans (by simpa only [sq] using le_mul_of_one_le_right (by positivity) h2)
    have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN_gt : μ b < (N : ℝ) := (le_max_right 0 (μ b)).trans_lt hN
    linarith [hk_eq n]
  have hcomp : Tendsto (fun n : ℕ ↦ μ (k n) - (((k n : ℝ) + 1) * Real.pi) ^ 2) atTop (𝓝 c₀) :=
    hμ_first.comp hk_top
  rw [Metric.tendsto_atTop] at hcomp
  obtain ⟨N₁, hN₁⟩ := hcomp 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (|c₀| + 1)
  have hk_ev : ∀ n : ℕ, max N₁ N₂ ≤ n → k n = n := fun n hn ↦ by
    by_contra hne
    have h1 := hN₁ n ((le_max_left _ _).trans hn)
    rw [Real.dist_eq] at h1
    have hpi_ge : (1 : ℝ) ≤ Real.pi ^ 2 := by
      have : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      nlinarith
    have hdiff_Z : (1 : ℤ) ≤ |((n : ℤ) + 1) - ((k n : ℤ) + 1)| := by
      have hnz : ((n : ℤ) + 1) - ((k n : ℤ) + 1) ≠ 0 := by omega
      exact Int.one_le_abs hnz
    have hsum_Z : ((n : ℤ) + 2) ≤ ((n : ℤ) + 1) + ((k n : ℤ) + 1) := by omega
    have hdiff_R : ((n : ℝ) + 2) ≤ |(((n : ℝ) + 1) ^ 2 - ((k n : ℝ) + 1) ^ 2)| := by
      have hfac : (((n : ℝ) + 1) ^ 2 - ((k n : ℝ) + 1) ^ 2) =
          (((n : ℤ) + 1 : ℝ) - ((k n : ℤ) + 1 : ℝ)) *
            (((n : ℤ) + 1 : ℝ) + ((k n : ℤ) + 1 : ℝ)) := by
        push_cast; ring
      rw [hfac, abs_mul]
      have hd1 : (1 : ℝ) ≤ |(((n : ℤ) + 1 : ℝ) - ((k n : ℤ) + 1 : ℝ))| := by
        have : (1 : ℝ) ≤ ((|((n : ℤ) + 1) - ((k n : ℤ) + 1)| : ℤ) : ℝ) := by exact_mod_cast hdiff_Z
        simpa only [Int.cast_abs, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one]
          using this
      have hd2 : ((n : ℝ) + 2) ≤ |(((n : ℤ) + 1 : ℝ) + ((k n : ℤ) + 1 : ℝ))| := by
        have hpos : (n : ℝ) + 2 ≤ ((n : ℤ) + 1 : ℝ) + ((k n : ℤ) + 1 : ℝ) := by
          exact_mod_cast hsum_Z
        exact hpos.trans (le_abs_self _)
      calc (n : ℝ) + 2 = 1 * ((n : ℝ) + 2) := (one_mul _).symm
        _ ≤ |(((n : ℤ) + 1 : ℝ) - ((k n : ℤ) + 1 : ℝ))| *
              |(((n : ℤ) + 1 : ℝ) + ((k n : ℤ) + 1 : ℝ))| :=
            mul_le_mul hd1 hd2 (by positivity) (by positivity)
    have hbig : |c₀| + 1 < |μ (k n) - (((k n : ℝ) + 1) * Real.pi) ^ 2| := by
      rw [hk_eq n, show (((n : ℝ) + 1) * Real.pi) ^ 2 - (((k n : ℝ) + 1) * Real.pi) ^ 2 =
        Real.pi ^ 2 * ((((n : ℝ) + 1) ^ 2 - ((k n : ℝ) + 1) ^ 2)) by ring,
        abs_mul, abs_of_nonneg (sq_nonneg Real.pi)]
      have hN2_le : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hn
      have hprod : ((n : ℝ) + 2) ≤ Real.pi ^ 2 * |(((n : ℝ) + 1) ^ 2 - ((k n : ℝ) + 1) ^ 2)| :=
        le_mul_of_one_le_left (by positivity) hpi_ge |>.trans
          (mul_le_mul_of_nonneg_left hdiff_R (sq_nonneg _))
      linarith [hN₂]
    have htri := abs_sub_le (μ (k n) - (((k n : ℝ) + 1) * Real.pi) ^ 2) c₀ 0
    rw [sub_zero, sub_zero] at htri
    linarith
  have hev_eq : ∀ n : ℕ, max N₁ N₂ ≤ n → μ n = (((n : ℝ) + 1) * Real.pi) ^ 2 := fun n hn ↦ by
    calc μ n = μ (k n) := congrArg μ (hk_ev n hn).symm
      _ = (((n : ℝ) + 1) * Real.pi) ^ 2 := hk_eq n
  have hzero_lim : Tendsto (fun n : ℕ ↦ μ n - (((n : ℝ) + 1) * Real.pi) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (max N₁ N₂)).mono fun n hn ↦ by
      dsimp only; rw [hev_eq n hn, sub_self])
  exact ⟨tendsto_nhds_unique hμ_first hzero_lim, max N₁ N₂, hev_eq⟩

/-- **`Theorem \ref{maintheorem}` (`makale.tex:139-143`, `L²` spectrum formulation)**: if
`q ∈ W^{2,1}(0, 1)` satisfies `q(0) = q(1)` and `q'(0) = q'(1)` (`HasPeriodicJetW21 q`), and
`{((n + 1) π)² : n : ℕ} ⊆ dirichletSpectrumL2 (toIntervalL2W21 q)`, then `q = 0` almost everywhere
on `(0, 1)` (together with `toIntervalL2W21 q = 0` and `funW21 q = 0` on `[0, 1]`). -/
theorem maintheorem (q : W21Unit) (hq : HasPeriodicJetW21 q)
    (hspec : {(((n : ℝ) + 1) * Real.pi) ^ 2 | n : ℕ} ⊆
      dirichletSpectrumL2 (toIntervalL2W21 q)) :
    (TauCeti.Wkp.value 2 q : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] 0 ∧
      toIntervalL2W21 q = 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = 0 := by
  obtain ⟨hc0, N, hev⟩ := eigval_eq_pi_sq_eventually_and_c0_zero q hspec
  let I₂ : ℝ := ∫ x in (0 : ℝ)..1, funW21 q x ^ 2
  have hI₂_nn : 0 ≤ I₂ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hI₂_le : ∀ δ > 0, I₂ / (4 * Real.pi ^ 2) ≤ δ := fun δ hδ ↦ by
    have hε : 0 < δ / 6 := div_pos hδ (by norm_num)
    obtain ⟨m₁, _, _, _, _, hasymp⟩ := dirichlet_eigenpair_asymptotics (integrableOn_funW21 q)
    obtain ⟨m₂, _, hlem1⟩ := lemma1_yilmaz_veliev_repaired (integrableOn_funW21 q)
    obtain ⟨m₃, _, hlem2⟩ := lemma2_estimates (TauCeti.Wkp.lowerOrder 1 q)
      (by simpa only [← funW21_eq_funW11] using hc0) (δ / 6) hε
    obtain ⟨m₄, _, hlem3⟩ := lemma3_estimates q hc0 (δ / 6) hε
    obtain ⟨m₅, C₅, hC₅_nn, _, hr3_bd⟩ := r3_asymptotic_bound (integrableOn_funW21 q)
    have hc2m_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 * cosCoeff (funW21 q) (2 * m))
        atTop (𝓝 0) :=
      tendsto_sq_mul_cosCoeff_even_funW21 hq
    rw [Metric.tendsto_atTop] at hc2m_lim
    obtain ⟨m₆, hm₆⟩ := hc2m_lim (δ / 6) hε
    have hr3_lim : Tendsto (fun m : ℕ ↦ 2 * C₅ * ((Real.log (m : ℝ)) ^ 3 / (m : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using log_cube_div_nat_tendsto.const_mul (2 * C₅)
    rw [Metric.tendsto_atTop] at hr3_lim
    obtain ⟨m₇, hm₇⟩ := hr3_lim (δ / 6) hε
    let m : ℕ := max (max (max m₁ m₂) (max m₃ m₄)) (max (max m₅ m₆) (max m₇ (N + 1)))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hmN : N ≤ m - 1 := by omega
    have hlam_val : SturmLiouville.eigval zero_lt_one 0 0 (toIntervalL2W21 q) (m - 1) =
        ((m : ℝ) * Real.pi) ^ 2 := by
      rw [hev (m - 1) hmN, show (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring]
    let lam : ℝ := SturmLiouville.eigval zero_lt_one 0 0 (toIntervalL2W21 q) (m - 1)
    let u : ℝ → ℝ := fun t ↦ SturmLiouville.energyRepL zero_lt_one 0 0
      (SturmLiouville.eigvec zero_lt_one 0 0 (toIntervalL2W21 q) (m - 1))
      (Set.projIcc 0 1 zero_le_one t)
    let u' : ℝ → ℝ := fun t ↦ TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one
      (SturmLiouville.eigvecWkp zero_lt_one 0 0 (toIntervalL2W21 q) (m - 1))
      (Set.projIcc 0 1 zero_le_one t)
    have hn_fun : IsNormalizedDirichletEigenpair (funW21 q) lam u u' m := by
      have h0 := eigval_isNormalizedDirichletEigenpair (toIntervalL2W21 q) (m - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h0
      exact isNormalizedDirichletEigenpair_congr_ae (toIntervalL2W21_ae q)
        (integrableOn_funW21 q) h0
    have hn_fun11 : IsNormalizedDirichletEigenpair
        (funW11 (TauCeti.Wkp.lowerOrder 1 q)) lam u u' m :=
      funW21_eq_funW11 q ▸ hn_fun
    obtain ⟨_, _, _, _, _, _, hsm_half, _, _⟩ := hasymp (by omega : m₁ ≤ m) hn_fun
    obtain ⟨_, _, _, _, _, hseries⟩ := hlem1 (by omega : m₂ ≤ m) hn_fun
    obtain ⟨hb1, hb2⟩ := hlem2 (by omega : m₃ ≤ m) hn_fun11
    obtain ⟨ha1, ha2⟩ := hlem3 (by omega : m₄ ≤ m) hn_fun
    have hr3 := hr3_bd (by omega : m₅ ≤ m) hn_fun
    have hc2m_bd : |cosCoeff (funW21 q) (2 * m)| ≤ (δ / 6) / (m : ℝ) ^ 2 := by
      have h6 := hm₆ m (by omega : m₆ ≤ m)
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (sq_pos_of_pos hm_pos)] at h6
      exact (le_div_iff₀' (sq_pos_of_pos hm_pos)).mpr h6.le
    have hr3_div_bd :
        |r3Sum (funW21 q) u m lam / ∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x)| ≤
          (δ / 6) / (m : ℝ) ^ 2 := by
      have h7 := hm₇ m (by omega : m₇ ≤ m)
      have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h7
      rw [abs_div]
      have hinv_le : |∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x)|⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hsm_half) (by norm_num)]
        linarith
      calc |r3Sum (funW21 q) u m lam| /
            |∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x)|
          ≤ 2 * |r3Sum (funW21 q) u m lam| := by
            rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
        _ ≤ 2 * (C₅ * (Real.log (m : ℝ) / (m : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left hr3 (by norm_num)
        _ = (2 * C₅ * ((Real.log (m : ℝ)) ^ 3 / (m : ℝ))) / (m : ℝ) ^ 2 := by
            field_simp [hm_ne]
        _ ≤ (δ / 6) / (m : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h7.le (sq_nonneg _)
    have hid : I₂ / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) =
        cosCoeff (funW21 q) (2 * m) -
          (a1Sum (funW21 q) m lam - (1 / ((2 * (m : ℝ)) ^ 2 * Real.pi ^ 2)) * I₂) +
          b1Sum (funW11 (TauCeti.Wkp.lowerOrder 1 q)) m lam -
          a2Sum (funW21 q) m lam +
          b2Sum (funW11 (TauCeti.Wkp.lowerOrder 1 q)) m lam -
          r3Sum (funW21 q) u m lam /
            (∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x)) := by
      have hzero : ((m : ℝ) * Real.pi) ^ 2 - lam = 0 := by dsimp [lam]; rw [hlam_val, sub_self]
      rw [← funW21_eq_funW11 q]
      have hid' : (1 / ((2 * (m : ℝ)) ^ 2 * Real.pi ^ 2)) * I₂ =
          I₂ / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) := by
        field_simp [hm_ne, Real.pi_ne_zero]; ring
      linarith [hseries, hc0, hzero, hid']
    have hsum_le : I₂ / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) ≤ δ / (m : ℝ) ^ 2 := by
      calc I₂ / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2)
          ≤ |I₂ / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2)| := le_abs_self _
        _ ≤ |cosCoeff (funW21 q) (2 * m)| +
              |a1Sum (funW21 q) m lam - (1 / ((2 * (m : ℝ)) ^ 2 * Real.pi ^ 2)) * I₂| +
              |b1Sum (funW11 (TauCeti.Wkp.lowerOrder 1 q)) m lam| +
              |a2Sum (funW21 q) m lam| +
              |b2Sum (funW11 (TauCeti.Wkp.lowerOrder 1 q)) m lam| +
              |r3Sum (funW21 q) u m lam /
                (∫ x in (0 : ℝ)..1, u x * Real.sin ((m : ℝ) * Real.pi * x))| := by
            rw [hid]
            exact (abs_sub _ _).trans <| add_le_add ((abs_add_le _ _).trans <|
              add_le_add ((abs_sub _ _).trans <| add_le_add ((abs_add_le _ _).trans <|
                add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl) le_rfl
        _ ≤ δ / (m : ℝ) ^ 2 := by
            linarith [hc2m_bd, ha1, hb1, ha2, hb2, hr3_div_bd,
              show 6 * ((δ / 6) / (m : ℝ) ^ 2) = δ / (m : ℝ) ^ 2 by ring]
    have hmul := mul_le_mul_of_nonneg_right hsum_le (sq_nonneg (m : ℝ))
    rwa [show I₂ / (4 * Real.pi ^ 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 2 = I₂ / (4 * Real.pi ^ 2) by
        field_simp [hm_ne, Real.pi_ne_zero],
      div_mul_cancel₀ _ (pow_ne_zero 2 hm_ne)] at hmul
  have hI₂_eq : I₂ = 0 := by
    have hle0 : I₂ / (4 * Real.pi ^ 2) ≤ 0 := le_of_forall_pos_le_add fun δ hδ ↦ by
      simpa only [zero_add] using hI₂_le δ hδ
    have h0 : I₂ / (4 * Real.pi ^ 2) = 0 := le_antisymm hle0 (div_nonneg hI₂_nn (by positivity))
    exact (div_eq_zero_iff.mp h0).resolve_right (by positivity)
  have hsq_ae : (fun x ↦ funW21 q x ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    have hsq_int : IntervalIntegrable (fun x ↦ funW21 q x ^ 2) volume 0 1 :=
      ((continuous_funW21 q).pow 2).intervalIntegrable 0 1
    have h1 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_int).mp hI₂_eq
    rw [Ioc_eq_empty (by norm_num : ¬ (1 : ℝ) < 0), union_empty,
      ← restrict_Ioo_eq_restrict_Ioc] at h1
    exact h1
  have hsq_Icc : EqOn (fun x ↦ funW21 q x ^ 2) 0 (Icc (0 : ℝ) 1) :=
    (Measure.eqOn_open_of_ae_eq hsq_ae isOpen_Ioo
      (((continuous_funW21 q).pow 2).continuousOn.mono Ioo_subset_Icc_self)
      continuousOn_const).of_subset_closure ((continuous_funW21 q).pow 2).continuousOn
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  have hfun_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = 0 := fun x hx ↦
    sq_eq_zero_iff.mp (hsq_Icc hx)
  have hL2_zero : toIntervalL2W21 q = 0 := by
    apply Lp.ext
    filter_upwards [toIntervalL2W21_ae q, ae_restrict_mem measurableSet_Ioo,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx hxI hz
    rw [hx, hz, Pi.zero_apply, hfun_Icc x (Ioo_subset_Icc_self hxI)]
  have hval_ae : (TauCeti.Wkp.value 2 q : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    filter_upwards [value_ae_eq_funW21 q, ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [hx, Pi.zero_apply, hfun_Icc x (Ioo_subset_Icc_self hxI)]
  exact ⟨hval_ae, hL2_zero, hfun_Icc⟩

/-- **`Theorem \ref{maintheorem}` (ODE spectrum on `funW21 q`)**: Carathéodory ODE formulation of
the inverse uniqueness theorem. -/
theorem maintheorem_ode (q : W21Unit) (hq : HasPeriodicJetW21 q)
    (hspec : {(((n : ℝ) + 1) * Real.pi) ^ 2 | n : ℕ} ⊆ dirichletOdeSpectrum (funW21 q)) :
    (TauCeti.Wkp.value 2 q : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] 0 ∧
      toIntervalL2W21 q = 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = 0 :=
  maintheorem q hq (by rwa [← dirichletOdeSpectrum_funW21_eq_dirichletSpectrumL2 q])

/-- **`Theorem \ref{maintheorem}` (ODE spectrum on `TauCeti.Wkp.value 2 q`)**: Carathéodory ODE
formulation directly on the `W^{2,1}(0, 1)` weak-derivative carrier value. -/
theorem maintheorem_ode_value (q : W21Unit) (hq : HasPeriodicJetW21 q)
    (hspec : {(((n : ℝ) + 1) * Real.pi) ^ 2 | n : ℕ} ⊆
      dirichletOdeSpectrum (TauCeti.Wkp.value 2 q : ℝ → ℝ)) :
    (TauCeti.Wkp.value 2 q : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)] 0 ∧
      toIntervalL2W21 q = 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = 0 :=
  maintheorem q hq (by rwa [← dirichletOdeSpectrum_value_eq_dirichletSpectrumL2 q])

end MainTheoremProof

/-! ### 3. Standing-Hypothesis Non-Vacuity and Non-Trivial Witness -/

section NonVacuity

/-- **Standing-hypothesis non-vacuity for `Theorem \ref{maintheorem}`**: `q = 0 ∈ W^{2,1}(0, 1)`
satisfies `HasPeriodicJetW21 0` and has Dirichlet spectrum `{(n + 1)² π² : n ∈ ℕ}`. -/
theorem maintheorem_nonvacuous :
    ∃ q : W21Unit, HasPeriodicJetW21 q ∧
      {(((n : ℝ) + 1) * Real.pi) ^ 2 | n : ℕ} ⊆
        dirichletSpectrumL2 (toIntervalL2W21 q) := by
  have hrep0 : repW21 (0 : W21Unit) = 0 := by
    rw [repW21_def]
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ 0).2 ?_
    rw [TauCeti.Wkp.value_lowerOrder_one, ← TauCeti.Wkp.valueL_apply, map_zero]
    filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 1
      (volume.restrict (Ioo (0 : ℝ) 1))] with x hx
    rw [hx]; rfl
  refine ⟨0, ?_, ?_⟩
  · rw [hasPeriodicJetW21_iff, hrep0, derivRepW21_def, map_zero]
    exact ⟨rfl, rfl⟩
  · have hL2_0 : toIntervalL2W21 (0 : W21Unit) = 0 := by
      apply Lp.ext
      filter_upwards [toIntervalL2W21_ae (0 : W21Unit),
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx hz
      have hf0 : funW21 (0 : W21Unit) x = 0 := by rw [funW21_apply, hrep0]; rfl
      rw [hx, hf0, hz, Pi.zero_apply]
    rintro _ ⟨n, rfl⟩
    rw [mem_dirichletSpectrumL2_iff, hL2_0]
    exact ⟨n, dirichlet_eigval_zero_potential_unit n⟩

/-- **Non-triviality of `HasPeriodicJetW21` + `c₀ = 0`**: `q(x) = cos(2 π x) ∈ W^{2,1}(0, 1)`
satisfies `HasPeriodicJetW21 q`, `cosCoeff (funW21 q) 0 = 0`, and `funW21 q 0 = 1 ≠ 0`, so its
Dirichlet spectrum cannot contain `{((n + 1) π)² : n ∈ ℕ}`. -/
theorem maintheorem_nontrivial_witness :
    ∃ q : W21Unit, HasPeriodicJetW21 q ∧ cosCoeff (funW21 q) 0 = 0 ∧
      funW21 q 0 = 1 ∧
      ¬ ({(((n : ℝ) + 1) * Real.pi) ^ 2 | n : ℕ} ⊆
          dirichletSpectrumL2 (toIntervalL2W21 q)) := by
  let qf : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  let dq : ℝ → ℝ := fun x ↦ -2 * Real.pi * Real.sin (2 * Real.pi * x)
  let ddq : ℝ → ℝ := fun x ↦ -4 * Real.pi ^ 2 * Real.cos (2 * Real.pi * x)
  have hqf_cont : Continuous qf := by fun_prop
  have hdq_cont : Continuous dq := by fun_prop
  have hddq_cont : Continuous ddq := by fun_prop
  have hd1 : deriv qf = dq := funext fun x ↦
    (((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi))).congr_deriv
      (by dsimp [dq]; ring)).deriv
  have hd2 : iteratedDeriv 2 qf = ddq := funext fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact ((((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi))).const_mul (-2 * Real.pi)).congr_deriv
      (by dsimp [ddq]; ring)).deriv
  have hcd : ContDiffOn ℝ 2 qf (Ioo 0 1) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn
  have h0 : MemLp qf 1 (volume.restrict (Ioo (0 : ℝ) 1)) := memLp_one_iff_integrable.mpr
    (hqf_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have h1 : MemLp (deriv qf) 1 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hd1]; exact memLp_one_iff_integrable.mpr
      (hdq_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  have h2 : MemLp (iteratedDeriv 2 qf) 1 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [hd2]; exact memLp_one_iff_integrable.mpr
      (hddq_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  obtain ⟨q, hq0, hq1, _⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hcd h0 h1 h2
  let qC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ qf t.1, hqf_cont.comp continuous_subtype_val⟩
  let dqC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ dq t.1, hdq_cont.comp continuous_subtype_val⟩
  have hrep : repW21 q = qC := by
    rw [repW21_def]
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ qC).2 ?_
    rw [TauCeti.Wkp.value_lowerOrder_one]
    filter_upwards [hq0, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht]; simp only [qC, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one
      (Ioo_subset_Icc_self htI)]
  have hdrep : derivRepW21 q = dqC := by
    rw [derivRepW21_def, TauCeti.Wkp.derivIntervalRepresentativeL_def]
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one _ dqC).2 ?_
    rw [TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hq1, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, hd1]; simp only [dqC, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one
      (Ioo_subset_Icc_self htI)]
  have hper : HasPeriodicJetW21 q := by
    rw [hasPeriodicJetW21_iff, hrep, hdrep]
    simp [qC, dqC, qf, dq, Real.cos_two_pi, Real.sin_two_pi]
  have hq_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, funW21 q x = Real.cos (2 * Real.pi * x) := fun x hx ↦ by
    rw [funW21_apply, hrep, projIcc_of_mem zero_le_one hx]; rfl
  have hc0 : cosCoeff (funW21 q) 0 = 0 := by
    rw [cosCoeff_zero]
    have hcongr : ∫ x in (0 : ℝ)..1, funW21 q x =
        ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * x) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx; exact hq_pt x hx
    rw [hcongr]
    have hder : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) / (2 * Real.pi))
          (Real.cos (2 * Real.pi * x)) x := fun x _ ↦
      (((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
        ((hasDerivAt_id x).const_mul (2 * Real.pi))).div_const (2 * Real.pi)).congr_deriv
        (by field_simp [Real.pi_ne_zero])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hqf_cont.intervalIntegrable 0 1)]
    simp [Real.sin_two_pi]
  have hq0_val : funW21 q 0 = 1 := by
    rw [hq_pt 0 (left_mem_Icc.mpr zero_le_one)]; simp
  refine ⟨q, hper, hc0, hq0_val, fun hspec ↦ ?_⟩
  have h0 := (maintheorem q hper hspec).2.2 0 (left_mem_Icc.mpr zero_le_one)
  linarith

end NonVacuity

end Papers.arxiv_2110_02546

end
