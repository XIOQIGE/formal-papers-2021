module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.LayerDerivatives

import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Screened Laplace Operator Spectra, Evaluation Formulas, and Derivative Spectra

Complete unconditional proofs of `lemma:spectra` (`background.tex:210-221`), `thm:LayerSpec`
(`background.tex:224-239`), radial Bessel identifications (`Appendix.tex:27-90`), and Appendix B
normal-derivative spectra (`SL'_λ`, `DL'_λ`, `Appendix.tex:110-122`), together with complex lifts
(`sphereSLC`, `sphereDLC`, `sphereSL'C`, `sphereDL'C`, `unitSLC`, `unitDLC`, `unitSL'C`,
`unitDL'C`, `particlesSLC`, `particlesDLC`, `particlesSL'C`, `particlesDL'C`) evaluated on
`paperHarmonicOnSphere n m` and `paperSphericalHarmonic n m θ φ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Bessel Identification of `slRad` and `dlRad` (`Appendix.tex:27-90`) -/

section BesselIdentification

private lemma tendsto_modSphBesselI_mul_nhds {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun r : ℝ ↦ modSphBesselI n (lam * r)) (𝓝 1) (𝓝 (modSphBesselI n lam)) := by
  have h1 : (0 : ℝ) < lam * 1 := by positivity
  have hc : ContinuousAt (modSphBesselI n) (lam * 1) :=
    (contDiffOn_modSphBesselI n).continuousOn.continuousAt (isOpen_Ioi.mem_nhds h1)
  have h0 : ContinuousAt (fun r : ℝ ↦ modSphBesselI n (lam * r)) 1 :=
    hc.comp (continuous_const.mul continuous_id).continuousAt
  simpa using h0.tendsto

private lemma tendsto_modSphBesselK_mul_nhds {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun r : ℝ ↦ modSphBesselK n (lam * r)) (𝓝 1) (𝓝 (modSphBesselK n lam)) := by
  have h1 : (0 : ℝ) < lam * 1 := by positivity
  have hc : ContinuousAt (modSphBesselK n) (lam * 1) :=
    (contDiffOn_modSphBesselK n).continuousOn.continuousAt (isOpen_Ioi.mem_nhds h1)
  have h0 : ContinuousAt (fun r : ℝ ↦ modSphBesselK n (lam * r)) 1 :=
    hc.comp (continuous_const.mul continuous_id).continuousAt
  simpa using h0.tendsto

private lemma tendsto_deriv_modSphBesselI_mul_nhds {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun r : ℝ ↦ lam * deriv (modSphBesselI n) (lam * r)) (𝓝 1)
      (𝓝 (lam * deriv (modSphBesselI n) lam)) := by
  have h1 : (0 : ℝ) < lam * 1 := by positivity
  have hcd : ContDiffOn ℝ ∞ (deriv (modSphBesselI n)) (Set.Ioi 0) :=
    (contDiffOn_modSphBesselI n).deriv_of_isOpen isOpen_Ioi (by simp)
  have hc1 : ContinuousAt (deriv (modSphBesselI n)) (lam * 1) :=
    hcd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds h1)
  have h0 : ContinuousAt (fun r : ℝ ↦ lam * deriv (modSphBesselI n) (lam * r)) 1 :=
    continuousAt_const.mul (hc1.comp (continuous_const.mul continuous_id).continuousAt)
  simpa using h0.tendsto

private lemma tendsto_deriv_modSphBesselK_mul_nhds {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun r : ℝ ↦ lam * deriv (modSphBesselK n) (lam * r)) (𝓝 1)
      (𝓝 (lam * deriv (modSphBesselK n) lam)) := by
  have h1 : (0 : ℝ) < lam * 1 := by positivity
  have hcd : ContDiffOn ℝ ∞ (deriv (modSphBesselK n)) (Set.Ioi 0) :=
    (contDiffOn_modSphBesselK n).deriv_of_isOpen isOpen_Ioi (by simp)
  have hc1 : ContinuousAt (deriv (modSphBesselK n)) (lam * 1) :=
    hcd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds h1)
  have h0 : ContinuousAt (fun r : ℝ ↦ lam * deriv (modSphBesselK n) (lam * r)) 1 :=
    continuousAt_const.mul (hc1.comp (continuous_const.mul continuous_id).continuousAt)
  simpa using h0.tendsto

private lemma slRad_bessel_coeffs (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ r > 1, slRad n lam r =
      (2 * lam * modSphBesselI n lam / Real.pi) * modSphBesselK n (lam * r)) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, slRad n lam r =
      (2 * lam * modSphBesselK n lam / Real.pi) * modSphBesselI n (lam * r)) := by
  obtain ⟨a_o, ha_o⟩ := exists_const_slRad_outer n hlam
  obtain ⟨a_i, ha_i⟩ := exists_const_slRad_inner n hlam
  have hcont_o : Tendsto (slRad n lam) (𝓝[>] 1) (𝓝 (a_o * modSphBesselK n lam)) := by
    refine (((tendsto_modSphBesselK_mul_nhds hlam).const_mul a_o).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    exact (ha_o r hr).symm
  have hcont_i : Tendsto (slRad n lam) (𝓝[<] 1) (𝓝 (a_i * modSphBesselI n lam)) := by
    refine (((tendsto_modSphBesselI_mul_nhds hlam).const_mul a_i).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (ha_i r hr).symm
  have h1_o : a_o * modSphBesselK n lam = slRad n lam 1 :=
    tendsto_nhds_unique hcont_o ((tendsto_slRad_nhds n hlam.le).mono_left nhdsWithin_le_nhds)
  have h1_i : a_i * modSphBesselI n lam = slRad n lam 1 :=
    tendsto_nhds_unique hcont_i ((tendsto_slRad_nhds n hlam.le).mono_left nhdsWithin_le_nhds)
  have h1 : a_o * modSphBesselK n lam - a_i * modSphBesselI n lam = 0 := by linarith
  have hd_o : Tendsto (deriv (slRad n lam)) (𝓝[>] 1)
      (𝓝 (a_o * lam * deriv (modSphBesselK n) lam)) := by
    have hev : deriv (slRad n lam) =ᶠ[𝓝[>] (1 : ℝ)]
        fun r ↦ a_o * (lam * deriv (modSphBesselK n) (lam * r)) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
      have heq : (fun y ↦ a_o * modSphBesselK n (lam * y)) =ᶠ[𝓝 r] slRad n lam := by
        filter_upwards [eventually_gt_nhds hr] with y hy using (ha_o y hy).symm
      rw [← deriv_modSphBesselK_mul n hlam (zero_lt_one.trans hr)]
      have hd : DifferentiableAt ℝ (fun y ↦ modSphBesselK n (lam * y)) r :=
        (differentiableAt_modSphBesselK n (mul_pos hlam (zero_lt_one.trans hr))).comp r
          (differentiableAt_id.const_mul lam)
      exact (heq.symm.deriv_eq).trans (deriv_const_mul a_o hd)
    have hlim := ((tendsto_deriv_modSphBesselK_mul_nhds (n := n) hlam).const_mul a_o).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
    rw [← mul_assoc] at hlim
    exact hlim.congr' hev.symm
  have hd_i : Tendsto (deriv (slRad n lam)) (𝓝[<] 1)
      (𝓝 (a_i * lam * deriv (modSphBesselI n) lam)) := by
    have hev : deriv (slRad n lam) =ᶠ[𝓝[<] (1 : ℝ)]
        fun r ↦ a_i * (lam * deriv (modSphBesselI n) (lam * r)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have heq : (fun y ↦ a_i * modSphBesselI n (lam * y)) =ᶠ[𝓝 r] slRad n lam := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy using (ha_i y hy).symm
      rw [← deriv_modSphBesselI_mul n hlam hr.1]
      have hd : DifferentiableAt ℝ (fun y ↦ modSphBesselI n (lam * y)) r :=
        (differentiableAt_modSphBesselI n (mul_pos hlam hr.1)).comp r
          (differentiableAt_id.const_mul lam)
      exact (heq.symm.deriv_eq).trans (deriv_const_mul a_i hd)
    have hlim := ((tendsto_deriv_modSphBesselI_mul_nhds (n := n) hlam).const_mul a_i).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
    rw [← mul_assoc] at hlim
    exact hlim.congr' hev.symm
  have hd_eq_o := tendsto_nhds_unique hd_o (tendsto_deriv_slRad_nhdsGT n hlam.le)
  have hd_eq_i := tendsto_nhds_unique hd_i (tendsto_deriv_slRad_nhdsLT n hlam.le)
  have h2 : a_o * lam * deriv (modSphBesselK n) lam -
      a_i * lam * deriv (modSphBesselI n) lam = -1 := by linarith
  obtain ⟨hao_eq, hai_eq⟩ := solve_singleLayer_jump_system n hlam h1 h2
  exact ⟨fun r hr ↦ hao_eq ▸ ha_o r hr, fun r hr ↦ hai_eq ▸ ha_i r hr⟩

/-- Exterior radial eigenvalue of `unitSL` (`thm:LayerSpec`, `Appendix.tex:30, 58`):
`slRad n lam r = (2 λ i_n(λ) / π) k_n(λ r)` for `r > 1`. -/
theorem slRad_eq_outer (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 1 < r) :
    slRad n lam r = (2 * lam * modSphBesselI n lam / Real.pi) * modSphBesselK n (lam * r) :=
  (slRad_bessel_coeffs n hlam).1 r hr

/-- Interior radial eigenvalue of `unitSL` (`thm:LayerSpec`, `Appendix.tex:31, 58`):
`slRad n lam r = (2 λ k_n(λ) / π) i_n(λ r)` for `0 < r < 1`. -/
theorem slRad_eq_inner (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    slRad n lam r = (2 * lam * modSphBesselK n lam / Real.pi) * modSphBesselI n (lam * r) :=
  (slRad_bessel_coeffs n hlam).2 r hr

/-- Surface radial eigenvalue of `unitSL` (`lemma:spectra`, `background.tex:218`):
`slRad n lam 1 = 2 λ k_n(λ) i_n(λ) / π`. -/
theorem slRad_one_eq (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    slRad n lam 1 = 2 * lam * modSphBesselK n lam * modSphBesselI n lam / Real.pi := by
  have hlim : Tendsto (slRad n lam) (𝓝[>] 1)
      (𝓝 ((2 * lam * modSphBesselI n lam / Real.pi) * modSphBesselK n lam)) := by
    refine (((tendsto_modSphBesselK_mul_nhds hlam).const_mul
      (2 * lam * modSphBesselI n lam / Real.pi)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    exact (slRad_eq_outer n hlam hr).symm
  have heq := tendsto_nhds_unique ((tendsto_slRad_nhds n hlam.le).mono_left nhdsWithin_le_nhds) hlim
  rw [heq]; ring

private lemma dlRad_bessel_coeffs (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ r > 1, dlRad n lam r =
      (2 * lam ^ 2 * deriv (modSphBesselI n) lam / Real.pi) * modSphBesselK n (lam * r)) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, dlRad n lam r =
      (2 * lam ^ 2 * deriv (modSphBesselK n) lam / Real.pi) * modSphBesselI n (lam * r)) := by
  obtain ⟨a_o, ha_o⟩ := exists_const_dlRad_outer n hlam
  obtain ⟨a_i, ha_i⟩ := exists_const_dlRad_inner n hlam
  have hcont_o : Tendsto (dlRad n lam) (𝓝[>] 1) (𝓝 (a_o * modSphBesselK n lam)) := by
    refine (((tendsto_modSphBesselK_mul_nhds hlam).const_mul a_o).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    exact (ha_o r hr).symm
  have hcont_i : Tendsto (dlRad n lam) (𝓝[<] 1) (𝓝 (a_i * modSphBesselI n lam)) := by
    refine (((tendsto_modSphBesselI_mul_nhds hlam).const_mul a_i).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (ha_i r hr).symm
  have h1_o := tendsto_nhds_unique hcont_o (tendsto_dlRad_nhdsGT n hlam.le)
  have h1_i := tendsto_nhds_unique hcont_i (tendsto_dlRad_nhdsLT n hlam.le)
  have h1 : a_o * modSphBesselK n lam - a_i * modSphBesselI n lam = 1 := by linarith
  obtain ⟨L, hL_gt, hL_lt⟩ := tendsto_deriv_dlRad_nhds n hlam.le
  have hd_o : Tendsto (deriv (dlRad n lam)) (𝓝[>] 1)
      (𝓝 (a_o * lam * deriv (modSphBesselK n) lam)) := by
    have hev : deriv (dlRad n lam) =ᶠ[𝓝[>] (1 : ℝ)]
        fun r ↦ a_o * (lam * deriv (modSphBesselK n) (lam * r)) := by
      filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
      have heq : (fun y ↦ a_o * modSphBesselK n (lam * y)) =ᶠ[𝓝 r] dlRad n lam := by
        filter_upwards [eventually_gt_nhds hr] with y hy using (ha_o y hy).symm
      rw [← deriv_modSphBesselK_mul n hlam (zero_lt_one.trans hr)]
      have hd : DifferentiableAt ℝ (fun y ↦ modSphBesselK n (lam * y)) r :=
        (differentiableAt_modSphBesselK n (mul_pos hlam (zero_lt_one.trans hr))).comp r
          (differentiableAt_id.const_mul lam)
      exact (heq.symm.deriv_eq).trans (deriv_const_mul a_o hd)
    have hlim := ((tendsto_deriv_modSphBesselK_mul_nhds (n := n) hlam).const_mul a_o).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
    rw [← mul_assoc] at hlim
    exact hlim.congr' hev.symm
  have hd_i : Tendsto (deriv (dlRad n lam)) (𝓝[<] 1)
      (𝓝 (a_i * lam * deriv (modSphBesselI n) lam)) := by
    have hev : deriv (dlRad n lam) =ᶠ[𝓝[<] (1 : ℝ)]
        fun r ↦ a_i * (lam * deriv (modSphBesselI n) (lam * r)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have heq : (fun y ↦ a_i * modSphBesselI n (lam * y)) =ᶠ[𝓝 r] dlRad n lam := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy using (ha_i y hy).symm
      rw [← deriv_modSphBesselI_mul n hlam hr.1]
      have hd : DifferentiableAt ℝ (fun y ↦ modSphBesselI n (lam * y)) r :=
        (differentiableAt_modSphBesselI n (mul_pos hlam hr.1)).comp r
          (differentiableAt_id.const_mul lam)
      exact (heq.symm.deriv_eq).trans (deriv_const_mul a_i hd)
    have hlim := ((tendsto_deriv_modSphBesselI_mul_nhds (n := n) hlam).const_mul a_i).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
    rw [← mul_assoc] at hlim
    exact hlim.congr' hev.symm
  have hd_eq_o := tendsto_nhds_unique hd_o hL_gt
  have hd_eq_i := tendsto_nhds_unique hd_i hL_lt
  have h2 : a_o * lam * deriv (modSphBesselK n) lam -
      a_i * lam * deriv (modSphBesselI n) lam = 0 := by linarith
  obtain ⟨hao_eq, hai_eq⟩ := solve_doubleLayer_jump_system n hlam h1 h2
  exact ⟨fun r hr ↦ hao_eq ▸ ha_o r hr, fun r hr ↦ hai_eq ▸ ha_i r hr⟩

/-- Exterior radial eigenvalue of `unitDL` (`thm:LayerSpec`, `Appendix.tex:87`):
`dlRad n lam r = (2 λ² i'_n(λ) / π) k_n(λ r)` for `r > 1`. -/
theorem dlRad_eq_outer (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : 1 < r) :
    dlRad n lam r =
      (2 * lam ^ 2 * deriv (modSphBesselI n) lam / Real.pi) * modSphBesselK n (lam * r) :=
  (dlRad_bessel_coeffs n hlam).1 r hr

/-- Interior radial eigenvalue of `unitDL` (`thm:LayerSpec`, `Appendix.tex:88`):
`dlRad n lam r = (2 λ² k'_n(λ) / π) i_n(λ r)` for `0 < r < 1`. -/
theorem dlRad_eq_inner (n : ℕ) {lam r : ℝ} (hlam : 0 < lam) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    dlRad n lam r =
      (2 * lam ^ 2 * deriv (modSphBesselK n) lam / Real.pi) * modSphBesselI n (lam * r) :=
  (dlRad_bessel_coeffs n hlam).2 r hr

/-- Exterior limit eigenvalue `DL⁺_λ` (`lemma:spectra`, `background.tex:218`):
`dlRad n lam 1 + 1 / 2 = 2 λ² i'_n(λ) k_n(λ) / π`. -/
theorem dlRad_one_plus_half_eq (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    dlRad n lam 1 + 1 / 2 =
      2 * lam ^ 2 * deriv (modSphBesselI n) lam * modSphBesselK n lam / Real.pi := by
  have hlim : Tendsto (dlRad n lam) (𝓝[>] 1)
      (𝓝 ((2 * lam ^ 2 * deriv (modSphBesselI n) lam / Real.pi) * modSphBesselK n lam)) := by
    refine (((tendsto_modSphBesselK_mul_nhds hlam).const_mul
      (2 * lam ^ 2 * deriv (modSphBesselI n) lam / Real.pi)).mono_left
        nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    exact (dlRad_eq_outer n hlam hr).symm
  have heq := tendsto_nhds_unique (tendsto_dlRad_nhdsGT n hlam.le) hlim
  rw [heq]; ring

/-- Interior limit eigenvalue `DL⁻_λ` (`lemma:spectra`, `background.tex:218`):
`dlRad n lam 1 - 1 / 2 = 2 λ² k'_n(λ) i_n(λ) / π`. -/
theorem dlRad_one_sub_half_eq (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    dlRad n lam 1 - 1 / 2 =
      2 * lam ^ 2 * deriv (modSphBesselK n) lam * modSphBesselI n lam / Real.pi := by
  have hlim : Tendsto (dlRad n lam) (𝓝[<] 1)
      (𝓝 ((2 * lam ^ 2 * deriv (modSphBesselK n) lam / Real.pi) * modSphBesselI n lam)) := by
    refine (((tendsto_modSphBesselI_mul_nhds hlam).const_mul
      (2 * lam ^ 2 * deriv (modSphBesselK n) lam / Real.pi)).mono_left
        nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (dlRad_eq_inner n hlam hr).symm
  have heq := tendsto_nhds_unique (tendsto_dlRad_nhdsLT n hlam.le) hlim
  rw [heq]; ring

/-- Principal-value surface eigenvalue `dlRad n lam 1` (`lemma:spectra`). -/
theorem dlRad_one_eq (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    dlRad n lam 1 = lam ^ 2 * (deriv (modSphBesselI n) lam * modSphBesselK n lam +
      deriv (modSphBesselK n) lam * modSphBesselI n lam) / Real.pi := by
  have h1 := dlRad_one_plus_half_eq n hlam
  have h2 := dlRad_one_sub_half_eq n hlam
  have hsum : 2 * dlRad n lam 1 =
      2 * (lam ^ 2 * (deriv (modSphBesselI n) lam * modSphBesselK n lam +
        deriv (modSphBesselK n) lam * modSphBesselI n lam) / Real.pi) := by
    calc 2 * dlRad n lam 1 = (dlRad n lam 1 + 1 / 2) + (dlRad n lam 1 - 1 / 2) := by ring
      _ = _ := by rw [h1, h2]; ring
  linarith

end BesselIdentification

/-! ### Real Surface Diagonalization and Normal Derivatives (`SL`, `DL`, `SL'`, `DL'`) -/

section RealSpectralEvaluation

private lemma ae_Ioo_of_uIoc :
    ∀ᵐ t ∂(volume.restrict (Set.uIoc (-1 : ℝ) 1)), t ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

private lemma intervalIntegrable_inv_sqrt_two_sub_local :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (2 * (1 - t)))⁻¹) volume (-1) 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
    have hc := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left 1).symm
    rwa [show (1 : ℝ) - 2 = -1 by norm_num, sub_zero] at hc
  refine (h1.const_mul (Real.sqrt 2)⁻¹).congr_ae ?_
  filter_upwards [ae_Ioo_of_uIoc] with t ht
  rw [Real.sqrt_mul (by norm_num), mul_inv]
  simp_rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_neg (sub_nonneg.mpr ht.2.le)]

private lemma intervalIntegrable_slRadialKernel_one_local {lam : ℝ} (hlam : 0 ≤ lam) :
    IntervalIntegrable (slRadialKernel lam 1) volume (-1) 1 := by
  have hsm : ContinuousOn (slRadialKernel lam 1) (Set.Ioo (-1 : ℝ) 1) := by
    have heq : slRadialKernel lam 1 = fun t ↦
        Real.exp (-lam * Real.sqrt (2 * (1 - t))) / (4 * Real.pi * Real.sqrt (2 * (1 - t))) :=
      funext fun t ↦ by
        rw [slRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
    rw [heq]
    have hsq : Continuous (fun t : ℝ ↦ Real.sqrt (2 * (1 - t))) :=
      Real.continuous_sqrt.comp (by fun_prop)
    exact (Real.continuous_exp.comp (continuous_const.mul hsq)).continuousOn.div
      (continuous_const.mul hsq).continuousOn fun t ht ↦ by
        have := Real.sqrt_pos.mpr (by linarith [ht.2] : 0 < 2 * (1 - t)); positivity
  refine (intervalIntegrable_inv_sqrt_two_sub_local.const_mul (4 * Real.pi)⁻¹).mono_fun' ?_ ?_
  · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hsm.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_Ioo_of_uIoc] with t ht
    rw [slRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-lam * Real.sqrt (2 * (1 - t))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (2 * (1 - t))])
    calc Real.exp (-lam * Real.sqrt (2 * (1 - t))) / (4 * Real.pi * Real.sqrt (2 * (1 - t)))
        ≤ 1 / (4 * Real.pi * Real.sqrt (2 * (1 - t))) := by gcongr
      _ = (4 * Real.pi)⁻¹ * (Real.sqrt (2 * (1 - t)))⁻¹ := by ring

private lemma intervalIntegrable_dlRadialKernel_one_local {lam : ℝ} (hlam : 0 ≤ lam) :
    IntervalIntegrable (dlRadialKernel lam 1) volume (-1) 1 := by
  have hsm : ContinuousOn (dlRadialKernel lam 1) (Set.Ioo (-1 : ℝ) 1) := by
    have heq : dlRadialKernel lam 1 = fun t ↦
        Real.exp (-lam * Real.sqrt (2 * (1 - t))) * (1 * t - 1) /
            (4 * Real.pi * Real.sqrt (2 * (1 - t))) *
          (lam / Real.sqrt (2 * (1 - t)) + 1 / (2 * (1 - t))) :=
      funext fun t ↦ by
        rw [dlRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
    rw [heq]
    have hsq : Continuous (fun t : ℝ ↦ Real.sqrt (2 * (1 - t))) :=
      Real.continuous_sqrt.comp (by fun_prop)
    refine ContinuousOn.mul ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul hsq)).mul
        (by fun_prop)).continuousOn.div (continuous_const.mul hsq).continuousOn fun t ht ↦ by
          have := Real.sqrt_pos.mpr (by linarith [ht.2] : 0 < 2 * (1 - t)); positivity
    · exact (continuousOn_const.div hsq.continuousOn fun t ht ↦
        (Real.sqrt_pos.mpr (by linarith [ht.2] : 0 < 2 * (1 - t))).ne').add
        (continuousOn_const.div (by fun_prop : Continuous fun t : ℝ ↦ 2 * (1 - t)).continuousOn
          fun t ht ↦ by linarith [ht.2])
  refine (intervalIntegrable_inv_sqrt_two_sub_local.const_mul
    ((8 * Real.pi)⁻¹ * (2 * lam + 1))).mono_fun' ?_ ?_
  · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hsm.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_Ioo_of_uIoc] with t ht
    set D : ℝ := Real.sqrt (2 * (1 - t))
    have hD : 0 < D := Real.sqrt_pos.mpr (by linarith [ht.2])
    have hD2 : D ^ 2 = 2 * (1 - t) := Real.sq_sqrt (by linarith [ht.2])
    have hD_le : D ≤ 2 :=
      (Real.sqrt_le_sqrt (by linarith [ht.1] : 2 * (1 - t) ≤ 2 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hsimp : dlRadialKernel lam 1 t =
        -(Real.exp (-lam * D) * (lam * D + 1)) / (8 * Real.pi * D) := by
      have hD_def : Real.sqrt (2 * (1 - t)) = D := rfl
      rw [dlRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
      simp only [hD_def]
      rw [← hD2]
      field_simp [Real.pi_ne_zero, hD.ne']
      rw [hD2]; ring
    have hexp : Real.exp (-lam * D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [hsimp, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)),
      abs_of_pos (by positivity : 0 < 8 * Real.pi * D)]
    calc Real.exp (-lam * D) * (lam * D + 1) / (8 * Real.pi * D)
        ≤ 1 * (lam * 2 + 1) / (8 * Real.pi * D) := by gcongr
      _ = (8 * Real.pi)⁻¹ * (2 * lam + 1) * D⁻¹ := by ring

private lemma screenedGreen_sphere_eq_slRadKer (lam : ℝ) (u y : S²) :
    screenedGreen lam (u : ℝ³) (y : ℝ³) = slRadialKernel lam 1 ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ := by
  have hn : ‖(u : ℝ³) - (y : ℝ³)‖ =
      Real.sqrt (1 - 2 * 1 * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ + 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_eq_of_mem_sphere u,
      norm_eq_of_mem_sphere y]
    congr 1; ring
  rw [screenedGreen_def, slRadialKernel_def, hn]

private lemma screenedDLKernel_sphere_eq_dlRadKer (lam : ℝ) (u y : S²) :
    screenedDLKernel lam (u : ℝ³) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) =
      dlRadialKernel lam 1 ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ := by
  have hnorm : particleNormal 0 1 (y : ℝ³) = (y : ℝ³) := by
    rw [particleNormal_def, sub_zero, inv_one, one_smul]
  have hq : ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 = 1 - 2 * 1 * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ + 1 ^ 2 := by
    rw [norm_sub_sq_real, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y]; ring
  have hsq : ‖(u : ℝ³) - (y : ℝ³)‖ =
      Real.sqrt (1 - 2 * 1 * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ + 1 ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hq]
  have hin : ⟪(y : ℝ³), (u : ℝ³) - (y : ℝ³)⟫_ℝ = 1 * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ - 1 := by
    rw [inner_sub_right, real_inner_comm (y : ℝ³) (u : ℝ³), real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere y]
    ring
  rw [hnorm, screenedDLKernel_def, dlRadialKernel_def, hin, hq, hsq]

private lemma continuousOn_of_eq_continuousMap {n : ℕ}
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {σ : ℝ³ → ℝ}
    (hσ : ∀ y : S², σ (y : ℝ³) = (Y : C(S², ℝ)) y) :
    ContinuousOn σ (Metric.sphere (0 : ℝ³) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Metric.sphere (0 : ℝ³) 1).domRestrict σ = (Y : C(S², ℝ)) :=
    funext fun y ↦ hσ y
  rw [heq]
  exact (Y : C(S², ℝ)).continuous

private lemma radial_fderiv_eq_deriv_ray {U : ℝ³ → ℝ} {u : S²} {r : ℝ}
    (hdiff : DifferentiableAt ℝ U (r • (u : ℝ³))) {g : ℝ → ℝ}
    (hg_ev : (fun t ↦ U (t • (u : ℝ³))) =ᶠ[𝓝 r] g) :
    fderiv ℝ U (r • (u : ℝ³)) (u : ℝ³) = deriv g r := by
  have hγ : HasDerivAt (fun t : ℝ ↦ t • (u : ℝ³)) (u : ℝ³) r := by
    simpa using (hasDerivAt_id r).smul_const (u : ℝ³)
  have hc := hdiff.hasFDerivAt.comp_hasDerivAt r hγ
  exact (hc.congr_of_eventuallyEq hg_ev.symm).deriv.symm

/-- Diagonalization of `unitSL` on `S²` (`lemma:spectra`, `0 ≤ lam`). -/
theorem unitSL_sphericalHarmonic_eq_one (n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {lam : ℝ} (hlam : 0 ≤ lam)
    {σ : ℝ³ → ℝ} (hσ : ∀ y : S², σ (y : ℝ³) = (Y : C(S², ℝ)) y) (u : S²) :
    unitSL lam σ (u : ℝ³) = slRad n lam 1 * (Y : C(S², ℝ)) u := by
  rw [unitSL_def, sphereSL_def, sphereIntegral_unit]
  simp_rw [hσ, screenedGreen_sphere_eq_slRadKer]
  exact (MvPolynomial.integral_toSphere_funkHecke_fin_three u
    (intervalIntegrable_slRadialKernel_one_local hlam) Y).trans (by rw [slRad_def])

/-- Principal-value diagonalization of `unitDL` on `S²` (`lemma:spectra`, `0 ≤ lam`). -/
theorem unitDL_sphericalHarmonic_eq_one (n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {lam : ℝ} (hlam : 0 ≤ lam)
    {μ : ℝ³ → ℝ} (hμ : ∀ y : S², μ (y : ℝ³) = (Y : C(S², ℝ)) y) (u : S²) :
    unitDL lam μ (u : ℝ³) = dlRad n lam 1 * (Y : C(S², ℝ)) u := by
  rw [unitDL_def, sphereDL_def, sphereIntegral_unit]
  simp_rw [hμ, screenedDLKernel_sphere_eq_dlRadKer]
  exact (MvPolynomial.integral_toSphere_funkHecke_fin_three u
    (intervalIntegrable_dlRadialKernel_one_local hlam) Y).trans (by rw [dlRad_def])

/-- Exterior `unitSL` evaluation on real spherical harmonics (`thm:LayerSpec`). -/
theorem unitSL_sphericalHarmonic_eq_outer (n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {σ : ℝ³ → ℝ} (hσ : ∀ y : S², σ (y : ℝ³) = (Y : C(S², ℝ)) y) (u : S²) :
    unitSL lam σ (r • (u : ℝ³)) =
      (2 * lam * modSphBesselI n lam / Real.pi) *
        modSphBesselK n (lam * r) * (Y : C(S², ℝ)) u := by
  rw [unitSL_sphericalHarmonic_eq n Y lam (zero_lt_one.trans hr).le hr.ne' hσ u,
    slRad_eq_outer n hlam hr]

/-- Interior `unitSL` evaluation on real spherical harmonics (`thm:LayerSpec`). -/
theorem unitSL_sphericalHarmonic_eq_inner (n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ³ → ℝ} (hσ : ∀ y : S², σ (y : ℝ³) = (Y : C(S², ℝ)) y)
    (u : S²) :
    unitSL lam σ (r • (u : ℝ³)) =
      (2 * lam * modSphBesselK n lam / Real.pi) *
        modSphBesselI n (lam * r) * (Y : C(S², ℝ)) u := by
  rw [unitSL_sphericalHarmonic_eq n Y lam hr.1.le hr.2.ne hσ u, slRad_eq_inner n hlam hr]

/-- Exterior `unitDL` evaluation on real spherical harmonics (`thm:LayerSpec`). -/
theorem unitDL_sphericalHarmonic_eq_outer (n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {μ : ℝ³ → ℝ} (hμ : ∀ y : S², μ (y : ℝ³) = (Y : C(S², ℝ)) y) (u : S²) :
    unitDL lam μ (r • (u : ℝ³)) =
      (2 * lam ^ 2 * deriv (modSphBesselI n) lam / Real.pi) *
        modSphBesselK n (lam * r) * (Y : C(S², ℝ)) u := by
  rw [unitDL_sphericalHarmonic_eq n Y lam (zero_lt_one.trans hr).le hr.ne' hμ u,
    dlRad_eq_outer n hlam hr]

/-- Interior `unitDL` evaluation on real spherical harmonics (`thm:LayerSpec`). -/
theorem unitDL_sphericalHarmonic_eq_inner (n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {μ : ℝ³ → ℝ} (hμ : ∀ y : S², μ (y : ℝ³) = (Y : C(S², ℝ)) y)
    (u : S²) :
    unitDL lam μ (r • (u : ℝ³)) =
      (2 * lam ^ 2 * deriv (modSphBesselK n) lam / Real.pi) *
        modSphBesselI n (lam * r) * (Y : C(S², ℝ)) u := by
  rw [unitDL_sphericalHarmonic_eq n Y lam hr.1.le hr.2.ne hμ u, dlRad_eq_inner n hlam hr]

/-- Exterior normal derivative of `unitSL` on real spherical harmonics (`Appendix.tex:117`). -/
theorem unitSL'_sphericalHarmonic_eq_outer (n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {σ : ℝ³ → ℝ} (hσ : ∀ y : S², σ (y : ℝ³) = (Y : C(S², ℝ)) y) (u : S²) :
    unitSL' lam σ (r • (u : ℝ³)) (u : ℝ³) =
      (2 * lam ^ 2 * modSphBesselI n lam / Real.pi) *
        deriv (modSphBesselK n) (lam * r) * (Y : C(S², ℝ)) u := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hx : r • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
      norm_eq_of_mem_sphere u, mul_one]
    exact hr.ne'
  obtain ⟨hdiff, hfd⟩ :=
    fderiv_sphereSL lam 0 zero_le_one (continuousOn_of_eq_continuousMap Y hσ) hx (u : ℝ³)
  have hfun : sphereSL lam 0 1 σ = unitSL lam σ := funext fun z ↦ (unitSL_def lam σ z).symm
  rw [hfun] at hdiff hfd
  rw [unitSL'_def, ← hfd]
  have hev : (fun t : ℝ ↦ unitSL lam σ (t • (u : ℝ³))) =ᶠ[𝓝 r]
      fun t ↦ ((2 * lam * modSphBesselI n lam / Real.pi) * (Y : C(S², ℝ)) u) *
        modSphBesselK n (lam * t) := by
    filter_upwards [eventually_gt_nhds hr] with t ht
    rw [unitSL_sphericalHarmonic_eq_outer n Y hlam ht hσ u]; ring
  have hd : DifferentiableAt ℝ (fun t ↦ modSphBesselK n (lam * t)) r :=
    (differentiableAt_modSphBesselK n (mul_pos hlam hr_pos)).comp r
      (differentiableAt_id.const_mul lam)
  rw [radial_fderiv_eq_deriv_ray hdiff hev,
    deriv_const_mul _ (d := fun t ↦ modSphBesselK n (lam * t)) hd,
    deriv_modSphBesselK_mul n hlam hr_pos]
  ring

/-- Interior normal derivative of `unitSL` on real spherical harmonics (`Appendix.tex:119`). -/
theorem unitSL'_sphericalHarmonic_eq_inner (n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ³ → ℝ} (hσ : ∀ y : S², σ (y : ℝ³) = (Y : C(S², ℝ)) y)
    (u : S²) :
    unitSL' lam σ (r • (u : ℝ³)) (u : ℝ³) =
      (2 * lam ^ 2 * modSphBesselK n lam / Real.pi) *
        deriv (modSphBesselI n) (lam * r) * (Y : C(S², ℝ)) u := by
  have hx : r • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
      norm_eq_of_mem_sphere u, mul_one]
    exact hr.2.ne
  obtain ⟨hdiff, hfd⟩ :=
    fderiv_sphereSL lam 0 zero_le_one (continuousOn_of_eq_continuousMap Y hσ) hx (u : ℝ³)
  have hfun : sphereSL lam 0 1 σ = unitSL lam σ := funext fun z ↦ (unitSL_def lam σ z).symm
  rw [hfun] at hdiff hfd
  rw [unitSL'_def, ← hfd]
  have hev : (fun t : ℝ ↦ unitSL lam σ (t • (u : ℝ³))) =ᶠ[𝓝 r]
      fun t ↦ ((2 * lam * modSphBesselK n lam / Real.pi) * (Y : C(S², ℝ)) u) *
        modSphBesselI n (lam * t) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    rw [unitSL_sphericalHarmonic_eq_inner n Y hlam ht hσ u]; ring
  have hd : DifferentiableAt ℝ (fun t ↦ modSphBesselI n (lam * t)) r :=
    (differentiableAt_modSphBesselI n (mul_pos hlam hr.1)).comp r
      (differentiableAt_id.const_mul lam)
  rw [radial_fderiv_eq_deriv_ray hdiff hev,
    deriv_const_mul _ (d := fun t ↦ modSphBesselI n (lam * t)) hd,
    deriv_modSphBesselI_mul n hlam hr.1]
  ring

/-- Exterior normal derivative of `unitDL` on real spherical harmonics (`Appendix.tex:117`). -/
theorem unitDL'_sphericalHarmonic_eq_outer (n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {μ : ℝ³ → ℝ} (hμ : ∀ y : S², μ (y : ℝ³) = (Y : C(S², ℝ)) y) (u : S²) :
    unitDL' lam μ (r • (u : ℝ³)) (u : ℝ³) =
      (2 * lam ^ 3 * deriv (modSphBesselI n) lam / Real.pi) *
        deriv (modSphBesselK n) (lam * r) * (Y : C(S², ℝ)) u := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hx : r • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le,
      norm_eq_of_mem_sphere u, mul_one]
    exact hr.ne'
  obtain ⟨hdiff, hfd⟩ :=
    fderiv_sphereDL lam 0 zero_le_one (continuousOn_of_eq_continuousMap Y hμ) hx (u : ℝ³)
  have hfun : sphereDL lam 0 1 μ = unitDL lam μ := funext fun z ↦ (unitDL_def lam μ z).symm
  rw [hfun] at hdiff hfd
  rw [unitDL'_def, ← hfd]
  have hev : (fun t : ℝ ↦ unitDL lam μ (t • (u : ℝ³))) =ᶠ[𝓝 r]
      fun t ↦ ((2 * lam ^ 2 * deriv (modSphBesselI n) lam / Real.pi) * (Y : C(S², ℝ)) u) *
        modSphBesselK n (lam * t) := by
    filter_upwards [eventually_gt_nhds hr] with t ht
    rw [unitDL_sphericalHarmonic_eq_outer n Y hlam ht hμ u]; ring
  have hd : DifferentiableAt ℝ (fun t ↦ modSphBesselK n (lam * t)) r :=
    (differentiableAt_modSphBesselK n (mul_pos hlam hr_pos)).comp r
      (differentiableAt_id.const_mul lam)
  rw [radial_fderiv_eq_deriv_ray hdiff hev,
    deriv_const_mul _ (d := fun t ↦ modSphBesselK n (lam * t)) hd,
    deriv_modSphBesselK_mul n hlam hr_pos]
  ring

/-- Interior normal derivative of `unitDL` on real spherical harmonics (`Appendix.tex:119`). -/
theorem unitDL'_sphericalHarmonic_eq_inner (n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {μ : ℝ³ → ℝ} (hμ : ∀ y : S², μ (y : ℝ³) = (Y : C(S², ℝ)) y)
    (u : S²) :
    unitDL' lam μ (r • (u : ℝ³)) (u : ℝ³) =
      (2 * lam ^ 3 * deriv (modSphBesselK n) lam / Real.pi) *
        deriv (modSphBesselI n) (lam * r) * (Y : C(S², ℝ)) u := by
  have hx : r • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
      norm_eq_of_mem_sphere u, mul_one]
    exact hr.2.ne
  obtain ⟨hdiff, hfd⟩ :=
    fderiv_sphereDL lam 0 zero_le_one (continuousOn_of_eq_continuousMap Y hμ) hx (u : ℝ³)
  have hfun : sphereDL lam 0 1 μ = unitDL lam μ := funext fun z ↦ (unitDL_def lam μ z).symm
  rw [hfun] at hdiff hfd
  rw [unitDL'_def, ← hfd]
  have hev : (fun t : ℝ ↦ unitDL lam μ (t • (u : ℝ³))) =ᶠ[𝓝 r]
      fun t ↦ ((2 * lam ^ 2 * deriv (modSphBesselK n) lam / Real.pi) * (Y : C(S², ℝ)) u) *
        modSphBesselI n (lam * t) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    rw [unitDL_sphericalHarmonic_eq_inner n Y hlam ht hμ u]; ring
  have hd : DifferentiableAt ℝ (fun t ↦ modSphBesselI n (lam * t)) r :=
    (differentiableAt_modSphBesselI n (mul_pos hlam hr.1)).comp r
      (differentiableAt_id.const_mul lam)
  rw [radial_fderiv_eq_deriv_ray hdiff hev,
    deriv_const_mul _ (d := fun t ↦ modSphBesselI n (lam * t)) hd,
    deriv_modSphBesselI_mul n hlam hr.1]
  ring

end RealSpectralEvaluation

/-! ### Complex Layer Operators and Main Paper Theorems (`lemma:spectra`, `thm:LayerSpec`) -/

section ComplexSpectra

/-- Complex-valued single-layer potential on `S(c, r)`. -/
def sphereSLC (lam : ℝ) (c : ℝ³) (r : ℝ) (σ : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  sphereIntegral c r (fun y ↦ (screenedGreen lam x y : ℂ) * σ y)

/-- Complex-valued double-layer potential on `S(c, r)`. -/
def sphereDLC (lam : ℝ) (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  sphereIntegral c r (fun y ↦ (screenedDLKernel lam x y (particleNormal c r y) : ℂ) * μ y)

/-- Complex-valued normal derivative of single-layer potential on `S(c, r)`. -/
def sphereSL'C (lam : ℝ) (c : ℝ³) (r : ℝ) (σ : ℝ³ → ℂ) (x νx : ℝ³) : ℂ :=
  sphereIntegral c r (fun y ↦ (screenedSL'Kernel lam x y νx : ℂ) * σ y)

/-- Complex-valued normal derivative of double-layer potential on `S(c, r)`. -/
def sphereDL'C (lam : ℝ) (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℂ) (x νx : ℝ³) : ℂ :=
  sphereIntegral c r
    (fun y ↦ (screenedDL'Kernel lam x y νx (particleNormal c r y) : ℂ) * μ y)

theorem sphereSLC_def (lam : ℝ) (c : ℝ³) (r : ℝ) (σ : ℝ³ → ℂ) (x : ℝ³) :
    sphereSLC lam c r σ x = sphereIntegral c r (fun y ↦ (screenedGreen lam x y : ℂ) * σ y) := by
  rw [sphereSLC]

theorem sphereDLC_def (lam : ℝ) (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℂ) (x : ℝ³) :
    sphereDLC lam c r μ x =
      sphereIntegral c r (fun y ↦ (screenedDLKernel lam x y (particleNormal c r y) : ℂ) * μ y) := by
  rw [sphereDLC]

theorem sphereSL'C_def (lam : ℝ) (c : ℝ³) (r : ℝ) (σ : ℝ³ → ℂ) (x νx : ℝ³) :
    sphereSL'C lam c r σ x νx =
      sphereIntegral c r (fun y ↦ (screenedSL'Kernel lam x y νx : ℂ) * σ y) := by
  rw [sphereSL'C]

theorem sphereDL'C_def (lam : ℝ) (c : ℝ³) (r : ℝ) (μ : ℝ³ → ℂ) (x νx : ℝ³) :
    sphereDL'C lam c r μ x νx = sphereIntegral c r
      (fun y ↦ (screenedDL'Kernel lam x y νx (particleNormal c r y) : ℂ) * μ y) := by
  rw [sphereDL'C]

/-- Complex-valued unit-sphere single-layer operator `SL_λ`. -/
def unitSLC (lam : ℝ) (σ : ℝ³ → ℂ) (x : ℝ³) : ℂ := sphereSLC lam 0 1 σ x

/-- Complex-valued unit-sphere double-layer operator `DL_λ`. -/
def unitDLC (lam : ℝ) (μ : ℝ³ → ℂ) (x : ℝ³) : ℂ := sphereDLC lam 0 1 μ x

/-- Complex-valued unit-sphere normal-derivative single-layer operator `SL'_λ`. -/
def unitSL'C (lam : ℝ) (σ : ℝ³ → ℂ) (x νx : ℝ³) : ℂ := sphereSL'C lam 0 1 σ x νx

/-- Complex-valued unit-sphere normal-derivative double-layer operator `DL'_λ`. -/
def unitDL'C (lam : ℝ) (μ : ℝ³ → ℂ) (x νx : ℝ³) : ℂ := sphereDL'C lam 0 1 μ x νx

theorem unitSLC_def (lam : ℝ) (σ : ℝ³ → ℂ) (x : ℝ³) :
    unitSLC lam σ x = sphereSLC lam 0 1 σ x := by rw [unitSLC]

theorem unitDLC_def (lam : ℝ) (μ : ℝ³ → ℂ) (x : ℝ³) :
    unitDLC lam μ x = sphereDLC lam 0 1 μ x := by rw [unitDLC]

theorem unitSL'C_def (lam : ℝ) (σ : ℝ³ → ℂ) (x νx : ℝ³) :
    unitSL'C lam σ x νx = sphereSL'C lam 0 1 σ x νx := by rw [unitSL'C]

theorem unitDL'C_def (lam : ℝ) (μ : ℝ³ → ℂ) (x νx : ℝ³) :
    unitDL'C lam μ x νx = sphereDL'C lam 0 1 μ x νx := by rw [unitDL'C]

/-- Complex-valued suspension-wide single-layer operator `particlesSL`. -/
def particlesSLC {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (σ : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  ∑ i : Fin M, sphereSLC lam (c i) (r i) σ x

/-- Complex-valued suspension-wide double-layer operator `particlesDL`. -/
def particlesDLC {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  ∑ i : Fin M, sphereDLC lam (c i) (r i) μ x

/-- Complex-valued suspension-wide normal-derivative single-layer operator `particlesSL'`. -/
def particlesSL'C {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (σ : ℝ³ → ℂ) (x νx : ℝ³) : ℂ :=
  ∑ i : Fin M, sphereSL'C lam (c i) (r i) σ x νx

/-- Complex-valued suspension-wide normal-derivative double-layer operator `particlesDL'`. -/
def particlesDL'C {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℂ) (x νx : ℝ³) : ℂ :=
  ∑ i : Fin M, sphereDL'C lam (c i) (r i) μ x νx

theorem particlesSLC_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (σ : ℝ³ → ℂ) (x : ℝ³) :
    particlesSLC lam c r σ x = ∑ i : Fin M, sphereSLC lam (c i) (r i) σ x := by rw [particlesSLC]

theorem particlesDLC_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℂ) (x : ℝ³) :
    particlesDLC lam c r μ x = ∑ i : Fin M, sphereDLC lam (c i) (r i) μ x := by rw [particlesDLC]

theorem particlesSL'C_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (σ : ℝ³ → ℂ) (x νx : ℝ³) :
    particlesSL'C lam c r σ x νx = ∑ i : Fin M, sphereSL'C lam (c i) (r i) σ x νx := by
  rw [particlesSL'C]

theorem particlesDL'C_def {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³) (r : Fin M → ℝ)
    (μ : ℝ³ → ℂ) (x νx : ℝ³) :
    particlesDL'C lam c r μ x νx = ∑ i : Fin M, sphereDL'C lam (c i) (r i) μ x νx := by
  rw [particlesDL'C]

private lemma continuous_particleNormal_sphere :
    Continuous fun z : S² ↦ particleNormal 0 1 (z : ℝ³) := by
  have heq : (fun z : S² ↦ particleNormal 0 1 (z : ℝ³)) = fun z : S² ↦ (z : ℝ³) :=
    funext fun z ↦ by rw [particleNormal_def, sub_zero, inv_one, one_smul]
  rw [heq]
  exact continuous_subtype_val

private lemma measurable_screenedGreen_sphere (lam : ℝ) (u : S²) :
    Measurable fun z : S² ↦ screenedGreen lam (u : ℝ³) (z : ℝ³) := by
  have hd : Measurable fun z : S² ↦ ‖(u : ℝ³) - (z : ℝ³)‖ :=
    (continuous_const.sub continuous_subtype_val).norm.measurable
  have heq : (fun z : S² ↦ screenedGreen lam (u : ℝ³) (z : ℝ³)) =
      fun z : S² ↦ Real.exp (-lam * ‖(u : ℝ³) - (z : ℝ³)‖) /
        (4 * Real.pi * ‖(u : ℝ³) - (z : ℝ³)‖) := funext fun z ↦ screenedGreen_def _ _ _
  rw [heq]
  exact ((Real.continuous_exp.measurable.comp (measurable_const.mul hd)).div
    (measurable_const.mul hd))

private lemma measurable_screenedDLKernel_sphere (lam : ℝ) (u : S²) :
    Measurable fun z : S² ↦
      screenedDLKernel lam (u : ℝ³) (z : ℝ³) (particleNormal 0 1 (z : ℝ³)) := by
  have hd : Measurable fun z : S² ↦ ‖(u : ℝ³) - (z : ℝ³)‖ :=
    (continuous_const.sub continuous_subtype_val).norm.measurable
  have hn : Continuous fun z : S² ↦ ⟪particleNormal 0 1 (z : ℝ³), (u : ℝ³) - (z : ℝ³)⟫_ℝ :=
    continuous_particleNormal_sphere.inner (continuous_const.sub continuous_subtype_val)
  have heq : (fun z : S² ↦
      screenedDLKernel lam (u : ℝ³) (z : ℝ³) (particleNormal 0 1 (z : ℝ³))) =
      fun z : S² ↦ Real.exp (-lam * ‖(u : ℝ³) - (z : ℝ³)‖) *
          ⟪particleNormal 0 1 (z : ℝ³), (u : ℝ³) - (z : ℝ³)⟫_ℝ /
          (4 * Real.pi * ‖(u : ℝ³) - (z : ℝ³)‖) *
        (lam / ‖(u : ℝ³) - (z : ℝ³)‖ + 1 / ‖(u : ℝ³) - (z : ℝ³)‖ ^ 2) :=
    funext fun z ↦ screenedDLKernel_def lam _ _ _
  rw [heq]
  exact (((Real.continuous_exp.measurable.comp (measurable_const.mul hd)).mul hn.measurable).div
    (measurable_const.mul hd)).mul
    ((measurable_const.div hd).add (measurable_const.div (hd.pow_const 2)))

private lemma integrable_complex_mul_of_unitSphere_kernel {K : S² → ℝ} (hKm : Measurable K)
    {C : ℝ} (u : S²) (hK : ∀ z : S², |K z| ≤ C * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹)
    {σ : ℝ³ → ℂ} (hσ : Continuous fun z : S² ↦ σ (z : ℝ³)) :
    Integrable (fun z : S² ↦ (K z : ℂ) * σ (z : ℝ³)) (volume : Measure ℝ³).toSphere := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hσ.continuousOn
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB u (Set.mem_univ u))
  have hm : AEStronglyMeasurable (fun z : S² ↦ (K z : ℂ) * σ (z : ℝ³))
      (volume : Measure ℝ³).toSphere :=
    ((Complex.continuous_ofReal.measurable.comp hKm).mul hσ.measurable).aestronglyMeasurable
  refine ((MvPolynomial.integrable_toSphere_inv_norm_sub u).const_mul (C * B)).mono' hm ?_
  filter_upwards with z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hKb : |K z| ≤ C * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹ := hK z
  have hσb : ‖σ (z : ℝ³)‖ ≤ B := hB z (Set.mem_univ z)
  have hC_nn : 0 ≤ C * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹ := (abs_nonneg (K z)).trans hKb
  calc |K z| * ‖σ (z : ℝ³)‖
      ≤ (C * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹) * B := mul_le_mul hKb hσb (norm_nonneg _) hC_nn
    _ = C * B * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹ := by ring

private lemma unitSLC_eq_re_add_I_im_of_continuous {lam : ℝ} (hlam : 0 ≤ lam) {σ : ℝ³ → ℂ}
    (hσ : Continuous fun z : S² ↦ σ (z : ℝ³)) (x : ℝ³) :
    unitSLC lam σ x =
      (unitSL lam (fun y ↦ (σ y).re) x : ℂ) +
        Complex.I * (unitSL lam (fun y ↦ (σ y).im) x : ℂ) := by
  have hint : Integrable (fun z : S² ↦ (screenedGreen lam x (z : ℝ³) : ℂ) * σ (z : ℝ³))
      (volume : Measure ℝ³).toSphere := by
    by_cases hx1 : x ∈ Metric.sphere (0 : ℝ³) 1
    · let u : S² := ⟨x, hx1⟩
      refine integrable_complex_mul_of_unitSphere_kernel (measurable_screenedGreen_sphere lam u)
        (C := (4 * Real.pi)⁻¹) u (fun z ↦ ?_) hσ
      rw [screenedGreen_def, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))]
      by_cases hdz : ‖(u : ℝ³) - (z : ℝ³)‖ = 0
      · simp [hdz]
      · have hdp : 0 < ‖(u : ℝ³) - (z : ℝ³)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdz)
        have hexp : Real.exp (-lam * ‖(u : ℝ³) - (z : ℝ³)‖) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc Real.exp (-lam * ‖(u : ℝ³) - (z : ℝ³)‖) / (4 * Real.pi * ‖(u : ℝ³) - (z : ℝ³)‖)
            ≤ 1 / (4 * Real.pi * ‖(u : ℝ³) - (z : ℝ³)‖) := by gcongr
          _ = (4 * Real.pi)⁻¹ * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹ := by ring
    · have hcont : Continuous fun z : S² ↦ (screenedGreen lam x (z : ℝ³) : ℂ) * σ (z : ℝ³) := by
        have hsq : Continuous fun z : S² ↦ ‖x - (z : ℝ³)‖ :=
          (continuous_const.sub continuous_subtype_val).norm
        have hnz : ∀ z : S², 4 * Real.pi * ‖x - (z : ℝ³)‖ ≠ 0 := fun z hz ↦ by
          have : x = (z : ℝ³) := sub_eq_zero.mp (norm_eq_zero.mp (by
            rcases mul_eq_zero.mp hz with h | h <;> [nlinarith [Real.pi_pos]; exact h]))
          exact hx1 (this ▸ z.2)
        have hG : Continuous fun z : S² ↦ screenedGreen lam x (z : ℝ³) :=
          ((Real.continuous_exp.comp (continuous_const.mul hsq)).div
            (continuous_const.mul hsq) hnz).congr fun z ↦ (screenedGreen_def lam x _).symm
        exact (Complex.continuous_ofReal.comp hG).mul hσ
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (unitSLC lam σ x).re = unitSL lam (fun y ↦ (σ y).re) x := by
    rw [unitSLC_def, sphereSLC_def, sphereIntegral_def, one_pow, one_smul]
    simp only [zero_add, one_smul]
    change Complex.reCLM (∫ z : S², (screenedGreen lam x (z : ℝ³) : ℂ) * σ (z : ℝ³)
      ∂(volume : Measure ℝ³).toSphere) = _
    rw [← Complex.reCLM.integral_comp_comm hint, unitSL_def, sphereSL_def, sphereIntegral_unit]
    simp [Complex.reCLM_apply]
  have him : (unitSLC lam σ x).im = unitSL lam (fun y ↦ (σ y).im) x := by
    rw [unitSLC_def, sphereSLC_def, sphereIntegral_def, one_pow, one_smul]
    simp only [zero_add, one_smul]
    change Complex.imCLM (∫ z : S², (screenedGreen lam x (z : ℝ³) : ℂ) * σ (z : ℝ³)
      ∂(volume : Measure ℝ³).toSphere) = _
    rw [← Complex.imCLM.integral_comp_comm hint, unitSL_def, sphereSL_def, sphereIntegral_unit]
    simp [Complex.imCLM_apply]
  apply Complex.ext <;> simp [hre, him]

private lemma unitDLC_eq_re_add_I_im_of_continuous {lam : ℝ} (hlam : 0 ≤ lam) {μ : ℝ³ → ℂ}
    (hμ : Continuous fun z : S² ↦ μ (z : ℝ³)) (x : ℝ³) :
    unitDLC lam μ x =
      (unitDL lam (fun y ↦ (μ y).re) x : ℂ) +
        Complex.I * (unitDL lam (fun y ↦ (μ y).im) x : ℂ) := by
  have hint : Integrable
      (fun z : S² ↦ (screenedDLKernel lam x (z : ℝ³) (particleNormal 0 1 (z : ℝ³)) : ℂ) *
        μ (z : ℝ³))
      (volume : Measure ℝ³).toSphere := by
    by_cases hx1 : x ∈ Metric.sphere (0 : ℝ³) 1
    · let u : S² := ⟨x, hx1⟩
      refine integrable_complex_mul_of_unitSphere_kernel (measurable_screenedDLKernel_sphere lam u)
        (C := (2 * lam + 1) / (8 * Real.pi)) u (fun z ↦ ?_) hμ
      rw [particleNormal_def, sub_zero, inv_one, one_smul]
      by_cases hdz : ‖(u : ℝ³) - (z : ℝ³)‖ = 0
      · simp [screenedDLKernel_def, hdz]
      · have hdp : 0 < ‖(u : ℝ³) - (z : ℝ³)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdz)
        have hle2 : ‖(u : ℝ³) - (z : ℝ³)‖ ≤ 2 :=
          (norm_sub_le (u : ℝ³) (z : ℝ³)).trans
            (by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere z]; norm_num)
        have hin : ⟪(z : ℝ³), (u : ℝ³) - (z : ℝ³)⟫_ℝ =
            -(1 / 2 : ℝ) * ‖(u : ℝ³) - (z : ℝ³)‖ ^ 2 := by
          have h1 := MvPolynomial.one_sub_inner_eq_half_norm_sub_sq z u
          rw [norm_sub_rev (z : ℝ³) (u : ℝ³)] at h1
          rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]
          linarith
        have hsimp : screenedDLKernel lam (u : ℝ³) (z : ℝ³) (z : ℝ³) =
            -(Real.exp (-lam * ‖(u : ℝ³) - (z : ℝ³)‖) * (lam * ‖(u : ℝ³) - (z : ℝ³)‖ + 1)) /
              (8 * Real.pi * ‖(u : ℝ³) - (z : ℝ³)‖) := by
          rw [screenedDLKernel_def, hin]
          field_simp [Real.pi_ne_zero, hdp.ne']; ring
        have hexp : Real.exp (-lam * ‖(u : ℝ³) - (z : ℝ³)‖) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        rw [hsimp, abs_div, abs_neg,
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)),
          abs_of_pos (by positivity : 0 < 8 * Real.pi * ‖(u : ℝ³) - (z : ℝ³)‖)]
        calc Real.exp (-lam * ‖(u : ℝ³) - (z : ℝ³)‖) * (lam * ‖(u : ℝ³) - (z : ℝ³)‖ + 1) /
              (8 * Real.pi * ‖(u : ℝ³) - (z : ℝ³)‖)
            ≤ 1 * (lam * 2 + 1) / (8 * Real.pi * ‖(u : ℝ³) - (z : ℝ³)‖) := by gcongr
          _ = (2 * lam + 1) / (8 * Real.pi) * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹ := by ring
    · have hcont : Continuous fun z : S² ↦
          (screenedDLKernel lam x (z : ℝ³) (particleNormal 0 1 (z : ℝ³)) : ℂ) * μ (z : ℝ³) := by
        have hsq : Continuous fun z : S² ↦ ‖x - (z : ℝ³)‖ :=
          (continuous_const.sub continuous_subtype_val).norm
        have hnz : ∀ z : S², ‖x - (z : ℝ³)‖ ≠ 0 := fun z hz ↦
          hx1 ((sub_eq_zero.mp (norm_eq_zero.mp hz)) ▸ z.2)
        have hn : Continuous fun z : S² ↦
            ⟪particleNormal 0 1 (z : ℝ³), x - (z : ℝ³)⟫_ℝ :=
          continuous_particleNormal_sphere.inner (continuous_const.sub continuous_subtype_val)
        have hK : Continuous fun z : S² ↦
            screenedDLKernel lam x (z : ℝ³) (particleNormal 0 1 (z : ℝ³)) := by
          refine ((((Real.continuous_exp.comp (continuous_const.mul hsq)).mul hn).div
            (continuous_const.mul hsq) fun z ↦ mul_ne_zero (by positivity) (hnz z)).mul
            ((continuous_const.div hsq hnz).add
              (continuous_const.div (hsq.pow 2) fun z ↦ pow_ne_zero 2 (hnz z)))).congr
            fun z ↦ (screenedDLKernel_def lam x _ _).symm
        exact (Complex.continuous_ofReal.comp hK).mul hμ
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (unitDLC lam μ x).re = unitDL lam (fun y ↦ (μ y).re) x := by
    rw [unitDLC_def, sphereDLC_def, sphereIntegral_def, one_pow, one_smul]
    simp only [zero_add, one_smul]
    change Complex.reCLM (∫ z : S²,
      (screenedDLKernel lam x (z : ℝ³) (particleNormal 0 1 (z : ℝ³)) : ℂ) * μ (z : ℝ³)
      ∂(volume : Measure ℝ³).toSphere) = _
    rw [← Complex.reCLM.integral_comp_comm hint, unitDL_def, sphereDL_def, sphereIntegral_unit]
    simp [Complex.reCLM_apply]
  have him : (unitDLC lam μ x).im = unitDL lam (fun y ↦ (μ y).im) x := by
    rw [unitDLC_def, sphereDLC_def, sphereIntegral_def, one_pow, one_smul]
    simp only [zero_add, one_smul]
    change Complex.imCLM (∫ z : S²,
      (screenedDLKernel lam x (z : ℝ³) (particleNormal 0 1 (z : ℝ³)) : ℂ) * μ (z : ℝ³)
      ∂(volume : Measure ℝ³).toSphere) = _
    rw [← Complex.imCLM.integral_comp_comm hint, unitDL_def, sphereDL_def, sphereIntegral_unit]
    simp [Complex.imCLM_apply]
  apply Complex.ext <;> simp [hre, him]

private lemma unitSL'C_eq_re_add_I_im_offSphere (lam : ℝ) {σ : ℝ³ → ℂ}
    (hσ : Continuous fun z : S² ↦ σ (z : ℝ³)) {x : ℝ³} (hx : x ∉ Metric.sphere (0 : ℝ³) 1)
    (νx : ℝ³) :
    unitSL'C lam σ x νx =
      (unitSL' lam (fun y ↦ (σ y).re) x νx : ℂ) +
        Complex.I * (unitSL' lam (fun y ↦ (σ y).im) x νx : ℂ) := by
  have hcont : Continuous fun z : S² ↦ (screenedSL'Kernel lam x (z : ℝ³) νx : ℂ) * σ (z : ℝ³) := by
    have hsq : Continuous fun z : S² ↦ ‖x - (z : ℝ³)‖ :=
      (continuous_const.sub continuous_subtype_val).norm
    have hnz : ∀ z : S², ‖x - (z : ℝ³)‖ ≠ 0 := fun z hz ↦
      hx ((sub_eq_zero.mp (norm_eq_zero.mp hz)) ▸ z.2)
    have hin : Continuous fun z : S² ↦ ⟪νx, x - (z : ℝ³)⟫_ℝ :=
      continuous_const.inner (continuous_const.sub continuous_subtype_val)
    have hK : Continuous fun z : S² ↦ screenedSL'Kernel lam x (z : ℝ³) νx := by
      refine (((hin.div_const (4 * Real.pi)).mul
        ((Real.continuous_exp.comp (continuous_const.mul hsq)).div (hsq.pow 2)
          fun z ↦ pow_ne_zero 2 (hnz z))).mul
        ((continuous_const.div hsq hnz).add continuous_const)).neg.congr
        fun z ↦ (screenedSL'Kernel_def lam x _ _).symm
    exact (Complex.continuous_ofReal.comp hK).mul hσ
  have hint : Integrable
      (fun z : S² ↦ (screenedSL'Kernel lam x (z : ℝ³) νx : ℂ) * σ (z : ℝ³))
      (volume : Measure ℝ³).toSphere :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (unitSL'C lam σ x νx).re = unitSL' lam (fun y ↦ (σ y).re) x νx := by
    rw [unitSL'C_def, sphereSL'C_def, sphereIntegral_def, one_pow, one_smul]
    simp only [zero_add, one_smul]
    change Complex.reCLM (∫ z : S², (screenedSL'Kernel lam x (z : ℝ³) νx : ℂ) * σ (z : ℝ³)
      ∂(volume : Measure ℝ³).toSphere) = _
    rw [← Complex.reCLM.integral_comp_comm hint, unitSL'_def, sphereSL'_def, sphereIntegral_unit]
    simp [Complex.reCLM_apply]
  have him : (unitSL'C lam σ x νx).im = unitSL' lam (fun y ↦ (σ y).im) x νx := by
    rw [unitSL'C_def, sphereSL'C_def, sphereIntegral_def, one_pow, one_smul]
    simp only [zero_add, one_smul]
    change Complex.imCLM (∫ z : S², (screenedSL'Kernel lam x (z : ℝ³) νx : ℂ) * σ (z : ℝ³)
      ∂(volume : Measure ℝ³).toSphere) = _
    rw [← Complex.imCLM.integral_comp_comm hint, unitSL'_def, sphereSL'_def, sphereIntegral_unit]
    simp [Complex.imCLM_apply]
  apply Complex.ext <;> simp [hre, him]

private lemma unitDL'C_eq_re_add_I_im_offSphere (lam : ℝ) {μ : ℝ³ → ℂ}
    (hμ : Continuous fun z : S² ↦ μ (z : ℝ³)) {x : ℝ³} (hx : x ∉ Metric.sphere (0 : ℝ³) 1)
    (νx : ℝ³) :
    unitDL'C lam μ x νx =
      (unitDL' lam (fun y ↦ (μ y).re) x νx : ℂ) +
        Complex.I * (unitDL' lam (fun y ↦ (μ y).im) x νx : ℂ) := by
  have hcont : Continuous fun z : S² ↦
      (screenedDL'Kernel lam x (z : ℝ³) νx (particleNormal 0 1 (z : ℝ³)) : ℂ) * μ (z : ℝ³) := by
    have hsq : Continuous fun z : S² ↦ ‖x - (z : ℝ³)‖ :=
      (continuous_const.sub continuous_subtype_val).norm
    have hnz : ∀ z : S², ‖x - (z : ℝ³)‖ ≠ 0 := fun z hz ↦
      hx ((sub_eq_zero.mp (norm_eq_zero.mp hz)) ▸ z.2)
    have hn : Continuous fun z : S² ↦ particleNormal 0 1 (z : ℝ³) :=
      continuous_particleNormal_sphere
    have hzx : Continuous fun z : S² ↦ ⟪νx, x - (z : ℝ³)⟫_ℝ :=
      continuous_const.inner (continuous_const.sub continuous_subtype_val)
    have hzy : Continuous fun z : S² ↦ ⟪particleNormal 0 1 (z : ℝ³), x - (z : ℝ³)⟫_ℝ :=
      hn.inner (continuous_const.sub continuous_subtype_val)
    have hnxy : Continuous fun z : S² ↦ ⟪νx, particleNormal 0 1 (z : ℝ³)⟫_ℝ :=
      continuous_const.inner hn
    have hK : Continuous fun z : S² ↦
        screenedDL'Kernel lam x (z : ℝ³) νx (particleNormal 0 1 (z : ℝ³)) := by
      refine (((Real.continuous_exp.comp (continuous_const.mul hsq)).div_const (4 * Real.pi)).mul
        ((((continuous_const.div (hsq.pow 3) fun z ↦ pow_ne_zero 3 (hnz z)).mul
          ((continuous_const.add (continuous_const.div hsq hnz)).add
            (continuous_const.div (hsq.pow 2) fun z ↦ pow_ne_zero 2 (hnz z)))).mul
          (hzx.mul hzy)).sub
        (((continuous_const.div hsq hnz).add
          (continuous_const.div (hsq.pow 2) fun z ↦ pow_ne_zero 2 (hnz z))).mul
          (((continuous_const.div hsq hnz).mul hnxy).sub
            ((continuous_const.div (hsq.pow 3) fun z ↦ pow_ne_zero 3 (hnz z)).mul
              (hzx.mul hzy)))))).neg.congr fun z ↦ (screenedDL'Kernel_def lam x _ _ _).symm
    exact (Complex.continuous_ofReal.comp hK).mul hμ
  have hint : Integrable
      (fun z : S² ↦
        (screenedDL'Kernel lam x (z : ℝ³) νx (particleNormal 0 1 (z : ℝ³)) : ℂ) * μ (z : ℝ³))
      (volume : Measure ℝ³).toSphere :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (unitDL'C lam μ x νx).re = unitDL' lam (fun y ↦ (μ y).re) x νx := by
    rw [unitDL'C_def, sphereDL'C_def, sphereIntegral_def, one_pow, one_smul]
    simp only [zero_add, one_smul]
    change Complex.reCLM (∫ z : S²,
      (screenedDL'Kernel lam x (z : ℝ³) νx (particleNormal 0 1 (z : ℝ³)) : ℂ) * μ (z : ℝ³)
      ∂(volume : Measure ℝ³).toSphere) = _
    rw [← Complex.reCLM.integral_comp_comm hint, unitDL'_def, sphereDL'_def, sphereIntegral_unit]
    simp [Complex.reCLM_apply]
  have him : (unitDL'C lam μ x νx).im = unitDL' lam (fun y ↦ (μ y).im) x νx := by
    rw [unitDL'C_def, sphereDL'C_def, sphereIntegral_def, one_pow, one_smul]
    simp only [zero_add, one_smul]
    change Complex.imCLM (∫ z : S²,
      (screenedDL'Kernel lam x (z : ℝ³) νx (particleNormal 0 1 (z : ℝ³)) : ℂ) * μ (z : ℝ³)
      ∂(volume : Measure ℝ³).toSphere) = _
    rw [← Complex.imCLM.integral_comp_comm hint, unitDL'_def, sphereDL'_def, sphereIntegral_unit]
    simp [Complex.imCLM_apply]
  apply Complex.ext <;> simp [hre, him]

private lemma paperHarmonicOnSphere_real_decomp (n : ℕ) (m : ℤ) :
    ∃ YRe YIm : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n,
      let c : ℂ := if 0 ≤ m then (-1 : ℂ) ^ m.toNat else 1
      ∀ u : S², paperHarmonicOnSphere n m u =
        c * (((YRe : C(S², ℝ)) u : ℂ) + Complex.I * ((YIm : C(S², ℝ)) u : ℂ)) := by
  have hp := SphericalHarmonic.solidHarmonicPoly3D_mem_complexHarmonicHomog3D n m
  obtain ⟨pRe, hpRe, pIm, hpIm, hpeq⟩ :=
    SphericalHarmonic.exists_realHarmonic_decomp_complexHarmonicHomog3D hp
  refine ⟨⟨MvPolynomial.sphereEval pRe,
      MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hpRe⟩,
    ⟨MvPolynomial.sphereEval pIm,
      MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hpIm⟩, ?_⟩
  intro c u
  rw [paperHarmonicOnSphere_def, ContinuousMap.smul_apply, smul_eq_mul,
    SphericalHarmonic.sphereHarmonic3D_def, SphericalHarmonic.sphereEval3DC_apply, hpeq]
  congr 1
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_map]
  have hev_eq (p : MvPolynomial (Fin 3) ℝ) :
      MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i ↦ ((u : ℝ³).ofLp i : ℂ)) p =
        (MvPolynomial.sphereEval p u : ℂ) := by
    rw [MvPolynomial.sphereEval_apply]
    change MvPolynomial.eval₂ ((algebraMap ℝ ℂ).comp (RingHom.id ℝ))
        (fun i ↦ (algebraMap ℝ ℂ) ((u : ℝ³).ofLp i)) p =
      (algebraMap ℝ ℂ) (MvPolynomial.eval₂ (RingHom.id ℝ) (fun i ↦ (u : ℝ³).ofLp i) p)
    exact (MvPolynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) _).symm
  rw [hev_eq pRe, hev_eq pIm]

private lemma paperHarmonic_re_im_coeff (n : ℕ) (m : ℤ) :
    ∃ (cR : ℝ) (YRe YIm : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n),
      (∀ u : S², (paperHarmonicOnSphere n m u).re = cR * (YRe : C(S², ℝ)) u) ∧
      (∀ u : S², (paperHarmonicOnSphere n m u).im = cR * (YIm : C(S², ℝ)) u) ∧
      (∀ u : S², paperHarmonicOnSphere n m u =
        ((cR : ℂ) * ((YRe : C(S², ℝ)) u : ℂ)) +
          Complex.I * ((cR : ℂ) * ((YIm : C(S², ℝ)) u : ℂ))) := by
  obtain ⟨YRe, YIm, hEq⟩ := paperHarmonicOnSphere_real_decomp n m
  let cR : ℝ := if 0 ≤ m then (-1 : ℝ) ^ m.toNat else 1
  have hcC : (if 0 ≤ m then (-1 : ℂ) ^ m.toNat else 1) = (cR : ℂ) := by
    dsimp [cR]; split_ifs <;> simp
  refine ⟨cR, YRe, YIm, ?_, ?_, ?_⟩
  · intro u; have h := hEq u; rw [hcC] at h
    rw [h]; simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · intro u; have h := hEq u; rw [hcC] at h
    rw [h]; simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · intro u; have h := hEq u; rw [hcC] at h; rw [h]; ring

/-- General diagonalization of `unitSLC` on `paperHarmonicOnSphere n m` for any `r ≥ 0` and
`0 ≤ lam`. -/
theorem unitSLC_paperHarmonic_eq (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    {σ : ℝ³ → ℂ} (hσ : ∀ y : S², σ (y : ℝ³) = paperHarmonicOnSphere n m y) (u : S²) :
    unitSLC lam σ (r • (u : ℝ³)) = (slRad n lam r : ℂ) * paperHarmonicOnSphere n m u := by
  obtain ⟨cR, YRe, YIm, hre, him, hfull⟩ := paperHarmonic_re_im_coeff n m
  have hσ_cont : Continuous fun z : S² ↦ σ (z : ℝ³) := by
    rw [show (fun z : S² ↦ σ (z : ℝ³)) = paperHarmonicOnSphere n m from funext hσ]
    exact (paperHarmonicOnSphere n m).continuous
  rw [unitSLC_eq_re_add_I_im_of_continuous hlam hσ_cont]
  let ZRe : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YRe : C(S², ℝ)),
    Submodule.smul_mem _ cR YRe.2⟩
  let ZIm : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YIm : C(S², ℝ)),
    Submodule.smul_mem _ cR YIm.2⟩
  have hZRe : ∀ y : S², (σ (y : ℝ³)).re = (ZRe : C(S², ℝ)) y := fun y ↦ by
    rw [hσ y, hre y]; rfl
  have hZIm : ∀ y : S², (σ (y : ℝ³)).im = (ZIm : C(S², ℝ)) y := fun y ↦ by
    rw [hσ y, him y]; rfl
  have hsl_re : unitSL lam (fun y ↦ (σ y).re) (r • (u : ℝ³)) =
      slRad n lam r * (ZRe : C(S², ℝ)) u := by
    by_cases hr1 : r = 1
    · subst hr1; simpa using unitSL_sphericalHarmonic_eq_one n ZRe hlam hZRe u
    · exact unitSL_sphericalHarmonic_eq n ZRe lam hr hr1 hZRe u
  have hsl_im : unitSL lam (fun y ↦ (σ y).im) (r • (u : ℝ³)) =
      slRad n lam r * (ZIm : C(S², ℝ)) u := by
    by_cases hr1 : r = 1
    · subst hr1; simpa using unitSL_sphericalHarmonic_eq_one n ZIm hlam hZIm u
    · exact unitSL_sphericalHarmonic_eq n ZIm lam hr hr1 hZIm u
  rw [hsl_re, hsl_im, hfull u]
  change ((slRad n lam r * (cR * (YRe : C(S², ℝ)) u) : ℝ) : ℂ) +
      Complex.I * ((slRad n lam r * (cR * (YIm : C(S², ℝ)) u) : ℝ) : ℂ) = _
  push_cast; ring

/-- General diagonalization of `unitDLC` on `paperHarmonicOnSphere n m` for any `r ≥ 0` and
`0 ≤ lam`. -/
theorem unitDLC_paperHarmonic_eq (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    {μ : ℝ³ → ℂ} (hμ : ∀ y : S², μ (y : ℝ³) = paperHarmonicOnSphere n m y) (u : S²) :
    unitDLC lam μ (r • (u : ℝ³)) = (dlRad n lam r : ℂ) * paperHarmonicOnSphere n m u := by
  obtain ⟨cR, YRe, YIm, hre, him, hfull⟩ := paperHarmonic_re_im_coeff n m
  have hμ_cont : Continuous fun z : S² ↦ μ (z : ℝ³) := by
    rw [show (fun z : S² ↦ μ (z : ℝ³)) = paperHarmonicOnSphere n m from funext hμ]
    exact (paperHarmonicOnSphere n m).continuous
  rw [unitDLC_eq_re_add_I_im_of_continuous hlam hμ_cont]
  let ZRe : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YRe : C(S², ℝ)),
    Submodule.smul_mem _ cR YRe.2⟩
  let ZIm : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YIm : C(S², ℝ)),
    Submodule.smul_mem _ cR YIm.2⟩
  have hZRe : ∀ y : S², (μ (y : ℝ³)).re = (ZRe : C(S², ℝ)) y := fun y ↦ by
    rw [hμ y, hre y]; rfl
  have hZIm : ∀ y : S², (μ (y : ℝ³)).im = (ZIm : C(S², ℝ)) y := fun y ↦ by
    rw [hμ y, him y]; rfl
  have hdl_re : unitDL lam (fun y ↦ (μ y).re) (r • (u : ℝ³)) =
      dlRad n lam r * (ZRe : C(S², ℝ)) u := by
    by_cases hr1 : r = 1
    · subst hr1; simpa using unitDL_sphericalHarmonic_eq_one n ZRe hlam hZRe u
    · exact unitDL_sphericalHarmonic_eq n ZRe lam hr hr1 hZRe u
  have hdl_im : unitDL lam (fun y ↦ (μ y).im) (r • (u : ℝ³)) =
      dlRad n lam r * (ZIm : C(S², ℝ)) u := by
    by_cases hr1 : r = 1
    · subst hr1; simpa using unitDL_sphericalHarmonic_eq_one n ZIm hlam hZIm u
    · exact unitDL_sphericalHarmonic_eq n ZIm lam hr hr1 hZIm u
  rw [hdl_re, hdl_im, hfull u]
  change ((dlRad n lam r * (cR * (YRe : C(S², ℝ)) u) : ℝ) : ℂ) +
      Complex.I * ((dlRad n lam r * (cR * (YIm : C(S², ℝ)) u) : ℝ) : ℂ) = _
  push_cast; ring

/-- **Lemma `lemma:spectra` (`background.tex:210-221`)**: surface spectra of `SL_λ`, `DL⁺_λ`,
and `DL⁻_λ` on `paperHarmonicOnSphere n m`. -/
theorem unitSLC_paperHarmonic_one (n : ℕ) (m : ℤ) {lam : ℝ} (hlam : 0 < lam)
    {σ : ℝ³ → ℂ} (hσ : ∀ y : S², σ (y : ℝ³) = paperHarmonicOnSphere n m y) (u : S²) :
    unitSLC lam σ (u : ℝ³) =
      ((2 * lam * modSphBesselK n lam * modSphBesselI n lam / Real.pi : ℝ) : ℂ) *
        paperHarmonicOnSphere n m u := by
  simpa [slRad_one_eq n hlam] using unitSLC_paperHarmonic_eq n m hlam.le zero_le_one hσ u

/-- Exterior surface jump limit `DL⁺_λ` (`lemma:spectra`, `background.tex:218`). -/
theorem tendsto_unitDLC_paperHarmonic_nhdsGT (n : ℕ) (m : ℤ) {lam : ℝ} (hlam : 0 < lam)
    {μ : ℝ³ → ℂ} (hμ : ∀ y : S², μ (y : ℝ³) = paperHarmonicOnSphere n m y) (u : S²) :
    Tendsto (fun r : ℝ ↦ unitDLC lam μ (r • (u : ℝ³))) (𝓝[>] 1)
      (𝓝 (((2 * lam ^ 2 * deriv (modSphBesselI n) lam * modSphBesselK n lam / Real.pi : ℝ) : ℂ) *
        paperHarmonicOnSphere n m u)) := by
  have hev : (fun r : ℝ ↦ unitDLC lam μ (r • (u : ℝ³))) =ᶠ[𝓝[>] (1 : ℝ)]
      fun r ↦ (dlRad n lam r : ℂ) * paperHarmonicOnSphere n m u := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    exact unitDLC_paperHarmonic_eq n m hlam.le (zero_lt_one.trans hr).le hμ u
  have hlim : Tendsto (fun r : ℝ ↦ (dlRad n lam r : ℂ) * paperHarmonicOnSphere n m u) (𝓝[>] 1)
      (𝓝 (((dlRad n lam 1 + 1 / 2 : ℝ) : ℂ) * paperHarmonicOnSphere n m u)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_dlRad_nhdsGT n hlam.le)).mul_const _
  rw [dlRad_one_plus_half_eq n hlam] at hlim
  exact hlim.congr' hev.symm

/-- Interior surface jump limit `DL⁻_λ` (`lemma:spectra`, `background.tex:218`). -/
theorem tendsto_unitDLC_paperHarmonic_nhdsLT (n : ℕ) (m : ℤ) {lam : ℝ} (hlam : 0 < lam)
    {μ : ℝ³ → ℂ} (hμ : ∀ y : S², μ (y : ℝ³) = paperHarmonicOnSphere n m y) (u : S²) :
    Tendsto (fun r : ℝ ↦ unitDLC lam μ (r • (u : ℝ³))) (𝓝[<] 1)
      (𝓝 (((2 * lam ^ 2 * deriv (modSphBesselK n) lam * modSphBesselI n lam / Real.pi : ℝ) : ℂ) *
        paperHarmonicOnSphere n m u)) := by
  have hev : (fun r : ℝ ↦ unitDLC lam μ (r • (u : ℝ³))) =ᶠ[𝓝[<] (1 : ℝ)]
      fun r ↦ (dlRad n lam r : ℂ) * paperHarmonicOnSphere n m u := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact unitDLC_paperHarmonic_eq n m hlam.le hr.1.le hμ u
  have hlim : Tendsto (fun r : ℝ ↦ (dlRad n lam r : ℂ) * paperHarmonicOnSphere n m u) (𝓝[<] 1)
      (𝓝 (((dlRad n lam 1 - 1 / 2 : ℝ) : ℂ) * paperHarmonicOnSphere n m u)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_dlRad_nhdsLT n hlam.le)).mul_const _
  rw [dlRad_one_sub_half_eq n hlam] at hlim
  exact hlim.congr' hev.symm

/-- **Theorem `thm:LayerSpec` (`background.tex:224-239`)**, `SL_λ` exterior (`r > 1`) in spherical
coordinates `(r, θ, φ)`. -/
theorem unitSLC_paperHarmonic_outer_polarPoint3D (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) {σ : ℝ³ → ℂ}
    (hσ : ∀ y : S², σ (y : ℝ³) = paperHarmonicOnSphere n m y) :
    unitSLC lam σ (SphericalHarmonic.polarPoint3D r θ φ) =
      ((2 * lam * modSphBesselI n lam / Real.pi * modSphBesselK n (lam * r) : ℝ) : ℂ) *
        paperSphericalHarmonic n m θ φ := by
  rw [SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint,
    unitSLC_paperHarmonic_eq n m hlam.le (zero_lt_one.trans hr).le hσ, slRad_eq_outer n hlam hr,
    paperHarmonicOnSphere_colatSpherePoint n m hθ φ]

/-- **Theorem `thm:LayerSpec` (`background.tex:224-239`)**, `SL_λ` interior (`0 < r < 1`) in
spherical coordinates `(r, θ, φ)`. -/
theorem unitSLC_paperHarmonic_inner_polarPoint3D (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) {σ : ℝ³ → ℂ}
    (hσ : ∀ y : S², σ (y : ℝ³) = paperHarmonicOnSphere n m y) :
    unitSLC lam σ (SphericalHarmonic.polarPoint3D r θ φ) =
      ((2 * lam * modSphBesselK n lam / Real.pi * modSphBesselI n (lam * r) : ℝ) : ℂ) *
        paperSphericalHarmonic n m θ φ := by
  rw [SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint,
    unitSLC_paperHarmonic_eq n m hlam.le hr.1.le hσ, slRad_eq_inner n hlam hr,
    paperHarmonicOnSphere_colatSpherePoint n m hθ φ]

/-- **Theorem `thm:LayerSpec` (`background.tex:224-239`)**, `DL_λ` exterior (`r > 1`) in spherical
coordinates `(r, θ, φ)`. -/
theorem unitDLC_paperHarmonic_outer_polarPoint3D (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) {μ : ℝ³ → ℂ}
    (hμ : ∀ y : S², μ (y : ℝ³) = paperHarmonicOnSphere n m y) :
    unitDLC lam μ (SphericalHarmonic.polarPoint3D r θ φ) =
      ((2 * lam ^ 2 * deriv (modSphBesselI n) lam / Real.pi *
          modSphBesselK n (lam * r) : ℝ) : ℂ) *
        paperSphericalHarmonic n m θ φ := by
  rw [SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint,
    unitDLC_paperHarmonic_eq n m hlam.le (zero_lt_one.trans hr).le hμ, dlRad_eq_outer n hlam hr,
    paperHarmonicOnSphere_colatSpherePoint n m hθ φ]

/-- **Theorem `thm:LayerSpec` (`background.tex:224-239`)**, `DL_λ` interior (`0 < r < 1`) in
spherical coordinates `(r, θ, φ)`. -/
theorem unitDLC_paperHarmonic_inner_polarPoint3D (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) {μ : ℝ³ → ℂ}
    (hμ : ∀ y : S², μ (y : ℝ³) = paperHarmonicOnSphere n m y) :
    unitDLC lam μ (SphericalHarmonic.polarPoint3D r θ φ) =
      ((2 * lam ^ 2 * deriv (modSphBesselK n) lam / Real.pi *
          modSphBesselI n (lam * r) : ℝ) : ℂ) *
        paperSphericalHarmonic n m θ φ := by
  rw [SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint,
    unitDLC_paperHarmonic_eq n m hlam.le hr.1.le hμ, dlRad_eq_inner n hlam hr,
    paperHarmonicOnSphere_colatSpherePoint n m hθ φ]

/-- **Appendix B (`Appendix.tex:117`)**, `SL'_λ` exterior (`r > 1`) on
`paperHarmonicOnSphere n m`. -/
theorem unitSL'C_paperHarmonic_outer (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam) (hr : 1 < r)
    {σ : ℝ³ → ℂ} (hσ : ∀ y : S², σ (y : ℝ³) = paperHarmonicOnSphere n m y) (u : S²) :
    unitSL'C lam σ (r • (u : ℝ³)) (u : ℝ³) =
      ((2 * lam ^ 2 * modSphBesselI n lam / Real.pi *
          deriv (modSphBesselK n) (lam * r) : ℝ) : ℂ) *
        paperHarmonicOnSphere n m u := by
  obtain ⟨cR, YRe, YIm, hre, him, hfull⟩ := paperHarmonic_re_im_coeff n m
  have hσ_cont : Continuous fun z : S² ↦ σ (z : ℝ³) := by
    rw [show (fun z : S² ↦ σ (z : ℝ³)) = paperHarmonicOnSphere n m from funext hσ]
    exact (paperHarmonicOnSphere n m).continuous
  have hx : r • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
    have hr0 : 0 ≤ r := (zero_lt_one.trans hr).le
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0,
      norm_eq_of_mem_sphere u, mul_one]; exact hr.ne'
  rw [unitSL'C_eq_re_add_I_im_offSphere lam hσ_cont hx]
  let ZRe : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YRe : C(S², ℝ)),
    Submodule.smul_mem _ cR YRe.2⟩
  let ZIm : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YIm : C(S², ℝ)),
    Submodule.smul_mem _ cR YIm.2⟩
  rw [unitSL'_sphericalHarmonic_eq_outer n ZRe hlam hr (fun y ↦ by rw [hσ y, hre y]; rfl) u,
    unitSL'_sphericalHarmonic_eq_outer n ZIm hlam hr (fun y ↦ by rw [hσ y, him y]; rfl) u,
    hfull u]
  change ((_ * (cR * (YRe : C(S², ℝ)) u) : ℝ) : ℂ) +
      Complex.I * ((_ * (cR * (YIm : C(S², ℝ)) u) : ℝ) : ℂ) = _
  push_cast; ring

/-- **Appendix B (`Appendix.tex:119`)**, `SL'_λ` interior (`0 < r < 1`) on
`paperHarmonicOnSphere n m`. -/
theorem unitSL'C_paperHarmonic_inner (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {σ : ℝ³ → ℂ}
    (hσ : ∀ y : S², σ (y : ℝ³) = paperHarmonicOnSphere n m y) (u : S²) :
    unitSL'C lam σ (r • (u : ℝ³)) (u : ℝ³) =
      ((2 * lam ^ 2 * modSphBesselK n lam / Real.pi *
          deriv (modSphBesselI n) (lam * r) : ℝ) : ℂ) *
        paperHarmonicOnSphere n m u := by
  obtain ⟨cR, YRe, YIm, hre, him, hfull⟩ := paperHarmonic_re_im_coeff n m
  have hσ_cont : Continuous fun z : S² ↦ σ (z : ℝ³) := by
    rw [show (fun z : S² ↦ σ (z : ℝ³)) = paperHarmonicOnSphere n m from funext hσ]
    exact (paperHarmonicOnSphere n m).continuous
  have hx : r • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
      norm_eq_of_mem_sphere u, mul_one]; exact hr.2.ne
  rw [unitSL'C_eq_re_add_I_im_offSphere lam hσ_cont hx]
  let ZRe : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YRe : C(S², ℝ)),
    Submodule.smul_mem _ cR YRe.2⟩
  let ZIm : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YIm : C(S², ℝ)),
    Submodule.smul_mem _ cR YIm.2⟩
  rw [unitSL'_sphericalHarmonic_eq_inner n ZRe hlam hr (fun y ↦ by rw [hσ y, hre y]; rfl) u,
    unitSL'_sphericalHarmonic_eq_inner n ZIm hlam hr (fun y ↦ by rw [hσ y, him y]; rfl) u,
    hfull u]
  change ((_ * (cR * (YRe : C(S², ℝ)) u) : ℝ) : ℂ) +
      Complex.I * ((_ * (cR * (YIm : C(S², ℝ)) u) : ℝ) : ℂ) = _
  push_cast; ring

/-- **Appendix B (`Appendix.tex:117`)**, `DL'_λ` exterior (`r > 1`) on
`paperHarmonicOnSphere n m`. -/
theorem unitDL'C_paperHarmonic_outer (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam) (hr : 1 < r)
    {μ : ℝ³ → ℂ} (hμ : ∀ y : S², μ (y : ℝ³) = paperHarmonicOnSphere n m y) (u : S²) :
    unitDL'C lam μ (r • (u : ℝ³)) (u : ℝ³) =
      ((2 * lam ^ 3 * deriv (modSphBesselI n) lam / Real.pi *
          deriv (modSphBesselK n) (lam * r) : ℝ) : ℂ) *
        paperHarmonicOnSphere n m u := by
  obtain ⟨cR, YRe, YIm, hre, him, hfull⟩ := paperHarmonic_re_im_coeff n m
  have hμ_cont : Continuous fun z : S² ↦ μ (z : ℝ³) := by
    rw [show (fun z : S² ↦ μ (z : ℝ³)) = paperHarmonicOnSphere n m from funext hμ]
    exact (paperHarmonicOnSphere n m).continuous
  have hx : r • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
    have hr0 : 0 ≤ r := (zero_lt_one.trans hr).le
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0,
      norm_eq_of_mem_sphere u, mul_one]; exact hr.ne'
  rw [unitDL'C_eq_re_add_I_im_offSphere lam hμ_cont hx]
  let ZRe : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YRe : C(S², ℝ)),
    Submodule.smul_mem _ cR YRe.2⟩
  let ZIm : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YIm : C(S², ℝ)),
    Submodule.smul_mem _ cR YIm.2⟩
  rw [unitDL'_sphericalHarmonic_eq_outer n ZRe hlam hr (fun y ↦ by rw [hμ y, hre y]; rfl) u,
    unitDL'_sphericalHarmonic_eq_outer n ZIm hlam hr (fun y ↦ by rw [hμ y, him y]; rfl) u,
    hfull u]
  change ((_ * (cR * (YRe : C(S², ℝ)) u) : ℝ) : ℂ) +
      Complex.I * ((_ * (cR * (YIm : C(S², ℝ)) u) : ℝ) : ℂ) = _
  push_cast; ring

/-- **Appendix B (`Appendix.tex:119`)**, `DL'_λ` interior (`0 < r < 1`) on
`paperHarmonicOnSphere n m`. -/
theorem unitDL'C_paperHarmonic_inner (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {μ : ℝ³ → ℂ}
    (hμ : ∀ y : S², μ (y : ℝ³) = paperHarmonicOnSphere n m y) (u : S²) :
    unitDL'C lam μ (r • (u : ℝ³)) (u : ℝ³) =
      ((2 * lam ^ 3 * deriv (modSphBesselK n) lam / Real.pi *
          deriv (modSphBesselI n) (lam * r) : ℝ) : ℂ) *
        paperHarmonicOnSphere n m u := by
  obtain ⟨cR, YRe, YIm, hre, him, hfull⟩ := paperHarmonic_re_im_coeff n m
  have hμ_cont : Continuous fun z : S² ↦ μ (z : ℝ³) := by
    rw [show (fun z : S² ↦ μ (z : ℝ³)) = paperHarmonicOnSphere n m from funext hμ]
    exact (paperHarmonicOnSphere n m).continuous
  have hx : r • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
      norm_eq_of_mem_sphere u, mul_one]; exact hr.2.ne
  rw [unitDL'C_eq_re_add_I_im_offSphere lam hμ_cont hx]
  let ZRe : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YRe : C(S², ℝ)),
    Submodule.smul_mem _ cR YRe.2⟩
  let ZIm : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n := ⟨cR • (YIm : C(S², ℝ)),
    Submodule.smul_mem _ cR YIm.2⟩
  rw [unitDL'_sphericalHarmonic_eq_inner n ZRe hlam hr (fun y ↦ by rw [hμ y, hre y]; rfl) u,
    unitDL'_sphericalHarmonic_eq_inner n ZIm hlam hr (fun y ↦ by rw [hμ y, him y]; rfl) u,
    hfull u]
  change ((_ * (cR * (YRe : C(S², ℝ)) u) : ℝ) : ℂ) +
      Complex.I * ((_ * (cR * (YIm : C(S², ℝ)) u) : ℝ) : ℂ) = _
  push_cast; ring

/-- Spherical-coordinate Appendix B exterior `SL'_λ` formula (`Appendix.tex:117`). -/
theorem unitSL'C_paperHarmonic_outer_polarPoint3D (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) {σ : ℝ³ → ℂ}
    (hσ : ∀ y : S², σ (y : ℝ³) = paperHarmonicOnSphere n m y) :
    unitSL'C lam σ (SphericalHarmonic.polarPoint3D r θ φ)
        (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) =
      ((2 * lam ^ 2 * modSphBesselI n lam / Real.pi *
          deriv (modSphBesselK n) (lam * r) : ℝ) : ℂ) *
        paperSphericalHarmonic n m θ φ := by
  rw [SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint,
    unitSL'C_paperHarmonic_outer n m hlam hr hσ, paperHarmonicOnSphere_colatSpherePoint n m hθ φ]

/-- Spherical-coordinate Appendix B exterior `DL'_λ` formula (`Appendix.tex:117`). -/
theorem unitDL'C_paperHarmonic_outer_polarPoint3D (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) {μ : ℝ³ → ℂ}
    (hμ : ∀ y : S², μ (y : ℝ³) = paperHarmonicOnSphere n m y) :
    unitDL'C lam μ (SphericalHarmonic.polarPoint3D r θ φ)
        (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) =
      ((2 * lam ^ 3 * deriv (modSphBesselI n) lam / Real.pi *
          deriv (modSphBesselK n) (lam * r) : ℝ) : ℂ) *
        paperSphericalHarmonic n m θ φ := by
  rw [SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint,
    unitDL'C_paperHarmonic_outer n m hlam hr hμ, paperHarmonicOnSphere_colatSpherePoint n m hθ φ]

/-- Spherical-coordinate Appendix B interior `SL'_λ` formula (`Appendix.tex:119`). -/
theorem unitSL'C_paperHarmonic_inner_polarPoint3D (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) {σ : ℝ³ → ℂ}
    (hσ : ∀ y : S², σ (y : ℝ³) = paperHarmonicOnSphere n m y) :
    unitSL'C lam σ (SphericalHarmonic.polarPoint3D r θ φ)
        (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) =
      ((2 * lam ^ 2 * modSphBesselK n lam / Real.pi *
          deriv (modSphBesselI n) (lam * r) : ℝ) : ℂ) *
        paperSphericalHarmonic n m θ φ := by
  rw [SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint,
    unitSL'C_paperHarmonic_inner n m hlam hr hσ, paperHarmonicOnSphere_colatSpherePoint n m hθ φ]

/-- Spherical-coordinate Appendix B interior `DL'_λ` formula (`Appendix.tex:119`). -/
theorem unitDL'C_paperHarmonic_inner_polarPoint3D (n : ℕ) (m : ℤ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) {μ : ℝ³ → ℂ}
    (hμ : ∀ y : S², μ (y : ℝ³) = paperHarmonicOnSphere n m y) :
    unitDL'C lam μ (SphericalHarmonic.polarPoint3D r θ φ)
        (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) =
      ((2 * lam ^ 3 * deriv (modSphBesselK n) lam / Real.pi *
          deriv (modSphBesselI n) (lam * r) : ℝ) : ℂ) *
        paperSphericalHarmonic n m θ φ := by
  rw [SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint,
    unitDL'C_paperHarmonic_inner n m hlam hr hμ, paperHarmonicOnSphere_colatSpherePoint n m hθ φ]

end ComplexSpectra

end Papers.arxiv_2104_14068

end
