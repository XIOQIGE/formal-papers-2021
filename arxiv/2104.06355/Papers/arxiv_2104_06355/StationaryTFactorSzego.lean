module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import Papers.arxiv_2104_06355.ToeplitzInvApprox
public import Papers.arxiv_2104_06355.ToeplitzSzegoBridge

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Unconditional `tFactor` Szegő Limit and `L¹`-Lipschitz Stability for `arXiv:2104.06355v1`

This module establishes:

* **Unconditional `tFactor` Szegő asymptotics** (`tendsto_log_tFactor_realToeplitzSymbol_div_n`):
  for even integrable power spectral densities `0 < m_S ≤ f_S ≤ M_S` and `0 ≤ m_K ≤ f_K ≤ M_K`
  on `[-π, π]`,
  `n⁻¹ ln tFactor (T_n(f_S)) (T_n(f_K)) → (2 * π)⁻¹ * stationaryFFactor f_S f_K`
  without assuming Toeplitz commutativity.
* **Parseval-trace identity and five `L¹`-Lipschitz bounds**:
  `abs_log_det_realToeplitzSymbol_sub_le`, `abs_log_tFactor_realToeplitzSymbol_sub_le`,
  `abs_two_mul_klDivOne_realToeplitzSymbol_sub_le`, `abs_stationaryFFactor_sub_le`, and
  `abs_integral_klScalarDiv_sub_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

private lemma neg_pi_le_pi_sf : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]

private lemma integrableOn_log_Icc_of_bounds {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hg : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, g ω ∈ Set.Icc a b) :
    IntegrableOn (fun ω ↦ Real.log (g ω)) (Set.Icc (-Real.pi) Real.pi) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.log (g ω))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    AEMeasurable.aestronglyMeasurable (Real.measurable_log.comp_aemeasurable hg.aemeasurable)
  refine Integrable.of_bound hmeas (max |Real.log a| |Real.log b|) ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
  have hmem := hbnd ω hω
  have hlow : Real.log a ≤ Real.log (g ω) := Real.log_le_log ha hmem.1
  have hupp : Real.log (g ω) ≤ Real.log b :=
    Real.log_le_log (ha.trans_le hmem.1) hmem.2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log b|],
    by linarith [le_abs_self (Real.log b), le_max_right |Real.log a| |Real.log b|]⟩

/-- **Unconditional `tFactor` Szegő limit**: without assuming Toeplitz commutativity,
`n⁻¹ ln tFactor (T_n(f_S)) (T_n(f_K)) → (2 * π)⁻¹ * stationaryFFactor f_S f_K`. -/
theorem tendsto_log_tFactor_realToeplitzSymbol_div_n {fS fK : ℝ → ℝ}
    {mS MS mK MK : ℝ} (hmS : 0 < mS) (hmSK : mS ≤ MS) (hmK : 0 ≤ mK)
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS (-ω) = fS ω)
    (hbndS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω)
    (hbndK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK ω ∈ Set.Icc mK MK) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log (tFactor (Matrix.realToeplitzSymbol n fS) (Matrix.realToeplitzSymbol n fK)))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * stationaryFFactor fS fK)) := by
  have hS_pd (n : ℕ) : (Matrix.realToeplitzSymbol n fS).PosDef :=
    posDef_realToeplitzSymbol_of_bounds hmS hfS hbndS
  let B : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦
    (Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK
  have hB_herm (n : ℕ) : (B n).IsHermitian :=
    isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS hbndS
  have hB_eig (n : ℕ) (i : Fin n) :
      (hB_herm n).eigenvalues i ∈ Set.Icc (2 : ℝ) (mS⁻¹ + 2 + MK) :=
    eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc hmS hmSK hmK hfS hbndS hfK hbndK i
  have hB_pd (n : ℕ) : (B n).PosDef :=
    (hB_herm n).posDef_iff_eigenvalues_pos.mpr fun i ↦ by linarith [(hB_eig n i).1]
  let f1S : ℝ → ℝ := fun ω ↦ 1 + fS ω
  have hf1S_int : IntegrableOn f1S (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hfS
  have heven1S : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f1S (-ω) = f1S ω := fun ω hω ↦ by
    simp only [f1S, hevenS ω hω]
  have hbnd1S : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f1S ω ∈ Set.Icc (1 + mS) (1 + MS) :=
    fun ω hω ↦ ⟨by linarith [(hbndS ω hω).1], by linarith [(hbndS ω hω).2]⟩
  have hS1_pd (n : ℕ) : (1 + Matrix.realToeplitzSymbol n fS).PosDef :=
    posDef_one_add_of_posSemidef (hS_pd n).posSemidef
  have hlim_S := tendsto_log_det_realToeplitzSymbol_div_n hmS hmSK hfS hevenS hbndS
  have hlim_1S := tendsto_log_det_realToeplitzSymbol_div_n
    (by linarith : 0 < 1 + mS) (by linarith : 1 + mS ≤ 1 + MS) hf1S_int heven1S hbnd1S
  let gB : ℝ → ℝ := fun ω ↦ (fS ω)⁻¹ + 2 + fK ω
  have hgB_int : IntegrableOn gB (Set.Icc (-Real.pi) Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
    have hinv : IntegrableOn (fun ω ↦ (fS ω)⁻¹) (Set.Icc (-Real.pi) Real.pi) volume := by
      refine Integrable.of_bound
        hfS.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable mS⁻¹ ?_
      refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hmS.trans_le (hbndS ω hω).1))]
      exact inv_anti₀ hmS (hbndS ω hω).1
    exact (hinv.add (integrableOn_const (C := (2 : ℝ)) (hs := measure_Icc_lt_top.ne))).add hfK
  have hgB_bnd : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, gB ω ∈ Set.Icc (2 : ℝ) (mS⁻¹ + 2 + MK) := by
    intro ω hω
    have hS0 : 0 < fS ω := hmS.trans_le (hbndS ω hω).1
    have hSinv : (fS ω)⁻¹ ≤ mS⁻¹ := inv_anti₀ hmS (hbndS ω hω).1
    have hSinv_pos : 0 < (fS ω)⁻¹ := inv_pos.mpr hS0
    have hK0 : 0 ≤ fK ω := hmK.trans (hbndK ω hω).1
    exact ⟨by linarith, by linarith [(hbndK ω hω).2]⟩
  have hm_le_B : (2 : ℝ) ≤ mS⁻¹ + 2 + MK := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    have h := hgB_bnd 0 h0
    exact h.1.trans h.2
  have hlogB_cont : ContinuousOn Real.log (Set.Icc (2 : ℝ) (mS⁻¹ + 2 + MK)) := fun x hx ↦
    (Real.continuousAt_log (by linarith [hx.1] : x ≠ 0)).continuousWithinAt
  have hdistB := hasSymbolEigenvalueDist_inv_add_two_add_realToeplitzSymbol
    hmS hmSK hfS hevenS hbndS hfK hevenK
  have hdistB' : Matrix.HasSymbolEigenvalueDist atTop id
      (fun n ↦ (B n).map Complex.ofReal) (MeasureTheory.symmPiBox 1)
      (fun θ ↦ (gB (θ 0) : ℂ)) := by
    convert hdistB using 2
    simp only [gB]; push_cast; rfl
  have hlim_B_raw := tendsto_avg_hermitian_comp_of_hasSymbolEigenvalueDist
    hB_herm hgB_int hdistB' hm_le_B (Eventually.of_forall hB_eig) hgB_bnd hlogB_cont
  have hlim_B : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (B n).det) atTop
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω))) := by
    refine hlim_B_raw.congr fun n ↦ ?_
    have hdet : (B n).det = ∏ i : Fin n, (hB_herm n).eigenvalues i := by
      simpa using (hB_herm n).det_eq_prod_eigenvalues
    rw [hdet, Real.log_prod fun i _ ↦
      (by linarith [(hB_eig n i).1] : (hB_herm n).eigenvalues i ≠ 0)]
  have hlogS_int : IntegrableOn (fun ω ↦ Real.log (fS ω)) (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_log_Icc_of_bounds hmS hfS hbndS
  have hlogB_int : IntegrableOn (fun ω ↦ Real.log (gB ω)) (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_log_Icc_of_bounds (by norm_num) hgB_int hgB_bnd
  have hlog1S_int :
      IntegrableOn (fun ω ↦ Real.log (f1S ω)) (Set.Icc (-Real.pi) Real.pi) volume :=
    integrableOn_log_Icc_of_bounds (by linarith) hf1S_int hbnd1S
  have hcomb_lim := (hlim_S.add hlim_B).sub (hlim_1S.const_mul 2)
  have hseq_eq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n fS).det +
        (n : ℝ)⁻¹ * Real.log (B n).det -
        2 * ((n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f1S).det)) =
      fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log (tFactor (Matrix.realToeplitzSymbol n fS) (Matrix.realToeplitzSymbol n fK)) := by
    funext n
    rw [tFactor_eq_mul_det_inv_add_two_add (hS_pd n), ← realToeplitzSymbol_one_add n hfS]
    change _ = (n : ℝ)⁻¹ * Real.log ((Matrix.realToeplitzSymbol n fS).det * (B n).det /
      (1 + Matrix.realToeplitzSymbol n fS).det ^ 2)
    have hSdet : (Matrix.realToeplitzSymbol n fS).det ≠ 0 := (hS_pd n).det_pos.ne'
    have hBdet : (B n).det ≠ 0 := (hB_pd n).det_pos.ne'
    have h1Sdet : (1 + Matrix.realToeplitzSymbol n fS).det ≠ 0 := (hS1_pd n).det_pos.ne'
    have h1S_sq : (1 + Matrix.realToeplitzSymbol n fS).det ^ 2 ≠ 0 := pow_ne_zero 2 h1Sdet
    rw [Real.log_div (mul_ne_zero hSdet hBdet) h1S_sq,
      Real.log_mul hSdet hBdet, Real.log_pow]
    change (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n fS).det +
        (n : ℝ)⁻¹ * Real.log (B n).det -
        2 * ((n : ℝ)⁻¹ * Real.log (1 + Matrix.realToeplitzSymbol n fS).det) = _
    ring
  have hcomb_lim' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        Real.log (tFactor (Matrix.realToeplitzSymbol n fS) (Matrix.realToeplitzSymbol n fK)))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (fS ω)) +
        (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω)) -
        2 * ((2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f1S ω))))) :=
    hcomb_lim.congr (congrFun hseq_eq)
  have hrhs_eq :
      (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (fS ω)) +
        (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω)) -
        2 * ((2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f1S ω))) =
      (2 * Real.pi)⁻¹ * stationaryFFactor fS fK := by
    have hlin1 :
        (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (fS ω)) +
          (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω)) -
          2 * ((2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f1S ω))) =
        (2 * Real.pi)⁻¹ * (((∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (fS ω)) +
            (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω))) -
          2 * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f1S ω))) := by ring
    have hsum_int :
        (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (fS ω)) +
          (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (gB ω)) =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, (Real.log (fS ω) + Real.log (gB ω)) :=
      (integral_add hlogS_int hlogB_int).symm
    have hmul_int :
        2 * (∫ ω in Set.Icc (-Real.pi) Real.pi, Real.log (f1S ω)) =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, (2 * Real.log (f1S ω)) :=
      (integral_const_mul 2 _).symm
    have hsub_int :
        (∫ ω in Set.Icc (-Real.pi) Real.pi, (Real.log (fS ω) + Real.log (gB ω))) -
          (∫ ω in Set.Icc (-Real.pi) Real.pi, (2 * Real.log (f1S ω))) =
        ∫ ω in Set.Icc (-Real.pi) Real.pi,
          ((Real.log (fS ω) + Real.log (gB ω)) - 2 * Real.log (f1S ω)) :=
      (integral_sub (hlogS_int.add hlogB_int) (hlog1S_int.const_mul 2)).symm
    rw [hlin1, hsum_int, hmul_int, hsub_int, stationaryFFactor_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun ω hω ↦ ?_
    have hS0 : 0 < fS ω := hmS.trans_le (hbndS ω hω).1
    have hB0 : 0 < gB ω := by linarith [(hgB_bnd ω hω).1]
    have h1S0 : 0 < f1S ω := by linarith
    have hid : 1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2 = fS ω * gB ω / (f1S ω) ^ 2 := by
      dsimp only [gB, f1S]; field_simp [hS0.ne', h1S0.ne']; ring
    rw [hid, Real.log_div (mul_ne_zero hS0.ne' hB0.ne') (pow_ne_zero 2 h1S0.ne'),
      Real.log_mul hS0.ne' hB0.ne', Real.log_pow]
    push_cast; ring
  rwa [hrhs_eq] at hcomb_lim'

/-! ### 2. Parseval-trace identity and trace bounds for `Matrix.realToeplitzSymbol` -/

private lemma trace_mul_realToeplitzSymbol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Icc (-Real.pi) Real.pi) volume) :
    (M * Matrix.realToeplitzSymbol n h).trace =
      (2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi, h ω *
        ((fun i : Fin n ↦ Real.cos ((i : ℝ) * ω)) ⬝ᵥ
            (M *ᵥ (fun i : Fin n ↦ Real.cos ((i : ℝ) * ω))) +
          (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω)) ⬝ᵥ
            (M *ᵥ (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω)))) := by
  have hh_int := intervalIntegrable_of_integrableOn_Icc hh
  have hint_term (i j : Fin n) : IntervalIntegrable
      (fun ω ↦ M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)))
      volume (-Real.pi) Real.pi :=
    (hh_int.mul_continuousOn (by fun_prop)).const_mul (M i j)
  have hint_inner (i : Fin n) : IntervalIntegrable
      (fun ω ↦ ∑ j : Fin n, M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)))
      volume (-Real.pi) Real.pi := by
    have hsum : (fun ω ↦ ∑ j : Fin n, M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω))) =
        ∑ j : Fin n, fun ω ↦ M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)) := by
      ext ω; simp
    rw [hsum]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_term i j
  calc (M * Matrix.realToeplitzSymbol n h).trace
      = ∑ i : Fin n, ∑ j : Fin n, M i j * Matrix.realToeplitzSymbol n h j i := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          (2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi,
            M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.realToeplitzSymbol_apply, intervalIntegral.integral_const_mul]
        ring
    _ = (2 * Real.pi)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          ∫ ω in -Real.pi..Real.pi, M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)) := by
        simp_rw [← Finset.mul_sum]
    _ = (2 * Real.pi)⁻¹ * ∑ i : Fin n, ∫ ω in -Real.pi..Real.pi,
          ∑ j : Fin n, M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (intervalIntegral.integral_finsetSum fun j _ ↦ hint_term i j).symm
    _ = (2 * Real.pi)⁻¹ * ∫ ω in -Real.pi..Real.pi,
          ∑ i : Fin n, ∑ j : Fin n, M i j * (h ω * Real.cos (((j : ℝ) - (i : ℝ)) * ω)) := by
        congr 1
        exact (intervalIntegral.integral_finsetSum fun i _ ↦ hint_inner i).symm
    _ = _ := by
        congr 1
        refine intervalIntegral.integral_congr fun ω _ ↦ ?_
        have hdot :
            (fun i : Fin n ↦ Real.cos ((i : ℝ) * ω)) ⬝ᵥ
                (M *ᵥ (fun i : Fin n ↦ Real.cos ((i : ℝ) * ω))) +
              (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω)) ⬝ᵥ
                (M *ᵥ (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω))) =
              ∑ i : Fin n, ∑ j : Fin n, M i j * Real.cos (((j : ℝ) - (i : ℝ)) * ω) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show ((j : ℝ) - (i : ℝ)) * ω = (j : ℝ) * ω - (i : ℝ) * ω by ring, Real.cos_sub]
          ring
        rw [hdot, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_dotProduct_mulVec_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x : Fin n → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ C ^ 2 * (x ⬝ᵥ x)) (x : Fin n → ℝ) :
    |x ⬝ᵥ (M *ᵥ x)| ≤ C * (x ⬝ᵥ x) := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcs : (x ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (x ⬝ᵥ x) * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (M *ᵥ x)
  have hsq : (x ⬝ᵥ (M *ᵥ x)) ^ 2 ≤ (C * (x ⬝ᵥ x)) ^ 2 := by
    calc (x ⬝ᵥ (M *ᵥ x)) ^ 2
        ≤ (x ⬝ᵥ x) * ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) := hcs
      _ ≤ (x ⬝ᵥ x) * (C ^ 2 * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (hM x) hxx
      _ = (C * (x ⬝ᵥ x)) ^ 2 := by ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (mul_nonneg hC hxx))

private lemma abs_trace_mul_realToeplitzSymbol_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x : Fin n → ℝ, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ C ^ 2 * (x ⬝ᵥ x))
    {h : ℝ → ℝ} (hh : IntegrableOn h (Set.Icc (-Real.pi) Real.pi) volume) :
    |(M * Matrix.realToeplitzSymbol n h).trace| ≤
      (n : ℝ) * ((2 * Real.pi)⁻¹ * C * ∫ ω in Set.Icc (-Real.pi) Real.pi, |h ω|) := by
  rw [trace_mul_realToeplitzSymbol M hh, abs_mul,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  let Q : ℝ → ℝ := fun ω ↦
    (fun i : Fin n ↦ Real.cos ((i : ℝ) * ω)) ⬝ᵥ
        (M *ᵥ (fun i : Fin n ↦ Real.cos ((i : ℝ) * ω))) +
      (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω)) ⬝ᵥ
        (M *ᵥ (fun i : Fin n ↦ Real.sin ((i : ℝ) * ω)))
  have hQ_cont : Continuous Q := by
    dsimp only [Q, dotProduct, Matrix.mulVec]; fun_prop
  have hQ_bound (ω : ℝ) : |Q ω| ≤ C * (n : ℝ) := by
    let vc : Fin n → ℝ := fun i ↦ Real.cos ((i : ℝ) * ω)
    let vs : Fin n → ℝ := fun i ↦ Real.sin ((i : ℝ) * ω)
    have hdot_sum : vc ⬝ᵥ vc + vs ⬝ᵥ vs = (n : ℝ) := by
      simp only [dotProduct, vc, vs, ← Finset.sum_add_distrib]
      have hterm (i : Fin n) :
          Real.cos ((i : ℝ) * ω) * Real.cos ((i : ℝ) * ω) +
            Real.sin ((i : ℝ) * ω) * Real.sin ((i : ℝ) * ω) = 1 := by
        simpa [sq] using Real.cos_sq_add_sin_sq ((i : ℝ) * ω)
      simp [hterm]
    calc |Q ω|
        ≤ |vc ⬝ᵥ (M *ᵥ vc)| + |vs ⬝ᵥ (M *ᵥ vs)| := abs_add_le _ _
      _ ≤ C * (vc ⬝ᵥ vc) + C * (vs ⬝ᵥ vs) :=
          add_le_add (abs_dotProduct_mulVec_le hC hM vc) (abs_dotProduct_mulVec_le hC hM vs)
      _ = C * (vc ⬝ᵥ vc + vs ⬝ᵥ vs) := by ring
      _ = C * (n : ℝ) := by rw [hdot_sum]
  have h_abs_int : IntervalIntegrable (fun ω ↦ |h ω|) volume (-Real.pi) Real.pi :=
    (intervalIntegrable_of_integrableOn_Icc hh).abs
  have h_prod_int : IntervalIntegrable (fun ω ↦ |h ω * Q ω|) volume (-Real.pi) Real.pi :=
    ((intervalIntegrable_of_integrableOn_Icc hh).mul_continuousOn hQ_cont.continuousOn).abs
  have h_rhs_int : IntervalIntegrable (fun ω ↦ |h ω| * (C * (n : ℝ))) volume (-Real.pi) Real.pi :=
    h_abs_int.mul_const (C * (n : ℝ))
  have h_abs := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := fun ω ↦ h ω * Q ω) neg_pi_le_pi_sf
  have h_mono := intervalIntegral.integral_mono_on neg_pi_le_pi_sf h_prod_int h_rhs_int
    fun ω _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hQ_bound ω) (abs_nonneg _)
  rw [intervalIntegral.integral_mul_const] at h_mono
  have h_icc : ∫ ω in -Real.pi..Real.pi, |h ω| = ∫ ω in Set.Icc (-Real.pi) Real.pi, |h ω| := by
    rw [intervalIntegral.integral_of_le neg_pi_le_pi_sf, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [h_icc] at h_mono
  have hstep := mul_le_mul_of_nonneg_left (h_abs.trans h_mono) (inv_pos.mpr Real.two_pi_pos).le
  exact hstep.trans_eq (by ring)

private lemma log_det_realToeplitzSymbol_sub_le_aux {n : ℕ}
    {f₁ f₂ : ℝ → ℝ} {m M : ℝ} (hm : 0 < m)
    (hf₁ : IntegrableOn f₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₁ ω ∈ Set.Icc m M)
    (hf₂ : IntegrableOn f₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₂ ω ∈ Set.Icc m M) :
    |(n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f₁).det -
        (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f₂).det| ≤
      (2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr (by positivity))
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let A₁ := Matrix.realToeplitzSymbol n f₁
  let A₂ := Matrix.realToeplitzSymbol n f₂
  have hA₁ := posDef_realToeplitzSymbol_of_bounds hm hf₁ hbnd₁ (n := n)
  have hA₂ := posDef_realToeplitzSymbol_of_bounds hm hf₂ hbnd₂ (n := n)
  have hsub12 : A₁ - A₂ = Matrix.realToeplitzSymbol n (f₁ - f₂) :=
    (Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hf₁)
      (intervalIntegrable_of_integrableOn_Icc hf₂)).symm
  have hsub21 : A₂ - A₁ = Matrix.realToeplitzSymbol n (f₂ - f₁) :=
    (Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hf₂)
      (intervalIntegrable_of_integrableOn_Icc hf₁)).symm
  have htr12 := abs_trace_mul_realToeplitzSymbol_le (inv_nonneg.mpr hm.le)
    (inv_mulVec_dot_le_of_eigenvalues_ge hA₂ hm fun i ↦
      (eigenvalues_realToeplitzSymbol_mem_Icc hf₂ hbnd₂ i).1)
    (hf₁.sub hf₂)
  have htr21 := abs_trace_mul_realToeplitzSymbol_le (inv_nonneg.mpr hm.le)
    (inv_mulVec_dot_le_of_eigenvalues_ge hA₁ hm fun i ↦
      (eigenvalues_realToeplitzSymbol_mem_Icc hf₁ hbnd₁ i).1)
    (hf₂.sub hf₁)
  have hlog12 : Real.log A₁.det - Real.log A₂.det ≤ (A₂⁻¹ * (A₁ - A₂)).trace := by
    linarith [Matrix.log_det_le_add_trace_mul_sub hA₂ hA₁]
  have hlog21 : Real.log A₂.det - Real.log A₁.det ≤ (A₁⁻¹ * (A₂ - A₁)).trace := by
    linarith [Matrix.log_det_le_add_trace_mul_sub hA₁ hA₂]
  have habs_int_sym :
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |(f₂ - f₁) ω| =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm (f₂ ω) (f₁ ω)
  have hdiff_abs : |Real.log A₁.det - Real.log A₂.det| ≤
      (n : ℝ) * ((2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) := by
    have hcoeff : (2 * Real.pi)⁻¹ * m⁻¹ = (2 * Real.pi * m)⁻¹ := by ring
    change |(A₁⁻¹ * Matrix.realToeplitzSymbol n (f₂ - f₁)).trace| ≤ _ at htr21
    change |(A₂⁻¹ * Matrix.realToeplitzSymbol n (f₁ - f₂)).trace| ≤ _ at htr12
    rw [abs_le]; constructor
    · have h1 : Real.log A₂.det - Real.log A₁.det ≤
          (n : ℝ) * ((2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) :=
        calc Real.log A₂.det - Real.log A₁.det
            ≤ (A₁⁻¹ * (A₂ - A₁)).trace := hlog21
          _ = (A₁⁻¹ * Matrix.realToeplitzSymbol n (f₂ - f₁)).trace := by rw [hsub21]
          _ ≤ |(A₁⁻¹ * Matrix.realToeplitzSymbol n (f₂ - f₁)).trace| := le_abs_self _
          _ ≤ (n : ℝ) * ((2 * Real.pi)⁻¹ * m⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |(f₂ - f₁) ω|) := htr21
          _ = (n : ℝ) * ((2 * Real.pi * m)⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) := by
              rw [habs_int_sym, hcoeff]
      linarith
    · have h2 : Real.log A₁.det - Real.log A₂.det ≤
          (n : ℝ) * ((2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) :=
        calc Real.log A₁.det - Real.log A₂.det
            ≤ (A₂⁻¹ * (A₁ - A₂)).trace := hlog12
          _ = (A₂⁻¹ * Matrix.realToeplitzSymbol n (f₁ - f₂)).trace := by rw [hsub12]
          _ ≤ |(A₂⁻¹ * Matrix.realToeplitzSymbol n (f₁ - f₂)).trace| := le_abs_self _
          _ ≤ (n : ℝ) * ((2 * Real.pi)⁻¹ * m⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |(f₁ - f₂) ω|) := htr12
          _ = (n : ℝ) * ((2 * Real.pi * m)⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) := by
              dsimp only [Pi.sub_apply]; rw [hcoeff]
      linarith
  have hscaled : (n : ℝ)⁻¹ * |Real.log A₁.det - Real.log A₂.det| ≤
      (2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
    calc (n : ℝ)⁻¹ * |Real.log A₁.det - Real.log A₂.det|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((2 * Real.pi * m)⁻¹ *
            ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|)) :=
          mul_le_mul_of_nonneg_left hdiff_abs (inv_nonneg.mpr hn_pos.le)
      _ = (2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  exact hscaled

/-! ### 3. Five `L¹`-Lipschitz bounds -/

/-- `L¹`-Lipschitz bound on normalized log-determinants of `Matrix.realToeplitzSymbol`. -/
theorem abs_log_det_realToeplitzSymbol_sub_le (n : ℕ) {f₁ f₂ : ℝ → ℝ} {m M : ℝ} (hm : 0 < m)
    (hf₁ : IntegrableOn f₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₁ ω ∈ Set.Icc m M)
    (hf₂ : IntegrableOn f₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₂ ω ∈ Set.Icc m M) :
    |(n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f₁).det -
        (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n f₂).det| ≤
      (2 * Real.pi * m)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| :=
  log_det_realToeplitzSymbol_sub_le_aux hm hf₁ hbnd₁ hf₂ hbnd₂

private lemma abs_log_det_B_sub_fK_le (n : ℕ) {fS fK₁ fK₂ : ℝ → ℝ} {mS MS mK MK : ℝ}
    (hmS : 0 < mS) (hmSK : mS ≤ MS) (hmK : 0 ≤ mK)
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS)
    (hfK₁ : IntegrableOn fK₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK₁ ω ∈ Set.Icc mK MK)
    (hfK₂ : IntegrableOn fK₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK₂ ω ∈ Set.Icc mK MK) :
    let B : (ℝ → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun fK ↦ (Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK
    |(n : ℝ)⁻¹ * Real.log (B fK₁).det - (n : ℝ)⁻¹ * Real.log (B fK₂).det| ≤
      (4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω| := by
  intro B
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB_herm (fK : ℝ → ℝ) : (B fK).IsHermitian :=
    isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS hbndS
  have hB₁_eig (i : Fin n) :
      (hB_herm fK₁).eigenvalues i ∈ Set.Icc (2 : ℝ) (mS⁻¹ + 2 + MK) :=
    eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc hmS hmSK hmK hfS hbndS hfK₁ hbndK₁ i
  have hB₂_eig (i : Fin n) :
      (hB_herm fK₂).eigenvalues i ∈ Set.Icc (2 : ℝ) (mS⁻¹ + 2 + MK) :=
    eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc hmS hmSK hmK hfS hbndS hfK₂ hbndK₂ i
  have hB₁_pd : (B fK₁).PosDef :=
    (hB_herm fK₁).posDef_iff_eigenvalues_pos.mpr fun i ↦ by linarith [(hB₁_eig i).1]
  have hB₂_pd : (B fK₂).PosDef :=
    (hB_herm fK₂).posDef_iff_eigenvalues_pos.mpr fun i ↦ by linarith [(hB₂_eig i).1]
  have hsub12 : B fK₁ - B fK₂ = Matrix.realToeplitzSymbol n (fK₁ - fK₂) := by
    dsimp only [B]
    rw [show ((Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK₁) -
        ((Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK₂) =
        Matrix.realToeplitzSymbol n fK₁ - Matrix.realToeplitzSymbol n fK₂ from by abel]
    exact (Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hfK₁)
      (intervalIntegrable_of_integrableOn_Icc hfK₂)).symm
  have hsub21 : B fK₂ - B fK₁ = Matrix.realToeplitzSymbol n (fK₂ - fK₁) := by
    dsimp only [B]
    rw [show ((Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK₂) -
        ((Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK₁) =
        Matrix.realToeplitzSymbol n fK₂ - Matrix.realToeplitzSymbol n fK₁ from by abel]
    exact (Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hfK₂)
      (intervalIntegrable_of_integrableOn_Icc hfK₁)).symm
  have htr12 := abs_trace_mul_realToeplitzSymbol_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (inv_mulVec_dot_le_of_eigenvalues_ge hB₂_pd (by norm_num) fun i ↦ (hB₂_eig i).1)
    (hfK₁.sub hfK₂)
  have htr21 := abs_trace_mul_realToeplitzSymbol_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    (inv_mulVec_dot_le_of_eigenvalues_ge hB₁_pd (by norm_num) fun i ↦ (hB₁_eig i).1)
    (hfK₂.sub hfK₁)
  have hlog12 : Real.log (B fK₁).det - Real.log (B fK₂).det ≤
      ((B fK₂)⁻¹ * (B fK₁ - B fK₂)).trace := by
    linarith [Matrix.log_det_le_add_trace_mul_sub hB₂_pd hB₁_pd]
  have hlog21 : Real.log (B fK₂).det - Real.log (B fK₁).det ≤
      ((B fK₁)⁻¹ * (B fK₂ - B fK₁)).trace := by
    linarith [Matrix.log_det_le_add_trace_mul_sub hB₁_pd hB₂_pd]
  have habs_int_sym :
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |(fK₂ - fK₁) ω| =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm (fK₂ ω) (fK₁ ω)
  have hcoeff : (2 * Real.pi)⁻¹ * (2 : ℝ)⁻¹ = (4 * Real.pi)⁻¹ := by ring
  have hdiff_abs : |Real.log (B fK₁).det - Real.log (B fK₂).det| ≤
      (n : ℝ) * ((4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|) := by
    rw [abs_le]; constructor
    · have h1 : Real.log (B fK₂).det - Real.log (B fK₁).det ≤
          (n : ℝ) * ((4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|) :=
        calc Real.log (B fK₂).det - Real.log (B fK₁).det
            ≤ ((B fK₁)⁻¹ * (B fK₂ - B fK₁)).trace := hlog21
          _ = ((B fK₁)⁻¹ * Matrix.realToeplitzSymbol n (fK₂ - fK₁)).trace := by rw [hsub21]
          _ ≤ |((B fK₁)⁻¹ * Matrix.realToeplitzSymbol n (fK₂ - fK₁)).trace| := le_abs_self _
          _ ≤ (n : ℝ) * ((2 * Real.pi)⁻¹ * (2 : ℝ)⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |(fK₂ - fK₁) ω|) := htr21
          _ = (n : ℝ) * ((4 * Real.pi)⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|) := by
              rw [habs_int_sym, hcoeff]
      linarith
    · have h2 : Real.log (B fK₁).det - Real.log (B fK₂).det ≤
          (n : ℝ) * ((4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|) :=
        calc Real.log (B fK₁).det - Real.log (B fK₂).det
            ≤ ((B fK₂)⁻¹ * (B fK₁ - B fK₂)).trace := hlog12
          _ = ((B fK₂)⁻¹ * Matrix.realToeplitzSymbol n (fK₁ - fK₂)).trace := by rw [hsub12]
          _ ≤ |((B fK₂)⁻¹ * Matrix.realToeplitzSymbol n (fK₁ - fK₂)).trace| := le_abs_self _
          _ ≤ (n : ℝ) * ((2 * Real.pi)⁻¹ * (2 : ℝ)⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |(fK₁ - fK₂) ω|) := htr12
          _ = (n : ℝ) * ((4 * Real.pi)⁻¹ *
                ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|) := by
              dsimp only [Pi.sub_apply]; rw [hcoeff]
      linarith
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |Real.log (B fK₁).det - Real.log (B fK₂).det|
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((4 * Real.pi)⁻¹ *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|)) :=
        mul_le_mul_of_nonneg_left hdiff_abs (inv_nonneg.mpr hn_pos.le)
    _ = (4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω| := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma abs_log_det_B_sub_fS_le (n : ℕ) {fS₁ fS₂ fK : ℝ → ℝ} {mS MS mK MK : ℝ}
    (hmS : 0 < mS) (hmSK : mS ≤ MS) (hmK : 0 ≤ mK)
    (hfS₁ : IntegrableOn fS₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS₁ ω ∈ Set.Icc mS MS)
    (hfS₂ : IntegrableOn fS₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS₂ ω ∈ Set.Icc mS MS)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK ω ∈ Set.Icc mK MK) :
    let B : (ℝ → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
      fun fS ↦ (Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK
    |(n : ℝ)⁻¹ * Real.log (B fS₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂).det| ≤
      (2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| := by
  intro B
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let S₁ := Matrix.realToeplitzSymbol n fS₁
  let S₂ := Matrix.realToeplitzSymbol n fS₂
  have hS₁ := posDef_realToeplitzSymbol_of_bounds hmS hfS₁ hbndS₁ (n := n)
  have hS₂ := posDef_realToeplitzSymbol_of_bounds hmS hfS₂ hbndS₂ (n := n)
  have hB₁_herm := isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS₁ hbndS₁
  have hB₂_herm := isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS₂ hbndS₂
  have hB₁_eig (i : Fin n) :=
    eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc hmS hmSK hmK hfS₁ hbndS₁ hfK hbndK i
  have hB₂_eig (i : Fin n) :=
    eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc hmS hmSK hmK hfS₂ hbndS₂ hfK hbndK i
  have hB₁_pd : (B fS₁).PosDef :=
    hB₁_herm.posDef_iff_eigenvalues_pos.mpr fun i ↦ by linarith [(hB₁_eig i).1]
  have hB₂_pd : (B fS₂).PosDef :=
    hB₂_herm.posDef_iff_eigenvalues_pos.mpr fun i ↦ by linarith [(hB₂_eig i).1]
  have hstep {X Y : ℝ → ℝ} {BX BY : Matrix (Fin n) (Fin n) ℝ}
      (hSX : (Matrix.realToeplitzSymbol n X).PosDef)
      (hSY : (Matrix.realToeplitzSymbol n Y).PosDef)
      (hBX : BX.PosDef) (hBY : BY.PosDef)
      (heigX : ∀ i, mS ≤ hSX.1.eigenvalues i) (heigY : ∀ i, mS ≤ hSY.1.eigenvalues i)
      (heigBY : ∀ i, (2 : ℝ) ≤ hBY.1.eigenvalues i)
      (hXint : IntegrableOn X (Set.Icc (-Real.pi) Real.pi) volume)
      (hYint : IntegrableOn Y (Set.Icc (-Real.pi) Real.pi) volume)
      (hdiff : BX - BY = (Matrix.realToeplitzSymbol n X)⁻¹ - (Matrix.realToeplitzSymbol n Y)⁻¹) :
      Real.log BX.det - Real.log BY.det ≤
        (n : ℝ) * ((2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |Y ω - X ω|) := by
    let SX := Matrix.realToeplitzSymbol n X
    let SY := Matrix.realToeplitzSymbol n Y
    have hSX_inv : SX⁻¹ * SX = 1 :=
      Matrix.nonsing_inv_mul SX (isUnit_iff_ne_zero.mpr hSX.det_pos.ne')
    have hSY_mul : SY * SY⁻¹ = 1 :=
      Matrix.mul_nonsing_inv SY (isUnit_iff_ne_zero.mpr hSY.det_pos.ne')
    have hinv_sub : SX⁻¹ - SY⁻¹ = SX⁻¹ * (SY - SX) * SY⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hSY_mul, Matrix.mul_one,
        hSX_inv, Matrix.one_mul]
    have hT_sub : SY - SX = Matrix.realToeplitzSymbol n (Y - X) :=
      (Matrix.realToeplitzSymbol_sub n (intervalIntegrable_of_integrableOn_Icc hYint)
        (intervalIntegrable_of_integrableOn_Icc hXint)).symm
    let M : Matrix (Fin n) (Fin n) ℝ := SY⁻¹ * BY⁻¹ * SX⁻¹
    have htr_eq : (BY⁻¹ * (BX - BY)).trace = (M * Matrix.realToeplitzSymbol n (Y - X)).trace := by
      rw [hdiff, hinv_sub, hT_sub]
      calc (BY⁻¹ * (SX⁻¹ * Matrix.realToeplitzSymbol n (Y - X) * SY⁻¹)).trace
          = ((BY⁻¹ * SX⁻¹ * Matrix.realToeplitzSymbol n (Y - X)) * SY⁻¹).trace := by
            simp only [Matrix.mul_assoc]
        _ = (SY⁻¹ * (BY⁻¹ * SX⁻¹ * Matrix.realToeplitzSymbol n (Y - X))).trace :=
            Matrix.trace_mul_comm _ _
        _ = (M * Matrix.realToeplitzSymbol n (Y - X)).trace := by
            simp only [M, Matrix.mul_assoc]
    have hM_bound (x : Fin n → ℝ) : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (2⁻¹ * mS⁻¹ ^ 2) ^ 2 * (x ⬝ᵥ x) := by
      have h1 := inv_mulVec_dot_le_of_eigenvalues_ge hSX hmS heigX x
      have h2 := inv_mulVec_dot_le_of_eigenvalues_ge hBY (by norm_num : (0 : ℝ) < 2) heigBY
        (SX⁻¹ *ᵥ x)
      have h3 := inv_mulVec_dot_le_of_eigenvalues_ge hSY hmS heigY (BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x))
      have hM_mul : M *ᵥ x = SY⁻¹ *ᵥ (BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x)) := by
        dsimp only [M]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hM_mul]
      calc (SY⁻¹ *ᵥ (BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x))) ⬝ᵥ (SY⁻¹ *ᵥ (BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x)))
          ≤ mS⁻¹ ^ 2 * ((BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x)) ⬝ᵥ (BY⁻¹ *ᵥ (SX⁻¹ *ᵥ x))) := h3
        _ ≤ mS⁻¹ ^ 2 * ((2 : ℝ)⁻¹ ^ 2 * ((SX⁻¹ *ᵥ x) ⬝ᵥ (SX⁻¹ *ᵥ x))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ mS⁻¹ ^ 2 * ((2 : ℝ)⁻¹ ^ 2 * (mS⁻¹ ^ 2 * (x ⬝ᵥ x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        _ = (2⁻¹ * mS⁻¹ ^ 2) ^ 2 * (x ⬝ᵥ x) := by ring
    have htr_le := abs_trace_mul_realToeplitzSymbol_le (by positivity : 0 ≤ 2⁻¹ * mS⁻¹ ^ 2)
      hM_bound (hYint.sub hXint)
    rw [← htr_eq] at htr_le
    have hlog := Matrix.log_det_le_add_trace_mul_sub hBY hBX
    dsimp only [Pi.sub_apply] at htr_le
    have htr_le' : (BY⁻¹ * (BX - BY)).trace ≤
        (n : ℝ) * ((2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |Y ω - X ω|) :=
      (le_abs_self _).trans htr_le
    linarith [hlog, htr_le']
  have h12 := hstep hS₁ hS₂ hB₁_pd hB₂_pd
    (fun i ↦ (eigenvalues_realToeplitzSymbol_mem_Icc hfS₁ hbndS₁ i).1)
    (fun i ↦ (eigenvalues_realToeplitzSymbol_mem_Icc hfS₂ hbndS₂ i).1)
    (fun i ↦ (hB₂_eig i).1) hfS₁ hfS₂ (by dsimp only [B]; abel)
  have h21 := hstep hS₂ hS₁ hB₂_pd hB₁_pd
    (fun i ↦ (eigenvalues_realToeplitzSymbol_mem_Icc hfS₂ hbndS₂ i).1)
    (fun i ↦ (eigenvalues_realToeplitzSymbol_mem_Icc hfS₁ hbndS₁ i).1)
    (fun i ↦ (hB₁_eig i).1) hfS₂ hfS₁ (by dsimp only [B]; abel)
  have habs_sym :
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₂ ω - fS₁ ω| =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm (fS₂ ω) (fS₁ ω)
  rw [habs_sym] at h12
  have hdiff_abs : |Real.log (B fS₁).det - Real.log (B fS₂).det| ≤
      (n : ℝ) * ((2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |Real.log (B fS₁).det - Real.log (B fS₂).det|
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|)) :=
        mul_le_mul_of_nonneg_left hdiff_abs (inv_nonneg.mpr hn_pos.le)
    _ = (2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
          ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| := by
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- `L¹`-Lipschitz stability of `n⁻¹ ln tFactor (T_n(f_S)) (T_n(f_K))` in both `f_S` and `f_K`.
When `f_S₁ = f_S₂`, the first term vanishes and only the `(4π)⁻¹ ∫ |f_K₁ - f_K₂|` term remains. -/
theorem abs_log_tFactor_realToeplitzSymbol_sub_le (n : ℕ) {fS₁ fS₂ fK₁ fK₂ : ℝ → ℝ}
    {mS MS mK MK : ℝ} (hmS : 0 < mS) (hmSK : mS ≤ MS) (hmK : 0 ≤ mK)
    (hfS₁ : IntegrableOn fS₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS₁ ω ∈ Set.Icc mS MS)
    (hfS₂ : IntegrableOn fS₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS₂ ω ∈ Set.Icc mS MS)
    (hfK₁ : IntegrableOn fK₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK₁ ω ∈ Set.Icc mK MK)
    (hfK₂ : IntegrableOn fK₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK₂ ω ∈ Set.Icc mK MK) :
    |(n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS₁)
          (Matrix.realToeplitzSymbol n fK₁)) -
        (n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS₂)
          (Matrix.realToeplitzSymbol n fK₂))| ≤
      (2 * Real.pi)⁻¹ * (mS⁻¹ + 2⁻¹ * mS⁻¹ ^ 2 + 2 * (1 + mS)⁻¹) *
          (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) +
        (4 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|) := by
  let S₁ := Matrix.realToeplitzSymbol n fS₁
  let S₂ := Matrix.realToeplitzSymbol n fS₂
  let K₁ := Matrix.realToeplitzSymbol n fK₁
  let K₂ := Matrix.realToeplitzSymbol n fK₂
  have hS₁ := posDef_realToeplitzSymbol_of_bounds hmS hfS₁ hbndS₁ (n := n)
  have hS₂ := posDef_realToeplitzSymbol_of_bounds hmS hfS₂ hbndS₂ (n := n)
  have h1S₁ := posDef_one_add_of_posSemidef hS₁.posSemidef
  have h1S₂ := posDef_one_add_of_posSemidef hS₂.posSemidef
  let B : (ℝ → ℝ) → (ℝ → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun fS fK ↦ (Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK
  have hB_pd (fS fK : ℝ → ℝ) (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
      (hbS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS)
      (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
      (hbK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK ω ∈ Set.Icc mK MK) :
      (B fS fK).PosDef :=
    (isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS hbS).posDef_iff_eigenvalues_pos.mpr
      fun i ↦ by
        linarith [(eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc hmS hmSK hmK hfS hbS
          hfK hbK i).1]
  have hB₁₁ := hB_pd fS₁ fK₁ hfS₁ hbndS₁ hfK₁ hbndK₁
  have hB₂₂ := hB_pd fS₂ fK₂ hfS₂ hbndS₂ hfK₂ hbndK₂
  have hlog_eq (fS fK : ℝ → ℝ) (hS : (Matrix.realToeplitzSymbol n fS).PosDef)
      (h1S : (1 + Matrix.realToeplitzSymbol n fS).PosDef) (hB : (B fS fK).PosDef) :
      (n : ℝ)⁻¹ * Real.log (tFactor (Matrix.realToeplitzSymbol n fS)
          (Matrix.realToeplitzSymbol n fK)) =
        (n : ℝ)⁻¹ * Real.log (Matrix.realToeplitzSymbol n fS).det +
        (n : ℝ)⁻¹ * Real.log (B fS fK).det -
        2 * ((n : ℝ)⁻¹ * Real.log (1 + Matrix.realToeplitzSymbol n fS).det) := by
    rw [tFactor_eq_mul_det_inv_add_two_add hS]
    change (n : ℝ)⁻¹ * Real.log ((Matrix.realToeplitzSymbol n fS).det * (B fS fK).det /
        (1 + Matrix.realToeplitzSymbol n fS).det ^ 2) = _
    rw [Real.log_div (mul_ne_zero hS.det_pos.ne' hB.det_pos.ne') (pow_ne_zero 2 h1S.det_pos.ne'),
      Real.log_mul hS.det_pos.ne' hB.det_pos.ne', Real.log_pow]
    push_cast; ring
  have hS_term := abs_log_det_realToeplitzSymbol_sub_le n hmS hfS₁ hbndS₁ hfS₂ hbndS₂
  have hf1S_int₁ : IntegrableOn (fun ω ↦ 1 + fS₁ ω) (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hfS₁
  have hf1S_int₂ : IntegrableOn (fun ω ↦ 1 + fS₂ ω) (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hfS₂
  have hbnd1S₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 1 + fS₁ ω ∈ Set.Icc (1 + mS) (1 + MS) :=
    fun ω hω ↦ ⟨by linarith [(hbndS₁ ω hω).1], by linarith [(hbndS₁ ω hω).2]⟩
  have hbnd1S₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 1 + fS₂ ω ∈ Set.Icc (1 + mS) (1 + MS) :=
    fun ω hω ↦ ⟨by linarith [(hbndS₂ ω hω).1], by linarith [(hbndS₂ ω hω).2]⟩
  have h1S_term := abs_log_det_realToeplitzSymbol_sub_le n (by linarith : 0 < 1 + mS)
    hf1S_int₁ hbnd1S₁ hf1S_int₂ hbnd1S₂
  rw [← realToeplitzSymbol_one_add n hfS₁, ← realToeplitzSymbol_one_add n hfS₂] at h1S_term
  have h1S_int_eq :
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |(1 + fS₁ ω) - (1 + fS₂ ω)| =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ by ring_nf
  rw [h1S_int_eq] at h1S_term
  have hBK_term := abs_log_det_B_sub_fK_le n hmS hmSK hmK hfS₁ hbndS₁ hfK₁ hbndK₁ hfK₂ hbndK₂
  have hBS_term := abs_log_det_B_sub_fS_le n hmS hmSK hmK hfS₁ hbndS₁ hfS₂ hbndS₂ hfK₂ hbndK₂
  dsimp only at hBK_term hBS_term
  have hB_tot : |(n : ℝ)⁻¹ * Real.log (B fS₁ fK₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂ fK₂).det| ≤
      (2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) * (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) +
        (4 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|) := by
    have htri := abs_sub_le ((n : ℝ)⁻¹ * Real.log (B fS₁ fK₁).det)
      ((n : ℝ)⁻¹ * Real.log (B fS₁ fK₂).det) ((n : ℝ)⁻¹ * Real.log (B fS₂ fK₂).det)
    have hBK' :
        |(n : ℝ)⁻¹ * Real.log (B fS₁ fK₁).det - (n : ℝ)⁻¹ * Real.log (B fS₁ fK₂).det| ≤
          (4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω| := hBK_term
    have hBS' :
        |(n : ℝ)⁻¹ * Real.log (B fS₁ fK₂).det - (n : ℝ)⁻¹ * Real.log (B fS₂ fK₂).det| ≤
          (2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
            ∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω| := hBS_term
    linarith [htri, hBK', hBS']
  rw [hlog_eq fS₁ fK₁ hS₁ h1S₁ hB₁₁, hlog_eq fS₂ fK₂ hS₂ h1S₂ hB₂₂]
  have hdiff_split :
      ((n : ℝ)⁻¹ * Real.log S₁.det + (n : ℝ)⁻¹ * Real.log (B fS₁ fK₁).det -
          2 * ((n : ℝ)⁻¹ * Real.log (1 + S₁).det)) -
        ((n : ℝ)⁻¹ * Real.log S₂.det + (n : ℝ)⁻¹ * Real.log (B fS₂ fK₂).det -
          2 * ((n : ℝ)⁻¹ * Real.log (1 + S₂).det)) =
      ((n : ℝ)⁻¹ * Real.log S₁.det - (n : ℝ)⁻¹ * Real.log S₂.det) +
        ((n : ℝ)⁻¹ * Real.log (B fS₁ fK₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂ fK₂).det) +
        -(2 * ((n : ℝ)⁻¹ * Real.log (1 + S₁).det - (n : ℝ)⁻¹ * Real.log (1 + S₂).det)) := by
    ring
  rw [hdiff_split]
  have htri1 : |((n : ℝ)⁻¹ * Real.log S₁.det - (n : ℝ)⁻¹ * Real.log S₂.det) +
        ((n : ℝ)⁻¹ * Real.log (B fS₁ fK₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂ fK₂).det) +
        -(2 * ((n : ℝ)⁻¹ * Real.log (1 + S₁).det - (n : ℝ)⁻¹ * Real.log (1 + S₂).det))| ≤
      |(n : ℝ)⁻¹ * Real.log S₁.det - (n : ℝ)⁻¹ * Real.log S₂.det| +
        |(n : ℝ)⁻¹ * Real.log (B fS₁ fK₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂ fK₂).det| +
        2 * |(n : ℝ)⁻¹ * Real.log (1 + S₁).det - (n : ℝ)⁻¹ * Real.log (1 + S₂).det| := by
    have h1 := abs_add_le
      (((n : ℝ)⁻¹ * Real.log S₁.det - (n : ℝ)⁻¹ * Real.log S₂.det) +
        ((n : ℝ)⁻¹ * Real.log (B fS₁ fK₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂ fK₂).det))
      (-(2 * ((n : ℝ)⁻¹ * Real.log (1 + S₁).det - (n : ℝ)⁻¹ * Real.log (1 + S₂).det)))
    have h2 := abs_add_le ((n : ℝ)⁻¹ * Real.log S₁.det - (n : ℝ)⁻¹ * Real.log S₂.det)
      ((n : ℝ)⁻¹ * Real.log (B fS₁ fK₁).det - (n : ℝ)⁻¹ * Real.log (B fS₂ fK₂).det)
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hcomb_eq :
      (2 * Real.pi * mS)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) +
        ((2 * Real.pi)⁻¹ * (2⁻¹ * mS⁻¹ ^ 2) *
            (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) +
          (4 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|)) +
        2 * ((2 * Real.pi * (1 + mS))⁻¹ *
          (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|)) =
      (2 * Real.pi)⁻¹ * (mS⁻¹ + 2⁻¹ * mS⁻¹ ^ 2 + 2 * (1 + mS)⁻¹) *
          (∫ ω in Set.Icc (-Real.pi) Real.pi, |fS₁ ω - fS₂ ω|) +
        (4 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω|) := by
    have ha : (2 * Real.pi * mS)⁻¹ = (2 * Real.pi)⁻¹ * mS⁻¹ := by rw [mul_inv_rev, mul_comm]
    have hb : (2 * Real.pi * (1 + mS))⁻¹ = (2 * Real.pi)⁻¹ * (1 + mS)⁻¹ := by
      rw [mul_inv_rev, mul_comm]
    rw [ha, hb]; ring
  linarith [htri1, hS_term, hB_tot, h1S_term, hcomb_eq]

/-- `L¹`-Lipschitz bound for normalized `2 * klDivOne (1 + T_n(f))` with constant `π⁻¹`. -/
theorem abs_two_mul_klDivOne_realToeplitzSymbol_sub_le (n : ℕ) {f₁ f₂ : ℝ → ℝ} {M : ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₁ ω ∈ Set.Icc 0 M)
    (hf₂ : IntegrableOn f₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbnd₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, f₂ ω ∈ Set.Icc 0 M) :
    |(n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n f₁)) -
        (n : ℝ)⁻¹ * (2 * klDivOne (1 + Matrix.realToeplitzSymbol n f₂))| ≤
      Real.pi⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hf1_int₁ : IntegrableOn (fun ω ↦ 1 + f₁ ω) (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hf₁
  have hf1_int₂ : IntegrableOn (fun ω ↦ 1 + f₂ ω) (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).add hf₂
  have hbnd1₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 1 + f₁ ω ∈ Set.Icc 1 (1 + M) :=
    fun ω hω ↦ ⟨by linarith [(hbnd₁ ω hω).1], by linarith [(hbnd₁ ω hω).2]⟩
  have hbnd1₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 1 + f₂ ω ∈ Set.Icc 1 (1 + M) :=
    fun ω hω ↦ ⟨by linarith [(hbnd₂ ω hω).1], by linarith [(hbnd₂ ω hω).2]⟩
  let A₁ := 1 + Matrix.realToeplitzSymbol n f₁
  let A₂ := 1 + Matrix.realToeplitzSymbol n f₂
  have hA₁_eq : A₁ = Matrix.realToeplitzSymbol n (fun ω ↦ 1 + f₁ ω) :=
    realToeplitzSymbol_one_add n hf₁
  have hA₂_eq : A₂ = Matrix.realToeplitzSymbol n (fun ω ↦ 1 + f₂ ω) :=
    realToeplitzSymbol_one_add n hf₂
  have hA₁_pd := posDef_realToeplitzSymbol_of_bounds one_pos hf1_int₁ hbnd1₁ (n := n)
  have hA₂_pd := posDef_realToeplitzSymbol_of_bounds one_pos hf1_int₂ hbnd1₂ (n := n)
  have hA₁ : A₁.PosDef := hA₁_eq ▸ hA₁_pd
  have hA₂ : A₂.PosDef := hA₂_eq ▸ hA₂_pd
  have hlog_le := abs_log_det_realToeplitzSymbol_sub_le n one_pos hf1_int₁ hbnd1₁ hf1_int₂ hbnd1₂
  rw [← hA₁_eq, ← hA₂_eq, mul_one,
    show ∫ ω in Set.Icc (-Real.pi) Real.pi, |(1 + f₁ ω) - (1 + f₂ ω)| =
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| from
      setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ by ring_nf] at hlog_le
  have hinv_sub : A₁⁻¹ - A₂⁻¹ = A₁⁻¹ * (A₂ - A₁) * A₂⁻¹ := by
    have h1 : A₁⁻¹ * A₁ = 1 := Matrix.nonsing_inv_mul A₁ (isUnit_iff_ne_zero.mpr hA₁.det_pos.ne')
    have h2 : A₂ * A₂⁻¹ = 1 := Matrix.mul_nonsing_inv A₂ (isUnit_iff_ne_zero.mpr hA₂.det_pos.ne')
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_one, h1, Matrix.one_mul]
  have hA_sub : A₂ - A₁ = Matrix.realToeplitzSymbol n (f₂ - f₁) := by
    change (1 + Matrix.realToeplitzSymbol n f₂) - (1 + Matrix.realToeplitzSymbol n f₁) = _
    rw [add_sub_add_left_eq_sub, Matrix.realToeplitzSymbol_sub n
      (intervalIntegrable_of_integrableOn_Icc hf₂) (intervalIntegrable_of_integrableOn_Icc hf₁)]
  have htr_eq : A₁⁻¹.trace - A₂⁻¹.trace =
      ((A₂⁻¹ * A₁⁻¹) * Matrix.realToeplitzSymbol n (f₂ - f₁)).trace := by
    rw [← Matrix.trace_sub, hinv_sub, hA_sub]
    calc (A₁⁻¹ * Matrix.realToeplitzSymbol n (f₂ - f₁) * A₂⁻¹).trace
        = (A₂⁻¹ * (A₁⁻¹ * Matrix.realToeplitzSymbol n (f₂ - f₁))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((A₂⁻¹ * A₁⁻¹) * Matrix.realToeplitzSymbol n (f₂ - f₁)).trace := by
          simp only [Matrix.mul_assoc]
  have heig₁ : ∀ i, 1 ≤ hA₁_pd.1.eigenvalues i := fun i ↦
    (eigenvalues_realToeplitzSymbol_mem_Icc hf1_int₁ hbnd1₁ i (n := n)).1
  have heig₂ : ∀ i, 1 ≤ hA₂_pd.1.eigenvalues i := fun i ↦
    (eigenvalues_realToeplitzSymbol_mem_Icc hf1_int₂ hbnd1₂ i (n := n)).1
  have hM_bound (x : Fin n → ℝ) :
      ((A₂⁻¹ * A₁⁻¹) *ᵥ x) ⬝ᵥ ((A₂⁻¹ * A₁⁻¹) *ᵥ x) ≤ 1 ^ 2 * (x ⬝ᵥ x) := by
    have h1 := inv_mulVec_dot_le_of_eigenvalues_ge hA₁_pd one_pos heig₁ x
    rw [← hA₁_eq] at h1
    have h2 := inv_mulVec_dot_le_of_eigenvalues_ge hA₂_pd one_pos heig₂ (A₁⁻¹ *ᵥ x)
    rw [← hA₂_eq] at h2
    rw [← Matrix.mulVec_mulVec]
    have h3 : ((1 : ℝ)⁻¹ ^ 2) * ((A₁⁻¹ *ᵥ x) ⬝ᵥ (A₁⁻¹ *ᵥ x)) ≤
        ((1 : ℝ)⁻¹ ^ 2) * ((1 : ℝ)⁻¹ ^ 2 * (x ⬝ᵥ x)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    simpa only [inv_one, one_pow, one_mul] using h2.trans h3
  have htr_le := abs_trace_mul_realToeplitzSymbol_le zero_le_one hM_bound (hf₂.sub hf₁)
  have habs_sym :
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |(f₂ - f₁) ω| =
        ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| :=
    setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ abs_sub_comm (f₂ ω) (f₁ ω)
  rw [← htr_eq, habs_sym, mul_one] at htr_le
  have htr_scaled : |(n : ℝ)⁻¹ * (A₁⁻¹.trace - A₂⁻¹.trace)| ≤
      (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    calc (n : ℝ)⁻¹ * |A₁⁻¹.trace - A₂⁻¹.trace|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((2 * Real.pi)⁻¹ *
            ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|)) :=
          mul_le_mul_of_nonneg_left htr_le (inv_nonneg.mpr hn_pos.le)
      _ = (2 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
          rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hkl_eq (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
      2 * klDivOne A = Real.log A.det + A⁻¹.trace - (n : ℝ) := by
    rw [klDivOne_eq_closed_form hA]; ring
  rw [hkl_eq A₁ hA₁, hkl_eq A₂ hA₂]
  have hdiff_kl :
      (n : ℝ)⁻¹ * (Real.log A₁.det + A₁⁻¹.trace - (n : ℝ)) -
        (n : ℝ)⁻¹ * (Real.log A₂.det + A₂⁻¹.trace - (n : ℝ)) =
      ((n : ℝ)⁻¹ * Real.log A₁.det - (n : ℝ)⁻¹ * Real.log A₂.det) +
        ((n : ℝ)⁻¹ * (A₁⁻¹.trace - A₂⁻¹.trace)) := by ring
  rw [hdiff_kl]
  have htri := abs_add_le ((n : ℝ)⁻¹ * Real.log A₁.det - (n : ℝ)⁻¹ * Real.log A₂.det)
    ((n : ℝ)⁻¹ * (A₁⁻¹.trace - A₂⁻¹.trace))
  have hpi_sum : (2 * Real.pi)⁻¹ + (2 * Real.pi)⁻¹ = Real.pi⁻¹ := by field_simp; ring
  calc |(n : ℝ)⁻¹ * Real.log A₁.det - (n : ℝ)⁻¹ * Real.log A₂.det +
          (n : ℝ)⁻¹ * (A₁⁻¹.trace - A₂⁻¹.trace)|
      ≤ |(n : ℝ)⁻¹ * Real.log A₁.det - (n : ℝ)⁻¹ * Real.log A₂.det| +
          |(n : ℝ)⁻¹ * (A₁⁻¹.trace - A₂⁻¹.trace)| := htri
    _ ≤ (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) +
          (2 * Real.pi)⁻¹ * (∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) :=
        add_le_add hlog_le htr_scaled
    _ = ((2 * Real.pi)⁻¹ + (2 * Real.pi)⁻¹) *
          (∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω|) := by rw [add_mul]
    _ = Real.pi⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by rw [hpi_sum]

/-- `L¹`-Lipschitz bound on `(2π)⁻¹ stationaryFFactor fS fK` with respect to `fK`. -/
theorem abs_stationaryFFactor_sub_le {fS fK₁ fK₂ : ℝ → ℝ} {mS MS mK MK : ℝ}
    (hmS : 0 < mS) (hmK : 0 ≤ mK)
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS)
    (hfK₁ : IntegrableOn fK₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK₁ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK₁ ω ∈ Set.Icc mK MK)
    (hfK₂ : IntegrableOn fK₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK₂ : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK₂ ω ∈ Set.Icc mK MK) :
    |(2 * Real.pi)⁻¹ * stationaryFFactor fS fK₁ -
        (2 * Real.pi)⁻¹ * stationaryFFactor fS fK₂| ≤
      (4 * Real.pi)⁻¹ * ∫ ω in Set.Icc (-Real.pi) Real.pi, |fK₁ ω - fK₂ ω| := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hMS_pos : 0 < MS := hmS.trans_le ((hbndS 0 h0_mem).1.trans (hbndS 0 h0_mem).2)
  have hMK_nn : 0 ≤ MK := hmK.trans ((hbndK₁ 0 h0_mem).1.trans (hbndK₁ 0 h0_mem).2)
  have hint_pt (fK : ℝ → ℝ) (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
      (hbndK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK ω ∈ Set.Icc mK MK) :
      IntegrableOn (fun ω ↦ Real.log (1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2))
        (Set.Icc (-Real.pi) Real.pi) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
    have hlow_val (ω : ℝ) (hω : ω ∈ Set.Icc (-Real.pi) Real.pi) :
        2 * mS / (1 + MS) ^ 2 ≤ 1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2 := by
      have hS0 : 0 < fS ω := hmS.trans_le (hbndS ω hω).1
      have hK0 : 0 ≤ fK ω := hmK.trans (hbndK ω hω).1
      have hid : 1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2 =
          (1 + 2 * fS ω + fS ω * fK ω) / (1 + fS ω) ^ 2 := by
        field_simp [(by linarith : 1 + fS ω ≠ 0)]; ring
      rw [hid]
      have hnum : 2 * mS ≤ 1 + 2 * fS ω + fS ω * fK ω := by
        nlinarith [(hbndS ω hω).1]
      have hden : (1 + fS ω) ^ 2 ≤ (1 + MS) ^ 2 := by
        nlinarith [(hbndS ω hω).2]
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
        (div_le_div_of_nonneg_right hnum (by positivity))
    have hupp_val (ω : ℝ) (hω : ω ∈ Set.Icc (-Real.pi) Real.pi) :
        1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2 ≤ 1 + MS * MK / (1 + mS) ^ 2 := by
      have hS0 : 0 < fS ω := hmS.trans_le (hbndS ω hω).1
      have hK0 : 0 ≤ fK ω := hmK.trans (hbndK ω hω).1
      have hnum : fS ω * (fK ω - fS ω) ≤ MS * MK := by
        nlinarith [(hbndS ω hω).2, (hbndK ω hω).2]
      have hden : (1 + mS) ^ 2 ≤ (1 + fS ω) ^ 2 := by nlinarith [(hbndS ω hω).1]
      have hdiv : fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2 ≤ MS * MK / (1 + mS) ^ 2 := by
        by_cases hneg : fK ω - fS ω ≤ 0
        · have h1 : fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2 ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos hS0.le hneg) (sq_nonneg _)
          exact h1.trans (div_nonneg (mul_nonneg hMS_pos.le hMK_nn) (sq_nonneg _))
        · push Not at hneg
          have hpos_num : 0 ≤ fS ω * (fK ω - fS ω) := mul_nonneg hS0.le hneg.le
          exact (div_le_div_of_nonneg_left hpos_num (by positivity) hden).trans
            (div_le_div_of_nonneg_right hnum (by positivity))
      linarith
    have harg_meas : AEStronglyMeasurable
        (fun ω ↦ 1 + fS ω * (fK ω - fS ω) / (1 + fS ω) ^ 2)
        (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      AEMeasurable.aestronglyMeasurable
        (aemeasurable_const.add ((hfS.aemeasurable.mul (hfK.aemeasurable.sub
          hfS.aemeasurable)).div ((aemeasurable_const.add hfS.aemeasurable).pow_const 2)))
    refine integrableOn_log_Icc_of_bounds (a := 2 * mS / (1 + MS) ^ 2)
      (b := 1 + MS * MK / (1 + mS) ^ 2) (by positivity) ?_ fun ω hω ↦
        ⟨hlow_val ω hω, hupp_val ω hω⟩
    let a0 : ℝ := 2 * mS / (1 + MS) ^ 2
    let b0 : ℝ := 1 + MS * MK / (1 + mS) ^ 2
    refine Integrable.of_bound harg_meas (max (|a0|) (|b0|)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hlow_val ω hω
    have h2 := hupp_val ω hω
    have hp1 : 0 ≤ a0 := by dsimp only [a0]; positivity
    exact ⟨by linarith [abs_of_nonneg hp1, le_max_left (|a0|) (|b0|)],
      by linarith [le_abs_self b0, le_max_right (|a0|) (|b0|)]⟩
  have hint₁ := hint_pt fK₁ hfK₁ hbndK₁
  have hint₂ := hint_pt fK₂ hfK₂ hbndK₂
  rw [stationaryFFactor_def, stationaryFFactor_def, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos), ← integral_sub hint₁ hint₂]
  have hpt : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.log (1 + fS ω * (fK₁ ω - fS ω) / (1 + fS ω) ^ 2) -
        Real.log (1 + fS ω * (fK₂ ω - fS ω) / (1 + fS ω) ^ 2)| ≤ (2 : ℝ)⁻¹ * |fK₁ ω - fK₂ ω| := by
    intro ω hω
    have hS0 : 0 < fS ω := hmS.trans_le (hbndS ω hω).1
    have hK₁0 : 0 ≤ fK₁ ω := hmK.trans (hbndK₁ ω hω).1
    have hK₂0 : 0 ≤ fK₂ ω := hmK.trans (hbndK₂ ω hω).1
    have harg_pos (v : ℝ) (hv : 0 ≤ v) :
        0 < 1 + fS ω * (v - fS ω) / (1 + fS ω) ^ 2 := by
      have hid : 1 + fS ω * (v - fS ω) / (1 + fS ω) ^ 2 =
          (1 + 2 * fS ω + fS ω * v) / (1 + fS ω) ^ 2 := by
        field_simp [(by linarith : 1 + fS ω ≠ 0)]; ring
      rw [hid]; positivity
    have hdiff_step (v₁ v₂ : ℝ) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
        Real.log (1 + fS ω * (v₁ - fS ω) / (1 + fS ω) ^ 2) -
          Real.log (1 + fS ω * (v₂ - fS ω) / (1 + fS ω) ^ 2) ≤ (2 : ℝ)⁻¹ * |v₁ - v₂| := by
      let a₁ := 1 + fS ω * (v₁ - fS ω) / (1 + fS ω) ^ 2
      let a₂ := 1 + fS ω * (v₂ - fS ω) / (1 + fS ω) ^ 2
      have ha₁ : 0 < a₁ := harg_pos v₁ hv₁
      have ha₂ : 0 < a₂ := harg_pos v₂ hv₂
      have hlog : Real.log a₁ - Real.log a₂ ≤ (a₁ - a₂) / a₂ := by
        rw [← Real.log_div ha₁.ne' ha₂.ne']
        have hl := Real.log_le_sub_one_of_pos (div_pos ha₁ ha₂)
        rwa [show a₁ / a₂ - 1 = (a₁ - a₂) / a₂ from by field_simp [ha₂.ne']] at hl
      have hratio : (a₁ - a₂) / a₂ = fS ω * (v₁ - v₂) / (1 + 2 * fS ω + fS ω * v₂) := by
        have ha₂_eq : a₂ = (1 + 2 * fS ω + fS ω * v₂) / (1 + fS ω) ^ 2 := by
          dsimp only [a₂]; field_simp [(by linarith : 1 + fS ω ≠ 0)]; ring
        have hdiff_eq : a₁ - a₂ = fS ω * (v₁ - v₂) / (1 + fS ω) ^ 2 := by
          dsimp only [a₁, a₂]; ring
        rw [hdiff_eq, ha₂_eq,
          div_div_div_cancel_right₀ (pow_ne_zero 2 (by linarith : 1 + fS ω ≠ 0))]
      have hden : 2 * fS ω ≤ 1 + 2 * fS ω + fS ω * v₂ := by nlinarith
      have hbound : fS ω * (v₁ - v₂) / (1 + 2 * fS ω + fS ω * v₂) ≤ (2 : ℝ)⁻¹ * |v₁ - v₂| := by
        calc fS ω * (v₁ - v₂) / (1 + 2 * fS ω + fS ω * v₂)
            ≤ fS ω * |v₁ - v₂| / (1 + 2 * fS ω + fS ω * v₂) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_abs_self _) hS0.le) (by positivity)
          _ ≤ fS ω * |v₁ - v₂| / (2 * fS ω) :=
              div_le_div_of_nonneg_left (mul_nonneg hS0.le (abs_nonneg _)) (by positivity) hden
          _ = (2 : ℝ)⁻¹ * |v₁ - v₂| := by field_simp [hS0.ne']
      exact hlog.trans (by rw [hratio]; exact hbound)
    rw [abs_le]
    have h1 := hdiff_step (fK₁ ω) (fK₂ ω) hK₁0 hK₂0
    have h2 := hdiff_step (fK₂ ω) (fK₁ ω) hK₂0 hK₁0
    rw [abs_sub_comm (fK₂ ω) (fK₁ ω)] at h2
    exact ⟨by linarith, h1⟩
  have hmono_int :
      |∫ ω in Set.Icc (-Real.pi) Real.pi,
          (Real.log (1 + fS ω * (fK₁ ω - fS ω) / (1 + fS ω) ^ 2) -
            Real.log (1 + fS ω * (fK₂ ω - fS ω) / (1 + fS ω) ^ 2))| ≤
        ∫ ω in Set.Icc (-Real.pi) Real.pi, (2 : ℝ)⁻¹ * |fK₁ ω - fK₂ ω| := by
    have h1 : |∫ ω in Set.Icc (-Real.pi) Real.pi,
          (Real.log (1 + fS ω * (fK₁ ω - fS ω) / (1 + fS ω) ^ 2) -
            Real.log (1 + fS ω * (fK₂ ω - fS ω) / (1 + fS ω) ^ 2))| ≤
        ∫ ω in Set.Icc (-Real.pi) Real.pi,
          |Real.log (1 + fS ω * (fK₁ ω - fS ω) / (1 + fS ω) ^ 2) -
            Real.log (1 + fS ω * (fK₂ ω - fS ω) / (1 + fS ω) ^ 2)| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun ω ↦ Real.log (1 + fS ω * (fK₁ ω - fS ω) / (1 + fS ω) ^ 2) -
          Real.log (1 + fS ω * (fK₂ ω - fS ω) / (1 + fS ω) ^ 2))
    have h2 := setIntegral_mono_on (hint₁.sub hint₂).abs
      ((hfK₁.sub hfK₂).abs.const_mul (2 : ℝ)⁻¹) measurableSet_Icc hpt
    exact h1.trans h2
  rw [integral_const_mul] at hmono_int
  have hstep := mul_le_mul_of_nonneg_left hmono_int (inv_pos.mpr Real.two_pi_pos).le
  exact hstep.trans_eq (by ring)

private lemma klScalarDiv_one_add_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |klScalarDiv (1 + x) - klScalarDiv (1 + y)| ≤ (1 / 4 : ℝ) * |x - y| := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) + (1 + t)⁻¹ - 1
  let ψ : ℝ → ℝ := fun t ↦ t / 4 - φ t
  have hderiv (t : ℝ) (ht : -1 < t) : HasDerivAt φ (t / (1 + t) ^ 2) t := by
    have h1t : 1 + t ≠ 0 := by linarith
    have hlog := ((hasDerivAt_id' t).const_add 1).log h1t
    have hinv := ((hasDerivAt_id' t).const_add 1).inv h1t
    have hcomb := (hlog.add hinv).sub_const 1
    convert hcomb using 1
    field_simp [h1t]; ring
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := fun t ht ↦
    (hderiv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
  have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Ici 0)) := fun t ht ↦ by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    exact (hderiv t (by linarith)).differentiableAt.differentiableWithinAt
  have hφ_nonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv φ t := fun t ht ↦ by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    rw [(hderiv t (by linarith)).deriv]
    exact div_nonneg ht0 (sq_nonneg _)
  have hφ_mono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hφ_cont hφ_diff hφ_nonneg
  have hψ_deriv (t : ℝ) (ht : -1 < t) : HasDerivAt ψ ((1 - t) ^ 2 / (4 * (1 + t) ^ 2)) t := by
    have hlin := (hasDerivAt_id' t).div_const (4 : ℝ)
    convert hlin.sub (hderiv t ht) using 1
    field_simp [(by linarith : 1 + t ≠ 0)]; ring
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) := fun t ht ↦
    (hψ_deriv t (by linarith [Set.mem_Ici.mp ht])).continuousAt.continuousWithinAt
  have hψ_diff : DifferentiableOn ℝ ψ (interior (Set.Ici 0)) := fun t ht ↦ by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    exact (hψ_deriv t (by linarith)).differentiableAt.differentiableWithinAt
  have hψ_nonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv ψ t := fun t ht ↦ by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
    rw [(hψ_deriv t (by linarith)).deriv]
    positivity
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hψ_cont hψ_diff hψ_nonneg
  have horder {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
      |φ b - φ a| ≤ (1 / 4 : ℝ) * |b - a| := by
    have h1 : φ a ≤ φ b := hφ_mono ha hb hab
    have h2 : ψ a ≤ ψ b := hψ_mono ha hb hab
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hab)]
    dsimp only [ψ] at h2
    linarith
  rw [klScalarDiv_def, klScalarDiv_def]
  change |φ x - φ y| ≤ (1 / 4 : ℝ) * |x - y|
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm (φ x) (φ y), abs_sub_comm x y]
    exact horder hx hy hxy
  · exact horder hy hx hyx

/-- `L¹`-Lipschitz bound on `∫_{-π}^π klScalarDiv (f ω + 1) dω` with constant `1 / 4`
(and `(8π)⁻¹` after multiplying by `(2π)⁻¹`). -/
theorem abs_integral_klScalarDiv_sub_le {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (hf₁_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f₁ ω)
    (hf₁_kl : IntegrableOn (fun ω ↦ klScalarDiv (f₁ ω + 1)) (Set.Icc (-Real.pi) Real.pi) volume)
    (hf₂ : IntegrableOn f₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (hf₂_nn : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f₂ ω)
    (hf₂_kl : IntegrableOn (fun ω ↦ klScalarDiv (f₂ ω + 1)) (Set.Icc (-Real.pi) Real.pi) volume) :
    |(∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f₁ ω + 1)) -
        (∫ ω in Set.Icc (-Real.pi) Real.pi, klScalarDiv (f₂ ω + 1))| ≤
      (1 / 4 : ℝ) * ∫ ω in Set.Icc (-Real.pi) Real.pi, |f₁ ω - f₂ ω| := by
  rw [← integral_sub hf₁_kl hf₂_kl]
  have h1 : |∫ ω in Set.Icc (-Real.pi) Real.pi,
        (klScalarDiv (f₁ ω + 1) - klScalarDiv (f₂ ω + 1))| ≤
      ∫ ω in Set.Icc (-Real.pi) Real.pi, |klScalarDiv (f₁ ω + 1) - klScalarDiv (f₂ ω + 1)| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun ω ↦ klScalarDiv (f₁ ω + 1) - klScalarDiv (f₂ ω + 1))
  have h2 := setIntegral_mono_on (hf₁_kl.sub hf₂_kl).abs
    ((hf₁.sub hf₂).abs.const_mul (1 / 4 : ℝ)) measurableSet_Icc fun ω hω ↦ by
      change |klScalarDiv (f₁ ω + 1) - klScalarDiv (f₂ ω + 1)| ≤ (1 / 4 : ℝ) * |f₁ ω - f₂ ω|
      rw [add_comm (f₁ ω) 1, add_comm (f₂ ω) 1]
      exact klScalarDiv_one_add_lipschitz (hf₁_nn ω hω) (hf₂_nn ω hω)
  rw [integral_const_mul] at h2
  exact h1.trans h2

end Papers.arxiv_2104_06355

end
