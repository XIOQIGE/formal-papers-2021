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

public import Papers.arxiv_2103_03204.BlockLaplacianContraction
import Papers.arxiv_2103_03204.BlockLaplacianLimit
import Papers.arxiv_2103_03204.ResolventConcentration
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Empirical Spectral Convergence of the Sparse Block Laplacian (`arXiv:2103.03204v1`)

This module completes the proof of `Theorem \ref{t:2}` (`\eqref{fAfL}`, `main.tex` lines 364–375
and 631–717): in the unified regime `d_r → ∞` and `r * p_r / d_r → c ≥ 0`, the empirical
spectral distributions of the sparse block Laplacian matrices `ℒ_{rd}` converge weakly in
probability to `scaledMarchenkoPasturMeasure 2 c` (whose Stieltjes transform solves
`2 z f² + (z + 2 - c) f + 1 = 0` and whose bulk density is
`(4π λ)⁻¹ √(((c⁺ - λ)(λ - c⁻))₊)` with `c± = (√2 ± √c)²`).

## Main declarations

* `Papers.«arxiv-2103.03204».tendstoWeaklyInProb_blockLaplacianMatrix`:
  weak convergence in probability of the empirical spectral measures of `blockLaplacianMatrix`
  to `scaledMarchenkoPasturMeasure 2 c` (`Theorem \ref{t:2}`).

## Source correspondence

* `main.tex` (`arXiv:2103.03204v1`):
  `\label{t:2}`, `\eqref{fAfL}`, `\label{s:t2}`, `\eqref{QXY}`, `\label{l:var2}`.

## Formalization notes

* See `Papers/arxiv-2103.03204/ErrataWitnesses.lean`
  (`blockLaplacian_subcritical_zero_atom_counterexample`) for the origin atom `(1 - c / 2)₊ δ₀`
  present when `0 ≤ c < 2`.
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_03204

/-! ### Main spectral limit theorem for the sparse block Laplacian (`Theorem \ref{t:2}`) -/

section BlockLaplacianTheorem

private lemma tendsto_quadratic_resolventTransform_blockLaplacianMatrix
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {R D : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hD : Tendsto D atTop atTop)
    (hD_pos : ∀ r, 1 ≤ D r)
    {p : ℕ → ℝ} (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∀ r, p r ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hc_lim : Tendsto (fun r ↦ (R r : ℝ) * p r / (D r : ℝ)) atTop (𝓝 c))
    {ξ : ∀ r, UpperPair (R r) → Ω r → ℝ}
    (hξ_meas : ∀ r q, AEMeasurable (ξ r q) (P r))
    (hiξ : ∀ r, iIndepFun (ξ r) (P r))
    (hξ_bern : ∀ r (q : UpperPair (R r)),
      P r (ξ r q ⁻¹' {1}) = ENNReal.ofReal (p r) ∧ ∀ᵐ ω ∂(P r), ξ r q ω ∈ ({0, 1} : Set ℝ))
    (hξ01 : ∀ r (q : UpperPair (R r)), ∀ᵐ ω ∂(P r), ξ r q ω = 0 ∨ ξ r q ω = 1)
    {v : ∀ r, UpperPair (R r) → Ω r → Fin (D r) → ℝ}
    (hv_conc : HasQuadraticFormConcentration P D
      (fun r ↦ Fintype.card (UpperPair (R r)))
      (fun r i ↦ v r ((Fintype.equivFin (UpperPair (R r))).symm i)))
    (hv_meas : ∀ r (q : UpperPair (R r)), AEMeasurable (v r q) (P r))
    (hiv : ∀ r, iIndepFun (v r) (P r))
    (hξv : ∀ r, IndepFun (fun ω q ↦ ξ r q ω) (fun ω q ↦ v r q ω) (P r))
    (hv_iso : ∀ r (q : UpperPair (R r)),
      secondMomentMatrix (P r) (v r q) = (D r : ℝ)⁻¹ • 1)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hv_bdd' : ∀ r (q : UpperPair (R r)), ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₁)
    [∀ r, Nonempty (Fin (R r) × Fin (D r))]
    {w : ℂ} (hw : max 8 (max (4 * C₁ + 1) (2 * c + 128 * C₁ * (c + 1) + 6)) < w.im)
    {f_r : ℕ → ℂ}
    (hf_r_def : ∀ r, f_r r = ∫ ω, resolventTransform
      ((blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
        (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ) w ∂(P r))
    (hf_r_bdd : ∀ r, ‖f_r r‖ ≤ w.im⁻¹) :
    Tendsto (fun r ↦ (2 : ℂ) * w * f_r r ^ 2 + (w + 2 - (c : ℂ)) * f_r r + 1)
      atTop (𝓝 0) := by
  ·   let η₀ : ℝ := max 8 (max (4 * C₁ + 1) (2 * c + 128 * C₁ * (c + 1) + 6))
      have hw_ge8 : 8 ≤ w.im := (le_max_left 8 _).trans hw.le
      have hw_pos : 0 < w.im := by linarith
      have hw_ne : w.im ≠ 0 := hw_pos.ne'
      have hw_im_inv_le : w.im⁻¹ ≤ 8⁻¹ := inv_anti₀ (by norm_num) hw_ge8
      have h4C1_lt : 4 * C₁ + 1 < w.im :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hw
      have h2c_lt : 2 * c + 128 * C₁ * (c + 1) + 4 < w.im := by
        have h1 : 2 * c + 128 * C₁ * (c + 1) + 6 ≤ η₀ :=
          (le_max_right _ _).trans (le_max_right _ _)
        linarith
      have hC1_w : 2 * C₁ * w.im⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hw_pos]; linarith
      -- Uniform quadratic-form variance `ε_quad r → 0` for `blockDiffVec` against `G_er q`
      let ε_quad (r : ℕ) : ℝ :=
        ⨆ q : UpperPair (R r),
          ∫ ω, ‖vecOfReal (blockDiffVec q.1.1 q.1.2 (v r q ω)) ⬝ᵥ
              (((weightedRankOneSumErase (fun b ↦ ξ r b ω)
                  (fun b ↦ blockDiffVec b.1.1 b.1.2 (v r b ω)) q).map Complex.ofReal -
                w • 1)⁻¹ *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v r q ω))) -
            ∫ ω', vecOfReal (blockDiffVec q.1.1 q.1.2 (v r q ω')) ⬝ᵥ
              (((weightedRankOneSumErase (fun b ↦ ξ r b ω')
                  (fun b ↦ blockDiffVec b.1.1 b.1.2 (v r b ω')) q).map Complex.ofReal -
                w • 1)⁻¹ *ᵥ vecOfReal (blockDiffVec q.1.1 q.1.2 (v r q ω'))) ∂(P r)‖ ^ 2 ∂(P r)
      have hε_quad_nn (r : ℕ) : 0 ≤ ε_quad r := by
        by_cases hne : Nonempty (UpperPair (R r))
        · obtain ⟨q₀⟩ := hne
          exact le_ciSup_of_le (Finite.bddAbove_range _) q₀
            (integral_nonneg fun _ ↦ sq_nonneg _)
        · have : IsEmpty (UpperPair (R r)) := not_nonempty_iff.mp hne
          simp [ε_quad]
      have hε_quad_tend : Tendsto ε_quad atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        have hε1 : 0 < ε / (128 * w.im⁻¹ ^ 2 + 1) := by positivity
        have hconc_ev := hv_conc.eventually_variance_le hε1
        have hvar2 := tendsto_integral_norm_trace_blockDiffCov_mul_inv_blockLaplacianMatrix
          hD (fun r q ↦ hξ_meas r q) hiξ hξ01 (fun r q ↦ hv_meas r q) hiv hξv hv_bdd' hw_ne
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hconc_ev
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hvar2 (ε / 8) (by positivity)
        obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (tendsto_atTop.mp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD)
          (Real.sqrt (2048 * C₁ ^ 2 / (w.im ^ 4 * ε)) + 1))
        refine ⟨max N₁ (max N₂ N₃), fun r hr ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_quad_nn r)]
        by_cases hne : Nonempty (UpperPair (R r))
        · refine (ciSup_le fun q ↦ ?_).trans_lt (by linarith : 3 * ε / 4 < ε)
          let Yq : Ω r → Fin (R r) × Fin (D r) → ℝ := fun ω ↦ blockDiffVec q.1.1 q.1.2 (v r q ω)
          let Geq : Ω r → Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ := fun ω ↦
            ((weightedRankOneSumErase (fun b ↦ ξ r b ω)
              (fun b ↦ blockDiffVec b.1.1 b.1.2 (v r b ω)) q).map Complex.ofReal - w • 1)⁻¹
          let Gfull : Ω r → Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ := fun ω ↦
            ((blockLaplacianMatrix (fun b ↦ ξ r b ω) (fun b ↦ v r b ω)).map Complex.ofReal -
              w • 1)⁻¹
          let Qq : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ :=
            (blockDiffCov (D r) q.1.1 q.1.2).map Complex.ofReal
          have hiY : iIndepFun (fun p : UpperPair (R r) ↦ fun ω ↦
              blockDiffVec p.1.1 p.1.2 (v r p ω)) (P r) :=
            (hiv r).comp (fun p u ↦ blockDiffVec p.1.1 p.1.2 u) fun p ↦
              measurable_pi_iff.2 fun x ↦ by
                simp only [blockDiffVec_apply]
                exact measurable_const.mul (measurable_pi_apply x.2)
          have hξY : IndepFun (fun ω (p : UpperPair (R r)) ↦ ξ r p ω)
              (fun ω (p : UpperPair (R r)) ↦ blockDiffVec p.1.1 p.1.2 (v r p ω)) (P r) := by
            have hmap : Measurable (fun u : UpperPair (R r) → Fin (D r) → ℝ ↦
                fun p : UpperPair (R r) ↦ blockDiffVec p.1.1 p.1.2 (u p)) :=
              measurable_pi_iff.2 fun p ↦ measurable_pi_iff.2 fun x ↦ by
                simp only [blockDiffVec_apply]
                exact measurable_const.mul
                  ((measurable_pi_apply x.2).comp (measurable_pi_apply p))
            exact (hξv r).comp measurable_id hmap
          have hGeq_meas : AEMeasurable Geq (P r) := by
            have hbase := aemeasurable_mul_inv_weightedRankOneSumErase
              (fun p ↦ hξ_meas r p)
              (fun p ↦ by
                have hm : Measurable (fun u : Fin (D r) → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
                  measurable_pi_iff.2 fun x ↦ by
                    simp only [blockDiffVec_apply]
                    exact measurable_const.mul (measurable_pi_apply x.2)
                exact hm.comp_aemeasurable (hv_meas r p)) 1 w q
            simp only [Matrix.one_mul] at hbase
            exact hbase
          have hGeq_bdd : ∀ᵐ ω ∂(P r), ‖Geq ω‖ ≤ w.im⁻¹ := .of_forall fun ω ↦ by
            have h1 := (isHermitian_weightedRankOneSumErase (fun b ↦ ξ r b ω)
              (fun b ↦ blockDiffVec b.1.1 b.1.2 (v r b ω)) q).map_ofReal
              |>.l2_opNorm_inv_sub_smul_one_le hw_ne
            simpa [Geq, abs_of_pos hw_pos, div_eq_mul_inv] using h1
          have hYq4 : MemLp (fun ω ↦ WithLp.toLp 2 (Yq ω)) 4 (P r) := by
            have hm : Measurable (fun u : Fin (D r) → ℝ ↦
                WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 u)) :=
              (WithLp.measurable_toLp 2 (Fin (R r) × Fin (D r) → ℝ)).comp
                (measurable_pi_iff.2 fun x ↦ by
                  simp only [blockDiffVec_apply]
                  exact measurable_const.mul (measurable_pi_apply x.2))
            exact MemLp.of_bound (hm.comp_aemeasurable (hv_meas r q)).aestronglyMeasurable
              (Real.sqrt (2 * C₁))
              ((hv_bdd' r q).mono fun ω hω ↦ by
                refine Real.le_sqrt_of_sq_le ?_
                dsimp only [Yq]; rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith)
          have hind_Geq : IndepFun Geq (fun ω ↦ (Yq ω, Yq ω)) (P r) := by
            have hbase := indepFun_mul_inv_weightedRankOneSumErase
              (fun p ↦ hξ_meas r p) (hiξ r)
              (fun p ↦ by
                have hm : Measurable (fun u : Fin (D r) → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
                  measurable_pi_iff.2 fun x ↦ by
                    simp only [blockDiffVec_apply]
                    exact measurable_const.mul (measurable_pi_apply x.2)
                exact hm.comp_aemeasurable (hv_meas r p)) hiY hξY 1 w q
            simp only [Matrix.one_mul] at hbase
            exact hbase.comp measurable_id (measurable_snd.prodMk measurable_snd)
          have hvar_Yq (M : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℝ)
              (hM1 : ‖M‖ = 1) :
              variance (fun ω ↦ Yq ω ⬝ᵥ (M *ᵥ Yq ω)) (P r) ≤
                16 * (ε / (128 * w.im⁻¹ ^ 2 + 1)) := by
            have hrew : (fun ω ↦ Yq ω ⬝ᵥ (M *ᵥ Yq ω)) =
                fun ω ↦ v r q ω ⬝ᵥ (blockDiffReduce q.1.1 q.1.2 M *ᵥ v r q ω) :=
              funext fun ω ↦ dotProduct_mulVec_blockDiffVec q.1.1 q.1.2 M (v r q ω)
            rw [hrew]
            let e := Fintype.equivFin (UpperPair (R r))
            have h1 := hN₁ r (le_trans (le_max_left _ _) hr) (e q) (blockDiffReduce q.1.1 q.1.2 M)
            dsimp only [e] at h1
            rw [Equiv.symm_apply_apply] at h1
            refine h1.trans ?_
            have hn_le : ‖blockDiffReduce q.1.1 q.1.2 M‖ ^ 2 ≤ 16 := by
              have h4 : ‖blockDiffReduce q.1.1 q.1.2 M‖ ≤ 4 := by
                simpa [hM1] using l2_opNorm_blockDiffReduce_le q.1.1 q.1.2 M
              nlinarith [norm_nonneg (blockDiffReduce q.1.1 q.1.2 M)]
            calc
              (ε / (128 * w.im⁻¹ ^ 2 + 1)) * ‖blockDiffReduce q.1.1 q.1.2 M‖ ^ 2
                  ≤ (ε / (128 * w.im⁻¹ ^ 2 + 1)) * 16 := by gcongr
              _ = 16 * (ε / (128 * w.im⁻¹ ^ 2 + 1)) := by ring
          have hcond := indepFun_integral_norm_dotProduct_mulVec_sub_mean_sq_le
            hGeq_meas hGeq_bdd hYq4 hYq4 hind_Geq (by positivity) hvar_Yq
          have hcross : crossMomentMatrix (P r) Yq Yq = blockDiffCov (D r) q.1.1 q.1.2 := by
            rw [← secondMomentMatrix_eq_crossMomentMatrix]
            exact secondMomentMatrix_blockDiffVec q.1.1 q.1.2 (hv_iso r q)
          rw [hcross] at hcond
          have htr_diff :
              ∫ ω, ‖(Geq ω * Qq).trace - ∫ ω', (Geq ω' * Qq).trace ∂(P r)‖ ^ 2 ∂(P r) ≤
                2 * (ε / 8) + 2 * (2 * (8 * C₁ / ((D r : ℝ) * w.im ^ 2))) ^ 2 := by
            have hae_pert : ∀ᵐ ω ∂(P r),
                ‖(Qq * (Gfull ω - Geq ω)).trace‖ ≤ 8 * C₁ / ((D r : ℝ) * w.im ^ 2) := by
              filter_upwards [hv_bdd' r q, hξ01 r q] with ω hω hξq
              have hpert : ‖(Qq * (Gfull ω - Geq ω)).trace‖ ≤
                  |ξ r q ω| * ‖Qq‖ * ‖WithLp.toLp 2 (Yq ω)‖ ^ 2 / w.im ^ 2 := by
                have hGf_eq : Gfull ω =
                    (((weightedRankOneSumErase (fun b ↦ ξ r b ω)
                        (fun b ↦ blockDiffVec b.1.1 b.1.2 (v r b ω)) q) +
                      ξ r q ω • vecMulVec (Yq ω) (Yq ω)).map Complex.ofReal - w • 1)⁻¹ := by
                  dsimp only [Gfull, Yq]
                  rw [blockLaplacianMatrix_eq_weightedRankOneSum,
                    weightedRankOneSum_eq_erase_add]
                rw [hGf_eq]
                have h0 := IsHermitian.norm_trace_mul_inv_map_ofReal_add_smul_vecMulVec_sub_le
                  (isHermitian_weightedRankOneSumErase (fun b ↦ ξ r b ω)
                    (fun b ↦ blockDiffVec b.1.1 b.1.2 (v r b ω)) q)
                  Qq (ξ r q ω) (Yq ω) hw_ne
                exact h0
              have hξ_le1 : |ξ r q ω| ≤ 1 := by
                rcases hξq with h0 | h1
                · simp [h0]
                · simp [h1]
              have hQ_le : ‖Qq‖ ≤ 4 * (D r : ℝ)⁻¹ :=
                l2_opNorm_map_ofReal_blockDiffCov_le q.1.1 q.1.2
              have hY_le : ‖WithLp.toLp 2 (Yq ω)‖ ^ 2 ≤ 2 * C₁ := by
                dsimp only [Yq]; rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith
              calc
                ‖(Qq * (Gfull ω - Geq ω)).trace‖
                    ≤ |ξ r q ω| * ‖Qq‖ * ‖WithLp.toLp 2 (Yq ω)‖ ^ 2 / w.im ^ 2 := hpert
                _ ≤ 1 * (4 * (D r : ℝ)⁻¹) * (2 * C₁) / w.im ^ 2 := by gcongr
                _ = 8 * C₁ / ((D r : ℝ) * w.im ^ 2) := by ring
            have hGf_lp : MemLp (fun ω ↦ (Qq * Gfull ω).trace) 2 (P r) := by
              have hrew : (fun ω ↦ (Qq * Gfull ω).trace) = fun ω ↦
                  (Qq * ((weightedRankOneSum (fun b ↦ ξ r b ω)
                    (fun b ↦ blockDiffVec b.1.1 b.1.2 (v r b ω))).map Complex.ofReal -
                    w • 1)⁻¹).trace :=
                funext fun ω ↦ by
                  dsimp only [Gfull]; rw [blockLaplacianMatrix_eq_weightedRankOneSum]
              rw [hrew]
              exact memLp_trace_mul_inv_weightedRankOneSum (fun p ↦ hξ_meas r p)
                (fun p ↦ by
                  have hm : Measurable (fun u : Fin (D r) → ℝ ↦ blockDiffVec p.1.1 p.1.2 u) :=
                    measurable_pi_iff.2 fun x ↦ by
                      simp only [blockDiffVec_apply]
                      exact measurable_const.mul (measurable_pi_apply x.2)
                  exact hm.comp_aemeasurable (hv_meas r p)) Qq hw_ne
            have hGe_lp : MemLp (fun ω ↦ (Qq * Geq ω).trace) 2 (P r) := by
              have hrew : (fun ω ↦ (Qq * Geq ω).trace) = fun ω ↦
                  (Qq * ((weightedRankOneSumErase (fun b ↦ ξ r b ω)
                    (fun b ↦ blockDiffVec b.1.1 b.1.2 (v r b ω)) q).map Complex.ofReal -
                    w • 1)⁻¹).trace := rfl
              rw [hrew]
              exact MemLp.of_bound
                ((Finset.measurable_sum _ fun _ _ ↦ Matrix.measurable_apply).comp_aemeasurable
                  (aemeasurable_mul_inv_weightedRankOneSumErase (fun p ↦ hξ_meas r p)
                    (fun p ↦ by
                      have hm : Measurable (fun u : Fin (D r) → ℝ ↦
                          blockDiffVec p.1.1 p.1.2 u) :=
                        measurable_pi_iff.2 fun x ↦ by
                          simp only [blockDiffVec_apply]
                          exact measurable_const.mul (measurable_pi_apply x.2)
                      exact hm.comp_aemeasurable (hv_meas r p)) Qq w q)).aestronglyMeasurable
                ((Fintype.card (Fin (R r) × Fin (D r)) : ℝ) * (‖Qq‖ * w.im⁻¹))
                (.of_forall fun ω ↦ by
                  refine (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans
                    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
                  have h1 := norm_mul_inv_weightedRankOneSumErase_le
                    (fun b ↦ ξ r b ω) (fun b ↦ blockDiffVec b.1.1 b.1.2 (v r b ω)) Qq q hw_ne
                  rwa [abs_of_pos hw_pos, div_eq_mul_inv] at h1)
            have hmean_diff :
                ‖∫ ω', (Qq * Geq ω').trace ∂(P r) - ∫ ω', (Qq * Gfull ω').trace ∂(P r)‖ ≤
                  8 * C₁ / ((D r : ℝ) * w.im ^ 2) := by
              rw [← integral_sub (hGe_lp.integrable one_le_two) (hGf_lp.integrable one_le_two)]
              refine (norm_integral_le_integral_norm _).trans
                ((integral_mono_ae ((hGe_lp.sub hGf_lp).norm.integrable one_le_two)
                  (integrable_const (8 * C₁ / ((D r : ℝ) * w.im ^ 2)))
                  (hae_pert.mono fun ω hω ↦ ?_)).trans_eq (by simp))
              simp only [Pi.sub_apply]
              rw [← Matrix.trace_sub, ← Matrix.mul_sub,
                show Geq ω - Gfull ω = -(Gfull ω - Geq ω) by abel,
                Matrix.mul_neg, Matrix.trace_neg, norm_neg]
              exact hω
            have hpt_sq :
                (fun ω ↦ ‖(Geq ω * Qq).trace - ∫ ω', (Geq ω' * Qq).trace ∂(P r)‖ ^ 2) ≤ᵐ[P r]
                  fun ω ↦ 2 * ‖(Qq * Gfull ω).trace - ∫ ω', (Qq * Gfull ω').trace ∂(P r)‖ ^ 2 +
                    2 * (2 * (8 * C₁ / ((D r : ℝ) * w.im ^ 2))) ^ 2 := by
              filter_upwards [hae_pert] with ω hω
              rw [Matrix.trace_mul_comm (Geq ω) Qq]
              have hcomm_int :
                  (∫ ω', (Geq ω' * Qq).trace ∂(P r)) = ∫ ω', (Qq * Geq ω').trace ∂(P r) :=
                integral_congr_ae (.of_forall fun ω' ↦ Matrix.trace_mul_comm _ _)
              rw [hcomm_int]
              have hsplit :
                  (Qq * Geq ω).trace - ∫ ω', (Qq * Geq ω').trace ∂(P r) =
                    ((Qq * Gfull ω).trace - ∫ ω', (Qq * Gfull ω').trace ∂(P r)) +
                      ((Qq * (Geq ω - Gfull ω)).trace -
                        (∫ ω', (Qq * Geq ω').trace ∂(P r) -
                          ∫ ω', (Qq * Gfull ω').trace ∂(P r))) := by
                rw [Matrix.mul_sub, Matrix.trace_sub]; ring
              have hrem_norm :
                  ‖(Qq * (Geq ω - Gfull ω)).trace -
                      (∫ ω', (Qq * Geq ω').trace ∂(P r) -
                        ∫ ω', (Qq * Gfull ω').trace ∂(P r))‖ ≤
                    2 * (8 * C₁ / ((D r : ℝ) * w.im ^ 2)) := by
                refine (norm_sub_le _ _).trans ?_
                have h1 : ‖(Qq * (Geq ω - Gfull ω)).trace‖ ≤ 8 * C₁ / ((D r : ℝ) * w.im ^ 2) := by
                  rw [show Geq ω - Gfull ω = -(Gfull ω - Geq ω) by abel, Matrix.mul_neg,
                    Matrix.trace_neg, norm_neg]
                  exact hω
                linarith
              have hrem_sq :
                  ‖(Qq * (Geq ω - Gfull ω)).trace -
                      (∫ ω', (Qq * Geq ω').trace ∂(P r) -
                        ∫ ω', (Qq * Gfull ω').trace ∂(P r))‖ ^ 2 ≤
                    (2 * (8 * C₁ / ((D r : ℝ) * w.im ^ 2))) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hrem_norm 2
              rw [hsplit]
              have htri := norm_add_le
                ((Qq * Gfull ω).trace - ∫ ω', (Qq * Gfull ω').trace ∂(P r))
                ((Qq * (Geq ω - Gfull ω)).trace -
                  (∫ ω', (Qq * Geq ω').trace ∂(P r) - ∫ ω', (Qq * Gfull ω').trace ∂(P r)))
              have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
              nlinarith [sq_nonneg
                (‖(Qq * Gfull ω).trace - ∫ ω', (Qq * Gfull ω').trace ∂(P r)‖ -
                  ‖(Qq * (Geq ω - Gfull ω)).trace -
                    (∫ ω', (Qq * Geq ω').trace ∂(P r) - ∫ ω', (Qq * Gfull ω').trace ∂(P r))‖)]
            have hint_Gf :
                ∫ ω, ‖(Qq * Gfull ω).trace - ∫ ω', (Qq * Gfull ω').trace ∂(P r)‖ ^ 2 ∂(P r) ≤
                  ε / 8 := by
              have hsup := hN₂ r (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hr))
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (iSup_nonneg fun _ ↦ iSup_nonneg fun _ ↦
                integral_nonneg fun _ ↦ sq_nonneg _)] at hsup
              have hle1 :
                  ∫ ω, ‖(Qq * Gfull ω).trace - ∫ ω', (Qq * Gfull ω').trace ∂(P r)‖ ^ 2 ∂(P r) ≤
                    ⨆ (k : Fin (R r)) (ℓ : Fin (R r)),
                      ∫ ω, ‖((blockDiffCov (D r) k ℓ).map Complex.ofReal * Gfull ω).trace -
                        ∫ ω', ((blockDiffCov (D r) k ℓ).map Complex.ofReal * Gfull ω').trace
                          ∂(P r)‖ ^ 2 ∂(P r) := by
                dsimp only [Qq]
                exact le_ciSup_of_le (Finite.bddAbove_range _) q.1.1
                  (le_ciSup (f := fun ℓ : Fin (R r) ↦
                    ∫ ω, ‖((blockDiffCov (D r) q.1.1 ℓ).map Complex.ofReal * Gfull ω).trace -
                      ∫ ω', ((blockDiffCov (D r) q.1.1 ℓ).map Complex.ofReal * Gfull ω').trace
                        ∂(P r)‖ ^ 2 ∂(P r)) (Finite.bddAbove_range _) q.1.2)
              exact hle1.trans hsup.le
            have hint1 : Integrable
                (fun ω ↦ ‖(Qq * Gfull ω).trace - ∫ ω', (Qq * Gfull ω').trace ∂(P r)‖ ^ 2)
                (P r) := by
              have hlp := hGf_lp.sub (memLp_const (∫ ω', (Qq * Gfull ω').trace ∂(P r)))
              exact (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
            have hint2 : Integrable
                (fun ω ↦ ‖(Geq ω * Qq).trace - ∫ ω', (Geq ω' * Qq).trace ∂(P r)‖ ^ 2)
                (P r) := by
              have hGe_lp' : MemLp (fun ω ↦ (Geq ω * Qq).trace) 2 (P r) :=
                hGe_lp.ae_eq (.of_forall fun ω ↦ Matrix.trace_mul_comm _ _)
              have hlp := hGe_lp'.sub (memLp_const (∫ ω', (Geq ω' * Qq).trace ∂(P r)))
              exact (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
            refine (integral_mono_ae hint2
              ((hint1.const_mul 2).add (integrable_const _)) hpt_sq).trans ?_
            simp only [Pi.add_apply]
            rw [integral_add (hint1.const_mul 2) (integrable_const _),
              integral_const_mul, integral_const]
            simp only [probReal_univ, one_smul]
            gcongr
          have hD_big : Real.sqrt (2048 * C₁ ^ 2 / (w.im ^ 4 * ε)) + 1 ≤ (D r : ℝ) :=
            hN₃ r (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr))
          have hrem_small :
              2 * (2 * (8 * C₁ / ((D r : ℝ) * w.im ^ 2))) ^ 2 ≤ ε / 4 := by
            have hD_pos' : (0 : ℝ) < D r := Nat.cast_pos.mpr (hD_pos r)
            have hsq_ge : 2048 * C₁ ^ 2 / (w.im ^ 4 * ε) ≤ (D r : ℝ) ^ 2 := by
              have h1 : Real.sqrt (2048 * C₁ ^ 2 / (w.im ^ 4 * ε)) ≤ (D r : ℝ) := by linarith
              calc
                2048 * C₁ ^ 2 / (w.im ^ 4 * ε)
                    = Real.sqrt (2048 * C₁ ^ 2 / (w.im ^ 4 * ε)) ^ 2 :=
                  (Real.sq_sqrt (by positivity)).symm
                _ ≤ (D r : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
            have hrew :
                2 * (2 * (8 * C₁ / ((D r : ℝ) * w.im ^ 2))) ^ 2 =
                  512 * C₁ ^ 2 / ((D r : ℝ) ^ 2 * w.im ^ 4) := by ring
            rw [hrew, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hmul := mul_le_mul_of_nonneg_right hsq_ge (by positivity : 0 ≤ w.im ^ 4 * ε)
            rw [div_mul_cancel₀ _ (by positivity)] at hmul
            linarith
          have hfirst_small :
              2 * (16 * (ε / (128 * w.im⁻¹ ^ 2 + 1))) * (w.im⁻¹) ^ 2 ≤ ε / 4 := by
            rw [div_eq_mul_inv]
            have hden_pos : 0 < 128 * w.im⁻¹ ^ 2 + 1 := by positivity
            have h32 : 32 * w.im⁻¹ ^ 2 ≤ (1 / 4 : ℝ) * (128 * w.im⁻¹ ^ 2 + 1) := by linarith
            calc
              2 * (16 * (ε * (128 * w.im⁻¹ ^ 2 + 1)⁻¹)) * (w.im⁻¹) ^ 2
                  = ε * (128 * w.im⁻¹ ^ 2 + 1)⁻¹ * (32 * w.im⁻¹ ^ 2) := by ring
              _ ≤ ε * (128 * w.im⁻¹ ^ 2 + 1)⁻¹ * ((1 / 4 : ℝ) * (128 * w.im⁻¹ ^ 2 + 1)) := by
                    gcongr
              _ = ε / 4 := by field_simp [hden_pos.ne']
          linarith
        · have : IsEmpty (UpperPair (R r)) := not_nonempty_iff.mp hne
          simpa [ε_quad] using hε
      -- Fixed-point contraction on `Δ r := ⨆ q, ‖f_{r, q} - 2 * f_r r‖` (`Section \ref{s:t2}`)
      let f_rq (r : ℕ) (q : UpperPair (R r)) : ℂ :=
        ∫ ω, ((blockDiffCov (D r) q.1.1 q.1.2).map Complex.ofReal *
          ((blockLaplacianMatrix (fun b ↦ ξ r b ω) (fun b ↦ v r b ω)).map Complex.ofReal -
            w • 1)⁻¹).trace ∂(P r)
      let Δ (r : ℕ) : ℝ := ⨆ q : UpperPair (R r), ‖f_rq r q - 2 * f_r r‖
      have hΔ_nn (r : ℕ) : 0 ≤ Δ r := by
        by_cases hne : Nonempty (UpperPair (R r))
        · obtain ⟨q₀⟩ := hne
          exact le_ciSup_of_le (Finite.bddAbove_range _) q₀ (norm_nonneg _)
        · have : IsEmpty (UpperPair (R r)) := not_nonempty_iff.mp hne
          simp [Δ]
      have hden_bar_lb (r : ℕ) : (3 / 4 : ℝ) ≤ ‖1 + (2 : ℂ) * f_r r‖ := by
        have h2f : ‖(2 : ℂ) * f_r r‖ ≤ 1 / 4 := by
          rw [norm_mul, Complex.norm_ofNat]
          calc
            2 * ‖f_r r‖ ≤ 2 * w.im⁻¹ := by gcongr; exact hf_r_bdd r
            _ ≤ 2 * 8⁻¹ := by gcongr
            _ = 1 / 4 := by norm_num
        have htri := norm_add_le (1 + (2 : ℂ) * f_r r) (-(2 : ℂ) * f_r r)
        simp only [add_neg_cancel_right, norm_one, neg_mul, norm_neg] at htri
        linarith
      -- Combine `K₁ = (R * D)⁻¹ • 1` and `K₂ q₀ = Q^{q₀}` to contract `Δ r → 0`
      let δ₁ (r : ℕ) : ℝ :=
        |((R r - 1 : ℝ) * p r / (D r : ℝ)) - c| * (w.im⁻¹ * (4 / 3)) +
          (c + 1) * (4 / 3) *
            (Real.sqrt (R r) * w.im⁻¹ / ((R r : ℝ) - 1) +
              4 * C₁ / ((D r : ℝ) * w.im ^ 2) +
              (2 * C₁ / w.im) * (Real.sqrt (ε_quad r) + 8 * C₁ / ((D r : ℝ) * w.im ^ 2)))
      let δ₂ (r : ℕ) : ℝ :=
        |((R r - 1 : ℝ) * p r / (D r : ℝ)) - c| * (2 * w.im⁻¹ * (4 / 3)) +
          (c + 1) * (4 / 3) *
            (4 * Real.sqrt (R r) * w.im⁻¹ / ((R r : ℝ) - 1) +
              128 * C₁ / ((D r : ℝ) * w.im ^ 2) +
              (32 * C₁ / w.im) * (Real.sqrt (ε_quad r) + 8 * C₁ / ((D r : ℝ) * w.im ^ 2)))
      have hK1_eq :
          ∀ᶠ r in atTop,
            ‖w * f_r r + 1 - (c : ℂ) * f_r r / (1 + (2 : ℂ) * f_r r)‖ ≤
              δ₁ r + ((c + 1) * (8 * C₁ / (3 * w.im))) * Δ r := by
        filter_upwards [hR.eventually (eventually_ge_atTop 2),
          hc_lim.eventually (eventually_lt_nhds (by linarith : c < c + 1))] with r hr2 hrp
        have hf_r_eq :
            f_r r = ∫ ω,
              ((blockLaplacianMatrix (fun b ↦ ξ r b ω) (fun b ↦ v r b ω)).map Complex.ofReal -
                w • 1)⁻¹.trace / ((R r * D r : ℕ) : ℂ) ∂(P r) := by
          rw [hf_r_def r]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [resolventTransform_spectralMeasure_real
                (isHermitian_blockLaplacianMatrix _ _) hw_ne,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, div_eq_inv_mul]
        exact norm_blockLaplacian_resolvent_diag_err_le hr2 (hD_pos r) (hp0 r) hrp.le
          (fun q ↦ hξ_meas r q) (hiξ r) (hξ_bern r)
          (fun q ↦ hv_meas r q) (hiv r) (hξv r) (hv_iso r) hC₁_nn (hv_bdd' r)
          hw_pos (hden_bar_lb r) (hf_r_bdd r) hf_r_eq (hε_quad_nn r) (hΔ_nn r)
          (fun q ↦ by
            exact le_ciSup (f := fun b : UpperPair (R r) ↦ ∫ ω,
              ‖vecOfReal (blockDiffVec b.1.1 b.1.2 (v r b ω)) ⬝ᵥ
                  (((weightedRankOneSumErase (fun c' ↦ ξ r c' ω)
                      (fun c' ↦ blockDiffVec c'.1.1 c'.1.2 (v r c' ω)) b).map Complex.ofReal -
                    w • 1)⁻¹ *ᵥ vecOfReal (blockDiffVec b.1.1 b.1.2 (v r b ω))) -
                ∫ ω', vecOfReal (blockDiffVec b.1.1 b.1.2 (v r b ω')) ⬝ᵥ
                  (((weightedRankOneSumErase (fun c' ↦ ξ r c' ω')
                      (fun c' ↦ blockDiffVec c'.1.1 c'.1.2 (v r c' ω')) b).map Complex.ofReal -
                    w • 1)⁻¹ *ᵥ vecOfReal (blockDiffVec b.1.1 b.1.2 (v r b ω'))) ∂(P r)‖ ^ 2
                ∂(P r)) (Finite.bddAbove_range _) q)
          (fun q ↦ by
            change ‖f_rq r q - 2 * f_r r‖ ≤ Δ r
            exact le_ciSup (f := fun b : UpperPair (R r) ↦ ‖f_rq r b - 2 * f_r r‖)
              (Finite.bddAbove_range _) q)
      have hK2_eq :
          ∀ᶠ r in atTop, ∀ q₀ : UpperPair (R r),
            ‖w * f_rq r q₀ + 2 - (c : ℂ) * f_rq r q₀ / (1 + (2 : ℂ) * f_r r)‖ ≤
              δ₂ r + ((c + 1) * (128 * C₁ / (3 * w.im))) * Δ r := by
        filter_upwards [hR.eventually (eventually_ge_atTop 2),
          hc_lim.eventually (eventually_lt_nhds (by linarith : c < c + 1))] with r hr2 hrp q₀
        exact norm_blockLaplacian_resolvent_pair_err_le hr2 (hD_pos r) (hp0 r) hrp.le
          (fun q ↦ hξ_meas r q) (hiξ r) (hξ_bern r)
          (fun q ↦ hv_meas r q) (hiv r) (hξv r) (hv_iso r) hC₁_nn (hv_bdd' r)
          hw_pos (hden_bar_lb r) (hε_quad_nn r) (hΔ_nn r)
          (fun q ↦ by
            exact le_ciSup (f := fun b : UpperPair (R r) ↦ ∫ ω,
              ‖vecOfReal (blockDiffVec b.1.1 b.1.2 (v r b ω)) ⬝ᵥ
                  (((weightedRankOneSumErase (fun c' ↦ ξ r c' ω)
                      (fun c' ↦ blockDiffVec c'.1.1 c'.1.2 (v r c' ω)) b).map Complex.ofReal -
                    w • 1)⁻¹ *ᵥ vecOfReal (blockDiffVec b.1.1 b.1.2 (v r b ω))) -
                ∫ ω', vecOfReal (blockDiffVec b.1.1 b.1.2 (v r b ω')) ⬝ᵥ
                  (((weightedRankOneSumErase (fun c' ↦ ξ r c' ω')
                      (fun c' ↦ blockDiffVec c'.1.1 c'.1.2 (v r c' ω')) b).map Complex.ofReal -
                    w • 1)⁻¹ *ᵥ vecOfReal (blockDiffVec b.1.1 b.1.2 (v r b ω'))) ∂(P r)‖ ^ 2
                ∂(P r)) (Finite.bddAbove_range _) q)
          (fun q ↦ by
            change ‖f_rq r q - 2 * f_r r‖ ≤ Δ r
            exact le_ciSup (f := fun b : UpperPair (R r) ↦ ‖f_rq r b - 2 * f_r r‖)
              (Finite.bddAbove_range _) q) q₀
      -- Conclude `Δ r → 0` and then `2 w f_r² + (w + 2 - c) f_r + 1 → 0`
      have hΔ_le_δ :
          ∀ᶠ r in atTop, 3 * Δ r ≤ δ₂ r + 2 * δ₁ r := by
        filter_upwards [hK1_eq, hK2_eq, hR.eventually (eventually_ge_atTop 2)] with r h1 h2 hr2
        have hcoef_lb : (4 : ℝ) ≤ ‖w - (c : ℂ) / (1 + (2 : ℂ) * f_r r)‖ := by
          have hc_div : ‖(c : ℂ) / (1 + (2 : ℂ) * f_r r)‖ ≤ 2 * c := by
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc, div_eq_mul_inv]
            have hdbar_inv : ‖1 + (2 : ℂ) * f_r r‖⁻¹ ≤ 4 / 3 := by
              rw [inv_le_comm₀ (by linarith [hden_bar_lb r]) (by norm_num)]
              linarith [hden_bar_lb r]
            calc
              c * ‖1 + (2 : ℂ) * f_r r‖⁻¹ ≤ c * (4 / 3) :=
                mul_le_mul_of_nonneg_left hdbar_inv hc
              _ ≤ 2 * c := by linarith
          have htri := norm_add_le
            (w - (c : ℂ) / (1 + (2 : ℂ) * f_r r)) ((c : ℂ) / (1 + (2 : ℂ) * f_r r))
          simp only [sub_add_cancel] at htri
          have hw_lb : 2 * c + 4 ≤ ‖w‖ := by
            have : 2 * c + 128 * C₁ * (c + 1) + 6 ≤ η₀ :=
              (le_max_right _ _).trans (le_max_right _ _)
            have : 0 ≤ 128 * C₁ * (c + 1) := by positivity
            linarith [(le_abs_self w.im).trans (Complex.abs_im_le_norm w)]
          linarith
        have hcontr_le : ((c + 1) * (144 * C₁ / (3 * w.im))) ≤ 1 := by
          have h1 : 48 * C₁ * (c + 1) ≤ w.im := by
            have : 2 * c + 128 * C₁ * (c + 1) + 6 ≤ η₀ :=
              (le_max_right _ _).trans (le_max_right _ _)
            have : 0 ≤ 128 * C₁ * (c + 1) := by positivity
            have : 0 ≤ C₁ * (c + 1) := by positivity
            linarith
          rw [show (c + 1) * (144 * C₁ / (3 * w.im)) = (48 * C₁ * (c + 1)) / w.im by ring,
            div_le_one hw_pos]
          exact h1
        have hpt_q (q₀ : UpperPair (R r)) :
            4 * ‖f_rq r q₀ - 2 * f_r r‖ ≤
              (δ₂ r + 2 * δ₁ r) + ((c + 1) * (144 * C₁ / (3 * w.im))) * Δ r := by
          have hid :
              (w - (c : ℂ) / (1 + (2 : ℂ) * f_r r)) * (f_rq r q₀ - 2 * f_r r) =
                (w * f_rq r q₀ + 2 - (c : ℂ) * f_rq r q₀ / (1 + (2 : ℂ) * f_r r)) -
                (2 : ℂ) * (w * f_r r + 1 - (c : ℂ) * f_r r / (1 + (2 : ℂ) * f_r r)) := by
            ring
          calc
            4 * ‖f_rq r q₀ - 2 * f_r r‖
                ≤ ‖w - (c : ℂ) / (1 + (2 : ℂ) * f_r r)‖ * ‖f_rq r q₀ - 2 * f_r r‖ := by gcongr
            _ = ‖(w - (c : ℂ) / (1 + (2 : ℂ) * f_r r)) * (f_rq r q₀ - 2 * f_r r)‖ :=
                  (norm_mul _ _).symm
            _ = ‖(w * f_rq r q₀ + 2 - (c : ℂ) * f_rq r q₀ / (1 + (2 : ℂ) * f_r r)) -
                  (2 : ℂ) * (w * f_r r + 1 - (c : ℂ) * f_r r / (1 + (2 : ℂ) * f_r r))‖ :=
                  congrArg norm hid
            _ ≤ ‖w * f_rq r q₀ + 2 - (c : ℂ) * f_rq r q₀ / (1 + (2 : ℂ) * f_r r)‖ +
                  2 * ‖w * f_r r + 1 - (c : ℂ) * f_r r / (1 + (2 : ℂ) * f_r r)‖ := by
                refine (norm_sub_le _ _).trans ?_
                rw [norm_mul, Complex.norm_ofNat]
            _ ≤ (δ₂ r + ((c + 1) * (128 * C₁ / (3 * w.im))) * Δ r) +
                  2 * (δ₁ r + ((c + 1) * (8 * C₁ / (3 * w.im))) * Δ r) := by
                gcongr; exact h2 q₀
            _ = (δ₂ r + 2 * δ₁ r) + ((c + 1) * (144 * C₁ / (3 * w.im))) * Δ r := by ring
        have h4Δ : 4 * Δ r ≤ (δ₂ r + 2 * δ₁ r) + ((c + 1) * (144 * C₁ / (3 * w.im))) * Δ r := by
          by_cases hne : Nonempty (UpperPair (R r))
          · have hci : Δ r ≤
                ((δ₂ r + 2 * δ₁ r) + ((c + 1) * (144 * C₁ / (3 * w.im))) * Δ r) / 4 :=
              ciSup_le fun q₀ ↦ by linarith [hpt_q q₀]
            linarith
          · have : IsEmpty (UpperPair (R r)) := not_nonempty_iff.mp hne
            have hΔ0 : Δ r = 0 := by simp [Δ]
            rw [hΔ0, mul_zero, mul_zero, add_zero]
            have h1' := h1
            simp only [hΔ0, mul_zero, add_zero] at h1'
            have hnn1 : 0 ≤ δ₁ r := le_trans (norm_nonneg _) h1'
            have hR2 : (2 : ℝ) ≤ R r := Nat.ofNat_le_cast.mpr hr2
            have hRsub : 0 < (R r : ℝ) - 1 := by linarith
            have hD1 : (1 : ℝ) ≤ D r := Nat.one_le_cast.mpr (hD_pos r)
            have hnn2 : 0 ≤ δ₂ r := by dsimp only [δ₂]; positivity
            linarith
        have hΔ_nonneg := hΔ_nn r
        nlinarith
      have hsq_inv : Tendsto (fun r ↦ (Real.sqrt (R r))⁻¹) atTop (𝓝 0) := by
        refine tendsto_inv_atTop_zero.comp (tendsto_atTop.2 fun b ↦ ?_)
        refine (hR.eventually (eventually_ge_atTop (Nat.ceil (max b 0 ^ 2) + 1))).mono
          fun r hr ↦ ?_
        have hb0 : max b 0 ≤ Real.sqrt (R r) := by
          refine Real.le_sqrt_of_sq_le ?_
          have h1 : max b 0 ^ 2 ≤ (Nat.ceil (max b 0 ^ 2) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (max b 0 ^ 2) + 1 : ℝ) ≤ R r := by exact_mod_cast hr
          linarith
        exact (le_max_left b 0).trans hb0
      have hδ1_tend : Tendsto δ₁ atTop (𝓝 0) := by
        have hR_sub : Tendsto (fun r ↦ (R r : ℝ) - 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hR |>.atTop_add tendsto_const_nhds
        have hR_inv : Tendsto (fun r ↦ ((R r : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hR_sub
        have hD_inv : Tendsto (fun r ↦ (D r : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hD)
        have hcp_tend : Tendsto (fun r ↦ ((R r - 1 : ℝ) * p r / (D r : ℝ)) - c) atTop (𝓝 0) := by
          have hpD : Tendsto (fun r ↦ p r / (D r : ℝ)) atTop (𝓝 0) := by
            refine squeeze_zero (fun r ↦ div_nonneg (hp0 r) (Nat.cast_nonneg _))
              (fun r ↦ div_le_div_of_nonneg_right (hp1 r) (Nat.cast_nonneg _)) ?_
            simpa [one_div] using hD_inv
          have hsub :
              (fun r ↦ ((R r - 1 : ℝ) * p r / (D r : ℝ)) - c) =
                fun r ↦ (((R r : ℝ) * p r / (D r : ℝ)) - c) - p r / (D r : ℝ) := by
            ext r; ring
          rw [hsub]
          simpa using (hc_lim.sub_const c).sub hpD
        have hsqrtR_tend :
            Tendsto (fun r ↦ Real.sqrt (R r) * w.im⁻¹ / ((R r : ℝ) - 1)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using hsq_inv.const_mul (2 * w.im⁻¹))
          filter_upwards [hR.eventually (eventually_ge_atTop 2)] with r hr2
          have hR_pos' : (0 : ℝ) < R r := Nat.cast_pos.mpr (by omega)
          have hR2' : (2 : ℝ) ≤ R r := Nat.ofNat_le_cast.mpr hr2
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
          have hhalf : (R r : ℝ) / 2 ≤ (R r : ℝ) - 1 := by linarith
          calc
            Real.sqrt (R r) * w.im⁻¹ / ((R r : ℝ) - 1)
                ≤ Real.sqrt (R r) * w.im⁻¹ / ((R r : ℝ) / 2) := by gcongr
            _ = 2 * w.im⁻¹ * (Real.sqrt (R r) / (R r : ℝ)) := by ring
            _ = 2 * w.im⁻¹ * (Real.sqrt (R r))⁻¹ := by
                  congr 1
                  have hsq : (R r : ℝ) = Real.sqrt (R r) * Real.sqrt (R r) :=
                    (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
                  conv_lhs => rhs; rw [hsq]
                  rw [div_mul_cancel_left₀ (Real.sqrt_pos.mpr hR_pos').ne']
        have hD_term : Tendsto (fun r ↦ 4 * C₁ / ((D r : ℝ) * w.im ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun r ↦ 4 * C₁ * (w.im ^ 2)⁻¹ * (D r : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa using hD_inv.const_mul (4 * C₁ * (w.im ^ 2)⁻¹)
          convert h1 using 1; ext r; ring
        have hD_term2 : Tendsto (fun r ↦ 8 * C₁ / ((D r : ℝ) * w.im ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun r ↦ 8 * C₁ * (w.im ^ 2)⁻¹ * (D r : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa using hD_inv.const_mul (8 * C₁ * (w.im ^ 2)⁻¹)
          convert h1 using 1; ext r; ring
        have hsqrt_eps : Tendsto (fun r ↦ Real.sqrt (ε_quad r)) atTop (𝓝 0) := by
          have h1 := (Real.continuous_sqrt.tendsto 0).comp hε_quad_tend
          rw [Real.sqrt_zero] at h1
          exact h1
        dsimp only [δ₁]
        simpa using ((hcp_tend.abs.mul_const (w.im⁻¹ * (4 / 3))).add
          (((hsqrtR_tend.add hD_term).add
            ((hsqrt_eps.add hD_term2).const_mul (2 * C₁ / w.im))).const_mul
              ((c + 1) * (4 / 3))))
      have hδ2_tend : Tendsto δ₂ atTop (𝓝 0) := by
        have hR_sub : Tendsto (fun r ↦ (R r : ℝ) - 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hR |>.atTop_add tendsto_const_nhds
        have hD_inv : Tendsto (fun r ↦ (D r : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hD)
        have hcp_tend : Tendsto (fun r ↦ ((R r - 1 : ℝ) * p r / (D r : ℝ)) - c) atTop (𝓝 0) := by
          have hpD : Tendsto (fun r ↦ p r / (D r : ℝ)) atTop (𝓝 0) := by
            refine squeeze_zero (fun r ↦ div_nonneg (hp0 r) (Nat.cast_nonneg _))
              (fun r ↦ div_le_div_of_nonneg_right (hp1 r) (Nat.cast_nonneg _)) ?_
            simpa [one_div] using hD_inv
          have hsub :
              (fun r ↦ ((R r - 1 : ℝ) * p r / (D r : ℝ)) - c) =
                fun r ↦ (((R r : ℝ) * p r / (D r : ℝ)) - c) - p r / (D r : ℝ) := by
            ext r; ring
          rw [hsub]
          simpa using (hc_lim.sub_const c).sub hpD
        have hsqrtR_tend :
            Tendsto (fun r ↦ 4 * Real.sqrt (R r) * w.im⁻¹ / ((R r : ℝ) - 1)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using hsq_inv.const_mul (8 * w.im⁻¹))
          filter_upwards [hR.eventually (eventually_ge_atTop 2)] with r hr2
          have hR_pos' : (0 : ℝ) < R r := Nat.cast_pos.mpr (by omega)
          have hR2' : (2 : ℝ) ≤ R r := Nat.ofNat_le_cast.mpr hr2
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
          have hhalf : (R r : ℝ) / 2 ≤ (R r : ℝ) - 1 := by linarith
          calc
            4 * Real.sqrt (R r) * w.im⁻¹ / ((R r : ℝ) - 1)
                ≤ 4 * Real.sqrt (R r) * w.im⁻¹ / ((R r : ℝ) / 2) := by gcongr
            _ = 8 * w.im⁻¹ * (Real.sqrt (R r) / (R r : ℝ)) := by ring
            _ = 8 * w.im⁻¹ * (Real.sqrt (R r))⁻¹ := by
                  congr 1
                  have hsq : (R r : ℝ) = Real.sqrt (R r) * Real.sqrt (R r) :=
                    (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
                  conv_lhs => rhs; rw [hsq]
                  rw [div_mul_cancel_left₀ (Real.sqrt_pos.mpr hR_pos').ne']
        have hD_term : Tendsto (fun r ↦ 128 * C₁ / ((D r : ℝ) * w.im ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun r ↦ 128 * C₁ * (w.im ^ 2)⁻¹ * (D r : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa using hD_inv.const_mul (128 * C₁ * (w.im ^ 2)⁻¹)
          convert h1 using 1; ext r; ring
        have hD_term2 : Tendsto (fun r ↦ 8 * C₁ / ((D r : ℝ) * w.im ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun r ↦ 8 * C₁ * (w.im ^ 2)⁻¹ * (D r : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa using hD_inv.const_mul (8 * C₁ * (w.im ^ 2)⁻¹)
          convert h1 using 1; ext r; ring
        have hsqrt_eps : Tendsto (fun r ↦ Real.sqrt (ε_quad r)) atTop (𝓝 0) := by
          have h1 := (Real.continuous_sqrt.tendsto 0).comp hε_quad_tend
          rw [Real.sqrt_zero] at h1
          exact h1
        dsimp only [δ₂]
        simpa using ((hcp_tend.abs.mul_const (2 * w.im⁻¹ * (4 / 3))).add
          (((hsqrtR_tend.add hD_term).add
            ((hsqrt_eps.add hD_term2).const_mul (32 * C₁ / w.im))).const_mul
              ((c + 1) * (4 / 3))))
      have hΔ_tend : Tendsto Δ atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using (hδ2_tend.add (hδ1_tend.const_mul 2)).const_mul (3 : ℝ)⁻¹)
        filter_upwards [hΔ_le_δ] with r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (hΔ_nn r)]
        linarith
      have hfixed_tend :
          Tendsto (fun r ↦ w * f_r r + 1 - (c : ℂ) * f_r r / (1 + (2 : ℂ) * f_r r))
            atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          (by simpa using hδ1_tend.add (hΔ_tend.const_mul ((c + 1) * (8 * C₁ / (3 * w.im)))))
        filter_upwards [hK1_eq] with r hr
        exact hr
      refine squeeze_zero_norm' ?_
        (by simpa using hfixed_tend.norm.const_mul (5 / 4 : ℝ))
      filter_upwards with r
      have hden_ne : 1 + (2 : ℂ) * f_r r ≠ 0 := by
        intro h0; have := hden_bar_lb r; rw [h0, norm_zero] at this; linarith
      have hid :
          (2 : ℂ) * w * f_r r ^ 2 + (w + 2 - (c : ℂ)) * f_r r + 1 =
            (1 + (2 : ℂ) * f_r r) *
              (w * f_r r + 1 - (c : ℂ) * f_r r / (1 + (2 : ℂ) * f_r r)) := by
        field_simp [hden_ne]; ring
      rw [hid, norm_mul]
      have hden_ub : ‖1 + (2 : ℂ) * f_r r‖ ≤ 5 / 4 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_ofNat]
        have := hf_r_bdd r
        linarith
      exact mul_le_mul_of_nonneg_right hden_ub (norm_nonneg _)

private lemma tendsto_integral_resolventTransform_blockLaplacianMatrix_of_high_im
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {R D : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hD : Tendsto D atTop atTop)
    (hD_pos : ∀ r, 1 ≤ D r)
    {p : ℕ → ℝ} (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∀ r, p r ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hc_lim : Tendsto (fun r ↦ (R r : ℝ) * p r / (D r : ℝ)) atTop (𝓝 c))
    {ξ : ∀ r, UpperPair (R r) → Ω r → ℝ}
    (hξ_meas : ∀ r q, AEMeasurable (ξ r q) (P r))
    (hiξ : ∀ r, iIndepFun (ξ r) (P r))
    (hξ_bern : ∀ r (q : UpperPair (R r)),
      P r (ξ r q ⁻¹' {1}) = ENNReal.ofReal (p r) ∧ ∀ᵐ ω ∂(P r), ξ r q ω ∈ ({0, 1} : Set ℝ))
    (hξ01 : ∀ r (q : UpperPair (R r)), ∀ᵐ ω ∂(P r), ξ r q ω = 0 ∨ ξ r q ω = 1)
    {v : ∀ r, UpperPair (R r) → Ω r → Fin (D r) → ℝ}
    (hv_conc : HasQuadraticFormConcentration P D
      (fun r ↦ Fintype.card (UpperPair (R r)))
      (fun r i ↦ v r ((Fintype.equivFin (UpperPair (R r))).symm i)))
    (hv_meas : ∀ r (q : UpperPair (R r)), AEMeasurable (v r q) (P r))
    (hiv : ∀ r, iIndepFun (v r) (P r))
    (hξv : ∀ r, IndepFun (fun ω q ↦ ξ r q ω) (fun ω q ↦ v r q ω) (P r))
    (hv_iso : ∀ r (q : UpperPair (R r)),
      secondMomentMatrix (P r) (v r q) = (D r : ℝ)⁻¹ • 1)
    {C₁ : ℝ} (hC₁_nn : 0 ≤ C₁)
    (hv_bdd' : ∀ r (q : UpperPair (R r)), ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₁)
    (hY_meas : ∀ r (q : UpperPair (R r)),
      AEMeasurable (fun ω ↦ blockDiffVec q.1.1 q.1.2 (v r q ω)) (P r))
    (h_ne : ∀ r, Nonempty (Fin (R r) × Fin (D r))) :
    ∃ η₁ > 0, ∀ w : ℂ, η₁ < w.im → Tendsto
      (fun r ↦ ∫ ω, resolventTransform
        ((blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
          (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ) w ∂(P r))
      atTop (𝓝 (resolventTransform (scaledMarchenkoPasturMeasure 2 c) w)) := by
  let _ := h_ne
  let η₀ : ℝ := max 8 (max (4 * C₁ + 1) (2 * c + 128 * C₁ * (c + 1) + 6))
  refine ⟨η₀, by positivity, ?_⟩
  · intro w hw
    have hw_ge8 : 8 ≤ w.im := (le_max_left 8 _).trans hw.le
    have hw_pos : 0 < w.im := by linarith
    have hw_ne : w.im ≠ 0 := hw_pos.ne'
    have hw_norm_ge : η₀ ≤ ‖w‖ := hw.le.trans ((le_abs_self _).trans (Complex.abs_im_le_norm w))
    let f_r (r : ℕ) : ℂ :=
      ∫ ω, resolventTransform
        ((blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
          (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ) w ∂(P r)
    let f_star : ℂ := resolventTransform (scaledMarchenkoPasturMeasure 2 c) w
    have hf_star_quad :
        (2 : ℂ) * w * f_star ^ 2 + (w + 2 - (c : ℂ)) * f_star + 1 = 0 :=
      resolventTransform_scaledMarchenkoPasturMeasure_quadratic_eq_zero
        (by norm_num) hc hw_ne
    have hf_star_bdd : ‖f_star‖ ≤ w.im⁻¹ := by
      have h1 := norm_resolventTransform_le (μ := scaledMarchenkoPasturMeasure 2 c) hw_ne
      simpa [probReal_univ, abs_of_pos hw_pos] using h1
    have hf_r_bdd (r : ℕ) : ‖f_r r‖ ≤ w.im⁻¹ := by
      have h1 : ‖f_r r‖ ≤ ∫ ω, ‖resolventTransform
          ((blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
            (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ) w‖ ∂(P r) :=
        norm_integral_le_integral_norm _
      refine h1.trans
        ((integral_mono_ae ?_ (integrable_const w.im⁻¹) (.of_forall fun ω ↦ ?_)).trans_eq
          (by simp))
      · have hm_tr : AEStronglyMeasurable
            (fun ω ↦ resolventTransform
              ((blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
                (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ) w) (P r) := by
          have hm := ((memLp_trace_mul_inv_weightedRankOneSum (fun q ↦ hξ_meas r q)
            (fun q ↦ hY_meas r q) 1 hw_ne).aestronglyMeasurable).const_mul
            (((R r : ℂ) * (D r : ℂ))⁻¹)
          refine hm.congr (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [resolventTransform_spectralMeasure_real
                (isHermitian_blockLaplacianMatrix _ _) hw_ne,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          simp [blockLaplacianMatrix_eq_weightedRankOneSum, mul_comm]
        exact Integrable.of_bound hm_tr.norm w.im⁻¹ (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have h0 := norm_resolventTransform_le
            (μ := ((blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
              (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ)) hw_ne
          simpa [probReal_univ, abs_of_pos hw_pos] using h0)
      · have h0 := norm_resolventTransform_le
          (μ := ((blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
            (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ)) hw_ne
        simpa [probReal_univ, abs_of_pos hw_pos] using h0
    have hquad_tend :
        Tendsto (fun r ↦ (2 : ℂ) * w * f_r r ^ 2 + (w + 2 - (c : ℂ)) * f_r r + 1)
          atTop (𝓝 0) :=
      tendsto_quadratic_resolventTransform_blockLaplacianMatrix
        hR hD hD_pos hp0 hp1 hc hc_lim hξ_meas hiξ hξ_bern hξ01 hv_conc hv_meas hiv hξv
        hv_iso hC₁_nn hv_bdd' hw (fun _ ↦ rfl) hf_r_bdd
    have hdiff_tend : Tendsto (fun r ↦ f_r r - f_star) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hquad_tend ε hε
      refine ⟨N₀, fun r hr ↦ ?_⟩
      have hq := hN₀ r hr
      rw [dist_zero_right] at hq
      have hfac :
          (2 : ℂ) * w * f_r r ^ 2 + (w + 2 - (c : ℂ)) * f_r r + 1 =
            ((2 : ℂ) * w * (f_r r + f_star) + (w + 2 - (c : ℂ))) * (f_r r - f_star) := by
        linear_combination hf_star_quad
      rw [hfac, norm_mul] at hq
      have hcoeff_ge1 : 1 ≤ ‖(2 : ℂ) * w * (f_r r + f_star) + (w + 2 - (c : ℂ))‖ := by
        have hsum_bdd : ‖f_r r + f_star‖ ≤ 2 * w.im⁻¹ :=
          (norm_add_le _ _).trans ((add_le_add (hf_r_bdd r) hf_star_bdd).trans_eq (by ring))
        have hprod_bdd : ‖(2 : ℂ) * w * (f_r r + f_star)‖ ≤ 4 * ‖w‖ * w.im⁻¹ := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat]
          calc
            2 * ‖w‖ * ‖f_r r + f_star‖ ≤ 2 * ‖w‖ * (2 * w.im⁻¹) := by gcongr
            _ = 4 * ‖w‖ * w.im⁻¹ := by ring
        have hhalf : 4 * ‖w‖ * w.im⁻¹ ≤ ‖w‖ / 2 := by
          have hw8' : (8 : ℝ) ≤ w.im := hw_ge8
          have hinv : w.im⁻¹ ≤ 8⁻¹ := inv_anti₀ (by norm_num) hw8'
          calc
            4 * ‖w‖ * w.im⁻¹ ≤ 4 * ‖w‖ * 8⁻¹ := by gcongr
            _ = ‖w‖ / 2 := by ring
        have h2c : ‖(2 : ℂ) - (c : ℂ)‖ ≤ 2 + c := by
          refine (norm_sub_le _ _).trans ?_
          rw [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
        have hw_ge_2c : 1 + (2 + c) ≤ ‖w‖ / 2 := by
          have h1 : 2 * c + 128 * C₁ * (c + 1) + 6 ≤ η₀ :=
            (le_max_right _ _).trans (le_max_right _ _)
          have h2 : 0 ≤ 128 * C₁ * (c + 1) := by positivity
          have h3 : η₀ ≤ ‖w‖ := hw_norm_ge
          linarith
        have htri1 :
            ‖w‖ ≤ ‖(2 : ℂ) * w * (f_r r + f_star) + (w + 2 - (c : ℂ))‖ +
              (‖(2 : ℂ) * w * (f_r r + f_star)‖ + ‖(2 : ℂ) - (c : ℂ)‖) := by
          have heq :
              w = ((2 : ℂ) * w * (f_r r + f_star) + (w + 2 - (c : ℂ))) -
                (2 : ℂ) * w * (f_r r + f_star) - ((2 : ℂ) - (c : ℂ)) := by ring
          calc
            ‖w‖ = ‖((2 : ℂ) * w * (f_r r + f_star) + (w + 2 - (c : ℂ))) -
                  (2 : ℂ) * w * (f_r r + f_star) - ((2 : ℂ) - (c : ℂ))‖ := congrArg norm heq
            _ ≤ ‖((2 : ℂ) * w * (f_r r + f_star) + (w + 2 - (c : ℂ))) -
                  (2 : ℂ) * w * (f_r r + f_star)‖ + ‖(2 : ℂ) - (c : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖(2 : ℂ) * w * (f_r r + f_star) + (w + 2 - (c : ℂ))‖ +
                  ‖(2 : ℂ) * w * (f_r r + f_star)‖ + ‖(2 : ℂ) - (c : ℂ)‖ := by
                gcongr; exact norm_sub_le _ _
            _ = ‖(2 : ℂ) * w * (f_r r + f_star) + (w + 2 - (c : ℂ))‖ +
                  (‖(2 : ℂ) * w * (f_r r + f_star)‖ + ‖(2 : ℂ) - (c : ℂ)‖) := by ring
        linarith
      rw [dist_eq_norm, sub_zero]
      nlinarith [norm_nonneg (f_r r - f_star)]
    simpa [sub_zero] using hdiff_tend.add_const f_star

private lemma tendsto_variance_resolventTransform_blockLaplacianMatrix
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {R D : ℕ → ℕ} (hD : Tendsto D atTop atTop)
    (hR_pos : ∀ r, 1 ≤ R r) (hD_pos : ∀ r, 1 ≤ D r)
    {ξ : ∀ r, UpperPair (R r) → Ω r → ℝ}
    (hξ_meas : ∀ r q, AEMeasurable (ξ r q) (P r))
    (hiξ : ∀ r, iIndepFun (ξ r) (P r))
    (hξ01 : ∀ r (q : UpperPair (R r)), ∀ᵐ ω ∂(P r), ξ r q ω = 0 ∨ ξ r q ω = 1)
    {v : ∀ r, UpperPair (R r) → Ω r → Fin (D r) → ℝ}
    (hv_meas : ∀ r (q : UpperPair (R r)), AEMeasurable (v r q) (P r))
    (hiv : ∀ r, iIndepFun (v r) (P r))
    (hξv : ∀ r, IndepFun (fun ω q ↦ ξ r q ω) (fun ω q ↦ v r q ω) (P r))
    {C₁ : ℝ} (_hC₁_nn : 0 ≤ C₁)
    (hv_bdd' : ∀ r (q : UpperPair (R r)), ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₁)
    [∀ r, Nonempty (Fin (R r) × Fin (D r))] :
    ∀ z : ℂ, 0 < z.im → Tendsto (fun r ↦ ∫ ω,
      ‖resolventTransform
          ((blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
            (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ) z -
        ∫ ω', resolventTransform
          ((blockLaplacianMatrix (fun q ↦ ξ r q ω') (fun q ↦ v r q ω')).spectralMeasure
            (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ) z ∂(P r)‖ ^ 2
        ∂(P r)) atTop (𝓝 0) := by
  intro z hz_pos
  have hz : z.im ≠ 0 := hz_pos.ne'
  have hlim0 : Tendsto (fun r ↦ (4 * C₁ ^ 2 / z.im ^ 4) * ((D r : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD))
  refine squeeze_zero' (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (.of_forall fun r ↦ ?_) hlim0
  let N_r : ℕ := R r * D r
  have hN_pos : 0 < N_r := Nat.mul_pos (hR_pos r) (hD_pos r)
  let K_sc : Matrix (Fin (R r) × Fin (D r)) (Fin (R r) × Fin (D r)) ℂ :=
    ((N_r : ℂ)⁻¹) • 1
  have hK_norm : ‖K_sc‖ ≤ (N_r : ℝ)⁻¹ := by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) Matrix.l2_opNorm_one_le
  have hrew (ω : Ω r) :
      resolventTransform
        ((blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
          (isHermitian_blockLaplacianMatrix _ _) : Measure ℝ) z =
      (K_sc * ((weightedRankOneSum (fun q ↦ ξ r q ω)
        (fun q ↦ blockDiffVec q.1.1 q.1.2 (v r q ω))).map Complex.ofReal - z • 1)⁻¹).trace := by
    rw [resolventTransform_spectralMeasure_real (isHermitian_blockLaplacianMatrix _ _) hz,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simp [K_sc, blockLaplacianMatrix_eq_weightedRankOneSum, N_r]
  simp_rw [hrew]
  have hiY : iIndepFun (fun q : UpperPair (R r) ↦ fun ω ↦
      blockDiffVec q.1.1 q.1.2 (v r q ω)) (P r) :=
    (hiv r).comp (fun q u ↦ blockDiffVec q.1.1 q.1.2 u) fun q ↦
      measurable_pi_iff.2 fun p ↦ by
        simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply p.2)
  have hξY : IndepFun (fun ω (q : UpperPair (R r)) ↦ ξ r q ω)
      (fun ω (q : UpperPair (R r)) ↦ blockDiffVec q.1.1 q.1.2 (v r q ω)) (P r) := by
    have hmap : Measurable (fun w : UpperPair (R r) → Fin (D r) → ℝ ↦
        fun q : UpperPair (R r) ↦ blockDiffVec q.1.1 q.1.2 (w q)) :=
      measurable_pi_iff.2 fun q ↦ measurable_pi_iff.2 fun p ↦ by
        simp only [blockDiffVec_apply]
        exact measurable_const.mul ((measurable_pi_apply p.2).comp (measurable_pi_apply q))
    exact (hξv r).comp measurable_id hmap
  have hξ2 (q : UpperPair (R r)) : MemLp (ξ r q) 2 (P r) :=
    MemLp.of_bound (hξ_meas r q).aestronglyMeasurable 1
      ((hξ01 r q).mono fun _ h ↦ by
        rcases h with h0 | h1
        · simp [h0]
        · simp [h1])
  have hY4 (q : UpperPair (R r)) :
      MemLp (fun ω ↦ WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v r q ω))) 4 (P r) := by
    have hm : Measurable (fun u : Fin (D r) → ℝ ↦
        WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 u)) :=
      (WithLp.measurable_toLp 2 (Fin (R r) × Fin (D r) → ℝ)).comp
        (measurable_pi_iff.2 fun p ↦ by
          simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply p.2))
    exact MemLp.of_bound (hm.comp_aemeasurable (hv_meas r q)).aestronglyMeasurable
      (Real.sqrt (2 * C₁))
      ((hv_bdd' r q).mono fun ω hω ↦ by
        refine Real.le_sqrt_of_sq_le ?_
        rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]
        linarith)
  have hbdd_var := integral_norm_trace_weightedRankOneSum_sub_mean_sq_le_moments
    (hiξ r) hξ2 hiY hY4 hξY K_sc hz
  have hsum_le :
      (∑ q : UpperPair (R r),
        (∫ ω, ξ r q ω ^ 2 ∂(P r)) *
          (∫ ω, ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v r q ω))‖ ^ 4 ∂(P r))) ≤
        (R r : ℝ) ^ 2 * (4 * C₁ ^ 2) := by
    have hterm (q : UpperPair (R r)) :
        (∫ ω, ξ r q ω ^ 2 ∂(P r)) *
          (∫ ω, ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v r q ω))‖ ^ 4 ∂(P r)) ≤
          1 * (4 * C₁ ^ 2) := by
      have hxi1 : ∫ ω, ξ r q ω ^ 2 ∂(P r) ≤ 1 := by
        have hae : ∀ᵐ ω ∂(P r), ξ r q ω ^ 2 ≤ 1 :=
          (hξ01 r q).mono fun _ h ↦ by
            rcases h with h0 | h1
            · simp [h0]
            · simp [h1]
        have hint : Integrable (fun ω ↦ ξ r q ω ^ 2) (P r) :=
          (memLp_two_iff_integrable_sq (hξ2 q).aestronglyMeasurable).mp (hξ2 q)
        exact (integral_mono_ae hint (integrable_const 1) hae).trans_eq (by simp)
      have hy4_le : ∫ ω, ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v r q ω))‖ ^ 4 ∂(P r) ≤
          4 * C₁ ^ 2 := by
        have hae : ∀ᵐ ω ∂(P r),
            ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v r q ω))‖ ^ 4 ≤ 4 * C₁ ^ 2 :=
          (hv_bdd' r q).mono fun ω hω ↦ by
            have hsq : ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v r q ω))‖ ^ 2 ≤ 2 * C₁ := by
              rw [norm_toLp_blockDiffVec_sq (ne_of_lt q.2)]; linarith
            calc
              ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v r q ω))‖ ^ 4
                  = (‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v r q ω))‖ ^ 2) ^ 2 := by ring
              _ ≤ (2 * C₁) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
              _ = 4 * C₁ ^ 2 := by ring
        have hy4' : MemLp (fun ω ↦ WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v r q ω)))
            ((4 : ℕ) : ℝ≥0∞) (P r) := by simpa using hY4 q
        exact (integral_mono_ae hy4'.integrable_norm_pow' (integrable_const _) hae).trans_eq
          (by simp)
      exact mul_le_mul hxi1 hy4_le
        (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4) zero_le_one
    have hcard_le : (Fintype.card (UpperPair (R r)) : ℝ) ≤ (R r : ℝ) ^ 2 := by
      rw [card_upperPair, sq]
      have h1 : (R r * (R r - 1) / 2 : ℕ) ≤ R r * R r := by
        have : R r * (R r - 1) ≤ R r * R r := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        omega
      exact_mod_cast h1
    calc
      ∑ q : UpperPair (R r), _ ≤ ∑ _q : UpperPair (R r), (1 * (4 * C₁ ^ 2)) :=
        Finset.sum_le_sum fun q _ ↦ hterm q
      _ = (Fintype.card (UpperPair (R r)) : ℝ) * (4 * C₁ ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R r : ℝ) ^ 2 * (4 * C₁ ^ 2) := by gcongr
  have hR_pos' : (0 : ℝ) < R r := Nat.cast_pos.mpr (hR_pos r)
  have hD_pos' : (0 : ℝ) < D r := Nat.cast_pos.mpr (hD_pos r)
  have hD_ge1 : (1 : ℝ) ≤ D r := Nat.one_le_cast.mpr (hD_pos r)
  refine hbdd_var.trans ?_
  calc
    (‖K_sc‖ ^ 2 / z.im ^ 4) *
        ∑ q : UpperPair (R r),
          (∫ ω, ξ r q ω ^ 2 ∂(P r)) *
            (∫ ω, ‖WithLp.toLp 2 (blockDiffVec q.1.1 q.1.2 (v r q ω))‖ ^ 4 ∂(P r))
        ≤ (((N_r : ℝ)⁻¹) ^ 2 / z.im ^ 4) * ((R r : ℝ) ^ 2 * (4 * C₁ ^ 2)) := by
          gcongr
    _ = (4 * C₁ ^ 2 / z.im ^ 4) * (((D r : ℝ)⁻¹) ^ 2) := by
          dsimp only [N_r]; push_cast; field_simp [hR_pos'.ne', hD_pos'.ne']
    _ ≤ (4 * C₁ ^ 2 / z.im ^ 4) * ((D r : ℝ)⁻¹) := by
          gcongr
          have hinv_nn : 0 ≤ (D r : ℝ)⁻¹ := by positivity
          have hinv_le1 : (D r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD_ge1
          nlinarith

/-- **Theorem `\ref{t:2}` (`\eqref{fAfL}`, `main.tex` lines 364–375 and 631–717)**: in the
joint regime `R r → ∞`, `D r → ∞`, `0 ≤ p r ≤ 1`, `(R r : ℝ) * p r / (D r : ℝ) → c` (`0 ≤ c`),
the empirical spectral measures of the sparse block Laplacian matrices
`blockLaplacianMatrix (ξ r · ω) (v r · ω)` converge weakly in probability to the scaled
Marchenko–Pastur distribution `scaledMarchenkoPasturMeasure 2 c`. -/
theorem tendstoWeaklyInProb_blockLaplacianMatrix
    {Ω : ℕ → Type*} [∀ r, MeasurableSpace (Ω r)]
    {P : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (P r)]
    {R D : ℕ → ℕ} (hR : Tendsto R atTop atTop) (hD : Tendsto D atTop atTop)
    (hR_pos : ∀ r, 1 ≤ R r) (hD_pos : ∀ r, 1 ≤ D r)
    {p : ℕ → ℝ} (hp0 : ∀ r, 0 ≤ p r) (hp1 : ∀ r, p r ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) (hc_lim : Tendsto (fun r ↦ (R r : ℝ) * p r / (D r : ℝ)) atTop (𝓝 c))
    {ξ : ∀ r, UpperPair (R r) → Ω r → ℝ}
    (hξ_meas : ∀ r q, AEMeasurable (ξ r q) (P r))
    (hiξ : ∀ r, iIndepFun (ξ r) (P r))
    (hξ_bern : ∀ r (q : UpperPair (R r)),
      P r (ξ r q ⁻¹' {1}) = ENNReal.ofReal (p r) ∧ ∀ᵐ ω ∂(P r), ξ r q ω ∈ ({0, 1} : Set ℝ))
    {v : ∀ r, UpperPair (R r) → Ω r → Fin (D r) → ℝ}
    (hv_conc : HasQuadraticFormConcentration P D
      (fun r ↦ Fintype.card (UpperPair (R r)))
      (fun r i ↦ v r ((Fintype.equivFin (UpperPair (R r))).symm i)))
    (hξv : ∀ r, IndepFun (fun ω q ↦ ξ r q ω) (fun ω q ↦ v r q ω) (P r))
    (hv_iso : ∀ r (q : UpperPair (R r)),
      secondMomentMatrix (P r) (v r q) = (D r : ℝ)⁻¹ • 1)
    {C₀ : ℝ}
    (hv_bdd : ∀ r (q : UpperPair (R r)), ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₀) :
    let _ : ∀ r, Nonempty (Fin (R r) × Fin (D r)) := fun r ↦ ⟨(⟨0, hR_pos r⟩, ⟨0, hD_pos r⟩)⟩
    TendstoWeaklyInProb P
      (fun r ω ↦ (blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω)).spectralMeasure
        (isHermitian_blockLaplacianMatrix _ _))
      ⟨scaledMarchenkoPasturMeasure 2 c, inferInstance⟩ := by
  intro _
  let C₁ : ℝ := max C₀ 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right C₀ 0
  have hv_bdd' (r : ℕ) (q : UpperPair (R r)) :
      ∀ᵐ ω ∂(P r), ‖WithLp.toLp 2 (v r q ω)‖ ^ 2 ≤ C₁ :=
    (hv_bdd r q).mono fun _ h ↦ h.trans (le_max_left C₀ 0)
  have hξ01 (r : ℕ) (q : UpperPair (R r)) :
      ∀ᵐ ω ∂(P r), ξ r q ω = 0 ∨ ξ r q ω = 1 :=
    (hξ_bern r q).2.mono fun _ h ↦ by simpa using h
  obtain ⟨hiv_fin, hv4_fin, _⟩ :=
    (hasQuadraticFormConcentration_def P D
      (fun r ↦ Fintype.card (UpperPair (R r)))
      (fun r i ↦ v r ((Fintype.equivFin (UpperPair (R r))).symm i))).mp hv_conc
  have hv_meas (r : ℕ) (q : UpperPair (R r)) : AEMeasurable (v r q) (P r) := by
    let e := Fintype.equivFin (UpperPair (R r))
    simpa [e, Equiv.symm_apply_apply] using aemeasurable_of_memLp_toLp (hv4_fin r (e q))
  have hiv (r : ℕ) : iIndepFun (v r) (P r) := by
    let e := Fintype.equivFin (UpperPair (R r))
    have hcomp := (hiv_fin r).precomp e.injective
    exact hcomp.congr fun q ↦
      EventuallyEq.of_eq (funext fun ω ↦ by simp [e, Equiv.symm_apply_apply])
  have hY_meas (r : ℕ) (q : UpperPair (R r)) :
      AEMeasurable (fun ω ↦ blockDiffVec q.1.1 q.1.2 (v r q ω)) (P r) := by
    have hmap : Measurable (fun u : Fin (D r) → ℝ ↦ blockDiffVec q.1.1 q.1.2 u) :=
      measurable_pi_iff.2 fun p ↦ by
        simp only [blockDiffVec_apply]; exact measurable_const.mul (measurable_pi_apply p.2)
    exact hmap.comp_aemeasurable (hv_meas r q)
  have hL_meas (r : ℕ) (i j : Fin (R r) × Fin (D r)) :
      AEMeasurable (fun ω ↦
        blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω) i j) (P r) := by
    simp_rw [blockLaplacianMatrix_eq_weightedRankOneSum, weightedRankOneSum_apply]
    exact Finset.aemeasurable_fun_sum _ fun q _ ↦
      (hξ_meas r q).mul (((hY_meas r q).eval i).mul ((hY_meas r q).eval j))
  exact (tendstoWeaklyInProb_spectralMeasure_of_high_im_and_var
    (M := fun r ω ↦ blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω))
    (fun r ω ↦ isHermitian_blockLaplacianMatrix (fun q ↦ ξ r q ω) (fun q ↦ v r q ω))
    hL_meas (μ := scaledMarchenkoPasturMeasure 2 c)
    (tendsto_integral_resolventTransform_blockLaplacianMatrix_of_high_im
      hR hD hD_pos hp0 hp1 hc hc_lim hξ_meas hiξ hξ_bern hξ01 hv_conc hv_meas hiv hξv
      hv_iso hC₁_nn hv_bdd' hY_meas inferInstance)
    (tendsto_variance_resolventTransform_blockLaplacianMatrix
      hD hR_pos hD_pos hξ_meas hiξ hξ01 hv_meas hiv hξv hC₁_nn hv_bdd')).2.2.2

end BlockLaplacianTheorem

end Papers.arxiv_2103_03204
