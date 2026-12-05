module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06065.SlabExistence
public import Papers.arxiv_2102_06065.WaveSpeedLower

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2102_06065.LinearODE

/-!
# Infinite-Slab Limit and Existence of Traveling Waves (`prop:tw`, `thm:existence_and_speed_lower`)

This module extracts full chemotaxis-FKPP traveling waves `(c, U)` as locally uniform `C²_loc(ℝ)`
limits of finite-slab solutions as `a → ∞`, proving Proposition `prop:tw` and Proposition
`thm:existence_and_speed_lower` of `arXiv:2102.06065`.

## Main declarations

- `exists_travelingWave_of_slab_seq`: reusable infinite-slab `C²_loc` limit theorem
  extracting a full traveling wave `(c, U)` from any sequence of `τ = 1` slab solutions with
  `a_n → ∞` and `1 ≤ c_n ≤ B_c`.
- `exists_travelingWave_of_slab`: existence of a traveling wave satisfying the upper
  speed bound `c ≤ 2 √(1 + |χ| / σ) + |χ| / 2 ≤ 2 + |χ| / σ + |χ| / 2` (`prop:tw`).
- `existence_and_speed_lower`: combined traveling-wave existence upper bound and
  universal speed lower bound `2 ≤ c` (`thm:existence_and_speed_lower`).

## Source correspondence

- `negative_chemo.tex`:
  - `\label{prop:tw}`: `exists_travelingWave_of_slab`.
  - `\label{thm:existence_and_speed_lower}`: `existence_and_speed_lower`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter MeasureTheory Metric Real Set Topology

private lemma advectionDeriv_tendsto_zero_of_tendsto_atTop {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ L : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ} (hu : Continuous u) (hbdd : ∃ M, ∀ y, |u y| ≤ M)
    (huL : Tendsto u atTop (𝓝 L)) : Tendsto (advectionDeriv K χ σ u) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ
  have hint : Tendsto
      (fun x ↦ ∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ))
      atTop (𝓝 (∫ _ in Set.Ioi (0 : ℝ), (2 * L) ∂(kernelMeasure K σ))) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * M)
      (Eventually.of_forall fun _ ↦ ((hu.comp (continuous_const.sub continuous_id)).add
        (hu.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]
        linarith [abs_add_le (u (x - y)) (u (x + y)), hM (x - y), hM (x + y)])
      (integrable_const (2 * M))
      (ae_of_all _ fun y ↦ by
        have h1 : Tendsto (fun x : ℝ ↦ u (x - y)) atTop (𝓝 L) := by
          simpa only [Function.comp_def, id_eq, sub_eq_add_neg] using
            huL.comp (tendsto_atTop_add_const_right atTop (-y) tendsto_id)
        have h2 : Tendsto (fun x : ℝ ↦ u (x + y)) atTop (𝓝 L) := by
          simpa only [Function.comp_def, id_eq] using
            huL.comp (tendsto_atTop_add_const_right atTop y tendsto_id)
        simpa only [two_mul] using h1.add h2)
  have hval : ∫ _ in Set.Ioi (0 : ℝ), (2 * L) ∂(kernelMeasure K σ) = L / σ := by
    rw [setIntegral_const, smul_eq_mul, kernelMeasure_real_Ioi_zero hK hσ]
    field_simp [hσ.ne']
  rw [hval] at hint
  have hlim : Tendsto (fun x ↦ -(χ / σ) * u x +
      χ * ∫ y in Set.Ioi 0, (u (x - y) + u (x + y)) ∂(kernelMeasure K σ)) atTop
      (𝓝 (-(χ / σ) * L + χ * (L / σ))) :=
    (huL.const_mul (-(χ / σ))).add (hint.const_mul χ)
  rw [show -(χ / σ) * L + χ * (L / σ) = 0 by ring] at hlim
  exact hlim.congr fun x ↦ (advectionDeriv_apply K χ σ u x).symm

/-- **Infinite-slab `C²_loc` limit extraction**: any sequence `(a_n, c_n, u_n)` of `τ = 1` slab
solutions with `a_n → ∞` and `1 ≤ c_n ≤ B_c` (for fixed `θ ∈ (0, slabMonThreshold χ σ)`) admits a
locally uniform `C²_loc(ℝ)` limit `(c, U)` which is a full traveling wave (`IsTravelingWave`) with
`1 ≤ c ≤ B_c`. -/
theorem exists_travelingWave_of_slab_seq {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ θ B_c : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hθ_pos : 0 < θ) (hθ_lt : θ < slabMonThreshold χ σ)
    {aSeq cSeq : ℕ → ℝ} {uSeq : ℕ → ℝ → ℝ} (ha_tend : Tendsto aSeq atTop atTop)
    (hsol : ∀ n, IsSlabSolution K χ σ (aSeq n) 1 θ (cSeq n) (uSeq n))
    (hc_bd : ∀ n, 1 ≤ cSeq n ∧ cSeq n ≤ B_c) :
    ∃ c : ℝ, ∃ U : ℝ → ℝ, IsTravelingWave K χ σ c U ∧ 1 ≤ c ∧ c ≤ B_c := by
  have hθ_lt1 : θ < 1 := hθ_lt.trans_le ((slabMonThreshold_le_hundredth χ σ).trans (by norm_num))
  have hθ_mon : θ < monThreshold χ σ := hθ_lt.trans_le (slabMonThreshold_le_monThreshold χ σ)
  obtain ⟨N₀, hN₀⟩ :=
    (ha_tend.eventually_ge_atTop (max 1 (Real.log (1 / θ)) + 1)).exists_forall_of_atTop
  let a' : ℕ → ℝ := fun k ↦ aSeq (k + N₀)
  let c' : ℕ → ℝ := fun k ↦ cSeq (k + N₀)
  let u' : ℕ → ℝ → ℝ := fun k ↦ uSeq (k + N₀)
  have ha'_ge1 : ∀ k, 1 ≤ a' k := fun k ↦
    (le_max_left 1 (Real.log (1 / θ))).trans (by linarith [hN₀ (k + N₀) (Nat.le_add_left N₀ k)])
  have ha'_tend : Tendsto a' atTop atTop := ha_tend.comp (tendsto_add_atTop_nat N₀)
  let M₀ : ℝ := max 1 (1 - χ / σ)⁻¹
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  let M_v : ℝ := |χ| / 2 * M₀; let M_vx : ℝ := |χ| / σ * M₀
  let B₁ : ℝ := B_c + M_v; let B₂ : ℝ := (1 + M₀ + M_vx) * M₀
  let M₁ : ℝ := 8 * M₀ * (4 * B₁ + 1) + B₂; let M₂ : ℝ := B₁ * M₁ + B₂
  let L₂ : ℝ := M_vx * M₁ + B₁ * M₂ + (2 * |χ| / σ * M₁) * M₀ + M_vx * M₁ + (2 * M₀ + 1) * M₁
  have hB₁_nn : 0 ≤ B₁ := by
    have : 1 ≤ B_c := (hc_bd 0).1.trans (hc_bd 0).2
    dsimp [B₁, M_v]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hM₂_nn : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hL₂_nn : 0 ≤ L₂ := by dsimp [L₂, M_vx]; positivity
  have hc2_lip : ∀ k, (∀ x ∈ Icc (-a' k) (a' k), |deriv (u' k) x| ≤ M₁) ∧
      (∀ x ∈ Ioo (-a' k) (a' k), |deriv (deriv (u' k)) x| ≤ M₂) ∧
      (∀ x ∈ Ioo (-a' k) (a' k), ∀ y ∈ Ioo (-a' k) (a' k),
        |deriv (deriv (u' k)) x - deriv (deriv (u' k)) y| ≤ L₂ * |x - y|) := fun k ↦ by
    have hsolk := hsol (k + N₀)
    have hCc_nn : 0 ≤ B_c := by linarith [(hc_bd 0).1, (hc_bd 0).2]
    have hu_bd : ∀ x ∈ Icc (-a' k) (a' k), |u' k x| ≤ M₀ := fun x hx ↦ by
      rw [abs_of_nonneg (hsolk.nonneg hx)]
      exact slab_upper_bound hK hσ hχσ ⟨zero_le_one, le_rfl⟩ hsolk x hx
    have hv := slab_advection_bounds hK hσ hχσ ⟨zero_le_one, le_rfl⟩ hsolk
    exact slab_c2_lip_bounds hK hσ (ha'_ge1 k) ⟨zero_le_one, le_rfl⟩ hM₀_ge1 hCc_nn
      (by dsimp [M_v]; positivity) (by dsimp [M_vx]; positivity) (hc_bd (k + N₀)).2 hu_bd hv.1 hv.2
      hsolk
  obtain ⟨φ, U, hφ, hU_cd, hunif⟩ := exists_subseq_tendstoLocallyUniformly_c2 ha'_tend
    hM₁_nn hM₂_nn hL₂_nn
    (fun k _ ↦ (hsol (k + N₀)).continuousOn)
    (fun k _ ↦ (hsol (k + N₀)).continuousOn_deriv)
    (fun k _ ↦ (hsol (k + N₀)).continuousOn_deriv2)
    (fun k _ x hx ↦ (hsol (k + N₀)).hasDerivAt_pair hx)
    (fun k _ x hx ↦
      ⟨by rw [abs_of_nonneg ((hsol (k + N₀)).nonneg (Ioo_subset_Icc_self hx))]
          exact slab_upper_bound hK hσ hχσ ⟨zero_le_one, le_rfl⟩ (hsol (k + N₀)) x
            (Ioo_subset_Icc_self hx),
       (hc2_lip k).1 x (Ioo_subset_Icc_self hx), (hc2_lip k).2.1 x hx⟩)
    (fun k _ ↦ (hc2_lip k).2.2)
  have h1_Bc : (1 : ℝ) ≤ B_c := (hc_bd 0).1.trans (hc_bd 0).2
  obtain ⟨c, hc_mem, ψ, hψ, hc_lim⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := B_c)).tendsto_subseq (fun k ↦ hc_bd (φ k + N₀))
  let idx : ℕ → ℕ := fun k ↦ φ (ψ k)
  have hidx_tend : Tendsto (fun k ↦ a' (idx k)) atTop atTop :=
    ha'_tend.comp (hφ.comp hψ).tendsto_atTop
  have hU_pt : ∀ x, Tendsto (fun k ↦ u' (idx k) x) atTop (𝓝 (U x)) := fun x ↦
    ((hunif (|x| + 1) (by positivity)).1.tendsto_at
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩).comp hψ.tendsto_atTop
  have hdU_pt : ∀ x, Tendsto (fun k ↦ deriv (u' (idx k)) x) atTop (𝓝 (deriv U x)) := fun x ↦
    ((hunif (|x| + 1) (by positivity)).2.1.tendsto_at
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩).comp hψ.tendsto_atTop
  have hd2U_pt : ∀ x, Tendsto (fun k ↦ deriv (deriv (u' (idx k))) x) atTop
      (𝓝 (deriv (deriv U) x)) := fun x ↦
    ((hunif (|x| + 1) (by positivity)).2.2.tendsto_at
      ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩).comp hψ.tendsto_atTop
  have hU_bds : ∀ x, 0 ≤ U x ∧ U x ≤ M₀ ∧ |deriv U x| ≤ M₁ ∧ |deriv (deriv U) x| ≤ M₂ := fun x ↦ by
    have hev : ∀ᶠ k in atTop, x ∈ Ioo (-a' (idx k)) (a' (idx k)) :=
      (hidx_tend.eventually_gt_atTop (|x| + 1)).mono fun k hk ↦
        ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    refine ⟨ge_of_tendsto (hU_pt x) (hev.mono fun k hk ↦
        (hsol (idx k + N₀)).nonneg (Ioo_subset_Icc_self hk)),
      le_of_tendsto (hU_pt x) (hev.mono fun k hk ↦
        slab_upper_bound hK hσ hχσ ⟨zero_le_one, le_rfl⟩ (hsol (idx k + N₀)) x
          (Ioo_subset_Icc_self hk)),
      le_of_tendsto (hdU_pt x).abs (hev.mono fun k hk ↦
        (hc2_lip (idx k)).1 x (Ioo_subset_Icc_self hk)),
      le_of_tendsto (hd2U_pt x).abs (hev.mono fun k hk ↦ (hc2_lip (idx k)).2.1 x hk)⟩
  have hU_zero : U 0 = θ := tendsto_nhds_unique (hU_pt 0) <| tendsto_const_nhds.congr fun k ↦
    (slab_at_zero_eq_theta hK hσ hχσ ⟨zero_le_one, le_rfl⟩ hθ_mon (hsol (idx k + N₀))).symm
  have hU_anti : AntitoneOn U (Ici 0) := fun x hx y hy hxy ↦ by
    have hev : ∀ᶠ k in atTop, u' (idx k) y ≤ u' (idx k) x :=
      (hidx_tend.eventually_gt_atTop (max |x| |y| + 1)).mono fun k hk ↦ by
        have h1 := le_max_left |x| |y|; have h2 := le_max_right |x| |y|
        have hx' : x ∈ Icc 0 (a' (idx k)) :=
          ⟨hx, (le_abs_self x).trans (by linarith)⟩
        have hy' : y ∈ Icc 0 (a' (idx k)) :=
          ⟨hy, (le_abs_self y).trans (by linarith)⟩
        exact slab_antitone_right hK hσ hχσ ⟨zero_le_one, le_rfl⟩ hθ_mon
          (hsol (idx k + N₀)) hx' hy' hxy
    exact le_of_tendsto_of_tendsto (hU_pt y) (hU_pt x) hev
  have hU_bdd_abs : ∃ M, ∀ y, |U y| ≤ M :=
    ⟨M₀, fun y ↦ by rw [abs_of_nonneg (hU_bds y).1]; exact (hU_bds y).2.1⟩
  have hU_ode : ∀ x, -c * deriv U x + advectionDeriv K χ σ U x * U x +
      advection K χ σ U x * deriv U x = deriv (deriv U) x + U x * (1 - U x) := fun x ↦ by
    let wSeq : ℕ → ℝ → ℝ := fun k ↦ slabExt (a' (idx k)) (u' (idx k))
    have hw_cont : ∀ k, Continuous (wSeq k) := fun k ↦ (hsol (idx k + N₀)).continuous_slabExt
    have hw_bd : ∀ k y, |wSeq k y| ≤ M₀ := fun k y ↦
      abs_slabExt_le (hsol (idx k + N₀)).a_pos hM₀_ge1 (fun z hz ↦ by
        rw [abs_of_nonneg ((hsol (idx k + N₀)).nonneg hz)]
        exact slab_upper_bound hK hσ hχσ ⟨zero_le_one, le_rfl⟩ (hsol (idx k + N₀)) z hz) y
    have hw_pt : ∀ y, Tendsto (fun k ↦ wSeq k y) atTop (𝓝 (U y)) := fun y ↦
      (hU_pt y).congr' <| (hidx_tend.eventually_gt_atTop (|y| + 1)).mono fun k hk ↦
        (slabExt_of_mem_Ioo ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩).symm
    have hv_lim : Tendsto (fun k ↦ slabAdvection K χ σ (a' (idx k)) (u' (idx k)) x)
        atTop (𝓝 (advection K χ σ U x)) :=
      tendsto_advection_of_dominated hK hσ hw_cont hw_bd hw_pt x
    have hvx_lim : Tendsto (fun k ↦ slabAdvectionDeriv K χ σ (a' (idx k)) (u' (idx k)) x)
        atTop (𝓝 (advectionDeriv K χ σ U x)) :=
      tendsto_advectionDeriv_of_dominated hK hσ hw_cont hw_bd hw_pt x
    have hlhs := (((hc_lim.neg).mul (hdU_pt x)).add (hvx_lim.mul (hU_pt x))).add
      (hv_lim.mul (hdU_pt x))
    have hrhs := (hd2U_pt x).add ((hU_pt x).mul (tendsto_const_nhds (x := (1 : ℝ)).sub (hU_pt x)))
    have hev_eq : ∀ᶠ k in atTop,
        -c' (idx k) * deriv (u' (idx k)) x +
          slabAdvectionDeriv K χ σ (a' (idx k)) (u' (idx k)) x * u' (idx k) x +
          slabAdvection K χ σ (a' (idx k)) (u' (idx k)) x * deriv (u' (idx k)) x =
        deriv (deriv (u' (idx k))) x + u' (idx k) x * (1 - u' (idx k) x) :=
      (hidx_tend.eventually_gt_atTop (|x| + 1)).mono fun k hk ↦ by
        have hx_oo : x ∈ Ioo (-a' (idx k)) (a' (idx k)) :=
          ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
        have hode := (hsol (idx k + N₀)).ode hx_oo
        simp only [one_mul] at hode
        dsimp [a', c', u']
        linarith [hode]
    exact tendsto_nhds_unique (hlhs.congr' (hev_eq.mono fun _ h ↦ h)) hrhs
  have hU_pos : ∀ x, 0 < U x := by
    let b : ℝ → ℝ := fun x ↦ c - advection K χ σ U x
    let d : ℝ → ℝ := fun x ↦ 1 - U x - advectionDeriv K χ σ U x
    let B : ℝ := max (c + |χ| / 2 * M₀) (1 + M₀ + |χ| / σ * M₀)
    have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_right _ _)
    have hU_bd_pair : ∀ y, 0 ≤ U y ∧ U y ≤ M₀ := fun y ↦ ⟨(hU_bds y).1, (hU_bds y).2.1⟩
    refine pos_of_nonneg_secondOrderODE_univ (b := b) (d := d) hU_cd (fun x ↦ (hU_bds x).1)
      ⟨0, by linarith [hU_zero]⟩ ⟨B, hB_nn, fun x ↦ ⟨?_, ?_, by
        dsimp [b, d]; linarith [hU_ode x]⟩⟩
    · have hv := abs_advection_le hK (χ := χ) hσ hU_cd.continuous hU_bd_pair x
      have htri := abs_sub c (advection K χ σ U x)
      rw [abs_of_nonneg (zero_le_one.trans hc_mem.1)] at htri
      exact (htri.trans (add_le_add le_rfl hv)).trans (le_max_left _ _)
    · have hvx := abs_advectionDeriv_le hK (χ := χ) hσ hU_cd.continuous hU_bd_pair x
      have h1 : |1 - U x| ≤ 1 + M₀ := abs_le.mpr
        ⟨by linarith [(hU_bds x).2.1], by linarith [(hU_bds x).1]⟩
      exact ((abs_sub _ _).trans (add_le_add h1 hvx)).trans (le_max_right _ _)
  have hU_eq : IsTravelingWaveEquation K χ σ c U :=
    (isTravelingWaveEquation_iff_expanded hK hσ).mpr
      ⟨hU_cd, hU_bdd_abs, hU_pos, by linarith [hc_mem.1], hU_ode⟩
  have hU_top : Tendsto U atTop (𝓝 0) := by
    let L : ℝ := sInf (U '' Ici 0)
    have hne : (U '' Ici 0).Nonempty := ⟨U 0, 0, le_rfl, rfl⟩
    have hbdd : BddBelow (U '' Ici 0) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (hU_bds y).1⟩
    have hL_nn : 0 ≤ L := le_csInf hne (by rintro _ ⟨y, _, rfl⟩; exact (hU_bds y).1)
    have hL_leθ : L ≤ θ := (csInf_le hbdd ⟨0, le_rfl, rfl⟩).trans_eq hU_zero
    have hlimL : Tendsto U atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := exists_lt_of_csInf_lt hne (show L < L + ε by linarith)
      refine ⟨x₀, fun x hx ↦ ?_⟩
      have h1 : L ≤ U x := csInf_le hbdd ⟨x, hx₀.trans hx, rfl⟩
      have h2 : U x ≤ U x₀ := hU_anti hx₀ (hx₀.trans hx) hx
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
    have hdU_top := tendsto_deriv_zero_of_tendsto_atTop hU_cd ⟨M₂, fun x ↦ (hU_bds x).2.2.2⟩ hlimL
    have hv_top := advection_tendsto_zero_of_tendsto_atTop hK (χ := χ) hσ hU_cd.continuous
      hU_bdd_abs hlimL
    have hvx_top := advectionDeriv_tendsto_zero_of_tendsto_atTop hK (χ := χ) hσ hU_cd.continuous
      hU_bdd_abs hlimL
    have hd2U_top : Tendsto (deriv (deriv U)) atTop (𝓝 (-(L * (1 - L)))) := by
      have h1 := (((tendsto_const_nhds (x := -c).mul hdU_top).add
        (hvx_top.mul hlimL)).add (hv_top.mul hdU_top)).sub
          (hlimL.mul (tendsto_const_nhds (x := (1 : ℝ)).sub hlimL))
      simp only [mul_zero, zero_mul, add_zero, zero_sub] at h1
      exact h1.congr fun x ↦ by linarith [hU_ode x]
    have hL0 : L = 0 := by
      by_contra hne0
      have hprod_pos : 0 < L * (1 - L) :=
        mul_pos (lt_of_le_of_ne hL_nn (Ne.symm hne0)) (by linarith)
      obtain ⟨X, hX⟩ := (hd2U_top.eventually (Iio_mem_nhds
        (show -(L * (1 - L)) < -(L * (1 - L)) / 2 by linarith))).exists_forall_of_atTop
      have hcd1 : ContDiff ℝ 1 (deriv U) := by
        simpa [iteratedDeriv_one] using hU_cd.iterate_deriv' 1 1
      let T : ℝ := (2 * M₁ + 2) / (L * (1 - L) / 2)
      have hT_pos : 0 < T := by dsimp [T]; positivity
      obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope (deriv U) (deriv (deriv U))
        (by linarith : X < X + T) hcd1.continuous.continuousOn
        (fun t _ ↦ (hcd1.differentiable one_ne_zero t).hasDerivAt)
      have hlt := hX ξ hξ.1.le
      rw [hEq, show X + T - X = T by ring, div_lt_iff₀ hT_pos] at hlt
      have hmul : (L * (1 - L) / 2) * T = 2 * M₁ + 2 :=
        mul_div_cancel₀ _ (by positivity : L * (1 - L) / 2 ≠ 0)
      linarith [(abs_le.mp (hU_bds (X + T)).2.2.1).1, (abs_le.mp (hU_bds X).2.2.1).2]
    rwa [hL0] at hlimL
  have hU_bot : Tendsto U atBot (𝓝 1) :=
    tendsto_one_atBot_of_travelingWaveEquation hK hσ hχσ (by linarith [hc_mem.1]) hU_eq hU_top
  exact ⟨c, U, ⟨hU_eq, hU_bot, hU_top⟩, hc_mem.1, hc_mem.2⟩

/-- **Existence of a traveling wave (`prop:tw`)**: under the standing assumptions (`hK`, `hσ`,
`χ < 1 / 2`, `χ / σ < 1 / 2`), there exists a traveling wave `(c, u)` satisfying
`c ≤ 2 √(1 + |χ| / σ) + |χ| / 2 ≤ 2 + |χ| / σ + |χ| / 2`. -/
theorem exists_travelingWave_of_slab {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ : ℝ}
    (hσ : 0 < σ) (hχ : χ < 1 / 2) (hχσ : χ / σ < 1 / 2) :
    ∃ c : ℝ, ∃ u : ℝ → ℝ,
      IsTravelingWave K χ σ c u ∧
        c ≤ 2 * Real.sqrt (1 + |χ| / σ) + |χ| / 2 ∧
        2 * Real.sqrt (1 + |χ| / σ) + |χ| / 2 ≤ 2 + |χ| / σ + |χ| / 2 := by
  obtain ⟨θ₀, hθ₀, hslab⟩ := exists_slabSolution hK hσ hχ hχσ
  let θ : ℝ := θ₀ / 2
  have hθ : θ ∈ Ioo 0 θ₀ := ⟨half_pos hθ₀.1, half_lt_self hθ₀.1⟩
  obtain ⟨a₀, _, hsol_fn⟩ := hslab θ hθ
  have hθ_lt : θ < slabMonThreshold χ σ := hθ.2.trans hθ₀.2
  have hθ_mon : θ < monThreshold χ σ := hθ_lt.trans_le (slabMonThreshold_le_monThreshold χ σ)
  obtain ⟨θ₁, hθ₁, a₁, _, hlow⟩ := slab_speed_lower_bound hK hσ hχσ zero_lt_one
  let θ' : ℝ := min θ (θ₁ / 2)
  have hθ' : θ' ∈ Ioo 0 θ₀ := ⟨lt_min hθ.1 (half_pos hθ₁.1),
    (min_le_left _ _).trans_lt hθ.2⟩
  have hθ'_1 : θ' ∈ Ioo 0 θ₁ := ⟨hθ'.1, (min_le_right _ _).trans_lt (half_lt_self hθ₁.1)⟩
  obtain ⟨a₀', _, hsol_fn'⟩ := hslab θ' hθ'
  let A_start : ℝ := max (max a₀' a₁) (Real.log (1 / θ')) + 1
  let aSeq : ℕ → ℝ := fun n ↦ A_start + n
  have ha_tend : Tendsto aSeq atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hθ'_lt : θ' < slabMonThreshold χ σ := hθ'.2.trans hθ₀.2
  have hθ'_mon : θ' < monThreshold χ σ := hθ'_lt.trans_le (slabMonThreshold_le_monThreshold χ σ)
  have hsol_ex : ∀ n : ℕ, ∃ c : ℝ, ∃ u : ℝ → ℝ,
      IsSlabSolution K χ σ (aSeq n) 1 θ' c u ∧
      1 ≤ c ∧ c ≤ 2 * Real.sqrt (1 + |χ| / σ) + |χ| / 2 ∧
      2 * Real.sqrt (1 + |χ| / σ) + |χ| / 2 ≤ 2 + |χ| / σ + |χ| / 2 := fun n ↦ by
    have ha_gt0 : a₀' < aSeq n := by
      dsimp [aSeq, A_start]
      linarith [le_max_left a₀' a₁, le_max_left (max a₀' a₁) (Real.log (1 / θ')),
        Nat.cast_nonneg (α := ℝ) n]
    have ha_gt1 : a₁ < aSeq n := by
      dsimp [aSeq, A_start]
      linarith [le_max_right a₀' a₁, le_max_left (max a₀' a₁) (Real.log (1 / θ')),
        Nat.cast_nonneg (α := ℝ) n]
    have ha_log : Real.log (1 / θ') < aSeq n := by
      dsimp [aSeq, A_start]
      linarith [le_max_right (max a₀' a₁) (Real.log (1 / θ')), Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨c, u, hsol, _⟩ := hsol_fn' (aSeq n) ha_gt0
    have hspd := slab_speed_upper_bound hK hσ hχ hχσ ⟨zero_le_one, le_rfl⟩ hθ'.1 hθ'_mon ha_log hsol
    simp only [one_mul] at hspd
    have hc_ge1 : 1 ≤ c := by
      have := hlow 1 ⟨zero_le_one, le_rfl⟩ θ' hθ'_1 (aSeq n) ha_gt1 c u hsol
      linarith
    exact ⟨c, u, hsol, hc_ge1, hspd.1, hspd.2⟩
  choose cSeq uSeq hsol_seq hc_lo hc_hi hsqrt_le using hsol_ex
  obtain ⟨c, u, htw, _, hc_le⟩ := exists_travelingWave_of_slab_seq hK hσ hχσ hθ'.1 hθ'_lt
    ha_tend hsol_seq (fun n ↦ ⟨hc_lo n, hc_hi n⟩)
  exact ⟨c, u, htw, hc_le, hsqrt_le 0⟩

/-- **Existence and universal speed lower bound (`thm:existence_and_speed_lower`)**:
under the standing assumptions (`hK`, `hσ`, `χ < 1 / 2`, `χ / σ < 1 / 2`), there exists a
traveling wave `(c, u)` with `c ≤ 2 √(1 + |χ| / σ) + |χ| / 2 ≤ 2 + |χ| / σ + |χ| / 2`, and
every traveling wave solution `(c, u)` satisfies `2 ≤ c`. -/
theorem existence_and_speed_lower {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ : ℝ}
    (hσ : 0 < σ) (hχ : χ < 1 / 2) (hχσ : χ / σ < 1 / 2) :
    (∃ c : ℝ, ∃ u : ℝ → ℝ,
      IsTravelingWave K χ σ c u ∧
        c ≤ 2 * Real.sqrt (1 + |χ| / σ) + |χ| / 2 ∧
        2 * Real.sqrt (1 + |χ| / σ) + |χ| / 2 ≤ 2 + |χ| / σ + |χ| / 2) ∧
    (∀ c : ℝ, ∀ u : ℝ → ℝ, IsTravelingWave K χ σ c u → 2 ≤ c) :=
  ⟨exists_travelingWave_of_slab hK hσ hχ hχσ,
   fun _ _ htw ↦ travelingWave_speed_ge_two hK hσ hχσ htw⟩

end Papers.arxiv_2102_06065
