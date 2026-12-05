module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassel Al Homssi, Akram Al-Hourani,
   "Optimal Beamwidth and Altitude for Maximal Uplink Coverage in Satellite Networks",
   arXiv:2110.06649 (v1), https://arxiv.org/abs/2110.06649, DOI:
   https://doi.org/10.1109/LWC.2022.3143498. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2110_06649.Coverage

/-!
# Uplink Performance Optimization and System Parameter Realization

This module formalizes Section III (`\label{Sec_Opt}`, Uplink Performance Optimization) and the
baseline system parameters from Table I and Section IV of Al Homssi and Al-Hourani
(`arXiv:2110.06649v1`).

## Main declarations

- `continuousOn_coverageProb_altitude`: continuity of $h \mapsto p_{\mathrm{c}}(h, \psi)$
  on any compact altitude range $[h_0, h_1] \subset (0, \infty)$ whenever
  $\psi < \psi_{\mathrm{o}}$.
- `continuousOn_coverageProb_beamwidth`: continuity of $\psi \mapsto p_{\mathrm{c}}(h, \psi)$
  on $[0, \psi_1]$ for $\psi_1 < \psi_{\mathrm{o}}(h)$, and constancy beyond the horizon.
- `continuousOn_coverageProb_prod_of_lt`: joint continuity of
  $(h, \psi) \mapsto p_{\mathrm{c}}(h, \psi)$ on compact horizon-interior subsets of
  $(0, \infty) \times [0, \infty)$.
- `exists_optimalAltitude`: existence of an optimal altitude $h^\star$ attaining the maximum of
  $p_{\mathrm{c}}$ on $[h_0, h_1]$ (Equation (14)).
- `exists_optimalBeamwidth`: existence of an optimal beamwidth $\psi^\star$ attaining the
  maximum of $p_{\mathrm{c}}$ on $[0, \psi_1]$ (Equation (15)), paired with the horizon
  saturation theorems `coverageProb_eq_coverageProb_horizon_of_ge` and
  `coverageProb_le_maxOn_subhorizon_of_nonneg`.
- `exists_jointOptimal`: existence of a jointly optimal pair $(h^\star, \psi^\star)$ attaining
  the maximum of $p_{\mathrm{c}}$ (Equation (16)), dominating both the single-variable altitude
  optimum and the single-variable beamwidth optimum (`jointOptimal_ge_single_altitude`,
  `jointOptimal_ge_single_beamwidth`).
- `coverageProb_antitone_gamma`: antitonicity in the SINR threshold $\gamma_{\mathrm{o}}$.
- `abs_latitude_sub_le_maxZenithAngle` and `walker_latitude_window_bound`: spherical latitude
  difference bound and ground-user latitude band $[-i - \varphi_{\mathrm{m}},
  i + \varphi_{\mathrm{m}}]$ for Walker-delta and Walker-star constellations (Section IV).
- `tableI_joint_realization`: non-vacuity check instantiating Table I parameters
  ($R_\oplus = 6371\,\mathrm{km}$, $f = 2\,\mathrm{GHz}$, $P_{\mathrm{t}} = 23\,\mathrm{dB}$,
  $\gamma_{\mathrm{o}} = -20\,\mathrm{dB}$, $\beta = 2.3$, $\mu_{\mathrm{LoS}} = 0$,
  $\mu_{\mathrm{NLoS}} = 12$, $\sigma_{\mathrm{LoS}} = 2.8$, $\sigma_{\mathrm{NLoS}} = 9$)
  on a concrete satellite network configuration.

## Source correspondence

- `SatelliteOptimizationUplink.tex`, `\label{Sec_Opt}` (Equations (14)--(16)),
  `\label{Table_Notations}` (Table I), and `\label{Sec_Res}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_06649

open Real Set MeasureTheory

/-! ### Continuity and Horizon Saturation of Coverage Probability -/

/-- Horizon saturation: for any $\psi \ge \psi_{\mathrm{o}}(R, h)$, the maximum zenith angle
saturates at $\arccos \alpha$, so the coverage probability equals its value at
$\psi = \psi_{\mathrm{o}}(R, h)$. -/
theorem coverageProb_eq_coverageProb_horizon_of_ge
    (γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos : ℝ)
    {ψ : ℝ} (hψ : horizonBeamwidth R h ≤ ψ) :
    coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ =
      coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos
        (horizonBeamwidth R h) := by
  rw [coverageProb_def, coverageProb_def]
  have h1 : maxZenithAngle R h ψ = Real.arccos (orbitRatio R h) := maxZenithAngle_of_ge hψ
  have h2 : maxZenithAngle R h (horizonBeamwidth R h) = Real.arccos (orbitRatio R h) :=
    maxZenithAngle_of_ge le_rfl
  rw [h1, h2]

/-- At $\psi = 0$, the effective footprint collapses and `coverageProb` vanishes identically. -/
theorem coverageProb_zero_beamwidth
    {γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos : ℝ}
    (hR : 0 < R) (hh : 0 < h) :
    coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos 0 = 0 := by
  rw [coverageProb_def, maxZenithAngle_zero hR hh, contactAngleCDF_zero,
    intervalIntegral.integral_same, sub_zero]

/-- Continuity of the parametric integral $\int_0^{\varphi_m(p)} F(p, \varphi)\,d\varphi$
on a compact parameter space $K$. -/
private lemma continuousOn_intervalIntegral_compact_space
    {P : Type*} [PseudoMetricSpace P] {K : Set P} (hK : IsCompact K)
    {φ_m : P → ℝ} {F : P → ℝ → ℝ}
    (hφ0 : ∀ p ∈ K, 0 ≤ φ_m p)
    (hφ_cont : ContinuousOn φ_m K)
    {M : ℝ} (hφ_le : ∀ p ∈ K, φ_m p ≤ M) (_hM0 : 0 ≤ M)
    (hF_cont : ContinuousOn (fun q : P × ℝ => F q.1 q.2) (K ×ˢ Icc 0 M)) :
    ContinuousOn (fun p => ∫ φ in (0 : ℝ)..φ_m p, F p φ) K := by
  have h_eq :
      EqOn (fun p => ∫ φ in (0 : ℝ)..φ_m p, F p φ)
        (fun p => φ_m p * ∫ t in (0 : ℝ)..1, F p (φ_m p * t)) K := by
    intro p _
    have hmul := intervalIntegral.mul_integral_comp_mul_left
      (f := fun φ => F p φ) (a := (0 : ℝ)) (b := 1) (c := φ_m p)
    rw [mul_zero, mul_one] at hmul
    exact hmul.symm
  refine ContinuousOn.congr ?_ h_eq
  refine hφ_cont.mul ?_
  have hG_cont :
      ContinuousOn (fun q : P × ℝ => F q.1 (φ_m q.1 * q.2)) (K ×ˢ Icc (0 : ℝ) 1) := by
    refine hF_cont.comp (continuousOn_fst.prodMk
      ((hφ_cont.comp continuousOn_fst (fun q hq => by
        rw [mem_prod] at hq; exact hq.1)).mul continuousOn_snd)) ?_
    intro q hq
    rw [mem_prod, mem_Icc] at hq
    refine ⟨hq.1, mul_nonneg (hφ0 q.1 hq.1) hq.2.1, ?_⟩
    calc φ_m q.1 * q.2 ≤ φ_m q.1 * 1 := mul_le_mul_of_nonneg_left hq.2.2 (hφ0 q.1 hq.1)
      _ = φ_m q.1 := mul_one _
      _ ≤ M := hφ_le q.1 hq.1
  have hG_uIcc :
      ContinuousOn (fun q : P × ℝ => F q.1 (φ_m q.1 * q.2)) (K ×ˢ uIcc (0 : ℝ) 1) := by
    rwa [uIcc_of_le zero_le_one]
  exact PDE.continuousOn_intervalIntegral_param hK hG_uIcc

private lemma continuousOn_fst_fst {B : Set (ℝ × ℝ)} {M : ℝ} :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ => q.1.1) (B ×ˢ Icc (0 : ℝ) M) :=
  continuous_fst.continuousOn.comp continuousOn_fst (fun _ (_ : _ ∈ B ×ˢ Icc (0 : ℝ) M) =>
    Set.mem_univ _)

private lemma continuousOn_orbitRatio_prod {R M : ℝ} {B : Set (ℝ × ℝ)}
    (hR : 0 < R) (h1_pos : ∀ q ∈ B ×ˢ Icc (0 : ℝ) M, 0 < q.1.1) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ => orbitRatio R q.1.1) (B ×ˢ Icc 0 M) := by
  simp_rw [orbitRatio_def]
  refine continuousOn_const.div (continuousOn_const.add continuousOn_fst_fst) ?_
  intro q hq
  have := h1_pos q hq
  linarith

private lemma continuousOn_freeSpacePathGain_prod {c f R M : ℝ} {B : Set (ℝ × ℝ)}
    (hR : 0 < R) (h1_pos : ∀ q ∈ B ×ˢ Icc (0 : ℝ) M, 0 < q.1.1) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ => freeSpacePathGain c f R q.1.1 q.2) (B ×ˢ Icc 0 M) := by
  simp_rw [freeSpacePathGain_def, slantDistSq_def]
  refine continuousOn_const.div ?_ ?_
  · refine (continuousOn_const.add ((continuousOn_const.add continuousOn_fst_fst).pow 2)).sub ?_
    exact ((continuousOn_const.mul (continuousOn_const.add continuousOn_fst_fst)).mul
      (Real.continuous_cos.comp_continuousOn continuousOn_snd))
  · intro q hq
    rw [← slantDistSq_def]
    exact ne_of_gt (slantDistSq_pos hR (h1_pos q hq) q.2)

private lemma continuousOn_losProb_prod {β R M : ℝ} {B : Set (ℝ × ℝ)}
    (hR : 0 < R) (h1_pos : ∀ q ∈ B ×ˢ Icc (0 : ℝ) M, 0 < q.1.1)
    (h_arc : ∀ q ∈ B ×ˢ Icc (0 : ℝ) M, q.2 < Real.arccos (orbitRatio R q.1.1)) :
    ContinuousOn (fun q : (ℝ × ℝ) × ℝ => losProb β R q.1.1 q.2) (B ×ˢ Icc 0 M) := by
  simp_rw [losProb_def]
  refine Real.continuous_exp.comp_continuousOn ?_
  refine ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn continuousOn_snd)).div
    ((continuousOn_cos_snd : ContinuousOn (fun q : (ℝ × ℝ) × ℝ => Real.cos q.2)
      (B ×ˢ Icc 0 M)).sub (continuousOn_orbitRatio_prod hR h1_pos)) ?_)
  intro q hq
  have hhq := h1_pos q hq
  have hα0 := orbitRatio_pos hR hhq
  have hα1 := orbitRatio_lt_one hR hhq
  have harccos_le : Real.arccos (orbitRatio R q.1.1) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (le_of_lt hα0)
  have hcos_gt : orbitRatio R q.1.1 < Real.cos q.2 := by
    have hcos_eq : orbitRatio R q.1.1 = Real.cos (Real.arccos (orbitRatio R q.1.1)) :=
      (Real.cos_arccos (by linarith) (le_of_lt hα1)).symm
    rw [hcos_eq]
    rw [mem_prod, mem_Icc] at hq
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hq.2.1 (by linarith [Real.pi_pos])
      (h_arc q ⟨hq.1, hq.2⟩)
  linarith
where
  continuousOn_cos_snd :
      ContinuousOn (fun q : (ℝ × ℝ) × ℝ => Real.cos q.2) (B ×ˢ Icc 0 M) :=
    Real.continuous_cos.comp_continuousOn continuousOn_snd

/-- Joint continuity of $(h, \psi) \mapsto \bar{I}(h, \varphi_{\mathrm{m}}(h, \psi))$ on any
compact subset $K \subset (0, \infty) \times [0, \infty)$ strictly inside the non-occluded
region $\psi < \psi_{\mathrm{o}}(h)$. -/
theorem continuousOn_avgInterference_prod_of_lt
    {lam R κ P_t G_t G_s c f β μLos σLos μNlos σNlos : ℝ}
    (hR : 0 < R) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hK_pos : ∀ p ∈ K, 0 < p.1) (hK_nn : ∀ p ∈ K, 0 ≤ p.2)
    (hK_lt : ∀ p ∈ K, p.2 < horizonBeamwidth R p.1) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        avgInterference lam R κ P_t G_t G_s c f p.1 β μLos σLos μNlos σNlos
          (maxZenithAngle R p.1 p.2))
      K := by
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ => maxZenithAngle R p.1 p.2) K :=
    (continuousOn_maxZenithAngle hR).mono (fun p hp => ⟨hK_pos p hp, hK_nn p hp⟩)
  intro x hx
  have hx_pos : 0 < x.1 := hK_pos x hx
  have hgap : maxZenithAngle R x.1 x.2 < Real.arccos (orbitRatio R x.1) :=
    maxZenithAngle_lt_arccos_of_lt hR hx_pos (hK_nn x hx) (hK_lt x hx)
  set M := (maxZenithAngle R x.1 x.2 + Real.arccos (orbitRatio R x.1)) / 2
  have hM_gt : maxZenithAngle R x.1 x.2 < M := by dsimp only [M]; linarith
  have hM_lt : M < Real.arccos (orbitRatio R x.1) := by dsimp only [M]; linarith
  have hM0 : 0 ≤ M := le_trans (maxZenithAngle_nonneg hR hx_pos (hK_nn x hx)) (le_of_lt hM_gt)
  have harccos_cont : ContinuousOn (fun p : ℝ × ℝ => Real.arccos (orbitRatio R p.1)) K :=
    (Real.continuous_arccos.comp_continuousOn (continuousOn_orbitRatio hR)).comp continuousOn_fst
      (fun p hp => hK_pos p hp)
  have hU1 : {p : ℝ × ℝ | maxZenithAngle R p.1 p.2 < M} ∈ nhdsWithin x K :=
    (hφ_cont x hx).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hM_gt)
  have hU2 : {p : ℝ × ℝ | M < Real.arccos (orbitRatio R p.1)} ∈ nhdsWithin x K :=
    (harccos_cont x hx).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hM_lt)
  rcases Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hU1 hU2) with ⟨δ, hδpos, hδsub⟩
  set B : Set (ℝ × ℝ) := K ∩ Metric.closedBall x (δ / 2)
  have hB_compact : IsCompact B := hK.inter_right Metric.isClosed_closedBall
  have hB_sub_K : B ⊆ K := inter_subset_left
  have hB_sub_ball : B ⊆ Metric.ball x δ ∩ K := fun y hy =>
    ⟨Metric.closedBall_subset_ball (by linarith) hy.2, hy.1⟩
  have hB_cont :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          avgInterference lam R κ P_t G_t G_s c f p.1 β μLos σLos μNlos σNlos
            (maxZenithAngle R p.1 p.2))
        B := by
    simp_rw [avgInterference_def]
    refine continuousOn_const.mul (continuousOn_intervalIntegral_compact_space hB_compact
      (fun p hp => maxZenithAngle_nonneg hR (hK_pos p (hB_sub_K hp)) (hK_nn p (hB_sub_K hp)))
      (hφ_cont.mono hB_sub_K)
      (fun p hp => le_of_lt (hδsub (hB_sub_ball hp)).1) hM0 ?_)
    have h1_pos : ∀ q ∈ B ×ˢ Icc 0 M, 0 < q.1.1 := fun q hq => hK_pos q.1 (hB_sub_K hq.1)
    have hgain := continuousOn_freeSpacePathGain_prod (c := c) (f := f) (B := B) (M := M) hR h1_pos
    have hlos := continuousOn_losProb_prod (β := β) (B := B) (M := M) hR h1_pos (fun q hq => by
      rw [mem_prod, mem_Icc] at hq
      exact lt_of_le_of_lt hq.2.2 (hδsub (hB_sub_ball hq.1)).2)
    have hmean :
        ContinuousOn
          (fun q : (ℝ × ℝ) × ℝ =>
            excessGainMean (losProb β R q.1.1 q.2) μLos σLos μNlos σNlos)
          (B ×ˢ Icc 0 M) := by
      simp_rw [excessGainMean_def]
      exact (hlos.mul continuousOn_const).add
        ((continuousOn_const.sub hlos).mul continuousOn_const)
    exact (hgain.mul hmean).mul (Real.continuous_sin.comp_continuousOn continuousOn_snd)
  have hB_nhds : B ∈ nhdsWithin x K := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Metric.closedBall x (δ / 2), Metric.closedBall_mem_nhds x (by linarith), ?_⟩
    intro y hy
    exact ⟨hy.2, hy.1⟩
  exact (hB_cont x ⟨hx, Metric.mem_closedBall_self (by linarith)⟩).mono_of_mem_nhdsWithin hB_nhds

/-- Joint continuity of the uplink coverage probability $(h, \psi) \mapsto p_{\mathrm{c}}(h, \psi)$
on any compact subset $K \subset (0, \infty) \times [0, \infty)$ strictly inside the non-occluded
region $\psi < \psi_{\mathrm{o}}(h)$. -/
theorem continuousOn_coverageProb_prod_of_lt
    {γ0 N lam R κ P_t G_t G_s c f W β μLos σLos μNlos σNlos : ℝ}
    (hγ : 0 < γ0) (hW : 0 < W) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s) (hc : 0 < c) (hf : 0 < f)
    (hR : 0 < R) (hβ : 0 ≤ β)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hK_pos : ∀ p ∈ K, 0 < p.1) (hK_nn : ∀ p ∈ K, 0 ≤ p.2)
    (hK_lt : ∀ p ∈ K, p.2 < horizonBeamwidth R p.1) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        coverageProb γ0 N lam R κ P_t G_t G_s c f p.1 W β μLos σLos μNlos σNlos p.2)
      K := by
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ => maxZenithAngle R p.1 p.2) K :=
    (continuousOn_maxZenithAngle hR).mono (fun p hp => ⟨hK_pos p hp, hK_nn p hp⟩)
  have hI_cont :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          avgInterference lam R κ P_t G_t G_s c f p.1 β μLos σLos μNlos σNlos
            (maxZenithAngle R p.1 p.2))
        K :=
    continuousOn_avgInterference_prod_of_lt hR hK hK_pos hK_nn hK_lt
  have hF_cont :
      ContinuousOn (fun p : ℝ × ℝ => contactAngleCDF N (maxZenithAngle R p.1 p.2)) K := by
    have hcdf : Continuous (contactAngleCDF N) := by
      have hc_fun :
          contactAngleCDF N = fun φ => 1 - Real.exp (-(N / 2) * (1 - Real.cos φ)) :=
        funext (contactAngleCDF_def N)
      rw [hc_fun]
      fun_prop
    exact hcdf.comp_continuousOn hφ_cont
  have hint_cont :
      ContinuousOn
        (fun p : ℝ × ℝ =>
          ∫ φ in (0 : ℝ)..maxZenithAngle R p.1 p.2,
            excessGainCDF (losProb β R p.1 φ) μLos σLos μNlos σNlos
                (excessGainThreshold γ0
                  (avgInterference lam R κ P_t G_t G_s c f p.1 β μLos σLos μNlos σNlos
                    (maxZenithAngle R p.1 p.2))
                  W P_t G_t G_s c f R p.1 φ) *
              contactAnglePDF N φ)
        K := by
    intro x hx
    have hx_pos : 0 < x.1 := hK_pos x hx
    have hgap : maxZenithAngle R x.1 x.2 < Real.arccos (orbitRatio R x.1) :=
      maxZenithAngle_lt_arccos_of_lt hR hx_pos (hK_nn x hx) (hK_lt x hx)
    set M := (maxZenithAngle R x.1 x.2 + Real.arccos (orbitRatio R x.1)) / 2
    have hM_gt : maxZenithAngle R x.1 x.2 < M := by dsimp only [M]; linarith
    have hM_lt : M < Real.arccos (orbitRatio R x.1) := by dsimp only [M]; linarith
    have hM0 : 0 ≤ M := le_trans (maxZenithAngle_nonneg hR hx_pos (hK_nn x hx)) (le_of_lt hM_gt)
    have harccos_cont : ContinuousOn (fun p : ℝ × ℝ => Real.arccos (orbitRatio R p.1)) K :=
      (Real.continuous_arccos.comp_continuousOn (continuousOn_orbitRatio hR)).comp continuousOn_fst
        (fun p hp => hK_pos p hp)
    have hU1 : {p : ℝ × ℝ | maxZenithAngle R p.1 p.2 < M} ∈ nhdsWithin x K :=
      (hφ_cont x hx).preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hM_gt)
    have hU2 : {p : ℝ × ℝ | M < Real.arccos (orbitRatio R p.1)} ∈ nhdsWithin x K :=
      (harccos_cont x hx).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hM_lt)
    rcases Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hU1 hU2) with ⟨δ, hδpos, hδsub⟩
    set B : Set (ℝ × ℝ) := K ∩ Metric.closedBall x (δ / 2)
    have hB_compact : IsCompact B := hK.inter_right Metric.isClosed_closedBall
    have hB_sub_K : B ⊆ K := inter_subset_left
    have hB_sub_ball : B ⊆ Metric.ball x δ ∩ K := fun y hy =>
      ⟨Metric.closedBall_subset_ball (by linarith) hy.2, hy.1⟩
    have hB_cont :
        ContinuousOn
          (fun p : ℝ × ℝ =>
            ∫ φ in (0 : ℝ)..maxZenithAngle R p.1 p.2,
              excessGainCDF (losProb β R p.1 φ) μLos σLos μNlos σNlos
                  (excessGainThreshold γ0
                    (avgInterference lam R κ P_t G_t G_s c f p.1 β μLos σLos μNlos σNlos
                      (maxZenithAngle R p.1 p.2))
                    W P_t G_t G_s c f R p.1 φ) *
                contactAnglePDF N φ)
          B := by
      refine continuousOn_intervalIntegral_compact_space hB_compact
        (fun p hp => maxZenithAngle_nonneg hR (hK_pos p (hB_sub_K hp)) (hK_nn p (hB_sub_K hp)))
        (hφ_cont.mono hB_sub_K)
        (fun p hp => le_of_lt (hδsub (hB_sub_ball hp)).1) hM0 ?_
      have h1_pos : ∀ q ∈ B ×ˢ Icc 0 M, 0 < q.1.1 := fun q hq => hK_pos q.1 (hB_sub_K hq.1)
      have hlos := continuousOn_losProb_prod (β := β) (B := B) (M := M) hR h1_pos (fun q hq => by
        rw [mem_prod, mem_Icc] at hq
        exact lt_of_le_of_lt hq.2.2 (hδsub (hB_sub_ball hq.1)).2)
      have hgain :=
        continuousOn_freeSpacePathGain_prod (c := c) (f := f) (B := B) (M := M) hR h1_pos
      have hIW_pos : ∀ q ∈ B ×ˢ Icc 0 M,
          0 < avgInterference lam R κ P_t G_t G_s c f q.1.1 β μLos σLos μNlos σNlos
            (maxZenithAngle R q.1.1 q.1.2) + W := by
        intro q hq
        have hqK := hB_sub_K hq.1
        have hq_pos := hK_pos q.1 hqK
        have hq_nn := hK_nn q.1 hqK
        have hφ0 := maxZenithAngle_nonneg hR hq_pos hq_nn
        have hφ_lt := maxZenithAngle_lt_arccos_of_lt hR hq_pos hq_nn (hK_lt q.1 hqK)
        have hInn := avgInterference_nonneg
          (μLos := μLos) (σLos := σLos) (μNlos := μNlos) (σNlos := σNlos)
          hlam hR hq_pos hκ (le_of_lt hPt) (le_of_lt hGt) (le_of_lt hGs) (le_of_lt hc)
          (le_of_lt hf) hβ hφ0 (le_of_lt hφ_lt)
        linarith
      have hthresh :
          ContinuousOn
            (fun q : (ℝ × ℝ) × ℝ =>
              excessGainThreshold γ0
                (avgInterference lam R κ P_t G_t G_s c f q.1.1 β μLos σLos μNlos σNlos
                  (maxZenithAngle R q.1.1 q.1.2))
                W P_t G_t G_s c f R q.1.1 q.2)
            (B ×ˢ Icc 0 M) := by
        simp_rw [excessGainThreshold_def]
        refine (continuousOn_const.mul ((hI_cont.comp continuousOn_fst
          (fun q (hq : q ∈ B ×ˢ Icc 0 M) => by
            rw [mem_prod] at hq
            exact hB_sub_K hq.1)).add continuousOn_const)).div
          (continuousOn_const.mul hgain) ?_
        intro q hq
        have hl := freeSpacePathGain_pos hc hf hR (h1_pos q hq) q.2
        positivity
      have hthresh_pos :
          ∀ q ∈ B ×ˢ Icc 0 M,
            0 < excessGainThreshold γ0
              (avgInterference lam R κ P_t G_t G_s c f q.1.1 β μLos σLos μNlos σNlos
                (maxZenithAngle R q.1.1 q.1.2))
              W P_t G_t G_s c f R q.1.1 q.2 := by
        intro q hq
        exact excessGainThreshold_pos hγ (hIW_pos q hq) hPt hGt hGs hc hf hR (h1_pos q hq) q.2
      have hcdf_cont :=
        continuousOn_excessGainCDF hlos hthresh hthresh_pos μLos σLos μNlos σNlos
      have hpdf_cont :
          ContinuousOn (fun q : (ℝ × ℝ) × ℝ => contactAnglePDF N q.2) (B ×ˢ Icc 0 M) := by
        have hpdf : Continuous (contactAnglePDF N) := by
          have hc_fun :
              contactAnglePDF N =
                fun φ => (N / 2) * Real.sin φ * Real.exp (-(N / 2) * (1 - Real.cos φ)) :=
            funext (contactAnglePDF_def N)
          rw [hc_fun]
          fun_prop
        exact hpdf.comp_continuousOn continuousOn_snd
      exact hcdf_cont.mul hpdf_cont
    have hB_nhds : B ∈ nhdsWithin x K := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Metric.closedBall x (δ / 2), Metric.closedBall_mem_nhds x (by linarith), ?_⟩
      intro y hy
      exact ⟨hy.2, hy.1⟩
    exact (hB_cont x ⟨hx, Metric.mem_closedBall_self (by linarith)⟩).mono_of_mem_nhdsWithin
      hB_nhds
  refine ContinuousOn.congr (hF_cont.sub hint_cont) (fun p _ => ?_)
  rw [Pi.sub_apply]
  exact coverageProb_def γ0 N lam R κ P_t G_t G_s c f p.1 W β μLos σLos μNlos σNlos p.2

/-- Continuity of $h \mapsto p_{\mathrm{c}}(h, \psi)$ on any compact altitude interval
$[h_0, h_1] \subset (0, \infty)$ whenever $\psi < \psi_{\mathrm{o}}(R, h)$ (Section III.1). -/
theorem continuousOn_coverageProb_altitude
    {γ0 N lam R κ P_t G_t G_s c f W β μLos σLos μNlos σNlos ψ : ℝ}
    (hγ : 0 < γ0) (hW : 0 < W) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s) (hc : 0 < c) (hf : 0 < f)
    (hR : 0 < R) (hβ : 0 ≤ β)
    {h0 h1 : ℝ} (hh0 : 0 < h0) (hψ0 : 0 ≤ ψ)
    (hψ_lt : ∀ h ∈ Icc h0 h1, ψ < horizonBeamwidth R h) :
    ContinuousOn
      (fun h => coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ)
      (Icc h0 h1) := by
  have hK : IsCompact ((Icc h0 h1) ×ˢ ({ψ} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  have h_prod := continuousOn_coverageProb_prod_of_lt
    (γ0 := γ0) (N := N) (lam := lam) (R := R) (κ := κ) (P_t := P_t) (G_t := G_t) (G_s := G_s)
    (c := c) (f := f) (W := W) (β := β) (μLos := μLos) (σLos := σLos) (μNlos := μNlos)
    (σNlos := σNlos) hγ hW hlam hκ hPt hGt hGs hc hf hR hβ hK
    (fun p hp => lt_of_lt_of_le hh0 hp.1.1)
    (fun p hp => by rw [hp.2]; exact hψ0)
    (fun p hp => by rw [hp.2]; exact hψ_lt p.1 hp.1)
  exact h_prod.comp (continuousOn_id.prodMk continuousOn_const) (fun h hh => ⟨hh, rfl⟩)

/-- Continuity of $\psi \mapsto p_{\mathrm{c}}(h, \psi)$ on any closed beamwidth interval
$[0, \psi_1]$ strictly below the horizon $\psi_{\mathrm{o}}(R, h)$ (Section III.2). -/
theorem continuousOn_coverageProb_beamwidth
    {γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ₁ : ℝ}
    (hγ : 0 < γ0) (hW : 0 < W) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s) (hc : 0 < c) (hf : 0 < f)
    (hR : 0 < R) (hh : 0 < h) (hβ : 0 ≤ β)
    (hψ1_lt : ψ₁ < horizonBeamwidth R h) :
    ContinuousOn
      (fun ψ => coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ)
      (Icc 0 ψ₁) := by
  have hK : IsCompact (({h} : Set ℝ) ×ˢ Icc 0 ψ₁) := isCompact_singleton.prod isCompact_Icc
  have h_prod := continuousOn_coverageProb_prod_of_lt
    (γ0 := γ0) (N := N) (lam := lam) (R := R) (κ := κ) (P_t := P_t) (G_t := G_t) (G_s := G_s)
    (c := c) (f := f) (W := W) (β := β) (μLos := μLos) (σLos := σLos) (μNlos := μNlos)
    (σNlos := σNlos) hγ hW hlam hκ hPt hGt hGs hc hf hR hβ hK
    (fun p hp => by rw [hp.1]; exact hh)
    (fun p hp => hp.2.1)
    (fun p hp => by rw [hp.1]; exact lt_of_le_of_lt hp.2.2 hψ1_lt)
  exact h_prod.comp (continuousOn_const.prodMk continuousOn_id) (fun ψ hψ => ⟨rfl, hψ⟩)

/-- Beamwidth saturation bound: every effective beamwidth $\psi \ge 0$ attains a coverage
probability achieved on the sub-horizon range $[0, \psi_{\mathrm{o}}(R, h)]$, and for every
$\psi \ge \psi_{\mathrm{o}}(R, h)$ the value freezes at `horizonBeamwidth R h`. -/
theorem coverageProb_le_maxOn_subhorizon_of_nonneg
    {γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ₁ ψ ψ_star : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hψ0 : 0 ≤ ψ)
    (hmax : IsMaxOn
      (fun ψ' => coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ')
      (Icc 0 ψ₁) ψ_star)
    (hψ_le : min ψ (horizonBeamwidth R h) ≤ ψ₁) :
    coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ ≤
      coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ_star := by
  by_cases hlt : ψ < horizonBeamwidth R h
  · have hmem : ψ ∈ Icc 0 ψ₁ := ⟨hψ0, by rwa [min_eq_left (le_of_lt hlt)] at hψ_le⟩
    exact hmax hmem
  · have hge : horizonBeamwidth R h ≤ ψ := not_lt.mp hlt
    rw [coverageProb_eq_coverageProb_horizon_of_ge
      γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos hge]
    have hhor_nn : 0 ≤ horizonBeamwidth R h := le_of_lt (horizonBeamwidth_pos hR hh)
    have hmem : horizonBeamwidth R h ∈ Icc 0 ψ₁ :=
      ⟨hhor_nn, by rwa [min_eq_right hge] at hψ_le⟩
    exact hmax hmem

/-! ### Existence of Optimal Altitude, Beamwidth, and Joint Optimum (Equations 14--16) -/

/-- Single-parameter altitude optimization (Equation (14)): for any nonempty compact altitude
interval $[h_0, h_1] \subset (0, \infty)$ and beamwidth $\psi < \psi_{\mathrm{o}}(R, h)$, there
exists an optimal constellation altitude $h^\star \in [h_0, h_1]$ maximizing the uplink coverage
probability $p_{\mathrm{c}}$. -/
theorem exists_optimalAltitude
    {γ0 N lam R κ P_t G_t G_s c f W β μLos σLos μNlos σNlos ψ h0 h1 : ℝ}
    (hγ : 0 < γ0) (hW : 0 < W) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s) (hc : 0 < c) (hf : 0 < f)
    (hR : 0 < R) (hβ : 0 ≤ β)
    (hh0 : 0 < h0) (hh01 : h0 ≤ h1) (hψ0 : 0 ≤ ψ)
    (hψ_lt : ∀ h ∈ Icc h0 h1, ψ < horizonBeamwidth R h) :
    ∃ h_star ∈ Icc h0 h1,
      IsMaxOn
        (fun h => coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ)
        (Icc h0 h1) h_star := by
  have hcont := continuousOn_coverageProb_altitude
    (γ0 := γ0) (N := N) (lam := lam) (R := R) (κ := κ) (P_t := P_t) (G_t := G_t) (G_s := G_s)
    (c := c) (f := f) (W := W) (β := β) (μLos := μLos) (σLos := σLos) (μNlos := μNlos)
    (σNlos := σNlos) hγ hW hlam hκ hPt hGt hGs hc hf hR hβ hh0 hψ0 hψ_lt
  exact isCompact_Icc.exists_isMaxOn ⟨h0, le_rfl, hh01⟩ hcont

/-- Single-parameter beamwidth optimization (Equation (15)): for any fixed altitude $h > 0$ and
closed sub-horizon beamwidth range $[0, \psi_1]$ ($\psi_1 < \psi_{\mathrm{o}}(R, h)$), there
exists an optimal effective beamwidth $\psi^\star \in [0, \psi_1]$ maximizing $p_{\mathrm{c}}$.
(Moreover, by `coverageProb_eq_coverageProb_horizon_of_ge`, any $\psi \ge \psi_{\mathrm{o}}$
saturates at $\psi = \psi_{\mathrm{o}}$.) -/
theorem exists_optimalBeamwidth
    {γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ₁ : ℝ}
    (hγ : 0 < γ0) (hW : 0 < W) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s) (hc : 0 < c) (hf : 0 < f)
    (hR : 0 < R) (hh : 0 < h) (hβ : 0 ≤ β)
    (hψ1_nn : 0 ≤ ψ₁) (hψ1_lt : ψ₁ < horizonBeamwidth R h) :
    ∃ ψ_star ∈ Icc 0 ψ₁,
      IsMaxOn
        (fun ψ => coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ)
        (Icc 0 ψ₁) ψ_star := by
  have hcont := continuousOn_coverageProb_beamwidth
    (γ0 := γ0) (N := N) (lam := lam) (R := R) (κ := κ) (P_t := P_t) (G_t := G_t) (G_s := G_s)
    (c := c) (f := f) (W := W) (β := β) (μLos := μLos) (σLos := σLos) (μNlos := μNlos)
    (σNlos := σNlos) hγ hW hlam hκ hPt hGt hGs hc hf hR hh hβ hψ1_lt
  exact isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hψ1_nn⟩ hcont

/-- Joint altitude and effective beamwidth optimization (Equation (16)): on any nonempty compact
feasible domain $K \subset (0, \infty) \times [0, \infty)$ strictly inside
$\psi < \psi_{\mathrm{o}}(h)$, there exists a jointly optimal configuration
$(h^\star, \psi^\star) \in K$ maximizing the uplink coverage probability
$p_{\mathrm{c}}(h, \psi)$. -/
theorem exists_jointOptimal
    {γ0 N lam R κ P_t G_t G_s c f W β μLos σLos μNlos σNlos : ℝ}
    (hγ : 0 < γ0) (hW : 0 < W) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s) (hc : 0 < c) (hf : 0 < f)
    (hR : 0 < R) (hβ : 0 ≤ β)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hK_ne : K.Nonempty)
    (hK_pos : ∀ p ∈ K, 0 < p.1) (hK_nn : ∀ p ∈ K, 0 ≤ p.2)
    (hK_lt : ∀ p ∈ K, p.2 < horizonBeamwidth R p.1) :
    ∃ p_star ∈ K,
      IsMaxOn
        (fun p : ℝ × ℝ =>
          coverageProb γ0 N lam R κ P_t G_t G_s c f p.1 W β μLos σLos μNlos σNlos p.2)
        K p_star := by
  have hcont := continuousOn_coverageProb_prod_of_lt
    (γ0 := γ0) (N := N) (lam := lam) (R := R) (κ := κ) (P_t := P_t) (G_t := G_t) (G_s := G_s)
    (c := c) (f := f) (W := W) (β := β) (μLos := μLos) (σLos := σLos) (μNlos := μNlos)
    (σNlos := σNlos) hγ hW hlam hκ hPt hGt hGs hc hf hR hβ hK hK_pos hK_nn hK_lt
  exact hK.exists_isMaxOn hK_ne hcont

/-- Joint optimization dominates single-parameter altitude optimization (Section III.3 / Fig. 5):
whenever the single-parameter altitude domain $[h_0, h_1] \times \{\psi_0\}$ lies in $K$, the
jointly optimal coverage probability is at least the altitude-optimized coverage probability. -/
theorem jointOptimal_ge_single_altitude
    {γ0 N lam R κ P_t G_t G_s c f W β μLos σLos μNlos σNlos : ℝ}
    {K : Set (ℝ × ℝ)} {p_star : ℝ × ℝ}
    (hp : IsMaxOn
      (fun p : ℝ × ℝ =>
        coverageProb γ0 N lam R κ P_t G_t G_s c f p.1 W β μLos σLos μNlos σNlos p.2)
      K p_star)
    {h_alt ψ_0 : ℝ} (hmem : (h_alt, ψ_0) ∈ K) :
    coverageProb γ0 N lam R κ P_t G_t G_s c f h_alt W β μLos σLos μNlos σNlos ψ_0 ≤
      coverageProb γ0 N lam R κ P_t G_t G_s c f p_star.1 W β μLos σLos μNlos σNlos p_star.2 :=
  hp hmem

/-- Joint optimization dominates single-parameter beamwidth optimization (Section III.3 / Fig. 5):
whenever $\{h_0\} \times [0, \psi_1] \subseteq K$, the jointly optimal coverage probability is at
least the beamwidth-optimized coverage probability. -/
theorem jointOptimal_ge_single_beamwidth
    {γ0 N lam R κ P_t G_t G_s c f W β μLos σLos μNlos σNlos : ℝ}
    {K : Set (ℝ × ℝ)} {p_star : ℝ × ℝ}
    (hp : IsMaxOn
      (fun p : ℝ × ℝ =>
        coverageProb γ0 N lam R κ P_t G_t G_s c f p.1 W β μLos σLos μNlos σNlos p.2)
      K p_star)
    {h_0 ψ_bw : ℝ} (hmem : (h_0, ψ_bw) ∈ K) :
    coverageProb γ0 N lam R κ P_t G_t G_s c f h_0 W β μLos σLos μNlos σNlos ψ_bw ≤
      coverageProb γ0 N lam R κ P_t G_t G_s c f p_star.1 W β μLos σLos μNlos σNlos p_star.2 :=
  hp hmem

/-! ### Monotonicity in SINR Threshold -/

/-- Excess-gain CDF $F_\zeta(x)$ is monotone in $x > 0$ when $p_{\mathrm{LoS}} \in [0, 1]$ and
$\sigma_{\mathrm{LoS}}, \sigma_{\mathrm{NLoS}} > 0$. -/
lemma excessGainCDF_mono
    {pLos : ℝ} (hp0 : 0 ≤ pLos) (hp1 : pLos ≤ 1)
    {μLos σLos μNlos σNlos x₁ x₂ : ℝ}
    (hσLos : 0 < σLos) (hσNlos : 0 < σNlos)
    (hx1 : 0 < x₁) (hx12 : x₁ ≤ x₂) :
    excessGainCDF pLos μLos σLos μNlos σNlos x₁ ≤
      excessGainCDF pLos μLos σLos μNlos σNlos x₂ := by
  rw [excessGainCDF_def, excessGainCDF_def]
  have hlog : Real.logb 10 x₁ ≤ Real.logb 10 x₂ :=
    Real.logb_le_logb_of_le (by norm_num) hx1 hx12
  have hden1 : 0 < Real.sqrt 2 * σLos := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσLos
  have hden2 : 0 < Real.sqrt 2 * σNlos := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσNlos
  have he1 :
      TauCeti.Real.erf ((10 * Real.logb 10 x₁ + μLos) / (Real.sqrt 2 * σLos)) ≤
        TauCeti.Real.erf ((10 * Real.logb 10 x₂ + μLos) / (Real.sqrt 2 * σLos)) := by
    refine TauCeti.Real.strictMono_erf.monotone ?_
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden1)
  have he2 :
      TauCeti.Real.erf ((10 * Real.logb 10 x₁ + μNlos) / (Real.sqrt 2 * σNlos)) ≤
        TauCeti.Real.erf ((10 * Real.logb 10 x₂ + μNlos) / (Real.sqrt 2 * σNlos)) := by
    refine TauCeti.Real.strictMono_erf.monotone ?_
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden2)
  have hm1 :
      (pLos / 2) * TauCeti.Real.erf ((10 * Real.logb 10 x₁ + μLos) / (Real.sqrt 2 * σLos)) ≤
        (pLos / 2) * TauCeti.Real.erf ((10 * Real.logb 10 x₂ + μLos) / (Real.sqrt 2 * σLos)) :=
    mul_le_mul_of_nonneg_left he1 (by linarith)
  have hm2 :
      ((1 - pLos) / 2) *
          TauCeti.Real.erf ((10 * Real.logb 10 x₁ + μNlos) / (Real.sqrt 2 * σNlos)) ≤
        ((1 - pLos) / 2) *
          TauCeti.Real.erf ((10 * Real.logb 10 x₂ + μNlos) / (Real.sqrt 2 * σNlos)) :=
    mul_le_mul_of_nonneg_left he2 (by linarith)
  linarith

/-- Coverage probability $p_{\mathrm{c}}(\gamma_{\mathrm{o}})$ is antitone in the target SINR
threshold $\gamma_{\mathrm{o}} > 0$. -/
theorem coverageProb_antitone_gamma
    {γ₁ γ₂ N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ : ℝ}
    (hγ1 : 0 < γ₁) (hγ12 : γ₁ ≤ γ₂) (hW : 0 < W) (hN : 0 ≤ N) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s)
    (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h) (hβ : 0 ≤ β)
    (hσLos : 0 < σLos) (hσNlos : 0 < σNlos)
    (hψ0 : 0 ≤ ψ) (hψ_lt : ψ < horizonBeamwidth R h) :
    coverageProb γ₂ N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ ≤
      coverageProb γ₁ N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ := by
  have hγ2 : 0 < γ₂ := lt_of_lt_of_le hγ1 hγ12
  rw [coverageProb_def, coverageProb_def]
  set φ_m := maxZenithAngle R h ψ
  set Ibar := avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos φ_m
  have hφ0 : 0 ≤ φ_m := maxZenithAngle_nonneg hR hh hψ0
  have hφ_lt : φ_m < Real.arccos (orbitRatio R h) :=
    maxZenithAngle_lt_arccos_of_lt hR hh hψ0 hψ_lt
  have hIbar_nn : 0 ≤ Ibar :=
    avgInterference_nonneg hlam hR hh hκ (le_of_lt hPt) (le_of_lt hGt) (le_of_lt hGs)
      (le_of_lt hc) (le_of_lt hf) hβ hφ0 (le_of_lt hφ_lt)
  have hIW : 0 < Ibar + W := by linarith
  have hint1 := intervalIntegrable_coverageIntegrand
    (γ0 := γ₁) (N := N) (Ibar := Ibar) (W := W) (P_t := P_t) (G_t := G_t) (G_s := G_s)
    (c := c) (f := f) (R := R) (h := h) (β := β) (μLos := μLos) (σLos := σLos)
    (μNlos := μNlos) (σNlos := σNlos) hγ1 hIW hPt hGt hGs hc hf hR hh hφ0 hφ_lt
  have hint2 := intervalIntegrable_coverageIntegrand
    (γ0 := γ₂) (N := N) (Ibar := Ibar) (W := W) (P_t := P_t) (G_t := G_t) (G_s := G_s)
    (c := c) (f := f) (R := R) (h := h) (β := β) (μLos := μLos) (σLos := σLos)
    (μNlos := μNlos) (σNlos := σNlos) hγ2 hIW hPt hGt hGs hc hf hR hh hφ0 hφ_lt
  have hint_le :
      (∫ φ in (0 : ℝ)..φ_m,
        excessGainCDF (losProb β R h φ) μLos σLos μNlos σNlos
            (excessGainThreshold γ₁ Ibar W P_t G_t G_s c f R h φ) *
          contactAnglePDF N φ) ≤
      ∫ φ in (0 : ℝ)..φ_m,
        excessGainCDF (losProb β R h φ) μLos σLos μNlos σNlos
            (excessGainThreshold γ₂ Ibar W P_t G_t G_s c f R h φ) *
          contactAnglePDF N φ := by
    refine intervalIntegral.integral_mono_on hφ0 hint1 hint2 (fun φ hφ => ?_)
    have hp0 : 0 ≤ losProb β R h φ := le_of_lt (losProb_pos β R h φ)
    have hp1 : losProb β R h φ ≤ 1 := losProb_le_one hβ hR hh hφ.1 (lt_of_le_of_lt hφ.2 hφ_lt)
    have hα := orbitRatio_pos hR hh
    have harccos_le : Real.arccos (orbitRatio R h) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (le_of_lt hα)
    have hpdf_nn : 0 ≤ contactAnglePDF N φ :=
      contactAnglePDF_nonneg hN hφ.1 (by linarith [hφ.2, hφ_lt, Real.pi_pos])
    have hx1_pos : 0 < excessGainThreshold γ₁ Ibar W P_t G_t G_s c f R h φ :=
      excessGainThreshold_pos hγ1 hIW hPt hGt hGs hc hf hR hh φ
    have hx12 :
        excessGainThreshold γ₁ Ibar W P_t G_t G_s c f R h φ ≤
          excessGainThreshold γ₂ Ibar W P_t G_t G_s c f R h φ := by
      rw [excessGainThreshold_def, excessGainThreshold_def]
      have hl := freeSpacePathGain_pos hc hf hR hh φ
      have hden : 0 < P_t * G_t * G_s * freeSpacePathGain c f R h φ := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγ12 (le_of_lt hIW))
        (le_of_lt hden)
    exact mul_le_mul_of_nonneg_right
      (excessGainCDF_mono hp0 hp1 hσLos hσNlos hx1_pos hx12) hpdf_nn
  linarith

/-! ### Walker Constellation Latitude Window and Table I Realization (Section IV) -/

/-- Spherical triangle inequality on $S^2$ (used for Walker constellations in Section IV):
for any ground user $u \in S^2$ in `effectiveFootprint R h ψ s`, the latitude difference
$|\arcsin(u_z) - \arcsin(s_z)|$ is bounded above by `maxZenithAngle R h ψ`. -/
theorem abs_latitude_sub_le_maxZenithAngle {R h ψ : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hψ0 : 0 ≤ ψ)
    {s u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu_mem : u ∈ effectiveFootprint R h ψ s) :
    |Real.arcsin ((u : EuclideanSpace ℝ (Fin 3)) 2) -
        Real.arcsin ((s : EuclideanSpace ℝ (Fin 3)) 2)| ≤
      maxZenithAngle R h ψ := by
  have hs_norm : ‖(s : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp s.2
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hs_z_abs : |(s : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := by
    have hle := PiLp.norm_apply_le (s : EuclideanSpace ℝ (Fin 3)) 2
    rw [Real.norm_eq_abs, hs_norm] at hle
    exact hle
  have hu_z_abs : |(u : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := by
    have hle := PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin 3)) 2
    rw [Real.norm_eq_abs, hu_norm] at hle
    exact hle
  set lat_s := Real.arcsin ((s : EuclideanSpace ℝ (Fin 3)) 2)
  set lat_u := Real.arcsin ((u : EuclideanSpace ℝ (Fin 3)) 2)
  have hlat_s_le : |lat_s| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hlat_u_le : |lat_u| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hsin_s : Real.sin lat_s = (s : EuclideanSpace ℝ (Fin 3)) 2 :=
    Real.sin_arcsin (neg_le_of_abs_le hs_z_abs) (le_of_abs_le hs_z_abs)
  have hsin_u : Real.sin lat_u = (u : EuclideanSpace ℝ (Fin 3)) 2 :=
    Real.sin_arcsin (neg_le_of_abs_le hu_z_abs) (le_of_abs_le hu_z_abs)
  have hcos_s : Real.cos lat_s = √(1 - ((s : EuclideanSpace ℝ (Fin 3)) 2) ^ 2) :=
    Real.cos_arcsin _
  have hcos_u : Real.cos lat_u = √(1 - ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ 2) :=
    Real.cos_arcsin _
  have hinner_ge : Real.cos (maxZenithAngle R h ψ) ≤
      inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (s : EuclideanSpace ℝ (Fin 3)) :=
    mem_effectiveFootprint_iff.mp hu_mem
  have hinner_split :
      inner ℝ (u : EuclideanSpace ℝ (Fin 3)) (s : EuclideanSpace ℝ (Fin 3)) =
        ((u : EuclideanSpace ℝ (Fin 3)) 0 * (s : EuclideanSpace ℝ (Fin 3)) 0 +
          (u : EuclideanSpace ℝ (Fin 3)) 1 * (s : EuclideanSpace ℝ (Fin 3)) 1) +
        (u : EuclideanSpace ℝ (Fin 3)) 2 * (s : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hsq_u :
      ((u : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 + ((u : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 =
        1 - ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by
    have hnorm2 : ‖(u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm2
    simp only [Real.norm_eq_abs, sq_abs] at hnorm2
    linarith
  have hsq_s :
      ((s : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 + ((s : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 =
        1 - ((s : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 := by
    have hnorm2 : ‖(s : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hs_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm2
    simp only [Real.norm_eq_abs, sq_abs] at hnorm2
    linarith
  have hxy_le :
      (u : EuclideanSpace ℝ (Fin 3)) 0 * (s : EuclideanSpace ℝ (Fin 3)) 0 +
        (u : EuclideanSpace ℝ (Fin 3)) 1 * (s : EuclideanSpace ℝ (Fin 3)) 1 ≤
        Real.cos lat_u * Real.cos lat_s := by
    rw [hcos_u, hcos_s]
    have hcs :
        ((u : EuclideanSpace ℝ (Fin 3)) 0 * (s : EuclideanSpace ℝ (Fin 3)) 0 +
          (u : EuclideanSpace ℝ (Fin 3)) 1 * (s : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 ≤
          (1 - ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ 2) *
            (1 - ((s : EuclideanSpace ℝ (Fin 3)) 2) ^ 2) := by
      rw [← hsq_u, ← hsq_s]
      nlinarith [sq_nonneg ((u : EuclideanSpace ℝ (Fin 3)) 0 * (s : EuclideanSpace ℝ (Fin 3)) 1 -
        (u : EuclideanSpace ℝ (Fin 3)) 1 * (s : EuclideanSpace ℝ (Fin 3)) 0)]
    have hnn : 0 ≤ √(1 - ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ 2) *
        √(1 - ((s : EuclideanSpace ℝ (Fin 3)) 2) ^ 2) := by positivity
    calc (u : EuclideanSpace ℝ (Fin 3)) 0 * (s : EuclideanSpace ℝ (Fin 3)) 0 +
          (u : EuclideanSpace ℝ (Fin 3)) 1 * (s : EuclideanSpace ℝ (Fin 3)) 1
        ≤ √(((u : EuclideanSpace ℝ (Fin 3)) 0 * (s : EuclideanSpace ℝ (Fin 3)) 0 +
            (u : EuclideanSpace ℝ (Fin 3)) 1 * (s : EuclideanSpace ℝ (Fin 3)) 1) ^ 2) :=
          Real.le_sqrt_of_sq_le le_rfl
      _ ≤ √((1 - ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ 2) *
            (1 - ((s : EuclideanSpace ℝ (Fin 3)) 2) ^ 2)) :=
          Real.sqrt_le_sqrt hcs
      _ = √(1 - ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ 2) *
            √(1 - ((s : EuclideanSpace ℝ (Fin 3)) 2) ^ 2) := by
          rw [Real.sqrt_mul (by nlinarith [abs_le.mp hu_z_abs])]
  have hcos_diff_ge : Real.cos (maxZenithAngle R h ψ) ≤ Real.cos (lat_u - lat_s) := by
    rw [Real.cos_sub, hsin_u, hsin_s]
    linarith
  have hφ0 : 0 ≤ maxZenithAngle R h ψ := maxZenithAngle_nonneg hR hh hψ0
  have hφπ : maxZenithAngle R h ψ ≤ Real.pi := by
    linarith [maxZenithAngle_lt_pi_div_two hR hh hψ0, Real.pi_pos]
  rw [← Real.cos_abs (lat_u - lat_s)] at hcos_diff_ge
  by_cases hpi : |lat_u - lat_s| ≤ Real.pi
  · by_contra hgt
    push Not at hgt
    have hstrict := Real.strictAntiOn_cos ⟨hφ0, hφπ⟩ ⟨abs_nonneg _, hpi⟩ hgt
    linarith
  · push Not at hpi
    exfalso
    have h_sum : |lat_u| + |lat_s| ≤ Real.pi := by linarith
    have h_tri : |lat_u - lat_s| ≤ |lat_u| + |lat_s| := abs_sub _ _
    linarith

/-- Ground-user latitude window $[-i - \varphi_{\mathrm{m}}, i + \varphi_{\mathrm{m}}]$ for
Walker-delta / Walker-star constellations of orbital inclination $i$ (Section IV): for any
sub-satellite point $s \in S^2$ on a circular orbit of inclination $i$ (i.e. $s_z = \sin i \sin \nu$
for orbital phase $\nu$) and any ground user $u \in S^2$ inside `effectiveFootprint R h ψ s`, the
user's latitude $\arcsin(u_z)$ lies in $[-i - \varphi_{\mathrm{m}}, i + \varphi_{\mathrm{m}}]$. -/
theorem walker_latitude_window_bound (i ν R h ψ : ℝ)
    (hi0 : 0 ≤ i) (hiπ : i ≤ Real.pi / 2)
    (hR : 0 < R) (hh : 0 < h) (hψ0 : 0 ≤ ψ)
    {s u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hs_z : (s : EuclideanSpace ℝ (Fin 3)) 2 = Real.sin i * Real.sin ν)
    (hu_mem : u ∈ effectiveFootprint R h ψ s) :
    Real.arcsin ((u : EuclideanSpace ℝ (Fin 3)) 2) ∈
      Icc (-i - maxZenithAngle R h ψ) (i + maxZenithAngle R h ψ) := by
  have hlat_diff := abs_latitude_sub_le_maxZenithAngle hR hh hψ0 hu_mem
  have hs_abs : |(s : EuclideanSpace ℝ (Fin 3)) 2| ≤ Real.sin i := by
    have hsin_i : 0 ≤ Real.sin i :=
      Real.sin_nonneg_of_nonneg_of_le_pi hi0 (by linarith [Real.pi_pos])
    rw [hs_z, abs_mul, abs_of_nonneg hsin_i]
    exact mul_le_of_le_one_right hsin_i (Real.abs_sin_le_one ν)
  have hlat_s : |Real.arcsin ((s : EuclideanSpace ℝ (Fin 3)) 2)| ≤ i := by
    rw [abs_le]
    have h1 : Real.arcsin ((s : EuclideanSpace ℝ (Fin 3)) 2) ≤ i := by
      calc Real.arcsin ((s : EuclideanSpace ℝ (Fin 3)) 2) ≤ Real.arcsin (Real.sin i) :=
            Real.arcsin_le_arcsin (le_of_abs_le hs_abs)
        _ = i := Real.arcsin_sin (by linarith) hiπ
    have h2 : -i ≤ Real.arcsin ((s : EuclideanSpace ℝ (Fin 3)) 2) := by
      have hneg := neg_le_of_abs_le hs_abs
      have hle := Real.arcsin_le_arcsin hneg
      rw [Real.arcsin_neg, Real.arcsin_sin (by linarith) hiπ] at hle
      exact hle
    exact ⟨h2, h1⟩
  rw [abs_le] at hlat_diff hlat_s
  exact ⟨by linarith, by linarith⟩

/-- Joint non-vacuity check on the concrete baseline satellite network from Table I and Section
IV: $R_\oplus = 6371\,\mathrm{km}$,
$f = 2\,\mathrm{GHz}$, $P_{\mathrm{t}} = 23\,\mathrm{dB}$, $G_{\mathrm{t}} = G_{\mathrm{s}} =
0\,\mathrm{dB}$, $\gamma_{\mathrm{o}} = -20\,\mathrm{dB}$, $\beta = 2.3$, $\mu_{\mathrm{LoS}} = 0$,
$\mu_{\mathrm{NLoS}} = 12$, $\sigma_{\mathrm{LoS}} = 2.8$, $\sigma_{\mathrm{NLoS}} = 9$,
$N = 1000$, jointly satisfying all hypotheses of `exists_jointOptimal`, `coverageProb_nonneg`,
and `coverageProb_le_one`. -/
theorem tableI_joint_realization :
    let R : ℝ := 6371000
    let c : ℝ := 299792458
    let f : ℝ := 2000000000
    let P_t : ℝ := (10 : ℝ) ^ ((23 : ℝ) / 10)
    let G_t : ℝ := 1
    let G_s : ℝ := 1
    let γ0 : ℝ := (10 : ℝ) ^ ((-20 : ℝ) / 10)
    let β : ℝ := 2.3
    let μLos : ℝ := 0
    let μNlos : ℝ := 12
    let σLos : ℝ := 2.8
    let σNlos : ℝ := 9
    let N : ℝ := 1000
    let lam : ℝ := 4e-8
    let κ : ℝ := 1
    let W : ℝ := 1e-13
    let h_nom : ℝ := 500000
    let ψ_nom : ℝ := Real.pi / 4
    0 < γ0 ∧ 0 < W ∧ 0 ≤ lam ∧ 0 ≤ κ ∧ 0 < P_t ∧ 0 < G_t ∧ 0 < G_s ∧
      0 < c ∧ 0 < f ∧ 0 < R ∧ 0 ≤ β ∧ 0 < h_nom ∧ 0 ≤ ψ_nom ∧
      ψ_nom < horizonBeamwidth R h_nom ∧
      0 ≤ coverageProb γ0 N lam R κ P_t G_t G_s c f h_nom W β μLos σLos μNlos σNlos ψ_nom ∧
      coverageProb γ0 N lam R κ P_t G_t G_s c f h_nom W β μLos σLos μNlos σNlos ψ_nom ≤ 1 := by
  dsimp only
  have hR : (0 : ℝ) < 6371000 := by norm_num
  have hc : (0 : ℝ) < 299792458 := by norm_num
  have hf : (0 : ℝ) < 2000000000 := by norm_num
  have hPt : (0 : ℝ) < (10 : ℝ) ^ ((23 : ℝ) / 10) := Real.rpow_pos_of_pos (by norm_num) _
  have hGt : (0 : ℝ) < 1 := by norm_num
  have hGs : (0 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < (10 : ℝ) ^ ((-20 : ℝ) / 10) := Real.rpow_pos_of_pos (by norm_num) _
  have hW : (0 : ℝ) < 1e-13 := by norm_num
  have hN : (0 : ℝ) ≤ 1000 := by norm_num
  have hNpos : (0 : ℝ) < 1000 := by norm_num
  have hlam : (0 : ℝ) ≤ 4e-8 := by norm_num
  have hκ : (0 : ℝ) ≤ 1 := by norm_num
  have hβ : (0 : ℝ) ≤ 2.3 := by norm_num
  have hh : (0 : ℝ) < 500000 := by norm_num
  have hψ0 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have hα_gt : Real.sin (Real.pi / 8) < orbitRatio 6371000 500000 := by
    have hsin_lt : Real.sin (Real.pi / 8) < 1 / 2 := by
      have h1 : Real.pi / 8 < Real.pi / 6 := by linarith [Real.pi_pos]
      rw [← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
    have horb_gt : (1 / 2 : ℝ) < orbitRatio 6371000 500000 := by
      rw [orbitRatio_def]
      norm_num
    linarith
  have hψ_lt : Real.pi / 4 < horizonBeamwidth 6371000 500000 := by
    rw [horizonBeamwidth_def]
    have harc_gt : Real.pi / 8 < Real.arcsin (orbitRatio 6371000 500000) := by
      have heq : Real.pi / 8 = Real.arcsin (Real.sin (Real.pi / 8)) :=
        (Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).symm
      rw [heq]
      refine Real.strictMonoOn_arcsin ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
        ⟨by linarith [orbitRatio_pos hR hh], le_of_lt (orbitRatio_lt_one hR hh)⟩ hα_gt
    linarith
  refine ⟨hγ, hW, hlam, hκ, hPt, hGt, hGs, hc, hf, hR, hβ, hh, hψ0, hψ_lt, ?_, ?_⟩
  · exact coverageProb_nonneg hγ hW hN hlam hκ hPt hGt hGs hc hf hR hh hβ hψ0 hψ_lt
  · exact coverageProb_le_one hγ hW hNpos hlam hκ hPt hGt hGs hc hf hR hh hβ hψ0 hψ_lt

end Papers.arxiv_2110_06649
