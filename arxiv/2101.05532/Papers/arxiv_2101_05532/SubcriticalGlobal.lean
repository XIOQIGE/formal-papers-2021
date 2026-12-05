module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2101_05532.SubcriticalLyapunov

/-!
# Subcritical Global Convergence to $P_0$

Local and global asymptotic stability of $P_0 = (\widehat{s}, \widehat{c})$ in `firstQuadrant`
and on the open upper first-quadrant octant of `poincareSphere` across the entire generic
subcritical regime ($k_0 \ge 0$, $k_{-1} \ge 0$, $k_0 < k_2 e_T$).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.isLocallyAsymptoticallyStable_stationaryPt_subcritical`,
  `Papers.arxiv_2101_05532.ReactionRates.tendsto_stationaryPt_of_firstQuadrant`,
  `Papers.arxiv_2101_05532.ReactionRates.isGloballyAsymptoticallyStableIn_firstQuadrant`,
  `Papers.arxiv_2101_05532.ReactionRates.tendsto_stationaryPt_of_sphereField`.

## Source correspondence

* `openMM1.tex` §6, Proposition `` (lines 719--721) and Appendix B proof
  (lines 1023--1025): global attractivity of $P_0$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function MeasureTheory Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

namespace ReactionRates

/-! ### 3. Global Convergence of First-Quadrant Trajectories to $P_0$ -/

/-- Local asymptotic stability of `r.stationaryPt` across the entire generic subcritical regime
($k_0 \ge 0$, $k_{-1} \ge 0$, $k_0 < k_2 e_T$). -/
theorem isLocallyAsymptoticallyStable_stationaryPt_subcritical {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) :
    ODE.IsLocallyAsymptoticallyStable r.field r.stationaryPt := by
  obtain ⟨hk1, hk2, _, _, hs_nn, _, he_pos⟩ := r.subcritical_pos hr hgen hcap
  have hkm1 : 0 ≤ r.km1 := (isNonneg_iff.mp hr).2.2.2.2
  let J := r.jacobianAt r.stationaryPt.1 r.stationaryPt.2
  have htr : J.trace < 0 := by
    dsimp [J]; rw [trace_jacobianAt]; nlinarith [mul_pos hk1 he_pos, mul_nonneg hk1.le hs_nn]
  have hdet : 0 < J.det := by
    dsimp [J]; rw [det_jacobianAt]; exact mul_pos (mul_pos hk1 hk2) he_pos
  have hf0 : r.field r.stationaryPt = 0 :=
    mem_stationarySet_iff_field.mp (by rw [stationarySet_eq_singleton_of_isGeneric hgen]; rfl)
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hf0
    (r.hasFDerivAt_field_prodMatrixCLM r.stationaryPt) htr hdet

private lemma pos_and_lb_of_ge_affine_Icc {y y' : ℝ → ℝ} {a b μ δ : ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hy : ContinuousOn y (Icc a b))
    (hyd : ∀ t ∈ Ico a b, HasDerivWithinAt y (y' t) (Ici t) t)
    (hge : ∀ t ∈ Ico a b, -μ * y t + δ ≤ y' t) (hya : 0 ≤ y a) :
    (a < b → 0 < y b) ∧ (a ≤ b → 0 < y a → min (y a) (δ / μ) ≤ y b) := by
  have haff : a ≤ b → y a * Real.exp (-μ * (b - a)) +
      (δ / μ) * (1 - Real.exp (-μ * (b - a))) ≤ y b := fun hab ↦ by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun u ↦ δ / μ - y u) (V' := fun u ↦ -y' u) (lam := μ)
      (continuousOn_const.sub hy)
      (fun u hu ↦
        ((hasDerivWithinAt_const u (Ici u) (δ / μ)).sub (hyd u hu)).congr_deriv (by ring))
      (fun u hu ↦ by have : -μ * (δ / μ - y u) = -δ + μ * y u := by field_simp [hμ.ne']; ring
                     linarith [hge u hu]) ⟨hab, le_rfl⟩
    rw [← neg_mul] at hle; linarith
  refine ⟨fun hab ↦ ?_, fun hab hpos ↦ ?_⟩
  · have hbd := haff hab.le
    have hexp_lt : Real.exp (-μ * (b - a)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [sub_pos.mpr hab])
    linarith [mul_nonneg hya (Real.exp_pos (-μ * (b - a))).le,
      mul_pos (div_pos hδ hμ) (sub_pos.mpr hexp_lt)]
  · have hbd := haff hab
    set θ := Real.exp (-μ * (b - a))
    have hθ0 : 0 ≤ θ := (Real.exp_pos _).le
    have hθ1 : θ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hab])
    let m := min (y a) (δ / μ)
    have hcomb : m = m * θ + m * (1 - θ) := by ring
    nlinarith [min_le_left (y a) (δ / μ), min_le_right (y a) (δ / μ),
      mul_le_mul_of_nonneg_right (min_le_left (y a) (δ / μ)) hθ0,
      mul_le_mul_of_nonneg_right (min_le_right (y a) (δ / μ)) (sub_nonneg.mpr hθ1)]

private lemma uc_of_sol_in_compact {r : ReactionRates} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hxK : ∀ t ∈ Ici a, x t ∈ K) :
    UniformContinuousOn x (Ici a) := by
  obtain ⟨M, hM⟩ := (hK.image r.contDiff_field.continuous).isBounded.exists_norm_le
  exact (LipschitzOnWith.of_dist_le_mul (K := ⟨max M 0, le_max_right _ _⟩) fun s hs t ht ↦ by
    rw [dist_eq_norm, Real.dist_eq, ← Real.norm_eq_abs]
    exact (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (hx.hasDerivWithinAt (ha.trans hu)).mono (Ici_subset_Ici.mpr ha))
      (fun u hu ↦ (hM _ ⟨x u, hxK u hu, rfl⟩).trans (le_max_left M 0)) ht hs).uniformContinuousOn

private lemma tendsto_zero_k0_eq_zero {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k0 < r.k2 * r.eT) (hk0 : r.k0 = 0) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ firstQuadrant)
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) :
    Tendsto x atTop (𝓝 r.stationaryPt) := by
  obtain ⟨hk1, hk2, heT, _, _, _, _⟩ := r.subcritical_pos hr hgen hcap
  have hx0_eq : ODE.IsGlobalForwardODESol r.field univ (x 0) x := by rwa [hx.apply_zero]
  have hQ : ∀ t ≥ 0, 0 ≤ (x t).1 ∧ 0 ≤ (x t).2 := fun t ht ↦
    mem_firstQuadrant_iff.mp (r.isPositivelyInvariant_firstQuadrant hr x hx0_eq
      (by rwa [hx.apply_zero]) t ht)
  have hsum_le : ∀ t ≥ 0, (x t).1 + (x t).2 ≤ x₀.1 + x₀.2 := fun t ht ↦ by
    simpa [hk0] using
      r.sum_le_add_k0_mul_of_isLocalForwardODESol hr hx₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩
  let K : Set (ℝ × ℝ) := Icc 0 (x₀.1 + x₀.2) ×ˢ Icc 0 (x₀.1 + x₀.2)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hxK : ∀ t ∈ Ici (0 : ℝ), x t ∈ K := fun t ht ↦
    ⟨⟨(hQ t ht).1, by linarith [(hQ t ht).2, hsum_le t ht]⟩,
     ⟨(hQ t ht).2, by linarith [(hQ t ht).1, hsum_le t ht]⟩⟩
  have hx_uc := uc_of_sol_in_compact le_rfl hx hK hxK
  let g : ℝ → ℝ := fun t ↦ (x t).1 + (x t).2
  have hg_cont : ContinuousOn g (Ici 0) := hx.continuousOn.fst.add hx.continuousOn.snd
  have hs_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun u ↦ (x u).1)
      (r.sDot (x t).1 (x t).2) (Ici t) t := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)).congr_deriv (by simp [field_apply])
  have hc_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun u ↦ (x u).2)
      (r.cDot (x t).1 (x t).2) (Ici t) t := fun t ht ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)).congr_deriv (by simp [field_apply])
  have hg_deriv : ∀ t ≥ 0, HasDerivWithinAt g (-r.k2 * (x t).2) (Ici t) t := fun t ht ↦
    ((hs_deriv t ht).add (hc_deriv t ht)).congr_deriv (by rw [r.sDot_add_cDot, hk0]; ring)
  have hg_anti : AntitoneOn g (Ici 0) := fun a ha b _ hab ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hg_cont.mono (Ici_subset_Ici.mpr ha)) (fun u hu ↦ hg_deriv u (le_trans ha hu))
      (fun u hu ↦ by
        simpa using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk2.le)
          (hQ u (le_trans ha hu)).2) hab
  have hg_lim := tendsto_sInf_of_antitoneOn hg_anti
    ⟨0, fun _ ⟨t, ht, hgt⟩ ↦ hgt ▸ add_nonneg (hQ t ht).1 (hQ t ht).2⟩
  set L := sInf (g '' Ici 0)
  have hk2c_uc : UniformContinuousOn (fun t ↦ -r.k2 * (x t).2) (Ici 0) :=
    (hK.uniformContinuousOn_of_continuous
      ((continuous_const.mul continuous_snd).continuousOn)).comp hx_uc hxK
  have hk2c_lim := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hg_cont hg_lim
    hg_deriv hk2c_uc
  have hc_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 0) := by
    simpa [hk2.ne'] using hk2c_lim.const_mul (-r.k2)⁻¹
  have hs_lim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 L) := by simpa [g] using hg_lim.sub hc_lim
  have hsDot_uc : UniformContinuousOn (fun t ↦ r.sDot (x t).1 (x t).2) (Ici 0) := by
    simpa [Function.comp_def, field_apply] using
      (hK.uniformContinuousOn_of_continuous r.contDiff_field.continuous.fst.continuousOn).comp
        hx_uc hxK
  have hs'_zero := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
    hx.continuousOn.fst hs_lim hs_deriv hsDot_uc
  have hsDot_lim : Tendsto (fun t ↦ r.sDot (x t).1 (x t).2) atTop (𝓝 (r.sDot L 0)) := by
    simpa [Function.comp_def, field_apply] using
      (r.contDiff_field.continuous.fst.tendsto (L, 0)).comp (hs_lim.prodMk_nhds hc_lim)
  have hL0 : r.sDot L 0 = 0 := tendsto_nhds_unique hsDot_lim hs'_zero
  rw [sDot_apply, hk0] at hL0
  have hL : L = 0 := by nlinarith [mul_pos hk1 heT]
  have hstat0 : r.stationaryPt = (0, 0) := by
    ext <;> simp [stationaryPt_fst, stationaryPt_snd, hk0]
  rw [hstat0, ← hL]; exact hs_lim.prodMk_nhds (hL ▸ hc_lim)

private lemma tendsto_stationaryPt_k0_pos {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) (hk0 : 0 < r.k0) {x₀ : ℝ × ℝ}
    (hx₀ : x₀ ∈ firstQuadrant) {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) :
    Tendsto x atTop (𝓝 r.stationaryPt) := by
  obtain ⟨hk1, hk2, heT, hsum, _, _, heStar⟩ := r.subcritical_pos hr hgen hcap
  have hkm1 : 0 ≤ r.km1 := (isNonneg_iff.mp hr).2.2.2.2
  obtain ⟨T₀, hT₀, hstrip⟩ := r.exists_time_mem_invariantStrip hr hsum heT hx₀ hx
  have hs_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun u ↦ (x u).1)
      (r.sDot (x t).1 (x t).2) (Ici t) t := fun t ht ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)).congr_deriv (by simp [field_apply])
  have hc_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun u ↦ (x u).2)
      (r.cDot (x t).1 (x t).2) (Ici t) t := fun t ht ↦
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt_Ici ht)).congr_deriv (by simp [field_apply])
  have hs_ge_aff : ∀ t ≥ T₀, -(r.k1 * r.eT) * (x t).1 + r.k0 ≤ r.sDot (x t).1 (x t).2 :=
    fun t ht ↦ by
      obtain ⟨hs0, hc0, _⟩ := mem_invariantStrip_iff.mp (hstrip t ht)
      rw [sDot_apply]; nlinarith [mul_nonneg hk1.le (mul_nonneg hc0 hs0), mul_nonneg hkm1 hc0]
  have hs_pos_T₀ : ∀ t > T₀, 0 < (x t).1 := fun t ht ↦
    (pos_and_lb_of_ge_affine_Icc (mul_pos hk1 heT) hk0
      (hx.continuousOn.fst.mono (fun u hu ↦ hT₀.trans hu.1))
      (fun u hu ↦ hs_deriv u (hT₀.trans hu.1)) (fun u hu ↦ hs_ge_aff u hu.1)
      (mem_invariantStrip_iff.mp (hstrip T₀ le_rfl)).1).1 ht
  let T_h := T₀ + 1 / 2; let T₁ := T₀ + 1
  have hTh_0 : 0 ≤ T_h := by dsimp [T_h]; linarith
  have hT₁_0 : 0 ≤ T₁ := by dsimp [T₁]; linarith
  have hs_Th : 0 < (x T_h).1 := hs_pos_T₀ T_h (by dsimp [T_h]; linarith)
  have hs_T₁ : 0 < (x T₁).1 := hs_pos_T₀ T₁ (by dsimp [T₁]; linarith)
  have hs_lb_T : ∀ {T}, T₀ < T → 0 ≤ T → 0 < (x T).1 →
      ∀ t ≥ T, min (x T).1 (r.k0 / (r.k1 * r.eT)) ≤ (x t).1 := fun hTT₀ hT0 hTs t ht ↦
    (pos_and_lb_of_ge_affine_Icc (mul_pos hk1 heT) hk0
      (hx.continuousOn.fst.mono (fun u hu ↦ hT0.trans hu.1))
      (fun u hu ↦ hs_deriv u (hT0.trans hu.1))
      (fun u hu ↦ hs_ge_aff u (hTT₀.le.trans hu.1)) hTs.le).2 ht hTs
  have hs_lb_Th := hs_lb_T (by dsimp [T_h]; linarith) hTh_0 hs_Th
  have hs_lb_T₁ := hs_lb_T (by dsimp [T₁]; linarith) hT₁_0 hs_T₁
  set ε₀ := min (x T_h).1 (r.k0 / (r.k1 * r.eT))
  have hε₀ : 0 < ε₀ := lt_min hs_Th (div_pos hk0 (mul_pos hk1 heT))
  set ε₁ := min (x T₁).1 (r.k0 / (r.k1 * r.eT))
  have hε₁ : 0 < ε₁ := lt_min hs_T₁ (div_pos hk0 (mul_pos hk1 heT))
  have hc_in_open : ∀ t ≥ T₁, 0 < (x t).2 ∧ (x t).2 < r.eT := fun t ht ↦ by
    have hTh_lt : T_h < t := by dsimp [T_h, T₁] at *; linarith
    let R_t := x₀.1 + x₀.2 + r.k0 * t; let β_t := r.k1 * R_t + r.km1 + r.k2
    have hRt : ∀ u ∈ Icc T_h t, (x u).1 ≤ R_t := fun u hu ↦ by
      have hsu := r.sum_le_add_k0_mul_of_isLocalForwardODESol hr hx₀
        (hx.restrict_Icc (hT₁_0.trans ht)) u ⟨hTh_0.trans hu.1, hu.2⟩
      have hcu := (mem_invariantStrip_iff.mp
        (hstrip u (by dsimp [T_h] at hu; linarith [hu.1]))).2.1
      dsimp [R_t]; nlinarith [hu.2]
    have hβt : 0 < β_t := by
      have hR0 : 0 ≤ R_t := hs_Th.le.trans (hRt T_h ⟨le_rfl, hTh_lt.le⟩)
      dsimp [β_t]; positivity
    have hstrip_Th := mem_invariantStrip_iff.mp (hstrip T_h (by dsimp [T_h]; linarith))
    have hc_pos := (pos_and_lb_of_ge_affine_Icc hβt (mul_pos (mul_pos hk1 heT) hε₀)
      (hx.continuousOn.snd.mono (fun u hu ↦ hTh_0.trans hu.1))
      (fun u hu ↦ hc_deriv u (hTh_0.trans hu.1))
      (fun u hu ↦ by
        have hsu_lb := hs_lb_Th u hu.1; have hsu_ub := hRt u (Ico_subset_Icc_self hu)
        have hcu0 := (mem_invariantStrip_iff.mp
          (hstrip u (by dsimp [T_h] at hu; linarith [hu.1]))).2.1
        rw [cDot_apply]; dsimp [β_t]
        nlinarith [mul_pos hk1 heT, mul_nonneg (mul_nonneg hk1.le (sub_nonneg.mpr hsu_ub)) hcu0])
      hstrip_Th.2.1).1 hTh_lt
    have he_pos := (pos_and_lb_of_ge_affine_Icc (y := fun u ↦ r.eT - (x u).2)
      (y' := fun u ↦ -r.cDot (x u).1 (x u).2) hβt (mul_pos hsum heT)
      ((continuousOn_const.sub hx.continuousOn.snd).mono (fun u hu ↦ hTh_0.trans hu.1))
      (fun u hu ↦ ((hasDerivWithinAt_const u (Ici u) r.eT).sub
        (hc_deriv u (hTh_0.trans hu.1))).congr_deriv (by ring))
      (fun u hu ↦ by
        have hsu_ub := hRt u (Ico_subset_Icc_self hu)
        have heu0 : 0 ≤ r.eT - (x u).2 := sub_nonneg.mpr (mem_invariantStrip_iff.mp
          (hstrip u (by dsimp [T_h] at hu; linarith [hu.1]))).2.2
        rw [cDot_apply]; dsimp [β_t]
        nlinarith [mul_nonneg (mul_nonneg hk1.le (sub_nonneg.mpr hsu_ub)) heu0])
      (sub_nonneg.mpr hstrip_Th.2.2)).1 hTh_lt
    exact ⟨hc_pos, sub_pos.mp he_pos⟩
  set sStar := r.stationaryPt.1; set cStar := r.stationaryPt.2; set eStar := r.eT - cStar
  have hsStar : 0 < sStar := by
    dsimp [sStar]; rw [stationaryPt_fst]
    exact div_pos (mul_pos hsum hk0) (mul_pos hk1 (sub_pos.mpr hcap))
  have hcStar : 0 < cStar := by dsimp [cStar]; rw [stationaryPt_snd]; exact div_pos hk0 hk2
  let V : ℝ → ℝ := fun t ↦ r.subcriticalLyapunov (x t)
  let DV : ℝ × ℝ → ℝ := fun p ↦ -(r.km1 * cStar) *
      (klDiv ((p.1 / sStar) * ((r.eT - p.2) / eStar)) (p.2 / cStar) +
        klDiv (p.2 / cStar) ((p.1 / sStar) * ((r.eT - p.2) / eStar))) -
      r.k0 * (klDiv 1 ((p.1 / sStar) * ((r.eT - p.2) / eStar)) +
        klDiv ((p.1 / sStar) * ((r.eT - p.2) / eStar)) (p.2 / cStar) +
        klDiv (p.2 / cStar) 1) +
      r.k0 * (p.2 / cStar - 1) * Real.log ((r.eT - p.2) / eStar)
  have hu_pos : ∀ t ≥ T₁, 0 < (x t).1 / sStar := fun t ht ↦
    div_pos (hε₁.trans_le (hs_lb_T₁ t ht)) hsStar
  have hv_pos : ∀ t ≥ T₁, 0 < (x t).2 / cStar := fun t ht ↦
    div_pos (hc_in_open t ht).1 hcStar
  have hw_pos : ∀ t ≥ T₁, 0 < (r.eT - (x t).2) / eStar := fun t ht ↦
    div_pos (sub_pos.mpr (hc_in_open t ht).2) heStar
  have hV_deriv : ∀ t ≥ T₁, HasDerivAt V (DV (x t)) t := fun t ht ↦
    r.hasDerivAt_subcriticalLyapunov hr hgen hcap hk0
      (hx.hasDerivAt (by dsimp [T₁] at ht; linarith))
      (hε₁.trans_le (hs_lb_T₁ t ht)) (hc_in_open t ht).1 (hc_in_open t ht).2
  have hDV_le : ∀ t ≥ T₁, DV (x t) ≤
      -r.k0 * (klDiv 1 (((x t).1 / sStar) * ((r.eT - (x t).2) / eStar)) +
        klDiv ((x t).2 / cStar) 1) := fun t ht ↦
    r.subcriticalLyapunov_deriv_le hr hgen hcap hk0 (hε₁.trans_le (hs_lb_T₁ t ht))
      (hc_in_open t ht).1 (hc_in_open t ht).2
  have hV_anti : AntitoneOn V (Ici T₁) := fun a ha b _ hab ↦ by
    simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (fun u hu ↦ (hV_deriv u (ha.trans hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hV_deriv u (ha.trans hu)).hasDerivWithinAt)
      (fun u hu ↦ by
        have h1 := klDiv_nonneg zero_lt_one (mul_pos (hu_pos u (ha.trans hu))
          (hw_pos u (ha.trans hu)))
        have h2 := klDiv_nonneg (hv_pos u (ha.trans hu)) zero_lt_one
        simpa using (hDV_le u (ha.trans hu)).trans (by nlinarith))
      hab
  have hV_nn : ∀ t ≥ T₁, 0 ≤ V t := fun t ht ↦ by
    dsimp [V]; rw [subcriticalLyapunov_apply]
    nlinarith [hsStar.le, hcStar.le, heStar.le, klDiv_nonneg (hu_pos t ht) zero_lt_one,
      klDiv_nonneg (hv_pos t ht) zero_lt_one, klDiv_nonneg (hw_pos t ht) zero_lt_one]
  let M₁ := sStar * max (Real.exp 2) (V T₁ / sStar)
  have hs_ub_T₁ : ∀ t ≥ T₁, (x t).1 ≤ M₁ := fun t ht ↦ by
    have hVt : V t ≤ V T₁ := hV_anti le_rfl ht ht
    have hkl : klDiv ((x t).1 / sStar) 1 ≤ V T₁ / sStar := (le_div_iff₀ hsStar).mpr (by
      have : sStar * klDiv ((x t).1 / sStar) 1 ≤ V t := by
        dsimp [V]; rw [subcriticalLyapunov_apply]
        nlinarith [hcStar.le, heStar.le, klDiv_nonneg (hv_pos t ht) zero_lt_one,
          klDiv_nonneg (hw_pos t ht) zero_lt_one]
      linarith)
    have hm := mul_le_mul_of_nonneg_left (klDiv_one_upper (hu_pos t ht) hkl) hsStar.le
    rwa [mul_div_cancel₀ _ hsStar.ne'] at hm
  let β := r.k1 * M₁ + r.km1 + r.k2
  have hβ : 0 < β := by have := hs_T₁.trans_le (hs_ub_T₁ T₁ le_rfl); dsimp [β]; positivity
  have hc_lb_T₁ : ∀ t ≥ T₁, min (x T₁).2 (r.k1 * r.eT * ε₁ / β) ≤ (x t).2 := fun t ht ↦
    (pos_and_lb_of_ge_affine_Icc hβ (mul_pos (mul_pos hk1 heT) hε₁)
      (hx.continuousOn.snd.mono (fun u hu ↦ hT₁_0.trans hu.1))
      (fun u hu ↦ hc_deriv u (hT₁_0.trans hu.1))
      (fun u hu ↦ by
        have hst_lb := hs_lb_T₁ u hu.1; have hst_ub := hs_ub_T₁ u hu.1
        have hct0 := (hc_in_open u hu.1).1.le
        rw [cDot_apply]; dsimp [β]
        nlinarith [mul_pos hk1 heT, mul_nonneg (mul_nonneg hk1.le (sub_nonneg.mpr hst_ub)) hct0])
      (hc_in_open T₁ le_rfl).1.le).2 ht (hc_in_open T₁ le_rfl).1
  have he_lb_T₁ : ∀ t ≥ T₁, min (r.eT - (x T₁).2) ((r.km1 + r.k2) * r.eT / β) ≤ r.eT - (x t).2 :=
    fun t ht ↦ (pos_and_lb_of_ge_affine_Icc (y := fun u ↦ r.eT - (x u).2)
      (y' := fun u ↦ -r.cDot (x u).1 (x u).2) hβ (mul_pos hsum heT)
      ((continuousOn_const.sub hx.continuousOn.snd).mono (fun u hu ↦ hT₁_0.trans hu.1))
      (fun u hu ↦ ((hasDerivWithinAt_const u (Ici u) r.eT).sub
        (hc_deriv u (hT₁_0.trans hu.1))).congr_deriv (by ring))
      (fun u hu ↦ by
        have hst_ub := hs_ub_T₁ u hu.1; have het0 := (sub_pos.mpr (hc_in_open u hu.1).2).le
        rw [cDot_apply]; dsimp [β]
        nlinarith [mul_nonneg (mul_nonneg hk1.le (sub_nonneg.mpr hst_ub)) het0])
      (sub_pos.mpr (hc_in_open T₁ le_rfl).2).le).2 ht (sub_pos.mpr (hc_in_open T₁ le_rfl).2)
  let ε₂ := min (x T₁).2 (r.k1 * r.eT * ε₁ / β)
  have hε₂ : 0 < ε₂ :=
    lt_min (hc_in_open T₁ le_rfl).1 (div_pos (mul_pos (mul_pos hk1 heT) hε₁) hβ)
  let ε₃ := min (r.eT - (x T₁).2) ((r.km1 + r.k2) * r.eT / β)
  have hε₃ : 0 < ε₃ :=
    lt_min (sub_pos.mpr (hc_in_open T₁ le_rfl).2) (div_pos (mul_pos hsum heT) hβ)
  let K : Set (ℝ × ℝ) := Icc ε₁ M₁ ×ˢ Icc ε₂ (r.eT - ε₃)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hxK : ∀ t ∈ Ici T₁, x t ∈ K := fun t ht ↦
    ⟨⟨hs_lb_T₁ t ht, hs_ub_T₁ t ht⟩, ⟨hc_lb_T₁ t ht, by linarith [he_lb_T₁ t ht]⟩⟩
  have hDV_cont : ContinuousOn DV K := by
    have hposK : ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2 ∧ 0 < r.eT - p.2 := fun p hp ↦
      ⟨hε₁.trans_le hp.1.1, hε₂.trans_le hp.2.1, by linarith [hp.2.2]⟩
    have hcu : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / sStar) K := continuousOn_fst.div_const sStar
    have hcv : ContinuousOn (fun p : ℝ × ℝ ↦ p.2 / cStar) K := continuousOn_snd.div_const cStar
    have hcw : ContinuousOn (fun p : ℝ × ℝ ↦ (r.eT - p.2) / eStar) K :=
      (continuousOn_const.sub continuousOn_snd).div_const eStar
    have hcuw := hcu.mul hcw
    have hklc : ∀ {f g : ℝ × ℝ → ℝ}, ContinuousOn f K → ContinuousOn g K →
        (∀ p ∈ K, f p ≠ 0) → (∀ p ∈ K, g p ≠ 0) → ContinuousOn (fun p ↦ klDiv (f p) (g p)) K :=
      fun hf hg hfn hgn ↦ by
        simp only [klDiv_def]
        exact ((hf.mul ((hf.div hg hgn).log fun p hp ↦ div_ne_zero (hfn p hp) (hgn p hp))).sub
          hf).add hg
    have huw_ne : ∀ p ∈ K, (p.1 / sStar) * ((r.eT - p.2) / eStar) ≠ 0 := fun p hp ↦
      (mul_pos (div_pos (hposK p hp).1 hsStar) (div_pos (hposK p hp).2.2 heStar)).ne'
    have hv_ne : ∀ p ∈ K, p.2 / cStar ≠ 0 := fun p hp ↦ (div_pos (hposK p hp).2.1 hcStar).ne'
    have hw_ne : ∀ p ∈ K, (r.eT - p.2) / eStar ≠ 0 :=
      fun p hp ↦ (div_pos (hposK p hp).2.2 heStar).ne'
    dsimp only [DV]
    exact (((continuousOn_const.mul ((hklc hcuw hcv huw_ne hv_ne).add
      (hklc hcv hcuw hv_ne huw_ne))).sub (continuousOn_const.mul
      (((hklc continuousOn_const hcuw (fun _ _ ↦ one_ne_zero) huw_ne).add
        (hklc hcuw hcv huw_ne hv_ne)).add
        (hklc hcv continuousOn_const hv_ne (fun _ _ ↦ one_ne_zero))))).add
      ((continuousOn_const.mul (hcv.sub continuousOn_const)).mul (hcw.log hw_ne)))
  have hDV_zero := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
    (fun t ht ↦ (hV_deriv t ht).continuousAt.continuousWithinAt)
    (tendsto_sInf_of_antitoneOn hV_anti ⟨0, fun _ ⟨t, ht, hvt⟩ ↦ hvt ▸ hV_nn t ht⟩)
    (fun t ht ↦ (hV_deriv t ht).hasDerivWithinAt)
    ((hK.uniformContinuousOn_of_continuous hDV_cont).comp
      (uc_of_sol_in_compact hT₁_0 hx hK hxK) hxK)
  have hkl_v_zero : Tendsto (fun t ↦ klDiv ((x t).2 / cStar) 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hDV_zero.neg.div_const r.k0)
      ((eventually_ge_atTop T₁).mono fun t ht ↦ klDiv_nonneg (hv_pos t ht) zero_lt_one)
      ((eventually_ge_atTop T₁).mono fun t ht ↦ (le_div_iff₀ hk0).mpr (by
        have h1 := klDiv_nonneg zero_lt_one (mul_pos (hu_pos t ht) (hw_pos t ht))
        nlinarith [hDV_le t ht]))
  have hkl_uw_zero : Tendsto
      (fun t ↦ klDiv 1 (((x t).1 / sStar) * ((r.eT - (x t).2) / eStar))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hDV_zero.neg.div_const r.k0)
      ((eventually_ge_atTop T₁).mono fun t ht ↦
        klDiv_nonneg zero_lt_one (mul_pos (hu_pos t ht) (hw_pos t ht)))
      ((eventually_ge_atTop T₁).mono fun t ht ↦ (le_div_iff₀ hk0).mpr (by
        have h1 := klDiv_nonneg (hv_pos t ht) zero_lt_one; nlinarith [hDV_le t ht]))
  have hv_one := tendsto_one_of_klDiv_one_tendsto_zero hv_pos
    (fun t ht ↦ div_le_div_of_nonneg_right (hc_in_open t ht).2.le hcStar.le) hkl_v_zero
  have hc_tendsto : Tendsto (fun t ↦ (x t).2) atTop (𝓝 cStar) := by
    simpa [mul_div_cancel₀ _ hcStar.ne'] using hv_one.const_mul cStar
  have hw_one : Tendsto (fun t ↦ (r.eT - (x t).2) / eStar) atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := r.eT)).sub hc_tendsto).div_const eStar
    rwa [show (r.eT - cStar) / eStar = 1 from div_self heStar.ne'] at h1
  let m_uw := (ε₁ / sStar) * (ε₃ / eStar)
  have hm_uw : 0 < m_uw := mul_pos (div_pos hε₁ hsStar) (div_pos hε₃ heStar)
  have huw_lb : ∀ t ≥ T₁, m_uw ≤ ((x t).1 / sStar) * ((r.eT - (x t).2) / eStar) := fun t ht ↦
    mul_le_mul (div_le_div_of_nonneg_right (hs_lb_T₁ t ht) hsStar.le)
      (div_le_div_of_nonneg_right (he_lb_T₁ t ht) heStar.le)
      (div_pos hε₃ heStar).le (hu_pos t ht).le
  have hkl_inv_zero : Tendsto
      (fun t ↦ klDiv ((((x t).1 / sStar) * ((r.eT - (x t).2) / eStar))⁻¹) 1) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hkl_uw_zero.div_const m_uw)
      ((eventually_ge_atTop T₁).mono fun t ht ↦
        klDiv_nonneg (inv_pos.mpr (mul_pos (hu_pos t ht) (hw_pos t ht))) zero_lt_one)
      ((eventually_ge_atTop T₁).mono fun t ht ↦ by
        set uw := ((x t).1 / sStar) * ((r.eT - (x t).2) / eStar)
        have huw_p : 0 < uw := hm_uw.trans_le (huw_lb t ht)
        rw [show klDiv uw⁻¹ 1 = klDiv 1 uw / uw by
          rw [klDiv_eq_mul_klDiv_one huw_p.ne', one_div, mul_div_cancel_left₀ _ huw_p.ne']]
        exact div_le_div_of_nonneg_left (klDiv_nonneg zero_lt_one huw_p) hm_uw (huw_lb t ht))
  have huw_inv_one := tendsto_one_of_klDiv_one_tendsto_zero
    (fun t ht ↦ inv_pos.mpr (mul_pos (hu_pos t ht) (hw_pos t ht)))
    (fun t ht ↦ inv_anti₀ hm_uw (huw_lb t ht)) hkl_inv_zero
  have huw_one : Tendsto
      (fun t ↦ ((x t).1 / sStar) * ((r.eT - (x t).2) / eStar)) atTop (𝓝 1) := by
    simpa only [inv_inv, inv_one] using huw_inv_one.inv₀ one_ne_zero
  have hu_one : Tendsto (fun t ↦ (x t).1 / sStar) atTop (𝓝 1) := by
    have h := huw_one.div hw_one one_ne_zero; rw [div_one] at h
    exact h.congr' ((eventually_ge_atTop T₁).mono fun t ht ↦
      mul_div_cancel_right₀ _ (hw_pos t ht).ne')
  have hs_tendsto : Tendsto (fun t ↦ (x t).1) atTop (𝓝 sStar) := by
    simpa [mul_div_cancel₀ _ hsStar.ne'] using hu_one.const_mul sStar
  exact hs_tendsto.prodMk_nhds hc_tendsto

/-- Every global forward trajectory of `r.field` starting in `firstQuadrant` converges to
`r.stationaryPt` as $t \to +\infty$ under `r.IsNonneg`, `r.IsGeneric`, and $k_0 < k_2 e_T$. -/
theorem tendsto_stationaryPt_of_firstQuadrant {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ firstQuadrant)
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalForwardODESol r.field univ x₀ x) :
    Tendsto x atTop (𝓝 r.stationaryPt) := by
  by_cases hk0 : r.k0 = 0
  · exact tendsto_zero_k0_eq_zero hr hgen hcap hk0 hx₀ hx
  · exact tendsto_stationaryPt_k0_pos hr hgen hcap
      (lt_of_le_of_ne (isNonneg_iff.mp hr).1 (Ne.symm hk0)) hx₀ hx

/-- Global asymptotic stability of `r.stationaryPt` in `firstQuadrant` under `r.IsNonneg`,
`r.IsGeneric`, and $k_0 < k_2 e_T$. -/
theorem isGloballyAsymptoticallyStableIn_firstQuadrant {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) :
    ODE.IsGloballyAsymptoticallyStableIn r.field firstQuadrant r.stationaryPt := by
  obtain ⟨_, _, _, _, hs_nn, hc_nn, _⟩ := r.subcritical_pos hr hgen hcap
  exact ⟨mem_firstQuadrant_iff.mpr ⟨hs_nn, hc_nn⟩,
    (r.isLocallyAsymptoticallyStable_stationaryPt_subcritical hr hgen hcap).isLyapunovStable,
    fun x hx hx0 ↦ r.tendsto_stationaryPt_of_firstQuadrant hr hgen hcap hx0 hx⟩

lemma sphere_eq_lift_forward {r : ReactionRates} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : ℝ → ℝ × ℝ} (hS : γ 0 ∈ poincareSphere) (h2 : 0 < γ 0 2)
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (r.sphereField (γ t)) (Ici 0) t)
    (hx : ODE.IsGlobalForwardODESol r.field univ (centralProj (γ 0)) x) :
    ∃ τ : ℝ → ℝ, (∀ s ≥ 0, 0 ≤ τ s ∧ γ s = liftUpperHemisphere (x (τ s))) ∧
      Tendsto τ atTop atTop := by
  let x_ext : ℝ → ℝ × ℝ := fun t ↦ x (max t 0)
  have hx_c : Continuous x_ext :=
    hx.continuousOn.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  obtain ⟨hd1, _, τ, hτm, _, hτσ, _, hτ_top, hτd⟩ := exists_arc_time_reparam hx_c
  have hτ0 : τ 0 = 0 := by simpa using hτσ 0
  have hτnn : ∀ s ≥ 0, 0 ≤ τ s := fun s hs ↦ hτ0 ▸ hτm.monotone hs
  have hδ_sol : ODE.IsGlobalForwardODESol r.sphereField univ (γ 0)
      (fun s ↦ liftUpperHemisphere (x (τ s))) := by
    refine ⟨by simp [hτ0, hx.apply_zero, liftUpperHemisphere_centralProj hS h2],
      fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hlift := r.hasDerivWithinAt_liftUpperHemisphere_of_field (J := Ici 0)
      (fun u hu ↦ hx.hasDerivWithinAt hu) (hτnn s hs)
    have hcomp := hlift.scomp s (hτd s).hasDerivWithinAt
      (fun u (hu : u ∈ Ici (0 : ℝ)) ↦ hτnn u hu)
    refine hcomp.congr_deriv ?_
    rw [smul_smul]; dsimp only [x_ext]; rw [max_eq_left (hτnn s hs),
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_smul]
  exact ⟨τ, fun s hs ↦ ⟨hτnn s hs,
    ODE.eqOn_Ici_of_locallyLipschitzOn r.locallyLipschitzOn_sphereField
      ⟨rfl, fun _ _ ↦ mem_univ _, hγ⟩ hδ_sol hs⟩, hτ_top⟩

/-- Every forward solution of `r.sphereField` on $[0, \infty)$ starting in the open upper
first-quadrant octant `poincareSphere ∩ {X | 0 ≤ X 0 ∧ 0 ≤ X 1 ∧ 0 < X 2}` converges to
`liftUpperHemisphere r.stationaryPt` as $t \to +\infty$ under `r.IsNonneg`, `r.IsGeneric`, and
$k_0 < k_2 e_T$. -/
theorem tendsto_stationaryPt_of_sphereField {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : γ 0 ∈ poincareSphere) (h0 : 0 ≤ γ 0 0) (h1 : 0 ≤ γ 0 1) (h2 : 0 < γ 0 2)
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (r.sphereField (γ t)) (Ici 0) t) :
    Tendsto γ atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) := by
  have hx₀ : centralProj (γ 0) ∈ firstQuadrant := by
    rw [mem_firstQuadrant_iff, centralProj_fst, centralProj_snd]
    exact ⟨div_nonneg h0 h2.le, div_nonneg h1 h2.le⟩
  obtain ⟨x, hx, _, _⟩ := r.existsUnique_globalForward_firstQuadrant hr hx₀
  obtain ⟨τ, hτ, hτ_top⟩ := r.sphere_eq_lift_forward hS h2 hγ hx
  have hx_lim := r.tendsto_stationaryPt_of_firstQuadrant hr hgen hcap hx₀ hx
  exact ((contDiff_liftUpperHemisphere.continuous.tendsto _).comp (hx_lim.comp hτ_top)).congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ (hτ s hs).2.symm)


end ReactionRates

end Papers.arxiv_2101_05532
