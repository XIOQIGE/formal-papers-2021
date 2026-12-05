module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Thera, Jen-Chih Yao,
   "Characterizations of Stability of Error Bounds for Convex Inequality Constraint Systems",
   arXiv:2110.11818, https://arxiv.org/abs/2110.11818. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_11818.Defs
public import Papers.arxiv_2110_11818.Perturbation
public import Papers.arxiv_2110_11818.SinglePrelims

import PaperLib.Optimization.TrustRegion.ProjectedGradient
import PaperLib.Optimization.VariationalAnalysis.GlobalSlope.Variational
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Local and Global Error Bound Stability for a Single Convex Inequality

Formalization of the local and global error bound stability characterizations, subdifferential
boundary interpretation, asymptotic qualification condition `(QC)`, and exponential counterexample
for a single proper lower semicontinuous convex inequality $f(x) \le 0$ on a finite-dimensional real
inner product space.

## Main declarations

- `Papers.arxiv_2110_11818.theorem3_2_tfae`: equivalence between nonzero unit-sphere directional
  slope, local error bound stability under small Lipschitz perturbations, and stability under
  small linear tilts.
- `Papers.arxiv_2110_11818.sphereMinDirDeriv_ne_zero_iff_notMem_frontier_subdifferential`:
  characterization $\inf_{\|h\|=1} f'(\bar x, h) \ne 0$ iff
  $0 \notin \mathrm{bdry}(\partial f(\bar x))$.
- `Papers.arxiv_2110_11818.theorem3_3_i_implies_ii`,
  `Papers.arxiv_2110_11818.theorem3_3_linear_perturbation_implies_i`,
  `Papers.arxiv_2110_11818.theorem3_3_iii_implies_i`: sufficient and necessary uniform boundary
  slope condition for global error bound stability.
- `Papers.arxiv_2110_11818.QualificationQC`, `Papers.arxiv_2110_11818.theorem3_4_claim`,
  `Papers.arxiv_2110_11818.theorem3_4_tfae`: qualification condition `(QC)` and full equivalence
  for global error bound stability under boundary zero-preserving perturbations.
- `Papers.arxiv_2110_11818.remark3_4_exp_not_qualificationQC`,
  `Papers.arxiv_2110_11818.remark3_3_exp_counterexample`: explicit exponential counterexample on
  $\mathbb{R}$ showing failure of `(QC)` for every $\tau > 0$ and necessity of $S_f \subseteq S_g$.

## Source correspondence

Formalizes Theorem 3.2 (`ojmo-sample.tex:330-341`), Remark 3.2(b) (`410-441`), Theorem 3.3
(`529-548`), Remark 3.3(b) (`662-676`), Theorem 3.4 (`693-705`), and Remark 3.4 (`766-770`) of
`ojmo-sample.tex` (`arXiv:2110.11818v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2110_11818

/-! ### Private helpers -/

section Helpers

private lemma ereal_le_of_forall_pos_add {x : EReal} {r : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → x ≤ ((r + δ : ℝ) : EReal)) : x ≤ (r : EReal) := by
  by_contra hlt
  push Not at hlt
  induction x with
  | bot => exact not_lt_of_ge bot_le hlt
  | top => exact not_le_of_gt (EReal.coe_lt_top (r + 1)) (h 1 zero_lt_one)
  | coe s =>
    rw [EReal.coe_lt_coe_iff] at hlt
    have h1 := h ((s - r) / 2) (by linarith)
    rw [EReal.coe_le_coe_iff] at h1
    linarith

private lemma ereal_eq_bot_of_forall_lt {x : EReal}
    (h : ∀ M : ℝ, x < (M : EReal)) : x = ⊥ := by
  induction x with
  | bot => rfl
  | top => exact False.elim (not_lt_of_ge le_top (h 0))
  | coe s =>
    have h1 := h s
    rw [EReal.coe_lt_coe_iff] at h1
    exact False.elim (lt_irrefl s h1)

private lemma inner_perturbation_isGammaZero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    (ε : ℝ) (u x₀ : E) :
    TauCeti.InGamma0 (fun x ↦ f x + ((ε * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal)) := by
  have hfun : (fun x ↦ f x + ((ε * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal)) =
      (fun x ↦ f x + (((ε • innerSL ℝ u) x + -(ε * ⟪u, x₀⟫_ℝ) : ℝ) : EReal)) := by
    ext x
    congr 2
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_sub_right]
    ring
  rw [hfun]
  exact isGammaZero_add_coe_continuousLinear hf (ε • innerSL ℝ u) (-(ε * ⟪u, x₀⟫_ℝ))

private lemma sphereMinDirDeriv_sub_le_of_eLocalLipAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f g : E → EReal} {x₀ : E}
    (hf : TauCeti.InGamma0 f) (hg : TauCeti.InGamma0 g)
    (hf_top : f x₀ ≠ ⊤) (hg_top : g x₀ ≠ ⊤) {ε : ℝ} (hε : 0 ≤ ε)
    (hlip : eLocalLipAt f g x₀ ≤ ENNReal.ofReal ε) :
    sphereMinDirDeriv f x₀ - (ε : EReal) ≤ sphereMinDirDeriv g x₀ := by
  rw [le_sphereMinDirDeriv_iff]
  intro h hh
  have hnorm : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh
  have htr := (dirDeriv_sub_le_of_eLocalLipAt hf_top (hf.isProper.ne_bot x₀)
    hg_top (hg.isProper.ne_bot x₀) hg hf hε hlip h).1
  rw [hnorm, mul_one] at htr
  have hle : sphereMinDirDeriv f x₀ - (ε : EReal) ≤ dirDeriv f x₀ h - (ε : EReal) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← EReal.coe_neg]
    exact add_le_add (sphereMinDirDeriv_le f x₀ hh) le_rfl
  exact hle.trans htr

private lemma sphereMinDirDeriv_le_add_of_eLocalLipAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f g : E → EReal} {x₀ : E}
    (hf : TauCeti.InGamma0 f) (hg : TauCeti.InGamma0 g)
    (hf_top : f x₀ ≠ ⊤) (hg_top : g x₀ ≠ ⊤) {ε : ℝ} (hε : 0 ≤ ε)
    (hlip : eLocalLipAt f g x₀ ≤ ENNReal.ofReal ε) :
    sphereMinDirDeriv g x₀ ≤ sphereMinDirDeriv f x₀ + (ε : EReal) := by
  have hbound : ∀ M : ℝ, sphereMinDirDeriv f x₀ < (M : EReal) →
      sphereMinDirDeriv g x₀ ≤ ((M + ε : ℝ) : EReal) := by
    intro M hM
    rw [sphereMinDirDeriv_def] at hM
    obtain ⟨h, hh_lt⟩ := iInf_lt_iff.1 hM
    obtain ⟨hh_mem, hdir_lt⟩ := iInf_lt_iff.1 hh_lt
    have hnorm : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh_mem
    have htr := (dirDeriv_sub_le_of_eLocalLipAt hf_top (hf.isProper.ne_bot x₀)
      hg_top (hg.isProper.ne_bot x₀) hg hf hε hlip h).2
    rw [hnorm, mul_one] at htr
    refine (sphereMinDirDeriv_le g x₀ hh_mem).trans (htr.trans ?_)
    rw [EReal.coe_add]
    exact add_le_add hdir_lt.le le_rfl
  induction hs : sphereMinDirDeriv f x₀ with
  | top => rw [EReal.top_add_coe]; exact le_top
  | bot =>
    rw [EReal.bot_add]
    exact (ereal_eq_bot_of_forall_lt fun M ↦ (hbound (M - ε - 1)
      (by rw [hs]; exact EReal.bot_lt_coe _)).trans_lt
      (EReal.coe_lt_coe_iff.2 (by linarith))).le
  | coe r =>
    rw [← EReal.coe_add]
    refine ereal_le_of_forall_pos_add fun δ hδ ↦ ?_
    rw [show r + ε + δ = (r + δ) + ε by ring]
    exact hbound (r + δ) (by rw [hs, EReal.coe_lt_coe_iff]; linarith)

private lemma globalDescendingSlope_eq_infEDist_subdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → EReal}
    (hg : TauCeti.InGamma0 g) {z : E} (hz : g z ≠ ⊤) :
    Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) g z) =
      VariationalAnalysis.globalDescendingSlope g z := by
  rw [VariationalAnalysis.globalDescendingSlope_eq_iInf_subdifferential hg.convex_epigraph
    hg.isProper.ne_bot hz]
  have hmem_iff (v : E) : InnerProductSpace.toDual ℝ E v ∈
      TauCeti.subdifferential (topDualPairing ℝ E).flip g z ↔
      v ∈ TauCeti.subdifferential (innerₗ E) g z := by
    simp only [TauCeti.mem_subdifferential_iff, LinearMap.flip_apply, topDualPairing_apply,
      InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]
  refine le_antisymm (le_iInf₂ fun ξ hξ ↦ ?_) (Metric.le_infEDist.2 fun v hv ↦ ?_)
  · set v : E := (InnerProductSpace.toDual ℝ E).symm ξ
    have hv : v ∈ TauCeti.subdifferential (innerₗ E) g z := by
      rw [← hmem_iff v]; simpa [v] using hξ
    refine (Metric.infEDist_le_edist_of_mem hv).trans_eq ?_
    rw [edist_dist, dist_zero_left]
    congr 1; simp [v]
  · refine (iInf₂_le (InnerProductSpace.toDual ℝ E v) ((hmem_iff v).2 hv)).trans_eq ?_
    rw [edist_dist, dist_zero_left, (InnerProductSpace.toDual ℝ E).norm_map v]

private lemma globalDescendingSlope_inner_perturbation_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ε : ℝ} (hε : 0 ≤ ε) {h₀ : E} (hh₀ : ‖h₀‖ ≤ 1) (x₀ y : E) :
    VariationalAnalysis.globalDescendingSlope
      (fun z ↦ ((ε * ⟪h₀, z - x₀⟫_ℝ : ℝ) : EReal)) y ≤ ENNReal.ofReal ε := by
  rw [VariationalAnalysis.globalDescendingSlope_le_ofReal_iff hε]
  intro z
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hid : ε * ⟪h₀, y - x₀⟫_ℝ - ε * ⟪h₀, z - x₀⟫_ℝ = ε * ⟪h₀, y - z⟫_ℝ := by
    rw [← mul_sub, ← inner_sub_right]; congr 2; abel
  have hcs : ε * ⟪h₀, y - z⟫_ℝ ≤ ε * dist z y := by
    have h1 := real_inner_le_norm h₀ (y - z)
    rw [norm_sub_rev, ← dist_eq_norm] at h1
    nlinarith [mul_le_mul_of_nonneg_right hh₀ (dist_nonneg (x := z) (y := y))]
  linarith

private lemma infEDist_eq_edist_of_eq_metricProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (x : E) :
    Metric.infEDist x S = edist x (Optimization.metricProj S x) := by
  set p := Optimization.metricProj S x
  refine le_antisymm (Metric.infEDist_le_edist_of_mem (Optimization.metricProj_mem hS_ne hS_cl
    hS_conv x)) (Metric.le_infEDist.2 fun y hy ↦ ?_)
  have hvi : ⟪x - p, y - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hS_ne hS_cl hS_conv x hy
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hid : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
      rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
    linarith [sq_nonneg ‖y - p‖]
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq)

private lemma globalErrorBoundModulus_of_unique_sol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f g : E → EReal} {x₀ : E} {τ ε : ℝ} (hετ : ε < τ)
    (hfx₀ : f x₀ = 0) (hdir : (τ : EReal) ≤ sphereMinDirDeriv f x₀)
    (hg : TauCeti.InGamma0 g) (hgx₀ : g x₀ ≤ 0)
    (hlip : eLipDiff f g < ENNReal.ofReal ε) :
    globalErrorBoundModulus g ≤ ENNReal.ofReal (τ - ε)⁻¹ := by
  have hc : 0 < (τ - ε)⁻¹ := inv_pos.2 (sub_pos.2 hετ)
  obtain ⟨hdom, hlip_dist⟩ := eLipDiff.eq_effDom_and_dist_le hlip
  have hfx₀_top : f x₀ ≠ ⊤ := by rw [hfx₀]; exact EReal.coe_ne_top 0
  refine globalErrorBoundModulus_le hc (hasGlobalErrorBoundWith_iff.2 fun x ↦ ?_)
  rcases le_or_gt (g x) 0 with hx0 | hx_pos
  · rw [Metric.infEDist_zero_of_mem (mem_solSet_iff.2 hx0)]; exact zero_le
  · rcases eq_or_ne (g x) ⊤ with hx_top | hx_top
    · rw [max_eq_left hx_pos.le, hx_top, EReal.toENNReal_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne']; exact le_top
    · have hfx_top : f x ≠ ⊤ := fun ht ↦ hx_top ((hdom x).1.1 ht)
      have hx_ne : x ≠ x₀ := fun h ↦ by rw [h] at hx_pos; exact (hx_pos.trans_le hgx₀).false
      have hfx_lb : ((τ * dist x x₀ : ℝ) : EReal) ≤ f x := by
        have h1 := (mul_le_mul_of_nonneg_left hdir (EReal.coe_nonneg.2 dist_nonneg)).trans
          (dist_mul_sphereMinDirDeriv_le_sub f hx_ne)
        rwa [hfx₀, sub_zero, ← EReal.coe_mul, mul_comm (dist x x₀) τ] at h1
      have hfx_real : τ * dist x x₀ ≤ (f x).toReal := by
        rwa [← EReal.coe_toReal hfx_top (hdom x).2.1, EReal.coe_le_coe_iff] at hfx_lb
      have hdiff_real := hlip_dist hfx_top hfx₀_top
      rw [hfx₀, EReal.toReal_zero, zero_sub, abs_le] at hdiff_real
      have hgx_eq : g x = (((g x).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hx_top (hg.isProper.ne_bot x)).symm
      have hgx₀_top : g x₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hgx₀
      have hgx₀_eq : g x₀ = (((g x₀).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hgx₀_top (hg.isProper.ne_bot x₀)).symm
      set gx : ℝ := (g x).toReal
      set g₀ : ℝ := (g x₀).toReal
      have hgx_pos : 0 < gx := by rwa [hgx_eq, EReal.coe_pos] at hx_pos
      have hg₀_le : g₀ ≤ 0 := by rwa [hgx₀_eq, EReal.coe_nonpos] at hgx₀
      have hgap : (τ - ε) * dist x x₀ ≤ gx - g₀ := by linarith [hdiff_real.2]
      have hden_pos : 0 < gx - g₀ := by linarith
      set t : ℝ := gx / (gx - g₀)
      have ht_pos : 0 < t := div_pos hgx_pos hden_pos
      have ht_le1 : t ≤ 1 := (div_le_one hden_pos).2 (by linarith)
      set p : E := t • x₀ + (1 - t) • x
      have hp_mem : p ∈ solSet g := by
        have hepi := TauCeti.le_coe_of_convex_epigraph hg.convex_epigraph hgx₀_top hx_top
          ht_pos.le (sub_nonneg.2 ht_le1) (add_sub_cancel t 1)
        have hval : t * g₀ + (1 - t) * gx = 0 := by dsimp [t]; field_simp [hden_pos.ne']; ring
        exact (mem_solSet_iff.2 (hepi.trans_eq (by rw [hval, EReal.coe_zero])))
      have hxp_dist : dist x p = t * dist x x₀ := by
        rw [dist_eq_norm, dist_eq_norm, show x - p = t • (x - x₀) by dsimp [p]; module,
          norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hxp_le : dist x p ≤ (τ - ε)⁻¹ * gx := by
        have hτe : 0 < τ - ε := sub_pos.2 hετ
        have hdiv_le : dist x x₀ / (gx - g₀) ≤ (τ - ε)⁻¹ := by
          rw [div_le_iff₀ hden_pos, ← mul_le_mul_iff_right₀ hτe]
          calc (τ - ε) * dist x x₀ ≤ gx - g₀ := hgap
            _ = (τ - ε) * ((τ - ε)⁻¹ * (gx - g₀)) := by field_simp [hτe.ne']
        calc dist x p = gx * (dist x x₀ / (gx - g₀)) := by rw [hxp_dist]; dsimp [t]; ring
          _ ≤ gx * (τ - ε)⁻¹ := mul_le_mul_of_nonneg_left hdiv_le hgx_pos.le
          _ = (τ - ε)⁻¹ * gx := mul_comm _ _
      have hgx_enn : (max (g x) 0).toENNReal = ENNReal.ofReal gx := by
        rw [max_eq_left hx_pos.le]; conv_lhs => rw [hgx_eq, EReal.real_coe_toENNReal]
      have h_enn : Metric.infEDist x (solSet g) ≤ ENNReal.ofReal ((τ - ε)⁻¹ * gx) :=
        (Metric.infEDist_le_edist_of_mem hp_mem).trans
          (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxp_le)
      rwa [ENNReal.ofReal_mul hc.le, ← hgx_enn] at h_enn

private lemma hasGlobalErrorBoundWith_of_frontier_inf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) (hS_ne : (solSet f).Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hinf : ENNReal.ofReal τ < ⨅ x₀ ∈ frontier (solSet f), (sphereMinDirDeriv f x₀).abs) :
    HasGlobalErrorBoundWith f τ⁻¹ := by
  have hmod_lt : globalErrorBoundModulus f < ENNReal.ofReal τ⁻¹ := by
    rw [theorem3_1_part_iii hf hS_ne]
    rcases (frontier (solSet f)).eq_empty_or_nonempty with hemp | _
    · simp [hemp, ENNReal.ofReal_pos.2 (inv_pos.2 hτ)]
    · obtain ⟨τ₁, -, hτ₁_gt, hτ₁_lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hinf
      have hτ₁_pos : 0 < τ₁ := ENNReal.ofReal_pos.1 (bot_le.trans_lt hτ₁_gt)
      have hτ_lt_τ₁ : τ < τ₁ := (ENNReal.ofReal_lt_ofReal_iff hτ₁_pos).1 hτ₁_gt
      have hsup_le : (⨆ x₀ ∈ frontier (solSet f), localErrorBoundModulus f x₀) ≤
          ENNReal.ofReal τ₁⁻¹ := by
        refine iSup₂_le fun x₀ hx₀_fr ↦ ?_
        have hx₀_sol : x₀ ∈ solSet f := by
          rw [(isClosed_solSet_of_isGammaZero hf).frontier_eq] at hx₀_fr; exact hx₀_fr.1
        have h_abs_ge := hτ₁_lt.le.trans (iInf₂_le x₀ hx₀_fr)
        have hne : sphereMinDirDeriv f x₀ ≠ 0 := fun h0 ↦ by
          rw [h0, EReal.abs_zero] at h_abs_ge
          exact (ENNReal.ofReal_pos.2 hτ₁_pos).not_ge h_abs_ge
        exact (proposition3_1 hf hx₀_sol hne).2.trans
          ((ENNReal.inv_le_inv.2 h_abs_ge).trans_eq (ENNReal.ofReal_inv_of_pos hτ₁_pos).symm)
      exact hsup_le.trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hτ)).2 (inv_strictAnti₀ hτ hτ_lt_τ₁))
  rw [globalErrorBoundModulus_def] at hmod_lt
  obtain ⟨r, hr_lt⟩ := iInf_lt_iff.1 hmod_lt
  obtain ⟨_, hr_lt'⟩ := iInf_lt_iff.1 hr_lt
  obtain ⟨hbound, hr_enn⟩ := iInf_lt_iff.1 hr_lt'
  exact hbound.mono ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hτ)).1 hr_enn).le

private lemma sphereMinDirDeriv_le_neg_of_hasGlobalErrorBoundWith {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) (hS_ne : (solSet f).Nonempty) {r : ℝ} (hr : 0 < r)
    (hb : HasGlobalErrorBoundWith f r) {z : E} (hz_pos : 0 < f z) (hz_top : f z ≠ ⊤) :
    sphereMinDirDeriv f z ≤ ((-r⁻¹ : ℝ) : EReal) := by
  set p := Optimization.metricProj (solSet f) z
  have hS_cl : IsClosed (solSet f) := isClosed_solSet_of_isGammaZero hf
  have hS_cv : Convex ℝ (solSet f) := convex_solSet_of_isGammaZero hf
  have hp_mem : p ∈ solSet f := Optimization.metricProj_mem hS_ne hS_cl hS_cv z
  have hzp_ne : z ≠ p := fun h ↦ by
    rw [h] at hz_pos
    exact (hz_pos.trans_le (mem_solSet_iff.1 hp_mem)).false
  have hdzp_pos : 0 < dist z p := dist_pos.2 hzp_ne
  have hfz_eq : f z = (((f z).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hz_top (hf.isProper.ne_bot z)).symm
  have hfz_pos : 0 < (f z).toReal := by rwa [hfz_eq, EReal.coe_pos] at hz_pos
  have hfz_enn : (max (f z) 0).toENNReal = ENNReal.ofReal (f z).toReal := by
    rw [max_eq_left hz_pos.le]; conv_lhs => rw [hfz_eq, EReal.real_coe_toENNReal]
  have hbound := hasGlobalErrorBoundWith_iff.1 hb z
  rw [infEDist_eq_edist_of_eq_metricProj hS_ne hS_cl hS_cv z, edist_dist,
    hfz_enn, ← ENNReal.ofReal_mul hr.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr.le hfz_pos.le)] at hbound
  have htau_le : r⁻¹ * dist z p ≤ (f z).toReal := by
    calc r⁻¹ * dist z p ≤ r⁻¹ * (r * (f z).toReal) :=
          mul_le_mul_of_nonneg_left hbound (inv_pos.2 hr).le
      _ = (f z).toReal := by field_simp [hr.ne']
  set h : E := (dist z p)⁻¹ • (p - z)
  have hh : h ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hdzp_pos.le), norm_sub_rev, ← dist_eq_norm,
      inv_mul_cancel₀ hdzp_pos.ne']
  have hp_le0 : f p ≤ 0 := mem_solSet_iff.1 hp_mem
  have hp_top : f p ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hp_le0
  have hp_eq : f p = (((f p).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hp_top (hf.isProper.ne_bot p)).symm
  have hfp_le : (f p).toReal ≤ 0 := by rwa [hp_eq, EReal.coe_nonpos] at hp_le0
  refine (sphereMinDirDeriv_le f z hh).trans ?_
  rw [dirDeriv_def]
  refine iInf₂_le_of_le (dist z p) hdzp_pos ?_
  have hzp_eq : z + dist z p • h = p := by
    simp only [h, smul_smul, mul_inv_cancel₀ hdzp_pos.ne', one_smul, add_sub_cancel]
  rw [hzp_eq, hp_eq, hfz_eq, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff,
    inv_mul_eq_div, div_le_iff₀ hdzp_pos]
  linarith

private lemma dirDeriv_scale_ge_of_sphere_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    {r : ℝ} (hge : ∀ h ∈ Metric.sphere (0 : E) 1, (r : EReal) ≤ dirDeriv f x₀ h)
    (dir : E) :
    ((r * ‖dir‖ : ℝ) : EReal) ≤ dirDeriv f x₀ dir := by
  by_cases h0 : dir = 0
  · subst h0; simp [dirDeriv_zero_right hx₀ (hf.isProper.ne_bot x₀)]
  · have hnorm_pos : 0 < ‖dir‖ := norm_pos_iff.2 h0
    have hunit : ‖dir‖⁻¹ • dir ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
    have heq : dir = ‖dir‖ • (‖dir‖⁻¹ • dir) := by
      rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    calc ((r * ‖dir‖ : ℝ) : EReal) = (‖dir‖ : EReal) * (r : EReal) := by
          rw [← EReal.coe_mul, mul_comm]
      _ ≤ (‖dir‖ : EReal) * dirDeriv f x₀ (‖dir‖⁻¹ • dir) :=
          mul_le_mul_of_nonneg_left (hge _ hunit) (EReal.coe_nonneg.2 hnorm_pos.le)
      _ = dirDeriv f x₀ dir := by
          conv_rhs => rw [heq]
          rw [dirDeriv_smul_of_nonneg hx₀ (hf.isProper.ne_bot x₀) _ hnorm_pos.le]

end Helpers

/-! ### Local error bound stability (Theorem 3.2 and Remark 3.2(b)) -/

/-- Equivalence between nonzero unit-sphere directional slope at a zero-level point, stability of
the local error bound modulus under small local Lipschitz perturbations, and stability under small
linear tilt perturbations. -/
theorem theorem3_2_tfae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    {x₀ : E} (hx₀ : f x₀ = 0) :
    List.TFAE [
      sphereMinDirDeriv f x₀ ≠ 0,
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ g : E → EReal, TauCeti.InGamma0 g → x₀ ∈ solSet g →
          eLocalLipAt f g x₀ ≤ ENNReal.ofReal ε →
          localErrorBoundModulus g x₀ ≤ ENNReal.ofReal c,
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ u : E, ‖u‖ ≤ 1 →
          localErrorBoundModulus
            (fun x ↦ f x + ((ε * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal)) x₀ ≤ ENNReal.ofReal c
    ] := by
  have hfx₀_top : f x₀ ≠ ⊤ := by rw [hx₀]; exact EReal.coe_ne_top 0
  tfae_have 1 → 2 := by
    intro hne
    rcases eq_or_ne (sphereMinDirDeriv f x₀) ⊤ with htop | htop
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun g hg hx₀_g hlip ↦ ?_⟩
      have hgx₀_top : g x₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) (mem_solSet_iff.1 hx₀_g)
      have hsub := sphereMinDirDeriv_sub_le_of_eLocalLipAt hf hg hfx₀_top hgx₀_top zero_le_one hlip
      rw [htop, EReal.top_sub (EReal.coe_ne_top 1), top_le_iff] at hsub
      have hmod := (proposition3_1 hg hx₀_g (by rw [hsub]; exact EReal.top_ne_zero)).2
      rw [hsub, EReal.abs_top, ENNReal.inv_top] at hmod
      exact hmod.trans zero_le
    · rcases eq_or_ne (sphereMinDirDeriv f x₀) ⊥ with hbot | hbot
      · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun g hg hx₀_g hlip ↦ ?_⟩
        have hgx₀_top : g x₀ ≠ ⊤ :=
          ne_top_of_le_ne_top (EReal.coe_ne_top 0) (mem_solSet_iff.1 hx₀_g)
        have hadd :=
          sphereMinDirDeriv_le_add_of_eLocalLipAt hf hg hfx₀_top hgx₀_top zero_le_one hlip
        rw [hbot, EReal.bot_add, le_bot_iff] at hadd
        have hmod := (proposition3_1 hg hx₀_g (by rw [hadd]; exact EReal.bot_ne_zero)).2
        rw [hadd, EReal.abs_bot, ENNReal.inv_top] at hmod
        exact hmod.trans zero_le
      · set β : ℝ := (sphereMinDirDeriv f x₀).toReal
        have hs_eq : sphereMinDirDeriv f x₀ = (β : EReal) := (EReal.coe_toReal htop hbot).symm
        have hβ_ne : β ≠ 0 := fun h ↦ hne (by rw [hs_eq, h, EReal.coe_zero])
        have hε : 0 < |β| / 2 := half_pos (abs_pos.2 hβ_ne)
        refine ⟨(|β| / 2)⁻¹, inv_pos.2 hε, |β| / 2, hε, fun g hg hx₀_g hlip ↦ ?_⟩
        have hgx₀_top : g x₀ ≠ ⊤ :=
          ne_top_of_le_ne_top (EReal.coe_ne_top 0) (mem_solSet_iff.1 hx₀_g)
        have h_abs : ENNReal.ofReal (|β| / 2) ≤ (sphereMinDirDeriv g x₀).abs := by
          rcases lt_or_gt_of_ne hβ_ne with hβ_neg | hβ_pos
          · have hβ_abs : |β| = -β := abs_of_neg hβ_neg
            have hle : sphereMinDirDeriv g x₀ ≤ ((-(|β| / 2) : ℝ) : EReal) := by
              refine (sphereMinDirDeriv_le_add_of_eLocalLipAt hf hg hfx₀_top hgx₀_top hε.le
                hlip).trans ?_
              rw [hs_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
            exact ofReal_le_ereal_abs_of_le_neg_coe hε.le hle
          · have hβ_abs : |β| = β := abs_of_pos hβ_pos
            have hge : ((|β| / 2 : ℝ) : EReal) ≤ sphereMinDirDeriv g x₀ := by
              refine le_trans ?_ (sphereMinDirDeriv_sub_le_of_eLocalLipAt hf hg hfx₀_top hgx₀_top
                hε.le hlip)
              rw [hs_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
            exact ofReal_le_ereal_abs_of_coe_le hε.le hge
        have hne_g : sphereMinDirDeriv g x₀ ≠ 0 := fun h0 ↦ by
          rw [h0, EReal.abs_zero] at h_abs
          exact (ENNReal.ofReal_pos.2 hε).not_ge h_abs
        exact (proposition3_1 hg hx₀_g hne_g).2.trans
          ((ENNReal.inv_le_inv.2 h_abs).trans_eq (ENNReal.ofReal_inv_of_pos hε).symm)
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, ε, hε, hg_bound⟩
    refine ⟨c, hc, ε, hε, fun u hu ↦ ?_⟩
    exact hg_bound _ (inner_perturbation_isGammaZero hf ε u x₀)
      (mem_solSet_iff.2 (by simp [hx₀]))
      (eLocalLipAt_le_of_eLipDiff_le (eLipDiff_add_inner_le hf.isProper.ne_bot u x₀ hu hε.le))
  tfae_have 3 → 1 := by
    rintro ⟨c, hc, ε, hε, hlin⟩ hzero
    set ε₁ : ℝ := min ε (1 / (4 * c))
    have hε₁_pos : 0 < ε₁ := lt_min hε (by positivity)
    have hε₁_le : ε₁ ≤ ε := min_le_left _ _
    have hε₁_c : ε₁ ≤ 1 / (4 * c) := min_le_right _ _
    have hlt_dir : sphereMinDirDeriv f x₀ < ((ε₁ / 2 : ℝ) : EReal) := by
      rw [hzero, EReal.coe_pos]; positivity
    rw [sphereMinDirDeriv_def] at hlt_dir
    obtain ⟨h₀, hh₀_lt⟩ := iInf_lt_iff.1 hlt_dir
    obtain ⟨hh₀_mem, hdir_lt⟩ := iInf_lt_iff.1 hh₀_lt
    have hh₀_norm : ‖h₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh₀_mem
    rw [dirDeriv_def] at hdir_lt
    obtain ⟨t₀, ht₀_lt⟩ := iInf_lt_iff.1 hdir_lt
    obtain ⟨ht₀_pos, hsec_lt⟩ := iInf_lt_iff.1 ht₀_lt
    have hbdd_f : ∀ y : E, (0 : EReal) ≤ f y := fun y ↦ by
      by_cases hy : y = x₀
      · rw [hy, hx₀]
      · have hdist := dist_mul_sphereMinDirDeriv_le_sub f hy
        rwa [hzero, mul_zero, hx₀, sub_zero] at hdist
    set u : E := (ε₁ / ε) • h₀
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hε₁_pos hε).le, hh₀_norm, mul_one, div_le_one hε]
      exact hε₁_le
    let g : E → EReal := fun x ↦ f x + ((ε₁ * ⟪h₀, x - x₀⟫_ℝ : ℝ) : EReal)
    have hg_eq : g = fun x ↦ f x + ((ε * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal) := by
      ext x; dsimp only [g]; congr 2; simp only [u, real_inner_smul_left]; field_simp [hε.ne']
    have hg : TauCeti.InGamma0 g := inner_perturbation_isGammaZero hf ε₁ h₀ x₀
    have hx₀_g : x₀ ∈ solSet g := mem_solSet_iff.2 (by simp [g, hx₀])
    have heta_ge : ENNReal.ofReal c⁻¹ ≤ etaLocal g x₀ := by
      have hmod_le := hlin u hu_norm
      rw [← hg_eq, (theorem3_1_part_ii_of_mem_solSet hg hx₀_g).2] at hmod_le
      have hinv := ENNReal.inv_le_inv.2 hmod_le
      rwa [inv_inv, ← ENNReal.ofReal_inv_of_pos hc] at hinv
    have heta_le : etaLocal g x₀ ≤ ENNReal.ofReal (7 / 4 * ε₁) := by
      rw [etaLocal_def]
      refine iSup₂_le fun δ hδ ↦ ?_
      set t : ℝ := min (δ / 3) t₀
      have ht_pos : 0 < t := lt_min (by positivity) ht₀_pos
      have hsec_t : ((t⁻¹ : ℝ) : EReal) * (f (x₀ + t • h₀) - f x₀) < ((ε₁ / 2 : ℝ) : EReal) :=
        (secant_mono_of_isGammaZero hf hfx₀_top h₀ ht_pos (min_le_right _ _)).trans_lt hsec_lt
      set w₀ : E := x₀ + t • h₀
      have hw₀_top : f w₀ ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.top_sub hfx₀_top, EReal.coe_mul_top_of_pos (inv_pos.2 ht_pos)] at hsec_t
        exact not_top_lt hsec_t
      have hfw₀_lt : f w₀ < ((ε₁ / 2 * t : ℝ) : EReal) := by
        have hfw₀_eq : f w₀ = (((f w₀).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hw₀_top (hf.isProper.ne_bot w₀)).symm
        rw [hx₀, sub_zero, hfw₀_eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hsec_t
        rw [hfw₀_eq, EReal.coe_lt_coe_iff]
        calc (f w₀).toReal = t * (t⁻¹ * (f w₀).toReal) := by field_simp [ht_pos.ne']
          _ < t * (ε₁ / 2) := mul_lt_mul_of_pos_left hsec_t ht_pos
          _ = ε₁ / 2 * t := by ring
      obtain ⟨z, hz_top, hz_sl, hz_le⟩ :=
        VariationalAnalysis.exists_globalDescendingSlope_le_and_add_mul_dist_le
          hf.isProper hf.lowerSemicontinuous ⟨0, hbdd_f⟩ hw₀_top (by positivity : 0 < 3 / 4 * ε₁)
      have hdist_w₀z : dist w₀ z < 2 / 3 * t := by
        have h2 := ((le_add_of_nonneg_left (hbdd_f z)).trans hz_le).trans_lt hfw₀_lt
        rw [EReal.coe_lt_coe_iff] at h2
        nlinarith [hε₁_pos]
      have hdw₀x₀ : dist w₀ x₀ = t := by
        rw [dist_eq_norm, show w₀ - x₀ = t • h₀ by simp [w₀], norm_smul,
          Real.norm_of_nonneg ht_pos.le, hh₀_norm, mul_one]
      have hz_ball : z ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball]
        have ht_δ : t ≤ δ / 3 := min_le_left _ _
        calc dist z x₀ ≤ dist z w₀ + dist w₀ x₀ := dist_triangle z w₀ x₀
          _ = dist w₀ z + dist w₀ x₀ := by rw [dist_comm]
          _ < 2 / 3 * t + t := by linarith
          _ < δ := by linarith
      have hin_lb : 1 / 3 * t < ⟪h₀, z - x₀⟫_ℝ := by
        have hcs : |⟪h₀, z - w₀⟫_ℝ| ≤ dist w₀ z := by
          have h1 := abs_real_inner_le_norm h₀ (z - w₀)
          rwa [hh₀_norm, one_mul, ← dist_eq_norm, dist_comm] at h1
        have hzw := (abs_le.1 hcs).1
        have hsplit : ⟪h₀, z - x₀⟫_ℝ = ⟪h₀, z - w₀⟫_ℝ + t := by
          rw [show z - x₀ = (z - w₀) + t • h₀ by dsimp [w₀]; abel, inner_add_right,
            real_inner_smul_right, real_inner_self_eq_norm_sq, hh₀_norm]; ring
        linarith
      have hz_gpos : 0 < g z := by
        have hfz_eq : f z = (((f z).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hz_top (hf.isProper.ne_bot z)).symm
        have hfz_nonneg : 0 ≤ (f z).toReal := by
          have h1 := hbdd_f z; rwa [hfz_eq, EReal.coe_nonneg] at h1
        dsimp only [g]; rw [hfz_eq, ← EReal.coe_add, EReal.coe_pos]; nlinarith
      have hg_sl : VariationalAnalysis.globalDescendingSlope g z ≤ ENNReal.ofReal (7 / 4 * ε₁) := by
        refine (VariationalAnalysis.globalDescendingSlope_add_le f
          (fun y ↦ ((ε₁ * ⟪h₀, y - x₀⟫_ℝ : ℝ) : EReal)) z).trans ?_
        calc VariationalAnalysis.globalDescendingSlope f z +
              VariationalAnalysis.globalDescendingSlope
                (fun y ↦ ((ε₁ * ⟪h₀, y - x₀⟫_ℝ : ℝ) : EReal)) z
            ≤ ENNReal.ofReal (3 / 4 * ε₁) + ENNReal.ofReal ε₁ := add_le_add hz_sl
              (globalDescendingSlope_inner_perturbation_le hε₁_pos.le hh₀_norm.le x₀ z)
          _ = ENNReal.ofReal (7 / 4 * ε₁) := by
              rw [← ENNReal.ofReal_add (by positivity) hε₁_pos.le]; congr 1; ring
      refine iInf₂_le_of_le z hz_ball (iInf_le_of_le hz_gpos ?_)
      rw [globalDescendingSlope_eq_infEDist_subdifferential hg
        (EReal.add_ne_top hz_top (EReal.coe_ne_top _))]
      exact hg_sl
    have hcontra := heta_ge.trans heta_le
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcontra
    have h74 : 7 / 4 * ε₁ < c⁻¹ := by
      have h1 : 7 / 4 * ε₁ ≤ 7 / 16 * c⁻¹ := by
        calc 7 / 4 * ε₁ ≤ 7 / 4 * (1 / (4 * c)) := mul_le_mul_of_nonneg_left hε₁_c (by norm_num)
          _ = 7 / 16 * c⁻¹ := by ring
      linarith [mul_lt_mul_of_pos_right (by norm_num : (7 / 16 : ℝ) < 1) (inv_pos.2 hc)]
    linarith
  tfae_finish

/-- Characterization of nonzero unit-sphere directional slope via the boundary of the
subdifferential: $\inf_{\|h\|=1} f'(\bar x, h) \ne 0$ iff
$0 \notin \mathrm{bdry}(\partial f(\bar x))$. -/
theorem sphereMinDirDeriv_ne_zero_iff_notMem_frontier_subdifferential {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) {x₀ : E} (hx₀ : f x₀ ≠ ⊤) :
    sphereMinDirDeriv f x₀ ≠ 0 ↔ (0 : E) ∉ frontier (TauCeti.subdifferential (innerₗ E) f x₀) := by
  have hclosed : IsClosed (TauCeti.subdifferential (innerₗ E) f x₀) :=
    TauCeti.isClosed_subdifferential (innerₗ E) (fun x ↦ (innerSL ℝ x).continuous) f x₀
  have hzero_mem_iff : (0 : E) ∈ TauCeti.subdifferential (innerₗ E) f x₀ ↔
      0 ≤ sphereMinDirDeriv f x₀ := by
    rw [mem_subdifferential_iff_forall_le_dirDeriv hf hx₀, le_sphereMinDirDeriv_iff]
    refine ⟨fun h dir hh ↦ by simpa using h dir, fun h dir ↦ ?_⟩
    have hge := dirDeriv_scale_ge_of_sphere_ge hf hx₀ (r := 0)
      (fun u hu ↦ EReal.coe_zero.symm ▸ h u hu) dir
    simpa using hge
  rw [hclosed.frontier_eq, Set.mem_sdiff, not_and, not_not]
  constructor
  · intro hne h0_mem
    have hpos : 0 < sphereMinDirDeriv f x₀ := lt_of_le_of_ne (hzero_mem_iff.1 h0_mem) hne.symm
    rcases eq_or_ne (sphereMinDirDeriv f x₀) ⊤ with htop | htop
    · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hu
      rw [mem_subdifferential_iff_forall_le_dirDeriv hf hx₀]
      intro dir
      have hge := dirDeriv_scale_ge_of_sphere_ge hf hx₀ (r := 1) (fun h hh ↦ by
        have h1 : dirDeriv f x₀ h = ⊤ := by
          rw [← top_le_iff, ← htop]; exact sphereMinDirDeriv_le f x₀ hh
        rw [h1]; exact le_top) dir
      have hcs : ⟪u, dir⟫_ℝ ≤ 1 * ‖dir‖ := by
        calc ⟪u, dir⟫_ℝ ≤ ‖u‖ * ‖dir‖ := real_inner_le_norm u dir
          _ ≤ 1 * ‖dir‖ := mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)
      exact (EReal.coe_le_coe_iff.2 hcs).trans hge
    · have hs_bot : sphereMinDirDeriv f x₀ ≠ ⊥ := ((EReal.bot_lt_coe 0).trans hpos).ne'
      set r : ℝ := (sphereMinDirDeriv f x₀).toReal
      have hs_eq : sphereMinDirDeriv f x₀ = (r : EReal) := (EReal.coe_toReal htop hs_bot).symm
      have hr_pos : 0 < r := by rwa [hs_eq, EReal.coe_pos] at hpos
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨r, hr_pos, fun u hu ↦ ?_⟩
      rw [Metric.mem_ball, dist_zero_right] at hu
      rw [mem_subdifferential_iff_forall_le_dirDeriv hf hx₀]
      intro dir
      have hge := dirDeriv_scale_ge_of_sphere_ge hf hx₀ (fun h hh ↦ by
        rw [← hs_eq]; exact sphereMinDirDeriv_le f x₀ hh) dir
      have hcs : ⟪u, dir⟫_ℝ ≤ r * ‖dir‖ := by
        calc ⟪u, dir⟫_ℝ ≤ ‖u‖ * ‖dir‖ := real_inner_le_norm u dir
          _ ≤ r * ‖dir‖ := mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)
      exact (EReal.coe_le_coe_iff.2 hcs).trans hge
  · intro himp hzero
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 (himp (hzero_mem_iff.2 hzero.ge)))
    have hge : ((r / 2 : ℝ) : EReal) ≤ sphereMinDirDeriv f x₀ := by
      rw [le_sphereMinDirDeriv_iff]
      intro h hh
      have hnorm : ‖h‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh
      have hu_mem : (r / 2) • h ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          hnorm, mul_one]; linarith
      have hsub := (mem_subdifferential_iff_forall_le_dirDeriv hf hx₀).1 (hr_ball hu_mem) h
      rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one] at hsub
    exact (lt_of_lt_of_le (EReal.coe_pos.2 (half_pos hr_pos)) hge).ne' hzero

/-! ### Global error bound stability (Theorem 3.3) -/

/-- Sufficient boundary directional slope condition for global error bound stability under
solution-set-preserving Lipschitz perturbations. -/
theorem theorem3_3_i_implies_ii {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    (hS_ne : (solSet f).Nonempty)
    (hbry : frontier (solSet f) ⊆ {x : E | f x = 0})
    (hi : ∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ < ⨅ x₀ ∈ frontier (solSet f), (sphereMinDirDeriv f x₀).abs) :
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ g : E → EReal, TauCeti.InGamma0 g → solSet f ⊆ solSet g →
        eLipDiff f g < ENNReal.ofReal ε →
        globalErrorBoundModulus g ≤ ENNReal.ofReal c := by
  obtain ⟨τ, hτ, hi_lt⟩ := hi
  refine ⟨(τ / 2)⁻¹, by positivity, τ / 2, half_pos hτ, fun g hg hsub hlip ↦ ?_⟩
  by_cases hcase : ∃ x₀ ∈ frontier (solSet f), 0 < sphereMinDirDeriv f x₀
  · obtain ⟨x₀, hx₀_fr, hpos⟩ := hcase
    have hfx₀ : f x₀ = 0 := hbry hx₀_fr
    have hS_eq : solSet f = {x₀} := remark3_1_unique_sol hfx₀ hpos
    have hgx₀ : g x₀ ≤ 0 := mem_solSet_iff.1 (hsub (by rw [hS_eq]; exact Set.mem_singleton x₀))
    have hdir := coe_le_of_ofReal_le_ereal_abs_of_pos hpos (hi_lt.le.trans (iInf₂_le x₀ hx₀_fr))
    simpa [show τ - τ / 2 = τ / 2 by ring] using
      globalErrorBoundModulus_of_unique_sol (half_lt_self hτ) hfx₀ hdir hg hgx₀ hlip
  · have hbound_f : HasGlobalErrorBoundWith f τ⁻¹ :=
      hasGlobalErrorBoundWith_of_frontier_inf hf hS_ne hτ hi_lt
    rw [theorem3_1_part_i_modulus hg]
    have heta_ge : ENNReal.ofReal (τ / 2) ≤ etaGlobal g := by
      rw [etaGlobal_def]
      refine le_iInf₂ fun x hx_pos ↦ Metric.le_infEDist.2 fun v hv ↦ ?_
      have hgx_top : g x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv
      obtain ⟨hdom, hlip_dist⟩ := eLipDiff.eq_effDom_and_dist_le hlip
      have hfx_top : f x ≠ ⊤ := fun ht ↦ hgx_top ((hdom x).1.1 ht)
      have hx_not_mem_f : x ∉ solSet f := fun hxS ↦
        (hx_pos.trans_le (mem_solSet_iff.1 (hsub hxS))).false
      have hfx_pos : 0 < f x := by rwa [mem_solSet_iff, not_le] at hx_not_mem_f
      set z := Optimization.metricProj (solSet f) x
      have hS_cl : IsClosed (solSet f) := isClosed_solSet_of_isGammaZero hf
      have hS_cv : Convex ℝ (solSet f) := convex_solSet_of_isGammaZero hf
      have hz_mem_f : z ∈ solSet f := Optimization.metricProj_mem hS_ne hS_cl hS_cv x
      have hdxz_pos : 0 < dist x z := dist_pos.2 fun h ↦ hx_not_mem_f (h ▸ hz_mem_f)
      have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hfx_top (hf.isProper.ne_bot x)).symm
      have hfx_real_pos : 0 < (f x).toReal := by rwa [hfx_eq, EReal.coe_pos] at hfx_pos
      have hfx_enn : (max (f x) 0).toENNReal = ENNReal.ofReal (f x).toReal := by
        rw [max_eq_left hfx_pos.le]; conv_lhs => rw [hfx_eq, EReal.real_coe_toENNReal]
      have hbx := hasGlobalErrorBoundWith_iff.1 hbound_f x
      rw [infEDist_eq_edist_of_eq_metricProj hS_ne hS_cl hS_cv x,
        edist_dist, hfx_enn, ← ENNReal.ofReal_mul (inv_pos.2 hτ).le,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_pos.2 hτ).le hfx_real_pos.le)] at hbx
      have hfx_lb : τ * dist x z ≤ (f x).toReal := by
        calc τ * dist x z ≤ τ * (τ⁻¹ * (f x).toReal) := mul_le_mul_of_nonneg_left hbx hτ.le
          _ = (f x).toReal := by field_simp [hτ.ne']
      have hfz_le0 : f z ≤ 0 := mem_solSet_iff.1 hz_mem_f
      have hfz_top : f z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hfz_le0
      have hfz_le : (f z).toReal ≤ 0 := by
        rw [← EReal.coe_toReal hfz_top (hf.isProper.ne_bot z), EReal.coe_nonpos] at hfz_le0
        exact hfz_le0
      have hgz_le0 : g z ≤ 0 := mem_solSet_iff.1 (hsub hz_mem_f)
      have hgz_top : g z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hgz_le0
      have hgz_le : (g z).toReal ≤ 0 := by
        rw [← EReal.coe_toReal hgz_top (hg.isProper.ne_bot z), EReal.coe_nonpos] at hgz_le0
        exact hgz_le0
      have hdiff_xz := (abs_le.1 (hlip_dist hfx_top hfz_top)).2
      have hsub_v := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv hgz_top
      rw [innerₗ_apply_apply, real_inner_comm] at hsub_v
      have hcs : ⟪v, x - z⟫_ℝ ≤ ‖v‖ * dist x z := by
        rw [dist_eq_norm]; exact real_inner_le_norm v (x - z)
      have hneg_in : ⟪v, z - x⟫_ℝ = -⟪v, x - z⟫_ℝ := by rw [← inner_neg_right, neg_sub]
      have hnorm_ge : τ / 2 ≤ ‖v‖ := le_of_mul_le_mul_right (by linarith) hdxz_pos
      rw [edist_dist, dist_zero_left]
      exact ENNReal.ofReal_le_ofReal hnorm_ge
    exact (ENNReal.inv_le_inv.2 heta_ge).trans_eq (ENNReal.ofReal_inv_of_pos (half_pos hτ)).symm

/-- Necessary boundary directional slope condition from uniform global error bound stability
under linear tilt perturbations centered at boundary points. -/
theorem theorem3_3_linear_perturbation_implies_i {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) (hbry : frontier (solSet f) ⊆ {x : E | f x = 0})
    (hlin : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x₀ ∈ frontier (solSet f), ∀ u : E, ‖u‖ ≤ 1 →
        globalErrorBoundModulus
          (fun x ↦ f x + ((ε * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal)) ≤ ENNReal.ofReal c) :
    ∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ < ⨅ x₀ ∈ frontier (solSet f), (sphereMinDirDeriv f x₀).abs := by
  by_contra hnot
  push Not at hnot
  have hinf0 : (⨅ x₀ ∈ frontier (solSet f), (sphereMinDirDeriv f x₀).abs) = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    simpa using hnot (δ : ℝ) (NNReal.coe_pos.2 hδ)
  obtain ⟨c, hc, ε, hε, hbound⟩ := hlin
  set ε₁ : ℝ := min (ε / 2) (1 / (4 * c))
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) (by positivity)
  have hε₁_le : ε₁ ≤ ε := (min_le_left _ _).trans (half_le_self hε.le)
  have hε₁_c : ε₁ ≤ 1 / (4 * c) := min_le_right _ _
  have hlt_inf : (⨅ x₀ ∈ frontier (solSet f), (sphereMinDirDeriv f x₀).abs) <
      ENNReal.ofReal (ε₁ / 4) := by rw [hinf0, ENNReal.ofReal_pos]; positivity
  obtain ⟨x₀, hx₀_lt⟩ := iInf_lt_iff.1 hlt_inf
  obtain ⟨hx₀_fr, hs_lt⟩ := iInf_lt_iff.1 hx₀_lt
  have hfx₀ : f x₀ = 0 := hbry hx₀_fr
  have hfx₀_top : f x₀ ≠ ⊤ := by rw [hfx₀]; exact EReal.coe_ne_top 0
  have hs_top : sphereMinDirDeriv f x₀ ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.abs_top] at hs_lt; exact not_top_lt hs_lt
  have hs_bot : sphereMinDirDeriv f x₀ ≠ ⊥ := fun hb ↦ by
    rw [hb, EReal.abs_bot] at hs_lt; exact not_top_lt hs_lt
  set α : ℝ := (sphereMinDirDeriv f x₀).toReal
  have hs_eq : sphereMinDirDeriv f x₀ = (α : EReal) := (EReal.coe_toReal hs_top hs_bot).symm
  have hα_abs : |α| < ε₁ / 4 := by
    rwa [hs_eq, EReal.abs_def, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hs_lt
  have hlt_dir : sphereMinDirDeriv f x₀ < ((α + ε₁ / 4 : ℝ) : EReal) := by
    rw [hs_eq, EReal.coe_lt_coe_iff]; linarith
  rw [sphereMinDirDeriv_def] at hlt_dir
  obtain ⟨h₀, hh₀_lt⟩ := iInf_lt_iff.1 hlt_dir
  obtain ⟨hh₀_mem, hdir_lt⟩ := iInf_lt_iff.1 hh₀_lt
  have hh₀_norm : ‖h₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh₀_mem
  rw [dirDeriv_def] at hdir_lt
  obtain ⟨r, hr_lt⟩ := iInf_lt_iff.1 hdir_lt
  obtain ⟨hr_pos, hsec_lt⟩ := iInf_lt_iff.1 hr_lt
  set w₀ : E := x₀ + r • h₀
  have hw₀_top : f w₀ ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_sub hfx₀_top, EReal.coe_mul_top_of_pos (inv_pos.2 hr_pos)] at hsec_lt
    exact not_top_lt hsec_lt
  have hfw₀_lt : f w₀ < (((α + ε₁ / 4) * r : ℝ) : EReal) := by
    have hfw₀_eq : f w₀ = (((f w₀).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hw₀_top (hf.isProper.ne_bot w₀)).symm
    rw [hfx₀, sub_zero, hfw₀_eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hsec_lt
    rw [hfw₀_eq, EReal.coe_lt_coe_iff]
    calc (f w₀).toReal = r * (r⁻¹ * (f w₀).toReal) := by field_simp [hr_pos.ne']
      _ < r * (α + ε₁ / 4) := mul_lt_mul_of_pos_left hsec_lt hr_pos
      _ = (α + ε₁ / 4) * r := mul_comm _ _
  let φ : E → EReal := fun x ↦ f x + ((-(α * dist x x₀) : ℝ) : EReal)
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_iff.2
    ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨hf.isProper.ne_bot x, EReal.coe_ne_bot _⟩,
     ⟨x₀, by simp [φ, hfx₀]⟩⟩
  have hφ_lsc : LowerSemicontinuous φ := by
    have hcont : Continuous (fun x : E ↦ ((-(α * dist x x₀) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp
        ((continuous_const.mul (continuous_id.dist continuous_const)).neg)
    exact hf.lowerSemicontinuous.add' hcont.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hφ_nonneg : ∀ x : E, (0 : EReal) ≤ φ x := fun x ↦ by
    dsimp only [φ]
    by_cases hx : x = x₀
    · rw [hx, dist_self, mul_zero, neg_zero, EReal.coe_zero, add_zero, hfx₀]
    · rcases eq_or_ne (f x) ⊤ with hfx | hfx
      · rw [hfx, EReal.top_add_coe]; exact le_top
      · have hdist := dist_mul_sphereMinDirDeriv_le_sub f hx
        rw [hs_eq, hfx₀, sub_zero, ← EReal.coe_toReal hfx (hf.isProper.ne_bot x), ← EReal.coe_mul,
          EReal.coe_le_coe_iff] at hdist
        rw [← EReal.coe_toReal hfx (hf.isProper.ne_bot x), ← EReal.coe_add, EReal.coe_nonneg]
        linarith
  have hφw₀_top : φ w₀ ≠ ⊤ := EReal.add_ne_top hw₀_top (EReal.coe_ne_top _)
  have hdw₀x₀ : dist w₀ x₀ = r := by
    rw [dist_eq_norm, show w₀ - x₀ = r • h₀ by simp [w₀], norm_smul,
      Real.norm_of_nonneg hr_pos.le, hh₀_norm, mul_one]
  have hφw₀_lt : φ w₀ < ((ε₁ / 4 * r : ℝ) : EReal) := by
    have hfw₀_eq : f w₀ = (((f w₀).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hw₀_top (hf.isProper.ne_bot w₀)).symm
    dsimp only [φ]; rw [hdw₀x₀, hfw₀_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    rw [hfw₀_eq, EReal.coe_lt_coe_iff] at hfw₀_lt; linarith
  obtain ⟨y, hy_top, hy_sl, hy_le⟩ :=
    VariationalAnalysis.exists_globalDescendingSlope_le_and_add_mul_dist_le
      hφ_prop hφ_lsc ⟨0, hφ_nonneg⟩ hφw₀_top hε₁_pos
  have hdist_w₀y : dist w₀ y < 1 / 4 * r := by
    have h2 := ((le_add_of_nonneg_left (hφ_nonneg y)).trans hy_le).trans_lt hφw₀_lt
    rw [EReal.coe_lt_coe_iff] at h2; nlinarith [hε₁_pos]
  have hdist_yx₀ : dist y x₀ < 5 / 4 * r := by
    calc dist y x₀ ≤ dist y w₀ + dist w₀ x₀ := dist_triangle y w₀ x₀
      _ = dist w₀ y + dist w₀ x₀ := by rw [dist_comm]
      _ < 1 / 4 * r + r := by linarith
      _ = 5 / 4 * r := by ring
  set u : E := (ε₁ / ε) • h₀
  have hu_norm : ‖u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hε₁_pos hε).le, hh₀_norm, mul_one, div_le_one hε]
    exact hε₁_le
  let g : E → EReal := fun x ↦ f x + ((ε₁ * ⟪h₀, x - x₀⟫_ℝ : ℝ) : EReal)
  have hg_eq : g = fun x ↦ f x + ((ε * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal) := by
    ext x; dsimp only [g]; congr 2; simp only [u, real_inner_smul_left]; field_simp [hε.ne']
  have hg : TauCeti.InGamma0 g := inner_perturbation_isGammaZero hf ε₁ h₀ x₀
  have hfy_top : f y ≠ ⊤ := fun htop ↦ hy_top (by dsimp only [φ]; rw [htop, EReal.top_add_coe])
  have hy_gpos : 0 < g y := by
    have hfy_eq : f y = (((f y).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hfy_top (hf.isProper.ne_bot y)).symm
    have hfy_ge : α * dist y x₀ ≤ (f y).toReal := by
      have h1 := hφ_nonneg y; dsimp only [φ] at h1
      rw [hfy_eq, ← EReal.coe_add, EReal.coe_nonneg] at h1; linarith
    have hαd_lb : -(5 / 16) * ε₁ * r < α * dist y x₀ := by
      have h2 : -(ε₁ / 4) * dist y x₀ ≤ α * dist y x₀ :=
        mul_le_mul_of_nonneg_right (abs_lt.1 hα_abs).1.le dist_nonneg
      nlinarith [hε₁_pos, hdist_yx₀]
    have hcs : |⟪h₀, y - w₀⟫_ℝ| ≤ dist w₀ y := by
      have h1 := abs_real_inner_le_norm h₀ (y - w₀)
      rwa [hh₀_norm, one_mul, ← dist_eq_norm, dist_comm] at h1
    have hyw := (abs_le.1 hcs).1
    have hin_lb : 3 / 4 * r < ⟪h₀, y - x₀⟫_ℝ := by
      rw [show y - x₀ = (y - w₀) + r • h₀ by dsimp [w₀]; abel, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, hh₀_norm]
      linarith
    dsimp only [g]; rw [hfy_eq, ← EReal.coe_add, EReal.coe_pos]; nlinarith [hε₁_pos, hr_pos]
  have hy_gtop : g y ≠ ⊤ := EReal.add_ne_top hfy_top (EReal.coe_ne_top _)
  have hg_sl : VariationalAnalysis.globalDescendingSlope g y ≤ ENNReal.ofReal (9 / 4 * ε₁) := by
    let ψ : E → EReal := fun x ↦ ((α * dist x x₀ + ε₁ * ⟪h₀, x - x₀⟫_ℝ : ℝ) : EReal)
    have hsplit : g = fun x ↦ φ x + ψ x := by
      ext x; dsimp only [g, φ, ψ]
      rcases eq_or_ne (f x) ⊤ with hxt | hxt
      · rw [hxt, EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
      · have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hxt (hf.isProper.ne_bot x)).symm
        rw [hfx_eq, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    have hψ_sl : VariationalAnalysis.globalDescendingSlope ψ y ≤ ENNReal.ofReal (5 / 4 * ε₁) := by
      rw [VariationalAnalysis.globalDescendingSlope_le_ofReal_iff (by positivity)]
      intro z; dsimp only [ψ]; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have htri : |dist y x₀ - dist z x₀| ≤ dist z y := by
        rw [dist_comm z y]; exact abs_dist_sub_le y z x₀
      have hα_term : α * (dist y x₀ - dist z x₀) ≤ (ε₁ / 4) * dist z y :=
        (le_abs_self _).trans_eq (abs_mul _ _) |>.trans (mul_le_mul hα_abs.le
          htri (abs_nonneg _) (by positivity))
      have hcs_in : ε₁ * ⟪h₀, y - z⟫_ℝ ≤ ε₁ * dist z y := by
        have h1 := real_inner_le_norm h₀ (y - z)
        rw [hh₀_norm, one_mul, norm_sub_rev, ← dist_eq_norm] at h1
        exact mul_le_mul_of_nonneg_left h1 hε₁_pos.le
      have hid : ⟪h₀, y - x₀⟫_ℝ - ⟪h₀, z - x₀⟫_ℝ = ⟪h₀, y - z⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      nlinarith [hid]
    rw [hsplit]
    calc VariationalAnalysis.globalDescendingSlope (fun x ↦ φ x + ψ x) y
        ≤ VariationalAnalysis.globalDescendingSlope φ y +
            VariationalAnalysis.globalDescendingSlope ψ y :=
          VariationalAnalysis.globalDescendingSlope_add_le φ ψ y
      _ ≤ ENNReal.ofReal ε₁ + ENNReal.ofReal (5 / 4 * ε₁) := add_le_add hy_sl hψ_sl
      _ = ENNReal.ofReal (9 / 4 * ε₁) := by
          rw [← ENNReal.ofReal_add hε₁_pos.le (by positivity)]; congr 1; ring
  have heta_le : etaGlobal g ≤ ENNReal.ofReal (9 / 4 * ε₁) := by
    rw [etaGlobal_def]
    refine iInf₂_le_of_le y hy_gpos ?_
    rw [globalDescendingSlope_eq_infEDist_subdifferential hg hy_gtop]
    exact hg_sl
  have hmod_le : globalErrorBoundModulus g ≤ ENNReal.ofReal c := by
    rw [hg_eq]; exact hbound x₀ hx₀_fr u hu_norm
  rw [theorem3_1_part_i_modulus hg] at hmod_le
  have h_chain : ENNReal.ofReal (9 / 4 * ε₁)⁻¹ ≤ ENNReal.ofReal c :=
    (ENNReal.inv_le_inv.2 heta_le).trans hmod_le |>.trans_eq'
      (ENNReal.ofReal_inv_of_pos (by positivity)).symm
  rw [ENNReal.ofReal_le_ofReal_iff hc.le] at h_chain
  have h94 : 9 / 4 * ε₁ < c⁻¹ := by
    have h1 : 9 / 4 * ε₁ ≤ 9 / 16 * c⁻¹ := by
      calc 9 / 4 * ε₁ ≤ 9 / 4 * (1 / (4 * c)) := mul_le_mul_of_nonneg_left hε₁_c (by norm_num)
        _ = 9 / 16 * c⁻¹ := by ring
    linarith [mul_lt_mul_of_pos_right (by norm_num : (9 / 16 : ℝ) < 1) (inv_pos.2 hc)]
  nlinarith [mul_inv_cancel₀ hc.ne', mul_inv_cancel₀ (by positivity : 9 / 4 * ε₁ ≠ 0)]

/-- Necessary boundary directional slope condition from uniform global error bound stability
under general Lipschitz perturbations vanishing at some boundary point. -/
theorem theorem3_3_iii_implies_i {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    (hbry : frontier (solSet f) ⊆ {x : E | f x = 0})
    (hiii : ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ g : E → EReal, TauCeti.InGamma0 g →
        (frontier (solSet f) ∩ {x : E | g x = 0}).Nonempty →
        eLipDiff f g < ENNReal.ofReal ε →
        globalErrorBoundModulus g ≤ ENNReal.ofReal c) :
    ∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ < ⨅ x₀ ∈ frontier (solSet f), (sphereMinDirDeriv f x₀).abs := by
  obtain ⟨c, hc, ε, hε, hg_bound⟩ := hiii
  refine theorem3_3_linear_perturbation_implies_i hf hbry ⟨c, hc, ε / 2, half_pos hε, ?_⟩
  intro x₀ hx₀ u hu
  have hfx₀ : f x₀ = 0 := hbry hx₀
  have hmem : x₀ ∈ frontier (solSet f) ∩
      {x : E | f x + (((ε / 2) * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal) = 0} :=
    ⟨hx₀, by simp [hfx₀]⟩
  have hlip : eLipDiff f (fun x ↦ f x + (((ε / 2) * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal)) <
      ENNReal.ofReal ε :=
    (eLipDiff_add_inner_le hf.isProper.ne_bot u x₀ hu (half_pos hε).le).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))
  exact hg_bound _ (inner_perturbation_isGammaZero hf (ε / 2) u x₀) ⟨x₀, hmem⟩ hlip

/-! ### Qualification condition `(QC)` and full global stability equivalence (Theorem 3.4) -/

/-- Asymptotic qualification condition `(QC)` at level `τ` for a functional `f : E → EReal`. -/
def QualificationQC {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → EReal) (τ : ℝ) : Prop :=
  ∀ z x : ℕ → E,
    (∀ k : ℕ, z k ∈ solSet f \ frontier (solSet f)) →
    (∀ k : ℕ, x k ∈ frontier (solSet f)) →
    Tendsto (fun k : ℕ ↦ ((f (z k) - f (x k)).toReal) / dist (z k) (x k))
      atTop (𝓝 (0 : ℝ)) →
    ENNReal.ofReal τ <
      Filter.liminf (fun k : ℕ ↦ (sphereMinDirDeriv f (z k)).abs) atTop

/-- Definitional unfolding of `QualificationQC`. -/
theorem qualificationQC_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (f : E → EReal) (τ : ℝ) :
    QualificationQC f τ =
      (∀ z x : ℕ → E,
        (∀ k : ℕ, z k ∈ solSet f \ frontier (solSet f)) →
        (∀ k : ℕ, x k ∈ frontier (solSet f)) →
        Tendsto (fun k : ℕ ↦ ((f (z k) - f (x k)).toReal) / dist (z k) (x k))
          atTop (𝓝 (0 : ℝ)) →
        ENNReal.ofReal τ <
          Filter.liminf (fun k : ℕ ↦ (sphereMinDirDeriv f (z k)).abs) atTop) :=
  (rfl)

/-- Logical equivalence unfolding `QualificationQC`. -/
@[simp, grind =]
theorem qualificationQC_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {f : E → EReal} {τ : ℝ} :
    QualificationQC f τ ↔
      ∀ z x : ℕ → E,
        (∀ k : ℕ, z k ∈ solSet f \ frontier (solSet f)) →
        (∀ k : ℕ, x k ∈ frontier (solSet f)) →
        Tendsto (fun k : ℕ ↦ ((f (z k) - f (x k)).toReal) / dist (z k) (x k))
          atTop (𝓝 (0 : ℝ)) →
        ENNReal.ofReal τ <
          Filter.liminf (fun k : ℕ ↦ (sphereMinDirDeriv f (z k)).abs) atTop :=
  (Iff.rfl)

/-- Conical neighborhood lower bound on `|inf_{\|h\|=1} f'(z₀, h)|` derived from the uniform
boundary slope condition and `(QC)`. -/
theorem theorem3_4_claim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    (hbry : frontier (solSet f) ⊆ {x : E | f x = 0})
    {τ : ℝ} (hτ : 0 < τ)
    (hinf : ENNReal.ofReal τ <
      ⨅ x₀ ∈ frontier (solSet f), (sphereMinDirDeriv f x₀).abs)
    (hqc : QualificationQC f τ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x₀ ∈ frontier (solSet f), ∀ z₀ : E,
      ((-(ε₀ * dist z₀ x₀) : ℝ) : EReal) ≤ f z₀ →
      ENNReal.ofReal τ ≤ (sphereMinDirDeriv f z₀).abs := by
  by_contra hnot
  push Not at hnot
  choose x hx_fr z hz_ge hz_lt using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  have hS_ne : (solSet f).Nonempty := by
    have hx0 := hx_fr 0
    rw [(isClosed_solSet_of_isGammaZero hf).frontier_eq] at hx0
    exact ⟨x 0, hx0.1⟩
  obtain ⟨τ₁, -, hτ₁_gt, hτ₁_lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hinf
  have hτ₁_pos : 0 < τ₁ := ENNReal.ofReal_pos.1 ((ENNReal.ofReal_pos.2 hτ).trans hτ₁_gt)
  have hτ_lt_τ₁ : τ < τ₁ := (ENNReal.ofReal_lt_ofReal_iff hτ₁_pos).1 hτ₁_gt
  have hbound_f := hasGlobalErrorBoundWith_of_frontier_inf hf hS_ne hτ₁_pos hτ₁_lt
  have hfz_top : ∀ k : ℕ, f (z k) ≠ ⊤ := fun k htop ↦ by
    have hlt := hz_lt k
    have hs_ntop : sphereMinDirDeriv f (z k) ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.abs_top] at hlt; exact not_top_lt hlt
    rw [sphereMinDirDeriv_def] at hs_ntop
    obtain ⟨h₀, hh₀_lt⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 hs_ntop)
    obtain ⟨hh₀_mem, _⟩ := iInf_lt_iff.1 hh₀_lt
    have hdir_bot : dirDeriv f (z k) h₀ = ⊥ := by
      rw [dirDeriv_def]; refine le_antisymm ?_ bot_le
      refine iInf₂_le_of_le 1 zero_lt_one ?_
      rw [htop, EReal.sub_top, inv_one, EReal.coe_one, one_mul]
    have hs_bot : sphereMinDirDeriv f (z k) = ⊥ :=
      le_antisymm ((sphereMinDirDeriv_le f (z k) hh₀_mem).trans hdir_bot.le) bot_le
    rw [hs_bot, EReal.abs_bot] at hlt; exact not_top_lt hlt
  have hfz_le0 : ∀ k : ℕ, f (z k) ≤ 0 := fun k ↦ by
    by_contra hgt; push Not at hgt
    have hs_le := sphereMinDirDeriv_le_neg_of_hasGlobalErrorBoundWith hf hS_ne
      (inv_pos.2 hτ₁_pos) hbound_f hgt (hfz_top k)
    rw [inv_inv] at hs_le
    have h1 := ((ENNReal.ofReal_lt_ofReal_iff hτ₁_pos).2 hτ_lt_τ₁).trans_le
      (ofReal_le_ereal_abs_of_le_neg_coe hτ₁_pos.le hs_le)
    exact (h1.trans (hz_lt k)).false
  have hz_mem : ∀ k : ℕ, z k ∈ solSet f \ frontier (solSet f) := fun k ↦
    ⟨mem_solSet_iff.2 (hfz_le0 k), fun hz_fr ↦
      ((hinf.trans_le (iInf₂_le (z k) hz_fr)).trans (hz_lt k)).false⟩
  have hratio : Tendsto (fun k : ℕ ↦ ((f (z k) - f (x k)).toReal) / dist (z k) (x k))
      atTop (𝓝 (0 : ℝ)) := by
    have hlo : ∀ k : ℕ, -(1 / ((k : ℝ) + 1)) ≤
        ((f (z k) - f (x k)).toReal) / dist (z k) (x k) := fun k ↦ by
      have hdist_pos : 0 < dist (z k) (x k) := dist_pos.2 fun h ↦ (hz_mem k).2 (h ▸ hx_fr k)
      have hfx_eq : f (x k) = 0 := hbry (hx_fr k)
      have hfz_eq : f (z k) = (((f (z k)).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (hfz_top k) (hf.isProper.ne_bot (z k))).symm
      have hge := hz_ge k
      rw [hfz_eq, EReal.coe_le_coe_iff] at hge
      rw [hfx_eq, sub_zero, le_div_iff₀ hdist_pos]; linarith
    have hhi : ∀ k : ℕ, ((f (z k) - f (x k)).toReal) / dist (z k) (x k) ≤ 0 := fun k ↦ by
      have hfx_eq : f (x k) = 0 := hbry (hx_fr k)
      have hfz_eq : f (z k) = (((f (z k)).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal (hfz_top k) (hf.isProper.ne_bot (z k))).symm
      have hle0 : (f (z k)).toReal ≤ 0 := by
        have h1 := hfz_le0 k; rwa [hfz_eq, EReal.coe_nonpos] at h1
      rw [hfx_eq, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg hle0 dist_nonneg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
      tendsto_const_nhds hlo hhi
  have hlim_gt := (qualificationQC_iff.1 hqc) z x hz_mem hx_fr hratio
  have hev_le : ∀ᶠ k : ℕ in atTop,
      (sphereMinDirDeriv f (z k)).abs ≤ ENNReal.ofReal τ :=
    Filter.Eventually.of_forall fun k ↦ (hz_lt k).le
  have hlim_le := Filter.liminf_le_of_frequently_le hev_le.frequently
  exact (hlim_gt.trans_le hlim_le).false

/-- Full equivalence for global error bound stability under boundary zero-preserving Lipschitz
perturbations and linear tilt perturbations centered at boundary points. -/
theorem theorem3_4_tfae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    (hbry : frontier (solSet f) ⊆ {x : E | f x = 0}) :
    List.TFAE [
      ∃ τ : ℝ, 0 < τ ∧
        (ENNReal.ofReal τ <
          ⨅ x₀ ∈ frontier (solSet f), (sphereMinDirDeriv f x₀).abs) ∧
        QualificationQC f τ,
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ g : E → EReal, TauCeti.InGamma0 g →
          (frontier (solSet f) ∩ {x : E | g x = 0}).Nonempty →
          eLipDiff f g < ENNReal.ofReal ε →
          globalErrorBoundModulus g ≤ ENNReal.ofReal c,
      ∃ c : ℝ, 0 < c ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ x₀ ∈ frontier (solSet f), ∀ u : E, ‖u‖ ≤ 1 →
          globalErrorBoundModulus
            (fun x ↦ f x + ((ε * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal)) ≤ ENNReal.ofReal c
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨τ, hτ, hinf, hqc⟩
    by_cases hcase : ∃ x₀ ∈ frontier (solSet f), 0 < sphereMinDirDeriv f x₀
    · obtain ⟨x₀, hx₀_fr, hpos⟩ := hcase
      have hfx₀ : f x₀ = 0 := hbry hx₀_fr
      have hS_eq : solSet f = {x₀} := remark3_1_unique_sol hfx₀ hpos
      have hfr_eq : frontier (solSet f) = {x₀} := Set.Subset.antisymm
        (by rw [hS_eq, isClosed_singleton.frontier_eq]; exact Set.sdiff_subset)
        (Set.singleton_subset_iff.2 hx₀_fr)
      have hdir := coe_le_of_ofReal_le_ereal_abs_of_pos hpos (hinf.le.trans (iInf₂_le x₀ hx₀_fr))
      refine ⟨(τ / 2)⁻¹, by positivity, τ / 2, half_pos hτ, fun g hg ⟨y, hy_fr, hy_g⟩ hlip ↦ ?_⟩
      rw [hfr_eq, Set.mem_singleton_iff] at hy_fr; subst hy_fr
      simpa [show τ - τ / 2 = τ / 2 by ring] using globalErrorBoundModulus_of_unique_sol
        (half_lt_self hτ) hfx₀ hdir hg (by simp only [Set.mem_ofPred_eq] at hy_g; rw [hy_g]) hlip
    · obtain ⟨ε₀, hε₀, hclaim⟩ := theorem3_4_claim hf hbry hτ hinf hqc
      set ε : ℝ := min (ε₀ / 2) (τ / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos hτ)
      have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
      have hε_lt_τ : ε < τ := (min_le_right _ _).trans_lt (half_lt_self hτ)
      have hτε_pos : 0 < τ - ε := sub_pos.2 hε_lt_τ
      refine ⟨(τ - ε)⁻¹, inv_pos.2 hτε_pos, ε, hε_pos, fun g hg ⟨x₀, hx₀_fr, hx₀_g⟩ hlip ↦ ?_⟩
      have hfx₀ : f x₀ = 0 := hbry hx₀_fr
      have hgx₀ : g x₀ = 0 := hx₀_g
      rw [theorem3_1_part_i_modulus hg]
      have heta_ge : ENNReal.ofReal (τ - ε) ≤ etaGlobal g := by
        rw [etaGlobal_def]
        refine le_iInf₂ fun x hx_pos ↦ Metric.le_infEDist.2 fun v hv ↦ ?_
        have hgx_top : g x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv
        obtain ⟨hdom, hlip_dist⟩ := eLipDiff.eq_effDom_and_dist_le hlip
        have hfx_top : f x ≠ ⊤ := fun ht ↦ hgx_top ((hdom x).1.1 ht)
        have hfx₀_top : f x₀ ≠ ⊤ := by rw [hfx₀]; exact EReal.coe_ne_top 0
        have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hfx_top (hf.isProper.ne_bot x)).symm
        have hxx₀_ne : x ≠ x₀ := fun h ↦ by
          rw [h, hgx₀] at hx_pos; exact lt_irrefl (0 : EReal) hx_pos
        have hdx_pos : 0 < dist x x₀ := dist_pos.2 hxx₀_ne
        have hgx_real_pos : 0 < (g x).toReal := by
          rw [← EReal.coe_toReal hgx_top (hg.isProper.ne_bot x),
            EReal.coe_pos] at hx_pos; exact hx_pos
        have hdiff := abs_le.1 (hlip_dist hfx_top hfx₀_top)
        rw [hfx₀, hgx₀, EReal.toReal_zero, sub_self, sub_zero] at hdiff
        have hfx_gt : -(ε * dist x x₀) < (f x).toReal := by linarith [hdiff.1]
        have hfx_claim : ((-(ε₀ * dist x x₀) : ℝ) : EReal) ≤ f x := by
          rw [hfx_eq, EReal.coe_le_coe_iff]; nlinarith [hdx_pos, hε_lt_ε₀]
        have h_abs_x := hclaim x₀ hx₀_fr x hfx_claim
        have hs_neg : sphereMinDirDeriv f x < 0 := by
          by_contra hge0; push Not at hge0
          have h1 : (dist x₀ x : EReal) * sphereMinDirDeriv f x <
              ((ε * dist x x₀ : ℝ) : EReal) := by
            refine (dist_mul_sphereMinDirDeriv_le_sub f hxx₀_ne.symm).trans_lt ?_
            rw [hfx₀, zero_sub, hfx_eq, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
          have hlt_top : sphereMinDirDeriv f x < (ε : EReal) := by
            rcases eq_or_ne (sphereMinDirDeriv f x) ⊤ with htop | htop
            · rw [htop, EReal.coe_mul_top_of_pos (dist_pos.2 hxx₀_ne.symm)] at h1
              exact False.elim (not_top_lt h1)
            · have hbot : sphereMinDirDeriv f x ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le hge0).ne'
              have hs_eq : sphereMinDirDeriv f x =
                  (((sphereMinDirDeriv f x).toReal : ℝ) : EReal) :=
                (EReal.coe_toReal htop hbot).symm
              rw [hs_eq, ← EReal.coe_mul, EReal.coe_lt_coe_iff, dist_comm x₀ x] at h1
              rw [hs_eq, EReal.coe_lt_coe_iff]; nlinarith [hdx_pos]
          have h_abs_lt : (sphereMinDirDeriv f x).abs < ENNReal.ofReal τ := by
            rw [ereal_abs_of_nonneg hge0]
            have htop : sphereMinDirDeriv f x ≠ ⊤ := (hlt_top.trans (EReal.coe_lt_top ε)).ne
            have hbot : sphereMinDirDeriv f x ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le hge0).ne'
            have hs_eq : sphereMinDirDeriv f x =
                (((sphereMinDirDeriv f x).toReal : ℝ) : EReal) :=
              (EReal.coe_toReal htop hbot).symm
            rw [hs_eq, EReal.coe_lt_coe_iff] at hlt_top
            rw [hs_eq, EReal.real_coe_toENNReal, ENNReal.ofReal_lt_ofReal_iff hτ]
            exact hlt_top.trans hε_lt_τ
          exact (h_abs_lt.trans_le h_abs_x).false
        have hs_le_neg_τ := le_neg_coe_of_ofReal_le_ereal_abs_of_neg hs_neg h_abs_x
        have hadd := sphereMinDirDeriv_le_add_of_eLocalLipAt hf hg hfx_top hgx_top hε_pos.le
          (eLocalLipAt_le_of_eLipDiff_le hlip.le)
        have hchain : ((-‖v‖ : ℝ) : EReal) ≤ ((-(τ - ε) : ℝ) : EReal) :=
          (neg_norm_le_sphereMinDirDeriv_of_mem_subdifferential hv).trans (hadd.trans (by
            rw [show ((-(τ - ε) : ℝ) : EReal) = ((-τ : ℝ) : EReal) + (ε : EReal) by
              rw [← EReal.coe_add]; congr 1; ring]
            exact add_le_add hs_le_neg_τ le_rfl))
        rw [EReal.coe_le_coe_iff] at hchain
        rw [edist_dist, dist_zero_left]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (ENNReal.inv_le_inv.2 heta_ge).trans_eq (ENNReal.ofReal_inv_of_pos hτε_pos).symm
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, ε, hε, hg_bound⟩
    refine ⟨c, hc, ε / 2, half_pos hε, fun x₀ hx₀ u hu ↦ ?_⟩
    have hfx₀ : f x₀ = 0 := hbry hx₀
    have hmem : x₀ ∈ frontier (solSet f) ∩
        {x : E | f x + (((ε / 2) * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal) = 0} := ⟨hx₀, by simp [hfx₀]⟩
    have hlip : eLipDiff f (fun x ↦ f x + (((ε / 2) * ⟪u, x - x₀⟫_ℝ : ℝ) : EReal)) <
        ENNReal.ofReal ε :=
      (eLipDiff_add_inner_le hf.isProper.ne_bot u x₀ hu (half_pos hε).le).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε))
    exact hg_bound _ (inner_perturbation_isGammaZero hf (ε / 2) u x₀) ⟨x₀, hmem⟩ hlip
  tfae_have 3 → 1 := by
    intro hiii
    obtain ⟨τ₀, hτ₀, hinf₀⟩ := theorem3_3_linear_perturbation_implies_i hf hbry hiii
    by_contra hnot
    obtain ⟨c, hc, ε, hε, hlin⟩ := hiii
    set ε₁ : ℝ := min ε (1 / (3 * c))
    have hε₁_pos : 0 < ε₁ := lt_min hε (by positivity)
    have hε₁_le : ε₁ ≤ ε := min_le_left _ _
    have hε₁_c : ε₁ ≤ 1 / (3 * c) := min_le_right _ _
    set τ : ℝ := min τ₀ (ε₁ / 2)
    have hτ_pos : 0 < τ := lt_min hτ₀ (half_pos hε₁_pos)
    have hinf_τ : ENNReal.ofReal τ <
        ⨅ x₀ ∈ frontier (solSet f), (sphereMinDirDeriv f x₀).abs :=
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt hinf₀
    have hnot_qc : ¬ QualificationQC f τ := fun hqc ↦ hnot ⟨τ, hτ_pos, hinf_τ, hqc⟩
    rw [qualificationQC_iff] at hnot_qc; push Not at hnot_qc
    obtain ⟨z, x, hz_mem, hx_fr, hratio, hlim_le⟩ := hnot_qc
    have hlim_lt : Filter.liminf (fun k : ℕ ↦ (sphereMinDirDeriv f (z k)).abs) atTop <
        ENNReal.ofReal ε₁ :=
      hlim_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε₁_pos).2
        ((min_le_right _ _).trans_lt (half_lt_self hε₁_pos)))
    have hfreq : ∃ᶠ k : ℕ in atTop, (sphereMinDirDeriv f (z k)).abs < ENNReal.ofReal ε₁ :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt
    have hev_ratio : ∀ᶠ k : ℕ in atTop,
        |((f (z k) - f (x k)).toReal) / dist (z k) (x k)| < ε₁ / 2 :=
      (hratio.eventually (Metric.ball_mem_nhds 0 (half_pos hε₁_pos))).mono fun _ hy ↦ by
        rwa [Real.dist_eq, sub_zero] at hy
    obtain ⟨k, hs_lt, hratio_k⟩ := (hfreq.and_eventually hev_ratio).exists
    set z₀ : E := z k; set x₀ : E := x k
    have hz₀_mem : z₀ ∈ solSet f \ frontier (solSet f) := hz_mem k
    have hx₀_fr : x₀ ∈ frontier (solSet f) := hx_fr k
    have hdzx_pos : 0 < dist z₀ x₀ := dist_pos.2 fun h ↦ hz₀_mem.2 (h ▸ hx₀_fr)
    have hfx₀ : f x₀ = 0 := hbry hx₀_fr
    have hfz₀_le0 : f z₀ ≤ 0 := mem_solSet_iff.1 hz₀_mem.1
    have hfz₀_top : f z₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hfz₀_le0
    have hfz₀_eq : f z₀ = (((f z₀).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal hfz₀_top (hf.isProper.ne_bot z₀)).symm
    have hs_top : sphereMinDirDeriv f z₀ ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.abs_top] at hs_lt; exact not_top_lt hs_lt
    have hs_bot : sphereMinDirDeriv f z₀ ≠ ⊥ := fun hb ↦ by
      rw [hb, EReal.abs_bot] at hs_lt; exact not_top_lt hs_lt
    set α : ℝ := (sphereMinDirDeriv f z₀).toReal
    have hs_eq : sphereMinDirDeriv f z₀ = (α : EReal) := (EReal.coe_toReal hs_top hs_bot).symm
    have hα_abs : |α| < ε₁ := by
      rwa [hs_eq, EReal.abs_def, ENNReal.ofReal_lt_ofReal_iff hε₁_pos] at hs_lt
    have hfz₀_lb : -(ε₁ / 2) * dist z₀ x₀ < (f z₀).toReal := by
      rw [hfx₀, sub_zero, abs_div, abs_of_pos hdzx_pos, div_lt_iff₀ hdzx_pos] at hratio_k
      linarith [(abs_lt.1 hratio_k).1]
    set h₀ : E := (dist z₀ x₀)⁻¹ • (z₀ - x₀)
    have hh₀_norm : ‖h₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hdzx_pos.le), ← dist_eq_norm,
        inv_mul_cancel₀ hdzx_pos.ne']
    set u : E := (ε₁ / ε) • h₀
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hε₁_pos hε).le, hh₀_norm, mul_one, div_le_one hε]
      exact hε₁_le
    let g : E → EReal := fun y ↦ f y + ((ε₁ * ⟪h₀, y - x₀⟫_ℝ : ℝ) : EReal)
    have hg_eq : g = fun y ↦ f y + ((ε * ⟪u, y - x₀⟫_ℝ : ℝ) : EReal) := by
      ext y; dsimp only [g]; congr 2; simp only [u, real_inner_smul_left]; field_simp [hε.ne']
    have hg : TauCeti.InGamma0 g := inner_perturbation_isGammaZero hf ε₁ h₀ x₀
    have hz₀_gpos : 0 < g z₀ := by
      have hin : ⟪h₀, z₀ - x₀⟫_ℝ = dist z₀ x₀ := by
        dsimp [h₀]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm]
        field_simp [hdzx_pos.ne']
      dsimp only [g]; rw [hfz₀_eq, hin, ← EReal.coe_add, EReal.coe_pos]
      nlinarith [hε₁_pos, hdzx_pos]
    have hg_sl : VariationalAnalysis.globalDescendingSlope g z₀ ≤ ENNReal.ofReal (2 * ε₁) := by
      let ψ : E → EReal := fun y ↦ ((ε₁ * ⟪h₀, y - x₀⟫_ℝ : ℝ) : EReal)
      have hf_sl : VariationalAnalysis.globalDescendingSlope f z₀ ≤ ENNReal.ofReal ε₁ := by
        rw [VariationalAnalysis.globalDescendingSlope_le_ofReal_iff hε₁_pos.le]
        intro y
        by_cases hy : y = z₀
        · rw [hy]; exact le_add_of_nonneg_right (by simp)
        · rcases eq_or_ne (f y) ⊤ with hyt | hyt
          · rw [hyt, EReal.top_add_coe]; exact le_top
          · have hdist := dist_mul_sphereMinDirDeriv_le_sub f hy
            rw [hs_eq, hfz₀_eq, ← EReal.coe_toReal hyt (hf.isProper.ne_bot y), ← EReal.coe_sub,
              ← EReal.coe_mul, EReal.coe_le_coe_iff] at hdist
            rw [hfz₀_eq, ← EReal.coe_toReal hyt (hf.isProper.ne_bot y), ← EReal.coe_add,
              EReal.coe_le_coe_iff]
            have hα_ge : -ε₁ ≤ α := (abs_lt.1 hα_abs).1.le
            nlinarith [dist_nonneg (x := y) (y := z₀)]
      calc VariationalAnalysis.globalDescendingSlope g z₀
          ≤ VariationalAnalysis.globalDescendingSlope f z₀ +
              VariationalAnalysis.globalDescendingSlope ψ z₀ :=
            VariationalAnalysis.globalDescendingSlope_add_le f ψ z₀
        _ ≤ ENNReal.ofReal ε₁ + ENNReal.ofReal ε₁ := add_le_add hf_sl
            (globalDescendingSlope_inner_perturbation_le hε₁_pos.le hh₀_norm.le x₀ z₀)
        _ = ENNReal.ofReal (2 * ε₁) := by
            rw [← ENNReal.ofReal_add hε₁_pos.le hε₁_pos.le, two_mul]
    have heta_le : etaGlobal g ≤ ENNReal.ofReal (2 * ε₁) := by
      rw [etaGlobal_def]
      refine iInf₂_le_of_le z₀ hz₀_gpos ?_
      rw [globalDescendingSlope_eq_infEDist_subdifferential hg
        (EReal.add_ne_top hfz₀_top (EReal.coe_ne_top _))]
      exact hg_sl
    have hmod_le : globalErrorBoundModulus g ≤ ENNReal.ofReal c := by
      rw [hg_eq]; exact hlin x₀ hx₀_fr u hu_norm
    rw [theorem3_1_part_i_modulus hg] at hmod_le
    have h_chain : ENNReal.ofReal (2 * ε₁)⁻¹ ≤ ENNReal.ofReal c := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity)]
      exact (ENNReal.inv_le_inv.2 heta_le).trans hmod_le
    rw [ENNReal.ofReal_le_ofReal_iff hc.le] at h_chain
    have h2ε₁ : 2 * ε₁ < c⁻¹ := by
      have h1 : 2 * ε₁ ≤ 2 / 3 * c⁻¹ := by
        calc 2 * ε₁ ≤ 2 * (1 / (3 * c)) := mul_le_mul_of_nonneg_left hε₁_c (by norm_num)
          _ = 2 / 3 * c⁻¹ := by ring
      linarith [mul_lt_mul_of_pos_right (by norm_num : (2 / 3 : ℝ) < 1) (inv_pos.2 hc)]
    nlinarith [mul_inv_cancel₀ hc.ne', mul_inv_cancel₀ (by positivity : 2 * ε₁ ≠ 0)]
  tfae_finish

/-! ### Exponential counterexample (Remarks 3.3(b) and 3.4) -/

private lemma exp_solSet :
    solSet (fun x : ℝ ↦ ((Real.exp x - 1 : ℝ) : EReal)) = Set.Iic 0 := by
  ext x
  simp only [mem_solSet_iff, EReal.coe_nonpos, sub_nonpos, Real.exp_le_one_iff, Set.mem_Iic]

private lemma exp_sphereMinDirDeriv (w : ℝ) :
    sphereMinDirDeriv (fun x : ℝ ↦ ((Real.exp x - 1 : ℝ) : EReal)) w =
      ((-Real.exp w : ℝ) : EReal) := by
  let f : ℝ → EReal := fun x ↦ ((Real.exp x - 1 : ℝ) : EReal)
  change sphereMinDirDeriv f w = ((-Real.exp w : ℝ) : EReal)
  have hexp_sub : Real.exp w ∈ TauCeti.subdifferential (innerₗ ℝ) f w := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    rw [innerₗ_apply_apply, real_inner_comm, RCLike.inner_apply, conj_trivial]
    have h2 : Real.exp w * (1 + (y - w)) ≤ Real.exp w * Real.exp (y - w) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y - w)]) (Real.exp_pos w).le
    rw [← Real.exp_add, add_sub_cancel] at h2
    linarith
  refine le_antisymm ?_ ?_
  · refine ereal_le_of_forall_pos_add fun δ hδ ↦ ?_
    refine (sphereMinDirDeriv_le f w (by simp : (-1 : ℝ) ∈ Metric.sphere (0 : ℝ) 1)).trans ?_
    rw [dirDeriv_def]
    set t : ℝ := δ / Real.exp w
    have ht_pos : 0 < t := div_pos hδ (Real.exp_pos w)
    refine iInf₂_le_of_le t ht_pos ?_
    have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h2 : Real.exp (-t) ≤ (1 + t)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) h1
    have h3 : (Real.exp (w + t • (-1)) - 1) - (Real.exp w - 1) =
        Real.exp w * (Real.exp (-t) - 1) := by
      rw [smul_eq_mul, mul_neg, mul_one, ← sub_eq_add_neg, Real.exp_sub, Real.exp_neg]; ring
    rw [show f (w + t • (-1)) - f w =
        (((Real.exp (w + t • (-1)) - 1) - (Real.exp w - 1) : ℝ) : EReal) by
      dsimp only [f]; rw [← EReal.coe_sub], h3, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have h4 : t⁻¹ * (Real.exp w * (Real.exp (-t) - 1)) ≤
        Real.exp w * (((1 + t)⁻¹ - 1) * t⁻¹) := by
      calc t⁻¹ * (Real.exp w * (Real.exp (-t) - 1))
          = Real.exp w * ((Real.exp (-t) - 1) * t⁻¹) := by ring
        _ ≤ Real.exp w * (((1 + t)⁻¹ - 1) * t⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (inv_pos.2 ht_pos).le)
              (Real.exp_pos w).le
    have h5 : ((1 + t)⁻¹ - 1) * t⁻¹ = -(1 + t)⁻¹ := by
      field_simp [ht_pos.ne', (show 1 + t ≠ 0 by positivity)]; ring
    have h6 : -(1 + t)⁻¹ ≤ -1 + t := by
      rw [← sub_nonneg, show -1 + t - -(1 + t)⁻¹ = (1 + t)⁻¹ * (t ^ 2) by
        field_simp [(show 1 + t ≠ 0 by positivity)]; ring]
      positivity
    have h7 : Real.exp w * (-1 + t) = -Real.exp w + δ := by
      dsimp only [t]; field_simp [(Real.exp_pos w).ne']
    nlinarith [(Real.exp_pos w).le, h4, h5, h6, h7]
  · have hsub := neg_norm_le_sphereMinDirDeriv_of_mem_subdifferential hexp_sub
    simpa [Real.norm_of_nonneg (Real.exp_pos w).le] using hsub

/-- The convex functional $f(x) = e^x - 1$ on $\mathbb{R}$ fails the asymptotic qualification
condition `(QC)` for every parameter $\tau > 0$, because
$|\inf_{|h|=1} f'(z_k, h)| = e^{z_k} \to 0$ as $z_k \to -\infty$. -/
theorem remark3_4_exp_not_qualificationQC :
    let f : ℝ → EReal := fun x ↦ ((Real.exp x - 1 : ℝ) : EReal)
    ∀ τ : ℝ, 0 < τ → ¬ QualificationQC f τ := by
  dsimp only
  let f : ℝ → EReal := fun x ↦ ((Real.exp x - 1 : ℝ) : EReal)
  intro τ hτ hqc
  have hS : solSet f = Set.Iic 0 := exp_solSet
  have hfr : frontier (solSet f) = {0} := by rw [hS, frontier_Iic]
  have hs_sphere : ∀ w : ℝ, sphereMinDirDeriv f w = ((-Real.exp w : ℝ) : EReal) :=
    exp_sphereMinDirDeriv
  let z : ℕ → ℝ := fun k ↦ -((k : ℝ) + 1)
  let x : ℕ → ℝ := fun _ ↦ 0
  have hz_mem : ∀ k : ℕ, z k ∈ solSet f \ frontier (solSet f) := fun k ↦ by
    rw [hfr, hS, Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff]
    exact ⟨by dsimp only [z]; linarith, by dsimp only [z]; linarith⟩
  have hx_fr : ∀ k : ℕ, x k ∈ frontier (solSet f) := fun _ ↦ by
    rw [hfr]; exact Set.mem_singleton 0
  have hratio : Tendsto (fun k : ℕ ↦ ((f (z k) - f (x k)).toReal) / dist (z k) (x k))
      atTop (𝓝 (0 : ℝ)) := by
    have hle : ∀ k : ℕ, |((f (z k) - f (x k)).toReal) / dist (z k) (x k)| ≤
        1 / ((k : ℝ) + 1) := fun k ↦ by
      have hfx : f (x k) = 0 := by simp only [f, x, Real.exp_zero, sub_self, EReal.coe_zero]
      rw [hfx, sub_zero]; dsimp only [f, z]
      rw [EReal.toReal_coe, Real.dist_eq, sub_zero, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hexp_le : Real.exp (-((k : ℝ) + 1)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      exact abs_le.2 ⟨by linarith [Real.exp_pos (-((k : ℝ) + 1))], by linarith⟩
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 (squeeze_zero (fun _ ↦ abs_nonneg _) hle
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have hlim_gt := (qualificationQC_iff.1 hqc) z x hz_mem hx_fr hratio
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hτ)
  have hev_le : ∀ᶠ k : ℕ in atTop,
      (sphereMinDirDeriv f (z k)).abs ≤ ENNReal.ofReal (τ / 2) := by
    rw [eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [hs_sphere (z k), EReal.abs_def, abs_neg, abs_of_pos (Real.exp_pos _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_le : Real.exp (z k) ≤ 1 / ((k : ℝ) + 2) := by
      dsimp only [z]; rw [Real.exp_neg]
      have h1 : (k : ℝ) + 2 ≤ Real.exp ((k : ℝ) + 1) := by
        linarith [Real.add_one_le_exp ((k : ℝ) + 1)]
      rw [one_div]
      exact inv_anti₀ (by positivity) h1
    have hkN : ((N : ℝ) + 1) ≤ (k : ℝ) + 2 := by
      have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk; linarith
    exact hexp_le.trans ((one_div_le_one_div_of_le (by positivity) hkN).trans hN.le)
  have hlim_le := Filter.liminf_le_of_frequently_le hev_le.frequently
  have hcontra := hlim_gt.trans_le hlim_le
  rw [ENNReal.ofReal_lt_ofReal_iff (half_pos hτ)] at hcontra
  linarith

/-- The convex functional $f(x) = e^x - 1$ on $\mathbb{R}$ satisfies the uniform boundary slope
condition at $S_f = (-\infty, 0]$, yet fails both global stability under boundary-zero
perturbations $g_\varepsilon(x) = e^x - 1 - \varepsilon x$ and the qualification condition
`(QC)`. -/
theorem remark3_3_exp_counterexample :
    let f : ℝ → EReal := fun x ↦ ((Real.exp x - 1 : ℝ) : EReal)
    TauCeti.InGamma0 f ∧ solSet f = Set.Iic 0 ∧ frontier (solSet f) = {0} ∧
      frontier (solSet f) ⊆ {x : ℝ | f x = 0} ∧
      (sphereMinDirDeriv f 0).abs = 1 ∧
      (∀ ε : ℝ, 0 < ε →
        let g : ℝ → EReal := fun x ↦ ((Real.exp x - 1 - ε * x : ℝ) : EReal)
        TauCeti.InGamma0 g ∧
          (frontier (solSet f) ∩ {x : ℝ | g x = 0}).Nonempty ∧
          ¬ (solSet f ⊆ solSet g) ∧
          eLipDiff f g ≤ ENNReal.ofReal ε ∧
          ENNReal.ofReal (2 * ε)⁻¹ ≤ globalErrorBoundModulus g) ∧
      ¬ QualificationQC f (1 / 2) := by
  dsimp only
  let f : ℝ → EReal := fun x ↦ ((Real.exp x - 1 : ℝ) : EReal)
  have hf_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp x - 1) :=
    convexOn_exp.sub (concaveOn_const 1 convex_univ)
  have hf : TauCeti.InGamma0 f :=
    TauCeti.inGamma0_coe_of_convexOn hf_conv (Real.continuous_exp.sub continuous_const)
  have hS : solSet f = Set.Iic 0 := exp_solSet
  have hfr : frontier (solSet f) = {0} := by rw [hS, frontier_Iic]
  have hbry : frontier (solSet f) ⊆ {x : ℝ | f x = 0} := fun x hx ↦ by
    rw [hfr, Set.mem_singleton_iff] at hx
    simp only [Set.mem_ofPred_eq, f, hx, Real.exp_zero, sub_self, EReal.coe_zero]
  refine ⟨hf, hS, hfr, hbry, ?_, ?_, remark3_4_exp_not_qualificationQC (1 / 2) (by norm_num)⟩
  · rw [exp_sphereMinDirDeriv 0, Real.exp_zero, EReal.abs_def]; norm_num
  · intro ε hε
    let g : ℝ → EReal := fun x ↦ ((Real.exp x - 1 - ε * x : ℝ) : EReal)
    have hg_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp x - 1 - ε * x) := by
      have hlin : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ 1 + ε * x) :=
        ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
          simp only [smul_eq_mul]
          linarith [show a * (1 + ε * x) + b * (1 + ε * y) = (a + b) + ε * (a * x + b * y) by ring,
            hab]⟩
      convert convexOn_exp.sub hlin using 1; ext x; dsimp; ring
    have hg : TauCeti.InGamma0 g :=
      TauCeti.inGamma0_coe_of_convexOn hg_conv
        ((Real.continuous_exp.sub continuous_const).sub (continuous_const.mul continuous_id))
    have hmem : (frontier (solSet f) ∩ {x : ℝ | g x = 0}).Nonempty :=
      ⟨0, by rw [hfr]; exact Set.mem_singleton 0,
        by simp only [Set.mem_ofPred_eq, g, mul_zero, Real.exp_zero, sub_self,
          EReal.coe_zero]⟩
    have hlip : eLipDiff f g ≤ ENNReal.ofReal ε := by
      have hg_eq : g = fun x ↦ f x + ((ε * ⟪(-1 : ℝ), x - 0⟫_ℝ : ℝ) : EReal) := by
        ext x; simp only [f, g, sub_zero, RCLike.inner_apply, conj_trivial, ← EReal.coe_add]
        congr 1; ring
      rw [hg_eq]; exact eLipDiff_add_inner_le hf.isProper.ne_bot (-1 : ℝ) 0 (by simp) hε.le
    set x : ℝ := min (-2 / ε) (Real.log (ε / 2)) - 1
    have hx1 : x < -2 / ε := by linarith [min_le_left (-2 / ε) (Real.log (ε / 2))]
    have hx2 : x < Real.log (ε / 2) := by linarith [min_le_right (-2 / ε) (Real.log (ε / 2))]
    have hg_pos : 0 < g x := by
      have h1 : 2 < -ε * x := by
        have := mul_lt_mul_of_pos_left hx1 hε
        rw [mul_div_cancel₀ _ hε.ne'] at this; linarith
      dsimp only [g]; rw [EReal.coe_pos]; linarith [Real.exp_pos x]
    have hnot_sub : ¬ (solSet f ⊆ solSet g) := fun hsub ↦ by
      have hx_f : x ∈ solSet f := by
        rw [hS, Set.mem_Iic]
        exact (hx1.trans (div_neg_of_neg_of_pos (by norm_num) hε)).le
      exact (hg_pos.trans_le (mem_solSet_iff.1 (hsub hx_f))).false
    have hmod_ge : ENNReal.ofReal (2 * ε)⁻¹ ≤ globalErrorBoundModulus g := by
      rw [theorem3_1_part_i_modulus hg]
      have hexp_lt : Real.exp x < ε / 2 := by
        have := Real.exp_lt_exp.2 hx2; rwa [Real.exp_log (half_pos hε)] at this
      have hv_mem : (Real.exp x - ε : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) g x := by
        rw [TauCeti.mem_subdifferential_coe_iff]
        intro y
        rw [innerₗ_apply_apply, real_inner_comm, RCLike.inner_apply, conj_trivial]
        have h2 : Real.exp x * (1 + (y - x)) ≤ Real.exp x * Real.exp (y - x) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y - x)]) (Real.exp_pos x).le
        rw [← Real.exp_add, add_sub_cancel] at h2; linarith
      have hdist_le : Metric.infEDist (0 : ℝ) (TauCeti.subdifferential (innerₗ ℝ) g x) ≤
          ENNReal.ofReal ε := by
        refine (Metric.infEDist_le_edist_of_mem hv_mem).trans ?_
        rw [edist_dist, dist_zero_left, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith [Real.exp_pos x], by linarith⟩)
      have heta_le : etaGlobal g ≤ ENNReal.ofReal ε := by
        rw [etaGlobal_def]; exact iInf₂_le_of_le x hg_pos hdist_le
      have hinv : ENNReal.ofReal ε⁻¹ ≤ (etaGlobal g)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos hε]
        exact ENNReal.inv_le_inv.2 heta_le
      exact (ENNReal.ofReal_le_ofReal (inv_anti₀ hε (by linarith))).trans hinv
    exact ⟨hg, hmem, hnot_sub, hlip, hmod_ge⟩

end Papers.arxiv_2110_11818

end

end
