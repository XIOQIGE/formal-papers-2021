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

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import PaperLib.Optimization.VariationalAnalysis.ConvexErrorBound
import PaperLib.Optimization.VariationalAnalysis.GlobalSlope.Variational
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Error Bound Preliminaries and Subdifferential Regularity Moduli for a Single Inequality

Formalization of Lemma 2.1, Theorem 3.1(i)–(iii), Proposition 3.1, and Remark 3.1 of
Wei–Théra–Yao (`arXiv:2110.11818v2`) for a single proper lower semicontinuous convex functional
$f \in \Gamma_0(E)$ on a finite-dimensional real inner product space.

## Main declarations

- `Papers.arxiv_2110_11818.lemma2_1`, `Papers.arxiv_2110_11818.lemma2_1_of_gt_bot`,
  `Papers.arxiv_2110_11818.lemma2_1_infDist`, and
  `Papers.arxiv_2110_11818.lemma2_1_bot_witness`:
  Azé–Corvellec–type formula $d(0, \partial f(\bar x)) = -\inf_{\|h\| = 1} f'(\bar x, h)$ whenever
  $\inf_{\|h\| = 1} f'(\bar x, h) < 0$, together with the finite-slope nonemptiness variant,
  real-valued `Metric.infDist` version, and a non-vacuity witness for the
  $\inf_{\|h\| = 1} f'(\bar x, h) = -\infty$ regime.
- `Papers.arxiv_2110_11818.theorem3_1_part_i_modulus`,
  `Papers.arxiv_2110_11818.theorem3_1_part_i`,
  `Papers.arxiv_2110_11818.theorem3_1_part_ii_of_mem_solSet`,
  `Papers.arxiv_2110_11818.theorem3_1_part_ii`,
  `Papers.arxiv_2110_11818.theorem3_1_part_iii`: global and local subdifferential
  characterizations $\tau_{\min}(f) = \eta(f)^{-1}$ and
  $\tau_{\min}(f, \bar x) = \eta(f, \bar x)^{-1}$, plus localization
  $\tau_{\min}(f) = \sup_{\bar x \in \mathrm{bdry}(S_f)} \tau_{\min}(f, \bar x)$.
- `Papers.arxiv_2110_11818.proposition3_1`: sufficient directional-derivative criterion
  $\inf_{\|h\| = 1} f'(\bar x, h) \ne 0$ for a local error bound at $\bar x \in S_f$ with modulus
  bound $|\inf_{\|h\| = 1} f'(\bar x, h)|^{-1}$.
- `Papers.arxiv_2110_11818.remark3_1_unique_sol` and
  `Papers.arxiv_2110_11818.remark3_1_zero_const`: uniqueness of the solution when
  $f(\bar x) = 0$ and $\inf_{\|h\| = 1} f'(\bar x, h) > 0$, and the zero constant function witness
  showing the criterion is sufficient but not necessary.

## Source correspondence

Formalizes Lemma 2.1 (`ojmo-sample.tex:188-195`), Theorem 3.1 (`ojmo-sample.tex:268-286`),
Proposition 3.1 (`ojmo-sample.tex:299-306`), and Remark 3.1 (`ojmo-sample.tex:326-327`) of
`arXiv:2110.11818v2`.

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

private lemma convexOn_mul_norm_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (x₀ : E) :
    ConvexOn ℝ Set.univ (fun z : E ↦ r * ‖z - x₀‖) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub : a • u + b • v - x₀ = a • (u - x₀) + b • (v - x₀) := by
    calc a • u + b • v - x₀ = a • u + b • v - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (u - x₀) + b • (v - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub]
  have htri : ‖a • (u - x₀) + b • (v - x₀)‖ ≤ a * ‖u - x₀‖ + b * ‖v - x₀‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  calc r * ‖a • (u - x₀) + b • (v - x₀)‖
      ≤ r * (a * ‖u - x₀‖ + b * ‖v - x₀‖) := mul_le_mul_of_nonneg_left htri hr
    _ = a * (r * ‖u - x₀‖) + b * (r * ‖v - x₀‖) := by ring

private lemma infEDist_eq_edist_of_eq_metricProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) (hS_conv : Convex ℝ S) {x p : E}
    (hp : p = Optimization.metricProj S x) :
    Metric.infEDist x S = edist x p := by
  refine le_antisymm ?_ (Metric.le_infEDist.2 fun y hy ↦ ?_)
  · exact Metric.infEDist_le_edist_of_mem
      (hp ▸ Optimization.metricProj_mem hS_ne hS_closed hS_conv x)
  · have hvi : ⟪x - p, y - p⟫_ℝ ≤ 0 :=
      hp ▸ Optimization.inner_sub_metricProj_le_zero hS_ne hS_closed hS_conv x hy
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hid : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫_ℝ + ‖y - p‖ ^ 2 := by
        rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
      linarith [sq_nonneg ‖y - p‖]
    have hdist : dist x p ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal hdist

private lemma infEDist_subdifferential_eq_iInf_topDualPairing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → EReal) (z : E) :
    Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f z) =
      ⨅ ξ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip f z, ENNReal.ofReal ‖ξ‖ := by
  refine le_antisymm (le_iInf₂ fun ξ hξ ↦ ?_) (Metric.le_infEDist.2 fun v hv ↦ ?_)
  · set v : E := (InnerProductSpace.toDual ℝ E).symm ξ
    have hv : v ∈ TauCeti.subdifferential (innerₗ E) f z := by
      rw [← TauCeti.mem_subdifferential_topDualPairing_toDual_iff]
      simpa [v] using hξ
    refine (Metric.infEDist_le_edist_of_mem hv).trans_eq ?_
    rw [edist_dist, dist_zero_left]
    congr 1
    simp [v]
  · have hξ := TauCeti.mem_subdifferential_topDualPairing_toDual_iff.2 hv
    refine (iInf₂_le (InnerProductSpace.toDual ℝ E v) hξ).trans_eq ?_
    rw [edist_dist, dist_zero_left, (InnerProductSpace.toDual ℝ E).norm_map v]

private lemma exists_slope_le_of_lt_infEDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) {lam : ℝ} (hlam : 0 < lam) {x : E}
    (hx_pos : 0 < f x) (hx_top : f x ≠ ⊤)
    (hlt : ENNReal.ofReal lam⁻¹ * (f x).toENNReal < Metric.infEDist x (solSet f)) :
    ∃ z : E, 0 < f z ∧ f z ≠ ⊤ ∧
      ENNReal.ofReal (dist x z) ≤ ENNReal.ofReal lam⁻¹ * (f x).toENNReal ∧
      Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f z) ≤ ENNReal.ofReal lam := by
  let fpos : E → EReal := fun w ↦ max (f w) 0
  have hfpos_prop : TauCeti.IsProper fpos := TauCeti.isProper_iff.2
    ⟨fun w ↦ ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_max_right (f w) 0)),
     ⟨x, by simp [fpos, hx_top]⟩⟩
  have hfpos_lsc : LowerSemicontinuous fpos :=
    hf.lowerSemicontinuous.sup lowerSemicontinuous_const
  have hfpos_bdd : ∃ m : ℝ, ∀ w : E, (m : EReal) ≤ fpos w :=
    ⟨0, fun w ↦ le_max_right (f w) 0⟩
  have hx_fpos : fpos x ≠ ⊤ := by simp [fpos, hx_top]
  obtain ⟨z, hz_top, hz_sl, hz_le⟩ :=
    VariationalAnalysis.exists_globalDescendingSlope_le_and_add_mul_dist_le
      hfpos_prop hfpos_lsc hfpos_bdd hx_fpos hlam
  have hz_ftop : f z ≠ ⊤ := fun ht ↦ hz_top (by simp [fpos, ht])
  have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hx_top (hf.isProper.ne_bot x)).symm
  have hfx_pos : 0 < (f x).toReal := by
    rwa [hfx_eq, EReal.coe_pos] at hx_pos
  have hfx_enn : (f x).toENNReal = ENNReal.ofReal (f x).toReal := by
    conv_lhs => rw [hfx_eq, EReal.real_coe_toENNReal]
  have hdist_le : dist x z ≤ lam⁻¹ * (f x).toReal := by
    have h1 : ((lam * dist x z : ℝ) : EReal) ≤ fpos z + ((lam * dist x z : ℝ) : EReal) :=
      le_add_of_nonneg_left (le_max_right (f z) 0)
    have h2 : fpos z + ((lam * dist x z : ℝ) : EReal) ≤ ((f x).toReal : EReal) := by
      refine hz_le.trans_eq ?_
      dsimp [fpos]
      rw [max_eq_left hx_pos.le, ← hfx_eq]
    have h3 : lam * dist x z ≤ (f x).toReal := EReal.coe_le_coe_iff.1 (h1.trans h2)
    calc dist x z = lam⁻¹ * (lam * dist x z) := by field_simp [hlam.ne']
      _ ≤ lam⁻¹ * (f x).toReal := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hlam.le)
  have hdist_enn : ENNReal.ofReal (dist x z) ≤ ENNReal.ofReal lam⁻¹ * (f x).toENNReal := by
    rw [hfx_enn, ← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le)]
    exact ENNReal.ofReal_le_ofReal hdist_le
  have hz_not_mem : z ∉ solSet f := by
    intro hzS
    have hle : Metric.infEDist x (solSet f) ≤ edist x z :=
      Metric.infEDist_le_edist_of_mem hzS
    rw [edist_dist] at hle
    exact (hlt.trans_le (hle.trans hdist_enn)).false
  have hz_pos : 0 < f z := by
    rw [mem_solSet_iff, not_le] at hz_not_mem
    exact hz_not_mem
  have hU : {w : E | (0 : EReal) < f w} ∈ 𝓝 z :=
    (hf.lowerSemicontinuous.isOpen_preimage 0).mem_nhds hz_pos
  have hslope_eq : TauCeti.descendingSlope fpos z = TauCeti.descendingSlope f z := by
    rw [TauCeti.descendingSlope_def, TauCeti.descendingSlope_def]
    refine Filter.limsup_congr ?_
    filter_upwards [nhdsWithin_le_nhds hU] with w (hw : (0 : EReal) < f w)
    have hfz_eq : fpos z = f z := max_eq_left hz_pos.le
    have hfw_eq : fpos w = f w := max_eq_left hw.le
    rw [hfz_eq, hfw_eq]
  have hgslope_le : VariationalAnalysis.globalDescendingSlope f z ≤ ENNReal.ofReal lam := by
    rw [← VariationalAnalysis.descendingSlope_eq_globalDescendingSlope_of_convex
        hf.convex_epigraph hf.isProper.ne_bot hz_ftop,
      ← hslope_eq]
    exact (VariationalAnalysis.descendingSlope_le_globalDescendingSlope fpos z).trans hz_sl
  have hinf_le : Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f z) ≤
      ENNReal.ofReal lam := by
    rw [infEDist_subdifferential_eq_iInf_topDualPairing,
      ← VariationalAnalysis.globalDescendingSlope_eq_iInf_subdifferential
        hf.convex_epigraph hf.isProper.ne_bot hz_ftop]
    exact hgslope_le
  exact ⟨z, hz_pos, hz_ftop, hdist_enn, hinf_le⟩

private lemma frontier_metricProj_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) (hS_ne : (solSet f).Nonempty) {x : E}
    (hx : x ∉ solSet f) :
    Optimization.metricProj (solSet f) x ∈ frontier (solSet f) := by
  set p := Optimization.metricProj (solSet f) x
  have hS_cl : IsClosed (solSet f) := isClosed_solSet_of_isGammaZero hf
  have hS_cv : Convex ℝ (solSet f) := convex_solSet_of_isGammaZero hf
  have hp_mem : p ∈ solSet f :=
    Optimization.metricProj_mem hS_ne hS_cl hS_cv x
  rw [hS_cl.frontier_eq]
  refine ⟨hp_mem, fun hp_int ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp_int
  have hball' : Metric.ball p ε ⊆ solSet f := hball.trans interior_subset
  have hne : x - p ≠ 0 := sub_ne_zero.2 fun heq ↦ hx (heq ▸ hp_mem)
  have hnorm_pos : 0 < ‖x - p‖ := norm_pos_iff.2 hne
  set t : ℝ := ε / (2 * ‖x - p‖)
  have ht_pos : 0 < t := div_pos hε (by positivity)
  set y : E := p + t • (x - p)
  have hy_ball : y ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, show y - p = t • (x - p) by simp [y], norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    calc t * ‖x - p‖ = ε / 2 := by dsimp [t]; field_simp [hnorm_pos.ne']
      _ < ε := half_lt_self hε
  have hy_mem : y ∈ solSet f := hball' hy_ball
  have hvi : ⟪x - p, y - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hS_ne hS_cl hS_cv x hy_mem
  rw [show y - p = t • (x - p) by simp [y], real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hvi
  have hpos : 0 < t * ‖x - p‖ ^ 2 := mul_pos ht_pos (sq_pos_of_pos hnorm_pos)
  linarith

private lemma ofReal_inv_le_edist_of_error_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    (hS_ne : (solSet f).Nonempty) {τ : ℝ} (hτ : 0 < τ) {x : E} (hx_pos : 0 < f x)
    (hx_bound : Metric.infEDist x (solSet f) ≤ ENNReal.ofReal τ * (max (f x) 0).toENNReal)
    {v : E} (hv : v ∈ TauCeti.subdifferential (innerₗ E) f x) :
    ENNReal.ofReal τ⁻¹ ≤ edist (0 : E) v := by
  have hx_top : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv
  have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hx_top (hf.isProper.ne_bot x)).symm
  have hfx_pos : 0 < (f x).toReal := by rwa [hfx_eq, EReal.coe_pos] at hx_pos
  have hfx_enn : (max (f x) 0).toENNReal = ENNReal.ofReal (f x).toReal := by
    rw [max_eq_left hx_pos.le]
    conv_lhs => rw [hfx_eq, EReal.real_coe_toENNReal]
  have hinf_le : Metric.infDist x (solSet f) ≤ τ * (f x).toReal := by
    rw [hfx_enn, ← ENNReal.ofReal_mul hτ.le] at hx_bound
    change (Metric.infEDist x (solSet f)).toReal ≤ _
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hτ.le hfx_pos.le) hx_bound
  have hreal_le : (f x).toReal ≤ ‖v‖ * (τ * (f x).toReal) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt_dist : Metric.infDist x (solSet f) < Metric.infDist x (solSet f) +
        ε / (‖v‖ + 1) := lt_add_of_pos_right _ (div_pos hε (by positivity))
    obtain ⟨y, hyS, hy_dist⟩ := (Metric.infDist_lt_iff hS_ne).1 hlt_dist
    rw [mem_solSet_iff] at hyS
    have hy_top : f y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hyS
    have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv hy_top
    rw [innerₗ_apply_apply, real_inner_comm] at hsub
    have hfy_le : (f y).toReal ≤ 0 := by
      have hfy_eq : f y = (((f y).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hy_top (hf.isProper.ne_bot y)).symm
      rwa [hfy_eq, EReal.coe_nonpos] at hyS
    have hcs : ⟪v, x - y⟫_ℝ ≤ ‖v‖ * dist x y := by
      rw [dist_eq_norm]; exact real_inner_le_norm v (x - y)
    have hneg_in : ⟪v, y - x⟫_ℝ = -⟪v, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hdist_bnd : ‖v‖ * dist x y ≤ ‖v‖ * (τ * (f x).toReal + ε / (‖v‖ + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg v)
    have heps_bnd : ‖v‖ * (ε / (‖v‖ + 1)) ≤ ε := by
      have h1 : ‖v‖ / (‖v‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      calc ‖v‖ * (ε / (‖v‖ + 1)) = (‖v‖ / (‖v‖ + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h1 hε.le
        _ = ε := one_mul ε
    nlinarith
  have h1_le : 1 ≤ ‖v‖ * τ := by
    have hle : (1 : ℝ) * (f x).toReal ≤ (‖v‖ * τ) * (f x).toReal := by linarith
    exact le_of_mul_le_mul_right hle hfx_pos
  have hinv_le : τ⁻¹ ≤ ‖v‖ := by
    rw [inv_le_iff_one_le_mul₀ hτ]; linarith
  rw [edist_dist, dist_zero_left]
  exact ENNReal.ofReal_le_ofReal hinv_le

private lemma infEDist_le_of_forall_slope_gt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) {r : ℝ} (hr_pos : 0 < r) (x : E)
    (hgt : ∀ z : E, 0 < f z → f z ≠ ⊤ →
      ENNReal.ofReal (dist x z) < Metric.infEDist x (solSet f) →
      ENNReal.ofReal r⁻¹ < Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f z)) :
    Metric.infEDist x (solSet f) ≤ ENNReal.ofReal r * (max (f x) 0).toENNReal := by
  rcases le_or_gt (f x) 0 with hx0 | hx_pos
  · rw [Metric.infEDist_zero_of_mem (mem_solSet_iff.2 hx0)]
    exact zero_le
  · rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
    · rw [max_eq_left hx_pos.le, hx_top, EReal.toENNReal_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hr_pos).ne']
      exact le_top
    · by_contra hnot
      push Not at hnot
      have hnot' : ENNReal.ofReal r⁻¹⁻¹ * (f x).toENNReal < Metric.infEDist x (solSet f) := by
        simpa [max_eq_left hx_pos.le, inv_inv r] using hnot
      obtain ⟨z, hz_pos, hz_top, hz_dist, hz_inf⟩ :=
        exists_slope_le_of_lt_infEDist hf (inv_pos.2 hr_pos) hx_pos hx_top hnot'
      exact ((hgt z hz_pos hz_top (hz_dist.trans_lt hnot')).trans_le hz_inf).false

end Helpers

/-! ### Lemma 2.1 -/

/-- If $f \in \Gamma_0(E)$, $x_0 \in \mathrm{dom}(f)$, and $\inf_{\|h\| = 1} f'(x_0, h) < 0$,
then $d(0, \partial f(x_0)) = -\inf_{\|h\| = 1} f'(x_0, h)$ in `EReal` (including the infinite-slope
case $\inf_{\|h\| = 1} f'(x_0, h) = -\infty$, where $\partial f(x_0) = \emptyset$ and both sides
equal $+\infty$). -/
theorem lemma2_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) (hneg : sphereMinDirDeriv f x₀ < 0) :
    (Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x₀) : EReal) =
      -sphereMinDirDeriv f x₀ := by
  rcases eq_or_ne (sphereMinDirDeriv f x₀) ⊥ with hbot | hbot
  · have hempty : TauCeti.subdifferential (innerₗ E) f x₀ = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hv
      have hle := neg_norm_le_sphereMinDirDeriv_of_mem_subdifferential hv
      rw [hbot] at hle
      exact (EReal.bot_lt_coe (-‖v‖)).not_ge hle
    rw [hempty, Metric.infEDist_empty, EReal.coe_ennreal_top, hbot, EReal.neg_bot]
  · have hs_bot : sphereMinDirDeriv f x₀ ≠ ⊥ := (lt_of_le_of_ne bot_le hbot.symm).ne'
    have hs_top : sphereMinDirDeriv f x₀ ≠ ⊤ := (hneg.trans (EReal.coe_lt_top 0)).ne
    set r : ℝ := -(sphereMinDirDeriv f x₀).toReal
    have hs_eq : sphereMinDirDeriv f x₀ = ((-r : ℝ) : EReal) := by
      rw [show -r = (sphereMinDirDeriv f x₀).toReal by dsimp [r]; ring]
      exact (EReal.coe_toReal hs_top hs_bot).symm
    have hr_pos : 0 < r := by
      have hlt : ((-r : ℝ) : EReal) < ((0 : ℝ) : EReal) := by simpa [hs_eq] using hneg
      rw [EReal.coe_lt_coe_iff] at hlt
      linarith
    have hneg_eq : -sphereMinDirDeriv f x₀ = (r : EReal) := by
      rw [hs_eq, ← EReal.coe_neg, neg_neg]
    let g₂ : E → EReal := fun z ↦ ((r * ‖z - x₀‖ : ℝ) : EReal)
    have hg₂_conv : ConvexOn ℝ Set.univ (fun z : E ↦ r * ‖z - x₀‖) :=
      convexOn_mul_norm_sub hr_pos.le x₀
    have hg₂_epi : Convex ℝ {q : E × ℝ | g₂ q.1 ≤ q.2} := by
      simpa [g₂] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg₂_conv
    have hprop_sum : TauCeti.IsProper (f + g₂) := TauCeti.isProper_iff.2
      ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨hf.isProper.ne_bot z, EReal.coe_ne_bot _⟩,
       ⟨x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩⟩
    have hmin : ∀ z : E, (f + g₂) x₀ ≤ (f + g₂) z := fun z ↦ by
      by_cases hzx : z = x₀
      · subst hzx; exact le_rfl
      · have hg₂_x₀ : g₂ x₀ = 0 := by simp [g₂]
        change f x₀ + g₂ x₀ ≤ f z + g₂ z
        rw [hg₂_x₀, add_zero]
        rcases eq_or_ne (f z) ⊤ with hfz | hfz
        · rw [hfz, EReal.top_add_coe]; exact le_top
        · have hdist := dist_mul_sphereMinDirDeriv_le_sub f hzx
          rw [hs_eq, dist_eq_norm,
            ← EReal.coe_toReal hx₀ (hf.isProper.ne_bot x₀),
            ← EReal.coe_toReal hfz (hf.isProper.ne_bot z),
            ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hdist
          rw [← EReal.coe_toReal hx₀ (hf.isProper.ne_bot x₀),
            ← EReal.coe_toReal hfz (hf.isProper.ne_bot z)]
          dsimp only [g₂]
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith
    have hzero_mem : (0 : E) ∈ TauCeti.subdifferential (innerₗ E) (f + g₂) x₀ :=
      (TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ E) hprop_sum x₀).2 hmin
    have hqual : ∃ z₀ : E, f z₀ ≠ ⊤ ∧ g₂ z₀ ≠ ⊤ ∧ ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, g₂ w ≤ M := by
      refine ⟨x₀, hx₀, EReal.coe_ne_top _, 1, ?_⟩
      have hcont : Continuous (fun w : E ↦ r * ‖w - x₀‖) :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      have hev : ∀ᶠ w in 𝓝 x₀, r * ‖w - x₀‖ < 1 :=
        (hcont.tendsto x₀).eventually (gt_mem_nhds (by simp))
      exact hev.mono fun _ hw ↦ EReal.coe_le_coe_iff.2 hw.le
    rw [TauCeti.subdifferential_innerₗ_add_eq hf.convex_epigraph hg₂_epi hf.isProper.ne_bot
        (fun _ ↦ EReal.coe_ne_bot _) hqual x₀] at hzero_mem
    have hg₂_sub : TauCeti.subdifferential (innerₗ E) g₂ x₀ = Metric.closedBall 0 r :=
      VariationalAnalysis.subdifferential_innerₗ_mul_norm_sub_self hr_pos.le x₀
    rw [hg₂_sub, Set.mem_add] at hzero_mem
    obtain ⟨v, hv, w, hw, hvw⟩ := hzero_mem
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hv_norm : ‖v‖ ≤ r := by
      rw [eq_neg_of_add_eq_zero_left hvw, norm_neg]
      exact hw
    have hupper : Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x₀) ≤
        ENNReal.ofReal r := by
      refine (Metric.infEDist_le_edist_of_mem hv).trans ?_
      rw [edist_dist, dist_zero_left]
      exact ENNReal.ofReal_le_ofReal hv_norm
    have hlower : ENNReal.ofReal r ≤
        Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x₀) := by
      refine Metric.le_infEDist.2 fun u hu ↦ ?_
      have hneg_u := neg_norm_le_sphereMinDirDeriv_of_mem_subdifferential hu
      rw [hs_eq, EReal.coe_le_coe_iff] at hneg_u
      rw [edist_dist, dist_zero_left]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hinf_eq : Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x₀) =
        ENNReal.ofReal r := le_antisymm hupper hlower
    rw [hinf_eq, EReal.coe_ennreal_ofReal, max_eq_left hr_pos.le, hneg_eq]

/-- If $f \in \Gamma_0(E)$, $x_0 \in \mathrm{dom}(f)$, and
$-\infty < \inf_{\|h\| = 1} f'(x_0, h) < 0$, then $\partial f(x_0)$ is nonempty and
$d(0, \partial f(x_0)) = -\inf_{\|h\| = 1} f'(x_0, h)$ in `EReal`. -/
theorem lemma2_1_of_gt_bot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    (hbot : ⊥ < sphereMinDirDeriv f x₀) (hneg : sphereMinDirDeriv f x₀ < 0) :
    (TauCeti.subdifferential (innerₗ E) f x₀).Nonempty ∧
      (Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x₀) : EReal) =
        -sphereMinDirDeriv f x₀ := by
  have h := lemma2_1 hf hx₀ hneg
  refine ⟨?_, h⟩
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  rw [hempty, Metric.infEDist_empty, EReal.coe_ennreal_top] at h
  exact hbot.ne' (EReal.neg_eq_top_iff.1 h.symm)

/-- Real-valued distance formula `Metric.infDist 0 (∂f(x₀)) = -(sphereMinDirDeriv f x₀).toReal`
when $f \in \Gamma_0(E)$, $x_0 \in \mathrm{dom}(f)$, and
$-\infty < \inf_{\|h\| = 1} f'(x_0, h) < 0$. -/
theorem lemma2_1_infDist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤)
    (hbot : ⊥ < sphereMinDirDeriv f x₀) (hneg : sphereMinDirDeriv f x₀ < 0) :
    Metric.infDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x₀) =
      -(sphereMinDirDeriv f x₀).toReal := by
  have h := lemma2_1 hf hx₀ hneg
  have hs_bot : sphereMinDirDeriv f x₀ ≠ ⊥ := hbot.ne'
  have hs_top : sphereMinDirDeriv f x₀ ≠ ⊤ := (hneg.trans (EReal.coe_lt_top 0)).ne
  have hs_coe : -sphereMinDirDeriv f x₀ = ((-(sphereMinDirDeriv f x₀).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal hs_top hs_bot]
    rw [← EReal.coe_neg]
  rw [hs_coe] at h
  have h_edist : Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x₀) =
      ENNReal.ofReal (-(sphereMinDirDeriv f x₀).toReal) := by
    have h' := congrArg EReal.toENNReal h
    simpa [EReal.toENNReal_coe, EReal.real_coe_toENNReal] using h'
  have h_nonneg : 0 ≤ -(sphereMinDirDeriv f x₀).toReal := by
    have h0 : ((0 : ℝ) : EReal) ≤ ((-(sphereMinDirDeriv f x₀).toReal : ℝ) : EReal) := by
      rw [← hs_coe]
      exact EReal.neg_nonneg.2 hneg.le
    exact EReal.coe_le_coe_iff.1 h0
  change (Metric.infEDist (0 : E) (TauCeti.subdifferential (innerₗ E) f x₀)).toReal = _
  rw [h_edist, ENNReal.toReal_ofReal h_nonneg]

/-- Non-vacuity witness for the infinite-slope regime $\inf_{\|h\| = 1} f'(x_0, h) = -\infty$:
the function $f(x) = -\sqrt{x}$ for $x \ge 0$ (and $+\infty$ for $x < 0$) lies in
$\Gamma_0(\mathbb{R})$ with $f(0) = 0$, $\inf_{|h| = 1} f'(0, h) = -\infty$,
$\partial f(0) = \emptyset$, and $d(0, \partial f(0)) = +\infty = -\inf_{|h| = 1} f'(0, h)$. -/
theorem lemma2_1_bot_witness :
    let f : ℝ → EReal := fun x ↦ if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤
    TauCeti.InGamma0 f ∧ f 0 = 0 ∧ sphereMinDirDeriv f 0 = ⊥ ∧
      TauCeti.subdifferential (innerₗ ℝ) f 0 = ∅ ∧
      (Metric.infEDist (0 : ℝ) (TauCeti.subdifferential (innerₗ ℝ) f 0) : EReal) =
        -sphereMinDirDeriv f 0 := by
  intro f
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_iff.2
    ⟨fun x ↦ by
      dsimp only [f]
      split_ifs
      · exact EReal.coe_ne_bot _
      · exact top_ne_bot,
     ⟨0, by simp [f]⟩⟩
  have hf_conv : Convex ℝ {p : ℝ × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    change f (a * p.1 + b * q.1) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    have hp0 : 0 ≤ p.1 := by
      by_contra hlt
      have htop : f p.1 = ⊤ := by simp [f, hlt]
      exact (EReal.coe_ne_top p.2) (top_le_iff.1 (htop ▸ hp))
    have hq0 : 0 ≤ q.1 := by
      by_contra hlt
      have htop : f q.1 = ⊤ := by simp [f, hlt]
      exact (EReal.coe_ne_top q.2) (top_le_iff.1 (htop ▸ hq))
    have hp_le : -Real.sqrt p.1 ≤ p.2 := by
      have h : ((-Real.sqrt p.1 : ℝ) : EReal) ≤ (p.2 : EReal) := by
        simpa [f, hp0] using hp
      exact EReal.coe_le_coe_iff.1 h
    have hq_le : -Real.sqrt q.1 ≤ q.2 := by
      have h : ((-Real.sqrt q.1 : ℝ) : EReal) ≤ (q.2 : EReal) := by
        simpa [f, hq0] using hq
      exact EReal.coe_le_coe_iff.1 h
    have hcomb0 : 0 ≤ a * p.1 + b * q.1 := by positivity
    have hsqrt_le : a * Real.sqrt p.1 + b * Real.sqrt q.1 ≤ Real.sqrt (a * p.1 + b * q.1) := by
      have hsq : (a * Real.sqrt p.1 + b * Real.sqrt q.1) ^ 2 ≤ a * p.1 + b * q.1 := by
        have hdiff : (a + b) * (a * p.1 + b * q.1) -
            (a * Real.sqrt p.1 + b * Real.sqrt q.1) ^ 2 =
            a * b * (Real.sqrt p.1 - Real.sqrt q.1) ^ 2 := by
          calc (a + b) * (a * p.1 + b * q.1) - (a * Real.sqrt p.1 + b * Real.sqrt q.1) ^ 2
              = (a + b) * (a * (Real.sqrt p.1) ^ 2 + b * (Real.sqrt q.1) ^ 2) -
                  (a * Real.sqrt p.1 + b * Real.sqrt q.1) ^ 2 := by
                rw [Real.sq_sqrt hp0, Real.sq_sqrt hq0]
            _ = a * b * (Real.sqrt p.1 - Real.sqrt q.1) ^ 2 := by ring
        have hnn : 0 ≤ a * b * (Real.sqrt p.1 - Real.sqrt q.1) ^ 2 := by positivity
        rw [hab, one_mul] at hdiff
        linarith
      exact Real.le_sqrt_of_sq_le hsq
    simp only [f, hcomb0, ↓reduceIte, EReal.coe_le_coe_iff]
    nlinarith
  have hf_lsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have hempty : f ⁻¹' Set.Iic ⊥ = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        exact fun hle ↦ hf_prop.ne_bot x (le_bot_iff.1 hle)
      rw [hempty]
      exact isClosed_empty
    | top =>
      have huniv : f ⁻¹' Set.Iic ⊤ = Set.univ := by ext x; simp
      rw [huniv]
      exact isClosed_univ
    | coe r =>
      have hset : f ⁻¹' Set.Iic (r : EReal) =
          Set.Ici (0 : ℝ) ∩ {x : ℝ | -Real.sqrt x ≤ r} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_Ici, f]
        split_ifs with hx
        · simp only [hx, EReal.coe_le_coe_iff, true_and, Set.mem_ofPred_eq]
        · simp [hx]
      rw [hset]
      exact isClosed_Ici.inter (isClosed_le Real.continuous_sqrt.neg continuous_const)
  have hf : TauCeti.InGamma0 f :=
    TauCeti.inGamma0_iff.2 ⟨hf_prop, hf_conv, hf_lsc⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hbot : sphereMinDirDeriv f 0 = ⊥ := by
    rw [EReal.eq_bot_iff_forall_lt]
    intro r
    have h1_mem : (1 : ℝ) ∈ Metric.sphere (0 : ℝ) 1 := by simp
    refine (sphereMinDirDeriv_le f 0 h1_mem).trans_lt ?_
    set c : ℝ := max (-r) 0 + 1
    have hc_pos : 0 < c := by positivity
    set t : ℝ := c⁻¹ ^ 2
    have ht_pos : 0 < t := by positivity
    have hle : dirDeriv f 0 1 ≤ ((t⁻¹ : ℝ) : EReal) * (f (0 + t • (1 : ℝ)) - f 0) := by
      rw [dirDeriv_def]
      exact iInf₂_le t ht_pos
    have hval : ((t⁻¹ : ℝ) : EReal) * (f (0 + t • (1 : ℝ)) - f 0) = ((-c : ℝ) : EReal) := by
      have harg : (0 : ℝ) + t • (1 : ℝ) = t := by simp
      rw [harg, hf0, sub_zero]
      simp only [f, ht_pos.le, ↓reduceIte, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      have hsqrt : Real.sqrt t = c⁻¹ := Real.sqrt_sq (inv_nonneg.2 hc_pos.le)
      rw [hsqrt]
      dsimp only [t]
      field_simp [hc_pos.ne']
    rw [hval] at hle
    have hcr : -c < r := by
      have h1 : -r ≤ max (-r) 0 := le_max_left _ _
      dsimp only [c]
      linarith
    exact hle.trans_lt (EReal.coe_lt_coe_iff.2 hcr)
  have hempty : TauCeti.subdifferential (innerₗ ℝ) f 0 = ∅ := by
    ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hv
    have hle := neg_norm_le_sphereMinDirDeriv_of_mem_subdifferential hv
    rw [hbot] at hle
    exact (EReal.bot_lt_coe (-‖v‖)).not_ge hle
  have heq : (Metric.infEDist (0 : ℝ) (TauCeti.subdifferential (innerₗ ℝ) f 0) : EReal) =
      -sphereMinDirDeriv f 0 :=
    lemma2_1 hf (by rw [hf0]; exact EReal.coe_ne_top 0) (by rw [hbot]; exact EReal.bot_lt_coe 0)
  exact ⟨hf, hf0, hbot, hempty, heq⟩

/-! ### Theorem 3.1 -/

/-- Global subdifferential modulus identity for $f \in \Gamma_0(E)$:
$\tau_{\min}(f) = [\eta(f)]^{-1}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem theorem3_1_part_i_modulus {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) :
    globalErrorBoundModulus f = (etaGlobal f)⁻¹ := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, -, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have hr_pos : 0 < r := ENNReal.ofReal_pos.1 (bot_le.trans_lt hr_gt)
    have hlam_lt : ENNReal.ofReal r⁻¹ < etaGlobal f := by
      have h1 : (ENNReal.ofReal r)⁻¹ < etaGlobal f := ENNReal.inv_lt_iff_inv_lt.1 hr_gt
      rwa [ENNReal.ofReal_inv_of_pos hr_pos]
    have hbound : HasGlobalErrorBoundWith f r := by
      rw [hasGlobalErrorBoundWith_iff]
      intro x
      refine infEDist_le_of_forall_slope_gt hf hr_pos x fun z hz_pos _ _ ↦ ?_
      exact hlam_lt.trans_le (by rw [etaGlobal_def]; exact iInf₂_le z hz_pos)
    have hmod_le : globalErrorBoundModulus f ≤ ENNReal.ofReal r :=
      globalErrorBoundModulus_le hr_pos hbound
    exact (hr_lt.trans_le hmod_le).false
  · rw [globalErrorBoundModulus_def]
    refine le_iInf₂ fun τ hτ ↦ le_iInf fun hglob ↦ ?_
    have hS_ne : (solSet f).Nonempty := hglob.nonempty_solSet hf.isProper.exists_ne_top
    rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos hτ, etaGlobal_def]
    refine le_iInf₂ fun x hx_pos ↦ Metric.le_infEDist.2 fun v hv ↦ ?_
    exact ofReal_inv_le_edist_of_error_bound hf hS_ne hτ hx_pos
      (hasGlobalErrorBoundWith_iff.1 hglob x) hv

/-- For $f \in \Gamma_0(E)$, $S_f$ has a global error bound if and only if $\eta(f) > 0$, and
$\tau_{\min}(f) = [\eta(f)]^{-1}$. -/
theorem theorem3_1_part_i {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) :
    (HasGlobalErrorBound f ↔ 0 < etaGlobal f) ∧
      globalErrorBoundModulus f = (etaGlobal f)⁻¹ := by
  have hmod := theorem3_1_part_i_modulus hf
  refine ⟨?_, hmod⟩
  rw [hasGlobalErrorBound_iff_modulus_lt_top, hmod, ENNReal.inv_lt_top]

/-- For $f \in \Gamma_0(E)$ and $x_0 \in S_f$, $S_f$ has a local error bound at $x_0$ iff
$\eta(f, x_0) > 0$, and $\tau_{\min}(f, x_0) = [\eta(f, x_0)]^{-1}$. -/
theorem theorem3_1_part_ii_of_mem_solSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) {x₀ : E} (hx₀ : x₀ ∈ solSet f) :
    (HasLocalErrorBoundAt f x₀ ↔ 0 < etaLocal f x₀) ∧
      localErrorBoundModulus f x₀ = (etaLocal f x₀)⁻¹ := by
  have hS_ne : (solSet f).Nonempty := ⟨x₀, hx₀⟩
  have hmod : localErrorBoundModulus f x₀ = (etaLocal f x₀)⁻¹ := by
    refine le_antisymm ?_ ?_
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, -, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
      have hr_pos : 0 < r := ENNReal.ofReal_pos.1 (bot_le.trans_lt hr_gt)
      have hlam_lt : ENNReal.ofReal r⁻¹ < etaLocal f x₀ := by
        have h1 : (ENNReal.ofReal r)⁻¹ < etaLocal f x₀ := ENNReal.inv_lt_iff_inv_lt.1 hr_gt
        rwa [ENNReal.ofReal_inv_of_pos hr_pos]
      rw [etaLocal_def] at hlam_lt
      obtain ⟨δ, hδ_lt⟩ := lt_iSup_iff.1 hlam_lt
      obtain ⟨hδ_pos, hδ_inf⟩ := lt_iSup_iff.1 hδ_lt
      have hloc : HasLocalErrorBoundWithAt f x₀ r (δ / 3) := by
        rw [hasLocalErrorBoundWithAt_def]
        intro x hx_ball
        refine infEDist_le_of_forall_slope_gt hf hr_pos x fun z hz_pos _ hz_lt ↦ ?_
        have hlt_enn : ENNReal.ofReal (dist x z) < ENNReal.ofReal (dist x x₀) := by
          rw [← edist_dist x x₀]
          exact hz_lt.trans_le (Metric.infEDist_le_edist_of_mem hx₀)
        have hxz_lt : dist x z < dist x x₀ :=
          (ENNReal.ofReal_lt_ofReal_iff (dist_pos.2 fun h ↦ by
            rw [h, dist_self] at hlt_enn; simp at hlt_enn)).1 hlt_enn
        rw [Metric.mem_ball] at hx_ball
        have hz_ball : z ∈ Metric.ball x₀ δ := by
          rw [Metric.mem_ball]
          calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
            _ = dist x z + dist x x₀ := by rw [dist_comm]
            _ < δ / 3 + δ / 3 := by linarith
            _ < δ := by linarith
        exact hδ_inf.trans_le (iInf₂_le_of_le z hz_ball (iInf_le _ hz_pos))
      have hmod_le : localErrorBoundModulus f x₀ ≤ ENNReal.ofReal r :=
        localErrorBoundModulus_le hr_pos (by linarith) hloc
      exact (hr_lt.trans_le hmod_le).false
    · rw [localErrorBoundModulus_def]
      refine le_iInf₂ fun τ hτ ↦ le_iInf fun ⟨δ, hδ, hloc⟩ ↦ ?_
      rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos hτ, etaLocal_def]
      refine le_iSup₂_of_le δ hδ ?_
      refine le_iInf₂ fun x hx_ball ↦ le_iInf fun hx_pos ↦ Metric.le_infEDist.2 fun v hv ↦ ?_
      exact ofReal_inv_le_edist_of_error_bound hf hS_ne hτ hx_pos
        ((hasLocalErrorBoundWithAt_def f x₀ τ δ ▸ hloc) x hx_ball) hv
  refine ⟨?_, hmod⟩
  rw [hasLocalErrorBoundAt_iff_modulus_lt_top, hmod, ENNReal.inv_lt_top]

/-- For $f \in \Gamma_0(E)$ and $\bar x \in \mathrm{bdry}(S_f)$, $S_f$ has a local error bound
at $\bar x$ iff $\eta(f, \bar x) > 0$, and $\tau_{\min}(f, \bar x) = [\eta(f, \bar x)]^{-1}$. -/
theorem theorem3_1_part_ii {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) {x₀ : E} (hx₀ : x₀ ∈ frontier (solSet f)) :
    (HasLocalErrorBoundAt f x₀ ↔ 0 < etaLocal f x₀) ∧
      localErrorBoundModulus f x₀ = (etaLocal f x₀)⁻¹ := by
  have hx₀_mem : x₀ ∈ solSet f := by
    rw [(isClosed_solSet_of_isGammaZero hf).frontier_eq] at hx₀
    exact hx₀.1
  exact theorem3_1_part_ii_of_mem_solSet hf hx₀_mem

/-- For $f \in \Gamma_0(E)$ with $S_f \ne \emptyset$,
$\tau_{\min}(f) = \sup_{\bar x \in \mathrm{bdry}(S_f)} \tau_{\min}(f, \bar x)$. -/
theorem theorem3_1_part_iii {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → EReal}
    (hf : TauCeti.InGamma0 f) (hS_ne : (solSet f).Nonempty) :
    globalErrorBoundModulus f =
      ⨆ x₀ ∈ frontier (solSet f), localErrorBoundModulus f x₀ := by
  refine le_antisymm ?_
    (iSup₂_le fun x₀ _ ↦ localErrorBoundModulus_le_globalErrorBoundModulus f x₀)
  rcases (frontier (solSet f)).eq_empty_or_nonempty with hfr_empty | _
  · have hclopen : IsClopen (solSet f) := isClopen_iff_frontier_eq_empty.2 hfr_empty
    have huniv : solSet f = Set.univ := hclopen.eq_univ hS_ne
    have hglob0 : globalErrorBoundModulus f = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hbound : HasGlobalErrorBoundWith f (ε : ℝ) := by
        rw [hasGlobalErrorBoundWith_iff]
        intro x
        have hx : x ∈ solSet f := huniv ▸ Set.mem_univ x
        rw [Metric.infEDist_zero_of_mem hx]
        exact zero_le
      simpa using (globalErrorBoundModulus_le (NNReal.coe_pos.2 hε) hbound).trans (by simp)
    rw [hglob0]
    exact zero_le
  · by_contra hlt
    push Not at hlt
    obtain ⟨τ, -, hτ_gt, hτ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
    have hτ_pos : 0 < τ := ENNReal.ofReal_pos.1 (bot_le.trans_lt hτ_gt)
    have hglob : HasGlobalErrorBoundWith f τ := by
      rw [hasGlobalErrorBoundWith_iff]
      intro x
      rcases le_or_gt (f x) 0 with hx0 | hx_pos
      · rw [Metric.infEDist_zero_of_mem (mem_solSet_iff.2 hx0)]
        exact zero_le
      · rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
        · rw [max_eq_left hx_pos.le, hx_top, EReal.toENNReal_top,
            ENNReal.mul_top (ENNReal.ofReal_pos.2 hτ_pos).ne']
          exact le_top
        · have hx_not_mem : x ∉ solSet f := by
            rw [mem_solSet_iff, not_le]; exact hx_pos
          set p := Optimization.metricProj (solSet f) x
          have hS_cl : IsClosed (solSet f) := isClosed_solSet_of_isGammaZero hf
          have hS_cv : Convex ℝ (solSet f) := convex_solSet_of_isGammaZero hf
          have hp_mem : p ∈ solSet f :=
            Optimization.metricProj_mem hS_ne hS_cl hS_cv x
          have hp_fr : p ∈ frontier (solSet f) := frontier_metricProj_mem hf hS_ne hx_not_mem
          have hp_lt : localErrorBoundModulus f p < ENNReal.ofReal τ :=
            (le_iSup₂ (f := fun z _ ↦ localErrorBoundModulus f z) p hp_fr).trans_lt hτ_gt
          rw [localErrorBoundModulus_def] at hp_lt
          obtain ⟨τ', hτ'_lt⟩ := iInf_lt_iff.1 hp_lt
          obtain ⟨hτ'_pos, hτ'_lt'⟩ := iInf_lt_iff.1 hτ'_lt
          obtain ⟨⟨δ, hδ_pos, hloc⟩, hτ'_enn⟩ := iInf_lt_iff.1 hτ'_lt'
          have hτ'_le : τ' ≤ τ :=
            (ENNReal.ofReal_lt_ofReal_iff hτ_pos).1 hτ'_enn |>.le
          have hp_ne_x : x ≠ p := fun heq ↦ hx_not_mem (heq ▸ hp_mem)
          have hdxp_pos : 0 < dist x p := dist_pos.2 hp_ne_x
          set t : ℝ := min (1 / 2) (δ / (2 * dist x p))
          have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
          have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
          set z : E := (1 - t) • p + t • x
          have hz_sub : z - p = t • (x - p) := by
            dsimp [z]; rw [sub_smul, one_smul]; module
          have hz_ball : z ∈ Metric.ball p δ := by
            rw [Metric.mem_ball, dist_eq_norm, hz_sub, norm_smul, Real.norm_of_nonneg ht_pos.le,
              ← dist_eq_norm]
            calc t * dist x p ≤ (δ / (2 * dist x p)) * dist x p :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hdxp_pos.le
              _ = δ / 2 := by field_simp [hdxp_pos.ne']
              _ < δ := half_lt_self hδ_pos
          have hz_proj : p = Optimization.metricProj (solSet f) z := by
            refine (Optimization.eq_metricProj_iff hS_ne hS_cl hS_cv).2 ⟨hp_mem, fun y hy ↦ ?_⟩
            rw [hz_sub, real_inner_smul_left]
            exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le
              (Optimization.inner_sub_metricProj_le_zero hS_ne hS_cl hS_cv x hy)
          have hinf_x : Metric.infEDist x (solSet f) = edist x p :=
            infEDist_eq_edist_of_eq_metricProj hS_ne hS_cl hS_cv rfl
          have hinf_z : Metric.infEDist z (solSet f) = edist z p :=
            infEDist_eq_edist_of_eq_metricProj hS_ne hS_cl hS_cv hz_proj
          have hinf_scale : Metric.infEDist z (solSet f) =
              ENNReal.ofReal t * Metric.infEDist x (solSet f) := by
            rw [hinf_z, hinf_x, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hz_sub,
              norm_smul, Real.norm_of_nonneg ht_pos.le, ENNReal.ofReal_mul ht_pos.le]
          have hp_le0 : f p ≤ 0 := mem_solSet_iff.1 hp_mem
          have hp_ftop : f p ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hp_le0
          have hepi := TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hp_ftop hx_top
            (sub_nonneg.2 ht_le1) ht_pos.le (sub_add_cancel 1 t)
          have hfp_le : (f p).toReal ≤ 0 := by
            have hfp_eq : f p = (((f p).toReal : ℝ) : EReal) :=
              (EReal.coe_toReal hp_ftop (hf.isProper.ne_bot p)).symm
            rwa [hfp_eq, EReal.coe_nonpos] at hp_le0
          have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
            (EReal.coe_toReal hx_top (hf.isProper.ne_bot x)).symm
          have hfx_pos : 0 < (f x).toReal := by rwa [hfx_eq, EReal.coe_pos] at hx_pos
          have hfx_enn : (f x).toENNReal = ENNReal.ofReal (f x).toReal := by
            conv_lhs => rw [hfx_eq, EReal.real_coe_toENNReal]
          have hfz_le : f z ≤ ((t * (f x).toReal : ℝ) : EReal) := by
            refine hepi.trans (EReal.coe_le_coe_iff.2 ?_)
            nlinarith [sub_nonneg.2 ht_le1]
          have hfz_pos_le : (max (f z) 0).toENNReal ≤ ENNReal.ofReal t * (f x).toENNReal := by
            have hmax_le : max (f z) 0 ≤ ((t * (f x).toReal : ℝ) : EReal) :=
              max_le hfz_le (EReal.coe_nonneg.2 (mul_nonneg ht_pos.le hfx_pos.le))
            have h1 := EReal.toENNReal_le_toENNReal hmax_le
            rwa [EReal.real_coe_toENNReal, ENNReal.ofReal_mul ht_pos.le, ← hfx_enn] at h1
          have hloc_z := (hasLocalErrorBoundWithAt_def f p τ' δ ▸ hloc) z hz_ball
          rw [hinf_scale] at hloc_z
          have hchain : ENNReal.ofReal t * Metric.infEDist x (solSet f) ≤
              ENNReal.ofReal t * (ENNReal.ofReal τ' * (f x).toENNReal) := by
            calc ENNReal.ofReal t * Metric.infEDist x (solSet f)
                ≤ ENNReal.ofReal τ' * (max (f z) 0).toENNReal := hloc_z
              _ ≤ ENNReal.ofReal τ' * (ENNReal.ofReal t * (f x).toENNReal) :=
                  mul_le_mul_of_nonneg_left hfz_pos_le zero_le
              _ = ENNReal.ofReal t * (ENNReal.ofReal τ' * (f x).toENNReal) := by ring
          have ht_enn_pos : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht_pos).ne'
          have hcancelled :=
            (ENNReal.mul_le_mul_iff_right ht_enn_pos ENNReal.ofReal_ne_top).1 hchain
          rw [max_eq_left hx_pos.le]
          exact hcancelled.trans (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal hτ'_le) zero_le)
    exact (hτ_lt.trans_le (globalErrorBoundModulus_le hτ_pos hglob)).false

/-! ### Proposition 3.1 and Remark 3.1 -/

/-- If $f \in \Gamma_0(E)$, $x_0 \in S_f$, and $\inf_{\|h\| = 1} f'(x_0, h) \ne 0$, then $S_f$
has a local error bound at $x_0$ with
$\tau_{\min}(f, x_0) \le |\inf_{\|h\| = 1} f'(x_0, h)|^{-1}$. -/
theorem proposition3_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : TauCeti.InGamma0 f)
    {x₀ : E} (hx₀ : x₀ ∈ solSet f) (hne : sphereMinDirDeriv f x₀ ≠ 0) :
    HasLocalErrorBoundAt f x₀ ∧
      localErrorBoundModulus f x₀ ≤ ((sphereMinDirDeriv f x₀).abs)⁻¹ := by
  have hx₀_le0 : f x₀ ≤ 0 := mem_solSet_iff.1 hx₀
  have hx₀_top : f x₀ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hx₀_le0
  have hx₀_bot : f x₀ ≠ ⊥ := hf.isProper.ne_bot x₀
  have hmod_le : localErrorBoundModulus f x₀ ≤ ((sphereMinDirDeriv f x₀).abs)⁻¹ := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [(theorem3_1_part_ii_of_mem_solSet hf hx₀).2]
      refine ENNReal.inv_le_inv.2 ?_
      have hrate : ∀ r : ℝ, 0 < r → sphereMinDirDeriv f x₀ < ((-r : ℝ) : EReal) →
          ENNReal.ofReal r ≤ etaLocal f x₀ := by
        intro r hr_pos hr_lt
        rw [sphereMinDirDeriv_def] at hr_lt
        obtain ⟨h₀, hh₀_lt⟩ := iInf_lt_iff.1 hr_lt
        obtain ⟨hh₀_mem, hdir_lt⟩ := iInf_lt_iff.1 hh₀_lt
        have hh₀_norm : ‖h₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hh₀_mem
        rw [dirDeriv_def] at hdir_lt
        obtain ⟨t₀, ht₀_lt⟩ := iInf_lt_iff.1 hdir_lt
        obtain ⟨ht₀_pos, hsec_lt⟩ := iInf_lt_iff.1 ht₀_lt
        set y₀ : E := x₀ + t₀ • h₀
        have hy₀_top : f y₀ ≠ ⊤ := by
          intro htop
          rw [htop, EReal.top_sub hx₀_top, EReal.coe_mul_top_of_pos (inv_pos.2 ht₀_pos)]
            at hsec_lt
          exact not_top_lt hsec_lt
        have hy₀_bot : f y₀ ≠ ⊥ := hf.isProper.ne_bot y₀
        have hsec_real : t₀⁻¹ * ((f y₀).toReal - (f x₀).toReal) < -r := by
          rw [← EReal.coe_toReal hy₀_top hy₀_bot, ← EReal.coe_toReal hx₀_top hx₀_bot,
            ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hsec_lt
          exact hsec_lt
        have hx₀_real : (f x₀).toReal ≤ 0 := by
          have hx₀_eq : f x₀ = (((f x₀).toReal : ℝ) : EReal) :=
            (EReal.coe_toReal hx₀_top hx₀_bot).symm
          rwa [hx₀_eq, EReal.coe_nonpos] at hx₀_le0
        have hy₀_real : (f y₀).toReal < -r * t₀ := by
          have h1 : (f y₀).toReal - (f x₀).toReal < -r * t₀ := by
            calc (f y₀).toReal - (f x₀).toReal
                = t₀ * (t₀⁻¹ * ((f y₀).toReal - (f x₀).toReal)) := by field_simp [ht₀_pos.ne']
              _ < t₀ * (-r) := mul_lt_mul_of_pos_left hsec_real ht₀_pos
              _ = -r * t₀ := by ring
          linarith
        set s : ℝ := -(f y₀).toReal / t₀
        have hrs : r < s := by
          dsimp [s]; rw [lt_div_iff₀ ht₀_pos]; linarith
        set δ : ℝ := t₀ * (s - r) / (2 * r)
        have hδ_pos : 0 < δ := div_pos (mul_pos ht₀_pos (sub_pos.2 hrs)) (by positivity)
        have hst₀_eq : s * t₀ = -(f y₀).toReal := by
          dsimp [s]; field_simp [ht₀_pos.ne']
        have hr_mul_lt : r * (t₀ + δ) < s * t₀ := by
          have hδ_eq : r * δ = t₀ * (s - r) / 2 := by
            dsimp [δ]; field_simp [hr_pos.ne']
          linarith [mul_pos ht₀_pos (sub_pos.2 hrs)]
        rw [etaLocal_def]
        refine le_iSup₂_of_le δ hδ_pos (le_iInf₂ fun x hx_ball ↦ le_iInf fun hx_pos ↦ ?_)
        refine Metric.le_infEDist.2 fun v hv ↦ ?_
        have hx_top : f x ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hv
        have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
          (EReal.coe_toReal hx_top (hf.isProper.ne_bot x)).symm
        have hfx_pos : 0 < (f x).toReal := by rwa [hfx_eq, EReal.coe_pos] at hx_pos
        have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv hy₀_top
        rw [innerₗ_apply_apply, real_inner_comm] at hsub
        have hneg_in : ⟪v, y₀ - x⟫_ℝ = -⟪v, x - y₀⟫_ℝ := by rw [← inner_neg_right, neg_sub]
        have hcs : ⟪v, x - y₀⟫_ℝ ≤ ‖v‖ * dist x y₀ := by
          rw [dist_eq_norm]; exact real_inner_le_norm v (x - y₀)
        have hdist_xy₀ : dist x y₀ < t₀ + δ := by
          have hdx₀y₀ : dist x₀ y₀ = t₀ := by
            rw [dist_eq_norm, show x₀ - y₀ = -(t₀ • h₀) by simp [y₀], norm_neg, norm_smul,
              Real.norm_of_nonneg ht₀_pos.le, hh₀_norm, mul_one]
          rw [Metric.mem_ball] at hx_ball
          calc dist x y₀ ≤ dist x x₀ + dist x₀ y₀ := dist_triangle x x₀ y₀
            _ < δ + t₀ := by linarith
            _ = t₀ + δ := add_comm _ _
        have hvd_le : ‖v‖ * dist x y₀ ≤ ‖v‖ * (t₀ + δ) :=
          mul_le_mul_of_nonneg_left hdist_xy₀.le (norm_nonneg v)
        have hrv : r < ‖v‖ :=
          lt_of_mul_lt_mul_right (show r * (t₀ + δ) < ‖v‖ * (t₀ + δ) by linarith) (by positivity)
        rw [edist_dist, dist_zero_left]
        exact ENNReal.ofReal_le_ofReal hrv.le
      rw [ereal_abs_of_nonpos hneg.le]
      rcases eq_or_ne (sphereMinDirDeriv f x₀) ⊥ with hbot | hbot
      · rw [hbot, EReal.neg_bot, EReal.toENNReal_top, top_le_iff, eq_top_iff]
        refine ENNReal.le_of_forall_nnreal_lt fun c _ ↦ ?_
        have h1 : ENNReal.ofReal ((c : ℝ) + 1) ≤ etaLocal f x₀ :=
          hrate ((c : ℝ) + 1) (by positivity) (by rw [hbot]; exact EReal.bot_lt_coe _)
        have hc_le : (c : ℝ≥0∞) ≤ ENNReal.ofReal ((c : ℝ) + 1) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        exact hc_le.trans h1
      · have hs_top : sphereMinDirDeriv f x₀ ≠ ⊤ := (hneg.trans (EReal.coe_lt_top 0)).ne
        set b : ℝ := -(sphereMinDirDeriv f x₀).toReal
        have hs_eq : sphereMinDirDeriv f x₀ = ((-b : ℝ) : EReal) := by
          rw [show -b = (sphereMinDirDeriv f x₀).toReal by dsimp [b]; ring]
          exact (EReal.coe_toReal hs_top hbot).symm
        have hb_pos : 0 < b := by
          have h1 : ((-b : ℝ) : EReal) < ((0 : ℝ) : EReal) := by simpa [hs_eq] using hneg
          rw [EReal.coe_lt_coe_iff] at h1; linarith
        have hneg_eq : (-sphereMinDirDeriv f x₀).toENNReal = ENNReal.ofReal b := by
          rw [hs_eq, ← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal]
        rw [hneg_eq]
        by_contra hlt
        push Not at hlt
        obtain ⟨r, -, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
        have hr_pos : 0 < r := ENNReal.ofReal_pos.1 (bot_le.trans_lt hr_gt)
        have hrb : r < b := (ENNReal.ofReal_lt_ofReal_iff hb_pos).1 hr_lt
        have hrate_r := hrate r hr_pos (by rw [hs_eq, EReal.coe_lt_coe_iff]; linarith)
        exact (hr_gt.trans_le hrate_r).false
    · rcases eq_or_ne (sphereMinDirDeriv f x₀) ⊤ with htop | htop
      · rw [htop, EReal.abs_top, ENNReal.inv_top]
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hloc : HasLocalErrorBoundWithAt f x₀ (ε : ℝ) 1 := by
          rw [hasLocalErrorBoundWithAt_def]
          intro x _
          by_cases hx : x = x₀
          · subst hx
            rw [Metric.infEDist_zero_of_mem hx₀]
            exact zero_le
          · have hdist := dist_mul_sphereMinDirDeriv_le_sub f hx
            rw [htop, EReal.coe_mul_top_of_pos (dist_pos.2 hx)] at hdist
            have hfx_top : f x = ⊤ := by
              by_contra hne_top
              rw [← EReal.coe_toReal hne_top (hf.isProper.ne_bot x),
                ← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_sub] at hdist
              exact EReal.coe_ne_top _ (top_le_iff.1 hdist)
            rw [hfx_top, max_eq_left le_top, EReal.toENNReal_top,
              ENNReal.mul_top (ENNReal.ofReal_pos.2 (NNReal.coe_pos.2 hε)).ne']
            exact le_top
        simpa using (localErrorBoundModulus_le (NNReal.coe_pos.2 hε) zero_lt_one hloc).trans
          (by simp)
      · have hs_bot : sphereMinDirDeriv f x₀ ≠ ⊥ :=
          ((EReal.bot_lt_coe 0).trans hpos).ne'
        set β : ℝ := (sphereMinDirDeriv f x₀).toReal
        have hs_eq : sphereMinDirDeriv f x₀ = (β : EReal) :=
          (EReal.coe_toReal htop hs_bot).symm
        have hβ_pos : 0 < β := by rwa [hs_eq, EReal.coe_pos] at hpos
        have h_abs : (sphereMinDirDeriv f x₀).abs = ENNReal.ofReal β := by
          rw [hs_eq, EReal.abs_def, abs_of_pos hβ_pos]
        rw [h_abs, ← ENNReal.ofReal_inv_of_pos hβ_pos]
        have hloc : HasLocalErrorBoundWithAt f x₀ β⁻¹ 1 := by
          rw [hasLocalErrorBoundWithAt_def]
          intro x _
          rcases le_or_gt (f x) 0 with hx0 | hx_pos
          · rw [Metric.infEDist_zero_of_mem (mem_solSet_iff.2 hx0)]
            exact zero_le
          · rcases eq_or_ne (f x) ⊤ with hx_top | hx_top
            · rw [max_eq_left hx_pos.le, hx_top, EReal.toENNReal_top,
                ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 hβ_pos)).ne']
              exact le_top
            · have hx_ne : x ≠ x₀ := fun h ↦ by
                rw [h] at hx_pos; exact (hx_pos.trans_le hx₀_le0).false
              have hfx_eq : f x = (((f x).toReal : ℝ) : EReal) :=
                (EReal.coe_toReal hx_top (hf.isProper.ne_bot x)).symm
              have hx₀_eq : f x₀ = (((f x₀).toReal : ℝ) : EReal) :=
                (EReal.coe_toReal hx₀_top hx₀_bot).symm
              set fx : ℝ := (f x).toReal
              set f₀ : ℝ := (f x₀).toReal
              have hfx_pos : 0 < fx := by rwa [hfx_eq, EReal.coe_pos] at hx_pos
              have hfx_enn : (f x).toENNReal = ENNReal.ofReal fx := by
                conv_lhs => rw [hfx_eq, EReal.real_coe_toENNReal]
              have hf₀_le : f₀ ≤ 0 := by rwa [hx₀_eq, EReal.coe_nonpos] at hx₀_le0
              have hdist := dist_mul_sphereMinDirDeriv_le_sub f hx_ne
              rw [hs_eq, hfx_eq, hx₀_eq, ← EReal.coe_mul, ← EReal.coe_sub,
                EReal.coe_le_coe_iff] at hdist
              have hden_pos : 0 < fx - f₀ := by linarith
              set t : ℝ := fx / (fx - f₀)
              have ht_pos : 0 < t := div_pos hfx_pos hden_pos
              have ht_le1 : t ≤ 1 := (div_le_one hden_pos).2 (by linarith)
              set p : E := t • x₀ + (1 - t) • x
              have hp_mem : p ∈ solSet f := by
                have hepi := TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hx₀_top hx_top
                  ht_pos.le (sub_nonneg.2 ht_le1) (add_sub_cancel t 1)
                have hval : t * f₀ + (1 - t) * fx = 0 := by
                  dsimp [t]; field_simp [hden_pos.ne']; ring
                rw [mem_solSet_iff]
                exact hepi.trans_eq (by rw [hval, EReal.coe_zero])
              have hxp_dist : dist x p = t * dist x x₀ := by
                rw [dist_eq_norm, dist_eq_norm,
                  show x - p = t • (x - x₀) by dsimp [p]; module,
                  norm_smul, Real.norm_of_nonneg ht_pos.le]
              have hxp_le : dist x p ≤ β⁻¹ * fx := by
                have hdiv_le : dist x x₀ / (fx - f₀) ≤ β⁻¹ := by
                  rw [div_le_iff₀ hden_pos, ← mul_le_mul_iff_right₀ hβ_pos]
                  calc β * dist x x₀ ≤ fx - f₀ := by linarith
                    _ = β * (β⁻¹ * (fx - f₀)) := by field_simp [hβ_pos.ne']
                calc dist x p = fx * (dist x x₀ / (fx - f₀)) := by
                      rw [hxp_dist]; dsimp [t]; ring
                  _ ≤ fx * β⁻¹ := mul_le_mul_of_nonneg_left hdiv_le hfx_pos.le
                  _ = β⁻¹ * fx := mul_comm _ _
              have h_enn : Metric.infEDist x (solSet f) ≤ ENNReal.ofReal (β⁻¹ * fx) := by
                refine (Metric.infEDist_le_edist_of_mem hp_mem).trans ?_
                rw [edist_dist]
                exact ENNReal.ofReal_le_ofReal hxp_le
              rwa [ENNReal.ofReal_mul (inv_nonneg.2 hβ_pos.le), ← hfx_enn,
                ← max_eq_left hx_pos.le] at h_enn
        exact localErrorBoundModulus_le (inv_pos.2 hβ_pos) zero_lt_one hloc
  refine ⟨hasLocalErrorBoundAt_iff_modulus_lt_top.2 (hmod_le.trans_lt ?_), hmod_le⟩
  exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (mt EReal.abs_eq_zero_iff.1 hne))

/-- If $f(x_0) = 0$ and $\inf_{\|h\| = 1} f'(x_0, h) > 0$, then $S_f = \{x_0\}$. -/
theorem remark3_1_unique_sol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {x₀ : E} (hx₀ : f x₀ = 0) (hpos : 0 < sphereMinDirDeriv f x₀) :
    solSet f = {x₀} := by
  ext x
  rw [Set.mem_singleton_iff, mem_solSet_iff]
  refine ⟨fun hx ↦ ?_, fun h ↦ by rw [h, hx₀]⟩
  by_contra hne
  have hdist := dist_mul_sphereMinDirDeriv_le_sub f hne
  have hpos_lhs : 0 < (dist x x₀ : EReal) * sphereMinDirDeriv f x₀ := by
    have hd_pos : 0 < dist x x₀ := dist_pos.2 hne
    rcases eq_or_ne (sphereMinDirDeriv f x₀) ⊤ with htop | htop
    · rw [htop, EReal.coe_mul_top_of_pos hd_pos]; exact EReal.coe_lt_top 0
    · have hs_bot : sphereMinDirDeriv f x₀ ≠ ⊥ := ((EReal.bot_lt_coe 0).trans hpos).ne'
      have hs_eq : sphereMinDirDeriv f x₀ = (((sphereMinDirDeriv f x₀).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal htop hs_bot).symm
      have hs_pos : 0 < (sphereMinDirDeriv f x₀).toReal := by
        rwa [hs_eq, EReal.coe_pos] at hpos
      rw [hs_eq, ← EReal.coe_mul, EReal.coe_pos]
      exact mul_pos hd_pos hs_pos
  rw [hx₀, sub_zero] at hdist
  exact (hpos_lhs.trans_le (hdist.trans hx)).false

/-- The identically zero function on $\mathbb{R}$ belongs to $\Gamma_0(\mathbb{R})$ and has
global and local error bounds everywhere even though $\inf_{|h| = 1} f'(x_0, h) = 0$ for all
$x_0 \in \mathbb{R}$. -/
theorem remark3_1_zero_const :
    let f : ℝ → EReal := fun _ ↦ 0
    TauCeti.InGamma0 f ∧ HasGlobalErrorBound f ∧
      (∀ x₀ : ℝ, HasLocalErrorBoundAt f x₀) ∧
      (∀ x₀ : ℝ, sphereMinDirDeriv f x₀ = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact TauCeti.inGamma0_coe_of_convexOn (convexOn_const (0 : ℝ) convex_univ)
      continuous_const
  · rw [hasGlobalErrorBound_iff]
    refine ⟨1, zero_lt_one, hasGlobalErrorBoundWith_iff.2 fun x ↦ ?_⟩
    have hx : x ∈ solSet (fun _ : ℝ ↦ (0 : EReal)) := mem_solSet_iff.2 le_rfl
    rw [Metric.infEDist_zero_of_mem hx]
    exact zero_le
  · intro x₀
    rw [hasLocalErrorBoundAt_iff]
    refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
    rw [hasLocalErrorBoundWithAt_def]
    intro x _
    have hx : x ∈ solSet (fun _ : ℝ ↦ (0 : EReal)) := mem_solSet_iff.2 le_rfl
    rw [Metric.infEDist_zero_of_mem hx]
    exact zero_le
  · intro x₀
    rw [sphereMinDirDeriv_def]
    have hdir : ∀ h : ℝ, dirDeriv (fun _ : ℝ ↦ (0 : EReal)) x₀ h = 0 := fun h ↦ by
      rw [dirDeriv_def]
      refine le_antisymm (iInf₂_le_of_le 1 zero_lt_one (by simp)) (le_iInf₂ fun t _ ↦ by simp)
    refine le_antisymm ?_ (le_iInf₂ fun h _ ↦ (hdir h).ge)
    refine iInf₂_le_of_le (1 : ℝ) (by simp) (hdir 1).le

end Papers.arxiv_2110_11818

end

end
