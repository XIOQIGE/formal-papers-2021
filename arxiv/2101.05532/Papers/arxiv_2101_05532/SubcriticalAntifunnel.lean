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

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2101_05532.QSS
import Papers.arxiv_2101_05532.SubcriticalGlobal
import Papers.arxiv_2101_05532.SubcriticalLyapunov
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Subcritical Right Antifunnel and Backward Ważewski Shooting Existence

Definition and asymptotic nullcline bounds for `ReactionRates.rightAntifunnel`, together with
backward Ważewski shooting existence of a distinguished trajectory on `poincareSphere` connecting
$P_1$ at infinity to $P_0 = (\widehat{s}, \widehat{c})$ when $k_0 < k_2 e_T$.

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.rightAntifunnel`,
  `Papers.arxiv_2101_05532.ReactionRates.cNullcline_lt_sNullcline_of_gt_stationaryPt`,
  `Papers.arxiv_2101_05532.ReactionRates.tendsto_cNullcline_atTop`,
  `Papers.arxiv_2101_05532.ReactionRates.tendsto_sNullcline_atTop`.

## Source correspondence

* `openMM1.tex` §4.3 antifunnel remark (lines 487--488) and §6 Proposition ``
  (lines 719--721, 1023--1025).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function MeasureTheory Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

namespace ReactionRates

/-! ### 4. Right Antifunnel Geometry and Backward Shooting Existence -/

/-- The right antifunnel strip
$\{(s, c) \in \mathbb{R}^2 \mid \widehat{s} < s,\; \mathcal{N}_c(s) \le c \le \mathcal{N}_s(s)\}$
lying to the right of the subcritical stationary point $P_0 = (\widehat{s}, \widehat{c})$. -/
def rightAntifunnel (r : ReactionRates) : Set (ℝ × ℝ) :=
  {x | r.stationaryPt.1 < x.1 ∧ r.cNullcline x.1 ≤ x.2 ∧ x.2 ≤ r.sNullcline x.1}

theorem rightAntifunnel_def (r : ReactionRates) :
    r.rightAntifunnel =
      {x : ℝ × ℝ | r.stationaryPt.1 < x.1 ∧ r.cNullcline x.1 ≤ x.2 ∧ x.2 ≤ r.sNullcline x.1} := by
  rfl

@[simp, grind =]
theorem mem_rightAntifunnel_iff {r : ReactionRates} {x : ℝ × ℝ} :
    x ∈ r.rightAntifunnel ↔
      r.stationaryPt.1 < x.1 ∧ r.cNullcline x.1 ≤ x.2 ∧ x.2 ≤ r.sNullcline x.1 := Iff.rfl

/-- Strict nullcline ordering $\widehat{c} < \mathcal{N}_c(s) < \mathcal{N}_s(s) \le e_T$ for all
$s > \widehat{s}$ under `r.IsNonneg`, `r.IsGeneric`, and $k_0 < k_2 e_T$. -/
theorem cNullcline_lt_sNullcline_of_gt_stationaryPt {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) {s : ℝ} (hs : r.stationaryPt.1 < s) :
    r.stationaryPt.2 < r.cNullcline s ∧ r.cNullcline s < r.sNullcline s ∧
      r.sNullcline s ≤ r.eT := by
  obtain ⟨hk1, hk2, heT, hsum, hs_nn, _, _⟩ := r.subcritical_pos hr hgen hcap
  have hk0 : 0 ≤ r.k0 := (isNonneg_iff.mp hr).1
  have hkm1 : 0 ≤ r.km1 := (isNonneg_iff.mp hr).2.2.2.2
  have hs_pos : 0 < s := hs_nn.trans_lt hs
  have h1 : 0 < r.k1 * s + r.km1 := by nlinarith
  have h2 : 0 < r.k1 * s + r.km1 + r.k2 := by nlinarith
  have hs_mul : (r.km1 + r.k2) * r.k0 < r.k1 * (r.k2 * r.eT - r.k0) * s := by
    rw [stationaryPt_fst, div_lt_iff₀ (mul_pos hk1 (sub_pos.mpr hcap))] at hs; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [stationaryPt_snd, cNullcline_apply, div_lt_div_iff₀ hk2 h2]; nlinarith
  · have hid := r.cNullcline_sub_sNullcline_eq h1.ne' h2.ne'
    have hneg : (r.k1 * s + r.km1) * (r.k1 * s + r.km1 + r.k2) *
        (r.cNullcline s - r.sNullcline s) < 0 := by linarith
    have hdiff : r.cNullcline s - r.sNullcline s < 0 :=
      (mul_neg_iff.mp hneg).elim (·.2) fun h ↦ absurd h.1 (not_lt.mpr (mul_pos h1 h2).le)
    linarith
  · rw [sNullcline_apply, div_le_iff₀ h1]; nlinarith [mul_nonneg heT.le hkm1]

/-- Asymptotic limit $\lim_{s \to +\infty} \mathcal{N}_c(s) = e_T$ under `r.IsNonneg`,
`r.IsGeneric`, and $k_0 < k_2 e_T$. -/
theorem tendsto_cNullcline_atTop {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k0 < r.k2 * r.eT) : Tendsto r.cNullcline atTop (𝓝 r.eT) := by
  obtain ⟨hk1, _, heT, hsum, _, _, _⟩ := r.subcritical_pos hr hgen hcap
  have hkm1 : 0 ≤ r.km1 := (isNonneg_iff.mp hr).2.2.2.2
  have hlow : Tendsto (fun s : ℝ ↦ r.eT - ((r.km1 + r.k2) * r.eT / r.k1) * s⁻¹)
      atTop (𝓝 r.eT) := by
    have hmul : Tendsto (fun s : ℝ ↦ ((r.km1 + r.k2) * r.eT / r.k1) * s⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_inv_atTop_zero.const_mul ((r.km1 + r.k2) * r.eT / r.k1)
    have hsub := (tendsto_const_nhds (x := r.eT)).sub hmul
    rwa [sub_zero] at hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ by
      have hden : 0 < r.k1 * s + r.km1 + r.k2 := by nlinarith
      rw [cNullcline_apply]
      have hdiff : r.eT - r.k1 * r.eT * s / (r.k1 * s + r.km1 + r.k2) =
          (r.km1 + r.k2) * r.eT / (r.k1 * s + r.km1 + r.k2) := by field_simp [hden.ne']; ring
      have hle : (r.km1 + r.k2) * r.eT / (r.k1 * s + r.km1 + r.k2) ≤
          ((r.km1 + r.k2) * r.eT / r.k1) * s⁻¹ := by
        rw [← div_eq_mul_inv ((r.km1 + r.k2) * r.eT / r.k1), div_div]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hk1 hs) (by linarith)
      linarith)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hs ↦ (cNullcline_nonneg_le_eT hr hs).2)

/-- Asymptotic limit $\lim_{s \to +\infty} \mathcal{N}_s(s) = e_T$ under `r.IsNonneg`,
`r.IsGeneric`, and $k_0 < k_2 e_T$. -/
theorem tendsto_sNullcline_atTop {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k0 < r.k2 * r.eT) : Tendsto r.sNullcline atTop (𝓝 r.eT) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (r.tendsto_cNullcline_atTop hr hgen hcap)
    tendsto_const_nhds
    ((eventually_gt_atTop r.stationaryPt.1).mono fun _ hs ↦
      (r.cNullcline_lt_sNullcline_of_gt_stationaryPt hr hgen hcap hs).2.1.le)
    ((eventually_gt_atTop r.stationaryPt.1).mono fun _ hs ↦
      (r.cNullcline_lt_sNullcline_of_gt_stationaryPt hr hgen hcap hs).2.2)

private lemma exists_sphereFlow_unit (r : ReactionRates) :
    ∃ (K : ℝ≥0) (vCut : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hv : LipschitzWith K vCut),
      (∀ X₀ ∈ poincareSphere, ∀ t : ℝ,
        TauCeti.flowOfLipschitz vCut hv t X₀ ∈ poincareSphere ∧
        HasDerivAt (fun u ↦ TauCeti.flowOfLipschitz vCut hv u X₀)
          (r.sphereField (TauCeti.flowOfLipschitz vCut hv t X₀)) t) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2
    ).exists_bound_of_continuousOn
      (((r.contDiff_sphereField.of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_fderiv
        one_ne_zero).norm).continuousOn
  have hLip : LipschitzOnWith ⟨max C 0, le_max_right _ _⟩ r.sphereField (closedBall 0 2) :=
    (convex_closedBall 0 2).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (r.contDiff_sphereField.of_le (by simp)).differentiable one_ne_zero x)
      fun x hx ↦ ((le_abs_self _).trans (hC x hx)).trans (le_max_left _ _)
  let vCut := r.sphereField ∘ TauCeti.centeredRadialRetraction 0 2
  have hvLip : LipschitzWith (⟨max C 0, le_max_right _ _⟩ * 2) vCut :=
    hLip.comp_centeredRadialRetraction (by norm_num)
  have hv_eq : ∀ X, ‖X‖ ≤ 2 → vCut X = r.sphereField X := fun X hX ↦
    congrArg r.sphereField (TauCeti.centeredRadialRetraction_of_mem_closedBall
      (by rwa [mem_closedBall_zero_iff]))
  refine ⟨_, vCut, hvLip, fun X₀ hS t ↦ ?_⟩
  obtain ⟨γ, hγ0, hγd, hγn, _⟩ := r.existsUnique_globalSolution_sphereField X₀
  have hnorm1 : ‖X₀‖ = 1 := by rwa [poincareSphere_def, mem_sphere_zero_iff_norm] at hS
  have hγ_cut : ∀ u, HasDerivAt γ (vCut (γ u)) u := fun u ↦ by
    rw [hv_eq (γ u) (by rw [hγn u, hnorm1]; norm_num)]; exact hγd u
  have heq : ∀ u, γ u = TauCeti.flowOfLipschitz vCut hvLip u X₀ := fun u ↦ by
    simpa [hγ0] using TauCeti.eq_flowOfLipschitz hvLip hγ_cut u
  rw [← heq t]
  exact ⟨by rw [poincareSphere_def, mem_sphere_zero_iff_norm, hγn t, hnorm1],
    (hγd t).congr_of_eventuallyEq (.of_forall fun u ↦ (heq u).symm)⟩

private lemma isOpen_forall_Icc_neg {F : ℝ × ℝ → ℝ} (hF : Continuous F) (τ : ℝ) :
    IsOpen {c : ℝ | ∀ u ∈ Icc 0 τ, F (c, u) < 0} := by
  rw [isOpen_iff_forall_mem_open]
  intro c hc
  have htube : ∀ u : Icc 0 τ, ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧ c ∈ U ∧ u.1 ∈ V ∧
      ∀ c' ∈ U, ∀ u' ∈ V, F (c', u') < 0 := fun u ↦ by
    obtain ⟨U, V, hU, hV, hcU, huV, hUV⟩ :=
      isOpen_prod_iff.mp (isOpen_Iio.preimage hF) c u.1 (hc u.1 u.2)
    exact ⟨U, V, hU, hV, hcU, huV, fun c' hc' u' hu' ↦ hUV ⟨hc', hu'⟩⟩
  choose U V hU hV hcU huV hUV using htube
  obtain ⟨t, ht_cov⟩ := isCompact_Icc.elim_finite_subcover (fun u : Icc 0 τ ↦ V u)
    (fun u ↦ hV u) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, huV ⟨x, hx⟩⟩
  refine ⟨⋂ u ∈ t, U u, fun c' hc' x hx ↦ ?_, isOpen_biInter_finset fun u _ ↦ hU u,
    mem_biInter fun u _ ↦ hcU u⟩
  obtain ⟨u, hu_t, hx_V⟩ := mem_iUnion₂.mp (ht_cov hx)
  exact hUV u c' (mem_iInter₂.mp hc' u hu_t) x hx_V

private lemma pos_right_of_hasDerivAt_pos {g : ℝ → ℝ} {t₀ d : ℝ} (hg0 : g t₀ = 0)
    (hd : HasDerivAt g d t₀) (hd_pos : 0 < d) : ∀ᶠ t in 𝓝[>] t₀, 0 < g t := by
  have hsl : Tendsto (slope g t₀) (𝓝[>] t₀) (𝓝 d) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)
  filter_upwards [hsl.eventually (Ioi_mem_nhds hd_pos), self_mem_nhdsWithin] with t ht htp
  rw [slope_def_field, hg0, sub_zero, div_pos_iff] at ht
  exact ht.elim (·.1) fun h ↦ absurd (sub_pos.mpr htp) (not_lt.mpr h.2.le)

private lemma hasDerivAt_sDot_cDot_along (r : ReactionRates) {p : ℝ → ℝ × ℝ} {α : ℝ} {τ : ℝ}
    (hp : HasDerivAt p (α • r.field (p τ)) τ) :
    HasDerivAt (fun u ↦ r.cDot (p u).1 (p u).2)
      (α * (r.k1 * (r.eT - (p τ).2) * r.sDot (p τ).1 (p τ).2 -
        (r.k1 * (p τ).1 + r.km1 + r.k2) * r.cDot (p τ).1 (p τ).2)) τ ∧
    HasDerivAt (fun u ↦ r.sDot (p u).1 (p u).2)
      (α * (-r.k1 * (r.eT - (p τ).2) * r.sDot (p τ).1 (p τ).2 +
        (r.k1 * (p τ).1 + r.km1) * r.cDot (p τ).1 (p τ).2)) τ := by
  have hs : HasDerivAt (fun u ↦ (p u).1) (α * r.sDot (p τ).1 (p τ).2) τ :=
    (hd_fst hp).congr_deriv (by simp [field_apply])
  have hc : HasDerivAt (fun u ↦ (p u).2) (α * r.cDot (p τ).1 (p τ).2) τ :=
    (hd_snd hp).congr_deriv (by simp [field_apply])
  have he : HasDerivAt (fun u ↦ r.k1 * (r.eT - (p u).2))
      (r.k1 * -(α * r.cDot (p τ).1 (p τ).2)) τ :=
    ((hasDerivAt_const τ r.eT).sub hc).const_mul r.k1 |>.congr_deriv (by ring)
  have hm := he.mul hs
  refine ⟨?_, ?_⟩
  · rw [show (fun u ↦ r.cDot (p u).1 (p u).2) =
        fun u ↦ r.k1 * (r.eT - (p u).2) * (p u).1 - (r.km1 + r.k2) * (p u).2 from
      funext fun u ↦ r.cDot_apply _ _]
    exact (hm.sub (hc.const_mul (r.km1 + r.k2))).congr_deriv (by ring)
  · rw [show (fun u ↦ r.sDot (p u).1 (p u).2) =
        fun u ↦ (r.k0 - r.k1 * (r.eT - (p u).2) * (p u).1) + r.km1 * (p u).2 from
      funext fun u ↦ r.sDot_apply _ _]
    exact (((hasDerivAt_const τ r.k0).sub hm).add (hc.const_mul r.km1)).congr_deriv (by ring)

private lemma exists_antifunnel_backward_orbit {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t, γ t ∈ poincareSphere) ∧ (∀ t, 0 < γ t 2) ∧
      (∀ t, HasDerivAt γ (r.sphereField (γ t)) t) ∧
      (∀ t ≤ 0, r.stationaryPt.1 + 1 ≤ (centralProj (γ t)).1 ∧
        centralProj (γ t) ∈ r.rightAntifunnel) := by
  obtain ⟨hk1, hk2, heT, _, hs_nn, _, _⟩ := r.subcritical_pos hr hgen hcap
  have hkm1 : 0 ≤ r.km1 := (isNonneg_iff.mp hr).2.2.2.2
  obtain ⟨_, vCut, hvLip, hΦ⟩ := r.exists_sphereFlow_unit
  let Φ := TauCeti.flowOfLipschitz vCut hvLip
  let s₀ := r.stationaryPt.1 + 1
  have hs₀ : r.stationaryPt.1 < s₀ := by dsimp [s₀]; linarith
  have hs₀_pos : 0 < s₀ := hs_nn.trans_lt hs₀
  have hord0 := r.cNullcline_lt_sNullcline_of_gt_stationaryPt hr hgen hcap hs₀
  let X_init : ℝ → EuclideanSpace ℝ (Fin 3) := fun c ↦ liftUpperHemisphere (s₀, c)
  let p : ℝ → ℝ → ℝ × ℝ := fun c τ ↦ centralProj (Φ (-τ) (X_init c))
  have hΦ_2 : ∀ c u, 0 < Φ u (X_init c) 2 := fun c u ↦
    (r.sphereField_sol_equator_sign ordConnected_univ
      (fun v _ ↦ (hΦ _ (liftUpperHemisphere_mem_poincareSphere _) v).2.hasDerivWithinAt)
      (mem_univ 0) (mem_univ u)).2.1 (by simpa [Φ] using liftUpperHemisphere_two_pos (s₀, c))
  have hp_cont : Continuous (fun q : ℝ × ℝ ↦ p q.1 q.2) := by
    have hΦ_c : Continuous (fun q : ℝ × ℝ ↦ Φ (-q.2) (X_init q.1)) :=
      Φ.continuous continuous_snd.neg
        (contDiff_liftUpperHemisphere.continuous.comp (continuous_const.prodMk continuous_fst))
    have hc (i : Fin 3) : Continuous (fun q : ℝ × ℝ ↦ Φ (-q.2) (X_init q.1) i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hΦ_c
    rw [show (fun q : ℝ × ℝ ↦ p q.1 q.2) = fun q ↦
        (Φ (-q.2) (X_init q.1) 0 / Φ (-q.2) (X_init q.1) 2,
          Φ (-q.2) (X_init q.1) 1 / Φ (-q.2) (X_init q.1) 2) from
      funext fun q ↦ centralProj_def _]
    exact ((hc 0).div (hc 2) fun q ↦ (hΦ_2 q.1 (-q.2)).ne').prodMk
      ((hc 1).div (hc 2) fun q ↦ (hΦ_2 q.1 (-q.2)).ne')
  have hp_deriv : ∀ c τ, HasDerivAt (p c) (-(Φ (-τ) (X_init c) 2) • r.field (p c τ)) τ :=
    fun c τ ↦ (r.hasDerivAt_centralProj_of_sphere
      (fun u ↦ (hΦ _ (liftUpperHemisphere_mem_poincareSphere (s₀, c)) u).1)
      (fun u ↦ hΦ_2 c u)
      (fun u ↦ (hΦ _ (liftUpperHemisphere_mem_poincareSphere (s₀, c)) u).2) (-τ)).scomp τ
      (hasDerivAt_neg τ) |>.congr_deriv (by simp [p, Φ, X_init, neg_smul])
  have hp0 : ∀ c, p c 0 = (s₀, c) := fun c ↦ by simp [p, Φ, X_init]
  let E_m : Set ℝ := {c | ∃ τ > 0, (∀ u ∈ Icc 0 τ, r.stationaryPt.1 < (p c u).1) ∧
    (∀ u ∈ Icc 0 τ, r.sDot (p c u).1 (p c u).2 < 0) ∧ 0 < r.cDot (p c τ).1 (p c τ).2}
  let E_p : Set ℝ := {c | ∃ τ > 0, (∀ u ∈ Icc 0 τ, r.stationaryPt.1 < (p c u).1) ∧
    (∀ u ∈ Icc 0 τ, r.cDot (p c u).1 (p c u).2 < 0) ∧ 0 < r.sDot (p c τ).1 (p c τ).2}
  have hF_s : Continuous (fun q : ℝ × ℝ ↦ r.sDot (p q.1 q.2).1 (p q.1 q.2).2) := by
    rw [show (fun q : ℝ × ℝ ↦ r.sDot (p q.1 q.2).1 (p q.1 q.2).2) =
        fun q ↦ (r.field (p q.1 q.2)).1 from funext fun q ↦ by simp [field_apply]]
    exact (r.contDiff_field.continuous.comp hp_cont).fst
  have hF_c : Continuous (fun q : ℝ × ℝ ↦ r.cDot (p q.1 q.2).1 (p q.1 q.2).2) := by
    rw [show (fun q : ℝ × ℝ ↦ r.cDot (p q.1 q.2).1 (p q.1 q.2).2) =
        fun q ↦ (r.field (p q.1 q.2)).2 from funext fun q ↦ by simp [field_apply]]
    exact (r.contDiff_field.continuous.comp hp_cont).snd
  have hEm_open : IsOpen E_m := by
    rw [show E_m = ⋃ τ : {x : ℝ // 0 < x},
        ({c | ∀ u ∈ Icc 0 τ.1, r.stationaryPt.1 - (p c u).1 < 0} ∩
         {c | ∀ u ∈ Icc 0 τ.1, r.sDot (p c u).1 (p c u).2 < 0}) ∩
        {c | 0 < r.cDot (p c τ.1).1 (p c τ.1).2} by
      ext c; simp only [E_m, mem_ofPred, mem_iUnion, mem_inter_iff, Subtype.exists, sub_neg,
        exists_prop, and_assoc]]
    exact isOpen_iUnion fun τ ↦ ((isOpen_forall_Icc_neg (continuous_const.sub hp_cont.fst) τ.1
      ).inter (isOpen_forall_Icc_neg hF_s τ.1)).inter
      (isOpen_Ioi.preimage (hF_c.comp (continuous_id.prodMk continuous_const)))
  have hEp_open : IsOpen E_p := by
    rw [show E_p = ⋃ τ : {x : ℝ // 0 < x},
        ({c | ∀ u ∈ Icc 0 τ.1, r.stationaryPt.1 - (p c u).1 < 0} ∩
         {c | ∀ u ∈ Icc 0 τ.1, r.cDot (p c u).1 (p c u).2 < 0}) ∩
        {c | 0 < r.sDot (p c τ.1).1 (p c τ.1).2} by
      ext c; simp only [E_p, mem_ofPred, mem_iUnion, mem_inter_iff, Subtype.exists, sub_neg,
        exists_prop, and_assoc]]
    exact isOpen_iUnion fun τ ↦ ((isOpen_forall_Icc_neg (continuous_const.sub hp_cont.fst) τ.1
      ).inter (isOpen_forall_Icc_neg hF_c τ.1)).inter
      (isOpen_Ioi.preimage (hF_s.comp (continuous_id.prodMk continuous_const)))
  have hdisj : Disjoint E_m E_p := disjoint_left.mpr fun c hm hp ↦ by
    obtain ⟨τ₁, hτ₁, _, hs₁, hc₁⟩ := hm; obtain ⟨τ₂, hτ₂, _, hc₂, hs₂⟩ := hp
    rcases le_total τ₁ τ₂ with hle | hle
    · linarith [hc₂ τ₁ ⟨hτ₁.le, hle⟩]
    · linarith [hs₁ τ₂ ⟨hτ₂.le, hle⟩]
  have hpush_c : ∀ c u₀, r.stationaryPt.1 < (p c u₀).1 → r.cDot (p c u₀).1 (p c u₀).2 = 0 →
      r.sDot (p c u₀).1 (p c u₀).2 < 0 →
      ∀ᶠ τ in 𝓝[>] u₀, r.stationaryPt.1 < (p c τ).1 ∧ r.sDot (p c τ).1 (p c τ).2 < 0 ∧
        0 < r.cDot (p c τ).1 (p c τ).2 := fun c u₀ hsu hc0 hsn ↦ by
    have h2 : 0 < r.k1 * (p c u₀).1 + r.km1 + r.k2 := by nlinarith [hs_nn.trans hsu.le]
    have hceq : (p c u₀).2 = r.cNullcline (p c u₀).1 := by
      rw [r.cDot_factorization h2.ne'] at hc0; nlinarith
    have hce_pos : 0 < r.eT - (p c u₀).2 := by
      rw [hceq, cNullcline_apply, sub_pos, div_lt_iff₀ h2]
      nlinarith [mul_pos hk2 heT, mul_nonneg hkm1 heT.le]
    have hdc := (r.hasDerivAt_sDot_cDot_along (hp_deriv c u₀)).1
    have hd_pos : 0 < -(Φ (-u₀) (X_init c) 2) *
        (r.k1 * (r.eT - (p c u₀).2) * r.sDot (p c u₀).1 (p c u₀).2 -
          (r.k1 * (p c u₀).1 + r.km1 + r.k2) * r.cDot (p c u₀).1 (p c u₀).2) := by
      rw [hc0, mul_zero, sub_zero]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hΦ_2 c (-u₀)))
        (mul_neg_of_pos_of_neg (mul_pos hk1 hce_pos) hsn)
    have hcont_c : Continuous (fun τ ↦ p c τ) :=
      hp_cont.comp ((continuous_const (y := c)).prodMk continuous_id)
    have hnhds : ∀ᶠ τ in 𝓝 u₀,
        r.stationaryPt.1 < (p c τ).1 ∧ r.sDot (p c τ).1 (p c τ).2 < 0 :=
      Filter.Eventually.and ((isOpen_Ioi.preimage hcont_c.fst).mem_nhds hsu)
        ((isOpen_Iio.preimage (hF_s.comp ((continuous_const (y := c)).prodMk continuous_id))
          ).mem_nhds hsn)
    filter_upwards [hnhds.filter_mono nhdsWithin_le_nhds,
      pos_right_of_hasDerivAt_pos hc0 hdc hd_pos] with τ h12 h3 using ⟨h12.1, h12.2, h3⟩
  have hpush_s : ∀ c u₀, r.stationaryPt.1 < (p c u₀).1 → r.sDot (p c u₀).1 (p c u₀).2 = 0 →
      r.cDot (p c u₀).1 (p c u₀).2 < 0 →
      ∀ᶠ τ in 𝓝[>] u₀, r.stationaryPt.1 < (p c τ).1 ∧ r.cDot (p c τ).1 (p c τ).2 < 0 ∧
        0 < r.sDot (p c τ).1 (p c τ).2 := fun c u₀ hsu hs0 hcn ↦ by
    have h1 : 0 < r.k1 * (p c u₀).1 + r.km1 :=
      add_pos_of_pos_of_nonneg (mul_pos hk1 (hs_nn.trans_lt hsu)) hkm1
    have hds := (r.hasDerivAt_sDot_cDot_along (hp_deriv c u₀)).2
    have hd_pos : 0 < -(Φ (-u₀) (X_init c) 2) *
        (-r.k1 * (r.eT - (p c u₀).2) * r.sDot (p c u₀).1 (p c u₀).2 +
          (r.k1 * (p c u₀).1 + r.km1) * r.cDot (p c u₀).1 (p c u₀).2) := by
      rw [hs0, mul_zero, zero_add]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (hΦ_2 c (-u₀))) (mul_neg_of_pos_of_neg h1 hcn)
    have hcont_c : Continuous (fun τ ↦ p c τ) :=
      hp_cont.comp ((continuous_const (y := c)).prodMk continuous_id)
    have hnhds : ∀ᶠ τ in 𝓝 u₀,
        r.stationaryPt.1 < (p c τ).1 ∧ r.cDot (p c τ).1 (p c τ).2 < 0 :=
      Filter.Eventually.and ((isOpen_Ioi.preimage hcont_c.fst).mem_nhds hsu)
        ((isOpen_Iio.preimage (hF_c.comp ((continuous_const (y := c)).prodMk continuous_id))
          ).mem_nhds hcn)
    filter_upwards [hnhds.filter_mono nhdsWithin_le_nhds,
      pos_right_of_hasDerivAt_pos hs0 hds hd_pos] with τ h12 h3 using ⟨h12.1, h12.2, h3⟩
  have h1_s0 : 0 < r.k1 * s₀ + r.km1 :=
    add_pos_of_pos_of_nonneg (mul_pos hk1 hs₀_pos) hkm1
  have h2_s0 : 0 < r.k1 * s₀ + r.km1 + r.k2 := add_pos h1_s0 hk2
  have hEm_mem : r.cNullcline s₀ ∈ E_m := by
    set c_l := r.cNullcline s₀
    have hc0 : r.cDot (p c_l 0).1 (p c_l 0).2 = 0 := by
      rw [hp0, r.cDot_factorization h2_s0.ne']; simp [c_l]
    have hsn : r.sDot (p c_l 0).1 (p c_l 0).2 < 0 := by
      rw [hp0, r.sDot_factorization h1_s0.ne']
      exact mul_neg_of_pos_of_neg h1_s0 (by linarith [hord0.2.1])
    have hcont_c : Continuous (fun τ ↦ p c_l τ) :=
      hp_cont.comp ((continuous_const (y := c_l)).prodMk continuous_id)
    have hnhds : ∀ᶠ τ in 𝓝 (0 : ℝ),
        r.stationaryPt.1 < (p c_l τ).1 ∧ r.sDot (p c_l τ).1 (p c_l τ).2 < 0 :=
      Filter.Eventually.and
        ((isOpen_Ioi.preimage hcont_c.fst).mem_nhds (by simpa [hp0] using hs₀))
        ((isOpen_Iio.preimage (hF_s.comp ((continuous_const (y := c_l)).prodMk continuous_id))
          ).mem_nhds hsn)
    obtain ⟨δ, hδ, hδ_p⟩ := Metric.eventually_nhds_iff.mp hnhds
    obtain ⟨τ, ⟨_, _, hc_pos⟩, hτ_ioo⟩ :=
      ((hpush_c c_l 0 (by simpa [hp0] using hs₀) hc0 hsn).and
        (Ioo_mem_nhdsGT (half_pos hδ))).exists
    have hbd : ∀ u ∈ Icc 0 τ, dist u 0 < δ := fun u hu ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2, hτ_ioo.2]
    exact ⟨τ, hτ_ioo.1, fun u hu ↦ (hδ_p (hbd u hu)).1, fun u hu ↦ (hδ_p (hbd u hu)).2, hc_pos⟩
  have hEp_mem : r.sNullcline s₀ ∈ E_p := by
    set c_u := r.sNullcline s₀
    have hs0 : r.sDot (p c_u 0).1 (p c_u 0).2 = 0 := by
      rw [hp0, r.sDot_factorization h1_s0.ne']; simp [c_u]
    have hcn : r.cDot (p c_u 0).1 (p c_u 0).2 < 0 := by
      rw [hp0, r.cDot_factorization h2_s0.ne']
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith [hord0.2.1])
    have hcont_c : Continuous (fun τ ↦ p c_u τ) :=
      hp_cont.comp ((continuous_const (y := c_u)).prodMk continuous_id)
    have hnhds : ∀ᶠ τ in 𝓝 (0 : ℝ),
        r.stationaryPt.1 < (p c_u τ).1 ∧ r.cDot (p c_u τ).1 (p c_u τ).2 < 0 :=
      Filter.Eventually.and
        ((isOpen_Ioi.preimage hcont_c.fst).mem_nhds (by simpa [hp0] using hs₀))
        ((isOpen_Iio.preimage (hF_c.comp ((continuous_const (y := c_u)).prodMk continuous_id))
          ).mem_nhds hcn)
    obtain ⟨δ, hδ, hδ_p⟩ := Metric.eventually_nhds_iff.mp hnhds
    obtain ⟨τ, ⟨_, _, hs_pos⟩, hτ_ioo⟩ :=
      ((hpush_s c_u 0 (by simpa [hp0] using hs₀) hs0 hcn).and
        (Ioo_mem_nhdsGT (half_pos hδ))).exists
    have hbd : ∀ u ∈ Icc 0 τ, dist u 0 < δ := fun u hu ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2, hτ_ioo.2]
    exact ⟨τ, hτ_ioo.1, fun u hu ↦ (hδ_p (hbd u hu)).1, fun u hu ↦ (hδ_p (hbd u hu)).2, hs_pos⟩
  have hex_c0 : ∃ c₀ ∈ Icc (r.cNullcline s₀) (r.sNullcline s₀), c₀ ∉ E_m ∧ c₀ ∉ E_p := by
    by_contra hall; push Not at hall
    obtain ⟨c, _, hm, hp⟩ := isPreconnected_Icc E_m E_p hEm_open hEp_open
      (fun c hc ↦ (Classical.em (c ∈ E_m)).elim Or.inl fun hn ↦ Or.inr (hall c hc hn))
      ⟨r.cNullcline s₀, ⟨le_rfl, hord0.2.1.le⟩, hEm_mem⟩
      ⟨r.sNullcline s₀, ⟨hord0.2.1.le, le_rfl⟩, hEp_mem⟩
    exact disjoint_left.mp hdisj hm hp
  obtain ⟨c₀, hc₀_I, hc₀_nm, hc₀_np⟩ := hex_c0
  have hstay : ∀ τ ≥ 0, s₀ ≤ (p c₀ τ).1 ∧ p c₀ τ ∈ r.rightAntifunnel := by
    have hcont_c0 : Continuous (fun τ ↦ p c₀ τ) :=
      hp_cont.comp ((continuous_const (y := c₀)).prodMk continuous_id)
    have hclosed : ∀ τ ≥ 0, s₀ ≤ (p c₀ τ).1 ∧ r.cDot (p c₀ τ).1 (p c₀ τ).2 ≤ 0 ∧
        r.sDot (p c₀ τ).1 (p c₀ τ).2 ≤ 0 := by
      by_contra hbad; push Not at hbad
      let B := {τ ∈ Ici (0 : ℝ) | (p c₀ τ).1 < s₀ ∨ 0 < r.cDot (p c₀ τ).1 (p c₀ τ).2 ∨
        0 < r.sDot (p c₀ τ).1 (p c₀ τ).2}
      have hB_ne : B.Nonempty := by
        obtain ⟨τ, hτ, h⟩ := hbad
        refine ⟨τ, hτ, (lt_or_ge (p c₀ τ).1 s₀).elim Or.inl fun hs ↦
          (lt_or_ge 0 (r.cDot (p c₀ τ).1 (p c₀ τ).2)).elim (Or.inr ∘ Or.inl) fun hc ↦
            Or.inr (Or.inr (h hs hc))⟩
      set τ_star := sInf B
      have hτ_nn : 0 ≤ τ_star := le_csInf hB_ne fun _ h ↦ h.1
      have hbef : ∀ u ∈ Ico 0 τ_star, s₀ ≤ (p c₀ u).1 ∧ r.cDot (p c₀ u).1 (p c₀ u).2 ≤ 0 ∧
          r.sDot (p c₀ u).1 (p c₀ u).2 ≤ 0 := fun u hu ↦ by
        have huB : u ∉ B := fun h ↦ not_le_of_gt hu.2 (csInf_le ⟨0, fun _ h' ↦ h'.1⟩ h)
        by_contra hnot; push Not at hnot
        exact huB ⟨hu.1, (lt_or_ge (p c₀ u).1 s₀).elim Or.inl fun hs ↦
          (lt_or_ge 0 (r.cDot (p c₀ u).1 (p c₀ u).2)).elim (Or.inr ∘ Or.inl) fun hc ↦
            Or.inr (Or.inr (hnot hs hc))⟩
      have hat : s₀ ≤ (p c₀ τ_star).1 ∧ r.cDot (p c₀ τ_star).1 (p c₀ τ_star).2 ≤ 0 ∧
          r.sDot (p c₀ τ_star).1 (p c₀ τ_star).2 ≤ 0 := by
        rcases eq_or_lt_of_le hτ_nn with h0 | hpos
        · rw [← h0, hp0]
          exact ⟨le_rfl, by rw [r.cDot_factorization h2_s0.ne']; nlinarith [hc₀_I.1],
            by rw [r.sDot_factorization h1_s0.ne']; nlinarith [hc₀_I.2]⟩
        · have hev : ∀ᶠ u in 𝓝[<] τ_star, u ∈ Ioo 0 τ_star := Ioo_mem_nhdsLT hpos
          exact ⟨ge_of_tendsto ((hcont_c0.fst.tendsto τ_star).mono_left nhdsWithin_le_nhds)
              (hev.mono fun u hu ↦ (hbef u ⟨hu.1.le, hu.2⟩).1),
            le_of_tendsto (((hF_c.comp ((continuous_const (y := c₀)).prodMk continuous_id)
              ).tendsto τ_star).mono_left nhdsWithin_le_nhds)
              (hev.mono fun u hu ↦ (hbef u ⟨hu.1.le, hu.2⟩).2.1),
            le_of_tendsto (((hF_s.comp ((continuous_const (y := c₀)).prodMk continuous_id)
              ).tendsto τ_star).mono_left nhdsWithin_le_nhds)
              (hev.mono fun u hu ↦ (hbef u ⟨hu.1.le, hu.2⟩).2.2)⟩
      have hnb_at : ∀ u, s₀ ≤ (p c₀ u).1 →
          ¬ (r.cDot (p c₀ u).1 (p c₀ u).2 = 0 ∧ r.sDot (p c₀ u).1 (p c₀ u).2 = 0) :=
        fun u hsu ⟨hc0, hs0⟩ ↦ by
          have hm : p c₀ u ∈ r.stationarySet := mem_stationarySet_iff.mpr ⟨hs0, hc0⟩
          rw [stationarySet_eq_singleton_of_isGeneric hgen, mem_singleton_iff] at hm
          have := congrArg Prod.fst hm; linarith
      have hstrict_bef : ∀ u ∈ Ico 0 τ_star, r.cDot (p c₀ u).1 (p c₀ u).2 < 0 ∧
          r.sDot (p c₀ u).1 (p c₀ u).2 < 0 := fun u hu ↦ by
        refine ⟨lt_of_le_of_ne (hbef u hu).2.1 fun hc0 ↦ ?_,
          lt_of_le_of_ne (hbef u hu).2.2 fun hs0 ↦ ?_⟩
        · have hsn := lt_of_le_of_ne (hbef u hu).2.2 fun hs0 ↦ hnb_at u (hbef u hu).1 ⟨hc0, hs0⟩
          obtain ⟨v, _, hv⟩ := ((hpush_c c₀ u (hs₀.trans_le (hbef u hu).1) hc0 hsn
            ).and (Ioo_mem_nhdsGT hu.2)).exists
          linarith [(hbef v ⟨hu.1.trans hv.1.le, hv.2⟩).2.1]
        · have hcn := lt_of_le_of_ne (hbef u hu).2.1 fun hc0 ↦ hnb_at u (hbef u hu).1 ⟨hc0, hs0⟩
          obtain ⟨v, _, hv⟩ := ((hpush_s c₀ u (hs₀.trans_le (hbef u hu).1) hs0 hcn
            ).and (Ioo_mem_nhdsGT hu.2)).exists
          linarith [(hbef v ⟨hu.1.trans hv.1.le, hv.2⟩).2.2]
      by_cases hcs_lt : r.cDot (p c₀ τ_star).1 (p c₀ τ_star).2 < 0 ∧
          r.sDot (p c₀ τ_star).1 (p c₀ τ_star).2 < 0
      · have hnhds : ∀ᶠ τ in 𝓝 τ_star, r.cDot (p c₀ τ).1 (p c₀ τ).2 < 0 ∧
            r.sDot (p c₀ τ).1 (p c₀ τ).2 < 0 :=
          Filter.Eventually.and
            ((isOpen_Iio.preimage (hF_c.comp ((continuous_const (y := c₀)).prodMk continuous_id))
              ).mem_nhds hcs_lt.1)
            ((isOpen_Iio.preimage (hF_s.comp ((continuous_const (y := c₀)).prodMk continuous_id))
              ).mem_nhds hcs_lt.2)
        obtain ⟨δ, hδ, hδ_p⟩ := Metric.eventually_nhds_iff.mp hnhds
        obtain ⟨τ, hτB, hτ_lt⟩ :=
          exists_lt_of_csInf_lt hB_ne (lt_add_of_pos_right τ_star (half_pos hδ))
        have hτ_ge : τ_star ≤ τ := csInf_le ⟨0, fun _ h ↦ h.1⟩ hτB
        have hlt_all : ∀ u ∈ Icc τ_star τ, r.cDot (p c₀ u).1 (p c₀ u).2 < 0 ∧
            r.sDot (p c₀ u).1 (p c₀ u).2 < 0 := fun u hu ↦ hδ_p (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2])
        have hs_ge_s₀ : s₀ ≤ (p c₀ τ).1 := by
          have hm := monotoneOn_of_deriv_nonneg (convex_Icc τ_star τ) hcont_c0.fst.continuousOn
            (fun u _ ↦ (hd_fst (hp_deriv c₀ u)).differentiableAt.differentiableWithinAt)
            fun u hu ↦ by
              rw [interior_Icc] at hu; rw [(hd_fst (hp_deriv c₀ u)).deriv]
              simpa [field_apply] using mul_nonneg_of_nonpos_of_nonpos
                (neg_nonpos.mpr (hΦ_2 c₀ (-u)).le) (hlt_all u ⟨hu.1.le, hu.2.le⟩).2.le
          exact hat.1.trans (hm ⟨le_rfl, hτ_ge⟩ ⟨hτ_ge, le_rfl⟩ hτ_ge)
        rcases hτB.2 with h1 | h2 | h3
        · linarith
        · linarith [(hlt_all τ ⟨hτ_ge, le_rfl⟩).1]
        · linarith [(hlt_all τ ⟨hτ_ge, le_rfl⟩).2]
      · by_cases hc0 : r.cDot (p c₀ τ_star).1 (p c₀ τ_star).2 = 0
        · have hsn := lt_of_le_of_ne hat.2.2 fun hs0 ↦ hnb_at τ_star hat.1 ⟨hc0, hs0⟩
          have hnhds : ∀ᶠ τ in 𝓝 τ_star, r.stationaryPt.1 < (p c₀ τ).1 ∧
              r.sDot (p c₀ τ).1 (p c₀ τ).2 < 0 :=
            Filter.Eventually.and
              ((isOpen_Ioi.preimage hcont_c0.fst).mem_nhds (hs₀.trans_le hat.1))
              ((isOpen_Iio.preimage
                (hF_s.comp ((continuous_const (y := c₀)).prodMk continuous_id))).mem_nhds hsn)
          obtain ⟨δ, hδ, hδ_p⟩ := Metric.eventually_nhds_iff.mp hnhds
          obtain ⟨τ, ⟨_, _, hc_pos⟩, hτ_ioo⟩ :=
            ((hpush_c c₀ τ_star (hs₀.trans_le hat.1) hc0 hsn).and
              (Ioo_mem_nhdsGT (lt_add_of_pos_right τ_star (half_pos hδ)))).exists
          have hbd : ∀ u ∈ Icc τ_star τ, dist u τ_star < δ := fun u hu ↦ by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2, hτ_ioo.2]
          exact hc₀_nm ⟨τ, hτ_nn.trans_lt hτ_ioo.1,
            fun u hu ↦ (lt_or_ge u τ_star).elim (fun h ↦ hs₀.trans_le (hbef u ⟨hu.1, h⟩).1)
              (fun h ↦ (hδ_p (hbd u ⟨h, hu.2⟩)).1),
            fun u hu ↦ (lt_or_ge u τ_star).elim (fun h ↦ (hstrict_bef u ⟨hu.1, h⟩).2)
              (fun h ↦ (hδ_p (hbd u ⟨h, hu.2⟩)).2), hc_pos⟩
        · have hcn := lt_of_le_of_ne hat.2.1 hc0
          have hs0 : r.sDot (p c₀ τ_star).1 (p c₀ τ_star).2 = 0 := by
            by_contra hsne; exact hcs_lt ⟨hcn, lt_of_le_of_ne hat.2.2 hsne⟩
          have hnhds : ∀ᶠ τ in 𝓝 τ_star, r.stationaryPt.1 < (p c₀ τ).1 ∧
              r.cDot (p c₀ τ).1 (p c₀ τ).2 < 0 :=
            Filter.Eventually.and
              ((isOpen_Ioi.preimage hcont_c0.fst).mem_nhds (hs₀.trans_le hat.1))
              ((isOpen_Iio.preimage
                (hF_c.comp ((continuous_const (y := c₀)).prodMk continuous_id))).mem_nhds hcn)
          obtain ⟨δ, hδ, hδ_p⟩ := Metric.eventually_nhds_iff.mp hnhds
          obtain ⟨τ, ⟨_, _, hs_pos⟩, hτ_ioo⟩ :=
            ((hpush_s c₀ τ_star (hs₀.trans_le hat.1) hs0 hcn).and
              (Ioo_mem_nhdsGT (lt_add_of_pos_right τ_star (half_pos hδ)))).exists
          have hbd : ∀ u ∈ Icc τ_star τ, dist u τ_star < δ := fun u hu ↦ by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2, hτ_ioo.2]
          exact hc₀_np ⟨τ, hτ_nn.trans_lt hτ_ioo.1,
            fun u hu ↦ (lt_or_ge u τ_star).elim (fun h ↦ hs₀.trans_le (hbef u ⟨hu.1, h⟩).1)
              (fun h ↦ (hδ_p (hbd u ⟨h, hu.2⟩)).1),
            fun u hu ↦ (lt_or_ge u τ_star).elim (fun h ↦ (hstrict_bef u ⟨hu.1, h⟩).1)
              (fun h ↦ (hδ_p (hbd u ⟨h, hu.2⟩)).2), hs_pos⟩
    intro τ hτ
    obtain ⟨hs_ge, hc_le, hs_le⟩ := hclosed τ hτ
    have hp_pos : 0 < (p c₀ τ).1 := hs₀_pos.trans_le hs_ge
    have h1 : 0 < r.k1 * (p c₀ τ).1 + r.km1 :=
      add_pos_of_pos_of_nonneg (mul_pos hk1 hp_pos) hkm1
    have h2 : 0 < r.k1 * (p c₀ τ).1 + r.km1 + r.k2 := add_pos h1 hk2
    exact ⟨hs_ge, mem_rightAntifunnel_iff.mpr ⟨hs₀.trans_le hs_ge,
      by rw [r.cDot_factorization h2.ne'] at hc_le; nlinarith,
      by rw [r.sDot_factorization h1.ne'] at hs_le; nlinarith⟩⟩
  refine ⟨fun t ↦ Φ t (X_init c₀),
    fun t ↦ (hΦ _ (liftUpperHemisphere_mem_poincareSphere (s₀, c₀)) t).1,
    fun t ↦ hΦ_2 c₀ t,
    fun t ↦ (hΦ _ (liftUpperHemisphere_mem_poincareSphere (s₀, c₀)) t).2,
    fun t ht ↦ ?_⟩
  simpa [p, s₀] using hstay (-t) (neg_nonneg.mpr ht)

lemma exists_distinguished_sphere_subcritical {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k0 < r.k2 * r.eT) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t, γ t ∈ poincareSphere ∧ 0 ≤ γ t 0 ∧ 0 ≤ γ t 1 ∧ 0 < γ t 2) ∧
      (∀ t, HasDerivAt γ (r.sphereField (γ t)) t) ∧
      (∀ t ≤ 0, centralProj (γ t) ∈ r.rightAntifunnel) ∧
      Tendsto γ atBot (𝓝 equatorP1) ∧
      Tendsto γ atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) ∧
      Tendsto (fun t ↦ (centralProj (γ t)).1) atBot atTop ∧
      Tendsto (fun t ↦ (centralProj (γ t)).2) atBot (𝓝 r.eT) := by
  obtain ⟨hk1, hk2, heT, _, hs_nn, _, _⟩ := r.subcritical_pos hr hgen hcap
  have hkm1 : 0 ≤ r.km1 := (isNonneg_iff.mp hr).2.2.2.2
  let s₀ := r.stationaryPt.1 + 1
  have hs₀ : r.stationaryPt.1 < s₀ := by dsimp [s₀]; linarith
  have hs₀_pos : 0 < s₀ := hs_nn.trans_lt hs₀
  have hord0 := r.cNullcline_lt_sNullcline_of_gt_stationaryPt hr hgen hcap hs₀
  obtain ⟨γ, hγ_S, hγ_2, hγ_d, hγ_stay⟩ := r.exists_antifunnel_backward_orbit hr hgen hcap
  have hγ_af : ∀ t ≤ 0, centralProj (γ t) ∈ r.rightAntifunnel := fun t ht ↦ (hγ_stay t ht).2
  have hγ_Q : ∀ t, 0 ≤ γ t 0 ∧ 0 ≤ γ t 1 := fun t ↦ by
    rcases le_total t 0 with ht | ht
    · obtain ⟨hs_gt, hcl, _⟩ := mem_rightAntifunnel_iff.mp (hγ_af t ht)
      have hs_p : 0 ≤ (centralProj (γ t)).1 := hs_nn.trans hs_gt.le
      have hc_p : 0 ≤ (centralProj (γ t)).2 := (cNullcline_nonneg_le_eT hr hs_p).1.trans hcl
      rw [centralProj_fst] at hs_p; rw [centralProj_snd] at hc_p
      exact ⟨(div_nonneg_iff.mp hs_p).elim (·.1) (fun h ↦ absurd (hγ_2 t) (not_lt.mpr h.2)),
        (div_nonneg_iff.mp hc_p).elim (·.1) (fun h ↦ absurd (hγ_2 t) (not_lt.mpr h.2))⟩
    · obtain ⟨hs_gt, hcl0, _⟩ := mem_rightAntifunnel_iff.mp (hγ_af 0 le_rfl)
      have hx₀ : centralProj (γ 0) ∈ firstQuadrant := by
        rw [mem_firstQuadrant_iff]
        have hs0 : 0 ≤ (centralProj (γ 0)).1 := hs_nn.trans hs_gt.le
        exact ⟨hs0, (cNullcline_nonneg_le_eT hr hs0).1.trans hcl0⟩
      obtain ⟨x, hx, hxQ, _⟩ := r.existsUnique_globalForward_firstQuadrant hr hx₀
      obtain ⟨τ, hτ, _⟩ := r.sphere_eq_lift_forward (hγ_S 0) (hγ_2 0)
        (fun u _ ↦ (hγ_d u).hasDerivWithinAt) hx
      rw [(hτ t ht).2]
      obtain ⟨hx1, hx2⟩ := mem_firstQuadrant_iff.mp (hxQ (τ t) (hτ t ht).1)
      exact ⟨by simpa using div_nonneg hx1 (Real.sqrt_nonneg _),
        by simpa using div_nonneg hx2 (Real.sqrt_nonneg _)⟩
  have hγ_top : Tendsto γ atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) :=
    r.tendsto_stationaryPt_of_sphereField hr hgen hcap (hγ_S 0) (hγ_Q 0).1 (hγ_Q 0).2 (hγ_2 0)
      fun t _ ↦ (hγ_d t).hasDerivWithinAt
  have hcp_d := r.hasDerivAt_centralProj_of_sphere hγ_S hγ_2 hγ_d
  have hs_bot : Tendsto (fun t ↦ (centralProj (γ t)).1) atBot atTop := by
    have hs_anti : AntitoneOn (fun t ↦ (centralProj (γ t)).1) (Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun t _ ↦ (hd_fst (hcp_d t)).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hd_fst (hcp_d t)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht0 : t ≤ 0 := interior_subset ht
          rw [(hd_fst (hcp_d t)).deriv]
          have hs_gt : 0 < (centralProj (γ t)).1 :=
            hs_nn.trans_lt (mem_rightAntifunnel_iff.mp (hγ_af t ht0)).1
          have h1 : 0 < r.k1 * (centralProj (γ t)).1 + r.km1 :=
            add_pos_of_pos_of_nonneg (mul_pos hk1 hs_gt) hkm1
          have hsd : r.sDot (centralProj (γ t)).1 (centralProj (γ t)).2 ≤ 0 := by
            rw [r.sDot_factorization h1.ne']
            nlinarith [(mem_rightAntifunnel_iff.mp (hγ_af t ht0)).2.2]
          simpa [field_apply] using mul_nonpos_of_nonneg_of_nonpos (hγ_2 t).le hsd
    by_contra hnot
    have hbdd : ∃ M : ℝ, ∀ t ≤ 0, (centralProj (γ t)).1 ≤ M := by
      by_contra hunb; push Not at hunb
      refine hnot (tendsto_atTop.mpr fun B ↦ ?_)
      obtain ⟨T, hT0, hTB⟩ := hunb B
      exact eventually_atBot.mpr ⟨T, fun t ht ↦ hTB.le.trans (hs_anti (ht.trans hT0) hT0 ht)⟩
    obtain ⟨M, hM⟩ := hbdd
    have hδ : 0 < r.k2 * r.cNullcline s₀ - r.k0 := by
      have hc := hord0.1; rw [stationaryPt_snd, div_lt_iff₀ hk2] at hc; linarith
    set η := (1 / Real.sqrt (1 + M ^ 2 + r.eT ^ 2)) * (r.k2 * r.cNullcline s₀ - r.k0)
    have hη : 0 < η := mul_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) hδ
    have hsum_d : ∀ t, HasDerivAt (fun u ↦ (centralProj (γ u)).1 + (centralProj (γ u)).2 + η * u)
        (γ t 2 * (r.k0 - r.k2 * (centralProj (γ t)).2) + η) t := fun t ↦
      (((hd_fst (hcp_d t)).add (hd_snd (hcp_d t))).add ((hasDerivAt_id t).const_mul η)
        ).congr_deriv (by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, field_apply, mul_one]
          have hsc := r.sDot_add_cDot (centralProj (γ t)).1 (centralProj (γ t)).2
          rw [← hsc]; ring)
    have hsum_anti : AntitoneOn (fun u ↦ (centralProj (γ u)).1 + (centralProj (γ u)).2 + η * u)
        (Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun u _ ↦ (hsum_d u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hsum_d u).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          have hu0 : u ≤ 0 := interior_subset hu
          rw [(hsum_d u).deriv]
          have hSsq : γ u 0 ^ 2 + γ u 1 ^ 2 + γ u 2 ^ 2 = 1 :=
            mem_poincareSphere_iff.mp (hγ_S u)
          have h2sq : γ u 2 ^ 2 *
              (1 + (centralProj (γ u)).1 ^ 2 + (centralProj (γ u)).2 ^ 2) = 1 := by
            rw [centralProj_fst, centralProj_snd]; field_simp [(hγ_2 u).ne']; linarith
          obtain ⟨hsu_gt, hcl_u, hcu_u⟩ := mem_rightAntifunnel_iff.mp (hγ_af u hu0)
          have hs_p : 0 ≤ (centralProj (γ u)).1 := hs_nn.trans hsu_gt.le
          have hc_p : 0 ≤ (centralProj (γ u)).2 := (cNullcline_nonneg_le_eT hr hs_p).1.trans hcl_u
          have hce_u : (centralProj (γ u)).2 ≤ r.eT :=
            hcu_u.trans (r.cNullcline_lt_sNullcline_of_gt_stationaryPt hr hgen hcap hsu_gt).2.2
          have hs_sq : (centralProj (γ u)).1 ^ 2 ≤ M ^ 2 :=
            sq_le_sq' (by linarith [hM u hu0]) (hM u hu0)
          have hc_sq : (centralProj (γ u)).2 ^ 2 ≤ r.eT ^ 2 := sq_le_sq' (by linarith) hce_u
          have hsum_le : 1 + (centralProj (γ u)).1 ^ 2 + (centralProj (γ u)).2 ^ 2 ≤
              1 + M ^ 2 + r.eT ^ 2 := by linarith
          have hsq_pos : 0 < 1 + (centralProj (γ u)).1 ^ 2 + (centralProj (γ u)).2 ^ 2 := by
            positivity
          have hsq_le : 1 / (1 + M ^ 2 + r.eT ^ 2) ≤ γ u 2 ^ 2 :=
            (div_le_div_of_nonneg_left zero_le_one hsq_pos hsum_le).trans_eq (by
              rw [div_eq_iff hsq_pos.ne']; linarith)
          have h2_lb : 1 / Real.sqrt (1 + M ^ 2 + r.eT ^ 2) ≤ γ u 2 := by
            have hrt := Real.sqrt_le_sqrt hsq_le
            rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (hγ_2 u).le] at hrt
          have hcu_ge : r.cNullcline s₀ ≤ (centralProj (γ u)).2 :=
            (cNullcline_mono hr (hγ_stay u hu0).1 (by nlinarith)).trans hcl_u
          have hprod : η ≤ γ u 2 * (r.k2 * (centralProj (γ u)).2 - r.k0) :=
            mul_le_mul h2_lb (by nlinarith) hδ.le (hγ_2 u).le
          linarith
    let T := -((max (M + r.eT - ((centralProj (γ 0)).1 + (centralProj (γ 0)).2) + 1) 1) / η)
    have hT0 : T ≤ 0 := neg_nonpos.mpr (div_nonneg (by positivity) hη.le)
    have hle := hsum_anti hT0 le_rfl hT0
    dsimp only at hle
    have hηT :
        η * T = -max (M + r.eT - ((centralProj (γ 0)).1 + (centralProj (γ 0)).2) + 1) 1 := by
      dsimp [T]; field_simp [hη.ne']
    have hTc : (centralProj (γ T)).2 ≤ r.eT :=
      (mem_rightAntifunnel_iff.mp (hγ_af T hT0)).2.2.trans
        (r.cNullcline_lt_sNullcline_of_gt_stationaryPt hr hgen hcap
          (mem_rightAntifunnel_iff.mp (hγ_af T hT0)).1).2.2
    linarith [hM T hT0,
      le_max_left (M + r.eT - ((centralProj (γ 0)).1 + (centralProj (γ 0)).2) + 1) 1]
  have hc_bot : Tendsto (fun t ↦ (centralProj (γ t)).2) atBot (𝓝 r.eT) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((r.tendsto_cNullcline_atTop hr hgen hcap).comp hs_bot)
      ((r.tendsto_sNullcline_atTop hr hgen hcap).comp hs_bot)
      ((eventually_le_atBot (0 : ℝ)).mono fun _ ht ↦
        (mem_rightAntifunnel_iff.mp (hγ_af _ ht)).2.1)
      ((eventually_le_atBot (0 : ℝ)).mono fun _ ht ↦
        (mem_rightAntifunnel_iff.mp (hγ_af _ ht)).2.2)
  have hγ_bot : Tendsto γ atBot (𝓝 equatorP1) := by
    have hcs : Tendsto (fun t ↦ (centralProj (γ t)).2 / (centralProj (γ t)).1) atBot (𝓝 0) := by
      simpa [mul_zero, div_eq_mul_inv] using hc_bot.mul (tendsto_inv_atTop_zero.comp hs_bot)
    exact (tendsto_liftUpperHemisphere_equatorP1_of hs_bot hcs).congr fun t ↦
      liftUpperHemisphere_centralProj (hγ_S t) (hγ_2 t)
  exact ⟨γ, fun t ↦ ⟨hγ_S t, (hγ_Q t).1, (hγ_Q t).2, hγ_2 t⟩, hγ_d, hγ_af, hγ_bot, hγ_top,
    hs_bot, hc_bot⟩


end ReactionRates

end Papers.arxiv_2101_05532
