module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dai Pra Paolo, Sartori Elena, Tolotti
   Marco, "Polarization and coherence in mean field games driven by private and social utility",
   arXiv:2107.06667 (v1), https://arxiv.org/abs/2107.06667. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06667.PolarizedEquilibria
public import Papers.arxiv_2107_06667.UnpolarizedLemma
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unpolarized Incoherent Equilibria, Endpoint Asymptotics, and Short-Horizon Regimes

This module establishes the endpoint evaluations, joint continuity, polynomial-quotient
representation, and large-horizon asymptotics of the unpolarized consistency gap for
`arXiv:2107.06667v1`, both polynomial derivative claims from Appendix A, the time-derivative
transversality formula at interior tangencies, the complete classification of unpolarized
incoherent equilibria on $[-\epsilon, 0)$, and the tangency-free unpolarized coherent regimes
(large heterogeneity $\epsilon \ge (1 + m_0) / 2$ and short horizons $0 < T \le T^*(\epsilon,
m_0)$, including the $m_0 = 0$ counterparts and the boundary coexistence witness at
$T = T^*(\epsilon, m_0)$).

## Main declarations

- `Papers.arxiv_2107_06667.consistencyGap_zero`,
  `Papers.arxiv_2107_06667.consistencyGap_right_pos_of_le_m₀`,
  `Papers.arxiv_2107_06667.tendsto_consistencyGap_unpolarized_atTop`,
  `Papers.arxiv_2107_06667.consistencyGap_mul_eq_unpolarizedPolyU`: endpoint values, large-time
  limit, and polynomial-quotient identity on $[0, \epsilon]$.
- `Papers.arxiv_2107_06667.appendix_claim_r_gt_half`,
  `Papers.arxiv_2107_06667.hasDerivAt_consistencyGap_time_at_tangent`,
  `Papers.arxiv_2107_06667.deriv_consistencyGap_time_neg_of_le_m₀`,
  `Papers.arxiv_2107_06667.appendix_claim_polyUDeriv_neg_pos`: lower bound $\epsilon T > 1 / 2$,
  time-derivative transversality at interior tangencies, and positive polynomial slope for
  incoherent roots.
- `Papers.arxiv_2107_06667.isUnpolarizedIncoherentEq_iff_neg`,
  `Papers.arxiv_2107_06667.prop_unpolarizedIncoherent_case_i`,
  `Papers.arxiv_2107_06667.prop_unpolarizedIncoherent_case_ii_le_tStar`,
  `Papers.arxiv_2107_06667.prop_unpolarizedIncoherent_case_ii_gt_tStar`: odd-symmetry reduction
  and classification of unpolarized incoherent equilibria.
- `Papers.arxiv_2107_06667.unpolarizedCoherentSol`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_case_ii`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_case_ii_zero_m₀`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_case_iii_lt_tStar`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_case_iii_le_tStar_le_epsStar2`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_case_iii_eq_tStar_gt_epsStar2`,
  `Papers.arxiv_2107_06667.prop_unpolarizedCoherent_zero_m₀_le_tStar`: large-heterogeneity and
  short-horizon unpolarized coherent equilibrium classifications.

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), `` (point
  (ii) and short-horizon point (iii)), ``, and Appendix A
  (``–`` and the proof of ``).

## Formalization Notes

- At $T = T^*(\epsilon, m_0)$ when $\epsilon_*^{(2)}(m_0) < \epsilon < (1 + m_0) / 2$, the left
  derivative $\partial_m^- F(\epsilon, \epsilon, T^*(\epsilon, m_0), m_0)$ is strictly positive, so
  a unique interior equilibrium $m_1 \in (0, \epsilon)$ coexists with the boundary equilibrium
  $m_2 = \epsilon$ (`counterexample_prop3_iii_tStar_gt_epsStar2`).
- In `` point (ii), for $m_0 = 0$ and $T > T^*(\epsilon, 0)$ the regime
  mirrors the zero-bias coherent classification by odd symmetry (`isUnpolarizedIncoherentEq_iff_neg`
  with $m_0 = 0$), whereas strict uniqueness holds unconditionally for all $0 < m_0 \le 1$
  (`prop_unpolarizedIncoherent_case_ii_gt_tStar`).
-/

public section

namespace Papers.arxiv_2107_06667

open Set Filter Topology

/-! ### Endpoint values, joint continuity, polynomial quotient, and large-time limit -/

/-- Left-endpoint value $F(0, \epsilon, T, m_0) = m_0 / (\epsilon T + 1)^2$ for
$\epsilon, T \ge 0$. -/
theorem consistencyGap_zero {ε T m₀ : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    consistencyGap 0 ε T m₀ = m₀ / (ε * T + 1) ^ 2 := by
  rw [consistencyGap_eq_unpolarized_rat hT ⟨by linarith, hε⟩]
  have hd : ε * T + 1 ≠ 0 := by have := mul_nonneg hε hT; linarith
  simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  field_simp [hd]; ring

/-- Strict positivity $F(0, \epsilon, T, m_0) > 0$ whenever $m_0 > 0$ and $\epsilon, T \ge 0$. -/
theorem consistencyGap_zero_pos {ε T m₀ : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) (hm₀ : 0 < m₀) :
    0 < consistencyGap 0 ε T m₀ := by
  rw [consistencyGap_zero hε hT]
  have : 0 < ε * T + 1 := by have := mul_nonneg hε hT; linarith
  positivity

/-- Zero-horizon evaluation $F(m, \epsilon, 0, m_0) = m_0 - m$ on $[-\epsilon, \epsilon]$. -/
theorem consistencyGap_time_zero {m ε m₀ : ℝ} (hm : m ∈ Icc (-ε) ε) :
    consistencyGap m ε 0 m₀ = m₀ - m := by
  rw [consistencyGap_eq_unpolarized_rat le_rfl hm]; norm_num

/-- Right-endpoint positivity $F(\epsilon, \epsilon, T, m_0) > 0$ for $0 < \epsilon < 1$,
$\epsilon \le m_0 \le 1$, and $T > 0$. -/
theorem consistencyGap_right_pos_of_le_m₀ {ε T m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεm : ε ≤ m₀) (hm₀1 : m₀ ≤ 1) (hT : 0 < T) :
    0 < consistencyGap ε ε T m₀ := by
  rcases eq_or_lt_of_le hm₀1 with rfl | hm₀_lt
  · rw [consistencyGap_self hε0 hT.le]; norm_num; linarith
  · have h0 : 0 ≤ consistencyGap ε ε 0 m₀ := by
      rw [consistencyGap_self hε0 le_rfl]; norm_num; linarith
    exact lt_of_le_of_lt h0 (strictMonoOn_consistencyGap_self_time hε0 hm₀_lt le_rfl hT.le hT)

/-- Joint continuity of $(m, T) \mapsto F(m, \epsilon, T, m_0)$ on $[-\epsilon, \epsilon] \times
[0, +\infty)$. -/
theorem continuousOn_consistencyGap_unpol_prod {ε m₀ : ℝ} :
    ContinuousOn (fun p : ℝ × ℝ ↦ consistencyGap p.1 ε p.2 m₀) (Icc (-ε) ε ×ˢ Ici 0) := by
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
      (2 * (ε * p.2 + 1) * p.2 * p.1 + m₀ * ((ε * p.2 + 1) ^ 2 + p.1 ^ 2 * p.2 ^ 2)) /
        ((ε * p.2 + 1) ^ 2 - p.1 ^ 2 * p.2 ^ 2) ^ 2 - p.1) ?_
    fun p hp ↦ consistencyGap_eq_unpolarized_rat hp.2 hp.1
  refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).sub continuousOn_fst
  rintro ⟨m, T⟩ ⟨hm, hT⟩
  dsimp only at hm hT ⊢
  have h1 : 0 < (ε + m) * T + 1 := by
    have := mul_nonneg (show 0 ≤ ε + m by linarith [hm.1]) hT; linarith
  have h2 : 0 < (ε - m) * T + 1 := by
    have := mul_nonneg (show 0 ≤ ε - m by linarith [hm.2]) hT; linarith
  rw [show (ε * T + 1) ^ 2 - m ^ 2 * T ^ 2 = ((ε + m) * T + 1) * ((ε - m) * T + 1) by ring]
  exact pow_ne_zero 2 (mul_pos h1 h2).ne'

/-- Continuity of $m \mapsto F(m, \epsilon, T, m_0)$ on the closed interval $[0, \epsilon]$ for
$\epsilon, T \ge 0$. -/
theorem continuousOn_consistencyGap_unpol_Icc {ε T m₀ : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) :
    ContinuousOn (fun m ↦ consistencyGap m ε T m₀) (Icc 0 ε) := by
  have hprod : ContinuousOn (fun m ↦ consistencyGap m ε T m₀) (Icc (-ε) ε) :=
    continuousOn_consistencyGap_unpol_prod.comp
      (continuousOn_id.prodMk (continuousOn_const (c := T))) fun m hm ↦ ⟨hm, hT⟩
  exact hprod.mono (Icc_subset_Icc_left (by linarith))

/-- Polynomial-quotient representation $F(\epsilon u, \epsilon, T, m_0) = U(u, \epsilon, \epsilon T,
m_0) / ((1 + \epsilon T)^2 - (\epsilon T)^2 u^2)^2$ for $u \in [0, 1]$, $\epsilon > 0$, and
$T \ge 0$. -/
theorem consistencyGap_mul_eq_unpolarizedPolyU {u ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hu : u ∈ Icc 0 1) :
    consistencyGap (ε * u) ε T m₀ =
      unpolarizedPolyU u ε (ε * T) m₀ / ((1 + ε * T) ^ 2 - (ε * T) ^ 2 * u ^ 2) ^ 2 := by
  have hm_icc : ε * u ∈ Icc (-ε) ε := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  rw [consistencyGap_eq_unpolarized_rat hT hm_icc, unpolarizedPolyU_apply]
  have hd_pos : 0 < (1 + ε * T) ^ 2 - (ε * T) ^ 2 * u ^ 2 := by
    have hr_nn : 0 ≤ ε * T := mul_nonneg hε.le hT
    rw [show (1 + ε * T) ^ 2 - (ε * T) ^ 2 * u ^ 2 =
      (1 + ε * T - ε * T * u) * (1 + ε * T + ε * T * u) by ring]
    exact mul_pos (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2])
  rw [show (ε * T + 1) ^ 2 - (ε * u) ^ 2 * T ^ 2 = (1 + ε * T) ^ 2 - (ε * T) ^ 2 * u ^ 2 by ring,
    div_sub' (pow_ne_zero 2 hd_pos.ne')]
  congr 1; ring

/-- Large-horizon limit $\lim_{T \to +\infty} F(m, \epsilon, T, m_0) = -m$ for fixed
$m \in (-\epsilon, \epsilon)$ and $\epsilon > 0$. -/
theorem tendsto_consistencyGap_unpolarized_atTop {m ε m₀ : ℝ} (hε : 0 < ε)
    (hm : m ∈ Ioo (-ε) ε) :
    Tendsto (fun T ↦ consistencyGap m ε T m₀) atTop (𝓝 (-m)) := by
  have hcongr : (fun T ↦ consistencyGap m ε T m₀) =ᶠ[atTop]
      fun T ↦ (1 / (ε * T + 1) ^ 2) * unpolarizedPhi (T / (1 + ε * T) * m) m₀ - m := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact consistencyGap_eq_unpolarized hε hT ⟨hm.1.le, hm.2.le⟩
  have hz_eq : (fun T : ℝ ↦ T / (1 + ε * T) * m) =ᶠ[atTop]
      fun T ↦ (m / ε) * (1 - 1 / (1 + ε * T)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hd : 1 + ε * T ≠ 0 := by positivity
    field_simp [hε.ne', hd]; ring
  have hden_top : Tendsto (fun T : ℝ ↦ 1 + ε * T) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hε)
  have hz_lim : Tendsto (fun T : ℝ ↦ T / (1 + ε * T) * m) atTop (𝓝 (m / ε)) := by
    have h1 : Tendsto (fun T : ℝ ↦ (m / ε) * (1 - 1 / (1 + ε * T))) atTop
        (𝓝 ((m / ε) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden_top))
    rw [sub_zero, mul_one] at h1
    exact h1.congr' hz_eq.symm
  have hz_abs : |m / ε| < 1 := by rw [abs_div, abs_of_pos hε, div_lt_one hε]; exact abs_lt.mpr hm
  have hz_ne : 1 - (m / ε) ^ 2 ≠ 0 := by
    nlinarith [sq_abs (m / ε), abs_nonneg (m / ε)]
  have hphi : Tendsto (fun T : ℝ ↦ unpolarizedPhi (T / (1 + ε * T) * m) m₀) atTop
      (𝓝 (unpolarizedPhi (m / ε) m₀)) :=
    (hasDerivAt_unpolarizedPhi hz_ne).continuousAt.tendsto.comp hz_lim
  have hpref : Tendsto (fun T : ℝ ↦ 1 / (ε * T + 1) ^ 2) atTop (𝓝 0) := by
    have hlin : Tendsto (fun T : ℝ ↦ ε * T + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (tendsto_id.const_mul_atTop hε)
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hlin)
  have htot := (hpref.mul hphi).sub (tendsto_const_nhds (x := m))
  rw [zero_mul, zero_sub] at htot
  exact htot.congr' hcongr.symm

/-- When $F(0, \epsilon, T, m_0) > 0$ and $F(\epsilon, \epsilon, T, m_0) > 0$, unpolarized coherent
equilibria in $(0, \epsilon]$ coincide with roots of `consistencyGap` in $(0, \epsilon)$ and in
$[0, \epsilon]$. -/
theorem isUnpolarizedCoherentEq_iff_Ioo_of_pos_endpoints {ε T m₀ m : ℝ}
    (h0 : 0 < consistencyGap 0 ε T m₀) (hε : 0 < consistencyGap ε ε T m₀) :
    (IsUnpolarizedCoherentEq ε T m₀ m ↔ m ∈ Ioo 0 ε ∧ consistencyGap m ε T m₀ = 0) ∧
      (IsUnpolarizedCoherentEq ε T m₀ m ↔ m ∈ Icc 0 ε ∧ consistencyGap m ε T m₀ = 0) := by
  simp only [isUnpolarizedCoherentEq_iff]
  refine ⟨⟨fun ⟨hm, hz⟩ ↦ ⟨⟨hm.1, lt_of_le_of_ne hm.2 (by rintro rfl; linarith)⟩, hz⟩,
    fun ⟨hm, hz⟩ ↦ ⟨⟨hm.1, hm.2.le⟩, hz⟩⟩,
    ⟨fun ⟨hm, hz⟩ ↦ ⟨⟨hm.1.le, hm.2⟩, hz⟩,
    fun ⟨hm, hz⟩ ↦ ⟨⟨lt_of_le_of_ne hm.1 (by rintro rfl; linarith), hm.2⟩, hz⟩⟩⟩

/-- Boundary characterization at $m = \epsilon$: for $m_0 < \epsilon < (1 + m_0) / 2$ and
$\epsilon, T > 0$, $m = \epsilon$ is an unpolarized coherent equilibrium if and only if
$T = T^*(\epsilon, m_0)$. -/
theorem isUnpolarizedCoherentEq_self_iff_tStar {ε T m₀ : ℝ} (hε0 : 0 < ε) (hε_lo : m₀ < ε)
    (hε_hi : ε < (1 + m₀) / 2) (hT : 0 < T) :
    IsUnpolarizedCoherentEq ε T m₀ ε ↔ T = tStar ε m₀ := by
  rw [isUnpolarizedCoherentEq_iff]
  exact ⟨fun ⟨_, hz⟩ ↦ ((consistencyGap_self_sign_iff hε0 hε_lo hε_hi hT).1).mp hz,
    fun h ↦ ⟨⟨hε0, le_rfl⟩, ((consistencyGap_self_sign_iff hε0 hε_lo hε_hi hT).1).mpr h⟩⟩

/-! ### Appendix polynomial claims and time-derivative transversality -/

private lemma unpolarizedPolyU_pos_of_r_le_half {u ε r m₀ : ℝ} (hε : 0 < ε) (hεm : ε ≤ m₀)
    (hm₀1 : m₀ ≤ 1) (hr0 : 0 < r) (hr : r ≤ 1 / 2) (hu : u ∈ Ioo 0 1) :
    0 < unpolarizedPolyU u ε r m₀ := by
  have hm₀0 : 0 < m₀ := lt_of_lt_of_le hε hεm
  have hmono : unpolarizedPolyU u m₀ r m₀ ≤ unpolarizedPolyU u ε r m₀ := by
    rw [unpolarizedPolyU_apply, unpolarizedPolyU_apply]
    have : 0 ≤ (m₀ - ε) * u * ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hεm) hu.1.le) (sq_nonneg _)
    linarith
  set N0 : ℝ := 2 * r * (1 + r) * u
  set N1 : ℝ := (1 + r - r * u) ^ 2 + 4 * r * (1 + r) * u - u * ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2
  have hlin : unpolarizedPolyU u m₀ r m₀ = (1 - m₀) * N0 + m₀ * N1 := by
    rw [unpolarizedPolyU_apply]; simp only [N0, N1]; ring
  have hN0 : 0 < N0 := by simp only [N0]; have := hu.1; positivity
  have hN1 : 0 < N1 := by
    have hfac : N1 = (1 + r + r * u) ^ 2 * (1 - u) *
        ((1 - 2 * r) + (1 - u) * r * (2 - r * u)) := by simp only [N1]; ring
    rw [hfac]
    have h1 : 0 < (1 + r + r * u) ^ 2 := by have := hu.1; positivity
    have h2 : 0 < 1 - u := sub_pos.mpr hu.2
    have h3 : 0 < (1 - 2 * r) + (1 - u) * r * (2 - r * u) := by
      have : 0 < 2 - r * u := by nlinarith [hu.1, hu.2]
      have : 0 < (1 - u) * r * (2 - r * u) := by positivity
      linarith
    positivity
  have hcomb : 0 < (1 - m₀) * N0 + m₀ * N1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hm₀1) hN0.le) (mul_pos hm₀0 hN1)
  linarith

/-- Any interior coherent root $m \in (0, \epsilon)$ when $0 < \epsilon \le m_0 \le 1$ and $T > 0$
satisfies $\epsilon T > 1 / 2$. -/
theorem appendix_claim_r_gt_half {m ε T m₀ : ℝ} (hε : 0 < ε) (hεm : ε ≤ m₀) (hm₀1 : m₀ ≤ 1)
    (hT : 0 < T) (hm : m ∈ Ioo 0 ε) (hgap : consistencyGap m ε T m₀ = 0) :
    1 / 2 < ε * T := by
  by_contra hle; push Not at hle
  set u : ℝ := m / ε
  have hu : u ∈ Ioo 0 1 := ⟨div_pos hm.1 hε, (div_lt_one hε).mpr hm.2⟩
  have hm_eq : m = ε * u := (mul_div_cancel₀ m hε.ne').symm
  have hr : 0 < ε * T := mul_pos hε hT
  have hd_ne : ((1 + ε * T) ^ 2 - (ε * T) ^ 2 * u ^ 2) ^ 2 ≠ 0 := by
    rw [show (1 + ε * T) ^ 2 - (ε * T) ^ 2 * u ^ 2 =
      (1 + ε * T - ε * T * u) * (1 + ε * T + ε * T * u) by ring]
    exact pow_ne_zero 2 (mul_ne_zero (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2]))
  rw [hm_eq, consistencyGap_mul_eq_unpolarizedPolyU hε hT.le ⟨hu.1.le, hu.2.le⟩,
    div_eq_zero_iff] at hgap
  linarith [hgap.resolve_right hd_ne, unpolarizedPolyU_pos_of_r_le_half hε hεm hm₀1 hr hle hu]

/-- Explicit closed-form expression for $\partial_T F(m, \epsilon, T, m_0)$ on $(-\epsilon,
\epsilon) \times (0, +\infty)$. -/
noncomputable def unpolTimeDeriv (m ε T m₀ : ℝ) : ℝ :=
  -2 * ε / (1 + ε * T) ^ 3 * unpolarizedPhi (T / (1 + ε * T) * m) m₀ +
    m / (1 + ε * T) ^ 4 * unpolarizedPhiDeriv (T / (1 + ε * T) * m) m₀

/-- Definitional equality for `unpolTimeDeriv`. -/
@[simp] theorem unpolTimeDeriv_apply (m ε T m₀ : ℝ) :
    unpolTimeDeriv m ε T m₀ =
      -2 * ε / (1 + ε * T) ^ 3 * unpolarizedPhi (T / (1 + ε * T) * m) m₀ +
        m / (1 + ε * T) ^ 4 * unpolarizedPhiDeriv (T / (1 + ε * T) * m) m₀ := by rfl

/-- Time differentiation of $T' \mapsto F(m, \epsilon, T', m_0)$ for $m \in (-\epsilon, \epsilon)$
and $\epsilon, T > 0$. -/
theorem hasDerivAt_consistencyGap_unpol_time {m ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm : m ∈ Ioo (-ε) ε) :
    HasDerivAt (fun T' ↦ consistencyGap m ε T' m₀) (unpolTimeDeriv m ε T m₀) T := by
  have hd1 : 0 < 1 + ε * T := by positivity
  have hz_abs : |T / (1 + ε * T) * m| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < T / (1 + ε * T))]
    calc T / (1 + ε * T) * |m| < T / (1 + ε * T) * ε :=
          mul_lt_mul_of_pos_left (abs_lt.mpr hm) (by positivity)
      _ = (ε * T) / (1 + ε * T) := by ring
      _ < 1 := (div_lt_one hd1).mpr (by linarith)
  have hz_ne : 1 - (T / (1 + ε * T) * m) ^ 2 ≠ 0 := by
    nlinarith [sq_abs (T / (1 + ε * T) * m), abs_nonneg (T / (1 + ε * T) * m)]
  have hlin1 : HasDerivAt (fun T' : ℝ ↦ ε * T' + 1) ε T := by
    simpa using ((hasDerivAt_id T).const_mul ε).add_const (1 : ℝ)
  have hlin2 : HasDerivAt (fun T' : ℝ ↦ 1 + ε * T') ε T := by
    simpa using ((hasDerivAt_id T).const_mul ε).const_add (1 : ℝ)
  have hsq : HasDerivAt (fun T' : ℝ ↦ (ε * T' + 1) ^ 2) (2 * (ε * T + 1) * ε) T := by
    convert hlin1.mul hlin1 using 1
    · ext t; simp [sq]
    · ring
  have hpref : HasDerivAt (fun T' : ℝ ↦ 1 / (ε * T' + 1) ^ 2) (-2 * ε / (1 + ε * T) ^ 3) T := by
    convert (hasDerivAt_const T (1 : ℝ)).div hsq (by positivity) using 1
    field_simp [hd1.ne', (show ε * T + 1 ≠ 0 by linarith)]; ring
  have harg : HasDerivAt (fun T' : ℝ ↦ T' / (1 + ε * T') * m) (m / (1 + ε * T) ^ 2) T := by
    have hq := ((hasDerivAt_id T).div hlin2 hd1.ne').mul_const m
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv ?_
    dsimp only [id_eq]; field_simp [hd1.ne']; ring
  have hphi := (hasDerivAt_unpolarizedPhi (m₀ := m₀) hz_ne).comp T harg
  have htot : HasDerivAt
      (fun T' ↦ (1 / (ε * T' + 1) ^ 2) * unpolarizedPhi (T' / (1 + ε * T') * m) m₀ - m)
      (unpolTimeDeriv m ε T m₀) T := by
    have hm_prod := (hpref.mul hphi).sub (hasDerivAt_const T m)
    refine (hm_prod.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by rfl)).congr_deriv ?_
    dsimp only [Function.comp_apply]; rw [unpolTimeDeriv]; field_simp [hd1.ne']; ring
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hT] with T' hT'
  exact consistencyGap_eq_unpolarized hε hT'.le ⟨hm.1.le, hm.2.le⟩

/-- At any interior tangency $(m, T) \in (0, \epsilon) \times (0, +\infty)$ where both
`consistencyGap` and its $m$-derivative vanish, the time derivative of `consistencyGap` equals
$\frac{\epsilon m}{1 + \epsilon T} \left(-2 + \frac{1}{\epsilon T}\right)$. -/
theorem hasDerivAt_consistencyGap_time_at_tangent {m ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm : m ∈ Ioo 0 ε) (hgap : consistencyGap m ε T m₀ = 0)
    (hdm : deriv (fun m' ↦ consistencyGap m' ε T m₀) m = 0) :
    HasDerivAt (fun T' ↦ consistencyGap m ε T' m₀)
      ((ε * m / (1 + ε * T)) * (-2 + 1 / (ε * T))) T := by
  have hm_ioo : m ∈ Ioo (-ε) ε := ⟨by linarith [hm.1], hm.2⟩
  have hd_t := hasDerivAt_consistencyGap_unpol_time (m₀ := m₀) hε hT hm_ioo
  have hd_m := (hasDerivAt_consistencyGap_unpolarized (m₀ := m₀) hε hT hm_ioo).deriv
  rw [hdm] at hd_m
  rw [consistencyGap_eq_unpolarized hε hT.le ⟨hm_ioo.1.le, hm_ioo.2.le⟩] at hgap
  have hd1 : 0 < 1 + ε * T := by positivity
  have hr : 0 < ε * T := mul_pos hε hT
  have hphi_val : unpolarizedPhi (T / (1 + ε * T) * m) m₀ = (1 + ε * T) ^ 2 * m := by
    have : (1 / (ε * T + 1) ^ 2) * unpolarizedPhi (T / (1 + ε * T) * m) m₀ = m := by linarith
    calc unpolarizedPhi (T / (1 + ε * T) * m) m₀
        = (ε * T + 1) ^ 2 * ((1 / (ε * T + 1) ^ 2) *
            unpolarizedPhi (T / (1 + ε * T) * m) m₀) := by
            field_simp [(show ε * T + 1 ≠ 0 by linarith)]
      _ = (1 + ε * T) ^ 2 * m := by rw [this]; ring
  have hphid_val : unpolarizedPhiDeriv (T / (1 + ε * T) * m) m₀ = (1 + ε * T) ^ 3 / T := by
    have : (T / (1 + ε * T) ^ 3) * unpolarizedPhiDeriv (T / (1 + ε * T) * m) m₀ = 1 := by linarith
    calc unpolarizedPhiDeriv (T / (1 + ε * T) * m) m₀
        = ((1 + ε * T) ^ 3 / T) * ((T / (1 + ε * T) ^ 3) *
            unpolarizedPhiDeriv (T / (1 + ε * T) * m) m₀) := by field_simp [hd1.ne', hT.ne']
      _ = (1 + ε * T) ^ 3 / T := by rw [this, mul_one]
  refine hd_t.congr_deriv ?_
  rw [unpolTimeDeriv, hphi_val, hphid_val]
  field_simp [hd1.ne', hT.ne', hr.ne']

/-- When $0 < \epsilon \le m_0 \le 1$, at any interior tangency $(m, T) \in (0, \epsilon) \times
(0, +\infty)$ of `consistencyGap`, the time derivative $\partial_T F(m, \epsilon, T, m_0)$ is
strictly negative. -/
theorem deriv_consistencyGap_time_neg_of_le_m₀ {m ε T m₀ : ℝ} (hε : 0 < ε) (hεm : ε ≤ m₀)
    (hm₀1 : m₀ ≤ 1) (hT : 0 < T) (hm : m ∈ Ioo 0 ε) (hgap : consistencyGap m ε T m₀ = 0)
    (hdm : deriv (fun m' ↦ consistencyGap m' ε T m₀) m = 0) :
    deriv (fun T' ↦ consistencyGap m ε T' m₀) T < 0 := by
  rw [(hasDerivAt_consistencyGap_time_at_tangent hε hT hm hgap hdm).deriv]
  have hr_gt := appendix_claim_r_gt_half hε hεm hm₀1 hT hm hgap
  have hfac1 : 0 < ε * m / (1 + ε * T) := by have := hm.1; positivity
  have hfac2 : -2 + 1 / (ε * T) < 0 := by
    have : 1 / (ε * T) < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  exact mul_neg_of_pos_of_neg hfac1 hfac2

private lemma polyUDeriv_neg_pos_Ioc {u ε r m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε : 0 < ε) (hr : 0 < r)
    (hu : u ∈ Ioc 0 1) (hU : unpolarizedPolyU u ε r (-m₀) = 0) :
    0 < unpolarizedPolyUDeriv u ε r (-m₀) := by
  have hid := unpolarizedPolyU_eq_mul_deriv_add u ε r (-m₀)
  rw [hU] at hid
  have hden : 0 < (1 + r) ^ 2 - u ^ 2 * r ^ 2 := by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    nlinarith [mul_le_mul_of_nonneg_right hu2 (sq_nonneg r)]
  have hcoef : -m₀ - 4 * ε * r ^ 2 * u ^ 3 < 0 := by
    have : 0 < 4 * ε * r ^ 2 * u ^ 3 := by have := hu.1; positivity
    linarith
  have hprod : (-m₀ - 4 * ε * r ^ 2 * u ^ 3) * ((1 + r) ^ 2 - u ^ 2 * r ^ 2) < 0 :=
    mul_neg_of_neg_of_pos hcoef hden
  have hmul : 0 < u * unpolarizedPolyUDeriv u ε r (-m₀) := by linarith
  exact pos_of_mul_pos_right hmul hu.1.le

/-- Positive slope $\partial_u U(u^*, \epsilon, r, -m_0) > 0$ at any root $u^* \in (0, 1)$ of
$U(u^*, \epsilon, r, -m_0) = 0$ for $m_0 \ge 0$ and $\epsilon, r > 0$. -/
theorem appendix_claim_polyUDeriv_neg_pos {u ε r m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε : 0 < ε) (hr : 0 < r)
    (hu : u ∈ Ioo 0 1) (hU : unpolarizedPolyU u ε r (-m₀) = 0) :
    0 < unpolarizedPolyUDeriv u ε r (-m₀) :=
  polyUDeriv_neg_pos_Ioc hm₀ hε hr ⟨hu.1, hu.2.le⟩ hU

/-! ### Complete classification of unpolarized incoherent equilibria on $[-\epsilon, 0)$ -/

/-- Unpolarized incoherent equilibria in $[-\epsilon, 0)$ correspond under
$(m, m_0) \mapsto (-m, -m_0)$ to unpolarized coherent equilibria in $(0, \epsilon]$. -/
theorem isUnpolarizedIncoherentEq_iff_neg (ε T m₀ m : ℝ) :
    IsUnpolarizedIncoherentEq ε T m₀ m ↔ IsUnpolarizedCoherentEq ε T (-m₀) (-m) := by
  simp only [isUnpolarizedIncoherentEq_iff, isUnpolarizedCoherentEq_iff, mem_Ico, mem_Ioc,
    consistencyGap_neg, neg_eq_zero]
  constructor
  · rintro ⟨⟨hm1, hm2⟩, hF⟩; exact ⟨⟨by linarith, by linarith⟩, hF⟩
  · rintro ⟨⟨hm1, hm2⟩, hF⟩; exact ⟨⟨by linarith, by linarith⟩, hF⟩

/-- Nonexistence of unpolarized incoherent equilibria in $[-\epsilon, 0)$ when $0 \le m_0 \le 1$,
$\epsilon \ge (1 - m_0) / 2$ ($\epsilon > 0$), and $T > 0$. -/
theorem prop_unpolarizedIncoherent_case_i {ε T m₀ : ℝ} (hm₀0 : 0 ≤ m₀) (_hm₀1 : m₀ ≤ 1)
    (hε0 : 0 < ε) (hhalf : (1 - m₀) / 2 ≤ ε) (hT : 0 < T) :
    ¬ ∃ m, IsUnpolarizedIncoherentEq ε T m₀ m := by
  rintro ⟨m, hm⟩
  obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp
    ((isUnpolarizedIncoherentEq_iff_neg ε T m₀ m).mp hm)
  set u : ℝ := (-m) / ε
  have hu : u ∈ Ioc 0 1 := ⟨div_pos hm_ioc.1 hε0, (div_le_one hε0).mpr hm_ioc.2⟩
  have hm_eq : -m = ε * u := (mul_div_cancel₀ (-m) hε0.ne').symm
  set r : ℝ := ε * T
  have hr : 0 < r := mul_pos hε0 hT
  have hD_pos : 0 < ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 := by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have : 0 < (1 + r) ^ 2 - r ^ 2 * u ^ 2 :=
      by nlinarith [mul_le_mul_of_nonneg_right hu2 (sq_nonneg r)]
    positivity
  rw [hm_eq, consistencyGap_mul_eq_unpolarizedPolyU hε0 hT.le ⟨hu.1.le, hu.2⟩,
    div_eq_zero_iff] at hzm
  have hU0 : unpolarizedPolyU u ε r (-m₀) = 0 := hzm.resolve_right hD_pos.ne'
  rw [unpolarizedPolyU_apply] at hU0
  have h1 : 2 * (1 + -m₀) * r * (1 + r) * u ≤ 4 * ε * r * (1 + r) * u := by
    have : 0 ≤ 2 * r * (1 + r) * u := by have := hu.1; positivity
    nlinarith
  have h2 : 4 * ε * r * (1 + r) * u < ε * u * (1 + 2 * r) ^ 2 := by
    have : 4 * r * (1 + r) < (1 + 2 * r) ^ 2 := by nlinarith
    have : 0 < ε * u := mul_pos hε0 hu.1
    nlinarith
  have h3 : ε * u * (1 + 2 * r) ^ 2 ≤ ε * u * ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 := by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have hD_ge : 1 + 2 * r ≤ (1 + r) ^ 2 - r ^ 2 * u ^ 2 :=
      by nlinarith [mul_le_mul_of_nonneg_right hu2 (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD_ge 2)
      (mul_pos hε0 hu.1).le
  have h4 : 0 ≤ m₀ * (1 + r - r * u) ^ 2 := mul_nonneg hm₀0 (sq_nonneg _)
  linarith

private lemma polyU_neg_pos_above_root {u₁ u₂ ε r m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε : 0 < ε)
    (hr : 0 < r) (hu₁ : u₁ ∈ Ioo 0 1) (hP₁ : unpolarizedPolyU u₁ ε r (-m₀) = 0)
    (hu₂ : u₂ ∈ Ioc u₁ 1) :
    0 < unpolarizedPolyU u₂ ε r (-m₀) := by
  by_contra hle; push Not at hle
  set P : ℝ → ℝ := fun u ↦ unpolarizedPolyU u ε r (-m₀)
  have hP_cont : Continuous P :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_unpolarizedPolyU u ε r (-m₀)).continuousAt
  have hP₁' : 0 < unpolarizedPolyUDeriv u₁ ε r (-m₀) :=
    appendix_claim_polyUDeriv_neg_pos hm₀ hε hr hu₁ hP₁
  have hsl₁ := (hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_unpolarizedPolyU u₁ ε r (-m₀))).mono_left
    (nhdsWithin_mono u₁ (fun u (hu : u ∈ Ioi u₁) ↦ (mem_Ioi.mp hu).ne'))
  obtain ⟨w, hw_sl, hw_gt, hw_lt⟩ := (hsl₁.eventually (Ioi_mem_nhds hP₁')).and
    (Ioo_mem_nhdsGT hu₂.1) |>.exists
  have hPw : 0 < P w := by
    have h := hw_sl
    rw [slope_def_field, hP₁, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hw_gt)] at h
    exact h
  obtain ⟨z₀, hz₀_icc, hPz₀⟩ := intermediate_value_Icc' hw_lt.le hP_cont.continuousOn
    ⟨hle, hPw.le⟩
  set Z : Set ℝ := Icc w u₂ ∩ P ⁻¹' {0}
  have hZ_closed : IsClosed Z :=
    isClosed_Icc.inter (isClosed_singleton.preimage hP_cont)
  have hZ_ne : Z.Nonempty := ⟨z₀, hz₀_icc, hPz₀⟩
  have hZ_bdd : BddBelow Z := ⟨w, fun t ht ↦ ht.1.1⟩
  set us : ℝ := sInf Z
  have hus : us ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
  have hw_lt_us : w < us := lt_of_le_of_ne hus.1.1 (fun h ↦ by
    have h0 : P us = 0 := hus.2; rw [← h] at h0; linarith)
  have hus_ioc : us ∈ Ioc 0 1 := ⟨lt_trans hu₁.1 (lt_trans hw_gt hw_lt_us),
    le_trans hus.1.2 hu₂.2⟩
  have hPus0 : unpolarizedPolyU us ε r (-m₀) = 0 := hus.2
  have hPus' : 0 < unpolarizedPolyUDeriv us ε r (-m₀) :=
    polyUDeriv_neg_pos_Ioc hm₀ hε hr hus_ioc hPus0
  have hsl_s := (hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_unpolarizedPolyU us ε r (-m₀))).mono_left
    (nhdsWithin_mono us (fun u (hu : u ∈ Iio us) ↦ (mem_Iio.mp hu).ne))
  obtain ⟨v, hv_sl, hv_gt_w, hv_lt_us⟩ := (hsl_s.eventually (Ioi_mem_nhds hPus')).and
    (Ioo_mem_nhdsLT hw_lt_us) |>.exists
  have hPv : P v < 0 := by
    have h := hv_sl
    rw [slope_def_field, hPus0, sub_zero, div_pos_iff] at h
    have : P v = unpolarizedPolyU v ε r (-m₀) := rfl
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  obtain ⟨z₁, hz₁_icc, hPz₁⟩ := intermediate_value_Icc' hv_gt_w.le hP_cont.continuousOn
    ⟨hPv.le, hPw.le⟩
  have hz₁_mem : z₁ ∈ Z :=
    ⟨⟨hz₁_icc.1, le_trans hz₁_icc.2 (le_trans hv_lt_us.le hus.1.2)⟩, hPz₁⟩
  linarith [csInf_le hZ_bdd hz₁_mem, hz₁_icc.2]

/-- Short-horizon unpolarized incoherent classification when $0 \le m_0 \le 1$,
$0 < \epsilon < (1 - m_0) / 2$, and $0 < T \le T^*(\epsilon, -m_0)$: no root of `consistencyGap`
lies in $(-\epsilon, 0)$, and $m = -\epsilon$ is an equilibrium if and only if
$T = T^*(\epsilon, -m_0)$. -/
theorem prop_unpolarizedIncoherent_case_ii_le_tStar {ε T m₀ : ℝ} (hm₀0 : 0 ≤ m₀)
    (_hm₀1 : m₀ ≤ 1) (hε0 : 0 < ε) (hε_hi : ε < (1 - m₀) / 2) (hT0 : 0 < T)
    (hT_le : T ≤ tStar ε (-m₀)) :
    (∀ m ∈ Ioo (-ε) 0, consistencyGap m ε T m₀ ≠ 0) ∧
      (IsUnpolarizedIncoherentEq ε T m₀ (-ε) ↔ T = tStar ε (-m₀)) := by
  have hε_lo' : -m₀ < ε := by linarith
  have hε_hi' : ε < (1 + -m₀) / 2 := by linarith
  have hsign := consistencyGap_self_sign_iff hε0 hε_lo' hε_hi' hT0
  have hbnd : IsUnpolarizedIncoherentEq ε T m₀ (-ε) ↔ T = tStar ε (-m₀) := by
    rw [isUnpolarizedIncoherentEq_iff_neg, neg_neg]
    exact isUnpolarizedCoherentEq_self_iff_tStar hε0 hε_lo' hε_hi' hT0
  refine ⟨fun m hm hzm ↦ ?_, hbnd⟩
  have hzm' : consistencyGap (-m) ε T (-m₀) = 0 := by rw [consistencyGap_neg, hzm, neg_zero]
  set u : ℝ := (-m) / ε
  have hu : u ∈ Ioo 0 1 := ⟨div_pos (by linarith [hm.2]) hε0,
    (div_lt_one hε0).mpr (by linarith [hm.1])⟩
  have hm_eq : -m = ε * u := (mul_div_cancel₀ (-m) hε0.ne').symm
  set r : ℝ := ε * T
  have hr : 0 < r := mul_pos hε0 hT0
  have hD_ne : ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 ≠ 0 := by
    have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
    have : 0 < (1 + r) ^ 2 - r ^ 2 * u ^ 2 :=
      by nlinarith [mul_lt_mul_of_pos_left hu2 (sq_pos_of_pos hr)]
    exact pow_ne_zero 2 this.ne'
  rw [hm_eq, consistencyGap_mul_eq_unpolarizedPolyU hε0 hT0.le ⟨hu.1.le, hu.2.le⟩,
    div_eq_zero_iff] at hzm'
  have hPu : unpolarizedPolyU u ε r (-m₀) = 0 := hzm'.resolve_right hD_ne
  have hP1_pos : 0 < unpolarizedPolyU 1 ε r (-m₀) :=
    polyU_neg_pos_above_root hm₀0 hε0 hr hu hPu ⟨hu.2, le_rfl⟩
  have hf1_pos : 0 < consistencyGap ε ε T (-m₀) := by
    have hg1 := consistencyGap_mul_eq_unpolarizedPolyU (m₀ := -m₀) hε0 hT0.le ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at hg1; rw [hg1]
    have : 0 < ((1 + r) ^ 2 - r ^ 2 * 1 ^ 2) ^ 2 := by
      rw [show (1 + r) ^ 2 - r ^ 2 * 1 ^ 2 = 1 + 2 * r by ring]; positivity
    exact div_pos hP1_pos this
  linarith [hsign.2.2.mp hf1_pos]

/-- Long-horizon unpolarized incoherent classification when $0 < m_0 \le 1$,
$0 < \epsilon < (1 - m_0) / 2$, and $T > T^*(\epsilon, -m_0)$: there exists a unique unpolarized
incoherent equilibrium in $[-\epsilon, 0)$, and it lies strictly inside $(-\epsilon, 0)$. For
$m_0 = 0$, the long-horizon regime mirrors the zero-bias coherent classification via
`isUnpolarizedIncoherentEq_iff_neg`. -/
theorem prop_unpolarizedIncoherent_case_ii_gt_tStar {ε T m₀ : ℝ} (hm₀0 : 0 < m₀)
    (_hm₀1 : m₀ ≤ 1) (hε0 : 0 < ε) (hε_hi : ε < (1 - m₀) / 2) (hT_gt : tStar ε (-m₀) < T) :
    (∃! m, IsUnpolarizedIncoherentEq ε T m₀ m) ∧
      ∀ m, IsUnpolarizedIncoherentEq ε T m₀ m → m ∈ Ioo (-ε) 0 := by
  have hε_lo' : -m₀ < ε := by linarith
  have hε_hi' : ε < (1 + -m₀) / 2 := by linarith
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε0 hε_lo' hε_hi'
  have hT0 : 0 < T := lt_trans hTs_pos hT_gt
  set r : ℝ := ε * T
  have hr : 0 < r := mul_pos hε0 hT0
  have hf1_pos : 0 < consistencyGap ε ε T (-m₀) :=
    ((consistencyGap_self_sign_iff hε0 hε_lo' hε_hi' hT0).2.2).mpr hT_gt
  have hP1_pos : 0 < unpolarizedPolyU 1 ε r (-m₀) := by
    have hg1 := consistencyGap_mul_eq_unpolarizedPolyU (m₀ := -m₀) hε0 hT0.le ⟨zero_le_one, le_rfl⟩
    rw [mul_one] at hg1; rw [hg1] at hf1_pos
    have hD1 : 0 < ((1 + r) ^ 2 - r ^ 2 * 1 ^ 2) ^ 2 := by
      rw [show (1 + r) ^ 2 - r ^ 2 * 1 ^ 2 = 1 + 2 * r by ring]; positivity
    have hmul := mul_pos hf1_pos hD1
    rwa [div_mul_cancel₀ _ hD1.ne'] at hmul
  have hP0_neg : unpolarizedPolyU 0 ε r (-m₀) < 0 := by
    rw [unpolarizedPolyU_apply]
    simp only [mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    have : 0 < m₀ * (1 + r) ^ 2 := by positivity
    linarith
  have hP_cont : ContinuousOn (fun u ↦ unpolarizedPolyU u ε r (-m₀)) (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_unpolarizedPolyU u ε r (-m₀)).continuousAt).continuousOn
  obtain ⟨us, hus_icc, hPus⟩ := intermediate_value_Icc zero_le_one hP_cont ⟨hP0_neg.le, hP1_pos.le⟩
  dsimp only at hPus
  have hus_ioo : us ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hus_icc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hus_icc.2 (by rintro rfl; linarith)⟩
  set ms : ℝ := -(ε * us)
  have hms_ioo : ms ∈ Ioo (-ε) 0 := ⟨by simp only [ms]; nlinarith [hus_ioo.2],
    by simp only [ms]; nlinarith [hus_ioo.1]⟩
  have hms_eq : IsUnpolarizedIncoherentEq ε T m₀ ms := by
    rw [isUnpolarizedIncoherentEq_iff_neg, show -ms = ε * us by simp only [ms]; ring,
      isUnpolarizedCoherentEq_iff]
    refine ⟨⟨mul_pos hε0 hus_ioo.1, by nlinarith [hus_ioo.2]⟩, ?_⟩
    rw [consistencyGap_mul_eq_unpolarizedPolyU hε0 hT0.le ⟨hus_ioo.1.le, hus_ioo.2.le⟩, hPus,
      zero_div]
  have huniq : ∀ m, IsUnpolarizedIncoherentEq ε T m₀ m → m = ms := by
    intro m hm
    obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp
      ((isUnpolarizedIncoherentEq_iff_neg ε T m₀ m).mp hm)
    have hm_lt : -m < ε := lt_of_le_of_ne hm_ioc.2 (by rintro heq; rw [heq] at hzm; linarith)
    set u : ℝ := (-m) / ε
    have hu_ioo : u ∈ Ioo 0 1 := ⟨div_pos hm_ioc.1 hε0, (div_lt_one hε0).mpr hm_lt⟩
    have hm_eq : -m = ε * u := (mul_div_cancel₀ (-m) hε0.ne').symm
    have hD_ne : ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 ≠ 0 := by
      have hu2 : u ^ 2 < 1 := by nlinarith [hu_ioo.1, hu_ioo.2]
      have : 0 < (1 + r) ^ 2 - r ^ 2 * u ^ 2 :=
        by nlinarith [mul_lt_mul_of_pos_left hu2 (sq_pos_of_pos hr)]
      exact pow_ne_zero 2 this.ne'
    rw [hm_eq, consistencyGap_mul_eq_unpolarizedPolyU hε0 hT0.le ⟨hu_ioo.1.le, hu_ioo.2.le⟩,
      div_eq_zero_iff] at hzm
    have hPu : unpolarizedPolyU u ε r (-m₀) = 0 := hzm.resolve_right hD_ne
    have hu_eq : u = us := by
      rcases lt_trichotomy u us with hlt | heq | hgt
      · linarith [polyU_neg_pos_above_root hm₀0.le hε0 hr hu_ioo hPu ⟨hlt, hus_ioo.2.le⟩]
      · exact heq
      · linarith [polyU_neg_pos_above_root hm₀0.le hε0 hr hus_ioo hPus ⟨hgt, hu_ioo.2.le⟩]
    have : -m = ε * us := by rw [hm_eq, hu_eq]
    simp only [ms]; linarith
  exact ⟨⟨ms, hms_eq, huniq⟩, fun m hm ↦ huniq m hm ▸ hms_ioo⟩

/-! ### Tangency-free unpolarized coherent regimes: large heterogeneity and short horizons -/

private lemma existsUnique_unpolCoherent_of_right_neg {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm₀ : 0 < m₀) (hfε : consistencyGap ε ε T m₀ < 0) :
    (∃! m, IsUnpolarizedCoherentEq ε T m₀ m) ∧
      ∀ m, IsUnpolarizedCoherentEq ε T m₀ m → m ∈ Ioo 0 ε := by
  have hf0 := consistencyGap_zero_pos hε.le hT.le hm₀
  have hcont := continuousOn_consistencyGap_unpol_Icc (m₀ := m₀) hε.le hT.le
  obtain ⟨ms, hms, hzs⟩ := intermediate_value_Icc' hε.le hcont ⟨hfε.le, hf0.le⟩
  have hms_ioo : ms ∈ Ioo 0 ε := ⟨lt_of_le_of_ne hms.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hms.2 (by rintro rfl; linarith)⟩
  have heq : IsUnpolarizedCoherentEq ε T m₀ ms :=
    isUnpolarizedCoherentEq_iff.mpr ⟨⟨hms_ioo.1, hms_ioo.2.le⟩, hzs⟩
  have hconv := (strictConvexOn_consistencyGap_Icc hε hT hm₀.le).neg
  have huniq : ∀ m, IsUnpolarizedCoherentEq ε T m₀ m → m = ms := by
    intro m hm
    obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp hm
    have hm_lt : m < ε := lt_of_le_of_ne hm_ioc.2 (by rintro rfl; linarith)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := strictConcave_neg_right_of_nonneg_nonpos hconv ⟨hm_ioc.1.le, hm_lt.le⟩
        ⟨hε.le, le_rfl⟩ hlt hms_ioo.2 (by simp only [Pi.neg_apply]; linarith)
        (by simp only [Pi.neg_apply]; linarith)
      simp only [Pi.neg_apply] at h; linarith
    · have h := strictConcave_neg_right_of_nonneg_nonpos hconv ⟨hms_ioo.1.le, hms_ioo.2.le⟩
        ⟨hε.le, le_rfl⟩ hgt hm_lt (by simp only [Pi.neg_apply]; linarith)
        (by simp only [Pi.neg_apply]; linarith)
      simp only [Pi.neg_apply] at h; linarith
  exact ⟨⟨ms, heq, huniq⟩, fun m hm ↦ huniq m hm ▸ hms_ioo⟩

/-- Canonical selector $M(T, \epsilon, m_0)$ choosing an unpolarized coherent equilibrium in
$(0, \epsilon]$ when one exists, and $0$ otherwise. -/
noncomputable def unpolarizedCoherentSol (T ε m₀ : ℝ) : ℝ :=
  @dite _ (∃ m, IsUnpolarizedCoherentEq ε T m₀ m) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Classification and large-time vanishing of the unique unpolarized coherent equilibrium when
$0 < m_0 < 1$ and $\epsilon \ge (1 + m_0) / 2$. -/
theorem prop_unpolarizedCoherent_case_ii {ε m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hhalf : (1 + m₀) / 2 ≤ ε) :
    (∀ T > 0, (∃! m, IsUnpolarizedCoherentEq ε T m₀ m) ∧
      IsUnpolarizedCoherentEq ε T m₀ (unpolarizedCoherentSol T ε m₀) ∧
      unpolarizedCoherentSol T ε m₀ ∈ Ioo 0 ε) ∧
      Tendsto (fun T ↦ unpolarizedCoherentSol T ε m₀) atTop (𝓝 0) := by
  have hε0 : 0 < ε := by linarith
  have hfε_neg : ∀ T > 0, consistencyGap ε ε T m₀ < 0 := by
    intro T hT
    rw [consistencyGap_self hε0 hT.le]
    have : 0 < (1 - m₀) / (2 * (2 * ε * T + 1) ^ 2) := by
      have : 0 < 1 - m₀ := sub_pos.mpr hm₀1
      positivity
    linarith
  have hall : ∀ T > 0, (∃! m, IsUnpolarizedCoherentEq ε T m₀ m) ∧
      IsUnpolarizedCoherentEq ε T m₀ (unpolarizedCoherentSol T ε m₀) ∧
      unpolarizedCoherentSol T ε m₀ ∈ Ioo 0 ε := by
    intro T hT
    obtain ⟨huniq, hioo⟩ := existsUnique_unpolCoherent_of_right_neg hε0 hT hm₀0 (hfε_neg T hT)
    have hex : ∃ m, IsUnpolarizedCoherentEq ε T m₀ m := huniq.exists
    have hsol : IsUnpolarizedCoherentEq ε T m₀ (unpolarizedCoherentSol T ε m₀) := by
      simp only [unpolarizedCoherentSol, dite_eq_left_of_eq_true (eq_true hex)]
      exact Classical.choose_spec hex
    exact ⟨huniq, hsol, hioo _ hsol⟩
  refine ⟨hall, Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_⟩
  set m' : ℝ := min (ε / 2) (δ / 2)
  have hm'_pos : 0 < m' := lt_min (by positivity) (by positivity)
  have hm'_lt : m' < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlim := tendsto_consistencyGap_unpolarized_atTop (m := m') (m₀ := m₀) hε0
    ⟨by linarith, hm'_lt⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (by linarith : -m' < 0)))
  refine ⟨max T₀ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hT)
  have hfm' : consistencyGap m' ε T m₀ < 0 := hT₀ T (le_trans (le_max_left _ _) hT)
  obtain ⟨_, hsol_eq, hsol_ioo⟩ := hall T hT_pos
  have hzs : consistencyGap (unpolarizedCoherentSol T ε m₀) ε T m₀ = 0 :=
    (isUnpolarizedCoherentEq_iff.mp hsol_eq).2
  have hlt_m' : unpolarizedCoherentSol T ε m₀ < m' := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq] at hzs; linarith
    · have hconv := (strictConvexOn_consistencyGap_Icc hε0 hT_pos hm₀0.le).2
        ⟨hm'_pos.le, hm'_lt.le⟩ ⟨hε0.le, le_rfl⟩ hm'_lt.ne
        (div_pos (sub_pos.mpr hsol_ioo.2) (sub_pos.mpr hm'_lt))
        (div_pos (sub_pos.mpr hgt) (sub_pos.mpr hm'_lt))
        (by field_simp [(sub_pos.mpr hm'_lt).ne']; ring)
      have hcomb : ((ε - unpolarizedCoherentSol T ε m₀) / (ε - m')) • m' +
          ((unpolarizedCoherentSol T ε m₀ - m') / (ε - m')) • ε =
          unpolarizedCoherentSol T ε m₀ := by
        simp only [smul_eq_mul]; field_simp [(sub_pos.mpr hm'_lt).ne']; ring
      rw [hcomb] at hconv; simp only [smul_eq_mul] at hconv
      have h1 : (ε - unpolarizedCoherentSol T ε m₀) / (ε - m') * consistencyGap m' ε T m₀ < 0 :=
        mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr hsol_ioo.2) (sub_pos.mpr hm'_lt)) hfm'
      have h2 : (unpolarizedCoherentSol T ε m₀ - m') / (ε - m') * consistencyGap ε ε T m₀ < 0 :=
        mul_neg_of_pos_of_neg (div_pos (sub_pos.mpr hgt) (sub_pos.mpr hm'_lt)) (hfε_neg T hT_pos)
      linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hsol_ioo.1]
  exact lt_of_lt_of_le hlt_m' (lt_of_le_of_lt (min_le_right _ _) (by linarith)).le

/-- Zero-bias ($m_0 = 0$) counterpart when $\epsilon \ge 1 / 2$: for every $T > 0$, $m = 0$ is the
unique root of `consistencyGap` in $[0, \epsilon]$, and no equilibrium lies in $(0, \epsilon]$. -/
theorem prop_unpolarizedCoherent_case_ii_zero_m₀ {ε : ℝ} (hhalf : 1 / 2 ≤ ε) :
    ∀ T > 0, (∀ m ∈ Icc 0 ε, consistencyGap m ε T 0 = 0 ↔ m = 0) ∧
      ¬ ∃ m, IsUnpolarizedCoherentEq ε T 0 m := by
  have hε0 : 0 < ε := by linarith
  intro T hT
  have hneg : ∀ m ∈ Ioc 0 ε, consistencyGap m ε T 0 < 0 := by
    intro m hm
    rw [consistencyGap_eq_unpolarized_rat hT.le ⟨by linarith [hm.1], hm.2⟩]
    set D : ℝ := (ε * T + 1) ^ 2 - m ^ 2 * T ^ 2
    have hD_ge : 2 * ε * T + 1 ≤ D := by
      have hm2 : m ^ 2 ≤ ε ^ 2 := by nlinarith [hm.1, hm.2]
      simp only [D]; nlinarith [mul_le_mul_of_nonneg_right hm2 (sq_nonneg T)]
    have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
    rw [div_sub' (pow_ne_zero 2 hD_pos.ne')]
    refine div_neg_of_neg_of_pos ?_ (pow_pos hD_pos 2)
    have h2T : 2 * (ε * T + 1) * T < (2 * ε * T + 1) ^ 2 := by nlinarith [hhalf, hT]
    have hsq : (2 * ε * T + 1) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hD_ge 2
    nlinarith [hm.1]
  refine ⟨fun m hm ↦ ⟨fun hz ↦ ?_, by rintro rfl; rw [consistencyGap_zero hε0.le hT.le]; simp⟩,
    fun ⟨m, hm⟩ ↦ (hneg m (isUnpolarizedCoherentEq_iff.mp hm).1).ne
      (isUnpolarizedCoherentEq_iff.mp hm).2⟩
  by_contra hne
  exact (hneg m ⟨lt_of_le_of_ne hm.1 (Ne.symm hne), hm.2⟩).ne hz

/-- Strict short-horizon regime $0 < T < T^*(\epsilon, m_0)$ for $0 < m_0 < 1$ and
$m_0 < \epsilon < (1 + m_0) / 2$: there exists a unique unpolarized coherent equilibrium, and it
lies strictly inside $(0, \epsilon)$. -/
theorem prop_unpolarizedCoherent_case_iii_lt_tStar {ε T m₀ : ℝ} (hm₀0 : 0 < m₀)
    (hε_lo : m₀ < ε) (hε_hi : ε < (1 + m₀) / 2) (hT0 : 0 < T) (hT_lt : T < tStar ε m₀) :
    (∃! m, IsUnpolarizedCoherentEq ε T m₀ m) ∧
      ∀ m, IsUnpolarizedCoherentEq ε T m₀ m → m ∈ Ioo 0 ε :=
  existsUnique_unpolCoherent_of_right_neg (lt_trans hm₀0 hε_lo) hT0 hm₀0
    (((consistencyGap_self_sign_iff (lt_trans hm₀0 hε_lo) hε_lo hε_hi hT0).2.1).mpr hT_lt)

private lemma boundaryAuxV_anti {m₀ ε₁ ε₂ : ℝ} (hm₀ : 0 < m₀) (hε₁ : 0 < ε₁) (hlt : ε₁ < ε₂) :
    unpolarizedAuxV (m₀ / (4 * ε₂)) ε₂ m₀ < unpolarizedAuxV (m₀ / (4 * ε₁)) ε₁ m₀ := by
  have hε₂ : 0 < ε₂ := lt_trans hε₁ hlt
  rw [unpolarizedAuxV_boundary_eq hm₀ hε₁, unpolarizedAuxV_boundary_eq hm₀ hε₂]
  have h1 : m₀ * (1 + m₀) / (2 * ε₂) < m₀ * (1 + m₀) / (2 * ε₁) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have h2 : Real.sqrt (m₀ / ε₂) < Real.sqrt (m₀ / ε₁) :=
    Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left hm₀ hε₁ hlt)
  have hsq (x : ℝ) (hx : 0 < x) : x * Real.sqrt (m₀ / x) = Real.sqrt (m₀ * x) := by
    have hx_eq : x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx.le).symm
    calc x * Real.sqrt (m₀ / x)
        = Real.sqrt (x ^ 2) * Real.sqrt (m₀ / x) := by rw [← hx_eq]
      _ = Real.sqrt (x ^ 2 * (m₀ / x)) := (Real.sqrt_mul (sq_nonneg x) _).symm
      _ = Real.sqrt (m₀ * x) := by rw [show x ^ 2 * (m₀ / x) = m₀ * x by field_simp [hx.ne']]
  have h3 : ε₁ * Real.sqrt (m₀ / ε₁) < ε₂ * Real.sqrt (m₀ / ε₂) := by
    rw [hsq ε₁ hε₁, hsq ε₂ hε₂]
    exact Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hlt hm₀)
  nlinarith

private lemma tStar_sq_cmp_epsStar2 {m₀ ε : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hε_lo : m₀ < ε) (hε_hi : ε < (1 + m₀) / 2) :
    (ε ≤ epsStar2 m₀ → 4 * ε * (ε * tStar ε m₀) ^ 2 ≤ m₀) ∧
      (epsStar2 m₀ < ε → m₀ < 4 * ε * (ε * tStar ε m₀) ^ 2) := by
  have hε : 0 < ε := lt_trans hm₀0 hε_lo
  set rb : ℝ := Real.sqrt (m₀ / (4 * ε))
  have hrb : 0 < rb := Real.sqrt_pos.mpr (by positivity)
  have hrb2 : rb ^ 2 = m₀ / (4 * ε) := Real.sq_sqrt (by positivity)
  set Tb : ℝ := rb / ε
  have hTb : 0 < Tb := div_pos hrb hε
  have hmul : ε * Tb = rb := mul_div_cancel₀ rb hε.ne'
  have hval : (1 + 2 * rb) ^ 2 * consistencyGap ε ε Tb m₀ =
      unpolarizedAuxV (m₀ / (4 * ε)) ε m₀ := by
    have hg := consistencyGap_mul_eq_unpolarizedPolyU (m₀ := m₀) hε hTb.le ⟨zero_le_one, le_rfl⟩
    rw [mul_one, hmul, show (1 + rb) ^ 2 - rb ^ 2 * 1 ^ 2 = 1 + 2 * rb by ring] at hg
    have hu1 : (m₀ / (4 * ε * (m₀ / (4 * ε)))) ^ (1 / 3 : ℝ) = 1 := by
      rw [show m₀ / (4 * ε * (m₀ / (4 * ε))) = 1 by field_simp [hm₀0.ne', hε.ne'], Real.one_rpow]
    have hV := unpolarizedPolyUDeriv_eq_unpolarizedAuxV (s := m₀ / (4 * ε)) hm₀0.le hε
      (by positivity)
    rw [hu1] at hV
    have hid := unpolarizedPolyU_eq_mul_deriv_add 1 ε rb m₀
    rw [hrb2, show m₀ - 4 * ε * (m₀ / (4 * ε)) * 1 ^ 3 = 0 by field_simp; ring] at hid
    rw [hg, mul_div_cancel₀ _ (pow_ne_zero 2 (by positivity)), hid, ← hV]; ring
  have hsign := consistencyGap_self_sign_iff hε hε_lo hε_hi hTb
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε hε_lo hε_hi
  refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · have hV0 : 0 ≤ unpolarizedAuxV (m₀ / (4 * ε)) ε m₀ := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact (epsStar2_spec hm₀0 hm₀1).symm.le
      · linarith [boundaryAuxV_anti hm₀0 hε hlt, epsStar2_spec hm₀0 hm₀1]
    have hf_nn : 0 ≤ consistencyGap ε ε Tb m₀ :=
      nonneg_of_mul_nonneg_right (hval ▸ hV0) (by positivity)
    have hTs_le : tStar ε m₀ ≤ Tb := by
      by_contra hlt; push Not at hlt; linarith [hsign.2.1.mpr hlt]
    have hr_le : ε * tStar ε m₀ ≤ rb := by
      simpa [hmul] using mul_le_mul_of_nonneg_left hTs_le hε.le
    have hsq : (ε * tStar ε m₀) ^ 2 ≤ m₀ / (4 * ε) :=
      hrb2 ▸ pow_le_pow_left₀ (by positivity) hr_le 2
    exact (le_div_iff₀' (by positivity)).mp hsq
  · have hV_neg : unpolarizedAuxV (m₀ / (4 * ε)) ε m₀ < 0 := by
      linarith [boundaryAuxV_anti hm₀0 (lt_trans hm₀0 (epsStar2_mem_Ioo hm₀0 hm₀1).1) hgt,
        epsStar2_spec hm₀0 hm₀1]
    have hf_neg : consistencyGap ε ε Tb m₀ < 0 := by
      by_contra hge; push Not at hge
      have : 0 ≤ (1 + 2 * rb) ^ 2 * consistencyGap ε ε Tb m₀ := mul_nonneg (by positivity) hge
      linarith
    have hTb_lt : Tb < tStar ε m₀ := hsign.2.1.mp hf_neg
    have hr_lt : rb < ε * tStar ε m₀ := by
      simpa [hmul] using mul_lt_mul_of_pos_left hTb_lt hε
    have hsq : m₀ / (4 * ε) < (ε * tStar ε m₀) ^ 2 :=
      hrb2 ▸ pow_lt_pow_left₀ hr_lt hrb.le (by norm_num)
    exact (div_lt_iff₀' (by positivity)).mp hsq

/-- Short-horizon regime $0 < T \le T^*(\epsilon, m_0)$ for $0 < m_0 < 1$ and
$m_0 < \epsilon \le \epsilon_*^{(2)}(m_0)$: there exists a unique unpolarized coherent equilibrium,
which equals $\epsilon$ if and only if $T = T^*(\epsilon, m_0)$. -/
theorem prop_unpolarizedCoherent_case_iii_le_tStar_le_epsStar2 {ε T m₀ : ℝ} (hm₀0 : 0 < m₀)
    (hm₀1 : m₀ < 1) (hε_lo : m₀ < ε) (hε_hi : ε ≤ epsStar2 m₀) (hT0 : 0 < T)
    (hT_le : T ≤ tStar ε m₀) :
    (∃! m, IsUnpolarizedCoherentEq ε T m₀ m) ∧
      (IsUnpolarizedCoherentEq ε T m₀ ε ↔ T = tStar ε m₀) := by
  have hε0 : 0 < ε := lt_trans hm₀0 hε_lo
  have hε_mid : ε < (1 + m₀) / 2 := lt_of_le_of_lt hε_hi (epsStar2_mem_Ioo hm₀0 hm₀1).2
  refine ⟨?_, isUnpolarizedCoherentEq_self_iff_tStar hε0 hε_lo hε_mid hT0⟩
  rcases lt_or_eq_of_le hT_le with hlt | rfl
  · exact (prop_unpolarizedCoherent_case_iii_lt_tStar hm₀0 hε_lo hε_mid hT0 hlt).1
  · have hself : IsUnpolarizedCoherentEq ε (tStar ε m₀) m₀ ε :=
      (isUnpolarizedCoherentEq_self_iff_tStar hε0 hε_lo hε_mid hT0).mpr rfl
    refine ⟨ε, hself, fun m hm ↦ ?_⟩
    obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp hm
    by_contra hne
    have hm_lt : m < ε := lt_of_le_of_ne hm_ioc.2 hne
    set r : ℝ := ε * tStar ε m₀
    have hr : 0 < r := mul_pos hε0 hT0
    have hU1 : unpolarizedPolyU 1 ε r m₀ = 0 := by
      have hg := consistencyGap_mul_eq_unpolarizedPolyU (m₀ := m₀) hε0 hT0.le ⟨zero_le_one, le_rfl⟩
      rw [mul_one, (isUnpolarizedCoherentEq_iff.mp hself).2, eq_comm, div_eq_zero_iff] at hg
      have : ((1 + r) ^ 2 - r ^ 2 * 1 ^ 2) ^ 2 ≠ 0 := by
        rw [show (1 + r) ^ 2 - r ^ 2 * 1 ^ 2 = 1 + 2 * r by ring]; positivity
      exact hg.resolve_right this
    have hUd1_le : unpolarizedPolyUDeriv 1 ε r m₀ ≤ 0 := by
      have hid := unpolarizedPolyU_eq_mul_deriv_add 1 ε r m₀
      rw [hU1, one_mul, show (1 + r) ^ 2 - 1 ^ 2 * r ^ 2 = 1 + 2 * r by ring] at hid
      have hcmp := (tStar_sq_cmp_epsStar2 hm₀0 hm₀1 hε_lo hε_mid).1 hε_hi
      nlinarith
    set q : ℝ → ℝ := fun u ↦ unpolarizedPolyU u ε r m₀ / ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2
    set g : ℝ → ℝ := fun x ↦ q (x / ε)
    have hg_eq : ∀ x ∈ Icc 0 ε, g x = consistencyGap x ε (tStar ε m₀) m₀ := by
      intro x hx
      have hu : x / ε ∈ Icc 0 1 := ⟨div_nonneg hx.1 hε0.le, (div_le_one hε0).mpr hx.2⟩
      have hx_eq : ε * (x / ε) = x := mul_div_cancel₀ x hε0.ne'
      have hg := consistencyGap_mul_eq_unpolarizedPolyU (m₀ := m₀) hε0 hT0.le hu
      rw [hx_eq] at hg; exact hg.symm
    have hg_conv : StrictConvexOn ℝ (Icc 0 ε) g :=
      (strictConvexOn_consistencyGap_Icc hε0 hT0 hm₀0.le).congr
        (fun x hx ↦ (hg_eq x hx).symm)
    have hD1_pos : 0 < ((1 + r) ^ 2 - r ^ 2 * 1 ^ 2) ^ 2 := by
      rw [show (1 + r) ^ 2 - r ^ 2 * 1 ^ 2 = 1 + 2 * r by ring]; positivity
    have hdD : DifferentiableAt ℝ (fun u : ℝ ↦ ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2) 1 := by fun_prop
    have hdq : HasDerivAt q (unpolarizedPolyUDeriv 1 ε r m₀ / ((1 + r) ^ 2 - r ^ 2 * 1 ^ 2) ^ 2)
        1 := by
      refine ((hasDerivAt_unpolarizedPolyU 1 ε r m₀).div hdD.hasDerivAt hD1_pos.ne').congr_deriv ?_
      rw [hU1, zero_mul, sub_zero]
      field_simp [hD1_pos.ne']
    have hdu : HasDerivAt (fun x : ℝ ↦ x / ε) (1 / ε) ε := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id ε).mul_const ε⁻¹
    have hdg : HasDerivAt g
        ((unpolarizedPolyUDeriv 1 ε r m₀ / ((1 + r) ^ 2 - r ^ 2 * 1 ^ 2) ^ 2) * (1 / ε)) ε := by
      have hd1 : HasDerivAt q
          (unpolarizedPolyUDeriv 1 ε r m₀ / ((1 + r) ^ 2 - r ^ 2 * 1 ^ 2) ^ 2)
          ((fun x : ℝ ↦ x / ε) ε) := by
        dsimp only; rwa [div_self hε0.ne']
      exact HasDerivAt.comp (h := fun x : ℝ ↦ x / ε) ε hd1 hdu
    have hsl := hg_conv.slope_lt_of_hasDerivAt ⟨hm_ioc.1.le, hm_lt.le⟩ ⟨hε0.le, le_rfl⟩ hm_lt hdg
    rw [slope_def_field, hg_eq m ⟨hm_ioc.1.le, hm_lt.le⟩, hg_eq ε ⟨hε0.le, le_rfl⟩,
      hzm, (isUnpolarizedCoherentEq_iff.mp hself).2, sub_zero, zero_div] at hsl
    have hg'_le : (unpolarizedPolyUDeriv 1 ε r m₀ / ((1 + r) ^ 2 - r ^ 2 * 1 ^ 2) ^ 2) *
        (1 / ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hUd1_le hD1_pos.le)
        (by positivity)
    linarith

/-- Critical boundary $T = T^*(\epsilon, m_0)$ when $0 < m_0 < 1$ and
$\epsilon_*^{(2)}(m_0) < \epsilon < (1 + m_0) / 2$: a unique interior equilibrium $m_1 \in (0,
\epsilon)$ coexists with the boundary equilibrium $m_2 = \epsilon$. -/
theorem prop_unpolarizedCoherent_case_iii_eq_tStar_gt_epsStar2 {ε m₀ : ℝ} (hm₀0 : 0 < m₀)
    (hm₀1 : m₀ < 1) (hε_lo : epsStar2 m₀ < ε) (hε_hi : ε < (1 + m₀) / 2) :
    ∃ m₁ ∈ Ioo 0 ε,
      (∀ m ∈ Ioo 0 ε, consistencyGap m ε (tStar ε m₀) m₀ = 0 ↔ m = m₁) ∧
      (∀ m, IsUnpolarizedCoherentEq ε (tStar ε m₀) m₀ m ↔ m = m₁ ∨ m = ε) := by
  have hm₀_lt_ε : m₀ < ε := lt_trans (epsStar2_mem_Ioo hm₀0 hm₀1).1 hε_lo
  have hε0 : 0 < ε := lt_trans hm₀0 hm₀_lt_ε
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε0 hm₀_lt_ε hε_hi
  have hself := consistencyGap_self_tStar hε0 hm₀_lt_ε hε_hi
  set r : ℝ := ε * tStar ε m₀
  have hr : 0 < r := mul_pos hε0 hTs_pos
  have hU1 : unpolarizedPolyU 1 ε r m₀ = 0 := by
    have hg := consistencyGap_mul_eq_unpolarizedPolyU (m₀ := m₀) hε0 hTs_pos.le
      ⟨zero_le_one, le_rfl⟩
    rw [mul_one, hself, eq_comm, div_eq_zero_iff] at hg
    have : ((1 + r) ^ 2 - r ^ 2 * 1 ^ 2) ^ 2 ≠ 0 := by
      rw [show (1 + r) ^ 2 - r ^ 2 * 1 ^ 2 = 1 + 2 * r by ring]; positivity
    exact hg.resolve_right this
  have hUd1_pos : 0 < unpolarizedPolyUDeriv 1 ε r m₀ := by
    have hid := unpolarizedPolyU_eq_mul_deriv_add 1 ε r m₀
    rw [hU1, one_mul, show (1 + r) ^ 2 - 1 ^ 2 * r ^ 2 = 1 + 2 * r by ring] at hid
    have hcmp := (tStar_sq_cmp_epsStar2 hm₀0 hm₀1 hm₀_lt_ε hε_hi).2 hε_lo
    nlinarith
  have hsl_u := (hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_unpolarizedPolyU 1 ε r m₀)).mono_left
    (nhdsWithin_mono 1 (fun u (hu : u ∈ Iio 1) ↦ (mem_Iio.mp hu).ne))
  obtain ⟨u₀, hu₀_sl, hu₀_gt0, hu₀_lt1⟩ := (hsl_u.eventually (Ioi_mem_nhds hUd1_pos)).and
    (Ioo_mem_nhdsLT zero_lt_one) |>.exists
  have hu₀_sl' : 0 < unpolarizedPolyU u₀ ε r m₀ / (u₀ - 1) := by
    have h := hu₀_sl; rwa [slope_def_field, hU1, sub_zero] at h
  have hU_u₀_neg : unpolarizedPolyU u₀ ε r m₀ < 0 := by
    rw [div_pos_iff] at hu₀_sl'
    rcases hu₀_sl' with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  set mp : ℝ := ε * u₀
  have hmp_ioo : mp ∈ Ioo 0 ε := ⟨mul_pos hε0 hu₀_gt0, by simp only [mp]; nlinarith⟩
  have hf_mp_neg : consistencyGap mp ε (tStar ε m₀) m₀ < 0 := by
    rw [consistencyGap_mul_eq_unpolarizedPolyU hε0 hTs_pos.le ⟨hu₀_gt0.le, hu₀_lt1.le⟩]
    have hu₀2 : u₀ ^ 2 < 1 := by nlinarith [hu₀_gt0, hu₀_lt1]
    have hD_pos : 0 < (1 + r) ^ 2 - r ^ 2 * u₀ ^ 2 :=
      by nlinarith [mul_lt_mul_of_pos_left hu₀2 (sq_pos_of_pos hr)]
    exact div_neg_of_neg_of_pos hU_u₀_neg (pow_pos hD_pos 2)
  have hf0 := consistencyGap_zero_pos hε0.le hTs_pos.le hm₀0
  obtain ⟨m₁, hm₁_icc, hz₁⟩ := intermediate_value_Icc' hmp_ioo.1.le
    ((continuousOn_consistencyGap_unpol_Icc hε0.le hTs_pos.le).mono
      (Icc_subset_Icc_right hmp_ioo.2.le)) ⟨hf_mp_neg.le, hf0.le⟩
  dsimp only at hz₁
  have hm₁_ioo : m₁ ∈ Ioo 0 ε := ⟨lt_of_le_of_ne hm₁_icc.1 (by rintro rfl; linarith),
    lt_of_le_of_lt hm₁_icc.2 hmp_ioo.2⟩
  have hconv := (strictConvexOn_consistencyGap_Icc hε0 hTs_pos hm₀0.le).neg
  have huniq_ioo : ∀ m ∈ Ioo 0 ε, consistencyGap m ε (tStar ε m₀) m₀ = 0 ↔ m = m₁ := by
    intro m hm
    refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hz₁⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact strictConcave_no_three_zeros hconv ⟨hm.1.le, hm.2.le⟩ ⟨hε0.le, le_rfl⟩ hlt hm₁_ioo.2
        (by simp only [Pi.neg_apply, hz, neg_zero])
        (by simp only [Pi.neg_apply, hz₁, neg_zero])
        (by simp only [Pi.neg_apply, hself, neg_zero])
    · exact strictConcave_no_three_zeros hconv ⟨hm₁_ioo.1.le, hm₁_ioo.2.le⟩ ⟨hε0.le, le_rfl⟩
        hgt hm.2
        (by simp only [Pi.neg_apply, hz₁, neg_zero])
        (by simp only [Pi.neg_apply, hz, neg_zero])
        (by simp only [Pi.neg_apply, hself, neg_zero])
  refine ⟨m₁, hm₁_ioo, huniq_ioo, fun m ↦ ?_⟩
  rw [isUnpolarizedCoherentEq_iff]
  refine ⟨fun ⟨hm, hz⟩ ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hm.2 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ((huniq_ioo m ⟨hm.1, hlt⟩).mp hz)
  · rintro (rfl | rfl)
    · exact ⟨⟨hm₁_ioo.1, hm₁_ioo.2.le⟩, hz₁⟩
    · exact ⟨⟨hε0, le_rfl⟩, hself⟩

/-- Algebraic characterization of unpolarized coherent equilibria in the zero-bias case $m_0 = 0$
for $\epsilon, T > 0$. -/
theorem unpolarizedCoherent_zero_m₀_iff {ε T : ℝ} (hε0 : 0 < ε) (hT : 0 < T) :
    let r := ε * T
    (∀ m ∈ Ioc 0 ε, consistencyGap m ε T 0 = 0 ↔
      ε * ((1 + r) ^ 2 - m ^ 2 * T ^ 2) ^ 2 = 2 * r * (1 + r)) ∧
    ((2 * r * (1 + r) < ε * (1 + 2 * r) ^ 2 ∨ ε * (1 + r) ^ 4 ≤ 2 * r * (1 + r)) →
      ¬ ∃ m, IsUnpolarizedCoherentEq ε T 0 m) ∧
    (ε * (1 + 2 * r) ^ 2 < 2 * r * (1 + r) → 2 * r * (1 + r) < ε * (1 + r) ^ 4 →
      (∃! m, IsUnpolarizedCoherentEq ε T 0 m) ∧
        ∀ m, IsUnpolarizedCoherentEq ε T 0 m → m ∈ Ioo 0 ε) := by
  set r : ℝ := ε * T
  have hr : 0 < r := mul_pos hε0 hT
  have heq_m : ∀ m ∈ Ioc 0 ε, consistencyGap m ε T 0 = 0 ↔
      ε * ((1 + r) ^ 2 - m ^ 2 * T ^ 2) ^ 2 = 2 * r * (1 + r) := by
    intro m hm
    rw [consistencyGap_eq_unpolarized_rat hT.le ⟨by linarith [hm.1], hm.2⟩]
    have hD : 0 < (ε * T + 1) ^ 2 - m ^ 2 * T ^ 2 := by
      have hm2 : m ^ 2 ≤ ε ^ 2 := by nlinarith [hm.1, hm.2]
      nlinarith [mul_le_mul_of_nonneg_right hm2 (sq_nonneg T)]
    rw [div_sub' (pow_ne_zero 2 hD.ne'), div_eq_zero_iff]
    simp only [pow_ne_zero 2 hD.ne', or_false, r]
    have hfac : 2 * (ε * T + 1) * T * m + 0 * ((ε * T + 1) ^ 2 + m ^ 2 * T ^ 2) -
        ((ε * T + 1) ^ 2 - m ^ 2 * T ^ 2) ^ 2 * m =
        (m / ε) * (2 * (ε * T) * (1 + ε * T) - ε * ((1 + ε * T) ^ 2 - m ^ 2 * T ^ 2) ^ 2) := by
      field_simp [hε0.ne']; ring
    have hmε_ne : m / ε ≠ 0 := (div_pos hm.1 hε0).ne'
    rw [hfac, mul_eq_zero, or_iff_right hmε_ne, sub_eq_zero, eq_comm]
  refine ⟨heq_m, fun hor ⟨m, hm⟩ ↦ ?_, fun hlo hhi ↦ ?_⟩
  · obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp hm
    have hroot := (heq_m m hm_ioc).mp hzm
    have hD_lo : 1 + 2 * r ≤ (1 + r) ^ 2 - m ^ 2 * T ^ 2 := by
      have hm2 : m ^ 2 ≤ ε ^ 2 := by nlinarith [hm_ioc.1, hm_ioc.2]
      simp only [r]; nlinarith [mul_le_mul_of_nonneg_right hm2 (sq_nonneg T)]
    have hD_hi : (1 + r) ^ 2 - m ^ 2 * T ^ 2 < (1 + r) ^ 2 := by
      nlinarith [sq_pos_of_pos hm_ioc.1, sq_pos_of_pos hT]
    have hsq_lo : (1 + 2 * r) ^ 2 ≤ ((1 + r) ^ 2 - m ^ 2 * T ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hD_lo 2
    have hsq_hi : ((1 + r) ^ 2 - m ^ 2 * T ^ 2) ^ 2 < (1 + r) ^ 4 := by
      calc ((1 + r) ^ 2 - m ^ 2 * T ^ 2) ^ 2 < ((1 + r) ^ 2) ^ 2 :=
            pow_lt_pow_left₀ hD_hi (by linarith) (by norm_num)
        _ = (1 + r) ^ 4 := by ring
    rcases hor with h1 | h2
    · nlinarith
    · nlinarith
  · set q : ℝ → ℝ := fun m ↦ ε * ((1 + r) ^ 2 - m ^ 2 * T ^ 2) ^ 2
    have hq0 : q 0 = ε * (1 + r) ^ 4 := by simp only [q]; ring
    have hqε : q ε = ε * (1 + 2 * r) ^ 2 := by simp only [q, r]; ring
    obtain ⟨ms, hms, hzs⟩ := intermediate_value_Icc' hε0.le (by fun_prop : ContinuousOn q (Icc 0 ε))
      ⟨hqε ▸ hlo.le, hq0 ▸ hhi.le⟩
    have hms_ioo : ms ∈ Ioo 0 ε := ⟨lt_of_le_of_ne hms.1 (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne hms.2 (fun h ↦ by subst h; linarith)⟩
    have heq_ms : IsUnpolarizedCoherentEq ε T 0 ms :=
      isUnpolarizedCoherentEq_iff.mpr ⟨⟨hms_ioo.1, hms_ioo.2.le⟩,
        (heq_m ms ⟨hms_ioo.1, hms_ioo.2.le⟩).mpr hzs⟩
    have huniq : ∀ m, IsUnpolarizedCoherentEq ε T 0 m → m = ms := by
      intro m hm
      obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp hm
      have hqm : q m = 2 * r * (1 + r) := (heq_m m hm_ioc).mp hzm
      have hanti : ∀ a b, 0 < a → a < b → b ≤ ε → q b < q a := by
        intro a b ha hab hb
        have hDa : 0 < (1 + r) ^ 2 - b ^ 2 * T ^ 2 := by
          have hb2 : b ^ 2 ≤ ε ^ 2 := by nlinarith
          simp only [r]; nlinarith [mul_le_mul_of_nonneg_right hb2 (sq_nonneg T)]
        have hlt_D : (1 + r) ^ 2 - b ^ 2 * T ^ 2 < (1 + r) ^ 2 - a ^ 2 * T ^ 2 := by
          have : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
          nlinarith [mul_lt_mul_of_pos_right this (sq_pos_of_pos hT)]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt_D hDa.le (by norm_num)) hε0
      rcases lt_trichotomy m ms with hlt | rfl | hgt
      · linarith [hanti m ms hm_ioc.1 hlt hms_ioo.2.le]
      · rfl
      · linarith [hanti ms m hms_ioo.1 hgt hm_ioc.2]
    exact ⟨⟨ms, heq_ms, huniq⟩, fun m hm ↦ huniq m hm ▸ hms_ioo⟩

/-- Zero-bias ($m_0 = 0$) short-horizon classification for $0 < \epsilon < 1 / 2$: zero
equilibria in $(0, \epsilon]$ for $0 < T < T^*(\epsilon, 0)$, and unique equilibrium $m = \epsilon$
in $(0, \epsilon]$ at $T = T^*(\epsilon, 0)$. -/
theorem prop_unpolarizedCoherent_zero_m₀_le_tStar {ε : ℝ} (hε0 : 0 < ε) (hε_hi : ε < 1 / 2) :
    (∀ T, 0 < T → T < tStar ε 0 → (¬ ∃ m, IsUnpolarizedCoherentEq ε T 0 m) ∧
      ∀ m ∈ Icc 0 ε, consistencyGap m ε T 0 = 0 ↔ m = 0) ∧
    ((∃! m, IsUnpolarizedCoherentEq ε (tStar ε 0) 0 m) ∧
      IsUnpolarizedCoherentEq ε (tStar ε 0) 0 ε ∧
      ∀ m ∈ Icc 0 ε, consistencyGap m ε (tStar ε 0) 0 = 0 ↔ m = 0 ∨ m = ε) := by
  have hε_mid : ε < (1 + 0) / 2 := by linarith
  obtain ⟨hTs_pos, _, _⟩ := tStar_pos_and_rad hε0 hε0 hε_mid
  have hself_eq : ∀ T > 0, (1 + 2 * (ε * T)) ^ 2 * consistencyGap ε ε T 0 =
      2 * (ε * T) * (1 + ε * T) - ε * (1 + 2 * (ε * T)) ^ 2 := by
    intro T hT
    rw [consistencyGap_self hε0 hT.le]; field_simp [(show 2 * ε * T + 1 ≠ 0 by positivity)]; ring
  refine ⟨fun T hT hlt ↦ ?_, ?_⟩
  · have hf_neg := ((consistencyGap_self_sign_iff hε0 hε0 hε_mid hT).2.1).mpr hlt
    have hno := (unpolarizedCoherent_zero_m₀_iff hε0 hT).2.1 (Or.inl (by
      have := hself_eq T hT; have : 0 < (1 + 2 * (ε * T)) ^ 2 := by positivity
      nlinarith))
    refine ⟨hno,
      fun m hm ↦ ⟨fun hz ↦ ?_, by rintro rfl; rw [consistencyGap_zero hε0.le hT.le]; simp⟩⟩
    by_contra hne
    exact hno ⟨m, isUnpolarizedCoherentEq_iff.mpr ⟨⟨lt_of_le_of_ne hm.1 (Ne.symm hne), hm.2⟩, hz⟩⟩
  · have hf0 := consistencyGap_self_tStar hε0 hε0 hε_mid
    have hs0 := hself_eq (tStar ε 0) hTs_pos
    rw [hf0, mul_zero] at hs0
    have heq_r : 2 * (ε * tStar ε 0) * (1 + ε * tStar ε 0) =
        ε * (1 + 2 * (ε * tStar ε 0)) ^ 2 := by linarith
    have hself_eqv : IsUnpolarizedCoherentEq ε (tStar ε 0) 0 ε :=
      isUnpolarizedCoherentEq_iff.mpr ⟨⟨hε0, le_rfl⟩, hf0⟩
    have huniq : ∀ m, IsUnpolarizedCoherentEq ε (tStar ε 0) 0 m → m = ε := by
      intro m hm
      obtain ⟨hm_ioc, hzm⟩ := isUnpolarizedCoherentEq_iff.mp hm
      have hroot := ((unpolarizedCoherent_zero_m₀_iff hε0 hTs_pos).1 m hm_ioc).mp hzm
      by_contra hne
      have hm_lt : m < ε := lt_of_le_of_ne hm_ioc.2 hne
      have hD_gt : 1 + 2 * (ε * tStar ε 0) <
          (1 + ε * tStar ε 0) ^ 2 - m ^ 2 * (tStar ε 0) ^ 2 := by
        have hm2 : m ^ 2 < ε ^ 2 := pow_lt_pow_left₀ hm_lt hm_ioc.1.le (by norm_num)
        nlinarith [mul_lt_mul_of_pos_right hm2 (sq_pos_of_pos hTs_pos)]
      have : (1 + 2 * (ε * tStar ε 0)) ^ 2 <
          ((1 + ε * tStar ε 0) ^ 2 - m ^ 2 * (tStar ε 0) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hD_gt (by positivity) (by norm_num)
      nlinarith
    refine ⟨⟨ε, hself_eqv, huniq⟩, hself_eqv, fun m hm ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
    · rcases eq_or_lt_of_le hm.1 with rfl | hpos
      · exact Or.inl rfl
      · exact Or.inr (huniq m (isUnpolarizedCoherentEq_iff.mpr ⟨⟨hpos, hm.2⟩, hz⟩))
    · rintro (rfl | rfl)
      · rw [consistencyGap_zero hε0.le hTs_pos.le]; simp
      · exact hf0

/-- Counterexample at $m_0 = 1 / 4$, $\epsilon = 7 / 12 \in (m_0, (1 + m_0) / 2)$, and
$T = T^*(7 / 12, 1 / 4) = 12 / 7$: two distinct unpolarized coherent equilibria coexist in
$(0, \epsilon]$ at $T = T^*(\epsilon, m_0)$. -/
theorem counterexample_prop3_iii_tStar_gt_epsStar2 :
    (1 / 4 : ℝ) < 7 / 12 ∧ (7 / 12 : ℝ) < (1 + 1 / 4) / 2 ∧
      tStar (7 / 12) (1 / 4) = 12 / 7 ∧
      ∃ m₁ m₂, m₁ < m₂ ∧ IsUnpolarizedCoherentEq (7 / 12) (tStar (7 / 12) (1 / 4)) (1 / 4) m₁ ∧
        IsUnpolarizedCoherentEq (7 / 12) (tStar (7 / 12) (1 / 4)) (1 / 4) m₂ := by
  have hTs : tStar (7 / 12) (1 / 4) = 12 / 7 := by
    rw [tStar_apply, show (1 - (1 / 4 : ℝ)) / (1 + 1 / 4 - 2 * (7 / 12)) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have he2_lt : epsStar2 (1 / 4) < 7 / 12 := by
    by_contra hle; push Not at hle
    have hcmp := (tStar_sq_cmp_epsStar2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 hle
    rw [hTs] at hcmp; norm_num at hcmp
  obtain ⟨m₁, hm₁, _, hiff⟩ := prop_unpolarizedCoherent_case_iii_eq_tStar_gt_epsStar2
    (by norm_num) (by norm_num) he2_lt (by norm_num)
  exact ⟨by norm_num, by norm_num, hTs, m₁, 7 / 12, hm₁.2, (hiff m₁).mpr (Or.inl rfl),
    (hiff (7 / 12)).mpr (Or.inr rfl)⟩

end Papers.arxiv_2107_06667
