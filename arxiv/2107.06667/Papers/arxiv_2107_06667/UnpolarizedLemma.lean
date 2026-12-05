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

public import Papers.arxiv_2107_06667.Defs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unpolarized Consistency Representation, Strict Concavity of $V$, and Technical Auxiliary Lemma

This module establishes the rational and $\varphi$-based representations of the consistency gap on
$[-\epsilon, \epsilon]$, strict convexity of $m \mapsto F(m, \epsilon, T, m_0)$ on $[0, \epsilon]$,
the algebraic reduction of interior tangencies to $V(s, \epsilon, m_0) = 0$, strict concavity of
$s \mapsto V(s, \epsilon, m_0)$ on $[m_0 / (4\epsilon), +\infty)$, the critical thresholds
$\epsilon_*^{(2)}(m_0)$ and $\epsilon_*^{(3)}(m_0)$, and the complete tangency classification.

## Main declarations

- `Papers.arxiv_2107_06667.unpolarizedPhi`, `consistencyGap_eq_unpolarized`,
  `strictConvexOn_consistencyGap_Icc`: $\varphi(z, m_0)$ formula and strict convexity on
  $[0, \epsilon]$.
- `Papers.arxiv_2107_06667.consistencyGap_tangent_iff_unpolarizedAuxV`,
  `strictConcaveOn_unpolarizedAuxV`: reduction of interior tangencies to $V(s, \epsilon, m_0) = 0$
  and strict concavity of $V$.
- `Papers.arxiv_2107_06667.epsStar2`, `epsStar3`: critical thresholds $\epsilon_*^{(2)}(m_0)$
  and $\epsilon_*^{(3)}(m_0)$.
- `Papers.arxiv_2107_06667.lemma_tec_a`, `lemma_tec_b`, `lemma_tec_c`, `lemma_tec_crit`,
  `lemma_tec_zero_m₀_subcrit`, `lemma_tec_zero_m₀_crit`, `lemma_tec_zero_m₀_supercrit`:
  tangency regimes for $m_0 > 0$ and $m_0 = 0$.

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), Proposition 3.3(iii) and Appendix A
  (`Proof of Proposition \ref{prop:equilibria3}`, equations ``–``,
  ``, and `Proof of Lemma \ref{lemma:tec}`).

## Formalization Notes

- In Proposition 3.3(iii), $V(s, \epsilon, m_0)$ prints exponent $1/3$ instead of $2/3$ in its
  second radical term; `unpolarizedAuxV` uses $2/3$ matching $\partial_u U$ and $V''$.
- In $V(m_0 / (4\epsilon), \epsilon, m_0)$, the paper prints $\epsilon(1 + e\sqrt{m_0/\epsilon})$
  with $e$ for $2$; the exact coefficient is $2$.
- At $\epsilon = \epsilon_*^{(3)}(m_0)$ the two tangency branches coalesce into a unique tangency
  at $s = 1/4$ (`lemma_tec_crit`); for $\epsilon > \epsilon_*^{(3)}(m_0)$ there are none
  (`lemma_tec_c`).
-/

public section

namespace Papers.arxiv_2107_06667

open Filter Set Topology

/-! ### Section 1: Unpolarized consistency formula on $[-\epsilon, \epsilon]$ and convexity -/

/-- Rational auxiliary function $\varphi(z, m_0) = \frac{2z + m_0(1 + z^2)}{(1 - z^2)^2}$
expressing the unpolarized consistency equation (equation ``). -/
noncomputable def unpolarizedPhi (z m₀ : ℝ) : ℝ :=
  (2 * z + m₀ * (1 + z ^ 2)) / (1 - z ^ 2) ^ 2

/-- Definitional equality for `unpolarizedPhi`. -/
@[simp] theorem unpolarizedPhi_apply (z m₀ : ℝ) :
    unpolarizedPhi z m₀ = (2 * z + m₀ * (1 + z ^ 2)) / (1 - z ^ 2) ^ 2 := by rfl

/-- Unapplied definitional equality for `unpolarizedPhi`. -/
theorem unpolarizedPhi_def :
    unpolarizedPhi = fun z m₀ ↦ (2 * z + m₀ * (1 + z ^ 2)) / (1 - z ^ 2) ^ 2 := by rfl

/-- First derivative $\varphi'(z, m_0) = \frac{2(1 + 3z^2) + 2 m_0 z(3 + z^2)}{(1 - z^2)^3}$
of `unpolarizedPhi` with respect to $z$. -/
noncomputable def unpolarizedPhiDeriv (z m₀ : ℝ) : ℝ :=
  (2 * (1 + 3 * z ^ 2) + 2 * m₀ * z * (3 + z ^ 2)) / (1 - z ^ 2) ^ 3

/-- Evaluation of `unpolarizedPhiDeriv`. -/
@[simp] theorem unpolarizedPhiDeriv_apply (z m₀ : ℝ) :
    unpolarizedPhiDeriv z m₀ =
      (2 * (1 + 3 * z ^ 2) + 2 * m₀ * z * (3 + z ^ 2)) / (1 - z ^ 2) ^ 3 := by rfl

/-- Second derivative
$\varphi''(z, m_0) = \frac{24 z(1 + z^2) + 2 m_0(3 + 18 z^2 + 3 z^4)}{(1 - z^2)^4}$
of `unpolarizedPhi` with respect to $z$. -/
noncomputable def unpolarizedPhiDeriv2 (z m₀ : ℝ) : ℝ :=
  (24 * z * (1 + z ^ 2) + 2 * m₀ * (3 + 18 * z ^ 2 + 3 * z ^ 4)) / (1 - z ^ 2) ^ 4

/-- Evaluation of `unpolarizedPhiDeriv2`. -/
@[simp] theorem unpolarizedPhiDeriv2_apply (z m₀ : ℝ) :
    unpolarizedPhiDeriv2 z m₀ =
      (24 * z * (1 + z ^ 2) + 2 * m₀ * (3 + 18 * z ^ 2 + 3 * z ^ 4)) / (1 - z ^ 2) ^ 4 := by rfl

private lemma sign_plus_term {x T m₀ : ℝ} (hx : 0 ≤ x) :
    Real.sign x * (1 - 1 / (|x| * T + 1) ^ 2) + m₀ / (|x| * T + 1) ^ 2 =
      1 - (1 - m₀) / (x * T + 1) ^ 2 := by
  rw [abs_of_nonneg hx]
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · rw [Real.sign_of_pos hpos]; ring

private lemma sign_minus_term {x T m₀ : ℝ} (hx : x ≤ 0) :
    Real.sign x * (1 - 1 / (|x| * T + 1) ^ 2) + m₀ / (|x| * T + 1) ^ 2 =
      -1 + (1 + m₀) / ((-x) * T + 1) ^ 2 := by
  rw [abs_of_nonpos hx]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp
  · rw [Real.sign_of_neg hlt]; ring

private lemma hasDerivAt_sq_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f') x := by
  convert hf.mul hf using 1; · ext t; simp [sq]
  · ring

private lemma hasDerivAt_cube_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ 3) (3 * f x ^ 2 * f') x := by
  convert (hasDerivAt_sq_fun hf).mul hf using 1; · ext t; simp [pow_succ]
  · ring

/-- Rational representation of `consistencyGap` on $[-\epsilon, \epsilon]$ (equation
``), valid across the closed interval including the endpoints $m = \pm \epsilon$. -/
theorem consistencyGap_eq_unpolarized_rat {m ε T m₀ : ℝ} (hT : 0 ≤ T) (hm : m ∈ Icc (-ε) ε) :
    consistencyGap m ε T m₀ =
      (2 * (ε * T + 1) * T * m + m₀ * ((ε * T + 1) ^ 2 + m ^ 2 * T ^ 2)) /
        ((ε * T + 1) ^ 2 - m ^ 2 * T ^ 2) ^ 2 - m := by
  have h1 : 0 ≤ m + ε := by linarith [hm.1]
  have h2 : m - ε ≤ 0 := by linarith [hm.2]
  set a : ℝ := ε * T + 1 + m * T; set b : ℝ := ε * T + 1 - m * T
  have ha : a ≠ 0 := by have := mul_nonneg h1 hT; simp only [a]; linarith
  have hb : b ≠ 0 := by
    have := mul_nonneg (show 0 ≤ ε - m by linarith [hm.2]) hT; simp only [b]; linarith
  simp only [consistencyGap_apply, consistencyLHS_apply]
  rw [sign_plus_term h1, sign_minus_term h2, show (m + ε) * T + 1 = a by simp only [a]; ring,
    show -(m - ε) * T + 1 = b by simp only [b]; ring,
    show (ε * T + 1) ^ 2 - m ^ 2 * T ^ 2 = a * b by simp only [a, b]; ring,
    show 2 * (ε * T + 1) * T * m + m₀ * ((ε * T + 1) ^ 2 + m ^ 2 * T ^ 2) =
      (a ^ 2 * (1 + m₀) - b ^ 2 * (1 - m₀)) / 2 by simp only [a, b]; ring]
  field_simp [ha, hb]; ring

/-- Representation of `consistencyGap` on $[-\epsilon, \epsilon]$ in terms of `unpolarizedPhi`
(equation ``). -/
theorem consistencyGap_eq_unpolarized {m ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hm : m ∈ Icc (-ε) ε) :
    consistencyGap m ε T m₀ =
      (1 / (ε * T + 1) ^ 2) * unpolarizedPhi (T / (1 + ε * T) * m) m₀ - m := by
  rw [consistencyGap_eq_unpolarized_rat hT hm, unpolarizedPhi_apply]
  have hd1 : 0 < (m + ε) * T + 1 := by
    have := mul_nonneg (show 0 ≤ m + ε by linarith [hm.1]) hT; linarith
  have hd2 : 0 < (ε - m) * T + 1 := by
    have := mul_nonneg (show 0 ≤ ε - m by linarith [hm.2]) hT; linarith
  have hb : (ε * T + 1) ^ 2 - m ^ 2 * T ^ 2 ≠ 0 := by
    rw [show (ε * T + 1) ^ 2 - m ^ 2 * T ^ 2 = ((m + ε) * T + 1) * ((ε - m) * T + 1) by ring]
    exact mul_ne_zero hd1.ne' hd2.ne'
  have hc : 1 - (T / (1 + ε * T) * m) ^ 2 ≠ 0 := by
    rw [show 1 - (T / (1 + ε * T) * m) ^ 2 =
      ((ε * T + 1) ^ 2 - m ^ 2 * T ^ 2) / (1 + ε * T) ^ 2 by field_simp; ring]
    exact div_ne_zero hb (pow_ne_zero 2 (by positivity))
  field_simp [hb, hc]; ring

/-- Derivative of `unpolarizedPhi · m₀` away from $z = \pm 1$. -/
theorem hasDerivAt_unpolarizedPhi {z m₀ : ℝ} (hz : 1 - z ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ unpolarizedPhi x m₀) (unpolarizedPhiDeriv z m₀) z := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z := by
    simpa using hasDerivAt_sq_fun (hasDerivAt_id z)
  have hnum : HasDerivAt (fun x ↦ 2 * x + m₀ * (1 + x ^ 2)) (2 + 2 * m₀ * z) z := by
    convert ((hasDerivAt_id z).const_mul 2).add ((hsq.const_add 1).const_mul m₀) using 1
    · ext x; simp
    · ring
  have hden : HasDerivAt (fun x ↦ (1 - x ^ 2) ^ 2) (-4 * z * (1 - z ^ 2)) z := by
    convert hasDerivAt_sq_fun ((hasDerivAt_const z 1).sub hsq) using 1; simp; ring
  convert hnum.div hden (pow_ne_zero 2 hz) using 1; · ext x; simp [unpolarizedPhi_apply]
  · rw [unpolarizedPhiDeriv_apply]; field_simp; ring

/-- Second derivative of `unpolarizedPhi · m₀` away from $z = \pm 1$. -/
theorem hasDerivAt_unpolarizedPhiDeriv {z m₀ : ℝ} (hz : 1 - z ^ 2 ≠ 0) :
    HasDerivAt (fun x ↦ unpolarizedPhiDeriv x m₀) (unpolarizedPhiDeriv2 z m₀) z := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * z) z := by
    simpa using hasDerivAt_sq_fun (hasDerivAt_id z)
  have hnum : HasDerivAt (fun x ↦ 2 * (1 + 3 * x ^ 2) + 2 * m₀ * x * (3 + x ^ 2))
      (12 * z + 6 * m₀ * (1 + z ^ 2)) z := by
    have h1 : HasDerivAt (fun x ↦ 2 * (1 + 3 * x ^ 2)) (12 * z) z := by
      convert ((hsq.const_mul 3).const_add 1).const_mul 2 using 1; ring
    have h2 : HasDerivAt (fun x ↦ 2 * m₀ * x * (3 + x ^ 2)) (6 * m₀ * (1 + z ^ 2)) z := by
      convert (((hasDerivAt_id z).const_mul (2 * m₀)).mul (hsq.const_add 3)) using 1
      · ext x; simp
      · simp; ring
    exact h1.add h2
  have hden : HasDerivAt (fun x ↦ (1 - x ^ 2) ^ 3) (-6 * z * (1 - z ^ 2) ^ 2) z := by
    convert hasDerivAt_cube_fun ((hasDerivAt_const z 1).sub hsq) using 1; simp; ring
  convert hnum.div hden (pow_ne_zero 3 hz) using 1; · ext x; simp [unpolarizedPhiDeriv_apply]
  · rw [unpolarizedPhiDeriv2_apply]; field_simp; ring

/-- Strict convexity of $z \mapsto \varphi(z, m_0)$ on $[0, r]$ for $0 < r < 1$ and $m_0 \ge 0$. -/
theorem strictConvexOn_unpolarizedPhi {m₀ r : ℝ} (hm₀ : 0 ≤ m₀) (hr0 : 0 < r) (hr1 : r < 1) :
    StrictConvexOn ℝ (Icc 0 r) (fun z ↦ unpolarizedPhi z m₀) := by
  have hne : ∀ z ∈ Icc 0 r, 1 - z ^ 2 ≠ 0 := fun z hz ↦ by nlinarith [hz.1, hz.2]
  have hmono : StrictMonoOn (fun z ↦ unpolarizedPhiDeriv z m₀) (Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      (fun z hz ↦ (hasDerivAt_unpolarizedPhiDeriv (hne z hz)).continuousAt.continuousWithinAt)
      fun z hz ↦ ?_
    rw [interior_Icc] at hz
    rw [(hasDerivAt_unpolarizedPhiDeriv (hne z (Ioo_subset_Icc_self hz))).deriv,
      unpolarizedPhiDeriv2_apply]
    have : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have : 0 < z := hz.1; positivity
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 r)
    (fun z hz ↦ (hasDerivAt_unpolarizedPhi (hne z hz)).continuousAt.continuousWithinAt) ?_
  rw [interior_Icc]
  exact (hmono.mono Ioo_subset_Icc_self).congr fun z hz ↦
    (hasDerivAt_unpolarizedPhi (hne z (Ioo_subset_Icc_self hz))).deriv.symm

/-- Strict convexity of $m \mapsto F(m, \epsilon, T, m_0)$ on $[0, \epsilon]$ for
$\epsilon, T > 0$ and $m_0 \ge 0$ (equation ``). -/
theorem strictConvexOn_consistencyGap_Icc {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hm₀ : 0 ≤ m₀) :
    StrictConvexOn ℝ (Icc 0 ε) (fun m ↦ consistencyGap m ε T m₀) := by
  set a : ℝ := T / (1 + ε * T); have ha_pos : 0 < a := by positivity
  have haε_lt : a * ε < 1 := by
    simp only [a]; rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
  have hphi := strictConvexOn_unpolarizedPhi hm₀ (mul_pos ha_pos hε) haε_lt
  have hc : 0 < (1 / (ε * T + 1) ^ 2 : ℝ) := by positivity
  refine ⟨convex_Icc 0 ε, fun x hx y hy hxy u v hu hv huv ↦ ?_⟩
  have hlt := hphi.2 ⟨mul_nonneg ha_pos.le hx.1, mul_le_mul_of_nonneg_left hx.2 ha_pos.le⟩
    ⟨mul_nonneg ha_pos.le hy.1, mul_le_mul_of_nonneg_left hy.2 ha_pos.le⟩
    (fun h ↦ hxy (mul_left_cancel₀ ha_pos.ne' h)) hu hv huv
  dsimp only at hlt ⊢
  rw [show u • (a * x) + v • (a * y) = a * (u • x + v • y) by simp only [smul_eq_mul]; ring] at hlt
  have hux : u • x + v • y ∈ Icc 0 ε := convex_Icc 0 ε hx hy hu.le hv.le huv
  rw [consistencyGap_eq_unpolarized hε hT.le ⟨by linarith [hux.1], hux.2⟩,
    consistencyGap_eq_unpolarized hε hT.le ⟨by linarith [hx.1], hx.2⟩,
    consistencyGap_eq_unpolarized hε hT.le ⟨by linarith [hy.1], hy.2⟩]
  simp only [smul_eq_mul] at hlt ⊢; nlinarith

/-- Interior derivative of $m \mapsto F(m, \epsilon, T, m_0)$ on $(-\epsilon, \epsilon)$. -/
theorem hasDerivAt_consistencyGap_unpolarized {m ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm : m ∈ Ioo (-ε) ε) :
    HasDerivAt (fun m' ↦ consistencyGap m' ε T m₀)
      ((T / (1 + ε * T) ^ 3) * unpolarizedPhiDeriv (T / (1 + ε * T) * m) m₀ - 1) m := by
  have hz : 1 - (T / (1 + ε * T) * m) ^ 2 ≠ 0 := by
    have h2 : |T / (1 + ε * T) * m| < 1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < T / (1 + ε * T))]
      calc T / (1 + ε * T) * |m| < T / (1 + ε * T) * ε :=
            mul_lt_mul_of_pos_left (abs_lt.mpr hm) (by positivity)
        _ = (ε * T) / (1 + ε * T) := by ring
        _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith [sq_abs (T / (1 + ε * T) * m), abs_nonneg (T / (1 + ε * T) * m)]
  have hd_inner : HasDerivAt (fun m' ↦ T / (1 + ε * T) * m') (T / (1 + ε * T)) m := by
    simpa using (hasDerivAt_id m).const_mul (T / (1 + ε * T))
  have hd_rat : HasDerivAt
      (fun m' ↦ (1 / (ε * T + 1) ^ 2) * unpolarizedPhi (T / (1 + ε * T) * m') m₀ - m')
      ((T / (1 + ε * T) ^ 3) * unpolarizedPhiDeriv (T / (1 + ε * T) * m) m₀ - 1) m := by
    have hc := (((hasDerivAt_unpolarizedPhi (m₀ := m₀) hz).comp m hd_inner).const_mul
      (1 / (ε * T + 1) ^ 2)).sub (hasDerivAt_id m)
    convert hc using 1; · ext m'; simp
    · field_simp; ring
  refine hd_rat.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hm.1 hm.2] with m' hm'
  exact consistencyGap_eq_unpolarized hε hT.le (Ioo_subset_Icc_self hm')

/-- Right-endpoint evaluation $F(\epsilon, \epsilon, T, m_0)$ in terms of $2\epsilon T + 1$. -/
theorem consistencyGap_right_eq_tStar_form {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    consistencyGap ε ε T m₀ = (1 + m₀ - 2 * ε) / 2 - (1 - m₀) / (2 * (2 * ε * T + 1) ^ 2) := by
  rw [consistencyGap_eq_unpolarized_rat hT.le ⟨by linarith, le_rfl⟩]
  have hd2 : 2 * ε * T + 1 ≠ 0 := by positivity
  rw [show (ε * T + 1) ^ 2 - ε ^ 2 * T ^ 2 = 2 * ε * T + 1 by ring]; field_simp; ring

/-- For $\epsilon < (1 + m_0) / 2$ and $0 < T \le T^*(\epsilon, m_0)$,
$F(\epsilon, \epsilon, T, m_0) \le 0$. -/
theorem consistencyGap_right_nonpos_of_le_tStar {ε T m₀ : ℝ} (hε : 0 < ε)
    (hε_hi : ε < (1 + m₀) / 2) (hm₀ : m₀ ≤ 1) (hT0 : 0 < T) (hT : T ≤ tStar ε m₀) :
    consistencyGap ε ε T m₀ ≤ 0 := by
  rw [consistencyGap_right_eq_tStar_form hε hT0]
  have hden : 0 < 1 + m₀ - 2 * ε := by linarith
  have hle : 2 * ε * T + 1 ≤ Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)) := by
    linarith [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 2 * ε),
      show 2 * ε * tStar ε m₀ + 1 = Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)) by
        rw [tStar_apply]; field_simp; ring]
  have hsq : (2 * ε * T + 1) ^ 2 ≤ (1 - m₀) / (1 + m₀ - 2 * ε) := by
    calc (2 * ε * T + 1) ^ 2 ≤ Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hle 2
      _ = (1 - m₀) / (1 + m₀ - 2 * ε) := Real.sq_sqrt (div_nonneg (by linarith) hden.le)
  rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity : 0 < 2 * (2 * ε * T + 1) ^ 2)]
  linarith [(le_div_iff₀' hden).mp hsq]

/-! ### Section 2: Algebraic reduction of interior tangencies to $V(s, \epsilon, m_0)$ -/

/-- Numerator polynomial $U(u, \epsilon, r, m_0)$ of $G(u, \epsilon, r, m_0)$ (line 1136). -/
def unpolarizedPolyU (u ε r m₀ : ℝ) : ℝ :=
  m₀ * (1 + r - r * u) ^ 2 + 2 * (1 + m₀) * r * (1 + r) * u -
    ε * u * ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2

/-- Evaluation of `unpolarizedPolyU`. -/
@[simp] theorem unpolarizedPolyU_apply (u ε r m₀ : ℝ) :
    unpolarizedPolyU u ε r m₀ =
      m₀ * (1 + r - r * u) ^ 2 + 2 * (1 + m₀) * r * (1 + r) * u -
        ε * u * ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 := by rfl

/-- Partial derivative $\frac{\partial U}{\partial u}(u, \epsilon, r, m_0)$. -/
def unpolarizedPolyUDeriv (u ε r m₀ : ℝ) : ℝ :=
  -2 * m₀ * r * (1 + r - r * u) + 2 * (1 + m₀) * r * (1 + r) -
    ε * ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 +
    4 * ε * r ^ 2 * u ^ 2 * ((1 + r) ^ 2 - r ^ 2 * u ^ 2)

/-- Evaluation of `unpolarizedPolyUDeriv`. -/
@[simp] theorem unpolarizedPolyUDeriv_apply (u ε r m₀ : ℝ) :
    unpolarizedPolyUDeriv u ε r m₀ =
      -2 * m₀ * r * (1 + r - r * u) + 2 * (1 + m₀) * r * (1 + r) -
        ε * ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 +
        4 * ε * r ^ 2 * u ^ 2 * ((1 + r) ^ 2 - r ^ 2 * u ^ 2) := by rfl

/-- Differentiation of $u \mapsto U(u, \epsilon, r, m_0)$. -/
theorem hasDerivAt_unpolarizedPolyU (u ε r m₀ : ℝ) :
    HasDerivAt (fun x ↦ unpolarizedPolyU x ε r m₀) (unpolarizedPolyUDeriv u ε r m₀) u := by
  have hsq_u : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
    simpa using hasDerivAt_sq_fun (hasDerivAt_id u)
  have h1 : HasDerivAt (fun x ↦ m₀ * (1 + r - r * x) ^ 2) (-2 * m₀ * r * (1 + r - r * u)) u := by
    have hb : HasDerivAt (fun x ↦ 1 + r - r * x) (-r) u := by
      convert (hasDerivAt_const u (1 + r)).sub ((hasDerivAt_id u).const_mul r) using 1
      · ext x; simp
      · ring
    convert (hasDerivAt_sq_fun hb).const_mul m₀ using 1; ring
  have h2 : HasDerivAt (fun x ↦ 2 * (1 + m₀) * r * (1 + r) * x)
      (2 * (1 + m₀) * r * (1 + r)) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * (1 + m₀) * r * (1 + r))
  have h3 : HasDerivAt (fun x ↦ ε * x * ((1 + r) ^ 2 - r ^ 2 * x ^ 2) ^ 2)
      (ε * ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 -
        4 * ε * r ^ 2 * u ^ 2 * ((1 + r) ^ 2 - r ^ 2 * u ^ 2)) u := by
    have hb := (hasDerivAt_const u ((1 + r) ^ 2)).sub (hsq_u.const_mul (r ^ 2))
    convert (((hasDerivAt_id u).const_mul ε).mul (hasDerivAt_sq_fun hb)) using 1
    · ext x; simp
    · simp; ring
  convert (h1.add h2).sub h3 using 1; · ext x; simp [unpolarizedPolyU_apply]
  · rw [unpolarizedPolyUDeriv_apply]; ring

/-- Polynomial Euler-type identity relating $U$ and $\partial_u U$ (line 1153). -/
theorem unpolarizedPolyU_eq_mul_deriv_add (u ε r m₀ : ℝ) :
    unpolarizedPolyU u ε r m₀ =
      u * unpolarizedPolyUDeriv u ε r m₀ +
        (m₀ - 4 * ε * r ^ 2 * u ^ 3) * ((1 + r) ^ 2 - u ^ 2 * r ^ 2) := by
  simp only [unpolarizedPolyU_apply, unpolarizedPolyUDeriv_apply]; ring

/-- Evaluation of $\partial_u U$ along $u = (m_0 / (4\epsilon s))^{1/3}$, $r = \sqrt{s}$ equals
$V(s, \epsilon, m_0)$ (equations ``–``). -/
theorem unpolarizedPolyUDeriv_eq_unpolarizedAuxV {s ε m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε : 0 < ε)
    (hs : 0 < s) :
    unpolarizedPolyUDeriv ((m₀ / (4 * ε * s)) ^ (1 / 3 : ℝ)) ε (Real.sqrt s) m₀ =
      unpolarizedAuxV s ε m₀ := by
  set r : ℝ := Real.sqrt s; have hr2 : r ^ 2 = s := Real.sq_sqrt hs.le
  rcases eq_or_lt_of_le hm₀ with rfl | hm₀_pos
  · rw [zero_div, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0),
      unpolarizedPolyUDeriv_apply, unpolarizedAuxV_def]
    simp only [mul_zero, zero_div, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
    change _ = r / 8 * (16 + r * (16 + 0)) + ε / 2 * (1 + r) ^ 2 * (-2 - 4 * r + s * (-2 + 0))
    rw [← hr2]; ring
  · set c : ℝ := (2 * m₀ / (ε * s)) ^ (1 / 3 : ℝ)
    have hc3 : c ^ 3 = 2 * m₀ / (ε * s) := by
      simp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hc1 : (2 * m₀ / (ε * s)) ^ (1 / 3 : ℝ) = c := rfl
    have hc2 : (2 * m₀ / (ε * s)) ^ (2 / 3 : ℝ) = c ^ 2 := by
      simp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hu : (m₀ / (4 * ε * s)) ^ (1 / 3 : ℝ) = c / 2 := by
      rw [show m₀ / (4 * ε * s) = (1 / 2 : ℝ) ^ 3 * (2 * m₀ / (ε * s)) by ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]; norm_num [c]; ring
    have hm_eq : m₀ = ε * s * c ^ 3 / 2 := by rw [hc3]; field_simp
    rw [hu, unpolarizedPolyUDeriv_apply, unpolarizedAuxV_def, hc1, hc2, hm_eq]
    change _ = r / 8 * (16 + r * (16 + 3 * (ε * s * c ^ 3 / 2) * c)) +
      ε / 2 * (1 + r) ^ 2 * (-2 - 4 * r + s * (-2 + 3 * c ^ 2))
    rw [← hr2]; ring

private lemma polyU_den_ne {r u : ℝ} (hr : 0 < r) (hu : u ∈ Ioo 0 1) :
    (1 + r) ^ 2 - r ^ 2 * u ^ 2 ≠ 0 := by
  rw [show (1 + r) ^ 2 - r ^ 2 * u ^ 2 = (1 + r - r * u) * (1 + r + r * u) by ring]
  exact mul_ne_zero (by nlinarith [hu.1, hu.2]) (by nlinarith [hu.1, hu.2])

private lemma consistencyGap_mul_eq_polyU {u ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hu : u ∈ Ioo 0 1) :
    consistencyGap (ε * u) ε T m₀ =
      unpolarizedPolyU u ε (ε * T) m₀ / ((1 + ε * T) ^ 2 - (ε * T) ^ 2 * u ^ 2) ^ 2 := by
  rw [consistencyGap_eq_unpolarized_rat hT.le ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩,
    unpolarizedPolyU_apply]
  have hd2 : ((1 + ε * T) ^ 2 - (ε * T) ^ 2 * u ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (polyU_den_ne (mul_pos hε hT) hu)
  rw [show (ε * T + 1) ^ 2 - (ε * u) ^ 2 * T ^ 2 = (1 + ε * T) ^ 2 - (ε * T) ^ 2 * u ^ 2 by ring,
    div_sub' hd2]; congr 1; ring

private lemma consistencyGap_tangent_iff_polyU {u ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hu : u ∈ Ioo 0 1) :
    (consistencyGap (ε * u) ε T m₀ = 0 ∧
      deriv (fun m' ↦ consistencyGap m' ε T m₀) (ε * u) = 0) ↔
    (unpolarizedPolyU u ε (ε * T) m₀ = 0 ∧ unpolarizedPolyUDeriv u ε (ε * T) m₀ = 0) := by
  set r : ℝ := ε * T
  have hd_pos : 0 < ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 :=
    sq_pos_of_ne_zero (polyU_den_ne (mul_pos hε hT) hu)
  have hval : consistencyGap (ε * u) ε T m₀ = 0 ↔ unpolarizedPolyU u ε r m₀ = 0 := by
    rw [consistencyGap_mul_eq_polyU hε hT hu, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right hd_pos.ne', Or.inl⟩
  have hchain : deriv (fun u' ↦ consistencyGap (ε * u') ε T m₀) u =
      ε * deriv (fun m' ↦ consistencyGap m' ε T m₀) (ε * u) := by
    have hd_m := (hasDerivAt_consistencyGap_unpolarized (m := ε * u) (m₀ := m₀) hε hT
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩).differentiableAt
    have hd_u : HasDerivAt (fun u' ↦ ε * u') ε u := by simpa using (hasDerivAt_id u).const_mul ε
    simpa [Function.comp_def, mul_comm] using (hd_m.hasDerivAt.comp u hd_u).deriv
  have hden : HasDerivAt (fun u' ↦ ((1 + r) ^ 2 - r ^ 2 * u' ^ 2) ^ 2)
      (-4 * r ^ 2 * u * ((1 + r) ^ 2 - r ^ 2 * u ^ 2)) u := by
    have hsq_u : HasDerivAt (fun u' : ℝ ↦ u' ^ 2) (2 * u) u := by
      simpa using hasDerivAt_sq_fun (hasDerivAt_id u)
    convert hasDerivAt_sq_fun
      ((hasDerivAt_const u ((1 + r) ^ 2)).sub (hsq_u.const_mul (r ^ 2))) using 1; simp; ring
  have hderiv_eq : deriv (fun u' ↦ consistencyGap (ε * u') ε T m₀) u =
      (unpolarizedPolyUDeriv u ε r m₀ * ((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2 -
        unpolarizedPolyU u ε r m₀ * (-4 * r ^ 2 * u * ((1 + r) ^ 2 - r ^ 2 * u ^ 2))) /
        (((1 + r) ^ 2 - r ^ 2 * u ^ 2) ^ 2) ^ 2 := by
    rw [← ((hasDerivAt_unpolarizedPolyU u ε r m₀).div hden hd_pos.ne').deriv]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with u' hu'
    exact consistencyGap_mul_eq_polyU hε hT hu'
  constructor
  · rintro ⟨h0, h1⟩; have hU0 := hval.mp h0; refine ⟨hU0, ?_⟩
    have hq0 : deriv (fun u' ↦ consistencyGap (ε * u') ε T m₀) u = 0 := by rw [hchain, h1, mul_zero]
    rw [hderiv_eq, hU0, zero_mul, sub_zero, div_eq_zero_iff] at hq0
    exact (mul_eq_zero.mp (hq0.resolve_right (pow_ne_zero 2 hd_pos.ne'))).resolve_right hd_pos.ne'
  · rintro ⟨hU0, hUd0⟩; refine ⟨hval.mpr hU0, ?_⟩
    have hq0 : deriv (fun u' ↦ consistencyGap (ε * u') ε T m₀) u = 0 := by
      rw [hderiv_eq, hU0, hUd0]; simp
    exact (mul_eq_zero.mp (hchain ▸ hq0)).resolve_left hε.ne'

/-- Exact bijection between interior tangencies $(m, T) \in (0, \epsilon) \times (0, +\infty)$ of
$F(\cdot, \epsilon, T, m_0)$ and roots $s = (\epsilon T)^2 > m_0 / (4\epsilon)$ of
$V(s, \epsilon, m_0) = 0$ when $m_0 > 0$. -/
theorem consistencyGap_tangent_iff_unpolarizedAuxV {m ε T m₀ : ℝ} (hm₀ : 0 < m₀) (hε : 0 < ε)
    (hT : 0 < T) :
    (m ∈ Ioo 0 ε ∧ consistencyGap m ε T m₀ = 0 ∧
      deriv (fun m' ↦ consistencyGap m' ε T m₀) m = 0) ↔
    (m₀ / (4 * ε) < (ε * T) ^ 2 ∧ unpolarizedAuxV ((ε * T) ^ 2) ε m₀ = 0 ∧
      m = ε * (m₀ / (4 * ε * (ε * T) ^ 2)) ^ (1 / 3 : ℝ)) := by
  set r : ℝ := ε * T
  have hr : 0 < r := mul_pos hε hT; have h4er : 0 < 4 * ε * r ^ 2 := by positivity
  have hsqrt : Real.sqrt (r ^ 2) = r := Real.sqrt_sq hr.le
  constructor
  · rintro ⟨hm, h0, h1⟩; set u : ℝ := m / ε
    have hu : u ∈ Ioo 0 1 := ⟨div_pos hm.1 hε, (div_lt_one hε).mpr hm.2⟩
    have hm_eq : m = ε * u := (mul_div_cancel₀ m hε.ne').symm
    rw [hm_eq] at h0 h1
    obtain ⟨hU0, hUd0⟩ := (consistencyGap_tangent_iff_polyU hε hT hu).mp ⟨h0, h1⟩
    have hid := unpolarizedPolyU_eq_mul_deriv_add u ε r m₀
    rw [hU0, hUd0, mul_zero, zero_add] at hid
    have hcubic : m₀ - 4 * ε * r ^ 2 * u ^ 3 = 0 :=
      (mul_eq_zero.mp hid.symm).resolve_right (by simpa [mul_comm] using polyU_den_ne hr hu)
    have hu3 : u ^ 3 = m₀ / (4 * ε * r ^ 2) := by
      rw [← show 4 * ε * r ^ 2 * u ^ 3 = m₀ by linarith]; field_simp
    have hu_eq : u = (m₀ / (4 * ε * r ^ 2)) ^ (1 / 3 : ℝ) := by
      rw [← hu3, ← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]; norm_num
    have hs_gt : m₀ / (4 * ε) < r ^ 2 := by
      have hu3_lt : m₀ / (4 * ε * r ^ 2) < 1 := by rw [← hu3]; nlinarith [hu.1, hu.2, sq_nonneg u]
      rw [div_lt_iff₀' (by positivity)]; linarith [(div_lt_one h4er).mp hu3_lt]
    refine ⟨hs_gt, ?_, by rw [hm_eq, hu_eq]⟩
    rw [← unpolarizedPolyUDeriv_eq_unpolarizedAuxV hm₀.le hε (pow_pos hr 2), hsqrt, ← hu_eq]
    exact hUd0
  · rintro ⟨hs_gt, hV0, hm_eq⟩; set u : ℝ := (m₀ / (4 * ε * r ^ 2)) ^ (1 / 3 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
    have hu3 : u ^ 3 = m₀ / (4 * ε * r ^ 2) := by
      simp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hu_lt : u < 1 := by
      have : u ^ 3 < 1 := by
        rw [hu3]; exact (div_lt_one h4er).mpr ((div_lt_iff₀' (by positivity)).mp hs_gt)
      nlinarith [sq_nonneg u]
    have hUd0 : unpolarizedPolyUDeriv u ε r m₀ = 0 := by
      rw [← hsqrt, unpolarizedPolyUDeriv_eq_unpolarizedAuxV hm₀.le hε (pow_pos hr 2)]; exact hV0
    have hU0 : unpolarizedPolyU u ε r m₀ = 0 := by
      rw [unpolarizedPolyU_eq_mul_deriv_add, hUd0,
        show m₀ - 4 * ε * r ^ 2 * u ^ 3 = 0 by rw [hu3]; field_simp; ring]; ring
    obtain ⟨hg0, hg1⟩ := (consistencyGap_tangent_iff_polyU hε hT ⟨hu_pos, hu_lt⟩).mpr ⟨hU0, hUd0⟩
    rw [hm_eq]; exact ⟨⟨mul_pos hε hu_pos, by nlinarith⟩, hg0, hg1⟩

/-- When $m_0 = 0$ and $\epsilon > 0$, $F(\cdot, \epsilon, T, 0)$ has no interior tangency in
$(0, \epsilon) \times (0, +\infty)$. -/
theorem not_consistencyGap_tangent_zero_m₀ {m ε T : ℝ} (hε : 0 < ε) (hm : m ∈ Ioo 0 ε)
    (hT : 0 < T) :
    ¬(consistencyGap m ε T 0 = 0 ∧ deriv (fun m' ↦ consistencyGap m' ε T 0) m = 0) := by
  rintro ⟨h0, h1⟩; set u : ℝ := m / ε
  have hu : u ∈ Ioo 0 1 := ⟨div_pos hm.1 hε, (div_lt_one hε).mpr hm.2⟩
  have hm_eq : m = ε * u := (mul_div_cancel₀ m hε.ne').symm; rw [hm_eq] at h0 h1
  obtain ⟨hU0, hUd0⟩ := (consistencyGap_tangent_iff_polyU hε hT hu).mp ⟨h0, h1⟩
  have hid := unpolarizedPolyU_eq_mul_deriv_add u ε (ε * T) 0
  rw [hU0, hUd0, mul_zero, zero_add] at hid
  have hcubic : 0 - 4 * ε * (ε * T) ^ 2 * u ^ 3 = 0 :=
    (mul_eq_zero.mp hid.symm).resolve_right
      (by simpa [mul_comm] using polyU_den_ne (mul_pos hε hT) hu)
  have : 0 < 4 * ε * (ε * T) ^ 2 * u ^ 3 := by have := hu.1; positivity
  linarith

/-- Simplified formula for $V(s, \epsilon, 0)$ when $s \ge 0$. -/
theorem unpolarizedAuxV_zero_m₀ {s ε : ℝ} (hs : 0 ≤ s) :
    unpolarizedAuxV s ε 0 = 2 * Real.sqrt s * (1 + Real.sqrt s) - ε * (1 + Real.sqrt s) ^ 4 := by
  set r : ℝ := Real.sqrt s; have hr2 : r ^ 2 = s := Real.sq_sqrt hs
  rw [unpolarizedAuxV_def]
  simp only [mul_zero, zero_div, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0),
    Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  change r / 8 * (16 + r * (16 + 0)) + ε / 2 * (1 + r) ^ 2 * (-2 - 4 * r + s * (-2 + 0)) = _
  rw [← hr2]; ring

/-- When $m_0 = 0$, roots $s = (\epsilon T)^2 > 0$ of $V(s, \epsilon, 0) = 0$ correspond to
boundary tangencies $\partial_m F(0, \epsilon, T, 0) = 0$. -/
theorem unpolarizedAuxV_zero_m₀_eq_zero_iff_deriv {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    unpolarizedAuxV ((ε * T) ^ 2) ε 0 = 0 ↔
      deriv (fun m' ↦ consistencyGap m' ε T 0) 0 = 0 := by
  have hd0 := hasDerivAt_consistencyGap_unpolarized (m := 0) (m₀ := 0) hε hT ⟨by linarith, hε⟩
  rw [hd0.deriv, unpolarizedAuxV_zero_m₀ (sq_nonneg _), Real.sqrt_sq (by positivity),
    unpolarizedPhiDeriv_apply]
  have hf1 : 0 < 1 + ε * T := (by positivity); have hf2 : 0 < (1 + ε * T) ^ 3 := by positivity
  rw [show 2 * (ε * T) * (1 + ε * T) - ε * (1 + ε * T) ^ 4 =
      (1 + ε * T) * ε * (2 * T - (1 + ε * T) ^ 3) by ring,
    show T / (1 + ε * T) ^ 3 *
      ((2 * (1 + 3 * (T / (1 + ε * T) * 0) ^ 2) +
        2 * 0 * (T / (1 + ε * T) * 0) * (3 + (T / (1 + ε * T) * 0) ^ 2)) /
        (1 - (T / (1 + ε * T) * 0) ^ 2) ^ 3) - 1 =
      (2 * T - (1 + ε * T) ^ 3) / (1 + ε * T) ^ 3 by field_simp; ring, div_eq_zero_iff]
  exact ⟨fun h ↦ Or.inl ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hf1.ne' hε.ne')),
    fun h ↦ by rw [h.resolve_right hf2.ne', mul_zero]⟩

/-! ### Section 3: Strict concavity of $s \mapsto V(s, \epsilon, m_0)$ -/

private noncomputable def auxK (ε m₀ : ℝ) : ℝ := (2 * m₀ / ε) ^ (1 / 3 : ℝ)

private lemma rpow_nat_mul {x p : ℝ} (hx : 0 ≤ x) (n : ℕ) : (x ^ p) ^ n = x ^ (p * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

private lemma auxK_cubed {ε m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε : 0 < ε) :
    auxK ε m₀ ^ 3 = 2 * m₀ / ε := by
  simp only [auxK]; rw [rpow_nat_mul (by positivity) 3]; norm_num

private lemma lt_of_pow_three_lt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : a ^ 3 < b ^ 3) :
    a < b := by
  have hpos : 0 < b ^ 2 + b * a + a ^ 2 := by positivity
  linarith [pos_of_mul_pos_left (show 0 < (b - a) * (b ^ 2 + b * a + a ^ 2) by
    linarith [show (b - a) * (b ^ 2 + b * a + a ^ 2) = b ^ 3 - a ^ 3 by ring]) hpos.le]

private lemma unpolarizedAuxV_eq_rpow_sum {s ε m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε : 0 < ε) (hs : 0 < s) :
    unpolarizedAuxV s ε m₀ =
      2 * s ^ (1 / 2 : ℝ) + 2 * s + (3 / 8) * m₀ * auxK ε m₀ * s ^ (2 / 3 : ℝ) -
      ε - 4 * ε * s ^ (1 / 2 : ℝ) - 6 * ε * s - 4 * ε * s ^ (3 / 2 : ℝ) - ε * s ^ 2 +
      (3 / 2) * ε * auxK ε m₀ ^ 2 * s ^ (1 / 3 : ℝ) +
      3 * ε * auxK ε m₀ ^ 2 * s ^ (5 / 6 : ℝ) +
      (3 / 2) * ε * auxK ε m₀ ^ 2 * s ^ (4 / 3 : ℝ) := by
  set z : ℝ := s ^ (1 / 6 : ℝ); have hz_pos : 0 < z := Real.rpow_pos_of_pos hs _
  have hpow (p : ℝ) (n : ℤ) (hpn : p = (n : ℝ) * (1 / 6)) : s ^ p = z ^ n := by
    rw [hpn, mul_comm, Real.rpow_mul hs.le, Real.rpow_intCast]
  have hz6 : s = z ^ 6 := by simpa [Real.rpow_one] using hpow 1 6 (by norm_num)
  have hsqrt : Real.sqrt s = z ^ 3 := by
    rw [Real.sqrt_eq_rpow]; simpa using hpow (1 / 2) 3 (by norm_num)
  have h13 : (2 * m₀ / (ε * s)) ^ (1 / 3 : ℝ) = auxK ε m₀ * z ^ (-2 : ℤ) := by
    rw [show 2 * m₀ / (ε * s) = (2 * m₀ / ε) * s⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hs.le), Real.inv_rpow hs.le,
      ← Real.rpow_neg hs.le, hpow (-(1 / 3)) (-2) (by norm_num)]; rfl
  have h23 : (2 * m₀ / (ε * s)) ^ (2 / 3 : ℝ) = auxK ε m₀ ^ 2 * z ^ (-4 : ℤ) := by
    have hk2 : (2 * m₀ / ε) ^ (2 / 3 : ℝ) = auxK ε m₀ ^ 2 := by
      simp only [auxK]; rw [rpow_nat_mul (by positivity) 2]; norm_num
    rw [show 2 * m₀ / (ε * s) = (2 * m₀ / ε) * s⁻¹ by ring,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hs.le), hk2, Real.inv_rpow hs.le,
      ← Real.rpow_neg hs.le, hpow (-(2 / 3)) (-4) (by norm_num)]
  rw [unpolarizedAuxV_def, hsqrt, h13, h23, hpow (1 / 2) 3 (by norm_num),
    hpow (2 / 3) 4 (by norm_num), hpow (3 / 2) 9 (by norm_num), hpow (1 / 3) 2 (by norm_num),
    hpow (5 / 6) 5 (by norm_num), hpow (4 / 3) 8 (by norm_num), hz6]
  have hz_ne : z ≠ 0 := hz_pos.ne'
  simp only [zpow_neg, zpow_ofNat]; field_simp; ring

private noncomputable def unpolarizedAuxVDeriv (s ε m₀ : ℝ) : ℝ :=
  s ^ (-1 / 2 : ℝ) + 2 + (1 / 4) * m₀ * auxK ε m₀ * s ^ (-1 / 3 : ℝ) -
  2 * ε * s ^ (-1 / 2 : ℝ) - 6 * ε - 6 * ε * s ^ (1 / 2 : ℝ) - 2 * ε * s +
  (1 / 2) * ε * auxK ε m₀ ^ 2 * s ^ (-2 / 3 : ℝ) +
  (5 / 2) * ε * auxK ε m₀ ^ 2 * s ^ (-1 / 6 : ℝ) + 2 * ε * auxK ε m₀ ^ 2 * s ^ (1 / 3 : ℝ)

private noncomputable def unpolarizedAuxVDeriv2 (s ε m₀ : ℝ) : ℝ :=
  -(1 / 2) * s ^ (-3 / 2 : ℝ) - (1 / 12) * m₀ * auxK ε m₀ * s ^ (-4 / 3 : ℝ) +
  ε * s ^ (-3 / 2 : ℝ) - 3 * ε * s ^ (-1 / 2 : ℝ) - 2 * ε -
  (1 / 3) * ε * auxK ε m₀ ^ 2 * s ^ (-5 / 3 : ℝ) -
  (5 / 12) * ε * auxK ε m₀ ^ 2 * s ^ (-7 / 6 : ℝ) + (2 / 3) * ε * auxK ε m₀ ^ 2 * s ^ (-2 / 3 : ℝ)

private lemma hasDerivAt_unpolarizedAuxV {s ε m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε : 0 < ε) (hs : 0 < s) :
    HasDerivAt (fun s' ↦ unpolarizedAuxV s' ε m₀) (unpolarizedAuxVDeriv s ε m₀) s := by
  have hd (p : ℝ) : HasDerivAt (fun s' : ℝ ↦ s' ^ p) (p * s ^ (p - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have h8 : HasDerivAt (fun s' : ℝ ↦ ε * s' ^ 2) (2 * ε * s) s := by
    convert (hasDerivAt_sq_fun (hasDerivAt_id s)).const_mul ε using 1; · ext s'; simp
    · simp; ring
  have hall := (((((((((((hd (1 / 2)).const_mul 2).add ((hasDerivAt_id s).const_mul 2)).add
    ((hd (2 / 3)).const_mul ((3 / 8) * m₀ * auxK ε m₀))).sub (hasDerivAt_const s ε)).sub
    ((hd (1 / 2)).const_mul (4 * ε))).sub ((hasDerivAt_id s).const_mul (6 * ε))).sub
    ((hd (3 / 2)).const_mul (4 * ε))).sub h8).add
    ((hd (1 / 3)).const_mul ((3 / 2) * ε * auxK ε m₀ ^ 2))).add
    ((hd (5 / 6)).const_mul (3 * ε * auxK ε m₀ ^ 2))).add
    ((hd (4 / 3)).const_mul ((3 / 2) * ε * auxK ε m₀ ^ 2))
  refine (hall.congr_of_eventuallyEq ?_).congr_deriv
    (by simp only [unpolarizedAuxVDeriv]; norm_num; ring)
  filter_upwards [Ioi_mem_nhds hs] with s' hs'
  simp only [Pi.add_apply, Pi.sub_apply, id_eq]; rw [← unpolarizedAuxV_eq_rpow_sum hm₀ hε hs']

private lemma hasDerivAt_unpolarizedAuxVDeriv {s ε m₀ : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s' ↦ unpolarizedAuxVDeriv s' ε m₀) (unpolarizedAuxVDeriv2 s ε m₀) s := by
  have hd (p : ℝ) : HasDerivAt (fun s' : ℝ ↦ s' ^ p) (p * s ^ (p - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have hall := (((((((((hd (-1 / 2)).add (hasDerivAt_const s (2 : ℝ))).add
    ((hd (-1 / 3)).const_mul ((1 / 4) * m₀ * auxK ε m₀))).sub
    ((hd (-1 / 2)).const_mul (2 * ε))).sub (hasDerivAt_const s (6 * ε))).sub
    ((hd (1 / 2)).const_mul (6 * ε))).sub ((hasDerivAt_id s).const_mul (2 * ε))).add
    ((hd (-2 / 3)).const_mul ((1 / 2) * ε * auxK ε m₀ ^ 2))).add
    ((hd (-1 / 6)).const_mul ((5 / 2) * ε * auxK ε m₀ ^ 2))).add
    ((hd (1 / 3)).const_mul (2 * ε * auxK ε m₀ ^ 2))
  exact hall.congr_deriv (by simp only [unpolarizedAuxVDeriv2]; norm_num; ring)

private lemma neg_twelve_mul_unpolarizedAuxVDeriv2 {s ε m₀ : ℝ} (hs : 0 < s) :
    -12 * s ^ (3 / 2 : ℝ) * unpolarizedAuxVDeriv2 s ε m₀ =
      6 + m₀ * auxK ε m₀ * s ^ (1 / 6 : ℝ) +
        ε * (-12 + 4 * auxK ε m₀ ^ 2 * s ^ (-1 / 6 : ℝ) + 36 * s +
          5 * auxK ε m₀ ^ 2 * s ^ (1 / 3 : ℝ) + 24 * s ^ (3 / 2 : ℝ) -
          8 * auxK ε m₀ ^ 2 * s ^ (5 / 6 : ℝ)) := by
  set z : ℝ := s ^ (1 / 6 : ℝ); have hz_ne : z ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hpow (p : ℝ) (n : ℤ) (hpn : p = (n : ℝ) * (1 / 6)) : s ^ p = z ^ n := by
    rw [hpn, mul_comm, Real.rpow_mul hs.le, Real.rpow_intCast]
  simp only [unpolarizedAuxVDeriv2]
  rw [hpow (3 / 2) 9 (by norm_num), hpow (-3 / 2) (-9) (by norm_num),
    hpow (-4 / 3) (-8) (by norm_num), hpow (-1 / 2) (-3) (by norm_num),
    hpow (-5 / 3) (-10) (by norm_num), hpow (-7 / 6) (-7) (by norm_num),
    hpow (-2 / 3) (-4) (by norm_num), hpow (-1 / 6) (-1) (by norm_num),
    hpow (1 / 3) 2 (by norm_num), hpow (5 / 6) 5 (by norm_num),
    show s = z ^ (6 : ℤ) by simpa [Real.rpow_one] using hpow 1 6 (by norm_num)]
  simp only [zpow_neg, zpow_ofNat]; field_simp; ring

private lemma unpolarizedAuxVDeriv2_neg {s ε m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε_lo : m₀ < ε)
    (hε_hi : ε ≤ (1 + m₀) / 2) (hs : m₀ / (4 * ε) < s) :
    unpolarizedAuxVDeriv2 s ε m₀ < 0 := by
  have hε : 0 < ε := lt_of_le_of_lt hm₀ hε_lo
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs
  suffices hpos : 0 < -12 * s ^ (3 / 2 : ℝ) * unpolarizedAuxVDeriv2 s ε m₀ by
    nlinarith only [hpos, show 0 < 12 * s ^ (3 / 2 : ℝ) by positivity]
  rw [neg_twelve_mul_unpolarizedAuxVDeriv2 hs_pos]
  rcases eq_or_lt_of_le hm₀ with rfl | hm₀_pos
  · simp only [auxK, mul_zero, zero_div, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0), zero_mul]
    nlinarith only [show 0 ≤ 6 - 12 * ε by linarith,
      show 0 < 36 * s + 24 * s ^ (3 / 2 : ℝ) by positivity, hε]
  · set k : ℝ := auxK ε m₀; set z : ℝ := s ^ (1 / 6 : ℝ)
    have hk_pos : 0 < k := Real.rpow_pos_of_pos (by positivity) _
    have hz_pos : 0 < z := Real.rpow_pos_of_pos hs_pos _
    have hk3 : k ^ 3 = 2 * m₀ / ε := auxK_cubed hm₀ hε
    have hpow (p : ℝ) (n : ℕ) (hpn : p = (n : ℝ) * (1 / 6)) : s ^ p = z ^ n := by
      rw [hpn, mul_comm, Real.rpow_mul hs_pos.le, Real.rpow_natCast]
    have hz6 : z ^ 6 = s := by simpa [Real.rpow_one] using (hpow 1 6 (by norm_num)).symm
    have hzk : k < 2 * z ^ 2 := lt_of_pow_three_lt hk_pos.le (by positivity) (by
      have h2 : k ^ 3 < 8 * s := by
        rw [hk3, div_lt_iff₀ hε]; linarith [(div_lt_iff₀' (by positivity)).mp hs]
      linarith [show (2 * z ^ 2) ^ 3 = 8 * z ^ 6 by ring, hz6])
    have hk3_lo : 4 * m₀ ≤ (1 + m₀) * k ^ 3 := (div_le_iff₀' (by positivity)).mp (by
      rw [hk3, div_le_div_iff₀ (by positivity) hε]; nlinarith only [hε_hi, hm₀_pos])
    have hk3_hi : k ^ 3 < 2 := by rw [hk3, div_lt_iff₀ hε]; linarith
    suffices hz_mul : 0 < 6 * z + m₀ * k * z ^ 2 + ε * (-12 * z + 4 * k ^ 2 + 36 * z ^ 7 +
        5 * k ^ 2 * z ^ 3 + 24 * z ^ 10 - 8 * k ^ 2 * z ^ 6) by
      rw [hpow (1 / 3) 2 (by norm_num), hpow (5 / 6) 5 (by norm_num),
        hpow (3 / 2) 9 (by norm_num),
        show s ^ (-1 / 6 : ℝ) = z⁻¹ by rw [show (-1 / 6 : ℝ) = -(1 / 6) by norm_num,
          Real.rpow_neg hs_pos.le], ← hz6]
      refine pos_of_mul_pos_right (a := z) ?_ hz_pos.le
      have hz_ne : z ≠ 0 := hz_pos.ne'
      convert hz_mul using 1; field_simp
    set B : ℝ := -12 * z + 4 * k ^ 2 + 36 * z ^ 7 + 5 * k ^ 2 * z ^ 3 +
      24 * z ^ 10 - 8 * k ^ 2 * z ^ 6
    by_cases hB : 0 ≤ B
    · linarith [show 0 < 6 * z + m₀ * k * z ^ 2 by positivity, mul_nonneg hε.le hB]
    · push Not at hB
      have h5k : 5 * m₀ * z < ((1 + m₀) / 2) * (5 * k ^ 2 * z ^ 3) := by
        have h1 : k ^ 3 * z < 2 * k ^ 2 * z ^ 3 := by
          linarith [mul_lt_mul_of_pos_left hzk (by positivity : 0 < k ^ 2 * z),
            show k ^ 3 * z = k ^ 2 * z * k by ring,
            show 2 * k ^ 2 * z ^ 3 = k ^ 2 * z * (2 * z ^ 2) by ring]
        linarith [mul_le_mul_of_nonneg_right hk3_lo (by positivity : 0 ≤ 5 * z),
          mul_lt_mul_of_pos_left h1 (by positivity : 0 < 1 + m₀)]
      have hQ : m₀ * k * z ^ 2 - m₀ * z +
          (1 + m₀) * (2 * k ^ 2 + 18 * z ^ 7 + 12 * z ^ 10 - 4 * k ^ 2 * z ^ 6) <
          6 * z + m₀ * k * z ^ 2 + ε * B := by
        have := mul_le_mul_of_nonpos_right hε_hi hB.le; simp only [B] at this ⊢; linarith
      have h1m : 0 < 1 + m₀ := by positivity
      have hmkz : 0 ≤ m₀ * k * z ^ 2 := by positivity
      by_cases hz6_le : z ^ 6 ≤ 1 / 4
      · have hz_lt1 : z < 1 := by
          by_contra hge; push Not at hge; have h2 : 1 ≤ z ^ 2 := by nlinarith only [hge]
          nlinarith only [h2, show 1 ≤ z ^ 4 by nlinarith only [h2], hz6_le]
        have hk2_lo : 2 * m₀ < (1 + m₀) * k ^ 2 := by
          have hk_lt2 : k < 2 := lt_of_pow_three_lt hk_pos.le (by norm_num) (by linarith)
          linarith [mul_lt_mul_of_pos_left hk_lt2 (by positivity : 0 < (1 + m₀) * k ^ 2),
            show (1 + m₀) * k ^ 3 = ((1 + m₀) * k ^ 2) * k by ring]
        have hbr : k ^ 2 ≤ 2 * k ^ 2 + 18 * z ^ 7 + 12 * z ^ 10 - 4 * k ^ 2 * z ^ 6 := by
          linarith [show 0 ≤ 18 * z ^ 7 + 12 * z ^ 10 by positivity,
            mul_le_mul_of_nonneg_left hz6_le (by positivity : 0 ≤ 4 * k ^ 2)]
        linarith [mul_le_mul_of_nonneg_left hbr h1m.le,
          show m₀ * z < 2 * m₀ by nlinarith only [hm₀_pos, hz_lt1]]
      · push Not at hz6_le
        have hk_lt : k < 13 / 10 := lt_of_pow_three_lt hk_pos.le (by norm_num) (by linarith)
        have hz_gt : 3 / 4 < z := by
          by_contra hle; push Not at hle
          have h2 : z ^ 2 ≤ (3 / 4) ^ 2 := by nlinarith only [hle, hz_pos]
          nlinarith only [h2, show z ^ 4 ≤ (3 / 4) ^ 4 by nlinarith only [h2], hz6_le]
        have hbr2 : 10 * z ^ 6 < 2 * k ^ 2 + 18 * z ^ 7 + 12 * z ^ 10 - 4 * k ^ 2 * z ^ 6 := by
          have hz2' : (3 / 4 : ℝ) ^ 2 < z ^ 2 := by nlinarith only [hz_gt]
          have hpoly := mul_lt_mul_of_pos_left (show 10 < 18 * z + 12 * z ^ 4 - 4 * k ^ 2 by
            nlinarith only [hk_lt, hk_pos, hz_gt, hz2']) (pow_pos hz_pos 6)
          linarith [show 0 < 2 * k ^ 2 by positivity,
            show 18 * z ^ 7 + 12 * z ^ 10 - 4 * k ^ 2 * z ^ 6 =
              z ^ 6 * (18 * z + 12 * z ^ 4 - 4 * k ^ 2) by ring]
        have hm₀_lt1 : m₀ < 1 := by linarith
        have hmz : m₀ * z < 10 * z ^ 6 := by
          by_cases hz1 : z ≤ 1
          · linarith [mul_le_mul hm₀_lt1.le hz1 hz_pos.le zero_le_one]
          · push Not at hz1; have h2 : 1 < z ^ 2 := by nlinarith only [hz1]
            have h6 : z < z ^ 6 := by
              nlinarith only [hz1, h2, show 1 < z ^ 4 by nlinarith only [h2]]
            linarith [mul_le_mul_of_nonneg_right hm₀_lt1.le hz_pos.le]
        linarith [mul_lt_mul_of_pos_left hbr2 h1m,
          mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + m₀)
            (by positivity : 0 ≤ 10 * z ^ 6)]

/-- Strict concavity of $s \mapsto V(s, \epsilon, m_0)$ on $[m_0 / (4\epsilon), +\infty)$ for
$0 \le m_0 < \epsilon \le (1 + m_0) / 2$ (Claim on line 1185). -/
theorem strictConcaveOn_unpolarizedAuxV {ε m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε_lo : m₀ < ε)
    (hε_hi : ε ≤ (1 + m₀) / 2) :
    StrictConcaveOn ℝ (Ici (m₀ / (4 * ε))) (fun s ↦ unpolarizedAuxV s ε m₀) := by
  have hε : 0 < ε := lt_of_le_of_lt hm₀ hε_lo
  set a : ℝ := m₀ / (4 * ε)
  have hcont_v : ContinuousOn (fun s ↦ unpolarizedAuxV s ε m₀) (Ici a) := by
    rcases eq_or_lt_of_le hm₀ with rfl | hm₀_pos
    · rw [show a = 0 by simp [a]]
      exact ContinuousOn.congr (f := fun s ↦ 2 * Real.sqrt s * (1 + Real.sqrt s) -
          ε * (1 + Real.sqrt s) ^ 4) (by fun_prop) fun s hs ↦ unpolarizedAuxV_zero_m₀ hs
    · exact fun s hs ↦ (hasDerivAt_unpolarizedAuxV hm₀ hε
        (lt_of_lt_of_le (by positivity) hs)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (fun s ↦ unpolarizedAuxVDeriv s ε m₀) (Ioi a) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi a)
      (fun s hs ↦ (hasDerivAt_unpolarizedAuxVDeriv
        (lt_of_le_of_lt (by positivity) hs)).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ioi] at hs
    rw [(hasDerivAt_unpolarizedAuxVDeriv (lt_of_le_of_lt (by positivity) hs)).deriv]
    exact unpolarizedAuxVDeriv2_neg hm₀ hε_lo hε_hi hs
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici a) hcont_v ?_
  rw [interior_Ici]
  exact hanti.congr fun s hs ↦
    (hasDerivAt_unpolarizedAuxV hm₀ hε (lt_of_le_of_lt (by positivity) hs)).deriv.symm

/-! ### Section 4: Critical thresholds $\epsilon_*^{(2)}$ and $\epsilon_*^{(3)}$ -/

private lemma strictConcaveOn_lt_of_hasDerivAt_zero {a s₀ s : ℝ} {v : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Ici a) v) (ha : a ≤ s₀) (hs : a ≤ s) (hne : s ≠ s₀)
    (hv0 : v s₀ = 0) (hd0 : HasDerivAt v 0 s₀) : v s < 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsl := hconc.lt_slope_of_hasDerivAt hs ha hlt hd0
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hsl; linarith
  · have hsl := hconc.slope_lt_of_hasDerivAt ha hs hgt hd0
    rw [slope_def_field, div_neg_iff] at hsl; have : 0 < s - s₀ := sub_pos.mpr hgt
    rcases hsl with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

private lemma strictConcaveOn_not_zero_between {a r₁ r₂ r₃ : ℝ} {v : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Ici a) v) (hr₁ : a ≤ r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hv₁ : 0 ≤ v r₁) (hv₂ : v r₂ ≤ 0) (hv₃ : 0 ≤ v r₃) : False := by
  set θ : ℝ := (r₃ - r₂) / (r₃ - r₁); set η : ℝ := (r₂ - r₁) / (r₃ - r₁)
  have hd : r₃ - r₁ ≠ 0 := (sub_pos.mpr (lt_trans hr₁₂ hr₂₃)).ne'
  have hθ : 0 < θ := div_pos (sub_pos.mpr hr₂₃) (sub_pos.mpr (lt_trans hr₁₂ hr₂₃))
  have hη : 0 < η := div_pos (sub_pos.mpr hr₁₂) (sub_pos.mpr (lt_trans hr₁₂ hr₂₃))
  have hsc := hconc.2 hr₁ (le_trans hr₁ (lt_trans hr₁₂ hr₂₃).le) (lt_trans hr₁₂ hr₂₃).ne
    hθ hη (by simp only [θ, η]; field_simp; ring)
  rw [show θ • r₁ + η • r₃ = r₂ by simp only [θ, η, smul_eq_mul]; field_simp; ring,
    smul_eq_mul, smul_eq_mul] at hsc
  nlinarith only [hv₁, hv₂, hv₃, hθ, hη, hsc]

private lemma mul_left_eq_of_sq_eq {ε T₁ T₂ : ℝ} (hε : 0 < ε) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hsq : (ε * T₁) ^ 2 = (ε * T₂) ^ 2) : T₁ = T₂ :=
  mul_left_cancel₀ hε.ne' (by nlinarith only [hsq, mul_pos hε hT₁, mul_pos hε hT₂])

private lemma tangent_pair_of_auxV_root {m₀ ε s : ℝ} (hm₀ : 0 < m₀) (hε : 0 < ε)
    (hs_gt : m₀ / (4 * ε) < s) (hs0 : unpolarizedAuxV s ε m₀ = 0) :
    ε * (m₀ / (4 * ε * s)) ^ (1 / 3 : ℝ) ∈ Ioo 0 ε ∧ 0 < Real.sqrt s / ε ∧
      consistencyGap (ε * (m₀ / (4 * ε * s)) ^ (1 / 3 : ℝ)) ε (Real.sqrt s / ε) m₀ = 0 ∧
      deriv (fun m' ↦ consistencyGap m' ε (Real.sqrt s / ε) m₀)
        (ε * (m₀ / (4 * ε * s)) ^ (1 / 3 : ℝ)) = 0 ∧
      (ε * (Real.sqrt s / ε)) ^ 2 = s := by
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs_gt
  have hT_pos : 0 < Real.sqrt s / ε := by positivity
  have hs_eq : (ε * (Real.sqrt s / ε)) ^ 2 = s := by
    rw [mul_div_cancel₀ _ hε.ne', Real.sq_sqrt hs_pos.le]
  have hsol := (consistencyGap_tangent_iff_unpolarizedAuxV hm₀ hε hT_pos).mpr
    ⟨hs_eq.symm ▸ hs_gt, hs_eq.symm ▸ hs0, by rw [hs_eq]⟩
  exact ⟨hsol.1, hT_pos, hsol.2.1, hsol.2.2, hs_eq⟩

/-- Asymptotic divergence $V(s, \epsilon, m_0) \to -\infty$ as $s \to +\infty$ for
$m_0 \ge 0$ and $\epsilon > 0$ (line 1225). -/
theorem tendsto_unpolarizedAuxV_atTop {ε m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε : 0 < ε) :
    Tendsto (fun s ↦ unpolarizedAuxV s ε m₀) atTop atBot := by
  set k : ℝ := auxK ε m₀; set C : ℝ := 4 + (3 / 8) * m₀ * k + 6 * ε * k ^ 2
  have hk0 : 0 ≤ k := Real.rpow_nonneg (by positivity) _; have hC0 : 0 < C := by positivity
  have hdom : ∀ᶠ s in atTop, unpolarizedAuxV s ε m₀ ≤ -(ε / 2) * s ^ 2 := by
    filter_upwards [eventually_ge_atTop (max 1 ((2 * C / ε) ^ 2))] with s hsR
    have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hsR
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hle (p : ℝ) (hp : p ≤ 3 / 2) : s ^ p ≤ s ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs1 hp
    have hCs : C * s ^ (3 / 2 : ℝ) ≤ (ε / 2) * s ^ 2 := by
      have h2C : 2 * C ≤ ε * s ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        have hsq : 2 * C / ε ≤ Real.sqrt s := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C / ε)]
          exact Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hsR)
        linarith [(div_le_iff₀ hε).mp hsq]
      have hprod : s ^ (1 / 2 : ℝ) * s ^ (3 / 2 : ℝ) = s ^ 2 := by
        rw [← Real.rpow_add hs_pos]; norm_num
      linarith [mul_le_mul_of_nonneg_right h2C (Real.rpow_nonneg hs_pos.le (3 / 2 : ℝ)),
        show ε * s ^ (1 / 2 : ℝ) * s ^ (3 / 2 : ℝ) = ε * s ^ 2 by rw [mul_assoc, hprod]]
    rw [unpolarizedAuxV_eq_rpow_sum hm₀ hε hs_pos]
    have h_m0k : 0 ≤ (3 / 8) * m₀ * k := by positivity
    have h_ek2 : 0 ≤ ε * k ^ 2 := by positivity
    simp only [C] at hCs
    linarith [show 0 ≤ ε + 4 * ε * s ^ (1 / 2 : ℝ) + 6 * ε * s + 4 * ε * s ^ (3 / 2 : ℝ) by
        positivity,
      show s ≤ s ^ (3 / 2 : ℝ) by simpa [Real.rpow_one] using hle 1 (by norm_num),
      hle (1 / 2) (by norm_num),
      mul_le_mul_of_nonneg_left (hle (2 / 3) (by norm_num)) h_m0k,
      mul_le_mul_of_nonneg_left (hle (1 / 3) (by norm_num)) h_ek2,
      mul_le_mul_of_nonneg_left (hle (5 / 6) (by norm_num)) h_ek2,
      mul_le_mul_of_nonneg_left (hle (4 / 3) (by norm_num)) h_ek2]
  exact tendsto_atBot_mono' atTop hdom (Tendsto.const_mul_atTop_of_neg (by linarith : -(ε / 2) < 0)
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))

/-- Boundary value $V(m_0 / (4\epsilon), \epsilon, m_0)$ for $m_0, \epsilon > 0$ (line 1233, with
the printed $e$ corrected to $2$). -/
theorem unpolarizedAuxV_boundary_eq {ε m₀ : ℝ} (hm₀ : 0 < m₀) (hε : 0 < ε) :
    unpolarizedAuxV (m₀ / (4 * ε)) ε m₀ =
      m₀ * (1 + m₀) / (2 * ε) + (1 + m₀) * Real.sqrt (m₀ / ε) -
        ε * (1 + 2 * Real.sqrt (m₀ / ε)) := by
  set x : ℝ := Real.sqrt (m₀ / ε); have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have hm_eq : m₀ = ε * x ^ 2 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  have hs_eq : m₀ / (4 * ε) = (x / 2) ^ 2 := by rw [hm_eq]; field_simp; ring
  have hsqrt : Real.sqrt (m₀ / (4 * ε)) = x / 2 := by rw [hs_eq, Real.sqrt_sq (by positivity)]
  have harg : 2 * m₀ / (ε * (m₀ / (4 * ε))) = 2 ^ 3 := by rw [hm_eq]; field_simp; ring
  have h13 : (2 * m₀ / (ε * (m₀ / (4 * ε)))) ^ (1 / 3 : ℝ) = 2 := by
    rw [harg, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have h23 : (2 * m₀ / (ε * (m₀ / (4 * ε)))) ^ (2 / 3 : ℝ) = 4 := by
    rw [harg, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [unpolarizedAuxV_def, hsqrt, h13, h23, hs_eq, hm_eq]; field_simp; ring

private lemma boundaryAuxV_strictAntiOn {m₀ : ℝ} (hm₀ : 0 < m₀) :
    StrictAntiOn (fun ε ↦ unpolarizedAuxV (m₀ / (4 * ε)) ε m₀) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have hε₁_pos : 0 < ε₁ := hε₁; have hε₂_pos : 0 < ε₂ := hε₂
  dsimp only; rw [unpolarizedAuxV_boundary_eq hm₀ hε₁_pos, unpolarizedAuxV_boundary_eq hm₀ hε₂_pos]
  have h1 : m₀ * (1 + m₀) / (2 * ε₂) < m₀ * (1 + m₀) / (2 * ε₁) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  have h2 : Real.sqrt (m₀ / ε₂) < Real.sqrt (m₀ / ε₁) :=
    Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left hm₀ hε₁_pos hlt)
  have hsq (x : ℝ) (hx : 0 < x) : x * Real.sqrt (m₀ / x) = Real.sqrt (m₀ * x) := by
    calc x * Real.sqrt (m₀ / x)
        = Real.sqrt (x ^ 2) * Real.sqrt (m₀ / x) := by rw [Real.sqrt_sq hx.le]
      _ = Real.sqrt (x ^ 2 * (m₀ / x)) := (Real.sqrt_mul (sq_nonneg x) _).symm
      _ = Real.sqrt (m₀ * x) := by congr 1; field_simp
  have h3 : ε₁ * Real.sqrt (m₀ / ε₁) < ε₂ * Real.sqrt (m₀ / ε₂) := by
    rw [hsq ε₁ hε₁_pos, hsq ε₂ hε₂_pos]
    exact Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hlt hm₀)
  nlinarith

private lemma boundaryAuxV_at_mid {m₀ : ℝ} (hm₀ : 0 < m₀) :
    unpolarizedAuxV (m₀ / (4 * ((1 + m₀) / 2))) ((1 + m₀) / 2) m₀ = -(1 - m₀) / 2 := by
  rw [unpolarizedAuxV_boundary_eq hm₀ (by linarith)]; field_simp; ring

private lemma existsUnique_root_strictAntiOn {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b))
    (ha : 0 < f a) (hb : f b < 0) : ∃! x ∈ Ioo a b, f x = 0 := by
  obtain ⟨x, hx_icc, hx0⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  refine ⟨x, ⟨⟨lt_of_le_of_ne hx_icc.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hx_icc.2 (fun h ↦ by subst h; linarith)⟩, hx0⟩, fun y ⟨hy_ioo, hy0⟩ ↦ ?_⟩
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · linarith [hanti (Ioo_subset_Icc_self hy_ioo) hx_icc hlt]
  · rfl
  · linarith [hanti hx_icc (Ioo_subset_Icc_self hy_ioo) hgt]

private lemma existsUnique_epsStar2_aux {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) :
    ∃! ε ∈ Ioo m₀ ((1 + m₀) / 2), unpolarizedAuxV (m₀ / (4 * ε)) ε m₀ = 0 := by
  have hcont : ContinuousOn (fun ε ↦ unpolarizedAuxV (m₀ / (4 * ε)) ε m₀)
      (Icc m₀ ((1 + m₀) / 2)) := by
    refine ContinuousOn.congr (f := fun ε ↦ m₀ * (1 + m₀) / (2 * ε) +
        (1 + m₀) * Real.sqrt (m₀ / ε) - ε * (1 + 2 * Real.sqrt (m₀ / ε))) ?_
      fun ε hε ↦ unpolarizedAuxV_boundary_eq hm₀ (lt_of_lt_of_le hm₀ hε.1)
    intro ε hε; have hε_pos : 0 < ε := lt_of_lt_of_le hm₀ hε.1; fun_prop (disch := positivity)
  have hat_m₀ : unpolarizedAuxV (m₀ / (4 * m₀)) m₀ m₀ = (3 / 2) * (1 - m₀) := by
    rw [unpolarizedAuxV_boundary_eq hm₀ hm₀, div_self hm₀.ne', Real.sqrt_one]; field_simp; ring
  exact existsUnique_root_strictAntiOn (by linarith) hcont
    ((boundaryAuxV_strictAntiOn hm₀).mono fun ε hε ↦ lt_of_lt_of_le hm₀ hε.1)
    (by linarith) (by rw [boundaryAuxV_at_mid hm₀]; linarith)

/-- Critical threshold $\epsilon_*^{(2)}(m_0) \in (m_0, (1 + m_0) / 2)$ for $0 < m_0 < 1$
(and $0$ at $m_0 = 0$) solving $V(m_0 / (4\epsilon), \epsilon, m_0) = 0$ (Proposition 3.3(iii)). -/
noncomputable def epsStar2 (m₀ : ℝ) : ℝ :=
  @dite _ (0 < m₀ ∧ m₀ < 1) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_epsStar2_aux h.1 h.2).exists) (fun _ ↦ 0)

/-- At $m_0 = 0$, $\epsilon_*^{(2)}(0) = 0$. -/
theorem epsStar2_zero : epsStar2 0 = 0 := by simp [epsStar2]

/-- Membership $\epsilon_*^{(2)}(m_0) \in (m_0, (1 + m_0) / 2)$ for $0 < m_0 < 1$. -/
theorem epsStar2_mem_Ioo {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) :
    epsStar2 m₀ ∈ Ioo m₀ ((1 + m₀) / 2) := by
  simp only [epsStar2, dite_eq_left_of_eq_true (eq_true (And.intro hm₀ hm₀1))]
  exact (Classical.choose_spec (existsUnique_epsStar2_aux hm₀ hm₀1).exists).1

/-- Defining equation $V(m_0 / (4\epsilon_*^{(2)}(m_0)), \epsilon_*^{(2)}(m_0), m_0) = 0$. -/
theorem epsStar2_spec {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) :
    unpolarizedAuxV (m₀ / (4 * epsStar2 m₀)) (epsStar2 m₀) m₀ = 0 := by
  simp only [epsStar2, dite_eq_left_of_eq_true (eq_true (And.intro hm₀ hm₀1))]
  exact (Classical.choose_spec (existsUnique_epsStar2_aux hm₀ hm₀1).exists).2

/-- Uniqueness of $\epsilon_*^{(2)}(m_0)$ in $(m_0, (1 + m_0) / 2)$. -/
theorem epsStar2_unique {m₀ ε : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1)
    (hε : ε ∈ Ioo m₀ ((1 + m₀) / 2)) (hV : unpolarizedAuxV (m₀ / (4 * ε)) ε m₀ = 0) :
    ε = epsStar2 m₀ :=
  (existsUnique_epsStar2_aux hm₀ hm₀1).unique ⟨hε, hV⟩
    ⟨epsStar2_mem_Ioo hm₀ hm₀1, epsStar2_spec hm₀ hm₀1⟩

private lemma unpolarizedAuxVDeriv_boundary_eq {ε m₀ : ℝ} (hm₀ : 0 < m₀) (hε : 0 < ε) :
    unpolarizedAuxVDeriv (m₀ / (4 * ε)) ε m₀ =
      2 * (1 + m₀ - 2 * ε) * (1 + Real.sqrt (m₀ / ε)) / Real.sqrt (m₀ / ε) := by
  set s : ℝ := m₀ / (4 * ε); set t : ℝ := s ^ (1 / 6 : ℝ)
  have hs_pos : 0 < s := (by positivity); have ht_pos : 0 < t := Real.rpow_pos_of_pos hs_pos _
  have ht6 : t ^ 6 = s := by simp only [t]; rw [rpow_nat_mul hs_pos.le 6]; norm_num
  have hk_eq : auxK ε m₀ = 2 * t ^ 2 := by
    have hk_pos : 0 < auxK ε m₀ := Real.rpow_pos_of_pos (by positivity) _
    have h1 : auxK ε m₀ ^ 3 = (2 * t ^ 2) ^ 3 := by
      rw [auxK_cubed hm₀.le hε]; linear_combination 8 * ht6.symm
    rcases lt_trichotomy (auxK ε m₀) (2 * t ^ 2) with hlt | heq | hgt
    · exact absurd (pow_lt_pow_left₀ hlt hk_pos.le (by norm_num : 3 ≠ 0)) (by linarith)
    · exact heq
    · exact absurd (pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 3 ≠ 0)) (by linarith)
  have hm_eq : m₀ = 4 * ε * t ^ 6 := by rw [ht6]; simp only [s]; field_simp
  have hsqrt : Real.sqrt (m₀ / ε) = 2 * t ^ 3 := by
    rw [show m₀ / ε = (2 * t ^ 3) ^ 2 by rw [hm_eq]; field_simp; ring, Real.sqrt_sq (by positivity)]
  have hp (p : ℝ) (n : ℤ) (hpn : p = (n : ℝ) * (1 / 6)) : s ^ p = t ^ n := by
    rw [hpn, mul_comm, Real.rpow_mul hs_pos.le, Real.rpow_intCast]
  rw [hsqrt, unpolarizedAuxVDeriv, hp (-1 / 2) (-3) (by norm_num), hp (-1 / 3) (-2) (by norm_num),
    hp (1 / 2) 3 (by norm_num), hp (-2 / 3) (-4) (by norm_num), hp (-1 / 6) (-1) (by norm_num),
    hp (1 / 3) 2 (by norm_num), ← ht6, hk_eq, hm_eq]
  have ht_ne : t ≠ 0 := ht_pos.ne'; field_simp; ring

private lemma rpow_div_three {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ ((n : ℝ) / 3) = (x ^ (1 / 3 : ℝ)) ^ n := by rw [rpow_nat_mul hx]; ring_nf

private lemma unpolarizedAuxV_quarter_eq {ε m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε : 0 < ε) :
    unpolarizedAuxV (1 / 4) ε m₀ =
      (3 / 16) * (8 - 27 * ε + 18 * ε * (m₀ / ε) ^ (2 / 3 : ℝ) +
        ε * (m₀ / ε) ^ (4 / 3 : ℝ)) := by
  set c : ℝ := (m₀ / ε) ^ (1 / 3 : ℝ); have hme : 0 ≤ m₀ / ε := by positivity
  have hc2 : (m₀ / ε) ^ (2 / 3 : ℝ) = c ^ 2 := by simpa [c] using rpow_div_three hme 2
  have hm_eq : m₀ = ε * c ^ 3 := by
    rw [← show (m₀ / ε) ^ ((3 : ℕ) / 3 : ℝ) = c ^ 3 from rpow_div_three hme 3]; norm_num; field_simp
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have harg : 2 * m₀ / (ε * (1 / 4 : ℝ)) = 2 ^ 3 * (m₀ / ε) := by ring
  have h13 : (2 * m₀ / (ε * (1 / 4 : ℝ))) ^ (1 / 3 : ℝ) = 2 * c := by
    rw [harg, Real.mul_rpow (by positivity) hme, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]; norm_num [c]
  have h23 : (2 * m₀ / (ε * (1 / 4 : ℝ))) ^ (2 / 3 : ℝ) = 4 * c ^ 2 := by
    rw [harg, Real.mul_rpow (by positivity) hme, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), hc2]; norm_num
  rw [unpolarizedAuxV_def, hsqrt, h13, h23, hc2,
    show (m₀ / ε) ^ (4 / 3 : ℝ) = c ^ 4 by simpa [c] using rpow_div_three hme 4, hm_eq]; ring

private lemma unpolarizedAuxVDeriv_quarter_eq {ε m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hε : 0 < ε) :
    unpolarizedAuxVDeriv (1 / 4) ε m₀ = (8 / 3) * unpolarizedAuxV (1 / 4) ε m₀ := by
  set c : ℝ := (m₀ / ε) ^ (1 / 3 : ℝ); set t : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)
  have hme : 0 ≤ m₀ / ε := (by positivity); have ht_pos : 0 < t := by positivity
  have ht3 : t ^ 3 = 2 := by simp only [t]; rw [rpow_nat_mul (by norm_num) 3]; norm_num
  have hm_eq : m₀ = ε * c ^ 3 := by
    rw [← show (m₀ / ε) ^ ((3 : ℕ) / 3 : ℝ) = c ^ 3 from rpow_div_three hme 3]; norm_num; field_simp
  have hp2 (p : ℝ) (n : ℤ) (hpn : -2 * p = (n : ℝ) * (1 / 3)) : (1 / 4 : ℝ) ^ p = t ^ n := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      hpn, mul_comm, Real.rpow_mul (by norm_num), Real.rpow_intCast]
  have hk_eq : auxK ε m₀ = t * c := by
    simp only [auxK, t, c, show 2 * m₀ / ε = 2 * (m₀ / ε) by ring]
    exact Real.mul_rpow (by norm_num) hme
  rw [unpolarizedAuxV_quarter_eq hm₀ hε, show (m₀ / ε) ^ (2 / 3 : ℝ) = c ^ 2 by
      simpa [c] using rpow_div_three hme 2,
    show (m₀ / ε) ^ (4 / 3 : ℝ) = c ^ 4 by simpa [c] using rpow_div_three hme 4,
    unpolarizedAuxVDeriv, hp2 (-1 / 2) 3 (by norm_num), hp2 (-1 / 3) 2 (by norm_num),
    hp2 (1 / 2) (-3) (by norm_num), hp2 (-2 / 3) 4 (by norm_num), hp2 (-1 / 6) 1 (by norm_num),
    hp2 (1 / 3) (-2) (by norm_num), hk_eq, hm_eq]
  have ht_ne : t ≠ 0 := ht_pos.ne'
  have ht6 : t ^ 6 = 4 := by linear_combination (t ^ 3 + 2) * ht3
  have ht9 : t ^ 9 = 8 := by linear_combination (t ^ 6 + 2 * t ^ 3 + 4) * ht3
  simp only [zpow_neg, zpow_ofNat]; field_simp; ring_nf; simp only [ht3, ht6, ht9]; ring

private lemma unpolarizedAuxV_quarter_strictAntiOn {m₀ : ℝ} (hm₀ : 0 < m₀) :
    StrictAntiOn (fun ε ↦ unpolarizedAuxV (1 / 4) ε m₀) (Ioi m₀) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have hε₁_pos : 0 < ε₁ := lt_trans hm₀ hε₁; have hε₂_pos : 0 < ε₂ := lt_trans hm₀ hε₂
  dsimp only
  rw [unpolarizedAuxV_quarter_eq hm₀.le hε₁_pos, unpolarizedAuxV_quarter_eq hm₀.le hε₂_pos]
  set c₁ : ℝ := (m₀ / ε₁) ^ (1 / 3 : ℝ); set c₂ : ℝ := (m₀ / ε₂) ^ (1 / 3 : ℝ)
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (by positivity) _
  have hc₂_lt_c₁ : c₂ < c₁ :=
    Real.rpow_lt_rpow (by positivity) (div_lt_div_of_pos_left hm₀ hε₁_pos hlt) (by norm_num)
  have hc₁_lt1 : c₁ < 1 :=
    Real.rpow_lt_one (by positivity) ((div_lt_one hε₁_pos).mpr hε₁) (by norm_num)
  have hpow_eq (ε c : ℝ) (hεp : 0 < ε) (hc : c = (m₀ / ε) ^ (1 / 3 : ℝ)) :
      8 - 27 * ε + 18 * ε * (m₀ / ε) ^ (2 / 3 : ℝ) + ε * (m₀ / ε) ^ (4 / 3 : ℝ) =
        8 + m₀ * (-27 / c ^ 3 + 18 / c + c) := by
    have hme : 0 ≤ m₀ / ε := by positivity
    have hε_eq : ε = m₀ / c ^ 3 := by
      have hc3 : c ^ 3 = m₀ / ε := by rw [hc, ← rpow_div_three hme 3]; norm_num
      rw [hc3, div_div_eq_mul_div, mul_div_cancel_left₀ _ hm₀.ne']
    have hc_ne : c ≠ 0 := (by rw [hc]; exact Real.rpow_pos_of_pos (by positivity) _ : 0 < c).ne'
    rw [show (m₀ / ε) ^ (2 / 3 : ℝ) = c ^ 2 by rw [hc]; simpa using rpow_div_three hme 2,
      show (m₀ / ε) ^ (4 / 3 : ℝ) = c ^ 4 by rw [hc]; simpa using rpow_div_three hme 4, hε_eq]
    field_simp; ring
  rw [hpow_eq ε₁ c₁ hε₁_pos rfl, hpow_eq ε₂ c₂ hε₂_pos rfl]
  suffices hmono : -27 / c₂ ^ 3 + 18 / c₂ + c₂ < -27 / c₁ ^ 3 + 18 / c₁ + c₁ by
    linarith [mul_lt_mul_of_pos_left hmono hm₀]
  have hdiff : (-27 / c₁ ^ 3 + 18 / c₁ + c₁) - (-27 / c₂ ^ 3 + 18 / c₂ + c₂) =
      (c₁ - c₂) * (1 + (27 * (c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2) - 18 * c₁ ^ 2 * c₂ ^ 2) /
        (c₁ ^ 3 * c₂ ^ 3)) := by field_simp; ring
  have hnum : 0 < 27 * (c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2) - 18 * c₁ ^ 2 * c₂ ^ 2 := by
    have hsq : c₁ ^ 2 * c₂ ^ 2 < c₁ ^ 2 := by
      simpa using mul_lt_mul_of_pos_left
        (show c₂ ^ 2 < 1 by nlinarith only [hc₂_pos, lt_trans hc₂_lt_c₁ hc₁_lt1])
        (sq_pos_of_pos hc₁_pos)
    nlinarith only [hsq, sq_nonneg c₂, mul_pos hc₁_pos hc₂_pos]
  have : 0 < c₁ - c₂ := sub_pos.mpr hc₂_lt_c₁
  linarith [show 0 < (c₁ - c₂) * (1 + (27 * (c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2) - 18 * c₁ ^ 2 * c₂ ^ 2) /
      (c₁ ^ 3 * c₂ ^ 3)) by positivity]

/-- At $\epsilon = (1 + m_0) / 2$, $V(s, (1 + m_0) / 2, m_0) < 0$ for all
$s \ge m_0 / (2(1 + m_0))$ (equation ``). -/
theorem unpolarizedAuxV_at_mid_neg {s m₀ : ℝ} (hm₀ : 0 ≤ m₀) (hm₀1 : m₀ < 1)
    (hs : m₀ / (2 * (1 + m₀)) ≤ s) :
    unpolarizedAuxV s ((1 + m₀) / 2) m₀ < 0 := by
  rcases eq_or_lt_of_le hm₀ with rfl | hm₀_pos
  · rw [unpolarizedAuxV_zero_m₀ (by linarith)]
    set u : ℝ := Real.sqrt s; have hu : 0 ≤ u := Real.sqrt_nonneg s
    have hpoly : 0 < 1 - u + 3 * u ^ 2 + u ^ 3 := by nlinarith only [hu, sq_nonneg (u - 1)]
    nlinarith only [hu, hpoly, show 2 * u * (1 + u) - (1 + 0) / 2 * (1 + u) ^ 4 =
      -(1 / 2) * (1 + u) * (1 - u + 3 * u ^ 2 + u ^ 3) by ring]
  · set ε : ℝ := (1 + m₀) / 2; have hε : 0 < ε := by simp [ε]; linarith
    have ha_eq : m₀ / (4 * ε) = m₀ / (2 * (1 + m₀)) := by simp [ε]; ring
    rcases eq_or_lt_of_le (ha_eq.symm ▸ hs) with heq | hgt
    · rw [← heq, boundaryAuxV_at_mid hm₀_pos]; linarith
    · have hconc := strictConcaveOn_unpolarizedAuxV hm₀_pos.le (by linarith) le_rfl
      have hd0 : HasDerivAt (fun s' ↦ unpolarizedAuxV s' ε m₀) 0 (m₀ / (4 * ε)) := by
        have hd := hasDerivAt_unpolarizedAuxV (s := m₀ / (4 * ε)) hm₀_pos.le hε (by positivity)
        rw [unpolarizedAuxVDeriv_boundary_eq hm₀_pos hε] at hd
        refine hd.congr_deriv ?_; rw [show 1 + m₀ - 2 * ε = 0 by simp [ε]; ring]; ring
      have hsl := hconc.slope_lt_of_hasDerivAt le_rfl (le_of_lt hgt) hgt hd0
      rw [slope_def_field, div_neg_iff] at hsl; have : 0 < s - m₀ / (4 * ε) := sub_pos.mpr hgt
      have hval_a := boundaryAuxV_at_mid hm₀_pos
      rcases hsl with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

private lemma unpolarizedAuxV_neg_of_quarter_nonpos {m₀ ε s : ℝ} (hm₀ : 0 < m₀) (hε_lo : m₀ < ε)
    (hε_hi : ε ≤ (1 + m₀) / 2) (hq : unpolarizedAuxV (1 / 4) ε m₀ ≤ 0)
    (hs : m₀ / (4 * ε) ≤ s) (hne : s ≠ 1 / 4) :
    unpolarizedAuxV s ε m₀ < 0 := by
  have hε : 0 < ε := lt_trans hm₀ hε_lo
  have hq_gt : m₀ / (4 * ε) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hconc := strictConcaveOn_unpolarizedAuxV hm₀.le hε_lo hε_hi
  have hd_q : HasDerivAt (fun s' ↦ unpolarizedAuxV s' ε m₀)
      ((8 / 3) * unpolarizedAuxV (1 / 4) ε m₀) (1 / 4) := by
    rw [← unpolarizedAuxVDeriv_quarter_eq hm₀.le hε]
    exact hasDerivAt_unpolarizedAuxV hm₀.le hε (by norm_num)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsl := hconc.lt_slope_of_hasDerivAt hs hq_gt.le hlt hd_q; rw [slope_def_field] at hsl
    have hlt1 := (lt_div_iff₀ (sub_pos.mpr hlt)).mp hsl
    have hbd : 1 / 4 - s < 1 / 4 := by have : 0 < s := lt_of_lt_of_le (by positivity) hs; linarith
    linarith [mul_le_mul_of_nonneg_left hbd.le (by linarith : 0 ≤ -unpolarizedAuxV (1 / 4) ε m₀)]
  · have hsl := hconc.slope_lt_of_hasDerivAt hq_gt.le hs hgt hd_q; rw [slope_def_field] at hsl
    have hdiff : 0 < s - 1 / 4 := sub_pos.mpr hgt
    linarith [(div_lt_iff₀ hdiff).mp hsl,
      show (8 / 3) * unpolarizedAuxV (1 / 4) ε m₀ * (s - 1 / 4) ≤ 0 by nlinarith only [hq, hdiff]]

private lemma isTangentToZeroOn_unpolarizedAuxV_iff_quarter {m₀ ε : ℝ} (hm₀ : 0 < m₀)
    (hε_lo : m₀ < ε) (hε_hi : ε < (1 + m₀) / 2) :
    IsTangentToZeroOn (fun s ↦ unpolarizedAuxV s ε m₀) (Ioi (m₀ / (4 * ε))) ↔
      unpolarizedAuxV (1 / 4) ε m₀ = 0 := by
  have hε : 0 < ε := lt_trans hm₀ hε_lo
  have hq_gt : m₀ / (4 * ε) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  constructor
  · intro htan; obtain ⟨s₀, hs₀_gt, hs₀_val, hd_s₀⟩ := isTangentToZeroOn_iff.mp htan
    have hd0 : HasDerivAt (fun s ↦ unpolarizedAuxV s ε m₀) 0 s₀ := by
      rw [← hd_s₀]; exact (hasDerivAt_unpolarizedAuxV hm₀.le hε
        (lt_of_le_of_lt (by positivity) hs₀_gt)).differentiableAt.hasDerivAt
    by_contra hne; have hq_ne : (1 / 4 : ℝ) ≠ s₀ := fun h ↦ by subst h; exact hne hs₀_val
    have hq_neg : unpolarizedAuxV (1 / 4) ε m₀ < 0 :=
      strictConcaveOn_lt_of_hasDerivAt_zero (v := fun s ↦ unpolarizedAuxV s ε m₀)
        (strictConcaveOn_unpolarizedAuxV hm₀.le hε_lo hε_hi.le) hs₀_gt.le hq_gt.le hq_ne
        hs₀_val hd0
    linarith [unpolarizedAuxV_neg_of_quarter_nonpos hm₀ hε_lo hε_hi.le hq_neg.le
      hs₀_gt.le hq_ne.symm]
  · intro hvq; refine isTangentToZeroOn_iff.mpr ⟨1 / 4, hq_gt, hvq, ?_⟩
    rw [(hasDerivAt_unpolarizedAuxV hm₀.le hε (by norm_num)).deriv,
      unpolarizedAuxVDeriv_quarter_eq hm₀.le hε, hvq, mul_zero]

private lemma existsUnique_epsStar3_pos {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) :
    ∃! ε ∈ Ioo (epsStar2 m₀) ((1 + m₀) / 2),
      IsTangentToZeroOn (fun s ↦ unpolarizedAuxV s ε m₀) (Ioi (m₀ / (4 * ε))) := by
  have hε₂ := epsStar2_mem_Ioo hm₀ hm₀1
  have hcont : ContinuousOn (fun ε ↦ unpolarizedAuxV (1 / 4) ε m₀)
      (Icc (epsStar2 m₀) ((1 + m₀) / 2)) := by
    refine ContinuousOn.congr (f := fun ε ↦ (3 / 16) * (8 - 27 * ε +
        18 * ε * (m₀ / ε) ^ (2 / 3 : ℝ) + ε * (m₀ / ε) ^ (4 / 3 : ℝ))) ?_
      fun ε hε ↦ unpolarizedAuxV_quarter_eq hm₀.le (lt_trans hm₀ (lt_of_lt_of_le hε₂.1 hε.1))
    intro ε hε; have hε_pos : 0 < ε := lt_trans hm₀ (lt_of_lt_of_le hε₂.1 hε.1)
    have hdiv : ContinuousAt (fun x : ℝ ↦ m₀ / x) ε :=
      continuousAt_const.div continuousAt_id hε_pos.ne'
    have hr23 := (Real.continuousAt_rpow_const (m₀ / ε) (2 / 3) (Or.inr (by norm_num))).comp hdiv
    have hr43 := (Real.continuousAt_rpow_const (m₀ / ε) (4 / 3) (Or.inr (by norm_num))).comp hdiv
    exact (continuousAt_const.mul
      (((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
        ((continuousAt_const.mul continuousAt_id).mul hr23)).add
        (continuousAt_id.mul hr43))).continuousWithinAt
  have hq2_pos : 0 < unpolarizedAuxV (1 / 4) (epsStar2 m₀) m₀ := by
    have ha_lt : m₀ / (4 * epsStar2 m₀) < 1 / 4 := by
      have : 0 < epsStar2 m₀ := lt_trans hm₀ hε₂.1
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hε₂.1]
    by_contra hle; push Not at hle
    linarith [unpolarizedAuxV_neg_of_quarter_nonpos hm₀ hε₂.1 hε₂.2.le hle le_rfl ha_lt.ne,
      epsStar2_spec hm₀ hm₀1]
  obtain ⟨ε₃, ⟨hε₃_ioo, hε₃_q⟩, hε₃_uniq⟩ := existsUnique_root_strictAntiOn hε₂.2 hcont
    ((unpolarizedAuxV_quarter_strictAntiOn hm₀).mono fun ε hε ↦ lt_of_lt_of_le hε₂.1 hε.1)
    hq2_pos (unpolarizedAuxV_at_mid_neg hm₀.le hm₀1 (by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + m₀))]; linarith))
  refine ⟨ε₃, ⟨hε₃_ioo, (isTangentToZeroOn_unpolarizedAuxV_iff_quarter hm₀
    (lt_trans hε₂.1 hε₃_ioo.1) hε₃_ioo.2).mpr hε₃_q⟩, fun ε' ⟨hε'_ioo, htan'⟩ ↦ ?_⟩
  exact hε₃_uniq ε' ⟨hε'_ioo, (isTangentToZeroOn_unpolarizedAuxV_iff_quarter hm₀
    (lt_trans hε₂.1 hε'_ioo.1) hε'_ioo.2).mp htan'⟩

/-- Critical threshold $\epsilon_*^{(3)}(m_0) \in (\epsilon_*^{(2)}(m_0), (1 + m_0) / 2)$ for
$0 < m_0 < 1$, and $\epsilon_*^{(3)}(0) = 8 / 27$ at $m_0 = 0$, at which
$s \mapsto V(s, \epsilon, m_0)$ is tangent to $z = 0$ on $(m_0 / (4\epsilon), +\infty)$
(Proposition 3.3(iii)). -/
noncomputable def epsStar3 (m₀ : ℝ) : ℝ :=
  @dite _ (0 < m₀ ∧ m₀ < 1) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_epsStar3_pos h.1 h.2).exists)
    (fun _ ↦ if m₀ = 0 then 8 / 27 else 0)

/-- At $m_0 = 0$, $\epsilon_*^{(3)}(0) = 8 / 27$. -/
theorem epsStar3_zero : epsStar3 0 = 8 / 27 := by simp [epsStar3]

/-- Membership $\epsilon_*^{(3)}(m_0) \in (\epsilon_*^{(2)}(m_0), (1 + m_0) / 2)$ for
$0 < m_0 < 1$. -/
theorem epsStar3_mem_Ioo {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) :
    epsStar3 m₀ ∈ Ioo (epsStar2 m₀) ((1 + m₀) / 2) := by
  simp only [epsStar3, dite_eq_left_of_eq_true (eq_true (And.intro hm₀ hm₀1))]
  exact (Classical.choose_spec (existsUnique_epsStar3_pos hm₀ hm₀1).exists).1

/-- Tangency property of $V(\cdot, \epsilon_*^{(3)}(m_0), m_0)$ on
$(m_0 / (4\epsilon_*^{(3)}(m_0)), +\infty)$ for $0 < m_0 < 1$. -/
theorem epsStar3_spec {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) :
    IsTangentToZeroOn (fun s ↦ unpolarizedAuxV s (epsStar3 m₀) m₀)
      (Ioi (m₀ / (4 * epsStar3 m₀))) := by
  simp only [epsStar3, dite_eq_left_of_eq_true (eq_true (And.intro hm₀ hm₀1))]
  exact (Classical.choose_spec (existsUnique_epsStar3_pos hm₀ hm₀1).exists).2

/-- Uniqueness of $\epsilon_*^{(3)}(m_0)$ in $(\epsilon_*^{(2)}(m_0), (1 + m_0) / 2)$ for
$0 < m_0 < 1$. -/
theorem epsStar3_unique {m₀ ε : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1)
    (hε : ε ∈ Ioo (epsStar2 m₀) ((1 + m₀) / 2))
    (hT : IsTangentToZeroOn (fun s ↦ unpolarizedAuxV s ε m₀) (Ioi (m₀ / (4 * ε)))) :
    ε = epsStar3 m₀ :=
  (existsUnique_epsStar3_pos hm₀ hm₀1).unique ⟨hε, hT⟩
    ⟨epsStar3_mem_Ioo hm₀ hm₀1, epsStar3_spec hm₀ hm₀1⟩

/-- Parameter ordering $m_0 < \epsilon_*^{(2)}(m_0) < \epsilon_*^{(3)}(m_0) < (1 + m_0) / 2$ for
$0 < m_0 < 1$ (equation (1100)). -/
theorem epsStar2_lt_epsStar3 {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) :
    m₀ < epsStar2 m₀ ∧ epsStar2 m₀ < epsStar3 m₀ ∧ epsStar3 m₀ < (1 + m₀) / 2 :=
  ⟨(epsStar2_mem_Ioo hm₀ hm₀1).1, (epsStar3_mem_Ioo hm₀ hm₀1).1, (epsStar3_mem_Ioo hm₀ hm₀1).2⟩

/-- Boundary parameter ordering $0 = \epsilon_*^{(2)}(0) < \epsilon_*^{(3)}(0) < 1 / 2$ at
$m_0 = 0$ (equation (1102)). -/
theorem epsStar_zero_order : epsStar2 0 = 0 ∧ 0 < epsStar3 0 ∧ epsStar3 0 < 1 / 2 := by
  rw [epsStar2_zero, epsStar3_zero]; norm_num

private lemma unpolarizedAuxV_quarter_at_epsStar3 {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) :
    unpolarizedAuxV (1 / 4) (epsStar3 m₀) m₀ = 0 := by
  have hord := epsStar2_lt_epsStar3 hm₀ hm₀1
  exact (isTangentToZeroOn_unpolarizedAuxV_iff_quarter hm₀
    (lt_trans hord.1 hord.2.1) hord.2.2).mp (epsStar3_spec hm₀ hm₀1)

private lemma unpolarizedAuxV_continuousOn_Ici {m₀ ε : ℝ} (hm₀ : 0 < m₀) (hε : 0 < ε) :
    ContinuousOn (fun s ↦ unpolarizedAuxV s ε m₀) (Ici (m₀ / (4 * ε))) :=
  fun _ hs ↦ (hasDerivAt_unpolarizedAuxV hm₀.le hε
    (lt_of_lt_of_le (by positivity) hs)).continuousAt.continuousWithinAt

/-- Any interior tangency $(m, T) \in (0, \epsilon) \times (0, +\infty)$ for
$\epsilon < (1 + m_0) / 2$ satisfies $T^*(\epsilon, m_0) < T$. -/
theorem tStar_lt_of_consistencyGap_tangent {m ε T m₀ : ℝ} (hε : 0 < ε)
    (hε_hi : ε < (1 + m₀) / 2) (hm₀ : 0 ≤ m₀) (hm₀1 : m₀ ≤ 1) (hm : m ∈ Ioo 0 ε)
    (hT : 0 < T) (h0 : consistencyGap m ε T m₀ = 0)
    (h1 : deriv (fun m' ↦ consistencyGap m' ε T m₀) m = 0) :
    tStar ε m₀ < T := by
  by_contra hle; push Not at hle
  have hd0 : HasDerivAt (fun m' ↦ consistencyGap m' ε T m₀) 0 m := by
    rw [← h1]; exact (hasDerivAt_consistencyGap_unpolarized hε hT
      ⟨by linarith [hm.1], hm.2⟩).differentiableAt.hasDerivAt
  have hsl := (strictConvexOn_consistencyGap_Icc hε hT hm₀).lt_slope_of_hasDerivAt
    (Ioo_subset_Icc_self hm) ⟨hε.le, le_rfl⟩ hm.2 hd0
  rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hm.2)] at hsl
  linarith [consistencyGap_right_nonpos_of_le_tStar hε hε_hi hm₀1 hT hle]

private lemma strictConcaveOn_unique_root_of_nonneg {a s₀ : ℝ} {v : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Ici a) v) (hcont : ContinuousOn v (Ici a))
    (htop : Tendsto v atTop atBot) (ha : 0 ≤ v a) (hs₀_gt : a < s₀) (hs₀_pos : 0 < v s₀) :
    ∃! s ∈ Ioi a, v s = 0 := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htop.eventually (eventually_lt_atBot 0))
  have hs₁_gt : s₀ < max R₀ (s₀ + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨s, hs_icc, hs0⟩ := intermediate_value_Icc' hs₁_gt.le
    (hcont.mono fun _ hx ↦ le_trans hs₀_gt.le hx.1)
    ⟨(hR₀ _ (le_max_left _ _)).le, hs₀_pos.le⟩
  have hs_gt : a < s := lt_trans hs₀_gt (lt_of_le_of_ne hs_icc.1 (fun h ↦ by subst h; linarith))
  refine ⟨s, ⟨hs_gt, hs0⟩, fun s' ⟨hs'_gt, hs'0⟩ ↦ ?_⟩
  rcases lt_trichotomy s' s with hlt | rfl | hgt
  · exact absurd (strictConcaveOn_not_zero_between hconc le_rfl hs'_gt hlt ha hs'0.le hs0.ge) id
  · rfl
  · exact absurd (strictConcaveOn_not_zero_between hconc le_rfl hs_gt hgt ha hs0.le hs'0.ge) id

private lemma strictConcaveOn_two_roots_of_neg {a s₀ : ℝ} {v : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Ici a) v) (hcont_a : ContinuousOn v (Ici a))
    (htop : Tendsto v atTop atBot) (ha : v a < 0) (hs₀_gt : a < s₀) (hs₀_pos : 0 < v s₀) :
    ∃ s₂ s₃, a < s₂ ∧ s₂ < s₀ ∧ s₀ < s₃ ∧ v s₂ = 0 ∧ v s₃ = 0 ∧
      ∀ s > a, v s = 0 → s = s₂ ∨ s = s₃ := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (htop.eventually (eventually_lt_atBot 0))
  have hs₁_gt : s₀ < max R₀ (s₀ + 1) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨s₂, hs₂_icc, hs₂0⟩ := intermediate_value_Icc hs₀_gt.le
    (hcont_a.mono fun _ hx ↦ hx.1) ⟨ha.le, hs₀_pos.le⟩
  obtain ⟨s₃, hs₃_icc, hs₃0⟩ := intermediate_value_Icc' hs₁_gt.le
    (hcont_a.mono fun _ hx ↦ le_trans hs₀_gt.le hx.1)
    ⟨(hR₀ _ (le_max_left _ _)).le, hs₀_pos.le⟩
  have hs₂_gt : a < s₂ := lt_of_le_of_ne hs₂_icc.1 (fun h ↦ by subst h; linarith)
  have hs₂_lt : s₂ < s₀ := lt_of_le_of_ne hs₂_icc.2 (fun h ↦ by subst h; linarith)
  have hs₃_gt : s₀ < s₃ := lt_of_le_of_ne hs₃_icc.1 (fun h ↦ by subst h; linarith)
  refine ⟨s₂, s₃, hs₂_gt, hs₂_lt, hs₃_gt, hs₂0, hs₃0, fun s hs_gt hs0 ↦ ?_⟩
  by_contra hne; push Not at hne
  rcases lt_trichotomy s s₂ with h1 | rfl | h2
  · exact strictConcaveOn_not_zero_between hconc hs_gt.le h1 (lt_trans hs₂_lt hs₃_gt)
      hs0.ge hs₂0.le hs₃0.ge
  · exact hne.1 rfl
  · rcases lt_trichotomy s s₃ with h3 | rfl | h4
    · exact strictConcaveOn_not_zero_between hconc hs₂_gt.le h2 h3 hs₂0.ge hs0.le hs₃0.ge
    · exact hne.2 rfl
    · exact strictConcaveOn_not_zero_between hconc hs₂_gt.le (lt_trans hs₂_lt hs₃_gt) h4
        hs₂0.ge hs₃0.le hs0.ge

/-- Technical tangency lemma, part (a) (``): for $0 < m_0 < 1$ and
$m_0 < \epsilon \le \epsilon_*^{(2)}(m_0)$, there exists a unique interior tangency
$(m, T) \in (0, \epsilon) \times (0, +\infty)$ of $F(\cdot, \epsilon, T, m_0) = 0$. -/
theorem lemma_tec_a {m₀ ε : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) (hε_lo : m₀ < ε)
    (hε_hi : ε ≤ epsStar2 m₀) :
    ∃! p : ℝ × ℝ, p.1 ∈ Ioo 0 ε ∧ 0 < p.2 ∧
      consistencyGap p.1 ε p.2 m₀ = 0 ∧
      deriv (fun m' ↦ consistencyGap m' ε p.2 m₀) p.1 = 0 := by
  have hord := epsStar2_lt_epsStar3 hm₀ hm₀1; have hε : 0 < ε := lt_trans hm₀ hε_lo
  have ha_nonneg : 0 ≤ unpolarizedAuxV (m₀ / (4 * ε)) ε m₀ := by
    rcases eq_or_lt_of_le hε_hi with rfl | hlt
    · exact (epsStar2_spec hm₀ hm₀1).symm.le
    · have := boundaryAuxV_strictAntiOn hm₀ hε (lt_trans hm₀ hord.1) hlt
      dsimp only at this; linarith [epsStar2_spec hm₀ hm₀1]
  have hq_pos : 0 < unpolarizedAuxV (1 / 4) ε m₀ := by
    have h1 := unpolarizedAuxV_quarter_strictAntiOn hm₀ hε_lo (lt_trans hord.1 hord.2.1)
      (lt_of_le_of_lt hε_hi hord.2.1)
    dsimp only at h1; rwa [unpolarizedAuxV_quarter_at_epsStar3 hm₀ hm₀1] at h1
  obtain ⟨s, ⟨hs_gt, hs0⟩, hs_uniq⟩ := strictConcaveOn_unique_root_of_nonneg
    (strictConcaveOn_unpolarizedAuxV hm₀.le hε_lo
      (lt_of_le_of_lt hε_hi (lt_trans hord.2.1 hord.2.2)).le)
    (unpolarizedAuxV_continuousOn_Ici hm₀ hε) (tendsto_unpolarizedAuxV_atTop hm₀.le hε) ha_nonneg
    (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith) hq_pos
  obtain ⟨hm_mem, hT_pos, h0, h1, hs_eq⟩ := tangent_pair_of_auxV_root hm₀ hε hs_gt hs0
  refine ⟨(_, _), ⟨hm_mem, hT_pos, h0, h1⟩, fun ⟨m', T'⟩ ⟨hm', hT', h0', h1'⟩ ↦ ?_⟩
  obtain ⟨hs'_gt, hs'0, hm'_eq⟩ :=
    (consistencyGap_tangent_iff_unpolarizedAuxV hm₀ hε hT').mp ⟨hm', h0', h1'⟩
  have hs'_eq : (ε * T') ^ 2 = s := hs_uniq ((ε * T') ^ 2) ⟨hs'_gt, hs'0⟩
  exact Prod.ext (by rw [hm'_eq, hs'_eq])
    (mul_left_eq_of_sq_eq hε hT' hT_pos (by rw [hs'_eq, hs_eq]))

/-- Technical tangency lemma, part (b) (``): for $0 < m_0 < 1$ and
$\epsilon_*^{(2)}(m_0) < \epsilon < \epsilon_*^{(3)}(m_0)$, there exist exact two interior
tangency solutions $(m_2, T_2)$ and $(m_3, T_3)$ in $(0, \epsilon) \times (0, +\infty)$ with
$T^*(\epsilon, m_0) < T_2 < T_3$. -/
theorem lemma_tec_b {m₀ ε : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) (hε_lo : epsStar2 m₀ < ε)
    (hε_hi : ε < epsStar3 m₀) :
    ∃ p₂ p₃ : ℝ × ℝ,
      p₂.1 ∈ Ioo 0 ε ∧ p₃.1 ∈ Ioo 0 ε ∧ tStar ε m₀ < p₂.2 ∧ p₂.2 < p₃.2 ∧
      (consistencyGap p₂.1 ε p₂.2 m₀ = 0 ∧ deriv (fun m' ↦ consistencyGap m' ε p₂.2 m₀) p₂.1 = 0) ∧
      (consistencyGap p₃.1 ε p₃.2 m₀ = 0 ∧ deriv (fun m' ↦ consistencyGap m' ε p₃.2 m₀) p₃.1 = 0) ∧
      ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 ε → 0 < p.2 →
        consistencyGap p.1 ε p.2 m₀ = 0 →
        deriv (fun m' ↦ consistencyGap m' ε p.2 m₀) p.1 = 0 →
        p = p₂ ∨ p = p₃ := by
  have hord := epsStar2_lt_epsStar3 hm₀ hm₀1; have hm₀_lt_ε : m₀ < ε := lt_trans hord.1 hε_lo
  have hε : 0 < ε := lt_trans hm₀ hm₀_lt_ε
  have hε_mid : ε < (1 + m₀) / 2 := lt_trans hε_hi hord.2.2
  have hq_pos : 0 < unpolarizedAuxV (1 / 4) ε m₀ := by
    have h1 := unpolarizedAuxV_quarter_strictAntiOn hm₀ hm₀_lt_ε (lt_trans hord.1 hord.2.1) hε_hi
    dsimp only at h1; rwa [unpolarizedAuxV_quarter_at_epsStar3 hm₀ hm₀1] at h1
  have ha_neg : unpolarizedAuxV (m₀ / (4 * ε)) ε m₀ < 0 := by
    have := boundaryAuxV_strictAntiOn hm₀ (lt_trans hm₀ hord.1) hε hε_lo
    dsimp only at this; linarith [epsStar2_spec hm₀ hm₀1]
  obtain ⟨s₂, s₄, hs₂_gt, hs₂_lt, hs₄_gt, hs₂0, hs₄0, hs_only⟩ :=
    strictConcaveOn_two_roots_of_neg (strictConcaveOn_unpolarizedAuxV hm₀.le hm₀_lt_ε hε_mid.le)
      (unpolarizedAuxV_continuousOn_Ici hm₀ hε) (tendsto_unpolarizedAuxV_atTop hm₀.le hε) ha_neg
      (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith) hq_pos
  have hs₂_pos : 0 < s₂ := lt_of_le_of_lt (by positivity) hs₂_gt
  obtain ⟨hm₂_mem, hT₂_pos, h0₂, h1₂, hs₂_eq⟩ := tangent_pair_of_auxV_root hm₀ hε hs₂_gt hs₂0
  obtain ⟨hm₃_mem, hT₃_pos, h0₃, h1₃, hs₄_eq⟩ := tangent_pair_of_auxV_root hm₀ hε
    (lt_trans hs₂_gt (lt_trans hs₂_lt hs₄_gt)) hs₄0
  refine ⟨(_, _), (_, _), hm₂_mem, hm₃_mem,
    tStar_lt_of_consistencyGap_tangent hε hε_mid hm₀.le hm₀1.le hm₂_mem hT₂_pos h0₂ h1₂,
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hs₂_pos.le (lt_trans hs₂_lt hs₄_gt)) hε,
    ⟨h0₂, h1₂⟩, ⟨h0₃, h1₃⟩, fun ⟨m', T'⟩ hm' hT' h0' h1' ↦ ?_⟩
  obtain ⟨hs'_gt, hs'0, hm'_eq⟩ :=
    (consistencyGap_tangent_iff_unpolarizedAuxV hm₀ hε hT').mp ⟨hm', h0', h1'⟩
  rcases hs_only ((ε * T') ^ 2) hs'_gt hs'0 with h_eq2 | h_eq4
  · exact Or.inl (Prod.ext (by rw [hm'_eq, h_eq2])
      (mul_left_eq_of_sq_eq hε hT' hT₂_pos (by rw [h_eq2, hs₂_eq])))
  · exact Or.inr (Prod.ext (by rw [hm'_eq, h_eq4])
      (mul_left_eq_of_sq_eq hε hT' hT₃_pos (by rw [h_eq4, hs₄_eq])))

/-- Technical tangency lemma, part (c) (``): for $0 < m_0 < 1$ and
$\epsilon_*^{(3)}(m_0) < \epsilon < (1 + m_0) / 2$, there are no interior tangency solutions in
$(0, \epsilon) \times (0, +\infty)$. -/
theorem lemma_tec_c {m₀ ε : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) (hε_lo : epsStar3 m₀ < ε)
    (hε_hi : ε < (1 + m₀) / 2) :
    ∀ p : ℝ × ℝ, p.1 ∈ Ioo 0 ε → 0 < p.2 →
      ¬(consistencyGap p.1 ε p.2 m₀ = 0 ∧
        deriv (fun m' ↦ consistencyGap m' ε p.2 m₀) p.1 = 0) := by
  have hord := epsStar2_lt_epsStar3 hm₀ hm₀1
  have hm₀_lt_ε : m₀ < ε := lt_trans (lt_trans hord.1 hord.2.1) hε_lo
  have hε : 0 < ε := lt_trans hm₀ hm₀_lt_ε
  have hq_neg : unpolarizedAuxV (1 / 4) ε m₀ < 0 := by
    have h1 := unpolarizedAuxV_quarter_strictAntiOn hm₀ (lt_trans hord.1 hord.2.1) hm₀_lt_ε hε_lo
    dsimp only at h1; rwa [unpolarizedAuxV_quarter_at_epsStar3 hm₀ hm₀1] at h1
  rintro ⟨m, T⟩ hm hT ⟨h0, h1⟩
  obtain ⟨hs_gt, hs0, _⟩ := (consistencyGap_tangent_iff_unpolarizedAuxV hm₀ hε hT).mp ⟨hm, h0, h1⟩
  by_cases hq : (ε * T) ^ 2 = 1 / 4
  · rw [hq] at hs0; linarith
  · linarith [unpolarizedAuxV_neg_of_quarter_nonpos hm₀ hm₀_lt_ε hε_hi.le hq_neg.le hs_gt.le hq]

/-- Critical-threshold tangency at $\epsilon = \epsilon_*^{(3)}(m_0)$ for $0 < m_0 < 1$: the two
interior tangency branches coalesce into a unique solution $(m_3, T_3)$ of `\eqref{syst}` at
$s = 1 / 4$. -/
theorem lemma_tec_crit {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀1 : m₀ < 1) :
    ∃! p : ℝ × ℝ, p.1 ∈ Ioo 0 (epsStar3 m₀) ∧ 0 < p.2 ∧
      consistencyGap p.1 (epsStar3 m₀) p.2 m₀ = 0 ∧
      deriv (fun m' ↦ consistencyGap m' (epsStar3 m₀) p.2 m₀) p.1 = 0 := by
  set ε : ℝ := epsStar3 m₀; have hord := epsStar2_lt_epsStar3 hm₀ hm₀1
  have hm₀_lt_ε : m₀ < ε := lt_trans hord.1 hord.2.1; have hε : 0 < ε := lt_trans hm₀ hm₀_lt_ε
  have hq_gt : m₀ / (4 * ε) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hq0 : unpolarizedAuxV (1 / 4) ε m₀ = 0 := unpolarizedAuxV_quarter_at_epsStar3 hm₀ hm₀1
  obtain ⟨hm_mem, hT_pos, h0, h1, hs_eq⟩ := tangent_pair_of_auxV_root hm₀ hε hq_gt hq0
  refine ⟨(_, _), ⟨hm_mem, hT_pos, h0, h1⟩, fun ⟨m', T'⟩ ⟨hm', hT', h0', h1'⟩ ↦ ?_⟩
  obtain ⟨hs'_gt, hs'0, hm'_eq⟩ :=
    (consistencyGap_tangent_iff_unpolarizedAuxV hm₀ hε hT').mp ⟨hm', h0', h1'⟩
  have hs'_eq : (ε * T') ^ 2 = 1 / 4 := by
    by_contra hne
    linarith [unpolarizedAuxV_neg_of_quarter_nonpos hm₀ hm₀_lt_ε hord.2.2.le hq0.le hs'_gt.le hne]
  exact Prod.ext (by rw [hm'_eq, hs'_eq])
    (mul_left_eq_of_sq_eq hε hT' hT_pos (by rw [hs'_eq, hs_eq]))

/-- Zero-bias ($m_0 = 0$) subcritical regime
$0 = \epsilon_*^{(2)}(0) < \epsilon < \epsilon_*^{(3)}(0) = 8 / 27$: there exist exact two
boundary tangency times $T^*(\epsilon, 0) < T_2 < T_3$ at $m = 0$. -/
theorem lemma_tec_zero_m₀_subcrit {ε : ℝ} (hε_lo : epsStar2 0 < ε) (hε_hi : ε < epsStar3 0) :
    ∃ T₂ T₃ : ℝ, tStar ε 0 < T₂ ∧ T₂ < T₃ ∧
      (unpolarizedAuxV ((ε * T₂) ^ 2) ε 0 = 0 ∧
        deriv (fun m' ↦ consistencyGap m' ε T₂ 0) 0 = 0) ∧
      (unpolarizedAuxV ((ε * T₃) ^ 2) ε 0 = 0 ∧
        deriv (fun m' ↦ consistencyGap m' ε T₃ 0) 0 = 0) ∧
      ∀ T > 0, (unpolarizedAuxV ((ε * T) ^ 2) ε 0 = 0 ∨
        deriv (fun m' ↦ consistencyGap m' ε T 0) 0 = 0) → T = T₂ ∨ T = T₃ := by
  rw [epsStar2_zero] at hε_lo; rw [epsStar3_zero] at hε_hi
  have hconc := strictConcaveOn_unpolarizedAuxV le_rfl hε_lo (by linarith); rw [zero_div] at hconc
  have hcont_a : ContinuousOn (fun s ↦ unpolarizedAuxV s ε 0) (Ici 0) :=
    ContinuousOn.congr (f := fun s ↦ 2 * Real.sqrt s * (1 + Real.sqrt s) -
        ε * (1 + Real.sqrt s) ^ 4) (by fun_prop) fun s hs ↦ unpolarizedAuxV_zero_m₀ hs
  have hv0 : unpolarizedAuxV 0 ε 0 < 0 := by
    rw [unpolarizedAuxV_zero_m₀ le_rfl, Real.sqrt_zero]; linarith
  have hv14 : 0 < unpolarizedAuxV (1 / 4) ε 0 := by
    rw [unpolarizedAuxV_zero_m₀ (by norm_num), show Real.sqrt (1 / 4) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; linarith
  obtain ⟨s₂, s₄, hs₂_gt, hs₂_lt, hs₄_gt, hs₂0, hs₄0, hs_only⟩ :=
    strictConcaveOn_two_roots_of_neg hconc hcont_a
      (tendsto_unpolarizedAuxV_atTop le_rfl hε_lo) hv0 (by norm_num) hv14
  have hs₄_pos : 0 < s₄ := lt_trans (by norm_num) hs₄_gt
  set T₂ : ℝ := Real.sqrt s₂ / ε; set T₃ : ℝ := Real.sqrt s₄ / ε
  have hT₂_pos : 0 < T₂ := (by positivity); have hT₃_pos : 0 < T₃ := by positivity
  have hs₂_eq : (ε * T₂) ^ 2 = s₂ := by rw [mul_div_cancel₀ _ hε_lo.ne', Real.sq_sqrt hs₂_gt.le]
  have hs₄_eq : (ε * T₃) ^ 2 = s₄ := by rw [mul_div_cancel₀ _ hε_lo.ne', Real.sq_sqrt hs₄_pos.le]
  have htStar_lt : tStar ε 0 < T₂ := by
    set r₀ : ℝ := ε * tStar ε 0; have hden : 0 < 1 - 2 * ε := by linarith
    have hr₀_eq : 1 + 2 * r₀ = Real.sqrt (1 / (1 - 2 * ε)) := by
      simp only [r₀, tStar_apply]; field_simp; ring
    have hr₀_pos : 0 < r₀ := by
      have : 1 < 1 + 2 * r₀ := by
        rw [hr₀_eq]; exact (Real.lt_sqrt zero_le_one).mpr
          (by linarith [(one_lt_div hden).mpr (by linarith : 1 - 2 * ε < 1)])
      linarith
    have hr₀_lt_half : r₀ < 1 / 2 := by
      have : 1 + 2 * r₀ < 2 := by
        rw [hr₀_eq]; exact (Real.sqrt_lt' (by norm_num)).mpr
          (by linarith [(div_lt_iff₀ hden).mpr (by linarith : 1 < 4 * (1 - 2 * ε))])
      linarith
    have hquad : 2 * r₀ * (1 + r₀) = ε * (1 + 2 * r₀) ^ 2 := by
      linarith [(div_eq_iff hden.ne').mp
        (show 1 / (1 - 2 * ε) = (1 + 2 * r₀) ^ 2 by rw [hr₀_eq, Real.sq_sqrt (by positivity)])]
    have hv_r₀ : unpolarizedAuxV (r₀ ^ 2) ε 0 < 0 := by
      rw [unpolarizedAuxV_zero_m₀ (sq_nonneg _), Real.sqrt_sq hr₀_pos.le, hquad]
      linarith [show 0 < ε * r₀ ^ 2 * (r₀ ^ 2 + 4 * r₀ + 2) by positivity,
        show ε * (1 + 2 * r₀) ^ 2 - ε * (1 + r₀) ^ 4 =
          -ε * r₀ ^ 2 * (r₀ ^ 2 + 4 * r₀ + 2) by ring]
    have hr₀_lt_s₂ : r₀ ^ 2 < s₂ := by
      by_contra hle; push Not at hle
      have hr₀_lt_s₄ : r₀ ^ 2 < s₄ := lt_trans (by nlinarith only [hr₀_pos, hr₀_lt_half]) hs₄_gt
      rcases eq_or_lt_of_le hle with heq | hgt
      · linarith [heq ▸ hs₂0]
      · exact strictConcaveOn_not_zero_between hconc hs₂_gt.le hgt hr₀_lt_s₄
          hs₂0.ge hv_r₀.le hs₄0.ge
    refine (lt_div_iff₀' hε_lo).mpr ?_; change r₀ < Real.sqrt s₂
    rw [← Real.sqrt_sq hr₀_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hr₀_lt_s₂
  refine ⟨T₂, T₃, htStar_lt,
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hs₂_gt.le (lt_trans hs₂_lt hs₄_gt)) hε_lo,
    ⟨hs₂_eq ▸ hs₂0, (unpolarizedAuxV_zero_m₀_eq_zero_iff_deriv hε_lo hT₂_pos).mp (hs₂_eq ▸ hs₂0)⟩,
    ⟨hs₄_eq ▸ hs₄0, (unpolarizedAuxV_zero_m₀_eq_zero_iff_deriv hε_lo hT₃_pos).mp (hs₄_eq ▸ hs₄0)⟩,
    fun T hT hor ↦ ?_⟩
  rcases hs_only ((ε * T) ^ 2) (pow_pos (mul_pos hε_lo hT) 2)
    (hor.elim id (unpolarizedAuxV_zero_m₀_eq_zero_iff_deriv hε_lo hT).mpr) with h_eq2 | h_eq4
  · exact Or.inl (mul_left_eq_of_sq_eq hε_lo hT hT₂_pos (by rw [h_eq2, hs₂_eq]))
  · exact Or.inr (mul_left_eq_of_sq_eq hε_lo hT hT₃_pos (by rw [h_eq4, hs₄_eq]))

/-- Zero-bias ($m_0 = 0$) critical threshold $\epsilon = \epsilon_*^{(3)}(0) = 8 / 27$: unique
boundary tangency at $T = 27 / 16$ ($s = 1 / 4$). -/
theorem lemma_tec_zero_m₀_crit :
    ∃! T : ℝ, 0 < T ∧
      unpolarizedAuxV ((epsStar3 0 * T) ^ 2) (epsStar3 0) 0 = 0 ∧
      deriv (fun m' ↦ consistencyGap m' (epsStar3 0) T 0) 0 = 0 := by
  rw [epsStar3_zero]
  have hV2716 : unpolarizedAuxV ((8 / 27 * (27 / 16)) ^ 2) (8 / 27) 0 = 0 := by
    rw [unpolarizedAuxV_zero_m₀ (sq_nonneg _), Real.sqrt_sq (by positivity)]; norm_num
  refine ⟨27 / 16, ⟨by norm_num, hV2716,
    (unpolarizedAuxV_zero_m₀_eq_zero_iff_deriv (by norm_num) (by norm_num)).mp hV2716⟩, ?_⟩
  rintro T ⟨hT, hV0, _⟩
  rw [unpolarizedAuxV_zero_m₀ (sq_nonneg _), Real.sqrt_sq (by positivity)] at hV0
  set u : ℝ := 8 / 27 * T; have hu : 0 < u := by positivity
  have hfac : -(1 / 27) * (1 + u) * (2 * u - 1) ^ 2 * (2 * u + 8) = 0 := by
    linarith [show 2 * u * (1 + u) - (8 / 27) * (1 + u) ^ 4 =
      -(1 / 27) * (1 + u) * (2 * u - 1) ^ 2 * (2 * u + 8) by ring]
  have h1 : -(1 / 27) * (1 + u) * (2 * u - 1) ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_right (by linarith)
  have hu_half : 2 * u - 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by linarith))
  simp only [u] at hu_half; linarith

/-- Zero-bias ($m_0 = 0$) supercritical regime $\epsilon_*^{(3)}(0) < \epsilon < 1 / 2$: no boundary
tangencies for any $T > 0$. -/
theorem lemma_tec_zero_m₀_supercrit {ε : ℝ} (hε_lo : epsStar3 0 < ε) (hε_hi : ε < 1 / 2) :
    ∀ T > 0, unpolarizedAuxV ((ε * T) ^ 2) ε 0 ≠ 0 ∧
      deriv (fun m' ↦ consistencyGap m' ε T 0) 0 ≠ 0 := by
  rw [epsStar3_zero] at hε_lo; have hε : 0 < ε := lt_trans (by norm_num) hε_lo
  intro T hT
  have hne : unpolarizedAuxV ((ε * T) ^ 2) ε 0 ≠ 0 := by
    rw [unpolarizedAuxV_zero_m₀ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    set u : ℝ := ε * T; have hu : 0 < u := by positivity
    have h1 : 54 * u ≤ 8 * (1 + u) ^ 3 := by
      linarith [show 0 ≤ (2 * u - 1) ^ 2 * (2 * u + 8) by positivity,
        show 8 * (1 + u) ^ 3 - 54 * u = (2 * u - 1) ^ 2 * (2 * u + 8) by ring]
    nlinarith only [show 0 < 1 + u by linarith,
      mul_lt_mul_of_pos_right hε_lo (by positivity : 0 < (1 + u) ^ 3), h1,
      show 2 * u * (1 + u) - ε * (1 + u) ^ 4 = (1 + u) * (2 * u - ε * (1 + u) ^ 3) by ring]
  exact ⟨hne, fun hd ↦ hne ((unpolarizedAuxV_zero_m₀_eq_zero_iff_deriv hε hT).mpr hd)⟩

end Papers.arxiv_2107_06667
