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
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Odd Symmetry, Appendix Facts 1–3, and Critical Thresholds $\epsilon_*^{(1)}$

This module formalizes the odd-symmetry reduction (``), the smooth polarized
representation (``), Appendix Facts 1–3 (``), the right-hand boundary
derivative at $m = \epsilon$ (``), and the critical threshold $\epsilon_*^{(1)}(m_0)$
from `arXiv:2107.06667v1`.

## Main declarations

- `Papers.arxiv_2107_06667.consistencyGap_neg`,
  `Papers.arxiv_2107_06667.isPolarizedIncoherentEq_iff_polarizedCoherent_neg`: odd symmetry
  mapping polarized incoherent equilibria to polarized coherent equilibria under $m_0 \mapsto -m_0$.
- `Papers.arxiv_2107_06667.polarizedPhi`, `Papers.arxiv_2107_06667.polarizedGapSmooth`:
  the auxiliary rational profile $\varphi(y) = (y^2 + 1) / (y^2 - 1)^2$ and the smooth polarized
  branch agreeing with `consistencyGap` on $[\epsilon, \infty)$.
- `Papers.arxiv_2107_06667.strictConcaveOn_consistencyGap_Ici`,
  `Papers.arxiv_2107_06667.strictMonoOn_consistencyGap_time`,
  `Papers.arxiv_2107_06667.tendsto_consistencyGap_atTop`: Appendix Facts 1, 2, and 3.
- `Papers.arxiv_2107_06667.polarizedBoundarySlope`,
  `Papers.arxiv_2107_06667.polarizedBoundarySlope_tStar_eq`,
  `Papers.arxiv_2107_06667.polarizedBoundarySlope_tStar_zero_eq`,
  `Papers.arxiv_2107_06667.existsUnique_epsStar1`, `Papers.arxiv_2107_06667.epsStar1`:
  boundary derivative at $m = \epsilon$ and critical threshold $\epsilon_*^{(1)}(m_0)$.

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), Section 3 (``,
  definition of $\epsilon_*^{(1)}$) and Appendix A (Facts 1–3 and equations
  ``–``).

## Formalization Notes

- Equation `` omits the minus sign on the right-hand side of the odd symmetry
  $F(-m, \epsilon, T, -m_0) = -F(m, \epsilon, T, m_0)$.
- Equation `` prints denominator $2\epsilon T + 1$ instead of $(2\epsilon T + 1)^3$
  in $\partial_m F(\epsilon, \epsilon, T, m_0)$, and equation `` prints denominator
  $2\epsilon y$ instead of $2\epsilon y^3$.
- At $m_0 = 0$, $\partial_m^+ F(\epsilon, \epsilon, T^*(\epsilon, 0), 0) = (y - 1)^3 (y + 1) /
  (2\epsilon y^3) > 0$ for all $\epsilon \in (0, 1/2)$, so $\epsilon_*^{(1)}$ exists in
  $(m_0, (1 + m_0) / 2)$ strictly for $m_0 \in (0, 1)$.
-/

public section

namespace Papers.arxiv_2107_06667

open Set Filter Topology

/-! ### Odd symmetry (``) -/

/-- Odd symmetry of the MFG consistency left-hand side under $(m, m_0) \mapsto (-m, -m_0)$. -/
theorem consistencyLHS_neg (m ε T m₀ : ℝ) :
    consistencyLHS (-m) ε T (-m₀) = -consistencyLHS m ε T m₀ := by
  have h1 : -m + ε = -(m - ε) := by ring
  have h2 : -m - ε = -(m + ε) := by ring
  simp only [consistencyLHS_apply, h1, h2, Real.sign_neg, abs_neg]
  ring

/-- Odd symmetry of the literal printed consistency left-hand side `consistencyLHSPrinted`. -/
theorem consistencyLHSPrinted_neg (m ε T m₀ : ℝ) :
    consistencyLHSPrinted (-m) ε T (-m₀) = -consistencyLHSPrinted m ε T m₀ := by
  have h1 : -m + ε = -(m - ε) := by ring
  have h2 : -m - ε = -(m + ε) := by ring
  simp only [consistencyLHSPrinted_def, h1, h2, Real.sign_neg, abs_neg]
  ring

/-- Odd symmetry of the consistency gap $F(-m, \epsilon, T, -m_0) = -F(m, \epsilon, T, m_0)$,
correcting the missing minus sign in equation ``. -/
theorem consistencyGap_neg (m ε T m₀ : ℝ) :
    consistencyGap (-m) ε T (-m₀) = -consistencyGap m ε T m₀ := by
  simp only [consistencyGap_apply, consistencyLHS_neg]
  ring

/-- Polarized incoherent equilibria in $[-1, -\epsilon)$ correspond under $m \mapsto -m$ and
$m_0 \mapsto -m_0$ to polarized coherent equilibria in $(\epsilon, 1]$. -/
theorem isPolarizedIncoherentEq_iff_polarizedCoherent_neg (ε T m₀ m : ℝ) :
    IsPolarizedIncoherentEq ε T m₀ m ↔ IsPolarizedCoherentEq ε T (-m₀) (-m) := by
  simp only [isPolarizedIncoherentEq_iff, isPolarizedCoherentEq_iff, mem_Ico, mem_Ioc,
    consistencyGap_neg, neg_eq_zero]
  constructor
  · rintro ⟨⟨hm1, hm2⟩, hF⟩; exact ⟨⟨by linarith, by linarith⟩, hF⟩
  · rintro ⟨⟨hm1, hm2⟩, hF⟩; exact ⟨⟨by linarith, by linarith⟩, hF⟩

/-! ### Smooth polarized representation and Appendix Facts 1–3 -/

/-- Auxiliary rational function $\varphi(y) = (y^2 + 1) / (y^2 - 1)^2$ on $(1, \infty)$. -/
noncomputable def polarizedPhi (y : ℝ) : ℝ :=
  (y ^ 2 + 1) / (y ^ 2 - 1) ^ 2

/-- Definitional equality for `polarizedPhi`. -/
theorem polarizedPhi_def (y : ℝ) : polarizedPhi y = (y ^ 2 + 1) / (y ^ 2 - 1) ^ 2 := by rfl

@[simp]
theorem polarizedPhi_apply (y : ℝ) : polarizedPhi y = (y ^ 2 + 1) / (y ^ 2 - 1) ^ 2 := by rfl

/-- Smooth polarized branch $1 - m - \frac{1 - m_0}{\epsilon^2 T^2}
\varphi\left(\frac{1 + m T}{\epsilon T}\right)$, agreeing with `consistencyGap` on
$[\epsilon, \infty)$ for $\epsilon, T > 0$. -/
noncomputable def polarizedGapSmooth (m ε T m₀ : ℝ) : ℝ :=
  1 - m - ((1 - m₀) / (ε ^ 2 * T ^ 2)) * polarizedPhi ((1 + m * T) / (ε * T))

/-- Definitional equality for `polarizedGapSmooth`. -/
theorem polarizedGapSmooth_def (m ε T m₀ : ℝ) :
    polarizedGapSmooth m ε T m₀ =
      1 - m - ((1 - m₀) / (ε ^ 2 * T ^ 2)) * polarizedPhi ((1 + m * T) / (ε * T)) := by rfl

@[simp]
theorem polarizedGapSmooth_apply (m ε T m₀ : ℝ) :
    polarizedGapSmooth m ε T m₀ =
      1 - m - ((1 - m₀) / (ε ^ 2 * T ^ 2)) * polarizedPhi ((1 + m * T) / (ε * T)) := by rfl

/-- Rational form of `polarizedGapSmooth` valid without dividing by $T$. -/
theorem polarizedGapSmooth_eq_rational {m ε T m₀ : ℝ} (hε : ε ≠ 0) (hT : T ≠ 0) :
    polarizedGapSmooth m ε T m₀ =
      1 - m - (1 - m₀) * ((1 + m * T) ^ 2 + ε ^ 2 * T ^ 2) /
        ((1 + m * T) ^ 2 - ε ^ 2 * T ^ 2) ^ 2 := by
  simp only [polarizedGapSmooth_apply, polarizedPhi_apply]
  field_simp [hε, hT]

/-- Closed-form expression for `consistencyGap` along the diagonal $m = \epsilon$. -/
theorem consistencyGap_self {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    consistencyGap ε ε T m₀ =
      (1 + m₀) / 2 - (1 - m₀) / (2 * (2 * ε * T + 1) ^ 2) - ε := by
  have h1 : ε + ε = 2 * ε := by ring
  have h2 : ε - ε = 0 := sub_self ε
  have hpos1 : 0 < 2 * ε := by linarith
  have hpos2 : 0 < 2 * ε * T + 1 := by nlinarith
  simp only [consistencyGap_apply, consistencyLHS_apply, h1, h2, Real.sign_of_pos hpos1,
    abs_of_pos hpos1, Real.sign_zero, abs_zero, zero_mul, zero_add, one_pow]
  field_simp [hpos2.ne']; ring

/-- Algebraic representation of `consistencyGap` via `polarizedGapSmooth` on $[\epsilon, \infty)$
for $\epsilon, T > 0$ (equation ``). -/
theorem consistencyGap_eq_polarizedGapSmooth {m ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm : ε ≤ m) :
    consistencyGap m ε T m₀ = polarizedGapSmooth m ε T m₀ := by
  rw [polarizedGapSmooth_eq_rational hε.ne' hT.ne']
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [consistencyGap_self hε hT.le]
    have hpos : 0 < 2 * ε * T + 1 := by nlinarith
    have hdiff : (1 + ε * T) ^ 2 - ε ^ 2 * T ^ 2 = 2 * ε * T + 1 := by ring
    rw [hdiff]; field_simp [hpos.ne']; ring
  · have hp : 0 < m + ε := by linarith
    have hq : 0 < m - ε := sub_pos.mpr hlt
    have ha : 0 < (m + ε) * T + 1 := by nlinarith
    have hb : 0 < (m - ε) * T + 1 := by nlinarith
    have hdiff : (1 + m * T) ^ 2 - ε ^ 2 * T ^ 2 = ((m + ε) * T + 1) * ((m - ε) * T + 1) := by
      ring
    simp only [consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
      Real.sign_of_pos hq, abs_of_pos hq]
    rw [hdiff]; field_simp [ha.ne', hb.ne']; ring

/-- Boundary value of `consistencyGap` at $m = 1$ for $0 < \epsilon < 1$, $T > 0$,
and $m_0 \le 1$. -/
theorem consistencyGap_one_nonpos {ε T m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T)
    (hm₀ : m₀ ≤ 1) :
    consistencyGap 1 ε T m₀ ≤ 0 := by
  have hp : 0 < 1 + ε := by linarith
  have hq : 0 < 1 - ε := by linarith
  have ha : 0 < (1 + ε) * T + 1 := by nlinarith
  have hb : 0 < (1 - ε) * T + 1 := by nlinarith
  simp only [consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
    Real.sign_of_pos hq, abs_of_pos hq]
  have hid :
      (1 / 2 : ℝ) *
          (1 * (1 - 1 / ((1 + ε) * T + 1) ^ 2) + m₀ / ((1 + ε) * T + 1) ^ 2 +
            (1 * (1 - 1 / ((1 - ε) * T + 1) ^ 2) + m₀ / ((1 - ε) * T + 1) ^ 2)) - 1 =
        -((1 - m₀) / 2) * (1 / ((1 + ε) * T + 1) ^ 2 + 1 / ((1 - ε) * T + 1) ^ 2) := by
    field_simp [ha.ne', hb.ne']; ring
  rw [hid]
  have hsum : 0 < 1 / ((1 + ε) * T + 1) ^ 2 + 1 / ((1 - ε) * T + 1) ^ 2 := by positivity
  nlinarith

/-- Strict negativity at $m = 1$ when $m_0 < 1$. -/
theorem consistencyGap_one_neg {ε T m₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hT : 0 < T)
    (hm₀ : m₀ < 1) :
    consistencyGap 1 ε T m₀ < 0 := by
  have hp : 0 < 1 + ε := by linarith
  have hq : 0 < 1 - ε := by linarith
  have ha : 0 < (1 + ε) * T + 1 := by nlinarith
  have hb : 0 < (1 - ε) * T + 1 := by nlinarith
  simp only [consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
    Real.sign_of_pos hq, abs_of_pos hq]
  have hid :
      (1 / 2 : ℝ) *
          (1 * (1 - 1 / ((1 + ε) * T + 1) ^ 2) + m₀ / ((1 + ε) * T + 1) ^ 2 +
            (1 * (1 - 1 / ((1 - ε) * T + 1) ^ 2) + m₀ / ((1 - ε) * T + 1) ^ 2)) - 1 =
        -((1 - m₀) / 2) * (1 / ((1 + ε) * T + 1) ^ 2 + 1 / ((1 - ε) * T + 1) ^ 2) := by
    field_simp [ha.ne', hb.ne']; ring
  rw [hid]
  have hsum : 0 < 1 / ((1 + ε) * T + 1) ^ 2 + 1 / ((1 - ε) * T + 1) ^ 2 := by positivity
  nlinarith

/-- First derivative of `polarizedPhi` on $(1, \infty)$ (equation ``). -/
theorem hasDerivAt_polarizedPhi {y : ℝ} (hy : 1 < y) :
    HasDerivAt polarizedPhi (-2 * y * (3 + y ^ 2) / (y ^ 2 - 1) ^ 3) y := by
  have hne : y ^ 2 - 1 ≠ 0 := by nlinarith
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).add_const (1 : ℝ)
  have hbase : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).sub_const (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) (2 * (y ^ 2 - 1) ^ 1 * (2 * y)) y :=
    hbase.pow 2
  change HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 1) / (x ^ 2 - 1) ^ 2) _ y
  convert hnum.div hden (pow_ne_zero 2 hne) using 1
  field_simp [hne]; ring

/-- `polarizedPhi` is strictly decreasing on $(1, \infty)$. -/
theorem strictAntiOn_polarizedPhi : StrictAntiOn polarizedPhi (Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1)
    (fun y hy ↦ (hasDerivAt_polarizedPhi hy).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [interior_Ioi] at hy
  rw [(hasDerivAt_polarizedPhi hy).deriv]
  have hy1 : 1 < y := mem_Ioi.mp hy
  exact div_neg_of_neg_of_pos (by nlinarith) (pow_pos (by nlinarith) 3)

/-- Second derivative of `polarizedPhi` on $(1, \infty)$ (equation ``). -/
theorem hasDerivAt_deriv_polarizedPhi {y : ℝ} (hy : 1 < y) :
    HasDerivAt (deriv polarizedPhi) (6 * (y ^ 4 + 6 * y ^ 2 + 1) / (y ^ 2 - 1) ^ 4) y := by
  have hne : y ^ 2 - 1 ≠ 0 := by nlinarith
  have hnum1 : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) y := by
    simpa using (hasDerivAt_id y).const_mul (-2 : ℝ)
  have hnum2 : HasDerivAt (fun x : ℝ ↦ 3 + x ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (3 : ℝ)
  have hnum : HasDerivAt (fun x : ℝ ↦ -2 * x * (3 + x ^ 2))
      ((-2) * (3 + y ^ 2) + (-2 * y) * (2 * y)) y := hnum1.mul hnum2
  have hbase : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).sub_const (1 : ℝ)
  have hd : HasDerivAt (fun x : ℝ ↦ -2 * x * (3 + x ^ 2) / (x ^ 2 - 1) ^ 3)
      (6 * (y ^ 4 + 6 * y ^ 2 + 1) / (y ^ 2 - 1) ^ 4) y := by
    convert hnum.div (hbase.pow 3) (pow_ne_zero 3 hne) using 1
    simp only [Pi.pow_apply]; field_simp [hne]; ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hy] with x hx
  exact (hasDerivAt_polarizedPhi hx).deriv

/-- `polarizedPhi` is strictly convex on $(1, \infty)$ (Appendix Fact 1). -/
theorem strictConvexOn_polarizedPhi : StrictConvexOn ℝ (Ioi 1) polarizedPhi := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 1)
    (fun y hy ↦ (hasDerivAt_polarizedPhi hy).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [interior_Ioi] at hy
  have hy1 : 1 < y := mem_Ioi.mp hy
  change 0 < deriv (deriv polarizedPhi) y
  rw [(hasDerivAt_deriv_polarizedPhi hy1).deriv]
  exact div_pos (by positivity) (pow_pos (by nlinarith) 4)

/-- Appendix Fact 1 (smooth branch): $m \mapsto \mathrm{polarizedGapSmooth}(m, \epsilon, T, m_0)$ is
strictly concave on $[\epsilon, \infty)$ for $\epsilon, T > 0$ and $m_0 < 1$. -/
theorem strictConcaveOn_polarizedGapSmooth {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm₀ : m₀ < 1) :
    StrictConcaveOn ℝ (Ici ε) (fun m ↦ polarizedGapSmooth m ε T m₀) := by
  refine ⟨convex_Ici ε, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hεT : 0 < ε * T := mul_pos hε hT
  have hx' : 1 < (1 + x * T) / (ε * T) := by rw [one_lt_div hεT]; nlinarith [mem_Ici.mp hx]
  have hy' : 1 < (1 + y * T) / (ε * T) := by rw [one_lt_div hεT]; nlinarith [mem_Ici.mp hy]
  have hne : (1 + x * T) / (ε * T) ≠ (1 + y * T) / (ε * T) := fun h ↦
    hxy (mul_right_cancel₀ hT.ne' (add_left_cancel ((div_left_inj₀ hεT.ne').mp h)))
  have hlin : (1 + (a * x + b * y) * T) / (ε * T) =
      a * ((1 + x * T) / (ε * T)) + b * ((1 + y * T) / (ε * T)) := by
    calc (1 + (a * x + b * y) * T) / (ε * T)
        = (a + b + (a * x + b * y) * T) / (ε * T) := by rw [hab]
      _ = a * ((1 + x * T) / (ε * T)) + b * ((1 + y * T) / (ε * T)) := by ring
  have hconv := strictConvexOn_polarizedPhi.2 hx' hy' hne ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  rw [← hlin] at hconv
  have hc : 0 < (1 - m₀) / (ε ^ 2 * T ^ 2) := by positivity
  simp only [polarizedGapSmooth_apply]
  have haff : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    calc a * (1 - x) + b * (1 - y) = (a + b) - (a * x + b * y) := by ring
      _ = 1 - (a * x + b * y) := by rw [hab]
  nlinarith

/-- Appendix Fact 1: $m \mapsto F(m, \epsilon, T, m_0)$ is strictly concave on $[\epsilon, \infty)$
for $\epsilon, T > 0$ and $m_0 < 1$. -/
theorem strictConcaveOn_consistencyGap_Ici {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm₀ : m₀ < 1) :
    StrictConcaveOn ℝ (Ici ε) (fun m ↦ consistencyGap m ε T m₀) := by
  refine ⟨convex_Ici ε, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hmem : a • x + b • y ∈ Ici ε := (convex_Ici ε) hx hy ha.le hb.le hab
  dsimp only
  rw [consistencyGap_eq_polarizedGapSmooth hε hT hx,
    consistencyGap_eq_polarizedGapSmooth hε hT hy,
    consistencyGap_eq_polarizedGapSmooth hε hT hmem]
  exact (strictConcaveOn_polarizedGapSmooth hε hT hm₀).2 hx hy hxy ha hb hab

/-- Appendix Fact 1 restricted to $(\epsilon, 1]$. -/
theorem strictConcaveOn_consistencyGap_Ioc {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm₀ : m₀ < 1) :
    StrictConcaveOn ℝ (Ioc ε 1) (fun m ↦ consistencyGap m ε T m₀) := by
  refine ⟨convex_Ioc ε 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  exact (strictConcaveOn_consistencyGap_Ici hε hT hm₀).2
    (le_of_lt hx.1) (le_of_lt hy.1) hxy ha hb hab

/-- A strictly concave function cannot vanish at three ordered points of its domain. -/
theorem strictConcave_no_three_zeros {D : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ D f) {m₁ m₂ m₃ : ℝ} (hm₁ : m₁ ∈ D) (hm₃ : m₃ ∈ D)
    (h12 : m₁ < m₂) (h23 : m₂ < m₃) (hz₁ : f m₁ = 0) (hz₂ : f m₂ = 0) (hz₃ : f m₃ = 0) :
    False := by
  have h13 : 0 < m₃ - m₁ := by linarith
  set a : ℝ := (m₃ - m₂) / (m₃ - m₁)
  set b : ℝ := (m₂ - m₁) / (m₃ - m₁)
  have hab : a + b = 1 := by
    have hnum : (m₃ - m₂) + (m₂ - m₁) = m₃ - m₁ := by ring
    simp only [a, b, ← add_div, hnum, div_self h13.ne']
  have hcomb : a • m₁ + b • m₃ = m₂ := by
    simp only [smul_eq_mul, a, b]; field_simp [h13.ne']; ring
  have hlt := hf.2 hm₁ hm₃ (by linarith) (div_pos (by linarith) h13) (div_pos (by linarith) h13) hab
  rw [hcomb, hz₁, hz₂, hz₃] at hlt
  simp only [smul_zero, add_zero, lt_self_iff_false] at hlt

/-- If a strictly concave function satisfies $f(x_0) \ge 0$ and $f(x_1) \le 0$ for $x_0 < x_1$,
then $f(x) < 0$ for all $x > x_1$ in its domain. -/
theorem strictConcave_neg_right_of_nonneg_nonpos {D : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ D f) {x₀ x₁ x : ℝ} (hx₀ : x₀ ∈ D) (hx : x ∈ D)
    (h01 : x₀ < x₁) (h1x : x₁ < x) (hf₀ : 0 ≤ f x₀) (hf₁ : f x₁ ≤ 0) :
    f x < 0 := by
  have h0x : 0 < x - x₀ := by linarith
  set a : ℝ := (x - x₁) / (x - x₀)
  set b : ℝ := (x₁ - x₀) / (x - x₀)
  have ha : 0 < a := div_pos (by linarith) h0x
  have hb : 0 < b := div_pos (by linarith) h0x
  have hab : a + b = 1 := by
    have hnum : (x - x₁) + (x₁ - x₀) = x - x₀ := by ring
    simp only [a, b, ← add_div, hnum, div_self h0x.ne']
  have hcomb : a • x₀ + b • x = x₁ := by
    simp only [smul_eq_mul, a, b]; field_simp [h0x.ne']; ring
  have hlt := hf.2 hx₀ hx (by linarith) ha hb hab
  rw [hcomb] at hlt; simp only [smul_eq_mul] at hlt; nlinarith

/-- Consequence of Fact 1: there are at most two polarized coherent equilibria
in $(\epsilon, 1]$. -/
theorem polarizedCoherentEq_at_most_two {ε T m₀ m₁ m₂ m₃ : ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hm₀ : m₀ < 1) (h1 : IsPolarizedCoherentEq ε T m₀ m₁)
    (h2 : IsPolarizedCoherentEq ε T m₀ m₂) (h3 : IsPolarizedCoherentEq ε T m₀ m₃)
    (h12 : m₁ < m₂) (h23 : m₂ < m₃) : False := by
  rw [isPolarizedCoherentEq_iff] at h1 h2 h3
  exact strictConcave_no_three_zeros (strictConcaveOn_consistencyGap_Ioc hε hT hm₀)
    h1.1 h3.1 h12 h23 h1.2 h2.2 h3.2

private theorem fact2_poly_pos {m ε T : ℝ} (hε : 0 < ε) (hm : ε < m) (hT : 0 < T) :
    0 < m * (1 + T * m) ^ 3 - 3 * ε ^ 2 * T * (1 + T * m) - ε ^ 4 * T ^ 3 := by
  set u : ℝ := ε * T
  set v : ℝ := (m - ε) * T
  have hu : 0 < u := mul_pos hε hT
  have hv : 0 < v := mul_pos (sub_pos.mpr hm) hT
  have hprod : T * (m * (1 + T * m) ^ 3 - 3 * ε ^ 2 * T * (1 + T * m) - ε ^ 4 * T ^ 3) =
      u + v * (1 + 6 * u + 6 * u ^ 2 + 4 * u ^ 3 +
        (3 + 9 * u + 6 * u ^ 2) * v + (3 + 4 * u) * v ^ 2 + v ^ 3) := by
    simp only [u, v]; ring
  have hrhs : 0 < u + v * (1 + 6 * u + 6 * u ^ 2 + 4 * u ^ 3 +
      (3 + 9 * u + 6 * u ^ 2) * v + (3 + 4 * u) * v ^ 2 + v ^ 3) := by positivity
  rw [← hprod] at hrhs
  exact pos_of_mul_pos_right hrhs hT.le

/-- Appendix Fact 2 (interior case $m > \epsilon$): $T \mapsto F(m, \epsilon, T, m_0)$ is strictly
increasing on $[0, \infty)$ for $0 < \epsilon < m$ and $m_0 < 1$. -/
theorem strictMonoOn_consistencyGap_time {m ε m₀ : ℝ} (hε : 0 < ε) (hm : ε < m) (hm₀ : m₀ < 1) :
    StrictMonoOn (fun T ↦ consistencyGap m ε T m₀) (Ici 0) := by
  let g : ℝ → ℝ := fun T ↦
    1 - m - (1 - m₀) * ((1 + m * T) ^ 2 + ε ^ 2 * T ^ 2) / ((1 + m * T) ^ 2 - ε ^ 2 * T ^ 2) ^ 2
  have hg_eq : ∀ T ∈ Ici (0 : ℝ), consistencyGap m ε T m₀ = g T := by
    intro T hT
    rcases eq_or_lt_of_le (mem_Ici.mp hT) with rfl | hTpos
    · have hp : 0 < m + ε := by linarith
      have hq : 0 < m - ε := sub_pos.mpr hm
      simp only [g, consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
        Real.sign_of_pos hq, abs_of_pos hq]; ring
    · rw [consistencyGap_eq_polarizedGapSmooth hε hTpos hm.le,
        polarizedGapSmooth_eq_rational hε.ne' hTpos.ne']
  have hden_pos : ∀ T : ℝ, 0 ≤ T → 0 < (1 + m * T) ^ 2 - ε ^ 2 * T ^ 2 := by
    intro T hT
    have : (1 + m * T) ^ 2 - ε ^ 2 * T ^ 2 = ((m + ε) * T + 1) * ((m - ε) * T + 1) := by ring
    rw [this]
    have ha : 0 < (m + ε) * T + 1 := by nlinarith
    have hb : 0 < (m - ε) * T + 1 := by nlinarith
    exact mul_pos ha hb
  have hderiv : ∀ T : ℝ, 0 ≤ T → HasDerivAt g
      (2 * (1 - m₀) * (m * (1 + T * m) ^ 3 - 3 * ε ^ 2 * T * (1 + T * m) - ε ^ 4 * T ^ 3) /
        ((1 + m * T) ^ 2 - ε ^ 2 * T ^ 2) ^ 3) T := by
    intro T hT
    have hdne : (1 + m * T) ^ 2 - ε ^ 2 * T ^ 2 ≠ 0 := (hden_pos T hT).ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + m * t) m T := by
      simpa using ((hasDerivAt_id T).const_mul m).const_add (1 : ℝ)
    have hsq1 : HasDerivAt (fun t : ℝ ↦ (1 + m * t) ^ 2) (2 * (1 + m * T) ^ 1 * m) T :=
      hlin.pow 2
    have hsq2 : HasDerivAt (fun t : ℝ ↦ ε ^ 2 * t ^ 2) (ε ^ 2 * (2 * T)) T := by
      simpa using ((hasDerivAt_pow 2 T).const_mul (ε ^ 2))
    have hden : HasDerivAt (fun t : ℝ ↦ ((1 + m * t) ^ 2 - ε ^ 2 * t ^ 2) ^ 2)
        (2 * ((1 + m * T) ^ 2 - ε ^ 2 * T ^ 2) ^ 1 *
          (2 * (1 + m * T) ^ 1 * m - ε ^ 2 * (2 * T))) T :=
      (hsq1.sub hsq2).pow 2
    have hdiv := ((hsq1.add hsq2).const_mul (1 - m₀)).div hden (pow_ne_zero 2 hdne)
    have hsub : HasDerivAt
        ((fun _ : ℝ ↦ 1 - m) -
          (fun y : ℝ ↦ (1 - m₀) *
            (((fun t : ℝ ↦ (1 + m * t) ^ 2) + fun t : ℝ ↦ ε ^ 2 * t ^ 2 : ℝ → ℝ) y)) /
            fun t : ℝ ↦ ((1 + m * t) ^ 2 - ε ^ 2 * t ^ 2) ^ 2)
        (2 * (1 - m₀) * (m * (1 + T * m) ^ 3 - 3 * ε ^ 2 * T * (1 + T * m) - ε ^ 4 * T ^ 3) /
          ((1 + m * T) ^ 2 - ε ^ 2 * T ^ 2) ^ 3) T := by
      convert (hasDerivAt_const T (1 - m)).sub hdiv using 1
      simp only [Pi.add_apply]; field_simp [hdne]; ring
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp only [g, Pi.sub_apply, Pi.add_apply, Pi.div_apply])
  have hg_mono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun T hT ↦ (hderiv T hT).continuousAt.continuousWithinAt) ?_
    intro T hT; rw [interior_Ici] at hT; rw [(hderiv T hT.le).deriv]
    exact div_pos (mul_pos (by linarith) (fact2_poly_pos hε hm hT))
      (pow_pos (hden_pos T hT.le) 3)
  exact hg_mono.congr fun T hT ↦ (hg_eq T hT).symm

/-- Appendix Fact 2 (boundary case $m = \epsilon$): $T \mapsto F(\epsilon, \epsilon, T, m_0)$ is
strictly increasing on $[0, \infty)$ for $\epsilon > 0$ and $m_0 < 1$. -/
theorem strictMonoOn_consistencyGap_self_time {ε m₀ : ℝ} (hε : 0 < ε) (hm₀ : m₀ < 1) :
    StrictMonoOn (fun T ↦ consistencyGap ε ε T m₀) (Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  dsimp only
  rw [consistencyGap_self hε hT₁, consistencyGap_self hε hT₂]
  have h1 : 0 < 2 * ε * T₁ + 1 := by nlinarith [mem_Ici.mp hT₁]
  have h2 : 2 * ε * T₁ + 1 < 2 * ε * T₂ + 1 := by nlinarith
  have hsq : (2 * ε * T₁ + 1) ^ 2 < (2 * ε * T₂ + 1) ^ 2 := by nlinarith
  have hdiv : (1 - m₀) / (2 * (2 * ε * T₂ + 1) ^ 2) <
      (1 - m₀) / (2 * (2 * ε * T₁ + 1) ^ 2) :=
    div_lt_div_of_pos_left (sub_pos.mpr hm₀) (by positivity) (by linarith)
  linarith

/-- Appendix Fact 3(a): $\lim_{T \downarrow 0} F(m, \epsilon, T, m_0) = m_0 - m$ for
$m > \epsilon > 0$. -/
theorem tendsto_consistencyGap_nhdsGT_zero {m ε m₀ : ℝ} (hε : 0 < ε) (hm : ε < m) :
    Tendsto (fun T ↦ consistencyGap m ε T m₀) (𝓝[>] 0) (𝓝 (m₀ - m)) := by
  let g : ℝ → ℝ := fun T ↦
    1 - m - (1 - m₀) * ((1 + m * T) ^ 2 + ε ^ 2 * T ^ 2) / ((1 + m * T) ^ 2 - ε ^ 2 * T ^ 2) ^ 2
  have hcongr : (fun T ↦ consistencyGap m ε T m₀) =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    rw [consistencyGap_eq_polarizedGapSmooth hε (mem_Ioi.mp hT) hm.le,
      polarizedGapSmooth_eq_rational hε.ne' (mem_Ioi.mp hT).ne']
  have hcont : ContinuousAt g 0 :=
    ContinuousAt.sub continuousAt_const (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
  have hval : g 0 = m₀ - m := by simp [g]
  rw [← hval]
  exact hcont.continuousWithinAt.tendsto.congr' hcongr.symm

/-- Appendix Fact 3(b): $\lim_{T \to +\infty} F(\epsilon, \epsilon, T, m_0) =
\frac{1 + m_0 - 2\epsilon}{2}$ for $\epsilon > 0$. -/
theorem tendsto_consistencyGap_self_atTop {ε m₀ : ℝ} (hε : 0 < ε) :
    Tendsto (fun T ↦ consistencyGap ε ε T m₀) atTop (𝓝 ((1 + m₀ - 2 * ε) / 2)) := by
  have hcongr : (fun T ↦ consistencyGap ε ε T m₀) =ᶠ[atTop]
      fun T ↦ (1 + m₀) / 2 - (1 - m₀) / (2 * (2 * ε * T + 1) ^ 2) - ε := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; exact consistencyGap_self hε hT
  have hlin : Tendsto (fun T : ℝ ↦ 2 * ε * T + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_id.const_mul_atTop (by linarith))
  have hsq : Tendsto (fun T : ℝ ↦ 2 * (2 * ε * T + 1) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num)).comp hlin).const_mul_atTop (by norm_num)
  have hlim := ((tendsto_const_nhds (x := (1 + m₀) / 2)).sub
    ((tendsto_const_nhds (x := 1 - m₀)).div_atTop hsq)).sub
    (tendsto_const_nhds (x := ε))
  have heq : (1 + m₀) / 2 - 0 - ε = (1 + m₀ - 2 * ε) / 2 := by ring
  rw [← heq]
  exact hlim.congr' hcongr.symm

/-- Appendix Fact 3(c): $\lim_{T \to +\infty} F(m, \epsilon, T, m_0) = 1 - m$ for
$m > \epsilon > 0$. -/
theorem tendsto_consistencyGap_atTop {m ε m₀ : ℝ} (hε : 0 < ε) (hm : ε < m) :
    Tendsto (fun T ↦ consistencyGap m ε T m₀) atTop (𝓝 (1 - m)) := by
  have hcongr : (fun T ↦ consistencyGap m ε T m₀) =ᶠ[atTop]
      fun T ↦ polarizedGapSmooth m ε T m₀ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact consistencyGap_eq_polarizedGapSmooth hε hT hm.le
  have harg_eq : (fun T ↦ (1 + m * T) / (ε * T)) =ᶠ[atTop] fun T ↦ m / ε + 1 / (ε * T) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT; field_simp [hε.ne', hT.ne']; ring
  have harg : Tendsto (fun T ↦ (1 + m * T) / (ε * T)) atTop (𝓝 (m / ε)) := by
    have hlim := (tendsto_const_nhds (x := m / ε)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_id.const_mul_atTop hε))
    rw [add_zero] at hlim; exact hlim.congr' harg_eq.symm
  have hphi : Tendsto (fun T ↦ polarizedPhi ((1 + m * T) / (ε * T))) atTop
      (𝓝 (polarizedPhi (m / ε))) :=
    (hasDerivAt_polarizedPhi ((one_lt_div hε).mpr hm)).continuousAt.tendsto.comp harg
  have hpref : Tendsto (fun T : ℝ ↦ (1 - m₀) / (ε ^ 2 * T ^ 2)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 1 - m₀)).div_atTop
      ((tendsto_pow_atTop (by norm_num)).const_mul_atTop (sq_pos_of_pos hε))
  have hlim : Tendsto (fun T ↦ polarizedGapSmooth m ε T m₀) atTop (𝓝 (1 - m)) := by
    simpa only [polarizedGapSmooth_def, Pi.sub_apply, Pi.mul_apply, zero_mul, sub_zero] using
      (tendsto_const_nhds (x := 1 - m)).sub (hpref.mul hphi)
  exact hlim.congr' hcongr.symm

/-! ### Boundary slope at $m = \epsilon$ and critical threshold $\epsilon_*^{(1)}$ -/

/-- Corrected right-hand derivative $\partial_m^+ F(\epsilon, \epsilon, T, m_0)$ along the
boundary $m = \epsilon$ (equation ``, with cubic denominator $(2\epsilon T + 1)^3$). -/
noncomputable def polarizedBoundarySlope (ε T m₀ : ℝ) : ℝ :=
  -1 + 2 * (1 - m₀) * T * (ε * T + 1) * (4 * ε ^ 2 * T ^ 2 + 2 * ε * T + 1) /
    (2 * ε * T + 1) ^ 3

/-- Definitional equality for `polarizedBoundarySlope`. -/
theorem polarizedBoundarySlope_def (ε T m₀ : ℝ) :
    polarizedBoundarySlope ε T m₀ =
      -1 + 2 * (1 - m₀) * T * (ε * T + 1) * (4 * ε ^ 2 * T ^ 2 + 2 * ε * T + 1) /
        (2 * ε * T + 1) ^ 3 := by rfl

@[simp]
theorem polarizedBoundarySlope_apply (ε T m₀ : ℝ) :
    polarizedBoundarySlope ε T m₀ =
      -1 + 2 * (1 - m₀) * T * (ε * T + 1) * (4 * ε ^ 2 * T ^ 2 + 2 * ε * T + 1) /
        (2 * ε * T + 1) ^ 3 := by rfl

/-- Right-hand derivative of $m \mapsto F(m, \epsilon, T, m_0)$ on $[\epsilon, \infty)$ at
$m = \epsilon$ equals `polarizedBoundarySlope` for $\epsilon, T > 0$. -/
theorem hasDerivWithinAt_consistencyGap_self {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    HasDerivWithinAt (fun m ↦ consistencyGap m ε T m₀)
      (polarizedBoundarySlope ε T m₀) (Ici ε) ε := by
  have hεT : 0 < ε * T := mul_pos hε hT
  have hy : 1 < (1 + ε * T) / (ε * T) := by rw [one_lt_div hεT]; linarith
  have harg : HasDerivAt (fun m : ℝ ↦ (1 + m * T) / (ε * T)) (T / (ε * T)) ε := by
    simpa using (((hasDerivAt_id ε).mul_const T).const_add (1 : ℝ)).div_const (ε * T)
  have hd := ((hasDerivAt_const ε (1 : ℝ)).sub (hasDerivAt_id ε)).sub
    (((hasDerivAt_polarizedPhi hy).comp ε harg).const_mul ((1 - m₀) / (ε ^ 2 * T ^ 2)))
  have h2εT : 0 < 2 * ε * T + 1 := by linarith
  have hdiff : ((1 + ε * T) / (ε * T)) ^ 2 - 1 = (2 * ε * T + 1) / (ε ^ 2 * T ^ 2) := by
    field_simp [hε.ne', hT.ne']; ring
  have hsmooth : HasDerivAt (fun m ↦ polarizedGapSmooth m ε T m₀)
      (polarizedBoundarySlope ε T m₀) ε := by
    have hfn : ((fun _ : ℝ ↦ (1 : ℝ)) - id - fun y : ℝ ↦
        (1 - m₀) / (ε ^ 2 * T ^ 2) * (polarizedPhi ∘ fun m : ℝ ↦ (1 + m * T) / (ε * T)) y) =
        fun m ↦ polarizedGapSmooth m ε T m₀ := by
      ext m; simp only [polarizedGapSmooth_def, Pi.sub_apply, id_eq, Function.comp_apply]
    rw [hfn] at hd
    convert hd using 1
    simp only [polarizedBoundarySlope_apply]; rw [hdiff]; field_simp [hε.ne', hT.ne', h2εT.ne']
    ring
  exact hsmooth.hasDerivWithinAt.congr
    (fun m hm ↦ consistencyGap_eq_polarizedGapSmooth hε hT hm)
    (consistencyGap_eq_polarizedGapSmooth hε hT le_rfl)

/-- Right-hand difference-quotient limit of $m \mapsto F(m, \epsilon, T, m_0)$ at $m = \epsilon$. -/
theorem tendsto_consistencyGap_slope_nhdsGT {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    Tendsto (fun x ↦ (consistencyGap x ε T m₀ - consistencyGap ε ε T m₀) / (x - ε))
      (𝓝[>] ε) (𝓝 (polarizedBoundarySlope ε T m₀)) := by
  have hd := (hasDerivWithinAt_consistencyGap_self (m₀ := m₀) hε hT).mono Ioi_subset_Ici_self
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd
  have hset : Ioi ε \ {ε} = Ioi ε := by
    ext x; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_gt
  rw [hset] at h1
  have hslope_fn : slope (fun m ↦ consistencyGap m ε T m₀) ε =
      fun x ↦ (consistencyGap x ε T m₀ - consistencyGap ε ε T m₀) / (x - ε) := by
    ext x; simp [slope_def_field]
  rwa [hslope_fn] at h1

/-- If $F(\epsilon, \epsilon, T, \mu) \ge 0$ and $\partial_m^+ F(\epsilon, \epsilon, T, \mu) > 0$,
then there exists $m_p \in (\epsilon, 1)$ with $F(m_p, \epsilon, T, \mu) > 0$. -/
theorem exists_pos_of_self_nonneg_slope_pos {ε T μ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hT : 0 < T) (hself : 0 ≤ consistencyGap ε ε T μ)
    (hslope : 0 < polarizedBoundarySlope ε T μ) :
    ∃ mp ∈ Ioo ε 1, 0 < consistencyGap mp ε T μ := by
  have hsl := tendsto_consistencyGap_slope_nhdsGT (m₀ := μ) hε0 hT
  have hev : ∀ᶠ m in 𝓝[>] ε,
      0 < (consistencyGap m ε T μ - consistencyGap ε ε T μ) / (m - ε) :=
    hsl.eventually (Ioi_mem_nhds hslope)
  obtain ⟨mp, hmp_pos, hmp_gt, hmp_lt⟩ := (hev.and (Ioo_mem_nhdsGT hε1)).exists
  have hsub : 0 < mp - ε := sub_pos.mpr hmp_gt
  rw [div_pos_iff] at hmp_pos
  rcases hmp_pos with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact ⟨mp, ⟨hmp_gt, hmp_lt⟩, by linarith⟩
  · linarith

/-- On $(\epsilon, \infty)$, $m \mapsto F(m, \epsilon, T, m_0)$ is differentiable at every point. -/
theorem differentiableAt_consistencyGap {m ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hm : ε < m) :
    DifferentiableAt ℝ (fun m' ↦ consistencyGap m' ε T m₀) m := by
  have hεT : 0 < ε * T := mul_pos hε hT
  have hy : 1 < (1 + m * T) / (ε * T) := by rw [one_lt_div hεT]; nlinarith
  have harg : HasDerivAt (fun m' : ℝ ↦ (1 + m' * T) / (ε * T)) (T / (ε * T)) m := by
    simpa using (((hasDerivAt_id m).mul_const T).const_add (1 : ℝ)).div_const (ε * T)
  have hsmooth : DifferentiableAt ℝ (fun m' ↦ polarizedGapSmooth m' ε T m₀) m := by
    simp only [polarizedGapSmooth_def]
    exact (((hasDerivAt_const m (1 : ℝ)).sub (hasDerivAt_id m)).sub
      (((hasDerivAt_polarizedPhi hy).comp m harg).const_mul
        ((1 - m₀) / (ε ^ 2 * T ^ 2)))).differentiableAt
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hm] with m' hm'
  exact consistencyGap_eq_polarizedGapSmooth hε hT (le_of_lt hm')

/-- Tangency of $m \mapsto F(m, \epsilon, T, m_0)$ to $0$ on $(\epsilon, 1)$ is equivalent to
having nonpositive values on $(\epsilon, 1]$ and at least one zero in $(\epsilon, 1)$. -/
theorem isTangentToZeroOn_consistencyGap_iff {ε T m₀ : ℝ} (hε0 : 0 < ε) (_hε1 : ε < 1)
    (hT : 0 < T) (hm₀ : m₀ < 1) :
    IsTangentToZeroOn (fun m ↦ consistencyGap m ε T m₀) (Ioo ε 1) ↔
      (∀ m ∈ Ioc ε 1, consistencyGap m ε T m₀ ≤ 0) ∧
        ∃ m ∈ Ioo ε 1, consistencyGap m ε T m₀ = 0 := by
  rw [isTangentToZeroOn_iff]
  constructor
  · rintro ⟨m₀', hm₀', hzero, hderiv⟩
    refine ⟨?_, m₀', hm₀', hzero⟩
    intro m hm
    by_contra hpos; push Not at hpos
    have hdiff := differentiableAt_consistencyGap (m₀ := m₀) hε0 hT hm₀'.1
    have hconc := (strictConcaveOn_consistencyGap_Ioc hε0 hT hm₀).concaveOn
    rcases lt_trichotomy m m₀' with hlt | rfl | hgt
    · have hslope : (consistencyGap m₀' ε T m₀ - consistencyGap m ε T m₀) / (m₀' - m) < 0 :=
        div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hlt)
      have hle := hconc.deriv_le_slope ⟨hm.1, hm.2⟩ ⟨hm₀'.1, le_of_lt hm₀'.2⟩ hlt hdiff
      rw [slope_def_field] at hle; linarith
    · linarith
    · have hslope : 0 < (consistencyGap m ε T m₀ - consistencyGap m₀' ε T m₀) / (m - m₀') :=
        div_pos (by linarith) (sub_pos.mpr hgt)
      have hle := hconc.slope_le_deriv ⟨hm₀'.1, le_of_lt hm₀'.2⟩ ⟨hm.1, hm.2⟩ hgt hdiff
      rw [slope_def_field] at hle; linarith
  · rintro ⟨hle, m₀', hm₀', hzero⟩
    refine ⟨m₀', hm₀', hzero, ?_⟩
    have hmax : IsLocalMax (fun m ↦ consistencyGap m ε T m₀) m₀' := by
      filter_upwards [Ioo_mem_nhds hm₀'.1 hm₀'.2] with m hm
      rw [hzero]; exact hle m ⟨hm.1, le_of_lt hm.2⟩
    exact hmax.deriv_eq_zero

/-- $T \mapsto \partial_m^+ F(\epsilon, \epsilon, T, m_0)$ is strictly increasing on $[0, \infty)$
for $\epsilon > 0$ and $m_0 < 1$. -/
theorem strictMonoOn_polarizedBoundarySlope_time {ε m₀ : ℝ} (hε : 0 < ε) (hm₀ : m₀ < 1) :
    StrictMonoOn (fun T ↦ polarizedBoundarySlope ε T m₀) (Ici 0) := by
  have hden_pos : ∀ T : ℝ, 0 ≤ T → 0 < 2 * ε * T + 1 := fun T hT ↦ by nlinarith
  have hderiv : ∀ T : ℝ, 0 ≤ T → HasDerivAt (fun t ↦ polarizedBoundarySlope ε t m₀)
      (2 * (1 - m₀) * (8 * ε ^ 4 * T ^ 4 + 16 * ε ^ 3 * T ^ 3 +
        12 * ε ^ 2 * T ^ 2 + 2 * ε * T + 1) / (2 * ε * T + 1) ^ 4) T := by
    intro T hT
    have hdne : 2 * ε * T + 1 ≠ 0 := (hden_pos T hT).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (1 - m₀) * t) (2 * (1 - m₀)) T := by
      simpa using (hasDerivAt_id T).const_mul (2 * (1 - m₀))
    have h2 : HasDerivAt (fun t : ℝ ↦ ε * t + 1) ε T := by
      simpa using ((hasDerivAt_id T).const_mul ε).const_add (1 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ ↦ 4 * ε ^ 2 * t ^ 2 + 2 * ε * t + 1)
        (4 * ε ^ 2 * (2 * T) + 2 * ε) T := by
      have ha : HasDerivAt (fun t : ℝ ↦ 4 * ε ^ 2 * t ^ 2) (4 * ε ^ 2 * (2 * T)) T := by
        simpa using (hasDerivAt_pow 2 T).const_mul (4 * ε ^ 2)
      have hb : HasDerivAt (fun t : ℝ ↦ 2 * ε * t) (2 * ε) T := by
        simpa using (hasDerivAt_id T).const_mul (2 * ε)
      simpa using (ha.add hb).const_add (1 : ℝ)
    have hb : HasDerivAt (fun t : ℝ ↦ 2 * ε * t + 1) (2 * ε) T := by
      simpa using ((hasDerivAt_id T).const_mul (2 * ε)).const_add (1 : ℝ)
    have hadd := (hasDerivAt_const T (-1 : ℝ)).add (((h1.mul h2).mul h3).div (hb.pow 3)
      (pow_ne_zero 3 hdne))
    have hfn : ((fun _ : ℝ ↦ (-1 : ℝ)) +
        (((fun t : ℝ ↦ 2 * (1 - m₀) * t) * fun t : ℝ ↦ ε * t + 1) *
          fun t : ℝ ↦ 4 * ε ^ 2 * t ^ 2 + 2 * ε * t + 1) /
        (fun t : ℝ ↦ 2 * ε * t + 1) ^ 3) = fun t ↦ polarizedBoundarySlope ε t m₀ := by
      ext t; simp only [polarizedBoundarySlope_def, Pi.add_apply, Pi.mul_apply, Pi.div_apply,
        Pi.pow_apply]
    rw [hfn] at hadd
    convert hadd using 1
    simp only [Pi.mul_apply, Pi.pow_apply]; field_simp [hdne]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun T hT ↦ (hderiv T hT).continuousAt.continuousWithinAt) ?_
  intro T hT; rw [interior_Ici, mem_Ioi] at hT; rw [(hderiv T hT.le).deriv]
  have hpoly : 0 < 8 * ε ^ 4 * T ^ 4 + 16 * ε ^ 3 * T ^ 3 +
      12 * ε ^ 2 * T ^ 2 + 2 * ε * T + 1 := by positivity
  exact div_pos (mul_pos (by linarith) hpoly) (pow_pos (hden_pos T hT.le) 4)

/-- Key radical identity
$1 + 2\epsilon T^*(\epsilon, m_0) = \sqrt{\frac{1 - m_0}{1 + m_0 - 2\epsilon}} > 1$
and positivity $T^*(\epsilon, m_0) > 0$ for $0 < \epsilon$, $m_0 < \epsilon < (1 + m_0) / 2$. -/
theorem tStar_pos_and_rad {ε m₀ : ℝ} (hε0 : 0 < ε) (hm₀ : m₀ < ε)
    (hεhi : ε < (1 + m₀) / 2) :
    0 < tStar ε m₀ ∧
      1 < Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)) ∧
      1 + 2 * ε * tStar ε m₀ = Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)) := by
  have hden : 0 < 1 + m₀ - 2 * ε := by linarith
  have hgt : 1 < (1 - m₀) / (1 + m₀ - 2 * ε) := by rw [one_lt_div hden]; linarith
  have hy : 1 < Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)) := by
    have h1 := Real.sqrt_lt_sqrt zero_le_one hgt
    rwa [Real.sqrt_one] at h1
  have hid : 1 + 2 * ε * tStar ε m₀ = Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)) := by
    simp only [tStar_apply]; field_simp [hε0.ne']; ring
  exact ⟨pos_of_mul_pos_right (by linarith : 0 < 2 * ε * tStar ε m₀) (by linarith), hy, hid⟩

/-- $T^*(\epsilon, m_0)$ is the unique positive root of $F(\epsilon, \epsilon, T, m_0) = 0$
when $0 < \epsilon$ and $m_0 < \epsilon < (1 + m_0) / 2$. -/
theorem consistencyGap_self_tStar {ε m₀ : ℝ} (hε0 : 0 < ε) (hm₀ : m₀ < ε)
    (hεhi : ε < (1 + m₀) / 2) :
    consistencyGap ε ε (tStar ε m₀) m₀ = 0 := by
  obtain ⟨htpos, _, hid⟩ := tStar_pos_and_rad hε0 hm₀ hεhi
  have hden : 0 < 1 + m₀ - 2 * ε := by linarith
  have hsq : (2 * ε * tStar ε m₀ + 1) ^ 2 = (1 - m₀) / (1 + m₀ - 2 * ε) := by
    have : 2 * ε * tStar ε m₀ + 1 = Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)) := by linarith
    rw [this, Real.sq_sqrt (div_nonneg (by linarith) hden.le)]
  rw [consistencyGap_self hε0 htpos.le, hsq]
  field_simp [hden.ne', (show 1 - m₀ ≠ 0 by linarith)]; ring

/-- Sign characterization of $F(\epsilon, \epsilon, T, m_0)$ relative to $T^*(\epsilon, m_0)$
for $T > 0$ when $0 < \epsilon$ and $m_0 < \epsilon < (1 + m_0) / 2$. -/
theorem consistencyGap_self_sign_iff {ε T m₀ : ℝ} (hε0 : 0 < ε) (hm₀ : m₀ < ε)
    (hεhi : ε < (1 + m₀) / 2) (hT : 0 < T) :
    (consistencyGap ε ε T m₀ = 0 ↔ T = tStar ε m₀) ∧
      (consistencyGap ε ε T m₀ < 0 ↔ T < tStar ε m₀) ∧
      (0 < consistencyGap ε ε T m₀ ↔ tStar ε m₀ < T) := by
  obtain ⟨htpos, _, _⟩ := tStar_pos_and_rad hε0 hm₀ hεhi
  have hmono := strictMonoOn_consistencyGap_self_time (m₀ := m₀) hε0 (by linarith)
  have hzero := consistencyGap_self_tStar hε0 hm₀ hεhi
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h; rcases lt_trichotomy T (tStar ε m₀) with hlt | rfl | hgt
      · exact absurd h (ne_of_lt (by rw [← hzero]; exact hmono hT.le htpos.le hlt))
      · rfl
      · exact absurd h (ne_of_gt (by rw [← hzero]; exact hmono htpos.le hT.le hgt))
    · rintro rfl; exact hzero
  · constructor
    · intro h; by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith
      · have := hmono htpos.le hT.le hgt; linarith
    · intro hlt; rw [← hzero]; exact hmono hT.le htpos.le hlt
  · constructor
    · intro h; by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith
      · have := hmono hT.le htpos.le hlt; linarith
    · intro hgt; rw [← hzero]; exact hmono htpos.le hT.le hgt

/-- Algebraic evaluation of $\partial_m^+ F(\epsilon, \epsilon, T^*(\epsilon, m_0), m_0)$ in
terms of $y = \sqrt{(1 - m_0) / (1 + m_0 - 2\epsilon)} > 1$ (correcting the $y^3$ denominator in
equation ``). -/
theorem polarizedBoundarySlope_tStar_eq {ε m₀ : ℝ} (hε0 : 0 < ε) (hm₀ : m₀ < ε)
    (hεhi : ε < (1 + m₀) / 2) :
    let y := Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε))
    polarizedBoundarySlope ε (tStar ε m₀) m₀ =
      ((y - 1) ^ 3 * (y + 1) - m₀ * (y ^ 4 + 2 * y - 1)) / (2 * ε * y ^ 3) := by
  intro y
  obtain ⟨_, hy1, hid⟩ := tStar_pos_and_rad hε0 hm₀ hεhi
  have hden : 0 < 1 + m₀ - 2 * ε := by linarith
  have hy2 : y ^ 2 = (1 - m₀) / (1 + m₀ - 2 * ε) :=
    Real.sq_sqrt (div_nonneg (by linarith) hden.le)
  have h2εy2 : 2 * ε * y ^ 2 = (1 + m₀) * y ^ 2 - (1 - m₀) := by
    rw [hy2]; field_simp [hden.ne']; ring
  have hT : tStar ε m₀ = (y - 1) / (2 * ε) := by
    have : 2 * ε * tStar ε m₀ = y - 1 := by linarith
    field_simp [hε0.ne']; linarith
  have hypos : 0 < y := by linarith
  simp only [polarizedBoundarySlope_apply]; rw [hT]
  have h2εT1 : 2 * ε * ((y - 1) / (2 * ε)) + 1 = y := by field_simp [hε0.ne']; ring
  rw [h2εT1]
  have hstep1 :
      -1 + 2 * (1 - m₀) * ((y - 1) / (2 * ε)) * (ε * ((y - 1) / (2 * ε)) + 1) *
          (4 * ε ^ 2 * ((y - 1) / (2 * ε)) ^ 2 + 2 * ε * ((y - 1) / (2 * ε)) + 1) / y ^ 3 =
        (-2 * ε * y ^ 3 + (1 - m₀) * (y - 1) * (y + 1) * (y ^ 2 - y + 1)) / (2 * ε * y ^ 3) := by
    field_simp [hε0.ne', hypos.ne']; ring
  rw [hstep1]; congr 1
  calc -2 * ε * y ^ 3 + (1 - m₀) * (y - 1) * (y + 1) * (y ^ 2 - y + 1)
      = -(2 * ε * y ^ 2) * y + (1 - m₀) * (y - 1) * (y + 1) * (y ^ 2 - y + 1) := by ring
    _ = -((1 + m₀) * y ^ 2 - (1 - m₀)) * y +
          (1 - m₀) * (y - 1) * (y + 1) * (y ^ 2 - y + 1) := by rw [h2εy2]
    _ = (y - 1) ^ 3 * (y + 1) - m₀ * (y ^ 4 + 2 * y - 1) := by ring

/-- At $m_0 = 0$, $\partial_m^+ F(\epsilon, \epsilon, T^*(\epsilon, 0), 0) = (y - 1)^2 / y > 0$
for all $\epsilon \in (0, 1/2)$. -/
theorem polarizedBoundarySlope_tStar_zero_eq {ε : ℝ} (hε0 : 0 < ε) (hεhi : ε < 1 / 2) :
    let y := Real.sqrt (1 / (1 - 2 * ε))
    polarizedBoundarySlope ε (tStar ε 0) 0 = (y - 1) ^ 2 / y := by
  intro y
  have hεhi' : ε < (1 + 0) / 2 := by linarith
  have h := polarizedBoundarySlope_tStar_eq hε0 hε0 hεhi'
  have hy_eq : Real.sqrt ((1 - 0) / (1 + 0 - 2 * ε)) = y := by
    simp only [y]; congr 1; ring
  change polarizedBoundarySlope ε (tStar ε 0) 0 = _ at h
  rw [h, hy_eq]
  obtain ⟨_, hy1, _⟩ := tStar_pos_and_rad (m₀ := 0) hε0 hε0 hεhi'
  rw [hy_eq] at hy1
  have hypos : 0 < y := by linarith
  have hden : 0 < 1 - 2 * ε := by linarith
  have hy2 : y ^ 2 = 1 / (1 - 2 * ε) := Real.sq_sqrt (div_nonneg zero_le_one hden.le)
  have h2εy2 : 2 * ε * y ^ 2 = y ^ 2 - 1 := by rw [hy2]; field_simp [hden.ne']; ring
  have hden_eq : 2 * ε * y ^ 3 = (y - 1) * (y + 1) * y := by
    calc 2 * ε * y ^ 3 = (2 * ε * y ^ 2) * y := by ring
      _ = (y ^ 2 - 1) * y := by rw [h2εy2]
      _ = (y - 1) * (y + 1) * y := by ring
  rw [hden_eq]
  have hy_sub : y - 1 ≠ 0 := by linarith
  have hy_add : y + 1 ≠ 0 := by linarith
  field_simp [hy_sub, hy_add, hypos.ne']; ring

private theorem poly_y4_pos {y : ℝ} (hy : 1 ≤ y) : 0 < y ^ 4 + 2 * y - 1 := by
  have : 1 ≤ y ^ 4 := one_le_pow₀ hy
  linarith

/-- For all $m_0 \le 0$ and $0 < \epsilon < (1 + m_0) / 2$, the boundary slope at
$T^*(\epsilon, m_0)$ is strictly positive (covering $m_0 = 0$). -/
theorem polarizedBoundarySlope_tStar_pos_of_nonpos {ε m₀ : ℝ} (hm₀ : m₀ ≤ 0) (hε0 : 0 < ε)
    (hεhi : ε < (1 + m₀) / 2) :
    0 < polarizedBoundarySlope ε (tStar ε m₀) m₀ := by
  have hm₀ε : m₀ < ε := by linarith
  rw [polarizedBoundarySlope_tStar_eq hε0 hm₀ε hεhi]
  obtain ⟨_, hy1, _⟩ := tStar_pos_and_rad hε0 hm₀ε hεhi
  set y := Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε))
  have hy_sub : 0 < y - 1 := by linarith
  have hy_add : 0 < y + 1 := by linarith
  have ht1 : 0 < (y - 1) ^ 3 * (y + 1) := mul_pos (pow_pos hy_sub 3) hy_add
  have ht2 : 0 ≤ -m₀ * (y ^ 4 + 2 * y - 1) :=
    mul_nonneg (by linarith) (poly_y4_pos hy1.le).le
  exact div_pos (by linarith) (by positivity)

private noncomputable def slopeRatio (y : ℝ) : ℝ :=
  (y - 1) ^ 3 * (y + 1) / (y ^ 4 + 2 * y - 1)

private theorem slopeRatio_strictMonoOn : StrictMonoOn slopeRatio (Ici 1) := by
  have hderiv : ∀ y : ℝ, 1 ≤ y → HasDerivAt slopeRatio
      (2 * (y - 1) ^ 2 * y ^ 2 * (y ^ 2 + 2 * y + 3) / (y ^ 4 + 2 * y - 1) ^ 2) y := by
    intro y hy
    have hdne : y ^ 4 + 2 * y - 1 ≠ 0 := (poly_y4_pos hy).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 3) (3 * (y - 1) ^ 2 * 1) y :=
      ((hasDerivAt_id y).sub_const (1 : ℝ)).pow 3
    have hden : HasDerivAt (fun x : ℝ ↦ x ^ 4 + 2 * x - 1) (4 * y ^ 3 + 2) y := by
      simpa using ((hasDerivAt_pow 4 y).add
        (by simpa using (hasDerivAt_id y).const_mul (2 : ℝ))).sub_const (1 : ℝ)
    have hq := (h1.mul ((hasDerivAt_id y).add_const (1 : ℝ))).div hden hdne
    have hfn : (((fun x : ℝ ↦ (x - 1) ^ 3) * fun x : ℝ ↦ id x + 1) /
        fun x : ℝ ↦ x ^ 4 + 2 * x - 1) = slopeRatio := by
      ext x; simp only [slopeRatio, Pi.mul_apply, Pi.div_apply, id_eq]
    rw [hfn] at hq
    convert hq using 1
    simp only [Pi.mul_apply, id_eq]; field_simp [hdne]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt) ?_
  intro y hy; rw [interior_Ici] at hy; rw [(hderiv y hy.le).deriv]
  have hy1 : 0 < y - 1 := sub_pos.mpr (mem_Ioi.mp hy)
  have hy0 : 0 < y := by linarith [mem_Ioi.mp hy]
  exact div_pos (by positivity) (pow_pos (poly_y4_pos hy.le) 2)

/-- Existence and uniqueness of $\epsilon_*^{(1)} \in (m_0, (1 + m_0) / 2)$ for $m_0 \in (0, 1)$,
together with the sign of $\partial_m^+ F(\epsilon, \epsilon, T^*(\epsilon, m_0), m_0)$. -/
theorem existsUnique_epsStar1 {m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1) :
    ∃! εs : ℝ, εs ∈ Ioo m₀ ((1 + m₀) / 2) ∧
      polarizedBoundarySlope εs (tStar εs m₀) m₀ = 0 ∧
      (∀ ε ∈ Ioo m₀ εs, polarizedBoundarySlope ε (tStar ε m₀) m₀ < 0) ∧
      (∀ ε ∈ Ioo εs ((1 + m₀) / 2), 0 < polarizedBoundarySlope ε (tStar ε m₀) m₀) := by
  set yHi : ℝ := 2 / (1 - m₀) + 2
  have hyHi1 : 1 < yHi := by
    have : 0 < 2 / (1 - m₀) := div_pos (by norm_num) (sub_pos.mpr hm₀1)
    linarith
  have hr1 : slopeRatio 1 = 0 := by simp [slopeRatio]
  have hrHi : m₀ < slopeRatio yHi := by
    have hden : 0 < yHi ^ 4 + 2 * yHi - 1 := poly_y4_pos hyHi1.le
    have h1m₀ : 2 < (1 - m₀) * yHi := by
      have := (div_lt_iff₀ (sub_pos.mpr hm₀1)).mp (by linarith : 2 / (1 - m₀) < yHi)
      linarith
    have hfactor : (1 - m₀) * (yHi ^ 4 + 2 * yHi - 1) -
        ((yHi ^ 4 + 2 * yHi - 1) - (yHi - 1) ^ 3 * (yHi + 1)) =
        ((1 - m₀) * yHi - 2) * yHi ^ 3 + (1 - m₀) * (2 * yHi - 1) := by ring
    have hpos : 0 < ((1 - m₀) * yHi - 2) * yHi ^ 3 + (1 - m₀) * (2 * yHi - 1) := by
      have : 0 < 1 - m₀ := sub_pos.mpr hm₀1
      nlinarith
    rw [slopeRatio, lt_div_iff₀ hden]; linarith
  have hcont : ContinuousOn slopeRatio (Icc 1 yHi) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun y hy ↦ (poly_y4_pos hy.1).ne')
  obtain ⟨yStar, hyStar_mem, hyStar_eq⟩ :=
    intermediate_value_Icc hyHi1.le hcont ⟨by linarith, le_of_lt hrHi⟩
  have hyStar1 : 1 < yStar := lt_of_le_of_ne hyStar_mem.1 (by rintro rfl; linarith)
  set εs : ℝ := ((1 + m₀) * yStar ^ 2 - (1 - m₀)) / (2 * yStar ^ 2)
  have hyStar_pos : 0 < yStar := by linarith
  have hεs_lo : m₀ < εs := by
    simp only [εs]; rw [lt_div_iff₀ (by positivity)]
    have hid : (1 + m₀) * yStar ^ 2 - (1 - m₀) - m₀ * (2 * yStar ^ 2) =
        (1 - m₀) * (yStar ^ 2 - 1) := by ring
    have hpos : 0 < (1 - m₀) * (yStar ^ 2 - 1) := mul_pos (sub_pos.mpr hm₀1) (by nlinarith)
    linarith
  have hεs_hi : εs < (1 + m₀) / 2 := by
    simp only [εs]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hy_fn : ∀ ε ∈ Ioo m₀ ((1 + m₀) / 2),
      let y := Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε))
      (polarizedBoundarySlope ε (tStar ε m₀) m₀ = 0 ↔ y = yStar) ∧
      (polarizedBoundarySlope ε (tStar ε m₀) m₀ < 0 ↔ y < yStar) ∧
      (0 < polarizedBoundarySlope ε (tStar ε m₀) m₀ ↔ yStar < y) := by
    intro ε hε
    have hε0 : 0 < ε := by linarith [hε.1]
    obtain ⟨_, hy1, _⟩ := tStar_pos_and_rad hε0 hε.1 hε.2
    set y := Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε))
    have hden_y : 0 < y ^ 4 + 2 * y - 1 := poly_y4_pos hy1.le
    have hden_s : 0 < 2 * ε * y ^ 3 := by positivity
    have hslope_eq : polarizedBoundarySlope ε (tStar ε m₀) m₀ =
        (slopeRatio y - m₀) * (y ^ 4 + 2 * y - 1) / (2 * ε * y ^ 3) := by
      have h1 : (slopeRatio y - m₀) * (y ^ 4 + 2 * y - 1) =
          (y - 1) ^ 3 * (y + 1) - m₀ * (y ^ 4 + 2 * y - 1) := by
        rw [sub_mul, slopeRatio, div_mul_cancel₀ _ hden_y.ne']
      rw [polarizedBoundarySlope_tStar_eq hε0 hε.1 hε.2]
      change ((y - 1) ^ 3 * (y + 1) - m₀ * (y ^ 4 + 2 * y - 1)) / (2 * ε * y ^ 3) =
        (slopeRatio y - m₀) * (y ^ 4 + 2 * y - 1) / (2 * ε * y ^ 3)
      rw [h1]
    have hmono := slopeRatio_strictMonoOn
    refine ⟨?_, ?_, ?_⟩
    · rw [hslope_eq, div_eq_zero_iff, mul_eq_zero]
      simp only [hden_y.ne', or_false, hden_s.ne', sub_eq_zero]
      exact ⟨fun hr ↦ hmono.injOn hy1.le hyStar1.le (hr.trans hyStar_eq.symm),
        fun h ↦ h ▸ hyStar_eq⟩
    · rw [hslope_eq, div_lt_iff₀ hden_s, zero_mul]
      constructor
      · intro h
        have hr : slopeRatio y < m₀ := by
          by_contra hge; push Not at hge
          have : 0 ≤ (slopeRatio y - m₀) * (y ^ 4 + 2 * y - 1) := mul_nonneg (by linarith) hden_y.le
          linarith
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · have := hmono hyStar1.le hy1.le hgt; linarith
      · intro hlt
        have hr : slopeRatio y - m₀ < 0 := by
          have := hmono hy1.le hyStar1.le hlt; linarith
        exact mul_neg_of_neg_of_pos hr hden_y
    · rw [hslope_eq, lt_div_iff₀ hden_s, zero_mul]
      constructor
      · intro h
        have hr : m₀ < slopeRatio y := by
          by_contra hle; push Not at hle
          have : (slopeRatio y - m₀) * (y ^ 4 + 2 * y - 1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hden_y.le
          linarith
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith
        · have := hmono hy1.le hyStar1.le hlt; linarith
      · intro hgt
        have hr : 0 < slopeRatio y - m₀ := by
          have := hmono hyStar1.le hy1.le hgt; linarith
        exact mul_pos hr hden_y
  have hy_at_εs : Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * εs)) = yStar := by
    have hden : 0 < 1 + m₀ - 2 * εs := by linarith
    have hid : (1 - m₀) / (1 + m₀ - 2 * εs) = yStar ^ 2 := by
      simp only [εs]; field_simp [hyStar_pos.ne', sub_ne_zero.mpr hm₀1.ne']; ring
    rw [hid, Real.sqrt_sq hyStar_pos.le]
  have hy_mono : StrictMonoOn (fun ε ↦ Real.sqrt ((1 - m₀) / (1 + m₀ - 2 * ε)))
      (Ioo m₀ ((1 + m₀) / 2)) := by
    intro ε₁ hε₁ ε₂ hε₂ hlt
    have hd₂ : 0 < 1 + m₀ - 2 * ε₂ := by linarith [hε₂.2]
    apply Real.sqrt_lt_sqrt (div_nonneg (sub_nonneg.mpr hm₀1.le) (by linarith [hε₁.2]))
    exact div_lt_div_of_pos_left (sub_pos.mpr hm₀1) hd₂ (by linarith)
  refine ⟨εs, ⟨⟨hεs_lo, hεs_hi⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact ((hy_fn εs ⟨hεs_lo, hεs_hi⟩).1).mpr hy_at_εs
  · intro ε hε
    have hmem : ε ∈ Ioo m₀ ((1 + m₀) / 2) := ⟨hε.1, by linarith [hε.2]⟩
    refine ((hy_fn ε hmem).2.1).mpr ?_
    rw [← hy_at_εs]; exact hy_mono hmem ⟨hεs_lo, hεs_hi⟩ hε.2
  · intro ε hε
    have hmem : ε ∈ Ioo m₀ ((1 + m₀) / 2) := ⟨by linarith [hε.1], hε.2⟩
    refine ((hy_fn ε hmem).2.2).mpr ?_
    rw [← hy_at_εs]; exact hy_mono ⟨hεs_lo, hεs_hi⟩ hmem hε.1
  · rintro ε' ⟨hmem', hzero', _, _⟩
    have hy' := ((hy_fn ε' hmem').1).mp hzero'
    rw [← hy_at_εs] at hy'
    rcases lt_trichotomy ε' εs with hlt | rfl | hgt
    · exact absurd hy' (ne_of_lt (hy_mono hmem' ⟨hεs_lo, hεs_hi⟩ hlt))
    · rfl
    · exact absurd hy' (ne_of_gt (hy_mono ⟨hεs_lo, hεs_hi⟩ hmem' hgt))

/-- Critical threshold $\epsilon_*^{(1)}(m_0) \in (m_0, (1 + m_0) / 2)$ for $m_0 \in (0, 1)$
(and $0$ outside $(0, 1)$). -/
noncomputable def epsStar1 (m₀ : ℝ) : ℝ :=
  @dite _ (0 < m₀ ∧ m₀ < 1) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_epsStar1 h.1 h.2)) (fun _ ↦ 0)

/-- Value of `epsStar1` at $m_0 = 0$. -/
@[simp]
theorem epsStar1_zero : epsStar1 0 = 0 := by simp [epsStar1]

/-- Spectral specification of $\epsilon_*^{(1)}(m_0)$ for $m_0 \in (0, 1)$. -/
theorem epsStar1_spec {m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1) :
    epsStar1 m₀ ∈ Ioo m₀ ((1 + m₀) / 2) ∧
      polarizedBoundarySlope (epsStar1 m₀) (tStar (epsStar1 m₀) m₀) m₀ = 0 ∧
      (∀ ε ∈ Ioo m₀ (epsStar1 m₀), polarizedBoundarySlope ε (tStar ε m₀) m₀ < 0) ∧
      (∀ ε ∈ Ioo (epsStar1 m₀) ((1 + m₀) / 2), 0 < polarizedBoundarySlope ε (tStar ε m₀) m₀) := by
  have h : 0 < m₀ ∧ m₀ < 1 := ⟨hm₀0, hm₀1⟩
  simp only [epsStar1, dite_eq_left_of_eq_true (eq_true h)]
  exact (Classical.choose_spec (existsUnique_epsStar1 hm₀0 hm₀1)).1

/-- Interval membership $\epsilon_*^{(1)}(m_0) \in (m_0, (1 + m_0) / 2)$ for $m_0 \in (0, 1)$. -/
theorem epsStar1_mem_Ioo {m₀ : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1) :
    epsStar1 m₀ ∈ Ioo m₀ ((1 + m₀) / 2) :=
  (epsStar1_spec hm₀0 hm₀1).1

/-- Uniqueness of $\epsilon_*^{(1)}(m_0)$ as a root in $(m_0, (1 + m_0) / 2)$. -/
theorem epsStar1_unique {m₀ ε : ℝ} (hm₀0 : 0 < m₀) (hm₀1 : m₀ < 1)
    (hmem : ε ∈ Ioo m₀ ((1 + m₀) / 2))
    (hzero : polarizedBoundarySlope ε (tStar ε m₀) m₀ = 0) :
    ε = epsStar1 m₀ := by
  have hspec := epsStar1_spec hm₀0 hm₀1
  rcases lt_trichotomy ε (epsStar1 m₀) with hlt | rfl | hgt
  · linarith [hspec.2.2.1 ε ⟨hmem.1, hlt⟩]
  · rfl
  · linarith [hspec.2.2.2 ε ⟨hgt, hmem.2⟩]

end Papers.arxiv_2107_06667
