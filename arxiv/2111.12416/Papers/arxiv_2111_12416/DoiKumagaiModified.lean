module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Penalva, Mathieu Desroches, Antonio
   E. Teruel, Catalina Vich, "Slow passage through a Hopf-like bifurcation in piecewise linear
   systems: application to elliptic bursting", arXiv:2111.12416,
   https://arxiv.org/abs/2111.12416, DOI: https://doi.org/10.1063/5.0101778. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12416.DoiKumagai
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Modified Four-Zone Doi–Kumagai Model and Stiffness Asymptotics

This module formalizes the modified four-zone Doi–Kumagai (DK) model and stiffness eigenvalue
analysis from Section 4 (`\label{sec:4dk}`, lines 840–902) of Penalva, Desroches, Teruel, and
Vich (`arXiv:2111.12416v1`):

1. **Modified four-zone DK nullcline and global flow**: `dkModNullcline` with inserted intermediate
   region $(\rho, \mu)$ of slope $s$, exact agreement with `dkNullcline` outside $(\rho, \mu)$
   when $\mu = (\rho(s + 1) + 2) / (s - 1)$, constant slope $s$ on $(\rho, \mu)$, global
   Lipschitz regularity of `dkModVec`, and global flow `dkModFlow` via `TauCeti.flowOfLipschitz`.
2. **Stiffness eigenvalue asymptotics and complex-conjugate focus structure
   (`\eqref{eq:Mod_DK_nonstiff}`)**: the $O(\varepsilon^2)$ Vieta expansions of the real slow
   eigenvalue $\lambda_M(\varepsilon)$ and complex-conjugate focus real part
   $\alpha_M(\varepsilon)$ in strip $M = \{\mu < x < 1\}$ under the negative-discriminant focus
   condition $(1 - \eta_0 a)^2 < 4\eta_0(1 - a)$ (together with existence of positive imaginary
   part $\beta_M(\varepsilon) > 0$ for small $\varepsilon$), existence of the $O(\varepsilon)$ root
   branch (`exists_dk_mid_eigenvalue_branch`), concrete discrepancy check at $a = 4/5, b = 1/2,
   \eta = 1/2$, and equal-order $O(\varepsilon)$ scaling under $\eta = 1/a + \eta_1\varepsilon$ for
   $0 < a < 1$.

## Main declarations

- `Papers.arxiv_2111_12416.dkModNullcline`, `Papers.arxiv_2111_12416.dkModVec`,
  `Papers.arxiv_2111_12416.dkModFlow`: modified four-zone DK nullcline, vector field, and flow.
- `Papers.arxiv_2111_12416.dkModNullcline_eq_dkNullcline_of_not_mem_Ioo`,
  `Papers.arxiv_2111_12416.hasDerivAt_dkModNullcline_of_mem_Ioo`: exterior coincidence with
  `dkNullcline` and interior slope `s`.
- `Papers.arxiv_2111_12416.dk_mid_eigenvalues_isBigO`,
  `Papers.arxiv_2111_12416.dk_mid_eigenvalues_isBigO_const`: $O(\varepsilon^2)$ expansions and
  complex-conjugate factorization (`β_M > 0`) under `(1 - η₀ a)^2 < 4 η₀ (1 - a)`.
- `Papers.arxiv_2111_12416.dk_stiffness_coeff_discrepancy`: concrete numerical check of the
  `1 - a` vs `a + 1` denominator discrepancy.
- `Papers.arxiv_2111_12416.dk_mod_nonstiff_same_order`: equal-order $O(\varepsilon)$ scaling
  and complex-conjugate factorization under `\eqref{eq:Mod_DK_nonstiff}` for `0 < a < 1`.
- `Papers.arxiv_2111_12416.exists_dk_mid_eigenvalue_branch`: existence of a real $O(\varepsilon)$
  eigenvalue branch `λ_M(ε) → 0`.

## Source correspondence

Corresponds to Section 4 (lines 840–902) of `PDTV.tex`:

- Modified four-zone DK system: `dkModNullcline`, `dkModNullcline_eq_dkNullcline_of_not_mem_Ioo`,
  `hasDerivAt_dkModNullcline_of_mem_Ioo`, `dkModVec`, `dkModFlow`.
- Stiffness expansions and `\eqref{eq:Mod_DK_nonstiff}`: `dk_mid_eigenvalues_isBigO`,
  `dk_mid_eigenvalues_isBigO_const`, `dk_stiffness_coeff_discrepancy`,
  `dk_mod_nonstiff_same_order`, `exists_dk_mid_eigenvalue_branch`.

## Formalization Notes

In Section 4 (lines 882–885 of `PDTV.tex`, `arXiv:2111.12416v1`), the leading-order expansions of
the real eigenvalue $\lambda_M$ and complex-conjugate focus real part $\alpha_M$ in strip
$M = \{\mu < x < 1\}$ are printed with denominator $a + 1$ as
$\lambda_M = \frac{1}{a+1}(ab - a - b)\varepsilon + O(\varepsilon^2)$ and
$\alpha_M = \frac{1 - a\eta}{2} + \frac{a}{2(a+1)}(1 - 2b)\varepsilon + O(\varepsilon^2)$.
Expanding the paper's own characteristic polynomial $p_M(\lambda)$ (line 824) at $\varepsilon = 0$
gives $p_M(\lambda)|_{\varepsilon=0} = -\lambda^3 + (1 - \eta a)\lambda^2 - \eta(1 - a)\lambda$,
whose $\lambda^1$ coefficient is $-\eta(1 - a)$ rather than $-\eta(a + 1)$. Consequently, the
exact expansions are $\lambda_M = \frac{ab - a - b}{1 - a}\varepsilon + O(\varepsilon^2)$ and
$\alpha_M = \frac{1 - a\eta}{2} + \frac{a}{2(1 - a)}\varepsilon + O(\varepsilon^2)$ (proved in
`dk_mid_eigenvalues_isBigO_const`, with concrete discrepancy check
`dk_stiffness_coeff_discrepancy` at $a = 4/5, b = 1/2, \eta = 1/2$). Both $\lambda_M$ and
$\alpha_M$ still become $O(\varepsilon)$ under $\eta = 1/a + \eta_1\varepsilon$ for $0 < a < 1$
(`dk_mod_nonstiff_same_order`).
-/

public section

open Filter Function Set
open scoped NNReal Topology Asymptotics

namespace Papers.arxiv_2111_12416

/-! ### 1. Modified four-zone DK model and stiffness eigenvalue asymptotics
(`\eqref{eq:Mod_DK_nonstiff}`) -/

section ModifiedDK

/-- Modified four-zone Doi–Kumagai nullcline with inserted central-left region `(ρ, μ)` of
slope `s`. -/
@[expose] noncomputable def dkModNullcline (s ρ μ x : ℝ) : ℝ :=
  -x - 2 + (1 + s) * ((|x - ρ| + (x - ρ)) / 2) +
    (1 - s) * ((|x - μ| + (x - μ)) / 2) - |x - 1| - (x - 1)

/-- Definitional expansion of `dkModNullcline`. -/
theorem dkModNullcline_def (s ρ μ x : ℝ) :
    dkModNullcline s ρ μ x =
      -x - 2 + (1 + s) * ((|x - ρ| + (x - ρ)) / 2) +
        (1 - s) * ((|x - μ| + (x - μ)) / 2) - |x - 1| - (x - 1) := rfl

/-- When `μ = (ρ (s + 1) + 2) / (s - 1)` (`s ≠ 1`, `ρ ≤ -1 ≤ μ ≤ 1`, `ρ < μ`), `dkModNullcline`
agrees identically with `dkNullcline` outside the inserted open strip `(ρ, μ)`. -/
theorem dkModNullcline_eq_dkNullcline_of_not_mem_Ioo {s ρ μ x : ℝ}
    (hs : s ≠ 1) (hρ : ρ ≤ -1) (hμ_ge : -1 ≤ μ) (hρμ : ρ < μ) (hμ1 : μ ≤ 1)
    (hμ : μ = (ρ * (s + 1) + 2) / (s - 1)) (hx : x ∉ Ioo ρ μ) :
    dkModNullcline s ρ μ x = dkNullcline x := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hrel : (1 - s) * μ = -ρ * (s + 1) - 2 := by rw [hμ]; field_simp [hs1]; ring
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hxρ | hμx
  · rw [dkModNullcline_def, dkNullcline_of_le_neg_one (hxρ.trans hρ),
      abs_of_nonpos (sub_nonpos.mpr hxρ),
      abs_of_nonpos (sub_nonpos.mpr (hxρ.trans hρμ.le)),
      abs_of_nonpos (sub_nonpos.mpr (hxρ.trans (hρμ.le.trans hμ1)))]; ring
  · rcases le_or_gt x 1 with hx1 | h1x
    · rw [dkModNullcline_def, dkNullcline_of_mem_Icc ⟨hμ_ge.trans hμx, hx1⟩,
        abs_of_nonneg (sub_nonneg.mpr (hρμ.le.trans hμx)),
        abs_of_nonneg (sub_nonneg.mpr hμx),
        abs_of_nonpos (sub_nonpos.mpr hx1)]; linarith
    · rw [dkModNullcline_def, dkNullcline_of_one_le h1x.le,
        abs_of_nonneg (sub_nonneg.mpr (hρμ.le.trans (hμ1.trans h1x.le))),
        abs_of_nonneg (sub_nonneg.mpr (hμ1.trans h1x.le)),
        abs_of_nonneg (sub_nonneg.mpr h1x.le)]; linarith

/-- On the inserted open strip `(ρ, μ)` (`μ ≤ 1`), `dkModNullcline` has constant slope `s`. -/
theorem hasDerivAt_dkModNullcline_of_mem_Ioo {s ρ μ x : ℝ}
    (hμ1 : μ ≤ 1) (hx : x ∈ Ioo ρ μ) :
    HasDerivAt (dkModNullcline s ρ μ) s x := by
  have hAff : HasDerivAt (fun y : ℝ ↦ s * y - 2 - (1 + s) * ρ) s x := by
    simpa using (((hasDerivAt_id' x).const_mul s).sub_const 2).sub_const ((1 + s) * ρ)
  refine hAff.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [dkModNullcline_def, abs_of_nonneg (sub_nonneg.mpr hy.1.le),
    abs_of_nonpos (sub_nonpos.mpr hy.2.le),
    abs_of_nonpos (sub_nonpos.mpr (hy.2.le.trans hμ1))]; ring

private lemma abs_half_abs_add_sub_le (c x y : ℝ) :
    |(|x - c| + (x - c)) / 2 - (|y - c| + (y - c)) / 2| ≤ |x - y| := by
  have hab : abs (|x - c| - |y - c|) ≤ |x - y| := by
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - c) (y - c)
  have hlin : |(x - c) - (y - c)| = |x - y| := by ring_nf
  calc
    |(|x - c| + (x - c)) / 2 - (|y - c| + (y - c)) / 2|
        = |((|x - c| - |y - c|) + ((x - c) - (y - c))) / 2| := by ring_nf
    _ ≤ (abs (|x - c| - |y - c|) + |(x - c) - (y - c)|) / 2 := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) two_pos.le
    _ ≤ (|x - y| + |x - y|) / 2 := by linarith
    _ = |x - y| := by ring

/-- Global Lipschitz bound `3 + |1 + s| + |1 - s|` for `dkModNullcline`. -/
theorem lipschitzWith_dkModNullcline (s ρ μ : ℝ) :
    LipschitzWith (Real.toNNReal (3 + |1 + s| + |1 - s|)) (dkModNullcline s ρ μ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hC : 0 ≤ 3 + |1 + s| + |1 - s| := by positivity
  rw [Real.coe_toNNReal _ hC, Real.dist_eq, Real.dist_eq]
  have hρ := abs_half_abs_add_sub_le ρ x y
  have hμ := abs_half_abs_add_sub_le μ x y
  have h1 : abs (|x - 1| - |y - 1|) ≤ |x - y| := by
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)
  have hsplit :
      dkModNullcline s ρ μ x - dkModNullcline s ρ μ y =
        -2 * (x - y) + (1 + s) * ((|x - ρ| + (x - ρ)) / 2 - (|y - ρ| + (y - ρ)) / 2) +
          (1 - s) * ((|x - μ| + (x - μ)) / 2 - (|y - μ| + (y - μ)) / 2) -
          (|x - 1| - |y - 1|) := by dsimp [dkModNullcline]; ring
  rw [hsplit]
  have htri1 := abs_sub (-2 * (x - y) +
    (1 + s) * ((|x - ρ| + (x - ρ)) / 2 - (|y - ρ| + (y - ρ)) / 2) +
    (1 - s) * ((|x - μ| + (x - μ)) / 2 - (|y - μ| + (y - μ)) / 2)) (|x - 1| - |y - 1|)
  have htri2 := abs_add_le (-2 * (x - y) +
    (1 + s) * ((|x - ρ| + (x - ρ)) / 2 - (|y - ρ| + (y - ρ)) / 2))
    ((1 - s) * ((|x - μ| + (x - μ)) / 2 - (|y - μ| + (y - μ)) / 2))
  have htri3 := abs_add_le (-2 * (x - y))
    ((1 + s) * ((|x - ρ| + (x - ρ)) / 2 - (|y - ρ| + (y - ρ)) / 2))
  rw [abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2)] at htri3
  rw [abs_mul] at htri2 htri3
  nlinarith [abs_nonneg (1 + s), abs_nonneg (1 - s), abs_nonneg (x - y)]

/-- Vector field of the modified four-zone Doi–Kumagai system on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def dkModVec (s ρ μ a b η ε I : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![dkModNullcline s ρ μ (u 0) - u 1 - u 2 + I,
    η * (u 0 - a * u 1), ε * (u 0 - b * u 2)]

/-- Global Lipschitz bound for `dkModVec` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_dkModVec (s ρ μ a b η ε I : ℝ) :
    LipschitzWith
      (Real.toNNReal (3 * (3 + |1 + s| + |1 - s|) ^ 2 +
        η ^ 2 * (1 + a ^ 2) + ε ^ 2 * (1 + b ^ 2)))
      (dkModVec s ρ μ a b η ε I) := by
  have hL : 1 ≤ 3 + |1 + s| + |1 - s| := by linarith [abs_nonneg (1 + s), abs_nonneg (1 - s)]
  exact lipschitzWith_pwl3dVec hL (lipschitzWith_dkModNullcline s ρ μ) a b η ε I

/-- Global Lipschitz flow of the modified four-zone Doi–Kumagai system on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def dkModFlow (s ρ μ a b η ε I : ℝ) :
    Flow ℝ (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.flowOfLipschitz (dkModVec s ρ μ a b η ε I) (lipschitzWith_dkModVec s ρ μ a b η ε I)

private lemma dkCharPoly_one_split (a b η ε l : ℝ) :
    dkCharPoly 1 a b η ε l =
      -η * (1 - a) * l - η * (b + a - b * a) * ε +
        l * (-l ^ 2 + (1 - ε * b - η * a) * l - ε * (1 - b + b * η * a)) := by
  rw [dkCharPoly_def]; ring

private lemma dk_quad_rem_bound {a b η₀ η' ε l C : ℝ}
    (hl : |l| ≤ C * |ε|) (hη : |η'| ≤ |η₀| + 1) (hε : |ε| ≤ 1) :
    |-l ^ 2 + (1 - ε * b - η' * a) * l - ε * (1 - b + b * η' * a)| ≤
      (C ^ 2 + (1 + |b| + (|η₀| + 1) * |a|) * C +
        (|1 - b| + |b| * (|η₀| + 1) * |a|)) * |ε| := by
  have hq1 : |-l ^ 2| ≤ C ^ 2 * |ε| := by
    rw [abs_neg, abs_pow]
    calc
      |l| ^ 2 ≤ (C * |ε|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hl 2
      _ = C ^ 2 * (|ε| * |ε|) := by ring
      _ ≤ C ^ 2 * (1 * |ε|) := by gcongr
      _ = C ^ 2 * |ε| := by ring
  have hq2 : |(1 - ε * b - η' * a) * l| ≤ (1 + |b| + (|η₀| + 1) * |a|) * C * |ε| := by
    rw [abs_mul]
    have hc : |1 - ε * b - η' * a| ≤ 1 + |b| + (|η₀| + 1) * |a| := by
      have ht1 := abs_sub (1 - ε * b) (η' * a)
      have ht2 := abs_sub (1 : ℝ) (ε * b)
      simp only [abs_one, abs_mul] at ht1 ht2
      have hεb : |ε| * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right hε (abs_nonneg _)
      have hηa : |η'| * |a| ≤ (|η₀| + 1) * |a| := mul_le_mul_of_nonneg_right hη (abs_nonneg _)
      linarith
    have hmul := mul_le_mul hc hl (abs_nonneg _) (by positivity)
    linarith
  have hq3 : |ε * (1 - b + b * η' * a)| ≤ (|1 - b| + |b| * (|η₀| + 1) * |a|) * |ε| := by
    rw [abs_mul, mul_comm]
    have hc : |1 - b + b * η' * a| ≤ |1 - b| + |b| * (|η₀| + 1) * |a| := by
      have ht := abs_add_le (1 - b) (b * η' * a)
      rw [abs_mul, abs_mul] at ht
      have hba : |b| * |η'| * |a| ≤ |b| * (|η₀| + 1) * |a| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη (abs_nonneg b)) (abs_nonneg a)
      linarith
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have htri1 := abs_add_le (-l ^ 2 + (1 - ε * b - η' * a) * l) (-(ε * (1 - b + b * η' * a)))
  have htri2 := abs_add_le (-l ^ 2) ((1 - ε * b - η' * a) * l)
  rw [abs_neg] at htri1
  have hrew : -l ^ 2 + (1 - ε * b - η' * a) * l - ε * (1 - b + b * η' * a) =
      (-l ^ 2 + (1 - ε * b - η' * a) * l) + -(ε * (1 - b + b * η' * a)) := by ring
  rw [hrew]
  linarith

private lemma dk_nhds_eta_bounds {a η₀ : ℝ} {η : ℝ → ℝ}
    (hη₀ : η₀ ≠ 0) (ha1 : 1 - a ≠ 0) (hηlim : Tendsto η (𝓝 0) (𝓝 η₀)) :
    (∀ᶠ ε in 𝓝 0, |η₀ * (1 - a)| / 2 ≤ |η ε * (1 - a)|) ∧
      (∀ᶠ ε in 𝓝 0, |η ε| ≤ |η₀| + 1) ∧
      (∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1) := by
  have hηa_pos : 0 < |η₀ * (1 - a)| := abs_pos.mpr (mul_ne_zero hη₀ ha1)
  refine ⟨?_, ?_, ?_⟩
  · have hlim' : Tendsto (fun ε ↦ η ε * (1 - a)) (𝓝 0) (𝓝 (η₀ * (1 - a))) :=
      hηlim.mul_const (1 - a)
    have hdist : ∀ᶠ ε in 𝓝 0, |η ε * (1 - a) - η₀ * (1 - a)| < |η₀ * (1 - a)| / 2 :=
      (Metric.tendsto_nhds.mp hlim') (|η₀ * (1 - a)| / 2) (half_pos hηa_pos)
    filter_upwards [hdist] with ε hε
    have htri := abs_sub_abs_le_abs_sub (η₀ * (1 - a)) (η ε * (1 - a))
    rw [abs_sub_comm] at htri; linarith
  · have hdist : ∀ᶠ ε in 𝓝 0, |η ε - η₀| < 1 := (Metric.tendsto_nhds.mp hηlim) 1 zero_lt_one
    filter_upwards [hdist] with ε hε
    linarith [abs_sub_abs_le_abs_sub (η ε) η₀]
  · have hdist : ∀ᶠ ε : ℝ in 𝓝 0, |ε - 0| < 1 :=
      (Metric.tendsto_nhds.mp tendsto_id) 1 zero_lt_one
    filter_upwards [hdist] with ε hε
    simpa using hε.le

/-- General `O(ε^2)` Vieta asymptotic expansion of the real slow eigenvalue `λ_M(ε)` and complex
focus real part `α_M(ε) = (1 - ε b - η(ε) a - λ_M(ε)) / 2` in strip `M = {μ < x < 1}` (`s = 1`)
for any branch `η(ε) → η₀ ≠ 0` with `1 - a ≠ 0`, `λ_M(ε) → 0`, and negative complex-focus
discriminant `(1 - η₀ a)^2 < 4 η₀ (1 - a)` (guaranteeing a complex-conjugate eigenvalue pair with
`β_M > 0` near `ε = 0`). -/
theorem dk_mid_eigenvalues_isBigO {a b η₀ : ℝ} {η lamM : ℝ → ℝ}
    (hη₀ : η₀ ≠ 0) (ha1 : 1 - a ≠ 0)
    (hdisc : (1 - η₀ * a) ^ 2 < 4 * η₀ * (1 - a))
    (hηlim : Tendsto η (𝓝 0) (𝓝 η₀))
    (hroot : ∀ᶠ ε in 𝓝 0, dkCharPoly 1 a b (η ε) ε (lamM ε) = 0)
    (hlim : Tendsto lamM (𝓝 0) (𝓝 0)) :
    lamM =O[𝓝 0] id ∧
      (fun ε ↦ lamM ε - ((a * b - a - b) / (1 - a)) * ε) =O[𝓝 0] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦ (1 - ε * b - η ε * a - lamM ε) / 2 -
        ((1 - a * η ε) / 2 + (a / (2 * (1 - a))) * ε)) =O[𝓝 0] (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in 𝓝 0, ∃ βM : ℝ, 0 < βM ∧ ∀ lam : ℝ,
        dkCharPoly 1 a b (η ε) ε lam =
          -(lam - lamM ε) * ((lam - (1 - ε * b - η ε * a - lamM ε) / 2) ^ 2 + βM ^ 2) := by
  have hηa_pos : 0 < |η₀ * (1 - a)| := abs_pos.mpr (mul_ne_zero hη₀ ha1)
  obtain ⟨hη_lb, hη_ub, hε_small⟩ := dk_nhds_eta_bounds hη₀ ha1 hηlim
  let Q : ℝ → ℝ := fun ε ↦
    -(lamM ε) ^ 2 + (1 - ε * b - η ε * a) * lamM ε - ε * (1 - b + b * η ε * a)
  have hQ_lim : Tendsto Q (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε ↦ -(lamM ε) ^ 2) (𝓝 0) (𝓝 0) := by simpa using (hlim.pow 2).neg
    have h2 : Tendsto (fun ε ↦ (1 - ε * b - η ε * a) * lamM ε) (𝓝 0) (𝓝 0) := by
      have hc : Tendsto (fun ε ↦ 1 - ε * b - η ε * a) (𝓝 0) (𝓝 (1 - 0 * b - η₀ * a)) :=
        ((tendsto_const_nhds.sub (tendsto_id.mul_const b)).sub (hηlim.mul_const a))
      simpa using hc.mul hlim
    have h3 : Tendsto (fun ε ↦ ε * (1 - b + b * η ε * a)) (𝓝 0) (𝓝 0) := by
      have hc : Tendsto (fun ε ↦ 1 - b + b * η ε * a) (𝓝 0) (𝓝 (1 - b + b * η₀ * a)) :=
        tendsto_const_nhds.add ((hηlim.const_mul b).mul_const a)
      simpa using tendsto_id.mul hc
    simpa [Q] using (h1.add h2).sub h3
  have hQ_ub : ∀ᶠ ε in 𝓝 0, |Q ε| ≤ |η₀ * (1 - a)| / 4 := by
    have hdist : ∀ᶠ ε in 𝓝 0, |Q ε - 0| < |η₀ * (1 - a)| / 4 :=
      (Metric.tendsto_nhds.mp hQ_lim) (|η₀ * (1 - a)| / 4) (by positivity)
    filter_upwards [hdist] with ε hε; simpa using hε.le
  set C₁ : ℝ := 4 * (|η₀| + 1) * |b + a - b * a| / |η₀ * (1 - a)|
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  have hlam_bound : ∀ᶠ ε in 𝓝 0, |lamM ε| ≤ C₁ * |ε| := by
    filter_upwards [hroot, hη_lb, hQ_ub, hη_ub] with ε hr hlb hqub hηub
    have hsplit := dkCharPoly_one_split a b (η ε) ε (lamM ε)
    rw [hr] at hsplit
    have hid : η ε * (1 - a) * lamM ε = lamM ε * Q ε - η ε * (b + a - b * a) * ε := by
      dsimp [Q]; linarith
    have habs_lhs : |η ε * (1 - a)| * |lamM ε| = |η ε * (1 - a) * lamM ε| := (abs_mul _ _).symm
    have habs_rhs : |lamM ε * Q ε - η ε * (b + a - b * a) * ε| ≤
        |lamM ε| * (|η₀ * (1 - a)| / 4) + (|η₀| + 1) * |b + a - b * a| * |ε| := by
      calc
        |lamM ε * Q ε - η ε * (b + a - b * a) * ε|
            ≤ |lamM ε * Q ε| + |η ε * (b + a - b * a) * ε| := abs_sub _ _
        _ = |lamM ε| * |Q ε| + |η ε| * |b + a - b * a| * |ε| := by rw [abs_mul, abs_mul, abs_mul]
        _ ≤ |lamM ε| * (|η₀ * (1 - a)| / 4) + (|η₀| + 1) * |b + a - b * a| * |ε| := by gcongr
    have h1 : (|η₀ * (1 - a)| / 2) * |lamM ε| ≤ |η ε * (1 - a)| * |lamM ε| :=
      mul_le_mul_of_nonneg_right hlb (abs_nonneg _)
    have h2 : (|η₀ * (1 - a)| / 4) * |lamM ε| ≤ (|η₀| + 1) * |b + a - b * a| * |ε| := by
      linarith [congrArg abs hid]
    rw [div_mul_eq_mul_div, le_div_iff₀ hηa_pos]; linarith
  have hO1 : lamM =O[𝓝 0] id := by
    rw [Asymptotics.isBigO_iff]; refine ⟨C₁, ?_⟩
    filter_upwards [hlam_bound] with ε hε; simpa [Real.norm_eq_abs] using hε
  set KQ : ℝ := C₁ ^ 2 + (1 + |b| + (|η₀| + 1) * |a|) * C₁ + (|1 - b| + |b| * (|η₀| + 1) * |a|)
  set C₂ : ℝ := 2 * C₁ * KQ / |η₀ * (1 - a)|
  have hO2_bound : ∀ᶠ ε in 𝓝 0,
      |lamM ε - ((a * b - a - b) / (1 - a)) * ε| ≤ C₂ * |ε ^ 2| := by
    filter_upwards [hroot, hη_lb, hη_ub, hlam_bound, hε_small] with ε hr hlb hηub hlb1 hε1
    have hsplit := dkCharPoly_one_split a b (η ε) ε (lamM ε)
    rw [hr] at hsplit
    have hid : η ε * (1 - a) * (lamM ε - ((a * b - a - b) / (1 - a)) * ε) =
        lamM ε * Q ε := by
      have hcancel : η ε * (1 - a) * (((a * b - a - b) / (1 - a)) * ε) =
          -η ε * (b + a - b * a) * ε := by
        field_simp [ha1]; ring
      dsimp [Q]; linarith
    have hQ_eps : |Q ε| ≤ KQ * |ε| :=
      dk_quad_rem_bound (a := a) (b := b) (η₀ := η₀) hlb1 hηub hε1
    have habs_prod :
        (|η₀ * (1 - a)| / 2) * |lamM ε - ((a * b - a - b) / (1 - a)) * ε| ≤
          (C₁ * |ε|) * (KQ * |ε|) := by
      calc
        (|η₀ * (1 - a)| / 2) * |lamM ε - ((a * b - a - b) / (1 - a)) * ε|
            ≤ |η ε * (1 - a)| * |lamM ε - ((a * b - a - b) / (1 - a)) * ε| :=
              mul_le_mul_of_nonneg_right hlb (abs_nonneg _)
        _ = |lamM ε * Q ε| := by rw [← abs_mul, hid]
        _ = |lamM ε| * |Q ε| := abs_mul _ _
        _ ≤ (C₁ * |ε|) * (KQ * |ε|) := mul_le_mul hlb1 hQ_eps (abs_nonneg _) (by positivity)
    rw [abs_pow]
    have hdiv : |lamM ε - ((a * b - a - b) / (1 - a)) * ε| ≤
        (C₁ * |ε|) * (KQ * |ε|) / (|η₀ * (1 - a)| / 2) := by
      rw [le_div_iff₀ (half_pos hηa_pos)]; linarith
    have hC₂_eq : (C₁ * |ε|) * (KQ * |ε|) / (|η₀ * (1 - a)| / 2) = C₂ * |ε| ^ 2 := by
      dsimp [C₂]; field_simp [hηa_pos.ne']
    linarith
  have hO2 : (fun ε ↦ lamM ε - ((a * b - a - b) / (1 - a)) * ε) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨C₂, ?_⟩
    filter_upwards [hO2_bound] with ε hε; simpa [Real.norm_eq_abs] using hε
  have hO3 :
      (fun ε ↦ (1 - ε * b - η ε * a - lamM ε) / 2 -
        ((1 - a * η ε) / 2 + (a / (2 * (1 - a))) * ε)) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨C₂ / 2, ?_⟩
    filter_upwards [hO2_bound] with ε hε
    have halg :
        (1 - ε * b - η ε * a - lamM ε) / 2 -
          ((1 - a * η ε) / 2 + (a / (2 * (1 - a))) * ε) =
          -(lamM ε - ((a * b - a - b) / (1 - a)) * ε) / 2 := by field_simp [ha1]; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, halg, abs_div, abs_neg,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  have hβ_fac : ∀ᶠ ε in 𝓝 0, ∃ βM : ℝ, 0 < βM ∧ ∀ lam : ℝ,
      dkCharPoly 1 a b (η ε) ε lam =
        -(lam - lamM ε) * ((lam - (1 - ε * b - η ε * a - lamM ε) / 2) ^ 2 + βM ^ 2) := by
    let α : ℝ → ℝ := fun ε ↦ (1 - ε * b - η ε * a - lamM ε) / 2
    let βsq : ℝ → ℝ := fun ε ↦
      (η ε + ε - ε * b * 1 + ε * b * η ε * a - η ε * a * 1) - (α ε) ^ 2 - 2 * (α ε) * lamM ε
    have hα_lim : Tendsto α (𝓝 0) (𝓝 ((1 - η₀ * a) / 2)) := by
      have h : Tendsto (fun ε : ℝ ↦ (1 - ε * b - η ε * a - lamM ε) / 2)
          (𝓝 0) (𝓝 ((1 - 0 * b - η₀ * a - 0) / 2)) :=
        (((tendsto_const_nhds.sub (tendsto_id.mul_const b)).sub
          (hηlim.mul_const a)).sub hlim).div_const 2
      simpa [α, zero_mul, sub_zero] using h
    have hlin_lim : Tendsto
        (fun ε : ℝ ↦ η ε + ε - ε * b * 1 + ε * b * η ε * a - η ε * a * 1)
        (𝓝 0) (𝓝 (η₀ * (1 - a))) := by
      have h : Tendsto
          (fun ε : ℝ ↦ η ε + ε - ε * b * 1 + ε * b * η ε * a - η ε * a * 1)
          (𝓝 0) (𝓝 (η₀ + 0 - 0 * b * 1 + 0 * b * η₀ * a - η₀ * a * 1)) :=
        ((((hηlim.add tendsto_id).sub
          ((tendsto_id.mul_const b).mul_const 1)).add
          (((tendsto_id.mul_const b).mul hηlim).mul_const a)).sub
          ((hηlim.mul_const a).mul_const 1))
      have hlim_eq : η₀ + 0 - 0 * b * 1 + 0 * b * η₀ * a - η₀ * a * 1 = η₀ * (1 - a) := by ring
      rwa [hlim_eq] at h
    have hβsq_lim : Tendsto βsq (𝓝 0) (𝓝 (η₀ * (1 - a) - ((1 - η₀ * a) / 2) ^ 2)) := by
      have h := (hlin_lim.sub (hα_lim.pow 2)).sub ((hα_lim.const_mul 2).mul hlim)
      simpa [βsq, mul_zero, sub_zero] using h
    have hlim_pos : 0 < η₀ * (1 - a) - ((1 - η₀ * a) / 2) ^ 2 := by linarith
    have hβsq_pos : ∀ᶠ ε in 𝓝 0, 0 < βsq ε := hβsq_lim.eventually (Ioi_mem_nhds hlim_pos)
    filter_upwards [hroot, hβsq_pos] with ε hr hpos
    refine ⟨Real.sqrt (βsq ε), Real.sqrt_pos.mpr hpos, fun lam ↦ ?_⟩
    rw [Real.sq_sqrt hpos.le]
    exact dkCharPoly_factor_of_root hr lam
  exact ⟨hO1, hO2, hO3, hβ_fac⟩

/-- Constant-`η` asymptotic Vieta expansions of the real slow eigenvalue `λ_M(ε)` and complex
focus real part `α_M(ε) = (1 - ε b - η a - λ_M(ε)) / 2` in strip `M = {μ < x < 1}` (`s = 1`)
under the complex-conjugate focus condition `(1 - η a)^2 < 4 η (1 - a)`:
`λ_M(ε) = ((a b - a - b) / (1 - a)) ε + O(ε^2)`,
`α_M(ε) = (1 - a η) / 2 + (a / (2 (1 - a))) ε + O(ε^2)`, and `β_M(ε) > 0` near `ε = 0`. -/
theorem dk_mid_eigenvalues_isBigO_const {a b η : ℝ} {lamM : ℝ → ℝ}
    (hη : η ≠ 0) (ha1 : 1 - a ≠ 0)
    (hdisc : (1 - η * a) ^ 2 < 4 * η * (1 - a))
    (hroot : ∀ᶠ ε in 𝓝 0, dkCharPoly 1 a b η ε (lamM ε) = 0)
    (hlim : Tendsto lamM (𝓝 0) (𝓝 0)) :
    (fun ε ↦ lamM ε - ((a * b - a - b) / (1 - a)) * ε) =O[𝓝 0] (fun ε ↦ ε ^ 2) ∧
      (fun ε ↦ (1 - ε * b - η * a - lamM ε) / 2 -
        ((1 - a * η) / 2 + (a / (2 * (1 - a))) * ε)) =O[𝓝 0] (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in 𝓝 0, ∃ βM : ℝ, 0 < βM ∧ ∀ lam : ℝ,
        dkCharPoly 1 a b η ε lam =
          -(lam - lamM ε) * ((lam - (1 - ε * b - η * a - lamM ε) / 2) ^ 2 + βM ^ 2) := by
  obtain ⟨_, h2, h3, h4⟩ :=
    dk_mid_eigenvalues_isBigO hη ha1 hdisc tendsto_const_nhds hroot hlim
  exact ⟨h2, h3, h4⟩

/-- Concrete numerical verification at `a = 4/5`, `b = 1/2`, `η = 1/2` documenting the `1 - a` vs
`a + 1` denominator discrepancy in lines 883–884 of `PDTV.tex`: the true `O(ε)` coefficient of
`λ_M` is `-9/2 ≠ -1/2` and that of `α_M` is `2 ≠ 0`. -/
theorem dk_stiffness_coeff_discrepancy :
    let a : ℝ := 4 / 5
    let b : ℝ := 1 / 2
    let η : ℝ := 1 / 2
    (1 - a * η) / 2 = 3 / 10 ∧
      (a * b - a - b) / (1 - a) = -9 / 2 ∧
      (a * b - a - b) / (a + 1) = -1 / 2 ∧
      a / (2 * (1 - a)) = 2 ∧
      a * (1 - 2 * b) / (2 * (a + 1)) = 0 := by
  norm_num

/-- Non-stiff parameter relation `\eqref{eq:Mod_DK_nonstiff}` (`η(ε) = 1 / a + η₁ ε` with
`0 < a < 1`): both the slow eigenvalue `λ_M(ε)` and the complex focus real part
`α_M(ε) = (1 - ε b - η(ε) a - λ_M(ε)) / 2` are of the same order `O(ε)` as `ε → 0`, with a
complex-conjugate pair (`β_M(ε) > 0`) near `ε = 0`. -/
theorem dk_mod_nonstiff_same_order {a b η₁ : ℝ} {lamM : ℝ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hroot : ∀ᶠ ε in 𝓝 0, dkCharPoly 1 a b (1 / a + η₁ * ε) ε (lamM ε) = 0)
    (hlim : Tendsto lamM (𝓝 0) (𝓝 0)) :
    lamM =O[𝓝 0] id ∧
      (fun ε ↦ (1 - ε * b - (1 / a + η₁ * ε) * a - lamM ε) / 2) =O[𝓝 0] id ∧
      (fun ε ↦ (1 - ε * b - (1 / a + η₁ * ε) * a - lamM ε) / 2 -
        (a * (1 - η₁ * (1 - a)) / (2 * (1 - a))) * ε) =O[𝓝 0] (fun ε ↦ ε ^ 2) ∧
      ∀ᶠ ε in 𝓝 0, ∃ βM : ℝ, 0 < βM ∧ ∀ lam : ℝ,
        dkCharPoly 1 a b (1 / a + η₁ * ε) ε lam =
          -(lam - lamM ε) *
            ((lam - (1 - ε * b - (1 / a + η₁ * ε) * a - lamM ε) / 2) ^ 2 + βM ^ 2) := by
  have ha : a ≠ 0 := ha0.ne'
  have ha1' : 1 - a ≠ 0 := (sub_pos.mpr ha1).ne'
  have hdisc : (1 - (1 / a) * a) ^ 2 < 4 * (1 / a) * (1 - a) := by
    have h0 : 1 - (1 / a) * a = 0 := by field_simp [ha]; ring
    have h1ma : 0 < 1 - a := sub_pos.mpr ha1
    rw [h0, zero_pow two_ne_zero]
    positivity
  let η : ℝ → ℝ := fun ε ↦ 1 / a + η₁ * ε
  have hηlim : Tendsto η (𝓝 0) (𝓝 (1 / a)) := by
    have h : Tendsto (fun ε : ℝ ↦ 1 / a + η₁ * ε) (𝓝 0) (𝓝 (1 / a + η₁ * 0)) :=
      tendsto_const_nhds.add (tendsto_id.const_mul η₁)
    simpa [η, add_zero] using h
  obtain ⟨hO_lam, _, hO_α, hβ⟩ :=
    dk_mid_eigenvalues_isBigO (one_div_ne_zero ha) ha1' hdisc hηlim hroot hlim
  have hα_rewrite : ∀ ε,
      (1 - ε * b - η ε * a - lamM ε) / 2 -
        ((1 - a * η ε) / 2 + (a / (2 * (1 - a))) * ε) =
        (1 - ε * b - (1 / a + η₁ * ε) * a - lamM ε) / 2 -
          (a * (1 - η₁ * (1 - a)) / (2 * (1 - a))) * ε := fun ε ↦ by
    dsimp [η]; field_simp [ha, ha1']; ring
  have hO_α' :
      (fun ε ↦ (1 - ε * b - (1 / a + η₁ * ε) * a - lamM ε) / 2 -
        (a * (1 - η₁ * (1 - a)) / (2 * (1 - a))) * ε) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    simpa only [hα_rewrite] using hO_α
  have hO_α_id : (fun ε ↦ (1 - ε * b - (1 / a + η₁ * ε) * a - lamM ε) / 2) =O[𝓝 0] id := by
    rw [Asymptotics.isBigO_iff] at hO_α' ⊢
    rcases hO_α' with ⟨C, hC⟩
    have hε1 : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
      have hdist : ∀ᶠ ε : ℝ in 𝓝 0, |ε - 0| < 1 :=
        (Metric.tendsto_nhds.mp tendsto_id) 1 zero_lt_one
      filter_upwards [hdist] with ε hε; simpa using hε.le
    refine ⟨|C| + |a * (1 - η₁ * (1 - a)) / (2 * (1 - a))|, ?_⟩
    filter_upwards [hC, hε1] with ε hε h1
    simp only [Real.norm_eq_abs, id_eq] at hε ⊢
    set c₀ : ℝ := a * (1 - η₁ * (1 - a)) / (2 * (1 - a))
    set α : ℝ := (1 - ε * b - (1 / a + η₁ * ε) * a - lamM ε) / 2
    have htri := abs_add_le (α - c₀ * ε) (c₀ * ε)
    rw [sub_add_cancel, abs_mul] at htri
    have hsq : C * |ε ^ 2| ≤ |C| * |ε| := by
      rw [abs_pow]
      calc
        C * |ε| ^ 2 ≤ |C| * (|ε| * |ε|) := by nlinarith [le_abs_self C, sq_nonneg |ε|]
        _ ≤ |C| * (1 * |ε|) := by gcongr
        _ = |C| * |ε| := by ring
    linarith
  exact ⟨hO_lam, hO_α_id, hO_α', hβ⟩

/-- Non-vacuity existence theorem: whenever `η(ε) → η₀ ≠ 0` and `1 - a ≠ 0`, there exists a real
eigenvalue branch `λ_M : ℝ → ℝ` solving `dkCharPoly 1 a b (η ε) ε (λ_M ε) = 0` near `0` with
`λ_M(ε) → 0` as `ε → 0`. -/
theorem exists_dk_mid_eigenvalue_branch {a b η₀ : ℝ} {η : ℝ → ℝ}
    (hη₀ : η₀ ≠ 0) (ha1 : 1 - a ≠ 0)
    (hηlim : Tendsto η (𝓝 0) (𝓝 η₀)) :
    ∃ lamM : ℝ → ℝ,
      (∀ᶠ ε in 𝓝 0, dkCharPoly 1 a b (η ε) ε (lamM ε) = 0) ∧
      Tendsto lamM (𝓝 0) (𝓝 0) :=
  exists_dk_eigenvalue_branch hη₀ (by simpa using ha1) hηlim

end ModifiedDK

end Papers.arxiv_2111_12416
