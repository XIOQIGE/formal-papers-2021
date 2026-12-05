module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cenk Demir, Shumon Koga, and Miroslav Krstic, "Neuron Growth Control by PDE Backstepping: Axon
Length Regulation by Tubulin Flux Actuation in Soma", arXiv:2109.14095 (v1, 2021-09-28),
https://arxiv.org/abs/2109.14095. Original paper copyright (c) 2021 the authors, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Poincaré and Agmon Inequalities for 1D Target PDEs (`arXiv:2109.14095v1`)

Formalization of Section 4.2 ("Useful inequalities") of Cenk Demir, Shumon Koga, and Miroslav
Krstic, *Neuron Growth Control by PDE Backstepping: Axon Length Regulation by Tubulin Flux
Actuation in Soma* (`final_CDC_draft.tex`, `arXiv:2109.14095v1`,
lines 543–554).

On a time-varying spatial interval $[0, l]$ with $0 \le l \le \bar{l}$, functions $w$ satisfying
a right-endpoint Dirichlet condition $w(l) = 0$ and a left-endpoint Robin condition
$w_x(0) = \gamma w(0)$ satisfy the Poincaré inequalities for $w$ and $w_x$ together with Agmon's
pointwise and endpoint inequality for $w_x$.

## Main declarations

- **Interval Cauchy–Schwarz inequalities**:
  - `intervalIntegral_sq_le_of_continuousOn`
  - `abs_intervalIntegral_mul_le_of_continuousOn`
  - `sq_intervalIntegral_mul_le_of_continuousOn`
- **Dirichlet pointwise and Poincaré inequalities**:
  - `sq_le_sub_mul_integral_deriv_sq_of_eq_zero`
  - `sq_zero_le_mul_integral_deriv_sq_of_eq_zero`
  - `poincare_dirichlet_right`
  - `poincare_dirichlet_right_bound`
- **Robin Agmon and derivative Poincaré inequalities**:
  - `agmon_robin_pointwise`
  - `agmon_robin_endpoint`
  - `poincare_robin_deriv`
- **Concrete benchmark witnesses on $[0, 1]$**:
  - `poincare_agmon_linear_witness`
  - `poincare_agmon_quadratic_witness`

## Source correspondence

Corresponds to `final_CDC_draft.tex` (Section 4.2, lines 543–554),
using the length bound `` (lines 538–539) and target boundary conditions
`` and `` (lines 351–352):
- `` (first inequality): `poincare_dirichlet_right` and
  `poincare_dirichlet_right_bound`.
- `` (second inequality): `poincare_robin_deriv`.
- ``: `agmon_robin_pointwise` and `agmon_robin_endpoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_14095

open MeasureTheory Set

/-! ### Interval Cauchy–Schwarz inequalities -/

/-- **Squared Cauchy–Schwarz inequality for continuous functions on `[a, b]`.** For `a ≤ b` and
`f, g` continuous on `[a, b]`,
`(∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2`. -/
theorem sq_intervalIntegral_mul_le_of_continuousOn {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2 := by
  have hfL2 : MemLp f 2 (volume.restrict (Ioc a b)) :=
    hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  have hgL2 : MemLp g 2 (volume.restrict (Ioc a b)) :=
    hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  simpa only [intervalIntegral.integral_of_le hab] using
    TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hfL2 hgL2

/-- **Cauchy–Schwarz inequality for continuous functions on `[a, b]`.** For `a ≤ b` and `f, g`
continuous on `[a, b]`,
`|∫ x in a..b, f x * g x| ≤ √(∫ x in a..b, f x ^ 2) * √(∫ x in a..b, g x ^ 2)`. -/
theorem abs_intervalIntegral_mul_le_of_continuousOn {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    |∫ x in a..b, f x * g x| ≤
      Real.sqrt (∫ x in a..b, f x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) := by
  have hf0 : 0 ≤ ∫ x in a..b, f x ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hsq : |∫ x in a..b, f x * g x| ^ 2 ≤ (∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2 := by
    rw [sq_abs]
    exact sq_intervalIntegral_mul_le_of_continuousOn hab hf hg
  calc |∫ x in a..b, f x * g x|
      ≤ Real.sqrt ((∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2) :=
        Real.le_sqrt_of_sq_le hsq
    _ = Real.sqrt (∫ x in a..b, f x ^ 2) * Real.sqrt (∫ x in a..b, g x ^ 2) :=
        Real.sqrt_mul hf0 _

/-- **Jensen/Cauchy–Schwarz bound for the squared integral on `[a, b]`.** For `a ≤ b` and `f`
continuous on `[a, b]`, `(∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2`. -/
theorem intervalIntegral_sq_le_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  have hcs := sq_intervalIntegral_mul_le_of_continuousOn hab hf
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc a b))
  simpa [mul_comm] using hcs

/-! ### Fundamental theorem of calculus helper on subintervals of `[0, l]` -/

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {f f' : ℝ → ℝ} {l a b : ℝ}
    (hf : ContinuousOn f (Icc 0 l)) (hf' : ContinuousOn f' (Icc 0 l))
    (hd : ∀ x ∈ Icc 0 l, HasDerivWithinAt f (f' x) (Icc 0 l) x)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ l) :
    ∫ x in a..b, f' x = f b - f a := by
  have hsub : Icc a b ⊆ Icc 0 l := Icc_subset_Icc ha hb
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf.mono hsub)
    (fun y hy ↦ (hd y (hsub (mem_Icc_of_Ioo hy))).hasDerivAt
      (Icc_mem_nhds (ha.trans_lt hy.1) (hy.2.trans_le hb)))
    ((hf'.mono hsub).intervalIntegrable_of_Icc hab)

/-! ### Dirichlet pointwise and Poincaré inequalities -/

/-- **Pointwise bound for a function vanishing at the right endpoint.** If `w` has continuous
derivative `wx` on `[0, l]` and `w l = 0`, then `w x ^ 2 ≤ (l - x) * ∫ y in 0..l, wx y ^ 2` for
every `x ∈ [0, l]`. -/
theorem sq_le_sub_mul_integral_deriv_sq_of_eq_zero {w wx : ℝ → ℝ} {l x : ℝ} (hl : 0 ≤ l)
    (hw : ContinuousOn w (Icc 0 l)) (hwx : ContinuousOn wx (Icc 0 l))
    (hd : ∀ y ∈ Icc 0 l, HasDerivWithinAt w (wx y) (Icc 0 l) y) (hwl : w l = 0)
    (hx : x ∈ Icc 0 l) :
    w x ^ 2 ≤ (l - x) * ∫ y in (0 : ℝ)..l, wx y ^ 2 := by
  have hFTC : ∫ y in x..l, wx y = -w x := by
    rw [integral_eq_sub_of_hasDerivWithinAt_Icc hw hwx hd hx.1 hx.2 le_rfl, hwl, zero_sub]
  have hcs : w x ^ 2 ≤ (l - x) * ∫ y in x..l, wx y ^ 2 := by
    rw [← neg_sq (w x), ← hFTC]
    exact intervalIntegral_sq_le_of_continuousOn hx.2 (hwx.mono (Icc_subset_Icc_left hx.1))
  have hmono : ∫ y in x..l, wx y ^ 2 ≤ ∫ y in (0 : ℝ)..l, wx y ^ 2 :=
    intervalIntegral.integral_mono_interval hx.1 hx.2 le_rfl
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ((hwx.pow 2).intervalIntegrable_of_Icc hl)
  exact hcs.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hx.2))

/-- **Left-endpoint bound for a function vanishing at the right endpoint.** Specialization of
`sq_le_sub_mul_integral_deriv_sq_of_eq_zero` at `x = 0`: `w 0 ^ 2 ≤ l * ∫ y in 0..l, wx y ^ 2`. -/
theorem sq_zero_le_mul_integral_deriv_sq_of_eq_zero {w wx : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ContinuousOn w (Icc 0 l)) (hwx : ContinuousOn wx (Icc 0 l))
    (hd : ∀ y ∈ Icc 0 l, HasDerivWithinAt w (wx y) (Icc 0 l) y) (hwl : w l = 0) :
    w 0 ^ 2 ≤ l * ∫ y in (0 : ℝ)..l, wx y ^ 2 := by
  simpa only [sub_zero] using
    sq_le_sub_mul_integral_deriv_sq_of_eq_zero hl hw hwx hd hwl ⟨le_rfl, hl⟩

/-- **Sharp 1D Poincaré inequality with right Dirichlet boundary condition.** If `0 ≤ l`, `w` has
continuous derivative `wx` on `[0, l]`, and `w l = 0`, then
`∫ x in 0..l, w x ^ 2 ≤ (l ^ 2 / 2) * ∫ x in 0..l, wx x ^ 2`. -/
theorem poincare_dirichlet_right {w wx : ℝ → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (hw : ContinuousOn w (Icc 0 l)) (hwx : ContinuousOn wx (Icc 0 l))
    (hd : ∀ x ∈ Icc 0 l, HasDerivWithinAt w (wx x) (Icc 0 l) x) (hwl : w l = 0) :
    ∫ x in (0 : ℝ)..l, w x ^ 2 ≤ (l ^ 2 / 2) * ∫ x in (0 : ℝ)..l, wx x ^ 2 := by
  set E : ℝ := ∫ y in (0 : ℝ)..l, wx y ^ 2
  have hint_w : IntervalIntegrable (fun x ↦ w x ^ 2) volume 0 l :=
    (hw.pow 2).intervalIntegrable_of_Icc hl
  have hint_rhs : IntervalIntegrable (fun x ↦ (l - x) * E) volume 0 l :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 l
  have hmono : ∫ x in (0 : ℝ)..l, w x ^ 2 ≤ ∫ x in (0 : ℝ)..l, (l - x) * E :=
    intervalIntegral.integral_mono_on hl hint_w hint_rhs fun x hx ↦
      sq_le_sub_mul_integral_deriv_sq_of_eq_zero hl hw hwx hd hwl hx
  have hlin : ∫ x in (0 : ℝ)..l, (l - x) = l ^ 2 / 2 := by
    have hderiv (x : ℝ) (_ : x ∈ uIcc (0 : ℝ) l) :
        HasDerivAt (fun t : ℝ ↦ l * t - t ^ 2 * (1 / 2)) (l - x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ l * t) l x := by
        simpa using (hasDerivAt_id' x).const_mul l
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 / 2 : ℝ)) x x := by
        convert (hasDerivAt_pow 2 x).mul_const (1 / 2 : ℝ) using 1
        ring
      exact h1.fun_sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable 0 l)]
    ring
  rw [intervalIntegral.integral_mul_const, hlin] at hmono
  exact hmono

/-- **Poincaré inequality on `[0, l]` with upper length bound `l ≤ lbar`.** Under a right
Dirichlet condition `w l = 0` and `0 ≤ l ≤ lbar`,
`∫ x in 0..l, w x ^ 2 ≤ 4 * lbar ^ 2 * ∫ x in 0..l, wx x ^ 2`. -/
theorem poincare_dirichlet_right_bound {w wx : ℝ → ℝ} {l lbar : ℝ} (hl : 0 ≤ l)
    (hlbar : l ≤ lbar) (hw : ContinuousOn w (Icc 0 l)) (hwx : ContinuousOn wx (Icc 0 l))
    (hd : ∀ x ∈ Icc 0 l, HasDerivWithinAt w (wx x) (Icc 0 l) x) (hwl : w l = 0) :
    ∫ x in (0 : ℝ)..l, w x ^ 2 ≤ 4 * lbar ^ 2 * ∫ x in (0 : ℝ)..l, wx x ^ 2 := by
  have hsharp := poincare_dirichlet_right hl hw hwx hd hwl
  have hE : 0 ≤ ∫ x in (0 : ℝ)..l, wx x ^ 2 :=
    intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _
  have hc : l ^ 2 / 2 ≤ 4 * lbar ^ 2 := by nlinarith
  exact hsharp.trans (mul_le_mul_of_nonneg_right hc hE)

/-! ### Robin Agmon and derivative Poincaré inequalities -/

/-- **Pointwise Agmon-type bound under a left Robin boundary condition.** If `0 ≤ l`, `wx` has
continuous derivative `wxx` on `[0, l]`, and `wx 0 = γ * w 0`, then for every `x ∈ [0, l]`,
`wx x ^ 2 ≤ 2 * γ ^ 2 * w 0 ^ 2 + 2 * l * ∫ y in 0..l, wxx y ^ 2`. -/
theorem agmon_robin_pointwise {w wx wxx : ℝ → ℝ} {l γ x : ℝ} (hl : 0 ≤ l)
    (hwx : ContinuousOn wx (Icc 0 l)) (hwxx : ContinuousOn wxx (Icc 0 l))
    (hd : ∀ y ∈ Icc 0 l, HasDerivWithinAt wx (wxx y) (Icc 0 l) y) (hrobin : wx 0 = γ * w 0)
    (hx : x ∈ Icc 0 l) :
    wx x ^ 2 ≤ 2 * γ ^ 2 * w 0 ^ 2 + 2 * l * ∫ y in (0 : ℝ)..l, wxx y ^ 2 := by
  have hFTC : wx x = γ * w 0 + ∫ y in (0 : ℝ)..x, wxx y := by
    have h := integral_eq_sub_of_hasDerivWithinAt_Icc hwx hwxx hd le_rfl hx.1 hx.2
    linarith
  have hsq : wx x ^ 2 ≤ 2 * (γ * w 0) ^ 2 + 2 * (∫ y in (0 : ℝ)..x, wxx y) ^ 2 := by
    rw [hFTC]
    nlinarith [sq_nonneg (γ * w 0 - ∫ y in (0 : ℝ)..x, wxx y)]
  have hcs : (∫ y in (0 : ℝ)..x, wxx y) ^ 2 ≤ x * ∫ y in (0 : ℝ)..x, wxx y ^ 2 := by
    simpa only [sub_zero] using
      intervalIntegral_sq_le_of_continuousOn hx.1 (hwxx.mono (Icc_subset_Icc_right hx.2))
  have hmono : ∫ y in (0 : ℝ)..x, wxx y ^ 2 ≤ ∫ y in (0 : ℝ)..l, wxx y ^ 2 :=
    intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hwxx.pow 2).intervalIntegrable_of_Icc hl)
  have hEx : 0 ≤ ∫ y in (0 : ℝ)..x, wxx y ^ 2 :=
    intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _
  have hlen : x * ∫ y in (0 : ℝ)..x, wxx y ^ 2 ≤ l * ∫ y in (0 : ℝ)..l, wxx y ^ 2 :=
    mul_le_mul hx.2 hmono hEx hl
  have h2 : (γ * w 0) ^ 2 = γ ^ 2 * w 0 ^ 2 := by ring
  linarith

/-- **Endpoint Agmon inequality under a left Robin boundary condition.** If `0 ≤ l ≤ lbar`, `wx`
has continuous derivative `wxx` on `[0, l]`, and `wx 0 = γ * w 0`, then
`wx l ^ 2 ≤ 2 * γ ^ 2 * w 0 ^ 2 + 4 * lbar * ∫ y in 0..l, wxx y ^ 2`. -/
theorem agmon_robin_endpoint {w wx wxx : ℝ → ℝ} {l lbar γ : ℝ} (hl : 0 ≤ l) (hlbar : l ≤ lbar)
    (hwx : ContinuousOn wx (Icc 0 l)) (hwxx : ContinuousOn wxx (Icc 0 l))
    (hd : ∀ y ∈ Icc 0 l, HasDerivWithinAt wx (wxx y) (Icc 0 l) y) (hrobin : wx 0 = γ * w 0) :
    wx l ^ 2 ≤ 2 * γ ^ 2 * w 0 ^ 2 + 4 * lbar * ∫ y in (0 : ℝ)..l, wxx y ^ 2 := by
  have hpt := agmon_robin_pointwise hl hwx hwxx hd hrobin ⟨hl, le_rfl⟩
  have hE : 0 ≤ ∫ y in (0 : ℝ)..l, wxx y ^ 2 :=
    intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _
  nlinarith

/-- **Poincaré inequality for `wx` under a left Robin boundary condition.** If `0 ≤ l ≤ lbar`,
`wx` has continuous derivative `wxx` on `[0, l]`, and `wx 0 = γ * w 0`, then
`∫ x in 0..l, wx x ^ 2 ≤ 2 * lbar * γ ^ 2 * w 0 ^ 2 + 4 * lbar ^ 2 * ∫ x in 0..l, wxx x ^ 2`. -/
theorem poincare_robin_deriv {w wx wxx : ℝ → ℝ} {l lbar γ : ℝ} (hl : 0 ≤ l) (hlbar : l ≤ lbar)
    (hwx : ContinuousOn wx (Icc 0 l)) (hwxx : ContinuousOn wxx (Icc 0 l))
    (hd : ∀ y ∈ Icc 0 l, HasDerivWithinAt wx (wxx y) (Icc 0 l) y) (hrobin : wx 0 = γ * w 0) :
    ∫ x in (0 : ℝ)..l, wx x ^ 2 ≤
      2 * lbar * γ ^ 2 * w 0 ^ 2 + 4 * lbar ^ 2 * ∫ x in (0 : ℝ)..l, wxx x ^ 2 := by
  set E : ℝ := ∫ y in (0 : ℝ)..l, wxx y ^ 2
  set C : ℝ := 2 * γ ^ 2 * w 0 ^ 2 + 2 * l * E
  have hmono : ∫ x in (0 : ℝ)..l, wx x ^ 2 ≤ ∫ _x in (0 : ℝ)..l, C :=
    intervalIntegral.integral_mono_on hl ((hwx.pow 2).intervalIntegrable_of_Icc hl)
      intervalIntegrable_const fun x hx ↦ agmon_robin_pointwise hl hwx hwxx hd hrobin hx
  have hconst : ∫ _x in (0 : ℝ)..l, C = l * C := by simp
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _
  have hgw : 0 ≤ γ ^ 2 * w 0 ^ 2 := by positivity
  have h1 : 2 * l * (γ ^ 2 * w 0 ^ 2) ≤ 2 * lbar * (γ ^ 2 * w 0 ^ 2) := by nlinarith
  have h2 : 2 * l ^ 2 * E ≤ 4 * lbar ^ 2 * E :=
    mul_le_mul_of_nonneg_right (by nlinarith) hE
  rw [hconst] at hmono
  dsimp only [C] at hmono
  linarith

/-! ### Concrete benchmark witnesses on `[0, 1]` -/

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
  simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)

private lemma integral_one_sub_pow_unit (n : ℕ) :
    ∫ x in (0 : ℝ)..1, (1 - x) ^ n = 1 / ((n : ℝ) + 1) := by
  have hderiv (x : ℝ) (_ : x ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ (n + 1) * (1 / ((n : ℝ) + 1))))
        ((1 - x) ^ n) x := by
    have hp := (((hasDerivAt_one_sub x).pow (n + 1)).mul_const (1 / ((n : ℝ) + 1))).fun_neg
    convert hp using 1
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).pow n).continuousOn.intervalIntegrable)]
  norm_num

/-- **Linear benchmark witness on `[0, 1]`.** For `w x = 1 - x`, `wx x = -1`, `wxx x = 0`, and
`γ = -1`, all Dirichlet and Robin boundary hypotheses hold, `wx 1 ≠ 0`, the exact `L²` energies
are `∫ w² = 1 / 3` and `∫ wx² = 1`, and every Poincaré and Agmon inequality holds strictly or
tightly. -/
theorem poincare_agmon_linear_witness :
    let w : ℝ → ℝ := fun x ↦ 1 - x
    let wx : ℝ → ℝ := fun _ ↦ -1
    let wxx : ℝ → ℝ := fun _ ↦ 0
    ContinuousOn w (Icc 0 1) ∧
      ContinuousOn wx (Icc 0 1) ∧
      ContinuousOn wxx (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (wx x) (Icc 0 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt wx (wxx x) (Icc 0 1) x) ∧
      w 1 = 0 ∧
      wx 0 = (-1 : ℝ) * w 0 ∧
      wx 1 ≠ 0 ∧
      (∫ x in (0 : ℝ)..1, w x ^ 2) = 1 / 3 ∧
      (∫ x in (0 : ℝ)..1, wx x ^ 2) = 1 ∧
      (∫ x in (0 : ℝ)..1, w x ^ 2) ≤ (1 ^ 2 / 2) * ∫ x in (0 : ℝ)..1, wx x ^ 2 ∧
      (∫ x in (0 : ℝ)..1, w x ^ 2) ≤ 4 * (1 : ℝ) ^ 2 * ∫ x in (0 : ℝ)..1, wx x ^ 2 ∧
      (∫ x in (0 : ℝ)..1, wx x ^ 2) ≤
        2 * (1 : ℝ) * (-1 : ℝ) ^ 2 * w 0 ^ 2 +
          4 * (1 : ℝ) ^ 2 * ∫ x in (0 : ℝ)..1, wxx x ^ 2 ∧
      wx 1 ^ 2 ≤
        2 * (-1 : ℝ) ^ 2 * w 0 ^ 2 + 4 * (1 : ℝ) * ∫ x in (0 : ℝ)..1, wxx x ^ 2 := by
  intro w wx wxx
  have hw_cont : ContinuousOn w (Icc 0 1) := (continuous_const.sub continuous_id).continuousOn
  have hwx_cont : ContinuousOn wx (Icc 0 1) := continuousOn_const
  have hwxx_cont : ContinuousOn wxx (Icc 0 1) := continuousOn_const
  have hd_w : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (wx x) (Icc 0 1) x := fun x _ ↦
    (hasDerivAt_one_sub x).hasDerivWithinAt
  have hd_wx : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt wx (wxx x) (Icc 0 1) x := fun x _ ↦ by
    simpa [wx, wxx] using (hasDerivAt_const x (-1 : ℝ)).hasDerivWithinAt
  have hwl : w 1 = 0 := by simp [w]
  have hrobin : wx 0 = (-1 : ℝ) * w 0 := by norm_num [w, wx]
  have hint_w : (∫ x in (0 : ℝ)..1, w x ^ 2) = 1 / 3 := by
    rw [show (fun x : ℝ ↦ w x ^ 2) = fun x ↦ (1 - x) ^ 2 from rfl, integral_one_sub_pow_unit 2]
    norm_num
  have hint_wx : (∫ x in (0 : ℝ)..1, wx x ^ 2) = 1 := by simp [wx]
  refine ⟨hw_cont, hwx_cont, hwxx_cont, hd_w, hd_wx, hwl, hrobin, by norm_num [wx], hint_w,
    hint_wx, ?_, ?_, ?_, ?_⟩
  · exact poincare_dirichlet_right zero_le_one hw_cont hwx_cont hd_w hwl
  · exact poincare_dirichlet_right_bound zero_le_one le_rfl hw_cont hwx_cont hd_w hwl
  · exact poincare_robin_deriv zero_le_one le_rfl hwx_cont hwxx_cont hd_wx hrobin
  · exact agmon_robin_endpoint zero_le_one le_rfl hwx_cont hwxx_cont hd_wx hrobin

/-- **Quadratic benchmark witness on `[0, 1]`.** For `w x = (1 - x) ^ 2`, `wx x = -2 * (1 - x)`,
`wxx x = 2`, and `γ = -2`, every second-derivative and `L²` term is strictly positive
(`wxx = 2 ≠ 0`, `∫ w² = 1 / 5`, `∫ wx² = 4 / 3`, `∫ wxx² = 4`), confirming non-triviality of all
Poincaré and Agmon bounds. -/
theorem poincare_agmon_quadratic_witness :
    let w : ℝ → ℝ := fun x ↦ (1 - x) ^ 2
    let wx : ℝ → ℝ := fun x ↦ -2 * (1 - x)
    let wxx : ℝ → ℝ := fun _ ↦ 2
    ContinuousOn w (Icc 0 1) ∧
      ContinuousOn wx (Icc 0 1) ∧
      ContinuousOn wxx (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (wx x) (Icc 0 1) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt wx (wxx x) (Icc 0 1) x) ∧
      w 1 = 0 ∧
      wx 0 = (-2 : ℝ) * w 0 ∧
      (∀ x, wxx x ≠ 0) ∧
      (∫ x in (0 : ℝ)..1, w x ^ 2) = 1 / 5 ∧
      (∫ x in (0 : ℝ)..1, wx x ^ 2) = 4 / 3 ∧
      (∫ x in (0 : ℝ)..1, wxx x ^ 2) = 4 ∧
      (∫ x in (0 : ℝ)..1, w x ^ 2) ≤ (1 ^ 2 / 2) * ∫ x in (0 : ℝ)..1, wx x ^ 2 ∧
      (∫ x in (0 : ℝ)..1, w x ^ 2) ≤ 4 * (1 : ℝ) ^ 2 * ∫ x in (0 : ℝ)..1, wx x ^ 2 ∧
      (∫ x in (0 : ℝ)..1, wx x ^ 2) ≤
        2 * (1 : ℝ) * (-2 : ℝ) ^ 2 * w 0 ^ 2 +
          4 * (1 : ℝ) ^ 2 * ∫ x in (0 : ℝ)..1, wxx x ^ 2 ∧
      wx 1 ^ 2 ≤
        2 * (-2 : ℝ) ^ 2 * w 0 ^ 2 + 4 * (1 : ℝ) * ∫ x in (0 : ℝ)..1, wxx x ^ 2 := by
  intro w wx wxx
  have hw_cont : ContinuousOn w (Icc 0 1) :=
    ((continuous_const.sub continuous_id).pow 2).continuousOn
  have hwx_cont : ContinuousOn wx (Icc 0 1) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  have hwxx_cont : ContinuousOn wxx (Icc 0 1) := continuousOn_const
  have hd_w : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w (wx x) (Icc 0 1) x := fun x _ ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - x) ^ (2 - 1) * (-1)) x :=
      (hasDerivAt_one_sub x).pow 2
    convert hpow.hasDerivWithinAt using 1
    simp only [wx]
    ring
  have hd_wx : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt wx (wxx x) (Icc 0 1) x := fun x _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ (-2 : ℝ) * (1 - t)) ((-2 : ℝ) * (-1)) x :=
      (hasDerivAt_one_sub x).const_mul (-2 : ℝ)
    convert hmul.hasDerivWithinAt using 1
    simp only [wxx]
    norm_num
  have hwl : w 1 = 0 := by simp [w]
  have hrobin : wx 0 = (-2 : ℝ) * w 0 := by norm_num [w, wx]
  have hint_w : (∫ x in (0 : ℝ)..1, w x ^ 2) = 1 / 5 := by
    have h4 : (fun x : ℝ ↦ w x ^ 2) = fun x : ℝ ↦ (1 - x) ^ 4 := by
      funext x
      simp only [w]
      ring
    rw [h4, integral_one_sub_pow_unit 4]
    norm_num
  have hint_wx : (∫ x in (0 : ℝ)..1, wx x ^ 2) = 4 / 3 := by
    have h2 : (fun x : ℝ ↦ wx x ^ 2) = fun x : ℝ ↦ 4 * (1 - x) ^ 2 := by
      funext x
      simp only [wx]
      ring
    rw [h2, intervalIntegral.integral_const_mul, integral_one_sub_pow_unit 2]
    norm_num
  have hint_wxx : (∫ x in (0 : ℝ)..1, wxx x ^ 2) = 4 := by
    simp only [wxx, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    norm_num
  refine ⟨hw_cont, hwx_cont, hwxx_cont, hd_w, hd_wx, hwl, hrobin, fun _ ↦ by norm_num [wxx],
    hint_w, hint_wx, hint_wxx, ?_, ?_, ?_, ?_⟩
  · exact poincare_dirichlet_right zero_le_one hw_cont hwx_cont hd_w hwl
  · exact poincare_dirichlet_right_bound zero_le_one le_rfl hw_cont hwx_cont hd_w hwl
  · exact poincare_robin_deriv zero_le_one le_rfl hwx_cont hwxx_cont hd_wx hrobin
  · exact agmon_robin_endpoint zero_le_one le_rfl hwx_cont hwxx_cont hd_wx hrobin

end Papers.arxiv_2109_14095
