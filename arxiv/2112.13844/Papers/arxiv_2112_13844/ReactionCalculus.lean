module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoliang Li, "Stability analysis of
   heterogeneous oligopoly games of increasing players with quadratic costs", arXiv:2112.13844
   (v1), https://arxiv.org/abs/2112.13844. Original paper copyright (c) 2021 Xiaoliang Li,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13844.ModelDefs
public import PaperLib.Algebra.Polynomial.SchurCohnCriterion
public import PaperLib.Analysis.Convex.PConvex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reaction Calculus, Optimization, Continuity, and Local Stability Bridges

This module develops the differential calculus, strict optimality, continuity, indirect
Lyapunov bridges, and polynomial instability helpers supporting the oligopoly stability analysis
of Xiaoliang Li, *Stability analysis of heterogeneous oligopoly games of increasing players with
quadratic costs*, `arXiv:2112.13844v1`.

## Main declarations

- `hasStrictDerivAt_oligopolyProfit_left`, `deriv_oligopolyProfit_left`,
  `gradientAdj_eq_margin_profit`, `existsUnique_real_bestResponseSpec`,
  `isStrictMaxOn_oligopolyProfit_bestResponse`, `isStrictMaxOn_lmaExpectedProfit_lmaUpdate`:
  marginal profit derivatives, unique real first-order solution, and strict concavity/optimality.
- `continuousAt_bestResponse`, `continuous_bestResponse`, `hasStrictDerivAt_bestResponse_factored`,
  `hasStrictDerivAt_bestResponse`, `differentiableAt_bestResponse`, `deriv_bestResponse_eq`,
  `hasStrictDerivAt_bestResponse_symm_eq`, `deriv_bestResponse_symm_eq`, `hasFDerivAt_gradientAdj`,
  `hasFDerivAt_lmaUpdate`: continuity and implicit derivatives of `bestResponse`, `gradientAdj`,
  and `lmaUpdate`.
- `isDiscreteAttractingPt_iff_of_hasFDerivAt`,
  `isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurStable`,
  `isDiscreteLyapunovStable_of_hasFDerivAt_schurStable`,
  `not_isDiscreteLyapunovStable_of_hasFDerivAt_charpoly_root`,
  `not_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_charpoly_root`,
  `isSchurStable_diagonal_iff`: canonical discrete stability and instability Jacobian bridges.
- `exists_real_root_lt_neg_one_of_cubic`, `exists_complex_root_norm_gt_one_of_cubic`,
  `exists_real_root_lt_neg_one_of_quartic`, `exists_complex_root_norm_gt_one_of_quartic`,
  `schurCohn_criterion_proposition`: polynomial instability root witnesses and 1-to-1 Schur–Cohn
  criterion recall.

## Source correspondence

- `main.tex` lines 142–160, 201–222, 475–483: profit
  derivatives, unique real root of `\eqref{eq:gb-first-order}`, strict maximization, and implicit
  reaction derivatives.
- `main.tex` lines 307–347:
  `schurCohn_criterion_proposition`.

## Source notes

None.
-/

public section

noncomputable section

open Filter
open PaperLib.Convex (IsStrictMaxOn isStrictMaxOn_iff)
open scoped Topology Matrix Polynomial

namespace Papers.arxiv_2112_13844

/-! ### Profit Derivatives, Unique Real Solution, and Strict Maximization -/

/-- Partial strict derivative of `oligopolyProfit c · y` with respect to own output `q` when
`q + y ≠ 0`. -/
theorem hasStrictDerivAt_oligopolyProfit_left {c q y : ℝ} (hqy : q + y ≠ 0) :
    HasStrictDerivAt (fun x ↦ oligopolyProfit c x y) (y / (q + y) ^ 2 - 2 * c * q) q := by
  have h1 : HasStrictDerivAt (fun x : ℝ ↦ x) 1 q := hasStrictDerivAt_id q
  have h2 : HasStrictDerivAt (fun x : ℝ ↦ x + y) 1 q := h1.add_const y
  have hdiv : HasStrictDerivAt (fun x : ℝ ↦ x / (x + y))
      ((1 * (q + y) - q * 1) / (q + y) ^ 2) q := h1.div h2 hqy
  have hpow : HasStrictDerivAt (fun x : ℝ ↦ c * x ^ 2) (c * ((2 : ℕ) * q ^ (2 - 1))) q :=
    (hasStrictDerivAt_pow 2 q).const_mul c
  have hsub := hdiv.sub hpow
  convert hsub using 1
  · ext x; simp [oligopolyProfit_apply]
  · field_simp [hqy]
    ring

/-- Partial derivative `deriv (fun x ↦ oligopolyProfit c x y) q` when `q + y ≠ 0`. -/
theorem deriv_oligopolyProfit_left {c q y : ℝ} (hqy : q + y ≠ 0) :
    deriv (fun x ↦ oligopolyProfit c x y) q = (y - 2 * c * q * (q + y) ^ 2) / (q + y) ^ 2 := by
  rw [(hasStrictDerivAt_oligopolyProfit_left hqy).hasDerivAt.deriv]
  field_simp [hqy]

/-- Express the gradient-adjustment update `gradientAdj k c q y` in terms of the marginal profit
`deriv (fun x ↦ oligopolyProfit c x y) q`. -/
theorem gradientAdj_eq_margin_profit {k c q y : ℝ} (hqy : q + y ≠ 0) :
    gradientAdj k c q y = q + k * q * deriv (fun x ↦ oligopolyProfit c x y) q := by
  rw [gradientAdj_apply, (hasStrictDerivAt_oligopolyProfit_left hqy).hasDerivAt.deriv]

/-- For `c > 0` and `y > 0`, the cubic equation $y - 2 c x (x + y)^2 = 0$ admits a unique real
solution (not merely a unique positive solution). -/
theorem existsUnique_real_bestResponseSpec {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    ∃! x : ℝ, y - 2 * c * x * (x + y) ^ 2 = 0 := by
  obtain ⟨r, hr, hr_uniq⟩ := existsUnique_bestResponse hc hy
  refine ⟨r, hr.2, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by
    by_contra hle
    have hle' : x ≤ 0 := not_lt.mp hle
    have hnonpos : 2 * c * x * (x + y) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle')
        (sq_nonneg _)
    linarith
  exact hr_uniq x ⟨hx_pos, hx⟩

/-- For `c > 0` and `y > 0`, `bestResponse c y` is the strict global maximizer of
`fun q ↦ oligopolyProfit c q y` on `[0, ∞)`. -/
theorem isStrictMaxOn_oligopolyProfit_bestResponse {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    IsStrictMaxOn (fun q ↦ oligopolyProfit c q y) (Set.Ici 0) (bestResponse c y) := by
  rw [isStrictMaxOn_iff]
  set r : ℝ := bestResponse c y
  set f : ℝ → ℝ := fun q ↦ oligopolyProfit c q y
  have hr_pos : 0 < r := bestResponse_pos hc hy
  have hr_spec : y - 2 * c * r * (r + y) ^ 2 = 0 := bestResponse_spec hc hy
  have hpoly : 2 * c * r * (r + y) ^ 2 = y := by linarith
  have hmono_poly := bestResponsePoly_strictMonoOn hc hy.le
  have hcont_ici : ContinuousOn f (Set.Ici 0) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    exact continuousOn_id.div (continuousOn_id.add continuousOn_const) fun q hq ↦
      by linarith [show (0 : ℝ) ≤ q from hq]
  have hderiv_pos : ∀ q ∈ Set.Ioo 0 r, 0 < deriv f q := by
    intro q hq
    have hqy : q + y ≠ 0 := by linarith [hq.1]
    rw [deriv_oligopolyProfit_left hqy]
    have hlt : 2 * c * q * (q + y) ^ 2 < 2 * c * r * (r + y) ^ 2 :=
      hmono_poly (le_of_lt hq.1) (le_of_lt hr_pos) hq.2
    exact div_pos (by linarith) (sq_pos_of_ne_zero hqy)
  have hderiv_neg : ∀ q ∈ Set.Ioi r, deriv f q < 0 := by
    intro q hq
    have hq_nonneg : 0 ≤ q := le_of_lt (hr_pos.trans hq)
    have hqy : q + y ≠ 0 := by linarith
    rw [deriv_oligopolyProfit_left hqy]
    have hlt : 2 * c * r * (r + y) ^ 2 < 2 * c * q * (q + y) ^ 2 :=
      hmono_poly (le_of_lt hr_pos) hq_nonneg hq
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero hqy)
  have hinc : StrictMonoOn f (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r)
      (hcont_ici.mono Set.Icc_subset_Ici_self) ?_
    rwa [interior_Icc]
  have hdec : StrictAntiOn f (Set.Ici r) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici r)
      (hcont_ici.mono (Set.Ici_subset_Ici.mpr (le_of_lt hr_pos))) ?_
    rwa [interior_Ici]
  intro q hq hne
  rcases lt_trichotomy q r with hlt | rfl | hgt
  · exact hinc ⟨hq, le_of_lt hlt⟩ ⟨le_of_lt hr_pos, le_rfl⟩ hlt
  · exact absurd rfl hne
  · exact hdec le_rfl (le_of_lt hgt) hgt

/-- For `c > 0` and `q + y ≠ 0`, `lmaUpdate c q y` is the strict global maximizer of the LMA
expected profit `fun q' ↦ lmaExpectedProfit c q y q'` on `Set.univ`. -/
theorem isStrictMaxOn_lmaExpectedProfit_lmaUpdate {c q y : ℝ} (hc : 0 < c) (hqy : q + y ≠ 0) :
    IsStrictMaxOn (fun q' ↦ lmaExpectedProfit c q y q') Set.univ (lmaUpdate c q y) := by
  rw [isStrictMaxOn_iff]
  intro q' _ hne
  let u : ℝ := lmaUpdate c q y
  have hden1 : (q + y) ^ 2 ≠ 0 := pow_ne_zero 2 hqy
  have hden2 : 1 + c * (q + y) ^ 2 ≠ 0 := by positivity
  have hdiff : lmaExpectedProfit c q y u - lmaExpectedProfit c q y q' =
      (1 + c * (q + y) ^ 2) / (q + y) ^ 2 * (q' - u) ^ 2 := by
    dsimp only [u]
    simp only [lmaExpectedProfit_apply, lmaExpectedPrice_apply, quadraticCost_apply,
      lmaUpdate_apply]
    field_simp [hqy, hden1, hden2]
    ring
  have hsq : 0 < (q' - u) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have ha : 0 < (1 + c * (q + y) ^ 2) / (q + y) ^ 2 :=
    div_pos (by positivity) (sq_pos_of_ne_zero hqy)
  have hpos : 0 < lmaExpectedProfit c q y u - lmaExpectedProfit c q y q' := by
    rw [hdiff]
    exact mul_pos ha hsq
  linarith

/-! ### Continuity and Implicit Derivative of `bestResponse` -/

private def unitRatioBestResponse (z : ℝ) : ℝ :=
  bestResponse 1 (1 / Real.sqrt (2 * z)) / (1 / Real.sqrt (2 * z))

private lemma unitRatioBestResponse_spec {z : ℝ} (hz : 0 < z) :
    0 < unitRatioBestResponse z ∧
      unitRatioBestResponse z * (unitRatioBestResponse z + 1) ^ 2 = z := by
  have hy : 0 < 1 / Real.sqrt (2 * z) := by positivity
  set y : ℝ := 1 / Real.sqrt (2 * z)
  set x : ℝ := bestResponse 1 y
  have hx : 0 < x := bestResponse_pos zero_lt_one hy
  have heq : y - 2 * 1 * x * (x + y) ^ 2 = 0 := bestResponse_spec zero_lt_one hy
  have hy2 : 2 * z * y ^ 2 = 1 := by
    dsimp [y]
    rw [one_div_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hz]
  have hxy : 2 * x * (x + y) ^ 2 = y := by linarith
  have h3 : (x / y) * (x / y + 1) ^ 2 * (2 * y ^ 2) = 1 := by
    calc
      (x / y) * (x / y + 1) ^ 2 * (2 * y ^ 2)
          = (2 * x * (x + y) ^ 2) / y := by field_simp [ne_of_gt hy]
      _ = y / y := by rw [hxy]
      _ = 1 := div_self (ne_of_gt hy)
  change 0 < x / y ∧ (x / y) * (x / y + 1) ^ 2 = z
  refine ⟨div_pos hx hy, ?_⟩
  calc
    (x / y) * (x / y + 1) ^ 2
        = (x / y) * (x / y + 1) ^ 2 * (2 * z * y ^ 2) := by rw [hy2, mul_one]
    _ = ((x / y) * (x / y + 1) ^ 2 * (2 * y ^ 2)) * z := by ring
    _ = 1 * z := by rw [h3]
    _ = z := one_mul z

private lemma unitRatioBestResponse_poly_eq {t : ℝ} (ht : 0 < t) :
    unitRatioBestResponse (t * (t + 1) ^ 2) = t := by
  have hz : 0 < t * (t + 1) ^ 2 := by positivity
  obtain ⟨hu, hu_eq⟩ := unitRatioBestResponse_spec hz
  have hmono := bestResponsePoly_strictMonoOn (c := 1 / 2) (y := 1) (by norm_num) zero_le_one
  refine hmono.injOn (le_of_lt hu) (le_of_lt ht) ?_
  linarith

private lemma hasStrictDerivAt_unitRatioBestResponse {z : ℝ} (hz : 0 < z) :
    HasStrictDerivAt unitRatioBestResponse
      (((unitRatioBestResponse z + 1) * (3 * unitRatioBestResponse z + 1))⁻¹) z := by
  set t : ℝ := unitRatioBestResponse z
  obtain ⟨ht, htz⟩ := unitRatioBestResponse_spec hz
  have hf : HasStrictDerivAt (fun s : ℝ ↦ s * (s + 1) ^ 2) ((t + 1) * (3 * t + 1)) t := by
    have h1 : HasStrictDerivAt (fun s : ℝ ↦ s) 1 t := hasStrictDerivAt_id t
    have h2 : HasStrictDerivAt (fun s : ℝ ↦ (s + 1) ^ 2) ((2 : ℕ) * (t + 1) ^ (2 - 1) * 1) t :=
      (h1.add_const 1).pow 2
    convert h1.mul h2 using 1
    ring
  have hne : (t + 1) * (3 * t + 1) ≠ 0 := by positivity
  have hinv : ∀ᶠ s in 𝓝 t, unitRatioBestResponse (s * (s + 1) ^ 2) = s := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact unitRatioBestResponse_poly_eq hs
  have hderiv := hf.to_local_left_inverse hne hinv
  rwa [htz] at hderiv

private lemma bestResponse_eq_mul_unitRatio {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    bestResponse c y = y * unitRatioBestResponse (1 / (2 * c * y ^ 2)) := by
  have hz : 0 < 1 / (2 * c * y ^ 2) := by positivity
  obtain ⟨ht, htz⟩ := unitRatioBestResponse_spec hz
  refine bestResponse_eq_of_spec hc hy (mul_pos hy ht) ?_
  set t : ℝ := unitRatioBestResponse (1 / (2 * c * y ^ 2))
  have h1 : 2 * c * y ^ 2 * (t * (t + 1) ^ 2) = 1 := by
    rw [htz]
    field_simp [ne_of_gt hc, ne_of_gt hy]
  calc
    y - 2 * c * (y * t) * (y * t + y) ^ 2
        = y * (1 - 2 * c * y ^ 2 * (t * (t + 1) ^ 2)) := by ring
    _ = 0 := by rw [h1]; ring

/-- Factored form of the strict derivative of `bestResponse c` at `y > 0`:
$R'(y) = \frac{R(y) - y}{2 c (3 R(y) + y)(R(y) + y)^2}$. -/
theorem hasStrictDerivAt_bestResponse_factored {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasStrictDerivAt (bestResponse c)
      ((bestResponse c y - y) /
        (2 * c * (3 * bestResponse c y + y) * (bestResponse c y + y) ^ 2)) y := by
  have hz : 0 < 1 / (2 * c * y ^ 2) := by positivity
  have hden_ne : 2 * c * y ^ 2 ≠ 0 := by positivity
  have hy_ne : y ≠ 0 := ne_of_gt hy
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hz_deriv : HasStrictDerivAt (fun u : ℝ ↦ 1 / (2 * c * u ^ 2)) (-1 / (c * y ^ 3)) y := by
    have h1 : HasStrictDerivAt (fun u : ℝ ↦ 2 * c * u ^ 2) (2 * c * ((2 : ℕ) * y ^ (2 - 1))) y :=
      (hasStrictDerivAt_pow 2 y).const_mul (2 * c)
    convert (hasStrictDerivAt_const y (1 : ℝ)).div h1 hden_ne using 1
    field_simp [hc_ne, hy_ne]
    simp only [Nat.add_one_sub_one, pow_one]
    ring
  have hcomp := (hasStrictDerivAt_unitRatioBestResponse hz).comp y hz_deriv
  have hprod := (hasStrictDerivAt_id y).mul hcomp
  have heq_fn : (fun u : ℝ ↦ u * unitRatioBestResponse (1 / (2 * c * u ^ 2))) =ᶠ[𝓝 y]
      bestResponse c := by
    filter_upwards [eventually_gt_nhds hy] with u hu
    exact (bestResponse_eq_mul_unitRatio hc hu).symm
  have hderiv := hprod.congr_of_eventuallyEq heq_fn
  set t : ℝ := unitRatioBestResponse (1 / (2 * c * y ^ 2))
  have hx : bestResponse c y = y * t := bestResponse_eq_mul_unitRatio hc hy
  obtain ⟨ht, htz⟩ := unitRatioBestResponse_spec hz
  have h1 : 2 * c * y ^ 2 * (t * (t + 1) ^ 2) = 1 := by
    rw [htz]; field_simp [hc_ne, hy_ne]
  have hd1 : t + 1 ≠ 0 := by positivity
  have hd2 : 3 * t + 1 ≠ 0 := by positivity
  have hd3 : 2 * c * (3 * (y * t) + y) * (y * t + y) ^ 2 ≠ 0 := by positivity
  have hstep1 : -1 / (c * y ^ 3) = -(2 * t * (t + 1) ^ 2) / y := by
    rw [div_eq_div_iff (by positivity) hy_ne]
    linear_combination y * h1
  have hstep2 :
      1 * t + y * (((t + 1) * (3 * t + 1))⁻¹ * (-1 / (c * y ^ 3))) =
        t * (t - 1) / (3 * t + 1) := by
    rw [hstep1, ← one_div, one_div_mul_eq_div, div_div, ← mul_div_assoc,
      mul_div_mul_left _ _ hy_ne, add_div' _ _ _ (mul_ne_zero hd1 hd2),
      div_eq_div_iff (mul_ne_zero hd1 hd2) hd2]
    ring
  have hstep3 :
      (y * t - y) / (2 * c * (3 * (y * t) + y) * (y * t + y) ^ 2) =
        t * (t - 1) / (3 * t + 1) := by
    rw [div_eq_div_iff hd3 hd2]
    linear_combination -(y * (t - 1) * (3 * t + 1)) * h1
  convert hderiv using 1
  rw [hx, hstep3]
  simpa [Function.comp_def, t] using hstep2.symm

/-- Strict differentiability and implicit derivative of `bestResponse c` at `y > 0`
(`\eqref{eq:gb-first-order}` differentiated implicitly):
$$R'(y) = -\frac{4 c y R(y) + 4 c R(y)^2 - 1}{2 c (y^2 + 4 y R(y) + 3 R(y)^2)}.$$ -/
theorem hasStrictDerivAt_bestResponse {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    HasStrictDerivAt (bestResponse c)
      (-(4 * c * y * bestResponse c y + 4 * c * (bestResponse c y) ^ 2 - 1) /
        (2 * c * (y ^ 2 + 4 * y * bestResponse c y + 3 * (bestResponse c y) ^ 2))) y := by
  have hx_pos : 0 < bestResponse c y := bestResponse_pos hc hy
  have hspec : y - 2 * c * bestResponse c y * (bestResponse c y + y) ^ 2 = 0 :=
    bestResponse_spec hc hy
  convert hasStrictDerivAt_bestResponse_factored hc hy using 1
  set x : ℝ := bestResponse c y
  have hd1 : 2 * c * (y ^ 2 + 4 * y * x + 3 * x ^ 2) ≠ 0 := by positivity
  have hd2 : 2 * c * (3 * x + y) * (x + y) ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hd1 hd2]
  linear_combination 4 * c * (3 * x + y) * (x + y) * hspec

/-- Differentiability of `bestResponse c` at `y > 0`. -/
theorem differentiableAt_bestResponse {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    DifferentiableAt ℝ (bestResponse c) y :=
  (hasStrictDerivAt_bestResponse hc hy).hasDerivAt.differentiableAt

/-- `deriv (bestResponse c) y` at `y > 0`. -/
theorem deriv_bestResponse_eq {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    deriv (bestResponse c) y =
      -(4 * c * y * bestResponse c y + 4 * c * (bestResponse c y) ^ 2 - 1) /
        (2 * c * (y ^ 2 + 4 * y * bestResponse c y + 3 * (bestResponse c y) ^ 2)) :=
  (hasStrictDerivAt_bestResponse hc hy).hasDerivAt.deriv

/-- Strict derivative of `bestResponse c` at a symmetric $n$-firm equilibrium ($n \ge 2$) where
$2 c n^2 q^2 = n - 1$, simplifying to $-\frac{n - 2}{(n - 1)(n + 2)}$. -/
theorem hasStrictDerivAt_bestResponse_symm_eq {c q : ℝ} {n : ℕ} (hc : 0 < c) (hq : 0 < q)
    (hn : 2 ≤ n) (h : 2 * c * (n : ℝ) ^ 2 * q ^ 2 = (n : ℝ) - 1) :
    HasStrictDerivAt (bestResponse c)
      (-((n : ℝ) - 2) / (((n : ℝ) - 1) * ((n : ℝ) + 2))) (((n : ℝ) - 1) * q) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy : 0 < ((n : ℝ) - 1) * q := by nlinarith
  have hrx : bestResponse c (((n : ℝ) - 1) * q) = q := bestResponse_symm_eq hc hq hn h
  have hd := hasStrictDerivAt_bestResponse_factored hc hy
  rw [hrx] at hd
  convert hd using 1
  have hsum : q + ((n : ℝ) - 1) * q = (n : ℝ) * q := by ring
  have h3sum : 3 * q + ((n : ℝ) - 1) * q = ((n : ℝ) + 2) * q := by ring
  rw [hsum, h3sum]
  have hd1 : ((n : ℝ) - 1) * ((n : ℝ) + 2) ≠ 0 := by nlinarith
  have hd2 : 2 * c * (((n : ℝ) + 2) * q) * ((n : ℝ) * q) ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hd1 hd2]
  linear_combination -(((n : ℝ) - 2) * ((n : ℝ) + 2) * q) * h

/-- `deriv (bestResponse c)` at a symmetric $n$-firm equilibrium ($n \ge 2$). -/
theorem deriv_bestResponse_symm_eq {c q : ℝ} {n : ℕ} (hc : 0 < c) (hq : 0 < q) (hn : 2 ≤ n)
    (h : 2 * c * (n : ℝ) ^ 2 * q ^ 2 = (n : ℝ) - 1) :
    deriv (bestResponse c) (((n : ℝ) - 1) * q) =
      -((n : ℝ) - 2) / (((n : ℝ) - 1) * ((n : ℝ) + 2)) :=
  (hasStrictDerivAt_bestResponse_symm_eq hc hq hn h).hasDerivAt.deriv

/-- Continuity of `bestResponse c` at every real `y` when `c > 0`. -/
theorem continuousAt_bestResponse {c : ℝ} (hc : 0 < c) :
    ∀ y : ℝ, ContinuousAt (bestResponse c) y := by
  intro y
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hzero : bestResponse c =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hy_neg] with u hu
      exact bestResponse_of_nonpos (le_of_lt hu)
    exact (continuousAt_const.congr hzero.symm)
  · rw [ContinuousAt, bestResponse_zero_left, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c * ε ^ 3))
      fun u hu ↦ ?_
    change dist u 0 < 2 * c * ε ^ 3 at hu
    rw [dist_zero_right, Real.norm_eq_abs] at hu
    by_cases hu_pos : 0 < u
    · have hu_lt : u < 2 * c * ε ^ 3 := (abs_lt.mp hu).2
      have hr_pos : 0 < bestResponse c u := bestResponse_pos hc hu_pos
      have hr_spec : 2 * c * bestResponse c u * (bestResponse c u + u) ^ 2 = u := by
        linarith [bestResponse_spec hc hu_pos]
      have hr_lt : bestResponse c u < ε := by
        by_contra hle
        have hε_le : ε ≤ bestResponse c u := not_lt.mp hle
        have hsq : ε ^ 2 < (ε + u) ^ 2 := by nlinarith
        have h1 : 2 * c * ε ^ 3 < 2 * c * ε * (ε + u) ^ 2 := by nlinarith
        have h2 : 2 * c * ε * (ε + u) ^ 2 ≤ 2 * c * bestResponse c u * (bestResponse c u + u) ^ 2 :=
          (bestResponsePoly_strictMonoOn hc hu_pos.le).monotoneOn (le_of_lt hε) (le_of_lt hr_pos)
            hε_le
        linarith
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact hr_lt
    · have hbr0 : bestResponse c u = 0 := bestResponse_of_nonpos (not_lt.mp hu_pos)
      simpa [hbr0] using hε
  · exact (hasStrictDerivAt_bestResponse hc hy_pos).hasDerivAt.continuousAt

/-- Global continuity of `bestResponse c` on `ℝ` when `c > 0`. -/
theorem continuous_bestResponse {c : ℝ} (hc : 0 < c) : Continuous (bestResponse c) :=
  continuous_iff_continuousAt.mpr (continuousAt_bestResponse hc)

/-! ### Gradient-Adjustment and LMA Update Fréchet Derivatives -/

/-- Total Fréchet derivative of `fun x ↦ gradientAdj k c (f x) (g x)` whenever `f x + g x ≠ 0`. -/
theorem hasFDerivAt_gradientAdj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k c : ℝ} {f g : E → ℝ} {df dg : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) (hfg : f x + g x ≠ 0) :
    HasFDerivAt (fun z ↦ gradientAdj k c (f z) (g z))
      ((1 + k * g x * ((g x - f x) / (f x + g x) ^ 3) - 4 * c * k * f x) • df +
        (k * f x * ((f x - g x) / (f x + g x) ^ 3)) • dg) x := by
  have hsum : HasFDerivAt (fun z ↦ f z + g z) (df + dg) x := hf.add hg
  have hsum_sq_ne : (f x + g x) ^ 2 ≠ 0 := pow_ne_zero 2 hfg
  have hsum_sq : HasFDerivAt (fun z ↦ (f z + g z) ^ 2)
      (((2 : ℕ) • (f x + g x) ^ (2 - 1) : ℝ) • (df + dg)) x :=
    hsum.pow 2
  have hinv : HasFDerivAt (fun z ↦ ((f z + g z) ^ 2)⁻¹)
      (-(((f x + g x) ^ 2) ^ 2)⁻¹ • (((2 : ℕ) • (f x + g x) ^ (2 - 1) : ℝ) • (df + dg))) x :=
    (hasDerivAt_inv hsum_sq_ne).comp_hasFDerivAt x hsum_sq
  have hdiv : HasFDerivAt (fun z ↦ g z / (f z + g z) ^ 2)
      (g x • (-(((f x + g x) ^ 2) ^ 2)⁻¹ • (((2 : ℕ) • (f x + g x) ^ (2 - 1) : ℝ) • (df + dg))) +
        ((f x + g x) ^ 2)⁻¹ • dg) x := by
    have hmul := hg.mul hinv
    convert hmul using 1
    ext z
    simp [div_eq_mul_inv]
  have hbr : HasFDerivAt (fun z ↦ g z / (f z + g z) ^ 2 - 2 * c * f z)
      ((g x • (-(((f x + g x) ^ 2) ^ 2)⁻¹ • (((2 : ℕ) • (f x + g x) ^ (2 - 1) : ℝ) • (df + dg))) +
        ((f x + g x) ^ 2)⁻¹ • dg) - (2 * c) • df) x :=
    hdiv.sub (hf.const_mul (2 * c))
  have htot := hf.add ((hf.const_mul k).mul hbr)
  convert htot using 1
  · ext z
    simp [gradientAdj_apply, div_eq_mul_inv]
  · ext v
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]
    have hpow4 : ((f x + g x) ^ 2) ^ 2 ≠ 0 := by positivity
    have hpow3 : (f x + g x) ^ 3 ≠ 0 := pow_ne_zero 3 hfg
    field_simp [hsum_sq_ne, hpow4, hpow3]
    ring

/-- Total Fréchet derivative of `fun x ↦ lmaUpdate c (f x) (g x)` whenever
`1 + c * (f x + g x) ^ 2 ≠ 0`. -/
theorem hasFDerivAt_lmaUpdate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} {f g : E → ℝ} {df dg : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) (hden : 1 + c * (f x + g x) ^ 2 ≠ 0) :
    HasFDerivAt (fun z ↦ lmaUpdate c (f z) (g z))
      (((1 + c * (f x + g x) ^ 2 - c * (2 * f x + g x) * (f x + g x)) /
          (1 + c * (f x + g x) ^ 2) ^ 2) • df +
        ((1 + c * (f x + g x) ^ 2 - 2 * c * (2 * f x + g x) * (f x + g x)) /
          (2 * (1 + c * (f x + g x) ^ 2) ^ 2)) • dg) x := by
  have hnum : HasFDerivAt (fun z ↦ 2 * f z + g z) ((2 : ℝ) • df + dg) x :=
    (hf.const_mul 2).add hg
  have hsum : HasFDerivAt (fun z ↦ f z + g z) (df + dg) x := hf.add hg
  have hsum_sq : HasFDerivAt (fun z ↦ (f z + g z) ^ 2)
      (((2 : ℕ) • (f x + g x) ^ (2 - 1) : ℝ) • (df + dg)) x :=
    hsum.pow 2
  have hden_fderiv : HasFDerivAt (fun z ↦ 2 * (1 + c * (f z + g z) ^ 2))
      ((2 : ℝ) • (c • (((2 : ℕ) • (f x + g x) ^ (2 - 1) : ℝ) • (df + dg)))) x :=
    ((hsum_sq.const_mul c).const_add 1).const_mul 2
  have hden2_ne : 2 * (1 + c * (f x + g x) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hden
  have hinv := (hasDerivAt_inv hden2_ne).comp_hasFDerivAt x hden_fderiv
  have htot := hnum.mul hinv
  convert htot using 1
  · ext z
    simp [lmaUpdate_apply, div_eq_mul_inv]
  · ext v
    simp only [add_apply, smul_apply, Function.comp_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hden_sq : (1 + c * (f x + g x) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have hden2_sq : (2 * (1 + c * (f x + g x) ^ 2)) ^ 2 ≠ 0 := pow_ne_zero 2 hden2_ne
    field_simp [hden, hden2_ne, hden_sq, hden2_sq]
    ring

/-! ### Canonical Discrete Indirect Lyapunov and Spectral Stability Bridges -/

private lemma toContinuousLinearMap_toLin'_eq_mulVecLin {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toLin' J).toContinuousLinearMap = LinearMap.toContinuousLinearMap J.mulVecLin := by
  ext v i
  simp [Matrix.toLin'_apply]

/-- Equivalence between `Dynamics.IsDiscreteAttractingPt T E` and Schur stability of the Jacobian
matrix `J` when `T E = E` and `HasFDerivAt T (Matrix.toLin' J).toContinuousLinearMap E`. -/
theorem isDiscreteAttractingPt_iff_of_hasFDerivAt {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {E : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hfix : T E = E) (hT : HasFDerivAt T (Matrix.toLin' J).toContinuousLinearMap E) :
    Dynamics.IsDiscreteAttractingPt T E ↔ J.IsSchurStable := by
  rw [Dynamics.isDiscreteAttractingPt_iff, hT.fderiv, toContinuousLinearMap_toLin'_eq_mulVecLin,
    ← ContinuousLinearMap.isSchurStable_iff_isDiscreteAttracting,
    Matrix.isSchurStable_toContinuousLinearMap_mulVecLin_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hfix, hT.differentiableAt, h⟩⟩

/-- Stable discrete indirect Lyapunov theorem for a Jacobian matrix `J`: if `T E = E`,
`HasFDerivAt T (Matrix.toLin' J).toContinuousLinearMap E`, and `J.IsSchurStable`, then `E` is
discrete-time locally asymptotically stable for `T`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurStable {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {E : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hfix : T E = E) (hT : HasFDerivAt T (Matrix.toLin' J).toContinuousLinearMap E)
    (hJ : J.IsSchurStable) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable T E := by
  rw [toContinuousLinearMap_toLin'_eq_mulVecLin] at hT
  exact Dynamics.isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isSchurStable
    hfix hT hJ

/-- Stable discrete indirect Lyapunov theorem concluding `Dynamics.IsDiscreteLyapunovStable`
from `J.IsSchurStable`. -/
theorem isDiscreteLyapunovStable_of_hasFDerivAt_schurStable {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {E : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hfix : T E = E) (hT : HasFDerivAt T (Matrix.toLin' J).toContinuousLinearMap E)
    (hJ : J.IsSchurStable) :
    Dynamics.IsDiscreteLyapunovStable T E :=
  (isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_schurStable hfix hT
    hJ).isDiscreteLyapunovStable

/-- Unstable discrete indirect Lyapunov theorem: if `T E = E`,
`HasFDerivAt T (Matrix.toLin' J).toContinuousLinearMap E`, and `J.charpoly` has a complex root
`z` with `1 < ‖z‖`, then `E` is not discrete-time Lyapunov stable for `T`. -/
theorem not_isDiscreteLyapunovStable_of_hasFDerivAt_charpoly_root {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {E : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hfix : T E = E) (hT : HasFDerivAt T (Matrix.toLin' J).toContinuousLinearMap E)
    (heig : ∃ z : ℂ, Polynomial.aeval z J.charpoly = 0 ∧ 1 < ‖z‖) :
    ¬ Dynamics.IsDiscreteLyapunovStable T E := by
  refine Dynamics.not_isDiscreteLyapunovStable_of_charpoly_exists_norm_gt_one hfix hT ?_
  rcases heig with ⟨z, hz, hgt⟩
  refine ⟨z, ?_, hgt⟩
  change Polynomial.aeval z (Matrix.toLin' J).charpoly = 0
  rwa [Matrix.charpoly_toLin']

/-- Unstable discrete indirect Lyapunov corollary concluding
`¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable T E`. -/
theorem not_isDiscreteLocallyAsymptoticallyStable_of_hasFDerivAt_charpoly_root {n : ℕ}
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {E : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hfix : T E = E) (hT : HasFDerivAt T (Matrix.toLin' J).toContinuousLinearMap E)
    (heig : ∃ z : ℂ, Polynomial.aeval z J.charpoly = 0 ∧ 1 < ‖z‖) :
    ¬ Dynamics.IsDiscreteLocallyAsymptoticallyStable T E := fun h ↦
  not_isDiscreteLyapunovStable_of_hasFDerivAt_charpoly_root hfix hT heig
    h.isDiscreteLyapunovStable

/-- A diagonal real matrix `Matrix.diagonal d` is Schur-stable if and only if every diagonal
entry satisfies `|d i| < 1`. -/
theorem isSchurStable_diagonal_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal d).IsSchurStable ↔ ∀ i, |d i| < 1 := by
  rw [Matrix.isSchurStable_iff]
  simp_rw [Matrix.diagonal_pow]
  constructor
  · intro h i
    have heval : Continuous (fun M : Matrix ι ι ℝ ↦ M i i) :=
      (continuous_apply i).comp (continuous_apply i)
    have hi : Tendsto (fun k : ℕ ↦ (Matrix.diagonal (d ^ k)) i i) atTop (𝓝 0) :=
      (heval.tendsto 0).comp h
    simp only [Matrix.diagonal_apply_eq, Pi.pow_apply] at hi
    simpa [Real.norm_eq_abs] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hi
  · intro h
    have hpi : Tendsto (fun k : ℕ ↦ d ^ k) atTop (𝓝 (0 : ι → ℝ)) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pow_atTop_nhds_zero_iff.mpr (h i)
    have hdiag : Continuous (Matrix.diagonal : (ι → ℝ) → Matrix ι ι ℝ) := by
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa using continuous_apply i
      · simp [Matrix.diagonal_apply_ne _ hij, continuous_const]
    simpa [Function.comp_def, Matrix.diagonal_zero] using (hdiag.tendsto 0).comp hpi

/-! ### Cubic and Quartic Instability Root Helpers and Schur–Cohn Recall -/

/-- If a monic cubic $x^3 + a_2 x^2 + a_1 x + a_0$ satisfies $1 - a_2 + a_1 - a_0 < 0$, then it
has a real root $r < -1$. -/
theorem exists_real_root_lt_neg_one_of_cubic (a₂ a₁ a₀ : ℝ) (h : 1 - a₂ + a₁ - a₀ < 0) :
    ∃ r : ℝ, r < -1 ∧
      (Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
        Polynomial.C a₀).IsRoot r := by
  set p : ℝ[X] :=
    Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C a₀
  set M : ℝ := |a₂| + |a₁| + |a₀| + 2
  have hM2 : 2 ≤ M := by
    have : 0 ≤ |a₂| + |a₁| + |a₀| := by positivity
    linarith
  have hp_neg_one : 0 < p.eval (-1) := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    linarith
  have hp_negM : p.eval (-M) < 0 := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    have ha2 : a₂ * (-M) ^ 2 ≤ |a₂| * M ^ 2 := by
      rw [neg_sq]
      exact mul_le_mul_of_nonneg_right (le_abs_self a₂) (sq_nonneg M)
    have ha1 : a₁ * (-M) ≤ |a₁| * M ^ 2 := by
      have hM_le : M ≤ M ^ 2 := by nlinarith
      calc
        a₁ * (-M) ≤ |a₁ * (-M)| := le_abs_self _
        _ = |a₁| * M := by rw [abs_mul, abs_neg, abs_of_pos (show 0 < M by linarith)]
        _ ≤ |a₁| * M ^ 2 := mul_le_mul_of_nonneg_left hM_le (abs_nonneg a₁)
    have ha0 : a₀ ≤ |a₀| * M ^ 2 := by
      have h1_le : 1 ≤ M ^ 2 := by nlinarith
      calc
        a₀ ≤ |a₀| := le_abs_self a₀
        _ = |a₀| * 1 := (mul_one _).symm
        _ ≤ |a₀| * M ^ 2 := mul_le_mul_of_nonneg_left h1_le (abs_nonneg a₀)
    have hsum : a₂ * (-M) ^ 2 + a₁ * (-M) + a₀ ≤ (|a₂| + |a₁| + |a₀|) * M ^ 2 := by linarith
    have hdom : (|a₂| + |a₁| + |a₀|) * M ^ 2 < M ^ 3 := by
      have hlt : |a₂| + |a₁| + |a₀| < M := by linarith
      have hM2_pos : 0 < M ^ 2 := by positivity
      calc
        (|a₂| + |a₁| + |a₀|) * M ^ 2 < M * M ^ 2 := mul_lt_mul_of_pos_right hlt hM2_pos
        _ = M ^ 3 := by ring
    linarith [show (-M) ^ 3 = -M ^ 3 by ring]
  have hle : -M ≤ -1 := by linarith
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hle p.continuous.continuousOn
    ⟨hp_negM.le, hp_neg_one.le⟩
  have hr_ne : r ≠ -1 := by
    intro heq
    rw [heq] at hr_eq
    linarith
  exact ⟨r, lt_of_le_of_ne hr_mem.2 hr_ne, hr_eq⟩

/-- Complex eigenvalue corollary of `exists_real_root_lt_neg_one_of_cubic`. -/
theorem exists_complex_root_norm_gt_one_of_cubic (a₂ a₁ a₀ : ℝ) (h : 1 - a₂ + a₁ - a₀ < 0) :
    ∃ z : ℂ,
      Polynomial.aeval z (Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) = 0 ∧ 1 < ‖z‖ := by
  obtain ⟨r, hr_lt, hr_root⟩ := exists_real_root_lt_neg_one_of_cubic a₂ a₁ a₀ h
  refine ⟨(r : ℂ), ?_, ?_⟩
  · have h_eval : (Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀).eval r = 0 := hr_root.eq_zero
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap]
    norm_cast
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] using h_eval
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith

/-- If a monic quartic $x^4 + a_3 x^3 + a_2 x^2 + a_1 x + a_0$ satisfies
$1 - a_3 + a_2 - a_1 + a_0 < 0$, then it has a real root $r < -1$. -/
theorem exists_real_root_lt_neg_one_of_quartic (a₃ a₂ a₁ a₀ : ℝ)
    (h : 1 - a₃ + a₂ - a₁ + a₀ < 0) :
    ∃ r : ℝ, r < -1 ∧
      (Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀).IsRoot r := by
  set p : ℝ[X] :=
    Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
  set M : ℝ := |a₃| + |a₂| + |a₁| + |a₀| + 2
  have hM2 : 2 ≤ M := by
    have : 0 ≤ |a₃| + |a₂| + |a₁| + |a₀| := by positivity
    linarith
  have hp_neg_one : p.eval (-1) < 0 := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    linarith
  have hp_negM : 0 < p.eval (-M) := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      Polynomial.eval_C]
    have hM_pos : 0 < M := by linarith
    have ha3 : -(a₃ * (-M) ^ 3) ≤ |a₃| * M ^ 3 := by
      calc
        -(a₃ * (-M) ^ 3) ≤ |-(a₃ * (-M) ^ 3)| := le_abs_self _
        _ = |a₃| * M ^ 3 := by rw [abs_neg, abs_mul, abs_pow, abs_neg, abs_of_pos hM_pos]
    have ha2 : -(a₂ * (-M) ^ 2) ≤ |a₂| * M ^ 3 := by
      have hM2_le : M ^ 2 ≤ M ^ 3 := by nlinarith
      calc
        -(a₂ * (-M) ^ 2) ≤ |-(a₂ * (-M) ^ 2)| := le_abs_self _
        _ = |a₂| * M ^ 2 := by rw [abs_neg, abs_mul, abs_pow, abs_neg, abs_of_pos hM_pos]
        _ ≤ |a₂| * M ^ 3 := mul_le_mul_of_nonneg_left hM2_le (abs_nonneg a₂)
    have ha1 : -(a₁ * (-M)) ≤ |a₁| * M ^ 3 := by
      have hM_le : M ≤ M ^ 3 := by nlinarith
      calc
        -(a₁ * (-M)) ≤ |-(a₁ * (-M))| := le_abs_self _
        _ = |a₁| * M := by rw [abs_neg, abs_mul, abs_neg, abs_of_pos hM_pos]
        _ ≤ |a₁| * M ^ 3 := mul_le_mul_of_nonneg_left hM_le (abs_nonneg a₁)
    have ha0 : -a₀ ≤ |a₀| * M ^ 3 := by
      have h1_le : 1 ≤ M ^ 3 := by nlinarith
      calc
        -a₀ ≤ |-a₀| := le_abs_self _
        _ = |a₀| * 1 := by rw [abs_neg, mul_one]
        _ ≤ |a₀| * M ^ 3 := mul_le_mul_of_nonneg_left h1_le (abs_nonneg a₀)
    have hsum : -(a₃ * (-M) ^ 3 + a₂ * (-M) ^ 2 + a₁ * (-M) + a₀) ≤
        (|a₃| + |a₂| + |a₁| + |a₀|) * M ^ 3 := by linarith
    have hdom : (|a₃| + |a₂| + |a₁| + |a₀|) * M ^ 3 < M ^ 4 := by
      have hlt : |a₃| + |a₂| + |a₁| + |a₀| < M := by linarith
      have hM3_pos : 0 < M ^ 3 := by positivity
      calc
        (|a₃| + |a₂| + |a₁| + |a₀|) * M ^ 3 < M * M ^ 3 := mul_lt_mul_of_pos_right hlt hM3_pos
        _ = M ^ 4 := by ring
    linarith [show (-M) ^ 4 = M ^ 4 by ring]
  have hle : -M ≤ -1 := by linarith
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hle p.continuous.continuousOn
    ⟨hp_neg_one.le, hp_negM.le⟩
  have hr_ne : r ≠ -1 := by
    intro heq
    rw [heq] at hr_eq
    linarith
  exact ⟨r, lt_of_le_of_ne hr_mem.2 hr_ne, hr_eq⟩

/-- Complex eigenvalue corollary of `exists_real_root_lt_neg_one_of_quartic`. -/
theorem exists_complex_root_norm_gt_one_of_quartic (a₃ a₂ a₁ a₀ : ℝ)
    (h : 1 - a₃ + a₂ - a₁ + a₀ < 0) :
    ∃ z : ℂ,
      Polynomial.aeval z (Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) = 0 ∧
        1 < ‖z‖ := by
  obtain ⟨r, hr_lt, hr_root⟩ := exists_real_root_lt_neg_one_of_quartic a₃ a₂ a₁ a₀ h
  refine ⟨(r : ℂ), ?_, ?_⟩
  · have h_eval : (Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
        Polynomial.C a₀).eval r = 0 := hr_root.eq_zero
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Complex.coe_algebraMap]
    norm_cast
    simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] using h_eval
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith

/-- General Schur–Cohn stability criterion ( in `main.tex` lines
307–347): a monic real polynomial $p$ of degree $n$ has all roots inside the open unit disk if
and only if $p(1) > 0$, $(-1)^n p(-1) > 0$, and $\Delta_i^\pm(p, n) > 0$ for all $0 < i < n$
with $i \not\equiv n \pmod 2$. -/
theorem schurCohn_criterion_proposition {n : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    p.IsSchur ↔
      0 < p.eval 1 ∧ 0 < (-1 : ℝ) ^ n * p.eval (-1) ∧
        ∀ i : ℕ, 0 < i → i < n → i % 2 ≠ n % 2 →
          0 < Polynomial.schurCohnDetPlus p n i ∧ 0 < Polynomial.schurCohnDetMinus p n i :=
  Polynomial.schurCohn_criterion hp hdeg

end Papers.arxiv_2112_13844
