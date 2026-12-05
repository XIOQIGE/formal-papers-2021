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

public import Papers.arxiv_2107_06667.UnpolarizedEquilibria
public import Papers.arxiv_2107_06667.GameModel
public import Papers.arxiv_2107_06667.SymmetricHJB
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equilibrium Selection Cost Functionals and Source Discrepancy Counterexamples

This module formalizes the subpopulation and total equilibrium cost functionals from the
equilibrium-selection analysis of `arXiv:2107.06667v1`, proves their global $C^1$ envelope
derivatives and potential-game characterization, establishes strict decrease of total cost across
coherent targets, exhibits the benchmark divergence between coherent minimizers of underdog and
total cost (together with global minimization across all coherent equilibria and the second
unpolarized equilibrium), and provides standalone counterexamples for every algebraic, sign,
exponent, missing-term, and boundary discrepancy documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2107_06667.initSubpopValue`, `Papers.arxiv_2107_06667.underdogCost`,
  `Papers.arxiv_2107_06667.favoriteCost`, `Papers.arxiv_2107_06667.totalEqCost`: initial
  subpopulation HJB value $v_m(x, y)$ and cost functionals $J^{(-\epsilon)}$, $J^{(+\epsilon)}$,
  and $J$.
- `Papers.arxiv_2107_06667.totalEqCost_eq_twoStateMean`,
  `Papers.arxiv_2107_06667.favoriteCost_of_neg_le`,
  `Papers.arxiv_2107_06667.underdogCost_of_le`,
  `Papers.arxiv_2107_06667.underdogCost_of_ge`: two-state mean and rational closed forms.
- `Papers.arxiv_2107_06667.hasDerivAt_underdogCost`,
  `Papers.arxiv_2107_06667.hasDerivAt_favoriteCost`,
  `Papers.arxiv_2107_06667.hasDerivAt_totalEqCost`,
  `Papers.arxiv_2107_06667.isMFGEquilibrium_iff_potential_crit`: global $C^1$ envelope
  derivatives across $m = \pm \epsilon$ and potential-game characterization.
- `Papers.arxiv_2107_06667.consistencyLHS_pos_of_pos`,
  `Papers.arxiv_2107_06667.strictAntiOn_totalEqCost_Ici`,
  `Papers.arxiv_2107_06667.exists_coherent_cost_minimizer_divergence`,
  `Papers.arxiv_2107_06667.exists_second_unpolarized_eq_at_benchmark`: coherent monotonicity of
  $J$, global coherent minimizer divergence at $(m_0, \epsilon, T) = (1/4, 13/25, 20)$, and
  existence of the second unpolarized equilibrium $m_{u,2} \in (1/2, 13/25)$.
- `Papers.arxiv_2107_06667.counterexample_isNPlayerNash_boundary_nonunique`,
  `Papers.arxiv_2107_06667.counterexample_mfgOptControl_boundary_nonunique`: boundary
  non-uniqueness witnesses at $m_0 = 1$ for the $N$-player Nash and MFG optimal controls.
- `Papers.arxiv_2107_06667.counterexample_simmF_missing_neg`,
  `Papers.arxiv_2107_06667.counterexample_factored_sign_boundary`,
  `Papers.arxiv_2107_06667.counterexample_prop1_iii_m0_zero`,
  `Papers.arxiv_2107_06667.counterexample_prop3_iii_printed_V`,
  `Papers.arxiv_2107_06667.counterexample_prop3_ii_m0_zero_open`,
  `Papers.arxiv_2107_06667.counterexample_prop4_ii_m0_zero`,
  `Papers.arxiv_2107_06667.counterexample_deriv_mfgValue_missing_half`,
  `Papers.arxiv_2107_06667.counterexample_fact2_denom_exponent`,
  `Papers.arxiv_2107_06667.counterexample_fact3_self_limit`,
  `Papers.arxiv_2107_06667.counterexample_dere_missing_cube`,
  `Papers.arxiv_2107_06667.counterexample_G_missing_cube`,
  `Papers.arxiv_2107_06667.counterexample_prop1_eps_of_y_missing_two`,
  `Papers.arxiv_2107_06667.counterexample_lemmaA1_boundary_e`,
  `Papers.arxiv_2107_06667.counterexample_lemmaA1_dVdEps_4s`,
  `Papers.arxiv_2107_06667.counterexample_sec4_printed_rates_shorthand`,
  `Papers.arxiv_2107_06667.counterexample_sec4_terminal_missing_y`,
  `Papers.arxiv_2107_06667.counterexample_sec4_suffStat_nEps_shift`,
  `Papers.arxiv_2107_06667.counterexample_totalEqCost_printed_double_underdog`: standalone
  counterexamples for all `README.md#formalization-notes` items.

## Source correspondence

- `Polarization_coherence_arxive.tex` (`arXiv:2107.06667v1`), ``, lines
  674–725 (equation ``, cost displays on lines 692–695, monotonicity on line 696,
  and benchmark regime $m_0 = 0.25$, $\epsilon = 0.52$, $T = 20$ on lines 703–724).

## Formalization Notes

- On line 695 of `arXiv:2107.06667v1`, $J(m(T))$ is printed with $J^{(-\epsilon)}$ repeated in
  place of $J^{(+\epsilon)}$; `totalEqCost` averages `underdogCost` and `favoriteCost` uniformly.
- Equations `` (line 343), `` (line 319), `` (line 332), line
  290, Section 4 shorthands (lines 587–634), Appendix Facts/slopes (lines 793–910), Lemma A.1
  formulas (lines 1233, 1261), the boundary items in ``,
  ``, and ``, and $m_0 = 1$ boundary
  non-uniqueness are witnessed by the counterexamples in this module.
-/

public section

namespace Papers.arxiv_2107_06667

open MeasureTheory ProbabilityTheory GameTheory Set Filter Topology

/-! ### Subpopulation and total equilibrium cost functionals (``) -/

/-- Initial HJB value $v_m(x, y) = V(0, x, y)$ representing the optimal expected cost incurred by
an agent starting in spin state `b` with local field `y` when targeting terminal mean `m`
(equation ``, lines 686–689 of `arXiv:2107.06667v1`). -/
noncomputable def initSubpopValue (m T : ℝ) (b : Bool) (y : ℝ) : ℝ := mfgValue m T 0 b y

/-- Definitional equality for `initSubpopValue`. -/
theorem initSubpopValue_def (m T : ℝ) (b : Bool) (y : ℝ) :
    initSubpopValue m T b y = mfgValue m T 0 b y := by rfl

/-- Evaluation formula for `initSubpopValue`. -/
@[simp] theorem initSubpopValue_apply (m T : ℝ) (b : Bool) (y : ℝ) :
    initSubpopValue m T b y = mfgValue m T 0 b y := by rfl

/-- Cost functional $J^{(-\epsilon)}(m)$ sustained by the underdog subpopulation ($y = -\epsilon$)
under initial mean $m_0$ (line 692 of `arXiv:2107.06667v1`). -/
noncomputable def underdogCost (m ε T m₀ : ℝ) : ℝ :=
  ((1 - m₀) / 2) * initSubpopValue m T false (-ε) + ((1 + m₀) / 2) * initSubpopValue m T true (-ε)

/-- Definitional equality for `underdogCost`. -/
theorem underdogCost_def (m ε T m₀ : ℝ) :
    underdogCost m ε T m₀ =
      ((1 - m₀) / 2) * initSubpopValue m T false (-ε) +
        ((1 + m₀) / 2) * initSubpopValue m T true (-ε) := by rfl

/-- Evaluation formula for `underdogCost`. -/
@[simp] theorem underdogCost_apply (m ε T m₀ : ℝ) :
    underdogCost m ε T m₀ =
      ((1 - m₀) / 2) * initSubpopValue m T false (-ε) +
        ((1 + m₀) / 2) * initSubpopValue m T true (-ε) := by rfl

/-- Cost functional $J^{(+\epsilon)}(m)$ sustained by the favorite subpopulation ($y = +\epsilon$)
under initial mean $m_0$ (line 693 of `arXiv:2107.06667v1`). -/
noncomputable def favoriteCost (m ε T m₀ : ℝ) : ℝ :=
  ((1 - m₀) / 2) * initSubpopValue m T false ε + ((1 + m₀) / 2) * initSubpopValue m T true ε

/-- Definitional equality for `favoriteCost`. -/
theorem favoriteCost_def (m ε T m₀ : ℝ) :
    favoriteCost m ε T m₀ =
      ((1 - m₀) / 2) * initSubpopValue m T false ε +
        ((1 + m₀) / 2) * initSubpopValue m T true ε := by rfl

/-- Evaluation formula for `favoriteCost`. -/
@[simp] theorem favoriteCost_apply (m ε T m₀ : ℝ) :
    favoriteCost m ε T m₀ =
      ((1 - m₀) / 2) * initSubpopValue m T false ε +
        ((1 + m₀) / 2) * initSubpopValue m T true ε := by rfl

/-- Total equilibrium cost functional $J(m) = \frac{1}{2} J^{(-\epsilon)}(m) +
\frac{1}{2} J^{(+\epsilon)}(m)$ sustained by the entire population (line 695 of
`arXiv:2107.06667v1`, where the printed display repeats $J^{(-\epsilon)}$ in the second summand). -/
noncomputable def totalEqCost (m ε T m₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * underdogCost m ε T m₀ + (1 / 2 : ℝ) * favoriteCost m ε T m₀

/-- Definitional equality for `totalEqCost`. -/
theorem totalEqCost_def (m ε T m₀ : ℝ) :
    totalEqCost m ε T m₀ =
      (1 / 2 : ℝ) * underdogCost m ε T m₀ + (1 / 2 : ℝ) * favoriteCost m ε T m₀ := by rfl

/-- Evaluation formula for `totalEqCost`. -/
@[simp] theorem totalEqCost_apply (m ε T m₀ : ℝ) :
    totalEqCost m ε T m₀ =
      (1 / 2 : ℝ) * underdogCost m ε T m₀ + (1 / 2 : ℝ) * favoriteCost m ε T m₀ := by rfl

/-! ### Closed-form algebraic representations and symmetries -/

private noncomputable def channelCost (u T m₀ : ℝ) : ℝ :=
  ((1 - m₀) / 2) * (if Real.sign u = 0 ∨ Real.sign u = -1 then -|u|
    else -|u| + 2 * |u| / (|u| * T + 1)) +
  ((1 + m₀) / 2) * (if Real.sign u = 0 ∨ Real.sign u = 1 then -|u|
    else -|u| + 2 * |u| / (|u| * T + 1))

private theorem subpop_eq_channelCost (m T m₀ y : ℝ) :
    ((1 - m₀) / 2) * initSubpopValue m T false y + ((1 + m₀) / 2) * initSubpopValue m T true y =
      channelCost (m + y) T m₀ := by
  simp only [initSubpopValue_apply, mfgValue_def, sub_zero, boolSpin_false, boolSpin_true,
    channelCost]

private theorem underdogCost_eq_channelCost (m ε T m₀ : ℝ) :
    underdogCost m ε T m₀ = channelCost (m - ε) T m₀ := by
  rw [underdogCost_def, subpop_eq_channelCost, sub_eq_add_neg]

private theorem favoriteCost_eq_channelCost (m ε T m₀ : ℝ) :
    favoriteCost m ε T m₀ = channelCost (m + ε) T m₀ := by
  rw [favoriteCost_def, subpop_eq_channelCost]

private theorem channelCost_of_nonneg {u T m₀ : ℝ} (hu : 0 ≤ u) :
    channelCost u T m₀ = -u + (1 - m₀) * u / (T * u + 1) := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [channelCost]
  · have hs : Real.sign u = 1 := Real.sign_of_pos hpos
    have h1 : ¬ (Real.sign u = 0 ∨ Real.sign u = -1) := by rw [hs]; norm_num
    simp only [channelCost, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (Or.inr hs)).elim, abs_of_pos hpos,
      show u * T + 1 = T * u + 1 by ring]; ring

private theorem channelCost_neg (u T m₀ : ℝ) :
    channelCost (-u) T m₀ = channelCost u T (-m₀) := by
  have h1 : Real.sign (-u) = 0 ∨ Real.sign (-u) = -1 ↔ Real.sign u = 0 ∨ Real.sign u = 1 := by
    rw [Real.sign_neg]; constructor <;> (rintro (h | h) <;> [left; right] <;> linarith)
  have h2 : Real.sign (-u) = 0 ∨ Real.sign (-u) = 1 ↔ Real.sign u = 0 ∨ Real.sign u = -1 := by
    rw [Real.sign_neg]; constructor <;> (rintro (h | h) <;> [left; right] <;> linarith)
  simp only [channelCost, h1, h2, abs_neg, sub_neg_eq_add]; ring

private theorem channelCost_of_nonpos {u T m₀ : ℝ} (hu : u ≤ 0) :
    channelCost u T m₀ = -(-u) + (1 + m₀) * (-u) / (T * (-u) + 1) := by
  have heq := channelCost_neg (-u) T m₀; rw [neg_neg] at heq
  rw [heq, channelCost_of_nonneg (neg_nonneg.mpr hu), sub_neg_eq_add]

/-- Representation of `totalEqCost` as the uniform average over `ySign : Bool` of the two-state
initial expectation `twoStateMean m₀` of `mfgValue m T 0` (connecting equation ``
to `` in `arXiv:2107.06667v1`). -/
theorem totalEqCost_eq_twoStateMean (m ε T m₀ : ℝ) :
    totalEqCost m ε T m₀ = (1 / 2 : ℝ) * ∑ ySign : Bool,
      twoStateMean m₀ (fun b ↦ mfgValue m T 0 b (localField ε ySign)) := by
  simp only [totalEqCost_apply, underdogCost_apply, favoriteCost_apply, initSubpopValue_apply,
    Fintype.sum_bool, twoStateMean_apply, localField_apply, boolSpin_true, boolSpin_false, mul_one,
    mul_neg]; ring

/-- Reflection symmetry interchanging `underdogCost` and `favoriteCost` under
$(m, m_0) \mapsto (-m, -m_0)$. -/
theorem underdogCost_neg (m ε T m₀ : ℝ) :
    underdogCost (-m) ε T (-m₀) = favoriteCost m ε T m₀ := by
  rw [underdogCost_eq_channelCost, favoriteCost_eq_channelCost, show -m - ε = -(m + ε) by ring,
    channelCost_neg, neg_neg]

/-- Reflection symmetry interchanging `favoriteCost` and `underdogCost` under
$(m, m_0) \mapsto (-m, -m_0)$. -/
theorem favoriteCost_neg (m ε T m₀ : ℝ) :
    favoriteCost (-m) ε T (-m₀) = underdogCost m ε T m₀ := by
  simpa only [neg_neg] using (underdogCost_neg (-m) ε T (-m₀)).symm

/-- Even symmetry of `totalEqCost` under simultaneous negation $(m, m_0) \mapsto (-m, -m_0)$. -/
theorem totalEqCost_neg (m ε T m₀ : ℝ) :
    totalEqCost (-m) ε T (-m₀) = totalEqCost m ε T m₀ := by
  rw [totalEqCost_def, totalEqCost_def, underdogCost_neg, favoriteCost_neg]; ring

/-- Closed-form expression for `favoriteCost` whenever $m \ge -\epsilon$ (covering all coherent
targets $m \ge 0$ when $\epsilon > 0$). -/
theorem favoriteCost_of_neg_le {m ε T m₀ : ℝ} (hm : -ε ≤ m) :
    favoriteCost m ε T m₀ = -(m + ε) + (1 - m₀) * (m + ε) / (T * (m + ε) + 1) := by
  rw [favoriteCost_eq_channelCost, channelCost_of_nonneg (by linarith)]

/-- Closed-form expression for `underdogCost` on the unpolarized regime $m \le \epsilon$. -/
theorem underdogCost_of_le {m ε T m₀ : ℝ} (hm : m ≤ ε) :
    underdogCost m ε T m₀ = -(ε - m) + (1 + m₀) * (ε - m) / (T * (ε - m) + 1) := by
  rw [underdogCost_eq_channelCost, channelCost_of_nonpos (by linarith), neg_sub]

/-- Closed-form expression for `underdogCost` on the polarized coherent regime $m \ge \epsilon$. -/
theorem underdogCost_of_ge {m ε T m₀ : ℝ} (hm : ε ≤ m) :
    underdogCost m ε T m₀ = -(m - ε) + (1 - m₀) * (m - ε) / (T * (m - ε) + 1) := by
  rw [underdogCost_eq_channelCost, channelCost_of_nonneg (by linarith)]

/-- Closed-form expression for `totalEqCost` on the unpolarized interval $[-\epsilon, \epsilon]$. -/
theorem totalEqCost_of_mem_Icc {m ε T m₀ : ℝ} (hm : m ∈ Icc (-ε) ε) :
    totalEqCost m ε T m₀ = -ε + (1 / 2 : ℝ) * ((1 + m₀) * (ε - m) / (T * (ε - m) + 1) +
      (1 - m₀) * (m + ε) / (T * (m + ε) + 1)) := by
  rw [totalEqCost_def, underdogCost_of_le hm.2, favoriteCost_of_neg_le hm.1]; ring

/-- Closed-form expression for `totalEqCost` on the polarized coherent ray $[\epsilon, \infty)$ for
$\epsilon \ge 0$. -/
theorem totalEqCost_of_ge {m ε T m₀ : ℝ} (hε : 0 ≤ ε) (hm : ε ≤ m) :
    totalEqCost m ε T m₀ = -m + ((1 - m₀) / 2) *
      ((m - ε) / (T * (m - ε) + 1) + (m + ε) / (T * (m + ε) + 1)) := by
  rw [totalEqCost_def, underdogCost_of_ge hm, favoriteCost_of_neg_le (by linarith)]; ring

/-! ### Global $C^1$ envelope differentiation and potential-game characterization -/

private theorem hasDerivAt_posBranch {u T m₀ : ℝ} (hden : T * u + 1 ≠ 0) :
    HasDerivAt (fun u' ↦ -u' + (1 - m₀) * u' / (T * u' + 1))
      (-1 + (1 - m₀) / (T * u + 1) ^ 2) u := by
  have hlin : HasDerivAt (fun u' : ℝ ↦ -u') (-1) u := (hasDerivAt_id u).neg
  have hnum : HasDerivAt (fun u' : ℝ ↦ (1 - m₀) * u') (1 - m₀) u := by
    simpa using (hasDerivAt_id u).const_mul (1 - m₀)
  have hd : HasDerivAt (fun u' : ℝ ↦ T * u' + 1) T u := by
    simpa using ((hasDerivAt_id u).const_mul T).add_const (1 : ℝ)
  convert hlin.add (hnum.div hd hden) using 1; field_simp [hden]; ring

private theorem hasDerivAt_negBranch {u T m₀ : ℝ} (hden : T * (-u) + 1 ≠ 0) :
    HasDerivAt (fun u' ↦ -(-u') + (1 + m₀) * (-u') / (T * (-u') + 1))
      (1 - (1 + m₀) / (T * (-u) + 1) ^ 2) u := by
  have hneg : HasDerivAt (fun u' : ℝ ↦ -u') (-1) u := (hasDerivAt_id u).neg
  have hlin : HasDerivAt (fun u' : ℝ ↦ -(-u')) 1 u := by
    simp only [neg_neg]; exact hasDerivAt_id u
  have hnum : HasDerivAt (fun u' : ℝ ↦ (1 + m₀) * (-u')) (-(1 + m₀)) u := by
    simpa using hneg.const_mul (1 + m₀)
  have hd : HasDerivAt (fun u' : ℝ ↦ T * (-u') + 1) (-T) u := by
    simpa using (hneg.const_mul T).add_const (1 : ℝ)
  convert hlin.add (hnum.div hd hden) using 1
  field_simp [hden]; ring

private theorem hasDerivAt_channelCost {u T m₀ : ℝ} (hT : 0 ≤ T) :
    HasDerivAt (fun u' ↦ channelCost u' T m₀)
      (-(Real.sign u * (1 - 1 / (|u| * T + 1) ^ 2) + m₀ / (|u| * T + 1) ^ 2)) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hden : 0 < T * (-u) + 1 := by nlinarith
    have hev : (fun u' ↦ channelCost u' T m₀) =ᶠ[𝓝 u]
        fun u' ↦ -(-u') + (1 + m₀) * (-u') / (T * (-u') + 1) := by
      filter_upwards [eventually_lt_nhds hlt] with u' hu'
      exact channelCost_of_nonpos hu'.le
    have hsm := (hasDerivAt_negBranch (m₀ := m₀) hden.ne').congr_of_eventuallyEq hev
    convert hsm using 1
    rw [Real.sign_of_neg hlt, abs_of_neg hlt, show -u * T + 1 = T * (-u) + 1 by ring]
    field_simp [hden.ne']; ring
  · have hd0 : T * (0 : ℝ) + 1 ≠ 0 := by norm_num
    have hd0' : T * (-0 : ℝ) + 1 ≠ 0 := by norm_num
    have hright : HasDerivWithinAt (fun u' ↦ channelCost u' T m₀) (-m₀) (Ici 0) 0 := by
      have h1 : HasDerivAt (fun u' ↦ -u' + (1 - m₀) * u' / (T * u' + 1)) (-m₀) 0 := by
        convert hasDerivAt_posBranch (m₀ := m₀) hd0 using 1; ring
      exact h1.hasDerivWithinAt.congr (fun u' hu' ↦ channelCost_of_nonneg hu')
        (channelCost_of_nonneg le_rfl)
    have hleft : HasDerivWithinAt (fun u' ↦ channelCost u' T m₀) (-m₀) (Iic 0) 0 := by
      have h1 : HasDerivAt (fun u' ↦ -(-u') + (1 + m₀) * (-u') / (T * (-u') + 1)) (-m₀) 0 := by
        convert hasDerivAt_negBranch (m₀ := m₀) hd0' using 1; ring
      exact h1.hasDerivWithinAt.congr (fun u' hu' ↦ channelCost_of_nonpos hu')
        (channelCost_of_nonpos le_rfl)
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    convert hunion using 1; simp
  · have hden : 0 < T * u + 1 := by nlinarith
    have hev : (fun u' ↦ channelCost u' T m₀) =ᶠ[𝓝 u]
        fun u' ↦ -u' + (1 - m₀) * u' / (T * u' + 1) := by
      filter_upwards [eventually_gt_nhds hgt] with u' hu'
      exact channelCost_of_nonneg hu'.le
    have hsm := (hasDerivAt_posBranch (m₀ := m₀) hden.ne').congr_of_eventuallyEq hev
    convert hsm using 1
    rw [Real.sign_of_pos hgt, abs_of_pos hgt, show u * T + 1 = T * u + 1 by ring]
    field_simp [hden.ne']; ring

/-- Envelope derivative of `underdogCost` with respect to the target magnetization $m$, valid across
all $m \in \mathbb{R}$ including the switching threshold $m = \epsilon$. -/
theorem hasDerivAt_underdogCost {m ε T m₀ : ℝ} (hT : 0 ≤ T) :
    HasDerivAt (fun m' ↦ underdogCost m' ε T m₀) (-mfgCondMean m T m₀ T (-ε)) m := by
  have hcomp := ((hasDerivAt_channelCost (u := m - ε) (m₀ := m₀) hT).comp m
    ((hasDerivAt_id m).sub_const ε)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun m' ↦ underdogCost_eq_channelCost m' ε T m₀)
  convert hcomp using 1
  simp only [mfgCondMean_apply, ← sub_eq_add_neg, sub_self, mul_zero, zero_add, div_pow, one_pow]
  ring

/-- Envelope derivative of `favoriteCost` with respect to the target magnetization $m$, valid across
all $m \in \mathbb{R}$ including the switching threshold $m = -\epsilon$. -/
theorem hasDerivAt_favoriteCost {m ε T m₀ : ℝ} (hT : 0 ≤ T) :
    HasDerivAt (fun m' ↦ favoriteCost m' ε T m₀) (-mfgCondMean m T m₀ T ε) m := by
  have hcomp := ((hasDerivAt_channelCost (u := m + ε) (m₀ := m₀) hT).comp m
    ((hasDerivAt_id m).add_const ε)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun m' ↦ favoriteCost_eq_channelCost m' ε T m₀)
  convert hcomp using 1
  simp only [mfgCondMean_apply, sub_self, mul_zero, zero_add, div_pow, one_pow]
  ring

/-- Global $C^1$ envelope derivative of `totalEqCost`: for every $m \in \mathbb{R}$ (including
$m = \pm \epsilon$) and $T \ge 0$, $\partial_m J(m) = -\mathbb{E}[x_*^m(T)]$. -/
theorem hasDerivAt_totalEqCost {m ε T m₀ : ℝ} (hT : 0 ≤ T) :
    HasDerivAt (fun m' ↦ totalEqCost m' ε T m₀) (-consistencyLHS m ε T m₀) m := by
  have h1 := (hasDerivAt_underdogCost (m := m) (ε := ε) (m₀ := m₀) hT).const_mul (1 / 2 : ℝ)
  have h2 := (hasDerivAt_favoriteCost (m := m) (ε := ε) (m₀ := m₀) hT).const_mul (1 / 2 : ℝ)
  have hsum := (h1.add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun m' ↦ totalEqCost_def m' ε T m₀)
  convert hsum using 1
  rw [consistencyLHS_def, mfgMean_def]; ring

/-- Potential-game characterization of mean field game equilibria: for $T \ge 0$, $m$ is an MFG
equilibrium if and only if $m \in [-1, 1]$ is a stationary point of the potential
$m' \mapsto \frac{1}{2} m'^2 + J(m')$. -/
theorem isMFGEquilibrium_iff_potential_crit {ε T m₀ m : ℝ} (hT : 0 ≤ T) :
    IsMFGEquilibrium ε T m₀ m ↔
      m ∈ Icc (-1 : ℝ) 1 ∧
        HasDerivAt (fun m' ↦ (1 / 2 : ℝ) * m' ^ 2 + totalEqCost m' ε T m₀) 0 m := by
  have hquad : HasDerivAt (fun m' : ℝ ↦ (1 / 2 : ℝ) * m' ^ 2) m m := by
    convert (hasDerivAt_pow 2 m).const_mul (1 / 2 : ℝ) using 1; ring
  have hpot : HasDerivAt (fun m' ↦ (1 / 2 : ℝ) * m' ^ 2 + totalEqCost m' ε T m₀)
      (-consistencyGap m ε T m₀) m := by
    convert (hquad.add (hasDerivAt_totalEqCost (m := m) (ε := ε) (m₀ := m₀) hT)) using 1
    rw [consistencyGap_def]; ring
  rw [isMFGEquilibrium_iff]
  refine and_congr_right fun _ ↦ ⟨fun hzero ↦ ?_, fun hcrit ↦ ?_⟩
  · rw [hzero, neg_zero] at hpot; exact hpot
  · linarith [hpot.unique hcrit]

/-! ### Strict decrease of total cost across coherent targets (``) -/

/-- For $\epsilon > 0$, $T > 0$, $m_0 \ge 0$, and every positive target $m > 0$, the terminal
expected state `consistencyLHS m ε T m₀` is strictly positive. -/
theorem consistencyLHS_pos_of_pos {m ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hm₀ : 0 ≤ m₀)
    (hm : 0 < m) :
    0 < consistencyLHS m ε T m₀ := by
  have hsum_pos : 0 < m + ε := add_pos hm hε
  have hA : 1 < (m + ε) * T + 1 := by nlinarith
  have h1A : 1 / ((m + ε) * T + 1) ^ 2 < 1 :=
    (div_lt_one (by positivity)).mpr (one_lt_pow₀ hA (by norm_num))
  rw [consistencyLHS_apply, Real.sign_of_pos hsum_pos, abs_of_pos hsum_pos]
  rcases lt_trichotomy (m - ε) 0 with hlt | heq | hgt
  · have hB0 : 0 < (ε - m) * T + 1 := by nlinarith
    have hBA : (ε - m) * T + 1 < (m + ε) * T + 1 := by nlinarith
    have hdiv_lt : 1 / ((m + ε) * T + 1) ^ 2 < 1 / ((ε - m) * T + 1) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ hBA hB0.le (by norm_num))
    rw [Real.sign_of_neg hlt, show |m - ε| = ε - m by rw [abs_of_neg hlt]; ring]
    have hm₀_term : 0 ≤ m₀ / ((m + ε) * T + 1) ^ 2 + m₀ / ((ε - m) * T + 1) ^ 2 := by positivity
    linarith
  · rw [heq, Real.sign_zero, abs_zero, zero_mul, zero_add]
    have hm₀_term : 0 ≤ m₀ / ((m + ε) * T + 1) ^ 2 + m₀ / (0 * T + 1) ^ 2 := by positivity
    linarith
  · have hB : 1 < (m - ε) * T + 1 := by nlinarith
    have h1B : 1 / ((m - ε) * T + 1) ^ 2 < 1 :=
      (div_lt_one (by positivity)).mpr (one_lt_pow₀ hB (by norm_num))
    rw [Real.sign_of_pos hgt, abs_of_pos hgt]
    have hm₀_term : 0 ≤ m₀ / ((m + ε) * T + 1) ^ 2 + m₀ / ((m - ε) * T + 1) ^ 2 := by positivity
    linarith

/-- Total equilibrium cost $m \mapsto J(m)$ is strictly decreasing on $[0, \infty)$ whenever
$\epsilon > 0$, $T > 0$, and $m_0 \ge 0$ (formalizing the monotonicity property on line 696 of
`arXiv:2107.06667v1`). -/
theorem strictAntiOn_totalEqCost_Ici {ε T m₀ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hm₀ : 0 ≤ m₀) :
    StrictAntiOn (fun m ↦ totalEqCost m ε T m₀) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (fun m _ ↦ (hasDerivAt_totalEqCost hT.le).continuousAt.continuousWithinAt) fun m hm ↦ ?_
  rw [interior_Ici] at hm
  rw [(hasDerivAt_totalEqCost hT.le).deriv]
  exact neg_neg_of_pos (consistencyLHS_pos_of_pos hε hT hm₀ hm)

/-- Among coherent targets $0 \le m_1 < m_2$, the more polarized target $m_2$ strictly lowers total
system cost $J(m)$ when $\epsilon > 0$, $T > 0$, and $m_0 \ge 0$. -/
theorem totalEqCost_lt_of_coherent_lt {ε T m₀ m₁ m₂ : ℝ} (hε : 0 < ε) (hT : 0 < T) (hm₀ : 0 ≤ m₀)
    (hm₁ : 0 ≤ m₁) (hlt : m₁ < m₂) :
    totalEqCost m₂ ε T m₀ < totalEqCost m₁ ε T m₀ :=
  strictAntiOn_totalEqCost_Ici hε hT hm₀ hm₁ (le_trans hm₁ hlt.le) hlt

/-! ### Benchmark divergence between coherent minimizers of $J^{(-\epsilon)}$ and $J$ -/

private theorem continuousOn_inv_sq_affine {s : Set ℝ} {a b : ℝ} (hne : ∀ m ∈ s, a * m + b ≠ 0) :
    ContinuousOn (fun m ↦ 1 / (a * m + b) ^ 2) s :=
  ContinuousOn.div continuousOn_const (by fun_prop) fun m hm ↦ pow_ne_zero 2 (hne m hm)

private lemma strictConvex_neg_between {D : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ D f)
    {x y z : ℝ} (hx : x ∈ D) (hz : z ∈ D) (hxy : x < y) (hyz : y < z)
    (hfx : f x ≤ 0) (hfz : f z ≤ 0) : f y < 0 := by
  have hxz : 0 < z - x := by linarith
  set a : ℝ := (z - y) / (z - x)
  set b : ℝ := (y - x) / (z - x)
  have ha : 0 < a := div_pos (by linarith) hxz
  have hb : 0 < b := div_pos (by linarith) hxz
  have hab : a + b = 1 := by
    simp only [a, b, ← add_div, show z - y + (y - x) = z - x by ring, div_self hxz.ne']
  have hcomb : a • x + b • z = y := by
    simp only [smul_eq_mul, a, b]; field_simp [hxz.ne']; ring
  have hlt := hf.2 hx hz (by linarith) ha hb hab
  rw [hcomb] at hlt; simp only [smul_eq_mul] at hlt; nlinarith

private lemma strictConcave_pos_between {D : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ D f)
    {x y z : ℝ} (hx : x ∈ D) (hz : z ∈ D) (hxy : x < y) (hyz : y < z)
    (hfx : 0 ≤ f x) (hfz : 0 ≤ f z) : 0 < f y := by
  have hxz : 0 < z - x := by linarith
  set a : ℝ := (z - y) / (z - x)
  set b : ℝ := (y - x) / (z - x)
  have ha : 0 < a := div_pos (by linarith) hxz
  have hb : 0 < b := div_pos (by linarith) hxz
  have hab : a + b = 1 := by
    simp only [a, b, ← add_div, show z - y + (y - x) = z - x by ring, div_self hxz.ne']
  have hcomb : a • x + b • z = y := by
    simp only [smul_eq_mul, a, b]; field_simp [hxz.ne']; ring
  have hlt := hf.2 hx hz (by linarith) ha hb hab
  rw [hcomb] at hlt; simp only [smul_eq_mul] at hlt; nlinarith

/-- At the benchmark parameters $m_0 = 1/4$, $\epsilon = 13/25$, and $T = 20$ (lines 703–724 of
`arXiv:2107.06667v1`), there coexist an unpolarized coherent equilibrium $m_u \in (0, 1/100)$ and a
polarized coherent equilibrium $m_p \in (99/100, 1)$ such that $m_u$ strictly globally minimizes
underdog cost $J^{(-\epsilon)}$ and $m_p$ strictly globally minimizes total cost $J$ across all
coherent equilibria $m > 0$. -/
theorem exists_coherent_cost_minimizer_divergence :
    ∃ m_u m_p : ℝ,
      IsUnpolarizedCoherentEq (13 / 25) 20 (1 / 4) m_u ∧ m_u ∈ Ioo 0 (1 / 100) ∧
      IsPolarizedCoherentEq (13 / 25) 20 (1 / 4) m_p ∧ m_p ∈ Ioo (99 / 100) 1 ∧
      totalEqCost m_p (13 / 25) 20 (1 / 4) < totalEqCost m_u (13 / 25) 20 (1 / 4) ∧
      underdogCost m_u (13 / 25) 20 (1 / 4) < underdogCost m_p (13 / 25) 20 (1 / 4) ∧
      (∀ m : ℝ, 0 < m → IsMFGEquilibrium (13 / 25) 20 (1 / 4) m →
        (m ≠ m_u →
          underdogCost m_u (13 / 25) 20 (1 / 4) < underdogCost m (13 / 25) 20 (1 / 4)) ∧
        (m ≠ m_p →
          totalEqCost m_p (13 / 25) 20 (1 / 4) < totalEqCost m (13 / 25) 20 (1 / 4))) := by
  let f : ℝ → ℝ := fun m ↦ consistencyGap m (13 / 25) 20 (1 / 4)
  have hf_unpol_eq : ∀ m ∈ Icc (0 : ℝ) (1 / 500),
      f m = -(3 / 8 : ℝ) * (1 / (20 * m + 57 / 5) ^ 2) +
        (5 / 8 : ℝ) * (1 / (-20 * m + 57 / 5) ^ 2) - m := by
    intro m hm
    have hp : 0 < m + 13 / 25 := by linarith [hm.1]
    have hq : m - 13 / 25 < 0 := by linarith [hm.2]
    simp only [f, consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
      Real.sign_of_neg hq, show |m - 13 / 25| = 13 / 25 - m by rw [abs_of_neg hq]; ring,
      show (m + 13 / 25) * 20 + 1 = 20 * m + 57 / 5 by ring,
      show (13 / 25 - m) * 20 + 1 = -20 * m + 57 / 5 by ring]; ring
  have hf_unpol_cont : ContinuousOn f (Icc 0 (1 / 500)) :=
    ContinuousOn.congr (((continuousOn_const.mul
      (continuousOn_inv_sq_affine fun _ hm ↦ by linarith [hm.1])).add (continuousOn_const.mul
      (continuousOn_inv_sq_affine fun _ hm ↦ by linarith [hm.2]))).sub continuousOn_id) hf_unpol_eq
  have hf0_pos : 0 < f 0 := by rw [hf_unpol_eq 0 ⟨le_rfl, by norm_num⟩]; norm_num
  have hf500_neg : f (1 / 500) < 0 := by rw [hf_unpol_eq (1 / 500) ⟨by norm_num, le_rfl⟩]; norm_num
  obtain ⟨m_u, hm_u_mem, hm_u_zero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 500)
    hf_unpol_cont ⟨hf500_neg.le, hf0_pos.le⟩
  have hm_u_gt : 0 < m_u := lt_of_le_of_ne hm_u_mem.1 (by rintro rfl; linarith)
  have hm_u_lt500 : m_u < 1 / 500 := lt_of_le_of_ne hm_u_mem.2 (by rintro rfl; linarith)
  have hm_u_eq : IsUnpolarizedCoherentEq (13 / 25) 20 (1 / 4) m_u :=
    isUnpolarizedCoherentEq_iff.mpr ⟨⟨hm_u_gt, by linarith⟩, hm_u_zero⟩
  have hf_pol_eq : ∀ m ∈ Icc (99 / 100 : ℝ) 1,
      f m = 1 - (3 / 8 : ℝ) * (1 / (20 * m + 57 / 5) ^ 2) -
        (3 / 8 : ℝ) * (1 / (20 * m - 47 / 5) ^ 2) - m := by
    intro m hm
    have hp : 0 < m + 13 / 25 := by linarith [hm.1]
    have hq : 0 < m - 13 / 25 := by linarith [hm.1]
    simp only [f, consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
      Real.sign_of_pos hq, abs_of_pos hq, show (m + 13 / 25) * 20 + 1 = 20 * m + 57 / 5 by ring,
      show (m - 13 / 25) * 20 + 1 = 20 * m - 47 / 5 by ring]; ring
  have hf_pol_cont : ContinuousOn f (Icc (99 / 100) 1) :=
    ContinuousOn.congr ((((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_inv_sq_affine fun _ hm ↦ by linarith [hm.1]))).sub (continuousOn_const.mul
      (continuousOn_inv_sq_affine fun _ hm ↦ by linarith [hm.1]))).sub continuousOn_id)) hf_pol_eq
  have hf99_pos : 0 < f (99 / 100) := by rw [hf_pol_eq (99 / 100) ⟨le_rfl, by norm_num⟩]; norm_num
  have hf1_neg : f 1 < 0 :=
    consistencyGap_one_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m_p, hm_p_mem, hm_p_zero⟩ := intermediate_value_Icc' (by norm_num : (99 / 100 : ℝ) ≤ 1)
    hf_pol_cont ⟨hf1_neg.le, hf99_pos.le⟩
  have hm_p_gt : 99 / 100 < m_p := lt_of_le_of_ne hm_p_mem.1 (by rintro rfl; linarith)
  have hm_p_lt1 : m_p < 1 := lt_of_le_of_ne hm_p_mem.2 (by rintro rfl; linarith)
  have hm_p_eq : IsPolarizedCoherentEq (13 / 25) 20 (1 / 4) m_p :=
    isPolarizedCoherentEq_iff.mpr ⟨⟨by linarith, hm_p_lt1.le⟩, hm_p_zero⟩
  have htot_lt : totalEqCost m_p (13 / 25) 20 (1 / 4) < totalEqCost m_u (13 / 25) 20 (1 / 4) :=
    totalEqCost_lt_of_coherent_lt (by norm_num) (by norm_num) (by norm_num) hm_u_gt.le
      (by linarith)
  have hu_val : underdogCost m_u (13 / 25) 20 (1 / 4) < -46 / 100 := by
    rw [underdogCost_of_le (by linarith : m_u ≤ 13 / 25)]
    have hfrac : (1 + (1 / 4 : ℝ)) * (13 / 25 - m_u) / (20 * (13 / 25 - m_u) + 1) <
        (13 / 20) / (284 / 25) := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    linarith
  have hp_val : -45 / 100 < underdogCost m_p (13 / 25) 20 (1 / 4) := by
    rw [underdogCost_of_ge (by linarith : (13 / 25 : ℝ) ≤ m_p)]
    have hfrac : (141 / 400 : ℝ) / (53 / 5) <
        (1 - (1 / 4 : ℝ)) * (m_p - 13 / 25) / (20 * (m_p - 13 / 25) + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    linarith
  have hund_lt : underdogCost m_u (13 / 25) 20 (1 / 4) < underdogCost m_p (13 / 25) 20 (1 / 4) := by
    linarith
  refine ⟨m_u, m_p, hm_u_eq, ⟨hm_u_gt, by linarith⟩, hm_p_eq, ⟨hm_p_gt, hm_p_lt1⟩, htot_lt,
    hund_lt, fun m hm_pos hm_eq ↦ ?_⟩
  obtain ⟨hm_mem, hm_gap⟩ := isMFGEquilibrium_iff.mp hm_eq
  change f m = 0 at hm_gap
  have hf_half : f (1 / 2) < 0 := by
    change consistencyGap (1 / 2) (13 / 25) 20 (1 / 4) < 0
    rw [consistencyGap_eq_unpolarized_rat (by norm_num) ⟨by norm_num, by norm_num⟩]; norm_num
  have hf_self : 0 < f (13 / 25) := by
    change 0 < consistencyGap (13 / 25) (13 / 25) 20 (1 / 4)
    rw [consistencyGap_self (by norm_num) (by norm_num)]; norm_num
  have hconv : StrictConvexOn ℝ (Icc 0 (13 / 25)) f :=
    strictConvexOn_consistencyGap_Icc (ε := 13 / 25) (T := 20) (m₀ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
  have hconc : StrictConcaveOn ℝ (Ici (13 / 25)) f :=
    strictConcaveOn_consistencyGap_Ici (ε := 13 / 25) (T := 20) (m₀ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt m (1 / 2) with hm_le12 | hm_gt12
  · have hm_eq_mu : m = m_u := by
      rcases lt_trichotomy m m_u with hlt | rfl | hgt
      · exact False.elim (by
          linarith [strictConvex_neg_between hconv ⟨hm_pos.le, by linarith⟩
            ⟨by norm_num, by norm_num⟩ hlt hm_u_lt500 hm_gap.le hf500_neg.le, hm_u_zero])
      · rfl
      · rcases eq_or_lt_of_le hm_le12 with rfl | hlt2
        · linarith
        · exact False.elim (by
            linarith [strictConvex_neg_between hconv ⟨hm_u_gt.le, by linarith⟩
              ⟨by norm_num, by norm_num⟩ hgt hlt2 hm_u_zero.le hf_half.le, hm_gap])
    subst hm_eq_mu
    exact ⟨fun h ↦ (h rfl).elim, fun _ ↦ htot_lt⟩
  · rcases le_or_gt m (13 / 25) with hm_le_eps | hm_gt_eps
    · refine ⟨fun _ ↦ ?_, fun _ ↦ totalEqCost_lt_of_coherent_lt (by norm_num) (by norm_num)
          (by norm_num) hm_pos.le (by linarith)⟩
      rw [underdogCost_of_le hm_le_eps]
      have hnonneg : 0 ≤ (1 + (1 / 4 : ℝ)) * (13 / 25 - m) / (20 * (13 / 25 - m) + 1) := by
        have hsub : 0 ≤ 13 / 25 - m := sub_nonneg.mpr hm_le_eps
        positivity
      linarith
    · have hm_eq_mp : m = m_p := by
        rcases lt_trichotomy m m_p with hlt | rfl | hgt
        · exact False.elim (by
            linarith [strictConcave_pos_between hconc le_rfl (mem_Ici.mpr (by linarith))
              hm_gt_eps hlt hf_self.le hm_p_zero.ge, hm_gap])
        · rfl
        · exact False.elim (by
            linarith [strictConcave_neg_right_of_nonneg_nonpos hconc le_rfl
              (mem_Ici.mpr (by linarith)) (by linarith) hgt hf_self.le hm_p_zero.le, hm_gap])
      subst hm_eq_mp
      exact ⟨fun _ ↦ hund_lt, fun h ↦ (h rfl).elim⟩

/-- Existence of the second unpolarized coherent equilibrium $m_{u,2} \in (1/2, 13/25)$ at the
benchmark parameters $m_0 = 1/4$, $\epsilon = 13/25$, and $T = 20$. -/
theorem exists_second_unpolarized_eq_at_benchmark :
    ∃ m_u2 ∈ Ioo (1 / 2 : ℝ) (13 / 25),
      IsUnpolarizedCoherentEq (13 / 25) 20 (1 / 4) m_u2 := by
  have hcont :
      ContinuousOn (fun m ↦ consistencyGap m (13 / 25) 20 (1 / 4)) (Icc (1 / 2) (13 / 25)) :=
    (continuousOn_consistencyGap_unpol_Icc (m₀ := 1 / 4) (by norm_num) (by norm_num)).mono
      (Icc_subset_Icc_left (by norm_num))
  have hf_half : consistencyGap (1 / 2) (13 / 25) 20 (1 / 4) < 0 := by
    rw [consistencyGap_eq_unpolarized_rat (by norm_num) ⟨by norm_num, by norm_num⟩]; norm_num
  have hf_self : 0 < consistencyGap (13 / 25) (13 / 25) 20 (1 / 4) := by
    rw [consistencyGap_self (by norm_num) (by norm_num)]; norm_num
  obtain ⟨m_u2, hm_mem, hm_zero⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 13 / 25)
    hcont ⟨hf_half.le, hf_self.le⟩
  have hm_gt : 1 / 2 < m_u2 := lt_of_le_of_ne hm_mem.1 (by rintro rfl; linarith)
  have hm_lt : m_u2 < 13 / 25 := lt_of_le_of_ne hm_mem.2 (by rintro rfl; linarith)
  exact ⟨m_u2, ⟨hm_gt, hm_lt⟩, isUnpolarizedCoherentEq_iff.mpr ⟨⟨by linarith, hm_lt.le⟩, hm_zero⟩⟩

/-! ### Standalone genuine-carrier counterexamples for `README.md#formalization-notes` -/

/-- Counterexample for equation `` (line 343 of `arXiv:2107.06667v1`): at
$(m, \epsilon, T, m_0) = (1/2, 1/4, 1, 0)$, negating $(m, m_0)$ negates rather than preserves both
the consistency left-hand side and `consistencyGap`. -/
theorem counterexample_simmF_missing_neg :
    consistencyLHS (-(1 / 2 : ℝ)) (1 / 4) 1 (-(0 : ℝ)) ≠ consistencyLHS (1 / 2) (1 / 4) 1 0 ∧
      consistencyGap (-(1 / 2 : ℝ)) (1 / 4) 1 (-(0 : ℝ)) ≠ consistencyGap (1 / 2) (1 / 4) 1 0 := by
  rw [consistencyLHS_neg, consistencyGap_neg]
  have hp : (0 : ℝ) < 1 / 2 + 1 / 4 := by norm_num
  have hq : (0 : ℝ) < 1 / 2 - 1 / 4 := by norm_num
  have hlhs : consistencyLHS (1 / 2) (1 / 4) 1 0 = 633 / 1225 := by
    simp only [consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp, Real.sign_of_pos hq,
      abs_of_pos hq]; norm_num
  refine ⟨by rw [hlhs]; norm_num, by rw [consistencyGap_apply, hlhs]; norm_num⟩

/-- Counterexample for the factored sign convention in equations `` and ``
(lines 319 and 332 of `arXiv:2107.06667v1`): at $m = \epsilon = 1/4$, $T = 1$, $m_0 = 1/2$, and
$y = -\epsilon$, factoring out $\rho = \mathrm{sign}(m + y) = 0$ evaluates to $0 \ne m_0$ at
$t = 0$ and alters the consistency left-hand side along $m = \epsilon$. -/
theorem counterexample_factored_sign_boundary :
    mfgCondMeanPrinted (1 / 4) 1 (1 / 2) 0 (-(1 / 4 : ℝ)) = 0 ∧
      mfgCondMean (1 / 4) 1 (1 / 2) 0 (-(1 / 4 : ℝ)) = 1 / 2 ∧
      mfgCondMeanPrinted (1 / 4) 1 (1 / 2) 0 (-(1 / 4 : ℝ)) ≠ 1 / 2 ∧
      consistencyLHSPrinted (1 / 4) (1 / 4) 1 (1 / 2) ≠
        consistencyLHS (1 / 4) (1 / 4) 1 (1 / 2) := by
  have hz : (1 / 4 : ℝ) + -(1 / 4 : ℝ) = 0 := by ring
  have hp : (0 : ℝ) < 1 / 4 + 1 / 4 := by norm_num
  have h1 : mfgCondMeanPrinted (1 / 4) 1 (1 / 2) 0 (-(1 / 4 : ℝ)) = 0 := by
    rw [mfgCondMeanPrinted_def, hz, Real.sign_zero]; ring
  have h2 : mfgCondMean (1 / 4) 1 (1 / 2) 0 (-(1 / 4 : ℝ)) = 1 / 2 := by
    rw [mfgCondMean_def, hz, Real.sign_zero, abs_zero]; norm_num
  refine ⟨h1, h2, by rw [h1]; norm_num, ?_⟩
  simp only [consistencyLHSPrinted_def, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
    sub_self, Real.sign_zero, abs_zero]; norm_num

/-- Counterexample for the boundary case $m_0 = 0$ in ``, case (iii)
(lines 416–425 of `arXiv:2107.06667v1`): at $m_0 = 0$, the right-hand boundary derivative
$\partial_m^+ F(\epsilon, \epsilon, T^*(\epsilon, 0), 0)$ has no root in $(0, 1/2)$, and at
$\epsilon = 1/4 \in (0, 1/2)$ with $T = T^*(1/4, 0) \le T^*(1/4, 0)$ a polarized coherent
equilibrium in $(\epsilon, 1]$ already exists. -/
theorem counterexample_prop1_iii_m0_zero :
    (∀ ε ∈ Ioo (0 : ℝ) (1 / 2), polarizedBoundarySlope ε (tStar ε 0) 0 ≠ 0) ∧
      0 < tStar (1 / 4) 0 ∧ ∃ m, IsPolarizedCoherentEq (1 / 4) (tStar (1 / 4) 0) 0 m := by
  refine ⟨fun ε hε ↦ (polarizedBoundarySlope_tStar_pos_of_nonpos le_rfl hε.1
    (by linarith [hε.2])).ne',
    (tStar_pos_and_rad (ε := 1 / 4) (m₀ := 0) (by norm_num) (by norm_num) (by norm_num)).1, ?_⟩
  obtain ⟨m, hm, _⟩ := (prop_polarizedCoherent_case_iii_gt_epsStar1 (ε := 1 / 4) (m₀ := 0) le_rfl
    zero_lt_one (by simp) (by norm_num)).2.2.2.2.2 (tStar (1 / 4) 0) le_rfl
  exact ⟨m, hm⟩

/-- Counterexample for the printed exponent $1/3$ in the second radical of $V(s, \epsilon, m_0)$
in ``, case (iii) (lines 499–507 of `arXiv:2107.06667v1`): at
$m_0 = 3/4 \in (0, 1)$, `unpolarizedAuxVPrinted (m₀ / (4 * ε)) ε m₀ < 0` for every
$\epsilon \in (m_0, (1 + m_0)/2) = (3/4, 7/8)$, so no root $\epsilon_*^{(2)}(m_0)$ exists in that
interval under the printed exponent. -/
theorem counterexample_prop3_iii_printed_V :
    ∀ ε ∈ Ioo (3 / 4 : ℝ) (7 / 8), unpolarizedAuxVPrinted ((3 / 4) / (4 * ε)) ε (3 / 4) < 0 := by
  intro ε hε
  have hε0 : 0 < ε := by linarith [hε.1]
  set s : ℝ := (3 / 4 : ℝ) / (4 * ε)
  have hs_eq : s = 3 / (16 * ε) := by simp only [s]; ring
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have hs_lt : s < 1 / 4 := by
    rw [hs_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [hε.1]
  set r : ℝ := Real.sqrt s
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_sq : r ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hrad_arg : 2 * (3 / 4 : ℝ) / (ε * s) = 8 := by rw [hs_eq]; field_simp [hε0.ne']; ring
  have h8_rpow : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hε_from_r : ε = 3 / (16 * r ^ 2) := by rw [hr_sq, hs_eq]; field_simp [hε0.ne']
  rw [unpolarizedAuxVPrinted_def, hrad_arg, h8_rpow]
  change (r / 8) * (16 + r * (16 + 3 * (3 / 4) * 2)) +
      (ε / 2) * (1 + r) ^ 2 * (-2 - 4 * r + s * (-2 + 3 * 2)) < 0
  rw [← hr_sq, hε_from_r, show (r / 8) * (16 + r * (16 + 3 * (3 / 4) * 2)) +
      (3 / (16 * r ^ 2) / 2) * (1 + r) ^ 2 * (-2 - 4 * r + r ^ 2 * (-2 + 3 * 2)) =
      (-6 - 24 * r - 18 * r ^ 2 + 76 * r ^ 3 + 94 * r ^ 4) / (32 * r ^ 2) by
    field_simp [hr_pos.ne']; ring]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have hr2_bound : r ^ 2 < 1 / 4 := by linarith [hs_lt, hr_sq]
  have hr4_bound : r ^ 4 < 1 / 16 := by nlinarith [sq_nonneg r]
  nlinarith [sq_nonneg r, hr_pos]

/-- Counterexample for the open-interval statement at $m_0 = 0$ in ``,
case (ii) (line 492 of `arXiv:2107.06667v1`): at $m_0 = 0$, $\epsilon = 3/5 \ge (1 + m_0)/2$, and
$T = 1$, `consistencyGap` has no root in the open interval $(0, 3/5)$, while $m = 0$ solves the
consistency equation at the left endpoint. -/
theorem counterexample_prop3_ii_m0_zero_open :
    consistencyGap 0 (3 / 5) 1 0 = 0 ∧
      ∀ m ∈ Ioo (0 : ℝ) (3 / 5), consistencyGap m (3 / 5) 1 0 ≠ 0 := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · have hp : (0 : ℝ) < 0 + 3 / 5 := by norm_num
    have hq : (0 : ℝ) - 3 / 5 < 0 := by norm_num
    simp only [consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
      Real.sign_of_neg hq, abs_of_neg hq]; norm_num
  · have hp : 0 < m + 3 / 5 := by linarith [hm.1]
    have hq : m - 3 / 5 < 0 := by linarith [hm.2]
    set A : ℝ := m + 8 / 5
    set B : ℝ := 8 / 5 - m
    have hA : 0 < A := by simp only [A]; linarith [hm.1]
    have hB : 0 < B := by simp only [B]; linarith [hm.2]
    have hgap : consistencyGap m (3 / 5) 1 0 = ((16 / 5) * m - m * (A * B) ^ 2) / (A * B) ^ 2 := by
      simp only [consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
        Real.sign_of_neg hq, show |m - 3 / 5| = 3 / 5 - m by rw [abs_of_neg hq]; ring,
        show (m + 3 / 5) * 1 + 1 = A by simp only [A]; ring,
        show (3 / 5 - m) * 1 + 1 = B by simp only [B]; ring]
      have hAB_eq : A ^ 2 - B ^ 2 = (32 / 5) * m := by simp only [A, B]; ring
      field_simp [hA.ne', hB.ne']; nlinarith [hAB_eq]
    rw [hgap]
    have hAB_val : A * B = 64 / 25 - m ^ 2 := by simp only [A, B]; ring
    have hm2 : m ^ 2 < 9 / 25 := by nlinarith [hm.1, hm.2]
    have hAB2_gt : 121 / 25 < (A * B) ^ 2 := by nlinarith
    exact (div_neg_of_neg_of_pos (by nlinarith [hm.1]) (by positivity)).ne

/-- Counterexample for the boundary case $m_0 = 0$ in ``, case (ii)
(line 557 of `arXiv:2107.06667v1`): at $m_0 = 0$, $\epsilon = 1/4 < (1 - m_0)/2$, and
$T = 2 > T^*(1/4, -0)$, there is no unpolarized incoherent equilibrium in $[-\epsilon, 0)$. -/
theorem counterexample_prop4_ii_m0_zero :
    tStar (1 / 4) (-(0 : ℝ)) < 2 ∧ ¬ ∃ m, IsUnpolarizedIncoherentEq (1 / 4) 2 0 m := by
  refine ⟨?_, ?_⟩
  · rw [tStar_apply, show (1 - -(0 : ℝ)) / (1 + -(0 : ℝ) - 2 * (1 / 4)) = 2 by norm_num]
    have hsqrt2 : Real.sqrt 2 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rintro ⟨m, hm⟩
    rw [isUnpolarizedIncoherentEq_iff] at hm
    set u : ℝ := -m
    have hu_pos : 0 < u := by simp only [u]; linarith [hm.1.2]
    have hu_le : u ≤ 1 / 4 := by simp only [u]; linarith [hm.1.1]
    have hneg_gap : consistencyGap u (1 / 4) 2 0 = 0 := by
      have h := consistencyGap_neg u (1 / 4) 2 0
      simp only [u, neg_neg, neg_zero] at h; linarith [hm.2]
    rcases eq_or_lt_of_le hu_le with hu_eq | hu_lt
    · rw [hu_eq, consistencyGap_self (by norm_num) (by norm_num)] at hneg_gap; norm_num at hneg_gap
    · have hp : 0 < u + 1 / 4 := by linarith
      have hq : u - 1 / 4 < 0 := by linarith
      set A : ℝ := 3 / 2 + 2 * u
      set B : ℝ := 3 / 2 - 2 * u
      have hA : 0 < A := by simp only [A]; linarith
      have hB : 0 < B := by simp only [B]; linarith
      have hgap : consistencyGap u (1 / 4) 2 0 = (6 * u - u * (A * B) ^ 2) / (A * B) ^ 2 := by
        simp only [consistencyGap_apply, consistencyLHS_apply, Real.sign_of_pos hp, abs_of_pos hp,
          Real.sign_of_neg hq, show |u - 1 / 4| = 1 / 4 - u by rw [abs_of_neg hq]; ring,
          show (u + 1 / 4) * 2 + 1 = A by simp only [A]; ring,
          show (1 / 4 - u) * 2 + 1 = B by simp only [B]; ring]
        have hAB_diff : A ^ 2 - B ^ 2 = 12 * u := by simp only [A, B]; ring
        field_simp [hA.ne', hB.ne']; nlinarith [hAB_diff]
      rw [hgap] at hneg_gap
      have hAB_val : A * B = 9 / 4 - 4 * u ^ 2 := by simp only [A, B]; ring
      have hAB_pos : 0 < A * B := mul_pos hA hB
      have hAB_lt : A * B < 9 / 4 := by nlinarith [sq_pos_of_pos hu_pos]
      have hAB2_lt : (A * B) ^ 2 < 81 / 16 := by nlinarith
      have hpos : 0 < (6 * u - u * (A * B) ^ 2) / (A * B) ^ 2 :=
        div_pos (by nlinarith) (by positivity)
      linarith

private lemma not_ae_eq_restrict_Icc_zero_one {f g : ℝ → ℝ} (hne : ∀ t, f t ≠ g t) :
    ¬ (f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] g) := by
  intro hae
  have hmeas : volume.restrict (Icc (0 : ℝ) 1) {t | f t ≠ g t} = 0 := ae_iff.mp hae
  have huniv : {t | f t ≠ g t} = Set.univ := Set.eq_univ_iff_forall.mpr hne
  rw [huniv, Measure.restrict_apply_univ, Real.volume_Icc] at hmeas
  simp at hmeas

/-! ### Boundary non-uniqueness witnesses at $m_0 = 1$ -/

/-- Boundary non-uniqueness at $m_0 = 1$ for the $N$-player Nash equilibrium (`N = 1`, `T = 1`,
`ε = 1 / 2`): modifying player `0`'s jump rate on the zero-probability locus `(x = false, y = +ε)`
preserves admissibility and Nash equilibrium status while violating a.e. equality on `[0, 1]`. -/
theorem counterexample_isNPlayerNash_boundary_nonunique :
    ∃ u₁ u₂ : Fin 1 → NPlayerControl 1,
      IsNPlayerNash 1 (1 / 2) 1 u₁ ∧
      IsNPlayerNash 1 (1 / 2) 1 u₂ ∧
      ¬ ((fun t ↦ u₁ 0 t (fun _ ↦ false) (fun _ ↦ true)) =ᵐ[volume.restrict (Icc 0 1)]
        (fun t ↦ u₂ 0 t (fun _ ↦ false) (fun _ ↦ true))) := by
  classical
  let v₀ : Fin 1 → NPlayerControl 1 :=
    fun _ t x y ↦ -1 + mfgValue 0 1 t (x 0) (localField (1 / 2) (y 0))
  have hv₀ : IsNPlayerHJBSolution 1 (1 / 2) v₀ := by
    rw [isNPlayerHJBSolution_iff]
    refine ⟨fun i x y ↦ continuousOn_const.add fun t ht ↦
        (hasDerivAt_mfgValue_hjb (m := 0) (T := 1) ht.2 (x 0)
          (localField (1 / 2) (y 0))).continuousAt.continuousWithinAt,
      fun t ht i x y ↦ ?_, fun i x y ↦ ?_⟩
    · have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hgrad : flipDiff (fun x' ↦ v₀ 0 t x' y) 0 x =
          twoStateFlipGrad (fun b' ↦ mfgValue 0 1 t b' (localField (1 / 2) (y 0))) (x 0) := by
        simp only [flipDiff_apply, twoStateFlipGrad_apply, v₀, flipState_apply, ↓reduceIte]
        ring
      have hd := ((hasDerivAt_mfgValue_hjb (m := 0) (T := 1) ht.2 (x 0)
        (localField (1 / 2) (y 0))).const_add (-1 : ℝ)).hasDerivWithinAt (s := Icc 0 1)
      refine hd.congr_deriv ?_
      simp only [nPlayerHJBDrift_apply, Fin.sum_univ_one, hgrad]
      ring
    · have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      simp only [v₀, mfgValue_terminal, zero_add, empMean_apply, Fin.sum_univ_one, Nat.cast_one,
        div_one]
      have hsq : boolSpin (x 0) ^ 2 = 1 := boolSpin_pow_two (x 0)
      rw [show -boolSpin (x 0) * (boolSpin (x 0) + localField (1 / 2) (y 0)) =
        -(boolSpin (x 0) ^ 2) - boolSpin (x 0) * localField (1 / 2) (y 0) by ring, hsq]
      ring
  let u₁ : Fin 1 → NPlayerControl 1 := nPlayerFeedbackOfValue v₀
  have hu₁_nash : IsNPlayerNash 1 (1 / 2) 1 u₁ :=
    isNPlayerNash_nPlayerFeedbackOfValue zero_le_one ⟨by norm_num, le_rfl⟩ hv₀
  have hu₁_adm : ∀ i, IsAdmissibleNControl 1 (u₁ i) := (isNPlayerNash_iff.mp hu₁_nash).1
  let u₂ : Fin 1 → NPlayerControl 1 :=
    fun i t x y ↦ if x = (fun _ ↦ false) ∧ y = (fun _ ↦ true) then u₁ i t x y + 1 else u₁ i t x y
  have hu₂_adm : ∀ i, IsAdmissibleNControl 1 (u₂ i) := fun i ↦ by
    have ha := isAdmissibleNControl_iff.mp (hu₁_adm i)
    rw [isAdmissibleNControl_iff]
    refine ⟨fun t ht x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · dsimp only [u₂]; split_ifs
      · linarith [ha.1 t ht x y]
      · exact ha.1 t ht x y
    · by_cases hxy : x = (fun _ ↦ false) ∧ y = (fun _ ↦ true)
      · have hfn : (fun t ↦ u₂ i t x y) = fun t ↦ u₁ i t x y + 1 := funext fun t ↦ by
          simp only [u₂, hxy, and_self, ↓reduceIte]
        rw [hfn]; exact (ha.2.1 x y).add aestronglyMeasurable_const
      · have hfn : (fun t ↦ u₂ i t x y) = fun t ↦ u₁ i t x y := funext fun t ↦ by
          simp only [u₂, hxy, ↓reduceIte]
        rw [hfn]; exact ha.2.1 x y
    · by_cases hxy : x = (fun _ ↦ false) ∧ y = (fun _ ↦ true)
      · have hfn : (fun t ↦ (u₂ i t x y) ^ 2) =
            fun t ↦ (u₁ i t x y) ^ 2 + 2 * u₁ i t x y + 1 := funext fun t ↦ by
          simp only [u₂, hxy, and_self, ↓reduceIte]; ring
        rw [hfn]
        exact ((ha.2.2 x y).add ((integrableOn_of_isAdmissibleNControl (hu₁_adm i) x y).const_mul
          2)).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
      · have hfn : (fun t ↦ (u₂ i t x y) ^ 2) = fun t ↦ (u₁ i t x y) ^ 2 := funext fun t ↦ by
          simp only [u₂, hxy, ↓reduceIte]
        rw [hfn]; exact ha.2.2 x y
  have hu₁_zero : ∀ t ∈ Icc (0 : ℝ) 1,
      u₁ 0 t (fun _ ↦ true) (fun _ ↦ true) = 0 := fun t ht ↦ by
    simp only [u₁, nPlayerFeedbackOfValue_apply, flipDiff_apply, v₀, flipState_apply, ↓reduceIte,
      Bool.not_true]
    have hgrad : (-1 + mfgValue 0 1 t false (localField (1 / 2) true)) -
          (-1 + mfgValue 0 1 t true (localField (1 / 2) true)) =
        twoStateFlipGrad (fun b' ↦ mfgValue 0 1 t b' (localField (1 / 2) true)) true := by
      simp [twoStateFlipGrad_apply]
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    rw [hgrad, twoStateFlipGrad_mfgValue, boolSpin_true, one_mul, localField_apply, boolSpin_true,
      mul_one, mfgZ_apply, negPart_apply, max_eq_right]
    rw [neg_nonpos]; positivity
  let p₀ : ℝ → (Fin 1 → Bool) → ℝ := fun _ x ↦ if x 0 then 1 else 0
  have hp₀_law : ∀ (u : Fin 1 → NPlayerControl 1),
      (∀ t ∈ Icc (0 : ℝ) 1, u 0 t (fun _ ↦ true) (fun _ ↦ true) = 0) →
      IsNPlayerStateLaw 1 1 u (fun _ ↦ true) p₀ := fun u hu0 ↦ by
    rw [isNPlayerStateLaw_iff]
    refine ⟨continuousOn_const, fun t ht x ↦ ?_⟩
    have hinit : initProductLaw (N := 1) 1 x = p₀ t x := by
      simp only [initProductLaw_apply, Fin.prod_univ_one, p₀]
      split_ifs <;> norm_num
    have hint : ∫ s in (0 : ℝ)..t, nPlayerForwardDrift u s (fun _ ↦ true) (p₀ s) x = 0 := by
      have hcongr : ∫ s in (0 : ℝ)..t, nPlayerForwardDrift u s (fun _ ↦ true) (p₀ s) x =
          ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        simp only [nPlayerForwardDrift_apply, Fin.sum_univ_one, p₀, flipState_apply, ↓reduceIte]
        cases hx0 : x 0
        · have hflip_eq : flipState x 0 = (fun _ ↦ true) := by
            ext k; fin_cases k; simp [flipState_apply, hx0]
          simp [hflip_eq, hu0 s hsI]
        · have hx_eq : x = (fun _ ↦ true) := by ext k; fin_cases k; exact hx0
          simp [hx_eq, hu0 s hsI]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hinit, hint, add_zero]
  have hp_u₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      nPlayerStateLaw 1 1 u₁ (fun _ ↦ true) t x = p₀ t x := fun t ht x ↦ by
    have hlaw := isNPlayerStateLaw_nPlayerStateLaw
      (existsUnique_isNPlayerStateLaw zero_le_one 1 hu₁_adm (fun _ ↦ true)).1
    exact congrFun ((existsUnique_isNPlayerStateLaw zero_le_one 1 hu₁_adm (fun _ ↦ true)).2
      _ _ hlaw (hp₀_law u₁ hu₁_zero) t ht) x
  have hu₂_zero : ∀ t ∈ Icc (0 : ℝ) 1, u₂ 0 t (fun _ ↦ true) (fun _ ↦ true) = 0 := fun t ht ↦ by
    have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ ↦ false) := by
      intro h; have := congrFun h 0; simp at this
    simp [u₂, hne, hu₁_zero t ht]
  have hp_u₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      nPlayerStateLaw 1 1 u₂ (fun _ ↦ true) t x = p₀ t x := fun t ht x ↦ by
    have hlaw := isNPlayerStateLaw_nPlayerStateLaw
      (existsUnique_isNPlayerStateLaw zero_le_one 1 hu₂_adm (fun _ ↦ true)).1
    exact congrFun ((existsUnique_isNPlayerStateLaw zero_le_one 1 hu₂_adm (fun _ ↦ true)).2
      _ _ hlaw (hp₀_law u₂ hu₂_zero) t ht) x
  have hcost_eq : nPlayerCost 1 (1 / 2) 1 0 u₂ = nPlayerCost 1 (1 / 2) 1 0 u₁ := by
    rw [nPlayerCost_def, nPlayerCost_def]; congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y = (fun _ ↦ true)
    · subst hy
      have hint_eq :
          ∫ t in (0 : ℝ)..1, ∑ x, nPlayerStateLaw 1 1 u₂ (fun _ ↦ true) t x *
              ((1 / 2 : ℝ) * (u₂ 0 t x (fun _ ↦ true)) ^ 2) =
            ∫ t in (0 : ℝ)..1, ∑ x, nPlayerStateLaw 1 1 u₁ (fun _ ↦ true) t x *
              ((1 / 2 : ℝ) * (u₁ 0 t x (fun _ ↦ true)) ^ 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [hp_u₂ t ht x, hp_u₁ t ht x]
        cases hx0 : x 0
        · simp [p₀, hx0]
        · have hne : x ≠ (fun _ ↦ false) := by
            intro h; have := congrFun h 0; simp [hx0] at this
          simp [u₂, hne]
      have hterm_eq :
          ∑ x, nPlayerStateLaw 1 1 u₂ (fun _ ↦ true) 1 x *
              (boolSpin (x 0) * (empMean x + localField (1 / 2) (true))) =
            ∑ x, nPlayerStateLaw 1 1 u₁ (fun _ ↦ true) 1 x *
              (boolSpin (x 0) * (empMean x + localField (1 / 2) (true))) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [hp_u₂ 1 (right_mem_Icc.mpr zero_le_one) x, hp_u₁ 1 (right_mem_Icc.mpr zero_le_one) x]
      rw [hint_eq, hterm_eq]
    · have hu_y : ∀ i t x, u₂ i t x y = u₁ i t x y := fun i t x ↦ by simp [u₂, hy]
      have hlaw₁ := isNPlayerStateLaw_nPlayerStateLaw
        (existsUnique_isNPlayerStateLaw zero_le_one 1 hu₁_adm y).1
      have hlaw₂ := isNPlayerStateLaw_nPlayerStateLaw
        (existsUnique_isNPlayerStateLaw zero_le_one 1 hu₂_adm y).1
      have hlaw_u₂_p₁ : IsNPlayerStateLaw 1 1 u₂ y (nPlayerStateLaw 1 1 u₁ y) := by
        rw [isNPlayerStateLaw_iff] at hlaw₁ ⊢
        refine ⟨hlaw₁.1, fun t ht x ↦ ?_⟩
        rw [hlaw₁.2 t ht x]; congr 1
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [nPlayerForwardDrift_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hu_y i s (flipState x i), hu_y i s x]
      have hp_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
          nPlayerStateLaw 1 1 u₂ y t x = nPlayerStateLaw 1 1 u₁ y t x := fun t ht x ↦
        congrFun ((existsUnique_isNPlayerStateLaw zero_le_one 1 hu₂_adm y).2
          _ _ hlaw₂ hlaw_u₂_p₁ t ht) x
      have hint_eq :
          ∫ t in (0 : ℝ)..1, ∑ x, nPlayerStateLaw 1 1 u₂ y t x * ((1 / 2 : ℝ) * (u₂ 0 t x y) ^ 2) =
            ∫ t in (0 : ℝ)..1,
              ∑ x, nPlayerStateLaw 1 1 u₁ y t x * ((1 / 2 : ℝ) * (u₁ 0 t x y) ^ 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        rw [hp_eq t ht x, hu_y 0 t x]
      have hterm_eq :
          ∑ x, nPlayerStateLaw 1 1 u₂ y 1 x *
              (boolSpin (x 0) * (empMean x + localField (1 / 2) (y 0))) =
            ∑ x, nPlayerStateLaw 1 1 u₁ y 1 x *
              (boolSpin (x 0) * (empMean x + localField (1 / 2) (y 0))) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [hp_eq 1 (right_mem_Icc.mpr zero_le_one) x]
      rw [hint_eq, hterm_eq]
  have hu₂_nash : IsNPlayerNash 1 (1 / 2) 1 u₂ := by
    rw [isNPlayerNash_iff]
    refine ⟨hu₂_adm, fun i β hβ ↦ ?_⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hupd : Function.update u₂ 0 β = Function.update u₁ 0 β := by
      ext j t x y
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      simp
    rw [hcost_eq, hupd]
    exact (isNPlayerNash_iff.mp hu₁_nash).2 0 β hβ
  refine ⟨u₁, u₂, hu₁_nash, hu₂_nash, not_ae_eq_restrict_Icc_zero_one fun t ↦ ?_⟩
  simp [u₂]

/-- Boundary non-uniqueness at $m_0 = 1$ for the representative-agent MFG optimal control
(`T = 1`, `ε = 1 / 2`, `m = 1`): modifying the control on the zero-occupancy locus
`(b = false, ySign = true)` preserves admissibility and the exact optimal cost `mfgCost` while
violating a.e. equality on `[0, 1]`. -/
theorem counterexample_mfgOptControl_boundary_nonunique :
    ∃ u : MFGControl, IsAdmissibleMFGControl 1 u ∧
      mfgCost 1 (1 / 2) 1 1 u = mfgCost 1 (1 / 2) 1 1 (mfgOptControl 1 1 (1 / 2)) ∧
      ¬ ((fun t ↦ u t false true) =ᵐ[volume.restrict (Icc 0 1)]
        (fun t ↦ mfgOptControl 1 1 (1 / 2) t false true)) := by
  let u₁ : MFGControl := mfgOptControl 1 1 (1 / 2)
  have hu₁ : IsAdmissibleMFGControl 1 u₁ := isAdmissibleMFGControl_mfgOptControl 1 1 (1 / 2)
  let u₂ : MFGControl :=
    fun t b ySign ↦ if b = false ∧ ySign = true then u₁ t b ySign + 1 else u₁ t b ySign
  have hu₂ : IsAdmissibleMFGControl 1 u₂ := by
    have ha := isAdmissibleMFGControl_iff.mp hu₁
    rw [isAdmissibleMFGControl_iff]
    refine ⟨fun t ht b ySign ↦ ?_, fun b ySign ↦ ?_, fun b ySign ↦ ?_⟩
    · dsimp only [u₂]; split_ifs
      · linarith [ha.1 t ht b ySign]
      · exact ha.1 t ht b ySign
    · by_cases hby : b = false ∧ ySign = true
      · have hfn : (fun t ↦ u₂ t b ySign) = fun t ↦ u₁ t b ySign + 1 := funext fun t ↦ by
          simp only [u₂, hby, and_self, ↓reduceIte]
        rw [hfn]; exact (ha.2.1 b ySign).add aestronglyMeasurable_const
      · have hfn : (fun t ↦ u₂ t b ySign) = fun t ↦ u₁ t b ySign := funext fun t ↦ by
          simp only [u₂, hby, ↓reduceIte]
        rw [hfn]; exact ha.2.1 b ySign
    · by_cases hby : b = false ∧ ySign = true
      · have hfn : (fun t ↦ (u₂ t b ySign) ^ 2) =
            fun t ↦ (u₁ t b ySign) ^ 2 + 2 * u₁ t b ySign + 1 := funext fun t ↦ by
          simp only [u₂, hby, and_self, ↓reduceIte]; ring
        rw [hfn]
        exact ((ha.2.2 b ySign).add ((integrableOn_of_isAdmissibleMFGControl hu₁ b
          ySign).const_mul 2)).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
      · have hfn : (fun t ↦ (u₂ t b ySign) ^ 2) = fun t ↦ (u₁ t b ySign) ^ 2 := funext fun t ↦ by
          simp only [u₂, hby, ↓reduceIte]
        rw [hfn]; exact ha.2.2 b ySign
  have hu₁_true : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ySign : Bool, u₁ t true ySign = 0 := fun t ht ySign ↦ by
    simp only [u₁, mfgOptControl_apply, twoStateFlipGrad_mfgValue, boolSpin_true, one_mul,
      mfgZ_apply, negPart_apply]
    refine max_eq_right (neg_nonpos.mpr ?_)
    have hy_ge : (1 / 2 : ℝ) ≤ 1 + localField (1 / 2) ySign := by
      cases ySign
      · simp only [localField_apply, boolSpin_false]; norm_num
      · simp only [localField_apply, boolSpin_true]; norm_num
    have hden_pos : 0 < |1 + localField (1 / 2) ySign| * (1 - t) + 1 := by
      nlinarith [abs_nonneg (1 + localField (1 / 2) ySign), sub_nonneg.mpr ht.2]
    exact div_nonneg (by linarith) hden_pos.le
  have htraj_const : ∀ (u : MFGControl), IsAdmissibleMFGControl 1 u →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ ySign : Bool, u t true ySign = 0) →
      ∀ ySign : Bool, ∀ t ∈ Icc (0 : ℝ) 1, mfgMeanTrajectory 1 1 u ySign t = 1 := by
    intro u hu hu0 ySign t ht
    have hsol : IsMFGMeanTrajectory 1 1 u ySign (fun _ ↦ 1) := by
      rw [isMFGMeanTrajectory_iff]
      refine ⟨continuousOn_const, fun r hr ↦ ?_⟩
      have hint : ∫ s in (0 : ℝ)..r,
          twoStateMasterDrift (1 : ℝ) (u s true ySign) (u s false ySign) = 0 := by
        have hcongr : ∫ s in (0 : ℝ)..r,
            twoStateMasterDrift (1 : ℝ) (u s true ySign) (u s false ySign) =
            ∫ _ in (0 : ℝ)..r, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hr.1] at hs
          simp [twoStateMasterDrift_def, hu0 s ⟨hs.1, hs.2.trans hr.2⟩ ySign]
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hint, add_zero]
    have huniq := (existsUnique_isMFGMeanTrajectory (m₀ := 1) zero_le_one hu ySign).2
    have hbase := isMFGMeanTrajectory_mfgMeanTrajectory
      (existsUnique_isMFGMeanTrajectory (m₀ := 1) zero_le_one hu ySign).1
    exact huniq _ _ hbase hsol t ht
  have hu₂_true : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ySign : Bool, u₂ t true ySign = 0 := fun t ht ySign ↦ by
    simp [u₂, hu₁_true t ht ySign]
  refine ⟨u₂, hu₂, ?_, not_ae_eq_restrict_Icc_zero_one fun t ↦ ?_⟩
  · rw [mfgCost_def, mfgCost_def]; congr 1
    refine Finset.sum_congr rfl fun ySign _ ↦ ?_
    have hint_eq :
        ∫ t in (0 : ℝ)..1, twoStateMean (mfgMeanTrajectory 1 1 u₂ ySign t)
            (fun b ↦ (1 / 2 : ℝ) * (u₂ t b ySign) ^ 2) =
          ∫ t in (0 : ℝ)..1, twoStateMean (mfgMeanTrajectory 1 1 u₁ ySign t)
            (fun b ↦ (1 / 2 : ℝ) * (u₁ t b ySign) ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rw [htraj_const u₂ hu₂ hu₂_true ySign t ht, htraj_const u₁ hu₁ hu₁_true ySign t ht,
        twoStateMean_one, twoStateMean_one]
      simp [u₂]
    rw [hint_eq, htraj_const u₂ hu₂ hu₂_true ySign 1 (right_mem_Icc.mpr zero_le_one),
      htraj_const u₁ hu₁ hu₁_true ySign 1 (right_mem_Icc.mpr zero_le_one)]
  · change u₂ t false true ≠ u₁ t false true
    simp only [u₂, and_self, ↓reduceIte]; linarith

/-! ### Additional standalone counterexamples for remaining `README.md#formalization-notes` items -/

/-- Counterexample for the time derivative of $V(t, 1, y)$ (line 290 of `arXiv:2107.06667v1`):
at $(m, T, t, x, y) = (0, 1, 0, +1, -1)$ (where $m + y = -1 < 0$), the exact derivative is
$\frac{1}{2}(z^-(t, y))^2 = 1/2$, whereas the printed line-290 formula omits the factor $1/2$ and
evaluates to $1$. -/
theorem counterexample_deriv_mfgValue_missing_half :
    HasDerivAt (fun s ↦ mfgValue 0 1 s true (-1)) (1 / 2) 0 ∧
      (2 * (0 + (-1 : ℝ)) / (|0 + (-1 : ℝ)| * (1 - 0) + 1)) ^ 2 ≠ 1 / 2 := by
  refine ⟨?_, by norm_num⟩
  have hd := hasDerivAt_mfgValue (m := 0) (T := 1) (t := 0) zero_le_one true (-1)
  have hval : (1 / 2 : ℝ) *
      (negPart (twoStateFlipGrad (fun b' ↦ mfgValue 0 1 0 b' (-1)) true)) ^ 2 = 1 / 2 := by
    rw [twoStateFlipGrad_mfgValue, boolSpin_true, one_mul, mfgZ_apply, negPart_apply]
    norm_num
  rwa [hval] at hd

/-- Counterexample for the denominator exponent in Appendix Fact 2 (line 793 of
`arXiv:2107.06667v1`): at $(m, \epsilon, T, m_0) = (1, 1/2, 1, 0)$, the exact derivative
$\partial_T F(1, 1/2, 1, 0)$ is $824/3375$, whereas the printed line-793 denominator $((1 + Tm)^3
- \epsilon^2 T^2)^3$ gives $824/29791 \ne 824/3375$. -/
theorem counterexample_fact2_denom_exponent :
    HasDerivAt (fun T' ↦ consistencyGap 1 (1 / 2) T' 0) (824 / 3375) 1 ∧
      2 * (1 - (0 : ℝ)) *
          (1 * (1 + 1 * 1) ^ 3 - 3 * (1 / 2) ^ 2 * 1 * (1 + 1 * 1) - (1 / 2) ^ 4 * 1 ^ 3) /
          ((1 + 1 * 1) ^ 3 - (1 / 2) ^ 2 * 1 ^ 2) ^ 3 ≠
        824 / 3375 := by
  refine ⟨?_, by norm_num⟩
  let f : ℝ → ℝ := fun T' ↦
    1 - 1 - (1 - 0) * ((1 + 1 * T') ^ 2 + (1 / 2) ^ 2 * T' ^ 2) /
      ((1 + 1 * T') ^ 2 - (1 / 2) ^ 2 * T' ^ 2) ^ 2
  have hd_lin : HasDerivAt (fun T' : ℝ ↦ 1 + 1 * T') 1 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).const_mul (1 : ℝ)).const_add (1 : ℝ)
  have hd_sq1 : HasDerivAt (fun T' : ℝ ↦ (1 + 1 * T') ^ 2) 4 1 :=
    (hd_lin.pow 2).congr_deriv (by norm_num)
  have hd_sq2 : HasDerivAt (fun T' : ℝ ↦ (1 / 2 : ℝ) ^ 2 * T' ^ 2) (1 / 2) 1 :=
    (((hasDerivAt_pow 2 (1 : ℝ)).const_mul ((1 / 2 : ℝ) ^ 2)).congr_deriv (by norm_num))
  have hd_num : HasDerivAt (fun T' : ℝ ↦ (1 - (0 : ℝ)) * ((1 + 1 * T') ^ 2 + (1 / 2) ^ 2 * T' ^ 2))
      (9 / 2) 1 :=
    ((hd_sq1.add hd_sq2).const_mul (1 - (0 : ℝ))).congr_deriv (by norm_num)
  have hd_base : HasDerivAt (fun T' : ℝ ↦ (1 + 1 * T') ^ 2 - (1 / 2) ^ 2 * T' ^ 2) (7 / 2) 1 :=
    (hd_sq1.sub hd_sq2).congr_deriv (by norm_num)
  have hd_den : HasDerivAt (fun T' : ℝ ↦ ((1 + 1 * T') ^ 2 - (1 / 2) ^ 2 * T' ^ 2) ^ 2)
      (105 / 4) 1 :=
    (hd_base.pow 2).congr_deriv (by norm_num)
  have hd_f : HasDerivAt f (824 / 3375) 1 :=
    ((hd_num.div hd_den (by norm_num)).const_sub ((1 : ℝ) - 1)).congr_deriv (by norm_num)
  refine hd_f.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)] with T' hT'
  rw [consistencyGap_eq_polarizedGapSmooth (by norm_num) hT' (by norm_num),
    polarizedGapSmooth_eq_rational (by norm_num) hT'.ne']

/-- Counterexample for the printed diagonal argument in Appendix Fact 3 (line 820 of
`arXiv:2107.06667v1`): at $m = 1/2 > \epsilon = 1/4$ with $m_0 = 0$, the diagonal limit
$\lim_{T \to +\infty} F(1/4, 1/4, T, 0) = 1/4$ differs from $1 - m = 1/2$. -/
theorem counterexample_fact3_self_limit :
    Tendsto (fun T ↦ consistencyGap (1 / 4) (1 / 4) T 0) atTop (𝓝 (1 / 4)) ∧
      (1 - (1 / 2 : ℝ) ≠ 1 / 4) := by
  refine ⟨?_, by norm_num⟩
  have h := tendsto_consistencyGap_self_atTop (ε := 1 / 4) (m₀ := 0) (by norm_num)
  rwa [show ((1 + (0 : ℝ) - 2 * (1 / 4)) / 2 : ℝ) = 1 / 4 by norm_num] at h

/-- Counterexample for the missing cube in equation `` (line 847 of
`arXiv:2107.06667v1`): at $(\epsilon, T, m_0) = (1/2, 1, 0)$, the right-hand derivative
$\partial_m^+ F(1/2, 1/2, 1, 0) = 1/8$, whereas the printed line-847 formula omits the cube in
the denominator $(2\epsilon T + 1)^3$ and evaluates to $7/2$. -/
theorem counterexample_dere_missing_cube :
    HasDerivWithinAt (fun m ↦ consistencyGap m (1 / 2) 1 0) (1 / 8) (Ici (1 / 2)) (1 / 2) ∧
      -1 + 2 * (1 - (0 : ℝ)) * 1 * ((1 / 2) * 1 + 1) *
          (4 * (1 / 2) ^ 2 * 1 ^ 2 + 2 * (1 / 2) * 1 + 1) / (2 * (1 / 2) * 1 + 1) ≠
        1 / 8 := by
  refine ⟨?_, by norm_num⟩
  have h := hasDerivWithinAt_consistencyGap_self (ε := 1 / 2) (T := 1) (m₀ := 0)
    (by norm_num) (by norm_num)
  rwa [show polarizedBoundarySlope (1 / 2) 1 0 = 1 / 8 by
    rw [polarizedBoundarySlope_apply]; norm_num] at h

/-- Counterexample for the missing cube in $G(\epsilon, m_0)$ (line 902 of `arXiv:2107.06667v1`):
at $\epsilon = 3/8$ and $m_0 = 0$ ($y = 2$), `polarizedBoundarySlope (3/8) (tStar (3/8) 0) 0 = 1/2`,
whereas the printed line-902 formula with denominator $2\epsilon y$ evaluates to $5$. -/
theorem counterexample_G_missing_cube :
    let y : ℝ := Real.sqrt ((1 - 0) / (1 + 0 - 2 * (3 / 8)))
    y = 2 ∧
      polarizedBoundarySlope (3 / 8) (tStar (3 / 8) 0) 0 = 1 / 2 ∧
      -1 + (1 - 0) * ((y ^ 2 - 1) * (y ^ 2 - y + 1)) / (2 * (3 / 8) * y) ≠ 1 / 2 := by
  intro y
  have hy : y = 2 := by
    simp only [y, show (1 - (0 : ℝ)) / (1 + 0 - 2 * (3 / 8)) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hslope : polarizedBoundarySlope (3 / 8) (tStar (3 / 8) 0) 0 = 1 / 2 := by
    have h := polarizedBoundarySlope_tStar_zero_eq (ε := 3 / 8) (by norm_num) (by norm_num)
    change polarizedBoundarySlope (3 / 8) (tStar (3 / 8) 0) 0 =
      (Real.sqrt (1 / (1 - 2 * (3 / 8))) - 1) ^ 2 / Real.sqrt (1 / (1 - 2 * (3 / 8))) at h
    rw [h, show Real.sqrt (1 / (1 - 2 * (3 / 8))) = y by simp only [y]; congr 1; ring, hy]
    norm_num
  refine ⟨hy, hslope, ?_⟩
  rw [hy]; norm_num

/-- Counterexample for the missing factor of $2$ in the inversion $\epsilon(y)$ (line 910 of
`arXiv:2107.06667v1`): at $\epsilon = 3/8$ and $m_0 = 0$ ($y = 2$), the printed expression
$((1 + m_0) y^2 - (1 - m_0)) / y^2$ evaluates to $3/4 \ne 3/8$. -/
theorem counterexample_prop1_eps_of_y_missing_two :
    let y : ℝ := Real.sqrt ((1 - 0) / (1 + 0 - 2 * (3 / 8)))
    ((1 + 0) * y ^ 2 - (1 - 0)) / y ^ 2 ≠ (3 / 8 : ℝ) := by
  intro y
  have hy : y = 2 := by
    simp only [y, show (1 - (0 : ℝ)) / (1 + 0 - 2 * (3 / 8)) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [hy]; norm_num

/-- Counterexample for the boundary evaluation of $V(m_0 / (4\epsilon), \epsilon, m_0)$
(line 1233 of `arXiv:2107.06667v1`, printing $e$ for $2$): at $\epsilon = 1/2$ and $m_0 = 1/8$,
`unpolarizedAuxV ((1/8)/(4*(1/2))) (1/2) (1/8) = -19/64`, whereas the printed expression with
$\exp(1)$ is strictly smaller. -/
theorem counterexample_lemmaA1_boundary_e :
    unpolarizedAuxV ((1 / 8) / (4 * (1 / 2))) (1 / 2) (1 / 8) = -19 / 64 ∧
      (1 / 8 : ℝ) * (1 + 1 / 8) / (2 * (1 / 2)) +
          (1 + 1 / 8) * Real.sqrt ((1 / 8) / (1 / 2)) -
          (1 / 2) * (1 + Real.exp 1 * Real.sqrt ((1 / 8) / (1 / 2))) <
        unpolarizedAuxV ((1 / 8) / (4 * (1 / 2))) (1 / 2) (1 / 8) := by
  have hsqrt : Real.sqrt ((1 / 8 : ℝ) / (1 / 2)) = 1 / 2 := by
    rw [show (1 / 8 : ℝ) / (1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexact : unpolarizedAuxV ((1 / 8) / (4 * (1 / 2))) (1 / 2) (1 / 8) = -19 / 64 := by
    rw [unpolarizedAuxV_boundary_eq (by norm_num) (by norm_num), hsqrt]; norm_num
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  refine ⟨hexact, ?_⟩
  rw [hexact, hsqrt]; linarith

/-- Counterexample for $\frac{dV}{d\epsilon}(s, \epsilon, m_0)$ in Lemma A.1 (line 1261 of
`arXiv:2107.06667v1`, printing $4s$ in place of $2s$): at $(s, \epsilon, m_0) = (1, 1/4, 1/8)$,
the exact derivative is $-225/16$, whereas the printed line-1261 expression evaluates to
$-289/16$. -/
theorem counterexample_lemmaA1_dVdEps_4s :
    HasDerivAt (fun e ↦ unpolarizedAuxV 1 e (1 / 8)) (-225 / 16) (1 / 4) ∧
      -(1 / (8 * (1 / 4))) *
          ((1 / 8 : ℝ) * (2 * (1 / 8) / (1 / 4)) ^ (1 / 3 : ℝ) * (1 : ℝ) ^ (2 / 3 : ℝ) +
            4 * (1 / 4) * (1 + Real.sqrt 1) ^ 2 *
              (2 + 4 * Real.sqrt 1 + 4 * 1 -
                (2 * (1 / 8) / (1 / 4)) ^ (2 / 3 : ℝ) * (1 : ℝ) ^ (1 / 3 : ℝ))) ≠
        -225 / 16 := by
  refine ⟨?_, ?_⟩
  · have hd_u : HasDerivAt (fun e : ℝ ↦ 1 / (4 * e)) (-4) (1 / 4) := by
      have h4e : HasDerivAt (fun e : ℝ ↦ 4 * e) 4 (1 / 4) := by
        simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_mul (4 : ℝ)
      have hinv : HasDerivAt (fun e : ℝ ↦ (4 * e)⁻¹) (-4) (1 / 4) :=
        (h4e.inv (by norm_num)).congr_deriv (by norm_num)
      simpa [one_div] using hinv
    have hd_rpow (p : ℝ) :
        HasDerivAt (fun e : ℝ ↦ (1 / (4 * e)) ^ p) (-4 * p) (1 / 4) := by
      have hval1 : (1 : ℝ) / (4 * (1 / 4 : ℝ)) = 1 := by norm_num
      have houter :
          HasDerivAt (fun x : ℝ ↦ x ^ p) (p * ((1 : ℝ) / (4 * (1 / 4 : ℝ))) ^ (p - 1))
            ((1 : ℝ) / (4 * (1 / 4 : ℝ))) := by
        rw [hval1]; exact Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
      refine (houter.comp (1 / 4 : ℝ) hd_u).congr_deriv ?_
      rw [hval1, Real.one_rpow]; ring
    have h1 : HasDerivAt (fun e : ℝ ↦ 4 + (3 / 64 : ℝ) * (1 / (4 * e)) ^ (1 / 3 : ℝ))
        (-1 / 16) (1 / 4) :=
      (((hd_rpow (1 / 3)).const_mul (3 / 64 : ℝ)).const_add (4 : ℝ)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun e : ℝ ↦ -16 * e + 6 * (e * (1 / (4 * e)) ^ (2 / 3 : ℝ)))
        (-14) (1 / 4) := by
      have hlin : HasDerivAt (fun e : ℝ ↦ -16 * e) (-16) (1 / 4) := by
        simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_mul (-16 : ℝ)
      have hprod : HasDerivAt (fun e : ℝ ↦ 6 * (e * (1 / (4 * e)) ^ (2 / 3 : ℝ))) 2 (1 / 4) :=
        (((hasDerivAt_id (1 / 4 : ℝ)).mul (hd_rpow (2 / 3))).const_mul (6 : ℝ)).congr_deriv (by
          rw [show (1 : ℝ) / (4 * (1 / 4 : ℝ)) = 1 by norm_num, Real.one_rpow]; norm_num)
      exact (hlin.add hprod).congr_deriv (by norm_num)
    have hfn : (fun e ↦ unpolarizedAuxV 1 e (1 / 8)) = fun e ↦
        (4 + (3 / 64 : ℝ) * (1 / (4 * e)) ^ (1 / 3 : ℝ)) +
          (-16 * e + 6 * (e * (1 / (4 * e)) ^ (2 / 3 : ℝ))) := by
      ext e; rw [unpolarizedAuxV_def, Real.sqrt_one]; ring
    rw [hfn]
    exact (h1.add h2).congr_deriv (by norm_num)
  · rw [Real.sqrt_one, show (2 * (1 / 8 : ℝ) / (1 / 4) : ℝ) = 1 by norm_num, Real.one_rpow]
    norm_num

/-- Counterexample for the Section 4 shorthand omissions in `\gamma^+, \delta^+, \gamma^-,
\delta^-` (lines 587–590) and `` (lines 615–618 of `arXiv:2107.06667v1`): at
`N = 1`, `x = ![true, false]`, `y = ![false, true]`, dropping the player-`i` field shifts changes
the transition rate from `0` to `2` and the HJB drift increment from `0` to `1`. -/
theorem counterexample_sec4_printed_rates_shorthand :
    let x : Fin 2 → Bool := ![true, false]
    let y : Fin 2 → Bool := ![false, true]
    let β : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ := fun _ _ _ nP _ nE ↦ (nP : ℝ) + (nE : ℝ)
    let V : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ :=
      fun _ b yS nP _ _ ↦ (if yS then (nP : ℝ) else 0) + (if b then 0 else 1)
    symmNPlayerControl (N := 1) β 1 0 x y = 0 ∧
      rateGammaPlus β 0 (x 0) (y 0) (oppCountPlus 0 x y) (oppCountMinus 0 x y) (oppCountEps 0 y) =
        0 ∧
      ((oppCountEps 0 y - oppCountPlus 0 x y : ℕ) : ℝ) *
          β 0 false true (oppCountPlus 0 x y + if x 0 then 1 else 0) (oppCountMinus 0 x y)
            (oppCountEps 0 y) ≠
        0 ∧
      nPlayerHJBDrift (fun j x' y' ↦ liftReducedValue V j 0 x' y') 0 x y = 0 ∧
      rateGammaPlus (reducedOptFeedback V) 0 (x 0) (y 0)
          (oppCountPlus 0 x y) (oppCountMinus 0 x y) (oppCountEps 0 y) *
          (V 0 (x 0) true (oppCountPlus 0 x y + 1) (oppCountMinus 0 x y) (oppCountEps 0 y) -
            V 0 (x 0) true (oppCountPlus 0 x y) (oppCountMinus 0 x y) (oppCountEps 0 y)) ≠
        0 := by
  intro x y β V
  have hp0 : oppCountPlus 0 x y = 0 := by rw [oppCountPlus_apply]; decide
  have hm0 : oppCountMinus 0 x y = 0 := by rw [oppCountMinus_apply]; decide
  have he0 : oppCountEps 0 y = 1 := by rw [oppCountEps_apply]; decide
  have hp1 : oppCountPlus 1 x y = 0 := by rw [oppCountPlus_apply]; decide
  have hm1 : oppCountMinus 1 x y = 1 := by rw [oppCountMinus_apply]; decide
  have he1 : oppCountEps 1 y = 0 := by rw [oppCountEps_apply]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [symmNPlayerControl_apply, hp1, he1]; simp [β, x, y]
  · rw [rateGammaPlus_apply, hp0, hm0, he0]; simp [β, x, y]
  · rw [hp0, he0]; simp [β, x]
  · rw [nPlayerHJBDrift_liftReducedValue, reducedHJBDrift_apply, hp0, hm0, he0]
    simp [x, y, V, reducedOptFeedback_apply, rateGammaPlus_apply, rateDeltaPlus_apply,
      rateGammaMinus_apply, rateDeltaMinus_apply, negPart_apply]
  · rw [rateGammaPlus_apply, hp0, hm0, he0]
    simp [x, y, V, reducedOptFeedback_apply, negPart_apply]

/-- Counterexample for the omitted $+ y$ term in the Section 4 reduced HJB terminal condition
(line 606 of `arXiv:2107.06667v1`): at `N = 0`, `T = 0`, `ε = 1 / 2`, every solution `V` of
`IsReducedHJBSolution 0 0 (1 / 2) V` satisfies `V 0 true true 0 0 0 = -3 / 2`, whereas the
printed line-606 expression omitting `+ y` evaluates to `-1`. -/
theorem counterexample_sec4_terminal_missing_y :
    (∃ V, IsReducedHJBSolution 0 0 (1 / 2) V) ∧
      (∀ V, IsReducedHJBSolution 0 0 (1 / 2) V → V 0 true true 0 0 0 = -3 / 2) ∧
      -boolSpin true * (2 * (((0 + 0 + 1 : ℕ) : ℝ) / (0 + 1 : ℝ)) - 1) ≠ -3 / 2 := by
  refine ⟨exists_isReducedHJBSolution 0 le_rfl (by norm_num), fun V hV ↦ ?_, by
    simp [boolSpin_true]; norm_num⟩
  have hterm := (isReducedHJBSolution_iff.mp hV).2.2 true true 0 0 0 (by simp)
  rw [hterm, boolSpin_true, localField_apply, boolSpin_true]
  norm_num

/-- Counterexample for the Section 4.1 sufficient-statistics jump rate index shift (lines
633–634 of `arXiv:2107.06667v1`): passing `totEps y` instead of `totEps y - 1` to `α` at
`N = 1`, `x = ![false, true]`, `y = ![true, false]` yields rate `1 ≠ 0` against the exact
lumped generator value `0`. -/
theorem counterexample_sec4_suffStat_nEps_shift :
    let x : Fin 2 → Bool := ![false, true]
    let y : Fin 2 → Bool := ![true, false]
    let α : ℝ → Bool → Bool → ℕ → ℕ → ℕ → ℝ := fun _ _ _ _ _ nE ↦ (nE : ℝ)
    let g : ℕ → ℕ → ℝ := fun nP _ ↦ (nP : ℝ)
    nPlayerGenerator (symmNPlayerControl α) 0 y (fun x' ↦ g (totPlus x' y) (totMinus x' y)) x = 0 ∧
      ((totEps y - totPlus x y : ℕ) : ℝ) *
          α 0 false true (totPlus x y) (totMinus x y) (totEps y) *
          (g (totPlus x y + 1) (totMinus x y) - g (totPlus x y) (totMinus x y)) ≠
        0 := by
  intro x y α g
  have htp : totPlus x y = 0 := by rw [totPlus_apply]; decide
  have htm : totMinus x y = 1 := by rw [totMinus_apply]; decide
  have hte : totEps y = 1 := by rw [totEps_apply]; decide
  refine ⟨?_, ?_⟩
  · rw [nPlayerGenerator_symmNPlayerControl_totCounts, suffStatGenerator_apply, htp, htm, hte]
    simp [α, g]
  · rw [htp, hte]; simp [α, g]

/-- Counterexample for the repeated $J^{(-\epsilon)}$ summand in total equilibrium cost (line
695 of `arXiv:2107.06667v1`): at $(m, \epsilon, T, m_0) = (1/2, 1/2, 1, 1/4)$,
$\frac{1}{2} J^{(-\epsilon)} + \frac{1}{2} J^{(-\epsilon)} = 0 \ne -5/16 = J(1/2)$. -/
theorem counterexample_totalEqCost_printed_double_underdog :
    (1 / 2 : ℝ) * underdogCost (1 / 2) (1 / 2) 1 (1 / 4) +
        (1 / 2 : ℝ) * underdogCost (1 / 2) (1 / 2) 1 (1 / 4) ≠
      totalEqCost (1 / 2) (1 / 2) 1 (1 / 4) := by
  rw [totalEqCost_def, underdogCost_of_le le_rfl, favoriteCost_of_neg_le (by norm_num)]
  norm_num

end Papers.arxiv_2107_06667
