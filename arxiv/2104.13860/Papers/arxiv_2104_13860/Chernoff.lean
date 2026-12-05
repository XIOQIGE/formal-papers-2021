module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Chernoff
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# McDiarmid–Chernoff concentration bounds (Section 4)

This module proves Theorem `thm_chernoff` (McDiarmid 1998, Theorem 2.3; `main.tex:516-529`) and
Corollary `cor_chernoff` (`main.tex:534-552`) unconditionally under standard Lean axioms, both for
general probability spaces (`MeasureTheory`/`ProbabilityTheory`) and for finite product `PMF`
distributions (`Cslib.Probability.PMF.pi`) used in `TechnicalLemma.lean`.

## Main results

* `Papers.arxiv_2104_13860.chernoff_exponent_le`: the elementary inequality
  $\varepsilon - (1 + \varepsilon)\log(1 + \varepsilon) \le -\varepsilon^2 / (2(1 + \varepsilon/3))$
  for all $\varepsilon \ge 0$.
* `Papers.arxiv_2104_13860.cor_chernoff_upper`,
  `Papers.arxiv_2104_13860.cor_chernoff_lower`,
  `Papers.arxiv_2104_13860.cor_chernoff`: Corollary `cor_chernoff` (`main.tex:534-552`).
* `Papers.arxiv_2104_13860.thm_chernoff`: Theorem `thm_chernoff` (`main.tex:516-529`).
* `Papers.arxiv_2104_13860.cor_chernoff_pmf_upper`,
  `Papers.arxiv_2104_13860.cor_chernoff_pmf_lower`: finite-product `PMF` specializations.
-/

public section

namespace Papers.arxiv_2104_13860

open MeasureTheory ProbabilityTheory

/-! ### Elementary analytic bound for McDiarmid's upper tail -/

/-- For all `ε ≥ 0`,
`ε - (1 + ε) * log (1 + ε) ≤ -(ε ^ 2 / (2 * (1 + ε / 3)))`. -/
theorem chernoff_exponent_le {ε : ℝ} (hε : 0 ≤ ε) :
    ε - (1 + ε) * Real.log (1 + ε) ≤ -(ε ^ 2 / (2 * (1 + ε / 3))) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - (3 * x * (6 + x)) / (2 * (3 + x) ^ 2)
  let f : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x - (3 * x ^ 2) / (6 + 2 * x)
  have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (1 / (1 + x) - 27 / (3 + x) ^ 3) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h3 : 3 + x ≠ 0 := by linarith
    have hd_log : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1
    have hd_num : HasDerivAt (fun t => 3 * t * (6 + t)) (3 * (6 + x) + 3 * x * 1) x := by
      have ha : HasDerivAt (fun t => 3 * t) 3 x := by
        simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
      have hb : HasDerivAt (fun t => 6 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (6 : ℝ)
      exact ha.mul hb
    have hd_den : HasDerivAt (fun t => 2 * (3 + t) ^ 2) (2 * (2 * (3 + x) ^ 1 * 1)) x := by
      have hc : HasDerivAt (fun t => (3 + t) ^ 2) (2 * (3 + x) ^ 1 * 1) x :=
        ((hasDerivAt_id x).const_add (3 : ℝ)).pow 2
      exact hc.const_mul 2
    have hden_ne : 2 * (3 + x) ^ 2 ≠ 0 := by positivity
    have hd_quot := hd_num.div hd_den hden_ne
    have hsimp : ((3 * (6 + x) + 3 * x * 1) * (2 * (3 + x) ^ 2) -
        3 * x * (6 + x) * (2 * (2 * (3 + x) ^ 1 * 1))) / (2 * (3 + x) ^ 2) ^ 2 =
        27 / (3 + x) ^ 3 := by
      field_simp
      ring
    rw [hsimp] at hd_quot
    exact hd_log.sub hd_quot
  have hg_nonneg : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ g x := by
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := interior_subset hx
        rw [(hg_deriv x hx0).deriv]
        have hpos1 : 0 < 1 + x := by linarith
        have hpos3 : 0 < (3 + x) ^ 3 := by positivity
        rw [sub_nonneg, div_le_div_iff₀ hpos3 hpos1]
        nlinarith [sq_nonneg x]
    intro x hx
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have hf_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f (g x) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have h1 : 1 + x ≠ 0 := by linarith
    have h6 : 6 + 2 * x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t => (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x := by
      have ha : HasDerivAt (fun t => 1 + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add (1 : ℝ)
      have hb : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
        simpa using ((hasDerivAt_id x).const_add 1).log h1
      exact ha.mul hb
    have hd2 : HasDerivAt (fun t => (1 + t) * Real.log (1 + t) - t)
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1) x :=
      hd1.sub (hasDerivAt_id x)
    have hd_num : HasDerivAt (fun t => 3 * t ^ 2) (3 * (2 * x ^ 1)) x :=
      ((hasDerivAt_pow 2 x)).const_mul 3
    have hd_den : HasDerivAt (fun t => 6 + 2 * t) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_add 6
    have hd_q := hd_num.div hd_den h6
    have hd_sub := hd2.sub hd_q
    have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 -
        (3 * (2 * x ^ 1) * (6 + 2 * x) - 3 * x ^ 2 * 2) / (6 + 2 * x) ^ 2 = g x := by
      dsimp only [g]
      have h3 : 3 + x ≠ 0 := by linarith
      field_simp
      ring
    rwa [hval] at hd_sub
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hf_deriv x hx0).deriv]
      exact hg_nonneg x hx0
  have hf0 : f 0 = 0 := by simp [f]
  have hfε : 0 ≤ f ε := hf0 ▸ hf_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hε hε
  dsimp only [f] at hfε
  have hrew : 3 * ε ^ 2 / (6 + 2 * ε) = ε ^ 2 / (2 * (1 + ε / 3)) := by
    have hpos : 0 < 1 + ε / 3 := by linarith
    have hpos2 : 0 < 6 + 2 * ε := by linarith
    field_simp
    ring
  linarith

/-! ### General probability-space Chernoff bounds -/

section GeneralSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ι : Type*} [Fintype ι]

private theorem exp_mul_le_chord {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Real.exp (t * s) ≤ 1 + s * (Real.exp t - 1) := by
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr hs.2) hs.1
    (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm s t] at h
  linarith

private theorem integrable_of_mem_Icc {X : Ω → ℝ} (hmeas : Measurable X)
    (hbdd : ∀ ω, X ω ∈ Set.Icc (0 : ℝ) 1) : Integrable X P := by
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hbdd ω).1]
  exact (hbdd ω).2

private theorem integrable_exp_mul_sum {X : ι → Ω → ℝ} (hmeas : ∀ i, Measurable (X i))
    (hbdd : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * ∑ i, X i ω)) P := by
  have hmeas_sum : Measurable (fun ω => Real.exp (t * ∑ i, X i ω)) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ => hmeas i))
  refine Integrable.of_bound hmeas_sum.aestronglyMeasurable
    (Real.exp (|t| * (Fintype.card ι : ℝ))) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hsum_nn : 0 ≤ ∑ i, X i ω := Finset.sum_nonneg fun i _ => (hbdd i ω).1
  have hsum_le : ∑ i, X i ω ≤ Fintype.card ι := by
    calc ∑ i, X i ω ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hbdd i ω).2
      _ = Fintype.card ι := by simp
  calc t * ∑ i, X i ω ≤ |t| * ∑ i, X i ω :=
        mul_le_mul_of_nonneg_right (le_abs_self t) hsum_nn
    _ ≤ |t| * (Fintype.card ι : ℝ) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg t)

private theorem mgf_sum_le_exp {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) (hbdd : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    mgf (fun ω => ∑ i, X i ω) P t ≤
      Real.exp ((∫ ω, (∑ i, X i ω) ∂P) * (Real.exp t - 1)) := by
  have hcoord : ∀ i, mgf (X i) P t ≤ Real.exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by
    intro i
    have hintX : Integrable (X i) P := integrable_of_mem_Icc (hmeas i) (hbdd i)
    have hintExp : Integrable (fun ω => Real.exp (t * X i ω)) P := by
      have hm : Measurable (fun ω => Real.exp (t * X i ω)) :=
        Real.continuous_exp.measurable.comp ((measurable_const (a := t)).mul (hmeas i))
      refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp |t|)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc t * X i ω ≤ |t| * X i ω := mul_le_mul_of_nonneg_right (le_abs_self t) (hbdd i ω).1
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (hbdd i ω).2 (abs_nonneg t)
        _ = |t| := mul_one _
    have hintChord : Integrable (fun ω => 1 + X i ω * (Real.exp t - 1)) P :=
      (integrable_const (1 : ℝ)).add (hintX.mul_const _)
    calc mgf (X i) P t = ∫ ω, Real.exp (t * X i ω) ∂P := rfl
      _ ≤ ∫ ω, (1 + X i ω * (Real.exp t - 1)) ∂P :=
          integral_mono hintExp hintChord fun ω => exp_mul_le_chord (hbdd i ω) t
      _ = 1 + (∫ ω, X i ω ∂P) * (Real.exp t - 1) := by
          rw [integral_add (integrable_const _) (hintX.mul_const _), integral_const,
            probReal_univ, one_smul, integral_mul_const]
      _ ≤ Real.exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1)) := by
          linarith [Real.add_one_le_exp ((∫ ω, X i ω ∂P) * (Real.exp t - 1))]
  have hfun : (fun ω => ∑ i, X i ω) = ∑ i, X i := by
    funext ω
    simp [Finset.sum_apply]
  have hint_all : ∀ i ∈ (Finset.univ : Finset ι), Integrable (X i) P := fun i _ =>
    integrable_of_mem_Icc (hmeas i) (hbdd i)
  have hsum_int : ∫ ω, (∑ i, X i ω) ∂P = ∑ i, ∫ ω, X i ω ∂P :=
    integral_finsetSum Finset.univ hint_all
  rw [hsum_int, hfun, hindep.mgf_sum hmeas, Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) (fun i _ => hcoord i)

/-- **Corollary `cor_chernoff` (1) (`main.tex:538-541`)**: upper tail under an upper bound
`μBar ≥ E[∑ X_i]`. -/
theorem cor_chernoff_upper {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) (hbdd : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {ε μBar : ℝ} (hε : 0 < ε) (hμ : ∫ ω, (∑ i, X i ω) ∂P ≤ μBar) :
    P.real {ω | (1 + ε) * μBar ≤ ∑ i, X i ω} ≤
      Real.exp (-(ε ^ 2 * μBar / (2 * (1 + ε / 3)))) := by
  have hmean_nn : 0 ≤ ∫ ω, (∑ i, X i ω) ∂P :=
    integral_nonneg fun ω => Finset.sum_nonneg fun i _ => (hbdd i ω).1
  have hμ_nn : 0 ≤ μBar := hmean_nn.trans hμ
  let t : ℝ := Real.log (1 + ε)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have h1ε : 0 < 1 + ε := by linarith
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ i, X i ω)
    ((1 + ε) * μBar) ht (integrable_exp_mul_sum hmeas hbdd t)
  have hmgf := mgf_sum_le_exp hindep hmeas hbdd t
  have hbound : P.real {ω | (1 + ε) * μBar ≤ ∑ i, X i ω} ≤
      Real.exp (μBar * (ε - (1 + ε) * Real.log (1 + ε))) := by
    calc P.real {ω | (1 + ε) * μBar ≤ ∑ i, X i ω}
        ≤ Real.exp (-t * ((1 + ε) * μBar)) * mgf (fun ω => ∑ i, X i ω) P t := hmarkov
      _ ≤ Real.exp (-t * ((1 + ε) * μBar)) *
            Real.exp ((∫ ω, (∑ i, X i ω) ∂P) * (Real.exp t - 1)) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (-t * ((1 + ε) * μBar) + (∫ ω, (∑ i, X i ω) ∂P) * (Real.exp t - 1)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (μBar * (ε - (1 + ε) * Real.log (1 + ε))) := by
          refine Real.exp_le_exp.mpr ?_
          have hexpt : Real.exp t - 1 = ε := by
            dsimp only [t]
            rw [Real.exp_log h1ε]
            ring
          rw [hexpt]
          have hmul : (∫ ω, (∑ i, X i ω) ∂P) * ε ≤ μBar * ε :=
            mul_le_mul_of_nonneg_right hμ hε.le
          dsimp only [t]
          linarith
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hexp := chernoff_exponent_le hε.le
  calc μBar * (ε - (1 + ε) * Real.log (1 + ε))
      ≤ μBar * -(ε ^ 2 / (2 * (1 + ε / 3))) := mul_le_mul_of_nonneg_left hexp hμ_nn
    _ = -(ε ^ 2 * μBar / (2 * (1 + ε / 3))) := by ring

/-- **Corollary `cor_chernoff` (2) (`main.tex:542-545`)**: lower tail under a lower bound
`μBar ≤ E[∑ X_i]`. -/
theorem cor_chernoff_lower {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) (hbdd : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {ε μBar : ℝ} (hε : 0 < ε) (hμ : μBar ≤ ∫ ω, (∑ i, X i ω) ∂P) :
    P.real {ω | ∑ i, X i ω ≤ (1 - ε) * μBar} ≤
      Real.exp (-(ε ^ 2 * μBar / 2)) := by
  rcases lt_or_ge μBar 0 with hμ_neg | hμ_nn
  · calc P.real {ω | ∑ i, X i ω ≤ (1 - ε) * μBar}
        ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
      _ ≤ Real.exp (-(ε ^ 2 * μBar / 2)) := by
          apply Real.one_le_exp
          have : ε ^ 2 * μBar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) hμ_neg.le
          linarith
  · have ht : -ε ≤ 0 := by linarith
    have hmarkov := measure_le_le_exp_mul_mgf (μ := P) (X := fun ω => ∑ i, X i ω)
      ((1 - ε) * μBar) ht (integrable_exp_mul_sum hmeas hbdd (-ε))
    have hmgf := mgf_sum_le_exp hindep hmeas hbdd (-ε)
    have hexp_np : Real.exp (-ε) - 1 ≤ 0 := sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
    have hquad : Real.exp (-ε) ≤ 1 - ε + ε ^ 2 / 2 := Real.exp_neg_le_one_sub_add_sq_div_two hε.le
    calc P.real {ω | ∑ i, X i ω ≤ (1 - ε) * μBar}
        ≤ Real.exp (-(-ε) * ((1 - ε) * μBar)) * mgf (fun ω => ∑ i, X i ω) P (-ε) := hmarkov
      _ ≤ Real.exp (-(-ε) * ((1 - ε) * μBar)) *
            Real.exp ((∫ ω, (∑ i, X i ω) ∂P) * (Real.exp (-ε) - 1)) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (-(-ε) * ((1 - ε) * μBar) +
            (∫ ω, (∑ i, X i ω) ∂P) * (Real.exp (-ε) - 1)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(ε ^ 2 * μBar / 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (∫ ω, (∑ i, X i ω) ∂P) * (Real.exp (-ε) - 1) ≤
              μBar * (Real.exp (-ε) - 1) := mul_le_mul_of_nonpos_right hμ hexp_np
          have h2 : μBar * (Real.exp (-ε) - 1) ≤ μBar * (-ε + ε ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hμ_nn
          linarith

/-- **Corollary `cor_chernoff` (`main.tex:534-547`)**: both upper and lower multiplicative
Chernoff tails for independent `[0, 1]`-valued random variables using upper/lower mean bounds. -/
theorem cor_chernoff {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) (hbdd : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    (∀ ε μBar : ℝ, 0 < ε → ∫ ω, (∑ i, X i ω) ∂P ≤ μBar →
      P.real {ω | (1 + ε) * μBar ≤ ∑ i, X i ω} ≤
        Real.exp (-(ε ^ 2 * μBar / (2 * (1 + ε / 3))))) ∧
    (∀ ε μBar : ℝ, 0 < ε → μBar ≤ ∫ ω, (∑ i, X i ω) ∂P →
      P.real {ω | ∑ i, X i ω ≤ (1 - ε) * μBar} ≤
        Real.exp (-(ε ^ 2 * μBar / 2))) :=
  ⟨fun _ _ hε hμ => cor_chernoff_upper hindep hmeas hbdd hε hμ,
   fun _ _ hε hμ => cor_chernoff_lower hindep hmeas hbdd hε hμ⟩

/-- **Theorem `thm_chernoff` (McDiarmid 1998, Theorem 2.3; `main.tex:516-529`)**:
for independent `[0, 1]`-valued random variables with sum `X` and mean `μ = E[X]`,
both upper and lower multiplicative Chernoff tails hold. -/
theorem thm_chernoff {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hmeas : ∀ i, Measurable (X i)) (hbdd : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) :
    let μ := ∫ ω, (∑ i, X i ω) ∂P
    (∀ ε : ℝ, 0 < ε →
      P.real {ω | (1 + ε) * μ ≤ ∑ i, X i ω} ≤
        Real.exp (-(ε ^ 2 * μ / (2 * (1 + ε / 3))))) ∧
    (∀ ε : ℝ, 0 < ε →
      P.real {ω | ∑ i, X i ω ≤ (1 - ε) * μ} ≤
        Real.exp (-(ε ^ 2 * μ / 2))) :=
  ⟨fun _ hε => cor_chernoff_upper hindep hmeas hbdd hε le_rfl,
   fun _ hε => cor_chernoff_lower hindep hmeas hbdd hε le_rfl⟩

end GeneralSpace

/-! ### Finite-product `PMF` specializations (reusing `CslibFrontier.Probability.Chernoff`) -/

section PMFSpecialization

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Upper-tail McDiarmid–Chernoff bound for a finite product `PMF` distribution. -/
theorem cor_chernoff_pmf_upper (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1)
    {μ δ : ℝ} (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ) (hδ : 0 ≤ δ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {outcome | (1 + δ) * μ ≤ ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / (2 * (1 + δ / 3)))) := by
  have hmean_nn : 0 ≤ ∑ i, ∑ a, (p i a).toReal * score i a := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => ?_
    by_cases ha : a ∈ (p i).support
    · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
    · rw [(PMF.apply_eq_zero_iff (p i) a).mpr ha, ENNReal.toReal_zero, zero_mul]
  have hμ_nn : 0 ≤ μ := hmean_nn.trans hμ
  refine (Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log p score hscore hμ hδ).trans
    (Real.exp_le_exp.mpr ?_)
  calc μ * (δ - (1 + δ) * Real.log (1 + δ))
      ≤ μ * -(δ ^ 2 / (2 * (1 + δ / 3))) :=
        mul_le_mul_of_nonneg_left (chernoff_exponent_le hδ) hμ_nn
    _ = -(δ ^ 2 * μ / (2 * (1 + δ / 3))) := by ring

/-- Lower-tail McDiarmid–Chernoff bound for a finite product `PMF` distribution. -/
theorem cor_chernoff_pmf_lower (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1)
    {μ δ : ℝ} (hμ : μ ≤ ∑ i, ∑ a, (p i a).toReal * score i a) (hδ : 0 ≤ δ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {outcome | ∑ i, score i (outcome i) ≤ (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 2)) :=
  Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore hμ hδ

end PMFSpecialization

end Papers.arxiv_2104_13860
