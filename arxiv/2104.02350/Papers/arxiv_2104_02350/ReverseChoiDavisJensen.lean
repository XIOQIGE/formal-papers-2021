module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Saeid Hashemi Karouei,
Mohammad Sadegh Asgari, and Mohsen Shah Hosseini, "On Reversing Operator
Choi-Davis-Jensen inequality", arXiv:2104.02350 (v1), https://arxiv.org/abs/2104.02350.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Kantorovich
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.InnerProductSpace.OperatorConvex.ChoiDavisJensen
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Reverse Operator Choi–Davis–Jensen and Kantorovich Integral Inequalities

This module formalizes the operator power-chord refinements of the reverse Choi–Davis–Jensen
inequality and the resulting integral refinements of the operator Kantorovich inequality in
Sections 1 and 2 of Seyyed Saeid Hashemi Karouei, Mohammad Sadegh Asgari, and Mohsen Shah Hosseini,
*On Reversing Operator Choi-Davis-Jensen inequality* (arXiv:2104.02350v1):

1. **Operator power-chord functional calculus and reverse Choi–Davis–Jensen inequality**:
   identification of the operator power-chord $\bigl(c_1(M\mathbf{1}_{\mathcal{H}} - A) +
   c_2(A - m\mathbf{1}_{\mathcal{H}})\bigr)^p$ with its scalar continuous functional calculus image
   (`Papers.arxiv_2104_02350.rpow_chord_eq_cfc`), the general $\alpha$-parametrized reverse
   Choi–Davis–Jensen inequality
   (`Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_add_smul`),
   and its additive ($\alpha = 1$) and multiplicative ($\beta = 0$) specializations
   (`Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_sub_add`,
   `Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_div_smul`), together with concrete
   $2 \times 2$ counterexamples refuting the printed $M + m$ secant denominators
   (`Papers.arxiv_2104_02350.not_corollary_2_4_printed_denom`,
   `Papers.arxiv_2104_02350.not_corollary_2_5_printed_denom`).
2. **Power-profile reverse Choi–Davis–Jensen bounds with generalized Kantorovich constants**:
   multiplicative $K(m, M, r)$ bounds for $1 / t \le r$ and for $r < 0$, along with their quadratic
   $t = 1/2$ specializations
   (`Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovich_smul`,
   `Papers.arxiv_2104_02350.apply_rpow_le_sq_chord_le_kantorovich_smul`,
   `Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovich_smul_of_neg`,
   `Papers.arxiv_2104_02350.apply_rpow_le_sq_chord_le_kantorovich_smul_of_neg`).
3. **Kantorovich inverse refinements and Bochner integral bounds**: pointwise-in-$t$ inverse bounds
   (`Papers.arxiv_2104_02350.apply_inverse_le_rpow_chord_le_kantorovich`), unconditional Bochner
   interval integrability of the operator power-chord integrand on $[0, 1]$ for arbitrary complex
   Hilbert spaces (`Papers.arxiv_2104_02350.intervalIntegrable_kantorovich_rpow_chord`), both
   integrated operator Kantorovich refinements
   (`Papers.arxiv_2104_02350.apply_inverse_le_integral_apply_le_kantorovich`,
   `Papers.arxiv_2104_02350.apply_inverse_le_apply_integral_le_kantorovich`,
   `Papers.arxiv_2104_02350.apply_inverse_le_apply_integral_le_kantorovich_of_le`), and a
   counterexample showing that Eq. `(1.4)` fails without unitality
   (`Papers.arxiv_2104_02350.not_eq_1_4_without_unital`).

## Main declarations

- `Papers.arxiv_2104_02350.rpow_chord_eq_cfc`: continuous functional calculus representation of
  $\bigl(c_1(M\mathbf{1}_{\mathcal{H}} - A) + c_2(A - m\mathbf{1}_{\mathcal{H}})\bigr)^p$ for
  self-adjoint $A$ with $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($m < M$) and $c_1, c_2 > 0$.
- `Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_add_smul`: two-sided power-chord
  refinement of the reverse operator Choi–Davis–Jensen inequality for positive power-convex
  functions.
- `Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_sub_add`,
  `Papers.arxiv_2104_02350.not_corollary_2_4_printed_denom`: repaired additive reverse
  Choi–Davis–Jensen inequality ($\alpha = 1$) with secant denominator $M - m$, and counterexample
  on $\mathbb{C}^2$ to the printed $M + m$ denominator.
- `Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_div_smul`,
  `Papers.arxiv_2104_02350.not_corollary_2_5_printed_denom`: repaired multiplicative reverse
  Choi–Davis–Jensen inequality ($\beta = 0$) with secant denominator $M - m$, and counterexample
  on $\mathbb{C}^2$ to the printed $M + m$ denominator.
- `Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovich_smul`,
  `Papers.arxiv_2104_02350.apply_rpow_le_sq_chord_le_kantorovich_smul`,
  `Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovich_smul_of_neg`,
  `Papers.arxiv_2104_02350.apply_rpow_le_sq_chord_le_kantorovich_smul_of_neg`: operator power
  refinements bounded above by `Real.kantorovichConstant m M r` in the regimes $1 / t \le r$,
  $2 \le r$, and $r < 0$.
- `Papers.arxiv_2104_02350.apply_inverse_le_rpow_chord_le_kantorovich`,
  `Papers.arxiv_2104_02350.intervalIntegrable_kantorovich_rpow_chord`,
  `Papers.arxiv_2104_02350.apply_inverse_le_integral_apply_le_kantorovich`,
  `Papers.arxiv_2104_02350.apply_inverse_le_apply_integral_le_kantorovich`,
  `Papers.arxiv_2104_02350.apply_inverse_le_apply_integral_le_kantorovich_of_le`,
  `Papers.arxiv_2104_02350.not_eq_1_4_without_unital`: pointwise and Bochner integrated operator
  Kantorovich refinements for `Ring.inverse`, plus a counterexample refuting the non-unital form
  of Eq. `(1.4)`.

## Source correspondence

Read against `main.tex` (arXiv:2104.02350v1):

- Section 1, Eq. `(1.4)` (lines 134–137):
  `Papers.arxiv_2104_02350.apply_inverse_le_apply_integral_le_kantorovich_of_le`,
  `Papers.arxiv_2104_02350.apply_inverse_le_apply_integral_le_kantorovich`,
  `Papers.arxiv_2104_02350.not_eq_1_4_without_unital`.
- Section 2, Theorem 2.3 (``, lines 216–261):
  `Papers.arxiv_2104_02350.rpow_chord_eq_cfc`,
  `Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_add_smul`.
- Section 2, Corollary 2.4 (``, lines 265–273):
  `Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_sub_add`,
  `Papers.arxiv_2104_02350.not_corollary_2_4_printed_denom`.
- Section 2, Corollary 2.5 (``, lines 275–283):
  `Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_div_smul`,
  `Papers.arxiv_2104_02350.not_corollary_2_5_printed_denom`.
- Section 2, Corollary 2.6 (``, lines 286–303):
  `Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovich_smul`,
  `Papers.arxiv_2104_02350.apply_rpow_le_sq_chord_le_kantorovich_smul`,
  `Papers.arxiv_2104_02350.apply_rpow_le_rpow_chord_le_kantorovich_smul_of_neg`,
  `Papers.arxiv_2104_02350.apply_rpow_le_sq_chord_le_kantorovich_smul_of_neg`.
- Section 2, Remark 2.7 (``, ``, lines 306–318):
  `Papers.arxiv_2104_02350.apply_inverse_le_rpow_chord_le_kantorovich`,
  `Papers.arxiv_2104_02350.intervalIntegrable_kantorovich_rpow_chord`,
  `Papers.arxiv_2104_02350.apply_inverse_le_integral_apply_le_kantorovich`,
  `Papers.arxiv_2104_02350.apply_inverse_le_apply_integral_le_kantorovich`.

## Formalization Notes

- **Omitted hypotheses in Section 1, Eq. `(1.4)` (lines 134–137) of arXiv:2104.02350v1**: The
  introductory preview display states only $m\mathbf{1}_{\mathcal{H}} \le A \le
  M\mathbf{1}_{\mathcal{H}}$ and that $\Phi$ is a positive linear map, omitting both $0 < m < M$
  and unitality $\Phi(\mathbf{1}_{\mathcal{H}}) = \mathbf{1}_{\mathcal{K}}$ that Eq. `(1.4)`
  inherits from Corollary 2.6 and Remark 2.7 (Eq. `\eqref{17}`). Even when $0 < m < M$ and
  $m\mathbf{1}_{\mathcal{H}} \le A \le M\mathbf{1}_{\mathcal{H}}$, dropping unitality refutes
  Eq. `(1.4)`: on $\mathcal{H} = \mathcal{K} = \mathbb{C}$ with $m = 1$, $M = 2$,
  $A = \mathbf{1}_{\mathbb{C}}$, and $\Phi = 2 \cdot \mathrm{id}$, one has
  $\Phi(A^{-1}) = 2 \mathbf{1}_{\mathbb{C}} \not\le \frac{9}{16} \mathbf{1}_{\mathbb{C}} =
  \frac{(2 + 1)^2}{4 \cdot 2 \cdot 1} \Phi(A)^{-1}$
  (`Papers.arxiv_2104_02350.not_eq_1_4_without_unital`). Restoring $0 < m < M$ and unitality
  $\Phi(\mathbf{1}_{\mathcal{H}}) = \mathbf{1}_{\mathcal{K}}$ yields the valid integrated bound
  (`Papers.arxiv_2104_02350.apply_inverse_le_apply_integral_le_kantorovich_of_le`).
- **Statement discrepancy in Section 2, Corollary 2.4 (``, line 272) and Corollary 2.5
  (``, line 282) of arXiv:2104.02350v1**: When expanding the affine secant chord
  $a_f s + b_f = \frac{M - s}{M - m} f(m) + \frac{s - m}{M - m} f(M)$ from Theorem 2.3 at
  $\alpha = 1$ (Corollary 2.4) and $\beta = 0$ (Corollary 2.5), the displayed formulas for $\beta$
  and $\alpha$ write $M + m$ in the denominators instead of $M - m$ (propagated from the same
  typographical denominator in Section 1, Theorem C, line 124). For $m = 2$, $M = 3$, $f = \exp$,
  $t = 1/2$, non-scalar diagonal operator $A = \mathrm{diag}(2, 3)$ on $\mathbb{C}^2$, and
  $\Phi = \mathrm{id}$, all hypotheses hold while the printed $M + m$ formulas yield
  $\beta_{\mathrm{printed}} < 0$ and $\alpha_{\mathrm{printed}} < 1$ and violate the upper operator
  inequalities (`Papers.arxiv_2104_02350.not_corollary_2_4_printed_denom`,
  `Papers.arxiv_2104_02350.not_corollary_2_5_printed_denom`). Replacing $M + m$ with $M - m$
  yields the intended specializations
  (`Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_sub_add`,
  `Papers.arxiv_2104_02350.apply_cfc_le_rpow_chord_le_sSup_div_smul`), which also match the valid
  Kantorovich constant specializations in Corollary 2.6.
-/

public section

namespace Papers.arxiv_2104_02350

noncomputable section

open PaperLib
open MeasureTheory Set
open scoped InnerProductSpace ComplexOrder ComplexConjugate

/-! ### Operator power-chord continuous functional calculus and Bochner integrability -/

section ChordCFC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a self-adjoint operator $A \in \mathcal{B}(\mathcal{H})$ with
$\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($m < M$) and positive weights $c_1, c_2 > 0$, the
operator power
$\bigl(c_1(M\mathbf{1}_{\mathcal{H}} - A) + c_2(A - m\mathbf{1}_{\mathcal{H}})\bigr)^p$
coincides with the continuous functional calculus evaluation of
$z \mapsto \bigl(c_1(M - z) + c_2(z - m)\bigr)^p$ at $A$. -/
theorem rpow_chord_eq_cfc {A : H →L[ℂ] H} {m M c₁ c₂ p : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hmM : m < M)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (c₁ • (M • (1 : H →L[ℂ] H) - A) + c₂ • (A - m • (1 : H →L[ℂ] H))) ^ p =
      cfc (fun z : ℝ ↦ (c₁ * (M - z) + c₂ * (z - m)) ^ p) A := by
  let g : ℝ → ℝ := fun z ↦ c₁ * (M - z) + c₂ * (z - m)
  have hg_cfc : cfc g A =
      c₁ • (M • (1 : H →L[ℂ] H) - A) + c₂ • (A - m • (1 : H →L[ℂ] H)) := by
    change cfc (fun z : ℝ ↦ c₁ * (M - z) + c₂ * (z - m)) A = _
    rw [cfc_add (a := A) (fun z : ℝ ↦ c₁ * (M - z)) (fun z : ℝ ↦ c₂ * (z - m))
        (by fun_prop) (by fun_prop),
      cfc_const_mul c₁ (fun z : ℝ ↦ M - z) A (by fun_prop),
      cfc_const_mul c₂ (fun z : ℝ ↦ z - m) A (by fun_prop),
      cfc_sub (a := A) (fun _ : ℝ ↦ M) (fun z : ℝ ↦ z) continuousOn_const continuousOn_id,
      cfc_sub (a := A) (fun z : ℝ ↦ z) (fun _ : ℝ ↦ m) continuousOn_id continuousOn_const,
      cfc_const M A hA, cfc_const m A hA, cfc_id' ℝ A hA,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  have hg_pos : ∀ z ∈ spectrum ℝ A, 0 < g z := by
    intro z hz
    have hzIcc : z ∈ Icc m M := hspec hz
    have hMz : 0 ≤ M - z := sub_nonneg.mpr hzIcc.2
    have hzm : 0 ≤ z - m := sub_nonneg.mpr hzIcc.1
    rcases lt_or_ge z M with hzlt | hMle
    · exact add_pos_of_pos_of_nonneg (mul_pos hc₁ (sub_pos.mpr hzlt)) (mul_nonneg hc₂.le hzm)
    · have hmlt : m < z := hmM.trans_le hMle
      exact add_pos_of_nonneg_of_pos (mul_nonneg hc₁.le hMz) (mul_pos hc₂ (sub_pos.mpr hmlt))
  rw [← hg_cfc]
  exact CFC.cfc_rpow hg_pos (by fun_prop) hA

private lemma rpow_div_chord_eq_cfc {A : H →L[ℂ] H} {m M u₁ u₂ p : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Icc m M) (hmM : m < M)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    ((u₁ / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (u₂ / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ p =
      cfc (fun z : ℝ ↦ (((M - z) / (M - m)) * u₁ + ((z - m) / (M - m)) * u₂) ^ p) A := by
  have hMm : 0 < M - m := sub_pos.mpr hmM
  rw [rpow_chord_eq_cfc hA hspec hmM (div_pos hu₁ hMm) (div_pos hu₂ hMm)]
  refine cfc_congr fun z _ ↦ ?_
  congr 1
  ring

private lemma chord_nonneg_of_spectrum_subset_Icc {A : H →L[ℂ] H} {m M u₁ u₂ : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Icc m M) (hmM : m < M)
    (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    0 ≤ (u₁ / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
      (u₂ / (M - m)) • (A - m • (1 : H →L[ℂ] H)) := by
  have hMm : 0 < M - m := sub_pos.mpr hmM
  obtain ⟨hmA, hAM⟩ := (ContinuousLinearMap.spectrum_subset_Icc_iff hA).mp hspec
  exact add_nonneg
    (smul_nonneg (div_nonneg hu₁ hMm.le) (sub_nonneg.mpr hAM))
    (smul_nonneg (div_nonneg hu₂ hMm.le) (sub_nonneg.mpr hmA))

/-- For any complex Hilbert space $\mathcal{H}$ and self-adjoint operator
$A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($0 < m < M$), the
Kantorovich operator power-chord integrand
$t \mapsto \bigl(\frac{m^{-t}}{M - m}(M\mathbf{1}_{\mathcal{H}} - A) +
\frac{M^{-t}}{M - m}(A - m\mathbf{1}_{\mathcal{H}})\bigr)^{1/t}$
is Bochner interval integrable on $[0, 1]$ with respect to Lebesgue measure. -/
theorem intervalIntegrable_kantorovich_rpow_chord {A : H →L[ℂ] H} {m M : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M)
    (hm : 0 < m) (hmM : m < M) :
    IntervalIntegrable
      (fun t : ℝ ↦
        (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)))
      MeasureTheory.volume 0 1 := by
  have hM : 0 < M := hm.trans hmM
  have hMm : 0 < M - m := sub_pos.mpr hmM
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  let g : ℝ → ℝ → ℝ := fun t z ↦
    (((M - z) / (M - m)) * m ^ (-t) + ((z - m) / (M - m)) * M ^ (-t)) ^ (1 / t)
  have heq : EqOn
      (fun t : ℝ ↦
        (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)))
      (fun t : ℝ ↦ cfc (g t) A) (Ioc (0 : ℝ) 1) := by
    intro t _
    exact rpow_div_chord_eq_cfc hA hspec hmM
      (Real.rpow_pos_of_pos hm (-t)) (Real.rpow_pos_of_pos hM (-t))
  refine (integrableOn_cfc measurableSet_Ioc g (fun _ ↦ m⁻¹) A ?_ ?_ ?_ hA).congr_fun
    heq.symm measurableSet_Ioc
  · let base : ℝ × ℝ → ℝ := fun p ↦
      ((M - p.2) / (M - m)) * m ^ (-p.1) + ((p.2 - m) / (M - m)) * M ^ (-p.1)
    have hbase_cont : Continuous base := by
      have hm_cont : Continuous (fun p : ℝ × ℝ ↦ m ^ (-p.1)) :=
        (Real.continuous_const_rpow hm.ne').comp continuous_fst.neg
      have hM_cont : Continuous (fun p : ℝ × ℝ ↦ M ^ (-p.1)) :=
        (Real.continuous_const_rpow hM.ne').comp continuous_fst.neg
      exact (((continuous_const.sub continuous_snd).div_const (M - m)).mul hm_cont).add
        (((continuous_snd.sub continuous_const).div_const (M - m)).mul hM_cont)
    have hexp_cont : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / p.1) (Ioc (0 : ℝ) 1 ×ˢ spectrum ℝ A) :=
      continuousOn_const.div continuousOn_fst fun p hp ↦ hp.1.1.ne'
    exact hbase_cont.continuousOn.rpow hexp_cont fun p hp ↦ Or.inr (one_div_pos.mpr hp.1.1)
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht z hz ↦ ?_
    have hzIcc : z ∈ Icc m M := hspec hz
    have hw₁ : 0 ≤ (M - z) / (M - m) := div_nonneg (sub_nonneg.mpr hzIcc.2) hMm.le
    have hw₂ : 0 ≤ (z - m) / (M - m) := div_nonneg (sub_nonneg.mpr hzIcc.1) hMm.le
    have hw_sum : (M - z) / (M - m) + (z - m) / (M - m) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hMm.ne']
    have hMt_le_mt : M ^ (-t) ≤ m ^ (-t) :=
      (Real.rpow_lt_rpow_of_neg hm hmM (neg_neg_of_pos ht.1)).le
    have hbase_nonneg : 0 ≤ ((M - z) / (M - m)) * m ^ (-t) + ((z - m) / (M - m)) * M ^ (-t) :=
      add_nonneg (mul_nonneg hw₁ (Real.rpow_nonneg hm.le (-t)))
        (mul_nonneg hw₂ (Real.rpow_nonneg hM.le (-t)))
    have hbase_le : ((M - z) / (M - m)) * m ^ (-t) + ((z - m) / (M - m)) * M ^ (-t) ≤ m ^ (-t) :=
      calc ((M - z) / (M - m)) * m ^ (-t) + ((z - m) / (M - m)) * M ^ (-t)
          ≤ ((M - z) / (M - m)) * m ^ (-t) + ((z - m) / (M - m)) * m ^ (-t) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hMt_le_mt hw₂) _
        _ = ((M - z) / (M - m) + (z - m) / (M - m)) * m ^ (-t) := (add_mul ..).symm
        _ = m ^ (-t) := by rw [hw_sum, one_mul]
    have hg_nonneg : 0 ≤ g t z := Real.rpow_nonneg hbase_nonneg (1 / t)
    have hg_le : g t z ≤ m⁻¹ := by
      calc g t z ≤ (m ^ (-t)) ^ (1 / t) :=
            Real.rpow_le_rpow hbase_nonneg hbase_le (one_div_nonneg.mpr ht.1.le)
        _ = m ^ ((-t) * (1 / t)) := (Real.rpow_mul hm.le (-t) (1 / t)).symm
        _ = m ^ (-1 : ℝ) := by rw [neg_mul, mul_one_div_cancel ht.1.ne']
        _ = m⁻¹ := Real.rpow_neg_one m
    rw [Real.norm_of_nonneg hg_nonneg]
    exact hg_le
  · exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).hasFiniteIntegral

end ChordCFC

/-! ### Reverse Choi–Davis–Jensen inequalities and Kantorovich refinements -/

section PrivateHelpers

private lemma exp_three_le_four_mul_exp_two : Real.exp 3 ≤ 4 * Real.exp 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) := mul_self_le_mul_self (by positivity) h1
      _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have hexp1 : Real.exp 1 ≤ 4 := by
    have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 4 * Real.exp 1)
    have hprod : Real.exp (-1) * (4 * Real.exp 1) = 4 := by
      calc Real.exp (-1) * (4 * Real.exp 1) = 4 * (Real.exp (-1) * Real.exp 1) := by ring
        _ = 4 * Real.exp 0 := by rw [← Real.exp_add]; norm_num
        _ = 4 := by simp
    linarith
  calc Real.exp 3 = Real.exp (2 + 1) := by norm_num
    _ = Real.exp 2 * Real.exp 1 := Real.exp_add 2 1
    _ ≤ Real.exp 2 * 4 := mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos 2).le
    _ = 4 * Real.exp 2 := mul_comm _ _

private lemma convexOn_exp_rpow_Icc (a b : ℝ) :
    ∀ s ∈ Ioo (0 : ℝ) 1, ConvexOn ℝ (Icc a b) (fun x ↦ Real.exp x ^ s) := by
  intro s _
  have heq : (fun x : ℝ ↦ Real.exp x ^ s) = fun x ↦ Real.exp (s * x) := by
    ext x
    rw [mul_comm, Real.exp_mul]
  rw [heq]
  exact (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ s)).subset (subset_univ _) (convex_Icc a b)

private lemma intervalIntegral_mono_on_Ioo_clm {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {φ ψ : ℝ → K →L[ℂ] K}
    (hφ : IntervalIntegrable φ volume 0 1) (hψ : IntervalIntegrable ψ volume 0 1)
    (hφ_sa : ∀ t ∈ Ioo (0 : ℝ) 1, IsSelfAdjoint (φ t))
    (hψ_sa : ∀ t ∈ Ioo (0 : ℝ) 1, IsSelfAdjoint (ψ t))
    (hle : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ ψ t) :
    (∫ t in (0 : ℝ)..1, φ t) ≤ ∫ t in (0 : ℝ)..1, ψ t := by
  let δ : ℝ → K →L[ℂ] K := fun t ↦ ψ t - φ t
  have hδ : IntervalIntegrable δ volume 0 1 := hψ.sub hφ
  have hδ_vec : ∀ w : K, IntervalIntegrable (fun t ↦ δ t w) volume 0 1 := fun w ↦
    ⟨(ContinuousLinearMap.apply ℂ K w).integrable_comp hδ.1,
      (ContinuousLinearMap.apply ℂ K w).integrable_comp hδ.2⟩
  rw [ContinuousLinearMap.le_def, ← intervalIntegral.integral_sub hψ hφ,
    ContinuousLinearMap.isPositive_def']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪(∫ t in (0 : ℝ)..1, δ t) x, y⟫_ℂ = ⟪x, (∫ t in (0 : ℝ)..1, δ t) y⟫_ℂ
    have hae : ∀ᵐ t ∂(volume.restrict (uIoc (0 : ℝ) 1)), ⟪δ t x, y⟫_ℂ = ⟪x, δ t y⟫_ℂ := by
      rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ((hψ_sa t ht).sub (hφ_sa t ht)) x y
    calc ⟪(∫ t in (0 : ℝ)..1, δ t) x, y⟫_ℂ
        = ⟪∫ t in (0 : ℝ)..1, δ t x, y⟫_ℂ := by
            rw [ContinuousLinearMap.intervalIntegral_apply hδ x]
      _ = conj ⟪y, ∫ t in (0 : ℝ)..1, δ t x⟫_ℂ := (inner_conj_symm _ _).symm
      _ = conj (∫ t in (0 : ℝ)..1, ⟪y, δ t x⟫_ℂ) :=
            congr_arg (starRingEnd ℂ) ((innerSL ℂ y).intervalIntegral_comp_comm (hδ_vec x)).symm
      _ = ∫ t in (0 : ℝ)..1, conj ⟪y, δ t x⟫_ℂ := intervalIntegral.intervalIntegral_conj.symm
      _ = ∫ t in (0 : ℝ)..1, ⟪δ t x, y⟫_ℂ := by simp_rw [inner_conj_symm]
      _ = ∫ t in (0 : ℝ)..1, ⟪x, δ t y⟫_ℂ := intervalIntegral.integral_congr_ae_restrict hae
      _ = ⟪x, ∫ t in (0 : ℝ)..1, δ t y⟫_ℂ := (innerSL ℂ x).intervalIntegral_comp_comm (hδ_vec y)
      _ = ⟪x, (∫ t in (0 : ℝ)..1, δ t) y⟫_ℂ := by
            rw [ContinuousLinearMap.intervalIntegral_apply hδ y]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    have hinner_int : IntervalIntegrable (fun t ↦ ⟪x, δ t x⟫_ℂ) volume 0 1 :=
      ⟨(innerSL ℂ x).integrable_comp (hδ_vec x).1, (innerSL ℂ x).integrable_comp (hδ_vec x).2⟩
    have hre_int : IntervalIntegrable (fun t ↦ RCLike.re ⟪x, δ t x⟫_ℂ) volume 0 1 :=
      ⟨(RCLike.reCLM (K := ℂ)).integrable_comp hinner_int.1,
        (RCLike.reCLM (K := ℂ)).integrable_comp hinner_int.2⟩
    have hre_eq : RCLike.re ⟪(∫ t in (0 : ℝ)..1, δ t) x, x⟫_ℂ =
        ∫ t in (0 : ℝ)..1, RCLike.re ⟪x, δ t x⟫_ℂ := by
      calc RCLike.re ⟪(∫ t in (0 : ℝ)..1, δ t) x, x⟫_ℂ
          = RCLike.re (conj ⟪x, (∫ t in (0 : ℝ)..1, δ t) x⟫_ℂ) := by rw [inner_conj_symm]
        _ = RCLike.re ⟪x, (∫ t in (0 : ℝ)..1, δ t) x⟫_ℂ := RCLike.conj_re _
        _ = RCLike.re ⟪x, ∫ t in (0 : ℝ)..1, δ t x⟫_ℂ := by
              rw [ContinuousLinearMap.intervalIntegral_apply hδ x]
        _ = RCLike.re (∫ t in (0 : ℝ)..1, ⟪x, δ t x⟫_ℂ) :=
              congr_arg RCLike.re ((innerSL ℂ x).intervalIntegral_comp_comm (hδ_vec x)).symm
        _ = ∫ t in (0 : ℝ)..1, RCLike.re ⟪x, δ t x⟫_ℂ :=
              (intervalIntegral.intervalIntegral_re hinner_int).symm
    rw [hre_eq]
    have h0 : (0 : ℝ) = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by simp
    conv_lhs => rw [h0]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one intervalIntegrable_const hre_int
      fun t ht ↦ ?_
    have hpt := (ContinuousLinearMap.le_iff_re_inner_le (hφ_sa t ht) (hψ_sa t ht)).mp (hle t ht) x
    have hre_symm : RCLike.re ⟪x, δ t x⟫_ℂ = RCLike.re ⟪ψ t x, x⟫_ℂ - RCLike.re ⟪φ t x, x⟫_ℂ := by
      calc RCLike.re ⟪x, δ t x⟫_ℂ
          = RCLike.re (conj ⟪x, δ t x⟫_ℂ) := (RCLike.conj_re _).symm
        _ = RCLike.re ⟪δ t x, x⟫_ℂ := by rw [inner_conj_symm]
        _ = RCLike.re ⟪ψ t x, x⟫_ℂ - RCLike.re ⟪φ t x, x⟫_ℂ := by
              simp [δ, sub_apply, inner_sub_left]
    linarith

end PrivateHelpers

section MainResults

variable {H : Type*} {K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Parametrized reverse operator Choi–Davis–Jensen inequality with power-chord interpolation: for a
self-adjoint operator $A \in \mathcal{B}(\mathcal{H})$ with
$\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($m < M$), a unital positive linear map
$\Phi \colon \mathcal{B}(\mathcal{H}) \to \mathcal{B}(\mathcal{K})$, a continuous function
$f \colon [m, M] \to (0, \infty)$ such that $x \mapsto f(x)^t$ is convex on $[m, M]$ for
$t \in (0, 1)$, and any $\alpha \in \mathbb{R}$, $\Phi(f(A))$ is bounded above by the image under
$\Phi$ of the $(1/t)$-power chord of $A$, which in turn is bounded above by
$\beta \mathbf{1}_{\mathcal{K}} + \alpha f(\Phi(A))$ with
$\beta = \sup_{s \in [m, M]} (a_f s + b_f - \alpha f(s))$. -/
theorem apply_cfc_le_rpow_chord_le_sSup_add_smul {A : H →L[ℂ] H} {m M t : ℝ} {f : ℝ → ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    (hf_cont : ContinuousOn f (Set.Icc m M)) (hf_pos : ∀ x ∈ Set.Icc m M, 0 < f x)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hft : ConvexOn ℝ (Set.Icc m M) (fun x ↦ f x ^ t)) (α : ℝ) :
    Φ (cfc f A) ≤
      Φ (((f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
    Φ (((f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
      (sSup ((fun s : ℝ ↦ Real.secantSlope f m M * s + Real.secantIntercept f m M - α * f s) ''
        Set.Icc m M)) • (1 : K →L[ℂ] K) + α • cfc f (Φ A) := by
  rw [← ContinuousLinearMap.powerChord_def f m M t A]
  exact ⟨PaperLib.PositiveLinearMap.apply_cfc_le_apply_powerChord Φ hmM ht hf_cont hf_pos hft
      hA hspec,
    PaperLib.PositiveLinearMap.apply_powerChord_le_sSup_add_smul Φ hΦ hmM ht hf_cont hf_pos
      hft α hA hspec⟩

/-- Additive reverse operator Choi–Davis–Jensen inequality with power-chord interpolation: under
self-adjoint spectral bounds $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($m < M$), unital positive
linear $\Phi$, and continuous $f \colon [m, M] \to (0, \infty)$ with $f^t$ convex on $[m, M]$ for
$t \in (0, 1)$, $\Phi(f(A))$ and the $(1/t)$-power chord image are bounded above by
$\beta \mathbf{1}_{\mathcal{K}} + f(\Phi(A))$ where $\beta = \sup_{s \in [m, M]}
\bigl(\frac{M - s}{M - m} f(m) + \frac{s - m}{M - m} f(M) - f(s)\bigr)$. -/
theorem apply_cfc_le_rpow_chord_le_sSup_sub_add {A : H →L[ℂ] H} {m M t : ℝ} {f : ℝ → ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    (hf_cont : ContinuousOn f (Set.Icc m M)) (hf_pos : ∀ x ∈ Set.Icc m M, 0 < f x)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hft : ConvexOn ℝ (Set.Icc m M) (fun x ↦ f x ^ t)) :
    Φ (cfc f A) ≤
      Φ (((f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
    Φ (((f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
      (sSup ((fun s : ℝ ↦
        ((M - s) / (M - m)) * f m + ((s - m) / (M - m)) * f M - f s) '' Set.Icc m M)) •
        (1 : K →L[ℂ] K) + cfc f (Φ A) := by
  have h := apply_cfc_le_rpow_chord_le_sSup_add_smul hA hspec hmM Φ hΦ hf_cont hf_pos ht hft 1
  simp_rw [one_mul, one_smul, Real.secantSlope_mul_add_secantIntercept f m M] at h
  exact h

/-- Multiplicative reverse operator Choi–Davis–Jensen inequality with power-chord interpolation:
under self-adjoint spectral bounds $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($m < M$), unital
positive linear $\Phi$, and continuous $f \colon [m, M] \to (0, \infty)$ with $f^t$ convex on
$[m, M]$ for $t \in (0, 1)$, $\Phi(f(A))$ and the $(1/t)$-power chord image are bounded above by
$\alpha f(\Phi(A))$ where
$\alpha = \sup_{s \in [m, M]} \frac{1}{f(s)}\bigl(\frac{M - s}{M - m} f(m) +
\frac{s - m}{M - m} f(M)\bigr)$. -/
theorem apply_cfc_le_rpow_chord_le_sSup_div_smul {A : H →L[ℂ] H} {m M t : ℝ} {f : ℝ → ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    (hf_cont : ContinuousOn f (Set.Icc m M)) (hf_pos : ∀ x ∈ Set.Icc m M, 0 < f x)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hft : ConvexOn ℝ (Set.Icc m M) (fun x ↦ f x ^ t)) :
    Φ (cfc f A) ≤
      Φ (((f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
    Φ (((f m ^ t / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (f M ^ t / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
      (sSup ((fun s : ℝ ↦
        (1 / f s) * (((M - s) / (M - m)) * f m + ((s - m) / (M - m)) * f M)) ''
        Set.Icc m M)) • cfc f (Φ A) := by
  let ratio : ℝ → ℝ := fun s ↦
    (1 / f s) * (((M - s) / (M - m)) * f m + ((s - m) / (M - m)) * f M)
  let α₀ : ℝ := sSup (ratio '' Icc m M)
  have hratio_cont : ContinuousOn ratio (Icc m M) := by
    have hinv : ContinuousOn (fun s ↦ 1 / f s) (Icc m M) :=
      continuousOn_const.div hf_cont fun s hs ↦ (hf_pos s hs).ne'
    have hnum : ContinuousOn
        (fun s ↦ ((M - s) / (M - m)) * f m + ((s - m) / (M - m)) * f M) (Icc m M) := by fun_prop
    exact hinv.mul hnum
  have hIcc_ne : (Icc m M).Nonempty := nonempty_Icc.mpr hmM.le
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hratio_cont
  have hgreat_α : IsGreatest (ratio '' Icc m M) (ratio s₀) :=
    ⟨⟨s₀, hs₀, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmax hs⟩
  have hα_eq : α₀ = ratio s₀ := hgreat_α.isLUB.csSup_eq ⟨ratio s₀, ⟨s₀, hs₀, rfl⟩⟩
  let diff : ℝ → ℝ := fun s ↦
    Real.secantSlope f m M * s + Real.secantIntercept f m M - α₀ * f s
  have hdiff_s₀ : diff s₀ = 0 := by
    have hfs₀ : f s₀ ≠ 0 := (hf_pos s₀ hs₀).ne'
    dsimp only [diff, ratio] at hα_eq ⊢
    rw [Real.secantSlope_mul_add_secantIntercept f m M s₀, hα_eq]
    field_simp [hfs₀]
    ring
  have hdiff_nonpos : ∀ s ∈ Icc m M, diff s ≤ 0 := by
    intro s hs
    have hfs : 0 < f s := hf_pos s hs
    have hle : ratio s ≤ α₀ := hα_eq ▸ hmax hs
    have hmul := mul_le_mul_of_nonneg_right hle hfs.le
    have hcancel : ratio s * f s = Real.secantSlope f m M * s + Real.secantIntercept f m M := by
      dsimp only [ratio]
      rw [Real.secantSlope_mul_add_secantIntercept f m M s]
      field_simp [hfs.ne']
    dsimp only [diff]
    linarith
  have hgreat_β : IsGreatest (diff '' Icc m M) 0 :=
    ⟨⟨s₀, hs₀, hdiff_s₀⟩, by rintro _ ⟨s, hs, rfl⟩; exact hdiff_nonpos s hs⟩
  have hβ_eq : sSup (diff '' Icc m M) = 0 := hgreat_β.isLUB.csSup_eq ⟨0, ⟨s₀, hs₀, hdiff_s₀⟩⟩
  have h := apply_cfc_le_rpow_chord_le_sSup_add_smul hA hspec hmM Φ hΦ hf_cont hf_pos ht hft α₀
  change _ ∧ _ ≤ sSup (diff '' Icc m M) • (1 : K →L[ℂ] K) + α₀ • cfc f (Φ A) at h
  rw [hβ_eq, zero_smul, zero_add] at h
  exact h

end MainResults

section Counterexamples

private def diagTwoThree : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  (2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
    (innerSL ℂ e₁).smulRight e₁

private lemma diagTwoThree_props :
    let E := EuclideanSpace ℂ (Fin 2)
    let e₀ : E := WithLp.toLp 2 ![1, 0]
    let A : E →L[ℂ] E := diagTwoThree
    IsSelfAdjoint A ∧
      (∀ c : ℂ, A ≠ c • (1 : E →L[ℂ] E)) ∧
      spectrum ℝ A ⊆ Icc (2 : ℝ) 3 ∧
      A e₀ = (2 : ℝ) • e₀ ∧
      RCLike.re ⟪e₀, e₀⟫_ℂ = 1 := by
  intro E e₀ A
  let e₁ : E := WithLp.toLp 2 ![0, 1]
  let P₁ : E →L[ℂ] E := (innerSL ℂ e₁).smulRight e₁
  have hP₁_nonneg : 0 ≤ P₁ := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪P₁ x, y⟫_ℂ = ⟪x, P₁ y⟫_ℂ
      rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, innerSL_apply_apply, inner_smul_left, inner_smul_right,
        inner_conj_symm x e₁, mul_comm]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_smul_left, RCLike.conj_mul]
      exact mod_cast sq_nonneg ‖⟪e₁, x⟫_ℂ‖
  have he₀e₀ : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀]
  have he₁e₀ : ⟪e₁, e₀⟫_ℂ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀, e₁]
  have he₁e₁ : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₁]
  have hsq : ‖e₁‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), he₁e₁]
    simp
  have hP₁_sa : IsSelfAdjoint P₁ := .of_nonneg hP₁_nonneg
  have hP₁_le_one : P₁ ≤ 1 := by
    rw [ContinuousLinearMap.le_iff_re_inner_le hP₁_sa (.one _)]
    intro x
    have hx₁ : RCLike.re ⟪P₁ x, x⟫_ℂ = ‖⟪e₁, x⟫_ℂ‖ ^ 2 := by
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left,
        RCLike.conj_mul]
      norm_cast
    have hxx : RCLike.re ⟪(1 : E →L[ℂ] E) x, x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [one_apply_eq_self, inner_self_eq_norm_sq]
    rw [hx₁, hxx]
    calc ‖⟪e₁, x⟫_ℂ‖ ^ 2 ≤ (‖e₁‖ * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm e₁ x) 2
      _ = ‖e₁‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
      _ = ‖x‖ ^ 2 := by rw [hsq, one_mul]
  have hA_eq : A = (2 : ℝ) • (1 : E →L[ℂ] E) + P₁ := rfl
  have hA_sa : IsSelfAdjoint A :=
    hA_eq ▸ ((IsSelfAdjoint.all (2 : ℝ)).smul (.one _)).add hP₁_sa
  have h2_le_A : (2 : ℝ) • (1 : E →L[ℂ] E) ≤ A := by
    rw [hA_eq]
    exact le_add_of_nonneg_right hP₁_nonneg
  have hA_le_3 : A ≤ (3 : ℝ) • (1 : E →L[ℂ] E) := by
    have h3 : (3 : ℝ) • (1 : E →L[ℂ] E) = (2 : ℝ) • (1 : E →L[ℂ] E) + (1 : E →L[ℂ] E) := by
      calc (3 : ℝ) • (1 : E →L[ℂ] E)
          = ((2 : ℝ) + (1 : ℝ)) • (1 : E →L[ℂ] E) := by norm_num
        _ = (2 : ℝ) • (1 : E →L[ℂ] E) + (1 : ℝ) • (1 : E →L[ℂ] E) := add_smul 2 1 1
        _ = (2 : ℝ) • (1 : E →L[ℂ] E) + (1 : E →L[ℂ] E) := by rw [one_smul]
    rw [hA_eq, h3]
    exact add_le_add_right hP₁_le_one _
  have hspec : spectrum ℝ A ⊆ Icc (2 : ℝ) 3 :=
    (ContinuousLinearMap.spectrum_subset_Icc_iff hA_sa).mpr ⟨h2_le_A, hA_le_3⟩
  have hAe₀ : A e₀ = (2 : ℝ) • e₀ := by
    rw [hA_eq, add_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, he₁e₀, zero_smul, add_zero]
  have hAe₁ : A e₁ = (3 : ℂ) • e₁ := by
    rw [hA_eq, add_apply, smul_apply, one_apply_eq_self, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, he₁e₁, one_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    module
  have hnonscalar : ∀ c : ℂ, A ≠ c • (1 : E →L[ℂ] E) := by
    intro c hc
    have h0 := congr_arg (fun v : E ↦ ⟪e₀, v⟫_ℂ) (congr_arg (fun T : E →L[ℂ] E ↦ T e₀) hc)
    have h1 := congr_arg (fun v : E ↦ ⟪e₁, v⟫_ℂ) (congr_arg (fun T : E →L[ℂ] E ↦ T e₁) hc)
    rw [hAe₀, smul_apply, one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_right, inner_smul_right, he₀e₀, mul_one, mul_one] at h0
    rw [hAe₁, smul_apply, one_apply_eq_self, inner_smul_right, inner_smul_right,
      he₁e₁, mul_one, mul_one] at h1
    rw [← h0] at h1
    norm_num at h1
  have he₀_re : RCLike.re ⟪e₀, e₀⟫_ℂ = 1 := by rw [he₀e₀]; simp
  exact ⟨hA_sa, hnonscalar, hspec, hAe₀, he₀_re⟩

private lemma printed_exp_secant_le {s : ℝ} (hs : s ∈ Icc (2 : ℝ) 3) :
    ((3 - s) / (3 + 2)) * Real.exp 2 + ((s - 2) / (3 + 2)) * Real.exp 3 ≤
      (4 / 5) * Real.exp 2 := by
  have hw₁ : 0 ≤ (3 - s) / 5 := div_nonneg (sub_nonneg.mpr hs.2) (by norm_num)
  have hw₂ : 0 ≤ (s - 2) / 5 := div_nonneg (sub_nonneg.mpr hs.1) (by norm_num)
  have h1 : ((3 - s) / (3 + 2)) * Real.exp 2 ≤ ((3 - s) / 5) * (4 * Real.exp 2) := by
    rw [show (3 : ℝ) + 2 = 5 by norm_num]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos 2]) hw₁
  have h2 : ((s - 2) / (3 + 2)) * Real.exp 3 ≤ ((s - 2) / 5) * (4 * Real.exp 2) := by
    rw [show (3 : ℝ) + 2 = 5 by norm_num]
    exact mul_le_mul_of_nonneg_left exp_three_le_four_mul_exp_two hw₂
  linarith

/-- Counterexample showing that replacing the secant denominator $M - m$ by $M + m$ in the additive
reverse operator Choi–Davis–Jensen constant makes the supremum strictly negative and refutes the
upper operator bound on $\mathbb{C}^2$ ($m = 2$, $M = 3$, $f = \exp$, $t = 1/2$, non-scalar
diagonal operator $A = \mathrm{diag}(2, 3)$, and $\Phi = \mathrm{id}$). -/
theorem not_corollary_2_4_printed_denom :
    ∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint A ∧
      (∀ c : ℂ, A ≠ c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      spectrum ℝ A ⊆ Set.Icc (2 : ℝ) 3 ∧
      (2 : ℝ) < 3 ∧
      (PositiveLinearMap.id ℂ
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 1 = 1 ∧
      ContinuousOn Real.exp (Set.Icc (2 : ℝ) 3) ∧
      (∀ x ∈ Set.Icc (2 : ℝ) 3, 0 < Real.exp x) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ConvexOn ℝ (Set.Icc (2 : ℝ) 3) (fun x ↦ Real.exp x ^ s)) ∧
      sSup ((fun s : ℝ ↦
        ((3 - s) / (3 + 2)) * Real.exp 2 +
          ((s - 2) / (3 + 2)) * Real.exp 3 - Real.exp s) '' Set.Icc (2 : ℝ) 3) < 0 ∧
      ¬ ((PositiveLinearMap.id ℂ
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
            (((Real.exp 2 ^ (1 / 2 : ℝ) / (3 - 2)) •
                ((3 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - A) +
              (Real.exp 3 ^ (1 / 2 : ℝ) / (3 - 2)) •
                (A - (2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) ^
              (1 / (1 / 2 : ℝ))) ≤
          (sSup ((fun s : ℝ ↦
            ((3 - s) / (3 + 2)) * Real.exp 2 +
              ((s - 2) / (3 + 2)) * Real.exp 3 - Real.exp s) '' Set.Icc (2 : ℝ) 3)) •
            (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
          cfc Real.exp
            ((PositiveLinearMap.id ℂ
              (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) A)) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  obtain ⟨hA, hnonscalar, hspec, hAe₀, he₀_re⟩ := diagTwoThree_props
  let A : E →L[ℂ] E := diagTwoThree
  let Φ : (E →L[ℂ] E) →ₚ[ℂ] (E →L[ℂ] E) := PositiveLinearMap.id ℂ (E →L[ℂ] E)
  have hmM : (2 : ℝ) < 3 := by norm_num
  have hΦ : Φ 1 = 1 := rfl
  have hf_cont : ContinuousOn Real.exp (Icc (2 : ℝ) 3) := Real.continuous_exp.continuousOn
  have hf_pos : ∀ x ∈ Icc (2 : ℝ) 3, 0 < Real.exp x := fun x _ ↦ Real.exp_pos x
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hft_all := convexOn_exp_rpow_Icc 2 3
  let φ_p : ℝ → ℝ := fun s ↦
    ((3 - s) / (3 + 2)) * Real.exp 2 + ((s - 2) / (3 + 2)) * Real.exp 3 - Real.exp s
  let β_p : ℝ := sSup (φ_p '' Icc (2 : ℝ) 3)
  have hβ_neg : β_p < 0 := by
    have hne : (φ_p '' Icc (2 : ℝ) 3).Nonempty := ⟨φ_p 2, ⟨2, ⟨le_rfl, hmM.le⟩, rfl⟩⟩
    have hle : β_p ≤ -(1 / 5) * Real.exp 2 :=
      csSup_le hne <| by
        rintro _ ⟨s, hs, rfl⟩
        dsimp only [φ_p]
        linarith [printed_exp_secant_le hs, Real.exp_le_exp.mpr hs.1]
    linarith [Real.exp_pos 2]
  refine ⟨A, hA, hnonscalar, hspec, hmM, hΦ, hf_cont, hf_pos, ht, hft_all, hβ_neg, ?_⟩
  intro hbad
  have hlow := (apply_cfc_le_rpow_chord_le_sSup_add_smul hA hspec hmM Φ hΦ hf_cont hf_pos ht
    (hft_all (1 / 2) ht) 0).1
  have htrans : cfc Real.exp A ≤ β_p • (1 : E →L[ℂ] E) + cfc Real.exp A := hlow.trans hbad
  have hRHS_sa : IsSelfAdjoint (β_p • (1 : E →L[ℂ] E) + cfc Real.exp A) :=
    ((IsSelfAdjoint.all β_p).smul (.one _)).add (cfc_predicate Real.exp A)
  have hvec := (ContinuousLinearMap.le_iff_re_inner_le (cfc_predicate Real.exp A) hRHS_sa).mp
    htrans e₀
  have hcfc_e₀ : cfc Real.exp A e₀ = Real.exp 2 • e₀ :=
    ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul hA Real.continuous_exp.continuousOn hAe₀
  rw [add_apply, smul_apply, one_apply_eq_self, hcfc_e₀, inner_add_left, map_add,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.exp 2),
    RCLike.real_smul_eq_coe_smul (K := ℂ) β_p, inner_smul_left, inner_smul_left] at hvec
  simp only [RCLike.conj_ofReal, RCLike.re_ofReal_mul] at hvec
  rw [show RCLike.re ⟪e₀, e₀⟫_ℂ = 1 from he₀_re, mul_one, mul_one] at hvec
  linarith

/-- Counterexample showing that replacing the secant denominator $M - m$ by $M + m$ in the
multiplicative reverse operator Choi–Davis–Jensen constant makes the supremum strictly smaller than
$1$ and refutes the upper operator bound on $\mathbb{C}^2$ ($m = 2$, $M = 3$, $f = \exp$,
$t = 1/2$, non-scalar diagonal operator $A = \mathrm{diag}(2, 3)$, and $\Phi = \mathrm{id}$). -/
theorem not_corollary_2_5_printed_denom :
    ∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint A ∧
      (∀ c : ℂ, A ≠ c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      spectrum ℝ A ⊆ Set.Icc (2 : ℝ) 3 ∧
      (2 : ℝ) < 3 ∧
      (PositiveLinearMap.id ℂ
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) 1 = 1 ∧
      ContinuousOn Real.exp (Set.Icc (2 : ℝ) 3) ∧
      (∀ x ∈ Set.Icc (2 : ℝ) 3, 0 < Real.exp x) ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ConvexOn ℝ (Set.Icc (2 : ℝ) 3) (fun x ↦ Real.exp x ^ s)) ∧
      sSup ((fun s : ℝ ↦
        (1 / Real.exp s) *
          (((3 - s) / (3 + 2)) * Real.exp 2 +
            ((s - 2) / (3 + 2)) * Real.exp 3)) '' Set.Icc (2 : ℝ) 3) < 1 ∧
      ¬ ((PositiveLinearMap.id ℂ
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
            (((Real.exp 2 ^ (1 / 2 : ℝ) / (3 - 2)) •
                ((3 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - A) +
              (Real.exp 3 ^ (1 / 2 : ℝ) / (3 - 2)) •
                (A - (2 : ℝ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) ^
              (1 / (1 / 2 : ℝ))) ≤
          (sSup ((fun s : ℝ ↦
            (1 / Real.exp s) *
              (((3 - s) / (3 + 2)) * Real.exp 2 +
                ((s - 2) / (3 + 2)) * Real.exp 3)) '' Set.Icc (2 : ℝ) 3)) •
            cfc Real.exp
              ((PositiveLinearMap.id ℂ
                (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) A)) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  obtain ⟨hA, hnonscalar, hspec, hAe₀, he₀_re⟩ := diagTwoThree_props
  let A : E →L[ℂ] E := diagTwoThree
  let Φ : (E →L[ℂ] E) →ₚ[ℂ] (E →L[ℂ] E) := PositiveLinearMap.id ℂ (E →L[ℂ] E)
  have hmM : (2 : ℝ) < 3 := by norm_num
  have hΦ : Φ 1 = 1 := rfl
  have hf_cont : ContinuousOn Real.exp (Icc (2 : ℝ) 3) := Real.continuous_exp.continuousOn
  have hf_pos : ∀ x ∈ Icc (2 : ℝ) 3, 0 < Real.exp x := fun x _ ↦ Real.exp_pos x
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hft_all := convexOn_exp_rpow_Icc 2 3
  let ψ_p : ℝ → ℝ := fun s ↦
    (1 / Real.exp s) * (((3 - s) / (3 + 2)) * Real.exp 2 + ((s - 2) / (3 + 2)) * Real.exp 3)
  let α_p : ℝ := sSup (ψ_p '' Icc (2 : ℝ) 3)
  have hα_lt_one : α_p < 1 := by
    have hne : (ψ_p '' Icc (2 : ℝ) 3).Nonempty := ⟨ψ_p 2, ⟨2, ⟨le_rfl, hmM.le⟩, rfl⟩⟩
    have hle : α_p ≤ 4 / 5 :=
      csSup_le hne <| by
        rintro _ ⟨s, hs, rfl⟩
        have hexps_pos : 0 < Real.exp s := Real.exp_pos s
        have hexp_s : Real.exp 2 ≤ Real.exp s := Real.exp_le_exp.mpr hs.1
        dsimp only [ψ_p]
        rw [one_div_mul_eq_div, div_le_iff₀ hexps_pos]
        linarith [printed_exp_secant_le hs]
    linarith
  refine ⟨A, hA, hnonscalar, hspec, hmM, hΦ, hf_cont, hf_pos, ht, hft_all, hα_lt_one, ?_⟩
  intro hbad
  have hlow := (apply_cfc_le_rpow_chord_le_sSup_add_smul hA hspec hmM Φ hΦ hf_cont hf_pos ht
    (hft_all (1 / 2) ht) 0).1
  have htrans : cfc Real.exp A ≤ α_p • cfc Real.exp A := hlow.trans hbad
  have hRHS_sa : IsSelfAdjoint (α_p • cfc Real.exp A) :=
    (IsSelfAdjoint.all α_p).smul (cfc_predicate Real.exp A)
  have hvec := (ContinuousLinearMap.le_iff_re_inner_le (cfc_predicate Real.exp A) hRHS_sa).mp
    htrans e₀
  have hcfc_e₀ : cfc Real.exp A e₀ = Real.exp 2 • e₀ :=
    ContinuousLinearMap.cfc_apply_eq_smul_of_apply_eq_smul hA Real.continuous_exp.continuousOn hAe₀
  rw [smul_apply, hcfc_e₀, smul_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (Real.exp 2),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (α_p * Real.exp 2),
    inner_smul_left, inner_smul_left] at hvec
  simp only [RCLike.conj_ofReal, RCLike.re_ofReal_mul] at hvec
  rw [show RCLike.re ⟪e₀, e₀⟫_ℂ = 1 from he₀_re, mul_one, mul_one] at hvec
  nlinarith [Real.exp_pos 2]

end Counterexamples

section PowerAndKantorovich

variable {H : Type*} {K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma apply_rpow_le_rpow_chord_le_kantorovich_core {A : H →L[ℂ] H} {m M t r : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Icc m M) (hm : 0 < m) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hr : 1 / t ≤ r ∨ r < 0) :
    Φ (A ^ r) ≤
      Φ (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
    Φ (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
      Real.kantorovichConstant m M r • (Φ A) ^ r := by
  have hM : 0 < M := hm.trans hmM
  have hr_strict : 1 < r ∨ r < 0 := hr.imp (fun h1t ↦ (one_lt_one_div ht.1 ht.2).trans_le h1t) id
  have hr_le : 1 / t ≤ r ∨ r ≤ 0 := hr.imp id le_of_lt
  have h := PaperLib.PositiveLinearMap.apply_powerChord_rpow_le_kantorovichConstant_smul Φ hΦ hm
    hmM hr_strict ht hr_le hA hspec
  rw [ContinuousLinearMap.powerChord_def, ← Real.rpow_mul hm.le, ← Real.rpow_mul hM.le,
    mul_comm r t] at h
  exact h

/-- Power-profile reverse Choi–Davis–Jensen inequality with generalized Kantorovich constant in the
superlinear regime $1 / t \le r$ ($t \in (0, 1)$): for self-adjoint $A \in \mathcal{B}(\mathcal{H})$
with $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($0 < m < M$) and unital positive linear $\Phi$,
$\Phi(A^r)$ is bounded above by the image under $\Phi$ of the $(1/t)$-power chord of $A$, which is
bounded above by $K(m, M, r) \Phi(A)^r$. -/
theorem apply_rpow_le_rpow_chord_le_kantorovich_smul {A : H →L[ℂ] H} {m M t r : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hm : 0 < m) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : 1 / t ≤ r) :
    Φ (A ^ r) ≤
      Φ (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
    Φ (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
      Real.kantorovichConstant m M r • (Φ A) ^ r :=
  apply_rpow_le_rpow_chord_le_kantorovich_core hA hspec hm hmM Φ hΦ ht (Or.inl hr)

private lemma apply_rpow_le_sq_chord_le_kantorovich_core {A : H →L[ℂ] H} {m M r : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Icc m M) (hm : 0 < m) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1) (hr : 2 ≤ r ∨ r < 0) :
    Φ (A ^ r) ≤
      Φ (((m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ 2) ∧
    Φ (((m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ 2) ≤
      Real.kantorovichConstant m M r • (Φ A) ^ r := by
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr' : 1 / (1 / 2 : ℝ) ≤ r ∨ r < 0 := hr.imp (fun h2 ↦ by norm_num; exact h2) id
  have h := apply_rpow_le_rpow_chord_le_kantorovich_core hA hspec hm hmM Φ hΦ ht hr'
  have hmul : (1 / 2 : ℝ) * r = r / 2 := by ring
  have hdiv : (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hmul, hdiv] at h
  have hL_nonneg := chord_nonneg_of_spectrum_subset_Icc hA hspec hmM
    (Real.rpow_nonneg hm.le (r / 2)) (Real.rpow_nonneg (hm.trans hmM).le (r / 2))
  rwa [CFC.rpow_natCast _ 2 hL_nonneg] at h

/-- Quadratic-chord specialization ($t = 1/2$) of the operator power Kantorovich refinement for
$r \ge 2$: $\Phi(A^r) \le \Phi\bigl(\bigl(\frac{m^{r/2}}{M - m}(M\mathbf{1}_{\mathcal{H}} - A) +
\frac{M^{r/2}}{M - m}(A - m\mathbf{1}_{\mathcal{H}})\bigr)^2\bigr) \le K(m, M, r) \Phi(A)^r$. -/
theorem apply_rpow_le_sq_chord_le_kantorovich_smul {A : H →L[ℂ] H} {m M r : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hm : 0 < m) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1) (hr : 2 ≤ r) :
    Φ (A ^ r) ≤
      Φ (((m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ 2) ∧
    Φ (((m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ 2) ≤
      Real.kantorovichConstant m M r • (Φ A) ^ r :=
  apply_rpow_le_sq_chord_le_kantorovich_core hA hspec hm hmM Φ hΦ (Or.inl hr)

/-- Power-profile reverse Choi–Davis–Jensen inequality with generalized Kantorovich constant in the
negative-exponent regime $r < 0$: for self-adjoint $A \in \mathcal{B}(\mathcal{H})$ with
$\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($0 < m < M$), unital positive linear $\Phi$, and any
$t \in (0, 1)$, $\Phi(A^r)$ is bounded above by the image under $\Phi$ of the $(1/t)$-power chord of
$A$, which is bounded above by $K(m, M, r) \Phi(A)^r$. -/
theorem apply_rpow_le_rpow_chord_le_kantorovich_smul_of_neg {A : H →L[ℂ] H} {m M t r : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hm : 0 < m) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hr : r < 0) :
    Φ (A ^ r) ≤
      Φ (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
    Φ (((m ^ (t * r) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (t * r) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
      Real.kantorovichConstant m M r • (Φ A) ^ r :=
  apply_rpow_le_rpow_chord_le_kantorovich_core hA hspec hm hmM Φ hΦ ht (Or.inr hr)

/-- Quadratic-chord specialization ($t = 1/2$) of the operator power Kantorovich refinement in the
negative-exponent regime $r < 0$: $\Phi(A^r) \le
\Phi\bigl(\bigl(\frac{m^{r/2}}{M - m}(M\mathbf{1}_{\mathcal{H}} - A) +
\frac{M^{r/2}}{M - m}(A - m\mathbf{1}_{\mathcal{H}})\bigr)^2\bigr) \le K(m, M, r) \Phi(A)^r$. -/
theorem apply_rpow_le_sq_chord_le_kantorovich_smul_of_neg {A : H →L[ℂ] H} {m M r : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hm : 0 < m) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1) (hr : r < 0) :
    Φ (A ^ r) ≤
      Φ (((m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ 2) ∧
    Φ (((m ^ (r / 2) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (r / 2) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ 2) ≤
      Real.kantorovichConstant m M r • (Φ A) ^ r :=
  apply_rpow_le_sq_chord_le_kantorovich_core hA hspec hm hmM Φ hΦ (Or.inr hr)

/-- Pointwise-in-$t$ operator Kantorovich refinement for $r = -1$: for self-adjoint
$A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($0 < m < M$),
unital positive linear $\Phi$, and $t \in (0, 1)$,
$\Phi(A^{-1}) \le \Phi\bigl(\bigl(\frac{m^{-t}}{M - m}(M\mathbf{1}_{\mathcal{H}} - A) +
\frac{M^{-t}}{M - m}(A - m\mathbf{1}_{\mathcal{H}})\bigr)^{1/t}\bigr) \le
\frac{(M + m)^2}{4 M m} \Phi(A)^{-1}$. -/
theorem apply_inverse_le_rpow_chord_le_kantorovich {A : H →L[ℂ] H} {m M t : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hm : 0 < m) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Φ (Ring.inverse A) ≤
      Φ (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ∧
    Φ (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t)) ≤
      ((M + m) ^ 2 / (4 * M * m)) • Ring.inverse (Φ A) := by
  have hA_sp := ContinuousLinearMap.isStrictlyPositive_of_spectrum_subset_Icc hm hA hspec
  have hB_sp := ContinuousLinearMap.isStrictlyPositive_of_spectrum_subset_Icc hm
    (PaperLib.PositiveLinearMap.isSelfAdjoint_apply Φ hA)
    (PaperLib.PositiveLinearMap.spectrum_apply_subset_Icc Φ hΦ hA hspec)
  have h := apply_rpow_le_rpow_chord_le_kantorovich_smul_of_neg hA hspec hm hmM Φ hΦ ht
    (by norm_num : (-1 : ℝ) < 0)
  rw [mul_neg_one, ← CFC.inverse_eq_rpow_neg_one hA_sp, ← CFC.inverse_eq_rpow_neg_one hB_sp,
    Real.kantorovichConstant_neg_one hm hmM] at h
  exact h

/-- Integrated operator Kantorovich refinement (outer Bochner integral form): for self-adjoint
$A \in \mathcal{B}(\mathcal{H})$ with $\sigma_{\mathbb{R}}(A) \subseteq [m, M]$ ($0 < m < M$) and
unital positive linear $\Phi$,
$\Phi(A^{-1}) \le \int_0^1 \Phi\bigl(\bigl(\frac{m^{-t}}{M - m}(M\mathbf{1}_{\mathcal{H}} - A) +
\frac{M^{-t}}{M - m}(A - m\mathbf{1}_{\mathcal{H}})\bigr)^{1/t}\bigr)\,dt \le
\frac{(M + m)^2}{4 M m} \Phi(A)^{-1}$. -/
theorem apply_inverse_le_integral_apply_le_kantorovich {A : H →L[ℂ] H} {m M : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hm : 0 < m) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1) :
    Φ (Ring.inverse A) ≤
      (∫ t in (0 : ℝ)..1,
        Φ (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
            (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t))) ∧
    (∫ t in (0 : ℝ)..1,
      Φ (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t))) ≤
      ((M + m) ^ 2 / (4 * M * m)) • Ring.inverse (Φ A) := by
  let G : ℝ → H →L[ℂ] H := fun t ↦
    (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
      (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t))
  let ΦL : (H →L[ℂ] H) →L[ℂ] (K →L[ℂ] K) := ⟨Φ.toLinearMap, map_continuous Φ⟩
  have hG_int := intervalIntegrable_kantorovich_rpow_chord hA hspec hm hmM
  have hΦG_int : IntervalIntegrable (fun t ↦ Φ (G t)) volume 0 1 :=
    ⟨ΦL.integrable_comp hG_int.1, ΦL.integrable_comp hG_int.2⟩
  have hA_sp := ContinuousLinearMap.isStrictlyPositive_of_spectrum_subset_Icc hm hA hspec
  have hB_sp := ContinuousLinearMap.isStrictlyPositive_of_spectrum_subset_Icc hm
    (PaperLib.PositiveLinearMap.isSelfAdjoint_apply Φ hA)
    (PaperLib.PositiveLinearMap.spectrum_apply_subset_Icc Φ hΦ hA hspec)
  have hLHS_sa : IsSelfAdjoint (Φ (Ring.inverse A)) :=
    PaperLib.PositiveLinearMap.isSelfAdjoint_apply Φ hA_sp.ringInverse.isSelfAdjoint
  have hRHS_sa : IsSelfAdjoint (((M + m) ^ 2 / (4 * M * m)) • Ring.inverse (Φ A)) :=
    (IsSelfAdjoint.all _).smul hB_sp.ringInverse.isSelfAdjoint
  have hΦG_sa : ∀ t ∈ Ioo (0 : ℝ) 1, IsSelfAdjoint (Φ (G t)) := fun t _ ↦
    PaperLib.PositiveLinearMap.isSelfAdjoint_apply Φ (.of_nonneg CFC.rpow_nonneg)
  have hconst_lhs : Φ (Ring.inverse A) = ∫ _ in (0 : ℝ)..1, Φ (Ring.inverse A) := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hconst_rhs : ((M + m) ^ 2 / (4 * M * m)) • Ring.inverse (Φ A) =
      ∫ _ in (0 : ℝ)..1, ((M + m) ^ 2 / (4 * M * m)) • Ring.inverse (Φ A) := by
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  refine ⟨?_, ?_⟩
  · rw [hconst_lhs]
    exact intervalIntegral_mono_on_Ioo_clm intervalIntegrable_const hΦG_int
      (fun _ _ ↦ hLHS_sa) hΦG_sa fun t ht ↦
        (apply_inverse_le_rpow_chord_le_kantorovich hA hspec hm hmM Φ hΦ ht).1
  · rw [hconst_rhs]
    exact intervalIntegral_mono_on_Ioo_clm hΦG_int intervalIntegrable_const
      hΦG_sa (fun _ _ ↦ hRHS_sa) fun t ht ↦
        (apply_inverse_le_rpow_chord_le_kantorovich hA hspec hm hmM Φ hΦ ht).2

/-- Integrated operator Kantorovich refinement (inner Bochner integral form): commuting the
automatically continuous positive linear map $\Phi$ with the Bochner integral over $[0, 1]$ gives
$\Phi(A^{-1}) \le \Phi\bigl(\int_0^1 \bigl(\frac{m^{-t}}{M - m}(M\mathbf{1}_{\mathcal{H}} - A) +
\frac{M^{-t}}{M - m}(A - m\mathbf{1}_{\mathcal{H}})\bigr)^{1/t}\,dt\bigr) \le
\frac{(M + m)^2}{4 M m} \Phi(A)^{-1}$. -/
theorem apply_inverse_le_apply_integral_le_kantorovich {A : H →L[ℂ] H} {m M : ℝ}
    (hA : IsSelfAdjoint A) (hspec : spectrum ℝ A ⊆ Set.Icc m M) (hm : 0 < m) (hmM : m < M)
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1) :
    Φ (Ring.inverse A) ≤
      Φ (∫ t in (0 : ℝ)..1,
        (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t))) ∧
    Φ (∫ t in (0 : ℝ)..1,
      (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t))) ≤
      ((M + m) ^ 2 / (4 * M * m)) • Ring.inverse (Φ A) := by
  let ΦL : (H →L[ℂ] H) →L[ℂ] (K →L[ℂ] K) := ⟨Φ.toLinearMap, map_continuous Φ⟩
  have hG_int := intervalIntegrable_kantorovich_rpow_chord hA hspec hm hmM
  have hcomm : (∫ t in (0 : ℝ)..1,
      Φ (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t))) =
    Φ (∫ t in (0 : ℝ)..1,
      (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t))) :=
    ΦL.intervalIntegral_comp_comm hG_int
  rw [← hcomm]
  exact apply_inverse_le_integral_apply_le_kantorovich hA hspec hm hmM Φ hΦ

/-- Loewner-order formulation of the integrated operator Kantorovich refinement: if $0 < m < M$,
$m \mathbf{1}_{\mathcal{H}} \le A \le M \mathbf{1}_{\mathcal{H}}$, and $\Phi$ is a unital positive
linear map, then $\Phi(A^{-1}) \le
\Phi\bigl(\int_0^1 \bigl(\frac{m^{-t}}{M - m}(M\mathbf{1}_{\mathcal{H}} - A) +
\frac{M^{-t}}{M - m}(A - m\mathbf{1}_{\mathcal{H}})\bigr)^{1/t}\,dt\bigr) \le
\frac{(M + m)^2}{4 M m} \Phi(A)^{-1}$. -/
theorem apply_inverse_le_apply_integral_le_kantorovich_of_le {A : H →L[ℂ] H} {m M : ℝ}
    (hm : 0 < m) (hmM : m < M)
    (hmA : m • (1 : H →L[ℂ] H) ≤ A) (hAM : A ≤ M • (1 : H →L[ℂ] H))
    (Φ : (H →L[ℂ] H) →ₚ[ℂ] (K →L[ℂ] K)) (hΦ : Φ 1 = 1) :
    Φ (Ring.inverse A) ≤
      Φ (∫ t in (0 : ℝ)..1,
        (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
          (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t))) ∧
    Φ (∫ t in (0 : ℝ)..1,
      (((m ^ (-t) / (M - m)) • (M • (1 : H →L[ℂ] H) - A) +
        (M ^ (-t) / (M - m)) • (A - m • (1 : H →L[ℂ] H))) ^ (1 / t))) ≤
      ((M + m) ^ 2 / (4 * M * m)) • Ring.inverse (Φ A) := by
  have hA : IsSelfAdjoint A :=
    .of_nonneg ((smul_nonneg hm.le (zero_le_one : 0 ≤ (1 : H →L[ℂ] H))).trans hmA)
  have hspec : spectrum ℝ A ⊆ Icc m M :=
    (ContinuousLinearMap.spectrum_subset_Icc_iff hA).mpr ⟨hmA, hAM⟩
  exact apply_inverse_le_apply_integral_le_kantorovich hA hspec hm hmM Φ hΦ

end PowerAndKantorovich

/-- Counterexample showing that the integrated operator Kantorovich inequality fails without the
unitality assumption $\Phi(\mathbf{1}_{\mathcal{H}}) = \mathbf{1}_{\mathcal{K}}$ even when
$0 < m < M$ and $m \mathbf{1}_{\mathcal{H}} \le A \le M \mathbf{1}_{\mathcal{H}}$: on
$\mathcal{H} = \mathcal{K} = \mathbb{C}$ with $m = 1$, $M = 2$, $A = \mathbf{1}_{\mathbb{C}}$,
and the positive linear map $\Phi(X) = 2 X$, one has $\Phi(A^{-1}) = 2 \mathbf{1}_{\mathbb{C}}
\not\le \frac{9}{16} \mathbf{1}_{\mathbb{C}} =
\frac{(2 + 1)^2}{4 \cdot 2 \cdot 1} \Phi(A)^{-1}$. -/
theorem not_eq_1_4_without_unital :
    ∃ (A : ℂ →L[ℂ] ℂ) (Φ : (ℂ →L[ℂ] ℂ) →ₚ[ℂ] (ℂ →L[ℂ] ℂ)),
      (0 : ℝ) < 1 ∧
      (1 : ℝ) < 2 ∧
      (1 : ℝ) • (1 : ℂ →L[ℂ] ℂ) ≤ A ∧
      A ≤ (2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) ∧
      Φ 1 ≠ 1 ∧
      ¬ (Φ (Ring.inverse A) ≤
        (((2 : ℝ) + 1) ^ 2 / (4 * 2 * 1)) • Ring.inverse (Φ A)) ∧
      ¬ (Φ (Ring.inverse A) ≤
          Φ (∫ t in (0 : ℝ)..1,
            ((((1 : ℝ) ^ (-t) / (2 - 1)) • ((2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) - A) +
              ((2 : ℝ) ^ (-t) / (2 - 1)) • (A - (1 : ℝ) • (1 : ℂ →L[ℂ] ℂ))) ^ (1 / t))) ∧
        Φ (∫ t in (0 : ℝ)..1,
          ((((1 : ℝ) ^ (-t) / (2 - 1)) • ((2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) - A) +
            ((2 : ℝ) ^ (-t) / (2 - 1)) • (A - (1 : ℝ) • (1 : ℂ →L[ℂ] ℂ))) ^ (1 / t))) ≤
          (((2 : ℝ) + 1) ^ 2 / (4 * 2 * 1)) • Ring.inverse (Φ A)) := by
  let A : ℂ →L[ℂ] ℂ := 1
  let Φ : (ℂ →L[ℂ] ℂ) →ₚ[ℂ] (ℂ →L[ℂ] ℂ) :=
    ⟨{ toFun := fun X ↦ (2 : ℝ) • X
       map_add' := fun X Y ↦ smul_add (2 : ℝ) X Y
       map_smul' := fun c X ↦ smul_comm (2 : ℝ) c X },
     fun _ _ h ↦ smul_le_smul_of_nonneg_left h (by norm_num)⟩
  have hΦ_apply : ∀ X : ℂ →L[ℂ] ℂ, Φ X = (2 : ℝ) • X := fun _ ↦ rfl
  have hmA : (1 : ℝ) • (1 : ℂ →L[ℂ] ℂ) ≤ A := by simp [A]
  have hAM : A ≤ (2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) := by simp [A]
  have hΦ_ne : Φ 1 ≠ 1 := by
    intro h
    have h1 := congr_arg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) h
    rw [hΦ_apply, smul_apply, one_apply_eq_self,
      RCLike.real_smul_eq_coe_smul (K := ℂ)] at h1
    norm_num at h1
  have hinv_ΦA : Ring.inverse (Φ A) = ((2 : ℝ)⁻¹) • (1 : ℂ →L[ℂ] ℂ) := by
    let u : (ℂ →L[ℂ] ℂ)ˣ :=
      { val := (2 : ℝ) • (1 : ℂ →L[ℂ] ℂ)
        inv := (2 : ℝ)⁻¹ • (1 : ℂ →L[ℂ] ℂ)
        val_inv := by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ (by norm_num), one_smul]
        inv_val := by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (by norm_num), one_smul] }
    change Ring.inverse (u : ℂ →L[ℂ] ℂ) = ↑u⁻¹
    exact Ring.inverse_unit u
  have hnot_outer :
      ¬ (Φ (Ring.inverse A) ≤ (((2 : ℝ) + 1) ^ 2 / (4 * 2 * 1)) • Ring.inverse (Φ A)) := by
    intro hle
    rw [show Ring.inverse A = 1 from Ring.inverse_one (ℂ →L[ℂ] ℂ), hinv_ΦA, hΦ_apply,
      smul_smul] at hle
    have hsaL : IsSelfAdjoint ((2 : ℝ) • (1 : ℂ →L[ℂ] ℂ)) := (IsSelfAdjoint.all _).smul (.one _)
    have hsaR : IsSelfAdjoint
        (((((2 : ℝ) + 1) ^ 2 / (4 * 2 * 1)) * (2 : ℝ)⁻¹) • (1 : ℂ →L[ℂ] ℂ)) :=
      (IsSelfAdjoint.all _).smul (.one _)
    have hvec := (ContinuousLinearMap.le_iff_re_inner_le hsaL hsaR).mp hle (1 : ℂ)
    rw [smul_apply, smul_apply, one_apply_eq_self,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_left, inner_smul_left] at hvec
    simp only [RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K, norm_one,
      one_pow, map_one, mul_one] at hvec
    norm_num at hvec
  refine ⟨A, Φ, by norm_num, by norm_num, hmA, hAM, hΦ_ne, hnot_outer, fun h ↦
    hnot_outer (h.1.trans h.2)⟩

end

end Papers.arxiv_2104_02350
