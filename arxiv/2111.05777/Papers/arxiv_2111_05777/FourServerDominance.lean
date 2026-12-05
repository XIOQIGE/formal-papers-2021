module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2111_05777.FourServerCoc

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Four-Server Ring Extremality, Disconnected Limits, and Stochastic Dominance

This module formalizes the analytical properties of the four-server heterogeneous ring empty-system
probability, the negative-binomial disconnected-ring boundary limits as $\varepsilon \downarrow 0$
and $\varepsilon \uparrow 1$, and first-order stochastic dominance of the uniform complete graph
over the homogeneous ring on $N = 4$ servers (`arXiv:2111.05777v2`), verified under standard Lean
axioms.

## Main declarations

* `hasDerivWithinAt_cocQueuePMF_hetRingPolicy_four_zero`,
  `hasDerivAt_cocQueuePMF_hetRingPolicy_four_zero`,
  `hetRing_four_empty_deriv_discrepancy`,
  `cocQueuePMF_hetRingPolicy_four_zero_lt_of_abs_sub_half_lt`,
  `cocQueuePMF_hetRingPolicy_four_zero_lt_homRing`: exact derivative with respect to $\varepsilon$
  of the four-server heterogeneous ring empty-system probability, strict decrease as
  $|\varepsilon - 1 / 2|$ grows, and unique global maximization at $\varepsilon = 1 / 2$.
* `alphaCoeff_hetRingPolicy_four_zero`, `alphaCoeff_hetRingPolicy_four_one`,
  `cocQueuePMF_hetRingPolicy_four_at_zero_toReal`, `cocQueuePMF_hetRingPolicy_four_at_one_toReal`,
  `tendsto_cocQueuePMF_hetRingPolicy_four_zero_right`,
  `tendsto_cocQueuePMF_hetRingPolicy_four_one_left`,
  `tendsto_cocQueuePMF_hetRingPolicy_four_subtype_zero`,
  `tendsto_cocQueuePMF_hetRingPolicy_four_subtype_one`: exact negative-binomial stationary law
  $(q + 1)(1 - \rho)^2 \rho^q$ at the disconnected ring endpoints $\varepsilon = 0, 1$ and
  convergence as $\varepsilon \downarrow 0$ and $\varepsilon \uparrow 1$ in $(0, 1)$.
* `cocQueueMeasure_uniformPolicy_four_Ici_toReal`,
  `cocQueueMeasure_homRingPolicy_four_Ici_toReal`,
  `homRingUniformTailAux`, `homRingPolicy_sub_uniformPolicy_Ici_eq_aux`,
  `homRingUniformTailAux_pos`, `cocQueueMeasure_uniformPolicy_four_Ici_lt_homRing`,
  `isStochasticallyDominated_uniform_homRing_four`,
  `cocQueueMeasure_uniformPolicy_four_ne_homRing`: explicit stationary upper-tail closed forms,
  positivity of the auxiliary sequence $g_\lambda(q)$ for $q \ge 1$, strict tail dominance, and
  strict first-order stochastic dominance $Q^*_4 \le_{\mathrm{st}} Q^{\mathrm{hom}}_4$.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 3.1 & Appendix A.1 empty-system derivative and maximization (lines 252, 589–597):
  `hasDerivWithinAt_cocQueuePMF_hetRingPolicy_four_zero`,
  `hasDerivAt_cocQueuePMF_hetRingPolicy_four_zero`,
  `cocQueuePMF_hetRingPolicy_four_zero_lt_of_abs_sub_half_lt`,
  `cocQueuePMF_hetRingPolicy_four_zero_lt_homRing`.
* Subsection 3.1 disconnected ring negative-binomial limit (line 250):
  `cocQueuePMF_hetRingPolicy_four_at_zero_toReal`, `cocQueuePMF_hetRingPolicy_four_at_one_toReal`,
  `tendsto_cocQueuePMF_hetRingPolicy_four_zero_right`,
  `tendsto_cocQueuePMF_hetRingPolicy_four_one_left`,
  `tendsto_cocQueuePMF_hetRingPolicy_four_subtype_zero`,
  `tendsto_cocQueuePMF_hetRingPolicy_four_subtype_one`,
  `tendsto_hetRing_partial_fraction_zero_right`, `tendsto_hetRing_partial_fraction_one_left`.
* Subsection 3.1 & Appendix A.2:
  `cocQueueMeasure_uniformPolicy_four_Ici_toReal`,
  `cocQueueMeasure_homRingPolicy_four_Ici_toReal`,
  `homRingUniformTailAux`, `homRingPolicy_sub_uniformPolicy_Ici_eq_aux`,
  `homRingUniformTailAux_one`, `homRingUniformTailAux_succ_sub`,
  `homRingUniformTailAux_pos`, `cocQueueMeasure_uniformPolicy_four_Ici_lt_homRing`,
  `isStochasticallyDominated_uniform_homRing_four`,
  `cocQueueMeasure_uniformPolicy_four_ne_homRing`.

## Formalization Notes

* In Appendix A.1 (line 595), the displayed derivative of
  $\mathbb{P}\{Q^{\mathrm{het}}_4(\varepsilon) = 0\}$ writes a leading factor $\rho$ in place of
  $\rho^2$: because $(1 - (1 - \varepsilon)\rho)(1 - \varepsilon\rho) = 1 - \rho +
  (1 - \varepsilon)\varepsilon\rho^2$, all $\varepsilon$-dependence enters through
  $(1 - \varepsilon)\varepsilon\rho^2$, yielding exact numerator factor $\rho^2$
  (`hasDerivAt_cocQueuePMF_hetRingPolicy_four_zero` and `hetRing_four_empty_deriv_discrepancy`).
  All qualitative sign and monotonicity conclusions around $\varepsilon = 1 / 2$ hold unchanged.
* In Appendix A.2 (line 652), the intermediate evaluation of $g_\lambda(2) - g_\lambda(1)$ writes
  $(1 - \rho)(3 - 2\rho)\frac{2}{3}$, whereas substituting $q = 1$ into line 646 gives
  $(1 - \rho)(3 - 2\rho)(1 + \rho)$, which is still strictly positive for $\rho \in (0, 1)$.
-/

public section

namespace Papers.arxiv_2111_05777

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal

/-! ### 1. Empty-System Derivative and Strict Maximization at $\varepsilon = 1 / 2$ -/

section EmptySystemDerivative

private lemma hetRing_empty_decomp {eps ρ : ℝ}
    (hden : 3 - 2 * ρ + (1 - eps) * eps * ρ ^ 2 ≠ 0) :
    (1 - ρ) * (1 - (1 - eps) * ρ) * (1 - eps * ρ) * (3 - 2 * ρ) /
        (3 - 2 * ρ + (1 - eps) * eps * ρ ^ 2) =
      (1 - ρ) * (3 - 2 * ρ) *
        (1 - (2 - ρ) * (3 - 2 * ρ + (1 - eps) * eps * ρ ^ 2)⁻¹) := by
  rw [div_eq_iff hden]
  linear_combination ((1 - ρ) * (3 - 2 * ρ) * (2 - ρ)) * inv_mul_cancel₀ hden

private lemma hasDerivAt_hetRing_empty_rat {eps ρ : ℝ}
    (hden : 3 - 2 * ρ + (1 - eps) * eps * ρ ^ 2 ≠ 0) :
    HasDerivAt
      (fun x : ℝ ↦ (1 - ρ) * (1 - (1 - x) * ρ) * (1 - x * ρ) * (3 - 2 * ρ) /
        (3 - 2 * ρ + (1 - x) * x * ρ ^ 2))
      (ρ ^ 2 * (1 - ρ) * (3 - 2 * ρ) * (2 - ρ) * (1 - 2 * eps) /
        (3 - 2 * ρ + (1 - eps) * eps * ρ ^ 2) ^ 2)
      eps := by
  let D : ℝ → ℝ := fun x ↦ 3 - 2 * ρ + (1 - x) * x * ρ ^ 2
  have hD_cont : Continuous D := by fun_prop
  have hD_ne_ev : ∀ᶠ x in nhds eps, D x ≠ 0 := hD_cont.continuousAt.eventually_ne hden
  have hD_deriv : HasDerivAt D ((1 - 2 * eps) * ρ ^ 2) eps := by
    have hpoly : D = fun x : ℝ ↦ (3 - 2 * ρ) + (x - x ^ 2) * ρ ^ 2 := by ext x; dsimp [D]; ring
    rw [hpoly]
    have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 eps := hasDerivAt_id' eps
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * eps ^ (2 - 1)) eps := hasDerivAt_pow 2 eps
    convert ((h1.sub h2).mul_const (ρ ^ 2)).const_add (3 - 2 * ρ) using 1
    ring
  have hinv : HasDerivAt (fun x ↦ (D x)⁻¹)
      (-((1 - 2 * eps) * ρ ^ 2) / (D eps) ^ 2) eps := hD_deriv.inv hden
  have hcomb : HasDerivAt
      (fun x ↦ (1 - ρ) * (3 - 2 * ρ) * (1 - (2 - ρ) * (D x)⁻¹))
      (ρ ^ 2 * (1 - ρ) * (3 - 2 * ρ) * (2 - ρ) * (1 - 2 * eps) / (D eps) ^ 2) eps := by
    convert (((hinv.const_mul (2 - ρ)).const_sub 1).const_mul ((1 - ρ) * (3 - 2 * ρ))) using 1
    dsimp [D]; ring
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [hD_ne_ev] with x hx
  exact hetRing_empty_decomp hx

/-- Derivative of the four-server heterogeneous ring empty-system normalization constant
`cocNormConst 4 lam mu (hetRingPolicy 4 ·)` (which equals
`(cocQueuePMF 4 lam mu (hetRingPolicy 4 ·) ... 0).toReal` throughout $[0, 1]$) within $[0, 1]$. -/
theorem hasDerivWithinAt_cocQueuePMF_hetRingPolicy_four_zero {eps lam mu : ℝ}
    (heps : eps ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam) (hlt : lam < mu) :
    HasDerivWithinAt (fun eps' ↦ cocNormConst 4 lam mu (hetRingPolicy 4 eps'))
      ((lam / mu) ^ 2 * (1 - lam / mu) * (3 - 2 * (lam / mu)) * (2 - lam / mu) *
        (1 - 2 * eps) / (3 - 2 * (lam / mu) + (1 - eps) * eps * (lam / mu) ^ 2) ^ 2)
      (Set.Icc 0 1) eps := by
  set ρ := lam / mu
  have hρ_lt : ρ < 1 := (div_lt_one (hlam.trans hlt)).mpr hlt
  have hden : 3 - 2 * ρ + (1 - eps) * eps * ρ ^ 2 ≠ 0 := by
    have hnn : 0 ≤ (1 - eps) * eps * ρ ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr heps.2) heps.1) (sq_nonneg ρ)
    linarith
  exact (hasDerivAt_hetRing_empty_rat hden).hasDerivWithinAt.congr
    (fun x hx ↦ cocNormConst_hetRingPolicy_four_eq hx hlam hlt)
    (cocNormConst_hetRingPolicy_four_eq heps hlam hlt)

/-- Two-sided derivative of the four-server heterogeneous ring empty-system probability
`cocNormConst 4 lam mu (hetRingPolicy 4 ·)` at every interior parameter $\varepsilon \in (0, 1)$
for $0 < \lambda < \mu$. -/
theorem hasDerivAt_cocQueuePMF_hetRingPolicy_four_zero {eps lam mu : ℝ}
    (heps : eps ∈ Set.Ioo (0 : ℝ) 1) (hlam : 0 < lam) (hlt : lam < mu) :
    HasDerivAt (fun eps' ↦ cocNormConst 4 lam mu (hetRingPolicy 4 eps'))
      ((lam / mu) ^ 2 * (1 - lam / mu) * (3 - 2 * (lam / mu)) * (2 - lam / mu) *
        (1 - 2 * eps) / (3 - 2 * (lam / mu) + (1 - eps) * eps * (lam / mu) ^ 2) ^ 2)
      eps :=
  (hasDerivWithinAt_cocQueuePMF_hetRingPolicy_four_zero
    (Set.Ioo_subset_Icc_self heps) hlam hlt).hasDerivAt (Icc_mem_nhds heps.1 heps.2)

/-- Concrete evaluation witnessing that at $\varepsilon = 1 / 4 \in (0, 1)$, $\lambda = 1 / 2$,
and $\mu = 1$, the true derivative of `cocNormConst 4 lam mu (hetRingPolicy 4 ·)` carries the
factor $(\lambda / \mu)^2$ rather than $\lambda / \mu$. -/
theorem hetRing_four_empty_deriv_discrepancy :
    let eps : ℝ := 1 / 4
    let lam : ℝ := 1 / 2
    let mu : ℝ := 1
    let ρ : ℝ := lam / mu
    eps ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < lam ∧ lam < mu ∧
      deriv (fun eps' ↦ cocNormConst 4 lam mu (hetRingPolicy 4 eps')) eps ≠
        ρ * (1 - ρ) * (3 - 2 * ρ) * (2 - ρ) * (1 - 2 * eps) /
          (3 - 2 * ρ + (1 - eps) * eps * ρ ^ 2) ^ 2 := by
  dsimp only
  have hd := (hasDerivAt_cocQueuePMF_hetRingPolicy_four_zero
    (eps := 1 / 4) (lam := 1 / 2) (mu := 1) ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)).deriv
  rw [hd]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  norm_num

/-- For $0 < \lambda < \mu$ and $\varepsilon_1, \varepsilon_2 \in [0, 1]$, greater deviation
$|\varepsilon_2 - 1 / 2| > |\varepsilon_1 - 1 / 2|$ from $\varepsilon = 1 / 2$ strictly decreases
the empty-system stationary probability $\mathbb{P}\{Q^{\mathrm{het}}_4(\varepsilon) = 0\}$. -/
theorem cocQueuePMF_hetRingPolicy_four_zero_lt_of_abs_sub_half_lt {eps₁ eps₂ lam mu : ℝ}
    (heps₁ : eps₁ ∈ Set.Icc (0 : ℝ) 1) (heps₂ : eps₂ ∈ Set.Icc (0 : ℝ) 1)
    (hdev : |eps₁ - 1 / 2| < |eps₂ - 1 / 2|) (hlam : 0 < lam) (hlt : lam < mu) :
    (cocQueuePMF 4 lam mu (hetRingPolicy 4 eps₂)
      (isProbDist_hetRingPolicy_four_of_mem_Icc heps₂)
      (isCocStable_hetRingPolicy_four_of_mem_Icc heps₂ hlam hlt) 0).toReal <
      (cocQueuePMF 4 lam mu (hetRingPolicy 4 eps₁)
        (isProbDist_hetRingPolicy_four_of_mem_Icc heps₁)
        (isCocStable_hetRingPolicy_four_of_mem_Icc heps₁ hlam hlt) 0).toReal := by
  rw [cocQueuePMF_hetRingPolicy_four_zero_toReal heps₁ hlam hlt,
    cocQueuePMF_hetRingPolicy_four_zero_toReal heps₂ hlam hlt]
  set ρ := lam / mu
  have hρ_pos : 0 < ρ := div_pos hlam (hlam.trans hlt)
  have hρ_lt : ρ < 1 := (div_lt_one (hlam.trans hlt)).mpr hlt
  have hd₁ : 0 < 3 - 2 * ρ + (1 - eps₁) * eps₁ * ρ ^ 2 := by
    have hnn : 0 ≤ (1 - eps₁) * eps₁ * ρ ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr heps₁.2) heps₁.1) (sq_nonneg ρ)
    linarith
  have hd₂ : 0 < 3 - 2 * ρ + (1 - eps₂) * eps₂ * ρ ^ 2 := by
    have hnn : 0 ≤ (1 - eps₂) * eps₂ * ρ ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr heps₂.2) heps₂.1) (sq_nonneg ρ)
    linarith
  rw [hetRing_empty_decomp hd₁.ne', hetRing_empty_decomp hd₂.ne']
  have hsq : (eps₁ - 1 / 2) ^ 2 < (eps₂ - 1 / 2) ^ 2 := sq_lt_sq.mpr hdev
  have hprod : (1 - eps₂) * eps₂ < (1 - eps₁) * eps₁ := by nlinarith
  have hden_lt : 3 - 2 * ρ + (1 - eps₂) * eps₂ * ρ ^ 2 <
      3 - 2 * ρ + (1 - eps₁) * eps₁ * ρ ^ 2 := by
    linarith [mul_lt_mul_of_pos_right hprod (sq_pos_of_pos hρ_pos)]
  have hinv_lt : (3 - 2 * ρ + (1 - eps₁) * eps₁ * ρ ^ 2)⁻¹ <
      (3 - 2 * ρ + (1 - eps₂) * eps₂ * ρ ^ 2)⁻¹ := inv_strictAnti₀ hd₂ hden_lt
  have hfac_pos : 0 < (1 - ρ) * (3 - 2 * ρ) := mul_pos (by linarith) (by linarith)
  have hinner_lt : 1 - (2 - ρ) * (3 - 2 * ρ + (1 - eps₂) * eps₂ * ρ ^ 2)⁻¹ <
      1 - (2 - ρ) * (3 - 2 * ρ + (1 - eps₁) * eps₁ * ρ ^ 2)⁻¹ := by
    linarith [mul_lt_mul_of_pos_left hinv_lt (show 0 < 2 - ρ by linarith)]
  exact mul_lt_mul_of_pos_left hinner_lt hfac_pos

/-- Strict maximization of the empty-system probability at the homogeneous ring
($\varepsilon = 1 / 2$): for $0 < \lambda < \mu$ and every $\varepsilon \in [0, 1]$ with
$\varepsilon \ne 1 / 2$, $\mathbb{P}\{Q^{\mathrm{het}}_4(\varepsilon) = 0\} <
\mathbb{P}\{Q^{\mathrm{hom}}_4 = 0\}$. -/
theorem cocQueuePMF_hetRingPolicy_four_zero_lt_homRing {eps lam mu : ℝ}
    (heps : eps ∈ Set.Icc (0 : ℝ) 1) (hne : eps ≠ 1 / 2) (hlam : 0 < lam) (hlt : lam < mu) :
    (cocQueuePMF 4 lam mu (hetRingPolicy 4 eps)
      (isProbDist_hetRingPolicy_four_of_mem_Icc heps)
      (isCocStable_hetRingPolicy_four_of_mem_Icc heps hlam hlt) 0).toReal <
      (cocQueuePMF 4 lam mu (homRingPolicy 4)
        (isProbDist_homRingPolicy (by decide))
        (isCocStable_homRingPolicy_four hlam hlt) 0).toReal := by
  have hhom : (cocQueuePMF 4 lam mu (homRingPolicy 4)
      (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four hlam hlt) 0).toReal =
      (cocQueuePMF 4 lam mu (hetRingPolicy 4 (1 / 2))
        (isProbDist_hetRingPolicy_four_of_mem_Icc ⟨by norm_num, by norm_num⟩)
        (isCocStable_hetRingPolicy_four_of_mem_Icc ⟨by norm_num, by norm_num⟩ hlam hlt) 0).toReal :=
    congrArg (fun p : PMF ℕ ↦ (p 0).toReal)
      (cocQueuePMF_eq_of_alphaCoeff_eq _ _ _ _ fun q ↦ by rw [homRingPolicy_def])
  rw [hhom]
  refine cocQueuePMF_hetRingPolicy_four_zero_lt_of_abs_sub_half_lt
    ⟨by norm_num, by norm_num⟩ heps ?_ hlam hlt
  rw [sub_self, abs_zero]
  exact abs_pos.mpr (sub_ne_zero.mpr hne)

end EmptySystemDerivative

/-! ### 2. Disconnected Ring Negative-Binomial Boundary Laws and Limits -/

section DisconnectedLimits

private lemma completeHomogPoly_disconnected_ring_eq (rho : ℝ) (q : ℕ) :
    (1 / 3 : ℝ) *
        (completeHomogPoly 3 q ![rho, 2 * rho / 3, rho] +
          2 * completeHomogPoly 2 q ![rho, 2 * rho / 3]) =
      ((q : ℝ) + 1) * rho ^ q := by
  have hp3 : ∀ m : ℕ, completeHomogPoly 3 m ![rho, 2 * rho / 3, rho] =
      completeHomogPoly 3 m (Fin.cons (2 * rho / 3) ![rho, rho]) := fun m ↦ by
    have hv : (![rho, 2 * rho / 3, rho] : Fin 3 → ℝ) =
        Fin.cons (2 * rho / 3) ![rho, rho] ∘ Equiv.swap (0 : Fin 3) 1 := by
      ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hv, completeHomogPoly_comp_equiv]
  have hp2 : ∀ m : ℕ, completeHomogPoly 2 m ![rho, 2 * rho / 3] =
      completeHomogPoly 2 m (Fin.cons (2 * rho / 3) ![rho]) := fun m ↦ by
    have hv : (![rho, 2 * rho / 3] : Fin 2 → ℝ) =
        Fin.cons (2 * rho / 3) ![rho] ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp
    rw [hv, completeHomogPoly_comp_equiv]
  induction q with
  | zero => simp; ring
  | succ q ih =>
    rw [hp3 (q + 1), hp2 (q + 1), completeHomogPoly_cons_succ, completeHomogPoly_cons_succ,
      completeHomogPoly_two_same, completeHomogPoly_one_left, Matrix.cons_val_zero,
      ← hp3 q, ← hp2 q]
    push_cast
    linear_combination (2 * rho / 3) * ih

/-- At the disconnected endpoint $\varepsilon = 0$, the scaled degree-$q$ occupancy polynomial of
`hetRingPolicy 4 0` equals $(q + 1)\rho^q$. -/
theorem alphaCoeff_hetRingPolicy_four_zero (rho : ℝ) (q : ℕ) :
    (4 * rho) ^ q * alphaCoeff 4 (hetRingPolicy 4 0) q = ((q : ℝ) + 1) * rho ^ q := by
  rw [alphaCoeff_hetRingPolicy_four_eq_completeHomogPoly 0 rho q]
  have hsnoc : (![rho, 2 * rho / 3, (0 : ℝ) * rho] : Fin 3 → ℝ) =
      Fin.snoc ![rho, 2 * rho / 3] 0 := by ext i; fin_cases i <;> simp
  rw [show (1 - (0 : ℝ)) * rho = rho by ring, hsnoc, completeHomogPoly_snoc_zero]
  convert completeHomogPoly_disconnected_ring_eq rho q using 1
  ring

/-- At the disconnected endpoint $\varepsilon = 1$, the scaled degree-$q$ occupancy polynomial of
`hetRingPolicy 4 1` equals $(q + 1)\rho^q$. -/
theorem alphaCoeff_hetRingPolicy_four_one (rho : ℝ) (q : ℕ) :
    (4 * rho) ^ q * alphaCoeff 4 (hetRingPolicy 4 1) q = ((q : ℝ) + 1) * rho ^ q := by
  have hsym := alphaCoeff_hetRingPolicy_one_sub (by decide : 4 ≤ 4) (by decide : Even 4) 0 q
  rw [sub_zero] at hsym
  rw [hsym, alphaCoeff_hetRingPolicy_four_zero]

/-- Negative-binomial stationary queue-length distribution $(q + 1)(1 - \rho)^2 \rho^q$ of the
disconnected four-server ring at $\varepsilon = 0$ ($0 < \lambda < \mu$, $q \in \mathbb{N}$). -/
theorem cocQueuePMF_hetRingPolicy_four_at_zero_toReal {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (cocQueuePMF 4 lam mu (hetRingPolicy 4 0)
      (isProbDist_hetRingPolicy_four_of_mem_Icc ⟨le_rfl, zero_le_one⟩)
      (isCocStable_hetRingPolicy_four_of_mem_Icc ⟨le_rfl, zero_le_one⟩ hlam hlt) q).toReal =
      ((q : ℝ) + 1) * (1 - lam / mu) ^ 2 * (lam / mu) ^ q := by
  rw [cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff,
    cocQueuePMF_hetRingPolicy_four_zero_toReal ⟨le_rfl, zero_le_one⟩ hlam hlt]
  simp only [Nat.cast_ofNat]
  rw [show (4 : ℝ) * lam / mu = 4 * (lam / mu) by ring,
    mul_assoc, mul_comm (alphaCoeff 4 (hetRingPolicy 4 0) q),
    alphaCoeff_hetRingPolicy_four_zero (lam / mu) q]
  have hρ_lt : lam / mu < 1 := (div_lt_one (hlam.trans hlt)).mpr hlt
  have hpref : (1 - lam / mu) * (1 - (1 - (0 : ℝ)) * (lam / mu)) * (1 - (0 : ℝ) * (lam / mu)) *
      (3 - 2 * (lam / mu)) / (3 - 2 * (lam / mu) + (1 - (0 : ℝ)) * (0 : ℝ) * (lam / mu) ^ 2) =
      (1 - lam / mu) ^ 2 := by
    have hd : 3 - 2 * (lam / mu) + (1 - (0 : ℝ)) * (0 : ℝ) * (lam / mu) ^ 2 ≠ 0 := by linarith
    rw [div_eq_iff hd]; ring
  rw [hpref]; ring

/-- Negative-binomial stationary queue-length distribution $(q + 1)(1 - \rho)^2 \rho^q$ of the
disconnected four-server ring at $\varepsilon = 1$ ($0 < \lambda < \mu$, $q \in \mathbb{N}$). -/
theorem cocQueuePMF_hetRingPolicy_four_at_one_toReal {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (cocQueuePMF 4 lam mu (hetRingPolicy 4 1)
      (isProbDist_hetRingPolicy_four_of_mem_Icc ⟨zero_le_one, le_rfl⟩)
      (isCocStable_hetRingPolicy_four_of_mem_Icc ⟨zero_le_one, le_rfl⟩ hlam hlt) q).toReal =
      ((q : ℝ) + 1) * (1 - lam / mu) ^ 2 * (lam / mu) ^ q := by
  have heq : cocQueuePMF 4 lam mu (hetRingPolicy 4 1)
      (isProbDist_hetRingPolicy_four_of_mem_Icc ⟨zero_le_one, le_rfl⟩)
      (isCocStable_hetRingPolicy_four_of_mem_Icc ⟨zero_le_one, le_rfl⟩ hlam hlt) =
      cocQueuePMF 4 lam mu (hetRingPolicy 4 0)
      (isProbDist_hetRingPolicy_four_of_mem_Icc ⟨le_rfl, zero_le_one⟩)
      (isCocStable_hetRingPolicy_four_of_mem_Icc ⟨le_rfl, zero_le_one⟩ hlam hlt) :=
    cocQueuePMF_eq_of_alphaCoeff_eq _ _ _ _ fun k ↦ by
      simpa using alphaCoeff_hetRingPolicy_one_sub (by decide : 4 ≤ 4) (by decide : Even 4) 0 k
  rw [heq, cocQueuePMF_hetRingPolicy_four_at_zero_toReal hlam hlt q]

private lemma continuousOn_hetRing_queueProb {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu)
    (q : ℕ) :
    ContinuousOn
      (fun eps : ℝ ↦ cocNormConst 4 lam mu (hetRingPolicy 4 eps) *
        alphaCoeff 4 (hetRingPolicy 4 eps) q * ((4 : ℝ) * lam / mu) ^ q)
      (Set.Icc 0 1) := by
  have hρ_lt : lam / mu < 1 := (div_lt_one (hlam.trans hlt)).mpr hlt
  have hpol_cont : Continuous (fun eps : ℝ ↦ hetRingPolicy 4 eps) := by
    refine continuous_pi fun e ↦ ?_
    have hstep : ∀ k : Fin 4, Continuous (fun eps : ℝ ↦
        if ringEdge (by decide) k = e then
          if Even k.val then (1 - eps) * (2 / (4 : ℝ)) else eps * (2 / (4 : ℝ))
        else 0) := fun k ↦ by
      by_cases hke : ringEdge (by decide) k = e <;> by_cases hev : Even k.val <;>
        simp only [hke, hev, ↓reduceIte] <;> fun_prop
    have hfn : (fun eps : ℝ ↦ hetRingPolicy 4 eps e) = fun eps : ℝ ↦
        ∑ k : Fin 4,
          if ringEdge (by decide) k = e then
            if Even k.val then (1 - eps) * (2 / (4 : ℝ)) else eps * (2 / (4 : ℝ))
          else 0 := funext fun eps ↦ by
      rw [hetRingPolicy_def]; simp [show (3 : ℕ) ≤ 4 by decide]
    simp_rw [hfn, Fin.sum_univ_four]
    exact (((hstep 0).add (hstep 1)).add (hstep 2)).add (hstep 3)
  have halpha_cont : Continuous (fun eps : ℝ ↦ alphaCoeff 4 (hetRingPolicy 4 eps) q) :=
    (continuous_alphaCoeff 4 q).comp hpol_cont
  have hrat_cont : ContinuousOn
      (fun eps : ℝ ↦ (1 - lam / mu) * (1 - (1 - eps) * (lam / mu)) *
        (1 - eps * (lam / mu)) * (3 - 2 * (lam / mu)) /
        (3 - 2 * (lam / mu) + (1 - eps) * eps * (lam / mu) ^ 2))
      (Set.Icc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun eps heps ↦ ?_
    have hnn : 0 ≤ (1 - eps) * eps * (lam / mu) ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr heps.2) heps.1) (sq_nonneg _)
    linarith
  have hnorm_cont : ContinuousOn (fun eps : ℝ ↦ cocNormConst 4 lam mu (hetRingPolicy 4 eps))
      (Set.Icc 0 1) :=
    hrat_cont.congr fun eps heps ↦ cocNormConst_hetRingPolicy_four_eq heps hlam hlt
  exact (hnorm_cont.mul halpha_cont.continuousOn).mul continuousOn_const

private lemma hetRing_queueProb_eq_toReal {eps lam mu : ℝ}
    (hP : IsProbDist (hetRingPolicy 4 eps)) (hStab : IsCocStable 4 lam mu (hetRingPolicy 4 eps))
    (q : ℕ) :
    cocNormConst 4 lam mu (hetRingPolicy 4 eps) *
        alphaCoeff 4 (hetRingPolicy 4 eps) q * ((4 : ℝ) * lam / mu) ^ q =
      (cocQueuePMF 4 lam mu (hetRingPolicy 4 eps) hP hStab q).toReal := by
  have h := cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff 4 hP hStab q
  rw [cocQueuePMF_zero_toReal] at h
  simpa only [Nat.cast_ofNat] using h.symm

/-- As $\varepsilon \downarrow 0$ in $(0, 1)$, the stationary queue-length probability
`cocNormConst 4 lam mu (hetRingPolicy 4 eps) * alphaCoeff 4 (hetRingPolicy 4 eps) q *
  (4 * lam / mu) ^ q` converges to the negative-binomial law
$(q + 1)(1 - \lambda / \mu)^2 (\lambda / \mu)^q$. -/
theorem tendsto_cocQueuePMF_hetRingPolicy_four_zero_right {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    Tendsto
      (fun eps : ℝ ↦ cocNormConst 4 lam mu (hetRingPolicy 4 eps) *
        alphaCoeff 4 (hetRingPolicy 4 eps) q * ((4 : ℝ) * lam / mu) ^ q)
      (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds (((q : ℝ) + 1) * (1 - lam / mu) ^ 2 * (lam / mu) ^ q)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hval : cocNormConst 4 lam mu (hetRingPolicy 4 0) *
      alphaCoeff 4 (hetRingPolicy 4 0) q * ((4 : ℝ) * lam / mu) ^ q =
      ((q : ℝ) + 1) * (1 - lam / mu) ^ 2 * (lam / mu) ^ q := by
    rw [hetRing_queueProb_eq_toReal (isProbDist_hetRingPolicy_four_of_mem_Icc h0)
      (isCocStable_hetRingPolicy_four_of_mem_Icc h0 hlam hlt) q,
      cocQueuePMF_hetRingPolicy_four_at_zero_toReal hlam hlt q]
  rw [← hval]
  exact (continuousOn_hetRing_queueProb hlam hlt q 0 h0).mono Set.Ioo_subset_Icc_self

/-- As $\varepsilon \uparrow 1$ in $(0, 1)$, the stationary queue-length probability converges to
the negative-binomial law $(q + 1)(1 - \lambda / \mu)^2 (\lambda / \mu)^q$. -/
theorem tendsto_cocQueuePMF_hetRingPolicy_four_one_left {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    Tendsto
      (fun eps : ℝ ↦ cocNormConst 4 lam mu (hetRingPolicy 4 eps) *
        alphaCoeff 4 (hetRingPolicy 4 eps) q * ((4 : ℝ) * lam / mu) ^ q)
      (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds (((q : ℝ) + 1) * (1 - lam / mu) ^ 2 * (lam / mu) ^ q)) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hval : cocNormConst 4 lam mu (hetRingPolicy 4 1) *
      alphaCoeff 4 (hetRingPolicy 4 1) q * ((4 : ℝ) * lam / mu) ^ q =
      ((q : ℝ) + 1) * (1 - lam / mu) ^ 2 * (lam / mu) ^ q := by
    rw [hetRing_queueProb_eq_toReal (isProbDist_hetRingPolicy_four_of_mem_Icc h1)
      (isCocStable_hetRingPolicy_four_of_mem_Icc h1 hlam hlt) q,
      cocQueuePMF_hetRingPolicy_four_at_one_toReal hlam hlt q]
  rw [← hval]
  exact (continuousOn_hetRing_queueProb hlam hlt q 1 h1).mono Set.Ioo_subset_Icc_self

/-- Subtype limit formulation directly on `cocQueuePMF`: as $\varepsilon \in (0, 1)$ approaches
$0$, `(cocQueuePMF 4 lam mu (hetRingPolicy 4 eps) ... q).toReal` converges to
$(q + 1)(1 - \lambda / \mu)^2 (\lambda / \mu)^q$. -/
theorem tendsto_cocQueuePMF_hetRingPolicy_four_subtype_zero {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    Tendsto
      (fun eps : Set.Ioo (0 : ℝ) 1 ↦
        (cocQueuePMF 4 lam mu (hetRingPolicy 4 eps.1)
          (isProbDist_hetRingPolicy_four eps.2)
          (isCocStable_hetRingPolicy_four eps.2 hlam hlt) q).toReal)
      (comap Subtype.val (nhds 0))
      (nhds (((q : ℝ) + 1) * (1 - lam / mu) ^ 2 * (lam / mu) ^ q)) := by
  have hsub : Tendsto (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ)
      (comap Subtype.val (nhds 0)) (nhdsWithin 0 (Set.Ioo 0 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, Eventually.of_forall Subtype.prop⟩
  refine ((tendsto_cocQueuePMF_hetRingPolicy_four_zero_right hlam hlt q).comp hsub).congr fun e ↦ ?_
  exact hetRing_queueProb_eq_toReal _ _ q

/-- Subtype limit formulation directly on `cocQueuePMF`: as $\varepsilon \in (0, 1)$ approaches
$1$, `(cocQueuePMF 4 lam mu (hetRingPolicy 4 eps) ... q).toReal` converges to
$(q + 1)(1 - \lambda / \mu)^2 (\lambda / \mu)^q$. -/
theorem tendsto_cocQueuePMF_hetRingPolicy_four_subtype_one {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    Tendsto
      (fun eps : Set.Ioo (0 : ℝ) 1 ↦
        (cocQueuePMF 4 lam mu (hetRingPolicy 4 eps.1)
          (isProbDist_hetRingPolicy_four eps.2)
          (isCocStable_hetRingPolicy_four eps.2 hlam hlt) q).toReal)
      (comap Subtype.val (nhds 1))
      (nhds (((q : ℝ) + 1) * (1 - lam / mu) ^ 2 * (lam / mu) ^ q)) := by
  have hsub : Tendsto (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ)
      (comap Subtype.val (nhds 1)) (nhdsWithin 1 (Set.Ioo 0 1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, Eventually.of_forall Subtype.prop⟩
  refine ((tendsto_cocQueuePMF_hetRingPolicy_four_one_left hlam hlt q).comp hsub).congr fun e ↦ ?_
  exact hetRing_queueProb_eq_toReal _ _ q

/-- As $\varepsilon \downarrow 0$ in $(0, 1)$, the four-term partial-fraction expression
converges to $(q + 1)(1 - \lambda / \mu)^2 (\lambda / \mu)^q$. -/
theorem tendsto_hetRing_partial_fraction_zero_right {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    Tendsto
      (fun eps : ℝ ↦
        (1 - lam / mu) * (1 - (1 - eps) * (lam / mu)) * (1 - eps * (lam / mu)) *
          (3 - 2 * (lam / mu)) /
          (3 - 2 * (lam / mu) + (1 - eps) * eps * (lam / mu) ^ 2) *
          (6 * eps * (1 - eps) / (2 - 9 * eps * (1 - eps)) * (2 * (lam / mu) / 3) ^ q +
            (1 - eps) ^ 2 / (eps * (2 - 3 * (1 - eps))) * ((1 - eps) * (lam / mu)) ^ q +
            eps ^ 2 / ((1 - eps) * (2 - 3 * eps)) * (eps * (lam / mu)) ^ q +
            (1 + eps * (1 - eps)) / (eps * (1 - eps)) * (lam / mu) ^ q))
      (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds (((q : ℝ) + 1) * (1 - lam / mu) ^ 2 * (lam / mu) ^ q)) := by
  refine (tendsto_cocQueuePMF_hetRingPolicy_four_zero_right hlam hlt q).congr' ?_
  have hlt_third : ∀ᶠ eps : ℝ in nhdsWithin 0 (Set.Ioo 0 1), eps < 1 / 3 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  filter_upwards [self_mem_nhdsWithin, hlt_third] with eps heps h13
  rw [hetRing_queueProb_eq_toReal (isProbDist_hetRingPolicy_four heps)
    (isCocStable_hetRingPolicy_four heps hlam hlt) q,
    cocQueuePMF_hetRingPolicy_four_toReal heps h13.ne (by linarith) hlam hlt q]

/-- As $\varepsilon \uparrow 1$ in $(0, 1)$, the four-term partial-fraction expression
converges to $(q + 1)(1 - \lambda / \mu)^2 (\lambda / \mu)^q$. -/
theorem tendsto_hetRing_partial_fraction_one_left {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    Tendsto
      (fun eps : ℝ ↦
        (1 - lam / mu) * (1 - (1 - eps) * (lam / mu)) * (1 - eps * (lam / mu)) *
          (3 - 2 * (lam / mu)) /
          (3 - 2 * (lam / mu) + (1 - eps) * eps * (lam / mu) ^ 2) *
          (6 * eps * (1 - eps) / (2 - 9 * eps * (1 - eps)) * (2 * (lam / mu) / 3) ^ q +
            (1 - eps) ^ 2 / (eps * (2 - 3 * (1 - eps))) * ((1 - eps) * (lam / mu)) ^ q +
            eps ^ 2 / ((1 - eps) * (2 - 3 * eps)) * (eps * (lam / mu)) ^ q +
            (1 + eps * (1 - eps)) / (eps * (1 - eps)) * (lam / mu) ^ q))
      (nhdsWithin 1 (Set.Ioo 0 1))
      (nhds (((q : ℝ) + 1) * (1 - lam / mu) ^ 2 * (lam / mu) ^ q)) := by
  refine (tendsto_cocQueuePMF_hetRingPolicy_four_one_left hlam hlt q).congr' ?_
  have hgt_two_thirds : ∀ᶠ eps : ℝ in nhdsWithin 1 (Set.Ioo 0 1), 2 / 3 < eps :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1))
  filter_upwards [self_mem_nhdsWithin, hgt_two_thirds] with eps heps h23
  rw [hetRing_queueProb_eq_toReal (isProbDist_hetRingPolicy_four heps)
    (isCocStable_hetRingPolicy_four heps hlam hlt) q,
    cocQueuePMF_hetRingPolicy_four_toReal heps (by linarith) h23.ne' hlam hlt q]

end DisconnectedLimits

/-! ### 3. Stationary Upper-Tail Closed Forms and Stochastic Dominance ($N = 4$) -/

section StochasticDominanceFour

private lemma hasSum_three_geom_shift {r₁ r₂ r₃ : ℝ}
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1)
    (hr₃0 : 0 ≤ r₃) (hr₃1 : r₃ < 1) (c₁ c₂ c₃ : ℝ) (q : ℕ) :
    HasSum (fun k : ℕ ↦ c₁ * r₁ ^ (q + k) + c₂ * r₂ ^ (q + k) + c₃ * r₃ ^ (q + k))
      (c₁ * (1 - r₁)⁻¹ * r₁ ^ q + c₂ * (1 - r₂)⁻¹ * r₂ ^ q + c₃ * (1 - r₃)⁻¹ * r₃ ^ q) := by
  have hs1 : HasSum (fun k : ℕ ↦ (c₁ * r₁ ^ q) * r₁ ^ k) ((c₁ * r₁ ^ q) * (1 - r₁)⁻¹) :=
    (hasSum_geometric_of_lt_one hr₁0 hr₁1).mul_left _
  have hs2 : HasSum (fun k : ℕ ↦ (c₂ * r₂ ^ q) * r₂ ^ k) ((c₂ * r₂ ^ q) * (1 - r₂)⁻¹) :=
    (hasSum_geometric_of_lt_one hr₂0 hr₂1).mul_left _
  have hs3 : HasSum (fun k : ℕ ↦ (c₃ * r₃ ^ q) * r₃ ^ k) ((c₃ * r₃ ^ q) * (1 - r₃)⁻¹) :=
    (hasSum_geometric_of_lt_one hr₃0 hr₃1).mul_left _
  convert (hs1.add hs2).add hs3 using 1
  · ext k; simp only [pow_add]; ring
  · ring

/-- Closed-form stationary upper-tail probability $\mathbb{P}\{Q^*_4 \ge q\}$ for the four-server
uniform complete graph ($0 < \lambda < \mu$, $q \in \mathbb{N}$). -/
theorem cocQueueMeasure_uniformPolicy_four_Ici_toReal {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    ((cocQueueMeasure 4 lam mu (uniformPolicy 4)
        (isProbDist_uniformPolicy (by decide))
        ((isCocStable_uniformPolicy_iff (by decide) (hlam.trans hlt)).mpr ⟨hlam, hlt⟩))
      (Set.Ici q)).toReal =
      -(4 / 3 : ℝ) * (1 - lam / mu) * (3 - lam / mu) * (2 * (lam / mu) / 3) ^ q +
        (1 / 6 : ℝ) * (1 - lam / mu) * (3 - 2 * (lam / mu)) * ((lam / mu) / 3) ^ q +
        (1 / 2 : ℝ) * (3 - lam / mu) * (3 - 2 * (lam / mu)) * (lam / mu) ^ q := by
  set ρ := lam / mu
  have hρ0 : 0 < ρ := div_pos hlam (hlam.trans hlt)
  have hρ1 : ρ < 1 := (div_lt_one (hlam.trans hlt)).mpr hlt
  rw [cocQueueMeasure_def, pmf_toMeasure_Ici_toReal]
  let C := (1 / 9 : ℝ) * (1 - ρ) * (3 - ρ) * (3 - 2 * ρ)
  have hterm : (fun k : ℕ ↦ (cocQueuePMF 4 lam mu (uniformPolicy 4)
      (isProbDist_uniformPolicy (by decide))
      ((isCocStable_uniformPolicy_iff (by decide) (hlam.trans hlt)).mpr ⟨hlam, hlt⟩)
      (q + k)).toReal) =
      fun k : ℕ ↦ (-4 * C) * (2 * ρ / 3) ^ (q + k) +
        ((1 / 2 : ℝ) * C) * (ρ / 3) ^ (q + k) +
        ((9 / 2 : ℝ) * C) * ρ ^ (q + k) := funext fun k ↦ by
    rw [cocQueuePMF_uniformPolicy_four_toReal hlam hlt (q + k)]; dsimp only [C]; ring
  rw [hterm, (hasSum_three_geom_shift (by linarith) (by linarith) (by linarith) (by linarith)
    hρ0.le hρ1 (-4 * C) ((1 / 2 : ℝ) * C) ((9 / 2 : ℝ) * C) q).tsum_eq]
  have hd1 : 1 - 2 * ρ / 3 ≠ 0 := by linarith
  have hd2 : 1 - ρ / 3 ≠ 0 := by linarith
  have hd3 : 1 - ρ ≠ 0 := by linarith
  have hc1 : -4 * C * (1 - 2 * ρ / 3)⁻¹ = -(4 / 3 : ℝ) * (1 - ρ) * (3 - ρ) := by
    rw [mul_inv_eq_iff_eq_mul₀ hd1]; dsimp only [C]; ring
  have hc2 : (1 / 2 : ℝ) * C * (1 - ρ / 3)⁻¹ = (1 / 6 : ℝ) * (1 - ρ) * (3 - 2 * ρ) := by
    rw [mul_inv_eq_iff_eq_mul₀ hd2]; dsimp only [C]; ring
  have hc3 : (9 / 2 : ℝ) * C * (1 - ρ)⁻¹ = (1 / 2 : ℝ) * (3 - ρ) * (3 - 2 * ρ) := by
    rw [mul_inv_eq_iff_eq_mul₀ hd3]; dsimp only [C]; ring
  rw [hc1, hc2, hc3]

/-- Closed-form stationary upper-tail probability $\mathbb{P}\{Q^{\mathrm{hom}}_4 \ge q\}$ for the
four-server homogeneous ring ($0 < \lambda < \mu$, $q \in \mathbb{N}$). -/
theorem cocQueueMeasure_homRingPolicy_four_Ici_toReal {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    ((cocQueueMeasure 4 lam mu (homRingPolicy 4)
        (isProbDist_homRingPolicy (by decide))
        (isCocStable_homRingPolicy_four hlam hlt))
      (Set.Ici q)).toReal =
      -18 * (1 - lam / mu) * (2 - lam / mu) / (6 - lam / mu) * (2 * (lam / mu) / 3) ^ q +
        4 * (1 - lam / mu) * (3 - 2 * (lam / mu)) / (6 - lam / mu) * ((lam / mu) / 2) ^ q +
        5 * (3 - 2 * (lam / mu)) * (2 - lam / mu) / (6 - lam / mu) * (lam / mu) ^ q := by
  set ρ := lam / mu
  have hρ0 : 0 < ρ := div_pos hlam (hlam.trans hlt)
  have hρ1 : ρ < 1 := (div_lt_one (hlam.trans hlt)).mpr hlt
  rw [cocQueueMeasure_def, pmf_toMeasure_Ici_toReal]
  let C := (1 - ρ) * (2 - ρ) * (3 - 2 * ρ) / (6 - ρ)
  have hterm : (fun k : ℕ ↦ (cocQueuePMF 4 lam mu (homRingPolicy 4)
      (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four hlam hlt) (q + k)).toReal) =
      fun k : ℕ ↦ (-6 * C) * (2 * ρ / 3) ^ (q + k) +
        (2 * C) * (ρ / 2) ^ (q + k) + (5 * C) * ρ ^ (q + k) := funext fun k ↦ by
    rw [cocQueuePMF_homRingPolicy_four_toReal hlam hlt (q + k)]; dsimp only [C]; ring
  rw [hterm, (hasSum_three_geom_shift (by linarith) (by linarith) (by linarith) (by linarith)
    hρ0.le hρ1 (-6 * C) (2 * C) (5 * C) q).tsum_eq]
  have hd1 : 1 - 2 * ρ / 3 ≠ 0 := by linarith
  have hd2 : 1 - ρ / 2 ≠ 0 := by linarith
  have hd3 : 1 - ρ ≠ 0 := by linarith
  have hd6 : 6 - ρ ≠ 0 := by linarith
  have hc1 : -6 * C * (1 - 2 * ρ / 3)⁻¹ = -18 * (1 - ρ) * (2 - ρ) / (6 - ρ) := by
    rw [mul_inv_eq_iff_eq_mul₀ hd1]; dsimp only [C]; field_simp [hd6]; ring
  have hc2 : 2 * C * (1 - ρ / 2)⁻¹ = 4 * (1 - ρ) * (3 - 2 * ρ) / (6 - ρ) := by
    rw [mul_inv_eq_iff_eq_mul₀ hd2]; dsimp only [C]; field_simp [hd6]; ring
  have hc3 : 5 * C * (1 - ρ)⁻¹ = 5 * (3 - 2 * ρ) * (2 - ρ) / (6 - ρ) := by
    rw [mul_inv_eq_iff_eq_mul₀ hd3]; dsimp only [C]; field_simp [hd6]
  rw [hc1, hc2, hc3]

/-- Rescaled upper-tail difference sequence $g_\lambda(q)$ comparing the four-server homogeneous
ring against the four-server uniform complete graph. -/
noncomputable def homRingUniformTailAux (lam mu : ℝ) (q : ℕ) : ℝ :=
  (9 / 2 : ℝ) * (1 - lam / mu) * (2 + lam / mu) * (3 - 2 * (lam / mu)) +
    36 * (1 - lam / mu) * (3 - 2 * (lam / mu)) * (1 / 2 : ℝ) ^ q -
    (3 / 2 : ℝ) * (1 - lam / mu) * (3 - 2 * (lam / mu)) * (6 - lam / mu) * (1 / 3 : ℝ) ^ q -
    6 * (1 - lam / mu) * (3 - 2 * (lam / mu)) * (6 + lam / mu) * (2 / 3 : ℝ) ^ q

/-- Definitional unfolding of `homRingUniformTailAux`. -/
theorem homRingUniformTailAux_def (lam mu : ℝ) (q : ℕ) :
    homRingUniformTailAux lam mu q =
      (9 / 2 : ℝ) * (1 - lam / mu) * (2 + lam / mu) * (3 - 2 * (lam / mu)) +
        36 * (1 - lam / mu) * (3 - 2 * (lam / mu)) * (1 / 2 : ℝ) ^ q -
        (3 / 2 : ℝ) * (1 - lam / mu) * (3 - 2 * (lam / mu)) * (6 - lam / mu) * (1 / 3 : ℝ) ^ q -
        6 * (1 - lam / mu) * (3 - 2 * (lam / mu)) * (6 + lam / mu) * (2 / 3 : ℝ) ^ q := by
  rfl

/-- Exact proportionality between the stationary upper-tail difference
$\mathbb{P}\{Q^{\mathrm{hom}}_4 \ge q\} - \mathbb{P}\{Q^*_4 \ge q\}$ and
`homRingUniformTailAux lam mu q`. -/
theorem homRingPolicy_sub_uniformPolicy_Ici_eq_aux {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    ((cocQueueMeasure 4 lam mu (homRingPolicy 4)
        (isProbDist_homRingPolicy (by decide))
        (isCocStable_homRingPolicy_four hlam hlt)) (Set.Ici q)).toReal -
      ((cocQueueMeasure 4 lam mu (uniformPolicy 4)
        (isProbDist_uniformPolicy (by decide))
        ((isCocStable_uniformPolicy_iff (by decide) (hlam.trans hlt)).mpr ⟨hlam, hlt⟩))
        (Set.Ici q)).toReal =
      (lam / mu) ^ q / (9 * (6 - lam / mu)) * homRingUniformTailAux lam mu q := by
  rw [cocQueueMeasure_homRingPolicy_four_Ici_toReal hlam hlt q,
    cocQueueMeasure_uniformPolicy_four_Ici_toReal hlam hlt q, homRingUniformTailAux_def]
  set ρ := lam / mu
  have hρ1 : ρ < 1 := (div_lt_one (hlam.trans hlt)).mpr hlt
  have hd6 : 6 - ρ ≠ 0 := by linarith
  have hp23 : (2 * ρ / 3) ^ q = ρ ^ q * (2 / 3 : ℝ) ^ q := by
    rw [show 2 * ρ / 3 = ρ * (2 / 3) by ring, mul_pow]
  have hp12 : (ρ / 2) ^ q = ρ ^ q * (1 / 2 : ℝ) ^ q := by
    rw [show ρ / 2 = ρ * (1 / 2) by ring, mul_pow]
  have hp13 : (ρ / 3) ^ q = ρ ^ q * (1 / 3 : ℝ) ^ q := by
    rw [show ρ / 3 = ρ * (1 / 3) by ring, mul_pow]
  rw [hp23, hp12, hp13]
  have hc0 : 5 * (3 - 2 * ρ) * (2 - ρ) / (6 - ρ) - (1 / 2 : ℝ) * (3 - ρ) * (3 - 2 * ρ) =
      (1 / (9 * (6 - ρ))) * ((9 / 2 : ℝ) * (1 - ρ) * (2 + ρ) * (3 - 2 * ρ)) := by
    field_simp [hd6]; ring
  have hc12 : 4 * (1 - ρ) * (3 - 2 * ρ) / (6 - ρ) =
      (1 / (9 * (6 - ρ))) * (36 * (1 - ρ) * (3 - 2 * ρ)) := by field_simp [hd6]; ring
  have hc13 : -(1 / 6 : ℝ) * (1 - ρ) * (3 - 2 * ρ) =
      -(1 / (9 * (6 - ρ))) * ((3 / 2 : ℝ) * (1 - ρ) * (3 - 2 * ρ) * (6 - ρ)) := by
    field_simp [hd6]; ring
  have hc23 : -18 * (1 - ρ) * (2 - ρ) / (6 - ρ) + (4 / 3 : ℝ) * (1 - ρ) * (3 - ρ) =
      -(1 / (9 * (6 - ρ))) * (6 * (1 - ρ) * (3 - 2 * ρ) * (6 + ρ)) := by
    field_simp [hd6]; ring
  linear_combination
    (ρ ^ q) * hc0 + (ρ ^ q * (1 / 2 : ℝ) ^ q) * hc12 +
      (ρ ^ q * (1 / 3 : ℝ) ^ q) * hc13 + (ρ ^ q * (2 / 3 : ℝ) ^ q) * hc23

/-- Base evaluation $g_\lambda(1) = \rho (1 - \rho)(3 - 2\rho)$ with $\rho = \lambda / \mu$. -/
theorem homRingUniformTailAux_one (lam mu : ℝ) :
    homRingUniformTailAux lam mu 1 =
      (lam / mu) * (1 - lam / mu) * (3 - 2 * (lam / mu)) := by
  rw [homRingUniformTailAux_def]; norm_num; ring

/-- Forward difference identity for $g_\lambda(q + 1) - g_\lambda(q)$. -/
theorem homRingUniformTailAux_succ_sub (lam mu : ℝ) (q : ℕ) :
    homRingUniformTailAux lam mu (q + 1) - homRingUniformTailAux lam mu q =
      (1 - lam / mu) * (3 - 2 * (lam / mu)) *
        (-18 * (1 / 2 : ℝ) ^ q + (6 - lam / mu) * (1 / 3 : ℝ) ^ q +
          2 * (6 + lam / mu) * (2 / 3 : ℝ) ^ q) := by
  rw [homRingUniformTailAux_def, homRingUniformTailAux_def, pow_succ, pow_succ, pow_succ]
  ring

private lemma three_mul_half_pow_lt_two_mul_two_thirds_pow {q : ℕ} (hq : 2 ≤ q) :
    3 * (1 / 2 : ℝ) ^ q < 2 * (2 / 3 : ℝ) ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have hpos : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    rw [pow_succ, pow_succ]
    linarith

/-- Strict positivity $g_\lambda(q) > 0$ for all $0 < \lambda < \mu$ and $q \ge 1$. -/
theorem homRingUniformTailAux_pos {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu)
    {q : ℕ} (hq : 1 ≤ q) :
    0 < homRingUniformTailAux lam mu q := by
  set ρ := lam / mu
  have hρ0 : 0 < ρ := div_pos hlam (hlam.trans hlt)
  have hρ1 : ρ < 1 := (div_lt_one (hlam.trans hlt)).mpr hlt
  have hfac : 0 < (1 - ρ) * (3 - 2 * ρ) := mul_pos (by linarith) (by linarith)
  induction q, hq using Nat.le_induction with
  | base =>
    rw [homRingUniformTailAux_one]
    exact mul_pos (mul_pos hρ0 (by linarith)) (by linarith)
  | succ k hk ih =>
    have hdiff_pos : 0 < homRingUniformTailAux lam mu (k + 1) - homRingUniformTailAux lam mu k := by
      rw [homRingUniformTailAux_succ_sub]
      refine mul_pos hfac ?_
      rcases eq_or_lt_of_le hk with rfl | hk2
      · norm_num; linarith
      · have hexp := three_mul_half_pow_lt_two_mul_two_thirds_pow hk2
        have h3_pos : 0 < (1 / 3 : ℝ) ^ k := pow_pos (by norm_num) k
        have h23_pos : 0 < (2 / 3 : ℝ) ^ k := pow_pos (by norm_num) k
        have hb1 : 5 * (1 / 3 : ℝ) ^ k < (6 - ρ) * (1 / 3 : ℝ) ^ k :=
          mul_lt_mul_of_pos_right (by linarith) h3_pos
        have hb2 : 12 * (2 / 3 : ℝ) ^ k < 2 * (6 + ρ) * (2 / 3 : ℝ) ^ k :=
          mul_lt_mul_of_pos_right (by linarith) h23_pos
        linarith
    linarith

/-- Strict upper-tail dominance on $N = 4$ servers: for $0 < \lambda < \mu$ and every $q \ge 1$,
$\mathbb{P}\{Q^*_4 \ge q\} < \mathbb{P}\{Q^{\mathrm{hom}}_4 \ge q\}$. -/
theorem cocQueueMeasure_uniformPolicy_four_Ici_lt_homRing {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) {q : ℕ} (hq : 1 ≤ q) :
    ((cocQueueMeasure 4 lam mu (uniformPolicy 4)
        (isProbDist_uniformPolicy (by decide))
        ((isCocStable_uniformPolicy_iff (by decide) (hlam.trans hlt)).mpr ⟨hlam, hlt⟩))
      (Set.Ici q)).toReal <
      ((cocQueueMeasure 4 lam mu (homRingPolicy 4)
        (isProbDist_homRingPolicy (by decide))
        (isCocStable_homRingPolicy_four hlam hlt)) (Set.Ici q)).toReal := by
  have hsub := homRingPolicy_sub_uniformPolicy_Ici_eq_aux hlam hlt q
  have hρ0 : 0 < lam / mu := div_pos hlam (hlam.trans hlt)
  have hρ1 : lam / mu < 1 := (div_lt_one (hlam.trans hlt)).mpr hlt
  have hpos : 0 < (lam / mu) ^ q / (9 * (6 - lam / mu)) * homRingUniformTailAux lam mu q :=
    mul_pos (div_pos (pow_pos hρ0 q) (by linarith)) (homRingUniformTailAux_pos hlam hlt hq)
  linarith

/-- **First-order stochastic dominance on four servers.**
For $0 < \lambda < \mu$, the stationary queue-length distribution under the classical uniform
complete-graph policy is stochastically smaller than under the homogeneous ring policy
($Q^*_4 \le_{\mathrm{st}} Q^{\mathrm{hom}}_4$). -/
theorem isStochasticallyDominated_uniform_homRing_four {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) :
    IsStochasticallyDominated
      (cocQueueMeasure 4 lam mu (uniformPolicy 4)
        (isProbDist_uniformPolicy (by decide))
        ((isCocStable_uniformPolicy_iff (by decide) (hlam.trans hlt)).mpr ⟨hlam, hlt⟩))
      (cocQueueMeasure 4 lam mu (homRingPolicy 4)
        (isProbDist_homRingPolicy (by decide))
        (isCocStable_homRingPolicy_four hlam hlt)) := by
  rw [cocQueueMeasure_def, cocQueueMeasure_def, isStochasticallyDominated_pmf_nat_iff_one_le]
  intro q hq
  rw [← cocQueueMeasure_def, ← cocQueueMeasure_def]
  exact (cocQueueMeasure_uniformPolicy_four_Ici_lt_homRing hlam hlt hq).le

/-- Strictness of four-server stochastic dominance: for $0 < \lambda < \mu$, the stationary
queue-length measures of `uniformPolicy 4` and `homRingPolicy 4` are distinct. -/
theorem cocQueueMeasure_uniformPolicy_four_ne_homRing {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) :
    cocQueueMeasure 4 lam mu (uniformPolicy 4)
        (isProbDist_uniformPolicy (by decide))
        ((isCocStable_uniformPolicy_iff (by decide) (hlam.trans hlt)).mpr ⟨hlam, hlt⟩) ≠
      cocQueueMeasure 4 lam mu (homRingPolicy 4)
        (isProbDist_homRingPolicy (by decide))
        (isCocStable_homRingPolicy_four hlam hlt) := by
  intro heq
  have hlt1 := cocQueueMeasure_uniformPolicy_four_Ici_lt_homRing hlam hlt (le_rfl : 1 ≤ 1)
  exact hlt1.ne (congrArg (fun μ : Measure ℕ ↦ (μ (Set.Ici 1)).toReal) heq)

end StochasticDominanceFour

end Papers.arxiv_2111_05777
