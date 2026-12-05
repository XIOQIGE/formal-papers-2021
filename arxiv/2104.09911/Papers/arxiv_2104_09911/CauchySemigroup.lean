/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Constructions
public import Papers.arxiv_2104_09911.TricrystalLaplacian

import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Similarity

/-!
# Energy Form, Hamiltonian Part, and Free Semigroup Generation

Formalization of the linear semigroup generation backbone for Subsection 3.1.1 and Erratum #2
from Angulo Pava & Plaza (`arXiv:2104.09911`):

1. **Half-line Green identity & energy form**: `tricrystalH1ToL2CLM_H2ToH1`,
   `tricrystalSecondDeriv_inner_h1`, `tricrystalLaplacianExt_inner_h1`, and `tricrystalBForm`
   (with upper/coercivity bounds).
2. **Renormalized energy inner product & invariant restriction**: `EnergySpaceRenorm`,
   `hamiltonianPart`, `restrict_generator_eq_hamiltonianPart`, and
   `mem_hamiltonianPart_energyZero_iff`.
3. **Free semigroup generation**: `exists_freeSineGordonSemigroup_of_ne_zero` (`λ ≠ 0` on
   `H¹(Y) × L²(Y)`) and `exists_freeSineGordonSemigroup_zero_subspace` (Erratum #2 repair for
   `λ = 0` on `E₀(Y) × L²(Y)`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (W1p Wkp)
open TauCeti.W1p (abs_halfLineEval_le_norm halfLineEval halfLineEval_sq_le halfLineOpens
  value_ae_eq_halfLineEval)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2ToH1L halfLineH2Val)

private lemma hl_l2_inner_eq (f g : HalfLineL2) :
    ⟪f, g⟫_ℝ = ∫ x in Ioi (0 : ℝ), (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := by
  rw [L2.inner_def]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  exact congrArg (fun S : Set ℝ ↦ ∫ x in S, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x)
    TauCeti.W1p.coe_halfLineOpens

lemma tricrystalH1ToL2CLM_H2ToH1 (u : TricrystalH2) :
    tricrystalH1ToL2CLM (tricrystalH2ToH1CLM u) = tricrystalH2ToL2CLM u := by
  ext j : 1; rw [tricrystalH1ToL2CLM_apply, tricrystalH2ToH1CLM_apply, tricrystalH2ToL2CLM_apply,
    TauCeti.Wkp.halfLineH2ValueL_apply]

private lemma linearPMap_congr_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : E →ₗ.[ℝ] E} (h : P = Q) {z : E} (hz₁ : z ∈ P.domain) (hz₂ : z ∈ Q.domain) :
    P ⟨z, hz₁⟩ = Q ⟨z, hz₂⟩ := by subst h; rfl

private lemma sum_c_halfLineEval_H2 (c : Fin 3 → ℝ) (u : TricrystalH2) :
    ∑ j : Fin 3, c j * halfLineEval ((tricrystalH2ToH1CLM u) j) 0 =
      ∑ j : Fin 3, c j * halfLineH2Val (u j) 0 :=
  Finset.sum_congr rfl fun j _ ↦ by
    rw [tricrystalH2ToH1CLM_apply, TauCeti.Wkp.halfLineH2Val_def]

/-- Mixed `H²`–`H¹` integration by parts identity on the tricrystal:
`⟪tricrystalSecondDerivCLM c u, tricrystalH1ToL2CLM v⟫ =
  ∑ j, ((c j * u_j'(0)) * (c j * v_j(0)) + c j ^ 2 * ⟪u_j', v_j'⟫)`. -/
theorem tricrystalSecondDeriv_inner_h1 (c : Fin 3 → ℝ) (u : TricrystalH2) (v : TricrystalH1) :
    ⟪tricrystalSecondDerivCLM c u, tricrystalH1ToL2CLM v⟫_ℝ =
      ∑ j : Fin 3, ((c j * halfLineH2Deriv (u j) 0) * (c j * halfLineEval (v j) 0) +
        c j ^ 2 * ⟪W1p.gradient (halfLineH2ToH1L (u j)), W1p.gradient (v j)⟫_ℝ) := by
  rw [tricrystalL2_inner_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [tricrystalSecondDerivCLM_apply, tricrystalH1ToL2CLM_apply, inner_smul_left,
    starRingEnd_apply, star_trivial, hl_l2_inner_eq, hl_l2_inner_eq]
  have h1 : -(c j ^ 2) * ∫ x in Ioi (0 : ℝ),
      (TauCeti.Wkp.halfLineH2SecondDerivL (u j) : ℝ → ℝ) x * (W1p.value (v j) : ℝ → ℝ) x =
      -(c j ^ 2) * ∫ x in Ioi (0 : ℝ),
        TauCeti.Wkp.halfLineH2SecondDeriv (u j) x * halfLineEval (v j) x :=
    congrArg (-(c j ^ 2) * ·) (integral_congr_ae <| by
      filter_upwards [value_ae_eq_halfLineEval (v j)] with x hx; rw [hx]; rfl)
  have h2 : ∫ x in Ioi (0 : ℝ),
      (W1p.gradient (halfLineH2ToH1L (u j)) : ℝ → ℝ) x * (W1p.gradient (v j) : ℝ → ℝ) x =
      ∫ x in Ioi (0 : ℝ), halfLineH2Deriv (u j) x * (W1p.gradient (v j) : ℝ → ℝ) x := by
    have hg := TauCeti.Wkp.gradient_ae_eq_halfLineH2Deriv (u j)
    rw [TauCeti.Wkp.halfLineH2DerivL_apply] at hg
    exact integral_congr_ae <| by filter_upwards [hg] with x hx; rw [hx]
  rw [h1, h2, TauCeti.Wkp.integral_secondDeriv_mul_halfLineEval (u j) (v j)]; ring

/-- Green identity on `D(T_λ)` paired against `H¹(Y)`:
`⟪T_λ (u), v⟫ = (c₀ u₀'(0)) ∑ c_j v_j(0) + ∑ c_j² ⟪u_j', v_j'⟫`. -/
theorem tricrystalLaplacianExt_inner_h1 (c : Fin 3 → ℝ) (lam : ℝ) {u : TricrystalH2}
    (hu : InTricrystalDeltaPrimeDom c lam u) (v : TricrystalH1) :
    ⟪tricrystalSecondDerivCLM c u, tricrystalH1ToL2CLM v⟫_ℝ =
      (c 0 * halfLineH2Deriv (u 0) 0) * (∑ j : Fin 3, c j * halfLineEval (v j) 0) +
        ∑ j : Fin 3, c j ^ 2 * ⟪W1p.gradient (halfLineH2ToH1L (u j)), W1p.gradient (v j)⟫_ℝ := by
  rw [tricrystalSecondDeriv_inner_h1, Finset.sum_add_distrib]
  have hu' : ∀ j : Fin 3, c j * halfLineH2Deriv (u j) 0 = c 0 * halfLineH2Deriv (u 0) 0 := by
    intro j; match j with | 0 => rfl | 1 => exact hu.1.symm | 2 => exact (hu.1.trans hu.2.1).symm
  congr 1; simp_rw [hu', ← Finset.mul_sum]

/-- Symmetric energy bilinear form on `H¹(Y)` associated with `T_λ + M I` (`γ = λ⁻¹`). -/
@[expose] def tricrystalBForm (c : Fin 3 → ℝ) (γ M : ℝ) (u₁ u₂ : TricrystalH1) : ℝ :=
  (∑ j : Fin 3, c j ^ 2 * ⟪W1p.gradient (u₁ j), W1p.gradient (u₂ j)⟫_ℝ) +
    M * ⟪tricrystalH1ToL2CLM u₁, tricrystalH1ToL2CLM u₂⟫_ℝ +
    γ * ((∑ j : Fin 3, c j * halfLineEval (u₁ j) 0) *
      (∑ j : Fin 3, c j * halfLineEval (u₂ j) 0))

/-- Equational unfolding of `tricrystalBForm`. -/
theorem tricrystalBForm_def (c : Fin 3 → ℝ) (γ M : ℝ) (u₁ u₂ : TricrystalH1) :
    tricrystalBForm c γ M u₁ u₂ =
      (∑ j : Fin 3, c j ^ 2 * ⟪W1p.gradient (u₁ j), W1p.gradient (u₂ j)⟫_ℝ) +
        M * ⟪tricrystalH1ToL2CLM u₁, tricrystalH1ToL2CLM u₂⟫_ℝ +
        γ * ((∑ j : Fin 3, c j * halfLineEval (u₁ j) 0) *
          (∑ j : Fin 3, c j * halfLineEval (u₂ j) 0)) := by
  rw [tricrystalBForm]

lemma tricrystalBForm_symm (c : Fin 3 → ℝ) (γ M : ℝ) (u₁ u₂ : TricrystalH1) :
    tricrystalBForm c γ M u₁ u₂ = tricrystalBForm c γ M u₂ u₁ := by
  dsimp only [tricrystalBForm]
  simp_rw [real_inner_comm (W1p.gradient (u₁ _)), real_inner_comm (tricrystalH1ToL2CLM u₁)]; ring

lemma tricrystalBForm_add_left (c : Fin 3 → ℝ) (γ M : ℝ) (u₁ u₂ u₃ : TricrystalH1) :
    tricrystalBForm c γ M (u₁ + u₂) u₃ =
      tricrystalBForm c γ M u₁ u₃ + tricrystalBForm c γ M u₂ u₃ := by
  have hg (j : Fin 3) : W1p.gradient ((u₁ + u₂) j) = W1p.gradient (u₁ j) + W1p.gradient (u₂ j) := by
    rw [show (u₁ + u₂) j = u₁ j + u₂ j from rfl, ← W1p.gradientL_apply, ← W1p.gradientL_apply,
      ← W1p.gradientL_apply, map_add]
  have he (j : Fin 3) : halfLineEval ((u₁ + u₂) j) 0 =
      halfLineEval (u₁ j) 0 + halfLineEval (u₂ j) 0 := W1p.halfLineEval_add (u₁ j) (u₂ j) 0
  dsimp only [tricrystalBForm]
  simp_rw [hg, he, map_add, inner_add_left, mul_add, Finset.sum_add_distrib]; ring

lemma tricrystalBForm_smul_left (c : Fin 3 → ℝ) (γ M r : ℝ) (u₁ u₂ : TricrystalH1) :
    tricrystalBForm c γ M (r • u₁) u₂ = r * tricrystalBForm c γ M u₁ u₂ := by
  have hg (j : Fin 3) : W1p.gradient ((r • u₁) j) = r • W1p.gradient (u₁ j) := by
    rw [show (r • u₁) j = r • u₁ j from rfl, ← W1p.gradientL_apply, ← W1p.gradientL_apply,
      map_smul]
  have he (j : Fin 3) : halfLineEval ((r • u₁) j) 0 = r * halfLineEval (u₁ j) 0 :=
    W1p.halfLineEval_smul r (u₁ j) 0
  dsimp only [tricrystalBForm]
  simp_rw [hg, he, map_smul, inner_smul_left, starRingEnd_apply, star_trivial,
    mul_left_comm (c _ ^ 2), mul_left_comm (c _), ← Finset.mul_sum]; ring

lemma tricrystalBForm_eq_add_mul (c : Fin 3 → ℝ) (γ M : ℝ) (u₁ u₂ : TricrystalH1) :
    tricrystalBForm c γ M u₁ u₂ =
      tricrystalBForm c γ 0 u₁ u₂ + M * ⟪tricrystalH1ToL2CLM u₁, tricrystalH1ToL2CLM u₂⟫_ℝ := by
  simp only [tricrystalBForm, zero_mul, add_zero]; ring

private lemma sum_mul_sq_le_three (a b : Fin 3 → ℝ) :
    (∑ j : Fin 3, a j * b j) ^ 2 ≤ (∑ j : Fin 3, a j ^ 2) * ∑ j : Fin 3, b j ^ 2 := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0), sq_nonneg (a 1 * b 2 - a 2 * b 1),
    sq_nonneg (a 0 * b 2 - a 2 * b 0)]

lemma tricrystalBForm_upper (c : Fin 3 → ℝ) (γ : ℝ) {M : ℝ} (hM : 0 ≤ M) (u : TricrystalH1) :
    tricrystalBForm c γ M u u ≤
      (∑ j : Fin 3, c j ^ 2 + M + |γ| * ∑ j : Fin 3, c j ^ 2) * ‖u‖ ^ 2 := by
  let S2 : ℝ := ∑ j : Fin 3, c j ^ 2
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgrad : ∑ j : Fin 3, c j ^ 2 * ‖W1p.gradient (u j)‖ ^ 2 ≤ S2 * ‖u‖ ^ 2 := by
    refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm
    have h1 : ‖W1p.gradient (u j)‖ ^ 2 ≤ ‖u j‖ ^ 2 := by
      rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; linarith [sq_nonneg ‖W1p.value (u j)‖]
    have h2 : ‖u j‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun i : Fin 3 ↦ ‖u i‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    exact h1.trans h2
  have hval : M * ‖tricrystalH1ToL2CLM u‖ ^ 2 ≤ M * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_tricrystalH1ToL2CLM_le u) 2) hM
  have hsum : ∑ j : Fin 3, (halfLineEval (u j) 0) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun j _ ↦ (sq_abs _).symm.trans_le
      (pow_le_pow_left₀ (abs_nonneg _) (abs_halfLineEval_le_norm (u j) le_rfl) 2)
  have hbdry : γ * (∑ j : Fin 3, c j * halfLineEval (u j) 0) ^ 2 ≤ |γ| * S2 * ‖u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self γ) (sq_nonneg _)).trans <|
      (mul_le_mul_of_nonneg_left ((sum_mul_sq_le_three c _).trans
        (mul_le_mul_of_nonneg_left hsum hS2)) (abs_nonneg _)).trans_eq (by ring)
  have hb_eq : tricrystalBForm c γ M u u =
      (∑ j : Fin 3, c j ^ 2 * ‖W1p.gradient (u j)‖ ^ 2) + M * ‖tricrystalH1ToL2CLM u‖ ^ 2 +
        γ * (∑ j : Fin 3, c j * halfLineEval (u j) 0) ^ 2 := by
    simp only [tricrystalBForm, real_inner_self_eq_norm_sq, sq]
  rw [hb_eq]; linarith

lemma tricrystalBForm_coercive_of_shift (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (γ : ℝ) :
    let cmin := min (c 0 ^ 2) (min (c 1 ^ 2) (c 2 ^ 2))
    let S2 := ∑ j : Fin 3, c j ^ 2
    let α := cmin / (2 * (|γ| * S2 + 1))
    let M₀ := |γ| * S2 * α⁻¹ + 1
    ∀ M ≥ M₀, ∀ u : TricrystalH1, min (cmin / 2) 1 * ‖u‖ ^ 2 ≤ tricrystalBForm c γ M u u := by
  dsimp only; intro M hM u
  let cmin := min (c 0 ^ 2) (min (c 1 ^ 2) (c 2 ^ 2))
  let S2 := ∑ j : Fin 3, c j ^ 2
  have hcmin : 0 < cmin := lt_min (sq_pos_of_ne_zero (hc 0))
    (lt_min (sq_pos_of_ne_zero (hc 1)) (sq_pos_of_ne_zero (hc 2)))
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let α := cmin / (2 * (|γ| * S2 + 1))
  have hα : 0 < α := div_pos hcmin (by positivity)
  have hα_bd : |γ| * S2 * α ≤ cmin / 2 := calc
    |γ| * S2 * α ≤ (|γ| * S2 + 1) * (cmin / (2 * (|γ| * S2 + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) hα.le
    _ = cmin / 2 := by field_simp [(by positivity : |γ| * S2 + 1 ≠ 0)]
  have hgrad_lb : cmin * ‖tricrystalH1DerivCLM u‖ ^ 2 ≤
      ∑ j : Fin 3, c j ^ 2 * ‖W1p.gradient (u j)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [tricrystalH1DerivCLM_apply]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hag : ∑ j : Fin 3, (halfLineEval (u j) 0) ^ 2 ≤
      α * ‖tricrystalH1DerivCLM u‖ ^ 2 + α⁻¹ * ‖tricrystalH1ToL2CLM u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [tricrystalH1DerivCLM_apply, tricrystalH1ToL2CLM_apply]
    refine (halfLineEval_sq_le (u j) le_rfl).trans ?_
    have hsq : 2 * (α * ‖W1p.gradient (u j)‖) * ‖W1p.value (u j)‖ ≤
        (α * ‖W1p.gradient (u j)‖) ^ 2 + ‖W1p.value (u j)‖ ^ 2 := by
      nlinarith [sq_nonneg (α * ‖W1p.gradient (u j)‖ - ‖W1p.value (u j)‖)]
    calc 2 * ‖W1p.value (u j)‖ * ‖W1p.gradient (u j)‖
        = (2 * (α * ‖W1p.gradient (u j)‖) * ‖W1p.value (u j)‖) / α := by field_simp [hα.ne']
      _ ≤ ((α * ‖W1p.gradient (u j)‖) ^ 2 + ‖W1p.value (u j)‖ ^ 2) / α :=
        div_le_div_of_nonneg_right hsq hα.le
      _ = α * ‖W1p.gradient (u j)‖ ^ 2 + α⁻¹ * ‖W1p.value (u j)‖ ^ 2 := by field_simp [hα.ne']
  have hbdry : |γ| * (∑ j : Fin 3, c j * halfLineEval (u j) 0) ^ 2 ≤
      |γ| * S2 * α * ‖tricrystalH1DerivCLM u‖ ^ 2 +
        |γ| * S2 * α⁻¹ * ‖tricrystalH1ToL2CLM u‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left ((sum_mul_sq_le_three c _).trans
      (mul_le_mul_of_nonneg_left hag hS2)) (abs_nonneg _)).trans_eq (by ring)
  have hneg : -(γ * (∑ j : Fin 3, c j * halfLineEval (u j) 0) ^ 2) ≤
      |γ| * (∑ j : Fin 3, c j * halfLineEval (u j) 0) ^ 2 :=
    (neg_le_abs _).trans_eq (by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (∑ j : Fin 3, c j * halfLineEval (u j) 0))])
  have hb_eq : tricrystalBForm c γ M u u =
      (∑ j : Fin 3, c j ^ 2 * ‖W1p.gradient (u j)‖ ^ 2) + M * ‖tricrystalH1ToL2CLM u‖ ^ 2 +
        γ * (∑ j : Fin 3, c j * halfLineEval (u j) 0) ^ 2 := by
    simp only [tricrystalBForm, real_inner_self_eq_norm_sq, sq]
  rw [hb_eq, tricrystalH1_norm_sq_eq u]
  have h1 : min (cmin / 2) 1 * (‖tricrystalH1ToL2CLM u‖ ^ 2 + ‖tricrystalH1DerivCLM u‖ ^ 2) ≤
      (cmin / 2) * ‖tricrystalH1DerivCLM u‖ ^ 2 + 1 * ‖tricrystalH1ToL2CLM u‖ ^ 2 := by
    nlinarith [min_le_left (cmin / 2) 1, min_le_right (cmin / 2) 1,
      sq_nonneg ‖tricrystalH1ToL2CLM u‖, sq_nonneg ‖tricrystalH1DerivCLM u‖]
  have h2 : |γ| * S2 * α * ‖tricrystalH1DerivCLM u‖ ^ 2 ≤
      (cmin / 2) * ‖tricrystalH1DerivCLM u‖ ^ 2 := mul_le_mul_of_nonneg_right hα_bd (sq_nonneg _)
  have h3 : (1 + |γ| * S2 * α⁻¹) * ‖tricrystalH1ToL2CLM u‖ ^ 2 ≤
      M * ‖tricrystalH1ToL2CLM u‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

private lemma tricrystalBForm_energy_bounds (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (γ : ℝ) :
    let cmin := min (c 0 ^ 2) (min (c 1 ^ 2) (c 2 ^ 2))
    let S2 := ∑ j : Fin 3, c j ^ 2
    let α := cmin / (2 * (|γ| * S2 + 1))
    let M₀ := |γ| * S2 * α⁻¹ + 1
    ∀ M ≥ M₀, 0 < M ∧
      (∃ δ > 0, ∀ w : TricrystalEnergySpace,
        δ * ‖w‖ ^ 2 ≤ tricrystalBForm c γ M w.ofLp.1 w.ofLp.1 + ‖w.ofLp.2‖ ^ 2) ∧
      (∃ K > 0, ∀ w : TricrystalEnergySpace,
        tricrystalBForm c γ M w.ofLp.1 w.ofLp.1 + ‖w.ofLp.2‖ ^ 2 ≤ K * ‖w‖ ^ 2) := by
  dsimp only; intro M hM
  let cmin := min (c 0 ^ 2) (min (c 1 ^ 2) (c 2 ^ 2))
  let S2 := ∑ j : Fin 3, c j ^ 2
  have hcmin : 0 < cmin := lt_min (sq_pos_of_ne_zero (hc 0))
    (lt_min (sq_pos_of_ne_zero (hc 1)) (sq_pos_of_ne_zero (hc 2)))
  have hS2 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM_pos : 0 < M := by
    have : 0 ≤ |γ| * S2 * (cmin / (2 * (|γ| * S2 + 1)))⁻¹ := by positivity
    linarith
  let δ := min (cmin / 2) 1
  let K := max (S2 + M + |γ| * S2) 1
  refine ⟨hM_pos, ⟨δ, lt_min (half_pos hcmin) zero_lt_one, fun w ↦ ?_⟩,
    ⟨K, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun w ↦ ?_⟩⟩
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    have h1 := tricrystalBForm_coercive_of_shift c hc γ M hM w.ofLp.1
    have h2 : δ * ‖w.ofLp.2‖ ^ 2 ≤ 1 * ‖w.ofLp.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    change δ * (‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2) ≤ _; linarith
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    have h1 := tricrystalBForm_upper c γ hM_pos.le w.ofLp.1
    have h2 : (S2 + M + |γ| * S2) * ‖w.ofLp.1‖ ^ 2 ≤ K * ‖w.ofLp.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have h3 : ‖w.ofLp.2‖ ^ 2 ≤ K * ‖w.ofLp.2‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (le_max_right _ _)
    change _ ≤ K * (‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2); linarith

private structure RenormSpec where
  W : Submodule ℝ TricrystalEnergySpace
  hWc : IsClosed (W : Set TricrystalEnergySpace)
  c : Fin 3 → ℝ
  γ : ℝ
  M : ℝ
  δ : ℝ
  K : ℝ
  hδ : 0 < δ
  hK : 0 < K
  hcoerc : ∀ w ∈ W, δ * ‖w‖ ^ 2 ≤ tricrystalBForm c γ M w.ofLp.1 w.ofLp.1 + ‖w.ofLp.2‖ ^ 2
  hbdd : ∀ w ∈ W, tricrystalBForm c γ M w.ofLp.1 w.ofLp.1 + ‖w.ofLp.2‖ ^ 2 ≤ K * ‖w‖ ^ 2

private structure EnergySpaceRenorm (P : RenormSpec) where
  val : P.W

namespace EnergySpaceRenorm

private def equiv {P : RenormSpec} : EnergySpaceRenorm P ≃ P.W :=
  ⟨(·.val), (⟨·⟩), fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instAddCommGroup {P : RenormSpec} : AddCommGroup (EnergySpaceRenorm P) :=
  equiv.addCommGroup

private def addEquiv {P : RenormSpec} : EnergySpaceRenorm P ≃+ P.W where
  toEquiv := equiv
  map_add' _ _ := rfl

private instance instModule {P : RenormSpec} : Module ℝ (EnergySpaceRenorm P) :=
  addEquiv.module ℝ

private def linearEquiv {P : RenormSpec} : EnergySpaceRenorm P ≃ₗ[ℝ] P.W where
  toFun := equiv; invFun := equiv.symm; map_add' _ _ := rfl
  map_smul' r x := by
    change equiv (equiv.symm (r • equiv x)) = r • equiv x
    rw [equiv.apply_symm_apply]
  left_inv := equiv.left_inv; right_inv := equiv.right_inv

private def rawInner {P : RenormSpec} (x y : EnergySpaceRenorm P) : ℝ :=
  tricrystalBForm P.c P.γ P.M (x.val : TricrystalEnergySpace).ofLp.1
      (y.val : TricrystalEnergySpace).ofLp.1 +
    ⟪(x.val : TricrystalEnergySpace).ofLp.2, (y.val : TricrystalEnergySpace).ofLp.2⟫_ℝ

private lemma rawInner_symm {P : RenormSpec} (x y : EnergySpaceRenorm P) :
    rawInner x y = rawInner y x := by
  simp only [rawInner, tricrystalBForm_symm, real_inner_comm]

private lemma rawInner_add_left {P : RenormSpec} (x y z : EnergySpaceRenorm P) :
    rawInner (x + y) z = rawInner x z + rawInner y z := by
  simp only [rawInner, show (x + y).val = x.val + y.val from rfl, Submodule.coe_add,
    WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, tricrystalBForm_add_left, inner_add_left]; ring

private lemma rawInner_smul_left {P : RenormSpec} (x y : EnergySpaceRenorm P) (r : ℝ) :
    rawInner (r • x) y = r * rawInner x y := by
  have hx : ((r • x).val : TricrystalEnergySpace) = r • (x.val : TricrystalEnergySpace) := by
    change (equiv (equiv.symm (r • equiv x)) : TricrystalEnergySpace) = _
    rw [equiv.apply_symm_apply]; rfl
  simp only [rawInner, hx, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
    tricrystalBForm_smul_left, inner_smul_left, starRingEnd_apply, star_trivial, mul_add]

private lemma rawInner_self_bounds {P : RenormSpec} (x : EnergySpaceRenorm P) :
    P.δ * ‖(x.val : TricrystalEnergySpace)‖ ^ 2 ≤ rawInner x x ∧
      rawInner x x ≤ P.K * ‖(x.val : TricrystalEnergySpace)‖ ^ 2 := by
  rw [rawInner, real_inner_self_eq_norm_sq]
  exact ⟨P.hcoerc x.val x.val.2, P.hbdd x.val x.val.2⟩

@[instance_reducible]
private def core {P : RenormSpec} : InnerProductSpace.Core ℝ (EnergySpaceRenorm P) where
  inner := rawInner
  conj_inner_symm x y := by simp only [starRingEnd_apply, star_trivial, rawInner_symm]
  re_inner_nonneg x :=
    (mul_nonneg P.hδ.le (sq_nonneg _)).trans (rawInner_self_bounds x).1
  definite x hx := by
    have hle := (rawInner_self_bounds x).1; change rawInner x x = 0 at hx
    have hnsq : ‖(x.val : TricrystalEnergySpace)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(x.val : TricrystalEnergySpace)‖, P.hδ]
    exact equiv.injective (Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)))
  add_left := rawInner_add_left
  smul_left x y r := by rw [starRingEnd_apply, star_trivial]; exact rawInner_smul_left x y r

private lemma addGroupNorm_triangle {P : RenormSpec} (x y : EnergySpaceRenorm P) :
    Real.sqrt (rawInner (x + y) (x + y)) ≤
      Real.sqrt (rawInner x x) + Real.sqrt (rawInner y y) := by
  let _ : NormedAddCommGroup (EnergySpaceRenorm P) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ core
  exact norm_add_le x y

private instance instNormedAddCommGroup {P : RenormSpec} :
    NormedAddCommGroup (EnergySpaceRenorm P) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x ↦ Real.sqrt (rawInner x x)
      map_zero' := by
        have hv0 : ((0 : EnergySpaceRenorm P).val : TricrystalEnergySpace) = 0 := by
          change (equiv (equiv.symm 0) : TricrystalEnergySpace) = 0
          rw [equiv.apply_symm_apply]; rfl
        rw [rawInner, hv0]
        simp [tricrystalBForm, ← W1p.gradientL_apply]
      neg' := fun x ↦ by
        rw [show rawInner (-x) (-x) = rawInner x x from by
          rw [show (-x : EnergySpaceRenorm P) = (-1 : ℝ) • x from (neg_one_smul ℝ x).symm,
            rawInner_smul_left, rawInner_symm, rawInner_smul_left, rawInner_symm]; ring]
      add_le' := addGroupNorm_triangle
      eq_zero_of_map_eq_zero' := fun x hx ↦
        core.definite x ((Real.sqrt_eq_zero (core.re_inner_nonneg x)).mp hx) }

private instance instInnerProductSpace {P : RenormSpec} :
    InnerProductSpace ℝ (EnergySpaceRenorm P) where
  inner := rawInner
  norm_smul_le r x := by
    change Real.sqrt (rawInner (r • x) (r • x)) ≤ ‖r‖ * Real.sqrt (rawInner x x)
    have hrr : rawInner (r • x) (r • x) = r ^ 2 * rawInner x x := by
      rw [rawInner_smul_left, rawInner_symm, rawInner_smul_left, rawInner_symm]; ring
    rw [hrr, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  norm_sq_eq_re_inner x := Real.sq_sqrt (core.re_inner_nonneg x)
  conj_inner_symm := core.conj_inner_symm
  add_left := core.add_left
  smul_left := core.smul_left

private def toSubmoduleCLE {P : RenormSpec} : EnergySpaceRenorm P ≃L[ℝ] P.W :=
  linearEquiv.toContinuousLinearEquivOfBounds (Real.sqrt P.δ⁻¹) (Real.sqrt P.K)
    (fun x ↦ (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp <| by
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr P.hδ.le)]
      have hx : ‖x‖ ^ 2 = rawInner x x := Real.sq_sqrt (core.re_inner_nonneg x)
      change ‖(x.val : TricrystalEnergySpace)‖ ^ 2 ≤ P.δ⁻¹ * ‖x‖ ^ 2
      rw [hx, mul_comm, ← div_eq_mul_inv, le_div_iff₀ P.hδ, mul_comm]
      exact (rawInner_self_bounds x).1)
    (fun x ↦ (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp <| by
      rw [mul_pow, Real.sq_sqrt P.hK.le]
      have hsq : ‖(linearEquiv.symm x : EnergySpaceRenorm P)‖ ^ 2 =
          rawInner (linearEquiv.symm x) (linearEquiv.symm x) :=
        Real.sq_sqrt (core.re_inner_nonneg _)
      change ‖(linearEquiv.symm x : EnergySpaceRenorm P)‖ ^ 2 ≤
        P.K * ‖(x : TricrystalEnergySpace)‖ ^ 2
      rw [hsq]
      exact (rawInner_self_bounds (linearEquiv.symm x)).2)

private lemma coe_toSubmoduleCLE {P : RenormSpec} (x : EnergySpaceRenorm P) :
    toSubmoduleCLE x = x.val := rfl

private instance instCompleteSpace {P : RenormSpec} : CompleteSpace (EnergySpaceRenorm P) := by
  have : CompleteSpace P.W := P.hWc.completeSpace_coe
  let e : EnergySpaceRenorm P ≃L[ℝ] P.W := toSubmoduleCLE
  exact Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (α := P.W)
      ((e : EnergySpaceRenorm P →L[ℝ] P.W).uniformContinuous.comp_cauchySeq hu)
    exact ⟨e.symm x, (e.symm.continuous.continuousAt.tendsto.comp hx).congr'
      (Eventually.of_forall fun n ↦ e.symm_apply_apply (u n))⟩

end EnergySpaceRenorm

lemma mem_hamiltonian_vadd_domain_iff (B : TricrystalL2 →L[ℝ] TricrystalL2)
    (c : Fin 3 → ℝ) (lam : ℝ) (w : TricrystalEnergySpace) :
    w ∈ (hamiltonianGenerator (B.toLinearMap +ᵥ tricrystalLaplacianExt c lam)).domain ↔
      ∃ (uH2 : TricrystalH2) (v₁ : TricrystalH1), InTricrystalDeltaPrimeDom c lam uH2 ∧
        w = WithLp.toLp 2 (tricrystalH2ToH1CLM uH2, tricrystalH1ToL2CLM v₁) := by
  rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff, LinearPMap.vadd_domain,
    tricrystalLaplacianExt_domain]
  constructor
  · rintro ⟨hu, ⟨v₁, hv₁⟩⟩
    obtain ⟨uH2, huH2, hu_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hu
    rw [ContinuousLinearMap.coe_coe] at hv₁
    exact ⟨uH2, v₁, huH2, WithLp.ofLp_injective 2 (Prod.ext (injective_tricrystalH1ToL2CLM
      ((tricrystalH1ToL2CLM_H2ToH1 uH2).symm ▸ hu_eq.symm)) hv₁.symm)⟩
  · rintro ⟨uH2, v₁, huH2, rfl⟩
    refine ⟨?_, ⟨v₁, rfl⟩⟩; rw [tricrystalH1ToL2CLM_H2ToH1]
    exact (mem_tricrystalDeltaPrimeDom_iff c lam _).mpr ⟨uH2, huH2, rfl⟩

lemma hamiltonian_vadd_apply (B : TricrystalL2 →L[ℝ] TricrystalL2)
    (c : Fin 3 → ℝ) (lam : ℝ) {uH2 : TricrystalH2} (huH2 : InTricrystalDeltaPrimeDom c lam uH2)
    (v₁ : TricrystalH1)
    (hw : WithLp.toLp 2 (tricrystalH2ToH1CLM uH2, tricrystalH1ToL2CLM v₁) ∈
      (hamiltonianGenerator (B.toLinearMap +ᵥ tricrystalLaplacianExt c lam)).domain) :
    hamiltonianGenerator (B.toLinearMap +ᵥ tricrystalLaplacianExt c lam) ⟨_, hw⟩ =
      WithLp.toLp 2 (v₁, -(B (tricrystalH2ToL2CLM uH2) + tricrystalSecondDerivCLM c uH2)) := by
  have hdom₀ : tricrystalH2ToL2CLM uH2 ∈ (tricrystalLaplacianExt c lam).domain :=
    tricrystalLaplacianExt_domain c lam ▸
      (mem_tricrystalDeltaPrimeDom_iff c lam _).mpr ⟨uH2, huH2, rfl⟩
  have hu_dom : tricrystalH1ToL2CLM (tricrystalH2ToH1CLM uH2) ∈
      (B.toLinearMap +ᵥ tricrystalLaplacianExt c lam).domain := by
    rwa [LinearPMap.vadd_domain, tricrystalH1ToL2CLM_H2ToH1]
  rw [hamiltonianGenerator_apply hu_dom hw]
  refine congrArg (fun z ↦ WithLp.toLp 2 (v₁, -z)) ?_
  change B (tricrystalH1ToL2CLM (tricrystalH2ToH1CLM uH2)) +
      tricrystalLaplacianExt c lam ⟨tricrystalH1ToL2CLM (tricrystalH2ToH1CLM uH2), _⟩ = _
  rw [show (⟨tricrystalH1ToL2CLM (tricrystalH2ToH1CLM uH2), _⟩ :
      (tricrystalLaplacianExt c lam).domain) = ⟨tricrystalH2ToL2CLM uH2, hdom₀⟩ from
    Subtype.ext (tricrystalH1ToL2CLM_H2ToH1 uH2), tricrystalH1ToL2CLM_H2ToH1,
    tricrystalLaplacianExt_apply hdom₀]

private def hamiltonianShiftCLM (M : ℝ) : TricrystalEnergySpace →L[ℝ] TricrystalEnergySpace where
  toFun w := WithLp.toLp 2 (0, M • tricrystalH1ToL2CLM w.ofLp.1)
  map_add' w₁ w₂ := WithLp.ofLp_injective 2 <| Prod.ext (by simp) <| by
    change M • tricrystalH1ToL2CLM (w₁.ofLp.1 + w₂.ofLp.1) = _
    rw [map_add, smul_add]; rfl
  map_smul' r w := WithLp.ofLp_injective 2 <| Prod.ext (by simp) <| by
    change M • tricrystalH1ToL2CLM (r • w.ofLp.1) = _
    rw [map_smul, smul_comm]; rfl
  cont := (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk
    ((continuous_const_smul M).comp (tricrystalH1ToL2CLM.continuous.comp
      (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)))))

private lemma vadd_hamiltonianShift_eq_hamiltonianGenerator (M : ℝ) (c : Fin 3 → ℝ) (lam : ℝ) :
    (hamiltonianShiftCLM M).toLinearMap +ᵥ
        hamiltonianGenerator ((M • ContinuousLinearMap.id ℝ TricrystalL2).toLinearMap +ᵥ
          tricrystalLaplacianExt c lam) =
      hamiltonianGenerator (tricrystalLaplacianExt c lam) := by
  let B := M • ContinuousLinearMap.id ℝ TricrystalL2
  refine LinearPMap.ext ?_ fun w hw₁ hw₂ ↦ ?_
  · rw [LinearPMap.vadd_domain, hamiltonianGenerator_domain, hamiltonianGenerator_domain,
      LinearPMap.vadd_domain]
  · obtain ⟨uH2, v₁, huH2, rfl⟩ := (mem_hamiltonian_vadd_domain_iff B c lam w).mp hw₁
    have hw_0 : WithLp.toLp 2 (tricrystalH2ToH1CLM uH2, tricrystalH1ToL2CLM v₁) ∈
        (hamiltonianGenerator ((0 : TricrystalL2 →L[ℝ] TricrystalL2).toLinearMap +ᵥ
          tricrystalLaplacianExt c lam)).domain :=
      (mem_hamiltonian_vadd_domain_iff 0 c lam _).mpr ⟨uH2, v₁, huH2, rfl⟩
    have h0eq : (0 : TricrystalL2 →L[ℝ] TricrystalL2).toLinearMap +ᵥ
        tricrystalLaplacianExt c lam = tricrystalLaplacianExt c lam := zero_vadd _ _
    rw [LinearPMap.vadd_apply, hamiltonian_vadd_apply B c lam huH2 v₁ hw₁,
      linearPMap_congr_apply (congrArg hamiltonianGenerator h0eq.symm) hw₂ hw_0,
      hamiltonian_vadd_apply 0 c lam huH2 v₁ hw_0]
    apply WithLp.ofLp_injective 2; refine Prod.ext (by simp [hamiltonianShiftCLM]) ?_
    change M • tricrystalH1ToL2CLM (tricrystalH2ToH1CLM uH2) +
        -(M • tricrystalH2ToL2CLM uH2 + tricrystalSecondDerivCLM c uH2) =
      -(0 + tricrystalSecondDerivCLM c uH2)
    rw [tricrystalH1ToL2CLM_H2ToH1, zero_add]; abel

/-- Restriction ("part") of `hamiltonianGenerator L` to a closed subspace
`W ≤ TricrystalEnergySpace`. -/
def hamiltonianPart (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (W : Submodule ℝ TricrystalEnergySpace) : W →ₗ.[ℝ] W where
  domain :=
    { carrier := {w : W | ∃ hw : (w : TricrystalEnergySpace) ∈ (hamiltonianGenerator L).domain,
        hamiltonianGenerator L ⟨w, hw⟩ ∈ W}
      zero_mem' := ⟨(hamiltonianGenerator L).domain.zero_mem, by
        change (hamiltonianGenerator L) 0 ∈ W; rw [LinearPMap.map_zero]; exact W.zero_mem⟩
      add_mem' {w₁ w₂} h₁ h₂ := ⟨(hamiltonianGenerator L).domain.add_mem h₁.1 h₂.1, by
        have hs : (⟨((w₁ + w₂ : W) : TricrystalEnergySpace),
            (hamiltonianGenerator L).domain.add_mem h₁.1 h₂.1⟩ :
            (hamiltonianGenerator L).domain) = ⟨w₁, h₁.1⟩ + ⟨w₂, h₂.1⟩ := rfl
        rw [hs, LinearPMap.map_add]; exact W.add_mem h₁.2 h₂.2⟩
      smul_mem' r {w} hw := ⟨(hamiltonianGenerator L).domain.smul_mem r hw.1, by
        have hs : (⟨((r • w : W) : TricrystalEnergySpace),
            (hamiltonianGenerator L).domain.smul_mem r hw.1⟩ :
            (hamiltonianGenerator L).domain) = r • ⟨w, hw.1⟩ := rfl
        rw [hs, LinearPMap.map_smul]; exact W.smul_mem r hw.2⟩ }
  toFun :=
    { toFun := fun w ↦ ⟨hamiltonianGenerator L ⟨(w.1 : TricrystalEnergySpace), w.2.choose⟩,
        w.2.choose_spec⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext <| by
        have hs : (⟨((w₁.1 + w₂.1 : W) : TricrystalEnergySpace), (w₁ + w₂).2.choose⟩ :
            (hamiltonianGenerator L).domain) = ⟨w₁.1, w₁.2.choose⟩ + ⟨w₂.1, w₂.2.choose⟩ := rfl
        exact (congrArg (hamiltonianGenerator L) hs).trans (LinearPMap.map_add _ _ _)
      map_smul' := fun r w ↦ Subtype.ext <| by
        have hs : (⟨((r • w.1 : W) : TricrystalEnergySpace), (r • w).2.choose⟩ :
            (hamiltonianGenerator L).domain) = r • ⟨w.1, w.2.choose⟩ := rfl
        exact (congrArg (hamiltonianGenerator L) hs).trans (LinearPMap.map_smul _ _ _) }

theorem mem_hamiltonianPart_domain_iff (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (W : Submodule ℝ TricrystalEnergySpace) (w : W) :
    w ∈ (hamiltonianPart L W).domain ↔
      ∃ hw : (w : TricrystalEnergySpace) ∈ (hamiltonianGenerator L).domain,
        hamiltonianGenerator L ⟨w, hw⟩ ∈ W := Iff.rfl

theorem coe_hamiltonianPart_apply (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (W : Submodule ℝ TricrystalEnergySpace) {w : W} (hw : w ∈ (hamiltonianPart L W).domain)
    (hw_amb : (w : TricrystalEnergySpace) ∈ (hamiltonianGenerator L).domain) :
    ((hamiltonianPart L W ⟨w, hw⟩ : W) : TricrystalEnergySpace) =
      hamiltonianGenerator L ⟨w, hw_amb⟩ :=
  congrArg (hamiltonianGenerator L) (Subtype.ext rfl)

theorem restrict_generator_eq_hamiltonianPart {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    {W : Submodule ℝ TricrystalEnergySpace} (hWc : IsClosed (W : Set TricrystalEnergySpace))
    (S : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S.generator = hamiltonianGenerator L)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) :
    (S.restrict W hW).generator = hamiltonianPart L W := by
  rw [S.restrict_generator W hW hWc]
  have hinv := (S.generator_isInvariant_of_isClosed W hW hWc).apply_mem
  refine LinearPMap.ext ?_ fun w hw₁ hw₂ ↦ Subtype.ext ?_
  · ext w; rw [LinearPMap.restrict_domain, Submodule.mem_comap, W.coe_subtype, hgen,
      mem_hamiltonianPart_domain_iff]
    refine ⟨fun hw ↦ ?_, fun ⟨hw, _⟩ ↦ hw⟩
    have hwS : (w : TricrystalEnergySpace) ∈ S.generator.domain := hgen.symm ▸ hw
    have himg := hinv ⟨w, hwS⟩ w.2; rw [linearPMap_congr_apply hgen hwS hw] at himg
    exact ⟨hw, himg⟩
  · rw [LinearPMap.coe_restrict_apply, coe_hamiltonianPart_apply L W hw₂ hw₂.choose]
    exact linearPMap_congr_apply hgen _ hw₂.choose

theorem mem_hamiltonianPart_energyZero_iff (c : Fin 3 → ℝ) (lam : ℝ)
    (w : energyZeroProductSubspace c) :
    w ∈ (hamiltonianPart (tricrystalLaplacianExt c lam) (energyZeroProductSubspace c)).domain ↔
      tricrystalH1ToL2CLM (w : TricrystalEnergySpace).ofLp.1 ∈ tricrystalDeltaPrimeDom c lam ∧
        ∃ v₁ ∈ energyZeroSubspace c,
          tricrystalH1ToL2CLM v₁ = (w : TricrystalEnergySpace).ofLp.2 := by
  rw [mem_hamiltonianPart_domain_iff]; constructor
  · rintro ⟨hw, hmem⟩
    have hm := (mem_energyOpDomain_iff _ _).mp ((hamiltonianGenerator_domain _).symm ▸ hw)
    obtain ⟨v₁, hv₁⟩ := hm.2; rw [ContinuousLinearMap.coe_coe] at hv₁
    have hw_eq : (w : TricrystalEnergySpace) =
        WithLp.toLp 2 ((w : TricrystalEnergySpace).ofLp.1, tricrystalH1ToL2CLM v₁) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl hv₁.symm)
    have hdom := hw_eq ▸ hw
    have happ : hamiltonianGenerator (tricrystalLaplacianExt c lam) ⟨w, hw⟩ =
        WithLp.toLp 2 (v₁, -(tricrystalLaplacianExt c lam ⟨_, hm.1⟩)) := by
      rw [show (⟨(w : TricrystalEnergySpace), hw⟩ : _) = ⟨_, hdom⟩ from Subtype.ext hw_eq,
        hamiltonianGenerator_apply hm.1 hdom]
    rw [happ, mem_energyZeroProductSubspace_iff] at hmem
    exact ⟨tricrystalLaplacianExt_domain c lam ▸ hm.1, v₁, hmem, hv₁⟩
  · rintro ⟨hu, v₁, hv₁, hv₁_eq⟩
    have hw : (w : TricrystalEnergySpace) ∈
        (hamiltonianGenerator (tricrystalLaplacianExt c lam)).domain := by
      rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff, tricrystalLaplacianExt_domain]
      exact ⟨hu, ⟨v₁, hv₁_eq⟩⟩
    refine ⟨hw, ?_⟩
    have hw_eq : (w : TricrystalEnergySpace) =
        WithLp.toLp 2 ((w : TricrystalEnergySpace).ofLp.1, tricrystalH1ToL2CLM v₁) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl hv₁_eq.symm)
    have hu' : tricrystalH1ToL2CLM (w : TricrystalEnergySpace).ofLp.1 ∈
        (tricrystalLaplacianExt c lam).domain := tricrystalLaplacianExt_domain c lam ▸ hu
    have hdom := hw_eq ▸ hw
    rw [show (⟨(w : TricrystalEnergySpace), hw⟩ : _) = ⟨_, hdom⟩ from Subtype.ext hw_eq,
      hamiltonianGenerator_apply hu' hdom, mem_energyZeroProductSubspace_iff]; exact hv₁

private lemma tricrystalLaplacianExt_solve_shift (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (lam : ℝ)
    {r : ℝ} (hr : 0 < r) (hdenom : lam * Real.sqrt r + ∑ j : Fin 3, |c j| ≠ 0)
    (y : TricrystalL2) :
    ∃ uH2 : TricrystalH2, InTricrystalDeltaPrimeDom c lam uH2 ∧
      tricrystalSecondDerivCLM c uH2 + r • tricrystalH2ToL2CLM uH2 = y := by
  let α := Real.sqrt r; have hα : 0 < α := Real.sqrt_pos.mpr hr
  have hR := isResolventAt_tricrystalLaplacianExt c hc lam α hα hdenom
  obtain ⟨uH2, huH2, huH2_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp
    (tricrystalLaplacianExt_domain c lam ▸ hR.mem_domain (-y))
  have hval : (-tricrystalExtResolventCLM c hc lam α hα) (-y) = tricrystalH2ToL2CLM uH2 :=
    huH2_eq.symm
  have happ : tricrystalLaplacianExt c lam
      ⟨(-tricrystalExtResolventCLM c hc lam α hα) (-y), hR.mem_domain (-y)⟩ =
      tricrystalSecondDerivCLM c uH2 := by
    rw [show (⟨_, hR.mem_domain (-y)⟩ : (tricrystalLaplacianExt c lam).domain) =
      ⟨tricrystalH2ToL2CLM uH2, hval ▸ hR.mem_domain (-y)⟩ from Subtype.ext hval,
      tricrystalLaplacianExt_apply]
  have heq := congrArg Neg.neg (hR.smul_sub_apply (-y))
  rw [happ, hval, neg_smul, neg_sub, neg_neg, sub_neg_eq_add, Real.sq_sqrt hr.le] at heq
  exact ⟨uH2, huH2, heq⟩

private def renormPartOp (P : RenormSpec) (lam : ℝ) :
    EnergySpaceRenorm P →ₗ.[ℝ] EnergySpaceRenorm P :=
  let e : EnergySpaceRenorm P ≃L[ℝ] P.W := EnergySpaceRenorm.toSubmoduleCLE
  let L_M := (P.M • ContinuousLinearMap.id ℝ TricrystalL2).toLinearMap +ᵥ
    tricrystalLaplacianExt P.c lam
  let A_amb := hamiltonianPart L_M P.W
  { domain := A_amb.domain.comap e.toLinearMap
    toFun :=
      { toFun := fun x ↦ e.symm (A_amb ⟨e x.1, Submodule.mem_comap.mp x.2⟩)
        map_add' := fun x₁ x₂ ↦ e.injective <| by
          simp only [e.apply_symm_apply, e.map_add, ← A_amb.map_add]
          exact congrArg A_amb (Subtype.ext (e.map_add x₁.1 x₂.1))
        map_smul' := fun r x ↦ e.injective <| by
          simp only [e.apply_symm_apply, RingHom.id_apply, e.map_smul, ← A_amb.map_smul]
          exact congrArg A_amb (Subtype.ext (e.map_smul r x.1)) } }

private lemma renormPartOp_mk (P : RenormSpec) (lam : ℝ) (U : Submodule ℝ TricrystalH1)
    (hU : ∀ w : TricrystalEnergySpace, w ∈ P.W ↔ w.ofLp.1 ∈ U)
    (uH2 : TricrystalH2) (v₁ : TricrystalH1) (huH2 : InTricrystalDeltaPrimeDom P.c lam uH2)
    (hu_mem : tricrystalH2ToH1CLM uH2 ∈ U) (hv₁_mem : v₁ ∈ U) :
    let e : EnergySpaceRenorm P ≃L[ℝ] P.W := EnergySpaceRenorm.toSubmoduleCLE
    let w : P.W := ⟨WithLp.toLp 2 (tricrystalH2ToH1CLM uH2, tricrystalH1ToL2CLM v₁),
      (hU _).mpr hu_mem⟩
    ∃ hx : e.symm w ∈ (renormPartOp P lam).domain,
      ((e (renormPartOp P lam ⟨e.symm w, hx⟩) : P.W) : TricrystalEnergySpace) =
        WithLp.toLp 2 (v₁, -(P.M • tricrystalH2ToL2CLM uH2 +
          tricrystalSecondDerivCLM P.c uH2)) := by
  intro e w
  let B := P.M • ContinuousLinearMap.id ℝ TricrystalL2
  let L_M := B.toLinearMap +ᵥ tricrystalLaplacianExt P.c lam
  have hw_amb : (w : TricrystalEnergySpace) ∈ (hamiltonianGenerator L_M).domain :=
    (mem_hamiltonian_vadd_domain_iff B P.c lam _).mpr ⟨uH2, v₁, huH2, rfl⟩
  have hw_img : hamiltonianGenerator L_M ⟨(w : TricrystalEnergySpace), hw_amb⟩ ∈ P.W := by
    rw [hamiltonian_vadd_apply B P.c lam huH2 v₁ hw_amb, hU]; exact hv₁_mem
  have hx_amb : w ∈ (hamiltonianPart L_M P.W).domain :=
    (mem_hamiltonianPart_domain_iff L_M P.W w).mpr ⟨hw_amb, hw_img⟩
  have hx_dom : e.symm w ∈ (renormPartOp P lam).domain := Submodule.mem_comap.mpr (by
    change e (e.symm w) ∈ (hamiltonianPart L_M P.W).domain; rwa [e.apply_symm_apply])
  refine ⟨hx_dom, ?_⟩
  change ((e (e.symm (hamiltonianPart L_M P.W
    ⟨e (e.symm w), Submodule.mem_comap.mp hx_dom⟩)) : P.W) : TricrystalEnergySpace) = _
  rw [e.apply_symm_apply,
    congrArg (hamiltonianPart L_M P.W) (Subtype.ext (e.apply_symm_apply w) :
      (⟨e (e.symm w), Submodule.mem_comap.mp hx_dom⟩ :
        (hamiltonianPart L_M P.W).domain) = ⟨w, hx_amb⟩),
    coe_hamiltonianPart_apply L_M P.W hx_amb hw_amb,
    hamiltonian_vadd_apply B P.c lam huH2 v₁ hw_amb]
  dsimp only [B]; rfl

private lemma renormPartOp_isDissipative (P : RenormSpec) (lam : ℝ)
    (U : Submodule ℝ TricrystalH1) (hU : ∀ w : TricrystalEnergySpace, w ∈ P.W ↔ w.ofLp.1 ∈ U)
    (h_ibp : ∀ (uH2 : TricrystalH2), InTricrystalDeltaPrimeDom P.c lam uH2 →
      ∀ {v₁ : TricrystalH1}, v₁ ∈ U →
      ⟪tricrystalSecondDerivCLM P.c uH2 + P.M • tricrystalH2ToL2CLM uH2,
          tricrystalH1ToL2CLM v₁⟫_ℝ =
        tricrystalBForm P.c P.γ P.M (tricrystalH2ToH1CLM uH2) v₁) :
    IsDissipative (renormPartOp P lam) := by
  let e : EnergySpaceRenorm P ≃L[ℝ] P.W := EnergySpaceRenorm.toSubmoduleCLE
  let B := P.M • ContinuousLinearMap.id ℝ TricrystalL2
  let L_M := B.toLinearMap +ᵥ tricrystalLaplacianExt P.c lam
  rw [isDissipative_iff_real_inner_nonpos]; intro x
  have hx_amb : e (x : EnergySpaceRenorm P) ∈ (hamiltonianPart L_M P.W).domain :=
    Submodule.mem_comap.mp x.2
  have hw_amb : ((e (x : EnergySpaceRenorm P) : P.W) : TricrystalEnergySpace) ∈
      (hamiltonianGenerator L_M).domain := hx_amb.choose
  obtain ⟨uH2, v₁, huH2, hx_eq⟩ := (mem_hamiltonian_vadd_domain_iff B P.c lam _).mp hw_amb
  have hw_amb' : WithLp.toLp 2 (tricrystalH2ToH1CLM uH2, tricrystalH1ToL2CLM v₁) ∈
      (hamiltonianGenerator L_M).domain := hx_eq ▸ hw_amb
  have happ : hamiltonianGenerator L_M
        ⟨((e (x : EnergySpaceRenorm P) : P.W) : TricrystalEnergySpace), hw_amb⟩ =
      WithLp.toLp 2 (v₁, -(B (tricrystalH2ToL2CLM uH2) +
        tricrystalSecondDerivCLM P.c uH2)) :=
    (congrArg (hamiltonianGenerator L_M) (Subtype.ext hx_eq)).trans
      (hamiltonian_vadd_apply B P.c lam huH2 v₁ hw_amb')
  have hv₁_mem : v₁ ∈ U := by have hm := hx_amb.choose_spec; rw [happ, hU] at hm; exact hm
  have hAx_val : ((renormPartOp P lam x).val : TricrystalEnergySpace) = WithLp.toLp 2 (v₁,
      -(P.M • tricrystalH2ToL2CLM uH2 + tricrystalSecondDerivCLM P.c uH2)) := by
    rw [← EnergySpaceRenorm.coe_toSubmoduleCLE (renormPartOp P lam x)]
    change ((e (e.symm (hamiltonianPart L_M P.W
      ⟨(e (x : EnergySpaceRenorm P) : P.W), hx_amb⟩)) : P.W) : TricrystalEnergySpace) = _
    rw [e.apply_symm_apply]
    rw [coe_hamiltonianPart_apply L_M P.W hx_amb hw_amb, happ]; rfl
  have h0 : ⟪renormPartOp P lam x, (x : EnergySpaceRenorm P)⟫_ℝ = 0 := by
    change EnergySpaceRenorm.rawInner (renormPartOp P lam x) (x : EnergySpaceRenorm P) = 0
    rw [EnergySpaceRenorm.rawInner, hAx_val,
      show ((x : EnergySpaceRenorm P).val : TricrystalEnergySpace) = _ from
        (congrArg Subtype.val (EnergySpaceRenorm.coe_toSubmoduleCLE _).symm).trans hx_eq,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, inner_neg_left, add_comm (P.M • _),
      h_ibp uH2 huH2 hv₁_mem, tricrystalBForm_symm]; ring
  exact h0.le

private lemma renormPartOp_surjective (P : RenormSpec) (lam : ℝ)
    (U : Submodule ℝ TricrystalH1) (hU : ∀ w : TricrystalEnergySpace, w ∈ P.W ↔ w.ofLp.1 ∈ U)
    (h_res : ∀ (r : ℝ), P.M ≤ r → ∀ y : TricrystalL2,
      ∃ uH2 : TricrystalH2, InTricrystalDeltaPrimeDom P.c lam uH2 ∧
        tricrystalSecondDerivCLM P.c uH2 + r • tricrystalH2ToL2CLM uH2 = y)
    (h_uH2_mem : ∀ (uH2 : TricrystalH2), InTricrystalDeltaPrimeDom P.c lam uH2 →
      tricrystalH2ToH1CLM uH2 ∈ U) :
    Function.Surjective fun x : (renormPartOp P lam).domain ↦
      (1 : ℝ) • (x : EnergySpaceRenorm P) - renormPartOp P lam x := by
  let e : EnergySpaceRenorm P ≃L[ℝ] P.W := EnergySpaceRenorm.toSubmoduleCLE
  intro f; let fW := e f
  have hfW_mem : (fW : TricrystalEnergySpace).ofLp.1 ∈ U := (hU _).mp fW.2
  obtain ⟨uH2, huH2, hode⟩ := h_res (P.M + 1) (by linarith)
    (tricrystalH1ToL2CLM (fW : TricrystalEnergySpace).ofLp.1 +
      (fW : TricrystalEnergySpace).ofLp.2)
  let v₁ := tricrystalH2ToH1CLM uH2 - (fW : TricrystalEnergySpace).ofLp.1
  obtain ⟨hx_dom, hAx⟩ := renormPartOp_mk P lam U hU uH2 v₁ huH2 (h_uH2_mem uH2 huH2)
    (U.sub_mem (h_uH2_mem uH2 huH2) hfW_mem)
  let x₀ := e.symm ⟨WithLp.toLp 2 (tricrystalH2ToH1CLM uH2, tricrystalH1ToL2CLM v₁),
    (hU _).mpr (h_uH2_mem uH2 huH2)⟩
  refine ⟨⟨x₀, hx_dom⟩, e.injective (Subtype.ext ?_)⟩
  change ((e ((1 : ℝ) • x₀ - renormPartOp P lam ⟨x₀, hx_dom⟩) : P.W) :
    TricrystalEnergySpace) = (fW : TricrystalEnergySpace)
  rw [show (1 : ℝ) • x₀ = x₀ from one_smul ℝ x₀, map_sub, Submodule.coe_sub,
    e.apply_symm_apply, hAx]
  apply WithLp.ofLp_injective 2
  refine Prod.ext (by change tricrystalH2ToH1CLM uH2 - v₁ = _; dsimp only [v₁]; abel) ?_
  change tricrystalH1ToL2CLM v₁ -
      (-(P.M • tricrystalH2ToL2CLM uH2 + tricrystalSecondDerivCLM P.c uH2)) =
    (fW : TricrystalEnergySpace).ofLp.2
  rw [sub_neg_eq_add]; dsimp only [v₁]; rw [map_sub, tricrystalH1ToL2CLM_H2ToH1]
  rw [show (P.M + 1) • tricrystalH2ToL2CLM uH2 =
    P.M • tricrystalH2ToL2CLM uH2 + tricrystalH2ToL2CLM uH2 by rw [add_smul, one_smul]] at hode
  have hode' : (fW : TricrystalEnergySpace).ofLp.2 =
      (tricrystalSecondDerivCLM P.c uH2 +
        (P.M • tricrystalH2ToL2CLM uH2 + tricrystalH2ToL2CLM uH2)) -
        tricrystalH1ToL2CLM (fW : TricrystalEnergySpace).ofLp.1 :=
    eq_sub_of_add_eq' hode.symm
  rw [hode']
  abel

private lemma renormPartOp_dense (P : RenormSpec) (lam : ℝ)
    (U : Submodule ℝ TricrystalH1) (hU : ∀ w : TricrystalEnergySpace, w ∈ P.W ↔ w.ofLp.1 ∈ U)
    (h_ibp : ∀ (uH2 : TricrystalH2), InTricrystalDeltaPrimeDom P.c lam uH2 →
      ∀ {v₁ : TricrystalH1}, v₁ ∈ U →
      ⟪tricrystalSecondDerivCLM P.c uH2 + P.M • tricrystalH2ToL2CLM uH2,
          tricrystalH1ToL2CLM v₁⟫_ℝ =
        tricrystalBForm P.c P.γ P.M (tricrystalH2ToH1CLM uH2) v₁)
    (h_res : ∀ (r : ℝ), P.M ≤ r → ∀ y : TricrystalL2,
      ∃ uH2 : TricrystalH2, InTricrystalDeltaPrimeDom P.c lam uH2 ∧
        tricrystalSecondDerivCLM P.c uH2 + r • tricrystalH2ToL2CLM uH2 = y)
    (h_uH2_mem : ∀ (uH2 : TricrystalH2), InTricrystalDeltaPrimeDom P.c lam uH2 →
      tricrystalH2ToH1CLM uH2 ∈ U)
    (D_l2 : Submodule ℝ TricrystalL2) (hD_dense : Dense (D_l2 : Set TricrystalL2))
    (hD_mem : ∀ y ∈ D_l2, ∃ v₁ ∈ U, tricrystalH1ToL2CLM v₁ = y) :
    Dense ((renormPartOp P lam).domain : Set (EnergySpaceRenorm P)) := by
  let e : EnergySpaceRenorm P ≃L[ℝ] P.W := EnergySpaceRenorm.toSubmoduleCLE
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]; intro x hx
  have hmem_orth : ∀ z ∈ (renormPartOp P lam).domain, ⟪x, z⟫_ℝ = 0 := fun z hz ↦
    (Submodule.mem_orthogonal' (renormPartOp P lam).domain x).mp hx z hz
  have hv0 : ((e x : P.W) : TricrystalEnergySpace).ofLp.2 = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ).mp ?_
    have hcl : closure (D_l2 : Set TricrystalL2) ⊆
        {y : TricrystalL2 | ⟪((e x : P.W) : TricrystalEnergySpace).ofLp.2, y⟫_ℝ = 0} :=
      (isClosed_eq (continuous_const.inner (continuous_id (X := TricrystalL2)))
        continuous_const).closure_subset_iff.mpr fun y hy ↦ by
          obtain ⟨v₁, hv₁_mem, rfl⟩ := hD_mem y hy
          obtain ⟨hz_dom, _⟩ := renormPartOp_mk P lam U hU 0 v₁ ⟨by simp, by simp, by simp⟩
            (by rw [map_zero]; exact U.zero_mem) hv₁_mem
          let z₀ := e.symm ⟨WithLp.toLp 2 (tricrystalH2ToH1CLM 0, tricrystalH1ToL2CLM v₁),
            (hU _).mpr (by rw [map_zero]; exact U.zero_mem)⟩
          have h0 : EnergySpaceRenorm.rawInner x z₀ = 0 := hmem_orth z₀ hz_dom
          have hz_val : (z₀.val : TricrystalEnergySpace) =
              WithLp.toLp 2 (0, tricrystalH1ToL2CLM v₁) := by
            rw [← EnergySpaceRenorm.coe_toSubmoduleCLE]
            change ((e z₀ : P.W) : TricrystalEnergySpace) = _
            rw [e.apply_symm_apply]; apply WithLp.ofLp_injective 2
            simp [map_zero]
          rw [EnergySpaceRenorm.rawInner, hz_val, WithLp.ofLp_toLp] at h0
          have hb0 : tricrystalBForm P.c P.γ P.M
              (x.val : TricrystalEnergySpace).ofLp.1 0 = 0 := by
            simp [tricrystalBForm, ← W1p.gradientL_apply]
          rw [hb0, zero_add] at h0
          have hx2 : (x.val : TricrystalEnergySpace).ofLp.2 =
              ((e x : P.W) : TricrystalEnergySpace).ofLp.2 := by
            dsimp only [e]; rw [EnergySpaceRenorm.coe_toSubmoduleCLE]
          rwa [hx2] at h0
    exact hcl (hD_dense.closure_eq ▸ mem_univ _)
  have hu0 : ((e x : P.W) : TricrystalEnergySpace).ofLp.1 = 0 := by
    apply injective_tricrystalH1ToL2CLM; rw [map_zero]
    obtain ⟨uH2, huH2, hode⟩ := h_res P.M le_rfl
      (tricrystalH1ToL2CLM ((e x : P.W) : TricrystalEnergySpace).ofLp.1)
    obtain ⟨hz_dom, _⟩ := renormPartOp_mk P lam U hU uH2 0 huH2
      (h_uH2_mem uH2 huH2) U.zero_mem
    let z₀ := e.symm ⟨WithLp.toLp 2 (tricrystalH2ToH1CLM uH2, tricrystalH1ToL2CLM 0),
      (hU _).mpr (h_uH2_mem uH2 huH2)⟩
    have h0 : EnergySpaceRenorm.rawInner x z₀ = 0 := hmem_orth z₀ hz_dom
    have hz_val : (z₀.val : TricrystalEnergySpace) =
        WithLp.toLp 2 (tricrystalH2ToH1CLM uH2, 0) := by
      rw [← EnergySpaceRenorm.coe_toSubmoduleCLE]
      change ((e z₀ : P.W) : TricrystalEnergySpace) = _; rw [e.apply_symm_apply, map_zero]
    let vx : TricrystalH1 := ((e x : P.W) : TricrystalEnergySpace).ofLp.1
    have hvx : vx ∈ U := (hU _).mp (e x).2
    have hx_val : (x.val : TricrystalEnergySpace).ofLp.1 = vx := by
      dsimp only [vx, e]; rw [EnergySpaceRenorm.coe_toSubmoduleCLE]
    have hx_val2 : (x.val : TricrystalEnergySpace).ofLp.2 =
        ((e x : P.W) : TricrystalEnergySpace).ofLp.2 := by
      dsimp only [e]; rw [EnergySpaceRenorm.coe_toSubmoduleCLE]
    rw [EnergySpaceRenorm.rawInner, hz_val, hx_val, hx_val2, WithLp.ofLp_toLp, hv0,
      inner_zero_left, add_zero, tricrystalBForm_symm] at h0
    rw [← h_ibp uH2 huH2 hvx, hode, real_inner_self_eq_norm_sq, sq_eq_zero_iff] at h0
    exact norm_eq_zero.mp h0
  apply e.injective; rw [map_zero]; exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext hu0 hv0))

private lemma exists_shifted_hamiltonianPart_semigroup (P : RenormSpec) (lam : ℝ)
    (U : Submodule ℝ TricrystalH1) (hU : ∀ w : TricrystalEnergySpace, w ∈ P.W ↔ w.ofLp.1 ∈ U)
    (h_ibp : ∀ (uH2 : TricrystalH2), InTricrystalDeltaPrimeDom P.c lam uH2 →
      ∀ {v₁ : TricrystalH1}, v₁ ∈ U →
      ⟪tricrystalSecondDerivCLM P.c uH2 + P.M • tricrystalH2ToL2CLM uH2,
          tricrystalH1ToL2CLM v₁⟫_ℝ =
        tricrystalBForm P.c P.γ P.M (tricrystalH2ToH1CLM uH2) v₁)
    (h_res : ∀ (r : ℝ), P.M ≤ r → ∀ y : TricrystalL2,
      ∃ uH2 : TricrystalH2, InTricrystalDeltaPrimeDom P.c lam uH2 ∧
        tricrystalSecondDerivCLM P.c uH2 + r • tricrystalH2ToL2CLM uH2 = y)
    (h_uH2_mem : ∀ (uH2 : TricrystalH2), InTricrystalDeltaPrimeDom P.c lam uH2 →
      tricrystalH2ToH1CLM uH2 ∈ U)
    (D_l2 : Submodule ℝ TricrystalL2) (hD_dense : Dense (D_l2 : Set TricrystalL2))
    (hD_mem : ∀ y ∈ D_l2, ∃ v₁ ∈ U, tricrystalH1ToL2CLM v₁ = y) :
    ∃ S₁ : StronglyContinuousSemigroup P.W,
      S₁.generator = hamiltonianPart
        ((P.M • ContinuousLinearMap.id ℝ TricrystalL2).toLinearMap +ᵥ
          tricrystalLaplacianExt P.c lam) P.W := by
  have : CompleteSpace P.W := P.hWc.completeSpace_coe
  let e : EnergySpaceRenorm P ≃L[ℝ] P.W := EnergySpaceRenorm.toSubmoduleCLE
  let B := P.M • ContinuousLinearMap.id ℝ TricrystalL2
  let L_M := B.toLinearMap +ᵥ tricrystalLaplacianExt P.c lam
  let A_amb := hamiltonianPart L_M P.W
  have hA_diss := renormPartOp_isDissipative P lam U hU h_ibp
  have hA_surj := renormPartOp_surjective P lam U hU h_res h_uH2_mem
  have hA_dense := renormPartOp_dense P lam U hU h_ibp h_res h_uH2_mem D_l2 hD_dense hD_mem
  obtain ⟨S₀, hgen₀⟩ :=
    (hA_diss.isMDissipative zero_lt_one hA_surj).exists_contractionSemigroup_generator_eq hA_dense
  let S₀_sc : StronglyContinuousSemigroup (EnergySpaceRenorm P) := S₀.toStronglyContinuousSemigroup
  refine ⟨S₀_sc.similar e, LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_⟩
  · ext w; rw [(S₀_sc.similar e).generator_domain, S₀_sc.mem_similar_domain_iff e,
      ← S₀_sc.generator_domain, hgen₀]
    exact (Submodule.mem_comap (f := e.toLinearMap)).trans <| by
      change e (e.symm w) ∈ A_amb.domain ↔ w ∈ A_amb.domain; rw [e.apply_symm_apply]
  · have hx_dom : x ∈ (S₀_sc.similar e).domain := by
      rwa [(S₀_sc.similar e).generator_domain] at hx₁
    rw [S₀_sc.similar_generator_apply e hx_dom]
    have hx_ren : e.symm x ∈ S₀_sc.generator.domain := by
      rw [S₀_sc.generator_domain]; exact (S₀_sc.mem_similar_domain_iff e x).mp hx_dom
    have hsub : S₀_sc.generator ⟨e.symm x, hx_ren⟩ =
        renormPartOp P lam ⟨e.symm x, hgen₀ ▸ hx_ren⟩ :=
      linearPMap_congr_apply hgen₀ hx_ren (hgen₀ ▸ hx_ren)
    rw [hsub]
    change e (e.symm (A_amb ⟨e (e.symm x), _⟩)) = A_amb ⟨x, hx₂⟩
    rw [e.apply_symm_apply]; exact congrArg A_amb (Subtype.ext (e.apply_symm_apply x))

private lemma exists_hamiltonianPart_semigroup (P : RenormSpec) (lam : ℝ)
    (U : Submodule ℝ TricrystalH1) (hU : ∀ w : TricrystalEnergySpace, w ∈ P.W ↔ w.ofLp.1 ∈ U)
    (h_ibp : ∀ (uH2 : TricrystalH2), InTricrystalDeltaPrimeDom P.c lam uH2 →
      ∀ {v₁ : TricrystalH1}, v₁ ∈ U →
      ⟪tricrystalSecondDerivCLM P.c uH2 + P.M • tricrystalH2ToL2CLM uH2,
          tricrystalH1ToL2CLM v₁⟫_ℝ =
        tricrystalBForm P.c P.γ P.M (tricrystalH2ToH1CLM uH2) v₁)
    (h_res : ∀ (r : ℝ), P.M ≤ r → ∀ y : TricrystalL2,
      ∃ uH2 : TricrystalH2, InTricrystalDeltaPrimeDom P.c lam uH2 ∧
        tricrystalSecondDerivCLM P.c uH2 + r • tricrystalH2ToL2CLM uH2 = y)
    (h_uH2_mem : ∀ (uH2 : TricrystalH2), InTricrystalDeltaPrimeDom P.c lam uH2 →
      tricrystalH2ToH1CLM uH2 ∈ U)
    (D_l2 : Submodule ℝ TricrystalL2) (hD_dense : Dense (D_l2 : Set TricrystalL2))
    (hD_mem : ∀ y ∈ D_l2, ∃ v₁ ∈ U, tricrystalH1ToL2CLM v₁ = y) :
    ∃ S : StronglyContinuousSemigroup P.W,
      S.generator = hamiltonianPart (tricrystalLaplacianExt P.c lam) P.W := by
  have : CompleteSpace P.W := P.hWc.completeSpace_coe
  let L_M := (P.M • ContinuousLinearMap.id ℝ TricrystalL2).toLinearMap +ᵥ
    tricrystalLaplacianExt P.c lam
  obtain ⟨S₁, hgen₁⟩ := exists_shifted_hamiltonianPart_semigroup P lam U hU h_ibp h_res
    h_uH2_mem D_l2 hD_dense hD_mem
  have hshift_inv : ∀ w : TricrystalEnergySpace, hamiltonianShiftCLM P.M w ∈ P.W := fun w ↦ by
    change WithLp.toLp 2 (0, P.M • tricrystalH1ToL2CLM w.ofLp.1) ∈ P.W
    rw [hU]; exact U.zero_mem
  let B_W : P.W →L[ℝ] P.W := (hamiltonianShiftCLM P.M).restrict fun w _ ↦ hshift_inv w
  obtain ⟨om, M', hb⟩ := S₁.existsGrowthBound
  obtain ⟨S, hS_gen, _⟩ := S₁.exists_generator_eq_vadd hb B_W
  refine ⟨S, ?_⟩; rw [hS_gen, hgen₁]
  refine LinearPMap.ext ?_ fun w hw₁ hw₂ ↦ Subtype.ext ?_
  · ext w; rw [LinearPMap.vadd_domain, mem_hamiltonianPart_domain_iff,
      mem_hamiltonianPart_domain_iff]
    have heq_dom : (w : TricrystalEnergySpace) ∈ (hamiltonianGenerator L_M).domain ↔
        (w : TricrystalEnergySpace) ∈
          (hamiltonianGenerator (tricrystalLaplacianExt P.c lam)).domain := by
      rw [hamiltonianGenerator_domain, hamiltonianGenerator_domain, LinearPMap.vadd_domain]
    constructor
    · rintro ⟨hw_M, himg⟩; have hw_L0 := heq_dom.mp hw_M; refine ⟨hw_L0, ?_⟩
      have h1 := linearPMap_congr_apply (vadd_hamiltonianShift_eq_hamiltonianGenerator P.M P.c lam)
        hw_M hw_L0
      rw [LinearPMap.vadd_apply, add_comm] at h1; exact h1 ▸ P.W.add_mem himg (hshift_inv w)
    · rintro ⟨hw_L0, himg⟩; have hw_M := heq_dom.mpr hw_L0; refine ⟨hw_M, ?_⟩
      have h1 := linearPMap_congr_apply (vadd_hamiltonianShift_eq_hamiltonianGenerator P.M P.c lam)
        hw_M hw_L0
      rw [LinearPMap.vadd_apply] at h1
      exact (eq_sub_of_add_eq' h1) ▸ P.W.sub_mem himg (hshift_inv w)
  · have hwM : (w : TricrystalEnergySpace) ∈ (hamiltonianGenerator L_M).domain := hw₁.1
    have hwL : (w : TricrystalEnergySpace) ∈
        (hamiltonianGenerator (tricrystalLaplacianExt P.c lam)).domain := hw₂.1
    rw [LinearPMap.vadd_apply, Submodule.coe_add]
    have h1 := linearPMap_congr_apply (vadd_hamiltonianShift_eq_hamiltonianGenerator P.M P.c lam)
      hwM hwL
    rw [LinearPMap.vadd_apply] at h1
    change ((B_W w : P.W) : TricrystalEnergySpace) +
        ((hamiltonianPart L_M P.W ⟨w, hw₁⟩ : P.W) : TricrystalEnergySpace) =
      ((hamiltonianPart (tricrystalLaplacianExt P.c lam) P.W ⟨w, hw₂⟩ : P.W) :
        TricrystalEnergySpace)
    have hc1 : ((hamiltonianPart L_M P.W ⟨w, hw₁⟩ : P.W) : TricrystalEnergySpace) =
        hamiltonianGenerator L_M ⟨(w : TricrystalEnergySpace), hwM⟩ :=
      congrArg (hamiltonianGenerator L_M) (Subtype.ext rfl)
    have hc2 : ((hamiltonianPart (tricrystalLaplacianExt P.c lam) P.W ⟨w, hw₂⟩ : P.W) :
          TricrystalEnergySpace) =
        hamiltonianGenerator (tricrystalLaplacianExt P.c lam)
          ⟨(w : TricrystalEnergySpace), hwL⟩ :=
      congrArg (hamiltonianGenerator (tricrystalLaplacianExt P.c lam)) (Subtype.ext rfl)
    have hB : ((B_W w : P.W) : TricrystalEnergySpace) = hamiltonianShiftCLM P.M w := rfl
    exact (congrArg₂ (· + ·) hB hc1).trans (h1.trans hc2.symm)

private lemma semigroup_similar_topCLE (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2)
    (S_top : StronglyContinuousSemigroup (⊤ : Submodule ℝ TricrystalEnergySpace))
    (hS_top : S_top.generator = hamiltonianPart L ⊤) :
    ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
      S.generator = hamiltonianGenerator L := by
  let e : (⊤ : Submodule ℝ TricrystalEnergySpace) ≃L[ℝ] TricrystalEnergySpace :=
    LinearIsometryEquiv.toContinuousLinearEquiv
      { toLinearEquiv := Submodule.topEquiv, norm_map' := fun _ ↦ rfl }
  have hdom_eq : S_top.generator.domain = (hamiltonianPart L ⊤).domain :=
    congrArg LinearPMap.domain hS_top
  refine ⟨S_top.similar e, LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_⟩
  · ext w; rw [(S_top.similar e).generator_domain, S_top.mem_similar_domain_iff e,
      ← S_top.generator_domain, hdom_eq, mem_hamiltonianPart_domain_iff]
    exact ⟨fun ⟨hw, _⟩ ↦ hw, fun hw ↦ ⟨hw, trivial⟩⟩
  · have hx_dom : x ∈ (S_top.similar e).domain := by
      rwa [(S_top.similar e).generator_domain] at hx₁
    rw [S_top.similar_generator_apply e hx_dom]
    have hx_sub : e.symm x ∈ S_top.generator.domain := by
      rw [S_top.generator_domain]; exact (S_top.mem_similar_domain_iff e x).mp hx_dom
    have hx_part : e.symm x ∈ (hamiltonianPart L ⊤).domain :=
      (SetLike.ext_iff.mp hdom_eq (e.symm x)).mp hx_sub
    change ((S_top.generator ⟨e.symm x, hx_sub⟩ :
      (⊤ : Submodule ℝ TricrystalEnergySpace)) : TricrystalEnergySpace) = _
    rw [linearPMap_congr_apply hS_top hx_sub hx_part,
      coe_hamiltonianPart_apply L ⊤ hx_part hx₂]; rfl

/-- **Theorem `\ref{well3}` Step 1 (`λ ≠ 0`)**: for `c_j ≠ 0` and `λ ≠ 0`, `JE` with
`D(JE) = D(T_λ) × H¹(Y)` generates a strongly continuous semigroup on `H¹(Y) × L²(Y)`. -/
theorem exists_freeSineGordonSemigroup_of_ne_zero (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam : ℝ) (hlam : lam ≠ 0) :
    ∃ S : StronglyContinuousSemigroup TricrystalEnergySpace,
      S.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) := by
  let cmin := min (c 0 ^ 2) (min (c 1 ^ 2) (c 2 ^ 2))
  let S2 := ∑ j : Fin 3, c j ^ 2
  let α_p := cmin / (2 * (|lam⁻¹| * S2 + 1))
  let α_cut := (∑ j : Fin 3, |c j|) / |lam|
  let M := max (|lam⁻¹| * S2 * α_p⁻¹ + 1) (α_cut ^ 2 + 1)
  obtain ⟨hM_pos, ⟨δ, hδ, hcoerc⟩, ⟨K, hK, hbdd⟩⟩ :=
    tricrystalBForm_energy_bounds c hc lam⁻¹ M (le_max_left _ _)
  have hM_cut : α_cut ^ 2 + 1 ≤ M := le_max_right _ _
  let P : RenormSpec :=
    { W := ⊤, hWc := (Submodule.top_coe (R := ℝ) (M := TricrystalEnergySpace)).symm ▸ isClosed_univ
      c := c, γ := lam⁻¹, M := M, δ := δ, K := K, hδ := hδ, hK := hK
      hcoerc := fun w _ ↦ hcoerc w, hbdd := fun w _ ↦ hbdd w }
  obtain ⟨S_top, hS_top⟩ := exists_hamiltonianPart_semigroup P lam ⊤
    (fun _ ↦ by dsimp only [P]; simp only [Submodule.mem_top])
    (fun uH2 huH2 {v₁} _ ↦ by
      dsimp only [P] at huH2 ⊢
      rw [inner_add_left, tricrystalLaplacianExt_inner_h1 c lam huH2 v₁, inner_smul_left,
        starRingEnd_apply, star_trivial]
      have hbc : c 0 * halfLineH2Deriv (uH2 0) 0 =
          lam⁻¹ * ∑ j : Fin 3, c j * halfLineEval ((tricrystalH2ToH1CLM uH2) j) 0 := by
        rw [sum_c_halfLineEval_H2, huH2.2.2]; field_simp [hlam]
      have hgrad : ∀ j : Fin 3, halfLineH2ToH1L (uH2 j) = (tricrystalH2ToH1CLM uH2) j :=
        fun j ↦ by rw [tricrystalH2ToH1CLM_apply]
      simp_rw [hgrad]; rw [hbc, ← tricrystalH1ToL2CLM_H2ToH1]; simp only [tricrystalBForm]; ring)
    (fun r hr y ↦ by
      dsimp only [P] at hr ⊢
      have hr_pos : 0 < r := lt_of_lt_of_le hM_pos hr
      have hα_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have hlt : α_cut < Real.sqrt r := (sq_lt_sq₀ (by positivity) hα_pos.le).mp
        (by rw [Real.sq_sqrt hr_pos.le]; linarith)
      refine tricrystalLaplacianExt_solve_shift c hc lam hr_pos ?_ y
      by_cases hl : 0 < lam
      · have hsum : 0 < ∑ j : Fin 3, |c j| :=
          Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hc j)) Finset.univ_nonempty
        linarith [mul_pos hl hα_pos]
      · have hl_neg : lam < 0 := lt_of_le_of_ne (not_lt.mp hl) hlam
        have hlt' : (∑ j : Fin 3, |c j|) < Real.sqrt r * (-lam) := by
          dsimp only [α_cut] at hlt
          rwa [abs_of_neg hl_neg, div_lt_iff₀ (neg_pos.mpr hl_neg)] at hlt
        linarith)
    (fun _ _ ↦ trivial)
    (LinearMap.range tricrystalH1ToL2CLM.toLinearMap) denseRange_tricrystalH1ToL2CLM
    (by rintro _ ⟨v₁, rfl⟩; exact ⟨v₁, trivial, rfl⟩)
  exact semigroup_similar_topCLE (tricrystalLaplacianExt c lam) S_top hS_top


/-- **Erratum #2 sharp repair (`λ = 0` semigroup on `E₀(Y) × L²(Y)`)**: on the closed Kirchhoff
energy subspace `E₀(Y) × L²(Y)`, the part of `hamiltonianGenerator (tricrystalLaplacianExt c 0)`
generates a strongly continuous semigroup. -/
theorem exists_freeSineGordonSemigroup_zero_subspace (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) :
    ∃ S : StronglyContinuousSemigroup (energyZeroProductSubspace c),
      S.generator =
        hamiltonianPart (tricrystalLaplacianExt c 0) (energyZeroProductSubspace c) := by
  have hM1 : (1 : ℝ) ≥ |(0 : ℝ)| * (∑ j : Fin 3, c j ^ 2) *
      ((min (c 0 ^ 2) (min (c 1 ^ 2) (c 2 ^ 2))) /
        (2 * (|(0 : ℝ)| * (∑ j : Fin 3, c j ^ 2) + 1)))⁻¹ + 1 := by simp
  obtain ⟨_, ⟨δ, hδ, hcoerc⟩, ⟨K, hK, hbdd⟩⟩ := tricrystalBForm_energy_bounds c hc 0 1 hM1
  let P : RenormSpec :=
    { W := energyZeroProductSubspace c, hWc := isClosed_energyZeroProductSubspace c
      c := c, γ := 0, M := 1, δ := δ, K := K, hδ := hδ, hK := hK
      hcoerc := fun w _ ↦ hcoerc w, hbdd := fun w _ ↦ hbdd w }
  refine exists_hamiltonianPart_semigroup P 0 (energyZeroSubspace c)
    (mem_energyZeroProductSubspace_iff c)
    (fun uH2 huH2 {v₁} hv₁ ↦ by
      dsimp only [P] at huH2 ⊢
      rw [inner_add_left, tricrystalLaplacianExt_inner_h1 c 0 huH2 v₁, inner_smul_left,
        starRingEnd_apply, star_trivial, (mem_energyZeroSubspace_iff c v₁).mp hv₁, mul_zero,
        zero_add]
      have hgrad : ∀ j : Fin 3, halfLineH2ToH1L (uH2 j) = (tricrystalH2ToH1CLM uH2) j :=
        fun j ↦ by rw [tricrystalH2ToH1CLM_apply]
      simp_rw [hgrad]; rw [← tricrystalH1ToL2CLM_H2ToH1]
      simp only [tricrystalBForm, zero_mul, add_zero])
    (fun r hr y ↦ tricrystalLaplacianExt_solve_shift c hc 0 (by linarith) (by
      rw [zero_mul, zero_add]
      exact (Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hc j)) Finset.univ_nonempty).ne') y)
    (fun uH2 huH2 ↦ by
      dsimp only [P] at huH2 ⊢
      rw [mem_energyZeroSubspace_iff, sum_c_halfLineEval_H2, huH2.2.2, zero_mul])
    (tricrystalSymDom c) (dense_tricrystalSymDom c)
    (fun y hy ↦ by
      obtain ⟨vH2, hvH2, rfl⟩ := (mem_tricrystalSymDom_iff c y).mp hy
      exact ⟨tricrystalH2ToH1CLM vH2, by
        rw [mem_energyZeroSubspace_iff, sum_c_halfLineEval_H2]; exact hvH2.2,
        tricrystalH1ToL2CLM_H2ToH1 vH2⟩)


end Papers.arxiv_2104_09911

end
