module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semion Gutman, Junhong Ha, Sudeok Shon,
   "Variational setting for cracked beams and shallow arches", arXiv:2110.06406 (v1),
   https://arxiv.org/abs/2110.06406, DOI: https://doi.org/10.1007/s00419-022-02174-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06406.VariationalOperator

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Domain Boundary Absorption and Spectral Theory for Cracked Beams

Completes Section 4 of
S. Gutman, J. Ha, and S. Shon, *Variational setting for cracked beams and shallow arches*
(`arXiv:2110.06406v1`), building on `Papers.arxiv-2110.06406.VariationalOperator`.

## Main declarations

* `Papers.arxiv_2110_06406.boundary_and_crack_conditions_of_mem_operatorDomain`,
  `Papers.arxiv_2110_06406.mem_operatorDomain_of_bendingMoment`: absorption of the hinged boundary
  conditions `\eqref{var:eq2}` and crack junction conditions `\eqref{var:eq4}`, together with the
  converse domain characterization `\eqref{var:eq64}`.
* `Papers.arxiv_2110_06406.not_global_h4_of_mem_operatorDomain`: remark on the failure of global
  `H⁴(0, π)` regularity when `m > 0`.
* `Papers.arxiv_2110_06406.exists_cracked_eigenbasis`, `Papers.arxiv_2110_06406.spectralRoot`,
  `Papers.arxiv_2110_06406.spectralEigenvalue`, `Papers.arxiv_2110_06406.spectralEigenfunction`,
  `Papers.arxiv_2110_06406.spectralBasis`,
  `Papers.arxiv_2110_06406.boundary_and_crack_conditions_spectralEigenfunction`: positive
  divergent
  eigenvalue sequence `λₖ⁴ → ∞`, eigenfunctions in `D(𝒜)` satisfying `φₖ'''' = λₖ⁴ φₖ` on each
  subinterval `lᵢ` and `\eqref{var:eq2}`–`\eqref{var:eq4}`, and complete orthonormal basis of `H`.

## Source correspondence

* `g37ar.tex` (`arXiv:2110.06406v1`):
  * `\label{var:thm2}`, `\label{var:eq64}`:
    `boundary_and_crack_conditions_of_mem_operatorDomain`, `mem_operatorDomain_of_bendingMoment`,
    `not_global_h4_of_mem_operatorDomain`.
  * `\label{var:lemma20}`: `exists_cracked_eigenbasis`, `spectralRoot`, `spectralEigenvalue`,
    `spectralEigenfunction`, `spectralBasis`, `boundary_and_crack_conditions_spectralEigenfunction`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2110_06406

open TauCeti

private local instance instFactOneLeTwoSpec : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

private local instance instFiniteSubintervalSpec {m : ℕ} (P : CrackPartition m)
    (i : Fin (m + 1)) : IsFiniteMeasure (volume.restrict (P.subinterval i)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

/-! ### Section 1: Boundary and Crack Junction Absorption -/

section BoundaryAndCrackAbsorption

private lemma repDeriv1L_ofContDiffOn_eq_deriv {m : ℕ} (P : CrackPartition m)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h0 : f 0 = 0) (hpi : f Real.pi = 0)
    (i : Fin (m + 1)) (t : P.closedSubinterval i) :
    repDeriv1L P i (VSpace.ofContDiffOn P hf.contDiffOn h0 hpi).toPiecewiseH2 t = deriv f t.1 := by
  let v := VSpace.ofContDiffOn P hf.contDiffOn h0 hpi
  have hrep_eq : ∀ {j : Fin (m + 1)} {s : P.closedSubinterval j} (hs : s.1 < P.node j.succ),
      repDeriv1L P j v.toPiecewiseH2 s = deriv f s.1 := fun {j s} hs ↦ by
    have hev := VSpace.evalDeriv1_ofContDiffOn_of_contDiff P hf h0 hpi
      (P.closedSubinterval_subset_Icc j s.2)
    rwa [VSpace.evalDeriv1_def, piecewiseEvalDeriv1_eq_of_mem_Ico P _ ⟨s.2.1, hs⟩] at hev
  rcases lt_or_eq_of_le t.2.2 with hlt | hright
  · exact hrep_eq hlt
  · by_cases hi : i = Fin.last m
    · subst hi
      have hpi' : t.1 = Real.pi := hright.trans (by rw [Fin.succ_last, P.node_last])
      have hev := VSpace.evalDeriv1_ofContDiffOn_of_contDiff P hf h0 hpi ⟨Real.pi_pos.le, le_rfl⟩
      rw [VSpace.evalDeriv1_def, piecewiseEvalDeriv1_pi] at hev
      rwa [show t = ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ from Subtype.ext hpi']
    · obtain ⟨j, rfl⟩ : ∃ j : Fin m, j.castSucc = i :=
        ⟨⟨i.val, Nat.lt_of_le_of_ne (Fin.is_le i) (Fin.val_ne_of_ne hi)⟩, Fin.ext rfl⟩
      have hcp : t.1 = P.crackPoint j := hright.trans (by rw [Fin.succ_castSucc, P.crackPoint_def])
      have hj := VSpace.jumpDeriv1_ofContDiffOn P hf.contDiffOn h0 hpi j
      rw [VSpace.jumpDeriv1_def, jumpDeriv1L_apply, sub_eq_zero] at hj
      have hsucc := hrep_eq (j := j.succ)
        (s := ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩)
        (by simpa [CrackPartition.crackPoint_def] using P.node_lt_succ j.succ)
      rw [show t = ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ from
        Subtype.ext hcp, ← hj, hsucc]

private lemma boundary_form_zero_of_mem_operatorDomain {m : ℕ} (P : CrackPartition m)
    (θ : Fin m → ℝ) (u : operatorDomain P θ) (v : VSpace P) :
    (∑ j : Fin m, jumpDeriv1L P j (bendingMomentH2 P θ u) * v.evalVal (P.crackPoint j)) +
      (rightPiValL P (bendingMomentH2 P θ u) *
          repDeriv1L P (Fin.last m) v.toPiecewiseH2 ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ -
        leftZeroValL P (bendingMomentH2 P θ u) *
          repDeriv1L P 0 v.toPiecewiseH2 ⟨0, P.zero_mem_closedSubinterval_zero⟩) -
      (∑ j : Fin m, crackMomentSlopeDiff P (bendingMomentH2 P θ u) v j) +
      ∑ j : Fin m, (1 / θ j) * u.1.jumpDeriv1 j * v.jumpDeriv1 j = 0 := by
  have h1 := crackedBilin_eq_inner_operatorActionH P θ u v
  have h2 := crackedBilin_eq_inner_add_boundary_terms P θ (valH_bendingMomentH2 P θ u) v
  rw [deriv2H_bendingMomentH2 P θ u] at h2
  linarith

private lemma exists_boundary_slope_test_functions {m : ℕ} (P : CrackPartition m) :
    ∃ χ₀ χpi : VSpace P,
      (∀ j : Fin m, χ₀.evalVal (P.crackPoint j) = 0) ∧
      (∀ j : Fin m, χ₀.jumpDeriv1 j = 0) ∧
      repDeriv1L P (Fin.last m) χ₀.toPiecewiseH2
          ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ = 0 ∧
      repDeriv1L P 0 χ₀.toPiecewiseH2 ⟨0, P.zero_mem_closedSubinterval_zero⟩ = 1 ∧
      (∀ j : Fin m, χpi.evalVal (P.crackPoint j) = 0) ∧
      (∀ j : Fin m, χpi.jumpDeriv1 j = 0) ∧
      repDeriv1L P 0 χpi.toPiecewiseH2 ⟨0, P.zero_mem_closedSubinterval_zero⟩ = 0 ∧
      repDeriv1L P (Fin.last m) χpi.toPiecewiseH2
          ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ = 1 := by
  let q (x : ℝ) : ℝ := ∏ j : Fin m, (x - P.crackPoint j) ^ 2
  have hq_cd : ContDiff ℝ 2 q := contDiff_prod fun j _ ↦ ((contDiff_id.sub contDiff_const).pow 2)
  have hq0_ne : q 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    pow_ne_zero 2 (sub_ne_zero.mpr (P.crackPoint_pos j).ne)
  have hqpi_ne : q Real.pi ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    pow_ne_zero 2 (sub_ne_zero.mpr (P.crackPoint_lt_pi j).ne')
  have hq_cp : ∀ k : Fin m, q (P.crackPoint k) = 0 := fun k ↦
    Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  let g₀ (x : ℝ) : ℝ := x * (Real.pi - x) ^ 2 / (Real.pi ^ 2 * q 0)
  let gpi (x : ℝ) : ℝ := x ^ 2 * (x - Real.pi) / (Real.pi ^ 2 * q Real.pi)
  let f₀ (x : ℝ) : ℝ := g₀ x * q x
  let fpi (x : ℝ) : ℝ := gpi x * q x
  have hf₀_cd : ContDiff ℝ 2 f₀ :=
    (((contDiff_id.mul ((contDiff_const.sub contDiff_id).pow 2)).div_const _).mul hq_cd)
  have hfpi_cd : ContDiff ℝ 2 fpi :=
    ((((contDiff_id.pow 2).mul (contDiff_id.sub contDiff_const)).div_const _).mul hq_cd)
  let χ₀ := VSpace.ofContDiffOn P hf₀_cd.contDiffOn (by simp [f₀, g₀]) (by simp [f₀, g₀])
  let χpi := VSpace.ofContDiffOn P hfpi_cd.contDiffOn (by simp [fpi, gpi]) (by simp [fpi, gpi])
  have hd_g₀ : ∀ x, HasDerivAt g₀
      ((1 * (Real.pi - x) ^ 2 + x * (2 * (Real.pi - x) ^ 1 * -1)) / (Real.pi ^ 2 * q 0)) x :=
    fun x ↦ (((hasDerivAt_id x).fun_mul
      (((hasDerivAt_id x).const_sub Real.pi).pow 2)).div_const _)
  have hd_gpi : ∀ x, HasDerivAt gpi
      (((2 * x ^ 1 * 1) * (x - Real.pi) + x ^ 2 * 1) / (Real.pi ^ 2 * q Real.pi)) x :=
    fun x ↦ ((((hasDerivAt_id x).pow 2).fun_mul
      ((hasDerivAt_id x).sub_const Real.pi)).div_const _)
  have hf₀_deriv0 : deriv f₀ 0 = 1 := by
    have hd := (hd_g₀ 0).fun_mul ((hq_cd.differentiable (by simp) 0).hasDerivAt)
    rw [show f₀ = fun x ↦ g₀ x * q x from rfl, hd.deriv]
    simp only [g₀, sub_zero, zero_mul, add_zero, zero_div]
    field_simp [Real.pi_ne_zero, hq0_ne]
  have hf₀_derivpi : deriv f₀ Real.pi = 0 := by
    have hd := (hd_g₀ Real.pi).fun_mul ((hq_cd.differentiable (by simp) Real.pi).hasDerivAt)
    rw [show f₀ = fun x ↦ g₀ x * q x from rfl, hd.deriv]; simp [g₀]
  have hfpi_deriv0 : deriv fpi 0 = 0 := by
    have hd := (hd_gpi 0).fun_mul ((hq_cd.differentiable (by simp) 0).hasDerivAt)
    rw [show fpi = fun x ↦ gpi x * q x from rfl, hd.deriv]; simp [gpi]
  have hfpi_derivpi : deriv fpi Real.pi = 1 := by
    have hd := (hd_gpi Real.pi).fun_mul ((hq_cd.differentiable (by simp) Real.pi).hasDerivAt)
    rw [show fpi = fun x ↦ gpi x * q x from rfl, hd.deriv]
    simp only [gpi, sub_self, mul_one]
    field_simp [Real.pi_ne_zero, hqpi_ne]
    ring
  refine ⟨χ₀, χpi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [VSpace.evalVal_ofContDiffOn P hf₀_cd.contDiffOn _ _
      ⟨(P.crackPoint_pos j).le, (P.crackPoint_lt_pi j).le⟩]
    simp [f₀, hq_cp j]
  · intro j; exact VSpace.jumpDeriv1_ofContDiffOn P _ _ _ j
  · rw [repDeriv1L_ofContDiffOn_eq_deriv P hf₀_cd]; exact hf₀_derivpi
  · rw [repDeriv1L_ofContDiffOn_eq_deriv P hf₀_cd]; exact hf₀_deriv0
  · intro j
    rw [VSpace.evalVal_ofContDiffOn P hfpi_cd.contDiffOn _ _
      ⟨(P.crackPoint_pos j).le, (P.crackPoint_lt_pi j).le⟩]
    simp [fpi, hq_cp j]
  · intro j; exact VSpace.jumpDeriv1_ofContDiffOn P _ _ _ j
  · rw [repDeriv1L_ofContDiffOn_eq_deriv P hfpi_cd]; exact hfpi_deriv0
  · rw [repDeriv1L_ofContDiffOn_eq_deriv P hfpi_cd]; exact hfpi_derivpi

private lemma exists_crack_nodal_test_functions {m : ℕ} (P : CrackPartition m) (k : Fin m) :
    ∃ ψ_val ψ_slope : VSpace P,
      (∀ j : Fin m, ψ_val.evalVal (P.crackPoint j) = if j = k then 1 else 0) ∧
      (∀ j : Fin m, ψ_val.jumpDeriv1 j = 0) ∧
      repDeriv1L P 0 ψ_val.toPiecewiseH2 ⟨0, P.zero_mem_closedSubinterval_zero⟩ = 0 ∧
      repDeriv1L P (Fin.last m) ψ_val.toPiecewiseH2
        ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ = 0 ∧
      (∀ j : Fin m, repDeriv1L P j.succ ψ_val.toPiecewiseH2
        ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ = 0) ∧
      (∀ j : Fin m, repDeriv1L P j.castSucc ψ_val.toPiecewiseH2
        ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ = 0) ∧
      (∀ j : Fin m, ψ_slope.evalVal (P.crackPoint j) = 0) ∧
      (∀ j : Fin m, ψ_slope.jumpDeriv1 j = 0) ∧
      repDeriv1L P 0 ψ_slope.toPiecewiseH2 ⟨0, P.zero_mem_closedSubinterval_zero⟩ = 0 ∧
      repDeriv1L P (Fin.last m) ψ_slope.toPiecewiseH2
        ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ = 0 ∧
      (∀ j : Fin m, repDeriv1L P j.succ ψ_slope.toPiecewiseH2
        ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ = if j = k then 1 else 0) ∧
      (∀ j : Fin m, repDeriv1L P j.castSucc ψ_slope.toPiecewiseH2
        ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ =
          if j = k then 1 else 0) := by
  let xk := P.crackPoint k
  let B (x : ℝ) : ℝ :=
    x ^ 2 * (x - Real.pi) ^ 2 * ∏ j ∈ Finset.univ.erase k, (x - P.crackPoint j) ^ 2
  have hB_cd : ContDiff ℝ 2 B :=
    (((contDiff_id.pow 2).mul ((contDiff_id.sub contDiff_const).pow 2)).mul
      (contDiff_prod fun j _ ↦ ((contDiff_id.sub contDiff_const).pow 2)))
  have hBxk_ne : B xk ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (P.crackPoint_pos k).ne')
      (pow_ne_zero 2 (sub_ne_zero.mpr (P.crackPoint_lt_pi k).ne))) ?_
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    exact pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦ hjk (P.strictMono_crackPoint.injective h.symm))
  have hB_zero : B 0 = 0 := by simp [B]
  have hB_pi : B Real.pi = 0 := by simp [B]
  have hB_other : ∀ {j : Fin m}, j ≠ k → B (P.crackPoint j) = 0 := fun {j} hjk ↦ by
    dsimp only [B]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) (by simp), mul_zero]
  have hB_deriv0 : deriv B 0 = 0 := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (0 : ℝ) ^ 1 * 1) 0 := (hasDerivAt_id 0).pow 2
    have hd2 : DifferentiableAt ℝ
        (fun x ↦ (x - Real.pi) ^ 2 * ∏ j ∈ Finset.univ.erase k, (x - P.crackPoint j) ^ 2) 0 :=
      ((((contDiff_id.sub contDiff_const).pow 2).mul
        (contDiff_prod (n := 2) fun j _ ↦ ((contDiff_id.sub contDiff_const).pow 2))).differentiable
        (by simp)) 0
    have hBeq : B = fun x ↦ x ^ 2 *
        ((x - Real.pi) ^ 2 * ∏ j ∈ Finset.univ.erase k, (x - P.crackPoint j) ^ 2) := by
      ext x; dsimp [B]; ring
    rw [hBeq, (hd1.fun_mul hd2.hasDerivAt).deriv]; simp
  have hB_derivpi : deriv B Real.pi = 0 := by
    have hd1 : HasDerivAt (fun x : ℝ ↦ (x - Real.pi) ^ 2)
        (2 * (Real.pi - Real.pi) ^ 1 * 1) Real.pi := ((hasDerivAt_id _).sub_const _).pow 2
    have hd2 : DifferentiableAt ℝ
        (fun x ↦ x ^ 2 * ∏ j ∈ Finset.univ.erase k, (x - P.crackPoint j) ^ 2) Real.pi :=
      (((contDiff_id.pow 2).mul
        (contDiff_prod (n := 2) fun j _ ↦ ((contDiff_id.sub contDiff_const).pow 2))).differentiable
        (by simp)) Real.pi
    have hBeq : B = fun x ↦ (x - Real.pi) ^ 2 *
        (x ^ 2 * ∏ j ∈ Finset.univ.erase k, (x - P.crackPoint j) ^ 2) := by
      ext x; dsimp [B]; ring
    rw [hBeq, (hd1.fun_mul hd2.hasDerivAt).deriv]; simp
  have hB_deriv_other : ∀ {j : Fin m}, j ≠ k → deriv B (P.crackPoint j) = 0 := fun {j} hjk ↦ by
    have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
    have hBeq : B = fun x ↦ (x - P.crackPoint j) ^ 2 *
        (x ^ 2 * (x - Real.pi) ^ 2 *
          ∏ r ∈ (Finset.univ.erase k).erase j, (x - P.crackPoint r) ^ 2) := by
      ext x; dsimp only [B]
      rw [← Finset.mul_prod_erase (Finset.univ.erase k) _ hj_mem]; ring
    have hd1 : HasDerivAt (fun x : ℝ ↦ (x - P.crackPoint j) ^ 2)
        (2 * (P.crackPoint j - P.crackPoint j) ^ 1 * 1) (P.crackPoint j) :=
      ((hasDerivAt_id _).sub_const _).pow 2
    have hd2 : DifferentiableAt ℝ
        (fun x ↦ x ^ 2 * (x - Real.pi) ^ 2 *
          ∏ r ∈ (Finset.univ.erase k).erase j, (x - P.crackPoint r) ^ 2) (P.crackPoint j) :=
      ((((contDiff_id.pow 2).mul ((contDiff_id.sub contDiff_const).pow 2)).mul
        (contDiff_prod (n := 2) fun r _ ↦ ((contDiff_id.sub contDiff_const).pow 2))).differentiable
        (by simp)) _
    rw [hBeq, (hd1.fun_mul hd2.hasDerivAt).deriv]; simp
  let fslope (x : ℝ) : ℝ := ((x - xk) / B xk) * B x
  let fval (x : ℝ) : ℝ := ((1 - (deriv B xk / B xk) * (x - xk)) / B xk) * B x
  have hfslope_cd : ContDiff ℝ 2 fslope :=
    (((contDiff_id.sub contDiff_const).div_const _).mul hB_cd)
  have hfval_cd : ContDiff ℝ 2 fval :=
    (((contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _).mul
      hB_cd)
  let ψ_val := VSpace.ofContDiffOn P hfval_cd.contDiffOn
    (by simp [fval, hB_zero]) (by simp [fval, hB_pi])
  let ψ_slope := VSpace.ofContDiffOn P hfslope_cd.contDiffOn
    (by simp [fslope, hB_zero]) (by simp [fslope, hB_pi])
  have hd_fslope : ∀ x, deriv fslope x =
      (1 / B xk) * B x + ((x - xk) / B xk) * deriv B x := fun x ↦
    ((((hasDerivAt_id x).sub_const xk).div_const (B xk)).fun_mul
      ((hB_cd.differentiable (by simp) x).hasDerivAt)).deriv
  have hd_fval : ∀ x, deriv fval x =
      (-(deriv B xk / B xk) / B xk) * B x +
        ((1 - (deriv B xk / B xk) * (x - xk)) / B xk) * deriv B x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - (deriv B xk / B xk) * (y - xk))
        (-(deriv B xk / B xk)) x := by
      simpa using (((hasDerivAt_id x).sub_const xk).const_mul (deriv B xk / B xk)).const_sub 1
    exact ((hlin.div_const (B xk)).fun_mul ((hB_cd.differentiable (by simp) x).hasDerivAt)).deriv
  refine ⟨ψ_val, ψ_slope, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [VSpace.evalVal_ofContDiffOn P hfval_cd.contDiffOn _ _
      ⟨(P.crackPoint_pos j).le, (P.crackPoint_lt_pi j).le⟩]
    by_cases hjk : j = k
    · subst hjk
      simp only [fval, xk, sub_self, mul_zero, sub_zero, one_div, ↓reduceIte]
      exact inv_mul_cancel₀ hBxk_ne
    · simp [fval, hjk, hB_other hjk]
  · intro j; exact VSpace.jumpDeriv1_ofContDiffOn P _ _ _ j
  · rw [repDeriv1L_ofContDiffOn_eq_deriv P hfval_cd]; simp [hd_fval, hB_zero, hB_deriv0]
  · rw [repDeriv1L_ofContDiffOn_eq_deriv P hfval_cd]; simp [hd_fval, hB_pi, hB_derivpi]
  · intro j
    rw [repDeriv1L_ofContDiffOn_eq_deriv P hfval_cd, hd_fval]
    by_cases hjk : j = k
    · subst hjk; dsimp [xk]; field_simp [hBxk_ne]; ring
    · simp [hB_other hjk, hB_deriv_other hjk]
  · intro j
    rw [repDeriv1L_ofContDiffOn_eq_deriv P hfval_cd, hd_fval]
    by_cases hjk : j = k
    · subst hjk; dsimp [xk]; field_simp [hBxk_ne]; ring
    · simp [hB_other hjk, hB_deriv_other hjk]
  · intro j
    rw [VSpace.evalVal_ofContDiffOn P hfslope_cd.contDiffOn _ _
      ⟨(P.crackPoint_pos j).le, (P.crackPoint_lt_pi j).le⟩]
    by_cases hjk : j = k
    · subst hjk; simp [fslope, xk]
    · simp [fslope, hB_other hjk]
  · intro j; exact VSpace.jumpDeriv1_ofContDiffOn P _ _ _ j
  · rw [repDeriv1L_ofContDiffOn_eq_deriv P hfslope_cd]; simp [hd_fslope, hB_zero, hB_deriv0]
  · rw [repDeriv1L_ofContDiffOn_eq_deriv P hfslope_cd]; simp [hd_fslope, hB_pi, hB_derivpi]
  · intro j
    rw [repDeriv1L_ofContDiffOn_eq_deriv P hfslope_cd, hd_fslope]
    by_cases hjk : j = k
    · subst hjk
      simp only [xk, sub_self, zero_div, zero_mul, add_zero, one_div, ↓reduceIte]
      exact inv_mul_cancel₀ hBxk_ne
    · simp [hjk, hB_other hjk, hB_deriv_other hjk]
  · intro j
    rw [repDeriv1L_ofContDiffOn_eq_deriv P hfslope_cd, hd_fslope]
    by_cases hjk : j = k
    · subst hjk
      simp only [xk, sub_self, zero_div, zero_mul, add_zero, one_div, ↓reduceIte]
      exact inv_mul_cancel₀ hBxk_ne
    · simp [hjk, hB_other hjk, hB_deriv_other hjk]

/-- **Boundary and crack junction conditions on the operator domain:** when all rotational
flexibilities `θ j` are positive, every `u : operatorDomain P θ` satisfies the hinged boundary
conditions `u(0) = u''(0) = 0` and `u(π) = u''(π) = 0`, together with continuity of deflection
`J[u](xⱼ) = 0`, continuity of shear `J[u'''](xⱼ) = 0`, continuity of bending moment
`J[u''](xⱼ) = 0`, and the rotational spring jump law `J[u'](xⱼ) = θ j * u''(xⱼ±)`. -/
theorem boundary_and_crack_conditions_of_mem_operatorDomain {m : ℕ} (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) (u : operatorDomain P θ) :
    let m₂ := bendingMomentH2 P θ u
    u.1.evalVal 0 = 0 ∧
    u.1.evalVal Real.pi = 0 ∧
    leftZeroValL P m₂ = 0 ∧
    rightPiValL P m₂ = 0 ∧
    (∀ j : Fin m, jumpValL P j u.1.toPiecewiseH2 = 0) ∧
    (∀ j : Fin m, jumpDeriv1L P j m₂ = 0) ∧
    (∀ j : Fin m, jumpValL P j m₂ = 0) ∧
    (∀ j : Fin m,
      u.1.jumpDeriv1 j =
        θ j * repValL P j.succ m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩) ∧
    (∀ j : Fin m,
      u.1.jumpDeriv1 j =
        θ j * repValL P j.castSucc m₂
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩) := by
  intro m₂
  obtain ⟨-, -, hjump_u⟩ := (mem_vSubmodule_iff P u.1.toPiecewiseH2).mp u.1.mem_vSubmodule
  obtain ⟨χ₀, χpi, hχ₀_cp, hχ₀_jmp, hχ₀_pi, hχ₀_0, hχpi_cp, hχpi_jmp, hχpi_0, hχpi_pi⟩ :=
    exists_boundary_slope_test_functions P
  have hχ₀_same : ∀ j : Fin m,
      repDeriv1L P j.succ χ₀.toPiecewiseH2
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ =
        repDeriv1L P j.castSucc χ₀.toPiecewiseH2
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ := fun j ↦
    sub_eq_zero.mp (by simpa only [VSpace.jumpDeriv1_def, jumpDeriv1L_apply] using hχ₀_jmp j)
  have hχpi_same : ∀ j : Fin m,
      repDeriv1L P j.succ χpi.toPiecewiseH2
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ =
        repDeriv1L P j.castSucc χpi.toPiecewiseH2
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ := fun j ↦
    sub_eq_zero.mp (by simpa only [VSpace.jumpDeriv1_def, jumpDeriv1L_apply] using hχpi_jmp j)
  have hshear : ∀ k : Fin m, jumpDeriv1L P k m₂ = 0 := fun k ↦ by
    obtain ⟨ψ_val, -, hψv_cp, hψv_jmp, hψv_0, hψv_pi, hψv_r, hψv_l, -⟩ :=
      exists_crack_nodal_test_functions P k
    have hb := boundary_form_zero_of_mem_operatorDomain P θ u ψ_val
    simpa only [crackMomentSlopeDiff_def, hψv_cp, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hψv_pi, hψv_0, sub_zero, hψv_r, hψv_l,
      Finset.sum_const_zero, hψv_jmp, add_zero] using hb
  have hjmom : ∀ k : Fin m, jumpValL P k m₂ = 0 := fun k ↦ by
    obtain ⟨-, ψ_slope, -, -, -, -, -, -, hψs_cp, hψs_jmp, hψs_0, hψs_pi, hψs_r, hψs_l⟩ :=
      exists_crack_nodal_test_functions P k
    have hb := boundary_form_zero_of_mem_operatorDomain P θ u ψ_slope
    have hterm : ∑ j : Fin m, crackMomentSlopeDiff P m₂ ψ_slope j = jumpValL P k m₂ := by
      simp only [crackMomentSlopeDiff_def, hψs_r, hψs_l]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp [jumpValL_apply]
    change _ - (∑ j : Fin m, crackMomentSlopeDiff P m₂ ψ_slope j) + _ = 0 at hb
    rw [hterm] at hb
    simpa only [hψs_cp, mul_zero, Finset.sum_const_zero, hψs_pi, hψs_0, sub_zero, hψs_jmp,
      add_zero, zero_sub, neg_eq_zero] using hb
  have hm_eq : ∀ j : Fin m,
      repValL P j.succ m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ =
        repValL P j.castSucc m₂
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ := fun j ↦
    sub_eq_zero.mp (by simpa only [jumpValL_apply] using hjmom j)
  have hm2_0 : leftZeroValL P m₂ = 0 := by
    have hb0 := boundary_form_zero_of_mem_operatorDomain P θ u χ₀
    have hsum_χ₀ : ∑ j : Fin m, crackMomentSlopeDiff P m₂ χ₀ j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [crackMomentSlopeDiff_def, hm_eq j, hχ₀_same j, sub_self]
    change _ - (∑ j : Fin m, crackMomentSlopeDiff P m₂ χ₀ j) + _ = 0 at hb0
    rw [hsum_χ₀] at hb0
    simpa only [hχ₀_cp, mul_zero, Finset.sum_const_zero, hχ₀_pi, hχ₀_0, mul_one, zero_sub,
      sub_zero, hχ₀_jmp, add_zero, zero_add, neg_eq_zero] using hb0
  have hm2_pi : rightPiValL P m₂ = 0 := by
    have hbpi := boundary_form_zero_of_mem_operatorDomain P θ u χpi
    have hsum_χpi : ∑ j : Fin m, crackMomentSlopeDiff P m₂ χpi j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [crackMomentSlopeDiff_def, hm_eq j, hχpi_same j, sub_self]
    change _ - (∑ j : Fin m, crackMomentSlopeDiff P m₂ χpi j) + _ = 0 at hbpi
    rw [hsum_χpi] at hbpi
    simpa only [hχpi_cp, mul_zero, Finset.sum_const_zero, hχpi_pi, hχpi_0, mul_one, sub_zero,
      hχpi_jmp, add_zero, zero_add] using hbpi
  have hspring : ∀ k : Fin m,
      u.1.jumpDeriv1 k =
        θ k * repValL P k.succ m₂ ⟨P.crackPoint k, P.crackPoint_mem_closedSubinterval_succ k⟩ :=
    fun k ↦ by
      have hb := boundary_form_zero_of_mem_operatorDomain P θ u (VSpace.tent P k)
      have h_tent_sum : ∑ j : Fin m, crackMomentSlopeDiff P m₂ (VSpace.tent P k) j =
          repValL P k.succ m₂ ⟨P.crackPoint k, P.crackPoint_mem_closedSubinterval_succ k⟩ := by
        have hcongr : ∀ j : Fin m, crackMomentSlopeDiff P m₂ (VSpace.tent P k) j =
            repValL P j.succ m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ *
              (VSpace.tent P k).jumpDeriv1 j := fun j ↦ by
          rw [crackMomentSlopeDiff_def, ← hm_eq j, ← mul_sub, ← jumpDeriv1L_apply,
            ← VSpace.jumpDeriv1_def]
        simp_rw [hcongr, VSpace.jumpDeriv1_tent, mul_ite, mul_one, mul_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h_jump_sum : ∑ j : Fin m,
          (1 / θ j) * u.1.jumpDeriv1 j * (VSpace.tent P k).jumpDeriv1 j =
          (1 / θ k) * u.1.jumpDeriv1 k := by
        simp_rw [VSpace.jumpDeriv1_tent, mul_ite, mul_one, mul_zero]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hb' : (∑ j : Fin m, jumpDeriv1L P j m₂ * (VSpace.tent P k).evalVal (P.crackPoint j)) +
          (rightPiValL P m₂ *
              repDeriv1L P (Fin.last m) (VSpace.tent P k).toPiecewiseH2
                ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ -
            leftZeroValL P m₂ *
              repDeriv1L P 0 (VSpace.tent P k).toPiecewiseH2
                ⟨0, P.zero_mem_closedSubinterval_zero⟩) -
          (∑ j : Fin m, crackMomentSlopeDiff P m₂ (VSpace.tent P k) j) +
          ∑ j : Fin m, (1 / θ j) * u.1.jumpDeriv1 j * (VSpace.tent P k).jumpDeriv1 j = 0 := hb
      rw [h_tent_sum, h_jump_sum] at hb'
      simp only [hshear, zero_mul, Finset.sum_const_zero, hm2_pi, hm2_0, sub_zero, add_zero] at hb'
      have hdiv : repValL P k.succ m₂ ⟨P.crackPoint k, P.crackPoint_mem_closedSubinterval_succ k⟩ =
          (1 / θ k) * u.1.jumpDeriv1 k := by linarith
      rw [hdiv, ← mul_assoc, mul_one_div_cancel (hθ k).ne', one_mul]
  exact ⟨u.1.evalVal_zero_point, u.1.evalVal_pi, hm2_0, hm2_pi, hjump_u, hshear, hjmom,
    hspring, fun j ↦ (hspring j).trans (congrArg (θ j * ·) (hm_eq j))⟩

/-- **Converse domain characterization:**
when all flexibilities `θ j` are positive, if `u : VSpace P` admits a bending-moment lift
`m₂ : PiecewiseH2 P` (`valH P m₂ = u.deriv2H`) satisfying the hinged moment boundary conditions
`m₂(0) = m₂(π) = 0`, zero shear jump `J[m₂'](xⱼ) = 0`, zero moment jump `J[m₂](xⱼ) = 0`, and the
rotational spring law `J[u'](xⱼ) = θ j * m₂(xⱼ⁺)`, then `u ∈ operatorDomain P θ` with
`operatorActionH P θ = deriv2H P m₂`. -/
theorem mem_operatorDomain_of_bendingMoment {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) {u : VSpace P} {m₂ : PiecewiseH2 P} (hm₂ : valH P m₂ = u.deriv2H)
    (hm2_0 : leftZeroValL P m₂ = 0) (hm2_pi : rightPiValL P m₂ = 0)
    (hshear : ∀ j : Fin m, jumpDeriv1L P j m₂ = 0)
    (hjmom : ∀ j : Fin m, jumpValL P j m₂ = 0)
    (hspring : ∀ j : Fin m,
      u.jumpDeriv1 j =
        θ j * repValL P j.succ m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩) :
    ∃ hu : u ∈ operatorDomain P θ, operatorActionH P θ ⟨u, hu⟩ = deriv2H P m₂ := by
  have hrel : crackedOperator P θ u = embedDualH P (deriv2H P m₂) := by
    ext v
    rw [crackedOperator_def, embedDualH_apply, embedH_apply,
      crackedBilin_eq_inner_add_boundary_terms P θ hm₂ v]
    have hm_eq : ∀ j : Fin m,
        repValL P j.castSucc m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ =
          repValL P j.succ m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ :=
      fun j ↦ (sub_eq_zero.mp (by rw [← jumpValL_apply]; exact hjmom j)).symm
    have hcancel : (∑ j : Fin m, crackMomentSlopeDiff P m₂ v j) =
        ∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [crackMomentSlopeDiff_def, hm_eq j, ← mul_sub, ← jumpDeriv1L_apply,
          ← VSpace.jumpDeriv1_def, hspring j, ← mul_assoc, one_div_mul_cancel (hθ j).ne', one_mul]
    change _ - (∑ j : Fin m, crackMomentSlopeDiff P m₂ v j) + _ = _
    rw [hcancel]
    simp only [hshear, zero_mul, Finset.sum_const_zero, hm2_pi, hm2_0, sub_zero, add_zero]
    ring
  exact ⟨(mem_operatorDomain_iff P θ u).mpr ⟨deriv2H P m₂, hrel⟩,
    eq_operatorActionH_of_crackedOperator_eq P θ hrel⟩

/-! #### Remark on Failure of Global `H⁴(0, π)` Regularity (line 452) -/

/-- **Failure of global `H⁴(0, π)` regularity:** when `0 < m` and all
flexibilities `θ j > 0`, `operatorDomain P θ` is NOT contained in global `H⁴(0, π)`: there exists
`u ∈ operatorDomain P θ` whose value function `u.1.evalVal` does not even lie in global
`H²(0, π)` (hence not in `H⁴(0, π)`), because its first derivative has a nonzero jump at `x₁`. -/
theorem not_global_h4_of_mem_operatorDomain {m : ℕ} (hm : 0 < m) (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) :
    ∃ u : operatorDomain P θ,
      ¬ ∃ w : TauCeti.Wkp volume IntervalOpen0Pi 2 4,
        (TauCeti.Wkp.value 4 w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] u.1.evalVal := by
  let sinV : VSpace P :=
    VSpace.ofContDiffOn P (Real.contDiff_sin (n := 2)).contDiffOn Real.sin_zero Real.sin_pi
  let m₀ : PiecewiseH2 P := sinV.toPiecewiseH2
  let u₀ : VSpace P :=
    -sinV + ∑ j : Fin m, (θ j * Real.sin (P.crackPoint j)) • VSpace.tent P j
  have hderiv2_sin : sinV.deriv2H = -sinV.valH := by
    ext1 i; apply Lp.ext
    have hcd : ContDiffOn ℝ 2 Real.sin (Set.Icc 0 Real.pi) :=
      (Real.contDiff_sin (n := 2)).contDiffOn
    have hd2 : deriv (deriv Real.sin) = fun x ↦ -Real.sin x := by
      ext x; rw [Real.deriv_sin, Real.deriv_cos]
    filter_upwards [VSpace.deriv2H_ofContDiffOn_ae P hcd Real.sin_zero Real.sin_pi i,
      Lp.coeFn_neg (sinV.valH i), repValL_ae_eq P i sinV.toPiecewiseH2,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (P.subinterval i))] with x hx1 hx2 hx3 hxi
    have hneg : ((-sinV.valH) i : ℝ → ℝ) x = -(sinV.valH i : ℝ → ℝ) x := hx2
    rw [hx1, hd2, hneg, VSpace.valH_def, hx3,
      projIcc_of_mem (P.node_lt_succ i).le (Set.Ioo_subset_Icc_self hxi),
      ← sinV.evalVal_eq_repValL i (Set.Ioo_subset_Icc_self hxi),
      VSpace.evalVal_ofContDiffOn P hcd Real.sin_zero Real.sin_pi
        (P.closedSubinterval_subset_Icc i (Set.Ioo_subset_Icc_self hxi))]
  have hm₀_val : valH P m₀ = u₀.deriv2H := by
    have hlin : ∀ s : Finset (Fin m),
        (∑ j ∈ s, (θ j * Real.sin (P.crackPoint j)) • VSpace.tent P j).deriv2H = 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, VSpace.deriv2H_add, VSpace.deriv2H_smul,
          VSpace.deriv2H_tent, smul_zero, zero_add, ih]
    rw [show u₀.deriv2H = (-sinV).deriv2H +
        (∑ j : Fin m, (θ j * Real.sin (P.crackPoint j)) • VSpace.tent P j).deriv2H from
      VSpace.deriv2H_add _ _, hlin Finset.univ, add_zero, VSpace.deriv2H_neg, hderiv2_sin,
      neg_neg, VSpace.valH_def]
  have hu₀_jmp : ∀ k : Fin m, u₀.jumpDeriv1 k = θ k * Real.sin (P.crackPoint k) := fun k ↦ by
    have hlin : ∀ s : Finset (Fin m),
        (∑ j ∈ s, (θ j * Real.sin (P.crackPoint j)) • VSpace.tent P j).jumpDeriv1 k =
          ∑ j ∈ s, (θ j * Real.sin (P.crackPoint j)) * (if k = j then 1 else 0) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, VSpace.jumpDeriv1_add,
          VSpace.jumpDeriv1_smul, VSpace.jumpDeriv1_tent, ih]
    rw [show u₀.jumpDeriv1 k = (-sinV).jumpDeriv1 k +
        (∑ j : Fin m, (θ j * Real.sin (P.crackPoint j)) • VSpace.tent P j).jumpDeriv1 k from
      VSpace.jumpDeriv1_add _ _ k, VSpace.jumpDeriv1_neg,
      show sinV.jumpDeriv1 k = 0 from
        VSpace.jumpDeriv1_ofContDiffOn P _ Real.sin_zero Real.sin_pi k,
      neg_zero, zero_add, hlin Finset.univ]
    simp
  obtain ⟨hm0_0, hm0_pi, hm0_jval⟩ :=
    (mem_vSubmodule_iff P m₀).mp sinV.mem_vSubmodule
  have hm0_shear : ∀ j : Fin m, jumpDeriv1L P j m₀ = 0 := fun j ↦ by
    simpa only [VSpace.jumpDeriv1_def] using
      VSpace.jumpDeriv1_ofContDiffOn P (Real.contDiff_sin (n := 2)).contDiffOn
        Real.sin_zero Real.sin_pi j
  have hm0_spring : ∀ j : Fin m,
      u₀.jumpDeriv1 j =
        θ j * repValL P j.succ m₀ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ :=
    fun j ↦ by
      rw [← sinV.evalVal_eq_repValL j.succ (P.crackPoint_mem_closedSubinterval_succ j),
        VSpace.evalVal_ofContDiffOn P (Real.contDiff_sin (n := 2)).contDiffOn Real.sin_zero
          Real.sin_pi ⟨(P.crackPoint_pos j).le, (P.crackPoint_lt_pi j).le⟩, hu₀_jmp j]
  obtain ⟨hu₀_dom, -⟩ :=
    mem_operatorDomain_of_bendingMoment P hθ hm₀_val hm0_0 hm0_pi hm0_shear hm0_jval hm0_spring
  refine ⟨⟨u₀, hu₀_dom⟩, ?_⟩
  rintro ⟨w₄, hw₄⟩
  let w₂ : TauCeti.Wkp volume IntervalOpen0Pi 2 2 :=
    TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 w₄)
  have hw₂_ae : (TauCeti.Wkp.value 2 w₂ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      u₀.evalVal := by
    simpa only [w₂, ← TauCeti.Wkp.value_succ 2, ← TauCeti.Wkp.value_succ 3] using hw₄
  let j₀ : Fin m := ⟨0, hm⟩
  let x₀ := P.crackPoint j₀
  let F : ℝ → ℝ := fun t ↦
    TauCeti.W1p.intervalRepresentativeL (p := 2) Real.pi_pos
      (TauCeti.Wkp.lowerOrder 1 w₂) (projIcc 0 Real.pi Real.pi_pos.le t)
  let G : ℝ → ℝ := fun t ↦
    TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) Real.pi_pos w₂
      (projIcc 0 Real.pi Real.pi_pos.le t)
  have hFw₂ : (TauCeti.Wkp.value 2 w₂ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] F := by
    rw [← TauCeti.Wkp.value_lowerOrder_one]
    exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.pi_pos (TauCeti.Wkp.lowerOrder 1 w₂)
  have hFcont : Continuous F :=
    (TauCeti.W1p.intervalRepresentativeL Real.pi_pos
      (TauCeti.Wkp.lowerOrder 1 w₂)).continuous.comp continuous_projIcc
  have hGcont : Continuous G :=
    (TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w₂).continuous.comp continuous_projIcc
  have hFu₀_on : Set.EqOn F u₀.evalVal (Set.Ioo 0 Real.pi) :=
    Measure.eqOn_open_of_ae_eq (hFw₂.symm.trans hw₂_ae) isOpen_Ioo
      hFcont.continuousOn (u₀.continuousOn_evalVal.mono Set.Ioo_subset_Icc_self)
  have hg_sub : ∀ (i : Fin (m + 1)) (x : ℝ) (hxi : x ∈ P.subinterval i),
      repDeriv1L P i u₀.toPiecewiseH2 ⟨x, P.subinterval_subset_closedSubinterval i hxi⟩ = G x := by
    intro i x hxi
    have hx0pi : x ∈ Set.Ioo 0 Real.pi := P.subinterval_subset_Ioo i hxi
    let Fi : ℝ → ℝ := fun t ↦
      TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i)
        (TauCeti.Wkp.lowerOrder 1 (u₀.toPiecewiseH2 i).wkp)
        (projIcc _ _ (P.node_lt_succ i).le t)
    have hnhds : Fi =ᶠ[𝓝 x] F := by
      filter_upwards [(isOpen_Ioo : IsOpen (P.subinterval i)).mem_nhds hxi] with t hti
      have hti_Icc : t ∈ P.closedSubinterval i := P.subinterval_subset_closedSubinterval i hti
      rw [show Fi t = repValL P i u₀.toPiecewiseH2 ⟨t, hti_Icc⟩ by
          rw [repValL_eq_intervalRepresentativeL]
          simp [Fi, projIcc_of_mem (P.node_lt_succ i).le hti_Icc],
        ← u₀.evalVal_eq_repValL i hti_Icc, hFu₀_on (P.subinterval_subset_Ioo i hti)]
    have hdFi := (TauCeti.Wkp.hasDerivAt_intervalRepresentativeL (p := 2)
      (P.node_lt_succ i) (u₀.toPiecewiseH2 i).wkp hxi).deriv
    have hdF := (TauCeti.Wkp.hasDerivAt_intervalRepresentativeL (p := 2)
      Real.pi_pos w₂ hx0pi).deriv
    rw [repDeriv1L_eq_derivIntervalRepresentativeL, ← hdFi, hnhds.deriv_eq, hdF]
    simp [G, projIcc_of_mem Real.pi_pos.le (Set.Ioo_subset_Icc_self hx0pi)]
  have hlimL : repDeriv1L P j₀.castSucc u₀.toPiecewiseH2
      ⟨x₀, P.crackPoint_mem_closedSubinterval_castSucc j₀⟩ = G x₀ := by
    have hc : Continuous (fun x : ℝ ↦ repDeriv1L P j₀.castSucc u₀.toPiecewiseH2
        (projIcc _ _ (P.node_lt_succ j₀.castSucc).le x)) :=
      (repDeriv1L P j₀.castSucc u₀.toPiecewiseH2).continuous.comp continuous_projIcc
    have h1 : Tendsto (fun x : ℝ ↦ repDeriv1L P j₀.castSucc u₀.toPiecewiseH2
        (projIcc _ _ (P.node_lt_succ j₀.castSucc).le x)) (𝓝[<] x₀)
        (𝓝 (repDeriv1L P j₀.castSucc u₀.toPiecewiseH2
          ⟨x₀, P.crackPoint_mem_closedSubinterval_castSucc j₀⟩)) := by
      have hpt : projIcc (P.node j₀.castSucc.castSucc) (P.node j₀.castSucc.succ)
          (P.node_lt_succ j₀.castSucc).le x₀ =
          ⟨x₀, P.crackPoint_mem_closedSubinterval_castSucc j₀⟩ :=
        projIcc_of_mem (P.node_lt_succ j₀.castSucc).le
          (P.crackPoint_mem_closedSubinterval_castSucc j₀)
      simpa only [hpt] using (hc.continuousAt (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ repDeriv1L P j₀.castSucc u₀.toPiecewiseH2
        (projIcc _ _ (P.node_lt_succ j₀.castSucc).le x)) (𝓝[<] x₀) (𝓝 (G x₀)) := by
      refine (hGcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      have hx₀_node : P.node j₀.castSucc.succ = x₀ := by
        simpa only [Fin.succ_castSucc] using (P.crackPoint_def j₀).symm
      have hlt : P.node j₀.castSucc.castSucc < x₀ := by
        rw [← hx₀_node]; exact P.node_lt_succ j₀.castSucc
      filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
      have hxi : x ∈ P.subinterval j₀.castSucc := ⟨hx.1, hx₀_node.symm ▸ hx.2⟩
      have hpt := projIcc_of_mem (P.node_lt_succ j₀.castSucc).le
        (P.subinterval_subset_closedSubinterval j₀.castSucc hxi)
      simpa only [hpt] using (hg_sub j₀.castSucc x hxi).symm
    exact tendsto_nhds_unique h1 h2
  have hlimR : repDeriv1L P j₀.succ u₀.toPiecewiseH2
      ⟨x₀, P.crackPoint_mem_closedSubinterval_succ j₀⟩ = G x₀ := by
    have hc : Continuous (fun x : ℝ ↦ repDeriv1L P j₀.succ u₀.toPiecewiseH2
        (projIcc _ _ (P.node_lt_succ j₀.succ).le x)) :=
      (repDeriv1L P j₀.succ u₀.toPiecewiseH2).continuous.comp continuous_projIcc
    have h1 : Tendsto (fun x : ℝ ↦ repDeriv1L P j₀.succ u₀.toPiecewiseH2
        (projIcc _ _ (P.node_lt_succ j₀.succ).le x)) (𝓝[>] x₀)
        (𝓝 (repDeriv1L P j₀.succ u₀.toPiecewiseH2
          ⟨x₀, P.crackPoint_mem_closedSubinterval_succ j₀⟩)) := by
      have hpt : projIcc (P.node j₀.succ.castSucc) (P.node j₀.succ.succ)
          (P.node_lt_succ j₀.succ).le x₀ =
          ⟨x₀, P.crackPoint_mem_closedSubinterval_succ j₀⟩ :=
        projIcc_of_mem (P.node_lt_succ j₀.succ).le
          (P.crackPoint_mem_closedSubinterval_succ j₀)
      simpa only [hpt] using (hc.continuousAt (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun x : ℝ ↦ repDeriv1L P j₀.succ u₀.toPiecewiseH2
        (projIcc _ _ (P.node_lt_succ j₀.succ).le x)) (𝓝[>] x₀) (𝓝 (G x₀)) := by
      refine (hGcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      have hx₀_node : P.node j₀.succ.castSucc = x₀ := (P.crackPoint_def j₀).symm
      have hlt : x₀ < P.node j₀.succ.succ := by
        rw [← hx₀_node]; exact P.node_lt_succ j₀.succ
      filter_upwards [Ioo_mem_nhdsGT hlt] with x hx
      have hxi : x ∈ P.subinterval j₀.succ := ⟨hx₀_node.symm ▸ hx.1, hx.2⟩
      have hpt := projIcc_of_mem (P.node_lt_succ j₀.succ).le
        (P.subinterval_subset_closedSubinterval j₀.succ hxi)
      simpa only [hpt] using (hg_sub j₀.succ x hxi).symm
    exact tendsto_nhds_unique h1 h2
  have hjmp0 : u₀.jumpDeriv1 j₀ = 0 := by
    rw [VSpace.jumpDeriv1_def, jumpDeriv1L_apply, hlimR, hlimL, sub_self]
  have hjmp_pos : 0 < u₀.jumpDeriv1 j₀ := by
    rw [hu₀_jmp j₀]
    exact mul_pos (hθ j₀)
      (Real.sin_pos_of_pos_of_lt_pi (P.crackPoint_pos j₀) (P.crackPoint_lt_pi j₀))
  linarith

end BoundaryAndCrackAbsorption

/-! ### Section 2: Spectral Theory of `𝒜` (Lemma 4.4 `\label{var:lemma20}`) -/

section SpectralTheory

private lemma rpow_fourth_root_pow_four {μ : ℝ} (hμ : 0 ≤ μ) :
    (μ ^ ((1 : ℝ) / 4)) ^ 4 = μ := by
  rw [← Real.rpow_natCast (μ ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hμ]
  norm_num

/-- **Spectral eigenbasis of the cracked-beam variational operator:** when all rotational
flexibilities `θ j` are positive,
there exist an `ℕ`-indexed Hilbert basis `basis` of `HSpace P`, a monotone divergent sequence of
positive spectral roots `lam : ℕ → ℝ` (`0 < lam k`, `lam k ^ 4 → ∞`), and eigenfunctions
`φ : ℕ → operatorDomain P θ` such that `(φ k).1.valH = basis k`, `operatorActionH P θ (φ k) =
(lam k ^ 4) • (φ k).1.valH` (so on every subinterval `lᵢ`, `φₖ'''' = λₖ⁴ φₖ` a.e. in `H⁴(lᵢ)` and
`φₖ` satisfies the hinged boundary and crack conditions). -/
theorem exists_cracked_eigenbasis {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) :
    ∃ (basis : HilbertBasis ℕ ℝ (HSpace P)) (lam : ℕ → ℝ) (φ : ℕ → operatorDomain P θ),
      (∀ k, 0 < lam k) ∧
      Monotone lam ∧
      Tendsto (fun k ↦ lam k ^ 4) atTop atTop ∧
      Tendsto lam atTop atTop ∧
      (∀ k, (φ k).1.valH = basis k) ∧
      (∀ k v, crackedBilin P θ (φ k).1 v = (lam k ^ 4) * ⟪(φ k).1.valH, v.valH⟫_ℝ) ∧
      (∀ k, operatorActionH P θ (φ k) = (lam k ^ 4) • (φ k).1.valH) ∧
      ∀ k i, wkpFourDeriv4L2 P θ (φ k) i = (lam k ^ 4) • (φ k).1.valH i := by
  obtain ⟨basis, μ, eigvec, hμ_pos, hμ_mono, hμ_top, hJ_eq, hvar, -⟩ :=
    (isCoercive_crackedBilin P hθ).exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      (isCompactOperator_embedH P) (denseRange_embedH P) (crackedBilin_symm P θ)
      (not_finiteDimensional_hSpace P)
  let lam : ℕ → ℝ := fun k ↦ (μ k) ^ ((1 : ℝ) / 4)
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ Real.rpow_pos_of_pos (hμ_pos k) _
  have hlam_pow : ∀ k, lam k ^ 4 = μ k := fun k ↦ rpow_fourth_root_pow_four (hμ_pos k).le
  have hlam_mono : Monotone lam := fun a b hab ↦
    Real.rpow_le_rpow (hμ_pos a).le (hμ_mono hab) (by positivity)
  have hlam_top : Tendsto lam atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp hμ_top
  have hdom : ∀ k, eigvec k ∈ operatorDomain P θ := fun k ↦ by
    refine (mem_operatorDomain_iff P θ (eigvec k)).mpr ⟨μ k • (eigvec k).valH, ?_⟩
    ext v
    rw [crackedOperator_def, embedDualH_apply, embedH_apply, inner_smul_left,
      RCLike.conj_to_real]
    simpa only [embedH_apply] using hvar k v
  let φ : ℕ → operatorDomain P θ := fun k ↦ ⟨eigvec k, hdom k⟩
  have hact : ∀ k, operatorActionH P θ (φ k) = (lam k ^ 4) • (φ k).1.valH := fun k ↦ by
    refine eq_operatorActionH_of_crackedOperator_eq P θ ?_
    ext v
    rw [crackedOperator_def, embedDualH_apply, embedH_apply, inner_smul_left,
      RCLike.conj_to_real, hlam_pow]
    simpa only [embedH_apply] using hvar k v
  refine ⟨basis, lam, φ, hlam_pos, hlam_mono, ?_, hlam_top, ?_, ?_, hact, ?_⟩
  · simpa only [hlam_pow] using hμ_top
  · intro k; simpa only [embedH_apply] using hJ_eq k
  · intro k v
    rw [hlam_pow]
    simpa only [embedH_apply] using hvar k v
  · intro k i
    rw [wkpFourDeriv4L2_eq_operatorActionH, hact k, PiLp.smul_apply]

/-- Canonical complete orthonormal basis of `HSpace P` consisting of cracked-beam eigenfunctions. -/
def spectralBasis {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) : HilbertBasis ℕ ℝ (HSpace P) :=
  (exists_cracked_eigenbasis P hθ).choose

/-- Positive nondecreasing sequence `λₖ > 0` of cracked-beam spectral roots. -/
def spectralRoot {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) : ℕ → ℝ :=
  (exists_cracked_eigenbasis P hθ).choose_spec.choose

/-- Sequence `λₖ⁴ > 0` of cracked-beam operator eigenvalues. -/
@[expose] def spectralEigenvalue {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) : ℝ :=
  spectralRoot P hθ k ^ 4

/-- Definitional formula `spectralEigenvalue P hθ k = spectralRoot P hθ k ^ 4`. -/
theorem spectralEigenvalue_def {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) :
    spectralEigenvalue P hθ k = spectralRoot P hθ k ^ 4 := rfl

/-- Sequence `φₖ ∈ operatorDomain P θ` of cracked-beam eigenfunctions. -/
def spectralEigenfunction {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) : ℕ → operatorDomain P θ :=
  (exists_cracked_eigenbasis P hθ).choose_spec.choose_spec.choose

theorem spectralRoot_pos {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) : 0 < spectralRoot P hθ k :=
  (exists_cracked_eigenbasis P hθ).choose_spec.choose_spec.choose_spec.1 k

theorem spectralEigenvalue_pos {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) : 0 < spectralEigenvalue P hθ k :=
  pow_pos (spectralRoot_pos P hθ k) 4

theorem monotone_spectralRoot {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) : Monotone (spectralRoot P hθ) :=
  (exists_cracked_eigenbasis P hθ).choose_spec.choose_spec.choose_spec.2.1

theorem monotone_spectralEigenvalue {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) : Monotone (spectralEigenvalue P hθ) := fun _ _ hab ↦
  pow_le_pow_left₀ (spectralRoot_pos P hθ _).le (monotone_spectralRoot P hθ hab) 4

theorem tendsto_spectralEigenvalue_atTop {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) :
    Tendsto (spectralEigenvalue P hθ) atTop atTop :=
  (exists_cracked_eigenbasis P hθ).choose_spec.choose_spec.choose_spec.2.2.1

theorem tendsto_spectralRoot_atTop {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) :
    Tendsto (spectralRoot P hθ) atTop atTop :=
  (exists_cracked_eigenbasis P hθ).choose_spec.choose_spec.choose_spec.2.2.2.1

@[simp]
theorem spectralEigenfunction_valH {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) :
    (spectralEigenfunction P hθ k).1.valH = spectralBasis P hθ k :=
  (exists_cracked_eigenbasis P hθ).choose_spec.choose_spec.choose_spec.2.2.2.2.1 k

theorem crackedBilin_spectralEigenfunction {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) (v : VSpace P) :
    crackedBilin P θ (spectralEigenfunction P hθ k).1 v =
      spectralEigenvalue P hθ k * ⟪(spectralEigenfunction P hθ k).1.valH, v.valH⟫_ℝ :=
  (exists_cracked_eigenbasis P hθ).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1 k v

@[simp]
theorem operatorActionH_spectralEigenfunction {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) :
    operatorActionH P θ (spectralEigenfunction P hθ k) =
      spectralEigenvalue P hθ k • (spectralEigenfunction P hθ k).1.valH :=
  (exists_cracked_eigenbasis P hθ).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1 k

theorem wkpFourDeriv4L2_spectralEigenfunction {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) (i : Fin (m + 1)) :
    wkpFourDeriv4L2 P θ (spectralEigenfunction P hθ k) i =
      spectralEigenvalue P hθ k • (spectralEigenfunction P hθ k).1.valH i :=
  (exists_cracked_eigenbasis P hθ).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2 k i

/-- Every cracked-beam eigenfunction `spectralEigenfunction P hθ k` satisfies the hinged boundary
and crack junction conditions. -/
theorem boundary_and_crack_conditions_spectralEigenfunction {m : ℕ} (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) (k : ℕ) :
    let u := spectralEigenfunction P hθ k
    let m₂ := bendingMomentH2 P θ u
    u.1.evalVal 0 = 0 ∧
    u.1.evalVal Real.pi = 0 ∧
    leftZeroValL P m₂ = 0 ∧
    rightPiValL P m₂ = 0 ∧
    (∀ j : Fin m, jumpValL P j u.1.toPiecewiseH2 = 0) ∧
    (∀ j : Fin m, jumpDeriv1L P j m₂ = 0) ∧
    (∀ j : Fin m, jumpValL P j m₂ = 0) ∧
    (∀ j : Fin m,
      u.1.jumpDeriv1 j =
        θ j * repValL P j.succ m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩) ∧
    (∀ j : Fin m,
      u.1.jumpDeriv1 j =
        θ j * repValL P j.castSucc m₂
          ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩) :=
  boundary_and_crack_conditions_of_mem_operatorDomain P hθ (spectralEigenfunction P hθ k)

end SpectralTheory

end Papers.arxiv_2110_06406

end
