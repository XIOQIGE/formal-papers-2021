module

/- Source paper attribution (adapted work):
   Adapted from: Wayne M. Lawton, "An Explanation of Mellin's 1921 Paper",
   arXiv:2110.00281 (v1), https://arxiv.org/abs/2110.00281. Copyright (c) 2021 Wayne M. Lawton,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: formalized in Lean 4; no endorsement by the original author is
   implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Principal Solution of Mellin's Reduced Polynomial Equation

Lean 4 formalization of Equation (1), Lemma 1, Equation (2), Lemma 2, and Appendix Propositions 1–2
of Wayne M. Lawton, *An Explanation of Mellin's 1921 Paper*, `arXiv:2110.00281v1`.

## Main declarations

* `mellinReducedPoly`, `realMellinReducedPoly`, `IsMellinPrincipalSolution`,
  `IsComplexMellinPrincipalSolution`:
  the reduced polynomial equation (1) and real/complex principal solution predicates.
* `eqOn_of_isMellinPrincipalSolution`, `eqOn_of_isComplexMellinPrincipalSolution`:
  uniqueness of principal solutions on `[0, ∞)^p` (Lemma 1).
* `mellinCutLocus`, `mellinW`, `realMellinW`, `mellinRootW`, `complexMellinPsi`,
  `realMellinPsi`: cut locus, `W`, principal `n`-th root, and Mellin coordinate
  map `Ψ` (Equation (2)).
* `mellinReducedPoly_complexMellinPsi_eq_zero`: substitution identity showing
  `W^{-1/n}` solves Equation (1) under `Ψ` (Lemma 2).
* `mellinSimplexH`, `mellinSimplexK`, `bijOn_realMellinPsi_Ici`, `realMellinPsiInv`:
  simplex-slice decomposition and bijectivity of `Ψ` on `[0, ∞)^p` (Proposition 1).
* `mellinRankOneMatrix`, `det_mellinRankOneMatrix`:
  rank-one perturbation determinant identity (Proposition 2).

## Source correspondence

* Equation (1) (``), lines 184–189
* Lemma 1 (``), lines 192–202
* Equation (2) (``), lines 205–214
* Lemma 2 (``), lines 217–220
* Proposition 1 (``), lines 470–494
* Proposition 2 (``), lines 500–558
-/

@[expose] public section

namespace Papers.arxiv_2110_00281

open scoped BigOperators Real

section Equation1

/-- Mellin's reduced polynomial `Z^n + ∑ i, x i * Z^(nSeq i) - 1` over `ℂ`. -/
def mellinReducedPoly {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℂ) (Z : ℂ) : ℂ :=
  Z ^ n + (∑ i : Fin p, x i * Z ^ nSeq i) - 1

/-- Mellin's reduced polynomial `Z^n + ∑ i, x i * Z^(nSeq i) - 1` over `ℝ`. -/
def realMellinReducedPoly {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℝ) (Z : ℝ) : ℝ :=
  Z ^ n + (∑ i : Fin p, x i * Z ^ nSeq i) - 1

theorem mellinReducedPoly_def {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℂ) (Z : ℂ) :
    mellinReducedPoly n nSeq x Z = Z ^ n + (∑ i : Fin p, x i * Z ^ nSeq i) - 1 := rfl

theorem realMellinReducedPoly_def {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℝ) (Z : ℝ) :
    realMellinReducedPoly n nSeq x Z = Z ^ n + (∑ i : Fin p, x i * Z ^ nSeq i) - 1 := rfl

@[simp, grind =]
theorem mellinReducedPoly_apply {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℂ) (Z : ℂ) :
    mellinReducedPoly n nSeq x Z = Z ^ n + (∑ i : Fin p, x i * Z ^ nSeq i) - 1 := rfl

@[simp, grind =]
theorem realMellinReducedPoly_apply {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℝ) (Z : ℝ) :
    realMellinReducedPoly n nSeq x Z = Z ^ n + (∑ i : Fin p, x i * Z ^ nSeq i) - 1 := rfl

/-- Compatibility of `mellinReducedPoly` with real coefficients and argument. -/
@[simp]
theorem mellinReducedPoly_ofReal {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℝ) (Z : ℝ) :
    mellinReducedPoly n nSeq (fun i ↦ (x i : ℂ)) (Z : ℂ) =
      ((realMellinReducedPoly n nSeq x Z : ℝ) : ℂ) := by
  simp [mellinReducedPoly, realMellinReducedPoly]

/-- At `x = 0`, `mellinReducedPoly n nSeq 0 Z = Z ^ n - 1`. -/
@[grind =]
theorem mellinReducedPoly_zero_left {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (Z : ℂ) :
    mellinReducedPoly n nSeq 0 Z = Z ^ n - 1 := by simp [mellinReducedPoly]

/-- At `x = 0`, `realMellinReducedPoly n nSeq 0 Z = Z ^ n - 1`. -/
@[grind =]
theorem realMellinReducedPoly_zero_left {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (Z : ℝ) :
    realMellinReducedPoly n nSeq 0 Z = Z ^ n - 1 := by simp [realMellinReducedPoly]

/-- At `Z = 0` (`n ≠ 0`, `n_i > 0`), `mellinReducedPoly n nSeq x 0 = -1`. -/
@[grind =]
theorem mellinReducedPoly_zero_right {p : ℕ} {n : ℕ} {nSeq : Fin p → ℕ}
    (hn : n ≠ 0) (hPos : ∀ i, 0 < nSeq i) (x : Fin p → ℂ) :
    mellinReducedPoly n nSeq x 0 = -1 := by
  simp [mellinReducedPoly, hn, fun i ↦ (hPos i).ne']

/-- At `Z = 0` (`n ≠ 0`, `n_i > 0`), `realMellinReducedPoly n nSeq x 0 = -1`. -/
@[grind =]
theorem realMellinReducedPoly_zero_right {p : ℕ} {n : ℕ} {nSeq : Fin p → ℕ}
    (hn : n ≠ 0) (hPos : ∀ i, 0 < nSeq i) (x : Fin p → ℝ) :
    realMellinReducedPoly n nSeq x 0 = -1 := by
  simp [realMellinReducedPoly, hn, fun i ↦ (hPos i).ne']

/-- For `1 ≤ n` and `x ∈ [0, ∞)^p`, `Z ↦ realMellinReducedPoly n nSeq x Z` is strictly
increasing on `[0, ∞)`. -/
theorem strictMonoOn_realMellinReducedPoly {p : ℕ} {n : ℕ} (hn : 1 ≤ n) (nSeq : Fin p → ℕ)
    {x : Fin p → ℝ} (hx : x ∈ Set.Ici (0 : Fin p → ℝ)) :
    StrictMonoOn (realMellinReducedPoly n nSeq x) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb hx
  simp only [realMellinReducedPoly_apply]
  have hpow : a ^ n < b ^ n := pow_lt_pow_left₀ hab ha (by omega)
  have hsum : ∑ i : Fin p, x i * a ^ nSeq i ≤ ∑ i : Fin p, x i * b ^ nSeq i :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le (nSeq i)) (hx i)
  linarith

/-- A real principal solution of `realMellinReducedPoly n nSeq x Z = 0` is a real-analytic function
`Z : (Fin p → ℝ) → ℝ` on `[0, ∞)^p` satisfying the reduced polynomial identity and `Z 0 = 1`. -/
def IsMellinPrincipalSolution {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (Z : (Fin p → ℝ) → ℝ) : Prop :=
  AnalyticOn ℝ Z (Set.Ici 0) ∧
    (∀ x ∈ Set.Ici (0 : Fin p → ℝ), realMellinReducedPoly n nSeq x (Z x) = 0) ∧ Z 0 = 1

/-- A complex-valued principal solution of `mellinReducedPoly n nSeq x Z = 0` on `[0, ∞)^p` is a
real-analytic function `Z : (Fin p → ℝ) → ℂ` on `[0, ∞)^p` satisfying the reduced polynomial
identity and `Z 0 = 1`. -/
def IsComplexMellinPrincipalSolution {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (Z : (Fin p → ℝ) → ℂ) : Prop :=
  AnalyticOn ℝ Z (Set.Ici 0) ∧
    (∀ x ∈ Set.Ici (0 : Fin p → ℝ),
      mellinReducedPoly n nSeq (fun i ↦ (x i : ℂ)) (Z x) = 0) ∧ Z 0 = 1

theorem isMellinPrincipalSolution_def {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (Z : (Fin p → ℝ) → ℝ) :
    IsMellinPrincipalSolution n nSeq Z ↔
      AnalyticOn ℝ Z (Set.Ici 0) ∧
        (∀ x ∈ Set.Ici (0 : Fin p → ℝ), realMellinReducedPoly n nSeq x (Z x) = 0) ∧
        Z 0 = 1 := Iff.rfl

theorem isComplexMellinPrincipalSolution_def {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (Z : (Fin p → ℝ) → ℂ) :
    IsComplexMellinPrincipalSolution n nSeq Z ↔
      AnalyticOn ℝ Z (Set.Ici 0) ∧
        (∀ x ∈ Set.Ici (0 : Fin p → ℝ),
          mellinReducedPoly n nSeq (fun i ↦ (x i : ℂ)) (Z x) = 0) ∧ Z 0 = 1 := Iff.rfl

@[simp, grind =]
theorem isMellinPrincipalSolution_iff {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (Z : (Fin p → ℝ) → ℝ) :
    IsMellinPrincipalSolution n nSeq Z ↔
      AnalyticOn ℝ Z (Set.Ici 0) ∧
        (∀ x ∈ Set.Ici (0 : Fin p → ℝ), realMellinReducedPoly n nSeq x (Z x) = 0) ∧
        Z 0 = 1 := Iff.rfl

@[simp, grind =]
theorem isComplexMellinPrincipalSolution_iff {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (Z : (Fin p → ℝ) → ℂ) :
    IsComplexMellinPrincipalSolution n nSeq Z ↔
      AnalyticOn ℝ Z (Set.Ici 0) ∧
        (∀ x ∈ Set.Ici (0 : Fin p → ℝ),
          mellinReducedPoly n nSeq (fun i ↦ (x i : ℂ)) (Z x) = 0) ∧ Z 0 = 1 := Iff.rfl

end Equation1

section CutLocusAndPsi

/-- The cut locus `Ξ ⊂ ℂ^p` consisting of `ξ` with `∑ ξ_i ∈ (-∞, -1]`. -/
def mellinCutLocus (p : ℕ) : Set (Fin p → ℂ) :=
  {ξ | (∑ i : Fin p, ξ i).im = 0 ∧ (∑ i : Fin p, ξ i).re ≤ -1}

/-- The complex linear form `W(ξ) = 1 + ∑ i, ξ i`. -/
def mellinW {p : ℕ} (ξ : Fin p → ℂ) : ℂ := 1 + ∑ i : Fin p, ξ i

/-- The real linear form `W(ξ) = 1 + ∑ i, ξ i`. -/
def realMellinW {p : ℕ} (ξ : Fin p → ℝ) : ℝ := 1 + ∑ i : Fin p, ξ i

theorem mellinCutLocus_def (p : ℕ) :
    mellinCutLocus p = {ξ | (∑ i : Fin p, ξ i).im = 0 ∧ (∑ i : Fin p, ξ i).re ≤ -1} := rfl

theorem mellinW_def {p : ℕ} (ξ : Fin p → ℂ) : mellinW ξ = 1 + ∑ i : Fin p, ξ i := rfl

theorem realMellinW_def {p : ℕ} (ξ : Fin p → ℝ) : realMellinW ξ = 1 + ∑ i : Fin p, ξ i := rfl

@[simp, grind =]
theorem mellinW_apply {p : ℕ} (ξ : Fin p → ℂ) : mellinW ξ = 1 + ∑ i : Fin p, ξ i := rfl

@[simp, grind =]
theorem realMellinW_apply {p : ℕ} (ξ : Fin p → ℝ) : realMellinW ξ = 1 + ∑ i : Fin p, ξ i := rfl

/-- Evaluation `mellinW 0 = 1`. -/
@[grind =]
theorem mellinW_zero (p : ℕ) : mellinW (0 : Fin p → ℂ) = 1 := by simp [mellinW]

/-- Evaluation `realMellinW 0 = 1`. -/
@[grind =]
theorem realMellinW_zero (p : ℕ) : realMellinW (0 : Fin p → ℝ) = 1 := by simp [realMellinW]

/-- Compatibility of `mellinW` with real vectors. -/
@[simp]
theorem mellinW_ofReal {p : ℕ} (ξ : Fin p → ℝ) :
    mellinW (fun i ↦ (ξ i : ℂ)) = (realMellinW ξ : ℂ) := by simp [mellinW, realMellinW]

/-- Positivity of `realMellinW` on `[0, ∞)^p`. -/
theorem realMellinW_pos_of_mem_Ici {p : ℕ} {ξ : Fin p → ℝ} (hξ : ξ ∈ Set.Ici (0 : Fin p → ℝ)) :
    0 < realMellinW ξ := by
  have hsum : 0 ≤ ∑ i : Fin p, ξ i := Finset.sum_nonneg fun i _ ↦ hξ i
  linarith [realMellinW_apply ξ]

/-- Lower bound `1 ≤ realMellinW ξ` on `[0, ∞)^p`. -/
theorem one_le_realMellinW_of_mem_Ici {p : ℕ} {ξ : Fin p → ℝ} (hξ : ξ ∈ Set.Ici (0 : Fin p → ℝ)) :
    1 ≤ realMellinW ξ := by
  have hsum : 0 ≤ ∑ i : Fin p, ξ i := Finset.sum_nonneg fun i _ ↦ hξ i
  linarith [realMellinW_apply ξ]

/-- Membership in `(mellinCutLocus p)ᶜ` is equivalent to `mellinW ξ ∈ Complex.slitPlane`. -/
@[grind =]
theorem mem_compl_mellinCutLocus_iff {p : ℕ} (ξ : Fin p → ℂ) :
    ξ ∈ (mellinCutLocus p)ᶜ ↔ mellinW ξ ∈ Complex.slitPlane := by
  rw [Set.mem_compl_iff, mellinCutLocus_def, Set.mem_ofPred, Complex.mem_slitPlane_iff,
    mellinW_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  constructor
  · intro h
    by_cases him : (∑ i : Fin p, ξ i).im = 0
    · left; exact lt_of_not_ge fun hre ↦ h ⟨him, by linarith⟩
    · exact Or.inr him
  · rintro (hre | him) ⟨him0, hre0⟩
    · linarith
    · exact him him0

/-- Nonvanishing of `mellinW` outside the cut locus. -/
theorem mellinW_ne_zero {p : ℕ} {ξ : Fin p → ℂ} (hξ : ξ ∈ (mellinCutLocus p)ᶜ) :
    mellinW ξ ≠ 0 :=
  Complex.slitPlane_ne_zero ((mem_compl_mellinCutLocus_iff ξ).mp hξ)

/-- The complement `(mellinCutLocus p)ᶜ` is open in `ℂ^p`. -/
theorem isOpen_compl_mellinCutLocus (p : ℕ) : IsOpen (mellinCutLocus p)ᶜ := by
  have hpre : (mellinCutLocus p)ᶜ = mellinW ⁻¹' Complex.slitPlane := by
    ext ξ; exact mem_compl_mellinCutLocus_iff ξ
  rw [hpre]
  exact Complex.isOpen_slitPlane.preimage (by unfold mellinW; fun_prop)

/-- Real vectors with `0 < realMellinW ξ` lie outside `mellinCutLocus p`. -/
theorem ofReal_mem_compl_mellinCutLocus {p : ℕ} {ξ : Fin p → ℝ} (hξ : 0 < realMellinW ξ) :
    (fun i ↦ (ξ i : ℂ)) ∈ (mellinCutLocus p)ᶜ := by
  rw [mem_compl_mellinCutLocus_iff, mellinW_ofReal]; exact Complex.ofReal_mem_slitPlane.mpr hξ

/-- Every `ξ ∈ [0, ∞)^p` embeds into `(mellinCutLocus p)ᶜ`. -/
theorem mem_Ici_ofReal_compl_mellinCutLocus {p : ℕ} {ξ : Fin p → ℝ}
    (hξ : ξ ∈ Set.Ici (0 : Fin p → ℝ)) : (fun i ↦ (ξ i : ℂ)) ∈ (mellinCutLocus p)ᶜ :=
  ofReal_mem_compl_mellinCutLocus (realMellinW_pos_of_mem_Ici hξ)

/-- Principal `n`-th root branch `W(ξ)^{1/n}` on `ℂ^p \ Ξ`. -/
noncomputable def mellinRootW {p : ℕ} (n : ℕ) (ξ : Fin p → ℂ) : ℂ :=
  (mellinW ξ) ^ (1 / (n : ℂ))

theorem mellinRootW_def {p : ℕ} (n : ℕ) (ξ : Fin p → ℂ) :
    mellinRootW n ξ = (mellinW ξ) ^ (1 / (n : ℂ)) := rfl

@[simp, grind =]
theorem mellinRootW_apply {p : ℕ} (n : ℕ) (ξ : Fin p → ℂ) :
    mellinRootW n ξ = (mellinW ξ) ^ (1 / (n : ℂ)) := rfl

/-- Normalization `W(0)^{1/n} = 1`. -/
@[grind =]
theorem mellinRootW_zero (p n : ℕ) : mellinRootW n (0 : Fin p → ℂ) = 1 := by
  simp [mellinRootW]

/-- `n`-th power identity `(W(ξ)^{1/n})^n = W(ξ)` for `n ≠ 0`. -/
theorem mellinRootW_pow {p : ℕ} {n : ℕ} (hn : n ≠ 0) (ξ : Fin p → ℂ) :
    (mellinRootW n ξ) ^ n = mellinW ξ := by
  rw [mellinRootW_apply, one_div]; exact Complex.cpow_nat_inv_pow _ hn

/-- `mellinW` is complex differentiable on `ℂ^p`. -/
theorem differentiableOn_mellinW (p : ℕ) : Differentiable ℂ (mellinW : (Fin p → ℂ) → ℂ) := by
  unfold mellinW; fun_prop

/-- `mellinW` is complex analytic at every point of `ℂ^p`. -/
theorem analyticAt_mellinW {p : ℕ} (ξ : Fin p → ℂ) :
    AnalyticAt ℂ (mellinW : (Fin p → ℂ) → ℂ) ξ :=
  analyticAt_const.add <| Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) i).analyticAt ξ

/-- `mellinRootW n` is holomorphic outside `mellinCutLocus p`. -/
theorem differentiableOn_mellinRootW (p n : ℕ) :
    DifferentiableOn ℂ (mellinRootW n : (Fin p → ℂ) → ℂ) (mellinCutLocus p)ᶜ := fun ξ hξ ↦
  (differentiableOn_mellinW p ξ).differentiableWithinAt.cpow_const
    ((mem_compl_mellinCutLocus_iff ξ).mp hξ)

/-- The complex Mellin coordinate map `Ψ(ξ)_i = ξ_i * W(ξ)^{n_i / n - 1}`. -/
noncomputable def complexMellinPsi {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (ξ : Fin p → ℂ) : Fin p → ℂ :=
  fun i ↦ ξ i * (mellinW ξ) ^ ((nSeq i : ℂ) / (n : ℂ) - 1)

/-- The real Mellin coordinate map `Ψ(ξ)_i = ξ_i * W(ξ)^{n_i / n - 1}`. -/
noncomputable def realMellinPsi {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (ξ : Fin p → ℝ) : Fin p → ℝ :=
  fun i ↦ ξ i * (realMellinW ξ) ^ ((nSeq i : ℝ) / (n : ℝ) - 1)

theorem complexMellinPsi_def {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (ξ : Fin p → ℂ) :
    complexMellinPsi n nSeq ξ = fun i ↦ ξ i * (mellinW ξ) ^ ((nSeq i : ℂ) / (n : ℂ) - 1) := rfl

theorem realMellinPsi_def {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (ξ : Fin p → ℝ) :
    realMellinPsi n nSeq ξ = fun i ↦ ξ i * (realMellinW ξ) ^ ((nSeq i : ℝ) / (n : ℝ) - 1) := rfl

@[simp, grind =]
theorem complexMellinPsi_apply {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (ξ : Fin p → ℂ) (i : Fin p) :
    complexMellinPsi n nSeq ξ i = ξ i * (mellinW ξ) ^ ((nSeq i : ℂ) / (n : ℂ) - 1) := rfl

@[simp, grind =]
theorem realMellinPsi_apply {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (ξ : Fin p → ℝ) (i : Fin p) :
    realMellinPsi n nSeq ξ i = ξ i * (realMellinW ξ) ^ ((nSeq i : ℝ) / (n : ℝ) - 1) := rfl

/-- `complexMellinPsi` vanishes at the origin. -/
@[simp]
theorem complexMellinPsi_zero (p n : ℕ) (nSeq : Fin p → ℕ) :
    complexMellinPsi n nSeq 0 = 0 := by ext i; simp [complexMellinPsi]

/-- `realMellinPsi` vanishes at the origin. -/
@[simp]
theorem realMellinPsi_zero (p n : ℕ) (nSeq : Fin p → ℕ) :
    realMellinPsi n nSeq 0 = 0 := by ext i; simp [realMellinPsi]

/-- Compatibility of `complexMellinPsi` and `realMellinPsi` on `{ξ | 0 < realMellinW ξ}`. -/
theorem complexMellinPsi_ofReal {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) {ξ : Fin p → ℝ}
    (hξ : 0 < realMellinW ξ) :
    complexMellinPsi n nSeq (fun i ↦ (ξ i : ℂ)) = fun i ↦ (realMellinPsi n nSeq ξ i : ℂ) := by
  ext i
  simp only [complexMellinPsi_apply, realMellinPsi_apply, mellinW_ofReal, Complex.ofReal_mul]
  congr 1
  rw [Complex.ofReal_cpow hξ.le]
  push_cast; rfl

/-- `complexMellinPsi` is complex differentiable outside `mellinCutLocus p`. -/
theorem differentiableOn_complexMellinPsi {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) :
    DifferentiableOn ℂ (complexMellinPsi n nSeq) (mellinCutLocus p)ᶜ := by
  intro ξ hξ
  refine differentiableWithinAt_pi.mpr fun i ↦ ?_
  have hcoord : DifferentiableWithinAt ℂ (fun ζ : Fin p → ℂ ↦ ζ i) (mellinCutLocus p)ᶜ ξ :=
    (ContinuousLinearMap.proj
      (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) i).differentiableAt.differentiableWithinAt
  have hpow : DifferentiableWithinAt ℂ
      (fun ζ : Fin p → ℂ ↦ (mellinW ζ) ^ ((nSeq i : ℂ) / (n : ℂ) - 1))
      (mellinCutLocus p)ᶜ ξ :=
    (differentiableOn_mellinW p ξ).differentiableWithinAt.cpow_const
      ((mem_compl_mellinCutLocus_iff ξ).mp hξ)
  exact hcoord.mul hpow

/-- `complexMellinPsi` is complex analytic at every point outside `mellinCutLocus p`. -/
theorem analyticAt_complexMellinPsi {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) {ξ : Fin p → ℂ}
    (hξ : ξ ∈ (mellinCutLocus p)ᶜ) : AnalyticAt ℂ (complexMellinPsi n nSeq) ξ :=
  analyticAt_pi_iff.mpr fun i ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p ↦ ℂ) i).analyticAt ξ).mul
      ((analyticAt_mellinW ξ).cpow analyticAt_const ((mem_compl_mellinCutLocus_iff ξ).mp hξ))

end CutLocusAndPsi

section Lemma2

/-- Whenever `n ≠ 0` and `mellinW ξ ≠ 0`, `Z := (mellinW ξ) ^ (-1 / n)` is a root of
`mellinReducedPoly n nSeq (complexMellinPsi n nSeq ξ)`. -/
theorem mellinReducedPoly_complexMellinPsi_eq_zero_of_ne_zero {p : ℕ} {n : ℕ} (hn : n ≠ 0)
    (nSeq : Fin p → ℕ) {ξ : Fin p → ℂ} (hξ : mellinW ξ ≠ 0) :
    mellinReducedPoly n nSeq (complexMellinPsi n nSeq ξ) ((mellinW ξ) ^ (-1 / (n : ℂ))) = 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpowN : ((mellinW ξ) ^ (-1 / (n : ℂ))) ^ n = (mellinW ξ)⁻¹ := by
    rw [← Complex.cpow_nat_mul]
    have hmul : (n : ℂ) * (-1 / (n : ℂ)) = -1 := by field_simp [hnC]
    rw [hmul, Complex.cpow_neg_one]
  have hterm : ∀ i : Fin p,
      complexMellinPsi n nSeq ξ i * ((mellinW ξ) ^ (-1 / (n : ℂ))) ^ nSeq i =
        ξ i * (mellinW ξ)⁻¹ := by
    intro i
    rw [complexMellinPsi_apply, mul_assoc, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hξ]
    have hexp : ((nSeq i : ℂ) / (n : ℂ) - 1) + (nSeq i : ℂ) * (-1 / (n : ℂ)) = -1 := by
      field_simp [hnC]; ring
    rw [hexp, Complex.cpow_neg_one]
  rw [mellinReducedPoly_apply, hpowN]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : (mellinW ξ)⁻¹ + (∑ i : Fin p, ξ i) * (mellinW ξ)⁻¹ = 1 := by
    calc (mellinW ξ)⁻¹ + (∑ i : Fin p, ξ i) * (mellinW ξ)⁻¹
        = (1 + ∑ i : Fin p, ξ i) * (mellinW ξ)⁻¹ := by ring
      _ = mellinW ξ * (mellinW ξ)⁻¹ := rfl
      _ = 1 := mul_inv_cancel₀ hξ
  rw [hsum, sub_self]

/-- Outside the cut locus `mellinCutLocus p` (`1 ≤ p`, `∀ i, nSeq i < n`),
`Z := (mellinW ξ) ^ (-1 / n)` satisfies
`mellinReducedPoly n nSeq (complexMellinPsi n nSeq ξ) Z = 0`. -/
theorem mellinReducedPoly_complexMellinPsi_eq_zero {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hLt : ∀ i, nSeq i < n) {ξ : Fin p → ℂ} (hξ : ξ ∈ (mellinCutLocus p)ᶜ) :
    mellinReducedPoly n nSeq (complexMellinPsi n nSeq ξ) ((mellinW ξ) ^ (-1 / (n : ℂ))) = 0 :=
  mellinReducedPoly_complexMellinPsi_eq_zero_of_ne_zero
    (Nat.ne_zero_of_lt (hLt ⟨0, hp⟩)) nSeq (mellinW_ne_zero hξ)

end Lemma2

section Proposition1

/-- Simplex slice `H_s := conv{ s e_i : i ∈ Fin p }`. -/
def mellinSimplexH (p : ℕ) (s : ℝ) : Set (Fin p → ℝ) :=
  convexHull ℝ (Set.range fun i : Fin p ↦ s • Pi.single i (1 : ℝ))

/-- Image simplex slice `K_s := conv{ s (1 + s)^{n_i / n - 1} e_i : i ∈ Fin p }`. -/
noncomputable def mellinSimplexK {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (s : ℝ) : Set (Fin p → ℝ) :=
  convexHull ℝ
    (Set.range fun i : Fin p ↦ (s * (1 + s) ^ ((nSeq i : ℝ) / (n : ℝ) - 1)) • Pi.single i (1 : ℝ))

theorem mellinSimplexH_def (p : ℕ) (s : ℝ) :
    mellinSimplexH p s = convexHull ℝ (Set.range fun i : Fin p ↦ s • Pi.single i (1 : ℝ)) := rfl

theorem mellinSimplexK_def {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (s : ℝ) :
    mellinSimplexK n nSeq s = convexHull ℝ
      (Set.range fun i : Fin p ↦ (s * (1 + s) ^ ((nSeq i : ℝ) / (n : ℝ) - 1)) •
        Pi.single i (1 : ℝ)) := rfl

private lemma affineCombination_single_apply {p : ℕ} (c : Fin p → ℝ) (t : Finset (Fin p))
    (w : Fin p → ℝ) (hw1 : t.sum w = 1) (j : Fin p) :
    (t.affineCombination ℝ (fun i ↦ c i • Pi.single i (1 : ℝ)) w) j =
      if j ∈ t then w j * c j else 0 := by
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hj : j ∈ t
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hj'; exact absurd hj hj'
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro b hb
    have hne : j ≠ b := fun h ↦ hj (h ▸ hb)
    simp [hne]

private lemma mem_convexHull_scaledBasis_iff {p : ℕ} {c : Fin p → ℝ} (hc : ∀ i, 0 < c i)
    {x : Fin p → ℝ} :
    x ∈ convexHull ℝ (Set.range fun i : Fin p ↦ c i • Pi.single i (1 : ℝ)) ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i : Fin p, x i * (c i)⁻¹) = 1 := by
  rw [convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨t, w, hw0, hw1, rfl⟩
    have hcoeff := affineCombination_single_apply c t w hw1
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [hcoeff j]; split_ifs with hj
      · exact mul_nonneg (hw0 j hj) (hc j).le
      · exact le_rfl
    · calc
        ∑ j : Fin p, (t.affineCombination ℝ (fun i ↦ c i • Pi.single i (1 : ℝ)) w) j * (c j)⁻¹
            = ∑ j : Fin p, if j ∈ t then w j else 0 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcoeff j]; split_ifs
              · rw [mul_assoc, mul_inv_cancel₀ (hc j).ne', mul_one]
              · exact zero_mul _
        _ = t.sum w := by rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = 1 := hw1
  · rintro ⟨hnonneg, hsum⟩
    refine ⟨Finset.univ, fun i ↦ x i * (c i)⁻¹,
      fun i _ ↦ mul_nonneg (hnonneg i) (inv_nonneg.mpr (hc i).le), hsum, ?_⟩
    ext j
    rw [affineCombination_single_apply c Finset.univ (fun i ↦ x i * (c i)⁻¹) hsum j,
      ite_eq_left (Finset.mem_univ j), mul_assoc, inv_mul_cancel₀ (hc j).ne', mul_one]

private lemma mem_mellinSimplexH_iff {p : ℕ} {s : ℝ} (hs : 0 < s) {ξ : Fin p → ℝ} :
    ξ ∈ mellinSimplexH p s ↔ (∀ i, 0 ≤ ξ i) ∧ (∑ i : Fin p, ξ i) = s := by
  rw [mellinSimplexH_def, mem_convexHull_scaledBasis_iff (fun _ ↦ hs)]
  refine and_congr_right fun _ ↦ ?_
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_eq_one_iff_eq hs.ne']

private lemma mem_mellinSimplexK_iff {p n : ℕ} {nSeq : Fin p → ℕ} {s : ℝ} (hs : 0 < s)
    {x : Fin p → ℝ} :
    x ∈ mellinSimplexK n nSeq s ↔
      (∀ i, 0 ≤ x i) ∧
        (∑ i : Fin p, x i * (1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ))) = s := by
  have h1s : 0 < 1 + s := by linarith
  have hc : ∀ i : Fin p, 0 < s * (1 + s) ^ ((nSeq i : ℝ) / (n : ℝ) - 1) :=
    fun i ↦ mul_pos hs (Real.rpow_pos_of_pos h1s _)
  rw [mellinSimplexK_def, mem_convexHull_scaledBasis_iff hc]
  refine and_congr_right fun _ ↦ ?_
  have hterm : ∀ i : Fin p,
      x i * (s * (1 + s) ^ ((nSeq i : ℝ) / (n : ℝ) - 1))⁻¹ =
        s⁻¹ * (x i * (1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ))) := by
    intro i
    have hexp : -((nSeq i : ℝ) / (n : ℝ) - 1) = 1 - (nSeq i : ℝ) / (n : ℝ) := by ring
    rw [mul_inv, ← Real.rpow_neg h1s.le, hexp]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [inv_mul_eq_iff_eq_mul₀ hs.ne', mul_one]

/-- On each simplex slice `H_s` (`s > 0`), `realMellinPsi` restricts to a bijection onto `K_s`. -/
theorem bijOn_realMellinPsi_simplexH {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) {s : ℝ} (hs : 0 < s) :
    Set.BijOn (realMellinPsi n nSeq) (mellinSimplexH p s) (mellinSimplexK n nSeq s) := by
  have h1s : 0 < 1 + s := by linarith
  have himg : ∀ {ξ : Fin p → ℝ}, ξ ∈ mellinSimplexH p s →
      ∀ i, realMellinPsi n nSeq ξ i = ξ i * (1 + s) ^ ((nSeq i : ℝ) / (n : ℝ) - 1) := by
    intro ξ hξ i
    rw [realMellinPsi_apply, realMellinW_apply, ((mem_mellinSimplexH_iff hs).mp hξ).2]
  refine ⟨fun ξ hξ ↦ ?_, fun ξ₁ hξ₁ ξ₂ hξ₂ hEq ↦ ?_, fun x hx ↦ ?_⟩
  · have hξ' := (mem_mellinSimplexH_iff hs).mp hξ
    refine (mem_mellinSimplexK_iff hs).mpr ⟨fun i ↦ ?_, ?_⟩
    · rw [himg hξ i]; exact mul_nonneg (hξ'.1 i) (Real.rpow_nonneg h1s.le _)
    · have ht : ∀ i : Fin p,
          realMellinPsi n nSeq ξ i * (1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ)) = ξ i := fun i ↦ by
        rw [himg hξ i, mul_assoc, ← Real.rpow_add h1s]
        have he : (nSeq i : ℝ) / (n : ℝ) - 1 + (1 - (nSeq i : ℝ) / (n : ℝ)) = 0 := by ring
        rw [he, Real.rpow_zero, mul_one]
      simp_rw [ht, hξ'.2]
  · ext i
    have h1 := congr_fun hEq i
    rw [himg hξ₁ i, himg hξ₂ i] at h1
    exact mul_right_cancel₀ (Real.rpow_pos_of_pos h1s _).ne' h1
  · have hx' := (mem_mellinSimplexK_iff hs).mp hx
    let ξ : Fin p → ℝ := fun i ↦ x i * (1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ))
    have hξH : ξ ∈ mellinSimplexH p s :=
      (mem_mellinSimplexH_iff hs).mpr ⟨fun i ↦ mul_nonneg (hx'.1 i) (Real.rpow_nonneg h1s.le _),
        hx'.2⟩
    refine ⟨ξ, hξH, ?_⟩
    ext i
    rw [himg hξH i]
    dsimp [ξ]
    rw [mul_assoc, ← Real.rpow_add h1s]
    have he : 1 - (nSeq i : ℝ) / (n : ℝ) + ((nSeq i : ℝ) / (n : ℝ) - 1) = 0 := by ring
    rw [he, Real.rpow_zero, mul_one]

private lemma strictMonoOn_sliceScaling {a : ℝ} (ha0 : 0 < a) :
    StrictMonoOn (fun s : ℝ ↦ s * (1 + s) ^ (a - 1)) (Set.Ici 0) := by
  have hderiv : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivAt (fun t : ℝ ↦ t * (1 + t) ^ (a - 1))
        ((1 + s) ^ (a - 2) * (1 + a * s)) s := by
    intro s hs
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := hs
    have h1s : 0 < 1 + s := by linarith
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (a - 1))
        (1 * (a - 1) * (1 + s) ^ ((a - 1) - 1)) s :=
      HasDerivAt.rpow_const ((hasDerivAt_id s).const_add 1) (Or.inl h1s.ne')
    have hmul : HasDerivAt (fun t : ℝ ↦ t * (1 + t) ^ (a - 1))
        (1 * (1 + s) ^ (a - 1) + s * (1 * (a - 1) * (1 + s) ^ ((a - 1) - 1))) s :=
      (hasDerivAt_id s).mul hpow
    convert hmul using 1
    have hpow1 : (1 + s) ^ (a - 1) = (1 + s) ^ (a - 2) * (1 + s) := by
      have : a - 1 = (a - 2) + 1 := by ring
      rw [this, Real.rpow_add h1s, Real.rpow_one]
    have hpow2 : (1 + s) ^ ((a - 1) - 1) = (1 + s) ^ (a - 2) := by congr 1; ring
    rw [hpow2, hpow1]; ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · refine continuousOn_id.mul ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦ ?_)
    left; have hs0 : 0 ≤ s := hs; change 1 + s ≠ 0; linarith
  · intro s hs
    rw [(hderiv s hs).deriv]
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := hs
    have h1s : 0 < 1 + s := by linarith
    exact mul_pos (Real.rpow_pos_of_pos h1s _) (by nlinarith)

private lemma sliceCondition_strictMono_and_unbounded {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n)
    {x : Fin p → ℝ} (hx : x ∈ Set.Ici (0 : Fin p → ℝ)) (hx0 : x ≠ 0) :
    ∃! s : ℝ, 0 < s ∧ (∑ i : Fin p, x i * (1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ))) = s := by
  let g : ℝ → ℝ := fun s ↦ ∑ i : Fin p, x i * (1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ)) - s
  have hsum_pos : 0 < ∑ i : Fin p, x i := by
    obtain ⟨i0, hi0⟩ : ∃ i0, x i0 ≠ 0 := Function.ne_iff.mp hx0
    exact lt_of_lt_of_le (lt_of_le_of_ne (hx i0) hi0.symm)
      (Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_univ i0))
  have hg_zero : 0 < g 0 := by simpa [g] using hsum_pos
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.sub (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_) continuousOn_id
    refine continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦ ?_)
    left; have hs0 : 0 ≤ s := hs; change 1 + s ≠ 0; linarith
  have hterm_tendsto : ∀ i : Fin p,
      Filter.Tendsto (fun s : ℝ ↦ x i * ((1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ)) / s))
        Filter.atTop (nhds 0) := by
    intro i
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (hPos i) (hLt i))
    have hqi_pos : 0 < (nSeq i : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr (hPos i)) hn_pos
    have hpow_neg : Filter.Tendsto (fun s : ℝ ↦ (1 + s) ^ (-((nSeq i : ℝ) / (n : ℝ))))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hqi_pos).comp (tendsto_const_nhds.add_atTop Filter.tendsto_id)
    have hratio : Filter.Tendsto (fun s : ℝ ↦ (1 + s) / s) Filter.atTop (nhds 1) := by
      have heq : ∀ᶠ s : ℝ in Filter.atTop, (1 : ℝ) / s + 1 = (1 + s) / s := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs; field_simp [hs.ne']
      refine Filter.Tendsto.congr' heq ?_
      have h1div : Filter.Tendsto (fun s : ℝ ↦ (1 : ℝ) / s + 1) Filter.atTop (nhds (0 + 1)) :=
        (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
      simpa using h1div
    have hprod : Filter.Tendsto
        (fun s : ℝ ↦ ((1 + s) / s) * (1 + s) ^ (-((nSeq i : ℝ) / (n : ℝ))))
        Filter.atTop (nhds 0) := by simpa using hratio.mul hpow_neg
    have heq2 : ∀ᶠ s : ℝ in Filter.atTop,
        ((1 + s) / s) * (1 + s) ^ (-((nSeq i : ℝ) / (n : ℝ))) =
          (1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ)) / s := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
      have h1s : 0 < 1 + s := by linarith
      have hexp : 1 - (nSeq i : ℝ) / (n : ℝ) = 1 + -((nSeq i : ℝ) / (n : ℝ)) := by ring
      rw [hexp, Real.rpow_add h1s, Real.rpow_one]; ring
    simpa using (tendsto_const_nhds (x := x i)).mul (hprod.congr' heq2)
  have hg_div_tendsto : Filter.Tendsto (fun s : ℝ ↦ g s / s) Filter.atTop (nhds (-1)) := by
    have heq : ∀ᶠ s : ℝ in Filter.atTop,
        (∑ i : Fin p, x i * ((1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ)) / s)) - 1 = g s / s := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
      simp only [g, sub_div, div_self hs.ne', Finset.sum_div]
      exact Eq.symm (congrArg (· - 1) (Finset.sum_congr rfl fun i _ ↦ by ring))
    refine Filter.Tendsto.congr' heq ?_
    simpa using (tendsto_finsetSum Finset.univ fun i _ ↦ hterm_tendsto i).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  obtain ⟨S, hS_pos, hS_neg⟩ : ∃ S : ℝ, 0 < S ∧ g S < 0 := by
    have hev : ∀ᶠ s : ℝ in Filter.atTop, g s / s < 0 :=
      hg_div_tendsto.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    rcases (hev.and (Filter.eventually_gt_atTop (0 : ℝ))).exists with ⟨S, hgs, hS⟩
    exact ⟨S, hS, (div_neg_iff.mp hgs).elim (fun h ↦ absurd h.2 (not_lt.mpr hS.le)) (·.1)⟩
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc' hS_pos.le
    (hg_cont.mono Set.Icc_subset_Ici_self) ⟨hS_neg.le, hg_zero.le⟩
  have hs₀_pos : 0 < s₀ := by
    rcases eq_or_lt_of_le hs₀_mem.1 with rfl | hpos
    · linarith [hg_zero, hs₀_eq]
    · exact hpos
  have hs₀_eqn : (∑ i : Fin p, x i * (1 + s₀) ^ (1 - (nSeq i : ℝ) / (n : ℝ))) = s₀ := by
    have : g s₀ = 0 := hs₀_eq; simp only [g, sub_eq_zero] at this; exact this
  have huniq : ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ →
      (∑ i : Fin p, x i * (1 + s₁) ^ (1 - (nSeq i : ℝ) / (n : ℝ))) = s₁ →
      (∑ i : Fin p, x i * (1 + s₂) ^ (1 - (nSeq i : ℝ) / (n : ℝ))) = s₂ → s₁ = s₂ := by
    intro s₁ s₂ hs₁ hs₂ h1 h2
    by_contra hne
    wlog hlt : s₁ < s₂ generalizing s₁ s₂
    · exact this s₂ s₁ hs₂ hs₁ h2 h1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hsum_eq : ∀ {s : ℝ}, 0 < s →
        (∑ i : Fin p, x i * (1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ))) = s →
        ∑ i : Fin p, x i * (s * (1 + s) ^ ((nSeq i : ℝ) / (n : ℝ) - 1))⁻¹ = 1 := by
      intro s hs h
      calc
        ∑ i : Fin p, x i * (s * (1 + s) ^ ((nSeq i : ℝ) / (n : ℝ) - 1))⁻¹
            = (∑ i : Fin p, x i * (1 + s) ^ (1 - (nSeq i : ℝ) / (n : ℝ))) / s := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have h1s : 0 < 1 + s := by linarith
              have hexp : -((nSeq i : ℝ) / (n : ℝ) - 1) = 1 - (nSeq i : ℝ) / (n : ℝ) := by ring
              rw [mul_inv, ← Real.rpow_neg h1s.le, hexp]; ring
        _ = 1 := by rw [h, div_self hs.ne']
    have hsum1 := hsum_eq hs₁ h1
    have hsum2 := hsum_eq hs₂ h2
    have hlt_inv : ∀ i : Fin p,
        (s₂ * (1 + s₂) ^ ((nSeq i : ℝ) / (n : ℝ) - 1))⁻¹ <
          (s₁ * (1 + s₁) ^ ((nSeq i : ℝ) / (n : ℝ) - 1))⁻¹ := fun i ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans (hPos i) (hLt i))
      have hm := strictMonoOn_sliceScaling (div_pos (Nat.cast_pos.mpr (hPos i)) hn_pos)
        hs₁.le hs₂.le hlt
      exact inv_strictAnti₀ (mul_pos hs₁ (Real.rpow_pos_of_pos (by linarith) _)) hm
    obtain ⟨i0, hi0⟩ : ∃ i0, x i0 ≠ 0 := Function.ne_iff.mp hx0
    have hstrict := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin p)))
      (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt_inv i).le (hx i))
      ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hlt_inv i0)
        (lt_of_le_of_ne (hx i0) hi0.symm)⟩
    linarith
  exact ⟨s₀, ⟨hs₀_pos, hs₀_eqn⟩, fun s ⟨hs, heq⟩ ↦ huniq s s₀ hs hs₀_pos heq hs₀_eqn⟩

/-- Whenever `0 < nSeq i < n` for all `i : Fin p`, `realMellinPsi n nSeq` maps `[0, ∞)^p`
bijectively onto `[0, ∞)^p`. -/
theorem bijOn_realMellinPsi_Ici {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) :
    Set.BijOn (realMellinPsi n nSeq) (Set.Ici 0) (Set.Ici 0) := by
  have hmaps : Set.MapsTo (realMellinPsi n nSeq) (Set.Ici 0) (Set.Ici 0) := fun ξ hξ i ↦ by
    rw [realMellinPsi_apply]
    exact mul_nonneg (hξ i) (Real.rpow_nonneg (realMellinW_pos_of_mem_Ici hξ).le _)
  have hpsi_eq_zero : ∀ {ξ : Fin p → ℝ}, ξ ∈ Set.Ici (0 : Fin p → ℝ) →
      realMellinPsi n nSeq ξ = 0 → ξ = 0 := by
    intro ξ hξ hz
    ext i
    have hi := congr_fun hz i
    rw [realMellinPsi_apply] at hi
    exact (mul_eq_zero.mp hi).elim id fun h ↦
      absurd h (Real.rpow_pos_of_pos (realMellinW_pos_of_mem_Ici hξ) _).ne'
  refine ⟨hmaps, fun ξ₁ hξ₁ ξ₂ hξ₂ hEq ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases h1 : ξ₁ = 0
    · subst h1; rw [realMellinPsi_zero] at hEq; exact (hpsi_eq_zero hξ₂ hEq.symm).symm
    · have hx_ne : realMellinPsi n nSeq ξ₁ ≠ 0 := fun hz ↦ h1 (hpsi_eq_zero hξ₁ hz)
      have h2_ne : ξ₂ ≠ 0 := fun h2 ↦ by rw [h2, realMellinPsi_zero] at hEq; exact hx_ne hEq
      have hsum_pos : ∀ {ξ : Fin p → ℝ}, ξ ∈ Set.Ici (0 : Fin p → ℝ) → ξ ≠ 0 →
          0 < ∑ i : Fin p, ξ i := fun {ξ} hξ hne ↦ by
        obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hne
        exact lt_of_lt_of_le (lt_of_le_of_ne (hξ i0) hi0.symm)
          (Finset.single_le_sum (fun i _ ↦ hξ i) (Finset.mem_univ i0))
      have hs₁ := hsum_pos hξ₁ h1
      have hs₂ := hsum_pos hξ₂ h2_ne
      have hξ₁_H : ξ₁ ∈ mellinSimplexH p (∑ i : Fin p, ξ₁ i) :=
        (mem_mellinSimplexH_iff hs₁).mpr ⟨hξ₁, rfl⟩
      have hξ₂_H : ξ₂ ∈ mellinSimplexH p (∑ i : Fin p, ξ₂ i) :=
        (mem_mellinSimplexH_iff hs₂).mpr ⟨hξ₂, rfl⟩
      have hc₁ := (mem_mellinSimplexK_iff hs₁).mp
        ((bijOn_realMellinPsi_simplexH n nSeq hs₁).mapsTo hξ₁_H)
      have hc₂ := (mem_mellinSimplexK_iff hs₂).mp
        (hEq ▸ (bijOn_realMellinPsi_simplexH n nSeq hs₂).mapsTo hξ₂_H)
      obtain ⟨_, _, huniq⟩ := sliceCondition_strictMono_and_unbounded hPos hLt (hmaps hξ₁) hx_ne
      have hs_eq : (∑ i : Fin p, ξ₁ i) = (∑ i : Fin p, ξ₂ i) :=
        (huniq _ ⟨hs₁, hc₁.2⟩).trans (huniq _ ⟨hs₂, hc₂.2⟩).symm
      rw [← hs_eq] at hξ₂_H
      exact (bijOn_realMellinPsi_simplexH n nSeq hs₁).injOn hξ₁_H hξ₂_H hEq
  · by_cases hx0 : x = 0
    · subst hx0; exact ⟨0, Set.self_mem_Ici, realMellinPsi_zero p n nSeq⟩
    · obtain ⟨s, ⟨hs, hcond⟩, -⟩ := sliceCondition_strictMono_and_unbounded hPos hLt hx hx0
      obtain ⟨ξ, hξH, hξeq⟩ := (bijOn_realMellinPsi_simplexH n nSeq hs).surjOn
        ((mem_mellinSimplexK_iff hs).mpr ⟨hx, hcond⟩)
      exact ⟨ξ, ((mem_mellinSimplexH_iff hs).mp hξH).1, hξeq⟩

/-- Restriction of `realMellinPsi` to the strictly positive orthant `(0, ∞)^p` is bijective when
`0 < nSeq i < n` for all `i`. -/
theorem bijOn_realMellinPsi_posOrthant {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) :
    Set.BijOn (realMellinPsi n nSeq)
      (Set.pi Set.univ fun _ ↦ Set.Ioi 0) (Set.pi Set.univ fun _ ↦ Set.Ioi 0) := by
  have hbij := bijOn_realMellinPsi_Ici hPos hLt
  refine ⟨fun ξ hξ i _ ↦ ?_,
    fun ξ₁ hξ₁ ξ₂ hξ₂ hEq ↦ hbij.injOn
      (fun j ↦ (hξ₁ j trivial).le) (fun j ↦ (hξ₂ j trivial).le) hEq,
    fun x hx ↦ ?_⟩
  · rw [realMellinPsi_apply]
    exact mul_pos (hξ i trivial)
      (Real.rpow_pos_of_pos (realMellinW_pos_of_mem_Ici fun j ↦ (hξ j trivial).le) _)
  · obtain ⟨ξ, hξIci, hξeq⟩ := hbij.surjOn fun j ↦ (hx j trivial).le
    refine ⟨ξ, fun i _ ↦ ?_, hξeq⟩
    by_contra hle
    have hi := congr_fun hξeq i
    rw [realMellinPsi_apply, le_antisymm (not_lt.mp hle) (hξIci i), zero_mul] at hi
    exact (hx i trivial).ne' hi.symm

/-- The canonical inverse `Ψ⁻¹` on `[0, ∞)^p` (defaulting to `0` off the image). -/
noncomputable def realMellinPsiInv {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (x : Fin p → ℝ) : Fin p → ℝ := by
  classical
  exact if h : ∃ ξ ∈ Set.Ici (0 : Fin p → ℝ), realMellinPsi n nSeq ξ = x then h.choose else 0

/-- Defining specification of `realMellinPsiInv` on the image of `[0, ∞)^p`. -/
theorem realMellinPsiInv_spec {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) {x : Fin p → ℝ}
    (hx : ∃ ξ ∈ Set.Ici (0 : Fin p → ℝ), realMellinPsi n nSeq ξ = x) :
    realMellinPsiInv n nSeq x ∈ Set.Ici (0 : Fin p → ℝ) ∧
      realMellinPsi n nSeq (realMellinPsiInv n nSeq x) = x := by
  classical
  rw [realMellinPsiInv, dite_eq_left hx]; exact hx.choose_spec

/-- `realMellinPsiInv` maps `0` to `0`. -/
@[simp]
theorem realMellinPsiInv_zero (p n : ℕ) (nSeq : Fin p → ℕ) :
    realMellinPsiInv n nSeq 0 = 0 := by
  obtain ⟨hIci, hEq⟩ := realMellinPsiInv_spec n nSeq
    ⟨0, Set.self_mem_Ici, realMellinPsi_zero p n nSeq⟩
  ext i
  have hi := congr_fun hEq i
  rw [realMellinPsi_apply] at hi
  exact (mul_eq_zero.mp hi).elim id fun h ↦
    absurd h (Real.rpow_pos_of_pos (realMellinW_pos_of_mem_Ici hIci) _).ne'

/-- `realMellinPsiInv` takes values in `[0, ∞)^p` everywhere. -/
theorem realMellinPsiInv_mem_Ici {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) (x : Fin p → ℝ) :
    realMellinPsiInv n nSeq x ∈ Set.Ici (0 : Fin p → ℝ) := by
  classical
  by_cases h : ∃ ξ ∈ Set.Ici (0 : Fin p → ℝ), realMellinPsi n nSeq ξ = x
  · exact (realMellinPsiInv_spec n nSeq h).1
  · rw [realMellinPsiInv, dite_eq_right h]; exact Set.self_mem_Ici

/-- `realMellinPsiInv` maps `[0, ∞)^p` into `[0, ∞)^p`. -/
theorem mapsTo_realMellinPsiInv_Ici {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ) :
    Set.MapsTo (realMellinPsiInv n nSeq) (Set.Ici 0) (Set.Ici 0) :=
  fun x _ ↦ realMellinPsiInv_mem_Ici n nSeq x

/-- `realMellinPsiInv` is a left inverse to `realMellinPsi` on `[0, ∞)^p`. -/
theorem leftInvOn_realMellinPsiInv {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) :
    Set.LeftInvOn (realMellinPsiInv n nSeq) (realMellinPsi n nSeq) (Set.Ici 0) := fun ξ hξ ↦ by
  obtain ⟨hIci, hEq⟩ := realMellinPsiInv_spec n nSeq ⟨ξ, hξ, rfl⟩
  exact (bijOn_realMellinPsi_Ici hPos hLt).injOn hIci hξ hEq

/-- `realMellinPsiInv` is a right inverse to `realMellinPsi` on `[0, ∞)^p`. -/
theorem rightInvOn_realMellinPsiInv {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) :
    Set.RightInvOn (realMellinPsiInv n nSeq) (realMellinPsi n nSeq) (Set.Ici 0) := fun _ hx ↦ by
  obtain ⟨ξ, hξ, rfl⟩ := (bijOn_realMellinPsi_Ici hPos hLt).surjOn hx
  exact (realMellinPsiInv_spec n nSeq ⟨ξ, hξ, rfl⟩).2

/-- `realMellinPsiInv` maps the open positive orthant `(0, ∞)^p` into `(0, ∞)^p`. -/
theorem mapsTo_realMellinPsiInv_posOrthant {p n : ℕ} {nSeq : Fin p → ℕ}
    (hPos : ∀ i, 0 < nSeq i) (hLt : ∀ i, nSeq i < n) :
    Set.MapsTo (realMellinPsiInv n nSeq)
      (Set.pi Set.univ fun _ ↦ Set.Ioi 0) (Set.pi Set.univ fun _ ↦ Set.Ioi 0) := by
  intro x hx i _
  have hxIci : x ∈ Set.Ici (0 : Fin p → ℝ) := fun j ↦ (hx j trivial).le
  have hEq := rightInvOn_realMellinPsiInv hPos hLt hxIci
  have hIci := mapsTo_realMellinPsiInv_Ici n nSeq hxIci
  by_contra hle
  have hi := congr_fun hEq i
  rw [realMellinPsi_apply, le_antisymm (not_lt.mp hle) (hIci i), zero_mul] at hi
  exact (hx i trivial).ne' hi.symm

end Proposition1

section Proposition2

/-- Rank-one perturbation matrix `M(y)_ij = δ_ij + y_i`. -/
def mellinRankOneMatrix {p : ℕ} {R : Type*} [Add R] [One R] [Zero R]
    (y : Fin p → R) : Matrix (Fin p) (Fin p) R :=
  Matrix.of fun i j ↦ (if i = j then (1 : R) else 0) + y i

theorem mellinRankOneMatrix_def {p : ℕ} {R : Type*} [Add R] [One R] [Zero R] (y : Fin p → R) :
    mellinRankOneMatrix y = Matrix.of fun i j ↦ (if i = j then (1 : R) else 0) + y i := rfl

@[simp, grind =]
theorem mellinRankOneMatrix_apply {p : ℕ} {R : Type*} [Add R] [One R] [Zero R]
    (y : Fin p → R) (i j : Fin p) :
    mellinRankOneMatrix y i j = (if i = j then (1 : R) else 0) + y i := rfl

/-- Over any commutative ring `R`, `det (mellinRankOneMatrix y) = 1 + ∑ i, y i`. -/
theorem det_mellinRankOneMatrix {p : ℕ} {R : Type*} [CommRing R] (y : Fin p → R) :
    (mellinRankOneMatrix y).det = 1 + ∑ i : Fin p, y i := by
  have hmat : mellinRankOneMatrix y =
      1 + Matrix.replicateCol (Fin 1) y * Matrix.replicateRow (Fin 1) (fun _ ↦ (1 : R)) := by
    ext i j; simp [mellinRankOneMatrix, Matrix.one_apply, Matrix.mul_apply]
  rw [hmat]
  exact (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) y (fun _ ↦ (1 : R))).trans
    (by simp [dotProduct])

/-- Indeterminate polynomial specialization of `det_mellinRankOneMatrix` over
`MvPolynomial (Fin p) R`. -/
theorem det_mellinRankOneMatrix_mvPolynomial {p : ℕ} {R : Type*} [CommRing R] :
    (mellinRankOneMatrix (fun i : Fin p ↦ MvPolynomial.X i (R := R))).det =
      1 + ∑ i : Fin p, MvPolynomial.X i :=
  det_mellinRankOneMatrix (fun i : Fin p ↦ MvPolynomial.X i (R := R))

end Proposition2

section Lemma1

private lemma exists_pos_real_root_mellinReducedPoly {p : ℕ} {n : ℕ} (hn : 1 ≤ n)
    (nSeq : Fin p → ℕ) (hPos : ∀ i, 0 < nSeq i) {x : Fin p → ℝ}
    (hx : x ∈ Set.Ici (0 : Fin p → ℝ)) :
    ∃ z : ℝ, 0 < z ∧ realMellinReducedPoly n nSeq x z = 0 := by
  have h0 : realMellinReducedPoly n nSeq x 0 = -1 :=
    realMellinReducedPoly_zero_right (by omega) hPos x
  have h1 : 0 ≤ realMellinReducedPoly n nSeq x 1 := by
    simp only [realMellinReducedPoly_apply, one_pow, mul_one]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hx i]
  have hcont : Continuous (realMellinReducedPoly n nSeq x) := by
    unfold realMellinReducedPoly; fun_prop
  obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn ⟨by linarith, h1⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hpos
  · linarith [h0, hz_eq]
  · exact ⟨z, hpos, hz_eq⟩

private noncomputable def posRealRootMellin {p : ℕ} (n : ℕ) (nSeq : Fin p → ℕ)
    (x : Fin p → ℝ) : ℝ := by
  classical
  exact if h : ∃ z : ℝ, 0 < z ∧ realMellinReducedPoly n nSeq x z = 0 then h.choose else 1

private lemma posRealRootMellin_spec {p n : ℕ} (hn : 1 ≤ n) (nSeq : Fin p → ℕ)
    (hPos : ∀ i, 0 < nSeq i) {x : Fin p → ℝ} (hx : x ∈ Set.Ici (0 : Fin p → ℝ)) :
    0 < posRealRootMellin n nSeq x ∧
      realMellinReducedPoly n nSeq x (posRealRootMellin n nSeq x) = 0 := by
  classical
  have hex := exists_pos_real_root_mellinReducedPoly hn nSeq hPos hx
  rw [posRealRootMellin, dite_eq_left hex]; exact hex.choose_spec

private lemma posRealRootMellin_eq_of_root {p n : ℕ} (hn : 1 ≤ n) (nSeq : Fin p → ℕ)
    (hPos : ∀ i, 0 < nSeq i) {x : Fin p → ℝ} (hx : x ∈ Set.Ici (0 : Fin p → ℝ))
    {z : ℝ} (hz : 0 ≤ z) (hz_eq : realMellinReducedPoly n nSeq x z = 0) :
    z = posRealRootMellin n nSeq x := by
  obtain ⟨hr_pos, hr_eq⟩ := posRealRootMellin_spec hn nSeq hPos hx
  exact (strictMonoOn_realMellinReducedPoly hn nSeq hx).injOn hz hr_pos.le (by rw [hz_eq, hr_eq])

private lemma continuousOn_posRealRootMellin {p n : ℕ} (hn : 1 ≤ n) (nSeq : Fin p → ℕ)
    (hPos : ∀ i, 0 < nSeq i) :
    ContinuousOn (posRealRootMellin n nSeq) (Set.Ici (0 : Fin p → ℝ)) := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hr₀_spec := posRealRootMellin_spec hn nSeq hPos hx₀
  let r₀ := posRealRootMellin n nSeq x₀
  have hr₀_pos : 0 < r₀ := hr₀_spec.1
  have hr₀_eq : realMellinReducedPoly n nSeq x₀ r₀ = 0 := hr₀_spec.2
  let δz : ℝ := min (r₀ / 2) ε
  have hδz_pos : 0 < δz := lt_min (half_pos hr₀_pos) hε
  let z₁ : ℝ := r₀ - δz
  let z₂ : ℝ := r₀ + δz
  have hz₁_pos : 0 < z₁ := by have : δz ≤ r₀ / 2 := min_le_left _ _; linarith
  have hz₂_nonneg : 0 ≤ z₂ := by change 0 ≤ r₀ + δz; linarith
  have hp₁ : realMellinReducedPoly n nSeq x₀ z₁ < 0 := by
    rw [← hr₀_eq]
    exact strictMonoOn_realMellinReducedPoly hn nSeq hx₀ hz₁_pos.le hr₀_pos.le (by linarith)
  have hp₂ : 0 < realMellinReducedPoly n nSeq x₀ z₂ := by
    rw [← hr₀_eq]
    exact strictMonoOn_realMellinReducedPoly hn nSeq hx₀ hr₀_pos.le hz₂_nonneg (by linarith)
  have hcont : ∀ z : ℝ, Continuous (fun x : Fin p → ℝ ↦ realMellinReducedPoly n nSeq x z) := by
    intro z; unfold realMellinReducedPoly; fun_prop
  have hmem₁ := ((hcont z₁).continuousAt.tendsto).eventually (gt_mem_nhds hp₁)
  have hmem₂ := ((hcont z₂).continuousAt.tendsto).eventually (lt_mem_nhds hp₂)
  rcases Metric.mem_nhds_iff.mp (hmem₁.and hmem₂) with ⟨δ, hδ_pos, hδ_ball⟩
  refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := hδ_ball hdist
  have hrx_spec := posRealRootMellin_spec hn nSeq hPos hx
  let rx := posRealRootMellin n nSeq x
  have hrx_pos : 0 < rx := hrx_spec.1
  have hrx_eq : realMellinReducedPoly n nSeq x rx = 0 := hrx_spec.2
  have hmono := strictMonoOn_realMellinReducedPoly hn nSeq hx
  have hlt1 : z₁ < rx := by
    by_contra hle
    have := hmono.monotoneOn hrx_pos.le hz₁_pos.le (not_lt.mp hle); linarith
  have hlt2 : rx < z₂ := by
    by_contra hle
    have := hmono.monotoneOn hz₂_nonneg hrx_pos.le (not_lt.mp hle); linarith
  have hδε : δz ≤ ε := min_le_right _ _
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- For `1 ≤ p` and `0 < nSeq i < n`, any two real principal solutions of
`realMellinReducedPoly n nSeq x Z = 0` agree on `[0, ∞)^p`. -/
theorem eqOn_of_isMellinPrincipalSolution {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i)
    (hLt : ∀ i, nSeq i < n) {Z₁ Z₂ : (Fin p → ℝ) → ℝ}
    (hZ₁ : IsMellinPrincipalSolution n nSeq Z₁)
    (hZ₂ : IsMellinPrincipalSolution n nSeq Z₂) :
    Set.EqOn Z₁ Z₂ (Set.Ici 0) := by
  have hn : 1 ≤ n := lt_of_le_of_lt (hPos ⟨0, hp⟩).le (hLt ⟨0, hp⟩)
  have hpos_of_sol : ∀ {Z : (Fin p → ℝ) → ℝ}, IsMellinPrincipalSolution n nSeq Z →
      ∀ x ∈ Set.Ici (0 : Fin p → ℝ), 0 < Z x := by
    intro Z hZ x hx
    have hne : ∀ y ∈ Set.Ici (0 : Fin p → ℝ), Z y ≠ 0 := fun y hy hy0 ↦ by
      have hsol := hZ.2.1 y hy
      rw [hy0, realMellinReducedPoly_zero_right (by omega) hPos] at hsol; norm_num at hsol
    by_contra hle
    have hx_neg : Z x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne x hx)
    have h0in : (0 : ℝ) ∈ Set.Icc (Z x) (Z 0) := by rw [hZ.2.2]; exact ⟨hx_neg.le, zero_le_one⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := (convex_Ici 0).isPreconnected.intermediate_value
      hx Set.self_mem_Ici hZ.1.continuousOn h0in
    exact hne y hy_mem hy_eq
  intro x hx
  have h1 := posRealRootMellin_eq_of_root hn nSeq hPos hx (hpos_of_sol hZ₁ x hx).le (hZ₁.2.1 x hx)
  have h2 := posRealRootMellin_eq_of_root hn nSeq hPos hx (hpos_of_sol hZ₂ x hx).le (hZ₂.2.1 x hx)
  exact h1.trans h2.symm

/-- For `1 ≤ p` and `0 < nSeq i < n`, any two complex-valued principal solutions of
`mellinReducedPoly n nSeq x Z = 0` agree on `[0, ∞)^p`. -/
theorem eqOn_of_isComplexMellinPrincipalSolution {p n : ℕ} {nSeq : Fin p → ℕ}
    (hp : 1 ≤ p) (hPos : ∀ i, 0 < nSeq i)
    (hLt : ∀ i, nSeq i < n) {Z₁ Z₂ : (Fin p → ℝ) → ℂ}
    (hZ₁ : IsComplexMellinPrincipalSolution n nSeq Z₁)
    (hZ₂ : IsComplexMellinPrincipalSolution n nSeq Z₂) :
    Set.EqOn Z₁ Z₂ (Set.Ici 0) := by
  have hn : 1 ≤ n := lt_of_le_of_lt (hPos ⟨0, hp⟩).le (hLt ⟨0, hp⟩)
  let r : (Fin p → ℝ) → ℝ := posRealRootMellin n nSeq
  have hr_cont : ContinuousOn r (Set.Ici (0 : Fin p → ℝ)) :=
    continuousOn_posRealRootMellin hn nSeq hPos
  have hagree : ∀ {Z : (Fin p → ℝ) → ℂ}, IsComplexMellinPrincipalSolution n nSeq Z →
      ∀ x ∈ Set.Ici (0 : Fin p → ℝ), Z x = (r x : ℂ) := by
    intro Z hZ
    let S : Set (Fin p → ℝ) := {x ∈ Set.Ici (0 : Fin p → ℝ) | Z x = (r x : ℂ)}
    let U : Set (Fin p → ℝ) := {x ∈ Set.Ici (0 : Fin p → ℝ) | Z x ≠ (r x : ℂ)}
    have h0S : (0 : Fin p → ℝ) ∈ S := by
      refine ⟨Set.self_mem_Ici, ?_⟩
      have hr0 : (1 : ℝ) = r 0 := posRealRootMellin_eq_of_root hn nSeq hPos Set.self_mem_Ici
        zero_le_one (by simp)
      rw [hZ.2.2, ← hr0, Complex.ofReal_one]
    have hS_open : ∀ x₀ ∈ S, S ∈ nhdsWithin x₀ (Set.Ici 0) := by
      intro x₀ ⟨hx₀_mem, hx₀_eq⟩
      obtain ⟨hr₀_pos, _⟩ := posRealRootMellin_spec hn nSeq hPos hx₀_mem
      have hfactor : ∀ (x : Fin p → ℝ) (z : ℂ),
          mellinReducedPoly n nSeq (fun i ↦ (x i : ℂ)) z -
            mellinReducedPoly n nSeq (fun i ↦ (x i : ℂ)) (r x : ℂ) =
              (z - (r x : ℂ)) *
                ((∑ k ∈ Finset.range n, z ^ k * (r x : ℂ) ^ (n - 1 - k)) +
                  ∑ i : Fin p, (x i : ℂ) *
                    ∑ k ∈ Finset.range (nSeq i), z ^ k * (r x : ℂ) ^ (nSeq i - 1 - k)) := by
        intro x z
        have hdiff : (∑ i : Fin p, (x i : ℂ) * z ^ nSeq i) -
            (∑ i : Fin p, (x i : ℂ) * (r x : ℂ) ^ nSeq i) =
            ∑ i : Fin p, (x i : ℂ) * (z ^ nSeq i - (r x : ℂ) ^ nSeq i) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hsum_pull : (∑ i : Fin p, (x i : ℂ) * ((z - (r x : ℂ)) *
            ∑ k ∈ Finset.range (nSeq i), z ^ k * (r x : ℂ) ^ (nSeq i - 1 - k))) =
            (z - (r x : ℂ)) * ∑ i : Fin p, (x i : ℂ) *
              ∑ k ∈ Finset.range (nSeq i), z ^ k * (r x : ℂ) ^ (nSeq i - 1 - k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        calc
          mellinReducedPoly n nSeq (fun i ↦ (x i : ℂ)) z -
              mellinReducedPoly n nSeq (fun i ↦ (x i : ℂ)) (r x : ℂ)
              = (z ^ n - (r x : ℂ) ^ n) +
                  ((∑ i : Fin p, (x i : ℂ) * z ^ nSeq i) -
                    (∑ i : Fin p, (x i : ℂ) * (r x : ℂ) ^ nSeq i)) := by
                simp only [mellinReducedPoly_apply]; ring
          _ = (z ^ n - (r x : ℂ) ^ n) +
                ∑ i : Fin p, (x i : ℂ) * (z ^ nSeq i - (r x : ℂ) ^ nSeq i) := by rw [hdiff]
          _ = (z - (r x : ℂ)) * ∑ k ∈ Finset.range n, z ^ k * (r x : ℂ) ^ (n - 1 - k) +
                ∑ i : Fin p, (x i : ℂ) * ((z - (r x : ℂ)) *
                  ∑ k ∈ Finset.range (nSeq i), z ^ k * (r x : ℂ) ^ (nSeq i - 1 - k)) := by
                rw [← geom_sum₂_mul z (r x : ℂ) n, mul_comm (z - (r x : ℂ))]
                congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← geom_sum₂_mul z (r x : ℂ) (nSeq i), mul_comm (z - (r x : ℂ))]
          _ = _ := by rw [hsum_pull, ← mul_add]
      let Q : (Fin p → ℝ) → ℂ := fun x ↦
        (∑ k ∈ Finset.range n, (Z x) ^ k * (r x : ℂ) ^ (n - 1 - k)) +
          ∑ i : Fin p, (x i : ℂ) *
            ∑ k ∈ Finset.range (nSeq i), (Z x) ^ k * (r x : ℂ) ^ (nSeq i - 1 - k)
      have hQ_ne : Q x₀ ≠ 0 := by
        have hQ_at : Q x₀ = (((n : ℝ) * (r x₀) ^ (n - 1) +
            ∑ i : Fin p, x₀ i * ((nSeq i : ℝ) * (r x₀) ^ (nSeq i - 1)) : ℝ) : ℂ) := by
          simp only [Q, hx₀_eq]
          rw [show ∑ k ∈ Finset.range n, (r x₀ : ℂ) ^ k * (r x₀ : ℂ) ^ (n - 1 - k) =
              (n : ℂ) * (r x₀ : ℂ) ^ (n - 1) by simpa using geom_sum₂_self (r x₀ : ℂ) n]
          simp_rw [show ∀ i : Fin p,
              ∑ k ∈ Finset.range (nSeq i), (r x₀ : ℂ) ^ k * (r x₀ : ℂ) ^ (nSeq i - 1 - k) =
                (nSeq i : ℂ) * (r x₀ : ℂ) ^ (nSeq i - 1) from
            fun i ↦ by simpa using geom_sum₂_self (r x₀ : ℂ) (nSeq i)]
          push_cast; rfl
        rw [hQ_at, Complex.ofReal_ne_zero]
        have hlead : 0 < (n : ℝ) * (r x₀) ^ (n - 1) := by positivity
        have hrest : 0 ≤ ∑ i : Fin p, x₀ i * ((nSeq i : ℝ) * (r x₀) ^ (nSeq i - 1)) :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx₀_mem i) (by positivity)
        linarith
      have hQ_on : ContinuousOn Q (Set.Ici 0) := by
        have hr_c_on : ContinuousOn (fun x ↦ (r x : ℂ)) (Set.Ici 0) :=
          Complex.continuous_ofReal.comp_continuousOn hr_cont
        refine ContinuousOn.add (continuousOn_finsetSum (Finset.range n) fun k _ ↦
          (hZ.1.continuousOn.pow k).mul (hr_c_on.pow (n - 1 - k)))
          (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_)
        exact ((Complex.continuous_ofReal.comp (continuous_apply i)).continuousOn).mul
          (continuousOn_finsetSum (Finset.range (nSeq i)) fun k _ ↦
            (hZ.1.continuousOn.pow k).mul (hr_c_on.pow (nSeq i - 1 - k)))
      filter_upwards [(hQ_on x₀ hx₀_mem).tendsto.eventually (isOpen_ne.mem_nhds hQ_ne),
        self_mem_nhdsWithin] with x hQx hx_mem
      refine ⟨hx_mem, ?_⟩
      obtain ⟨_, hr_eq⟩ := posRealRootMellin_spec hn nSeq hPos hx_mem
      have hLHS : mellinReducedPoly n nSeq (fun i ↦ (x i : ℂ)) (Z x) -
          mellinReducedPoly n nSeq (fun i ↦ (x i : ℂ)) (r x : ℂ) = 0 := by
        rw [hZ.2.1 x hx_mem, mellinReducedPoly_ofReal, hr_eq, Complex.ofReal_zero, sub_self]
      have hprod : (Z x - (r x : ℂ)) * Q x = 0 := by rw [← hfactor x (Z x), hLHS]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hQx)
    have hU_nhds : ∀ x ∈ U, U ∈ nhdsWithin x (Set.Ici 0) := fun x hx ↦ by
      have hev := (((hZ.1.continuousOn x hx.1).sub
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (hr_cont x hx.1))).tendsto.eventually
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr hx.2))).mono fun _ hy ↦ sub_ne_zero.mp hy
      filter_upwards [hev, self_mem_nhdsWithin] with y hy hy_mem; exact ⟨hy_mem, hy⟩
    have hS_sub_open := fun x hx ↦ mem_nhdsWithin.mp (hS_open x hx)
    have hU_sub_open := fun x hx ↦ mem_nhdsWithin.mp (hU_nhds x hx)
    let V₁ := ⋃ x : S, (hS_sub_open x.1 x.2).choose
    let V₂ := ⋃ x : U, (hU_sub_open x.1 x.2).choose
    have hcover : Set.Ici (0 : Fin p → ℝ) ⊆ V₁ ∪ V₂ := fun x hx ↦ by
      by_cases hxeq : Z x = (r x : ℂ)
      · exact Or.inl <| Set.mem_iUnion.mpr
          ⟨⟨x, hx, hxeq⟩, (hS_sub_open x ⟨hx, hxeq⟩).choose_spec.2.1⟩
      · exact Or.inr <| Set.mem_iUnion.mpr
          ⟨⟨x, hx, hxeq⟩, (hU_sub_open x ⟨hx, hxeq⟩).choose_spec.2.1⟩
    have hdisj : Set.Ici (0 : Fin p → ℝ) ∩ (V₁ ∩ V₂) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx h1 h2
      rcases Set.mem_iUnion.mp h1 with ⟨y₁, hy₁V⟩
      rcases Set.mem_iUnion.mp h2 with ⟨y₂, hy₂V⟩
      exact ((hU_sub_open y₂.1 y₂.2).choose_spec.2.2 ⟨hy₂V, hx⟩).2
        ((hS_sub_open y₁.1 y₁.2).choose_spec.2.2 ⟨hy₁V, hx⟩).2
    have hpre := (isPreconnected_iff_subset_of_disjoint.mp (convex_Ici 0).isPreconnected) V₁ V₂
      (isOpen_iUnion fun x ↦ (hS_sub_open x.1 x.2).choose_spec.1)
      (isOpen_iUnion fun x ↦ (hU_sub_open x.1 x.2).choose_spec.1) hcover hdisj
    have hsubV₁ : Set.Ici (0 : Fin p → ℝ) ⊆ V₁ := hpre.resolve_right fun hsub ↦ by
      rcases Set.mem_iUnion.mp (hsub Set.self_mem_Ici) with ⟨y₂, hy₂V⟩
      exact ((hU_sub_open y₂.1 y₂.2).choose_spec.2.2 ⟨hy₂V, Set.self_mem_Ici⟩).2 h0S.2
    intro x hx
    rcases Set.mem_iUnion.mp (hsubV₁ hx) with ⟨y₁, hy₁V⟩
    exact ((hS_sub_open y₁.1 y₁.2).choose_spec.2.2 ⟨hy₁V, hx⟩).2
  intro x hx
  exact (hagree hZ₁ x hx).trans (hagree hZ₂ x hx).symm

end Lemma1

end Papers.arxiv_2110_00281
