module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Liang Wu, Cui-Xia Li, "Sufficient
   conditions for the unique solution of a class of new Sylvester-like absolute value equation",
   arXiv:2101.12575 (v1), https://arxiv.org/abs/2101.12575. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12575.Basic

import PaperLib.LinearAlgebra.Matrix.PMatrixScaling
import PaperLib.LinearAlgebra.Matrix.SmallGain
import PaperLib.Optimization.Complementarity.PositivelyBounded
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Auxiliary Lemmas for New Generalized Absolute Value Equations and Singular Values

This module formalizes Lemmas 2.1, 2.2, 2.3, and 2.4 of `arXiv:2101.12575v1` (Wu & Li, 2021):

* `existsUnique_isNGAVESolution_of_forall_isUnit`: **Lemma 2.2** (sufficiency), showing that
  nonsingularity of `A + (1 - 2 • diagonal D) * B` for all diagonal `D` with entries in `[0, 1]`
  guarantees a unique solution to the NGAVE `A *ᵥ x - |B *ᵥ x| = d` for every `d : ι → ℝ`.
* `forall_existsUnique_isNGAVESolution_iff_of_isUnit`: **Lemma 2.2** (repaired equivalence),
  showing that when `B` is nonsingular (`IsUnit B`), unique NGAVE solvability for all `d` is
  equivalent to nonsingularity of `A + (1 - 2 • diagonal D) * B` for all `[0, 1]`-diagonal `D`.
* `existsUnique_isNGAVESolution_of_perronRoot_lt_one`: **Lemma 2.1**, showing that if `A` is
  nonsingular and `perronRoot ((1 - 2 • diagonal D) * B * A⁻¹) < 1` for all `[0, 1]`-diagonal
  `D`, then the NGAVE has a unique solution for every `d`.
* `singularValues_add_ge_sub`: **Lemma 2.3** (Weyl singular-value perturbation lower bound),
  `σᵢ(A) - σ₀(B) ≤ σᵢ(A + B)`.
* `existsUnique_isNGAVESolution_of_singularValues_lt` and
  `existsUnique_isNGAVESolution_of_singularValues_lt_fin`: **Lemma 2.4**, showing that
  `σ₀(B) < σ_{n-1}(A)` implies unique solvability of the NGAVE for every `d`.

## Source correspondence

* Lemma 2.1 (`` first): `existsUnique_isNGAVESolution_of_perronRoot_lt_one`.
* Lemma 2.2: `existsUnique_isNGAVESolution_of_forall_isUnit`,
  `forall_existsUnique_isNGAVESolution_iff_of_isUnit`.
* Lemma 2.3: `singularValues_add_ge_sub`.
* Lemma 2.4 (`` second): `existsUnique_isNGAVESolution_of_singularValues_lt`,
  `existsUnique_isNGAVESolution_of_singularValues_lt_fin`.

## Formalization notes

* Lemma 2.2 (`main.tex:174-178`) states an unconditional equivalence between unique NGAVE
  solvability for all `d` and nonsingularity of `A + (I - 2D)B` for all `D = diag(dᵢ)` with
  `dᵢ ∈ [0, 1]`. While sufficiency holds unconditionally
  (`existsUnique_isNGAVESolution_of_forall_isUnit`), necessity can fail when `B` is singular
  (`counterexample_lemma_2_2_necessity`, `not_forall_lemma_2_2_necessity` in
  `Papers.arxiv_2101_12575.Witnesses`); adding `IsUnit B` restores the equivalence
  (`forall_existsUnique_isNGAVESolution_iff_of_isUnit`).
* The proof of Lemma 2.4 (`main.tex:206`) writes `\sigma_n(A) - 2\sigma_1((I - 2D)B)` instead of
  `\sigma_n(A) - \sigma_1((I - 2D)B)`; the statement of Lemma 2.4 itself holds verbatim.
-/

public section

namespace Papers.arxiv_2101_12575

open Filter Matrix
open scoped BigOperators Kronecker Matrix NNReal Topology

private lemma half_add_sub_abs_half_sub_eq_iff (u v r : ℝ) :
    (u + v) / 2 - |(u - v) / 2| = r ↔ 0 ≤ u - r ∧ 0 ≤ v - r ∧ (u - r) * (v - r) = 0 := by
  rcases le_total u v with huv | hvu
  · have habs : |(u - v) / 2| = (v - u) / 2 := by
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr huv) zero_le_two)]
      ring
    rw [habs]
    refine ⟨fun h ↦ ⟨by linarith, by linarith, by rw [show u - r = 0 by linarith, zero_mul]⟩,
      fun ⟨hur, hvr, hmul⟩ ↦ ?_⟩
    rcases mul_eq_zero.mp hmul with hu | hv <;> linarith
  · have habs : |(u - v) / 2| = (u - v) / 2 := by
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hvu) zero_le_two)]
    rw [habs]
    refine ⟨fun h ↦ ⟨by linarith, by linarith, by rw [show v - r = 0 by linarith, mul_zero]⟩,
      fun ⟨hur, hvr, hmul⟩ ↦ ?_⟩
    rcases mul_eq_zero.mp hmul with hu | hv <;> linarith

/-- If `A + (1 - 2 • diagonal D) * B` is nonsingular for every diagonal matrix `D` with entries in
`[0, 1]`, then the NGAVE `A *ᵥ x - |B *ᵥ x| = d` has a unique solution for every `d : ι → ℝ`. -/
theorem existsUnique_isNGAVESolution_of_forall_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ}
    (h : ∀ D : ι → ℝ, (∀ i, D i ∈ Set.Icc (0 : ℝ) 1) →
      IsUnit (A + (1 - (2 : ℝ) • diagonal D) * B))
    (d : ι → ℝ) :
    ∃! x : ι → ℝ, IsNGAVESolution A B d x := by
  let M₁ : Matrix ι ι ℝ := A + B
  let M₂ : Matrix ι ι ℝ := A - B
  have hW : HasRowWProperty M₁ M₂ := by
    rw [hasRowWProperty_iff_forall_nonneg_diagonal_det_ne_zero]
    intro f₁ f₂ hf₁ hf₂ hf12
    let D : ι → ℝ := fun i ↦ f₂ i / (f₁ i + f₂ i)
    have hD : ∀ i, D i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨div_nonneg (hf₂ i) (hf12 i).le, (div_le_one (hf12 i)).mpr (by linarith [hf₁ i])⟩
    have h12D : (1 : Matrix ι ι ℝ) - (2 : ℝ) • diagonal D = diagonal (fun i ↦ 1 - 2 * D i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hfac : diagonal f₁ * M₁ + diagonal f₂ * M₂ =
        diagonal (fun i ↦ f₁ i + f₂ i) * (A + (1 - (2 : ℝ) • diagonal D) * B) := by
      ext i j
      simp only [M₁, M₂, h12D, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul]
      have hi : (f₁ i + f₂ i) * (1 - 2 * D i) = f₁ i - f₂ i := by
        dsimp only [D]
        field_simp [(hf12 i).ne']
        ring
      calc f₁ i * (A i j + B i j) + f₂ i * (A i j - B i j)
          = (f₁ i + f₂ i) * A i j + (f₁ i - f₂ i) * B i j := by ring
        _ = (f₁ i + f₂ i) * A i j + ((f₁ i + f₂ i) * (1 - 2 * D i)) * B i j := by rw [hi]
        _ = (f₁ i + f₂ i) * (A i j + (1 - 2 * D i) * B i j) := by ring
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hf12 i).ne') ?_
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (h D hD)).ne_zero
  obtain ⟨hM₁, hP⟩ := (hasRowWProperty_iff_isUnit_and_isPMatrix M₁ M₂).mp hW
  have hdetM₁ : IsUnit M₁.det := (Matrix.isUnit_iff_isUnit_det M₁).mp hM₁
  let P : Matrix ι ι ℝ := M₂ * M₁⁻¹
  let q : ι → ℝ := P *ᵥ d - d
  have hiff : ∀ x : ι → ℝ,
      IsNGAVESolution A B d x ↔ Complementarity.IsLCPSolution P q (M₁ *ᵥ x - d) := by
    intro x
    let y : ι → ℝ := M₁ *ᵥ x
    have hPy : P *ᵥ y = M₂ *ᵥ x := by
      dsimp only [P, y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul M₁ hdetM₁, Matrix.mul_one]
    have hAx : ∀ i, (A *ᵥ x) i = (y i + (P *ᵥ y) i) / 2 := fun i ↦ by
      have hyi : y i = (A *ᵥ x) i + (B *ᵥ x) i := by simp [y, M₁, Matrix.add_mulVec]
      have hPyi : (P *ᵥ y) i = (A *ᵥ x) i - (B *ᵥ x) i := by simp [hPy, M₂, Matrix.sub_mulVec]
      linarith
    have hBx : ∀ i, (B *ᵥ x) i = (y i - (P *ᵥ y) i) / 2 := fun i ↦ by
      have hyi : y i = (A *ᵥ x) i + (B *ᵥ x) i := by simp [y, M₁, Matrix.add_mulVec]
      have hPyi : (P *ᵥ y) i = (A *ᵥ x) i - (B *ᵥ x) i := by simp [hPy, M₂, Matrix.sub_mulVec]
      linarith
    have hPq : P *ᵥ (y - d) + q = P *ᵥ y - d := by
      ext i
      simp [q, Matrix.mulVec_sub]
    rw [isNGAVESolution_iff, Complementarity.isLCPSolution_iff, hPq]
    simp only [Pi.sub_apply, y]
    simp_rw [hAx, hBx, half_add_sub_abs_half_sub_eq_iff]
    exact ⟨fun hi ↦ ⟨fun i ↦ (hi i).1, fun i ↦ (hi i).2.1, fun i ↦ (hi i).2.2⟩,
      fun ⟨h1, h2, h3⟩ i ↦ ⟨h1 i, h2 i, h3 i⟩⟩
  obtain ⟨z, hz, huniq⟩ := hP.existsUnique_isLCPSolution q
  refine ⟨M₁⁻¹ *ᵥ (z + d), (hiff _).mpr ?_, fun x hx ↦ ?_⟩
  · have hMz : M₁ *ᵥ (M₁⁻¹ *ᵥ (z + d)) - d = z := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₁ hdetM₁, Matrix.one_mulVec,
        add_sub_cancel_right]
    rwa [hMz]
  · have hxz : M₁ *ᵥ x - d = z := huniq (M₁ *ᵥ x - d) ((hiff x).mp hx)
    have hMx : M₁ *ᵥ x = z + d := sub_eq_iff_eq_add.mp hxz
    rw [← hMx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₁ hdetM₁, Matrix.one_mulVec]

/-- When `IsUnit B`, unique solvability of `A *ᵥ x - |B *ᵥ x| = d` for all `d : ι → ℝ` is
equivalent to nonsingularity of `A + (1 - 2 • diagonal D) * B` for all diagonal `D` with entries
in `[0, 1]`. -/
theorem forall_existsUnique_isNGAVESolution_iff_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hB : IsUnit B) :
    (∀ d : ι → ℝ, ∃! x : ι → ℝ, IsNGAVESolution A B d x) ↔
      ∀ D : ι → ℝ, (∀ i, D i ∈ Set.Icc (0 : ℝ) 1) →
        IsUnit (A + (1 - (2 : ℝ) • diagonal D) * B) := by
  refine ⟨fun h D hD ↦ ?_, fun h d ↦ existsUnique_isNGAVESolution_of_forall_isUnit h d⟩
  have hdetB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  let M : Matrix ι ι ℝ := A * B⁻¹
  have hM_uniq : ∀ d : ι → ℝ, ∃! y : ι → ℝ, IsNGAVESolution M 1 d y := by
    intro d
    obtain ⟨x, hx, huniq⟩ := h d
    have hconv : ∀ w : ι → ℝ,
        IsNGAVESolution M 1 d (B *ᵥ w) ↔ IsNGAVESolution A B d w := fun w ↦ by
      have hMw : M *ᵥ (B *ᵥ w) = A *ᵥ w := by
        dsimp only [M]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdetB, Matrix.mul_one]
      simp only [isNGAVESolution_def, hMw, Matrix.one_mulVec]
    refine ⟨B *ᵥ x, (hconv x).mpr hx, fun y hy ↦ ?_⟩
    have hyB : B *ᵥ (B⁻¹ *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdetB, Matrix.one_mulVec]
    have hx' : B⁻¹ *ᵥ y = x := huniq (B⁻¹ *ᵥ y) ((hconv (B⁻¹ *ᵥ y)).mp (hyB.symm ▸ hy))
    rw [← hyB, hx']
  have hW : HasRowWProperty (M + 1) (M - 1) := by
    rw [hasRowWProperty_iff]
    intro z hz
    by_contra hno
    push Not at hno
    let a : ι → ℝ := (M + 1) *ᵥ z
    let b : ι → ℝ := (M - 1) *ᵥ z
    let y₁ : ι → ℝ := fun i ↦ if 0 ≤ a i ∧ b i ≤ 0 then a i / 2 else -b i / 2
    let y₂ : ι → ℝ := fun i ↦ if 0 ≤ a i ∧ b i ≤ 0 then b i / 2 else -a i / 2
    have hy_sub : y₁ - y₂ = z := by
      ext i
      have hab : a i - b i = 2 * z i := by
        simp only [a, b, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.sub_apply]
        ring
      rw [Pi.sub_apply]
      dsimp only [y₁, y₂]
      split_ifs <;> linarith
    have hy_abs : |y₁| - |y₂| = M *ᵥ z := by
      ext i
      have hab : a i + b i = 2 * (M *ᵥ z) i := by
        simp only [a, b, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
          Pi.add_apply, Pi.sub_apply]
        ring
      have hprod : a i * b i ≤ 0 := hno i
      simp only [Pi.sub_apply, Pi.abs_apply]
      dsimp only [y₁, y₂]
      split_ifs with hsign
      · rw [abs_of_nonneg (div_nonneg hsign.1 zero_le_two),
          abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hsign.2 zero_le_two)]
        linarith
      · have hb : 0 ≤ b i := by
          by_contra hb_neg
          push Not at hb_neg
          have ha_pos : 0 ≤ a i := by
            by_contra ha_neg
            push Not at ha_neg
            linarith [mul_pos_of_neg_of_neg ha_neg hb_neg]
          exact hsign ⟨ha_pos, hb_neg.le⟩
        have ha : a i ≤ 0 := by
          by_contra ha_pos
          push Not at ha_pos
          exact hsign ⟨ha_pos.le, nonpos_of_mul_nonpos_right hprod ha_pos⟩
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) zero_le_two),
          abs_of_nonneg (div_nonneg (neg_nonneg.mpr ha) zero_le_two)]
        linarith
    have hy_eq : M *ᵥ y₁ - |y₁| = M *ᵥ y₂ - |y₂| := by
      have hsub : M *ᵥ y₁ - M *ᵥ y₂ = |y₁| - |y₂| := by
        rw [← Matrix.mulVec_sub, hy_sub, hy_abs]
      exact sub_eq_sub_iff_sub_eq_sub.mpr hsub
    let d₀ : ι → ℝ := M *ᵥ y₁ - |y₁|
    have hy1_sol : IsNGAVESolution M 1 d₀ y₁ := by
      simp [d₀, Matrix.one_mulVec]
    have hy2_sol : IsNGAVESolution M 1 d₀ y₂ := by
      simp [d₀, hy_eq, Matrix.one_mulVec]
    have hy12 : y₁ = y₂ := (hM_uniq d₀).unique hy1_sol hy2_sol
    exact hz (by rw [← hy_sub, hy12, sub_self])
  have hdetM : (M + (1 - (2 : ℝ) • diagonal D)).det ≠ 0 := by
    have hdet := (hasRowWProperty_iff_forall_nonneg_diagonal_det_ne_zero (M + 1) (M - 1)).mp hW
      (fun i ↦ 1 - D i) D
      (fun i ↦ sub_nonneg.mpr (hD i).2)
      (fun i ↦ (hD i).1)
      (fun i ↦ by linarith)
    have hmat : diagonal (fun i ↦ 1 - D i) * (M + 1) + diagonal D * (M - 1) =
        M + (1 - (2 : ℝ) • diagonal D) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
          Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_mul,
          Matrix.one_apply_ne hij, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij,
          smul_zero, add_zero, sub_zero]
        ring
    rwa [hmat] at hdet
  have hunitM : IsUnit (M + (1 - (2 : ℝ) • diagonal D)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdetM.isUnit
  have hfac : A + (1 - (2 : ℝ) • diagonal D) * B =
      (M + (1 - (2 : ℝ) • diagonal D)) * B := by
    dsimp only [M]
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdetB, Matrix.mul_one]
  rw [hfac]
  exact hunitM.mul hB

/-- If `A` is nonsingular and `perronRoot ((1 - 2 • diagonal D) * B * A⁻¹) < 1` for every
diagonal matrix `D` with entries in `[0, 1]`, then the NGAVE `A *ᵥ x - |B *ᵥ x| = d` has a unique
solution for every `d : ι → ℝ`. -/
theorem existsUnique_isNGAVESolution_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : IsUnit A)
    (hρ : ∀ D : ι → ℝ, (∀ i, D i ∈ Set.Icc (0 : ℝ) 1) →
      perronRoot ((1 - (2 : ℝ) • diagonal D) * B * A⁻¹) < 1)
    (d : ι → ℝ) :
    ∃! x : ι → ℝ, IsNGAVESolution A B d x := by
  refine existsUnique_isNGAVESolution_of_forall_isUnit (fun D hD ↦ ?_) d
  let D' : ι → ℝ := fun i ↦ 1 - D i
  have hD' : ∀ i, D' i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨sub_nonneg.mpr (hD i).2, sub_le_self 1 (hD i).1⟩
  have hu : IsUnit (1 - (1 - (2 : ℝ) • diagonal D') * B * A⁻¹) :=
    Matrix.isUnit_one_sub_of_perronRoot_lt_one (hρ D' hD')
  have h12 : (1 : Matrix ι ι ℝ) - (2 : ℝ) • diagonal D' =
      -((1 : Matrix ι ι ℝ) - (2 : ℝ) • diagonal D) := by
    ext i j
    by_cases hij : i = j <;> simp [D', hij]; ring
  have heq : A + (1 - (2 : ℝ) • diagonal D) * B =
      (1 - (1 - (2 : ℝ) • diagonal D') * B * A⁻¹) * A := by
    rw [h12]
    calc A + (1 - (2 : ℝ) • diagonal D) * B
        = A + (1 - (2 : ℝ) • diagonal D) * B * (A⁻¹ * A) := by
          rw [Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.mul_one]
      _ = (1 - -(1 - (2 : ℝ) • diagonal D) * B * A⁻¹) * A := by
          noncomm_ring
  rw [heq]
  exact hu.mul hA

/-- Weyl's lower-bound singular-value perturbation inequality for real matrices:
`σᵢ(A) - σ₀(B) ≤ σᵢ(A + B)`. -/
theorem singularValues_add_ge_sub {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) (i : ℕ) :
    (toEuclideanLin A).singularValues i - (toEuclideanLin B).singularValues 0 ≤
      (toEuclideanLin (A + B)).singularValues i := by
  have h := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin (A + B)) (toEuclideanLin A) i
  rw [← map_sub, add_sub_cancel_left,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero] at h
  linarith [(abs_le.mp h).1]

/-- If `σ₀(B) < σ_{card ι - 1}(A)` on a finite index type `ι`, then the NGAVE
`A *ᵥ x - |B *ᵥ x| = d` has a unique solution for every `d : ι → ℝ`. -/
theorem existsUnique_isNGAVESolution_of_singularValues_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ}
    (hσ : (toEuclideanLin B).singularValues 0 <
      (toEuclideanLin A).singularValues (Fintype.card ι - 1))
    (d : ι → ℝ) :
    ∃! x : ι → ℝ, IsNGAVESolution A B d x := by
  refine existsUnique_isNGAVESolution_of_forall_isUnit (fun D hD ↦ ?_) d
  let M : Matrix ι ι ℝ := A + (1 - (2 : ℝ) • diagonal D) * B
  refine Matrix.isUnit_iff_isUnit_det M |>.mpr (Ne.isUnit ?_)
  refine Matrix.det_ne_zero_of_forall_singularValues_pos fun k _ ↦ ?_
  have hkj : k ≤ Fintype.card ι - 1 := by omega
  have h1 : (toEuclideanLin A).singularValues (Fintype.card ι - 1) ≤
      (toEuclideanLin A).singularValues k :=
    (toEuclideanLin A).singularValues_antitone hkj
  have h2 : (toEuclideanLin ((1 - (2 : ℝ) • diagonal D) * B)).singularValues 0 ≤
      (toEuclideanLin B).singularValues 0 :=
    singularValues_one_sub_two_smul_diagonal_mul_le hD B 0
  have h3 := singularValues_add_ge_sub A ((1 - (2 : ℝ) • diagonal D) * B) k
  linarith

/-- If `σ₀(B) < σ_{n - 1}(A)` for `A, B : Matrix (Fin n) (Fin n) ℝ`, then the NGAVE
`A *ᵥ x - |B *ᵥ x| = d` has a unique solution for every `d : Fin n → ℝ`. -/
theorem existsUnique_isNGAVESolution_of_singularValues_lt_fin {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (hσ : (toEuclideanLin B).singularValues 0 < (toEuclideanLin A).singularValues (n - 1))
    (d : Fin n → ℝ) :
    ∃! x : Fin n → ℝ, IsNGAVESolution A B d x := by
  refine existsUnique_isNGAVESolution_of_singularValues_lt ?_ d
  simpa only [Fintype.card_fin] using hσ

end Papers.arxiv_2101_12575
