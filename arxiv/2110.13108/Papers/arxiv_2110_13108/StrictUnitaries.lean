module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn,
"Absolute compatibility and poincaré sphere", arXiv:2110.13108 (v1),
https://arxiv.org/abs/2110.13108. Original paper copyright (c) 2021 Anil Kumar Karn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import Papers.arxiv_2110_13108.Basic
public import Papers.arxiv_2110_13108.MatrixTwo
public import Papers.arxiv_2110_13108.StrictElements

/-!
# Strict Unitaries and Strict Projections in $M_2(\mathcal{M}_0)$

This module formalizes the definitions, entrywise strictness properties, adjoint closure of
strict unitaries, and the outer-product characterization of strict projections in
$M_2(\mathcal{M}_0)$ for an abelian von Neumann algebra $\mathcal{M}_0$.

## Main declarations

- `IsStrictUnitary`, `IsStrictUnitary.star`: strict unitaries in $M_2(\mathcal{M}_0)$ and closure
  under adjoints when $\mathcal{M}_0$ is abelian.
- `IsStrictProjection`, `IsStrictProjection.isStrict_piLpEntry_11`, `IsStrictProjection.one_sub`,
  `IsStrictProjection.star_offDiag_mul_offDiag`, `IsStrictProjection.isStrict_piLpEntry_01`:
  strict projections in $M_2(\mathcal{M}_0)$ and strictness of all four entries.
- `isStrictProjection_iff_exists_isStrictUnitary`: outer-product characterization of strict
  projections via strict unitaries.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`, Section 2):
  * Definition & Remark (lines 153–156): `IsStrictUnitary`, `IsStrictProjection`,
    `IsStrictProjection.isStrict_piLpEntry_11`, `IsStrictProjection.star_offDiag_mul_offDiag`,
    `IsStrictProjection.isStrict_piLpEntry_01`.
  * Proposition 2.3 (lines 157–164): `isStrictProjection_iff_exists_isStrictUnitary`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal Papers.arxiv_2110_13108

namespace Papers.arxiv_2110_13108

open VonNeumannAlgebra CStarAlgebra ContinuousLinearMap

section StrictUnitariesAndProjections

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma abs_mem {M : VonNeumannAlgebra K} {a : K →L[ℂ] K} (ha : a ∈ M) :
    CFC.abs a ∈ M :=
  a.modulus_eq_abs ▸ M.modulus_mem ha

private lemma sqrt_mem {M : VonNeumannAlgebra K} {a : K →L[ℂ] K} (ha : a ∈ M) (ha0 : 0 ≤ a) :
    CFC.sqrt a ∈ M := by
  rw [CFC.sqrt_eq_real_sqrt a ha0, cfcₙ_eq_cfc]; exact M.cfc_mem Real.sqrt ha

private lemma le_one_of_sq_le_one {x : K →L[ℂ] K} (hx0 : 0 ≤ x) (hsq : x ^ 2 ≤ 1) : x ≤ 1 := by
  have hsa : IsSelfAdjoint x := hx0.isSelfAdjoint
  rw [CFC.le_one_iff (R := ℝ) x hsa]
  have hcfc : cfc (fun t : ℝ ↦ t ^ 2) x ≤ cfc (fun _ : ℝ ↦ (1 : ℝ)) x := by
    rw [cfc_pow_id (R := ℝ) x 2 hsa, cfc_const 1 x hsa]
    simpa [Algebra.algebraMap_eq_smul_one] using hsq
  rw [cfc_le_iff (fun t : ℝ ↦ t ^ 2) (fun _ : ℝ ↦ (1 : ℝ)) x] at hcfc
  intro t ht
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hx0 ht
  have htsq : t ^ 2 ≤ 1 := hcfc t ht
  nlinarith

/-- A unitary $U \in M_2(\mathcal{M}_0)$ is a **strict unitary** if all four of its block
entries are strict in $\mathcal{M}_0$. -/
def IsStrictUnitary (M₀ : VonNeumannAlgebra K) (U : Hn K 2 →L[ℂ] Hn K 2) : Prop :=
  U ∈ M₀.matrixVNA 2 ∧ star U * U = 1 ∧ U * star U = 1 ∧
    IsStrict M₀ (U.piLpEntry 0 0) ∧ IsStrict M₀ (U.piLpEntry 0 1) ∧
    IsStrict M₀ (U.piLpEntry 1 0) ∧ IsStrict M₀ (U.piLpEntry 1 1)

/-- Definitional unfolding of `IsStrictUnitary`. -/
theorem isStrictUnitary_def (M₀ : VonNeumannAlgebra K) (U : Hn K 2 →L[ℂ] Hn K 2) :
    IsStrictUnitary M₀ U =
      (U ∈ M₀.matrixVNA 2 ∧ star U * U = 1 ∧ U * star U = 1 ∧
        IsStrict M₀ (U.piLpEntry 0 0) ∧ IsStrict M₀ (U.piLpEntry 0 1) ∧
        IsStrict M₀ (U.piLpEntry 1 0) ∧ IsStrict M₀ (U.piLpEntry 1 1)) := by
  rfl

/-- Characterization of `IsStrictUnitary`. -/
@[grind =] theorem isStrictUnitary_iff {M₀ : VonNeumannAlgebra K} {U : Hn K 2 →L[ℂ] Hn K 2} :
    IsStrictUnitary M₀ U ↔
      U ∈ M₀.matrixVNA 2 ∧ star U * U = 1 ∧ U * star U = 1 ∧
        IsStrict M₀ (U.piLpEntry 0 0) ∧ IsStrict M₀ (U.piLpEntry 0 1) ∧
        IsStrict M₀ (U.piLpEntry 1 0) ∧ IsStrict M₀ (U.piLpEntry 1 1) := by
  rfl

/-- Membership of a strict unitary in $M_2(\mathcal{M}_0)$. -/
theorem IsStrictUnitary.mem {M₀ : VonNeumannAlgebra K} {U : Hn K 2 →L[ℂ] Hn K 2}
    (hU : IsStrictUnitary M₀ U) : U ∈ M₀.matrixVNA 2 :=
  hU.1

/-- Left unitarity $U^* U = 1$ of a strict unitary. -/
theorem IsStrictUnitary.star_mul_self {M₀ : VonNeumannAlgebra K} {U : Hn K 2 →L[ℂ] Hn K 2}
    (hU : IsStrictUnitary M₀ U) : star U * U = 1 :=
  hU.2.1

/-- Right unitarity $U U^* = 1$ of a strict unitary. -/
theorem IsStrictUnitary.mul_star_self {M₀ : VonNeumannAlgebra K} {U : Hn K 2 →L[ℂ] Hn K 2}
    (hU : IsStrictUnitary M₀ U) : U * star U = 1 :=
  hU.2.2.1

/-- Strictness of the $(0, 0)$ entry of a strict unitary. -/
theorem IsStrictUnitary.isStrict_piLpEntry_00 {M₀ : VonNeumannAlgebra K}
    {U : Hn K 2 →L[ℂ] Hn K 2} (hU : IsStrictUnitary M₀ U) : IsStrict M₀ (U.piLpEntry 0 0) :=
  hU.2.2.2.1

/-- Strictness of the $(0, 1)$ entry of a strict unitary. -/
theorem IsStrictUnitary.isStrict_piLpEntry_01 {M₀ : VonNeumannAlgebra K}
    {U : Hn K 2 →L[ℂ] Hn K 2} (hU : IsStrictUnitary M₀ U) : IsStrict M₀ (U.piLpEntry 0 1) :=
  hU.2.2.2.2.1

/-- Strictness of the $(1, 0)$ entry of a strict unitary. -/
theorem IsStrictUnitary.isStrict_piLpEntry_10 {M₀ : VonNeumannAlgebra K}
    {U : Hn K 2 →L[ℂ] Hn K 2} (hU : IsStrictUnitary M₀ U) : IsStrict M₀ (U.piLpEntry 1 0) :=
  hU.2.2.2.2.2.1

/-- Strictness of the $(1, 1)$ entry of a strict unitary. -/
theorem IsStrictUnitary.isStrict_piLpEntry_11 {M₀ : VonNeumannAlgebra K}
    {U : Hn K 2 →L[ℂ] Hn K 2} (hU : IsStrictUnitary M₀ U) : IsStrict M₀ (U.piLpEntry 1 1) :=
  hU.2.2.2.2.2.2

/-- When $\mathcal{M}_0$ is abelian, the adjoint of a strict unitary in $M_2(\mathcal{M}_0)$ is
again a strict unitary. -/
theorem IsStrictUnitary.star {M₀ : VonNeumannAlgebra K} (hM₀ : M₀.IsAbelian)
    {U : Hn K 2 →L[ℂ] Hn K 2} (hU : IsStrictUnitary M₀ U) : IsStrictUnitary M₀ (star U) := by
  refine ⟨star_mem hU.mem, by rw [star_star, hU.mul_star_self],
    by rw [star_star, hU.star_mul_self], ?_, ?_, ?_, ?_⟩
  · rw [piLpEntry_star]
    exact (IsAbelian.isStrict_star_iff hM₀
      (mem_matrixVNA_iff.mp hU.mem 0 0)).mpr hU.isStrict_piLpEntry_00
  · rw [piLpEntry_star]
    exact (IsAbelian.isStrict_star_iff hM₀
      (mem_matrixVNA_iff.mp hU.mem 1 0)).mpr hU.isStrict_piLpEntry_10
  · rw [piLpEntry_star]
    exact (IsAbelian.isStrict_star_iff hM₀
      (mem_matrixVNA_iff.mp hU.mem 0 1)).mpr hU.isStrict_piLpEntry_01
  · rw [piLpEntry_star]
    exact (IsAbelian.isStrict_star_iff hM₀
      (mem_matrixVNA_iff.mp hU.mem 1 1)).mpr hU.isStrict_piLpEntry_11

/-- A $*$-projection $P \in M_2(\mathcal{M}_0)$ is a **strict projection** if its $(0, 0)$ entry
is strict in $\mathcal{M}_0^+$ and its diagonal entries satisfy $P_{00} + P_{11} = 1$. -/
def IsStrictProjection (M₀ : VonNeumannAlgebra K) (P : Hn K 2 →L[ℂ] Hn K 2) : Prop :=
  P ∈ M₀.matrixVNA 2 ∧ IsStarProjection P ∧
    IsStrict M₀ (P.piLpEntry 0 0) ∧ P.piLpEntry 0 0 + P.piLpEntry 1 1 = 1

/-- Definitional unfolding of `IsStrictProjection`. -/
theorem isStrictProjection_def (M₀ : VonNeumannAlgebra K) (P : Hn K 2 →L[ℂ] Hn K 2) :
    IsStrictProjection M₀ P =
      (P ∈ M₀.matrixVNA 2 ∧ IsStarProjection P ∧
        IsStrict M₀ (P.piLpEntry 0 0) ∧ P.piLpEntry 0 0 + P.piLpEntry 1 1 = 1) := by
  rfl

/-- Characterization of `IsStrictProjection`. -/
@[grind =] theorem isStrictProjection_iff {M₀ : VonNeumannAlgebra K} {P : Hn K 2 →L[ℂ] Hn K 2} :
    IsStrictProjection M₀ P ↔
      P ∈ M₀.matrixVNA 2 ∧ IsStarProjection P ∧
        IsStrict M₀ (P.piLpEntry 0 0) ∧ P.piLpEntry 0 0 + P.piLpEntry 1 1 = 1 := by
  rfl

/-- Membership of a strict projection in $M_2(\mathcal{M}_0)$. -/
theorem IsStrictProjection.mem {M₀ : VonNeumannAlgebra K} {P : Hn K 2 →L[ℂ] Hn K 2}
    (hP : IsStrictProjection M₀ P) : P ∈ M₀.matrixVNA 2 :=
  hP.1

/-- Every strict projection is a $*$-projection. -/
theorem IsStrictProjection.isStarProjection {M₀ : VonNeumannAlgebra K} {P : Hn K 2 →L[ℂ] Hn K 2}
    (hP : IsStrictProjection M₀ P) : IsStarProjection P :=
  hP.2.1

/-- Strictness of the $(0, 0)$ entry of a strict projection. -/
theorem IsStrictProjection.isStrict_piLpEntry_00 {M₀ : VonNeumannAlgebra K}
    {P : Hn K 2 →L[ℂ] Hn K 2} (hP : IsStrictProjection M₀ P) : IsStrict M₀ (P.piLpEntry 0 0) :=
  hP.2.2.1

/-- Diagonal sum identity $P_{00} + P_{11} = 1$ for a strict projection. -/
theorem IsStrictProjection.piLpEntry_00_add_piLpEntry_11 {M₀ : VonNeumannAlgebra K}
    {P : Hn K 2 →L[ℂ] Hn K 2} (hP : IsStrictProjection M₀ P) :
    P.piLpEntry 0 0 + P.piLpEntry 1 1 = 1 :=
  hP.2.2.2

/-- Positivity of the $(0, 0)$ entry of a strict projection. -/
theorem IsStrictProjection.nonneg_piLpEntry_00 {M₀ : VonNeumannAlgebra K}
    {P : Hn K 2 →L[ℂ] Hn K 2} (hP : IsStrictProjection M₀ P) : 0 ≤ P.piLpEntry 0 0 :=
  (nonneg_piLpEntry_diag_of_nonneg hP.isStarProjection.nonneg).1

/-- Positivity of the $(1, 1)$ entry of a strict projection. -/
theorem IsStrictProjection.nonneg_piLpEntry_11 {M₀ : VonNeumannAlgebra K}
    {P : Hn K 2 →L[ℂ] Hn K 2} (hP : IsStrictProjection M₀ P) : 0 ≤ P.piLpEntry 1 1 :=
  (nonneg_piLpEntry_diag_of_nonneg hP.isStarProjection.nonneg).2

/-- The $(1, 1)$ entry of a strict projection is strict in $\mathcal{M}_0^+$. -/
theorem IsStrictProjection.isStrict_piLpEntry_11 {M₀ : VonNeumannAlgebra K}
    {P : Hn K 2 →L[ℂ] Hn K 2} (hP : IsStrictProjection M₀ P) : IsStrict M₀ (P.piLpEntry 1 1) := by
  have hp2 : P.piLpEntry 1 1 = 1 - P.piLpEntry 0 0 :=
    eq_sub_of_add_eq' hP.piLpEntry_00_add_piLpEntry_11
  rw [hp2]
  exact hP.isStrict_piLpEntry_00.one_sub hP.nonneg_piLpEntry_00

/-- The orthogonal complement $1 - P$ of a strict projection is again a strict projection. -/
theorem IsStrictProjection.one_sub {M₀ : VonNeumannAlgebra K} {P : Hn K 2 →L[ℂ] Hn K 2}
    (hP : IsStrictProjection M₀ P) : IsStrictProjection M₀ (1 - P) := by
  refine ⟨sub_mem (one_mem (M₀.matrixVNA 2)) hP.mem, hP.isStarProjection.one_sub, ?_, ?_⟩
  · have h0 : (1 - P).piLpEntry 0 0 = 1 - P.piLpEntry 0 0 := by simp
    rw [h0]
    exact hP.isStrict_piLpEntry_00.one_sub hP.nonneg_piLpEntry_00
  · simp only [piLpEntry_sub, piLpEntry_one, ↓reduceIte]
    calc (1 - P.piLpEntry 0 0) + (1 - P.piLpEntry 1 1)
        = (1 + 1) - (P.piLpEntry 0 0 + P.piLpEntry 1 1) := by abel
      _ = 1 := by rw [hP.piLpEntry_00_add_piLpEntry_11, add_sub_cancel_right]

/-- When $\mathcal{M}_0$ is abelian, the off-diagonal entry $p = P_{01}$ of a strict projection
satisfies $p^* p = P_{00} P_{11}$. -/
theorem IsStrictProjection.star_offDiag_mul_offDiag {M₀ : VonNeumannAlgebra K}
    (hM₀ : M₀.IsAbelian) {P : Hn K 2 →L[ℂ] Hn K 2} (hP : IsStrictProjection M₀ P) :
    star (P.piLpEntry 0 1) * P.piLpEntry 0 1 = P.piLpEntry 0 0 * P.piLpEntry 1 1 := by
  have hP_eq := eq_mkMatrixTwo_piLpEntry P
  have hstar : star P = P := hP.isStarProjection.isSelfAdjoint.star_eq
  have hidem : P * P = P := hP.isStarProjection.isIdempotentElem.eq
  have h10 : P.piLpEntry 1 0 = star (P.piLpEntry 0 1) := by
    simpa using (congrArg (fun T : Hn K 2 →L[ℂ] Hn K 2 ↦ T.piLpEntry 1 0) hstar).symm
  rw [hP_eq, h10] at hidem
  have h00 : P.piLpEntry 0 0 * P.piLpEntry 0 0 + P.piLpEntry 0 1 * star (P.piLpEntry 0 1) =
      P.piLpEntry 0 0 := by
    simpa using congrArg (fun T : Hn K 2 →L[ℂ] Hn K 2 ↦ T.piLpEntry 0 0) hidem
  have hp01M : P.piLpEntry 0 1 ∈ M₀ := mem_matrixVNA_iff.mp hP.mem 0 1
  have hcomm : P.piLpEntry 0 1 * star (P.piLpEntry 0 1) =
      star (P.piLpEntry 0 1) * P.piLpEntry 0 1 := hM₀.comm hp01M (star_mem hp01M)
  have hp2 : P.piLpEntry 1 1 = 1 - P.piLpEntry 0 0 :=
    eq_sub_of_add_eq' hP.piLpEntry_00_add_piLpEntry_11
  rw [hcomm] at h00
  rw [hp2, mul_sub, mul_one]
  exact eq_sub_of_add_eq' h00

/-- When $\mathcal{M}_0$ is abelian, the off-diagonal entry $P_{01}$ of a strict projection is
strict in $\mathcal{M}_0$. -/
theorem IsStrictProjection.isStrict_piLpEntry_01 {M₀ : VonNeumannAlgebra K}
    (hM₀ : M₀.IsAbelian) {P : Hn K 2 →L[ℂ] Hn K 2} (hP : IsStrictProjection M₀ P) :
    IsStrict M₀ (P.piLpEntry 0 1) := by
  have hp01M : P.piLpEntry 0 1 ∈ M₀ := mem_matrixVNA_iff.mp hP.mem 0 1
  have habs_sq : CFC.abs (P.piLpEntry 0 1) ^ 2 = P.piLpEntry 0 0 * P.piLpEntry 1 1 := by
    rw [sq, CFC.abs_mul_abs, hP.star_offDiag_mul_offDiag hM₀]
  have hcomm : Commute (P.piLpEntry 0 0) (P.piLpEntry 1 1) :=
    hM₀.comm hP.isStrict_piLpEntry_00.mem hP.isStrict_piLpEntry_11.mem
  have hprod_strict : IsStrict M₀ (P.piLpEntry 0 0 * P.piLpEntry 1 1) :=
    hP.isStrict_piLpEntry_00.mul_of_commute hP.nonneg_piLpEntry_00 hP.nonneg_piLpEntry_11 hcomm
      hP.isStrict_piLpEntry_11
  have hprod_le : P.piLpEntry 0 0 * P.piLpEntry 1 1 ≤ 1 :=
    hprod_strict.le_one (hcomm.mul_nonneg hP.nonneg_piLpEntry_00 hP.nonneg_piLpEntry_11)
  rw [← habs_sq] at hprod_strict
  have habs_strict : IsStrict M₀ (CFC.abs (P.piLpEntry 0 1)) :=
    (isStrict_sq_iff (abs_mem hp01M) (CFC.abs_nonneg _)
      (le_one_of_sq_le_one (CFC.abs_nonneg _) (by rw [habs_sq]; exact hprod_le))).mp hprod_strict
  exact (isStrict_abs_iff hp01M).mp habs_strict

/-- Outer-product characterization of strict projections: over an abelian von Neumann algebra
$\mathcal{M}_0$, $P$ is a strict projection in $M_2(\mathcal{M}_0)$ if and only if there exists
a strict unitary $U \in M_2(\mathcal{M}_0)$ such that $P = [u_i^* u_j]_{0 \le i, j \le 1}$ and
$1 - P = [u_{1,i}^* u_{1,j}]$. -/
theorem isStrictProjection_iff_exists_isStrictUnitary {M₀ : VonNeumannAlgebra K}
    (hM₀ : M₀.IsAbelian) (P : Hn K 2 →L[ℂ] Hn K 2) :
    IsStrictProjection M₀ P ↔
      ∃ U : Hn K 2 →L[ℂ] Hn K 2,
        IsStrictUnitary M₀ U ∧
        P = mkMatrixTwo
          (star (U.piLpEntry 0 0) * U.piLpEntry 0 0)
          (star (U.piLpEntry 0 0) * U.piLpEntry 0 1)
          (star (U.piLpEntry 0 1) * U.piLpEntry 0 0)
          (star (U.piLpEntry 0 1) * U.piLpEntry 0 1) ∧
        1 - P = mkMatrixTwo
          (star (U.piLpEntry 1 0) * U.piLpEntry 1 0)
          (star (U.piLpEntry 1 0) * U.piLpEntry 1 1)
          (star (U.piLpEntry 1 1) * U.piLpEntry 1 0)
          (star (U.piLpEntry 1 1) * U.piLpEntry 1 1) := by
  refine ⟨fun hP ↦ ?_, fun ⟨U, hU, hP_eq, _⟩ ↦ ?_⟩
  · set p₁ := P.piLpEntry 0 0
    set p := P.piLpEntry 0 1
    set p₂ := P.piLpEntry 1 1
    have hp₁0 : 0 ≤ p₁ := hP.nonneg_piLpEntry_00
    have hp₂0 : 0 ≤ p₂ := hP.nonneg_piLpEntry_11
    have hp₁_strict : IsStrict M₀ p₁ := hP.isStrict_piLpEntry_00
    have hp₂_strict : IsStrict M₀ p₂ := hP.isStrict_piLpEntry_11
    have hp_strict : IsStrict M₀ p := hP.isStrict_piLpEntry_01 hM₀
    have hp12 : p₁ + p₂ = 1 := hP.piLpEntry_00_add_piLpEntry_11
    have hcomm12 : Commute p₁ p₂ := hM₀.comm hp₁_strict.mem hp₂_strict.mem
    have hcomm_s12 : Commute (CFC.sqrt p₁) (CFC.sqrt p₂) := by
      rw [CFC.sqrt_eq_real_sqrt p₁ hp₁0, CFC.sqrt_eq_real_sqrt p₂ hp₂0, cfcₙ_eq_cfc, cfcₙ_eq_cfc]
      exact ((hcomm12.cfc_real Real.sqrt).symm.cfc_real Real.sqrt).symm
    have habs_p : CFC.abs p = CFC.sqrt p₁ * CFC.sqrt p₂ := by
      rw [CFC.abs]
      refine CFC.sqrt_unique ?_
        (hcomm_s12.mul_nonneg (CFC.sqrt_nonneg p₁) (CFC.sqrt_nonneg p₂))
      calc (CFC.sqrt p₁ * CFC.sqrt p₂) * (CFC.sqrt p₁ * CFC.sqrt p₂)
          = (CFC.sqrt p₁ * CFC.sqrt p₁) * (CFC.sqrt p₂ * CFC.sqrt p₂) := by
              rw [mul_assoc (CFC.sqrt p₁), ← mul_assoc (CFC.sqrt p₂) (CFC.sqrt p₁),
                ← hcomm_s12.eq, mul_assoc (CFC.sqrt p₁) (CFC.sqrt p₂), ← mul_assoc]
        _ = p₁ * p₂ := by rw [CFC.sqrt_mul_sqrt_self p₁ hp₁0, CFC.sqrt_mul_sqrt_self p₂ hp₂0]
        _ = star p * p := (hP.star_offDiag_mul_offDiag hM₀).symm
    obtain ⟨u_sub, hu_mem, hp_polar⟩ :=
      IsAbelian.exists_unitary_mul_abs_of_isStrict hM₀ hp_strict
    set u : K →L[ℂ] K := u_sub.1
    have huM : u ∈ M₀ := u_sub.2
    have hu_l : star u * u = 1 := congrArg Subtype.val (Unitary.mem_iff.mp hu_mem).1
    have hu_r : u * star u = 1 := congrArg Subtype.val (Unitary.mem_iff.mp hu_mem).2
    set s₁ := CFC.sqrt p₁
    set s₂ := CFC.sqrt p₂
    have hs₁M : s₁ ∈ M₀ := sqrt_mem hp₁_strict.mem hp₁0
    have hs₂M : s₂ ∈ M₀ := sqrt_mem hp₂_strict.mem hp₂0
    have hs₁_strict : IsStrict M₀ s₁ :=
      (isStrict_sqrt_iff hp₁_strict.mem hp₁0 (hp₁_strict.le_one hp₁0)).mpr hp₁_strict
    have hs₂_strict : IsStrict M₀ s₂ :=
      (isStrict_sqrt_iff hp₂_strict.mem hp₂0 (hp₂_strict.le_one hp₂0)).mpr hp₂_strict
    have hs₁_sa : IsSelfAdjoint s₁ := (CFC.sqrt_nonneg p₁).isSelfAdjoint
    have hs₂_sa : IsSelfAdjoint s₂ := (CFC.sqrt_nonneg p₂).isSelfAdjoint
    have hs₁_sq : s₁ * s₁ = p₁ := CFC.sqrt_mul_sqrt_self p₁ hp₁0
    have hs₂_sq : s₂ * s₂ = p₂ := CFC.sqrt_mul_sqrt_self p₂ hp₂0
    have hcomm_u_s1 : u * s₁ = s₁ * u := hM₀.comm huM hs₁M
    have hcomm_u_s2 : u * s₂ = s₂ * u := hM₀.comm huM hs₂M
    have hcomm_su_s1 : star u * s₁ = s₁ * star u := hM₀.comm (star_mem huM) hs₁M
    have hcomm_su_s2 : star u * s₂ = s₂ * star u := hM₀.comm (star_mem huM) hs₂M
    let U := mkMatrixTwo (star u * s₁) s₂ (-(star u * s₂)) s₁
    have hU_mem : U ∈ M₀.matrixVNA 2 := by
      rw [mkMatrixTwo_mem_matrixVNA_iff]
      exact ⟨mul_mem (star_mem huM) hs₁M, hs₂M, neg_mem (mul_mem (star_mem huM) hs₂M), hs₁M⟩
    have hU_l : star U * U = 1 := by
      dsimp only [U]
      rw [mkMatrixTwo_star, mkMatrixTwo_mul, ← mkMatrixTwo_one, mkMatrixTwo_inj]
      simp only [star_mul, star_neg, star_star, hs₁_sa.star_eq, hs₂_sa.star_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc s₁ * u * (star u * s₁) + -(s₂ * u) * -(star u * s₂)
            = s₁ * (u * star u) * s₁ + s₂ * (u * star u) * s₂ := by noncomm_ring
          _ = s₁ * s₁ + s₂ * s₂ := by rw [hu_r, mul_one, mul_one]
          _ = 1 := by rw [hs₁_sq, hs₂_sq, hp12]
      · calc s₁ * u * s₂ + -(s₂ * u) * s₁
            = s₁ * (u * s₂) - s₂ * (u * s₁) := by noncomm_ring
          _ = (s₁ * s₂) * u - (s₂ * s₁) * u := by
              rw [hcomm_u_s2, hcomm_u_s1, mul_assoc, mul_assoc]
          _ = 0 := by rw [hcomm_s12.eq, sub_self]
      · calc s₂ * (star u * s₁) + s₁ * -(star u * s₂)
            = s₂ * (star u * s₁) - s₁ * (star u * s₂) := by noncomm_ring
          _ = (s₂ * s₁) * star u - (s₁ * s₂) * star u := by
              rw [hcomm_su_s1, hcomm_su_s2, mul_assoc, mul_assoc]
          _ = 0 := by rw [hcomm_s12.eq, sub_self]
      · calc s₂ * s₂ + s₁ * s₁ = p₂ + p₁ := by rw [hs₂_sq, hs₁_sq]
          _ = 1 := by rw [add_comm, hp12]
    have hU_r : U * star U = 1 := by
      dsimp only [U]
      rw [mkMatrixTwo_star, mkMatrixTwo_mul, ← mkMatrixTwo_one, mkMatrixTwo_inj]
      simp only [star_mul, star_neg, star_star, hs₁_sa.star_eq, hs₂_sa.star_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc star u * s₁ * (s₁ * u) + s₂ * s₂
            = star u * (s₁ * s₁) * u + p₂ := by rw [hs₂_sq]; noncomm_ring
          _ = (star u * p₁) * u + p₂ := by rw [hs₁_sq]
          _ = p₁ * (star u * u) + p₂ := by
              rw [hM₀.comm (star_mem huM) hp₁_strict.mem, mul_assoc]
          _ = 1 := by rw [hu_l, mul_one, hp12]
      · calc star u * s₁ * -(s₂ * u) + s₂ * s₁
            = -(star u * (s₁ * s₂) * u) + s₂ * s₁ := by noncomm_ring
          _ = -((star u * u) * (s₁ * s₂)) + s₂ * s₁ := by
              rw [mul_assoc (star u) (s₁ * s₂) u, ← hM₀.comm huM (mul_mem hs₁M hs₂M), ← mul_assoc]
          _ = 0 := by rw [hu_l, one_mul, hcomm_s12.eq, neg_add_cancel]
      · calc -(star u * s₂) * (s₁ * u) + s₁ * s₂
            = -(star u * (s₂ * s₁) * u) + s₁ * s₂ := by noncomm_ring
          _ = -((star u * u) * (s₂ * s₁)) + s₁ * s₂ := by
              rw [mul_assoc (star u) (s₂ * s₁) u, ← hM₀.comm huM (mul_mem hs₂M hs₁M), ← mul_assoc]
          _ = 0 := by rw [hu_l, one_mul, hcomm_s12.eq, neg_add_cancel]
      · calc -(star u * s₂) * -(s₂ * u) + s₁ * s₁
            = star u * (s₂ * s₂) * u + p₁ := by rw [hs₁_sq]; noncomm_ring
          _ = (star u * p₂) * u + p₁ := by rw [hs₂_sq]
          _ = p₂ * (star u * u) + p₁ := by
              rw [hM₀.comm (star_mem huM) hp₂_strict.mem, mul_assoc]
          _ = 1 := by rw [hu_l, mul_one, add_comm, hp12]
    have hU_strict : IsStrictUnitary M₀ U := by
      refine ⟨hU_mem, hU_l, hU_r, ?_, ?_, ?_, ?_⟩
      · simpa [U] using isStrict_mul_of_star_mul_self_eq_one (star_mem huM)
          (by rw [star_star, hu_r]) hs₁_strict
      · simpa [U] using hs₂_strict
      · simp only [U, piLpEntry_mkMatrixTwo_10, isStrict_neg_iff]
        exact isStrict_mul_of_star_mul_self_eq_one (star_mem huM)
          (by rw [star_star, hu_r]) hs₂_strict
      · simpa [U] using hs₁_strict
    have hp_eq_u : p = u * (s₁ * s₂) := by rw [hp_polar, habs_p]
    have hp10 : P.piLpEntry 1 0 = star p := by
      simpa using (congrArg (fun T : Hn K 2 →L[ℂ] Hn K 2 ↦ T.piLpEntry 1 0)
        hP.isStarProjection.isSelfAdjoint.star_eq).symm
    refine ⟨U, hU_strict, ?_, ?_⟩
    · conv_lhs => rw [eq_mkMatrixTwo_piLpEntry P]
      simp only [U, piLpEntry_mkMatrixTwo_00, piLpEntry_mkMatrixTwo_01, star_mul, star_star,
        hs₁_sa.star_eq, hs₂_sa.star_eq, mkMatrixTwo_inj]
      refine ⟨?_, ?_, ?_, hs₂_sq.symm⟩
      · calc p₁ = s₁ * s₁ := hs₁_sq.symm
          _ = s₁ * (u * star u) * s₁ := by rw [hu_r, mul_one]
          _ = s₁ * u * (star u * s₁) := by simp only [mul_assoc]
      · calc p = u * (s₁ * s₂) := hp_eq_u
          _ = (u * s₁) * s₂ := by rw [mul_assoc]
          _ = s₁ * u * s₂ := by rw [hcomm_u_s1]
      · calc P.piLpEntry 1 0 = star p := hp10
          _ = star (s₁ * u * s₂) := by rw [hp_eq_u, ← mul_assoc, hcomm_u_s1]
          _ = s₂ * (star u * s₁) := by
              simp only [star_mul, hs₁_sa.star_eq, hs₂_sa.star_eq, mul_assoc]
    · rw [eq_mkMatrixTwo_piLpEntry P, ← mkMatrixTwo_one, ← mkMatrixTwo_sub]
      simp only [U, piLpEntry_mkMatrixTwo_10, piLpEntry_mkMatrixTwo_11, star_neg, star_mul,
        star_star, hs₁_sa.star_eq, hs₂_sa.star_eq, mkMatrixTwo_inj]
      refine ⟨?_, ?_, ?_, (eq_sub_of_add_eq hp12).symm.trans hs₁_sq.symm⟩
      · calc 1 - p₁ = p₂ := (eq_sub_of_add_eq' hp12).symm
          _ = s₂ * (u * star u) * s₂ := by rw [hu_r, mul_one, hs₂_sq]
          _ = -(s₂ * u) * -(star u * s₂) := by noncomm_ring
      · calc 0 - p = -(u * (s₁ * s₂)) := by rw [zero_sub, hp_eq_u]
          _ = -((u * s₂) * s₁) := by rw [hcomm_s12.eq, mul_assoc]
          _ = -(s₂ * u) * s₁ := by rw [hcomm_u_s2]; noncomm_ring
      · calc 0 - P.piLpEntry 1 0 = -star (u * (s₁ * s₂)) := by rw [zero_sub, hp10, hp_eq_u]
          _ = -(s₁ * (s₂ * star u)) := by
              simp only [star_mul, hs₁_sa.star_eq, hs₂_sa.star_eq]
              rw [← hcomm_s12.eq, mul_assoc]
          _ = s₁ * -(star u * s₂) := by rw [← hcomm_su_s2]; noncomm_ring
  · set u₁ := U.piLpEntry 0 0
    set u₂ := U.piLpEntry 0 1
    have hu₁M : u₁ ∈ M₀ := mem_matrixVNA_iff.mp hU.mem 0 0
    have hu₂M : u₂ ∈ M₀ := mem_matrixVNA_iff.mp hU.mem 0 1
    have hUUstar : U * star U = 1 := hU.mul_star_self
    rw [eq_mkMatrixTwo_piLpEntry U, mkMatrixTwo_star, mkMatrixTwo_mul, ← mkMatrixTwo_one,
      mkMatrixTwo_inj] at hUUstar
    obtain ⟨h00, _, _, _⟩ := hUUstar
    have hP_mem : P ∈ M₀.matrixVNA 2 := by
      rw [hP_eq, mkMatrixTwo_mem_matrixVNA_iff]
      exact ⟨mul_mem (star_mem hu₁M) hu₁M, mul_mem (star_mem hu₁M) hu₂M,
        mul_mem (star_mem hu₂M) hu₁M, mul_mem (star_mem hu₂M) hu₂M⟩
    have hP_sa : IsSelfAdjoint P := by
      rw [IsSelfAdjoint, hP_eq, mkMatrixTwo_star, mkMatrixTwo_inj]
      simp [star_mul]
    have hP_idem : IsIdempotentElem P := by
      rw [IsIdempotentElem, hP_eq, mkMatrixTwo_mul, mkMatrixTwo_inj]
      refine ⟨?_, ?_, ?_, ?_⟩
      · calc star u₁ * u₁ * (star u₁ * u₁) + star u₁ * u₂ * (star u₂ * u₁)
            = star u₁ * (u₁ * star u₁ + u₂ * star u₂) * u₁ := by noncomm_ring
          _ = star u₁ * u₁ := by rw [h00, mul_one]
      · calc star u₁ * u₁ * (star u₁ * u₂) + star u₁ * u₂ * (star u₂ * u₂)
            = star u₁ * (u₁ * star u₁ + u₂ * star u₂) * u₂ := by noncomm_ring
          _ = star u₁ * u₂ := by rw [h00, mul_one]
      · calc star u₂ * u₁ * (star u₁ * u₁) + star u₂ * u₂ * (star u₂ * u₁)
            = star u₂ * (u₁ * star u₁ + u₂ * star u₂) * u₁ := by noncomm_ring
          _ = star u₂ * u₁ := by rw [h00, mul_one]
      · calc star u₂ * u₁ * (star u₁ * u₂) + star u₂ * u₂ * (star u₂ * u₂)
            = star u₂ * (u₁ * star u₁ + u₂ * star u₂) * u₂ := by noncomm_ring
          _ = star u₂ * u₂ := by rw [h00, mul_one]
    have hP00_strict : IsStrict M₀ (P.piLpEntry 0 0) := by
      have hp00 : P.piLpEntry 0 0 = CFC.abs u₁ ^ 2 := by
        rw [hP_eq, piLpEntry_mkMatrixTwo_00, sq, CFC.abs_mul_abs]
      have habs_strict : IsStrict M₀ (CFC.abs u₁) :=
        (isStrict_abs_iff hu₁M).mpr hU.isStrict_piLpEntry_00
      rw [hp00]
      exact (isStrict_sq_iff (abs_mem hu₁M) (CFC.abs_nonneg u₁)
        (habs_strict.le_one (CFC.abs_nonneg u₁))).mpr habs_strict
    have hP_trace : P.piLpEntry 0 0 + P.piLpEntry 1 1 = 1 := by
      rw [hP_eq, piLpEntry_mkMatrixTwo_00, piLpEntry_mkMatrixTwo_11,
        hM₀.comm (star_mem hu₁M) hu₁M, hM₀.comm (star_mem hu₂M) hu₂M, h00]
    exact ⟨hP_mem, ⟨hP_idem, hP_sa⟩, hP00_strict, hP_trace⟩

end StrictUnitariesAndProjections

end Papers.arxiv_2110_13108
