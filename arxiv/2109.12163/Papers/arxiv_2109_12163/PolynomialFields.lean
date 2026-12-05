module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik M. Bollt, Shane D. Ross, "Is the
   Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?", arXiv:2109.12163 (v1),
   https://arxiv.org/abs/2109.12163, DOI: https://doi.org/10.3390/math9212731. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12163.Defs
public import Papers.arxiv_2109_12163.OneDimAndGeneralTwoDim
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Polynomial Planar Vector Fields and Quadratic KEIG Family (Sections 7.0--7.1)

Formalization of Section 7 and Section 7.1 (equations (51)--(64)) of Bollt and Ross (*Is the
Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?*, `arXiv:2109.12163v1`), on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Homogeneous polynomial spaces in two variables, monomial basis `x^{k-j} y^j`
  (`finrank_homogFinTwo`), parameter dimension counts `m(m + 3)` (without constants) and
  `m(m + 3) + 2` (with constants, including `finrank_restrictTotalDegree_prod_three`), and
  explicit ℝ-linear evaluation maps into planar vector fields (`evalPlanarHomogSumField`,
  `evalPlanarAffinePolyField`, `evalRestrictTotalDegreePair`).
- Quadratic planar vector fields (`PlanarHomogSumFieldSpace 2 ≃ₗ[ℝ] (Fin 10 → ℝ)` evaluating to
  `quadField`), the nested `10 -> 7 -> 4 -> 2` subspace chain
  (`familyPlanarQuadSubmodule ≤ branchPlanarQuadSubmodule ≤ zeroShearPlanarQuadSubmodule`)
  inside `PlanarHomogSumFieldSpace 2` (and in `Fin 10 → ℝ`), zero-shear characterization,
  second-order cancellation, linear reduction to the 2-parameter family `quadFamilyField` whose
  repulsion rate `s_2` is a Koopman eigenfunction on an open half-plane, and failure of `v_y` and
  `s_1` to be Koopman eigenfunctions in general.
-/

public section

open Filter Set Topology
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2109_12163

/-! ### 1. Planar Polynomial Coordinate Derivative Helpers -/

section PlanarPolyHelpers

private lemma hasFDerivAt_const_fin_two (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c)
      ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 + (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  simpa using hasFDerivAt_const c p

private lemma hasFDerivAt_fst_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      ((1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 + (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_snd_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 + (1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_add_fin_two {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {fx fy gx gy : ℝ}
    (hf : HasFDerivAt f
      (fx • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy • EuclideanSpace.proj (𝕜 := ℝ) 1) p)
    (hg : HasFDerivAt g
      (gx • EuclideanSpace.proj (𝕜 := ℝ) 0 + gy • EuclideanSpace.proj (𝕜 := ℝ) 1) p) :
    HasFDerivAt (fun q ↦ f q + g q)
      ((fx + gx) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (fy + gy) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  refine (hf.add hg).congr_fderiv ?_
  ext v; simp [add_smul]; ring

private lemma hasFDerivAt_sub_fin_two {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {fx fy gx gy : ℝ}
    (hf : HasFDerivAt f
      (fx • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy • EuclideanSpace.proj (𝕜 := ℝ) 1) p)
    (hg : HasFDerivAt g
      (gx • EuclideanSpace.proj (𝕜 := ℝ) 0 + gy • EuclideanSpace.proj (𝕜 := ℝ) 1) p) :
    HasFDerivAt (fun q ↦ f q - g q)
      ((fx - gx) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (fy - gy) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  refine (hf.sub hg).congr_fderiv ?_
  ext v; simp [sub_smul]; ring

private lemma hasFDerivAt_const_mul_fin_two (c : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {fx fy : ℝ}
    (hf : HasFDerivAt f
      (fx • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy • EuclideanSpace.proj (𝕜 := ℝ) 1) p) :
    HasFDerivAt (fun q ↦ c * f q)
      ((c * fx) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (c * fy) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  refine (hf.const_mul c).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

private lemma hasFDerivAt_mul_fin_two {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {fx fy gx gy : ℝ}
    (hf : HasFDerivAt f
      (fx • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy • EuclideanSpace.proj (𝕜 := ℝ) 1) p)
    (hg : HasFDerivAt g
      (gx • EuclideanSpace.proj (𝕜 := ℝ) 0 + gy • EuclideanSpace.proj (𝕜 := ℝ) 1) p) :
    HasFDerivAt (fun q ↦ f q * g q)
      ((f p * gx + g p * fx) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (f p * gy + g p * fy) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  refine (hf.mul hg).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

private lemma hasFDerivAt_pow_fin_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {fx fy : ℝ}
    (hf : HasFDerivAt f
      (fx • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy • EuclideanSpace.proj (𝕜 := ℝ) 1) p)
    (n : ℕ) :
    HasFDerivAt (fun q ↦ f q ^ n)
      (((n : ℝ) * f p ^ (n - 1) * fx) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        ((n : ℝ) * f p ^ (n - 1) * fy) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  refine (hf.pow n).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

private lemma hasFDerivAt_sum_sq_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 + q 1) ^ 2)
      ((2 * (p 0 + p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * (p 0 + p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have hsum := hasFDerivAt_add_fin_two (hasFDerivAt_fst_fin_two p) (hasFDerivAt_snd_fin_two p)
  simpa using hasFDerivAt_pow_fin_two hsum 2

private lemma partialX_zero_of_hasFDerivAt
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (hw : HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p) :
    partialX (fun q ↦ w q 0) p = ux := by
  have h1 := deformationMatrix_fin_two_of_hasFDerivAt hw
  have h2 := deformationMatrix_fin_two hw.differentiableAt
  simpa using congrFun (congrFun (h2.symm.trans h1) 0) 0

private lemma partialY_zero_of_hasFDerivAt
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (hw : HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p) :
    partialY (fun q ↦ w q 0) p = uy := by
  have h1 := deformationMatrix_fin_two_of_hasFDerivAt hw
  have h2 := deformationMatrix_fin_two hw.differentiableAt
  simpa using congrFun (congrFun (h2.symm.trans h1) 0) 1

private lemma partialX_one_of_hasFDerivAt
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (hw : HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p) :
    partialX (fun q ↦ w q 1) p = vx := by
  have h1 := deformationMatrix_fin_two_of_hasFDerivAt hw
  have h2 := deformationMatrix_fin_two hw.differentiableAt
  simpa using congrFun (congrFun (h2.symm.trans h1) 1) 0

private lemma partialY_one_of_hasFDerivAt
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (hw : HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p) :
    partialY (fun q ↦ w q 1) p = vy := by
  have h1 := deformationMatrix_fin_two_of_hasFDerivAt hw
  have h2 := deformationMatrix_fin_two hw.differentiableAt
  simpa using congrFun (congrFun (h2.symm.trans h1) 1) 1

end PlanarPolyHelpers

/-! ### 2. Homogeneous Polynomial Subspaces and Dimension Counts -/

section PolynomialDimension

/-- Canonical monomial basis of the space of degree-`k` homogeneous polynomials in two real
variables, indexed by `j : Fin (k + 1)` corresponding to `x^{k - j} y^j`. -/
noncomputable def homogFinTwoBasis (k : ℕ) :
    Module.Basis (Fin (k + 1)) ℝ (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k) :=
  (TauCeti.homogeneousMonomialBasis (σ := Fin 2) (R := ℝ) k).reindex
    ((TauCeti.finsuppDegreeFinTwoEquiv k).trans Fin.revPerm)

theorem homogFinTwoBasis_def (k : ℕ) :
    homogFinTwoBasis k =
      (TauCeti.homogeneousMonomialBasis (σ := Fin 2) (R := ℝ) k).reindex
        ((TauCeti.finsuppDegreeFinTwoEquiv k).trans Fin.revPerm) := by rfl

@[simp]
theorem coe_homogFinTwoBasis (k : ℕ) (j : Fin (k + 1)) :
    ((homogFinTwoBasis k j : MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k) :
        MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.X 0 ^ (k - (j : ℕ)) * MvPolynomial.X 1 ^ (j : ℕ) := by
  rw [homogFinTwoBasis_def, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
    Fin.revPerm_symm, Fin.revPerm_apply, TauCeti.coe_homogeneousMonomialBasis,
    TauCeti.coe_finsuppDegreeFinTwoEquiv_symm, Fin.val_rev]
  have h1 : k + 1 - ((j : ℕ) + 1) = k - (j : ℕ) := by omega
  have h2 : k - (k - (j : ℕ)) = (j : ℕ) := by omega
  rw [h1, h2, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_add_index']
  · simp [Finsupp.prod_single_index]
  · intro i; simp [pow_zero]
  · intro i a b; simp [pow_add]

/-- Dimension of the space of homogeneous degree-`k` polynomials in two variables. -/
theorem finrank_homogFinTwo (k : ℕ) :
    Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k) = k + 1 := by
  rw [Module.finrank_eq_card_basis (homogFinTwoBasis k), Fintype.card_fin]

/-- Total parameter count `2 ∑_{k=1}^m dim(R_k) = m(m + 3)` for polynomial planar vector fields
without constant terms. -/
theorem two_mul_sum_finrank_homogFinTwo_Icc_one (m : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 m, Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k) =
      m * (m + 3) := by
  simp_rw [finrank_homogFinTwo]
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add, ih]
    ring

/-- Total parameter count `2 ∑_{k=0}^m dim(R_k) = m(m + 3) + 2` for polynomial planar vector fields
including constant terms. -/
theorem two_mul_sum_finrank_homogFinTwo_Icc_zero (m : ℕ) :
    2 * ∑ k ∈ Finset.Icc 0 m, Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k) =
      m * (m + 3) + 2 := by
  have hIcc : Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (0 : ℕ) ∉ Finset.Icc 1 m := by simp
  rw [hIcc, Finset.sum_insert hnot, mul_add, finrank_homogFinTwo 0,
    two_mul_sum_finrank_homogFinTwo_Icc_one m]
  ring

/-- Space of planar polynomial vector fields up to degree `m` without constant terms, represented as
pairs of degree-`k` homogeneous components for `1 ≤ k ≤ m`. -/
abbrev PlanarHomogSumFieldSpace (m : ℕ) :=
  ((k : Finset.Icc 1 m) → MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k.1) ×
    ((k : Finset.Icc 1 m) → MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k.1)

/-- Space of planar polynomial vector fields up to degree `m` with constant terms, represented as
pairs of degree-`k` homogeneous components for `0 ≤ k ≤ m`. -/
abbrev PlanarAffinePolyFieldSpace (m : ℕ) :=
  ((k : Finset.Icc 0 m) → MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k.1) ×
    ((k : Finset.Icc 0 m) → MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k.1)

/-- Dimension of `PlanarHomogSumFieldSpace m` is `m * (m + 3)`. -/
theorem finrank_planarHomogSumFieldSpace (m : ℕ) :
    Module.finrank ℝ (PlanarHomogSumFieldSpace m) = m * (m + 3) := by
  rw [Module.finrank_prod, ← two_mul, Module.finrank_pi_fintype, Finset.univ_eq_attach,
    Finset.sum_attach (Finset.Icc 1 m)
      (fun k ↦ Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k)),
    two_mul_sum_finrank_homogFinTwo_Icc_one]

/-- Dimension of `PlanarAffinePolyFieldSpace m` is `m * (m + 3) + 2`. -/
theorem finrank_planarAffinePolyFieldSpace (m : ℕ) :
    Module.finrank ℝ (PlanarAffinePolyFieldSpace m) = m * (m + 3) + 2 := by
  rw [Module.finrank_prod, ← two_mul, Module.finrank_pi_fintype, Finset.univ_eq_attach,
    Finset.sum_attach (Finset.Icc 0 m)
      (fun k ↦ Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k)),
    two_mul_sum_finrank_homogFinTwo_Icc_zero]

/-- Dimension of pairs of bounded-degree bivariate polynomials (`restrictTotalDegree`) is
`m * (m + 3) + 2`. -/
theorem finrank_restrictTotalDegree_prod (m : ℕ) :
    Module.finrank ℝ
        (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m ×
          MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) =
      m * (m + 3) + 2 := by
  have : Module.Finite ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin 2) ℝ m)
  rw [Module.finrank_prod, ← two_mul, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin,
    Nat.choose_two_right]
  have hdiv : 2 ∣ (m + 2) * (m + 2 - 1) := Nat.even_mul_pred_self (m + 2) |>.two_dvd
  rw [Nat.mul_div_cancel' hdiv]
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  ring

/-- Quadratic planar vector fields without constant terms form a `10`-dimensional vector space. -/
theorem finrank_planarHomogSumFieldSpace_two :
    Module.finrank ℝ (PlanarHomogSumFieldSpace 2) = 10 := by
  rw [finrank_planarHomogSumFieldSpace]

/-- Cubic planar vector fields with constant terms form a `20`-dimensional vector space. -/
theorem finrank_planarAffinePolyFieldSpace_three :
    Module.finrank ℝ (PlanarAffinePolyFieldSpace 3) = 20 := by
  rw [finrank_planarAffinePolyFieldSpace]

/-- Pairs of bivariate polynomials of total degree at most `3` form a `20`-dimensional space. -/
theorem finrank_restrictTotalDegree_prod_three :
    Module.finrank ℝ
        (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3 ×
          MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3) =
      20 := by
  rw [finrank_restrictTotalDegree_prod]

theorem eval_coe_homogFinTwoBasis (k : ℕ) (j : Fin (k + 1)) (p : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval ![p 0, p 1]
        ((homogFinTwoBasis k j : MvPolynomial.homogeneousSubmodule (Fin 2) ℝ k) :
          MvPolynomial (Fin 2) ℝ) =
      p 0 ^ (k - (j : ℕ)) * p 1 ^ (j : ℕ) := by
  rw [coe_homogFinTwoBasis, map_mul, map_pow, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_X]
  simp

/-- Canonical ℝ-linear evaluation of a degree-`m` homogeneous-sum planar polynomial vector field
(Eq. (51)) as a vector field `ℝ² → ℝ²`. -/
noncomputable def evalPlanarHomogSumField (m : ℕ) :
    PlanarHomogSumFieldSpace m →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  toFun F p := planarVec2
    (∑ k : Finset.Icc 1 m, MvPolynomial.eval ![p 0, p 1] (F.1 k : MvPolynomial (Fin 2) ℝ))
    (∑ k : Finset.Icc 1 m, MvPolynomial.eval ![p 0, p 1] (F.2 k : MvPolynomial (Fin 2) ℝ))
  map_add' F G := by
    ext p i
    fin_cases i <;> simp [Finset.sum_add_distrib]
  map_smul' r F := by
    ext p i
    fin_cases i <;> simp [Finset.mul_sum, smul_eq_mul]

theorem evalPlanarHomogSumField_def (m : ℕ) (F : PlanarHomogSumFieldSpace m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evalPlanarHomogSumField m F p = planarVec2
      (∑ k : Finset.Icc 1 m, MvPolynomial.eval ![p 0, p 1] (F.1 k : MvPolynomial (Fin 2) ℝ))
      (∑ k : Finset.Icc 1 m, MvPolynomial.eval ![p 0, p 1] (F.2 k : MvPolynomial (Fin 2) ℝ)) := by
  rfl

@[simp]
theorem evalPlanarHomogSumField_apply_zero (m : ℕ) (F : PlanarHomogSumFieldSpace m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evalPlanarHomogSumField m F p 0 =
      ∑ k : Finset.Icc 1 m, MvPolynomial.eval ![p 0, p 1] (F.1 k : MvPolynomial (Fin 2) ℝ) := by
  rw [evalPlanarHomogSumField_def, planarVec2_zero]

@[simp]
theorem evalPlanarHomogSumField_apply_one (m : ℕ) (F : PlanarHomogSumFieldSpace m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evalPlanarHomogSumField m F p 1 =
      ∑ k : Finset.Icc 1 m, MvPolynomial.eval ![p 0, p 1] (F.2 k : MvPolynomial (Fin 2) ℝ) := by
  rw [evalPlanarHomogSumField_def, planarVec2_one]

/-- Canonical ℝ-linear evaluation of an affine degree-`m` planar polynomial vector field (including
degree-`0` constant terms) as a vector field `ℝ² → ℝ²`. -/
noncomputable def evalPlanarAffinePolyField (m : ℕ) :
    PlanarAffinePolyFieldSpace m →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  toFun F p := planarVec2
    (∑ k : Finset.Icc 0 m, MvPolynomial.eval ![p 0, p 1] (F.1 k : MvPolynomial (Fin 2) ℝ))
    (∑ k : Finset.Icc 0 m, MvPolynomial.eval ![p 0, p 1] (F.2 k : MvPolynomial (Fin 2) ℝ))
  map_add' F G := by
    ext p i
    fin_cases i <;> simp [Finset.sum_add_distrib]
  map_smul' r F := by
    ext p i
    fin_cases i <;> simp [Finset.mul_sum, smul_eq_mul]

theorem evalPlanarAffinePolyField_def (m : ℕ) (F : PlanarAffinePolyFieldSpace m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evalPlanarAffinePolyField m F p = planarVec2
      (∑ k : Finset.Icc 0 m, MvPolynomial.eval ![p 0, p 1] (F.1 k : MvPolynomial (Fin 2) ℝ))
      (∑ k : Finset.Icc 0 m, MvPolynomial.eval ![p 0, p 1] (F.2 k : MvPolynomial (Fin 2) ℝ)) := by
  rfl

@[simp]
theorem evalPlanarAffinePolyField_apply_zero (m : ℕ) (F : PlanarAffinePolyFieldSpace m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evalPlanarAffinePolyField m F p 0 =
      ∑ k : Finset.Icc 0 m, MvPolynomial.eval ![p 0, p 1] (F.1 k : MvPolynomial (Fin 2) ℝ) := by
  rw [evalPlanarAffinePolyField_def, planarVec2_zero]

@[simp]
theorem evalPlanarAffinePolyField_apply_one (m : ℕ) (F : PlanarAffinePolyFieldSpace m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evalPlanarAffinePolyField m F p 1 =
      ∑ k : Finset.Icc 0 m, MvPolynomial.eval ![p 0, p 1] (F.2 k : MvPolynomial (Fin 2) ℝ) := by
  rw [evalPlanarAffinePolyField_def, planarVec2_one]

/-- Canonical ℝ-linear evaluation of a pair of bounded-degree polynomials in
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ m` as a planar vector field `ℝ² → ℝ²`. -/
noncomputable def evalRestrictTotalDegreePair (m : ℕ) :
    (MvPolynomial.restrictTotalDegree (Fin 2) ℝ m ×
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ m) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  toFun F p := planarVec2
    (MvPolynomial.eval ![p 0, p 1] (F.1 : MvPolynomial (Fin 2) ℝ))
    (MvPolynomial.eval ![p 0, p 1] (F.2 : MvPolynomial (Fin 2) ℝ))
  map_add' F G := by
    ext p i
    fin_cases i <;> simp
  map_smul' r F := by
    ext p i
    fin_cases i <;> simp [smul_eq_mul]

theorem evalRestrictTotalDegreePair_def (m : ℕ)
    (F : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m ×
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evalRestrictTotalDegreePair m F p = planarVec2
      (MvPolynomial.eval ![p 0, p 1] (F.1 : MvPolynomial (Fin 2) ℝ))
      (MvPolynomial.eval ![p 0, p 1] (F.2 : MvPolynomial (Fin 2) ℝ)) := by
  rfl

@[simp]
theorem evalRestrictTotalDegreePair_apply_zero (m : ℕ)
    (F : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m ×
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evalRestrictTotalDegreePair m F p 0 =
      MvPolynomial.eval ![p 0, p 1] (F.1 : MvPolynomial (Fin 2) ℝ) := by
  rw [evalRestrictTotalDegreePair_def, planarVec2_zero]

@[simp]
theorem evalRestrictTotalDegreePair_apply_one (m : ℕ)
    (F : MvPolynomial.restrictTotalDegree (Fin 2) ℝ m ×
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)
    (p : EuclideanSpace ℝ (Fin 2)) :
    evalRestrictTotalDegreePair m F p 1 =
      MvPolynomial.eval ![p 0, p 1] (F.2 : MvPolynomial (Fin 2) ℝ) := by
  rw [evalRestrictTotalDegreePair_def, planarVec2_one]

end PolynomialDimension

/-! ### 3. Quadratic Vector Fields -/

section QuadraticVectorFields

/-- General `10`-parameter quadratic planar vector field without constant terms. -/
def quadField (a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  planarVecField
    (fun x y ↦ a10 * x + a11 * y + a20 * x ^ 2 + a21 * (x * y) + a22 * y ^ 2)
    (fun x y ↦ b10 * x + b11 * y + b20 * x ^ 2 + b21 * (x * y) + b22 * y ^ 2)

theorem quadField_def (a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 : ℝ) :
    quadField a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 =
      planarVecField
        (fun x y ↦ a10 * x + a11 * y + a20 * x ^ 2 + a21 * (x * y) + a22 * y ^ 2)
        (fun x y ↦ b10 * x + b11 * y + b20 * x ^ 2 + b21 * (x * y) + b22 * y ^ 2) := by rfl

@[simp]
theorem quadField_apply_zero (a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    quadField a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 p 0 =
      a10 * p 0 + a11 * p 1 + a20 * p 0 ^ 2 + a21 * (p 0 * p 1) + a22 * p 1 ^ 2 := by
  rw [quadField_def, planarVecField_apply_zero]

@[simp]
theorem quadField_apply_one (a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    quadField a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 p 1 =
      b10 * p 0 + b11 * p 1 + b20 * p 0 ^ 2 + b21 * (p 0 * p 1) + b22 * p 1 ^ 2 := by
  rw [quadField_def, planarVecField_apply_one]

private lemma hasFDerivAt_quadComponent (c10 c11 c20 c21 c22 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        c10 * q 0 + c11 * q 1 + c20 * q 0 ^ 2 + c21 * (q 0 * q 1) + c22 * q 1 ^ 2)
      ((c10 + 2 * c20 * p 0 + c21 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (c11 + c21 * p 0 + 2 * c22 * p 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have hx := hasFDerivAt_fst_fin_two p
  have hy := hasFDerivAt_snd_fin_two p
  have h1 := hasFDerivAt_const_mul_fin_two c10 hx
  have h2 := hasFDerivAt_const_mul_fin_two c11 hy
  have h3 := hasFDerivAt_const_mul_fin_two c20 (hasFDerivAt_pow_fin_two hx 2)
  have h4 := hasFDerivAt_const_mul_fin_two c21 (hasFDerivAt_mul_fin_two hx hy)
  have h5 := hasFDerivAt_const_mul_fin_two c22 (hasFDerivAt_pow_fin_two hy 2)
  have hsum := hasFDerivAt_add_fin_two
    (hasFDerivAt_add_fin_two (hasFDerivAt_add_fin_two (hasFDerivAt_add_fin_two h1 h2) h3) h4) h5
  refine hsum.congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

/-- Total Fréchet derivative of the general quadratic planar vector field `quadField`. -/
theorem hasFDerivAt_quadField (a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (quadField a10 a11 a20 a21 a22 b10 b11 b20 b21 b22)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of
        ![![a10 + 2 * a20 * p 0 + a21 * p 1, a11 + a21 * p 0 + 2 * a22 * p 1],
          ![b10 + 2 * b20 * p 0 + b21 * p 1, b11 + b21 * p 0 + 2 * b22 * p 1]])) p := by
  rw [quadField_def]
  exact hasFDerivAt_planarVecField
    (hasFDerivAt_quadComponent a10 a11 a20 a21 a22 p)
    (hasFDerivAt_quadComponent b10 b11 b20 b21 b22 p)

/-- Characterization of the zero-shear condition `∂_y P = -∂_x Q` for general quadratic planar
vector fields. -/
theorem quadField_zeroShear_iff (a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 : ℝ) :
    (∀ p : EuclideanSpace ℝ (Fin 2),
      partialY (fun q ↦ quadField a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 q 0) p =
        -partialX (fun q ↦ quadField a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 q 1) p) ↔
      b10 = -a11 ∧ b20 = -a21 / 2 ∧ b21 = -2 * a22 := by
  have hpy (p : EuclideanSpace ℝ (Fin 2)) :
      partialY (fun q ↦ quadField a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 q 0) p =
        a11 + a21 * p 0 + 2 * a22 * p 1 :=
    partialY_zero_of_hasFDerivAt (hasFDerivAt_quadField a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 p)
  have hpx (p : EuclideanSpace ℝ (Fin 2)) :
      partialX (fun q ↦ quadField a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 q 1) p =
        b10 + 2 * b20 * p 0 + b21 * p 1 :=
    partialX_one_of_hasFDerivAt (hasFDerivAt_quadField a10 a11 a20 a21 a22 b10 b11 b20 b21 b22 p)
  simp_rw [hpy, hpx]
  constructor
  · intro h
    have h00 := h (planarVec2 0 0)
    have h10 := h (planarVec2 1 0)
    have h01 := h (planarVec2 0 1)
    simp only [planarVec2_zero, planarVec2_one] at h00 h10 h01
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩ p
    ring

private noncomputable def mkPlanarHomogSumTwo (c : Fin 10 → ℝ) : PlanarHomogSumFieldSpace 2 :=
  (fun ⟨k, hk⟩ ↦ match k, hk with
    | 0, hk => False.elim (by simp [Finset.mem_Icc] at hk)
    | 1, _ => c 0 • homogFinTwoBasis 1 0 + c 1 • homogFinTwoBasis 1 1
    | 2, _ => c 2 • homogFinTwoBasis 2 0 + c 3 • homogFinTwoBasis 2 1 +
        c 4 • homogFinTwoBasis 2 2
    | _ + 3, hk => False.elim (by simp [Finset.mem_Icc] at hk),
   fun ⟨k, hk⟩ ↦ match k, hk with
    | 0, hk => False.elim (by simp [Finset.mem_Icc] at hk)
    | 1, _ => c 5 • homogFinTwoBasis 1 0 + c 6 • homogFinTwoBasis 1 1
    | 2, _ => c 7 • homogFinTwoBasis 2 0 + c 8 • homogFinTwoBasis 2 1 +
        c 9 • homogFinTwoBasis 2 2
    | _ + 3, hk => False.elim (by simp [Finset.mem_Icc] at hk))

private noncomputable def toPlanarHomogCoeff (F : PlanarHomogSumFieldSpace 2) : Fin 10 → ℝ
  | 0 => (homogFinTwoBasis 1).repr (F.1 ⟨1, by decide⟩) 0
  | 1 => (homogFinTwoBasis 1).repr (F.1 ⟨1, by decide⟩) 1
  | 2 => (homogFinTwoBasis 2).repr (F.1 ⟨2, by decide⟩) 0
  | 3 => (homogFinTwoBasis 2).repr (F.1 ⟨2, by decide⟩) 1
  | 4 => (homogFinTwoBasis 2).repr (F.1 ⟨2, by decide⟩) 2
  | 5 => (homogFinTwoBasis 1).repr (F.2 ⟨1, by decide⟩) 0
  | 6 => (homogFinTwoBasis 1).repr (F.2 ⟨1, by decide⟩) 1
  | 7 => (homogFinTwoBasis 2).repr (F.2 ⟨2, by decide⟩) 0
  | 8 => (homogFinTwoBasis 2).repr (F.2 ⟨2, by decide⟩) 1
  | 9 => (homogFinTwoBasis 2).repr (F.2 ⟨2, by decide⟩) 2

/-- Canonical coordinate isomorphism between `PlanarHomogSumFieldSpace 2` (`10`-dimensional
homogeneous-sum quadratic planar vector fields) and `Fin 10 → ℝ` matching the parameter ordering of
`quadField` (Eq. (54)). -/
noncomputable def planarHomogSumFieldSpaceTwoEquiv :
    PlanarHomogSumFieldSpace 2 ≃ₗ[ℝ] (Fin 10 → ℝ) where
  toFun := toPlanarHomogCoeff
  map_add' F G := by
    ext i
    fin_cases i <;> simp [toPlanarHomogCoeff, map_add]
  map_smul' r F := by
    ext i
    fin_cases i <;> simp [toPlanarHomogCoeff, map_smul, smul_eq_mul]
  invFun := mkPlanarHomogSumTwo
  left_inv F := by
    refine Prod.ext (funext fun ⟨k, hk⟩ ↦ ?_) (funext fun ⟨k, hk⟩ ↦ ?_)
    · have hk' : k = 1 ∨ k = 2 := by rw [Finset.mem_Icc] at hk; omega
      rcases hk' with rfl | rfl
      · dsimp only [mkPlanarHomogSumTwo, toPlanarHomogCoeff]
        have hs := (homogFinTwoBasis 1).sum_repr (F.1 ⟨1, hk⟩)
        rw [Fin.sum_univ_two] at hs
        exact hs
      · dsimp only [mkPlanarHomogSumTwo, toPlanarHomogCoeff]
        have hs := (homogFinTwoBasis 2).sum_repr (F.1 ⟨2, hk⟩)
        rw [Fin.sum_univ_three] at hs
        exact hs
    · have hk' : k = 1 ∨ k = 2 := by rw [Finset.mem_Icc] at hk; omega
      rcases hk' with rfl | rfl
      · dsimp only [mkPlanarHomogSumTwo, toPlanarHomogCoeff]
        have hs := (homogFinTwoBasis 1).sum_repr (F.2 ⟨1, hk⟩)
        rw [Fin.sum_univ_two] at hs
        exact hs
      · dsimp only [mkPlanarHomogSumTwo, toPlanarHomogCoeff]
        have hs := (homogFinTwoBasis 2).sum_repr (F.2 ⟨2, hk⟩)
        rw [Fin.sum_univ_three] at hs
        exact hs
  right_inv c := by
    ext i
    fin_cases i <;>
      simp [toPlanarHomogCoeff, mkPlanarHomogSumTwo, map_add, map_smul]

theorem evalPlanarHomogSumField_planarHomogSumFieldSpaceTwoEquiv_symm (c : Fin 10 → ℝ) :
    evalPlanarHomogSumField 2 (planarHomogSumFieldSpaceTwoEquiv.symm c) =
      quadField (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) := by
  have hIcc : (Finset.univ : Finset (Finset.Icc 1 2)) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  ext p i
  have h0 : evalPlanarHomogSumField 2 (planarHomogSumFieldSpaceTwoEquiv.symm c) p 0 =
      quadField (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) p 0 := by
    rw [evalPlanarHomogSumField_apply_zero, hIcc,
      Finset.sum_pair (by decide : (⟨1, by decide⟩ : Finset.Icc 1 2) ≠ ⟨2, by decide⟩)]
    change MvPolynomial.eval ![p 0, p 1]
          ((mkPlanarHomogSumTwo c).1 ⟨1, by decide⟩ : MvPolynomial (Fin 2) ℝ) +
        MvPolynomial.eval ![p 0, p 1]
          ((mkPlanarHomogSumTwo c).1 ⟨2, by decide⟩ : MvPolynomial (Fin 2) ℝ) = _
    simp [mkPlanarHomogSumTwo, MvPolynomial.smul_eval]
    ring
  have h1 : evalPlanarHomogSumField 2 (planarHomogSumFieldSpaceTwoEquiv.symm c) p 1 =
      quadField (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) p 1 := by
    rw [evalPlanarHomogSumField_apply_one, hIcc,
      Finset.sum_pair (by decide : (⟨1, by decide⟩ : Finset.Icc 1 2) ≠ ⟨2, by decide⟩)]
    change MvPolynomial.eval ![p 0, p 1]
          ((mkPlanarHomogSumTwo c).2 ⟨1, by decide⟩ : MvPolynomial (Fin 2) ℝ) +
        MvPolynomial.eval ![p 0, p 1]
          ((mkPlanarHomogSumTwo c).2 ⟨2, by decide⟩ : MvPolynomial (Fin 2) ℝ) = _
    simp [mkPlanarHomogSumTwo, MvPolynomial.smul_eval]
    ring
  fin_cases i <;> assumption

theorem evalPlanarHomogSumField_eq_quadField (F : PlanarHomogSumFieldSpace 2) :
    let c := planarHomogSumFieldSpaceTwoEquiv F
    evalPlanarHomogSumField 2 F =
      quadField (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) := by
  dsimp only
  simpa only [LinearEquiv.symm_apply_apply] using
    evalPlanarHomogSumField_planarHomogSumFieldSpaceTwoEquiv_symm
      (planarHomogSumFieldSpaceTwoEquiv F)

private noncomputable def comapSubmoduleEquiv {A B : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (e : A ≃ₗ[ℝ] B) (S : Submodule ℝ B) : S.comap e.toLinearMap ≃ₗ[ℝ] S where
  toFun x := ⟨e x.1, x.2⟩
  map_add' _ _ := Subtype.ext (e.map_add _ _)
  map_smul' _ _ := Subtype.ext (e.map_smul _ _)
  invFun y := ⟨e.symm y.1, by simp [Submodule.mem_comap]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

/-- The `7`-dimensional zero-shear subspace of `10`-parameter quadratic coefficient vectors. -/
noncomputable def zeroShearQuadSubmodule : Submodule ℝ (Fin 10 → ℝ) where
  carrier := {c | c 5 = -c 1 ∧ c 7 = -c 3 / 2 ∧ c 8 = -2 * c 4}
  zero_mem' := by simp
  add_mem' := fun ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩ ↦
    ⟨by simp [ha1, hb1]; ring, by simp [ha2, hb2]; ring, by simp [ha3, hb3]; ring⟩
  smul_mem' := fun r _ ⟨h1, h2, h3⟩ ↦
    ⟨by simp [h1], by simp [h2]; ring, by simp [h3]; ring⟩

@[simp]
theorem mem_zeroShearQuadSubmodule_iff (c : Fin 10 → ℝ) :
    c ∈ zeroShearQuadSubmodule ↔ c 5 = -c 1 ∧ c 7 = -c 3 / 2 ∧ c 8 = -2 * c 4 := Iff.rfl

/-- The zero-shear subspace of `10`-parameter quadratic coefficients has dimension `7`. -/
theorem finrank_zeroShearQuadSubmodule :
    Module.finrank ℝ zeroShearQuadSubmodule = 7 := by
  let e : zeroShearQuadSubmodule ≃ₗ[ℝ] (Fin 7 → ℝ) :=
    { toFun := fun c ↦ ![c.1 0, c.1 1, c.1 2, c.1 3, c.1 4, c.1 6, c.1 9]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> rfl
      invFun := fun v ↦ ⟨![v 0, v 1, v 2, v 3, v 4, -v 1, v 5, -v 3 / 2, -2 * v 4, v 6],
        ⟨by simp, by simp, by simp⟩⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        rw [mem_zeroShearQuadSubmodule_iff] at hc
        ext i; fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- The `7`-dimensional zero-shear subspace inside `PlanarHomogSumFieldSpace 2`. -/
noncomputable def zeroShearPlanarQuadSubmodule : Submodule ℝ (PlanarHomogSumFieldSpace 2) :=
  zeroShearQuadSubmodule.comap planarHomogSumFieldSpaceTwoEquiv.toLinearMap

@[simp]
theorem mem_zeroShearPlanarQuadSubmodule_iff (F : PlanarHomogSumFieldSpace 2) :
    F ∈ zeroShearPlanarQuadSubmodule ↔
      planarHomogSumFieldSpaceTwoEquiv F ∈ zeroShearQuadSubmodule := Iff.rfl

theorem finrank_zeroShearPlanarQuadSubmodule :
    Module.finrank ℝ zeroShearPlanarQuadSubmodule = 7 := by
  rw [zeroShearPlanarQuadSubmodule,
    (comapSubmoduleEquiv planarHomogSumFieldSpaceTwoEquiv zeroShearQuadSubmodule).finrank_eq,
    finrank_zeroShearQuadSubmodule]

/-- Characterization of `HasZeroShear` for quadratic planar polynomial vector fields in
`PlanarHomogSumFieldSpace 2`. -/
theorem hasZeroShear_evalPlanarHomogSumField_iff (F : PlanarHomogSumFieldSpace 2) :
    HasZeroShear (evalPlanarHomogSumField 2 F) Set.univ ↔
      F ∈ zeroShearPlanarQuadSubmodule := by
  rw [evalPlanarHomogSumField_eq_quadField F, hasZeroShear_iff,
    mem_zeroShearPlanarQuadSubmodule_iff, mem_zeroShearQuadSubmodule_iff]
  simpa only [Set.mem_univ, forall_const] using
    quadField_zeroShear_iff _ _ _ _ _ _ _ _ _ _

/-- The `7`-parameter zero-shear quadratic planar vector field. -/
noncomputable def quadZeroShearField (a10 a11 a20 a21 a22 b11 b22 : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  quadField a10 a11 a20 a21 a22 (-a11) b11 (-a21 / 2) (-2 * a22) b22

theorem evalPlanarHomogSumField_mem_zeroShear {c : Fin 10 → ℝ}
    (hc : c ∈ zeroShearQuadSubmodule) :
    evalPlanarHomogSumField 2 (planarHomogSumFieldSpaceTwoEquiv.symm c) =
      quadZeroShearField (c 0) (c 1) (c 2) (c 3) (c 4) (c 6) (c 9) := by
  rw [mem_zeroShearQuadSubmodule_iff] at hc
  rw [evalPlanarHomogSumField_planarHomogSumFieldSpaceTwoEquiv_symm, quadZeroShearField,
    hc.1, hc.2.1, hc.2.2]

theorem quadZeroShearField_def (a10 a11 a20 a21 a22 b11 b22 : ℝ) :
    quadZeroShearField a10 a11 a20 a21 a22 b11 b22 =
      quadField a10 a11 a20 a21 a22 (-a11) b11 (-a21 / 2) (-2 * a22) b22 := by rfl

@[simp]
theorem quadZeroShearField_apply_zero (a10 a11 a20 a21 a22 b11 b22 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    quadZeroShearField a10 a11 a20 a21 a22 b11 b22 p 0 =
      a10 * p 0 + a11 * p 1 + a20 * p 0 ^ 2 + a21 * (p 0 * p 1) + a22 * p 1 ^ 2 := by
  rw [quadZeroShearField_def, quadField_apply_zero]

@[simp]
theorem quadZeroShearField_apply_one (a10 a11 a20 a21 a22 b11 b22 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    quadZeroShearField a10 a11 a20 a21 a22 b11 b22 p 1 =
      (-a11) * p 0 + b11 * p 1 + (-a21 / 2) * p 0 ^ 2 +
        (-2 * a22) * (p 0 * p 1) + b22 * p 1 ^ 2 := by
  rw [quadZeroShearField_def, quadField_apply_one]

theorem quadZeroShearField_zeroShear (a10 a11 a20 a21 a22 b11 b22 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialY (fun q ↦ quadZeroShearField a10 a11 a20 a21 a22 b11 b22 q 0) p =
      -partialX (fun q ↦ quadZeroShearField a10 a11 a20 a21 a22 b11 b22 q 1) p := by
  rw [quadZeroShearField_def]
  exact (quadField_zeroShear_iff a10 a11 a20 a21 a22 (-a11) b11 (-a21 / 2) (-2 * a22) b22).mpr
    ⟨rfl, rfl, rfl⟩ p

theorem partialX_quadZeroShearField_zero (a10 a11 a20 a21 a22 b11 b22 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialX (fun q ↦ quadZeroShearField a10 a11 a20 a21 a22 b11 b22 q 0) p =
      a10 + 2 * a20 * p 0 + a21 * p 1 := by
  rw [quadZeroShearField_def]
  exact partialX_zero_of_hasFDerivAt
    (hasFDerivAt_quadField a10 a11 a20 a21 a22 (-a11) b11 (-a21 / 2) (-2 * a22) b22 p)

private lemma hasFDerivAt_linear_fin_two (c0 cx cy : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ c0 + cx * q 0 + cy * q 1)
      (cx • EuclideanSpace.proj (𝕜 := ℝ) 0 + cy • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have h := hasFDerivAt_add_fin_two
    (hasFDerivAt_add_fin_two (hasFDerivAt_const_fin_two c0 p)
      (hasFDerivAt_const_mul_fin_two cx (hasFDerivAt_fst_fin_two p)))
    (hasFDerivAt_const_mul_fin_two cy (hasFDerivAt_snd_fin_two p))
  simpa using h

/-- Explicit Koopman PDE residual for `s_2(x, y) = a10 + 2 a20 x + a21 y` under the zero-shear
quadratic field `quadZeroShearField`. -/
theorem koopmanGenOp_quadZeroShearField_s2_sub (a10 a11 a20 a21 a22 b11 b22 lam : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    koopmanGenOp (quadZeroShearField a10 a11 a20 a21 a22 b11 b22)
        (fun q ↦ a10 + 2 * a20 * q 0 + a21 * q 1) p -
        lam * (a10 + 2 * a20 * p 0 + a21 * p 1) =
      (2 * a20 ^ 2 - a21 ^ 2 / 2) * p 0 ^ 2 +
        (2 * a20 * a21 - 2 * a21 * a22) * (p 0 * p 1) +
        (2 * a20 * a22 + a21 * b22) * p 1 ^ 2 +
        (2 * a20 * a10 - a11 * a21 - 2 * lam * a20) * p 0 +
        (2 * a20 * a11 + a21 * b11 - lam * a21) * p 1 - lam * a10 := by
  rw [koopmanGenOp_fin_two_of_hasFDerivAt (hasFDerivAt_linear_fin_two a10 (2 * a20) a21 p)]
  simp only [quadZeroShearField_apply_zero, quadZeroShearField_apply_one]
  ring

/-- Vanishing of the second-order homogeneous part in the zero-shear quadratic Koopman PDE is
equivalent to the vanishing of all three quadratic monomial coefficients. -/
theorem quadZeroShear_secondOrder_vanish_iff (a20 a21 a22 b22 : ℝ) :
    (∀ x y : ℝ,
      (2 * a20 ^ 2 - a21 ^ 2 / 2) * x ^ 2 +
        (2 * a20 * a21 - 2 * a21 * a22) * (x * y) +
        (2 * a20 * a22 + a21 * b22) * y ^ 2 = 0) ↔
      2 * a20 ^ 2 - a21 ^ 2 / 2 = 0 ∧
        2 * a20 * a21 - 2 * a21 * a22 = 0 ∧
        2 * a20 * a22 + a21 * b22 = 0 := by
  constructor
  · intro h
    have h10 := h 1 0
    have h01 := h 0 1
    have h11 := h 1 1
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩ x y
    rw [h1, h2, h3]
    ring

/-- Full coefficient equivalence for `s_2 = ∂_x P` to satisfy the Koopman eigenfunction PDE
everywhere on `ℝ²` for `quadZeroShearField`. -/
theorem isKoopmanPDE_quadZeroShearField_s2_iff (a10 a11 a20 a21 a22 b11 b22 lam : ℝ) :
    IsKoopmanPDE (quadZeroShearField a10 a11 a20 a21 a22 b11 b22) Set.univ lam
        (fun q ↦ a10 + 2 * a20 * q 0 + a21 * q 1) ↔
      lam * a10 = 0 ∧
        2 * a20 * a10 - a11 * a21 - 2 * lam * a20 = 0 ∧
        2 * a20 * a11 + a21 * b11 - lam * a21 = 0 ∧
        2 * a20 ^ 2 - a21 ^ 2 / 2 = 0 ∧
        2 * a20 * a21 - 2 * a21 * a22 = 0 ∧
        2 * a20 * a22 + a21 * b22 = 0 := by
  rw [isKoopmanPDE_iff]
  have hres (x y : ℝ) :
      koopmanGenOp (quadZeroShearField a10 a11 a20 a21 a22 b11 b22)
          (fun q ↦ a10 + 2 * a20 * q 0 + a21 * q 1) (planarVec2 x y) -
          lam * (a10 + 2 * a20 * x + a21 * y) =
        (2 * a20 ^ 2 - a21 ^ 2 / 2) * x ^ 2 +
          (2 * a20 * a21 - 2 * a21 * a22) * (x * y) +
          (2 * a20 * a22 + a21 * b22) * y ^ 2 +
          (2 * a20 * a10 - a11 * a21 - 2 * lam * a20) * x +
          (2 * a20 * a11 + a21 * b11 - lam * a21) * y - lam * a10 := by
    simpa [planarVec2_zero, planarVec2_one] using
      koopmanGenOp_quadZeroShearField_s2_sub a10 a11 a20 a21 a22 b11 b22 lam (planarVec2 x y)
  constructor
  · intro hpde
    have hz (x y : ℝ) :
        (2 * a20 ^ 2 - a21 ^ 2 / 2) * x ^ 2 +
          (2 * a20 * a21 - 2 * a21 * a22) * (x * y) +
          (2 * a20 * a22 + a21 * b22) * y ^ 2 +
          (2 * a20 * a10 - a11 * a21 - 2 * lam * a20) * x +
          (2 * a20 * a11 + a21 * b11 - lam * a21) * y - lam * a10 = 0 := by
      rw [← hres x y, sub_eq_zero]
      simpa [planarVec2_zero, planarVec2_one] using hpde (planarVec2 x y) (Set.mem_univ _)
    have h00 := hz 0 0
    have h10 := hz 1 0
    have hm10 := hz (-1) 0
    have h01 := hz 0 1
    have h0m1 := hz 0 (-1)
    have h11 := hz 1 1
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hc, hl1, hl2, hq1, hq2, hq3⟩ p _
    rw [← sub_eq_zero, koopmanGenOp_quadZeroShearField_s2_sub, hc, hl1, hl2, hq1, hq2, hq3]
    ring

/-- The algebraic branch `a21 = 2 * a20`, `a22 = a20`, `b22 = -a20` solves all three
second-order cancellation conditions identically in `a20`. -/
theorem quadZeroShear_branch_solves_secondOrder (a20 : ℝ) :
    2 * a20 ^ 2 - (2 * a20) ^ 2 / 2 = 0 ∧
      2 * a20 * (2 * a20) - 2 * (2 * a20) * a20 = 0 ∧
      2 * a20 * a20 + (2 * a20) * (-a20) = 0 := by
  refine ⟨by ring, by ring, by ring⟩

/-- Under the quadratic branch `(a21, a22, b22) = (2*a20, a20, -a20)`, the Koopman PDE for `s_2`
reduces to the three constant and linear coefficient equations. -/
theorem isKoopmanPDE_quadZeroShearField_branch_iff (a10 a11 a20 b11 lam : ℝ) :
    IsKoopmanPDE (quadZeroShearField a10 a11 a20 (2 * a20) a20 b11 (-a20)) Set.univ lam
        (fun q ↦ a10 + 2 * a20 * q 0 + (2 * a20) * q 1) ↔
      0 = lam * a10 ∧
        (∀ x : ℝ, 2 * a20 * (a10 - a11) * x = lam * 2 * a20 * x) ∧
        (∀ y : ℝ, 2 * a20 * (a11 + b11) * y = lam * 2 * a20 * y) := by
  rw [isKoopmanPDE_quadZeroShearField_s2_iff]
  have hbr := quadZeroShear_branch_solves_secondOrder a20
  simp only [hbr, and_true]
  constructor
  · rintro ⟨hc, hl1, hl2⟩
    refine ⟨hc.symm, fun x ↦ ?_, fun y ↦ ?_⟩
    · have : 2 * a20 * (a10 - a11) - lam * 2 * a20 = 0 := by linarith
      calc 2 * a20 * (a10 - a11) * x =
            (2 * a20 * (a10 - a11) - lam * 2 * a20) * x + lam * 2 * a20 * x := by ring
        _ = lam * 2 * a20 * x := by rw [this, zero_mul, zero_add]
    · have : 2 * a20 * (a11 + b11) - lam * 2 * a20 = 0 := by linarith
      calc 2 * a20 * (a11 + b11) * y =
            (2 * a20 * (a11 + b11) - lam * 2 * a20) * y + lam * 2 * a20 * y := by ring
        _ = lam * 2 * a20 * y := by rw [this, zero_mul, zero_add]
  · rintro ⟨hc, hx, hy⟩
    have hx1 := hx 1
    have hy1 := hy 1
    refine ⟨hc.symm, by linarith, by linarith⟩

/-- The linear parameter choice `(a10, a11, b11) = (0, -lam, 2 * lam)` solves the constant and
linear equations unconditionally, and is the unique solution whenever `lam ≠ 0` and `a20 ≠ 0`. -/
theorem quadZeroShear_linear_sol_eq (a10 a11 a20 b11 lam : ℝ) :
    (a10 = 0 ∧ a11 = -lam ∧ b11 = 2 * lam →
      0 = lam * a10 ∧
        2 * a20 * (a10 - a11) = lam * 2 * a20 ∧
        2 * a20 * (a11 + b11) = lam * 2 * a20) ∧
    (lam ≠ 0 → a20 ≠ 0 →
      (0 = lam * a10 ∧
        2 * a20 * (a10 - a11) = lam * 2 * a20 ∧
        2 * a20 * (a11 + b11) = lam * 2 * a20 ↔
        a10 = 0 ∧ a11 = -lam ∧ b11 = 2 * lam)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by ring, by ring, by ring⟩
  · intro hlam ha20
    constructor
    · rintro ⟨hc, hx, hy⟩
      have ha10 : a10 = 0 := (mul_eq_zero.mp hc.symm).resolve_left hlam
      subst ha10
      have hx' : (2 * a20) * (-a11 - lam) = 0 := by linarith
      have ha11 : a11 = -lam := by
        have h := (mul_eq_zero.mp hx').resolve_left (mul_ne_zero two_ne_zero ha20)
        linarith
      subst ha11
      have hy' : (2 * a20) * (-lam + b11 - lam) = 0 := by linarith
      have hb11 : b11 = 2 * lam := by
        have h := (mul_eq_zero.mp hy').resolve_left (mul_ne_zero two_ne_zero ha20)
        linarith
      exact ⟨rfl, rfl, hb11⟩
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨by ring, by ring, by ring⟩

/-- The `4`-dimensional quadratic branch subspace `(a21, a22, b22) = (2*a20, a20, -a20)` nested
inside `zeroShearQuadSubmodule` in `Fin 10 → ℝ` (Eq. (60)). -/
def quadBranchSubmodule : Submodule ℝ (Fin 10 → ℝ) where
  carrier := {c | c ∈ zeroShearQuadSubmodule ∧ c 3 = 2 * c 2 ∧ c 4 = c 2 ∧ c 9 = -c 2}
  zero_mem' := ⟨zeroShearQuadSubmodule.zero_mem, by simp⟩
  add_mem' := fun ⟨ha0, ha1, ha2, ha3⟩ ⟨hb0, hb1, hb2, hb3⟩ ↦
    ⟨zeroShearQuadSubmodule.add_mem ha0 hb0,
      by simp [ha1, hb1]; ring, by simp [ha2, hb2], by simp [ha3, hb3]; ring⟩
  smul_mem' := fun r _ ⟨h0, h1, h2, h3⟩ ↦
    ⟨zeroShearQuadSubmodule.smul_mem r h0, by simp [h1]; ring, by simp [h2], by simp [h3]⟩

@[simp]
theorem mem_quadBranchSubmodule_iff (c : Fin 10 → ℝ) :
    c ∈ quadBranchSubmodule ↔
      c ∈ zeroShearQuadSubmodule ∧ c 3 = 2 * c 2 ∧ c 4 = c 2 ∧ c 9 = -c 2 := Iff.rfl

theorem quadBranchSubmodule_le_zeroShearQuadSubmodule :
    quadBranchSubmodule ≤ zeroShearQuadSubmodule := fun _ hc ↦ hc.1

theorem finrank_quadBranchSubmodule :
    Module.finrank ℝ quadBranchSubmodule = 4 := by
  let e : quadBranchSubmodule ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun c ↦ ![c.1 0, c.1 1, c.1 2, c.1 6]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> rfl
      invFun := fun v ↦ ⟨![v 0, v 1, v 2, 2 * v 2, v 2, -v 1, v 3, -v 2, -2 * v 2, -v 2],
        ⟨⟨by simp, by simp; ring, by simp⟩, by simp, by simp, by simp⟩⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        rcases hc with ⟨⟨h5, h7, h8⟩, h3, h4, h9⟩
        ext i; fin_cases i
        · rfl
        · rfl
        · rfl
        · exact h3.symm
        · exact h4.symm
        · exact h5.symm
        · rfl
        · simp [h7, h3]; ring
        · simp [h8, h4]
        · exact h9.symm
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- The `4`-dimensional quadratic branch subspace inside `PlanarHomogSumFieldSpace 2`. -/
noncomputable def branchPlanarQuadSubmodule : Submodule ℝ (PlanarHomogSumFieldSpace 2) :=
  quadBranchSubmodule.comap planarHomogSumFieldSpaceTwoEquiv.toLinearMap

@[simp]
theorem mem_branchPlanarQuadSubmodule_iff (F : PlanarHomogSumFieldSpace 2) :
    F ∈ branchPlanarQuadSubmodule ↔
      planarHomogSumFieldSpaceTwoEquiv F ∈ quadBranchSubmodule := Iff.rfl

theorem branchPlanarQuadSubmodule_le_zeroShearPlanarQuadSubmodule :
    branchPlanarQuadSubmodule ≤ zeroShearPlanarQuadSubmodule :=
  Submodule.comap_mono quadBranchSubmodule_le_zeroShearQuadSubmodule

theorem finrank_branchPlanarQuadSubmodule :
    Module.finrank ℝ branchPlanarQuadSubmodule = 4 := by
  rw [branchPlanarQuadSubmodule,
    (comapSubmoduleEquiv planarHomogSumFieldSpaceTwoEquiv quadBranchSubmodule).finrank_eq,
    finrank_quadBranchSubmodule]

/-- Every element of `branchPlanarQuadSubmodule` satisfies the second-order Koopman PDE
cancellation equations, and its `s_2` Koopman PDE reduces to the linear/constant system. -/
theorem branchPlanarQuadSubmodule_pde_iff {F : PlanarHomogSumFieldSpace 2}
    (hF : F ∈ branchPlanarQuadSubmodule) (lam : ℝ) :
    let c := planarHomogSumFieldSpaceTwoEquiv F
    (2 * c 2 ^ 2 - c 3 ^ 2 / 2 = 0 ∧
      2 * c 2 * c 3 - 2 * c 3 * c 4 = 0 ∧
      2 * c 2 * c 4 + c 3 * c 9 = 0) ∧
    (IsKoopmanPDE (evalPlanarHomogSumField 2 F) Set.univ lam
        (fun q ↦ c 0 + 2 * c 2 * q 0 + c 3 * q 1) ↔
      0 = lam * c 0 ∧
        (∀ x : ℝ, 2 * c 2 * (c 0 - c 1) * x = lam * 2 * c 2 * x) ∧
        (∀ y : ℝ, 2 * c 2 * (c 1 + c 6) * y = lam * 2 * c 2 * y)) := by
  rw [mem_branchPlanarQuadSubmodule_iff, mem_quadBranchSubmodule_iff] at hF
  rcases hF with ⟨hzs, h3, h4, h9⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [h3, h4, h9]; exact quadZeroShear_branch_solves_secondOrder _
  · have heval : evalPlanarHomogSumField 2 F =
        quadZeroShearField (planarHomogSumFieldSpaceTwoEquiv F 0)
          (planarHomogSumFieldSpaceTwoEquiv F 1) (planarHomogSumFieldSpaceTwoEquiv F 2)
          (2 * planarHomogSumFieldSpaceTwoEquiv F 2) (planarHomogSumFieldSpaceTwoEquiv F 2)
          (planarHomogSumFieldSpaceTwoEquiv F 6) (-planarHomogSumFieldSpaceTwoEquiv F 2) := by
      have hs := evalPlanarHomogSumField_mem_zeroShear hzs
      rw [LinearEquiv.symm_apply_apply] at hs
      rw [hs, h3, h4, h9]
    rw [heval, h3]
    exact isKoopmanPDE_quadZeroShearField_branch_iff _ _ _ _ lam

/-- The `2`-parameter quadratic family subspace `(a10 = 0, b11 = -2 * a11)` nested inside
`quadBranchSubmodule` in `Fin 10 → ℝ` (Eq. (62)). -/
def quadFamilySubmodule : Submodule ℝ (Fin 10 → ℝ) where
  carrier := {c | c ∈ quadBranchSubmodule ∧ c 0 = 0 ∧ c 6 = -2 * c 1}
  zero_mem' := ⟨quadBranchSubmodule.zero_mem, by simp⟩
  add_mem' := fun ⟨ha0, ha1, ha2⟩ ⟨hb0, hb1, hb2⟩ ↦
    ⟨quadBranchSubmodule.add_mem ha0 hb0, by simp [ha1, hb1], by simp [ha2, hb2]; ring⟩
  smul_mem' := fun r _ ⟨h0, h1, h2⟩ ↦
    ⟨quadBranchSubmodule.smul_mem r h0, by simp [h1], by simp [h2]; ring⟩

@[simp]
theorem mem_quadFamilySubmodule_iff (c : Fin 10 → ℝ) :
    c ∈ quadFamilySubmodule ↔ c ∈ quadBranchSubmodule ∧ c 0 = 0 ∧ c 6 = -2 * c 1 := Iff.rfl

theorem quadFamilySubmodule_le_quadBranchSubmodule :
    quadFamilySubmodule ≤ quadBranchSubmodule := fun _ hc ↦ hc.1

theorem finrank_quadFamilySubmodule :
    Module.finrank ℝ quadFamilySubmodule = 2 := by
  let e : quadFamilySubmodule ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun c ↦ ![c.1 1, c.1 2]
      map_add' := fun a b ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun r a ↦ by ext i; fin_cases i <;> rfl
      invFun := fun v ↦ ⟨![0, v 0, v 1, 2 * v 1, v 1, -v 0, -2 * v 0, -v 1, -2 * v 1, -v 1],
        ⟨⟨⟨by simp, by simp; ring, by simp⟩, by simp, by simp, by simp⟩,
          by simp, by simp⟩⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        rcases hc with ⟨⟨⟨h5, h7, h8⟩, h3, h4, h9⟩, h0, h6⟩
        ext i; fin_cases i
        · exact h0.symm
        · rfl
        · rfl
        · exact h3.symm
        · exact h4.symm
        · exact h5.symm
        · exact h6.symm
        · simp [h7, h3]; ring
        · simp [h8, h4]
        · exact h9.symm
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- The `2`-parameter quadratic family subspace inside `PlanarHomogSumFieldSpace 2`. -/
noncomputable def familyPlanarQuadSubmodule : Submodule ℝ (PlanarHomogSumFieldSpace 2) :=
  quadFamilySubmodule.comap planarHomogSumFieldSpaceTwoEquiv.toLinearMap

@[simp]
theorem mem_familyPlanarQuadSubmodule_iff (F : PlanarHomogSumFieldSpace 2) :
    F ∈ familyPlanarQuadSubmodule ↔
      planarHomogSumFieldSpaceTwoEquiv F ∈ quadFamilySubmodule := Iff.rfl

theorem familyPlanarQuadSubmodule_le_branchPlanarQuadSubmodule :
    familyPlanarQuadSubmodule ≤ branchPlanarQuadSubmodule :=
  Submodule.comap_mono quadFamilySubmodule_le_quadBranchSubmodule

theorem finrank_familyPlanarQuadSubmodule :
    Module.finrank ℝ familyPlanarQuadSubmodule = 2 := by
  rw [familyPlanarQuadSubmodule,
    (comapSubmoduleEquiv planarHomogSumFieldSpaceTwoEquiv quadFamilySubmodule).finrank_eq,
    finrank_quadFamilySubmodule]

private def mkQuadFamilyCoeff (lam a20 : ℝ) : Fin 10 → ℝ
  | 0 => 0
  | 1 => -lam
  | 2 => a20
  | 3 => 2 * a20
  | 4 => a20
  | 5 => lam
  | 6 => 2 * lam
  | 7 => -a20
  | 8 => -2 * a20
  | 9 => -a20

/-- Canonical ℝ-linear equivalence `(ℝ × ℝ) ≃ₗ[ℝ] quadFamilySubmodule` matching parameters
`(lam, a20)` of Eq. (64). -/
noncomputable def quadFamilyLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] quadFamilySubmodule where
  toFun p := ⟨mkQuadFamilyCoeff p.1 p.2,
    ⟨⟨⟨by dsimp [mkQuadFamilyCoeff]; ring, by dsimp [mkQuadFamilyCoeff]; ring, rfl⟩,
      rfl, rfl, rfl⟩,
      rfl, by dsimp [mkQuadFamilyCoeff]; ring⟩⟩
  map_add' p q := by
    ext i
    simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    fin_cases i <;> dsimp [mkQuadFamilyCoeff] <;> ring
  map_smul' r p := by
    ext i
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Prod.smul_fst, Prod.smul_snd]
    fin_cases i <;> dsimp [mkQuadFamilyCoeff] <;> ring
  invFun c := (-c.1 1, c.1 2)
  left_inv p := Prod.ext (by dsimp [mkQuadFamilyCoeff]; ring) rfl
  right_inv c := by
    rcases c with ⟨c, ⟨⟨⟨h5, h7, h8⟩, h3, h4, h9⟩, h0, h6⟩⟩
    ext i; fin_cases i <;>
      simp [mkQuadFamilyCoeff, h0, h3, h4, h5, h6, h7, h8, h9]; ring

/-- Canonical ℝ-linear equivalence `(ℝ × ℝ) ≃ₗ[ℝ] familyPlanarQuadSubmodule` inside
`PlanarHomogSumFieldSpace 2`. -/
noncomputable def planarQuadFamilyLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] familyPlanarQuadSubmodule :=
  quadFamilyLinearEquiv.trans
    (comapSubmoduleEquiv planarHomogSumFieldSpaceTwoEquiv quadFamilySubmodule).symm

@[simp]
theorem planarHomogSumFieldSpaceTwoEquiv_planarQuadFamilyLinearEquiv (lam a20 : ℝ) :
    planarHomogSumFieldSpaceTwoEquiv
        (planarQuadFamilyLinearEquiv (lam, a20) : PlanarHomogSumFieldSpace 2) =
      (quadFamilyLinearEquiv (lam, a20) : Fin 10 → ℝ) :=
  planarHomogSumFieldSpaceTwoEquiv.apply_symm_apply _

/-- The `2`-parameter quadratic planar vector field `P(x, y) = -lam * y + a20 * (x + y)^2`,
`Q(x, y) = lam * x + 2 * lam * y - a20 * (x + y)^2`. -/
def quadFamilyField (lam a20 : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  planarVecField
    (fun x y ↦ -lam * y + a20 * (x + y) ^ 2)
    (fun x y ↦ lam * x + 2 * lam * y - a20 * (x + y) ^ 2)

theorem evalPlanarHomogSumField_quadFamilyLinearEquiv (lam a20 : ℝ) :
    evalPlanarHomogSumField 2
        (planarQuadFamilyLinearEquiv (lam, a20) : PlanarHomogSumFieldSpace 2) =
      quadFamilyField lam a20 := by
  rw [evalPlanarHomogSumField_eq_quadField,
    planarHomogSumFieldSpaceTwoEquiv_planarQuadFamilyLinearEquiv]
  ext p i
  fin_cases i <;>
    simp [quadFamilyLinearEquiv, mkQuadFamilyCoeff, quadField, quadFamilyField] <;> ring

theorem evalPlanarHomogSumField_eq_quadFamilyField_of_mem {F : PlanarHomogSumFieldSpace 2}
    (hF : F ∈ familyPlanarQuadSubmodule) :
    evalPlanarHomogSumField 2 F =
      quadFamilyField (-(planarHomogSumFieldSpaceTwoEquiv F 1))
        (planarHomogSumFieldSpaceTwoEquiv F 2) := by
  have heq : F = (planarQuadFamilyLinearEquiv
      (-(planarHomogSumFieldSpaceTwoEquiv F 1), planarHomogSumFieldSpaceTwoEquiv F 2) :
        PlanarHomogSumFieldSpace 2) := by
    have hr := congrArg Subtype.val (planarQuadFamilyLinearEquiv.apply_symm_apply ⟨F, hF⟩)
    exact hr.symm
  conv_lhs => rw [heq]
  exact evalPlanarHomogSumField_quadFamilyLinearEquiv _ _

theorem isKoopmanPDE_branchPlanarQuadSubmodule_iff {F : PlanarHomogSumFieldSpace 2}
    (hF : F ∈ branchPlanarQuadSubmodule) {lam : ℝ} (hlam : lam ≠ 0)
    (ha20 : planarHomogSumFieldSpaceTwoEquiv F 2 ≠ 0) :
    let c := planarHomogSumFieldSpaceTwoEquiv F
    IsKoopmanPDE (evalPlanarHomogSumField 2 F) Set.univ lam
        (fun q ↦ c 0 + 2 * c 2 * q 0 + c 3 * q 1) ↔
      F = (planarQuadFamilyLinearEquiv (lam, c 2) : PlanarHomogSumFieldSpace 2) := by
  dsimp only
  rw [(branchPlanarQuadSubmodule_pde_iff hF lam).2]
  set c := planarHomogSumFieldSpaceTwoEquiv F
  have hlin : (0 = lam * c 0 ∧
      (∀ x : ℝ, 2 * c 2 * (c 0 - c 1) * x = lam * 2 * c 2 * x) ∧
      (∀ y : ℝ, 2 * c 2 * (c 1 + c 6) * y = lam * 2 * c 2 * y)) ↔
      c 0 = 0 ∧ c 1 = -lam ∧ c 6 = 2 * lam := by
    constructor
    · rintro ⟨hc0, hx, hy⟩
      exact ((quadZeroShear_linear_sol_eq (c 0) (c 1) (c 2) (c 6) lam).2 hlam ha20).mp
        ⟨hc0, by simpa only [mul_one] using hx 1, by simpa only [mul_one] using hy 1⟩
    · rintro ⟨h0, h1, h6⟩
      have hs := (quadZeroShear_linear_sol_eq (c 0) (c 1) (c 2) (c 6) lam).1 ⟨h0, h1, h6⟩
      exact ⟨hs.1, fun x ↦ by linear_combination x * hs.2.1,
        fun y ↦ by linear_combination y * hs.2.2⟩
  rw [hlin]
  constructor
  · rintro ⟨h0, h1, h6⟩
    apply planarHomogSumFieldSpaceTwoEquiv.injective
    rcases mem_branchPlanarQuadSubmodule_iff F |>.mp hF with ⟨⟨h5, h7, h8⟩, h3, h4, h9⟩
    dsimp only [c] at h0 h1 h6 ⊢
    rw [planarHomogSumFieldSpaceTwoEquiv_planarQuadFamilyLinearEquiv]
    ext i; fin_cases i <;>
      simp [quadFamilyLinearEquiv, mkQuadFamilyCoeff, h0, h1, h3, h4, h5, h6, h7, h8, h9]; ring
  · intro hFeq
    have hceq := congrArg planarHomogSumFieldSpaceTwoEquiv hFeq
    rw [planarHomogSumFieldSpaceTwoEquiv_planarQuadFamilyLinearEquiv] at hceq
    have h0 : c 0 = 0 := by simpa [quadFamilyLinearEquiv, mkQuadFamilyCoeff] using congrFun hceq 0
    have h1 : c 1 = -lam := by
      simpa [quadFamilyLinearEquiv, mkQuadFamilyCoeff] using congrFun hceq 1
    have h6 : c 6 = 2 * lam := by
      simpa [quadFamilyLinearEquiv, mkQuadFamilyCoeff] using congrFun hceq 6
    exact ⟨h0, h1, h6⟩

theorem quadFamilyField_def (lam a20 : ℝ) :
    quadFamilyField lam a20 =
      planarVecField
        (fun x y ↦ -lam * y + a20 * (x + y) ^ 2)
        (fun x y ↦ lam * x + 2 * lam * y - a20 * (x + y) ^ 2) := by rfl

@[simp]
theorem quadFamilyField_apply_zero (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    quadFamilyField lam a20 p 0 = -lam * p 1 + a20 * (p 0 + p 1) ^ 2 := by
  rw [quadFamilyField_def, planarVecField_apply_zero]

@[simp]
theorem quadFamilyField_apply_one (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    quadFamilyField lam a20 p 1 = lam * p 0 + 2 * lam * p 1 - a20 * (p 0 + p 1) ^ 2 := by
  rw [quadFamilyField_def, planarVecField_apply_one]

theorem quadFamilyField_eq_quadZeroShearField (lam a20 : ℝ) :
    quadFamilyField lam a20 =
      quadZeroShearField 0 (-lam) a20 (2 * a20) a20 (2 * lam) (-a20) := by
  funext p
  refine planarVec2_ext ?_ ?_
  · simp only [quadFamilyField_apply_zero, quadZeroShearField_apply_zero]; ring
  · simp only [quadFamilyField_apply_one, quadZeroShearField_apply_one]; ring

/-- Total Fréchet derivative of `quadFamilyField lam a20` at any `p`. -/
theorem hasFDerivAt_quadFamilyField (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (quadFamilyField lam a20)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of
        ![![2 * a20 * (p 0 + p 1), -lam + 2 * a20 * (p 0 + p 1)],
          ![lam - 2 * a20 * (p 0 + p 1), 2 * lam - 2 * a20 * (p 0 + p 1)]])) p := by
  rw [quadFamilyField_def]
  have hx := hasFDerivAt_fst_fin_two p
  have hy := hasFDerivAt_snd_fin_two p
  have hsq := hasFDerivAt_sum_sq_fin_two p
  have hP := hasFDerivAt_add_fin_two
    (hasFDerivAt_const_mul_fin_two (-lam) hy) (hasFDerivAt_const_mul_fin_two a20 hsq)
  have hQ := hasFDerivAt_sub_fin_two
    (hasFDerivAt_add_fin_two
      (hasFDerivAt_const_mul_fin_two lam hx) (hasFDerivAt_const_mul_fin_two (2 * lam) hy))
    (hasFDerivAt_const_mul_fin_two a20 hsq)
  refine hasFDerivAt_planarVecField (hP.congr_fderiv ?_) (hQ.congr_fderiv ?_)
  · ext v; simp [smul_eq_mul]; ring
  · ext v; simp [smul_eq_mul]; ring

theorem quadFamilyField_zeroShear (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialY (fun q ↦ quadFamilyField lam a20 q 0) p =
      -partialX (fun q ↦ quadFamilyField lam a20 q 1) p := by
  rw [partialY_zero_of_hasFDerivAt (hasFDerivAt_quadFamilyField lam a20 p),
    partialX_one_of_hasFDerivAt (hasFDerivAt_quadFamilyField lam a20 p)]
  ring

theorem partialX_quadFamilyField_zero (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialX (fun q ↦ quadFamilyField lam a20 q 0) p = 2 * a20 * (p 0 + p 1) :=
  partialX_zero_of_hasFDerivAt (hasFDerivAt_quadFamilyField lam a20 p)

theorem partialY_quadFamilyField_one (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialY (fun q ↦ quadFamilyField lam a20 q 1) p = 2 * lam - 2 * a20 * (p 0 + p 1) :=
  partialY_one_of_hasFDerivAt (hasFDerivAt_quadFamilyField lam a20 p)

/-- Closed-form repulsion rate `s_2` for `quadFamilyField lam a20`. -/
theorem repulsionRate_quadFamilyField (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    repulsionRate (quadFamilyField lam a20) p =
      max (2 * a20 * (p 0 + p 1)) (2 * lam - 2 * a20 * (p 0 + p 1)) :=
  repulsionRate_fin_two_eq_max_of_zeroShear (hasFDerivAt_quadFamilyField lam a20 p) (by ring)

/-- Closed-form attraction rate `s_1` for `quadFamilyField lam a20`. -/
theorem attractionRate_quadFamilyField (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (quadFamilyField lam a20) p =
      min (2 * a20 * (p 0 + p 1)) (2 * lam - 2 * a20 * (p 0 + p 1)) :=
  attractionRate_fin_two_eq_min_of_zeroShear (hasFDerivAt_quadFamilyField lam a20 p) (by ring)

/-- The candidate function `u_x(x, y) = 2 * a20 * (x + y)` satisfies the Koopman eigenfunction PDE
with eigenvalue `lam` everywhere on `ℝ²`. -/
theorem isKoopmanPDE_quadFamilyField_ux (lam a20 : ℝ) :
    IsKoopmanPDE (quadFamilyField lam a20) Set.univ lam (fun p ↦ 2 * a20 * (p 0 + p 1)) := by
  rw [isKoopmanPDE_iff]
  intro p _
  have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * a20 * (q 0 + q 1))
      ((2 * a20) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * a20) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    have hsum := hasFDerivAt_add_fin_two (hasFDerivAt_fst_fin_two p) (hasFDerivAt_snd_fin_two p)
    simpa using hasFDerivAt_const_mul_fin_two (2 * a20) hsum
  rw [koopmanGenOp_fin_two_of_hasFDerivAt hd]
  simp only [quadFamilyField_apply_zero, quadFamilyField_apply_one]
  ring

/-- Sharp characterization of `repulsionRate = u_x` for `quadFamilyField lam a20`. -/
theorem repulsionRate_quadFamilyField_eq_ux_iff (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    repulsionRate (quadFamilyField lam a20) p = 2 * a20 * (p 0 + p 1) ↔
      2 * lam ≤ 4 * a20 * (p 0 + p 1) := by
  rw [repulsionRate_quadFamilyField, max_eq_left_iff]
  constructor <;> intro h <;> linarith

/-- Sharp characterization of `attractionRate = u_x` for `quadFamilyField lam a20`. -/
theorem attractionRate_quadFamilyField_eq_ux_iff (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (quadFamilyField lam a20) p = 2 * a20 * (p 0 + p 1) ↔
      4 * a20 * (p 0 + p 1) ≤ 2 * lam := by
  rw [attractionRate_quadFamilyField, min_eq_left_iff]
  constructor <;> intro h <;> linarith

theorem isOpen_quadRepulsionHalfPlane (lam a20 : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) | 2 * lam < 4 * a20 * (p 0 + p 1)} := by
  refine isOpen_lt continuous_const ?_
  exact continuous_const.mul
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous))

theorem nonempty_quadRepulsionHalfPlane {lam a20 : ℝ} (ha : a20 ≠ 0) :
    {p : EuclideanSpace ℝ (Fin 2) | 2 * lam < 4 * a20 * (p 0 + p 1)}.Nonempty := by
  refine ⟨planarVec2 ((2 * lam + 1) / (4 * a20)) 0, ?_⟩
  simp only [Set.mem_ofPred_eq, planarVec2_zero, planarVec2_one, add_zero]
  have h4a : (4 * a20 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) ha
  rw [mul_div_cancel₀ _ h4a]
  linarith

/-- On the open half-plane `{p | 2 * lam < 4 * a20 * (p 0 + p 1)}`, the true repulsion rate
`s_2` of `quadFamilyField lam a20` solves the Koopman eigenfunction PDE with eigenvalue `lam`. -/
theorem isKoopmanPDE_repulsionRate_quadFamilyField (lam a20 : ℝ) :
    IsKoopmanPDE (quadFamilyField lam a20)
      {p : EuclideanSpace ℝ (Fin 2) | 2 * lam < 4 * a20 * (p 0 + p 1)} lam
      (repulsionRate (quadFamilyField lam a20)) := by
  rw [isKoopmanPDE_iff]
  intro p hp
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {q | 2 * lam < 4 * a20 * (q 0 + q 1)}
  have hU_open : IsOpen U := isOpen_quadRepulsionHalfPlane lam a20
  have heq_on : repulsionRate (quadFamilyField lam a20) =ᶠ[𝓝 p]
      fun q ↦ 2 * a20 * (q 0 + q 1) := by
    filter_upwards [hU_open.mem_nhds hp] with q hq
    exact (repulsionRate_quadFamilyField_eq_ux_iff lam a20 q).mpr hq.le
  rw [koopmanGenOp_def, heq_on.fderiv_eq, ← koopmanGenOp_def, heq_on.eq_of_nhds]
  exact isKoopmanPDE_iff.mp (isKoopmanPDE_quadFamilyField_ux lam a20) p (Set.mem_univ p)

/-- On the complementary open half-plane `{p | 4 * a20 * (p 0 + p 1) < 2 * lam}`, the attraction
rate `s_1` of `quadFamilyField lam a20` coincides with `u_x` and solves the Koopman PDE with
eigenvalue `lam`. -/
theorem isKoopmanPDE_attractionRate_quadFamilyField_opposite (lam a20 : ℝ) :
    IsKoopmanPDE (quadFamilyField lam a20)
      {p : EuclideanSpace ℝ (Fin 2) | 4 * a20 * (p 0 + p 1) < 2 * lam} lam
      (attractionRate (quadFamilyField lam a20)) := by
  rw [isKoopmanPDE_iff]
  intro p hp
  let V : Set (EuclideanSpace ℝ (Fin 2)) := {q | 4 * a20 * (q 0 + q 1) < 2 * lam}
  have hV_open : IsOpen V := isOpen_lt
    (continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)))
    continuous_const
  have heq_on : attractionRate (quadFamilyField lam a20) =ᶠ[𝓝 p]
      fun q ↦ 2 * a20 * (q 0 + q 1) := by
    filter_upwards [hV_open.mem_nhds hp] with q hq
    exact (attractionRate_quadFamilyField_eq_ux_iff lam a20 q).mpr hq.le
  rw [koopmanGenOp_def, heq_on.fderiv_eq, ← koopmanGenOp_def, heq_on.eq_of_nhds]
  exact isKoopmanPDE_iff.mp (isKoopmanPDE_quadFamilyField_ux lam a20) p (Set.mem_univ p)

/-- Koopman generator applied to `v_y(x, y) = 2 * lam - 2 * a20 * (x + y)` for
`quadFamilyField lam a20`. -/
theorem koopmanGenOp_quadFamilyField_vy (lam a20 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    koopmanGenOp (quadFamilyField lam a20)
        (fun q ↦ 2 * lam - 2 * a20 * (q 0 + q 1)) p =
      -2 * lam * a20 * (p 0 + p 1) := by
  have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 2 * lam - 2 * a20 * (q 0 + q 1))
      ((-2 * a20) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (-2 * a20) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    have hsum := hasFDerivAt_add_fin_two (hasFDerivAt_fst_fin_two p) (hasFDerivAt_snd_fin_two p)
    have h := hasFDerivAt_sub_fin_two (hasFDerivAt_const_fin_two (2 * lam) p)
      (hasFDerivAt_const_mul_fin_two (2 * a20) hsum)
    refine h.congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  rw [koopmanGenOp_fin_two_of_hasFDerivAt hd]
  simp only [quadFamilyField_apply_zero, quadFamilyField_apply_one]
  ring

/-- Counterexample showing `v_y` is not in general a Koopman eigenfunction on `ℝ²` for
`(lam, a20) = (1, 1)`. -/
theorem quadFamilyField_vy_not_isKoopmanPDE (μ : ℝ) :
    ¬ IsKoopmanPDE (quadFamilyField 1 1) Set.univ μ (fun q ↦ 2 - 2 * (q 0 + q 1)) := by
  rw [isKoopmanPDE_iff]
  intro h
  have hp := h (planarVec2 1 0) (Set.mem_univ _)
  have hk : koopmanGenOp (quadFamilyField 1 1) (fun q ↦ 2 - 2 * (q 0 + q 1)) (planarVec2 1 0) =
      -2 := by
    simpa [planarVec2_zero, planarVec2_one] using
      koopmanGenOp_quadFamilyField_vy 1 1 (planarVec2 1 0)
  rw [hk] at hp
  simp only [planarVec2_zero, planarVec2_one] at hp
  linarith

/-- On the open half-plane `{p | 2 < 4 * (p 0 + p 1)}` where `s_2 = u_x`, the true attraction rate
`s_1 = v_y` at `(lam, a20) = (1, 1)` is not a Koopman eigenfunction for any eigenvalue `μ`. -/
theorem quadFamilyField_attractionRate_not_isKoopmanPDE (μ : ℝ) :
    ¬ IsKoopmanPDE (quadFamilyField 1 1)
      {p : EuclideanSpace ℝ (Fin 2) | 2 < 4 * (p 0 + p 1)} μ
      (attractionRate (quadFamilyField 1 1)) := by
  rw [isKoopmanPDE_iff]
  intro h
  let p0 : EuclideanSpace ℝ (Fin 2) := planarVec2 1 0
  have hp0 : p0 ∈ {p : EuclideanSpace ℝ (Fin 2) | 2 < 4 * (p 0 + p 1)} := by
    simp [p0]; norm_num
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {q | 2 < 4 * (q 0 + q 1)}
  have hU_open : IsOpen U := isOpen_lt
    (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ)))
    (continuous_const.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)))
  have heq_on : attractionRate (quadFamilyField 1 1) =ᶠ[𝓝 p0]
      fun q ↦ 2 - 2 * (q 0 + q 1) := by
    filter_upwards [hU_open.mem_nhds hp0] with q hq
    change 2 < 4 * (q 0 + q 1) at hq
    rw [attractionRate_quadFamilyField, min_eq_right (by linarith)]
    ring
  have hval := h p0 hp0
  rw [koopmanGenOp_def, heq_on.fderiv_eq, ← koopmanGenOp_def, heq_on.eq_of_nhds] at hval
  have hk : koopmanGenOp (quadFamilyField 1 1) (fun q ↦ 2 - 2 * (q 0 + q 1)) p0 = -2 := by
    simpa [p0, planarVec2_zero, planarVec2_one] using koopmanGenOp_quadFamilyField_vy 1 1 p0
  rw [hk] at hval
  simp [p0] at hval

end QuadraticVectorFields

end Papers.arxiv_2109_12163
