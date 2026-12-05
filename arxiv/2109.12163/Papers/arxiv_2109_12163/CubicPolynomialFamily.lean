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
public import Papers.arxiv_2109_12163.PolynomialFields

/-!
# Cubic Planar Polynomial Vector Field Family (Section 7.2)

Formalization of Section 7.2 (equations (65)--(70)) of Bollt and Ross (*Is the Finite-Time
Lyapunov Exponent Field a Koopman Eigenfunction?*, `arXiv:2109.12163v1`), on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:
- Original `(a10, k, a20, b00)` and reparameterized `(lam, c, k, a00)` 4-parameter cubic planar
  vector fields (`cubicFamilyFieldParam`, `cubicFamilyField`) and their algebraic equivalence for
  `k ≠ 0`.
- Explicit membership of both cubic parameterizations in the ranges of `evalPlanarAffinePolyField 3`
  and `evalRestrictTotalDegreePair 3` (the 20-dimensional affine cubic space).
- Global zero-shear verification, global Koopman eigenfunction PDE for `v_y`, exact `attractionRate`
  formula `s_1 = v_y ↔ v_y ≤ u_x`, nonemptiness characterization `0 < lam ∨ c < 0`, and Koopman
  PDE verification for `s_1` (and complementary `s_2`) on the open switching loci.
-/

public section

open Filter Set Topology
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2109_12163

/-! ### 1. Planar Derivative Helpers -/

section CubicFamilyHelpers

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

private lemma hasFDerivAt_sum_cube_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 + q 1) ^ 3)
      ((3 * (p 0 + p 1) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (3 * (p 0 + p 1) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have hsum := hasFDerivAt_add_fin_two (hasFDerivAt_fst_fin_two p) (hasFDerivAt_snd_fin_two p)
  simpa using hasFDerivAt_pow_fin_two hsum 3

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

end CubicFamilyHelpers

/-! ### 2. Cubic Vector Fields (Section 7.2) -/

section CubicVectorFields

/-- The `4`-parameter cubic planar vector field in original parameters `(a10, k, a20, b00)`
with `k ≠ 0` (Eqs. (65)--(66)). -/
noncomputable def cubicFamilyFieldParam (a10 k a20 b00 : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  let a00 := (a10 - a20 / (3 * k)) / (6 * k) - b00
  let a11 := (1 / 2 : ℝ) * (a10 + a20 / (3 * k))
  let b11 := -a20 / (3 * k)
  planarVecField
    (fun x y ↦ a00 + a10 * x + a11 * y + a20 * (x + y) ^ 2 + a20 * k * (x + y) ^ 3)
    (fun x y ↦ b00 - a11 * x + b11 * y - a20 * (x + y) ^ 2 - a20 * k * (x + y) ^ 3)

theorem cubicFamilyFieldParam_def (a10 k a20 b00 : ℝ) :
    cubicFamilyFieldParam a10 k a20 b00 =
      planarVecField
        (fun x y ↦ ((a10 - a20 / (3 * k)) / (6 * k) - b00) + a10 * x +
          ((1 / 2 : ℝ) * (a10 + a20 / (3 * k))) * y +
          a20 * (x + y) ^ 2 + a20 * k * (x + y) ^ 3)
        (fun x y ↦ b00 - ((1 / 2 : ℝ) * (a10 + a20 / (3 * k))) * x +
          (-a20 / (3 * k)) * y - a20 * (x + y) ^ 2 - a20 * k * (x + y) ^ 3) := by rfl

@[simp]
theorem cubicFamilyFieldParam_apply_zero (a10 k a20 b00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cubicFamilyFieldParam a10 k a20 b00 p 0 =
      ((a10 - a20 / (3 * k)) / (6 * k) - b00) + a10 * p 0 +
        ((1 / 2 : ℝ) * (a10 + a20 / (3 * k))) * p 1 +
        a20 * (p 0 + p 1) ^ 2 + a20 * k * (p 0 + p 1) ^ 3 := by
  rw [cubicFamilyFieldParam_def, planarVecField_apply_zero]

@[simp]
theorem cubicFamilyFieldParam_apply_one (a10 k a20 b00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cubicFamilyFieldParam a10 k a20 b00 p 1 =
      b00 - ((1 / 2 : ℝ) * (a10 + a20 / (3 * k))) * p 0 +
        (-a20 / (3 * k)) * p 1 - a20 * (p 0 + p 1) ^ 2 - a20 * k * (p 0 + p 1) ^ 3 := by
  rw [cubicFamilyFieldParam_def, planarVecField_apply_one]

/-- The reparameterized `4`-parameter cubic planar vector field in `(lam, c, k, a00)`
(Eq. (69)). -/
noncomputable def cubicFamilyField (lam c k a00 : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  planarVecField
    (fun x y ↦ a00 + (lam - c / (6 * k ^ 2)) * x + (lam / 2 - c / (6 * k ^ 2)) * y -
      c / (2 * k) * (x + y) ^ 2 - c / 2 * (x + y) ^ 3)
    (fun x y ↦ (lam / (6 * k) - a00) - (lam / 2 - c / (6 * k ^ 2)) * x +
      c / (6 * k ^ 2) * y + c / (2 * k) * (x + y) ^ 2 + c / 2 * (x + y) ^ 3)

theorem cubicFamilyField_def (lam c k a00 : ℝ) :
    cubicFamilyField lam c k a00 =
      planarVecField
        (fun x y ↦ a00 + (lam - c / (6 * k ^ 2)) * x + (lam / 2 - c / (6 * k ^ 2)) * y -
          c / (2 * k) * (x + y) ^ 2 - c / 2 * (x + y) ^ 3)
        (fun x y ↦ (lam / (6 * k) - a00) - (lam / 2 - c / (6 * k ^ 2)) * x +
          c / (6 * k ^ 2) * y + c / (2 * k) * (x + y) ^ 2 + c / 2 * (x + y) ^ 3) := by rfl

@[simp]
theorem cubicFamilyField_apply_zero (lam c k a00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cubicFamilyField lam c k a00 p 0 =
      a00 + (lam - c / (6 * k ^ 2)) * p 0 + (lam / 2 - c / (6 * k ^ 2)) * p 1 -
        c / (2 * k) * (p 0 + p 1) ^ 2 - c / 2 * (p 0 + p 1) ^ 3 := by
  rw [cubicFamilyField_def, planarVecField_apply_zero]

@[simp]
theorem cubicFamilyField_apply_one (lam c k a00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cubicFamilyField lam c k a00 p 1 =
      (lam / (6 * k) - a00) - (lam / 2 - c / (6 * k ^ 2)) * p 0 +
        c / (6 * k ^ 2) * p 1 + c / (2 * k) * (p 0 + p 1) ^ 2 + c / 2 * (p 0 + p 1) ^ 3 := by
  rw [cubicFamilyField_def, planarVecField_apply_one]

/-- Exact algebraic equivalence between the original parameterization `cubicFamilyFieldParam` and
the reparameterized form `cubicFamilyField` whenever `k ≠ 0` (Eq. (68)). -/
theorem cubicFamilyFieldParam_eq_cubicFamilyField (a10 k a20 b00 : ℝ) (hk : k ≠ 0) :
    cubicFamilyFieldParam a10 k a20 b00 =
      cubicFamilyField (a10 - a20 / (3 * k)) (-2 * k * a20) k
        ((a10 - a20 / (3 * k)) / (6 * k) - b00) := by
  funext p
  refine planarVec2_ext ?_ ?_
  · rw [cubicFamilyFieldParam_apply_zero, cubicFamilyField_apply_zero]
    field_simp [hk]
    ring
  · rw [cubicFamilyFieldParam_apply_one, cubicFamilyField_apply_one]
    field_simp [hk]
    ring

private noncomputable def cubicPolySlice (a0 a10 a11 a2 a3 : ℝ) :
    (d : Finset.Icc 0 3) → MvPolynomial.homogeneousSubmodule (Fin 2) ℝ d.1
  | ⟨0, _⟩ => ⟨MvPolynomial.C a0,
      (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_C _ _)⟩
  | ⟨1, _⟩ => a10 • ⟨MvPolynomial.X 0,
      (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X _ _)⟩ +
      a11 • ⟨MvPolynomial.X 1,
        (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X _ _)⟩
  | ⟨2, _⟩ => a2 • ⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2,
      (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
        (((MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)).pow 2)⟩
  | ⟨3, _⟩ => a3 • ⟨(MvPolynomial.X 0 + MvPolynomial.X 1) ^ 3,
      (MvPolynomial.mem_homogeneousSubmodule 3 _).mpr
        (((MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)).pow 3)⟩
  | ⟨_ + 4, hd⟩ => False.elim (by simp [Finset.mem_Icc] at hd)

private noncomputable def cubicPolyRestrict (a0 a10 a11 a2 a3 : ℝ) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3 :=
  ⟨∑ d : Finset.Icc 0 3, ((cubicPolySlice a0 a10 a11 a2 a3 d : MvPolynomial (Fin 2) ℝ)),
    Submodule.sum_mem _ fun d _ ↦ by
      have hd : d.1 ≤ 3 := (Finset.mem_Icc.mp d.2).2
      have hhom : ((cubicPolySlice a0 a10 a11 a2 a3 d : MvPolynomial (Fin 2) ℝ)).IsHomogeneous
          d.1 := (MvPolynomial.mem_homogeneousSubmodule d.1 _).mp (cubicPolySlice _ _ _ _ _ d).2
      exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 _).mpr (hhom.totalDegree_le.trans hd)⟩

private lemma eval_cubicPolySlice_sum (a0 a10 a11 a2 a3 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ∑ d : Finset.Icc 0 3,
        MvPolynomial.eval ![p 0, p 1]
          ((cubicPolySlice a0 a10 a11 a2 a3 d : MvPolynomial (Fin 2) ℝ)) =
      a0 + a10 * p 0 + a11 * p 1 + a2 * (p 0 + p 1) ^ 2 + a3 * (p 0 + p 1) ^ 3 := by
  have hIcc : (Finset.univ : Finset (Finset.Icc 0 3)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [cubicPolySlice, MvPolynomial.smul_eval]
  ring

/-- Canonical preimage of `cubicFamilyField lam c k a00` in the `20`-dimensional affine cubic
space `PlanarAffinePolyFieldSpace 3`. -/
noncomputable def cubicFamilyAffinePreimage (lam c k a00 : ℝ) : PlanarAffinePolyFieldSpace 3 :=
  (cubicPolySlice a00 (lam - c / (6 * k ^ 2)) (lam / 2 - c / (6 * k ^ 2))
      (-c / (2 * k)) (-c / 2),
    cubicPolySlice (lam / (6 * k) - a00) (-(lam / 2 - c / (6 * k ^ 2))) (c / (6 * k ^ 2))
      (c / (2 * k)) (c / 2))

theorem evalPlanarAffinePolyField_cubicFamilyAffinePreimage (lam c k a00 : ℝ) :
    evalPlanarAffinePolyField 3 (cubicFamilyAffinePreimage lam c k a00) =
      cubicFamilyField lam c k a00 := by
  funext p
  refine planarVec2_ext ?_ ?_
  · simp only [evalPlanarAffinePolyField_apply_zero, cubicFamilyAffinePreimage,
      eval_cubicPolySlice_sum, cubicFamilyField_apply_zero]
    ring
  · simp only [evalPlanarAffinePolyField_apply_one, cubicFamilyAffinePreimage,
      eval_cubicPolySlice_sum, cubicFamilyField_apply_one]
    ring

theorem cubicFamilyField_mem_range_evalPlanarAffinePolyField (lam c k a00 : ℝ) :
    cubicFamilyField lam c k a00 ∈ LinearMap.range (evalPlanarAffinePolyField 3) :=
  ⟨cubicFamilyAffinePreimage lam c k a00,
    evalPlanarAffinePolyField_cubicFamilyAffinePreimage lam c k a00⟩

theorem cubicFamilyFieldParam_mem_range_evalPlanarAffinePolyField (a10 k a20 b00 : ℝ)
    (hk : k ≠ 0) :
    cubicFamilyFieldParam a10 k a20 b00 ∈ LinearMap.range (evalPlanarAffinePolyField 3) := by
  rw [cubicFamilyFieldParam_eq_cubicFamilyField a10 k a20 b00 hk]
  exact cubicFamilyField_mem_range_evalPlanarAffinePolyField _ _ _ _

/-- Canonical preimage of `cubicFamilyField lam c k a00` in
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3 × MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3`. -/
noncomputable def cubicFamilyRestrictTotalDegreePreimage (lam c k a00 : ℝ) :
    MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3 ×
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ 3 :=
  (cubicPolyRestrict a00 (lam - c / (6 * k ^ 2)) (lam / 2 - c / (6 * k ^ 2))
      (-c / (2 * k)) (-c / 2),
    cubicPolyRestrict (lam / (6 * k) - a00) (-(lam / 2 - c / (6 * k ^ 2))) (c / (6 * k ^ 2))
      (c / (2 * k)) (c / 2))

theorem evalRestrictTotalDegreePair_cubicFamilyRestrictTotalDegreePreimage (lam c k a00 : ℝ) :
    evalRestrictTotalDegreePair 3 (cubicFamilyRestrictTotalDegreePreimage lam c k a00) =
      cubicFamilyField lam c k a00 := by
  funext p
  refine planarVec2_ext ?_ ?_
  · simp only [evalRestrictTotalDegreePair_apply_zero, cubicFamilyRestrictTotalDegreePreimage,
      cubicPolyRestrict, map_sum, eval_cubicPolySlice_sum, cubicFamilyField_apply_zero]
    ring
  · simp only [evalRestrictTotalDegreePair_apply_one, cubicFamilyRestrictTotalDegreePreimage,
      cubicPolyRestrict, map_sum, eval_cubicPolySlice_sum, cubicFamilyField_apply_one]
    ring

theorem cubicFamilyField_mem_range_evalRestrictTotalDegreePair (lam c k a00 : ℝ) :
    cubicFamilyField lam c k a00 ∈ LinearMap.range (evalRestrictTotalDegreePair 3) :=
  ⟨cubicFamilyRestrictTotalDegreePreimage lam c k a00,
    evalRestrictTotalDegreePair_cubicFamilyRestrictTotalDegreePreimage lam c k a00⟩

theorem cubicFamilyFieldParam_mem_range_evalRestrictTotalDegreePair (a10 k a20 b00 : ℝ)
    (hk : k ≠ 0) :
    cubicFamilyFieldParam a10 k a20 b00 ∈ LinearMap.range (evalRestrictTotalDegreePair 3) := by
  rw [cubicFamilyFieldParam_eq_cubicFamilyField a10 k a20 b00 hk]
  exact cubicFamilyField_mem_range_evalRestrictTotalDegreePair _ _ _ _

/-- Total Fréchet derivative of `cubicFamilyField lam c k a00` at any point `p`. -/
theorem hasFDerivAt_cubicFamilyField (lam c k a00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (cubicFamilyField lam c k a00)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of
        ![![lam - c / (6 * k ^ 2) - (c / k) * (p 0 + p 1) - (3 / 2) * c * (p 0 + p 1) ^ 2,
            lam / 2 - c / (6 * k ^ 2) - (c / k) * (p 0 + p 1) - (3 / 2) * c * (p 0 + p 1) ^ 2],
          ![-(lam / 2 - c / (6 * k ^ 2) - (c / k) * (p 0 + p 1) - (3 / 2) * c * (p 0 + p 1) ^ 2),
            c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2]])) p := by
  rw [cubicFamilyField_def]
  have hx := hasFDerivAt_fst_fin_two p
  have hy := hasFDerivAt_snd_fin_two p
  have hsq := hasFDerivAt_sum_sq_fin_two p
  have hcube := hasFDerivAt_sum_cube_fin_two p
  have hP := hasFDerivAt_sub_fin_two
    (hasFDerivAt_sub_fin_two
      (hasFDerivAt_add_fin_two
        (hasFDerivAt_add_fin_two (hasFDerivAt_const_fin_two a00 p)
          (hasFDerivAt_const_mul_fin_two (lam - c / (6 * k ^ 2)) hx))
        (hasFDerivAt_const_mul_fin_two (lam / 2 - c / (6 * k ^ 2)) hy))
      (hasFDerivAt_const_mul_fin_two (c / (2 * k)) hsq))
    (hasFDerivAt_const_mul_fin_two (c / 2) hcube)
  have hQ := hasFDerivAt_add_fin_two
    (hasFDerivAt_add_fin_two
      (hasFDerivAt_add_fin_two
        (hasFDerivAt_sub_fin_two (hasFDerivAt_const_fin_two (lam / (6 * k) - a00) p)
          (hasFDerivAt_const_mul_fin_two (lam / 2 - c / (6 * k ^ 2)) hx))
        (hasFDerivAt_const_mul_fin_two (c / (6 * k ^ 2)) hy))
      (hasFDerivAt_const_mul_fin_two (c / (2 * k)) hsq))
    (hasFDerivAt_const_mul_fin_two (c / 2) hcube)
  refine hasFDerivAt_planarVecField (hP.congr_fderiv ?_) (hQ.congr_fderiv ?_)
  · ext v; simp [smul_eq_mul]; ring
  · ext v; simp [smul_eq_mul]; ring

theorem cubicFamilyField_zeroShear (lam c k a00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialY (fun q ↦ cubicFamilyField lam c k a00 q 0) p =
      -partialX (fun q ↦ cubicFamilyField lam c k a00 q 1) p := by
  rw [partialY_zero_of_hasFDerivAt (hasFDerivAt_cubicFamilyField lam c k a00 p),
    partialX_one_of_hasFDerivAt (hasFDerivAt_cubicFamilyField lam c k a00 p)]
  ring

theorem partialX_cubicFamilyField_zero (lam c k a00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialX (fun q ↦ cubicFamilyField lam c k a00 q 0) p =
      lam - c / (6 * k ^ 2) - (c / k) * (p 0 + p 1) - (3 / 2) * c * (p 0 + p 1) ^ 2 :=
  partialX_zero_of_hasFDerivAt (hasFDerivAt_cubicFamilyField lam c k a00 p)

theorem partialY_cubicFamilyField_one (lam c k a00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialY (fun q ↦ cubicFamilyField lam c k a00 q 1) p =
      c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2 :=
  partialY_one_of_hasFDerivAt (hasFDerivAt_cubicFamilyField lam c k a00 p)

theorem partialY_cubicFamilyFieldParam_one (a10 k a20 b00 : ℝ) (hk : k ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    partialY (fun q ↦ cubicFamilyFieldParam a10 k a20 b00 q 1) p =
      -a20 / (3 * k) - 2 * a20 * (p 0 + p 1) - 3 * a20 * k * (p 0 + p 1) ^ 2 := by
  rw [cubicFamilyFieldParam_eq_cubicFamilyField a10 k a20 b00 hk,
    partialY_cubicFamilyField_one]
  field_simp [hk]
  ring

/-- Closed-form attraction rate `s_1` for `cubicFamilyField lam c k a00`. -/
theorem attractionRate_cubicFamilyField (lam c k a00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (cubicFamilyField lam c k a00) p =
      min (lam - c / (6 * k ^ 2) - (c / k) * (p 0 + p 1) - (3 / 2) * c * (p 0 + p 1) ^ 2)
        (c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2) :=
  attractionRate_fin_two_eq_min_of_zeroShear (hasFDerivAt_cubicFamilyField lam c k a00 p) (by ring)

/-- Closed-form repulsion rate `s_2` for `cubicFamilyField lam c k a00`. -/
theorem repulsionRate_cubicFamilyField (lam c k a00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    repulsionRate (cubicFamilyField lam c k a00) p =
      max (lam - c / (6 * k ^ 2) - (c / k) * (p 0 + p 1) - (3 / 2) * c * (p 0 + p 1) ^ 2)
        (c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2) :=
  repulsionRate_fin_two_eq_max_of_zeroShear (hasFDerivAt_cubicFamilyField lam c k a00 p) (by ring)

/-- The quadratic candidate `v_y(x, y) = c/(6 k^2) + (c/k)(x+y) + (3/2) c (x+y)^2` satisfies the
Koopman eigenfunction PDE with eigenvalue `lam` everywhere on `ℝ²` for `cubicFamilyField`
(Eq. (70)). -/
theorem isKoopmanPDE_cubicFamilyField_vy (lam c k a00 : ℝ) (hk : k ≠ 0) :
    IsKoopmanPDE (cubicFamilyField lam c k a00) Set.univ lam
      (fun p ↦ c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2) := by
  rw [isKoopmanPDE_iff]
  intro p _
  have hsum := hasFDerivAt_add_fin_two (hasFDerivAt_fst_fin_two p) (hasFDerivAt_snd_fin_two p)
  have hsq := hasFDerivAt_sum_sq_fin_two p
  have hd := hasFDerivAt_add_fin_two
    (hasFDerivAt_add_fin_two (hasFDerivAt_const_fin_two (c / (6 * k ^ 2)) p)
      (hasFDerivAt_const_mul_fin_two (c / k) hsum))
    (hasFDerivAt_const_mul_fin_two ((3 / 2) * c) hsq)
  have hd' : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin 2) ↦
        c / (6 * k ^ 2) + (c / k) * (q 0 + q 1) + (3 / 2) * c * (q 0 + q 1) ^ 2)
      ((c / k + 3 * c * (p 0 + p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (c / k + 3 * c * (p 0 + p 1)) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    refine hd.congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  rw [koopmanGenOp_fin_two_of_hasFDerivAt hd']
  simp only [cubicFamilyField_apply_zero, cubicFamilyField_apply_one]
  field_simp [hk]
  ring

/-- Global Koopman PDE for `v_y` of `cubicFamilyFieldParam a10 k a20 b00` with eigenvalue
`a10 - a20 / (3 * k)` (Eqs. (67)--(68)). -/
theorem isKoopmanPDE_cubicFamilyFieldParam_vy (a10 k a20 b00 : ℝ) (hk : k ≠ 0) :
    IsKoopmanPDE (cubicFamilyFieldParam a10 k a20 b00) Set.univ (a10 - a20 / (3 * k))
      (fun p ↦ -a20 / (3 * k) - 2 * a20 * (p 0 + p 1) - 3 * a20 * k * (p 0 + p 1) ^ 2) := by
  rw [cubicFamilyFieldParam_eq_cubicFamilyField a10 k a20 b00 hk]
  have hfn : (fun p : EuclideanSpace ℝ (Fin 2) ↦
        -a20 / (3 * k) - 2 * a20 * (p 0 + p 1) - 3 * a20 * k * (p 0 + p 1) ^ 2) =
      fun p ↦ (-2 * k * a20) / (6 * k ^ 2) + (-2 * k * a20 / k) * (p 0 + p 1) +
        (3 / 2) * (-2 * k * a20) * (p 0 + p 1) ^ 2 := by
    ext p; field_simp [hk]; ring
  rw [hfn]
  exact isKoopmanPDE_cubicFamilyField_vy (a10 - a20 / (3 * k)) (-2 * k * a20) k
    ((a10 - a20 / (3 * k)) / (6 * k) - b00) hk

/-- Ridge factorization `c/(3 k^2) + (2 c / k) r + 3 c r^2 = 3 c (r + 1/(3 k))^2`. -/
theorem cubic_switching_factorization (c k r : ℝ) (hk : k ≠ 0) :
    c / (3 * k ^ 2) + (2 * c / k) * r + 3 * c * r ^ 2 =
      3 * c * (r + 1 / (3 * k)) ^ 2 := by
  field_simp [hk]
  ring

/-- Vertex form of `v_y(x, y) = c/(6 k^2) + (c/k) r + (3/2) c r^2` centered at the ridge/trench
line `r = -1/(3 k)` (`main.tex` lines 883 and 970). -/
theorem cubicFamilyField_vy_eq_vertex_form (c k r : ℝ) (hk : k ≠ 0) :
    c / (6 * k ^ 2) + (c / k) * r + (3 / 2) * c * r ^ 2 =
      (3 / 2) * c * (r - (-1 / (3 * k))) ^ 2 := by
  field_simp [hk]
  ring

/-- For `c < 0`, `v_y` forms a ridge with global maximum `0` along `p 0 + p 1 = -1/(3 k)`. -/
theorem cubicFamilyField_vy_ridge_of_neg_c {c k : ℝ} (hk : k ≠ 0) (hc : c < 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2 ≤ 0 ∧
      (c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2 = 0 ↔
        p 0 + p 1 = -1 / (3 * k)) := by
  rw [cubicFamilyField_vy_eq_vertex_form c k (p 0 + p 1) hk]
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _), ?_⟩
  constructor
  · intro h
    have hsq : (p 0 + p 1 - -1 / (3 * k)) ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left (by linarith)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h, sub_self, zero_pow two_ne_zero, mul_zero]

/-- For `0 < c`, `v_y` forms a trench with global minimum `0` along `p 0 + p 1 = -1/(3 k)`. -/
theorem cubicFamilyField_vy_trench_of_pos_c {c k : ℝ} (hk : k ≠ 0) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2 ∧
      (c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2 = 0 ↔
        p 0 + p 1 = -1 / (3 * k)) := by
  rw [cubicFamilyField_vy_eq_vertex_form c k (p 0 + p 1) hk]
  refine ⟨mul_nonneg (by linarith) (sq_nonneg _), ?_⟩
  constructor
  · intro h
    have hsq : (p 0 + p 1 - -1 / (3 * k)) ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left (by linarith)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    rw [h, sub_self, zero_pow two_ne_zero, mul_zero]

/-- Sharp characterization of `attractionRate = v_y` for `cubicFamilyField lam c k a00`. -/
theorem attractionRate_cubicFamilyField_eq_vy_iff (lam c k a00 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (cubicFamilyField lam c k a00) p =
        c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2 ↔
      c / (3 * k ^ 2) + (2 * c / k) * (p 0 + p 1) + 3 * c * (p 0 + p 1) ^ 2 ≤ lam := by
  rw [attractionRate_cubicFamilyField, min_eq_right_iff]
  have hsum :
      2 * (c / (6 * k ^ 2) + (c / k) * (p 0 + p 1) + (3 / 2) * c * (p 0 + p 1) ^ 2) =
        c / (3 * k ^ 2) + (2 * c / k) * (p 0 + p 1) + 3 * c * (p 0 + p 1) ^ 2 := by ring
  constructor <;> intro h <;> linarith [hsum]

theorem isOpen_cubicAttractionLocus (lam c k : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin 2) |
      c / (3 * k ^ 2) + (2 * c / k) * (p 0 + p 1) + 3 * c * (p 0 + p 1) ^ 2 < lam} := by
  refine isOpen_lt ?_ continuous_const
  have hsum : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 + p 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  exact (continuous_const.add (continuous_const.mul hsum)).add
    (continuous_const.mul (hsum.pow 2))

theorem cubicAttractionLocus_nonempty_of_pos_lam {lam c k : ℝ} (hk : k ≠ 0) (hlam : 0 < lam) :
    planarVec2 (-1 / (3 * k)) 0 ∈
        {p : EuclideanSpace ℝ (Fin 2) |
          c / (3 * k ^ 2) + (2 * c / k) * (p 0 + p 1) + 3 * c * (p 0 + p 1) ^ 2 < lam} ∧
      {p : EuclideanSpace ℝ (Fin 2) |
        c / (3 * k ^ 2) + (2 * c / k) * (p 0 + p 1) + 3 * c * (p 0 + p 1) ^ 2 < lam}.Nonempty := by
  have hmem : planarVec2 (-1 / (3 * k)) 0 ∈
      {p : EuclideanSpace ℝ (Fin 2) |
        c / (3 * k ^ 2) + (2 * c / k) * (p 0 + p 1) + 3 * c * (p 0 + p 1) ^ 2 < lam} := by
    simp only [Set.mem_ofPred_eq, planarVec2_zero, planarVec2_one, add_zero]
    rw [cubic_switching_factorization c k (-1 / (3 * k)) hk]
    have hz : -1 / (3 * k) + 1 / (3 * k) = 0 := by ring
    rwa [hz, zero_pow two_ne_zero, mul_zero]
  exact ⟨hmem, ⟨_, hmem⟩⟩

theorem cubicAttractionLocus_nonempty_of_neg_c {lam c k : ℝ} (hk : k ≠ 0) (hc : c < 0) :
    {p : EuclideanSpace ℝ (Fin 2) |
      c / (3 * k ^ 2) + (2 * c / k) * (p 0 + p 1) + 3 * c * (p 0 + p 1) ^ 2 < lam}.Nonempty := by
  let t : ℝ := |lam| / (-3 * c) + 1
  have hneg : 0 < -3 * c := by linarith
  have ht1 : 1 ≤ t := by
    have : 0 ≤ |lam| / (-3 * c) := div_nonneg (abs_nonneg lam) hneg.le
    linarith
  have ht2 : |lam| / (-3 * c) < t ^ 2 := by
    have hsq : t ≤ t ^ 2 := le_self_pow₀ ht1 (by norm_num)
    linarith
  have hmul : |lam| < (-3 * c) * t ^ 2 := (div_lt_iff₀' hneg).mp ht2
  have hlt : 3 * c * t ^ 2 < lam := by
    have hneg_abs : -|lam| ≤ lam := neg_abs_le lam
    linarith
  refine ⟨planarVec2 (-1 / (3 * k) + t) 0, ?_⟩
  simp only [Set.mem_ofPred_eq, planarVec2_zero, planarVec2_one, add_zero]
  rw [cubic_switching_factorization c k (-1 / (3 * k) + t) hk]
  have hz : -1 / (3 * k) + t + 1 / (3 * k) = t := by ring
  rwa [hz]

/-- Exact characterization of when the open attraction-rate KEIG locus `{p | v_y p < u_x p}` for
`cubicFamilyField` is nonempty. -/
theorem cubicAttractionLocus_nonempty_iff {lam c k : ℝ} (hk : k ≠ 0) :
    {p : EuclideanSpace ℝ (Fin 2) |
      c / (3 * k ^ 2) + (2 * c / k) * (p 0 + p 1) + 3 * c * (p 0 + p 1) ^ 2 < lam}.Nonempty ↔
      0 < lam ∨ c < 0 := by
  constructor
  · rintro ⟨p, hp⟩
    by_contra h
    push Not at h
    rcases h with ⟨hlam, hc⟩
    simp only [Set.mem_ofPred_eq] at hp
    rw [cubic_switching_factorization c k (p 0 + p 1) hk] at hp
    have hnn : 0 ≤ 3 * c * (p 0 + p 1 + 1 / (3 * k)) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hc) (sq_nonneg _)
    linarith
  · rintro (hlam | hc)
    · exact (cubicAttractionLocus_nonempty_of_pos_lam hk hlam).2
    · exact cubicAttractionLocus_nonempty_of_neg_c hk hc

/-- On the open set `{p | c/(3 k^2) + (2 c / k)(p_0 + p_1) + 3 c (p_0 + p_1)^2 < lam}`, the true
attraction rate `s_1` of `cubicFamilyField lam c k a00` solves the Koopman eigenfunction PDE with
eigenvalue `lam`. -/
theorem isKoopmanPDE_attractionRate_cubicFamilyField (lam c k a00 : ℝ) (hk : k ≠ 0) :
    IsKoopmanPDE (cubicFamilyField lam c k a00)
      {p : EuclideanSpace ℝ (Fin 2) |
        c / (3 * k ^ 2) + (2 * c / k) * (p 0 + p 1) + 3 * c * (p 0 + p 1) ^ 2 < lam} lam
      (attractionRate (cubicFamilyField lam c k a00)) := by
  rw [isKoopmanPDE_iff]
  intro p hp
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | c / (3 * k ^ 2) + (2 * c / k) * (q 0 + q 1) + 3 * c * (q 0 + q 1) ^ 2 < lam}
  have hU_open : IsOpen U := isOpen_cubicAttractionLocus lam c k
  have heq_on : attractionRate (cubicFamilyField lam c k a00) =ᶠ[𝓝 p]
      fun q ↦ c / (6 * k ^ 2) + (c / k) * (q 0 + q 1) + (3 / 2) * c * (q 0 + q 1) ^ 2 := by
    filter_upwards [hU_open.mem_nhds hp] with q hq
    exact (attractionRate_cubicFamilyField_eq_vy_iff lam c k a00 q).mpr hq.le
  rw [koopmanGenOp_def, heq_on.fderiv_eq, ← koopmanGenOp_def, heq_on.eq_of_nhds]
  exact isKoopmanPDE_iff.mp (isKoopmanPDE_cubicFamilyField_vy lam c k a00 hk) p (Set.mem_univ p)

/-- On the complementary open set
`{p | lam < c/(3 k^2) + (2 c / k)(p_0 + p_1) + 3 c (p_0 + p_1)^2}`, the repulsion rate `s_2` of
`cubicFamilyField lam c k a00` coincides with `v_y` and solves the Koopman PDE with eigenvalue
`lam`. -/
theorem isKoopmanPDE_repulsionRate_cubicFamilyField_opposite (lam c k a00 : ℝ) (hk : k ≠ 0) :
    IsKoopmanPDE (cubicFamilyField lam c k a00)
      {p : EuclideanSpace ℝ (Fin 2) |
        lam < c / (3 * k ^ 2) + (2 * c / k) * (p 0 + p 1) + 3 * c * (p 0 + p 1) ^ 2} lam
      (repulsionRate (cubicFamilyField lam c k a00)) := by
  rw [isKoopmanPDE_iff]
  intro p hp
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | lam < c / (3 * k ^ 2) + (2 * c / k) * (q 0 + q 1) + 3 * c * (q 0 + q 1) ^ 2}
  have hV_open : IsOpen V := isOpen_lt continuous_const <| by
    have hsum : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 + q 1) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
    exact (continuous_const.add (continuous_const.mul hsum)).add
      (continuous_const.mul (hsum.pow 2))
  have heq_on : repulsionRate (cubicFamilyField lam c k a00) =ᶠ[𝓝 p]
      fun q ↦ c / (6 * k ^ 2) + (c / k) * (q 0 + q 1) + (3 / 2) * c * (q 0 + q 1) ^ 2 := by
    filter_upwards [hV_open.mem_nhds hp] with q hq
    change lam < c / (3 * k ^ 2) + (2 * c / k) * (q 0 + q 1) + 3 * c * (q 0 + q 1) ^ 2 at hq
    rw [repulsionRate_cubicFamilyField, max_eq_right_iff]
    have hsum :
        2 * (c / (6 * k ^ 2) + (c / k) * (q 0 + q 1) + (3 / 2) * c * (q 0 + q 1) ^ 2) =
          c / (3 * k ^ 2) + (2 * c / k) * (q 0 + q 1) + 3 * c * (q 0 + q 1) ^ 2 := by ring
    linarith [hq, hsum]
  rw [koopmanGenOp_def, heq_on.fderiv_eq, ← koopmanGenOp_def, heq_on.eq_of_nhds]
  exact isKoopmanPDE_iff.mp (isKoopmanPDE_cubicFamilyField_vy lam c k a00 hk) p (Set.mem_univ p)

end CubicVectorFields

end Papers.arxiv_2109_12163
