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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2109_12163.CubicPolynomialFamily
public import Papers.arxiv_2109_12163.Defs
public import Papers.arxiv_2109_12163.HigherOrderPolynomialFamily
public import Papers.arxiv_2109_12163.PolynomialFields

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cubic Vector Field Example, Transformations, and Carleman Linearization

Formalization of Sections 7.3--7.5 of Bollt and Ross (*Is the Finite-Time Lyapunov Exponent Field
a Koopman Eigenfunction?*, `arXiv:2109.12163v1`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (while publicly re-exporting `HigherOrderPolynomialFamily` for Section 7.6):

- **Section 7.3**: Explicit cubic example `cubicExampleField = cubicFamilyField 2 (2/3) (-1/3)
  (-2)`, invertible linear transformation `transformT = !![1, 1; -1, 1]`, conjugacy to
  `cubicExampleAltField`, global Koopman PDE for `(r - 1)^2` with eigenvalue `2`, exact
  `attractionRate` `1 - |r^2 - 2 r|` for both systems, sharp agreement on `0 <= r <= 2`, and
  failure at `r = 3`.
- **Section 7.4**: General transformed field `cubicAltField`, closed-form radial trajectory,
  unique equilibrium `(rBar, sBar)`, translation conjugacy to `simplifiedCubicField`, failure of
  the zero-shear assumption, exact `attractionRate` and `repulsionRate`, node stability/instability
  and fastest-direction tangency of the `x_2`-axis `{x_1 = 0}`, and the sign/locus erratum at
  Eq. (81) (`main.tex` line 1014) and Figure 4 `(lam, c) = (-1, -1)`.
- **Section 7.5**: Carleman matrix `carlemanMatrix` and corrected 3D lift `carlemanLift` (with
  counterexample to the `x_2^3` typo in Eq. (82), `main.tex` line 1040), explicit analytic global
  flow `simplifiedCubicFlow`, matrix-exponential identity `carlemanLift (Phi_t p) = exp(t A) y(0)`
  for all `t : ℝ`, and `koopmanOp` evolution of `x_1^n`, `gamma x_1^2`, and `(3/2) c x_1^2`.
-/

public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2109_12163

/-! ### 0. Local Differentiation and Exponential Helpers -/

section Helpers

private lemma hasFDerivAt_const_fin_two (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c)
      ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  simpa using hasFDerivAt_const c p

private lemma hasFDerivAt_fst_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      ((1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_snd_fin_two (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      ((0 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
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

private lemma hasFDerivAt_congr_fin_two {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} {fx fy : ℝ} (fx' fy' : ℝ)
    (hf : HasFDerivAt f
      (fx • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy • EuclideanSpace.proj (𝕜 := ℝ) 1) p)
    (hx : fx = fx') (hy : fy = fy') :
    HasFDerivAt f
      (fx' • EuclideanSpace.proj (𝕜 := ℝ) 0 + fy' • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  subst hx hy; exact hf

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

private lemma isKoopmanPDE_of_nhds_eq {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {lam : ℝ} {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hUo : IsOpen U) (hψ : IsKoopmanPDE v Set.univ lam ψ) (heq : ∀ q ∈ U, φ q = ψ q) :
    IsKoopmanPDE v U lam φ := by
  rw [isKoopmanPDE_iff]
  intro p hp
  have hnhds : φ =ᶠ[𝓝 p] ψ := Filter.Eventually.mono (hUo.mem_nhds hp) heq
  rw [koopmanGenOp_def, hnhds.fderiv_eq, ← koopmanGenOp_def, hnhds.eq_of_nhds]
  exact isKoopmanPDE_iff.mp hψ p (Set.mem_univ p)

private lemma continuous_linearExpFactor (a : ℝ) : Continuous (linearExpFactor a) := by
  have hfun : linearExpFactor a = fun t ↦ if a = 0 then t else (Real.exp (a * t) - 1) / a :=
    funext (linearExpFactor_def a)
  rw [hfun]
  by_cases h : a = 0
  · simp only [h, ↓reduceIte]; exact continuous_id
  · simp only [h, ↓reduceIte]
    exact (((continuous_const.mul continuous_id).rexp.sub continuous_const).div_const a)

end Helpers

/-! ### 1. Cubic Vector Field Example and Linear Transformation `T` -/

section CubicExample

/-- Explicit cubic planar vector field from `cubicFamilyField` at `(2, 2/3, -1/3, -2)`. -/
noncomputable def cubicExampleField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  cubicFamilyField 2 (2 / 3) (-1 / 3) (-2)

theorem cubicExampleField_def :
    cubicExampleField = cubicFamilyField 2 (2 / 3) (-1 / 3) (-2) := by rfl

@[simp]
theorem cubicExampleField_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    cubicExampleField p 0 = -2 + p 0 + (p 0 + p 1) ^ 2 - (1 / 3) * (p 0 + p 1) ^ 3 := by
  rw [cubicExampleField_def, cubicFamilyField_apply_zero]; ring

@[simp]
theorem cubicExampleField_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    cubicExampleField p 1 = 1 + p 1 - (p 0 + p 1) ^ 2 + (1 / 3) * (p 0 + p 1) ^ 3 := by
  rw [cubicExampleField_def, cubicFamilyField_apply_one]; ring

theorem cubicExampleField_eq :
    cubicExampleField = planarVecField
      (fun x y ↦ -2 + x + (x + y) ^ 2 - (1 / 3) * (x + y) ^ 3)
      (fun x y ↦ 1 + y - (x + y) ^ 2 + (1 / 3) * (x + y) ^ 3) := by
  funext p; refine planarVec2_ext ?_ ?_ <;> simp

/-- Invertible linear coordinate change `T = !![1, 1; -1, 1]` mapping `(x, y)` to `(r, s)`. -/
def transformT : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 1]

theorem transformT_def : transformT = !![1, 1; -1, 1] := by rfl

theorem transformT_det : transformT.det = 2 := by
  rw [transformT_def, Matrix.det_fin_two]; norm_num

theorem toEuclideanCLM_transformT_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) transformT p 0 = p 0 + p 1 := by
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, transformT_def]; simp

theorem toEuclideanCLM_transformT_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) transformT p 1 = -p 0 + p 1 := by
  rw [Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two, transformT_def]; simp

/-- Linearly conjugated vector field in `(r, s)` coordinates: `r' = -1 + r`,
`s' = 3 + s - 2 r^2 + (2/3) r^3`. -/
noncomputable def cubicExampleAltField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  planarVecField (fun r _ ↦ -1 + r) (fun r s ↦ 3 + s - 2 * r ^ 2 + (2 / 3) * r ^ 3)

theorem cubicExampleAltField_def :
    cubicExampleAltField =
      planarVecField (fun r _ ↦ -1 + r) (fun r s ↦ 3 + s - 2 * r ^ 2 + (2 / 3) * r ^ 3) := by rfl

@[simp]
theorem cubicExampleAltField_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    cubicExampleAltField p 0 = -1 + p 0 := by
  rw [cubicExampleAltField_def, planarVecField_apply_zero]

@[simp]
theorem cubicExampleAltField_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    cubicExampleAltField p 1 = 3 + p 1 - 2 * p 0 ^ 2 + (2 / 3) * p 0 ^ 3 := by
  rw [cubicExampleAltField_def, planarVecField_apply_one]

/-- Exact linear conjugacy `T (cubicExampleField p) = cubicExampleAltField (T p)`. -/
theorem toEuclideanCLM_transformT_cubicExampleField (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) transformT (cubicExampleField p) =
      cubicExampleAltField (Matrix.toEuclideanCLM (𝕜 := ℝ) transformT p) := by
  refine planarVec2_ext ?_ ?_ <;>
    simp only [toEuclideanCLM_transformT_apply_zero, toEuclideanCLM_transformT_apply_one,
      cubicExampleField_apply_zero, cubicExampleField_apply_one,
      cubicExampleAltField_apply_zero, cubicExampleAltField_apply_one] <;> ring

/-- Total Fréchet derivative of `cubicExampleAltField` at any point `p`. -/
theorem hasFDerivAt_cubicExampleAltField (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt cubicExampleAltField
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of
        ![![1, 0], ![-4 * p 0 + 2 * p 0 ^ 2, 1]])) p := by
  rw [cubicExampleAltField_def]
  have hx := hasFDerivAt_fst_fin_two p
  have hy := hasFDerivAt_snd_fin_two p
  have hU := hasFDerivAt_congr_fin_two 1 0
    (hasFDerivAt_add_fin_two (hasFDerivAt_const_fin_two (-1) p) hx) (by ring) (by ring)
  have hV := hasFDerivAt_congr_fin_two (-4 * p 0 + 2 * p 0 ^ 2) 1
    (hasFDerivAt_add_fin_two (hasFDerivAt_sub_fin_two
      (hasFDerivAt_add_fin_two (hasFDerivAt_const_fin_two 3 p) hy)
      (hasFDerivAt_const_mul_fin_two 2 (hasFDerivAt_pow_fin_two hx 2)))
      (hasFDerivAt_const_mul_fin_two (2 / 3) (hasFDerivAt_pow_fin_two hx 3)))
    (by simp; ring) (by simp)
  exact hasFDerivAt_planarVecField hU hV

/-- `(r - 1)^2` solves the global Koopman PDE with eigenvalue `2` for `cubicExampleAltField`. -/
theorem isKoopmanPDE_cubicExampleAltField_cand :
    IsKoopmanPDE cubicExampleAltField Set.univ 2 (fun p ↦ (p 0 - 1) ^ 2) := by
  rw [isKoopmanPDE_iff]; intro p _
  have hd := hasFDerivAt_congr_fin_two (2 * (p 0 - 1)) 0 (hasFDerivAt_pow_fin_two
    (hasFDerivAt_sub_fin_two (hasFDerivAt_fst_fin_two p) (hasFDerivAt_const_fin_two 1 p)) 2)
    (by simp) (by simp)
  rw [koopmanGenOp_fin_two_of_hasFDerivAt hd, cubicExampleAltField_apply_zero]; ring

/-- `(x + y - 1)^2` solves the global Koopman PDE with eigenvalue `2` for `cubicExampleField`. -/
theorem isKoopmanPDE_cubicExampleField_cand :
    IsKoopmanPDE cubicExampleField Set.univ 2 (fun p ↦ (p 0 + p 1 - 1) ^ 2) := by
  have hk := isKoopmanPDE_cubicFamilyField_vy 2 (2 / 3) (-1 / 3) (-2) (by norm_num)
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0 + p 1 - 1) ^ 2) =
      fun p ↦ (2 / 3) / (6 * (-1 / 3 : ℝ) ^ 2) + ((2 / 3) / (-1 / 3 : ℝ)) * (p 0 + p 1) +
        (3 / 2) * (2 / 3) * (p 0 + p 1) ^ 2 := by ext p; ring
  rw [cubicExampleField_def, heq]; exact hk

/-- Exact attraction rate of `cubicExampleField`: `1 - |(x + y)^2 - 2 (x + y)|`. -/
theorem attractionRate_cubicExampleField (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate cubicExampleField p = 1 - |(p 0 + p 1) ^ 2 - 2 * (p 0 + p 1)| := by
  rw [cubicExampleField_def, attractionRate_cubicFamilyField]
  have ha : (2 : ℝ) - (2 / 3) / (6 * (-1 / 3 : ℝ) ^ 2) -
      ((2 / 3) / (-1 / 3 : ℝ)) * (p 0 + p 1) - (3 / 2) * (2 / 3) * (p 0 + p 1) ^ 2 =
      1 - ((p 0 + p 1) ^ 2 - 2 * (p 0 + p 1)) := by ring
  have hb : (2 / 3 : ℝ) / (6 * (-1 / 3 : ℝ) ^ 2) + ((2 / 3) / (-1 / 3 : ℝ)) * (p 0 + p 1) +
      (3 / 2) * (2 / 3) * (p 0 + p 1) ^ 2 =
      1 + ((p 0 + p 1) ^ 2 - 2 * (p 0 + p 1)) := by ring
  rw [ha, hb, min_def]; split_ifs with h
  · rw [abs_of_nonneg (by linarith)]
  · rw [abs_of_neg (by linarith)]; ring

/-- Exact attraction rate of `cubicExampleAltField`: `1 - |r^2 - 2 r|`. -/
theorem attractionRate_cubicExampleAltField (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate cubicExampleAltField p = 1 - |p 0 ^ 2 - 2 * p 0| := by
  rw [attractionRate_fin_two_of_hasFDerivAt (hasFDerivAt_cubicExampleAltField p)]
  have hzero : ((1 : ℝ) - 1) ^ 2 + (0 + (-4 * p 0 + 2 * p 0 ^ 2)) ^ 2 =
      (2 * (p 0 ^ 2 - 2 * p 0)) ^ 2 := by ring
  rw [hzero, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- Sharp characterization of when `attractionRate cubicExampleAltField` equals `(r - 1)^2`. -/
theorem attractionRate_cubicExampleAltField_eq_sq_iff (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate cubicExampleAltField p = (p 0 - 1) ^ 2 ↔ 0 ≤ p 0 ∧ p 0 ≤ 2 := by
  rw [attractionRate_cubicExampleAltField]
  have hid : (p 0 - 1) ^ 2 = 1 + (p 0 ^ 2 - 2 * p 0) := by ring
  have hfac : p 0 ^ 2 - 2 * p 0 = p 0 * (p 0 - 2) := by ring
  rw [hid]
  constructor
  · intro h
    have hle : p 0 ^ 2 - 2 * p 0 ≤ 0 := abs_eq_neg_self.mp (by linarith)
    rw [hfac] at hle
    rcases le_or_gt (0 : ℝ) (p 0) with hp | hp
    · refine ⟨hp, ?_⟩; by_contra hgt; push Not at hgt
      have : 0 < p 0 * (p 0 - 2) := mul_pos (by linarith) (by linarith); linarith
    · have : 0 < p 0 * (p 0 - 2) := mul_pos_of_neg_of_neg hp (by linarith); linarith
  · rintro ⟨h0, h2⟩
    have hle : p 0 ^ 2 - 2 * p 0 ≤ 0 := by
      rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
    rw [abs_of_nonpos hle]; ring

/-- Sharp characterization of when `attractionRate cubicExampleField` equals `(x + y - 1)^2`. -/
theorem attractionRate_cubicExampleField_eq_sq_iff (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate cubicExampleField p = (p 0 + p 1 - 1) ^ 2 ↔
      0 ≤ p 0 + p 1 ∧ p 0 + p 1 ≤ 2 := by
  rw [attractionRate_cubicExampleField]
  have h1 := attractionRate_cubicExampleAltField_eq_sq_iff (planarVec2 (p 0 + p 1) 0)
  rw [attractionRate_cubicExampleAltField] at h1
  simpa only [planarVec2_zero] using h1

/-- On `{p | 0 < p 0 ∧ p 0 < 2}`, `attractionRate cubicExampleAltField` solves the Koopman PDE
with eigenvalue `2`. -/
theorem isKoopmanPDE_attractionRate_cubicExampleAltField_open :
    IsKoopmanPDE cubicExampleAltField {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < 2} 2
      (attractionRate cubicExampleAltField) :=
  isKoopmanPDE_of_nhds_eq
    ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous continuous_const))
    isKoopmanPDE_cubicExampleAltField_cand
    fun q hq ↦ (attractionRate_cubicExampleAltField_eq_sq_iff q).mpr ⟨hq.1.le, hq.2.le⟩

/-- Counterexample at `r = 3`:
`attractionRate cubicExampleAltField (3, s) = -2 ≠ 4 = (3 - 1)^2`. -/
theorem attractionRate_cubicExampleAltField_at_three (s : ℝ) :
    attractionRate cubicExampleAltField (planarVec2 3 s) = -2 ∧
      ((3 : ℝ) - 1) ^ 2 = 4 ∧
      attractionRate cubicExampleAltField (planarVec2 3 s) ≠ (3 - 1) ^ 2 := by
  rw [attractionRate_cubicExampleAltField]; norm_num

/-- On `{p | 2 < p 0}`, `attractionRate cubicExampleAltField` is not a Koopman eigenfunction for
any eigenvalue `μ`. -/
theorem not_isKoopmanPDE_attractionRate_cubicExampleAltField_outer (μ : ℝ) :
    ¬ IsKoopmanPDE cubicExampleAltField {p : EuclideanSpace ℝ (Fin 2) | 2 < p 0} μ
      (attractionRate cubicExampleAltField) := by
  rw [isKoopmanPDE_iff]; intro h
  have hU_open : IsOpen {q : EuclideanSpace ℝ (Fin 2) | 2 < q 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have eval_at (r : ℝ) (hr : 2 < r) : -2 * (r - 1) ^ 2 = μ * (1 + 2 * r - r ^ 2) := by
    let p0 := planarVec2 r 0
    have hp0 : p0 ∈ {q : EuclideanSpace ℝ (Fin 2) | 2 < q 0} := by simp [p0, hr]
    have heq : attractionRate cubicExampleAltField =ᶠ[𝓝 p0]
        fun q ↦ 1 + 2 * q 0 - q 0 ^ 2 := by
      filter_upwards [hU_open.mem_nhds hp0] with q hq
      change 2 < q 0 at hq
      rw [attractionRate_cubicExampleAltField,
        abs_of_nonneg (by nlinarith : 0 ≤ q 0 ^ 2 - 2 * q 0)]
      ring
    have hval := h p0 hp0
    rw [koopmanGenOp_def, heq.fderiv_eq, ← koopmanGenOp_def, heq.eq_of_nhds] at hval
    have hdx := hasFDerivAt_congr_fin_two (2 - 2 * p0 0) 0
      (hasFDerivAt_sub_fin_two (hasFDerivAt_add_fin_two (hasFDerivAt_const_fin_two 1 p0)
        (hasFDerivAt_const_mul_fin_two 2 (hasFDerivAt_fst_fin_two p0)))
        (hasFDerivAt_pow_fin_two (hasFDerivAt_fst_fin_two p0) 2))
      (by simp) (by simp)
    rw [koopmanGenOp_fin_two_of_hasFDerivAt hdx, cubicExampleAltField_apply_zero] at hval
    simp only [p0, planarVec2_zero] at hval; linarith
  have h3 := eval_at 3 (by norm_num); have h4 := eval_at 4 (by norm_num); linarith

end CubicExample

/-! ### 2. General `T` Transformation, Equilibrium Translation, and Erratum #5 -/

section CubicAltAndSimplified

/-- General planar cubic vector field in transformed `(r, s)` coordinates. -/
noncomputable def cubicAltField (lam c k a00 : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  planarVecField
    (fun r _ ↦ lam / (6 * k) + (lam / 2) * r)
    (fun r s ↦ (lam / (6 * k) - 2 * a00) + (-lam + c / (3 * k ^ 2)) * r +
      (lam / 2) * s + (c / k) * r ^ 2 + c * r ^ 3)

theorem cubicAltField_def (lam c k a00 : ℝ) :
    cubicAltField lam c k a00 =
      planarVecField
        (fun r _ ↦ lam / (6 * k) + (lam / 2) * r)
        (fun r s ↦ (lam / (6 * k) - 2 * a00) + (-lam + c / (3 * k ^ 2)) * r +
          (lam / 2) * s + (c / k) * r ^ 2 + c * r ^ 3) := by rfl

@[simp]
theorem cubicAltField_apply_zero (lam c k a00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cubicAltField lam c k a00 p 0 = lam / (6 * k) + (lam / 2) * p 0 := by
  rw [cubicAltField_def, planarVecField_apply_zero]

@[simp]
theorem cubicAltField_apply_one (lam c k a00 : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cubicAltField lam c k a00 p 1 =
      (lam / (6 * k) - 2 * a00) + (-lam + c / (3 * k ^ 2)) * p 0 +
        (lam / 2) * p 1 + (c / k) * p 0 ^ 2 + c * p 0 ^ 3 := by
  rw [cubicAltField_def, planarVecField_apply_one]

/-- Linear conjugacy from `cubicFamilyField` to `cubicAltField` via `transformT` for `k ≠ 0`. -/
theorem toEuclideanCLM_transformT_cubicFamilyField (lam c k a00 : ℝ) (hk : k ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) transformT (cubicFamilyField lam c k a00 p) =
      cubicAltField lam c k a00 (Matrix.toEuclideanCLM (𝕜 := ℝ) transformT p) := by
  refine planarVec2_ext ?_ ?_ <;>
    simp only [toEuclideanCLM_transformT_apply_zero, toEuclideanCLM_transformT_apply_one,
      cubicFamilyField_apply_zero, cubicFamilyField_apply_one,
      cubicAltField_apply_zero, cubicAltField_apply_one] <;>
    · field_simp [hk]; ring

/-- Closed-form radial solution `r(t)` to `r' = lam / (6 * k) + (lam / 2) * r` with `r(t0) = r0`.
-/
noncomputable def cubicAltRadialSol (lam k t0 r0 t : ℝ) : ℝ :=
  let a := lam / 2
  let abar := lam / (6 * k)
  (1 / a) * ((abar + a * r0) * Real.exp (a * (t - t0)) - abar)

theorem cubicAltRadialSol_def (lam k t0 r0 t : ℝ) :
    cubicAltRadialSol lam k t0 r0 t =
      (1 / (lam / 2)) * ((lam / (6 * k) + (lam / 2) * r0) *
        Real.exp ((lam / 2) * (t - t0)) - lam / (6 * k)) := by rfl

theorem cubicAltRadialSol_initial {lam k t0 r0 : ℝ} (hlam : lam ≠ 0) :
    cubicAltRadialSol lam k t0 r0 t0 = r0 := by
  rw [cubicAltRadialSol_def, sub_self, mul_zero, Real.exp_zero, mul_one]
  field_simp [hlam]; ring

theorem hasDerivAt_cubicAltRadialSol {lam k t0 r0 : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    HasDerivAt (cubicAltRadialSol lam k t0 r0)
      (lam / (6 * k) + (lam / 2) * cubicAltRadialSol lam k t0 r0 t) t := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp ((lam / 2) * (τ - t0)))
      ((lam / 2) * Real.exp ((lam / 2) * (t - t0))) t := by
    have h := (((hasDerivAt_id t).sub_const t0).const_mul (lam / 2)).exp
    refine h.congr_deriv ?_; simp; ring
  have hfull := (((hexp.const_mul (lam / (6 * k) + (lam / 2) * r0)).sub_const
    (lam / (6 * k))).const_mul (1 / (lam / 2)))
  change HasDerivAt (fun τ ↦ (1 / (lam / 2)) * ((lam / (6 * k) + (lam / 2) * r0) *
    Real.exp ((lam / 2) * (τ - t0)) - lam / (6 * k))) _ t
  refine hfull.congr_deriv ?_
  rw [cubicAltRadialSol_def]; field_simp [hlam]; ring

/-- Equilibrium first coordinate `rBar = -1 / (3 * k)`. -/
noncomputable def rBar (k : ℝ) : ℝ := -1 / (3 * k)

theorem rBar_def (k : ℝ) : rBar k = -1 / (3 * k) := by rfl

/-- Equilibrium second coordinate `sBar = -(2 / lam) * ((1/2) (lam / k) - (1/27) (c / k^3)
- 2 a00)`. -/
noncomputable def sBar (lam c k a00 : ℝ) : ℝ :=
  -(2 / lam) * ((1 / 2) * (lam / k) - (1 / 27) * (c / k ^ 3) - 2 * a00)

theorem sBar_def (lam c k a00 : ℝ) :
    sBar lam c k a00 = -(2 / lam) * ((1 / 2) * (lam / k) - (1 / 27) * (c / k ^ 3) - 2 * a00) := by
  rfl

/-- Unique equilibrium of `cubicAltField` at `(rBar k, sBar lam c k a00)` when `lam ≠ 0, k ≠ 0`.
-/
theorem cubicAltField_eq_zero_iff {lam c k a00 : ℝ} (hlam : lam ≠ 0) (hk : k ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    cubicAltField lam c k a00 p = 0 ↔ p = planarVec2 (rBar k) (sBar lam c k a00) := by
  constructor
  · intro hp
    have h0 : lam / (6 * k) + (lam / 2) * p 0 = 0 := by
      simpa [cubicAltField_apply_zero] using congrArg (· 0) hp
    have hr : p 0 = rBar k := by
      rw [rBar_def]
      have hfac : (lam / 2) * (p 0 + 1 / (3 * k)) = 0 := by
        calc (lam / 2) * (p 0 + 1 / (3 * k)) = lam / (6 * k) + (lam / 2) * p 0 := by
              field_simp [hk]; ring
          _ = 0 := h0
      have hsum := (mul_eq_zero.mp hfac).resolve_left (div_ne_zero hlam two_ne_zero)
      have hneg : (-1 : ℝ) / (3 * k) = -(1 / (3 * k)) := by ring
      linarith
    have h1 : cubicAltField lam c k a00 p 1 = 0 := by simpa using congrArg (· 1) hp
    rw [cubicAltField_apply_one, hr, rBar_def] at h1
    have hs : p 1 = sBar lam c k a00 := by
      rw [sBar_def]
      have hlin : (lam / 2) * (p 1 + (2 / lam) *
          ((1 / 2) * (lam / k) - (1 / 27) * (c / k ^ 3) - 2 * a00)) = 0 := by
        calc (lam / 2) * (p 1 + (2 / lam) *
              ((1 / 2) * (lam / k) - (1 / 27) * (c / k ^ 3) - 2 * a00)) =
              (lam / (6 * k) - 2 * a00) + (-lam + c / (3 * k ^ 2)) * (-1 / (3 * k)) +
                (lam / 2) * p 1 + (c / k) * (-1 / (3 * k)) ^ 2 + c * (-1 / (3 * k)) ^ 3 := by
              field_simp [hlam, hk]; ring
          _ = 0 := h1
      have hsum := (mul_eq_zero.mp hlin).resolve_left (div_ne_zero hlam two_ne_zero)
      linarith
    exact planarVec2_ext (by simpa using hr) (by simpa using hs)
  · rintro rfl
    refine planarVec2_ext ?_ ?_ <;>
      simp only [cubicAltField_apply_zero, cubicAltField_apply_one, planarVec2_zero,
        planarVec2_one, rBar_def, sBar_def, PiLp.zero_apply] <;>
      · field_simp [hlam, hk]; ring

/-- Simplified `2`-parameter cubic planar vector field centered at the equilibrium:
`x_1' = (lam / 2) x_1`, `x_2' = -lam x_1 + (lam / 2) x_2 + c x_1^3`. -/
noncomputable def simplifiedCubicField (lam c : ℝ) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  planarVecField (fun x₁ _ ↦ (lam / 2) * x₁) (fun x₁ x₂ ↦ -lam * x₁ + (lam / 2) * x₂ + c * x₁ ^ 3)

theorem simplifiedCubicField_def (lam c : ℝ) :
    simplifiedCubicField lam c =
      planarVecField
        (fun x₁ _ ↦ (lam / 2) * x₁) (fun x₁ x₂ ↦ -lam * x₁ + (lam / 2) * x₂ + c * x₁ ^ 3) := by
  rfl

@[simp]
theorem simplifiedCubicField_apply_zero (lam c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    simplifiedCubicField lam c p 0 = (lam / 2) * p 0 := by
  rw [simplifiedCubicField_def, planarVecField_apply_zero]

@[simp]
theorem simplifiedCubicField_apply_one (lam c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    simplifiedCubicField lam c p 1 = -lam * p 0 + (lam / 2) * p 1 + c * p 0 ^ 3 := by
  rw [simplifiedCubicField_def, planarVecField_apply_one]

/-- Translation conjugacy from `cubicAltField` to `simplifiedCubicField` for `lam ≠ 0, k ≠ 0`. -/
theorem cubicAltField_translate {lam c k a00 : ℝ} (hlam : lam ≠ 0) (hk : k ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    cubicAltField lam c k a00 (p + planarVec2 (rBar k) (sBar lam c k a00)) =
      simplifiedCubicField lam c p := by
  refine planarVec2_ext ?_ ?_ <;>
    simp only [cubicAltField_apply_zero, cubicAltField_apply_one, simplifiedCubicField_apply_zero,
      simplifiedCubicField_apply_one, PiLp.add_apply, planarVec2_zero, planarVec2_one,
      rBar_def, sBar_def] <;>
    · field_simp [hlam, hk]; ring

/-- Total Fréchet derivative of `simplifiedCubicField lam c` at any point `p`. -/
theorem hasFDerivAt_simplifiedCubicField (lam c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (simplifiedCubicField lam c)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of
        ![![lam / 2, 0], ![-lam + 3 * c * p 0 ^ 2, lam / 2]])) p := by
  rw [simplifiedCubicField_def]
  have hx := hasFDerivAt_fst_fin_two p
  have hy := hasFDerivAt_snd_fin_two p
  have hU := hasFDerivAt_congr_fin_two (lam / 2) 0
    (hasFDerivAt_const_mul_fin_two (lam / 2) hx) (by ring) (by ring)
  have hV := hasFDerivAt_congr_fin_two (-lam + 3 * c * p 0 ^ 2) (lam / 2)
    (hasFDerivAt_add_fin_two (hasFDerivAt_add_fin_two
      (hasFDerivAt_const_mul_fin_two (-lam) hx) (hasFDerivAt_const_mul_fin_two (lam / 2) hy))
      (hasFDerivAt_const_mul_fin_two c (hasFDerivAt_pow_fin_two hx 3)))
    (by simp; ring) (by ring)
  exact hasFDerivAt_planarVecField hU hV

/-- Pointwise characterization of zero-shear for `simplifiedCubicField`. -/
theorem simplifiedCubicField_zeroShear_iff (lam c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    partialY (fun q ↦ simplifiedCubicField lam c q 0) p =
        -partialX (fun q ↦ simplifiedCubicField lam c q 1) p ↔
      3 * c * p 0 ^ 2 = lam := by
  rw [partialY_zero_of_hasFDerivAt (hasFDerivAt_simplifiedCubicField lam c p),
    partialX_one_of_hasFDerivAt (hasFDerivAt_simplifiedCubicField lam c p)]
  constructor <;> intro h <;> linarith

/-- Global zero-shear fails for `simplifiedCubicField` whenever `lam ≠ 0 ∨ c ≠ 0`. -/
theorem simplifiedCubicField_global_zeroShear_iff (lam c : ℝ) :
    (∀ p : EuclideanSpace ℝ (Fin 2),
      partialY (fun q ↦ simplifiedCubicField lam c q 0) p =
        -partialX (fun q ↦ simplifiedCubicField lam c q 1) p) ↔
      lam = 0 ∧ c = 0 := by
  simp_rw [simplifiedCubicField_zeroShear_iff]
  constructor
  · intro h
    have h0 := h (planarVec2 0 0); have h1 := h (planarVec2 1 0)
    simp only [planarVec2_zero] at h0 h1; refine ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩ p; ring

/-- Unique equilibrium of `simplifiedCubicField lam c` at the origin whenever `lam ≠ 0`. -/
theorem simplifiedCubicField_eq_zero_iff {lam c : ℝ} (hlam : lam ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    simplifiedCubicField lam c p = 0 ↔ p = 0 := by
  constructor
  · intro hp
    have h0 : (lam / 2) * p 0 = 0 := by
      simpa [simplifiedCubicField_apply_zero] using congrArg (· 0) hp
    have hp0 : p 0 = 0 := (mul_eq_zero.mp h0).resolve_left (div_ne_zero hlam two_ne_zero)
    have h1 : -lam * p 0 + (lam / 2) * p 1 + c * p 0 ^ 3 = 0 := by
      simpa [simplifiedCubicField_apply_one] using congrArg (· 1) hp
    rw [hp0] at h1
    have hp1 : p 1 = 0 := (mul_eq_zero.mp (by linarith : (lam / 2) * p 1 = 0)).resolve_left
      (div_ne_zero hlam two_ne_zero)
    exact planarVec2_ext (by simp [hp0]) (by simp [hp1])
  · rintro rfl; refine planarVec2_ext ?_ ?_ <;> simp

/-- Exact attraction rate of `simplifiedCubicField`: `lam / 2 - |3 * c * x_1^2 - lam| / 2`. -/
theorem attractionRate_simplifiedCubicField (lam c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (simplifiedCubicField lam c) p =
      lam / 2 - |3 * c * p 0 ^ 2 - lam| / 2 := by
  rw [attractionRate_fin_two_of_hasFDerivAt (hasFDerivAt_simplifiedCubicField lam c p)]
  have hsq : (lam / 2 - lam / 2) ^ 2 + (0 + (-lam + 3 * c * p 0 ^ 2)) ^ 2 =
      (3 * c * p 0 ^ 2 - lam) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]; ring

/-- Minimum formulation of `attractionRate` for `simplifiedCubicField`. -/
theorem attractionRate_simplifiedCubicField_eq_min (lam c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (simplifiedCubicField lam c) p =
      min ((3 / 2) * c * p 0 ^ 2) (lam - (3 / 2) * c * p 0 ^ 2) := by
  rw [attractionRate_simplifiedCubicField, min_def]; split_ifs with h
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

/-- Exact repulsion rate of `simplifiedCubicField`. -/
theorem repulsionRate_simplifiedCubicField_eq_max (lam c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    repulsionRate (simplifiedCubicField lam c) p =
      max ((3 / 2) * c * p 0 ^ 2) (lam - (3 / 2) * c * p 0 ^ 2) := by
  rw [repulsionRate_fin_two_of_hasFDerivAt (hasFDerivAt_simplifiedCubicField lam c p)]
  have hsq : (lam / 2 - lam / 2) ^ 2 + (0 + (-lam + 3 * c * p 0 ^ 2)) ^ 2 =
      (3 * c * p 0 ^ 2 - lam) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs, max_def]; split_ifs with h
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; ring

/-- Every `gamma * x_1^2` satisfies the global Koopman PDE with eigenvalue `lam`. -/
theorem isKoopmanPDE_simplifiedCubicField_smul_sq (lam c gamma : ℝ) :
    IsKoopmanPDE (simplifiedCubicField lam c) Set.univ lam (fun p ↦ gamma * p 0 ^ 2) := by
  rw [isKoopmanPDE_iff]; intro p _
  have hd := hasFDerivAt_congr_fin_two (2 * gamma * p 0) 0
    (hasFDerivAt_const_mul_fin_two gamma (hasFDerivAt_pow_fin_two (hasFDerivAt_fst_fin_two p) 2))
    (by simp; ring) (by simp)
  rw [koopmanGenOp_fin_two_of_hasFDerivAt hd, simplifiedCubicField_apply_zero]; ring

/-- True `attractionRate` equals `+(3/2) * c * x_1^2` (opposite sign of the printed `-` sign)
iff `3 * c * x_1^2 ≤ lam`. -/
theorem attractionRate_simplifiedCubicField_eq_pos_iff (lam c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (simplifiedCubicField lam c) p = (3 / 2) * c * p 0 ^ 2 ↔
      3 * c * p 0 ^ 2 ≤ lam := by
  rw [attractionRate_simplifiedCubicField_eq_min, min_eq_left_iff]
  constructor <;> intro h <;> linarith

/-- On `{p | 3 * c * p 0 ^ 2 < lam}`, true `attractionRate` solves the Koopman PDE with `lam`. -/
theorem isKoopmanPDE_attractionRate_simplifiedCubicField (lam c : ℝ) :
    IsKoopmanPDE (simplifiedCubicField lam c)
      {p : EuclideanSpace ℝ (Fin 2) | 3 * c * p 0 ^ 2 < lam} lam
      (attractionRate (simplifiedCubicField lam c)) :=
  isKoopmanPDE_of_nhds_eq
    (isOpen_lt (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.pow 2))
      continuous_const)
    (isKoopmanPDE_simplifiedCubicField_smul_sq lam c ((3 / 2) * c))
    fun q hq ↦
      ((attractionRate_simplifiedCubicField_eq_pos_iff lam c q).mpr hq.le).trans (by ring)

/-- For `(lam, c) = (-1, -1)` on `{|p 0| < 1 / √3}`, `attractionRate = -1 + (3/2) * p 0 ^ 2`. -/
theorem fig4_attractionRate_near_zero_eq (p : EuclideanSpace ℝ (Fin 2))
    (hp : |p 0| < 1 / Real.sqrt 3) :
    attractionRate (simplifiedCubicField (-1) (-1)) p = -1 + (3 / 2) * p 0 ^ 2 := by
  have hsq : p 0 ^ 2 < 1 / 3 := by
    have h0 : 0 ≤ |p 0| := abs_nonneg (p 0)
    have hsq_lt : |p 0| ^ 2 < (1 / Real.sqrt 3) ^ 2 := by nlinarith
    rwa [sq_abs, div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq_lt
  rw [attractionRate_simplifiedCubicField_eq_min, min_eq_right (by linarith)]; ring

theorem fig4_attractionRate_at_zero (x₂ : ℝ) :
    attractionRate (simplifiedCubicField (-1) (-1)) (planarVec2 0 x₂) = -1 := by
  simpa using fig4_attractionRate_near_zero_eq (planarVec2 0 x₂) (by
    simp only [planarVec2_zero, abs_zero, one_div, inv_pos]
    exact Real.sqrt_pos.mpr (by norm_num))

theorem fig4_attractionRate_trench_on_xAxis (p : EuclideanSpace ℝ (Fin 2))
    (hp : |p 0| < 1 / Real.sqrt 3) :
    -1 ≤ attractionRate (simplifiedCubicField (-1) (-1)) p ∧
      (attractionRate (simplifiedCubicField (-1) (-1)) p = -1 ↔ p 0 = 0) := by
  rw [fig4_attractionRate_near_zero_eq p hp]
  refine ⟨by nlinarith [sq_nonneg (p 0)], ?_⟩
  exact ⟨fun h ↦ sq_eq_zero_iff.mp (by linarith), fun h ↦ by simp [h]⟩

/-- Near `0` (`|p 0| < 1 / √3`), `attractionRate` at `(-1, -1)` is not a Koopman eigenfunction for
any eigenvalue `μ`. -/
theorem fig4_attractionRate_not_isKoopmanPDE_near_zero (μ : ℝ) :
    ¬ IsKoopmanPDE (simplifiedCubicField (-1) (-1))
      {p : EuclideanSpace ℝ (Fin 2) | |p 0| < 1 / Real.sqrt 3} μ
      (attractionRate (simplifiedCubicField (-1) (-1))) := by
  rw [isKoopmanPDE_iff]; intro h
  have hU_open : IsOpen {q : EuclideanSpace ℝ (Fin 2) | |q 0| < 1 / Real.sqrt 3} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.abs continuous_const
  have eval_at (x : ℝ) (hx : |x| < 1 / Real.sqrt 3) :
      -(3 / 2 : ℝ) * x ^ 2 = μ * (-1 + (3 / 2) * x ^ 2) := by
    let p0 := planarVec2 x 0
    have hp0 : p0 ∈ {q : EuclideanSpace ℝ (Fin 2) | |q 0| < 1 / Real.sqrt 3} := by
      simpa [p0] using hx
    have heq : attractionRate (simplifiedCubicField (-1) (-1)) =ᶠ[𝓝 p0]
        fun q ↦ -1 + (3 / 2) * q 0 ^ 2 :=
      Filter.Eventually.mono (hU_open.mem_nhds hp0) fig4_attractionRate_near_zero_eq
    have hval := h p0 hp0
    rw [koopmanGenOp_def, heq.fderiv_eq, ← koopmanGenOp_def, heq.eq_of_nhds] at hval
    have hdx := hasFDerivAt_congr_fin_two (3 * p0 0) 0 (hasFDerivAt_add_fin_two
      (hasFDerivAt_const_fin_two (-1) p0) (hasFDerivAt_const_mul_fin_two (3 / 2)
        (hasFDerivAt_pow_fin_two (hasFDerivAt_fst_fin_two p0) 2))) (by simp; ring) (by simp)
    rw [koopmanGenOp_fin_two_of_hasFDerivAt hdx, simplifiedCubicField_apply_zero] at hval
    simp only [p0, planarVec2_zero] at hval; linarith
  have h0 := eval_at 0 (by simp [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)])
  have hhalf : |(1 / 2 : ℝ)| < 1 / Real.sqrt 3 := by
    have hlt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_of_pos (by norm_num),
      one_div_lt_one_div (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    exact hlt
  have h1 := eval_at (1 / 2) hhalf; linarith

theorem fig4_attractionRate_at_one_ne_neg_sign :
    attractionRate (simplifiedCubicField (-1) (-1)) (planarVec2 1 0) = -(3 / 2) ∧
      -(3 / 2 : ℝ) * (-1) * (1 : ℝ) ^ 2 = 3 / 2 := by
  rw [attractionRate_simplifiedCubicField_eq_min]; norm_num

/-- When `0 < lam` and `c < 0`, `attractionRate (simplifiedCubicField lam c)` equals
`(3 / 2) * c * x_1^2 ≤ 0` everywhere, forming a ridge (local max `0`) at `x_1 = 0` rather than a
trench (`main.tex` line 1017 requires `lam < 0` for a trench). -/
theorem simplifiedCubicField_c_neg_ridge_of_pos_lam {lam c : ℝ} (hlam : 0 < lam)
    (hc : c < 0) (p : EuclideanSpace ℝ (Fin 2)) :
    attractionRate (simplifiedCubicField lam c) p = (3 / 2) * c * p 0 ^ 2 ∧
      attractionRate (simplifiedCubicField lam c) p ≤ 0 ∧
      (attractionRate (simplifiedCubicField lam c) p = 0 ↔ p 0 = 0) := by
  have hle : 3 * c * p 0 ^ 2 ≤ lam := by nlinarith [sq_nonneg (p 0)]
  rw [(attractionRate_simplifiedCubicField_eq_pos_iff lam c p).mpr hle]
  refine ⟨rfl, by nlinarith [sq_nonneg (p 0)], ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩⟩
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (by linarith))

end CubicAltAndSimplified

/-! ### 3. Carleman Linearization, Exact Analytic Flow, and Matrix Exponential -/

section CarlemanAndFlow

/-- `3 x 3` Carleman linearization matrix `A` for `simplifiedCubicField lam c`. -/
noncomputable def carlemanMatrix (lam c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![lam / 2, 0, 0; -lam, lam / 2, c; 0, 0, (3 / 2) * lam]

theorem carlemanMatrix_def (lam c : ℝ) :
    carlemanMatrix lam c = !![lam / 2, 0, 0; -lam, lam / 2, c; 0, 0, (3 / 2) * lam] := by rfl

/-- Corrected Carleman lifting observable `y(x_1, x_2) = (x_1, x_2, x_1^3)`. -/
def carlemanLift (p : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ := ![p 0, p 1, p 0 ^ 3]

theorem carlemanLift_def (p : EuclideanSpace ℝ (Fin 2)) :
    carlemanLift p = ![p 0, p 1, p 0 ^ 3] := by rfl

@[simp]
theorem carlemanLift_zero (p : EuclideanSpace ℝ (Fin 2)) : carlemanLift p 0 = p 0 := by rfl

@[simp]
theorem carlemanLift_one (p : EuclideanSpace ℝ (Fin 2)) : carlemanLift p 1 = p 1 := by rfl

@[simp]
theorem carlemanLift_two (p : EuclideanSpace ℝ (Fin 2)) : carlemanLift p 2 = p 0 ^ 3 := by rfl

/-- Printed typo lift `(x_1, x_2, x_2^3)` violating `y' = A y`. -/
def carlemanLiftTypo (p : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ := ![p 0, p 1, p 1 ^ 3]

theorem carlemanLiftTypo_def (p : EuclideanSpace ℝ (Fin 2)) :
    carlemanLiftTypo p = ![p 0, p 1, p 1 ^ 3] := by rfl

private lemma carlemanMatrix_mulVec (lam c x₁ x₂ x₃ : ℝ) :
    carlemanMatrix lam c *ᵥ ![x₁, x₂, x₃] =
      ![(lam / 2) * x₁, -lam * x₁ + (lam / 2) * x₂ + c * x₃, (3 / 2) * lam * x₃] := by
  ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, carlemanMatrix_def]
  fin_cases i <;> simp

/-- Along any orbit `γ` of `simplifiedCubicField lam c`, `carlemanLift ∘ γ` satisfies
`y' = (carlemanMatrix lam c) *ᵥ y`. -/
theorem hasDerivAt_carlemanLift_of_orbit {lam c : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : HasDerivAt γ (simplifiedCubicField lam c (γ t)) t) :
    HasDerivAt (fun τ ↦ carlemanLift (γ τ)) (carlemanMatrix lam c *ᵥ carlemanLift (γ t)) t := by
  have hd0 : HasDerivAt (fun τ ↦ γ τ 0) ((lam / 2) * γ t 0) t := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) 0 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ
    simpa [Function.comp_def] using h
  have hd1 : HasDerivAt (fun τ ↦ γ τ 1) (-lam * γ t 0 + (lam / 2) * γ t 1 + c * γ t 0 ^ 3) t := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) 1 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ
    simpa [Function.comp_def] using h
  have hd2 : HasDerivAt (fun τ ↦ γ τ 0 ^ 3) ((3 / 2) * lam * γ t 0 ^ 3) t :=
    (hd0.pow 3).congr_deriv (by ring)
  rw [carlemanLift_def, carlemanMatrix_mulVec, hasDerivAt_pi]
  intro i; fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

/-- Explicit global analytic flow of `simplifiedCubicField lam c` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def simplifiedCubicFlow (lam c : ℝ) : Flow ℝ (EuclideanSpace ℝ (Fin 2)) :=
  planarExpPolyFlow lam (Polynomial.C c * Polynomial.X ^ 3)

theorem simplifiedCubicFlow_def (lam c : ℝ) :
    simplifiedCubicFlow lam c =
      planarExpPolyFlow lam (Polynomial.C c * Polynomial.X ^ 3) := by rfl

private lemma sum_cubic_expPoly (c lam t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ∑ k ∈ Finset.range ((Polynomial.C c * Polynomial.X ^ 3).natDegree + 1),
        (Polynomial.C c * Polynomial.X ^ 3).coeff k * p 0 ^ k *
          linearExpFactor (((k : ℝ) - 1) * lam / 2) t = c * p 0 ^ 3 * linearExpFactor lam t := by
  by_cases hc : c = 0
  · simp [hc]
  · have hdeg : (Polynomial.C c * Polynomial.X ^ 3).natDegree = 3 := by
      rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X_pow]
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Polynomial.coeff_C_mul_X_pow]; norm_num

@[simp]
theorem simplifiedCubicFlow_apply_zero (lam c t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    simplifiedCubicFlow lam c t p 0 = p 0 * Real.exp ((lam / 2) * t) :=
  planarExpPolyFlow_apply_zero lam (Polynomial.C c * Polynomial.X ^ 3) t p

@[simp]
theorem simplifiedCubicFlow_apply_one_zero (c t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    simplifiedCubicFlow 0 c t p 1 = p 1 + c * p 0 ^ 3 * t := by
  rw [simplifiedCubicFlow_def, planarExpPolyFlow_apply_one, sum_cubic_expPoly, linearExpFactor_def]
  simp

theorem simplifiedCubicFlow_apply_one_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (c t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    simplifiedCubicFlow lam c t p 1 =
      (p 1 - lam * p 0 * t) * Real.exp ((lam / 2) * t) +
        (c * p 0 ^ 3 / lam) * (Real.exp ((3 / 2) * lam * t) - Real.exp ((lam / 2) * t)) := by
  rw [simplifiedCubicFlow_def, planarExpPolyFlow_apply_one, sum_cubic_expPoly]
  have hlin : linearExpFactor lam t = (Real.exp (lam * t) - 1) / lam := by
    rw [linearExpFactor_def]; exact ite_eq_right_iff.mpr fun h ↦ (hlam h).elim
  rw [hlin]
  have hexp : Real.exp ((lam / 2) * t) * Real.exp (lam * t) = Real.exp ((3 / 2) * lam * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp ((lam / 2) * t) *
        (p 1 - lam * p 0 * t + c * p 0 ^ 3 * ((Real.exp (lam * t) - 1) / lam)) =
      (p 1 - lam * p 0 * t) * Real.exp ((lam / 2) * t) + (c * p 0 ^ 3 / lam) *
        (Real.exp ((lam / 2) * t) * Real.exp (lam * t) - Real.exp ((lam / 2) * t)) := by ring
    _ = _ := by rw [hexp]

/-- `simplifiedCubicFlow` differentiates to `simplifiedCubicField` for all `t : ℝ`. -/
theorem hasDerivAt_simplifiedCubicFlow (lam c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun τ ↦ simplifiedCubicFlow lam c τ p)
      (simplifiedCubicField lam c (simplifiedCubicFlow lam c t p)) t := by
  have hd := hasDerivAt_higherOrderFamilyFlow lam (Polynomial.C c * Polynomial.X ^ 3) p t
  have hfun : (fun τ ↦ simplifiedCubicFlow lam c τ p) =
      fun τ ↦ higherOrderFamilyFlow lam (Polynomial.C c * Polynomial.X ^ 3) τ p := by
    rw [simplifiedCubicFlow_def, higherOrderFamilyFlow_def]
  rw [hfun]
  refine hd.congr_deriv (planarVec2_ext ?_ ?_)
  · simp [higherOrderFamilyField_apply_zero, simplifiedCubicField_apply_zero,
      simplifiedCubicFlow_def, higherOrderFamilyFlow_def]
  · simp [higherOrderFamilyField_apply_one, simplifiedCubicField_apply_one,
      simplifiedCubicFlow_def, higherOrderFamilyFlow_def]

theorem hasOrbitOn_simplifiedCubicFlow (lam c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    HasOrbitOn (simplifiedCubicField lam c) Set.univ Set.univ
      (fun t ↦ simplifiedCubicFlow lam c t p) := by
  rw [hasOrbitOn_iff]; exact fun t _ ↦ ⟨Set.mem_univ _, hasDerivAt_simplifiedCubicFlow lam c p t⟩

/-- Exact invariance of `{p | p 0 = 0}` under `simplifiedCubicFlow`. -/
theorem simplifiedCubicFlow_apply_zero_eq_zero_iff (lam c t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    simplifiedCubicFlow lam c t p 0 = 0 ↔ p 0 = 0 := by
  simp [Real.exp_ne_zero]

theorem simplifiedCubicFlow_xAxis_invariant (lam c : ℝ) :
    IsInvariant (simplifiedCubicFlow lam c) {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0} := by
  rw [isInvariant_iff_image]
  rintro t _ ⟨p, hp, rfl⟩
  exact (simplifiedCubicFlow_apply_zero_eq_zero_iff lam c t p).mpr hp

private lemma simplifiedCubicFlow_neg_time (lam c t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    simplifiedCubicFlow lam c (-t) p = simplifiedCubicFlow (-lam) (-c) t p := by
  refine planarVec2_ext ?_ ?_
  · simp only [simplifiedCubicFlow_apply_zero]
    congr 1; ring
  · simp only [simplifiedCubicFlow_def, planarExpPolyFlow_apply_one, sum_cubic_expPoly]
    have hlin : linearExpFactor lam (-t) = -linearExpFactor (-lam) t := by
      rw [linearExpFactor_def, linearExpFactor_def]
      by_cases h1 : lam = 0
      · simp [h1]
      · have h2 : -lam ≠ 0 := neg_ne_zero.mpr h1
        simp only [h1, h2, ↓reduceIte]
        field_simp [h1, h2]
    have hexp : Real.exp ((lam / 2) * -t) = Real.exp ((-lam / 2) * t) := by
      congr 1; ring
    rw [hlin, hexp]
    ring

private lemma tendsto_exp_half_mul_atTop_of_neg {lam : ℝ} (hlam : lam < 0) :
    Tendsto (fun t : ℝ ↦ Real.exp ((lam / 2) * t)) atTop (𝓝 0) := by
  have ha : 0 < -lam / 2 := by linarith
  have hmul : Tendsto (fun t : ℝ ↦ (-lam / 2) * t) atTop atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun t ↦ ?_
  simp only [Function.comp_def]; congr 1; ring

private lemma tendsto_mul_exp_half_mul_atTop_of_neg {lam : ℝ} (hlam : lam < 0) :
    Tendsto (fun t : ℝ ↦ t * Real.exp ((lam / 2) * t)) atTop (𝓝 0) := by
  have ha : 0 < -lam / 2 := by linarith
  have hmul : Tendsto (fun t : ℝ ↦ (-lam / 2) * t) atTop atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id
  have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul
  have hscaled := hpow.const_mul ((-lam / 2)⁻¹)
  rw [mul_zero] at hscaled
  refine hscaled.congr fun t ↦ ?_
  have hne : (-lam / 2 : ℝ) ≠ 0 := ha.ne'
  simp only [Function.comp_def, pow_one]
  calc (-lam / 2)⁻¹ * ((-lam / 2 * t) * Real.exp (-(-lam / 2 * t)))
      = ((-lam / 2)⁻¹ * (-lam / 2)) * (t * Real.exp (-(-lam / 2 * t))) := by ring
    _ = 1 * (t * Real.exp (-(-lam / 2 * t))) := by rw [inv_mul_cancel₀ hne]
    _ = t * Real.exp ((lam / 2) * t) := by rw [one_mul]; congr 2; ring

private lemma tendsto_simplifiedCubicFlow_zero_atTop_of_neg {lam : ℝ} (hlam : lam < 0)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t ↦ simplifiedCubicFlow lam c t p 0) atTop (𝓝 0) := by
  simp_rw [simplifiedCubicFlow_apply_zero]
  simpa only [mul_zero] using (tendsto_exp_half_mul_atTop_of_neg hlam).const_mul (p 0)

private lemma tendsto_simplifiedCubicFlow_one_atTop_of_neg {lam : ℝ} (hlam : lam < 0)
    (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t ↦ simplifiedCubicFlow lam c t p 1) atTop (𝓝 0) := by
  have hlam_ne : lam ≠ 0 := hlam.ne
  have heq : (fun t ↦ simplifiedCubicFlow lam c t p 1) = fun t ↦
      (p 1 - c * p 0 ^ 3 / lam) * Real.exp ((lam / 2) * t) -
        (lam * p 0) * (t * Real.exp ((lam / 2) * t)) +
        (c * p 0 ^ 3 / lam) * Real.exp (((3 * lam) / 2) * t) := by
    ext t
    rw [simplifiedCubicFlow_apply_one_of_ne_zero hlam_ne c t p]
    ring
  rw [heq]
  have h1 := (tendsto_exp_half_mul_atTop_of_neg hlam).const_mul (p 1 - c * p 0 ^ 3 / lam)
  have h2 := (tendsto_mul_exp_half_mul_atTop_of_neg hlam).const_mul (lam * p 0)
  have h3 := (tendsto_exp_half_mul_atTop_of_neg (by linarith : 3 * lam < 0)).const_mul
    (c * p 0 ^ 3 / lam)
  simpa only [mul_zero, sub_zero, add_zero] using (h1.sub h2).add h3

/-- For `lam < 0`, the origin is a globally attracting node of `simplifiedCubicFlow lam c`:
every trajectory converges to `0` as `t → +∞` (`main.tex` line 1010). -/
theorem tendsto_simplifiedCubicFlow_atTop_zero_of_neg {lam : ℝ} (hlam : lam < 0) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t ↦ simplifiedCubicFlow lam c t p) atTop (𝓝 0) := by
  have heq : (fun t ↦ simplifiedCubicFlow lam c t p) = fun t ↦
      simplifiedCubicFlow lam c t p 0 • planarVec2 1 0 +
        simplifiedCubicFlow lam c t p 1 • planarVec2 0 1 := by
    ext t i; fin_cases i <;> simp
  rw [heq]
  have h0 := (tendsto_simplifiedCubicFlow_zero_atTop_of_neg hlam c p).smul_const (planarVec2 1 0)
  have h1 := (tendsto_simplifiedCubicFlow_one_atTop_of_neg hlam c p).smul_const (planarVec2 0 1)
  simpa only [zero_smul, add_zero] using h0.add h1

/-- For `0 < lam`, the origin is a globally repelling node of `simplifiedCubicFlow lam c`:
every trajectory converges to `0` in backward time `t → -∞` (`main.tex` line 1010). -/
theorem tendsto_simplifiedCubicFlow_atBot_zero_of_pos {lam : ℝ} (hlam : 0 < lam) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun t ↦ simplifiedCubicFlow lam c t p) atBot (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ ↦ -t) atBot atTop := by
    have h := (Filter.tendsto_const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)).mpr tendsto_id
    refine h.congr fun t ↦ ?_; simp
  have hcomp := (tendsto_simplifiedCubicFlow_atTop_zero_of_neg (neg_neg_of_pos hlam) (-c) p).comp
    hneg
  refine hcomp.congr fun t ↦ ?_
  simp only [Function.comp_def, ← simplifiedCubicFlow_neg_time, neg_neg]

/-- For `lam < 0` and any initial condition off the `x_2`-axis (`p 0 ≠ 0`), `x_1(t) / x_2(t) → 0`
as `t → +∞`, showing that trajectories approach the origin tangent to the fastest stable
direction (the `x_2`-axis `{x_1 = 0}`, `main.tex` line 1017 and Figure 4). -/
theorem tendsto_simplifiedCubicFlow_coord_ratio_atTop_zero_of_neg {lam : ℝ} (hlam : lam < 0)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p 0 ≠ 0) :
    Tendsto (fun t ↦ simplifiedCubicFlow lam c t p 0 / simplifiedCubicFlow lam c t p 1)
      atTop (𝓝 0) := by
  have hlam_ne : lam ≠ 0 := hlam.ne
  have hexp_lam : Tendsto (fun t : ℝ ↦ Real.exp (lam * t)) atTop (𝓝 0) := by
    have h := tendsto_exp_half_mul_atTop_of_neg (by linarith : 2 * lam < 0)
    refine h.congr fun t ↦ ?_
    congr 1; ring
  have hnum : Tendsto (fun t : ℝ ↦ p 0 * t⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (p 0)
  have hden1 : Tendsto (fun t : ℝ ↦ p 1 * t⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (p 1)
  have hden2 : Tendsto (fun t : ℝ ↦ (c * p 0 ^ 3 / lam) * (Real.exp (lam * t) - 1) * t⁻¹)
      atTop (𝓝 0) := by
    have hsub := hexp_lam.sub_const (1 : ℝ)
    have hmul := (hsub.const_mul (c * p 0 ^ 3 / lam)).mul tendsto_inv_atTop_zero
    simpa only [zero_sub, mul_neg, mul_one, mul_zero] using hmul
  have hden : Tendsto (fun t : ℝ ↦
      p 1 * t⁻¹ - lam * p 0 + (c * p 0 ^ 3 / lam) * (Real.exp (lam * t) - 1) * t⁻¹)
      atTop (𝓝 (-(lam * p 0))) := by
    have h := (hden1.sub_const (lam * p 0)).add hden2
    simpa only [zero_sub, add_zero] using h
  have hden_ne : -(lam * p 0) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hlam_ne hp0)
  have hdiv : Tendsto (fun t : ℝ ↦ (p 0 * t⁻¹) /
      (p 1 * t⁻¹ - lam * p 0 + (c * p 0 ^ 3 / lam) * (Real.exp (lam * t) - 1) * t⁻¹))
      atTop (𝓝 0) := by
    have hd := hnum.div hden hden_ne
    rw [zero_div] at hd
    exact hd
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht_ne : t ≠ 0 := ht.ne'
  have hexp_ne : Real.exp ((lam / 2) * t) ≠ 0 := Real.exp_ne_zero _
  have hscale_ne : t * Real.exp ((lam / 2) * t) ≠ 0 := mul_ne_zero ht_ne hexp_ne
  rw [simplifiedCubicFlow_apply_zero, simplifiedCubicFlow_apply_one_of_ne_zero hlam_ne c t p]
  have h0 : p 0 * Real.exp ((lam / 2) * t) =
      (p 0 * t⁻¹) * (t * Real.exp ((lam / 2) * t)) := by
    field_simp [ht_ne]
  have h1 : (p 1 - lam * p 0 * t) * Real.exp ((lam / 2) * t) +
      (c * p 0 ^ 3 / lam) * (Real.exp ((3 / 2) * lam * t) - Real.exp ((lam / 2) * t)) =
      (p 1 * t⁻¹ - lam * p 0 + (c * p 0 ^ 3 / lam) * (Real.exp (lam * t) - 1) * t⁻¹) *
        (t * Real.exp ((lam / 2) * t)) := by
    have hexp_split : Real.exp ((3 / 2) * lam * t) =
        Real.exp ((lam / 2) * t) * Real.exp (lam * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    field_simp [ht_ne, hlam_ne]
  rw [h0, h1, mul_div_mul_right _ _ hscale_ne]

/-- For `0 < lam` and any initial condition off the `x_2`-axis (`p 0 ≠ 0`), `x_1(t) / x_2(t) → 0`
as `t → -∞`, showing backward-time tangency to the fastest unstable direction (the `x_2`-axis
`{x_1 = 0}`, `main.tex` line 1017). -/
theorem tendsto_simplifiedCubicFlow_coord_ratio_atBot_zero_of_pos {lam : ℝ} (hlam : 0 < lam)
    (c : ℝ) {p : EuclideanSpace ℝ (Fin 2)} (hp0 : p 0 ≠ 0) :
    Tendsto (fun t ↦ simplifiedCubicFlow lam c t p 0 / simplifiedCubicFlow lam c t p 1)
      atBot (𝓝 0) := by
  have hneg : Tendsto (fun t : ℝ ↦ -t) atBot atTop := by
    have h := (Filter.tendsto_const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)).mpr tendsto_id
    refine h.congr fun t ↦ ?_; simp
  have hcomp := (tendsto_simplifiedCubicFlow_coord_ratio_atTop_zero_of_neg
    (neg_neg_of_pos hlam) (-c) hp0).comp hneg
  refine hcomp.congr fun t ↦ ?_
  simp only [Function.comp_def, ← simplifiedCubicFlow_neg_time, neg_neg]

/-- Counterexample showing the `x_2^3` typo lift fails the Carleman ODE `y' = A y` at
`(lam, c) = (0, 1)`, `p = (1, 1)`. -/
theorem not_hasDerivAt_carlemanLiftTypo :
    ¬ HasDerivAt (fun t ↦ carlemanLiftTypo (simplifiedCubicFlow 0 1 t (planarVec2 1 1)))
      (carlemanMatrix 0 1 *ᵥ
        carlemanLiftTypo (simplifiedCubicFlow 0 1 0 (planarVec2 1 1))) 0 := by
  intro h
  have h2 : HasDerivAt (fun t ↦ carlemanLiftTypo (simplifiedCubicFlow 0 1 t (planarVec2 1 1)) 2)
      ((carlemanMatrix 0 1 *ᵥ
        carlemanLiftTypo (simplifiedCubicFlow 0 1 0 (planarVec2 1 1))) 2) 0 := by
    have hp :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt
        0 h
    simpa [Function.comp_def] using hp
  have h2' : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 3)
      ((carlemanMatrix 0 1 *ᵥ
        carlemanLiftTypo (simplifiedCubicFlow 0 1 0 (planarVec2 1 1))) 2) 0 :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [carlemanLiftTypo_def])
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 3) 3 0 := by
    have hd := ((hasDerivAt_id (0 : ℝ)).const_add 1).pow 3
    exact hd.congr_deriv (by norm_num)
  have heq := h2'.unique hderiv
  have hmat : (carlemanMatrix 0 1 *ᵥ
      carlemanLiftTypo (simplifiedCubicFlow 0 1 0 (planarVec2 1 1))) 2 = 0 := by
    simp [carlemanLiftTypo_def, carlemanMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linarith

/-- `carlemanLift` has linear matrix infinitesimal generator `A *ᵥ carlemanLift`. -/
theorem hasKoopmanGenerator_carlemanLift_simplifiedCubicFlow (lam c : ℝ) :
    Dynamics.Semigroup.HasKoopmanGenerator (simplifiedCubicFlow lam c) carlemanLift
      (fun p ↦ carlemanMatrix lam c *ᵥ carlemanLift p) := by
  intro p
  have h := hasDerivAt_carlemanLift_of_orbit (hasDerivAt_simplifiedCubicFlow lam c p 0)
  rw [(simplifiedCubicFlow lam c).map_zero_apply p] at h
  exact h.hasDerivWithinAt

/-- Exact Carleman matrix-exponential flow identity `y(t) = exp(t A) y(0)` for all `t : ℝ`. -/
theorem carlemanLift_simplifiedCubicFlow_eq_exp_mulVec (lam c t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    carlemanLift (simplifiedCubicFlow lam c t p) =
      NormedSpace.exp (t • carlemanMatrix lam c) *ᵥ carlemanLift p := by
  have hnonneg : ∀ ⦃s : ℝ⦄, 0 ≤ s → ∀ q : EuclideanSpace ℝ (Fin 2),
      carlemanLift (simplifiedCubicFlow lam c s q) =
        NormedSpace.exp (s • carlemanMatrix lam c) *ᵥ carlemanLift q := by
    intro s hs q
    refine (simplifiedCubicFlow lam c).isSemiflow.eq_exp_matrix_mulVec_of_hasKoopmanGenerator
      ?_ (hasKoopmanGenerator_carlemanLift_simplifiedCubicFlow lam c) hs q
    intro x
    refine Continuous.continuousOn (continuous_pi fun i ↦ ?_)
    fin_cases i
    · change Continuous fun τ ↦ carlemanLift (simplifiedCubicFlow lam c τ x) 0
      simp only [carlemanLift_zero, simplifiedCubicFlow_apply_zero]
      exact (continuous_id.const_mul (lam / 2)).rexp.const_mul (x 0)
    · change Continuous fun τ ↦ carlemanLift (simplifiedCubicFlow lam c τ x) 1
      simp only [carlemanLift_one, simplifiedCubicFlow_def, planarExpPolyFlow_apply_one,
        sum_cubic_expPoly]
      exact (continuous_id.const_mul (lam / 2)).rexp.mul
        ((continuous_const.sub (continuous_id.const_mul (lam * x 0))).add
          ((continuous_linearExpFactor lam).const_mul (c * x 0 ^ 3)))
    · change Continuous fun τ ↦ carlemanLift (simplifiedCubicFlow lam c τ x) 2
      simp only [carlemanLift_two, simplifiedCubicFlow_apply_zero]
      exact ((continuous_id.const_mul (lam / 2)).rexp.const_mul (x 0)).pow 3
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg ht p
  · have hback := hnonneg (neg_nonneg.mpr ht.le) (simplifiedCubicFlow lam c t p)
    rw [← (simplifiedCubicFlow lam c).map_add (-t) t p, neg_add_cancel,
      (simplifiedCubicFlow lam c).map_zero_apply p] at hback
    have hmul := congrArg (fun v ↦ NormedSpace.exp (t • carlemanMatrix lam c) *ᵥ v) hback
    have hcomm : Commute (t • carlemanMatrix lam c) ((-t) • carlemanMatrix lam c) :=
      ((Commute.refl (carlemanMatrix lam c)).smul_left t).smul_right (-t)
    rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at hmul
    exact hmul.symm

/-- Every monomial `x_1^n` is a Koopman eigenfunction with eigenvalue `n * (lam / 2)`. -/
theorem isKoopmanPDE_simplifiedCubicField_pow (lam c : ℝ) (n : ℕ) :
    IsKoopmanPDE (simplifiedCubicField lam c) Set.univ ((n : ℝ) * (lam / 2))
      (fun p ↦ p 0 ^ n) := by
  rw [isKoopmanPDE_iff]; intro p _
  have hd := hasFDerivAt_congr_fin_two ((n : ℝ) * p 0 ^ (n - 1)) 0
    (hasFDerivAt_pow_fin_two (hasFDerivAt_fst_fin_two p) n) (by simp) (by simp)
  rw [koopmanGenOp_fin_two_of_hasFDerivAt hd, simplifiedCubicField_apply_zero]
  cases n with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

theorem koopmanOp_simplifiedCubicFlow_pow (lam c : ℝ) (n : ℕ) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.Semigroup.koopmanOp (simplifiedCubicFlow lam c) t (fun q ↦ q 0 ^ n) p =
      Real.exp (((n : ℝ) * (lam / 2)) * t) * p 0 ^ n := by
  simp only [Dynamics.Semigroup.koopmanOp_apply, simplifiedCubicFlow_apply_zero, mul_pow]
  rw [← Real.exp_nat_mul]; ring_nf

/-- For any constant `gamma`, `gamma * x_1^2` is a Koopman eigenfunction with eigenvalue `lam`. -/
theorem koopmanOp_simplifiedCubicFlow_smul_sq (lam c gamma t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.Semigroup.koopmanOp (simplifiedCubicFlow lam c) t (fun q ↦ gamma * q 0 ^ 2) p =
      Real.exp (lam * t) * (gamma * p 0 ^ 2) := by
  have h2 := koopmanOp_simplifiedCubicFlow_pow lam c 2 t p
  simp only [Dynamics.Semigroup.koopmanOp_apply] at h2 ⊢
  have hcoef : ((2 : ℕ) : ℝ) * (lam / 2) * t = lam * t := by ring
  rw [h2, hcoef]; ring

theorem isKoopmanGenEigenfunction_simplifiedCubicFlow_smul_sq (lam c gamma : ℝ) :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction (simplifiedCubicFlow lam c)
      (fun p ↦ gamma * p 0 ^ 2) lam :=
  isKoopmanGenEigenfunction_of_isKoopmanPDE
    (fun x ↦ (simplifiedCubicFlow lam c).map_zero_apply x)
    (fun x ↦ by
      simpa only [(simplifiedCubicFlow lam c).map_zero_apply] using
        hasDerivAt_simplifiedCubicFlow lam c x 0)
    (fun x ↦ ((EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt.pow 2).const_mul gamma)
    (isKoopmanPDE_simplifiedCubicField_smul_sq lam c gamma)

/-- Explicit `koopmanOp` evolution for `(3/2) * c * x_1^2` with eigenvalue `lam`. -/
theorem koopmanOp_simplifiedCubicFlow_attracting_cand (lam c t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.Semigroup.koopmanOp (simplifiedCubicFlow lam c) t
        (fun q ↦ (3 / 2) * c * q 0 ^ 2) p =
      Real.exp (lam * t) * ((3 / 2) * c * p 0 ^ 2) :=
  koopmanOp_simplifiedCubicFlow_smul_sq lam c ((3 / 2) * c) t p

end CarlemanAndFlow

end Papers.arxiv_2109_12163
