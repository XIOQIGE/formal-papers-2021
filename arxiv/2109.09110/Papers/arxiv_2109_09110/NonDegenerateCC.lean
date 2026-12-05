module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Moczurad, Piotr Zgliczyński,
   "Central configurations on the plane with $N$ heavy and $k$ light bodies", arXiv:2109.09110
   (v1), https://arxiv.org/abs/2109.09110, DOI: https://doi.org/10.1016/j.cnsns.2022.106533.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2109_09110.NormalizedCC

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smoothness, Rotational Kernel, Non-Degenerate CCs, and Center-of-Mass Rank Reduction

This module develops openness and $C^r$ ($r \le \omega$) smoothness on the collision-free
configuration space, linear-isometry and permutation equivariance of central-configuration
Jacobians, the infinitesimal $\mathrm{SO}(2)$ rotational kernel, non-degenerate normalized central
configurations, and center-of-mass Jacobian rank reduction, formalizing Section 3.1 and
Section 3.1.1 (``, ``) of Moczurad and Zgliczyński,
*Central configurations on the plane with $N$ heavy and $k$ light bodies* (`arXiv:2109.09110v1`).

## Main declarations

- `isOpen_isCollisionFree`, `contDiffAt_newtonianGrad`, `contDiffAt_ccVectorField`,
  `contDiffAt_ccResidual`, `contDiffAt_ccVectorFieldRed`, `contDiffAt_ccResidualRed`: openness and
  $C^r$ ($r \le \omega$) smoothness of full and center-of-mass-reduced gravitational operators.
- `fderiv_ccVectorField_comp_linearIsometryEquiv_apply`,
  `fderiv_ccResidualRed_comp_linearIsometryEquiv_apply`,
  `fderiv_ccVectorField_comp_equiv_apply`, `fderiv_ccVectorField_planarJ_eq_zero`,
  `fderiv_ccResidualRed_planarJ_eq_zero`: equivariance of Fréchet derivatives and vanishing along
  the infinitesimal $\mathrm{SO}(2)$ rotation generator.
- `IsNonDegenerateCC`, `isNonDegenerateCC_planar_iff`, `two_le_of_isNonDegenerateCC_planar`,
  `finrank_range_fderiv_ccVectorField_planar_le`: non-degenerate normalized central configurations
  ($\mathrm{rank}\, DF(q) = dn - \dim \mathrm{SO}(d)$), $n \ge 2$ bound, symmetries, and general
  planar upper rank bound $2n - 1$.
- `rank_fderiv_ccVectorField_eq_add`, `rank_fderiv_ccVectorFieldRed`,
  `rank_fderiv_ccResidualRed_eq`: center-of-mass Jacobian rank reduction.

## Source correspondence

From `loc-pot-main.tex`:
- `` (Definition 2, Section 3.1): `IsNonDegenerateCC`,
  `isNonDegenerateCC_planar_iff`, `two_le_of_isNonDegenerateCC_planar`,
  `finrank_range_fderiv_ccVectorField_planar_le`.
- `` (Lemma 1, Section 3.1.1): `rank_fderiv_ccVectorField_eq_add`,
  `rank_fderiv_ccVectorFieldRed`, `rank_fderiv_ccResidualRed_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09110

open Dynamics

open scoped InnerProductSpace

/-! ### Openness of collision-free configurations and $C^\infty$/analytic smoothness -/

section OpenCollisionFree

/-- The set of collision-free $n$-body configurations in any Hausdorff topological space is open. -/
theorem isOpen_isCollisionFree {n : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E] :
    IsOpen {q : Fin n → E | IsCollisionFree q} := by
  have heq : {q : Fin n → E | IsCollisionFree q} =
      ⋂ (a : Fin n) (b : Fin n), {q : Fin n → E | a ≠ b → q a ≠ q b} := by
    ext q; simp [isCollisionFree_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦ ?_
  by_cases hab : a ≠ b
  · simpa [hab] using isOpen_ne_fun (continuous_apply a) (continuous_apply b)
  · simp [hab]

end OpenCollisionFree

section Smoothness

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : WithTop ℕ∞}

private def initCLM (k : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (Fin (k + 1) → F) →L[ℝ] (Fin k → F) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.castSucc

private lemma contDiffAt_comExtend (m : Fin (k + 1) → ℝ) (q' : Fin k → E) :
    ContDiffAt ℝ r (comExtend m : (Fin k → E) → Fin (k + 1) → E) q' := by
  rw [← coe_comExtendCLM]; exact (comExtendCLM (E := E) m).contDiff.contDiffAt

/-- Smoothness ($C^r$ for every $r \le \omega$) of `Dynamics.newtonianGrad` at any collision-free
configuration on a real inner-product space. -/
theorem contDiffAt_newtonianGrad (m : Fin n → ℝ) {q : Fin n → E} (hq : IsCollisionFree q) :
    ContDiffAt ℝ r (newtonianGrad m) q := by
  let projE := fun a : Fin n ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) a
  rw [contDiffAt_pi]
  intro i
  rw [funext fun y ↦ newtonianGrad_apply m y i]
  refine ContDiffAt.sum fun j hj ↦ ?_
  have hij : j ≠ i := (Finset.mem_erase.mp hj).1
  have hsub_ij : ContDiffAt ℝ r (fun y : Fin n → E ↦ y i - y j) q :=
    (projE i).contDiff.contDiffAt.sub (projE j).contDiff.contDiffAt
  have hsub_ji : ContDiffAt ℝ r (fun y : Fin n → E ↦ y j - y i) q :=
    (projE j).contDiff.contDiffAt.sub (projE i).contDiff.contDiffAt
  have hnorm : ContDiffAt ℝ r (fun y : Fin n → E ↦ ‖y i - y j‖ ^ 3) q :=
    (hsub_ij.norm ℝ (hq.sub_ne_zero hij.symm)).pow 3
  exact (contDiffAt_const.div hnorm (pow_ne_zero 3 (hq.norm_sub_ne_zero hij.symm))).smul hsub_ji

lemma differentiableAt_newtonianGrad (m : Fin n → ℝ) {q : Fin n → E} (hq : IsCollisionFree q) :
    DifferentiableAt ℝ (newtonianGrad m) q :=
  (contDiffAt_newtonianGrad (r := 1) m hq).differentiableAt one_ne_zero

/-- Smoothness ($C^r$ for every $r \le \omega$) of `ccVectorField` at any collision-free
configuration. -/
theorem contDiffAt_ccVectorField (m : Fin n → ℝ) {q : Fin n → E} (hq : IsCollisionFree q) :
    ContDiffAt ℝ r (ccVectorField m) q := by
  rw [show ccVectorField m = fun y : Fin n → E ↦ y + newtonianGrad m y from
    funext (ccVectorField_def m)]
  exact contDiffAt_id.add (contDiffAt_newtonianGrad m hq)

lemma differentiableAt_ccVectorField (m : Fin n → ℝ) {q : Fin n → E} (hq : IsCollisionFree q) :
    DifferentiableAt ℝ (ccVectorField m) q :=
  (contDiffAt_ccVectorField (r := 1) m hq).differentiableAt one_ne_zero

/-- Smoothness ($C^r$ for every $r \le \omega$) of `ccResidual` at any collision-free
configuration. -/
theorem contDiffAt_ccResidual (m : Fin n → ℝ) {q : Fin n → E} (hq : IsCollisionFree q) :
    ContDiffAt ℝ r (ccResidual m) q := by
  rw [contDiffAt_pi]
  intro i
  rw [funext fun y ↦ ccResidual_apply_eq_smul_ccVectorField m y i]
  exact contDiffAt_const.smul ((contDiffAt_pi.mp (contDiffAt_ccVectorField m hq)) i)

lemma differentiableAt_ccResidual (m : Fin n → ℝ) {q : Fin n → E} (hq : IsCollisionFree q) :
    DifferentiableAt ℝ (ccResidual m) q :=
  (contDiffAt_ccResidual (r := 1) m hq).differentiableAt one_ne_zero

/-- Smoothness ($C^r$ for every $r \le \omega$) of `ccVectorFieldRed` at any reduced
configuration whose center-of-mass extension is collision-free. -/
theorem contDiffAt_ccVectorFieldRed (m : Fin (k + 1) → ℝ) {q' : Fin k → E}
    (hq : IsCollisionFree (comExtend m q')) :
    ContDiffAt ℝ r (ccVectorFieldRed m) q' := by
  have hfun : ccVectorFieldRed m = (initCLM k E ∘ ccVectorField m) ∘ comExtend m := by
    ext y i; simp [initCLM, ccVectorFieldRed_apply]
  rw [hfun]
  exact ((initCLM k E).contDiff.contDiffAt.comp (comExtend m q')
    (contDiffAt_ccVectorField m hq)).comp q' (contDiffAt_comExtend m q')

lemma differentiableAt_ccVectorFieldRed (m : Fin (k + 1) → ℝ) {q' : Fin k → E}
    (hq : IsCollisionFree (comExtend m q')) :
    DifferentiableAt ℝ (ccVectorFieldRed m) q' :=
  (contDiffAt_ccVectorFieldRed (r := 1) m hq).differentiableAt one_ne_zero

/-- Smoothness ($C^r$ for every $r \le \omega$) of `ccResidualTilde` at any reduced
configuration whose center-of-mass extension is collision-free. -/
theorem contDiffAt_ccResidualTilde (m : Fin (k + 1) → ℝ) {q' : Fin k → E}
    (hq : IsCollisionFree (comExtend m q')) :
    ContDiffAt ℝ r (ccResidualTilde m) q' := by
  rw [show ccResidualTilde m = ccResidual m ∘ comExtend m from funext (ccResidualTilde_def m)]
  exact (contDiffAt_ccResidual m hq).comp q' (contDiffAt_comExtend m q')

lemma differentiableAt_ccResidualTilde (m : Fin (k + 1) → ℝ) {q' : Fin k → E}
    (hq : IsCollisionFree (comExtend m q')) :
    DifferentiableAt ℝ (ccResidualTilde m) q' :=
  (contDiffAt_ccResidualTilde (r := 1) m hq).differentiableAt one_ne_zero

/-- Smoothness ($C^r$ for every $r \le \omega$) of `ccResidualRed` at any reduced
configuration whose center-of-mass extension is collision-free. -/
theorem contDiffAt_ccResidualRed (m : Fin (k + 1) → ℝ) {q' : Fin k → E}
    (hq : IsCollisionFree (comExtend m q')) :
    ContDiffAt ℝ r (ccResidualRed m) q' := by
  have hfun : ccResidualRed m = initCLM k E ∘ ccResidualTilde m := by
    ext y i; simp [initCLM, ccResidualRed_apply]
  rw [hfun]
  exact (initCLM k E).contDiff.contDiffAt.comp q' (contDiffAt_ccResidualTilde m hq)

lemma differentiableAt_ccResidualRed (m : Fin (k + 1) → ℝ) {q' : Fin k → E}
    (hq : IsCollisionFree (comExtend m q')) :
    DifferentiableAt ℝ (ccResidualRed m) q' :=
  (contDiffAt_ccResidualRed (r := 1) m hq).differentiableAt one_ne_zero

end Smoothness

/-! ### Equivariance of Fréchet derivatives and infinitesimal $\mathrm{SO}(2)$ kernel -/

section EquivarianceAndKernel

private lemma fderiv_conj_cle {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (e₁ : E₁ ≃L[ℝ] E₂) (e₂ : F₁ ≃L[ℝ] F₂) {f : E₁ → F₁} {g : E₂ → F₂}
    (hcomm : g ∘ e₁ = e₂ ∘ f) (x : E₁) :
    (fderiv ℝ g (e₁ x)).comp (e₁ : E₁ →L[ℝ] E₂) =
      (e₂ : F₁ →L[ℝ] F₂).comp (fderiv ℝ f x) := by
  have hf := congr_arg (fun h : E₁ → F₂ ↦ fderiv ℝ h x) hcomm
  rwa [e₁.comp_right_fderiv, e₂.comp_fderiv] at hf

private lemma finrank_range_fderiv_conj_cle {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (e₁ : E₁ ≃L[ℝ] E₂) (e₂ : F₁ ≃L[ℝ] F₂) {f : E₁ → F₁} {g : E₂ → F₂}
    (hcomm : g ∘ e₁ = e₂ ∘ f) (x : E₁) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ g (e₁ x)).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) := by
  have hf := fderiv_conj_cle e₁ e₂ hcomm x
  have hsurj : LinearMap.range e₁.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr e₁.surjective
  have hrange : LinearMap.range (fderiv ℝ g (e₁ x)).toLinearMap =
      Submodule.map e₂.toLinearEquiv.toLinearMap (LinearMap.range (fderiv ℝ f x).toLinearMap) := by
    calc LinearMap.range (fderiv ℝ g (e₁ x)).toLinearMap
        = LinearMap.range ((fderiv ℝ g (e₁ x)).toLinearMap.comp e₁.toLinearMap) := by
            rw [LinearMap.range_comp, hsurj, Submodule.map_top]
      _ = LinearMap.range (e₂.toLinearMap.comp (fderiv ℝ f x).toLinearMap) :=
            congr_arg LinearMap.range (congr_arg ContinuousLinearMap.toLinearMap hf)
      _ = Submodule.map e₂.toLinearEquiv.toLinearMap
            (LinearMap.range (fderiv ℝ f x).toLinearMap) := LinearMap.range_comp _ _
  rw [hrange]
  exact LinearEquiv.finrank_map_eq e₂.toLinearEquiv _

private noncomputable def piLinearIsometryCLE (n : ℕ) {F E : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : F ≃ₗᵢ[ℝ] E) : (Fin n → F) ≃L[ℝ] (Fin n → E) where
  toFun v := ι ∘ v
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  invFun w := ι.symm ∘ w
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  continuous_toFun := continuous_pi fun i ↦ ι.continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ ι.symm.continuous.comp (continuous_apply i)

private def piPermCLE {n : ℕ} (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Fin n ≃ Fin n) : (Fin n → E) ≃L[ℝ] (Fin n → E) where
  toFun v := v ∘ σ
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  invFun w := w ∘ σ.symm
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (σ i)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ.symm i)

/-- Extension of a permutation of the first $k$ bodies to `Fin (k + 1)` fixing `Fin.last k`. -/
def liftInitPerm {k : ℕ} (τ : Fin k ≃ Fin k) : Fin (k + 1) ≃ Fin (k + 1) where
  toFun := Fin.lastCases (Fin.last k) (fun i ↦ (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last k) (fun i ↦ (τ.symm i).castSucc)
  left_inv j := by refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
  right_inv j := by refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp

@[simp, grind =]
lemma liftInitPerm_castSucc {k : ℕ} (τ : Fin k ≃ Fin k) (i : Fin k) :
    liftInitPerm τ i.castSucc = (τ i).castSucc := by simp [liftInitPerm]

@[simp, grind =]
lemma liftInitPerm_last {k : ℕ} (τ : Fin k ≃ Fin k) :
    liftInitPerm τ (Fin.last k) = Fin.last k := by simp [liftInitPerm]

section LinearIsometryEquivFDeriv

variable {n k : ℕ} {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equivariance of `fderiv ℝ (ccVectorField m)` under post-composition with a real linear
isometric equivalence. -/
theorem fderiv_ccVectorField_comp_linearIsometryEquiv_apply (ι : F ≃ₗᵢ[ℝ] E) (m : Fin n → ℝ)
    (q v : Fin n → F) :
    fderiv ℝ (ccVectorField m) (ι ∘ q) (ι ∘ v) = ι ∘ fderiv ℝ (ccVectorField m) q v :=
  congr_arg (· v) (fderiv_conj_cle (piLinearIsometryCLE n ι) (piLinearIsometryCLE n ι)
    (funext fun y ↦ ccVectorField_comp_linearIsometry ι.toLinearIsometry m y) q)

/-- Equivariance of `fderiv ℝ (ccVectorFieldRed m)` under post-composition with a real linear
isometric equivalence. -/
theorem fderiv_ccVectorFieldRed_comp_linearIsometryEquiv_apply (ι : F ≃ₗᵢ[ℝ] E)
    (m : Fin (k + 1) → ℝ) (q' v : Fin k → F) :
    fderiv ℝ (ccVectorFieldRed m) (ι ∘ q') (ι ∘ v) = ι ∘ fderiv ℝ (ccVectorFieldRed m) q' v :=
  congr_arg (· v) (fderiv_conj_cle (piLinearIsometryCLE k ι) (piLinearIsometryCLE k ι)
    (funext fun y ↦ ccVectorFieldRed_comp_linearIsometry ι.toLinearIsometry m y) q')

/-- Equivariance of `fderiv ℝ (ccResidualRed m)` under post-composition with a real linear
isometric equivalence. -/
theorem fderiv_ccResidualRed_comp_linearIsometryEquiv_apply (ι : F ≃ₗᵢ[ℝ] E)
    (m : Fin (k + 1) → ℝ) (q' v : Fin k → F) :
    fderiv ℝ (ccResidualRed m) (ι ∘ q') (ι ∘ v) = ι ∘ fderiv ℝ (ccResidualRed m) q' v :=
  congr_arg (· v) (fderiv_conj_cle (piLinearIsometryCLE k ι) (piLinearIsometryCLE k ι)
    (funext fun y ↦ ccResidualRed_comp_linearIsometry ι.toLinearIsometry m y) q')

/-- Linear-isometric equivalences preserve the Jacobian rank of `ccVectorField`. -/
theorem rank_fderiv_ccVectorField_comp_linearIsometryEquiv (ι : F ≃ₗᵢ[ℝ] E) (m : Fin n → ℝ)
    (q : Fin n → F) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) (ι ∘ q)).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) q).toLinearMap) :=
  finrank_range_fderiv_conj_cle (piLinearIsometryCLE n ι) (piLinearIsometryCLE n ι)
    (funext fun y ↦ ccVectorField_comp_linearIsometry ι.toLinearIsometry m y) q

/-- Equivariance of `fderiv ℝ (ccVectorField m)` under body permutations. -/
theorem fderiv_ccVectorField_comp_equiv_apply (σ : Fin n ≃ Fin n) (m : Fin n → ℝ)
    (q v : Fin n → E) :
    fderiv ℝ (ccVectorField (m ∘ σ)) (q ∘ σ) (v ∘ σ) =
      fderiv ℝ (ccVectorField m) q v ∘ σ :=
  congr_arg (· v) (fderiv_conj_cle (piPermCLE E σ) (piPermCLE E σ)
    (funext fun y ↦ ccVectorField_comp_equiv σ m y) q)

/-- Body permutations preserve the Jacobian rank of `ccVectorField`. -/
theorem rank_fderiv_ccVectorField_comp_equiv (σ : Fin n ≃ Fin n) (m : Fin n → ℝ)
    (q : Fin n → E) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField (m ∘ σ)) (q ∘ σ)).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) q).toLinearMap) :=
  finrank_range_fderiv_conj_cle (piPermCLE E σ) (piPermCLE E σ)
    (funext fun y ↦ ccVectorField_comp_equiv σ m y) q

lemma comExtend_comp_liftInitPerm (τ : Fin k ≃ Fin k) (m : Fin (k + 1) → ℝ) (q' : Fin k → E) :
    comExtend (m ∘ liftInitPerm τ) (q' ∘ τ) = comExtend m q' ∘ liftInitPerm τ := by
  ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [comExtend_last, Function.comp_apply, liftInitPerm_last, comLastBody_def,
      liftInitPerm_castSucc]
    congr 1; exact Equiv.sum_comp τ (fun i ↦ m i.castSucc • q' i)
  · simp

lemma ccResidualRed_comp_liftInitPerm (τ : Fin k ≃ Fin k) (m : Fin (k + 1) → ℝ) (q' : Fin k → E) :
    ccResidualRed (m ∘ liftInitPerm τ) (q' ∘ τ) = ccResidualRed m q' ∘ τ := by
  ext i; rw [ccResidualRed_apply, ccResidualTilde_apply, comExtend_comp_liftInitPerm,
    ccResidual_comp_equiv]; simp

/-- Equivariance of `fderiv ℝ (ccResidualRed m)` under permutations of the first $k$ bodies. -/
theorem fderiv_ccResidualRed_comp_equiv_apply (τ : Fin k ≃ Fin k) (m : Fin (k + 1) → ℝ)
    (q' v : Fin k → E) :
    fderiv ℝ (ccResidualRed (m ∘ liftInitPerm τ)) (q' ∘ τ) (v ∘ τ) =
      fderiv ℝ (ccResidualRed m) q' v ∘ τ :=
  congr_arg (· v) (fderiv_conj_cle (piPermCLE E τ) (piPermCLE E τ)
    (funext fun y ↦ ccResidualRed_comp_liftInitPerm τ m y) q')

end LinearIsometryEquivFDeriv

section LinearIsometryFDeriv

variable {n k : ℕ} {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma fderiv_comp_clm_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) {f : E₁ → E₁} {g : E₂ → E₂} {x : E₁}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (L x))
    (hcomm : g ∘ L = L ∘ f) (v : E₁) :
    fderiv ℝ g (L x) (L v) = L (fderiv ℝ f x v) := by
  have hd₁ : HasFDerivAt (g ∘ L) ((fderiv ℝ g (L x)).comp L) x :=
    hg.hasFDerivAt.comp x L.hasFDerivAt
  have hd₂ : HasFDerivAt (L ∘ f) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  rw [hcomm] at hd₁
  exact congr_arg (· v) (hd₁.unique hd₂)

/-- Equivariance of `fderiv ℝ (ccVectorField m)` along any real linear isometry at a collision-free
configuration. -/
theorem fderiv_ccVectorField_comp_linearIsometry_apply (ι : F →ₗᵢ[ℝ] E) (m : Fin n → ℝ)
    {q : Fin n → F} (hq : IsCollisionFree q) (v : Fin n → F) :
    fderiv ℝ (ccVectorField m) (ι ∘ q) (ι ∘ v) = ι ∘ fderiv ℝ (ccVectorField m) q v := by
  let L : (Fin n → F) →L[ℝ] (Fin n → E) :=
    ContinuousLinearMap.pi fun i ↦ ι.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
  exact fderiv_comp_clm_eq L (differentiableAt_ccVectorField m hq)
    (differentiableAt_ccVectorField m ((isCollisionFree_comp_linearIsometry_iff ι).mpr hq))
    (funext fun y ↦ ccVectorField_comp_linearIsometry ι m y) v

/-- Equivariance of `fderiv ℝ (ccResidualRed m)` along any real linear isometry when the
center-of-mass extension is collision-free. -/
theorem fderiv_ccResidualRed_comp_linearIsometry_apply (ι : F →ₗᵢ[ℝ] E) (m : Fin (k + 1) → ℝ)
    {q' : Fin k → F} (hq : IsCollisionFree (comExtend m q')) (v : Fin k → F) :
    fderiv ℝ (ccResidualRed m) (ι ∘ q') (ι ∘ v) = ι ∘ fderiv ℝ (ccResidualRed m) q' v := by
  let L : (Fin k → F) →L[ℝ] (Fin k → E) :=
    ContinuousLinearMap.pi fun i ↦ ι.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
  have hhq : IsCollisionFree (comExtend m (L q')) := by
    change IsCollisionFree (comExtend m (ι ∘ q'))
    rw [comExtend_comp_linearIsometry]
    exact (isCollisionFree_comp_linearIsometry_iff ι).mpr hq
  exact fderiv_comp_clm_eq L (differentiableAt_ccResidualRed m hq)
    (differentiableAt_ccResidualRed m hhq)
    (funext fun y ↦ ccResidualRed_comp_linearIsometry ι m y) v

end LinearIsometryFDeriv

section RotationalKernel

variable {n k : ℕ}

private lemma fderiv_planarJ_eq_zero_of_planarRot_eq_zero {m : ℕ}
    {G : (Fin m → EuclideanSpace ℝ (Fin 2)) → Fin m → EuclideanSpace ℝ (Fin 2)}
    {y : Fin m → EuclideanSpace ℝ (Fin 2)} (hG : DifferentiableAt ℝ G y)
    (hrot : ∀ θ : ℝ, G (fun i ↦ planarRot θ (y i)) = 0) :
    fderiv ℝ G y (fun i ↦ planarJ (y i)) = 0 := by
  let γ : ℝ → Fin m → EuclideanSpace ℝ (Fin 2) := fun θ i ↦ planarRot θ (y i)
  have hγ0 : γ 0 = y := by funext i; simp [γ]
  have hdf : HasFDerivAt G (fderiv ℝ G y) (γ 0) := by rw [hγ0]; exact hG.hasFDerivAt
  have hcomp := hdf.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_planarRot_zero (y i))
  rw [show G ∘ γ = fun _ ↦ 0 from funext hrot] at hcomp
  exact hcomp.unique (hasDerivAt_const 0 0)

/-- **Infinitesimal $\mathrm{SO}(2)$ kernel identity for `ccVectorField`**: at any planar
normalized central configuration $q$, the infinitesimal rotation vector $i \mapsto J q_i$ lies in
the kernel of $DF(q)$. -/
theorem fderiv_ccVectorField_planarJ_eq_zero {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m q) :
    fderiv ℝ (ccVectorField m) q (fun i ↦ planarJ (q i)) = 0 :=
  fderiv_planarJ_eq_zero_of_planarRot_eq_zero
    (differentiableAt_ccVectorField m hq.isCollisionFree) fun θ ↦
      (isNormalizedCC_iff_ccVectorField_eq_zero.mp ((isNormalizedCC_planarRot_iff θ).mpr hq)).2

/-- **Infinitesimal $\mathrm{SO}(2)$ kernel identity for `ccResidualRed`**: whenever
`comExtend m q'` is a planar normalized central configuration, the infinitesimal rotation vector
$i \mapsto J q'_i$ lies in the kernel of $D\tilde{R}(q')$. -/
theorem fderiv_ccResidualRed_planarJ_eq_zero {m : Fin (k + 1) → ℝ}
    {q' : Fin k → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m (comExtend m q')) :
    fderiv ℝ (ccResidualRed m) q' (fun i ↦ planarJ (q' i)) = 0 := by
  have hF0 : ccVectorField m (comExtend m q') = 0 :=
    (isNormalizedCC_iff_ccVectorField_eq_zero.mp hq).2
  have hR0 : ccResidualRed m q' = 0 := funext fun i ↦ by
    rw [ccResidualRed_apply_eq_smul_ccVectorFieldRed, ccVectorFieldRed_apply, hF0, Pi.zero_apply,
      smul_zero, Pi.zero_apply]
  refine fderiv_planarJ_eq_zero_of_planarRot_eq_zero
    (differentiableAt_ccResidualRed m hq.isCollisionFree) fun θ ↦ funext fun i ↦ ?_
  change ccResidualRed m ((planarRot θ).toLinearIsometry ∘ q') i = 0
  rw [ccResidualRed_comp_linearIsometry, Function.comp_apply, hR0, Pi.zero_apply, map_zero]

/-- Evaluation of `fderiv_ccResidualRed_planarJ_eq_zero` at `Fin.init q` for any planar
normalized central configuration $q$ with $m_{\mathrm{last}} \ne 0$. -/
theorem fderiv_ccResidualRed_init_planarJ_eq_zero {m : Fin (k + 1) → ℝ} (hm : m (Fin.last k) ≠ 0)
    {q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m q) :
    fderiv ℝ (ccResidualRed m) (Fin.init q) (fun i ↦ planarJ (q i.castSucc)) = 0 := by
  have hext := comExtend_init_of_sum_smul_eq_zero hq.sum_smul_eq_zero hm
  exact fderiv_ccResidualRed_planarJ_eq_zero (hext.symm ▸ hq)

end RotationalKernel

end EquivarianceAndKernel

/-! ### Non-degenerate normalized central configurations and planar bounds -/

section NonDegenerateCC

private lemma finrank_config (n d : ℕ) :
    Module.finrank ℝ (Fin n → EuclideanSpace ℝ (Fin d)) = n * d := by
  rw [Module.finrank_pi_fintype]; simp

/-- A normalized central configuration $q : \mathrm{Fin}\, n \to \mathbb{R}^d$ for mass vector $m$
is **non-degenerate** if $\mathrm{rank}\, DF(q) + \dim \mathrm{SO}(d) = d n$, where
$\dim \mathrm{SO}(d) = d(d - 1)/2$. -/
def IsNonDegenerateCC {n d : ℕ} (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsNormalizedCC m q ∧
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) q).toLinearMap) +
      d * (d - 1) / 2 = d * n

lemma isNonDegenerateCC_def {n d : ℕ} (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsNonDegenerateCC m q = (IsNormalizedCC m q ∧
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) q).toLinearMap) +
        d * (d - 1) / 2 = d * n) := by rfl

@[simp, grind =]
lemma isNonDegenerateCC_iff {n d : ℕ} {m : Fin n → ℝ} {q : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsNonDegenerateCC m q ↔ IsNormalizedCC m q ∧
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) q).toLinearMap) +
        d * (d - 1) / 2 = d * n := by rfl

lemma IsNonDegenerateCC.isNormalizedCC {n d : ℕ} {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin d)} (hq : IsNonDegenerateCC m q) :
    IsNormalizedCC m q := hq.1

/-- Planar specialization ($d = 2$) of `IsNonDegenerateCC`: $q$ is non-degenerate if and
only if $q$ is a normalized central configuration and $\mathrm{rank}\, DF(q) + 1 = 2n$. -/
theorem isNonDegenerateCC_planar_iff {n : ℕ} {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsNonDegenerateCC m q ↔ IsNormalizedCC m q ∧
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) q).toLinearMap) + 1 =
        2 * n := by rw [isNonDegenerateCC_iff]

/-- Every planar non-degenerate normalized central configuration automatically has at least two
bodies ($n \ge 2$). -/
theorem two_le_of_isNonDegenerateCC_planar {n : ℕ} {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsNonDegenerateCC m q) : 2 ≤ n := by
  have hrank := (isNonDegenerateCC_planar_iff.mp hq).2
  rcases n with _ | _ | k
  · omega
  · have hid : ccVectorField m = (id : (Fin 1 → EuclideanSpace ℝ (Fin 2)) → _) := by
      funext y i; fin_cases i; simp [ccVectorField_apply, newtonianGrad_apply]
    rw [hid, fderiv_id, LinearMap.range_eq_top.mpr Function.surjective_id, finrank_top,
      finrank_config] at hrank
    omega
  · omega

/-- Linear-isometry invariance of `IsNonDegenerateCC`. -/
@[grind =]
theorem isNonDegenerateCC_comp_linearIsometry_iff {n d : ℕ}
    (ι : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsNonDegenerateCC m (ι ∘ q) ↔ IsNonDegenerateCC m q := by
  have hnorm : IsNormalizedCC m (ι ∘ q) ↔ IsNormalizedCC m q :=
    isNormalizedCC_comp_linearIsometry_iff ι.toLinearIsometry
  rw [isNonDegenerateCC_iff, isNonDegenerateCC_iff, hnorm,
    rank_fderiv_ccVectorField_comp_linearIsometryEquiv]

/-- Planar $\mathrm{SO}(2)$ rotation invariance of `IsNonDegenerateCC`. -/
theorem isNonDegenerateCC_planarRot_iff {n : ℕ} (θ : ℝ) {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsNonDegenerateCC m (fun i ↦ planarRot θ (q i)) ↔ IsNonDegenerateCC m q :=
  isNonDegenerateCC_comp_linearIsometry_iff (planarRot θ)

/-- Body-permutation invariance of `IsNonDegenerateCC`. -/
@[grind =]
theorem isNonDegenerateCC_comp_equiv_iff {n d : ℕ} (σ : Fin n ≃ Fin n) {m : Fin n → ℝ}
    {q : Fin n → EuclideanSpace ℝ (Fin d)} :
    IsNonDegenerateCC (m ∘ σ) (q ∘ σ) ↔ IsNonDegenerateCC m q := by
  rw [isNonDegenerateCC_iff, isNonDegenerateCC_iff, isNormalizedCC_comp_equiv_iff,
    rank_fderiv_ccVectorField_comp_equiv]

/-- **General planar upper rank bound**: for $n \ge 2$ and any planar normalized central
configuration $q$, the nonzero infinitesimal rotation vector $i \mapsto J q_i$ lies in
$\ker DF(q)$, forcing $\mathrm{rank}\, DF(q) + 1 \le 2n$. -/
theorem finrank_range_fderiv_ccVectorField_planar_add_one_le {n : ℕ} (hn : 2 ≤ n)
    {m : Fin n → ℝ} {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m q) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) q).toLinearMap) + 1 ≤ 2 * n := by
  let ξ : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ planarJ (q i)
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by
    have hq_zero : ∀ i : Fin n, q i = 0 := fun i ↦
      planarJ.injective (by simpa [ξ] using congr_fun h0 i)
    exact hq.isCollisionFree.ne (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩)
      ((hq_zero ⟨0, by omega⟩).trans (hq_zero ⟨1, by omega⟩).symm)
  have hspan_le : (ℝ ∙ ξ) ≤ LinearMap.ker (fderiv ℝ (ccVectorField m) q).toLinearMap :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (fderiv_ccVectorField_planarJ_eq_zero hq)
  have hker_ge : 1 ≤ Module.finrank ℝ (LinearMap.ker (fderiv ℝ (ccVectorField m) q).toLinearMap) :=
    (finrank_span_singleton hξ_ne).symm.trans_le (Submodule.finrank_mono hspan_le)
  have hrn := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (ccVectorField m) q).toLinearMap
  rw [finrank_config] at hrn
  omega

/-- **General planar upper rank bound**: for $n \ge 2$ and any planar normalized central
configuration $q$, $\mathrm{rank}\, DF(q) \le 2n - 1$. -/
theorem finrank_range_fderiv_ccVectorField_planar_le {n : ℕ} (hn : 2 ≤ n)
    {m : Fin n → ℝ} {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m q) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) q).toLinearMap) ≤ 2 * n - 1 := by
  have h := finrank_range_fderiv_ccVectorField_planar_add_one_le hn hq
  omega

end NonDegenerateCC

/-! ### Center-of-mass Jacobian rank reduction -/

section RankComReduction

private noncomputable def comDomCLE {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Fin (k + 1) → ℝ} (hm : ∀ j, 0 < m j) :
    ((Fin k → E) × E) ≃L[ℝ] (Fin (k + 1) → E) where
  toFun p := fun j ↦ comExtend m p.1 j + p.2
  map_add' p₁ p₂ := by
    funext j; simp only [Prod.fst_add, Prod.snd_add, comExtend_add, Pi.add_apply]; abel
  map_smul' c p := by funext j; simp [comExtend_smul, smul_add]
  invFun v := (fun i : Fin k ↦ v i.castSucc - barycenter m v, barycenter m v)
  left_inv p := by
    have hM : totalMass m ≠ 0 := totalMass_ne_zero (Nat.succ_pos k) hm
    have hb : barycenter m (fun j ↦ comExtend m p.1 j + p.2) = p.2 := by
      rw [barycenter_add_const hM, barycenter_comExtend_eq_zero (hm (Fin.last k)).ne', zero_add]
    ext <;> simp [hb]
  right_inv v := by
    have hM : totalMass m ≠ 0 := totalMass_ne_zero (Nat.succ_pos k) hm
    let w := barycenter m v
    have hext : comExtend m (fun i : Fin k ↦ v i.castSucc - w) = fun j ↦ v j - w :=
      comExtend_init_of_sum_smul_eq_zero (sum_smul_sub_barycenter hM v) (hm (Fin.last k)).ne'
    funext j; change comExtend m (fun i : Fin k ↦ v i.castSucc - w) j + w = v j
    rw [hext, sub_add_cancel]
  continuous_toFun := by
    have hext : Continuous (comExtend m : (Fin k → E) → Fin (k + 1) → E) := by
      rw [← coe_comExtendCLM]; exact (comExtendCLM m).continuous
    fun_prop
  continuous_invFun := by
    have hb : Continuous (barycenter m : (Fin (k + 1) → E) → E) := by
      rw [funext (barycenter_def m)]; fun_prop
    exact (continuous_pi fun i : Fin k ↦ (continuous_apply i.castSucc).sub hb).prodMk hb

private noncomputable def comCodCLE {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Fin (k + 1) → ℝ} (hm : ∀ j, 0 < m j) :
    (Fin (k + 1) → E) ≃L[ℝ] ((Fin k → E) × E) where
  toFun z :=
    (fun i : Fin k ↦ z i.castSucc - (totalMass m)⁻¹ • ∑ j, m j • z j,
      (totalMass m)⁻¹ • ∑ j, m j • z j)
  map_add' z₁ z₂ := by
    ext <;> simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, Prod.fst_add, Prod.snd_add]
    abel
  map_smul' c z := by
    have hsum : (∑ j, m j • (c • z j)) = c • ∑ j, m j • z j := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_comm (m j) c (z j)
    ext <;> simp [hsum, smul_comm (totalMass m)⁻¹ c, smul_sub]
  invFun p :=
    Fin.snoc (α := fun _ : Fin (k + 1) ↦ E) (fun i ↦ p.1 i + p.2)
      (comLastBody m (fun i ↦ p.1 i + p.2) + (m (Fin.last k))⁻¹ • (totalMass m • p.2))
  left_inv z := by
    have hM : totalMass m ≠ 0 := totalMass_ne_zero (Nat.succ_pos k) hm
    have hlast : m (Fin.last k) ≠ 0 := (hm (Fin.last k)).ne'
    set w := (totalMass m)⁻¹ • ∑ j, m j • z j
    have hw : totalMass m • w = ∑ j, m j • z j := smul_inv_smul₀ hM _
    have hfirst : (fun i : Fin k ↦ (z i.castSucc - w) + w) = Fin.init z :=
      funext fun i ↦ sub_add_cancel (z i.castSucc) w
    funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · dsimp only
      rw [Fin.snoc_last, hfirst, hw, comLastBody_def, Fin.sum_univ_castSucc, neg_smul, smul_add,
        inv_smul_smul₀ hlast]
      dsimp only [Fin.init]; abel
    · dsimp only; rw [Fin.snoc_castSucc, sub_add_cancel]
  right_inv p := by
    have hM : totalMass m ≠ 0 := totalMass_ne_zero (Nat.succ_pos k) hm
    have hlast : m (Fin.last k) ≠ 0 := (hm (Fin.last k)).ne'
    let z : Fin (k + 1) → E := Fin.snoc (α := fun _ : Fin (k + 1) ↦ E) (fun i ↦ p.1 i + p.2)
      (comLastBody m (fun i ↦ p.1 i + p.2) + (m (Fin.last k))⁻¹ • (totalMass m • p.2))
    have hz_sum : ∑ j, m j • z j = totalMass m • p.2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [z, Fin.snoc_castSucc, Fin.snoc_last, comLastBody_def, neg_smul, smul_add,
        smul_neg, smul_inv_smul₀ hlast]
      abel
    have hw : (totalMass m)⁻¹ • ∑ j, m j • z j = p.2 := by rw [hz_sum, inv_smul_smul₀ hM]
    ext i
    · change z i.castSucc - (totalMass m)⁻¹ • ∑ j, m j • z j = p.1 i; rw [hw]; simp [z]
    · exact hw
  continuous_toFun := by
    have hw : Continuous (fun z : Fin (k + 1) → E ↦ (totalMass m)⁻¹ • ∑ j, m j • z j) := by
      fun_prop
    exact (continuous_pi fun i : Fin k ↦ (continuous_apply i.castSucc).sub hw).prodMk hw
  continuous_invFun := continuous_pi (Fin.lastCases
    (by
      have hc : Continuous (fun p : (Fin k → E) × E ↦
          -(m (Fin.last k))⁻¹ • ∑ i : Fin k, m i.castSucc • (p.1 i + p.2) +
            (m (Fin.last k))⁻¹ • (totalMass m • p.2)) := by fun_prop
      simpa only [Fin.snoc_last, comLastBody_def] using hc)
    fun i ↦ by
      have hc : Continuous (fun p : (Fin k → E) × E ↦ p.1 i + p.2) := by fun_prop
      simpa only [Fin.snoc_castSucc] using hc)

private noncomputable def massScaleCLE {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Fin (k + 1) → ℝ} (hm : ∀ j, 0 < m j) :
    (Fin k → E) ≃L[ℝ] (Fin k → E) where
  toFun v := fun i ↦ m i.castSucc • v i
  map_add' u v := by funext i; simp [smul_add]
  map_smul' c v := by funext i; exact smul_comm (m i.castSucc) c (v i)
  invFun w := fun i ↦ (m i.castSucc)⁻¹ • w i
  left_inv v := by funext i; exact inv_smul_smul₀ (hm i.castSucc).ne' (v i)
  right_inv w := by funext i; exact smul_inv_smul₀ (hm i.castSucc).ne' (w i)
  continuous_toFun := continuous_pi fun i ↦ continuous_const.smul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.smul (continuous_apply i)

/-- **Center-of-mass Jacobian rank identity**: at any normalized central configuration
$q : \mathrm{Fin}\, (k + 1) \to \mathbb{R}^d$ with positive masses,
$\mathrm{rank}\, DF(q) = \mathrm{rank}\, DF_{\mathrm{red}}(q_1, \dots, q_k) + d$. -/
theorem rank_fderiv_ccVectorField_eq_add {k d : ℕ} {m : Fin (k + 1) → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hq : IsNormalizedCC m q) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) q).toLinearMap) =
      Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (ccVectorFieldRed m) (Fin.init q)).toLinearMap) + d := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ := comDomCLE (E := E) hm
  let Ψ := comCodCLE (E := E) hm
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (Nat.succ_pos k) hm
  have hlast : m (Fin.last k) ≠ 0 := (hm (Fin.last k)).ne'
  have hconj : ccVectorField m ∘ Φ = Ψ.symm ∘ Prod.map (ccVectorFieldRed m) id := by
    funext ⟨u, w⟩; apply Ψ.injective
    rw [Function.comp_apply, Function.comp_apply, Ψ.apply_symm_apply]
    have hsum : ∑ j, m j • ccVectorField m (fun l ↦ comExtend m u l + w) j = totalMass m • w := by
      rw [ccVectorField_add_const]
      simp only [smul_add, Finset.sum_add_distrib, ← ccResidual_apply_eq_smul_ccVectorField,
        sum_ccResidual_eq_sum_smul, sum_smul_comExtend_eq_zero hlast, zero_add,
        ← Finset.sum_smul, ← totalMass_def]
    refine Prod.ext (funext fun i ↦ ?_) ?_
    · change ccVectorField m (fun j ↦ comExtend m u j + w) i.castSucc -
          (totalMass m)⁻¹ • ∑ j, m j • ccVectorField m (fun l ↦ comExtend m u l + w) j =
        ccVectorFieldRed m u i
      rw [hsum, inv_smul_smul₀ hM, ccVectorField_add_const, add_sub_cancel_right,
        ccVectorFieldRed_apply]
    · change (totalMass m)⁻¹ • ∑ j, m j • ccVectorField m (fun l ↦ comExtend m u l + w) j = w
      rw [hsum, inv_smul_smul₀ hM]
  have hext : comExtend m (Fin.init q) = q :=
    comExtend_init_of_sum_smul_eq_zero hq.sum_smul_eq_zero hlast
  have hΦ_pt : Φ (Fin.init q, (0 : E)) = q := by
    funext j; change comExtend m (Fin.init q) j + 0 = q j; rw [hext, add_zero]
  have hfin := finrank_range_fderiv_conj_cle Φ Ψ.symm hconj (Fin.init q, (0 : E))
  rw [hΦ_pt] at hfin
  have hcf_ext : IsCollisionFree (comExtend m (Fin.init q)) := hext.symm ▸ hq.isCollisionFree
  have hprod : HasFDerivAt (Prod.map (ccVectorFieldRed m) (id : E → E))
      ((fderiv ℝ (ccVectorFieldRed m) (Fin.init q)).prodMap (ContinuousLinearMap.id ℝ E))
      (Fin.init q, (0 : E)) :=
    HasFDerivAt.prodMap (Fin.init q, (0 : E))
      (differentiableAt_ccVectorFieldRed m hcf_ext).hasFDerivAt (hasFDerivAt_id (0 : E))
  rw [hprod.fderiv] at hfin
  let L₁ := (fderiv ℝ (ccVectorFieldRed m) (Fin.init q)).toLinearMap
  have hprod_range : LinearMap.range
      (((fderiv ℝ (ccVectorFieldRed m) (Fin.init q)).prodMap
        (ContinuousLinearMap.id ℝ E)).toLinearMap) =
      (LinearMap.range L₁).prod (LinearMap.range (LinearMap.id : E →ₗ[ℝ] E)) :=
    LinearMap.range_prodMap L₁ LinearMap.id
  rw [hfin, hprod_range, (Submodule.prodEquiv (LinearMap.range L₁) _).finrank_eq,
    Module.finrank_prod, LinearMap.range_id, finrank_top, finrank_euclideanSpace_fin]

/-- **Center-of-mass Jacobian rank reduction**: at any normalized central configuration
$q : \mathrm{Fin}\, (k + 1) \to \mathbb{R}^d$ with positive masses,
$\mathrm{rank}\, DF_{\mathrm{red}}(q_1, \dots, q_k) = \mathrm{rank}\, DF(q) - d$. -/
theorem rank_fderiv_ccVectorFieldRed {k d : ℕ} {m : Fin (k + 1) → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)} (hq : IsNormalizedCC m q) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorFieldRed m) (Fin.init q)).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorField m) q).toLinearMap) - d := by
  rw [rank_fderiv_ccVectorField_eq_add hm hq, Nat.add_sub_cancel]

/-- Equality of ranks $\mathrm{rank}\, D\tilde{R}(q') = \mathrm{rank}\, DF_{\mathrm{red}}(q')$
for positive masses. -/
theorem rank_fderiv_ccResidualRed_eq {k d : ℕ} {m : Fin (k + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (q' : Fin k → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccResidualRed m) q').toLinearMap) =
      Module.finrank ℝ (LinearMap.range (fderiv ℝ (ccVectorFieldRed m) q').toLinearMap) :=
  finrank_range_fderiv_conj_cle
    (ContinuousLinearEquiv.refl ℝ (Fin k → EuclideanSpace ℝ (Fin d)))
    (massScaleCLE (E := EuclideanSpace ℝ (Fin d)) hm)
    (funext fun y ↦ funext fun i ↦ ccResidualRed_apply_eq_smul_ccVectorFieldRed m y i) q'

end RankComReduction

end Papers.arxiv_2109_09110
