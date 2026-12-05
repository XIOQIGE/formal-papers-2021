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

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2109_09110.Continuation
public import Papers.arxiv_2109_09110.PleiadLimits

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Triangular Lagrange Points $L_4, L_5$, Hessian Eigenvalues, and $(2 + k)$-Body Continuation

Formalizes under standard Lean axioms the unequal-mass two-primary restricted potential, the
equilateral equilibria $L_4, L_5$, the $2 \times 2$ Hessian $D^2 V(L_4)$ with positive
definiteness, characteristic polynomial, eigenvalues, sharp bounds, and $\mathcal{O}((m_1 m_2)^2)$
asymptotics, the equal-mass case $a = 3/4, b = 9/4$, and the $(2 + 2)$-body planar continuation
family near $L_4$ from Appendix A.8 and Sections 7.3–7.4 of Moczurad and Zgliczyński
(`arXiv:2109.09110v1`).

## Main declarations & source correspondence

- ``, ``: `twoBodyMassVec`, `twoBodyCenteredConfig`,
  `isNonDegenerateCC_twoBodyCenteredConfig`, `lagrangePointL4`, `lagrangePointL5`,
  `twoPrimaryPotential`, `twoPrimaryPotential_eq_restrictedPotential`,
  `fderiv_twoPrimaryPotential_lagrangePointL4`, `fderiv_twoPrimaryPotential_lagrangePointL5`,
  `isNonDegenerateRestrictedCC_lagrangePointL4Centered`,
  `isNonDegenerateRestrictedCC_lagrangePointL5Centered`.
- ``: `l4HessianMatrix`, `restrictedHessian_lagrangePointL4Centered`,
  `posDef_l4HessianMatrix`, `l4EigenvalueMin`, `l4EigenvalueMax`, `charpoly_l4HessianMatrix`,
  `hasEigenvalue_restrictedHessian_lagrangePointL4Centered_iff`, `l4Eigenvalue_diff_ge`,
  `l4Eigenvalue_diff_lt`, `l4EigenvalueMax_ge`, `l4EigenvalueMax_lt`,
  `l4EigenvalueMin_sub_linear_bounds`, `l4EigenvalueMin_sub_linear_isBigO`.
- ``, ``, ``,
  `` (``): `l4EigenvalueMin_equalMass`,
  `l4EigenvalueMax_equalMass`, `hasEigenvector_restrictedHessian_lagrangePointL4_e0`,
  `hasEigenvector_restrictedHessian_lagrangePointL4_e1`, `l4TwoLightMoultonConfig`,
  `isNonDegenerateInducedCC_l4TwoLightMoultonConfig`,
  `exists_twoPlusTwo_l4_continuation_isNonDegenerateCC`.

## Formalization Notes

In `` (lines 2717–2718, 2730–2731 of `arXiv:2109.09110v1`), bounding
$(m_1 - 1/2)^2 + 1/12 < 1/3$ inside $3((m_1 - 1/2)^2 + 1/12)$ without the factor $3$ yields
$\lambda_1 - \lambda_2 < \sqrt{3}$ and $\lambda_1 < \frac{3}{2}(1 + 1/\sqrt{3})$, which hold iff
$1/3 < m_1 < 2/3$ (`l4Eigenvalue_diff_lt_sqrt_three_iff`,
`l4EigenvalueMax_lt_three_halves_one_add_inv_sqrt_three_iff`) and do not hold at $(1/4, 3/4)$
(`not_l4Eigenvalue_diff_lt_sqrt_three_quarter`, `not_l4EigenvalueMax_lt_quarter`); the sharp
universal bounds are $3/2 \le \lambda_1 - \lambda_2 < 3$ and $9/4 \le \lambda_1 < 3$
(`l4Eigenvalue_diff_ge`, `l4Eigenvalue_diff_lt`, `l4EigenvalueMax_ge`, `l4EigenvalueMax_lt`).
-/

public section

namespace Papers.arxiv_2109_09110

open Dynamics Filter Topology
open scoped Asymptotics InnerProductSpace Matrix

section UnequalMassLagrangePoint

variable {m₁ m₂ : ℝ}

/-- Two-body primary mass vector $m = (m_1, m_2) : \mathrm{Fin}\, 2 \to \mathbb{R}$. -/
def twoBodyMassVec (m₁ m₂ : ℝ) : Fin 2 → ℝ := ![m₁, m₂]
@[simp, grind =] lemma twoBodyMassVec_zero (m₁ m₂ : ℝ) : twoBodyMassVec m₁ m₂ 0 = m₁ := by rfl
@[simp, grind =] lemma twoBodyMassVec_one (m₁ m₂ : ℝ) : twoBodyMassVec m₁ m₂ 1 = m₂ := by rfl
lemma twoBodyMassVec_pos (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ∀ i : Fin 2, 0 < twoBodyMassVec m₁ m₂ i := Fin.forall_fin_two.mpr ⟨by simpa, by simpa⟩

/-- Center-of-mass-shifted planar two-body primary configuration $Q = ((-m_2, 0), (m_1, 0))$. -/
noncomputable def twoBodyCenteredConfig (m₁ m₂ : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![planarVec (-m₂) 0, planarVec m₁ 0]
@[simp, grind =] lemma twoBodyCenteredConfig_zero (m₁ m₂ : ℝ) :
    twoBodyCenteredConfig m₁ m₂ 0 = planarVec (-m₂) 0 := by rfl
@[simp, grind =] lemma twoBodyCenteredConfig_one (m₁ m₂ : ℝ) :
    twoBodyCenteredConfig m₁ m₂ 1 = planarVec m₁ 0 := by rfl

/-- For $m_1 + m_2 = 1$, the barycenter of `twoBodyPrimaryConfig` equals $((m_2 - m_1)/2, 0)$. -/
theorem barycenter_twoBodyPrimaryConfig (hm : m₁ + m₂ = 1) :
    barycenter (twoBodyMassVec m₁ m₂) twoBodyPrimaryConfig = planarVec ((m₂ - m₁) / 2) 0 := by
  rw [barycenter_def, totalMass_def, Fin.sum_univ_two, Fin.sum_univ_two, twoBodyMassVec_zero,
    twoBodyMassVec_one, hm, inv_one, one_smul, twoBodyPrimaryConfig_zero,
    twoBodyPrimaryConfig_one, planarVec_smul, planarVec_smul, planarVec_add, planarVec_ext_iff]
  exact ⟨by ring, by ring⟩

/-- Shifting `twoBodyPrimaryConfig` by its barycenter gives `twoBodyCenteredConfig`. -/
theorem twoBodyPrimaryConfig_sub_barycenter (hm : m₁ + m₂ = 1) (i : Fin 2) :
    twoBodyPrimaryConfig i - barycenter (twoBodyMassVec m₁ m₂) twoBodyPrimaryConfig =
      twoBodyCenteredConfig m₁ m₂ i := by
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> rw [barycenter_twoBodyPrimaryConfig hm] <;>
    simp only [twoBodyPrimaryConfig_zero, twoBodyPrimaryConfig_one, twoBodyCenteredConfig_zero,
      twoBodyCenteredConfig_one, planarVec_sub, planarVec_ext_iff] <;> exact ⟨by linarith, by ring⟩

/-- For $m_1 + m_2 = 1$, `twoBodyCenteredConfig m₁ m₂` is a normalized central configuration. -/
theorem isNormalizedCC_twoBodyCenteredConfig (hm : m₁ + m₂ = 1) :
    IsNormalizedCC (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂) := by
  have hcf : IsCollisionFree (twoBodyCenteredConfig m₁ m₂) := by
    rw [isCollisionFree_iff]
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ h ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun _ h ↦ ?_, fun h ↦ absurd rfl h⟩⟩ <;>
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp at h0; linarith
  have h01 : ‖twoBodyCenteredConfig m₁ m₂ 0 - twoBodyCenteredConfig m₁ m₂ 1‖ = 1 := by
    rw [twoBodyCenteredConfig_zero, twoBodyCenteredConfig_one, planarVec_sub, norm_planarVec,
      show (-m₂ - m₁) ^ 2 + (0 - 0 : ℝ) ^ 2 = 1 by linear_combination (m₁ + m₂ + 1) * hm,
      Real.sqrt_one]
  refine isNormalizedCC_iff_ccVectorField_eq_zero.mpr
    ⟨hcf, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩ <;>
    rw [ccVectorField_apply, newtonianGrad_apply]
  · rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton, h01]
    simp only [twoBodyMassVec_one, twoBodyCenteredConfig_zero, twoBodyCenteredConfig_one,
      planarVec_sub, planarVec_smul, planarVec_add, Pi.zero_apply, ← planarVec_zero,
      planarVec_ext_iff]; exact ⟨by linear_combination m₂ * hm, by ring⟩
  · rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton, norm_sub_rev, h01]
    simp only [twoBodyMassVec_zero, twoBodyCenteredConfig_zero, twoBodyCenteredConfig_one,
      planarVec_sub, planarVec_smul, planarVec_add, Pi.zero_apply, ← planarVec_zero,
      planarVec_ext_iff]; exact ⟨by linear_combination -m₁ * hm, by ring⟩

private noncomputable def rsFinOneCLE : rsSubmodule 1 0 ≃L[ℝ] ℝ where
  toFun u := u.1 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := by simp
  invFun x := ⟨fun _ ↦ planarVec x 0, by simp⟩
  left_inv u := Subtype.ext (funext (Fin.forall_fin_one.mpr (by dsimp; rw [← u.2, planarVec_eta])))
  right_inv _ := by simp
  continuous_toFun := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ ↦ ℝ) 0).continuous.comp
    ((continuous_apply 0).comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ ↦ by
    rw [show (fun x : ℝ ↦ planarVec x 0) = fun x ↦ x • planarVec 1 0 from
      funext fun x ↦ by rw [planarVec_smul, mul_one, mul_zero]]
    exact continuous_id.smul continuous_const) fun _ ↦ by simp

private lemma isNonDegenerateRSSol_twoBodyCenteredConfig (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm : m₁ + m₂ = 1) :
    IsNonDegenerateRSSol (twoBodyMassVec m₁ m₂) 0 (twoBodyCenteredConfig m₁ m₂) := by
  have hy : twoBodyCenteredConfig m₁ m₂ (0 : Fin 1).castSucc 1 = 0 := by simp
  refine isNonDegenerateRSSol_iff.mpr ⟨hy,
    isReducedSystemSol_of_isNormalizedCC hm₂.ne' (isNormalizedCC_twoBodyCenteredConfig hm) hy, ?_⟩
  let u₀ : rsSubmodule 1 0 := ⟨Fin.init (twoBodyCenteredConfig m₁ m₂), hy⟩
  have hg_eq : ∀ x ∈ Set.Iio (0 : ℝ), rsFinOneCLE (rsMap (twoBodyMassVec m₁ m₂) 0
      (rsFinOneCLE.symm x)) = m₁ * x + m₁ * m₂ ^ 3 * (x ^ 2)⁻¹ := fun x (hx : x < 0) ↦ by
    let u' : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ planarVec x 0
    have hext0 : comExtend (twoBodyMassVec m₁ m₂) u' 0 = planarVec x 0 :=
      comExtend_castSucc (twoBodyMassVec m₁ m₂) u' 0
    have hext1 : comExtend (twoBodyMassVec m₁ m₂) u' 1 = planarVec (-(m₁ / m₂) * x) 0 := by
      rw [show (1 : Fin 2) = Fin.last 1 from rfl, comExtend_last, comLastBody_def,
        Fin.sum_univ_one, show (0 : Fin 1).castSucc = 0 from rfl,
        show Fin.last 1 = (1 : Fin 2) from rfl, twoBodyMassVec_zero, twoBodyMassVec_one]
      simp only [u', planarVec_smul, planarVec_ext_iff, div_eq_mul_inv]; exact ⟨by ring, by ring⟩
    have hdx : x - -(m₁ / m₂) * x = x / m₂ := by field_simp [hm₂.ne']; linear_combination x * hm
    have hnorm : ‖comExtend (twoBodyMassVec m₁ m₂) u' 0 -
        comExtend (twoBodyMassVec m₁ m₂) u' 1‖ = -x / m₂ := by
      rw [hext0, hext1, planarVec_sub, hdx, norm_planarVec,
        show (x / m₂) ^ 2 + (0 - 0 : ℝ) ^ 2 = (-x / m₂) ^ 2 by ring]
      exact Real.sqrt_sq (div_nonneg (by linarith) hm₂.le)
    change (rsMap (twoBodyMassVec m₁ m₂) 0 ⟨u', by simp [u']⟩).1 0 0 = _
    rw [rsMap_apply, rsProj_val_apply_self, planarVec_apply_zero,
      ccResidualRed_apply_eq_smul_ccVectorFieldRed, ccVectorFieldRed_apply,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, ccVectorField_apply, newtonianGrad_apply,
      show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton, hnorm, hext0,
      hext1, twoBodyMassVec_zero, twoBodyMassVec_one, planarVec_sub, planarVec_smul,
      planarVec_add, planarVec_smul, planarVec_apply_zero,
      show -(m₁ / m₂) * x - x = -(x / m₂) by linarith [hdx]]
    field_simp [hx.ne, hm₂.ne']
  have hcomp : HasDerivAt (rsFinOneCLE ∘ rsMap (twoBodyMassVec m₁ m₂) 0 ∘ rsFinOneCLE.symm)
      (3 * m₁) (-m₂) :=
    ((HasDerivAt.add (HasDerivAt.const_mul m₁ (hasDerivAt_id (-m₂)))
      (HasDerivAt.const_mul (m₁ * m₂ ^ 3) ((hasDerivAt_pow 2 (-m₂)).inv
        (pow_ne_zero 2 (neg_ne_zero.mpr hm₂.ne'))))).congr_deriv
      (by field_simp [hm₂.ne']; ring)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds (neg_lt_zero.mpr hm₂)) hg_eq)
  have hu₀_symm : rsFinOneCLE.symm (-m₂) = u₀ := rsFinOneCLE.injective (by
    rw [rsFinOneCLE.apply_symm_apply]; change -m₂ = twoBodyCenteredConfig m₁ m₂ 0 0; simp)
  let G := fderiv ℝ (rsFinOneCLE ∘ rsMap (twoBodyMassVec m₁ m₂) 0 ∘ rsFinOneCLE.symm) (-m₂)
  have hG_conj : G = (rsFinOneCLE : rsSubmodule 1 0 →L[ℝ] ℝ).comp
      ((fderiv ℝ (rsMap (twoBodyMassVec m₁ m₂) 0) u₀).comp
        (rsFinOneCLE.symm : ℝ →L[ℝ] rsSubmodule 1 0)) := by
    change fderiv ℝ ((rsFinOneCLE ∘ rsMap (twoBodyMassVec m₁ m₂) 0) ∘ rsFinOneCLE.symm) (-m₂) = _
    rw [rsFinOneCLE.symm.comp_right_fderiv, rsFinOneCLE.comp_fderiv, hu₀_symm,
      ContinuousLinearMap.comp_assoc]
  have hG_eq : ∀ t : ℝ, G t = (3 * m₁) * t := fun t ↦ by
    simpa [G, mul_comm] using congr_arg (fun L : ℝ →L[ℝ] ℝ ↦ L t) hcomp.hasFDerivAt.fderiv
  have hG_bij : Function.Bijective G := Function.bijective_iff_has_inverse.mpr
    ⟨fun s ↦ (3 * m₁)⁻¹ * s, fun t ↦ by dsimp only; rw [hG_eq]; field_simp [hm₁.ne'],
      fun s ↦ by dsimp only; rw [hG_eq]; field_simp [hm₁.ne']⟩
  have hF : (fderiv ℝ (rsMap (twoBodyMassVec m₁ m₂) 0) u₀ : _ → _) =
      rsFinOneCLE.symm ∘ G ∘ rsFinOneCLE := by funext v; simp [hG_conj]
  rw [hF]; exact rsFinOneCLE.symm.bijective.comp (hG_bij.comp rsFinOneCLE.bijective)

/-- Non-degenerate normalized two-body central configuration for $m_1, m_2 > 0$, $m_1+m_2=1$. -/
theorem isNonDegenerateCC_twoBodyCenteredConfig (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ + m₂ = 1) :
    IsNonDegenerateCC (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂) :=
  isNonDegenerateCC_of_isNonDegenerateRSSol (twoBodyMassVec_pos hm₁ hm₂)
    (isNonDegenerateRSSol_twoBodyCenteredConfig hm₁ hm₂ hm)
    (by change (twoBodyCenteredConfig m₁ m₂ 0) 0 ≠ _; simp; linarith)

/-- Upper triangular Lagrange point $L_4 = (0, \sqrt{3}/2)$ in `twoBodyPrimaryConfig` frame. -/
noncomputable def lagrangePointL4 : EuclideanSpace ℝ (Fin 2) := planarVec 0 (Real.sqrt 3 / 2)
@[simp, grind =] lemma lagrangePointL4_apply_zero : lagrangePointL4 0 = 0 :=
  planarVec_apply_zero _ _
@[simp, grind =] lemma lagrangePointL4_apply_one : lagrangePointL4 1 = Real.sqrt 3 / 2 :=
  planarVec_apply_one _ _

/-- Lower triangular Lagrange point $L_5 = (0, -\sqrt{3}/2)$ in `twoBodyPrimaryConfig` frame. -/
noncomputable def lagrangePointL5 : EuclideanSpace ℝ (Fin 2) := planarVec 0 (-Real.sqrt 3 / 2)
@[simp, grind =] lemma lagrangePointL5_apply_zero : lagrangePointL5 0 = 0 :=
  planarVec_apply_zero _ _
@[simp, grind =] lemma lagrangePointL5_apply_one : lagrangePointL5 1 = -Real.sqrt 3 / 2 :=
  planarVec_apply_one _ _

/-- Upper triangular Lagrange point $L_4 - c = ((m_1 - m_2)/2, \sqrt{3}/2)$ in centered frame. -/
noncomputable def lagrangePointL4Centered (m₁ m₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarVec ((m₁ - m₂) / 2) (Real.sqrt 3 / 2)
/-- Lower triangular Lagrange point $L_5 - c = ((m_1 - m_2)/2, -\sqrt{3}/2)$ in centered frame. -/
noncomputable def lagrangePointL5Centered (m₁ m₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarVec ((m₁ - m₂) / 2) (-Real.sqrt 3 / 2)

private lemma lagrangePointL4_sub_barycenter (hm : m₁ + m₂ = 1) :
    lagrangePointL4 - barycenter (twoBodyMassVec m₁ m₂) twoBodyPrimaryConfig =
      lagrangePointL4Centered m₁ m₂ := by
  rw [lagrangePointL4, barycenter_twoBodyPrimaryConfig hm, lagrangePointL4Centered, planarVec_sub,
    planarVec_ext_iff]; exact ⟨by ring, by ring⟩

/-- Unit distance from $L_4 = (0, \sqrt{3}/2)$ to each primary in `twoBodyPrimaryConfig`. -/
theorem norm_lagrangePointL4_sub_twoBodyPrimaryConfig (i : Fin 2) :
    ‖lagrangePointL4 - twoBodyPrimaryConfig i‖ = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_ <;>
    simp only [lagrangePointL4, twoBodyPrimaryConfig_zero, twoBodyPrimaryConfig_one,
      planarVec_sub, norm_sq_planarVec] <;> linear_combination (1 / 4 : ℝ) * hsq

/-- Unit distance from $L_5 = (0, -\sqrt{3}/2)$ to each primary in `twoBodyPrimaryConfig`. -/
theorem norm_lagrangePointL5_sub_twoBodyPrimaryConfig (i : Fin 2) :
    ‖lagrangePointL5 - twoBodyPrimaryConfig i‖ = 1 := by
  have h : lagrangePointL5 - twoBodyPrimaryConfig i =
      planarReflectY (lagrangePointL4 - twoBodyPrimaryConfig i) := by
    revert i; refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      simp [lagrangePointL4, lagrangePointL5, planarReflectY_apply, neg_div]
  rw [h, LinearIsometryEquiv.norm_map]; exact norm_lagrangePointL4_sub_twoBodyPrimaryConfig i

private lemma norm_lagrangePointL4Centered_sub_twoBodyCenteredConfig (hm : m₁ + m₂ = 1)
    (i : Fin 2) : ‖lagrangePointL4Centered m₁ m₂ - twoBodyCenteredConfig m₁ m₂ i‖ = 1 := by
  rw [← lagrangePointL4_sub_barycenter hm, ← twoBodyPrimaryConfig_sub_barycenter hm,
    sub_sub_sub_cancel_right]; exact norm_lagrangePointL4_sub_twoBodyPrimaryConfig i

/-- Restricted three-body potential $V(z; m)$ in the unshifted frame $((-1/2, 0), (1/2, 0))$,
summing over the two massive primaries $i \in \mathrm{Fin}\, 2$ (the third body has zero mass). -/
noncomputable def twoPrimaryPotential (m₁ m₂ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * ‖z - barycenter (twoBodyMassVec m₁ m₂) twoBodyPrimaryConfig‖ ^ 2 +
    ∑ i : Fin 2, twoBodyMassVec m₁ m₂ i / ‖z - twoBodyPrimaryConfig i‖

/-- For $m_1 + m_2 = 1$, `twoPrimaryPotential` agrees with `restrictedPotential` at $z - c$. -/
theorem twoPrimaryPotential_eq_restrictedPotential (hm : m₁ + m₂ = 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    twoPrimaryPotential m₁ m₂ z =
      restrictedPotential (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
        (z - barycenter (twoBodyMassVec m₁ m₂) twoBodyPrimaryConfig) := by
  dsimp only [twoPrimaryPotential]; rw [restrictedPotential_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← twoBodyPrimaryConfig_sub_barycenter hm i, sub_sub_sub_cancel_right]

private lemma hasFDerivAt_twoPrimaryPotential (hm : m₁ + m₂ = 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ∀ i : Fin 2, z ≠ twoBodyPrimaryConfig i) :
    HasFDerivAt (twoPrimaryPotential m₁ m₂)
      (innerSL ℝ (restrictedGrad (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
        (z - barycenter (twoBodyMassVec m₁ m₂) twoBodyPrimaryConfig))) z := by
  let c := barycenter (twoBodyMassVec m₁ m₂) twoBodyPrimaryConfig
  have hz' : ∀ i : Fin 2, z - c ≠ twoBodyCenteredConfig m₁ m₂ i := fun i h ↦
    hz i (sub_left_injective (h.trans (twoBodyPrimaryConfig_sub_barycenter hm i).symm))
  exact (((hasFDerivAt_restrictedPotential (twoBodyMassVec m₁ m₂) hz').comp z
    ((hasFDerivAt_id z).sub_const c)).congr_of_eventuallyEq
      (.of_forall fun w ↦ twoPrimaryPotential_eq_restrictedPotential hm w)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma lagrangePointL4Centered_sub (hm : m₁ + m₂ = 1) :
    lagrangePointL4Centered m₁ m₂ - twoBodyCenteredConfig m₁ m₂ 0 =
      planarVec (1 / 2) (Real.sqrt 3 / 2) ∧
    lagrangePointL4Centered m₁ m₂ - twoBodyCenteredConfig m₁ m₂ 1 =
      planarVec (-1 / 2) (Real.sqrt 3 / 2) := by
  simp only [lagrangePointL4Centered, twoBodyCenteredConfig_zero, twoBodyCenteredConfig_one,
    planarVec_sub, planarVec_ext_iff]; exact ⟨⟨by linarith, by ring⟩, ⟨by linarith, by ring⟩⟩

private lemma isRestrictedCC_lagrangePointL4Centered (hm : m₁ + m₂ = 1) :
    IsRestrictedCC (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
      (lagrangePointL4Centered m₁ m₂) := by
  refine isRestrictedCC_iff_eq_sum.mpr ⟨fun i h ↦ by
    have hn := norm_lagrangePointL4Centered_sub_twoBodyCenteredConfig hm i; simp [h] at hn, ?_⟩
  rw [Fin.sum_univ_two, norm_lagrangePointL4Centered_sub_twoBodyCenteredConfig hm 0,
    norm_lagrangePointL4Centered_sub_twoBodyCenteredConfig hm 1,
    (lagrangePointL4Centered_sub hm).1, (lagrangePointL4Centered_sub hm).2,
    twoBodyMassVec_zero, twoBodyMassVec_one, lagrangePointL4Centered]
  simp only [one_pow, div_one, planarVec_smul, planarVec_add, planarVec_ext_iff]
  exact ⟨by ring, by linear_combination -(Real.sqrt 3 / 2) * hm⟩

private lemma isRestrictedCC_lagrangePointL5Centered (hm : m₁ + m₂ = 1) :
    IsRestrictedCC (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
      (lagrangePointL5Centered m₁ m₂) := by
  have hQ : planarReflectY.toLinearIsometry ∘ twoBodyCenteredConfig m₁ m₂ =
      twoBodyCenteredConfig m₁ m₂ := funext (Fin.forall_fin_two.mpr
    ⟨by change planarReflectY _ = _; simp [planarReflectY_apply],
      by change planarReflectY _ = _; simp [planarReflectY_apply]⟩)
  have hL : planarReflectY.toLinearIsometry (lagrangePointL4Centered m₁ m₂) =
      lagrangePointL5Centered m₁ m₂ := by
    change planarReflectY _ = _
    simp [lagrangePointL4Centered, lagrangePointL5Centered, planarReflectY_apply, neg_div]
  rw [← hL, ← hQ, isRestrictedCC_comp_linearIsometry_iff planarReflectY.toLinearIsometry]
  exact isRestrictedCC_lagrangePointL4Centered hm

/-- For $m_1 + m_2 = 1$, $L_4 = (0, \sqrt{3}/2)$ is a critical point of `twoPrimaryPotential`. -/
theorem fderiv_twoPrimaryPotential_lagrangePointL4 (hm : m₁ + m₂ = 1) :
    fderiv ℝ (twoPrimaryPotential m₁ m₂) lagrangePointL4 = 0 := by
  have hz : ∀ i : Fin 2, lagrangePointL4 ≠ twoBodyPrimaryConfig i := fun i h ↦ by
    have hn := norm_lagrangePointL4_sub_twoBodyPrimaryConfig i; simp [h] at hn
  rw [(hasFDerivAt_twoPrimaryPotential hm hz).fderiv, lagrangePointL4_sub_barycenter hm,
    (isRestrictedCC_lagrangePointL4Centered hm).restrictedGrad_eq_zero, map_zero]

/-- For $m_1 + m_2 = 1$, $L_5 = (0, -\sqrt{3}/2)$ is a critical point of `twoPrimaryPotential`. -/
theorem fderiv_twoPrimaryPotential_lagrangePointL5 (hm : m₁ + m₂ = 1) :
    fderiv ℝ (twoPrimaryPotential m₁ m₂) lagrangePointL5 = 0 := by
  have hz : ∀ i : Fin 2, lagrangePointL5 ≠ twoBodyPrimaryConfig i := fun i h ↦ by
    have hn := norm_lagrangePointL5_sub_twoBodyPrimaryConfig i; simp [h] at hn
  have hsub : lagrangePointL5 - barycenter (twoBodyMassVec m₁ m₂) twoBodyPrimaryConfig =
      lagrangePointL5Centered m₁ m₂ := by
    rw [lagrangePointL5, barycenter_twoBodyPrimaryConfig hm, lagrangePointL5Centered,
      planarVec_sub, planarVec_ext_iff]; exact ⟨by ring, by ring⟩
  rw [(hasFDerivAt_twoPrimaryPotential hm hz).fderiv, hsub,
    (isRestrictedCC_lagrangePointL5Centered hm).restrictedGrad_eq_zero, map_zero]

/-- Explicit $2 \times 2$ Hessian matrix $D^2 V(L_4)$ at the upper triangular Lagrange point. -/
noncomputable def l4HessianMatrix (m₁ m₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 4, (3 / 4) * Real.sqrt 3 * (m₁ - m₂)],
    ![(3 / 4) * Real.sqrt 3 * (m₁ - m₂), 9 / 4]]

@[simp, grind =] lemma l4HessianMatrix_zero_zero (m₁ m₂ : ℝ) : l4HessianMatrix m₁ m₂ 0 0 = 3 / 4 :=
  by rfl
@[simp, grind =] lemma l4HessianMatrix_zero_one (m₁ m₂ : ℝ) :
    l4HessianMatrix m₁ m₂ 0 1 = (3 / 4) * Real.sqrt 3 * (m₁ - m₂) := by rfl
@[simp, grind =] lemma l4HessianMatrix_one_zero (m₁ m₂ : ℝ) :
    l4HessianMatrix m₁ m₂ 1 0 = (3 / 4) * Real.sqrt 3 * (m₁ - m₂) := by rfl
@[simp, grind =] lemma l4HessianMatrix_one_one (m₁ m₂ : ℝ) : l4HessianMatrix m₁ m₂ 1 1 = 9 / 4 :=
  by rfl

/-- Single-parameter form of `l4HessianMatrix` in terms of $2 m_1 - 1$ when $m_1 + m_2 = 1$. -/
theorem l4HessianMatrix_eq_of_add_eq_one (hm : m₁ + m₂ = 1) :
    l4HessianMatrix m₁ m₂ = Matrix.of ![![3 / 4, (3 / 4) * Real.sqrt 3 * (2 * m₁ - 1)],
      ![(3 / 4) * Real.sqrt 3 * (2 * m₁ - 1), 9 / 4]] := by
  dsimp only [l4HessianMatrix]; rw [show m₁ - m₂ = 2 * m₁ - 1 by linarith]

/-- Action of `restrictedHessian` at `lagrangePointL4Centered` via `l4HessianMatrix`. -/
theorem restrictedHessian_lagrangePointL4Centered (hm : m₁ + m₂ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    restrictedHessian (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
        (lagrangePointL4Centered m₁ m₂) v =
      planarVec (l4HessianMatrix m₁ m₂ 0 0 * v 0 + l4HessianMatrix m₁ m₂ 0 1 * v 1)
        (l4HessianMatrix m₁ m₂ 1 0 * v 0 + l4HessianMatrix m₁ m₂ 1 1 * v 1) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nth_rw 1 [← planarVec_eta v]
  rw [restrictedHessian_apply, Fin.sum_univ_two,
    norm_lagrangePointL4Centered_sub_twoBodyCenteredConfig hm 0,
    norm_lagrangePointL4Centered_sub_twoBodyCenteredConfig hm 1,
    (lagrangePointL4Centered_sub hm).1, (lagrangePointL4Centered_sub hm).2,
    twoBodyMassVec_zero, twoBodyMassVec_one]
  simp only [one_pow, div_one, inner_planarVec, planarVec_smul, planarVec_sub, planarVec_add,
    l4HessianMatrix_zero_zero, l4HessianMatrix_zero_one, l4HessianMatrix_one_zero,
    l4HessianMatrix_one_one, planarVec_ext_iff]
  exact ⟨by linear_combination -(1 / 4 * v 0) * hm,
    by linear_combination (3 / 4 * (m₁ + m₂) * v 1) * hsq + (5 / 4 * v 1) * hm⟩

/-- Second Fréchet derivative of `twoPrimaryPotential` at $L_4$ via `l4HessianMatrix`. -/
theorem fderiv_fderiv_twoPrimaryPotential_lagrangePointL4_apply (hm : m₁ + m₂ = 1)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (twoPrimaryPotential m₁ m₂)) lagrangePointL4 u v =
      (l4HessianMatrix m₁ m₂ 0 0 * u 0 + l4HessianMatrix m₁ m₂ 0 1 * u 1) * v 0 +
        (l4HessianMatrix m₁ m₂ 1 0 * u 0 + l4HessianMatrix m₁ m₂ 1 1 * u 1) * v 1 := by
  let c := barycenter (twoBodyMassVec m₁ m₂) twoBodyPrimaryConfig
  have hne : ∀ i : Fin 2, lagrangePointL4 ≠ twoBodyPrimaryConfig i := fun i h ↦ by
    have hn := norm_lagrangePointL4_sub_twoBodyPrimaryConfig i; simp [h] at hn
  have hmem : {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z ≠ twoBodyPrimaryConfig i} ∈
      𝓝 lagrangePointL4 := by
    rw [show {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z ≠ twoBodyPrimaryConfig i} =
      ⋂ i : Fin 2, {twoBodyPrimaryConfig i}ᶜ by ext z; simp]
    exact Filter.iInter_mem.mpr fun i ↦ isOpen_compl_singleton.mem_nhds (hne i)
  have hev : fderiv ℝ (twoPrimaryPotential m₁ m₂) =ᶠ[𝓝 lagrangePointL4]
      fun z ↦ (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (restrictedGrad (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂) (z - c)) :=
    Filter.eventually_of_mem hmem fun _ hz ↦ (hasFDerivAt_twoPrimaryPotential hm hz).fderiv
  have hz_sub : lagrangePointL4 - c = lagrangePointL4Centered m₁ m₂ :=
    lagrangePointL4_sub_barycenter hm
  have h₁ := (hasFDerivAt_restrictedGrad (twoBodyMassVec m₁ m₂)
    (hz_sub.symm ▸ (isRestrictedCC_lagrangePointL4Centered hm).ne_heavy)).comp
    lagrangePointL4 ((hasFDerivAt_id lagrangePointL4).sub_const c)
  have hgrad : HasFDerivAt
      (fun z ↦ restrictedGrad (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂) (z - c))
      (restrictedHessian (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
        (lagrangePointL4Centered m₁ m₂)) lagrangePointL4 :=
    (hz_sub ▸ h₁).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  rw [((((innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).comp lagrangePointL4
    hgrad).congr_of_eventuallyEq hev).fderiv, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, restrictedHessian_lagrangePointL4Centered hm u]
  conv_lhs => rw [← planarVec_eta v, inner_planarVec]

/-- The trace of `l4HessianMatrix m₁ m₂` equals $3$. -/
@[simp, grind =] theorem trace_l4HessianMatrix (m₁ m₂ : ℝ) : (l4HessianMatrix m₁ m₂).trace = 3 := by
  rw [Matrix.trace_fin_two, l4HessianMatrix_zero_zero, l4HessianMatrix_one_one]; norm_num

/-- Determinant $\det D^2 V(L_4) = \frac{27}{4} m_1 m_2$ when $m_1 + m_2 = 1$. -/
theorem det_l4HessianMatrix (hm : m₁ + m₂ = 1) :
    (l4HessianMatrix m₁ m₂).det = (27 / 4) * m₁ * m₂ := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Matrix.det_fin_two, l4HessianMatrix_zero_zero, l4HessianMatrix_zero_one,
    l4HessianMatrix_one_zero, l4HessianMatrix_one_one]
  linear_combination -(9 / 16 * (m₁ - m₂) ^ 2) * hsq - 27 / 16 * (m₁ + m₂ + 1) * hm

/-- `l4HessianMatrix m₁ m₂` is symmetric for all $m_1, m_2 \in \mathbb{R}$. -/
theorem isSymm_l4HessianMatrix (m₁ m₂ : ℝ) : (l4HessianMatrix m₁ m₂).IsSymm :=
  Matrix.IsSymm.ext_iff.mpr (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨rfl, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, rfl⟩⟩)

/-- Positive definiteness of $D^2 V(L_4)$ for $m_1, m_2 > 0$ with $m_1 + m_2 = 1$. -/
theorem posDef_l4HessianMatrix (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ + m₂ = 1) :
    (l4HessianMatrix m₁ m₂).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_l4HessianMatrix m₁ m₂), fun x hx ↦ ?_⟩
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hquad : star x ⬝ᵥ (l4HessianMatrix m₁ m₂ *ᵥ x) =
      (3 / 4) * (x 0 + Real.sqrt 3 * (m₁ - m₂) * x 1) ^ 2 + 9 * m₁ * m₂ * (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      l4HessianMatrix_zero_zero, l4HessianMatrix_zero_one, l4HessianMatrix_one_zero,
      l4HessianMatrix_one_one]
    linear_combination -(3 / 4 * (m₁ - m₂) ^ 2 * x 1 ^ 2) * hsq -
      (9 / 4 * x 1 ^ 2 * (m₁ + m₂ + 1)) * hm
  rw [hquad]; by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun hx0 ↦ hx (funext (Fin.forall_fin_two.mpr ⟨hx0, hx1⟩))
    rw [hx1]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]; positivity
  · linarith [show 0 < 9 * m₁ * m₂ * (x 1) ^ 2 by positivity,
      show 0 ≤ (3 / 4) * (x 0 + Real.sqrt 3 * (m₁ - m₂) * x 1) ^ 2 by positivity]

/-- Non-degeneracy of `lagrangePointL4Centered` for $m_1, m_2 > 0$ with $m_1 + m_2 = 1$. -/
theorem isNonDegenerateRestrictedCC_lagrangePointL4Centered (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm : m₁ + m₂ = 1) :
    IsNonDegenerateRestrictedCC (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
      (lagrangePointL4Centered m₁ m₂) := by
  refine isNonDegenerateRestrictedCC_iff.mpr ⟨isRestrictedCC_lagrangePointL4Centered hm, ?_⟩
  let L := (restrictedHessian (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
    (lagrangePointL4Centered m₁ m₂)).toLinearMap
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hv0 : L v = 0 := hv
    rw [ContinuousLinearMap.coe_coe, restrictedHessian_lagrangePointL4Centered hm v,
      ← planarVec_zero, planarVec_ext_iff] at hv0
    have hvec0 := (posDef_l4HessianMatrix hm₁ hm₂ hm).mulVec_injective ((funext
      (Fin.forall_fin_two.mpr ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv0.1,
        by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv0.2⟩)).trans
      (Matrix.mulVec_zero _).symm)
    rw [← planarVec_eta v, show v 0 = 0 from congr_fun hvec0 0,
      show v 1 = 0 from congr_fun hvec0 1, planarVec_zero]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Non-degeneracy of `lagrangePointL5Centered` for $m_1, m_2 > 0$ with $m_1 + m_2 = 1$. -/
theorem isNonDegenerateRestrictedCC_lagrangePointL5Centered (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hm : m₁ + m₂ = 1) :
    IsNonDegenerateRestrictedCC (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
      (lagrangePointL5Centered m₁ m₂) := by
  have hQ : planarReflectY ∘ twoBodyCenteredConfig m₁ m₂ = twoBodyCenteredConfig m₁ m₂ :=
    funext (Fin.forall_fin_two.mpr ⟨by simp [planarReflectY_apply],
      by simp [planarReflectY_apply]⟩)
  have hL : planarReflectY (lagrangePointL4Centered m₁ m₂) = lagrangePointL5Centered m₁ m₂ := by
    simp [lagrangePointL4Centered, lagrangePointL5Centered, planarReflectY_apply, neg_div]
  rw [← hL, ← hQ, isNonDegenerateRestrictedCC_comp_linearIsometry_iff planarReflectY]
  exact isNonDegenerateRestrictedCC_lagrangePointL4Centered hm₁ hm₂ hm

/-- Smaller eigenvalue $\lambda_2 = \frac{3}{2}(1 - \sqrt{1 - 3 m_1 m_2})$ of $D^2 V(L_4)$. -/
noncomputable def l4EigenvalueMin (m₁ m₂ : ℝ) : ℝ :=
  (3 / 2) * (1 - Real.sqrt (1 - 3 * m₁ * m₂))
/-- Larger eigenvalue $\lambda_1 = \frac{3}{2}(1 + \sqrt{1 - 3 m_1 m_2})$ of $D^2 V(L_4)$. -/
noncomputable def l4EigenvalueMax (m₁ m₂ : ℝ) : ℝ :=
  (3 / 2) * (1 + Real.sqrt (1 - 3 * m₁ * m₂))

/-- Discriminant identity $1 - 3 m_1 m_2 = 3 m_1^2 - 3 m_1 + 1$ when $m_1 + m_2 = 1$. -/
theorem one_sub_three_mul_eq_quadratic (hm : m₁ + m₂ = 1) :
    1 - 3 * m₁ * m₂ = 3 * m₁ ^ 2 - 3 * m₁ + 1 := by linear_combination -3 * m₁ * hm

/-- Completed-square forms $3(m_1 - 1/2)^2 + 1/4 = 3((m_1 - 1/2)^2 + 1/12)$ of $3m_1^2-3m_1+1$. -/
theorem quadratic_eq_three_mul_sq_add (m₁ : ℝ) :
    3 * m₁ ^ 2 - 3 * m₁ + 1 = 3 * (m₁ - 1 / 2) ^ 2 + 1 / 4 ∧
      3 * m₁ ^ 2 - 3 * m₁ + 1 = 3 * ((m₁ - 1 / 2) ^ 2 + 1 / 12) := ⟨by ring, by ring⟩

private lemma quarter_le_one_sub_three_mul (hm : m₁ + m₂ = 1) : 1 / 4 ≤ 1 - 3 * m₁ * m₂ := by
  rw [one_sub_three_mul_eq_quadratic hm, (quadratic_eq_three_mul_sq_add m₁).1]
  nlinarith [sq_nonneg (m₁ - 1 / 2)]

/-- Single-parameter formula for $\lambda_2$ in terms of $3 m_1^2 - 3 m_1 + 1$ ($m_1+m_2=1$). -/
theorem l4EigenvalueMin_eq_of_add_eq_one (hm : m₁ + m₂ = 1) :
    l4EigenvalueMin m₁ m₂ = (3 / 2) * (1 - Real.sqrt (3 * m₁ ^ 2 - 3 * m₁ + 1)) := by
  rw [l4EigenvalueMin, one_sub_three_mul_eq_quadratic hm]

/-- Single-parameter formula for $\lambda_1$ in terms of $3 m_1^2 - 3 m_1 + 1$ ($m_1+m_2=1$). -/
theorem l4EigenvalueMax_eq_of_add_eq_one (hm : m₁ + m₂ = 1) :
    l4EigenvalueMax m₁ m₂ = (3 / 2) * (Real.sqrt (3 * m₁ ^ 2 - 3 * m₁ + 1) + 1) := by
  rw [l4EigenvalueMax, one_sub_three_mul_eq_quadratic hm, add_comm 1]

@[simp, grind =] lemma l4EigenvalueMax_add_l4EigenvalueMin (m₁ m₂ : ℝ) :
    l4EigenvalueMax m₁ m₂ + l4EigenvalueMin m₁ m₂ = 3 := by
  dsimp only [l4EigenvalueMax, l4EigenvalueMin]; ring
lemma l4EigenvalueMax_sub_l4EigenvalueMin (m₁ m₂ : ℝ) :
    l4EigenvalueMax m₁ m₂ - l4EigenvalueMin m₁ m₂ = 3 * Real.sqrt (1 - 3 * m₁ * m₂) := by
  dsimp only [l4EigenvalueMax, l4EigenvalueMin]; ring
lemma l4EigenvalueMax_mul_l4EigenvalueMin (hm : m₁ + m₂ = 1) :
    l4EigenvalueMax m₁ m₂ * l4EigenvalueMin m₁ m₂ = (27 / 4) * m₁ * m₂ := by
  have hsq : Real.sqrt (1 - 3 * m₁ * m₂) ^ 2 = 1 - 3 * m₁ * m₂ :=
    Real.sq_sqrt (by linarith [quarter_le_one_sub_three_mul hm])
  dsimp only [l4EigenvalueMax, l4EigenvalueMin]; linear_combination -(9 / 4) * hsq

/-- Strict separation $\lambda_2 < \lambda_1$ whenever $m_1 + m_2 = 1$. -/
theorem l4EigenvalueMin_lt_l4EigenvalueMax (hm : m₁ + m₂ = 1) :
    l4EigenvalueMin m₁ m₂ < l4EigenvalueMax m₁ m₂ := by
  have hpos : 0 < Real.sqrt (1 - 3 * m₁ * m₂) :=
    Real.sqrt_pos.mpr (by linarith [quarter_le_one_sub_three_mul hm])
  linarith [l4EigenvalueMax_sub_l4EigenvalueMin m₁ m₂]

/-- Characteristic polynomial $(X - \lambda_1)(X - \lambda_2)$ of `l4HessianMatrix`. -/
theorem charpoly_l4HessianMatrix (hm : m₁ + m₂ = 1) :
    (l4HessianMatrix m₁ m₂).charpoly =
      (Polynomial.X - Polynomial.C (l4EigenvalueMax m₁ m₂)) *
        (Polynomial.X - Polynomial.C (l4EigenvalueMin m₁ m₂)) := by
  rw [Matrix.charpoly_fin_two, trace_l4HessianMatrix, det_l4HessianMatrix hm,
    ← l4EigenvalueMax_add_l4EigenvalueMin m₁ m₂, ← l4EigenvalueMax_mul_l4EigenvalueMin hm,
    map_add, map_mul]; ring

/-- Complete eigenvalue characterization of `restrictedHessian` at $L_4$ when $m_1 + m_2 = 1$. -/
theorem hasEigenvalue_restrictedHessian_lagrangePointL4Centered_iff (hm : m₁ + m₂ = 1) {μ : ℝ} :
    Module.End.HasEigenvalue
        (restrictedHessian (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
          (lagrangePointL4Centered m₁ m₂)).toLinearMap μ ↔
      μ = l4EigenvalueMax m₁ m₂ ∨ μ = l4EigenvalueMin m₁ m₂ := by
  let b := Module.Basis.ofEquivFun (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
  let H := (restrictedHessian (twoBodyMassVec m₁ m₂) (twoBodyCenteredConfig m₁ m₂)
    (lagrangePointL4Centered m₁ m₂)).toLinearMap
  have hM : LinearMap.toMatrix b b H = l4HessianMatrix m₁ m₂ := by
    refine Matrix.ext (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    · rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
        restrictedHessian_lagrangePointL4Centered hm]; simp [b, Module.Basis.ofEquivFun]
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, ← LinearMap.charpoly_toMatrix H b, hM,
    charpoly_l4HessianMatrix hm, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

/-- Eigenvalue property for `l4EigenvalueMax m₁ m₂` at $L_4$ when $m_1 + m_2 = 1$. -/
theorem hasEigenvalue_restrictedHessian_lagrangePointL4Centered_max (hm : m₁ + m₂ = 1) :
    Module.End.HasEigenvalue (restrictedHessian (twoBodyMassVec m₁ m₂)
      (twoBodyCenteredConfig m₁ m₂) (lagrangePointL4Centered m₁ m₂)).toLinearMap
      (l4EigenvalueMax m₁ m₂) :=
  (hasEigenvalue_restrictedHessian_lagrangePointL4Centered_iff hm).mpr (Or.inl rfl)

/-- Eigenvalue property for `l4EigenvalueMin m₁ m₂` at $L_4$ when $m_1 + m_2 = 1$. -/
theorem hasEigenvalue_restrictedHessian_lagrangePointL4Centered_min (hm : m₁ + m₂ = 1) :
    Module.End.HasEigenvalue (restrictedHessian (twoBodyMassVec m₁ m₂)
      (twoBodyCenteredConfig m₁ m₂) (lagrangePointL4Centered m₁ m₂)).toLinearMap
      (l4EigenvalueMin m₁ m₂) :=
  (hasEigenvalue_restrictedHessian_lagrangePointL4Centered_iff hm).mpr (Or.inr rfl)

/-- At $(m_1, m_2) = (1/4, 3/4)$, $\lambda_1 - \lambda_2 = 3\sqrt{7}/4 \not< \sqrt{3}$. -/
theorem not_l4Eigenvalue_diff_lt_sqrt_three_quarter :
    ¬ (l4EigenvalueMax (1 / 4) (3 / 4) - l4EigenvalueMin (1 / 4) (3 / 4) < Real.sqrt 3) := by
  rw [l4EigenvalueMax_sub_l4EigenvalueMin, not_lt,
    show (1 : ℝ) - 3 * (1 / 4) * (3 / 4) = 7 / 16 by norm_num]
  exact (sq_le_sq₀ (Real.sqrt_nonneg 3) (by positivity)).mp
    (by rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)

/-- At $(m_1, m_2) = (1/4, 3/4)$, $\lambda_1 \not< \frac{3}{2}(1 + 1/\sqrt{3})$. -/
theorem not_l4EigenvalueMax_lt_quarter :
    ¬ (l4EigenvalueMax (1 / 4) (3 / 4) < (3 / 2) * (1 + 1 / Real.sqrt 3)) := by
  rw [l4EigenvalueMax, not_lt, show (1 : ℝ) - 3 * (1 / 4) * (3 / 4) = 7 / 16 by norm_num]
  linarith [(sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3) (Real.sqrt_nonneg _)).mp
    (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num :
      (1 / Real.sqrt 3) ^ 2 ≤ Real.sqrt (7 / 16) ^ 2)]

/-- For $m_1 + m_2 = 1$, $\lambda_1 - \lambda_2 < \sqrt{3}$ holds iff $1/3 < m_1 < 2/3$. -/
theorem l4Eigenvalue_diff_lt_sqrt_three_iff (hm : m₁ + m₂ = 1) :
    l4EigenvalueMax m₁ m₂ - l4EigenvalueMin m₁ m₂ < Real.sqrt 3 ↔ 1 / 3 < m₁ ∧ m₁ < 2 / 3 := by
  rw [l4EigenvalueMax_sub_l4EigenvalueMin, ← sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg 3),
    mul_pow, Real.sq_sqrt (by linarith [quarter_le_one_sub_three_mul hm]),
    Real.sq_sqrt (by norm_num), one_sub_three_mul_eq_quadratic hm]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by nlinarith⟩
  rcases mul_pos_iff.mp (show (3 * m₁ - 1) * (2 - 3 * m₁) > 0 by linarith) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith⟩
  · linarith

/-- For $m_1 + m_2 = 1$, $\lambda_1 < \frac{3}{2}(1 + 1/\sqrt{3})$ holds iff $1/3 < m_1 < 2/3$. -/
theorem l4EigenvalueMax_lt_three_halves_one_add_inv_sqrt_three_iff (hm : m₁ + m₂ = 1) :
    l4EigenvalueMax m₁ m₂ < (3 / 2) * (1 + 1 / Real.sqrt 3) ↔ 1 / 3 < m₁ ∧ m₁ < 2 / 3 := by
  rw [← l4Eigenvalue_diff_lt_sqrt_three_iff hm, l4EigenvalueMax_sub_l4EigenvalueMin,
    l4EigenvalueMax]
  have hinv : 3 * (1 / Real.sqrt 3) = Real.sqrt 3 := by
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma half_le_sqrt_one_sub_three_mul (hm : m₁ + m₂ = 1) :
    1 / 2 ≤ Real.sqrt (1 - 3 * m₁ * m₂) := by
  rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (quarter_le_one_sub_three_mul hm)

private lemma sqrt_one_sub_three_mul_lt_one (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ + m₂ = 1) :
    Real.sqrt (1 - 3 * m₁ * m₂) < 1 := by
  nth_rw 2 [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by linarith [quarter_le_one_sub_three_mul hm])
    (by nlinarith [mul_pos hm₁ hm₂])

/-- Strict positivity $\lambda_2 > 0$ for $m_1, m_2 > 0$ with $m_1 + m_2 = 1$. -/
theorem l4EigenvalueMin_pos (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ + m₂ = 1) :
    0 < l4EigenvalueMin m₁ m₂ := by
  dsimp only [l4EigenvalueMin]; linarith [sqrt_one_sub_three_mul_lt_one hm₁ hm₂ hm]
/-- Sharp upper bound $\lambda_2 \le 3/4$ for $m_1 + m_2 = 1$. -/
theorem l4EigenvalueMin_le (hm : m₁ + m₂ = 1) : l4EigenvalueMin m₁ m₂ ≤ 3 / 4 := by
  dsimp only [l4EigenvalueMin]; linarith [half_le_sqrt_one_sub_three_mul hm]
/-- Sharp lower bound $3/2 \le \lambda_1 - \lambda_2$ for $m_1 + m_2 = 1$. -/
theorem l4Eigenvalue_diff_ge (hm : m₁ + m₂ = 1) :
    3 / 2 ≤ l4EigenvalueMax m₁ m₂ - l4EigenvalueMin m₁ m₂ := by
  rw [l4EigenvalueMax_sub_l4EigenvalueMin]; linarith [half_le_sqrt_one_sub_three_mul hm]
/-- Sharp upper bound $\lambda_1 - \lambda_2 < 3$ for $m_1, m_2 > 0$ with $m_1 + m_2 = 1$. -/
theorem l4Eigenvalue_diff_lt (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ + m₂ = 1) :
    l4EigenvalueMax m₁ m₂ - l4EigenvalueMin m₁ m₂ < 3 := by
  rw [l4EigenvalueMax_sub_l4EigenvalueMin]; linarith [sqrt_one_sub_three_mul_lt_one hm₁ hm₂ hm]
/-- Sharp lower bound $9/4 \le \lambda_1$ for $m_1 + m_2 = 1$. -/
theorem l4EigenvalueMax_ge (hm : m₁ + m₂ = 1) : 9 / 4 ≤ l4EigenvalueMax m₁ m₂ := by
  dsimp only [l4EigenvalueMax]; linarith [half_le_sqrt_one_sub_three_mul hm]
/-- Sharp upper bound $\lambda_1 < 3$ for $m_1, m_2 > 0$ with $m_1 + m_2 = 1$. -/
theorem l4EigenvalueMax_lt (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm : m₁ + m₂ = 1) :
    l4EigenvalueMax m₁ m₂ < 3 := by
  dsimp only [l4EigenvalueMax]; linarith [sqrt_one_sub_three_mul_lt_one hm₁ hm₂ hm]

/-- Remainder bounds $0 \le \lambda_2 - \frac{9}{4} m_1 m_2 \le 3 (m_1 m_2)^2$ ($m_1+m_2=1$). -/
theorem l4EigenvalueMin_sub_linear_bounds (hm : m₁ + m₂ = 1) :
    0 ≤ l4EigenvalueMin m₁ m₂ - (9 / 4) * (m₁ * m₂) ∧
      l4EigenvalueMin m₁ m₂ - (9 / 4) * (m₁ * m₂) ≤ 3 * (m₁ * m₂) ^ 2 := by
  set s : ℝ := Real.sqrt (1 - 3 * m₁ * m₂)
  have hs_sq : s ^ 2 = 1 - 3 * m₁ * m₂ :=
    Real.sq_sqrt (by linarith [quarter_le_one_sub_three_mul hm])
  have hs_ge : 1 / 2 ≤ s := half_le_sqrt_one_sub_three_mul hm
  have heq : l4EigenvalueMin m₁ m₂ - (9 / 4) * (m₁ * m₂) =
      27 * (m₁ * m₂) ^ 2 / (4 * (1 + s) ^ 2) := by
    rw [l4EigenvalueMin, eq_div_iff (by positivity)]
    linear_combination (-6 * (1 + s) - 9 * m₁ * m₂) * hs_sq
  rw [heq]; have hden : 9 ≤ 4 * (1 + s) ^ 2 := by nlinarith
  exact ⟨by positivity, (div_le_iff₀ (by linarith)).mpr (by nlinarith [sq_nonneg (m₁ * m₂)])⟩

end UnequalMassLagrangePoint

/-- Asymptotic expansion $\lambda_2(m_1, 1 - m_1) - \frac{9}{4} m_1 (1 - m_1) =
\mathcal{O}((m_1 (1 - m_1))^2)$ as $m_1 \to 0^+$. -/
theorem l4EigenvalueMin_sub_linear_isBigO :
    (fun m₁ : ℝ ↦ l4EigenvalueMin m₁ (1 - m₁) - (9 / 4) * (m₁ * (1 - m₁)))
      =O[𝓝[>] (0 : ℝ)] (fun m₁ : ℝ ↦ (m₁ * (1 - m₁)) ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨3, Filter.Eventually.of_forall fun m₁ ↦ ?_⟩
  obtain ⟨hnn, hle⟩ := l4EigenvalueMin_sub_linear_bounds (m₁ := m₁) (m₂ := 1 - m₁) (by ring)
  rwa [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg _)]

/-- Equal-mass smaller eigenvalue $\lambda_2(1/2, 1/2) = 3/4$. -/
theorem l4EigenvalueMin_equalMass : l4EigenvalueMin (1 / 2) (1 / 2) = 3 / 4 := by
  rw [l4EigenvalueMin, show (1 : ℝ) - 3 * (1 / 2) * (1 / 2) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num

/-- Equal-mass larger eigenvalue $\lambda_1(1/2, 1/2) = 9/4$. -/
theorem l4EigenvalueMax_equalMass : l4EigenvalueMax (1 / 2) (1 / 2) = 9 / 4 := by
  rw [l4EigenvalueMax, show (1 : ℝ) - 3 * (1 / 2) * (1 / 2) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num

/-- Action of `l4HessianMatrix (1 / 2) (1 / 2)` on the horizontal unit vector $(1, 0)$. -/
theorem l4HessianMatrix_equalMass_mulVec_e0 :
    l4HessianMatrix (1 / 2) (1 / 2) *ᵥ ![1, 0] = (3 / 4 : ℝ) • ![1, 0] :=
  funext (Fin.forall_fin_two.mpr ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩)

/-- Action of `l4HessianMatrix (1 / 2) (1 / 2)` on the vertical unit vector $(0, 1)$. -/
theorem l4HessianMatrix_equalMass_mulVec_e1 :
    l4HessianMatrix (1 / 2) (1 / 2) *ᵥ ![0, 1] = (9 / 4 : ℝ) • ![0, 1] :=
  funext (Fin.forall_fin_two.mpr ⟨by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two],
    by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩)

/-- Equal-mass eigenvector $(1, 0)$ of `restrictedHessian` at $L_4$ with eigenvalue $3/4$. -/
theorem hasEigenvector_restrictedHessian_lagrangePointL4_e0 :
    Module.End.HasEigenvector
      (restrictedHessian twoBodyEqualMass twoBodyPrimaryConfig lagrangePointL4).toLinearMap
      (3 / 4) (planarVec 1 0) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, fun h ↦ by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h⟩
  change restrictedHessian _ _ (planarVec 0 (Real.sqrt 3 / 2)) _ = (3 / 4 : ℝ) • planarVec 1 0
  rw [restrictedHessian_twoBodyPrimary_equilateral, planarVec_smul]; congr 1; ring

/-- Equal-mass eigenvector $(0, 1)$ of `restrictedHessian` at $L_4$ with eigenvalue $9/4$. -/
theorem hasEigenvector_restrictedHessian_lagrangePointL4_e1 :
    Module.End.HasEigenvector
      (restrictedHessian twoBodyEqualMass twoBodyPrimaryConfig lagrangePointL4).toLinearMap
      (9 / 4) (planarVec 0 1) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, fun h ↦ by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩
  change restrictedHessian _ _ (planarVec 0 (Real.sqrt 3 / 2)) _ = (9 / 4 : ℝ) • planarVec 0 1
  rw [restrictedHessian_twoBodyPrimary_equilateral, planarVec_smul]; congr 1; ring

/-- Planar equilateral $L_4$ benchmark: $P = ((-1, 0), (1, 0))$ with $\mu = (3, 3)$ satisfies
`IsInducedCC` for the equal-mass two-primary system. -/
theorem isInducedCC_twoBodyPrimary_equilateral :
    IsInducedCC twoBodyEqualMass twoBodyPrimaryConfig (planarVec 0 (Real.sqrt 3 / 2))
      (fun _ : Fin 2 ↦ (3 : ℝ)) ![planarVec (-1) 0, planarVec 1 0] := by
  set P : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![planarVec (-1) 0, planarVec 1 0]
  have hcf : IsCollisionFree P := isCollisionFree_iff.mpr (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨fun h ↦ absurd rfl h, fun _ h ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [P] at h0⟩,
     Fin.forall_fin_two.mpr ⟨fun _ h ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [P] at h0,
      fun h ↦ absurd rfl h⟩⟩)
  have hn01 : ‖P 0 - P 1‖ = 2 := (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp (by
    change ‖planarVec (-1) 0 - planarVec 1 0‖ ^ 2 = 2 ^ 2
    rw [planarVec_sub, norm_sq_planarVec]; norm_num)
  refine (isInducedCC_iff_inducedGrad_eq_zero (fun _ ↦ by norm_num)).mpr
    ⟨hcf, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩ <;>
    rw [inducedGrad_apply, newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_two]
  · rw [sub_self, smul_zero, zero_add, hn01]
    change restrictedHessian _ _ (planarVec 0 (Real.sqrt 3 / 2)) (planarVec (-1) 0) +
      ((3 : ℝ) / 2 ^ 3) • (planarVec 1 0 - planarVec (-1) 0) = 0
    rw [restrictedHessian_twoBodyPrimary_equilateral, planarVec_sub, planarVec_smul,
      planarVec_add, ← planarVec_zero, planarVec_ext_iff]; exact ⟨by norm_num, by norm_num⟩
  · rw [sub_self, smul_zero, add_zero, norm_sub_rev, hn01]
    change restrictedHessian _ _ (planarVec 0 (Real.sqrt 3 / 2)) (planarVec 1 0) +
      ((3 : ℝ) / 2 ^ 3) • (planarVec (-1) 0 - planarVec 1 0) = 0
    rw [restrictedHessian_twoBodyPrimary_equilateral, planarVec_sub, planarVec_smul,
      planarVec_add, ← planarVec_zero, planarVec_ext_iff]; exact ⟨by norm_num, by norm_num⟩

/-- Negative benchmark for `IsInducedCC`: shifting $((-1, 0), (1, 0))$ to $((0, 0), (2, 0))$
violates `IsInducedCC` at $L_4$ because its barycenter is nonzero. -/
theorem not_isInducedCC_twoBodyPrimary_shifted :
    ¬ IsInducedCC twoBodyEqualMass twoBodyPrimaryConfig (planarVec 0 (Real.sqrt 3 / 2))
        (fun _ : Fin 2 ↦ (3 : ℝ)) ![planarVec 0 0, planarVec 2 0] := fun hcc ↦ by
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
    (hcc.sum_smul_eq_zero_of_isNonDegenerateRestrictedCC
      isNonDegenerateRestrictedCC_twoBodyPrimary_equilateral)
  rw [Fin.sum_univ_two] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, planarVec_smul,
    PiLp.add_apply, planarVec_apply_zero, WithLp.ofLp_zero, Pi.zero_apply] at h0; norm_num at h0

private noncomputable def axisPairCLM {d : ℝ} (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((-(2 * c / |d| ^ 3)) • PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ ↦ ℝ) 0).smulRight (planarVec 1 0)
    + ((c / |d| ^ 3) • PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ ↦ ℝ) 1).smulRight (planarVec 0 1)

private lemma axisPairCLM_apply (d c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    axisPairCLM (d := d) c w = planarVec (-(2 * c / |d| ^ 3) * w 0) ((c / |d| ^ 3) * w 1) := by
  rw [← planarVec_eta (axisPairCLM (d := d) c w), planarVec_ext_iff]; simp [axisPairCLM]

private lemma hasFDerivAt_inv_norm_cube_planarVec_x {d : ℝ} (hd : d ≠ 0) (c : ℝ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (c / ‖z‖ ^ 3) • z)
      (axisPairCLM (d := d) c) (planarVec d 0) := by
  let u := planarVec d 0
  have hu_norm : ‖u‖ = |d| := by
    rw [norm_planarVec, show d ^ 2 + (0 : ℝ) ^ 2 = d ^ 2 by ring, Real.sqrt_sq_eq_abs]
  have hs_pos : 0 < |d| := abs_pos.mpr hd
  have hscalar : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (‖z‖ ^ 3)⁻¹)
      ((-3 / ‖u‖ ^ 5) • innerSL ℝ u) u :=
    (((hasDerivAt_pow 3 ‖u‖).inv (pow_ne_zero 3 (hu_norm ▸ hs_pos.ne'))).comp_hasFDerivAt u
      (TauCeti.hasFDerivAt_norm_of_ne (norm_ne_zero_iff.mp (hu_norm ▸ hs_pos.ne')))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp; field_simp)
  refine (((hscalar.smul (hasFDerivAt_id u)).const_smul c).congr_of_eventuallyEq
    (.of_forall fun _ ↦ by simp [div_eq_mul_inv, mul_smul])).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
  · have hinn : ⟪u, w⟫_ℝ = d * w 0 := by
      dsimp only [u]; nth_rw 1 [← planarVec_eta w]; rw [inner_planarVec]; ring
    simp [axisPairCLM_apply, hu_norm, hinn, u]; field_simp [hs_pos.ne']
    linear_combination -3 * c * w 0 * (sq_abs d).symm
  · simp [axisPairCLM_apply, hu_norm, u]; field_simp [hs_pos.ne']

private lemma fderiv_anisotropicResidual_xAxisEmbed_apply {k : ℕ} (μ : Fin k → ℝ) (a b : ℝ)
    {x : Fin k → ℝ} (hx : IsCollisionFree x) (V : Fin k → EuclideanSpace ℝ (Fin 2)) (i : Fin k) :
    fderiv ℝ (anisotropicResidual μ a b) (xAxisEmbed ∘ x) V i = planarVec
      (μ i * a * V i 0 + ∑ j : Fin k, (2 * (μ i * μ j) / |x i - x j| ^ 3) * (V i 0 - V j 0))
      (μ i * b * V i 1 - ∑ j : Fin k, (μ i * μ j / |x i - x j| ^ 3) * (V i 1 - V j 1)) := by
  let P : Fin k → EuclideanSpace ℝ (Fin 2) := xAxisEmbed ∘ x
  let projP := fun l : Fin k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 2)) l
  let linCLM := fun l : Fin k ↦
    ((μ l * a) • (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ ↦ ℝ) 0).comp (projP l)).smulRight
      (planarVec 1 0) +
    ((μ l * b) • (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ ↦ ℝ) 1).comp (projP l)).smulRight
      (planarVec 0 1)
  have hlin : ∀ l q, linCLM l q = planarVec (μ l * a * q l 0) (μ l * b * q l 1) := fun l q ↦ by
    rw [← planarVec_eta (linCLM l q), planarVec_ext_iff]; simp [linCLM, projP, mul_assoc]
  have hfd : ∀ l : Fin k, HasFDerivAt (fun q ↦ anisotropicResidual μ a b q l)
      (linCLM l - ∑ j ∈ Finset.univ.erase l,
        (axisPairCLM (d := x l - x j) (μ l * μ j)).comp (projP l - projP j)) P := fun l ↦ by
    have hterm : ∀ j ∈ Finset.univ.erase l, HasFDerivAt
        (fun q : Fin k → EuclideanSpace ℝ (Fin 2) ↦ (μ l * μ j / ‖q l - q j‖ ^ 3) • (q l - q j))
        ((axisPairCLM (d := x l - x j) (μ l * μ j)).comp (projP l - projP j)) P := fun j hj ↦ by
      have h0 := hasFDerivAt_inv_norm_cube_planarVec_x
        (hx.sub_ne_zero (Finset.mem_erase.mp hj).1.symm) (μ l * μ j)
      have hPT : (projP l - projP j) P = planarVec (x l - x j) 0 := by
        simp [P, projP, xAxisEmbed_apply]
      rw [← hPT] at h0
      exact (h0.comp P (projP l - projP j).hasFDerivAt).congr_of_eventuallyEq
        (.of_forall fun _ ↦ rfl)
    exact ((linCLM l).hasFDerivAt.sub (HasFDerivAt.sum hterm)).congr_of_eventuallyEq
      (.of_forall fun q ↦ by dsimp only; rw [anisotropicResidual_apply, gravForce_def]; simp [hlin])
  rw [(hasFDerivAt_pi.mpr hfd).fderiv, ContinuousLinearMap.pi_apply]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, hlin i V, projP, ContinuousLinearMap.proj_apply,
    axisPairCLM_apply]
  rw [← planarVec_eta (_ - _), planarVec_ext_iff]; refine ⟨?_, ?_⟩
  · simp only [PiLp.sub_apply, planarVec_apply_zero, WithLp.ofLp_sum, Finset.sum_apply,
      neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; ring
  · simp only [PiLp.sub_apply, planarVec_apply_one, WithLp.ofLp_sum, Finset.sum_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; ring

private lemma isNonDegenerateInducedCC_l4_moulton_of_ker {k : ℕ} (hk : 2 ≤ k)
    {μ : Fin k → ℝ} (hμ : ∀ j, 0 < μ j)
    (hker : ∀ V : Fin k → EuclideanSpace ℝ (Fin 2), (∀ i : Fin k,
      (μ i * (3 / 4) * V i 0 + ∑ j : Fin k,
        (2 * (μ i * μ j) / |moultonConfig μ (3 / 4) i - moultonConfig μ (3 / 4) j| ^ 3) *
          (V i 0 - V j 0) = 0) ∧
      (μ i * (9 / 4) * V i 1 - ∑ j : Fin k,
        (μ i * μ j / |moultonConfig μ (3 / 4) i - moultonConfig μ (3 / 4) j| ^ 3) *
          (V i 1 - V j 1) = 0)) → V = 0) :
    IsNonDegenerateInducedCC twoBodyEqualMass twoBodyPrimaryConfig lagrangePointL4 μ
      (xAxisEmbed ∘ moultonConfig μ (3 / 4)) := by
  have hH : ∀ v, restrictedHessian twoBodyEqualMass twoBodyPrimaryConfig lagrangePointL4 v =
      planarVec ((3 / 4) * v 0) ((9 / 4) * v 1) := fun v ↦ by
    nth_rw 1 [← planarVec_eta v]; exact restrictedHessian_twoBodyPrimary_equilateral (v 0) (v 1)
  have ha : (0 : ℝ) < 3 / 4 := by norm_num
  rw [isNonDegenerateInducedCC_iff_anisotropic hH]
  refine ⟨(isAnisotropicCC_xAxisEmbed_iff hμ ha (9 / 4)).mpr
    ⟨barycenter_moultonConfig μ (3 / 4), isCentralConfigWith_moultonConfig hk hμ ha⟩, ?_⟩
  let L := (fderiv ℝ (anisotropicResidual μ (3 / 4) (9 / 4))
    (xAxisEmbed ∘ moultonConfig μ (3 / 4))).toLinearMap
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro V hV; refine hker V fun i ↦ ?_
    have hi : L V i = 0 := congr_fun hV i
    rwa [ContinuousLinearMap.coe_coe, fderiv_anisotropicResidual_xAxisEmbed_apply μ (3 / 4) (9 / 4)
      (isCollisionFree_moultonConfig hk hμ ha) V i, ← planarVec_zero, planarVec_ext_iff] at hi
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Horizontal equal-mass two-light-body Moulton configuration $P_2 = ((-r, 0), (r, 0))$ with
$r = (1/6)^{1/3}$ at $L_4$. -/
noncomputable def l4TwoLightMoultonConfig : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  xAxisEmbed ∘ moultonConfig (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (3 / 4)

/-- Closed-form coordinates $((-r, 0), (r, 0))$ of `l4TwoLightMoultonConfig`. -/
theorem l4TwoLightMoultonConfig_eq :
    l4TwoLightMoultonConfig = ![planarVec (-((1 / 6 : ℝ) ^ ((1 : ℝ) / 3))) 0,
      planarVec ((1 / 6 : ℝ) ^ ((1 : ℝ) / 3)) 0] := by
  dsimp only [l4TwoLightMoultonConfig]
  rw [moultonConfig_const_fin_two (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3 / 4),
    show (1 / 2 : ℝ) / (4 * (3 / 4)) = 1 / 6 by norm_num]
  exact funext (Fin.forall_fin_two.mpr ⟨by simp [xAxisEmbed_apply], by simp [xAxisEmbed_apply]⟩)

/-- `l4TwoLightMoultonConfig` is a non-degenerate induced central configuration at $L_4$. -/
theorem isNonDegenerateInducedCC_l4TwoLightMoultonConfig :
    IsNonDegenerateInducedCC twoBodyEqualMass twoBodyPrimaryConfig lagrangePointL4
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) l4TwoLightMoultonConfig := by
  set μ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set r : ℝ := (1 / 6 : ℝ) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hx_val : moultonConfig μ (3 / 4) = ![-r, r] := by
    dsimp only [μ, r]; rw [moultonConfig_const_fin_two (by norm_num) (by norm_num)]
    congr 2 <;> norm_num
  have h2r : |(-r) - r| ^ 3 = 4 / 3 := by
    rw [show -r - r = -(2 * r) by ring, abs_neg, abs_of_pos (by linarith), mul_pow,
      rpow_one_third_cube (by norm_num : (0 : ℝ) ≤ 1 / 6)]; norm_num
  refine isNonDegenerateInducedCC_l4_moulton_of_ker (by norm_num) (fun _ ↦ by norm_num [μ])
    fun V hV ↦ ?_
  have h0 := hV 0; have h1 := hV 1
  simp only [Fin.sum_univ_two, hx_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_self, mul_zero, add_zero, zero_add] at h0 h1
  rw [abs_sub_comm r (-r)] at h1; simp only [h2r, μ] at h0 h1
  have hV0 : V 0 0 = 0 ∧ V 1 0 = 0 ∧ V 0 1 = 0 ∧ V 1 1 = 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  ext i c; fin_cases i <;> fin_cases c <;> simp [hV0.1, hV0.2.1, hV0.2.2.1, hV0.2.2.2]

/-- Continuation family of normalized non-degenerate $(2 + 2)$-body planar central configurations
near `twoBodyPrimaryConfig` and $L_4$, with light-cluster barycenter and rescaled-coordinate
asymptotics as $\Theta \to 0^+$. -/
theorem exists_twoPlusTwo_l4_continuation_isNonDegenerateCC :
    let μTilde : Fin 2 → ℝ := fun _ ↦ 1 / 2
    ∃ (Q P : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ᶠ Θ in 𝓝[>] (0 : ℝ),
        IsNonDegenerateCC (Fin.append twoBodyEqualMass (Θ • μTilde)) (Fin.append (Q Θ) (P Θ))) ∧
      (∀ i : Fin 2, (fun Θ ↦ Q Θ i - twoBodyPrimaryConfig i) =O[𝓝[>] (0 : ℝ)] (fun Θ ↦ Θ)) ∧
      (∀ j : Fin 2,
        (fun Θ ↦ P Θ j - (lagrangePointL4 + Θ ^ ((1 : ℝ) / 3) • l4TwoLightMoultonConfig j))
          =O[𝓝[>] (0 : ℝ)] (fun Θ ↦ Θ ^ ((2 : ℝ) / 3))) ∧
      ((fun Θ ↦ barycenter (Θ • μTilde) (P Θ) - lagrangePointL4)
        =O[𝓝[>] (0 : ℝ)] (fun Θ ↦ Θ ^ ((2 : ℝ) / 3))) ∧
      (∀ j : Fin 2,
        (fun Θ ↦ rescaledLightCoords Θ (Θ • μTilde) (P Θ) j - l4TwoLightMoultonConfig j)
          =O[𝓝[>] (0 : ℝ)] (fun Θ ↦ Θ ^ ((1 : ℝ) / 3))) := by
  intro μTilde
  have hμSum : ∑ j : Fin 2, μTilde j = 1 := by rw [Fin.sum_univ_two]; norm_num [μTilde]
  obtain ⟨Q, P, hnd, hQ, hP⟩ := exists_continuation_isNonDegenerateCC twoBodyEqualMass_pos
    isNonDegenerateCC_twoBodyPrimaryConfig
    isNonDegenerateRestrictedCC_twoBodyPrimary_equilateral
    (fun _ ↦ by norm_num [μTilde]) hμSum isNonDegenerateInducedCC_l4TwoLightMoultonConfig
  exact ⟨Q, P, hnd, hQ, hP,
    barycenter_light_sub_isBigO isNonDegenerateRestrictedCC_twoBodyPrimary_equilateral hμSum
      isNonDegenerateInducedCC_l4TwoLightMoultonConfig.isInducedCC hP,
    rescaledLightCoords_sub_isBigO isNonDegenerateRestrictedCC_twoBodyPrimary_equilateral hμSum
      isNonDegenerateInducedCC_l4TwoLightMoultonConfig.isInducedCC hP⟩

end Papers.arxiv_2109_09110
