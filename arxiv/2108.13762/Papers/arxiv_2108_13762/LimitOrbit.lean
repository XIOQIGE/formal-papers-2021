module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Cieliebak, Urs Frauenfelder, Martin
   Schwingenheuer, "On Langmuir's periodic orbit", arXiv:2108.13762,
   https://arxiv.org/abs/2108.13762, DOI: https://doi.org/10.1007/s00013-022-01709-1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13762.Dynamics

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Zero-Energy Limit Orbit and Circle Inversion for the Langmuir Problem

Formalization of Section 2, Subsection 2.6 (The Langmuir problem at energy zero, Proposition 2) of
Cieliebak--Frauenfelder--Schwingenheuer, *On Langmuir's periodic orbit* (`arXiv:2108.13762`):

- **Circle inversion and `\widetilde{H}`** (`Langmuir.invertPos`, `Langmuir.invertMom`,
  `Langmuir.invertPhase`, `Langmuir.langmuirSymplectic_fderiv_invertPhase`,
  `Langmuir.tildePotential`, `Langmuir.tildeHamiltonian`, `Langmuir.hamiltonian_invertPhase`,
  `Langmuir.tildeVectorField`): the symplectic cotangent lift
  `(q, p) ↦ (|q|⁻² q, |q|² p - 2⟪q, p⟫q)` of circle inversion `q ↦ 1/\bar{q}` on `{q ≠ 0}`,
  pulling back `H` to `|q|⁴ \widetilde{H}` on `domain = {y > 0}`.
- **Direct radial monotonicity and global existence** (`Langmuir.inner_pos_mom_vectorField`,
  `Langmuir.hasDerivWithinAt_inner_pos_mom`, `Langmuir.inner_pos_mom_pos_of_isLangmuirSolOn`,
  `Langmuir.limitOrbit_Ici_subset_flowInterval`, `Langmuir.flowInterval_limitOrbit_eq_univ`,
  `Langmuir.propLimitOrbit`, `Langmuir.strictMonoOn_norm_limitOrbit`,
  `Langmuir.propLimitOrbit_of_isLangmuirSolOn`): at `E = 0` and `h = 1`, Euler homogeneity gives
  `⟪q, -∇V(q)⟫ = V(q)`, so `d/dt ⟪q, p⟫ = |p|² ≥ 0` with initial value `0` and initial rate
  `7/2 > 0`. This yields `‖q(t)‖ ≥ 1`, energy-cone trapping inside compact subsets of `domain`,
  global existence on `ℝ`, and strict radial monotonicity `r'(t) > 0` for all `t > 0`.

## Main declarations

* `Langmuir.invertPos`, `Langmuir.invertMom`, `Langmuir.invertPhase`,
  `Langmuir.invertPhase_mem_domain_iff`, `Langmuir.norm_invertPos`, `Langmuir.norm_invertMom_sq`,
  `Langmuir.invertPos_invol`, `Langmuir.invertPhase_invol`
* `Langmuir.invertPhaseFDeriv`, `Langmuir.hasFDerivAt_invertPhase`,
  `Langmuir.langmuirSymplectic_fderiv_invertPhase`
* `Langmuir.tildePotential`, `Langmuir.tildeHamiltonian`, `Langmuir.hamiltonian_invertPhase`,
  `Langmuir.tildeVectorField`, `Langmuir.hasFDerivAt_tildeHamiltonian`,
  `Langmuir.tildeVectorField_eq`, `Langmuir.inner_pos_mom_tildeVectorField`,
  `Langmuir.not_exists_globalForward_tildeSol`
* `Langmuir.inner_pos_mom_vectorField`, `Langmuir.hamiltonian_eq_zero_of_isLangmuirSolOn`,
  `Langmuir.hasDerivWithinAt_inner_pos_mom`, `Langmuir.inner_pos_mom_pos_of_isLangmuirSolOn`
* `Langmuir.limitOrbit_Ici_subset_flowInterval`, `Langmuir.flowInterval_limitOrbit_eq_univ`,
  `Langmuir.isLangmuirSolOn_limitOrbit`, `Langmuir.hasDerivAt_norm_limitOrbit`,
  `Langmuir.propLimitOrbit`, `Langmuir.strictMonoOn_norm_limitOrbit`,
  `Langmuir.propLimitOrbit_of_isLangmuirSolOn`

## Source correspondence

* Section 2, Subsection 2.6 (Proposition 2 proof, lines 592--609): `Langmuir.invertPos`,
  `Langmuir.invertMom`, `Langmuir.invertPhase`, `Langmuir.langmuirSymplectic_fderiv_invertPhase`,
  `Langmuir.tildePotential`, `Langmuir.tildeHamiltonian`, `Langmuir.hamiltonian_invertPhase`,
  `Langmuir.tildeVectorField`
* Section 2, Subsection 2.6 (Proposition 2, lines 583--589):
  `Langmuir.inner_pos_mom_vectorField`, `Langmuir.hasDerivWithinAt_inner_pos_mom`,
  `Langmuir.inner_pos_mom_pos_of_isLangmuirSolOn`, `Langmuir.limitOrbit_Ici_subset_flowInterval`,
  `Langmuir.flowInterval_limitOrbit_eq_univ`, `Langmuir.isLangmuirSolOn_limitOrbit`,
  `Langmuir.hasDerivAt_norm_limitOrbit`, `Langmuir.propLimitOrbit`,
  `Langmuir.strictMonoOn_norm_limitOrbit`, `Langmuir.propLimitOrbit_of_isLangmuirSolOn`

## Formalization notes

* In the proof of Proposition 2 (`arXiv:2108.13762`, Section 2.6, line 652), the text writes that
  the auxiliary `\widetilde{H}` trajectory starting at `(0, 1, \sqrt{7/2}, 0)` satisfies
  `\dot{r}(t) < 0` for all `t > 0`. In fact, along any forward solution `(q(s), p(s))` of
  `tildeVectorField` in `domain` from `langmuirInit 0 1`, `f(s) = ‖q(s)‖²` satisfies
  `f'(s) = 4⟪q(s), p(s)⟫` and `f''(s) = -4‖p(s)‖² ≤ 0` with `f''(0) = -14 < 0`, forcing
  `f(s) < 0` in finite forward time and precluding global forward existence inside `domain`
  (`Langmuir.not_exists_globalForward_tildeSol`). Thus `\dot{r}(s) < 0` holds only on the
  auxiliary trajectory's finite maximal forward interval `[0, S_max)`, while the proposition's
  conclusion `\dot{r}(t) > 0` for all `t > 0` in the original coordinates remains valid and is
  proved directly below.
-/

@[expose] public section

open Filter Real Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2108_13762

namespace Langmuir

private theorem posX_eq (z : Phase) : posX z = z.1 0 := rfl
private theorem posY_eq (z : Phase) : posY z = z.1 1 := rfl
private theorem momX_eq (z : Phase) : momX z = z.2 0 := rfl
private theorem momY_eq (z : Phase) : momY z = z.2 1 := rfl

private theorem ne_zero_of_posY {q : Plane} (hy : 0 < q 1) : q ≠ 0 := by
  intro h0
  rw [h0] at hy
  simp at hy

private theorem hasFDerivAt_norm_sq_plane (q : Plane) :
    HasFDerivAt (fun x : Plane ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ q) q := by
  convert (hasStrictFDerivAt_norm_sq q).hasFDerivAt using 1
  ext v
  simp [two_smul]

private theorem hasFDerivAt_norm_plane {q : Plane} (hq : q ≠ 0) :
    HasFDerivAt (fun x : Plane ↦ ‖x‖) (‖q‖⁻¹ • innerSL ℝ q) q := by
  have hqn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hsqrt : HasFDerivAt (fun x : Plane ↦ √(‖x‖ ^ 2))
      ((1 / (2 * √(‖q‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ q)) q :=
    (hasFDerivAt_norm_sq_plane q).sqrt (pow_ne_zero 2 hqn)
  have heq : (fun x : Plane ↦ √(‖x‖ ^ 2)) = fun x : Plane ↦ ‖x‖ :=
    funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
  rw [heq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg q)]
  field_simp

private theorem hasDerivWithinAt_fst {γ : ℝ → Phase} {v : Phase} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun r ↦ (γ r).1) v.1 s t :=
  (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivWithinAt t hγ

private theorem hasDerivWithinAt_snd {γ : ℝ → Phase} {v : Phase} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun r ↦ (γ r).2) v.2 s t :=
  (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivWithinAt t hγ

private theorem hasDerivWithinAt_inner_of_eq {γ : ℝ → Phase} {f_p : Plane} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ ((2 : ℝ) • (γ t).2, f_p) s t) :
    HasDerivWithinAt (fun r ↦ ⟪(γ r).1, (γ r).2⟫_ℝ)
      (2 * ‖(γ t).2‖ ^ 2 + ⟪(γ t).1, f_p⟫_ℝ) s t := by
  have hq := hasDerivWithinAt_fst hγ
  have hp := hasDerivWithinAt_snd hγ
  convert hq.inner ℝ hp using 1
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, add_comm]

/-! ### 1. Circle Inversion and the Auxiliary Hamiltonian `\widetilde{H}` -/

/-- Circle inversion `q ↦ q / ‖q‖²` on configuration space `Plane`, corresponding to
`q ↦ 1 / \bar{q}` in complex coordinates. -/
noncomputable def invertPos (q : Plane) : Plane := (‖q‖ ^ 2)⁻¹ • q

theorem invertPos_def (q : Plane) : invertPos q = (‖q‖ ^ 2)⁻¹ • q := rfl

/-- Symplectic momentum lift `p ↦ ‖q‖² p - 2 ⟪q, p⟫ q` of circle inversion, corresponding to
`p ↦ -q² \bar{p}` in complex coordinates. -/
noncomputable def invertMom (q p : Plane) : Plane := ‖q‖ ^ 2 • p - (2 * ⟪q, p⟫_ℝ) • q

theorem invertMom_def (q p : Plane) :
    invertMom q p = ‖q‖ ^ 2 • p - (2 * ⟪q, p⟫_ℝ) • q := rfl

/-- Cotangent-lift circle inversion `(q, p) ↦ (invertPos q, invertMom q p)` on `Phase`. -/
noncomputable def invertPhase (z : Phase) : Phase := (invertPos z.1, invertMom z.1 z.2)

theorem invertPhase_def (z : Phase) :
    invertPhase z = (invertPos z.1, invertMom z.1 z.2) := rfl

@[simp] theorem invertPhase_fst (z : Phase) : (invertPhase z).1 = invertPos z.1 := rfl
@[simp] theorem invertPhase_snd (z : Phase) : (invertPhase z).2 = invertMom z.1 z.2 := rfl

/-- Circle inversion preserves the upper half-plane domain `{y > 0}`. -/
theorem invertPhase_mem_domain_iff {z : Phase} : invertPhase z ∈ domain ↔ z ∈ domain := by
  simp only [mem_domain_iff, posY_eq, invertPhase_fst, invertPos_def, PiLp.smul_apply, smul_eq_mul]
  constructor
  · intro h
    by_cases hq : z.1 = 0
    · simp [hq] at h
    · have hpos : 0 < (‖z.1‖ ^ 2)⁻¹ := inv_pos.mpr (pow_pos (norm_pos_iff.mpr hq) 2)
      exact (mul_pos_iff_of_pos_left hpos).mp h
  · intro hy
    have hpos : 0 < (‖z.1‖ ^ 2)⁻¹ :=
      inv_pos.mpr (pow_pos (norm_pos_iff.mpr (ne_zero_of_posY hy)) 2)
    exact mul_pos hpos hy

/-- Circle inversion fixes `langmuirInit E 1 = (0, 1, √(7/2 + E), 0)`. -/
@[simp]
theorem invertPhase_langmuirInit_one (E : ℝ) :
    invertPhase (langmuirInit E 1) = langmuirInit E 1 := by
  have hnorm : ‖(langmuirInit E 1).1‖ ^ 2 = 1 := by
    rw [plane_norm_sq, ← posX_eq, ← posY_eq, posX_langmuirInit, posY_langmuirInit]
    norm_num
  have hinner : ⟪(langmuirInit E 1).1, (langmuirInit E 1).2⟫_ℝ = 0 := by
    rw [plane_inner_eq, ← posX_eq, ← posY_eq, ← momX_eq, ← momY_eq,
      posX_langmuirInit, posY_langmuirInit, momX_langmuirInit, momY_langmuirInit]
    ring
  rw [invertPhase_def, invertPos_def, invertMom_def, hnorm, inv_one, one_smul, one_smul, hinner,
    mul_zero, zero_smul, sub_zero]

/-- Circle inversion inverts Euclidean norm: `‖invertPos q‖ = ‖q‖⁻¹` for `q ≠ 0`. -/
theorem norm_invertPos {q : Plane} (hq : q ≠ 0) : ‖invertPos q‖ = ‖q‖⁻¹ := by
  have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [invertPos_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  field_simp

/-- Norm-squared scaling under the momentum inversion map:
`‖invertMom q p‖² = ‖q‖⁴ ‖p‖²`. -/
theorem norm_invertMom_sq (q p : Plane) : ‖invertMom q p‖ ^ 2 = ‖q‖ ^ 4 * ‖p‖ ^ 2 := by
  rw [invertMom_def, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm p q]
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- Circle inversion on `Plane \ {0}` is an involution. -/
theorem invertPos_invol {q : Plane} (hq : q ≠ 0) : invertPos (invertPos q) = q := by
  have hqn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [invertPos_def, norm_invertPos hq, invertPos_def, smul_smul]
  have hcoef : (‖q‖⁻¹ ^ 2)⁻¹ * (‖q‖ ^ 2)⁻¹ = 1 := by field_simp
  rw [hcoef, one_smul]

/-- Cotangent-lift circle inversion is an involution on `{z : Phase | z.1 ≠ 0}`. -/
theorem invertPhase_invol {z : Phase} (hz : z.1 ≠ 0) : invertPhase (invertPhase z) = z := by
  have hqn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine Prod.ext (invertPos_invol hz) ?_
  rw [invertPhase_snd, invertPhase_fst, invertPhase_snd, invertMom_def, invertPos_def,
    invertMom_def]
  have hnorm_sq : ‖(‖z.1‖ ^ 2)⁻¹ • z.1‖ ^ 2 = (‖z.1‖ ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), mul_pow, inv_pow]
    field_simp
  have hinner : ⟪(‖z.1‖ ^ 2)⁻¹ • z.1, ‖z.1‖ ^ 2 • z.2 - (2 * ⟪z.1, z.2⟫_ℝ) • z.1⟫_ℝ =
      -⟪z.1, z.2⟫_ℝ := by
    rw [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  rw [hnorm_sq, hinner, smul_sub, smul_smul, smul_smul, smul_smul]
  have h1 : (‖z.1‖ ^ 2)⁻¹ * ‖z.1‖ ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hqn)
  have h2 : (‖z.1‖ ^ 2)⁻¹ * (2 * ⟪z.1, z.2⟫_ℝ) = -(2 * -⟪z.1, z.2⟫_ℝ * (‖z.1‖ ^ 2)⁻¹) := by ring
  rw [h1, one_smul, h2]
  module

/-- Explicit Fréchet derivative of `invertPhase` at `z = (q, p)`. -/
noncomputable def invertPhaseFDeriv (z : Phase) : Phase →L[ℝ] Phase :=
  let dq := ContinuousLinearMap.fst ℝ Plane Plane
  let dp := ContinuousLinearMap.snd ℝ Plane Plane
  let f1 : Phase →L[ℝ] Plane :=
    ((‖z.1‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ Plane -
      ((2 / ‖z.1‖ ^ 4) • innerSL ℝ z.1).smulRight z.1).comp dq
  let f2 : Phase →L[ℝ] Plane :=
    (((2 : ℝ) • (innerSL ℝ z.1).smulRight z.2 -
        ((2 : ℝ) • innerSL ℝ z.2).smulRight z.1 -
        (2 * ⟪z.1, z.2⟫_ℝ) • ContinuousLinearMap.id ℝ Plane).comp dq) +
      ((‖z.1‖ ^ 2 • ContinuousLinearMap.id ℝ Plane -
        ((2 : ℝ) • innerSL ℝ z.1).smulRight z.1).comp dp)
  f1.prod f2

theorem invertPhaseFDeriv_def (z : Phase) :
    invertPhaseFDeriv z =
      let dq := ContinuousLinearMap.fst ℝ Plane Plane
      let dp := ContinuousLinearMap.snd ℝ Plane Plane
      let f1 : Phase →L[ℝ] Plane :=
        ((‖z.1‖ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ Plane -
          ((2 / ‖z.1‖ ^ 4) • innerSL ℝ z.1).smulRight z.1).comp dq
      let f2 : Phase →L[ℝ] Plane :=
        (((2 : ℝ) • (innerSL ℝ z.1).smulRight z.2 -
            ((2 : ℝ) • innerSL ℝ z.2).smulRight z.1 -
            (2 * ⟪z.1, z.2⟫_ℝ) • ContinuousLinearMap.id ℝ Plane).comp dq) +
          ((‖z.1‖ ^ 2 • ContinuousLinearMap.id ℝ Plane -
            ((2 : ℝ) • innerSL ℝ z.1).smulRight z.1).comp dp)
      f1.prod f2 := rfl

@[simp]
theorem invertPhaseFDeriv_fst (z u : Phase) :
    (invertPhaseFDeriv z u).1 =
      (‖z.1‖ ^ 2)⁻¹ • u.1 - (2 / ‖z.1‖ ^ 4 * ⟪z.1, u.1⟫_ℝ) • z.1 := by
  simp [invertPhaseFDeriv_def]

@[simp]
theorem invertPhaseFDeriv_snd (z u : Phase) :
    (invertPhaseFDeriv z u).2 =
      ((2 * ⟪z.1, u.1⟫_ℝ) • z.2 - (2 * ⟪z.2, u.1⟫_ℝ) • z.1 - (2 * ⟪z.1, z.2⟫_ℝ) • u.1) +
        (‖z.1‖ ^ 2 • u.2 - (2 * ⟪z.1, u.2⟫_ℝ) • z.1) := by
  simp [invertPhaseFDeriv_def, smul_smul]

/-- Fréchet differentiability of `invertPhase` on `{z : Phase | z.1 ≠ 0}`. -/
theorem hasFDerivAt_invertPhase {z : Phase} (hz : z.1 ≠ 0) :
    HasFDerivAt invertPhase (invertPhaseFDeriv z) z := by
  have hqn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hnsq : HasFDerivAt (fun w : Phase ↦ ‖w.1‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Plane Plane)) z :=
    (hasFDerivAt_norm_sq_plane z.1).comp z (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
  have hinv_nsq := (hasDerivAt_inv (pow_ne_zero 2 hqn)).comp_hasFDerivAt z hnsq
  have hfst_fd : HasFDerivAt (fun w : Phase ↦ invertPos w.1)
      ((ContinuousLinearMap.fst ℝ Plane Plane).comp (invertPhaseFDeriv z)) z := by
    have hsmul := hinv_nsq.smul (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
    refine (hsmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp [invertPos_def])).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      invertPhaseFDeriv_fst, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [sub_eq_add_neg]
    congr 1
    rw [← neg_smul]
    congr 1
    field_simp
  have hinner_fd : HasFDerivAt (fun w : Phase ↦ 2 * ⟪w.1, w.2⟫_ℝ)
      ((2 : ℝ) • ((fderivInnerCLM ℝ (z.1, z.2)).comp
        ((ContinuousLinearMap.fst ℝ Plane Plane).prod
          (ContinuousLinearMap.snd ℝ Plane Plane)))) z :=
    ((ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.inner ℝ
      (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt).const_mul 2
  have hsnd_fd : HasFDerivAt (fun w : Phase ↦ invertMom w.1 w.2)
      ((ContinuousLinearMap.snd ℝ Plane Plane).comp (invertPhaseFDeriv z)) z := by
    have hdiff :=
      (hnsq.smul (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt).sub
        (hinner_fd.smul (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt)
    refine (hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
      (invertMom_def w.1 w.2).symm)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      innerSL_apply_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      invertPhaseFDeriv_snd, smul_eq_mul]
    rw [real_inner_comm u.1 z.2]
    module
  have hprod := hfst_fd.prodMk hsnd_fd
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
    (invertPhase_def w).symm)).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  exact Prod.ext rfl rfl

/-- `invertPhase` is symplectic on `{z : Phase | z.1 ≠ 0}` for `langmuirSymplectic`. -/
theorem langmuirSymplectic_fderiv_invertPhase {z : Phase} (hz : z.1 ≠ 0) (u w : Phase) :
    langmuirSymplectic (fderiv ℝ invertPhase z u) (fderiv ℝ invertPhase z w) =
      langmuirSymplectic u w := by
  have hqn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [(hasFDerivAt_invertPhase hz).fderiv, langmuirSymplectic_apply, langmuirSymplectic_apply]
  simp only [invertPhaseFDeriv_fst, invertPhaseFDeriv_snd, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm u.1 z.1, real_inner_comm w.1 z.1,
    real_inner_comm u.2 z.1, real_inner_comm w.2 z.1, real_inner_comm z.2 z.1,
    real_inner_comm u.1 z.2, real_inner_comm w.1 z.2, real_inner_comm w.1 u.2]
  field_simp
  ring

/-- The inverted potential `\widetilde{V}(q) = -4 / ‖q‖³ + 1 / (2 ‖q‖² y)` on `Plane`. -/
noncomputable def tildePotential (q : Plane) : ℝ := -4 / ‖q‖ ^ 3 + 1 / (2 * ‖q‖ ^ 2 * q 1)

theorem tildePotential_def (q : Plane) :
    tildePotential q = -4 / ‖q‖ ^ 3 + 1 / (2 * ‖q‖ ^ 2 * q 1) := rfl

/-- The inverted Hamiltonian `\widetilde{H}(q, p) = ‖p‖² + \widetilde{V}(q)` on `Phase`. -/
noncomputable def tildeHamiltonian (z : Phase) : ℝ := ‖z.2‖ ^ 2 + tildePotential z.1

theorem tildeHamiltonian_def (z : Phase) :
    tildeHamiltonian z = ‖z.2‖ ^ 2 + tildePotential z.1 := rfl

/-- Pulling back `hamiltonian` by `invertPhase` on `domain = {y > 0}` equals
`‖z.1‖⁴ \widetilde{H}(z)`. -/
theorem hamiltonian_invertPhase {z : Phase} (hz : z ∈ domain) :
    hamiltonian (invertPhase z) = ‖z.1‖ ^ 4 * tildeHamiltonian z := by
  have hy : 0 < z.1 1 := by simpa [posY_eq] using mem_domain_iff.mp hz
  have hq : z.1 ≠ 0 := ne_zero_of_posY hy
  have hqn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  rw [hamiltonian_def, potential_def, tildeHamiltonian_def, tildePotential_def, invertPhase_fst,
    invertPhase_snd, norm_invertPos hq, norm_invertMom_sq, invertPos_def, PiLp.smul_apply,
    smul_eq_mul]
  field_simp

/-- The Hamiltonian vector field of `\widetilde{H}` with respect to `TauCeti.stdSymplecticForm`. -/
noncomputable def tildeVectorField (z : Phase) : Phase :=
  (TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField tildeHamiltonian z

theorem tildeVectorField_def (z : Phase) :
    tildeVectorField z =
      (TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField tildeHamiltonian z := rfl

/-- Fréchet derivative of `tildePotential` on `{q : Plane | 0 < q 1}`. -/
theorem hasFDerivAt_tildePotential {q : Plane} (hy : 0 < q 1) :
    HasFDerivAt tildePotential
      (innerSL ℝ ((12 / ‖q‖ ^ 5 - 1 / (‖q‖ ^ 4 * q 1)) • q -
        (1 / (2 * ‖q‖ ^ 2 * q 1 ^ 2)) • mkPlane 0 1)) q := by
  have hq : q ≠ 0 := ne_zero_of_posY hy
  have hqn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hn := hasFDerivAt_norm_plane hq
  have h1 := ((hasDerivAt_inv (pow_ne_zero 3 hqn)).comp_hasFDerivAt q (hn.pow 3)).const_mul (-4)
  have hnsq := hasFDerivAt_norm_sq_plane q
  have hp1 : HasFDerivAt (fun x : Plane ↦ x 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) q :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hden := hnsq.mul hp1
  have h2 := ((hasDerivAt_inv (mul_ne_zero (pow_ne_zero 2 hqn) hy.ne')).comp_hasFDerivAt q
    hden).const_mul (2 : ℝ)⁻¹
  have htp : tildePotential =
      fun x : Plane ↦ -4 * (‖x‖ ^ 3)⁻¹ + (2 : ℝ)⁻¹ * (‖x‖ ^ 2 * x 1)⁻¹ := by
    ext x
    rw [tildePotential_def]
    ring
  rw [htp]
  refine (h1.add h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, smul_apply, innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, inner_sub_left, real_inner_smul_left, plane_inner_eq,
    mkPlane_apply_zero, mkPlane_apply_one, zero_mul, zero_add, one_mul]
  have hy0 : q 1 ≠ 0 := hy.ne'
  field_simp
  ring

/-- Fréchet derivative of `tildeHamiltonian` on `domain = {y > 0}`. -/
theorem hasFDerivAt_tildeHamiltonian {z : Phase} (hz : z ∈ domain) :
    HasFDerivAt tildeHamiltonian
      ((innerSL ℝ ((12 / ‖z.1‖ ^ 5 - 1 / (‖z.1‖ ^ 4 * z.1 1)) • z.1 -
          (1 / (2 * ‖z.1‖ ^ 2 * z.1 1 ^ 2)) • mkPlane 0 1)).coprod
        (innerSL ℝ ((2 : ℝ) • z.2))) z := by
  have hy : 0 < z.1 1 := by simpa [posY_eq] using mem_domain_iff.mp hz
  have hq :=
    (hasFDerivAt_tildePotential hy).comp z (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
  have hp : HasFDerivAt (fun w : Phase ↦ ‖w.2‖ ^ 2)
      ((innerSL ℝ ((2 : ℝ) • z.2)).comp (ContinuousLinearMap.snd ℝ Plane Plane)) z := by
    have hns :=
      (hasFDerivAt_norm_sq_plane z.2).comp z (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt
    refine hns.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left]
  refine (hp.add hq).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ring

/-- Explicit formula for `tildeVectorField` on `domain = {y > 0}`. -/
theorem tildeVectorField_eq {z : Phase} (hz : z ∈ domain) :
    tildeVectorField z =
      ((2 : ℝ) • z.2,
        -((12 / ‖z.1‖ ^ 5 - 1 / (‖z.1‖ ^ 4 * z.1 1)) • z.1 -
          (1 / (2 * ‖z.1‖ ^ 2 * z.1 1 ^ 2)) • mkPlane 0 1)) := by
  rw [tildeVectorField_def, TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_tildeHamiltonian hz)]

/-- Euler-homogeneity inner-product identity for `tildeVectorField`: since `\widetilde{V}` is
homogeneous of degree `-3`, `⟪q, -∇\widetilde{V}(q)⟫ = 3 \widetilde{V}(q)` on `domain`. -/
theorem inner_pos_mom_tildeVectorField {z : Phase} (hz : z ∈ domain) :
    ⟪z.1, (tildeVectorField z).2⟫_ℝ = 3 * tildePotential z.1 := by
  have hy : 0 < z.1 1 := by simpa [posY_eq] using mem_domain_iff.mp hz
  have hqn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_of_posY hy)
  have hy0 : z.1 1 ≠ 0 := hy.ne'
  rw [tildeVectorField_eq hz, tildePotential_def]
  simp only [inner_neg_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hmk : ⟪z.1, mkPlane 0 1⟫_ℝ = z.1 1 := by
    rw [plane_inner_eq, mkPlane_apply_zero, mkPlane_apply_one]
    ring
  rw [hmk]
  field_simp
  ring

/-- The derivative of `invertPhase` relates `tildeVectorField` to `vectorField` along the
zero-energy level `tildeHamiltonian z = 0` inside `domain`:
`‖z.1‖⁴ D(invertPhase)(z)(tildeVectorField z) = vectorField (invertPhase z)`. -/
theorem fderiv_invertPhase_tildeVectorField {z : Phase} (hz : z ∈ domain)
    (hH : tildeHamiltonian z = 0) :
    ‖z.1‖ ^ 4 • fderiv ℝ invertPhase z (tildeVectorField z) = vectorField (invertPhase z) := by
  have hq : z.1 ≠ 0 := ne_zero_of_posY (by simpa [posY_eq] using mem_domain_iff.mp hz)
  have hinv_dom : invertPhase z ∈ domain := invertPhase_mem_domain_iff.mpr hz
  have hinv_y : (invertPhase z).1 ≠ 0 :=
    ne_zero_of_posY (by
      simpa [posY_eq] using (mem_domain_iff.mp hinv_dom : 0 < posY (invertPhase z)))
  have hcomp_eq : (fun w : Phase ↦ hamiltonian (invertPhase w)) =ᶠ[nhds z]
      (fun w : Phase ↦ ‖w.1‖ ^ 4 * tildeHamiltonian w) := by
    filter_upwards [isOpen_domain.mem_nhds hz] with w hw
    exact hamiltonian_invertPhase hw
  have hfd_comp : HasFDerivAt (fun w : Phase ↦ hamiltonian (invertPhase w))
      (‖z.1‖ ^ 4 • fderiv ℝ tildeHamiltonian z) z := by
    have hnsq :=
      (hasFDerivAt_norm_sq_plane z.1).comp z (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
    have hpow4 : HasFDerivAt (fun w : Phase ↦ ‖w.1‖ ^ 4)
        ((2 * ‖z.1‖ ^ 2) • (((2 : ℝ) • innerSL ℝ z.1).comp
          (ContinuousLinearMap.fst ℝ Plane Plane))) z := by
      refine ((hnsq.pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
        dsimp only [Function.comp_def]; ring)).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp [two_smul, smul_add]
      ring
    have hmul := hpow4.fun_mul (hasFDerivAt_tildeHamiltonian hz)
    refine (hmul.congr_of_eventuallyEq hcomp_eq).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, smul_apply, smul_eq_mul, hH, zero_mul,
      (hasFDerivAt_tildeHamiltonian hz).fderiv]
    ring
  have hchain := (hasFDerivAt_hamiltonian hinv_dom).comp z (hasFDerivAt_invertPhase hq)
  have hdf : ∀ v, fderiv ℝ hamiltonian (invertPhase z) (fderiv ℝ invertPhase z v) =
      ‖z.1‖ ^ 4 * fderiv ℝ tildeHamiltonian z v := fun v ↦ by
    have heq := hchain.unique hfd_comp
    rw [← (hasFDerivAt_hamiltonian hinv_dom).fderiv, ← (hasFDerivAt_invertPhase hq).fderiv] at heq
    exact DFunLike.congr_fun heq v
  have hsurj : Function.Surjective (fderiv ℝ invertPhase z) := by
    have hy_fd :
        HasFDerivAt invertPhase (fderiv ℝ invertPhase (invertPhase z)) (invertPhase z) := by
      rw [(hasFDerivAt_invertPhase hinv_y).fderiv]
      exact hasFDerivAt_invertPhase hinv_y
    have hz_fd :
        HasFDerivAt invertPhase (fderiv ℝ invertPhase z) (invertPhase (invertPhase z)) := by
      rw [invertPhase_invol hq, (hasFDerivAt_invertPhase hq).fderiv]
      exact hasFDerivAt_invertPhase hq
    have hloc : id =ᶠ[nhds (invertPhase z)] invertPhase ∘ invertPhase := by
      filter_upwards [isOpen_domain.mem_nhds hinv_dom] with w hw
      have hwq : w.1 ≠ 0 := ne_zero_of_posY (by simpa [posY_eq] using mem_domain_iff.mp hw)
      exact (invertPhase_invol hwq).symm
    have hid := (hasFDerivAt_id (invertPhase z)).unique
      ((hz_fd.comp (invertPhase z) hy_fd).congr_of_eventuallyEq hloc)
    intro v
    exact ⟨fderiv ℝ invertPhase (invertPhase z) v, (DFunLike.congr_fun hid v).symm⟩
  rw [← hamiltonianVectorField_eq_vectorField hinv_dom,
    TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  obtain ⟨u, rfl⟩ := hsurj v
  have hsym_std :
      (TauCeti.stdSymplecticForm (V := Plane))
        (‖z.1‖ ^ 4 • fderiv ℝ invertPhase z (tildeVectorField z))
        (fderiv ℝ invertPhase z u) =
      ‖z.1‖ ^ 4 * (TauCeti.stdSymplecticForm (V := Plane)) (tildeVectorField z) u := by
    have hls := langmuirSymplectic_fderiv_invertPhase hq (tildeVectorField z) u
    simp only [langmuirSymplectic_apply] at hls
    simp only [TauCeti.stdSymplecticForm_apply, Prod.smul_fst, Prod.smul_snd,
      real_inner_smul_left]
    linear_combination -(‖z.1‖ ^ 4) * hls
  rw [hsym_std, hdf u, tildeVectorField_def, TauCeti.SymplecticForm.apply_hamiltonianVectorField]

/-- No forward solution `γ : ℝ → Phase` of `tildeVectorField` starting at `langmuirInit 0 1`
exists in `domain` for all `t ≥ 0`: along any such curve, `f(s) = ‖(γ s).1‖²` satisfies
`f'(s) = 4⟪q(s), p(s)⟫` and `f''(s) = -4‖p(s)‖² ≤ 0` with `f''(0) = -14 < 0`, forcing
`f(s) < 0` in finite time. -/
theorem not_exists_globalForward_tildeSol :
    ¬ ∃ γ : ℝ → Phase, γ 0 = langmuirInit 0 1 ∧
      ∀ t ∈ Ici 0, γ t ∈ domain ∧ HasDerivWithinAt γ (tildeVectorField (γ t)) (Ici 0) t := by
  rintro ⟨γ, h0, hsol⟩
  have hE : ∀ t ∈ Ici 0, tildeHamiltonian (γ t) = 0 := fun t ht ↦ by
    have hcon := TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
      (TauCeti.stdSymplecticForm (V := Plane)) (H := tildeHamiltonian) isPreconnected_Ici
      (fun r hr ↦ (hsol r hr).2)
      (fun r hr ↦ (hasFDerivAt_tildeHamiltonian (hsol r hr).1).differentiableAt)
      (mem_Ici.mpr le_rfl) ht
    rw [hcon, h0, tildeHamiltonian_def, tildePotential_def, plane_norm_sq, plane_norm_eq]
    have hq1 : (langmuirInit 0 1).1 0 = 0 := by rw [← posX_eq, posX_langmuirInit]
    have hq2 : (langmuirInit 0 1).1 1 = 1 := by rw [← posY_eq, posY_langmuirInit]
    have hp1 : (langmuirInit 0 1).2 0 = √(7 / (2 * 1) + 0) := by rw [← momX_eq, momX_langmuirInit]
    have hp2 : (langmuirInit 0 1).2 1 = 0 := by rw [← momY_eq, momY_langmuirInit]
    rw [hq1, hq2, hp1, hp2, Real.sq_sqrt (by norm_num)]
    norm_num
  let g : ℝ → ℝ := fun s ↦ 4 * ⟪(γ s).1, (γ s).2⟫_ℝ
  have hg0 : g 0 = 0 := by
    simp only [g, h0, plane_inner_eq, ← posX_eq, ← posY_eq, ← momX_eq, ← momY_eq,
      posX_langmuirInit, posY_langmuirInit, momX_langmuirInit, momY_langmuirInit]
    ring
  have hg_deriv : ∀ s ∈ Ici 0, HasDerivWithinAt g (-4 * ‖(γ s).2‖ ^ 2) (Ici 0) s := fun s hs ↦ by
    have hγs := (hsol s hs).2
    rw [tildeVectorField_eq (hsol s hs).1] at hγs
    have hinner := hasDerivWithinAt_inner_of_eq hγs
    have h2 : (tildeVectorField (γ s)).2 =
        -((12 / ‖(γ s).1‖ ^ 5 - 1 / (‖(γ s).1‖ ^ 4 * (γ s).1 1)) • (γ s).1 -
          (1 / (2 * ‖(γ s).1‖ ^ 2 * (γ s).1 1 ^ 2)) • mkPlane 0 1) := by
      rw [tildeVectorField_eq (hsol s hs).1]
    have hpot : tildePotential (γ s).1 = -(‖(γ s).2‖ ^ 2) := by
      have hh := hE s hs
      rw [tildeHamiltonian_def] at hh
      linarith
    rw [← h2, inner_pos_mom_tildeVectorField (hsol s hs).1, hpot] at hinner
    convert hinner.const_mul 4 using 1
    ring
  have hg0_deriv : HasDerivWithinAt g (-14) (Ici 0) 0 := by
    have hnorm0 : ‖(γ 0).2‖ ^ 2 = 7 / 2 := by
      rw [h0, plane_norm_sq, ← momX_eq, ← momY_eq, momX_langmuirInit, momY_langmuirInit,
        Real.sq_sqrt (by norm_num)]
      norm_num
    have h0' := hg_deriv 0 (mem_Ici.mpr le_rfl)
    rw [hnorm0] at h0'
    convert h0' using 1
    norm_num
  have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hg0_deriv).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from fun _ hr ↦ ⟨hr.le, hr.ne'⟩))
  have hev : ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, slope g 0 s < 0 := htend (Iio_mem_nhds (by norm_num))
  obtain ⟨s₁, hs₁_lt, hs₁_mem⟩ := (hev.and self_mem_nhdsWithin).exists
  have hs₁_pos : 0 < s₁ := hs₁_mem
  have hg_s₁ : g s₁ < 0 := by
    rw [slope_def_field, hg0, sub_zero, sub_zero] at hs₁_lt
    exact (div_neg_iff.mp hs₁_lt).elim (fun h ↦ False.elim (hs₁_pos.not_ge h.2.le)) (fun h ↦ h.1)
  have hg_anti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
      (fun s _ ↦ mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
  let f : ℝ → ℝ := fun s ↦ ‖(γ s).1‖ ^ 2
  have hf_deriv : ∀ s ∈ Ici 0, HasDerivWithinAt f (g s) (Ici 0) s := fun s hs ↦ by
    have hγs := (hsol s hs).2
    rw [tildeVectorField_eq (hsol s hs).1] at hγs
    have hq := (hasDerivWithinAt_fst hγs).norm_sq
    convert hq using 1
    rw [real_inner_smul_right]
    dsimp only [g]
    ring
  have hlin_anti : AntitoneOn (fun s ↦ f s - g s₁ * s) (Ici s₁) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici s₁)
      (fun s hs ↦ (((hf_deriv s (hs₁_pos.le.trans hs)).fun_sub
        ((hasDerivAt_id' s).const_mul (g s₁)).hasDerivWithinAt).mono
        (Ici_subset_Ici.mpr hs₁_pos.le)).continuousWithinAt)
      (fun s hs ↦ ((hf_deriv s (hs₁_pos.le.trans (interior_subset hs))).mono
        (interior_subset.trans (Ici_subset_Ici.mpr hs₁_pos.le))).fun_sub
        ((hasDerivAt_id' s).const_mul (g s₁)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hg_le :=
          hg_anti hs₁_pos.le (hs₁_pos.le.trans (interior_subset hs)) (interior_subset hs)
        linarith)
  let s₂ : ℝ := s₁ + (f s₁ + 1) / (-g s₁)
  have hs₂_ge : s₁ ≤ s₂ := by
    dsimp only [s₂]
    have hf1 : 0 ≤ f s₁ := sq_nonneg _
    have hneg : 0 < -g s₁ := neg_pos.mpr hg_s₁
    linarith [div_nonneg (by linarith : 0 ≤ f s₁ + 1) hneg.le]
  have hle := hlin_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs₂_ge) hs₂_ge
  dsimp only at hle
  have hf_s₂ : f s₂ ≤ -1 := by
    have hne : g s₁ ≠ 0 := hg_s₁.ne
    have hcalc : g s₁ * s₂ - g s₁ * s₁ = -(f s₁ + 1) := by
      dsimp only [s₂]
      field_simp
      ring
    linarith
  have hf_nn : 0 ≤ f s₂ := sq_nonneg _
  linarith

/-! ### 2. Direct Radial Monotonicity and Global Existence at `E = 0, h = 1` -/

/-- Euler-homogeneity identity for `V` (homogeneous of degree `-1`):
`⟪z.1, (vectorField z).2⟫ = potential z.1` for every `z ∈ domain`. -/
theorem inner_pos_mom_vectorField {z : Phase} (hz : z ∈ domain) :
    ⟪z.1, (vectorField z).2⟫_ℝ = potential z.1 := by
  have hy : 0 < z.1 1 := by simpa [posY_eq] using mem_domain_iff.mp hz
  have hqn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr (ne_zero_of_posY hy)
  have hy0 : z.1 1 ≠ 0 := hy.ne'
  rw [vectorField_def, potential_def, plane_inner_eq, mkPlane_apply_zero, mkPlane_apply_one,
    ← posX_eq, ← posY_eq, posX_eq, posY_eq]
  have hsq : z.1 0 ^ 2 + z.1 1 ^ 2 = ‖z.1‖ ^ 2 := (plane_norm_sq z.1).symm
  field_simp
  rw [show ‖z.1‖ ^ 3 = ‖z.1‖ ^ 2 * ‖z.1‖ by ring, ← hsq]
  ring

/-- Along any Langmuir solution starting at `langmuirInit 0 1` on a convex time set containing
`0`, the Hamiltonian vanishes identically. -/
theorem hamiltonian_eq_zero_of_isLangmuirSolOn {s : Set ℝ} {γ : ℝ → Phase}
    (hγ : IsLangmuirSolOn s γ) (hs : Convex ℝ s) (h0 : 0 ∈ s) (hinit : γ 0 = langmuirInit 0 1)
    {t : ℝ} (ht : t ∈ s) : hamiltonian (γ t) = 0 := by
  rw [hamiltonian_const_of_isLangmuirSolOn hγ hs h0 ht, hinit]
  exact hamiltonian_langmuirInit one_pos (by norm_num)

/-- Along any zero-energy Langmuir solution starting at `langmuirInit 0 1` on a convex time set
containing `0`, `d/dt ⟪q(t), p(t)⟫ = ‖p(t)‖²`. -/
theorem hasDerivWithinAt_inner_pos_mom {s : Set ℝ} {γ : ℝ → Phase} (hγ : IsLangmuirSolOn s γ)
    (hs : Convex ℝ s) (h0 : 0 ∈ s) (hinit : γ 0 = langmuirInit 0 1) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun r ↦ ⟪(γ r).1, (γ r).2⟫_ℝ) (‖(γ t).2‖ ^ 2) s t := by
  have hγt := hγ.hasDerivWithinAt ht
  have hvec : vectorField (γ t) = ((2 : ℝ) • (γ t).2, (vectorField (γ t)).2) := by
    rw [vectorField_def]
  rw [hvec] at hγt
  have hinner := hasDerivWithinAt_inner_of_eq hγt
  have hpot : potential (γ t).1 = -(‖(γ t).2‖ ^ 2) := by
    have hH := hamiltonian_eq_zero_of_isLangmuirSolOn hγ hs h0 hinit ht
    rw [hamiltonian_def] at hH
    linarith
  rw [inner_pos_mom_vectorField (hγ.mem_domain ht), hpot] at hinner
  convert hinner using 1
  ring

/-- Along any Langmuir solution starting at `langmuirInit 0 1` on a convex time set containing
`0`, `⟪q(t), p(t)⟫ > 0` for all `t ∈ s` with `t > 0`. -/
theorem inner_pos_mom_pos_of_isLangmuirSolOn {s : Set ℝ} {γ : ℝ → Phase}
    (hγ : IsLangmuirSolOn s γ) (hs : Convex ℝ s) (h0 : 0 ∈ s) (hinit : γ 0 = langmuirInit 0 1)
    {t : ℝ} (ht : t ∈ s) (ht0 : 0 < t) : 0 < ⟪(γ t).1, (γ t).2⟫_ℝ := by
  let g : ℝ → ℝ := fun r ↦ ⟪(γ r).1, (γ r).2⟫_ℝ
  have hIcc : Icc 0 t ⊆ s := hs.ordConnected.out h0 ht
  have hg0 : g 0 = 0 := by
    simp only [g, hinit, plane_inner_eq, ← posX_eq, ← posY_eq, ← momX_eq, ← momY_eq,
      posX_langmuirInit, posY_langmuirInit, momX_langmuirInit, momY_langmuirInit]
    ring
  have hg0_deriv : HasDerivWithinAt g (7 / 2) (Icc 0 t) 0 := by
    have hnorm0 : ‖(γ 0).2‖ ^ 2 = 7 / 2 := by
      rw [hinit, plane_norm_sq, ← momX_eq, ← momY_eq, momX_langmuirInit, momY_langmuirInit,
        Real.sq_sqrt (by norm_num)]
      norm_num
    simpa only [hnorm0] using
      (hasDerivWithinAt_inner_pos_mom hγ hs h0 hinit h0).mono hIcc
  have htend := (hasDerivWithinAt_iff_tendsto_slope.mp hg0_deriv).mono_left
    (nhdsWithin_mono 0 (show Ioo 0 t ⊆ Icc 0 t \ {0} from
      fun _ hr ↦ ⟨⟨hr.1.le, hr.2.le⟩, hr.1.ne'⟩))
  have hev : ∀ᶠ u in 𝓝[Ioo (0 : ℝ) t] 0, 0 < slope g 0 u := htend (Ioi_mem_nhds (by norm_num))
  obtain ⟨u, hu_pos, hu_mem⟩ :=
    (@Filter.Eventually.exists _ _ _ (left_nhdsWithin_Ioo_neBot ht0)
      (hev.and self_mem_nhdsWithin))
  have hgu_pos : 0 < g u := by
    rw [slope_def_field, hg0, sub_zero, sub_zero] at hu_pos
    exact (div_pos_iff.mp hu_pos).elim (fun h ↦ h.1)
      (fun h ↦ False.elim (hu_mem.1.not_ge h.2.le))
  have hg_mono : MonotoneOn g (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun r hr ↦ ((hasDerivWithinAt_inner_pos_mom hγ hs h0 hinit (hIcc hr)).mono
        hIcc).continuousWithinAt)
      (fun r hr ↦ ((hasDerivWithinAt_inner_pos_mom hγ hs h0 hinit
        (hIcc (interior_subset hr))).mono (interior_subset.trans hIcc)))
      (fun _ _ ↦ sq_nonneg _)
  exact lt_of_lt_of_le hgu_pos
    (hg_mono ⟨hu_mem.1.le, hu_mem.2.le⟩ (right_mem_Icc.mpr ht0.le) hu_mem.2.le)

/-- Along the `E = 0, h = 1` limit orbit, `[0, ∞)` is contained in `flowInterval`. -/
theorem limitOrbit_Ici_subset_flowInterval : Ici 0 ⊆ flowInterval (langmuirInit 0 1) := by
  let z₀ := langmuirInit 0 1
  have hz₀ : z₀ ∈ domain := langmuirInit_mem_domain one_pos
  have hIci : ¬ BddAbove (flowInterval z₀) := by
    intro hb
    have hlub := isLUB_csSup ⟨0, zero_mem_flowInterval hz₀⟩ hb
    set b := sSup (flowInterval z₀)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (flowInterval_isOpen z₀) 0
      (zero_mem_flowInterval hz₀)
    have hbpos : 0 < b := lt_of_lt_of_le (half_pos hε) (hlub.1 (hball (Metric.mem_ball.mpr
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε))))
    have hIco : Ico 0 b ⊆ flowInterval z₀ := fun _ hr ↦ by
      obtain ⟨s, hs, hrs, -⟩ := hlub.exists_between hr.2
      exact (flowInterval_ordConnected z₀).out (zero_mem_flowInterval hz₀) hs ⟨hr.1, hrs.le⟩
    let γ : ℝ → Phase := fun t ↦ langmuirFlow t z₀
    have hsol : IsLangmuirSolOn (Ico 0 b) γ := (isLangmuirSolOn_langmuirFlow z₀ hz₀).mono hIco
    have h0 : γ 0 = langmuirInit 0 1 := langmuirFlow_zero z₀
    have hnorm_ge : ∀ t ∈ Ico 0 b, 1 ≤ ‖(γ t).1‖ := fun t ht ↦ by
      have hsq_mono : MonotoneOn (fun r ↦ ‖(γ r).1‖ ^ 2) (Ico 0 b) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 b)
          (fun r hr ↦ (hasDerivWithinAt_fst (hsol.hasDerivWithinAt hr)).norm_sq.continuousWithinAt)
          (fun r hr ↦ ((hasDerivWithinAt_fst
            (hsol.hasDerivWithinAt (interior_subset hr))).norm_sq).mono interior_subset)
          fun r hr ↦ by
            have hr' : r ∈ Ico 0 b := interior_subset hr
            have h2p : (vectorField (γ r)).1 = (2 : ℝ) • (γ r).2 := by rw [vectorField_def]
            rw [h2p, real_inner_smul_right]
            rcases eq_or_lt_of_le hr'.1 with rfl | hrpos
            · simp only [γ, h0, plane_inner_eq, ← posX_eq, ← posY_eq, ← momX_eq, ← momY_eq,
                posX_langmuirInit, posY_langmuirInit, momX_langmuirInit, momY_langmuirInit]
              norm_num
            · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
                  (inner_pos_mom_pos_of_isLangmuirSolOn hsol (convex_Ico 0 b)
                    ⟨le_rfl, hbpos⟩ h0 hr' hrpos).le)
      have h1 : ‖(γ 0).1‖ ^ 2 = 1 := by
        rw [h0, plane_norm_sq, ← posX_eq, ← posY_eq, posX_langmuirInit, posY_langmuirInit]
        norm_num
      have hsq_le := hsq_mono ⟨le_rfl, hbpos⟩ ht ht.1
      dsimp only at hsq_le
      rw [h1] at hsq_le
      nlinarith [norm_nonneg (γ t).1]
    have hp_sq_le : ∀ t ∈ Ico 0 b, ‖(γ t).2‖ ^ 2 ≤ 4 := fun t ht ↦ by
      have hH := hamiltonian_eq_zero_of_isLangmuirSolOn hsol (convex_Ico 0 b)
        ⟨le_rfl, hbpos⟩ h0 ht
      rw [hamiltonian_def, potential_def, neg_div] at hH
      have hy_pos : 0 < (γ t).1 1 := by simpa [posY_eq] using hsol.posY_pos ht
      have h4 : 4 / ‖(γ t).1‖ ≤ 4 := by
        rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hnorm_ge t ht))]
        linarith [hnorm_ge t ht]
      linarith [show 0 < 1 / (2 * (γ t).1 1) by positivity]
    have hy_ge : ∀ t ∈ Ico 0 b, 1 / 8 ≤ posY (γ t) := fun t ht ↦ by
      have hH := hamiltonian_eq_zero_of_isLangmuirSolOn hsol (convex_Ico 0 b)
        ⟨le_rfl, hbpos⟩ h0 ht
      rw [hamiltonian_def, potential_def, ← posY_eq, neg_div] at hH
      have hy_pos : 0 < posY (γ t) := hsol.posY_pos ht
      have h4 : 4 / ‖(γ t).1‖ ≤ 4 := by
        rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hnorm_ge t ht))]
        linarith [hnorm_ge t ht]
      have hinv : 1 / (2 * posY (γ t)) ≤ 4 := by linarith [sq_nonneg ‖(γ t).2‖]
      rw [div_le_iff₀ (by positivity)] at hinv
      linarith
    have hnorm_le : ∀ t ∈ Ico 0 b, ‖(γ t).1‖ ≤ 1 + 4 * b := fun t ht ↦ by
      have hbd : ∀ r ∈ Ico 0 b, ‖(vectorField (γ r)).1‖ ≤ 4 := fun r hr ↦ by
        have h2p : (vectorField (γ r)).1 = (2 : ℝ) • (γ r).2 := by rw [vectorField_def]
        rw [h2p, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have hp2 : ‖(γ r).2‖ ≤ 2 := by nlinarith [hp_sq_le r hr, norm_nonneg (γ r).2]
        linarith
      have hmv := (convex_Ico 0 b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ hasDerivWithinAt_fst (hsol.hasDerivWithinAt hr))
        hbd ⟨le_rfl, hbpos⟩ ht
      have h0_norm : ‖(γ 0).1‖ = 1 := by
        rw [h0, plane_norm_eq, ← posX_eq, ← posY_eq, posX_langmuirInit, posY_langmuirInit]
        norm_num
      have hle : ‖(γ t).1‖ - ‖(γ 0).1‖ ≤ ‖(γ t).1 - (γ 0).1‖ := norm_sub_norm_le _ _
      rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1), sub_zero] at hmv
      linarith [hmv, ht.2]
    let K : Set Phase := { w | 1 / 8 ≤ posY w ∧ ‖w.1‖ ≤ 1 + 4 * b ∧ ‖w.2‖ ≤ 2 }
    have hK_closed : IsClosed K := (isClosed_Ici.preimage posYCLM.continuous).inter
      ((isClosed_Iic.preimage (continuous_norm.comp continuous_fst)).inter
        (isClosed_Iic.preimage (continuous_norm.comp continuous_snd)))
    have hK_bdd : Bornology.IsBounded K := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Phase)]
      refine ⟨max (1 + 4 * b) 2, fun w hw ↦ ?_⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (hw.2.1.trans (le_max_left _ _)) (hw.2.2.trans (le_max_right _ _))
    have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
    have hK_dom : K ⊆ domain := fun _ hw ↦ mem_domain_iff.mpr (by linarith [hw.1])
    obtain ⟨t, ht_notK, ht_nhds⟩ :=
      ((eventually_langmuirFlow_notMem_nhdsLT hz₀ hb hK_comp hK_dom).and
        (Ioo_mem_nhdsLT hbpos)).exists
    have ht_Ico : t ∈ Ico 0 b := ⟨ht_nhds.1.le, ht_nhds.2⟩
    exact ht_notK ⟨hy_ge t ht_Ico, hnorm_le t ht_Ico,
      by nlinarith [hp_sq_le t ht_Ico, norm_nonneg (γ t).2]⟩
  intro t ht
  obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hIci t
  exact (flowInterval_ordConnected z₀).out (zero_mem_flowInterval hz₀) hs ⟨ht, hts.le⟩

/-- The `E = 0, h = 1` limit orbit exists for all time `t ∈ ℝ`. -/
theorem flowInterval_limitOrbit_eq_univ : flowInterval (langmuirInit 0 1) = univ := by
  refine eq_univ_iff_forall.mpr fun t ↦ ?_
  rcases le_or_gt 0 t with ht | ht
  · exact limitOrbit_Ici_subset_flowInterval ht
  · rw [← neg_mem_flowInterval_langmuirInit_iff 0 1 t]
    exact limitOrbit_Ici_subset_flowInterval (neg_nonneg.mpr ht.le)

/-- The `E = 0, h = 1` limit orbit is a global Langmuir solution on `ℝ`. -/
theorem isLangmuirSolOn_limitOrbit :
    IsLangmuirSolOn univ (fun t ↦ langmuirFlow t (langmuirInit 0 1)) := by
  rw [← flowInterval_limitOrbit_eq_univ]
  exact isLangmuirSolOn_langmuirFlow (langmuirInit 0 1) (langmuirInit_mem_domain one_pos)

/-- Radial derivative along the `E = 0, h = 1` limit orbit:
`d/ds ‖q(s)‖ = 2⟪q(t), p(t)⟫ / ‖q(t)‖`. -/
theorem hasDerivAt_norm_limitOrbit (t : ℝ) :
    HasDerivAt (fun s ↦ ‖(langmuirFlow s (langmuirInit 0 1)).1‖)
      (2 * ⟪(langmuirFlow t (langmuirInit 0 1)).1, (langmuirFlow t (langmuirInit 0 1)).2⟫_ℝ /
        ‖(langmuirFlow t (langmuirInit 0 1)).1‖) t := by
  have hz₀ : langmuirInit 0 1 ∈ domain := langmuirInit_mem_domain one_pos
  have hγt := isLangmuirSolOn_limitOrbit.hasDerivAt_of_isOpen isOpen_univ (mem_univ t)
  have h2p : (vectorField (langmuirFlow t (langmuirInit 0 1))).1 =
      (2 : ℝ) • (langmuirFlow t (langmuirInit 0 1)).2 := by
    rw [vectorField_def]
  have hq : HasDerivAt (fun s ↦ (langmuirFlow s (langmuirInit 0 1)).1)
      ((2 : ℝ) • (langmuirFlow t (langmuirInit 0 1)).2) t := by
    have hfst := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt t hγt
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', h2p] using hfst
  have hqn : ‖(langmuirFlow t (langmuirInit 0 1)).1‖ ≠ 0 :=
    (norm_pos_of_posY (posY_langmuirFlow_pos hz₀ (t := t))).ne'
  have hsqrt := hq.norm_sq.sqrt (pow_ne_zero 2 hqn)
  have heq : (fun s ↦ √(‖(langmuirFlow s (langmuirInit 0 1)).1‖ ^ 2)) =
      fun s ↦ ‖(langmuirFlow s (langmuirInit 0 1)).1‖ :=
    funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq] at hsqrt
  refine hsqrt.congr_deriv ?_
  rw [Real.sqrt_sq (norm_nonneg _), real_inner_smul_right]
  ring

/-- Along the `E = 0, h = 1` limit orbit, the radial coordinate has strictly positive derivative
`r'(t) > 0` for every `t > 0`. -/
theorem propLimitOrbit {t : ℝ} (ht : 0 < t) :
    0 < deriv (fun s ↦ ‖(langmuirFlow s (langmuirInit 0 1)).1‖) t := by
  have hz₀ : langmuirInit 0 1 ∈ domain := langmuirInit_mem_domain one_pos
  rw [(hasDerivAt_norm_limitOrbit t).deriv]
  have hinner : 0 <
      ⟪(langmuirFlow t (langmuirInit 0 1)).1, (langmuirFlow t (langmuirInit 0 1)).2⟫_ℝ :=
    inner_pos_mom_pos_of_isLangmuirSolOn isLangmuirSolOn_limitOrbit convex_univ (mem_univ 0)
      (langmuirFlow_zero _) (mem_univ t) ht
  have hnorm : 0 < ‖(langmuirFlow t (langmuirInit 0 1)).1‖ :=
    norm_pos_of_posY (posY_langmuirFlow_pos hz₀ (t := t))
  positivity

/-- The radial coordinate `t ↦ ‖(langmuirFlow t (langmuirInit 0 1)).1‖` is strictly increasing
on `[0, ∞)`. -/
theorem strictMonoOn_norm_limitOrbit :
    StrictMonoOn (fun t ↦ ‖(langmuirFlow t (langmuirInit 0 1)).1‖) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun t _ ↦ (hasDerivAt_norm_limitOrbit t).continuousAt.continuousWithinAt)
    fun t ht ↦ propLimitOrbit (mem_Ioi.mp (by simpa only [interior_Ici] using ht))

/-- Along any forward Langmuir solution `γ` on `[0, ∞)` starting at `langmuirInit 0 1`, the radial
coordinate satisfies `r'(t) > 0` for every `t > 0`. -/
theorem propLimitOrbit_of_isLangmuirSolOn {γ : ℝ → Phase} (hγ : IsLangmuirSolOn (Ici 0) γ)
    (h0 : γ 0 = langmuirInit 0 1) {t : ℝ} (ht : 0 < t) :
    0 < deriv (fun s ↦ ‖(γ s).1‖) t := by
  have heq := (eqOn_langmuirFlow_Ici hγ).2
  rw [h0] at heq
  have hloc : (fun s ↦ ‖(γ s).1‖) =ᶠ[𝓝 t]
      (fun s ↦ ‖(langmuirFlow s (langmuirInit 0 1)).1‖) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact congrArg (fun z : Phase ↦ ‖z.1‖) (heq hs.le)
  rw [hloc.deriv_eq]
  exact propLimitOrbit ht

end Langmuir

end Papers.arxiv_2108_13762
