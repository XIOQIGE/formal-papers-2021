module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Batygin, Yuri Batygin, "Chaotic
   dynamics driven by particle-core interactions", arXiv:2111.09843 (v1),
   https://arxiv.org/abs/2111.09843, DOI: https://doi.org/10.1063/5.0056306. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09843.CorePulsation
public import Papers.arxiv_2111_09843.GaussianChaos
public import Papers.arxiv_2111_09843.GaussianModel
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Analysis.Calculus.Morse.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pitchfork Bifurcation and Separatrix Structure of the Gaussian Particle Model

Formalizes the autonomous equilibrium, stability, pitchfork bifurcation, and figure-eight
separatrix analysis for the Gaussian-beam particle Hamiltonian at equilibrium core radius `r = 1`
under standard Lean axioms, together with the sub-unity Chirikov artifact remark.

## Main Definitions

- `Papers.arxiv_2111_09843.gaussianHessianMatrixZero`: diagonal Hessian matrix at `(0, 0)`.
- `Papers.arxiv_2111_09843.gaussianIntrinsicEq`: positive bifurcated equilibrium position for
  `1 < b`.
- `Papers.arxiv_2111_09843.gaussianSeparatrixCrossing`: positive `u`-axis crossing of the
  homoclinic figure-eight separatrix for `1 < b`.
-/

public section

namespace Papers.arxiv_2111_09843

open scoped InnerProductSpace Topology
open Filter

/-! ## Radial Second Derivative, Smoothness, and Hessian at the Origin -/

/-- Limit of the radial second partial derivative `gaussianRadialSecondDeriv b` as `u → 0`
in `𝓝[≠] 0`, equal to `1 - 2 * b / (1 + b)`. -/
theorem tendsto_gaussianRadialSecondDeriv_zero (b : ℝ) :
    Tendsto (gaussianRadialSecondDeriv b) (𝓝[≠] 0) (𝓝 (1 - 2 * b / (1 + b))) := by
  let g : ℝ → ℝ := fun u ↦ 2 * u ^ 2
  have hg : Tendsto g (𝓝[≠] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [g] using ((show Continuous g by fun_prop).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
     eventually_nhdsWithin_of_forall fun u (hu : u ≠ 0) ↦
       mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)⟩
  have hslope : Tendsto (fun u ↦ slope Real.exp 0 (g u)) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope.comp hg
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-2 * u ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-2 * u ^ 2)).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun u : ℝ ↦
        1 + (b / (1 + b)) * (Real.exp (-2 * u ^ 2) * (2 * slope Real.exp 0 (g u) - 4)))
      (𝓝[≠] 0) (𝓝 (1 + (b / (1 + b)) * (1 * ((2 : ℝ) * 1 - 4)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (hexp.mul ((hslope.const_mul 2).sub tendsto_const_nhds)))
  rw [show 1 + (b / (1 + b)) * (1 * ((2 : ℝ) * 1 - 4)) = 1 - 2 * b / (1 + b) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  rw [gaussianRadialSecondDeriv_apply, slope_def_field, sub_zero, Real.exp_zero]
  dsimp only [g]; field_simp [hu]; ring

private noncomputable def radialSecondDerivExt (b u : ℝ) : ℝ :=
  if u = 0 then 1 - 2 * b / (1 + b) else gaussianRadialSecondDeriv b u

private theorem continuous_radialSecondDerivExt (b : ℝ) :
    Continuous (radialSecondDerivExt b) := by
  rw [continuous_iff_continuousAt]; intro u
  by_cases hu : u = 0
  · subst hu; rw [← continuousWithinAt_compl_self]
    have hnh : Tendsto (gaussianRadialSecondDeriv b) (𝓝[≠] 0)
        (𝓝 (radialSecondDerivExt b 0)) := by
      simpa [radialSecondDerivExt] using tendsto_gaussianRadialSecondDeriv_zero b
    refine hnh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0); simp [radialSecondDerivExt, hx]
  · refine (show ContinuousAt (gaussianRadialSecondDeriv b) u by
      rw [show gaussianRadialSecondDeriv b = fun x ↦ 1 + (b / (1 + b)) *
        (Real.exp (-2 * x ^ 2) * (Real.exp (2 * x ^ 2) - 4 * x ^ 2 - 1) / x ^ 2) from
        funext (gaussianRadialSecondDeriv_apply b)]
      fun_prop (disch := exact pow_ne_zero 2 hu)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hu] with x (hx : x ≠ 0); simp [radialSecondDerivExt, hx]

private theorem hasDerivAt_radialForce (b u : ℝ) :
    HasDerivAt (fun x ↦ x - gaussianField b 1 x) (radialSecondDerivExt b u) u := by
  by_cases hu : u = 0
  · subst hu; simpa [radialSecondDerivExt] using hasDerivAt_gaussianForce_zero b
  · simpa [radialSecondDerivExt, hu] using hasDerivAt_gaussianForce b hu

private theorem fderiv_gaussianParticleHamiltonian_eq (b : ℝ) (z : ℝ × ℝ) :
    fderiv ℝ (gaussianParticleHamiltonian b 1) z =
      (z.1 - gaussianField b 1 z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  rw [(hasFDerivAt_gaussianParticleHamiltonian b one_ne_zero z).fderiv]
  exact ContinuousLinearMap.ext fun w ↦ by simp [mul_comm]; ring

/-- Fréchet derivative of `fderiv ℝ (gaussianParticleHamiltonian b 1)` at every `z : ℝ × ℝ`. -/
theorem hasFDerivAt_fderiv_gaussianParticleHamiltonian (b : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fderiv ℝ (gaussianParticleHamiltonian b 1))
      ((if z.1 = 0 then 1 - 2 * b / (1 + b) else gaussianRadialSecondDeriv b z.1) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
  have h1 : HasFDerivAt
      (fun w : ℝ × ℝ ↦ (w.1 - gaussianField b 1 w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      ((if z.1 = 0 then 1 - 2 * b / (1 + b) else gaussianRadialSecondDeriv b z.1) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ))) z := by
    refine (((hasDerivAt_radialForce b z.1).hasFDerivAt.comp z
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))).smul_const
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
        by_cases hz : z.1 = 0 <;> simp [radialSecondDerivExt, hz, smul_eq_mul] <;> ring)
  have h2 : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)).smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp)
  rw [show fderiv ℝ (gaussianParticleHamiltonian b 1) = fun w : ℝ × ℝ ↦
      (w.1 - gaussianField b 1 w.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ from
    funext (fderiv_gaussianParticleHamiltonian_eq b)]
  exact h1.add h2

/-- Global `C²` regularity of `gaussianParticleHamiltonian b 1` on `ℝ × ℝ`. -/
theorem contDiff_gaussianParticleHamiltonian (b : ℝ) :
    ContDiff ℝ 2 (gaussianParticleHamiltonian b 1) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_gaussianParticleHamiltonian b one_ne_zero z).differentiableAt,
    by simp, ?_⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z ↦ (hasFDerivAt_fderiv_gaussianParticleHamiltonian b z).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) =
      fun z : ℝ × ℝ ↦ radialSecondDerivExt b z.1 •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) from
    funext fun z ↦ (hasFDerivAt_fderiv_gaussianParticleHamiltonian b z).fderiv]
  exact (((continuous_radialSecondDerivExt b).comp continuous_fst).smul continuous_const).add
    continuous_const

/-- Evaluation of the second Fréchet derivative of `gaussianParticleHamiltonian b 1` at `z`. -/
theorem fderiv_fderiv_gaussianParticleHamiltonian_apply (b : ℝ) (z v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) z v w =
      (if z.1 = 0 then 1 - 2 * b / (1 + b) else gaussianRadialSecondDeriv b z.1) *
        (v.1 * w.1) + v.2 * w.2 := by
  rw [(hasFDerivAt_fderiv_gaussianParticleHamiltonian b z).fderiv]
  by_cases hz : z.1 = 0 <;> simp [hz, smul_eq_mul]

/-- Bilinear second Fréchet derivative of `gaussianParticleHamiltonian b 1` at `(0, 0)`. -/
theorem fderiv_fderiv_gaussianParticleHamiltonian_zero_apply (b : ℝ) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (0, 0) v w =
      (1 - 2 * b / (1 + b)) * (v.1 * w.1) + v.2 * w.2 := by
  simp [fderiv_fderiv_gaussianParticleHamiltonian_apply]

/-- Hessian matrix of `gaussianParticleHamiltonian b 1` at `(0, 0)` in the standard basis. -/
noncomputable def gaussianHessianMatrixZero (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 - 2 * b / (1 + b), 1]

/-- Defining equation for `gaussianHessianMatrixZero`. -/
theorem gaussianHessianMatrixZero_def :
    gaussianHessianMatrixZero = fun b ↦ Matrix.diagonal ![1 - 2 * b / (1 + b), 1] := by rfl

/-- Coordinate entries of `gaussianHessianMatrixZero`. -/
@[simp] theorem gaussianHessianMatrixZero_apply (b : ℝ) (i j : Fin 2) :
    gaussianHessianMatrixZero b i j = Matrix.diagonal ![1 - 2 * b / (1 + b), 1] i j := by rfl

/-- `gaussianHessianMatrixZero b` matches the second Fréchet derivative at `(0, 0)` on the
standard basis. -/
theorem gaussianHessianMatrixZero_eq_fderiv_fderiv (b : ℝ) (i j : Fin 2) :
    gaussianHessianMatrixZero b i j =
      fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (0, 0)
        (if i = 0 then (1, 0) else (0, 1)) (if j = 0 then (1, 0) else (0, 1)) := by
  fin_cases i <;> fin_cases j <;>
    simp [gaussianHessianMatrixZero_apply, fderiv_fderiv_gaussianParticleHamiltonian_zero_apply]

/-- Exact determinant formula `(gaussianHessianMatrixZero b).det = 1 - 2 * b / (1 + b)`. -/
theorem det_gaussianHessianMatrixZero_eq (b : ℝ) :
    (gaussianHessianMatrixZero b).det = 1 - 2 * b / (1 + b) := by
  rw [gaussianHessianMatrixZero_def, Matrix.det_diagonal]; simp [Fin.prod_univ_two]

/-- Determinant of `gaussianHessianMatrixZero b` equals `(1 - b) / (1 + b)` for `b ≠ -1`. -/
theorem det_gaussianHessianMatrixZero {b : ℝ} (hb : b ≠ -1) :
    (gaussianHessianMatrixZero b).det = (1 - b) / (1 + b) := by
  have h1b : 1 + b ≠ 0 := fun h ↦ hb (by linarith)
  rw [det_gaussianHessianMatrixZero_eq]; field_simp [h1b]; ring

/-- Sign characterization of the Hessian determinant `(1 - b) / (1 + b)` at `(0, 0)` for
`b > -1`. -/
theorem gaussianHessianDetZero_sign_iff {b : ℝ} (hb : -1 < b) :
    (1 - 2 * b / (1 + b) = (1 - b) / (1 + b)) ∧
      (0 < (1 - b) / (1 + b) ↔ b < 1) ∧
      ((1 - b) / (1 + b) = 0 ↔ b = 1) ∧
      ((1 - b) / (1 + b) < 0 ↔ 1 < b) := by
  have h1b : 0 < 1 + b := by linarith
  refine ⟨by field_simp [h1b.ne']; ring,
    by rw [div_pos_iff_of_pos_right h1b]; constructor <;> intro h <;> linarith,
    by rw [div_eq_zero_iff, or_iff_left h1b.ne']; constructor <;> intro h <;> linarith,
    by rw [div_neg_iff]; exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith,
      fun h ↦ Or.inr ⟨by linarith, h1b⟩⟩⟩

private theorem diag_quadratic_pos {a : ℝ} (ha : 0 < a) {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < a * (v.1 * v.1) + v.2 * v.2 := by
  have hne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h; push Not at h; exact hv (Prod.ext h.1 h.2)
  rcases hne with hv1 | hv2
  · nlinarith [mul_self_pos.mpr hv1, mul_self_nonneg v.2]
  · nlinarith [mul_self_nonneg v.1, mul_self_pos.mpr hv2]

/-- Morse nondegeneracy characterization at `(0, 0)`: for `b > -1`, `(0, 0)` is a nondegenerate
critical point of `gaussianParticleHamiltonian b 1` iff `b ≠ 1`. -/
theorem isNondegenerateCriticalPoint_gaussianParticleHamiltonian_zero_iff {b : ℝ} (hb : -1 < b) :
    TauCeti.IsNondegenerateCriticalPoint (gaussianParticleHamiltonian b 1) (0, 0) ↔ b ≠ 1 := by
  rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
  have hcd : ContDiffAt ℝ 2 (gaussianParticleHamiltonian b 1) (0, 0) :=
    (contDiff_gaussianParticleHamiltonian b).contDiffAt
  have hfd : fderiv ℝ (gaussianParticleHamiltonian b 1) (0, 0) = 0 := by
    rw [fderiv_gaussianParticleHamiltonian_eq]; simp
  have hdet : 1 - 2 * b / (1 + b) = (1 - b) / (1 + b) := (gaussianHessianDetZero_sign_iff hb).1
  refine ⟨fun ⟨_, _, hsep⟩ hb1 ↦ ?_, fun hne ↦ ⟨hcd, hfd, fun v hv ↦ ?_⟩⟩
  · have hv : ((1 : ℝ), (0 : ℝ)) = 0 := hsep (1, 0) fun w ↦ by
      change fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (0, 0) (1, 0) w = 0
      rw [fderiv_fderiv_gaussianParticleHamiltonian_zero_apply, hdet, hb1]; simp
    exact one_ne_zero (congrArg Prod.fst hv)
  · have hv1 := hv (1, 0); have hv2 := hv (0, 1)
    change fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (0, 0) v (1, 0) = 0 at hv1
    change fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (0, 0) v (0, 1) = 0 at hv2
    rw [fderiv_fderiv_gaussianParticleHamiltonian_zero_apply, hdet] at hv1 hv2
    dsimp only at hv1 hv2; simp only [mul_one, mul_zero, add_zero, zero_add] at hv1 hv2
    exact Prod.ext ((mul_eq_zero.mp hv1).resolve_left
      (div_ne_zero (sub_ne_zero.mpr hne.symm) (by linarith))) hv2

/-- For `-1 < b < 1`, the Hessian quadratic form at `(0, 0)` is strictly positive definite
(elliptic minimum). -/
theorem fderiv_fderiv_gaussianParticleHamiltonian_zero_pos {b : ℝ} (hb1 : -1 < b) (hb2 : b < 1)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (0, 0) v v := by
  rw [fderiv_fderiv_gaussianParticleHamiltonian_zero_apply,
    (gaussianHessianDetZero_sign_iff hb1).1]
  exact diag_quadratic_pos (((gaussianHessianDetZero_sign_iff hb1).2.1).mpr hb2) hv

/-- For `1 < b`, the Hessian at `(0, 0)` is indefinite with negative determinant (hyperbolic
saddle). -/
theorem fderiv_fderiv_gaussianParticleHamiltonian_zero_indefinite {b : ℝ} (hb : 1 < b) :
    fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (0, 0) (1, 0) (1, 0) < 0 ∧
      0 < fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (0, 0) (0, 1) (0, 1) ∧
      (gaussianHessianMatrixZero b).det < 0 := by
  have hb1 : -1 < b := by linarith
  have hneg : (1 - b) / (1 + b) < 0 := ((gaussianHessianDetZero_sign_iff hb1).2.2.2).mpr hb
  rw [fderiv_fderiv_gaussianParticleHamiltonian_zero_apply,
    fderiv_fderiv_gaussianParticleHamiltonian_zero_apply,
    det_gaussianHessianMatrixZero (by linarith), (gaussianHessianDetZero_sign_iff hb1).1]
  exact ⟨by linarith, by linarith, hneg⟩

/-! ## Equilibrium Classification and Pitchfork Bifurcation -/

private noncomputable def expDecayQuot (x : ℝ) : ℝ := (1 - Real.exp (-x)) / x

private theorem hasDerivAt_expDecayQuot {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt expDecayQuot ((Real.exp (-x) * (1 + x - Real.exp x)) / x ^ 2) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x :=
    (((hasDerivAt_neg x).exp).const_sub 1).congr_deriv (by simp)
  refine (hnum.div (hasDerivAt_id' x) hx).congr_deriv ?_
  have hexp : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [show Real.exp (-x) * (1 + x - Real.exp x) = Real.exp (-x) * x - (1 - Real.exp (-x)) by
    rw [mul_sub, mul_add, mul_one, hexp]; ring]
  field_simp [hx]

private theorem expDecayQuot_pos {x : ℝ} (hx : 0 < x) : 0 < expDecayQuot x :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))) hx

private theorem expDecayQuot_lt_one {x : ℝ} (hx : 0 < x) : expDecayQuot x < 1 := by
  rw [expDecayQuot, div_lt_one hx]; linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]

private theorem strictAntiOn_expDecayQuot : StrictAntiOn expDecayQuot (Set.Ioi 0) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
    (fun x (hx : 0 < x) ↦ (hasDerivAt_expDecayQuot hx.ne').continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_expDecayQuot
      (Set.mem_Ioi.mp (interior_subset hx)).ne').hasDerivWithinAt)
    fun x hx ↦ by
      have hx_pos : 0 < x := Set.mem_Ioi.mp (interior_subset hx)
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _)
        (by linarith [Real.add_one_lt_exp hx_pos.ne'])) (sq_pos_of_pos hx_pos)

private theorem tendsto_expDecayQuot_zero : Tendsto expDecayQuot (𝓝[>] 0) (𝓝 1) := by
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((continuous_neg : Continuous fun x : ℝ ↦ -x).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
     eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ neg_ne_zero.mpr hx.ne'⟩
  have hslope : Tendsto (fun x : ℝ ↦ slope Real.exp 0 (-x)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.hasDerivAt_exp 0).tendsto_slope.comp hneg
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [slope_def_field, sub_zero, Real.exp_zero, expDecayQuot]; field_simp [hx.ne']; ring

private theorem expDecayQuot_lt_inv {x : ℝ} (hx : 0 < x) : expDecayQuot x < 1 / x :=
  div_lt_div_of_pos_right (by linarith [Real.exp_pos (-x)]) hx

private theorem tendsto_expDecayQuot_atTop : Tendsto expDecayQuot atTop (𝓝 0) := by
  have h1 : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᶠ[atTop] expDecayQuot := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (expDecayQuot_pos hx).le
  have h2 : expDecayQuot ≤ᶠ[atTop] fun x : ℝ ↦ (1 : ℝ) / x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (expDecayQuot_lt_inv hx).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id) h1 h2

private theorem radialForce_eq_mul_expDecayQuot (b : ℝ) {u : ℝ} (hu : u ≠ 0) :
    u - gaussianField b 1 u = u * (1 - (2 * b / (1 + b)) * expDecayQuot (2 * u ^ 2)) := by
  rw [gaussianField_apply, expDecayQuot, one_pow, div_one]; field_simp [hu]

private theorem radialForce_neg (b u : ℝ) :
    (-u) - gaussianField b 1 (-u) = -(u - gaussianField b 1 u) := by
  rw [gaussianField_apply, gaussianField_apply]; ring

private theorem radialForce_pos_of_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {u : ℝ}
    (hu : 0 < u) : 0 < u - gaussianField b 1 u := by
  rw [radialForce_eq_mul_expDecayQuot b hu.ne']
  have hq_pos : 0 < expDecayQuot (2 * u ^ 2) := expDecayQuot_pos (by positivity)
  have hcoeff_le : 2 * b / (1 + b) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  exact mul_pos hu (sub_pos.mpr
    ((mul_le_of_le_one_left hq_pos.le hcoeff_le).trans_lt (expDecayQuot_lt_one (by positivity))))

private noncomputable def gaussianPotentialOne (b u : ℝ) : ℝ :=
  u ^ 2 / 2 + gaussianParticlePotential b 1 u

private theorem hasDerivAt_gaussianPotentialOne (b u : ℝ) :
    HasDerivAt (gaussianPotentialOne b) (u - gaussianField b 1 u) u :=
  (((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)).fun_add
    (hasDerivAt_gaussianParticlePotential b one_ne_zero u) |>.congr_deriv (by ring)

private theorem gaussianPotentialOne_eq_abs (b u : ℝ) :
    gaussianPotentialOne b |u| = gaussianPotentialOne b u := by
  simp only [gaussianPotentialOne, gaussianParticlePotential_apply, sq_abs]

private theorem gaussianParticleHamiltonian_eq_pot (b : ℝ) (z : ℝ × ℝ) :
    gaussianParticleHamiltonian b 1 z = z.2 ^ 2 / 2 + gaussianPotentialOne b z.1 := by
  simp [gaussianParticleHamiltonian_apply, gaussianPotentialOne]; ring

private theorem gaussianParticleHamiltonian_snd_zero (b u : ℝ) :
    gaussianParticleHamiltonian b 1 (u, 0) = gaussianPotentialOne b u := by
  simp [gaussianParticleHamiltonian_apply, gaussianPotentialOne]

/-- In the emittance-dominated and bifurcation regimes `0 ≤ b ≤ 1`, `(0, 0)` is the unique
equilibrium of the autonomous (`r = 1`) Gaussian particle Hamiltonian. -/
theorem gaussianParticleHamiltonian_critical_eq_zero_of_le_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (gaussianParticleHamiltonian b 1) z = 0 ↔ z = (0, 0) := by
  rw [hamiltonianVectorField_gaussianParticleHamiltonian b one_ne_zero z]
  constructor
  · intro h
    have hp : z.2 = 0 := congrArg Prod.fst h
    have h2 : -z.1 + gaussianField b 1 z.1 = 0 := congrArg Prod.snd h
    have hu0 : z.1 - gaussianField b 1 z.1 = 0 := by linarith
    rcases lt_trichotomy z.1 0 with hneg | hz0 | hpos
    · have hgt := radialForce_pos_of_le_one hb0 hb1 (neg_pos.mpr hneg)
      have hneg_eq := radialForce_neg b z.1; linarith
    · exact Prod.ext hz0 hp
    · linarith [radialForce_pos_of_le_one hb0 hb1 hpos]
  · rintro rfl; simp

/-- Strict global minimum of `gaussianParticleHamiltonian b 1` at `(0, 0)` for `0 ≤ b ≤ 1`. -/
theorem gaussianParticleHamiltonian_strictGlobalMin_zero {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {z : ℝ × ℝ} (hz : z ≠ (0, 0)) :
    gaussianParticleHamiltonian b 1 (0, 0) < gaussianParticleHamiltonian b 1 z := by
  have hmono : StrictMonoOn (gaussianPotentialOne b) (Set.Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun u _ ↦ (hasDerivAt_gaussianPotentialOne b u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hasDerivAt_gaussianPotentialOne b u).hasDerivWithinAt)
      (fun u hu ↦ radialForce_pos_of_le_one hb0 hb1 (by simpa [interior_Ici] using hu))
  rw [gaussianParticleHamiltonian_snd_zero, gaussianParticleHamiltonian_eq_pot]
  by_cases hz1 : z.1 = 0
  · have hz2 : z.2 ≠ 0 := fun h2 ↦ hz (Prod.ext hz1 h2)
    have hp : 0 < z.2 ^ 2 / 2 := by positivity
    simpa [hz1] using hp
  · have hpos : 0 < |z.1| := abs_pos.mpr hz1
    have hlt := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hpos.le) hpos
    rw [gaussianPotentialOne_eq_abs] at hlt
    have hp : 0 ≤ z.2 ^ 2 / 2 := by positivity
    linarith

/-- Existence and uniqueness of a positive equilibrium `u > 0` solving
`u - gaussianField b 1 u = 0` in the space-charge dominated regime `1 < b`. -/
theorem existsUnique_gaussianIntrinsicEqPos {b : ℝ} (hb : 1 < b) :
    ∃! u : ℝ, 0 < u ∧ u - gaussianField b 1 u = 0 := by
  have hb0 : 0 < b := by linarith
  have h1b : 0 < 1 + b := by linarith
  let c : ℝ := (1 + b) / (2 * b)
  have hc_lt : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have heq : ∀ {u : ℝ}, 0 < u →
      (u - gaussianField b 1 u = 0 ↔ expDecayQuot (2 * u ^ 2) = c) := fun {u} hu ↦ by
    rw [radialForce_eq_mul_expDecayQuot b hu.ne', mul_eq_zero, or_iff_right hu.ne', sub_eq_zero]
    exact ⟨fun h ↦ by calc expDecayQuot (2 * u ^ 2) = c * (2 * b / (1 + b) *
        expDecayQuot (2 * u ^ 2)) := by dsimp only [c]; field_simp [hb0.ne', h1b.ne']
      _ = c := by rw [← h, mul_one],
      fun h ↦ by rw [h]; dsimp only [c]; field_simp [hb0.ne', h1b.ne']⟩
  let u₂ : ℝ := Real.sqrt (b / (1 + b) + 1)
  have hu₂_pos : 0 < u₂ := Real.sqrt_pos.mpr (by positivity)
  have hu₂_sq : 2 * u₂ ^ 2 = (4 * b + 2) / (1 + b) := by
    dsimp only [u₂]; rw [Real.sq_sqrt (by positivity)]; field_simp [h1b.ne']; ring
  have hq_u₂ : expDecayQuot (2 * u₂ ^ 2) < c :=
    (expDecayQuot_lt_inv (by positivity)).trans
      (by rw [hu₂_sq]; calc 1 / ((4 * b + 2) / (1 + b)) = (1 + b) / (4 * b + 2) := by field_simp
        _ < c := div_lt_div_of_pos_left h1b (by positivity) (by linarith))
  have hq0 : Tendsto (fun u : ℝ ↦ expDecayQuot (2 * u ^ 2)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_expDecayQuot_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((show Continuous fun u : ℝ ↦ 2 * u ^ 2 by fun_prop).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ Set.mem_Ioi.mpr (by positivity)⟩)
  have hnear := (hq0.eventually (eventually_gt_nhds hc_lt)).and
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds hu₂_pos))
  rcases (hnear.and self_mem_nhdsWithin).exists with ⟨u₁, ⟨hu₁_gt, hu₁_lt⟩, hu₁_pos⟩
  have hcont_on : ContinuousOn (fun u : ℝ ↦ expDecayQuot (2 * u ^ 2)) (Set.Icc u₁ u₂) :=
    fun u hu ↦ ((hasDerivAt_expDecayQuot
      (by have := lt_of_lt_of_le hu₁_pos hu.1; positivity)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ 2 * t ^ 2) u)).continuousWithinAt
  rcases intermediate_value_Icc' hu₁_lt.le hcont_on ⟨hq_u₂.le, hu₁_gt.le⟩ with ⟨u, hu_mem, hu_eq⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hu₁_pos hu_mem.1
  refine ⟨u, ⟨hu_pos, (heq hu_pos).mpr hu_eq⟩, fun v ⟨hv_pos, hv_eq⟩ ↦ ?_⟩
  have hinj := strictAntiOn_expDecayQuot.injOn (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) (((heq hv_pos).mp hv_eq).trans hu_eq.symm)
  nlinarith

/-- Positive bifurcated equilibrium coordinate `gaussianIntrinsicEq b` for `1 < b`, totalized
to `0` for `b ≤ 1`. -/
noncomputable def gaussianIntrinsicEq (b : ℝ) : ℝ :=
  if h : 1 < b then Classical.choose (existsUnique_gaussianIntrinsicEqPos h).exists else 0

/-- Defining equation for `gaussianIntrinsicEq`. -/
theorem gaussianIntrinsicEq_def :
    gaussianIntrinsicEq = fun b ↦
      if h : 1 < b then
        Classical.choose (existsUnique_gaussianIntrinsicEqPos h).exists
      else 0 := by
  rfl

/-- Evaluation lemma for `gaussianIntrinsicEq`. -/
@[simp] theorem gaussianIntrinsicEq_apply (b : ℝ) :
    gaussianIntrinsicEq b =
      if h : 1 < b then
        Classical.choose (existsUnique_gaussianIntrinsicEqPos h).exists
      else 0 := by
  rfl

/-- Strict positivity of `gaussianIntrinsicEq b` for `1 < b`. -/
theorem gaussianIntrinsicEq_pos {b : ℝ} (hb : 1 < b) : 0 < gaussianIntrinsicEq b := by
  rw [gaussianIntrinsicEq_apply, dite_eq_left hb]
  exact (Classical.choose_spec (existsUnique_gaussianIntrinsicEqPos hb).exists).1

/-- Equilibrium equation satisfied by `gaussianIntrinsicEq b` for `1 < b`. -/
theorem gaussianIntrinsicEq_spec {b : ℝ} (hb : 1 < b) :
    gaussianIntrinsicEq b - gaussianField b 1 (gaussianIntrinsicEq b) = 0 := by
  rw [gaussianIntrinsicEq_apply, dite_eq_left hb]
  exact (Classical.choose_spec (existsUnique_gaussianIntrinsicEqPos hb).exists).2

private theorem gaussianIntrinsicEq_expDecayQuot {b : ℝ} (hb : 1 < b) :
    expDecayQuot (2 * gaussianIntrinsicEq b ^ 2) = (1 + b) / (2 * b) := by
  have h1b : 1 + b ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  have hu : gaussianIntrinsicEq b ≠ 0 := (gaussianIntrinsicEq_pos hb).ne'
  have hspec := gaussianIntrinsicEq_spec hb
  rw [radialForce_eq_mul_expDecayQuot b hu, mul_eq_zero, or_iff_right hu, sub_eq_zero] at hspec
  calc expDecayQuot (2 * gaussianIntrinsicEq b ^ 2)
      = (1 + b) / (2 * b) * (2 * b / (1 + b) * expDecayQuot (2 * gaussianIntrinsicEq b ^ 2)) :=
        by field_simp [hb0, h1b]
    _ = (1 + b) / (2 * b) := by rw [← hspec, mul_one]

/-- Exact classification of all equilibria of `gaussianParticleHamiltonian b 1` in the
space-charge dominated regime `1 < b`: `(0, 0)` and `(±gaussianIntrinsicEq b, 0)`. -/
theorem gaussianParticleHamiltonian_critical_iff_of_gt_one {b : ℝ} (hb : 1 < b) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (gaussianParticleHamiltonian b 1) z = 0 ↔
      z = (0, 0) ∨ z = (gaussianIntrinsicEq b, 0) ∨ z = (-gaussianIntrinsicEq b, 0) := by
  rw [hamiltonianVectorField_gaussianParticleHamiltonian b one_ne_zero z]
  constructor
  · intro h
    have hp : z.2 = 0 := congrArg Prod.fst h
    have h2 : -z.1 + gaussianField b 1 z.1 = 0 := congrArg Prod.snd h
    have hu : z.1 - gaussianField b 1 z.1 = 0 := by linarith
    rcases lt_trichotomy z.1 0 with hneg | hz0 | hpos
    · have huniq := (existsUnique_gaussianIntrinsicEqPos hb).unique
        ⟨neg_pos.mpr hneg, by rw [radialForce_neg, hu, neg_zero]⟩
        ⟨gaussianIntrinsicEq_pos hb, gaussianIntrinsicEq_spec hb⟩
      exact Or.inr (Or.inr (Prod.ext (by linarith) hp))
    · exact Or.inl (Prod.ext hz0 hp)
    · have huniq := (existsUnique_gaussianIntrinsicEqPos hb).unique
        ⟨hpos, hu⟩ ⟨gaussianIntrinsicEq_pos hb, gaussianIntrinsicEq_spec hb⟩
      exact Or.inr (Or.inl (Prod.ext huniq hp))
  · rintro (rfl | rfl | rfl)
    · simp
    · exact Prod.ext rfl (by dsimp; linarith [gaussianIntrinsicEq_spec hb])
    · exact Prod.ext rfl (by
        have := gaussianIntrinsicEq_spec hb
        have hneg := radialForce_neg b (gaussianIntrinsicEq b); dsimp; linarith)

private theorem radialForce_lt_zero_of_lt {b u : ℝ} (hb : 1 < b) (hu0 : 0 < u)
    (hu1 : u < gaussianIntrinsicEq b) : u - gaussianField b 1 u < 0 := by
  have h1b : 0 < 1 + b := by linarith
  have hb0 : b ≠ 0 := by linarith
  have hu_eq : 0 < gaussianIntrinsicEq b := gaussianIntrinsicEq_pos hb
  have hq := strictAntiOn_expDecayQuot (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) (by nlinarith : 2 * u ^ 2 < 2 * gaussianIntrinsicEq b ^ 2)
  rw [gaussianIntrinsicEq_expDecayQuot hb] at hq
  have hprod := mul_lt_mul_of_pos_left hq (by positivity : 0 < 2 * b / (1 + b))
  rw [show 2 * b / (1 + b) * ((1 + b) / (2 * b)) = 1 by field_simp [hb0, h1b.ne']] at hprod
  rw [radialForce_eq_mul_expDecayQuot b hu0.ne']; exact mul_neg_of_pos_of_neg hu0 (by linarith)

private theorem radialForce_gt_zero_of_gt {b u : ℝ} (hb : 1 < b)
    (hu1 : gaussianIntrinsicEq b < u) : 0 < u - gaussianField b 1 u := by
  have h1b : 0 < 1 + b := by linarith
  have hb0 : b ≠ 0 := by linarith
  have hu_eq : 0 < gaussianIntrinsicEq b := gaussianIntrinsicEq_pos hb
  have hu0 : 0 < u := hu_eq.trans hu1
  have hq := strictAntiOn_expDecayQuot (Set.mem_Ioi.mpr (by positivity))
    (Set.mem_Ioi.mpr (by positivity)) (by nlinarith : 2 * gaussianIntrinsicEq b ^ 2 < 2 * u ^ 2)
  rw [gaussianIntrinsicEq_expDecayQuot hb] at hq
  have hprod := mul_lt_mul_of_pos_left hq (by positivity : 0 < 2 * b / (1 + b))
  rw [show 2 * b / (1 + b) * ((1 + b) / (2 * b)) = 1 by field_simp [hb0, h1b.ne']] at hprod
  rw [radialForce_eq_mul_expDecayQuot b hu0.ne']; exact mul_pos hu0 (by linarith)

/-- Strict positivity of the radial second partial derivative at the bifurcated equilibrium
`(gaussianIntrinsicEq b, 0)` for `1 < b`. -/
theorem gaussianRadialSecondDeriv_gaussianIntrinsicEq_pos {b : ℝ} (hb : 1 < b) :
    0 < gaussianRadialSecondDeriv b (gaussianIntrinsicEq b) := by
  set u := gaussianIntrinsicEq b
  have hu : 0 < u := gaussianIntrinsicEq_pos hb
  have h1b : 0 < 1 + b := by linarith
  have hx2 : 2 * u ^ 2 ≠ 0 := by positivity
  have hcomp := (hasDerivAt_expDecayQuot hx2).comp u
    (((hasDerivAt_pow 2 u).const_mul 2).congr_deriv
      (by ring : 2 * ((2 : ℝ) * u ^ (2 - 1)) = 4 * u))
  have hg_val : 1 - (2 * b / (1 + b)) * expDecayQuot (2 * u ^ 2) = 0 := by
    rw [gaussianIntrinsicEq_expDecayQuot hb]; field_simp [show b ≠ 0 by linarith, h1b.ne']; ring
  have hprod := (hasDerivAt_id' u).mul ((hcomp.const_mul (2 * b / (1 + b))).const_sub 1)
  have hev : (fun x : ℝ ↦ x - gaussianField b 1 x) =ᶠ[𝓝 u]
      fun x ↦ x * (1 - (2 * b / (1 + b)) * expDecayQuot (2 * x ^ 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hu.ne'] with x (hx : x ≠ 0)
    exact radialForce_eq_mul_expDecayQuot b hx
  have hforce : HasDerivAt (fun x : ℝ ↦ x - gaussianField b 1 x)
      (u * -(2 * b / (1 + b) *
        (Real.exp (-(2 * u ^ 2)) * (1 + 2 * u ^ 2 - Real.exp (2 * u ^ 2)) /
          (2 * u ^ 2) ^ 2 * (4 * u)))) u := by
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Function.comp_def]; rw [hg_val]; ring
  rw [(hasDerivAt_gaussianForce b hu.ne').unique hforce]
  have hneg_num : Real.exp (-(2 * u ^ 2)) * (1 + 2 * u ^ 2 - Real.exp (2 * u ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith [Real.add_one_lt_exp hx2])
  have hneg_term : Real.exp (-(2 * u ^ 2)) * (1 + 2 * u ^ 2 - Real.exp (2 * u ^ 2)) /
      (2 * u ^ 2) ^ 2 * (4 * u) < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hneg_num (by positivity)) (by positivity)
  exact mul_pos hu (neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hneg_term))

/-- Strict positivity of the radial second partial derivative at `(-gaussianIntrinsicEq b, 0)`
for `1 < b`. -/
theorem gaussianRadialSecondDeriv_neg_gaussianIntrinsicEq_pos {b : ℝ} (hb : 1 < b) :
    0 < gaussianRadialSecondDeriv b (-gaussianIntrinsicEq b) := by
  simpa only [gaussianRadialSecondDeriv_apply, neg_sq] using
    gaussianRadialSecondDeriv_gaussianIntrinsicEq_pos hb

private theorem isNondegenerateCriticalPoint_of_radialSecondDeriv_pos {b u : ℝ} (hu : u ≠ 0)
    (hforce : u - gaussianField b 1 u = 0) (hpos : 0 < gaussianRadialSecondDeriv b u) :
    TauCeti.IsNondegenerateCriticalPoint (gaussianParticleHamiltonian b 1) (u, 0) := by
  rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
  refine ⟨(contDiff_gaussianParticleHamiltonian b).contDiffAt,
    by rw [fderiv_gaussianParticleHamiltonian_eq, hforce]; simp, fun v hv ↦ ?_⟩
  have hv1 := hv (1, 0); have hv2 := hv (0, 1)
  change fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (u, 0) v (1, 0) = 0 at hv1
  change fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (u, 0) v (0, 1) = 0 at hv2
  rw [fderiv_fderiv_gaussianParticleHamiltonian_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hu] at hv1 hv2
  dsimp only at hv1 hv2; simp only [mul_one, mul_zero, add_zero, zero_add] at hv1 hv2
  exact Prod.ext ((mul_eq_zero.mp hv1).resolve_left hpos.ne') hv2

/-- Morse nondegeneracy of the positive bifurcated equilibrium `(gaussianIntrinsicEq b, 0)` for
`1 < b`. -/
theorem isNondegenerateCriticalPoint_gaussianParticleHamiltonian_intrinsicEq {b : ℝ}
    (hb : 1 < b) :
    TauCeti.IsNondegenerateCriticalPoint
      (gaussianParticleHamiltonian b 1) (gaussianIntrinsicEq b, 0) :=
  isNondegenerateCriticalPoint_of_radialSecondDeriv_pos (gaussianIntrinsicEq_pos hb).ne'
    (gaussianIntrinsicEq_spec hb) (gaussianRadialSecondDeriv_gaussianIntrinsicEq_pos hb)

/-- Morse nondegeneracy of the negative bifurcated equilibrium `(-gaussianIntrinsicEq b, 0)` for
`1 < b`. -/
theorem isNondegenerateCriticalPoint_gaussianParticleHamiltonian_neg_intrinsicEq {b : ℝ}
    (hb : 1 < b) :
    TauCeti.IsNondegenerateCriticalPoint
      (gaussianParticleHamiltonian b 1) (-gaussianIntrinsicEq b, 0) :=
  isNondegenerateCriticalPoint_of_radialSecondDeriv_pos
    (neg_ne_zero.mpr (gaussianIntrinsicEq_pos hb).ne')
    (by rw [radialForce_neg, gaussianIntrinsicEq_spec hb, neg_zero])
    (gaussianRadialSecondDeriv_neg_gaussianIntrinsicEq_pos hb)

/-- Positive definiteness of the Hessian at `(gaussianIntrinsicEq b, 0)` for `1 < b` (elliptic
equilibrium). -/
theorem fderiv_fderiv_gaussianParticleHamiltonian_intrinsicEq_pos {b : ℝ} (hb : 1 < b)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1)) (gaussianIntrinsicEq b, 0) v v := by
  rw [fderiv_fderiv_gaussianParticleHamiltonian_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (gaussianIntrinsicEq_pos hb).ne']
  exact diag_quadratic_pos (gaussianRadialSecondDeriv_gaussianIntrinsicEq_pos hb) hv

/-- Positive definiteness of the Hessian at `(-gaussianIntrinsicEq b, 0)` for `1 < b` (elliptic
equilibrium). -/
theorem fderiv_fderiv_gaussianParticleHamiltonian_neg_intrinsicEq_pos {b : ℝ} (hb : 1 < b)
    {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (gaussianParticleHamiltonian b 1))
      (-gaussianIntrinsicEq b, 0) v v := by
  rw [fderiv_fderiv_gaussianParticleHamiltonian_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h (neg_ne_zero.mpr (gaussianIntrinsicEq_pos hb).ne')]
  exact diag_quadratic_pos (gaussianRadialSecondDeriv_neg_gaussianIntrinsicEq_pos hb) hv

private theorem gaussianPotentialOne_strictAntiOn_Icc {b : ℝ} (hb : 1 < b) :
    StrictAntiOn (gaussianPotentialOne b) (Set.Icc 0 (gaussianIntrinsicEq b)) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 (gaussianIntrinsicEq b))
    (fun u _ ↦ (hasDerivAt_gaussianPotentialOne b u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hasDerivAt_gaussianPotentialOne b u).hasDerivWithinAt)
    (fun u hu ↦ by rw [interior_Icc] at hu; exact radialForce_lt_zero_of_lt hb hu.1 hu.2)

private theorem gaussianPotentialOne_strictMonoOn_Ici {b : ℝ} (hb : 1 < b) :
    StrictMonoOn (gaussianPotentialOne b) (Set.Ici (gaussianIntrinsicEq b)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (gaussianIntrinsicEq b))
    (fun u _ ↦ (hasDerivAt_gaussianPotentialOne b u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hasDerivAt_gaussianPotentialOne b u).hasDerivWithinAt)
    (fun u hu ↦ by rw [interior_Ici] at hu; exact radialForce_gt_zero_of_gt hb hu)

private theorem gaussianPotentialOne_gt_intrinsicEq {b : ℝ} (hb : 1 < b) {u : ℝ}
    (hu : |u| ≠ gaussianIntrinsicEq b) :
    gaussianPotentialOne b (gaussianIntrinsicEq b) < gaussianPotentialOne b u := by
  rw [← gaussianPotentialOne_eq_abs b u]
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact (gaussianPotentialOne_strictAntiOn_Icc hb)
      ⟨abs_nonneg u, hlt.le⟩ ⟨(gaussianIntrinsicEq_pos hb).le, le_rfl⟩ hlt
  · exact (gaussianPotentialOne_strictMonoOn_Ici hb)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

private theorem gaussianPotentialOne_ge_intrinsicEq {b : ℝ} (hb : 1 < b) (u : ℝ) :
    gaussianPotentialOne b (gaussianIntrinsicEq b) ≤ gaussianPotentialOne b u := by
  by_cases h : |u| = gaussianIntrinsicEq b
  · rw [← gaussianPotentialOne_eq_abs b u, h]
  · exact (gaussianPotentialOne_gt_intrinsicEq hb h).le

/-- Strict global minimum of `gaussianParticleHamiltonian b 1` at
`(±gaussianIntrinsicEq b, 0)` for `1 < b`. -/
theorem gaussianParticleHamiltonian_strictGlobalMin_intrinsicEq {b : ℝ} (hb : 1 < b) {z : ℝ × ℝ}
    (hz1 : z ≠ (gaussianIntrinsicEq b, 0)) (hz2 : z ≠ (-gaussianIntrinsicEq b, 0)) :
    gaussianParticleHamiltonian b 1 (gaussianIntrinsicEq b, 0) <
      gaussianParticleHamiltonian b 1 z := by
  have hu0 : 0 < gaussianIntrinsicEq b := gaussianIntrinsicEq_pos hb
  rw [gaussianParticleHamiltonian_snd_zero, gaussianParticleHamiltonian_eq_pot]
  by_cases hzu : |z.1| = gaussianIntrinsicEq b
  · have hz2_ne : z.2 ≠ 0 := fun hp ↦ by
      rcases (abs_eq hu0.le).mp hzu with hpos | hneg
      · exact hz1 (Prod.ext hpos hp)
      · exact hz2 (Prod.ext hneg hp)
    have hV : gaussianPotentialOne b (gaussianIntrinsicEq b) = gaussianPotentialOne b z.1 := by
      rw [← hzu, gaussianPotentialOne_eq_abs]
    have hp : 0 < z.2 ^ 2 / 2 := by positivity
    linarith
  · have hp : 0 ≤ z.2 ^ 2 / 2 := by positivity
    linarith [gaussianPotentialOne_gt_intrinsicEq hb hzu]

/-- For `1 < b`, the minimum energy at `(gaussianIntrinsicEq b, 0)` is strictly below the saddle
energy at `(0, 0)`. -/
theorem gaussianParticleHamiltonian_intrinsicEq_lt_zero {b : ℝ} (hb : 1 < b) :
    gaussianParticleHamiltonian b 1 (gaussianIntrinsicEq b, 0) <
      gaussianParticleHamiltonian b 1 (0, 0) :=
  gaussianParticleHamiltonian_strictGlobalMin_intrinsicEq hb
    (fun h ↦ (gaussianIntrinsicEq_pos hb).ne' (congrArg Prod.fst h).symm)
    (fun h ↦ (gaussianIntrinsicEq_pos hb).ne' (by linarith [congrArg Prod.fst h]))

/-! ## Figure-Eight Separatrix and Crossing Analysis -/

/-- Reflection symmetry of `gaussianParticleHamiltonian` in the radial coordinate `u ↦ -u`. -/
theorem gaussianParticleHamiltonian_neg_fst (b r u p_u : ℝ) :
    gaussianParticleHamiltonian b r (-u, p_u) = gaussianParticleHamiltonian b r (u, p_u) := by
  simp only [gaussianParticleHamiltonian_apply, gaussianParticlePotential_apply, neg_sq]

/-- Reflection symmetry of `gaussianParticleHamiltonian` in the momentum coordinate
`p_u ↦ -p_u`. -/
theorem gaussianParticleHamiltonian_neg_snd (b r u p_u : ℝ) :
    gaussianParticleHamiltonian b r (u, -p_u) = gaussianParticleHamiltonian b r (u, p_u) := by
  simp only [gaussianParticleHamiltonian_apply, neg_sq]

/-- The separatrix level set `H(z) = H(0, 0)` meets the axis `z.1 = 0` only at `(0, 0)`. -/
theorem gaussianSeparatrix_fst_eq_zero {b : ℝ} {z : ℝ × ℝ}
    (hz : gaussianParticleHamiltonian b 1 z = gaussianParticleHamiltonian b 1 (0, 0))
    (hz1 : z.1 = 0) : z = (0, 0) := by
  rw [gaussianParticleHamiltonian_apply, gaussianParticleHamiltonian_apply, hz1] at hz
  dsimp only at hz
  have hp2 : z.2 ^ 2 / 2 = 0 := by linarith
  exact Prod.ext hz1 (by nlinarith)

private theorem gaussianPotentialOne_lower_large {b u : ℝ} (hb : 0 ≤ b) (hu : 1 ≤ |u|) :
    u ^ 2 / 4 - 1 ≤ gaussianPotentialOne b u := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu; linarith
  have h1b : 0 < 1 + b := by linarith
  have hb_le : b / (1 + b) ≤ 1 := (div_le_one h1b).mpr (by linarith)
  have h2u2 : 2 ≤ 2 * u ^ 2 := by rw [← sq_abs] at *; nlinarith
  have he1_le : Real.expIntegralE1 (2 * u ^ 2) ≤ 1 / 2 :=
    (Real.expIntegralE1_le_exp_neg_div (by positivity : 0 < 2 * u ^ 2)).trans
      (div_le_div₀ (by norm_num) (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num) h2u2)
  have hinner : 3 / 4 - |u| ≤ -Real.expIntegralE1 (2 * u ^ 2) / 2 - Real.log |u| := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < |u|)]
  have hpot_ge : 3 / 4 - |u| ≤ gaussianParticlePotential b 1 u := by
    rw [gaussianParticlePotential_eq_expIntegralE1 b one_ne_zero hu0]
    simp only [one_pow, div_one]
    calc 3 / 4 - |u| ≤ (b / (1 + b)) * (3 / 4 - |u|) := by
          simpa using mul_le_mul_of_nonpos_right hb_le (by linarith : 3 / 4 - |u| ≤ 0)
      _ ≤ (b / (1 + b)) * (-Real.expIntegralE1 (2 * u ^ 2) / 2 - Real.log |u|) :=
          mul_le_mul_of_nonneg_left hinner (div_nonneg hb h1b.le)
  have hsq : u ^ 2 / 4 - 1 ≤ u ^ 2 / 2 + (3 / 4 - |u|) := by
    rw [← sq_abs u]; nlinarith [sq_nonneg (|u| - 2)]
  rw [gaussianPotentialOne]; linarith

/-- Global coercivity and boundedness of sublevel sets `H(z) ≤ H(0, 0)` for `b ≥ 0`. -/
theorem gaussianSeparatrix_bounded {b : ℝ} (hb : 0 ≤ b) :
    ∃ R > 0, ∀ z : ℝ × ℝ,
      gaussianParticleHamiltonian b 1 z ≤ gaussianParticleHamiltonian b 1 (0, 0) →
        z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 := by
  let V0 := gaussianPotentialOne b 0
  let dV := max 0 (V0 - gaussianPotentialOne b (gaussianIntrinsicEq b))
  refine ⟨Real.sqrt (max (max (4 * (V0 + 1)) (1 + 2 * dV)) 1),
    Real.sqrt_pos.mpr (by positivity), fun z hz ↦ ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  rw [gaussianParticleHamiltonian_eq_pot, gaussianParticleHamiltonian_snd_zero] at hz
  by_cases hlarge : 1 ≤ |z.1|
  · have hlower := gaussianPotentialOne_lower_large hb hlarge
    have hp : z.2 ^ 2 / 4 ≤ z.2 ^ 2 / 2 := by nlinarith [sq_nonneg z.2]
    exact (by linarith : z.1 ^ 2 + z.2 ^ 2 ≤ 4 * (V0 + 1)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · have hz1_sq : z.1 ^ 2 ≤ 1 := by
      have := not_le.mp hlarge; rw [← sq_abs]; nlinarith [abs_nonneg z.1]
    have hz2_le : z.2 ^ 2 ≤ 2 * dV := by
      by_cases hb1 : 1 < b
      · have hmin := gaussianPotentialOne_ge_intrinsicEq hb1 z.1
        have hdV : V0 - gaussianPotentialOne b (gaussianIntrinsicEq b) ≤ dV := le_max_right _ _
        linarith
      · have hmin0 : V0 ≤ gaussianPotentialOne b z.1 := by
          by_cases hz10 : z.1 = 0
          · simp [hz10, V0]
          · have hlt := gaussianParticleHamiltonian_strictGlobalMin_zero hb (not_lt.mp hb1)
              (z := (z.1, 0)) (fun h ↦ hz10 (congrArg Prod.fst h))
            rw [gaussianParticleHamiltonian_snd_zero,
              gaussianParticleHamiltonian_snd_zero] at hlt
            exact hlt.le
        have hdV : (0 : ℝ) ≤ dV := le_max_left _ _
        linarith
    exact (add_le_add hz1_sq hz2_le).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Existence and uniqueness of the positive `u`-axis separatrix crossing `u_max > 0` solving
`gaussianParticleHamiltonian b 1 (u, 0) = gaussianParticleHamiltonian b 1 (0, 0)` for `1 < b`. -/
theorem existsUnique_gaussianSeparatrixCrossing {b : ℝ} (hb : 1 < b) :
    ∃! u : ℝ, 0 < u ∧
      gaussianParticleHamiltonian b 1 (u, 0) = gaussianParticleHamiltonian b 1 (0, 0) := by
  set u0 := gaussianIntrinsicEq b
  have hu0 : 0 < u0 := gaussianIntrinsicEq_pos hb
  have hV_lt0 : ∀ {u}, 0 < u → u ≤ u0 → gaussianPotentialOne b u < gaussianPotentialOne b 0 :=
    fun hu hle ↦ (gaussianPotentialOne_strictAntiOn_Icc hb) ⟨le_rfl, hu0.le⟩ ⟨hu.le, hle⟩ hu
  let U : ℝ := max (u0 + 1) (2 * Real.sqrt (max (gaussianPotentialOne b 0 + 2) 1))
  have hu0_lt_U : u0 < U := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hU_ge1 : 1 ≤ U := le_trans (by linarith) (le_max_left _ _)
  have hVU_gt : gaussianPotentialOne b 0 < gaussianPotentialOne b U := by
    have hlow := gaussianPotentialOne_lower_large (by linarith : 0 ≤ b) (u := U)
      (by rw [abs_of_pos (by linarith)]; exact hU_ge1)
    have hsq : (2 * Real.sqrt (max (gaussianPotentialOne b 0 + 2) 1)) ^ 2 ≤ U ^ 2 :=
      pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith [le_max_left (gaussianPotentialOne b 0 + 2) 1]
  have hcont : ContinuousOn (gaussianPotentialOne b) (Set.Icc u0 U) :=
    fun x _ ↦ (hasDerivAt_gaussianPotentialOne b x).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc hu0_lt_U.le hcont
      ⟨(hV_lt0 hu0 le_rfl).le, hVU_gt.le⟩ with ⟨umax, humax_mem, humax_eq⟩
  have humax_gt : u0 < umax := humax_mem.1.lt_of_ne (fun heq ↦ by
    rw [← heq] at humax_eq; linarith [hV_lt0 hu0 le_rfl])
  refine ⟨umax, ⟨hu0.trans humax_gt, ?_⟩, ?_⟩
  · rw [gaussianParticleHamiltonian_snd_zero, gaussianParticleHamiltonian_snd_zero]
    exact humax_eq
  · rintro v ⟨hv_pos, hv_eq⟩
    rw [gaussianParticleHamiltonian_snd_zero, gaussianParticleHamiltonian_snd_zero] at hv_eq
    have hv_gt : u0 < v := by_contra fun hle ↦ (hV_lt0 hv_pos (not_lt.mp hle)).ne hv_eq
    exact (gaussianPotentialOne_strictMonoOn_Ici hb).injOn
      (Set.mem_Ici.mpr hv_gt.le) (Set.mem_Ici.mpr humax_gt.le) (hv_eq.trans humax_eq.symm)

/-- Positive `u`-axis crossing of the homoclinic figure-eight separatrix for `1 < b`, totalized
to `0` for `b ≤ 1`. -/
noncomputable def gaussianSeparatrixCrossing (b : ℝ) : ℝ :=
  if h : 1 < b then Classical.choose (existsUnique_gaussianSeparatrixCrossing h).exists else 0

/-- Defining equation for `gaussianSeparatrixCrossing`. -/
theorem gaussianSeparatrixCrossing_def :
    gaussianSeparatrixCrossing = fun b ↦
      if h : 1 < b then
        Classical.choose (existsUnique_gaussianSeparatrixCrossing h).exists
      else 0 := by rfl

/-- Evaluation lemma for `gaussianSeparatrixCrossing`. -/
@[simp] theorem gaussianSeparatrixCrossing_apply (b : ℝ) :
    gaussianSeparatrixCrossing b =
      if h : 1 < b then
        Classical.choose (existsUnique_gaussianSeparatrixCrossing h).exists
      else 0 := by rfl

/-- Energy-equality specification for `gaussianSeparatrixCrossing b` (`1 < b`). -/
theorem gaussianSeparatrixCrossing_spec {b : ℝ} (hb : 1 < b) :
    0 < gaussianSeparatrixCrossing b ∧
      gaussianParticleHamiltonian b 1 (gaussianSeparatrixCrossing b, 0) =
        gaussianParticleHamiltonian b 1 (0, 0) := by
  rw [gaussianSeparatrixCrossing_apply, dite_eq_left hb]
  exact Classical.choose_spec (existsUnique_gaussianSeparatrixCrossing hb).exists

/-- The positive separatrix crossing `gaussianSeparatrixCrossing b` strictly exceeds the elliptic
equilibrium position `gaussianIntrinsicEq b` for `1 < b`. -/
theorem gaussianIntrinsicEq_lt_gaussianSeparatrixCrossing {b : ℝ} (hb : 1 < b) :
    gaussianIntrinsicEq b < gaussianSeparatrixCrossing b := by
  obtain ⟨hpos, heq⟩ := gaussianSeparatrixCrossing_spec hb
  by_contra hle
  have hlt := (gaussianPotentialOne_strictAntiOn_Icc hb)
    ⟨le_rfl, (gaussianIntrinsicEq_pos hb).le⟩ ⟨hpos.le, not_lt.mp hle⟩ hpos
  rw [gaussianParticleHamiltonian_snd_zero, gaussianParticleHamiltonian_snd_zero] at heq
  linarith

/-- Complete classification of `u`-axis crossings of the figure-eight separatrix for `1 < b`:
`(0, 0)` and `(±gaussianSeparatrixCrossing b, 0)`. -/
theorem gaussianSeparatrix_snd_eq_zero_iff {b : ℝ} (hb : 1 < b) (u : ℝ) :
    gaussianParticleHamiltonian b 1 (u, 0) = gaussianParticleHamiltonian b 1 (0, 0) ↔
      u = 0 ∨ u = gaussianSeparatrixCrossing b ∨ u = -gaussianSeparatrixCrossing b := by
  obtain ⟨hpos, heq⟩ := gaussianSeparatrixCrossing_spec hb
  constructor
  · intro h
    rcases lt_trichotomy u 0 with hneg | rfl | hpos_u
    · have huniq := (existsUnique_gaussianSeparatrixCrossing hb).unique
        ⟨neg_pos.mpr hneg, by rw [gaussianParticleHamiltonian_neg_fst]; exact h⟩ ⟨hpos, heq⟩
      exact Or.inr (Or.inr (by linarith))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl
        ((existsUnique_gaussianSeparatrixCrossing hb).unique ⟨hpos_u, h⟩ ⟨hpos, heq⟩))
  · rintro (rfl | rfl | rfl)
    exacts [rfl, heq, by rw [gaussianParticleHamiltonian_neg_fst]; exact heq]

/-- Strictly negative potential energy relative to the saddle inside `(0, u_max)` along `p_u = 0`,
confirming two symmetric nonzero momentum branches on the figure-eight separatrix for `1 < b`. -/
theorem gaussianSeparatrix_lt_zero_of_Ioo {b : ℝ} (hb : 1 < b) (u : ℝ) (hu0 : 0 < |u|)
    (hu1 : |u| < gaussianSeparatrixCrossing b) :
    gaussianParticleHamiltonian b 1 (u, 0) < gaussianParticleHamiltonian b 1 (0, 0) := by
  rw [gaussianParticleHamiltonian_snd_zero, gaussianParticleHamiltonian_snd_zero,
    ← gaussianPotentialOne_eq_abs]
  by_cases hle : |u| ≤ gaussianIntrinsicEq b
  · exact (gaussianPotentialOne_strictAntiOn_Icc hb)
      ⟨le_rfl, (gaussianIntrinsicEq_pos hb).le⟩ ⟨hu0.le, hle⟩ hu0
  · have hlt_max := (gaussianPotentialOne_strictMonoOn_Ici hb)
      (Set.mem_Ici.mpr (not_le.mp hle).le)
      (Set.mem_Ici.mpr (gaussianIntrinsicEq_lt_gaussianSeparatrixCrossing hb).le) hu1
    have hmax_eq : gaussianPotentialOne b (gaussianSeparatrixCrossing b) =
        gaussianPotentialOne b 0 := by
      have h := (gaussianSeparatrixCrossing_spec hb).2
      rwa [gaussianParticleHamiltonian_snd_zero, gaussianParticleHamiltonian_snd_zero] at h
    linarith

/-- Bounding box of the figure-eight separatrix sublevel set `H(z) ≤ H(0, 0)` for `1 < b`:
`|z.1| ≤ gaussianSeparatrixCrossing b` and `z.2 ^ 2 ≤ 2 * (H(0, 0) - H(u_eq, 0))`. -/
theorem gaussianSeparatrix_mem_bounds {b : ℝ} (hb : 1 < b) {z : ℝ × ℝ}
    (hz : gaussianParticleHamiltonian b 1 z ≤ gaussianParticleHamiltonian b 1 (0, 0)) :
    |z.1| ≤ gaussianSeparatrixCrossing b ∧
      z.2 ^ 2 ≤ 2 * (gaussianParticleHamiltonian b 1 (0, 0) -
        gaussianParticleHamiltonian b 1 (gaussianIntrinsicEq b, 0)) := by
  rw [gaussianParticleHamiltonian_eq_pot, gaussianParticleHamiltonian_snd_zero] at hz
  have hp_nn : 0 ≤ z.2 ^ 2 / 2 := by positivity
  have hV_le0 : gaussianPotentialOne b |z.1| ≤ gaussianPotentialOne b 0 := by
    rw [gaussianPotentialOne_eq_abs]; linarith
  have hx_le : |z.1| ≤ gaussianSeparatrixCrossing b := by
    by_contra hgt
    have hmax_ge : gaussianIntrinsicEq b ≤ gaussianSeparatrixCrossing b :=
      (gaussianIntrinsicEq_lt_gaussianSeparatrixCrossing hb).le
    have hlt := (gaussianPotentialOne_strictMonoOn_Ici hb)
      (Set.mem_Ici.mpr hmax_ge) (Set.mem_Ici.mpr (hmax_ge.trans (not_le.mp hgt).le))
      (not_le.mp hgt)
    have hmax_eq : gaussianPotentialOne b (gaussianSeparatrixCrossing b) =
        gaussianPotentialOne b 0 := by
      have h := (gaussianSeparatrixCrossing_spec hb).2
      rwa [gaussianParticleHamiltonian_snd_zero, gaussianParticleHamiltonian_snd_zero] at h
    linarith
  have hmin := gaussianPotentialOne_ge_intrinsicEq hb z.1
  rw [gaussianParticleHamiltonian_snd_zero, gaussianParticleHamiltonian_snd_zero]
  exact ⟨hx_le, by linarith⟩

/-! ## Pendulum-Approximation Artifact Below Unity -/

/-- Tight rational bounds `0.24 < (√3 - 1) / 3 < 0.25` on the `b = 1` Chirikov threshold. -/
theorem sqrt_three_sub_one_div_three_bounds :
    (0.24 : ℝ) < (Real.sqrt 3 - 1) / 3 ∧ (Real.sqrt 3 - 1) / 3 < 0.25 := by
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- For any `(√3 - 1) / 3 < Δ`, there exists `b ∈ (0, 1)` satisfying `chirikovRatio b Δ ≤ 1` while
failing `chirikovCriterion b Δ` (with negative `gaussianPsiEq b`), confirming `1 < b` is strictly
necessary. -/
theorem chirikovRatio_lt_one_sub_one_artifact {Δ : ℝ} (hΔ : (Real.sqrt 3 - 1) / 3 < Δ) :
    ∃ b ∈ Set.Ioo (0 : ℝ) 1,
      chirikovRatio b Δ ≤ 1 ∧ ¬ chirikovCriterion b Δ ∧ gaussianPsiEq b < 0 := by
  have hΔ_pos : 0 < Δ := by linarith [sqrt_three_sub_one_div_three_bounds.1]
  have hω1 : coreOmega 1 = Real.sqrt 3 := by rw [coreOmega_apply]; norm_num
  let u : ℝ := Real.sqrt 3 - 1
  have hu : 0 < u := by linarith [sqrt_three_sub_one_div_three_bounds.1]
  let R : ℝ := Real.sqrt (Δ * (u + Δ))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (mul_pos hΔ_pos (add_pos hu hΔ_pos))
  have hR_sq : R ^ 2 = Δ * (u + Δ) := Real.sq_sqrt (mul_nonneg hΔ_pos.le (add_pos hu hΔ_pos).le)
  have hratio_at_one : chirikovRatio 1 Δ < 1 := by
    have hden : 2 * Real.sqrt 2 * Real.sqrt (2 * (Δ * (u + Δ))) = 4 * R := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc 2 * Real.sqrt 2 * (Real.sqrt 2 * R) = 2 * (Real.sqrt 2 * Real.sqrt 2) * R := by ring
        _ = 4 * R := by rw [h2]; ring
    rw [chirikovRatio_apply, hω1,
      show Real.sqrt 3 + 1 * (Real.sqrt 3 + 2 * Δ - 2) = 2 * (u + Δ) by dsimp only [u]; ring,
      show 1 * Δ * (Real.sqrt 3 + 1 * (Real.sqrt 3 + 2 * Δ) - 2) = 2 * (Δ * (u + Δ)) by
        dsimp only [u]; ring,
      hden, show 2 * (u + Δ) / (4 * R) = (u + Δ) / (2 * R) by ring, div_lt_one (by positivity)]
    have hsq : (u + Δ) ^ 2 < (2 * R) ^ 2 := by
      rw [mul_pow, hR_sq]
      nlinarith [mul_pos (by linarith : 0 < u + Δ) (by dsimp only [u]; linarith : 0 < 3 * Δ - u)]
    nlinarith
  have hcont_ω : ContinuousAt coreOmega 1 := by
    rw [show coreOmega = fun b ↦ Real.sqrt (2 * (2 + b) / (1 + b)) from coreOmega_def]
    exact ContinuousAt.sqrt (by fun_prop (disch := norm_num))
  have hden_one : 2 * Real.sqrt 2 *
      Real.sqrt (1 * Δ * (coreOmega 1 + 1 * (coreOmega 1 + 2 * Δ) - 2)) ≠ 0 := by
    have hrad : 0 < 1 * Δ * (coreOmega 1 + 1 * (coreOmega 1 + 2 * Δ) - 2) := by
      rw [hω1]; nlinarith [show 0 < Real.sqrt 3 - 1 + Δ by linarith]
    exact (mul_pos (by positivity) (Real.sqrt_pos.mpr hrad)).ne'
  have hcont_ratio : ContinuousAt (fun b ↦ chirikovRatio b Δ) 1 := by
    rw [show (fun b ↦ chirikovRatio b Δ) = fun b ↦
        (coreOmega b + b * (coreOmega b + 2 * Δ - 2)) /
          (2 * Real.sqrt 2 *
            Real.sqrt (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2))) from
      funext fun b ↦ chirikovRatio_apply b Δ]
    exact (hcont_ω.add (continuousAt_id.mul
      ((hcont_ω.add continuousAt_const).sub continuousAt_const))).div
      (continuousAt_const.mul (ContinuousAt.sqrt ((continuousAt_id.mul continuousAt_const).mul
        ((hcont_ω.add (continuousAt_id.mul (hcont_ω.add continuousAt_const))).sub
          continuousAt_const)))) hden_one
  have hev_lt : ∀ᶠ b in 𝓝[<] (1 : ℝ), chirikovRatio b Δ < 1 :=
    (hcont_ratio.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (eventually_lt_nhds hratio_at_one)
  have hev_pos : ∀ᶠ b in 𝓝[<] (1 : ℝ), (0 : ℝ) < b :=
    (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))
  rcases ((hev_lt.and hev_pos).and self_mem_nhdsWithin).exists with ⟨b, ⟨hratio, hb0⟩, hb1⟩
  exact ⟨b, ⟨hb0, hb1⟩, hratio.le,
    fun h ↦ absurd (chirikovCriterion_iff b Δ |>.mp h).2.1 (not_lt_of_gt hb1),
    by rw [gaussianPsiEq_apply]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)⟩

end Papers.arxiv_2111_09843
