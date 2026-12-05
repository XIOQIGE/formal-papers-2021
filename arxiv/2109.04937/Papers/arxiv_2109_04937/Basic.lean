module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.SuperintegrabilityExt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Symplectic.Manifold.Opens

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Geometry.Manifold.DifferentialForm.Opens
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.RegularValue.Rank

/-!
# Shared Phase-Space, Octant, Angular-Momentum, and Complex-Bracket Foundations

Shared three-dimensional Euclidean configuration space `E3`, six-dimensional canonical phase space
`Phase3 = E3 × E3`, coordinate calculus helpers, octant preconnectedness (for convex and
exterior-ball domains), sign-reflection determinant transfer across octants, angular-momentum and
centrifugal angular-momentum observables (`J_i`, `K_{Ji}`), and complex-valued Poisson-bracket
constructors under standard Lean axioms.

## Main declarations

- **Spaces & coordinates**: `E3`, `Phase3`, `coord`, `coordCLM`, `e3`, `e3_inner_eq`,
  `norm_sq_eq_coords`, `hasFDerivAt_coord`, `hasFDerivAt_norm_sq_e3`, `hasFDerivAt_norm_e3`,
  `contDiffOn_norm_e3`.
- **Phase-space calculus & symplectic brackets**: `qProj`, `pProj`, `hasFDerivAt_qCoord`,
  `hasFDerivAt_pCoord`, `hasFDerivAt_qSq`, `hasFDerivAt_pSq`, `hasFDerivAt_qNormSq`,
  `hasFDerivAt_pNormSq`, `hasFDerivAt_const_div_qSq`, `hasFDerivAt_qNorm`,
  `hasFDerivAt_const_div_qNorm`, `contMDiff_on_open`, `stdSymplecticFormOn_poissonBracket_eq`,
  `wedgeOneForms_ne_zero_of_exists_det_ne_zero`.
- **Octants & sign reflections**: `octantPhaseSet`, `isOpen_octantPhaseSet`,
  `isPreconnected_octantPhaseSet_convex`, `isPreconnected_octantPhaseSet_exteriorBall`,
  `signCoord`, `signReflect`, `signReflect_fderiv_det_ne_zero`.
- **Angular momentum & centrifugal integrals**: `angMom`, `centrifugalAng`, `kj1`, `kj2`, `kj3`,
  `hasFDerivAt_centrifugalAng`, `contDiffOn_centrifugalAng`,
  `stdSymplecticForm_poissonBracket_kj1_add_kj2_kj3`.
- **Complex Poisson brackets**: `complexPoissonBracket`, `complexPoissonBracket_of_pair`,
  `complexPoissonBracket_mul_conj_zero`.
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### 1. Euclidean 3-Space and Phase Space -/

/-- Three-dimensional Euclidean configuration space `ℝ^3`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Six-dimensional canonical phase space `T^* ℝ^3 ≅ ℝ^3 × ℝ^3`. -/
abbrev Phase3 := E3 × E3

/-- The `i`-th Cartesian coordinate functional on `E3`. -/
def coord (i : Fin 3) (q : E3) : ℝ := q i

/-- Evaluation lemma for `coord`. -/
@[simp, grind =]
theorem coord_apply (i : Fin 3) (q : E3) : coord i q = q i := by rfl

/-- The `i`-th coordinate projection on `E3` as a continuous linear functional. -/
def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Evaluation lemma for `coordCLM`. -/
@[simp, grind =]
theorem coordCLM_apply (i : Fin 3) (q : E3) : coordCLM i q = q i := by rfl

/-- The Fréchet derivative of `coord i` is `coordCLM i`. -/
theorem hasFDerivAt_coord (i : Fin 3) (q : E3) :
    HasFDerivAt (coord i) (coordCLM i) q :=
  (coordCLM i).hasFDerivAt

/-- Each coordinate functional is real-analytic (`C^ω`) on `E3`. -/
theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ω (coord i) :=
  (coordCLM i).contDiff

/-- Each coordinate functional is real-analytic (`C^ω`) on any subset of `E3`. -/
theorem contDiffOn_coord (i : Fin 3) (s : Set E3) : ContDiffOn ℝ ω (coord i) s :=
  (contDiff_coord i).contDiffOn

/-- Expansion of the Euclidean inner product on `E3` in Cartesian coordinates. -/
theorem e3_inner_eq (u v : E3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- Expansion of the squared Euclidean norm on `E3` in Cartesian coordinates. -/
theorem norm_sq_eq_coords (q : E3) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The squared Euclidean norm is real-analytic (`C^ω`) on `E3`. -/
theorem contDiff_norm_sq_e3 : ContDiff ℝ ω (fun q : E3 ↦ ‖q‖ ^ 2) := by
  have h : (fun q : E3 ↦ ‖q‖ ^ 2) = fun q : E3 ↦ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 :=
    funext norm_sq_eq_coords
  rw [h]
  exact (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).add
    ((contDiff_coord 2).pow 2)

/-- The squared Euclidean norm is real-analytic (`C^ω`) on any subset of `E3`. -/
theorem contDiffOn_norm_sq_e3 (s : Set E3) : ContDiffOn ℝ ω (fun q : E3 ↦ ‖q‖ ^ 2) s :=
  contDiff_norm_sq_e3.contDiffOn

/-- The Fréchet derivative of `q ↦ ‖q‖^2` at `q` is `v ↦ ⟪2 • q, v⟫`. -/
theorem hasFDerivAt_norm_sq_e3 (q : E3) :
    HasFDerivAt (fun x : E3 ↦ ‖x‖ ^ 2) (innerSL ℝ ((2 : ℝ) • q)) q := by
  have h := (hasStrictFDerivAt_norm_sq q).hasFDerivAt
  convert h using 1
  ext v
  simp

/-- The Fréchet derivative of `q ↦ ‖q‖` at `q ≠ 0` is `v ↦ ⟪‖q‖⁻¹ • q, v⟫`. -/
theorem hasFDerivAt_norm_e3 {q : E3} (hq : q ≠ 0) :
    HasFDerivAt (fun x : E3 ↦ ‖x‖) (innerSL ℝ (‖q‖⁻¹ • q)) q := by
  have hr : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have h := (Real.hasDerivAt_sqrt (sq_pos_of_ne_zero hr).ne').comp_hasFDerivAt q
    (hasFDerivAt_norm_sq_e3 q)
  have hfun : (Real.sqrt ∘ fun x : E3 ↦ ‖x‖ ^ 2) = fun x : E3 ↦ ‖x‖ :=
    funext fun x ↦ Real.sqrt_sq (norm_nonneg x)
  rw [hfun, Real.sqrt_sq (norm_nonneg q)] at h
  convert h using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, conj_trivial]
  field_simp [hr]

/-- The Euclidean norm `q ↦ ‖q‖` is real-analytic (`C^ω`) on `E3 \ {0}`. -/
theorem contDiffOn_norm_e3_ne_zero :
    ContDiffOn ℝ ω (fun q : E3 ↦ ‖q‖) {q : E3 | q ≠ 0} :=
  (contDiffOn_id (E := E3)).norm ℝ fun _ hq ↦ hq

/-- The Euclidean norm `q ↦ ‖q‖` is real-analytic (`C^ω`) on any subset avoiding the origin. -/
theorem contDiffOn_norm_e3 {s : Set E3} (hs : ∀ q ∈ s, q ≠ 0) :
    ContDiffOn ℝ ω (fun q : E3 ↦ ‖q‖) s :=
  contDiffOn_norm_e3_ne_zero.mono hs

/-- The `i`-th standard basis vector of `E3`. -/
def e3 (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- Coordinate evaluation of `e3`. -/
@[simp, grind =]
theorem e3_apply (i j : Fin 3) : e3 i j = if j = i then 1 else 0 := by
  simp [e3, PiLp.single_apply]

/-- Inner product with `e3 i` on the left extracts the `i`-th coordinate. -/
@[simp]
theorem inner_e3_left (i : Fin 3) (q : E3) : ⟪e3 i, q⟫ = q i :=
  EuclideanSpace.inner_single_left i 1 q |>.trans (by simp)

/-- Inner product with `e3 i` on the right extracts the `i`-th coordinate. -/
@[simp]
theorem inner_e3_right (q : E3) (i : Fin 3) : ⟪q, e3 i⟫ = q i := by
  rw [real_inner_comm, inner_e3_left]

/-- The standard basis `(e3 0, e3 1, e3 2)` is orthonormal. -/
theorem orthonormal_e3 : Orthonormal ℝ e3 :=
  EuclideanSpace.orthonormal_single

/-- Any two distinct standard basis vectors form an orthonormal pair. -/
theorem orthonormal_pair_e3 {i j : Fin 3} (hij : i ≠ j) : Orthonormal ℝ ![e3 i, e3 j] := by
  rw [orthonormal_iff_ite]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [hij, hij.symm, e3, EuclideanSpace.inner_single_left]

/-- Squared Euclidean norm expressed via inner products with `e3`. -/
theorem norm_sq_eq_sum_inner_e3 (q : E3) :
    ‖q‖ ^ 2 = ⟪q, e3 0⟫ ^ 2 + ⟪q, e3 1⟫ ^ 2 + ⟪q, e3 2⟫ ^ 2 := by
  simp [norm_sq_eq_coords]

/-! ### 2. Phase-Space Calculus and Standard Symplectic Bracket Helpers -/

/-- Position coordinate projection `(q, p) ↦ q i` as a continuous linear map on `Phase3`. -/
def qProj (i : Fin 3) : Phase3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ E3 E3)

/-- Evaluation lemma for `qProj`. -/
@[simp, grind =]
theorem qProj_apply (i : Fin 3) (z : Phase3) : qProj i z = z.1 i := by rfl

/-- Momentum coordinate projection `(q, p) ↦ p i` as a continuous linear map on `Phase3`. -/
def pProj (i : Fin 3) : Phase3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ E3 E3)

/-- Evaluation lemma for `pProj`. -/
@[simp, grind =]
theorem pProj_apply (i : Fin 3) (z : Phase3) : pProj i z = z.2 i := by rfl

/-- Fréchet derivative of `(q, p) ↦ q i` in coprod-gradient form. -/
theorem hasFDerivAt_qCoord (i : Fin 3) (z : Phase3) :
    HasFDerivAt (fun y : Phase3 ↦ y.1 i) ((innerSL ℝ (e3 i)).coprod 0) z := by
  refine (qProj i).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp

/-- Fréchet derivative of `(q, p) ↦ p i` in coprod-gradient form. -/
theorem hasFDerivAt_pCoord (i : Fin 3) (z : Phase3) :
    HasFDerivAt (fun y : Phase3 ↦ y.2 i)
      ((innerSL ℝ (0 : E3)).coprod (innerSL ℝ (e3 i))) z := by
  refine (pProj i).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp

/-- Fréchet derivative of `(q, p) ↦ (q i)^2`. -/
theorem hasFDerivAt_qSq (i : Fin 3) (z : Phase3) :
    HasFDerivAt (fun y : Phase3 ↦ y.1 i ^ 2)
      ((innerSL ℝ ((2 * z.1 i) • e3 i)).coprod 0) z := by
  refine ((hasFDerivAt_qCoord i z).pow 2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, zero_apply,
    add_zero, smul_eq_mul, inner_smul_left, inner_e3_left, conj_trivial]
  ring

/-- Fréchet derivative of `(q, p) ↦ (p i)^2`. -/
theorem hasFDerivAt_pSq (i : Fin 3) (z : Phase3) :
    HasFDerivAt (fun y : Phase3 ↦ y.2 i ^ 2)
      ((innerSL ℝ (0 : E3)).coprod (innerSL ℝ ((2 * z.2 i) • e3 i))) z := by
  refine ((hasFDerivAt_pCoord i z).pow 2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left,
    zero_add, smul_eq_mul, inner_smul_left, inner_e3_left, conj_trivial]
  ring

/-- Fréchet derivative of `(q, p) ↦ ‖q‖^2`. -/
theorem hasFDerivAt_qNormSq (z : Phase3) :
    HasFDerivAt (fun y : Phase3 ↦ ‖y.1‖ ^ 2)
      ((innerSL ℝ ((2 : ℝ) • z.1)).coprod (innerSL ℝ (0 : E3))) z := by
  have h := (hasFDerivAt_norm_sq_e3 z.1).comp z (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp

/-- Fréchet derivative of `(q, p) ↦ ‖p‖^2`. -/
theorem hasFDerivAt_pNormSq (z : Phase3) :
    HasFDerivAt (fun y : Phase3 ↦ ‖y.2‖ ^ 2)
      ((innerSL ℝ (0 : E3)).coprod (innerSL ℝ ((2 : ℝ) • z.2))) z := by
  have h := (hasFDerivAt_norm_sq_e3 z.2).comp z (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp

/-- Fréchet derivative of `(q, p) ↦ c / (q i)^2` when `q i ≠ 0`. -/
theorem hasFDerivAt_const_div_qSq (c : ℝ) (i : Fin 3) {z : Phase3} (hz : z.1 i ≠ 0) :
    HasFDerivAt (fun y : Phase3 ↦ c / y.1 i ^ 2)
      ((innerSL ℝ ((-2 * c / z.1 i ^ 3) • e3 i)).coprod (innerSL ℝ (0 : E3))) z := by
  have hsq : z.1 i ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hinv : HasFDerivAt (fun y : Phase3 ↦ (y.1 i ^ 2)⁻¹)
      ((-(z.1 i ^ 2) ^ 2)⁻¹ • ((innerSL ℝ ((2 * z.1 i) • e3 i)).coprod 0)) z := by
    have h := (hasDerivAt_inv hsq).comp_hasFDerivAt z (hasFDerivAt_qSq i z)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, zero_apply,
      add_zero, smul_eq_mul, inner_smul_left, inner_e3_left, conj_trivial]
    field_simp [hz]
  have hdiv : (fun y : Phase3 ↦ c / y.1 i ^ 2) = fun y : Phase3 ↦ c * (y.1 i ^ 2)⁻¹ := by
    ext y; rw [div_eq_mul_inv]
  rw [hdiv]
  refine (hinv.const_mul c).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, zero_apply,
    inner_zero_left, add_zero, smul_eq_mul, inner_smul_left, inner_e3_left, conj_trivial]
  field_simp [hz]

/-- Fréchet derivative of `(q, p) ↦ ‖q‖` when `q ≠ 0`. -/
theorem hasFDerivAt_qNorm {z : Phase3} (hz : z.1 ≠ 0) :
    HasFDerivAt (fun y : Phase3 ↦ ‖y.1‖)
      ((innerSL ℝ (‖z.1‖⁻¹ • z.1)).coprod (innerSL ℝ (0 : E3))) z := by
  have h := (hasFDerivAt_norm_e3 hz).comp z (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp

/-- Fréchet derivative of `(q, p) ↦ c / ‖q‖` when `q ≠ 0`. -/
theorem hasFDerivAt_const_div_qNorm (c : ℝ) {z : Phase3} (hz : z.1 ≠ 0) :
    HasFDerivAt (fun y : Phase3 ↦ c / ‖y.1‖)
      ((innerSL ℝ ((-c / ‖z.1‖ ^ 3) • z.1)).coprod (innerSL ℝ (0 : E3))) z := by
  have hr : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hinv := (hasDerivAt_inv hr).comp_hasFDerivAt z (hasFDerivAt_qNorm hz)
  have hdiv : (fun y : Phase3 ↦ c / ‖y.1‖) = fun y : Phase3 ↦ c * ‖y.1‖⁻¹ := by
    ext y; rw [div_eq_mul_inv]
  rw [hdiv]
  refine (hinv.const_mul c).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_left,
    add_zero, smul_eq_mul, inner_smul_left, conj_trivial]
  field_simp [hr]

/-- Any real-analytic function on an open subset `Ω ⊆ Phase3` restricts to a smooth manifold map
on `Ω`. -/
theorem contMDiff_on_open {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ω : TopologicalSpace.Opens Phase3} {F : Phase3 → Y} (hF : ContDiffOn ℝ ω F Ω) :
    ContMDiff 𝓘(ℝ, Phase3) 𝓘(ℝ, Y) ∞ (fun z : Ω ↦ F z.1) := by
  intro z
  have hcd : ContDiffAt ℝ ∞ F z.1 :=
    (hF.of_le le_top).contDiffAt (Ω.isOpen.mem_nhds z.2)
  exact hcd.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt

/-- The Poisson bracket for `stdSymplecticFormOn E3 Ω` on restrictions of ambient differentiable
functions agrees with the ambient standard Poisson bracket on `Phase3`. -/
theorem stdSymplecticFormOn_poissonBracket_eq {Ω : TopologicalSpace.Opens Phase3}
    {F G : Phase3 → ℝ} {z : Ω} (hF : DifferentiableAt ℝ F z.1) (hG : DifferentiableAt ℝ G z.1) :
    (Dynamics.stdSymplecticFormOn E3 Ω).poissonBracket
        (Set.domRestrict Ω F) (Set.domRestrict Ω G) z =
      (TauCeti.stdSymplecticForm (V := E3)).poissonBracket F G z.1 := by
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℝ, Phase3) 𝓘(ℝ, Phase3) (Subtype.val : Ω → Phase3) z) := by
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) z).surjective
  have hcomp := (Dynamics.isNondegenerate_stdSymplecticFormOn E3 Ω).poissonBracket_comp
    (TauCeti.SymplecticForm.isNondegenerate_constSmooth (TauCeti.stdSymplecticForm (V := E3)))
    contMDiff_subtype_val (Dynamics.stdSymplecticFormOn_def E3 Ω).symm hsurj
    hF.mdifferentiableAt hG.mdifferentiableAt
  change (Dynamics.stdSymplecticFormOn E3 Ω).poissonBracket
      (F ∘ Subtype.val) (G ∘ Subtype.val) z = _
  rw [hcomp, TauCeti.SymplecticForm.poissonBracket_constSmooth]

/-- If the Jacobian matrix `(fderiv ℝ F₀ z₀ (w j) i)` is invertible at some `z₀ ∈ Ω`, then the
exterior wedge product of the differentials of `F₀|_Ω` is nonzero at `z₀`. -/
theorem wedgeOneForms_ne_zero_of_exists_det_ne_zero {k : ℕ}
    {Ω : TopologicalSpace.Opens Phase3} {F₀ : Phase3 → Fin k → ℝ}
    (z₀ : Ω) (w : Fin k → Phase3)
    (hF₀ : DifferentiableAt ℝ F₀ z₀.1)
    (hdet : Matrix.det (fun i j : Fin k ↦ fderiv ℝ F₀ z₀.1 (w j) i) ≠ 0) :
    Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := Ω) k
      (fun i ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun z : Ω ↦ F₀ z.1 i))) z₀ ≠ 0 := by
  have hmd : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin k → ℝ) (fun z : Ω ↦ F₀ z.1) z₀ :=
    hF₀.mdifferentiableAt.comp z₀ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  rw [← Dynamics.isRegularPoint_iff_wedgeOneForms_ne_zero hmd, TauCeti.isRegularPoint_iff]
  have hcomp : (mfderiv 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin k → ℝ) (fun z : Ω ↦ F₀ z.1) z₀ :
      TangentSpace 𝓘(ℝ, Phase3) z₀ → Fin k → ℝ) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F₀ z₀.1)).symm ∘
        (fderiv ℝ F₀ z₀.1) ∘ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) z₀) := by
    ext v
    have hfun : (fun z : Ω ↦ F₀ z.1) = F₀ ∘ Subtype.val := rfl
    rw [hfun, mfderiv_comp z₀ hF₀.mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
      TauCeti.Manifold.mfderiv_subtype_val, mfderiv_eq_fderiv]
    rfl
  rw [hcomp]
  refine (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F₀ z₀.1)).symm.surjective.comp ?_
  refine Function.Surjective.comp ?_
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) z₀).surjective
  intro y
  let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j ↦ fderiv ℝ F₀ z₀.1 (w j) i
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  let c : Fin k → ℝ := A⁻¹.mulVec y
  refine ⟨∑ j : Fin k, c j • w j, ?_⟩
  ext i
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  have hmul : A.mulVec c = y := by
    simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]
  have hi := congrFun hmul i
  simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hi

/-! ### 3. Octant Covering, Preconnectedness, and Sign Reflections -/

/-- The phase-space subset of `Phase3` where the position `q` lies in the strict octant
determined by `ε : Fin 3 → Bool` and satisfies the configuration predicate `P q`. -/
def octantPhaseSet (ε : Fin 3 → Bool) (P : E3 → Prop) : Set Phase3 :=
  {qp : Phase3 | (∀ i : Fin 3, if ε i then 0 < qp.1 i else qp.1 i < 0) ∧ P qp.1}

/-- Membership characterization for `octantPhaseSet`. -/
@[simp, grind =]
theorem mem_octantPhaseSet_iff {ε : Fin 3 → Bool} {P : E3 → Prop} {qp : Phase3} :
    qp ∈ octantPhaseSet ε P ↔
      (∀ i : Fin 3, if ε i then 0 < qp.1 i else qp.1 i < 0) ∧ P qp.1 := by
  rfl

/-- Every phase-space point with nonzero position coordinates and satisfying `P` belongs to
`octantPhaseSet` for its sign pattern. -/
theorem exists_octantPhaseSet_of_ne_zero {P : E3 → Prop} {qp : Phase3}
    (hq : ∀ i : Fin 3, qp.1 i ≠ 0) (hP : P qp.1) :
    ∃ ε : Fin 3 → Bool, qp ∈ octantPhaseSet ε P := by
  refine ⟨fun i ↦ decide (0 < qp.1 i), fun i ↦ ?_, hP⟩
  by_cases hi : 0 < qp.1 i
  · simp [hi]
  · simp [hi, lt_of_le_of_ne (not_lt.mp hi) (hq i)]

/-- The union of `octantPhaseSet ε P` over all 8 octants equals the phase-space domain with
nonzero position coordinates and `P q`. -/
theorem iUnion_octantPhaseSet (P : E3 → Prop) :
    (⋃ ε : Fin 3 → Bool, octantPhaseSet ε P) =
      {qp : Phase3 | (∀ i : Fin 3, qp.1 i ≠ 0) ∧ P qp.1} := by
  ext qp
  simp only [Set.mem_iUnion, mem_octantPhaseSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ε, hε, hP⟩
    refine ⟨fun i ↦ ?_, hP⟩
    have hi := hε i
    cases h : ε i <;> simp [h] at hi <;> linarith
  · rintro ⟨hq, hP⟩
    exact exists_octantPhaseSet_of_ne_zero hq hP

/-- If `{q | P q}` is open in `E3`, then `octantPhaseSet ε P` is open in `Phase3`. -/
theorem isOpen_octantPhaseSet (ε : Fin 3 → Bool) {P : E3 → Prop}
    (hP : IsOpen {q : E3 | P q}) :
    IsOpen (octantPhaseSet ε P) := by
  have hoct : IsOpen {q : E3 | ∀ i : Fin 3, if ε i then 0 < q i else q i < 0} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    cases h : ε i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact isOpen_Iio.preimage (coordCLM i).continuous
    · simp only [↓reduceIte]
      exact isOpen_Ioi.preimage (coordCLM i).continuous
  exact (hoct.inter hP).preimage continuous_fst

/-- If `{q | P q}` is convex in `E3`, then `octantPhaseSet ε P` is preconnected. -/
theorem isPreconnected_octantPhaseSet_convex (ε : Fin 3 → Bool) {P : E3 → Prop}
    (hP : Convex ℝ {q : E3 | P q}) :
    IsPreconnected (octantPhaseSet ε P) := by
  have hoct : Convex ℝ {q : E3 | ∀ i : Fin 3, if ε i then 0 < q i else q i < 0} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab i
    have h₁ := hq₁ i
    have h₂ := hq₂ i
    cases h : ε i
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
      exact convex_Iio (0 : ℝ) h₁ h₂ ha hb hab
    · simp only [h, ↓reduceIte] at h₁ h₂ ⊢
      exact convex_Ioi (0 : ℝ) h₁ h₂ ha hb hab
  have hprod : octantPhaseSet ε P =
      ({q : E3 | ∀ i : Fin 3, if ε i then 0 < q i else q i < 0} ∩ {q : E3 | P q}) ×ˢ
        Set.univ := by
    ext qp
    simp [octantPhaseSet]
  rw [hprod]
  exact (hoct.inter hP).isPreconnected.prod isPreconnected_univ

private theorem mem_strictOctant_smul_pos {ε : Fin 3 → Bool} {q : E3}
    (hq : ∀ i : Fin 3, if ε i then 0 < q i else q i < 0) {c : ℝ} (hc : 0 < c) (i : Fin 3) :
    if ε i then 0 < (c • q) i else (c • q) i < 0 := by
  have hi := hq i
  cases h : ε i
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hi ⊢; exact mul_neg_of_pos_of_neg hc hi
  · simp only [h, ↓reduceIte] at hi ⊢; exact mul_pos hc hi

private theorem strictOctant_ne_zero {ε : Fin 3 → Bool} {q : E3}
    (hq : ∀ i : Fin 3, if ε i then 0 < q i else q i < 0) : q ≠ 0 := by
  intro h0
  have h := hq 0
  rw [h0] at h
  cases hε : ε 0 <;> simp [hε] at h

private theorem strictOctant_inner_pos {ε : Fin 3 → Bool} {q₁ q₂ : E3}
    (hq₁ : ∀ i : Fin 3, if ε i then 0 < q₁ i else q₁ i < 0)
    (hq₂ : ∀ i : Fin 3, if ε i then 0 < q₂ i else q₂ i < 0) :
    0 < ⟪q₁, q₂⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  have hterm (i : Fin 3) : 0 < q₁ i * q₂ i := by
    have h₁ := hq₁ i
    have h₂ := hq₂ i
    cases h : ε i
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at h₁ h₂; exact mul_pos_of_neg_of_neg h₁ h₂
    · simp only [h, ↓reduceIte] at h₁ h₂; exact mul_pos h₁ h₂
  have h0 := hterm 0
  have h1 := hterm 1
  have h2 := hterm 2
  simp only [RCLike.inner_apply, conj_trivial]
  linarith

private theorem joinedIn_octantPhaseSet_radial {ε : Fin 3 → Bool} {κ : ℝ}
    {q p : E3} (hq_oct : ∀ i : Fin 3, if ε i then 0 < q i else q i < 0)
    (hq_norm : κ < ‖q‖) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    JoinedIn (octantPhaseSet ε (fun z ↦ κ < ‖z‖)) (a • q, p) (b • q, p) := by
  refine ⟨⟨⟨fun t : unitInterval ↦ (((1 - (t : ℝ)) * a + (t : ℝ) * b) • q, p), by fun_prop⟩,
    Prod.ext (by simp) rfl, Prod.ext (by simp) rfl⟩, fun t ↦ ?_⟩
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hc1 : 1 ≤ (1 - (t : ℝ)) * a + (t : ℝ) * b := by nlinarith
  have hcpos : 0 < (1 - (t : ℝ)) * a + (t : ℝ) * b := by linarith
  refine ⟨mem_strictOctant_smul_pos hq_oct hcpos, ?_⟩
  change κ < ‖((1 - (t : ℝ)) * a + (t : ℝ) * b) • q‖
  rw [norm_smul, Real.norm_of_nonneg hcpos.le]
  nlinarith [norm_nonneg q]

private theorem joinedIn_octantPhaseSet_exteriorBall {ε : Fin 3 → Bool} {κ : ℝ}
    {x y : Phase3}
    (hxS : x ∈ octantPhaseSet ε (fun q ↦ κ < ‖q‖))
    (hyS : y ∈ octantPhaseSet ε (fun q ↦ κ < ‖q‖)) :
    JoinedIn (octantPhaseSet ε (fun q ↦ κ < ‖q‖)) x y := by
  obtain ⟨hx_oct, hx_norm⟩ := mem_octantPhaseSet_iff.mp hxS
  obtain ⟨hy_oct, hy_norm⟩ := mem_octantPhaseSet_iff.mp hyS
  have hq₁_pos : 0 < ‖x.1‖ := norm_pos_iff.mpr (strictOctant_ne_zero hx_oct)
  have hq₂_pos : 0 < ‖y.1‖ := norm_pos_iff.mpr (strictOctant_ne_zero hy_oct)
  set R : ℝ := max (max ‖x.1‖ ‖y.1‖) (Real.sqrt 2 * max κ 0 + 1)
  have hR_pos : 0 < R := by positivity
  have hRx : 1 ≤ R / ‖x.1‖ := (one_le_div hq₁_pos).mpr ((le_max_left _ _).trans (le_max_left _ _))
  have hRy : 1 ≤ R / ‖y.1‖ := (one_le_div hq₂_pos).mpr ((le_max_right _ _).trans (le_max_left _ _))
  have hRκ : Real.sqrt 2 * max κ 0 < R := by
    linarith [le_max_right (max ‖x.1‖ ‖y.1‖) (Real.sqrt 2 * max κ 0 + 1)]
  set u₁ : E3 := (R / ‖x.1‖) • x.1
  set u₂ : E3 := (R / ‖y.1‖) • y.1
  have hu₁_oct := mem_strictOctant_smul_pos hx_oct (div_pos hR_pos hq₁_pos)
  have hu₂_oct := mem_strictOctant_smul_pos hy_oct (div_pos hR_pos hq₂_pos)
  have hu₁_norm : ‖u₁‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hR_pos hq₁_pos).le, div_mul_cancel₀ _ hq₁_pos.ne']
  have hu₂_norm : ‖u₂‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hR_pos hq₂_pos).le, div_mul_cancel₀ _ hq₂_pos.ne']
  have hj₁ : JoinedIn (octantPhaseSet ε (fun q ↦ κ < ‖q‖)) x (u₁, x.2) := by
    simpa [u₁] using joinedIn_octantPhaseSet_radial hx_oct hx_norm le_rfl hRx
  have hj₂ : JoinedIn (octantPhaseSet ε (fun q ↦ κ < ‖q‖)) (u₁, x.2) (u₂, y.2) := by
    refine ⟨⟨⟨fun t : unitInterval ↦
      ((1 - (t : ℝ)) • u₁ + (t : ℝ) • u₂, (1 - (t : ℝ)) • x.2 + (t : ℝ) • y.2),
      by fun_prop⟩, Prod.ext (by simp) (by simp), Prod.ext (by simp) (by simp)⟩, fun t ↦ ?_⟩
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hoct : ∀ i : Fin 3, if ε i then 0 < ((1 - (t : ℝ)) • u₁ + (t : ℝ) • u₂) i else
        ((1 - (t : ℝ)) • u₁ + (t : ℝ) • u₂) i < 0 := by
      intro i
      have h₁ := hu₁_oct i
      have h₂ := hu₂_oct i
      cases h : ε i
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
        exact convex_Iio (0 : ℝ) h₁ h₂ (sub_nonneg.mpr ht1) ht0 (by ring)
      · simp only [h, ↓reduceIte] at h₁ h₂ ⊢
        exact convex_Ioi (0 : ℝ) h₁ h₂ (sub_nonneg.mpr ht1) ht0 (by ring)
    have hinner_pos : 0 < ⟪u₁, u₂⟫ := strictOctant_inner_pos hu₁_oct hu₂_oct
    have hsq : R ^ 2 / 2 ≤ ‖(1 - (t : ℝ)) • u₁ + (t : ℝ) • u₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul _ u₁, norm_smul _ u₂,
        Real.norm_of_nonneg (sub_nonneg.mpr ht1), Real.norm_of_nonneg ht0,
        hu₁_norm, hu₂_norm, inner_smul_left, inner_smul_right, conj_trivial]
      have hcross : 0 ≤ (1 - (t : ℝ)) * ((t : ℝ) * ⟪u₁, u₂⟫) :=
        mul_nonneg (sub_nonneg.mpr ht1) (mul_nonneg ht0 hinner_pos.le)
      have hquad : (1 : ℝ) / 2 ≤ (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
      nlinarith [sq_nonneg R]
    refine ⟨hoct, ?_⟩
    change κ < ‖(1 - (t : ℝ)) • u₁ + (t : ℝ) • u₂‖
    by_cases hκ : κ ≤ 0
    · have hpos : 0 < ‖(1 - (t : ℝ)) • u₁ + (t : ℝ) • u₂‖ := by
        by_contra hle
        rw [not_lt, norm_le_zero_iff] at hle
        rw [hle, norm_zero] at hsq
        nlinarith [sq_pos_of_pos hR_pos]
      linarith
    · push Not at hκ
      rw [max_eq_left hκ.le] at hRκ
      have hκsq : κ ^ 2 < R ^ 2 / 2 := by
        have h1 := sq_lt_sq' (by nlinarith [Real.sqrt_nonneg 2]) hRκ
        rw [mul_pow, Real.sq_sqrt (by norm_num)] at h1
        linarith
      nlinarith [norm_nonneg ((1 - (t : ℝ)) • u₁ + (t : ℝ) • u₂)]
  have hj₃ : JoinedIn (octantPhaseSet ε (fun q ↦ κ < ‖q‖)) (u₂, y.2) y := by
    simpa [u₂] using joinedIn_octantPhaseSet_radial hy_oct hy_norm hRy le_rfl
  exact (hj₁.trans hj₂).trans hj₃

/-- For any `κ : ℝ`, the exterior-ball phase-space octant `octantPhaseSet ε (fun q ↦ κ < ‖q‖)`
is preconnected. -/
theorem isPreconnected_octantPhaseSet_exteriorBall (ε : Fin 3 → Bool) (κ : ℝ) :
    IsPreconnected (octantPhaseSet ε (fun q ↦ κ < ‖q‖)) := by
  set S := octantPhaseSet ε (fun q ↦ κ < ‖q‖)
  rcases Set.eq_empty_or_nonempty S with hS | ⟨x₀, hx₀⟩
  · rw [hS]
    exact isPreconnected_empty
  · exact (IsPathConnected.isConnected ⟨x₀, hx₀, fun y hy ↦
      joinedIn_octantPhaseSet_exteriorBall hx₀ hy⟩).isPreconnected

/-- Variant of `isPreconnected_octantPhaseSet_exteriorBall` for any predicate `P` equivalent to
`κ < ‖q‖`. -/
theorem isPreconnected_octantPhaseSet_of_iff_exteriorBall (ε : Fin 3 → Bool) {P : E3 → Prop}
    (κ : ℝ) (hP : ∀ q : E3, P q ↔ κ < ‖q‖) :
    IsPreconnected (octantPhaseSet ε P) := by
  have heq : octantPhaseSet ε P = octantPhaseSet ε (fun q ↦ κ < ‖q‖) := by
    ext qp
    simp [octantPhaseSet, hP]
  rw [heq]
  exact isPreconnected_octantPhaseSet_exteriorBall ε κ

/-- Sign factor `±1` associated with a Boolean coordinate pattern `b : Fin 3 → Bool`. -/
def signCoord (b : Fin 3 → Bool) (i : Fin 3) : ℝ :=
  if b i then 1 else -1

/-- Evaluation of `signCoord` squared. -/
@[simp]
theorem signCoord_sq (b : Fin 3 → Bool) (i : Fin 3) : signCoord b i ^ 2 = 1 := by
  unfold signCoord; cases b i <;> norm_num

/-- `signCoord` is nonzero. -/
theorem signCoord_ne_zero (b : Fin 3 → Bool) (i : Fin 3) : signCoord b i ≠ 0 := by
  unfold signCoord; cases b i <;> norm_num

/-- Symplectic sign-reflection linear map `(q_i, p_i) ↦ (±q_i, ±p_i)` on `Phase3`. -/
def signReflect (b : Fin 3 → Bool) : Phase3 →L[ℝ] Phase3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (WithLp.toLp 2 (fun i ↦ signCoord b i * z.1 i),
        WithLp.toLp 2 (fun i ↦ signCoord b i * z.2 i))
      map_add' := fun x y ↦ Prod.ext
        (by ext i; simp [mul_add]) (by ext i; simp [mul_add])
      map_smul' := fun c x ↦ Prod.ext
        (by ext i; simp; ring) (by ext i; simp; ring) }

/-- Position component of `signReflect`. -/
@[simp]
theorem signReflect_fst (b : Fin 3 → Bool) (z : Phase3) (i : Fin 3) :
    (signReflect b z).1 i = signCoord b i * z.1 i := by rfl

/-- Momentum component of `signReflect`. -/
@[simp]
theorem signReflect_snd (b : Fin 3 → Bool) (z : Phase3) (i : Fin 3) :
    (signReflect b z).2 i = signCoord b i * z.2 i := by rfl

/-- `signReflect` preserves the Euclidean position norm squared. -/
theorem signReflect_norm_sq_fst (b : Fin 3 → Bool) (z : Phase3) :
    ‖(signReflect b z).1‖ ^ 2 = ‖z.1‖ ^ 2 := by
  rw [norm_sq_eq_coords, norm_sq_eq_coords]
  simp [mul_pow]

/-- `signReflect` preserves the Euclidean position norm. -/
@[simp]
theorem signReflect_norm_fst (b : Fin 3 → Bool) (z : Phase3) :
    ‖(signReflect b z).1‖ = ‖z.1‖ := by
  have h := signReflect_norm_sq_fst b z
  nlinarith [norm_nonneg (signReflect b z).1, norm_nonneg z.1]

/-- `signReflect` preserves the Euclidean momentum norm squared. -/
@[simp]
theorem signReflect_norm_sq_snd (b : Fin 3 → Bool) (z : Phase3) :
    ‖(signReflect b z).2‖ ^ 2 = ‖z.2‖ ^ 2 := by
  rw [norm_sq_eq_coords, norm_sq_eq_coords]
  simp [mul_pow]

/-- `signReflect` preserves the inner product `⟪q, p⟫`. -/
@[simp]
theorem signReflect_inner_fst_snd (b : Fin 3 → Bool) (z : Phase3) :
    ⟪(signReflect b z).1, (signReflect b z).2⟫ = ⟪z.1, z.2⟫ := by
  rw [e3_inner_eq, e3_inner_eq]
  simp only [signReflect_fst, signReflect_snd]
  have h0 := signCoord_sq b 0
  have h1 := signCoord_sq b 1
  have h2 := signCoord_sq b 2
  calc
    signCoord b 0 * z.1 0 * (signCoord b 0 * z.2 0) +
        signCoord b 1 * z.1 1 * (signCoord b 1 * z.2 1) +
        signCoord b 2 * z.1 2 * (signCoord b 2 * z.2 2)
      = signCoord b 0 ^ 2 * (z.1 0 * z.2 0) +
          signCoord b 1 ^ 2 * (z.1 1 * z.2 1) +
          signCoord b 2 ^ 2 * (z.1 2 * z.2 2) := by ring
    _ = z.1 0 * z.2 0 + z.1 1 * z.2 1 + z.1 2 * z.2 2 := by rw [h0, h1, h2]; ring

/-- Action of `signReflect` on a position basis vector `(e3 i, 0)`. -/
theorem signReflect_fst_e3 (b : Fin 3 → Bool) (i : Fin 3) :
    ((e3 i, (0 : E3)) : Phase3) = signCoord b i • signReflect b (e3 i, 0) := by
  refine Prod.ext ?_ (by ext j; simp)
  ext j
  change e3 i j = signCoord b i * (signCoord b j * e3 i j)
  by_cases h : j = i
  · subst h; simp [e3_apply, ← sq]
  · simp [e3_apply, h]

/-- Action of `signReflect` on a momentum basis vector `(0, e3 i)`. -/
theorem signReflect_snd_e3 (b : Fin 3 → Bool) (i : Fin 3) :
    (((0 : E3), e3 i) : Phase3) = signCoord b i • signReflect b (0, e3 i) := by
  refine Prod.ext (by ext j; simp) ?_
  ext j
  change e3 i j = signCoord b i * (signCoord b j * e3 i j)
  by_cases h : j = i
  · subst h; simp [e3_apply, ← sq]
  · simp [e3_apply, h]

/-- `signReflect b` maps a point in the positive octant into octant `b`, provided `P` is invariant
under `signReflect b`. -/
theorem signReflect_mem_octantPhaseSet {P : E3 → Prop} (b : Fin 3 → Bool) {z : Phase3}
    (hz : z ∈ octantPhaseSet (fun _ ↦ true) P)
    (hP : P (signReflect b z).1) :
    signReflect b z ∈ octantPhaseSet b P := by
  refine ⟨fun i ↦ ?_, hP⟩
  have hi : 0 < z.1 i := by simpa using hz.1 i
  simp only [signReflect_fst, signCoord]
  cases h : b i
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [↓reduceIte]; linarith

/-- Determinant scaling identity under row and column multipliers `r i * c j * B i j`. -/
theorem det_mul_row_col {k : ℕ} (r c : Fin k → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    (Matrix.of fun i j ↦ r i * c j * B i j).det =
      (∏ i : Fin k, r i) * (∏ j : Fin k, c j) * B.det := by
  have h1 : (Matrix.of fun i j ↦ r i * c j * B i j) =
      Matrix.diagonal r * B * Matrix.diagonal c := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal]
    ring
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  ring

/-- Transfers Jacobian determinant nonvanishing from a positive-octant point `zt` to every octant
`b : Fin 3 → Bool` when `F₀` transforms covariantly (`F₀ (signReflect b z) r = rScale b r * F₀ z r`)
and each test vector `w col` is a nonzero scalar multiple of `signReflect b (w col)`. -/
theorem signReflect_fderiv_det_ne_zero {k : ℕ} {Ω : TopologicalSpace.Opens Phase3}
    {P : E3 → Prop} (F₀ : Phase3 → Fin k → ℝ)
    (hF₀_cd : ContDiffOn ℝ ω F₀ Ω)
    (hoct_sub : ∀ b, octantPhaseSet b P ⊆ Ω)
    (hP_inv : ∀ b z, z ∈ octantPhaseSet (fun _ ↦ true) P → P (signReflect b z).1)
    (rScale : (Fin 3 → Bool) → Fin k → ℝ)
    (hr_ne : ∀ b r, rScale b r ≠ 0)
    (hF₀_cov : ∀ b z r, F₀ (signReflect b z) r = rScale b r * F₀ z r)
    (w : Fin k → Phase3) (wScale : (Fin 3 → Bool) → Fin k → ℝ)
    (hw_eq : ∀ b col, w col = wScale b col • signReflect b (w col))
    (hw_ne : ∀ b col, wScale b col ≠ 0)
    {zt : Phase3} (hzt : zt ∈ octantPhaseSet (fun _ ↦ true) P)
    (hdet : Matrix.det (fun r col ↦ fderiv ℝ F₀ zt (w col) r) ≠ 0) :
    ∀ b : Fin 3 → Bool, ∃ z ∈ octantPhaseSet b P,
      Matrix.det (fun r col ↦ fderiv ℝ F₀ z (w col) r) ≠ 0 := by
  intro b
  have hzb_oct : signReflect b zt ∈ octantPhaseSet b P :=
    signReflect_mem_octantPhaseSet b hzt (hP_inv b zt hzt)
  refine ⟨signReflect b zt, hzb_oct, ?_⟩
  have hzb_Ω : signReflect b zt ∈ Ω := hoct_sub b hzb_oct
  have hzt_Ω : zt ∈ Ω := hoct_sub (fun _ ↦ true) hzt
  have hF₀_inf : ContDiffOn ℝ ∞ F₀ Ω := hF₀_cd.of_le le_top
  have hdiff_b : DifferentiableAt ℝ F₀ (signReflect b zt) :=
    (hF₀_inf.contDiffAt (Ω.isOpen.mem_nhds hzb_Ω)).differentiableAt (by simp)
  have hdiff_t : DifferentiableAt ℝ F₀ zt :=
    (hF₀_inf.contDiffAt (Ω.isOpen.mem_nhds hzt_Ω)).differentiableAt (by simp)
  let Rlin : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v r ↦ rScale b r * v r
        map_add' := fun u v ↦ by ext r; simp [mul_add]
        map_smul' := fun c u ↦ by ext r; simp; ring }
  have hcomp_eq : F₀ ∘ (signReflect b) = Rlin ∘ F₀ := by
    ext z r; exact hF₀_cov b z r
  have hchain : (fderiv ℝ F₀ (signReflect b zt)).comp (signReflect b) =
      Rlin.comp (fderiv ℝ F₀ zt) := by
    have h1 := hdiff_b.hasFDerivAt.comp zt (signReflect b).hasFDerivAt
    have h2 := Rlin.hasFDerivAt.comp zt hdiff_t.hasFDerivAt
    rw [hcomp_eq] at h1
    exact h1.unique h2
  have hentry : ∀ r col : Fin k,
      fderiv ℝ F₀ (signReflect b zt) (w col) r =
        rScale b r * wScale b col * fderiv ℝ F₀ zt (w col) r := by
    intro r col
    conv_lhs => rw [hw_eq b col]
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have hpt : fderiv ℝ F₀ (signReflect b zt) (signReflect b (w col)) r =
        rScale b r * fderiv ℝ F₀ zt (w col) r := by
      have h := DFunLike.congr_fun hchain (w col)
      simpa [ContinuousLinearMap.comp_apply, Rlin] using congrFun h r
    rw [hpt]
    ring
  have hmat : (fun r col ↦ fderiv ℝ F₀ (signReflect b zt) (w col) r) =
      Matrix.of (fun r col ↦ rScale b r * wScale b col * fderiv ℝ F₀ zt (w col) r) := by
    ext r col; exact hentry r col
  rw [hmat, det_mul_row_col (rScale b) (wScale b) (fun r col ↦ fderiv ℝ F₀ zt (w col) r)]
  exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun r _ ↦ hr_ne b r)
    (Finset.prod_ne_zero_iff.2 fun col _ ↦ hw_ne b col)) hdet

/-! ### 4. Angular Momentum and Centrifugal Angular-Momentum Integrals -/

/-- Cartesian components of the 3D angular momentum vector:
`J_1 = J_{yz} = y p_z - z p_y`, `J_2 = J_{zx} = z p_x - x p_z`, `J_3 = J_{xy} = x p_y - y p_x`. -/
def angMom (i : Fin 3) (z : Phase3) : ℝ :=
  match i with
  | 0 => z.1 1 * z.2 2 - z.1 2 * z.2 1
  | 1 => z.1 2 * z.2 0 - z.1 0 * z.2 2
  | 2 => z.1 0 * z.2 1 - z.1 1 * z.2 0

/-- Formula for `J_1 = J_{yz}`. -/
@[simp]
theorem angMom_zero (z : Phase3) : angMom 0 z = z.1 1 * z.2 2 - z.1 2 * z.2 1 := by rfl

/-- Formula for `J_2 = J_{zx}`. -/
@[simp]
theorem angMom_one (z : Phase3) : angMom 1 z = z.1 2 * z.2 0 - z.1 0 * z.2 2 := by rfl

/-- Formula for `J_3 = J_{xy}`. -/
@[simp]
theorem angMom_two (z : Phase3) : angMom 2 z = z.1 0 * z.2 1 - z.1 1 * z.2 0 := by rfl

/-- Generic centrifugal angular-momentum integral in the `(a, b)` coordinate plane:
`(q_a p_b - q_b p_a)^2 + 2 c_a (q_b / q_a)^2 + 2 c_b (q_a / q_b)^2`. -/
def centrifugalAng (a b : Fin 3) (c_a c_b : ℝ) (z : Phase3) : ℝ :=
  (z.1 a * z.2 b - z.1 b * z.2 a) ^ 2 +
    2 * c_a * (z.1 b / z.1 a) ^ 2 + 2 * c_b * (z.1 a / z.1 b) ^ 2

/-- Definitional formula for `centrifugalAng`. -/
theorem centrifugalAng_def (a b : Fin 3) (c_a c_b : ℝ) (z : Phase3) :
    centrifugalAng a b c_a c_b z =
      (z.1 a * z.2 b - z.1 b * z.2 a) ^ 2 +
        2 * c_a * (z.1 b / z.1 a) ^ 2 + 2 * c_b * (z.1 a / z.1 b) ^ 2 := by
  rfl

/-- First angular-momentum-related integral `K_{J1} = J_1^2 + 2 k_3 (z/y)^2 + 2 k_4 (y/z)^2`. -/
def kj1 (k₃ k₄ : ℝ) (z : Phase3) : ℝ :=
  angMom 0 z ^ 2 + 2 * k₃ * (z.1 2 / z.1 1) ^ 2 + 2 * k₄ * (z.1 1 / z.1 2) ^ 2

/-- Second angular-momentum-related integral `K_{J2} = J_2^2 + 2 k_2 (z/x)^2 + 2 k_4 (x/z)^2`. -/
def kj2 (k₂ k₄ : ℝ) (z : Phase3) : ℝ :=
  angMom 1 z ^ 2 + 2 * k₂ * (z.1 2 / z.1 0) ^ 2 + 2 * k₄ * (z.1 0 / z.1 2) ^ 2

/-- Third angular-momentum-related integral `K_{J3} = J_3^2 + 2 k_2 (y/x)^2 + 2 k_3 (x/y)^2`. -/
def kj3 (k₂ k₃ : ℝ) (z : Phase3) : ℝ :=
  angMom 2 z ^ 2 + 2 * k₂ * (z.1 1 / z.1 0) ^ 2 + 2 * k₃ * (z.1 0 / z.1 1) ^ 2

/-- Definitional expansion of `kj1`. -/
theorem kj1_def (k₃ k₄ : ℝ) (z : Phase3) :
    kj1 k₃ k₄ z =
      (z.1 1 * z.2 2 - z.1 2 * z.2 1) ^ 2 +
        2 * k₃ * (z.1 2 / z.1 1) ^ 2 + 2 * k₄ * (z.1 1 / z.1 2) ^ 2 := by
  rfl

/-- Definitional expansion of `kj2`. -/
theorem kj2_def (k₂ k₄ : ℝ) (z : Phase3) :
    kj2 k₂ k₄ z =
      (z.1 2 * z.2 0 - z.1 0 * z.2 2) ^ 2 +
        2 * k₂ * (z.1 2 / z.1 0) ^ 2 + 2 * k₄ * (z.1 0 / z.1 2) ^ 2 := by
  rfl

/-- Definitional expansion of `kj3`. -/
theorem kj3_def (k₂ k₃ : ℝ) (z : Phase3) :
    kj3 k₂ k₃ z =
      (z.1 0 * z.2 1 - z.1 1 * z.2 0) ^ 2 +
        2 * k₂ * (z.1 1 / z.1 0) ^ 2 + 2 * k₃ * (z.1 0 / z.1 1) ^ 2 := by
  rfl

/-- `kj1` coincides with `centrifugalAng 1 2 k₃ k₄`. -/
theorem kj1_eq_centrifugalAng (k₃ k₄ : ℝ) (z : Phase3) :
    kj1 k₃ k₄ z = centrifugalAng 1 2 k₃ k₄ z := by rfl

/-- `kj2` coincides with `centrifugalAng 0 2 k₂ k₄`. -/
theorem kj2_eq_centrifugalAng (k₂ k₄ : ℝ) (z : Phase3) :
    kj2 k₂ k₄ z = centrifugalAng 0 2 k₂ k₄ z := by
  rw [kj2_def, centrifugalAng_def]; ring

/-- `kj3` coincides with `centrifugalAng 0 1 k₂ k₃`. -/
theorem kj3_eq_centrifugalAng (k₂ k₃ : ℝ) (z : Phase3) :
    kj3 k₂ k₃ z = centrifugalAng 0 1 k₂ k₃ z := by rfl

/-- `centrifugalAng` is invariant under every coordinate sign reflection `signReflect b`. -/
theorem centrifugalAng_signReflect (a b : Fin 3) (c_a c_b : ℝ) (s : Fin 3 → Bool) (z : Phase3) :
    centrifugalAng a b c_a c_b (signReflect s z) = centrifugalAng a b c_a c_b z := by
  rw [centrifugalAng_def, centrifugalAng_def]
  simp only [signReflect_fst, signReflect_snd]
  have hsa : signCoord s a ^ 2 = 1 := signCoord_sq s a
  have hsb : signCoord s b ^ 2 = 1 := signCoord_sq s b
  have h1 : (signCoord s a * z.1 a * (signCoord s b * z.2 b) -
      signCoord s b * z.1 b * (signCoord s a * z.2 a)) ^ 2 =
      (z.1 a * z.2 b - z.1 b * z.2 a) ^ 2 := by
    calc _ = signCoord s a ^ 2 * signCoord s b ^ 2 * (z.1 a * z.2 b - z.1 b * z.2 a) ^ 2 := by
            ring
      _ = (z.1 a * z.2 b - z.1 b * z.2 a) ^ 2 := by rw [hsa, hsb]; ring
  have h2 : (signCoord s b * z.1 b / (signCoord s a * z.1 a)) ^ 2 = (z.1 b / z.1 a) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, hsa, hsb, one_mul, one_mul, div_pow]
  have h3 : (signCoord s a * z.1 a / (signCoord s b * z.1 b)) ^ 2 = (z.1 a / z.1 b) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, hsa, hsb, one_mul, one_mul, div_pow]
  rw [h1, h2, h3]

/-- `centrifugalAng` is real-analytic (`C^ω`) on any set where `q_a ≠ 0` and `q_b ≠ 0`. -/
theorem contDiffOn_centrifugalAng (a b : Fin 3) (c_a c_b : ℝ) {s : Set Phase3}
    (ha : ∀ z ∈ s, z.1 a ≠ 0) (hb : ∀ z ∈ s, z.1 b ≠ 0) :
    ContDiffOn ℝ ω (centrifugalAng a b c_a c_b) s := by
  have hqa : ContDiffOn ℝ ω (fun z : Phase3 ↦ z.1 a) s := (qProj a).contDiff.contDiffOn
  have hqb : ContDiffOn ℝ ω (fun z : Phase3 ↦ z.1 b) s := (qProj b).contDiff.contDiffOn
  have hpa : ContDiffOn ℝ ω (fun z : Phase3 ↦ z.2 a) s := (pProj a).contDiff.contDiffOn
  have hpb : ContDiffOn ℝ ω (fun z : Phase3 ↦ z.2 b) s := (pProj b).contDiff.contDiffOn
  exact (((hqa.mul hpb).sub (hqb.mul hpa)).pow 2).add
    ((contDiffOn_const.mul ((hqb.div hqa ha).pow 2))) |>.add
      (contDiffOn_const.mul ((hqa.div hqb hb).pow 2))

private theorem hasFDerivAt_qRatioSq (a b : Fin 3) (c : ℝ) {z : Phase3} (ha : z.1 a ≠ 0) :
    HasFDerivAt (fun y : Phase3 ↦ 2 * c * (y.1 b / y.1 a) ^ 2)
      ((innerSL ℝ (((-4 * c * z.1 b ^ 2 / z.1 a ^ 3) • e3 a) +
        ((4 * c * z.1 b / z.1 a ^ 2) • e3 b))).coprod 0) z := by
  have hinv : HasFDerivAt (fun y : Phase3 ↦ (y.1 a)⁻¹)
      ((-(z.1 a ^ 2)⁻¹) • ((innerSL ℝ (e3 a)).coprod 0)) z :=
    (hasDerivAt_inv ha).comp_hasFDerivAt z (hasFDerivAt_qCoord a z)
  have hq : HasFDerivAt (fun y : Phase3 ↦ y.1 b / y.1 a)
      ((z.1 b • ((-(z.1 a ^ 2)⁻¹) • ((innerSL ℝ (e3 a)).coprod 0))) +
        ((z.1 a)⁻¹ • ((innerSL ℝ (e3 b)).coprod 0))) z := by
    have hfun : (fun y : Phase3 ↦ y.1 b / y.1 a) = fun y ↦ y.1 b * (y.1 a)⁻¹ := by
      ext y; rw [div_eq_mul_inv]
    rw [hfun]
    exact (hasFDerivAt_qCoord b z).mul hinv
  refine ((hq.pow 2).const_mul (2 * c)).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [smul_apply, add_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    zero_apply, add_zero, smul_eq_mul, nsmul_eq_mul, inner_add_left, inner_smul_left,
    inner_e3_left, conj_trivial]
  norm_num
  field_simp [ha]
  ring

/-- Explicit Fréchet derivative of `centrifugalAng a b c_a c_b` at any point with `q_a, q_b ≠ 0`. -/
theorem hasFDerivAt_centrifugalAng (a b : Fin 3) (c_a c_b : ℝ) {z : Phase3}
    (ha : z.1 a ≠ 0) (hb : z.1 b ≠ 0) :
    let J := z.1 a * z.2 b - z.1 b * z.2 a
    HasFDerivAt (centrifugalAng a b c_a c_b)
      ((innerSL ℝ (((2 * J * z.2 b - 4 * c_a * z.1 b ^ 2 / z.1 a ^ 3 +
          4 * c_b * z.1 a / z.1 b ^ 2) • e3 a) +
        ((-2 * J * z.2 a + 4 * c_a * z.1 b / z.1 a ^ 2 -
          4 * c_b * z.1 a ^ 2 / z.1 b ^ 3) • e3 b))).coprod
       (innerSL ℝ (((-2 * J * z.1 b) • e3 a) + ((2 * J * z.1 a) • e3 b)))) z := by
  intro J
  have hJ : HasFDerivAt (fun y : Phase3 ↦ y.1 a * y.2 b - y.1 b * y.2 a)
      ((innerSL ℝ ((z.2 b • e3 a) + ((-z.2 a) • e3 b))).coprod
        (innerSL ℝ (((-z.1 b) • e3 a) + (z.1 a • e3 b)))) z := by
    have h1 := (hasFDerivAt_qCoord a z).mul (hasFDerivAt_pCoord b z)
    have h2 := (hasFDerivAt_qCoord b z).mul (hasFDerivAt_pCoord a z)
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.coprod_apply,
      innerSL_apply_apply, zero_apply, inner_zero_left, add_zero, zero_add,
      smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]
    ring
  have hJsq : HasFDerivAt (fun y : Phase3 ↦ (y.1 a * y.2 b - y.1 b * y.2 a) ^ 2)
      ((innerSL ℝ (((2 * J * z.2 b) • e3 a) + ((-2 * J * z.2 a) • e3 b))).coprod
        (innerSL ℝ (((-2 * J * z.1 b) • e3 a) + ((2 * J * z.1 a) • e3 b)))) z := by
    refine (hJ.pow 2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
      smul_eq_mul, inner_add_left, inner_smul_left, inner_e3_left, conj_trivial, J]
    ring
  have hdiv1 := hasFDerivAt_qRatioSq a b c_a ha
  have hdiv2 := hasFDerivAt_qRatioSq b a c_b hb
  refine ((hJsq.add hdiv1).add hdiv2).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, zero_apply,
    add_zero, inner_add_left, inner_smul_left, inner_e3_left, conj_trivial]
  ring

/-- The angular-momentum integral `K_{J1}` Poisson-commutes with `K_{J2} + K_{J3}` at every point
with `x, y, z ≠ 0`. -/
theorem stdSymplecticForm_poissonBracket_kj1_add_kj2_kj3 (k₂ k₃ k₄ : ℝ) {z : Phase3}
    (hx : z.1 0 ≠ 0) (hy : z.1 1 ≠ 0) (hz : z.1 2 ≠ 0) :
    (TauCeti.stdSymplecticForm (V := E3)).poissonBracket
      (kj1 k₃ k₄) (fun y ↦ kj2 k₂ k₄ y + kj3 k₂ k₃ y) z = 0 := by
  have h1 := hasFDerivAt_centrifugalAng 1 2 k₃ k₄ hy hz
  have h2 := hasFDerivAt_centrifugalAng 0 2 k₂ k₄ hx hz
  have h3 := hasFDerivAt_centrifugalAng 0 1 k₂ k₃ hx hy
  have h1' : kj1 k₃ k₄ = centrifugalAng 1 2 k₃ k₄ := funext (kj1_eq_centrifugalAng k₃ k₄)
  have h2' : kj2 k₂ k₄ = centrifugalAng 0 2 k₂ k₄ := funext (kj2_eq_centrifugalAng k₂ k₄)
  have h3' : kj3 k₂ k₃ = centrifugalAng 0 1 k₂ k₃ := funext (kj3_eq_centrifugalAng k₂ k₃)
  rw [h1', h2', h3']
  let J2 := z.1 0 * z.2 2 - z.1 2 * z.2 0
  let J3 := z.1 0 * z.2 1 - z.1 1 * z.2 0
  let gq2 : E3 := (2 * J2 * z.2 2 - 4 * k₂ * z.1 2 ^ 2 / z.1 0 ^ 3 +
      4 * k₄ * z.1 0 / z.1 2 ^ 2) • e3 0 +
    (-2 * J2 * z.2 0 + 4 * k₂ * z.1 2 / z.1 0 ^ 2 -
      4 * k₄ * z.1 0 ^ 2 / z.1 2 ^ 3) • e3 2
  let gp2 : E3 := (-2 * J2 * z.1 2) • e3 0 + (2 * J2 * z.1 0) • e3 2
  let gq3 : E3 := (2 * J3 * z.2 1 - 4 * k₂ * z.1 1 ^ 2 / z.1 0 ^ 3 +
      4 * k₃ * z.1 0 / z.1 1 ^ 2) • e3 0 +
    (-2 * J3 * z.2 0 + 4 * k₂ * z.1 1 / z.1 0 ^ 2 -
      4 * k₃ * z.1 0 ^ 2 / z.1 1 ^ 3) • e3 1
  let gp3 : E3 := (-2 * J3 * z.1 1) • e3 0 + (2 * J3 * z.1 0) • e3 1
  have h23 : HasFDerivAt (fun y ↦ centrifugalAng 0 2 k₂ k₄ y + centrifugalAng 0 1 k₂ k₃ y)
      ((innerSL ℝ (gq2 + gq3)).coprod (innerSL ℝ (gp2 + gp3))) z := by
    refine (h2.add h3).congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_add_left,
      gq2, gp2, gq3, gp3, J2, J3]
    ring
  rw [TauCeti.stdSymplecticForm_poissonBracket h1 h23]
  simp only [gq2, gp2, gq3, gp3, J2, J3, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_e3_left, e3_apply, conj_trivial]
  norm_num
  field_simp [hx, hy, hz]
  ring

/-! ### 5. Complex-Valued Poisson Brackets and First-Integral Constructors -/

/-- Complex-valued Poisson bracket `{M, H} = {Re M, H} + i {Im M, H}` on an open phase-space
domain `Ω ⊆ Phase3`. -/
def complexPoissonBracket (Ω : TopologicalSpace.Opens Phase3) (M : Ω → ℂ) (H : Ω → ℝ) (z : Ω) :
    ℂ :=
  ⟨(Dynamics.stdSymplecticFormOn E3 Ω).poissonBracket (fun y ↦ (M y).re) H z,
   (Dynamics.stdSymplecticFormOn E3 Ω).poissonBracket (fun y ↦ (M y).im) H z⟩

/-- Real part of `complexPoissonBracket`. -/
@[simp]
theorem complexPoissonBracket_re (Ω : TopologicalSpace.Opens Phase3) (M : Ω → ℂ) (H : Ω → ℝ)
    (z : Ω) :
    (complexPoissonBracket Ω M H z).re =
      (Dynamics.stdSymplecticFormOn E3 Ω).poissonBracket (fun y ↦ (M y).re) H z := by
  rfl

/-- Imaginary part of `complexPoissonBracket`. -/
@[simp]
theorem complexPoissonBracket_im (Ω : TopologicalSpace.Opens Phase3) (M : Ω → ℂ) (H : Ω → ℝ)
    (z : Ω) :
    (complexPoissonBracket Ω M H z).im =
      (Dynamics.stdSymplecticFormOn E3 Ω).poissonBracket (fun y ↦ (M y).im) H z := by
  rfl

/-- If real observables `A, B` satisfy `{A, H} = c * Λ * B` and `{B, H} = -Λ * A` with `0 ≤ c`,
then the complex observable `M = A + i √c B` satisfies `{M, H} = -i √c Λ M`. -/
theorem complexPoissonBracket_of_pair {Ω : TopologicalSpace.Opens Phase3}
    {A B H Λ : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (z : Ω)
    (hA : (Dynamics.stdSymplecticFormOn E3 Ω).poissonBracket A H z = c * Λ z * B z)
    (hB_br : (Dynamics.stdSymplecticFormOn E3 Ω).poissonBracket B H z = -(Λ z * A z)) :
    let M : Ω → ℂ := fun y ↦ ⟨A y, Real.sqrt c * B y⟩
    complexPoissonBracket Ω M H z = -(Complex.I * ↑(Real.sqrt c) * ↑(Λ z) * M z) := by
  intro M
  have him : (Dynamics.stdSymplecticFormOn E3 Ω).poissonBracket
      (fun y ↦ Real.sqrt c * B y) H z = Real.sqrt c * (-(Λ z * A z)) := by
    have hsm := (Dynamics.stdSymplecticFormOn E3 Ω).poissonBracket_const_smul_left
      (f := B) (g := H) (Real.sqrt c) z
    simpa [Pi.smul_def, smul_eq_mul, hB_br] using hsm
  apply Complex.ext
  · simp only [complexPoissonBracket_re, M, hA, Complex.neg_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc
    calc c * Λ z * B z = Real.sqrt c * Real.sqrt c * Λ z * B z := by rw [hsq]
      _ = _ := by ring
  · simp only [complexPoissonBracket_im, M, him, Complex.neg_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- If two complex observables `M₁, M₂` satisfy `{M_r, H} = -i α M_r` with the same real factor
`α`, then the Hermitian product `M₁ * star M₂` has vanishing complex Poisson bracket with `H`. -/
theorem complexPoissonBracket_mul_conj_zero {Ω : TopologicalSpace.Opens Phase3}
    {M₁ M₂ : Ω → ℂ} {H α : Ω → ℝ} (z : Ω)
    (h1re : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ) (fun y ↦ (M₁ y).re) z)
    (h1im : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ) (fun y ↦ (M₁ y).im) z)
    (h2re : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ) (fun y ↦ (M₂ y).re) z)
    (h2im : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ) (fun y ↦ (M₂ y).im) z)
    (hM₁ : complexPoissonBracket Ω M₁ H z = -(Complex.I * ↑(α z) * M₁ z))
    (hM₂ : complexPoissonBracket Ω M₂ H z = -(Complex.I * ↑(α z) * M₂ z)) :
    complexPoissonBracket Ω (fun y ↦ M₁ y * star (M₂ y)) H z = 0 := by
  set σ := Dynamics.stdSymplecticFormOn E3 Ω
  have h1r : σ.poissonBracket (fun y ↦ (M₁ y).re) H z = α z * (M₁ z).im := by
    have h := congrArg Complex.re hM₁
    simp only [complexPoissonBracket_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im] at h
    linarith
  have h1i : σ.poissonBracket (fun y ↦ (M₁ y).im) H z = -(α z * (M₁ z).re) := by
    have h := congrArg Complex.im hM₁
    simp only [complexPoissonBracket_im, Complex.neg_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re] at h
    linarith
  have h2r : σ.poissonBracket (fun y ↦ (M₂ y).re) H z = α z * (M₂ z).im := by
    have h := congrArg Complex.re hM₂
    simp only [complexPoissonBracket_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im] at h
    linarith
  have h2i : σ.poissonBracket (fun y ↦ (M₂ y).im) H z = -(α z * (M₂ z).re) := by
    have h := congrArg Complex.im hM₂
    simp only [complexPoissonBracket_im, Complex.neg_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re] at h
    linarith
  have hprod_re : (fun y : Ω ↦ (M₁ y * star (M₂ y)).re) =
      ((fun y ↦ (M₁ y).re) * (fun y ↦ (M₂ y).re)) +
        ((fun y ↦ (M₁ y).im) * (fun y ↦ (M₂ y).im)) := by
    ext y; simp [Complex.mul_re]
  have hprod_im : (fun y : Ω ↦ (M₁ y * star (M₂ y)).im) =
      ((fun y ↦ (M₁ y).im) * (fun y ↦ (M₂ y).re)) -
        ((fun y ↦ (M₁ y).re) * (fun y ↦ (M₂ y).im)) := by
    ext y; simp [Complex.mul_im]; ring
  apply Complex.ext
  · rw [complexPoissonBracket_re, hprod_re]
    change σ.poissonBracket _ H z = Complex.re 0
    rw [σ.poissonBracket_add_left (h1re.mul h2re) (h1im.mul h2im)]
    change σ.poissonBracket (fun y ↦ (M₁ y).re * (M₂ y).re) H z +
      σ.poissonBracket (fun y ↦ (M₁ y).im * (M₂ y).im) H z = 0
    rw [Dynamics.poissonBracket_mul_left h1re h2re, Dynamics.poissonBracket_mul_left h1im h2im,
      h1r, h2r, h1i, h2i]
    ring
  · rw [complexPoissonBracket_im, hprod_im]
    change σ.poissonBracket _ H z = Complex.im 0
    rw [σ.poissonBracket_sub_left (h1im.mul h2re) (h1re.mul h2im)]
    change σ.poissonBracket (fun y ↦ (M₁ y).im * (M₂ y).re) H z -
      σ.poissonBracket (fun y ↦ (M₁ y).re * (M₂ y).im) H z = 0
    rw [Dynamics.poissonBracket_mul_left h1im h2re, Dynamics.poissonBracket_mul_left h1re h2im,
      h1r, h2r, h1i, h2i]
    ring

end Papers.arxiv_2109_04937

end
