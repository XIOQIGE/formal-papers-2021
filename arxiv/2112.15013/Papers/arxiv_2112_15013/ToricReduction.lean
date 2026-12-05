module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "On a matrix element representation of special functions associated with toric
   varieties", arXiv:2112.15013, https://arxiv.org/abs/2112.15013. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, and
S. V. Oblezin, "On a matrix element representation of special functions associated with toric
varieties", arXiv:2112.15013 (v1), https://arxiv.org/abs/2112.15013. Original paper copyright (c)
2021 A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.Coarea.Linear

/-!
# Symplectic Toric Reduction and Positive-Orthant Mirror Fiber Measures

Formalization of the symplectic Hamiltonian reduction of $\mathbb{C}^N$ by a compact subtorus
$T^n \subset T^N$ and the canonical positive-orthant Dirac-delta mirror fiber measures from
A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin, *On a matrix element representation of special
functions associated with toric varieties* (`arXiv:2112.15013v1`).

## Main declarations

* `Papers.arxiv_2112_15013.stdSymplecticForm`: the standard real symplectic
  bilinear form $\Omega(z, w) = \sum_{i=1}^N (\mathrm{Re}\,z_i\,\mathrm{Im}\,w_i -
  \mathrm{Im}\,z_i\,\mathrm{Re}\,w_i)$ on $\mathbb{C}^N$, proved alternating, nondegenerate,
  $T^N$-invariant, and satisfying the polar pullback identity
  $\Omega = \frac{1}{2} \sum_{i=1}^N d(r_i^2) \wedge d\theta_i$.
* `Papers.arxiv_2112_15013.toricSubtorusHom`,
  `Papers.arxiv_2112_15013.stdMomentumMap`,
  `Papers.arxiv_2112_15013.subtorusMomentumMap`,
  `Papers.arxiv_2112_15013.toricProj`: the subtorus homomorphism
  $T^n \to T^N$ encoded by $m \in \mathrm{Mat}_{n \times N}(\mathbb{N})$, momentum maps on
  $\mathbb{C}^N$, dual Lie-algebra projection $m : \mathbb{R}^N \to \mathbb{R}^n$, and kernel
  dimension $N - n$.
* `Papers.arxiv_2112_15013.ToricSymplecticQuotient`: the symplectic quotient
  $\mathbb{C}^N /\!/_\xi T^n$, together with the sharp compactness criterion for momentum fibers.
* `Papers.arxiv_2112_15013.orthantExp`,
  `Papers.arxiv_2112_15013.orthantLog`,
  `Papers.arxiv_2112_15013.posOrthantHaar`: logarithmic coordinates on
  $\mathbb{R}_+^N$ and multiplicative Haar measure $\prod_{i=1}^N dt_i / t_i$.
* `Papers.arxiv_2112_15013.toricLogFiberMeasure`,
  `Papers.arxiv_2112_15013.toricDeltaMeasure`,
  `Papers.arxiv_2112_15013.toricConstraint`: canonical affine coarea fiber measure
  and pushforward $\omega_q = \prod_{\alpha=1}^n \delta(f_\alpha) \prod_{i=1}^N dt_i / t_i$ on
  $Y_q^+$, satisfying mirror-fiber support, coarea Fubini disintegration, scaling equivariance,
  and orthogonal kernel parametrization.

## Source correspondence

* Symplectic form on $\mathbb{C}^N$, torus actions, momentum maps, dual projection ,
  and kernel relations  (`main.tex`, lines 346--379): `stdSymplecticForm`,
  `stdSymplecticForm_fderiv_polarCoord`, `toricSubtorusHom`, `stdMomentumMap`,
  `subtorusMomentumMap`, `toricProj`, `toricProj_single_one`, `mem_ker_toricProj_iff`,
  `finrank_ker_toricProj`, `ToricSymplecticQuotient`, `isCompact_setOf_subtorusMomentumMap_eq_iff`.
* Constraint functions  and Dirac-delta volume form $\omega_q$ (`main.tex`,
  lines 393--414): `posOrthantHaar`, `posOrthantHaar_eq_withDensity`, `toricLogFiberMeasure`,
  `toricDeltaMeasure`, `toricConstraint`, `support_toricDeltaMeasure`,
  `integral_posOrthantHaar_eq_integral_toricDeltaMeasure`, `map_mul_exp_toricDeltaMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2112_15013

/-! ### 1. Symplectic Form on `ℂ^N`, Torus Actions, Momentum Maps & Hamiltonian Reduction -/

section SymplecticAndTorus

/-- The standard real symplectic bilinear form on `ℂ^N`, given in real and imaginary coordinates
`z_i = x_i + i y_i` by `∑ i, (x_i y_i' - y_i x_i')`, matching `(i / 2) ∑ i, dz_i ∧ d z̄_i`. -/
def stdSymplecticForm (N : ℕ) : LinearMap.BilinForm ℝ (Fin N → ℂ) where
  toFun z :=
    { toFun := fun w ↦ ∑ i, ((z i).re * (w i).im - (z i).im * (w i).re)
      map_add' := fun w₁ w₂ ↦ by
        simp only [Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, RingHom.id_apply,
          smul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  map_add' z₁ z₂ := LinearMap.ext fun w ↦ by
    change (∑ i, (((z₁ + z₂) i).re * (w i).im - ((z₁ + z₂) i).im * (w i).re)) =
      (∑ i, ((z₁ i).re * (w i).im - (z₁ i).im * (w i).re)) +
        ∑ i, ((z₂ i).re * (w i).im - (z₂ i).im * (w i).re)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.add_apply, Complex.add_re, Complex.add_im]; ring
  map_smul' c z := LinearMap.ext fun w ↦ by
    change (∑ i, (((c • z) i).re * (w i).im - ((c • z) i).im * (w i).re)) =
      c * ∑ i, ((z i).re * (w i).im - (z i).im * (w i).re)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero]; ring

theorem stdSymplecticForm_def (N : ℕ) (z w : Fin N → ℂ) :
    stdSymplecticForm N z w = ∑ i, ((z i).re * (w i).im - (z i).im * (w i).re) := by rfl

@[simp, grind =]
theorem stdSymplecticForm_apply (N : ℕ) (z w : Fin N → ℂ) :
    stdSymplecticForm N z w = ∑ i, ((z i).re * (w i).im - (z i).im * (w i).re) := by rfl

/-- Complex coordinate wedge identity expressing `stdSymplecticForm` as
`(i / 2) ∑ i, (z_i w̄_i - w_i z̄_i)`. -/
theorem ofReal_stdSymplecticForm (N : ℕ) (z w : Fin N → ℂ) :
    ((stdSymplecticForm N z w : ℝ) : ℂ) =
      (Complex.I / 2) * ∑ i, (z i * starRingEnd ℂ (w i) - w i * starRingEnd ℂ (z i)) := by
  rw [stdSymplecticForm_apply, Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by apply Complex.ext <;> simp <;> ring

/-- The standard symplectic bilinear form on `ℂ^N` is alternating. -/
theorem isAlt_stdSymplecticForm (N : ℕ) : (stdSymplecticForm N).IsAlt := fun z ↦ by
  rw [stdSymplecticForm_apply]; exact Finset.sum_eq_zero fun i _ ↦ by ring

/-- Pairing any vector with itself under `stdSymplecticForm N` vanishes. -/
@[grind =]
theorem stdSymplecticForm_self (N : ℕ) (z : Fin N → ℂ) : stdSymplecticForm N z z = 0 :=
  isAlt_stdSymplecticForm N z

/-- Skew-symmetry of `stdSymplecticForm N`. -/
theorem stdSymplecticForm_swap (N : ℕ) (z w : Fin N → ℂ) :
    stdSymplecticForm N z w = -stdSymplecticForm N w z := by
  simp only [stdSymplecticForm_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The standard symplectic bilinear form on `ℂ^N` is left-separating. -/
theorem separatingLeft_stdSymplecticForm (N : ℕ) : (stdSymplecticForm N).SeparatingLeft := by
  intro z hz
  funext i
  have h1 := hz (Pi.single i Complex.I)
  have h2 := hz (Pi.single i (-1 : ℂ))
  simp only [stdSymplecticForm_apply] at h1 h2
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)] at h1 h2
  simp only [Pi.single_eq_same, Complex.I_re, Complex.I_im, mul_one, mul_zero, sub_zero,
    Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, mul_neg,
    sub_neg_eq_add] at h1 h2
  rw [Pi.zero_apply]
  exact Complex.ext (by simpa using h1) (by simp; linarith)

/-- The standard symplectic bilinear form on `ℂ^N` is nondegenerate. -/
theorem nondegenerate_stdSymplecticForm (N : ℕ) : (stdSymplecticForm N).Nondegenerate :=
  ⟨separatingLeft_stdSymplecticForm N, fun w hw ↦
    separatingLeft_stdSymplecticForm N w fun z ↦ by rw [stdSymplecticForm_swap, hw, neg_zero]⟩

/-- Coordinatewise polar parameterization `(r_i cos θ_i, r_i sin θ_i)` of `ℂ^N`. -/
def polarCoord {N : ℕ} (r θ : Fin N → ℝ) : Fin N → ℂ :=
  fun i ↦ ⟨r i * Real.cos (θ i), r i * Real.sin (θ i)⟩

theorem polarCoord_def {N : ℕ} (r θ : Fin N → ℝ) :
    polarCoord r θ = fun i ↦ ⟨r i * Real.cos (θ i), r i * Real.sin (θ i)⟩ := by rfl

@[simp, grind =]
theorem polarCoord_apply {N : ℕ} (r θ : Fin N → ℝ) (i : Fin N) :
    polarCoord r θ i = ⟨r i * Real.cos (θ i), r i * Real.sin (θ i)⟩ := by rfl

/-- Polar parameterization agrees with `(r_i : ℂ) * exp (θ_i * i)`. -/
theorem polarCoord_eq_mul_exp {N : ℕ} (r θ : Fin N → ℝ) (i : Fin N) :
    polarCoord r θ i = (r i : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [polarCoord_apply, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im] <;> ring

/-- Fréchet derivative of the polar parameterization `(r, θ) ↦ polarCoord r θ`. -/
theorem hasFDerivAt_polarCoord {N : ℕ} (r θ : Fin N → ℝ) :
    HasFDerivAt (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ polarCoord p.1 p.2)
      (ContinuousLinearMap.pi fun i ↦
        (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight
          (⟨Real.cos (θ i), Real.sin (θ i)⟩ : ℂ)) +
        (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).smulRight
          (⟨-r i * Real.sin (θ i), r i * Real.cos (θ i)⟩ : ℂ)))
      (r, θ) := by
  rw [hasFDerivAt_pi]
  intro i
  have hr : HasFDerivAt (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ p.1 i)
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))) (r, θ) :=
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ))).hasFDerivAt
  have hθ : HasFDerivAt (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ p.2 i)
      ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))) (r, θ) :=
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ))).hasFDerivAt
  have hre := hr.mul ((Real.hasDerivAt_cos (θ i)).comp_hasFDerivAt (r, θ) hθ)
  have him := hr.mul ((Real.hasDerivAt_sin (θ i)).comp_hasFDerivAt (r, θ) hθ)
  let mkRe : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  let mkIm : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I
  refine ((mkRe.hasFDerivAt.comp (r, θ) hre).add
    (mkIm.hasFDerivAt.comp (r, θ) him)).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ by
      apply Complex.ext <;>
        simp [mkRe, mkIm, polarCoord_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re])
    |>.congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, dθ⟩ ↦ by
      apply Complex.ext <;>
        simp [mkRe, mkIm, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring)

/-- Polar differential `2`-form identity on `ℂ^N`: pulling back `stdSymplecticForm N` along the
Fréchet derivative of `(r, θ) ↦ polarCoord r θ` yields
`(1 / 2) ∑ i, (d(r_i^2) dθ_i' - dθ_i d(r_i^2)')`. -/
theorem stdSymplecticForm_fderiv_polarCoord {N : ℕ} (r θ dr dθ dr' dθ' : Fin N → ℝ) :
    stdSymplecticForm N
      (fderiv ℝ (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ polarCoord p.1 p.2) (r, θ) (dr, dθ))
      (fderiv ℝ (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ polarCoord p.1 p.2) (r, θ) (dr', dθ')) =
      (1 / 2 : ℝ) * ∑ i, ((2 * r i * dr i) * dθ' i - dθ i * (2 * r i * dr' i)) := by
  rw [(hasFDerivAt_polarCoord r θ).fderiv, stdSymplecticForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousLinearMap.pi_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
    add_zero]
  have hcs := Real.cos_sq_add_sin_sq (θ i)
  calc
    (dr i * Real.cos (θ i) + dθ i * (-r i * Real.sin (θ i))) *
        (dr' i * Real.sin (θ i) + dθ' i * (r i * Real.cos (θ i))) -
      (dr i * Real.sin (θ i) + dθ i * (r i * Real.cos (θ i))) *
        (dr' i * Real.cos (θ i) + dθ' i * (-r i * Real.sin (θ i))) =
      r i * (Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2) * (dr i * dθ' i - dθ i * dr' i) := by ring
    _ = 1 / 2 * (2 * r i * dr i * dθ' i - dθ i * (2 * r i * dr' i)) := by rw [hcs]; ring

/-- The coordinatewise compact torus action of `(S^1)^N` on `ℂ^N` preserves `stdSymplecticForm`. -/
@[grind =]
theorem stdSymplecticForm_smul {N : ℕ} (g : Fin N → Circle) (z w : Fin N → ℂ) :
    stdSymplecticForm N (g • z) (g • w) = stdSymplecticForm N z w := by
  rw [stdSymplecticForm_apply, stdSymplecticForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (g • z) i = (g i : ℂ) * z i from Circle.smul_def (g i) (z i),
    show (g • w) i = (g i : ℂ) * w i from Circle.smul_def (g i) (w i)]
  have hg : (g i : ℂ).re ^ 2 + (g i : ℂ).im ^ 2 = 1 := by
    have hnorm : Complex.normSq (g i : ℂ) = 1 := Complex.normSq_eq_norm_sq _ |>.trans (by simp)
    simpa [Complex.normSq_apply, sq] using hnorm
  simp only [Complex.mul_re, Complex.mul_im]
  calc
    (((g i : ℂ).re * (z i).re - (g i : ℂ).im * (z i).im) *
        ((g i : ℂ).re * (w i).im + (g i : ℂ).im * (w i).re) -
      ((g i : ℂ).re * (z i).im + (g i : ℂ).im * (z i).re) *
        ((g i : ℂ).re * (w i).re - (g i : ℂ).im * (w i).im)) =
      ((g i : ℂ).re ^ 2 + (g i : ℂ).im ^ 2) * ((z i).re * (w i).im - (z i).im * (w i).re) := by
      ring
    _ = (z i).re * (w i).im - (z i).im * (w i).re := by rw [hg, one_mul]

/-- The group homomorphism `(S^1)^n →* (S^1)^N` associated with an integral charge matrix
`m : Matrix (Fin n) (Fin N) ℕ`, sending `θ` to `j ↦ ∏ α, (θ α) ^ (m α j)`. -/
def toricSubtorusHom {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    (Fin n → Circle) →* (Fin N → Circle) where
  toFun θ j := ∏ α, (θ α) ^ (m α j)
  map_one' := by ext j; simp
  map_mul' θ₁ θ₂ := by ext j; simp [mul_pow, Finset.prod_mul_distrib]

theorem toricSubtorusHom_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (θ : Fin n → Circle) :
    toricSubtorusHom m θ = fun j ↦ ∏ α, (θ α) ^ (m α j) := by rfl

@[simp, grind =]
theorem toricSubtorusHom_apply {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (θ : Fin n → Circle)
    (j : Fin N) : toricSubtorusHom m θ j = ∏ α, (θ α) ^ (m α j) := by rfl

/-- Induced `MulAction` of `(S^1)^n` on `ℂ^N` via `toricSubtorusHom m`. -/
@[instance_reducible]
def toricSubtorusMulAction {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    MulAction (Fin n → Circle) (Fin N → ℂ) :=
  MulAction.compHom (Fin N → ℂ) (toricSubtorusHom m)

theorem toricSubtorusMulAction_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    toricSubtorusMulAction m = MulAction.compHom (Fin N → ℂ) (toricSubtorusHom m) := by rfl

/-- Evaluation of the induced subtorus action via `toricSubtorusHom m`. -/
theorem toricSubtorusMulAction_smul {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (θ : Fin n → Circle) (z : Fin N → ℂ) :
    @SMul.smul _ _ (toricSubtorusMulAction m).toSMul θ z = toricSubtorusHom m θ • z := by rfl

/-- Momentum map `ℂ^N → ℝ^N` for the coordinatewise `(S^1)^N` action, sending `z` to
`i ↦ ‖z i‖ ^ 2 / 2`. -/
def stdMomentumMap (N : ℕ) (z : Fin N → ℂ) : Fin N → ℝ :=
  fun i ↦ ‖z i‖ ^ 2 / 2

theorem stdMomentumMap_def (N : ℕ) (z : Fin N → ℂ) :
    stdMomentumMap N z = fun i ↦ ‖z i‖ ^ 2 / 2 := by rfl

@[simp, grind =]
theorem stdMomentumMap_apply (N : ℕ) (z : Fin N → ℂ) (i : Fin N) :
    stdMomentumMap N z i = ‖z i‖ ^ 2 / 2 := by rfl

@[simp, grind =]
theorem stdMomentumMap_smul {N : ℕ} (g : Fin N → Circle) (z : Fin N → ℂ) :
    stdMomentumMap N (g • z) = stdMomentumMap N z := by ext i; simp [Circle.smul_def]

/-- Momentum map `ℂ^N → ℝ^n` for the `(S^1)^n` subtorus action encoded by `m`, sending `z` to
`α ↦ ∑ j, m α j * (‖z j‖ ^ 2 / 2)`. -/
def subtorusMomentumMap {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (z : Fin N → ℂ) : Fin n → ℝ :=
  fun α ↦ ∑ j, (m α j : ℝ) * (‖z j‖ ^ 2 / 2)

theorem subtorusMomentumMap_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (z : Fin N → ℂ) :
    subtorusMomentumMap m z = fun α ↦ ∑ j, (m α j : ℝ) * (‖z j‖ ^ 2 / 2) := by rfl

@[simp, grind =]
theorem subtorusMomentumMap_apply {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (z : Fin N → ℂ)
    (α : Fin n) : subtorusMomentumMap m z α = ∑ j, (m α j : ℝ) * (‖z j‖ ^ 2 / 2) := by rfl

@[simp, grind =]
theorem subtorusMomentumMap_smul {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (g : Fin N → Circle) (z : Fin N → ℂ) :
    subtorusMomentumMap m (g • z) = subtorusMomentumMap m z := by ext α; simp [Circle.smul_def]

/-- Hamiltonian moment-map equation for `stdMomentumMap`: pairing `stdSymplecticForm N` against
the infinitesimal torus generator `j ↦ i ξ_j z_j` gives the Fréchet derivative of
`z ↦ ∑ j, ξ_j * stdMomentumMap N z j`. -/
theorem hasFDerivAt_stdMomentumMap_pairing {N : ℕ} (ξ : Fin N → ℝ) (z : Fin N → ℂ) :
    HasFDerivAt (fun w : Fin N → ℂ ↦ ∑ j, ξ j * stdMomentumMap N w j)
      ((stdSymplecticForm N).flip (fun j ↦ Complex.I * (ξ j : ℂ) * z j)).toContinuousLinearMap
      z := by
  let projC (j : Fin N) : (Fin N → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) j
  have hcoord (j : Fin N) :
      HasFDerivAt (fun w : Fin N → ℂ ↦ ξ j * stdMomentumMap N w j)
        ((Complex.reCLM.comp (projC j)).smulRight (ξ j * (z j).re) +
          (Complex.imCLM.comp (projC j)).smulRight (ξ j * (z j).im)) z := by
    have hre := Complex.reCLM.hasFDerivAt.comp z (projC j).hasFDerivAt
    have him := Complex.imCLM.hasFDerivAt.comp z (projC j).hasFDerivAt
    have hsq : (fun w : Fin N → ℂ ↦ ξ j * stdMomentumMap N w j) =
        fun w ↦ (ξ j / 2) * ((w j).re ^ 2 + (w j).im ^ 2) := by
      funext w
      have hn : ‖w j‖ ^ 2 = (w j).re ^ 2 + (w j).im ^ 2 := by
        simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq (w j)).symm
      rw [stdMomentumMap_apply, hn]; ring
    rw [hsq]
    exact (((hre.pow 2).add (him.pow 2)).const_mul (ξ j / 2)).congr_fderiv (by
      ext v
      simp only [projC, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, Function.comp_apply]
      ring)
  refine (HasFDerivAt.fun_sum fun j _ ↦ hcoord j).congr_fderiv ?_
  ext v
  have hrhs :
      ((stdSymplecticForm N).flip (fun j ↦ Complex.I * (ξ j : ℂ) * z j)).toContinuousLinearMap v =
        stdSymplecticForm N v (fun j ↦ Complex.I * (ξ j : ℂ) * z j) := rfl
  rw [sum_apply, hrhs, stdSymplecticForm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [projC, add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

/-- Natural linear projection `m : ℝ^N →ₗ[ℝ] ℝ^n` dual to the subtorus inclusion
`toricSubtorusHom m`, given by multiplication by the real charge matrix `m`. -/
def toricProj {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) : (Fin N → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.mulVecLin (m.map (Nat.cast : ℕ → ℝ))

theorem toricProj_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    toricProj m = Matrix.mulVecLin (m.map (Nat.cast : ℕ → ℝ)) := by rfl

@[simp, grind =]
theorem toricProj_apply {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (v : Fin N → ℝ) (α : Fin n) :
    toricProj m v α = ∑ j, (m α j : ℝ) * v j := by
  simp [toricProj_def, Matrix.mulVec, dotProduct]

/-- The subtorus momentum map factors through `stdMomentumMap` via `toricProj m`. -/
theorem subtorusMomentumMap_eq_toricProj {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (z : Fin N → ℂ) : subtorusMomentumMap m z = toricProj m (stdMomentumMap N z) := by
  ext α; simp

/-- Explicit coordinate basis expansion `m(E_j) = ∑ α, m_j^α e_α` of `toricProj m`. -/
theorem toricProj_single_one {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (j : Fin N) :
    toricProj m (Pi.single j 1) = ∑ α, (m α j : ℝ) • Pi.single α 1 := by
  ext β; simp [Pi.single_apply, Finset.sum_apply]

/-- Characterization of the kernel `ker (toricProj m)` by the linear relations
`∑ i, m α i * v i = 0` for all `α`. -/
@[grind =]
theorem mem_ker_toricProj_iff {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) {v : Fin N → ℝ} :
    v ∈ LinearMap.ker (toricProj m) ↔ ∀ α, ∑ i, (m α i : ℝ) * v i = 0 := by
  simp [LinearMap.mem_ker, funext_iff]

/-- Surjectivity of `toricProj m` implies `n ≤ N`. -/
theorem le_of_surjective_toricProj {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) : n ≤ N := by
  have h := LinearMap.finrank_range_le (toricProj m)
  rwa [LinearMap.range_eq_top.mpr hm, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at h

/-- When `toricProj m` is surjective, `ker (toricProj m)` has dimension `N - n`. -/
theorem finrank_ker_toricProj {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) :
    Module.finrank ℝ (LinearMap.ker (toricProj m)) = N - n := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (toricProj m)
  rw [LinearMap.range_eq_top.mpr hm, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at hrk
  omega

/-- Action of the subtorus `(S^1)^n` on a momentum level set
`{z : Fin N → ℂ // subtorusMomentumMap m z = ξ}`. -/
instance instMulActionSubtorusMomentumLevel {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (ξ : Fin n → ℝ) :
    MulAction (Fin n → Circle) {z : Fin N → ℂ // subtorusMomentumMap m z = ξ} where
  smul θ z := ⟨toricSubtorusHom m θ • z.1, by simp [z.2]⟩
  one_smul z := Subtype.ext <| by change toricSubtorusHom m 1 • z.1 = z.1; rw [map_one, one_smul]
  mul_smul θ₁ θ₂ z := Subtype.ext <| by
    change toricSubtorusHom m (θ₁ * θ₂) • z.1 =
      toricSubtorusHom m θ₁ • (toricSubtorusHom m θ₂ • z.1)
    rw [map_mul, mul_smul]

@[simp, grind =]
theorem coe_smul_subtorusMomentumLevel {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (ξ : Fin n → ℝ) (θ : Fin n → Circle) (z : {z : Fin N → ℂ // subtorusMomentumMap m z = ξ}) :
    ((θ • z : {z : Fin N → ℂ // subtorusMomentumMap m z = ξ}) : Fin N → ℂ) =
      toricSubtorusHom m θ • (z : Fin N → ℂ) := by rfl

/-- Symplectic reduction carrier `Z = ℂ^N //_ξ T^n` at momentum level `ξ : Fin n → ℝ`, defined
as the orbit quotient of `{z : Fin N → ℂ // subtorusMomentumMap m z = ξ}` by `(S^1)^n`. -/
@[expose]
def ToricSymplecticQuotient {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (ξ : Fin n → ℝ) : Type :=
  Quotient (MulAction.orbitRel (Fin n → Circle) {z : Fin N → ℂ // subtorusMomentumMap m z = ξ})

/-- Quotient topology on `ToricSymplecticQuotient m ξ`. -/
instance instTopologicalSpaceToricSymplecticQuotient {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (ξ : Fin n → ℝ) : TopologicalSpace (ToricSymplecticQuotient m ξ) :=
  inferInstanceAs (TopologicalSpace (Quotient
    (MulAction.orbitRel (Fin n → Circle) {z : Fin N → ℂ // subtorusMomentumMap m z = ξ})))

/-- Residual action of the full ambient torus `(S^1)^N` on `ToricSymplecticQuotient m ξ`. -/
instance instMulActionToricSymplecticQuotient {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (ξ : Fin n → ℝ) : MulAction (Fin N → Circle) (ToricSymplecticQuotient m ξ) where
  smul g := Quotient.map'
    (s₁ := MulAction.orbitRel (Fin n → Circle) {z : Fin N → ℂ // subtorusMomentumMap m z = ξ})
    (s₂ := MulAction.orbitRel (Fin n → Circle) {z : Fin N → ℂ // subtorusMomentumMap m z = ξ})
    (fun z ↦ ⟨g • z.1, by simp [z.2]⟩)
    (fun z₁ z₂ ⟨θ, hθ⟩ ↦ ⟨θ, Subtype.ext <| by
      have hθ' : toricSubtorusHom m θ • z₂.1 = z₁.1 := congrArg Subtype.val hθ
      change toricSubtorusHom m θ • (g • z₂.1) = g • z₁.1
      rw [← mul_smul, mul_comm, mul_smul, hθ']⟩)
  one_smul q := Quotient.inductionOn' q fun z ↦
    congrArg Quotient.mk'' (Subtype.ext (one_smul (Fin N → Circle) z.1))
  mul_smul g₁ g₂ q := Quotient.inductionOn' q fun z ↦
    congrArg Quotient.mk'' (Subtype.ext (mul_smul g₁ g₂ z.1))

/-- Continuity of `subtorusMomentumMap m`. -/
theorem continuous_subtorusMomentumMap {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    Continuous (subtorusMomentumMap m) := by
  rw [continuous_pi_iff]; intro α; simp only [subtorusMomentumMap_apply]; fun_prop

/-- If every column of `m` has at least one positive entry, every momentum fiber
`{z : Fin N → ℂ | subtorusMomentumMap m z = ξ}` is compact. -/
theorem isCompact_setOf_subtorusMomentumMap_eq {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm_pos : ∀ j, ∃ α, 0 < m α j) (ξ : Fin n → ℝ) :
    IsCompact {z : Fin N → ℂ | subtorusMomentumMap m z = ξ} := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_singleton.preimage (continuous_subtorusMomentumMap m), ?_⟩
  rw [isBounded_iff_forall_norm_le]
  choose α hα using hm_pos
  by_cases hN : N = 0
  · subst hN; exact ⟨0, fun z _ ↦ by simp [Pi.norm_def]⟩
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hN⟩, by simp⟩
    refine ⟨Finset.univ.sup' hne fun j ↦ Real.sqrt (max 0 (2 * ξ (α j))), fun z hz ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (le_trans (Real.sqrt_nonneg _)
      (Finset.le_sup' (fun j ↦ Real.sqrt (max 0 (2 * ξ (α j)))) (Finset.mem_univ ⟨0, by omega⟩)))]
    intro j
    have h1 : (1 : ℝ) ≤ (m (α j) j : ℝ) := by exact_mod_cast hα j
    have hterm : ‖z j‖ ^ 2 / 2 ≤ ∑ k, (m (α j) k : ℝ) * (‖z k‖ ^ 2 / 2) :=
      (le_mul_of_one_le_left (by positivity) h1).trans <|
        Finset.single_le_sum (f := fun k : Fin N ↦ (m (α j) k : ℝ) * (‖z k‖ ^ 2 / 2))
          (fun k _ ↦ by positivity) (Finset.mem_univ j)
    have hξ : ∑ k, (m (α j) k : ℝ) * (‖z k‖ ^ 2 / 2) = ξ (α j) := by
      simpa [subtorusMomentumMap_apply] using congrFun hz (α j)
    calc
      ‖z j‖ = Real.sqrt (‖z j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (max 0 (2 * ξ (α j))) := Real.sqrt_le_sqrt (le_max_of_le_right (by linarith))
      _ ≤ Finset.univ.sup' hne fun k ↦ Real.sqrt (max 0 (2 * ξ (α k))) :=
        Finset.le_sup' (fun k ↦ Real.sqrt (max 0 (2 * ξ (α k)))) (Finset.mem_univ j)

/-- Under the column-positivity condition `∀ j, ∃ α, 0 < m α j`, the symplectic quotient
`ToricSymplecticQuotient m ξ` is a compact topological space. -/
theorem compactSpace_toricSymplecticQuotient {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm_pos : ∀ j, ∃ α, 0 < m α j) (ξ : Fin n → ℝ) :
    CompactSpace (ToricSymplecticQuotient m ξ) := by
  have : CompactSpace {z : Fin N → ℂ // subtorusMomentumMap m z = ξ} :=
    isCompact_iff_compactSpace.mp (isCompact_setOf_subtorusMomentumMap_eq hm_pos ξ)
  exact Quotient.compactSpace

/-- Conversely, if some column of `m` vanishes identically and the momentum fiber over `ξ` is
nonempty, then `{z : Fin N → ℂ | subtorusMomentumMap m z = ξ}` is not compact. -/
theorem not_isCompact_setOf_subtorusMomentumMap_eq {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    {ξ : Fin n → ℝ} (hzero : ∃ j, ∀ α, m α j = 0)
    (hne : {z : Fin N → ℂ | subtorusMomentumMap m z = ξ}.Nonempty) :
    ¬ IsCompact {z : Fin N → ℂ | subtorusMomentumMap m z = ξ} := by
  obtain ⟨j₀, hj₀⟩ := hzero
  obtain ⟨z₀, hz₀⟩ := hne
  intro hcomp
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  let R : ℝ := max C 0 + 1
  let zR : Fin N → ℂ := Function.update z₀ j₀ (R : ℂ)
  have hzR : zR ∈ {z : Fin N → ℂ | subtorusMomentumMap m z = ξ} := by
    ext α; rw [← hz₀]; simp only [subtorusMomentumMap_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj; simp [hj₀ α]
    · simp [zR, Function.update_of_ne hj]
  have hle : ‖zR j₀‖ ≤ C := (norm_le_pi_norm zR j₀).trans (hC zR hzR)
  have hnormR : ‖zR j₀‖ = R := by
    simp [zR, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R)]
  linarith [le_max_left C 0]

/-- Sharp compactness criterion for nonempty subtorus momentum fibers. -/
theorem isCompact_setOf_subtorusMomentumMap_eq_iff {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    {ξ : Fin n → ℝ} (hne : {z : Fin N → ℂ | subtorusMomentumMap m z = ξ}.Nonempty) :
    IsCompact {z : Fin N → ℂ | subtorusMomentumMap m z = ξ} ↔ ∀ j, ∃ α, 0 < m α j := by
  refine ⟨fun hcomp ↦ ?_, fun hm_pos ↦ isCompact_setOf_subtorusMomentumMap_eq hm_pos ξ⟩
  by_contra hnot; push Not at hnot; obtain ⟨j, hj⟩ := hnot
  exact not_isCompact_setOf_subtorusMomentumMap_eq ⟨j, fun α ↦ Nat.eq_zero_of_le_zero (hj α)⟩
    hne hcomp

end SymplecticAndTorus

/-! ### 2. Positive-Orthant Haar Measure & Canonical Dirac-Delta Fiber Measure -/

section OrthantHaar

/-- Coordinatewise exponential map `ℝ^N → ℝ^N`, parameterizing the positive orthant `ℝ_+^N`. -/
def orthantExp (N : ℕ) (s : Fin N → ℝ) : Fin N → ℝ := fun i ↦ Real.exp (s i)

theorem orthantExp_def (N : ℕ) (s : Fin N → ℝ) :
    orthantExp N s = fun i ↦ Real.exp (s i) := by rfl

@[simp, grind =]
theorem orthantExp_apply (N : ℕ) (s : Fin N → ℝ) (i : Fin N) :
    orthantExp N s i = Real.exp (s i) := by rfl

/-- `orthantExp N` is continuous. -/
@[fun_prop]
theorem continuous_orthantExp (N : ℕ) : Continuous (orthantExp N) := by
  rw [continuous_pi_iff]; intro i; simp only [orthantExp_apply]; fun_prop

/-- `orthantExp N` is measurable. -/
@[fun_prop]
theorem measurable_orthantExp (N : ℕ) : Measurable (orthantExp N) :=
  (continuous_orthantExp N).measurable

/-- Coordinatewise logarithm `ℝ^N → ℝ^N`, inverse to `orthantExp N` on `{t | ∀ i, 0 < t i}`. -/
def orthantLog (N : ℕ) (t : Fin N → ℝ) : Fin N → ℝ := fun i ↦ Real.log (t i)

theorem orthantLog_def (N : ℕ) (t : Fin N → ℝ) :
    orthantLog N t = fun i ↦ Real.log (t i) := by rfl

@[simp, grind =]
theorem orthantLog_apply (N : ℕ) (t : Fin N → ℝ) (i : Fin N) :
    orthantLog N t i = Real.log (t i) := by rfl

/-- `orthantLog N` is measurable. -/
@[fun_prop]
theorem measurable_orthantLog (N : ℕ) : Measurable (orthantLog N) := by
  rw [measurable_pi_iff]; intro i; simp only [orthantLog_apply]; fun_prop

@[simp, grind =]
theorem orthantLog_orthantExp (N : ℕ) (s : Fin N → ℝ) :
    orthantLog N (orthantExp N s) = s := by ext i; simp

/-- Left inverse of `orthantLog N` on the positive orthant. -/
theorem orthantExp_orthantLog {N : ℕ} {t : Fin N → ℝ} (ht : ∀ i, 0 < t i) :
    orthantExp N (orthantLog N t) = t := by ext i; exact Real.exp_log (ht i)

/-- Strict positivity of coordinates in the image of `orthantExp N`. -/
theorem orthantExp_pos (N : ℕ) (s : Fin N → ℝ) (i : Fin N) : 0 < orthantExp N s i :=
  Real.exp_pos (s i)

/-- `orthantExp N` is an open topological embedding of `ℝ^N` onto `{t | ∀ i, 0 < t i}`. -/
theorem isOpenEmbedding_orthantExp (N : ℕ) : IsOpenEmbedding (orthantExp N) :=
  Topology.IsOpenEmbedding.piMap fun _ : Fin N ↦
    isOpen_Ioi.isOpenEmbedding_subtypeVal.comp Real.expOrderIso.toHomeomorph.isOpenEmbedding

/-- `orthantExp N` is a measurable embedding. -/
theorem measurableEmbedding_orthantExp (N : ℕ) : MeasurableEmbedding (orthantExp N) :=
  (isOpenEmbedding_orthantExp N).measurableEmbedding

/-- Multiplicative Haar measure `∏ i, dt_i / t_i` on the positive orthant `ℝ_+^N ⊂ ℝ^N`, defined
as the pushforward of Lebesgue measure on `ℝ^N` under `orthantExp N`. -/
def posOrthantHaar (N : ℕ) : Measure (Fin N → ℝ) := Measure.map (orthantExp N) volume

theorem posOrthantHaar_def (N : ℕ) :
    posOrthantHaar N = Measure.map (orthantExp N) volume := by rfl

/-- `posOrthantHaar N` assigns zero measure to the complement of `{t | ∀ i, 0 < t i}`. -/
theorem posOrthantHaar_compl_eq_zero (N : ℕ) :
    posOrthantHaar N {t : Fin N → ℝ | ∀ i, 0 < t i}ᶜ = 0 := by
  have hopen : IsOpen {t : Fin N → ℝ | ∀ i, 0 < t i} :=
    isOpen_pi_iff.mpr fun t ht ↦
      ⟨Finset.univ, fun _ ↦ Ioi 0, fun i _ ↦ ⟨isOpen_Ioi, ht i⟩, fun y hy i ↦ hy i (by simp)⟩
  rw [posOrthantHaar_def, Measure.map_apply (measurable_orthantExp N) hopen.measurableSet.compl]
  have hempty : orthantExp N ⁻¹' {t : Fin N → ℝ | ∀ i, 0 < t i}ᶜ = ∅ := by
    ext s; simp [Real.exp_pos]
  simp [hempty]

/-- Almost every point with respect to `posOrthantHaar N` has strictly positive coordinates. -/
theorem ae_posOrthantHaar_pos (N : ℕ) : ∀ᵐ t ∂(posOrthantHaar N), ∀ i, 0 < t i :=
  ae_iff.mpr (posOrthantHaar_compl_eq_zero N)

/-- Lower Lebesgue integral with respect to `posOrthantHaar N` pulls back to `volume`. -/
theorem lintegral_posOrthantHaar_eq_volume_exp (N : ℕ) (g : (Fin N → ℝ) → ℝ≥0∞) :
    ∫⁻ t, g t ∂(posOrthantHaar N) = ∫⁻ s, g (orthantExp N s) ∂volume :=
  (measurableEmbedding_orthantExp N).lintegral_map g

/-- Integrability with respect to `posOrthantHaar N` pulls back along `orthantExp N`. -/
theorem integrable_posOrthantHaar_iff {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    (G : (Fin N → ℝ) → E) :
    Integrable G (posOrthantHaar N) ↔ Integrable (fun s ↦ G (orthantExp N s)) volume :=
  (measurableEmbedding_orthantExp N).integrable_map_iff

/-- Bochner integral with respect to `posOrthantHaar N` pulls back to `volume`. -/
theorem integral_posOrthantHaar_eq_volume_exp {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : (Fin N → ℝ) → E) :
    ∫ t, G t ∂(posOrthantHaar N) = ∫ s, G (orthantExp N s) ∂volume :=
  (measurableEmbedding_orthantExp N).integral_map G

/-- Explicit Lebesgue density formula `∏ i, dt_i / t_i` for `posOrthantHaar N` on the positive
orthant `{t | ∀ i, 0 < t i}`. -/
theorem posOrthantHaar_eq_withDensity (N : ℕ) :
    posOrthantHaar N =
      (volume.restrict {t : Fin N → ℝ | ∀ i, 0 < t i}).withDensity
        (fun t ↦ ENNReal.ofReal (∏ i, (t i)⁻¹)) := by
  set S : Set (Fin N → ℝ) := {t : Fin N → ℝ | ∀ i, 0 < t i}
  have hSopen : IsOpen S := isOpen_pi_iff.mpr fun t ht ↦
    ⟨Finset.univ, fun _ ↦ Ioi 0, fun i _ ↦ ⟨isOpen_Ioi, ht i⟩, fun y hy i ↦ hy i (by simp)⟩
  let f' : (Fin N → ℝ) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    fun t ↦ ContinuousLinearMap.pi fun i ↦ (t i)⁻¹ • ContinuousLinearMap.proj i
  have hf' : ∀ t ∈ S, HasFDerivWithinAt (orthantLog N) (f' t) S t := fun t ht ↦
    (hasFDerivAt_pi.mpr fun i ↦ ((Real.hasDerivAt_log (ht i).ne').comp_hasFDerivAt t
      (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt).congr_fderiv
      (by ext v; simp [mul_comm])).hasFDerivWithinAt
  have hinj : InjOn (orthantLog N) S := fun t₁ ht₁ t₂ ht₂ h ↦ by
    rw [← orthantExp_orthantLog ht₁, ← orthantExp_orthantLog ht₂, h]
  have himg : orthantLog N '' S = univ := by
    ext s; exact ⟨fun _ ↦ mem_univ s, fun _ ↦
      ⟨orthantExp N s, orthantExp_pos N s, orthantLog_orthantExp N s⟩⟩
  have hdet (t : Fin N → ℝ) (ht : t ∈ S) : |(f' t).det| = ∏ i, (t i)⁻¹ := by
    have hlin : (f' t).toLinearMap = LinearMap.pi (fun i : Fin N ↦
        ((t i)⁻¹ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp (LinearMap.proj i)) := by ext v i; simp [f']
    have hd : (f' t).det = ∏ i, (t i)⁻¹ := by
      rw [ContinuousLinearMap.det, hlin, LinearMap.det_pi]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    rw [hd, abs_of_pos (Finset.prod_pos fun i _ ↦ inv_pos.mpr (ht i))]
  have hjac := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure (Fin N → ℝ)))
    hSopen.measurableSet.nullMeasurableSet hf' hinj
  rw [himg, Measure.restrict_univ] at hjac
  rw [withDensity_congr_ae <| (ae_restrict_iff' hSopen.measurableSet).mpr <|
    Eventually.of_forall fun t ht ↦ congrArg ENNReal.ofReal (hdet t ht)] at hjac
  conv_lhs => rw [posOrthantHaar_def, ← hjac]
  rw [Measure.map_map (measurable_orthantExp N) (measurable_orthantLog N)]
  have hae : (orthantExp N ∘ orthantLog N) =ᵐ[(volume.restrict S).withDensity
      (fun t ↦ ENNReal.ofReal (∏ i, (t i)⁻¹))] id :=
    (withDensity_absolutelyContinuous _ _).ae_eq <|
      (ae_restrict_iff' hSopen.measurableSet).mpr <|
        Eventually.of_forall fun t ht ↦ orthantExp_orthantLog ht
  rw [Measure.map_congr hae, Measure.map_id]

/-- Multiplicative scaling invariance of `posOrthantHaar N` under coordinatewise multiplication
by `i ↦ exp (y i)`. -/
theorem map_mul_exp_posOrthantHaar {N : ℕ} (y : Fin N → ℝ) :
    Measure.map (fun t i ↦ Real.exp (y i) * t i) (posOrthantHaar N) = posOrthantHaar N := by
  have hmeas1 : Measurable (fun t : Fin N → ℝ ↦ fun i ↦ Real.exp (y i) * t i) := by fun_prop
  rw [posOrthantHaar_def, Measure.map_map hmeas1 (measurable_orthantExp N)]
  have hcomp : ((fun t : Fin N → ℝ ↦ fun i ↦ Real.exp (y i) * t i) ∘ orthantExp N) =
      orthantExp N ∘ (fun s ↦ y + s) := by ext s i; simp [Real.exp_add]
  rw [hcomp, ← Measure.map_map (measurable_orthantExp N) (by fun_prop),
    (measurePreserving_add_left volume y).map_eq]

end OrthantHaar

section FiberMeasure

/-- Continuous linear version of `toricProj m` between Euclidean `L²` spaces. -/
def toricEuclidProj {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    ((toricProj m).comp (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap))

theorem toricEuclidProj_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    toricEuclidProj m = LinearMap.toContinuousLinearMap
      ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
        ((toricProj m).comp (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toLinearMap)) := by rfl

@[simp, grind =]
theorem ofLp_toricEuclidProj {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (s : EuclideanSpace ℝ (Fin N)) : (toricEuclidProj m s).ofLp = toricProj m s.ofLp := by rfl

@[simp, grind =]
theorem toricEuclidProj_toLp {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (s : Fin N → ℝ) :
    toricEuclidProj m (WithLp.toLp 2 s) = WithLp.toLp 2 (toricProj m s) := by rfl

/-- Surjectivity equivalence between `toricEuclidProj m` and `toricProj m`. -/
theorem surjective_toricEuclidProj_iff {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    Function.Surjective (toricEuclidProj m) ↔ Function.Surjective (toricProj m) :=
  ⟨fun h x ↦ let ⟨s, hs⟩ := h (WithLp.toLp 2 x); ⟨s.ofLp, congrArg WithLp.ofLp hs⟩,
   fun h y ↦ let ⟨s, hs⟩ := h y.ofLp; ⟨WithLp.toLp 2 s, by simp [hs]⟩⟩

/-- Constant coarea Jacobian factor `‖det (toricEuclidProj m)†‖` of `toricEuclidProj m`. -/
def toricJacobian {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) : ℝ :=
  (toricEuclidProj m : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).adjoint.normDet

theorem toricJacobian_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    toricJacobian m =
      (toricEuclidProj m :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).adjoint.normDet := by rfl

/-- Nonnegativity of `toricJacobian m`. -/
theorem toricJacobian_nonneg {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) : 0 ≤ toricJacobian m :=
  LinearMap.normDet_nonneg _

/-- `toricJacobian m` is strictly positive if and only if `toricProj m` is surjective. -/
@[simp, grind =]
theorem toricJacobian_pos_iff {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    0 < toricJacobian m ↔ Function.Surjective (toricProj m) := by
  rw [toricJacobian_def, LinearMap.normDet_adjoint_pos_iff]
  exact surjective_toricEuclidProj_iff m

/-- Canonical Moore--Penrose continuous linear lift `ℝ^n →L[ℝ] ℝ^N` given by `mᵀ (m mᵀ)⁻¹`. -/
def toricRightInv {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) :=
  let A : Matrix (Fin n) (Fin N) ℝ := m.map (Nat.cast : ℕ → ℝ)
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A.transpose * (A * A.transpose)⁻¹))

theorem toricRightInv_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) :
    toricRightInv m =
      let A : Matrix (Fin n) (Fin N) ℝ := m.map (Nat.cast : ℕ → ℝ)
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A.transpose * (A * A.transpose)⁻¹)) := by
  rfl

/-- When `toricProj m` is surjective, `toricRightInv m` is a right inverse to `toricProj m`. -/
theorem toricProj_toricRightInv {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (x : Fin n → ℝ) :
    toricProj m (toricRightInv m x) = x := by
  let A : Matrix (Fin n) (Fin N) ℝ := m.map (Nat.cast : ℕ → ℝ)
  have hinj : Function.Injective (Matrix.toLin' (A * A.transpose)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    have hdot : (A.transpose *ᵥ y) ⬝ᵥ (A.transpose *ᵥ y) = 0 := by
      calc (A.transpose *ᵥ y) ⬝ᵥ (A.transpose *ᵥ y)
          = (y ᵥ* A) ⬝ᵥ (A.transpose *ᵥ y) := by rw [Matrix.mulVec_transpose]
        _ = y ⬝ᵥ ((A * A.transpose) *ᵥ y) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = 0 := by simp [show (A * A.transpose) *ᵥ y = 0 from hy]
    have hATy : A.transpose *ᵥ y = 0 := by
      ext j
      exact mul_self_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).mp hdot j (by simp)
    obtain ⟨v, rfl⟩ := hm y
    have hyy : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
      calc (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
          = (A.transpose *ᵥ (A *ᵥ v)) ⬝ᵥ v := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = 0 := by simp [toricProj_def, A] at hATy ⊢; simp [hATy]
    ext α
    exact mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun β _ ↦ mul_self_nonneg _).mp hyy α (by simp)
  have hunit : IsUnit (A * A.transpose).det := by
    rw [← LinearMap.det_toLin']
    exact (LinearEquiv.ofBijective _
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).isUnit_det'
  change A *ᵥ ((A.transpose * (A * A.transpose)⁻¹) *ᵥ x) = x
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Canonical basis-free `(N - n)`-dimensional affine coarea measure on the logarithmic fiber
`{s : Fin N → ℝ | toricProj m s = x}`, normalized by `(toricJacobian m)⁻¹`. -/
def toricLogFiberMeasure {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ) :
    Measure (Fin N → ℝ) :=
  ENNReal.ofReal (toricJacobian m)⁻¹ •
    ((μHE[N - n].restrict (toricEuclidProj m ⁻¹' {WithLp.toLp 2 x})).map WithLp.ofLp)

theorem toricLogFiberMeasure_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ) :
    toricLogFiberMeasure m x =
      ENNReal.ofReal (toricJacobian m)⁻¹ •
        ((μHE[N - n].restrict (toricEuclidProj m ⁻¹' {WithLp.toLp 2 x})).map WithLp.ofLp) := by
  rfl

/-- Canonical Dirac-delta mirror fiber measure `ω_q = ∏ α, δ(f_α) ∏ i, dt_i / t_i` on `ℝ_+^N`,
defined as the pushforward of `toricLogFiberMeasure m x` under `orthantExp N`. -/
def toricDeltaMeasure {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ) :
    Measure (Fin N → ℝ) :=
  Measure.map (orthantExp N) (toricLogFiberMeasure m x)

theorem toricDeltaMeasure_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ) :
    toricDeltaMeasure m x = Measure.map (orthantExp N) (toricLogFiberMeasure m x) := by rfl

/-- Mirror fiber constraint map `f_α(t) = exp (-x_α) * (∏ j, t_j ^ m_{α,j}) - 1`. -/
def toricConstraint {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ)
    (t : Fin N → ℝ) : Fin n → ℝ :=
  fun α ↦ Real.exp (-x α) * (∏ j, (t j) ^ (m α j)) - 1

theorem toricConstraint_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ)
    (t : Fin N → ℝ) :
    toricConstraint m x t = fun α ↦ Real.exp (-x α) * (∏ j, (t j) ^ (m α j)) - 1 := by rfl

@[simp, grind =]
theorem toricConstraint_apply {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ)
    (t : Fin N → ℝ) (α : Fin n) :
    toricConstraint m x t α = Real.exp (-x α) * (∏ j, (t j) ^ (m α j)) - 1 := by rfl

/-- Monomials along `orthantExp N s` evaluate to exponentials of `toricProj m s`. -/
theorem prod_orthantExp_pow {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (s : Fin N → ℝ) (α : Fin n) :
    ∏ j, (orthantExp N s j) ^ (m α j) = Real.exp (toricProj m s α) := by
  rw [toricProj_apply, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [orthantExp_apply, ← Real.exp_nat_mul]

/-- In logarithmic coordinates `orthantExp N s`, `toricConstraint m x` evaluates to
`exp (toricProj m s α - x α) - 1`. -/
@[grind =]
theorem toricConstraint_orthantExp {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ)
    (s : Fin N → ℝ) (α : Fin n) :
    toricConstraint m x (orthantExp N s) α = Real.exp (toricProj m s α - x α) - 1 := by
  rw [toricConstraint_apply, prod_orthantExp_pow, ← Real.exp_add]; ring_nf

/-- Closed topological embedding of the Euclidean kernel of `toricEuclidProj m` into `ℝ^N`
by affine translation by `s₀`. -/
theorem isClosedEmbedding_add_ker {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (s₀ : EuclideanSpace ℝ (Fin N)) :
    IsClosedEmbedding
      (fun u : LinearMap.ker (toricEuclidProj m :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ↦ (s₀ + u.1).ofLp) := by
  have : CompleteSpace (LinearMap.ker (toricEuclidProj m :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  exact (EuclideanSpace.equiv (Fin N) ℝ).toHomeomorph.isClosedEmbedding.comp
    ((isometry_add_left s₀).comp isometry_subtype_coe).isClosedEmbedding

/-- **Kernel subspace parametrization of `toricLogFiberMeasure`.** For any lift `s₀` with
`toricEuclidProj m s₀ = WithLp.toLp 2 x` and surjective `toricProj m`, `toricLogFiberMeasure m x`
is `(toricJacobian m)⁻¹` times the pushforward of Lebesgue `volume` on `ker (toricEuclidProj m)`
along `u ↦ (s₀ + u.1).ofLp`. -/
theorem toricLogFiberMeasure_eq_smul_map_ker {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) {x : Fin n → ℝ}
    {s₀ : EuclideanSpace ℝ (Fin N)} (hs₀ : toricEuclidProj m s₀ = WithLp.toLp 2 x) :
    toricLogFiberMeasure m x =
      ENNReal.ofReal (toricJacobian m)⁻¹ •
        Measure.map
          (fun u : LinearMap.ker (toricEuclidProj m :
              EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ↦ (s₀ + u.1).ofLp)
          volume := by
  let L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (toricEuclidProj m).toLinearMap
  have hdim : Module.finrank ℝ (LinearMap.ker L) = N - n := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr ((surjective_toricEuclidProj_iff m).mpr hm), finrank_top,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrk
    omega
  let φ : LinearMap.ker L → EuclideanSpace ℝ (Fin N) := fun u ↦ s₀ + u.1
  have hφ : Isometry φ := (isometry_add_left s₀).comp isometry_subtype_coe
  have hrange : Set.range φ = toricEuclidProj m ⁻¹' {WithLp.toLp 2 x} := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨⟨y - s₀, ?_⟩, add_sub_cancel s₀ y⟩⟩
    · rintro ⟨u, rfl⟩
      have hu : toricEuclidProj m u.1 = 0 := u.2
      simp [φ, map_add, hs₀, hu]
    · change toricEuclidProj m (y - s₀) = 0; rw [map_sub, hy, hs₀, sub_self]
  have : CompleteSpace (LinearMap.ker L) :=
    (Submodule.isClosed_of_finiteDimensional _).completeSpace_coe
  rw [toricLogFiberMeasure_def, ← hdim, ← hrange, ← hφ.map_euclideanHausdorffMeasure,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    Measure.map_map (PiLp.volume_preserving_ofLp (Fin N)).measurable hφ.continuous.measurable]
  rfl

/-- Bochner integral over `toricLogFiberMeasure m x` parameterized by `ker (toricEuclidProj m)`. -/
theorem integral_toricLogFiberMeasure_eq {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) {x : Fin n → ℝ} {s₀ : Fin N → ℝ}
    (hs₀ : toricProj m s₀ = x) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : (Fin N → ℝ) → E) :
    ∫ s, H s ∂(toricLogFiberMeasure m x) =
      (toricJacobian m)⁻¹ •
        ∫ u : LinearMap.ker (toricEuclidProj m :
            EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
          H (s₀ + u.1.ofLp) ∂volume := by
  rw [toricLogFiberMeasure_eq_smul_map_ker hm (show toricEuclidProj m (WithLp.toLp 2 s₀) =
      WithLp.toLp 2 x by simp [hs₀]), integral_smul_measure,
    (isClosedEmbedding_add_ker m (WithLp.toLp 2 s₀)).measurableEmbedding.integral_map,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (toricJacobian_nonneg m))]
  rfl

/-- Integrability over `toricLogFiberMeasure m x` is equivalent to integrability on
`ker (toricEuclidProj m)`. -/
theorem integrable_toricLogFiberMeasure_iff {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) {x : Fin n → ℝ} {s₀ : Fin N → ℝ}
    (hs₀ : toricProj m s₀ = x) {E : Type*} [NormedAddCommGroup E] (H : (Fin N → ℝ) → E) :
    Integrable H (toricLogFiberMeasure m x) ↔
      Integrable (fun u : LinearMap.ker (toricEuclidProj m :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ↦ H (s₀ + u.1.ofLp))
        volume := by
  have hc0 : ENNReal.ofReal (toricJacobian m)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr ((toricJacobian_pos_iff m).mpr hm))
  rw [toricLogFiberMeasure_eq_smul_map_ker hm (show toricEuclidProj m (WithLp.toLp 2 s₀) =
      WithLp.toLp 2 x by simp [hs₀]), integrable_smul_measure hc0 ENNReal.ofReal_ne_top,
    (isClosedEmbedding_add_ker m (WithLp.toLp 2 s₀)).measurableEmbedding.integrable_map_iff]
  rfl

/-- Bochner integral over `toricDeltaMeasure m x` pulls back to `toricLogFiberMeasure m x` via
`orthantExp N`. -/
theorem integral_toricDeltaMeasure_eq_logFiber {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (x : Fin n → ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : (Fin N → ℝ) → E) :
    ∫ t, G t ∂(toricDeltaMeasure m x) =
      ∫ s, G (orthantExp N s) ∂(toricLogFiberMeasure m x) := by
  rw [toricDeltaMeasure_def, (measurableEmbedding_orthantExp N).integral_map]

/-- Bochner integral over `toricDeltaMeasure m x` parameterized by `ker (toricEuclidProj m)`. -/
theorem integral_toricDeltaMeasure_eq_ker {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) {x : Fin n → ℝ} {s₀ : Fin N → ℝ}
    (hs₀ : toricProj m s₀ = x) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : (Fin N → ℝ) → E) :
    ∫ t, G t ∂(toricDeltaMeasure m x) =
      (toricJacobian m)⁻¹ •
        ∫ u : LinearMap.ker (toricEuclidProj m :
            EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
          G (orthantExp N (s₀ + u.1.ofLp)) ∂volume := by
  rw [integral_toricDeltaMeasure_eq_logFiber, integral_toricLogFiberMeasure_eq hm hs₀]

/-- Integrability over `toricDeltaMeasure m x` is equivalent to integrability on
`ker (toricEuclidProj m)`. -/
theorem integrable_toricDeltaMeasure_iff_ker {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) {x : Fin n → ℝ} {s₀ : Fin N → ℝ}
    (hs₀ : toricProj m s₀ = x) {E : Type*} [NormedAddCommGroup E] (G : (Fin N → ℝ) → E) :
    Integrable G (toricDeltaMeasure m x) ↔
      Integrable (fun u : LinearMap.ker (toricEuclidProj m :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ↦
        G (orthantExp N (s₀ + u.1.ofLp))) volume := by
  rw [toricDeltaMeasure_def, (measurableEmbedding_orthantExp N).integrable_map_iff,
    integrable_toricLogFiberMeasure_iff hm hs₀]
  rfl

/-- Almost every point with respect to `toricLogFiberMeasure m x` lies in the affine fiber
`toricProj m s = x`. -/
theorem ae_toricLogFiberMeasure {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ) :
    ∀ᵐ s ∂(toricLogFiberMeasure m x), toricProj m s = x := by
  have hmeas : MeasurableSet {s : Fin N → ℝ | toricProj m s = x} :=
    isClosed_singleton.measurableSet.preimage
      (LinearMap.continuous_of_finiteDimensional _).measurable
  have hm_ofLp := (PiLp.volume_preserving_ofLp (Fin N)).measurable
  refine ae_iff.mpr ?_
  change toricLogFiberMeasure m x {s : Fin N → ℝ | toricProj m s = x}ᶜ = 0
  rw [toricLogFiberMeasure_def, smul_apply, Measure.map_apply hm_ofLp hmeas.compl,
    Measure.restrict_apply (hmeas.compl.preimage hm_ofLp)]
  have hempty : WithLp.ofLp ⁻¹' {s : Fin N → ℝ | toricProj m s = x}ᶜ ∩
      toricEuclidProj m ⁻¹' {WithLp.toLp 2 x} = ∅ :=
    eq_empty_of_forall_notMem fun u ⟨hu1, hu2⟩ ↦ hu1 (congrArg WithLp.ofLp hu2)
  rw [hempty, measure_empty, smul_zero]

/-- **Support on the positive mirror fiber `Y_q^+` (a.e. form).** Almost every `t` with respect
to `toricDeltaMeasure m x` has strictly positive coordinates and satisfies
`∏ j, t_j ^ m_{α,j} = exp (x_α)` for every `α`. -/
theorem ae_toricDeltaMeasure {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ) :
    ∀ᵐ t ∂(toricDeltaMeasure m x),
      (∀ i, 0 < t i) ∧ ∀ α, ∏ j, (t j) ^ (m α j) = Real.exp (x α) := by
  set M := {t : Fin N → ℝ | (∀ i, 0 < t i) ∧ ∀ α, ∏ j, (t j) ^ (m α j) = Real.exp (x α)}
  have h1 : MeasurableSet {t : Fin N → ℝ | ∀ i, 0 < t i} := by
    have hopen : IsOpen {t : Fin N → ℝ | ∀ i, 0 < t i} :=
      isOpen_pi_iff.mpr fun t (ht : ∀ i, 0 < t i) ↦ ⟨Finset.univ, fun _ ↦ Ioi 0,
        fun i _ ↦ ⟨isOpen_Ioi, ht i⟩, fun y hy i ↦ hy i (Finset.mem_univ i)⟩
    exact hopen.measurableSet
  have h2 : MeasurableSet {t : Fin N → ℝ | ∀ α, ∏ j, (t j) ^ (m α j) = Real.exp (x α)} := by
    have heq : {t : Fin N → ℝ | ∀ α, ∏ j, (t j) ^ (m α j) = Real.exp (x α)} =
        (fun t α ↦ ∏ j, (t j) ^ (m α j)) ⁻¹' {fun α ↦ Real.exp (x α)} := by
      ext t; simp [funext_iff]
    exact heq ▸ (isClosed_singleton.preimage (by fun_prop)).measurableSet
  have hmeas : MeasurableSet M := h1.inter h2
  have hzero : toricLogFiberMeasure m x {s : Fin N → ℝ | toricProj m s = x}ᶜ = 0 :=
    ae_iff.mp (ae_toricLogFiberMeasure m x)
  refine ae_iff.mpr ?_
  change toricDeltaMeasure m x Mᶜ = 0
  rw [toricDeltaMeasure_def, Measure.map_apply (measurable_orthantExp N) hmeas.compl]
  refine measure_mono_null (fun s hs ↦ ?_) hzero
  intro hxs
  exact hs ⟨orthantExp_pos N s, fun α ↦ by rw [prod_orthantExp_pow, hxs]⟩

/-- Almost every `t` with respect to `toricDeltaMeasure m x` annihilates `toricConstraint m x`. -/
theorem ae_toricConstraint_eq_zero {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (x : Fin n → ℝ) :
    ∀ᵐ t ∂(toricDeltaMeasure m x), toricConstraint m x t = 0 := by
  filter_upwards [ae_toricDeltaMeasure m x] with t ⟨_, hprod⟩
  ext α
  rw [Pi.zero_apply, toricConstraint_apply, hprod α, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, sub_self]

/-- **Exact topological support of `toricDeltaMeasure m x` on the mirror fiber `Y_q^+`.** Under
surjectivity of `toricProj m` and column positivity `∀ j, ∃ α, 0 < m α j`, the topological
support `(toricDeltaMeasure m x).support` equals the positive mirror fiber
`{t | (∀ i, 0 < t i) ∧ ∀ α, ∏ j, (t j) ^ (m α j) = exp (x α)}`. -/
theorem support_toricDeltaMeasure {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j) (x : Fin n → ℝ) :
    (toricDeltaMeasure m x).support =
      {t : Fin N → ℝ | (∀ i, 0 < t i) ∧ ∀ α, ∏ j, (t j) ^ (m α j) = Real.exp (x α)} := by
  set M := {t : Fin N → ℝ | (∀ i, 0 < t i) ∧ ∀ α, ∏ j, (t j) ^ (m α j) = Real.exp (x α)}
  have hM_eq :
      M = {t : Fin N → ℝ | (∀ i, 0 ≤ t i) ∧ ∀ α, ∏ j, (t j) ^ (m α j) = Real.exp (x α)} := by
    ext t
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ ?_, h2⟩⟩
    refine lt_of_le_of_ne (h1 j) fun hj0 ↦ ?_
    obtain ⟨α, hα⟩ := hm_pos j
    have hzero : ∏ k, (t k) ^ (m α k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by rw [← hj0, zero_pow (Nat.ne_of_gt hα)])
    linarith [h2 α, Real.exp_pos (x α)]
  have hM_closed : IsClosed M := by
    rw [hM_eq]
    have h1 : IsClosed {t : Fin N → ℝ | ∀ i, 0 ≤ t i} := by
      have heq1 : {t : Fin N → ℝ | ∀ i, 0 ≤ t i} = ⋂ i, (fun t : Fin N → ℝ ↦ t i) ⁻¹' Ici 0 := by
        ext t; simp
      exact heq1 ▸ isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
    have h2 : IsClosed {t : Fin N → ℝ | ∀ α, ∏ j, (t j) ^ (m α j) = Real.exp (x α)} := by
      have heq2 : {t : Fin N → ℝ | ∀ α, ∏ j, (t j) ^ (m α j) = Real.exp (x α)} =
          (fun t α ↦ ∏ j, (t j) ^ (m α j)) ⁻¹' {fun α ↦ Real.exp (x α)} := by
        ext t; simp [funext_iff]
      exact heq2 ▸ isClosed_singleton.preimage (by fun_prop)
    exact h1.inter h2
  refine Subset.antisymm (Measure.support_subset_of_isClosed hM_closed (ae_toricDeltaMeasure m x))
    ?_
  intro t ⟨ht_pos, ht_prod⟩
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨W, hWU, hWopen, htW⟩ := mem_nhds_iff.mp hU
  let s₀ : Fin N → ℝ := orthantLog N t
  have hs₀ : toricProj m s₀ = x := by
    ext α; apply Real.exp_injective
    rw [← prod_orthantExp_pow, orthantExp_orthantLog ht_pos, ht_prod α]
  have hs₀' : toricEuclidProj m (WithLp.toLp 2 s₀) = WithLp.toLp 2 x := by simp [hs₀]
  let K := LinearMap.ker
    (toricEuclidProj m : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  let ψ : K → (Fin N → ℝ) := fun u ↦ orthantExp N (s₀ + u.1.ofLp)
  have hψ_cont : Continuous ψ := by
    change Continuous (fun u : K ↦ orthantExp N (s₀ + WithLp.ofLp u.1)); fun_prop
  have h0 : (0 : K) ∈ ψ ⁻¹' W := by
    change orthantExp N (s₀ + (0 : EuclideanSpace ℝ (Fin N)).ofLp) ∈ W
    simpa [s₀, orthantExp_orthantLog ht_pos] using htW
  have hVpos : 0 < (volume : Measure K) (ψ ⁻¹' W) :=
    (hWopen.preimage hψ_cont).measure_pos volume ⟨0, h0⟩
  have hcpos : 0 < ENNReal.ofReal (toricJacobian m)⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr ((toricJacobian_pos_iff m).mpr hm))
  have hWpos : 0 < toricDeltaMeasure m x W := by
    rw [toricDeltaMeasure_def, toricLogFiberMeasure_eq_smul_map_ker hm hs₀',
      Measure.map_smul _ (measurable_orthantExp N).aemeasurable,
      Measure.map_map (measurable_orthantExp N)
        (isClosedEmbedding_add_ker m _).continuous.measurable, smul_apply, smul_eq_mul]
    change 0 < ENNReal.ofReal (toricJacobian m)⁻¹ * (Measure.map ψ volume) W
    rw [Measure.map_apply hψ_cont.measurable hWopen.measurableSet]
    exact ENNReal.mul_pos hcpos.ne' hVpos.ne'
  exact lt_of_lt_of_le hWpos (measure_mono hWU)

/-- Every point `t` in `(toricDeltaMeasure m x).support` satisfies positivity, the monomial
relations, and `toricConstraint m x t α = 0`. -/
theorem mem_support_toricDeltaMeasure_iff {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j) {x : Fin n → ℝ}
    {t : Fin N → ℝ} :
    t ∈ (toricDeltaMeasure m x).support ↔
      (∀ i, 0 < t i) ∧ ∀ α, toricConstraint m x t α = 0 := by
  rw [support_toricDeltaMeasure hm hm_pos x]
  refine ⟨fun ⟨hpos, hprod⟩ ↦ ⟨hpos, fun α ↦ ?_⟩, fun ⟨hpos, hcon⟩ ↦ ⟨hpos, fun α ↦ ?_⟩⟩
  · rw [toricConstraint_apply, hprod α, ← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_self]
  · have h := hcon α; rw [toricConstraint_apply, sub_eq_zero] at h
    calc ∏ j, (t j) ^ (m α j)
        = Real.exp (x α) * (Real.exp (-x α) * ∏ j, (t j) ^ (m α j)) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (x α) := by rw [h, mul_one]

/-- **Translation equivariance of `toricLogFiberMeasure`.** Translating by `y : Fin N → ℝ` maps
`toricLogFiberMeasure m x` to `toricLogFiberMeasure m (x + toricProj m y)`. -/
theorem map_add_right_toricLogFiberMeasure {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (x : Fin n → ℝ) (y : Fin N → ℝ) :
    Measure.map (fun s ↦ s + y) (toricLogFiberMeasure m x) =
      toricLogFiberMeasure m (x + toricProj m y) := by
  have hm_add : Measurable (fun s : Fin N → ℝ ↦ s + y) := by fun_prop
  rw [toricLogFiberMeasure_def, toricLogFiberMeasure_def, Measure.map_smul _ hm_add.aemeasurable]
  congr 1; ext A hA
  have hm_ofLp := (PiLp.volume_preserving_ofLp (Fin N)).measurable
  rw [Measure.map_map hm_add hm_ofLp, Measure.map_apply (hm_add.comp hm_ofLp) hA,
    Measure.map_apply hm_ofLp hA, Measure.restrict_apply (hA.preimage (hm_add.comp hm_ofLp)),
    Measure.restrict_apply (hA.preimage hm_ofLp)]
  let τ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun u ↦ u + WithLp.toLp 2 y
  have hτ_range : Set.range τ = univ :=
    eq_univ_of_forall fun u ↦ ⟨u - WithLp.toLp 2 y, sub_add_cancel _ _⟩
  have hpre := (isometry_add_right (WithLp.toLp 2 y)).euclideanHausdorffMeasure_preimage
    (d := N - n) (WithLp.ofLp ⁻¹' A ∩ toricEuclidProj m ⁻¹' {WithLp.toLp 2 (x + toricProj m y)})
  rw [show (Set.range fun u : EuclideanSpace ℝ (Fin N) ↦ u + WithLp.toLp 2 y) = Set.univ from
    hτ_range, inter_univ] at hpre
  rw [← hpre]; congr 1; ext u
  simp only [mem_inter_iff, mem_preimage, Function.comp_apply, mem_singleton_iff,
    WithLp.ofLp_add, map_add, toricEuclidProj_toLp, WithLp.toLp_add]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rw [h2]⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, add_right_cancel h2⟩⟩

/-- **Multiplicative scaling equivariance of `toricDeltaMeasure`.** Coordinatewise scaling by
`exp ∘ y` maps `toricDeltaMeasure m x` to `toricDeltaMeasure m (x + toricProj m y)`. -/
theorem map_mul_exp_toricDeltaMeasure {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (x : Fin n → ℝ) (y : Fin N → ℝ) :
    Measure.map (fun t i ↦ Real.exp (y i) * t i) (toricDeltaMeasure m x) =
      toricDeltaMeasure m (x + toricProj m y) := by
  have hm_mul : Measurable (fun t : Fin N → ℝ ↦ fun i ↦ Real.exp (y i) * t i) := by fun_prop
  rw [toricDeltaMeasure_def, toricDeltaMeasure_def, ← map_add_right_toricLogFiberMeasure,
    Measure.map_map hm_mul (measurable_orthantExp N),
    Measure.map_map (measurable_orthantExp N) (by fun_prop)]
  congr 1; ext s i; simp [Real.exp_add, mul_comm]

/-- Kernel translation invariance of `toricLogFiberMeasure m x`. -/
theorem map_add_right_toricLogFiberMeasure_of_mem_ker {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (x : Fin n → ℝ) {v : Fin N → ℝ} (hv : v ∈ LinearMap.ker (toricProj m)) :
    Measure.map (fun s ↦ s + v) (toricLogFiberMeasure m x) = toricLogFiberMeasure m x := by
  rw [map_add_right_toricLogFiberMeasure, (LinearMap.mem_ker.mp hv : toricProj m v = 0), add_zero]

/-- Kernel scaling invariance of `toricDeltaMeasure m x`. -/
theorem map_mul_exp_toricDeltaMeasure_of_mem_ker {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (x : Fin n → ℝ) {v : Fin N → ℝ} (hv : v ∈ LinearMap.ker (toricProj m)) :
    Measure.map (fun t i ↦ Real.exp (v i) * t i) (toricDeltaMeasure m x) =
      toricDeltaMeasure m x := by
  rw [map_mul_exp_toricDeltaMeasure, (LinearMap.mem_ker.mp hv : toricProj m v = 0), add_zero]

/-- **Lower Lebesgue coarea disintegration for `toricLogFiberMeasure`.** -/
theorem lintegral_volume_eq_lintegral_toricLogFiberMeasure {n N : ℕ}
    {m : Matrix (Fin n) (Fin N) ℕ} (hm : Function.Surjective (toricProj m))
    {g : (Fin N → ℝ) → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ s, g s ∂volume = ∫⁻ x, (∫⁻ s, g s ∂(toricLogFiberMeasure m x)) ∂volume := by
  let L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (toricEuclidProj m).toLinearMap
  have hpos : 0 < toricJacobian m := (toricJacobian_pos_iff m).mpr hm
  have hpN := PiLp.volume_preserving_ofLp (Fin N)
  have hpn := PiLp.volume_preserving_toLp (Fin n)
  have hem_ofLp : MeasurableEmbedding (@WithLp.ofLp 2 (Fin N → ℝ)) :=
    (EuclideanSpace.equiv (Fin N) ℝ).toHomeomorph.measurableEmbedding
  have hem_toLp : MeasurableEmbedding (@WithLp.toLp 2 (Fin n → ℝ)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.measurableEmbedding
  have hgE : AEMeasurable (fun u : EuclideanSpace ℝ (Fin N) ↦ g u.ofLp) volume :=
    hg.comp_quasiMeasurePreserving hpN.quasiMeasurePreserving
  have hco := L.lintegral_setLIntegral_preimage_singleton hgE
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hco
  have hae_fib : AEMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∫⁻ u in L ⁻¹' {y}, g u.ofLp ∂μHE[N - n]) volume := by
    simpa [finrank_euclideanSpace_fin] using L.aemeasurable_setLIntegral_preimage_singleton hgE
  have hfib (x : Fin n → ℝ) : ∫⁻ s, g s ∂(toricLogFiberMeasure m x) =
      ENNReal.ofReal (toricJacobian m)⁻¹ *
        ∫⁻ u in L ⁻¹' {WithLp.toLp 2 x}, g u.ofLp ∂μHE[N - n] := by
    rw [toricLogFiberMeasure_def, lintegral_smul_measure, hem_ofLp.lintegral_map, smul_eq_mul]; rfl
  simp_rw [hfib]
  have hae_fib' : AEMeasurable
      (fun x : Fin n → ℝ ↦ ∫⁻ u in L ⁻¹' {WithLp.toLp 2 x}, g u.ofLp ∂μHE[N - n]) volume :=
    hae_fib.comp_quasiMeasurePreserving hpn.quasiMeasurePreserving
  rw [lintegral_const_mul'' _ hae_fib',
    hpn.lintegral_comp_emb hem_toLp (fun y ↦ ∫⁻ u in L ⁻¹' {y}, g u.ofLp ∂μHE[N - n]),
    hco, ← toricJacobian_def m, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul, hpN.lintegral_comp_emb hem_ofLp g]

/-- Linear homeomorphism splitting `ℝ^N` into `ℝ^n × ker (toricEuclidProj m)` via
`toricRightInv m`. -/
def toricSplitEquiv {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) :
    ((Fin n → ℝ) × LinearMap.ker (toricEuclidProj m :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) ≃L[ℝ] (Fin N → ℝ) :=
  let K := LinearMap.ker (toricEuclidProj m :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  let Φ : (Fin n → ℝ) × K →L[ℝ] (Fin N → ℝ) :=
    (toricRightInv m).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) K) +
      ((EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap.comp
        (Submodule.subtypeL K)).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) K)
  let Ψ : (Fin N → ℝ) →L[ℝ] (Fin n → ℝ) × K :=
    ContinuousLinearMap.prod (toricProj m).toContinuousLinearMap
      (LinearMap.codRestrict K
        ((EuclideanSpace.equiv (Fin N) ℝ).symm.toLinearMap.comp
          (LinearMap.id - (toricRightInv m).toLinearMap.comp (toricProj m)))
        (fun s ↦ by
          change toricEuclidProj m (WithLp.toLp 2 (s - toricRightInv m (toricProj m s))) = 0
          rw [toricEuclidProj_toLp, map_sub, toricProj_toricRightInv hm, sub_self,
            WithLp.toLp_zero])).toContinuousLinearMap
  { Φ.toLinearMap with
    invFun := Ψ
    left_inv := fun ⟨x, u⟩ ↦ by
      have hu : toricProj m u.1.ofLp = 0 :=
        congrArg WithLp.ofLp (u.2 : toricEuclidProj m u.1 = 0)
      have hu' : (EuclideanSpace.equiv (Fin N) ℝ) u.1 = u.1.ofLp := rfl
      ext1
      · simp [Φ, Ψ, hu', toricProj_toricRightInv hm x, hu]
      · apply Subtype.ext; ext j; simp [Φ, Ψ, hu', toricProj_toricRightInv hm x, hu]
    right_inv := fun s ↦ by ext j; simp [Φ, Ψ]
    continuous_toFun := Φ.continuous
    continuous_invFun := Ψ.continuous }

/-- Evaluation of `toricSplitEquiv hm` on `(x, u)`. -/
@[simp, grind =]
theorem toricSplitEquiv_apply {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (x : Fin n → ℝ)
    (u : LinearMap.ker (toricEuclidProj m :
      EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) :
    toricSplitEquiv hm (x, u) = toricRightInv m x + u.1.ofLp := by rfl

/-- Product-space measure decomposition of `volume` on `ℝ^N` along `toricSplitEquiv hm`. -/
theorem map_toricSplit_volume {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) :
    Measure.map (toricSplitEquiv hm)
      (ENNReal.ofReal (toricJacobian m)⁻¹ • (volume.prod volume)) = volume := by
  let K := LinearMap.ker (toricEuclidProj m :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  have hΦ_meas : Measurable (toricSplitEquiv hm) := (toricSplitEquiv hm).continuous.measurable
  ext S hS
  rw [Measure.map_apply hΦ_meas hS, smul_apply, smul_eq_mul,
    Measure.prod_apply (hS.preimage hΦ_meas)]
  have hco := lintegral_volume_eq_lintegral_toricLogFiberMeasure hm
    (measurable_one.indicator hS).aemeasurable
  rw [lintegral_indicator_one hS] at hco
  rw [hco]
  have hfib (x : Fin n → ℝ) : ∫⁻ s, S.indicator 1 s ∂(toricLogFiberMeasure m x) =
      ENNReal.ofReal (toricJacobian m)⁻¹ *
        (volume : Measure K) (Prod.mk x ⁻¹' ((toricSplitEquiv hm) ⁻¹' S)) := by
    have hs₀ : toricEuclidProj m (WithLp.toLp 2 (toricRightInv m x)) = WithLp.toLp 2 x := by
      simp [toricProj_toricRightInv hm x]
    rw [lintegral_indicator_one hS, toricLogFiberMeasure_eq_smul_map_ker hm hs₀,
      smul_apply, smul_eq_mul,
      Measure.map_apply (isClosedEmbedding_add_ker m _).continuous.measurable hS]
    rfl
  simp_rw [hfib]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left (hS.preimage hΦ_meas))]

/-- **Coarea / Fubini disintegration for `toricLogFiberMeasure`.** For any Bochner-integrable
`H : (Fin N → ℝ) → E`, the iterated fiber integral over `x` equals `∫ s, H s ∂volume`. -/
theorem integral_volume_eq_integral_toricLogFiberMeasure {n N : ℕ}
    {m : Matrix (Fin n) (Fin N) ℕ} (hm : Function.Surjective (toricProj m))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : (Fin N → ℝ) → E}
    (hH : Integrable H volume) :
    ∫ s, H s ∂volume = ∫ x, (∫ s, H s ∂(toricLogFiberMeasure m x)) ∂volume := by
  let K := LinearMap.ker (toricEuclidProj m :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
  let e := toricSplitEquiv hm
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hvol : Measure.map e (ENNReal.ofReal (toricJacobian m)⁻¹ • (volume.prod volume)) = volume :=
    map_toricSplit_volume hm
  have hpos : 0 < toricJacobian m := (toricJacobian_pos_iff m).mpr hm
  have hc0 : ENNReal.ofReal (toricJacobian m)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hpos)
  have hint_prod : Integrable (H ∘ e) (volume.prod volume) := by
    rw [← integrable_smul_measure hc0 ENNReal.ofReal_ne_top, ← he_emb.integrable_map_iff, hvol]
    exact hH
  calc ∫ s, H s ∂volume
      = ∫ s, H s ∂(Measure.map e (ENNReal.ofReal (toricJacobian m)⁻¹ • (volume.prod volume))) := by
        rw [hvol]
    _ = (toricJacobian m)⁻¹ • ∫ p : (Fin n → ℝ) × K, H (e p) ∂(volume.prod volume) := by
        rw [he_emb.integral_map, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)]
    _ = ∫ x, ((toricJacobian m)⁻¹ •
          ∫ u : K, H (toricRightInv m x + u.1.ofLp) ∂volume) ∂volume := by
        rw [MeasureTheory.integral_prod (fun p : (Fin n → ℝ) × K ↦ H (e p)) hint_prod,
          ← integral_smul]; rfl
    _ = ∫ x, (∫ s, H s ∂(toricLogFiberMeasure m x)) ∂volume := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [integral_toricLogFiberMeasure_eq hm (toricProj_toricRightInv hm x)]

/-- **Coarea / Fubini disintegration for `posOrthantHaar` along `toricDeltaMeasure`.** -/
theorem integral_posOrthantHaar_eq_integral_toricDeltaMeasure {n N : ℕ}
    {m : Matrix (Fin n) (Fin N) ℕ} (hm : Function.Surjective (toricProj m))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : (Fin N → ℝ) → E}
    (hG : Integrable G (posOrthantHaar N)) :
    ∫ t, G t ∂(posOrthantHaar N) = ∫ x, (∫ t, G t ∂(toricDeltaMeasure m x)) ∂volume := by
  have hH := (integrable_posOrthantHaar_iff G).mp hG
  rw [integral_posOrthantHaar_eq_volume_exp, integral_volume_eq_integral_toricLogFiberMeasure hm hH]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [integral_toricDeltaMeasure_eq_logFiber]

end FiberMeasure

end Papers.arxiv_2112_15013
