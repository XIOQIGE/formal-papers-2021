module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Canonical Coordinates and Natural Equation for Lorentz Surfaces in $\mathbb
   R^3_1$", arXiv:2111.10599, https://arxiv.org/abs/2111.10599. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.LorentzFrenet
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.ParametricHypersurface
public import TauCeti.Analysis.Calculus.SecondDerivative

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic

/-!
# Minkowski 3-Space Foundations for Lorentz Surfaces

This module develops the linear-algebraic, Lorentz-motion, isotropic-frame, and two-variable
calculus foundations in 3-dimensional Minkowski space $\mathbb{R}^3_1$ with signature
$(-, +, +)$, proved under standard Lean axioms.

## Main declarations

- Metric and cross product in $\mathbb{R}^3_1$: `minkowskiR31Sign`, `r31Inner`, `r31DualCLM`,
  `hasDerivAt_r31Inner`, `hasFDerivAt_r31Inner`, `fderiv_r31Inner_apply`,
  `coordPartialScalar_r31Inner`, `r31Cross`, `r31Inner_r31Cross`, `r31Inner_r31Cross_self`,
  `contDiff_r31Cross`, `hasDerivAt_r31Cross`, `coordPartial_r31Cross`.
- Lorentz linear maps and affine motions: `IsLorentzLinear`, `det_sq_eq_one_of_isLorentzLinear`,
  `det_eq_one_or_neg_one_of_isLorentzLinear`, `r31Cross_map_of_isLorentzLinear`,
  `exists_inv_of_isLorentzLinear`, `IsLorentzMotion`, `IsProperLorentzMotion`,
  `IsNonProperLorentzMotion`, `isLorentzMotion_iff_proper_or_nonProper`,
  `not_isProper_and_isNonProper`, `neg_isNonProperLorentzMotion`, `contDiff_of_isLorentzMotion`,
  `fderiv_of_isLorentzMotion`.
- Isotropic triples and frame alignment: `IsIsotropicTriple`,
  `IsIsotropicTriple.linearIndependent`, `IsIsotropicTriple.eq_expansion`,
  `IsIsotropicTriple.l_eq_cross`, `stdIsotropicTriple`, `isIsotropicTriple_of_isLorentzLinear`,
  `exists_unique_proper_lorentzLinear_of_isotropicTriple`.
- Null curves and `Fin 2 → ℝ` calculus helpers: `r31Inner_nonneg_of_orthogonal_null`,
  `r31Inner_eq_zero_iff_smul_of_orthogonal_null`, `fin2_eq_mk`, `update_fin2_zero`,
  `update_fin2_one`, `coordPartial_eq_fderiv`, `coordPartialScalar_eq_fderiv`,
  `secondPartial_comm`, `coordPartialScalar_comm`, `fderiv_fin2_eq`, `fderiv_fin2_scalar_eq`,
  `fderiv_fin2_apply`, `contDiffOn_coordPartial`, `contDiffOn_coordPartialScalar`,
  `contDiffOn_secondPartial`, `eq_const_of_fderiv_eq_zero_on_isPreconnected`.

## Source correspondence

- Kanchev, Kassabov, Milousheva, "Canonical Coordinates and Natural Equation for Lorentz
  Surfaces in $\mathbb{R}^3_1$" (`arXiv:2111.10599`), Section 2 (Minkowski inner product,
  oriented cross product, proper and general Lorentz motions, isotropic surface frames, and
  two-variable coordinate calculus).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix ContDiff Topology

namespace Papers.arxiv_2111_10599

section MetricAndCross

/-- Causal sign vector `![-1, 1, 1]` for 3-dimensional Minkowski space $\mathbb{R}^3_1$. -/
def minkowskiR31Sign : Fin 3 → ℝ := ![-1, 1, 1]

/-- Definitional unfolding of `minkowskiR31Sign`. -/
theorem minkowskiR31Sign_def : minkowskiR31Sign = ![-1, 1, 1] := rfl

/-- Coordinate `0` of `minkowskiR31Sign` equals `-1`. -/
@[simp, grind =]
theorem minkowskiR31Sign_zero : minkowskiR31Sign 0 = -1 := rfl

/-- Coordinate `1` of `minkowskiR31Sign` equals `1`. -/
@[simp, grind =]
theorem minkowskiR31Sign_one : minkowskiR31Sign 1 = 1 := rfl

/-- Coordinate `2` of `minkowskiR31Sign` equals `1`. -/
@[simp, grind =]
theorem minkowskiR31Sign_two : minkowskiR31Sign 2 = 1 := rfl

/-- `minkowskiR31Sign` is a causal sign vector (`(minkowskiR31Sign i) ^ 2 = 1`). -/
theorem isCausalSignVec_minkowskiR31Sign :
    PseudoEuclidean.IsCausalSignVec minkowskiR31Sign := by
  rw [PseudoEuclidean.isCausalSignVec_iff]
  intro i
  fin_cases i <;> norm_num

/-- Product of all coordinates of `minkowskiR31Sign` equals `-1`. -/
theorem prod_minkowskiR31Sign : (∏ i, minkowskiR31Sign i) = -1 := by
  rw [Fin.prod_univ_three]
  norm_num

/-- Minkowski inner product `⟨a, b⟩ = -a 0 * b 0 + a 1 * b 1 + a 2 * b 2` on `Fin 3 → ℝ`. -/
def r31Inner (a b : Fin 3 → ℝ) : ℝ :=
  PseudoEuclidean.signedInner minkowskiR31Sign a b

/-- Definitional unfolding of `r31Inner`. -/
theorem r31Inner_def (a b : Fin 3 → ℝ) :
    r31Inner a b = PseudoEuclidean.signedInner minkowskiR31Sign a b := rfl

/-- Coordinate formula for `r31Inner`. -/
@[simp, grind =]
theorem r31Inner_apply (a b : Fin 3 → ℝ) :
    r31Inner a b = -a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [r31Inner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
  simp only [minkowskiR31Sign_zero, minkowskiR31Sign_one, minkowskiR31Sign_two]
  ring

/-- Symmetry `r31Inner a b = r31Inner b a`. -/
theorem r31Inner_comm (a b : Fin 3 → ℝ) : r31Inner a b = r31Inner b a :=
  PseudoEuclidean.signedInner_comm minkowskiR31Sign a b

/-- Left additivity of `r31Inner`. -/
theorem r31Inner_add_left (a₁ a₂ b : Fin 3 → ℝ) :
    r31Inner (a₁ + a₂) b = r31Inner a₁ b + r31Inner a₂ b :=
  PseudoEuclidean.signedInner_add_left minkowskiR31Sign a₁ a₂ b

/-- Right additivity of `r31Inner`. -/
theorem r31Inner_add_right (a b₁ b₂ : Fin 3 → ℝ) :
    r31Inner a (b₁ + b₂) = r31Inner a b₁ + r31Inner a b₂ :=
  PseudoEuclidean.signedInner_add_right minkowskiR31Sign a b₁ b₂

/-- Left subtractivity of `r31Inner`. -/
theorem r31Inner_sub_left (a₁ a₂ b : Fin 3 → ℝ) :
    r31Inner (a₁ - a₂) b = r31Inner a₁ b - r31Inner a₂ b :=
  PseudoEuclidean.signedInner_sub_left minkowskiR31Sign a₁ a₂ b

/-- Right subtractivity of `r31Inner`. -/
theorem r31Inner_sub_right (a b₁ b₂ : Fin 3 → ℝ) :
    r31Inner a (b₁ - b₂) = r31Inner a b₁ - r31Inner a b₂ :=
  PseudoEuclidean.signedInner_sub_right minkowskiR31Sign a b₁ b₂

/-- Left scalar homogeneity of `r31Inner`. -/
theorem r31Inner_smul_left (c : ℝ) (a b : Fin 3 → ℝ) :
    r31Inner (c • a) b = c * r31Inner a b :=
  PseudoEuclidean.signedInner_smul_left minkowskiR31Sign c a b

/-- Right scalar homogeneity of `r31Inner`. -/
theorem r31Inner_smul_right (c : ℝ) (a b : Fin 3 → ℝ) :
    r31Inner a (c • b) = c * r31Inner a b :=
  PseudoEuclidean.signedInner_smul_right minkowskiR31Sign c a b

/-- Left negation compatibility of `r31Inner`. -/
theorem r31Inner_neg_left (a b : Fin 3 → ℝ) :
    r31Inner (-a) b = -r31Inner a b :=
  PseudoEuclidean.signedInner_neg_left minkowskiR31Sign a b

/-- Right negation compatibility of `r31Inner`. -/
theorem r31Inner_neg_right (a b : Fin 3 → ℝ) :
    r31Inner a (-b) = -r31Inner a b :=
  PseudoEuclidean.signedInner_neg_right minkowskiR31Sign a b

/-- Left zero vanishing of `r31Inner`. -/
@[grind =]
theorem r31Inner_zero_left (b : Fin 3 → ℝ) : r31Inner 0 b = 0 :=
  PseudoEuclidean.signedInner_zero_left minkowskiR31Sign b

/-- Right zero vanishing of `r31Inner`. -/
@[grind =]
theorem r31Inner_zero_right (a : Fin 3 → ℝ) : r31Inner a 0 = 0 :=
  PseudoEuclidean.signedInner_zero_right minkowskiR31Sign a

/-- Nondegeneracy of `r31Inner`: if `r31Inner a b = 0` for all `b`, then `a = 0`. -/
theorem eq_zero_of_forall_r31Inner {a : Fin 3 → ℝ} (ha : ∀ b : Fin 3 → ℝ, r31Inner a b = 0) :
    a = 0 :=
  PseudoEuclidean.eq_zero_of_forall_signedInner isCausalSignVec_minkowskiR31Sign ha

/-- Product rule for differentiating the Minkowski inner product along curves `ℝ → Fin 3 → ℝ`. -/
theorem hasDerivAt_r31Inner {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ r31Inner (u s) (v s)) (r31Inner u' (v t) + r31Inner (u t) v') t :=
  PseudoEuclidean.hasDerivAt_signedInner minkowskiR31Sign hu hv

/-- Continuous `ℝ`-linear functional `v ↦ r31Inner v w` on `Fin 3 → ℝ`. -/
def r31DualCLM (w : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (-w 0) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
    w 1 • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
    w 2 • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)

/-- Definitional unfolding of `r31DualCLM`. -/
theorem r31DualCLM_def (w : Fin 3 → ℝ) :
    r31DualCLM w =
      (-w 0) • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        w 1 • (ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        w 2 • (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ) := rfl

/-- Evaluation formula `r31DualCLM w v = r31Inner v w`. -/
@[simp, grind =]
theorem r31DualCLM_apply (w v : Fin 3 → ℝ) : r31DualCLM w v = r31Inner v w := by
  rw [r31DualCLM_def]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, r31Inner_apply]
  ring

/-- Fréchet derivative product rule for `r31Inner` of two differentiable maps `E → Fin 3 → ℝ`. -/
theorem hasFDerivAt_r31Inner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → Fin 3 → ℝ} {u' v' : E →L[ℝ] Fin 3 → ℝ} {x : E}
    (hu : HasFDerivAt u u' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun y ↦ r31Inner (u y) (v y))
      ((r31DualCLM (v x)).comp u' + (r31DualCLM (u x)).comp v') x := by
  have hc : ∀ i : Fin 3,
      HasFDerivAt (fun y ↦ u y i * v y i)
        (u x i • ((ContinuousLinearMap.proj i).comp v') +
          v x i • ((ContinuousLinearMap.proj i).comp u')) x := fun i ↦
    ((ContinuousLinearMap.proj i).hasFDerivAt.comp x hu).mul
      ((ContinuousLinearMap.proj i).hasFDerivAt.comp x hv)
  convert ((hc 0).neg.add (hc 1)).add (hc 2) using 1
  · funext y
    simp only [r31Inner_apply, Pi.add_apply, Pi.neg_apply]
    ring
  · ext h
    simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, r31DualCLM_apply, r31Inner_apply]
    ring

/-- Evaluation of `fderiv` on `r31Inner` of two differentiable maps `E → Fin 3 → ℝ`. -/
theorem fderiv_r31Inner_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → Fin 3 → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (h : E) :
    fderiv ℝ (fun y ↦ r31Inner (u y) (v y)) x h =
      r31Inner (fderiv ℝ u x h) (v x) + r31Inner (u x) (fderiv ℝ v x h) := by
  rw [(hasFDerivAt_r31Inner hu.hasFDerivAt hv.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, r31DualCLM_apply, r31Inner_apply]
  ring

/-- Product rule for `coordPartialScalar` applied to `r31Inner`. -/
theorem coordPartialScalar_r31Inner {n : ℕ} (i : Fin n) {u v : (Fin n → ℝ) → Fin 3 → ℝ}
    {x : Fin n → ℝ}
    (hu : DifferentiableAt ℝ (fun t ↦ u (Function.update x i t)) (x i))
    (hv : DifferentiableAt ℝ (fun t ↦ v (Function.update x i t)) (x i)) :
    PseudoEuclidean.coordPartialScalar i (fun y ↦ r31Inner (u y) (v y)) x =
      r31Inner (PseudoEuclidean.coordPartial i u x) (v x) +
        r31Inner (u x) (PseudoEuclidean.coordPartial i v x) := by
  have hd := hasDerivAt_r31Inner hu.hasDerivAt hv.hasDerivAt
  rw [Function.update_eq_self] at hd
  exact hd.coordPartialScalar_eq

/-- Positively oriented Minkowski cross product on `Fin 3 → ℝ`, satisfying
`r31Inner (r31Cross a b) c = Matrix.det ![a, b, c]`. -/
def r31Cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  -PseudoEuclidean.signedCross3 minkowskiR31Sign a b

/-- Definitional unfolding of `r31Cross`. -/
theorem r31Cross_def (a b : Fin 3 → ℝ) :
    r31Cross a b = -PseudoEuclidean.signedCross3 minkowskiR31Sign a b := rfl

/-- Coordinate `0` of `r31Cross`. -/
@[simp, grind =]
theorem r31Cross_apply_zero (a b : Fin 3 → ℝ) :
    r31Cross a b 0 = a 2 * b 1 - a 1 * b 2 := by
  rw [r31Cross_def, Pi.neg_apply, PseudoEuclidean.signedCross3_apply_zero, minkowskiR31Sign_zero]
  ring

/-- Coordinate `1` of `r31Cross`. -/
@[simp, grind =]
theorem r31Cross_apply_one (a b : Fin 3 → ℝ) :
    r31Cross a b 1 = a 2 * b 0 - a 0 * b 2 := by
  rw [r31Cross_def, Pi.neg_apply, PseudoEuclidean.signedCross3_apply_one, minkowskiR31Sign_one]
  ring

/-- Coordinate `2` of `r31Cross`. -/
@[simp, grind =]
theorem r31Cross_apply_two (a b : Fin 3 → ℝ) :
    r31Cross a b 2 = a 0 * b 1 - a 1 * b 0 := by
  rw [r31Cross_def, Pi.neg_apply, PseudoEuclidean.signedCross3_apply_two, minkowskiR31Sign_two]
  ring

/-- Antisymmetry `r31Cross a b = -r31Cross b a`. -/
theorem r31Cross_antisymm (a b : Fin 3 → ℝ) : r31Cross a b = -r31Cross b a := by
  rw [r31Cross_def, r31Cross_def, PseudoEuclidean.signedCross3_antisymm minkowskiR31Sign a b,
    neg_neg]

/-- Alternating property `r31Cross a a = 0`. -/
@[simp, grind =]
theorem r31Cross_self (a : Fin 3 → ℝ) : r31Cross a a = 0 := by
  rw [r31Cross_def, PseudoEuclidean.signedCross3_self, neg_zero]

/-- Left zero vanishing of `r31Cross`. -/
@[simp, grind =]
theorem r31Cross_zero_left (b : Fin 3 → ℝ) : r31Cross 0 b = 0 := by
  rw [r31Cross_def, PseudoEuclidean.signedCross3_zero_left, neg_zero]

/-- Right zero vanishing of `r31Cross`. -/
@[simp, grind =]
theorem r31Cross_zero_right (a : Fin 3 → ℝ) : r31Cross a 0 = 0 := by
  rw [r31Cross_def, PseudoEuclidean.signedCross3_zero_right, neg_zero]

/-- Left additivity of `r31Cross`. -/
theorem r31Cross_add_left (a₁ a₂ b : Fin 3 → ℝ) :
    r31Cross (a₁ + a₂) b = r31Cross a₁ b + r31Cross a₂ b := by
  rw [r31Cross_def, PseudoEuclidean.signedCross3_add_left, neg_add, r31Cross_def, r31Cross_def]

/-- Right additivity of `r31Cross`. -/
theorem r31Cross_add_right (a b₁ b₂ : Fin 3 → ℝ) :
    r31Cross a (b₁ + b₂) = r31Cross a b₁ + r31Cross a b₂ := by
  rw [r31Cross_def, PseudoEuclidean.signedCross3_add_right, neg_add, r31Cross_def, r31Cross_def]

/-- Left scalar homogeneity of `r31Cross`. -/
theorem r31Cross_smul_left (c : ℝ) (a b : Fin 3 → ℝ) :
    r31Cross (c • a) b = c • r31Cross a b := by
  rw [r31Cross_def, PseudoEuclidean.signedCross3_smul_left, ← smul_neg, ← r31Cross_def]

/-- Right scalar homogeneity of `r31Cross`. -/
theorem r31Cross_smul_right (c : ℝ) (a b : Fin 3 → ℝ) :
    r31Cross a (c • b) = c • r31Cross a b := by
  rw [r31Cross_def, PseudoEuclidean.signedCross3_smul_right, ← smul_neg, ← r31Cross_def]

/-- Left negation compatibility of `r31Cross`. -/
theorem r31Cross_neg_left (a b : Fin 3 → ℝ) :
    r31Cross (-a) b = -r31Cross a b := by
  rw [r31Cross_def, r31Cross_def, PseudoEuclidean.signedCross3_neg_left, neg_neg]

/-- Right negation compatibility of `r31Cross`. -/
theorem r31Cross_neg_right (a b : Fin 3 → ℝ) :
    r31Cross a (-b) = -r31Cross a b := by
  rw [r31Cross_def, r31Cross_def, PseudoEuclidean.signedCross3_neg_right, neg_neg]

/-- Mixed triple product identity `r31Inner (r31Cross a b) c = Matrix.det ![a, b, c]`. -/
theorem r31Inner_r31Cross (a b c : Fin 3 → ℝ) :
    r31Inner (r31Cross a b) c = Matrix.det ![a, b, c] := by
  rw [r31Inner_def, r31Cross_def, PseudoEuclidean.signedInner_neg_left,
    ← PseudoEuclidean.signedMixed3_def,
    PseudoEuclidean.signedMixed3_eq_neg_det isCausalSignVec_minkowskiR31Sign, neg_neg]

/-- Left orthogonality `r31Inner (r31Cross a b) a = 0`. -/
theorem r31Inner_r31Cross_left (a b : Fin 3 → ℝ) :
    r31Inner (r31Cross a b) a = 0 := by
  rw [r31Inner_def, r31Cross_def, PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_signedCross3_left isCausalSignVec_minkowskiR31Sign, neg_zero]

/-- Right orthogonality `r31Inner (r31Cross a b) b = 0`. -/
theorem r31Inner_r31Cross_right (a b : Fin 3 → ℝ) :
    r31Inner (r31Cross a b) b = 0 := by
  rw [r31Inner_def, r31Cross_def, PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_signedCross3_right isCausalSignVec_minkowskiR31Sign, neg_zero]

/-- Minkowski Lagrange identity
`r31Inner (r31Cross a b) (r31Cross a b) = r31Inner a b ^ 2 - r31Inner a a * r31Inner b b`. -/
theorem r31Inner_r31Cross_self (a b : Fin 3 → ℝ) :
    r31Inner (r31Cross a b) (r31Cross a b) =
      r31Inner a b ^ 2 - r31Inner a a * r31Inner b b := by
  rw [r31Inner_def, r31Cross_def, PseudoEuclidean.signedInner_neg_left,
    PseudoEuclidean.signedInner_neg_right, neg_neg,
    PseudoEuclidean.signedInner_signedCross3_self isCausalSignVec_minkowskiR31Sign,
    ← r31Inner_def, ← r31Inner_def, ← r31Inner_def]
  have hprod : minkowskiR31Sign 0 * minkowskiR31Sign 1 * minkowskiR31Sign 2 = -1 := by norm_num
  rw [hprod]
  ring

/-- Smoothness of the Minkowski cross product `(a, b) ↦ r31Cross a b`. -/
theorem contDiff_r31Cross :
    ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ r31Cross p.1 p.2) := by
  rw [contDiff_pi]
  intro i
  have hf1 : ∀ j : Fin 3, ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 j) := fun j ↦
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have hf2 : ∀ j : Fin 3, ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 j) := fun j ↦
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  match i with
  | 0 => simpa only [r31Cross_apply_zero] using ((hf1 2).mul (hf2 1)).sub ((hf1 1).mul (hf2 2))
  | 1 => simpa only [r31Cross_apply_one] using ((hf1 2).mul (hf2 0)).sub ((hf1 0).mul (hf2 2))
  | 2 => simpa only [r31Cross_apply_two] using ((hf1 0).mul (hf2 1)).sub ((hf1 1).mul (hf2 0))

/-- Product rule for differentiating `r31Cross` along curves `ℝ → Fin 3 → ℝ`. -/
theorem hasDerivAt_r31Cross {u v : ℝ → Fin 3 → ℝ} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ r31Cross (u s) (v s))
      (r31Cross u' (v t) + r31Cross (u t) v') t := by
  rw [hasDerivAt_pi]
  intro i
  have hu_c : ∀ j : Fin 3, HasDerivAt (fun s ↦ u s j) (u' j) t := hasDerivAt_pi.mp hu
  have hv_c : ∀ j : Fin 3, HasDerivAt (fun s ↦ v s j) (v' j) t := hasDerivAt_pi.mp hv
  match i with
  | 0 =>
    have h0 : HasDerivAt (fun s ↦ u s 2 * v s 1 - u s 1 * v s 2)
        (r31Cross u' (v t) 0 + r31Cross (u t) v' 0) t := by
      convert ((hu_c 2).fun_mul (hv_c 1)).sub ((hu_c 1).fun_mul (hv_c 2)) using 1
      simp only [r31Cross_apply_zero]
      ring
    simpa only [r31Cross_apply_zero, Pi.add_apply] using h0
  | 1 =>
    have h1 : HasDerivAt (fun s ↦ u s 2 * v s 0 - u s 0 * v s 2)
        (r31Cross u' (v t) 1 + r31Cross (u t) v' 1) t := by
      convert ((hu_c 2).fun_mul (hv_c 0)).sub ((hu_c 0).fun_mul (hv_c 2)) using 1
      simp only [r31Cross_apply_one]
      ring
    simpa only [r31Cross_apply_one, Pi.add_apply] using h1
  | 2 =>
    have h2 : HasDerivAt (fun s ↦ u s 0 * v s 1 - u s 1 * v s 0)
        (r31Cross u' (v t) 2 + r31Cross (u t) v' 2) t := by
      convert ((hu_c 0).fun_mul (hv_c 1)).sub ((hu_c 1).fun_mul (hv_c 0)) using 1
      simp only [r31Cross_apply_two]
      ring
    simpa only [r31Cross_apply_two, Pi.add_apply] using h2

/-- Product rule for `coordPartial` applied to `r31Cross`. -/
theorem coordPartial_r31Cross {n : ℕ} (i : Fin n) {u v : (Fin n → ℝ) → Fin 3 → ℝ}
    {x : Fin n → ℝ}
    (hu : DifferentiableAt ℝ (fun t ↦ u (Function.update x i t)) (x i))
    (hv : DifferentiableAt ℝ (fun t ↦ v (Function.update x i t)) (x i)) :
    PseudoEuclidean.coordPartial i (fun y ↦ r31Cross (u y) (v y)) x =
      r31Cross (PseudoEuclidean.coordPartial i u x) (v x) +
        r31Cross (u x) (PseudoEuclidean.coordPartial i v x) := by
  have hd := hasDerivAt_r31Cross hu.hasDerivAt hv.hasDerivAt
  rw [Function.update_eq_self] at hd
  exact hd.coordPartial_eq

end MetricAndCross

section LorentzMotions

/-- A linear map `A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)` is Lorentz-linear if it preserves
`r31Inner`. -/
def IsLorentzLinear (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) : Prop :=
  ∀ u v : Fin 3 → ℝ, r31Inner (A u) (A v) = r31Inner u v

/-- Definitional unfolding of `IsLorentzLinear`. -/
theorem isLorentzLinear_def (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    IsLorentzLinear A = (∀ u v : Fin 3 → ℝ, r31Inner (A u) (A v) = r31Inner u v) := rfl

/-- Equivalence unfolding `IsLorentzLinear`. -/
@[simp, grind =]
theorem isLorentzLinear_iff {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} :
    IsLorentzLinear A ↔ ∀ u v : Fin 3 → ℝ, r31Inner (A u) (A v) = r31Inner u v := Iff.rfl

/-- The identity linear map is Lorentz-linear. -/
theorem IsLorentzLinear.id : IsLorentzLinear LinearMap.id := fun _ _ ↦ rfl

/-- Composition of Lorentz-linear maps is Lorentz-linear. -/
theorem IsLorentzLinear.comp {A B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hA : IsLorentzLinear A) (hB : IsLorentzLinear B) : IsLorentzLinear (A.comp B) :=
  fun u v ↦ (hA (B u) (B v)).trans (hB u v)

/-- Every Lorentz-linear map is injective. -/
theorem IsLorentzLinear.injective {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hA : IsLorentzLinear A) : Function.Injective A := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  refine eq_zero_of_forall_r31Inner fun v ↦ ?_
  rw [← hA u v, hu, r31Inner_zero_left]

/-- Every Lorentz-linear map on `Fin 3 → ℝ` is bijective. -/
theorem IsLorentzLinear.bijective {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hA : IsLorentzLinear A) : Function.Bijective A :=
  ⟨hA.injective, LinearMap.injective_iff_surjective.mp hA.injective⟩

/-- Any Lorentz-linear map satisfies `(det A) ^ 2 = 1`. -/
theorem det_sq_eq_one_of_isLorentzLinear {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hA : IsLorentzLinear A) : (LinearMap.toMatrix' A).det ^ 2 = 1 := by
  have hbilin : (PseudoEuclidean.signedBilinForm minkowskiR31Sign).comp A A =
      PseudoEuclidean.signedBilinForm minkowskiR31Sign := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    simpa only [LinearMap.BilinForm.comp_apply, ← PseudoEuclidean.signedInner_def,
      ← r31Inner_def] using hA u v
  have hmat := congr_arg LinearMap.BilinForm.toMatrix' hbilin
  rw [LinearMap.BilinForm.toMatrix'_comp, PseudoEuclidean.signedBilinForm_def,
    LinearMap.BilinForm.toMatrix'_toBilin'] at hmat
  have hdet := congr_arg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    prod_minkowskiR31Sign] at hdet
  nlinarith

/-- Any Lorentz-linear map has determinant `1` or `-1`. -/
theorem det_eq_one_or_neg_one_of_isLorentzLinear {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hA : IsLorentzLinear A) :
    (LinearMap.toMatrix' A).det = 1 ∨ (LinearMap.toMatrix' A).det = -1 :=
  sq_eq_one_iff.mp (det_sq_eq_one_of_isLorentzLinear hA)

private lemma matrix_of_map_eq_mul_transpose (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (u v w : Fin 3 → ℝ) :
    Matrix.of ![A u, A v, A w] = Matrix.of ![u, v, w] * (LinearMap.toMatrix' A)ᵀ := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hmul : ∑ k : Fin 3, ![u, v, w] i k * LinearMap.toMatrix' A j k =
      (LinearMap.toMatrix' A *ᵥ ![u, v, w] i) j := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul, LinearMap.toMatrix'_mulVec]
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

private lemma det_map_eq_det_mul (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (u v w : Fin 3 → ℝ) :
    Matrix.det ![A u, A v, A w] = (LinearMap.toMatrix' A).det * Matrix.det ![u, v, w] := by
  change (Matrix.of ![A u, A v, A w]).det =
    (LinearMap.toMatrix' A).det * (Matrix.of ![u, v, w]).det
  rw [matrix_of_map_eq_mul_transpose, Matrix.det_mul, Matrix.det_transpose, mul_comm]

/-- Equivariance of `r31Cross` under a Lorentz-linear map:
`r31Cross (A u) (A v) = (det A) • A (r31Cross u v)`. -/
theorem r31Cross_map_of_isLorentzLinear {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hA : IsLorentzLinear A) (u v : Fin 3 → ℝ) :
    r31Cross (A u) (A v) = (LinearMap.toMatrix' A).det • A (r31Cross u v) := by
  refine sub_eq_zero.mp (eq_zero_of_forall_r31Inner fun w ↦ ?_)
  obtain ⟨z, rfl⟩ := hA.bijective.surjective w
  rw [r31Inner_sub_left, r31Inner_smul_left, r31Inner_r31Cross, det_map_eq_det_mul,
    hA (r31Cross u v) z, r31Inner_r31Cross, sub_self]

/-- Existence of the inverse Lorentz-linear map with the same determinant. -/
theorem exists_inv_of_isLorentzLinear {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hA : IsLorentzLinear A) :
    ∃ B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      IsLorentzLinear B ∧ (LinearMap.toMatrix' B).det = (LinearMap.toMatrix' A).det ∧
        B.comp A = LinearMap.id ∧ A.comp B = LinearMap.id := by
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.ofBijective A hA.bijective
  let B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := e.symm
  have hAB : ∀ x, A (B x) = x := e.apply_symm_apply
  have hBA : ∀ x, B (A x) = x := e.symm_apply_apply
  have hB_lor : IsLorentzLinear B := fun u v ↦ by
    rw [← hA (B u) (B v), hAB u, hAB v]
  have hcomp_BA : B.comp A = LinearMap.id := LinearMap.ext hBA
  have hcomp_AB : A.comp B = LinearMap.id := LinearMap.ext hAB
  have hdet_prod : (LinearMap.toMatrix' B).det * (LinearMap.toMatrix' A).det = 1 := by
    rw [← Matrix.det_mul, ← LinearMap.toMatrix'_comp, hcomp_BA, LinearMap.toMatrix'_id,
      Matrix.det_one]
  have hdetA := det_sq_eq_one_of_isLorentzLinear hA
  have hdetB : (LinearMap.toMatrix' B).det = (LinearMap.toMatrix' A).det := by
    rcases det_eq_one_or_neg_one_of_isLorentzLinear hA with h1 | h1 <;> nlinarith
  exact ⟨B, hB_lor, hdetB, hcomp_BA, hcomp_AB⟩

/-- A map `Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)` is a Lorentz motion if `Φ p = A p + b` for a
Lorentz-linear map `A` and translation vector `b`. -/
def IsLorentzMotion (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (b : Fin 3 → ℝ),
    IsLorentzLinear A ∧ ∀ p, Φ p = A p + b

/-- Definitional unfolding of `IsLorentzMotion`. -/
theorem isLorentzMotion_def (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsLorentzMotion Φ =
      (∃ (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (b : Fin 3 → ℝ),
        IsLorentzLinear A ∧ ∀ p, Φ p = A p + b) := rfl

/-- Equivalence unfolding `IsLorentzMotion`. -/
@[simp, grind =]
theorem isLorentzMotion_iff {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} :
    IsLorentzMotion Φ ↔
      ∃ (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (b : Fin 3 → ℝ),
        IsLorentzLinear A ∧ ∀ p, Φ p = A p + b := Iff.rfl

/-- A map `Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)` is a proper Lorentz motion if `Φ p = A p + b` for a
Lorentz-linear map `A` with determinant `1` and translation vector `b`. -/
def IsProperLorentzMotion (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (b : Fin 3 → ℝ),
    IsLorentzLinear A ∧ (LinearMap.toMatrix' A).det = 1 ∧ ∀ p, Φ p = A p + b

/-- Definitional unfolding of `IsProperLorentzMotion`. -/
theorem isProperLorentzMotion_def (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsProperLorentzMotion Φ =
      (∃ (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (b : Fin 3 → ℝ),
        IsLorentzLinear A ∧ (LinearMap.toMatrix' A).det = 1 ∧ ∀ p, Φ p = A p + b) := rfl

/-- Equivalence unfolding `IsProperLorentzMotion`. -/
@[simp, grind =]
theorem isProperLorentzMotion_iff {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} :
    IsProperLorentzMotion Φ ↔
      ∃ (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (b : Fin 3 → ℝ),
        IsLorentzLinear A ∧ (LinearMap.toMatrix' A).det = 1 ∧ ∀ p, Φ p = A p + b := Iff.rfl

/-- A map `Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)` is a non-proper Lorentz motion if `Φ p = A p + b` for
a Lorentz-linear map `A` with determinant `-1` and translation vector `b`. -/
def IsNonProperLorentzMotion (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) : Prop :=
  ∃ (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (b : Fin 3 → ℝ),
    IsLorentzLinear A ∧ (LinearMap.toMatrix' A).det = -1 ∧ ∀ p, Φ p = A p + b

/-- Definitional unfolding of `IsNonProperLorentzMotion`. -/
theorem isNonProperLorentzMotion_def (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    IsNonProperLorentzMotion Φ =
      (∃ (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (b : Fin 3 → ℝ),
        IsLorentzLinear A ∧ (LinearMap.toMatrix' A).det = -1 ∧ ∀ p, Φ p = A p + b) := rfl

/-- Equivalence unfolding `IsNonProperLorentzMotion`. -/
@[simp, grind =]
theorem isNonProperLorentzMotion_iff {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} :
    IsNonProperLorentzMotion Φ ↔
      ∃ (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (b : Fin 3 → ℝ),
        IsLorentzLinear A ∧ (LinearMap.toMatrix' A).det = -1 ∧ ∀ p, Φ p = A p + b := Iff.rfl

/-- Every proper Lorentz motion is a Lorentz motion. -/
theorem IsProperLorentzMotion.isLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsProperLorentzMotion Φ) : IsLorentzMotion Φ :=
  let ⟨A, b, hA, _, hmap⟩ := hΦ
  ⟨A, b, hA, hmap⟩

/-- Every non-proper Lorentz motion is a Lorentz motion. -/
theorem IsNonProperLorentzMotion.isLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsNonProperLorentzMotion Φ) : IsLorentzMotion Φ :=
  let ⟨A, b, hA, _, hmap⟩ := hΦ
  ⟨A, b, hA, hmap⟩

/-- The identity map is a proper Lorentz motion. -/
theorem isProperLorentzMotion_id : IsProperLorentzMotion id :=
  ⟨LinearMap.id, 0, IsLorentzLinear.id, by rw [LinearMap.toMatrix'_id, Matrix.det_one],
    fun p ↦ by simp⟩

/-- The identity map is a Lorentz motion. -/
theorem isLorentzMotion_id : IsLorentzMotion id :=
  isProperLorentzMotion_id.isLorentzMotion

/-- Composition of Lorentz motions is a Lorentz motion. -/
theorem IsLorentzMotion.comp {Φ Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsLorentzMotion Φ) (hΨ : IsLorentzMotion Ψ) : IsLorentzMotion (Φ ∘ Ψ) := by
  obtain ⟨A, b, hA, hmapΦ⟩ := hΦ
  obtain ⟨C, d, hC, hmapΨ⟩ := hΨ
  refine ⟨A.comp C, A d + b, hA.comp hC, fun p ↦ ?_⟩
  simp only [Function.comp_apply, hmapΨ, hmapΦ, map_add, LinearMap.comp_apply]
  abel

/-- Composition of proper Lorentz motions is a proper Lorentz motion. -/
theorem IsProperLorentzMotion.comp {Φ Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsProperLorentzMotion Φ) (hΨ : IsProperLorentzMotion Ψ) :
    IsProperLorentzMotion (Φ ∘ Ψ) := by
  obtain ⟨A, b, hA, hdetA, hmapΦ⟩ := hΦ
  obtain ⟨C, d, hC, hdetC, hmapΨ⟩ := hΨ
  refine ⟨A.comp C, A d + b, hA.comp hC, ?_, fun p ↦ ?_⟩
  · rw [LinearMap.toMatrix'_comp, Matrix.det_mul, hdetA, hdetC, mul_one]
  · simp only [Function.comp_apply, hmapΨ, hmapΦ, map_add, LinearMap.comp_apply]
    abel

private lemma affine_inv_check {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b : Fin 3 → ℝ}
    (hmap : ∀ p, Φ p = A p + b) (hBA : B.comp A = LinearMap.id)
    (hAB : A.comp B = LinearMap.id) :
    (∀ p, B (Φ p) - B b = p) ∧ (∀ p, Φ (B p - B b) = p) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
  · rw [hmap p, map_add]
    have hp : B (A p) = p := DFunLike.congr_fun hBA p
    rw [hp]
    abel
  · rw [hmap (B p - B b), map_sub]
    have hp : A (B p) = p := DFunLike.congr_fun hAB p
    have hb : A (B b) = b := DFunLike.congr_fun hAB b
    rw [hp, hb]
    abel

/-- Every Lorentz motion admits a two-sided inverse Lorentz motion. -/
theorem IsLorentzMotion.exists_inv {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hΦ : IsLorentzMotion Φ) :
    ∃ Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      IsLorentzMotion Ψ ∧ (∀ p, Ψ (Φ p) = p) ∧ (∀ p, Φ (Ψ p) = p) := by
  obtain ⟨A, b, hA, hmap⟩ := hΦ
  obtain ⟨B, hB, _, hBA, hAB⟩ := exists_inv_of_isLorentzLinear hA
  obtain ⟨hleft, hright⟩ := affine_inv_check hmap hBA hAB
  exact ⟨fun p ↦ B p - B b, ⟨B, -B b, hB, fun p ↦ sub_eq_add_neg _ _⟩, hleft, hright⟩

/-- Every proper Lorentz motion admits a two-sided inverse proper Lorentz motion. -/
theorem IsProperLorentzMotion.exists_inv {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsProperLorentzMotion Φ) :
    ∃ Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      IsProperLorentzMotion Ψ ∧ (∀ p, Ψ (Φ p) = p) ∧ (∀ p, Φ (Ψ p) = p) := by
  obtain ⟨A, b, hA, hdetA, hmap⟩ := hΦ
  obtain ⟨B, hB, hdetB, hBA, hAB⟩ := exists_inv_of_isLorentzLinear hA
  obtain ⟨hleft, hright⟩ := affine_inv_check hmap hBA hAB
  exact ⟨fun p ↦ B p - B b, ⟨B, -B b, hB, hdetB.trans hdetA, fun p ↦ sub_eq_add_neg _ _⟩,
    hleft, hright⟩

/-- Every non-proper Lorentz motion admits a two-sided inverse non-proper Lorentz motion. -/
theorem IsNonProperLorentzMotion.exists_inv {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hΦ : IsNonProperLorentzMotion Φ) :
    ∃ Ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ),
      IsNonProperLorentzMotion Ψ ∧ (∀ p, Ψ (Φ p) = p) ∧ (∀ p, Φ (Ψ p) = p) := by
  obtain ⟨A, b, hA, hdetA, hmap⟩ := hΦ
  obtain ⟨B, hB, hdetB, hBA, hAB⟩ := exists_inv_of_isLorentzLinear hA
  obtain ⟨hleft, hright⟩ := affine_inv_check hmap hBA hAB
  exact ⟨fun p ↦ B p - B b, ⟨B, -B b, hB, hdetB.trans hdetA, fun p ↦ sub_eq_add_neg _ _⟩,
    hleft, hright⟩

/-- Every Lorentz motion is either proper or non-proper. -/
theorem isLorentzMotion_iff_proper_or_nonProper {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} :
    IsLorentzMotion Φ ↔ IsProperLorentzMotion Φ ∨ IsNonProperLorentzMotion Φ := by
  constructor
  · rintro ⟨A, b, hA, hmap⟩
    rcases det_eq_one_or_neg_one_of_isLorentzLinear hA with hdet | hdet
    · exact Or.inl ⟨A, b, hA, hdet, hmap⟩
    · exact Or.inr ⟨A, b, hA, hdet, hmap⟩
  · rintro (h | h)
    · exact h.isLorentzMotion
    · exact h.isLorentzMotion

private lemma affine_part_eq_of_eq {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {A₁ A₂ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)} {b₁ b₂ : Fin 3 → ℝ}
    (h₁ : ∀ p, Φ p = A₁ p + b₁) (h₂ : ∀ p, Φ p = A₂ p + b₂) :
    A₁ = A₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    have hz₁ := h₁ 0
    have hz₂ := h₂ 0
    rw [map_zero, zero_add] at hz₁ hz₂
    exact hz₁.symm.trans hz₂
  refine ⟨LinearMap.ext fun p ↦ ?_, hb⟩
  have hp := (h₁ p).symm.trans (h₂ p)
  rw [hb] at hp
  exact add_right_cancel hp

/-- No map is both a proper and a non-proper Lorentz motion. -/
theorem not_isProper_and_isNonProper (Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    ¬ (IsProperLorentzMotion Φ ∧ IsNonProperLorentzMotion Φ) := by
  rintro ⟨⟨A₁, b₁, _, hdet₁, h₁⟩, ⟨A₂, b₂, _, hdet₂, h₂⟩⟩
  obtain ⟨rfl, _⟩ := affine_part_eq_of_eq h₁ h₂
  linarith

/-- Spatial-temporal inversion `p ↦ -p` is a non-proper Lorentz motion. -/
theorem neg_isNonProperLorentzMotion : IsNonProperLorentzMotion (fun p : Fin 3 → ℝ ↦ -p) := by
  refine ⟨-LinearMap.id, 0, ?_, ?_, fun p ↦ by simp⟩
  · intro u v
    simp only [LinearMap.neg_apply, LinearMap.id_apply, r31Inner_neg_left, r31Inner_neg_right,
      neg_neg]
  · rw [map_neg, LinearMap.toMatrix'_id, Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
    norm_num

private noncomputable def linearMapToCLM (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ⟨A, A.continuous_of_finiteDimensional⟩

/-- Every Lorentz motion is `C^∞` smooth on `Fin 3 → ℝ`. -/
theorem contDiff_of_isLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hΦ : IsLorentzMotion Φ) :
    ContDiff ℝ ∞ Φ := by
  obtain ⟨A, b, _, hmap⟩ := hΦ
  have hfn : Φ = fun p ↦ linearMapToCLM A p + b := funext hmap
  rw [hfn]
  exact (linearMapToCLM A).contDiff.add contDiff_const

/-- Fréchet derivative characterization of a Lorentz motion. -/
theorem fderiv_of_isLorentzMotion {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hΦ : IsLorentzMotion Φ) :
    ∃ A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      IsLorentzLinear A ∧ (∀ p, Φ p = A p + Φ 0) ∧ ∀ p v, fderiv ℝ Φ p v = A v := by
  obtain ⟨A, b, hA, hmap⟩ := hΦ
  have hb : b = Φ 0 := by
    have hz := hmap 0
    rw [map_zero, zero_add] at hz
    exact hz.symm
  refine ⟨A, hA, fun p ↦ hb ▸ hmap p, fun p v ↦ ?_⟩
  have hfn : Φ = fun x ↦ linearMapToCLM A x + b := funext hmap
  have hd : HasFDerivAt Φ (linearMapToCLM A) p := by
    rw [hfn]
    exact (linearMapToCLM A).hasFDerivAt.add_const b
  rw [hd.fderiv]
  rfl

end LorentzMotions

section IsotropicTriples

/-- A triple `(X, Y, l)` in $\mathbb{R}^3_1$ is an isotropic triple with metric coefficient `F`
when `0 < F`, `X` and `Y` are null with `r31Inner X Y = F`, `l` is a unit spacelike vector
orthogonal to `X` and `Y`, and `Matrix.det ![X, Y, l] = F`. -/
def IsIsotropicTriple (F : ℝ) (X Y l : Fin 3 → ℝ) : Prop :=
  0 < F ∧ r31Inner X X = 0 ∧ r31Inner Y Y = 0 ∧ r31Inner X Y = F ∧
    r31Inner X l = 0 ∧ r31Inner Y l = 0 ∧ r31Inner l l = 1 ∧ Matrix.det ![X, Y, l] = F

/-- Definitional unfolding of `IsIsotropicTriple`. -/
theorem isIsotropicTriple_def (F : ℝ) (X Y l : Fin 3 → ℝ) :
    IsIsotropicTriple F X Y l =
      (0 < F ∧ r31Inner X X = 0 ∧ r31Inner Y Y = 0 ∧ r31Inner X Y = F ∧
        r31Inner X l = 0 ∧ r31Inner Y l = 0 ∧ r31Inner l l = 1 ∧ Matrix.det ![X, Y, l] = F) :=
  rfl

/-- Equivalence unfolding `IsIsotropicTriple`. -/
@[simp, grind =]
theorem isIsotropicTriple_iff {F : ℝ} {X Y l : Fin 3 → ℝ} :
    IsIsotropicTriple F X Y l ↔
      0 < F ∧ r31Inner X X = 0 ∧ r31Inner Y Y = 0 ∧ r31Inner X Y = F ∧
        r31Inner X l = 0 ∧ r31Inner Y l = 0 ∧ r31Inner l l = 1 ∧ Matrix.det ![X, Y, l] = F :=
  Iff.rfl

/-- Any isotropic triple `![X, Y, l]` is linearly independent over `ℝ`. -/
theorem IsIsotropicTriple.linearIndependent {F : ℝ} {X Y l : Fin 3 → ℝ}
    (h : IsIsotropicTriple F X Y l) : LinearIndependent ℝ ![X, Y, l] := by
  obtain ⟨hF, hXX, hYY, hXY, hXl, hYl, hll, _⟩ := h
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hc
  have hY : c 0 * F = 0 := by
    have h0 := congr_arg (fun w ↦ r31Inner w Y) hc
    simp only [r31Inner_add_left, r31Inner_smul_left, r31Inner_zero_left, hXY, hYY,
      r31Inner_comm l Y, hYl, mul_zero, add_zero] at h0
    exact h0
  have hX : c 1 * F = 0 := by
    have h0 := congr_arg (fun w ↦ r31Inner w X) hc
    simp only [r31Inner_add_left, r31Inner_smul_left, r31Inner_zero_left, hXX,
      r31Inner_comm Y X, hXY, r31Inner_comm l X, hXl, mul_zero, zero_add, add_zero] at h0
    exact h0
  have hl : c 2 = 0 := by
    have h0 := congr_arg (fun w ↦ r31Inner w l) hc
    simp only [r31Inner_add_left, r31Inner_smul_left, r31Inner_zero_left, hXl, hYl, hll,
      mul_zero, zero_add, mul_one] at h0
    exact h0
  fin_cases i
  · exact (mul_eq_zero.mp hY).resolve_right hF.ne'
  · exact (mul_eq_zero.mp hX).resolve_right hF.ne'
  · exact hl

/-- Coordinate expansion of any vector `v : Fin 3 → ℝ` in an isotropic triple `(X, Y, l)`. -/
theorem IsIsotropicTriple.eq_expansion {F : ℝ} {X Y l : Fin 3 → ℝ}
    (h : IsIsotropicTriple F X Y l) (v : Fin 3 → ℝ) :
    v = (r31Inner v Y / F) • X + (r31Inner v X / F) • Y + r31Inner v l • l := by
  have hF := h.1
  have hspan : Submodule.span ℝ (Set.range ![X, Y, l]) = ⊤ :=
    h.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)
  have hv : v ∈ Submodule.span ℝ (Set.range ![X, Y, l]) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [Fin.sum_univ_three] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hc
  obtain ⟨_, hXX, hYY, hXY, hXl, hYl, hll, _⟩ := h
  have hc0 : r31Inner v Y = c 0 * F := by
    rw [← hc]
    simp only [r31Inner_add_left, r31Inner_smul_left, hXY, hYY, r31Inner_comm l Y, hYl,
      mul_zero, add_zero]
  have hc1 : r31Inner v X = c 1 * F := by
    rw [← hc]
    simp only [r31Inner_add_left, r31Inner_smul_left, hXX, r31Inner_comm Y X, hXY,
      r31Inner_comm l X, hXl, mul_zero, zero_add, add_zero]
  have hc2 : r31Inner v l = c 2 := by
    rw [← hc]
    simp only [r31Inner_add_left, r31Inner_smul_left, hXl, hYl, hll, mul_zero, zero_add, mul_one]
  rw [hc0, hc1, hc2, mul_div_cancel_right₀ _ hF.ne', mul_div_cancel_right₀ _ hF.ne', hc]

/-- Normalization formula `l = (1 / F) • r31Cross X Y` for an isotropic triple `(X, Y, l)`. -/
theorem IsIsotropicTriple.l_eq_cross {F : ℝ} {X Y l : Fin 3 → ℝ}
    (h : IsIsotropicTriple F X Y l) : l = (1 / F) • r31Cross X Y := by
  have hF := h.1
  have hdiff : r31Cross X Y - F • l = 0 := by
    refine eq_zero_of_forall_r31Inner fun v ↦ ?_
    conv_lhs => rw [h.eq_expansion v]
    obtain ⟨_, _, _, _, hXl, hYl, hll, hdet⟩ := h
    simp only [r31Inner_sub_left, r31Inner_add_right, r31Inner_smul_right, r31Inner_smul_left,
      r31Inner_r31Cross_left, r31Inner_r31Cross_right, r31Inner_r31Cross, hdet,
      r31Inner_comm l X, r31Inner_comm l Y, hXl, hYl, hll]
    ring
  have hcross : r31Cross X Y = F • l := sub_eq_zero.mp hdiff
  rw [hcross, smul_smul, one_div, inv_mul_cancel₀ hF.ne', one_smul]

/-- Standard isotropic triple `![1, 0, 1]`, `![-F / 2, 0, F / 2]`, `![0, -1, 0]` for `0 < F`. -/
theorem stdIsotropicTriple (F : ℝ) (hF : 0 < F) :
    IsIsotropicTriple F ![1, 0, 1] ![-F / 2, 0, F / 2] ![0, -1, 0] := by
  refine ⟨hF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [r31Inner_apply]
  · simp [r31Inner_apply]
    ring
  · simp [r31Inner_apply]
    ring
  · simp [r31Inner_apply]
  · simp [r31Inner_apply]
  · simp [r31Inner_apply]
  · rw [Matrix.det_fin_three (![![1, 0, 1], ![-F / 2, 0, F / 2], ![0, -1, 0]] :
      Matrix (Fin 3) (Fin 3) ℝ)]
    simp
    ring

/-- Image of an isotropic triple `(X, Y, l)` under a Lorentz-linear map `A` is an isotropic
triple `(A X, A Y, (det A) • A l)`. -/
theorem isIsotropicTriple_of_isLorentzLinear {F : ℝ} {X Y l : Fin 3 → ℝ}
    (h : IsIsotropicTriple F X Y l) {A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    (hA : IsLorentzLinear A) :
    IsIsotropicTriple F (A X) (A Y) ((LinearMap.toMatrix' A).det • A l) := by
  obtain ⟨hF, hXX, hYY, hXY, hXl, hYl, hll, hdet⟩ := h
  have hdetA := det_sq_eq_one_of_isLorentzLinear hA
  refine ⟨hF, (hA X X).trans hXX, (hA Y Y).trans hYY, (hA X Y).trans hXY, ?_, ?_, ?_, ?_⟩
  · rw [r31Inner_smul_right, hA X l, hXl, mul_zero]
  · rw [r31Inner_smul_right, hA Y l, hYl, mul_zero]
  · rw [r31Inner_smul_left, r31Inner_smul_right, hA l l, hll, mul_one, ← sq, hdetA]
  · rw [← r31Inner_r31Cross, r31Cross_map_of_isLorentzLinear hA, r31Inner_smul_left,
      r31Inner_smul_right, hA (r31Cross X Y) l, r31Inner_r31Cross, hdet]
    nlinarith

/-- Existence and uniqueness of a proper Lorentz-linear map taking one isotropic triple
with parameter `F` to another isotropic triple with the same parameter `F`. -/
theorem exists_unique_proper_lorentzLinear_of_isotropicTriple {F : ℝ}
    {X₁ Y₁ l₁ X₂ Y₂ l₂ : Fin 3 → ℝ}
    (h₁ : IsIsotropicTriple F X₁ Y₁ l₁) (h₂ : IsIsotropicTriple F X₂ Y₂ l₂) :
    ∃! A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      IsLorentzLinear A ∧ (LinearMap.toMatrix' A).det = 1 ∧
        A X₁ = X₂ ∧ A Y₁ = Y₂ ∧ A l₁ = l₂ := by
  have hexp := h₁.eq_expansion
  obtain ⟨hF, hXX₁, hYY₁, hXY₁, hXl₁, hYl₁, hll₁, hdet₁⟩ := h₁
  obtain ⟨_, hXX₂, hYY₂, hXY₂, hXl₂, hYl₂, hll₂, hdet₂⟩ := h₂
  let A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v ↦
        (r31Inner v Y₁ / F) • X₂ + (r31Inner v X₁ / F) • Y₂ + r31Inner v l₁ • l₂
      map_add' := fun u v ↦ by
        simp only [r31Inner_add_left, add_div, add_smul]
        abel
      map_smul' := fun c v ↦ by
        simp only [r31Inner_smul_left, mul_div_assoc, RingHom.id_apply, smul_add, smul_smul] }
  have hAX : A X₁ = X₂ := by
    change (r31Inner X₁ Y₁ / F) • X₂ + (r31Inner X₁ X₁ / F) • Y₂ + r31Inner X₁ l₁ • l₂ = X₂
    rw [hXY₁, hXX₁, hXl₁]
    simp [hF.ne']
  have hAY : A Y₁ = Y₂ := by
    change (r31Inner Y₁ Y₁ / F) • X₂ + (r31Inner Y₁ X₁ / F) • Y₂ + r31Inner Y₁ l₁ • l₂ = Y₂
    rw [hYY₁, r31Inner_comm Y₁ X₁, hXY₁, hYl₁]
    simp [hF.ne']
  have hAl : A l₁ = l₂ := by
    change (r31Inner l₁ Y₁ / F) • X₂ + (r31Inner l₁ X₁ / F) • Y₂ + r31Inner l₁ l₁ • l₂ = l₂
    rw [r31Inner_comm l₁ Y₁, r31Inner_comm l₁ X₁, hYl₁, hXl₁, hll₁]
    simp
  have hAlor : IsLorentzLinear A := fun u v ↦ by
    have hu : A u = (r31Inner u Y₁ / F) • X₂ + (r31Inner u X₁ / F) • Y₂ + r31Inner u l₁ • l₂ :=
      rfl
    have hv : A v = (r31Inner v Y₁ / F) • X₂ + (r31Inner v X₁ / F) • Y₂ + r31Inner v l₁ • l₂ :=
      rfl
    have hlhs : r31Inner (A u) (A v) =
        (r31Inner u Y₁ / F) * (r31Inner v X₁ / F) * F +
          (r31Inner u X₁ / F) * (r31Inner v Y₁ / F) * F +
          r31Inner u l₁ * r31Inner v l₁ := by
      rw [hu, hv]
      simp only [r31Inner_add_left, r31Inner_add_right, r31Inner_smul_left, r31Inner_smul_right,
        hXX₂, hYY₂, hXY₂, r31Inner_comm Y₂ X₂, hXl₂, r31Inner_comm l₂ X₂, hYl₂,
        r31Inner_comm l₂ Y₂, hll₂]
      ring
    have hrhs : r31Inner u v =
        (r31Inner u Y₁ / F) * (r31Inner v X₁ / F) * F +
          (r31Inner u X₁ / F) * (r31Inner v Y₁ / F) * F +
          r31Inner u l₁ * r31Inner v l₁ := by
      conv_lhs => rw [hexp u, hexp v]
      simp only [r31Inner_add_left, r31Inner_add_right, r31Inner_smul_left, r31Inner_smul_right,
        hXX₁, hYY₁, hXY₁, r31Inner_comm Y₁ X₁, hXl₁, r31Inner_comm l₁ X₁, hYl₁,
        r31Inner_comm l₁ Y₁, hll₁]
      ring
    exact hlhs.trans hrhs.symm
  have hdetA : (LinearMap.toMatrix' A).det = 1 := by
    have hdm := det_map_eq_det_mul A X₁ Y₁ l₁
    rw [hAX, hAY, hAl, hdet₁, hdet₂] at hdm
    exact mul_left_cancel₀ hF.ne' (by linarith)
  refine ⟨A, ⟨hAlor, hdetA, hAX, hAY, hAl⟩, ?_⟩
  rintro B ⟨_, _, hBX, hBY, hBl⟩
  apply LinearMap.ext
  intro v
  conv_lhs => rw [hexp v]
  simp only [map_add, map_smul, hBX, hBY, hBl]
  rfl

end IsotropicTriples

section NullAndCalculus

/-- If `v ≠ 0` is null (`r31Inner v v = 0`) and `w` is Minkowski-orthogonal to `v`, then
`0 ≤ r31Inner w w`, and `r31Inner w w = 0` holds iff `w` is a scalar multiple of `v`. -/
theorem r31Inner_nonneg_of_orthogonal_null {v w : Fin 3 → ℝ} (hvv : r31Inner v v = 0)
    (hv : v ≠ 0) (hvw : r31Inner v w = 0) :
    0 ≤ r31Inner w w ∧ (r31Inner w w = 0 ↔ ∃ c : ℝ, w = c • v) := by
  rw [r31Inner_apply] at hvv hvw ⊢
  have hv0 : v 0 ≠ 0 := by
    intro h0
    have hv1 : v 1 = 0 := by nlinarith
    have hv2 : v 2 = 0 := by nlinarith
    apply hv
    ext i
    match i with
    | 0 => exact h0
    | 1 => exact hv1
    | 2 => exact hv2
  have hid : v 0 ^ 2 * (-w 0 * w 0 + w 1 * w 1 + w 2 * w 2) =
      (v 1 * w 2 - v 2 * w 1) ^ 2 := by
    have hsq : v 0 ^ 2 = v 1 ^ 2 + v 2 ^ 2 := by linarith
    have hdot : v 0 * w 0 = v 1 * w 1 + v 2 * w 2 := by linarith
    calc
      v 0 ^ 2 * (-w 0 * w 0 + w 1 * w 1 + w 2 * w 2)
          = -(v 0 * w 0) ^ 2 + v 0 ^ 2 * (w 1 * w 1 + w 2 * w 2) := by ring
      _ = -(v 1 * w 1 + v 2 * w 2) ^ 2 + (v 1 ^ 2 + v 2 ^ 2) * (w 1 * w 1 + w 2 * w 2) := by
          rw [hdot, hsq]
      _ = (v 1 * w 2 - v 2 * w 1) ^ 2 := by ring
  have hv0sq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
  have hnonneg : 0 ≤ -w 0 * w 0 + w 1 * w 1 + w 2 * w 2 := by
    nlinarith [sq_nonneg (v 1 * w 2 - v 2 * w 1)]
  refine ⟨hnonneg, ?_⟩
  constructor
  · intro hww
    have hcross : v 1 * w 2 - v 2 * w 1 = 0 := by
      have hsqz : (v 1 * w 2 - v 2 * w 1) ^ 2 = 0 := by nlinarith
      exact sq_eq_zero_iff.mp hsqz
    have hsq : v 0 ^ 2 = v 1 ^ 2 + v 2 ^ 2 := by linarith
    have hdot : v 0 * w 0 = v 1 * w 1 + v 2 * w 2 := by linarith
    have hdet : v 1 * w 2 = v 2 * w 1 := by linarith
    have hw1 : w 1 = w 0 / v 0 * v 1 := by
      have hmul : v 0 * w 1 = w 0 * v 1 := by
        apply mul_left_cancel₀ hv0
        calc
          v 0 * (v 0 * w 1) = v 0 ^ 2 * w 1 := by ring
          _ = v 1 ^ 2 * w 1 + v 2 ^ 2 * w 1 := by rw [hsq]; ring
          _ = v 1 ^ 2 * w 1 + v 2 * (v 2 * w 1) := by ring
          _ = v 1 ^ 2 * w 1 + v 2 * (v 1 * w 2) := by rw [hdet]
          _ = (v 1 * w 1 + v 2 * w 2) * v 1 := by ring
          _ = v 0 * (w 0 * v 1) := by rw [← hdot]; ring
      rw [div_mul_eq_mul_div, eq_div_iff hv0, mul_comm]
      exact hmul
    have hw2 : w 2 = w 0 / v 0 * v 2 := by
      have hmul : v 0 * w 2 = w 0 * v 2 := by
        apply mul_left_cancel₀ hv0
        calc
          v 0 * (v 0 * w 2) = v 0 ^ 2 * w 2 := by ring
          _ = v 1 ^ 2 * w 2 + v 2 ^ 2 * w 2 := by rw [hsq]; ring
          _ = v 1 * (v 1 * w 2) + v 2 ^ 2 * w 2 := by ring
          _ = v 1 * (v 2 * w 1) + v 2 ^ 2 * w 2 := by rw [hdet]
          _ = (v 1 * w 1 + v 2 * w 2) * v 2 := by ring
          _ = v 0 * (w 0 * v 2) := by rw [← hdot]; ring
      rw [div_mul_eq_mul_div, eq_div_iff hv0, mul_comm]
      exact hmul
    refine ⟨w 0 / v 0, ?_⟩
    ext i
    match i with
    | 0 => simp [div_mul_cancel₀ _ hv0]
    | 1 => simp [hw1]
    | 2 => simp [hw2]
  · rintro ⟨c, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      -(c * v 0) * (c * v 0) + (c * v 1) * (c * v 1) + (c * v 2) * (c * v 2)
          = c ^ 2 * (-v 0 * v 0 + v 1 * v 1 + v 2 * v 2) := by ring
      _ = 0 := by rw [hvv, mul_zero]

/-- Specialization of `r31Inner_nonneg_of_orthogonal_null` characterizing null orthogonal
vectors as scalar multiples of `v`. -/
theorem r31Inner_eq_zero_iff_smul_of_orthogonal_null {v w : Fin 3 → ℝ} (hvv : r31Inner v v = 0)
    (hv : v ≠ 0) (hvw : r31Inner v w = 0) :
    r31Inner w w = 0 ↔ ∃ c : ℝ, w = c • v :=
  (r31Inner_nonneg_of_orthogonal_null hvv hv hvw).2

/-- Explicit vector representation `p = ![p 0, p 1]` on `Fin 2 → ℝ`. -/
theorem fin2_eq_mk (p : Fin 2 → ℝ) : p = ![p 0, p 1] := by
  ext i
  fin_cases i <;> rfl

/-- Updating coordinate `0` of `p : Fin 2 → ℝ` gives `![t, p 1]`. -/
theorem update_fin2_zero (p : Fin 2 → ℝ) (t : ℝ) :
    Function.update p 0 t = ![t, p 1] := by
  ext i
  fin_cases i <;> simp

/-- Updating coordinate `1` of `p : Fin 2 → ℝ` gives `![p 0, t]`. -/
theorem update_fin2_one (p : Fin 2 → ℝ) (t : ℝ) :
    Function.update p 1 t = ![p 0, t] := by
  ext i
  fin_cases i <;> simp

private lemma hasDerivAt_update_coord {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
  have hvec :
      (ContinuousLinearMap.pi
          (Pi.single i (ContinuousLinearMap.id ℝ ℝ) : ∀ _ : Fin d, ℝ →L[ℝ] ℝ)) 1 =
        (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    ext j
    simp only [ContinuousLinearMap.pi_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [← hvec]
  exact (hasFDerivAt_update (i := i) x (x i)).comp_hasDerivAt (x i) (hasDerivAt_id (x i))

/-- Evaluation of `coordPartial` as a directional Fréchet derivative at differentiable points. -/
theorem coordPartial_eq_fderiv {d m : ℕ} {Ψ : (Fin d → ℝ) → Fin m → ℝ} {x : Fin d → ℝ}
    (hΨ : DifferentiableAt ℝ Ψ x) (i : Fin d) :
    PseudoEuclidean.coordPartial i Ψ x = fderiv ℝ Ψ x (Pi.single i 1) := by
  have hc : HasFDerivAt Ψ (fderiv ℝ Ψ x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hΨ.hasFDerivAt
  exact (hc.comp_hasDerivAt (x i) (hasDerivAt_update_coord x i)).coordPartial_eq

/-- Evaluation of `coordPartialScalar` as a directional Fréchet derivative at differentiable
points. -/
theorem coordPartialScalar_eq_fderiv {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    PseudoEuclidean.coordPartialScalar i f x = fderiv ℝ f x (Pi.single i 1) := by
  have hc : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  exact (hc.comp_hasDerivAt (x i) (hasDerivAt_update_coord x i)).coordPartialScalar_eq

/-- Schwarz symmetry of mixed second partial derivatives for `C²` maps. -/
theorem secondPartial_comm {d m : ℕ} {Ψ : (Fin d → ℝ) → Fin m → ℝ} {x : Fin d → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ x) (i j : Fin d) :
    PseudoEuclidean.secondPartial i j Ψ x = PseudoEuclidean.secondPartial j i Ψ x := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Ψ y :=
    (hΨ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hcongr (a b : Fin d) :
      PseudoEuclidean.secondPartial a b Ψ x =
        fderiv ℝ (fun y ↦ fderiv ℝ Ψ y (Pi.single b 1)) x (Pi.single a 1) := by
    rw [PseudoEuclidean.secondPartial_def]
    have hnhds : PseudoEuclidean.coordPartial b Ψ =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ Ψ y (Pi.single b 1) :=
      hev.mono fun y hy ↦ coordPartial_eq_fderiv hy b
    rw [PseudoEuclidean.coordPartial_congr_of_nhds hnhds]
    exact coordPartial_eq_fderiv
      (hΨ.hasFDerivAt_fderiv_apply le_rfl (Pi.single b 1)).differentiableAt a
  rw [hcongr i j, hcongr j i]
  exact TauCeti.fderiv_fderiv_apply_comm hΨ (by norm_num) (Pi.single j 1) (Pi.single i 1)

/-- Schwarz symmetry of mixed second scalar partial derivatives for `C²` functions. -/
theorem coordPartialScalar_comm {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin d) :
    PseudoEuclidean.coordPartialScalar i (PseudoEuclidean.coordPartialScalar j f) x =
      PseudoEuclidean.coordPartialScalar j (PseudoEuclidean.coordPartialScalar i f) x := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hcongr (a b : Fin d) :
      PseudoEuclidean.coordPartialScalar a (PseudoEuclidean.coordPartialScalar b f) x =
        fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single b 1)) x (Pi.single a 1) := by
    have hnhds : PseudoEuclidean.coordPartialScalar b f =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ f y (Pi.single b 1) :=
      hev.mono fun y hy ↦ coordPartialScalar_eq_fderiv hy b
    rw [PseudoEuclidean.coordPartialScalar_congr_of_nhds hnhds]
    exact coordPartialScalar_eq_fderiv
      (hf.hasFDerivAt_fderiv_apply le_rfl (Pi.single b 1)).differentiableAt a
  rw [hcongr i j, hcongr j i]
  exact TauCeti.fderiv_fderiv_apply_comm hf (by norm_num) (Pi.single j 1) (Pi.single i 1)

private lemma fin2_eq_sum_single (v : Fin 2 → ℝ) :
    v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- Expansion of `fderiv ℝ f p v` along the standard basis vectors of `Fin 2 → ℝ`. -/
theorem fderiv_fin2_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 2 → ℝ) → E) (p v : Fin 2 → ℝ) :
    fderiv ℝ f p v =
      v 0 • fderiv ℝ f p (Pi.single 0 1) + v 1 • fderiv ℝ f p (Pi.single 1 1) := by
  conv_lhs => rw [fin2_eq_sum_single v]
  rw [map_add, map_smul, map_smul]

/-- Expansion of `fderiv ℝ Ψ p v` in terms of `coordPartial` for a differentiable map
`Ψ : (Fin 2 → ℝ) → Fin m → ℝ`. -/
theorem fderiv_fin2_eq {m : ℕ} {Ψ : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ}
    (hΨ : DifferentiableAt ℝ Ψ p) (v : Fin 2 → ℝ) :
    fderiv ℝ Ψ p v =
      v 0 • PseudoEuclidean.coordPartial 0 Ψ p +
        v 1 • PseudoEuclidean.coordPartial 1 Ψ p := by
  rw [fderiv_fin2_apply Ψ p v, coordPartial_eq_fderiv hΨ 0, coordPartial_eq_fderiv hΨ 1]

/-- Expansion of `fderiv ℝ f p v` in terms of `coordPartialScalar` for a differentiable scalar
function `f : (Fin 2 → ℝ) → ℝ`. -/
theorem fderiv_fin2_scalar_eq {f : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f p) (v : Fin 2 → ℝ) :
    fderiv ℝ f p v =
      v 0 * PseudoEuclidean.coordPartialScalar 0 f p +
        v 1 * PseudoEuclidean.coordPartialScalar 1 f p := by
  rw [fderiv_fin2_apply f p v, coordPartialScalar_eq_fderiv hf 0,
    coordPartialScalar_eq_fderiv hf 1, smul_eq_mul, smul_eq_mul]

/-- Regularity preservation for `coordPartial` on an open domain `D`. -/
theorem contDiffOn_coordPartial {d m : ℕ} {k r : WithTop ℕ∞} {D : Set (Fin d → ℝ)}
    {Ψ : (Fin d → ℝ) → Fin m → ℝ} (hD : IsOpen D) (hΨ : ContDiffOn ℝ r Ψ D)
    (hkr : k + 1 ≤ r) (i : Fin d) :
    ContDiffOn ℝ k (PseudoEuclidean.coordPartial i Ψ) D := by
  have hfd : ContDiffOn ℝ k (fun x ↦ fderiv ℝ Ψ x (Pi.single i 1)) D :=
    (hΨ.fderiv_of_isOpen hD hkr).clm_apply contDiffOn_const
  have h1r : (1 : WithTop ℕ∞) ≤ r := (le_add_self : (1 : WithTop ℕ∞) ≤ k + 1).trans hkr
  refine hfd.congr fun x hx ↦ ?_
  exact coordPartial_eq_fderiv
    (((hΨ.contDiffAt (hD.mem_nhds hx)).of_le h1r).differentiableAt one_ne_zero) i

/-- Regularity preservation for `coordPartialScalar` on an open domain `D`. -/
theorem contDiffOn_coordPartialScalar {d : ℕ} {k r : WithTop ℕ∞} {D : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hD : IsOpen D) (hf : ContDiffOn ℝ r f D)
    (hkr : k + 1 ≤ r) (i : Fin d) :
    ContDiffOn ℝ k (PseudoEuclidean.coordPartialScalar i f) D := by
  have hfd : ContDiffOn ℝ k (fun x ↦ fderiv ℝ f x (Pi.single i 1)) D :=
    (hf.fderiv_of_isOpen hD hkr).clm_apply contDiffOn_const
  have h1r : (1 : WithTop ℕ∞) ≤ r := (le_add_self : (1 : WithTop ℕ∞) ≤ k + 1).trans hkr
  refine hfd.congr fun x hx ↦ ?_
  exact coordPartialScalar_eq_fderiv
    (((hf.contDiffAt (hD.mem_nhds hx)).of_le h1r).differentiableAt one_ne_zero) i

/-- Regularity preservation for `secondPartial` on an open domain `D`. -/
theorem contDiffOn_secondPartial {d m : ℕ} {k r : WithTop ℕ∞} {D : Set (Fin d → ℝ)}
    {Ψ : (Fin d → ℝ) → Fin m → ℝ} (hD : IsOpen D) (hΨ : ContDiffOn ℝ r Ψ D)
    (hkr : k + 2 ≤ r) (i j : Fin d) :
    ContDiffOn ℝ k (PseudoEuclidean.secondPartial i j Ψ) D := by
  have hk2 : (k + 1) + 1 ≤ r := by
    rwa [add_assoc, show (1 : WithTop ℕ∞) + 1 = 2 from rfl]
  have hj := contDiffOn_coordPartial hD hΨ hk2 j
  have hi := contDiffOn_coordPartial hD hj le_rfl i
  exact hi.congr fun x _ ↦ PseudoEuclidean.secondPartial_def i j Ψ x

/-- A differentiable map on an open preconnected set with vanishing derivative everywhere on the
set is constant on the set. -/
theorem eq_const_of_fderiv_eq_zero_on_isPreconnected {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} {f : E → F}
    (hD : IsOpen D) (hDc : IsPreconnected D) (hf : DifferentiableOn ℝ f D)
    (hf' : ∀ p ∈ D, fderiv ℝ f p = 0) {p q : E} (hp : p ∈ D) (hq : q ∈ D) :
    f p = f q :=
  hD.is_const_of_fderiv_eq_zero hDc hf hf' hp hq

end NullAndCalculus

end Papers.arxiv_2111_10599
