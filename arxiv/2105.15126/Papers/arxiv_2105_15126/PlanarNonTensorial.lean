module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -F. Pommaret, "How Many Structure
   Constants Do Exist in Riemannian Geometry", arXiv:2105.15126 (v1),
   https://arxiv.org/abs/2105.15126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.GeometricStructures.Pseudogroups
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Planar Non-Tensorial Pseudogroup and First-Order Medolaghi System

This module formalizes the first half of Section 2 (Example 2.2) of J.-F. Pommaret, *How Many
Structure Constants Do Exist in Riemannian Geometry* (`arXiv:2105.15126v1`):

1. **Planar partial derivatives and Jacobian determinant**: partial derivatives `partial2`,
   standard calculus rules (product, quotient, chain, Schwarz symmetry), and the Jacobian
   determinant `jacDet2`.
2. **Hyperbolic affine pseudogroup and generating invariants**: global hyperbolic affine maps
   `hyperbolicAffineHomeomorph`, the algebraic Lie pseudogroup `hyperbolicAffinePseudogroup`,
   the first- and second-order generating differential invariants `invPhi1`–`invPhi9`, the
   Jacobian identity `Φ³ (1 - Φ¹ Φ²) = ∂₁ y¹ ∂₂ y² - ∂₂ y¹ ∂₁ y²`, and the coordinate
   transformation law for `u¹`.
3. **First-order Medolaghi system and Jacobian density identity**: the first-order Medolaghi
   operators `ex22Omega1`–`ex22Omega3` and the exact Jacobian density transport identity for
   `D = ω³ (1 - ω¹ ω²)`.

Prolongation relations, Vessiot structure equations, symbol homological algebra, and the
equivalence problem are developed in `PlanarProlongation.lean` and `PlanarEquivalence.lean`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_15126

open scoped Topology
open Set Filter

/-! ## Section 1: Planar Partial Derivatives and Jacobian Determinant -/

/-- Partial derivative along coordinate `i : Fin 2` for a scalar function on `Fin 2 → ℝ`. -/
noncomputable def partial2 (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Definitional unfolding of `partial2`. -/
theorem partial2_def (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) :
    partial2 i f = fun x ↦ fderiv ℝ f x (Pi.single i 1) := by rfl

/-- Pointwise evaluation of `partial2`. -/
@[simp, grind =] theorem partial2_apply (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    partial2 i f x = fderiv ℝ f x (Pi.single i 1) := by rfl

/-- Partial derivative of a constant function vanishes. -/
theorem partial2_const (i : Fin 2) (c : ℝ) (x : Fin 2 → ℝ) :
    partial2 i (fun _ ↦ c) x = 0 := by
  simp [partial2_apply]

/-- Partial derivative of a coordinate projection is the Kronecker delta. -/
theorem partial2_proj (i j : Fin 2) (x : Fin 2 → ℝ) :
    partial2 i (fun z ↦ z j) x = if j = i then 1 else 0 := by
  have hf : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
  rw [partial2_apply, hf.fderiv, ContinuousLinearMap.proj_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- Additivity of `partial2`. -/
theorem partial2_add {i : Fin 2} {f g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial2 i (fun z ↦ f z + g z) x = partial2 i f x + partial2 i g x := by
  simp only [partial2_apply]
  rw [show (fun z ↦ f z + g z) = f + g from rfl, fderiv_add hf hg]
  rfl

/-- Subtraction rule for `partial2`. -/
theorem partial2_sub {i : Fin 2} {f g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial2 i (fun z ↦ f z - g z) x = partial2 i f x - partial2 i g x := by
  simp only [partial2_apply]
  rw [show (fun z ↦ f z - g z) = f - g from rfl, fderiv_sub hf hg]
  rfl

/-- Negation rule for `partial2`. -/
theorem partial2_neg (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    partial2 i (fun z ↦ -f z) x = -partial2 i f x := by
  simp only [partial2_apply]
  rw [show (fun z ↦ -f z) = -f from rfl, fderiv_neg]
  rfl

/-- Scalar-multiplication rule for `partial2`. -/
theorem partial2_const_mul {i : Fin 2} (c : ℝ) {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    partial2 i (fun z ↦ c * f z) x = c * partial2 i f x := by
  simp only [partial2_apply]
  rw [fderiv_const_mul hf]
  rfl

/-- Product rule for `partial2`. -/
theorem partial2_mul {i : Fin 2} {f g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial2 i (fun z ↦ f z * g z) x = partial2 i f x * g x + f x * partial2 i g x := by
  simp only [partial2_apply]
  rw [show (fun z ↦ f z * g z) = f * g from rfl, fderiv_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Quotient rule for `partial2`. -/
theorem partial2_div {i : Fin 2} {f g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    partial2 i (fun z ↦ f z / g z) x =
      (partial2 i f x * g x - f x * partial2 i g x) / (g x) ^ 2 := by
  have hinv : DifferentiableAt ℝ (fun z ↦ (g z)⁻¹) x := hg.inv hgx
  have hdiv : (fun z ↦ f z / g z) = fun z ↦ f z * (g z)⁻¹ := by
    ext z; exact div_eq_mul_inv (f z) (g z)
  have hginv : HasFDerivAt (fun z ↦ (g z)⁻¹) ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) x := by
    simpa [Function.comp_def, neg_smul] using (hasDerivAt_inv hgx).comp_hasFDerivAt x hg.hasFDerivAt
  rw [hdiv, partial2_mul hf hinv]
  have hpi : partial2 i (fun z ↦ (g z)⁻¹) x = -(g x ^ 2)⁻¹ * partial2 i g x := by
    rw [partial2_apply, hginv.fderiv, smul_apply, smul_eq_mul, partial2_apply]
  rw [hpi]
  field_simp [hgx]
  ring

/-- Local congruence for `partial2`: functions agreeing near `x` have equal partial derivatives. -/
theorem partial2_congr {i : Fin 2} {f g : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (h : f =ᶠ[𝓝 x] g) : partial2 i f x = partial2 i g x := by
  simp only [partial2_apply, h.fderiv_eq]

/-- Chain rule for `partial2` composed with a map `φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)`. -/
theorem partial2_comp {i : Fin 2} {f : (Fin 2 → ℝ) → ℝ} {φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {x : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    partial2 i (f ∘ φ) x =
      partial2 0 f (φ x) * partial2 i (fun z ↦ φ z 0) x +
      partial2 1 f (φ x) * partial2 i (fun z ↦ φ z 1) x := by
  simp only [partial2_apply]
  rw [fderiv_comp x hf hφ, ContinuousLinearMap.comp_apply]
  set v : Fin 2 → ℝ := fderiv ℝ φ x (Pi.single i 1)
  have hv : v = v 0 • Pi.single (0 : Fin 2) 1 + v 1 • Pi.single (1 : Fin 2) 1 := by
    ext k; fin_cases k <;> simp
  have hv0 : v 0 = fderiv ℝ (fun z ↦ φ z 0) x (Pi.single i 1) := by
    have hproj : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) (φ x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have hc := (hproj.comp x hφ.hasFDerivAt).fderiv
    rw [show (fun z ↦ φ z 0) = (fun w : Fin 2 → ℝ ↦ w 0) ∘ φ from rfl, hc]; rfl
  have hv1 : v 1 = fderiv ℝ (fun z ↦ φ z 1) x (Pi.single i 1) := by
    have hproj : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) (φ x) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    have hc := (hproj.comp x hφ.hasFDerivAt).fderiv
    rw [show (fun z ↦ φ z 1) = (fun w : Fin 2 → ℝ ↦ w 1) ∘ φ from rfl, hc]; rfl
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv0, hv1]
  ring

/-- Expanding `fderiv ℝ f x v` in terms of `partial2 0` and `partial2 1`. -/
theorem fderiv_apply_eq_partial2 (f : (Fin 2 → ℝ) → ℝ) (x v : Fin 2 → ℝ) :
    fderiv ℝ f x v = v 0 * partial2 0 f x + v 1 * partial2 1 f x := by
  have hv : v = v 0 • Pi.single (0 : Fin 2) 1 + v 1 • Pi.single (1 : Fin 2) 1 := by
    ext k; fin_cases k <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

/-- `partial2 i f` is `ContDiffAt ℝ n` when `f` is `ContDiffAt ℝ (n + 1)`. -/
theorem contDiffAt_partial2 {i : Fin 2} {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f x) :
    ContDiffAt ℝ n (partial2 i f) x := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.contDiffAt.comp x h1

/-- `partial2 i f` is differentiable at `x` when `f` is `ContDiffAt ℝ 2`. -/
theorem differentiableAt_partial2 {i : Fin 2} {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (partial2 i f) x :=
  (contDiffAt_partial2 (n := 1) hf).differentiableAt one_ne_zero

/-- Schwarz symmetry: `partial2 0 (partial2 1 f) x = partial2 1 (partial2 0 f) x` for `C²` maps. -/
theorem partial2_comm {f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    partial2 0 (partial2 1 f) x = partial2 1 (partial2 0 f) x := by
  have hsymm := hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_cast : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have heval : ∀ i j : Fin 2,
      partial2 i (partial2 j f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp x
      hd.hasFDerivAt
    have hEq : (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ)) ∘ fderiv ℝ f) =
        partial2 j f := rfl
    rw [partial2_apply, ← hEq, hcomp.fderiv]
    rfl
  rw [heval 0 1, heval 1 0]
  exact hsymm.eq (Pi.single 0 1) (Pi.single 1 1)

/-- `partial2` of a function depending only on the first coordinate `z ↦ g (z 0)`. -/
theorem partial2_comp_proj0 (g : ℝ → ℝ) {x : Fin 2 → ℝ} (hg : DifferentiableAt ℝ g (x 0)) :
    partial2 0 (fun z ↦ g (z 0)) x = deriv g (x 0) ∧
    partial2 1 (fun z ↦ g (z 0)) x = 0 := by
  have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hc := (hg.hasDerivAt.comp_hasFDerivAt x h0).fderiv
  have hEq : (fun z : Fin 2 → ℝ ↦ g (z 0)) = g ∘ fun z : Fin 2 → ℝ ↦ z 0 := rfl
  constructor <;> simp [partial2_apply, hEq, hc]

/-- `partial2` of a function depending only on the second coordinate `z ↦ g (z 1)`. -/
theorem partial2_comp_proj1 (g : ℝ → ℝ) {x : Fin 2 → ℝ} (hg : DifferentiableAt ℝ g (x 1)) :
    partial2 0 (fun z ↦ g (z 1)) x = 0 ∧
    partial2 1 (fun z ↦ g (z 1)) x = deriv g (x 1) := by
  have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hc := (hg.hasDerivAt.comp_hasFDerivAt x h1).fderiv
  have hEq : (fun z : Fin 2 → ℝ ↦ g (z 1)) = g ∘ fun z : Fin 2 → ℝ ↦ z 1 := rfl
  constructor <;> simp [partial2_apply, hEq, hc]

/-- The $2 \times 2$ Jacobian determinant of a planar map `y : (Fin 2 → ℝ) → (Fin 2 → ℝ)`. -/
noncomputable def jacDet2 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 0 (fun z ↦ y z 0) x * partial2 1 (fun z ↦ y z 1) x -
  partial2 1 (fun z ↦ y z 0) x * partial2 0 (fun z ↦ y z 1) x

/-- Definitional unfolding of `jacDet2`. -/
theorem jacDet2_def (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    jacDet2 y = fun x ↦
      partial2 0 (fun z ↦ y z 0) x * partial2 1 (fun z ↦ y z 1) x -
      partial2 1 (fun z ↦ y z 0) x * partial2 0 (fun z ↦ y z 1) x := by rfl

/-- Pointwise evaluation of `jacDet2`. -/
@[simp, grind =] theorem jacDet2_apply (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    jacDet2 y x =
      partial2 0 (fun z ↦ y z 0) x * partial2 1 (fun z ↦ y z 1) x -
      partial2 1 (fun z ↦ y z 0) x * partial2 0 (fun z ↦ y z 1) x := by rfl

/-! ## Section 2: Hyperbolic Affine Pseudogroup and Differential Invariants -/

/-- Global hyperbolic affine transformation `(x₁, x₂) ↦ (a x₁ + b, c x₂ + d)` with `a c = 1`
packaged as an `OpenPartialHomeomorph` of `Fin 2 → ℝ`. -/
def hyperbolicAffineHomeomorph (a b c d : ℝ) (hac : a * c = 1) :
    OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ) where
  toFun x := ![a * x 0 + b, c * x 1 + d]
  invFun y := ![c * (y 0 - b), a * (y 1 - d)]
  source := Set.univ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := Set.mem_univ _
  left_inv' x _ := by
    ext i; fin_cases i
    · dsimp; calc c * (a * x 0 + b - b) = (a * c) * x 0 := by ring
        _ = x 0 := by rw [hac, one_mul]
    · dsimp; calc a * (c * x 1 + d - d) = (a * c) * x 1 := by ring
        _ = x 1 := by rw [hac, one_mul]
  right_inv' y _ := by
    ext i; fin_cases i
    · dsimp; calc a * (c * (y 0 - b)) + b = (a * c) * (y 0 - b) + b := by ring
        _ = y 0 := by rw [hac, one_mul]; ring
    · dsimp; calc c * (a * (y 1 - d)) + d = (a * c) * (y 1 - d) + d := by ring
        _ = y 1 := by rw [hac, one_mul]; ring
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact ((continuous_const.mul (continuous_apply 0)).add continuous_const)
    · exact ((continuous_const.mul (continuous_apply 1)).add continuous_const)
  continuousOn_invFun := by
    refine Continuous.continuousOn ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const.mul ((continuous_apply 0).sub continuous_const)
    · exact continuous_const.mul ((continuous_apply 1).sub continuous_const)

/-- Pointwise evaluation of `hyperbolicAffineHomeomorph`. -/
@[simp, grind =] theorem hyperbolicAffineHomeomorph_apply (a b c d : ℝ) (hac : a * c = 1)
    (x : Fin 2 → ℝ) :
    hyperbolicAffineHomeomorph a b c d hac x = ![a * x 0 + b, c * x 1 + d] := by
  rfl

private lemma partial2_hyperbolicAffine (a b c d : ℝ) (hac : a * c = 1) (x : Fin 2 → ℝ) :
    partial2 0 (fun z ↦ hyperbolicAffineHomeomorph a b c d hac z 0) x = a ∧
    partial2 1 (fun z ↦ hyperbolicAffineHomeomorph a b c d hac z 0) x = 0 ∧
    partial2 0 (fun z ↦ hyperbolicAffineHomeomorph a b c d hac z 1) x = 0 ∧
    partial2 1 (fun z ↦ hyperbolicAffineHomeomorph a b c d hac z 1) x = c := by
  have hp0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · change partial2 0 (fun z ↦ a * z 0 + b) x = a
    rw [partial2_add (hp0.const_mul a) (differentiableAt_const b),
      partial2_const_mul a hp0, partial2_proj, partial2_const]; simp
  · change partial2 1 (fun z ↦ a * z 0 + b) x = 0
    rw [partial2_add (hp0.const_mul a) (differentiableAt_const b),
      partial2_const_mul a hp0, partial2_proj, partial2_const]; simp
  · change partial2 0 (fun z ↦ c * z 1 + d) x = 0
    rw [partial2_add (hp1.const_mul c) (differentiableAt_const d),
      partial2_const_mul c hp1, partial2_proj, partial2_const]; simp
  · change partial2 1 (fun z ↦ c * z 1 + d) x = c
    rw [partial2_add (hp1.const_mul c) (differentiableAt_const d),
      partial2_const_mul c hp1, partial2_proj, partial2_const]; simp

private lemma partial2_hyperbolicAffine_symm (a b c d : ℝ) (hac : a * c = 1) (y : Fin 2 → ℝ) :
    partial2 0 (fun z ↦ (hyperbolicAffineHomeomorph a b c d hac).symm z 0) y = c ∧
    partial2 1 (fun z ↦ (hyperbolicAffineHomeomorph a b c d hac).symm z 0) y = 0 ∧
    partial2 0 (fun z ↦ (hyperbolicAffineHomeomorph a b c d hac).symm z 1) y = 0 ∧
    partial2 1 (fun z ↦ (hyperbolicAffineHomeomorph a b c d hac).symm z 1) y = a := by
  have hp0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  have hp1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 1) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
  have hs0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0 - b) y :=
    hp0.sub (differentiableAt_const b)
  have hs1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 1 - d) y :=
    hp1.sub (differentiableAt_const d)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change partial2 0 (fun z ↦ c * (z 0 - b)) y = c
    rw [partial2_const_mul c hs0, partial2_sub hp0 (differentiableAt_const b),
      partial2_proj, partial2_const]; simp
  · change partial2 1 (fun z ↦ c * (z 0 - b)) y = 0
    rw [partial2_const_mul c hs0, partial2_sub hp0 (differentiableAt_const b),
      partial2_proj, partial2_const]; simp
  · change partial2 0 (fun z ↦ a * (z 1 - d)) y = 0
    rw [partial2_const_mul a hs1, partial2_sub hp1 (differentiableAt_const d),
      partial2_proj, partial2_const]; simp
  · change partial2 1 (fun z ↦ a * (z 1 - d)) y = a
    rw [partial2_const_mul a hs1, partial2_sub hp1 (differentiableAt_const d),
      partial2_proj, partial2_const]; simp

private lemma gluing_target_eq {g : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)}
    (hglue : ∀ x ∈ g.source, ∃ h : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ),
      (ContDiffOn ℝ 1 h h.source ∧ ContDiffOn ℝ 1 h.symm h.target ∧
        (∀ z ∈ h.source,
          partial2 1 (fun w ↦ h w 0) z = 0 ∧
          partial2 0 (fun w ↦ h w 1) z = 0 ∧
          partial2 0 (fun w ↦ h w 0) z * partial2 1 (fun w ↦ h w 1) z = 1) ∧
        (∀ z ∈ h.target,
          partial2 1 (fun w ↦ h.symm w 0) z = 0 ∧
          partial2 0 (fun w ↦ h.symm w 1) z = 0 ∧
          partial2 0 (fun w ↦ h.symm w 0) z * partial2 1 (fun w ↦ h.symm w 1) z = 1)) ∧
      ∃ U : Set (Fin 2 → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ g.source ∧ U ⊆ h.source ∧
        EqOn g h U ∧ EqOn g.symm h.symm (g '' U))
    {y : Fin 2 → ℝ} (hy : y ∈ g.target) :
    ∃ h : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ),
      ContDiffOn ℝ 1 h.symm h.target ∧
      (∀ z ∈ h.target,
        partial2 1 (fun w ↦ h.symm w 0) z = 0 ∧
        partial2 0 (fun w ↦ h.symm w 1) z = 0 ∧
        partial2 0 (fun w ↦ h.symm w 0) z * partial2 1 (fun w ↦ h.symm w 1) z = 1) ∧
      y ∈ h.target ∧ g.symm =ᶠ[𝓝 y] h.symm := by
  obtain ⟨h, hh, U, hU_open, hxU, hU_sub, hU_h, hgh, hsymm⟩ :=
    hglue (g.symm y) (g.map_target hy)
  have hy_img : y ∈ g '' U := ⟨g.symm y, hxU, g.right_inv hy⟩
  have hopen_img : IsOpen (g '' U) := g.isOpen_image_of_subset_source hU_open hU_sub
  have hy_htgt : y ∈ h.target := by
    rw [← g.right_inv hy, hgh hxU]
    exact h.map_source (hU_h hxU)
  exact ⟨h, hh.2.1, hh.2.2.2, hy_htgt,
    Filter.eventuallyEq_of_mem (hopen_img.mem_nhds hy_img) hsymm⟩

/-- The planar hyperbolic affine Lie pseudogroup cut out by the first-order Lie form
`∂₂ y¹ = 0`, `∂₁ y² = 0`, and `∂₁ y¹ · ∂₂ y² = 1`. -/
noncomputable def hyperbolicAffinePseudogroup : Manifold.Pseudogroup (Fin 2 → ℝ) where
  elems := {g | ContDiffOn ℝ 1 g g.source ∧ ContDiffOn ℝ 1 g.symm g.target ∧
    (∀ x ∈ g.source,
      partial2 1 (fun z ↦ g z 0) x = 0 ∧
      partial2 0 (fun z ↦ g z 1) x = 0 ∧
      partial2 0 (fun z ↦ g z 0) x * partial2 1 (fun z ↦ g z 1) x = 1) ∧
    (∀ y ∈ g.target,
      partial2 1 (fun z ↦ g.symm z 0) y = 0 ∧
      partial2 0 (fun z ↦ g.symm z 1) y = 0 ∧
      partial2 0 (fun z ↦ g.symm z 0) y * partial2 1 (fun z ↦ g.symm z 1) y = 1)}
  refl_mem := by
    refine ⟨contDiffOn_id, contDiffOn_id, ?_, ?_⟩
    · intro x _
      change partial2 1 (fun z : Fin 2 → ℝ ↦ z 0) x = 0 ∧
        partial2 0 (fun z : Fin 2 → ℝ ↦ z 1) x = 0 ∧
        partial2 0 (fun z : Fin 2 → ℝ ↦ z 0) x * partial2 1 (fun z : Fin 2 → ℝ ↦ z 1) x = 1
      rw [partial2_proj, partial2_proj, partial2_proj, partial2_proj]; simp
    · intro y _
      change partial2 1 (fun z : Fin 2 → ℝ ↦ z 0) y = 0 ∧
        partial2 0 (fun z : Fin 2 → ℝ ↦ z 1) y = 0 ∧
        partial2 0 (fun z : Fin 2 → ℝ ↦ z 0) y * partial2 1 (fun z : Fin 2 → ℝ ↦ z 1) y = 1
      rw [partial2_proj, partial2_proj, partial2_proj, partial2_proj]; simp
  symm_mem := fun h ↦ ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  trans_mem := fun {g₁ g₂} h₁ h₂ ↦ by
    refine ⟨h₂.1.comp (h₁.1.mono inter_subset_left) (fun _ hx ↦ hx.2),
      h₁.2.1.comp (h₂.2.1.mono inter_subset_left) (fun _ hy ↦ hy.2), ?_, ?_⟩
    · intro x hx
      have hd1 : DifferentiableAt ℝ g₁ x :=
        (h₁.1.contDiffAt (g₁.open_source.mem_nhds hx.1)).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ g₂ (g₁ x) :=
        (h₂.1.contDiffAt (g₂.open_source.mem_nhds hx.2)).differentiableAt one_ne_zero
      have hd20 : DifferentiableAt ℝ (fun z ↦ g₂ z 0) (g₁ x) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt).comp
          (g₁ x) hd2
      have hd21 : DifferentiableAt ℝ (fun z ↦ g₂ z 1) (g₁ x) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt).comp
          (g₁ x) hd2
      obtain ⟨a1, b1, c1⟩ := h₁.2.2.1 x hx.1
      obtain ⟨a2, b2, c2⟩ := h₂.2.2.1 (g₁ x) hx.2
      have h00 : partial2 0 (fun z ↦ g₂ (g₁ z) 0) x =
          partial2 0 (fun z ↦ g₂ z 0) (g₁ x) * partial2 0 (fun z ↦ g₁ z 0) x := by
        have := partial2_comp (i := 0) hd20 hd1
        rw [a2, zero_mul, add_zero] at this; exact this
      have h10 : partial2 1 (fun z ↦ g₂ (g₁ z) 0) x = 0 := by
        have := partial2_comp (i := 1) hd20 hd1
        rw [a1, a2, mul_zero, zero_mul, add_zero] at this; exact this
      have h01 : partial2 0 (fun z ↦ g₂ (g₁ z) 1) x = 0 := by
        have := partial2_comp (i := 0) hd21 hd1
        rw [b1, b2, mul_zero, zero_mul, add_zero] at this; exact this
      have h11 : partial2 1 (fun z ↦ g₂ (g₁ z) 1) x =
          partial2 1 (fun z ↦ g₂ z 1) (g₁ x) * partial2 1 (fun z ↦ g₁ z 1) x := by
        have := partial2_comp (i := 1) hd21 hd1
        rw [b2, zero_mul, zero_add] at this; exact this
      refine ⟨h10, h01, ?_⟩
      change partial2 0 (fun z ↦ g₂ (g₁ z) 0) x * partial2 1 (fun z ↦ g₂ (g₁ z) 1) x = 1
      rw [h00, h11]
      calc (partial2 0 (fun z ↦ g₂ z 0) (g₁ x) * partial2 0 (fun z ↦ g₁ z 0) x) *
            (partial2 1 (fun z ↦ g₂ z 1) (g₁ x) * partial2 1 (fun z ↦ g₁ z 1) x)
          = (partial2 0 (fun z ↦ g₂ z 0) (g₁ x) * partial2 1 (fun z ↦ g₂ z 1) (g₁ x)) *
            (partial2 0 (fun z ↦ g₁ z 0) x * partial2 1 (fun z ↦ g₁ z 1) x) := by ring
        _ = 1 := by rw [c2, c1, mul_one]
    · intro y hy
      have hd2 : DifferentiableAt ℝ g₂.symm y :=
        (h₂.2.1.contDiffAt (g₂.open_target.mem_nhds hy.1)).differentiableAt one_ne_zero
      have hd1 : DifferentiableAt ℝ g₁.symm (g₂.symm y) :=
        (h₁.2.1.contDiffAt (g₁.open_target.mem_nhds hy.2)).differentiableAt one_ne_zero
      have hd10 : DifferentiableAt ℝ (fun z ↦ g₁.symm z 0) (g₂.symm y) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt).comp
          (g₂.symm y) hd1
      have hd11 : DifferentiableAt ℝ (fun z ↦ g₁.symm z 1) (g₂.symm y) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt).comp
          (g₂.symm y) hd1
      obtain ⟨a2, b2, c2⟩ := h₂.2.2.2 y hy.1
      obtain ⟨a1, b1, c1⟩ := h₁.2.2.2 (g₂.symm y) hy.2
      have h00 : partial2 0 (fun z ↦ g₁.symm (g₂.symm z) 0) y =
          partial2 0 (fun z ↦ g₁.symm z 0) (g₂.symm y) * partial2 0 (fun z ↦ g₂.symm z 0) y := by
        have := partial2_comp (i := 0) hd10 hd2
        rw [a1, zero_mul, add_zero] at this; exact this
      have h10 : partial2 1 (fun z ↦ g₁.symm (g₂.symm z) 0) y = 0 := by
        have := partial2_comp (i := 1) hd10 hd2
        rw [a1, a2, mul_zero, zero_mul, add_zero] at this; exact this
      have h01 : partial2 0 (fun z ↦ g₁.symm (g₂.symm z) 1) y = 0 := by
        have := partial2_comp (i := 0) hd11 hd2
        rw [b1, b2, mul_zero, zero_mul, add_zero] at this; exact this
      have h11 : partial2 1 (fun z ↦ g₁.symm (g₂.symm z) 1) y =
          partial2 1 (fun z ↦ g₁.symm z 1) (g₂.symm y) * partial2 1 (fun z ↦ g₂.symm z 1) y := by
        have := partial2_comp (i := 1) hd11 hd2
        rw [b1, zero_mul, zero_add] at this; exact this
      refine ⟨h10, h01, ?_⟩
      change partial2 0 (fun z ↦ g₁.symm (g₂.symm z) 0) y *
          partial2 1 (fun z ↦ g₁.symm (g₂.symm z) 1) y = 1
      rw [h00, h11]
      calc (partial2 0 (fun z ↦ g₁.symm z 0) (g₂.symm y) * partial2 0 (fun z ↦ g₂.symm z 0) y) *
            (partial2 1 (fun z ↦ g₁.symm z 1) (g₂.symm y) *
              partial2 1 (fun z ↦ g₂.symm z 1) y)
          = (partial2 0 (fun z ↦ g₁.symm z 0) (g₂.symm y) *
              partial2 1 (fun z ↦ g₁.symm z 1) (g₂.symm y)) *
            (partial2 0 (fun z ↦ g₂.symm z 0) y * partial2 1 (fun z ↦ g₂.symm z 1) y) := by ring
        _ = 1 := by rw [c1, c2, mul_one]
  restr_mem := fun {g} hg _ _ ↦
    ⟨hg.1.mono inter_subset_left, hg.2.1.mono fun _ hy ↦ hy.1,
      fun x hx ↦ hg.2.2.1 x hx.1, fun y hy ↦ hg.2.2.2 y hy.1⟩
  gluing_mem := fun g hglue ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
      exact ((hh.1.contDiffAt (h.open_source.mem_nhds (hU_h hxU))).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh)).contDiffWithinAt
    · intro y hy
      obtain ⟨h, hhc, _, hy_htgt, heq⟩ := gluing_target_eq hglue hy
      exact ((hhc.contDiffAt (h.open_target.mem_nhds hy_htgt)).congr_of_eventuallyEq
        heq).contDiffWithinAt
    · intro x hx
      obtain ⟨h, hh, U, hU_open, hxU, _, hU_h, hgh, _⟩ := hglue x hx
      have heq0 : (fun z ↦ g z 0) =ᶠ[𝓝 x] (fun z ↦ h z 0) :=
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh).fun_comp (fun w ↦ w 0)
      have heq1 : (fun z ↦ g z 1) =ᶠ[𝓝 x] (fun z ↦ h z 1) :=
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hgh).fun_comp (fun w ↦ w 1)
      rw [partial2_congr heq0, partial2_congr heq1, partial2_congr heq0, partial2_congr heq1]
      exact hh.2.2.1 x (hU_h hxU)
    · intro y hy
      obtain ⟨h, _, hhp, hy_htgt, heq⟩ := gluing_target_eq hglue hy
      have heq0 : (fun z ↦ g.symm z 0) =ᶠ[𝓝 y] (fun z ↦ h.symm z 0) :=
        heq.fun_comp (fun w ↦ w 0)
      have heq1 : (fun z ↦ g.symm z 1) =ᶠ[𝓝 y] (fun z ↦ h.symm z 1) :=
        heq.fun_comp (fun w ↦ w 1)
      rw [partial2_congr heq0, partial2_congr heq1, partial2_congr heq0, partial2_congr heq1]
      exact hhp y hy_htgt

/-- Every global hyperbolic affine map `(x₁, x₂) ↦ (a x₁ + b, c x₂ + d)` with `a c = 1`
belongs to `hyperbolicAffinePseudogroup`. -/
theorem hyperbolicAffineHomeomorph_mem_pseudogroup (a b c d : ℝ) (hac : a * c = 1) :
    hyperbolicAffineHomeomorph a b c d hac ∈ hyperbolicAffinePseudogroup.elems := by
  have hc0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hc1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ z 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContDiff.contDiffOn ?_
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (contDiff_const.mul hc0).add contDiff_const
    · exact (contDiff_const.mul hc1).add contDiff_const
  · refine ContDiff.contDiffOn ?_
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_const.mul (hc0.sub contDiff_const)
    · exact contDiff_const.mul (hc1.sub contDiff_const)
  · intro x _
    obtain ⟨h00, h10, h01, h11⟩ := partial2_hyperbolicAffine a b c d hac x
    exact ⟨h10, h01, by rw [h00, h11, hac]⟩
  · intro y _
    obtain ⟨h00, h10, h01, h11⟩ := partial2_hyperbolicAffine_symm a b c d hac y
    exact ⟨h10, h01, by rw [h00, h11, mul_comm, hac]⟩

/-- First generating differential invariant `Φ¹(y) = ∂₂ y¹ / ∂₁ y¹`. -/
noncomputable def invPhi1 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 1 (fun z ↦ y z 0) x / partial2 0 (fun z ↦ y z 0) x

/-- Second generating differential invariant `Φ²(y) = ∂₁ y² / ∂₂ y²`. -/
noncomputable def invPhi2 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 0 (fun z ↦ y z 1) x / partial2 1 (fun z ↦ y z 1) x

/-- Third generating differential invariant `Φ³(y) = ∂₁ y¹ · ∂₂ y²`. -/
noncomputable def invPhi3 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 0 (fun z ↦ y z 0) x * partial2 1 (fun z ↦ y z 1) x

/-- Definitional unfolding of `invPhi1`. -/
theorem invPhi1_def (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    invPhi1 y = fun x ↦ partial2 1 (fun z ↦ y z 0) x / partial2 0 (fun z ↦ y z 0) x := by rfl

/-- Definitional unfolding of `invPhi2`. -/
theorem invPhi2_def (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    invPhi2 y = fun x ↦ partial2 0 (fun z ↦ y z 1) x / partial2 1 (fun z ↦ y z 1) x := by rfl

/-- Definitional unfolding of `invPhi3`. -/
theorem invPhi3_def (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    invPhi3 y = fun x ↦ partial2 0 (fun z ↦ y z 0) x * partial2 1 (fun z ↦ y z 1) x := by rfl

/-- Pointwise evaluation of `invPhi1`. -/
@[simp, grind =] theorem invPhi1_apply (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    invPhi1 y x = partial2 1 (fun z ↦ y z 0) x / partial2 0 (fun z ↦ y z 0) x := by rfl

/-- Pointwise evaluation of `invPhi2`. -/
@[simp, grind =] theorem invPhi2_apply (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    invPhi2 y x = partial2 0 (fun z ↦ y z 1) x / partial2 1 (fun z ↦ y z 1) x := by rfl

/-- Pointwise evaluation of `invPhi3`. -/
@[simp, grind =] theorem invPhi3_apply (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    invPhi3 y x = partial2 0 (fun z ↦ y z 0) x * partial2 1 (fun z ↦ y z 1) x := by rfl

/-- Jacobian identity: `Φ³(1 - Φ¹ Φ²) = ∂₁ y¹ ∂₂ y² - ∂₂ y¹ ∂₁ y²` whenever `∂₁ y¹ ≠ 0` and
`∂₂ y² ≠ 0`. -/
theorem invPhi3_mul_one_sub_eq_jacDet2 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (hy0 : partial2 0 (fun z ↦ y z 0) x ≠ 0) (hy1 : partial2 1 (fun z ↦ y z 1) x ≠ 0) :
    invPhi3 y x * (1 - invPhi1 y x * invPhi2 y x) = jacDet2 y x := by
  simp only [invPhi1_apply, invPhi2_apply, invPhi3_apply, jacDet2_apply]
  field_simp [hy0, hy1]

/-- Prolonged second-order invariant `Φ⁴(y) = ∂₁∂₁ y¹ / ∂₁ y¹`. -/
noncomputable def invPhi4 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 0 (partial2 0 (fun z ↦ y z 0)) x / partial2 0 (fun z ↦ y z 0) x

/-- Prolonged second-order invariant `Φ⁵(y) = ∂₂∂₁ y¹ / ∂₁ y¹`. -/
noncomputable def invPhi5 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 1 (partial2 0 (fun z ↦ y z 0)) x / partial2 0 (fun z ↦ y z 0) x

/-- Prolonged second-order invariant `Φ⁶(y) = ∂₂∂₂ y¹ / ∂₁ y¹`. -/
noncomputable def invPhi6 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 1 (partial2 1 (fun z ↦ y z 0)) x / partial2 0 (fun z ↦ y z 0) x

/-- Prolonged second-order invariant `Φ⁷(y) = ∂₂∂₂ y² / ∂₂ y²`. -/
noncomputable def invPhi7 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 1 (partial2 1 (fun z ↦ y z 1)) x / partial2 1 (fun z ↦ y z 1) x

/-- Prolonged second-order invariant `Φ⁸(y) = ∂₁∂₂ y² / ∂₂ y²`. -/
noncomputable def invPhi8 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 0 (partial2 1 (fun z ↦ y z 1)) x / partial2 1 (fun z ↦ y z 1) x

/-- Prolonged second-order invariant `Φ⁹(y) = ∂₁∂₁ y² / ∂₂ y²`. -/
noncomputable def invPhi9 (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 0 (partial2 0 (fun z ↦ y z 1)) x / partial2 1 (fun z ↦ y z 1) x

/-- Pointwise evaluation of `invPhi4`. -/
@[simp, grind =] theorem invPhi4_apply (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    invPhi4 y x = partial2 0 (partial2 0 (fun z ↦ y z 0)) x / partial2 0 (fun z ↦ y z 0) x := by
  rfl

/-- Pointwise evaluation of `invPhi5`. -/
@[simp, grind =] theorem invPhi5_apply (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    invPhi5 y x = partial2 1 (partial2 0 (fun z ↦ y z 0)) x / partial2 0 (fun z ↦ y z 0) x := by
  rfl

/-- Pointwise evaluation of `invPhi6`. -/
@[simp, grind =] theorem invPhi6_apply (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    invPhi6 y x = partial2 1 (partial2 1 (fun z ↦ y z 0)) x / partial2 0 (fun z ↦ y z 0) x := by
  rfl

/-- Pointwise evaluation of `invPhi7`. -/
@[simp, grind =] theorem invPhi7_apply (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    invPhi7 y x = partial2 1 (partial2 1 (fun z ↦ y z 1)) x / partial2 1 (fun z ↦ y z 1) x := by
  rfl

/-- Pointwise evaluation of `invPhi8`. -/
@[simp, grind =] theorem invPhi8_apply (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    invPhi8 y x = partial2 0 (partial2 1 (fun z ↦ y z 1)) x / partial2 1 (fun z ↦ y z 1) x := by
  rfl

/-- Pointwise evaluation of `invPhi9`. -/
@[simp, grind =] theorem invPhi9_apply (y : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    invPhi9 y x = partial2 0 (partial2 0 (fun z ↦ y z 1)) x / partial2 1 (fun z ↦ y z 1) x := by
  rfl

/-- All six prolonged second-order invariants `Φ⁴`–`Φ⁹` vanish identically on every hyperbolic
affine transformation. -/
theorem invPhi4_to_9_hyperbolicAffine (a b c d : ℝ) (hac : a * c = 1) (x : Fin 2 → ℝ) :
    let y : (Fin 2 → ℝ) → (Fin 2 → ℝ) := hyperbolicAffineHomeomorph a b c d hac
    invPhi4 y x = 0 ∧ invPhi5 y x = 0 ∧ invPhi6 y x = 0 ∧
    invPhi7 y x = 0 ∧ invPhi8 y x = 0 ∧ invPhi9 y x = 0 := by
  intro y
  have h0 : partial2 0 (fun z ↦ y z 0) = fun _ ↦ a := by
    funext z; exact (partial2_hyperbolicAffine a b c d hac z).1
  have h1 : partial2 1 (fun z ↦ y z 0) = fun _ ↦ 0 := by
    funext z; exact (partial2_hyperbolicAffine a b c d hac z).2.1
  have h2 : partial2 0 (fun z ↦ y z 1) = fun _ ↦ 0 := by
    funext z; exact (partial2_hyperbolicAffine a b c d hac z).2.2.1
  have h3 : partial2 1 (fun z ↦ y z 1) = fun _ ↦ c := by
    funext z; exact (partial2_hyperbolicAffine a b c d hac z).2.2.2
  simp only [invPhi4_apply, invPhi5_apply, invPhi6_apply, invPhi7_apply, invPhi8_apply,
    invPhi9_apply, h0, h1, h2, h3, partial2_const, zero_div, and_self]

/-- Coordinate transformation rule for `u¹ = Φ¹(y ∘ φ)` under a change of variables `x̄ = φ(x)`:
`Φ¹(y ∘ φ)(x) = (∂₂ φ¹ + ū¹ ∂₂ φ²) / (∂₁ φ¹ + ū¹ ∂₁ φ²)` where `ū¹ = Φ¹(y)(φ(x))`. -/
theorem invPhi1_comp {y φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hy0 : DifferentiableAt ℝ (fun z ↦ y z 0) (φ x))
    (hφ : DifferentiableAt ℝ φ x)
    (hy0_ne : partial2 0 (fun z ↦ y z 0) (φ x) ≠ 0) :
    invPhi1 (y ∘ φ) x =
      (partial2 1 (fun z ↦ φ z 0) x + invPhi1 y (φ x) * partial2 1 (fun z ↦ φ z 1) x) /
      (partial2 0 (fun z ↦ φ z 0) x + invPhi1 y (φ x) * partial2 0 (fun z ↦ φ z 1) x) := by
  have hc0 : partial2 0 (fun z ↦ (y ∘ φ) z 0) x =
      partial2 0 (fun z ↦ y z 0) (φ x) * partial2 0 (fun z ↦ φ z 0) x +
      partial2 1 (fun z ↦ y z 0) (φ x) * partial2 0 (fun z ↦ φ z 1) x :=
    partial2_comp (i := 0) hy0 hφ
  have hc1 : partial2 1 (fun z ↦ (y ∘ φ) z 0) x =
      partial2 0 (fun z ↦ y z 0) (φ x) * partial2 1 (fun z ↦ φ z 0) x +
      partial2 1 (fun z ↦ y z 0) (φ x) * partial2 1 (fun z ↦ φ z 1) x :=
    partial2_comp (i := 1) hy0 hφ
  simp only [invPhi1_apply, hc0, hc1]
  by_cases hden : partial2 0 (fun z ↦ φ z 0) x +
      partial2 1 (fun z ↦ y z 0) (φ x) / partial2 0 (fun z ↦ y z 0) (φ x) *
      partial2 0 (fun z ↦ φ z 1) x = 0
  · have hden' : partial2 0 (fun z ↦ y z 0) (φ x) * partial2 0 (fun z ↦ φ z 0) x +
        partial2 1 (fun z ↦ y z 0) (φ x) * partial2 0 (fun z ↦ φ z 1) x = 0 := by
      have hmul := congrArg (partial2 0 (fun z ↦ y z 0) (φ x) * ·) hden
      simp only [mul_zero, mul_add] at hmul
      rwa [← mul_assoc, mul_div_cancel₀ _ hy0_ne] at hmul
    rw [hden, hden', div_zero, div_zero]
  · field_simp [hy0_ne, hden]

/-! ## Section 3: First-Order Medolaghi System and Jacobian Density Identity -/

/-- First Medolaghi operator `Ω¹ = ξ¹₂ + ω¹ ξ²₂ - ω¹ ξ¹₁ - (ω¹)² ξ²₁ + ξʳ ∂ᵣ ω¹`. -/
noncomputable def ex22Omega1 (ω₁ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 1 (fun z ↦ ξ z 0) x + ω₁ x * partial2 1 (fun z ↦ ξ z 1) x -
    ω₁ x * partial2 0 (fun z ↦ ξ z 0) x - (ω₁ x) ^ 2 * partial2 0 (fun z ↦ ξ z 1) x +
    ξ x 0 * partial2 0 ω₁ x + ξ x 1 * partial2 1 ω₁ x

/-- Second Medolaghi operator `Ω² = ξ²₁ + ω² ξ¹₁ - ω² ξ²₂ - (ω²)² ξ¹₂ + ξʳ ∂ᵣ ω²`. -/
noncomputable def ex22Omega2 (ω₂ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  partial2 0 (fun z ↦ ξ z 1) x + ω₂ x * partial2 0 (fun z ↦ ξ z 0) x -
    ω₂ x * partial2 1 (fun z ↦ ξ z 1) x - (ω₂ x) ^ 2 * partial2 1 (fun z ↦ ξ z 0) x +
    ξ x 0 * partial2 0 ω₂ x + ξ x 1 * partial2 1 ω₂ x

/-- Third Medolaghi operator `Ω³ = ω³ (ξ¹₁ + ξ²₂) + ω¹ ω³ ξ²₁ + ω² ω³ ξ¹₂ + ξʳ ∂ᵣ ω³`. -/
noncomputable def ex22Omega3 (ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  ω₃ x * (partial2 0 (fun z ↦ ξ z 0) x + partial2 1 (fun z ↦ ξ z 1) x) +
    ω₁ x * ω₃ x * partial2 0 (fun z ↦ ξ z 1) x +
    ω₂ x * ω₃ x * partial2 1 (fun z ↦ ξ z 0) x +
    ξ x 0 * partial2 0 ω₃ x + ξ x 1 * partial2 1 ω₃ x

/-- Pointwise evaluation of `ex22Omega1`. -/
@[simp, grind =] theorem ex22Omega1_apply (ω₁ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    ex22Omega1 ω₁ ξ x =
      partial2 1 (fun z ↦ ξ z 0) x + ω₁ x * partial2 1 (fun z ↦ ξ z 1) x -
        ω₁ x * partial2 0 (fun z ↦ ξ z 0) x - (ω₁ x) ^ 2 * partial2 0 (fun z ↦ ξ z 1) x +
        ξ x 0 * partial2 0 ω₁ x + ξ x 1 * partial2 1 ω₁ x := by rfl

/-- Pointwise evaluation of `ex22Omega2`. -/
@[simp, grind =] theorem ex22Omega2_apply (ω₂ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    ex22Omega2 ω₂ ξ x =
      partial2 0 (fun z ↦ ξ z 1) x + ω₂ x * partial2 0 (fun z ↦ ξ z 0) x -
        ω₂ x * partial2 1 (fun z ↦ ξ z 1) x - (ω₂ x) ^ 2 * partial2 1 (fun z ↦ ξ z 0) x +
        ξ x 0 * partial2 0 ω₂ x + ξ x 1 * partial2 1 ω₂ x := by rfl

/-- Pointwise evaluation of `ex22Omega3`. -/
@[simp, grind =] theorem ex22Omega3_apply (ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ)
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    ex22Omega3 ω₁ ω₂ ω₃ ξ x =
      ω₃ x * (partial2 0 (fun z ↦ ξ z 0) x + partial2 1 (fun z ↦ ξ z 1) x) +
        ω₁ x * ω₃ x * partial2 0 (fun z ↦ ξ z 1) x +
        ω₂ x * ω₃ x * partial2 1 (fun z ↦ ξ z 0) x +
        ξ x 0 * partial2 0 ω₃ x + ξ x 1 * partial2 1 ω₃ x := by rfl

/-- Jacobian density Medolaghi identity: for `D(x) = ω³(x)(1 - ω¹(x) ω²(x))`,
`D (ξ¹₁ + ξ²₂) + ξʳ ∂ᵣ D = (1 - ω¹ ω²) Ω³ - ω² ω³ Ω¹ - ω¹ ω³ Ω²`. -/
theorem ex22_jacobian_density_identity {ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ}
    {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (h1 : DifferentiableAt ℝ ω₁ x) (h2 : DifferentiableAt ℝ ω₂ x)
    (h3 : DifferentiableAt ℝ ω₃ x) :
    let D : (Fin 2 → ℝ) → ℝ := fun z ↦ ω₃ z * (1 - ω₁ z * ω₂ z)
    D x * (partial2 0 (fun z ↦ ξ z 0) x + partial2 1 (fun z ↦ ξ z 1) x) +
      ξ x 0 * partial2 0 D x + ξ x 1 * partial2 1 D x =
      (1 - ω₁ x * ω₂ x) * ex22Omega3 ω₁ ω₂ ω₃ ξ x -
      ω₂ x * ω₃ x * ex22Omega1 ω₁ ξ x -
      ω₁ x * ω₃ x * ex22Omega2 ω₂ ξ x := by
  intro D
  have h12 : DifferentiableAt ℝ (fun z ↦ 1 - ω₁ z * ω₂ z) x :=
    (differentiableAt_const 1).sub (h1.mul h2)
  have hD : ∀ i : Fin 2, partial2 i D x =
      partial2 i ω₃ x * (1 - ω₁ x * ω₂ x) -
      ω₃ x * (partial2 i ω₁ x * ω₂ x + ω₁ x * partial2 i ω₂ x) := by
    intro i
    change partial2 i (fun z ↦ ω₃ z * (1 - ω₁ z * ω₂ z)) x = _
    have hm : DifferentiableAt ℝ (fun z ↦ ω₁ z * ω₂ z) x := h1.mul h2
    rw [partial2_mul h3 h12, partial2_sub (differentiableAt_const 1) hm,
      partial2_const, partial2_mul h1 h2]
    ring
  rw [hD 0, hD 1]
  simp only [D, ex22Omega1_apply, ex22Omega2_apply, ex22Omega3_apply]
  ring

/-- Corollary: if `Ω¹ = Ω² = Ω³ = 0` at `x`, then `D (ξ¹₁ + ξ²₂) + ξʳ ∂ᵣ D = 0`. -/
theorem ex22_jacobian_density_eq_zero {ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ}
    {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (h1 : DifferentiableAt ℝ ω₁ x) (h2 : DifferentiableAt ℝ ω₂ x)
    (h3 : DifferentiableAt ℝ ω₃ x)
    (ho1 : ex22Omega1 ω₁ ξ x = 0) (ho2 : ex22Omega2 ω₂ ξ x = 0)
    (ho3 : ex22Omega3 ω₁ ω₂ ω₃ ξ x = 0) :
    let D : (Fin 2 → ℝ) → ℝ := fun z ↦ ω₃ z * (1 - ω₁ z * ω₂ z)
    D x * (partial2 0 (fun z ↦ ξ z 0) x + partial2 1 (fun z ↦ ξ z 1) x) +
      ξ x 0 * partial2 0 D x + ξ x 1 * partial2 1 D x = 0 := by
  dsimp only
  rw [ex22_jacobian_density_identity h1 h2 h3, ho1, ho2, ho3]
  ring

end Papers.arxiv_2105_15126
