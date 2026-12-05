module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia
   Guo, Michail Matthaiou, Bo Gao, "Model-based Learning Network for 3-D Localization in mmWave
   Communications", arXiv:2103.11122 (v1), https://arxiv.org/abs/2103.11122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# 3-D mmWave CRAN Euclidean Geometry, Orthonormal Spherical Frame, and Angle Charts

Foundational geometric definitions, smooth spherical basis frames, local four-quadrant angle
charts, and Fréchet derivative lemmas for 3-D moving UE and single-bounce scatterer localization
in millimeter-wave CRAN systems.

## Main declarations

* `vec3`, `stateVec6`, `statePos`, `stateVel`, `PathMeas`: constructors and accessors for 3-D
  Euclidean vectors, 6-D position-velocity state vectors, and per-path channel measurement tuples.
* `unitDir`, `azOrthVec`, `elOrthVec`: right-handed orthonormal spherical basis
  $(\mathbf{a}, \mathbf{c}, \mathbf{d})$ attached to azimuth $\phi$ and elevation $\theta$.
* `azChart`, `elChart`: local smooth four-quadrant spherical angle charts around any reference
  azimuth $\phi_0$, together with exact Fréchet derivatives matching Appendix B and counterexample
  `arctan_azimuth_counterexample` documenting the quadrant restriction of principal-branch
  $\arctan$.

## Source correspondence

From `paper.tex` (`arXiv:2103.11122v1`):

* Section II-A (`paper.tex:234-245`): 3-D system geometry and 6-D state vectors.
* Section II-C (`\label{nf}`, `paper.tex:335-341`, Eqs. (10), (11)): AOA mappings.
* Section III-A (`\label{da}`, `paper.tex:352`): per-path channel tuple `PathMeas`.
* Section IV-A (`paper.tex:458-484`): spherical frame `(a, c, d)`.
* Appendix B (`\label{D}`, `paper.tex:1541`, `1560`): angle gradients.

## Formalization notes

* Eq. (10) (`paper.tex:335`) writes $\phi_n^\circ = \arctan((y^\circ - y_n^b)/(x^\circ - x_n^b))$
  using the principal-branch $\arctan$; for RRHs with $x^\circ < x_n^b$ (such as RRH 2 in
  Table II, `paper.tex:935`), principal $\arctan$ reverses the horizontal direction vector
  (proved in
  `arctan_azimuth_counterexample`), requiring the four-quadrant azimuth chart `azChart`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2103_11122

/-! ### 1. 3-D Euclidean Vectors and State Helpers -/

/-- Construct a 3-D Euclidean vector `[x, y, z]ᵀ` in `EuclideanSpace ℝ (Fin 3)`. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

lemma vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl

@[simp]
lemma vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := by rfl

@[simp]
lemma vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := by rfl

@[simp]
lemma vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := by rfl

lemma vec3_eta (v : EuclideanSpace ℝ (Fin 3)) : vec3 (v 0) (v 1) (v 2) = v := by
  ext i
  fin_cases i <;> simp

lemma inner_eq_sum_fin3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

@[simp]
lemma vec3_inner (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [inner_eq_sum_fin3]
  simp

lemma norm_sq_eq_sum_fin3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_fin3]
  ring

@[simp]
lemma vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma smul_vec3 (c x y z : ℝ) :
    c • vec3 x y z = vec3 (c * x) (c * y) (c * z) := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma neg_vec3 (x y z : ℝ) :
    -vec3 x y z = vec3 (-x) (-y) (-z) := by
  ext i
  fin_cases i <;> simp

/-- Pack position `u` and velocity `uDot` in `ℝ³` into a 6-D state vector `Fin 6 → ℝ`. -/
def stateVec6 (u uDot : EuclideanSpace ℝ (Fin 3)) : Fin 6 → ℝ :=
  ![u 0, u 1, u 2, uDot 0, uDot 1, uDot 2]

lemma stateVec6_def (u uDot : EuclideanSpace ℝ (Fin 3)) :
    stateVec6 u uDot = ![u 0, u 1, u 2, uDot 0, uDot 1, uDot 2] := by rfl

@[simp]
lemma stateVec6_zero (u uDot : EuclideanSpace ℝ (Fin 3)) : stateVec6 u uDot 0 = u 0 := by rfl

@[simp]
lemma stateVec6_one (u uDot : EuclideanSpace ℝ (Fin 3)) : stateVec6 u uDot 1 = u 1 := by rfl

@[simp]
lemma stateVec6_two (u uDot : EuclideanSpace ℝ (Fin 3)) : stateVec6 u uDot 2 = u 2 := by rfl

@[simp]
lemma stateVec6_three (u uDot : EuclideanSpace ℝ (Fin 3)) :
    stateVec6 u uDot 3 = uDot 0 := by rfl

@[simp]
lemma stateVec6_four (u uDot : EuclideanSpace ℝ (Fin 3)) :
    stateVec6 u uDot 4 = uDot 1 := by rfl

@[simp]
lemma stateVec6_five (u uDot : EuclideanSpace ℝ (Fin 3)) :
    stateVec6 u uDot 5 = uDot 2 := by rfl

/-- Extract the 3-D position component from a 6-D state vector. -/
def statePos (x : Fin 6 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (x 0) (x 1) (x 2)

/-- Extract the 3-D velocity component from a 6-D state vector. -/
def stateVel (x : Fin 6 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (x 3) (x 4) (x 5)

lemma statePos_def (x : Fin 6 → ℝ) : statePos x = vec3 (x 0) (x 1) (x 2) := by rfl

lemma stateVel_def (x : Fin 6 → ℝ) : stateVel x = vec3 (x 3) (x 4) (x 5) := by rfl

@[simp]
lemma statePos_stateVec6 (u uDot : EuclideanSpace ℝ (Fin 3)) :
    statePos (stateVec6 u uDot) = u := by
  simpa [statePos_def] using vec3_eta u

@[simp]
lemma stateVel_stateVec6 (u uDot : EuclideanSpace ℝ (Fin 3)) :
    stateVel (stateVec6 u uDot) = uDot := by
  simpa [stateVel_def] using vec3_eta uDot

@[simp]
lemma stateVec6_statePos_stateVel (x : Fin 6 → ℝ) :
    stateVec6 (statePos x) (stateVel x) = x := by
  ext i
  fin_cases i <;> simp [statePos_def, stateVel_def]

lemma dotProduct_stateVec6 (a b : EuclideanSpace ℝ (Fin 3)) (x : Fin 6 → ℝ) :
    ![a 0, a 1, a 2, b 0, b 1, b 2] ⬝ᵥ x = ⟪a, statePos x⟫ + ⟪b, stateVel x⟫ := by
  simp [dotProduct, Fin.sum_univ_six, statePos_def, stateVel_def, inner_eq_sum_fin3]
  ring

/-- Extracted channel path parameters `(φ, θ, τ, ν)` for one propagation path
(`paper.tex:352`). -/
@[ext]
structure PathMeas where
  /-- Azimuth angle of arrival `φ`. -/
  φ : ℝ
  /-- Elevation angle of arrival `θ`. -/
  θ : ℝ
  /-- Propagation delay `τ`. -/
  τ : ℝ
  /-- Doppler frequency shift `ν`. -/
  ν : ℝ

/-! ### 2. Orthonormal Spherical Frame `(a, c, d)` and Its Derivatives -/

/-- Unit direction vector `a(φ, θ) = [cos θ cos φ, cos θ sin φ, sin θ]ᵀ` (`paper.tex:458`). -/
noncomputable def unitDir (φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (Real.cos θ * Real.cos φ) (Real.cos θ * Real.sin φ) (Real.sin θ)

/-- Azimuth orthogonal unit vector `c(φ) = [-sin φ, cos φ, 0]ᵀ` (`paper.tex:484`). -/
noncomputable def azOrthVec (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (-Real.sin φ) (Real.cos φ) 0

/-- Elevation orthogonal unit vector `d(φ, θ) = [-sin θ cos φ, -sin θ sin φ, cos θ]ᵀ`
(`paper.tex:484`). -/
noncomputable def elOrthVec (φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (-Real.sin θ * Real.cos φ) (-Real.sin θ * Real.sin φ) (Real.cos θ)

lemma unitDir_def (φ θ : ℝ) :
    unitDir φ θ = vec3 (Real.cos θ * Real.cos φ) (Real.cos θ * Real.sin φ) (Real.sin θ) := by rfl

lemma azOrthVec_def (φ : ℝ) :
    azOrthVec φ = vec3 (-Real.sin φ) (Real.cos φ) 0 := by rfl

lemma elOrthVec_def (φ θ : ℝ) :
    elOrthVec φ θ = vec3 (-Real.sin θ * Real.cos φ) (-Real.sin θ * Real.sin φ) (Real.cos θ) := by
  rfl

lemma inner_unitDir_self (φ θ : ℝ) : ⟪unitDir φ θ, unitDir φ θ⟫ = 1 := by
  rw [unitDir_def, vec3_inner]
  calc
    Real.cos θ * Real.cos φ * (Real.cos θ * Real.cos φ) +
        Real.cos θ * Real.sin φ * (Real.cos θ * Real.sin φ) + Real.sin θ * Real.sin θ
      = (Real.cos θ) ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) + (Real.sin θ) ^ 2 := by ring
    _ = (Real.cos θ) ^ 2 * 1 + (Real.sin θ) ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by rw [mul_one, Real.cos_sq_add_sin_sq]

@[simp]
lemma norm_unitDir (φ θ : ℝ) : ‖unitDir φ θ‖ = 1 := by
  have hsq : ‖unitDir φ θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitDir_self]
  nlinarith [norm_nonneg (unitDir φ θ)]

lemma inner_azOrthVec_self (φ : ℝ) : ⟪azOrthVec φ, azOrthVec φ⟫ = 1 := by
  rw [azOrthVec_def, vec3_inner]
  calc
    -Real.sin φ * -Real.sin φ + Real.cos φ * Real.cos φ + 0 * 0
      = (Real.sin φ) ^ 2 + (Real.cos φ) ^ 2 := by ring
    _ = 1 := Real.sin_sq_add_cos_sq φ

@[simp]
lemma norm_azOrthVec (φ : ℝ) : ‖azOrthVec φ‖ = 1 := by
  have hsq : ‖azOrthVec φ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_azOrthVec_self]
  nlinarith [norm_nonneg (azOrthVec φ)]

lemma inner_elOrthVec_self (φ θ : ℝ) : ⟪elOrthVec φ θ, elOrthVec φ θ⟫ = 1 := by
  rw [elOrthVec_def, vec3_inner]
  calc
    -Real.sin θ * Real.cos φ * (-Real.sin θ * Real.cos φ) +
        -Real.sin θ * Real.sin φ * (-Real.sin θ * Real.sin φ) + Real.cos θ * Real.cos θ
      = (Real.sin θ) ^ 2 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) + (Real.cos θ) ^ 2 := by ring
    _ = (Real.sin θ) ^ 2 * 1 + (Real.cos θ) ^ 2 := by rw [Real.cos_sq_add_sin_sq]
    _ = 1 := by rw [mul_one, Real.sin_sq_add_cos_sq]

@[simp]
lemma norm_elOrthVec (φ θ : ℝ) : ‖elOrthVec φ θ‖ = 1 := by
  have hsq : ‖elOrthVec φ θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_elOrthVec_self]
  nlinarith [norm_nonneg (elOrthVec φ θ)]

@[simp]
lemma inner_unitDir_azOrthVec (φ θ : ℝ) : ⟪unitDir φ θ, azOrthVec φ⟫ = 0 := by
  rw [unitDir_def, azOrthVec_def, vec3_inner]
  ring

@[simp]
lemma inner_azOrthVec_unitDir (φ θ : ℝ) : ⟪azOrthVec φ, unitDir φ θ⟫ = 0 := by
  rw [real_inner_comm, inner_unitDir_azOrthVec]

@[simp]
lemma inner_unitDir_elOrthVec (φ θ : ℝ) : ⟪unitDir φ θ, elOrthVec φ θ⟫ = 0 := by
  rw [unitDir_def, elOrthVec_def, vec3_inner]
  calc
    Real.cos θ * Real.cos φ * (-Real.sin θ * Real.cos φ) +
        Real.cos θ * Real.sin φ * (-Real.sin θ * Real.sin φ) + Real.sin θ * Real.cos θ
      = -Real.cos θ * Real.sin θ * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) +
          Real.sin θ * Real.cos θ := by ring
    _ = -Real.cos θ * Real.sin θ * 1 + Real.sin θ * Real.cos θ := by rw [Real.cos_sq_add_sin_sq]
    _ = 0 := by ring

@[simp]
lemma inner_elOrthVec_unitDir (φ θ : ℝ) : ⟪elOrthVec φ θ, unitDir φ θ⟫ = 0 := by
  rw [real_inner_comm, inner_unitDir_elOrthVec]

@[simp]
lemma inner_azOrthVec_elOrthVec (φ θ : ℝ) : ⟪azOrthVec φ, elOrthVec φ θ⟫ = 0 := by
  rw [azOrthVec_def, elOrthVec_def, vec3_inner]
  ring

@[simp]
lemma inner_elOrthVec_azOrthVec (φ θ : ℝ) : ⟪elOrthVec φ θ, azOrthVec φ⟫ = 0 := by
  rw [real_inner_comm, inner_azOrthVec_elOrthVec]

/-- Orthonormal frame expansion of any 3-D vector `w` in `{a(φ, θ), c(φ), d(φ, θ)}`. -/
lemma eq_frame_sum (φ θ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    w = ⟪unitDir φ θ, w⟫ • unitDir φ θ + ⟪azOrthVec φ, w⟫ • azOrthVec φ +
      ⟪elOrthVec φ θ, w⟫ • elOrthVec φ θ := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, unitDir_def, vec3_def, Nat.succ_eq_add_one,
      Nat.reduceAdd, inner_eq_sum_fin3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, azOrthVec_def, neg_mul, zero_mul, add_zero, elOrthVec_def,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_neg]
    calc
      w 0 = w 0 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) * (Real.cos φ) ^ 2 +
            w 0 * (Real.sin φ) ^ 2 +
            ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 - 1) * (Real.cos φ * Real.sin φ * w 1) := by
          rw [Real.cos_sq_add_sin_sq, mul_one, sub_self, zero_mul, add_zero]
          calc
            w 0 = w 0 * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by
                  rw [Real.cos_sq_add_sin_sq, mul_one]
            _ = _ := by ring
      _ = _ := by ring
  · simp only [Fin.mk_one, Fin.isValue, unitDir_def, vec3_def, Nat.succ_eq_add_one,
      Nat.reduceAdd, inner_eq_sum_fin3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, azOrthVec_def, neg_mul, zero_mul, add_zero, elOrthVec_def,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_neg]
    calc
      w 1 = w 1 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) * (Real.sin φ) ^ 2 +
            w 1 * (Real.cos φ) ^ 2 +
            ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 - 1) * (Real.cos φ * Real.sin φ * w 0) := by
          rw [Real.cos_sq_add_sin_sq, mul_one, sub_self, zero_mul, add_zero]
          calc
            w 1 = w 1 * ((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) := by
                  rw [Real.sin_sq_add_cos_sq, mul_one]
            _ = _ := by ring
      _ = _ := by ring
  · simp only [Fin.reduceFinMk, Fin.isValue, unitDir_def, vec3_def, Nat.succ_eq_add_one,
      Nat.reduceAdd, inner_eq_sum_fin3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, azOrthVec_def, neg_mul, zero_mul, add_zero, elOrthVec_def,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_zero]
    calc
      w 2 = w 2 * ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
      _ = _ := by ring

lemma unitDir_eq_basis_sum (φ θ : ℝ) :
    unitDir φ θ = (Real.cos θ * Real.cos φ) • vec3 1 0 0 +
      (Real.cos θ * Real.sin φ) • vec3 0 1 0 + (Real.sin θ) • vec3 0 0 1 := by
  ext i
  fin_cases i <;> simp [unitDir_def]

lemma elOrthVec_eq_basis_sum (φ θ : ℝ) :
    elOrthVec φ θ = (-Real.sin θ * Real.cos φ) • vec3 1 0 0 +
      (-Real.sin θ * Real.sin φ) • vec3 0 1 0 + (Real.cos θ) • vec3 0 0 1 := by
  ext i
  fin_cases i <;> simp [elOrthVec_def]

/-- Exact Fréchet derivative of `(φ, θ) ↦ unitDir φ θ`. -/
lemma hasFDerivAt_unitDir (φ θ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => unitDir p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Real.cos θ • azOrthVec φ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (elOrthVec φ θ)) (φ, θ) := by
  have h_fst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (φ, θ) :=
    hasFDerivAt_fst
  have h_snd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (φ, θ) :=
    hasFDerivAt_snd
  have hc2 := HasDerivAt.comp_hasFDerivAt (φ, θ) (Real.hasDerivAt_cos θ) h_snd
  have hs2 := HasDerivAt.comp_hasFDerivAt (φ, θ) (Real.hasDerivAt_sin θ) h_snd
  have hc1 := HasDerivAt.comp_hasFDerivAt (φ, θ) (Real.hasDerivAt_cos φ) h_fst
  have hs1 := HasDerivAt.comp_hasFDerivAt (φ, θ) (Real.hasDerivAt_sin φ) h_fst
  have h0 := (hc2.mul hc1).smul_const (vec3 1 0 0)
  have h1 := (hc2.mul hs1).smul_const (vec3 0 1 0)
  have h2 := hs2.smul_const (vec3 0 0 1)
  have hsum := (h0.add h1).add h2
  convert hsum using 1
  · funext p
    exact unitDir_eq_basis_sum p.1 p.2
  · apply ContinuousLinearMap.ext
    intro d
    ext i
    fin_cases i <;>
      simp [azOrthVec_def, elOrthVec_def, ContinuousLinearMap.smulRight_apply] <;> ring

/-- Time derivative of `t ↦ unitDir (φ t) (θ t)`. -/
lemma hasDerivAt_unitDir {φ θ : ℝ → ℝ} {φDot θDot t : ℝ}
    (hφ : HasDerivAt φ φDot t) (hθ : HasDerivAt θ θDot t) :
    HasDerivAt (fun s => unitDir (φ s) (θ s))
      ((φDot * Real.cos (θ t)) • azOrthVec (φ t) + θDot • elOrthVec (φ t) (θ t)) t := by
  have hprod : HasDerivAt (fun s => (φ s, θ s)) (φDot, θDot) t := hφ.prodMk hθ
  have hcomp := (hasFDerivAt_unitDir (φ t) (θ t)).comp_hasDerivAt t hprod
  refine hcomp.congr_deriv ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_smul]

/-- Derivative of `φ ↦ azOrthVec φ`. -/
lemma hasDerivAt_azOrthVec (φ : ℝ) :
    HasDerivAt azOrthVec (vec3 (-Real.cos φ) (-Real.sin φ) 0) φ := by
  have h0 := (Real.hasDerivAt_sin φ).neg.smul_const (vec3 1 0 0)
  have h1 := (Real.hasDerivAt_cos φ).smul_const (vec3 0 1 0)
  have hadd := h0.add h1
  convert hadd using 1
  · funext ψ
    ext i
    fin_cases i <;> simp [azOrthVec_def]
  · ext i
    fin_cases i <;> simp

/-- Exact Fréchet derivative of `(φ, θ) ↦ elOrthVec φ θ`. -/
lemma hasFDerivAt_elOrthVec (φ θ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => elOrthVec p.1 p.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((-Real.sin θ) • azOrthVec φ) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (-unitDir φ θ)) (φ, θ) := by
  have h_fst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (φ, θ) :=
    hasFDerivAt_fst
  have h_snd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (φ, θ) :=
    hasFDerivAt_snd
  have hs2 := (HasDerivAt.comp_hasFDerivAt (φ, θ) (Real.hasDerivAt_sin θ) h_snd).neg
  have hc2 := HasDerivAt.comp_hasFDerivAt (φ, θ) (Real.hasDerivAt_cos θ) h_snd
  have hc1 := HasDerivAt.comp_hasFDerivAt (φ, θ) (Real.hasDerivAt_cos φ) h_fst
  have hs1 := HasDerivAt.comp_hasFDerivAt (φ, θ) (Real.hasDerivAt_sin φ) h_fst
  have h0 := (hs2.mul hc1).smul_const (vec3 1 0 0)
  have h1 := (hs2.mul hs1).smul_const (vec3 0 1 0)
  have h2 := hc2.smul_const (vec3 0 0 1)
  have hsum := (h0.add h1).add h2
  convert hsum using 1
  · funext p
    exact elOrthVec_eq_basis_sum p.1 p.2
  · apply ContinuousLinearMap.ext
    intro d
    ext i
    fin_cases i <;>
      simp [unitDir_def, azOrthVec_def, ContinuousLinearMap.smulRight_apply] <;> ring

/-- Inner product of `unitDir φ θ` with `azOrthVec'` is `-cos θ` (`paper.tex:1457`). -/
lemma inner_unitDir_azOrthVec_deriv (φ θ : ℝ) :
    ⟪unitDir φ θ, vec3 (-Real.cos φ) (-Real.sin φ) 0⟫ = -Real.cos θ := by
  rw [unitDir_def, vec3_inner]
  calc
    Real.cos θ * Real.cos φ * -Real.cos φ + Real.cos θ * Real.sin φ * -Real.sin φ +
        Real.sin θ * 0
      = -Real.cos θ * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) := by ring
    _ = -Real.cos θ := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-! ### 3. Local Smooth Spherical Angle Charts and Eq. (10) Discrepancy -/

/-- Local smooth azimuth chart around reference azimuth `φ₀`:
`azChart φ₀ p = φ₀ + arctan (⟪azOrthVec φ₀, p⟫ / ⟪vec3 (cos φ₀) (sin φ₀) 0, p⟫)`.
Agrees with principal `arctan (p₁ / p₀)` when `φ₀ = 0`, and represents four-quadrant azimuth
around any direction `(cos φ₀, sin φ₀)` where `⟪vec3 (cos φ₀) (sin φ₀) 0, p⟫ > 0`. -/
noncomputable def azChart (φ₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  φ₀ + Real.arctan (⟪azOrthVec φ₀, p⟫ / ⟪vec3 (Real.cos φ₀) (Real.sin φ₀) 0, p⟫)

/-- Elevation angle `elChart p = arcsin (p₂ / ‖p‖)` (`paper.tex:335`). -/
noncomputable def elChart (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arcsin (p 2 / ‖p‖)

lemma azChart_def (φ₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    azChart φ₀ p =
      φ₀ + Real.arctan (⟪azOrthVec φ₀, p⟫ / ⟪vec3 (Real.cos φ₀) (Real.sin φ₀) 0, p⟫) := by
  rfl

lemma elChart_def (p : EuclideanSpace ℝ (Fin 3)) :
    elChart p = Real.arcsin (p 2 / ‖p‖) := by rfl

lemma azChart_zero_eq_arctan (p : EuclideanSpace ℝ (Fin 3)) :
    azChart 0 p = Real.arctan (p 1 / p 0) := by
  simp [azChart_def, azOrthVec_def, inner_eq_sum_fin3]

lemma azChart_at_unitDir {r φ₀ θ₀ : ℝ} (_hr : 0 < r) (_hcos : 0 < Real.cos θ₀) :
    azChart φ₀ (r • unitDir φ₀ θ₀) = φ₀ := by
  rw [azChart_def, real_inner_smul_right, real_inner_smul_right, inner_azOrthVec_unitDir,
    mul_zero, zero_div, Real.arctan_zero, add_zero]

lemma elChart_at_unitDir {r φ₀ θ₀ : ℝ} (hr : 0 < r)
    (hθ : θ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    elChart (r • unitDir φ₀ θ₀) = θ₀ := by
  rw [elChart_def, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le,
    norm_unitDir, mul_one, unitDir_def, vec3_apply_two, mul_div_cancel_left₀ _ hr.ne']
  exact Real.arcsin_sin hθ.1.le hθ.2.le

/-- Fréchet derivative of `p ↦ ‖p‖` at `p ≠ 0` is `v ↦ ⟪(‖p‖⁻¹) • p, v⟫`. -/
lemma hasFDerivAt_norm_euclid {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => ‖q‖)
      ((innerSL ℝ) ((‖p‖⁻¹) • p)) p := by
  have hsq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => ‖q‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ p)) p :=
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hcomp := hsq.sqrt (sq_pos_of_pos hnorm_pos).ne'
  convert hcomp using 1
  · funext q
    simp [Real.sqrt_sq (norm_nonneg q)]
  · apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [Real.sqrt_sq hnorm_pos.le]
    field_simp [hnorm_pos.ne']

/-- Exact Fréchet derivative of `azChart φ₀` at `p = r • unitDir φ₀ θ₀` (`paper.tex:1541`,
eq. `p3`): `∇ (azChart φ₀)(p) = (r * cos θ₀)⁻¹ • c(φ₀)`. -/
lemma hasFDerivAt_azChart {r φ₀ θ₀ : ℝ} (hr : 0 < r) (hcos : 0 < Real.cos θ₀) :
    HasFDerivAt (azChart φ₀)
      ((innerSL ℝ) (((r * Real.cos θ₀)⁻¹) • azOrthVec φ₀)) (r • unitDir φ₀ θ₀) := by
  let p₀ := r • unitDir φ₀ θ₀
  let eFwd := vec3 (Real.cos φ₀) (Real.sin φ₀) 0
  have hf : HasFDerivAt (fun p => ⟪azOrthVec φ₀, p⟫) (innerSL ℝ (azOrthVec φ₀)) p₀ :=
    (innerSL ℝ (azOrthVec φ₀)).hasFDerivAt
  have hg : HasFDerivAt (fun p => ⟪eFwd, p⟫) (innerSL ℝ eFwd) p₀ :=
    (innerSL ℝ eFwd).hasFDerivAt
  have hg_val : ⟪eFwd, p₀⟫ = r * Real.cos θ₀ := by
    simp only [p₀, eFwd, real_inner_smul_right, unitDir_def, vec3_inner]
    calc
      r * (Real.cos φ₀ * (Real.cos θ₀ * Real.cos φ₀) +
          Real.sin φ₀ * (Real.cos θ₀ * Real.sin φ₀) + 0 * Real.sin θ₀)
        = r * Real.cos θ₀ * ((Real.cos φ₀) ^ 2 + (Real.sin φ₀) ^ 2) := by ring
      _ = r * Real.cos θ₀ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hf_val : ⟪azOrthVec φ₀, p₀⟫ = 0 := by
    simp [p₀, real_inner_smul_right]
  have hrcos : r * Real.cos θ₀ ≠ 0 := (mul_pos hr hcos).ne'
  have hg_inv : HasFDerivAt (fun p => (⟪eFwd, p⟫)⁻¹)
      ((-(⟪eFwd, p₀⟫ ^ 2)⁻¹) • innerSL ℝ eFwd) p₀ := by
    have := (hasDerivAt_inv (by rw [hg_val]; exact hrcos)).comp_hasFDerivAt p₀ hg
    simpa [Function.comp_def, smul_smul] using this
  have hdiv := hf.mul hg_inv
  have harctan : HasDerivAt Real.arctan (1 / (1 + (⟪azOrthVec φ₀, p₀⟫ / ⟪eFwd, p₀⟫) ^ 2))
      (⟪azOrthVec φ₀, p₀⟫ / ⟪eFwd, p₀⟫) :=
    Real.hasDerivAt_arctan _
  have hcomp := (harctan.comp_hasFDerivAt p₀ hdiv).const_add φ₀
  convert hcomp using 1
  · funext p
    simp [azChart_def, eFwd, div_eq_mul_inv]
  · apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    rw [hf_val, hg_val]
    field_simp [hrcos]
    ring

/-- Exact Fréchet derivative of `elChart` at `p = r • unitDir φ₀ θ₀` (`paper.tex:1560`,
eq. `p5`): `∇ elChart(p) = r⁻¹ • d(φ₀, θ₀)`. -/
lemma hasFDerivAt_elChart {r φ₀ θ₀ : ℝ} (hr : 0 < r)
    (hθ : θ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasFDerivAt elChart
      ((innerSL ℝ) (r⁻¹ • elOrthVec φ₀ θ₀)) (r • unitDir φ₀ θ₀) := by
  let p₀ := r • unitDir φ₀ θ₀
  have hp₀_ne : p₀ ≠ 0 := smul_ne_zero hr.ne' (by
    intro h
    have := norm_unitDir φ₀ θ₀
    rw [h, norm_zero] at this
    norm_num at this)
  have hnorm_p₀ : ‖p₀‖ = r := by
    simp [p₀, norm_smul, Real.norm_of_nonneg hr.le]
  have hp2 : p₀ 2 = r * Real.sin θ₀ := by
    simp [p₀, unitDir_def]
  have hcoord : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => p 2)
      (innerSL ℝ (vec3 0 0 1)) p₀ := by
    convert (innerSL ℝ (vec3 0 0 1)).hasFDerivAt using 1
    funext p
    simp [inner_eq_sum_fin3]
  have hnorm : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => ‖p‖)
      (innerSL ℝ (unitDir φ₀ θ₀)) p₀ := by
    convert hasFDerivAt_norm_euclid hp₀_ne using 2
    simp [p₀, hnorm_p₀, smul_smul, inv_mul_cancel₀ hr.ne']
  have hnorm_inv : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => ‖p‖⁻¹)
      ((-(‖p₀‖ ^ 2)⁻¹) • innerSL ℝ (unitDir φ₀ θ₀)) p₀ := by
    have := (hasDerivAt_inv (by rw [hnorm_p₀]; exact hr.ne')).comp_hasFDerivAt p₀ hnorm
    simpa [Function.comp_def, smul_smul] using this
  have hdiv := hcoord.mul hnorm_inv
  have hcos_pos : 0 < Real.cos θ₀ := Real.cos_pos_of_mem_Ioo hθ
  have hsin_ne_neg1 : Real.sin θ₀ ≠ -1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₀, sq_pos_of_pos hcos_pos]
  have hsin_ne_1 : Real.sin θ₀ ≠ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₀, sq_pos_of_pos hcos_pos]
  have hratio_lt : p₀ 2 / ‖p₀‖ = Real.sin θ₀ := by
    rw [hp2, hnorm_p₀, mul_div_cancel_left₀ _ hr.ne']
  have harcsin : HasDerivAt Real.arcsin (Real.cos θ₀)⁻¹ (p₀ 2 * ‖p₀‖⁻¹) := by
    rw [← div_eq_mul_inv, hratio_lt]
    have hsqrt : Real.sqrt (1 - Real.sin θ₀ ^ 2) = Real.cos θ₀ := by
      rw [← Real.cos_sq', Real.sqrt_sq hcos_pos.le]
    have harcs := Real.hasDerivAt_arcsin hsin_ne_neg1 hsin_ne_1
    simpa [hsqrt, one_div] using harcs
  have hcomp := harcsin.comp_hasFDerivAt p₀ hdiv
  convert hcomp using 1
  · funext p
    simp [elChart_def, div_eq_mul_inv]
  · apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply, add_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
    rw [hnorm_p₀, hp2]
    have hvec : ⟪elOrthVec φ₀ θ₀, v⟫ * Real.cos θ₀ =
        ⟪vec3 0 0 1, v⟫ - Real.sin θ₀ * ⟪unitDir φ₀ θ₀, v⟫ := by
      simp only [elOrthVec_def, unitDir_def, inner_eq_sum_fin3, vec3_apply_zero, vec3_apply_one,
        vec3_apply_two]
      calc
        ((-Real.sin θ₀ * Real.cos φ₀) * v 0 + (-Real.sin θ₀ * Real.sin φ₀) * v 1 +
            Real.cos θ₀ * v 2) * Real.cos θ₀
          = -(Real.sin θ₀ * (Real.cos θ₀ * Real.cos φ₀ * v 0 +
              Real.cos θ₀ * Real.sin φ₀ * v 1)) +
              (1 - Real.sin θ₀ ^ 2) * v 2 := by
                rw [← Real.cos_sq']
                ring
        _ = _ := by ring
    field_simp [hr.ne', hcos_pos.ne']
    linarith [hvec]

/-- **Formalization note check for Eq. (10) (`paper.tex:335`)**: when `x^\circ < x_n^b` (such as
RRH 2 in Table II, `paper.tex:935`, where `b₂ = [287.5042, 389.5038, 32]ᵀ` and
`u^\circ = [250, 450, 0]ᵀ`), using principal-branch `Real.arctan ((y - y_n)/(x - x_n))` yields
`cos φ > 0`, making `‖u - b‖ • unitDir φ θ ≠ u - b`. -/
theorem arctan_azimuth_counterexample :
    let u : EuclideanSpace ℝ (Fin 3) := vec3 250 450 0
    let b₂ : EuclideanSpace ℝ (Fin 3) := vec3 287.5042 389.5038 32
    let φ := Real.arctan ((u 1 - b₂ 1) / (u 0 - b₂ 0))
    let θ := elChart (u - b₂)
    ‖u - b₂‖ • unitDir φ θ ≠ u - b₂ := by
  intro u b₂ φ θ heq
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) heq
  simp only [PiLp.smul_apply, smul_eq_mul, unitDir_def, vec3_apply_zero] at h0
  have hθ_range : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hcosθ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ_range
  have hφ_range : φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hcosφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ_range
  have hlhs : 0 ≤ ‖u - b₂‖ * (Real.cos θ * Real.cos φ) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg hcosθ hcosφ.le)
  have hrhs : (u - b₂) 0 < 0 := by
    simp [u, b₂]
    norm_num
  linarith

end Papers.arxiv_2103_11122
