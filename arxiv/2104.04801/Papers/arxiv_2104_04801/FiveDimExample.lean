module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipen Ganguly, Nirabhra Basu, Arindam
   Bhattacharyya, "Characteristics of almost conformal Ricci solitons on Sasakian manifold",
   arXiv:2104.04801 (v1), https://arxiv.org/abs/2104.04801. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2104_04801.Defs
public import Papers.arxiv_2104_04801.Heisenberg5Model
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Five-Dimensional Example and Heisenberg Sasakian Countermodel

Formal audit and corrected model for the `5`-dimensional example of `arXiv:2104.04801`:

1. **Bracket disproof for the literal frame vectors** (`paperVec1`–`paperVec5`):
   proves `[e₁, e₂] = e₃ ≠ 2 e₃` and `[e₄, e₅] = -2 e₃ ≠ 2 e₃`.
2. **Corrected `5`-dimensional Heisenberg Sasakian manifold `Heisenberg5`**:
   - Smooth left-invariant metric via `TauCeti.coerciveRiemannianMetric` with orthonormal frame
     `{e₀, e₁, e₂ = ξ, e₃, e₄}` satisfying `[e₀, e₁] = [e₃, e₄] = 2 ξ`.
   - Verified Sasakian structure (`isSasakian_heisenberg5Sasakian`).
   - Exact Ricci components `(-2, -2, 4, -2, -2)` (`ricciTensor_heisenberg5_frame`), refuting
     the paper's `(-2, 3, 4, 4, -1)`.
   - Killing Reeb field `ξ` (`isKillingField_heisenberg5_xi`, `lieDerivMetric_heisenberg5_xi`),
     corrected trace condition `λ = p / 2 - 3 / 5` (`trace_soliton_heisenberg5_xi_iff`), and
     proof that `(ξ, λ, p)` never satisfies the almost conformal Ricci soliton tensor equation
     (`not_isAlmostConformalRicciSoliton_heisenberg5_xi`).

## Source correspondence
- `main.tex` (`arXiv:2104.04801`):
  Section 3 five-dimensional example (lines 399–446, Equations 3.33 / unnumbered displays).

## Formalization notes
- See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_04801

open Bundle CovariantDerivative Metric TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

section FiveDimExample

private abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-! #### Part 1: Literal Coordinate Frame Bracket Disproof -/

/-- Candidate first coordinate frame vector field `2 (x₁ ∂₂ - ∂₀)` on `ℝ⁵`. -/
@[nolint defsWithUnderscore]
def paperVec1 (x : EuclideanSpace ℝ (Fin 5)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E5) x).symm
    ((2 : ℝ) • (x 1 • EuclideanSpace.single 2 (1 : ℝ) - EuclideanSpace.single 0 (1 : ℝ)))

/-- Candidate second coordinate frame vector field `∂₁` on `ℝ⁵`. -/
@[nolint defsWithUnderscore]
def paperVec2 (x : EuclideanSpace ℝ (Fin 5)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E5) x).symm (EuclideanSpace.single 1 (1 : ℝ))

/-- Candidate third coordinate frame vector field `-2 ∂₂` on `ℝ⁵`. -/
@[nolint defsWithUnderscore]
def paperVec3 (x : EuclideanSpace ℝ (Fin 5)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E5) x).symm ((-2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ))

/-- Candidate fourth coordinate frame vector field `2 (x₄ ∂₂ - ∂₃)` on `ℝ⁵`. -/
@[nolint defsWithUnderscore]
def paperVec4 (x : EuclideanSpace ℝ (Fin 5)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E5) x).symm
    ((2 : ℝ) • (x 4 • EuclideanSpace.single 2 (1 : ℝ) - EuclideanSpace.single 3 (1 : ℝ)))

/-- Candidate fifth coordinate frame vector field `-2 ∂₄` on `ℝ⁵`. -/
@[nolint defsWithUnderscore]
def paperVec5 (x : EuclideanSpace ℝ (Fin 5)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) x :=
  (tangentSpaceCastModel 𝓘(ℝ, E5) x).symm ((-2 : ℝ) • EuclideanSpace.single 4 (1 : ℝ))

private theorem hasFDerivAt_paperPair (k0 k1 : Fin 5) (x : E5) :
    HasFDerivAt (fun y : E5 ↦ (2 : ℝ) • (y k0 • EuclideanSpace.single (2 : Fin 5) (1 : ℝ) -
        EuclideanSpace.single k1 (1 : ℝ)))
      ((2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) k0).smulRight
        (EuclideanSpace.single 2 (1 : ℝ)))) x := by
  have hc : HasFDerivAt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) k0)
      (EuclideanSpace.proj (𝕜 := ℝ) k0) x := (EuclideanSpace.proj (𝕜 := ℝ) k0).hasFDerivAt
  have hp : HasFDerivAt (fun y : E5 ↦ y k0 • EuclideanSpace.single (2 : Fin 5) (1 : ℝ))
      ((EuclideanSpace.proj (𝕜 := ℝ) k0).smulRight (EuclideanSpace.single 2 (1 : ℝ))) x := by
    simpa using hc.smul_const (EuclideanSpace.single (2 : Fin 5) (1 : ℝ))
  exact (hp.sub_const (EuclideanSpace.single k1 (1 : ℝ))).const_smul (2 : ℝ)

/-- Bracket computation for `(paperVec1, paperVec2)`: `[e₁, e₂] = e₃ ≠ 2 e₃`. -/
theorem mlieBracket_paperVec1_paperVec2 (x : EuclideanSpace ℝ (Fin 5)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) paperVec1 paperVec2 x = paperVec3 x ∧
      mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) paperVec1 paperVec2 x ≠
        (2 : ℝ) • paperVec3 x := by
  have hbr : mlieBracket 𝓘(ℝ, E5) paperVec1 paperVec2 x =
      -fderiv ℝ (paperVec1 : E5 → E5) x (EuclideanSpace.single 1 (1 : ℝ)) :=
    mlieBracket_const_right_model_space paperVec1 (EuclideanSpace.single 1 (1 : ℝ)) x
  have hres : mlieBracket 𝓘(ℝ, E5) paperVec1 paperVec2 x = paperVec3 x := by
    have hfun : (paperVec1 : E5 → E5) = fun y : E5 ↦ (2 : ℝ) •
        (y 1 • EuclideanSpace.single (2 : Fin 5) (1 : ℝ) -
          EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) := rfl
    rw [hbr]
    change -(fderiv ℝ (paperVec1 : E5 → E5) x (EuclideanSpace.single 1 (1 : ℝ))) =
      ((-2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ) : E5)
    rw [hfun, (hasFDerivAt_paperPair 1 0 x).fderiv]
    ext i; fin_cases i <;> simp
  refine ⟨hres, ?_⟩
  rw [hres]
  intro heq
  have h2 := congrArg (fun v : TangentSpace 𝓘(ℝ, E5) x ↦
    (tangentSpaceCastModel 𝓘(ℝ, E5) x v) 2) heq
  simp [paperVec3] at h2

/-- Bracket computation for `(paperVec4, paperVec5)`: `[e₄, e₅] = -2 e₃ ≠ 2 e₃`. -/
theorem mlieBracket_paperVec4_paperVec5 (x : EuclideanSpace ℝ (Fin 5)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) paperVec4 paperVec5 x = (-2 : ℝ) • paperVec3 x ∧
      mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) paperVec4 paperVec5 x ≠
        (2 : ℝ) • paperVec3 x := by
  have hbr : mlieBracket 𝓘(ℝ, E5) paperVec4 paperVec5 x =
      -fderiv ℝ (paperVec4 : E5 → E5) x ((-2 : ℝ) • EuclideanSpace.single 4 (1 : ℝ)) :=
    mlieBracket_const_right_model_space paperVec4 ((-2 : ℝ) • EuclideanSpace.single 4 (1 : ℝ)) x
  have hres : mlieBracket 𝓘(ℝ, E5) paperVec4 paperVec5 x = (-2 : ℝ) • paperVec3 x := by
    have hfun : (paperVec4 : E5 → E5) = fun y : E5 ↦ (2 : ℝ) •
        (y 4 • EuclideanSpace.single (2 : Fin 5) (1 : ℝ) -
          EuclideanSpace.single (3 : Fin 5) (1 : ℝ)) := rfl
    rw [hbr]
    change -(fderiv ℝ (paperVec4 : E5 → E5) x ((-2 : ℝ) • EuclideanSpace.single 4 (1 : ℝ))) =
      ((-2 : ℝ) • ((-2 : ℝ) • EuclideanSpace.single 2 (1 : ℝ)) : E5)
    rw [hfun, (hasFDerivAt_paperPair 4 3 x).fderiv]
    ext i; fin_cases i <;> simp
  refine ⟨hres, ?_⟩
  rw [hres]
  intro heq
  have h2 := congrArg (fun v : TangentSpace 𝓘(ℝ, E5) x ↦
    (tangentSpaceCastModel 𝓘(ℝ, E5) x v) 2) heq
  simp [paperVec3] at h2
  norm_num at h2

/-! #### Part 2: Curvature, Ricci Tensor, and Soliton Analysis on `Heisenberg5` -/

private theorem heisRicciInt_eq :
    ∀ i j : Fin 5,
      (∑ k : Fin 5, (∑ m : Fin 5, heisCovInt i j m * heisCovInt k m k -
        ∑ m : Fin 5, heisCovInt k j m * heisCovInt i m k -
        ∑ m : Fin 5, heisBracketInt k i m * heisCovInt m j k)) =
        if i = j then (if i = 2 then 4 else -2) else 0 := by
  decide

private theorem inner_curvature_heisFrame (k i j : Fin 5) (p : Heisenberg5) :
    inner ℝ (heisFrame k p)
        ((leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5).curvatureTensor p
          (heisFrame k p) (heisFrame i p) (heisFrame j p)) =
      ∑ m : Fin 5, heisCovCoeff i j m * heisCovCoeff k m k -
        ∑ m : Fin 5, heisCovCoeff k j m * heisCovCoeff i m k -
        ∑ m : Fin 5, heisBracketCoeff k i m * heisCovCoeff m j k := by
  set cov := leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5
  have hcov := cov.isCovariantDerivativeOn (s := Set.univ)
  rw [cov.curvatureTensor_apply p (contMDiff_heisFrame k) (contMDiff_heisFrame i)
      (contMDiff_heisFrame j), cov.curvatureOperator_apply]
  have hterm : ∀ a b : Fin 5,
      cov (fun y ↦ cov (heisFrame j) y (heisFrame b y)) p (heisFrame a p) =
        ∑ m : Fin 5, heisCovCoeff b j m • ∑ r : Fin 5, heisCovCoeff a m r • heisFrame r p := by
    intro a b
    have hfun : (fun y ↦ cov (heisFrame j) y (heisFrame b y)) =
        ∑ m : Fin 5, (heisCovCoeff b j m : ℝ) • heisFrame m := by
      funext y
      change cov (heisFrame j) y (heisFrame b y) =
        ∑ m : Fin 5, heisCovCoeff b j m • heisFrame m y
      exact leviCivitaConnection_heisFrame b j y
    have hmd (m : Fin 5) : MDifferentiableAt 𝓘(ℝ, E5) 𝓘(ℝ, E5).tangent
        (T% ((heisCovCoeff b j m : ℝ) • heisFrame m)) p :=
      ((contMDiff_const (c := heisCovCoeff b j m)).smul_section (I := 𝓘(ℝ, E5))
        (M := Heisenberg5) (contMDiff_heisFrame m)).mdifferentiable (by simp) p
    rw [hfun, TauCeti.Manifold.covariantDerivative_sum hcov (Set.mem_univ p) (fun m _ ↦ hmd m),
      sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hcov.smul_const (heisCovCoeff b j m)
        ((contMDiff_heisFrame m).mdifferentiable (by simp) p) (Set.mem_univ p),
      smul_apply, leviCivitaConnection_heisFrame]
  have hbr : cov (heisFrame j) p (mlieBracket 𝓘(ℝ, E5) (heisFrame k) (heisFrame i) p) =
      ∑ m : Fin 5, heisBracketCoeff k i m • ∑ r : Fin 5, heisCovCoeff m j r • heisFrame r p := by
    rw [mlieBracket_heisFrame, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, leviCivitaConnection_heisFrame]
  rw [hterm k i, hterm i k, hbr, inner_sub_right, inner_sub_right]
  have hsum_inner : ∀ (c : Fin 5 → ℝ) (idx : Fin 5 → Fin 5 → ℝ),
      inner ℝ (heisFrame k p)
          (∑ m : Fin 5, c m • ∑ r : Fin 5, idx m r • heisFrame r p) =
        ∑ m : Fin 5, c m * idx m k := by
    intro c idx
    simp only [inner_sum, real_inner_smul_right, inner_heisFrame, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum_inner (heisCovCoeff i j) (fun m r ↦ heisCovCoeff k m r),
    hsum_inner (heisCovCoeff k j) (fun m r ↦ heisCovCoeff i m r),
    hsum_inner (heisBracketCoeff k i) (fun m r ↦ heisCovCoeff m j r)]

/-- Exact Ricci tensor components of `Heisenberg5` in the orthonormal frame
`{e₀, e₁, e₂ = ξ, e₃, e₄}`: the diagonal entries are `(-2, -2, 4, -2, -2)` and all off-diagonal
entries vanish. -/
theorem ricciTensor_heisenberg5_frame (p : Heisenberg5) (i j : Fin 5) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) Heisenberg5).ricciTensor p
        (heisFrame i p) (heisFrame j p) =
      if i = j then (if i = 2 then (4 : ℝ) else (-2 : ℝ)) else 0 := by
  rw [(leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5).ricciTensor_eq_sum_inner p (heisBasis p)]
  simp_rw [heisBasis_apply, inner_curvature_heisFrame]
  simp only [heisCovCoeff_def, heisBracketCoeff_def]
  exact_mod_cast heisRicciInt_eq i j

/-- The corrected `5`-dimensional Heisenberg Sasakian manifold `Heisenberg5` is not Einstein,
since `Ric(e₀, e₀) = -2 ≠ 4 = Ric(ξ, ξ)` on unit orthonormal frame vectors. -/
theorem not_isEinstein_heisenberg5 :
    ¬ (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) Heisenberg5).IsEinstein := by
  intro hE
  let p₀ : Heisenberg5 := heisenberg5ToE5.symm 0
  have hAt :=
    (CovariantDerivative.isEinsteinAt_iff_ricciTensor_eq_scalarCurvature_div_smul _ p₀).mp
      (hE.isEinsteinAt p₀)
  have h0 := congrArg
    (fun B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E5) p₀) ↦ B (heisFrame 0 p₀) (heisFrame 0 p₀))
    hAt
  have h2 := congrArg
    (fun B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E5) p₀) ↦ B (heisFrame 2 p₀) (heisFrame 2 p₀))
    hAt
  simp only [LinearMap.smul_apply, smul_eq_mul, innerₗ_apply_apply] at h0 h2
  rw [ricciTensor_heisenberg5_frame, inner_heisFrame] at h0 h2
  norm_num at h0 h2
  linarith

/-- The Reeb vector field `ξ = e₂` of `Heisenberg5` is a Killing vector field
(`𝓛_ξ g = 0`). -/
theorem isKillingField_heisenberg5_xi :
    IsKillingField 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) heisenberg5Sasakian.ξ :=
  isSasakian_heisenberg5Sasakian.isKContact.2

/-- The metric Lie derivative along `ξ` on `Heisenberg5` vanishes identically. -/
theorem lieDerivMetric_heisenberg5_xi (p : Heisenberg5) :
    lieDerivMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) heisenberg5Sasakian.ξ p = 0 :=
  (isKillingField_iff_lieDerivMetric_eq_zero.mp isKillingField_heisenberg5_xi).2 p

/-- Trace of the conformal Ricci soliton relation for `V = ξ` on `Heisenberg5`:
tracing `𝓛_ξ g + 2 Ric = (2 λ - (p + 2 / 5)) g` holds at `p` if and only if
`λ(p) = q(p) / 2 - 3 / 5`. -/
theorem trace_soliton_heisenberg5_xi_iff (p : Heisenberg5) (lam q : Heisenberg5 → ℝ) :
    (∑ i : Fin 5, (lieDerivMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) heisenberg5Sasakian.ξ p
        (heisFrame i p) (heisFrame i p) +
        2 * (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) Heisenberg5).ricciTensor p
          (heisFrame i p) (heisFrame i p))) =
      (∑ i : Fin 5,
        (2 * lam p - (q p + 2 / (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) : ℝ))) *
          inner ℝ (heisFrame i p) (heisFrame i p)) ↔
      lam p = q p / 2 - 3 / 5 := by
  simp_rw [lieDerivMetric_heisenberg5_xi, zero_apply, zero_add,
    ricciTensor_heisenberg5_frame, inner_heisFrame, finrank_euclideanSpace_fin,
    Fin.sum_univ_five]
  norm_num
  constructor <;> intro h <;> linarith

/-- The Reeb vector field `ξ = e₂` of `Heisenberg5` does not define an almost conformal Ricci
soliton `(ξ, λ, p)` for any functions `λ, p : Heisenberg5 → ℝ`, because `Ric(e₀, e₀) = -2 ≠ 4 =
Ric(ξ, ξ)` while `𝓛_ξ g = 0`. -/
theorem not_isAlmostConformalRicciSoliton_heisenberg5_xi (lam p : Heisenberg5 → ℝ) :
    ¬ IsAlmostConformalRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
        heisenberg5Sasakian.ξ lam p := by
  intro hsol
  let x₀ : Heisenberg5 := heisenberg5ToE5.symm 0
  have h0 := hsol.soliton_eq x₀ (heisFrame 0 x₀) (heisFrame 0 x₀)
  have h2 := hsol.soliton_eq x₀ (heisFrame 2 x₀) (heisFrame 2 x₀)
  rw [lieDerivMetric_heisenberg5_xi, zero_apply, zero_apply, zero_add,
    ricciTensor_heisenberg5_frame, inner_heisFrame] at h0 h2
  norm_num at h0 h2
  linarith

/-- Disproof of the literal Section 3 five-dimensional example (`main.tex:444-446`, Equation 3.33)
on the Sasakian manifold `(Heisenberg5, heisenberg5Sasakian)`: at `p₀ = heisenberg5ToE5.symm 0`,
the Ricci components satisfy `Ric(e₁, e₁) ≠ 3`, `Ric(e₃, e₃) ≠ 4`, and `Ric(e₄, e₄) ≠ -1`,
and `(ξ, p / 2 + 9 / 5, p)` is never an almost conformal Ricci soliton for any
`p : Heisenberg5 → ℝ`. -/
theorem not_literal_fiveDimExample_ricci_and_soliton (p : Heisenberg5 → ℝ) :
    let p₀ : Heisenberg5 := heisenberg5ToE5.symm 0
    heisenberg5Sasakian.IsSasakian ∧
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) Heisenberg5).ricciTensor p₀
          (heisFrame 1 p₀) (heisFrame 1 p₀) ≠ 3 ∧
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) Heisenberg5).ricciTensor p₀
          (heisFrame 3 p₀) (heisFrame 3 p₀) ≠ 4 ∧
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) Heisenberg5).ricciTensor p₀
          (heisFrame 4 p₀) (heisFrame 4 p₀) ≠ -1 ∧
      ¬ IsAlmostConformalRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))
          heisenberg5Sasakian.ξ (fun x ↦ p x / 2 + 9 / 5) p := by
  dsimp only
  refine ⟨isSasakian_heisenberg5Sasakian, ?_, ?_, ?_,
    not_isAlmostConformalRicciSoliton_heisenberg5_xi (fun x ↦ p x / 2 + 9 / 5) p⟩
  · rw [ricciTensor_heisenberg5_frame]; norm_num
  · rw [ricciTensor_heisenberg5_frame]; norm_num
  · rw [ricciTensor_heisenberg5_frame]; norm_num

end FiveDimExample

end Papers.arxiv_2104_04801
