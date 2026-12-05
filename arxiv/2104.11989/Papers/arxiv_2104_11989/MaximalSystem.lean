module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastranj, "Lie symmetries of a third
   order PDE system", arXiv:2104.11989, https://arxiv.org/abs/2104.11989. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11989.SystemDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximal 10-Dimensional Symmetry Algebra of `(S_m)` and Source Discrepancies

Formalization of Section 2's sharpness example `(S_m)` (`u₂ = u₁²`, `u₁₁₁ = 0`) from
Reza Dastranj, *"Lie symmetries of a third order PDE system"*, `arXiv:2104.11989` (2021),
including the 10-parameter general solution `(272)` of the determining equations, the 10 real and
complex holomorphic Lie algebra generators `(273)`, their linear independence and Lie bracket
closure, the dimension lower bound `10 ≤ finrank ℝ (symmetrySubmodule maximalSystem)`, and
concrete counterexamples and sharp repairs for both typographical errata in `LieSymm.tex`.

## Main declarations

- `maximalSystem`: the third-order CR-type system `(S_m)` given by `u₂ = u₁²` and `u₁₁₁ = 0`
  (`F₁ = 0`, `F₂ = 1`, `F₃ = 0`, `G = 0`) on `Set.univ`.
- `maximalParamField`, `maximalParamField_determining_eqs`,
  `isInfinitesimalSymmetryOn_maximalParamField`: the 10-parameter family of infinitesimal point
  symmetries `(272)`, verification of all repaired determining equations `(271)`, and infinitesimal
  invariance of `maximalSystem`.
- `maximalBasis`, `linearIndependent_maximalBasis`, `ten_le_finrank_maximalSymmetrySubmodule`,
  `maximalBasis_lieBracket`, `maximalBasis_lieBracket_mem_span`: the 10 basis vector fields `(273)`,
  their `ℝ`-linear independence, the `10 ≤ finrank` sharpness bound, and closed commutator table
  under `lieBracket`.
- `ComplexHolomorphicVectorField`, `complexMaximalBasis`, `linearIndependent_complexMaximalBasis`,
  `complexMaximalBasis_lieBracket`, `complexMaximalBasis_lieBracket_mem_span`: the 10-dimensional
  complex holomorphic Lie algebra realization.
- `erratum25System`, `printedRhsU112`, `rhsU112_sub_printedRhsU112`,
  `erratum25_rhsU112_ne_printed`, `erratum271_counterexample`: compiling counterexamples and
  sharp repairs for the source discrepancies in eqs. `(25)` and `(271)`.

## Source correspondence

- `LieSymm.tex`:
  - Maximal system `(S_m)` (L554–563): `maximalSystem`.
  - Determining equations (``, L565–569): `maximalParamField_determining_eqs`.
  - 10-parameter symmetry family (``, L571–576): `maximalParamField`,
    `isInfinitesimalSymmetryOn_maximalParamField`.
  - 10D Lie algebra generators (``, L578–583): `maximalBasis`,
    `linearIndependent_maximalBasis`, `ten_le_finrank_maximalSymmetrySubmodule`,
    `maximalBasis_lieBracket`, `complexMaximalBasis`, `linearIndependent_complexMaximalBasis`,
    `complexMaximalBasis_lieBracket`.

## Formalization Notes

- Eq. `(25)` (`LieSymm.tex` L219): `u₁₁₂` is printed with `+F1_{xu}u_1^2` instead of
  `+2 F1_{xu}u_1^2` (whereas substituting `D_x²(F)` into `-3 τ_x u₁₁₂` in eq. `(212)` L277
  already carries the exact `-6 F1_{xu} τ_x u₁²` coefficient). For `F₁(x,y,u) = x u`, `F₂ = 1`,
  `F₃ = 0`, `G = 0` at `(0,0,0)` with `u₁ = 1`, `u₁₁ = 0`, the true `rhsU112` equals `2 ≠ 1`
  (`erratum25_rhsU112_ne_printed`).
- Eq. `(271)` (`LieSymm.tex` L566): the second determining equation for `(S_m)` is printed as
  `φ_x + ξ_y = 0` instead of `2 φ_x + ξ_y = 0`; the generator `-2 y ∂_x + x ∂_u`
  (`maximalBasis 4`) satisfies `2 φ_x + ξ_y = 2(1) + (-2) = 0` while `φ_x + ξ_y = -1 ≠ 0`
  (`erratum271_counterexample`).
-/

public section

open Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2104_11989

/-! ### 1. The maximal symmetry system `(S_m)` (`u₂ = u₁²`, `u₁₁₁ = 0`) -/

/-- The maximal-symmetry third-order CR-type system `(S_m)` (`u₂ = u₁²`, `u₁₁₁ = 0`, i.e.
`F₁ = 0`, `F₂ = 1`, `F₃ = 0`, `G = 0`) defined on all of `(x, y, u) ∈ Set.univ`. -/
def maximalSystem : ThirdOrderCRSystem Set.univ where
  F1 := fun _ ↦ 0
  F2 := fun _ ↦ 1
  F3 := fun _ ↦ 0
  G := fun _ ↦ 0
  contDiffOn_F1 := contDiffOn_const
  contDiffOn_F2 := contDiffOn_const
  contDiffOn_F3 := contDiffOn_const
  contDiffOn_G := contDiffOn_const
  F2_ne_zero := fun _ _ ↦ one_ne_zero

/-! ### 2. Quadratic polynomial calculus and the 10-parameter symmetry family `(272)` -/

private def quadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℝ) (p : BasePt) : ℝ :=
  a_xx * p.1 0 ^ 2 + a_xy * p.1 0 * p.1 1 + a_xu * p.1 0 * p.2 +
    a_yy * p.1 1 ^ 2 + a_yu * p.1 1 * p.2 + a_uu * p.2 ^ 2 +
    a_x * p.1 0 + a_y * p.1 1 + a_u * p.2 + a_0

private lemma contDiff_xCoord : ContDiff ℝ ∞ (fun p : BasePt ↦ p.1 0) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp contDiff_fst

private lemma contDiff_yCoord : ContDiff ℝ ∞ (fun p : BasePt ↦ p.1 1) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp contDiff_fst

private lemma contDiff_uCoord : ContDiff ℝ ∞ (fun p : BasePt ↦ p.2) :=
  contDiff_snd

private lemma contDiff_quadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℝ) :
    ContDiff ℝ ∞ (quadPoly a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0) := by
  unfold quadPoly
  have hx := contDiff_xCoord
  have hy := contDiff_yCoord
  have hu := contDiff_uCoord
  exact (((((((((contDiff_const.mul (hx.pow 2)).add
    ((contDiff_const.mul hx).mul hy)).add
    ((contDiff_const.mul hx).mul hu)).add
    (contDiff_const.mul (hy.pow 2))).add
    ((contDiff_const.mul hy).mul hu)).add
    (contDiff_const.mul (hu.pow 2))).add
    (contDiff_const.mul hx)).add
    (contDiff_const.mul hy)).add
    (contDiff_const.mul hu)).add contDiff_const

private lemma partialX_xCoord (p : BasePt) : partialX (fun q : BasePt ↦ q.1 0) p = 1 := by
  rw [partialX_def, Manifold.indepPartial_fst_only 0 (fun z : Fin 2 → ℝ ↦ z 0),
    Manifold.spatialPartial_coord_self]

private lemma partialX_yCoord (p : BasePt) : partialX (fun q : BasePt ↦ q.1 1) p = 0 := by
  rw [partialX_def, Manifold.indepPartial_fst_only 0 (fun z : Fin 2 → ℝ ↦ z 1),
    Manifold.spatialPartial_coord]
  simp

private lemma partialX_uCoord (p : BasePt) : partialX (fun q : BasePt ↦ q.2) p = 0 :=
  Manifold.indepPartial_snd_id 0 p.1 p.2

private lemma partialY_xCoord (p : BasePt) : partialY (fun q : BasePt ↦ q.1 0) p = 0 := by
  rw [partialY_def, Manifold.indepPartial_fst_only 1 (fun z : Fin 2 → ℝ ↦ z 0),
    Manifold.spatialPartial_coord]
  simp

private lemma partialY_yCoord (p : BasePt) : partialY (fun q : BasePt ↦ q.1 1) p = 1 := by
  rw [partialY_def, Manifold.indepPartial_fst_only 1 (fun z : Fin 2 → ℝ ↦ z 1),
    Manifold.spatialPartial_coord_self]

private lemma partialY_uCoord (p : BasePt) : partialY (fun q : BasePt ↦ q.2) p = 0 :=
  Manifold.indepPartial_snd_id 1 p.1 p.2

private lemma partialU_xCoord (p : BasePt) : partialU (fun q : BasePt ↦ q.1 0) p = 0 :=
  Manifold.depPartial_fst_only (fun z : Fin 2 → ℝ ↦ z 0) p.1 p.2

private lemma partialU_yCoord (p : BasePt) : partialU (fun q : BasePt ↦ q.1 1) p = 0 :=
  Manifold.depPartial_fst_only (fun z : Fin 2 → ℝ ↦ z 1) p.1 p.2

private lemma partialU_uCoord (p : BasePt) : partialU (fun q : BasePt ↦ q.2) p = 1 :=
  Manifold.depPartial_snd_id p.1 p.2

private lemma partial_quadPoly_base {D : (BasePt → ℝ) → BasePt → ℝ}
    (hD_add : ∀ {f g : BasePt → ℝ} {p : BasePt},
      DifferentiableAt ℝ f p → DifferentiableAt ℝ g p → D (fun q ↦ f q + g q) p = D f p + D g p)
    (hD_mul : ∀ {f g : BasePt → ℝ} {p : BasePt},
      DifferentiableAt ℝ f p → DifferentiableAt ℝ g p →
      D (fun q ↦ f q * g q) p = D f p * g p + f p * D g p)
    (hD_smul : ∀ (c : ℝ) (f : BasePt → ℝ) (p : BasePt), D (fun q ↦ c * f q) p = c * D f p)
    (hD_const : ∀ (c : ℝ) (p : BasePt), D (fun _ ↦ c) p = 0)
    (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℝ) (p : BasePt) :
    D (quadPoly a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0) p =
      (2 * a_xx * D (fun q ↦ q.1 0) p + a_xy * D (fun q ↦ q.1 1) p +
        a_xu * D (fun q ↦ q.2) p) * p.1 0 +
      (a_xy * D (fun q ↦ q.1 0) p + 2 * a_yy * D (fun q ↦ q.1 1) p +
        a_yu * D (fun q ↦ q.2) p) * p.1 1 +
      (a_xu * D (fun q ↦ q.1 0) p + a_yu * D (fun q ↦ q.1 1) p +
        2 * a_uu * D (fun q ↦ q.2) p) * p.2 +
      (a_x * D (fun q ↦ q.1 0) p + a_y * D (fun q ↦ q.1 1) p +
        a_u * D (fun q ↦ q.2) p) := by
  have dx := contDiff_xCoord.differentiable (by simp) p
  have dy := contDiff_yCoord.differentiable (by simp) p
  have du := contDiff_uCoord.differentiable (by simp) p
  have hsq : ∀ {f : BasePt → ℝ}, DifferentiableAt ℝ f p →
      D (fun q ↦ f q ^ 2) p = 2 * f p * D f p := fun {f} hf ↦ by
    have : (fun q ↦ f q ^ 2) = fun q ↦ f q * f q := funext fun q ↦ sq (f q)
    rw [this, hD_mul hf hf]; ring
  have d1 : DifferentiableAt ℝ (fun q : BasePt ↦ a_xx * q.1 0 ^ 2) p := (dx.pow 2).const_mul _
  have d2 : DifferentiableAt ℝ (fun q : BasePt ↦ a_xy * q.1 0 * q.1 1) p :=
    (dx.const_mul _).mul dy
  have d3 : DifferentiableAt ℝ (fun q : BasePt ↦ a_xu * q.1 0 * q.2) p :=
    (dx.const_mul _).mul du
  have d4 : DifferentiableAt ℝ (fun q : BasePt ↦ a_yy * q.1 1 ^ 2) p := (dy.pow 2).const_mul _
  have d5 : DifferentiableAt ℝ (fun q : BasePt ↦ a_yu * q.1 1 * q.2) p :=
    (dy.const_mul _).mul du
  have d6 : DifferentiableAt ℝ (fun q : BasePt ↦ a_uu * q.2 ^ 2) p := (du.pow 2).const_mul _
  have d7 : DifferentiableAt ℝ (fun q : BasePt ↦ a_x * q.1 0) p := dx.const_mul _
  have d8 : DifferentiableAt ℝ (fun q : BasePt ↦ a_y * q.1 1) p := dy.const_mul _
  have d9 : DifferentiableAt ℝ (fun q : BasePt ↦ a_u * q.2) p := du.const_mul _
  have d10 : DifferentiableAt ℝ (fun _ : BasePt ↦ a_0) p := differentiableAt_const _
  have d12 : DifferentiableAt ℝ (fun q : BasePt ↦ a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1) p :=
    d1.add d2
  have d13 : DifferentiableAt ℝ
      (fun q : BasePt ↦ a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2) p :=
    d12.add d3
  have d14 : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 + a_yy * q.1 1 ^ 2) p :=
    d13.add d4
  have d15 : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 +
        a_yy * q.1 1 ^ 2 + a_yu * q.1 1 * q.2) p :=
    d14.add d5
  have d16 : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 +
        a_yy * q.1 1 ^ 2 + a_yu * q.1 1 * q.2 + a_uu * q.2 ^ 2) p :=
    d15.add d6
  have d17 : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 +
        a_yy * q.1 1 ^ 2 + a_yu * q.1 1 * q.2 + a_uu * q.2 ^ 2 + a_x * q.1 0) p :=
    d16.add d7
  have d18 : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 +
        a_yy * q.1 1 ^ 2 + a_yu * q.1 1 * q.2 + a_uu * q.2 ^ 2 + a_x * q.1 0 + a_y * q.1 1) p :=
    d17.add d8
  have d19 : DifferentiableAt ℝ (fun q : BasePt ↦
      a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1 + a_xu * q.1 0 * q.2 +
        a_yy * q.1 1 ^ 2 + a_yu * q.1 1 * q.2 + a_uu * q.2 ^ 2 +
        a_x * q.1 0 + a_y * q.1 1 + a_u * q.2) p :=
    d18.add d9
  change D (fun q : BasePt ↦
      ((((((((a_xx * q.1 0 ^ 2 + a_xy * q.1 0 * q.1 1) + a_xu * q.1 0 * q.2) +
        a_yy * q.1 1 ^ 2) + a_yu * q.1 1 * q.2) + a_uu * q.2 ^ 2) +
        a_x * q.1 0) + a_y * q.1 1) + a_u * q.2) + a_0) p = _
  rw [hD_add d19 d10, hD_add d18 d9, hD_add d17 d8, hD_add d16 d7, hD_add d15 d6,
    hD_add d14 d5, hD_add d13 d4, hD_add d12 d3, hD_add d1 d2]
  simp only [hD_smul, hD_const]
  rw [hsq dx, hsq dy, hsq du, hD_mul (dx.const_mul _) dy,
    hD_mul (dx.const_mul _) du, hD_mul (dy.const_mul _) du]
  simp only [hD_smul]
  ring

private lemma partialX_quadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℝ) :
    partialX (quadPoly a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0) =
      quadPoly 0 0 0 0 0 0 (2 * a_xx) a_xy a_xu a_x := by
  ext p
  rw [partial_quadPoly_base partialX_add partialX_mul partialX_smul partialX_const]
  simp only [partialX_xCoord, partialX_yCoord, partialX_uCoord, quadPoly]
  ring

private lemma partialY_quadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℝ) :
    partialY (quadPoly a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0) =
      quadPoly 0 0 0 0 0 0 a_xy (2 * a_yy) a_yu a_y := by
  ext p
  rw [partial_quadPoly_base partialY_add partialY_mul partialY_smul partialY_const]
  simp only [partialY_xCoord, partialY_yCoord, partialY_uCoord, quadPoly]
  ring

private lemma partialU_quadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℝ) :
    partialU (quadPoly a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0) =
      quadPoly 0 0 0 0 0 0 a_xu a_yu (2 * a_uu) a_u := by
  ext p
  rw [partial_quadPoly_base partialU_add partialU_mul partialU_smul partialU_const]
  simp only [partialU_xCoord, partialU_yCoord, partialU_uCoord, quadPoly]
  ring

/-- The 10-parameter family of infinitesimal point vector fields `(272)` (`LieSymm.tex` L572–574)
with parameters `c : Fin 10 → ℝ` corresponding to `(C₁, ..., C₁₀)`. -/
noncomputable def maximalParamField (c : Fin 10 → ℝ) : Manifold.ScalarPdeVectorField 2 where
  xi z u := fun i : Fin 2 ↦
    if i = 0 then
      (c 0 / 2) * z 0 ^ 2 + ((c 1 * z 1 - 4 * c 2 * u + c 3 + c 4) / 2) * z 0 -
        (2 * c 0 * z 1 + 2 * c 5) * u - 2 * c 6 * z 1 + c 7
    else
      (c 1 / 2) * z 1 ^ 2 + (c 0 * z 0 + c 3) * z 1 + (c 2 / 2) * z 0 ^ 2 + c 5 * z 0 + c 8
  eta z u :=
    -(c 1 / 8) * z 0 ^ 2 + (c 0 * u + c 6) * z 0 - 2 * c 2 * u ^ 2 + c 4 * u + c 9

private lemma xiOf_maximalParamField_eq_quadPoly (c : Fin 10 → ℝ) :
    xiOf (maximalParamField c) =
      quadPoly (c 0 / 2) (c 1 / 2) (-2 * c 2) 0 (-2 * c 0) 0
        ((c 3 + c 4) / 2) (-2 * c 6) (-2 * c 5) (c 7) := by
  ext p; rw [xiOf_def]; simp [maximalParamField, quadPoly]; ring

private lemma tauOf_maximalParamField_eq_quadPoly (c : Fin 10 → ℝ) :
    tauOf (maximalParamField c) =
      quadPoly (c 2 / 2) (c 0) 0 (c 1 / 2) 0 0 (c 5) (c 3) 0 (c 8) := by
  ext p; rw [tauOf_def]; simp [maximalParamField, quadPoly]; ring

private lemma phiOf_maximalParamField_eq_quadPoly (c : Fin 10 → ℝ) :
    phiOf (maximalParamField c) =
      quadPoly (-(c 1 / 8)) 0 (c 0) 0 0 (-2 * c 2) (c 6) 0 (c 4) (c 9) := by
  ext p; rw [phiOf_def]; simp [maximalParamField, quadPoly]; ring

lemma xiOf_maximalParamField (c : Fin 10 → ℝ) :
    xiOf (maximalParamField c) = fun p : BasePt ↦
      (c 0 / 2) * p.1 0 ^ 2 + (c 1 / 2) * p.1 0 * p.1 1 + (-2 * c 2) * p.1 0 * p.2 +
        0 * p.1 1 ^ 2 + (-2 * c 0) * p.1 1 * p.2 + 0 * p.2 ^ 2 +
        ((c 3 + c 4) / 2) * p.1 0 + (-2 * c 6) * p.1 1 + (-2 * c 5) * p.2 + c 7 :=
  xiOf_maximalParamField_eq_quadPoly c

lemma tauOf_maximalParamField (c : Fin 10 → ℝ) :
    tauOf (maximalParamField c) = fun p : BasePt ↦
      (c 2 / 2) * p.1 0 ^ 2 + c 0 * p.1 0 * p.1 1 + 0 * p.1 0 * p.2 +
        (c 1 / 2) * p.1 1 ^ 2 + 0 * p.1 1 * p.2 + 0 * p.2 ^ 2 +
        c 5 * p.1 0 + c 3 * p.1 1 + 0 * p.2 + c 8 :=
  tauOf_maximalParamField_eq_quadPoly c

lemma phiOf_maximalParamField (c : Fin 10 → ℝ) :
    phiOf (maximalParamField c) = fun p : BasePt ↦
      (-(c 1 / 8)) * p.1 0 ^ 2 + 0 * p.1 0 * p.1 1 + c 0 * p.1 0 * p.2 +
        0 * p.1 1 ^ 2 + 0 * p.1 1 * p.2 + (-2 * c 2) * p.2 ^ 2 +
        c 6 * p.1 0 + 0 * p.1 1 + c 4 * p.2 + c 9 :=
  phiOf_maximalParamField_eq_quadPoly c

lemma isSmooth_maximalParamField (c : Fin 10 → ℝ) : (maximalParamField c).IsSmooth := by
  rw [Manifold.ScalarPdeVectorField.isSmooth_iff]
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, ?_⟩
  · fin_cases i
    · change ContDiff ℝ ∞ (xiOf (maximalParamField c))
      rw [xiOf_maximalParamField_eq_quadPoly]
      exact contDiff_quadPoly _ _ _ _ _ _ _ _ _ _
    · change ContDiff ℝ ∞ (tauOf (maximalParamField c))
      rw [tauOf_maximalParamField_eq_quadPoly]
      exact contDiff_quadPoly _ _ _ _ _ _ _ _ _ _
  · change ContDiff ℝ ∞ (phiOf (maximalParamField c))
    rw [phiOf_maximalParamField_eq_quadPoly]
    exact contDiff_quadPoly _ _ _ _ _ _ _ _ _ _

/-- The 10-parameter vector field `maximalParamField c` satisfies the complete repaired
determining system `(271)` of `(S_m)` throughout `BasePt`. -/
theorem maximalParamField_determining_eqs (c : Fin 10 → ℝ) (p : BasePt) :
    let V := maximalParamField c
    let ξ := xiOf V
    let τ := tauOf V
    let φ := phiOf V
    partialU τ p = 0 ∧
      2 * partialX φ p + partialY ξ p = 0 ∧
      partialX (partialU φ) p - partialX (partialX ξ) p = 0 ∧
      partialU ξ p + 2 * partialX τ p = 0 ∧
      3 * partialX (partialX (partialU φ)) p - partialX (partialX (partialX ξ)) p = 0 ∧
      5 * partialX (partialU τ) p + 2 * partialU (partialU ξ) p = 0 ∧
      3 * partialX (partialU (partialU τ)) p + partialU (partialU (partialU ξ)) p = 0 ∧
      2 * partialX ξ p - partialY τ p - partialU φ p = 0 ∧
      3 * partialX (partialU ξ) p + 2 * partialX (partialX τ) p - partialU (partialU φ) p = 0 ∧
      3 * partialX (partialU (partialU ξ)) p + 3 * partialX (partialX (partialU τ)) p -
        partialU (partialU (partialU φ)) p = 0 ∧
      3 * partialX (partialX (partialU ξ)) p + partialX (partialX (partialX τ)) p -
        3 * partialX (partialU (partialU φ)) p = 0 ∧
      partialY φ p = 0 ∧
      partialX (partialX (partialX φ)) p = 0 := by
  dsimp only
  have hξ := xiOf_maximalParamField_eq_quadPoly c
  have hτ := tauOf_maximalParamField_eq_quadPoly c
  have hφ := phiOf_maximalParamField_eq_quadPoly c
  simp only [hξ, hτ, hφ, partialX_quadPoly, partialY_quadPoly, partialU_quadPoly, quadPoly]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring, by ring⟩

private lemma fderiv_maximal_firstEqJet (u₁ : ℝ) (q : Manifold.ScalarJet3 2)
    (hqu1 : q.2.2.1 0 = u₁)
    (v : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) ×
      (Fin 2 → Fin 2 → Fin 2 → ℝ)) :
    fderiv ℝ maximalSystem.firstEqJet q v = v.2.2.1 1 - 2 * u₁ * v.2.2.1 0 := by
  let u1L : Manifold.ScalarJet3 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)))
  let u2L : Manifold.ScalarJet3 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _)))
  have heq : maximalSystem.firstEqJet = fun r ↦ u2L r - (u1L r) ^ 2 := by
    funext r
    rw [ThirdOrderCRSystem.firstEqJet_def, ThirdOrderCRSystem.evalF_def]
    simp only [maximalSystem, zero_mul, zero_add, one_mul, add_zero]
    rfl
  have hderiv : HasFDerivAt (fun r ↦ u2L r - (u1L r) ^ 2)
      (u2L - ((2 : ℕ) • u1L q ^ (2 - 1)) • u1L) q :=
    u2L.hasFDerivAt.sub ((u1L.hasFDerivAt.pow 2))
  rw [heq, hderiv.fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one]
  have hq0 : u1L q = u₁ := hqu1
  have hu2v : u2L v = v.2.2.1 1 := rfl
  have hu1v : u1L v = v.2.2.1 0 := rfl
  rw [hq0, hu2v, hu1v]

private lemma fderiv_maximal_secondEqJet (q : Manifold.ScalarJet3 2)
    (v : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ) ×
      (Fin 2 → Fin 2 → Fin 2 → ℝ)) :
    fderiv ℝ maximalSystem.secondEqJet q v = v.2.2.2.2 0 0 0 := by
  let u111L : Manifold.ScalarJet3 2 →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) 0).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → Fin 2 → ℝ) 0).comp
          ((ContinuousLinearMap.snd ℝ (Fin 2 → Fin 2 → ℝ) _).comp
            ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp
              ((ContinuousLinearMap.snd ℝ ℝ _).comp
                (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _))))))
  have heq : maximalSystem.secondEqJet = u111L := by
    funext r
    rw [ThirdOrderCRSystem.secondEqJet_def]
    simp only [maximalSystem, sub_zero]
    rfl
  rw [heq, u111L.fderiv]
  rfl

/-- Every member of the 10-parameter family `maximalParamField c` (`(272)`) is an infinitesimal
Lie symmetry of `(S_m)` (`maximalSystem`) on `Set.univ`. -/
theorem isInfinitesimalSymmetryOn_maximalParamField (c : Fin 10 → ℝ) :
    IsInfinitesimalSymmetryOn maximalSystem (maximalParamField c) := by
  rw [isInfinitesimalSymmetryOn_iff]
  refine ⟨isSmooth_maximalParamField c, fun p _ u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂ ↦ ?_⟩
  have hV := isSmooth_maximalParamField c
  have hξ := xiOf_maximalParamField_eq_quadPoly c
  have hτ := tauOf_maximalParamField_eq_quadPoly c
  have hφ := phiOf_maximalParamField_eq_quadPoly c
  let q := maximalSystem.prolongedJet p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂
  have hsymm := maximalSystem.prolongedJet_isSymm p u₁ u₁₁ u₂₂ u₁₂₂ u₂₂₂
  have hqbase : (q.1, q.2.1) = p := Prod.ext (by simp [q]) (by simp [q])
  have hu1_0 : q.2.2.1 0 = u₁ := by simp [q]
  have hu1_1 : q.2.2.1 1 = u₁ ^ 2 := by
    rw [ThirdOrderCRSystem.prolongedJet_u1_one, ThirdOrderCRSystem.evalF_def]
    simp [maximalSystem]
  have hu2_00 : q.2.2.2.1 0 0 = u₁₁ := by simp [q]
  have hu2_01 : q.2.2.2.1 0 1 = 2 * u₁ * u₁₁ := by
    rw [ThirdOrderCRSystem.prolongedJet_u2_zero_one, ThirdOrderCRSystem.rhsU12_def]
    simp only [maximalSystem, partialX_const, partialU_const, partialU1_const]
    ring
  have hu3_000 : q.2.2.2.2 0 0 0 = 0 := by simp [q, maximalSystem]
  have hu3_001 : q.2.2.2.2 0 0 1 = 2 * u₁₁ ^ 2 := by
    have hF1 : maximalSystem.F1 = fun _ ↦ (0 : ℝ) := rfl
    have hF2 : maximalSystem.F2 = fun _ ↦ (1 : ℝ) := rfl
    have hF3 : (fun r ↦ maximalSystem.F3 (r, u₁)) = fun _ ↦ (0 : ℝ) := rfl
    have hF1_u : partialU maximalSystem.F1 = fun _ ↦ 0 := funext fun r ↦ by
      rw [hF1]; exact partialU_const 0 r
    have hF1_x : partialX maximalSystem.F1 = fun _ ↦ 0 := funext fun r ↦ by
      rw [hF1]; exact partialX_const 0 r
    have hF2_u : partialU maximalSystem.F2 = fun _ ↦ 0 := funext fun r ↦ by
      rw [hF2]; exact partialU_const 1 r
    have hF2_x : partialX maximalSystem.F2 = fun _ ↦ 0 := funext fun r ↦ by
      rw [hF2]; exact partialX_const 1 r
    have hF3_u : partialU (fun r ↦ maximalSystem.F3 (r, u₁)) = fun _ ↦ 0 := funext fun r ↦ by
      rw [hF3]; exact partialU_const 0 r
    have hF3_x : partialX (fun r ↦ maximalSystem.F3 (r, u₁)) = fun _ ↦ 0 := funext fun r ↦ by
      rw [hF3]; exact partialX_const 0 r
    have hF3u1 : partialU1 maximalSystem.F3 p u₁ = 0 := partialU1_const 0 p u₁
    have hF3u1u1 : partialU1 (fun r ↦ partialU1 maximalSystem.F3 r.1 r.2) p u₁ = 0 := by
      have hfn : (fun r : BasePt × ℝ ↦ partialU1 maximalSystem.F3 r.1 r.2) = fun _ ↦ 0 := by
        ext r; exact partialU1_const 0 r.1 r.2
      rw [hfn, partialU1_const]
    have hF3xu1 : partialX (fun r ↦ partialU1 maximalSystem.F3 r u₁) p = 0 := by
      have hfn : (fun r : BasePt ↦ partialU1 maximalSystem.F3 r u₁) = fun _ ↦ 0 := by
        ext r; exact partialU1_const 0 r u₁
      rw [hfn, partialX_const]
    have hF3uu1 : partialU (fun r ↦ partialU1 maximalSystem.F3 r u₁) p = 0 := by
      have hfn : (fun r : BasePt ↦ partialU1 maximalSystem.F3 r u₁) = fun _ ↦ 0 := by
        ext r; exact partialU1_const 0 r u₁
      rw [hfn, partialU_const]
    rw [ThirdOrderCRSystem.prolongedJet_u3_zero_zero_one, ThirdOrderCRSystem.rhsU112_def,
      hF1_x, hF1_u, hF2_x, hF2_u, hF3_x, hF3_u,
      partialX_const, partialU_const, hF3u1, hF3u1u1, hF3xu1, hF3uu1]
    simp only [maximalSystem]
    ring
  have hp1_0 : (maximalParamField c).prolong1 q.1 q.2.1 q.2.2.1 0 =
      prolongPhiX (maximalParamField c) p u₁ (u₁ ^ 2) := by
    simpa [hqbase, hu1_0, hu1_1] using prolong1_zero_eq hV (q.1, q.2.1) q.2.2.1
  have hp1_1 : (maximalParamField c).prolong1 q.1 q.2.1 q.2.2.1 1 =
      prolongPhiY (maximalParamField c) p u₁ (u₁ ^ 2) := by
    simpa [hqbase, hu1_0, hu1_1] using prolong1_one_eq hV (q.1, q.2.1) q.2.2.1
  have hp3_000 : (maximalParamField c).prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0 0 0 =
      prolongPhiXXX (maximalParamField c) p u₁ (u₁ ^ 2) u₁₁ (2 * u₁ * u₁₁) 0 (2 * u₁₁ ^ 2) := by
    simpa [hqbase, hu1_0, hu1_1, hu2_00, hu2_01, hu3_000, hu3_001] using
      prolong3_zero_zero_zero_eq hV (q.1, q.2.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2 hsymm
  constructor
  · rw [Manifold.ScalarPdeVectorField.prolong3Action_def,
      fderiv_maximal_firstEqJet u₁ q hu1_0]
    change (maximalParamField c).prolong1 q.1 q.2.1 q.2.2.1 1 -
      2 * u₁ * (maximalParamField c).prolong1 q.1 q.2.1 q.2.2.1 0 = 0
    rw [hp1_1, hp1_0, prolongPhiY_def, prolongPhiX_def]
    simp only [hξ, hτ, hφ, partialX_quadPoly, partialY_quadPoly, partialU_quadPoly, quadPoly]
    ring
  · rw [Manifold.ScalarPdeVectorField.prolong3Action_def, fderiv_maximal_secondEqJet q]
    change (maximalParamField c).prolong3 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 0 0 0 = 0
    rw [hp3_000, prolongPhiXXX_def]
    simp only [hξ, hτ, hφ, partialX_quadPoly, partialU_quadPoly, quadPoly]
    ring

/-! ### 3. The 10-dimensional symmetry algebra `(273)`: basis, independence, and brackets -/

/-- The 10 infinitesimal symmetry generators `(273)` of `(S_m)` (`LieSymm.tex` L579–583):
`∂_x`, `∂_y`, `∂_u`, `-2 u ∂_x + x ∂_y`, `x ∂_u - 2 y ∂_x`, `(x/2) ∂_x + y ∂_y`,
`u ∂_u + (x/2) ∂_x`, `-2 u x ∂_x + (1/2) x^2 ∂_y - 2 u^2 ∂_u`,
`(1/2) x y ∂_x + (1/2) y^2 ∂_y - (1/8) x^2 ∂_u`, `(x^2/2 - 2 y u) ∂_x + x y ∂_y + x u ∂_u`. -/
noncomputable def maximalBasis : Fin 10 → Manifold.ScalarPdeVectorField 2
  | ⟨0, _⟩ => ⟨fun _ _ ↦ fun i ↦ if i = 0 then 1 else 0, fun _ _ ↦ 0⟩
  | ⟨1, _⟩ => ⟨fun _ _ ↦ fun i ↦ if i = 1 then 1 else 0, fun _ _ ↦ 0⟩
  | ⟨2, _⟩ => ⟨fun _ _ ↦ 0, fun _ _ ↦ 1⟩
  | ⟨3, _⟩ => ⟨fun z u ↦ fun i ↦ if i = 0 then -2 * u else z 0, fun _ _ ↦ 0⟩
  | ⟨4, _⟩ => ⟨fun z _ ↦ fun i ↦ if i = 0 then -2 * z 1 else 0, fun z _ ↦ z 0⟩
  | ⟨5, _⟩ => ⟨fun z _ ↦ fun i ↦ if i = 0 then z 0 / 2 else z 1, fun _ _ ↦ 0⟩
  | ⟨6, _⟩ => ⟨fun z _ ↦ fun i ↦ if i = 0 then z 0 / 2 else 0, fun _ u ↦ u⟩
  | ⟨7, _⟩ => ⟨fun z u ↦ fun i ↦ if i = 0 then -2 * u * z 0 else (1 / 2) * z 0 ^ 2,
      fun _ u ↦ -2 * u ^ 2⟩
  | ⟨8, _⟩ => ⟨fun z _ ↦ fun i ↦ if i = 0 then (1 / 2) * z 0 * z 1 else (1 / 2) * z 1 ^ 2,
      fun z _ ↦ -(1 / 8) * z 0 ^ 2⟩
  | ⟨9, _⟩ => ⟨fun z u ↦ fun i ↦ if i = 0 then z 0 ^ 2 / 2 - 2 * z 1 * u else z 0 * z 1,
      fun z u ↦ z 0 * u⟩

/-- Parameter-index correspondence between `maximalBasis` (`(273)`) and `maximalParamField`
(`(272)`). -/
def maximalBasisParamIdx : Fin 10 → Fin 10
  | ⟨0, _⟩ => 7
  | ⟨1, _⟩ => 8
  | ⟨2, _⟩ => 9
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 6
  | ⟨5, _⟩ => 3
  | ⟨6, _⟩ => 4
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 0

lemma maximalBasis_eq_maximalParamField (j : Fin 10) :
    maximalBasis j = maximalParamField (Pi.single (maximalBasisParamIdx j) 1) := by
  ext z u i
  · fin_cases j <;> fin_cases i <;>
      simp [maximalBasis, maximalParamField, maximalBasisParamIdx]
    all_goals ring
  · fin_cases j <;> simp [maximalBasis, maximalParamField, maximalBasisParamIdx]
    ring

lemma maximalParamField_eq_sum (c : Fin 10 → ℝ) :
    maximalParamField c = ∑ j : Fin 10, c (maximalBasisParamIdx j) • maximalBasis j := by
  ext z u i
  · fin_cases i <;>
      · simp [maximalParamField, maximalBasis, maximalBasisParamIdx, Fin.sum_univ_succ]; ring
  · simp [maximalParamField, maximalBasis, maximalBasisParamIdx, Fin.sum_univ_succ]; ring

lemma isSmooth_maximalBasis (j : Fin 10) : (maximalBasis j).IsSmooth := by
  rw [maximalBasis_eq_maximalParamField]
  exact isSmooth_maximalParamField _

lemma maximalBasis_mem_symmetrySubmodule (j : Fin 10) :
    maximalBasis j ∈ symmetrySubmodule maximalSystem := by
  rw [maximalBasis_eq_maximalParamField, mem_symmetrySubmodule_iff]
  exact isInfinitesimalSymmetryOn_maximalParamField _

/-- `ℝ`-linear independence of the 10 generators `maximalBasis` (`(273)`). -/
theorem linearIndependent_maximalBasis : LinearIndependent ℝ maximalBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let d : Fin 10 → ℝ := ![c 9, c 8, c 7, c 5, c 6, c 3, c 4, c 0, c 1, c 2]
  have hsum : ∑ j : Fin 10, c j • maximalBasis j = maximalParamField d := by
    rw [maximalParamField_eq_sum]
    simp [d, maximalBasisParamIdx, Fin.sum_univ_succ]
  rw [hsum] at hc
  have hxi : ∀ p : BasePt, xiOf (maximalParamField d) p = 0 := fun p ↦ by rw [hc]; rfl
  have htau : ∀ p : BasePt, tauOf (maximalParamField d) p = 0 := fun p ↦ by rw [hc]; rfl
  have hphi : ∀ p : BasePt, phiOf (maximalParamField d) p = 0 := fun p ↦ by rw [hc]; rfl
  have hc0 : c 0 = 0 := by
    simpa [xiOf_maximalParamField_eq_quadPoly, basePt_def, quadPoly, d] using hxi (basePt 0 0 0)
  have hc1 : c 1 = 0 := by
    simpa [tauOf_maximalParamField_eq_quadPoly, basePt_def, quadPoly, d] using htau (basePt 0 0 0)
  have hc2 : c 2 = 0 := by
    simpa [phiOf_maximalParamField_eq_quadPoly, basePt_def, quadPoly, d] using hphi (basePt 0 0 0)
  have e_xi1 : c 9 / 2 + (c 5 + c 6) / 2 + c 0 = 0 := by
    simpa [xiOf_maximalParamField_eq_quadPoly, basePt_def, quadPoly, d] using hxi (basePt 1 0 0)
  have e_xi_m1 : c 9 / 2 + -((c 5 + c 6) / 2) + c 0 = 0 := by
    simpa [xiOf_maximalParamField_eq_quadPoly, basePt_def, quadPoly, d] using hxi (basePt (-1) 0 0)
  have e_tau1 : c 7 / 2 + c 3 + c 1 = 0 := by
    simpa [tauOf_maximalParamField_eq_quadPoly, basePt_def, quadPoly, d] using htau (basePt 1 0 0)
  have e_tau_m1 : c 7 / 2 + -c 3 + c 1 = 0 := by
    simpa [tauOf_maximalParamField_eq_quadPoly, basePt_def, quadPoly, d] using
      htau (basePt (-1) 0 0)
  have e_phi1 : -(c 8 / 8) + c 4 + c 2 = 0 := by
    simpa [phiOf_maximalParamField_eq_quadPoly, basePt_def, quadPoly, d] using hphi (basePt 1 0 0)
  have e_phi_m1 : -(c 8 / 8) + -c 4 + c 2 = 0 := by
    simpa [phiOf_maximalParamField_eq_quadPoly, basePt_def, quadPoly, d] using
      hphi (basePt (-1) 0 0)
  have e_tau_y1 : c 8 / 2 + c 5 + c 1 = 0 := by
    simpa [tauOf_maximalParamField_eq_quadPoly, basePt_def, quadPoly, d] using htau (basePt 0 1 0)
  have hc9 : c 9 = 0 := by linarith
  have hc7 : c 7 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc8 : c 8 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc6 : c 6 = 0 := by linarith
  intro j
  fin_cases j <;> assumption

/-- Cardinality lower bound: `10 ≤ Module.rank ℝ (symmetrySubmodule maximalSystem)`. -/
theorem ten_le_rank_maximalSymmetrySubmodule :
    (10 : Cardinal) ≤ Module.rank ℝ (symmetrySubmodule maximalSystem) := by
  let b : Fin 10 → symmetrySubmodule maximalSystem :=
    fun j ↦ ⟨maximalBasis j, maximalBasis_mem_symmetrySubmodule j⟩
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ j : Fin 10, c j • maximalBasis j = 0 :=
      congrArg Subtype.val hc
    exact Fintype.linearIndependent_iff.mp linearIndependent_maximalBasis c hc'
  simpa using hli.cardinal_le_rank

/-- Dimension lower bound: for any finite-dimensional subspace `W ≤ symmetrySubmodule maximalSystem`
containing `maximalBasis`, `10 ≤ Module.finrank ℝ W` (and full `finrank = 10` for
`symmetrySubmodule maximalSystem` is proved in `UniquenessAndBound`). -/
theorem ten_le_finrank_submodule_maximalSymmetry {W : Submodule ℝ (Manifold.ScalarPdeVectorField 2)}
    [Module.Finite ℝ W] (hW : ∀ j : Fin 10, maximalBasis j ∈ W) :
    10 ≤ Module.finrank ℝ W := by
  let b : Fin 10 → W := fun j ↦ ⟨maximalBasis j, hW j⟩
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ j : Fin 10, c j • maximalBasis j = 0 :=
      congrArg Subtype.val hc
    exact Fintype.linearIndependent_iff.mp linearIndependent_maximalBasis c hc'
  simpa using hli.fintype_card_le_finrank

private lemma lieBracket_xi_zero {X Y : Manifold.ScalarPdeVectorField 2}
    (hX : X.IsSmooth) (hY : Y.IsSmooth) (p : BasePt) :
    (X.lieBracket Y).xi p.1 p.2 0 =
      xiOf X p * partialX (xiOf Y) p + tauOf X p * partialY (xiOf Y) p +
        phiOf X p * partialU (xiOf Y) p -
      (xiOf Y p * partialX (xiOf X) p + tauOf Y p * partialY (xiOf X) p +
        phiOf Y p * partialU (xiOf X) p) := by
  rw [Manifold.ScalarPdeVectorField.lieBracket_xi,
    Manifold.ScalarPdeVectorField.actionBase_eq_coord_sum X
      ((hY.contDiff_xi_coord 0).differentiable (by simp) p),
    Manifold.ScalarPdeVectorField.actionBase_eq_coord_sum Y
      ((hX.contDiff_xi_coord 0).differentiable (by simp) p),
    Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

private lemma lieBracket_xi_one {X Y : Manifold.ScalarPdeVectorField 2}
    (hX : X.IsSmooth) (hY : Y.IsSmooth) (p : BasePt) :
    (X.lieBracket Y).xi p.1 p.2 1 =
      xiOf X p * partialX (tauOf Y) p + tauOf X p * partialY (tauOf Y) p +
        phiOf X p * partialU (tauOf Y) p -
      (xiOf Y p * partialX (tauOf X) p + tauOf Y p * partialY (tauOf X) p +
        phiOf Y p * partialU (tauOf X) p) := by
  rw [Manifold.ScalarPdeVectorField.lieBracket_xi,
    Manifold.ScalarPdeVectorField.actionBase_eq_coord_sum X
      ((hY.contDiff_xi_coord 1).differentiable (by simp) p),
    Manifold.ScalarPdeVectorField.actionBase_eq_coord_sum Y
      ((hX.contDiff_xi_coord 1).differentiable (by simp) p),
    Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

private lemma lieBracket_eta {X Y : Manifold.ScalarPdeVectorField 2}
    (hX : X.IsSmooth) (hY : Y.IsSmooth) (p : BasePt) :
    (X.lieBracket Y).eta p.1 p.2 =
      xiOf X p * partialX (phiOf Y) p + tauOf X p * partialY (phiOf Y) p +
        phiOf X p * partialU (phiOf Y) p -
      (xiOf Y p * partialX (phiOf X) p + tauOf Y p * partialY (phiOf X) p +
        phiOf Y p * partialU (phiOf X) p) := by
  rw [Manifold.ScalarPdeVectorField.lieBracket_eta,
    Manifold.ScalarPdeVectorField.actionBase_eq_coord_sum X
      (hY.contDiff_eta.differentiable (by simp) p),
    Manifold.ScalarPdeVectorField.actionBase_eq_coord_sum Y
      (hX.contDiff_eta.differentiable (by simp) p),
    Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

/-- Exact 10-parameter Lie bracket coefficient map for `maximalParamField`. -/
@[expose] noncomputable def bracketParamCoeff (c d : Fin 10 → ℝ) : Fin 10 → ℝ
  | ⟨0, _⟩ => -(c 0 * d 3 + c 0 * d 4 + c 1 * d 5 - 4 * c 2 * d 6 -
      c 3 * d 0 - c 4 * d 0 - c 5 * d 1 + 4 * c 6 * d 2) / 2
  | ⟨1, _⟩ => 4 * c 0 * d 6 - c 1 * d 3 + c 3 * d 1 - 4 * c 6 * d 0
  | ⟨2, _⟩ => -c 0 * d 5 - c 2 * d 4 + c 4 * d 2 + c 5 * d 0
  | ⟨3, _⟩ => -c 0 * d 7 - c 1 * d 8 + 2 * c 5 * d 6 - 2 * c 6 * d 5 + c 7 * d 0 + c 8 * d 1
  | ⟨4, _⟩ => -c 0 * d 7 + 4 * c 2 * d 9 - 2 * c 5 * d 6 + 2 * c 6 * d 5 + c 7 * d 0 - 4 * c 9 * d 2
  | ⟨5, _⟩ => -(2 * c 0 * d 8 + 2 * c 2 * d 7 + c 3 * d 5 - c 4 * d 5 -
      c 5 * d 3 + c 5 * d 4 - 2 * c 7 * d 2 - 2 * c 8 * d 0) / 2
  | ⟨6, _⟩ => -(4 * c 0 * d 9 - c 1 * d 7 - 2 * c 3 * d 6 + 2 * c 4 * d 6 +
      2 * c 6 * d 3 - 2 * c 6 * d 4 + c 7 * d 1 - 4 * c 9 * d 0) / 4
  | ⟨7, _⟩ => -(c 3 * d 7 + c 4 * d 7 - 4 * c 5 * d 9 - 4 * c 6 * d 8 -
      c 7 * d 3 - c 7 * d 4 + 4 * c 8 * d 6 + 4 * c 9 * d 5) / 2
  | ⟨8, _⟩ => -c 3 * d 8 - c 5 * d 7 + c 7 * d 5 + c 8 * d 3
  | ⟨9, _⟩ => -c 4 * d 9 - c 6 * d 7 + c 7 * d 6 + c 9 * d 4

/-- Closure of the 10-parameter symmetry family `(272)` under the Lie bracket. -/
theorem maximalParamField_lieBracket (c d : Fin 10 → ℝ) :
    (maximalParamField c).lieBracket (maximalParamField d) =
      maximalParamField (bracketParamCoeff c d) := by
  have hc := isSmooth_maximalParamField c
  have hd := isSmooth_maximalParamField d
  ext z u i
  · fin_cases i
    · change ((maximalParamField c).lieBracket (maximalParamField d)).xi (z, u).1 (z, u).2 0 =
        (maximalParamField (bracketParamCoeff c d)).xi z u 0
      rw [lieBracket_xi_zero hc hd (z, u),
        xiOf_maximalParamField_eq_quadPoly, xiOf_maximalParamField_eq_quadPoly,
        tauOf_maximalParamField_eq_quadPoly, tauOf_maximalParamField_eq_quadPoly,
        phiOf_maximalParamField_eq_quadPoly, phiOf_maximalParamField_eq_quadPoly,
        partialX_quadPoly, partialY_quadPoly, partialU_quadPoly,
        partialX_quadPoly, partialY_quadPoly, partialU_quadPoly]
      simp [quadPoly, maximalParamField, bracketParamCoeff]
      ring
    · change ((maximalParamField c).lieBracket (maximalParamField d)).xi (z, u).1 (z, u).2 1 =
        (maximalParamField (bracketParamCoeff c d)).xi z u 1
      rw [lieBracket_xi_one hc hd (z, u),
        xiOf_maximalParamField_eq_quadPoly, xiOf_maximalParamField_eq_quadPoly,
        tauOf_maximalParamField_eq_quadPoly, tauOf_maximalParamField_eq_quadPoly,
        phiOf_maximalParamField_eq_quadPoly, phiOf_maximalParamField_eq_quadPoly,
        partialX_quadPoly, partialY_quadPoly, partialU_quadPoly,
        partialX_quadPoly, partialY_quadPoly, partialU_quadPoly]
      simp [quadPoly, maximalParamField, bracketParamCoeff]
      ring
  · change ((maximalParamField c).lieBracket (maximalParamField d)).eta (z, u).1 (z, u).2 =
      (maximalParamField (bracketParamCoeff c d)).eta z u
    rw [lieBracket_eta hc hd (z, u),
      xiOf_maximalParamField_eq_quadPoly, xiOf_maximalParamField_eq_quadPoly,
      tauOf_maximalParamField_eq_quadPoly, tauOf_maximalParamField_eq_quadPoly,
      phiOf_maximalParamField_eq_quadPoly, phiOf_maximalParamField_eq_quadPoly,
      partialX_quadPoly, partialY_quadPoly, partialU_quadPoly,
      partialX_quadPoly, partialY_quadPoly, partialU_quadPoly]
    simp [quadPoly, maximalParamField, bracketParamCoeff]
    ring

/-- Closed Lie bracket structure-constant expansion for the 10 real generators `maximalBasis`
(`(273)`). -/
theorem maximalBasis_lieBracket (i j : Fin 10) :
    (maximalBasis i).lieBracket (maximalBasis j) =
      ∑ k : Fin 10,
        bracketParamCoeff (Pi.single (maximalBasisParamIdx i) 1)
          (Pi.single (maximalBasisParamIdx j) 1) (maximalBasisParamIdx k) • maximalBasis k := by
  rw [maximalBasis_eq_maximalParamField i, maximalBasis_eq_maximalParamField j,
    maximalParamField_lieBracket, maximalParamField_eq_sum]

/-- Every Lie bracket `[maximalBasis i, maximalBasis j]` lies in the `ℝ`-span of
`maximalBasis`, showing that the 10 generators form a closed 10-dimensional Lie algebra. -/
theorem maximalBasis_lieBracket_mem_span (i j : Fin 10) :
    (maximalBasis i).lieBracket (maximalBasis j) ∈
      Submodule.span ℝ (Set.range maximalBasis) := by
  rw [maximalBasis_lieBracket]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ### 4. Complex holomorphic 10-dimensional Lie algebra `(273)` -/

/-- A smooth (`ℂ`-holomorphic) point vector field `ξ ∂_x + τ ∂_y + φ ∂_u` on `ℂ³` (`ℂ² × ℂ`). -/
@[ext] structure ComplexHolomorphicVectorField where
  /-- `∂_x` coefficient `ξ(x, y, u)`. -/
  xi : ℂ × ℂ × ℂ → ℂ
  /-- `∂_y` coefficient `τ(x, y, u)`. -/
  tau : ℂ × ℂ × ℂ → ℂ
  /-- `∂_u` coefficient `φ(x, y, u)`. -/
  phi : ℂ × ℂ × ℂ → ℂ
  /-- Complex differentiability of `ξ`. -/
  diff_xi : Differentiable ℂ xi
  /-- Complex differentiability of `τ`. -/
  diff_tau : Differentiable ℂ tau
  /-- Complex differentiability of `φ`. -/
  diff_phi : Differentiable ℂ phi

namespace ComplexHolomorphicVectorField

noncomputable instance : Zero ComplexHolomorphicVectorField where
  zero := ⟨0, 0, 0, differentiable_const 0, differentiable_const 0, differentiable_const 0⟩

noncomputable instance : Add ComplexHolomorphicVectorField where
  add X Y :=
    ⟨X.xi + Y.xi, X.tau + Y.tau, X.phi + Y.phi,
      X.diff_xi.add Y.diff_xi, X.diff_tau.add Y.diff_tau, X.diff_phi.add Y.diff_phi⟩

noncomputable instance : Neg ComplexHolomorphicVectorField where
  neg X := ⟨-X.xi, -X.tau, -X.phi, X.diff_xi.neg, X.diff_tau.neg, X.diff_phi.neg⟩

noncomputable instance : SMul ℂ ComplexHolomorphicVectorField where
  smul c X :=
    ⟨fun p ↦ c * X.xi p, fun p ↦ c * X.tau p, fun p ↦ c * X.phi p,
      by exact Differentiable.const_mul X.diff_xi c,
      by exact Differentiable.const_mul X.diff_tau c,
      by exact Differentiable.const_mul X.diff_phi c⟩

private lemma zero_xi (p : ℂ × ℂ × ℂ) : (0 : ComplexHolomorphicVectorField).xi p = 0 := rfl
private lemma zero_tau (p : ℂ × ℂ × ℂ) : (0 : ComplexHolomorphicVectorField).tau p = 0 := rfl
private lemma zero_phi (p : ℂ × ℂ × ℂ) : (0 : ComplexHolomorphicVectorField).phi p = 0 := rfl
private lemma add_xi (X Y : ComplexHolomorphicVectorField) (p : ℂ × ℂ × ℂ) :
    (X + Y).xi p = X.xi p + Y.xi p := rfl
private lemma add_tau (X Y : ComplexHolomorphicVectorField) (p : ℂ × ℂ × ℂ) :
    (X + Y).tau p = X.tau p + Y.tau p := rfl
private lemma add_phi (X Y : ComplexHolomorphicVectorField) (p : ℂ × ℂ × ℂ) :
    (X + Y).phi p = X.phi p + Y.phi p := rfl
private lemma neg_xi (X : ComplexHolomorphicVectorField) (p : ℂ × ℂ × ℂ) :
    (-X).xi p = -X.xi p := rfl
private lemma neg_tau (X : ComplexHolomorphicVectorField) (p : ℂ × ℂ × ℂ) :
    (-X).tau p = -X.tau p := rfl
private lemma neg_phi (X : ComplexHolomorphicVectorField) (p : ℂ × ℂ × ℂ) :
    (-X).phi p = -X.phi p := rfl
private lemma smul_xi (c : ℂ) (X : ComplexHolomorphicVectorField) (p : ℂ × ℂ × ℂ) :
    (c • X).xi p = c * X.xi p := rfl
private lemma smul_tau (c : ℂ) (X : ComplexHolomorphicVectorField) (p : ℂ × ℂ × ℂ) :
    (c • X).tau p = c * X.tau p := rfl
private lemma smul_phi (c : ℂ) (X : ComplexHolomorphicVectorField) (p : ℂ × ℂ × ℂ) :
    (c • X).phi p = c * X.phi p := rfl

noncomputable instance : AddCommGroup ComplexHolomorphicVectorField where
  add_assoc X Y Z := by
    ext p
    · rw [add_xi, add_xi, add_xi, add_xi, add_assoc]
    · rw [add_tau, add_tau, add_tau, add_tau, add_assoc]
    · rw [add_phi, add_phi, add_phi, add_phi, add_assoc]
  zero_add X := by
    ext p
    · rw [add_xi, zero_xi, zero_add]
    · rw [add_tau, zero_tau, zero_add]
    · rw [add_phi, zero_phi, zero_add]
  add_zero X := by
    ext p
    · rw [add_xi, zero_xi, add_zero]
    · rw [add_tau, zero_tau, add_zero]
    · rw [add_phi, zero_phi, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := by
    ext p
    · rw [add_xi, neg_xi, zero_xi, neg_add_cancel]
    · rw [add_tau, neg_tau, zero_tau, neg_add_cancel]
    · rw [add_phi, neg_phi, zero_phi, neg_add_cancel]
  add_comm X Y := by
    ext p
    · rw [add_xi, add_xi, add_comm]
    · rw [add_tau, add_tau, add_comm]
    · rw [add_phi, add_phi, add_comm]

noncomputable instance : Module ℂ ComplexHolomorphicVectorField where
  one_smul X := by
    ext p
    · rw [smul_xi, one_mul]
    · rw [smul_tau, one_mul]
    · rw [smul_phi, one_mul]
  mul_smul a b X := by
    ext p
    · rw [smul_xi, smul_xi, smul_xi, mul_assoc]
    · rw [smul_tau, smul_tau, smul_tau, mul_assoc]
    · rw [smul_phi, smul_phi, smul_phi, mul_assoc]
  smul_zero a := by
    ext p
    · rw [smul_xi, zero_xi, mul_zero]
    · rw [smul_tau, zero_tau, mul_zero]
    · rw [smul_phi, zero_phi, mul_zero]
  smul_add a X Y := by
    ext p
    · rw [smul_xi, add_xi, add_xi, smul_xi, smul_xi, mul_add]
    · rw [smul_tau, add_tau, add_tau, smul_tau, smul_tau, mul_add]
    · rw [smul_phi, add_phi, add_phi, smul_phi, smul_phi, mul_add]
  add_smul a b X := by
    ext p
    · rw [smul_xi, add_xi, smul_xi, smul_xi, add_mul]
    · rw [smul_tau, add_tau, smul_tau, smul_tau, add_mul]
    · rw [smul_phi, add_phi, smul_phi, smul_phi, add_mul]
  zero_smul X := by
    ext p
    · rw [smul_xi, zero_xi, zero_mul]
    · rw [smul_tau, zero_tau, zero_mul]
    · rw [smul_phi, zero_phi, zero_mul]

/-- Complex coordinate partial `∂_x f` on `ℂ × ℂ × ℂ`. -/
@[expose] noncomputable def cPartialX (f : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  fderiv ℂ f p (1, 0, 0)

/-- Complex coordinate partial `∂_y f` on `ℂ × ℂ × ℂ`. -/
@[expose] noncomputable def cPartialY (f : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  fderiv ℂ f p (0, 1, 0)

/-- Complex coordinate partial `∂_u f` on `ℂ × ℂ × ℂ`. -/
@[expose] noncomputable def cPartialU (f : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  fderiv ℂ f p (0, 0, 1)

/-- Holomorphic directional derivative `X(f)` along `X : ComplexHolomorphicVectorField`. -/
@[expose] noncomputable def bracketCoeff (X : ComplexHolomorphicVectorField)
    (f : ℂ × ℂ × ℂ → ℂ) (p : ℂ × ℂ × ℂ) : ℂ :=
  X.xi p * cPartialX f p + X.tau p * cPartialY f p + X.phi p * cPartialU f p

/-- Holomorphic Lie bracket `[X, Y]` of two holomorphic vector fields on `ℂ³`. -/
noncomputable def cLieBracket (X Y : ComplexHolomorphicVectorField) (p : ℂ × ℂ × ℂ) :
    ℂ × ℂ × ℂ :=
  (bracketCoeff X Y.xi p - bracketCoeff Y X.xi p,
    bracketCoeff X Y.tau p - bracketCoeff Y X.tau p,
    bracketCoeff X Y.phi p - bracketCoeff Y X.phi p)

end ComplexHolomorphicVectorField

private def cQuadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℂ)
    (p : ℂ × ℂ × ℂ) : ℂ :=
  a_xx * p.1 ^ 2 + a_xy * p.1 * p.2.1 + a_xu * p.1 * p.2.2 +
    a_yy * p.2.1 ^ 2 + a_yu * p.2.1 * p.2.2 + a_uu * p.2.2 ^ 2 +
    a_x * p.1 + a_y * p.2.1 + a_u * p.2.2 + a_0

private lemma differentiable_cQuadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℂ) :
    Differentiable ℂ (cQuadPoly a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0) := by
  have hx : Differentiable ℂ (fun p : ℂ × ℂ × ℂ ↦ p.1) := differentiable_fst
  have hy : Differentiable ℂ (fun p : ℂ × ℂ × ℂ ↦ p.2.1) :=
    differentiable_fst.comp differentiable_snd
  have hu : Differentiable ℂ (fun p : ℂ × ℂ × ℂ ↦ p.2.2) :=
    differentiable_snd.comp differentiable_snd
  unfold cQuadPoly
  exact (((((((((hx.pow 2).const_mul _ |>.add ((hx.const_mul _).mul hy)).add
    ((hx.const_mul _).mul hu)).add ((hy.pow 2).const_mul _)).add
    ((hy.const_mul _).mul hu)).add ((hu.pow 2).const_mul _)).add
    (hx.const_mul _)).add (hy.const_mul _)).add (hu.const_mul _)).add (differentiable_const _)

private lemma fderiv_cQuadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℂ)
    (p v : ℂ × ℂ × ℂ) :
    fderiv ℂ (cQuadPoly a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0) p v =
      (2 * a_xx * p.1 + a_xy * p.2.1 + a_xu * p.2.2 + a_x) * v.1 +
        (a_xy * p.1 + 2 * a_yy * p.2.1 + a_yu * p.2.2 + a_y) * v.2.1 +
        (a_xu * p.1 + a_yu * p.2.1 + 2 * a_uu * p.2.2 + a_u) * v.2.2 := by
  have hx : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.1) p := differentiableAt_fst
  have hy : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.2.1) p :=
    differentiableAt_fst.comp p differentiableAt_snd
  have hu : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ q.2.2) p :=
    differentiableAt_snd.comp p differentiableAt_snd
  have hfx : fderiv ℂ (fun q : ℂ × ℂ × ℂ ↦ q.1) p v = v.1 := by
    have : (fun q : ℂ × ℂ × ℂ ↦ q.1) = ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ) := rfl
    rw [this, ContinuousLinearMap.fderiv]; rfl
  have hfy : fderiv ℂ (fun q : ℂ × ℂ × ℂ ↦ q.2.1) p v = v.2.1 := by
    have : (fun q : ℂ × ℂ × ℂ ↦ q.2.1) =
        (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)) := rfl
    rw [this, ContinuousLinearMap.fderiv]; rfl
  have hfu : fderiv ℂ (fun q : ℂ × ℂ × ℂ ↦ q.2.2) p v = v.2.2 := by
    have : (fun q : ℂ × ℂ × ℂ ↦ q.2.2) =
        (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)) := rfl
    rw [this, ContinuousLinearMap.fderiv]; rfl
  have hadd : ∀ {f g : ℂ × ℂ × ℂ → ℂ}, DifferentiableAt ℂ f p → DifferentiableAt ℂ g p →
      fderiv ℂ (fun q ↦ f q + g q) p v = fderiv ℂ f p v + fderiv ℂ g p v :=
    fun {f g} hf hg ↦ by
      rw [fderiv_fun_add hf hg]; rfl
  have hsq : ∀ {f : ℂ × ℂ × ℂ → ℂ}, DifferentiableAt ℂ f p →
      fderiv ℂ (fun q ↦ f q ^ 2) p v = 2 * f p * fderiv ℂ f p v := fun {f} hf ↦ by
    have : (fun q ↦ f q ^ 2) = fun q ↦ f q * f q := funext fun q ↦ sq (f q)
    rw [this, fderiv_fun_mul hf hf]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hmul : ∀ {f g : ℂ × ℂ × ℂ → ℂ}, DifferentiableAt ℂ f p → DifferentiableAt ℂ g p →
      fderiv ℂ (fun q ↦ f q * g q) p v = fderiv ℂ f p v * g p + f p * fderiv ℂ g p v :=
    fun {f g} hf hg ↦ by
      rw [fderiv_fun_mul hf hg]
      simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hcmul : ∀ (c : ℂ) {f : ℂ × ℂ × ℂ → ℂ}, DifferentiableAt ℂ f p →
      fderiv ℂ (fun q ↦ c * f q) p v = c * fderiv ℂ f p v := fun c {f} hf ↦ by
    rw [fderiv_const_mul hf]; simp
  have d1 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ a_xx * q.1 ^ 2) p := (hx.fun_pow 2).const_mul _
  have d2 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ a_xy * q.1 * q.2.1) p :=
    (hx.const_mul _).mul hy
  have d3 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ a_xu * q.1 * q.2.2) p :=
    (hx.const_mul _).mul hu
  have d4 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ a_yy * q.2.1 ^ 2) p :=
    (hy.fun_pow 2).const_mul _
  have d5 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ a_yu * q.2.1 * q.2.2) p :=
    (hy.const_mul _).mul hu
  have d6 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ a_uu * q.2.2 ^ 2) p :=
    (hu.fun_pow 2).const_mul _
  have d7 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ a_x * q.1) p := hx.const_mul _
  have d8 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ a_y * q.2.1) p := hy.const_mul _
  have d9 : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ ↦ a_u * q.2.2) p := hu.const_mul _
  have d10 : DifferentiableAt ℂ (fun _ : ℂ × ℂ × ℂ ↦ a_0) p := differentiableAt_const _
  have d12 := d1.fun_add d2; have d13 := d12.fun_add d3; have d14 := d13.fun_add d4
  have d15 := d14.fun_add d5; have d16 := d15.fun_add d6; have d17 := d16.fun_add d7
  have d18 := d17.fun_add d8; have d19 := d18.fun_add d9
  have hd0 : fderiv ℂ (fun _ : ℂ × ℂ × ℂ ↦ a_0) p v = 0 := by simp
  unfold cQuadPoly
  rw [hadd d19 d10, hadd d18 d9, hadd d17 d8, hadd d16 d7,
    hadd d15 d6, hadd d14 d5, hadd d13 d4, hadd d12 d3, hadd d1 d2, hd0]
  rw [hcmul _ (hx.fun_pow 2), hsq hx, hmul (hx.const_mul _) hy, hcmul a_xy hx,
    hmul (hx.const_mul _) hu, hcmul a_xu hx, hcmul _ (hy.fun_pow 2), hsq hy,
    hmul (hy.const_mul _) hu, hcmul a_yu hy, hcmul _ (hu.fun_pow 2), hsq hu,
    hcmul a_x hx, hcmul a_y hy, hcmul a_u hu, hfx, hfy, hfu]
  ring

private lemma cPartialX_cQuadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℂ) :
    ComplexHolomorphicVectorField.cPartialX
        (cQuadPoly a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0) =
      cQuadPoly 0 0 0 0 0 0 (2 * a_xx) a_xy a_xu a_x := by
  ext p
  simp only [ComplexHolomorphicVectorField.cPartialX, fderiv_cQuadPoly, cQuadPoly]
  ring

private lemma cPartialY_cQuadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℂ) :
    ComplexHolomorphicVectorField.cPartialY
        (cQuadPoly a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0) =
      cQuadPoly 0 0 0 0 0 0 a_xy (2 * a_yy) a_yu a_y := by
  ext p
  simp only [ComplexHolomorphicVectorField.cPartialY, fderiv_cQuadPoly, cQuadPoly]
  ring

private lemma cPartialU_cQuadPoly (a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0 : ℂ) :
    ComplexHolomorphicVectorField.cPartialU
        (cQuadPoly a_xx a_xy a_xu a_yy a_yu a_uu a_x a_y a_u a_0) =
      cQuadPoly 0 0 0 0 0 0 a_xu a_yu (2 * a_uu) a_u := by
  ext p
  simp only [ComplexHolomorphicVectorField.cPartialU, fderiv_cQuadPoly, cQuadPoly]
  ring

/-- The 10-parameter family of complex holomorphic vector fields `(272)` on `ℂ³`. -/
noncomputable def complexParamField (c : Fin 10 → ℂ) : ComplexHolomorphicVectorField where
  xi := cQuadPoly (c 0 / 2) (c 1 / 2) (-2 * c 2) 0 (-2 * c 0) 0
    ((c 3 + c 4) / 2) (-2 * c 6) (-2 * c 5) (c 7)
  tau := cQuadPoly (c 2 / 2) (c 0) 0 (c 1 / 2) 0 0 (c 5) (c 3) 0 (c 8)
  phi := cQuadPoly (-(c 1 / 8)) 0 (c 0) 0 0 (-2 * c 2) (c 6) 0 (c 4) (c 9)
  diff_xi := differentiable_cQuadPoly _ _ _ _ _ _ _ _ _ _
  diff_tau := differentiable_cQuadPoly _ _ _ _ _ _ _ _ _ _
  diff_phi := differentiable_cQuadPoly _ _ _ _ _ _ _ _ _ _

/-- The 10 complex holomorphic basis generators `(273)` of the symmetry Lie algebra of `(S_m)`. -/
noncomputable def complexMaximalBasis (j : Fin 10) : ComplexHolomorphicVectorField :=
  complexParamField (Pi.single (maximalBasisParamIdx j) 1)

/-- Exact `ℂ`-bilinear bracket parameter coefficients on `complexParamField`. -/
@[expose] noncomputable def complexBracketParamCoeff (c d : Fin 10 → ℂ) : Fin 10 → ℂ
  | ⟨0, _⟩ => -(c 0 * d 3 + c 0 * d 4 + c 1 * d 5 - 4 * c 2 * d 6 -
      c 3 * d 0 - c 4 * d 0 - c 5 * d 1 + 4 * c 6 * d 2) / 2
  | ⟨1, _⟩ => 4 * c 0 * d 6 - c 1 * d 3 + c 3 * d 1 - 4 * c 6 * d 0
  | ⟨2, _⟩ => -c 0 * d 5 - c 2 * d 4 + c 4 * d 2 + c 5 * d 0
  | ⟨3, _⟩ => -c 0 * d 7 - c 1 * d 8 + 2 * c 5 * d 6 - 2 * c 6 * d 5 + c 7 * d 0 + c 8 * d 1
  | ⟨4, _⟩ => -c 0 * d 7 + 4 * c 2 * d 9 - 2 * c 5 * d 6 + 2 * c 6 * d 5 + c 7 * d 0 - 4 * c 9 * d 2
  | ⟨5, _⟩ => -(2 * c 0 * d 8 + 2 * c 2 * d 7 + c 3 * d 5 - c 4 * d 5 -
      c 5 * d 3 + c 5 * d 4 - 2 * c 7 * d 2 - 2 * c 8 * d 0) / 2
  | ⟨6, _⟩ => -(4 * c 0 * d 9 - c 1 * d 7 - 2 * c 3 * d 6 + 2 * c 4 * d 6 +
      2 * c 6 * d 3 - 2 * c 6 * d 4 + c 7 * d 1 - 4 * c 9 * d 0) / 4
  | ⟨7, _⟩ => -(c 3 * d 7 + c 4 * d 7 - 4 * c 5 * d 9 - 4 * c 6 * d 8 -
      c 7 * d 3 - c 7 * d 4 + 4 * c 8 * d 6 + 4 * c 9 * d 5) / 2
  | ⟨8, _⟩ => -c 3 * d 8 - c 5 * d 7 + c 7 * d 5 + c 8 * d 3
  | ⟨9, _⟩ => -c 4 * d 9 - c 6 * d 7 + c 7 * d 6 + c 9 * d 4

private lemma sum_complexHolomorphicVectorField_xi (f : Fin 10 → ComplexHolomorphicVectorField)
    (p : ℂ × ℂ × ℂ) : (∑ j : Fin 10, f j).xi p = ∑ j : Fin 10, (f j).xi p := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp only [ComplexHolomorphicVectorField.add_xi, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty]
  rfl

private lemma sum_complexHolomorphicVectorField_tau (f : Fin 10 → ComplexHolomorphicVectorField)
    (p : ℂ × ℂ × ℂ) : (∑ j : Fin 10, f j).tau p = ∑ j : Fin 10, (f j).tau p := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp only [ComplexHolomorphicVectorField.add_tau, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty]
  rfl

private lemma sum_complexHolomorphicVectorField_phi (f : Fin 10 → ComplexHolomorphicVectorField)
    (p : ℂ × ℂ × ℂ) : (∑ j : Fin 10, f j).phi p = ∑ j : Fin 10, (f j).phi p := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
  simp only [ComplexHolomorphicVectorField.add_phi, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty]
  rfl

lemma complexParamField_eq_sum (c : Fin 10 → ℂ) :
    complexParamField c = ∑ j : Fin 10, c (maximalBasisParamIdx j) • complexMaximalBasis j := by
  ext p
  · rw [sum_complexHolomorphicVectorField_xi]
    simp only [ComplexHolomorphicVectorField.smul_xi, complexParamField, complexMaximalBasis,
      maximalBasisParamIdx, cQuadPoly, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Pi.single_apply]
    norm_num
    ring
  · rw [sum_complexHolomorphicVectorField_tau]
    simp only [ComplexHolomorphicVectorField.smul_tau, complexParamField, complexMaximalBasis,
      maximalBasisParamIdx, cQuadPoly, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Pi.single_apply]
    norm_num
    ring
  · rw [sum_complexHolomorphicVectorField_phi]
    simp only [ComplexHolomorphicVectorField.smul_phi, complexParamField, complexMaximalBasis,
      maximalBasisParamIdx, cQuadPoly, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Pi.single_apply]
    norm_num
    ring

/-- `ℂ`-linear independence of the 10 holomorphic basis generators `complexMaximalBasis`
(`(273)`). -/
theorem linearIndependent_complexMaximalBasis : LinearIndependent ℂ complexMaximalBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let d : Fin 10 → ℂ := ![c 9, c 8, c 7, c 5, c 6, c 3, c 4, c 0, c 1, c 2]
  have hsum : ∑ j : Fin 10, c j • complexMaximalBasis j = complexParamField d := by
    rw [complexParamField_eq_sum]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    simp [d, maximalBasisParamIdx]
  rw [hsum] at hc
  have hxi : ∀ p : ℂ × ℂ × ℂ, (complexParamField d).xi p = 0 := fun p ↦ by rw [hc]; rfl
  have htau : ∀ p : ℂ × ℂ × ℂ, (complexParamField d).tau p = 0 := fun p ↦ by rw [hc]; rfl
  have hphi : ∀ p : ℂ × ℂ × ℂ, (complexParamField d).phi p = 0 := fun p ↦ by rw [hc]; rfl
  have hc0 : c 0 = 0 := by simpa [complexParamField, cQuadPoly, d] using hxi (0, 0, 0)
  have hc1 : c 1 = 0 := by simpa [complexParamField, cQuadPoly, d] using htau (0, 0, 0)
  have hc2 : c 2 = 0 := by simpa [complexParamField, cQuadPoly, d] using hphi (0, 0, 0)
  have e_xi1 : c 9 / 2 + (c 5 + c 6) / 2 + c 0 = 0 := by
    simpa [complexParamField, cQuadPoly, d] using hxi (1, 0, 0)
  have e_xi_m1 : c 9 / 2 + -((c 5 + c 6) / 2) + c 0 = 0 := by
    simpa [complexParamField, cQuadPoly, d] using hxi (-1, 0, 0)
  have e_tau1 : c 7 / 2 + c 3 + c 1 = 0 := by
    simpa [complexParamField, cQuadPoly, d] using htau (1, 0, 0)
  have e_tau_m1 : c 7 / 2 + -c 3 + c 1 = 0 := by
    simpa [complexParamField, cQuadPoly, d] using htau (-1, 0, 0)
  have e_phi1 : -(c 8 / 8) + c 4 + c 2 = 0 := by
    simpa [complexParamField, cQuadPoly, d] using hphi (1, 0, 0)
  have e_phi_m1 : -(c 8 / 8) + -c 4 + c 2 = 0 := by
    simpa [complexParamField, cQuadPoly, d] using hphi (-1, 0, 0)
  have e_tau_y1 : c 8 / 2 + c 5 + c 1 = 0 := by
    simpa [complexParamField, cQuadPoly, d] using htau (0, 1, 0)
  have hc9 : c 9 = 0 := by linear_combination e_xi1 + e_xi_m1 - 2 * hc0
  have hc7 : c 7 = 0 := by linear_combination e_tau1 + e_tau_m1 - 2 * hc1
  have hc3 : c 3 = 0 := by linear_combination e_tau1 - hc7 / 2 - hc1
  have hc8 : c 8 = 0 := by linear_combination -4 * (e_phi1 + e_phi_m1 - 2 * hc2)
  have hc4 : c 4 = 0 := by linear_combination e_phi1 + hc8 / 8 - hc2
  have hc5 : c 5 = 0 := by linear_combination e_tau_y1 - hc8 / 2 - hc1
  have hc6 : c 6 = 0 := by linear_combination 2 * e_xi1 - hc9 - hc5 - 2 * hc0
  intro j
  fin_cases j <;> assumption

/-- Closure of `complexParamField` under the holomorphic Lie bracket on `ℂ³`. -/
theorem complexParamField_cLieBracket (c d : Fin 10 → ℂ) (p : ℂ × ℂ × ℂ) :
    (complexParamField c).cLieBracket (complexParamField d) p =
      ((complexParamField (complexBracketParamCoeff c d)).xi p,
        (complexParamField (complexBracketParamCoeff c d)).tau p,
        (complexParamField (complexBracketParamCoeff c d)).phi p) := by
  simp only [ComplexHolomorphicVectorField.cLieBracket,
    ComplexHolomorphicVectorField.bracketCoeff, complexParamField,
    cPartialX_cQuadPoly, cPartialY_cQuadPoly, cPartialU_cQuadPoly, cQuadPoly,
    complexBracketParamCoeff]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The 10 complex holomorphic generators `(273)` satisfy the exact closed `ℂ`-Lie algebra
bracket table `complexBracketParamCoeff`. -/
theorem complexMaximalBasis_cLieBracket (i j : Fin 10) (p : ℂ × ℂ × ℂ) :
    (complexMaximalBasis i).cLieBracket (complexMaximalBasis j) p =
      ((∑ k : Fin 10,
          complexBracketParamCoeff (Pi.single (maximalBasisParamIdx i) 1)
            (Pi.single (maximalBasisParamIdx j) 1) (maximalBasisParamIdx k) •
          complexMaximalBasis k).xi p,
        (∑ k : Fin 10,
          complexBracketParamCoeff (Pi.single (maximalBasisParamIdx i) 1)
            (Pi.single (maximalBasisParamIdx j) 1) (maximalBasisParamIdx k) •
          complexMaximalBasis k).tau p,
        (∑ k : Fin 10,
          complexBracketParamCoeff (Pi.single (maximalBasisParamIdx i) 1)
            (Pi.single (maximalBasisParamIdx j) 1) (maximalBasisParamIdx k) •
          complexMaximalBasis k).phi p) := by
  rw [complexMaximalBasis, complexMaximalBasis, complexParamField_cLieBracket,
    complexParamField_eq_sum]

/-! ### 5. Source discrepancy counterexamples and sharp repairs -/

/-- Counterexample system `u₂ = (x u) u₁ + u₁²`, `u₁₁₁ = 0` (`F₁(x,y,u) = x u`, `F₂ = 1`,
`F₃ = 0`, `G = 0`) witnessing the missing factor of `2` on `F₁_{xu} u₁²` in eq. `(25)`
(`LieSymm.tex` L219). -/
def erratum25System : ThirdOrderCRSystem Set.univ where
  F1 p := p.1 0 * p.2
  F2 _ := 1
  F3 _ := 0
  G _ := 0
  contDiffOn_F1 := (contDiff_xCoord.mul contDiff_uCoord).contDiffOn
  contDiffOn_F2 := contDiffOn_const
  contDiffOn_F3 := contDiffOn_const
  contDiffOn_G := contDiffOn_const
  F2_ne_zero _ _ := one_ne_zero

/-- The printed (erroneous) formula of `LieSymm.tex` eq. `(25)` (L219), differing from
`ThirdOrderCRSystem.rhsU112` solely by having `1 * F₁_{xu} u₁²` instead of `2 * F₁_{xu} u₁²`. -/
noncomputable def printedRhsU112 {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)
    (p : BasePt) (u₁ u₁₁ : ℝ) : ℝ :=
  S.rhsU112 p u₁ u₁₁ - partialX (partialU S.F1) p * u₁ ^ 2

theorem rhsU112_sub_printedRhsU112 {Ω : Set BasePt} (S : ThirdOrderCRSystem Ω)
    (p : BasePt) (u₁ u₁₁ : ℝ) :
    S.rhsU112 p u₁ u₁₁ - printedRhsU112 S p u₁ u₁₁ = partialX (partialU S.F1) p * u₁ ^ 2 := by
  simp [printedRhsU112]

private lemma partialXU_erratum25_F1 (p : BasePt) :
    partialX (partialU erratum25System.F1) p = 1 := by
  have h1 : erratum25System.F1 = quadPoly 0 0 1 0 0 0 0 0 0 0 := by
    ext q; simp [erratum25System, quadPoly]
  rw [h1, partialU_quadPoly, partialX_quadPoly]
  simp [quadPoly]

/-- At `p = (0, 0, 0)`, `u₁ = 1`, `u₁₁ = 0`, the true `u₁₁₂` for `erratum25System` is `2` whereas
the printed eq. `(25)` formula gives `1` (`2 ≠ 1`). -/
theorem erratum25_rhsU112_ne_printed :
    erratum25System.rhsU112 (basePt 0 0 0) 1 0 = 2 ∧
      printedRhsU112 erratum25System (basePt 0 0 0) 1 0 = 1 ∧
      erratum25System.rhsU112 (basePt 0 0 0) 1 0 ≠
        printedRhsU112 erratum25System (basePt 0 0 0) 1 0 := by
  have hF1_xu := partialXU_erratum25_F1 (basePt 0 0 0)
  have hF1_eq : erratum25System.F1 = quadPoly 0 0 1 0 0 0 0 0 0 0 := by
    ext q; simp [erratum25System, quadPoly]
  have hrhs : erratum25System.rhsU112 (basePt 0 0 0) 1 0 = 2 := by
    have h1 : erratum25System.G (basePt 0 0 0, 1) = 0 := rfl
    have h2 : erratum25System.F1 (basePt 0 0 0) = 0 := by
      rw [basePt_def]; simp [erratum25System]
    have h3 : erratum25System.F3 (basePt 0 0 0, 1) = 0 := rfl
    have h4 : partialU (partialU erratum25System.F1) (basePt 0 0 0) = 0 := by
      rw [hF1_eq, partialU_quadPoly, partialU_quadPoly]; simp [quadPoly]
    have h5 : partialX (partialX erratum25System.F1) (basePt 0 0 0) = 0 := by
      rw [hF1_eq, partialX_quadPoly, partialX_quadPoly]; simp [quadPoly]
    have hF2_u : partialU erratum25System.F2 = fun _ ↦ 0 := funext fun r ↦ partialU_const 1 r
    have hF2_x : partialX erratum25System.F2 = fun _ ↦ 0 := funext fun r ↦ partialX_const 1 r
    have hF3_u : partialU (fun r ↦ erratum25System.F3 (r, 1)) = fun _ ↦ 0 :=
      funext fun r ↦ partialU_const 0 r
    have hF3_x : partialX (fun r ↦ erratum25System.F3 (r, 1)) = fun _ ↦ 0 :=
      funext fun r ↦ partialX_const 0 r
    rw [ThirdOrderCRSystem.rhsU112_def, h1, h2, h3, h4, h5, hF2_u, hF2_x, hF3_u, hF3_x,
      partialX_const, partialU_const, hF1_xu]
    ring
  have hpr : printedRhsU112 erratum25System (basePt 0 0 0) 1 0 = 1 := by
    rw [printedRhsU112, hrhs, hF1_xu]; ring
  exact ⟨hrhs, hpr, by linarith⟩

/-- Counterexample to the printed eq. `(271)` equation `φ_x + ξ_y = 0` (`LieSymm.tex` L566):
the true basis generator `maximalBasis 4 = -2 y ∂_x + x ∂_u` is an infinitesimal symmetry of
`(S_m)` satisfying `2 φ_x + ξ_y = 0`, yet `φ_x + ξ_y = -1 ≠ 0`. -/
theorem erratum271_counterexample (p : BasePt) :
    IsInfinitesimalSymmetryOn maximalSystem (maximalBasis 4) ∧
      2 * partialX (phiOf (maximalBasis 4)) p + partialY (xiOf (maximalBasis 4)) p = 0 ∧
      partialX (phiOf (maximalBasis 4)) p + partialY (xiOf (maximalBasis 4)) p = -1 := by
  refine ⟨(mem_symmetrySubmodule_iff _ _).mp (maximalBasis_mem_symmetrySubmodule 4), ?_, ?_⟩
  · have h4 : maximalBasis 4 = maximalParamField (Pi.single 6 1) :=
      maximalBasis_eq_maximalParamField 4
    rw [h4]
    exact (maximalParamField_determining_eqs (Pi.single 6 1) p).2.1
  · have h4 : maximalBasis 4 = maximalParamField (Pi.single 6 1) :=
      maximalBasis_eq_maximalParamField 4
    rw [h4, phiOf_maximalParamField_eq_quadPoly, xiOf_maximalParamField_eq_quadPoly,
      partialX_quadPoly, partialY_quadPoly]
    simp [quadPoly]
    ring

end Papers.arxiv_2104_11989


