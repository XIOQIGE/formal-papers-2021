module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail A. Gumerov, Ramani Duraiswami,
   "Analytical computation of boundary integrals for the Helmholtz equation in three
   dimensions", arXiv:2103.17196v1, https://arxiv.org/abs/2103.17196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2103_17196.ExactPrimitiveRegularity
public import Papers.arxiv_2103_17196.LayerPotentials

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Closed-Form Layer Potential Derivatives on Flat Polygons (Eqs. `(8)`–`(11)`)

Formalizes the closed-form analytical expressions for $\mathbf{L}_{k\Delta}'(\mathbf{r})$,
$M_{k\Delta}(\mathbf{r})$, and $\mathbf{M}_{k\Delta}'(\mathbf{r})$ on flat polygonal boundary
elements for $h > 0$ and off-patch $h = 0$ (Eqs. `(8)`–`(9)`), for $h < 0$ (Eqs. `(10)`–`(11)`),
and proves the unit-square counterexample at $h = 0$ on the patch interior from Nail A. Gumerov and
Ramani Duraiswami, *Analytical computation of boundary integrals for the Helmholtz equation in
three dimensions*, `arXiv:2103.17196v1` (`BEM_Helmholtz_integrals.tex`, lines 134–198).

## Main declarations

* `patchGradSingleLayer_eq_sum_pos`, `patchGradSingleLayer_eq_sum_nonneg`,
  `patchGradSingleLayer_eq_sum_neg`: closed-form edge sums for $\mathbf{L}_{k\Delta}'(\mathbf{r})$.
* `patchDoubleLayer_eq_sum_pos`, `patchDoubleLayer_eq_sum_nonneg`,
  `patchDoubleLayer_eq_sum_neg`: closed-form edge sums for $M_{k\Delta}(\mathbf{r})$.
* `patchGradDoubleLayer_eq_sum_pos`, `patchGradDoubleLayer_eq_sum_nonneg`,
  `patchGradDoubleLayer_eq_sum_neg`: closed-form edge sums for $\mathbf{M}_{k\Delta}'(\mathbf{r})$.
* `unitSquare_layerPotentials_pos_witness`, `unitSquare_layerPotentials_inPlane_witness`,
  `unitSquare_layerPotentials_neg_witness`: non-vacuity witnesses on $[0, 1] \times [0, 1]$ for
  Eqs. `(8)`–`(11)`.
* `unitSquare_doubleLayer_zero_height_ne_sum`: counterexample at $h = 0$ on the unit-square
  interior (`r = (1/2, 1/2, 0)`) showing the $\tfrac{1}{2}$ jump discontinuity in $M_{k\Delta}$.

## Source correspondence

* `BEM_Helmholtz_integrals.tex`: Eqs. `(8)`–`(11)` (`lines 134–198`).

## Formalization notes

While `BEM_Helmholtz_integrals.tex:169` states $h \ge 0$ for Eqs. `(8)`–`(9)`, the edge sum for
$M_{k\Delta}$ fails on the patch interior at $h = 0$ due to the $\tfrac{1}{2}$ double-layer jump
discontinuity (`unitSquare_doubleLayer_zero_height_ne_sum`). Off the patch closure in the plane
$h = 0$, the edge-sum formula holds unconditionally for $M_{k\Delta}$
(`patchDoubleLayer_eq_sum_nonneg`) and holds for $\mathbf{L}_{k\Delta}'$ and
$\mathbf{M}_{k\Delta}'$ away from extended edge lines ($\forall j, z_j' \ne 0$;
`patchGradSingleLayer_eq_sum_nonneg`, `patchGradDoubleLayer_eq_sum_nonneg`).
-/

public section

namespace Papers.arxiv_2103_17196

open Real InnerProductSpace Filter Topology MeasureTheory
open MeasureTheory.Measure (euclideanHausdorffMeasure)

/-! ### Chain-rule helpers on upper and lower half-spaces -/

private lemma hasFDerivAt_inner_sub (u v₀ r : Vec3) :
    HasFDerivAt (fun x : Vec3 ↦ inner ℝ u (x - v₀)) (innerSL ℝ u) r :=
  ((innerSL ℝ u).hasFDerivAt.comp r ((hasFDerivAt_id r).sub_const v₀)).congr_fderiv
    (by ext w; simp)

private lemma hasFDerivAt_patchHeight {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (r : Vec3) : HasFDerivAt (patchHeight P) (innerSL ℝ P.frame.normal) r := by
  rw [show patchHeight P = fun x : Vec3 ↦ inner ℝ P.frame.normal (x - P.origin) from
    funext fun x ↦ by rw [patchHeight_def, localH_def]]
  exact hasFDerivAt_inner_sub P.frame.normal P.origin r

private lemma continuous_patchHeight {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n) :
    Continuous (patchHeight P) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasFDerivAt_patchHeight P r).continuousAt

private lemma fderiv_prod3_apply {F : ℝ × ℝ × ℝ → ℂ} {x y' z' : ℝ} {Fx Fy Fz : ℂ}
    (hF : HasFDerivAt F (fderiv ℝ F (x, y', z')) (x, y', z'))
    (hx : HasDerivAt (fun t : ℝ ↦ F (t, y', z')) Fx x)
    (hy : HasDerivAt (fun y : ℝ ↦ F (x, y, z')) Fy y')
    (hz : HasDerivAt (fun z : ℝ ↦ F (x, y', z)) Fz z') (dx dy dz : ℝ) :
    fderiv ℝ F (x, y', z') (dx, dy, dz) =
      (dx : ℂ) * Fx + (dy : ℂ) * Fy + (dz : ℂ) * Fz := by
  have h1p : HasDerivAt (fun t : ℝ ↦ (t, y', z')) (1, 0, 0) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x y').prodMk (hasDerivAt_const x z'))
  have h2p : HasDerivAt (fun y : ℝ ↦ (x, y, z')) (0, 1, 0) y' :=
    (hasDerivAt_const y' x).prodMk ((hasDerivAt_id y').prodMk (hasDerivAt_const y' z'))
  have h3p : HasDerivAt (fun z : ℝ ↦ (x, y', z)) (0, 0, 1) z' :=
    (hasDerivAt_const z' x).prodMk ((hasDerivAt_const z' y').prodMk (hasDerivAt_id z'))
  have h1 : fderiv ℝ F (x, y', z') (1, 0, 0) = Fx := (hF.comp_hasDerivAt x h1p).unique hx
  have h2 : fderiv ℝ F (x, y', z') (0, 1, 0) = Fy := (hF.comp_hasDerivAt y' h2p).unique hy
  have h3 : fderiv ℝ F (x, y', z') (0, 0, 1) = Fz := (hF.comp_hasDerivAt z' h3p).unique hz
  have hdecomp : (dx, dy, dz) =
      dx • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + dy • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        dz • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3,
    Complex.real_smul, Complex.real_smul, Complex.real_smul]

private def SmoothUpperHalf (F Fx Fy Fz : ℝ × ℝ × ℝ → ℂ) : Prop :=
  ∀ q : ℝ × ℝ × ℝ, 0 < q.2.1 →
    HasFDerivAt F (fderiv ℝ F q) q ∧
      HasDerivAt (fun t : ℝ ↦ F (t, q.2.1, q.2.2)) (Fx q) q.1 ∧
      HasDerivAt (fun y : ℝ ↦ F (q.1, y, q.2.2)) (Fy q) q.2.1 ∧
      HasDerivAt (fun z : ℝ ↦ F (q.1, q.2.1, z)) (Fz q) q.2.2

private lemma smoothUpperHalf_exactPrimitiveH {k : ℝ} (hk : k ≠ 0) :
    SmoothUpperHalf (fun q ↦ exactPrimitiveH k q.1 q.2.1 q.2.2)
      (fun q ↦ exactDxH k q.1 q.2.1 q.2.2) (fun q ↦ exactDy'H k q.1 q.2.1 q.2.2)
      (fun q ↦ exactDz'H k q.1 q.2.1 q.2.2) := fun ⟨x, y', z'⟩ hy ↦
  ⟨hasFDerivAt_exactPrimitiveH_of_y'_pos k x y' z' hk hy,
    hasDerivAt_exactPrimitiveH_x_all k x y' z',
    hasDerivAt_exactPrimitiveH_y'_all k x y' z' hk,
    hasDerivAt_exactPrimitiveH_z'_of_y'_pos k x y' z' hk hy⟩

private lemma smoothUpperHalf_exactDy'H {k : ℝ} (hk : k ≠ 0) :
    SmoothUpperHalf (fun q ↦ exactDy'H k q.1 q.2.1 q.2.2)
      (fun q ↦ exactDxy'H k q.1 q.2.1 q.2.2) (fun q ↦ exactDy'2H k q.1 q.2.1 q.2.2)
      (fun q ↦ exactDz'y'H k q.1 q.2.1 q.2.2) := fun ⟨x, y', z'⟩ hy ↦
  ⟨hasFDerivAt_exactDy'H_of_y'_pos k x y' z' hk hy,
    hasDerivAt_exactDy'H_x_of_y'_pos k x y' z' hk hy,
    hasDerivAt_exactDy'H_y'_all k x y' z' hk,
    hasDerivAt_exactDy'H_z'_of_y'_pos k x y' z' hk hy⟩

private lemma hasFDerivAt_edgeTerm_pos {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) {F Fx Fy Fz : ℝ × ℝ × ℝ → ℂ}
    (hS : SmoothUpperHalf F Fx Fy Fz) (c : ℝ) (r : Vec3) (hpos : 0 < patchHeight P r) :
    let ex := P.edgeUnitTangent j
    let ey := P.frame.normal
    let ez := P.edgeOutNormal j
    let q : ℝ × ℝ × ℝ :=
      (c - localX (P.vertex3D j) (P.vertex3D (j + 1)) r, patchHeight P r,
        localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)
    ∃ D : Vec3 →L[ℝ] ℂ, HasFDerivAt (fun x : Vec3 ↦
        F (c - localX (P.vertex3D j) (P.vertex3D (j + 1)) x, patchHeight P x,
          localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x)) D r ∧
      (∀ w : Vec3, D w = (-inner ℝ ex w : ℂ) * Fx q + (inner ℝ ey w : ℂ) * Fy q +
        (inner ℝ ez w : ℂ) * Fz q) := by
  intro ex ey ez q
  have hx : HasFDerivAt (fun x : Vec3 ↦ c - localX (P.vertex3D j) (P.vertex3D (j + 1)) x)
      (-innerSL ℝ ex) r :=
    ((hasFDerivAt_const c r).sub (hasFDerivAt_inner_sub ex (P.vertex3D j) r)).congr_fderiv
      (by ext w; simp)
  have hy : HasFDerivAt (patchHeight P) (innerSL ℝ ey) r := hasFDerivAt_patchHeight P r
  have hz : HasFDerivAt
      (fun x : Vec3 ↦ localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x)
      (innerSL ℝ ez) r := hasFDerivAt_inner_sub ez (P.vertex3D j) r
  obtain ⟨hF, hFx, hFy, hFz⟩ := hS q hpos
  refine ⟨_, hF.comp r (hx.prodMk (hy.prodMk hz)), fun w ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, neg_apply,
    innerSL_apply_apply]
  simpa only [Complex.ofReal_neg] using
    fderiv_prod3_apply hF hFx hFy hFz (-inner ℝ ex w) (inner ℝ ey w) (inner ℝ ez w)

private lemma hasFDerivAt_edgeTerm_neg {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) (j : Fin n) {F Fx Fy Fz : ℝ × ℝ × ℝ → ℂ}
    (hS : SmoothUpperHalf F Fx Fy Fz) (c : ℝ) (r : Vec3) (hneg : patchHeight P r < 0) :
    let ex := P.edgeUnitTangent j
    let ey := P.frame.normal
    let ez := P.edgeOutNormal j
    let q : ℝ × ℝ × ℝ :=
      (c - localX (P.vertex3D j) (P.vertex3D (j + 1)) r, -patchHeight P r,
        localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)
    ∃ D : Vec3 →L[ℝ] ℂ, HasFDerivAt (fun x : Vec3 ↦
        F (c - localX (P.vertex3D j) (P.vertex3D (j + 1)) x, -patchHeight P x,
          localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x)) D r ∧
      (∀ w : Vec3, D w = (-inner ℝ ex w : ℂ) * Fx q + (-inner ℝ ey w : ℂ) * Fy q +
        (inner ℝ ez w : ℂ) * Fz q) := by
  intro ex ey ez q
  have hx : HasFDerivAt (fun x : Vec3 ↦ c - localX (P.vertex3D j) (P.vertex3D (j + 1)) x)
      (-innerSL ℝ ex) r :=
    ((hasFDerivAt_const c r).sub (hasFDerivAt_inner_sub ex (P.vertex3D j) r)).congr_fderiv
      (by ext w; simp)
  have hy : HasFDerivAt (fun x : Vec3 ↦ -patchHeight P x) (-innerSL ℝ ey) r :=
    (hasFDerivAt_patchHeight P r).neg
  have hz : HasFDerivAt
      (fun x : Vec3 ↦ localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x)
      (innerSL ℝ ez) r := hasFDerivAt_inner_sub ez (P.vertex3D j) r
  obtain ⟨hF, hFx, hFy, hFz⟩ := hS q (neg_pos.mpr hneg)
  refine ⟨_, hF.comp r (hx.prodMk (hy.prodMk hz)), fun w ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, neg_apply,
    innerSL_apply_apply]
  simpa only [Complex.ofReal_neg] using
    fderiv_prod3_apply hF hFx hFy hFz (-inner ℝ ex w) (-inner ℝ ey w) (inner ℝ ez w)

private lemma hasFDerivAt_patchSum_pos {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {F Fx Fy Fz : ℝ × ℝ × ℝ → ℂ}
    (hS : SmoothUpperHalf F Fx Fy Fz) (r : Vec3) (hpos : 0 < patchHeight P r) :
    ∃ D : Vec3 →L[ℝ] ℂ, HasFDerivAt (fun x : Vec3 ↦ ∑ j : Fin n,
        (F (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) x, patchHeight P x,
            localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x) -
          F (-localX (P.vertex3D j) (P.vertex3D (j + 1)) x, patchHeight P x,
            localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x))) D r ∧
      (∀ w : Vec3, D w = ∑ j : Fin n,
        let ex := P.edgeUnitTangent j; let ey := P.frame.normal; let ez := P.edgeOutNormal j
        let l := P.edgeLength j
        let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
        let h := patchHeight P r
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        ((-inner ℝ ex w : ℂ) * Fx (l - x', h, z') + (inner ℝ ey w : ℂ) * Fy (l - x', h, z') +
          (inner ℝ ez w : ℂ) * Fz (l - x', h, z')) -
        ((-inner ℝ ex w : ℂ) * Fx (-x', h, z') + (inner ℝ ey w : ℂ) * Fy (-x', h, z') +
          (inner ℝ ez w : ℂ) * Fz (-x', h, z'))) := by
  choose D₂ hD₂ hv₂ using fun j : Fin n ↦ hasFDerivAt_edgeTerm_pos P j hS (P.edgeLength j) r hpos
  choose D₁ hD₁ hv₁ using fun j : Fin n ↦ hasFDerivAt_edgeTerm_pos P j hS 0 r hpos
  have hsum : (fun x : Vec3 ↦ ∑ j : Fin n,
      (F (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) x, patchHeight P x,
          localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x) -
        F (-localX (P.vertex3D j) (P.vertex3D (j + 1)) x, patchHeight P x,
          localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x))) =
      ∑ j : Fin n, fun x : Vec3 ↦
        (F (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) x, patchHeight P x,
            localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x) -
          F (-localX (P.vertex3D j) (P.vertex3D (j + 1)) x, patchHeight P x,
            localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x)) := by
    ext x
    simp only [Finset.sum_apply]
  refine ⟨∑ j : Fin n, (D₂ j - D₁ j), hsum ▸ HasFDerivAt.sum fun j _ ↦ ?_, fun w ↦ ?_⟩
  · exact ((hD₂ j).sub (hD₁ j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, zero_sub])
  · simp only [sum_apply, sub_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa only [zero_sub] using congr_arg₂ (· - ·) (hv₂ j w) (hv₁ j w)

private lemma hasFDerivAt_patchSum_neg {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {F Fx Fy Fz : ℝ × ℝ × ℝ → ℂ}
    (hS : SmoothUpperHalf F Fx Fy Fz) (r : Vec3) (hneg : patchHeight P r < 0) :
    ∃ D : Vec3 →L[ℝ] ℂ, HasFDerivAt (fun x : Vec3 ↦ ∑ j : Fin n,
        (F (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) x, -patchHeight P x,
            localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x) -
          F (-localX (P.vertex3D j) (P.vertex3D (j + 1)) x, -patchHeight P x,
            localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x))) D r ∧
      (∀ w : Vec3, D w = ∑ j : Fin n,
        let ex := P.edgeUnitTangent j; let ey := P.frame.normal; let ez := P.edgeOutNormal j
        let l := P.edgeLength j
        let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
        let y' := -patchHeight P r
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        ((-inner ℝ ex w : ℂ) * Fx (l - x', y', z') + (-inner ℝ ey w : ℂ) * Fy (l - x', y', z') +
          (inner ℝ ez w : ℂ) * Fz (l - x', y', z')) -
        ((-inner ℝ ex w : ℂ) * Fx (-x', y', z') + (-inner ℝ ey w : ℂ) * Fy (-x', y', z') +
          (inner ℝ ez w : ℂ) * Fz (-x', y', z'))) := by
  choose D₂ hD₂ hv₂ using fun j : Fin n ↦ hasFDerivAt_edgeTerm_neg P j hS (P.edgeLength j) r hneg
  choose D₁ hD₁ hv₁ using fun j : Fin n ↦ hasFDerivAt_edgeTerm_neg P j hS 0 r hneg
  have hsum : (fun x : Vec3 ↦ ∑ j : Fin n,
      (F (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) x, -patchHeight P x,
          localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x) -
        F (-localX (P.vertex3D j) (P.vertex3D (j + 1)) x, -patchHeight P x,
          localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x))) =
      ∑ j : Fin n, fun x : Vec3 ↦
        (F (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) x, -patchHeight P x,
            localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x) -
          F (-localX (P.vertex3D j) (P.vertex3D (j + 1)) x, -patchHeight P x,
            localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x)) := by
    ext x
    simp only [Finset.sum_apply]
  refine ⟨∑ j : Fin n, (D₂ j - D₁ j), hsum ▸ HasFDerivAt.sum fun j _ ↦ ?_, fun w ↦ ?_⟩
  · exact ((hD₂ j).sub (hD₁ j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, zero_sub])
  · simp only [sum_apply, sub_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa only [zero_sub] using congr_arg₂ (· - ·) (hv₂ j w) (hv₁ j w)

private lemma single_eval_gradHPos (ex ey ez : Vec3) (a b c : ℂ) (i : Fin 3) :
    ((-inner ℝ ex (EuclideanSpace.single i (1 : ℝ)) : ℂ) * a +
      (inner ℝ ey (EuclideanSpace.single i (1 : ℝ)) : ℂ) * b +
      (inner ℝ ez (EuclideanSpace.single i (1 : ℝ)) : ℂ) * c) =
    (gradHPos ex ey ez a b c).ofLp i := by
  simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial, gradHPos_def,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toCVec3_def]; ring

private lemma single_eval_gradHNeg (ex ey ez : Vec3) (a b c : ℂ) (i : Fin 3) :
    ((-inner ℝ ex (EuclideanSpace.single i (1 : ℝ)) : ℂ) * a +
      (-inner ℝ ey (EuclideanSpace.single i (1 : ℝ)) : ℂ) * b +
      (inner ℝ ez (EuclideanSpace.single i (1 : ℝ)) : ℂ) * c) =
    (gradHNeg ex ey ez a b c).ofLp i := by
  simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial, gradHNeg_def,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, toCVec3_def]; ring

private lemma fderiv_patchSingleLayer_eq_pos {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hpos : 0 < patchHeight P r) :
    ∃ D : Vec3 →L[ℝ] ℂ, fderiv ℝ (patchSingleLayer P k) r = D ∧
      (∀ w : Vec3, D w = ∑ j : Fin n,
        let ex := P.edgeUnitTangent j; let ey := P.frame.normal; let ez := P.edgeOutNormal j
        let l := P.edgeLength j
        let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
        let h := patchHeight P r
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        ((-inner ℝ ex w : ℂ) * exactDxH k (l - x') h z' +
          (inner ℝ ey w : ℂ) * exactDy'H k (l - x') h z' +
          (inner ℝ ez w : ℂ) * exactDz'H k (l - x') h z') -
        ((-inner ℝ ex w : ℂ) * exactDxH k (-x') h z' +
          (inner ℝ ey w : ℂ) * exactDy'H k (-x') h z' +
          (inner ℝ ez w : ℂ) * exactDz'H k (-x') h z')) := by
  obtain ⟨D, hD, hv⟩ := hasFDerivAt_patchSum_pos P (smoothUpperHalf_exactPrimitiveH hk) r hpos
  refine ⟨D, ?_, hv⟩
  have hev : patchSingleLayer P k =ᶠ[𝓝 r] fun x : Vec3 ↦ ∑ j : Fin n,
      (exactPrimitiveH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) x)
          (patchHeight P x) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x) -
        exactPrimitiveH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) x)
          (patchHeight P x) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x)) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_patchHeight P)).mem_nhds hpos]
      with x hx
    simpa only [abs_of_pos hx] using patchSingleLayer_eq_sum_exactPrimitiveH P hk x
  rw [hev.fderiv_eq, hD.fderiv]

private lemma fderiv_patchSingleLayer_eq_neg {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hneg : patchHeight P r < 0) :
    ∃ D : Vec3 →L[ℝ] ℂ, fderiv ℝ (patchSingleLayer P k) r = D ∧
      (∀ w : Vec3, D w = ∑ j : Fin n,
        let ex := P.edgeUnitTangent j; let ey := P.frame.normal; let ez := P.edgeOutNormal j
        let l := P.edgeLength j
        let x' := localX (P.vertex3D j) (P.vertex3D (j + 1)) r
        let y' := |patchHeight P r|
        let z' := localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r
        ((-inner ℝ ex w : ℂ) * exactDxH k (l - x') y' z' +
          (-inner ℝ ey w : ℂ) * exactDy'H k (l - x') y' z' +
          (inner ℝ ez w : ℂ) * exactDz'H k (l - x') y' z') -
        ((-inner ℝ ex w : ℂ) * exactDxH k (-x') y' z' +
          (-inner ℝ ey w : ℂ) * exactDy'H k (-x') y' z' +
          (inner ℝ ez w : ℂ) * exactDz'H k (-x') y' z')) := by
  obtain ⟨D, hD, hv⟩ := hasFDerivAt_patchSum_neg P (smoothUpperHalf_exactPrimitiveH hk) r hneg
  refine ⟨D, ?_, fun w ↦ by simpa only [abs_of_neg hneg] using hv w⟩
  have hev : patchSingleLayer P k =ᶠ[𝓝 r] fun x : Vec3 ↦ ∑ j : Fin n,
      (exactPrimitiveH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) x)
          (-patchHeight P x) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x) -
        exactPrimitiveH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) x)
          (-patchHeight P x) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x)) := by
    filter_upwards [(isOpen_lt (continuous_patchHeight P) continuous_const).mem_nhds hneg]
      with x hx
    simpa only [abs_of_neg hx] using patchSingleLayer_eq_sum_exactPrimitiveH P hk x
  rw [hev.fderiv_eq, hD.fderiv]

/-! ### Closed-form layer potential derivatives (Eqs. `(8)`–`(11)`) -/

/-- **Eqs. `(8)`–`(9)`**: Closed-form single-layer gradient $\mathbf{L}_{k\Delta}'(\mathbf{r})$
for $h > 0$. -/
theorem patchGradSingleLayer_eq_sum_pos {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hpos : 0 < patchHeight P r) :
    patchGradSingleLayer P k r = ∑ j : Fin n, segmentGradI'Pos
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (exactDxH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDxH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨D, hDf, hv⟩ := fderiv_patchSingleLayer_eq_pos P hk r hpos
  ext i
  rw [patchGradSingleLayer_def, gradVec3_apply, hDf, hv, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [segmentGradI'Pos_def, PiLp.sub_apply, single_eval_gradHPos, single_eval_gradHPos]

/-- **Eqs. `(10)`–`(11)`**: Closed-form single-layer gradient $\mathbf{L}_{k\Delta}'(\mathbf{r})$
for $h < 0$ ($y' = |h|$). -/
theorem patchGradSingleLayer_eq_sum_neg {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hneg : patchHeight P r < 0) :
    patchGradSingleLayer P k r = ∑ j : Fin n, segmentGradI'Neg
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (exactDxH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDxH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨D, hDf, hv⟩ := fderiv_patchSingleLayer_eq_neg P hk r hneg
  ext i
  rw [patchGradSingleLayer_def, gradVec3_apply, hDf, hv, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  simp only [abs_of_neg hneg]
  rw [segmentGradI'Neg_def, PiLp.sub_apply, single_eval_gradHNeg, single_eval_gradHNeg]

/-- **Eqs. `(8)`–`(9)`**: Closed-form double-layer potential $M_{k\Delta}(\mathbf{r})$
for $h > 0$. -/
theorem patchDoubleLayer_eq_sum_pos {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hpos : 0 < patchHeight P r) :
    patchDoubleLayer P k r = ∑ j : Fin n, segmentJPos
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨D, hDf, hv⟩ := fderiv_patchSingleLayer_eq_pos P hk r hpos
  rw [patchDoubleLayer_eq_neg_fderiv_patchSingleLayer P k r (Or.inl hpos.ne'), hDf,
    hv P.frame.normal, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  have hn : inner ℝ P.frame.normal P.frame.normal = 1 := by
    rw [real_inner_self_eq_norm_sq, P.frame.norm_normal, one_pow]
  rw [real_inner_comm P.frame.normal (P.edgeUnitTangent j), P.inner_normal_edgeUnitTangent j,
    hn, P.inner_edgeOutNormal_normal j, segmentJPos_def, kernelKPos_def, kernelKPos_def]
  simp only [neg_zero, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, one_mul, add_zero]
  ring

/-- **Eqs. `(10)`–`(11)`**: Closed-form double-layer potential $M_{k\Delta}(\mathbf{r})$
for $h < 0$ ($y' = |h|$). -/
theorem patchDoubleLayer_eq_sum_neg {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hneg : patchHeight P r < 0) :
    patchDoubleLayer P k r = ∑ j : Fin n, segmentJNeg
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨D, hDf, hv⟩ := fderiv_patchSingleLayer_eq_neg P hk r hneg
  rw [patchDoubleLayer_eq_neg_fderiv_patchSingleLayer P k r (Or.inl hneg.ne), hDf,
    hv P.frame.normal, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  have hn : inner ℝ P.frame.normal P.frame.normal = 1 := by
    rw [real_inner_self_eq_norm_sq, P.frame.norm_normal, one_pow]
  rw [real_inner_comm P.frame.normal (P.edgeUnitTangent j), P.inner_normal_edgeUnitTangent j,
    hn, P.inner_edgeOutNormal_normal j, segmentJNeg_def, kernelKNeg_def, kernelKNeg_def]
  simp only [neg_zero, Complex.ofReal_zero, zero_mul, Complex.ofReal_one, neg_one_mul, add_zero]
  ring

/-- **Eqs. `(8)`–`(9)`**: Closed-form double-layer gradient $\mathbf{M}_{k\Delta}'(\mathbf{r})$
for $h > 0$. -/
theorem patchGradDoubleLayer_eq_sum_pos {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hpos : 0 < patchHeight P r) :
    patchGradDoubleLayer P k r = ∑ j : Fin n, segmentGradJ'Pos
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (exactDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'2H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'y'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'2H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'y'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨D, hD, hv⟩ := hasFDerivAt_patchSum_pos P (smoothUpperHalf_exactDy'H hk) r hpos
  have hev : patchDoubleLayer P k =ᶠ[𝓝 r] fun x : Vec3 ↦ -∑ j : Fin n,
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) x)
          (patchHeight P x) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x) -
        exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) x)
          (patchHeight P x) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x)) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_patchHeight P)).mem_nhds hpos]
      with x hx
    rw [patchDoubleLayer_eq_sum_pos P hk x hx, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [segmentJPos_def, kernelKPos_def, kernelKPos_def]; ring
  have hfderiv : fderiv ℝ (patchDoubleLayer P k) r = -D := by
    rw [hev.fderiv_eq]; exact hD.neg.fderiv
  ext i
  rw [patchGradDoubleLayer_def, gradVec3_apply, hfderiv, neg_apply, hv, WithLp.ofLp_sum,
    Finset.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [segmentGradJ'Pos_def, PiLp.sub_apply]
  have h1 := single_eval_gradHPos (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
    (exactDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDy'2H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDz'y'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) i
  have h2 := single_eval_gradHPos (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
    (exactDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDy'2H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDz'y'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) i
  rw [h1, h2]
  simp only [gradHPos_def, gradKPos_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, toCVec3_def]; ring

/-- **Eqs. `(10)`–`(11)`**: Closed-form double-layer gradient $\mathbf{M}_{k\Delta}'(\mathbf{r})$
for $h < 0$ ($y' = |h|$). -/
theorem patchGradDoubleLayer_eq_sum_neg {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hneg : patchHeight P r < 0) :
    patchGradDoubleLayer P k r = ∑ j : Fin n, segmentGradJ'Neg
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (exactDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'2H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'y'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'2H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'y'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        |patchHeight P r| (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨D, hD, hv⟩ := hasFDerivAt_patchSum_neg P (smoothUpperHalf_exactDy'H hk) r hneg
  have hev : patchDoubleLayer P k =ᶠ[𝓝 r] fun x : Vec3 ↦ ∑ j : Fin n,
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) x)
          (-patchHeight P x) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x) -
        exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) x)
          (-patchHeight P x) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) x)) := by
    filter_upwards [(isOpen_lt (continuous_patchHeight P) continuous_const).mem_nhds hneg]
      with x hx
    rw [patchDoubleLayer_eq_sum_neg P hk x hx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [segmentJNeg_def, kernelKNeg_def, abs_of_neg hx]
  ext i
  rw [patchGradDoubleLayer_def, gradVec3_apply, hev.fderiv_eq, hD.fderiv, hv,
    WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only
  simp only [abs_of_neg hneg]
  rw [segmentGradJ'Neg_def, PiLp.sub_apply, gradKNeg_def, gradKNeg_def]
  have h1 := single_eval_gradHNeg (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
    (exactDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (-patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDy'2H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (-patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDz'y'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (-patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) i
  have h2 := single_eval_gradHNeg (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
    (exactDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (-patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDy'2H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (-patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDz'y'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      (-patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) i
  rw [h1, h2, gradHNeg_def, gradHNeg_def]

/-! ### Non-vacuity witnesses on the unit square (Eqs. `(8)`–`(11)`) -/

/-- Non-vacuity witness on `[0, 1] × [0, 1]` at `r = (2, 3, 1)` ($h = 1 > 0$) for Eqs.
`(8)`–`(9)`. -/
theorem unitSquare_layerPotentials_pos_witness {k : ℝ} (hk : k ≠ 0) :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      let r : Vec3 := WithLp.toLp 2 ![2, 3, 1]
      patchHeight P r = 1 ∧
      patchSingleLayer P k r = ∑ j : Fin 4, (exactPrimitiveH k
        (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) 1
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) -
        exactPrimitiveH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) 1
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) ∧
      patchGradSingleLayer P k r = ∑ j : Fin 4, segmentGradI'Pos
        (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
        (exactDxH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDxH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) ∧
      patchDoubleLayer P k r = ∑ j : Fin 4, segmentJPos
        (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) ∧
      patchGradDoubleLayer P k r = ∑ j : Fin 4, segmentGradJ'Pos
        (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
        (exactDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'2H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'y'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'2H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'y'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨P, hh, _, hL⟩ := unitSquare_patchSingleLayer_eq_sum hk
  let r : Vec3 := WithLp.toLp 2 ![2, 3, 1]
  have hpos : 0 < patchHeight P r := hh ▸ zero_lt_one
  have h1 := patchGradSingleLayer_eq_sum_pos P hk r hpos
  have h2 := patchDoubleLayer_eq_sum_pos P hk r hpos
  have h3 := patchGradDoubleLayer_eq_sum_pos P hk r hpos
  rw [hh] at h1 h2 h3
  exact ⟨P, hh, hL, h1, h2, h3⟩

/-- Non-vacuity witness on `[0, 1] × [0, 1]` at `r = (2, 3, -1)` ($h = -1 < 0$) for Eqs.
`(4.3)`–`(4.4)`. -/
theorem unitSquare_layerPotentials_neg_witness {k : ℝ} (hk : k ≠ 0) :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      let r : Vec3 := WithLp.toLp 2 ![2, 3, -1]
      patchHeight P r = -1 ∧
      patchSingleLayer P k r = ∑ j : Fin 4, (exactPrimitiveH k
        (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) 1
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) -
        exactPrimitiveH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) 1
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) ∧
      patchGradSingleLayer P k r = ∑ j : Fin 4, segmentGradI'Neg
        (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
        (exactDxH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDxH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) ∧
      patchDoubleLayer P k r = ∑ j : Fin 4, segmentJNeg
        (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) ∧
      patchGradDoubleLayer P k r = ∑ j : Fin 4, segmentGradJ'Neg
        (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
        (exactDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'2H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'y'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'2H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'y'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          1 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨P, horig, hnorm, _⟩ := BoundaryElement.exists_flatPolygonPatch_unitSquare
  let r : Vec3 := WithLp.toLp 2 ![2, 3, -1]
  have hh : patchHeight P r = -1 := by
    rw [patchHeight_def, localH_def, horig, hnorm, sub_zero,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [r, dotProduct, Fin.sum_univ_three]
  have hneg : patchHeight P r < 0 := hh ▸ by norm_num
  have habs : |patchHeight P r| = 1 := by rw [hh, abs_neg, abs_one]
  have h0 := patchSingleLayer_eq_sum_exactPrimitiveH P hk r
  have h1 := patchGradSingleLayer_eq_sum_neg P hk r hneg
  have h2 := patchDoubleLayer_eq_sum_neg P hk r hneg
  have h3 := patchGradDoubleLayer_eq_sum_neg P hk r hneg
  rw [habs] at h0 h1 h2 h3
  exact ⟨P, hh, h0, h1, h2, h3⟩

/-! ### Off-patch in-plane ($h = 0, \mathbf{r} \notin \overline{\Delta}$) extension
of Eqs. `(8)`–`(9)` -/

private lemma c_r3D_ne_of_z_ne (t y' : ℝ) {z' : ℝ} (hz : z' ≠ 0) : (r3D t y' z' : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (r3D_ne_zero_of_z_ne_zero t y' hz)

private lemma c_sq_add_sq_ne_of_z_ne (t : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    (t : ℂ) ^ 2 + (z' : ℂ) ^ 2 ≠ 0 :=
  mod_cast (show t ^ 2 + z' ^ 2 ≠ 0 by linarith [sq_nonneg t, sq_pos_of_ne_zero hz])

private lemma continuous_r3D_y' (x z' : ℝ) : Continuous (fun y' : ℝ ↦ r3D x y' z') := by
  simp_rw [r3D_def]; fun_prop

private lemma continuous_auxT_y' (k x : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    Continuous (fun y' : ℝ ↦ auxT k x y' z') := by
  have hx : (x : ℂ) ^ 2 + (z' : ℂ) ^ 2 ≠ 0 := c_sq_add_sq_ne_of_z_ne x hz
  have hr : Continuous (fun y' : ℝ ↦ (r3D x y' z' : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_r3D_y' x z')
  simp only [auxT_def]
  exact continuous_const.mul
    ((((continuous_const.mul hr).cexp.sub
      (continuous_const.mul Complex.continuous_ofReal).cexp).div_const _))

private lemma continuous_auxP_y' (k x : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    Continuous (fun y' : ℝ ↦ auxP k x y' z') := by
  have hr : Continuous (fun y' : ℝ ↦ (r3D x y' z' : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_r3D_y' x z')
  simp only [auxP_def]
  exact continuous_const.mul
    (((Complex.continuous_ofReal.div hr (fun y' ↦ c_r3D_ne_of_z_ne x y' hz)).mul
      (continuous_const.mul hr).cexp).sub
      (continuous_const.mul Complex.continuous_ofReal).cexp)

private lemma continuous_exactDxH_y' (k x z' : ℝ) :
    Continuous (fun y' : ℝ ↦ exactDxH k x y' z') := by
  by_cases hz : z' = 0
  · subst hz; simp only [exactDxH_zero_z]; exact continuous_const
  · simp only [exactDxH_def]; exact continuous_const.mul (continuous_auxT_y' k x hz)

private lemma continuous_exactDy'H_y' (k x z' : ℝ) :
    Continuous (fun y' : ℝ ↦ exactDy'H k x y' z') := by
  by_cases hz : z' = 0
  · subst hz; simp only [exactDy'H_zero_z]; exact continuous_const
  · have hr : Continuous (fun q : ℝ × ℝ ↦ (r3D q.2 q.1 z' : ℂ)) :=
      Complex.continuous_ofReal.comp (by simp_rw [r3D_def]; fun_prop)
    have hden : Continuous (fun q : ℝ × ℝ ↦ (q.2 : ℂ) ^ 2 + (z' : ℂ) ^ 2) :=
      (Complex.continuous_ofReal.comp continuous_snd).pow 2 |>.add continuous_const
    have hint : Continuous (fun y' : ℝ ↦ ∫ t in (0 : ℝ)..x,
        ((z' : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) /
          ((r3D t y' z' : ℂ) * ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := (volume : Measure ℝ))
        ((continuous_const.mul (continuous_const.mul hr).cexp).div (hr.mul hden)
          (fun q ↦ mul_ne_zero (c_r3D_ne_of_z_ne q.2 q.1 hz) (c_sq_add_sq_ne_of_z_ne q.2 hz)))
        0 x
    have hauxR : Continuous (fun y' : ℝ ↦ auxR k x y' z') := by
      simp only [auxR_def, integralK_zero x _ hz]
      exact (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).cexp).mul
        continuous_const
    simp only [exactDy'H_def]
    exact hauxR.sub ((Complex.continuous_ofReal.div_const _).mul hint)

private lemma continuous_exactDz'H_y' (k x : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    Continuous (fun y' : ℝ ↦ exactDz'H k x y' z') := by
  have hr : Continuous (fun q : ℝ × ℝ ↦ (r3D q.2 q.1 z' : ℂ)) :=
    Complex.continuous_ofReal.comp (by simp_rw [r3D_def]; fun_prop)
  have hint : Continuous (fun y' : ℝ ↦ ∫ t in (0 : ℝ)..x,
      Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) / (r3D t y' z' : ℂ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := (volume : Measure ℝ))
      ((continuous_const.mul hr).cexp.div hr (fun q ↦ c_r3D_ne_of_z_ne q.2 q.1 hz)) 0 x
  simp only [exactDz'H_def]
  exact (continuous_const.mul (continuous_auxT_y' k x hz)).sub (continuous_const.mul hint)

private lemma continuous_exactDxy'H_y' (k x z' : ℝ) :
    Continuous (fun y' : ℝ ↦ exactDxy'H k x y' z') := by
  by_cases hz : z' = 0
  · subst hz; simp only [exactDxy'H_zero_z]; exact continuous_const
  · simp only [exactDxy'H_def]; exact continuous_const.mul (continuous_auxP_y' k x hz)

private lemma continuous_exactDy'2H_y' (k x z' : ℝ) :
    Continuous (fun y' : ℝ ↦ exactDy'2H k x y' z') := by
  by_cases hz : z' = 0
  · subst hz; simp only [exactDy'2H_zero_z]; exact continuous_const
  · have hr : Continuous (fun q : ℝ × ℝ ↦ (r3D q.2 q.1 z' : ℂ)) :=
      Complex.continuous_ofReal.comp (by simp_rw [r3D_def]; fun_prop)
    have hden : Continuous (fun q : ℝ × ℝ ↦ (q.2 : ℂ) ^ 2 + (z' : ℂ) ^ 2) :=
      (Complex.continuous_ofReal.comp continuous_snd).pow 2 |>.add continuous_const
    have hH_int : Continuous (fun y' : ℝ ↦ ∫ t in (0 : ℝ)..x,
        (Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ)) -
            Complex.exp (Complex.I * (k : ℂ) * (y' : ℂ))) /
          ((t : ℂ) ^ 2 + (z' : ℂ) ^ 2)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := (volume : Measure ℝ))
        (((continuous_const.mul hr).cexp.sub
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).cexp).div
          hden (fun q ↦ c_sq_add_sq_ne_of_z_ne q.2 hz)) 0 x
    have hH : Continuous (fun y' : ℝ ↦ exactPrimitiveH k x y' z') := by
      simp only [exactPrimitiveH_def]; exact continuous_const.mul hH_int
    have hQ : Continuous (fun y' : ℝ ↦ ∫ t in (0 : ℝ)..x,
        (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
          Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := (volume : Measure ℝ))
        (((continuous_const.div (hr.pow 2)
            (fun q ↦ pow_ne_zero 2 (c_r3D_ne_of_z_ne q.2 q.1 hz))).sub
          (continuous_const.div (hr.pow 3)
            (fun q ↦ pow_ne_zero 3 (c_r3D_ne_of_z_ne q.2 q.1 hz)))).mul
          (continuous_const.mul hr).cexp) 0 x
    simp only [exactDy'2H_def]
    exact (continuous_const.mul hH).add (continuous_const.mul hQ)

private lemma continuous_exactDz'y'H_y' (k x : ℝ) {z' : ℝ} (hz : z' ≠ 0) :
    Continuous (fun y' : ℝ ↦ exactDz'y'H k x y' z') := by
  have hr : Continuous (fun q : ℝ × ℝ ↦ (r3D q.2 q.1 z' : ℂ)) :=
    Complex.continuous_ofReal.comp (by simp_rw [r3D_def]; fun_prop)
  have hQ : Continuous (fun y' : ℝ ↦ ∫ t in (0 : ℝ)..x,
      (Complex.I * (k : ℂ) / (r3D t y' z' : ℂ) ^ 2 - 1 / (r3D t y' z' : ℂ) ^ 3) *
        Complex.exp (Complex.I * (k : ℂ) * (r3D t y' z' : ℂ))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := (volume : Measure ℝ))
      (((continuous_const.div (hr.pow 2)
          (fun q ↦ pow_ne_zero 2 (c_r3D_ne_of_z_ne q.2 q.1 hz))).sub
        (continuous_const.div (hr.pow 3)
          (fun q ↦ pow_ne_zero 3 (c_r3D_ne_of_z_ne q.2 q.1 hz)))).mul
        (continuous_const.mul hr).cexp) 0 x
  simp only [exactDz'y'H_def]
  exact (continuous_const.mul (continuous_auxP_y' k x hz)).sub
    ((Complex.continuous_ofReal.div_const _).mul hQ)

private lemma patchHeight_add_smul {n : ℕ} (P : BoundaryElement.FlatPolygonPatch n)
    (r : Vec3) (c : ℝ) : patchHeight P (r + c • P.frame.normal) = patchHeight P r + c := by
  rw [patchHeight_def, localH_def, patchHeight_def, localH_def,
    show r + c • P.frame.normal - P.origin = (r - P.origin) + c • P.frame.normal by abel,
    inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, P.frame.norm_normal]
  ring

private lemma localX_add_smul {n : ℕ} [NeZero n] (P : BoundaryElement.FlatPolygonPatch n)
    (j : Fin n) (r : Vec3) (c : ℝ) :
    localX (P.vertex3D j) (P.vertex3D (j + 1)) (r + c • P.frame.normal) =
      localX (P.vertex3D j) (P.vertex3D (j + 1)) r := by
  have horth : inner ℝ (edgeTangent (P.vertex3D j) (P.vertex3D (j + 1))) P.frame.normal = 0 := by
    rw [edgeTangent_def, ← P.edgeLength_def j, ← P.edgeUnitTangent_def, real_inner_comm]
    exact P.inner_normal_edgeUnitTangent j
  rw [localX_def, localX_def, show r + c • P.frame.normal - P.vertex3D j =
    (r - P.vertex3D j) + c • P.frame.normal by abel, inner_add_right, inner_smul_right,
    real_inner_comm, horth, mul_zero, add_zero]

private lemma localZ'_add_smul {n : ℕ} [NeZero n] (P : BoundaryElement.FlatPolygonPatch n)
    (j : Fin n) (r : Vec3) (c : ℝ) :
    localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) (r + c • P.frame.normal) =
      localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r := by
  rw [localZ'_def, localZ'_def, show r + c • P.frame.normal - P.vertex3D j =
    (r - P.vertex3D j) + c • P.frame.normal by abel, inner_add_right, inner_smul_right,
    inner_edgeOutNormal_normal, mul_zero, add_zero]

private lemma continuous_finset_sum_loc {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun ε ↦ ∑ i ∈ s, f i ε) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun ε ↦ ∑ i ∈ insert a s, f i ε) = fun ε ↦ f a ε + ∑ i ∈ s, f i ε from
      funext fun ε ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma gradVec3_eq_sum_single (F : Vec3 → ℂ) (x : Vec3) :
    gradVec3 F x = ∑ i : Fin 3,
      (fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))) •
        WithLp.toLp 2 (Pi.single i (1 : ℂ)) := by
  ext j
  rw [gradVec3_apply, WithLp.ofLp_sum, Finset.sum_apply]
  fin_cases j <;> simp

private lemma continuousAt_gradVec3_of_contDiffAt {F : Vec3 → ℂ} {r : Vec3}
    (hF : ContDiffAt ℝ 2 F r) : ContinuousAt (gradVec3 F) r := by
  have hf : ContinuousAt (fderiv ℝ F) r := hF.continuousAt_fderiv (by norm_num)
  let term (i : Fin 3) (x : Vec3) : CVec3 :=
    (fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))) • WithLp.toLp 2 (Pi.single i (1 : ℂ))
  have hi : ∀ i : Fin 3, ContinuousAt (term i) r := fun i ↦
    (hf.clm_apply continuousAt_const).smul continuousAt_const
  rw [show gradVec3 F = fun x : Vec3 ↦ term 0 x + term 1 x + term 2 x from
    funext fun x ↦ by rw [gradVec3_eq_sum_single, Fin.sum_univ_three]]
  exact ((hi 0).add (hi 1)).add (hi 2)

private lemma eq_of_ray_limit {n : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E]
    (P : BoundaryElement.FlatPolygonPatch n) (f : Vec3 → E) (g : ℝ → E) {r : Vec3}
    (hf : ContinuousAt f r) (hg : Continuous g)
    (heq : ∀ ε : ℝ, 0 < ε → f (r + ε • P.frame.normal) = g ε) : f r = g 0 := by
  have hray : Tendsto (fun ε : ℝ ↦ r + ε • P.frame.normal) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 r) := by
    have hc : Continuous fun ε : ℝ ↦ r + ε • P.frame.normal :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hf.tendsto.comp hray)
    (((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact (heq ε hε).symm))

/-- **Eqs. `(8)`–`(9)`**: Closed-form double-layer potential $M_{k\Delta}(\mathbf{r})$ at
$h = 0$ away from the patch closure ($\mathbf{r} \notin \overline{\Delta}$). -/
theorem patchDoubleLayer_eq_sum_zero_offPatch {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hh : patchHeight P r = 0)
    (hout : patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))) :
    patchDoubleLayer P k r = ∑ j : Fin n, segmentJPos
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  let g : ℝ → ℂ := fun ε ↦ ∑ j : Fin n, segmentJPos
    (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
  have hg : Continuous g := by
    refine continuous_finset_sum_loc Finset.univ fun j _ ↦ ?_
    simp only [segmentJPos_def, kernelKPos_def]
    exact (continuous_exactDy'H_y' k _ _).neg.sub (continuous_exactDy'H_y' k _ _).neg
  have hres := eq_of_ray_limit P (patchDoubleLayer P k) g
    (contDiffAt_patchDoubleLayer P k (m := 2) r (Or.inr hout)).continuousAt hg fun ε hε ↦ by
      have hpos : 0 < patchHeight P (r + ε • P.frame.normal) := by
        rw [patchHeight_add_smul, hh, zero_add]; exact hε
      rw [patchDoubleLayer_eq_sum_pos P hk (r + ε • P.frame.normal) hpos]
      dsimp only [g]
      simp only [patchHeight_add_smul, hh, zero_add, localX_add_smul, localZ'_add_smul]
  simpa only [g, hh] using hres

/-- **Eqs. `(8)`–`(9)`**: Closed-form double-layer potential $M_{k\Delta}(\mathbf{r})$ for
$h \ge 0$ away from the patch closure ($h > 0$, or $h = 0$ with $\mathbf{r} \notin
\overline{\Delta}$). -/
theorem patchDoubleLayer_eq_sum_nonneg {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hnonneg : 0 ≤ patchHeight P r)
    (hdom : patchHeight P r ≠ 0 ∨ patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ))) :
    patchDoubleLayer P k r = ∑ j : Fin n, segmentJPos
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  rcases eq_or_lt_of_le hnonneg with hh0 | hpos
  · rcases hdom with hne | hout
    · exact absurd hh0.symm hne
    · exact patchDoubleLayer_eq_sum_zero_offPatch P hk r hh0.symm hout
  · exact patchDoubleLayer_eq_sum_pos P hk r hpos

/-- **Eqs. `(8)`–`(9)`**: Closed-form single-layer gradient $\mathbf{L}_{k\Delta}'(\mathbf{r})$
at $h = 0$ away from the patch closure and extended edge lines ($\mathbf{r} \notin
\overline{\Delta}$ and $\forall j, z_j' \ne 0$). -/
theorem patchGradSingleLayer_eq_sum_zero_offPatch {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hh : patchHeight P r = 0)
    (hout : patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)))
    (hz : ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0) :
    patchGradSingleLayer P k r = ∑ j : Fin n, segmentGradI'Pos
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (exactDxH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDxH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  let g : ℝ → CVec3 := fun ε ↦ ∑ j : Fin n, segmentGradI'Pos
    (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
    (exactDxH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDz'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDxH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDz'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
  have hg : Continuous g := by
    refine continuous_finset_sum_loc Finset.univ fun j _ ↦ ?_
    simp only [segmentGradI'Pos_def, gradHPos_def]
    refine (((((continuous_exactDxH_y' k _ _).neg.smul continuous_const).add
      ((continuous_exactDy'H_y' k _ _).smul continuous_const)).add
      ((continuous_exactDz'H_y' k _ (hz j)).smul continuous_const)).sub
      ((((continuous_exactDxH_y' k _ _).neg.smul continuous_const).add
        ((continuous_exactDy'H_y' k _ _).smul continuous_const)).add
        ((continuous_exactDz'H_y' k _ (hz j)).smul continuous_const)))
  have hf : ContinuousAt (patchGradSingleLayer P k) r := by
    rw [show patchGradSingleLayer P k = gradVec3 (patchSingleLayer P k) from
      funext (patchGradSingleLayer_def P k)]
    exact continuousAt_gradVec3_of_contDiffAt
      (contDiffAt_patchSingleLayer P k (m := 2) r (Or.inr hout))
  have hres := eq_of_ray_limit P (patchGradSingleLayer P k) g hf hg fun ε hε ↦ by
    have hpos : 0 < patchHeight P (r + ε • P.frame.normal) := by
      rw [patchHeight_add_smul, hh, zero_add]; exact hε
    rw [patchGradSingleLayer_eq_sum_pos P hk (r + ε • P.frame.normal) hpos]
    dsimp only [g]
    simp only [patchHeight_add_smul, hh, zero_add, localX_add_smul, localZ'_add_smul]
  simpa only [g, hh] using hres

/-- **Eqs. `(8)`–`(9)`**: Closed-form single-layer gradient $\mathbf{L}_{k\Delta}'(\mathbf{r})$
for $h \ge 0$ away from the patch closure and extended edge lines ($h > 0$, or $h = 0$ with
$\mathbf{r} \notin \overline{\Delta}$ and $\forall j, z_j' \ne 0$). -/
theorem patchGradSingleLayer_eq_sum_nonneg {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hnonneg : 0 ≤ patchHeight P r)
    (hdom : patchHeight P r ≠ 0 ∨
      (patchOriginW P r ∉ TauCeti.filledHull
        (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) ∧
       ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0)) :
    patchGradSingleLayer P k r = ∑ j : Fin n, segmentGradI'Pos
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (exactDxH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDxH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  rcases eq_or_lt_of_le hnonneg with hh0 | hpos
  · rcases hdom with hne | ⟨hout, hz⟩
    · exact absurd hh0.symm hne
    · exact patchGradSingleLayer_eq_sum_zero_offPatch P hk r hh0.symm hout hz
  · exact patchGradSingleLayer_eq_sum_pos P hk r hpos

/-- **Eqs. `(8)`–`(9)`**: Closed-form double-layer gradient $\mathbf{M}_{k\Delta}'(\mathbf{r})$
at $h = 0$ away from the patch closure and extended edge lines ($\mathbf{r} \notin
\overline{\Delta}$ and $\forall j, z_j' \ne 0$). -/
theorem patchGradDoubleLayer_eq_sum_zero_offPatch {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hh : patchHeight P r = 0)
    (hout : patchOriginW P r ∉ TauCeti.filledHull
      (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)))
    (hz : ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0) :
    patchGradDoubleLayer P k r = ∑ j : Fin n, segmentGradJ'Pos
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (exactDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'2H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'y'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'2H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'y'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  let g : ℝ → CVec3 := fun ε ↦ ∑ j : Fin n, segmentGradJ'Pos
    (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
    (exactDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDy'2H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDz'y'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDy'2H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
    (exactDz'y'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
      ε (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
  have hg : Continuous g := by
    refine continuous_finset_sum_loc Finset.univ fun j _ ↦ ?_
    simp only [segmentGradJ'Pos_def, gradKPos_def]
    refine (((((continuous_exactDxy'H_y' k _ _).smul continuous_const).sub
      ((continuous_exactDy'2H_y' k _ _).smul continuous_const)).sub
      ((continuous_exactDz'y'H_y' k _ (hz j)).smul continuous_const)).sub
      ((((continuous_exactDxy'H_y' k _ _).smul continuous_const).sub
        ((continuous_exactDy'2H_y' k _ _).smul continuous_const)).sub
        ((continuous_exactDz'y'H_y' k _ (hz j)).smul continuous_const)))
  have hf : ContinuousAt (patchGradDoubleLayer P k) r := by
    rw [show patchGradDoubleLayer P k = gradVec3 (patchDoubleLayer P k) from
      funext (patchGradDoubleLayer_def P k)]
    exact continuousAt_gradVec3_of_contDiffAt
      (contDiffAt_patchDoubleLayer P k (m := 2) r (Or.inr hout))
  have hres := eq_of_ray_limit P (patchGradDoubleLayer P k) g hf hg fun ε hε ↦ by
    have hpos : 0 < patchHeight P (r + ε • P.frame.normal) := by
      rw [patchHeight_add_smul, hh, zero_add]; exact hε
    rw [patchGradDoubleLayer_eq_sum_pos P hk (r + ε • P.frame.normal) hpos]
    dsimp only [g]
    simp only [patchHeight_add_smul, hh, zero_add, localX_add_smul, localZ'_add_smul]
  simpa only [g, hh] using hres

/-- **Eqs. `(8)`–`(9)`**: Closed-form double-layer gradient $\mathbf{M}_{k\Delta}'(\mathbf{r})$
for $h \ge 0$ away from the patch closure and extended edge lines ($h > 0$, or $h = 0$ with
$\mathbf{r} \notin \overline{\Delta}$ and $\forall j, z_j' \ne 0$). -/
theorem patchGradDoubleLayer_eq_sum_nonneg {n : ℕ} [NeZero n]
    (P : BoundaryElement.FlatPolygonPatch n) {k : ℝ} (hk : k ≠ 0) (r : Vec3)
    (hnonneg : 0 ≤ patchHeight P r)
    (hdom : patchHeight P r ≠ 0 ∨
      (patchOriginW P r ∉ TauCeti.filledHull
        (BoundaryElement.polygonalLoop n P.hn P.vertices2D '' Set.Icc 0 (n : ℝ)) ∧
       ∀ j : Fin n, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0)) :
    patchGradDoubleLayer P k r = ∑ j : Fin n, segmentGradJ'Pos
      (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
      (exactDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'2H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'y'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'2H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDz'y'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  rcases eq_or_lt_of_le hnonneg with hh0 | hpos
  · rcases hdom with hne | ⟨hout, hz⟩
    · exact absurd hh0.symm hne
    · exact patchGradDoubleLayer_eq_sum_zero_offPatch P hk r hh0.symm hout hz
  · exact patchGradDoubleLayer_eq_sum_pos P hk r hpos

private lemma exists_unitSquare_patch_data :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      P.origin = 0 ∧
      P.frame.e₁ = WithLp.toLp 2 ![1, 0, 0] ∧
      P.frame.e₂ = WithLp.toLp 2 ![0, 1, 0] ∧
      P.frame.normal = WithLp.toLp 2 ![0, 0, 1] ∧
      P.vertices2D 0 = 0 ∧ P.vertices2D 1 = 1 ∧
      P.vertices2D 2 = 1 + Complex.I ∧ P.vertices2D 3 = Complex.I ∧
      WithLp.toLp 2 ![1 / 2, 1 / 2, 0] ∈ P.surface3D := by
  obtain ⟨P₀, _, _, hv0, hv1, hv2, hv3⟩ := BoundaryElement.exists_flatPolygonPatch_unitSquare
  let F : BoundaryElement.RightHandedFrame3D :=
    { e₁ := WithLp.toLp 2 ![1, 0, 0]
      e₂ := WithLp.toLp 2 ![0, 1, 0]
      normal := WithLp.toLp 2 ![0, 0, 1]
      norm_e₁ := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
      norm_e₂ := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
      norm_normal := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
      inner_e₁_e₂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]
      inner_e₁_normal := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]
      inner_e₂_normal := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]
      cross_e₁_e₂ := by ext i; fin_cases i <;> simp [crossProduct] }
  let P : BoundaryElement.FlatPolygonPatch 4 :=
    { hn := P₀.hn, frame := F, origin := 0, vertices2D := P₀.vertices2D,
      simple := P₀.simple, positivelyOriented := P₀.positivelyOriented }
  let γ := BoundaryElement.polygonalLoop 4 P.hn P.vertices2D
  have hseg0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = (t : ℂ) := fun t ht ↦ by
    have h := BoundaryElement.polygonalLoop_eq_on_segment 4 P.hn P.vertices2D 0 (by simpa using ht)
    dsimp only [γ]; rw [h, show P.vertices2D 0 = 0 from hv0, show P.vertices2D (0 + 1) = 1 from hv1]
    simp
  have hseg1 : ∀ t ∈ Set.Icc (1 : ℝ) 2, γ t = 1 + ((t - 1 : ℝ) : ℂ) * Complex.I := fun t ht ↦ by
    have h := BoundaryElement.polygonalLoop_eq_on_segment 4 P.hn P.vertices2D 1
      (by simpa using (show t ∈ Set.Icc (1 : ℝ) (1 + 1) by norm_num; exact ht))
    dsimp only [γ]
    rw [h, show P.vertices2D 1 = 1 from hv1, show P.vertices2D (1 + 1) = 1 + Complex.I from hv2]
    simp
  have hseg2 : ∀ t ∈ Set.Icc (2 : ℝ) 3, γ t = (1 + Complex.I) - ((t - 2 : ℝ) : ℂ) := fun t ht ↦ by
    have h := BoundaryElement.polygonalLoop_eq_on_segment 4 P.hn P.vertices2D 2
      (by simpa using (show t ∈ Set.Icc (2 : ℝ) (2 + 1) by norm_num; exact ht))
    dsimp only [γ]
    rw [h, show P.vertices2D 2 = 1 + Complex.I from hv2,
      show P.vertices2D (2 + 1) = Complex.I from hv3]
    norm_num; ring
  have hseg3 : ∀ t ∈ Set.Icc (3 : ℝ) 4, γ t = Complex.I - ((t - 3 : ℝ) : ℂ) * Complex.I :=
    fun t ht ↦ by
      have h := BoundaryElement.polygonalLoop_eq_on_segment 4 P.hn P.vertices2D 3
        (by simpa using (show t ∈ Set.Icc (3 : ℝ) (3 + 1) by norm_num; exact ht))
      dsimp only [γ]
      rw [h, show P.vertices2D 3 = Complex.I from hv3, show P.vertices2D (3 + 1) = 0 from hv0]
      norm_num; ring
  let S : Set ℂ := (Complex.re ⁻¹' Set.Ioo 0 1) ∩ (Complex.im ⁻¹' Set.Ioo 0 1)
  let S_cl : Set ℂ := (Complex.re ⁻¹' Set.Icc 0 1) ∩ (Complex.im ⁻¹' Set.Icc 0 1)
  have hS_open : IsOpen S :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hS_cl_closed : IsClosed S_cl :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  have hS_bd : Bornology.IsBounded S := (Metric.isBounded_iff_subset_ball 0).mpr ⟨2, fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg z) (by positivity),
      Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]⟩
  have hfr : frontier S ⊆ γ '' Set.Icc 0 (4 : ℝ) := fun z hz ↦ by
    rw [frontier, hS_open.interior_eq] at hz
    have hS_sub : S ⊆ S_cl := fun w hw ↦ ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
    have hz_cl : z ∈ S_cl := closure_minimal hS_sub hS_cl_closed hz.1
    rcases eq_or_lt_of_le hz_cl.1.1 with hre0 | hre0
    · refine ⟨4 - z.im, ⟨by linarith [hz_cl.2.2], by linarith [hz_cl.2.1]⟩, ?_⟩
      rw [hseg3 _ ⟨by linarith [hz_cl.2.2], by linarith [hz_cl.2.1]⟩]
      apply Complex.ext <;> simp [← hre0]; ring
    · rcases eq_or_lt_of_le hz_cl.1.2 with hre1 | hre1
      · refine ⟨1 + z.im, ⟨by linarith [hz_cl.2.1], by linarith [hz_cl.2.2]⟩, ?_⟩
        rw [hseg1 _ ⟨by linarith [hz_cl.2.1], by linarith [hz_cl.2.2]⟩]
        apply Complex.ext <;> simp [hre1]
      · rcases eq_or_lt_of_le hz_cl.2.1 with him0 | him0
        · refine ⟨z.re, ⟨hz_cl.1.1, by linarith [hz_cl.1.2]⟩, ?_⟩
          rw [hseg0 _ ⟨hz_cl.1.1, hz_cl.1.2⟩]
          apply Complex.ext <;> simp [← him0]
        · have him1 : z.im = 1 := by
            by_contra hne
            exact hz.2 ⟨⟨hre0, hre1⟩, ⟨him0, lt_of_le_of_ne hz_cl.2.2 hne⟩⟩
          refine ⟨3 - z.re, ⟨by linarith [hz_cl.1.2], by linarith [hz_cl.1.1]⟩, ?_⟩
          rw [hseg2 _ ⟨by linarith [hz_cl.1.2], by linarith [hz_cl.1.1]⟩]
          apply Complex.ext <;> simp [him1]; ring
  let w₀ : ℂ := (1 / 2 : ℝ) + (1 / 2 : ℝ) * Complex.I
  have hw₀_S : w₀ ∈ S := by simp [S, w₀]; norm_num
  have hw₀_hull : w₀ ∈ TauCeti.filledHull (γ '' Set.Icc 0 (4 : ℝ)) :=
    TauCeti.subset_filledHull_of_frontier_subset hS_bd hfr hw₀_S
  have hw₀_not : w₀ ∉ γ '' Set.Icc 0 (4 : ℝ) := by
    rintro ⟨t, ht, hγt⟩
    have hre := congrArg Complex.re hγt
    have him := congrArg Complex.im hγt
    rcases le_or_gt t 1 with ht1 | ht1
    · rw [hseg0 t ⟨ht.1, ht1⟩] at him; simp [w₀] at him
    · rcases le_or_gt t 2 with ht2 | ht2
      · rw [hseg1 t ⟨ht1.le, ht2⟩] at hre; simp [w₀] at hre
      · rcases le_or_gt t 3 with ht3 | ht3
        · rw [hseg2 t ⟨ht2.le, ht3⟩] at him; simp [w₀] at him
        · rw [hseg3 t ⟨ht3.le, ht.2⟩] at hre; simp [w₀] at hre
  have hr_surf : WithLp.toLp 2 ![1 / 2, 1 / 2, 0] ∈ P.surface3D :=
    ⟨w₀, ⟨hw₀_hull, hw₀_not⟩, by ext i; fin_cases i <;> simp [P, F, w₀]⟩
  exact ⟨P, rfl, rfl, rfl, rfl, hv0, hv1, hv2, hv3, hr_surf⟩

/-- Non-vacuity off-patch in-plane witness on `[0, 1] × [0, 1]` at `r = (2, 3, 0)` ($h = 0$,
$\mathbf{r} \notin \overline{\Delta}$, $\forall j, z_j' \ne 0$) for Eqs. `(8)`–`(9)`. -/
theorem unitSquare_layerPotentials_inPlane_witness {k : ℝ} (hk : k ≠ 0) :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      let r : Vec3 := WithLp.toLp 2 ![2, 3, 0]
      patchHeight P r = 0 ∧
      patchOriginW P r ∉ TauCeti.filledHull
        (BoundaryElement.polygonalLoop 4 P.hn P.vertices2D '' Set.Icc 0 (4 : ℝ)) ∧
      (∀ j : Fin 4, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0) ∧
      patchSingleLayer P k r = ∑ j : Fin 4, (exactPrimitiveH k
        (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r) 0
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r) -
        exactPrimitiveH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r) 0
        (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) ∧
      patchGradSingleLayer P k r = ∑ j : Fin 4, segmentGradI'Pos
        (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
        (exactDxH k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDxH k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) ∧
      patchDoubleLayer P k r = ∑ j : Fin 4, segmentJPos
        (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) ∧
      patchGradDoubleLayer P k r = ∑ j : Fin 4, segmentGradJ'Pos
        (P.edgeUnitTangent j) P.frame.normal (P.edgeOutNormal j)
        (exactDxy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'2H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'y'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDxy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'2H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDz'y'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          0 (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨P, horig, he₁, he₂, hnorm, hv0, hv1, hv2, hv3, _⟩ := exists_unitSquare_patch_data
  let r : Vec3 := WithLp.toLp 2 ![2, 3, 0]
  have hh : patchHeight P r = 0 := by
    rw [patchHeight_def, localH_def, horig, hnorm, sub_zero,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [r, dotProduct, Fin.sum_univ_three]
  let K : Set ℂ := BoundaryElement.polygonalLoop 4 P.hn P.vertices2D '' Set.Icc 0 (4 : ℝ)
  have hK_ne : K.Nonempty := ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hverts : ∀ j : Fin 4, ‖P.vertices2D j‖ ≤ 2 := fun j ↦ match j with
    | 0 => by rw [hv0, norm_zero]; norm_num
    | 1 => by rw [hv1, norm_one]; norm_num
    | 2 => by
      rw [hv2]; exact (norm_add_le _ _).trans (by rw [norm_one, Complex.norm_I]; norm_num)
    | 3 => by rw [hv3, Complex.norm_I]; norm_num
  have hK_sub : K ⊆ Metric.closedBall (0 : ℂ) 2 := by
    rintro _ ⟨t, ht, rfl⟩
    have hseg : ∃ j : Fin 4, t ∈ Set.Icc (j.1 : ℝ) ((j.1 : ℝ) + 1) := by
      by_cases h1 : t ≤ 1
      · exact ⟨0, ⟨by norm_num; exact ht.1, by norm_num; exact h1⟩⟩
      · by_cases h2 : t ≤ 2
        · exact ⟨1, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
        · by_cases h3 : t ≤ 3
          · exact ⟨2, ⟨by norm_num; linarith, by norm_num; linarith⟩⟩
          · exact ⟨3, ⟨by norm_num; linarith, by norm_num; exact ht.2⟩⟩
    obtain ⟨j, hj⟩ := hseg
    rw [Metric.mem_closedBall, dist_zero_right,
      BoundaryElement.polygonalLoop_eq_on_segment 4 P.hn P.vertices2D j hj]
    let s : ℝ := t - (j.1 : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.mpr hj.1
    have hs1 : s ≤ 1 := sub_le_iff_le_add'.mpr hj.2
    rw [show P.vertices2D j + (s : ℂ) * (P.vertices2D (j + 1) - P.vertices2D j) =
      ((1 - s : ℝ) : ℂ) * P.vertices2D j + (s : ℂ) * P.vertices2D (j + 1) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
    nlinarith [hverts j, hverts (j + 1)]
  have hnorm_w : ‖patchOriginW P r‖ ^ 2 = 13 := by
    have hn0 : inner ℝ P.frame.normal (r - P.origin) = 0 := by
      simpa only [patchHeight_def, localH_def] using hh
    have hdec := frame_orthonormal_decomp P.frame (r - P.origin)
    rw [hn0, zero_smul, add_zero] at hdec
    have hr_sq : ‖r - P.origin‖ ^ 2 =
        inner ℝ P.frame.e₁ (r - P.origin) ^ 2 + inner ℝ P.frame.e₂ (r - P.origin) ^ 2 := by
      conv_lhs => rw [hdec]
      rw [norm_add_sq_real, norm_smul, norm_smul, P.frame.norm_e₁, P.frame.norm_e₂,
        real_inner_smul_left, real_inner_smul_right, P.frame.inner_e₁_e₂]
      simp [Real.norm_eq_abs, sq_abs]
    have hw_sq : ‖patchOriginW P r‖ ^ 2 =
        inner ℝ P.frame.e₁ (r - P.origin) ^ 2 + inner ℝ P.frame.e₂ (r - P.origin) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, patchOriginW_def]; ring
    have hr13 : ‖r - P.origin‖ ^ 2 = 13 := by
      rw [horig, sub_zero, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [r, dotProduct, Fin.sum_univ_three]; norm_num
    linarith
  have hout : patchOriginW P r ∉ TauCeti.filledHull K := by
    intro hmem
    have hsub := (TauCeti.filledHull_subset_closedConvexHull hK_ne).trans
      (closedConvexHull_min hK_sub (convex_closedBall 0 2) Metric.isClosed_closedBall)
    have hle : ‖patchOriginW P r‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hsub hmem
    nlinarith [norm_nonneg (patchOriginW P r)]
  have hz : ∀ j : Fin 4, localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r ≠ 0 := by
    intro j
    fin_cases j <;>
      simp [localZ'_def, edgeOutNormal_def, edgeTangent_def, horig, he₁, he₂, hnorm, hv0, hv1,
        hv2, hv3, r, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, crossProduct,
        Fin.sum_univ_three] <;>
      norm_num
  have h0 := patchSingleLayer_eq_sum_exactPrimitiveH P hk r
  have habs : |patchHeight P r| = 0 := by rw [hh, abs_zero]
  have h1 := patchGradSingleLayer_eq_sum_zero_offPatch P hk r hh hout hz
  have h2 := patchDoubleLayer_eq_sum_zero_offPatch P hk r hh hout
  have h3 := patchGradDoubleLayer_eq_sum_zero_offPatch P hk r hh hout hz
  rw [habs] at h0; rw [hh] at h1 h2 h3
  exact ⟨P, hh, hout, hz, h0, h1, h2, h3⟩

/-! ### Patch-interior counterexample at $h = 0$ (`BEM_Helmholtz_integrals.tex:169`) -/

private lemma fderiv_helmholtzGreen_apply_eq_zero_of_height_zero {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) {r : Vec3} (hh : patchHeight P r = 0)
    {w : ℂ} (hw : P.embed w ≠ r) :
    fderiv ℝ (fun x ↦ helmholtzGreen k x r) (P.embed w) P.frame.normal = 0 := by
  let u : Vec3 := P.embed w - r
  have hu : u ≠ 0 := sub_ne_zero.mpr hw
  have hu_n : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have h1 : HasFDerivAt (fun y : Vec3 ↦ inner ℝ y y) ((2 : ℝ) • innerSL ℝ u) u := by
    rw [← show (fderivInnerCLM ℝ (u, u)).comp ((ContinuousLinearMap.id ℝ Vec3).prod
        (ContinuousLinearMap.id ℝ Vec3)) = (2 : ℝ) • innerSL ℝ u from
      by ext v; simp [real_inner_comm, two_mul]]
    exact (hasFDerivAt_id u).inner (𝕜 := ℝ) (hasFDerivAt_id u)
  have hn : HasFDerivAt (fun y : Vec3 ↦ ‖y‖) ((1 / ‖u‖) • innerSL ℝ u) u := by
    have h2 : (1 / (2 * √(inner ℝ u u))) • ((2 : ℝ) • innerSL ℝ u) = (1 / ‖u‖) • innerSL ℝ u :=
      by
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg u), smul_smul]
        congr 1; field_simp
    rw [← h2]
    exact (h1.sqrt (inner_self_ne_zero.mpr hu)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        change ‖y‖ = √(inner ℝ y y); rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)])
  have hnorm : HasFDerivAt (fun y : Vec3 ↦ ‖y - r‖) ((1 / ‖u‖) • innerSL ℝ u) (P.embed w) :=
    (hn.comp (P.embed w) ((hasFDerivAt_id (P.embed w)).sub_const r)).congr_fderiv
      (by ext v; simp)
  have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ‖u‖ := by simpa using (hasDerivAt_id ‖u‖).ofReal_comp
  let ik : ℂ := Complex.I * (k : ℂ)
  have hcomp := ((ht.const_mul ik).cexp.fun_div (ht.const_mul (4 * (Real.pi : ℂ)))
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr hu_n))).hasFDerivAt.comp (P.embed w) hnorm
  rw [show (fun t : ℝ ↦ Complex.exp (ik * (t : ℂ)) / (4 * (Real.pi : ℂ) * (t : ℂ))) ∘
      (fun y : Vec3 ↦ ‖y - r‖) = fun y ↦ helmholtzGreen k y r from
      by ext y; simp [helmholtzGreen_def, ik]] at hcomp
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_apply, innerSL_apply_apply, smul_eq_mul, Complex.real_smul]
  have horth : inner ℝ u P.frame.normal = 0 := by
    have hinner : inner ℝ P.frame.normal (r - P.embed w) = patchHeight P r := by
      rw [patchHeight_def, localH_def, show r - P.embed w =
        (r - P.origin) - ((w.re • P.frame.e₁) + (w.im • P.frame.e₂)) by rw [P.embed_apply]; abel]
      simp [inner_sub_right, inner_add_right, inner_smul_right]
    rw [real_inner_comm, show u = -(r - P.embed w) by simp [u], inner_neg_right, hinner, hh,
      neg_zero]
  simp [horth]

/-- Whenever $\mathbf{r}$ lies in the plane of `P` ($h = 0$), the direct surface double-layer
potential vanishes identically: $M_{k\Delta}(\mathbf{r}) = 0$. -/
theorem patchDoubleLayer_eq_zero_of_patchHeight_eq_zero {n : ℕ}
    (P : BoundaryElement.FlatPolygonPatch n) (k : ℝ) {r : Vec3} (hh : patchHeight P r = 0) :
    patchDoubleLayer P k r = 0 := by
  rw [patchDoubleLayer_def, BoundaryElement.setIntegral_flatPolygonPatch_surface3D]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [(by rw [ae_iff]; simp [measure_singleton] :
    ∀ᵐ w ∂(volume : Measure ℂ), w ≠ patchOriginW P r)] with w hw _
  have hne : P.embed w ≠ r := fun heq ↦ hw <| by
    have hinner := congrArg (fun x : Vec3 ↦
      (⟨inner ℝ P.frame.e₁ (x - P.origin), inner ℝ P.frame.e₂ (x - P.origin)⟩ : ℂ)) heq
    rw [P.embed_apply, show P.origin + w.re • P.frame.e₁ + w.im • P.frame.e₂ - P.origin =
      w.re • P.frame.e₁ + w.im • P.frame.e₂ by abel] at hinner
    apply Complex.ext
    · simpa [patchOriginW_def, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        P.frame.norm_e₁, P.frame.inner_e₁_e₂] using congrArg Complex.re hinner
    · simpa [patchOriginW_def, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        P.frame.norm_e₂, real_inner_comm P.frame.e₂ P.frame.e₁, P.frame.inner_e₁_e₂] using
        congrArg Complex.im hinner
  exact fderiv_helmholtzGreen_apply_eq_zero_of_height_zero P k hh hne

/-- Counterexample to the literal $h \ge 0$ domain statement in Eqs. `(8)`–`(9)`
(`BEM_Helmholtz_integrals.tex:169`) on the patch interior: on the unit square `[0, 1] × [0, 1]`
at `r = (1/2, 1/2, 0) ∈ P.surface3D` ($h = 0$), $M_{k\Delta}(\mathbf{r}) = 0$ whereas the
Eqs. `(8)`–`(9)` edge sum equals $\tfrac{1}{2} \ne 0$. -/
theorem unitSquare_doubleLayer_zero_height_ne_sum (k : ℝ) :
    ∃ P : BoundaryElement.FlatPolygonPatch 4,
      let r : Vec3 := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
      r ∈ P.surface3D ∧ patchHeight P r = 0 ∧ patchDoubleLayer P k r = 0 ∧
      (∑ j : Fin 4, segmentJPos
        (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))) =
        (1 / 2 : ℂ) ∧
      patchDoubleLayer P k r ≠ ∑ j : Fin 4, segmentJPos
        (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) := by
  obtain ⟨P, horig, he₁, he₂, hnorm, hv0, hv1, hv2, hv3, hr_surf⟩ := exists_unitSquare_patch_data
  let r : Vec3 := WithLp.toLp 2 ![1 / 2, 1 / 2, 0]
  have hh : patchHeight P r = 0 := by
    rw [patchHeight_def, localH_def, horig, hnorm, sub_zero,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [r, dotProduct, Fin.sum_univ_three]
  have hM : patchDoubleLayer P k r = 0 := patchDoubleLayer_eq_zero_of_patchHeight_eq_zero P k hh
  have hsum : (∑ j : Fin 4, segmentJPos
      (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
      (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
        (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))) =
      (1 / 2 : ℂ) := by
    have hterm : ∀ j : Fin 4, segmentJPos
        (exactDy'H k (P.edgeLength j - localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r))
        (exactDy'H k (-localX (P.vertex3D j) (P.vertex3D (j + 1)) r)
          (patchHeight P r) (localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r)) =
        (1 / 8 : ℂ) := by
      intro j
      have hcoord : P.edgeLength j = 1 ∧
          localX (P.vertex3D j) (P.vertex3D (j + 1)) r = 1 / 2 ∧
          localZ' P.frame.normal (P.vertex3D j) (P.vertex3D (j + 1)) r = -(1 / 2) := by
        fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;>
          simp [P.edgeLength_def, localX_def, localZ'_def, edgeOutNormal_def, edgeTangent_def,
            horig, he₁, he₂, hnorm, hv0, hv1, hv2, hv3, r, EuclideanSpace.norm_eq,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, crossProduct,
            Fin.sum_univ_three] <;>
          norm_num
      rw [hcoord.1, hcoord.2.1, hcoord.2.2, hh]
      simp only [segmentJPos_def, kernelKPos_def, exactDy'H_def, auxR_def, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, mul_one, zero_div, zero_mul, sub_zero]
      have hz_ne : (-(1 / 2 : ℝ)) ≠ 0 := by norm_num
      rw [integralK_zero (1 - 1 / 2) 0 hz_ne, integralK_zero (-(1 / 2 : ℝ)) 0 hz_ne,
        sign_neg (by norm_num), show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      simp only [SignType.coe_neg, SignType.coe_one, neg_mul, one_mul,
        show (1 - 1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 by norm_num,
        show (-(1 / 2 : ℝ)) / (1 / 2 : ℝ) = -1 by norm_num, Real.arctan_one, Real.arctan_neg]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp; ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j)]; norm_num
  refine ⟨P, hr_surf, hh, hM, hsum, ?_⟩
  rw [hM, hsum]; norm_num

end Papers.arxiv_2103_17196
