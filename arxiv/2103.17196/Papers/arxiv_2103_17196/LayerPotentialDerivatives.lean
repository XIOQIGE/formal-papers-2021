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

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Layer Potential Derivatives on Flat Polygons (Eqs. `(4.1)`–`(4.4)`)

Formalizes the closed-form analytical expressions for $\mathbf{L}_{k\Delta}'(\mathbf{r})$,
$M_{k\Delta}(\mathbf{r})$, and $\mathbf{M}_{k\Delta}'(\mathbf{r})$ on flat polygonal boundary
elements for both $h > 0$ (Eqs. `(4.1)`–`(4.2)`) and $h < 0$ (Eqs. `(4.3)`–`(4.4)`) from
Nail A. Gumerov and Ramani Duraiswami, *Analytical computation of boundary integrals for the
Helmholtz equation in three dimensions*, `arXiv:2103.17196v1`
(`BEM_Helmholtz_integrals.tex`, lines 155–198).

## Main declarations

* `patchGradSingleLayer_eq_sum_pos`, `patchGradSingleLayer_eq_sum_neg`: closed-form edge sums for
  $\mathbf{L}_{k\Delta}'(\mathbf{r})$ when $h > 0$ and $h < 0$.
* `patchDoubleLayer_eq_sum_pos`, `patchDoubleLayer_eq_sum_neg`: closed-form edge sums for
  $M_{k\Delta}(\mathbf{r})$ when $h > 0$ and $h < 0$.
* `patchGradDoubleLayer_eq_sum_pos`, `patchGradDoubleLayer_eq_sum_neg`: closed-form edge sums for
  $\mathbf{M}_{k\Delta}'(\mathbf{r})$ when $h > 0$ and $h < 0$.
* `unitSquare_layerPotentials_pos_witness`, `unitSquare_layerPotentials_neg_witness`:
  non-vacuity witnesses on the unit square $[0, 1] \times [0, 1]$ for Eqs. `(4.1)`–`(4.4)`.

## Source correspondence

* `BEM_Helmholtz_integrals.tex`: Eqs. `(4.1)`, `(4.2)`, `(4.3)`,
  and `(4.4)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_17196

open Real InnerProductSpace Filter Topology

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

/-! ### Closed-form layer potential derivatives (Eqs. `(4.1)`–`(4.4)`) -/

/-- **Eqs. `(4.1)`–`(4.2)`**: Closed-form single-layer gradient $\mathbf{L}_{k\Delta}'(\mathbf{r})$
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

/-- **Eqs. `(4.3)`–`(4.4)`**: Closed-form single-layer gradient $\mathbf{L}_{k\Delta}'(\mathbf{r})$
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

/-- **Eqs. `(4.1)`–`(4.2)`**: Closed-form double-layer potential $M_{k\Delta}(\mathbf{r})$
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

/-- **Eqs. `(4.3)`–`(4.4)`**: Closed-form double-layer potential $M_{k\Delta}(\mathbf{r})$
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

/-- **Eqs. `(4.1)`–`(4.2)`**: Closed-form double-layer gradient $\mathbf{M}_{k\Delta}'(\mathbf{r})$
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

/-- **Eqs. `(4.3)`–`(4.4)`**: Closed-form double-layer gradient $\mathbf{M}_{k\Delta}'(\mathbf{r})$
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

/-! ### Non-vacuity witnesses on the unit square (Eqs. `(4.1)`–`(4.4)`) -/

/-- Non-vacuity witness on `[0, 1] × [0, 1]` at `r = (2, 3, 1)` ($h = 1 > 0$) for Eqs.
`(4.1)`–`(4.2)`. -/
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

end Papers.arxiv_2103_17196
