module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane",
   arXiv:2101.07916, https://arxiv.org/abs/2101.07916. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07916.SolitonCharacterization
public import Papers.arxiv_2101_07916.SolitonODESystem
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Causal Orbit Reduction, Frenet Reconstruction, and Explicit Horocycle Solitons

This module establishes the orientation-reversing action and homeomorphism API of
`TauCeti.Mostow.LorentzGroup 1` on `Hyp2`, proves the causal orbit classification reducing any
nonzero vector `v ∈ Minkowski3 \ {0}` up to `LorentzGroup 1` to `a • canonVec i` (`a > 0`),
formalizes Remark `ob1`, proves Proposition `p1` relating `k(s) = a τ_i(s)` to `solitonODE a`,
proves the repaired Frenet reconstruction and congruence theorem of Proposition `p2` together with
counterexamples for its omitted positivity/non-null conditions, and constructs the explicit
horocycle solitons of Proposition `pex`.

## Main declarations

- `Papers.«arxiv-2101.07916».hyperboloidHomeomorphLorentz`,
  `Papers.«arxiv-2101.07916».IsArcLengthCurve.comp_lorentzGroup_det_neg_one`: homeomorphism action
  and orientation-reversing Frenet transformation under `LorentzGroup 1`.
- `Papers.«arxiv-2101.07916».invariantSet`,
  `Papers.«arxiv-2101.07916».exists_lorentzGroup_canonVec_of_ne_zero`,
  `Papers.«arxiv-2101.07916».exists_lorentzGroup_det_one_canonVec_of_mem_invariantSet`: causal
  orbit classification in `Minkowski3 \ {0}` and special orthochronous normalization on `H, C, S`.
- `Papers.«arxiv-2101.07916».frameProjCurve`,
  `Papers.«arxiv-2101.07916».lorentzForm_hyp2_canonVec1`,
  `Papers.«arxiv-2101.07916».lorentzForm_hyp2_canonVec2`,
  `Papers.«arxiv-2101.07916».lorentzForm_hyp2_canonVec3`: Frenet frame projections and Remark `ob1`.
- `Papers.«arxiv-2101.07916».prop_p1`, `Papers.«arxiv-2101.07916».prop_p1_iff`: equivalence between
  `geodesicCurv X s = a * (ψ s).2.1` and `IsSolitonODESol a ψ I` on canonical vectors.
- `Papers.«arxiv-2101.07916».exists_lorentzGroup_det_one_of_geodesicCurv_eq`,
  `Papers.«arxiv-2101.07916».prop_p2_exists_curve`,
  `Papers.«arxiv-2101.07916».erratum_prop_p2_timelike_counterexample`,
  `Papers.«arxiv-2101.07916».erratum_prop_p2_lightlike_counterexample`: Frenet curve reconstruction,
  congruence up to `SO_1^+(3)` (`det = 1`), and statement-discrepancy counterexamples.
- `Papers.«arxiv-2101.07916».horocycleSolitonNeg`, `Papers.«arxiv-2101.07916».horocycleSolitonPos`,
  `Papers.«arxiv-2101.07916».prop_pex`: explicit horocycle soliton curves for `l > 0`.

## Source correspondence

- `soliton_v2.tex` (`arXiv:2101.07916v2`), Section 3: causal vector
  reduction at L250 and L851-L858, Proposition 3.1 at L252-L324, Proposition 3.2 at L328-L346,
  Remark 3.3 at L348-L359, and Proposition 3.13 at L670-L694.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2101_07916

open TauCeti

public noncomputable section

private lemma lorentzForm_add_left (u v w : Minkowski3) :
    TauCeti.lorentzForm (u + v) w = TauCeti.lorentzForm u w + TauCeti.lorentzForm v w := by simp

private lemma lorentzForm_smul_left (c : ℝ) (u w : Minkowski3) :
    TauCeti.lorentzForm (c • u) w = c * TauCeti.lorentzForm u w := by simp

private lemma lorentzForm_neg_left (u w : Minkowski3) :
    TauCeti.lorentzForm (-u) w = -TauCeti.lorentzForm u w := by simp

/-! ### Lorentz Determinant Multiplicativity, Homeomorphisms, and Orientation-Reversing Action -/

/-- Multiplicativity of `lorentzDet` under composition of linear endomorphisms of `Minkowski3`. -/
theorem lorentzDet_comp (L₁ L₂ : Minkowski3 →ₗ[ℝ] Minkowski3) :
    lorentzDet (L₁.comp L₂) = lorentzDet L₁ * lorentzDet L₂ := by
  let e0 := mkMinkowski3 1 0 0; let e1 := mkMinkowski3 0 1 0; let e2 := mkMinkowski3 0 0 1
  have hmat : toMatrix3 (L₁.comp L₂) = toMatrix3 L₁ * toMatrix3 L₂ := by
    ext i j
    have hdecomp : ∀ u : Minkowski3, u = u.1 • e0 + u.2 0 • e1 + u.2 1 • e2 := fun u ↦ by
      apply minkowski3_ext <;> simp [e0, e1, e2]
    let bj : Minkowski3 := ![e0, e1, e2] j
    have hL : L₁ (L₂ bj) = (L₂ bj).1 • L₁ e0 + (L₂ bj).2 0 • L₁ e1 + (L₂ bj).2 1 • L₁ e2 := by
      conv_lhs => rw [hdecomp (L₂ bj)]
      simp only [map_add, map_smul]
    rw [toMatrix3_def, Matrix.of_apply, LinearMap.comp_apply, Matrix.mul_apply, Fin.sum_univ_three]
    change toFin3 (L₁ (L₂ bj)) i = _; rw [hL]
    fin_cases i <;> (simp [toMatrix3_def, bj, e0, e1, e2]; ring)
  rw [lorentzDet_def, lorentzDet_def, lorentzDet_def, hmat, Matrix.det_mul]

/-- The determinant `lorentzDet` of the identity linear map on `Minkowski3` is `1`. -/
@[simp] theorem lorentzDet_id : lorentzDet (LinearMap.id : Minkowski3 →ₗ[ℝ] Minkowski3) = 1 := by
  have hm : toMatrix3 (LinearMap.id : Minkowski3 →ₗ[ℝ] Minkowski3) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix3_def]
  rw [lorentzDet_def, hm, Matrix.det_one]

/-- Multiplicativity of `lorentzDet` on `TauCeti.Mostow.LorentzGroup 1`. -/
theorem lorentzDet_mul (A B : TauCeti.Mostow.LorentzGroup 1) :
    lorentzDet (A * B).toLinearEquiv.toLinearMap =
      lorentzDet A.toLinearEquiv.toLinearMap * lorentzDet B.toLinearEquiv.toLinearMap := by
  rw [show (A * B).toLinearEquiv.toLinearMap =
    A.toLinearEquiv.toLinearMap.comp B.toLinearEquiv.toLinearMap from LinearMap.ext fun _ ↦ rfl,
    lorentzDet_comp]

/-- The identity element of `TauCeti.Mostow.LorentzGroup 1` has `lorentzDet = 1`. -/
@[simp] theorem lorentzDet_one :
    lorentzDet (1 : TauCeti.Mostow.LorentzGroup 1).toLinearEquiv.toLinearMap = 1 := lorentzDet_id

/-- Inversion in `TauCeti.Mostow.LorentzGroup 1` preserves `lorentzDet` (`±1`). -/
@[simp] theorem lorentzDet_inv (A : TauCeti.Mostow.LorentzGroup 1) :
    lorentzDet A⁻¹.toLinearEquiv.toLinearMap = lorentzDet A.toLinearEquiv.toLinearMap := by
  have hmul := lorentzDet_mul A⁻¹ A
  rw [inv_mul_cancel, lorentzDet_one] at hmul
  rcases sq_eq_one_iff.mp (lorentzDet_sq_eq_one A.map_lorentzForm) with h1 | hm1
  · rw [h1] at hmul ⊢; linarith
  · rw [hm1] at hmul ⊢; linarith

@[simp] theorem hyperboloidMapLorentz_one (p : Hyp2) : hyperboloidMapLorentz 1 p = p :=
  Subtype.ext (by simp)

@[simp] theorem hyperboloidMapLorentz_mul (A B : TauCeti.Mostow.LorentzGroup 1) (p : Hyp2) :
    hyperboloidMapLorentz (A * B) p = hyperboloidMapLorentz A (hyperboloidMapLorentz B p) :=
  Subtype.ext (by simp)

/-- Homeomorphism of `Hyp2` induced by an element `A : TauCeti.Mostow.LorentzGroup 1`. -/
def hyperboloidHomeomorphLorentz (A : TauCeti.Mostow.LorentzGroup 1) : Hyp2 ≃ₜ Hyp2 where
  toFun := hyperboloidMapLorentz A
  invFun := hyperboloidMapLorentz A⁻¹
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)
  continuous_toFun := (hyperboloidMapLorentz A).continuous
  continuous_invFun := (hyperboloidMapLorentz A⁻¹).continuous

lemma hyperboloidHomeomorphLorentz_def (A : TauCeti.Mostow.LorentzGroup 1) (p : Hyp2) :
    hyperboloidHomeomorphLorentz A p = hyperboloidMapLorentz A p := by rfl

@[simp] theorem hyperboloidHomeomorphLorentz_apply (A : TauCeti.Mostow.LorentzGroup 1) (p : Hyp2) :
    hyperboloidHomeomorphLorentz A p = hyperboloidMapLorentz A p := by rfl

@[simp] theorem hyperboloidHomeomorphLorentz_symm (A : TauCeti.Mostow.LorentzGroup 1) :
    (hyperboloidHomeomorphLorentz A).symm = hyperboloidHomeomorphLorentz A⁻¹ := by rfl

/-- Orientation-reversing Lorentz transformations (`lorentzDet = -1`) map arc-length curves to
arc-length curves, preserving `tangentVec` and negating `normalVec` and `geodesicCurv`. -/
theorem IsArcLengthCurve.comp_lorentzGroup_det_neg_one {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (A : TauCeti.Mostow.LorentzGroup 1)
    (hdet : lorentzDet A.toLinearEquiv.toLinearMap = -1) :
    let Y := fun s ↦ hyperboloidMapLorentz A (X s)
    IsArcLengthCurve Y I ∧ (∀ s ∈ I, tangentVec Y s = A (tangentVec X s)) ∧
      (∀ s ∈ I, normalVec Y s = -A (normalVec X s)) ∧
      (∀ s ∈ I, geodesicCurv Y s = -geodesicCurv X s) := by
  have h := hX.comp_lorentzGroup_gen A; dsimp only at h; rw [hdet] at h
  simpa only [neg_one_smul, neg_one_mul] using h

/-- Any isometry `A : TauCeti.Mostow.LorentzGroup 1` (of determinant `1` or `-1`) maps a CSF
soliton curve `X` on `I` to a CSF soliton curve on `I`. -/
theorem IsCSFSoliton.comp_lorentzGroup {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (hsol : IsCSFSoliton X I)
    (A : TauCeti.Mostow.LorentzGroup 1) :
    IsCSFSoliton (fun s ↦ hyperboloidMapLorentz A (X s)) I := by
  have hcomp := hX.comp_lorentzGroup_gen A; dsimp only at hcomp
  obtain ⟨hY_arc, hT, _, hk⟩ := hcomp
  rw [soliton_iff_exists_vec hY_arc]
  obtain ⟨v, hv_ne, hv⟩ := (soliton_iff_exists_vec hX).mp hsol
  let d := lorentzDet A.toLinearEquiv.toLinearMap
  have hd_ne : d ≠ 0 := by
    rcases sq_eq_one_iff.mp (lorentzDet_sq_eq_one A.map_lorentzForm) with h | h <;> linarith
  have hAv_ne : A v ≠ 0 := fun h0 ↦ hv_ne (by simpa using congrArg (fun u ↦ A⁻¹ u) h0)
  refine ⟨d • A v, smul_ne_zero hd_ne hAv_ne, fun s hs ↦ ?_⟩
  rw [hT s hs, map_smul, smul_eq_mul, A.map_lorentzForm, hv s hs, hk s hs]

/-! ### Causal Orbit Classification in `Minkowski3 \ {0}` -/

/-- Indexed invariant causal manifold `H, C, S` (`0 ↦ invariantH`, `1 ↦ invariantC`,
`2 ↦ invariantS`). -/
def invariantSet : Fin 3 → Set (ℝ × ℝ × ℝ) := ![invariantH, invariantC, invariantS]

lemma invariantSet_def : invariantSet = ![invariantH, invariantC, invariantS] := by rfl

@[simp] theorem invariantSet_zero : invariantSet 0 = invariantH := by rfl
@[simp] theorem invariantSet_one : invariantSet 1 = invariantC := by rfl
@[simp] theorem invariantSet_two : invariantSet 2 = invariantS := by rfl

private def lorentzRot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : TauCeti.Mostow.LorentzGroup 1 where
  toLinearEquiv :=
    { toFun := fun v ↦ mkMinkowski3 v.1 (c * v.2 0 + s * v.2 1) (-s * v.2 0 + c * v.2 1)
      invFun := fun v ↦ mkMinkowski3 v.1 (c * v.2 0 - s * v.2 1) (s * v.2 0 + c * v.2 1)
      left_inv := fun v ↦ minkowski3_ext (by simp)
        (by simp only [mkMinkowski3_snd_zero, mkMinkowski3_snd_one]; linear_combination v.2 0 * hcs)
        (by simp only [mkMinkowski3_snd_zero, mkMinkowski3_snd_one]; linear_combination v.2 1 * hcs)
      right_inv := fun v ↦ minkowski3_ext (by simp)
        (by simp only [mkMinkowski3_snd_zero, mkMinkowski3_snd_one]; linear_combination v.2 0 * hcs)
        (by simp only [mkMinkowski3_snd_zero, mkMinkowski3_snd_one]; linear_combination v.2 1 * hcs)
      map_add' := fun u v ↦ minkowski3_ext (by simp) (by simp; ring) (by simp; ring)
      map_smul' := fun r u ↦ minkowski3_ext (by simp) (by simp; ring) (by simp; ring) }
  map_lorentzForm' u v := by
    rw [lorentzForm_minkowski3, lorentzForm_minkowski3]
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    linear_combination (u.2 0 * v.2 0 + u.2 1 * v.2 1) * hcs
  time_pos' := by simp

private lemma lorentzRot_apply (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (v : Minkowski3) :
    lorentzRot c s hcs v = mkMinkowski3 v.1 (c * v.2 0 + s * v.2 1) (-s * v.2 0 + c * v.2 1) := rfl

private lemma lorentzDet_lorentzRot (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    lorentzDet (lorentzRot c s hcs).toLinearEquiv.toLinearMap = 1 := by
  have hm : toMatrix3 (lorentzRot c s hcs).toLinearEquiv.toLinearMap =
      Matrix.of ![![(1 : ℝ), 0, 0], ![0, c, s], ![0, -s, c]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix3_def, lorentzRot_apply]
  rw [lorentzDet_def, hm, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination hcs

private def lorentzBoostAlg (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) (hch : 0 < ch) :
    TauCeti.Mostow.LorentzGroup 1 where
  toLinearEquiv :=
    { toFun := fun v ↦ mkMinkowski3 (ch * v.1 + sh * v.2 0) (sh * v.1 + ch * v.2 0) (v.2 1)
      invFun := fun v ↦ mkMinkowski3 (ch * v.1 - sh * v.2 0) (-sh * v.1 + ch * v.2 0) (v.2 1)
      left_inv := fun v ↦ minkowski3_ext
        (by simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero]; linear_combination v.1 * h)
        (by simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero]; linear_combination v.2 0 * h)
        (by simp)
      right_inv := fun v ↦ minkowski3_ext
        (by simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero]; linear_combination v.1 * h)
        (by simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero]; linear_combination v.2 0 * h)
        (by simp)
      map_add' := fun u v ↦ minkowski3_ext (by simp; ring) (by simp; ring) (by simp)
      map_smul' := fun r u ↦ minkowski3_ext (by simp; ring) (by simp; ring) (by simp) }
  map_lorentzForm' u v := by
    rw [lorentzForm_minkowski3, lorentzForm_minkowski3]
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one]
    linear_combination (u.2 0 * v.2 0 - u.1 * v.1) * h
  time_pos' := by
    change 0 < ch * 1 + sh * (0 : EuclideanSpace ℝ (Fin 2)) 0
    simpa using hch

private lemma lorentzBoostAlg_apply (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) (hch : 0 < ch)
    (v : Minkowski3) :
    lorentzBoostAlg ch sh h hch v =
      mkMinkowski3 (ch * v.1 + sh * v.2 0) (sh * v.1 + ch * v.2 0) (v.2 1) := rfl

private lemma lorentzDet_lorentzBoostAlg (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) (hch : 0 < ch) :
    lorentzDet (lorentzBoostAlg ch sh h hch).toLinearEquiv.toLinearMap = 1 := by
  have hm : toMatrix3 (lorentzBoostAlg ch sh h hch).toLinearEquiv.toLinearMap =
      Matrix.of ![![ch, sh, 0], ![sh, ch, 0], ![(0 : ℝ), 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix3_def, lorentzBoostAlg_apply]
  rw [lorentzDet_def, hm, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination h

private lemma exists_lorentzRot_snd_one_zero (v : Minkowski3) :
    ∃ R : TauCeti.Mostow.LorentzGroup 1,
      lorentzDet R.toLinearEquiv.toLinearMap = 1 ∧
      R v = mkMinkowski3 v.1 (Real.sqrt ((v.2 0) ^ 2 + (v.2 1) ^ 2)) 0 := by
  let r := Real.sqrt ((v.2 0) ^ 2 + (v.2 1) ^ 2)
  have hrsq : r ^ 2 = (v.2 0) ^ 2 + (v.2 1) ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr : r = 0
  · have hv0 : v.2 0 = 0 := by nlinarith [hrsq, sq_nonneg (v.2 0), sq_nonneg (v.2 1)]
    have hv1 : v.2 1 = 0 := by nlinarith [hrsq, sq_nonneg (v.2 0), sq_nonneg (v.2 1)]
    exact ⟨1, lorentzDet_one, minkowski3_ext (by simp) (by simp [hv0, hv1]) (by simp [hv0, hv1])⟩
  · have hcs : (v.2 0 / r) ^ 2 + (v.2 1 / r) ^ 2 = 1 := by field_simp [hr]; linarith [hrsq]
    refine ⟨lorentzRot (v.2 0 / r) (v.2 1 / r) hcs, lorentzDet_lorentzRot _ _ hcs, ?_⟩
    rw [lorentzRot_apply]
    exact minkowski3_ext (by simp)
      (by simp only [mkMinkowski3_snd_zero]; field_simp [hr]; linarith [hrsq])
      (by simp only [mkMinkowski3_snd_one]; field_simp [hr]; ring)

private lemma exists_det_one_timelike_past {v : Minkowski3}
    (hq : TauCeti.lorentzForm v v < 0) (hv0 : v.1 < 0) :
    let a := Real.sqrt (-TauCeti.lorentzForm v v)
    ∃ A : TauCeti.Mostow.LorentzGroup 1,
      lorentzDet A.toLinearEquiv.toLinearMap = 1 ∧ A v = a • canonVec1 := by
  intro a
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hq)
  have hasq : a ^ 2 = -TauCeti.lorentzForm v v := Real.sq_sqrt (neg_nonneg.mpr hq.le)
  obtain ⟨R, hR_det, hRv⟩ := exists_lorentzRot_snd_one_zero v
  let r := Real.sqrt ((v.2 0) ^ 2 + (v.2 1) ^ 2)
  have hrsq : r ^ 2 = (v.2 0) ^ 2 + (v.2 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hrel : v.1 ^ 2 - r ^ 2 = a ^ 2 := by rw [hasq, lorentzForm_minkowski3, hrsq]; ring
  have hch_pos : 0 < -v.1 / a := div_pos (neg_pos.mpr hv0) ha_pos
  have hboost : (-v.1 / a) ^ 2 - (r / a) ^ 2 = 1 := by field_simp [ha_pos.ne']; linarith [hrel]
  let B := lorentzBoostAlg (-v.1 / a) (r / a) hboost hch_pos
  refine ⟨B * R, by rw [lorentzDet_mul, lorentzDet_lorentzBoostAlg, hR_det, mul_one], ?_⟩
  change B (R v) = _; rw [hRv, lorentzBoostAlg_apply, canonVec1_def]
  exact minkowski3_ext
    (by simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_smul, mul_neg, mul_one]
        field_simp [ha_pos.ne']; linarith [hrel])
    (by simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_smul, mul_zero]
        field_simp [ha_pos.ne']; ring)
    (by simp)

private lemma exists_det_one_lightlike_past {v : Minkowski3}
    (hq : TauCeti.lorentzForm v v = 0) (hv0 : v.1 < 0) :
    ∃ A : TauCeti.Mostow.LorentzGroup 1,
      lorentzDet A.toLinearEquiv.toLinearMap = 1 ∧ A v = canonVec2 := by
  obtain ⟨R, hR_det, hRv⟩ := exists_lorentzRot_snd_one_zero v
  let α := -v.1
  have hα_pos : 0 < α := neg_pos.mpr hv0
  let r := Real.sqrt ((v.2 0) ^ 2 + (v.2 1) ^ 2)
  have hrsq : r ^ 2 = α ^ 2 := by
    have h1 : r ^ 2 = (v.2 0) ^ 2 + (v.2 1) ^ 2 := Real.sq_sqrt (by positivity)
    rw [lorentzForm_minkowski3] at hq; dsimp [α]; linarith
  have hr_eq : r = α := by nlinarith [Real.sqrt_nonneg ((v.2 0) ^ 2 + (v.2 1) ^ 2), hrsq, hα_pos]
  let ch := (α + α⁻¹) / 2
  let sh := (α - α⁻¹) / 2
  have hch_pos : 0 < ch := by dsimp [ch]; positivity
  have hboost : ch ^ 2 - sh ^ 2 = 1 := by dsimp [ch, sh]; field_simp [hα_pos.ne']; ring
  let B := lorentzBoostAlg ch sh hboost hch_pos
  refine ⟨B * R, by rw [lorentzDet_mul, lorentzDet_lorentzBoostAlg, hR_det, mul_one], ?_⟩
  change B (R v) = _
  rw [hRv, show Real.sqrt ((v.2 0) ^ 2 + (v.2 1) ^ 2) = α from hr_eq,
    lorentzBoostAlg_apply, canonVec2_def]
  have hv0_ne : v.1 ≠ 0 := hv0.ne
  exact minkowski3_ext
    (by simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero]; dsimp [ch, sh, α]
        field_simp [hv0_ne]; ring)
    (by simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero]; dsimp [ch, sh, α]
        field_simp [hv0_ne]; ring)
    (by simp)

private lemma exists_det_one_spacelike {v : Minkowski3} (hq : 0 < TauCeti.lorentzForm v v) :
    let a := Real.sqrt (TauCeti.lorentzForm v v)
    ∃ A : TauCeti.Mostow.LorentzGroup 1,
      lorentzDet A.toLinearEquiv.toLinearMap = 1 ∧ A v = a • canonVec3 := by
  intro a
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hq
  have hasq : a ^ 2 = TauCeti.lorentzForm v v := Real.sq_sqrt hq.le
  obtain ⟨R₁, hR₁_det, hR₁v⟩ := exists_lorentzRot_snd_one_zero v
  let r := Real.sqrt ((v.2 0) ^ 2 + (v.2 1) ^ 2)
  have hrsq : r ^ 2 = (v.2 0) ^ 2 + (v.2 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hrel : r ^ 2 - v.1 ^ 2 = a ^ 2 := by rw [hasq, lorentzForm_minkowski3, hrsq]; ring
  have hr_pos : 0 < r := by
    have hr2_pos : 0 < r ^ 2 := by nlinarith [hrel, ha_pos, sq_nonneg v.1]
    nlinarith [Real.sqrt_nonneg ((v.2 0) ^ 2 + (v.2 1) ^ 2)]
  have hch_pos : 0 < r / a := div_pos hr_pos ha_pos
  have hboost : (r / a) ^ 2 - (-v.1 / a) ^ 2 = 1 := by field_simp [ha_pos.ne']; linarith [hrel]
  let B := lorentzBoostAlg (r / a) (-v.1 / a) hboost hch_pos
  let R₂ := lorentzRot 0 (-1) (by norm_num)
  refine ⟨R₂ * (B * R₁),
    by rw [lorentzDet_mul, lorentzDet_mul, lorentzDet_lorentzRot, lorentzDet_lorentzBoostAlg,
        hR₁_det, mul_one, mul_one], ?_⟩
  change R₂ (B (R₁ v)) = _; rw [hR₁v, lorentzBoostAlg_apply, lorentzRot_apply, canonVec3_def]
  exact minkowski3_ext
    (by simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_smul, mul_zero]
        field_simp [ha_pos.ne']; ring)
    (by simp)
    (by simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one,
          mkMinkowski3_smul, mul_one]; field_simp [ha_pos.ne']; linarith [hrel])

/-- **Causal Orbit Classification**: for every nonzero vector `v ∈ Minkowski3 \ {0}`, there exist an
orthochronous Lorentz transformation `A : TauCeti.Mostow.LorentzGroup 1`, a positive scale `a > 0`,
and an index `i : Fin 3` such that `(lorentzDet A) • (A v) = a • canonVec i`. -/
theorem exists_lorentzGroup_canonVec_of_ne_zero {v : Minkowski3} (hv : v ≠ 0) :
    ∃ (A : TauCeti.Mostow.LorentzGroup 1) (a : ℝ) (i : Fin 3),
      0 < a ∧ (lorentzDet A.toLinearEquiv.toLinearMap) • (A v) = a • canonVec i := by
  have hfn : TauCeti.lorentzForm (-v) (-v) = TauCeti.lorentzForm v v := by
    rw [lorentzForm_neg_left, map_neg, neg_neg]
  rcases lt_trichotomy (TauCeti.lorentzForm v v) 0 with hq_neg | hq_zero | hq_pos
  · have hv0_ne : v.1 ≠ 0 := fun h0 ↦ by
      rw [lorentzForm_minkowski3, h0] at hq_neg
      nlinarith [sq_nonneg (v.2 0), sq_nonneg (v.2 1)]
    let a := Real.sqrt (-TauCeti.lorentzForm v v)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (neg_pos.mpr hq_neg)
    rcases lt_or_gt_of_ne hv0_ne with hv0_lt | hv0_gt
    · obtain ⟨A, hdet, hAv⟩ := exists_det_one_timelike_past hq_neg hv0_lt
      exact ⟨A, a, 0, ha_pos, by rw [hdet, one_smul, canonVec_zero]; exact hAv⟩
    · obtain ⟨A₀, hdet₀, hA₀⟩ :=
        exists_det_one_timelike_past (hfn ▸ hq_neg) (show (-v).1 < 0 by simpa using hv0_gt)
      rw [show Real.sqrt (-TauCeti.lorentzForm (-v) (-v)) = a by rw [hfn]] at hA₀
      refine ⟨reflectSnd1 * A₀, a, 0, ha_pos, ?_⟩
      rw [lorentzDet_mul, lorentzDet_reflectSnd1, hdet₀, mul_one, canonVec_zero]
      have hA₀v : A₀ v = -(a • canonVec1) :=
        neg_eq_iff_eq_neg.mp ((A₀.toLinearEquiv.map_neg v).symm.trans hA₀)
      change (-1 : ℝ) • reflectSnd1 (A₀ v) = a • canonVec1
      rw [hA₀v, canonVec1_def]; apply minkowski3_ext <;> simp [reflectSnd1_apply]
  · have hv0_ne : v.1 ≠ 0 := fun h0 ↦ by
      rw [lorentzForm_minkowski3, h0] at hq_zero
      exact hv (minkowski3_ext h0
        (by simp; nlinarith [sq_nonneg (v.2 0), sq_nonneg (v.2 1)])
        (by simp; nlinarith [sq_nonneg (v.2 0), sq_nonneg (v.2 1)]))
    rcases lt_or_gt_of_ne hv0_ne with hv0_lt | hv0_gt
    · obtain ⟨A, hdet, hAv⟩ := exists_det_one_lightlike_past hq_zero hv0_lt
      exact ⟨A, 1, 1, zero_lt_one, by rw [hdet, one_smul, one_smul, canonVec_one]; exact hAv⟩
    · obtain ⟨A₀, hdet₀, hA₀⟩ :=
        exists_det_one_lightlike_past (hfn.trans hq_zero) (show (-v).1 < 0 by simpa using hv0_gt)
      refine ⟨reflectSnd1 * A₀, 1, 1, zero_lt_one, ?_⟩
      rw [lorentzDet_mul, lorentzDet_reflectSnd1, hdet₀, mul_one, one_smul, canonVec_one]
      have hA₀v : A₀ v = -canonVec2 :=
        neg_eq_iff_eq_neg.mp ((A₀.toLinearEquiv.map_neg v).symm.trans hA₀)
      change (-1 : ℝ) • reflectSnd1 (A₀ v) = canonVec2
      rw [hA₀v, canonVec2_def]; apply minkowski3_ext <;> simp [reflectSnd1_apply]
  · obtain ⟨A, hdet, hAv⟩ := exists_det_one_spacelike hq_pos
    exact ⟨A, Real.sqrt (TauCeti.lorentzForm v v), 2, Real.sqrt_pos.mpr hq_pos,
      by rw [hdet, one_smul, canonVec_two]; exact hAv⟩

/-- Special orthochronous (`lorentzDet = 1`) orbit normalization on `invariantSet i`: for any
`p = (α₀, τ₀, η₀) ∈ invariantSet i`, there exists `A : TauCeti.Mostow.LorentzGroup 1` with
`lorentzDet A = 1` mapping `(-α₀, τ₀, η₀)` to `canonVec i`. -/
theorem exists_lorentzGroup_det_one_canonVec_of_mem_invariantSet
    {i : Fin 3} {p : ℝ × ℝ × ℝ} (hp : p ∈ invariantSet i) :
    ∃ A : TauCeti.Mostow.LorentzGroup 1,
      lorentzDet A.toLinearEquiv.toLinearMap = 1 ∧
      A (mkMinkowski3 (-p.1) p.2.1 p.2.2) = canonVec i := by
  let w := mkMinkowski3 (-p.1) p.2.1 p.2.2
  have hw_quad : TauCeti.lorentzForm w w = -p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
    dsimp [w]; rw [lorentzForm_mkMinkowski3]; ring
  fin_cases i
  · change p ∈ invariantSet 0 at hp
    change ∃ A : TauCeti.Mostow.LorentzGroup 1,
      lorentzDet A.toLinearEquiv.toLinearMap = 1 ∧ A w = canonVec 0
    rw [invariantSet_zero, mem_invariantH_iff] at hp; rw [canonVec_zero]
    obtain ⟨A, hdet, hAw⟩ := exists_det_one_timelike_past
      (by linarith [hw_quad, hp.1]) (show w.1 < 0 by simp [w, hp.2])
    rw [show Real.sqrt (-TauCeti.lorentzForm w w) = 1 by rw [hw_quad, hp.1]; norm_num,
      one_smul] at hAw
    exact ⟨A, hdet, hAw⟩
  · change p ∈ invariantSet 1 at hp
    change ∃ A : TauCeti.Mostow.LorentzGroup 1,
      lorentzDet A.toLinearEquiv.toLinearMap = 1 ∧ A w = canonVec 1
    rw [invariantSet_one, mem_invariantC_iff] at hp; rw [canonVec_one]
    exact exists_det_one_lightlike_past (by linarith [hw_quad, hp.2.1])
      (show w.1 < 0 by simp [w, hp.2.2])
  · change p ∈ invariantSet 2 at hp
    change ∃ A : TauCeti.Mostow.LorentzGroup 1,
      lorentzDet A.toLinearEquiv.toLinearMap = 1 ∧ A w = canonVec 2
    rw [invariantSet_two, mem_invariantS_iff] at hp; rw [canonVec_two]
    obtain ⟨A, hdet, hAw⟩ := exists_det_one_spacelike (by linarith [hw_quad, hp])
    rw [show Real.sqrt (TauCeti.lorentzForm w w) = 1 by rw [hw_quad, hp]; norm_num,
      one_smul] at hAw
    exact ⟨A, hdet, hAw⟩

/-! ### Frenet Frame Projection Curve and Remark `ob1` -/

/-- Projection curve `ψ(s) = (⟨X(s), e⟩_L, ⟨T(s), e⟩_L, ⟨N(s), e⟩_L)` of the Frenet frame of `X`
along a constant vector `e ∈ Minkowski3`. -/
def frameProjCurve (X : ℝ → Hyp2) (e : Minkowski3) (s : ℝ) : ℝ × ℝ × ℝ :=
  (TauCeti.lorentzForm (X s : Minkowski3) e,
    TauCeti.lorentzForm (tangentVec X s) e,
    TauCeti.lorentzForm (normalVec X s) e)

lemma frameProjCurve_def (X : ℝ → Hyp2) (e : Minkowski3) (s : ℝ) :
    frameProjCurve X e s =
      (TauCeti.lorentzForm (X s : Minkowski3) e, TauCeti.lorentzForm (tangentVec X s) e,
        TauCeti.lorentzForm (normalVec X s) e) := by rfl

@[simp] theorem frameProjCurve_fst (X : ℝ → Hyp2) (e : Minkowski3) (s : ℝ) :
    (frameProjCurve X e s).1 = TauCeti.lorentzForm (X s : Minkowski3) e := by rfl

@[simp] theorem frameProjCurve_snd_fst (X : ℝ → Hyp2) (e : Minkowski3) (s : ℝ) :
    (frameProjCurve X e s).2.1 = TauCeti.lorentzForm (tangentVec X s) e := by rfl

@[simp] theorem frameProjCurve_snd_snd (X : ℝ → Hyp2) (e : Minkowski3) (s : ℝ) :
    (frameProjCurve X e s).2.2 = TauCeti.lorentzForm (normalVec X s) e := by rfl

/-- Every point `p ∈ Hyp2` has first coordinate `(p : Minkowski3).1 ≥ 1`. -/
theorem hyp2_fst_ge_one (p : Hyp2) : 1 ≤ (p : Minkowski3).1 := by
  have hp_pos : 0 < (p : Minkowski3).1 := (TauCeti.mem_hyperboloid.mp p.2).1
  have hform := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p
  rw [lorentzForm_minkowski3] at hform
  nlinarith [hp_pos, sq_nonneg ((p : Minkowski3).2 0), sq_nonneg ((p : Minkowski3).2 1)]

/-- Height function formula and positivity on `Hyp2` for `canonVec1 = (-1, 0, 0)`:
`⟨p, e₁⟩_L = p₁ > 0` for every `p ∈ Hyp2`. -/
theorem lorentzForm_hyp2_canonVec1 (p : Hyp2) :
    TauCeti.lorentzForm (p : Minkowski3) canonVec1 = (p : Minkowski3).1 ∧
      0 < TauCeti.lorentzForm (p : Minkowski3) canonVec1 := by
  have heq : TauCeti.lorentzForm (p : Minkowski3) canonVec1 = (p : Minkowski3).1 := by
    rw [lorentzForm_minkowski3]; simp
  exact ⟨heq, heq ▸ lt_of_lt_of_le zero_lt_one (hyp2_fst_ge_one p)⟩

/-- Height function formula and positivity on `Hyp2` for `canonVec2 = (-1, 1, 0)`:
`⟨p, e₂⟩_L = p₁ + p₂ > 0` for every `p ∈ Hyp2`. -/
theorem lorentzForm_hyp2_canonVec2 (p : Hyp2) :
    TauCeti.lorentzForm (p : Minkowski3) canonVec2 = (p : Minkowski3).1 + (p : Minkowski3).2 0 ∧
      0 < TauCeti.lorentzForm (p : Minkowski3) canonVec2 := by
  have heq : TauCeti.lorentzForm (p : Minkowski3) canonVec2 =
      (p : Minkowski3).1 + (p : Minkowski3).2 0 := by rw [lorentzForm_minkowski3]; simp
  have hp1 : 0 < (p : Minkowski3).1 := (TauCeti.mem_hyperboloid.mp p.2).1
  have hform := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p
  rw [lorentzForm_minkowski3] at hform
  exact ⟨heq, heq ▸ by nlinarith [hp1, sq_nonneg ((p : Minkowski3).2 1)]⟩

/-- Height function formula on `Hyp2` for `canonVec3 = (0, 0, 1)`: `⟨p, e₃⟩_L = p₃`. -/
theorem lorentzForm_hyp2_canonVec3 (p : Hyp2) :
    TauCeti.lorentzForm (p : Minkowski3) canonVec3 = (p : Minkowski3).2 1 := by
  rw [lorentzForm_minkowski3]; simp

/-! ### Proposition `p1`: Equivalence with the Soliton ODE System -/

/-- Every canonical vector `canonVec i` (`i : Fin 3`) is nonzero. -/
theorem canonVec_ne_zero (i : Fin 3) : canonVec i ≠ 0 := by
  fin_cases i
  · intro h; have := congrArg Prod.fst h; simp at this
  · intro h; have := congrArg Prod.fst h; simp at this
  · intro h; have := congrArg (fun u : Minkowski3 ↦ u.2 1) h; simp at this

/-- Decomposition of any vector `e ∈ Minkowski3` in the Frenet frame `(X s, T s, N s)` (`s ∈ I`). -/
theorem decompose_vec_along_curve {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) (e : Minkowski3) :
    e = -(frameProjCurve X e s).1 • (X s : Minkowski3) +
      (frameProjCurve X e s).2.1 • tangentVec X s +
      (frameProjCurve X e s).2.2 • normalVec X s := by
  have hdec := decompose_lorentz_frame
    (TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one (X s))
    (hX.lorentzForm_tangentVec_self hs) (hX.lorentzForm_self_tangentVec hs) e
  rwa [← normalVec_def, TauCeti.lorentzForm_comm e (X s : Minkowski3),
    TauCeti.lorentzForm_comm e (tangentVec X s),
    TauCeti.lorentzForm_comm e (normalVec X s)] at hdec

/-- Lorentz norm identity `-\alpha(s)^2 + \tau(s)^2 + \eta(s)^2 = \langle e, e \rangle_L` along any
arc-length curve `X` on `I`. -/
theorem frameProjCurve_quad_eq {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) (e : Minkowski3) :
    -(frameProjCurve X e s).1 ^ 2 + (frameProjCurve X e s).2.1 ^ 2 +
      (frameProjCurve X e s).2.2 ^ 2 = TauCeti.lorentzForm e e := by
  have he := decompose_vec_along_curve hX hs e
  have hpair : TauCeti.lorentzForm
      (-(frameProjCurve X e s).1 • (X s : Minkowski3) +
        (frameProjCurve X e s).2.1 • tangentVec X s +
        (frameProjCurve X e s).2.2 • normalVec X s) e = TauCeti.lorentzForm e e := by rw [← he]
  rw [← hpair, lorentzForm_add_left, lorentzForm_add_left,
    lorentzForm_smul_left, lorentzForm_smul_left, lorentzForm_smul_left,
    frameProjCurve_fst, frameProjCurve_snd_fst, frameProjCurve_snd_snd]
  ring

/-- Along any arc-length curve `X` on `I`, `frameProjCurve X (canonVec i) s ∈ invariantSet i` for
every `s ∈ I`. -/
theorem frameProjCurve_canonVec_mem_invariantSet {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) (i : Fin 3) :
    frameProjCurve X (canonVec i) s ∈ invariantSet i := by
  have hquad := (frameProjCurve_quad_eq hX hs (canonVec i)).trans (lorentzForm_canonVec_self i)
  fin_cases i
  · change frameProjCurve X (canonVec 0) s ∈ invariantSet 0
    rw [invariantSet_zero, mem_invariantH_iff, frameProjCurve_fst, canonVec_zero]
    exact ⟨by simpa using hquad, (lorentzForm_hyp2_canonVec1 (X s)).2⟩
  · change frameProjCurve X (canonVec 1) s ∈ invariantSet 1
    rw [invariantSet_one, mem_invariantC_iff]
    have hpos : 0 < (frameProjCurve X (canonVec 1) s).1 := by
      rw [frameProjCurve_fst, canonVec_one]; exact (lorentzForm_hyp2_canonVec2 (X s)).2
    refine ⟨fun h0 ↦ ?_, by simpa using hquad, hpos⟩
    linarith [congrArg Prod.fst h0, show (0 : ℝ × ℝ × ℝ).1 = 0 from rfl]
  · change frameProjCurve X (canonVec 2) s ∈ invariantSet 2
    rw [invariantSet_two, mem_invariantS_iff]; simpa using hquad

/-- Initial projection `frameProjCurve X (canonVec 0) 0` lies in `invariantH`. -/
theorem frameProjCurve_canonVec0_zero_mem_invariantH {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (h0I : (0 : ℝ) ∈ I) :
    frameProjCurve X (canonVec 0) 0 ∈ invariantH :=
  frameProjCurve_canonVec_mem_invariantSet hX h0I 0

/-- Initial projection `frameProjCurve X (canonVec 1) 0` lies in `invariantC`. -/
theorem frameProjCurve_canonVec1_zero_mem_invariantC {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (h0I : (0 : ℝ) ∈ I) :
    frameProjCurve X (canonVec 1) 0 ∈ invariantC :=
  frameProjCurve_canonVec_mem_invariantSet hX h0I 1

/-- Initial projection `frameProjCurve X (canonVec 2) 0` lies in `invariantS`. -/
theorem frameProjCurve_canonVec2_zero_mem_invariantS {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (h0I : (0 : ℝ) ∈ I) :
    frameProjCurve X (canonVec 2) 0 ∈ invariantS :=
  frameProjCurve_canonVec_mem_invariantSet hX h0I 2

/-- Frenet projection differential system along an arc-length curve `X` on `I`:
`\alpha'(s) = \tau(s)`, `\tau'(s) = k(s) \eta(s) + \alpha(s)`, `\eta'(s) = -k(s) \tau(s)`. -/
theorem hasDerivAt_frameProjCurve {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) {s : ℝ} (hs : s ∈ I) (e : Minkowski3) :
    HasDerivAt (frameProjCurve X e)
      ((frameProjCurve X e s).2.1,
        geodesicCurv X s * (frameProjCurve X e s).2.2 + (frameProjCurve X e s).1,
        -geodesicCurv X s * (frameProjCurve X e s).2.1) s := by
  rw [hasDerivAt_prod3_iff]
  refine ⟨by simpa [frameProjCurve_def] using
      hasDerivAt_lorentzForm (hX.hasDerivAt_val hs) (hasDerivAt_const s e),
    (hasDerivAt_lorentzForm (hX.hasDerivAt_tangentVec hs) (hasDerivAt_const s e)).congr_deriv
      (by rw [frenet_tangent_deriv hX hs, lorentzForm_add_left, lorentzForm_smul_left]
          simp [frameProjCurve_def]),
    (hasDerivAt_lorentzForm (frenet_normal_deriv hX hs) (hasDerivAt_const s e)).congr_deriv
      (by rw [neg_smul, lorentzForm_neg_left, lorentzForm_smul_left]; simp [frameProjCurve_def])⟩

/-- Characterization of `geodesicCurv X s = a * τ_i(s)` along an arc-length curve `X` on `I` via
the autonomous ODE system `solitonODE a` and initial Lorentz norm condition. -/
theorem prop_p1_iff {X : ℝ → Hyp2} {I : Set ℝ} (hX : IsArcLengthCurve X I)
    (h0I : (0 : ℝ) ∈ I) (a : ℝ) (i : Fin 3) :
    let ψ := frameProjCurve X (canonVec i)
    (∀ s ∈ I, geodesicCurv X s = a * (ψ s).2.1) ↔
      (IsSolitonODESol a ψ I ∧
        -(ψ 0).1 ^ 2 + (ψ 0).2.1 ^ 2 + (ψ 0).2.2 ^ 2 = ![(-1 : ℝ), 0, 1] i) := by
  intro ψ; constructor
  · intro hk
    refine ⟨?_, (frameProjCurve_quad_eq hX h0I (canonVec i)).trans (lorentzForm_canonVec_self i)⟩
    rw [isSolitonODESol_def]; refine ⟨hX.isOpen, hX.convex, h0I, fun s hs ↦ ?_⟩
    refine (hasDerivAt_frameProjCurve hX hs (canonVec i)).congr_deriv ?_
    change ((ψ s).2.1, geodesicCurv X s * (ψ s).2.2 + (ψ s).1, -geodesicCurv X s * (ψ s).2.1) =
      solitonODE a (ψ s)
    rw [hk s hs, solitonODE_def]; ext <;> simp; ring
  · rintro ⟨hψ, -⟩ s₀ hs₀; by_contra hne
    let g : ℝ → ℝ := fun r ↦ geodesicCurv X r - a * (ψ r).2.1
    have hg_cont : ContinuousOn g I := hX.continuousOn_geodesicCurv.sub
      (continuousOn_const.mul
        ((continuous_fst.comp continuous_snd).comp_continuousOn hψ.continuousOn))
    have hev_ne : ∀ᶠ r in 𝓝 s₀, r ∈ I ∧ g r ≠ 0 := Filter.eventually_and.mpr
      ⟨hX.isOpen.mem_nhds hs₀, ((hg_cont s₀ hs₀).continuousAt
        (hX.isOpen.mem_nhds hs₀)).eventually_ne (sub_ne_zero.mpr hne)⟩
    have hrel : ∀ r ∈ I, g r * (ψ r).2.2 = 0 ∧ g r * (ψ r).2.1 = 0 := fun r hr ↦ by
      have heq := (hasDerivAt_frameProjCurve hX hr (canonVec i)).unique (hψ.hasDerivAt hr)
      change ((ψ r).2.1, geodesicCurv X r * (ψ r).2.2 + (ψ r).1,
        -geodesicCurv X r * (ψ r).2.1) = solitonODE a (ψ r) at heq
      have h2 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) heq
      have h3 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) heq
      rw [solitonODE_snd_fst] at h2; rw [solitonODE_snd_snd] at h3; dsimp only [g]
      exact ⟨by linear_combination h2, by linear_combination -h3⟩
    have hτ_ev : (fun r ↦ (ψ r).2.1) =ᶠ[𝓝 s₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev_ne] with r ⟨hrI, hgr⟩
      exact (mul_eq_zero.mp (hrel r hrI).2).resolve_left hgr
    have hτ0 : (ψ s₀).2.1 = 0 := hτ_ev.self_of_nhds
    have hη0 : (ψ s₀).2.2 = 0 := (mul_eq_zero.mp (hrel s₀ hs₀).1).resolve_left (sub_ne_zero.mpr hne)
    have hα_eq := (hψ.hasDerivAt_tau hs₀).unique
      ((hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq hτ_ev)
    rw [hτ0, hη0] at hα_eq
    have hα0 : (ψ s₀).1 = 0 := by linarith
    have hdec := decompose_vec_along_curve hX hs₀ (canonVec i)
    change canonVec i = -(ψ s₀).1 • (X s₀ : Minkowski3) + (ψ s₀).2.1 • tangentVec X s₀ +
      (ψ s₀).2.2 • normalVec X s₀ at hdec
    rw [hα0, hτ0, hη0] at hdec; simp only [neg_zero, zero_smul, add_zero] at hdec
    exact canonVec_ne_zero i hdec

/-- Under `geodesicCurv X s = a * τ_i(s)` with `0 < a`, the quadratic invariant holds on `I` and
`η_i(s)` is antitone on `I`. -/
theorem prop_p1_quad_and_antitone {X : ℝ → Hyp2} {I : Set ℝ} (hX : IsArcLengthCurve X I)
    (h0I : (0 : ℝ) ∈ I) {a : ℝ} (ha : 0 < a) (i : Fin 3)
    (hk : ∀ s ∈ I, geodesicCurv X s = a * (frameProjCurve X (canonVec i) s).2.1) :
    let ψ := frameProjCurve X (canonVec i)
    (∀ s ∈ I, -(ψ s).1 ^ 2 + (ψ s).2.1 ^ 2 + (ψ s).2.2 ^ 2 = ![(-1 : ℝ), 0, 1] i) ∧
      AntitoneOn (fun s ↦ (ψ s).2.2) I := by
  intro ψ; obtain ⟨hψ, hq0⟩ := (prop_p1_iff hX h0I a i).mp hk
  exact ⟨fun s hs ↦ (hψ.quad_invariant hs).trans hq0, hψ.eta_antitoneOn ha.le⟩

/-- **Proposition `p1`**: for `0 < a`, `geodesicCurv X s = a * τ_i(s)` on `I` is equivalent to
`solitonODE a` with initial Lorentz norm `![(-1 : ℝ), 0, 1] i`, and implies conservation of the
quadratic form and monotonicity (`AntitoneOn`) of `η_i` on `I`. -/
theorem prop_p1 {X : ℝ → Hyp2} {I : Set ℝ} (hX : IsArcLengthCurve X I)
    (h0I : (0 : ℝ) ∈ I) {a : ℝ} (ha : 0 < a) (i : Fin 3) :
    let ψ := frameProjCurve X (canonVec i)
    ((∀ s ∈ I, geodesicCurv X s = a * (ψ s).2.1) ↔
      (IsSolitonODESol a ψ I ∧
        -(ψ 0).1 ^ 2 + (ψ 0).2.1 ^ 2 + (ψ 0).2.2 ^ 2 = ![(-1 : ℝ), 0, 1] i)) ∧
    ((∀ s ∈ I, geodesicCurv X s = a * (ψ s).2.1) →
      (∀ s ∈ I, -(ψ s).1 ^ 2 + (ψ s).2.1 ^ 2 + (ψ s).2.2 ^ 2 = ![(-1 : ℝ), 0, 1] i) ∧
        AntitoneOn (fun s ↦ (ψ s).2.2) I) :=
  ⟨prop_p1_iff hX h0I a i, prop_p1_quad_and_antitone hX h0I ha i⟩

/-! ### Proposition `p2`: Frenet Reconstruction, Congruence, and Erratum Counterexamples -/

private lemma exp_gronwall_nonneg {J : Set ℝ} (hJc : Convex ℝ J) (h0J : (0 : ℝ) ∈ J)
    {W W' : ℝ → ℝ} {M : ℝ} (hWd : ∀ r ∈ J, HasDerivAt W (W' r) r)
    (hup : ∀ r ∈ J, W' r ≤ M * W r) {s : ℝ} (hs : s ∈ J) (h0s : 0 ≤ s) :
    W s ≤ W 0 * Real.exp (M * s) := by
  let F : ℝ → ℝ := fun r ↦ W r * Real.exp (-M * r)
  have hsub : Icc 0 s ⊆ J := (convex_iff_ordConnected.mp hJc).out h0J hs
  have hFd : ∀ r ∈ Icc 0 s, HasDerivAt F ((W' r - M * W r) * Real.exp (-M * r)) r := fun r hr ↦ by
    have hexp : HasDerivAt (fun q ↦ Real.exp (-M * q)) (-M * Real.exp (-M * r)) r := by
      simpa [mul_comm] using ((hasDerivAt_id' r).const_mul (-M)).exp
    exact ((hWd r (hsub hr)).mul hexp).congr_deriv (by ring)
  have hanti : AntitoneOn F (Icc 0 s) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
      (fun r hr ↦ (hFd r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hFd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hFd r (interior_subset hr)).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg
          (by linarith [hup r (hsub (interior_subset hr))]) (Real.exp_pos _).le)
  have hmul := mul_le_mul_of_nonneg_right (hanti ⟨le_rfl, h0s⟩ ⟨h0s, le_rfl⟩ h0s)
    (Real.exp_pos (M * s)).le
  dsimp [F] at hmul
  rwa [mul_assoc, ← Real.exp_add, show -M * s + M * s = 0 by ring, Real.exp_zero, mul_one,
    mul_zero, Real.exp_zero, mul_one] at hmul

private lemma exp_gronwall_abs {J : Set ℝ} (hJc : Convex ℝ J) (h0J : (0 : ℝ) ∈ J)
    {W W' : ℝ → ℝ} {M : ℝ} (hWd : ∀ r ∈ J, HasDerivAt W (W' r) r)
    (hup : ∀ r ∈ J, W' r ≤ M * W r) (hlo : ∀ r ∈ J, -M * W r ≤ W' r)
    {s : ℝ} (hs : s ∈ J) :
    W s ≤ W 0 * Real.exp (M * |s|) := by
  rcases le_total 0 s with h0s | hs0
  · rw [abs_of_nonneg h0s]; exact exp_gronwall_nonneg hJc h0J hWd hup hs h0s
  · rw [abs_of_nonpos hs0]
    have h := exp_gronwall_nonneg (J := Neg.neg ⁻¹' J) hJc.neg (by simpa using h0J)
      (W := fun r ↦ W (-r)) (W' := fun r ↦ -W' (-r)) (M := M)
      (fun r hr ↦ ((hWd (-r) hr).scomp r (hasDerivAt_id' r).neg).congr_deriv (by simp))
      (fun r hr ↦ by linarith [hlo (-r) hr])
      (s := -s) (show - -s ∈ J by simpa using hs) (neg_nonneg.mpr hs0)
    simpa using h

private lemma pos_of_continuousOn_ne_zero {I : Set ℝ} (hIc : Convex ℝ I) (h0I : (0 : ℝ) ∈ I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) (hf0 : 0 < f 0) (hne : ∀ r ∈ I, f r ≠ 0)
    {s : ℝ} (hs : s ∈ I) : 0 < f s := by
  by_contra hle; push Not at hle
  have hsub : uIcc 0 s ⊆ I := (convex_iff_ordConnected.mp hIc).uIcc_subset h0I hs
  have hmem0 : (0 : ℝ) ∈ Icc (f s) (f 0) := ⟨hle, hf0.le⟩
  obtain ⟨r, hr, hfr0⟩ : ∃ r ∈ uIcc 0 s, f r = 0 := by
    rcases le_total 0 s with h0s | hs0
    · rw [uIcc_of_le h0s]; exact intermediate_value_Icc' h0s (hf.mono (uIcc_of_le h0s ▸ hsub)) hmem0
    · rw [uIcc_of_ge hs0]; exact intermediate_value_Icc hs0 (hf.mono (uIcc_of_ge hs0 ▸ hsub)) hmem0
  exact hne r (hsub hr) hfr0

private def euclidSq (u : Minkowski3) : ℝ := u.1 ^ 2 + (u.2 0) ^ 2 + (u.2 1) ^ 2
private lemma euclidSq_nonneg (u : Minkowski3) : 0 ≤ euclidSq u := by dsimp [euclidSq]; positivity

private lemma norm_le_sqrt_euclidSq (u : Minkowski3) : ‖u‖ ≤ Real.sqrt (euclidSq u) := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨(Real.sqrt_sq (norm_nonneg u.1)).symm.trans_le (Real.sqrt_le_sqrt ?_),
    (Real.sqrt_sq (norm_nonneg u.2)).symm.trans_le (Real.sqrt_le_sqrt ?_)⟩
  · rw [Real.norm_eq_abs, sq_abs]; dsimp [euclidSq]
    nlinarith [sq_nonneg (u.2 0), sq_nonneg (u.2 1)]
  · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [euclidSq]; nlinarith [sq_nonneg u.1]

private lemma hasDerivAt_euclidSq {u : ℝ → Minkowski3} {u' : Minkowski3} {s : ℝ}
    (hu : HasDerivAt u u' s) : HasDerivAt (fun r ↦ euclidSq (u r))
      (2 * ((u s).1 * u'.1 + (u s).2 0 * u'.2 0 + (u s).2 1 * u'.2 1)) s := by
  obtain ⟨h0, h1, h2⟩ := hasDerivAt_minkowski3_iff.mp hu
  exact (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).congr_deriv (by ring)

private lemma frenet_euclidSq_bound {J : Set ℝ} (hJc : Convex ℝ J) (h0J : (0 : ℝ) ∈ J)
    {X T N : ℝ → Minkowski3} {k : ℝ → ℝ} (hX : ∀ r ∈ J, HasDerivAt X (T r) r)
    (hT : ∀ r ∈ J, HasDerivAt T (k r • N r + X r) r) (hN : ∀ r ∈ J, HasDerivAt N (-k r • T r) r)
    {s : ℝ} (hs : s ∈ J) : euclidSq (X s) + euclidSq (T s) + euclidSq (N s) ≤
      (euclidSq (X 0) + euclidSq (T 0) + euclidSq (N 0)) * Real.exp (2 * |s|) := by
  let W : ℝ → ℝ := fun r ↦ euclidSq (X r) + euclidSq (T r) + euclidSq (N r)
  let W' : ℝ → ℝ := fun r ↦ 4 * ((X r).1 * (T r).1 + (X r).2 0 * (T r).2 0 + (X r).2 1 * (T r).2 1)
  refine exp_gronwall_abs hJc h0J (W := W) (W' := W') (M := 2) (fun r hr ↦ ?_)
    (fun r _ ↦ ?_) (fun r _ ↦ ?_) hs
  · refine (((hasDerivAt_euclidSq (hX r hr)).add (hasDerivAt_euclidSq (hT r hr))).add
      (hasDerivAt_euclidSq (hN r hr))).congr_deriv ?_
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; dsimp [W']; ring
  · dsimp [W, W', euclidSq]; nlinarith [sq_nonneg ((X r).1 - (T r).1),
      sq_nonneg ((X r).2 0 - (T r).2 0), sq_nonneg ((X r).2 1 - (T r).2 1),
      sq_nonneg (N r).1, sq_nonneg ((N r).2 0), sq_nonneg ((N r).2 1)]
  · dsimp [W, W', euclidSq]; nlinarith [sq_nonneg ((X r).1 + (T r).1),
      sq_nonneg ((X r).2 0 + (T r).2 0), sq_nonneg ((X r).2 1 + (T r).2 1),
      sq_nonneg (N r).1, sq_nonneg ((N r).2 0), sq_nonneg ((N r).2 1)]

private lemma frameLorentz_pair {p : Hyp2} {t : Minkowski3}
    (htt : TauCeti.lorentzForm t t = 1) (hpt : TauCeti.lorentzForm (p : Minkowski3) t = 0)
    (u v : Minkowski3) :
    let n := TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t
    TauCeti.lorentzForm (u.1 • (p : Minkowski3) + u.2 0 • t + u.2 1 • n)
      (v.1 • (p : Minkowski3) + v.2 0 • t + v.2 1 • n) = TauCeti.lorentzForm u v := by
  intro n
  have hpp := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p
  have hnn : TauCeti.lorentzForm n n = 1 := by
    dsimp [n]; rw [TauCeti.Hyperboloid.lorentzForm_lorentzCross_self, hpt, hpp, htt]; ring
  have hpn : TauCeti.lorentzForm (p : Minkowski3) n = 0 :=
    TauCeti.Hyperboloid.lorentzForm_left_lorentzCross _ _
  have htn : TauCeti.lorentzForm t n = 0 := TauCeti.Hyperboloid.lorentzForm_right_lorentzCross _ _
  have htp : TauCeti.lorentzForm t (p : Minkowski3) = 0 := by rw [TauCeti.lorentzForm_comm, hpt]
  have hnp : TauCeti.lorentzForm n (p : Minkowski3) = 0 := by rw [TauCeti.lorentzForm_comm, hpn]
  have hnt : TauCeti.lorentzForm n t = 0 := by rw [TauCeti.lorentzForm_comm, htn]
  rw [lorentzForm_minkowski3 u v, lorentzForm_add_left, lorentzForm_add_left,
    lorentzForm_smul_left, lorentzForm_smul_left, lorentzForm_smul_left]
  simp only [map_add, map_smul, smul_eq_mul, hpp, htt, hnn, hpt, htp, hpn, hnp, htn, hnt]; ring

private def frameLorentz (p : Hyp2) (t : Minkowski3) (htt : TauCeti.lorentzForm t t = 1)
    (hpt : TauCeti.lorentzForm (p : Minkowski3) t = 0) : TauCeti.Mostow.LorentzGroup 1 where
  toLinearEquiv :=
    { toFun := fun u ↦ u.1 • (p : Minkowski3) + u.2 0 • t +
        u.2 1 • TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t
      invFun := fun z ↦ mkMinkowski3 (-TauCeti.lorentzForm z (p : Minkowski3))
        (TauCeti.lorentzForm z t)
        (TauCeti.lorentzForm z (TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t))
      left_inv := fun u ↦ by
        have h0 := frameLorentz_pair htt hpt u (mkMinkowski3 1 0 0)
        have h1 := frameLorentz_pair htt hpt u (mkMinkowski3 0 1 0)
        have h2 := frameLorentz_pair htt hpt u (mkMinkowski3 0 0 1)
        dsimp only at h0 h1 h2; rw [lorentzForm_minkowski3 u] at h0 h1 h2
        simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one,
          one_smul, zero_smul, add_zero, zero_add, mul_one, mul_zero] at h0 h1 h2
        exact minkowski3_ext (by simp only [mkMinkowski3_fst]; linarith)
          (by simp only [mkMinkowski3_snd_zero]; linarith)
          (by simp only [mkMinkowski3_snd_one]; linarith)
      right_inv := fun z ↦
        (decompose_lorentz_frame (TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p) htt hpt z).symm
      map_add' := fun u v ↦ by simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]; module
      map_smul' := fun c u ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; module }
  map_lorentzForm' u v := frameLorentz_pair htt hpt u v
  time_pos' := by
    change 0 < ((1 : ℝ) • (p : Minkowski3) + ((0 : EuclideanSpace ℝ (Fin 2)) 0) • t +
      ((0 : EuclideanSpace ℝ (Fin 2)) 1) •
        TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t).1
    simpa using (TauCeti.mem_hyperboloid.mp p.2).1

private lemma frameLorentz_apply (p : Hyp2) (t : Minkowski3) (htt : TauCeti.lorentzForm t t = 1)
    (hpt : TauCeti.lorentzForm (p : Minkowski3) t = 0) (u : Minkowski3) :
    frameLorentz p t htt hpt u = u.1 • (p : Minkowski3) + u.2 0 • t +
      u.2 1 • TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t := rfl

private lemma lorentzDet_frameLorentz (p : Hyp2) (t : Minkowski3)
    (htt : TauCeti.lorentzForm t t = 1) (hpt : TauCeti.lorentzForm (p : Minkowski3) t = 0) :
    lorentzDet (frameLorentz p t htt hpt).toLinearEquiv.toLinearMap = 1 := by
  let n := TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t
  have hpp := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p
  have htr : (toMatrix3 (frameLorentz p t htt hpt).toLinearEquiv.toLinearMap).transpose =
      Matrix.of ![toFin3 (p : Minkowski3), toFin3 t, toFin3 n] := by
    ext i j; rw [Matrix.transpose_apply, toMatrix3_def, Matrix.of_apply, Matrix.of_apply]
    fin_cases i <;> simp [frameLorentz_apply, n]
  rw [lorentzDet_def, ← Matrix.det_transpose, htr, ← lorentzForm_lorentzCross_eq_det]
  change TauCeti.lorentzForm n n = 1; dsimp [n]
  rw [TauCeti.Hyperboloid.lorentzForm_lorentzCross_self, hpt, hpp, htt]; ring

/-- Fundamental congruence theorem for arc-length curves in `Hyp2`: if `X` and `Y` are arc-length
curves on `I`, `s₀ ∈ I`, and `geodesicCurv Y s = geodesicCurv X s` for all `s ∈ I`, then there
exists `A : TauCeti.Mostow.LorentzGroup 1` with `lorentzDet A = 1` such that
`Y s = hyperboloidMapLorentz A (X s)` for all `s ∈ I`. -/
theorem exists_lorentzGroup_det_one_of_geodesicCurv_eq {X Y : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (hY : IsArcLengthCurve Y I) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hk : ∀ s ∈ I, geodesicCurv Y s = geodesicCurv X s) :
    ∃ A : TauCeti.Mostow.LorentzGroup 1, lorentzDet A.toLinearEquiv.toLinearMap = 1 ∧
      ∀ s ∈ I, Y s = hyperboloidMapLorentz A (X s) := by
  let AX := frameLorentz (X s₀) (tangentVec X s₀)
    (hX.lorentzForm_tangentVec_self hs₀) (hX.lorentzForm_self_tangentVec hs₀)
  let AY := frameLorentz (Y s₀) (tangentVec Y s₀)
    (hY.lorentzForm_tangentVec_self hs₀) (hY.lorentzForm_self_tangentVec hs₀)
  let A : TauCeti.Mostow.LorentzGroup 1 := AY * AX⁻¹
  have hdetA : lorentzDet A.toLinearEquiv.toLinearMap = 1 := by
    dsimp [A]
    rw [lorentzDet_mul, lorentzDet_inv, lorentzDet_frameLorentz, lorentzDet_frameLorentz, mul_one]
  refine ⟨A, hdetA, fun s hs ↦ ?_⟩
  let Z : ℝ → Hyp2 := fun r ↦ hyperboloidMapLorentz A (X r)
  have hZ_all : IsArcLengthCurve Z I ∧ (∀ r ∈ I, tangentVec Z r = A (tangentVec X r)) ∧
      (∀ r ∈ I, normalVec Z r = A (normalVec X r)) ∧
      (∀ r ∈ I, geodesicCurv Z r = geodesicCurv X r) := hX.comp_lorentzGroup A hdetA
  obtain ⟨hZ, hTZ, _, hkZ⟩ := hZ_all
  have hAX_e0 : AX (mkMinkowski3 1 0 0) = (X s₀ : Minkowski3) := by simp [AX, frameLorentz_apply]
  have hAX_e1 : AX (mkMinkowski3 0 1 0) = tangentVec X s₀ := by simp [AX, frameLorentz_apply]
  have hAY_e0 : AY (mkMinkowski3 1 0 0) = (Y s₀ : Minkowski3) := by simp [AY, frameLorentz_apply]
  have hAY_e1 : AY (mkMinkowski3 0 1 0) = tangentVec Y s₀ := by simp [AY, frameLorentz_apply]
  have hZ0 : (Z s₀ : Minkowski3) = (Y s₀ : Minkowski3) := by
    rw [coe_hyperboloidMapLorentz]; change AY (AX⁻¹ (X s₀ : Minkowski3)) = _
    rw [← hAX_e0, TauCeti.Mostow.LorentzGroup.inv_apply_apply, hAY_e0]
  have hT0 : tangentVec Z s₀ = tangentVec Y s₀ := by
    rw [hTZ s₀ hs₀]; change AY (AX⁻¹ (tangentVec X s₀)) = _
    rw [← hAX_e1, TauCeti.Mostow.LorentzGroup.inv_apply_apply, hAY_e1]
  have hN0 : normalVec Z s₀ = normalVec Y s₀ := by rw [normalVec_def, normalVec_def, hZ0, hT0]
  let J : Set ℝ := (fun r ↦ r + s₀) ⁻¹' I
  have hJc : Convex ℝ J := fun x hx y hy a b ha hb hab ↦ by
    change (a * x + b * y) + s₀ ∈ I
    rw [show (a * x + b * y) + s₀ = a * (x + s₀) + b * (y + s₀) by linear_combination -s₀ * hab]
    exact hY.convex hx hy ha hb hab
  have h0J : (0 : ℝ) ∈ J := by change 0 + s₀ ∈ I; simpa using hs₀
  let ΔX : ℝ → Minkowski3 := fun r ↦ (Y (r + s₀) : Minkowski3) - (Z (r + s₀) : Minkowski3)
  let ΔT : ℝ → Minkowski3 := fun r ↦ tangentVec Y (r + s₀) - tangentVec Z (r + s₀)
  let ΔN : ℝ → Minkowski3 := fun r ↦ normalVec Y (r + s₀) - normalVec Z (r + s₀)
  let ksh : ℝ → ℝ := fun r ↦ geodesicCurv Y (r + s₀)
  have hbound := frenet_euclidSq_bound hJc h0J (X := ΔX) (T := ΔT) (N := ΔN) (k := ksh)
    (fun r hr ↦ (((hY.hasDerivAt_val hr).scomp r ((hasDerivAt_id' r).add_const s₀)).sub
      ((hZ.hasDerivAt_val hr).scomp r ((hasDerivAt_id' r).add_const s₀))).congr_deriv
      (by simp [ΔT]))
    (fun r hr ↦ by
      refine (((hY.hasDerivAt_tangentVec hr).scomp r ((hasDerivAt_id' r).add_const s₀)).sub
        ((hZ.hasDerivAt_tangentVec hr).scomp r ((hasDerivAt_id' r).add_const s₀))).congr_deriv ?_
      rw [one_smul, one_smul, frenet_tangent_deriv hY hr, frenet_tangent_deriv hZ hr,
        hkZ (r + s₀) hr, ← hk (r + s₀) hr]; dsimp [ΔN, ΔX, ksh]; module)
    (fun r hr ↦ by
      refine (((frenet_normal_deriv hY hr).scomp r ((hasDerivAt_id' r).add_const s₀)).sub
        ((frenet_normal_deriv hZ hr).scomp r ((hasDerivAt_id' r).add_const s₀))).congr_deriv ?_
      rw [one_smul, one_smul, hkZ (r + s₀) hr, ← hk (r + s₀) hr]; dsimp [ΔT, ksh]; module)
    (s := s - s₀) (show (s - s₀) + s₀ ∈ I by simpa using hs)
  rw [show euclidSq (ΔX 0) + euclidSq (ΔT 0) + euclidSq (ΔN 0) = 0 by
    simp [ΔX, ΔT, ΔN, hZ0, hT0, hN0, euclidSq], zero_mul] at hbound
  have hΔX_sq : euclidSq (ΔX (s - s₀)) = 0 := by
    linarith [hbound, euclidSq_nonneg (ΔX (s - s₀)), euclidSq_nonneg (ΔT (s - s₀)),
      euclidSq_nonneg (ΔN (s - s₀))]
  have hΔX_zero : ΔX (s - s₀) = 0 := by
    dsimp [euclidSq] at hΔX_sq; exact minkowski3_ext
      (by simp; nlinarith [sq_nonneg ((ΔX (s - s₀)).2 0), sq_nonneg ((ΔX (s - s₀)).2 1)])
      (by simp; nlinarith [sq_nonneg (ΔX (s - s₀)).1, sq_nonneg ((ΔX (s - s₀)).2 1)])
      (by simp; nlinarith [sq_nonneg (ΔX (s - s₀)).1, sq_nonneg ((ΔX (s - s₀)).2 0)])
  apply Subtype.ext
  have hsub_eq : (Y ((s - s₀) + s₀) : Minkowski3) - (Z ((s - s₀) + s₀) : Minkowski3) = 0 :=
    hΔX_zero
  rw [sub_add_cancel] at hsub_eq
  exact sub_eq_zero.mp hsub_eq

private abbrev FrenetState := (ℝ × ℝ × ℝ) × Minkowski3 × Minkowski3 × Minkowski3

private def frenetSolitonODE (a : ℝ) (q : FrenetState) : FrenetState :=
  (solitonODE a q.1, q.2.2.1, (a * q.1.2.1) • q.2.2.2 + q.2.1, -(a * q.1.2.1) • q.2.2.1)

private lemma contDiff_frenetSolitonODE (a : ℝ) : ContDiff ℝ 1 (frenetSolitonODE a) := by
  have cp : ContDiff ℝ 1 (fun q : FrenetState ↦ solitonODE a q.1) :=
    (contDiff_solitonODE a).comp contDiff_fst
  have cτ : ContDiff ℝ 1 (fun q : FrenetState ↦ a * q.1.2.1) :=
    contDiff_const.mul ((contDiff_fst.comp contDiff_snd).comp contDiff_fst)
  have cx : ContDiff ℝ 1 (fun q : FrenetState ↦ q.2.1) := contDiff_fst.comp contDiff_snd
  have ct : ContDiff ℝ 1 (fun q : FrenetState ↦ q.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have cn : ContDiff ℝ 1 (fun q : FrenetState ↦ q.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  exact cp.prodMk (ct.prodMk (((cτ.smul cn).add cx).prodMk (cτ.neg.smul ct)))

private lemma hasDerivAt_frenetState_parts {γ : ℝ → FrenetState} {q' : FrenetState} {s : ℝ}
    (hd : HasDerivAt γ q' s) :
    HasDerivAt (fun r ↦ (γ r).1) q'.1 s ∧ HasDerivAt (fun r ↦ (γ r).2.1) q'.2.1 s ∧
      HasDerivAt (fun r ↦ (γ r).2.2.1) q'.2.2.1 s ∧
      HasDerivAt (fun r ↦ (γ r).2.2.2) q'.2.2.2 s := by
  let f0 := ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) (Minkowski3 × Minkowski3 × Minkowski3)
  let s1 := ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) (Minkowski3 × Minkowski3 × Minkowski3)
  let s2 := (ContinuousLinearMap.snd ℝ Minkowski3 (Minkowski3 × Minkowski3)).comp s1
  exact ⟨f0.hasFDerivAt.comp_hasDerivAt s hd,
    ((ContinuousLinearMap.fst ℝ Minkowski3 (Minkowski3 × Minkowski3)).comp
      s1).hasFDerivAt.comp_hasDerivAt s hd,
    ((ContinuousLinearMap.fst ℝ Minkowski3 Minkowski3).comp s2).hasFDerivAt.comp_hasDerivAt s hd,
    ((ContinuousLinearMap.snd ℝ Minkowski3 Minkowski3).comp s2).hasFDerivAt.comp_hasDerivAt s hd⟩

private lemma frenet_gram_invariants {I : Set ℝ} (hIc : Convex ℝ I) (h0I : (0 : ℝ) ∈ I)
    {k : ℝ → ℝ} (hk : ContinuousOn k I) {X T N : ℝ → Minkowski3}
    (hX : ∀ r ∈ I, HasDerivAt X (T r) r) (hT : ∀ r ∈ I, HasDerivAt T (k r • N r + X r) r)
    (hN : ∀ r ∈ I, HasDerivAt N (-k r • T r) r)
    (hXX0 : TauCeti.lorentzForm (X 0) (X 0) = -1) (hTT0 : TauCeti.lorentzForm (T 0) (T 0) = 1)
    (hNN0 : TauCeti.lorentzForm (N 0) (N 0) = 1) (hXT0 : TauCeti.lorentzForm (X 0) (T 0) = 0)
    (hXN0 : TauCeti.lorentzForm (X 0) (N 0) = 0) (hTN0 : TauCeti.lorentzForm (T 0) (N 0) = 0)
    {s : ℝ} (hs : s ∈ I) :
    TauCeti.lorentzForm (X s) (X s) = -1 ∧ TauCeti.lorentzForm (T s) (T s) = 1 ∧
      TauCeti.lorentzForm (N s) (N s) = 1 ∧ TauCeti.lorentzForm (X s) (T s) = 0 ∧
      TauCeti.lorentzForm (X s) (N s) = 0 ∧ TauCeti.lorentzForm (T s) (N s) = 0 := by
  let g1 := fun r ↦ TauCeti.lorentzForm (X r) (X r) + 1
  let g2 := fun r ↦ TauCeti.lorentzForm (T r) (T r) - 1
  let g3 := fun r ↦ TauCeti.lorentzForm (N r) (N r) - 1
  let g4 := fun r ↦ TauCeti.lorentzForm (X r) (T r)
  let g5 := fun r ↦ TauCeti.lorentzForm (X r) (N r)
  let g6 := fun r ↦ TauCeti.lorentzForm (T r) (N r)
  let G : ℝ → ℝ := fun r ↦ g1 r ^ 2 + g2 r ^ 2 + g3 r ^ 2 + g4 r ^ 2 + g5 r ^ 2 + g6 r ^ 2
  let G' : ℝ → ℝ := fun r ↦ 6 * g1 r * g4 r + 6 * g2 r * g4 r + 4 * g5 r * g6 r +
    2 * k r * g2 r * g6 r - 2 * k r * g3 r * g6 r
  have hGd : ∀ r ∈ I, HasDerivAt G (G' r) r := fun r hr ↦ by
    have hd1 : HasDerivAt g1 (2 * g4 r) r :=
      ((hasDerivAt_lorentzForm (hX r hr) (hX r hr)).add_const 1).congr_deriv
        (by rw [TauCeti.lorentzForm_comm (T r) (X r)]; dsimp [g4]; ring)
    have hd2 : HasDerivAt g2 (2 * k r * g6 r + 2 * g4 r) r :=
      ((hasDerivAt_lorentzForm (hT r hr) (hT r hr)).sub_const 1).congr_deriv (by
        rw [lorentzForm_add_left, lorentzForm_smul_left, map_add, map_smul, smul_eq_mul,
          TauCeti.lorentzForm_comm (N r) (T r), TauCeti.lorentzForm_comm (T r) (X r)]
        dsimp [g6, g4]; ring)
    have hd3 : HasDerivAt g3 (-2 * k r * g6 r) r :=
      ((hasDerivAt_lorentzForm (hN r hr) (hN r hr)).sub_const 1).congr_deriv (by
        rw [neg_smul, lorentzForm_neg_left, lorentzForm_smul_left, map_neg, map_smul, smul_eq_mul,
          TauCeti.lorentzForm_comm (N r) (T r)]; dsimp [g6]; ring)
    have hd4 : HasDerivAt g4 (g1 r + g2 r + k r * g5 r) r :=
      (hasDerivAt_lorentzForm (hX r hr) (hT r hr)).congr_deriv
        (by rw [map_add, map_smul, smul_eq_mul]; dsimp [g1, g2, g5]; ring)
    have hd5 : HasDerivAt g5 (g6 r - k r * g4 r) r :=
      (hasDerivAt_lorentzForm (hX r hr) (hN r hr)).congr_deriv
        (by rw [neg_smul, map_neg, map_smul, smul_eq_mul]; dsimp [g6, g4]; ring)
    have hd6 : HasDerivAt g6 (k r * g3 r - k r * g2 r + g5 r) r :=
      (hasDerivAt_lorentzForm (hT r hr) (hN r hr)).congr_deriv (by
        rw [lorentzForm_add_left, lorentzForm_smul_left, neg_smul, map_neg, map_smul, smul_eq_mul]
        dsimp [g3, g2, g5]; ring)
    exact ((((((hd1.pow 2).add (hd2.pow 2)).add (hd3.pow 2)).add (hd4.pow 2)).add
      (hd5.pow 2)).add (hd6.pow 2)).congr_deriv (by dsimp [G']; ring)
  have hsub : uIcc 0 s ⊆ I := (convex_iff_ordConnected.mp hIc).uIcc_subset h0I hs
  obtain ⟨K₀, hK₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hk.mono hsub)
  let K : ℝ := max K₀ 0; let M : ℝ := 6 + 2 * K
  have hK_nn : 0 ≤ K := le_max_right K₀ 0
  have hK_bd : ∀ r ∈ uIcc 0 s, 0 ≤ K - k r ∧ 0 ≤ K + k r := fun r hr ↦ by
    obtain ⟨hlo, hhi⟩ := abs_le.mp ((Real.norm_eq_abs (k r) ▸ hK₀ r hr).trans (le_max_left K₀ 0))
    exact ⟨by linarith, by linarith⟩
  have hG_up : ∀ r ∈ uIcc 0 s, G' r ≤ M * G r := fun r hr ↦ by
    obtain ⟨hKm, hKp⟩ := hK_bd r hr
    have hid : M * G r - G' r =
        3 * (g1 r - g4 r) ^ 2 + 3 * (g2 r - g4 r) ^ 2 + 2 * (g5 r - g6 r) ^ 2 +
        ((K - k r) / 2) * (g2 r + g6 r) ^ 2 + ((K + k r) / 2) * (g2 r - g6 r) ^ 2 +
        ((K + k r) / 2) * (g3 r + g6 r) ^ 2 + ((K - k r) / 2) * (g3 r - g6 r) ^ 2 +
        (3 + 2 * K) * g1 r ^ 2 + (3 + K) * g2 r ^ 2 + (6 + K) * g3 r ^ 2 +
        2 * K * g4 r ^ 2 + (4 + 2 * K) * g5 r ^ 2 + 4 * g6 r ^ 2 := by dsimp [M, G, G']; ring
    linarith [show 0 ≤ M * G r - G' r by rw [hid]; positivity]
  have hG_low : ∀ r ∈ uIcc 0 s, -M * G r ≤ G' r := fun r hr ↦ by
    obtain ⟨hKm, hKp⟩ := hK_bd r hr
    have hid : M * G r + G' r =
        3 * (g1 r + g4 r) ^ 2 + 3 * (g2 r + g4 r) ^ 2 + 2 * (g5 r + g6 r) ^ 2 +
        ((K + k r) / 2) * (g2 r + g6 r) ^ 2 + ((K - k r) / 2) * (g2 r - g6 r) ^ 2 +
        ((K - k r) / 2) * (g3 r + g6 r) ^ 2 + ((K + k r) / 2) * (g3 r - g6 r) ^ 2 +
        (3 + 2 * K) * g1 r ^ 2 + (3 + K) * g2 r ^ 2 + (6 + K) * g3 r ^ 2 +
        2 * K * g4 r ^ 2 + (4 + 2 * K) * g5 r ^ 2 + 4 * g6 r ^ 2 := by dsimp [M, G, G']; ring
    linarith [show 0 ≤ M * G r + G' r by rw [hid]; positivity]
  have hG0 : G 0 = 0 := by
    dsimp [G, g1, g2, g3, g4, g5, g6]; rw [hXX0, hTT0, hNN0, hXT0, hXN0, hTN0]; norm_num
  have hGs_le : G s ≤ 0 := by
    have hb := exp_gronwall_abs (convex_uIcc 0 s) left_mem_uIcc
      (fun r hr ↦ hGd r (hsub hr)) hG_up hG_low right_mem_uIcc
    rwa [hG0, zero_mul] at hb
  have hz : ∀ {x : ℝ}, x ^ 2 ≤ 0 → x = 0 := fun {x} hx ↦ by nlinarith [sq_nonneg x]
  have hs_nn := (⟨sq_nonneg (g1 s), sq_nonneg (g2 s), sq_nonneg (g3 s),
    sq_nonneg (g4 s), sq_nonneg (g5 s), sq_nonneg (g6 s)⟩ :
    0 ≤ g1 s ^ 2 ∧ 0 ≤ g2 s ^ 2 ∧ 0 ≤ g3 s ^ 2 ∧ 0 ≤ g4 s ^ 2 ∧ 0 ≤ g5 s ^ 2 ∧ 0 ≤ g6 s ^ 2)
  obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := hs_nn; dsimp [G] at hGs_le
  obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6⟩ :
      g1 s = 0 ∧ g2 s = 0 ∧ g3 s = 0 ∧ g4 s = 0 ∧ g5 s = 0 ∧ g6 s = 0 :=
    ⟨hz (by linarith), hz (by linarith), hz (by linarith),
     hz (by linarith), hz (by linarith), hz (by linarith)⟩
  dsimp [g1, g2, g3, g4, g5, g6] at hg1 hg2 hg3 hg4 hg5 hg6
  exact ⟨by linarith, by linarith, by linarith, hg4, hg5, hg6⟩

private lemma not_unbounded_escape_of_ray_bound {J : Set ℝ} {δ : ℝ → FrenetState}
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    (hescape : BddAbove J → ∀ K : Set FrenetState, IsCompact K → K ⊆ univ →
      ∀ᶠ t in 𝓝[<] (sSup J), δ t ∉ K)
    {u₁ : ℝ} (hu₁ : 0 < u₁)
    (hbd : ∀ b : ℝ, 0 < b → b ≤ u₁ → (∀ u ∈ Ioo 0 b, u ∈ J) →
      ∃ R : ℝ, ∀ u ∈ Ioo 0 b, ‖δ u‖ ≤ R) : u₁ ∈ J := by
  by_contra hu₁_not
  have hbdd : BddAbove J := by
    by_contra hunb
    obtain ⟨r, hr, hru⟩ := not_bddAbove_iff.mp hunb u₁
    exact hu₁_not (hJ_ord.out h0J hr ⟨hu₁.le, hru.le⟩)
  have hsup_le : sSup J ≤ u₁ := by
    by_contra hlt
    obtain ⟨r, hr, hru⟩ := exists_lt_of_lt_csSup ⟨0, h0J⟩ (not_le.mp hlt)
    exact hu₁_not (hJ_ord.out h0J hr ⟨hu₁.le, hru.le⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  have hpos : 0 < sSup J := lt_of_lt_of_le (half_pos hε) (le_csSup hbdd (hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)))
  have hIoo_J : ∀ u ∈ Ioo 0 (sSup J), u ∈ J := fun u hu ↦ by
    obtain ⟨r, hr, hur⟩ := exists_lt_of_lt_csSup ⟨0, h0J⟩ hu.2
    exact hJ_ord.out h0J hr ⟨hu.1.le, hur.le⟩
  obtain ⟨R, hR⟩ := hbd (sSup J) hpos hsup_le hIoo_J
  have hev := hescape hbdd (Metric.closedBall 0 R) (isCompact_closedBall 0 R) (subset_univ _)
  have hmem : ∀ᶠ u in 𝓝[<] (sSup J), δ u ∈ Metric.closedBall (0 : FrenetState) R := by
    filter_upwards [Ioo_mem_nhdsLT hpos] with u hu
    rw [Metric.mem_closedBall, dist_zero_right]; exact hR u hu
  exact (hev.and hmem).exists.elim fun u ⟨h1, h2⟩ ↦ h1 h2

/-- **Proposition `p2` (repaired)**: given `0 < a`, a solution `ψ` of `solitonODE a` on `I`, an
index `i : Fin 3`, and `ψ 0 ∈ invariantSet i`, there exists an arc-length CSF soliton curve
`X : ℝ → Hyp2` on `I`, unique up to `SO_1^+(3)` (`lorentzDet = 1`), with
`geodesicCurv X s = a * (ψ s).2.1` and `frameProjCurve X (canonVec i) s = ψ s` for all `s ∈ I`. -/
theorem prop_p2_exists_curve {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSolitonODESol a ψ I) (i : Fin 3) (h0 : ψ 0 ∈ invariantSet i) :
    ∃ X : ℝ → Hyp2, IsArcLengthCurve X I ∧ IsCSFSoliton X I ∧
      (∀ s ∈ I, geodesicCurv X s = a * (ψ s).2.1) ∧
      (∀ s ∈ I, frameProjCurve X (canonVec i) s = ψ s) ∧
      (∀ Y : ℝ → Hyp2, IsArcLengthCurve Y I → (∀ s ∈ I, geodesicCurv Y s = a * (ψ s).2.1) →
        ∃ A : TauCeti.Mostow.LorentzGroup 1,
          lorentzDet A.toLinearEquiv.toLinearMap = 1 ∧
          ∀ s ∈ I, Y s = hyperboloidMapLorentz A (X s)) := by
  obtain ⟨A₀, hdet₀, hA₀⟩ := exists_lorentzGroup_det_one_canonVec_of_mem_invariantSet h0
  let e0 := mkMinkowski3 1 0 0; let e1 := mkMinkowski3 0 1 0; let e2 := mkMinkowski3 0 0 1
  have he0_mem : e0 ∈ Hyp2 := by
    rw [TauCeti.mem_hyperboloid]
    have hf0 : TauCeti.lorentzForm e0 e0 = -1 := by
      dsimp [e0]; rw [lorentzForm_mkMinkowski3]; norm_num
    rw [TauCeti.lorentzForm_self] at hf0; exact ⟨by simp [e0], by linarith⟩
  let p₀ : Hyp2 := hyperboloidMapLorentz A₀ ⟨e0, he0_mem⟩
  let X₀ : Minkowski3 := (p₀ : Minkowski3); let T₀ : Minkowski3 := A₀ e1
  let N₀ : Minkowski3 := A₀ e2
  have hX₀_eq : X₀ = A₀ e0 := coe_hyperboloidMapLorentz A₀ ⟨e0, he0_mem⟩
  have hcross0 : TauCeti.Hyperboloid.lorentzCross X₀ T₀ = N₀ := by
    rw [hX₀_eq, lorentzCross_map_of_preserves_lorentzForm A₀.map_lorentzForm, hdet₀, one_smul]
    rw [show TauCeti.Hyperboloid.lorentzCross e0 e1 = e2 by
      apply minkowski3_ext <;> simp [e0, e1, e2, lorentzCross_eq_mkMinkowski3]]
  have hcomb0 : -(ψ 0).1 • X₀ + (ψ 0).2.1 • T₀ + (ψ 0).2.2 • N₀ = canonVec i := by
    have hw : mkMinkowski3 (-(ψ 0).1) (ψ 0).2.1 (ψ 0).2.2 =
        -(ψ 0).1 • e0 + (ψ 0).2.1 • e1 + (ψ 0).2.2 • e2 := by
      apply minkowski3_ext <;> simp [e0, e1, e2]
    have hlin : A₀ (-(ψ 0).1 • e0 + (ψ 0).2.1 • e1 + (ψ 0).2.2 • e2) =
        -(ψ 0).1 • A₀ e0 + (ψ 0).2.1 • A₀ e1 + (ψ 0).2.2 • A₀ e2 := by
      simp [map_add, map_smul]
    rw [hX₀_eq, ← hlin, ← hw, hA₀]
  let q₀ : FrenetState := (ψ 0, X₀, T₀, N₀)
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, huniq, _, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ (contDiff_frenetSolitonODE a).contDiffOn
      (mem_univ q₀)
  obtain ⟨Jn, δ, hJn_open, hJn_ord, h0Jn, hδ0, hδ_sol, huniq_n, _, hescape_n⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ (contDiff_frenetSolitonODE a).neg.contDiffOn
      (mem_univ q₀)
  have hJn_sub : (Neg.neg) ⁻¹' J ⊆ Jn ∧ EqOn (fun t ↦ γ (-t)) δ ((Neg.neg) ⁻¹' J) :=
    huniq_n ((Neg.neg) ⁻¹' J) (fun t ↦ γ (-t)) (hJ_open.preimage continuous_neg)
      (convex_iff_ordConnected.mp (convex_iff_ordConnected.mpr hJ_ord).neg)
      (by simpa using h0J) (by simpa using hγ0)
      (fun t ht ↦ ⟨mem_univ _, ((hγ_sol (-t) ht).2.scomp t (hasDerivAt_neg t)).congr_deriv
        (neg_one_smul ℝ _)⟩)
  have hJ_sub_n : (Neg.neg) ⁻¹' Jn ⊆ J :=
    (huniq ((Neg.neg) ⁻¹' Jn) (fun t ↦ δ (-t)) (hJn_open.preimage continuous_neg)
      (convex_iff_ordConnected.mp (convex_iff_ordConnected.mpr hJn_ord).neg)
      (by simpa using h0Jn) (by simpa using hδ0)
      (fun t ht ↦ ⟨mem_univ _, ((hδ_sol (-t) ht).2.scomp t (hasDerivAt_neg t)).congr_deriv
        (by simp)⟩)).1
  let ψg := fun s ↦ (γ s).1; let Xg := fun s ↦ (γ s).2.1
  let Tg := fun s ↦ (γ s).2.2.1; let Ng := fun s ↦ (γ s).2.2.2
  have hγ_parts : ∀ s ∈ J,
      HasDerivAt ψg (solitonODE a (ψg s)) s ∧ HasDerivAt Xg (Tg s) s ∧
      HasDerivAt Tg ((a * (ψg s).2.1) • Ng s + Xg s) s ∧
      HasDerivAt Ng (-(a * (ψg s).2.1) • Tg s) s :=
    fun s hs ↦ hasDerivAt_frenetState_parts (hγ_sol s hs).2
  have hψg_eq : ∀ s ∈ J ∩ I, ψg s = ψ s := by
    have hJcI := (convex_iff_ordConnected.mpr hJ_ord).inter hψ.convex
    have hsol1 : IsSolitonODESol a ψg (J ∩ I) := by
      rw [isSolitonODESol_def]
      exact ⟨hJ_open.inter hψ.isOpen, hJcI, ⟨h0J, hψ.zero_mem⟩, fun s hs ↦ (hγ_parts s hs.1).1⟩
    have hsol2 : IsSolitonODESol a ψ (J ∩ I) := by
      rw [isSolitonODESol_def]
      exact ⟨hJ_open.inter hψ.isOpen, hJcI, ⟨h0J, hψ.zero_mem⟩, fun s hs ↦ hψ.hasDerivAt hs.2⟩
    exact hsol2.eqOn_of_eq_zero hsol1 (congrArg Prod.fst hγ0)
  let W0 := euclidSq (Xg 0) + euclidSq (Tg 0) + euclidSq (Ng 0)
  have hW0_nn : 0 ≤ W0 :=
    add_nonneg (add_nonneg (euclidSq_nonneg _) (euclidSq_nonneg _)) (euclidSq_nonneg _)
  have hnorm_γ : ∀ s ∈ J, s ∈ I → ∀ M₁ : ℝ, ‖ψ s‖ ≤ M₁ → ∀ B : ℝ, |s| ≤ B →
      ‖γ s‖ ≤ max M₁ (Real.sqrt (W0 * Real.exp (2 * B))) := by
    intro s hsJ hsI M₁ hM₁ B hB
    have h2B : 2 * |s| ≤ 2 * B := by linarith
    have hWs : euclidSq (Xg s) + euclidSq (Tg s) + euclidSq (Ng s) ≤ W0 * Real.exp (2 * B) :=
      (frenet_euclidSq_bound (convex_iff_ordConnected.mpr hJ_ord) h0J
        (fun r hr ↦ (hγ_parts r hr).2.1) (fun r hr ↦ (hγ_parts r hr).2.2.1)
        (fun r hr ↦ (hγ_parts r hr).2.2.2) hsJ).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2B) hW0_nn)
    have hbd : ∀ {u : Minkowski3}, euclidSq u ≤ W0 * Real.exp (2 * B) →
        ‖u‖ ≤ max M₁ (Real.sqrt (W0 * Real.exp (2 * B))) := fun hu ↦
      ((norm_le_sqrt_euclidSq _).trans (Real.sqrt_le_sqrt hu)).trans (le_max_right _ _)
    rw [Prod.norm_def]; refine max_le ((hψg_eq s ⟨hsJ, hsI⟩ ▸ hM₁).trans (le_max_left _ _)) ?_
    rw [Prod.norm_def]; refine max_le
      (hbd (u := Xg s) (by linarith [hWs, euclidSq_nonneg (Tg s), euclidSq_nonneg (Ng s)])) ?_
    rw [Prod.norm_def]; exact max_le
      (hbd (u := Tg s) (by linarith [hWs, euclidSq_nonneg (Xg s), euclidSq_nonneg (Ng s)]))
      (hbd (u := Ng s) (by linarith [hWs, euclidSq_nonneg (Xg s), euclidSq_nonneg (Tg s)]))
  have hI_sub_J : I ⊆ J := fun s₁ hs₁ ↦ by
    rcases lt_trichotomy s₁ 0 with hs₁_neg | rfl | hs₁_pos
    · have hu₁_Jn : -s₁ ∈ Jn :=
        not_unbounded_escape_of_ray_bound hJn_open hJn_ord h0Jn hescape_n (neg_pos.mpr hs₁_neg)
          (fun b _ hbu hIoo ↦ by
            have hIcc : Icc (-b) 0 ⊆ I :=
              (Icc_subset_Icc_left (by linarith)).trans (hψ.ordConnected.out hs₁ hψ.zero_mem)
            obtain ⟨M₁, hM₁⟩ :=
              isCompact_Icc.exists_bound_of_continuousOn (hψ.continuousOn.mono hIcc)
            refine ⟨max M₁ (Real.sqrt (W0 * Real.exp (2 * b))), fun u hu ↦ ?_⟩
            have hmuJ : -u ∈ J := hJ_sub_n (show - -u ∈ Jn by simpa using hIoo u hu)
            have hmuI : -u ∈ Icc (-b) 0 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
            rw [← hJn_sub.2 (show -u ∈ J from hmuJ)]
            exact hnorm_γ (-u) hmuJ (hIcc hmuI) M₁ (hM₁ (-u) hmuI) b
              (by rw [abs_neg, abs_of_pos hu.1]; exact hu.2.le))
      exact hJ_sub_n hu₁_Jn
    · exact h0J
    · exact not_unbounded_escape_of_ray_bound hJ_open hJ_ord h0J hescape hs₁_pos
        (fun b _ hbs hIoo ↦ by
          have hIcc : Icc 0 b ⊆ I :=
            (Icc_subset_Icc_right hbs).trans (hψ.ordConnected.out hψ.zero_mem hs₁)
          obtain ⟨M₁, hM₁⟩ :=
            isCompact_Icc.exists_bound_of_continuousOn (hψ.continuousOn.mono hIcc)
          refine ⟨max M₁ (Real.sqrt (W0 * Real.exp (2 * b))), fun u hu ↦ ?_⟩
          have huI : u ∈ Icc 0 b := ⟨hu.1.le, hu.2.le⟩
          exact hnorm_γ u (hIoo u hu) (hIcc huI) M₁ (hM₁ u huI) b
            (by rw [abs_of_pos hu.1]; exact hu.2.le))
  have hψ_on_I : ∀ s ∈ I, ψg s = ψ s := fun s hs ↦ hψg_eq s ⟨hI_sub_J hs, hs⟩
  let k : ℝ → ℝ := fun s ↦ a * (ψ s).2.1
  have hk_cont : ContinuousOn k I :=
    continuousOn_const.mul ((continuous_fst.comp continuous_snd).comp_continuousOn hψ.continuousOn)
  have hXg_d : ∀ s ∈ I, HasDerivAt Xg (Tg s) s := fun s hs ↦ (hγ_parts s (hI_sub_J hs)).2.1
  have hTg_d : ∀ s ∈ I, HasDerivAt Tg (k s • Ng s + Xg s) s := fun s hs ↦
    ((hγ_parts s (hI_sub_J hs)).2.2.1).congr_deriv (by dsimp [k]; rw [hψ_on_I s hs])
  have hNg_d : ∀ s ∈ I, HasDerivAt Ng (-k s • Tg s) s := fun s hs ↦
    ((hγ_parts s (hI_sub_J hs)).2.2.2).congr_deriv (by dsimp [k]; rw [hψ_on_I s hs])
  have hX0 : Xg 0 = X₀ := congrArg (fun q : FrenetState ↦ q.2.1) hγ0
  have hT0 : Tg 0 = T₀ := congrArg (fun q : FrenetState ↦ q.2.2.1) hγ0
  have hN0 : Ng 0 = N₀ := congrArg (fun q : FrenetState ↦ q.2.2.2) hγ0
  have hgram : ∀ s ∈ I,
      TauCeti.lorentzForm (Xg s) (Xg s) = -1 ∧ TauCeti.lorentzForm (Tg s) (Tg s) = 1 ∧
      TauCeti.lorentzForm (Ng s) (Ng s) = 1 ∧ TauCeti.lorentzForm (Xg s) (Tg s) = 0 ∧
      TauCeti.lorentzForm (Xg s) (Ng s) = 0 ∧ TauCeti.lorentzForm (Tg s) (Ng s) = 0 :=
    fun s hs ↦ frenet_gram_invariants hψ.convex hψ.zero_mem hk_cont hXg_d hTg_d hNg_d
      (by rw [hX0, hX₀_eq, A₀.map_lorentzForm]; dsimp [e0]; rw [lorentzForm_mkMinkowski3]; norm_num)
      (by rw [hT0]; dsimp [T₀, e1]; rw [A₀.map_lorentzForm, lorentzForm_mkMinkowski3]; norm_num)
      (by rw [hN0]; dsimp [N₀, e2]; rw [A₀.map_lorentzForm, lorentzForm_mkMinkowski3]; norm_num)
      (by rw [hX0, hT0, hX₀_eq]; dsimp [T₀, e0, e1]
          rw [A₀.map_lorentzForm, lorentzForm_mkMinkowski3]; norm_num)
      (by rw [hX0, hN0, hX₀_eq]; dsimp [N₀, e0, e2]
          rw [A₀.map_lorentzForm, lorentzForm_mkMinkowski3]; norm_num)
      (by rw [hT0, hN0]; dsimp [T₀, N₀, e1, e2]
          rw [A₀.map_lorentzForm, lorentzForm_mkMinkowski3]; norm_num) hs
  have hXg_mem : ∀ s ∈ I, Xg s ∈ Hyp2 := fun s hs ↦ by
    have hXXs := (hgram s hs).1
    rw [TauCeti.mem_hyperboloid]
    refine ⟨pos_of_continuousOn_ne_zero (f := fun r ↦ (Xg r).1) hψ.convex hψ.zero_mem
      (continuous_fst.comp_continuousOn fun r hr ↦ (hXg_d r hr).continuousAt.continuousWithinAt)
      (by rw [hX0]; exact (TauCeti.mem_hyperboloid.mp p₀.2).1)
      (fun r hr hr0 ↦ by
        have hXXr := (hgram r hr).1; rw [lorentzForm_minkowski3, hr0] at hXXr
        nlinarith [sq_nonneg ((Xg r).2 0), sq_nonneg ((Xg r).2 1)]) hs, ?_⟩
    rw [TauCeti.lorentzForm_self] at hXXs; linarith
  classical
  let X : ℝ → Hyp2 := fun s ↦ if hs : s ∈ I then ⟨Xg s, hXg_mem s hs⟩ else p₀
  have hX_val : ∀ s ∈ I, (X s : Minkowski3) = Xg s := fun s hs ↦ by simp [X, hs]
  have hTg_c1 : ContDiffOn ℝ 1 Tg I := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hψ.isOpen]
    refine ⟨fun s hs ↦ (hTg_d s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact ((hk_cont.smul (fun s hs ↦ (hNg_d s hs).continuousAt.continuousWithinAt)).add
      (fun s hs ↦ (hXg_d s hs).continuousAt.continuousWithinAt)).congr
      (fun s hs ↦ (hTg_d s hs).deriv)
  have hXg_c2 : ContDiffOn ℝ 2 Xg I := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hψ.isOpen]
    exact ⟨fun s hs ↦ (hXg_d s hs).differentiableAt.differentiableWithinAt, by simp,
      hTg_c1.congr (fun s hs ↦ (hXg_d s hs).deriv)⟩
  have hX_d : ∀ s ∈ I, HasDerivAt (fun r ↦ (X r : Minkowski3)) (Tg s) s := fun s hs ↦
    (hXg_d s hs).congr_of_eventuallyEq (by
      filter_upwards [hψ.isOpen.mem_nhds hs] with r hr; exact hX_val r hr)
  have hT_eq : ∀ s ∈ I, tangentVec X s = Tg s := fun s hs ↦ by
    rw [tangentVec_def]; exact (hX_d s hs).deriv
  have hX_arc : IsArcLengthCurve X I := by
    rw [isArcLengthCurve_def]
    exact ⟨hψ.isOpen, hψ.convex, ⟨0, hψ.zero_mem⟩, hXg_c2.congr hX_val,
      fun s hs ↦ by rw [← tangentVec_def, hT_eq s hs]; exact (hgram s hs).2.1⟩
  have hN_eq : ∀ s ∈ I, normalVec X s = Ng s := fun s hs ↦ by
    let f : ℝ → ℝ := fun r ↦
      TauCeti.lorentzForm (Ng r) (TauCeti.Hyperboloid.lorentzCross (Xg r) (Tg r))
    have hf_dec : ∀ r ∈ I, Ng r = f r • TauCeti.Hyperboloid.lorentzCross (Xg r) (Tg r) :=
      fun r hr ↦ by
        have hd_r := decompose_lorentz_frame (hgram r hr).1 (hgram r hr).2.1
          (hgram r hr).2.2.2.1 (Ng r)
        have hNXr : TauCeti.lorentzForm (Ng r) (Xg r) = 0 := by
          rw [TauCeti.lorentzForm_comm]; exact (hgram r hr).2.2.2.2.1
        have hNTr : TauCeti.lorentzForm (Ng r) (Tg r) = 0 := by
          rw [TauCeti.lorentzForm_comm]; exact (hgram r hr).2.2.2.2.2
        rwa [hNXr, hNTr, neg_zero, zero_smul, zero_smul, zero_add, zero_add] at hd_r
    have hf_sq : ∀ r ∈ I, f r ^ 2 = 1 := fun r hr ↦ by
      have h1 := (hgram r hr).2.2.1; conv_lhs at h1 => rw [hf_dec r hr]
      rw [lorentzForm_smul_left, map_smul, smul_eq_mul,
        TauCeti.Hyperboloid.lorentzForm_lorentzCross_self,
        (hgram r hr).2.2.2.1, (hgram r hr).1, (hgram r hr).2.1] at h1
      nlinarith [h1]
    have hfs_pos : 0 < f s := pos_of_continuousOn_ne_zero (f := f) hψ.convex hψ.zero_mem
      (fun r hr ↦ (hasDerivAt_lorentzForm (hNg_d r hr)
        (hasDerivAt_lorentzCross (hXg_d r hr) (hTg_d r hr))).continuousAt.continuousWithinAt)
      (by
        change 0 < TauCeti.lorentzForm (Ng 0) (TauCeti.Hyperboloid.lorentzCross (Xg 0) (Tg 0))
        rw [hX0, hT0, hN0, hcross0]; dsimp [N₀, e2]
        rw [A₀.map_lorentzForm, lorentzForm_mkMinkowski3]; norm_num)
      (fun r hr hr0 ↦ by have h := hf_sq r hr; rw [hr0] at h; norm_num at h) hs
    have hfs1 : f s = 1 := (sq_eq_one_iff.mp (hf_sq s hs)).resolve_right (by linarith)
    rw [normalVec_def, hX_val s hs, hT_eq s hs, hf_dec s hs, hfs1, one_smul]
  have hk_eq : ∀ s ∈ I, geodesicCurv X s = a * (ψ s).2.1 := fun s hs ↦ by
    have hdT : HasDerivAt (tangentVec X) (k s • Ng s + Xg s) s :=
      (hTg_d s hs).congr_of_eventuallyEq (by
        filter_upwards [hψ.isOpen.mem_nhds hs] with r hr; exact hT_eq r hr)
    rw [geodesicCurv_def, hdT.deriv, hN_eq s hs, lorentzForm_add_left, lorentzForm_smul_left,
      (hgram s hs).2.2.1, (hgram s hs).2.2.2.2.1]
    dsimp [k]; ring
  have hproj_eq : ∀ s ∈ I, frameProjCurve X (canonVec i) s = ψ s := by
    let V : ℝ → Minkowski3 := fun r ↦ -(ψ r).1 • Xg r + (ψ r).2.1 • Tg r + (ψ r).2.2 • Ng r
    have hVd : ∀ r ∈ I, HasDerivWithinAt V 0 I r := fun r hr ↦ by
      refine ((((hψ.hasDerivAt_alpha hr).neg.smul (hXg_d r hr)).add
        ((hψ.hasDerivAt_tau hr).smul (hTg_d r hr))).add
        ((hψ.hasDerivAt_eta hr).smul (hNg_d r hr))).congr_deriv (by
          dsimp [k]; ext <;>
            (simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply]; ring)) |>.hasDerivWithinAt
    have hV_const : ∀ s ∈ I, V s = canonVec i := fun s hs ↦ by
      have hc := hψ.convex.is_const_of_fderivWithin_eq_zero
        (fun r hr ↦ (hVd r hr).differentiableWithinAt)
        (fun r hr ↦ by
          rw [(hVd r hr).hasFDerivWithinAt.fderivWithin (hψ.isOpen.uniqueDiffWithinAt hr)]; simp)
        hs hψ.zero_mem
      rw [hc]; dsimp [V]; rw [hX0, hT0, hN0]; exact hcomb0
    intro s hs
    obtain ⟨hXX, hTT, hNN, hXT, hXN, hTN⟩ := hgram s hs
    have hTX : TauCeti.lorentzForm (Tg s) (Xg s) = 0 := by rw [TauCeti.lorentzForm_comm]; exact hXT
    have hNX : TauCeti.lorentzForm (Ng s) (Xg s) = 0 := by rw [TauCeti.lorentzForm_comm]; exact hXN
    have hNT : TauCeti.lorentzForm (Ng s) (Tg s) = 0 := by rw [TauCeti.lorentzForm_comm]; exact hTN
    rw [frameProjCurve_def, hX_val s hs, hT_eq s hs, hN_eq s hs, ← hV_const s hs]; dsimp [V]
    exact Prod.ext (by simp only [map_add, map_smul, smul_eq_mul, hXX, hXT, hXN]; ring)
      (Prod.ext (by simp only [map_add, map_smul, smul_eq_mul, hTX, hTT, hTN]; ring)
        (by simp only [map_add, map_smul, smul_eq_mul, hNX, hNT, hNN]; ring))
  have hsoliton : IsCSFSoliton X I := by
    rw [soliton_iff_exists_vec hX_arc]
    refine ⟨a • canonVec i, smul_ne_zero ha.ne' (canonVec_ne_zero i), fun s hs ↦ ?_⟩
    rw [map_smul, smul_eq_mul, ← frameProjCurve_snd_fst, hproj_eq s hs, hk_eq s hs]
  refine ⟨X, hX_arc, hsoliton, hk_eq, hproj_eq, fun Y hY hkY ↦ ?_⟩
  exact exists_lorentzGroup_det_one_of_geodesicCurv_eq hX_arc hY hψ.zero_mem
    (fun s hs ↦ (hkY s hs).trans (hk_eq s hs).symm)

/-- **Erratum counterexample for Proposition `p2` (timelike case)**: the maximal solution `ψ` of
`solitonODE 1` starting at `(-1, 0, 0)` satisfies `-\alpha(0)^2 + \tau(0)^2 + \eta(0)^2 = -1`,
yet no curve `X : ℝ → Hyp2` can satisfy `\langle X(0), e_1 \rangle_L = \alpha(0)`. -/
theorem erratum_prop_p2_timelike_counterexample :
    ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ),
      IsSolitonODESol 1 ψ I ∧
      -(ψ 0).1 ^ 2 + (ψ 0).2.1 ^ 2 + (ψ 0).2.2 ^ 2 = -1 ∧
      ¬ ∃ X : ℝ → Hyp2, TauCeti.lorentzForm (X 0 : Minkowski3) canonVec1 = (ψ 0).1 := by
  obtain ⟨I, ψ, hψ0, hmax, _⟩ := exists_isMaximalSolitonODESol 1 (-1, 0, 0)
  rw [isMaximalSolitonODESol_def] at hmax
  refine ⟨I, ψ, hmax.1, by rw [hψ0]; norm_num, ?_⟩
  rintro ⟨X, hX⟩
  have hpos := (lorentzForm_hyp2_canonVec1 (X 0)).2
  rw [hX, hψ0] at hpos; norm_num at hpos

/-- **Erratum counterexample for Proposition `p2` (lightlike case)**: the constant solution
`ψ(s) = (0, 0, 0)` of `solitonODE 1` on `ℝ` satisfies `-\alpha(0)^2 + \tau(0)^2 + \eta(0)^2 = 0`,
yet no curve `X : ℝ → Hyp2` can satisfy `\langle X(0), e_2 \rangle_L = 0`. -/
theorem erratum_prop_p2_lightlike_counterexample :
    IsSolitonODESol 1 (fun _ ↦ (0, 0, 0)) univ ∧
      -(0 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 0 ∧
      ¬ ∃ X : ℝ → Hyp2, TauCeti.lorentzForm (X 0 : Minkowski3) canonVec2 = 0 := by
  refine ⟨isSolitonODESol_const_eta 1 0 isOpen_univ convex_univ (mem_univ 0), by norm_num, ?_⟩
  rintro ⟨X, hX⟩
  linarith [(lorentzForm_hyp2_canonVec2 (X 0)).2]

/-! ### Proposition `pex`: Explicit Horocycle Solitons (`l > 0`) -/

/-- Explicit ambient horocycle curve `X(s) = ((1 + l² + s²)/(2l), (l² - 1 - s²)/(2l), -s)`. -/
def horocycleSolitonNeg (l s : ℝ) : Minkowski3 :=
  mkMinkowski3 ((1 + l ^ 2 + s ^ 2) / (2 * l)) ((l ^ 2 - 1 - s ^ 2) / (2 * l)) (-s)

lemma horocycleSolitonNeg_def (l s : ℝ) :
    horocycleSolitonNeg l s =
      mkMinkowski3 ((1 + l ^ 2 + s ^ 2) / (2 * l)) ((l ^ 2 - 1 - s ^ 2) / (2 * l)) (-s) := by rfl

/-- Ambient horocycle curve `\overline{X}(s) = ((1 + l² + s²)/(2l), (l² - 1 - s²)/(2l), s)`. -/
def horocycleSolitonPos (l s : ℝ) : Minkowski3 :=
  mkMinkowski3 ((1 + l ^ 2 + s ^ 2) / (2 * l)) ((l ^ 2 - 1 - s ^ 2) / (2 * l)) s

lemma horocycleSolitonPos_def (l s : ℝ) :
    horocycleSolitonPos l s =
      mkMinkowski3 ((1 + l ^ 2 + s ^ 2) / (2 * l)) ((l ^ 2 - 1 - s ^ 2) / (2 * l)) s := by rfl

/-- For `l > 0`, `horocycleSolitonNeg l s` lies on the upper hyperboloid `Hyp2`. -/
theorem horocycleSolitonNeg_mem_hyp2 {l : ℝ} (hl : 0 < l) (s : ℝ) :
    horocycleSolitonNeg l s ∈ Hyp2 := by
  rw [TauCeti.mem_hyperboloid]
  refine ⟨by rw [horocycleSolitonNeg_def, mkMinkowski3_fst]; positivity, ?_⟩
  have hform : TauCeti.lorentzForm (horocycleSolitonNeg l s) (horocycleSolitonNeg l s) = -1 := by
    rw [horocycleSolitonNeg_def, lorentzForm_mkMinkowski3]; field_simp [hl.ne']; ring
  rw [TauCeti.lorentzForm_self] at hform; linarith

/-- For `l > 0`, `horocycleSolitonPos l s` lies on the upper hyperboloid `Hyp2`. -/
theorem horocycleSolitonPos_mem_hyp2 {l : ℝ} (hl : 0 < l) (s : ℝ) :
    horocycleSolitonPos l s ∈ Hyp2 := by
  rw [TauCeti.mem_hyperboloid]
  refine ⟨by rw [horocycleSolitonPos_def, mkMinkowski3_fst]; positivity, ?_⟩
  have hform : TauCeti.lorentzForm (horocycleSolitonPos l s) (horocycleSolitonPos l s) = -1 := by
    rw [horocycleSolitonPos_def, lorentzForm_mkMinkowski3]; field_simp [hl.ne']; ring
  rw [TauCeti.lorentzForm_self] at hform; linarith

/-- `Hyp2`-valued horocycle soliton curve corresponding to `ψ(s) = (-s, -1, -s)` for `l > 0`. -/
def horocycleSolitonNegHyp2 {l : ℝ} (hl : 0 < l) (s : ℝ) : Hyp2 :=
  ⟨horocycleSolitonNeg l s, horocycleSolitonNeg_mem_hyp2 hl s⟩

/-- `Hyp2`-valued horocycle soliton curve for `\overline{ψ}(s) = (s, 1, -s)` (`l > 0`). -/
def horocycleSolitonPosHyp2 {l : ℝ} (hl : 0 < l) (s : ℝ) : Hyp2 :=
  ⟨horocycleSolitonPos l s, horocycleSolitonPos_mem_hyp2 hl s⟩

@[simp] theorem coe_horocycleSolitonNegHyp2 {l : ℝ} (hl : 0 < l) (s : ℝ) :
    (horocycleSolitonNegHyp2 hl s : Minkowski3) = horocycleSolitonNeg l s := by rfl

@[simp] theorem coe_horocycleSolitonPosHyp2 {l : ℝ} (hl : 0 < l) (s : ℝ) :
    (horocycleSolitonPosHyp2 hl s : Minkowski3) = horocycleSolitonPos l s := by rfl

/-- **Proposition `pex`**: for `l > 0`, `ψ(s) = (-s, -1, -s)` and `\overline{ψ}(s) = (s, 1, -s)`
are maximal solutions of `solitonODE 1` on `ℝ` starting in `invariantS`, and
`horocycleSolitonNegHyp2 hl` and `horocycleSolitonPosHyp2 hl` are arc-length CSF solitons on `ℝ`
with constant curvatures `-1` and `1` and frame projections `ψ` and `\overline{ψ}` along
`canonVec3`. -/
theorem prop_pex {l : ℝ} (hl : 0 < l) :
    (IsMaximalSolitonODESol 1 (fun s ↦ (-s, -1, -s)) univ ∧ (0, -1, 0) ∈ invariantS) ∧
    (IsMaximalSolitonODESol 1 (fun s ↦ (s, 1, -s)) univ ∧ (0, 1, 0) ∈ invariantS) ∧
    (IsArcLengthCurve (horocycleSolitonNegHyp2 hl) univ ∧
      IsCSFSoliton (horocycleSolitonNegHyp2 hl) univ ∧
      (∀ s, geodesicCurv (horocycleSolitonNegHyp2 hl) s = -1) ∧
      (∀ s, frameProjCurve (horocycleSolitonNegHyp2 hl) canonVec3 s = (-s, -1, -s))) ∧
    (IsArcLengthCurve (horocycleSolitonPosHyp2 hl) univ ∧
      IsCSFSoliton (horocycleSolitonPosHyp2 hl) univ ∧
      (∀ s, geodesicCurv (horocycleSolitonPosHyp2 hl) s = 1) ∧
      (∀ s, frameProjCurve (horocycleSolitonPosHyp2 hl) canonVec3 s = (s, 1, -s))) := by
  have hmax_neg : IsMaximalSolitonODESol 1 (fun s ↦ (-s, -1, -s)) univ := by
    have h := isMaximalSolitonODESol_linear (Or.inr rfl) 0
    rwa [show (fun s : ℝ ↦ ((-1 : ℝ) * s + 0, (-1 : ℝ), -s - (-1) * 0)) =
      fun s ↦ (-s, -1, -s) by funext s; ring_nf] at h
  have hmax_pos : IsMaximalSolitonODESol 1 (fun s ↦ (s, 1, -s)) univ := by
    have h := isMaximalSolitonODESol_linear (Or.inl rfl) 0
    rwa [show (fun s : ℝ ↦ ((1 : ℝ) * s + 0, (1 : ℝ), -s - 1 * 0)) =
      fun s ↦ (s, 1, -s) by funext s; ring_nf] at h
  let Xneg := horocycleSolitonNegHyp2 hl
  have hXneg_d : ∀ s, HasDerivAt (fun r ↦ (Xneg r : Minkowski3))
      (mkMinkowski3 (s / l) (-s / l) (-1)) s := fun s ↦ by
    rw [show (fun r ↦ (Xneg r : Minkowski3)) = horocycleSolitonNeg l from
      funext fun r ↦ coe_horocycleSolitonNegHyp2 hl r, hasDerivAt_minkowski3_iff]
    refine ⟨(((hasDerivAt_const s (1 + l ^ 2)).add ((hasDerivAt_id' s).pow 2)).div_const
        (2 * l)).congr_deriv (by simp only [mkMinkowski3_fst]; field_simp [hl.ne']; ring),
      (((hasDerivAt_const s (l ^ 2 - 1)).sub ((hasDerivAt_id' s).pow 2)).div_const
        (2 * l)).congr_deriv (by simp only [mkMinkowski3_snd_zero]; field_simp [hl.ne']; ring),
      (hasDerivAt_id' s).neg⟩
  have hTneg : ∀ s, tangentVec Xneg s = mkMinkowski3 (s / l) (-s / l) (-1) := fun s ↦ by
    rw [tangentVec_def]; exact (hXneg_d s).deriv
  have hXneg_c2 : ContDiffOn ℝ 2 (fun s ↦ (Xneg s : Minkowski3)) univ := by
    have c1 : ContDiff ℝ 2 (fun s : ℝ ↦ (1 + l ^ 2 + s ^ 2) / (2 * l)) :=
      (contDiff_const.add (contDiff_id.pow 2)).div_const (2 * l)
    have c2 : ContDiff ℝ 2 (fun s : ℝ ↦ (l ^ 2 - 1 - s ^ 2) / (2 * l)) :=
      (contDiff_const.sub (contDiff_id.pow 2)).div_const (2 * l)
    exact (minkowski3Equiv.symm.contDiff.comp
      (c1.prodMk (c2.prodMk contDiff_id.neg))).contDiffOn.congr
      (fun s _ ↦ by simp [Xneg, horocycleSolitonNeg_def])
  have hXneg_arc : IsArcLengthCurve Xneg univ := by
    rw [isArcLengthCurve_def]
    refine ⟨isOpen_univ, convex_univ, ⟨0, mem_univ 0⟩, hXneg_c2, fun s _ ↦ ?_⟩
    rw [← tangentVec_def, hTneg s, lorentzForm_mkMinkowski3]; field_simp [hl.ne']; ring
  have hNneg : ∀ s, normalVec Xneg s =
      mkMinkowski3 ((l ^ 2 - 1 + s ^ 2) / (2 * l)) ((1 + l ^ 2 - s ^ 2) / (2 * l)) (-s) :=
    fun s ↦ by
      rw [normalVec_def, coe_horocycleSolitonNegHyp2, horocycleSolitonNeg_def, hTneg s,
        lorentzCross_eq_mkMinkowski3]
      apply minkowski3_ext <;>
        (simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one];
          field_simp [hl.ne']; ring)
  have hk_neg : ∀ s, geodesicCurv Xneg s = -1 := fun s ↦ by
    have hdT : HasDerivAt (tangentVec Xneg) (mkMinkowski3 (1 / l) (-1 / l) 0) s := by
      rw [show tangentVec Xneg = fun r ↦ mkMinkowski3 (r / l) (-r / l) (-1) from funext hTneg,
        hasDerivAt_minkowski3_iff]
      exact ⟨(hasDerivAt_id' s).div_const l, (hasDerivAt_id' s).neg.div_const l,
        hasDerivAt_const s (-1)⟩
    rw [geodesicCurv_def, hdT.deriv, hNneg s, lorentzForm_mkMinkowski3]; field_simp [hl.ne']; ring
  have hproj_neg : ∀ s, frameProjCurve Xneg canonVec3 s = (-s, -1, -s) := fun s ↦ by
    rw [frameProjCurve_def, coe_horocycleSolitonNegHyp2, horocycleSolitonNeg_def, hTneg s, hNneg s,
      canonVec3_def, lorentzForm_mkMinkowski3, lorentzForm_mkMinkowski3, lorentzForm_mkMinkowski3]
    simp
  have hsol_neg : IsCSFSoliton Xneg univ := by
    rw [soliton_iff_exists_vec hXneg_arc]
    refine ⟨canonVec3, canonVec_two ▸ canonVec_ne_zero 2, fun s _ ↦ ?_⟩
    rw [← frameProjCurve_snd_fst, hproj_neg s, hk_neg s]
  let Xpos := horocycleSolitonPosHyp2 hl
  have hXpos_eq : Xpos = fun s ↦ hyperboloidMapLorentz reflectSnd1 (Xneg s) := by
    funext s; apply Subtype.ext
    rw [coe_horocycleSolitonPosHyp2, coe_hyperboloidMapLorentz, coe_horocycleSolitonNegHyp2,
      horocycleSolitonPos_def, horocycleSolitonNeg_def, reflectSnd1_apply]; simp
  obtain ⟨hXpos_arc, hTpos, hNpos, hkpos⟩ :=
    hXneg_arc.comp_lorentzGroup_det_neg_one reflectSnd1 lorentzDet_reflectSnd1
  rw [← hXpos_eq] at hXpos_arc hTpos hNpos hkpos
  have hsol_pos : IsCSFSoliton Xpos univ := by
    rw [hXpos_eq]; exact hsol_neg.comp_lorentzGroup hXneg_arc reflectSnd1
  have hk_pos : ∀ s, geodesicCurv Xpos s = 1 := fun s ↦ by
    rw [hkpos s (mem_univ s), hk_neg s]; norm_num
  have hrefl_c3 : ∀ u : Minkowski3,
      TauCeti.lorentzForm (reflectSnd1 u) canonVec3 = -TauCeti.lorentzForm u canonVec3 :=
    fun u ↦ by
      have hc3 : canonVec3 = reflectSnd1 (-canonVec3) := by
        rw [canonVec3_def]; apply minkowski3_ext <;> simp [reflectSnd1_apply]
      conv_lhs => rw [hc3]
      rw [reflectSnd1.map_lorentzForm, map_neg]
  have hproj_pos : ∀ s, frameProjCurve Xpos canonVec3 s = (s, 1, -s) := fun s ↦ by
    have hn1 := (frameProjCurve_fst Xneg canonVec3 s).symm.trans (congrArg Prod.fst (hproj_neg s))
    have hn2 := (frameProjCurve_snd_fst Xneg canonVec3 s).symm.trans
      (congrArg (fun p ↦ p.2.1) (hproj_neg s))
    have hn3 := (frameProjCurve_snd_snd Xneg canonVec3 s).symm.trans
      (congrArg (fun p ↦ p.2.2) (hproj_neg s))
    rw [frameProjCurve_def, show (Xpos s : Minkowski3) = reflectSnd1 (Xneg s : Minkowski3) by
      rw [hXpos_eq, coe_hyperboloidMapLorentz], hTpos s (mem_univ s), hNpos s (mem_univ s),
      lorentzForm_neg_left, hrefl_c3, hrefl_c3, hrefl_c3, hn1, hn2, hn3]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  exact ⟨⟨hmax_neg, by simp [mem_invariantS_iff]⟩, ⟨hmax_pos, by simp [mem_invariantS_iff]⟩,
    ⟨hXneg_arc, hsol_neg, hk_neg, hproj_neg⟩, ⟨hXpos_arc, hsol_pos, hk_pos, hproj_pos⟩⟩

end

end Papers.arxiv_2101_07916
