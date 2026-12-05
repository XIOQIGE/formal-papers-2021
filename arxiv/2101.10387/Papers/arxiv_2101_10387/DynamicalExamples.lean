module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjeeva Balasuriya, Erik Bollt, "Globally
   optimal stretching foliations of dynamical systems reveal the organizing skeleton of
   intensive instabilities", arXiv:2101.10387 (v1), https://arxiv.org/abs/2101.10387. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
public import Papers.arxiv_2101_10387.AngleFields

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dynamical System Examples, Degenerate Singularity Analysis, and Explicit Witness Maps

Concrete smooth dynamical models (`henonMap`, `henonIter`, `henonClassicalFour`, `doubleGyreG`,
`doubleGyreGx`, `doubleGyreVelocity`, `doubleGyreDomain`, `chirikovMap`, `chirikovIter`,
`chirikovDomain`, `chirikovTriplePoint`) and polynomial witness maps (`rightHandedModelMap`,
`leftHandedModelMap`, `unitSquareOpens`, `openSquareNegOneOne`, `branchCutCrossingMap`) on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms. Corresponds to
`optimize_stretching_012531.tex` (`arXiv:2101.10387v1`), Section 7
(``, lines 917--1208) and Remarks/Properties ``,
``, and ``.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2101_10387
open EuclideanGeometry (planarPoint unitDir norm_unitDir unitDir_zero planarMeasurableEquiv
  volume_preserving_planarMeasurableEquiv planarPoint_apply_zero planarPoint_apply_one)
private abbrev P2 := EuclideanSpace ℝ (Fin 2)

private lemma planar_ext {u v : P2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption
private lemma contDiff_coord {n : WithTop ℕ∞} (i : Fin 2) : ContDiff ℝ n (fun p : P2 ↦ p i) :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : P2 →L[ℝ] ℝ).contDiff
private lemma contDiff_planarPoint_mk {n : WithTop ℕ∞} {u v : P2 → ℝ}
    (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun p ↦ planarPoint (u p) (v p)) := by
  have heq : (fun p ↦ planarPoint (u p) (v p)) =
      fun p ↦ u p • planarPoint 1 0 + v p • planarPoint 0 1 := by ext p i; fin_cases i <;> simp
  exact heq ▸ (hu.smul contDiff_const).add (hv.smul contDiff_const)
private lemma contDiff_iterate {n : WithTop ℕ∞} {F : P2 → P2} (hF : ContDiff ℝ n F) :
    ∀ m : ℕ, ContDiff ℝ n (F^[m])
  | 0 => contDiff_id
  | m + 1 => Function.iterate_succ' F m ▸ hF.comp (contDiff_iterate hF m)
private lemma hasDerivAt_planarPoint_fst (x y : ℝ) :
    HasDerivAt (fun t ↦ planarPoint t y) (planarPoint 1 0) x := by
  convert ((hasDerivAt_id x).smul_const (planarPoint 1 0)).add_const (y • planarPoint 0 1)
    using 1 <;> [(ext t i; fin_cases i <;> simp); simp]
private lemma hasDerivAt_planarPoint_snd (x y : ℝ) :
    HasDerivAt (fun t ↦ planarPoint x t) (planarPoint 0 1) y := by
  convert ((hasDerivAt_id y).smul_const (planarPoint 0 1)).const_add (x • planarPoint 1 0)
    using 1 <;> [(ext t i; fin_cases i <;> simp); simp]
private lemma fderiv_planar_scalar_e0 {φ : P2 → ℝ} {p : P2} {d : ℝ} (hφ : DifferentiableAt ℝ φ p)
    (hd : HasDerivAt (fun x ↦ φ (planarPoint x (p 1))) d (p 0)) :
    fderiv ℝ φ p (planarPoint 1 0) = d := by
  have hf : HasFDerivAt φ (fderiv ℝ φ p) (planarPoint (p 0) (p 1)) := by
    convert hφ.hasFDerivAt; exact planar_ext (by simp) (by simp)
  exact (hf.comp_hasDerivAt (p 0) (hasDerivAt_planarPoint_fst _ _)).unique hd
private lemma fderiv_planar_scalar_e1 {φ : P2 → ℝ} {p : P2} {d : ℝ} (hφ : DifferentiableAt ℝ φ p)
    (hd : HasDerivAt (fun y ↦ φ (planarPoint (p 0) y)) d (p 1)) :
    fderiv ℝ φ p (planarPoint 0 1) = d := by
  have hf : HasFDerivAt φ (fderiv ℝ φ p) (planarPoint (p 0) (p 1)) := by
    convert hφ.hasFDerivAt; exact planar_ext (by simp) (by simp)
  exact (hf.comp_hasDerivAt (p 1) (hasDerivAt_planarPoint_snd _ _)).unique hd
private lemma fderiv_planar_scalar_apply (φ : P2 → ℝ) (p w : P2) :
    fderiv ℝ φ p w = w 0 * fderiv ℝ φ p (planarPoint 1 0) +
      w 1 * fderiv ℝ φ p (planarPoint 0 1) := by
  conv_lhs => rw [show w = w 0 • planarPoint 1 0 + w 1 • planarPoint 0 1 from
    planar_ext (by simp) (by simp)]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
private lemma fderiv_coord_e0 {F : P2 → P2} {p : P2} {d : ℝ} (hF : DifferentiableAt ℝ F p)
    (i : Fin 2) (hd : HasDerivAt (fun x ↦ F (planarPoint x (p 1)) i) d (p 0)) :
    fderiv ℝ F p (planarPoint 1 0) i = d := by
  have hc := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : P2 →L[ℝ] ℝ).hasFDerivAt.comp p hF.hasFDerivAt
  exact (DFunLike.congr_fun hc.fderiv _).symm.trans <|
    fderiv_planar_scalar_e0 hc.differentiableAt hd
private lemma fderiv_coord_e1 {F : P2 → P2} {p : P2} {d : ℝ} (hF : DifferentiableAt ℝ F p)
    (i : Fin 2) (hd : HasDerivAt (fun y ↦ F (planarPoint (p 0) y) i) d (p 1)) :
    fderiv ℝ F p (planarPoint 0 1) i = d := by
  have hc := (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : P2 →L[ℝ] ℝ).hasFDerivAt.comp p hF.hasFDerivAt
  exact (DFunLike.congr_fun hc.fderiv _).symm.trans <|
    fderiv_planar_scalar_e1 hc.differentiableAt hd

private lemma fderiv_comp_partials {G F : P2 → P2} {p : P2} (hG : DifferentiableAt ℝ G (F p))
    (hF : DifferentiableAt ℝ F p) :
    partialUx (G ∘ F) p = partialUx G (F p) * partialUx F p + partialUy G (F p) * partialVx F p ∧
      partialUy (G ∘ F) p =
        partialUx G (F p) * partialUy F p + partialUy G (F p) * partialVy F p ∧
      partialVx (G ∘ F) p =
        partialVx G (F p) * partialUx F p + partialVy G (F p) * partialVx F p ∧
      partialVy (G ∘ F) p =
        partialVx G (F p) * partialUy F p + partialVy G (F p) * partialVy F p := by
  have hd : ∀ w : P2, fderiv ℝ F p w =
      (fderiv ℝ F p w 0) • planarPoint 1 0 + (fderiv ℝ F p w 1) • planarPoint 0 1 := fun w ↦ by
    apply planar_ext <;> simp
  simp only [partialUx_def, partialUy_def, partialVx_def, partialVy_def, fderiv_comp p hG hF,
    ContinuousLinearMap.comp_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    conv_lhs => rw [hd]
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring }
private lemma detFDeriv_comp {G F : P2 → P2} {p : P2} (hG : DifferentiableAt ℝ G (F p))
    (hF : DifferentiableAt ℝ F p) : detFDeriv (G ∘ F) p = detFDeriv G (F p) * detFDeriv F p := by
  rcases fderiv_comp_partials hG hF with ⟨hux, huy, hvx, hvy⟩
  rw [detFDeriv_def, hux, huy, hvx, hvy, detFDeriv_def, detFDeriv_def]; ring
private lemma partials_id (p : P2) :
    partialUx (id : P2 → P2) p = 1 ∧ partialUy (id : P2 → P2) p = 0 ∧
      partialVx (id : P2 → P2) p = 0 ∧ partialVy (id : P2 → P2) p = 1 := by
  have hid : (id : P2 → P2) = ⇑(ContinuousLinearMap.id ℝ P2) := rfl
  rw [hid, partialUx_continuousLinearMap, partialUy_continuousLinearMap,
    partialVx_continuousLinearMap, partialVy_continuousLinearMap]; simp
private lemma isOpen_openRect (a b c d : ℝ) :
    IsOpen {p : P2 | p 0 ∈ Set.Ioo a b ∧ p 1 ∈ Set.Ioo c d} :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).isOpen_preimage _ isOpen_Ioo).inter
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).isOpen_preimage _ isOpen_Ioo)
private lemma volume_openRect (a b c d : ℝ) :
    volume {p : P2 | p 0 ∈ Set.Ioo a b ∧ p 1 ∈ Set.Ioo c d} =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  have hpre : {p : P2 | p 0 ∈ Set.Ioo a b ∧ p 1 ∈ Set.Ioo c d} =
      planarMeasurableEquiv ⁻¹' (Set.Ioo a b ×ˢ Set.Ioo c d) := by ext p; simp
  rw [hpre, volume_preserving_planarMeasurableEquiv.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

/-! ### Section 1: Hénon Map and Iterates -/

section HenonMap
variable (a b : ℝ) (p : EuclideanSpace ℝ (Fin 2))

/-- The planar Hénon map $\mathfrak{H}_{a, b}(x, y) = (1 - a x^2 + y, \; b x)$. -/
noncomputable def henonMap : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (1 - a * p 0 ^ 2 + p 1) (b * p 0)
/-- Definitional unfolding of `henonMap`. -/
theorem henonMap_def : henonMap a b p = planarPoint (1 - a * p 0 ^ 2 + p 1) (b * p 0) := by rfl
/-- First coordinate of `henonMap`. -/
@[simp, grind =] theorem henonMap_apply_zero : henonMap a b p 0 = 1 - a * p 0 ^ 2 + p 1 := by
  simp [henonMap_def]
/-- Second coordinate of `henonMap`. -/
@[simp, grind =] theorem henonMap_apply_one : henonMap a b p 1 = b * p 0 := by simp [henonMap_def]

/-- The $n$-fold iterate $\mathfrak{H}_{a, b}^n$ of the Hénon map. -/
noncomputable def henonIter (n : ℕ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  (henonMap a b)^[n]
/-- Definitional unfolding of `henonIter`. -/
theorem henonIter_def (n : ℕ) : henonIter a b n = (henonMap a b)^[n] := by rfl
/-- Classical fourth iterate $\mathfrak{H}_{7/5, 3/10}^4$ ($a = 1.4$, $b = 0.3$, $n = 4$). -/
noncomputable def henonClassicalFour : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  henonIter (7 / 5) (3 / 10) 4
/-- Definitional unfolding of `henonClassicalFour`. -/
theorem henonClassicalFour_def : henonClassicalFour = henonIter (7 / 5) (3 / 10) 4 := by rfl

/-- `henonMap a b` is $C^2$-smooth on `ℝ²`. -/
theorem contDiff_henonMap : ContDiff ℝ 2 (henonMap a b) :=
  (contDiff_planarPoint_mk (n := (⊤ : ℕ∞))
    ((contDiff_const.sub (contDiff_const.mul ((contDiff_coord 0).pow 2))).add (contDiff_coord 1))
    (contDiff_const.mul (contDiff_coord 0))).of_le (by decide)
/-- Every iterate `henonIter a b n` is $C^2$-smooth on `ℝ²`. -/
theorem contDiff_henonIter (n : ℕ) : ContDiff ℝ 2 (henonIter a b n) :=
  contDiff_iterate (contDiff_henonMap a b) n
private lemma differentiableAt_henonMap : DifferentiableAt ℝ (henonMap a b) p :=
  ((contDiff_henonMap a b).differentiable (by decide)).differentiableAt

/-- Partial derivative $u_x = -2 a x$ of `henonMap a b`. -/
@[simp] theorem partialUx_henonMap : partialUx (henonMap a b) p = -2 * a * p 0 :=
  fderiv_coord_e0 (differentiableAt_henonMap a b p) 0 <| by
    convert (((hasDerivAt_pow 2 (p 0)).const_mul a).const_sub 1).add_const (p 1) using 1 <;>
      [(ext x; simp); ring]
/-- Partial derivative $u_y = 1$ of `henonMap a b`. -/
@[simp] theorem partialUy_henonMap : partialUy (henonMap a b) p = 1 :=
  fderiv_coord_e1 (differentiableAt_henonMap a b p) 0 <| by
    convert (hasDerivAt_id (p 1)).const_add (1 - a * p 0 ^ 2) using 1; ext y; simp
/-- Partial derivative $v_x = b$ of `henonMap a b`. -/
@[simp] theorem partialVx_henonMap : partialVx (henonMap a b) p = b :=
  fderiv_coord_e0 (differentiableAt_henonMap a b p) 1 <| by
    convert (hasDerivAt_id (p 0)).const_mul b using 1 <;> [(ext x; simp); ring]
/-- Partial derivative $v_y = 0$ of `henonMap a b`. -/
@[simp] theorem partialVy_henonMap : partialVy (henonMap a b) p = 0 :=
  fderiv_coord_e1 (differentiableAt_henonMap a b p) 1 <| by
    convert hasDerivAt_const (p 1) (b * p 0) using 1; ext y; simp

/-- Constant Jacobian determinant $\det D\mathfrak{H}_{a, b}(p) = -b$. -/
@[simp] theorem detFDeriv_henonMap : detFDeriv (henonMap a b) p = -b := by
  rw [detFDeriv_def, partialUx_henonMap, partialUy_henonMap, partialVx_henonMap,
    partialVy_henonMap]; ring
private lemma detFDeriv_id : detFDeriv (id : P2 → P2) p = 1 := by
  rcases partials_id p with ⟨hux, huy, hvx, hvy⟩; rw [detFDeriv_def, hux, huy, hvx, hvy]; ring
/-- Jacobian determinant of the $n$-th Hénon iterate equals $(-b)^n$. -/
@[simp] theorem detFDeriv_henonIter (n : ℕ) : detFDeriv (henonIter a b n) p = (-b) ^ n := by
  induction n generalizing p with
  | zero => simp [henonIter_def, detFDeriv_id]
  | succ m ih =>
    rw [henonIter_def, Function.iterate_succ', ← henonIter_def,
      detFDeriv_comp (differentiableAt_henonMap a b _)
        (((contDiff_henonIter a b m).differentiable (by decide)).differentiableAt),
      detFDeriv_henonMap, ih, pow_succ']
/-- Non-area-preservation for classical parameters $(7/5, 3/10)$: $\det D\mathfrak{H} = -3/10$. -/
theorem detFDeriv_henonMap_classical_ne_unit :
    detFDeriv (henonMap (7 / 5) (3 / 10)) p = -(3 / 10) ∧
      |detFDeriv (henonMap (7 / 5) (3 / 10)) p| ≠ 1 := by
  rw [detFDeriv_henonMap]; exact ⟨by ring, by norm_num⟩

/-- Explicit anisotropy invariant $\phi(p) = (4 a^2 x^2 + b^2 - 1) / 2$ of `henonMap a b`. -/
theorem stretchingPhi_henonMap :
    stretchingPhi (henonMap a b) p = (4 * a ^ 2 * p 0 ^ 2 + b ^ 2 - 1) / 2 := by
  rw [stretchingPhi_def, partialUx_henonMap, partialUy_henonMap, partialVx_henonMap,
    partialVy_henonMap]; ring
/-- Explicit shear invariant $\psi(p) = -2 a x$ of `henonMap a b`. -/
theorem stretchingPsi_henonMap : stretchingPsi (henonMap a b) p = -2 * a * p 0 := by
  rw [stretchingPsi_def, partialUx_henonMap, partialUy_henonMap, partialVx_henonMap,
    partialVy_henonMap]; ring
/-- Whenever `a ≠ 0`, `planarPoint 1 0` lies in `remainingSet ⊤ (henonMap a b)`. -/
theorem planarPoint_one_zero_mem_remainingSet_henonMap {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    planarPoint 1 0 ∈ remainingSet ⊤ (henonMap a b) := by
  rw [mem_remainingSet_iff, stretchingPsi_henonMap, planarPoint_apply_zero]
  exact ⟨trivial, Or.inr (mul_ne_zero (mul_ne_zero (by norm_num) ha) one_ne_zero)⟩
/-- Whenever `a ≠ 0`, `remainingSet ⊤ (henonMap a b)` is nonempty. -/
theorem remainingSet_henonMap_nonempty {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (remainingSet ⊤ (henonMap a b)).Nonempty :=
  ⟨planarPoint 1 0, planarPoint_one_zero_mem_remainingSet_henonMap ha b⟩

/-- The classical fourth Hénon iterate `henonClassicalFour` is $C^2$-smooth on `ℝ²`. -/
theorem contDiff_henonClassicalFour : ContDiff ℝ 2 henonClassicalFour :=
  contDiff_henonIter (7 / 5) (3 / 10) 4

/-- Constant Jacobian determinant `81 / 10000` (hence non-area-preserving) of
`henonClassicalFour`. -/
theorem detFDeriv_henonClassicalFour (p : EuclideanSpace ℝ (Fin 2)) :
    detFDeriv henonClassicalFour p = 81 / 10000 ∧ |detFDeriv henonClassicalFour p| ≠ 1 := by
  rw [henonClassicalFour_def, detFDeriv_henonIter]
  norm_num

/-- Non-emptiness of `remainingSet ⊤ henonClassicalFour` (witnessed at `(0, 0)`). -/
theorem nonempty_remainingSet_henonClassicalFour :
    (remainingSet ⊤ henonClassicalFour).Nonempty := by
  refine ⟨0, (mem_remainingSet_iff _ _ _).mpr ⟨trivial, Or.inl ?_⟩⟩
  have hdiff1 : ∀ q : P2, DifferentiableAt ℝ (henonMap (7 / 5) (3 / 10)) q :=
    differentiableAt_henonMap (7 / 5) (3 / 10)
  have hdiff2 : ∀ q : P2,
      DifferentiableAt ℝ (henonMap (7 / 5) (3 / 10) ∘ henonMap (7 / 5) (3 / 10)) q :=
    fun q ↦ (hdiff1 (henonMap (7 / 5) (3 / 10) q)).comp q (hdiff1 q)
  have hp1 : henonMap (7 / 5) (3 / 10) 0 = planarPoint 1 0 := by
    apply planar_ext <;> simp
  have hp2 : (henonMap (7 / 5) (3 / 10) ∘ henonMap (7 / 5) (3 / 10)) 0 =
      planarPoint (-2 / 5) (3 / 10) := by
    change henonMap (7 / 5) (3 / 10) (henonMap (7 / 5) (3 / 10) 0) = _
    rw [hp1]; apply planar_ext <;> simp; norm_num
  have hp3 : henonMap (7 / 5) (3 / 10) (planarPoint (-2 / 5) (3 / 10)) =
      planarPoint (269 / 250) (-3 / 25) := by
    apply planar_ext <;> simp <;> norm_num
  rcases fderiv_comp_partials (hdiff1 (henonMap (7 / 5) (3 / 10) 0)) (hdiff1 0) with
    ⟨ux20, uy20, vx20, vy20⟩
  rw [hp1] at ux20 uy20 vx20 vy20
  simp only [partialUx_henonMap, partialUy_henonMap, partialVx_henonMap, partialVy_henonMap,
    PiLp.zero_apply, planarPoint_apply_zero] at ux20 uy20 vx20 vy20
  rcases fderiv_comp_partials (hdiff1 (henonMap (7 / 5) (3 / 10) (planarPoint (-2 / 5) (3 / 10))))
      (hdiff1 (planarPoint (-2 / 5) (3 / 10))) with
    ⟨ux2p, uy2p, vx2p, vy2p⟩
  rw [hp3] at ux2p uy2p vx2p vy2p
  simp only [partialUx_henonMap, partialUy_henonMap, partialVx_henonMap, partialVy_henonMap,
    planarPoint_apply_zero] at ux2p uy2p vx2p vy2p
  have hcomp4 : henonClassicalFour =
      (henonMap (7 / 5) (3 / 10) ∘ henonMap (7 / 5) (3 / 10)) ∘
        (henonMap (7 / 5) (3 / 10) ∘ henonMap (7 / 5) (3 / 10)) := by
    ext q i; simp [henonClassicalFour_def, henonIter_def]
  rw [hcomp4]
  rcases fderiv_comp_partials
      (hdiff2 ((henonMap (7 / 5) (3 / 10) ∘ henonMap (7 / 5) (3 / 10)) 0)) (hdiff2 0) with
    ⟨ux4, uy4, vx4, vy4⟩
  rw [hp2] at ux4 uy4 vx4 vy4
  simp only [ux20, uy20, vx20, vy20, ux2p, uy2p, vx2p, vy2p] at ux4 uy4 vx4 vy4
  rw [stretchingPhi_def, ux4, uy4, vx4, vy4]
  norm_num

end HenonMap

/-! ### Section 2: Double-Gyre Velocity Field -/

section DoubleGyre
variable (A ε ω t : ℝ) (p : EuclideanSpace ℝ (Fin 2))

/-- Horizontal modulation $g(x, t)$ of the double-gyre flow. -/
noncomputable def doubleGyreG (x : ℝ) : ℝ :=
  ε * Real.sin (ω * t) * x ^ 2 + (1 - 2 * ε * Real.sin (ω * t)) * x
/-- Definitional unfolding of `doubleGyreG`. -/
theorem doubleGyreG_def (x : ℝ) : doubleGyreG ε ω t x =
    ε * Real.sin (ω * t) * x ^ 2 + (1 - 2 * ε * Real.sin (ω * t)) * x := by rfl
/-- Spatial derivative $\frac{\partial g}{\partial x}(x, t)$ of `doubleGyreG`. -/
noncomputable def doubleGyreGx (x : ℝ) : ℝ :=
  2 * ε * Real.sin (ω * t) * x + (1 - 2 * ε * Real.sin (ω * t))
/-- Definitional unfolding of `doubleGyreGx`. -/
theorem doubleGyreGx_def (x : ℝ) :
    doubleGyreGx ε ω t x = 2 * ε * Real.sin (ω * t) * x + (1 - 2 * ε * Real.sin (ω * t)) := by rfl
/-- Nonautonomous double-gyre velocity field on $\mathbb{R}^2$. -/
noncomputable def doubleGyreVelocity : EuclideanSpace ℝ (Fin 2) :=
  planarPoint
    (-Real.pi * A * Real.sin (Real.pi * doubleGyreG ε ω t (p 0)) * Real.cos (Real.pi * p 1))
    (Real.pi * A * Real.cos (Real.pi * doubleGyreG ε ω t (p 0)) * Real.sin (Real.pi * p 1) *
      doubleGyreGx ε ω t (p 0))
/-- Definitional unfolding of `doubleGyreVelocity`. -/
theorem doubleGyreVelocity_def : doubleGyreVelocity A ε ω t p = planarPoint
    (-Real.pi * A * Real.sin (Real.pi * doubleGyreG ε ω t (p 0)) * Real.cos (Real.pi * p 1))
    (Real.pi * A * Real.cos (Real.pi * doubleGyreG ε ω t (p 0)) * Real.sin (Real.pi * p 1) *
      doubleGyreGx ε ω t (p 0)) := by rfl
/-- Horizontal component of `doubleGyreVelocity`. -/
@[simp, grind =] theorem doubleGyreVelocity_apply_zero : doubleGyreVelocity A ε ω t p 0 =
    -Real.pi * A * Real.sin (Real.pi * doubleGyreG ε ω t (p 0)) * Real.cos (Real.pi * p 1) := by
  simp [doubleGyreVelocity_def]
/-- Vertical component of `doubleGyreVelocity`. -/
@[simp, grind =] theorem doubleGyreVelocity_apply_one : doubleGyreVelocity A ε ω t p 1 =
    Real.pi * A * Real.cos (Real.pi * doubleGyreG ε ω t (p 0)) * Real.sin (Real.pi * p 1) *
      doubleGyreGx ε ω t (p 0) := by simp [doubleGyreVelocity_def]
/-- The open double-gyre rectangle $\Omega = (0, 2) \times (0, 1)$. -/
def doubleGyreDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{q | q 0 ∈ Set.Ioo 0 2 ∧ q 1 ∈ Set.Ioo 0 1}, isOpen_openRect 0 2 0 1⟩
/-- Underlying set of `doubleGyreDomain`. -/
theorem doubleGyreDomain_def : (doubleGyreDomain : Set (EuclideanSpace ℝ (Fin 2))) =
    {q | q 0 ∈ Set.Ioo 0 2 ∧ q 1 ∈ Set.Ioo 0 1} := by rfl
/-- Membership characterization for `doubleGyreDomain`. -/
@[simp, grind =] theorem mem_doubleGyreDomain_iff :
    p ∈ doubleGyreDomain ↔ p 0 ∈ Set.Ioo 0 2 ∧ p 1 ∈ Set.Ioo 0 1 := Iff.rfl
/-- `doubleGyreG ε ω t` has derivative `doubleGyreGx ε ω t x` at `x`. -/
theorem hasDerivAt_doubleGyreG (x : ℝ) :
    HasDerivAt (doubleGyreG ε ω t) (doubleGyreGx ε ω t x) x := by
  rw [doubleGyreGx_def]
  convert ((hasDerivAt_pow 2 x).const_mul (ε * Real.sin (ω * t))).add
    ((hasDerivAt_id x).const_mul (1 - 2 * ε * Real.sin (ω * t))) using 1 <;>
    [(ext y; simp [doubleGyreG_def]); ring]
/-- Boundary fixpoint `doubleGyreG ε ω t 0 = 0`. -/
@[simp] theorem doubleGyreG_zero : doubleGyreG ε ω t 0 = 0 := by rw [doubleGyreG_def]; ring
/-- Boundary fixpoint `doubleGyreG ε ω t 2 = 2`. -/
@[simp] theorem doubleGyreG_two : doubleGyreG ε ω t 2 = 2 := by rw [doubleGyreG_def]; ring
/-- `doubleGyreVelocity A ε ω t` is $C^2$-smooth on `ℝ²`. -/
theorem contDiff_doubleGyreVelocity : ContDiff ℝ 2 (doubleGyreVelocity A ε ω t) := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun q : P2 ↦ doubleGyreG ε ω t (q 0)) :=
    (contDiff_const.mul ((contDiff_coord 0).pow 2)).add (contDiff_const.mul (contDiff_coord 0))
  have hgx : ContDiff ℝ (⊤ : ℕ∞) (fun q : P2 ↦ doubleGyreGx ε ω t (q 0)) :=
    (contDiff_const.mul (contDiff_coord 0)).add contDiff_const
  exact (contDiff_planarPoint_mk (n := (⊤ : ℕ∞))
    ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hg))).mul
      (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord 1))))
    (((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul hg))).mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 1)))).mul
        hgx)).of_le (by decide)
/-- **Incompressibility of `doubleGyreVelocity`**: $\partial_x u_{\mathrm{dg}} +
\partial_y v_{\mathrm{dg}} = 0$ everywhere on $\mathbb{R}^2$. -/
theorem divergence_doubleGyreVelocity_eq_zero :
    partialUx (doubleGyreVelocity A ε ω t) p + partialVy (doubleGyreVelocity A ε ω t) p = 0 := by
  have hdiff : DifferentiableAt ℝ (doubleGyreVelocity A ε ω t) p :=
    ((contDiff_doubleGyreVelocity A ε ω t).differentiable (by decide)).differentiableAt
  have hx := (Real.hasDerivAt_sin _).comp (p 0)
    ((hasDerivAt_doubleGyreG ε ω t (p 0)).const_mul Real.pi)
  have hy : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y))
      (Real.cos (Real.pi * p 1) * Real.pi) (p 1) := by
    convert (Real.hasDerivAt_sin (Real.pi * p 1)).comp (p 1)
      ((hasDerivAt_id (p 1)).const_mul Real.pi) using 1 <;> [(ext y; simp); ring]
  rw [partialUx_def, partialVy_def,
    fderiv_coord_e0 hdiff 0 (by
      convert (hx.const_mul (-Real.pi * A)).mul_const (Real.cos (Real.pi * p 1)) using 1
      ext x; simp),
    fderiv_coord_e1 hdiff 1 (by
      convert (hy.const_mul (Real.pi * A * Real.cos (Real.pi * doubleGyreG ε ω t (p 0)))).mul_const
        (doubleGyreGx ε ω t (p 0)) using 1; ext y; simp)]; ring
/-- Impermeability of the left vertical wall $x = 0$. -/
theorem doubleGyreVelocity_left_boundary (y : ℝ) :
    doubleGyreVelocity A ε ω t (planarPoint 0 y) 0 = 0 := by simp
/-- Impermeability of the right vertical wall $x = 2$. -/
theorem doubleGyreVelocity_right_boundary (y : ℝ) :
    doubleGyreVelocity A ε ω t (planarPoint 2 y) 0 = 0 := by
  simp [mul_comm Real.pi 2, Real.sin_two_pi]
/-- Impermeability of the bottom horizontal wall $y = 0$. -/
theorem doubleGyreVelocity_bottom_boundary (x : ℝ) :
    doubleGyreVelocity A ε ω t (planarPoint x 0) 1 = 0 := by simp
/-- Impermeability of the top horizontal wall $y = 1$. -/
theorem doubleGyreVelocity_top_boundary (x : ℝ) :
    doubleGyreVelocity A ε ω t (planarPoint x 1) 1 = 0 := by simp
end DoubleGyre

/-! ### Section 3: Chirikov Standard Map and Degenerate Triple-Point Singularity -/

section ChirikovMap
variable (k : ℝ) (p : EuclideanSpace ℝ (Fin 2))

/-- Smooth planar lift $\mathfrak{C}_k(x, y) = (x + y + k \sin x, \; y + k \sin x)$ of the Chirikov
standard map, defined via canonical `Dynamics.chirikovStandardMap`. -/
noncomputable def chirikovMap : EuclideanSpace ℝ (Fin 2) :=
  planarMeasurableEquiv.symm (Dynamics.chirikovStandardMap k (planarMeasurableEquiv p))
/-- Bridge identifying `chirikovMap k p` with `Dynamics.chirikovStandardMap k` via
`planarMeasurableEquiv`. -/
theorem chirikovMap_eq_chirikovStandardMap :
    chirikovMap k p =
      planarMeasurableEquiv.symm (Dynamics.chirikovStandardMap k (planarMeasurableEquiv p)) := by
  rfl
/-- Conjugacy of `chirikovMap k` with `Dynamics.chirikovStandardMap k` on `ℝ × ℝ`. -/
theorem planarMeasurableEquiv_chirikovMap :
    planarMeasurableEquiv (chirikovMap k p) =
      Dynamics.chirikovStandardMap k (planarMeasurableEquiv p) := by
  rw [chirikovMap_eq_chirikovStandardMap, MeasurableEquiv.apply_symm_apply]
/-- Definitional unfolding of `chirikovMap`. -/
theorem chirikovMap_def : chirikovMap k p =
    planarPoint (p 0 + p 1 + k * Real.sin (p 0)) (p 1 + k * Real.sin (p 0)) := by
  rw [chirikovMap_eq_chirikovStandardMap, EuclideanGeometry.planarMeasurableEquiv_symm_apply,
    Dynamics.chirikovStandardMap_def, EuclideanGeometry.planarMeasurableEquiv_apply]
/-- First coordinate of `chirikovMap`. -/
@[simp, grind =] theorem chirikovMap_apply_zero :
    chirikovMap k p 0 = p 0 + p 1 + k * Real.sin (p 0) := by simp [chirikovMap_def]
/-- Second coordinate of `chirikovMap`. -/
@[simp, grind =] theorem chirikovMap_apply_one :
    chirikovMap k p 1 = p 1 + k * Real.sin (p 0) := by simp [chirikovMap_def]
/-- The $n$-fold iterate $\mathfrak{C}_k^n$ of the Chirikov standard map. -/
noncomputable def chirikovIter (n : ℕ) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  (chirikovMap k)^[n]
/-- Definitional unfolding of `chirikovIter`. -/
theorem chirikovIter_def (n : ℕ) : chirikovIter k n = (chirikovMap k)^[n] := by rfl
/-- Conjugacy of `chirikovIter k n` with `(Dynamics.chirikovStandardMap k)^[n]` on `ℝ × ℝ`. -/
theorem planarMeasurableEquiv_chirikovIter (n : ℕ) :
    planarMeasurableEquiv (chirikovIter k n p) =
      (Dynamics.chirikovStandardMap k)^[n] (planarMeasurableEquiv p) := by
  induction n generalizing p with
  | zero => simp [chirikovIter_def]
  | succ m ih =>
    rw [chirikovIter_def, Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← chirikovIter_def, ih, planarMeasurableEquiv_chirikovMap]
/-- Exact monotone twist-map structure on `chirikovMap k` induced by
`Dynamics.isExactMonotoneTwistMap_chirikovStandardMap`. -/
theorem isExactMonotoneTwistMap_chirikovMap :
    Dynamics.IsExactMonotoneTwistMap
      (fun z : ℝ × ℝ ↦ planarMeasurableEquiv (chirikovMap k (planarMeasurableEquiv.symm z)))
      (Dynamics.chirikovPotential k) 1 := by
  have heq :
      (fun z : ℝ × ℝ ↦ planarMeasurableEquiv (chirikovMap k (planarMeasurableEquiv.symm z))) =
        Dynamics.chirikovStandardMap k := by
    funext z; simp only [planarMeasurableEquiv_chirikovMap, MeasurableEquiv.apply_symm_apply]
  rw [heq]
  exact Dynamics.isExactMonotoneTwistMap_chirikovStandardMap k
/-- Open fundamental square $\Omega = (0, 2\pi) \times (0, 2\pi)$ for the Chirikov map. -/
def chirikovDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{q | q 0 ∈ Set.Ioo 0 (2 * Real.pi) ∧ q 1 ∈ Set.Ioo 0 (2 * Real.pi)},
    isOpen_openRect 0 (2 * Real.pi) 0 (2 * Real.pi)⟩
/-- Underlying set of `chirikovDomain`. -/
theorem chirikovDomain_def : (chirikovDomain : Set (EuclideanSpace ℝ (Fin 2))) =
    {q | q 0 ∈ Set.Ioo 0 (2 * Real.pi) ∧ q 1 ∈ Set.Ioo 0 (2 * Real.pi)} := by rfl
/-- Membership characterization for `chirikovDomain`. -/
@[simp, grind =] theorem mem_chirikovDomain_iff :
    p ∈ chirikovDomain ↔ p 0 ∈ Set.Ioo 0 (2 * Real.pi) ∧ p 1 ∈ Set.Ioo 0 (2 * Real.pi) := Iff.rfl

/-- `chirikovMap k` is $C^2$-smooth on `ℝ²`. -/
theorem contDiff_chirikovMap : ContDiff ℝ 2 (chirikovMap k) := by
  rw [show chirikovMap k =
      fun q : P2 ↦ planarPoint (q 0 + q 1 + k * Real.sin (q 0)) (q 1 + k * Real.sin (q 0))
    from funext (chirikovMap_def k)]
  exact (contDiff_planarPoint_mk (n := (⊤ : ℕ∞))
    (((contDiff_coord 0).add (contDiff_coord 1)).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_coord 0))))
    ((contDiff_coord 1).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_coord 0))))).of_le (by decide)
/-- Every iterate `chirikovIter k n` is $C^2$-smooth on `ℝ²`. -/
theorem contDiff_chirikovIter (n : ℕ) : ContDiff ℝ 2 (chirikovIter k n) :=
  contDiff_iterate (contDiff_chirikovMap k) n
private lemma differentiableAt_chirikovMap : DifferentiableAt ℝ (chirikovMap k) p :=
  ((contDiff_chirikovMap k).differentiable (by decide)).differentiableAt

/-- Partial derivative $u_x = 1 + k \cos x$ of `chirikovMap k`. -/
@[simp] theorem partialUx_chirikovMap : partialUx (chirikovMap k) p = 1 + k * Real.cos (p 0) :=
  fderiv_coord_e0 (differentiableAt_chirikovMap k p) 0 <| by
    convert ((hasDerivAt_id (p 0)).add_const (p 1)).add
      ((Real.hasDerivAt_sin (p 0)).const_mul k) using 1; ext x; simp
/-- Partial derivative $u_y = 1$ of `chirikovMap k`. -/
@[simp] theorem partialUy_chirikovMap : partialUy (chirikovMap k) p = 1 :=
  fderiv_coord_e1 (differentiableAt_chirikovMap k p) 0 <| by
    convert ((hasDerivAt_id (p 1)).const_add (p 0)).add_const (k * Real.sin (p 0)) using 1
    ext y; simp
/-- Partial derivative $v_x = k \cos x$ of `chirikovMap k`. -/
@[simp] theorem partialVx_chirikovMap : partialVx (chirikovMap k) p = k * Real.cos (p 0) :=
  fderiv_coord_e0 (differentiableAt_chirikovMap k p) 1 <| by
    convert ((Real.hasDerivAt_sin (p 0)).const_mul k).const_add (p 1) using 1; ext x; simp
/-- Partial derivative $v_y = 1$ of `chirikovMap k`. -/
@[simp] theorem partialVy_chirikovMap : partialVy (chirikovMap k) p = 1 :=
  fderiv_coord_e1 (differentiableAt_chirikovMap k p) 1 <| by
    convert (hasDerivAt_id (p 1)).add_const (k * Real.sin (p 0)) using 1; ext y; simp

/-- Exact area preservation $\det D\mathfrak{C}_k(p) = 1$ of `chirikovMap k`. -/
@[simp] theorem detFDeriv_chirikovMap : detFDeriv (chirikovMap k) p = 1 := by
  rw [detFDeriv_def, partialUx_chirikovMap, partialUy_chirikovMap, partialVx_chirikovMap,
    partialVy_chirikovMap]; ring
/-- Exact area preservation $\det D(\mathfrak{C}_k^n)(p) = 1$ for every iterate $n$. -/
@[simp] theorem detFDeriv_chirikovIter (n : ℕ) : detFDeriv (chirikovIter k n) p = 1 := by
  induction n generalizing p with
  | zero => simp [chirikovIter_def, detFDeriv_id]
  | succ m ih =>
    rw [chirikovIter_def, Function.iterate_succ', ← chirikovIter_def,
      detFDeriv_comp (differentiableAt_chirikovMap k _)
        (((contDiff_chirikovIter k m).differentiable (by decide)).differentiableAt),
      detFDeriv_chirikovMap, ih, one_mul]

private lemma partials_chirikovIter_two :
    let c₀ := k * Real.cos (p 0); let c₁ := k * Real.cos (p 0 + p 1 + k * Real.sin (p 0))
    partialUx (chirikovIter k 2) p = (1 + c₁) * (1 + c₀) + c₀ ∧
      partialUy (chirikovIter k 2) p = 2 + c₁ ∧
      partialVx (chirikovIter k 2) p = c₁ * (1 + c₀) + c₀ ∧
      partialVy (chirikovIter k 2) p = 1 + c₁ := by
  rw [show chirikovIter k 2 = chirikovMap k ∘ chirikovMap k from rfl]
  rcases fderiv_comp_partials (differentiableAt_chirikovMap k (chirikovMap k p))
    (differentiableAt_chirikovMap k p) with ⟨hux, huy, hvx, hvy⟩
  simp only [partialUx_chirikovMap, partialUy_chirikovMap, partialVx_chirikovMap,
    partialVy_chirikovMap, chirikovMap_apply_zero] at hux huy hvx hvy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Degenerate triple-point isotropic singularity $p_* = (\pi / 2, \pi / 2 - 1)$ of
$\mathfrak{C}_1^2$. -/
noncomputable def chirikovTriplePoint : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (Real.pi / 2) (Real.pi / 2 - 1)
/-- Definitional unfolding of `chirikovTriplePoint`. -/
theorem chirikovTriplePoint_def :
    chirikovTriplePoint = planarPoint (Real.pi / 2) (Real.pi / 2 - 1) := by rfl
/-- First coordinate of `chirikovTriplePoint`. -/
@[simp, grind =] theorem chirikovTriplePoint_apply_zero :
    chirikovTriplePoint 0 = Real.pi / 2 := by simp [chirikovTriplePoint_def]
/-- Second coordinate of `chirikovTriplePoint`. -/
@[simp, grind =] theorem chirikovTriplePoint_apply_one :
    chirikovTriplePoint 1 = Real.pi / 2 - 1 := by simp [chirikovTriplePoint_def]
/-- `chirikovTriplePoint` lies in the open fundamental square `chirikovDomain`. -/
theorem chirikovTriplePoint_mem_chirikovDomain : chirikovTriplePoint ∈ chirikovDomain := by
  have hpi : 2 < Real.pi := by linarith [Real.sin_lt Real.pi_div_two_pos, Real.sin_pi_div_two]
  rw [mem_chirikovDomain_iff, chirikovTriplePoint_apply_zero, chirikovTriplePoint_apply_one]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
/-- At `chirikovTriplePoint`, $D(\mathfrak{C}_1^2)$ has partials $(0, 1, -1, 0)$. -/
theorem partials_chirikovIter_one_two_triplePoint :
    partialUx (chirikovIter 1 2) chirikovTriplePoint = 0 ∧
      partialUy (chirikovIter 1 2) chirikovTriplePoint = 1 ∧
      partialVx (chirikovIter 1 2) chirikovTriplePoint = -1 ∧
      partialVy (chirikovIter 1 2) chirikovTriplePoint = 0 := by
  rcases partials_chirikovIter_two 1 chirikovTriplePoint with ⟨hux, huy, hvx, hvy⟩
  have harg : chirikovTriplePoint 0 + chirikovTriplePoint 1 +
      1 * Real.sin (chirikovTriplePoint 0) = Real.pi := by
    rw [chirikovTriplePoint_apply_zero, chirikovTriplePoint_apply_one, Real.sin_pi_div_two]; ring
  rw [harg, Real.cos_pi] at hux huy hvx hvy
  rw [chirikovTriplePoint_apply_zero, Real.cos_pi_div_two] at hux hvx
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
/-- `chirikovTriplePoint` is an isotropic singularity of `chirikovIter 1 2`. -/
theorem chirikovTriplePoint_mem_isotropicSet :
    chirikovTriplePoint ∈ isotropicSet chirikovDomain (chirikovIter 1 2) := by
  rcases partials_chirikovIter_one_two_triplePoint with ⟨hux, huy, hvx, hvy⟩
  rw [mem_isotropicSet_iff, stretchingPhi_def, stretchingPsi_def, hux, huy, hvx, hvy]
  exact ⟨chirikovTriplePoint_mem_chirikovDomain, by norm_num, by norm_num⟩

private lemma hasDerivAt_chirikov_x_slice :
    HasDerivAt (fun x : ℝ ↦ stretchingPhi (chirikovIter 1 2) (planarPoint x (Real.pi / 2 - 1)))
        0 (Real.pi / 2) ∧
      HasDerivAt (fun x : ℝ ↦ stretchingPsi (chirikovIter 1 2) (planarPoint x (Real.pi / 2 - 1)))
        (-1) (Real.pi / 2) := by
  have hi : HasDerivAt (fun x : ℝ ↦ x + (Real.pi / 2 - 1) + Real.sin x)
      (1 + Real.cos (Real.pi / 2)) (Real.pi / 2) := by
    convert ((hasDerivAt_id (Real.pi / 2)).add_const (Real.pi / 2 - 1)).add
      (Real.hasDerivAt_sin (Real.pi / 2)) using 1; ext x; simp
  have hval : Real.pi / 2 + (Real.pi / 2 - 1) + Real.sin (Real.pi / 2) = Real.pi := by
    rw [Real.sin_pi_div_two]; ring
  have hc1 : HasDerivAt (fun x : ℝ ↦ Real.cos (x + (Real.pi / 2 - 1) + Real.sin x)) 0
      (Real.pi / 2) := by
    convert (Real.hasDerivAt_cos _).comp (Real.pi / 2) hi using 1 <;>
      [rfl; (rw [hval, Real.sin_pi]; ring)]
  have hc0 : HasDerivAt Real.cos (-1) (Real.pi / 2) := by
    simpa using Real.hasDerivAt_cos (Real.pi / 2)
  have hux := ((hc1.const_add 1).mul (hc0.const_add 1)).add hc0
  have hvx := (hc1.mul (hc0.const_add 1)).add hc0
  refine ⟨?_, ?_⟩
  · convert ((((hux.pow 2).add (hvx.pow 2)).sub ((hc1.const_add 2).pow 2)).sub
      ((hc1.const_add 1).pow 2)).div_const 2 using 1
    · ext x; rcases partials_chirikovIter_two 1 (planarPoint x (Real.pi / 2 - 1)) with
        ⟨hx1, hx2, hx3, hx4⟩; simp [stretchingPhi_def, hx1, hx2, hx3, hx4]
    · simp only [Pi.add_apply, Pi.mul_apply, hval, Real.cos_pi, Real.cos_pi_div_two]; ring
  · convert (hux.mul (hc1.const_add 2)).add (hvx.mul (hc1.const_add 1)) using 1
    · ext x; rcases partials_chirikovIter_two 1 (planarPoint x (Real.pi / 2 - 1)) with
        ⟨hx1, hx2, hx3, hx4⟩; simp [stretchingPsi_def, hx1, hx2, hx3, hx4]
    · simp only [Pi.add_apply, Pi.mul_apply, hval, Real.cos_pi, Real.cos_pi_div_two]; ring

/-- **Degeneracy of `chirikovTriplePoint`**: `fderiv ℝ (stretchingPhi (chirikovIter 1 2)) = 0` at
$p_*$. -/
theorem fderiv_stretchingPhi_chirikovTriplePoint :
    fderiv ℝ (stretchingPhi (chirikovIter 1 2)) chirikovTriplePoint = 0 := by
  have hdiff : DifferentiableAt ℝ (stretchingPhi (chirikovIter 1 2)) chirikovTriplePoint :=
    ((contDiffOn_stretchingPhi (Ω := ⊤) (contDiff_chirikovIter 1 2).contDiffOn).differentiableOn
      one_ne_zero).differentiableAt Filter.univ_mem
  have he0 : fderiv ℝ (stretchingPhi (chirikovIter 1 2)) chirikovTriplePoint
      (planarPoint 1 0) = 0 := fderiv_planar_scalar_e0 hdiff <| by
    simpa [chirikovTriplePoint_apply_zero, chirikovTriplePoint_apply_one] using
      hasDerivAt_chirikov_x_slice.1
  have he1 : fderiv ℝ (stretchingPhi (chirikovIter 1 2)) chirikovTriplePoint
      (planarPoint 0 1) = 0 := fderiv_planar_scalar_e1 hdiff <| by
    have hi : HasDerivAt (fun y : ℝ ↦ Real.pi / 2 + y + 1) 1 (Real.pi / 2 - 1) := by
      convert ((hasDerivAt_id (Real.pi / 2 - 1)).const_add (Real.pi / 2)).add_const 1 using 1
      ext y; simp
    rw [chirikovTriplePoint_apply_zero, chirikovTriplePoint_apply_one]
    convert (((Real.hasDerivAt_cos _).comp (Real.pi / 2 - 1) hi).const_mul 2).const_sub (-2)
      using 1
    · ext y; rcases partials_chirikovIter_two 1 (planarPoint (Real.pi / 2) y) with
        ⟨hy1, hy2, hy3, hy4⟩
      simp only [planarPoint_apply_zero, planarPoint_apply_one, Real.cos_pi_div_two,
        Real.sin_pi_div_two, one_mul, Function.comp_apply] at hy1 hy2 hy3 hy4 ⊢
      rw [stretchingPhi_def, hy1, hy2, hy3, hy4]; ring
    · rw [show Real.pi / 2 + (Real.pi / 2 - 1) + 1 = Real.pi by ring, Real.sin_pi]; ring
  ext w; rw [zero_apply, fderiv_planar_scalar_apply, he0, he1]; ring
/-- Nonvanishing horizontal derivative $\partial_x \psi(p_*) = -1$ at `chirikovTriplePoint`. -/
theorem fderiv_stretchingPsi_chirikovTriplePoint_e0 :
    fderiv ℝ (stretchingPsi (chirikovIter 1 2)) chirikovTriplePoint (planarPoint 1 0) = -1 :=
  fderiv_planar_scalar_e0
    (((contDiffOn_stretchingPsi (Ω := ⊤) (contDiff_chirikovIter 1 2).contDiffOn).differentiableOn
      one_ne_zero).differentiableAt Filter.univ_mem) <| by
    simpa [chirikovTriplePoint_apply_zero, chirikovTriplePoint_apply_one] using
      hasDerivAt_chirikov_x_slice.2
/-- $\nabla \psi(p_*) \ne 0$ for `chirikovIter 1 2` at `chirikovTriplePoint`. -/
theorem fderiv_stretchingPsi_chirikovTriplePoint_ne_zero :
    fderiv ℝ (stretchingPsi (chirikovIter 1 2)) chirikovTriplePoint ≠ 0 := fun h0 ↦ by
  have h := DFunLike.congr_fun h0 (planarPoint 1 0)
  rw [fderiv_stretchingPsi_chirikovTriplePoint_e0, zero_apply] at h; norm_num at h

/-- Non-emptiness of `remainingSet chirikovDomain (chirikovIter 1 2)` (witnessed at `(π, π)`). -/
theorem nonempty_remainingSet_chirikovIter_one_two :
    (remainingSet chirikovDomain (chirikovIter 1 2)).Nonempty := by
  refine ⟨planarPoint Real.pi Real.pi, (mem_remainingSet_iff _ _ _).mpr ?_⟩
  refine ⟨by
    simp only [mem_chirikovDomain_iff, planarPoint_apply_zero, planarPoint_apply_one, Set.mem_Ioo]
    exact ⟨⟨Real.pi_pos, by linarith [Real.pi_pos]⟩, ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩⟩,
    Or.inr ?_⟩
  rcases partials_chirikovIter_two 1 (planarPoint Real.pi Real.pi) with ⟨hux, huy, hvx, hvy⟩
  simp only [planarPoint_apply_zero, planarPoint_apply_one, Real.sin_pi, Real.cos_pi,
    mul_zero, add_zero, one_mul, show Real.pi + Real.pi = 2 * Real.pi by ring,
    Real.cos_two_pi] at hux huy hvx hvy
  rw [stretchingPsi_def, hux, huy, hvx, hvy]
  norm_num

private lemma stretchingPhi_chirikovIter_one_two_eq (p : P2) :
    let a := Real.cos (p 0)
    let β := 1 + Real.cos (p 0 + p 1 + Real.sin (p 0))
    stretchingPhi (chirikovIter 1 2) p =
      a ^ 2 / 2 + (a ^ 2 - 2) * β + a * (a + 2) * β ^ 2 := by
  rcases partials_chirikovIter_two 1 p with ⟨hux, huy, hvx, hvy⟩
  simp only [one_mul] at hux huy hvx hvy
  rw [stretchingPhi_def, hux, huy, hvx, hvy]
  ring

private lemma fderiv_stretchingPhi_chirikovIter_one_two_partials (p : P2) :
    let a := Real.cos (p 0)
    let θ := p 0 + p 1 + Real.sin (p 0)
    let β := 1 + Real.cos θ
    fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p (planarPoint 1 0) =
        (a + 2 * a * β + (2 * a + 2) * β ^ 2) * (-Real.sin (p 0)) +
          ((a ^ 2 - 2) + 2 * a * (a + 2) * β) * (-Real.sin θ * (1 + a)) ∧
      fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p (planarPoint 0 1) =
        ((a ^ 2 - 2) + 2 * a * (a + 2) * β) * (-Real.sin θ) := by
  have hdiff : DifferentiableAt ℝ (stretchingPhi (chirikovIter 1 2)) p :=
    ((contDiffOn_stretchingPhi (Ω := ⊤) (contDiff_chirikovIter 1 2).contDiffOn).differentiableOn
      one_ne_zero).differentiableAt Filter.univ_mem
  refine ⟨fderiv_planar_scalar_e0 hdiff ?_, fderiv_planar_scalar_e1 hdiff ?_⟩
  · have ha : HasDerivAt Real.cos (-Real.sin (p 0)) (p 0) := Real.hasDerivAt_cos (p 0)
    have hθ : HasDerivAt (fun x : ℝ ↦ x + p 1 + Real.sin x) (1 + Real.cos (p 0)) (p 0) := by
      convert ((hasDerivAt_id (p 0)).add_const (p 1)).add (Real.hasDerivAt_sin (p 0)) using 1
      ext x; simp
    have hβ : HasDerivAt (fun x : ℝ ↦ 1 + Real.cos (x + p 1 + Real.sin x))
        (-Real.sin (p 0 + p 1 + Real.sin (p 0)) * (1 + Real.cos (p 0))) (p 0) := by
      convert ((Real.hasDerivAt_cos _).comp (p 0) hθ).const_add 1 using 1
      ext x; simp
    convert (((ha.pow 2).div_const 2).add (((ha.pow 2).sub_const 2).mul hβ)).add
      ((ha.mul (ha.add_const 2)).mul (hβ.pow 2)) using 1
    · ext x
      simpa [planarPoint_apply_zero, planarPoint_apply_one] using
        stretchingPhi_chirikovIter_one_two_eq (planarPoint x (p 1))
    · simp only [Pi.mul_apply, Pi.pow_apply]; ring
  · have hθ : HasDerivAt (fun y : ℝ ↦ p 0 + y + Real.sin (p 0)) 1 (p 1) := by
      convert ((hasDerivAt_id (p 1)).const_add (p 0)).add_const (Real.sin (p 0)) using 1
      ext y; simp
    have hβ : HasDerivAt (fun y : ℝ ↦ 1 + Real.cos (p 0 + y + Real.sin (p 0)))
        (-Real.sin (p 0 + p 1 + Real.sin (p 0))) (p 1) := by
      convert ((Real.hasDerivAt_cos _).comp (p 1) hθ).const_add 1 using 1
      · ext y; simp
      · ring
    convert ((hasDerivAt_const (p 1) (Real.cos (p 0) ^ 2 / 2)).add
      (hβ.const_mul (Real.cos (p 0) ^ 2 - 2))).add
      ((hβ.pow 2).const_mul (Real.cos (p 0) * (Real.cos (p 0) + 2))) using 1
    · ext y
      simpa [planarPoint_apply_zero, planarPoint_apply_one] using
        stretchingPhi_chirikovIter_one_two_eq (planarPoint (p 0) y)
    · ring

/-- **Second partial derivatives of $\phi$ at `chirikovTriplePoint`**:
$\phi_{xx}(p_*) = -1$, $\phi_{xy}(p_*) = \phi_{yx}(p_*) = -2$, and $\phi_{yy}(p_*) = -2$. -/
theorem secondPartials_stretchingPhi_chirikovTriplePoint :
    fderiv ℝ (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p (planarPoint 1 0))
        chirikovTriplePoint (planarPoint 1 0) = -1 ∧
      fderiv ℝ (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p (planarPoint 1 0))
        chirikovTriplePoint (planarPoint 0 1) = -2 ∧
      fderiv ℝ (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p (planarPoint 0 1))
        chirikovTriplePoint (planarPoint 1 0) = -2 ∧
      fderiv ℝ (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p (planarPoint 0 1))
        chirikovTriplePoint (planarPoint 0 1) = -2 := by
  have ha_cd : ContDiff ℝ 1 (fun p : P2 ↦ Real.cos (p 0)) :=
    Real.contDiff_cos.comp (contDiff_coord 0)
  have hs_cd : ContDiff ℝ 1 (fun p : P2 ↦ Real.sin (p 0)) :=
    Real.contDiff_sin.comp (contDiff_coord 0)
  have hθ_cd : ContDiff ℝ 1 (fun p : P2 ↦ p 0 + p 1 + Real.sin (p 0)) :=
    ((contDiff_coord 0).add (contDiff_coord 1)).add hs_cd
  have hβ_cd : ContDiff ℝ 1 (fun p : P2 ↦ 1 + Real.cos (p 0 + p 1 + Real.sin (p 0))) :=
    contDiff_const.add (Real.contDiff_cos.comp hθ_cd)
  have hsθ_cd : ContDiff ℝ 1 (fun p : P2 ↦ Real.sin (p 0 + p 1 + Real.sin (p 0))) :=
    Real.contDiff_sin.comp hθ_cd
  have hfx_diff : DifferentiableAt ℝ
      (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p (planarPoint 1 0))
      chirikovTriplePoint := by
    have heq : (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p (planarPoint 1 0)) =
        fun p ↦ (Real.cos (p 0) + 2 * Real.cos (p 0) * (1 + Real.cos (p 0 + p 1 + Real.sin (p 0))) +
          (2 * Real.cos (p 0) + 2) * (1 + Real.cos (p 0 + p 1 + Real.sin (p 0))) ^ 2) *
            (-Real.sin (p 0)) +
          ((Real.cos (p 0) ^ 2 - 2) +
            2 * Real.cos (p 0) * (Real.cos (p 0) + 2) *
              (1 + Real.cos (p 0 + p 1 + Real.sin (p 0)))) *
            (-Real.sin (p 0 + p 1 + Real.sin (p 0)) * (1 + Real.cos (p 0))) :=
      funext fun p ↦ (fderiv_stretchingPhi_chirikovIter_one_two_partials p).1
    rw [heq]
    have hcd : ContDiff ℝ 1 (fun p : P2 ↦
        (Real.cos (p 0) + 2 * Real.cos (p 0) * (1 + Real.cos (p 0 + p 1 + Real.sin (p 0))) +
          (2 * Real.cos (p 0) + 2) * (1 + Real.cos (p 0 + p 1 + Real.sin (p 0))) ^ 2) *
            (-Real.sin (p 0)) +
          ((Real.cos (p 0) ^ 2 - 2) +
            2 * Real.cos (p 0) * (Real.cos (p 0) + 2) *
              (1 + Real.cos (p 0 + p 1 + Real.sin (p 0)))) *
            (-Real.sin (p 0 + p 1 + Real.sin (p 0)) * (1 + Real.cos (p 0)))) :=
      (((ha_cd.add ((contDiff_const.mul ha_cd).mul hβ_cd)).add
        (((contDiff_const.mul ha_cd).add contDiff_const).mul (hβ_cd.pow 2))).mul hs_cd.neg).add
      ((((ha_cd.pow 2).sub contDiff_const).add
        (((contDiff_const.mul ha_cd).mul (ha_cd.add contDiff_const)).mul hβ_cd)).mul
        (hsθ_cd.neg.mul (contDiff_const.add ha_cd)))
    exact (hcd.differentiable one_ne_zero).differentiableAt
  have hfy_diff : DifferentiableAt ℝ
      (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p (planarPoint 0 1))
      chirikovTriplePoint := by
    have heq : (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p (planarPoint 0 1)) =
        fun p ↦ ((Real.cos (p 0) ^ 2 - 2) +
          2 * Real.cos (p 0) * (Real.cos (p 0) + 2) *
            (1 + Real.cos (p 0 + p 1 + Real.sin (p 0)))) *
          (-Real.sin (p 0 + p 1 + Real.sin (p 0))) :=
      funext fun p ↦ (fderiv_stretchingPhi_chirikovIter_one_two_partials p).2
    rw [heq]
    have hcd : ContDiff ℝ 1 (fun p : P2 ↦
        ((Real.cos (p 0) ^ 2 - 2) +
          2 * Real.cos (p 0) * (Real.cos (p 0) + 2) *
            (1 + Real.cos (p 0 + p 1 + Real.sin (p 0)))) *
          (-Real.sin (p 0 + p 1 + Real.sin (p 0)))) :=
      (((ha_cd.pow 2).sub contDiff_const).add
        (((contDiff_const.mul ha_cd).mul (ha_cd.add contDiff_const)).mul hβ_cd)).mul hsθ_cd.neg
    exact (hcd.differentiable one_ne_zero).differentiableAt
  have hval : Real.pi / 2 + (Real.pi / 2 - 1) + Real.sin (Real.pi / 2) = Real.pi := by
    rw [Real.sin_pi_div_two]; ring
  have hval1 : Real.pi / 2 + (Real.pi / 2 - 1) + 1 = Real.pi := by ring
  have hx_a : HasDerivAt Real.cos (-1) (Real.pi / 2) := by
    simpa using Real.hasDerivAt_cos (Real.pi / 2)
  have hx_s : HasDerivAt Real.sin 0 (Real.pi / 2) := by
    simpa using Real.hasDerivAt_sin (Real.pi / 2)
  have hx_θ : HasDerivAt (fun x : ℝ ↦ x + (Real.pi / 2 - 1) + Real.sin x) 1 (Real.pi / 2) := by
    convert ((hasDerivAt_id (Real.pi / 2)).add_const (Real.pi / 2 - 1)).add
      (Real.hasDerivAt_sin (Real.pi / 2)) using 1
    · ext x; simp
    · simp
  have hx_β : HasDerivAt (fun x : ℝ ↦ 1 + Real.cos (x + (Real.pi / 2 - 1) + Real.sin x)) 0
      (Real.pi / 2) := by
    convert ((Real.hasDerivAt_cos _).comp (Real.pi / 2) hx_θ).const_add 1 using 1
    · ext x; simp
    · rw [hval, Real.sin_pi]; ring
  have hx_sθ : HasDerivAt (fun x : ℝ ↦ Real.sin (x + (Real.pi / 2 - 1) + Real.sin x)) (-1)
      (Real.pi / 2) := by
    convert (Real.hasDerivAt_sin _).comp (Real.pi / 2) hx_θ using 1
    · ext x; simp
    · rw [hval, Real.cos_pi]; ring
  have hy_θ : HasDerivAt (fun y : ℝ ↦ Real.pi / 2 + y + 1) 1 (Real.pi / 2 - 1) := by
    convert ((hasDerivAt_id (Real.pi / 2 - 1)).const_add (Real.pi / 2)).add_const 1 using 1
    ext y; simp
  have hy_β : HasDerivAt (fun y : ℝ ↦ 1 + Real.cos (Real.pi / 2 + y + 1)) 0 (Real.pi / 2 - 1) := by
    convert ((Real.hasDerivAt_cos _).comp (Real.pi / 2 - 1) hy_θ).const_add 1 using 1
    · ext y; simp
    · rw [hval1, Real.sin_pi]; ring
  have hy_sθ : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi / 2 + y + 1)) (-1) (Real.pi / 2 - 1) := by
    convert (Real.hasDerivAt_sin _).comp (Real.pi / 2 - 1) hy_θ using 1
    · ext y; simp
    · rw [hval1, Real.cos_pi]; ring
  refine ⟨fderiv_planar_scalar_e0 hfx_diff ?_, fderiv_planar_scalar_e1 hfx_diff ?_,
    fderiv_planar_scalar_e0 hfy_diff ?_, fderiv_planar_scalar_e1 hfy_diff ?_⟩
  · rw [chirikovTriplePoint_apply_zero, chirikovTriplePoint_apply_one]
    convert (((hx_a.add ((hx_a.const_mul 2).mul hx_β)).add
      (((hx_a.const_mul 2).add_const 2).mul (hx_β.pow 2))).mul hx_s.neg).add
      ((((hx_a.pow 2).sub_const 2).add
        (((hx_a.const_mul 2).mul (hx_a.add_const 2)).mul hx_β)).mul
        (hx_sθ.neg.mul (hx_a.const_add 1))) using 1
    · ext x
      simpa [planarPoint_apply_zero, planarPoint_apply_one] using
        (fderiv_stretchingPhi_chirikovIter_one_two_partials (planarPoint x (Real.pi / 2 - 1))).1
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      rw [hval1, Real.cos_pi, Real.sin_pi]; ring
  · rw [chirikovTriplePoint_apply_zero, chirikovTriplePoint_apply_one]
    convert (((hy_β.pow 2).const_mul 2).const_mul (-1)).add (hy_sθ.neg.const_mul (-2)) using 1
    · ext y
      have hpy :=
        (fderiv_stretchingPhi_chirikovIter_one_two_partials (planarPoint (Real.pi / 2) y)).1
      simp only [planarPoint_apply_zero, planarPoint_apply_one, Real.cos_pi_div_two,
        Real.sin_pi_div_two] at hpy
      simp only [Pi.add_apply, Pi.pow_apply, Pi.neg_apply]
      rw [hpy]; ring
    · ring
  · rw [chirikovTriplePoint_apply_zero, chirikovTriplePoint_apply_one]
    convert (((hx_a.pow 2).sub_const 2).add
      (((hx_a.const_mul 2).mul (hx_a.add_const 2)).mul hx_β)).mul hx_sθ.neg using 1
    · ext x
      simpa [planarPoint_apply_zero, planarPoint_apply_one] using
        (fderiv_stretchingPhi_chirikovIter_one_two_partials (planarPoint x (Real.pi / 2 - 1))).2
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      rw [hval1, Real.cos_pi, Real.sin_pi]; ring
  · rw [chirikovTriplePoint_apply_zero, chirikovTriplePoint_apply_one]
    convert hy_sθ.neg.const_mul (-2) using 1
    · ext y
      have hpy :=
        (fderiv_stretchingPhi_chirikovIter_one_two_partials (planarPoint (Real.pi / 2) y)).2
      simp only [planarPoint_apply_zero, planarPoint_apply_one, Real.cos_pi_div_two,
        Real.sin_pi_div_two] at hpy
      simp only [Pi.neg_apply]
      rw [hpy]; ring
    · ring

/-- **Hessian saddle criterion at `chirikovTriplePoint`**: the Hessian determinant
$\phi_{xx}(p_*)\phi_{yy}(p_*) - \phi_{xy}(p_*)^2 = -2 < 0$, confirming that $p_*$ is a
nondegenerate saddle point of $\phi$ (with $\nabla \phi(p_*) = 0$). -/
theorem hessianDet_stretchingPhi_chirikovTriplePoint_neg :
    let φxx := fderiv ℝ (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p
      (planarPoint 1 0)) chirikovTriplePoint (planarPoint 1 0)
    let φxy := fderiv ℝ (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p
      (planarPoint 1 0)) chirikovTriplePoint (planarPoint 0 1)
    let φyy := fderiv ℝ (fun p ↦ fderiv ℝ (stretchingPhi (chirikovIter 1 2)) p
      (planarPoint 0 1)) chirikovTriplePoint (planarPoint 0 1)
    φxx * φyy - φxy ^ 2 = -2 ∧ φxx * φyy - φxy ^ 2 < 0 := by
  rcases secondPartials_stretchingPhi_chirikovTriplePoint with ⟨hxx, hxy, _, hyy⟩
  dsimp only
  rw [hxx, hxy, hyy]
  norm_num
end ChirikovMap

/-! ### Section 4: Polynomial Witness Maps and Source-Errata Counterexamples -/

section WitnessMaps
private noncomputable def signedModelMap (s : ℝ) (p : P2) : P2 :=
  planarPoint (p 0 + (p 0 ^ 2 + s * p 1 ^ 2) / 2) (p 1)
private lemma contDiff_signedModelMap (s : ℝ) : ContDiff ℝ 2 (signedModelMap s) :=
  (contDiff_planarPoint_mk (n := (⊤ : ℕ∞)) ((contDiff_coord 0).add
    ((((contDiff_coord 0).pow 2).add
      (contDiff_const.mul ((contDiff_coord 1).pow 2))).div_const 2))
    (contDiff_coord 1)).of_le (by decide)
private lemma phi_psi_signedModelMap {s : ℝ} (hs : s ^ 2 = 1) (p : P2) :
    stretchingPhi (signedModelMap s) p = p 0 + (p 0 ^ 2 - p 1 ^ 2) / 2 ∧
      stretchingPsi (signedModelMap s) p = s * (1 + p 0) * p 1 := by
  have hdiff : DifferentiableAt ℝ (signedModelMap s) p :=
    ((contDiff_signedModelMap s).differentiable (by decide)).differentiableAt
  rw [stretchingPhi_def, stretchingPsi_def, partialUx_def, partialUy_def, partialVx_def,
    partialVy_def,
    fderiv_coord_e0 (d := 1 + p 0) hdiff 0 (by
      convert (hasDerivAt_id (p 0)).add
        (((hasDerivAt_pow 2 (p 0)).add_const (s * p 1 ^ 2)).div_const 2) using 1 <;>
        [(ext x; simp [signedModelMap]); ring]),
    fderiv_coord_e1 (d := s * p 1) hdiff 0 (by
      convert ((((hasDerivAt_pow 2 (p 1)).const_mul s).const_add (p 0 ^ 2)).div_const 2).const_add
        (p 0) using 1 <;> [(ext y; simp [signedModelMap]); ring]),
    fderiv_coord_e0 (d := 0) hdiff 1 (by
      convert hasDerivAt_const (p 0) (p 1) using 1; ext x; simp [signedModelMap]),
    fderiv_coord_e1 (d := 1) hdiff 1 (by
      convert hasDerivAt_id (p 1) using 1; ext y; simp [signedModelMap])]
  exact ⟨by linear_combination -p 1 ^ 2 * hs / 2, by ring⟩
private lemma fderiv_phi_psi_signedModelMap_zero {s : ℝ} (hs : s ^ 2 = 1) :
    fderiv ℝ (stretchingPhi (signedModelMap s)) 0 (planarPoint 1 0) = 1 ∧
      fderiv ℝ (stretchingPhi (signedModelMap s)) 0 (planarPoint 0 1) = 0 ∧
      fderiv ℝ (stretchingPsi (signedModelMap s)) 0 (planarPoint 1 0) = 0 ∧
      fderiv ℝ (stretchingPsi (signedModelMap s)) 0 (planarPoint 0 1) = s := by
  have hφ : DifferentiableAt ℝ (stretchingPhi (signedModelMap s)) 0 :=
    ((contDiffOn_stretchingPhi (Ω := ⊤) (contDiff_signedModelMap s).contDiffOn).differentiableOn
      one_ne_zero).differentiableAt Filter.univ_mem
  have hψ : DifferentiableAt ℝ (stretchingPsi (signedModelMap s)) 0 :=
    ((contDiffOn_stretchingPsi (Ω := ⊤) (contDiff_signedModelMap s).contDiffOn).differentiableOn
      one_ne_zero).differentiableAt Filter.univ_mem
  refine ⟨fderiv_planar_scalar_e0 hφ ?_, fderiv_planar_scalar_e1 hφ ?_,
    fderiv_planar_scalar_e0 hψ ?_, fderiv_planar_scalar_e1 hψ ?_⟩ <;> simp only [PiLp.zero_apply]
  · convert (hasDerivAt_id (0 : ℝ)).add (((hasDerivAt_pow 2 (0 : ℝ)).sub_const 0).div_const 2)
      using 1 <;> [(ext x; simp [(phi_psi_signedModelMap hs _).1]); ring]
  · convert (((hasDerivAt_pow 2 (0 : ℝ)).const_sub 0).div_const 2).const_add 0 using 1 <;>
      [(ext y; simp [(phi_psi_signedModelMap hs _).1]); ring]
  · convert hasDerivAt_const (0 : ℝ) (0 : ℝ) using 1
    ext x; simp [(phi_psi_signedModelMap hs _).2]
  · convert (hasDerivAt_id (0 : ℝ)).const_mul s using 1 <;>
      [(ext y; simp [(phi_psi_signedModelMap hs _).2]); ring]

/-- Right-handed polynomial model map $F_+(x, y) = (x + (x^2 + y^2) / 2, \; y)$. -/
noncomputable def rightHandedModelMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (p 0 + (p 0 ^ 2 + p 1 ^ 2) / 2) (p 1)
/-- Definitional unfolding of `rightHandedModelMap`. -/
theorem rightHandedModelMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    rightHandedModelMap p = planarPoint (p 0 + (p 0 ^ 2 + p 1 ^ 2) / 2) (p 1) := by rfl
private lemma rightHandedModelMap_eq_signed : rightHandedModelMap = signedModelMap 1 := by
  ext p i; fin_cases i <;> simp [rightHandedModelMap_def, signedModelMap]
/-- `rightHandedModelMap` is $C^2$-smooth on `ℝ²`. -/
theorem contDiff_rightHandedModelMap : ContDiff ℝ 2 rightHandedModelMap :=
  rightHandedModelMap_eq_signed ▸ contDiff_signedModelMap 1
/-- Explicit anisotropy invariant $\phi(x, y) = x + (x^2 - y^2) / 2$ of `rightHandedModelMap`. -/
theorem stretchingPhi_rightHandedModelMap (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPhi rightHandedModelMap p = p 0 + (p 0 ^ 2 - p 1 ^ 2) / 2 :=
  rightHandedModelMap_eq_signed ▸ (phi_psi_signedModelMap (by norm_num) p).1
/-- Explicit shear invariant $\psi(x, y) = (1 + x) y$ of `rightHandedModelMap`. -/
theorem stretchingPsi_rightHandedModelMap (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPsi rightHandedModelMap p = (1 + p 0) * p 1 := by
  rw [rightHandedModelMap_eq_signed, (phi_psi_signedModelMap (by norm_num) p).2, one_mul]
/-- The origin `0` lies in `isotropicSet ⊤ rightHandedModelMap`. -/
theorem zero_mem_isotropicSet_rightHandedModelMap :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ isotropicSet ⊤ rightHandedModelMap := by
  simp [mem_isotropicSet_iff, stretchingPhi_rightHandedModelMap,
    stretchingPsi_rightHandedModelMap]
/-- Directional derivatives of $(\phi, \psi)$ for `rightHandedModelMap` at `0`. -/
theorem fderiv_phi_psi_rightHandedModelMap_zero :
    fderiv ℝ (stretchingPhi rightHandedModelMap) 0 (planarPoint 1 0) = 1 ∧
      fderiv ℝ (stretchingPhi rightHandedModelMap) 0 (planarPoint 0 1) = 0 ∧
      fderiv ℝ (stretchingPsi rightHandedModelMap) 0 (planarPoint 1 0) = 0 ∧
      fderiv ℝ (stretchingPsi rightHandedModelMap) 0 (planarPoint 0 1) = 1 :=
  rightHandedModelMap_eq_signed ▸ fderiv_phi_psi_signedModelMap_zero (by norm_num)

/-- Left-handed polynomial model map $F_-(x, y) = (x + (x^2 - y^2) / 2, \; y)$. -/
noncomputable def leftHandedModelMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (p 0 + (p 0 ^ 2 - p 1 ^ 2) / 2) (p 1)
/-- Definitional unfolding of `leftHandedModelMap`. -/
theorem leftHandedModelMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    leftHandedModelMap p = planarPoint (p 0 + (p 0 ^ 2 - p 1 ^ 2) / 2) (p 1) := by rfl
private lemma leftHandedModelMap_eq_signed : leftHandedModelMap = signedModelMap (-1) := by
  ext p i; fin_cases i <;> simp [leftHandedModelMap_def, signedModelMap, sub_eq_add_neg]
/-- `leftHandedModelMap` is $C^2$-smooth on `ℝ²`. -/
theorem contDiff_leftHandedModelMap : ContDiff ℝ 2 leftHandedModelMap :=
  leftHandedModelMap_eq_signed ▸ contDiff_signedModelMap (-1)
/-- Explicit anisotropy invariant $\phi(x, y) = x + (x^2 - y^2) / 2$ of `leftHandedModelMap`. -/
theorem stretchingPhi_leftHandedModelMap (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPhi leftHandedModelMap p = p 0 + (p 0 ^ 2 - p 1 ^ 2) / 2 :=
  leftHandedModelMap_eq_signed ▸ (phi_psi_signedModelMap (by norm_num) p).1
/-- Explicit shear invariant $\psi(x, y) = -(1 + x) y$ of `leftHandedModelMap`. -/
theorem stretchingPsi_leftHandedModelMap (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPsi leftHandedModelMap p = -(1 + p 0) * p 1 := by
  rw [leftHandedModelMap_eq_signed, (phi_psi_signedModelMap (by norm_num) p).2]; ring
/-- The origin `0` lies in `isotropicSet ⊤ leftHandedModelMap`. -/
theorem zero_mem_isotropicSet_leftHandedModelMap :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ isotropicSet ⊤ leftHandedModelMap := by
  simp [mem_isotropicSet_iff, stretchingPhi_leftHandedModelMap, stretchingPsi_leftHandedModelMap]
/-- Directional derivatives of $(\phi, \psi)$ for `leftHandedModelMap` at `0`. -/
theorem fderiv_phi_psi_leftHandedModelMap_zero :
    fderiv ℝ (stretchingPhi leftHandedModelMap) 0 (planarPoint 1 0) = 1 ∧
      fderiv ℝ (stretchingPhi leftHandedModelMap) 0 (planarPoint 0 1) = 0 ∧
      fderiv ℝ (stretchingPsi leftHandedModelMap) 0 (planarPoint 1 0) = 0 ∧
      fderiv ℝ (stretchingPsi leftHandedModelMap) 0 (planarPoint 0 1) = -1 :=
  leftHandedModelMap_eq_signed ▸ fderiv_phi_psi_signedModelMap_zero (by norm_num)

/-- Bounded connected open unit square $(0, 1) \times (0, 1)$. -/
def unitSquareOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1}, isOpen_openRect 0 1 0 1⟩
/-- Underlying set of `unitSquareOpens`. -/
theorem unitSquareOpens_def : (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) =
    {p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1} := by rfl
/-- Membership characterization for `unitSquareOpens`. -/
@[simp, grind =] theorem mem_unitSquareOpens_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ unitSquareOpens ↔ p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1 := Iff.rfl
/-- Planar Lebesgue measure of `unitSquareOpens` equals `1`. -/
theorem volume_unitSquareOpens :
    volume (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [unitSquareOpens_def, volume_openRect]; norm_num
/-- Under `F = id`, the entire open unit square `unitSquareOpens` is isotropic. -/
theorem isotropicSet_unitSquareOpens_id :
    isotropicSet unitSquareOpens (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      (unitSquareOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  ext p; rcases partials_id p with ⟨hux, huy, hvx, hvy⟩
  simp [mem_isotropicSet_iff, stretchingPhi_def, stretchingPsi_def, hux, huy, hvx, hvy]
/-- Exact integral $\int_I \Lambda(\mathrm{id}, p, 0) \, dp = 1$ on `unitSquareOpens`. -/
theorem setIntegral_localStretching_unitSquareOpens_id :
    (∫ p in isotropicSet unitSquareOpens id, localStretching id p 0) = 1 := by
  have hloc : ∀ p : P2, localStretching id p 0 = 1 := fun p ↦ by
    rw [localStretching_def, show (id : P2 → P2) = ⇑(ContinuousLinearMap.id ℝ P2) from rfl,
      ContinuousLinearMap.fderiv, ContinuousLinearMap.id_apply, norm_unitDir]
  simp only [isotropicSet_unitSquareOpens_id, hloc, setIntegral_const, Measure.real,
    volume_unitSquareOpens, ENNReal.toReal_one, smul_eq_mul, mul_one]
/-- Exact integral $\int_I \|D(\mathrm{id})\|_{\mathrm{Frob}} = \sqrt{2}$ on `unitSquareOpens`. -/
theorem setIntegral_frobeniusNorm_unitSquareOpens_id :
    (∫ p in isotropicSet unitSquareOpens id, frobeniusNorm id p) = Real.sqrt 2 := by
  have hfrob : ∀ p : P2, frobeniusNorm id p = Real.sqrt 2 := fun p ↦ by
    rcases partials_id p with ⟨hux, huy, hvx, hvy⟩
    rw [frobeniusNorm_def, hux, huy, hvx, hvy]; norm_num
  simp only [isotropicSet_unitSquareOpens_id, hfrob, setIntegral_const, Measure.real,
    volume_unitSquareOpens, ENNReal.toReal_one, smul_eq_mul, one_mul]
/-- **Isotropic Frobenius-prefactor counterexample**: for `F = id` on `unitSquareOpens`,
$\int_I \Lambda(p, 0) = \frac{1}{\sqrt{2}} \int_I \|DF\|_{\mathrm{Frob}} \ne \frac{1}{2} \int_I
\|DF\|_{\mathrm{Frob}}$. -/
theorem setIntegral_localStretching_id_ne_half_frobeniusNorm :
    ContDiffOn ℝ 2 (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) unitSquareOpens ∧
      (∫ p in isotropicSet unitSquareOpens id, localStretching id p 0) =
        (1 / Real.sqrt 2) * (∫ p in isotropicSet unitSquareOpens id, frobeniusNorm id p) ∧
      (∫ p in isotropicSet unitSquareOpens id, localStretching id p 0) ≠
        (1 / 2) * (∫ p in isotropicSet unitSquareOpens id, frobeniusNorm id p) := by
  refine ⟨contDiffOn_id, ?_, fun h ↦ ?_⟩ <;>
    rw [setIntegral_localStretching_unitSquareOpens_id,
      setIntegral_frobeniusNorm_unitSquareOpens_id] at *
  · exact (inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)).symm.trans (by ring)
  · have hsq : Real.sqrt 2 ^ 2 = 2 ^ 2 := congrArg (· ^ 2) (show Real.sqrt 2 = 2 by linarith)
    rw [Real.sq_sqrt (by positivity)] at hsq; norm_num at hsq

/-- Bounded connected open square $(-1, 1) \times (-1, 1)$. -/
def openSquareNegOneOne : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p | p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1}, isOpen_openRect (-1) 1 (-1) 1⟩
/-- Underlying set of `openSquareNegOneOne`. -/
theorem openSquareNegOneOne_def : (openSquareNegOneOne : Set (EuclideanSpace ℝ (Fin 2))) =
    {p | p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1} := by rfl
/-- Membership characterization for `openSquareNegOneOne`. -/
@[simp, grind =] theorem mem_openSquareNegOneOne_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ openSquareNegOneOne ↔ p 0 ∈ Set.Ioo (-1) 1 ∧ p 1 ∈ Set.Ioo (-1) 1 := Iff.rfl
/-- Polynomial map $F_B(x, y) = (x^2 / 2 + y, \; 2 y)$ with vertical branch cut $x = 0$. -/
noncomputable def branchCutCrossingMap
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (p 0 ^ 2 / 2 + p 1) (2 * p 1)
/-- Definitional unfolding of `branchCutCrossingMap`. -/
theorem branchCutCrossingMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    branchCutCrossingMap p = planarPoint (p 0 ^ 2 / 2 + p 1) (2 * p 1) := by rfl
/-- `branchCutCrossingMap` is $C^2$-smooth on `ℝ²`. -/
theorem contDiff_branchCutCrossingMap : ContDiff ℝ 2 branchCutCrossingMap :=
  (contDiff_planarPoint_mk (n := (⊤ : ℕ∞))
    ((((contDiff_coord 0).pow 2).div_const 2).add (contDiff_coord 1))
    (contDiff_const.mul (contDiff_coord 1))).of_le (by decide)
private lemma partials_branchCutCrossingMap (p : P2) :
    partialUx branchCutCrossingMap p = p 0 ∧ partialUy branchCutCrossingMap p = 1 ∧
      partialVx branchCutCrossingMap p = 0 ∧ partialVy branchCutCrossingMap p = 2 := by
  have hdiff : DifferentiableAt ℝ branchCutCrossingMap p :=
    (contDiff_branchCutCrossingMap.differentiable (by decide)).differentiableAt
  refine ⟨fderiv_coord_e0 hdiff 0 ?_, fderiv_coord_e1 hdiff 0 ?_,
    fderiv_coord_e0 hdiff 1 ?_, fderiv_coord_e1 hdiff 1 ?_⟩
  · convert ((hasDerivAt_pow 2 (p 0)).div_const 2).add_const (p 1) using 1 <;>
      [(ext x; simp [branchCutCrossingMap_def]); ring]
  · convert (hasDerivAt_id (p 1)).const_add (p 0 ^ 2 / 2) using 1
    ext y; simp [branchCutCrossingMap_def]
  · convert hasDerivAt_const (p 0) (2 * p 1) using 1; ext x; simp [branchCutCrossingMap_def]
  · convert (hasDerivAt_id (p 1)).const_mul 2 using 1 <;>
      [(ext y; simp [branchCutCrossingMap_def]); ring]
/-- Explicit anisotropy invariant $\phi(x, y) = (x^2 - 5) / 2$ of `branchCutCrossingMap`. -/
theorem stretchingPhi_branchCutCrossingMap (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPhi branchCutCrossingMap p = (p 0 ^ 2 - 5) / 2 := by
  rcases partials_branchCutCrossingMap p with ⟨hux, huy, hvx, hvy⟩
  rw [stretchingPhi_def, hux, huy, hvx, hvy]; ring
/-- Explicit shear invariant $\psi(x, y) = x$ of `branchCutCrossingMap`. -/
theorem stretchingPsi_branchCutCrossingMap (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPsi branchCutCrossingMap p = p 0 := by
  rcases partials_branchCutCrossingMap p with ⟨hux, huy, hvx, hvy⟩
  rw [stretchingPsi_def, hux, huy, hvx, hvy]; ring
private lemma stretchingPhi_branchCutCrossingMap_neg {p : P2}
    (hp : p ∈ openSquareNegOneOne) : stretchingPhi branchCutCrossingMap p < 0 := by
  rw [stretchingPhi_branchCutCrossingMap]
  rcases (mem_openSquareNegOneOne_iff p).mp hp with ⟨⟨hx1, hx2⟩, _⟩; nlinarith
/-- On `openSquareNegOneOne`, `branchCutCrossingMap` has empty isotropic set. -/
theorem isotropicSet_and_remainingSet_branchCutCrossingMap :
    isotropicSet openSquareNegOneOne branchCutCrossingMap = ∅ ∧
      remainingSet openSquareNegOneOne branchCutCrossingMap =
        (openSquareNegOneOne : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨Set.eq_empty_of_forall_notMem fun p hp ↦ (stretchingPhi_branchCutCrossingMap_neg
      ((mem_isotropicSet_iff _ _ p).mp hp).1).ne ((mem_isotropicSet_iff _ _ p).mp hp).2.1, ?_⟩
  ext p; simp only [mem_remainingSet_iff, SetLike.mem_coe, and_iff_left_iff_imp]
  exact fun hp ↦ Or.inl (stretchingPhi_branchCutCrossingMap_neg hp).ne
/-- On `openSquareNegOneOne`, the branch cut $B = \Phi_- \cap \Omega$ of `branchCutCrossingMap`
is the genuine one-dimensional vertical segment $\{p \in (-1, 1)^2 \mid p_0 = 0\}$. -/
theorem phiNegAxis_inter_openSquareNegOneOne_branchCutCrossingMap :
    phiNegAxis branchCutCrossingMap ∩ (openSquareNegOneOne : Set (EuclideanSpace ℝ (Fin 2))) =
      {p ∈ (openSquareNegOneOne : Set (EuclideanSpace ℝ (Fin 2))) | p 0 = 0} := by
  ext p; simp only [Set.mem_inter_iff, mem_phiNegAxis_iff, SetLike.mem_coe, Set.mem_ofPred,
    stretchingPsi_branchCutCrossingMap]
  exact ⟨fun ⟨⟨_, hx⟩, hp⟩ ↦ ⟨hp, hx⟩,
    fun ⟨hp, hx⟩ ↦ ⟨⟨stretchingPhi_branchCutCrossingMap_neg hp, hx⟩, hp⟩⟩
/-- **Smoothness of reduced $\theta^-$ across the vertical branch cut $B = \Phi_-$**:
`thetaMinus branchCutCrossingMap` is $C^1$-smooth on all of `openSquareNegOneOne` and evaluates to
`0` (unit horizontal direction `(1, 0)`) along `x = 0`. -/
theorem contDiffOn_thetaMinus_branchCutCrossingMap :
    ContDiffOn ℝ 1 (thetaMinus branchCutCrossingMap) openSquareNegOneOne ∧
      ∀ y : ℝ, thetaMinus branchCutCrossingMap (planarPoint 0 y) = 0 ∧
        unitDir (thetaMinus branchCutCrossingMap (planarPoint 0 y)) = planarPoint 1 0 := by
  have hsdiff : remainingSet openSquareNegOneOne branchCutCrossingMap \
      phiPosAxis branchCutCrossingMap = (openSquareNegOneOne : Set P2) := by
    rw [isotropicSet_and_remainingSet_branchCutCrossingMap.2]; ext p
    simp only [Set.mem_sdiff, mem_phiPosAxis_iff, SetLike.mem_coe, and_iff_left_iff_imp]
    exact fun hp ⟨hpos, _⟩ ↦
      absurd hpos (not_lt.mpr (stretchingPhi_branchCutCrossingMap_neg hp).le)
  refine ⟨hsdiff ▸ contDiffOn_thetaMinus (Ω := openSquareNegOneOne)
    contDiff_branchCutCrossingMap.contDiffOn, fun y ↦ ?_⟩
  have hθ : thetaMinus branchCutCrossingMap (planarPoint 0 y) = 0 :=
    thetaMinus_of_psi_eq_zero_of_neg (by rw [stretchingPhi_branchCutCrossingMap]; simp; norm_num)
      (by rw [stretchingPsi_branchCutCrossingMap]; simp)
  exact ⟨hθ, by rw [hθ, unitDir_zero]⟩

end WitnessMaps

end Papers.arxiv_2101_10387

end
