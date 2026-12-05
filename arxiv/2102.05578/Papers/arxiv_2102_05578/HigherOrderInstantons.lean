module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge Field
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.TwoForm

/-!
# Higher-Order Instantons and Formal Pre-Symplectic Geometry on $G_2$-Manifolds

Formalizes the first half of Section 3 of Hu–Zong (`arXiv:2102.05578v1`) under standard Lean
axioms (the $U(1)$ vanishing theorems, Introduction Summary Theorem, flat-space counterexample,
and explicit $\mathbb{R}^7$ example family follow in
`Papers.«arxiv-2102.05578».HigherOrderInstantonsExample`):

- Higher-order, higher-order flat, self-dual, anti-self-dual, and special higher-order
  instanton definitions for both $U(1)$ connections/curvatures and orthonormal components of
  compact Lie algebras (`IsHigherOrderInstanton`, `IsHigherOrderGInstanton`,
  `IsHigherOrderFlatInstanton`, `IsSelfDualHigherOrderInstanton`,
  `IsAntiSelfDualHigherOrderInstanton`, `IsSelfDualInstanton`, `IsAntiSelfDualInstanton`,
  `IsSpecialHigherOrderInstanton`, `IsTrivialSpecialHigherOrderInstanton`).
- Top-form squared norm `normSqForm` (`|•|_{g_φ} = • ∧ ⋆•`), the higher-order instanton norm
  characterization `isHigherOrderInstanton_iff_normSq` (`2 |F_B|_{g_φ} = |F_B ∧ φ|_{g_φ}`) and
  its Lie-algebra generalization `isHigherOrderGInstanton_iff_normSq`, and the four-way TFAE
  `corollary_mk_tfae` / `corollary_mk_gInstanton_tfae` / `corollary_mk_connection_tfae`.
- Genuine `Matrix (Fin n) (Fin n)`-valued formal pre-symplectic $2$-form `preSymplecticForm`
  on closed $G_2$-manifolds, its Gateaux exterior derivative `preSymplecticExtDeriv_eq_zero`,
  and gauge degeneracy `gaugeVectorField_interior_preSymplecticForm_eq_zero`.

## Source correspondence

- `main.tex` L943–950, L1153–1154: `IsHigherOrderInstanton`, `IsHigherOrderGInstanton`,
  `IsHigherOrderFlatInstanton`, `IsSelfDualHigherOrderInstanton`,
  `IsAntiSelfDualHigherOrderInstanton`, `IsSelfDualInstanton`, `IsAntiSelfDualInstanton`,
  `IsSpecialHigherOrderInstanton`, `IsTrivialSpecialHigherOrderInstanton`.
- `main.tex` L951–1002: `normSqForm`, `isHigherOrderInstanton_iff_normSq`,
  `isHigherOrderGInstanton_iff_normSq`, `corollary_mk_tfae`, `corollary_mk_gInstanton_tfae`,
  `corollary_mk_connection_tfae`.
- `main.tex` L1005–1054: `matCurvature`, `matCovDerivZero`, `matCovDerivOne`,
  `IsInstantonTangent`, `gaugeVectorField`, `preSymplecticForm`, `preSymplecticExtDeriv`,
  `preSymplecticExtDeriv_eq_zero`, `gaugeVectorField_interior_preSymplecticForm_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module exteriorPower TauCeti SpecialHolonomy Set Filter
open scoped ContDiff Manifold RealInnerProductSpace Topology

/-! ### Pointwise $G_2$ exterior-algebra helpers on `EuclideanSpace ℝ (Fin 7)` -/

section PointwiseHelpers

local notation "V₇" => EuclideanSpace ℝ (Fin 7)
local notation "Ω[" k "]" => (EuclideanSpace ℝ (Fin 7)) [⋀^Fin k]→L[ℝ] ℝ
local notation "flipL" => paperFlip7.toLinearIsometry.toContinuousLinearMap

private lemma wedge_zero_right_pt {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k l : ℕ} (α : V [⋀^Fin k]→L[ℝ] ℝ) : α.wedge (0 : V [⋀^Fin l]→L[ℝ] ℝ) = 0 := by
  rw [← zero_smul ℝ (0 : V [⋀^Fin l]→L[ℝ] ℝ), ContinuousAlternatingMap.wedge_smul_right, zero_smul]

private lemma compCLM_flip_invol {k : ℕ} (α : Ω[k]) :
    (α.compContinuousLinearMap flipL).compContinuousLinearMap flipL = α := by
  ext v; simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1; funext i; exact paperFlip7_comp_self (v i)

private lemma stdBasis7_coord (m n : Fin 7) :
    (stdBasis7 m).ofLp n = if n = m then 1 else 0 := by
  rw [stdBasis7_def]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

private lemma stdBasisForm_one_apply (m : Fin 7) (v : V₇) :
    stdBasisForm ![m] ![v] = v.ofLp m := by
  rw [stdBasisForm_def, alternatingFormEquiv_ιMulti_apply, Matrix.det_unique]
  simp only [Matrix.of_apply, Function.comp_apply, Fin.default_eq_zero, Matrix.cons_val_zero,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, stdBasis7_coord]
  rw [Fin.sum_univ_seven]
  fin_cases m <;> simp

/-- Explicit evaluation of `α ∧ β` on three vectors for a $1$-form `α` and $2$-form `β`. -/
theorem wedge_apply_one_two {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) (β : V [⋀^Fin 2]→L[ℝ] ℝ) (u v w : V) :
    (α.wedge β) ![u, v, w] =
      α ![u] * β ![v, w] - α ![v] * β ![u, w] + α ![w] * β ![u, v] := by
  have hcons : Matrix.vecCons u ![v, w] = ![u, v, w] := rfl
  rw [← hcons, ← ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.curryLeft_pairedWedge (k := 0) (l := 1),
    ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  simp only [← ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.wedge_apply_one_one,
    ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousLinearMap.mul_apply']
  have hvw : (![v, w] ∘ Fin.cast (show 0 + (1 + 1) = 0 + 1 + 1 by omega)) ∘
      Fin.cast (Nat.zero_add 2).symm = ![v, w] := by
    funext i; fin_cases i <;> rfl
  have hu : Matrix.vecCons u (0 : Fin 0 → V) = ![u] := by
    funext i; fin_cases i; rfl
  rw [hvw, hu]
  norm_num
  ring

/-- Pfaffian formula for `F ∧ F` on four vectors for any real $2$-form `F`. -/
theorem wedge_apply_two_two_self {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V [⋀^Fin 2]→L[ℝ] ℝ) (a b c d : V) :
    (F.wedge F) ![a, b, c, d] =
      2 * (F ![a, b] * F ![c, d] - F ![a, c] * F ![b, d] + F ![a, d] * F ![b, c]) := by
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_mul_apply_two_two]
  ring

private lemma stdBasisForm_one_comp_flip (i : Fin 7) :
    (stdBasisForm ![i]).compContinuousLinearMap flipL =
      (if i = 6 then (-1 : ℝ) else 1) • stdBasisForm ![i] := by
  ext v
  have hv : v = ![v 0] := funext fun r ↦ by fin_cases r; rfl
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  have hfv : flipL ∘ v = ![paperFlip7 (v 0)] := funext fun r ↦ by fin_cases r; rfl
  rw [hfv, hv, stdBasisForm_one_apply, stdBasisForm_one_apply, paperFlip7_apply]
  split_ifs <;> simp

private lemma stdBasisForm_four_eq_wedge (a b c d : Fin 7) :
    stdBasisForm ![a, b, c, d] =
      (((stdBasisForm ![a]).wedge (stdBasisForm ![b])).wedge (stdBasisForm ![c])).wedge
        (stdBasisForm ![d]) := by
  simp only [stdBasisForm_wedge]
  congr 1; funext r; fin_cases r <;> rfl

/-- Explicit $7$-term coordinate expansion of Hu–Zong's Hodge-dual $4$-form `⋆φ₀`. -/
theorem paperStdG2DualForm_eq :
    paperStdG2DualForm =
      stdBasisForm ![3, 4, 5, 6] + stdBasisForm ![1, 2, 5, 6] - stdBasisForm ![1, 2, 3, 4] +
      stdBasisForm ![0, 2, 4, 6] + stdBasisForm ![0, 2, 3, 5] + stdBasisForm ![0, 1, 4, 5] -
      stdBasisForm ![0, 1, 3, 6] := by
  have h4 (a b c d : Fin 7) :
      (stdBasisForm ![a, b, c, d]).compContinuousLinearMap flipL =
        ((if a = 6 then (-1 : ℝ) else 1) * (if b = 6 then -1 else 1) *
         (if c = 6 then -1 else 1) * (if d = 6 then -1 else 1)) •
          stdBasisForm ![a, b, c, d] := by
    rw [stdBasisForm_four_eq_wedge,
      ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
      ← ContinuousAlternatingMap.wedge_compContinuousLinearMap]
    simp only [stdBasisForm_one_comp_flip, ContinuousAlternatingMap.wedge_smul_left,
      ContinuousAlternatingMap.wedge_smul_right, smul_smul]
    congr 1; ring
  rw [paperStdG2DualForm_eq_neg_comp_flip, stdG2DualForm_eq]
  simp only [compCLM_add, compCLM_sub, h4, Fin.isValue, show (3 : Fin 7) ≠ 6 by decide,
    show (4 : Fin 7) ≠ 6 by decide, show (5 : Fin 7) ≠ 6 by decide,
    show (1 : Fin 7) ≠ 6 by decide, show (2 : Fin 7) ≠ 6 by decide,
    show (0 : Fin 7) ≠ 6 by decide, ↓reduceIte]
  module

/-- Pointwise characterization `ξ ∈ paperLambdaFour2 ⊔ paperLambdaFour3 ↔ ξ ∧ φ₀ = 0`. -/
theorem paperFour_mem_sup_iff_wedge_eq_zero (ξ : Ω[4]) :
    ξ ∈ paperLambdaFour2 ⊔ paperLambdaFour3 ↔ ξ.wedge paperStdG2Form = 0 := by
  have hcomm (η : Ω[4]) : η.wedge paperStdG2Form = paperStdG2Form.wedge η := by
    ext v; have hc := η.wedge_comm paperStdG2Form v
    simpa [show (-1 : ℝ) ^ (4 * 3) = 1 by norm_num] using hc
  constructor
  · intro h
    obtain ⟨ξ₂, h₂, ξ₃, h₃, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨α, rfl⟩ := mem_paperLambdaFour2_iff.1 h₂
    have hα0 : (α.wedge paperStdG2Form).wedge paperStdG2Form = 0 := by
      ext v; rw [ContinuousAlternatingMap.wedge_assoc, paperStdG2Form_wedge_self,
        wedge_zero_right_pt]
      rfl
    rw [ContinuousAlternatingMap.wedge_add_left, hα0, zero_add, hcomm,
      (mem_paperLambdaFour3_iff.1 h₃).1]
  · intro h0
    set ξ' : Ω[4] := ξ.compContinuousLinearMap flipL
    have hflip0 : ξ'.wedge stdG2Form = 0 := by
      have hc := congrArg (fun η : Ω[7] ↦ η.compContinuousLinearMap flipL) h0
      rw [← ContinuousAlternatingMap.wedge_compContinuousLinearMap, paperStdG2Form_def,
        compCLM_flip_invol] at hc
      exact hc.trans (by ext v; rfl)
    have hdecomp := isCompl_sup_g2LambdaFour1_g2LambdaFour7_g2LambdaFour27
    obtain ⟨ξ₁₇, h₁₇, ξ₂₇, h₂₇, hsum⟩ := Submodule.mem_sup.1
      (eq_top_iff.1 hdecomp.codisjoint.eq_top (Submodule.mem_top : ξ' ∈ ⊤))
    obtain ⟨ξ₁, h₁, ξ₇, h₇, rfl⟩ := Submodule.mem_sup.1 h₁₇
    obtain ⟨c, rfl⟩ := mem_g2LambdaFour1_iff.1 h₁
    obtain ⟨α', rfl⟩ := mem_g2LambdaFour7_iff.1 h₇
    have hc0 : c = 0 := by
      have hw : ξ'.wedge stdG2Form = (c * 7) • stdVol7 := by
        rw [← hsum, ContinuousAlternatingMap.wedge_add_left,
          ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left]
        have hd : stdG2DualForm.wedge stdG2Form = (7 : ℝ) • stdVol7 := by
          have hc' : stdG2DualForm.wedge stdG2Form = stdG2Form.wedge stdG2DualForm := by
            ext v; have h := stdG2DualForm.wedge_comm stdG2Form v
            simpa [show (-1 : ℝ) ^ (4 * 3) = 1 by norm_num] using h
          rw [hc', stdG2Form_wedge_stdG2DualForm]
        have h70 : (α'.wedge stdG2Form).wedge stdG2Form = 0 := by
          ext v; rw [ContinuousAlternatingMap.wedge_assoc, stdG2Form_wedge_stdG2Form,
            wedge_zero_right_pt]
          rfl
        have h270 : ξ₂₇.wedge stdG2Form = 0 := by
          have hst := (mem_g2LambdaThree27_iff.1 (mem_g2LambdaFour27_iff.1 h₂₇)).2
          rw [stdG2DualForm_def] at hst
          have h34 : 3 + 4 = finrank ℝ V₇ := by simp
          have h43 : 4 + 3 = finrank ℝ V₇ := by simp
          ext v
          have hw1 := stdOrientation7.wedge_formHodgeStar_apply h34
            (stdOrientation7.formHodgeStar h43 ξ₂₇) stdG2Form v
          have hw2 := stdOrientation7.wedge_formHodgeStar_apply h43 ξ₂₇ stdG2DualForm v
          rw [formHodgeStar_stdG2DualForm] at hw2
          rw [hst] at hw1
          have hin : alternatingFormInner V₇ 4 ξ₂₇ stdG2DualForm =
              alternatingFormInner V₇ 3 (stdOrientation7.formHodgeStar h43 ξ₂₇) stdG2Form := by
            rw [stdG2DualForm_def, ← stdOrientation7.alternatingFormInner_formHodgeStar h34
              (stdOrientation7.formHodgeStar h43 ξ₂₇) stdG2Form,
              formHodgeStar_invol h43 h34]
          rw [hw2, hin, ← hw1]
        rw [hd, h70, h270, add_zero, add_zero, smul_smul]
      rw [hflip0] at hw
      have hcz : c * 7 = 0 := (smul_eq_zero.1 hw.symm).resolve_right stdVol7_ne_zero
      linarith
    subst hc0; simp only [zero_smul, zero_add] at hsum
    have hξ : ξ = (α'.compContinuousLinearMap flipL).wedge paperStdG2Form +
        ξ₂₇.compContinuousLinearMap flipL := by
      have hc := congrArg (fun η : Ω[4] ↦ η.compContinuousLinearMap flipL) hsum.symm
      rw [compCLM_flip_invol, compCLM_add, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap,
        ← paperStdG2Form_def] at hc
      exact hc
    rw [hξ]
    refine Submodule.add_mem_sup (mem_paperLambdaFour2_iff.2 ⟨_, rfl⟩) ?_
    rw [mem_paperLambdaFour3_iff_comp_flip, compCLM_flip_invol]
    exact h₂₇

/-- Exact explicit formula for the `paperLambdaFour2` projection of any `ξ ∈ Ω[4]` satisfying
`ξ ∧ φ₀ = 0`: setting `α = -(1/4) • ⋆((⋆ξ) ∧ φ₀)` gives `ξ - α ∧ φ₀ ∈ paperLambdaFour3`. -/
theorem paperFour_sub_proj_mem_paperLambdaFour3 {ξ : Ω[4]} (h0 : ξ.wedge paperStdG2Form = 0)
    (h61 : 6 + 1 = finrank ℝ V₇) (h43 : 4 + 3 = finrank ℝ V₇) :
    ξ - ((-(1 / 4 : ℝ) • stdOrientation7.formHodgeStar h61
        ((stdOrientation7.formHodgeStar h43 ξ).wedge paperStdG2Form)).wedge paperStdG2Form) ∈
      paperLambdaFour3 := by
  let s61 := stdOrientation7.formHodgeStar h61
  let s43 := stdOrientation7.formHodgeStar h43
  obtain ⟨ξ₂, h₂, ξ₃, h₃, hsum⟩ := Submodule.mem_sup.1
    ((paperFour_mem_sup_iff_wedge_eq_zero ξ).2 h0)
  obtain ⟨α, rfl⟩ := mem_paperLambdaFour2_iff.1 h₂
  have hstar_ξ₃ : (s43 ξ₃).wedge paperStdG2Form = 0 := by
    have h1 := (mem_paperLambdaThree3_iff.1 (mem_paperLambdaFour3_iff_hodgeStar.1 h₃)).1
    ext v; have hc := (s43 ξ₃).wedge_comm paperStdG2Form v
    rw [hc]; change _ • (paperStdG2Form.wedge (s43 ξ₃)) _ = 0
    rw [h1]; simp
  have hstar_α : -(1 / 4 : ℝ) • s61 ((s43 (α.wedge paperStdG2Form)).wedge paperStdG2Form) = α := by
    have hor : _root_.Orientation.map (Fin 7) paperFlip7.toLinearEquiv (-stdOrientation7) =
        stdOrientation7 := by
      refine orientation_map_eq_of_volumeFormL_comp (-stdOrientation7) stdOrientation7
        paperFlip7 ?_
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
        _root_.Orientation.volumeFormL_apply, _root_.Orientation.volumeForm_neg_orientation,
        neg_apply]
      have hvol : stdVol7.compContinuousLinearMap flipL = -stdVol7 := by
        have h := congrArg ((7 : ℝ)⁻¹ • ·) paperStdG2Form_wedge_paperStdG2DualForm
        rw [paperStdG2Form_def, paperStdG2DualForm_eq_neg_comp_flip] at h
        have hw : (stdG2Form.compContinuousLinearMap flipL).wedge
            (-stdG2DualForm.compContinuousLinearMap flipL) =
            -((stdG2Form.wedge stdG2DualForm).compContinuousLinearMap flipL) := by
          rw [← neg_one_smul ℝ (stdG2DualForm.compContinuousLinearMap flipL),
            ContinuousAlternatingMap.wedge_smul_right,
            ContinuousAlternatingMap.wedge_compContinuousLinearMap]
          ext w; simp
        rw [hw, stdG2Form_wedge_stdG2DualForm, compCLM_smul, smul_smul,
          inv_mul_cancel₀ (by norm_num), one_smul] at h
        have h' := congrArg Neg.neg h
        simpa [smul_neg, smul_smul, inv_mul_cancel₀ (by norm_num : (7 : ℝ) ≠ 0)] using h'
      have hv := congrArg (fun η : Ω[7] ↦ η v) hvol
      simpa [stdVol7_def, _root_.Orientation.volumeFormL_apply] using hv
    set β : Ω[1] := α.compContinuousLinearMap flipL
    have hαβ : α = β.compContinuousLinearMap flipL := (compCLM_flip_invol α).symm
    rw [hαβ, paperStdG2Form_def, ContinuousAlternatingMap.wedge_compContinuousLinearMap]
    have hs1 := formHodgeStar_compLinearIsometryEquiv (-stdOrientation7) stdOrientation7
      paperFlip7 hor h43 h43 (β.wedge stdG2Form)
    rw [_root_.Orientation.formHodgeStar_neg_orientation] at hs1
    have hs1' : s43 ((β.wedge stdG2Form).compContinuousLinearMap flipL) =
        -((s43 (β.wedge stdG2Form)).compContinuousLinearMap flipL) :=
      neg_eq_iff_eq_neg.1 hs1
    have hwneg : (-((s43 (β.wedge stdG2Form)).compContinuousLinearMap flipL)).wedge
        (stdG2Form.compContinuousLinearMap flipL) =
        -(((s43 (β.wedge stdG2Form)).wedge stdG2Form).compContinuousLinearMap flipL) := by
      rw [← neg_one_smul ℝ ((s43 (β.wedge stdG2Form)).compContinuousLinearMap flipL),
        ContinuousAlternatingMap.wedge_smul_left,
        ContinuousAlternatingMap.wedge_compContinuousLinearMap]
      ext w; simp
    rw [hs1', hwneg, map_neg]
    have hs2 := formHodgeStar_compLinearIsometryEquiv (-stdOrientation7) stdOrientation7
      paperFlip7 hor h61 h61 ((s43 (β.wedge stdG2Form)).wedge stdG2Form)
    rw [_root_.Orientation.formHodgeStar_neg_orientation] at hs2
    have hs2' : s61 (((s43 (β.wedge stdG2Form)).wedge stdG2Form).compContinuousLinearMap flipL) =
        -((s61 ((s43 (β.wedge stdG2Form)).wedge stdG2Form)).compContinuousLinearMap flipL) :=
      neg_eq_iff_eq_neg.1 hs2
    rw [hs2', neg_neg, ← compCLM_smul]
    have hid := g2OneToThree7_symm_apply (g2OneToThree7 β)
    rw [g2OneToThree7.symm_apply_apply, g2OneToThree7_apply] at hid
    change (-(1 / 4 : ℝ) • s61 ((s43 (β.wedge stdG2Form)).wedge stdG2Form)).compContinuousLinearMap
      flipL = β.compContinuousLinearMap flipL
    congr 1
    exact hid.symm
  change ξ - (-(1 / 4 : ℝ) • s61 ((s43 ξ).wedge paperStdG2Form)).wedge paperStdG2Form ∈
    paperLambdaFour3
  rw [← hsum, map_add s43, ContinuousAlternatingMap.wedge_add_left, hstar_ξ₃, add_zero, hstar_α,
    add_sub_cancel_left]
  exact h₃

end PointwiseHelpers

/-! ### Metric-independent higher-order instanton predicates -/

section MetricIndependentDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Higher-order flat $U(1)$-instanton condition: `F ∧ F = 0`. -/
def IsHigherOrderFlatInstanton (F : SmoothForm I M ℝ 2) : Prop :=
  SmoothForm.wedge F F = 0

@[simp]
theorem isHigherOrderFlatInstanton_iff (F : SmoothForm I M ℝ 2) :
    IsHigherOrderFlatInstanton F ↔ SmoothForm.wedge F F = 0 :=
  Iff.rfl

/-- Self-dual higher-order $U(1)$-instanton condition: `F ∧ F ∈ Λ⁴_{(2)}(M)`. -/
def IsSelfDualHigherOrderInstanton (φ : SmoothForm I M ℝ 3) (F : SmoothForm I M ℝ 2) : Prop :=
  SmoothForm.wedge F F ∈ lambdaFour2 φ

@[simp]
theorem isSelfDualHigherOrderInstanton_iff (φ : SmoothForm I M ℝ 3) (F : SmoothForm I M ℝ 2) :
    IsSelfDualHigherOrderInstanton φ F ↔ SmoothForm.wedge F F ∈ lambdaFour2 φ :=
  Iff.rfl

/-- Trivial special higher-order $U(1)$-instanton condition on a $1$-form `B`: `B ∧ dB = 0`. -/
def IsTrivialSpecialHigherOrderInstanton (B : SmoothForm I M ℝ 1) : Prop :=
  SmoothForm.wedge B (mextDerivₗ I 1 B) = 0

@[simp]
theorem isTrivialSpecialHigherOrderInstanton_iff (B : SmoothForm I M ℝ 1) :
    IsTrivialSpecialHigherOrderInstanton B ↔ SmoothForm.wedge B (mextDerivₗ I 1 B) = 0 :=
  Iff.rfl

end MetricIndependentDefs

/-! ### Manifold degree-$4$ $G_2$ characterization, instanton definitions, and Norm Theorem -/

section DefinitionsAndNormTheorem

local notation "V₇" => EuclideanSpace ℝ (Fin 7)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Smooth characterization `ξ ∈ Λ⁴_{(2)}(M) ⊔ Λ⁴_{(3)}(M) ↔ ξ ∧ φ = 0` on any $G_2$-manifold. -/
theorem mem_sup_lambdaFour2_lambdaFour3_iff {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) (ξ : SmoothForm I M ℝ 4) :
    ξ ∈ lambdaFour2 φ ⊔ lambdaFour3 o φ ↔ SmoothForm.wedge ξ φ = 0 := by
  have hφAt (x : M) := (isG2Form_def o x (φ.1 x)).1 ((isG2Structure_def o φ).1 hφ x)
  have hcomm (η : SmoothForm I M ℝ 4) : SmoothForm.wedge η φ = SmoothForm.wedge φ η := by
    apply Subtype.ext; funext x; ext v
    have hc := SmoothForm.wedge_comm η φ x v
    simpa [show (-1 : ℝ) ^ (4 * 3) = 1 by norm_num] using hc
  constructor
  · intro h
    obtain ⟨ξ₂, h₂, ξ₃, h₃, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨α, rfl⟩ := (mem_lambdaFour2_iff φ ξ₂).1 h₂
    have hα0 : SmoothForm.wedge (SmoothForm.wedge α φ) φ = 0 := by
      apply Subtype.ext; funext x; ext v
      rw [SmoothForm.wedge_assoc_apply]
      obtain ⟨e, _, hfx⟩ := hφAt x
      have hφφ : (SmoothForm.wedge φ φ).1 x = 0 := by
        rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
          ← ContinuousAlternatingMap.wedge_def, hfx,
          ContinuousAlternatingMap.wedge_compContinuousLinearMap, paperStdG2Form_wedge_self]
        ext w; rfl
      rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
        ← ContinuousAlternatingMap.wedge_def, hφφ, wedge_zero_right_pt]
      rfl
    rw [map_add, LinearMap.add_apply, hα0, zero_add, hcomm, (mem_lambdaFour3_iff o φ ξ₃).1 h₃ |>.1]
  · intro h0
    let α : SmoothForm I M ℝ 1 := -(1 / 4 : ℝ) •
      SmoothForm.hodgeStar o (by norm_num : 6 + 1 = 7)
        (SmoothForm.wedge (SmoothForm.hodgeStar o (by norm_num : 4 + 3 = 7) ξ) φ)
    have hmem2 : SmoothForm.wedge α φ ∈ lambdaFour2 φ := (mem_lambdaFour2_iff φ _).2 ⟨α, rfl⟩
    have hmem3 : ξ - SmoothForm.wedge α φ ∈ lambdaFour3 o φ := by
      rw [mem_lambdaFour3_iff]
      have hpt (x : M) (e : TangentSpace I x ≃ₗᵢ[ℝ] V₇)
          (he : let _ := o.fact_finrank_tangentSpace x
            _root_.Orientation.map (Fin 7) e.toLinearEquiv (o.orientationAt x) = stdOrientation7)
          (hfx : φ.1 x =
            paperStdG2Form.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap) :
          ((ξ - SmoothForm.wedge α φ).1 x).compContinuousLinearMap
            e.symm.toLinearIsometry.toContinuousLinearMap ∈ paperLambdaFour3 := by
        let _ := o.fact_finrank_tangentSpace x
        let eL := e.toLinearIsometry.toContinuousLinearMap
        let eSL := e.symm.toLinearIsometry.toContinuousLinearMap
        set ξ₀ := (ξ.1 x).compContinuousLinearMap eSL
        have hξx : ξ.1 x = ξ₀.compContinuousLinearMap eL := (compCLM_symm_comp e (ξ.1 x)).symm
        have hξ0 : ξ₀.wedge paperStdG2Form = 0 := by
          have hx0 : (SmoothForm.wedge ξ φ).1 x = 0 := congrArg (fun η ↦ η.1 x) h0
          rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
            ← ContinuousAlternatingMap.wedge_def, hξx, hfx,
            ContinuousAlternatingMap.wedge_compContinuousLinearMap] at hx0
          have hc := congrArg (fun η ↦ η.compContinuousLinearMap eSL) hx0
          rw [compCLM_comp_symm e] at hc
          exact hc.trans (by ext w; rfl)
        have h61 : 6 + 1 = finrank ℝ V₇ := by simp
        have h43 : 4 + 3 = finrank ℝ V₇ := by simp
        have hαx : (α.1 x).compContinuousLinearMap eSL =
            -(1 / 4 : ℝ) • stdOrientation7.formHodgeStar h61
              ((stdOrientation7.formHodgeStar h43 ξ₀).wedge paperStdG2Form) := by
          change ((-(1 / 4 : ℝ) • SmoothForm.hodgeStar o (by norm_num : 6 + 1 = 7)
            (SmoothForm.wedge (SmoothForm.hodgeStar o (by norm_num : 4 + 3 = 7) ξ) φ)).1
              x).compContinuousLinearMap eSL = _
          rw [Submodule.coe_smul, Pi.smul_apply, compCLM_smul]
          congr 1
          rw [SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, SmoothForm.coe_wedge,
            RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
            SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply, hξx, hfx,
            formHodgeStar_compLinearIsometryEquiv (o.orientationAt x) stdOrientation7 e he
              (by rw [o.finrank_tangentSpace_eq]; norm_num) h43,
            ContinuousAlternatingMap.wedge_compContinuousLinearMap,
            formHodgeStar_compLinearIsometryEquiv (o.orientationAt x) stdOrientation7 e he
              (by rw [o.finrank_tangentSpace_eq]; norm_num) h61,
            compCLM_comp_symm e]
        have hdiff : ((ξ - SmoothForm.wedge α φ).1 x).compContinuousLinearMap eSL =
            ξ₀ - ((α.1 x).compContinuousLinearMap eSL).wedge paperStdG2Form := by
          rw [Submodule.coe_sub, Pi.sub_apply, compCLM_sub, SmoothForm.coe_wedge,
            RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def]
          have hαL : α.1 x = ((α.1 x).compContinuousLinearMap eSL).compContinuousLinearMap eL :=
            (compCLM_symm_comp e (α.1 x)).symm
          conv_lhs => arg 2; arg 1; rw [hαL, hfx]
          rw [ContinuousAlternatingMap.wedge_compContinuousLinearMap, compCLM_comp_symm e]
        rw [hdiff, hαx]
        exact paperFour_sub_proj_mem_paperLambdaFour3 hξ0 h61 h43
      constructor
      · apply Subtype.ext; funext x
        obtain ⟨e, he, hfx⟩ := hφAt x
        let eL := e.toLinearIsometry.toContinuousLinearMap
        let eSL := e.symm.toLinearIsometry.toContinuousLinearMap
        have hm := (mem_paperLambdaFour3_iff.1 (hpt x e he hfx)).1
        rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
          ← ContinuousAlternatingMap.wedge_def, hfx]
        have hη : (ξ - SmoothForm.wedge α φ).1 x =
            (((ξ - SmoothForm.wedge α φ).1 x).compContinuousLinearMap eSL).compContinuousLinearMap
              eL := (compCLM_symm_comp e _).symm
        rw [hη, ContinuousAlternatingMap.wedge_compContinuousLinearMap, hm]
        ext v; rfl
      · apply Subtype.ext; funext x
        obtain ⟨e, he, hfx⟩ := hφAt x
        let _ := o.fact_finrank_tangentSpace x
        let eL := e.toLinearIsometry.toContinuousLinearMap
        let eSL := e.symm.toLinearIsometry.toContinuousLinearMap
        have hm := (mem_paperLambdaFour3_iff.1 (hpt x e he hfx)).2
        rw [SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
          ← ContinuousAlternatingMap.wedge_def, SmoothForm.coe_hodgeStar, RoughForm.hodgeStar_apply,
          hfx]
        have hη : (ξ - SmoothForm.wedge α φ).1 x =
            (((ξ - SmoothForm.wedge α φ).1 x).compContinuousLinearMap eSL).compContinuousLinearMap
              eL := (compCLM_symm_comp e _).symm
        rw [hη, formHodgeStar_compLinearIsometryEquiv (o.orientationAt x) stdOrientation7 e he
          (by rw [o.finrank_tangentSpace_eq]; norm_num) (by simp : 4 + 3 = finrank ℝ V₇),
          ContinuousAlternatingMap.wedge_compContinuousLinearMap, hm]
        ext v; rfl
    have heq : ξ = SmoothForm.wedge α φ + (ξ - SmoothForm.wedge α φ) := by abel
    rw [heq]
    exact Submodule.add_mem_sup hmem2 hmem3

/-- Higher-order $U(1)$-instanton condition on a curvature $2$-form `F`:
`F ∧ F ∈ Λ⁴_{(2)}(M) ⊕ Λ⁴_{(3)}(M)`. -/
def IsHigherOrderInstanton (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (F : SmoothForm I M ℝ 2) : Prop :=
  SmoothForm.wedge F F ∈ lambdaFour2 φ ⊔ lambdaFour3 o φ

theorem isHigherOrderInstanton_def (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (F : SmoothForm I M ℝ 2) :
    IsHigherOrderInstanton o φ F ↔ SmoothForm.wedge F F ∈ lambdaFour2 φ ⊔ lambdaFour3 o φ :=
  Iff.rfl

/-- Equivalent Euler–Lagrange characterization `IsHigherOrderInstanton o φ F ↔ (F ∧ F) ∧ φ = 0`
on any $G_2$-manifold. -/
theorem isHigherOrderInstanton_iff_wedge_eq_zero {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) (F : SmoothForm I M ℝ 2) :
    IsHigherOrderInstanton o φ F ↔ SmoothForm.wedge (SmoothForm.wedge F F) φ = 0 :=
  mem_sup_lambdaFour2_lambdaFour3_iff hφ (SmoothForm.wedge F F)

/-- Anti-self-dual higher-order $U(1)$-instanton condition: `F ∧ F ∈ Λ⁴_{(3)}(M)`. -/
def IsAntiSelfDualHigherOrderInstanton (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (F : SmoothForm I M ℝ 2) : Prop :=
  SmoothForm.wedge F F ∈ lambdaFour3 o φ

@[simp]
theorem isAntiSelfDualHigherOrderInstanton_iff (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (F : SmoothForm I M ℝ 2) :
    IsAntiSelfDualHigherOrderInstanton o φ F ↔ SmoothForm.wedge F F ∈ lambdaFour3 o φ :=
  Iff.rfl

/-- Self-dual $U(1)$-instanton condition: `F ∈ Λ²_{(1)}(M)`. -/
def IsSelfDualInstanton (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (F : SmoothForm I M ℝ 2) : Prop :=
  F ∈ lambdaTwo1 o φ

@[simp]
theorem isSelfDualInstanton_iff (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (F : SmoothForm I M ℝ 2) :
    IsSelfDualInstanton o φ F ↔ F ∈ lambdaTwo1 o φ :=
  Iff.rfl

/-- Anti-self-dual $U(1)$-instanton condition: `F ∈ Λ²_{(2)}(M)`. -/
def IsAntiSelfDualInstanton (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (F : SmoothForm I M ℝ 2) : Prop :=
  F ∈ lambdaTwo2 o φ

@[simp]
theorem isAntiSelfDualInstanton_iff (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (F : SmoothForm I M ℝ 2) :
    IsAntiSelfDualInstanton o φ F ↔ F ∈ lambdaTwo2 o φ :=
  Iff.rfl

/-- Special higher-order $U(1)$-instanton condition on a $1$-form `B`: `B ∧ dB ∈ Λ³_{(3)}(M)`. -/
def IsSpecialHigherOrderInstanton (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (B : SmoothForm I M ℝ 1) : Prop :=
  SmoothForm.wedge B (mextDerivₗ I 1 B) ∈ lambdaThree3 o φ

@[simp]
theorem isSpecialHigherOrderInstanton_iff (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (B : SmoothForm I M ℝ 1) :
    IsSpecialHigherOrderInstanton o φ B ↔
      SmoothForm.wedge B (mextDerivₗ I 1 B) ∈ lambdaThree3 o φ :=
  Iff.rfl

/-- Higher-order $G$-instanton condition for an `r`-component curvature $2$-form `F` in an
orthonormal basis of a compact Lie algebra: `∑_a F_a ∧ F_a ∈ Λ⁴_{(2)}(M) ⊕ Λ⁴_{(3)}(M)`. -/
def IsHigherOrderGInstanton {r : ℕ} (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (F : Fin r → SmoothForm I M ℝ 2) : Prop :=
  (∑ a : Fin r, SmoothForm.wedge (F a) (F a)) ∈ lambdaFour2 φ ⊔ lambdaFour3 o φ

theorem isHigherOrderGInstanton_iff_wedge_eq_zero {r : ℕ} {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) (F : Fin r → SmoothForm I M ℝ 2) :
    IsHigherOrderGInstanton o φ F ↔
      ∑ a : Fin r, SmoothForm.wedge (SmoothForm.wedge (F a) (F a)) φ = 0 := by
  rw [IsHigherOrderGInstanton, mem_sup_lambdaFour2_lambdaFour3_iff hφ]
  change (SmoothForm.wedge.flip φ) (∑ a : Fin r, SmoothForm.wedge (F a) (F a)) = 0 ↔ _
  rw [map_sum]
  rfl

/-- Self-dual $G$-instanton condition in orthonormal Lie-algebra components: every component lies
in `Λ²_{(1)}(M)`. -/
def IsSelfDualGInstanton {r : ℕ} (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (F : Fin r → SmoothForm I M ℝ 2) : Prop :=
  ∀ a : Fin r, F a ∈ lambdaTwo1 o φ

/-- Anti-self-dual $G$-instanton condition in orthonormal Lie-algebra components: every component
lies in `Λ²_{(2)}(M)`. -/
def IsAntiSelfDualGInstanton {r : ℕ} (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (F : Fin r → SmoothForm I M ℝ 2) : Prop :=
  ∀ a : Fin r, F a ∈ lambdaTwo2 o φ

@[simp]
theorem isHigherOrderGInstanton_fin_one_iff (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (F : SmoothForm I M ℝ 2) :
    IsHigherOrderGInstanton o φ (fun _ : Fin 1 ↦ F) ↔ IsHigherOrderInstanton o φ F := by
  simp [IsHigherOrderGInstanton, IsHigherOrderInstanton]

@[simp]
theorem isSelfDualGInstanton_fin_one_iff (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (F : SmoothForm I M ℝ 2) :
    IsSelfDualGInstanton o φ (fun _ : Fin 1 ↦ F) ↔ IsSelfDualInstanton o φ F := by
  simp [IsSelfDualGInstanton, IsSelfDualInstanton]

@[simp]
theorem isAntiSelfDualGInstanton_fin_one_iff (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (F : SmoothForm I M ℝ 2) :
    IsAntiSelfDualGInstanton o φ (fun _ : Fin 1 ↦ F) ↔ IsAntiSelfDualInstanton o φ F := by
  simp [IsAntiSelfDualGInstanton, IsAntiSelfDualInstanton]

/-- Top-form squared norm `|α|_{g_φ} = α ∧ ⋆α` of a smooth `k`-form (`k ≤ 7`) on `(M, o)`. -/
def normSqForm (o : Manifold.Orientation I M (Fin 7)) {k : ℕ} (α : SmoothForm I M ℝ k)
    (hk : k + (7 - k) = 7 := by norm_num) : SmoothForm I M ℝ 7 :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hk
    (SmoothForm.wedge α (SmoothForm.hodgeStar o hk α))

theorem normSqForm_def (o : Manifold.Orientation I M (Fin 7)) {k : ℕ} (α : SmoothForm I M ℝ k)
    (hk : k + (7 - k) = 7) :
    normSqForm o α hk =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hk
        (SmoothForm.wedge α (SmoothForm.hodgeStar o hk α)) :=
  normSqForm.eq_def o α hk

/-- Top-form squared norm `∑_a F_a ∧ ⋆F_a` of an `r`-component Lie-algebra-valued $2$-form. -/
def normSqFormG {r : ℕ} (o : Manifold.Orientation I M (Fin 7))
    (F : Fin r → SmoothForm I M ℝ 2) : SmoothForm I M ℝ 7 :=
  ∑ a : Fin r, normSqForm o (F a)

/-- Top-form squared norm `∑_a (F_a ∧ φ) ∧ ⋆(F_a ∧ φ)` of `F ∧ φ`. -/
def normSqFormGWedge {r : ℕ} (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (F : Fin r → SmoothForm I M ℝ 2) : SmoothForm I M ℝ 7 :=
  ∑ a : Fin r, normSqForm o (SmoothForm.wedge (F a) φ)

@[simp]
theorem normSqFormG_fin_one (o : Manifold.Orientation I M (Fin 7)) (F : SmoothForm I M ℝ 2) :
    normSqFormG o (fun _ : Fin 1 ↦ F) = normSqForm o F := by
  simp [normSqFormG]

@[simp]
theorem normSqFormGWedge_fin_one (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (F : SmoothForm I M ℝ 2) :
    normSqFormGWedge o φ (fun _ : Fin 1 ↦ F) = normSqForm o (SmoothForm.wedge F φ) := by
  simp [normSqFormGWedge]

/-- Definiteness of `normSqFormG`: `∑_a F_a ∧ ⋆F_a = 0 ↔ F = 0` for real/compact Lie-algebra
components. -/
theorem normSqFormG_eq_zero_iff {r : ℕ} (o : Manifold.Orientation I M (Fin 7))
    (F : Fin r → SmoothForm I M ℝ 2) :
    normSqFormG o F = 0 ↔ F = 0 := by
  constructor
  · intro h
    funext a; apply Subtype.ext; funext x
    let hfr := o.fact_finrank_tangentSpace x
    have : FiniteDimensional ℝ (TangentSpace I x) :=
      FiniteDimensional.of_finrank_pos (by rw [hfr.out]; norm_num)
    let b : OrthonormalBasis (Fin 7) ℝ (TangentSpace I x) :=
      ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
        (finCongr hfr.out)).adjustToOrientation (o.orientationAt x)
    have hb : b.toBasis.orientation = o.orientationAt x :=
      OrthonormalBasis.orientation_adjustToOrientation _ _
    have hvol : riemannianVolumeForm o x b = 1 :=
      riemannianVolumeForm_apply_orthonormal o x b hb
    have hx := congrArg (fun η : SmoothForm I M ℝ 7 ↦ η.1 x b) h
    have hsum : (normSqFormG o F).1 x b =
        ∑ i : Fin r, alternatingFormInner (TangentSpace I x) 2 ((F i).1 x) ((F i).1 x) := by
      rw [normSqFormG]
      have hcoe : (∑ i : Fin r, normSqForm o (F i)).1 x b =
          ∑ i : Fin r, (normSqForm o (F i)).1 x b := by
        rw [Submodule.coe_sum, Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
      rw [hcoe]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := congrArg (fun η : RoughForm I M ℝ 7 ↦ η x b)
        (SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o
          (by norm_num : 2 + 5 = 7) (F i) (F i)).symm
      rw [normSqForm_def, hi]
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hvol, mul_one]
    rw [hsum] at hx
    change (∑ i : Fin r, alternatingFormInner (TangentSpace I x) 2 ((F i).1 x) ((F i).1 x)) = 0
      at hx
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      alternatingFormInner_self_nonneg ((F i).1 x)).1 hx a (Finset.mem_univ a)
    exact alternatingFormInner_self_eq_zero.1 hall
  · rintro rfl
    simp [normSqFormG, normSqForm]

/-- Definiteness of `normSqForm` on $2$-forms: `F ∧ ⋆F = 0 ↔ F = 0`. -/
@[simp]
theorem normSqForm_two_eq_zero_iff (o : Manifold.Orientation I M (Fin 7))
    (F : SmoothForm I M ℝ 2) :
    normSqForm o F = 0 ↔ F = 0 := by
  rw [← normSqFormG_fin_one, normSqFormG_eq_zero_iff]
  exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩

private lemma wedge_hodgeStar_two_comm (o : Manifold.Orientation I M (Fin 7))
    (α β : SmoothForm I M ℝ 2) :
    SmoothForm.wedge α (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) β) =
      SmoothForm.wedge β (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) α) := by
  apply Subtype.ext
  have h1 := (SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o
    (by norm_num : 2 + 5 = 7) α β).symm
  have h2 := (SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o
    (by norm_num : 2 + 5 = 7) β α).symm
  change (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (by norm_num : 2 + 5 = 7) (SmoothForm.wedge α (SmoothForm.hodgeStar o _ β)) :
      RoughForm I M ℝ 7) =
    (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q)
      (by norm_num : 2 + 5 = 7) (SmoothForm.wedge β (SmoothForm.hodgeStar o _ α)) :
      RoughForm I M ℝ 7)
  rw [h1, h2]
  funext x
  rw [alternatingFormInner_comm]

private lemma wedge_phi_eq_of_mem_lambdaTwo1 {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} {β : SmoothForm I M ℝ 2} (hβ : β ∈ lambdaTwo1 o φ) :
    SmoothForm.wedge β φ =
      (-2 : ℝ) • SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) β := by
  have heig := (mem_lambdaTwo1_iff o φ β).1 hβ
  rw [wedgeStarTwo_apply] at heig
  have hst := congrArg (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7)) heig
  rw [SmoothForm.hodgeStar_hodgeStar o (by norm_num : 5 + 2 = 7) (by norm_num : 2 + 5 = 7),
    show (-1 : ℝ) ^ (5 * 2) = 1 by norm_num, one_smul, map_smul] at hst
  have hcomm : SmoothForm.wedge β φ = SmoothForm.wedge φ β := by
    apply Subtype.ext; funext x; ext v
    have hc := SmoothForm.wedge_comm β φ x v
    simpa [show (-1 : ℝ) ^ (2 * 3) = 1 by norm_num] using hc
  rw [hcomm, hst]

private lemma wedge_phi_eq_of_mem_lambdaTwo2 {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} {β : SmoothForm I M ℝ 2} (hβ : β ∈ lambdaTwo2 o φ) :
    SmoothForm.wedge β φ = SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) β := by
  have heig := (mem_lambdaTwo2_iff o φ β).1 hβ
  rw [wedgeStarTwo_apply] at heig
  have hst := congrArg (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7)) heig
  rw [SmoothForm.hodgeStar_hodgeStar o (by norm_num : 5 + 2 = 7) (by norm_num : 2 + 5 = 7),
    show (-1 : ℝ) ^ (5 * 2) = 1 by norm_num, one_smul] at hst
  have hcomm : SmoothForm.wedge β φ = SmoothForm.wedge φ β := by
    apply Subtype.ext; funext x; ext v
    have hc := SmoothForm.wedge_comm β φ x v
    simpa [show (-1 : ℝ) ^ (2 * 3) = 1 by norm_num] using hc
  rw [hcomm, hst]

private lemma wedge_hodgeStar_eq_zero_of_lambdaTwo1_lambdaTwo2
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    {β₁ β₂ : SmoothForm I M ℝ 2} (h₁ : β₁ ∈ lambdaTwo1 o φ) (h₂ : β₂ ∈ lambdaTwo2 o φ) :
    SmoothForm.wedge β₁ (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) β₂) = 0 := by
  have h12 : SmoothForm.wedge (SmoothForm.wedge β₁ β₂) φ =
      SmoothForm.wedge β₁ (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) β₂) := by
    apply Subtype.ext; funext x; ext v
    rw [SmoothForm.wedge_assoc_apply, wedge_phi_eq_of_mem_lambdaTwo2 h₂]
    rfl
  have h21 : SmoothForm.wedge (SmoothForm.wedge β₂ β₁) φ =
      (-2 : ℝ) • SmoothForm.wedge β₁ (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) β₂) := by
    have hassoc : SmoothForm.wedge (SmoothForm.wedge β₂ β₁) φ =
        SmoothForm.wedge β₂ (SmoothForm.wedge β₁ φ) := by
      apply Subtype.ext; funext x; ext v
      exact SmoothForm.wedge_assoc_apply β₂ β₁ φ x v
    rw [hassoc, wedge_phi_eq_of_mem_lambdaTwo1 h₁, map_smul, wedge_hodgeStar_two_comm]
  have hcomm : SmoothForm.wedge β₁ β₂ = SmoothForm.wedge β₂ β₁ := by
    apply Subtype.ext; funext x; ext v
    have hc := SmoothForm.wedge_comm β₁ β₂ x v
    simpa [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num] using hc
  rw [hcomm] at h12
  have heq := h12.symm.trans h21
  apply Subtype.ext; funext x; ext v
  have hv := congrArg (fun η : SmoothForm I M ℝ 7 ↦ η.1 x v) heq
  change (SmoothForm.wedge β₁ (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) β₂)).1 x v =
    (-2 : ℝ) * (SmoothForm.wedge β₁ (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) β₂)).1 x v
    at hv
  change _ = 0
  linarith

/-- Decomposition formulas for `(F ∧ F) ∧ φ`, `|F|_{g_φ}`, and `|F ∧ φ|_{g_φ}` in terms of
`F_{(1)} = projTwo1 o φ F` and `F_{(2)} = projTwo2 o φ F`. -/
theorem normSqForm_proj_identities {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) (F : SmoothForm I M ℝ 2) :
    SmoothForm.wedge (SmoothForm.wedge F F) φ =
        (-2 : ℝ) • normSqForm o (projTwo1 o φ F) + normSqForm o (projTwo2 o φ F) ∧
      normSqForm o F = normSqForm o (projTwo1 o φ F) + normSqForm o (projTwo2 o φ F) ∧
      normSqForm o (SmoothForm.wedge F φ) =
        (4 : ℝ) • normSqForm o (projTwo1 o φ F) + normSqForm o (projTwo2 o φ F) := by
  set F₁ := projTwo1 o φ F
  set F₂ := projTwo2 o φ F
  have h₁ : F₁ ∈ lambdaTwo1 o φ := projTwo1_mem hφ F
  have h₂ : F₂ ∈ lambdaTwo2 o φ := projTwo2_mem hφ F
  have hsum : F = F₁ + F₂ := (projTwo1_add_projTwo2 o φ F).symm
  have horth12 := wedge_hodgeStar_eq_zero_of_lambdaTwo1_lambdaTwo2 h₁ h₂
  have horth21 : SmoothForm.wedge F₂ (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F₁) = 0 := by
    rw [wedge_hodgeStar_two_comm]; exact horth12
  have hassoc (A B : SmoothForm I M ℝ 2) :
      SmoothForm.wedge (SmoothForm.wedge A B) φ = SmoothForm.wedge A (SmoothForm.wedge B φ) := by
    apply Subtype.ext; funext x; ext v
    exact SmoothForm.wedge_assoc_apply A B φ x v
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [hsum]
    simp only [map_add, LinearMap.add_apply, hassoc, wedge_phi_eq_of_mem_lambdaTwo1 h₁,
      wedge_phi_eq_of_mem_lambdaTwo2 h₂, map_smul, horth12, horth21, smul_zero, add_zero, zero_add]
    rfl
  · change SmoothForm.wedge F (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F) =
      SmoothForm.wedge F₁ (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F₁) +
      SmoothForm.wedge F₂ (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F₂)
    conv_lhs => rw [hsum]
    simp only [map_add, LinearMap.add_apply, horth12, horth21, add_zero, zero_add]
  · change SmoothForm.wedge (SmoothForm.wedge F φ)
        (SmoothForm.hodgeStar o (by norm_num : 5 + 2 = 7) (SmoothForm.wedge F φ)) =
      (4 : ℝ) • SmoothForm.wedge F₁ (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F₁) +
      SmoothForm.wedge F₂ (SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F₂)
    have hwF : SmoothForm.wedge F φ =
        (-2 : ℝ) • SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F₁ +
        SmoothForm.hodgeStar o (by norm_num : 2 + 5 = 7) F₂ := by
      conv_lhs => rw [hsum]
      rw [map_add, LinearMap.add_apply, wedge_phi_eq_of_mem_lambdaTwo1 h₁,
        wedge_phi_eq_of_mem_lambdaTwo2 h₂]
    have hstarF : SmoothForm.hodgeStar o (by norm_num : 5 + 2 = 7) (SmoothForm.wedge F φ) =
        (-2 : ℝ) • F₁ + F₂ := by
      rw [hwF, map_add, map_smul,
        SmoothForm.hodgeStar_hodgeStar o (by norm_num : 2 + 5 = 7) (by norm_num : 5 + 2 = 7),
        SmoothForm.hodgeStar_hodgeStar o (by norm_num : 2 + 5 = 7) (by norm_num : 5 + 2 = 7),
        show (-1 : ℝ) ^ (2 * 5) = 1 by norm_num, one_smul, one_smul]
    have hcomm52 (η : SmoothForm I M ℝ 5) (β : SmoothForm I M ℝ 2) :
        SmoothForm.wedge η β = SmoothForm.wedge β η := by
      apply Subtype.ext; funext x; ext v
      have hc := SmoothForm.wedge_comm η β x v
      simpa [show (-1 : ℝ) ^ (5 * 2) = 1 by norm_num] using hc
    rw [hstarF, hwF]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hcomm52,
      horth12, horth21, smul_zero, add_zero, zero_add]
    module

/-- Universal $G_2$ $2$-form identity `|F ∧ φ|_{g_φ} - 2 |F|_{g_φ} = - ((F ∧ F) ∧ φ)`. -/
theorem normSqForm_wedge_sub_two_smul {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) (F : SmoothForm I M ℝ 2) :
    normSqForm o (SmoothForm.wedge F φ) - (2 : ℝ) • normSqForm o F =
      -SmoothForm.wedge (SmoothForm.wedge F F) φ := by
  obtain ⟨h1, h2, h3⟩ := normSqForm_proj_identities hφ F
  rw [h1, h2, h3]
  module

/-- Projection characterization of a higher-order $U(1)$-instanton:
`IsHigherOrderInstanton o φ F ↔ 2 |F_{(1)}|_{g_φ} = |F_{(2)}|_{g_φ}`. -/
theorem isHigherOrderInstanton_iff_proj_normSq {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) (F : SmoothForm I M ℝ 2) :
    IsHigherOrderInstanton o φ F ↔
      (2 : ℝ) • normSqForm o (projTwo1 o φ F) = normSqForm o (projTwo2 o φ F) := by
  rw [isHigherOrderInstanton_iff_wedge_eq_zero hφ, (normSqForm_proj_identities hφ F).1,
    show (-2 : ℝ) = -(2 : ℝ) by norm_num, neg_smul, neg_add_eq_zero, eq_comm]

/-- **Norm Theorem for higher-order $G$-instantons**:
`IsHigherOrderGInstanton o φ F ↔ 2 |F|_{g_φ} = |F ∧ φ|_{g_φ}`. -/
theorem isHigherOrderGInstanton_iff_normSq {r : ℕ} {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) (F : Fin r → SmoothForm I M ℝ 2) :
    IsHigherOrderGInstanton o φ F ↔ (2 : ℝ) • normSqFormG o F = normSqFormGWedge o φ F := by
  rw [isHigherOrderGInstanton_iff_wedge_eq_zero hφ, normSqFormG, normSqFormGWedge]
  have hdiff : ∑ a : Fin r, normSqForm o (SmoothForm.wedge (F a) φ) -
      (2 : ℝ) • ∑ a : Fin r, normSqForm o (F a) =
      -∑ a : Fin r, SmoothForm.wedge (SmoothForm.wedge (F a) (F a)) φ := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ normSqForm_wedge_sub_two_smul hφ (F a)
  constructor
  · intro h0
    rw [h0, neg_zero] at hdiff
    exact (sub_eq_zero.1 hdiff).symm
  · intro heq
    have hz : ∑ a : Fin r, normSqForm o (SmoothForm.wedge (F a) φ) -
        (2 : ℝ) • ∑ a : Fin r, normSqForm o (F a) = 0 := sub_eq_zero.2 heq.symm
    rw [hdiff, neg_eq_zero] at hz
    exact hz

/-- **Norm Theorem for higher-order $U(1)$-instantons**:
`IsHigherOrderInstanton o φ F ↔ 2 |F|_{g_φ} = |F ∧ φ|_{g_φ}`. -/
theorem isHigherOrderInstanton_iff_normSq {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) (F : SmoothForm I M ℝ 2) :
    IsHigherOrderInstanton o φ F ↔
      (2 : ℝ) • normSqForm o F = normSqForm o (SmoothForm.wedge F φ) := by
  rw [← isHigherOrderGInstanton_fin_one_iff, isHigherOrderGInstanton_iff_normSq hφ,
    normSqFormG_fin_one, normSqFormGWedge_fin_one]

/-- **Four-way vanishing equivalence for higher-order $G$-instantons** on compact semisimple or
$U(1)$ Lie groups: if `F` is a higher-order $G$-instanton, then self-duality, anti-self-duality,
flatness (`F = 0`), and `F ∧ φ = 0` are all equivalent. -/
theorem corollary_mk_gInstanton_tfae {r : ℕ} {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) {F : Fin r → SmoothForm I M ℝ 2}
    (hinst : IsHigherOrderGInstanton o φ F) :
    [IsSelfDualGInstanton o φ F,
     IsAntiSelfDualGInstanton o φ F,
     F = 0,
     ∀ a : Fin r, SmoothForm.wedge (F a) φ = 0].TFAE := by
  have hnorm := (isHigherOrderGInstanton_iff_normSq hφ F).1 hinst
  tfae_have 1 → 3 := fun hsd ↦ by
    have hproj2 (a : Fin r) : projTwo2 o φ (F a) = 0 := by
      rw [projTwo2_apply, (mem_lambdaTwo1_iff o φ (F a)).1 (hsd a)]; module
    have heq : (2 : ℝ) • normSqFormG o F = (4 : ℝ) • normSqFormG o F := by
      rw [hnorm, normSqFormGWedge, normSqFormG, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [(normSqForm_proj_identities hφ (F a)).2.2, (normSqForm_proj_identities hφ (F a)).2.1,
        hproj2 a]
      simp [normSqForm]
    have hz : normSqFormG o F = 0 := by
      apply Subtype.ext; funext x; ext v
      have hv := congrArg (fun η : SmoothForm I M ℝ 7 ↦ η.1 x v) heq
      change (2 : ℝ) * (normSqFormG o F).1 x v = (4 : ℝ) * (normSqFormG o F).1 x v at hv
      change _ = 0; linarith
    exact (normSqFormG_eq_zero_iff o F).1 hz
  tfae_have 2 → 3 := fun hasd ↦ by
    have hproj1 (a : Fin r) : projTwo1 o φ (F a) = 0 := by
      rw [projTwo1_apply, (mem_lambdaTwo2_iff o φ (F a)).1 (hasd a)]; module
    have heq : (2 : ℝ) • normSqFormG o F = normSqFormG o F := by
      rw [hnorm, normSqFormGWedge, normSqFormG]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [(normSqForm_proj_identities hφ (F a)).2.2, (normSqForm_proj_identities hφ (F a)).2.1,
        hproj1 a]
      simp [normSqForm]
    have hz : normSqFormG o F = 0 := by
      apply Subtype.ext; funext x; ext v
      have hv := congrArg (fun η : SmoothForm I M ℝ 7 ↦ η.1 x v) heq
      change (2 : ℝ) * (normSqFormG o F).1 x v = (normSqFormG o F).1 x v at hv
      change _ = 0; linarith
    exact (normSqFormG_eq_zero_iff o F).1 hz
  tfae_have 3 → 1 := by rintro rfl a; exact (lambdaTwo1 o φ).zero_mem
  tfae_have 3 → 2 := by rintro rfl a; exact (lambdaTwo2 o φ).zero_mem
  tfae_have 3 → 4 := by rintro rfl a; simp
  tfae_have 4 → 3 := fun hw ↦ by
    have hw0 : normSqFormGWedge o φ F = 0 := by
      simp [normSqFormGWedge, hw, normSqForm]
    rw [hw0] at hnorm
    have hz : normSqFormG o F = 0 := (smul_eq_zero.1 hnorm).resolve_left (by norm_num)
    exact (normSqFormG_eq_zero_iff o F).1 hz
  tfae_finish

/-- **Four-way vanishing equivalence for higher-order $U(1)$-instantons** (`F : Ω²(M)`):
if `F` is a higher-order $U(1)$-instanton, then self-duality, anti-self-duality, flatness (`F = 0`),
and `F ∧ φ = 0` are all equivalent. -/
theorem corollary_mk_tfae {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsG2Structure o φ) {F : SmoothForm I M ℝ 2} (hinst : IsHigherOrderInstanton o φ F) :
    [IsSelfDualInstanton o φ F,
     IsAntiSelfDualInstanton o φ F,
     F = 0,
     SmoothForm.wedge F φ = 0].TFAE := by
  have ht := corollary_mk_gInstanton_tfae hφ
    ((isHigherOrderGInstanton_fin_one_iff o φ F).2 hinst)
  have h13 : IsSelfDualGInstanton o φ (fun _ : Fin 1 ↦ F) ↔ (fun _ : Fin 1 ↦ F) = 0 :=
    ht.out 1 3
  have h23 : IsAntiSelfDualGInstanton o φ (fun _ : Fin 1 ↦ F) ↔ (fun _ : Fin 1 ↦ F) = 0 :=
    ht.out 2 3
  have h43 : (∀ _ : Fin 1, SmoothForm.wedge F φ = 0) ↔ (fun _ : Fin 1 ↦ F) = 0 :=
    ht.out 4 3
  have heq3 : (fun _ : Fin 1 ↦ F) = 0 ↔ F = 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  have heq4 : (∀ _ : Fin 1, SmoothForm.wedge F φ = 0) ↔ SmoothForm.wedge F φ = 0 :=
    ⟨fun h ↦ h 0, fun h _ ↦ h⟩
  tfae_have 1 ↔ 3 := by rwa [isSelfDualGInstanton_fin_one_iff, heq3] at h13
  tfae_have 2 ↔ 3 := by rwa [isAntiSelfDualGInstanton_fin_one_iff, heq3] at h23
  tfae_have 4 ↔ 3 := by rwa [heq4, heq3] at h43
  tfae_finish

/-- Connection-form specialization of `corollary_mk_tfae` for `B : Ω¹(M)` with curvature
`F_B = dB`. -/
theorem corollary_mk_connection_tfae {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) {B : SmoothForm I M ℝ 1}
    (hinst : IsHigherOrderInstanton o φ (mextDerivₗ I 1 B)) :
    [IsSelfDualInstanton o φ (mextDerivₗ I 1 B),
     IsAntiSelfDualInstanton o φ (mextDerivₗ I 1 B),
     mextDerivₗ I 1 B = 0,
     SmoothForm.wedge (mextDerivₗ I 1 B) φ = 0].TFAE :=
  corollary_mk_tfae hφ hinst

end DefinitionsAndNormTheorem

/-! ### Formal pre-symplectic $2$-form `Ω` and gauge invariance on closed $G_2$-manifolds -/

section PreSymplecticForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Matrix wedge product `(A ∧ B)_{ij} = ∑_m A_{im} ∧ B_{mj}` on `Matrix (Fin n) (Fin n)`-valued
smooth forms. -/
def matWedge {n k l : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    Matrix (Fin n) (Fin n) (SmoothForm I M ℝ (k + l)) :=
  fun i j ↦ ∑ m : Fin n, SmoothForm.wedge (A i m) (B m j)

/-- Right wedge product of a matrix-valued `k`-form with a scalar `l`-form. -/
def matWedgeScalar {n k l : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (η : SmoothForm I M ℝ l) : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ (k + l)) :=
  fun i j ↦ SmoothForm.wedge (A i j) η

/-- Componentwise exterior derivative `d_M` on `Matrix (Fin n) (Fin n)`-valued smooth forms. -/
def matExtDeriv {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    Matrix (Fin n) (Fin n) (SmoothForm I M ℝ (k + 1)) :=
  fun i j ↦ mextDerivₗ I k (A i j)

/-- Non-abelian curvature `F_B = d_M B + B ∧ B` of a matrix-valued connection $1$-form `B`. -/
def matCurvature {n : ℕ} (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2) :=
  matExtDeriv 1 B + matWedge B B

/-- Covariant exterior derivative `D_B θ = d_M θ + B ∧ θ - θ ∧ B` on matrix-valued $0$-forms. -/
def matCovDerivZero {n : ℕ} (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
    (θ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0)) :
    Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1) :=
  matExtDeriv 0 θ + matWedge B θ - matWedge θ B

/-- Covariant exterior derivative `D_B a = d_M a + B ∧ a + a ∧ B` on matrix-valued $1$-forms. -/
def matCovDerivOne {n : ℕ} (B a : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2) :=
  matExtDeriv 1 a + matWedge B a + matWedge a B

/-- Formal tangent equation `D_B a ∧ F_B ∧ φ + F_B ∧ D_B a ∧ φ = 0` to the higher-order
instanton space at `B`. -/
def IsInstantonTangent {n : ℕ} (φ : SmoothForm I M ℝ 3)
    (B a : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) : Prop :=
  matWedgeScalar
    (matWedge (matCovDerivOne B a) (matCurvature B) +
      matWedge (matCurvature B) (matCovDerivOne B a)) φ = 0

/-- Infinitesimal gauge vector field `V|_B = D_B θ` generated by a matrix-valued $0$-form `θ`. -/
def gaugeVectorField {n : ℕ} (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
    (θ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0)) :
    Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1) :=
  matCovDerivZero B θ

/-- Formal pre-symplectic $2$-form `Ω|_B(a₁, a₂) = ∫_M Tr(F_B ∧ (a₁ ∧ a₂ - a₂ ∧ a₁)) ∧ φ`. -/
def preSymplecticForm [FiniteDimensional ℝ E] {n : ℕ} (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (B a₁ a₂ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) : ℝ :=
  integralTopForm o
    (SmoothForm.wedge
      (Matrix.trace (matWedge (matCurvature B) (matWedge a₁ a₂ - matWedge a₂ a₁))) φ).1

/-- Formal exterior derivative `(dΩ)|_B(a₁, a₂, a₃)` on the affine space of connections, defined
via directional derivatives along constant tangent vectors `a₁, a₂, a₃`. -/
def preSymplecticExtDeriv [FiniteDimensional ℝ E] {n : ℕ} (o : Manifold.Orientation I M (Fin 7))
    (φ : SmoothForm I M ℝ 3) (B a₁ a₂ a₃ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) : ℝ :=
  deriv (fun t : ℝ ↦ preSymplecticForm o φ (B + t • a₁) a₂ a₃) 0 -
    deriv (fun t : ℝ ↦ preSymplecticForm o φ (B + t • a₂) a₁ a₃) 0 +
    deriv (fun t : ℝ ↦ preSymplecticForm o φ (B + t • a₃) a₁ a₂) 0

private lemma matWedge_add_left {n k l : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matWedge (A₁ + A₂) B = matWedge A₁ B + matWedge A₂ B := by
  funext i j; simp [matWedge, Finset.sum_add_distrib]

private lemma matWedge_add_right {n k l : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B₁ B₂ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matWedge A (B₁ + B₂) = matWedge A B₁ + matWedge A B₂ := by
  funext i j; simp [matWedge, Finset.sum_add_distrib]

private lemma matWedge_sub_left {n k l : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matWedge (A₁ - A₂) B = matWedge A₁ B - matWedge A₂ B := by
  funext i j; simp [matWedge, Finset.sum_sub_distrib]

private lemma matWedge_sub_right {n k l : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B₁ B₂ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matWedge A (B₁ - B₂) = matWedge A B₁ - matWedge A B₂ := by
  funext i j; simp [matWedge, Finset.sum_sub_distrib]

private lemma matWedge_smul_left {n k l : ℕ} (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matWedge (c • A) B = c • matWedge A B := by
  funext i j; simp [matWedge, Finset.smul_sum]

private lemma matWedge_smul_right {n k l : ℕ} (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l)) :
    matWedge A (c • B) = c • matWedge A B := by
  funext i j; simp [matWedge, Finset.smul_sum]

private lemma matWedge_assoc_apply {n k l m : ℕ}
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ l))
    (C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ m))
    (i j : Fin n) (x : M) (v : Fin (k + l + m) → TangentSpace I x) :
    (matWedge (matWedge A B) C i j).1 x v =
      (matWedge A (matWedge B C) i j).1 x (v ∘ Fin.cast (Nat.add_assoc k l m).symm) := by
  simp only [matWedge, map_sum, LinearMap.sum_apply, Finset.sum_apply, Submodule.coe_sum,
    ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    SmoothForm.wedge_assoc_apply (A i p) (B p q) (C q j) x v

private lemma matWedge_assoc_111 {n : ℕ} (A B C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    matWedge (matWedge A B) C = matWedge A (matWedge B C) := by
  funext i j; apply Subtype.ext; funext x; ext v; exact matWedge_assoc_apply A B C i j x v

private lemma matWedge_assoc_211 {n : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2))
    (B C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    matWedge (matWedge A B) C = matWedge A (matWedge B C) := by
  funext i j; apply Subtype.ext; funext x; ext v; exact matWedge_assoc_apply A B C i j x v

private lemma matWedge_assoc_121 {n : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2))
    (C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    matWedge (matWedge A B) C = matWedge A (matWedge B C) := by
  funext i j; apply Subtype.ext; funext x; ext v; exact matWedge_assoc_apply A B C i j x v

private lemma matWedge_assoc_112 {n : ℕ} (A B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
    (C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2)) :
    matWedge (matWedge A B) C = matWedge A (matWedge B C) := by
  funext i j; apply Subtype.ext; funext x; ext v; exact matWedge_assoc_apply A B C i j x v

private lemma matWedge_assoc_101 {n : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
    (C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    matWedge (matWedge A B) C = matWedge A (matWedge B C) := by
  funext i j; apply Subtype.ext; funext x; ext v; exact matWedge_assoc_apply A B C i j x v

private lemma matWedge_assoc_110 {n : ℕ} (A B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
    (C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0)) :
    matWedge (matWedge A B) C = matWedge A (matWedge B C) := by
  funext i j; apply Subtype.ext; funext x; ext v; exact matWedge_assoc_apply A B C i j x v

private lemma matWedge_assoc_011 {n : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
    (B C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    matWedge (matWedge A B) C = matWedge A (matWedge B C) := by
  funext i j; apply Subtype.ext; funext x; ext v; exact matWedge_assoc_apply A B C i j x v

private lemma matWedge_assoc_220 {n : ℕ} (A B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2))
    (C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0)) :
    matWedge (matWedge A B) C = matWedge A (matWedge B C) := by
  funext i j; apply Subtype.ext; funext x; ext v; exact matWedge_assoc_apply A B C i j x v

private lemma matWedge_assoc_022 {n : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
    (B C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2)) :
    matWedge (matWedge A B) C = matWedge A (matWedge B C) := by
  funext i j; apply Subtype.ext; funext x; ext v; exact matWedge_assoc_apply A B C i j x v

private lemma trace_matWedge_1_3 {n : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
    (C : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 3)) :
    Matrix.trace (matWedge A C) = -Matrix.trace (matWedge C A) := by
  apply Subtype.ext; funext x; ext v
  simp only [Matrix.trace, Matrix.diag, matWedge, Submodule.coe_neg, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [show (-1 : ℝ) ^ (1 * 3) = -1 by norm_num, neg_smul] using
    SmoothForm.wedge_comm (A i j) (C j i) x v

private lemma trace_matWedge_2_2 {n : ℕ} (A B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2)) :
    Matrix.trace (matWedge A B) = Matrix.trace (matWedge B A) := by
  apply Subtype.ext; funext x; ext v
  simp only [Matrix.trace, Matrix.diag, matWedge, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num] using SmoothForm.wedge_comm (A i j) (B j i) x v

private lemma trace_matWedge_4_0 {n : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 4))
    (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0)) :
    Matrix.trace (matWedge A B) = Matrix.trace (matWedge B A) := by
  apply Subtype.ext; funext x; ext v
  simp only [Matrix.trace, Matrix.diag, matWedge, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    simpa using SmoothForm.wedge_comm (A i j) (B j i) x v

private lemma trace_matExtDeriv {n k : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    Matrix.trace (matExtDeriv k A) = mextDerivₗ I k (Matrix.trace A) := by
  simp [Matrix.trace, Matrix.diag, matExtDeriv]

private lemma matExtDeriv_add {n k : ℕ} (A B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    matExtDeriv k (A + B) = matExtDeriv k A + matExtDeriv k B := by
  funext i j; simp [matExtDeriv]

private lemma matExtDeriv_sub {n k : ℕ} (A B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    matExtDeriv k (A - B) = matExtDeriv k A - matExtDeriv k B := by
  funext i j; simp [matExtDeriv]

private lemma matExtDeriv_smul {n k : ℕ} (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    matExtDeriv k (c • A) = c • matExtDeriv k A := by
  funext i j; simp [matExtDeriv]

private lemma matExtDeriv_matExtDeriv {n k : ℕ} (A : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ k)) :
    matExtDeriv (k + 1) (matExtDeriv k A) = 0 := by
  funext i j; apply Subtype.ext; simp [matExtDeriv]

private lemma matExtDeriv_matWedge_0_1 {n : ℕ} (θ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0))
    (a : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    matExtDeriv 1 (matWedge θ a) =
      matWedge (matExtDeriv 0 θ) a + matWedge θ (matExtDeriv 1 a) := by
  funext i j
  simp only [matExtDeriv, matWedge, map_sum, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simpa using SmoothForm.mextDerivₗ_wedge (θ i m) (a m j)

private lemma matExtDeriv_matWedge_1_0 {n : ℕ} (a : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
    (θ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0)) :
    matExtDeriv 1 (matWedge a θ) =
      matWedge (matExtDeriv 1 a) θ - matWedge a (matExtDeriv 0 θ) := by
  funext i j
  simp only [matExtDeriv, matWedge, map_sum, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simpa [sub_eq_add_neg] using SmoothForm.mextDerivₗ_wedge (a i m) (θ m j)

private lemma matExtDeriv_matWedge_1_1 {n : ℕ}
    (a b : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    matExtDeriv 2 (matWedge a b) =
      matWedge (matExtDeriv 1 a) b - matWedge a (matExtDeriv 1 b) := by
  funext i j
  simp only [matExtDeriv, matWedge, map_sum, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simpa [sub_eq_add_neg] using SmoothForm.mextDerivₗ_wedge (a i m) (b m j)

private lemma matExtDeriv_matWedge_2_1 {n : ℕ} (F : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 2))
    (a : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    matExtDeriv 3 (matWedge F a) =
      matWedge (matExtDeriv 2 F) a + matWedge F (matExtDeriv 1 a) := by
  funext i j
  simp only [matExtDeriv, matWedge, map_sum, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simpa using SmoothForm.mextDerivₗ_wedge (F i m) (a m j)

/-- Non-abelian Bianchi identity `d_M F_B = F_B ∧ B - B ∧ F_B` (i.e. `D_B F_B = 0`). -/
theorem matBianchi {n : ℕ} (B : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    matExtDeriv 2 (matCurvature B) =
      matWedge (matCurvature B) B - matWedge B (matCurvature B) := by
  rw [matCurvature, matExtDeriv_add, matExtDeriv_matExtDeriv, zero_add,
    matExtDeriv_matWedge_1_1, matWedge_add_left, matWedge_add_right, matWedge_assoc_111]
  abel

private lemma mextDeriv_wedge_closed_three {φ : SmoothForm I M ℝ 3}
    (hdφ : mextDerivₗ I 3 φ = 0) (η : SmoothForm I M ℝ 3) :
    mextDerivₗ I 6 (SmoothForm.wedge η φ) = SmoothForm.wedge (mextDerivₗ I 3 η) φ := by
  simpa [hdφ] using SmoothForm.mextDerivₗ_wedge η φ

/-- Skew-symmetry `Ω|_B(a₁, a₂) = -Ω|_B(a₂, a₁)` of the formal pre-symplectic $2$-form. -/
theorem preSymplecticForm_skew [FiniteDimensional ℝ E] {n : ℕ}
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (B a₁ a₂ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    preSymplecticForm o φ B a₁ a₂ = -preSymplecticForm o φ B a₂ a₁ := by
  rw [preSymplecticForm, preSymplecticForm]
  have hneg : matWedge a₁ a₂ - matWedge a₂ a₁ = -(matWedge a₂ a₁ - matWedge a₁ a₂) := by abel
  have hm : matWedge (matCurvature B) (-(matWedge a₂ a₁ - matWedge a₁ a₂)) =
      -matWedge (matCurvature B) (matWedge a₂ a₁ - matWedge a₁ a₂) := by
    rw [← neg_one_smul ℝ (matWedge a₂ a₁ - matWedge a₁ a₂), matWedge_smul_right, neg_one_smul]
  rw [hneg, hm, Matrix.trace_neg, map_neg, LinearMap.neg_apply, Submodule.coe_neg,
    ← neg_one_smul ℝ ((SmoothForm.wedge _ φ).1), integralTopForm_smul]
  simp

private def intTop [FiniteDimensional ℝ E] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 7)) : SmoothForm I M ℝ 7 →ₗ[ℝ] ℝ where
  toFun η := integralTopForm o η.1
  map_add' η₁ η₂ :=
    integralTopForm_add_of_compactSpace o (η₁.isSmoothForm.of_le (by simp))
      (η₂.isSmoothForm.of_le (by simp))
  map_smul' c η := by
    rw [Submodule.coe_smul, integralTopForm_smul, RingHom.id_apply, smul_eq_mul]

private lemma deriv_preSymplecticForm_at_zero [FiniteDimensional ℝ E] [CompactSpace M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin 7)) (φ : SmoothForm I M ℝ 3)
    (B a₁ a₂ a₃ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    deriv (fun t : ℝ ↦ preSymplecticForm o φ (B + t • a₁) a₂ a₃) 0 =
      integralTopForm o
        (SmoothForm.wedge
          (Matrix.trace (matWedge (matCovDerivOne B a₁) (matWedge a₂ a₃ - matWedge a₃ a₂)))
          φ).1 := by
  let S := matWedge a₂ a₃ - matWedge a₃ a₂
  let ω₀ := SmoothForm.wedge (Matrix.trace (matWedge (matCurvature B) S)) φ
  let ω₁ := SmoothForm.wedge (Matrix.trace (matWedge (matCovDerivOne B a₁) S)) φ
  let ω₂ := SmoothForm.wedge (Matrix.trace (matWedge (matWedge a₁ a₁) S)) φ
  have hcurv (t : ℝ) :
      matCurvature (B + t • a₁) =
        matCurvature B + t • matCovDerivOne B a₁ + (t * t) • matWedge a₁ a₁ := by
    rw [matCurvature, matExtDeriv_add, matExtDeriv_smul, matWedge_add_left, matWedge_add_right,
      matWedge_add_right, matWedge_smul_left, matWedge_smul_right, matWedge_smul_left,
      matWedge_smul_right, smul_smul, matCurvature, matCovDerivOne, smul_add, smul_add]
    abel
  have hquad (t : ℝ) :
      preSymplecticForm o φ (B + t • a₁) a₂ a₃ =
        intTop o ω₀ + t * intTop o ω₁ + (t * t) * intTop o ω₂ := by
    change intTop o (SmoothForm.wedge (Matrix.trace (matWedge (matCurvature (B + t • a₁)) S)) φ) =
      _
    rw [hcurv t, matWedge_add_left, matWedge_add_left, matWedge_smul_left, matWedge_smul_left,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ω₀, ω₁,
      ω₂]
  have h0 : HasDerivAt (fun _ : ℝ ↦ intTop o ω₀) 0 0 := hasDerivAt_const 0 (intTop o ω₀)
  have h1 : HasDerivAt (fun t : ℝ ↦ t * intTop o ω₁) (1 * intTop o ω₁) 0 :=
    (hasDerivAt_id' (0 : ℝ)).mul_const (intTop o ω₁)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t * t) * intTop o ω₂)
      ((1 * 0 + 0 * 1) * intTop o ω₂) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))).mul_const (intTop o ω₂)
  have hd : HasDerivAt (fun t : ℝ ↦ intTop o ω₀ + t * intTop o ω₁ + (t * t) * intTop o ω₂)
      (0 + 1 * intTop o ω₁ + (1 * 0 + 0 * 1) * intTop o ω₂) 0 := (h0.add h1).add h2
  rw [funext hquad, hd.deriv]
  simp [intTop, ω₁, S]

private lemma trace_B_left {n : ℕ} (B x y z : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    Matrix.trace (matWedge (matWedge B x) (matWedge y z)) =
      -Matrix.trace (matWedge (matWedge x (matWedge y z)) B) := by
  rw [matWedge_assoc_112, trace_matWedge_1_3, matWedge_assoc_121]

private lemma trace_B_mid {n : ℕ} (B x y z : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    Matrix.trace (matWedge (matWedge x B) (matWedge y z)) =
      Matrix.trace (matWedge (matWedge y (matWedge z x)) B) := by
  rw [matWedge_assoc_112, trace_matWedge_1_3, matWedge_assoc_121, trace_matWedge_1_3, neg_neg,
    matWedge_assoc_111]

/-- Exact $4$-form identity behind `(dΩ)|_B(a₁, a₂, a₃) = 0`: the alternating sum of covariant
variations equals `d_M Tr((a₁ ∧ a₂ - a₂ ∧ a₁) ∧ a₃)`. -/
theorem trace_matCovDerivOne_alternating_eq_mextDeriv {n : ℕ}
    (B a₁ a₂ a₃ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    Matrix.trace (matWedge (matCovDerivOne B a₁) (matWedge a₂ a₃ - matWedge a₃ a₂)) -
      Matrix.trace (matWedge (matCovDerivOne B a₂) (matWedge a₁ a₃ - matWedge a₃ a₁)) +
      Matrix.trace (matWedge (matCovDerivOne B a₃) (matWedge a₁ a₂ - matWedge a₂ a₁)) =
      mextDerivₗ I 3 (Matrix.trace (matWedge (matWedge a₁ a₂ - matWedge a₂ a₁) a₃)) := by
  rw [← trace_matExtDeriv, matExtDeriv_matWedge_2_1, matExtDeriv_sub,
    matExtDeriv_matWedge_1_1 a₁ a₂, matExtDeriv_matWedge_1_1 a₂ a₁]
  simp only [matCovDerivOne, matWedge_add_left, matWedge_sub_left, matWedge_sub_right,
    Matrix.trace_add, Matrix.trace_sub, trace_B_left B, trace_B_mid B]
  have d1 : Matrix.trace (matWedge (matWedge (matExtDeriv 1 a₁) a₂) a₃) =
      Matrix.trace (matWedge (matExtDeriv 1 a₁) (matWedge a₂ a₃)) := by rw [matWedge_assoc_211]
  have d2 : Matrix.trace (matWedge (matWedge a₁ (matExtDeriv 1 a₂)) a₃) =
      -Matrix.trace (matWedge (matExtDeriv 1 a₂) (matWedge a₃ a₁)) := by
    rw [matWedge_assoc_121, trace_matWedge_1_3, matWedge_assoc_211]
  have d3 : Matrix.trace (matWedge (matWedge (matExtDeriv 1 a₂) a₁) a₃) =
      Matrix.trace (matWedge (matExtDeriv 1 a₂) (matWedge a₁ a₃)) := by rw [matWedge_assoc_211]
  have d4 : Matrix.trace (matWedge (matWedge a₂ (matExtDeriv 1 a₁)) a₃) =
      -Matrix.trace (matWedge (matExtDeriv 1 a₁) (matWedge a₃ a₂)) := by
    rw [matWedge_assoc_121, trace_matWedge_1_3, matWedge_assoc_211]
  rw [d1, d2, d3, d4, trace_matWedge_2_2 (matWedge a₁ a₂) (matExtDeriv 1 a₃),
    trace_matWedge_2_2 (matWedge a₂ a₁) (matExtDeriv 1 a₃)]
  abel

/-- **Closedness of the formal pre-symplectic $2$-form `Ω`** (`(dΩ)|_B(a₁, a₂, a₃) = 0`) on any
closed manifold `(M, o)` equipped with a closed $G_2$-structure `φ`. -/
theorem preSymplecticExtDeriv_eq_zero [FiniteDimensional ℝ E] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {n : ℕ}
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsClosedG2Structure o φ)
    (B a₁ a₂ a₃ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)) :
    preSymplecticExtDeriv o φ B a₁ a₂ a₃ = 0 := by
  have hdφ : mextDerivₗ I 3 φ = 0 := (isClosedG2Structure_def o φ).1 hφ |>.2
  rw [preSymplecticExtDeriv,
    deriv_preSymplecticForm_at_zero o φ B a₁ a₂ a₃,
    deriv_preSymplecticForm_at_zero o φ B a₂ a₁ a₃,
    deriv_preSymplecticForm_at_zero o φ B a₃ a₁ a₂]
  change intTop o _ - intTop o _ + intTop o _ = 0
  rw [← map_sub (intTop o), ← map_add (intTop o),
    ← LinearMap.sub_apply, ← map_sub,
    ← LinearMap.add_apply, ← map_add,
    trace_matCovDerivOne_alternating_eq_mextDeriv B a₁ a₂ a₃,
    ← mextDeriv_wedge_closed_three hdφ]
  change integralTopForm o ((mextDerivₗ I 6 _).1) = 0
  rw [mextDerivₗ_apply]
  exact integralTopForm_mextDeriv_eq_zero o
    ((SmoothForm.wedge (Matrix.trace (matWedge (matWedge a₁ a₂ - matWedge a₂ a₁) a₃))
      φ).isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact

/-- Exact $4$-form identity behind `(V ⌟ Ω)|_B(a) = 0`:
`Tr(F_B ∧ (D_B θ ∧ a - a ∧ D_B θ))` splits into `d_M Tr(F_B ∧ (θ ∧ a + a ∧ θ))` minus
`Tr(F_B ∧ (θ ∧ D_B a + D_B a ∧ θ))`. -/
theorem trace_curvature_gauge_commutator_eq {n : ℕ}
    (B a : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1))
    (θ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0)) :
    Matrix.trace
      (matWedge (matCurvature B)
        (matWedge (matCovDerivZero B θ) a - matWedge a (matCovDerivZero B θ))) =
      mextDerivₗ I 3 (Matrix.trace (matWedge (matCurvature B) (matWedge θ a + matWedge a θ))) -
        Matrix.trace
          (matWedge (matCurvature B)
            (matWedge θ (matCovDerivOne B a) + matWedge (matCovDerivOne B a) θ)) := by
  rw [← trace_matExtDeriv, matExtDeriv_matWedge_2_1, matBianchi B, matExtDeriv_add,
    matExtDeriv_matWedge_0_1, matExtDeriv_matWedge_1_0]
  simp only [matCovDerivZero, matCovDerivOne, matWedge_add_left, matWedge_add_right,
    matWedge_sub_left, matWedge_sub_right, Matrix.trace_add, Matrix.trace_sub]
  have t1 : Matrix.trace (matWedge (matWedge B (matCurvature B)) (matWedge θ a)) =
      -Matrix.trace (matWedge (matCurvature B) (matWedge (matWedge θ a) B)) := by
    rw [matWedge_assoc_121, trace_matWedge_1_3, matWedge_assoc_211]
  have t2 : Matrix.trace (matWedge (matWedge B (matCurvature B)) (matWedge a θ)) =
      -Matrix.trace (matWedge (matCurvature B) (matWedge (matWedge a θ) B)) := by
    rw [matWedge_assoc_121, trace_matWedge_1_3, matWedge_assoc_211]
  rw [t1, t2,
    matWedge_assoc_211 (matCurvature B) B (matWedge θ a),
    matWedge_assoc_211 (matCurvature B) B (matWedge a θ),
    ← matWedge_assoc_101 B θ a,
    ← matWedge_assoc_110 B a θ,
    matWedge_assoc_011 θ a B,
    matWedge_assoc_101 a θ B,
    matWedge_assoc_011 θ B a,
    ← matWedge_assoc_110 a B θ]
  abel

/-- **Infinitesimal gauge degeneracy `(V ⌟ Ω)|_B(a) = Ω|_B(D_B θ, a) = 0`** on any closed
$G_2$-manifold `(M, o, φ)` (`dφ = 0`) for every formal instanton tangent vector `a` satisfying
`IsInstantonTangent φ B a`. -/
theorem gaugeVectorField_interior_preSymplecticForm_eq_zero [FiniteDimensional ℝ E] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {n : ℕ}
    {o : Manifold.Orientation I M (Fin 7)} {φ : SmoothForm I M ℝ 3}
    (hφ : IsClosedG2Structure o φ) {B a : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 1)}
    (ha : IsInstantonTangent φ B a)
    (θ : Matrix (Fin n) (Fin n) (SmoothForm I M ℝ 0)) :
    preSymplecticForm o φ B (gaugeVectorField B θ) a = 0 := by
  have hdφ : mextDerivₗ I 3 φ = 0 := (isClosedG2Structure_def o φ).1 hφ |>.2
  let F := matCurvature B
  let G := matCovDerivOne B a
  have htan0 : SmoothForm.wedge (Matrix.trace (matWedge F (matWedge θ G + matWedge G θ))) φ =
      0 := by
    have htr : Matrix.trace (matWedge F (matWedge θ G + matWedge G θ)) =
        Matrix.trace (matWedge θ (matWedge G F + matWedge F G)) := by
      rw [matWedge_add_right, Matrix.trace_add, trace_matWedge_2_2 F (matWedge θ G),
        matWedge_assoc_022 θ G F, ← matWedge_assoc_220 F G θ,
        trace_matWedge_4_0 (matWedge F G) θ, ← Matrix.trace_add, ← matWedge_add_right]
    rw [htr]
    apply Subtype.ext; funext x; ext v
    simp only [Matrix.trace, Matrix.diag, matWedge, map_sum, LinearMap.sum_apply,
      Finset.sum_apply, Submodule.coe_sum, ContinuousAlternatingMap.sum_apply]
    change _ = (0 : ℝ)
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    have hm0 : SmoothForm.wedge ((matWedge G F + matWedge F G) m i) φ = 0 :=
      congr_fun₂ ha m i
    rw [SmoothForm.wedge_assoc_apply (θ i m) ((matWedge G F + matWedge F G) m i) φ x v, hm0]
    simp
  rw [preSymplecticForm, gaugeVectorField, trace_curvature_gauge_commutator_eq B a θ]
  change intTop o
    (SmoothForm.wedge
      (mextDerivₗ I 3 (Matrix.trace (matWedge F (matWedge θ a + matWedge a θ))) -
        Matrix.trace (matWedge F (matWedge θ G + matWedge G θ))) φ) = 0
  rw [map_sub, LinearMap.sub_apply, htan0, sub_zero, ← mextDeriv_wedge_closed_three hdφ]
  change integralTopForm o ((mextDerivₗ I 6 _).1) = 0
  rw [mextDerivₗ_apply]
  exact integralTopForm_mextDeriv_eq_zero o
    ((SmoothForm.wedge (Matrix.trace (matWedge F (matWedge θ a + matWedge a θ)))
      φ).isSmoothForm.of_le (by simp))
    (isClosed_tsupport _).isCompact

end PreSymplecticForm

end Papers.arxiv_2102_05578
end
end

