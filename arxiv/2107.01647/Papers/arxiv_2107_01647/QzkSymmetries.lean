module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, P. G. L. Leach,
   "Symmetry analysis for the $2+1$ generalized quantum Zakharov-Kuznetsov equation",
   arXiv:2107.01647 (v1), https://arxiv.org/abs/2107.01647, DOI:
   https://doi.org/10.1088/1402-4896/ac0dff. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.LowDimSolvable
public import Papers.arxiv_2107_01647.DeterminingSystem
public import Papers.arxiv_2107_01647.SolvableModels

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Five-Dimensional Lie Symmetry Algebra and Structure of the `(2+1)` qZK Equation

Lie point symmetry completeness, Table 1 commutators, and structural Lie-algebra analysis for
the standard `(2+1)` quantum Zakharov–Kuznetsov equation `u_t + u u_z + u_{zzz} + u_{xxz} = 0`
(`qzkPde`) from Paliathanasis and Leach (`arXiv:2107.01647v1`), under standard Lean axioms:

1. **Five-dimensional Lie symmetry completeness & Errata #1**: verifies that `symX1..symX5` are
   third-order on-shell symmetries of `qzkPde`, refutes the source-printed generator
   `symX5Printed` (`3t ∂_t + x ∂_x + z ∂_z`), and proves exact five-dimensional completeness on
   `Set.univ` and open connected domains `fieldDom U`.
2. **Symmetry Lie subalgebra `qzkLieAlg` & Table 1**: constructs `qzkLieAlg`, its basis
   `qzkBasis`, coordinate equivalence `qzkLieAlgEquivCoord : qzkLieAlg ≃ₗ⁅ℝ⁆ QzkCoordLie5`,
   the full `5 × 5` commutator table, solvability of derived length `3`, and non-nilpotency.
3. **Indecomposability & Errata #4a**: proves `LieAlgebra.center ℝ qzkLieAlg = ⊥`, refutes any
   product isomorphism `qzkLieAlg ≃ₗ⁅ℝ⁆ (L₄ × ℝ)` (in particular `MubarakzyanovA42 a × ℝ` and
   `JordanSolvable3Ext ℝ × ℝ`), and identifies the 4D nilradical as `TauCeti.heisenberg ℝ × ℝ`.

## Main declarations

- `isScalarPde3SymmetryOn_symX1_qzkPde`..`isScalarPde3SymmetryOn_symX5_qzkPde`,
  `not_isScalarPde3SymmetryOn_symX5Printed_qzkPde`, `isScalarPde3SymmetryOn_qzkPde_iff`,
  `isScalarPde3SymmetryOn_qzkPde_fieldDom_iff`.
- `QzkCoordLie5`, `qzkLieAlg`, `qzkLieAlgEquivCoord`, `qzkBasis`, `finrank_qzkLieAlg`,
  `qzk_brackets`, `qzk_table1`, `mem_qzkLieAlg_iff`, `mem_qzkLieAlg_iff_isScalarPde3SymmetryOn`,
  `isSolvable_qzkLieAlg`, `not_isNilpotent_qzkLieAlg`.
- `center_qzkLieAlg_eq_bot`, `isEmpty_qzkLieAlg_equiv_prod_real`,
  `isEmpty_qzkLieAlg_equiv_mubarakzyanovA42_prod`,
  `isEmpty_qzkLieAlg_equiv_jordanSolvable3Ext_prod`,
  `derivedSeriesOneQzkEquivHeisenbergProd`, `nilradical_maximality_qzkLieAlg`.

## Source correspondence

- `main.tex`, Section 3 (`\label{sec3}`, lines 269–307) and
  Table 1 (`\label{tab1}`, lines 290–303).

## Formalization Notes

Refutes and repairs the missing `-2u ∂_u` term in `X_5` (Errata #1) and the `A_{4,2} ⊕ A_1`
identification (Errata #4a); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01647

open Manifold Module

attribute [scoped instance 100] LieRing.ofAssociativeRing

/-! ### 1. Five Lie point symmetries, Errata #1 (`X_5`), and 5D completeness -/

/-- Closed-form third prolongation action of `affineGen` on `qzkPde`. -/
theorem prolong3Action_affineGen_qzkPde (a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β : ℝ)
    (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ) (u₂ : Fin 3 → Fin 3 → ℝ)
    (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (affineGen a₀ b₀ a₁ b₁ a₂ c₂ b₂ α β).prolong3Action qzkPde (w, u, u₁, u₂, u₃) =
      (α - a₀) * u₁ 0 + (α * u + β + u * (α - a₂) - c₂) * u₁ 2 +
        (α - 3 * a₂) * u₃ 2 2 2 + (α - 2 * a₁ - a₂) * u₃ 1 1 2 := by
  rw [← genQzkPde_id, prolong3Action_affineGen_genQzkPde _ _ _ _ _ _ _ _ _ _ _ _ _ _
    differentiableAt_id]
  simp

/-- Closed-form prolongation action of `symX5` on `qzkPde`, equal to `-5 * qzkPde`. -/
theorem prolong3Action_symX5_qzkPde (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    symX5.prolong3Action qzkPde (w, u, u₁, u₂, u₃) = -5 * qzkPde (w, u, u₁, u₂, u₃) := by
  rw [symX5_def, prolong3Action_affineGen_qzkPde, qzkPde_apply]; ring

/-- Closed-form prolongation action of the printed field `symX5Printed` on `qzkPde`. -/
theorem prolong3Action_symX5Printed_qzkPde (w : Fin 3 → ℝ) (u : ℝ) (u₁ : Fin 3 → ℝ)
    (u₂ : Fin 3 → Fin 3 → ℝ) (u₃ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    symX5Printed.prolong3Action qzkPde (w, u, u₁, u₂, u₃) =
      -3 * qzkPde (w, u, u₁, u₂, u₃) + 2 * u * u₁ 2 := by
  rw [symX5Printed_def, prolong3Action_affineGen_qzkPde, qzkPde_apply]; ring

/-- `symX1 = ∂_t` is an on-shell Lie point symmetry of `qzkPde` on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_symX1_qzkPde :
    IsScalarPde3SymmetryOn Set.univ symX1 qzkPde := by
  rw [isScalarPde3SymmetryOn_def]; intro u _ z _ _
  rw [jet3Ext_def, symX1_def, prolong3Action_affineGen_qzkPde]; ring

/-- `symX2 = ∂_x` is an on-shell Lie point symmetry of `qzkPde` on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_symX2_qzkPde :
    IsScalarPde3SymmetryOn Set.univ symX2 qzkPde := by
  rw [isScalarPde3SymmetryOn_def]; intro u _ z _ _
  rw [jet3Ext_def, symX2_def, prolong3Action_affineGen_qzkPde]; ring

/-- `symX3 = ∂_z` is an on-shell Lie point symmetry of `qzkPde` on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_symX3_qzkPde :
    IsScalarPde3SymmetryOn Set.univ symX3 qzkPde := by
  rw [isScalarPde3SymmetryOn_def]; intro u _ z _ _
  rw [jet3Ext_def, symX3_def, prolong3Action_affineGen_qzkPde]; ring

/-- `symX4 = t ∂_z + ∂_u` is an on-shell Lie point symmetry of `qzkPde` on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_symX4_qzkPde :
    IsScalarPde3SymmetryOn Set.univ symX4 qzkPde := by
  rw [isScalarPde3SymmetryOn_def]; intro u _ z _ _
  rw [jet3Ext_def, symX4_def, prolong3Action_affineGen_qzkPde]; ring

/-- Repaired scaling field `symX5 = 3t ∂_t + x ∂_x + z ∂_z - 2u ∂_u` is an on-shell Lie point
symmetry of `qzkPde` on `Set.univ`. -/
theorem isScalarPde3SymmetryOn_symX5_qzkPde :
    IsScalarPde3SymmetryOn Set.univ symX5 qzkPde := by
  rw [isScalarPde3SymmetryOn_def]; intro u _ z _ hH
  rw [jet3Ext_def] at hH ⊢
  rw [prolong3Action_symX5_qzkPde, hH, mul_zero]

/-- Errata #1 explicit jet witness: on the symmetric 3-jet `(0, 1, ![-1, 0, 1], 0, 0)` lying
in `{qzkPde = 0}`, the printed generator `symX5Printed` evaluates to `2 ≠ 0`. -/
theorem symX5Printed_prolong3Action_witness :
    let q : ScalarJet3 3 := (0, 1, ![-1, 0, 1], 0, 0)
    qzkPde q = 0 ∧ symX5Printed.prolong3Action qzkPde q = 2 := by
  refine ⟨by simp [qzkPde_apply], ?_⟩
  rw [prolong3Action_symX5Printed_qzkPde, qzkPde_apply]; norm_num

/-- Errata #1 refutation on `fieldDom U`: for any domain `U` containing a nonzero value `u₀`,
`symX5Printed` is not a Lie point symmetry of `qzkPde` on `fieldDom U`. -/
theorem not_isScalarPde3SymmetryOn_symX5Printed_fieldDom {U : Set ℝ} {u₀ : ℝ}
    (hu₀ : u₀ ∈ U) (hne : u₀ ≠ 0) :
    ¬ IsScalarPde3SymmetryOn (fieldDom U) symX5Printed qzkPde := by
  intro hsym
  rw [isScalarPde3SymmetryOn_iff_symmJet3] at hsym
  have hact := hsym 0 u₀ ![-u₀, 0, 1] 0 0 (by simpa using hu₀)
    (isSymmJet3_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩) (by simp [qzkPde_apply])
  rw [prolong3Action_symX5Printed_qzkPde, qzkPde_apply] at hact
  simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Pi.zero_apply, add_zero, neg_add_cancel, mul_zero, zero_add, mul_one] at hact
  exact hne (by linarith)

/-- Errata #1 refutation on `Set.univ`: the source-printed `symX5Printed` is NOT a Lie point
symmetry of `qzkPde`. -/
theorem not_isScalarPde3SymmetryOn_symX5Printed_qzkPde :
    ¬ IsScalarPde3SymmetryOn Set.univ symX5Printed qzkPde := by
  have h := not_isScalarPde3SymmetryOn_symX5Printed_fieldDom (U := Set.univ) (u₀ := 1)
    trivial one_ne_zero
  simpa [fieldDom_univ] using h

private lemma qzk_lin_ode_coeffs {c₄ c₅ c₆ c₀ : ℝ}
    (hode : ∀ u : ℝ, (c₄ * u + c₆) * deriv id u + 2 * c₅ * id u = c₀) :
    c₄ = -2 * c₅ ∧ c₆ = c₀ := by
  have h0 := hode 0; have h1 := hode 1
  simp only [deriv_id, id_eq, mul_zero, zero_add, mul_one] at h0 h1
  exact ⟨by linarith, by linarith⟩

private lemma fderiv_eq_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {S : Set E} (hS : IsOpen S) {x : E} (hx : x ∈ S)
    (h : ∀ y ∈ S, f y = g y) : fderiv ℝ f x = fderiv ℝ g x :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) h)

private lemma prolong3Action_qzkPde_eq_of_eqOn {U : Set ℝ} (hUo : IsOpen U)
    {X Y : ScalarPdeVectorField 3}
    (hD : ∀ q : (Fin 3 → ℝ) × ℝ, q ∈ fieldDom U →
      X.xi q.1 q.2 = Y.xi q.1 q.2 ∧ X.eta q.1 q.2 = Y.eta q.1 q.2)
    {u : (Fin 3 → ℝ) → ℝ} {z : Fin 3 → ℝ} (hz : u z ∈ U) :
    X.prolong3Action qzkPde (jet3Ext u z) = Y.prolong3Action qzkPde (jet3Ext u z) := by
  have hOpen0 : IsOpen (fieldDom U) := by rw [fieldDom_def]; exact hUo.preimage continuous_snd
  have hOpen1 : IsOpen ({q : ScalarJet1 3 | q.2.1 ∈ U}) :=
    hUo.preimage (continuous_fst.comp continuous_snd)
  have hOpen2 : IsOpen ({q : ScalarJet2 3 | q.2.1 ∈ U}) :=
    hUo.preimage (continuous_fst.comp continuous_snd)
  have hP1 : ∀ i : Fin 3, ∀ q : ScalarJet1 3, q.2.1 ∈ U →
      X.prolong1 q.1 q.2.1 q.2.2 i = Y.prolong1 q.1 q.2.1 q.2.2 i := fun i q hq ↦ by
    rw [ScalarPdeVectorField.prolong1_def, ScalarPdeVectorField.prolong1_def]
    have hq0 : (q.1, q.2.1) ∈ fieldDom U := mem_fieldDom_iff.mpr hq
    have he := congrFun (congrArg DFunLike.coe
      (fderiv_eq_of_eqOn hOpen0 hq0 fun s hs ↦ (hD s hs).2)) (Pi.single i 1, q.2.2 i)
    have hxi : ∀ m, pdeTotalDeriv1 i (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2 =
        pdeTotalDeriv1 i (fun s ↦ Y.xi s.1 s.2 m) q.1 q.2.1 q.2.2 := fun m ↦ by
      rw [pdeTotalDeriv1_def, pdeTotalDeriv1_def,
        fderiv_eq_of_eqOn hOpen0 hq0 fun s hs ↦ congrFun (hD s hs).1 m]
    simp only [pdeTotalDeriv1_def] at *; simp only [he, hxi]
  have hP2 : ∀ i j : Fin 3, ∀ q : ScalarJet2 3, q.2.1 ∈ U →
      X.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 i j =
      Y.prolong2 q.1 q.2.1 q.2.2.1 q.2.2.2 i j := fun i j q hq ↦ by
    rw [ScalarPdeVectorField.prolong2_def, ScalarPdeVectorField.prolong2_def]
    have hq1 : (q.1, q.2.1, q.2.2.1) ∈ {r : ScalarJet1 3 | r.2.1 ∈ U} := hq
    have hq0 : (q.1, q.2.1) ∈ fieldDom U := mem_fieldDom_iff.mpr hq
    have he := congrFun (congrArg DFunLike.coe
      (fderiv_eq_of_eqOn hOpen1 hq1 fun r hr ↦ hP1 j r hr)) (Pi.single i 1, q.2.2.1 i, q.2.2.2 i)
    have hxi : ∀ m, pdeTotalDeriv1 i (fun s ↦ X.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1 =
        pdeTotalDeriv1 i (fun s ↦ Y.xi s.1 s.2 m) q.1 q.2.1 q.2.2.1 := fun m ↦ by
      rw [pdeTotalDeriv1_def, pdeTotalDeriv1_def,
        fderiv_eq_of_eqOn hOpen0 hq0 fun s hs ↦ congrFun (hD s hs).1 m]
    simp only [pdeTotalDeriv2_def] at *; simp only [he, hxi]
  have hP3 : ∀ i j k : Fin 3,
      X.prolong3 z (u z) (fun m ↦ spatialPartial m u z)
        (fun a b ↦ spatialPartial a (spatialPartial b u) z)
        (fun a b c ↦ spatialPartial a (spatialPartial b (spatialPartial c u)) z) i j k =
      Y.prolong3 z (u z) (fun m ↦ spatialPartial m u z)
        (fun a b ↦ spatialPartial a (spatialPartial b u) z)
        (fun a b c ↦ spatialPartial a (spatialPartial b (spatialPartial c u)) z) i j k :=
    fun i j k ↦ by
      rw [ScalarPdeVectorField.prolong3_def, ScalarPdeVectorField.prolong3_def]
      have hz2 : (z, u z, (fun m ↦ spatialPartial m u z),
          fun a b ↦ spatialPartial a (spatialPartial b u) z) ∈ {r : ScalarJet2 3 | r.2.1 ∈ U} :=
        hz
      have hz0 : (z, u z) ∈ fieldDom U := mem_fieldDom_iff.mpr hz
      have he := congrFun (congrArg DFunLike.coe
        (fderiv_eq_of_eqOn hOpen2 hz2 fun r hr ↦ hP2 j k r hr))
        (Pi.single i 1, spatialPartial i u z, fun b ↦ spatialPartial i (spatialPartial b u) z,
          fun b c ↦ spatialPartial i (spatialPartial b (spatialPartial c u)) z)
      have hxi : ∀ m,
          pdeTotalDeriv1 i (fun s ↦ X.xi s.1 s.2 m) z (u z) (fun m ↦ spatialPartial m u z) =
          pdeTotalDeriv1 i (fun s ↦ Y.xi s.1 s.2 m) z (u z) (fun m ↦ spatialPartial m u z) :=
        fun m ↦ by
          rw [pdeTotalDeriv1_def, pdeTotalDeriv1_def,
            fderiv_eq_of_eqOn hOpen0 hz0 fun s hs ↦ congrFun (hD s hs).1 m]
      simp only [pdeTotalDeriv3_def] at *; simp only [he, hxi]
  rw [jet3Ext_def, prolong3Action_qzkPde, prolong3Action_qzkPde]
  rw [(hD (z, u z) (mem_fieldDom_iff.mpr hz)).2, hP1 0 (z, u z, _) hz, hP1 2 (z, u z, _) hz,
    hP3 2 2 2, hP3 1 1 2]

/-- **Five-dimensional symmetry completeness on `Set.univ`**: a smooth point vector field on
`ℝ³ × ℝ` is an on-shell Lie point symmetry of `qzkPde` iff it lies in `span {symX1..symX5}`. -/
theorem isScalarPde3SymmetryOn_qzkPde_iff {X : ScalarPdeVectorField 3} (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn Set.univ X qzkPde ↔
      ∃ c₁ c₂ c₃ c₄ c₅ : ℝ,
        X = c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4 + c₅ • symX5 := by
  constructor
  · intro hsym
    have hsym' : IsScalarPde3SymmetryOn Set.univ X (genQzkPde id) := by
      simpa [genQzkPde_id] using hsym
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, hXeq, hode⟩ :=
      eq_affineGen_of_isScalarPde3SymmetryOn_nonconst_univ
        (fun _ ↦ differentiableAt_id) ⟨0, by simp⟩ hX hsym'
    obtain ⟨hc4, hc6⟩ := qzk_lin_ode_coeffs hode
    refine ⟨c₁, c₂, c₃, c₀, c₅, ?_⟩
    rw [hXeq, hc4, hc6, symX1_def, symX2_def, symX3_def, symX4_def, symX5_def]
    simp only [affineGen_smul, affineGen_add]; congr 1 <;> ring
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, rfl⟩
    have h1 := isScalarPde3SymmetryOn_symX1_qzkPde.smul c₁
    have h2 := isScalarPde3SymmetryOn_symX2_qzkPde.smul c₂
    have h3 := isScalarPde3SymmetryOn_symX3_qzkPde.smul c₃
    have h4 := isScalarPde3SymmetryOn_symX4_qzkPde.smul c₄
    have h5 := isScalarPde3SymmetryOn_symX5_qzkPde.smul c₅
    have hs1 := isSmooth_symX1.smul c₁; have hs2 := isSmooth_symX2.smul c₂
    have hs3 := isSmooth_symX3.smul c₃; have hs4 := isSmooth_symX4.smul c₄
    exact (((h1.add h2 hs1 hs2).add h3 (hs1.add hs2) hs3).add h4
      ((hs1.add hs2).add hs3) hs4).add h5 (((hs1.add hs2).add hs3).add hs4)
      (isSmooth_symX5.smul c₅)

/-- **Five-dimensional symmetry completeness on open connected `fieldDom U`**: any smooth
on-shell symmetry of `qzkPde` on `fieldDom U` agrees on `fieldDom U` with a linear combination
of `symX1..symX5`, and conversely. -/
theorem isScalarPde3SymmetryOn_qzkPde_fieldDom_iff {U : Set ℝ} (hUo : IsOpen U)
    (hUne : U.Nonempty) (hUc : IsPreconnected U) {X : ScalarPdeVectorField 3}
    (hX : X.IsSmooth) :
    IsScalarPde3SymmetryOn (fieldDom U) X qzkPde ↔
      ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, ∀ w : Fin 3 → ℝ, ∀ u ∈ U,
        X.xi w u =
          (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4 + c₅ • symX5).xi w u ∧
        X.eta w u =
          (c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4 + c₅ • symX5).eta w u := by
  constructor
  · intro hsym
    obtain ⟨u₀, hu₀⟩ := hUne
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo u₀ hu₀
    have hu₁ : u₀ + ε / 2 ∈ U := hball (by
      simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      rw [abs_of_pos (half_pos hε)]; linarith)
    have hsym' : IsScalarPde3SymmetryOn (fieldDom U) X (genQzkPde id) := by
      simpa [genQzkPde_id] using hsym
    obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₀, hXeq, hode⟩ :=
      eq_affineGen_of_isScalarPde3SymmetryOn_nonconst hUo hUc (fun _ _ ↦ differentiableAt_id)
        ⟨u₀, hu₀, by simp⟩ hX hsym'
    have h0 := hode u₀ hu₀; have h1 := hode (u₀ + ε / 2) hu₁
    simp only [deriv_id, id_eq, mul_one] at h0 h1
    have hc4 : c₄ = -2 * c₅ := by
      have hc := (mul_eq_zero.mp (by linarith : (c₄ + 2 * c₅) * (ε / 2) = 0)).resolve_right
        (half_pos hε).ne'
      linarith
    have hc6 : c₆ = c₀ := by rw [hc4] at h0; linarith
    refine ⟨c₁, c₂, c₃, c₀, c₅, fun w u hu ↦ ?_⟩
    have hlin : affineGen (3 * c₅) c₁ c₅ c₂ c₅ c₀ c₃ c₄ c₆ =
        c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₀ • symX4 + c₅ • symX5 := by
      rw [hc4, hc6, symX1_def, symX2_def, symX3_def, symX4_def, symX5_def]
      simp only [affineGen_smul, affineGen_add]; congr 1 <;> ring
    simpa [hlin] using hXeq w u hu
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, heq⟩
    rw [isScalarPde3SymmetryOn_def]; intro u hu z hz hH
    let Y := c₁ • symX1 + c₂ • symX2 + c₃ • symX3 + c₄ • symX4 + c₅ • symX5
    have hYs : Y.IsSmooth := (((isSmooth_symX1.smul c₁).add (isSmooth_symX2.smul c₂)).add
      (isSmooth_symX3.smul c₃)).add (isSmooth_symX4.smul c₄) |>.add (isSmooth_symX5.smul c₅)
    have hYsym : IsScalarPde3SymmetryOn Set.univ Y qzkPde :=
      (isScalarPde3SymmetryOn_qzkPde_iff hYs).mpr ⟨c₁, c₂, c₃, c₄, c₅, rfl⟩
    rw [isScalarPde3SymmetryOn_def] at hYsym
    rw [prolong3Action_qzkPde_eq_of_eqOn hUo (fun q hq ↦ heq q.1 q.2 (mem_fieldDom_iff.mp hq))
      (mem_fieldDom_iff.mp hz)]
    exact hYsym u hu z (Set.mem_univ _) hH

/-! ### 2. Five-dimensional coordinate model `QzkCoordLie5`, `qzkLieAlg`, and Table 1 -/

/-- Five-dimensional coordinate Lie algebra model for the `(2+1)` qZK symmetry algebra on
`Fin 5 → ℝ`, with nonvanishing brackets `⁅e₁, e₄⁆ = e₃`, `⁅e₁, e₅⁆ = 3 e₁`, `⁅e₂, e₅⁆ = e₂`,
`⁅e₃, e₅⁆ = e₃`, and `⁅e₄, e₅⁆ = -2 e₄`. -/
@[ext] structure QzkCoordLie5 where
  /-- Coordinate vector `(c₁, c₂, c₃, c₄, c₅)` in `Fin 5 → ℝ`. -/
  v : Fin 5 → ℝ

namespace QzkCoordLie5

/-- Zero element of `QzkCoordLie5`. -/
instance instZero : Zero QzkCoordLie5 := ⟨⟨0⟩⟩
/-- Addition on `QzkCoordLie5`. -/
instance instAdd : Add QzkCoordLie5 := ⟨fun x y ↦ ⟨x.v + y.v⟩⟩
/-- Negation on `QzkCoordLie5`. -/
instance instNeg : Neg QzkCoordLie5 := ⟨fun x ↦ ⟨-x.v⟩⟩
/-- Subtraction on `QzkCoordLie5`. -/
instance instSub : Sub QzkCoordLie5 := ⟨fun x y ↦ ⟨x.v - y.v⟩⟩
/-- Scalar multiplication on `QzkCoordLie5`. -/
instance instSMul : SMul ℝ QzkCoordLie5 := ⟨fun r x ↦ ⟨r • x.v⟩⟩

@[simp] theorem zero_v : (0 : QzkCoordLie5).v = 0 := by rfl
@[simp] theorem add_v (x y : QzkCoordLie5) : (x + y).v = x.v + y.v := by rfl
@[simp] theorem neg_v (x : QzkCoordLie5) : (-x).v = -x.v := by rfl
@[simp] theorem sub_v (x y : QzkCoordLie5) : (x - y).v = x.v - y.v := by rfl
@[simp] theorem smul_v (r : ℝ) (x : QzkCoordLie5) : (r • x).v = r • x.v := by rfl

/-- Additive commutative group structure on `QzkCoordLie5`. -/
instance instAddCommGroup : AddCommGroup QzkCoordLie5 where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc x y z := by ext i; exact add_assoc (x.v i) (y.v i) (z.v i)
  zero_add x := by ext i; exact zero_add (x.v i)
  add_zero x := by ext i; exact add_zero (x.v i)
  add_comm x y := by ext i; exact add_comm (x.v i) (y.v i)
  neg_add_cancel x := by ext i; exact neg_add_cancel (x.v i)
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg (x.v i) (y.v i)

/-- Real module structure on `QzkCoordLie5`. -/
instance instModule : Module ℝ QzkCoordLie5 where
  one_smul x := by ext i; exact one_smul ℝ (x.v i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.v i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.v i) (y.v i)
  add_smul r s x := by ext i; exact add_smul r s (x.v i)
  zero_smul x := by ext i; exact zero_smul ℝ (x.v i)

/-- Lie bracket on `QzkCoordLie5`. -/
instance instBracket : Bracket QzkCoordLie5 QzkCoordLie5 where
  bracket x y :=
    ⟨![3 * (x.v 0 * y.v 4 - x.v 4 * y.v 0),
       x.v 1 * y.v 4 - x.v 4 * y.v 1,
       (x.v 0 * y.v 3 - x.v 3 * y.v 0) + (x.v 2 * y.v 4 - x.v 4 * y.v 2),
       -2 * (x.v 3 * y.v 4 - x.v 4 * y.v 3),
       0]⟩

@[simp] theorem lie_v (x y : QzkCoordLie5) :
    ⁅x, y⁆.v =
      ![3 * (x.v 0 * y.v 4 - x.v 4 * y.v 0),
        x.v 1 * y.v 4 - x.v 4 * y.v 1,
        (x.v 0 * y.v 3 - x.v 3 * y.v 0) + (x.v 2 * y.v 4 - x.v 4 * y.v 2),
        -2 * (x.v 3 * y.v 4 - x.v 4 * y.v 3),
        0] := by rfl

/-- Lie ring structure on `QzkCoordLie5`. -/
instance instLieRing : LieRing QzkCoordLie5 where
  add_lie x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_add x y z := by ext i; fin_cases i <;> simp <;> ring
  lie_self x := by ext i; fin_cases i <;> simp [mul_comm]
  leibniz_lie x y z := by ext i; fin_cases i <;> simp <;> ring

/-- Real Lie algebra structure on `QzkCoordLie5`. -/
instance instLieAlgebra : LieAlgebra ℝ QzkCoordLie5 where
  lie_smul r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Coordinate linear equivalence `QzkCoordLie5 ≃ₗ[ℝ] (Fin 5 → ℝ)`. -/
def toFunLinearEquiv : QzkCoordLie5 ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun x := x.v; invFun u := ⟨u⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem toFunLinearEquiv_apply (x : QzkCoordLie5) : toFunLinearEquiv x = x.v := by rfl
@[simp] theorem toFunLinearEquiv_symm_apply (u : Fin 5 → ℝ) :
    toFunLinearEquiv.symm u = ⟨u⟩ := by rfl

/-- Canonical basis of `QzkCoordLie5`. -/
noncomputable def basis : Basis (Fin 5) ℝ QzkCoordLie5 :=
  Basis.ofEquivFun toFunLinearEquiv

theorem basis_apply (i : Fin 5) : (basis i : QzkCoordLie5) = ⟨Pi.single i 1⟩ := by
  rw [basis, Basis.coe_ofEquivFun]; rfl

/-- First basis vector `e₁` (corresponding to `X₁`). -/
def e1 : QzkCoordLie5 := ⟨![1, 0, 0, 0, 0]⟩
/-- Second basis vector `e₂` (corresponding to `X₂`). -/
def e2 : QzkCoordLie5 := ⟨![0, 1, 0, 0, 0]⟩
/-- Third basis vector `e₃` (corresponding to `X₃`). -/
def e3 : QzkCoordLie5 := ⟨![0, 0, 1, 0, 0]⟩
/-- Fourth basis vector `e₄` (corresponding to `X₄`). -/
def e4 : QzkCoordLie5 := ⟨![0, 0, 0, 1, 0]⟩
/-- Fifth basis vector `e₅` (corresponding to `X₅`). -/
def e5 : QzkCoordLie5 := ⟨![0, 0, 0, 0, 1]⟩

@[simp] theorem e1_v : e1.v = ![1, 0, 0, 0, 0] := by rfl
@[simp] theorem e2_v : e2.v = ![0, 1, 0, 0, 0] := by rfl
@[simp] theorem e3_v : e3.v = ![0, 0, 1, 0, 0] := by rfl
@[simp] theorem e4_v : e4.v = ![0, 0, 0, 1, 0] := by rfl
@[simp] theorem e5_v : e5.v = ![0, 0, 0, 0, 1] := by rfl

@[simp] theorem basis_zero : basis 0 = e1 := by
  rw [basis_apply]; ext i; fin_cases i <;> simp
@[simp] theorem basis_one : basis 1 = e2 := by
  rw [basis_apply]; ext i; fin_cases i <;> simp
@[simp] theorem basis_two : basis 2 = e3 := by
  rw [basis_apply]; ext i; fin_cases i <;> simp
@[simp] theorem basis_three : basis 3 = e4 := by
  rw [basis_apply]; ext i; fin_cases i <;> simp
@[simp] theorem basis_four : basis 4 = e5 := by
  rw [basis_apply]; ext i; fin_cases i <;> simp

end QzkCoordLie5

/-- Five-dimensional Lie point symmetry subalgebra `span {sX1, sX2, sX3, sX4, sX5}` of the
`(2+1)` qZK equation inside `SmoothPdeVec3`. -/
noncomputable def qzkLieAlg : LieSubalgebra ℝ SmoothPdeVec3 :=
  LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4, sX5}

theorem qzkLieAlg_def :
    qzkLieAlg = LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4, sX5} := by rfl

/-- Generator `X₁` inside `qzkLieAlg`. -/
noncomputable def qX1 : qzkLieAlg := ⟨sX1, LieSubalgebra.subset_lieSpan (by simp)⟩
/-- Generator `X₂` inside `qzkLieAlg`. -/
noncomputable def qX2 : qzkLieAlg := ⟨sX2, LieSubalgebra.subset_lieSpan (by simp)⟩
/-- Generator `X₃` inside `qzkLieAlg`. -/
noncomputable def qX3 : qzkLieAlg := ⟨sX3, LieSubalgebra.subset_lieSpan (by simp)⟩
/-- Generator `X₄` inside `qzkLieAlg`. -/
noncomputable def qX4 : qzkLieAlg := ⟨sX4, LieSubalgebra.subset_lieSpan (by simp)⟩
/-- Generator `X₅` inside `qzkLieAlg`. -/
noncomputable def qX5 : qzkLieAlg := ⟨sX5, LieSubalgebra.subset_lieSpan (by simp)⟩

@[simp] theorem qX1_val : (qX1 : SmoothPdeVec3) = sX1 := by rfl
@[simp] theorem qX2_val : (qX2 : SmoothPdeVec3) = sX2 := by rfl
@[simp] theorem qX3_val : (qX3 : SmoothPdeVec3) = sX3 := by rfl
@[simp] theorem qX4_val : (qX4 : SmoothPdeVec3) = sX4 := by rfl
@[simp] theorem qX5_val : (qX5 : SmoothPdeVec3) = sX5 := by rfl

private lemma mkAffineSmooth_zero : mkAffineSmooth 0 0 0 0 0 0 0 0 0 = 0 := by
  refine SmoothPdeVec3.ext (ScalarPdeVectorField.ext ?_ ?_)
  · funext w u; ext i; fin_cases i <;> simp
  · funext w u; simp

/-- All ten upper-triangular Lie brackets of Table 1 among `sX1..sX5` in `SmoothPdeVec3`. -/
theorem qzk_brackets :
    ⁅sX1, sX2⁆ = 0 ∧ ⁅sX1, sX3⁆ = 0 ∧ ⁅sX1, sX4⁆ = sX3 ∧ ⁅sX1, sX5⁆ = (3 : ℝ) • sX1 ∧
    ⁅sX2, sX3⁆ = 0 ∧ ⁅sX2, sX4⁆ = 0 ∧ ⁅sX2, sX5⁆ = sX2 ∧
    ⁅sX3, sX4⁆ = 0 ∧ ⁅sX3, sX5⁆ = sX3 ∧ ⁅sX4, sX5⁆ = (-2 : ℝ) • sX4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [sX1_eq, sX2_eq, sX3_eq, sX4_eq, sX5_eq, lie_mkAffineSmooth,
      mkAffineSmooth_smul, ← mkAffineSmooth_zero, mkAffineSmooth_eq_iff] <;> norm_num

private noncomputable def qzkHom : QzkCoordLie5 →ₗ⁅ℝ⁆ SmoothPdeVec3 where
  toFun x := x.v 0 • sX1 + x.v 1 • sX2 + x.v 2 • sX3 + x.v 3 • sX4 + x.v 4 • sX5
  map_add' x y := by simp [add_smul]; abel
  map_smul' r x := by simp [smul_add, mul_smul]
  map_lie' {x y} := by
    have ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := qzk_brackets
    have h21 : ⁅sX2, sX1⁆ = 0 := by rw [← lie_skew, h12, neg_zero]
    have h31 : ⁅sX3, sX1⁆ = 0 := by rw [← lie_skew, h13, neg_zero]
    have h41 : ⁅sX4, sX1⁆ = -sX3 := by rw [← lie_skew, h14]
    have h51 : ⁅sX5, sX1⁆ = -((3 : ℝ) • sX1) := by rw [← lie_skew, h15]
    have h32 : ⁅sX3, sX2⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
    have h42 : ⁅sX4, sX2⁆ = 0 := by rw [← lie_skew, h24, neg_zero]
    have h52 : ⁅sX5, sX2⁆ = -sX2 := by rw [← lie_skew, h25]
    have h43 : ⁅sX4, sX3⁆ = 0 := by rw [← lie_skew, h34, neg_zero]
    have h53 : ⁅sX5, sX3⁆ = -sX3 := by rw [← lie_skew, h35]
    have h54 : ⁅sX5, sX4⁆ = -((-2 : ℝ) • sX4) := by rw [← lie_skew, h45]
    change (3 * (x.v 0 * y.v 4 - x.v 4 * y.v 0)) • sX1 +
        (x.v 1 * y.v 4 - x.v 4 * y.v 1) • sX2 +
        ((x.v 0 * y.v 3 - x.v 3 * y.v 0) + (x.v 2 * y.v 4 - x.v 4 * y.v 2)) • sX3 +
        (-2 * (x.v 3 * y.v 4 - x.v 4 * y.v 3)) • sX4 + (0 : ℝ) • sX5 =
      ⁅x.v 0 • sX1 + x.v 1 • sX2 + x.v 2 • sX3 + x.v 3 • sX4 + x.v 4 • sX5,
       y.v 0 • sX1 + y.v 1 • sX2 + y.v 2 • sX3 + y.v 3 • sX4 + y.v 4 • sX5⁆
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero, zero_add,
      h12, h13, h14, h15, h21, h23, h24, h25, h31, h32, h34, h35, h41, h42, h43, h45,
      h51, h52, h53, h54]
    module

private lemma qzkHom_val (x : QzkCoordLie5) :
    qzkHom x = mkAffineSmooth (x.v 4 * 3) (x.v 0) (x.v 4) (x.v 1) (x.v 4)
      (x.v 3) (x.v 2) (-(x.v 4 * 2)) (x.v 3) := by
  simp [qzkHom, sX1_eq, sX2_eq, sX3_eq, sX4_eq, sX5_eq, mkAffineSmooth_smul, mkAffineSmooth_add]

private lemma qzkHom_injective : Function.Injective qzkHom := by
  intro x y h
  rw [qzkHom_val x, qzkHom_val y, mkAffineSmooth_eq_iff] at h
  obtain ⟨h4', h0, -, h1, -, h3, h2, -, -⟩ := h
  have h4 : x.v 4 = y.v 4 := by linarith
  ext i; fin_cases i <;> assumption

private lemma qzkLieAlg_eq_range : qzkLieAlg = qzkHom.range := by
  refine le_antisymm (LieSubalgebra.lieSpan_le.mpr ?_) ?_
  · rintro _ (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨QzkCoordLie5.e1, by simp [qzkHom]⟩
    · exact ⟨QzkCoordLie5.e2, by simp [qzkHom]⟩
    · exact ⟨QzkCoordLie5.e3, by simp [qzkHom]⟩
    · exact ⟨QzkCoordLie5.e4, by simp [qzkHom]⟩
    · exact ⟨QzkCoordLie5.e5, by simp [qzkHom]⟩
  · rintro _ ⟨x, rfl⟩
    exact add_mem (add_mem (add_mem (add_mem (Submodule.smul_mem _ _ qX1.2)
      (Submodule.smul_mem _ _ qX2.2)) (Submodule.smul_mem _ _ qX3.2))
      (Submodule.smul_mem _ _ qX4.2)) (Submodule.smul_mem _ _ qX5.2)

/-- Errata #1 Lie-closure witness: `[sX4, symX5Printed]` has zero `η` component and therefore
does not lie in `qzkLieAlg`, whereas `[sX4, sX5] = -2 • sX4 ∈ qzkLieAlg`. -/
theorem lie_sX4_symX5Printed_not_mem :
    let sX5P : SmoothPdeVec3 := ⟨symX5Printed, isSmooth_symX5Printed⟩
    ⁅sX4, sX5P⁆ ∉ qzkLieAlg := by
  intro sX5P hmem
  rw [qzkLieAlg_eq_range] at hmem
  obtain ⟨x, hx⟩ := hmem
  have hs5P : sX5P = mkAffineSmooth 3 0 1 0 1 0 0 0 0 :=
    SmoothPdeVec3.ext (by rw [mkAffineSmooth_val, ← symX5Printed_def])
  have heq : ⁅sX4, sX5P⁆ = mkAffineSmooth 0 0 0 0 0 (-2) 0 0 0 := by
    rw [sX4_eq, hs5P, lie_mkAffineSmooth]; norm_num
  change qzkHom x = ⁅sX4, sX5P⁆ at hx
  rw [qzkHom_val x, heq, mkAffineSmooth_eq_iff] at hx
  linarith

/-- Explicit Lie algebra isomorphism `qzkLieAlg ≃ₗ⁅ℝ⁆ QzkCoordLie5`. -/
noncomputable def qzkLieAlgEquivCoord : qzkLieAlg ≃ₗ⁅ℝ⁆ QzkCoordLie5 :=
  (LieEquiv.ofEq qzkLieAlg qzkHom.range (congrArg SetLike.coe qzkLieAlg_eq_range)).trans
    (LieEquiv.ofInjective qzkHom qzkHom_injective).symm

@[simp] theorem qzkLieAlgEquivCoord_symm_apply (x : QzkCoordLie5) :
    (qzkLieAlgEquivCoord.symm x : SmoothPdeVec3) =
      x.v 0 • sX1 + x.v 1 • sX2 + x.v 2 • sX3 + x.v 3 • sX4 + x.v 4 • sX5 := by
  simp [qzkLieAlgEquivCoord]; rfl

@[simp] theorem qzkLieAlgEquivCoord_qX1 : qzkLieAlgEquivCoord qX1 = QzkCoordLie5.e1 := by
  apply EquivLike.injective qzkLieAlgEquivCoord.symm; apply Subtype.ext; simp
@[simp] theorem qzkLieAlgEquivCoord_qX2 : qzkLieAlgEquivCoord qX2 = QzkCoordLie5.e2 := by
  apply EquivLike.injective qzkLieAlgEquivCoord.symm; apply Subtype.ext; simp
@[simp] theorem qzkLieAlgEquivCoord_qX3 : qzkLieAlgEquivCoord qX3 = QzkCoordLie5.e3 := by
  apply EquivLike.injective qzkLieAlgEquivCoord.symm; apply Subtype.ext; simp
@[simp] theorem qzkLieAlgEquivCoord_qX4 : qzkLieAlgEquivCoord qX4 = QzkCoordLie5.e4 := by
  apply EquivLike.injective qzkLieAlgEquivCoord.symm; apply Subtype.ext; simp
@[simp] theorem qzkLieAlgEquivCoord_qX5 : qzkLieAlgEquivCoord qX5 = QzkCoordLie5.e5 := by
  apply EquivLike.injective qzkLieAlgEquivCoord.symm; apply Subtype.ext; simp

@[simp] theorem qzkLieAlgEquivCoord_symm_e1 : qzkLieAlgEquivCoord.symm QzkCoordLie5.e1 = qX1 := by
  rw [← qzkLieAlgEquivCoord_qX1, LieEquiv.symm_apply_apply]
@[simp] theorem qzkLieAlgEquivCoord_symm_e2 : qzkLieAlgEquivCoord.symm QzkCoordLie5.e2 = qX2 := by
  rw [← qzkLieAlgEquivCoord_qX2, LieEquiv.symm_apply_apply]
@[simp] theorem qzkLieAlgEquivCoord_symm_e3 : qzkLieAlgEquivCoord.symm QzkCoordLie5.e3 = qX3 := by
  rw [← qzkLieAlgEquivCoord_qX3, LieEquiv.symm_apply_apply]
@[simp] theorem qzkLieAlgEquivCoord_symm_e4 : qzkLieAlgEquivCoord.symm QzkCoordLie5.e4 = qX4 := by
  rw [← qzkLieAlgEquivCoord_qX4, LieEquiv.symm_apply_apply]
@[simp] theorem qzkLieAlgEquivCoord_symm_e5 : qzkLieAlgEquivCoord.symm QzkCoordLie5.e5 = qX5 := by
  rw [← qzkLieAlgEquivCoord_qX5, LieEquiv.symm_apply_apply]

/-- Canonical ordered basis `(qX1, qX2, qX3, qX4, qX5)` of `qzkLieAlg`. -/
noncomputable def qzkBasis : Basis (Fin 5) ℝ qzkLieAlg :=
  QzkCoordLie5.basis.map qzkLieAlgEquivCoord.symm.toLinearEquiv

@[simp] theorem qzkBasis_zero : qzkBasis 0 = qX1 := by simp [qzkBasis]
@[simp] theorem qzkBasis_one : qzkBasis 1 = qX2 := by simp [qzkBasis]
@[simp] theorem qzkBasis_two : qzkBasis 2 = qX3 := by simp [qzkBasis]
@[simp] theorem qzkBasis_three : qzkBasis 3 = qX4 := by simp [qzkBasis]
@[simp] theorem qzkBasis_four : qzkBasis 4 = qX5 := by simp [qzkBasis]

@[simp] theorem qzkLieAlgEquivCoord_qzkBasis (i : Fin 5) :
    qzkLieAlgEquivCoord (qzkBasis i) = QzkCoordLie5.basis i := by
  fin_cases i <;> simp

@[simp] theorem qzkBasis_repr_apply (x : qzkLieAlg) (i : Fin 5) :
    qzkBasis.repr x i = (qzkLieAlgEquivCoord x).v i := by
  simp [qzkBasis, QzkCoordLie5.basis]; rfl

/-- Dimension of `qzkLieAlg` is `5`. -/
theorem finrank_qzkLieAlg : Module.finrank ℝ qzkLieAlg = 5 := by
  rw [qzkLieAlgEquivCoord.toLinearEquiv.finrank_eq, QzkCoordLie5.toFunLinearEquiv.finrank_eq,
    Module.finrank_fin_fun]

/-- Membership characterization of `qzkLieAlg` as real linear combinations of `sX1..sX5`. -/
theorem mem_qzkLieAlg_iff (X : SmoothPdeVec3) :
    X ∈ qzkLieAlg ↔
      ∃ c₁ c₂ c₃ c₄ c₅ : ℝ, X = c₁ • sX1 + c₂ • sX2 + c₃ • sX3 + c₄ • sX4 + c₅ • sX5 := by
  rw [qzkLieAlg_eq_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.v 0, x.v 1, x.v 2, x.v 3, x.v 4, hx.symm⟩,
    fun ⟨c₁, c₂, c₃, c₄, c₅, hx⟩ ↦ ⟨⟨![c₁, c₂, c₃, c₄, c₅]⟩, hx.symm⟩⟩

/-- Equivalence between membership in `qzkLieAlg` and being an on-shell Lie point symmetry of
`qzkPde` on `Set.univ`. -/
theorem mem_qzkLieAlg_iff_isScalarPde3SymmetryOn (X : SmoothPdeVec3) :
    X ∈ qzkLieAlg ↔ IsScalarPde3SymmetryOn Set.univ X.val qzkPde := by
  rw [mem_qzkLieAlg_iff, isScalarPde3SymmetryOn_qzkPde_iff X.isSmooth]
  exact ⟨fun ⟨c₁, c₂, c₃, c₄, c₅, hx⟩ ↦ ⟨c₁, c₂, c₃, c₄, c₅, by
      simpa only [SmoothPdeVec3.add_val, SmoothPdeVec3.smul_val, sX1_val, sX2_val, sX3_val,
        sX4_val, sX5_val] using congrArg SmoothPdeVec3.val hx⟩,
    fun ⟨c₁, c₂, c₃, c₄, c₅, h⟩ ↦ ⟨c₁, c₂, c₃, c₄, c₅, SmoothPdeVec3.ext (by simpa using h)⟩⟩

/-- Complete `5 × 5` commutator table (`Table \ref{tab1}`) on the basis `qzkBasis`. -/
theorem qzk_table1 (i j : Fin 5) :
    ⁅qzkBasis i, qzkBasis j⁆ =
      match i, j with
      | 0, 3 => qzkBasis 2
      | 3, 0 => -qzkBasis 2
      | 0, 4 => (3 : ℝ) • qzkBasis 0
      | 4, 0 => (-3 : ℝ) • qzkBasis 0
      | 1, 4 => qzkBasis 1
      | 4, 1 => -qzkBasis 1
      | 2, 4 => qzkBasis 2
      | 4, 2 => -qzkBasis 2
      | 3, 4 => (-2 : ℝ) • qzkBasis 3
      | 4, 3 => (2 : ℝ) • qzkBasis 3
      | _, _ => 0 := by
  apply EquivLike.injective qzkLieAlgEquivCoord
  rw [LieEquiv.map_lie]
  fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

/-- First derived ideal characterization on `QzkCoordLie5`: `x ∈ [L, L]` iff `x.v 4 = 0`. -/
theorem mem_derivedSeries_one_qzkCoord_iff (x : QzkCoordLie5) :
    x ∈ LieAlgebra.derivedSeries ℝ QzkCoordLie5 1 ↔ x.v 4 = 0 := by
  constructor
  · intro hx
    have hx' : x ∈ (LieAlgebra.derivedSeries ℝ QzkCoordLie5 1).toSubmodule := hx
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
      (fun _ _ _ h1 ↦ by simp [h1]) hx'
    rintro _ ⟨_, -, _, -, rfl⟩; rfl
  · intro h4
    have hx : x = (x.v 0 / 3) • ⁅QzkCoordLie5.e1, QzkCoordLie5.e5⁆ +
        x.v 1 • ⁅QzkCoordLie5.e2, QzkCoordLie5.e5⁆ +
        x.v 2 • ⁅QzkCoordLie5.e3, QzkCoordLie5.e5⁆ +
        (-x.v 3 / 2) • ⁅QzkCoordLie5.e4, QzkCoordLie5.e5⁆ := by
      ext i; fin_cases i <;> simp [h4]
    rw [hx, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact add_mem (add_mem (add_mem
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial)))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial)))
      (Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie trivial trivial))

/-- Second derived ideal characterization on `QzkCoordLie5`:
`x ∈ [[L, L], [L, L]]` iff `x.v 0 = 0 ∧ x.v 1 = 0 ∧ x.v 3 = 0 ∧ x.v 4 = 0`. -/
theorem mem_derivedSeries_two_qzkCoord_iff (x : QzkCoordLie5) :
    x ∈ LieAlgebra.derivedSeries ℝ QzkCoordLie5 2 ↔
      x.v 0 = 0 ∧ x.v 1 = 0 ∧ x.v 3 = 0 ∧ x.v 4 = 0 := by
  constructor
  · intro hx
    have hx' : x ∈ (LieAlgebra.derivedSeries ℝ QzkCoordLie5 2).toSubmodule := hx
    rw [show (2 : ℕ) = 1 + 1 from rfl, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, ← LieAlgebra.derivedSeries_def,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ⟨hu0, hu1, hu3, hu4⟩ ⟨hw0, hw1, hw3, hw4⟩ ↦
        by simp [hu0, hu1, hu3, hu4, hw0, hw1, hw3, hw4])
      (fun _ _ _ ⟨hu0, hu1, hu3, hu4⟩ ↦ by simp [hu0, hu1, hu3, hu4]) hx'
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [(mem_derivedSeries_one_qzkCoord_iff a).mp ha,
      (mem_derivedSeries_one_qzkCoord_iff b).mp hb]
  · rintro ⟨h0, h1, h3, h4⟩
    have he1 : QzkCoordLie5.e1 ∈ LieAlgebra.derivedSeries ℝ QzkCoordLie5 1 :=
      (mem_derivedSeries_one_qzkCoord_iff _).mpr rfl
    have he4 : QzkCoordLie5.e4 ∈ LieAlgebra.derivedSeries ℝ QzkCoordLie5 1 :=
      (mem_derivedSeries_one_qzkCoord_iff _).mpr rfl
    have hx : x = x.v 2 • ⁅QzkCoordLie5.e1, QzkCoordLie5.e4⁆ := by
      ext i; fin_cases i <;> simp [h0, h1, h3, h4]
    rw [hx, show (2 : ℕ) = 1 + 1 from rfl, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, ← LieAlgebra.derivedSeries_def]
    exact Submodule.smul_mem _ _ (LieSubmodule.lie_mem_lie he1 he4)

/-- `qzkLieAlg` is solvable (of derived length `3`). -/
theorem isSolvable_qzkLieAlg : LieAlgebra.IsSolvable qzkLieAlg := by
  have hcoord : LieAlgebra.IsSolvable QzkCoordLie5 := by
    refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 3) ?_
    rw [show (3 : ℕ) = 2 + 1 from rfl, LieAlgebra.derivedSeries_def,
      LieAlgebra.derivedSeriesOfIdeal_succ, ← LieAlgebra.derivedSeries_def,
      LieSubmodule.lie_eq_bot_iff]
    intro x hx y hy
    obtain ⟨hx0, hx1, hx3, hx4⟩ := (mem_derivedSeries_two_qzkCoord_iff x).mp hx
    obtain ⟨hy0, hy1, hy3, hy4⟩ := (mem_derivedSeries_two_qzkCoord_iff y).mp hy
    ext i; fin_cases i <;> simp [hx0, hx1, hx3, hx4, hy0, hy1, hy3, hy4]
  exact (LieAlgebra.solvable_iff_equiv_solvable qzkLieAlgEquivCoord).mpr hcoord

/-- `qzkLieAlg` is not nilpotent. -/
theorem not_isNilpotent_qzkLieAlg : ¬ LieRing.IsNilpotent qzkLieAlg := by
  intro hnil
  have hcoord := (LieEquiv.nilpotent_iff_equiv_nilpotent qzkLieAlgEquivCoord).mp hnil
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℝ QzkCoordLie5 QzkCoordLie5).mp hcoord
  have hmem : ∀ n : ℕ, QzkCoordLie5.e1 ∈
      LieModule.lowerCentralSeries ℝ QzkCoordLie5 QzkCoordLie5 n := by
    intro n; induction n with
    | zero => trivial
    | succ n ih =>
      have heq : QzkCoordLie5.e1 = ⁅(-1 / 3 : ℝ) • QzkCoordLie5.e5, QzkCoordLie5.e1⁆ := by
        ext i; fin_cases i <;> simp
      rw [heq, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie trivial ih
  have h0 := hmem k
  rw [hk, LieSubmodule.mem_bot] at h0
  exact (one_ne_zero (α := ℝ)) (by simpa using congrFun (congrArg QzkCoordLie5.v h0) (0 : Fin 5))

/-! ### 3. Indecomposability, Errata #4a (`center = ⊥`), and 4D nilradical -/

/-- The center of `QzkCoordLie5` is trivial. -/
theorem center_qzkCoord_eq_bot : LieAlgebra.center ℝ QzkCoordLie5 = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [LieModule.mem_maxTrivSubmodule] at hx
  have h4 : x.v 4 = 0 := by
    simpa using congrFun (congrArg QzkCoordLie5.v (hx QzkCoordLie5.e2)) (1 : Fin 5)
  have he5 := hx QzkCoordLie5.e5
  have h0 : x.v 0 = 0 := by
    have h := congrFun (congrArg QzkCoordLie5.v he5) (0 : Fin 5); simp [h4] at h; linarith
  have h1 : x.v 1 = 0 := by simpa [h4] using congrFun (congrArg QzkCoordLie5.v he5) (1 : Fin 5)
  have h2 : x.v 2 = 0 := by simpa [h4] using congrFun (congrArg QzkCoordLie5.v he5) (2 : Fin 5)
  have h3 : x.v 3 = 0 := by
    have h := congrFun (congrArg QzkCoordLie5.v he5) (3 : Fin 5); simp [h4] at h; linarith
  rw [LieSubmodule.mem_bot]; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]

/-- The center of `qzkLieAlg` is trivial. -/
theorem center_qzkLieAlg_eq_bot : LieAlgebra.center ℝ qzkLieAlg = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [LieSubmodule.mem_bot]
  apply EquivLike.injective qzkLieAlgEquivCoord; rw [map_zero]
  have hmem : qzkLieAlgEquivCoord x ∈ LieAlgebra.center ℝ QzkCoordLie5 := by
    rw [LieModule.mem_maxTrivSubmodule] at hx ⊢; intro y
    simpa [LieEquiv.map_lie] using congrArg qzkLieAlgEquivCoord (hx (qzkLieAlgEquivCoord.symm y))
  rwa [center_qzkCoord_eq_bot, LieSubmodule.mem_bot] at hmem

/-- **Errata #4a (general form)**: `qzkLieAlg` cannot be isomorphic to `L₄ × ℝ` for ANY real
Lie algebra `L₄`, because `L₄ × ℝ` contains the nonzero central element `(0, 1)` whereas
`center ℝ qzkLieAlg = ⊥`. -/
theorem isEmpty_qzkLieAlg_equiv_prod_real (L₄ : Type*) [LieRing L₄] [LieAlgebra ℝ L₄] :
    IsEmpty (qzkLieAlg ≃ₗ⁅ℝ⁆ (L₄ × ℝ)) := by
  refine ⟨fun e ↦ ?_⟩
  have hmem : e.symm ((0 : L₄), (1 : ℝ)) ∈ LieAlgebra.center ℝ qzkLieAlg := by
    rw [LieModule.mem_maxTrivSubmodule]; intro y
    apply EquivLike.injective e
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero]
    exact Prod.ext (by simp) (by simp)
  rw [center_qzkLieAlg_eq_bot, LieSubmodule.mem_bot] at hmem
  have h10 : ((0 : L₄), (1 : ℝ)) = 0 := by simpa using congrArg e hmem
  exact (one_ne_zero (α := ℝ)) (congrArg Prod.snd h10)

/-- **Errata #4a (`MubarakzyanovA42 a ⊕ A₁`)**: `qzkLieAlg` is not isomorphic to
`MubarakzyanovA42 a × ℝ` for any `a : ℝ`. -/
theorem isEmpty_qzkLieAlg_equiv_mubarakzyanovA42_prod (a : ℝ) :
    IsEmpty (qzkLieAlg ≃ₗ⁅ℝ⁆ (MubarakzyanovA42 a × ℝ)) :=
  isEmpty_qzkLieAlg_equiv_prod_real (MubarakzyanovA42 a)

/-- **Errata #4a (`A_{3,2} ⊕ 2A₁`)**: `qzkLieAlg` is not isomorphic to
`LieAlgebra.JordanSolvable3Ext ℝ × ℝ`. -/
theorem isEmpty_qzkLieAlg_equiv_jordanSolvable3Ext_prod :
    IsEmpty (qzkLieAlg ≃ₗ⁅ℝ⁆ (LieAlgebra.JordanSolvable3Ext ℝ × ℝ)) :=
  isEmpty_qzkLieAlg_equiv_prod_real (LieAlgebra.JordanSolvable3Ext ℝ)

private lemma mem_derivedSeries_one_map {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) {x : L₁}
    (hx : x ∈ LieAlgebra.derivedSeries ℝ L₁ 1) :
    e x ∈ LieAlgebra.derivedSeries ℝ L₂ 1 := by
  have hx' : x ∈ (LieAlgebra.derivedSeries ℝ L₁ 1).toSubmodule := hx
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
  change e x ∈ (LieAlgebra.derivedSeries ℝ L₂ 1).toSubmodule
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span']
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simpa using add_mem h₁ h₂)
    (fun r _ _ h ↦ by simpa using Submodule.smul_mem _ r h) hx'
  rintro _ ⟨a, -, b, -, rfl⟩
  rw [LieEquiv.map_lie]
  exact Submodule.subset_span ⟨_, trivial, _, trivial, rfl⟩

private noncomputable def derivedCoordEquivHeisProd :
    (LieAlgebra.derivedSeries ℝ QzkCoordLie5 1) ≃ₗ⁅ℝ⁆ (TauCeti.heisenberg ℝ × ℝ) where
  toFun x := (x.1.v 0 • TauCeti.heisenbergX ℝ + x.1.v 3 • TauCeti.heisenbergY ℝ +
    x.1.v 2 • TauCeti.heisenbergZ ℝ, x.1.v 1)
  invFun p :=
    ⟨⟨![(p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1, p.2,
        (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2,
        (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2, 0]⟩,
      (mem_derivedSeries_one_qzkCoord_iff _).mpr rfl⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
    have hx4 := (mem_derivedSeries_one_qzkCoord_iff x).mp hx
    ext i; fin_cases i <;>
      simp [TauCeti.coe_heisenbergX, TauCeti.coe_heisenbergY, TauCeti.coe_heisenbergZ, hx4])
  right_inv := fun ⟨A, z⟩ ↦ Prod.ext (by
    simpa using (TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A).symm) rfl
  map_add' x y := Prod.ext (by simp [add_smul]; abel) rfl
  map_smul' r x := Prod.ext (by simp [smul_add, mul_smul]) rfl
  map_lie' {x y} := by
    have hx4 := (mem_derivedSeries_one_qzkCoord_iff x.1).mp x.2
    have hy4 := (mem_derivedSeries_one_qzkCoord_iff y.1).mp y.2
    have hbr : (⁅x, y⁆ : ↥(LieAlgebra.derivedSeries ℝ QzkCoordLie5 1)).1 = ⁅x.1, y.1⁆ := rfl
    refine Prod.ext ?_ (by rw [hbr]; simp [hx4, hy4])
    dsimp only; rw [hbr]
    simp [QzkCoordLie5.lie_v, hx4, hy4, add_lie, smul_lie, lie_add, lie_smul,
      TauCeti.heisenbergZ_lie, TauCeti.lie_heisenbergZ, TauCeti.lie_heisenbergX_heisenbergY,
      TauCeti.lie_heisenbergY_heisenbergX, sub_smul]
    module

/-- Explicit Lie algebra isomorphism from the 4D derived ideal of `qzkLieAlg` onto
`TauCeti.heisenberg ℝ × ℝ` (`A_{3,1} ⊕ A₁`). -/
noncomputable def derivedSeriesOneQzkEquivHeisenbergProd :
    (LieAlgebra.derivedSeries ℝ qzkLieAlg 1) ≃ₗ⁅ℝ⁆ (TauCeti.heisenberg ℝ × ℝ) :=
  LieEquiv.trans
    { toFun := fun x ↦ ⟨qzkLieAlgEquivCoord x.1, mem_derivedSeries_one_map qzkLieAlgEquivCoord x.2⟩
      invFun := fun y ↦ ⟨qzkLieAlgEquivCoord.symm y.1,
        mem_derivedSeries_one_map qzkLieAlgEquivCoord.symm y.2⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (qzkLieAlgEquivCoord.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (qzkLieAlgEquivCoord.apply_symm_apply y)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      map_lie' := fun {_ _} ↦ Subtype.ext (LieEquiv.map_lie _ _ _) }
    derivedCoordEquivHeisProd

/-- The 4D derived ideal of `qzkLieAlg` is nilpotent (isomorphic to `heisenberg ℝ × ℝ`). -/
theorem isNilpotent_derivedSeries_one_qzkLieAlg :
    LieRing.IsNilpotent (LieAlgebra.derivedSeries ℝ qzkLieAlg 1) :=
  (LieEquiv.nilpotent_iff_equiv_nilpotent derivedSeriesOneQzkEquivHeisenbergProd).mpr
    isNilpotent_heisenberg_prod_real

/-- Maximality of the 4D nilradical: any nilpotent ideal `I` of `qzkLieAlg` containing
`[qzkLieAlg, qzkLieAlg]` equals `[qzkLieAlg, qzkLieAlg]`. -/
theorem nilradical_maximality_qzkLieAlg (I : LieIdeal ℝ qzkLieAlg)
    (hle : LieAlgebra.derivedSeries ℝ qzkLieAlg 1 ≤ I) (hnil : LieRing.IsNilpotent I) :
    I = LieAlgebra.derivedSeries ℝ qzkLieAlg 1 := by
  refine le_antisymm (fun x hx ↦ ?_) hle
  by_contra hnot
  have hv4 : (qzkLieAlgEquivCoord x).v 4 ≠ 0 := fun hv4 ↦ hnot <| by
    have hmem := mem_derivedSeries_one_map qzkLieAlgEquivCoord.symm
      ((mem_derivedSeries_one_qzkCoord_iff _).mpr hv4)
    simpa using hmem
  have hq2 : qX2 ∈ I := by
    apply hle
    have hq2d : qX2 = ⁅qX2, qX5⁆ := by
      apply EquivLike.injective qzkLieAlgEquivCoord
      rw [LieEquiv.map_lie, qzkLieAlgEquivCoord_qX2, qzkLieAlgEquivCoord_qX5]
      ext i; fin_cases i <;> simp
    rw [hq2d, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℝ I I).mp hnil
  have hiter : ∀ n : ℕ, (⟨qX2, hq2⟩ : I) ∈ LieModule.lowerCentralSeries ℝ I I n := by
    intro n; induction n with
    | zero => trivial
    | succ n ih =>
      let c : ℝ := -((qzkLieAlgEquivCoord x).v 4)⁻¹
      have hbr : (⟨qX2, hq2⟩ : I) = ⁅c • (⟨x, hx⟩ : I), (⟨qX2, hq2⟩ : I)⁆ := by
        apply Subtype.ext; apply EquivLike.injective qzkLieAlgEquivCoord
        change qzkLieAlgEquivCoord qX2 = qzkLieAlgEquivCoord ⁅c • x, qX2⁆
        rw [LieEquiv.map_lie, map_smul, qzkLieAlgEquivCoord_qX2]
        ext i; fin_cases i <;> simp [c]
        field_simp [hv4]
      rw [hbr, LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie trivial ih
  have h0 := hiter k
  rw [hk, LieSubmodule.mem_bot] at h0
  have h1 := congrArg (fun z : I ↦ (qzkLieAlgEquivCoord z.1).v 1) h0
  simp at h1

end Papers.arxiv_2107_01647

