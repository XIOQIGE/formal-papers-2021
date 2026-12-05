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

public import Papers.arxiv_2107_01647.Generators
public import Papers.arxiv_2107_01647.SolvableModels

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Symmetry Lie Algebras, Structure Theory, and Mubarakzyanov Non-Isomorphisms

Concrete `LieSubalgebra ℝ SmoothPdeVec3` realizations, commutator tables, explicit coordinate Lie
algebra equivalences, and Mubarakzyanov non-isomorphism refutations for Section 4 (Cases A–E) of
Paliathanasis and Leach (`arXiv:2107.01647v1`), built on `SolvableModels`.

## Main declarations

- `trans_brackets`, `caseA_brackets`, `caseB_brackets`, `caseC_brackets`, `caseD_brackets`,
  `caseE_brackets`: commutator relations for the universal `3A₁` algebra and Cases A–E.
- `transLieAlg`, `caseALieAlg`, `caseBLieAlg`, `caseCLieAlg`, `caseDLieAlg`, `caseELieAlg`:
  concrete `LieSubalgebra ℝ SmoothPdeVec3` realizations, generator memberships, and dimensions.
- `transLieAlgEquiv`, `caseAEquivDiagScaleProd`, `caseBEquivDiagScale`, `caseCEquivDiagScale`,
  `caseCEquivCaseB`, `caseDEquivDiagScale`, `caseDEquivCaseB`, `caseEEquivHeisenbergProd`:
  explicit Lie algebra isomorphisms to `Fin 3 → ℝ`, `DiagScaleLie4 × ℝ`, `DiagScaleLie4`, and
  `TauCeti.heisenberg ℝ × ℝ`, together with `case{A,B,C,D,E}_symm_apply_val` evaluation lemmas.
- `not_nonempty_caseA_equiv_heisenberg_prod`, `not_nonempty_caseA_equiv_mubarakzyanovA42_prod`,
  `not_nonempty_caseA_equiv_jordanSolvable3Ext_prod`, `not_nonempty_caseB_equiv_jordanSolvable3Ext`,
  `not_nonempty_caseB_equiv_mubarakzyanovA42`, `not_nonempty_caseE_equiv_mubarakzyanovA42`,
  `not_nonempty_caseE_equiv_caseB`: Mubarakzyanov structure non-isomorphisms (Errata #4b–c).

## Source correspondence

- `main.tex`, Section 4 (`\label{sec4}`, Proposition 1, Table
  `\label{tabf}`, lines 406–454), Case A (lines 460–514, Table `\label{tab3}`), Case B
  (lines 545–588, Table `\label{tabb1}`), Case C (lines 617–654, Table `\label{tabc1}`), Case D
  (lines 683–695), and Case E (lines 696–707).

## Formalization Notes

Provides the genuine-carrier non-isomorphism refutations for the Section 4 Mubarakzyanov algebra
identifications and Section 4.5's `X_5` claim (`sX5_not_mem_caseELieAlg`); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_01647

open Module

attribute [scoped instance 100] LieRing.ofAssociativeRing

private lemma real_lie_eq_zero (a b : ℝ) : ⁅a, b⁆ = 0 := by
  change a * b - b * a = 0; ring

private lemma prod_fst_bracket {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    (p q : L₁ × L₂) : (⁅p, q⁆).1 = ⁅p.1, q.1⁆ := rfl

private lemma prod_snd_bracket {L₁ L₂ : Type*} [LieRing L₁] [LieRing L₂]
    (p q : L₁ × L₂) : (⁅p, q⁆).2 = ⁅p.2, q.2⁆ := rfl

/-! ### 1. Commutator relations for `3A₁` and Cases A–E -/

/-- Commutator relations among `sX1`, `sX2`, `sX3` (`3A₁` translation algebra). -/
theorem trans_brackets : ⁅sX1, sX2⁆ = 0 ∧ ⁅sX1, sX3⁆ = 0 ∧ ⁅sX2, sX3⁆ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sX1_eq, sX2_eq, sX3_eq, lie_mkAffineSmooth, SmoothPdeVec3.ext_iff]

/-- Commutator relations for Case A (`Table \ref{tab3}`, general `u₀`). -/
theorem caseA_brackets (u₀ : ℝ) :
    ⁅sX1, sX4A⁆ = 0 ∧ ⁅sX2, sX4A⁆ = 0 ∧ ⁅sX3, sX4A⁆ = 0 ∧ ⁅sX5A u₀, sX4A⁆ = 0 ∧
    ⁅sX1, sX5A u₀⁆ = (3 : ℝ) • sX1 + (2 * u₀) • sX3 ∧
    ⁅sX2, sX5A u₀⁆ = sX2 ∧ ⁅sX3, sX5A u₀⁆ = sX3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sX1_eq, sX2_eq, sX3_eq, sX4A_eq, sX5A_eq, lie_mkAffineSmooth,
      mkAffineSmooth_add, mkAffineSmooth_smul, SmoothPdeVec3.ext_iff]

/-- Commutator relations for Case B (`Table \ref{tabb1}`). -/
theorem caseB_brackets (μ u₀ : ℝ) :
    ⁅sX1, sX4B μ u₀⁆ = (3 : ℝ) • sX1 + (2 * u₀) • sX3 ∧
    ⁅sX2, sX4B μ u₀⁆ = sX2 ∧ ⁅sX3, sX4B μ u₀⁆ = sX3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sX1_eq, sX2_eq, sX3_eq, sX4B_eq, lie_mkAffineSmooth,
      mkAffineSmooth_add, mkAffineSmooth_smul]

/-- Commutator relations for Case C (`Table \ref{tabc1}`). -/
theorem caseC_brackets (κ u₀ : ℝ) :
    ⁅sX1, sX4C κ u₀⁆ = (6 * κ) • sX1 + (4 * κ * u₀ - 1) • sX3 ∧
    ⁅sX2, sX4C κ u₀⁆ = (2 * κ) • sX2 ∧ ⁅sX3, sX4C κ u₀⁆ = (2 * κ) • sX3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sX1_eq, sX2_eq, sX3_eq, sX4C_eq, lie_mkAffineSmooth,
      mkAffineSmooth_add, mkAffineSmooth_smul, mkAffineSmooth_eq_iff]
  ring

/-- Commutator relations for Case D (Section 4.4, identical to `Table \ref{tabb1}`). -/
theorem caseD_brackets (μ u₀ : ℝ) :
    ⁅sX1, sX4D μ u₀⁆ = (3 : ℝ) • sX1 + (2 * u₀) • sX3 ∧
    ⁅sX2, sX4D μ u₀⁆ = sX2 ∧ ⁅sX3, sX4D μ u₀⁆ = sX3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sX1_eq, sX2_eq, sX3_eq, sX4D_eq, lie_mkAffineSmooth,
      mkAffineSmooth_add, mkAffineSmooth_smul]

/-- Commutator relations for Case E (Section 4.5). -/
theorem caseE_brackets :
    ⁅sX1, sX4E⁆ = sX3 ∧ ⁅sX2, sX4E⁆ = 0 ∧ ⁅sX3, sX4E⁆ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sX1_eq, sX2_eq, sX3_eq, sX4E_eq, lie_mkAffineSmooth, SmoothPdeVec3.ext_iff]

/-! ### 2. Concrete symmetry `LieSubalgebra ℝ SmoothPdeVec3` constructions and equivalences -/

/-- Universal 3-dimensional abelian translation subalgebra `3A₁ = span {sX1, sX2, sX3}`. -/
noncomputable def transLieAlg : LieSubalgebra ℝ SmoothPdeVec3 :=
  LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3}

theorem transLieAlg_def :
    transLieAlg = LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3} := by rfl

@[simp] theorem sX1_mem_transLieAlg : sX1 ∈ transLieAlg :=
  LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX2_mem_transLieAlg : sX2 ∈ transLieAlg :=
  LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX3_mem_transLieAlg : sX3 ∈ transLieAlg :=
  LieSubalgebra.subset_lieSpan (by simp)

private noncomputable def transHom : (Fin 3 → ℝ) →ₗ⁅ℝ⁆ SmoothPdeVec3 where
  toFun c := c 0 • sX1 + c 1 • sX2 + c 2 • sX3
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]
  map_lie' {x y} := by
    have ⟨h12, h13, h23⟩ := trans_brackets
    have h21 : ⁅sX2, sX1⁆ = 0 := by rw [← lie_skew, h12, neg_zero]
    have h31 : ⁅sX3, sX1⁆ = 0 := by rw [← lie_skew, h13, neg_zero]
    have h32 : ⁅sX3, sX2⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
    have hxy : ⁅x, y⁆ = 0 := by ext i; exact real_lie_eq_zero _ _
    rw [hxy]
    simp only [Pi.zero_apply, zero_smul, add_zero, add_lie, lie_add, smul_lie, lie_smul,
      lie_self, h12, h13, h23, h21, h31, h32, smul_zero]

private lemma transHom_injective : Function.Injective transHom := by
  intro x y h
  have hc : mkAffineSmooth 0 (x 0) 0 (x 1) 0 0 (x 2) 0 0 =
      mkAffineSmooth 0 (y 0) 0 (y 1) 0 0 (y 2) 0 0 := by
    simpa [transHom, sX1_eq, sX2_eq, sX3_eq, mkAffineSmooth_smul, mkAffineSmooth_add] using h
  obtain ⟨-, h0, -, h1, -, -, h2, -, -⟩ := mkAffineSmooth_eq_iff.mp hc
  ext i; fin_cases i <;> assumption

private lemma transLieAlg_eq_range : transLieAlg = transHom.range := by
  rw [transLieAlg_def]
  refine le_antisymm (LieSubalgebra.lieSpan_le.mpr ?_) ?_
  · rintro _ (rfl | rfl | rfl)
    · exact ⟨![1, 0, 0], by simp [transHom]⟩
    · exact ⟨![0, 1, 0], by simp [transHom]⟩
    · exact ⟨![0, 0, 1], by simp [transHom]⟩
  · rintro _ ⟨c, rfl⟩
    have h1 : sX1 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3} :=
      LieSubalgebra.subset_lieSpan (by simp)
    have h2 : sX2 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3} :=
      LieSubalgebra.subset_lieSpan (by simp)
    have h3 : sX3 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3} :=
      LieSubalgebra.subset_lieSpan (by simp)
    exact add_mem (add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2))
      (Submodule.smul_mem _ _ h3)

/-- Lie algebra isomorphism `transLieAlg ≃ₗ⁅ℝ⁆ (Fin 3 → ℝ)` (`3A₁`). -/
noncomputable def transLieAlgEquiv : transLieAlg ≃ₗ⁅ℝ⁆ (Fin 3 → ℝ) :=
  (LieEquiv.ofEq transLieAlg transHom.range (SetLike.coe_set_eq.mpr transLieAlg_eq_range)).trans
    (LieEquiv.ofInjective transHom transHom_injective).symm

/-- Basis `(sX1, sX2, sX3)` of `transLieAlg`. -/
noncomputable def transBasis : Basis (Fin 3) ℝ transLieAlg :=
  Basis.ofEquivFun transLieAlgEquiv.toLinearEquiv

/-- `transLieAlg` has dimension `3` (`3A₁`). -/
theorem finrank_transLieAlg : finrank ℝ transLieAlg = 3 := by
  rw [transLieAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- `transLieAlg` is abelian (`3A₁`). -/
theorem isLieAbelian_transLieAlg : IsLieAbelian transLieAlg := by
  constructor; intro x y
  apply EquivLike.injective transLieAlgEquiv
  rw [LieEquiv.map_lie, map_zero]
  ext i; exact real_lie_eq_zero _ _

private noncomputable def diagToSmooth (shift : ℝ) (X4 : SmoothPdeVec3)
    (h14 : ⁅sX1, X4⁆ = (3 : ℝ) • sX1 + (2 * shift) • sX3)
    (h24 : ⁅sX2, X4⁆ = sX2) (h34 : ⁅sX3, X4⁆ = sX3) : DiagScaleLie4 →ₗ⁅ℝ⁆ SmoothPdeVec3 where
  toFun x := x.v 0 • (sX1 + shift • sX3) + x.v 1 • sX2 + x.v 2 • sX3 + x.v 3 • X4
  map_add' x y := by simp only [SemidirectLie4.add_v, Pi.add_apply, add_smul]; abel
  map_smul' r x := by
    simp only [SemidirectLie4.smul_v, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
      mul_smul]
  map_lie' {x y} := by
    have ⟨h12, h13, h23⟩ := trans_brackets
    have h21 : ⁅sX2, sX1⁆ = 0 := by rw [← lie_skew, h12, neg_zero]
    have h31 : ⁅sX3, sX1⁆ = 0 := by rw [← lie_skew, h13, neg_zero]
    have h32 : ⁅sX3, sX2⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
    have h41 : ⁅X4, sX1⁆ = -((3 : ℝ) • sX1 + (2 * shift) • sX3) := by rw [← lie_skew, h14]
    have h42 : ⁅X4, sX2⁆ = -sX2 := by rw [← lie_skew, h24]
    have h43 : ⁅X4, sX3⁆ = -sX3 := by rw [← lie_skew, h34]
    have hv0 : ⁅x, y⁆.v 0 = 3 * (x.v 0 * y.v 3 - x.v 3 * y.v 0) := by simp [SemidirectLie4.lie_v]
    have hv1 : ⁅x, y⁆.v 1 = x.v 1 * y.v 3 - x.v 3 * y.v 1 := by simp [SemidirectLie4.lie_v]
    have hv2 : ⁅x, y⁆.v 2 = x.v 2 * y.v 3 - x.v 3 * y.v 2 := by simp [SemidirectLie4.lie_v]
    have hv3 : ⁅x, y⁆.v 3 = 0 := by simp [SemidirectLie4.lie_v]
    rw [hv0, hv1, hv2, hv3]
    simp only [zero_smul, add_zero, add_lie, lie_add, smul_lie, lie_smul, lie_self,
      h12, h13, h23, h21, h31, h32, h14, h24, h34, h41, h42, h43, smul_zero]
    module

private lemma lieSpan_four_eq_diagRange (shift : ℝ) (X4 : SmoothPdeVec3)
    (h14 : ⁅sX1, X4⁆ = (3 : ℝ) • sX1 + (2 * shift) • sX3)
    (h24 : ⁅sX2, X4⁆ = sX2) (h34 : ⁅sX3, X4⁆ = sX3) :
    LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, X4} =
      (diagToSmooth shift X4 h14 h24 h34).range := by
  refine le_antisymm (LieSubalgebra.lieSpan_le.mpr ?_) ?_
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact ⟨⟨![1, 0, -shift, 0]⟩, by simp [diagToSmooth]⟩
    · exact ⟨SemidirectLie4.e2, by simp [diagToSmooth]⟩
    · exact ⟨SemidirectLie4.e3, by simp [diagToSmooth]⟩
    · exact ⟨SemidirectLie4.e4, by simp [diagToSmooth]⟩
  · rintro _ ⟨x, rfl⟩
    have h1 : sX1 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, X4} :=
      LieSubalgebra.subset_lieSpan (by simp)
    have h2 : sX2 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, X4} :=
      LieSubalgebra.subset_lieSpan (by simp)
    have h3 : sX3 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, X4} :=
      LieSubalgebra.subset_lieSpan (by simp)
    have h4 : X4 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, X4} :=
      LieSubalgebra.subset_lieSpan (by simp)
    exact add_mem
      (add_mem (add_mem (Submodule.smul_mem _ _ (add_mem h1 (Submodule.smul_mem _ _ h3)))
        (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3))
      (Submodule.smul_mem _ _ h4)

private lemma diagToSmooth_injective_of_eq {shift : ℝ} {X4 : SmoothPdeVec3}
    {a₀ a₁ a₂ c₂ α β : ℝ} (ha₀ : a₀ ≠ 0)
    (hX4 : X4 = mkAffineSmooth a₀ 0 a₁ 0 a₂ c₂ 0 α β)
    (h14 : ⁅sX1, X4⁆ = (3 : ℝ) • sX1 + (2 * shift) • sX3)
    (h24 : ⁅sX2, X4⁆ = sX2) (h34 : ⁅sX3, X4⁆ = sX3) :
    Function.Injective (diagToSmooth shift X4 h14 h24 h34) := by
  intro x y h
  have hc : mkAffineSmooth (x.v 3 * a₀) (x.v 0) (x.v 3 * a₁) (x.v 1) (x.v 3 * a₂) (x.v 3 * c₂)
        (x.v 0 * shift + x.v 2) (x.v 3 * α) (x.v 3 * β) =
      mkAffineSmooth (y.v 3 * a₀) (y.v 0) (y.v 3 * a₁) (y.v 1) (y.v 3 * a₂) (y.v 3 * c₂)
        (y.v 0 * shift + y.v 2) (y.v 3 * α) (y.v 3 * β) := by
    simpa [diagToSmooth, hX4, sX1_eq, sX2_eq, sX3_eq, mkAffineSmooth_smul,
      mkAffineSmooth_add] using h
  obtain ⟨ha, h0, -, h1, -, -, h2, -, -⟩ := mkAffineSmooth_eq_iff.mp hc
  have h3 : x.v 3 = y.v 3 := mul_right_cancel₀ ha₀ ha
  have hv2 : x.v 2 = y.v 2 := by rw [h0] at h2; linarith
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact hv2
  · exact h3

/-- Case B 4-dimensional symmetry Lie subalgebra `span {sX1, sX2, sX3, sX4B μ u₀}`. -/
noncomputable def caseBLieAlg (μ u₀ : ℝ) : LieSubalgebra ℝ SmoothPdeVec3 :=
  LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4B μ u₀}

theorem caseBLieAlg_def (μ u₀ : ℝ) :
    caseBLieAlg μ u₀ = LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4B μ u₀} := by
  rfl

@[simp] theorem sX1_mem_caseBLieAlg (μ u₀ : ℝ) : sX1 ∈ caseBLieAlg μ u₀ := by
  rw [caseBLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX2_mem_caseBLieAlg (μ u₀ : ℝ) : sX2 ∈ caseBLieAlg μ u₀ := by
  rw [caseBLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX3_mem_caseBLieAlg (μ u₀ : ℝ) : sX3 ∈ caseBLieAlg μ u₀ := by
  rw [caseBLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX4B_mem_caseBLieAlg (μ u₀ : ℝ) : sX4B μ u₀ ∈ caseBLieAlg μ u₀ := by
  rw [caseBLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)

/-- Explicit Lie algebra isomorphism `caseBLieAlg μ u₀ ≃ₗ⁅ℝ⁆ DiagScaleLie4`
(`A_{4,5}^{1/3,1/3}`). -/
noncomputable def caseBEquivDiagScale (μ u₀ : ℝ) : caseBLieAlg μ u₀ ≃ₗ⁅ℝ⁆ DiagScaleLie4 :=
  have hb := caseB_brackets μ u₀
  (LieEquiv.ofEq _ _ (SetLike.coe_set_eq.mpr
    (caseBLieAlg_def μ u₀ ▸ lieSpan_four_eq_diagRange u₀ (sX4B μ u₀) hb.1 hb.2.1 hb.2.2))).trans
    (LieEquiv.ofInjective _
      (diagToSmooth_injective_of_eq (by norm_num) (sX4B_eq μ u₀) hb.1 hb.2.1 hb.2.2)).symm

theorem caseB_symm_apply_val (μ u₀ : ℝ) (v : DiagScaleLie4) :
    ((caseBEquivDiagScale μ u₀).symm v : SmoothPdeVec3) =
      v.v 0 • (sX1 + u₀ • sX3) + v.v 1 • sX2 + v.v 2 • sX3 + v.v 3 • sX4B μ u₀ := by
  simp only [caseBEquivDiagScale, LieEquiv.symm_trans, LieEquiv.trans_apply,
    LieEquiv.symm_symm]
  rfl

@[simp] theorem caseBEquivDiagScale_sX1 (μ u₀ : ℝ) :
    caseBEquivDiagScale μ u₀ ⟨sX1, sX1_mem_caseBLieAlg μ u₀⟩ = ⟨![1, 0, -u₀, 0]⟩ := by
  apply EquivLike.injective (caseBEquivDiagScale μ u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseB_symm_apply_val]
  simp

@[simp] theorem caseBEquivDiagScale_sX2 (μ u₀ : ℝ) :
    caseBEquivDiagScale μ u₀ ⟨sX2, sX2_mem_caseBLieAlg μ u₀⟩ = SemidirectLie4.e2 := by
  apply EquivLike.injective (caseBEquivDiagScale μ u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseB_symm_apply_val]
  simp

@[simp] theorem caseBEquivDiagScale_sX3 (μ u₀ : ℝ) :
    caseBEquivDiagScale μ u₀ ⟨sX3, sX3_mem_caseBLieAlg μ u₀⟩ = SemidirectLie4.e3 := by
  apply EquivLike.injective (caseBEquivDiagScale μ u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseB_symm_apply_val]
  simp

@[simp] theorem caseBEquivDiagScale_sX4B (μ u₀ : ℝ) :
    caseBEquivDiagScale μ u₀ ⟨sX4B μ u₀, sX4B_mem_caseBLieAlg μ u₀⟩ = SemidirectLie4.e4 := by
  apply EquivLike.injective (caseBEquivDiagScale μ u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseB_symm_apply_val]
  simp

@[simp] theorem caseBEquivDiagScale_symm_e2 (μ u₀ : ℝ) :
    ((caseBEquivDiagScale μ u₀).symm SemidirectLie4.e2 : SmoothPdeVec3) = sX2 := by
  rw [caseB_symm_apply_val]; simp

@[simp] theorem caseBEquivDiagScale_symm_e3 (μ u₀ : ℝ) :
    ((caseBEquivDiagScale μ u₀).symm SemidirectLie4.e3 : SmoothPdeVec3) = sX3 := by
  rw [caseB_symm_apply_val]; simp

@[simp] theorem caseBEquivDiagScale_symm_e4 (μ u₀ : ℝ) :
    ((caseBEquivDiagScale μ u₀).symm SemidirectLie4.e4 : SmoothPdeVec3) = sX4B μ u₀ := by
  rw [caseB_symm_apply_val]; simp

/-- Case C 4-dimensional symmetry Lie subalgebra `span {sX1, sX2, sX3, sX4C κ u₀}` (`κ ≠ 0`). -/
noncomputable def caseCLieAlg (κ : ℝ) (_hκ : κ ≠ 0) (u₀ : ℝ) : LieSubalgebra ℝ SmoothPdeVec3 :=
  LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4C κ u₀}

theorem caseCLieAlg_def (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    caseCLieAlg κ hκ u₀ = LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4C κ u₀} := by
  rfl

@[simp] theorem sX1_mem_caseCLieAlg (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    sX1 ∈ caseCLieAlg κ hκ u₀ := by
  rw [caseCLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX2_mem_caseCLieAlg (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    sX2 ∈ caseCLieAlg κ hκ u₀ := by
  rw [caseCLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX3_mem_caseCLieAlg (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    sX3 ∈ caseCLieAlg κ hκ u₀ := by
  rw [caseCLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX4C_mem_caseCLieAlg (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    sX4C κ u₀ ∈ caseCLieAlg κ hκ u₀ := by
  rw [caseCLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)

/-- Explicit Lie algebra isomorphism `caseCLieAlg κ hκ u₀ ≃ₗ⁅ℝ⁆ DiagScaleLie4`. -/
noncomputable def caseCEquivDiagScale (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    caseCLieAlg κ hκ u₀ ≃ₗ⁅ℝ⁆ DiagScaleLie4 := by
  have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ
  have hc := caseC_brackets κ u₀
  let X4 : SmoothPdeVec3 := (2 * κ)⁻¹ • sX4C κ u₀
  have h14 : ⁅sX1, X4⁆ = (3 : ℝ) • sX1 + (2 * (u₀ - 1 / (4 * κ))) • sX3 := by
    simp only [X4, lie_smul, hc.1, smul_add, smul_smul]; congr 1
    · congr 1; field_simp [hκ]; ring
    · congr 1; field_simp [hκ]; ring
  have h24 : ⁅sX2, X4⁆ = sX2 := by
    simp only [X4, lie_smul, hc.2.1, smul_smul, inv_mul_cancel₀ h2κ, one_smul]
  have h34 : ⁅sX3, X4⁆ = sX3 := by
    simp only [X4, lie_smul, hc.2.2, smul_smul, inv_mul_cancel₀ h2κ, one_smul]
  have hspan : caseCLieAlg κ hκ u₀ = LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, X4} := by
    rw [caseCLieAlg_def]
    refine le_antisymm (LieSubalgebra.lieSpan_le.mpr ?_) (LieSubalgebra.lieSpan_le.mpr ?_)
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact LieSubalgebra.subset_lieSpan (by simp)
      · exact LieSubalgebra.subset_lieSpan (by simp)
      · exact LieSubalgebra.subset_lieSpan (by simp)
      · have hX4 : X4 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, X4} :=
          LieSubalgebra.subset_lieSpan (by simp)
        have h2X4 : (2 * κ) • X4 = sX4C κ u₀ := by
          simp only [X4, smul_smul, mul_inv_cancel₀ h2κ, one_smul]
        rw [← h2X4]
        exact Submodule.smul_mem _ (2 * κ) hX4
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact LieSubalgebra.subset_lieSpan (by simp)
      · exact LieSubalgebra.subset_lieSpan (by simp)
      · exact LieSubalgebra.subset_lieSpan (by simp)
      · exact Submodule.smul_mem _ _ (LieSubalgebra.subset_lieSpan (by simp))
  have hX4eq : X4 = mkAffineSmooth 3 0 1 0 1 (2 * (u₀ - 1 / (4 * κ))) 0 (-1) (-(2 * κ)⁻¹) := by
    simp only [X4, sX4C_eq, mkAffineSmooth_smul, mkAffineSmooth_eq_iff]
    refine ⟨?_, by simp, ?_, by simp, ?_, ?_, by simp, ?_, by ring⟩
    · field_simp [hκ]; ring
    · exact inv_mul_cancel₀ h2κ
    · exact inv_mul_cancel₀ h2κ
    · field_simp [hκ]; ring
    · field_simp [hκ]
  exact (LieEquiv.ofEq _ _
      (SetLike.coe_set_eq.mpr (hspan.trans (lieSpan_four_eq_diagRange _ X4 h14 h24 h34)))).trans
    (LieEquiv.ofInjective _ (diagToSmooth_injective_of_eq (by norm_num) hX4eq h14 h24 h34)).symm

theorem caseC_symm_apply_val (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) (v : DiagScaleLie4) :
    ((caseCEquivDiagScale κ hκ u₀).symm v : SmoothPdeVec3) =
      v.v 0 • (sX1 + (u₀ - 1 / (4 * κ)) • sX3) + v.v 1 • sX2 + v.v 2 • sX3 +
        v.v 3 • ((2 * κ)⁻¹ • sX4C κ u₀) := by
  simp only [caseCEquivDiagScale, LieEquiv.symm_trans, LieEquiv.trans_apply,
    LieEquiv.symm_symm]
  rfl

@[simp] theorem caseCEquivDiagScale_sX1 (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    caseCEquivDiagScale κ hκ u₀ ⟨sX1, sX1_mem_caseCLieAlg κ hκ u₀⟩ =
      ⟨![1, 0, -(u₀ - 1 / (4 * κ)), 0]⟩ := by
  apply EquivLike.injective (caseCEquivDiagScale κ hκ u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseC_symm_apply_val]
  simp; module

@[simp] theorem caseCEquivDiagScale_sX2 (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    caseCEquivDiagScale κ hκ u₀ ⟨sX2, sX2_mem_caseCLieAlg κ hκ u₀⟩ = SemidirectLie4.e2 := by
  apply EquivLike.injective (caseCEquivDiagScale κ hκ u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseC_symm_apply_val]
  simp

@[simp] theorem caseCEquivDiagScale_sX3 (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    caseCEquivDiagScale κ hκ u₀ ⟨sX3, sX3_mem_caseCLieAlg κ hκ u₀⟩ = SemidirectLie4.e3 := by
  apply EquivLike.injective (caseCEquivDiagScale κ hκ u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseC_symm_apply_val]
  simp

@[simp] theorem caseCEquivDiagScale_sX4C (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    caseCEquivDiagScale κ hκ u₀ ⟨sX4C κ u₀, sX4C_mem_caseCLieAlg κ hκ u₀⟩ =
      (2 * κ) • SemidirectLie4.e4 := by
  have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ
  apply EquivLike.injective (caseCEquivDiagScale κ hκ u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseC_symm_apply_val]
  simp only [Fin.isValue, SemidirectLie4.smul_v, SemidirectLie4.e4_v, Nat.succ_eq_add_one,
    Nat.reduceAdd, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero, one_div,
    mul_inv_rev, smul_add, zero_smul, smul_smul, zero_mul, add_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_one, zero_add]
  rw [show 2 * κ * (κ⁻¹ * 2⁻¹) = 1 by field_simp [hκ], one_smul]

/-- Case D 4-dimensional symmetry Lie subalgebra `span {sX1, sX2, sX3, sX4D μ u₀}` (`μ ≠ 0`). -/
noncomputable def caseDLieAlg (μ u₀ : ℝ) (_hμ : μ ≠ 0) : LieSubalgebra ℝ SmoothPdeVec3 :=
  LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4D μ u₀}

theorem caseDLieAlg_def (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    caseDLieAlg μ u₀ hμ = LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4D μ u₀} := by
  rfl

@[simp] theorem sX1_mem_caseDLieAlg (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    sX1 ∈ caseDLieAlg μ u₀ hμ := by
  rw [caseDLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX2_mem_caseDLieAlg (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    sX2 ∈ caseDLieAlg μ u₀ hμ := by
  rw [caseDLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX3_mem_caseDLieAlg (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    sX3 ∈ caseDLieAlg μ u₀ hμ := by
  rw [caseDLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX4D_mem_caseDLieAlg (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    sX4D μ u₀ ∈ caseDLieAlg μ u₀ hμ := by
  rw [caseDLieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)

/-- Explicit Lie algebra isomorphism `caseDLieAlg μ u₀ hμ ≃ₗ⁅ℝ⁆ DiagScaleLie4`. -/
noncomputable def caseDEquivDiagScale (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    caseDLieAlg μ u₀ hμ ≃ₗ⁅ℝ⁆ DiagScaleLie4 :=
  have hd := caseD_brackets μ u₀
  (LieEquiv.ofEq _ _ (SetLike.coe_set_eq.mpr
    (caseDLieAlg_def μ u₀ hμ ▸
      lieSpan_four_eq_diagRange u₀ (sX4D μ u₀) hd.1 hd.2.1 hd.2.2))).trans
    (LieEquiv.ofInjective _
      (diagToSmooth_injective_of_eq (by norm_num) (sX4D_eq μ u₀) hd.1 hd.2.1 hd.2.2)).symm

theorem caseD_symm_apply_val (μ u₀ : ℝ) (hμ : μ ≠ 0) (v : DiagScaleLie4) :
    ((caseDEquivDiagScale μ u₀ hμ).symm v : SmoothPdeVec3) =
      v.v 0 • (sX1 + u₀ • sX3) + v.v 1 • sX2 + v.v 2 • sX3 + v.v 3 • sX4D μ u₀ := by
  simp only [caseDEquivDiagScale, LieEquiv.symm_trans, LieEquiv.trans_apply,
    LieEquiv.symm_symm]
  rfl

@[simp] theorem caseDEquivDiagScale_sX1 (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    caseDEquivDiagScale μ u₀ hμ ⟨sX1, sX1_mem_caseDLieAlg μ u₀ hμ⟩ = ⟨![1, 0, -u₀, 0]⟩ := by
  apply EquivLike.injective (caseDEquivDiagScale μ u₀ hμ).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseD_symm_apply_val]
  simp

@[simp] theorem caseDEquivDiagScale_sX2 (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    caseDEquivDiagScale μ u₀ hμ ⟨sX2, sX2_mem_caseDLieAlg μ u₀ hμ⟩ = SemidirectLie4.e2 := by
  apply EquivLike.injective (caseDEquivDiagScale μ u₀ hμ).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseD_symm_apply_val]
  simp

@[simp] theorem caseDEquivDiagScale_sX3 (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    caseDEquivDiagScale μ u₀ hμ ⟨sX3, sX3_mem_caseDLieAlg μ u₀ hμ⟩ = SemidirectLie4.e3 := by
  apply EquivLike.injective (caseDEquivDiagScale μ u₀ hμ).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseD_symm_apply_val]
  simp

@[simp] theorem caseDEquivDiagScale_sX4D (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    caseDEquivDiagScale μ u₀ hμ ⟨sX4D μ u₀, sX4D_mem_caseDLieAlg μ u₀ hμ⟩ =
      SemidirectLie4.e4 := by
  apply EquivLike.injective (caseDEquivDiagScale μ u₀ hμ).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseD_symm_apply_val]
  simp

/-- Explicit Lie algebra isomorphism `caseDLieAlg μ u₀ hμ ≃ₗ⁅ℝ⁆ caseBLieAlg μ u₀`. -/
noncomputable def caseDEquivCaseB (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    caseDLieAlg μ u₀ hμ ≃ₗ⁅ℝ⁆ caseBLieAlg μ u₀ :=
  (caseDEquivDiagScale μ u₀ hμ).trans (caseBEquivDiagScale μ u₀).symm

/-- Explicit Lie algebra isomorphism
`caseCLieAlg κ hκ u₀ ≃ₗ⁅ℝ⁆ caseBLieAlg μ (u₀ - 1 / (4 * κ))`. -/
noncomputable def caseCEquivCaseB (κ : ℝ) (hκ : κ ≠ 0) (μ u₀ : ℝ) :
    caseCLieAlg κ hκ u₀ ≃ₗ⁅ℝ⁆ caseBLieAlg μ (u₀ - 1 / (4 * κ)) :=
  (caseCEquivDiagScale κ hκ u₀).trans (caseBEquivDiagScale μ (u₀ - 1 / (4 * κ))).symm

/-- Case A 5-dimensional symmetry Lie subalgebra `span {sX1, sX2, sX3, sX4A, sX5A u₀}`. -/
noncomputable def caseALieAlg (u₀ : ℝ) : LieSubalgebra ℝ SmoothPdeVec3 :=
  LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4A, sX5A u₀}

theorem caseALieAlg_def (u₀ : ℝ) :
    caseALieAlg u₀ = LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4A, sX5A u₀} := by rfl

@[simp] theorem sX1_mem_caseALieAlg (u₀ : ℝ) : sX1 ∈ caseALieAlg u₀ := by
  rw [caseALieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX2_mem_caseALieAlg (u₀ : ℝ) : sX2 ∈ caseALieAlg u₀ := by
  rw [caseALieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX3_mem_caseALieAlg (u₀ : ℝ) : sX3 ∈ caseALieAlg u₀ := by
  rw [caseALieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX4A_mem_caseALieAlg (u₀ : ℝ) : sX4A ∈ caseALieAlg u₀ := by
  rw [caseALieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX5A_mem_caseALieAlg (u₀ : ℝ) : sX5A u₀ ∈ caseALieAlg u₀ := by
  rw [caseALieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)

private noncomputable def caseAHom (u₀ : ℝ) : (DiagScaleLie4 × ℝ) →ₗ⁅ℝ⁆ SmoothPdeVec3 where
  toFun p := diagToSmooth u₀ (sX5A u₀) (caseA_brackets u₀).2.2.2.2.1
    (caseA_brackets u₀).2.2.2.2.2.1 (caseA_brackets u₀).2.2.2.2.2.2 p.1 + p.2 • sX4A
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, map_smul, smul_add,
      mul_smul]
  map_lie' {p q} := by
    have ha := caseA_brackets u₀
    have h41 : ⁅sX4A, sX1⁆ = 0 := by rw [← lie_skew, ha.1, neg_zero]
    have h42 : ⁅sX4A, sX2⁆ = 0 := by rw [← lie_skew, ha.2.1, neg_zero]
    have h43 : ⁅sX4A, sX3⁆ = 0 := by rw [← lie_skew, ha.2.2.1, neg_zero]
    have h45 : ⁅sX4A, sX5A u₀⁆ = 0 := by rw [← lie_skew, ha.2.2.2.1, neg_zero]
    have hd4 : ∀ x : DiagScaleLie4, ⁅diagToSmooth u₀ (sX5A u₀) ha.2.2.2.2.1
        ha.2.2.2.2.2.1 ha.2.2.2.2.2.2 x, sX4A⁆ = 0 := fun x ↦ by
      simp only [diagToSmooth, LieHom.coe_mk, add_lie, smul_lie, ha.1, ha.2.1, ha.2.2.1,
        ha.2.2.2.1, smul_zero, add_zero]
    have h4d : ∀ x : DiagScaleLie4, ⁅sX4A, diagToSmooth u₀ (sX5A u₀) ha.2.2.2.2.1
        ha.2.2.2.2.2.1 ha.2.2.2.2.2.2 x⁆ = 0 := fun x ↦ by
      rw [← lie_skew, hd4, neg_zero]
    simp only [prod_fst_bracket, prod_snd_bracket, real_lie_eq_zero, zero_smul, add_zero,
      LieHom.map_lie, add_lie, lie_add, smul_lie, lie_smul, lie_self, hd4, h4d, smul_zero]

/-- Explicit Lie algebra isomorphism
`caseALieAlg u₀ ≃ₗ⁅ℝ⁆ DiagScaleLie4 × ℝ` (`A_{4,5}^{1/3,1/3} ⊕ A₁`). -/
noncomputable def caseAEquivDiagScaleProd (u₀ : ℝ) :
    caseALieAlg u₀ ≃ₗ⁅ℝ⁆ (DiagScaleLie4 × ℝ) := by
  have hrange : caseALieAlg u₀ = (caseAHom u₀).range := by
    rw [caseALieAlg_def]
    refine le_antisymm (LieSubalgebra.lieSpan_le.mpr ?_) ?_
    · rintro _ (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨(⟨![1, 0, -u₀, 0]⟩, 0), by simp [caseAHom, diagToSmooth]⟩
      · exact ⟨(SemidirectLie4.e2, 0), by simp [caseAHom, diagToSmooth]⟩
      · exact ⟨(SemidirectLie4.e3, 0), by simp [caseAHom, diagToSmooth]⟩
      · exact ⟨(0, 1), by simp [caseAHom, diagToSmooth]⟩
      · exact ⟨(SemidirectLie4.e4, 0), by simp [caseAHom, diagToSmooth]⟩
    · rintro _ ⟨⟨x, z⟩, rfl⟩
      have h1 : sX1 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4A, sX5A u₀} :=
        LieSubalgebra.subset_lieSpan (by simp)
      have h2 : sX2 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4A, sX5A u₀} :=
        LieSubalgebra.subset_lieSpan (by simp)
      have h3 : sX3 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4A, sX5A u₀} :=
        LieSubalgebra.subset_lieSpan (by simp)
      have h4 : sX4A ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4A, sX5A u₀} :=
        LieSubalgebra.subset_lieSpan (by simp)
      have h5 : sX5A u₀ ∈
          LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4A, sX5A u₀} :=
        LieSubalgebra.subset_lieSpan (by simp)
      exact add_mem (add_mem (add_mem (add_mem
        (Submodule.smul_mem _ _ (add_mem h1 (Submodule.smul_mem _ _ h3)))
        (Submodule.smul_mem _ _ h2)) (Submodule.smul_mem _ _ h3)) (Submodule.smul_mem _ _ h5))
        (Submodule.smul_mem _ _ h4)
  have hinj : Function.Injective (caseAHom u₀) := by
    rintro ⟨x, z⟩ ⟨y, w⟩ h
    have hc : mkAffineSmooth (x.v 3 * 3) (x.v 0) (x.v 3) (x.v 1) (x.v 3) (x.v 3 * (2 * u₀))
          (x.v 0 * u₀ + x.v 2) z 0 =
        mkAffineSmooth (y.v 3 * 3) (y.v 0) (y.v 3) (y.v 1) (y.v 3) (y.v 3 * (2 * u₀))
          (y.v 0 * u₀ + y.v 2) w 0 := by
      simpa [caseAHom, diagToSmooth, sX1_eq, sX2_eq, sX3_eq, sX4A_eq, sX5A_eq,
        mkAffineSmooth_smul, mkAffineSmooth_add] using h
    obtain ⟨h3, h0, -, h1, -, -, h2, hz, -⟩ := mkAffineSmooth_eq_iff.mp hc
    have hv2 : x.v 2 = y.v 2 := by rw [h0] at h2; linarith
    have hv3 : x.v 3 = y.v 3 := mul_right_cancel₀ (by norm_num : (3 : ℝ) ≠ 0) h3
    refine Prod.ext ?_ hz
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact hv2
    · exact hv3
  exact (LieEquiv.ofEq _ _ (SetLike.coe_set_eq.mpr hrange)).trans
    (LieEquiv.ofInjective _ hinj).symm

theorem caseA_symm_apply_val (u₀ : ℝ) (p : DiagScaleLie4 × ℝ) :
    ((caseAEquivDiagScaleProd u₀).symm p : SmoothPdeVec3) =
      p.1.v 0 • (sX1 + u₀ • sX3) + p.1.v 1 • sX2 + p.1.v 2 • sX3 + p.1.v 3 • sX5A u₀ +
        p.2 • sX4A := by
  simp only [caseAEquivDiagScaleProd, LieEquiv.symm_trans, LieEquiv.trans_apply,
    LieEquiv.symm_symm]
  rfl

@[simp] theorem caseAEquivDiagScaleProd_sX1 (u₀ : ℝ) :
    caseAEquivDiagScaleProd u₀ ⟨sX1, sX1_mem_caseALieAlg u₀⟩ = (⟨![1, 0, -u₀, 0]⟩, 0) := by
  apply EquivLike.injective (caseAEquivDiagScaleProd u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseA_symm_apply_val]
  simp

@[simp] theorem caseAEquivDiagScaleProd_sX2 (u₀ : ℝ) :
    caseAEquivDiagScaleProd u₀ ⟨sX2, sX2_mem_caseALieAlg u₀⟩ = (SemidirectLie4.e2, 0) := by
  apply EquivLike.injective (caseAEquivDiagScaleProd u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseA_symm_apply_val]
  simp

@[simp] theorem caseAEquivDiagScaleProd_sX3 (u₀ : ℝ) :
    caseAEquivDiagScaleProd u₀ ⟨sX3, sX3_mem_caseALieAlg u₀⟩ = (SemidirectLie4.e3, 0) := by
  apply EquivLike.injective (caseAEquivDiagScaleProd u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseA_symm_apply_val]
  simp

@[simp] theorem caseAEquivDiagScaleProd_sX4A (u₀ : ℝ) :
    caseAEquivDiagScaleProd u₀ ⟨sX4A, sX4A_mem_caseALieAlg u₀⟩ = (0, 1) := by
  apply EquivLike.injective (caseAEquivDiagScaleProd u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseA_symm_apply_val]
  simp

@[simp] theorem caseAEquivDiagScaleProd_sX5A (u₀ : ℝ) :
    caseAEquivDiagScaleProd u₀ ⟨sX5A u₀, sX5A_mem_caseALieAlg u₀⟩ = (SemidirectLie4.e4, 0) := by
  apply EquivLike.injective (caseAEquivDiagScaleProd u₀).symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseA_symm_apply_val]
  simp

/-- Case E 4-dimensional symmetry Lie subalgebra `span {sX1, sX2, sX3, sX4E}`. -/
noncomputable def caseELieAlg : LieSubalgebra ℝ SmoothPdeVec3 :=
  LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4E}

theorem caseELieAlg_def :
    caseELieAlg = LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4E} := by rfl

@[simp] theorem sX1_mem_caseELieAlg : sX1 ∈ caseELieAlg := by
  rw [caseELieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX2_mem_caseELieAlg : sX2 ∈ caseELieAlg := by
  rw [caseELieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX3_mem_caseELieAlg : sX3 ∈ caseELieAlg := by
  rw [caseELieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)
@[simp] theorem sX4E_mem_caseELieAlg : sX4E ∈ caseELieAlg := by
  rw [caseELieAlg_def]; exact LieSubalgebra.subset_lieSpan (by simp)

private noncomputable def caseEHom : (TauCeti.heisenberg ℝ × ℝ) →ₗ⁅ℝ⁆ SmoothPdeVec3 where
  toFun p := (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 • sX1 +
    (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 • sX4E +
    (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 • sX3 + p.2 • sX2
  map_add' p q := by
    change ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 + (q.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1) • sX1 +
      ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 + (q.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2) • sX4E +
      ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 + (q.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2) • sX3 +
      (p.2 + q.2) • sX2 = _
    simp only [add_smul]; abel
  map_smul' r p := by
    change (r * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1) • sX1 +
      (r * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2) • sX4E +
      (r * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2) • sX3 + (r * p.2) • sX2 = _
    simp only [RingHom.id_apply, smul_add, mul_smul]
  map_lie' {p q} := by
    have ⟨h12, h13, h23⟩ := trans_brackets
    have ⟨h1E, h2E, h3E⟩ := caseE_brackets
    have h21 : ⁅sX2, sX1⁆ = 0 := by rw [← lie_skew, h12, neg_zero]
    have h31 : ⁅sX3, sX1⁆ = 0 := by rw [← lie_skew, h13, neg_zero]
    have h32 : ⁅sX3, sX2⁆ = 0 := by rw [← lie_skew, h23, neg_zero]
    have hE1 : ⁅sX4E, sX1⁆ = -sX3 := by rw [← lie_skew, h1E]
    have hE2 : ⁅sX4E, sX2⁆ = 0 := by rw [← lie_skew, h2E, neg_zero]
    have hE3 : ⁅sX4E, sX3⁆ = 0 := by rw [← lie_skew, h3E, neg_zero]
    have hfst : ⁅p, q⁆.1 =
        ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (q.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 -
          (q.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2) •
        TauCeti.heisenbergZ ℝ := TauCeti.lie_eq_smul_heisenbergZ p.1 q.1
    have hsnd : ⁅p, q⁆.2 = 0 := by change p.2 * q.2 - q.2 * p.2 = 0; ring
    change ((⁅p, q⁆.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 • sX1 +
      (⁅p, q⁆.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 • sX4E +
      (⁅p, q⁆.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 • sX3 + ⁅p, q⁆.2 • sX2) = _
    rw [hfst, hsnd]
    simp only [SetLike.val_smul, TauCeti.coe_heisenbergZ, Matrix.smul_apply, Matrix.single_apply,
      Fin.isValue, smul_eq_mul, add_lie, lie_add, smul_lie, lie_smul, lie_self,
      h12, h13, h23, h21, h31, h32, h1E, h2E, h3E, hE1, hE2, hE3, smul_zero, zero_add]
    norm_num
    module

/-- Explicit Lie algebra isomorphism
`caseELieAlg ≃ₗ⁅ℝ⁆ TauCeti.heisenberg ℝ × ℝ` (`A_{3,1} ⊕ A₁`). -/
noncomputable def caseEEquivHeisenbergProd : caseELieAlg ≃ₗ⁅ℝ⁆ (TauCeti.heisenberg ℝ × ℝ) := by
  have hrange : caseELieAlg = caseEHom.range := by
    rw [caseELieAlg_def]
    refine le_antisymm (LieSubalgebra.lieSpan_le.mpr ?_) ?_
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact ⟨(TauCeti.heisenbergX ℝ, 0), by simp [caseEHom, TauCeti.coe_heisenbergX]⟩
      · exact ⟨(0, 1), by simp [caseEHom]⟩
      · exact ⟨(TauCeti.heisenbergZ ℝ, 0), by simp [caseEHom, TauCeti.coe_heisenbergZ]⟩
      · exact ⟨(TauCeti.heisenbergY ℝ, 0), by simp [caseEHom, TauCeti.coe_heisenbergY]⟩
    · rintro _ ⟨⟨A, z⟩, rfl⟩
      have h1 : sX1 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4E} :=
        LieSubalgebra.subset_lieSpan (by simp)
      have h2 : sX2 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4E} :=
        LieSubalgebra.subset_lieSpan (by simp)
      have h3 : sX3 ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4E} :=
        LieSubalgebra.subset_lieSpan (by simp)
      have h4 : sX4E ∈ LieSubalgebra.lieSpan ℝ SmoothPdeVec3 {sX1, sX2, sX3, sX4E} :=
        LieSubalgebra.subset_lieSpan (by simp)
      exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h4))
        (Submodule.smul_mem _ _ h3)) (Submodule.smul_mem _ _ h2)
  have hinj : Function.Injective caseEHom := by
    rintro ⟨A, z⟩ ⟨B, w⟩ h
    have hc : mkAffineSmooth 0 ((A : Matrix (Fin 3) (Fin 3) ℝ) 0 1) 0 z 0
          ((A : Matrix (Fin 3) (Fin 3) ℝ) 1 2) ((A : Matrix (Fin 3) (Fin 3) ℝ) 0 2)
          ((A : Matrix (Fin 3) (Fin 3) ℝ) 1 2) 0 =
        mkAffineSmooth 0 ((B : Matrix (Fin 3) (Fin 3) ℝ) 0 1) 0 w 0
          ((B : Matrix (Fin 3) (Fin 3) ℝ) 1 2) ((B : Matrix (Fin 3) (Fin 3) ℝ) 0 2)
          ((B : Matrix (Fin 3) (Fin 3) ℝ) 1 2) 0 := by
      simpa [caseEHom, sX1_eq, sX2_eq, sX3_eq, sX4E_eq,
        mkAffineSmooth_smul, mkAffineSmooth_add] using h
    obtain ⟨-, h01, -, hzw, -, h12, h02, -, -⟩ := mkAffineSmooth_eq_iff.mp hc
    refine Prod.ext ?_ hzw
    rw [TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A,
      TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ B, h01, h12, h02]
  exact (LieEquiv.ofEq _ _ (SetLike.coe_set_eq.mpr hrange)).trans
    (LieEquiv.ofInjective _ hinj).symm

theorem caseE_symm_apply_val (p : TauCeti.heisenberg ℝ × ℝ) :
    ((caseEEquivHeisenbergProd).symm p : SmoothPdeVec3) =
      (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 • sX1 +
      (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2 • sX4E +
      (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2 • sX3 + p.2 • sX2 := by
  simp only [caseEEquivHeisenbergProd, LieEquiv.symm_trans, LieEquiv.trans_apply,
    LieEquiv.symm_symm]
  rfl

@[simp] theorem caseEEquivHeisenbergProd_sX1 :
    caseEEquivHeisenbergProd ⟨sX1, sX1_mem_caseELieAlg⟩ = (TauCeti.heisenbergX ℝ, 0) := by
  apply EquivLike.injective caseEEquivHeisenbergProd.symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseE_symm_apply_val]
  simp [TauCeti.coe_heisenbergX]

@[simp] theorem caseEEquivHeisenbergProd_sX2 :
    caseEEquivHeisenbergProd ⟨sX2, sX2_mem_caseELieAlg⟩ = (0, 1) := by
  apply EquivLike.injective caseEEquivHeisenbergProd.symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseE_symm_apply_val]
  simp

@[simp] theorem caseEEquivHeisenbergProd_sX3 :
    caseEEquivHeisenbergProd ⟨sX3, sX3_mem_caseELieAlg⟩ = (TauCeti.heisenbergZ ℝ, 0) := by
  apply EquivLike.injective caseEEquivHeisenbergProd.symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseE_symm_apply_val]
  simp [TauCeti.coe_heisenbergZ]

@[simp] theorem caseEEquivHeisenbergProd_sX4E :
    caseEEquivHeisenbergProd ⟨sX4E, sX4E_mem_caseELieAlg⟩ = (TauCeti.heisenbergY ℝ, 0) := by
  apply EquivLike.injective caseEEquivHeisenbergProd.symm
  apply Subtype.ext
  rw [LieEquiv.symm_apply_apply, caseE_symm_apply_val]
  simp [TauCeti.coe_heisenbergY]

/-- Dimension of `caseALieAlg u₀` is `5`. -/
theorem finrank_caseALieAlg (u₀ : ℝ) : finrank ℝ (caseALieAlg u₀) = 5 := by
  have : Module.Finite ℝ DiagScaleLie4 := Module.Finite.of_basis SemidirectLie4.basis
  rw [(caseAEquivDiagScaleProd u₀).toLinearEquiv.finrank_eq, Module.finrank_prod,
    SemidirectLie4.toFunLinearEquiv.finrank_eq, Module.finrank_fin_fun, Module.finrank_self]

/-- Dimension of `caseBLieAlg μ u₀` is `4`. -/
theorem finrank_caseBLieAlg (μ u₀ : ℝ) : finrank ℝ (caseBLieAlg μ u₀) = 4 := by
  rw [(caseBEquivDiagScale μ u₀).toLinearEquiv.finrank_eq,
    SemidirectLie4.toFunLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Dimension of `caseCLieAlg κ hκ u₀` is `4`. -/
theorem finrank_caseCLieAlg (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    finrank ℝ (caseCLieAlg κ hκ u₀) = 4 := by
  rw [(caseCEquivDiagScale κ hκ u₀).toLinearEquiv.finrank_eq,
    SemidirectLie4.toFunLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Dimension of `caseDLieAlg μ u₀ hμ` is `4`. -/
theorem finrank_caseDLieAlg (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    finrank ℝ (caseDLieAlg μ u₀ hμ) = 4 := by
  rw [(caseDEquivDiagScale μ u₀ hμ).toLinearEquiv.finrank_eq,
    SemidirectLie4.toFunLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- Dimension of `caseELieAlg` is `4`. -/
theorem finrank_caseELieAlg : finrank ℝ caseELieAlg = 4 := by
  rw [caseEEquivHeisenbergProd.toLinearEquiv.finrank_eq, Module.finrank_prod,
    TauCeti.finrank_heisenberg, Module.finrank_self]

/-- `caseBLieAlg μ u₀` has trivial center, is solvable, and is not nilpotent. -/
theorem caseBLieAlg_structure (μ u₀ : ℝ) :
    LieAlgebra.center ℝ (caseBLieAlg μ u₀) = ⊥ ∧
    LieAlgebra.IsSolvable (caseBLieAlg μ u₀) ∧
    ¬ LieRing.IsNilpotent (caseBLieAlg μ u₀) := by
  let e := caseBEquivDiagScale μ u₀
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_bot_iff]; intro x hx; rw [LieSubmodule.mem_bot]
    apply EquivLike.injective e; rw [map_zero]
    have hmem : e x ∈ LieAlgebra.center ℝ DiagScaleLie4 := by
      rw [LieModule.mem_maxTrivSubmodule] at hx ⊢; intro y
      simpa [LieEquiv.map_lie] using congrArg e (hx (e.symm y))
    rwa [center_diagScaleLie4_eq_bot, LieSubmodule.mem_bot] at hmem
  · exact (LieAlgebra.solvable_iff_equiv_solvable e).mpr inferInstance
  · intro hnil; exact SemidirectLie4.not_isNilpotent one_ne_zero
      ((LieEquiv.nilpotent_iff_equiv_nilpotent e).mp hnil)

/-- `caseALieAlg u₀` is solvable and not nilpotent, with center `ℝ ∙ sX4A` of dimension `1`. -/
theorem caseALieAlg_structure (u₀ : ℝ) :
    LieAlgebra.IsSolvable (caseALieAlg u₀) ∧
    ¬ LieRing.IsNilpotent (caseALieAlg u₀) ∧
    finrank ℝ (LieAlgebra.center ℝ (caseALieAlg u₀)) = 1 := by
  let e := caseAEquivDiagScaleProd u₀
  refine ⟨?_, ?_, ?_⟩
  · have hsolv : LieAlgebra.IsSolvable (DiagScaleLie4 × ℝ) := by
      refine LieAlgebra.IsSolvable.mk (R := ℝ) (k := 2) ?_
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieSubmodule.lie_eq_bot_iff]
      have hmem1 : ∀ p ∈ LieAlgebra.derivedSeries ℝ (DiagScaleLie4 × ℝ) 1, p.1.v 3 = 0 := by
        intro p hp
        rw [← LieSubmodule.mem_toSubmodule, LieAlgebra.derivedSeries_def,
          LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
          LieSubmodule.lieIdeal_oper_eq_linear_span'] at hp
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h1 ↦ by simp [h1]) hp
        rintro _ ⟨_, -, _, -, rfl⟩; rfl
      intro x hx y hy
      refine Prod.ext ?_ (by simp)
      ext i; fin_cases i <;> simp [hmem1 x hx, hmem1 y hy]
    exact (LieAlgebra.solvable_iff_equiv_solvable e).mpr hsolv
  · intro hnil
    have hnil' : LieRing.IsNilpotent (DiagScaleLie4 × ℝ) :=
      (LieEquiv.nilpotent_iff_equiv_nilpotent e).mp hnil
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff ℝ (DiagScaleLie4 × ℝ) (DiagScaleLie4 × ℝ)).mp hnil'
    have hD : LieRing.IsNilpotent DiagScaleLie4 := by
      refine (LieModule.isNilpotent_iff ℝ DiagScaleLie4 DiagScaleLie4).mpr ⟨k, ?_⟩
      rw [eq_bot_iff]; intro x hx; rw [LieSubmodule.mem_bot]
      have hinj : (x, (0 : ℝ)) ∈
          LieModule.lowerCentralSeries ℝ (DiagScaleLie4 × ℝ) (DiagScaleLie4 × ℝ) k := by
        clear hk; induction k generalizing x with
        | zero => trivial
        | succ n ih =>
          rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
            LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨a, -, b, hb, rfl⟩
            rw [show (⁅a, b⁆, (0 : ℝ)) = ⁅(a, (0 : ℝ)), (b, (0 : ℝ))⁆ from Prod.ext rfl (by simp),
              LieModule.lowerCentralSeries_succ]
            exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (ih hb)
          · change ((0 : DiagScaleLie4), (0 : ℝ)) ∈
              LieModule.lowerCentralSeries ℝ (DiagScaleLie4 × ℝ) (DiagScaleLie4 × ℝ) (n + 1)
            exact zero_mem _
          · intro u v _ _ hu hv
            rw [show (u + v, (0 : ℝ)) = (u, 0) + (v, 0) by simp]
            exact add_mem hu hv
          · intro r u _ hu
            rw [show (r • u, (0 : ℝ)) = r • (u, 0) by simp]
            exact Submodule.smul_mem _ r hu
      rw [hk, LieSubmodule.mem_bot] at hinj
      exact congrArg Prod.fst hinj
    exact SemidirectLie4.not_isNilpotent one_ne_zero hD
  · have hmem : ∀ p : DiagScaleLie4 × ℝ,
        p ∈ LieAlgebra.center ℝ (DiagScaleLie4 × ℝ) ↔ p.1 = 0 := fun ⟨x, z⟩ ↦ by
      rw [LieModule.mem_maxTrivSubmodule]; constructor
      · intro h; have hx : x ∈ LieAlgebra.center ℝ DiagScaleLie4 := by
          rw [LieModule.mem_maxTrivSubmodule]; intro y
          exact congrArg Prod.fst (h (y, 0))
        rwa [center_diagScaleLie4_eq_bot, LieSubmodule.mem_bot] at hx
      · rintro rfl ⟨y, w⟩; exact Prod.ext (by simp) (by simp)
    let cEquiv : LieAlgebra.center ℝ (caseALieAlg u₀) ≃ₗ[ℝ] ℝ :=
      { toFun := fun q ↦ (e q.1).2
        invFun := fun r ↦ ⟨e.symm (0, r), by
          rw [LieModule.mem_maxTrivSubmodule]; intro y; apply EquivLike.injective e
          rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero]
          have h0r := (hmem (0, r)).mpr rfl
          rw [LieModule.mem_maxTrivSubmodule] at h0r
          exact h0r (e y)⟩
        left_inv := fun ⟨q, hq⟩ ↦ Subtype.ext <| EquivLike.injective e <| by
          have heq : e q ∈ LieAlgebra.center ℝ (DiagScaleLie4 × ℝ) := by
            rw [LieModule.mem_maxTrivSubmodule] at hq ⊢; intro y
            simpa [LieEquiv.map_lie] using congrArg e (hq (e.symm y))
          dsimp only
          rw [LieEquiv.apply_symm_apply]
          exact Prod.ext ((hmem (e q)).mp heq).symm rfl
        right_inv := fun _ ↦ by simp
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    rw [cEquiv.finrank_eq, Module.finrank_self]

/-- `caseELieAlg` is nilpotent (`A_{3,1} ⊕ A₁`). -/
theorem isNilpotent_caseELieAlg : LieRing.IsNilpotent caseELieAlg :=
  (LieEquiv.nilpotent_iff_equiv_nilpotent caseEEquivHeisenbergProd).mpr
    isNilpotent_heisenberg_prod_real

/-- `sX5` does not belong to `caseELieAlg` (refuting Section 4.5's reference to `X₅`). -/
theorem sX5_not_mem_caseELieAlg : sX5 ∉ caseELieAlg := by
  intro h5
  have hc : ((caseEEquivHeisenbergProd.symm (caseEEquivHeisenbergProd ⟨sX5, h5⟩) :
      caseELieAlg) : SmoothPdeVec3) = sX5 :=
    congrArg Subtype.val (caseEEquivHeisenbergProd.symm_apply_apply ⟨sX5, h5⟩)
  set p := caseEEquivHeisenbergProd ⟨sX5, h5⟩
  have hval : (caseEEquivHeisenbergProd.symm p : SmoothPdeVec3) = caseEHom p := by
    simp only [caseEEquivHeisenbergProd, LieEquiv.symm_trans, LieEquiv.trans_apply,
      LieEquiv.symm_symm]
    rfl
  rw [hval] at hc
  have hm : mkAffineSmooth 0 ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1) 0 p.2 0
        ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2) ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 2)
        ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 2) 0 =
      mkAffineSmooth 3 0 1 0 1 0 0 (-2) 0 := by
    simpa [caseEHom, sX1_eq, sX2_eq, sX3_eq, sX4E_eq, sX5_eq,
      mkAffineSmooth_smul, mkAffineSmooth_add] using hc
  obtain ⟨h0, -⟩ := mkAffineSmooth_eq_iff.mp hm
  norm_num at h0

/-! ### 3. Mubarakzyanov non-isomorphism refutations (Errata #4b–c) -/

/-- Errata #4b (Part 1): `caseALieAlg u₀` is NOT isomorphic to `A_{3,1} ⊕ 2A₁`
(`TauCeti.heisenberg ℝ × (Fin 2 → ℝ)`). -/
theorem not_nonempty_caseA_equiv_heisenberg_prod (u₀ : ℝ) :
    ¬ Nonempty (caseALieAlg u₀ ≃ₗ⁅ℝ⁆ (TauCeti.heisenberg ℝ × (Fin 2 → ℝ))) := by
  rintro ⟨e⟩
  have hnil : LieRing.IsNilpotent (TauCeti.heisenberg ℝ × (Fin 2 → ℝ)) := by
    refine (LieModule.isNilpotent_iff ℝ (TauCeti.heisenberg ℝ × (Fin 2 → ℝ))
      (TauCeti.heisenberg ℝ × (Fin 2 → ℝ))).mpr ⟨2, ?_⟩
    rw [eq_bot_iff]; intro q hq; rw [LieSubmodule.mem_bot]
    have h1 : ∀ w ∈ LieModule.lowerCentralSeries ℝ (TauCeti.heisenberg ℝ × (Fin 2 → ℝ))
        (TauCeti.heisenberg ℝ × (Fin 2 → ℝ)) 1,
        ∃ c : ℝ, w = (c • TauCeti.heisenbergZ ℝ, 0) := by
      intro w hw
      rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hw
      refine Submodule.span_induction ?_ ⟨0, Prod.ext (by simp) rfl⟩ ?_ ?_ hw
      · rintro _ ⟨u, -, v, -, rfl⟩
        exact ⟨_, Prod.ext (TauCeti.lie_eq_smul_heisenbergZ u.1 v.1)
          (by ext i; exact real_lie_eq_zero _ _)⟩
      · rintro _ _ - - ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, Prod.ext (by rw [add_smul]; rfl) (by simp)⟩
      · rintro r _ - ⟨c, rfl⟩
        exact ⟨r * c, Prod.ext (by rw [mul_smul]; rfl) (by simp)⟩
    change q ∈ (LieModule.lowerCentralSeries ℝ (TauCeti.heisenberg ℝ × (Fin 2 → ℝ))
        (TauCeti.heisenberg ℝ × (Fin 2 → ℝ)) (1 + 1)).toSubmodule at hq
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hq
    refine Submodule.span_induction ?_ rfl (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
      (fun r _ _ h ↦ by simp [h]) hq
    rintro _ ⟨u, -, v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := h1 v hv
    exact Prod.ext (by simp [lie_smul]) (by ext i; exact real_lie_eq_zero _ _)
  exact (caseALieAlg_structure u₀).2.1
    ((LieEquiv.nilpotent_iff_equiv_nilpotent e).mpr hnil)

/-- Errata #4b (Part 2): `caseALieAlg u₀` is NOT isomorphic to `A_{4,2}^a ⊕ A₁`
(`MubarakzyanovA42 a × ℝ`) for any `a : ℝ`. -/
theorem not_nonempty_caseA_equiv_mubarakzyanovA42_prod (u₀ a : ℝ) :
    ¬ Nonempty (caseALieAlg u₀ ≃ₗ⁅ℝ⁆ (MubarakzyanovA42 a × ℝ)) := fun ⟨e⟩ ↦
  not_nonempty_diagScaleProd_equiv_mubarakzyanovA42_prod a
    ⟨(caseAEquivDiagScaleProd u₀).symm.trans e⟩

/-- Errata #4b (Part 3): `caseALieAlg u₀` is NOT isomorphic to `JordanSolvable3Ext ℝ × ℝ`
(their centers have dimensions `1` vs `2`). -/
theorem not_nonempty_caseA_equiv_jordanSolvable3Ext_prod (u₀ : ℝ) :
    ¬ Nonempty (caseALieAlg u₀ ≃ₗ⁅ℝ⁆ (LieAlgebra.JordanSolvable3Ext ℝ × ℝ)) := by
  rintro ⟨e⟩
  let φ := (caseAEquivDiagScaleProd u₀).symm.trans e
  have hmem : ∀ p : DiagScaleLie4 × ℝ,
      p ∈ LieAlgebra.center ℝ (DiagScaleLie4 × ℝ) ↔ p.1 = 0 := fun ⟨x, z⟩ ↦ by
    rw [LieModule.mem_maxTrivSubmodule]; constructor
    · intro h; have hx : x ∈ LieAlgebra.center ℝ DiagScaleLie4 := by
        rw [LieModule.mem_maxTrivSubmodule]; intro y
        exact congrArg Prod.fst (h (y, 0))
      rwa [center_diagScaleLie4_eq_bot, LieSubmodule.mem_bot] at hx
    · rintro rfl ⟨y, w⟩; exact Prod.ext (by simp) (by simp)
  let cEquiv : (LieAlgebra.center ℝ (DiagScaleLie4 × ℝ)) ≃ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p.1.2, invFun := fun r ↦ ⟨(0, r), (hmem (0, r)).mpr rfl⟩,
      left_inv := fun ⟨⟨x, z⟩, hx⟩ ↦ Subtype.ext (Prod.ext ((hmem (x, z)).mp hx).symm rfl),
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let z1 : LieAlgebra.JordanSolvable3Ext ℝ × ℝ := (LieAlgebra.JordanSolvable3Ext.e4 ℝ, 0)
  let z2 : LieAlgebra.JordanSolvable3Ext ℝ × ℝ := (0, 1)
  have hz1 : z1 ∈ LieAlgebra.center ℝ (LieAlgebra.JordanSolvable3Ext ℝ × ℝ) := by
    rw [LieModule.mem_maxTrivSubmodule]; rintro ⟨y, w⟩
    exact Prod.ext (LieAlgebra.JordanSolvable3Ext.lie_e4 ℝ y) (by simp)
  have hz2 : z2 ∈ LieAlgebra.center ℝ (LieAlgebra.JordanSolvable3Ext ℝ × ℝ) := by
    rw [LieModule.mem_maxTrivSubmodule]; rintro ⟨y, w⟩
    exact Prod.ext (by simp [z2]) (by simp)
  have hmap : ∀ u ∈ LieAlgebra.center ℝ (LieAlgebra.JordanSolvable3Ext ℝ × ℝ),
      φ.symm u ∈ LieAlgebra.center ℝ (DiagScaleLie4 × ℝ) := fun u hu ↦ by
    rw [LieModule.mem_maxTrivSubmodule] at hu ⊢; intro v
    have h0 := congrArg φ.symm (hu (φ v))
    rw [LieEquiv.map_lie, LieEquiv.symm_apply_apply, map_zero] at h0
    exact h0
  let p1 : LieAlgebra.center ℝ (DiagScaleLie4 × ℝ) := ⟨φ.symm z1, hmap z1 hz1⟩
  let p2 : LieAlgebra.center ℝ (DiagScaleLie4 × ℝ) := ⟨φ.symm z2, hmap z2 hz2⟩
  have hrel : cEquiv p2 • p1 - cEquiv p1 • p2 = 0 := by
    apply cEquiv.injective; simp [map_sub, map_smul]; ring
  have hlin : cEquiv p2 • z1 - cEquiv p1 • z2 = 0 := by
    have h0 := congrArg (fun q : LieAlgebra.center ℝ (DiagScaleLie4 × ℝ) ↦ φ q.1) hrel
    simpa [p1, p2] using h0
  have hc2 : cEquiv p2 = 0 := by
    have h := congrArg (fun q : LieAlgebra.JordanSolvable3Ext ℝ × ℝ ↦ q.1.c4) hlin
    simpa [z1, z2, LieAlgebra.JordanSolvable3Ext.e4_def] using h
  have hc1 : cEquiv p1 = 0 := by
    have h := congrArg Prod.snd hlin
    simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_zero, smul_eq_mul, z1, z2,
      mul_zero, zero_sub, mul_one, neg_eq_zero] at h
    exact h
  have hp10 : p1 = 0 := cEquiv.injective (by simp [hc1])
  have hz10 : z1 = 0 := by
    have h0 := congrArg (fun q : LieAlgebra.center ℝ (DiagScaleLie4 × ℝ) ↦ φ q.1) hp10
    simpa [p1] using h0
  have h := congrArg (fun q : LieAlgebra.JordanSolvable3Ext ℝ × ℝ ↦ q.1.c4) hz10
  simp [z1, LieAlgebra.JordanSolvable3Ext.e4_def] at h

/-- Errata #4c (Case B, Part 1): `caseBLieAlg μ u₀` is NOT isomorphic to `JordanSolvable3Ext ℝ`. -/
theorem not_nonempty_caseB_equiv_jordanSolvable3Ext (μ u₀ : ℝ) :
    ¬ Nonempty (caseBLieAlg μ u₀ ≃ₗ⁅ℝ⁆ LieAlgebra.JordanSolvable3Ext ℝ) := by
  rintro ⟨e⟩
  have hmem : e.symm (LieAlgebra.JordanSolvable3Ext.e4 ℝ) ∈
      LieAlgebra.center ℝ (caseBLieAlg μ u₀) := by
    rw [LieModule.mem_maxTrivSubmodule]; intro y
    apply EquivLike.injective e
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_zero]
    exact LieAlgebra.JordanSolvable3Ext.lie_e4 ℝ (e y)
  rw [(caseBLieAlg_structure μ u₀).1, LieSubmodule.mem_bot] at hmem
  have he40 : LieAlgebra.JordanSolvable3Ext.e4 ℝ = 0 := by simpa using congrArg e hmem
  have h := congrArg LieAlgebra.JordanSolvable3Ext.c4 he40
  simp [LieAlgebra.JordanSolvable3Ext.e4_def] at h

/-- Errata #4c (Case B, Part 2): `caseBLieAlg μ u₀` is NOT isomorphic to `MubarakzyanovA42 a`. -/
theorem not_nonempty_caseB_equiv_mubarakzyanovA42 (μ u₀ a : ℝ) :
    ¬ Nonempty (caseBLieAlg μ u₀ ≃ₗ⁅ℝ⁆ MubarakzyanovA42 a) :=
  fun ⟨e⟩ ↦ not_nonempty_diagScaleLie4_equiv_mubarakzyanovA42 a
    ⟨(caseBEquivDiagScale μ u₀).symm.trans e⟩

/-- Errata #4c (Case C): `caseCLieAlg κ hκ u₀` is NOT isomorphic to `JordanSolvable3Ext ℝ`. -/
theorem not_nonempty_caseC_equiv_jordanSolvable3Ext (κ : ℝ) (hκ : κ ≠ 0) (u₀ : ℝ) :
    ¬ Nonempty (caseCLieAlg κ hκ u₀ ≃ₗ⁅ℝ⁆ LieAlgebra.JordanSolvable3Ext ℝ) := fun ⟨e⟩ ↦
  not_nonempty_caseB_equiv_jordanSolvable3Ext 1 (u₀ - 1 / (4 * κ))
    ⟨(caseCEquivCaseB κ hκ 1 u₀).symm.trans e⟩

/-- Errata #4c (Case C): `caseCLieAlg κ hκ u₀` is NOT isomorphic to `MubarakzyanovA42 a`. -/
theorem not_nonempty_caseC_equiv_mubarakzyanovA42 (κ : ℝ) (hκ : κ ≠ 0) (u₀ a : ℝ) :
    ¬ Nonempty (caseCLieAlg κ hκ u₀ ≃ₗ⁅ℝ⁆ MubarakzyanovA42 a) := fun ⟨e⟩ ↦
  not_nonempty_diagScaleLie4_equiv_mubarakzyanovA42 a
    ⟨(caseCEquivDiagScale κ hκ u₀).symm.trans e⟩

/-- Errata #4c (Case D): `caseDLieAlg μ u₀ hμ` is NOT isomorphic to `JordanSolvable3Ext ℝ`. -/
theorem not_nonempty_caseD_equiv_jordanSolvable3Ext (μ u₀ : ℝ) (hμ : μ ≠ 0) :
    ¬ Nonempty (caseDLieAlg μ u₀ hμ ≃ₗ⁅ℝ⁆ LieAlgebra.JordanSolvable3Ext ℝ) := fun ⟨e⟩ ↦
  not_nonempty_caseB_equiv_jordanSolvable3Ext μ u₀ ⟨(caseDEquivCaseB μ u₀ hμ).symm.trans e⟩

/-- Errata #4c (Case D): `caseDLieAlg μ u₀ hμ` is NOT isomorphic to `MubarakzyanovA42 a`. -/
theorem not_nonempty_caseD_equiv_mubarakzyanovA42 (μ u₀ : ℝ) (hμ : μ ≠ 0) (a : ℝ) :
    ¬ Nonempty (caseDLieAlg μ u₀ hμ ≃ₗ⁅ℝ⁆ MubarakzyanovA42 a) := fun ⟨e⟩ ↦
  not_nonempty_diagScaleLie4_equiv_mubarakzyanovA42 a
    ⟨(caseDEquivDiagScale μ u₀ hμ).symm.trans e⟩

/-- Errata #4c (Case E, Part 1): `caseELieAlg` is NOT isomorphic to `MubarakzyanovA42 a`. -/
theorem not_nonempty_caseE_equiv_mubarakzyanovA42 (a : ℝ) :
    ¬ Nonempty (caseELieAlg ≃ₗ⁅ℝ⁆ MubarakzyanovA42 a) := fun ⟨e⟩ ↦
  not_nonempty_heisProd_equiv_mubarakzyanovA42 a ⟨caseEEquivHeisenbergProd.symm.trans e⟩

/-- Errata #4c (Case E, Part 2): `caseELieAlg` is NOT isomorphic to `JordanSolvable3Ext ℝ`. -/
theorem not_nonempty_caseE_equiv_jordanSolvable3Ext :
    ¬ Nonempty (caseELieAlg ≃ₗ⁅ℝ⁆ LieAlgebra.JordanSolvable3Ext ℝ) := fun ⟨e⟩ ↦
  LieAlgebra.JordanSolvable3Ext.not_isNilpotent ℝ
    ((LieEquiv.nilpotent_iff_equiv_nilpotent e).mp isNilpotent_caseELieAlg)

/-- Errata #4c (Case E, Part 3): `caseELieAlg` is NOT isomorphic to `DiagScaleLie4`. -/
theorem not_nonempty_caseE_equiv_diagScale :
    ¬ Nonempty (caseELieAlg ≃ₗ⁅ℝ⁆ DiagScaleLie4) := fun ⟨e⟩ ↦
  SemidirectLie4.not_isNilpotent one_ne_zero
    ((LieEquiv.nilpotent_iff_equiv_nilpotent e).mp isNilpotent_caseELieAlg)

/-- Errata #4c (Case E, Part 4): `caseELieAlg` is NOT isomorphic to `caseBLieAlg μ u₀`. -/
theorem not_nonempty_caseE_equiv_caseB (μ u₀ : ℝ) :
    ¬ Nonempty (caseELieAlg ≃ₗ⁅ℝ⁆ caseBLieAlg μ u₀) := fun ⟨e⟩ ↦
  (caseBLieAlg_structure μ u₀).2.2
    ((LieEquiv.nilpotent_iff_equiv_nilpotent e).mp isNilpotent_caseELieAlg)

end Papers.arxiv_2107_01647

