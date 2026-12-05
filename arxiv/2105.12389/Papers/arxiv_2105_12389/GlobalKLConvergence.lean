module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingcai Ding, Xiaoliang Song, Bo Yu, "An
   inexact proximal DC algorithm with sieving strategy for rank constrained least squares
   semidefinite programming", arXiv:2105.12389 (v1), https://arxiv.org/abs/2105.12389. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12389.SubsequentialConvergence

import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Auxiliary Merit Functional, Semialgebraic KL Property, and Global Finite-Length Convergence

Formalizes the Kurdyka–Łojasiewicz global convergence theory of the sieving inexact proximal
difference-of-convex algorithm (s-iPDCA) from Section 4.2 of `arxiv-2105.12389`, the
non-degenerate universal-rank counterexample for the Section 2 remark, and a concrete rational
`2 × 2` rank-`1` SDPP benchmark jointly satisfying every algorithmic, restricted-isometry, and
infinite-serious-step hypothesis.

## Main declarations

- `Papers.arxiv_2105_12389.auxState`, `Papers.arxiv_2105_12389.auxSmooth`,
  `Papers.arxiv_2105_12389.auxEnergyEReal`, `Papers.arxiv_2105_12389.auxEnergyEReal_of_mem`,
  `Papers.arxiv_2105_12389.auxEnergyEReal_auxState_of_mem`,
  `Papers.arxiv_2105_12389.dclssdpObj_le_dcFirst_sub_inner_add_dcSecondConj`,
  `Papers.arxiv_2105_12389.finrank_symmFrobenius`, `Papers.arxiv_2105_12389.auxCoordCLE`,
  `Papers.arxiv_2105_12389.isSemialgebraicEReal_auxEnergyEReal_comp`,
  `Papers.arxiv_2105_12389.isSubdiffKLFun_auxEnergyEReal`.
- `Papers.arxiv_2105_12389.seriousAuxSeq`, `Papers.arxiv_2105_12389.seriousClusterSet`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_eq`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.dclssdpObj_add_quad_le_auxEnergyEReal_seriousAuxSeq`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.dclssdpObj_le_auxEnergyEReal_seriousAuxSeq`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_succ_sub_le`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.antitone_auxEnergyEReal_seriousAuxSeq`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_succ_sub_le_pos`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.isCompact_and_nonempty_seriousClusterSet`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.exists_tendsto_and_eq_on_seriousClusterSet`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.exists_subdiff_bound_seriousAuxSeq`.
- `Papers.arxiv_2105_12389.IsSIPDCASeq.summable_and_tendsto_seriousStepIdx`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.tsum_norm_sub_eq_seriousStepIdx`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.summable_and_tendsto_of_infinite`,
  `Papers.arxiv_2105_12389.IsSIPDCASeq.summable_and_tendsto_isDCStationaryPt`.
- `Papers.arxiv_2105_12389.exists_counterexample_remark_universal_rank_eq`,
  `Papers.arxiv_2105_12389.exists_joint_nonvacuous_sipdca_sdpp`.

## Source correspondence

Anchored to `manuscript.tex`:
- ``–`` (lines 638–650): `auxState`, `auxSmooth`, `auxEnergyEReal`,
  `auxEnergyEReal_of_mem`, `auxEnergyEReal_auxState_of_mem`,
  `dclssdpObj_le_dcFirst_sub_inner_add_dcSecondConj`, `finrank_symmFrobenius`, `auxCoordCLE`,
  `isSemialgebraicEReal_auxEnergyEReal_comp`, `isSubdiffKLFun_auxEnergyEReal`.
- ``, ``–`` (lines 656–735): `seriousAuxSeq`,
  `seriousClusterSet`, `IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_eq`,
  `IsSIPDCASeq.dclssdpObj_add_quad_le_auxEnergyEReal_seriousAuxSeq`,
  `IsSIPDCASeq.dclssdpObj_le_auxEnergyEReal_seriousAuxSeq`,
  `IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_succ_sub_le`,
  `IsSIPDCASeq.antitone_auxEnergyEReal_seriousAuxSeq`,
  `IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_succ_sub_le_pos`,
  `IsSIPDCASeq.isCompact_and_nonempty_seriousClusterSet`,
  `IsSIPDCASeq.exists_tendsto_and_eq_on_seriousClusterSet`,
  `IsSIPDCASeq.exists_subdiff_bound_seriousAuxSeq`.
- ``, ``–`` (lines 736–803):
  `IsSIPDCASeq.summable_and_tendsto_seriousStepIdx`.
- `` (lines 804–809): `IsSIPDCASeq.tsum_norm_sub_eq_seriousStepIdx`,
  `IsSIPDCASeq.summable_and_tendsto_of_infinite`,
  `IsSIPDCASeq.summable_and_tendsto_isDCStationaryPt`.
- Remark on lines 202–204 and joint intended-domain benchmark:
  `exists_counterexample_remark_universal_rank_eq`, `exists_joint_nonvacuous_sipdca_sdpp`.

## Formalization Notes

1. **Missing minus sign in ``** (`manuscript.tex`, line 666): the printed inequality
   omits the minus sign proved at line 730 (`≤ -(κ * α / 2) * ‖U^{k_l} - U^{k_{l-1}}‖_F^2`). Both
   the sharp decrease (`IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_succ_sub_le`) and its literal
   positive weakening (`IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_succ_sub_le_pos`) are proved.
2. **Universal-minimizer reading of the Remark on lines 202–204**: while `U^*_{c_hat}` remains a
   global minimizer of rank `rhat` and every global minimizer `U^*_c` for `c > c_hat` satisfies
   `rank(U^*_c) ≤ r` (`rank_le_of_isMinOn_gt_penalty`), an arbitrary global minimizer `U^*_c` need
   not have rank equal to `rhat` when `0 < rhat < r < d`
   (`exists_counterexample_remark_universal_rank_eq`).
-/

public section

namespace Papers.arxiv_2105_12389

open Filter Set Bornology MvPolynomial
open scoped Matrix Topology InnerProductSpace

/-! ### 1. Auxiliary Merit Functional and Semialgebraic KL Property -/

section AuxEnergy

/-- Bundles `(U, W, V, T)` as an element of `Fin 4 → Matrix.SymmFrobenius (Fin d)`. -/
def auxState {d : ℕ} (U W V T : Matrix.SymmFrobenius (Fin d)) :
    Fin 4 → Matrix.SymmFrobenius (Fin d) := ![U, W, V, T]

/-- Definitional unfolding of `Papers.arxiv_2105_12389.auxState`. -/
theorem auxState_def {d : ℕ} (U W V T : Matrix.SymmFrobenius (Fin d)) :
    auxState U W V T = ![U, W, V, T] := by rfl

/-- Evaluates `auxState` at index `0`. -/
@[simp, grind =] theorem auxState_zero {d : ℕ} (U W V T : Matrix.SymmFrobenius (Fin d)) :
    auxState U W V T 0 = U := by rfl

/-- Evaluates `auxState` at index `1`. -/
@[simp, grind =] theorem auxState_one {d : ℕ} (U W V T : Matrix.SymmFrobenius (Fin d)) :
    auxState U W V T 1 = W := by rfl

/-- Evaluates `auxState` at index `2`. -/
@[simp, grind =] theorem auxState_two {d : ℕ} (U W V T : Matrix.SymmFrobenius (Fin d)) :
    auxState U W V T 2 = V := by rfl

/-- Evaluates `auxState` at index `3`. -/
@[simp, grind =] theorem auxState_three {d : ℕ} (U W V T : Matrix.SymmFrobenius (Fin d)) :
    auxState U W V T 3 = T := by rfl

/-- Smooth quadratic-bilinear part `f₁(z₀) - ⟪z₀, z₁⟫ + (α / 2) ‖z₀ - z₂‖² - ⟪z₃, z₀ - z₂⟫`. -/
noncomputable def auxSmooth {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (z : Fin 4 → Matrix.SymmFrobenius (Fin d)) : ℝ :=
  dcFirst n c A b (z 0) - inner ℝ (z 0) (z 1) +
    (α / 2) * ‖z 0 - z 2‖ ^ 2 - inner ℝ (z 3) (z 0 - z 2)

/-- Definitional unfolding of `Papers.arxiv_2105_12389.auxSmooth`. -/
theorem auxSmooth_def {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (z : Fin 4 → Matrix.SymmFrobenius (Fin d)) :
    auxSmooth n c α A b z = dcFirst n c A b (z 0) - inner ℝ (z 0) (z 1) +
      (α / 2) * ‖z 0 - z 2‖ ^ 2 - inner ℝ (z 3) (z 0 - z 2) := by rfl

/-- Evaluates `auxSmooth` on `auxState U W V T`. -/
@[simp, grind =] theorem auxSmooth_auxState {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U W V T : Matrix.SymmFrobenius (Fin d)) :
    auxSmooth n c α A b (auxState U W V T) =
      dcFirst n c A b U - inner ℝ U W + (α / 2) * ‖U - V‖ ^ 2 - inner ℝ T (U - V) := by rfl

/-- Extended-real auxiliary merit functional `δ_{𝕊₊ᵈ}(z₀) + f₂^*(z₁) + auxSmooth(z)`. -/
noncomputable def auxEnergyEReal {d p : ℕ} (n r : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (z : Fin 4 → Matrix.SymmFrobenius (Fin d)) : EReal :=
  VariationalAnalysis.charIndicator
      (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) (z 0) +
    dcSecondConj r c (z 1) + (auxSmooth n c α A b z : EReal)

/-- Definitional unfolding of `Papers.arxiv_2105_12389.auxEnergyEReal`. -/
theorem auxEnergyEReal_def {d p : ℕ} (n r : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (z : Fin 4 → Matrix.SymmFrobenius (Fin d)) :
    auxEnergyEReal n r c α A b z =
      VariationalAnalysis.charIndicator
          (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) (z 0) +
        dcSecondConj r c (z 1) + (auxSmooth n c α A b z : EReal) := by rfl

/-- `auxEnergyEReal` never takes the value `⊥`. -/
@[simp, grind .] theorem auxEnergyEReal_ne_bot {d p : ℕ} (n r : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (z : Fin 4 → Matrix.SymmFrobenius (Fin d)) :
    auxEnergyEReal n r c α A b z ≠ ⊥ := by
  rw [auxEnergyEReal_def, dcSecondConj_eq_charIndicator]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
    ⟨VariationalAnalysis.charIndicator_ne_bot _ _,
      VariationalAnalysis.charIndicator_ne_bot _ _⟩, EReal.coe_ne_bot _⟩

/-- On `ProperCone.psdCone (Fin d) × kyFanDualSet d r c`, `auxEnergyEReal` equals `auxSmooth`. -/
theorem auxEnergyEReal_of_mem {d p : ℕ} (n r : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) {z : Fin 4 → Matrix.SymmFrobenius (Fin d)}
    (hz0 : z 0 ∈ ProperCone.psdCone (Fin d)) (hz1 : z 1 ∈ kyFanDualSet d r c) :
    auxEnergyEReal n r c α A b z = (auxSmooth n c α A b z : EReal) := by
  rw [auxEnergyEReal_def, VariationalAnalysis.charIndicator_of_mem hz0,
    dcSecondConj_eq_charIndicator, VariationalAnalysis.charIndicator_of_mem hz1, zero_add, zero_add]

/-- On `U ∈ psdCone` and `W ∈ kyFanDualSet`, `auxEnergyEReal (auxState U W V T) = auxSmooth ...`. -/
theorem auxEnergyEReal_auxState_of_mem {d p : ℕ} (n r : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) {U W : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) (hW : W ∈ kyFanDualSet d r c)
    (V T : Matrix.SymmFrobenius (Fin d)) :
    auxEnergyEReal n r c α A b (auxState U W V T) =
      (auxSmooth n c α A b (auxState U W V T) : EReal) :=
  auxEnergyEReal_of_mem n r c α A b hU hW

/-- Fenchel–Young upper bound `(dclssdpObj U : EReal) ≤ (dcFirst U - ⟪U, W⟫ : EReal) + f₂^*(W)`. -/
theorem dclssdpObj_le_dcFirst_sub_inner_add_dcSecondConj {d p : ℕ} (n r : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) {U : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) (W : Matrix.SymmFrobenius (Fin d)) :
    (dclssdpObj n r c A b U : EReal) ≤
      (dcFirst n c A b U - inner ℝ U W : EReal) + dcSecondConj r c W := by
  rw [← EReal.coe_sub, dcSecondConj_eq_charIndicator]
  by_cases hW : W ∈ kyFanDualSet d r c
  · rw [VariationalAnalysis.charIndicator_of_mem hW, add_zero, EReal.coe_le_coe_iff,
      dclssdpObj_eq_dcFirst_sub_dcSecond]; linarith [(mem_kyFanDualSet_iff.mp hW) U hU]
  · rw [VariationalAnalysis.charIndicator_of_notMem hW,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

private lemma card_upperTriangular_fin (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) / 2 := by
  let sLe : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let sGe : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hcard : Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = sLe.card :=
    Fintype.card_of_subtype sLe fun _ ↦ Finset.mem_filter_univ _
  have hswap : sGe = sLe.map ⟨Prod.swap, Prod.swap_injective⟩ := by ext ⟨i, j⟩; simp [sLe, sGe]
  have hunion : sLe ∪ sGe = Finset.univ := by
    ext ⟨i, j⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sLe, sGe]
    exact iff_true_intro (le_total i j)
  have hinter : sLe ∩ sGe =
      Finset.univ.map ⟨fun i : Fin d ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      sLe, sGe]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i, Prod.ext rfl (le_antisymm h1 h2)⟩,
      by rintro ⟨k, hk⟩; cases hk; exact ⟨le_rfl, le_rfl⟩⟩
  have hsum := Finset.card_union_add_card_inter sLe sGe
  rw [hunion, hinter, hswap, Finset.card_map, Finset.card_map, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Finset.card_fin] at hsum
  have htwo : sLe.card * 2 = d * (d + 1) := (by omega : sLe.card * 2 = d * d + d).trans (by ring)
  rw [hcard, ← htwo, Nat.mul_div_cancel _ two_pos]

private def upperTriSymmMat {d : ℕ} (f : {p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩

private lemma isSymm_upperTriSymmMat {d : ℕ} (f : {p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) :
    (upperTriSymmMat f).IsSymm := Matrix.ext fun i j ↦ by
  simp only [Matrix.transpose_apply, upperTriSymmMat, Matrix.of_apply]
  by_cases hij : i ≤ j
  · by_cases hji : j ≤ i
    · cases le_antisymm hij hji; simp
    · simp [hij, hji]
  · simp [hij, le_of_not_ge hij]

private def upperTriSymmEquiv (d : ℕ) :
    Matrix.SymmFrobenius (Fin d) ≃ₗ[ℝ] ({p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) where
  toFun X p := X.toMatrix p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Matrix.SymmFrobenius.ofIsSymm (upperTriSymmMat f) (isSymm_upperTriSymmMat f)
  left_inv X := Matrix.SymmFrobenius.ext fun i j ↦ by
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]; dsimp only [upperTriSymmMat]; rw [Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact X.toMatrix_apply_comm j i
  right_inv f := funext fun ⟨⟨i, j⟩, hij⟩ ↦ by simp [upperTriSymmMat, hij]

/-- The real vector space `Matrix.SymmFrobenius (Fin d)` has dimension `d * (d + 1) / 2`. -/
theorem finrank_symmFrobenius (d : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin d)) = d * (d + 1) / 2 := by
  rw [(upperTriSymmEquiv d).finrank_eq, Module.finrank_pi, card_upperTriangular_fin]

/-- Coordinate continuous linear equivalence between `Fin (4 * (d * (d + 1) / 2)) → ℝ` and
`Fin 4 → Matrix.SymmFrobenius (Fin d)`, built blockwise from `symmFrobeniusCoordCLE d`. -/
noncomputable def auxCoordCLE (d : ℕ) :
    (Fin (4 * (d * (d + 1) / 2)) → ℝ) ≃L[ℝ] (Fin 4 → Matrix.SymmFrobenius (Fin d)) :=
  let σ : Fin 4 × Fin (Module.finrank ℝ (Matrix.SymmFrobenius (Fin d))) ≃
      Fin (4 * (d * (d + 1) / 2)) :=
    (Equiv.prodCongr (Equiv.refl (Fin 4)) (finCongr (finrank_symmFrobenius d))).trans
      finProdFinEquiv
  let e : (Fin (4 * (d * (d + 1) / 2)) → ℝ) ≃ₗ[ℝ] (Fin 4 → Matrix.SymmFrobenius (Fin d)) :=
    { toFun := fun x i ↦ symmFrobeniusCoordCLE d (fun m ↦ x (σ (i, m)))
      map_add' := fun x y ↦ funext fun i ↦ (symmFrobeniusCoordCLE d).map_add _ _
      map_smul' := fun r x ↦ funext fun i ↦ (symmFrobeniusCoordCLE d).map_smul r _
      invFun := fun z k ↦ (symmFrobeniusCoordCLE d).symm (z (σ.symm k).1) (σ.symm k).2
      left_inv := fun x ↦ funext fun k ↦ by
        simp only [ContinuousLinearEquiv.symm_apply_apply]; exact congrArg x (σ.apply_symm_apply k)
      right_inv := fun z ↦ funext fun i ↦ by
        dsimp only
        have h : (fun m ↦ (symmFrobeniusCoordCLE d).symm
            (z (σ.symm (σ (i, m))).1) (σ.symm (σ (i, m))).2) =
            (symmFrobeniusCoordCLE d).symm (z i) := funext fun m ↦ by rw [σ.symm_apply_apply]
        rw [h, ContinuousLinearEquiv.apply_symm_apply] }
  { e with
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Blockwise evaluation formula for `Papers.arxiv_2105_12389.auxCoordCLE`. -/
theorem auxCoordCLE_apply (d : ℕ) (x : Fin (4 * (d * (d + 1) / 2)) → ℝ) (i : Fin 4) :
    auxCoordCLE d x i = symmFrobeniusCoordCLE d
      (fun m ↦ x (finProdFinEquiv (i, finCongr (finrank_symmFrobenius d) m))) := by rfl

private noncomputable def linMvPoly {N : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] ℝ) : MvPolynomial (Fin N) ℝ :=
  ∑ i : Fin N, C (L (Pi.single i 1)) * X i

private lemma eval_linMvPoly {N : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] ℝ) (x : Fin N → ℝ) :
    MvPolynomial.eval x (linMvPoly L) = L x := by
  have hdecomp : x = ∑ i : Fin N, x i • Pi.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  simp only [linMvPoly, map_sum, map_mul, eval_C, eval_X]
  conv_rhs => rw [hdecomp, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private noncomputable def auxEntryLin (d : ℕ) (k : Fin 4) (a b' : Fin d) :
    (Fin (4 * (d * (d + 1) / 2)) → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ (auxCoordCLE d x k).toMatrix a b', map_add' := by simp, map_smul' := by simp }

private noncomputable def auxMeasLin {d p : ℕ}
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)) (m : Fin p) :
    (Fin (4 * (d * (d + 1) / 2)) → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun x ↦ (A (auxCoordCLE d x 0)).ofLp m, map_add' := by simp, map_smul' := by simp }

private lemma isSemialgebraicEReal_auxSmooth_comp {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) :
    VariationalAnalysis.IsSemialgebraicEReal
      (fun x ↦ (auxSmooth n c α A b (auxCoordCLE d x) : EReal)) := by
  let P_fit := C (1 / (n : ℝ)) * ∑ m : Fin p, (linMvPoly (auxMeasLin A m) - C (b.ofLp m)) ^ 2
  let P_tr := C c * ∑ a : Fin d, linMvPoly (auxEntryLin d 0 a a)
  let P_uw := ∑ a : Fin d, ∑ b' : Fin d,
    linMvPoly (auxEntryLin d 0 a b') * linMvPoly (auxEntryLin d 1 a b')
  let P_prox := C (α / 2) * ∑ a : Fin d, ∑ b' : Fin d,
    (linMvPoly (auxEntryLin d 0 a b') - linMvPoly (auxEntryLin d 2 a b')) ^ 2
  let P_inex := ∑ a : Fin d, ∑ b' : Fin d, linMvPoly (auxEntryLin d 3 a b') *
    (linMvPoly (auxEntryLin d 0 a b') - linMvPoly (auxEntryLin d 2 a b'))
  convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial
    (P_fit + P_tr - P_uw + P_prox - P_inex) using 1
  ext x
  rw [EReal.coe_eq_coe_iff, auxSmooth_def, dcFirst_def, lssdpObj_def, EuclideanSpace.norm_sq_eq,
    inner_symmOne_right, Matrix.trace, Matrix.SymmFrobenius.inner_eq_sum,
    Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Matrix.SymmFrobenius.inner_eq_sum]
  simp only [P_fit, P_tr, P_uw, P_prox, P_inex, map_add, map_sub, map_mul, map_pow, map_sum,
    eval_C, eval_linMvPoly, auxMeasLin, auxEntryLin, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.diag_apply, Matrix.sub_apply]

/-- In coordinate space `auxCoordCLE d`, `auxEnergyEReal` is `IsSemialgebraicEReal`. -/
theorem isSemialgebraicEReal_auxEnergyEReal_comp {d p : ℕ} (n r : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) :
    VariationalAnalysis.IsSemialgebraicEReal (auxEnergyEReal n r c α A b ∘ auxCoordCLE d) := by
  have hpsd_coord : VariationalAnalysis.IsSemialgebraicEReal
      (VariationalAnalysis.charIndicator
        (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) ∘
        symmFrobeniusCoordCLE d) := by
    have heq : VariationalAnalysis.charIndicator
        (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) ∘
        symmFrobeniusCoordCLE d =
        VariationalAnalysis.charIndicator (symmFrobeniusCoordCLE d ⁻¹'
          (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))) := by
      ext y; by_cases hy : symmFrobeniusCoordCLE d y ∈ ProperCone.psdCone (Fin d) <;> simp [hy]
    rw [heq]
    exact VariationalAnalysis.isSemialgebraicEReal_charIndicator
      (isSemialgebraic_preimage_psdCone d)
  let slice (i : Fin 4) (m : Fin (Module.finrank ℝ (Matrix.SymmFrobenius (Fin d)))) :
      Fin (4 * (d * (d + 1) / 2)) := finProdFinEquiv (i, finCongr (finrank_symmFrobenius d) m)
  have h0 : VariationalAnalysis.IsSemialgebraicEReal (fun x ↦ VariationalAnalysis.charIndicator
      (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) (auxCoordCLE d x 0)) :=
    VariationalAnalysis.isSemialgebraicEReal_preimage_coord hpsd_coord (slice 0)
  have h1 : VariationalAnalysis.IsSemialgebraicEReal
      (fun x ↦ dcSecondConj r c (auxCoordCLE d x 1)) :=
    VariationalAnalysis.isSemialgebraicEReal_preimage_coord
      (isSemialgebraicEReal_dcSecondConj_comp d r c) (slice 1)
  exact VariationalAnalysis.isSemialgebraicEReal_add
    (VariationalAnalysis.isSemialgebraicEReal_add h0 h1)
    (isSemialgebraicEReal_auxSmooth_comp n c α A b)

/-- `auxEnergyEReal n r c α A b` satisfies `VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_auxEnergyEReal {d p : ℕ} (n r : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) :
    VariationalAnalysis.IsSubdiffKLFun (auxEnergyEReal (d := d) n r c α A b) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp (auxCoordCLE d)
    (isSemialgebraicEReal_auxEnergyEReal_comp n r c α A b)

end AuxEnergy

/-! ### 2. Serious-Step Auxiliary Trajectory, Merit Decrease, Cluster Set, and Subgradients -/

section SeriousAuxDefs

variable {d : ℕ}

/-- Serious-step 4-tuple trajectory `z_l = (U (k_{l+1}), W (k_l), U (k_l), Δ (k_l))`. -/
noncomputable def seriousAuxSeq (α κ : ℝ)
    (V U W Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (l : ℕ) :
    Fin 4 → Matrix.SymmFrobenius (Fin d) :=
  auxState (U (seriousStepIdx α κ V U Δ (l + 1))) (W (seriousStepIdx α κ V U Δ l))
    (U (seriousStepIdx α κ V U Δ l)) (Δ (seriousStepIdx α κ V U Δ l))

/-- Definitional unfolding of `Papers.arxiv_2105_12389.seriousAuxSeq`. -/
theorem seriousAuxSeq_def (α κ : ℝ) (V U W Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (l : ℕ) :
    seriousAuxSeq α κ V U W Δ l =
      auxState (U (seriousStepIdx α κ V U Δ (l + 1))) (W (seriousStepIdx α κ V U Δ l))
        (U (seriousStepIdx α κ V U Δ l)) (Δ (seriousStepIdx α κ V U Δ l)) := by rfl

/-- Evaluates `seriousAuxSeq` at index `0`. -/
@[simp, grind =] theorem seriousAuxSeq_zero (α κ : ℝ)
    (V U W Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (l : ℕ) :
    seriousAuxSeq α κ V U W Δ l 0 = U (seriousStepIdx α κ V U Δ (l + 1)) := by rfl

/-- Evaluates `seriousAuxSeq` at index `1`. -/
@[simp, grind =] theorem seriousAuxSeq_one (α κ : ℝ)
    (V U W Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (l : ℕ) :
    seriousAuxSeq α κ V U W Δ l 1 = W (seriousStepIdx α κ V U Δ l) := by rfl

/-- Evaluates `seriousAuxSeq` at index `2`. -/
@[simp, grind =] theorem seriousAuxSeq_two (α κ : ℝ)
    (V U W Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (l : ℕ) :
    seriousAuxSeq α κ V U W Δ l 2 = U (seriousStepIdx α κ V U Δ l) := by rfl

/-- Evaluates `seriousAuxSeq` at index `3`. -/
@[simp, grind =] theorem seriousAuxSeq_three (α κ : ℝ)
    (V U W Δ : ℕ → Matrix.SymmFrobenius (Fin d)) (l : ℕ) :
    seriousAuxSeq α κ V U W Δ l 3 = Δ (seriousStepIdx α κ V U Δ l) := by rfl

/-- Set of accumulation points `{z | MapClusterPt z atTop (seriousAuxSeq α κ V U W Δ)}`. -/
def seriousClusterSet (α κ : ℝ) (V U W Δ : ℕ → Matrix.SymmFrobenius (Fin d)) :
    Set (Fin 4 → Matrix.SymmFrobenius (Fin d)) :=
  {z | MapClusterPt z atTop (seriousAuxSeq α κ V U W Δ)}

/-- Definitional unfolding of `Papers.arxiv_2105_12389.seriousClusterSet`. -/
theorem seriousClusterSet_def (α κ : ℝ) (V U W Δ : ℕ → Matrix.SymmFrobenius (Fin d)) :
    seriousClusterSet α κ V U W Δ =
      {z | MapClusterPt z atTop (seriousAuxSeq α κ V U W Δ)} := by rfl

/-- Membership equivalence for `Papers.arxiv_2105_12389.seriousClusterSet`. -/
@[simp, grind =] theorem mem_seriousClusterSet_iff {α κ : ℝ}
    {V U W Δ : ℕ → Matrix.SymmFrobenius (Fin d)} {z : Fin 4 → Matrix.SymmFrobenius (Fin d)} :
    z ∈ seriousClusterSet α κ V U W Δ ↔
      MapClusterPt z atTop (seriousAuxSeq α κ V U W Δ) := by rfl

end SeriousAuxDefs

section SeriousAuxProps

private def fin4Tuple {α : Type*} (a₀ a₁ a₂ a₃ : α) : Fin 4 → α
  | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃

private noncomputable def auxSmoothGradVec {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (z : Fin 4 → Matrix.SymmFrobenius (Fin d)) :
    Fin 4 → Matrix.SymmFrobenius (Fin d) :=
  fin4Tuple (dcFirstGrad n c A b (z 0) - z 1 + α • (z 0 - z 2) - z 3)
    (-z 0) (α • (z 2 - z 0) + z 3) (z 2 - z 0)

private noncomputable def auxSmoothFDeriv {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (z : Fin 4 → Matrix.SymmFrobenius (Fin d)) :
    (Fin 4 → Matrix.SymmFrobenius (Fin d)) →L[ℝ] ℝ :=
  ∑ i : Fin 4, (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin d))
      (auxSmoothGradVec n c α A b z i)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Matrix.SymmFrobenius (Fin d)) i)

private lemma hasFDerivAt_auxSmooth {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (z : Fin 4 → Matrix.SymmFrobenius (Fin d)) :
    HasFDerivAt (auxSmooth n c α A b) (auxSmoothFDeriv n c α A b z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO
    (g := fun h : Fin 4 → Matrix.SymmFrobenius (Fin d) ↦ ‖h‖ ^ 2) ?_
    (Asymptotics.IsLittleO.of_norm_right
      ((Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto tendsto_norm_zero))
  refine Asymptotics.IsBigO.of_bound ((1 / (n : ℝ)) * ‖A‖ ^ 2 + 1 + 2 * |α| + 2)
    (Eventually.of_forall fun h ↦ ?_)
  have hrem : auxSmooth n c α A b (z + h) - auxSmooth n c α A b z - auxSmoothFDeriv n c α A b z h =
      (1 / (n : ℝ)) * ‖A (h 0)‖ ^ 2 - inner ℝ (h 0) (h 1) +
        (α / 2) * ‖h 0 - h 2‖ ^ 2 - inner ℝ (h 3) (h 0 - h 2) := by
    dsimp only [auxSmoothFDeriv, auxSmoothGradVec]
    rw [auxSmooth_def, auxSmooth_def, sum_apply, Fin.sum_univ_four,
      show (z + h) 0 - (z + h) 2 = (z 0 - z 2) + (h 0 - h 2) by simp only [Pi.add_apply]; abel,
      norm_add_sq_real]
    simp only [Pi.add_apply, dcFirst_add, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, InnerProductSpace.toDual_apply_apply, fin4Tuple, smul_sub,
      inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
      inner_smul_left, conj_trivial]
    rw [real_inner_comm (h 0) (z 1), real_inner_comm (h 3) (z 0), real_inner_comm (h 3) (z 2)]
    ring
  have h02 : ‖h 0 - h 2‖ ≤ 2 * ‖h‖ :=
    (norm_sub_le (h 0) (h 2)).trans (by linarith [norm_le_pi_norm h 0, norm_le_pi_norm h 2])
  have ht1 : |(1 / (n : ℝ)) * ‖A (h 0)‖ ^ 2| ≤ (1 / (n : ℝ)) * ‖A‖ ^ 2 * ‖h‖ ^ 2 := by
    rw [abs_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hAh := (A.le_opNorm (h 0)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm h 0) (norm_nonneg A))
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hAh 2
  have ht2 : |inner ℝ (h 0) (h 1)| ≤ ‖h‖ ^ 2 :=
    (abs_real_inner_le_norm (h 0) (h 1)).trans ((mul_le_mul (norm_le_pi_norm h 0)
      (norm_le_pi_norm h 1) (norm_nonneg _) (norm_nonneg _)).trans_eq (sq ‖h‖).symm)
  have ht3 : |(α / 2) * ‖h 0 - h 2‖ ^ 2| ≤ 2 * |α| * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg (sq_nonneg ‖h 0 - h 2‖)]
    have hsq : ‖h 0 - h 2‖ ^ 2 ≤ 4 * ‖h‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h02 2).trans_eq (by ring)
    nlinarith [abs_nonneg α]
  have ht4 : |inner ℝ (h 3) (h 0 - h 2)| ≤ 2 * ‖h‖ ^ 2 :=
    (abs_real_inner_le_norm (h 3) (h 0 - h 2)).trans
      ((mul_le_mul (norm_le_pi_norm h 3) h02 (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))
  rw [hrem, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖h‖)]
  linarith [abs_sub ((1 / (n : ℝ)) * ‖A (h 0)‖ ^ 2 - inner ℝ (h 0) (h 1) +
      (α / 2) * ‖h 0 - h 2‖ ^ 2) (inner ℝ (h 3) (h 0 - h 2)),
    abs_add_le ((1 / (n : ℝ)) * ‖A (h 0)‖ ^ 2 - inner ℝ (h 0) (h 1)) ((α / 2) * ‖h 0 - h 2‖ ^ 2),
    abs_sub ((1 / (n : ℝ)) * ‖A (h 0)‖ ^ 2) (inner ℝ (h 0) (h 1))]

private lemma continuous_auxSmoothFDeriv {d p : ℕ} (n : ℕ) (c α : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) : Continuous (auxSmoothFDeriv n c α A b) := by
  let proj (i : Fin 4) := ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 4 ↦ Matrix.SymmFrobenius (Fin d)) i
  let f (i : Fin 4) (z : Fin 4 → Matrix.SymmFrobenius (Fin d)) :=
    (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin d))
      (auxSmoothGradVec n c α A b z i)).comp (proj i)
  have hcoord (i : Fin 4) : Continuous (fun z ↦ auxSmoothGradVec n c α A b z i) := by
    fin_cases i
    · change Continuous fun z : Fin 4 → Matrix.SymmFrobenius (Fin d) ↦
        dcFirstGrad n c A b (z 0) - z 1 + α • (z 0 - z 2) - z 3
      have hc : Continuous fun z : Fin 4 → Matrix.SymmFrobenius (Fin d) ↦
          dcFirstGrad n c A b (z 0) := (continuous_dcFirstGrad n c A b).comp (continuous_apply 0)
      fun_prop
    · change Continuous fun z : Fin 4 → Matrix.SymmFrobenius (Fin d) ↦ -z 0; fun_prop
    · change Continuous fun z : Fin 4 → Matrix.SymmFrobenius (Fin d) ↦ α • (z 2 - z 0) + z 3
      fun_prop
    · change Continuous fun z : Fin 4 → Matrix.SymmFrobenius (Fin d) ↦ z 2 - z 0; fun_prop
  have hf (i : Fin 4) : Continuous (f i) :=
    ((ContinuousLinearMap.compL ℝ (Fin 4 → Matrix.SymmFrobenius (Fin d))
      (Matrix.SymmFrobenius (Fin d)) ℝ).flip (proj i)).continuous.comp
      ((InnerProductSpace.toDual ℝ _).continuous.comp (hcoord i))
  rw [show auxSmoothFDeriv n c α A b = fun z ↦ f 0 z + f 1 z + f 2 z + f 3 z from
    funext fun z ↦ Fin.sum_univ_four fun i ↦ f i z]
  exact (((hf 0).add (hf 1)).add (hf 2)).add (hf 3)

private lemma toDual_mem_frechetSubdiff_of_mem_subdifferential {d : ℕ}
    {f : Matrix.SymmFrobenius (Fin d) → EReal} {x v : Matrix.SymmFrobenius (Fin d)}
    (hv : v ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin d))) f x) :
    InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin d)) v ∈
      VariationalAnalysis.frechetSubdiff f x := by
  rw [TauCeti.mem_subdifferential_iff] at hv; rcases hv with ⟨hbot, htop, hineq⟩
  refine ⟨hbot, htop, fun ε hε ↦ Eventually.of_forall fun y ↦ ?_⟩
  have h1 : (((f x).toReal +
      (InnerProductSpace.toDual ℝ _ v) (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤
      (((f x).toReal + inner ℝ v (y - x) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by
      rw [InnerProductSpace.toDual_apply_apply]
      linarith [mul_nonneg hε.le (norm_nonneg (y - x))])
  refine h1.trans ?_
  rw [EReal.coe_add, EReal.coe_toReal htop hbot, real_inner_comm]
  simpa only [innerₗ_apply_apply] using hineq y

private lemma norm_toDual_comp_proj_le {d : ℕ} (v : Matrix.SymmFrobenius (Fin d)) (i : Fin 4) :
    ‖(InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius (Fin d)) v).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 ↦ Matrix.SymmFrobenius (Fin d)) i)‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun h ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm v (h i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) (norm_nonneg v))

private lemma dcSecond_eq_inner_of_mem_psdCone_of_mem_subdiff {d r : ℕ} {c : ℝ}
    {U W : Matrix.SymmFrobenius (Fin d)} (hc : 0 ≤ c) (hU : U ∈ ProperCone.psdCone (Fin d))
    (hW : W ∈ dcSecondSubdiff r c U) : dcSecond r c U = inner ℝ U W := by
  have heq := (fenchel_young_dcSecondConj_eq_iff hU).mpr
    (dcSecondSubdiff_subset_subdifferential_dcSecondCone hU hW)
  rw [dcSecondConj_eq_zero_of_mem_dcSecondSubdiff hc hW, zero_add, EReal.coe_eq_coe_iff] at heq
  exact heq

variable {d p n r : ℕ} {c α κ : ℝ}
  {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {b : EuclideanSpace ℝ (Fin p)} {ε : ℕ → ℝ} {U V W Δ : ℕ → Matrix.SymmFrobenius (Fin d)}

private lemma isSIPDCASeq_step (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (k : ℕ) :
    V k ∈ ProperCone.psdCone (Fin d) ∧
      IsMinOn (inexactSubprobObj n c α A b (W k) (U k) (Δ k))
        (ProperCone.psdCone (Fin d)) (V k) ∧
      ‖Δ k‖ ≤ ε k ∧
      (IsSeriousStep α κ V U Δ k →
        U (k + 1) = V k ∧ W (k + 1) ∈ dcSecondSubdiff r c (U (k + 1))) ∧
      (¬ IsSeriousStep α κ V U Δ k → U (k + 1) = U k ∧ W (k + 1) = W k) := by
  rw [isSIPDCASeq_def] at hseq
  exact hseq.2.2 k

/-- For `0 ≤ c`, `auxEnergyEReal` along `seriousAuxSeq` equals `(auxSmooth ... : EReal)`. -/
theorem IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_eq
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hc : 0 ≤ c) (l : ℕ) :
    auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l) =
      (auxSmooth n c α A b (seriousAuxSeq α κ V U W Δ l) : EReal) :=
  auxEnergyEReal_auxState_of_mem n r c α A b
    (hseq.mem_psdCone (seriousStepIdx α κ V U Δ (l + 1)))
    (mem_kyFanDualSet_of_mem_dcSecondSubdiff hc
      (hseq.mem_dcSecondSubdiff (seriousStepIdx α κ V U Δ l))) _ _

/-- Quantitative serious-step majorization: for `0 ≤ c` and infinitely many serious steps,
`dclssdpObj (U_{k_{l+1}}) + (κ * α / 2) * ‖U_{k_{l+1}} - U_{k_l}‖ ^ 2 ≤ (E(z_l)).toReal`. -/
theorem IsSIPDCASeq.dclssdpObj_add_quad_le_auxEnergyEReal_seriousAuxSeq
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hc : 0 ≤ c)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) (l : ℕ) :
    dclssdpObj n r c A b (U (seriousStepIdx α κ V U Δ (l + 1))) +
        (κ * α / 2) * ‖U (seriousStepIdx α κ V U Δ (l + 1)) -
          U (seriousStepIdx α κ V U Δ l)‖ ^ 2 ≤
      (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l)).toReal := by
  rw [hseq.auxEnergyEReal_seriousAuxSeq_eq hc l, EReal.toReal_coe, seriousAuxSeq_def,
    auxSmooth_auxState, dclssdpObj_eq_dcFirst_sub_dcSecond]
  set kl := seriousStepIdx α κ V U Δ l; set kl1 := seriousStepIdx α κ V U Δ (l + 1)
  have hlt := (isSeriousStep_iff.mp (isSeriousStep_seriousStepIdx hinf l)).le
  rw [← U_seriousStepIdx_succ_eq_V hseq hinf l] at hlt
  have hΔ : ‖Δ kl‖ * ‖U kl1 - U kl‖ ≤ ((1 - κ) * α / 2) * ‖U kl1 - U kl‖ ^ 2 := by
    simpa only [mul_assoc, sq] using mul_le_mul_of_nonneg_right hlt (norm_nonneg (U kl1 - U kl))
  linarith [real_inner_le_norm (Δ kl) (U kl1 - U kl),
    inner_le_dcSecond_of_mem_dcSecondSubdiff hc (hseq.mem_dcSecondSubdiff kl) (U kl1)]

/-- Serious-step objective majorization `(dclssdpObj (U_{k_{l+1}}) : EReal) ≤ E(z_l)`. -/
theorem IsSIPDCASeq.dclssdpObj_le_auxEnergyEReal_seriousAuxSeq
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hc : 0 ≤ c) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) (l : ℕ) :
    (dclssdpObj n r c A b (U (seriousStepIdx α κ V U Δ (l + 1))) : EReal) ≤
      auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l) := by
  have h := hseq.dclssdpObj_add_quad_le_auxEnergyEReal_seriousAuxSeq hc hinf l
  rw [hseq.auxEnergyEReal_seriousAuxSeq_eq hc l, EReal.toReal_coe] at h
  rw [hseq.auxEnergyEReal_seriousAuxSeq_eq hc l, EReal.coe_le_coe_iff]
  have hnn : 0 ≤ (κ * α / 2) *
      ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖ ^ 2 := by positivity
  linarith

/-- Sharp serious-step sufficient decrease of `auxEnergyEReal`:
`(E(z_{l+1})).toReal - (E(z_l)).toReal ≤ -(κ * α / 2) * ‖U_{k_{l+1}} - U_{k_l}‖ ^ 2`. -/
theorem IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_succ_sub_le
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hc : 0 ≤ c)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) (l : ℕ) :
    (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ (l + 1))).toReal -
        (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l)).toReal ≤
      -(κ * α / 2) * ‖U (seriousStepIdx α κ V U Δ (l + 1)) -
        U (seriousStepIdx α κ V U Δ l)‖ ^ 2 := by
  have hlo := hseq.dclssdpObj_add_quad_le_auxEnergyEReal_seriousAuxSeq hc hinf l
  rw [hseq.auxEnergyEReal_seriousAuxSeq_eq hc (l + 1), EReal.toReal_coe, seriousAuxSeq_def,
    auxSmooth_auxState]
  set kl1 := seriousStepIdx α κ V U Δ (l + 1); set kl2 := seriousStepIdx α κ V U Δ (l + 2)
  have hmin := isMinOn_iff.mp (isSIPDCASeq_step hseq kl1).2.1 (U kl1) (hseq.mem_psdCone kl1)
  rw [← U_seriousStepIdx_succ_eq_V hseq hinf (l + 1), inexactSubprobObj_def, inexactSubprobObj_def,
    sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hmin
  have heuler := dcSecond_eq_inner_of_mem_psdCone_of_mem_subdiff hc (hseq.mem_psdCone kl1)
    (hseq.mem_dcSecondSubdiff kl1)
  have hhi : dcFirst n c A b (U kl2) - inner ℝ (U kl2) (W kl1) +
      (α / 2) * ‖U kl2 - U kl1‖ ^ 2 - inner ℝ (Δ kl1) (U kl2 - U kl1) ≤
      dclssdpObj n r c A b (U kl1) := by
    rw [dclssdpObj_eq_dcFirst_sub_dcSecond, heuler, inner_sub_right]; linarith
  linarith

/-- Nonincreasingness (`Antitone`) of `(auxEnergyEReal ... (seriousAuxSeq ... l)).toReal`. -/
theorem IsSIPDCASeq.antitone_auxEnergyEReal_seriousAuxSeq
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hc : 0 ≤ c) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) :
    Antitone (fun l ↦ (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l)).toReal) :=
  antitone_nat_of_succ_le fun l ↦ by
    have hnn : 0 ≤ (κ * α / 2) *
        ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖ ^ 2 := by positivity
    linarith [hseq.auxEnergyEReal_seriousAuxSeq_succ_sub_le hc hinf l]

/-- Weakened positive-sign corollary of `auxEnergyEReal_seriousAuxSeq_succ_sub_le`. -/
theorem IsSIPDCASeq.auxEnergyEReal_seriousAuxSeq_succ_sub_le_pos
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hc : 0 ≤ c) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) (l : ℕ) :
    (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ (l + 1))).toReal -
        (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l)).toReal ≤
      (κ * α / 2) * ‖U (seriousStepIdx α κ V U Δ (l + 1)) -
        U (seriousStepIdx α κ V U Δ l)‖ ^ 2 := by
  have hnn : 0 ≤ (κ * α / 2) *
      ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖ ^ 2 := by positivity
  linarith [hseq.auxEnergyEReal_seriousAuxSeq_succ_sub_le hc hinf l]

/-- Compactness and nonemptiness of `seriousClusterSet`, with `Metric.infDist → 0`. -/
theorem IsSIPDCASeq.isCompact_and_nonempty_seriousClusterSet
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hn : 0 < n) (hc : 0 < c) (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hRIP : SatisfiesRIP r A)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) :
    IsCompact (seriousClusterSet α κ V U W Δ) ∧ (seriousClusterSet α κ V U W Δ).Nonempty ∧
      Tendsto (fun l ↦
        Metric.infDist (seriousAuxSeq α κ V U W Δ l) (seriousClusterSet α κ V U W Δ))
        atTop (𝓝 0) := by
  obtain ⟨BU, hBU⟩ := isBounded_iff_forall_norm_le.mp (hseq.isBounded_range_U hn hc hα hκ hRIP)
  let R : ℝ := max (max BU (c * Real.sqrt r)) (|(1 - κ) * α / 2| * (2 * BU))
  have hR_ball (l : ℕ) : seriousAuxSeq α κ V U W Δ l ∈
      Metric.closedBall (0 : Fin 4 → Matrix.SymmFrobenius (Fin d)) R := by
    have hBU0 : 0 ≤ BU := (norm_nonneg (U 0)).trans (hBU (U 0) ⟨0, rfl⟩)
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by dsimp [R]; positivity)).mpr fun i ↦ ?_
    fin_cases i
    · exact (hBU _ ⟨_, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (norm_le_mul_sqrt_of_mem_dcSecondSubdiff hc.le
        (hseq.mem_dcSecondSubdiff _)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hBU _ ⟨_, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have hs := (isSeriousStep_iff.mp (isSeriousStep_seriousStepIdx hinf l)).le
      rw [← U_seriousStepIdx_succ_eq_V hseq hinf l] at hs
      have hdiff : ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖ ≤
          2 * BU := (norm_sub_le _ _).trans
        ((add_le_add (hBU _ ⟨_, rfl⟩) (hBU _ ⟨_, rfl⟩)).trans_eq (two_mul BU).symm)
      exact hs.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)).trans (le_max_right _ _)))
  set Γ := seriousClusterSet α κ V U W Δ
  have hΓ_sub : Γ ⊆ Metric.closedBall 0 R := fun z hz ↦
    let ⟨φ, _, hlim⟩ := hz.tendsto_subseq
    Metric.isClosed_closedBall.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hR_ball (φ j))
  obtain ⟨zbar, _, φ₀, hφ₀, hlim₀⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hR_ball
  refine ⟨(isCompact_closedBall 0 R).of_isClosed_subset isClosed_setOfPred_clusterPt hΓ_sub,
    ⟨zbar, MapClusterPt.of_comp hφ₀.tendsto_atTop hlim₀.mapClusterPt⟩, ?_⟩
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  have hex_step (m : ℕ) : ∃ k : ℕ, m ≤ k ∧ δ ≤ Metric.infDist (seriousAuxSeq α κ V U W Δ k) Γ := by
    obtain ⟨k, hmk, hk⟩ := hfreq m
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk; exact ⟨k, hmk, hk⟩
  let ψ : ℕ → ℕ := fun j ↦ Nat.recOn j (Classical.choose (hex_step 0))
    fun _ prev ↦ Classical.choose (hex_step (prev + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
    (Classical.choose_spec (hex_step (ψ j + 1))).1
  have hψ_ge : ∀ j : ℕ, δ ≤ Metric.infDist (seriousAuxSeq α κ V U W Δ (ψ j)) Γ := by
    rintro (_ | m)
    · exact (Classical.choose_spec (hex_step 0)).2
    · exact (Classical.choose_spec (hex_step (ψ m + 1))).2
  obtain ⟨zstar, _, χ, hχ_mono, hχ_lim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall fun j ↦ hR_ball (ψ j)
  have hzstar_mem : zstar ∈ Γ :=
    MapClusterPt.of_comp (hψ_mono.comp hχ_mono).tendsto_atTop hχ_lim.mapClusterPt
  have hdist_lim : Tendsto (fun m ↦
      Metric.infDist (seriousAuxSeq α κ V U W Δ (ψ (χ m))) Γ) atTop (𝓝 0) := by
    simpa only [Metric.infDist_zero_of_mem hzstar_mem, Function.comp_def] using
      ((Metric.continuous_infDist_pt Γ).tendsto zstar).comp hχ_lim
  linarith [ge_of_tendsto' hdist_lim fun m ↦ hψ_ge (χ m)]

/-- Convergence of `(E(z_l)).toReal` to a finite limit `Υ` and constancy `E = Υ` on
`seriousClusterSet` (`0 ≤ c`, `0 ≤ α`, `0 ≤ κ`). -/
theorem IsSIPDCASeq.exists_tendsto_and_eq_on_seriousClusterSet
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hc : 0 ≤ c) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) :
    ∃ Υ : ℝ,
      Tendsto (fun l ↦ (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l)).toReal)
        atTop (𝓝 Υ) ∧
      ∀ z ∈ seriousClusterSet α κ V U W Δ, auxEnergyEReal n r c α A b z = (Υ : EReal) := by
  let E : ℕ → ℝ := fun l ↦ (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l)).toReal
  have hbdd : BddBelow (Set.range E) := ⟨0, by
    rintro _ ⟨l, rfl⟩
    have h1 := dclssdpObj_nonneg_of_mem_psdCone n r hc A b
      (hseq.mem_psdCone (seriousStepIdx α κ V U Δ (l + 1)))
    have h2 := hseq.dclssdpObj_add_quad_le_auxEnergyEReal_seriousAuxSeq hc hinf l
    have hnn : 0 ≤ (κ * α / 2) *
        ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖ ^ 2 := by positivity
    dsimp only [E]; linarith⟩
  have hlim : Tendsto E atTop (𝓝 (⨅ l, E l)) :=
    tendsto_atTop_ciInf (hseq.antitone_auxEnergyEReal_seriousAuxSeq hc hα hκ hinf) hbdd
  refine ⟨⨅ l, E l, hlim, fun z hz ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hz_lim⟩ := hz.tendsto_subseq
  have hz0_psd : z 0 ∈ ProperCone.psdCone (Fin d) :=
    (ProperCone.psdCone (Fin d)).isClosed.mem_of_tendsto ((tendsto_pi_nhds.mp hz_lim) 0)
      (Eventually.of_forall fun _ ↦ hseq.mem_psdCone _)
  have hz1_dual : z 1 ∈ kyFanDualSet d r c := mem_kyFanDualSet_iff.mpr fun X hX ↦
    le_of_tendsto' (tendsto_const_nhds.inner ((tendsto_pi_nhds.mp hz_lim) 1)) fun _ ↦
      mem_kyFanDualSet_iff.mp
        (mem_kyFanDualSet_of_mem_dcSecondSubdiff hc (hseq.mem_dcSecondSubdiff _)) X hX
  have hsmooth_cont : Continuous (auxSmooth n c α A b) :=
    continuous_iff_continuousAt.mpr fun w ↦ (hasFDerivAt_auxSmooth n c α A b w).continuousAt
  have hE_sub : Tendsto (fun j ↦ auxSmooth n c α A b (seriousAuxSeq α κ V U W Δ (φ j)))
      atTop (𝓝 (⨅ l, E l)) :=
    (hlim.comp hφ_mono.tendsto_atTop).congr fun j ↦ by
      dsimp only [Function.comp_apply, E]
      rw [hseq.auxEnergyEReal_seriousAuxSeq_eq hc (φ j), EReal.toReal_coe]
  rw [auxEnergyEReal_of_mem n r c α A b hz0_psd hz1_dual,
    tendsto_nhds_unique ((hsmooth_cont.tendsto z).comp hz_lim) hE_sub]

/-- Limiting-subdifferential nonemptiness and linear step-norm bound along `seriousAuxSeq`
(`0 ≤ c`, `0 < α`, `κ < 1`, and infinitely many serious steps). -/
theorem IsSIPDCASeq.exists_subdiff_bound_seriousAuxSeq
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ) (hc : 0 ≤ c) (hα : 0 < α) (hκ : κ < 1)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) :
    ∃ ρ > (0 : ℝ), ∀ l : ℕ,
      (VariationalAnalysis.limitingSubdiff (auxEnergyEReal n r c α A b)
        (seriousAuxSeq α κ V U W Δ l)).Nonempty ∧
      Metric.infDist 0 (VariationalAnalysis.limitingSubdiff (auxEnergyEReal n r c α A b)
          (seriousAuxSeq α κ V U W Δ l)) ≤
        ρ * ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖ := by
  let ρ : ℝ := 2 + α + (1 - κ) * α / 2
  have hcoef_pos : 0 < (1 - κ) * α / 2 := div_pos (mul_pos (sub_pos.mpr hκ) hα) zero_lt_two
  refine ⟨ρ, by dsimp [ρ]; positivity, fun l ↦ ?_⟩
  let φ : Fin 4 → Matrix.SymmFrobenius (Fin d) → EReal :=
    fin4Tuple (VariationalAnalysis.charIndicator
        (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))))
      (dcSecondConj r c) (fun _ ↦ 0) (fun _ ↦ 0)
  have hE_eq : auxEnergyEReal n r c α A b =
      fun y ↦ (∑ i : Fin 4, φ i (y i)) + (auxSmooth n c α A b y : EReal) := by
    ext y; rw [auxEnergyEReal_def, Fin.sum_univ_four]; simp [φ, fin4Tuple]
  set kl := seriousStepIdx α κ V U Δ l; set kl1 := seriousStepIdx α κ V U Δ (l + 1)
  have hUV : U kl1 = V kl := U_seriousStepIdx_succ_eq_V hseq hinf l
  obtain ⟨ζ, hζ, hkkt⟩ := (isMinOn_inexactSubprobObj_psdCone_iff hα.le
    (hseq.mem_psdCone kl1)).mp (hUV.symm ▸ (isSIPDCASeq_step hseq kl).2.1)
  let ξ : Fin 4 → Matrix.SymmFrobenius (Fin d) →L[ℝ] ℝ :=
    fin4Tuple (InnerProductSpace.toDual ℝ _ ζ) (InnerProductSpace.toDual ℝ _ (U kl)) 0 0
  have hξ_mem (i : Fin 4) :
      ξ i ∈ VariationalAnalysis.limitingSubdiff (φ i) (seriousAuxSeq α κ V U W Δ l i) := by
    fin_cases i
    · dsimp only [ξ, φ, fin4Tuple]
      rw [Fin.zero_eta, seriousAuxSeq_zero,
        VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone
          (hseq.mem_psdCone kl1), toDual_mem_limitingNormalCone_psdCone_iff]
      exact hζ
    · dsimp only [ξ, φ, fin4Tuple]; rw [Fin.mk_one, seriousAuxSeq_one]
      exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _
        (toDual_mem_frechetSubdiff_of_mem_subdifferential
          (mem_subdifferential_dcSecondConj_of_mem_dcSecondSubdiff hc
            (hseq.mem_psdCone kl) (hseq.mem_dcSecondSubdiff kl)))
    · exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin EReal.zero_ne_bot
        EReal.zero_ne_top (Eventually.of_forall fun _ ↦ le_rfl)
    · exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin EReal.zero_ne_bot
        EReal.zero_ne_top (Eventually.of_forall fun _ ↦ le_rfl)
  let proj (i : Fin 4) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ Matrix.SymmFrobenius (Fin d)) i
  let ω := (∑ i : Fin 4, (ξ i).comp (proj i)) +
    auxSmoothFDeriv n c α A b (seriousAuxSeq α κ V U W Δ l)
  have hfderiv_eq : fderiv ℝ (auxSmooth n c α A b) = auxSmoothFDeriv n c α A b :=
    funext fun y ↦ (hasFDerivAt_auxSmooth n c α A b y).fderiv
  have hω_mem : ω ∈ VariationalAnalysis.limitingSubdiff (auxEnergyEReal n r c α A b)
      (seriousAuxSeq α κ V U W Δ l) := by
    rw [hE_eq, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
      (hasFDerivAt_auxSmooth n c α A b _)
      (Eventually.of_forall fun y ↦ (hasFDerivAt_auxSmooth n c α A b y).differentiableAt)
      (hfderiv_eq ▸ (continuous_auxSmoothFDeriv n c α A b).continuousAt)]
    dsimp only [ω]; rw [add_sub_cancel_right]
    exact VariationalAnalysis.mem_limitingSubdiff_sum_pi hξ_mem
  have hω_simp : ω = (InnerProductSpace.toDual ℝ _ (U kl - U kl1)).comp (proj 1) +
      (InnerProductSpace.toDual ℝ _ (α • (U kl - U kl1) + Δ kl)).comp (proj 2) +
      (InnerProductSpace.toDual ℝ _ (U kl - U kl1)).comp (proj 3) := by
    ext h; dsimp only [ω, auxSmoothFDeriv, auxSmoothGradVec, ξ]
    rw [add_apply, sum_apply, sum_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp only [fin4Tuple]
    rw [seriousAuxSeq_zero, seriousAuxSeq_one, seriousAuxSeq_two, seriousAuxSeq_three]
    simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
      InnerProductSpace.toDual_apply_apply]
    have h0_zero : ζ + (dcFirstGrad n c A b (U kl1) - W kl + α • (U kl1 - U kl) - Δ kl) = 0 := by
      rw [← hkkt]; abel
    have h0_app : inner ℝ ζ (proj 0 h) + inner ℝ
        (dcFirstGrad n c A b (U kl1) - W kl + α • (U kl1 - U kl) - Δ kl) (proj 0 h) = 0 := by
      rw [← inner_add_left, h0_zero, inner_zero_left]
    have h1_app : inner ℝ (U kl) (proj 1 h) + inner ℝ (-U kl1) (proj 1 h) =
        inner ℝ (U kl - U kl1) (proj 1 h) := by rw [← inner_add_left, sub_eq_add_neg]
    linarith
  have hs := (isSeriousStep_iff.mp (isSeriousStep_seriousStepIdx hinf l)).le; rw [← hUV] at hs
  have hω_norm : ‖ω‖ ≤ ρ * ‖U kl1 - U kl‖ := by
    rw [hω_simp]
    let ω₁ := (InnerProductSpace.toDual ℝ _ (U kl - U kl1)).comp (proj 1)
    let ω₂ := (InnerProductSpace.toDual ℝ _ (α • (U kl - U kl1) + Δ kl)).comp (proj 2)
    let ω₃ := (InnerProductSpace.toDual ℝ _ (U kl - U kl1)).comp (proj 3)
    have hn1 : ‖ω₁‖ ≤ ‖U kl - U kl1‖ := norm_toDual_comp_proj_le (U kl - U kl1) 1
    have hn2 : ‖ω₂‖ ≤ ‖α • (U kl - U kl1) + Δ kl‖ :=
      norm_toDual_comp_proj_le (α • (U kl - U kl1) + Δ kl) 2
    have hn3 : ‖ω₃‖ ≤ ‖U kl - U kl1‖ := norm_toDual_comp_proj_le (U kl - U kl1) 3
    have hrev : ‖U kl - U kl1‖ = ‖U kl1 - U kl‖ := norm_sub_rev _ _
    have hmid : ‖α • (U kl - U kl1) + Δ kl‖ ≤ α * ‖U kl1 - U kl‖ + ‖Δ kl‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hα.le, hrev])
    have htri : ‖ω₁ + ω₂ + ω₃‖ ≤ ‖ω₁‖ + ‖ω₂‖ + ‖ω₃‖ :=
      (norm_add_le (ω₁ + ω₂) ω₃).trans (add_le_add (norm_add_le ω₁ ω₂) le_rfl)
    change ‖ω₁ + ω₂ + ω₃‖ ≤ ρ * ‖U kl1 - U kl‖; dsimp only [ρ]; linarith
  exact ⟨⟨ω, hω_mem⟩,
    (Metric.infDist_le_dist_of_mem hω_mem).trans ((dist_zero_left ω).trans_le hω_norm)⟩

end SeriousAuxProps

/-! ### 3. Global Finite-Length Convergence via Uniformized Kurdyka–Łojasiewicz Theory -/

section GlobalKLConvergence

variable {d p n r : ℕ} {c α κ : ℝ}
  {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
  {b : EuclideanSpace ℝ (Fin p)} {ε : ℕ → ℝ} {U V W Δ : ℕ → Matrix.SymmFrobenius (Fin d)}

private theorem tendsto_of_summable_norm_sub {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {u : ℕ → E} (hsum : Summable (fun k ↦ ‖u (k + 1) - u k‖)) :
    ∃ ubar : E, Tendsto u atTop (𝓝 ubar) :=
  let hvec : Summable (fun k ↦ u (k + 1) - u k) := hsum.of_norm
  ⟨u 0 + ∑' k, (u (k + 1) - u k),
    ((tendsto_const_nhds (x := u 0)).add hvec.hasSum.tendsto_sum_nat).congr fun K ↦ by
      rw [Finset.sum_range_sub, add_sub_cancel]⟩

private theorem summable_of_kl_descent {E step : ℕ → ℝ} {Υ a κ α ρ : ℝ} {φ : ℝ → ℝ} {L : ℕ}
    (hφ : TauCeti.IsDesingularizingOn a φ) (hκ : 0 < κ) (hα : 0 < α) (hρ : 0 < ρ)
    (hstep_pos : ∀ l, 0 < step l) (hE_gt : ∀ l, Υ < E l) (hanti : Antitone E)
    (hdec : ∀ l, (κ * α / 2) * step l ^ 2 ≤ E l - E (l + 1)) (hL_lt : ∀ l ≥ L, E l < Υ + a)
    (hkl : ∀ l ≥ L, 1 ≤ deriv φ (E l - Υ) * (ρ * step l)) : Summable step := by
  have hka : 0 < κ * α := mul_pos hκ hα
  have hcoef : 0 < κ * α / 2 := div_pos hka zero_lt_two
  have hstep_tele : ∀ l ≥ L,
      step l ≤ (2 * ρ / (κ * α)) * (φ (E l - Υ) - φ (E (l + 1) - Υ)) := fun l hl ↦ by
    have hconc := hφ.mul_sub_le_sub (sub_pos.mpr (hE_gt (l + 1))).le
      (sub_le_sub_right (hanti (Nat.le_succ l)) Υ) (by linarith [hL_lt l hl])
      (sub_pos.mpr (hE_gt l))
    rw [show (E l - Υ) - (E (l + 1) - Υ) = E l - E (l + 1) by ring] at hconc
    have hprod : (κ * α / 2) * step l * step l ≤
        (ρ * (φ (E l - Υ) - φ (E (l + 1) - Υ))) * step l := by
      have hnn_E : 0 ≤ E l - E (l + 1) := le_trans (by positivity) (hdec l)
      calc (κ * α / 2) * step l * step l = (κ * α / 2) * step l ^ 2 := by ring
        _ ≤ E l - E (l + 1) := hdec l
        _ = 1 * (E l - E (l + 1)) := (one_mul _).symm
        _ ≤ (deriv φ (E l - Υ) * (ρ * step l)) * (E l - E (l + 1)) :=
            mul_le_mul_of_nonneg_right (hkl l hl) hnn_E
        _ = (deriv φ (E l - Υ) * (E l - E (l + 1))) * (ρ * step l) := by ring
        _ ≤ (φ (E l - Υ) - φ (E (l + 1) - Υ)) * (ρ * step l) :=
            mul_le_mul_of_nonneg_right hconc (mul_nonneg hρ.le (hstep_pos l).le)
        _ = (ρ * (φ (E l - Υ) - φ (E (l + 1) - Υ))) * step l := by ring
    have hcancel := le_of_mul_le_mul_right hprod (hstep_pos l)
    calc step l = ((κ * α / 2) * step l) / (κ * α / 2) := by field_simp [hka.ne']
      _ ≤ (ρ * (φ (E l - Υ) - φ (E (l + 1) - Υ))) / (κ * α / 2) :=
          div_le_div_of_nonneg_right hcancel hcoef.le
      _ = (2 * ρ / (κ * α)) * (φ (E l - Υ) - φ (E (l + 1) - Υ)) := by field_simp [hka.ne']
  refine (summable_nat_add_iff L).mp <|
    summable_of_sum_range_le (c := (2 * ρ / (κ * α)) * φ (E L - Υ))
      (fun m ↦ (hstep_pos (m + L)).le) fun K ↦ ?_
  have hle := Finset.sum_le_sum fun m (_ : m ∈ Finset.range K) ↦
    hstep_tele (m + L) (Nat.le_add_left L m)
  have htele := Finset.sum_range_sub' (fun m ↦ φ (E (m + L) - Υ)) K
  simp only [Nat.zero_add,
    show ∀ m, m + 1 + L = (m + L) + 1 from fun m ↦ Nat.succ_add m L] at htele
  rw [← Finset.mul_sum, htele] at hle
  have hφ_end_nn : 0 ≤ φ (E (K + L) - Υ) :=
    hφ.nonneg ⟨(sub_pos.mpr (hE_gt (K + L))).le, by linarith [hL_lt (K + L) (Nat.le_add_left L K)]⟩
  have hscale_nn : 0 ≤ 2 * ρ / (κ * α) := by positivity
  nlinarith

private theorem hasLocalSubdiffKLAt_auxEnergyEReal_of_mem {d p n r : ℕ} {c α : ℝ}
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)} {w : Fin 4 → Matrix.SymmFrobenius (Fin d)}
    (hw : w 0 ∈ ProperCone.psdCone (Fin d)) (hw1 : w 1 ∈ kyFanDualSet d r c) :
    VariationalAnalysis.HasLocalSubdiffKLAt (auxEnergyEReal n r c α A b) w := by
  have hsemi := isSemialgebraicEReal_auxEnergyEReal_comp n r c α A b (d := d)
  have htop : (auxEnergyEReal n r c α A b ∘ auxCoordCLE d) ((auxCoordCLE d).symm w) ≠ ⊤ := by
    rw [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
      auxEnergyEReal_of_mem n r c α A b hw hw1]; exact EReal.coe_ne_top _
  have hloc := VariationalAnalysis.hasLocalSubdiffKLAt_of_isSemialgebraicEReal hsemi htop
  rwa [VariationalAnalysis.hasLocalSubdiffKLAt_comp_continuousLinearEquiv (auxCoordCLE d),
    ContinuousLinearEquiv.apply_symm_apply] at hloc

/-- **Global finite-length KL convergence of serious-step stability centers**: under `0 < n`,
`0 < c`, `0 < α`, `0 < κ`, `κ < 1`, `SatisfiesRIP r A`, and infinitely many serious steps,
`∑_l ‖U (k_{l+1}) - U (k_l)‖ < ∞` and `U (k_l)` converges to a DC stationary point `Ubar`. -/
theorem IsSIPDCASeq.summable_and_tendsto_seriousStepIdx
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hn : 0 < n) (hc : 0 < c) (hα : 0 < α) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hRIP : SatisfiesRIP r A) (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) :
    Summable (fun l ↦ ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖) ∧
      ∃ Ubar : Matrix.SymmFrobenius (Fin d), IsDCStationaryPt n r c A b Ubar ∧
        Tendsto (fun l ↦ U (seriousStepIdx α κ V U Δ l)) atTop (𝓝 Ubar) := by
  obtain ⟨hΓ_comp, hΓ_ne, hdist_lim⟩ :=
    hseq.isCompact_and_nonempty_seriousClusterSet hn hc hα.le hκ0.le hRIP hinf
  obtain ⟨Υ, hE_lim, hE_const⟩ :=
    hseq.exists_tendsto_and_eq_on_seriousClusterSet hc.le hα.le hκ0.le hinf
  obtain ⟨ρ, hρ_pos, hsubdiff⟩ := hseq.exists_subdiff_bound_seriousAuxSeq hc.le hα hκ1 hinf
  have hanti := hseq.antitone_auxEnergyEReal_seriousAuxSeq hc.le hα.le hκ0.le hinf
  have hstep_pos (l : ℕ) :
      0 < ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (U_seriousStepIdx_succ_ne hseq hinf l))
  have hE_gt (l : ℕ) :
      Υ < (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l)).toReal := by
    have hge : Υ ≤ (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ (l + 1))).toReal :=
      le_of_tendsto (hE_lim.comp (tendsto_add_atTop_nat (l + 1)))
        (Eventually.of_forall fun m ↦ hanti (Nat.le_add_left (l + 1) m))
    linarith [hseq.auxEnergyEReal_seriousAuxSeq_succ_sub_le hc.le hinf l,
      mul_pos (div_pos (mul_pos hκ0 hα) zero_lt_two) (sq_pos_of_pos (hstep_pos l))]
  have hkl_Γ (w : Fin 4 → Matrix.SymmFrobenius (Fin d)) (hw : w ∈ seriousClusterSet α κ V U W Δ) :
      VariationalAnalysis.HasLocalSubdiffKLAt (auxEnergyEReal n r c α A b) w := by
    obtain ⟨φ, _, hz_lim⟩ := hw.tendsto_subseq
    exact hasLocalSubdiffKLAt_auxEnergyEReal_of_mem
      ((ProperCone.psdCone (Fin d)).isClosed.mem_of_tendsto ((tendsto_pi_nhds.mp hz_lim) 0)
        (Eventually.of_forall fun _ ↦ hseq.mem_psdCone _))
      (mem_kyFanDualSet_iff.mpr fun X hX ↦
        le_of_tendsto' (tendsto_const_nhds.inner ((tendsto_pi_nhds.mp hz_lim) 1)) fun _ ↦
          mem_kyFanDualSet_iff.mp
            (mem_kyFanDualSet_of_mem_dcSecondSubdiff hc.le (hseq.mem_dcSecondSubdiff _)) X hX)
  obtain ⟨ε_kl, hε_kl, a, ha, φ, hφ, hunif⟩ :=
    uniformized_kl_on_compact hΓ_comp hΓ_ne hE_const hkl_Γ
  obtain ⟨w₀, hw₀⟩ := hΓ_ne
  have hw₀_val : (auxEnergyEReal n r c α A b w₀).toReal = Υ := by
    rw [hE_const w₀ hw₀, EReal.toReal_coe]
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((hdist_lim.eventually (Iio_mem_nhds hε_kl)).and
      (hE_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right Υ ha))))
  have hsum : Summable (fun l ↦
      ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖) :=
    summable_of_kl_descent
      (E := fun l ↦ (auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l)).toReal)
      (step := fun l ↦ ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖)
      hφ hκ0 hα hρ_pos hstep_pos hE_gt hanti
      (fun l ↦ by linarith [hseq.auxEnergyEReal_seriousAuxSeq_succ_sub_le hc.le hinf l])
      (fun l hl ↦ (hL l hl).2) fun l hl ↦ by
        obtain ⟨hne_sub, hdist_sub⟩ := hsubdiff l
        have htop : auxEnergyEReal n r c α A b (seriousAuxSeq α κ V U W Δ l) ≠ ⊤ := by
          rw [hseq.auxEnergyEReal_seriousAuxSeq_eq hc.le l]; exact EReal.coe_ne_top _
        have hkl_l := hunif w₀ hw₀ _ (hL l hl).1 (auxEnergyEReal_ne_bot n r c α A b _) htop
          (hw₀_val.symm ▸ hE_gt l) (hw₀_val.symm ▸ (hL l hl).2) hne_sub
        rw [hw₀_val] at hkl_l
        have hd_pos := hφ.deriv_pos ⟨sub_pos.mpr (hE_gt l), by linarith [(hL l hl).2]⟩
        exact hkl_l.trans (mul_le_mul_of_nonneg_left hdist_sub hd_pos.le)
  obtain ⟨Ubar, hUbar_lim⟩ := tendsto_of_summable_norm_sub
    (E := Matrix.SymmFrobenius (Fin d)) (u := fun l ↦ U (seriousStepIdx α κ V U Δ l)) hsum
  have hcl : MapClusterPt Ubar atTop U :=
    MapClusterPt.of_comp (strictMono_seriousStepIdx hinf).tendsto_atTop hUbar_lim.mapClusterPt
  exact ⟨hsum, Ubar, hseq.isDCStationaryPt_of_mapClusterPt_of_infinite hc.le hα hκ0 hinf hcl,
    hUbar_lim⟩

/-- Exact equality of total step lengths `∑' k, ‖U (k + 1) - U k‖ = ∑' l, ‖U (k_{l+1}) - U (k_l)‖`
when infinitely many serious steps occur. -/
theorem IsSIPDCASeq.tsum_norm_sub_eq_seriousStepIdx
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) :
    ∑' k : ℕ, ‖U (k + 1) - U k‖ =
      ∑' l : ℕ, ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖ := by
  classical
  have hzero : Function.support (fun k : ℕ ↦ ‖U (k + 1) - U k‖) ⊆
      Set.range (seriousStepIdx α κ V U Δ) := fun k hk ↦ by
    rw [Function.mem_support] at hk
    have hs : IsSeriousStep α κ V U Δ k := by
      by_contra hns; exact hk (by simp [((isSIPDCASeq_step hseq k).2.2.2.2 hns).1])
    exact ⟨Nat.count (IsSeriousStep α κ V U Δ) k,
      (seriousStepIdx_def α κ V U Δ _).trans (Nat.nth_count hs)⟩
  rw [← (strictMono_seriousStepIdx hinf).injective.tsum_eq hzero]
  exact tsum_congr fun l ↦ by rw [U_seriousStepIdx_succ hseq hinf l]

/-- **Global finite-length convergence of the full s-iPDCA trajectory under infinitely many serious
steps**: `∑_k ‖U (k + 1) - U k‖ < ∞` and `U k` converges to a DC stationary point `Ubar`. -/
theorem IsSIPDCASeq.summable_and_tendsto_of_infinite
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hn : 0 < n) (hc : 0 < c) (hα : 0 < α) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hRIP : SatisfiesRIP r A) (hinf : {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite) :
    Summable (fun k ↦ ‖U (k + 1) - U k‖) ∧
      ∃ Ubar : Matrix.SymmFrobenius (Fin d),
        IsDCStationaryPt n r c A b Ubar ∧ Tendsto U atTop (𝓝 Ubar) := by
  classical
  obtain ⟨hsum_ser, Ubar, hstat, hlim_ser⟩ :=
    hseq.summable_and_tendsto_seriousStepIdx hn hc hα hκ0 hκ1 hRIP hinf
  have hvanish : ∀ k ∉ Set.range (seriousStepIdx α κ V U Δ), ‖U (k + 1) - U k‖ = 0 := fun k hk ↦ by
    have hns : ¬ IsSeriousStep α κ V U Δ k := fun hs ↦
      hk ⟨Nat.count (IsSeriousStep α κ V U Δ) k,
        (seriousStepIdx_def α κ V U Δ _).trans (Nat.nth_count hs)⟩
    simp [((isSIPDCASeq_step hseq k).2.2.2.2 hns).1]
  have hcomp : ((fun k ↦ ‖U (k + 1) - U k‖) ∘ seriousStepIdx α κ V U Δ) =
      fun l ↦ ‖U (seriousStepIdx α κ V U Δ (l + 1)) - U (seriousStepIdx α κ V U Δ l)‖ :=
    funext fun l ↦ by dsimp only [Function.comp_apply]; rw [U_seriousStepIdx_succ hseq hinf l]
  have hsum_full := ((strictMono_seriousStepIdx hinf).injective.summable_iff hvanish).mp
    (hcomp ▸ hsum_ser)
  obtain ⟨U', hU'_lim⟩ :=
    tendsto_of_summable_norm_sub (E := Matrix.SymmFrobenius (Fin d)) (u := U) hsum_full
  have hU'_eq :=
    tendsto_nhds_unique (hU'_lim.comp (strictMono_seriousStepIdx hinf).tendsto_atTop) hlim_ser
  exact ⟨hsum_full, Ubar, hstat, hU'_eq ▸ hU'_lim⟩

/-- **Unconditional global finite-length convergence of s-iPDCA** (covering both finitely and
infinitely many serious steps): under `0 < n`, `0 < c`, `0 < α`, `0 < κ`, `κ < 1`,
`Tendsto ε atTop (𝓝 0)`, and `SatisfiesRIP r A`, `∑_k ‖U (k + 1) - U k‖ < ∞` and `U k` converges to
a DC stationary point `Ubar`. -/
theorem IsSIPDCASeq.summable_and_tendsto_isDCStationaryPt
    (hseq : IsSIPDCASeq n r c α κ A b ε U V W Δ)
    (hn : 0 < n) (hc : 0 < c) (hα : 0 < α) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hε : Tendsto ε atTop (𝓝 0)) (hRIP : SatisfiesRIP r A) :
    Summable (fun k ↦ ‖U (k + 1) - U k‖) ∧
      ∃ Ubar : Matrix.SymmFrobenius (Fin d),
        IsDCStationaryPt n r c A b Ubar ∧ Tendsto U atTop (𝓝 Ubar) := by
  rcases {k : ℕ | IsSeriousStep α κ V U Δ k}.finite_or_infinite with hfin | hinf
  · classical
    let khat : ℕ := hfin.toFinset.sup id
    have hnull : ∀ k > khat, ¬ IsSeriousStep α κ V U Δ k := fun k hk hs ↦
      hk.not_ge (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hs))
    have hstat := (hseq.tendsto_V_succ_and_isDCStationaryPt_of_not_isSeriousStep hα hκ1 hε hnull).2
    have hsum : Summable (fun k ↦ ‖U (k + 1) - U k‖) :=
      summable_of_ne_finset_zero (s := Finset.range (khat + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        simp [((isSIPDCASeq_step hseq k).2.2.2.2 (hnull k hk)).1]
    have hlim : Tendsto U atTop (𝓝 (U (khat + 1))) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨khat + 1, fun k hk ↦
        ((hseq.eq_of_not_isSeriousStep_range hk fun m hm _ ↦ hnull m hm).1).symm⟩)
    exact ⟨hsum, U (khat + 1), hstat, hlim⟩
  · exact hseq.summable_and_tendsto_of_infinite hn hc hα hκ0 hκ1 hRIP hinf

end GlobalKLConvergence

/-! ### 4. Universal-Rank Remark Counterexample and Joint Intended-Domain SDPP Benchmark -/

section CounterexampleAndBenchmark

/-- Non-degenerate counterexample refuting the universal-minimizer rank-equality reading of the
exact-penalty remark: at `d = 3, p = 1, n = 1, r = 2, rhat = 1, c_hat = 1, c = 2` with
`τ = fun _ ↦ e₀`, `A = sdppLinearOp τ ≠ 0`, and `b = e₀ ≠ 0`, `U_chat = outerSelf e₀ ≠ 0`
globally minimizes `dclssdpObj 1 2 c_hat A b` on `ProperCone.psdCone (Fin 3)` with
`U_chat.toMatrix.rank = 1 = rhat < r`, while `U_c = outerSelf e₀ + outerSelf e₁ ≠ 0` also globally
minimizes `dclssdpObj 1 2 c A b` on `ProperCone.psdCone (Fin 3)` yet has
`U_c.toMatrix.rank = 2 ≠ rhat`. -/
theorem exists_counterexample_remark_universal_rank_eq :
    ∃ (d p n r rhat : ℕ) (c_hat c : ℝ)
      (τ : Fin p → EuclideanSpace ℝ (Fin d))
      (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
      (b : EuclideanSpace ℝ (Fin p)) (U_chat U_c : Matrix.SymmFrobenius (Fin d)),
      0 < d ∧ 0 < p ∧ 0 < n ∧ 1 ≤ r ∧ r < d ∧ 0 < rhat ∧ rhat < r ∧ 0 < c_hat ∧ c_hat < c ∧
      A = sdppLinearOp τ ∧ A ≠ 0 ∧ b ≠ 0 ∧ U_chat ≠ 0 ∧ U_c ≠ 0 ∧
      U_chat ∈ ProperCone.psdCone (Fin d) ∧
      IsMinOn (dclssdpObj n r c_hat A b) (ProperCone.psdCone (Fin d)) U_chat ∧
      U_chat.toMatrix.rank = rhat ∧ U_c ∈ ProperCone.psdCone (Fin d) ∧
      IsMinOn (dclssdpObj n r c A b) (ProperCone.psdCone (Fin d)) U_c ∧
      U_c.toMatrix.rank = 2 ∧ U_c.toMatrix.rank ≠ rhat := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let τ : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ e₀
  let A := sdppLinearOp τ
  let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let U_chat := Matrix.SymmFrobenius.outerSelf e₀
  let U_c := Matrix.SymmFrobenius.outerSelf e₀ + Matrix.SymmFrobenius.outerSelf e₁
  have hinner_00 : inner ℝ (Matrix.SymmFrobenius.outerSelf e₀)
      (Matrix.SymmFrobenius.outerSelf e₀) = 1 := by
    rw [Matrix.SymmFrobenius.inner_outerSelf_right, dotProduct, Fin.sum_univ_three]
    simp [Matrix.mulVec, dotProduct, e₀, PiLp.single_apply]
  have hinner_01 : inner ℝ (Matrix.SymmFrobenius.outerSelf e₀)
      (Matrix.SymmFrobenius.outerSelf e₁) = 0 := by
    rw [Matrix.SymmFrobenius.inner_outerSelf_right, dotProduct, Fin.sum_univ_three]
    simp [Matrix.mulVec, dotProduct, e₀, e₁, PiLp.single_apply]
  have hA_chat : A U_chat = b := by
    ext i; fin_cases i
    rw [sdppLinearOp_apply_ofLp]
    simpa [A, τ, U_chat, b] using hinner_00
  have hA_c : A U_c = b := by
    ext i; fin_cases i
    rw [sdppLinearOp_apply_ofLp]
    simp only [τ, U_c, inner_add_right, hinner_00, hinner_01, add_zero]
    simp [b]
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have h00 : b.ofLp 0 = 0 := by rw [h0, PiLp.zero_apply]
    simp [b] at h00
  have hA_ne : A ≠ 0 := fun h0 ↦ hb_ne (by simpa [h0] using hA_chat.symm)
  have hU_chat_ne : U_chat ≠ 0 := fun h0 ↦ hb_ne (by simpa [h0] using hA_chat.symm)
  have hU_c_ne : U_c ≠ 0 := fun h0 ↦ hb_ne (by simpa [h0] using hA_c.symm)
  have hU_chat_psd : U_chat ∈ ProperCone.psdCone (Fin 3) := ProperCone.outerSelf_mem_psdCone e₀
  have hU_c_psd : U_c ∈ ProperCone.psdCone (Fin 3) :=
    (ProperCone.psdCone (Fin 3)).add_mem (ProperCone.outerSelf_mem_psdCone e₀)
      (ProperCone.outerSelf_mem_psdCone e₁)
  have hchat_lin : U_chat.toMatrix.toEuclideanLin e₀ = e₀ := by
    ext i; fin_cases i <;> simp [U_chat, Matrix.toLpLin_apply, e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h00 : e₀.ofLp 0 = 0 := by rw [h0, PiLp.zero_apply]
    simp [e₀] at h00
  have hchat_rk : U_chat.toMatrix.rank = 1 := by
    refine le_antisymm ?_ ?_
    · have hgram : U_chat = gramSymm (Matrix.of fun i (_ : Fin 1) ↦ e₀.ofLp i) := by
        ext i j; simp [U_chat, Matrix.mul_apply]
      rw [hgram]; exact rank_toMatrix_gramSymm_le _
    · rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      have he₀_mem : e₀ ∈ LinearMap.range U_chat.toMatrix.toEuclideanLin := ⟨e₀, hchat_lin⟩
      have he₀_sub_ne :
          (⟨e₀, he₀_mem⟩ : LinearMap.range U_chat.toMatrix.toEuclideanLin) ≠ 0 :=
        fun h0 ↦ he₀_ne (congrArg Subtype.val h0)
      have : Nontrivial (LinearMap.range U_chat.toMatrix.toEuclideanLin) :=
        ⟨⟨_, 0, he₀_sub_ne⟩⟩
      exact Module.finrank_pos
  have hc_lin0 : U_c.toMatrix.toEuclideanLin e₀ = e₀ := by
    ext i; fin_cases i <;> simp [U_c, Matrix.toLpLin_apply, e₀, e₁]
  have hc_lin1 : U_c.toMatrix.toEuclideanLin e₁ = e₁ := by
    ext i; fin_cases i <;> simp [U_c, Matrix.toLpLin_apply, e₀, e₁]
  have hc_rk : U_c.toMatrix.rank = 2 := by
    refine le_antisymm ?_ ?_
    · let P : Matrix (Fin 3) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if j = 0 then e₀.ofLp i else e₁.ofLp i
      have hgram : U_c = gramSymm P := by
        ext i j; simp [U_c, P, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hgram]; exact rank_toMatrix_gramSymm_le P
    · rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e₀, e₁]
      have hv_mem : ∀ k : Fin 2, v k ∈ LinearMap.range U_c.toMatrix.toEuclideanLin := by
        intro k; fin_cases k
        · exact ⟨e₀, hc_lin0⟩
        · exact ⟨e₁, hc_lin1⟩
      have hv_li : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg k
        have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 0) hg
        have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w.ofLp 1) hg
        simp [v, Fin.sum_univ_two, e₀, e₁] at h0 h1
        fin_cases k <;> simp [h0, h1]
      have hspan_le :
          Submodule.span ℝ (Set.range v) ≤ LinearMap.range U_c.toMatrix.toEuclideanLin :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hv_mem)
      simpa [finrank_span_eq_card hv_li] using Submodule.finrank_mono hspan_le
  have hmin_of (c' : ℝ) (hc' : 0 ≤ c') {U : Matrix.SymmFrobenius (Fin 3)}
      (hU : U ∈ ProperCone.psdCone (Fin 3)) (hAU : A U = b) (hrk : U.toMatrix.rank ≤ 2) :
      IsMinOn (dclssdpObj 1 2 c' A b) (ProperCone.psdCone (Fin 3)) U := by
    have hobj0 : dclssdpObj 1 2 c' A b U = 0 := by
      have hgap := (kyFanPenaltyGap_eq_zero_iff_rank_le hU).mpr hrk
      simp [dclssdpObj_def, lssdpObj_def, hAU, hgap]
    exact isMinOn_iff.mpr fun V hV ↦
      hobj0.le.trans (dclssdpObj_nonneg_of_mem_psdCone 1 2 hc' A b hV)
  refine ⟨3, 1, 1, 2, 1, 1, 2, τ, A, b, U_chat, U_c,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by norm_num, by norm_num, rfl, hA_ne, hb_ne, hU_chat_ne, hU_c_ne,
    hU_chat_psd, hmin_of 1 zero_le_one hU_chat_psd hA_chat (by omega), hchat_rk,
    hU_c_psd, hmin_of 2 (by norm_num) hU_c_psd hA_c hc_rk.le, hc_rk, by rw [hc_rk]; decide⟩

private lemma rank_le_one_det_eq_zero_symm2 {U : Matrix.SymmFrobenius (Fin 2)}
    (hr : U.toMatrix.rank ≤ 1) : U.toMatrix 0 0 * U.toMatrix 1 1 = U.toMatrix 0 1 ^ 2 := by
  have hdet : U.toMatrix.det = 0 := by
    by_contra hne
    have hu := (Matrix.isUnit_iff_isUnit_det U.toMatrix).mpr (IsUnit.mk0 _ hne)
    have hrk : U.toMatrix.rank = 2 := by rw [Matrix.rank_of_isUnit U.toMatrix hu, Fintype.card_fin]
    omega
  rw [Matrix.det_fin_two, U.toMatrix_apply_comm 1 0, ← sq, sub_eq_zero] at hdet; exact hdet

/-- **Intended-domain joint non-vacuity benchmark**: on `d × d` symmetric matrices with `d = 2`,
target rank `r = 1`, sample size `n = 5`, and `p = 4` rational pairwise feature differences
`τ = (![4/5, 0], ![0, 4/5], ![3/5, 3/5], ![3/5, -3/5])`, the measurement operator
`A = sdppLinearOp τ`, target `b = 0`, parameters `c = 1`, `α = 1`, `κ = 1/2`, tolerance schedule
`ε k = 1 / (k + 1)`, and explicit geometric rank-`1` trajectory `U k = (3125 / 3961) ^ k • E₀`
(`E₀ = outerSelf ![1, 0] ≠ 0`, `V k = U (k + 1)`, `W k = E₀`, `Δ k = 0`) satisfy every hypothesis
of the exact-penalty, subsequential-convergence, and global KL convergence theorems simultaneously
under standard Lean axioms. -/
theorem exists_joint_nonvacuous_sipdca_sdpp :
    ∃ (d r n p : ℕ) (c α κ : ℝ) (τ : Fin p → EuclideanSpace ℝ (Fin d))
      (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
      (b : EuclideanSpace ℝ (Fin p)) (ε : ℕ → ℝ) (U V W Δ : ℕ → Matrix.SymmFrobenius (Fin d)),
      1 ≤ r ∧ r < d ∧ 0 < n ∧ 0 < p ∧ 0 < c ∧ 0 < α ∧ 0 < κ ∧ κ < 1 ∧
      Antitone ε ∧ (∀ k, 0 ≤ ε k) ∧ Tendsto ε atTop (𝓝 0) ∧
      A = sdppLinearOp τ ∧ SatisfiesRIP r A ∧ U 0 ≠ 0 ∧ (U 0).toMatrix.rank = r ∧
      IsSIPDCASeq n r c α κ A b ε U V W Δ ∧ {k : ℕ | IsSeriousStep α κ V U Δ k}.Infinite := by
  let τ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![4 / 5, 0], WithLp.toLp 2 ![0, 4 / 5],
      WithLp.toLp 2 ![3 / 5, 3 / 5], WithLp.toLp 2 ![3 / 5, -3 / 5]]
  let A := sdppLinearOp τ; let b : EuclideanSpace ℝ (Fin 4) := 0
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let E₀ := Matrix.SymmFrobenius.outerSelf e₀; let q : ℝ := 3125 / 3961
  let U : ℕ → Matrix.SymmFrobenius (Fin 2) := fun k ↦ (q ^ k) • E₀
  let V : ℕ → Matrix.SymmFrobenius (Fin 2) := fun k ↦ U (k + 1)
  let W : ℕ → Matrix.SymmFrobenius (Fin 2) := fun _ ↦ E₀
  let Δ : ℕ → Matrix.SymmFrobenius (Fin 2) := fun _ ↦ 0
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
  have hE₀_ne : E₀ ≠ 0 := fun h0 ↦ by
    have h00 : E₀.toMatrix 0 0 = 0 := by rw [h0, map_zero]; rfl
    simp [E₀, e₀] at h00
  have hE₀_psd : E₀ ∈ ProperCone.psdCone (Fin 2) := ProperCone.outerSelf_mem_psdCone e₀
  have hE₀_rank : E₀.toMatrix.rank = 1 := by
    refine le_antisymm ?_ ?_
    · have hgram : E₀ = gramSymm (Matrix.of fun i (_ : Fin 1) ↦ e₀.ofLp i) := by
        ext i j; simp [E₀, e₀, Matrix.mul_apply]
      rw [hgram]; exact rank_toMatrix_gramSymm_le _
    · rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      have he₀_mem : e₀ ∈ LinearMap.range E₀.toMatrix.toEuclideanLin :=
        ⟨e₀, by ext i; fin_cases i <;> simp [E₀, e₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
      have he₀_ne : (⟨e₀, he₀_mem⟩ : LinearMap.range E₀.toMatrix.toEuclideanLin) ≠ 0 := fun h0 ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖v‖) (congrArg Subtype.val h0)
        simp [he₀_norm] at this
      have : Nontrivial (LinearMap.range E₀.toMatrix.toEuclideanLin) := ⟨⟨_, 0, he₀_ne⟩⟩
      exact Module.finrank_pos
  have hRIP : SatisfiesRIP 1 A := by
    refine satisfiesRIP_iff_exists.mpr
      ⟨207 / 625, ⟨by norm_num, by norm_num⟩, satisfiesRIPWith_iff.mpr fun X hXrk ↦ ?_⟩
    have hdet := rank_le_one_det_eq_zero_symm2 hXrk
    have hXnorm : ‖X‖ ^ 2 = X.toMatrix 0 0 ^ 2 + 2 * X.toMatrix 0 1 ^ 2 + X.toMatrix 1 1 ^ 2 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two, X.toMatrix_apply_comm 1 0]; ring
    have hAnorm : ‖A X‖ ^ 2 = (418 / 625) * (X.toMatrix 0 0 ^ 2 + X.toMatrix 1 1 ^ 2) +
        (972 / 625) * X.toMatrix 0 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hentry (m : Fin 4) : (A X).ofLp m =
          (τ m).ofLp 0 * ((τ m).ofLp 0 * X.toMatrix 0 0 + (τ m).ofLp 1 * X.toMatrix 0 1) +
            (τ m).ofLp 1 * ((τ m).ofLp 0 * X.toMatrix 0 1 + (τ m).ofLp 1 * X.toMatrix 1 1) := by
        rw [sdppLinearOp_apply_ofLp, Matrix.SymmFrobenius.inner_outerSelf_left, dotProduct,
          Fin.sum_univ_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two, X.toMatrix_apply_comm 1 0]; ring
      simp only [Real.norm_eq_abs, sq_abs, hentry, τ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        WithLp.ofLp_toLp]
      linear_combination (324 / 625 : ℝ) * hdet
    rw [hXnorm, hAnorm]
    exact ⟨by nlinarith [sq_nonneg (X.toMatrix 0 0), sq_nonneg (X.toMatrix 0 1),
        sq_nonneg (X.toMatrix 1 1)],
      by nlinarith [sq_nonneg (X.toMatrix 0 0), sq_nonneg (X.toMatrix 0 1),
        sq_nonneg (X.toMatrix 1 1)]⟩
  have hU_psd (k : ℕ) : U k ∈ ProperCone.psdCone (Fin 2) := by
    rw [ProperCone.mem_psdCone_iff]; change ((q ^ k) • E₀).toMatrix.PosSemidef
    rw [map_smul]; exact (ProperCone.mem_psdCone_iff.mp hE₀_psd).smul (by dsimp [q]; positivity)
  have hW_subdiff (k : ℕ) : E₀ ∈ dcSecondSubdiff 1 1 (U k) := by
    let uq : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    have huq : Orthonormal ℝ uq := by
      rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j; simp [uq, he₀_norm]
    have hinner_Uk : inner ℝ e₀ ((U k).toMatrix.toEuclideanLin e₀) = q ^ k := by
      rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin]
      change inner ℝ E₀ ((q ^ k) • E₀) = q ^ k
      rw [inner_smul_right, real_inner_self_eq_norm_sq, Matrix.SymmFrobenius.norm_outerSelf,
        he₀_norm]; norm_num
    have htr_Uk : inner ℝ (U k) (symmOne 2) = q ^ k := by
      dsimp only [U]
      rw [inner_smul_left, conj_trivial, inner_symmOne_right, Matrix.trace, Fin.sum_univ_two]
      simp [E₀, e₀]
    have hle1 : q ^ k ≤ (U k).toMatrix.toEuclideanLin.kyFanSum 1 := by
      simpa only [Fintype.card_fin, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        RCLike.re_to_real, uq, hinner_Uk] using
        (U k).toMatrix.toEuclideanLin.sum_re_inner_apply_le_kyFanSum uq uq huq huq
    have hle2 : (U k).toMatrix.toEuclideanLin.kyFanSum 1 ≤ q ^ k :=
      (kyFanSum_le_nuclearNorm 1 (U k).toMatrix).trans_eq
        ((inner_symmOne_eq_nuclearNorm_of_mem_psdCone (hU_psd k)).symm.trans htr_Uk)
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul, uq] using
      sum_outerSelf_mem_dcSecondSubdiff_fin (r := 1) (c := 1) (U := U k) (q := uq) zero_le_one huq
        (by simp [Finset.univ_unique, uq, hinner_Uk, le_antisymm hle1 hle2])
  have hadj_E₀ : A.adjoint (A E₀) =
      (418 / 625 : ℝ) • E₀ + (162 / 625 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1 := by
    rw [adjoint_sdppLinearOp_apply, Fin.sum_univ_four]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, τ, E₀, e₀, sdppLinearOp_apply_ofLp, dotProduct, Fin.sum_univ_two, Matrix.mulVec,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply] <;> norm_num
  have hV_min (k : ℕ) : IsMinOn (inexactSubprobObj 5 1 1 A b (W k) (U k) (Δ k))
      (ProperCone.psdCone (Fin 2)) (V k) := by
    rw [isMinOn_inexactSubprobObj_psdCone_iff zero_le_one (hU_psd (k + 1))]
    let s : ℝ := q ^ (k + 1)
    have hs_nn : 0 ≤ s := by dsimp [s, q]; positivity
    let ζ := -((324 / 3125) * s + 1) • Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1
    have hζ_psd : ζ ∈ psdNormalCone (V k) := by
      rw [mem_psdNormalCone_iff_polar]; refine ⟨hU_psd (k + 1), ?_, ?_⟩
      · rw [ProperCone.mem_polar_psdCone_iff]
        have hneg : -ζ = ((324 / 3125) * s + 1) • Matrix.SymmFrobenius.symmSingle 1 1 := by
          dsimp [ζ]; module
        rw [hneg, ProperCone.mem_psdCone_iff, map_smul]
        exact (ProperCone.mem_psdCone_iff.mp
          (ProperCone.symmSingle_self_mem_psdCone 1)).smul (by positivity)
      · dsimp only [ζ, V, U, s]
        rw [inner_smul_left, inner_smul_right, conj_trivial,
          Matrix.SymmFrobenius.inner_symmSingle_self_left]; simp [E₀, e₀]
    refine ⟨ζ, hζ_psd, ?_⟩
    have hAV : A.adjoint (A (V k) - b) = s • A.adjoint (A E₀) := by
      dsimp only [V, U, b, s]; rw [sub_zero, map_smul, map_smul]
    have hqs : (3961 / 3125 : ℝ) * q ^ (k + 1) = q ^ k := by dsimp only [q]; rw [pow_succ]; ring
    rw [dcFirstGrad_def, hAV, hadj_E₀]; dsimp only [V, U, W, Δ, ζ, s]; ext i j
    simp only [map_add, map_sub, map_smul, map_zero, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, toMatrix_symmOne]
    fin_cases i <;> fin_cases j <;>
      simp [E₀, e₀, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] <;> linarith
  have hser (k : ℕ) : IsSeriousStep 1 (1 / 2) V U Δ k := by
    rw [isSeriousStep_iff]
    have hdiff : V k - U k = ((q - 1) * q ^ k) • E₀ := by dsimp only [V, U]; rw [pow_succ]; module
    have hpos_norm : 0 < ‖V k - U k‖ := by
      rw [hdiff, norm_pos_iff, smul_ne_zero_iff]
      exact ⟨mul_ne_zero (by dsimp [q]; norm_num) (pow_ne_zero k (by dsimp [q]; norm_num)), hE₀_ne⟩
    rw [show ‖Δ k‖ = 0 from norm_zero]; exact mul_pos (by norm_num) hpos_norm
  have hseq : IsSIPDCASeq 5 1 1 1 (1 / 2) A b ε U V W Δ := by
    rw [isSIPDCASeq_def]
    exact ⟨by simpa only [U, pow_zero, one_smul] using hE₀_psd, hW_subdiff 0,
      fun k ↦ ⟨hU_psd (k + 1), hV_min k,
        by rw [show ‖Δ k‖ = 0 from norm_zero]; dsimp [ε]; positivity,
        fun _ ↦ ⟨rfl, hW_subdiff (k + 1)⟩, fun hns ↦ False.elim (hns (hser k))⟩⟩
  have hinf : {k : ℕ | IsSeriousStep 1 (1 / 2) V U Δ k}.Infinite :=
    Set.infinite_of_forall_exists_gt fun m ↦ ⟨m + 1, hser (m + 1), Nat.lt_succ_self m⟩
  have hε_anti : Antitone ε := fun i j hij ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  refine ⟨2, 1, 5, 4, 1, 1, 1 / 2, τ, A, b, ε, U, V, W, Δ,
    le_rfl, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num,
    hε_anti, fun k ↦ by dsimp [ε]; positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
    rfl, hRIP, by simpa only [U, pow_zero, one_smul] using hE₀_ne,
    by simpa only [U, pow_zero, one_smul] using hE₀_rank, hseq, hinf⟩

end CounterexampleAndBenchmark

end Papers.arxiv_2105_12389
