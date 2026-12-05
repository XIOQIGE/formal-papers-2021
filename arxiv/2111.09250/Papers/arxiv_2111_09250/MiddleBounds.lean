module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.NormBounds
public import Papers.arxiv_2111_09250.PermissibleFrobenius
public import Papers.arxiv_2111_09250.RibbonShapeBridge

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nontrivial Middle Shapes Bound (`lem:nontrivial-middle-shapes`, `psdness.tex` §6.8)

Formalization of `lem:nontrivial-middle-shapes` (`psdness.tex:1256-1260, 1592-1644`):

- `cBase`, `cFunction_le_core`, `cFunction_le_high`: uniform polynomial base dominating `c(α)` in
  both the core regime (`|nonABVerts| ≤ C d` or `|E(α)| ≤ |nonABVerts| + C d`) and the high-excess
  regime (`|nonABVerts| > C d` and `|E(α)| > |nonABVerts| + C d`).
- `nontrivial_middle_core_single`: single-shape probabilistic spectral-norm bound in the core
  regime.
- `nontrivial_middle_frob_single`: single-shape sharp Frobenius bound in the high-excess regime.
- `sparseAugDecompF0Nontrivial_mul_pi`: two-sided `indepProjMatrix` projection invariance.
- `nontrivial_middle_shapes_bound`: with failure probability `< 2 * ε`,
  `matOpNorm (sparseAugDecompF0Nontrivial n d D_V C k p ω) ≤ 1 / 4`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Common polynomial base for `cFunction` -/

/-- Uniform polynomial base `B_max` dominating both `B₁` and `B₂` in `cFunction` at `C' = 10`. -/
@[expose]
noncomputable def cBase (d C : ℕ) : ℝ :=
  (2 ^ 20 : ℝ) * (((C + 12 : ℕ) : ℝ) ^ 2) * (((2 * C * d : ℕ) : ℝ) ^ 44)

/-- Closed-form formula for `cBase`. -/
theorem cBase_eq (d C : ℕ) :
    cBase d C = (2 ^ 20 : ℝ) * (((C + 12 : ℕ) : ℝ) ^ 2) * (((2 * C * d : ℕ) : ℝ) ^ 44) := rfl

/-- `cBase d C ≥ 1` whenever `1 ≤ d` and `4 ≤ C`. -/
theorem cBase_ge_one {d C : ℕ} (hd : 1 ≤ d) (hC : 4 ≤ C) : (1 : ℝ) ≤ cBase d C := by
  unfold cBase
  have h1 : (1 : ℝ) ≤ ((C + 12 : ℕ) : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ C + 12 by omega))
  have h2 : (1 : ℝ) ≤ ((2 * C * d : ℕ) : ℝ) ^ 44 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ 2 * C * d by nlinarith))
  nlinarith

/-- Upper bound on `cFunction d D_V C 10 α` for a `10`-sparse permissible shape `α` with
`1 ≤ |nonABVerts|`: in the core regime (`|nonABVerts| ≤ C d` or `|E(α)| ≤ |nonABVerts| + C d`),
`c(α) ≤ 40 * (cBase d C)^{w(α)}`. -/
theorem cFunction_le_core {d D_V C : ℕ} (hd : 1 ≤ d) (hC : 4 ≤ C) {α : AugShape}
    (hperm : α.IsPermissibleShape d) (hsp : α.IsSparse 10)
    (hv1 : 1 ≤ α.nonABVerts.card)
    (hcore : α.nonABVerts.card ≤ C * d ∨ α.E.card ≤ α.nonABVerts.card + C * d) :
    cFunction d D_V C 10 α ≤ 40 * (cBase d C) ^ α.vertexExcess := by
  have hv0 : α.nonABVerts.card ≠ 0 := by omega
  have hw_nn : 0 ≤ α.vertexExcess := le_trans (by positivity) α.vertexExcess_ge.2
  have hB₁_le : (64 : ℝ) * (((10 + 2 : ℕ) : ℝ) ^ 2) * (((2 * C * d : ℕ) : ℝ) ^ (4 * 10 + 4)) ≤
      cBase d C := by
    unfold cBase
    have h1 : ((10 + 2 : ℕ) : ℝ) ≤ ((C + 12 : ℕ) : ℝ) := by
      exact_mod_cast (show 12 ≤ C + 12 by omega)
    have h2 : (64 : ℝ) ≤ (2 ^ 20 : ℝ) := by norm_num
    gcongr
  have hB₂_le : (2 ^ 20 : ℝ) * (((C + 4 : ℕ) : ℝ) ^ 2) * ((d : ℝ) ^ 4) ≤ cBase d C := by
    unfold cBase
    have h1 : ((C + 4 : ℕ) : ℝ) ≤ ((C + 12 : ℕ) : ℝ) := by
      exact_mod_cast (show C + 4 ≤ C + 12 by omega)
    have hd_le : (d : ℝ) ≤ ((2 * C * d : ℕ) : ℝ) := by
      exact_mod_cast (show d ≤ 2 * C * d by nlinarith)
    have h1_2cd : (1 : ℝ) ≤ ((2 * C * d : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * C * d by nlinarith)
    have hd4 : (d : ℝ) ^ 4 ≤ ((2 * C * d : ℕ) : ℝ) ^ 44 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 4).trans
        (pow_le_pow_right₀ h1_2cd (by norm_num))
    gcongr
  simp only [cFunction_eq]
  rw [ite_eq_right hv0]
  by_cases hsmall : α.nonABVerts.card ≤ C * d
  · rw [ite_eq_left hsmall, ite_eq_left (show α.nonABEdges.card ≤ 10 * α.nonABVerts.card from hsp)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hB₁_le hw_nn) (by norm_num)
  · rw [ite_eq_right hsmall]
    have hE_le : α.E.card ≤ α.nonABVerts.card + C * d := hcore.resolve_left hsmall
    have hE_eq : α.E.card = α.nonABEdges.card + α.disconnComps.card := by
      have h1 : α.E.card = α.edgeSupport.card := (Multiset.toFinset_card_of_nodup hperm.1).symm
      have h2 : (α.edgeSupport \ α.nonABEdges).card + α.nonABEdges.card = α.edgeSupport.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left
          (s₁ := α.edgeSupport) (s₂ := edgesInside α.nonABVerts))
      rw [h1, ← h2, ← hperm.card_inc_edges_eq]; omega
    have hek : α.nonABEdges.card + α.disconnComps.card ≤ α.nonABVerts.card + C * d := by omega
    rw [ite_eq_left hek]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hB₂_le hw_nn) (by norm_num)

/-- Upper bound on `cFunction d D_V C 10 α` in the high-excess regime
(`C * d < |nonABVerts|` and `|nonABVerts| + C * d < |E(α)|`). -/
theorem cFunction_le_high {d D_V C : ℕ} (hd : 1 ≤ d) (hC : 4 ≤ C) {α : AugShape}
    (hperm : α.IsPermissibleShape d)
    (hlarge : C * d < α.nonABVerts.card)
    (hhigh : α.nonABVerts.card + C * d < α.E.card) :
    cFunction d D_V C 10 α ≤
      40 * (cBase d C) ^ α.vertexExcess *
        (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) := by
  have hv0 : α.nonABVerts.card ≠ 0 := by omega
  have hns : ¬ (α.nonABVerts.card ≤ C * d) := not_le_of_gt hlarge
  have hw_nn : 0 ≤ α.vertexExcess := le_trans (by positivity) α.vertexExcess_ge.2
  have hE_eq : α.E.card = α.nonABEdges.card + α.disconnComps.card := by
    have h1 : α.E.card = α.edgeSupport.card := (Multiset.toFinset_card_of_nodup hperm.1).symm
    have h2 : (α.edgeSupport \ α.nonABEdges).card + α.nonABEdges.card = α.edgeSupport.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left
        (s₁ := α.edgeSupport) (s₂ := edgesInside α.nonABVerts))
    rw [h1, ← h2, ← hperm.card_inc_edges_eq]; omega
  have hnot_le : ¬ (α.nonABEdges.card + α.disconnComps.card ≤ α.nonABVerts.card + C * d) := by omega
  have hB₂_le : (2 ^ 20 : ℝ) * (((C + 4 : ℕ) : ℝ) ^ 2) * ((d : ℝ) ^ 4) ≤ cBase d C := by
    unfold cBase
    have h1 : ((C + 4 : ℕ) : ℝ) ≤ ((C + 12 : ℕ) : ℝ) := by
      exact_mod_cast (show C + 4 ≤ C + 12 by omega)
    have hd_le : (d : ℝ) ≤ ((2 * C * d : ℕ) : ℝ) := by
      exact_mod_cast (show d ≤ 2 * C * d by nlinarith)
    have h1_2cd : (1 : ℝ) ≤ ((2 * C * d : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * C * d by nlinarith)
    have hd4 : (d : ℝ) ^ 4 ≤ ((2 * C * d : ℕ) : ℝ) ^ 44 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 4).trans
        (pow_le_pow_right₀ h1_2cd (by norm_num))
    gcongr
  simp only [cFunction_eq]
  rw [ite_eq_right hv0, ite_eq_right hns, ite_eq_right hnot_le, ← hE_eq]
  gcongr

/-! ### Pointwise Core & Frobenius Bounds for Nontrivial Middle Shapes -/

/-- Helper: interior vertex count `|V(α) \ (U_α ∪ V_α)|` is at most `α.vertexExcess`. -/
theorem card_interior_le_vertexExcess (α : AugShape) :
    ((Finset.univ \ (α.U ∪ α.V)).card : ℝ) ≤ α.vertexExcess := by
  have h1 : (Finset.univ \ (α.U ∪ α.V)).card + (α.U ∪ α.V).card = α.v := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (α.U ∪ α.V))
    simpa [Fintype.card_fin] using this
  have h3 : (α.U ∩ α.V).card ≤ α.U.card := Finset.card_le_card Finset.inter_subset_left
  have h3' : (α.U ∩ α.V).card ≤ α.V.card := Finset.card_le_card Finset.inter_subset_right
  have h4 := Finset.card_union_add_card_inter α.U α.V
  have h5 : 2 * (Finset.univ \ (α.U ∪ α.V)).card + (α.U.card + α.V.card) ≤ 2 * α.v := by omega
  have h5R : 2 * ((Finset.univ \ (α.U ∪ α.V)).card : ℝ) +
      ((α.U.card + α.V.card : ℕ) : ℝ) ≤ 2 * (α.v : ℝ) := by exact_mod_cast h5
  simp only [AugShape.vertexExcess_eq]; linarith

/-- Helper: supremum bound for a proper middle ribbon `R` with shape `α := AugShape.ofRibbon R`. -/
private lemma middle_sup_bound {n d D_V : ℕ} {k p : ℝ} (hn : 1 ≤ n) (hDV : 1 ≤ D_V)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    {R : AugRibbon n} (hRp : R.toRibbon.IsProper) (hRmid : R.toRibbon.IsMiddle)
    (hRconn : ∀ v ∈ R.V, ∃ u ∈ R.A ∪ R.B, R.toRibbon.simpleGraph.Reachable v u)
    (hα_perm : (AugShape.ofRibbon R).IsPermissibleShape d)
    (hα_iso : (AugShape.ofRibbon R).isolatedVerts = ∅) :
    let α := AugShape.ofRibbon R
    (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
      (Finset.sup' α.separators α.separators_nonempty fun T ↦
        (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess *
          (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) ≤
    ((4 : ℝ) * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^
      α.vertexExcess := by
  classical
  intro α
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hDV_pos : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_mem_eq_sup' α.separators_nonempty fun T ↦
    (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
      (4 : ℝ) ^ α.vertexExcess *
      (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card
  rw [hTmax, hα_iso, Finset.card_empty, add_zero]
  have hTsep : IsVertexSep α.toShape.simpleGraph α.U α.V T := (Finset.mem_filter.mp hT).2
  have hcomb := sepCombExp_eq_vertexExcess_add α hTsep
  obtain ⟨hT_ge_U, hT_ge_V⟩ := ofRibbon_middle_sep_ge hRmid hTsep
  change α.U.card ≤ T.card at hT_ge_U
  change α.V.card ≤ T.card at hT_ge_V
  have hT_excess_nn : (0 : ℝ) ≤ (T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2 := by
    have : α.U.card + α.V.card ≤ 2 * T.card := by omega
    have hR : ((α.U.card + α.V.card : ℕ) : ℝ) ≤ 2 * (T.card : ℝ) := by exact_mod_cast this
    linarith
  have hedge_lb : α.v - T.card ≤ α.E.card - (α.sepEdges T).card :=
    ofRibbon_middle_edge_lb hRp hRmid hRconn hTsep
  have hsepE_le : (α.sepEdges T).card ≤ α.E.card := by
    have h1 : α.E.card = α.edgeSupport.card := (Multiset.toFinset_card_of_nodup hα_perm.1).symm
    rw [h1]; exact Finset.card_filter_le _ _
  have hsqrt_inv : Real.sqrt (p / (1 - p)) * Real.sqrt ((1 - p) / p) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hp0.le h1p.le),
      div_mul_div_cancel₀ h1p.ne', div_self hp0.ne', Real.sqrt_one]
  have hsqrt_le_1 : Real.sqrt (p / (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one h1p]; linarith
  have hsqrt_le_2p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hE_cancel : (Real.sqrt (p / (1 - p))) ^ α.E.card *
        (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card ≤
      (Real.sqrt (2 * p)) ^ (α.v - T.card) := by
    have h1 : (Real.sqrt (p / (1 - p))) ^ α.E.card *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card =
        (Real.sqrt (p / (1 - p))) ^ (α.E.card - (α.sepEdges T).card) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsepE_le, pow_add, mul_assoc, ← mul_pow,
        hsqrt_inv, one_pow, mul_one]
    rw [h1]
    exact (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsqrt_le_1 hedge_lb).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_2p _)
  have hT_le_v : T.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ T
  have h2np_pos : 0 < Real.sqrt (2 * (n : ℝ) * p) := Real.sqrt_pos.mpr (by positivity)
  have hn_comb : (n : ℝ) ^ (((α.v - T.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (2 * p)) ^ (α.v - T.card) =
      (Real.sqrt (2 * (n : ℝ) * p)) ^ α.vertexExcess *
        (Real.sqrt (2 * (n : ℝ) * p)) ^ (-((T.card : ℝ) - ((α.U.card +
          α.V.card : ℕ) : ℝ) / 2)) := by
    have hn_rpow : (n : ℝ) ^ (((α.v - T.card : ℕ) : ℝ) / 2) =
        (Real.sqrt (n : ℝ)) ^ (α.v - T.card) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    rw [hn_rpow, ← mul_pow, ← Real.sqrt_mul hn_pos.le,
      show (n : ℝ) * (2 * p) = 2 * (n : ℝ) * p by ring,
      ← Real.rpow_natCast, ← Real.rpow_add h2np_pos]
    congr 1
    rw [Nat.cast_sub hT_le_v]; simp only [AugShape.vertexExcess_eq]; ring
  have h5DV_split : (5 * (D_V : ℝ)) ^ (α.sepCombExp T) =
      (5 * (D_V : ℝ)) ^ α.vertexExcess *
        (5 * (D_V : ℝ)) ^ ((T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_natCast, hcomb, Real.rpow_add (by positivity)]
  have hcancel_sep : (5 * (D_V : ℝ)) ^ ((T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
        (Real.sqrt (2 * (n : ℝ) * p)) ^ (-((T.card : ℝ) - ((α.U.card +
          α.V.card : ℕ) : ℝ) / 2)) ≤
      1 := by
    rw [Real.rpow_neg h2np_pos.le, ← Real.inv_rpow h2np_pos.le,
      ← Real.mul_rpow (by positivity) (by positivity), ← div_eq_mul_inv]
    exact Real.rpow_le_one (by positivity) ((div_le_one h2np_pos).mpr hsep_cancel) hT_excess_nn
  calc (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
        ((n : ℝ) ^ (((α.v - T.card : ℕ) : ℝ) / 2) * (4 : ℝ) ^ α.vertexExcess *
          (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card)
      = (k / (n : ℝ)) ^ α.vertexExcess * (4 : ℝ) ^ α.vertexExcess *
          (5 * (D_V : ℝ)) ^ (α.sepCombExp T) * (n : ℝ) ^ (((α.v - T.card : ℕ) : ℝ) / 2) *
          ((Real.sqrt (p / (1 - p))) ^ α.E.card *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) := by ring
    _ ≤ (k / (n : ℝ)) ^ α.vertexExcess * (4 : ℝ) ^ α.vertexExcess *
          (5 * (D_V : ℝ)) ^ (α.sepCombExp T) * (n : ℝ) ^ (((α.v - T.card : ℕ) : ℝ) / 2) *
          (Real.sqrt (2 * p)) ^ (α.v - T.card) := by gcongr
    _ = (k / (n : ℝ)) ^ α.vertexExcess * (4 : ℝ) ^ α.vertexExcess *
          ((5 * (D_V : ℝ)) ^ α.vertexExcess *
            (5 * (D_V : ℝ)) ^ ((T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2)) *
          ((Real.sqrt (2 * (n : ℝ) * p)) ^ α.vertexExcess *
            (Real.sqrt (2 * (n : ℝ) * p)) ^
              (-((T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2))) := by
        rw [mul_assoc _ ((n : ℝ) ^ _), hn_comb, h5DV_split]
    _ = ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (2 * (n : ℝ) * p)) ^ α.vertexExcess *
          (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ α.vertexExcess) *
          ((5 * (D_V : ℝ)) ^ ((T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
            (Real.sqrt (2 * (n : ℝ) * p)) ^
              (-((T.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2))) := by ring
    _ ≤ ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (2 * (n : ℝ) * p)) ^ α.vertexExcess *
          (4 : ℝ) ^ α.vertexExcess * (5 * (D_V : ℝ)) ^ α.vertexExcess) * 1 :=
        mul_le_mul_of_nonneg_left hcancel_sep (by positivity)
    _ = ((4 : ℝ) * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^
          α.vertexExcess := by
        rw [mul_one, ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; ring

/-- **Pointwise core bound (`lem:nontrivial-middle-shapes`, core regime)**:
for any nontrivial `10`-sparse permissible middle ribbon `R ∈ augMiddleSet n d D_V C` with
`α := AugShape.ofRibbon R` in the core regime (`|nonABVerts| ≤ C d` or
`|E(α)| ≤ |nonABVerts| + C d`), with failure probability strictly less than `ε / c(α)`:
`|middleCondWeight R| * ‖M_α‖ / |Aut(α)| ≤ 1 / c(α)`. -/
theorem nontrivial_middle_core_single {n d D_V C : ℕ} {k p ε M_m : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C)
    (hDV_log : (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (hdecay : (160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
        (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * (cBase d C) ^ 2 *
          (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    {R : AugRibbon n} (hR : R ∈ augMiddleSet n d D_V C) (hRsp : R.IsSparse 10)
    (hRnt : ¬ R.toRibbon.IsTrivial)
    (hcore : (AugShape.ofRibbon R).nonABVerts.card ≤ C * d ∨
      (AugShape.ofRibbon R).E.card ≤ (AugShape.ofRibbon R).nonABVerts.card + C * d) :
    let α := AugShape.ofRibbon R
    let wR := middleCondWeight n d D_V C k p R
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (cFunction d D_V C 10 α)⁻¹ <
          |wR| * matOpNorm (α.subGraphMatrix n d p ω) / (Fintype.card α.autGroup : ℝ)
      then (1 : ℝ) else 0) < ε / cFunction d D_V C 10 α := by
  classical
  intro α wR
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hDV_pos : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
  have hD_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hBmax_ge1 : (1 : ℝ) ≤ cBase d C := cBase_ge_one hd hC
  have hBmax_pos : (0 : ℝ) < cBase d C := by linarith
  have hBmax_nn : (0 : ℝ) ≤ cBase d C := hBmax_pos.le
  obtain ⟨T₀, hT₀f, hRpermSet⟩ := Finset.mem_biUnion.mp hR
  obtain ⟨hT₀v, _⟩ := Finset.mem_filter.mp hT₀f
  obtain ⟨hT₀p, hT₀mid, hT₀sk⟩ := Finset.mem_filter.mp hT₀v
  obtain ⟨_, hAd, hBd, hVle⟩ := mem_properRibbonsLe.mp hT₀p
  obtain ⟨hRp, hsk_eq, _⟩ := mem_permMiddleOfMidSet_props hT₀sk hRpermSet
  have hRperm := mem_permMiddleOfMidSet_isPermissible hT₀sk hRpermSet
  have hRmid : R.toRibbon.IsMiddle := (Ribbon.isMiddle_iff_midSkeleton _).mpr (hsk_eq ▸ hT₀mid)
  have hRV : R.V = T₀.V := congrArg Ribbon.V hsk_eq
  have hRA : R.A = T₀.A := congrArg Ribbon.A hsk_eq
  have hRB : R.B = T₀.B := congrArg Ribbon.B hsk_eq
  have hα_perm : α.IsPermissibleShape d := ofRibbon_isPermissibleShape_of_middle hT₀v hRpermSet
  have hα_sp : α.IsSparse 10 := (ofRibbon_isSparse R).mpr hRsp
  have hα_disj := ofRibbon_disj_F_Q hRperm
  have hα_iso : α.isolatedVerts = ∅ := ofRibbon_isolatedVerts_empty hRperm
  have hα_v_le : α.v ≤ D_V := by rw [(ofRibbon_map_fields R).1, hRV]; exact hVle
  have hα_U : α.U.card ≤ d := hα_perm.2.1
  have hα_V : α.V.card ≤ d := hα_perm.2.2.1
  have hv1 : 1 ≤ α.nonABVerts.card := by
    rw [ofRibbon_nonABVerts_card]
    by_contra hlt
    have h0 : R.nonABVerts = ∅ := Finset.card_eq_zero.mp (by omega)
    have hVA : R.V = R.A := Finset.Subset.antisymm (fun x hx ↦ by
      by_contra hxA
      have hxnab : x ∈ R.nonABVerts :=
        Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxA (Finset.mem_inter.mp h).1⟩
      rw [h0] at hxnab; exact Finset.notMem_empty _ hxnab) R.hA
    have hVB : R.V = R.B := Finset.Subset.antisymm (fun x hx ↦ by
      by_contra hxB
      have hxnab : x ∈ R.nonABVerts :=
        Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxB (Finset.mem_inter.mp h).2⟩
      rw [h0] at hxnab; exact Finset.notMem_empty _ hxnab) R.hB
    have hE0 : R.E = 0 := Multiset.eq_zero_of_forall_notMem fun e he ↦
      hRperm.2.2.2.1 e (hRperm.2.1 (mem_edgesInside.mpr fun v hv ↦ hVA ▸ R.hE e he v hv)) he
    exact hRnt ⟨hVA, hVB, hE0⟩
  have hw_ge_half : (1 / 2 : ℝ) ≤ α.vertexExcess := by
    have h1 : (1 : ℝ) ≤ (α.nonABVerts.card : ℝ) := by exact_mod_cast hv1
    linarith [α.vertexExcess_ge.2]
  have hw_le_DV : α.vertexExcess ≤ (D_V : ℝ) := by
    simp only [AugShape.vertexExcess_eq]
    have : (α.v : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hα_v_le
    linarith [show (0 : ℝ) ≤ ((α.U.card + α.V.card : ℕ) : ℝ) / 2 by positivity]
  have hc_pos : 0 < cFunction d D_V C 10 α := cFunction_pos hd hDV (by omega) α
  have hc_le : cFunction d D_V C 10 α ≤ 40 * (cBase d C) ^ α.vertexExcess :=
    cFunction_le_core hd hC hα_perm hα_sp hv1 hcore
  have hε'_pos : 0 < ε / cFunction d D_V C 10 α := div_pos hε hc_pos
  have hprob := proper_epsilon_norm_bound (n := n) (d := d) (D_SoS := d) (D_V := D_V)
    hn hd hDV hDV_log hp0 hp12 hε'_pos α hα_perm.1 hα_disj.1 hα_disj.2 hα_U hα_V (by omega)
  dsimp only at hprob
  set B : ℝ := 2 * (1 / (ε / cFunction d D_V C 10 α)) ^ (1 / (2 * (D_V : ℝ))) *
    Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) *
    Finset.sup' α.separators α.separators_nonempty fun T ↦
      (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
        (4 : ℝ) ^ α.vertexExcess *
        (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
        (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card
  have haut_pos : (0 : ℝ) < (Fintype.card α.autGroup : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : α.autGroup)⟩
  have hdet : |wR| * B / (Fintype.card α.autGroup : ℝ) ≤ (cFunction d D_V C 10 α)⁻¹ := by
    have hstd_nn : 0 ≤ stdWeight k p R := by
      simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]; positivity
    have hwR_le : |wR| ≤ 2 * stdWeight k p R := by
      have hdiff := middleCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hR hRsp
      rw [abs_of_nonneg hstd_nn] at hdiff
      have h1 : |wR| - stdWeight k p R ≤ |wR - stdWeight k p R| := by
        simpa [abs_of_nonneg hstd_nn] using abs_sub_abs_le_abs_sub wR (stdWeight k p R)
      nlinarith
    have hm_le : AugRibbon.mFactor p R.toRibbon ≤ M_m ^ (2 * α.vertexExcess) := by
      have h1 := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1 R.toRibbon
        (by change R.A.card ≤ d; rw [hRA]; exact hAd)
        (by change R.B.card ≤ d; rw [hRB]; exact hBd)
      have hnab : ((R.toRibbon.V \ (R.toRibbon.A ∩ R.toRibbon.B)).card : ℝ) ≤
          2 * α.vertexExcess := by
        have h2 : (R.toRibbon.V \ (R.toRibbon.A ∩ R.toRibbon.B)).card = α.nonABVerts.card := by
          rw [ofRibbon_nonABVerts_card]; rfl
        rw [h2]; linarith [α.vertexExcess_ge.2]
      exact h1.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
        (Real.rpow_le_rpow_of_exponent_le hMm_ge1 hnab))
    have hroot_le : (1 / (ε / cFunction d D_V C 10 α)) ^ (1 / (2 * (D_V : ℝ))) ≤
        (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * (cBase d C) ^ ((1 / 2 : ℝ)) := by
      have hdiv_eq : 1 / (ε / cFunction d D_V C 10 α) = cFunction d D_V C 10 α / ε := by
        field_simp [hε.ne', hc_pos.ne']
      rw [hdiv_eq]
      have hfrac_le : cFunction d D_V C 10 α / ε ≤ (40 / ε) * (cBase d C) ^ α.vertexExcess := by
        calc cFunction d D_V C 10 α / ε ≤ (40 * (cBase d C) ^ α.vertexExcess) / ε :=
              div_le_div_of_nonneg_right hc_le hε.le
          _ = (40 / ε) * (cBase d C) ^ α.vertexExcess := by ring
      calc (cFunction d D_V C 10 α / ε) ^ (1 / (2 * (D_V : ℝ)))
          ≤ ((40 / ε) * (cBase d C) ^ α.vertexExcess) ^ (1 / (2 * (D_V : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hfrac_le (by positivity)
        _ = (40 / ε) ^ (1 / (2 * (D_V : ℝ))) *
              ((cBase d C) ^ α.vertexExcess) ^ (1 / (2 * (D_V : ℝ))) :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hBmax_nn _)
        _ = (40 / ε) ^ (1 / (2 * (D_V : ℝ))) *
              (cBase d C) ^ (α.vertexExcess / (2 * (D_V : ℝ))) := by
            rw [← Real.rpow_mul hBmax_nn, mul_one_div]
        _ ≤ (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * (cBase d C) ^ ((1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hBmax_ge1 (by
              rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
              linarith)) (by positivity)
    have haut_le : Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
          (Fintype.card α.autGroup : ℝ) ≤ (d : ℝ) ^ (2 * α.vertexExcess) := by
      have h1 := AugShape.midshape_aut_bound hd hα_perm.hasPermissibleIndicators hα_U hα_V
      have hexp : ((α.nonABVerts.card : ℝ) / 2) + ((Finset.univ \ (α.U ∪ α.V)).card : ℝ) ≤
          2 * α.vertexExcess := by
        linarith [α.vertexExcess_ge.2, card_interior_le_vertexExcess α]
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 hexp)
    have hcoeff_eq : ribbonCoeff k p R.toRibbon =
        (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card := by
      simp only [ribbonCoeff_eq]; rw [ofRibbon_vertexExcess, ofRibbon_E_card]; rfl
    have hsup_le := middle_sup_bound hn hDV hp0 hp12 hk hsep_cancel hRp hRmid hRperm.1
      hα_perm hα_iso
    have hmul_le_one : (|wR| * B / (Fintype.card α.autGroup : ℝ)) * cFunction d D_V C 10 α ≤ 1 := by
      set B_c := cBase d C
      set w := α.vertexExcess
      have hBc_nn : 0 ≤ B_c := hBmax_nn
      have hBc_w_nn : 0 ≤ B_c ^ w := Real.rpow_nonneg hBc_nn _
      have hC_ge1 : (1 : ℝ) ≤ 160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) := by
        have h1 : (1 : ℝ) ≤ 40 / ε := by rw [one_le_div hε]; linarith
        have h2 : (1 : ℝ) ≤ (40 / ε) ^ (1 / (2 * (D_V : ℝ))) := Real.one_le_rpow h1 (by positivity)
        linarith
      have hconst_pow : 160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) ≤
          ((160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2) ^ w := by
        calc 160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))
            = ((160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ ((160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2) ^ w :=
              Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hC_ge1) hw_ge_half
      have hBhalf : B_c ^ (1 / 2 : ℝ) ≤ B_c ^ w :=
        Real.rpow_le_rpow_of_exponent_le hBmax_ge1 hw_ge_half
      have hB_exp : (|wR| * B / (Fintype.card α.autGroup : ℝ)) * cFunction d D_V C 10 α ≤
          (160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) *
            (M_m ^ (2 * w) * (d : ℝ) ^ (2 * w) *
              ((4 : ℝ) * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ w *
              B_c ^ w * B_c ^ w) := by
        have hstep1 : |wR| * B / (Fintype.card α.autGroup : ℝ) ≤
            4 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * B_c ^ (1 / 2 : ℝ) *
              M_m ^ (2 * w) * (d : ℝ) ^ (2 * w) *
              ((4 : ℝ) * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ w := by
          have hB_nn : 0 ≤ B := by
            dsimp only [B]
            obtain ⟨T₀, hT₀⟩ := α.separators_nonempty
            have h0 : 0 ≤ (n : ℝ) ^ (((α.v - T₀.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (4 : ℝ) ^ w * (5 * (D_V : ℝ)) ^ (α.sepCombExp T₀) *
                (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T₀).card := by positivity
            have hsup := h0.trans (Finset.le_sup' (f := fun T ↦
              (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (4 : ℝ) ^ w * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
                (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) hT₀)
            positivity
          have hsup_nn : 0 ≤ (k / (n : ℝ)) ^ w *
              (Real.sqrt (p / (1 - p))) ^ α.E.card *
              Finset.sup' α.separators α.separators_nonempty fun T ↦
                (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                  (4 : ℝ) ^ w * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
                  (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card := by
            obtain ⟨T₀, hT₀⟩ := α.separators_nonempty
            have h0 : 0 ≤ (n : ℝ) ^ (((α.v - T₀.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (4 : ℝ) ^ w * (5 * (D_V : ℝ)) ^ (α.sepCombExp T₀) *
                (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T₀).card := by positivity
            exact mul_nonneg (by positivity) (h0.trans (Finset.le_sup' (f := fun T ↦
              (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (4 : ℝ) ^ w * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
                (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) hT₀))
          have hm_nn : 0 ≤ AugRibbon.mFactor p R.toRibbon := by
            simp only [AugRibbon.mFactor_eq]; positivity
          have hr1 : 4 * (1 / (ε / cFunction d D_V C 10 α)) ^ (1 / (2 * (D_V : ℝ))) ≤
              4 * ((40 / ε) ^ (1 / (2 * (D_V : ℝ))) * B_c ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hroot_le (by norm_num)
          have hr2 := mul_le_mul hr1 hm_le hm_nn (by positivity)
          have hr3 := mul_le_mul hr2 haut_le (by positivity) (by positivity)
          have hr4 := mul_le_mul hr3 hsup_le hsup_nn (by positivity)
          calc |wR| * B / (Fintype.card α.autGroup : ℝ)
              ≤ (2 * stdWeight k p R) * B / (Fintype.card α.autGroup : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwR_le hB_nn) haut_pos.le
            _ = 4 * (1 / (ε / cFunction d D_V C 10 α)) ^ (1 / (2 * (D_V : ℝ))) *
                  AugRibbon.mFactor p R.toRibbon *
                  (Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
                    (Fintype.card α.autGroup : ℝ)) *
                  ((k / (n : ℝ)) ^ w * (Real.sqrt (p / (1 - p))) ^ α.E.card *
                    Finset.sup' α.separators α.separators_nonempty fun T ↦
                      (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                        (4 : ℝ) ^ w * (5 * (D_V : ℝ)) ^ (α.sepCombExp T) *
                        (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) := by
                  simp only [stdWeight_eq]; rw [hcoeff_eq]; dsimp only [B]; ring
            _ ≤ _ := hr4
            _ = _ := by ring
        have hstep1' : 4 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * B_c ^ (1 / 2 : ℝ) *
              M_m ^ (2 * w) * (d : ℝ) ^ (2 * w) *
              ((4 : ℝ) * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ w ≤
            4 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * B_c ^ w *
              M_m ^ (2 * w) * (d : ℝ) ^ (2 * w) *
              ((4 : ℝ) * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ w := by
          have ha : 4 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * B_c ^ (1 / 2 : ℝ) ≤
              4 * (40 / ε) ^ (1 / (2 * (D_V : ℝ))) * B_c ^ w :=
            mul_le_mul_of_nonneg_left hBhalf (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity))
              (by positivity)) (by positivity)
        have hstep2 := mul_le_mul (hstep1.trans hstep1') hc_le hc_pos.le (by positivity)
        exact hstep2.trans_eq (by ring)
      have hcomb_rpow :
          ((160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2) ^ w *
            (M_m ^ (2 * w) * (d : ℝ) ^ (2 * w) *
              ((4 : ℝ) * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ w *
              B_c ^ w * B_c ^ w) =
          ((160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
            (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * B_c ^ 2 *
              (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))) ^ w := by
        have h1 : M_m ^ (2 * w) = (M_m ^ 2) ^ w := by
          rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]
          simp only [Nat.cast_ofNat]
        have h2 : (d : ℝ) ^ (2 * w) = ((d : ℝ) ^ 2) ^ w := by
          rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (by positivity)]
          simp only [Nat.cast_ofNat]
        have h3 : B_c ^ w * B_c ^ w = (B_c ^ 2) ^ w := by
          rw [← Real.mul_rpow hBc_nn hBc_nn, sq]
        rw [h1, h2, mul_assoc _ (B_c ^ w) (B_c ^ w), h3]
        have hn1 : 0 ≤ M_m ^ 2 * (d : ℝ) ^ 2 := by positivity
        have hn2 : 0 ≤ M_m ^ 2 * (d : ℝ) ^ 2 *
            ((4 : ℝ) * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by
          positivity
        have hn3 : 0 ≤ M_m ^ 2 * (d : ℝ) ^ 2 *
            ((4 : ℝ) * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) * B_c ^ 2 :=
          mul_nonneg hn2 (sq_nonneg _)
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow hn1 (by positivity),
          ← Real.mul_rpow hn2 (sq_nonneg _),
          ← Real.mul_rpow (by positivity) hn3]
        congr 1; ring
      have hrhs_nn : 0 ≤ M_m ^ (2 * w) * (d : ℝ) ^ (2 * w) *
          ((4 : ℝ) * (5 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ w *
          B_c ^ w * B_c ^ w := by
        exact mul_nonneg (mul_nonneg (by positivity) hBc_w_nn) hBc_w_nn
      calc (|wR| * B / (Fintype.card α.autGroup : ℝ)) * cFunction d D_V C 10 α
          ≤ (160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) * _ := hB_exp
        _ ≤ ((160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2) ^ w * _ :=
            mul_le_mul_of_nonneg_right hconst_pow hrhs_nn
        _ = _ := hcomb_rpow
        _ ≤ 1 := Real.rpow_le_one (mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity)))
            hdecay (by linarith)
    rw [← one_div, le_div_iff₀ hc_pos]
    exact hmul_le_one
  refine lt_of_le_of_lt (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_) hprob
  by_cases hlt : (cFunction d D_V C 10 α)⁻¹ <
      |wR| * matOpNorm (α.subGraphMatrix n d p ω) / (Fintype.card α.autGroup : ℝ)
  · have hB_lt : B < matOpNorm (α.subGraphMatrix n d p ω) := by
      by_contra hle; push Not at hle
      have : |wR| * matOpNorm (α.subGraphMatrix n d p ω) / (Fintype.card α.autGroup : ℝ) ≤
          (cFunction d D_V C 10 α)⁻¹ :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (abs_nonneg _))
          haut_pos.le).trans hdet
      linarith
    rw [ite_eq_left hlt, ite_eq_left hB_lt]
  · rw [ite_eq_right hlt]; split_ifs <;> norm_num

/-- **Pointwise high-excess Frobenius bound (`lem:nontrivial-middle-shapes`, high-excess regime)**:
for any nontrivial `10`-sparse permissible middle ribbon `R ∈ augMiddleSet n d D_V C` with
`α := AugShape.ofRibbon R`, `C * d < |nonABVerts|`, and `|nonABVerts| + C * d < |E(α)|`,
`|middleCondWeight R| * √(E[tr(M_α M_αᵀ)]) / |Aut(α)| ≤ δ_frob / c(α)`. -/
theorem nontrivial_middle_frob_single {n d D_V C : ℕ} {k p M_m δ_frob : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (_hδ : 0 ≤ δ_frob)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hδ_bound : (Real.sqrt ((n : ℝ) * p) * Real.sqrt 2) ^ d *
        (Real.sqrt (2 * p)) ^ ((C - 1) * d) ≤ δ_frob)
    (hdecay : 80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ))) ≤ 1)
    {R : AugRibbon n} (hR : R ∈ augMiddleSet n d D_V C) (hRsp : R.IsSparse 10)
    (hlarge : C * d < (AugShape.ofRibbon R).nonABVerts.card)
    (hhigh : (AugShape.ofRibbon R).nonABVerts.card + C * d < (AugShape.ofRibbon R).E.card) :
    let α := AugShape.ofRibbon R
    let wR := middleCondWeight n d D_V C k p R
    |wR| * Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
      Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))) /
      (Fintype.card α.autGroup : ℝ) ≤ δ_frob / cFunction d D_V C 10 α := by
  classical
  intro α wR
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨T₀, hT₀f, hRpermSet⟩ := Finset.mem_biUnion.mp hR
  obtain ⟨hT₀v, _⟩ := Finset.mem_filter.mp hT₀f
  obtain ⟨hT₀p, _, hT₀sk⟩ := Finset.mem_filter.mp hT₀v
  obtain ⟨_, hAd, hBd, _⟩ := mem_properRibbonsLe.mp hT₀p
  obtain ⟨_, hsk_eq, _⟩ := mem_permMiddleOfMidSet_props hT₀sk hRpermSet
  have hRperm := mem_permMiddleOfMidSet_isPermissible hT₀sk hRpermSet
  have hRA : R.A = T₀.A := congrArg Ribbon.A hsk_eq
  have hRB : R.B = T₀.B := congrArg Ribbon.B hsk_eq
  have hα_perm : α.IsPermissibleShape d := ofRibbon_isPermissibleShape_of_middle hT₀v hRpermSet
  have hα_disj := ofRibbon_disj_F_Q hRperm
  have hα_iso : α.isolatedVerts = ∅ := ofRibbon_isolatedVerts_empty hRperm
  have hBmax_ge1 : (1 : ℝ) ≤ cBase d C := cBase_ge_one hd hC
  have hBmax_pos : (0 : ℝ) < cBase d C := by linarith
  have hBmax_nn : (0 : ℝ) ≤ cBase d C := hBmax_pos.le
  change C * d < α.nonABVerts.card at hlarge
  change α.nonABVerts.card + C * d < α.E.card at hhigh
  have hc_pos : 0 < cFunction d D_V C 10 α := cFunction_pos hd hDV (by omega) α
  have hc_le := cFunction_le_high (D_V := D_V) hd hC hα_perm hlarge hhigh
  have hw_ge_half : (1 / 2 : ℝ) ≤ α.vertexExcess := by
    have h1 : (1 : ℝ) ≤ (α.nonABVerts.card : ℝ) := by
      exact_mod_cast (show 1 ≤ α.nonABVerts.card by omega)
    linarith [α.vertexExcess_ge.2]
  have hfrob := frobenius_permissible_decay (n := n) (d := d) (D_SoS := d)
    hn hd hp0 hp12 hk α hα_perm hα_disj.1 hα_iso
  have hstd_nn : 0 ≤ stdWeight k p R := by
    simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]; positivity
  have hwR_le : |wR| ≤ 2 * stdWeight k p R := by
    have hdiff := middleCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hR hRsp
    rw [abs_of_nonneg hstd_nn] at hdiff
    have h1 : |wR| - stdWeight k p R ≤ |wR - stdWeight k p R| := by
      simpa [abs_of_nonneg hstd_nn] using abs_sub_abs_le_abs_sub wR (stdWeight k p R)
    nlinarith
  have hm_le : AugRibbon.mFactor p R.toRibbon ≤ M_m ^ (2 * α.vertexExcess) := by
    have h1 := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1 R.toRibbon
      (by change R.A.card ≤ d; rw [hRA]; exact hAd)
      (by change R.B.card ≤ d; rw [hRB]; exact hBd)
    have hnab : ((R.toRibbon.V \ (R.toRibbon.A ∩ R.toRibbon.B)).card : ℝ) ≤
        2 * α.vertexExcess := by
      have h2 : (R.toRibbon.V \ (R.toRibbon.A ∩ R.toRibbon.B)).card = α.nonABVerts.card := by
        rw [ofRibbon_nonABVerts_card]; rfl
      rw [h2]; linarith [α.vertexExcess_ge.2]
    exact h1.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_le hMm_ge1 hnab))
  have hcoeff_eq : ribbonCoeff k p R.toRibbon =
      (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card := by
    simp only [ribbonCoeff_eq]; rw [ofRibbon_vertexExcess, ofRibbon_E_card]; rfl
  have hUV_le_d : (α.U ∩ α.V).card ≤ d :=
    (Finset.card_le_card Finset.inter_subset_left).trans hα_perm.2.1
  have hE_excess : (α.E.card - α.nonABVerts.card - C * d) + (C - 1) * d ≤ α.E.card - α.v := by
    have hnab : α.nonABVerts.card = α.v - (α.U ∩ α.V).card := by
      simp only [AugShape.nonABVerts_eq]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hUV_le_v : (α.U ∩ α.V).card ≤ α.v := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (α.U ∩ α.V)
    have : C * d = (C - 1) * d + d := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d (by omega))]
    omega
  have hEv_ge : α.v ≤ α.E.card := by
    have hnab : α.nonABVerts.card = α.v - (α.U ∩ α.V).card := by
      simp only [AugShape.nonABVerts_eq]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hUV_le_v : (α.U ∩ α.V).card ≤ α.v := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (α.U ∩ α.V)
    have : d ≤ C * d := Nat.le_mul_of_pos_left d (by omega)
    omega
  have hsqrt_le_1 : Real.sqrt (p / (1 - p)) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one h1p]; linarith
  have hsqrt_le_2p : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hEp_le : (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) ≤
      (Real.sqrt (2 * p)) ^ (α.E.card - α.nonABVerts.card - C * d) *
        (Real.sqrt (2 * p)) ^ ((C - 1) * d) := by
    have hz : ((α.E.card : ℤ) - (α.v : ℤ)) = ((α.E.card - α.v : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast, ← pow_add]
    exact (pow_le_pow_of_le_one (Real.sqrt_nonneg _) hsqrt_le_1 hE_excess).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_2p _)
  have hUV_half : ((α.U.card + α.V.card : ℕ) : ℝ) / 2 ≤ (d : ℝ) := by
    have : α.U.card + α.V.card ≤ 2 * d := by have := hα_perm.2.1; have := hα_perm.2.2.1; omega
    have hR : ((α.U.card + α.V.card : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
    linarith
  have hnp_UV : (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) ≤
      (Real.sqrt ((n : ℝ) * p)) ^ d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.mpr hnp_ge1) hUV_half
  have h2_v : (Real.sqrt 2) ^ α.v ≤ (2 : ℝ) ^ α.vertexExcess * (Real.sqrt 2) ^ d := by
    have hsplit : (α.v : ℝ) = α.vertexExcess + ((α.U.card + α.V.card : ℕ) : ℝ) / 2 := by
      simp only [AugShape.vertexExcess_eq]; ring
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [← Real.rpow_natCast _ α.v, ← Real.rpow_natCast _ d, hsplit,
      Real.rpow_add (Real.sqrt_pos.mpr (by norm_num))]
    exact mul_le_mul (Real.rpow_le_rpow (Real.sqrt_nonneg _) hsqrt2_le2 (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (Real.one_le_sqrt.mpr (by norm_num)) hUV_half)
      (by positivity) (by positivity)
  have hd2_int : (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card ≤
      (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le
      (Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ 2 * d by omega)))
      (card_interior_le_vertexExcess α)
  have h80_pow : (80 : ℝ) ≤ ((80 : ℝ) ^ 2) ^ α.vertexExcess := by
    calc (80 : ℝ) = ((80 : ℝ) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ ((80 : ℝ) ^ 2) ^ α.vertexExcess :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_ge_half
  have h8DV_cancel : (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) *
        (Real.sqrt (2 * p)) ^ (α.E.card - α.nonABVerts.card - C * d) ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h8_sqrt
  have hdecay_pow : ((80 : ℝ) ^ 2) ^ α.vertexExcess * M_m ^ (2 * α.vertexExcess) *
        (2 : ℝ) ^ α.vertexExcess * (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess *
        (cBase d C) ^ α.vertexExcess *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess ≤ 1 := by
    have hMm_sq : M_m ^ (2 * α.vertexExcess) = (M_m ^ 2) ^ α.vertexExcess := by
      rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]
      simp only [Nat.cast_ofNat]
    have hprod_nn1 : 0 ≤ (80 : ℝ) ^ 2 * M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) := by positivity
    have hprod_nn2 : 0 ≤ (80 : ℝ) ^ 2 * M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C :=
      mul_nonneg hprod_nn1 hBmax_nn
    rw [hMm_sq, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow hprod_nn1 hBmax_nn,
      ← Real.mul_rpow hprod_nn2 (by positivity)]
    have hbase : (80 : ℝ) ^ 2 * M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ≤ 1 := by linarith
    exact Real.rpow_le_one (mul_nonneg hprod_nn2 (by positivity)) hbase (by linarith)
  rw [le_div_iff₀ hc_pos]
  set S_tr := Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
    Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ))
  have hS_tr_nn : 0 ≤ S_tr := Real.sqrt_nonneg _
  have hm_nn : 0 ≤ AugRibbon.mFactor p R.toRibbon := by simp only [AugRibbon.mFactor_eq]; positivity
  have hBc_nn : 0 ≤ (cBase d C) ^ α.vertexExcess := Real.rpow_nonneg hBmax_nn _
  have h8DV_nn : 0 ≤ (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) := by positivity
  have hstep1 : |wR| * S_tr / (Fintype.card α.autGroup : ℝ) * cFunction d D_V C 10 α ≤
      80 * M_m ^ (2 * α.vertexExcess) * (cBase d C) ^ α.vertexExcess *
        (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) *
        ((k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
          (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          (Real.sqrt 2) ^ α.v *
          (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card) := by
    have htr_nn : 0 ≤ ((k / (n : ℝ)) ^ α.vertexExcess *
        (Real.sqrt (p / (1 - p))) ^ α.E.card) * S_tr / (Fintype.card α.autGroup : ℝ) := by
      positivity
    calc |wR| * S_tr / (Fintype.card α.autGroup : ℝ) * cFunction d D_V C 10 α
        ≤ (2 * stdWeight k p R) * S_tr / (Fintype.card α.autGroup : ℝ) *
            (40 * (cBase d C) ^ α.vertexExcess *
              (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d)) := by gcongr
      _ = 80 * AugRibbon.mFactor p R.toRibbon * (cBase d C) ^ α.vertexExcess *
            (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) *
            (((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card) * S_tr /
              (Fintype.card α.autGroup : ℝ)) := by
          simp only [stdWeight_eq]; rw [hcoeff_eq]; ring
      _ ≤ 80 * M_m ^ (2 * α.vertexExcess) * (cBase d C) ^ α.vertexExcess *
            (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) *
            ((k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
              (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
              (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
              (Real.sqrt 2) ^ α.v *
              (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card) := by
          gcongr
  have hstep2 : 80 * M_m ^ (2 * α.vertexExcess) * (cBase d C) ^ α.vertexExcess *
        (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) *
        ((k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
          (Real.sqrt ((n : ℝ) * p)) ^ (((α.U.card + α.V.card : ℕ) : ℝ) / 2) *
          (Real.sqrt (p / (1 - p))) ^ ((α.E.card : ℤ) - (α.v : ℤ)) *
          (Real.sqrt 2) ^ α.v *
          (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ (Finset.univ \ (α.U ∪ α.V)).card) ≤
      ((80 : ℝ) ^ 2) ^ α.vertexExcess * M_m ^ (2 * α.vertexExcess) *
        (cBase d C) ^ α.vertexExcess *
        (8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) *
        ((k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess *
          (Real.sqrt ((n : ℝ) * p)) ^ d *
          ((Real.sqrt (2 * p)) ^ (α.E.card - α.nonABVerts.card - C * d) *
            (Real.sqrt (2 * p)) ^ ((C - 1) * d)) *
          ((2 : ℝ) ^ α.vertexExcess * (Real.sqrt 2) ^ d) *
          (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess) := by
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h80_pow (by positivity)) hBc_nn) h8DV_nn
    · exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hnp_UV (by positivity))
        hEp_le (by positivity) (by positivity)) h2_v (by positivity) (by positivity))
        hd2_int (by positivity) (by positivity)
  calc |wR| * S_tr / (Fintype.card α.autGroup : ℝ) * cFunction d D_V C 10 α
      ≤ _ := hstep1.trans hstep2
    _ = (((80 : ℝ) ^ 2) ^ α.vertexExcess * M_m ^ (2 * α.vertexExcess) *
          (2 : ℝ) ^ α.vertexExcess * (Real.sqrt ((2 * d : ℕ) : ℝ)) ^ α.vertexExcess *
          (cBase d C) ^ α.vertexExcess *
          (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)) ^ α.vertexExcess) *
          ((8 * (D_V : ℝ)) ^ (α.E.card - α.nonABVerts.card - C * d) *
            (Real.sqrt (2 * p)) ^ (α.E.card - α.nonABVerts.card - C * d)) *
          ((Real.sqrt ((n : ℝ) * p) * Real.sqrt 2) ^ d *
            (Real.sqrt (2 * p)) ^ ((C - 1) * d)) := by rw [mul_pow]; ring
    _ ≤ 1 * 1 * δ_frob := by
        exact mul_le_mul (mul_le_mul hdecay_pow h8DV_cancel (by positivity) (by positivity))
          hδ_bound (by positivity) (by norm_num)
    _ = δ_frob := by ring

/-! ### Projection Invariance and Assembled `lem:nontrivial-middle-shapes` -/

/-- `sparseAugDecompF0Nontrivial` is invariant under left and right multiplication by
`indepProjMatrix n d ω`. -/
theorem sparseAugDecompF0Nontrivial_mul_pi {n d D_V C : ℕ} (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    indepProjMatrix n d ω * sparseAugDecompF0Nontrivial n d D_V C k p ω =
      sparseAugDecompF0Nontrivial n d D_V C k p ω ∧
    sparseAugDecompF0Nontrivial n d D_V C k p ω * indepProjMatrix n d ω =
      sparseAugDecompF0Nontrivial n d D_V C k p ω := by
  classical
  simp only [sparseAugDecompF0Nontrivial_eq_sum, sparseAugChainMat_nil]
  constructor
  · rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
    have hT₀sk : T₀.IsMidSkeleton :=
      (Finset.mem_filter.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ T₀).mp hT₀).1).2.2
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hperm := mem_permMiddleOfMidSet_isPermissible hT₀sk (Finset.mem_filter.mp hU).1
    rw [Matrix.mul_smul, (AugRibbon.permissible_has_pi p hperm ω).1]
  · rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
    have hT₀sk : T₀.IsMidSkeleton :=
      (Finset.mem_filter.mp ((@Finset.mem_filter _ _ (Classical.decPred _) _ T₀).mp hT₀).1).2.2
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hperm := mem_permMiddleOfMidSet_isPermissible hT₀sk (Finset.mem_filter.mp hU).1
    rw [Matrix.smul_mul, (AugRibbon.permissible_has_pi p hperm ω).2]

/-- Helper: `R ∈ permMiddleOfMidSet T₀` is trivial iff its mid-skeleton `T₀` is trivial. -/
private lemma isTrivial_iff_of_mem_permMiddle {n : ℕ} {T₀ : Ribbon n} (hT₀sk : T₀.IsMidSkeleton)
    {U : AugRibbon n} (hU : U ∈ permMiddleOfMidSet T₀) :
    U.toRibbon.IsTrivial ↔ T₀.IsTrivial := by
  obtain ⟨_, hsk, _⟩ := mem_permMiddleOfMidSet_props hT₀sk hU
  have hUperm := mem_permMiddleOfMidSet_isPermissible hT₀sk hU
  have hUV : U.V = T₀.V := congrArg Ribbon.V hsk
  have hUA : U.A = T₀.A := congrArg Ribbon.A hsk
  have hUB : U.B = T₀.B := congrArg Ribbon.B hsk
  constructor
  · rintro ⟨hVA, hVB, hE0⟩
    have hE0' : U.E = 0 := hE0
    refine ⟨hUV.symm.trans (hVA.trans hUA), hUV.symm.trans (hVB.trans hUB), ?_⟩
    rw [← hsk]
    simp [Ribbon.midEdges_eq, Ribbon.edgeSupport_eq,
      hE0']
  · rintro ⟨hVA, hVB, _⟩
    have hUVA : U.V = U.A := hUV.trans (hVA.trans hUA.symm)
    have hUVB : U.V = U.B := hUV.trans (hVB.trans hUB.symm)
    refine ⟨hUVA, hUVB, Multiset.eq_zero_of_forall_notMem fun e he ↦ ?_⟩
    exact hUperm.2.2.2.1 e (hUperm.2.1 (mem_edgesInside.mpr fun v hv ↦ hUVA ▸ U.hE e he v hv)) he

/-- Helper: `sparseAugDecompF0Nontrivial` written as a single sum over the permutation-invariant
set of `10`-sparse nontrivial permissible middle ribbons. -/
private lemma sparseAugDecompF0Nontrivial_eq_augMiddleSet_sum {n d D_V C : ℕ} (k p : ℝ)
    (ω : NonDiagEdge n → Bool) :
    sparseAugDecompF0Nontrivial n d D_V C k p ω =
      ∑ R ∈ @Finset.filter _ (fun R : AugRibbon n ↦ R.IsSparse 10 ∧ ¬ R.toRibbon.IsTrivial)
          (Classical.decPred _) (augMiddleSet n d D_V C),
        middleCondWeight n d D_V C k p R • R.subMatrix d p ω := by
  classical
  let sT := (validMiddleMidSkeletons n d D_V).filter
    fun T₀ ↦ T₀.midEdges.card ≤ T₀.V.card + C * d ∧ ¬ T₀.IsTrivial
  have hdisj : Set.PairwiseDisjoint (sT : Set (Ribbon n))
      (fun T₀ ↦ (permMiddleOfMidSet T₀).filter (AugRibbon.IsSparse 10)) := by
    intro T₁ hT₁ T₂ hT₂ hne
    refine Finset.disjoint_left.mpr fun U h1 h2 ↦ hne ?_
    have hsk₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₁).1).2.2
    have hsk₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₂).1).2.2
    have h1' := (mem_permMiddleOfMidSet_props hsk₁ (Finset.mem_filter.mp h1).1).2.1
    have h2' := (mem_permMiddleOfMidSet_props hsk₂ (Finset.mem_filter.mp h2).1).2.1
    exact h1'.symm.trans h2'
  have hset_eq : sT.biUnion (fun T₀ ↦ (permMiddleOfMidSet T₀).filter (AugRibbon.IsSparse 10)) =
      (augMiddleSet n d D_V C).filter fun R ↦ R.IsSparse 10 ∧ ¬ R.toRibbon.IsTrivial := by
    ext R
    simp only [sT, augMiddleSet_eq, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨T₀, ⟨hT₀v, hE, hnt⟩, hRperm, hRsp⟩
      have hsk := (Finset.mem_filter.mp hT₀v).2.2
      exact ⟨⟨T₀, ⟨hT₀v, hE⟩, hRperm⟩, hRsp,
        mt (isTrivial_iff_of_mem_permMiddle hsk hRperm).mp hnt⟩
    · rintro ⟨⟨T₀, ⟨hT₀v, hE⟩, hRperm⟩, hRsp, hRnt⟩
      have hsk := (Finset.mem_filter.mp hT₀v).2.2
      exact ⟨T₀, ⟨hT₀v, hE, mt (isTrivial_iff_of_mem_permMiddle hsk hRperm).mpr hRnt⟩,
        hRperm, hRsp⟩
  simp only [sparseAugDecompF0Nontrivial_eq_sum, sparseAugChainMat_nil]
  calc _ = ∑ T₀ ∈ sT, ∑ U ∈ (permMiddleOfMidSet T₀).filter (AugRibbon.IsSparse 10),
        middleCondWeight n d D_V C k p U • U.subMatrix d p ω :=
          Finset.sum_congr (by ext T₀; simp [sT]) fun _ _ ↦ rfl
    _ = ∑ R ∈ (augMiddleSet n d D_V C).filter
          (fun R ↦ R.IsSparse 10 ∧ ¬ R.toRibbon.IsTrivial),
        middleCondWeight n d D_V C k p R • R.subMatrix d p ω := by
          rw [← Finset.sum_biUnion hdisj, hset_eq]
    _ = _ := Finset.sum_congr (by ext R; simp) fun _ _ ↦ rfl

/-- **Lemma (`lem:nontrivial-middle-shapes`, `psdness.tex:1256-1260, 1592-1644`)**:
under the spectral-norm and Frobenius decay hypotheses for `n, d, D_V, C, k, p, ε, M_m, δ_frob`,
with failure probability strictly less than `2 * ε`,
`matOpNorm (sparseAugDecompF0Nontrivial n d D_V C k p ω) ≤ 1 / 4`. -/
theorem nontrivial_middle_shapes_bound {n d D_V C : ℕ} {k p ε M_m δ_frob : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C)
    (hDV_log : (d : ℝ) * Real.log (n : ℝ) ≤ (D_V : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ_pos : 0 ≤ δ_frob) (hδ_eps : δ_frob ≤ Real.sqrt ε)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hsep_cancel : 5 * (D_V : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hδ_bound : (Real.sqrt ((n : ℝ) * p) * Real.sqrt 2) ^ d *
        (Real.sqrt (2 * p)) ^ ((C - 1) * d) ≤ δ_frob)
    (hdecay_core : (160 * (40 / ε) ^ (1 / (2 * (D_V : ℝ)))) ^ 2 *
        (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (D_V : ℝ)) * (cBase d C) ^ 2 *
          (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    (hdecay_frob : 80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (1 / 4 : ℝ) < matOpNorm (sparseAugDecompF0Nontrivial n d D_V C k p ω)
      then (1 : ℝ) else 0) < 2 * ε := by
  classical
  have hp1 : p < 1 := by linarith
  let 𝒮 : Finset (AugRibbon n) :=
    (augMiddleSet n d D_V C).filter fun R ↦ R.IsSparse 10 ∧ ¬ R.toRibbon.IsTrivial
  have h𝒮_inv : ∀ (σ : Equiv.Perm (Fin n)) (R : AugRibbon n), R.mapPerm σ ∈ 𝒮 ↔ R ∈ 𝒮 := by
    intro σ R
    have hsp_iff : (R.mapPerm σ).IsSparse 10 ↔ R.IsSparse 10 := by
      simp only [AugRibbon.isSparse_iff, AugRibbon.mapPerm_nonABEdges, AugRibbon.mapPerm_nonABVerts,
        Finset.card_map]
    have htriv_iff : (R.mapPerm σ).toRibbon.IsTrivial ↔ R.toRibbon.IsTrivial := by
      simp only [Ribbon.isTrivial_iff, AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_V,
        Ribbon.mapPerm_E, Ribbon.mapPerm_A, Ribbon.mapPerm_B]
      have hinj : ∀ s t : Finset (Fin n), s.map σ.toEmbedding = t.map σ.toEmbedding ↔ s = t :=
        fun s t ↦ ⟨fun h ↦ Finset.map_injective σ.toEmbedding h, fun h ↦ h ▸ rfl⟩
      rw [hinj, hinj, Multiset.map_eq_zero]
    simp only [𝒮, Finset.mem_filter, mem_augMiddleSet_mapPerm σ, hsp_iff, htriv_iff]
  let orbits := 𝒮.image fun R ↦ (AugShape.ofRibbon R).ribbons n
  have horb_ne : ∀ O : {x // x ∈ orbits}, O.1.Nonempty := fun O ↦ by
    obtain ⟨R, _, hEq⟩ := Finset.mem_image.mp O.2
    exact ⟨R, hEq ▸ AugShape.mem_ofRibbon_ribbons R⟩
  let rep : {x // x ∈ orbits} → AugRibbon n := fun O ↦ AugShape.orbitRep O.1 (horb_ne O)
  let shp : {x // x ∈ orbits} → AugShape := fun O ↦ AugShape.ofRibbon (rep O)
  let wt : {x // x ∈ orbits} → ℝ := fun O ↦
    middleCondWeight n d D_V C k p (rep O) / (Fintype.card (shp O).autGroup : ℝ)
  have hrep_mem : ∀ O : {x // x ∈ orbits}, rep O ∈ 𝒮 := fun O ↦ by
    obtain ⟨R₁, hR₁𝒮, hEq⟩ := Finset.mem_image.mp O.2
    have hmem : rep O ∈ (AugShape.ofRibbon R₁).ribbons n := hEq ▸ AugShape.orbitRep_mem (horb_ne O)
    have h1 := AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁)
    rw [AugShape.ofRibbon_embed R₁] at h1
    rw [h1] at hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact hσ ▸ (h𝒮_inv σ R₁).mpr hR₁𝒮
  have horb_eq : ∀ O : {x // x ∈ orbits}, (shp O).ribbons n = O.1 := fun O ↦ by
    obtain ⟨R₁, _, hEq⟩ := Finset.mem_image.mp O.2
    have hmem : rep O ∈ (AugShape.ofRibbon R₁).ribbons n := hEq ▸ AugShape.orbitRep_mem (horb_ne O)
    have h1 := AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁)
    rw [AugShape.ofRibbon_embed R₁] at h1
    rw [h1] at hmem
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
    exact ((AugShape.ofRibbon_ribbons_eq_iff R₁ (rep O)).mpr ⟨σ, hσ⟩).symm.trans hEq
  have hshp_noniso : ∀ O₁ O₂ : {x // x ∈ orbits}, (shp O₁).IsIso (shp O₂) → O₁ = O₂ := by
    intro O₁ O₂ hiso
    by_contra hne
    have hneVal : (shp O₁).ribbons n ≠ (shp O₂).ribbons n := by
      rw [horb_eq O₁, horb_eq O₂]; exact fun h ↦ hne (Subtype.ext h)
    exact ofRibbon_noniso_of_orbit_ne hneVal hiso
  have hshp_inj : Function.Injective shp := fun O₁ O₂ hEq ↦
    hshp_noniso O₁ O₂ (hEq ▸ ⟨AugShape.Iso.refl _⟩)
  have hshp_perm : ∀ O : {x // x ∈ orbits}, (shp O).IsPermissibleShape d := fun O ↦ by
    have hRm := (Finset.mem_filter.mp (hrep_mem O)).1
    obtain ⟨T₀, hT₀f, hRp⟩ := Finset.mem_biUnion.mp hRm
    exact ofRibbon_isPermissibleShape_of_middle (Finset.mem_filter.mp hT₀f).1 hRp
  have hshp_nt : ∀ O : {x // x ∈ orbits},
      1 ≤ (shp O).nonABVerts.card ∧ (shp O).nonABVerts.card ≤ D_V := fun O ↦ by
    obtain ⟨hRm, _, hRnt⟩ := Finset.mem_filter.mp (hrep_mem O)
    obtain ⟨T₀, hT₀f, hRp⟩ := Finset.mem_biUnion.mp hRm
    obtain ⟨hT₀p, _, hT₀sk⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hT₀f).1
    obtain ⟨_, _, _, hVle⟩ := mem_properRibbonsLe.mp hT₀p
    obtain ⟨_, hsk, _⟩ := mem_permMiddleOfMidSet_props hT₀sk hRp
    have hRperm := mem_permMiddleOfMidSet_isPermissible hT₀sk hRp
    have hRV : (rep O).V = T₀.V := congrArg Ribbon.V hsk
    constructor
    · rw [ofRibbon_nonABVerts_card]
      by_contra hlt
      have h0 : (rep O).nonABVerts = ∅ := Finset.card_eq_zero.mp (by omega)
      have hVA : (rep O).V = (rep O).A := Finset.Subset.antisymm (fun x hx ↦ by
        by_contra hxA
        have hxnab : x ∈ (rep O).nonABVerts :=
          Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxA (Finset.mem_inter.mp h).1⟩
        rw [h0] at hxnab; exact Finset.notMem_empty _ hxnab) (rep O).hA
      have hVB : (rep O).V = (rep O).B := Finset.Subset.antisymm (fun x hx ↦ by
        by_contra hxB
        have hxnab : x ∈ (rep O).nonABVerts :=
          Finset.mem_sdiff.mpr ⟨hx, fun h ↦ hxB (Finset.mem_inter.mp h).2⟩
        rw [h0] at hxnab; exact Finset.notMem_empty _ hxnab) (rep O).hB
      have hE0 : (rep O).E = 0 := Multiset.eq_zero_of_forall_notMem fun e he ↦
        hRperm.2.2.2.1 e
          (hRperm.2.1 (mem_edgesInside.mpr fun v hv ↦ hVA ▸ (rep O).hE e he v hv)) he
      exact hRnt ⟨hVA, hVB, hE0⟩
    · calc (shp O).nonABVerts.card ≤ (shp O).v := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (shp O).nonABVerts
        _ = (rep O).V.card := (ofRibbon_map_fields _).1
        _ = T₀.V.card := by rw [hRV]
        _ ≤ D_V := hVle
  -- Bound `∑ O ∈ sub, (cFunction d D_V C 10 (shp O))⁻¹ ≤ 1 / 10` for any subset `sub ⊆
  -- orbits.attach`:
  have hsum_inv_c : ∀ sub : Finset {x // x ∈ orbits},
      ∑ O ∈ sub, (cFunction d D_V C 10 (shp O))⁻¹ ≤ 1 / 10 := fun sub ↦ by
    have hrew : ∑ O ∈ sub, (cFunction d D_V C 10 (shp O))⁻¹ =
        ∑ α ∈ sub.image shp, (cFunction d D_V C 10 α)⁻¹ := by
      rw [Finset.sum_image fun a _ b _ h ↦ hshp_inj h]
    rw [hrew]
    refine sum_inv_cFunction_le hd hDV hC (by omega) (sub.image shp)
      (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact hshp_perm O)
      (fun α hα β hβ hi ↦ by
        obtain ⟨O₁, _, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨O₂, _, rfl⟩ := Finset.mem_image.mp hβ
        rw [hshp_noniso O₁ O₂ hi])
      (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact hshp_nt O)
  -- Split `orbits.attach` into Core and High-Excess orbits:
  let O_core := orbits.attach.filter fun O ↦
    (shp O).nonABVerts.card ≤ C * d ∨ (shp O).E.card ≤ (shp O).nonABVerts.card + C * d
  let O_high := orbits.attach.filter fun O ↦
    C * d < (shp O).nonABVerts.card ∧ (shp O).nonABVerts.card + C * d < (shp O).E.card
  let M_core : (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
    fun ω ↦ ∑ O ∈ O_core, wt O • (shp O).subGraphMatrix n d p ω
  let M_high : (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
    fun ω ↦ ∑ O ∈ O_high, wt O • (shp O).subGraphMatrix n d p ω
  have hM_split : ∀ ω : NonDiagEdge n → Bool,
      sparseAugDecompF0Nontrivial n d D_V C k p ω = M_core ω + M_high ω := fun ω ↦ by
    rw [sparseAugDecompF0Nontrivial_eq_augMiddleSet_sum]
    have hsum_𝒮 : ∑ R ∈ @Finset.filter _
          (fun R : AugRibbon n ↦ R.IsSparse 10 ∧ ¬ R.toRibbon.IsTrivial)
          (Classical.decPred _) (augMiddleSet n d D_V C),
          middleCondWeight n d D_V C k p R • R.subMatrix d p ω =
        ∑ R ∈ 𝒮, middleCondWeight n d D_V C k p R • R.subMatrix d p ω :=
      Finset.sum_congr (by ext R; simp [𝒮]) fun _ _ ↦ rfl
    have hcol := AugShape.sum_equivariant_augRibbons_eq_sum_shapes (d := d) p ω 𝒮
      (middleCondWeight n d D_V C k p) h𝒮_inv (fun σ R ↦ middleCondWeight_mapPerm σ k p R)
    dsimp only at hcol
    rw [hsum_𝒮, hcol]
    have hdisj : Disjoint O_core O_high := Finset.disjoint_left.mpr fun O h1 h2 ↦ by
      rcases (Finset.mem_filter.mp h1).2 with hle | hle <;>
        have ⟨hg1, hg2⟩ := (Finset.mem_filter.mp h2).2 <;> omega
    have hunion : O_core ∪ O_high = orbits.attach := by
      ext O; simp only [O_core, O_high, Finset.mem_union, Finset.mem_filter, Finset.mem_attach,
        true_and, iff_true]
      by_cases h1 : (shp O).nonABVerts.card ≤ C * d
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : (shp O).E.card ≤ (shp O).nonABVerts.card + C * d
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨by omega, by omega⟩
    have horb_set : @Finset.image _ _ (Classical.decEq _)
        (fun R ↦ (AugShape.ofRibbon R).ribbons n) 𝒮 = orbits := by
      ext x; simp [orbits]
    trans (∑ O ∈ orbits.attach, wt O • (shp O).subGraphMatrix n d p ω)
    · refine Finset.sum_bij (fun O _ ↦ ⟨O.1, horb_set ▸ O.2⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : {x // x ∈ orbits} ↦ x.1) h))
        (fun O _ ↦ ⟨⟨O.1, horb_set.symm ▸ O.2⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ ↦ rfl)
    · rw [← hunion, Finset.sum_union hdisj]
  -- Part 1: Core failure probability `< ε`:
  have hcore_prob : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (1 / 10 : ℝ) < matOpNorm (M_core ω) then (1 : ℝ) else 0) < ε := by
    let bad : {x // x ∈ orbits} → (NonDiagEdge n → Bool) → Prop := fun O ω ↦
      (cFunction d D_V C 10 (shp O))⁻¹ <
        |middleCondWeight n d D_V C k p (rep O)| *
          matOpNorm ((shp O).subGraphMatrix n d p ω) / (Fintype.card (shp O).autGroup : ℝ)
    have himp : ∀ ω : NonDiagEdge n → Bool,
        (1 / 10 : ℝ) < matOpNorm (M_core ω) → ∃ O ∈ O_core, bad O ω := by
      intro ω hgt
      by_contra hnone; push Not at hnone
      have hle : matOpNorm (M_core ω) ≤ 1 / 10 := by
        calc matOpNorm (M_core ω)
            ≤ ∑ O ∈ O_core, matOpNorm (wt O • (shp O).subGraphMatrix n d p ω) :=
              matOpNorm_sum_le O_core _
          _ = ∑ O ∈ O_core, |middleCondWeight n d D_V C k p (rep O)| *
                matOpNorm ((shp O).subGraphMatrix n d p ω) /
                (Fintype.card (shp O).autGroup : ℝ) := by
              refine Finset.sum_congr rfl fun O _ ↦ ?_
              have haut_nn : (0 : ℝ) ≤ (Fintype.card (shp O).autGroup : ℝ) := Nat.cast_nonneg _
              rw [matOpNorm_smul, show |wt O| =
                |middleCondWeight n d D_V C k p (rep O)| /
                  (Fintype.card (shp O).autGroup : ℝ) by
                dsimp only [wt]; rw [abs_div, abs_of_nonneg haut_nn]]
              ring
          _ ≤ ∑ O ∈ O_core, (cFunction d D_V C 10 (shp O))⁻¹ :=
              Finset.sum_le_sum fun O hO ↦ not_lt.mp (hnone O hO)
          _ ≤ 1 / 10 := hsum_inv_c O_core
      linarith
    have hstep1 : Cslib.BitString.bernoulliAverage p (fun ω ↦
          if (1 / 10 : ℝ) < matOpNorm (M_core ω) then (1 : ℝ) else 0) ≤
        ∑ O ∈ O_core, Cslib.BitString.bernoulliAverage p (fun ω ↦
          if bad O ω then (1 : ℝ) else 0) :=
      (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
        by_cases h : (1 / 10 : ℝ) < matOpNorm (M_core ω)
        · rw [ite_eq_left h, ite_eq_left (himp ω h)]
        · rw [ite_eq_right h]; split_ifs <;> norm_num).trans
        (bernoulliAverage_exists_le_sum hp0.le hp1.le O_core bad)
    have hstep2 : ∑ O ∈ O_core, Cslib.BitString.bernoulliAverage p (fun ω ↦
          if bad O ω then (1 : ℝ) else 0) ≤
        ∑ O ∈ O_core, ε / cFunction d D_V C 10 (shp O) := by
      refine Finset.sum_le_sum fun O hO ↦ le_of_lt ?_
      obtain ⟨hRm, hRsp, hRnt⟩ := Finset.mem_filter.mp (hrep_mem O)
      exact nontrivial_middle_core_single hn hd hDV hC hDV_log hp0 hp12 hk hε hε1 h8 hMm_ge1 hMm
        hsep_cancel hdecay_core hRm hRsp hRnt (Finset.mem_filter.mp hO).2
    have hstep3 : ∑ O ∈ O_core, ε / cFunction d D_V C 10 (shp O) ≤ ε / 10 := by
      calc ∑ O ∈ O_core, ε / cFunction d D_V C 10 (shp O)
          = ε * ∑ O ∈ O_core, (cFunction d D_V C 10 (shp O))⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
        _ ≤ ε * (1 / 10) := mul_le_mul_of_nonneg_left (hsum_inv_c O_core) hε.le
        _ = ε / 10 := by ring
    linarith
  -- Part 2: High-excess failure probability `< ε` via Frobenius trick + Markov:
  have hhigh_prob : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if (1 / 8 : ℝ) < matOpNorm (M_high ω) then (1 : ℝ) else 0) < ε := by
    have htr_le : Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (M_high ω * (M_high ω)ᵀ)) ≤ (δ_frob / 10) ^ 2 := by
      have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
        (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
        (fun ω ↦ by
          unfold Cslib.BitString.bernoulliWeight
          exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
        O_high (fun O ω ↦ wt O • (shp O).subGraphMatrix n d p ω)
      have hterm : ∀ O ∈ O_high,
          Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace ((wt O • (shp O).subGraphMatrix n d p ω) *
              (wt O • (shp O).subGraphMatrix n d p ω)ᵀ))) ≤
          δ_frob / cFunction d D_V C 10 (shp O) := fun O hO ↦ by
        have htr_smul : ∀ ω, Matrix.trace ((wt O • (shp O).subGraphMatrix n d p ω) *
              (wt O • (shp O).subGraphMatrix n d p ω)ᵀ) =
            (wt O) ^ 2 * Matrix.trace ((shp O).subGraphMatrix n d p ω *
              ((shp O).subGraphMatrix n d p ω)ᵀ) := fun ω ↦ by
          simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.trace_smul, smul_eq_mul, sq]
        have havg_smul : Cslib.BitString.bernoulliAverage p (fun ω ↦
              Matrix.trace ((wt O • (shp O).subGraphMatrix n d p ω) *
                (wt O • (shp O).subGraphMatrix n d p ω)ᵀ)) =
            (wt O) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
              Matrix.trace ((shp O).subGraphMatrix n d p ω *
                ((shp O).subGraphMatrix n d p ω)ᵀ)) := by
          simp_rw [htr_smul]; unfold Cslib.BitString.bernoulliAverage
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [havg_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
        have haut_nn : (0 : ℝ) ≤ (Fintype.card (shp O).autGroup : ℝ) := Nat.cast_nonneg _
        have habs_wt : |wt O| =
            |middleCondWeight n d D_V C k p (rep O)| / (Fintype.card (shp O).autGroup : ℝ) := by
          dsimp only [wt]; rw [abs_div, abs_of_nonneg haut_nn]
        rw [habs_wt, div_mul_eq_mul_div]
        obtain ⟨hRm, hRsp, _⟩ := Finset.mem_filter.mp (hrep_mem O)
        obtain ⟨hlarge, hhigh⟩ := (Finset.mem_filter.mp hO).2
        exact nontrivial_middle_frob_single hn hd hDV hC hp0 hp12 hnp_ge1 hk hδ_pos h8 hMm_ge1
          hMm h8_sqrt hδ_bound hdecay_frob hRm hRsp hlarge hhigh
      have hsum_le : ∑ O ∈ O_high, Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace ((wt O • (shp O).subGraphMatrix n d p ω) *
              (wt O • (shp O).subGraphMatrix n d p ω)ᵀ))) ≤ δ_frob / 10 := by
        calc ∑ O ∈ O_high, _
            ≤ ∑ O ∈ O_high, δ_frob / cFunction d D_V C 10 (shp O) := Finset.sum_le_sum hterm
          _ = δ_frob * ∑ O ∈ O_high, (cFunction d D_V C 10 (shp O))⁻¹ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv _ _
          _ ≤ δ_frob * (1 / 10) := mul_le_mul_of_nonneg_left (hsum_inv_c O_high) hδ_pos
          _ = δ_frob / 10 := by ring
      exact hfrob2.trans (pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_le 2)
    have hsq_exp : Cslib.BitString.bernoulliAverage p (fun ω ↦ (matOpNorm (M_high ω)) ^ 2) ≤
        ε * (1 / 8 : ℝ) ^ 2 := by
      have hpt : ∀ ω, (matOpNorm (M_high ω)) ^ 2 ≤ Matrix.trace (M_high ω * (M_high ω)ᵀ) :=
        fun ω ↦ by
        simpa using matOpNorm_pow_two_mul_le_trace_pow (M_high ω) (q := 1) le_rfl
      have hδsq : (δ_frob / 10) ^ 2 ≤ ε / 100 := by
        have h1 : δ_frob ^ 2 ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ hδ_pos hδ_eps 2
        rw [Real.sq_sqrt hε.le] at h1
        linarith
      have h1 := (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le hpt).trans htr_le
      linarith
    have hmarkov := bernoulliAverage_markov_lt hp0.le hp1.le
      (f := fun ω ↦ (matOpNorm (M_high ω)) ^ 2) (fun _ ↦ sq_nonneg _)
      (t := (1 / 8 : ℝ) ^ 2) (by positivity) hε hsq_exp
    refine lt_of_le_of_lt (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_) hmarkov
    by_cases h : (1 / 8 : ℝ) < matOpNorm (M_high ω)
    · have hsq : (1 / 8 : ℝ) ^ 2 < (matOpNorm (M_high ω)) ^ 2 := by nlinarith
      rw [ite_eq_left h, ite_eq_left hsq]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  -- Combine Core and High-Excess via `bernoulliAverage_or_le_add`:
  have hor : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / 4 : ℝ) < matOpNorm (sparseAugDecompF0Nontrivial n d D_V C k p ω)
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / 10 : ℝ) < matOpNorm (M_core ω) then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / 8 : ℝ) < matOpNorm (M_high ω) then (1 : ℝ) else 0) :=
    (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
      by_cases h : (1 / 4 : ℝ) < matOpNorm (sparseAugDecompF0Nontrivial n d D_V C k p ω)
      · have htri : matOpNorm (sparseAugDecompF0Nontrivial n d D_V C k p ω) ≤
            matOpNorm (M_core ω) + matOpNorm (M_high ω) := by
          rw [hM_split ω]; exact matOpNorm_add_le _ _
        have hdisj : (1 / 10 : ℝ) < matOpNorm (M_core ω) ∨ (1 / 8 : ℝ) < matOpNorm (M_high ω) := by
          by_contra hboth; push Not at hboth; linarith
        rw [ite_eq_left h, ite_eq_left hdisj]
      · rw [ite_eq_right h]; split_ifs <;> norm_num).trans
      (bernoulliAverage_or_le_add hp0.le hp1.le _ _)
  linarith

end Papers.arxiv_2111_09250
