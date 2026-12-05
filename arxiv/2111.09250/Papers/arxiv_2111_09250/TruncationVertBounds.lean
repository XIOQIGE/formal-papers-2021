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

public import Papers.arxiv_2111_09250.TruncationVertInitAux

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Truncation Initial Term & Full `augTruncErrorVerts` Bound (`psdness.tex` §6.7)

Orbit-triple Frobenius assembly (`propCompTriple_frob_bound`), high-probability operator-norm bound
for `sparseAugTVertInit` (`sparseAugTVertInit_bound`), and assembled `truncation_error_verts_bound`
for `augTruncErrorVerts n d D_V C k p ω`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-- **Frobenius bound for a single initial vertex-truncation triple** `x ∈ validTVertInitItems`:
bounds `|tVertInitWeight x| * √𝔼[tr(M_τ M_τᵀ)]` normalized by `(c(α_L) c(α_T) c(α_L') (d!)^2)⁻¹`. -/
private theorem tVertInit_single_frob {n d D_V C : ℕ} {k p M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hBv_ge1 : 1 ≤ B_v)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hdecay : B_v * (M_m ^ 2 * cBase d C * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    {x : (AugRibbon n × AugRibbon n) × AugRibbon n}
    (hx : x ∈ validTVertInitItems n d D_V) :
    let αL := AugShape.ofRibbon x.1.1
    let αT := AugShape.ofRibbon x.1.2
    let αL' := AugShape.ofRibbon x.2
    let τ := AugShape.ofRibbon (tVertInitComp x)
    |tVertInitWeight n d D_V k p x| *
        Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) ≤
      ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
        cFunction d D_V C 10 αL * cFunction d D_V C 10 αT * cFunction d D_V C 10 αL')⁻¹ *
      (B_v ^ (-(D_V : ℝ)) * (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d) := by
  classical
  intro αL αT αL' τ
  have hp1 : p < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBc_ge1 : (1 : ℝ) ≤ cBase d C := cBase_ge_one hd hC
  obtain ⟨hprod, hpc, hgt⟩ := Finset.mem_filter.mp hx
  obtain ⟨hLT, hL'f⟩ := Finset.mem_product.mp hprod
  obtain ⟨hLf, hTf⟩ := Finset.mem_product.mp hLT
  obtain ⟨hLm, hLsp⟩ := Finset.mem_filter.mp hLf
  obtain ⟨hTm, hTsp⟩ := Finset.mem_filter.mp hTf
  obtain ⟨hL'm, hL'sp⟩ := Finset.mem_filter.mp hL'f
  obtain ⟨L₀, hL₀, hLeq⟩ := Finset.mem_image.mp hLm
  obtain ⟨L'₀, hL'₀, hL'eq⟩ := Finset.mem_image.mp hL'm
  obtain ⟨T₀, hT₀, hUT⟩ := Finset.mem_biUnion.mp hTm
  have hαL_perm : αL.IsPermissibleShape d := by
    dsimp only [αL]; rw [← hLeq]; exact ofRibbon_isPermissibleShape_of_left hL₀
  have hαL'_perm : αL'.IsPermissibleShape d := by
    dsimp only [αL']; rw [← hL'eq]; exact ofRibbon_isPermissibleShape_of_left hL'₀
  have hαT_perm : αT.IsPermissibleShape d :=
    ofRibbon_isPermissibleShape_of_middle (Finset.mem_filter.mp hT₀).1 hUT
  have hαL_sp10 : αL.IsSparse 10 := by
    have h9 := (ofRibbon_isSparse (s := 9) x.1.1).mpr hLsp
    simp only [AugShape.isSparse_iff] at h9 ⊢
    exact h9.trans (Nat.mul_le_mul_right _ (by omega))
  have hαT_sp10 : αT.IsSparse 10 := (ofRibbon_isSparse (s := 10) x.1.2).mpr hTsp
  have hαL'_sp10 : αL'.IsSparse 10 := by
    have h9 := (ofRibbon_isSparse (s := 9) x.2).mpr hL'sp
    simp only [AugShape.isSparse_iff] at h9 ⊢
    exact h9.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨hτ_nodup, hτ_disjF, hτ_disjQ, hτ_iso, hτ_vle, hτ_Ule, hτ_Vle,
    hτ_Ecard, hv_sum, hτ_w⟩ := propCompTriple_props hLm hTm hL'm hpc
  change τ.U.card ≤ d at hτ_Ule
  change τ.V.card ≤ d at hτ_Vle
  change τ.E.card = x.1.1.E.card + x.1.2.E.card + x.2.E.card at hτ_Ecard
  change τ.v + x.1.1.B.card + x.1.2.B.card = x.1.1.V.card + x.1.2.V.card + x.2.V.card at hv_sum
  have hτ_vgt : D_V < τ.v := by rw [(ofRibbon_map_fields (tVertInitComp x)).1]; exact hgt
  set E_sum : ℝ := αL.vertexExcess + αT.vertexExcess + αL'.vertexExcess
  have hE_nn : 0 ≤ E_sum := by
    have h1 : 0 ≤ αL.vertexExcess :=
      le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αL.vertexExcess_ge.2
    have h2 : 0 ≤ αT.vertexExcess :=
      le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αT.vertexExcess_ge.2
    have h3 : 0 ≤ αL'.vertexExcess :=
      le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αL'.vertexExcess_ge.2
    linarith
  have hE_lb : (D_V : ℝ) - (d : ℝ) ≤ E_sum := by
    rw [← hτ_w]; simp only [AugShape.vertexExcess_eq]
    have h1 : (D_V : ℝ) ≤ (τ.v : ℝ) := by exact_mod_cast hτ_vgt.le
    have h2 : ((τ.U.card + τ.V.card : ℕ) : ℝ) / 2 ≤ (d : ℝ) := by
      have : τ.U.card + τ.V.card ≤ 2 * d := by omega
      have hR : ((τ.U.card + τ.V.card : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hv_le : (τ.v : ℝ) ≤ E_sum + (d : ℝ) := by
    rw [← hτ_w]; simp only [AugShape.vertexExcess_eq]
    have h2 : ((τ.U.card + τ.V.card : ℕ) : ℝ) / 2 ≤ (d : ℝ) := by
      have : τ.U.card + τ.V.card ≤ 2 * d := by omega
      have hR : ((τ.U.card + τ.V.card : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast this
      linarith
    linarith
  -- Step 1: High-excess edge counts `r_L, r_T, r_L'` and `cFunction` upper bounds:
  let rOf : AugShape → ℕ := fun α ↦
    if C * d < α.nonABVerts.card ∧ α.nonABVerts.card + C * d < α.E.card
    then α.E.card - α.nonABVerts.card - C * d else 0
  have hc_of : ∀ α : AugShape, α.IsPermissibleShape d → α.IsSparse 10 →
      cFunction d D_V C 10 α ≤ 40 * (cBase d C) ^ α.vertexExcess * (8 * (D_V : ℝ)) ^ (rOf α) := by
    intro α hp hs; dsimp only [rOf]
    split_ifs with hhi
    · exact cFunction_le_high hd hC hp hhi.1 hhi.2
    · rw [pow_zero, mul_one]
      have hcore : α.nonABVerts.card ≤ C * d ∨ α.E.card ≤ α.nonABVerts.card + C * d := by
        by_contra h; push Not at h; exact hhi ⟨h.1, h.2⟩
      exact cFunction_le_core_or_triv hd hC hp hs hcore
  have hr_le_E : ∀ α : AugShape, rOf α ≤ α.E.card := fun α ↦ by
    dsimp only [rOf]; split_ifs <;> omega
  have hr_add_v : ∀ (U : AugRibbon n), U.V.card ≤ U.E.card + 2 * d →
      (AugShape.ofRibbon U).IsPermissibleShape d →
      (AugShape.ofRibbon U).v + rOf (AugShape.ofRibbon U) ≤
        (AugShape.ofRibbon U).E.card + 2 * d := by
    intro U hVE hperm
    set α := AugShape.ofRibbon U
    have hv : α.v = U.V.card := (ofRibbon_map_fields U).1
    have hE : α.E.card = U.E.card := ofRibbon_E_card U
    dsimp only [rOf]
    split_ifs with hhi
    · have h2 : α.nonABVerts.card + (α.U ∩ α.V).card = α.v := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (α.U ∩ α.V))
        simpa [AugShape.nonABVerts_eq, Fintype.card_fin] using this
      have h3 : (α.U ∩ α.V).card ≤ d :=
        (Finset.card_le_card Finset.inter_subset_left).trans hperm.2.1
      have hCd : d ≤ C * d := Nat.le_mul_of_pos_left d (by omega)
      omega
    · omega
  set r_tot : ℕ := rOf αL + rOf αT + rOf αL'
  have hr_tot_le : r_tot ≤ τ.E.card := by
    have h1 : rOf αL ≤ x.1.1.E.card := (hr_le_E αL).trans_eq (ofRibbon_E_card x.1.1)
    have h2 : rOf αT ≤ x.1.2.E.card := (hr_le_E αT).trans_eq (ofRibbon_E_card x.1.2)
    have h3 : rOf αL' ≤ x.2.E.card := (hr_le_E αL').trans_eq (ofRibbon_E_card x.2)
    omega
  have hedge_lb : τ.v + r_tot ≤ τ.E.card + 6 * d := by
    have h1 : αL.v + rOf αL ≤ αL.E.card + 2 * d :=
      hr_add_v x.1.1 (augLeftSet_V_le_E_add_2d hLm) hαL_perm
    have h2 : αT.v + rOf αT ≤ αT.E.card + 2 * d :=
      hr_add_v x.1.2 (augMiddleSet_V_le_E_add_2d hTm) hαT_perm
    have h3 : αL'.v + rOf αL' ≤ αL'.E.card + 2 * d :=
      hr_add_v x.2 (augLeftSet_V_le_E_add_2d hL'm) hαL'_perm
    have hv1 : αL.v = x.1.1.V.card := (ofRibbon_map_fields x.1.1).1
    have hv2 : αT.v = x.1.2.V.card := (ofRibbon_map_fields x.1.2).1
    have hv3 : αL'.v = x.2.V.card := (ofRibbon_map_fields x.2).1
    have hE1 : αL.E.card = x.1.1.E.card := ofRibbon_E_card x.1.1
    have hE2 : αT.E.card = x.1.2.E.card := ofRibbon_E_card x.1.2
    have hE3 : αL'.E.card = x.2.E.card := ofRibbon_E_card x.2
    omega
  -- Step 2: Conditioned weight bound `|tVertInitWeight x|`:
  have hstd_bound : ∀ (U : AugRibbon n), U.A.card ≤ d → U.B.card ≤ d →
      0 ≤ stdWeight k p U ∧
      stdWeight k p U ≤ M_m ^ (2 * (AugShape.ofRibbon U).vertexExcess) *
        ((k / (n : ℝ)) ^ (AugShape.ofRibbon U).vertexExcess *
          (Real.sqrt (p / (1 - p))) ^ U.E.card) := fun U hAd hBd ↦ by
    have hm_nn : 0 ≤ AugRibbon.mFactor p U.toRibbon := by
      simp only [AugRibbon.mFactor_eq]; exact Real.rpow_nonneg (inv_nonneg.mpr (by linarith)) _
    have hc_eq : ribbonCoeff k p U.toRibbon =
        (k / (n : ℝ)) ^ (AugShape.ofRibbon U).vertexExcess *
          (Real.sqrt (p / (1 - p))) ^ U.E.card := by
      rw [ofRibbon_vertexExcess U]; rfl
    have hc_nn : 0 ≤ ribbonCoeff k p U.toRibbon := by rw [hc_eq]; positivity
    have hnab_le : ((U.V \ (U.A ∩ U.B)).card : ℝ) ≤ 2 * (AugShape.ofRibbon U).vertexExcess := by
      change (U.nonABVerts.card : ℝ) ≤ _
      rw [← ofRibbon_nonABVerts_card U]
      linarith [(AugShape.ofRibbon U).vertexExcess_ge.2]
    have hm_le : AugRibbon.mFactor p U.toRibbon ≤
        M_m ^ (2 * (AugShape.ofRibbon U).vertexExcess) := by
      calc AugRibbon.mFactor p U.toRibbon
          ≤ (((1 - p)⁻¹) ^ (2 * d : ℝ)) ^ ((U.V \ (U.A ∩ U.B)).card : ℝ) :=
            AugRibbon.mFactor_le hp0.le hp1 U.toRibbon hAd hBd
        _ ≤ M_m ^ ((U.V \ (U.A ∩ U.B)).card : ℝ) :=
            Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)
        _ ≤ M_m ^ (2 * (AugShape.ofRibbon U).vertexExcess) :=
            Real.rpow_le_rpow_of_exponent_le hMm_ge1 hnab_le
    refine ⟨mul_nonneg hm_nn hc_nn, ?_⟩
    simp only [stdWeight_eq]; rw [hc_eq]
    exact mul_le_mul_of_nonneg_right hm_le (by positivity)
  have h1s := hstd_bound x.1.1 (ofRibbon_U_card x.1.1 ▸ hαL_perm.2.1)
    (ofRibbon_V_card x.1.1 ▸ hαL_perm.2.2.1)
  have h2s := hstd_bound x.1.2 (ofRibbon_U_card x.1.2 ▸ hαT_perm.2.1)
    (ofRibbon_V_card x.1.2 ▸ hαT_perm.2.2.1)
  have h3s := hstd_bound x.2 (ofRibbon_U_card x.2 ▸ hαL'_perm.2.1)
    (ofRibbon_V_card x.2 ▸ hαL'_perm.2.2.1)
  have hcond_2 : ∀ {a b : ℝ}, 0 ≤ b → |a - b| ≤ 8 * (D_V : ℝ) ^ 4 * p * |b| → |a| ≤ 2 * b := by
    intro a b hb hsub
    rw [abs_of_nonneg hb] at hsub
    have hmul : 8 * (D_V : ℝ) ^ 4 * p * b ≤ 1 * b := mul_le_mul_of_nonneg_right h8 hb
    have htri := abs_sub_abs_le_abs_sub a b
    rw [abs_of_nonneg hb] at htri
    linarith
  have hwL : |leftCondWeight n d D_V k p x.1.1| ≤ 2 * stdWeight k p x.1.1 :=
    hcond_2 h1s.1 (leftCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hLm hLsp)
  have hwT : |middleCondWeight n d D_V (D_V ^ 2) k p x.1.2| ≤ 2 * stdWeight k p x.1.2 :=
    hcond_2 h2s.1 (middleCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hTm hTsp)
  have hwL' : |leftCondWeight n d D_V k p x.2| ≤ 2 * stdWeight k p x.2 :=
    hcond_2 h3s.1 (leftCondWeight_sub_abs_le (k := k) hp0 hp12 h8 hL'm hL'sp)
  have hw_tot : |tVertInitWeight n d D_V k p x| ≤
      8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
    have hMm_pos : 0 < M_m := by linarith
    have hM_prod : M_m ^ (2 * αL.vertexExcess) * M_m ^ (2 * αT.vertexExcess) *
          M_m ^ (2 * αL'.vertexExcess) = M_m ^ (2 * E_sum) := by
      rw [← Real.rpow_add hMm_pos, ← Real.rpow_add hMm_pos]; congr 1; ring
    have hk_prod : (k / (n : ℝ)) ^ αL.vertexExcess * (k / (n : ℝ)) ^ αT.vertexExcess *
          (k / (n : ℝ)) ^ αL'.vertexExcess = (k / (n : ℝ)) ^ E_sum := by
      have hrpow_add_nn : ∀ {x a b : ℝ}, 0 ≤ x → 0 ≤ a → 0 ≤ b →
          x ^ a * x ^ b = x ^ (a + b) := fun {x a b} hx ha hb ↦ by
        rcases eq_or_lt_of_le hx with rfl | hxpos
        · rcases eq_or_lt_of_le ha with rfl | hapos
          · simp
          · rw [Real.zero_rpow hapos.ne', zero_mul, Real.zero_rpow (by linarith)]
        · exact (Real.rpow_add hxpos a b).symm
      have hL_nn : 0 ≤ αL.vertexExcess :=
        le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αL.vertexExcess_ge.2
      have hT_nn : 0 ≤ αT.vertexExcess :=
        le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αT.vertexExcess_ge.2
      have hL'_nn : 0 ≤ αL'.vertexExcess :=
        le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αL'.vertexExcess_ge.2
      rw [hrpow_add_nn (div_nonneg hk hn_pos.le) hL_nn hT_nn,
        hrpow_add_nn (div_nonneg hk hn_pos.le) (by linarith) hL'_nn]
    have hE_prod : (Real.sqrt (p / (1 - p))) ^ x.1.1.E.card *
          (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card * (Real.sqrt (p / (1 - p))) ^ x.2.E.card =
        (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
      rw [← pow_add, ← pow_add, hτ_Ecard]
    calc |tVertInitWeight n d D_V k p x|
        = |leftCondWeight n d D_V k p x.1.1| *
            |middleCondWeight n d D_V (D_V ^ 2) k p x.1.2| *
            |leftCondWeight n d D_V k p x.2| := by rw [tVertInitWeight_eq, abs_mul, abs_mul]
      _ ≤ (2 * stdWeight k p x.1.1) * (2 * stdWeight k p x.1.2) * (2 * stdWeight k p x.2) :=
          mul_le_mul (mul_le_mul hwL hwT (abs_nonneg _) (by linarith [h1s.1])) hwL' (abs_nonneg _)
            (mul_nonneg (by linarith [h1s.1]) (by linarith [h2s.1]))
      _ ≤ (2 * (M_m ^ (2 * αL.vertexExcess) * ((k / (n : ℝ)) ^ αL.vertexExcess *
              (Real.sqrt (p / (1 - p))) ^ x.1.1.E.card))) *
          (2 * (M_m ^ (2 * αT.vertexExcess) * ((k / (n : ℝ)) ^ αT.vertexExcess *
              (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card))) *
          (2 * (M_m ^ (2 * αL'.vertexExcess) * ((k / (n : ℝ)) ^ αL'.vertexExcess *
              (Real.sqrt (p / (1 - p))) ^ x.2.E.card))) := by
          have hb1 : 2 * stdWeight k p x.1.1 ≤ 2 * (M_m ^ (2 * αL.vertexExcess) *
              ((k / (n : ℝ)) ^ αL.vertexExcess * (Real.sqrt (p / (1 - p))) ^ x.1.1.E.card)) :=
            mul_le_mul_of_nonneg_left h1s.2 (by norm_num)
          have hb2 : 2 * stdWeight k p x.1.2 ≤ 2 * (M_m ^ (2 * αT.vertexExcess) *
              ((k / (n : ℝ)) ^ αT.vertexExcess * (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card)) :=
            mul_le_mul_of_nonneg_left h2s.2 (by norm_num)
          have hb3 : 2 * stdWeight k p x.2 ≤ 2 * (M_m ^ (2 * αL'.vertexExcess) *
              ((k / (n : ℝ)) ^ αL'.vertexExcess * (Real.sqrt (p / (1 - p))) ^ x.2.E.card)) :=
            mul_le_mul_of_nonneg_left h3s.2 (by norm_num)
          exact mul_le_mul
            (mul_le_mul hb1 hb2 (by linarith [h2s.1]) (by positivity))
            hb3 (by linarith [h3s.1]) (by positivity)
      _ = 8 * (M_m ^ (2 * αL.vertexExcess) * M_m ^ (2 * αT.vertexExcess) *
              M_m ^ (2 * αL'.vertexExcess)) *
            ((k / (n : ℝ)) ^ αL.vertexExcess * (k / (n : ℝ)) ^ αT.vertexExcess *
              (k / (n : ℝ)) ^ αL'.vertexExcess) *
            ((Real.sqrt (p / (1 - p))) ^ x.1.1.E.card *
              (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card *
              (Real.sqrt (p / (1 - p))) ^ x.2.E.card) := by ring
      _ = 8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
          rw [hM_prod, hk_prod, hE_prod]
  -- Step 3: Apply `proper_composite_frob_sqrt_le` on `τ`:
  have htr_le : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) ≤
      Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
        (Real.sqrt (n : ℝ)) ^ τ.v :=
    proper_composite_frob_sqrt_le hn hDV hp0 hp12 hE_nn hτ_nodup hτ_disjF hτ_disjQ hτ_iso
      hτ_vle hτ_Ule hv_le
  -- Step 4: Multiply by `(3 d)^3 * (d!)^2 * c(αL) * c(αT) * c(αL')` and close:
  have hden_pos : 0 < (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
      cFunction d D_V C 10 αL * cFunction d D_V C 10 αT * cFunction d D_V C 10 αL' := by
    have h1 : 0 < cFunction d D_V C 10 αL := cFunction_pos hd hDV (by omega) αL
    have h2 : 0 < cFunction d D_V C 10 αT := cFunction_pos hd hDV (by omega) αT
    have h3 : 0 < cFunction d D_V C 10 αL' := cFunction_pos hd hDV (by omega) αL'
    have hfac : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    positivity
  have hBc_pos : 0 < cBase d C := by linarith
  have hc_prod : cFunction d D_V C 10 αL * cFunction d D_V C 10 αT * cFunction d D_V C 10 αL' ≤
      (40 : ℝ) ^ 3 * (cBase d C) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot := by
    have hcL := hc_of αL hαL_perm hαL_sp10
    have hcT := hc_of αT hαT_perm hαT_sp10
    have hcL' := hc_of αL' hαL'_perm hαL'_sp10
    have h1 : 0 < cFunction d D_V C 10 αL := cFunction_pos hd hDV (by omega) αL
    have h2 : 0 < cFunction d D_V C 10 αT := cFunction_pos hd hDV (by omega) αT
    have h3 : 0 < cFunction d D_V C 10 αL' := cFunction_pos hd hDV (by omega) αL'
    calc cFunction d D_V C 10 αL * cFunction d D_V C 10 αT * cFunction d D_V C 10 αL'
        ≤ (40 * (cBase d C) ^ αL.vertexExcess * (8 * (D_V : ℝ)) ^ rOf αL) *
          (40 * (cBase d C) ^ αT.vertexExcess * (8 * (D_V : ℝ)) ^ rOf αT) *
          (40 * (cBase d C) ^ αL'.vertexExcess * (8 * (D_V : ℝ)) ^ rOf αL') := by gcongr
      _ = (40 : ℝ) ^ 3 * ((cBase d C) ^ αL.vertexExcess * (cBase d C) ^ αT.vertexExcess *
            (cBase d C) ^ αL'.vertexExcess) *
          ((8 * (D_V : ℝ)) ^ rOf αL * (8 * (D_V : ℝ)) ^ rOf αT * (8 * (D_V : ℝ)) ^ rOf αL') := by
          ring
      _ = (40 : ℝ) ^ 3 * (cBase d C) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot := by
          rw [← Real.rpow_add hBc_pos, ← Real.rpow_add hBc_pos, ← pow_add, ← pow_add]
  have hpn := init_pn_bound hn hp0 hp12 hnp_ge1 hr_tot_le hedge_lb hv_le
  have hmain : (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
      cFunction d D_V C 10 αL * cFunction d D_V C 10 αT * cFunction d D_V C 10 αL' *
      (|tVertInitWeight n d D_V k p x| *
        Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))) ≤
      B_v ^ (-(D_V : ℝ)) * (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d := by
    calc _ = (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
          (cFunction d D_V C 10 αL * cFunction d D_V C 10 αT * cFunction d D_V C 10 αL') *
          |tVertInitWeight n d D_V k p x| *
          Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) := by ring
      _ ≤ (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
          ((40 : ℝ) ^ 3 * (cBase d C) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) *
          (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card) *
          (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
            (Real.sqrt (n : ℝ)) ^ τ.v) := by
          have hc_nn : 0 ≤ (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
              ((40 : ℝ) ^ 3 * (cBase d C) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) := by positivity
          have h1 : (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
              (cFunction d D_V C 10 αL * cFunction d D_V C 10 αT * cFunction d D_V C 10 αL') ≤
              (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
                ((40 : ℝ) ^ 3 * (cBase d C) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) :=
            mul_le_mul_of_nonneg_left hc_prod (by positivity)
          have h2 := mul_le_mul h1 hw_tot (abs_nonneg _) hc_nn
          exact mul_le_mul h2 htr_le (Real.sqrt_nonneg _) (by positivity)
      _ = (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
          ((40 : ℝ) ^ 3 * (cBase d C) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) *
          (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
          (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
            ((Real.sqrt (p / (1 - p))) ^ τ.E.card * (Real.sqrt (n : ℝ)) ^ τ.v)) := by ring
      _ ≤ (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
          ((40 : ℝ) ^ 3 * (cBase d C) ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) *
          (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
          (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
            ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * p)) ^ r_tot *
              (2 * (n : ℝ)) ^ (4 * d))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpn (by positivity)) (by positivity)
      _ ≤ B_v ^ (-(D_V : ℝ)) * (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d :=
          init_scalar_assemble hn hd hDV hp0 hk hMm_ge1 hBc_ge1 hBv_ge1 hE_lb hE_nn h8_sqrt hdecay
  rw [← div_eq_inv_mul, le_div_iff₀' hden_pos]
  exact hmain

/-! ### Orbit-Triple Collapse & High-Probability Bounds for `sparseAugTVertInit` and
`augTruncErrorVerts` -/

/-- **General orbit-triple Frobenius bound for properly-composable `(left, middle, left)` sums**:
for any `Equiv.Perm (Fin n)`-invariant set `S` of sparse properly-composable triples and invariant
weight `W`, if every `x ∈ S` satisfies the normalized single-triple Frobenius bound with target
`B ≥ 0`, then `√𝔼[tr(M Mᵀ)] ≤ B`. -/
theorem propCompTriple_frob_bound {n d D_V C : ℕ} {p B : ℝ}
    (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hB : 0 ≤ B)
    (S : Finset ((AugRibbon n × AugRibbon n) × AugRibbon n))
    (W : ((AugRibbon n × AugRibbon n) × AugRibbon n) → ℝ)
    (hS_sub : ∀ x ∈ S,
      x.1.1 ∈ augLeftSet n d D_V ∧ x.1.2 ∈ augMiddleSet n d D_V (D_V ^ 2) ∧
      x.2 ∈ augLeftSet n d D_V ∧
      IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon)
    (hS_perm : ∀ σ x, tripleMapPerm σ x ∈ S ↔ x ∈ S)
    (hW_perm : ∀ σ x, W (tripleMapPerm σ x) = W x)
    (hsingle : ∀ x ∈ S,
      |W x| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((AugShape.ofRibbon (tVertInitComp x)).subGraphMatrix n d p ω *
          ((AugShape.ofRibbon (tVertInitComp x)).subGraphMatrix n d p ω)ᵀ)) ≤
      ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
        cFunction d D_V C 10 (AugShape.ofRibbon x.1.1) *
        cFunction d D_V C 10 (AugShape.ofRibbon x.1.2) *
        cFunction d D_V C 10 (AugShape.ofRibbon x.2))⁻¹ * B) :
    Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace ((∑ x ∈ S, W x • (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω *
          (x.2.subMatrix d p ω)ᵀ)) *
        (∑ x ∈ S, W x • (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω *
          (x.2.subMatrix d p ω)ᵀ))ᵀ)) ≤ B := by
  classical
  have hp1 : p < 1 := by linarith
  let orbOf : (AugRibbon n × AugRibbon n) × AugRibbon n →
      (Finset (AugRibbon n) × Finset (AugRibbon n)) × Finset (AugRibbon n) := fun x ↦
    (((AugShape.ofRibbon x.1.1).ribbons n, (AugShape.ofRibbon x.1.2).ribbons n),
      (AugShape.ofRibbon x.2).ribbons n)
  have horbOf_perm : ∀ σ x, orbOf (tripleMapPerm σ x) = orbOf x := fun σ x ↦ by
    simp only [orbOf, tripleMapPerm_eq, Prod.mk.injEq]
    exact ⟨⟨((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩).symm,
      ((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩).symm⟩,
      ((AugShape.ofRibbon_ribbons_eq_iff _ _).mpr ⟨σ, rfl⟩).symm⟩
  let factorOrbs := S.image orbOf
  let permOrbOf : (AugRibbon n × AugRibbon n) × AugRibbon n →
      Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) := fun x ↦
    Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ tripleMapPerm σ x
  let permOrbs : ((Finset (AugRibbon n) × Finset (AugRibbon n)) × Finset (AugRibbon n)) →
      Finset (Finset ((AugRibbon n × AugRibbon n) × AugRibbon n)) := fun O ↦
    (S.filter (fun x ↦ orbOf x = O)).image permOrbOf
  let items := factorOrbs.sigma permOrbs
  -- Every `z = ⟨O, orb⟩ ∈ items` is nonempty and consists of valid items with `orbOf = O`:
  have horb_props : ∀ z ∈ items,
      z.2.Nonempty ∧ (∀ x ∈ z.2, x ∈ S ∧ orbOf x = z.1) ∧
      (∀ x ∈ z.2, permOrbOf x = z.2) := by
    intro ⟨O, orb⟩ hz
    obtain ⟨_, horb⟩ := Finset.mem_sigma.mp hz
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp horb
    obtain ⟨hx₀v, hx₀O⟩ := Finset.mem_filter.mp hx₀
    refine ⟨⟨x₀, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, tripleMapPerm_one x₀⟩⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨(hS_perm σ x₀).mpr hx₀v, (horbOf_perm σ x₀).trans hx₀O⟩
    · intro x hx
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
      ext y; simp only [permOrbOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, (tripleMapPerm_mul τ σ x₀).symm⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ * σ⁻¹, by rw [tripleMapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
  let rep : {z // z ∈ items} → (AugRibbon n × AugRibbon n) × AugRibbon n := fun z ↦
    Classical.choose (horb_props z.1 z.2).1
  have hrep_mem : ∀ z : {z // z ∈ items}, rep z ∈ z.1.2 := fun z ↦
    Classical.choose_spec (horb_props z.1 z.2).1
  have hrep_valid : ∀ z : {z // z ∈ items}, rep z ∈ S := fun z ↦
    ((horb_props z.1 z.2).2.1 (rep z) (hrep_mem z)).1
  let τOf : {z // z ∈ items} → AugShape := fun z ↦ AugShape.ofRibbon (tVertInitComp (rep z))
  let fibOf : {z // z ∈ items} → Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) := fun z ↦
    z.1.2.filter fun x ↦ tVertInitComp x = tVertInitComp (rep z)
  let wtOf : {z // z ∈ items} → ℝ := fun z ↦
    ((fibOf z).card : ℝ) * W (rep z) / (Fintype.card (τOf z).autGroup : ℝ)
  -- 1. Fiber multiplicity `|(fibOf z)| ≤ |Aut(τOf z)|`:
  have hfib_le_aut : ∀ z : {z // z ∈ items}, (fibOf z).card ≤ Fintype.card (τOf z).autGroup := by
    intro z
    set x₀ := rep z
    set R₀ := tVertInitComp x₀
    have hperm_x : ∀ x ∈ fibOf z, ∃ σ : Equiv.Perm (Fin n), tripleMapPerm σ x₀ = x := fun x hx ↦ by
      have hxorb : x ∈ permOrbOf x₀ := by
        rw [(horb_props z.1 z.2).2.2 x₀ (hrep_mem z)]; exact (Finset.mem_filter.mp hx).1
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hxorb
      exact ⟨σ, hσ⟩
    have haut_x : ∀ (x : _) (hx : x ∈ fibOf z),
        ∃ g : (τOf z).autGroup, ∀ i : Fin (τOf z).v,
          (Classical.choose (hperm_x x hx)) (AugShape.canonEmbed R₀ i) =
            AugShape.canonEmbed R₀ (g.1 i) := fun x hx ↦ by
      set σ := Classical.choose (hperm_x x hx)
      have hσx : tripleMapPerm σ x₀ = x := Classical.choose_spec (hperm_x x hx)
      have hRσ : R₀.mapPerm σ = R₀ := by
        rw [← tVertInitComp_mapPerm, hσx]; exact (Finset.mem_filter.mp hx).2
      have hemb : (τOf z).embed ((AugShape.canonEmbed R₀).trans σ.toEmbedding) =
          (τOf z).embed (AugShape.canonEmbed R₀) :=
        calc (τOf z).embed ((AugShape.canonEmbed R₀).trans σ.toEmbedding)
            = ((AugShape.ofRibbon R₀).embed (AugShape.canonEmbed R₀)).mapPerm σ :=
                (AugShape.embed_mapPerm (AugShape.ofRibbon R₀) (AugShape.canonEmbed R₀) σ).symm
          _ = R₀.mapPerm σ := by rw [AugShape.ofRibbon_embed R₀]
          _ = R₀ := hRσ
          _ = (τOf z).embed (AugShape.canonEmbed R₀) := (AugShape.ofRibbon_embed R₀).symm
      obtain ⟨g, hg⟩ := ((τOf z).embed_eq_embed_iff _ _).mp hemb
      exact ⟨g, fun i ↦ congrArg (fun f : Fin (τOf z).v ↪ Fin n ↦ f i) hg.symm⟩
    let toAut : {x // x ∈ fibOf z} → (τOf z).autGroup := fun ⟨x, hx⟩ ↦
      Classical.choose (haut_x x hx)
    have hinj : Function.Injective toAut := by
      rintro ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ hEq
      apply Subtype.ext; dsimp only
      set σ₁ := Classical.choose (hperm_x x₁ h₁)
      set σ₂ := Classical.choose (hperm_x x₂ h₂)
      have hg₁ := Classical.choose_spec (haut_x x₁ h₁)
      have hg₂ := Classical.choose_spec (haut_x x₂ h₂)
      have hagree : ∀ v ∈ R₀.V, σ₁ v = σ₂ v := fun v hv ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (AugShape.map_univ_canonEmbed R₀ ▸ hv)
        have h1 := hg₁ i; have h2 := hg₂ i
        change σ₁ (AugShape.canonEmbed R₀ i) = AugShape.canonEmbed R₀ ((toAut ⟨x₁, h₁⟩).1 i) at h1
        change σ₂ (AugShape.canonEmbed R₀ i) = AugShape.canonEmbed R₀ ((toAut ⟨x₂, h₂⟩).1 i) at h2
        rw [h1, h2, hEq]
      have h1_eq : tripleMapPerm σ₁ x₀ = x₁ := Classical.choose_spec (hperm_x x₁ h₁)
      have h2_eq : tripleMapPerm σ₂ x₀ = x₂ := Classical.choose_spec (hperm_x x₂ h₂)
      rw [← h1_eq, ← h2_eq]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact augRibbon_mapPerm_congr x₀.1.1 fun v hv ↦
          hagree v (Finset.mem_union_left _ (Finset.mem_union_left _ hv))
      · exact augRibbon_mapPerm_congr x₀.1.2 fun v hv ↦
          hagree v (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
      · exact augRibbon_mapPerm_congr x₀.2 fun v hv ↦
          hagree v (Finset.mem_union_right _ hv)
    have hcard := Fintype.card_le_of_injective toAut hinj
    rwa [Fintype.card_coe] at hcard
  -- 2. Equivariant collapse of the triple sum:
  have hcollapse : ∀ ω : NonDiagEdge n → Bool,
      ∑ x ∈ S, W x • (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) =
        ∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω := fun ω ↦ by
    have hdisj : Set.PairwiseDisjoint
        (items : Set (Σ _ : (Finset (AugRibbon n) × Finset (AugRibbon n)) × Finset (AugRibbon n),
          Finset ((AugRibbon n × AugRibbon n) × AugRibbon n))) (fun z ↦ z.2) := by
      intro z₁ hz₁ z₂ hz₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hOeq : z₁.1 = z₂.1 :=
        ((horb_props z₁ hz₁).2.1 x hx₁).2.symm.trans ((horb_props z₂ hz₂).2.1 x hx₂).2
      have horbEq : z₁.2 = z₂.2 :=
        ((horb_props z₁ hz₁).2.2 x hx₁).symm.trans ((horb_props z₂ hz₂).2.2 x hx₂)
      exact hne (Sigma.ext hOeq (heq_of_eq horbEq))
    have hbiU : S = items.biUnion fun z ↦ z.2 := by
      ext x
      simp only [Finset.mem_biUnion, items, Finset.mem_sigma]
      constructor
      · intro hx
        refine ⟨⟨orbOf x, permOrbOf x⟩, ⟨Finset.mem_image_of_mem _ hx,
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩,
          Finset.mem_image.mpr ⟨1, Finset.mem_univ _, tripleMapPerm_one x⟩⟩
      · rintro ⟨z, hz, hxz⟩
        exact ((horb_props z (Finset.mem_sigma.mpr hz)).2.1 x hxz).1
    rw [hbiU, Finset.sum_biUnion hdisj, ← Finset.sum_attach items]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hsum_comp : ∑ x ∈ z.1.2, W x •
          (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) =
        ∑ x ∈ z.1.2, W (rep z) • (tVertInitComp x).subMatrix d p ω := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxS := hS_sub x ((horb_props z.1 z.2).2.1 x hx).1
      rw [tVertInitComp_subMatrix hxS.1 hxS.2.1 hxS.2.2.2 ω]
      have hxorb : x ∈ permOrbOf (rep z) := by
        rw [(horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)]; exact hx
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hxorb
      rw [hW_perm]
    rw [hsum_comp]
    have hmaps : ∀ x ∈ z.1.2, tVertInitComp x ∈ (τOf z).ribbons n := fun x hx ↦ by
      have hxorb : x ∈ permOrbOf (rep z) := by
        rw [(horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)]; exact hx
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hxorb
      rw [tVertInitComp_mapPerm,
        AugShape.ribbons_eq_perm_orbit (τOf z) (AugShape.canonEmbed (tVertInitComp (rep z))),
        AugShape.ofRibbon_embed]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib_card : ∀ R ∈ (τOf z).ribbons n,
        (z.1.2.filter fun x ↦ tVertInitComp x = R).card = (fibOf z).card := fun R hR ↦ by
      rw [AugShape.ribbons_eq_perm_orbit (τOf z) (AugShape.canonEmbed (tVertInitComp (rep z))),
        AugShape.ofRibbon_embed] at hR
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
      symm
      refine Finset.card_bij (fun x _ ↦ tripleMapPerm σ x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxorb, hxR⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨?_, by rw [tVertInitComp_mapPerm, hxR]⟩
        rw [← (horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)] at hxorb ⊢
        obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hxorb
        exact Finset.mem_image.mpr ⟨σ * τ, Finset.mem_univ _, (tripleMapPerm_mul σ τ _).symm⟩
      · intro x₁ _ x₂ _ hEq
        have := congrArg (tripleMapPerm σ⁻¹) hEq
        simpa [tripleMapPerm_mul, tripleMapPerm_one] using this
      · intro y hy
        obtain ⟨hyorb, hyR⟩ := Finset.mem_filter.mp hy
        refine ⟨tripleMapPerm σ⁻¹ y, Finset.mem_filter.mpr ⟨?_, ?_⟩,
          by simp [tripleMapPerm_mul, tripleMapPerm_one]⟩
        · rw [← (horb_props z.1 z.2).2.2 (rep z) (hrep_mem z)] at hyorb ⊢
          obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hyorb
          exact Finset.mem_image.mpr ⟨σ⁻¹ * τ, Finset.mem_univ _, (tripleMapPerm_mul σ⁻¹ τ _).symm⟩
        · rw [tVertInitComp_mapPerm, hyR, ← AugRibbon.mapPerm_mul, inv_mul_cancel,
            AugRibbon.mapPerm_one]
    have hsum_R : ∑ R ∈ (τOf z).ribbons n,
          ∑ x ∈ z.1.2.filter (fun x ↦ tVertInitComp x = R),
            W (rep z) • (tVertInitComp x).subMatrix d p ω =
        ((fibOf z).card : ℝ) •
          (W (rep z) • ∑ R ∈ (τOf z).ribbons n, R.subMatrix d p ω) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      have hcong : ∀ x ∈ z.1.2.filter (fun x ↦ tVertInitComp x = R),
          W (rep z) • (tVertInitComp x).subMatrix d p ω = W (rep z) • R.subMatrix d p ω :=
        fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [Finset.sum_congr rfl hcong, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        hfib_card R hR]
    rw [hsum_R, (τOf z).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul, smul_smul]
    have haut_pos : (0 : ℝ) < (Fintype.card (τOf z).autGroup : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : (τOf z).autGroup)⟩
    congr 1; dsimp only [wtOf]; exact (div_mul_cancel₀ _ haut_pos.ne').symm
  -- 3. Bound `(permOrbs O).card ≤ d! ^ 2` for every `O ∈ factorOrbs`:
  have hpermOrbs_card : ∀ O ∈ factorOrbs, (permOrbs O).card ≤ d.factorial ^ 2 := by
    intro O hO
    obtain ⟨x_ref, hx_ref, hO_eq⟩ := Finset.mem_image.mp hO
    have hO1_ne : O.1.1.Nonempty :=
      ⟨x_ref.1.1, by rw [← hO_eq]; exact AugShape.mem_ofRibbon_ribbons _⟩
    have hO2_ne : O.1.2.Nonempty :=
      ⟨x_ref.1.2, by rw [← hO_eq]; exact AugShape.mem_ofRibbon_ribbons _⟩
    have hO3_ne : O.2.Nonempty :=
      ⟨x_ref.2, by rw [← hO_eq]; exact AugShape.mem_ofRibbon_ribbons _⟩
    let αL := AugShape.ofRibbon (AugShape.orbitRep O.1.1 hO1_ne)
    let αT := AugShape.ofRibbon (AugShape.orbitRep O.1.2 hO2_ne)
    let αL' := AugShape.ofRibbon (AugShape.orbitRep O.2 hO3_ne)
    have hribbons_eq : αL.ribbons n = O.1.1 ∧ αT.ribbons n = O.1.2 ∧ αL'.ribbons n = O.2 := by
      have h1 : ∀ (R : AugRibbon n) (T : Finset (AugRibbon n)) (hT : T.Nonempty),
          T = (AugShape.ofRibbon R).ribbons n →
          (AugShape.ofRibbon (AugShape.orbitRep T hT)).ribbons n = T := fun R T hT hEq ↦ by
        have hm : AugShape.orbitRep T hT ∈ (AugShape.ofRibbon R).ribbons n :=
          hEq ▸ AugShape.orbitRep_mem hT
        rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R) (AugShape.canonEmbed R),
          AugShape.ofRibbon_embed] at hm
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        exact ((AugShape.ofRibbon_ribbons_eq_iff R _).mpr ⟨σ, hσ⟩).symm.trans hEq.symm
      exact ⟨h1 x_ref.1.1 O.1.1 hO1_ne (congrArg (fun z ↦ z.1.1) hO_eq).symm,
        h1 x_ref.1.2 O.1.2 hO2_ne (congrArg (fun z ↦ z.1.2) hO_eq).symm,
        h1 x_ref.2 O.2 hO3_ne (congrArg Prod.snd hO_eq).symm⟩
    have hcard_bd : αL.V.card = αT.U.card ∧ αT.V.card = αL'.V.card ∧
        αL.V.card ≤ d ∧ αT.V.card ≤ d := by
      have hx_mem : x_ref.1.1 ∈ αL.ribbons n ∧ x_ref.1.2 ∈ αT.ribbons n ∧
          x_ref.2 ∈ αL'.ribbons n :=
        ⟨hribbons_eq.1.symm ▸ hO_eq ▸ AugShape.mem_ofRibbon_ribbons _,
         hribbons_eq.2.1.symm ▸ hO_eq ▸ AugShape.mem_ofRibbon_ribbons _,
         hribbons_eq.2.2.symm ▸ hO_eq ▸ AugShape.mem_ofRibbon_ribbons _⟩
      obtain ⟨φL, _, hφL⟩ := Finset.mem_image.mp hx_mem.1
      obtain ⟨φT, _, hφT⟩ := Finset.mem_image.mp hx_mem.2.1
      obtain ⟨φL', _, hφL'⟩ := Finset.mem_image.mp hx_mem.2.2
      have hx_sub := hS_sub x_ref hx_ref
      have hpc := hx_sub.2.2.2
      have hB1 : αL.V.card = αT.U.card := by
        have hpc1 : x_ref.1.1.B = x_ref.1.2.A := hpc.1
        have := congrArg Finset.card hpc1
        rw [← hφL, ← hφT] at this; simpa using this
      have hB2 : αT.V.card = αL'.V.card := by
        have hpc2 : x_ref.1.2.B = x_ref.2.B := hpc.2.1
        have := congrArg Finset.card hpc2
        rw [← hφT, ← hφL'] at this; simpa using this
      obtain ⟨L₀, hL₀, hLeq⟩ := Finset.mem_image.mp hx_sub.1
      obtain ⟨T₀, hT₀, hUT⟩ := Finset.mem_biUnion.mp hx_sub.2.1
      have h1 : x_ref.1.1.B.card ≤ d := hLeq ▸ (mem_properRibbonsLe.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.2.1
      have h2 : x_ref.1.2.B.card ≤ d := by
        have hsk := (mem_permMiddleOfMidSet_props
          (Finset.mem_filter.mp (Finset.mem_filter.mp hT₀).1).2.2 hUT).2.1
        have hBeq : x_ref.1.2.B = T₀.B := by rw [← hsk]; rfl
        rw [hBeq]
        exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp hT₀).1).1).2.2.1
      rw [← hφL] at h1; rw [← hφT] at h2
      simp only [AugShape.embed_B,
        Finset.card_map] at h1 h2
      exact ⟨hB1, hB2, h1, h2⟩
    -- Build an injective map from `permOrbs O` into `(↥αL.V ≃ ↥αT.U) × (↥αT.V ≃ ↥αL'.V)`:
    have hrep_emb : ∀ orb : {orb // orb ∈ permOrbs O},
        ∃ x ∈ orb.1, ∃ (φL : Fin αL.v ↪ Fin n) (φT : Fin αT.v ↪ Fin n) (φL' : Fin αL'.v ↪ Fin n),
          x ∈ S ∧
          αL.embed φL = x.1.1 ∧ αT.embed φT = x.1.2 ∧ αL'.embed φL' = x.2 := fun orb ↦ by
      have hz : (⟨O, orb.1⟩ : Σ O, Finset _) ∈ items := Finset.mem_sigma.mpr ⟨hO, orb.2⟩
      obtain ⟨x, hx⟩ := (horb_props ⟨O, orb.1⟩ hz).1
      obtain ⟨hxv, hxO⟩ := (horb_props ⟨O, orb.1⟩ hz).2.1 x hx
      have h1 : x.1.1 ∈ αL.ribbons n :=
        hribbons_eq.1.symm ▸ (congrArg (fun z ↦ z.1.1) hxO) ▸ AugShape.mem_ofRibbon_ribbons _
      have h2 : x.1.2 ∈ αT.ribbons n :=
        hribbons_eq.2.1.symm ▸ (congrArg (fun z ↦ z.1.2) hxO) ▸ AugShape.mem_ofRibbon_ribbons _
      have h3 : x.2 ∈ αL'.ribbons n :=
        hribbons_eq.2.2.symm ▸ (congrArg Prod.snd hxO) ▸ AugShape.mem_ofRibbon_ribbons _
      obtain ⟨φL, _, hφL⟩ := Finset.mem_image.mp h1
      obtain ⟨φT, _, hφT⟩ := Finset.mem_image.mp h2
      obtain ⟨φL', _, hφL'⟩ := Finset.mem_image.mp h3
      exact ⟨x, hx, φL, φT, φL', hxv, hφL, hφT, hφL'⟩
    let glueOf : {orb // orb ∈ permOrbs O} → (↥αL.V ≃ ↥αT.U) × (↥αT.V ≃ ↥αL'.V) := fun orb ↦
      let hspec := Classical.choose_spec (hrep_emb orb)
      let φL := Classical.choose hspec.2
      let φT := Classical.choose (Classical.choose_spec hspec.2)
      let φL' := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec.2))
      let hprops := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec.2))
      let hpc := (hS_sub _ hprops.1).2.2.2
      have h1 : αL.V.map φL = αT.U.map φT :=
        (congrArg AugRibbon.B hprops.2.1).trans
          (hpc.1.trans (congrArg AugRibbon.A hprops.2.2.1).symm)
      have h2 : αT.V.map φT = αL'.V.map φL' :=
        (congrArg AugRibbon.B hprops.2.2.1).trans
          (hpc.2.1.trans (congrArg AugRibbon.B hprops.2.2.2).symm)
      let e1 : ↥αL.V ≃ ↥αT.U :=
        (Equiv.ofBijective (fun a : ↥αL.V ↦
            (⟨φL a.1, h1 ▸ Finset.mem_map_of_mem φL a.2⟩ : ↥(αT.U.map φT)))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ Subtype.ext (φL.injective (congrArg Subtype.val h)), by
              rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map, hcard_bd.1]⟩)).trans
        (Equiv.ofBijective (fun b : ↥αT.U ↦
            (⟨φT b.1, Finset.mem_map_of_mem φT b.2⟩ : ↥(αT.U.map φT)))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ Subtype.ext (φT.injective (congrArg Subtype.val h)), by
              rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map]⟩)).symm
      let e2 : ↥αT.V ≃ ↥αL'.V :=
        (Equiv.ofBijective (fun a : ↥αT.V ↦
            (⟨φT a.1, h2 ▸ Finset.mem_map_of_mem φT a.2⟩ : ↥(αL'.V.map φL')))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ Subtype.ext (φT.injective (congrArg Subtype.val h)), by
              rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map, hcard_bd.2.1]⟩)).trans
        (Equiv.ofBijective (fun b : ↥αL'.V ↦
            (⟨φL' b.1, Finset.mem_map_of_mem φL' b.2⟩ : ↥(αL'.V.map φL')))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ Subtype.ext (φL'.injective (congrArg Subtype.val h)), by
              rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map]⟩)).symm
      (e1, e2)
    have hglue_inj : Function.Injective glueOf := by
      intro o₁ o₂ hEq
      have hspec₁ := Classical.choose_spec (hrep_emb o₁)
      have hspec₂ := Classical.choose_spec (hrep_emb o₂)
      set x₁ := Classical.choose (hrep_emb o₁)
      set x₂ := Classical.choose (hrep_emb o₂)
      set φL₁ := Classical.choose hspec₁.2
      set φT₁ := Classical.choose (Classical.choose_spec hspec₁.2)
      set φL'₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec₁.2))
      set φL₂ := Classical.choose hspec₂.2
      set φT₂ := Classical.choose (Classical.choose_spec hspec₂.2)
      set φL'₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec hspec₂.2))
      have hp₁ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec₁.2))
      have hp₂ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hspec₂.2))
      have hglue1 : ∀ (a : ↥αL.V) (b : ↥αT.U), φL₁ a.1 = φT₁ b.1 → φL₂ a.1 = φT₂ b.1 := by
        intro a b hab
        have h1 : (glueOf o₁).1 a = b := by
          dsimp only [glueOf]
          rw [Equiv.trans_apply, Equiv.symm_apply_eq]
          exact Subtype.ext hab
        have h2 : (glueOf o₂).1 a = b := by rw [← hEq]; exact h1
        dsimp only [glueOf] at h2
        rw [Equiv.trans_apply, Equiv.symm_apply_eq] at h2
        exact congrArg Subtype.val h2
      have hglue2 : ∀ (a : ↥αT.V) (b : ↥αL'.V), φT₁ a.1 = φL'₁ b.1 → φT₂ a.1 = φL'₂ b.1 := by
        intro a b hab
        have h1 : (glueOf o₁).2 a = b := by
          dsimp only [glueOf]
          rw [Equiv.trans_apply, Equiv.symm_apply_eq]
          exact Subtype.ext hab
        have h2 : (glueOf o₂).2 a = b := by rw [← hEq]; exact h1
        dsimp only [glueOf] at h2
        rw [Equiv.trans_apply, Equiv.symm_apply_eq] at h2
        exact congrArg Subtype.val h2
      -- Construct piecewise map `S₁ → S₂` and its inverse `S₂ → S₁`:
      let S₁ := x₁.1.1.V ∪ x₁.1.2.V ∪ x₁.2.V
      let S₂ := x₂.1.1.V ∪ x₂.1.2.V ∪ x₂.2.V
      have hV1 : x₁.1.1.V = Finset.univ.map φL₁ ∧ x₁.1.2.V = Finset.univ.map φT₁ ∧
          x₁.2.V = Finset.univ.map φL'₁ :=
        ⟨by rw [← hp₁.2.1]; rfl, by rw [← hp₁.2.2.1]; rfl, by rw [← hp₁.2.2.2]; rfl⟩
      have hV2 : x₂.1.1.V = Finset.univ.map φL₂ ∧ x₂.1.2.V = Finset.univ.map φT₂ ∧
          x₂.2.V = Finset.univ.map φL'₂ :=
        ⟨by rw [← hp₂.2.1]; rfl, by rw [← hp₂.2.2.1]; rfl, by rw [← hp₂.2.2.2]; rfl⟩
      have hpc1_1 : x₁.1.1.B = x₁.1.2.A := (hS_sub _ hp₁.1).2.2.2.1
      have hpc1_2 : x₁.1.2.B = x₁.2.B := (hS_sub _ hp₁.1).2.2.2.2.1
      have hpc₁ := (properlyComposable_triple_iff x₁.1.1.toRibbon x₁.1.2.toRibbon x₁.2.toRibbon
        (hS_sub _ hp₁.1).2.2.2.1 (hS_sub _ hp₁.1).2.2.2.2.1).mpr (hS_sub _ hp₁.1).2.2.2.2.2
      have hpc₂ := (properlyComposable_triple_iff x₂.1.1.toRibbon x₂.1.2.toRibbon x₂.2.toRibbon
        (hS_sub _ hp₂.1).2.2.2.1 (hS_sub _ hp₂.1).2.2.2.2.1).mpr (hS_sub _ hp₂.1).2.2.2.2.2
      have hV_LT₁ : x₁.1.1.V ∩ x₁.1.2.V = x₁.1.1.B := hpc₁.1.2
      have hB'₁ : (x₁.1.1.V ∪ x₁.1.2.V) ∩ x₁.2.V = x₁.2.B := by
        have h := hpc₁.2.2
        simpa [hpc1_2] using h
      have hfwd_build : ∀ (w : Fin n), w ∈ S₁ →
          ∃ y ∈ S₂,
            (∀ a, φL₁ a = w → φL₂ a = y) ∧
            (∀ b, φT₁ b = w → φT₂ b = y) ∧
            (∀ c, φL'₁ c = w → φL'₂ c = y) := by
        intro w hw
        have hLT : ∀ a b, φL₁ a = φT₁ b → φL₂ a = φT₂ b := fun a b hab ↦ by
          have hwI : φL₁ a ∈ x₁.1.1.V ∩ x₁.1.2.V := Finset.mem_inter.mpr
            ⟨hV1.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _),
             hab ▸ hV1.2.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
          rw [hV_LT₁] at hwI
          have haV : a ∈ αL.V := by
            rw [← hp₁.2.1] at hwI; obtain ⟨a', ha', hEq'⟩ := Finset.mem_map.mp hwI
            exact φL₁.injective hEq' ▸ ha'
          have hbU : b ∈ αT.U := by
            rw [hpc1_1, ← hp₁.2.2.1, hab] at hwI
            obtain ⟨b', hb', hEq'⟩ := Finset.mem_map.mp hwI
            exact φT₁.injective hEq' ▸ hb'
          exact hglue1 ⟨a, haV⟩ ⟨b, hbU⟩ hab
        have hTL' : ∀ b c, φT₁ b = φL'₁ c → φT₂ b = φL'₂ c := fun b c hbc ↦ by
          have hwI : φT₁ b ∈ (x₁.1.1.V ∪ x₁.1.2.V) ∩ x₁.2.V := Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ (hV1.2.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)),
             hbc ▸ hV1.2.2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
          rw [hB'₁] at hwI
          have hcV : c ∈ αL'.V := by
            rw [← hp₁.2.2.2, hbc] at hwI; obtain ⟨c', hc', hEq'⟩ := Finset.mem_map.mp hwI
            exact φL'₁.injective hEq' ▸ hc'
          have hbV : b ∈ αT.V := by
            rw [← hpc1_2, ← hp₁.2.2.1] at hwI
            obtain ⟨b', hb', hEq'⟩ := Finset.mem_map.mp hwI
            exact φT₁.injective hEq' ▸ hb'
          exact hglue2 ⟨b, hbV⟩ ⟨c, hcV⟩ hbc
        have hLL' : ∀ a c, φL₁ a = φL'₁ c → φL₂ a = φL'₂ c := fun a c hac ↦ by
          have hwI : φL₁ a ∈ (x₁.1.1.V ∪ x₁.1.2.V) ∩ x₁.2.V := Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ (hV1.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)),
             hac ▸ hV1.2.2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
          rw [hB'₁, ← hpc1_2] at hwI
          have hwT : φL₁ a ∈ x₁.1.2.V := x₁.1.2.hB hwI
          obtain ⟨b, _, hba⟩ := Finset.mem_map.mp (hV1.2.1 ▸ hwT)
          exact (hLT a b hba.symm).trans (hTL' b c (hba.trans hac))
        rcases Finset.mem_union.mp hw with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨a₀, _, rfl⟩ := Finset.mem_map.mp (hV1.1 ▸ h1)
            exact ⟨φL₂ a₀, Finset.mem_union_left _ (Finset.mem_union_left _
                (hV2.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _))),
              fun a ha ↦ by rw [φL₁.injective ha], fun b hb ↦ (hLT a₀ b hb.symm).symm,
              fun c hc ↦ (hLL' a₀ c hc.symm).symm⟩
          · obtain ⟨b₀, _, rfl⟩ := Finset.mem_map.mp (hV1.2.1 ▸ h2)
            exact ⟨φT₂ b₀, Finset.mem_union_left _ (Finset.mem_union_right _
                (hV2.2.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _))),
              fun a ha ↦ hLT a b₀ ha, fun b hb ↦ by rw [φT₁.injective hb],
              fun c hc ↦ (hTL' b₀ c hc.symm).symm⟩
        · obtain ⟨c₀, _, rfl⟩ := Finset.mem_map.mp (hV1.2.2 ▸ h3)
          exact ⟨φL'₂ c₀, Finset.mem_union_right _
              (hV2.2.2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)),
            fun a ha ↦ hLL' a c₀ ha, fun b hb ↦ hTL' b c₀ hb,
            fun c hc ↦ by rw [φL'₁.injective hc]⟩
      let f : ↥S₁ → ↥S₂ := fun ⟨w, hw⟩ ↦ ⟨Classical.choose (hfwd_build w hw),
        (Classical.choose_spec (hfwd_build w hw)).1⟩
      have hmemL : ∀ a, φL₁ a ∈ S₁ := fun a ↦
        Finset.mem_union_left _ (Finset.mem_union_left _
          (hV1.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)))
      have hmemT : ∀ b, φT₁ b ∈ S₁ := fun b ↦
        Finset.mem_union_left _ (Finset.mem_union_right _
          (hV1.2.1 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)))
      have hmemL' : ∀ c, φL'₁ c ∈ S₁ := fun c ↦
        Finset.mem_union_right _ (hV1.2.2 ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _))
      have hfL : ∀ a, (f ⟨φL₁ a, hmemL a⟩).1 = φL₂ a := fun a ↦
        ((Classical.choose_spec (hfwd_build (φL₁ a) (hmemL a))).2.1 a rfl).symm
      have hfT : ∀ b, (f ⟨φT₁ b, hmemT b⟩).1 = φT₂ b := fun b ↦
        ((Classical.choose_spec (hfwd_build (φT₁ b) (hmemT b))).2.2.1 b rfl).symm
      have hfL' : ∀ c, (f ⟨φL'₁ c, hmemL' c⟩).1 = φL'₂ c := fun c ↦
        ((Classical.choose_spec (hfwd_build (φL'₁ c) (hmemL' c))).2.2.2 c rfl).symm
      -- Show `f` is surjective onto `S₂` and `|S₁| = |S₂|`, hence bijective!
      have hf_surj : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
        rcases Finset.mem_union.mp hy with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp (hV2.1 ▸ h1)
            exact ⟨⟨φL₁ a, hmemL a⟩, Subtype.ext (hfL a)⟩
          · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp (hV2.2.1 ▸ h2)
            exact ⟨⟨φT₁ b, hmemT b⟩, Subtype.ext (hfT b)⟩
        · obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp (hV2.2.2 ▸ h3)
          exact ⟨⟨φL'₁ c, hmemL' c⟩, Subtype.ext (hfL' c)⟩
      have hS_card : Fintype.card ↥S₁ = Fintype.card ↥S₂ := by
        have hx1s := hS_sub _ hp₁.1
        have hx2s := hS_sub _ hp₂.1
        have h1 := (propCompTriple_props hx1s.1 hx1s.2.1 hx1s.2.2.1 hx1s.2.2.2).2.2.2.2.2.2.2.2.1
        have h2 := (propCompTriple_props hx2s.1 hx2s.2.1 hx2s.2.2.1 hx2s.2.2.2).2.2.2.2.2.2.2.2.1
        rw [(ofRibbon_map_fields (tVertInitComp x₁)).1] at h1
        rw [(ofRibbon_map_fields (tVertInitComp x₂)).1] at h2
        have hcard_emb : ∀ (α : AugShape) (φ₁ φ₂ : Fin α.v ↪ Fin n) (R₁ R₂ : AugRibbon n),
            α.embed φ₁ = R₁ → α.embed φ₂ = R₂ → R₁.V.card = R₂.V.card ∧ R₁.B.card = R₂.B.card :=
          fun _ _ _ _ _ h1 h2 ↦ by subst h1; subst h2; simp
        have hV1 := hcard_emb _ _ _ _ _ hp₁.2.1 hp₂.2.1
        have hV2 := hcard_emb _ _ _ _ _ hp₁.2.2.1 hp₂.2.2.1
        have hV3 := hcard_emb _ _ _ _ _ hp₁.2.2.2 hp₂.2.2.2
        simp only [Fintype.card_coe]; change (tVertInitComp x₁).V.card = (tVertInitComp x₂).V.card
        omega
      obtain ⟨σ, hσ⟩ := exists_perm_extending_finset_equiv
        (Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hS_card⟩))
      have hσL : φL₁.trans σ.toEmbedding = φL₂ :=
        Function.Embedding.ext fun a ↦ (hσ (φL₁ a) (hmemL a)).trans (hfL a)
      have hσT : φT₁.trans σ.toEmbedding = φT₂ :=
        Function.Embedding.ext fun b ↦ (hσ (φT₁ b) (hmemT b)).trans (hfT b)
      have hσL' : φL'₁.trans σ.toEmbedding = φL'₂ :=
        Function.Embedding.ext fun c ↦ (hσ (φL'₁ c) (hmemL' c)).trans (hfL' c)
      have hσx : tripleMapPerm σ x₁ = x₂ := by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change x₁.1.1.mapPerm σ = x₂.1.1
          rw [← hp₁.2.1, ← hp₂.2.1, AugShape.embed_mapPerm, hσL]
        · change x₁.1.2.mapPerm σ = x₂.1.2
          rw [← hp₁.2.2.1, ← hp₂.2.2.1, AugShape.embed_mapPerm, hσT]
        · change x₁.2.mapPerm σ = x₂.2
          rw [← hp₁.2.2.2, ← hp₂.2.2.2, AugShape.embed_mapPerm, hσL']
      have hz₁ : (⟨O, o₁.1⟩ : Σ O, Finset _) ∈ items := Finset.mem_sigma.mpr ⟨hO, o₁.2⟩
      have hz₂ : (⟨O, o₂.1⟩ : Σ O, Finset _) ∈ items := Finset.mem_sigma.mpr ⟨hO, o₂.2⟩
      have ho₁ : permOrbOf x₁ = o₁.1 := (horb_props ⟨O, o₁.1⟩ hz₁).2.2 x₁ hspec₁.1
      have ho₂ : permOrbOf x₂ = o₂.1 := (horb_props ⟨O, o₂.1⟩ hz₂).2.2 x₂ hspec₂.1
      apply Subtype.ext
      rw [← ho₁, ← ho₂, ← hσx]
      ext y; simp only [permOrbOf, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, rfl⟩
        exact ⟨τ * σ⁻¹, by rw [tripleMapPerm_mul, mul_assoc, inv_mul_cancel, mul_one]⟩
      · rintro ⟨τ, rfl⟩; exact ⟨τ * σ, (tripleMapPerm_mul τ σ x₁).symm⟩
    calc (permOrbs O).card
        = Fintype.card {orb // orb ∈ permOrbs O} := (Fintype.card_coe _).symm
      _ ≤ Fintype.card ((↥αL.V ≃ ↥αT.U) × (↥αT.V ≃ ↥αL'.V)) :=
          Fintype.card_le_of_injective glueOf hglue_inj
      _ = αL.V.card.factorial * αT.V.card.factorial := by
          rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivOfCardEq
              (by simp [Fintype.card_coe, hcard_bd.1])),
            Fintype.card_equiv (Fintype.equivOfCardEq
              (by simp [Fintype.card_coe, hcard_bd.2.1]))]
          simp [Fintype.card_coe]
      _ ≤ d.factorial * d.factorial :=
          Nat.mul_le_mul (Nat.factorial_le hcard_bd.2.2.1) (Nat.factorial_le hcard_bd.2.2.2)
      _ = d.factorial ^ 2 := (sq _).symm
  -- 4. Sum of inverse weights over `items` is `≤ 1`:
  let cDenom : {z // z ∈ items} → ℝ := fun z ↦
    (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
      cFunction d D_V C 10 (AugShape.ofRibbon (rep z).1.1) *
      cFunction d D_V C 10 (AugShape.ofRibbon (rep z).1.2) *
      cFunction d D_V C 10 (AugShape.ofRibbon (rep z).2)
  have hsum_inv_le : ∑ z ∈ items.attach, (cDenom z)⁻¹ ≤ 1 := by
    let orbs1 := factorOrbs.image fun O ↦ O.1.1
    let orbs2 := factorOrbs.image fun O ↦ O.1.2
    let orbs3 := factorOrbs.image fun O ↦ O.2
    let shpOf : Finset (AugRibbon n) → AugShape := fun S ↦
      if h : S.Nonempty then AugShape.ofRibbon (AugShape.orbitRep S h)
      else ⟨0, 0, ∅, ∅, ∅, 0⟩
    have hperm_of_left : ∀ R ∈ augLeftSet n d D_V, (AugShape.ofRibbon R).IsPermissibleShape d :=
      fun R hR ↦ by
        obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hR
        exact ofRibbon_isPermissibleShape_of_left hL₀
    have hperm_of_mid : ∀ R ∈ augMiddleSet n d D_V (D_V ^ 2),
        (AugShape.ofRibbon R).IsPermissibleShape d := fun R hR ↦ by
      obtain ⟨T₀, hT₀, hUT⟩ := Finset.mem_biUnion.mp hR
      exact ofRibbon_isPermissibleShape_of_middle (Finset.mem_filter.mp hT₀).1 hUT
    have hcoord_sum : ∀ (Sset : Finset (Finset (AugRibbon n))),
        (∀ T ∈ Sset, ∃ R ∈ T, (AugShape.ofRibbon R).ribbons n = T ∧
          (∀ R' ∈ T, (AugShape.ofRibbon R').IsPermissibleShape d) ∧
          (AugShape.ofRibbon R).nonABVerts.card ≤ D_V) →
        ∑ T ∈ Sset, (cFunction d D_V C 10 (shpOf T))⁻¹ ≤ 3 * (d : ℝ) := fun Sset hSset ↦ by
      have hinj : Set.InjOn shpOf (Sset : Set (Finset (AugRibbon n))) := by
        intro S₁ h₁ S₂ h₂ hEq
        obtain ⟨R₁, hR₁, hEq₁, _, _⟩ := hSset S₁ h₁
        obtain ⟨R₂, hR₂, hEq₂, _, _⟩ := hSset S₂ h₂
        have h1 : (shpOf S₁).ribbons n = S₁ := by
          unfold shpOf; rw [dite_eq_left ⟨R₁, hR₁⟩]
          have hm : AugShape.orbitRep S₁ ⟨R₁, hR₁⟩ ∈ (AugShape.ofRibbon R₁).ribbons n :=
            hEq₁.symm ▸ AugShape.orbitRep_mem ⟨R₁, hR₁⟩
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁),
            AugShape.ofRibbon_embed] at hm
          obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
          exact ((AugShape.ofRibbon_ribbons_eq_iff R₁ _).mpr ⟨σ, hσ⟩).symm.trans hEq₁
        have h2 : (shpOf S₂).ribbons n = S₂ := by
          unfold shpOf; rw [dite_eq_left ⟨R₂, hR₂⟩]
          have hm : AugShape.orbitRep S₂ ⟨R₂, hR₂⟩ ∈ (AugShape.ofRibbon R₂).ribbons n :=
            hEq₂.symm ▸ AugShape.orbitRep_mem ⟨R₂, hR₂⟩
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₂) (AugShape.canonEmbed R₂),
            AugShape.ofRibbon_embed] at hm
          obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
          exact ((AugShape.ofRibbon_ribbons_eq_iff R₂ _).mpr ⟨σ, hσ⟩).symm.trans hEq₂
        rw [← h1, ← h2, hEq]
      rw [← Finset.sum_image (f := fun α ↦ (cFunction d D_V C 10 α)⁻¹) hinj]
      refine sum_inv_cFunction_with_trivial_le hd hDV hC (Sset.image shpOf) ?_ ?_ ?_
      · intro α hα
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨R, hR, _, hpermT, _⟩ := hSset S hS
        unfold shpOf; rw [dite_eq_left ⟨R, hR⟩]
        exact hpermT _ (AugShape.orbitRep_mem ⟨R, hR⟩)
      · intro α hα β hβ hiso
        obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hβ
        by_contra hne
        have hneS : S₁ ≠ S₂ := fun h ↦ hne (by rw [h])
        obtain ⟨R₁, hR₁, hEq₁, _, _⟩ := hSset S₁ hS₁
        obtain ⟨R₂, hR₂, hEq₂, _, _⟩ := hSset S₂ hS₂
        have h1 : (shpOf S₁).ribbons n = S₁ := by
          unfold shpOf; rw [dite_eq_left ⟨R₁, hR₁⟩]
          have hm : AugShape.orbitRep S₁ ⟨R₁, hR₁⟩ ∈ (AugShape.ofRibbon R₁).ribbons n :=
            hEq₁.symm ▸ AugShape.orbitRep_mem ⟨R₁, hR₁⟩
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁),
            AugShape.ofRibbon_embed] at hm
          obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
          exact ((AugShape.ofRibbon_ribbons_eq_iff R₁ _).mpr ⟨σ, hσ⟩).symm.trans hEq₁
        have h2 : (shpOf S₂).ribbons n = S₂ := by
          unfold shpOf; rw [dite_eq_left ⟨R₂, hR₂⟩]
          have hm : AugShape.orbitRep S₂ ⟨R₂, hR₂⟩ ∈ (AugShape.ofRibbon R₂).ribbons n :=
            hEq₂.symm ▸ AugShape.orbitRep_mem ⟨R₂, hR₂⟩
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₂) (AugShape.canonEmbed R₂),
            AugShape.ofRibbon_embed] at hm
          obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
          exact ((AugShape.ofRibbon_ribbons_eq_iff R₂ _).mpr ⟨σ, hσ⟩).symm.trans hEq₂
        unfold shpOf at hiso h1 h2
        rw [dite_eq_left ⟨R₁, hR₁⟩] at hiso h1
        rw [dite_eq_left ⟨R₂, hR₂⟩] at hiso h2
        exact ofRibbon_noniso_of_orbit_ne (by rw [h1, h2]; exact hneS) hiso
      · intro α hα
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨R, hR, hEqR, _, hVR⟩ := hSset S hS
        unfold shpOf; rw [dite_eq_left ⟨R, hR⟩]
        have hm : AugShape.orbitRep S ⟨R, hR⟩ ∈ (AugShape.ofRibbon R).ribbons n :=
          hEqR.symm ▸ AugShape.orbitRep_mem ⟨R, hR⟩
        rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R) (AugShape.canonEmbed R),
          AugShape.ofRibbon_embed] at hm
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        rw [ofRibbon_nonABVerts_card, ← hσ, AugRibbon.mapPerm_nonABVerts, Finset.card_map,
          ← ofRibbon_nonABVerts_card]
        exact hVR
    have hc_eq_iso : ∀ {R₁ R₂ : AugRibbon n},
        (AugShape.ofRibbon R₁).IsPermissibleShape d →
        (AugShape.ofRibbon R₂).IsPermissibleShape d →
        (AugShape.ofRibbon R₁).ribbons n = (AugShape.ofRibbon R₂).ribbons n →
        cFunction d D_V C 10 (AugShape.ofRibbon R₁) =
          cFunction d D_V C 10 (AugShape.ofRibbon R₂) := fun {R₁ R₂} hp₁ hp₂ hEq ↦ by
      obtain ⟨σ, hσ⟩ := (AugShape.ofRibbon_ribbons_eq_iff R₁ R₂).mp hEq
      have hnab : (AugShape.ofRibbon R₁).nonABVerts.card =
          (AugShape.ofRibbon R₂).nonABVerts.card := by
        rw [ofRibbon_nonABVerts_card, ofRibbon_nonABVerts_card, ← hσ,
          AugRibbon.mapPerm_nonABVerts, Finset.card_map]
      have hnae : (AugShape.ofRibbon R₁).nonABEdges.card =
          (AugShape.ofRibbon R₂).nonABEdges.card := by
        rw [ofRibbon_nonABEdges_card, ofRibbon_nonABEdges_card, ← hσ,
          AugRibbon.mapPerm_nonABEdges, Finset.card_map]
      have hwx : (AugShape.ofRibbon R₁).vertexExcess = (AugShape.ofRibbon R₂).vertexExcess := by
        rw [ofRibbon_vertexExcess, ofRibbon_vertexExcess, ← hσ]
        simp
      have hdisc : (AugShape.ofRibbon R₁).disconnComps.card =
          (AugShape.ofRibbon R₂).disconnComps.card := by
        have hQcard : ∀ (R : AugRibbon n), (AugShape.ofRibbon R).IsPermissibleShape d →
            (AugShape.ofRibbon R).disconnComps.card = R.Q_quasi.card := fun R hp ↦ by
          have h1 : (AugShape.ofRibbon R).Q_quasi.card =
              (AugShape.ofRibbon R).disconnComps.card := by
            have hQ := hp.2.2.2.2.2.2
            rw [hQ, Multiset.card_map]; rfl
          have h2 : R.Q_quasi.card = (AugShape.ofRibbon R).Q_quasi.card := by
            have hQeq := congrArg Multiset.card (ofRibbon_map_fields R).2.2.2.2.2
            rw [Multiset.card_map] at hQeq
            exact hQeq.symm
          omega
        rw [hQcard R₁ hp₁, hQcard R₂ hp₂, ← hσ]
        simp
      simp only [cFunction_eq]; rw [hnab, hnae, hwx, hdisc]
    have hsum1 : ∑ T ∈ orbs1, (cFunction d D_V C 10 (shpOf T))⁻¹ ≤ 3 * (d : ℝ) :=
      hcoord_sum orbs1 fun T hT ↦ by
        obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
        have hLm := (hS_sub x hx).1
        refine ⟨x.1.1, AugShape.mem_ofRibbon_ribbons _, rfl, fun R' hR' ↦ ?_, ?_⟩
        · dsimp only [orbOf] at hR'
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon x.1.1) (AugShape.canonEmbed x.1.1),
            AugShape.ofRibbon_embed] at hR'
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR'
          exact hperm_of_left _ ((mem_augLeftSet_mapPerm σ _).mpr hLm)
        · rw [ofRibbon_nonABVerts_card]
          exact (Finset.card_le_card Finset.sdiff_subset).trans (augLeftSet_valid hLm).2.1
    have hsum2 : ∑ T ∈ orbs2, (cFunction d D_V C 10 (shpOf T))⁻¹ ≤ 3 * (d : ℝ) :=
      hcoord_sum orbs2 fun T hT ↦ by
        obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
        have hTm := (hS_sub x hx).2.1
        refine ⟨x.1.2, AugShape.mem_ofRibbon_ribbons _, rfl, fun R' hR' ↦ ?_, ?_⟩
        · dsimp only [orbOf] at hR'
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon x.1.2) (AugShape.canonEmbed x.1.2),
            AugShape.ofRibbon_embed] at hR'
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR'
          exact hperm_of_mid _ ((mem_augMiddleSet_mapPerm σ _).mpr hTm)
        · rw [ofRibbon_nonABVerts_card]
          exact (Finset.card_le_card Finset.sdiff_subset).trans (augMiddleSet_valid hTm).2.1
    have hsum3 : ∑ T ∈ orbs3, (cFunction d D_V C 10 (shpOf T))⁻¹ ≤ 3 * (d : ℝ) :=
      hcoord_sum orbs3 fun T hT ↦ by
        obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hT
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
        have hL'm := (hS_sub x hx).2.2.1
        refine ⟨x.2, AugShape.mem_ofRibbon_ribbons _, rfl, fun R' hR' ↦ ?_, ?_⟩
        · dsimp only [orbOf] at hR'
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon x.2) (AugShape.canonEmbed x.2),
            AugShape.ofRibbon_embed] at hR'
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR'
          exact hperm_of_left _ ((mem_augLeftSet_mapPerm σ _).mpr hL'm)
        · rw [ofRibbon_nonABVerts_card]
          exact (Finset.card_le_card Finset.sdiff_subset).trans (augLeftSet_valid hL'm).2.1
    have hden_O : ∀ z : {z // z ∈ items},
        (cDenom z)⁻¹ =
          ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2))⁻¹ *
            ((cFunction d D_V C 10 (shpOf z.1.1.1.1))⁻¹ *
             (cFunction d D_V C 10 (shpOf z.1.1.1.2))⁻¹ *
             (cFunction d D_V C 10 (shpOf z.1.1.2))⁻¹) := fun z ↦ by
      have hxO := ((horb_props z.1 z.2).2.1 (rep z) (hrep_mem z)).2
      have hxz := hS_sub (rep z) (hrep_valid z)
      have hxO1 : (AugShape.ofRibbon (rep z).1.1).ribbons n = z.1.1.1.1 :=
        congrArg (fun u : (Finset (AugRibbon n) × Finset (AugRibbon n)) × Finset (AugRibbon n) ↦
          u.1.1) hxO
      have hxO2 : (AugShape.ofRibbon (rep z).1.2).ribbons n = z.1.1.1.2 :=
        congrArg (fun u : (Finset (AugRibbon n) × Finset (AugRibbon n)) × Finset (AugRibbon n) ↦
          u.1.2) hxO
      have hxO3 : (AugShape.ofRibbon (rep z).2).ribbons n = z.1.1.2 := congrArg Prod.snd hxO
      have hne1 : z.1.1.1.1.Nonempty := ⟨(rep z).1.1, hxO1 ▸ AugShape.mem_ofRibbon_ribbons _⟩
      have hne2 : z.1.1.1.2.Nonempty := ⟨(rep z).1.2, hxO2 ▸ AugShape.mem_ofRibbon_ribbons _⟩
      have hne3 : z.1.1.2.Nonempty := ⟨(rep z).2, hxO3 ▸ AugShape.mem_ofRibbon_ribbons _⟩
      have heq_s : ∀ (R : AugRibbon n) (S : Finset (AugRibbon n)) (hS : S.Nonempty),
          (AugShape.ofRibbon R).ribbons n = S →
          (AugShape.ofRibbon R).IsPermissibleShape d →
          (AugShape.ofRibbon (AugShape.orbitRep S hS)).IsPermissibleShape d →
          cFunction d D_V C 10 (AugShape.ofRibbon R) = cFunction d D_V C 10 (shpOf S) := by
        intro R S hS hEq hpR hpO
        unfold shpOf; rw [dite_eq_left hS]
        refine hc_eq_iso hpR hpO ?_
        have hm : AugShape.orbitRep S hS ∈ (AugShape.ofRibbon R).ribbons n :=
          hEq.symm ▸ AugShape.orbitRep_mem hS
        rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R) (AugShape.canonEmbed R),
          AugShape.ofRibbon_embed] at hm
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        exact (AugShape.ofRibbon_ribbons_eq_iff R _).mpr ⟨σ, hσ⟩
      have hpo1 : (AugShape.ofRibbon (AugShape.orbitRep z.1.1.1.1 hne1)).IsPermissibleShape d := by
        have hm : AugShape.orbitRep z.1.1.1.1 hne1 ∈ (AugShape.ofRibbon (rep z).1.1).ribbons n :=
          hxO1.symm ▸ AugShape.orbitRep_mem hne1
        rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon (rep z).1.1)
          (AugShape.canonEmbed _), AugShape.ofRibbon_embed] at hm
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        rw [← hσ]; exact hperm_of_left _ ((mem_augLeftSet_mapPerm σ _).mpr hxz.1)
      have hpo2 : (AugShape.ofRibbon (AugShape.orbitRep z.1.1.1.2 hne2)).IsPermissibleShape d := by
        have hm : AugShape.orbitRep z.1.1.1.2 hne2 ∈ (AugShape.ofRibbon (rep z).1.2).ribbons n :=
          hxO2.symm ▸ AugShape.orbitRep_mem hne2
        rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon (rep z).1.2)
          (AugShape.canonEmbed _), AugShape.ofRibbon_embed] at hm
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        rw [← hσ]; exact hperm_of_mid _ ((mem_augMiddleSet_mapPerm σ _).mpr hxz.2.1)
      have hpo3 : (AugShape.ofRibbon (AugShape.orbitRep z.1.1.2 hne3)).IsPermissibleShape d := by
        have hm : AugShape.orbitRep z.1.1.2 hne3 ∈ (AugShape.ofRibbon (rep z).2).ribbons n :=
          hxO3.symm ▸ AugShape.orbitRep_mem hne3
        rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon (rep z).2)
          (AugShape.canonEmbed _), AugShape.ofRibbon_embed] at hm
        obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
        rw [← hσ]; exact hperm_of_left _ ((mem_augLeftSet_mapPerm σ _).mpr hxz.2.2.1)
      dsimp only [cDenom]
      rw [heq_s _ _ hne1 hxO1 (hperm_of_left _ hxz.1) hpo1,
        heq_s _ _ hne2 hxO2 (hperm_of_mid _ hxz.2.1) hpo2,
        heq_s _ _ hne3 hxO3 (hperm_of_left _ hxz.2.2.1) hpo3]
      simp only [_root_.mul_inv_rev]; ring
    have hsum_O : ∑ z ∈ items.attach, (cDenom z)⁻¹ ≤
        ((3 * (d : ℝ)) ^ 3)⁻¹ *
          ∑ O ∈ factorOrbs, (cFunction d D_V C 10 (shpOf O.1.1))⁻¹ *
            (cFunction d D_V C 10 (shpOf O.1.2))⁻¹ * (cFunction d D_V C 10 (shpOf O.2))⁻¹ := by
      have hrew : ∑ z ∈ items.attach, (cDenom z)⁻¹ =
          ∑ z ∈ items, ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2))⁻¹ *
            ((cFunction d D_V C 10 (shpOf z.1.1.1))⁻¹ *
             (cFunction d D_V C 10 (shpOf z.1.1.2))⁻¹ *
             (cFunction d D_V C 10 (shpOf z.1.2))⁻¹) := by
        rw [← Finset.sum_attach items]
        exact Finset.sum_congr rfl fun z _ ↦ hden_O z
      rw [hrew, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_le_sum fun O hO ↦ ?_
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul]
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) ^ 2 := by
        have : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
        positivity
      have hcard_R : ((permOrbs O).card : ℝ) ≤ (d.factorial : ℝ) ^ 2 := by
        exact_mod_cast hpermOrbs_card O hO
      have hc_nn : 0 ≤ (cFunction d D_V C 10 (shpOf O.1.1))⁻¹ *
          (cFunction d D_V C 10 (shpOf O.1.2))⁻¹ * (cFunction d D_V C 10 (shpOf O.2))⁻¹ := by
        have h1 : 0 < cFunction d D_V C 10 (shpOf O.1.1) := cFunction_pos hd hDV (by omega) _
        have h2 : 0 < cFunction d D_V C 10 (shpOf O.1.2) := cFunction_pos hd hDV (by omega) _
        have h3 : 0 < cFunction d D_V C 10 (shpOf O.2) := cFunction_pos hd hDV (by omega) _
        positivity
      calc ((permOrbs O).card : ℝ) *
            (((3 * (d : ℝ)) ^ 3 * (d.factorial : ℝ) ^ 2)⁻¹ *
              ((cFunction d D_V C 10 (shpOf O.1.1))⁻¹ *
               (cFunction d D_V C 10 (shpOf O.1.2))⁻¹ * (cFunction d D_V C 10 (shpOf O.2))⁻¹))
          ≤ ((d.factorial : ℝ) ^ 2) *
            (((3 * (d : ℝ)) ^ 3 * (d.factorial : ℝ) ^ 2)⁻¹ *
              ((cFunction d D_V C 10 (shpOf O.1.1))⁻¹ *
               (cFunction d D_V C 10 (shpOf O.1.2))⁻¹ * (cFunction d D_V C 10 (shpOf O.2))⁻¹)) :=
            mul_le_mul_of_nonneg_right hcard_R (by positivity)
        _ = ((3 * (d : ℝ)) ^ 3)⁻¹ *
              ((cFunction d D_V C 10 (shpOf O.1.1))⁻¹ *
               (cFunction d D_V C 10 (shpOf O.1.2))⁻¹ * (cFunction d D_V C 10 (shpOf O.2))⁻¹) := by
            rw [_root_.mul_inv_rev]; field_simp [hfac_pos.ne']
    have hsub_prod : factorOrbs ⊆ (orbs1 ×ˢ orbs2) ×ˢ orbs3 := fun O hO ↦
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hO, Finset.mem_image_of_mem _ hO⟩,
        Finset.mem_image_of_mem _ hO⟩
    have hprod_eq : ∑ O ∈ (orbs1 ×ˢ orbs2) ×ˢ orbs3,
          (cFunction d D_V C 10 (shpOf O.1.1))⁻¹ * (cFunction d D_V C 10 (shpOf O.1.2))⁻¹ *
            (cFunction d D_V C 10 (shpOf O.2))⁻¹ =
        (∑ S ∈ orbs1, (cFunction d D_V C 10 (shpOf S))⁻¹) *
        (∑ S ∈ orbs2, (cFunction d D_V C 10 (shpOf S))⁻¹) *
        (∑ S ∈ orbs3, (cFunction d D_V C 10 (shpOf S))⁻¹) := by
      have h12 : (∑ S ∈ orbs1, (cFunction d D_V C 10 (shpOf S))⁻¹) *
            (∑ S ∈ orbs2, (cFunction d D_V C 10 (shpOf S))⁻¹) =
          ∑ S₁ ∈ orbs1, ∑ S₂ ∈ orbs2,
            (cFunction d D_V C 10 (shpOf S₁))⁻¹ * (cFunction d D_V C 10 (shpOf S₂))⁻¹ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
      rw [h12, Finset.sum_product, Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S₂ _ ↦ by dsimp only; exact (Finset.mul_sum ..).symm
    have h3d_pos : (0 : ℝ) < (3 * (d : ℝ)) ^ 3 := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      positivity
    calc ∑ z ∈ items.attach, (cDenom z)⁻¹
        ≤ ((3 * (d : ℝ)) ^ 3)⁻¹ * ∑ O ∈ factorOrbs,
            (cFunction d D_V C 10 (shpOf O.1.1))⁻¹ * (cFunction d D_V C 10 (shpOf O.1.2))⁻¹ *
              (cFunction d D_V C 10 (shpOf O.2))⁻¹ := hsum_O
      _ ≤ ((3 * (d : ℝ)) ^ 3)⁻¹ * ∑ O ∈ (orbs1 ×ˢ orbs2) ×ˢ orbs3,
            (cFunction d D_V C 10 (shpOf O.1.1))⁻¹ * (cFunction d D_V C 10 (shpOf O.1.2))⁻¹ *
              (cFunction d D_V C 10 (shpOf O.2))⁻¹ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun O _ _ ↦
              mul_nonneg
                (mul_nonneg (inv_nonneg.mpr (cFunction_pos hd hDV (by omega) _).le)
                  (inv_nonneg.mpr (cFunction_pos hd hDV (by omega) _).le))
                (inv_nonneg.mpr (cFunction_pos hd hDV (by omega) _).le))
            (by positivity)
      _ = ((3 * (d : ℝ)) ^ 3)⁻¹ *
            ((∑ S ∈ orbs1, (cFunction d D_V C 10 (shpOf S))⁻¹) *
             (∑ S ∈ orbs2, (cFunction d D_V C 10 (shpOf S))⁻¹) *
             (∑ S ∈ orbs3, (cFunction d D_V C 10 (shpOf S))⁻¹)) := by rw [hprod_eq]
      _ ≤ ((3 * (d : ℝ)) ^ 3)⁻¹ * ((3 * (d : ℝ)) * (3 * (d : ℝ)) * (3 * (d : ℝ))) := by
          have hnn1 : 0 ≤ ∑ S ∈ orbs1, (cFunction d D_V C 10 (shpOf S))⁻¹ :=
            Finset.sum_nonneg fun S _ ↦ inv_nonneg.mpr (cFunction_pos hd hDV (by omega) _).le
          have hnn2 : 0 ≤ ∑ S ∈ orbs2, (cFunction d D_V C 10 (shpOf S))⁻¹ :=
            Finset.sum_nonneg fun S _ ↦ inv_nonneg.mpr (cFunction_pos hd hDV (by omega) _).le
          have hnn3 : 0 ≤ ∑ S ∈ orbs3, (cFunction d D_V C 10 (shpOf S))⁻¹ :=
            Finset.sum_nonneg fun S _ ↦ inv_nonneg.mpr (cFunction_pos hd hDV (by omega) _).le
          gcongr
      _ = 1 := by field_simp [h3d_pos.ne']
  -- 5. Frobenius trick:
  have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
    (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
    (fun ω ↦ by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
    items.attach (fun z ω ↦ wtOf z • (τOf z).subGraphMatrix n d p ω)
  have hrew : (fun ω ↦ Matrix.trace
        ((∑ x ∈ S, W x • (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω *
            (x.2.subMatrix d p ω)ᵀ)) *
          (∑ x ∈ S, W x • (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω *
            (x.2.subMatrix d p ω)ᵀ))ᵀ)) =
      (fun ω ↦ Matrix.trace ((∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω) *
        (∑ z ∈ items.attach, wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ)) :=
    funext fun ω ↦ by rw [hcollapse ω]
  rw [hrew]
  refine (Real.sqrt_le_sqrt hfrob2).trans ?_
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
  have hterm : ∀ z ∈ items.attach,
      Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((wtOf z • (τOf z).subGraphMatrix n d p ω) *
          (wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ)) ≤ (cDenom z)⁻¹ * B := fun z _ ↦ by
    have htr_smul : ∀ ω, Matrix.trace ((wtOf z • (τOf z).subGraphMatrix n d p ω) *
          (wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ) =
        (wtOf z) ^ 2 * Matrix.trace ((τOf z).subGraphMatrix n d p ω *
          ((τOf z).subGraphMatrix n d p ω)ᵀ) := fun ω ↦ by
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul, sq]
    have havg_smul : Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((wtOf z • (τOf z).subGraphMatrix n d p ω) *
            (wtOf z • (τOf z).subGraphMatrix n d p ω)ᵀ)) =
        (wtOf z) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((τOf z).subGraphMatrix n d p ω *
            ((τOf z).subGraphMatrix n d p ω)ᵀ)) := by
      simp_rw [htr_smul]; unfold Cslib.BitString.bernoulliAverage
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [havg_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hwt_le : |wtOf z| ≤ |W (rep z)| := by
      have haut_pos : (0 : ℝ) < (Fintype.card (τOf z).autGroup : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : (τOf z).autGroup)⟩
      have hratio : ((fibOf z).card : ℝ) / (Fintype.card (τOf z).autGroup : ℝ) ≤ 1 :=
        (div_le_one haut_pos).mpr (by exact_mod_cast hfib_le_aut z)
      dsimp only [wtOf]
      rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg haut_pos.le,
        mul_div_right_comm]
      calc ((fibOf z).card : ℝ) / (Fintype.card (τOf z).autGroup : ℝ) * |W (rep z)|
          ≤ 1 * |W (rep z)| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
        _ = |W (rep z)| := one_mul _
    calc |wtOf z| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace ((τOf z).subGraphMatrix n d p ω *
              ((τOf z).subGraphMatrix n d p ω)ᵀ))
        ≤ |W (rep z)| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace ((τOf z).subGraphMatrix n d p ω *
              ((τOf z).subGraphMatrix n d p ω)ᵀ)) :=
          mul_le_mul_of_nonneg_right hwt_le (Real.sqrt_nonneg _)
      _ ≤ (cDenom z)⁻¹ * B := hsingle (rep z) (hrep_valid z)
  calc ∑ z ∈ items.attach, _
      ≤ ∑ z ∈ items.attach, (cDenom z)⁻¹ * B := Finset.sum_le_sum hterm
    _ = (∑ z ∈ items.attach, (cDenom z)⁻¹) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right hsum_inv_le hB
    _ = B := one_mul _

/-- **High-probability operator-norm bound for `sparseAugTVertInit`**:
with failure probability `< ε`,
`matOpNorm (sparseAugTVertInit n d D_V k p ω) ≤
  (1 / ε) * B_v^{-D_V} * (2^30 * B_v * d^6 * D_V * n^4)^d`. -/
theorem sparseAugTVertInit_bound {n d D_V C : ℕ} {k p ε M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 4 ≤ C)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hBv_ge1 : 1 ≤ B_v)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hdecay : B_v * (M_m ^ 2 * cBase d C * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / ε) * (B_v ^ (-(D_V : ℝ)) *
              (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d) <
            matOpNorm (sparseAugTVertInit n d D_V k p ω)
        then (1 : ℝ) else 0) < ε := by
  classical
  have hp1 : p < 1 := by linarith
  set B_tot : ℝ := B_v ^ (-(D_V : ℝ)) * (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d
  have hB_pos : 0 < B_tot := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : 0 < B_v := by linarith
    positivity
  have htr_le : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace (sparseAugTVertInit n d D_V k p ω *
          (sparseAugTVertInit n d D_V k p ω)ᵀ)) ≤ B_tot :=
    propCompTriple_frob_bound hd hDV hC hp0 hp12 hB_pos.le
      (validTVertInitItems n d D_V) (tVertInitWeight n d D_V k p)
      (fun x hx ↦ by
        obtain ⟨hprod, hpc, _⟩ := Finset.mem_filter.mp hx
        obtain ⟨hLT, hL'f⟩ := Finset.mem_product.mp hprod
        obtain ⟨hLf, hTf⟩ := Finset.mem_product.mp hLT
        exact ⟨(Finset.mem_filter.mp hLf).1, (Finset.mem_filter.mp hTf).1,
          (Finset.mem_filter.mp hL'f).1, hpc⟩)
      mem_validTVertInitItems_mapPerm (fun σ x ↦ tVertInitWeight_mapPerm σ k p x)
      (fun x hx ↦ tVertInit_single_frob hn hd hDV hC hp0 hp12 hnp_ge1 hk hBv_ge1 h8
        hMm_ge1 hMm h8_sqrt hdecay hx)
  have hE_norm : Cslib.BitString.bernoulliAverage p (fun ω ↦
        matOpNorm (sparseAugTVertInit n d D_V k p ω)) ≤ ε * ((1 / ε) * B_tot) := by
    have h1 : Cslib.BitString.bernoulliAverage p (fun ω ↦
          matOpNorm (sparseAugTVertInit n d D_V k p ω)) ≤ B_tot := by
      refine (bernoulliAverage_le_sqrt_sq hp0.le hp1.le fun _ ↦ matOpNorm_nonneg _).trans ?_
      refine (Real.sqrt_le_sqrt
        (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_)).trans htr_le
      simpa using matOpNorm_pow_two_mul_le_trace_pow (sparseAugTVertInit n d D_V k p ω)
        (q := 1) le_rfl
    have h2 : ε * ((1 / ε) * B_tot) = B_tot := by field_simp [hε.ne']
    linarith
  exact bernoulliAverage_markov_lt hp0.le hp1.le
    (fun _ ↦ matOpNorm_nonneg _) (by positivity) hε hE_norm

/-- **Full vertex-truncation error bound (`augTruncErrorVerts`, `psdness.tex` §6.7)**:
with failure probability `< 2 * ε`, every locally `7`-sparse graph `ω` satisfies
`matOpNorm (augTruncErrorVerts n d D_V C k p ω) ≤
  (1 / ε) * B_v^{-D_V} * (2^30 * B_v * d^6 * D_V * n^4)^d +
  B_v^{-D_V} * (64 * d * (D_V + 1)^4 / ε^3) * (2 * B_v * n)^{3 d}`. -/
theorem truncation_error_verts_bound {n d D_V C : ℕ} {k p ε M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hd_le : d ≤ D_V) (hC : 4 ≤ C)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hBv_ge1 : 1 ≤ B_v)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hdecay_L : B_v * (80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)))) ≤ 1)
    (hdecay_C : B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        @ite ℝ (IsLocallySparse D_V 7 ω ∧
            (1 / ε) * (B_v ^ (-(D_V : ℝ)) *
              (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d) +
            B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
              (2 * B_v * (n : ℝ)) ^ (3 * d) <
            matOpNorm (augTruncErrorVerts n d D_V C k p ω))
          (Classical.propDecidable _) (1 : ℝ) 0) < 2 * ε := by
  classical
  have hp1 : p < 1 := by linarith
  have hdecay_init : B_v * (M_m ^ 2 * cBase d C * (3 * (D_V : ℝ)) *
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have hBc_le : cBase d C ≤ cBase d (C + 1) := by
      simp only [cBase_eq]
      have h1 : ((C + 12 : ℕ) : ℝ) ≤ ((C + 1 + 12 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : C + 12 ≤ C + 1 + 12)
      have h2 : ((2 * C * d : ℕ) : ℝ) ≤ ((2 * (C + 1) * d : ℕ) : ℝ) := by
        exact_mod_cast (show 2 * C * d ≤ 2 * (C + 1) * d by nlinarith)
      gcongr
    have h1_le : (1 : ℝ) ≤ 2 ^ 90 * (d : ℝ) ^ 11 := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ 11 := one_le_pow₀ (by exact_mod_cast hd)
      nlinarith
    have hBc_nn : 0 ≤ cBase d C := (le_trans (by norm_num) (cBase_ge_one hd hC))
    calc B_v * (M_m ^ 2 * cBase d C * (3 * (D_V : ℝ)) *
          (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))
        = 1 * (B_v * (M_m ^ 2 * cBase d C * (3 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))) := (one_mul _).symm
      _ ≤ (2 ^ 90 * (d : ℝ) ^ 11) * (B_v * (M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))) := by
          have : 0 ≤ B_v * (M_m ^ 2 * cBase d C * (3 * (D_V : ℝ)) *
              (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by positivity
          gcongr
      _ = B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by ring
      _ ≤ 1 := hdecay_C
  have h1 := sparseAugTVertInit_bound hn hd hDV hC hp0 hp12 hnp_ge1 hk hε hBv_ge1 h8 hMm_ge1
    hMm h8_sqrt hdecay_init
  have h2 := sparseAugTVertSum_bound hn hd hDV hd_le hC hp0 hp12 hnp_ge1 hk hε hε1 hBv_ge1 h8
    hMm_ge1 hMm h8_sqrt hdecay_L hdecay_C
  set T₁ : ℝ := (1 / ε) * (B_v ^ (-(D_V : ℝ)) *
    (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d)
  set T₂ : ℝ := B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
    (2 * B_v * (n : ℝ)) ^ (3 * d)
  have hor : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if IsLocallySparse D_V 7 ω ∧ T₁ + T₂ < matOpNorm (augTruncErrorVerts n d D_V C k p ω)
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if T₁ < matOpNorm (sparseAugTVertInit n d D_V k p ω) then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if T₂ < matOpNorm (sparseAugTVertSum n d D_V C k p ω) then (1 : ℝ) else 0) := by
    rw [← Cslib.BitString.bernoulliAverage_add]
    refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
    by_cases h1lt : T₁ < matOpNorm (sparseAugTVertInit n d D_V k p ω)
    · split_ifs <;> norm_num
    · by_cases h2lt : T₂ < matOpNorm (sparseAugTVertSum n d D_V C k p ω)
      · split_ifs <;> norm_num
      · have hnot : ¬ (IsLocallySparse D_V 7 ω ∧
            T₁ + T₂ < matOpNorm (augTruncErrorVerts n d D_V C k p ω)) := by
          rintro ⟨hsp, hgt⟩
          have htri : matOpNorm (augTruncErrorVerts n d D_V C k p ω) ≤
              matOpNorm (sparseAugTVertInit n d D_V k p ω) +
              matOpNorm (sparseAugTVertSum n d D_V C k p ω) := by
            simp only [augTruncErrorVerts_eq]
            rw [augTVertInit_eq_sparse hd hp0 hp1 hsp, augTVert_sum_eq_sparse hp0 hp1 hsp]
            calc matOpNorm (-sparseAugTVertInit n d D_V k p ω +
                    sparseAugTVertSum n d D_V C k p ω)
                ≤ matOpNorm (-sparseAugTVertInit n d D_V k p ω) +
                  matOpNorm (sparseAugTVertSum n d D_V C k p ω) := matOpNorm_add_le _ _
              _ = matOpNorm (sparseAugTVertInit n d D_V k p ω) +
                  matOpNorm (sparseAugTVertSum n d D_V C k p ω) := by
                  rw [show -sparseAugTVertInit n d D_V k p ω =
                    (-1 : ℝ) • sparseAugTVertInit n d D_V k p ω by simp,
                    matOpNorm_smul, abs_neg, abs_one, one_mul]
          linarith
        rw [ite_eq_right hnot, ite_eq_right h1lt, ite_eq_right h2lt, add_zero]
  have hdec : Cslib.BitString.bernoulliAverage p (fun ω ↦
        @ite ℝ (IsLocallySparse D_V 7 ω ∧
          T₁ + T₂ < matOpNorm (augTruncErrorVerts n d D_V C k p ω))
          (Classical.propDecidable _) 1 0) =
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if IsLocallySparse D_V 7 ω ∧
          T₁ + T₂ < matOpNorm (augTruncErrorVerts n d D_V C k p ω)
        then (1 : ℝ) else 0) := by congr 1; funext ω; simp
  linarith

end Papers.arxiv_2111_09250

