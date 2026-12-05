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

public import Papers.arxiv_2111_09250.DenseLogDVertInit
public import Papers.arxiv_2111_09250.DenseLogDVertStep

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditioned Dense-Regime Vertex-Truncation Bounds (`augTVertInit`, `augTruncErrorVerts`)

Assembles the unconditioned initial vertex-truncation bound (`dense_tVertInit_bound`) via
`dense_propCompTriple_frob_bound`, `proper_composite_frob_sqrt_le`, and `init_pn_bound` at
`r_tot = 0`, and combines it with `dense_augTVert_sum_bound` into `dense_truncation_verts_bound`
for `augTruncErrorVerts n d D_V C k p ω` (no sparsity event or `8 * D_V * √(2 p) ≤ 1` required).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Scalar Assembly & Single-Triple Frobenius Bound for Unconditioned `augTVertInit` -/

private lemma dense_init_scalar_assemble {n d D_V : ℕ} {k p M_m B_v E_sum : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hp0 : 0 < p) (hk : 0 ≤ k)
    (hMm_ge1 : 1 ≤ M_m) (hBv_ge1 : 1 ≤ B_v)
    (hE_lb : (D_V : ℝ) - (d : ℝ) ≤ E_sum) (hE_nn : 0 ≤ E_sum)
    (hdecay : B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    ((d.factorial : ℝ) ^ 2) *
      ((4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E_sum) *
      (M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
      (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
        ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (2 * (n : ℝ)) ^ (4 * d))) ≤
      B_v ^ (-(D_V : ℝ)) *
        (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBv_pos : 0 < B_v := by linarith
  have h1_le_d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1_le_D1 : (1 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_V
  have hBv_cancel : B_v ^ (-E_sum) * B_v ^ E_sum = 1 := by
    rw [← Real.rpow_add hBv_pos, neg_add_cancel, Real.rpow_zero]
  have hBv_ex : B_v ^ (-E_sum) ≤ B_v ^ (-(D_V : ℝ)) * B_v ^ d := by
    rw [← Real.rpow_natCast B_v d, ← Real.rpow_add hBv_pos]
    exact Real.rpow_le_rpow_of_exponent_le hBv_ge1 (by linarith)
  have hM2 : M_m ^ (2 * E_sum) = (M_m ^ 2) ^ E_sum := by
    rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  have hdec_exp : B_v ^ E_sum * M_m ^ (2 * E_sum) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E_sum *
      (3 * (D_V : ℝ)) ^ E_sum * (k / (n : ℝ)) ^ E_sum *
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum ≤ 1 := by
    rw [hM2, ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_one (by positivity) ?_ hE_nn
    calc B_v * M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) * (k / (n : ℝ)) *
            Real.sqrt (2 * (n : ℝ) * p)
        = B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by ring
      _ ≤ 1 := hdecay
  have hfac_d : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  have hsqrt_fac : Real.sqrt (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by
    have hge1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    exact (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩).trans hfac_d
  have hfac_sq : (d.factorial : ℝ) ^ 2 ≤ ((d : ℝ) ^ d) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hfac_d 2
  have hpref : ((d.factorial : ℝ) ^ 2) * (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 *
        Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d) * B_v ^ d ≤
      (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d := by
    have hD_le : (D_V : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hD3 : ((D_V + 1 : ℕ) : ℝ) ^ 3 ≤ (((D_V + 1 : ℕ) : ℝ) ^ 3) ^ d :=
      le_self_pow₀ (one_le_pow₀ h1_le_D1) (by omega)
    have h3DV : (3 * (D_V : ℝ)) ^ d ≤ (3 * ((D_V + 1 : ℕ) : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    have h2_pow : (64 : ℝ) * (3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d) ≤ ((2 : ℝ) ^ 30) ^ d := by
      have h3le : (3 : ℝ) ^ d ≤ (2 : ℝ) ^ (2 * d) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
      calc (64 : ℝ) * (3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d)
          ≤ (2 : ℝ) ^ 6 * (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (4 * d) := by
            have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
            rw [h64]; gcongr
        _ = (2 : ℝ) ^ (6 + 6 * d) := by
            rw [← pow_add, ← pow_add, show 6 + 2 * d + 4 * d = 6 + 6 * d by omega]
        _ ≤ (2 : ℝ) ^ (30 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ 30) ^ d := by rw [pow_mul]
    have hd_pow : ((d : ℝ) ^ d) ^ 2 * (d : ℝ) ^ d ≤ ((d : ℝ) ^ 6) ^ d := by
      have hre : ((d : ℝ) ^ d) ^ 2 * (d : ℝ) ^ d = (d : ℝ) ^ (3 * d) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hre, ← pow_mul]
      exact pow_le_pow_right₀ h1_le_d (by omega)
    have hD4_eq : (((D_V + 1 : ℕ) : ℝ) ^ 3) ^ d * ((D_V + 1 : ℕ) : ℝ) ^ d =
        (((D_V + 1 : ℕ) : ℝ) ^ 4) ^ d := by
      rw [← mul_pow]; congr 1
    have h4_eq : (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 = 64 * ((D_V + 1 : ℕ) : ℝ) ^ 3 := by ring
    calc ((d.factorial : ℝ) ^ 2) * (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 *
            Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d) * B_v ^ d
        ≤ ((d : ℝ) ^ d) ^ 2 * (64 * (((D_V + 1 : ℕ) : ℝ) ^ 3) ^ d) * (d : ℝ) ^ d *
            (3 * ((D_V + 1 : ℕ) : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d) * B_v ^ d := by
          rw [h4_eq]; gcongr
      _ = ((64 : ℝ) * (3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d)) *
            (((d : ℝ) ^ d) ^ 2 * (d : ℝ) ^ d) *
            ((((D_V + 1 : ℕ) : ℝ) ^ 3) ^ d * ((D_V + 1 : ℕ) : ℝ) ^ d) *
            (B_v ^ d * ((n : ℝ) ^ 4) ^ d) := by
          rw [mul_pow, mul_pow, show (n : ℝ) ^ (4 * d) = ((n : ℝ) ^ 4) ^ d by rw [pow_mul]]; ring
      _ ≤ ((2 : ℝ) ^ 30) ^ d * ((d : ℝ) ^ 6) ^ d * (((D_V + 1 : ℕ) : ℝ) ^ 4) ^ d *
            (B_v ^ d * ((n : ℝ) ^ 4) ^ d) := by
          rw [hD4_eq]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul h2_pow hd_pow (by positivity) (by positivity)) (by positivity))
            (by positivity)
      _ = (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d := by
          simp only [mul_pow]; ring
  calc ((d.factorial : ℝ) ^ 2) *
        ((4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E_sum) *
        (M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
        (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
          ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (2 * (n : ℝ)) ^ (4 * d)))
      = (B_v ^ (-E_sum) * B_v ^ E_sum) *
          (((d.factorial : ℝ) ^ 2) * (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 *
            Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d)) *
          (M_m ^ (2 * E_sum) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E_sum * (3 * (D_V : ℝ)) ^ E_sum *
            (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum) := by
        rw [hBv_cancel, one_mul]; ring
    _ = B_v ^ (-E_sum) *
          (((d.factorial : ℝ) ^ 2) * (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 *
            Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d)) *
          (B_v ^ E_sum * M_m ^ (2 * E_sum) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E_sum *
            (3 * (D_V : ℝ)) ^ E_sum * (k / (n : ℝ)) ^ E_sum *
            (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum) := by ring
    _ ≤ (B_v ^ (-(D_V : ℝ)) * B_v ^ d) *
          (((d.factorial : ℝ) ^ 2) * (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 *
            Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d)) *
          1 := by
        have h1 := mul_le_mul_of_nonneg_right hBv_ex (by positivity :
          0 ≤ ((d.factorial : ℝ) ^ 2) * (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 *
            Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d))
        exact mul_le_mul h1 hdec_exp (by positivity) (by positivity)
    _ = B_v ^ (-(D_V : ℝ)) *
          (((d.factorial : ℝ) ^ 2) * (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 *
            Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d) *
            B_v ^ d) := by ring
    _ ≤ B_v ^ (-(D_V : ℝ)) *
          (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d :=
        mul_le_mul_of_nonneg_left hpref (by positivity)

private theorem dense_tVertInit_single_frob {n d D_V : ℕ} {k p M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hBv_ge1 : 1 ≤ B_v)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hdecay : B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1)
    {x : (AugRibbon n × AugRibbon n) × AugRibbon n} (hx : x ∈ fullTVertInitItems n d D_V) :
    |fullTVertInitWeight k p x| * Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace ((AugShape.ofRibbon (tVertInitComp x)).subGraphMatrix n d p ω *
        ((AugShape.ofRibbon (tVertInitComp x)).subGraphMatrix n d p ω)ᵀ)) ≤
      (((d.factorial : ℝ) ^ 2) *
        cDenseWithTriv D_V (AugShape.ofRibbon x.1.1) *
        cDenseWithTriv D_V (AugShape.ofRibbon x.1.2) *
        cDenseWithTriv D_V (AugShape.ofRibbon x.2))⁻¹ *
      (B_v ^ (-(D_V : ℝ)) *
        (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d) := by
  classical
  have hp1 : p < 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hprod, hpc, hcard_gt⟩ := Finset.mem_filter.mp hx
  obtain ⟨hLT, hL'm⟩ := Finset.mem_product.mp hprod
  obtain ⟨hLm, hTm⟩ := Finset.mem_product.mp hLT
  set τ := AugShape.ofRibbon (tVertInitComp x)
  set αL := AugShape.ofRibbon x.1.1
  set αT := AugShape.ofRibbon x.1.2
  set αL' := AugShape.ofRibbon x.2
  set E_sum : ℝ := αL.vertexExcess + αT.vertexExcess + αL'.vertexExcess
  obtain ⟨hτ_nodup, hτ_disjF, hτ_disjQ, hτ_iso, hτ_vle, hτ_Ule, hτ_Vle, hτ_Ecard, hτ_v_eq,
      hE_eq⟩ := propCompTriple_props hLm hTm hL'm hpc
  change τ.U.card ≤ d at hτ_Ule
  change τ.V.card ≤ d at hτ_Vle
  change τ.E.card = x.1.1.E.card + x.1.2.E.card + x.2.E.card at hτ_Ecard
  change τ.v + x.1.1.B.card + x.1.2.B.card = x.1.1.V.card + x.1.2.V.card + x.2.V.card at hτ_v_eq
  have hαL_perm : αL.IsPermissibleShape d := by
    obtain ⟨L₀, hL₀, hEq⟩ := Finset.mem_image.mp hLm
    dsimp only [αL]; rw [← hEq]; exact ofRibbon_isPermissibleShape_of_left hL₀
  have hαT_perm : αT.IsPermissibleShape d := by
    obtain ⟨T₀, hT₀, hUT⟩ := Finset.mem_biUnion.mp hTm
    exact ofRibbon_isPermissibleShape_of_middle (Finset.mem_filter.mp hT₀).1 hUT
  have hαL'_perm : αL'.IsPermissibleShape d := by
    obtain ⟨L'₀, hL'₀, hEq⟩ := Finset.mem_image.mp hL'm
    dsimp only [αL']; rw [← hEq]; exact ofRibbon_isPermissibleShape_of_left hL'₀
  have hE_nn : 0 ≤ E_sum := by
    have h1 := le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αL.vertexExcess_ge.2
    have h2 := le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αT.vertexExcess_ge.2
    have h3 := le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αL'.vertexExcess_ge.2
    dsimp only [E_sum]; linarith
  have hv_le : (τ.v : ℝ) ≤ E_sum + (d : ℝ) := by
    have hUV : ((τ.U.card + τ.V.card : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
      exact_mod_cast (show τ.U.card + τ.V.card ≤ 2 * d by omega)
    have hEq' : E_sum = (τ.v : ℝ) - ((τ.U.card + τ.V.card : ℕ) : ℝ) / 2 := hE_eq.symm
    linarith
  have hE_lb : (D_V : ℝ) - (d : ℝ) ≤ E_sum := by
    have hv_gt : (D_V : ℝ) < (τ.v : ℝ) := by
      rw [(ofRibbon_map_fields (tVertInitComp x)).1]
      exact_mod_cast hcard_gt
    linarith
  have hedge_lb : τ.v + 0 ≤ τ.E.card + 6 * d := by
    have h1 := augLeftSet_V_le_E_add_2d hLm
    have h2 := augMiddleSet_V_le_E_add_2d hTm
    have h3 := augLeftSet_V_le_E_add_2d hL'm
    omega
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
  have hw_tot : |fullTVertInitWeight k p x| ≤
      M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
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
      have hL_nn := le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αL.vertexExcess_ge.2
      have hT_nn := le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αT.vertexExcess_ge.2
      have hL'_nn := le_trans (div_nonneg (Nat.cast_nonneg _) (by norm_num)) αL'.vertexExcess_ge.2
      rw [hrpow_add_nn (div_nonneg hk hn_pos.le) hL_nn hT_nn,
        hrpow_add_nn (div_nonneg hk hn_pos.le) (by linarith) hL'_nn]
    have hE_prod : (Real.sqrt (p / (1 - p))) ^ x.1.1.E.card *
          (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card * (Real.sqrt (p / (1 - p))) ^ x.2.E.card =
        (Real.sqrt (p / (1 - p))) ^ τ.E.card := by
      rw [← pow_add, ← pow_add, hτ_Ecard]
    rw [fullTVertInitWeight_eq, abs_of_nonneg (mul_nonneg (mul_nonneg h1s.1 h2s.1) h3s.1)]
    calc stdWeight k p x.1.1 * stdWeight k p x.1.2 * stdWeight k p x.2
        ≤ (M_m ^ (2 * αL.vertexExcess) * ((k / (n : ℝ)) ^ αL.vertexExcess *
              (Real.sqrt (p / (1 - p))) ^ x.1.1.E.card)) *
          (M_m ^ (2 * αT.vertexExcess) * ((k / (n : ℝ)) ^ αT.vertexExcess *
              (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card)) *
          (M_m ^ (2 * αL'.vertexExcess) * ((k / (n : ℝ)) ^ αL'.vertexExcess *
              (Real.sqrt (p / (1 - p))) ^ x.2.E.card)) :=
          mul_le_mul (mul_le_mul h1s.2 h2s.2 h2s.1 (by positivity)) h3s.2 h3s.1 (by positivity)
      _ = (M_m ^ (2 * αL.vertexExcess) * M_m ^ (2 * αT.vertexExcess) *
            M_m ^ (2 * αL'.vertexExcess)) *
          ((k / (n : ℝ)) ^ αL.vertexExcess * (k / (n : ℝ)) ^ αT.vertexExcess *
            (k / (n : ℝ)) ^ αL'.vertexExcess) *
          ((Real.sqrt (p / (1 - p))) ^ x.1.1.E.card *
            (Real.sqrt (p / (1 - p))) ^ x.1.2.E.card *
            (Real.sqrt (p / (1 - p))) ^ x.2.E.card) := by ring
      _ = _ := by rw [hM_prod, hk_prod, hE_prod]
  have htr_le := proper_composite_frob_sqrt_le hn hDV hp0 hp12 hE_nn hτ_nodup hτ_disjF hτ_disjQ
    hτ_iso hτ_vle hτ_Ule hv_le
  have hden_pos : 0 < ((d.factorial : ℝ) ^ 2) *
      cDenseWithTriv D_V αL * cDenseWithTriv D_V αT * cDenseWithTriv D_V αL' := by
    have h1 := cDenseWithTriv_pos D_V αL
    have h2 := cDenseWithTriv_pos D_V αT
    have h3 := cDenseWithTriv_pos D_V αL'
    have hfac : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
    positivity
  have hc_prod : cDenseWithTriv D_V αL * cDenseWithTriv D_V αT * cDenseWithTriv D_V αL' ≤
      (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E_sum := by
    have h1 := cDenseWithTriv_le_rpow D_V αL
    have h2 := cDenseWithTriv_le_rpow D_V αT
    have h3 := cDenseWithTriv_le_rpow D_V αL'
    have hp1' := cDenseWithTriv_pos D_V αL
    have hp2' := cDenseWithTriv_pos D_V αT
    have hp3' := cDenseWithTriv_pos D_V αL'
    calc cDenseWithTriv D_V αL * cDenseWithTriv D_V αT * cDenseWithTriv D_V αL'
        ≤ (4 * ((D_V + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ αL.vertexExcess) *
          (4 * ((D_V + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ αT.vertexExcess) *
          (4 * ((D_V + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * D_V + 6)) ^ αL'.vertexExcess) := by gcongr
      _ = (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 *
            (((2 : ℝ) ^ (2 * D_V + 6)) ^ αL.vertexExcess *
             ((2 : ℝ) ^ (2 * D_V + 6)) ^ αT.vertexExcess *
             ((2 : ℝ) ^ (2 * D_V + 6)) ^ αL'.vertexExcess) := by ring
      _ = (4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E_sum := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
  have hpn := init_pn_bound (n := n) (d := d) (e_tot := τ.E.card) (v_card := τ.v) (r_tot := 0)
    (E_sum := E_sum) hn hp0 hp12 hnp_ge1 (Nat.zero_le _) hedge_lb hv_le
  rw [pow_zero, mul_one] at hpn
  have hmain : ((d.factorial : ℝ) ^ 2) *
      cDenseWithTriv D_V αL * cDenseWithTriv D_V αT * cDenseWithTriv D_V αL' *
      (|fullTVertInitWeight k p x| *
        Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))) ≤
      B_v ^ (-(D_V : ℝ)) *
        (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d := by
    calc _ = ((d.factorial : ℝ) ^ 2) *
          (cDenseWithTriv D_V αL * cDenseWithTriv D_V αT * cDenseWithTriv D_V αL') *
          |fullTVertInitWeight k p x| *
          Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) := by ring
      _ ≤ ((d.factorial : ℝ) ^ 2) *
          ((4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E_sum) *
          (M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum * (Real.sqrt (p / (1 - p))) ^ τ.E.card) *
          (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
            (Real.sqrt (n : ℝ)) ^ τ.v) := by
          have h1 := mul_le_mul_of_nonneg_left hc_prod (by positivity :
            0 ≤ ((d.factorial : ℝ) ^ 2))
          have h2 := mul_le_mul h1 hw_tot (abs_nonneg _) (by positivity)
          exact mul_le_mul h2 htr_le (Real.sqrt_nonneg _) (by positivity)
      _ = ((d.factorial : ℝ) ^ 2) *
          ((4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E_sum) *
          (M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
          (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
            ((Real.sqrt (p / (1 - p))) ^ τ.E.card * (Real.sqrt (n : ℝ)) ^ τ.v)) := by ring
      _ ≤ ((d.factorial : ℝ) ^ 2) *
          ((4 * ((D_V + 1 : ℕ) : ℝ)) ^ 3 * ((2 : ℝ) ^ (2 * D_V + 6)) ^ E_sum) *
          (M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
          (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
            ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (2 * (n : ℝ)) ^ (4 * d))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpn (by positivity)) (by positivity)
      _ ≤ _ := dense_init_scalar_assemble hn hd hDV hp0 hk hMm_ge1 hBv_ge1 hE_lb hE_nn hdecay
  rw [← div_eq_inv_mul, le_div_iff₀' hden_pos]
  exact hmain

/-! ### High-Probability Bounds for Unconditioned `augTVertInit` & `augTruncErrorVerts` -/

/-- **Unconditioned high-probability operator-norm bound for `augTVertInit`**:
with failure probability `< ε`,
`matOpNorm (augTVertInit n d D_V k p ω) ≤
  (1 / ε) * B_v^{-D_V} * (2^30 * B_v * d^6 * (D_V + 1)^4 * n^4)^d`. -/
theorem dense_tVertInit_bound {n d D_V : ℕ} {k p ε M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hBv_ge1 : 1 ≤ B_v)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hdecay : B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / ε) * (B_v ^ (-(D_V : ℝ)) *
              (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d) <
            matOpNorm (augTVertInit n d D_V k p ω)
        then (1 : ℝ) else 0) < ε := by
  classical
  have hp1 : p < 1 := by linarith
  set B_tot : ℝ := B_v ^ (-(D_V : ℝ)) *
    (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d
  have hB_pos : 0 < B_tot := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : 0 < B_v := by linarith
    positivity
  have htr_le : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace (augTVertInit n d D_V k p ω * (augTVertInit n d D_V k p ω)ᵀ)) ≤ B_tot := by
    have heq : (fun ω ↦ Matrix.trace (augTVertInit n d D_V k p ω *
          (augTVertInit n d D_V k p ω)ᵀ)) =
        fun ω ↦ Matrix.trace ((∑ x ∈ fullTVertInitItems n d D_V,
            fullTVertInitWeight k p x •
              (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)) *
          (∑ x ∈ fullTVertInitItems n d D_V,
            fullTVertInitWeight k p x •
              (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ))ᵀ) :=
      funext fun ω ↦ by rw [augTVertInit_eq_sum_fullTVertInitItems hd k p ω]
    rw [heq]
    exact dense_propCompTriple_frob_bound hp0 hp12 hB_pos.le
      (fullTVertInitItems n d D_V) (fullTVertInitWeight k p)
      (fun x hx ↦ by
        obtain ⟨hprod, hpc, _⟩ := Finset.mem_filter.mp hx
        obtain ⟨hLT, hL'm⟩ := Finset.mem_product.mp hprod
        obtain ⟨hLm, hTm⟩ := Finset.mem_product.mp hLT
        exact ⟨hLm, hTm, hL'm, hpc⟩)
      mem_fullTVertInitItems_mapPerm (fun σ x ↦ fullTVertInitWeight_mapPerm σ k p x)
      (fun x hx ↦ dense_tVertInit_single_frob hn hd hDV hp0 hp12 hnp_ge1 hk hBv_ge1 hMm_ge1
        hMm hdecay hx)
  have hE_norm : Cslib.BitString.bernoulliAverage p (fun ω ↦
        matOpNorm (augTVertInit n d D_V k p ω)) ≤ ε * ((1 / ε) * B_tot) := by
    have h1 : Cslib.BitString.bernoulliAverage p (fun ω ↦
          matOpNorm (augTVertInit n d D_V k p ω)) ≤ B_tot := by
      refine (bernoulliAverage_le_sqrt_sq hp0.le hp1.le fun _ ↦ matOpNorm_nonneg _).trans ?_
      refine (Real.sqrt_le_sqrt
        (Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_)).trans htr_le
      simpa using matOpNorm_pow_two_mul_le_trace_pow (augTVertInit n d D_V k p ω) (q := 1) le_rfl
    have h2 : ε * ((1 / ε) * B_tot) = B_tot := by field_simp [hε.ne']
    linarith
  exact bernoulliAverage_markov_lt hp0.le hp1.le
    (fun _ ↦ matOpNorm_nonneg _) (by positivity) hε hE_norm

/-- **Full unconditioned dense-regime vertex-truncation error bound (`augTruncErrorVerts`)**:
with failure probability `< 2 * ε`,
`matOpNorm (augTruncErrorVerts n d D_V C k p ω) ≤
  (1 / ε) * B_v^{-D_V} * (2^30 * B_v * d^6 * (D_V + 1)^4 * n^4)^d +
  B_v^{-D_V} * (64 * d * (D_V + 1)^4 / ε^3) * (2^10 * B_v * d * (D_V + 1)^2 * n^4)^{3 d}`. -/
theorem dense_truncation_verts_bound {n d D_V C : ℕ} {k p ε M_m B_v : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hdDV : d ≤ D_V)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hBv_ge1 : 1 ≤ B_v)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hdecay : B_v * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 *
        M_m ^ 2 * (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        if (1 / ε) * (B_v ^ (-(D_V : ℝ)) *
              (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d) +
            B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
              (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ (3 * d) <
            matOpNorm (augTruncErrorVerts n d D_V C k p ω)
        then (1 : ℝ) else 0) < 2 * ε := by
  classical
  have hp1 : p < 1 := by linarith
  have hdecay_init : B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1 := by
    have h2le : (2 : ℝ) ^ (2 * D_V + 6) ≤ (2 : ℝ) ^ (4 * D_V + 40) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hd)
    have hD1 : (1 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast Nat.succ_pos D_V)
    have hbig : (2 : ℝ) ^ (2 * D_V + 6) ≤
        (2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 := by
      calc (2 : ℝ) ^ (2 * D_V + 6) ≤ (2 : ℝ) ^ (4 * D_V + 40) := h2le
        _ = (2 : ℝ) ^ (4 * D_V + 40) * 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 := by gcongr
    calc B_v * (M_m ^ 2 * (2 : ℝ) ^ (2 * D_V + 6) * (3 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))
        ≤ B_v * (M_m ^ 2 * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6) *
            (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by
          have hnn : 0 ≤ B_v := by linarith
          gcongr
      _ = B_v * ((2 : ℝ) ^ (4 * D_V + 40) * (d : ℝ) ^ 3 * ((D_V + 1 : ℕ) : ℝ) ^ 6 *
            M_m ^ 2 * (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by ring
      _ ≤ 1 := hdecay
  have h1 := dense_tVertInit_bound hn hd hDV hp0 hp12 hnp_ge1 hk hε hBv_ge1 hMm_ge1 hMm hdecay_init
  have h2 := dense_augTVert_sum_bound (C := C) hn hd hDV hdDV hp0 hp12 hnp_ge1 hk hε hε1 hBv_ge1
    hMm_ge1 hMm hdecay
  set T₁ : ℝ := (1 / ε) * (B_v ^ (-(D_V : ℝ)) *
    (2 ^ 30 * B_v * (d : ℝ) ^ 6 * ((D_V + 1 : ℕ) : ℝ) ^ 4 * (n : ℝ) ^ 4) ^ d)
  set T₂ : ℝ := B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
    (2 ^ 10 * B_v * (d : ℝ) * ((D_V + 1 : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ 4) ^ (3 * d)
  have hor : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if T₁ + T₂ < matOpNorm (augTruncErrorVerts n d D_V C k p ω) then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if T₁ < matOpNorm (augTVertInit n d D_V k p ω) then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if T₂ < matOpNorm (∑ j ∈ Finset.range (2 * d + 1),
            ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω) then (1 : ℝ) else 0) := by
    rw [← Cslib.BitString.bernoulliAverage_add]
    refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
    by_cases h1lt : T₁ < matOpNorm (augTVertInit n d D_V k p ω)
    · split_ifs <;> norm_num
    · by_cases h2lt : T₂ < matOpNorm (∑ j ∈ Finset.range (2 * d + 1),
          ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω)
      · split_ifs <;> norm_num
      · have hnot : ¬ (T₁ + T₂ < matOpNorm (augTruncErrorVerts n d D_V C k p ω)) := by
          intro hgt
          have htri : matOpNorm (augTruncErrorVerts n d D_V C k p ω) ≤
              matOpNorm (augTVertInit n d D_V k p ω) +
              matOpNorm (∑ j ∈ Finset.range (2 * d + 1),
                ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω) := by
            simp only [augTruncErrorVerts_eq]
            calc matOpNorm (-augTVertInit n d D_V k p ω + ∑ j ∈ Finset.range (2 * d + 1),
                    ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω)
                ≤ matOpNorm (-augTVertInit n d D_V k p ω) +
                  matOpNorm (∑ j ∈ Finset.range (2 * d + 1),
                    ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω) := matOpNorm_add_le _ _
              _ = matOpNorm (augTVertInit n d D_V k p ω) +
                  matOpNorm (∑ j ∈ Finset.range (2 * d + 1),
                    ((-1 : ℝ) ^ (j + 1)) • augTVert n d D_V C j k p ω) := by
                  rw [show -augTVertInit n d D_V k p ω = (-1 : ℝ) • augTVertInit n d D_V k p ω by
                    simp, matOpNorm_smul, abs_neg, abs_one, one_mul]
          linarith
        rw [ite_eq_right hnot, ite_eq_right h1lt, ite_eq_right h2lt, add_zero]
  linarith only [hor, h1, h2]

end Papers.arxiv_2111_09250
