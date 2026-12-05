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

public import Papers.arxiv_2111_09250.DenseLogDAux

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditioned Dense-Regime Left Well-Conditioning (`thm:informal-logd`)

High-probability Loewner lower bound `((1 / 8) * W_L ^ (-d)) • π ⪯ L * Lᵀ` for the unconditioned
left-shape sum `augLeftSumMatrix` in the dense/almost-dense regime `d_deg ∈ (n^{1/2}, n/2]` of
Theorem 1.2 (`thm:informal-logd`, `introduction.tex:196-207`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Unconditioned Left Well-Conditioning (`dense_left_well_conditioned`) -/

/-- Helper: separator supremum bound for a proper left ribbon `R` at trace power `q`. -/
private lemma dense_left_sup_bound {n q : ℕ} {k p : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k)
    (hsep_cancel : 5 * (q : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    {R : AugRibbon n} (hL : R.toRibbon.IsLeft)
    (hα_iso : (AugShape.ofRibbon R).isolatedVerts = ∅) :
    let α := AugShape.ofRibbon R
    let a : ℕ := α.v - α.U.card
    let Δ : ℕ := α.U.card - α.V.card
    (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
      Finset.sup' α.separators α.separators_nonempty (fun T ↦
        (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) ≤
      (4 * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
        (2 * Real.sqrt k) ^ Δ := by
  classical
  intro α a Δ
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsqrt2p_pos : 0 < Real.sqrt (2 * p) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt2p_le1 : Real.sqrt (2 * p) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsqrt_p_le : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) := by
    refine Real.sqrt_le_sqrt ?_; rw [div_le_iff₀ h1p]
    calc p = 2 * p * (1 / 2) := by ring
      _ ≤ 2 * p * (1 - p) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hU_le_v : α.U.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ α.U
  have hV_le_U : α.V.card ≤ α.U.card :=
    (ofRibbon_left_sep_ge hL (T := α.V)
      (fun _ _ b hb w ↦ ⟨b, SimpleGraph.Walk.end_mem_support w, hb⟩)).2
  have hw_eq : α.vertexExcess = (a : ℝ) + (Δ : ℝ) / 2 := by
    simp only [AugShape.vertexExcess_eq]
    have haR : (a : ℝ) = (α.v : ℝ) - (α.U.card : ℝ) := Nat.cast_sub hU_le_v
    have hΔR : (Δ : ℝ) = (α.U.card : ℝ) - (α.V.card : ℝ) := Nat.cast_sub hV_le_U
    push_cast; linarith
  obtain ⟨T, hT, hTmax⟩ := Finset.exists_mem_eq_sup' α.separators_nonempty fun T ↦
    (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
      (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card
  rw [hTmax]
  have hTsep : IsVertexSep α.toShape.simpleGraph α.U α.V T := (Finset.mem_filter.mp hT).2
  have hV_le_T : α.V.card ≤ T.card := (ofRibbon_left_sep_ge hL hTsep).1
  have hT_le_v : T.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ T
  set b : ℕ := T.card - α.V.card
  have hsepE_le : (α.sepEdges T).card ≤ α.E.card := by
    have h1 : α.E.card = α.edgeSupport.card :=
      (Multiset.toFinset_card_of_nodup ((ofRibbon_E_nodup R).mpr hL.1)).symm
    rw [h1]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hE_diff : (a : ℤ) - (b : ℤ) ≤ ((α.E.card - (α.sepEdges T).card : ℕ) : ℤ) := by
    have hlb := ofRibbon_left_edge_lb hL hTsep
    change (α.v : ℤ) - (T.card : ℤ) + (α.V.card : ℤ) - (α.U.card : ℤ) ≤
      (α.E.card : ℤ) - ((α.sepEdges T).card : ℤ) at hlb
    dsimp only [a, b]; omega
  have hcomb : (α.sepCombExp T : ℝ) = (a : ℝ) + (b : ℝ) := by
    rw [sepCombExp_eq_vertexExcess_add α hTsep, hw_eq]
    have hΔR : (Δ : ℝ) = (α.U.card : ℝ) - (α.V.card : ℝ) := Nat.cast_sub hV_le_U
    have hbR : (b : ℝ) = (T.card : ℝ) - (α.V.card : ℝ) := Nat.cast_sub hV_le_T
    push_cast; linarith
  have hcomb_nat : α.sepCombExp T = a + b := by exact_mod_cast hcomb
  have hvT_eq : ((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) = (a : ℝ) + (Δ : ℝ) - (b : ℝ) := by
    rw [hα_iso, Finset.card_empty, add_zero, Nat.cast_sub hT_le_v]
    have haR : (a : ℝ) = (α.v : ℝ) - (α.U.card : ℝ) := Nat.cast_sub hU_le_v
    have hΔR : (Δ : ℝ) = (α.U.card : ℝ) - (α.V.card : ℝ) := Nat.cast_sub hV_le_U
    have hbR : (b : ℝ) = (T.card : ℝ) - (α.V.card : ℝ) := Nat.cast_sub hV_le_T
    linarith
  have hsqrt_cancel : (Real.sqrt (p / (1 - p))) ^ α.E.card *
      (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card =
      (Real.sqrt (p / (1 - p))) ^ (α.E.card - (α.sepEdges T).card) := by
    have hinv : Real.sqrt ((1 - p) / p) = (Real.sqrt (p / (1 - p)))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hinv, inv_pow, ← pow_sub₀ _ (Real.sqrt_pos.mpr (div_pos hp0 h1p)).ne' hsepE_le]
  have hp_pow_le : (Real.sqrt (p / (1 - p))) ^ (α.E.card - (α.sepEdges T).card) ≤
      (Real.sqrt (2 * p)) ^ a * ((Real.sqrt (2 * p)) ^ b)⁻¹ := by
    calc _ ≤ (Real.sqrt (2 * p)) ^ (α.E.card - (α.sepEdges T).card) :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_p_le _
      _ = (Real.sqrt (2 * p)) ^ ((α.E.card - (α.sepEdges T).card : ℕ) : ℤ) :=
          (zpow_natCast _ _).symm
      _ ≤ (Real.sqrt (2 * p)) ^ ((a : ℤ) - (b : ℤ)) :=
          zpow_le_zpow_right_of_le_one₀ hsqrt2p_pos hsqrt2p_le1 hE_diff
      _ = (Real.sqrt (2 * p)) ^ a * ((Real.sqrt (2 * p)) ^ b)⁻¹ := by
          rw [zpow_sub₀ hsqrt2p_pos.ne', zpow_natCast, zpow_natCast, div_eq_mul_inv]
  have hn_split : (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) =
      (Real.sqrt (n : ℝ)) ^ a * (Real.sqrt (n : ℝ)) ^ Δ * ((Real.sqrt (n : ℝ)) ^ b)⁻¹ := by
    rw [hvT_eq, show ((a : ℝ) + (Δ : ℝ) - (b : ℝ)) / 2 =
        (a : ℝ) / 2 + (Δ : ℝ) / 2 - (b : ℝ) / 2 by ring,
      Real.rpow_sub hn_pos, Real.rpow_add hn_pos, div_eq_mul_inv]
    have hsq : ∀ m : ℕ, (n : ℝ) ^ ((m : ℝ) / 2) = (Real.sqrt (n : ℝ)) ^ m := fun m ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    rw [hsq a, hsq Δ, hsq b]
  have h4_split : (4 : ℝ) ^ α.vertexExcess = (4 : ℝ) ^ a * (2 : ℝ) ^ Δ := by
    rw [hw_eq, Real.rpow_add (by norm_num), Real.rpow_natCast]
    congr 1
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * ((Δ : ℝ) / 2) = (Δ : ℝ) by ring, Real.rpow_natCast]
  have hkn_split : (k / (n : ℝ)) ^ α.vertexExcess =
      (k / (n : ℝ)) ^ a * (Real.sqrt k / Real.sqrt (n : ℝ)) ^ Δ := by
    rcases eq_or_lt_of_le hk with rfl | hk_pos
    · rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
      · rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔ_pos
        · simp [hw_eq, ha0, hΔ0]
        · have hpos : (0 : ℝ) < (Δ : ℝ) / 2 := by
            have : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ_pos
            positivity
          rw [hw_eq, ha0, Nat.cast_zero, zero_add, zero_div, Real.zero_rpow hpos.ne',
            Real.sqrt_zero, zero_div, zero_pow hΔ_pos.ne', mul_zero]
      · have hpos : (0 : ℝ) < (a : ℝ) + (Δ : ℝ) / 2 := by
          have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
          positivity
        rw [hw_eq, zero_div, Real.zero_rpow hpos.ne', zero_pow ha_pos.ne', zero_mul]
    · rw [hw_eq, Real.rpow_add (div_pos hk_pos hn_pos), Real.rpow_natCast]
      congr 1
      rw [← Real.sqrt_div hk_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul (div_pos hk_pos hn_pos).le]
      congr 1; ring
  have hb_cancel : (5 * (q : ℝ)) ^ b * ((Real.sqrt (n : ℝ)) ^ b)⁻¹ * ((Real.sqrt (2 * p)) ^ b)⁻¹ ≤
      1 := by
    have hprod : (Real.sqrt (n : ℝ)) ^ b * (Real.sqrt (2 * p)) ^ b =
        (Real.sqrt (2 * (n : ℝ) * p)) ^ b := by
      rw [← mul_pow, ← Real.sqrt_mul hn_pos.le]; congr 2; ring
    rw [mul_assoc, ← mul_inv, hprod, ← div_eq_mul_inv, ← div_pow]
    exact pow_le_one₀ (by positivity)
      ((div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr hsep_cancel)
  have hΔ_eq : (Real.sqrt k / Real.sqrt (n : ℝ)) ^ Δ * (Real.sqrt (n : ℝ)) ^ Δ * (2 : ℝ) ^ Δ =
      (2 * Real.sqrt k) ^ Δ := by
    rw [← mul_pow, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne', ← mul_pow, mul_comm]
  have ha_eq : (k / (n : ℝ)) ^ a * (Real.sqrt (n : ℝ)) ^ a * (Real.sqrt (2 * p)) ^ a *
      (4 : ℝ) ^ a * (5 * (q : ℝ)) ^ a =
      (4 * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (2 * p) = Real.sqrt (2 * (n : ℝ) * p) := by
      rw [← Real.sqrt_mul hn_pos.le]; congr 1; ring
    rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    calc k / (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (2 * p) * 4 * (5 * (q : ℝ))
        = 4 * (5 * (q : ℝ)) * (k * (Real.sqrt (n : ℝ) * Real.sqrt (2 * p)) / (n : ℝ)) := by ring
      _ = 4 * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by rw [hsq]
  calc (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
        ((n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
          (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card)
      = (k / (n : ℝ)) ^ α.vertexExcess *
          (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
          ((Real.sqrt (p / (1 - p))) ^ α.E.card *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) := by ring
    _ ≤ (k / (n : ℝ)) ^ α.vertexExcess *
          (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
          (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
          ((Real.sqrt (2 * p)) ^ a * ((Real.sqrt (2 * p)) ^ b)⁻¹) := by
        rw [hsqrt_cancel]; gcongr
    _ = ((k / (n : ℝ)) ^ a * (Real.sqrt (n : ℝ)) ^ a * (Real.sqrt (2 * p)) ^ a *
          (4 : ℝ) ^ a * (5 * (q : ℝ)) ^ a) *
          ((Real.sqrt k / Real.sqrt (n : ℝ)) ^ Δ * (Real.sqrt (n : ℝ)) ^ Δ * (2 : ℝ) ^ Δ) *
          ((5 * (q : ℝ)) ^ b * ((Real.sqrt (n : ℝ)) ^ b)⁻¹ * ((Real.sqrt (2 * p)) ^ b)⁻¹) := by
        rw [hkn_split, hn_split, h4_split, hcomb_nat, pow_add]; ring
    _ ≤ (4 * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
          (2 * Real.sqrt k) ^ Δ * 1 := by
        rw [ha_eq, hΔ_eq]; gcongr
    _ = _ := mul_one _

/-- **Unconditioned Left Well-Conditioning (`well-conditioned-L.tex`, dense regime)**:
with failure probability strictly less than `ε`,
`((1 / 8) * W_L ^ (-d)) • π ⪯ augLeftSumMatrix * augLeftSumMatrixᵀ`. -/
theorem dense_left_well_conditioned {n d D_V q : ℕ} {k p ε M_m W_L : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hd_le_DV : d ≤ D_V) (hq : 1 ≤ q)
    (hDV_le_q : D_V ≤ q) (hq_log : (d : ℝ) * Real.log (n : ℝ) ≤ (q : ℝ))
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (hWL_ge1 : 1 ≤ W_L) (hsep_cancel : 5 * (q : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p))
    (hWL : (64 * ((D_V + 1 : ℕ) : ℝ) * (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) *
      M_m * (d : ℝ) * (2 : ℝ) ^ (2 * D_V + 6)) ^ 2 * k ≤ W_L)
    (hdecay : (32 * ((D_V + 1 : ℕ) : ℝ) * (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ)))) ^ 2 *
      (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (q : ℝ)) * (2 : ℝ) ^ (4 * D_V + 12) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
      @ite ℝ (¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
          (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ))
        (Classical.propDecidable _) (1 : ℝ) 0) < ε := by
  classical
  have hp1 : p < 1 := by linarith
  have hD_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hWL_pos : 0 < W_L := by linarith
  -- Express `augLeftSumMatrix` as `∑ R ∈ augLeftSet n d D_V, stdWeight k p R • R.subMatrix`:
  have hL_eq : ∀ ω : NonDiagEdge n → Bool,
      augLeftSumMatrix n d D_V k p ω =
        ∑ R ∈ augLeftSet n d D_V, stdWeight k p R • R.subMatrix d p ω := fun ω ↦ by
    simp only [augLeftSumMatrix_eq_sum, augLeftSet_eq]
    rw [Finset.sum_image (fun L₁ _ L₂ _ h ↦ by
      have hV : L₁.V = L₂.V := congrArg AugRibbon.V h
      have hE : L₁.E = L₂.E := congrArg AugRibbon.E h
      have hA : L₁.A = L₂.A := congrArg AugRibbon.A h
      have hB : L₁.B = L₂.B := congrArg AugRibbon.B h
      exact Ribbon.ext hV hE hA hB)]
    rfl
  let S_triv := (augLeftSet n d D_V).filter fun R ↦ R.toRibbon.IsTrivial
  let S_nt := (augLeftSet n d D_V).filter fun R ↦ ¬ R.toRibbon.IsTrivial
  have htriv_card : ∀ (j : ℕ) (ω : NonDiagEdge n → Bool),
      ∑ R ∈ S_triv.filter (fun R ↦ R.B.card = j), stdWeight k p R • R.subMatrix d p ω =
        indepProjMatrixCard n d j ω := fun j ω ↦ by
    have hset : S_triv.filter (fun R ↦ R.B.card = j) =
        ((Finset.univ : Finset (SubsetsLe n d)).filter (fun S ↦ S.1.card = j)).image
          (fun S ↦ augLeftOfMid (trivialRibbon S.1)) := by
      ext R
      simp only [S_triv, augLeftSet_eq, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨⟨⟨L₀, hL₀, rfl⟩, hVA, hVB, hE0⟩, hBj⟩
        have hBd : L₀.B.card ≤ d := (mem_properRibbonsLe.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.2.1
        refine ⟨⟨L₀.B, hBd⟩, hBj, ?_⟩
        congr 1; exact Ribbon.ext hVB.symm hE0.symm (hVB.symm.trans hVA) rfl
      · rintro ⟨S, hSj, rfl⟩
        exact ⟨⟨⟨trivialRibbon S.1, trivialRibbon_mem_validLeftMidSkeletons hd_le_DV S, rfl⟩,
          rfl, rfl, rfl⟩, hSj⟩
    have hinj : Set.InjOn (fun S : SubsetsLe n d ↦ augLeftOfMid (trivialRibbon S.1))
        ((Finset.univ : Finset (SubsetsLe n d)).filter fun S ↦ S.1.card = j) := fun S₁ _ S₂ _ h ↦
      Subtype.ext (congrArg AugRibbon.A h)
    rw [hset, Finset.sum_image hinj]
    have hwt1 : ∀ S : SubsetsLe n d, stdWeight k p (augLeftOfMid (trivialRibbon S.1)) = 1 :=
      fun S ↦ by
        simp only [stdWeight_eq, AugRibbon.mFactor_eq, ribbonCoeff_eq]
        simp only [augLeftOfMid_V, augLeftOfMid_A, augLeftOfMid_B, augLeftOfMid_E,
          trivialRibbon_V, trivialRibbon_E,
          trivialRibbon_A, trivialRibbon_B, AugRibbon.toRibbon_V, AugRibbon.toRibbon_E,
          AugRibbon.toRibbon_A, AugRibbon.toRibbon_B, Finset.inter_self,
          Finset.union_self, Finset.sdiff_self, Finset.card_empty, zero_mul, Nat.cast_zero,
          add_zero, Multiset.card_zero, pow_zero, mul_one]
        have h1 : (S.1.card.choose 2 : ℝ) / 2 + (S.1.card.choose 2 : ℝ) / 2 -
            (S.1.card.choose 2 : ℝ) = 0 := by ring
        have h2 : (S.1.card : ℝ) - ((S.1.card + S.1.card : ℕ) : ℝ) / 2 = 0 := by push_cast; ring
        rw [h1, h2, Real.rpow_zero, Real.rpow_zero, mul_one]
    simp_rw [hwt1, one_smul]
    ext I K
    simp only [Matrix.sum_apply, AugRibbon.subMatrix_apply,
      indepProjMatrixCard_eq_diagonal,
      Matrix.diagonal_apply, augLeftOfMid_A, augLeftOfMid_B, augLeftOfMid_E,
        augLeftOfMid_F_miss, augLeftOfMid_Q_quasi, trivialRibbon_E,
        trivialRibbon_A, trivialRibbon_B, pBiasedCharMultiset_zero,
      Multiset.map_zero, Multiset.prod_zero, one_mul, mul_one]
    by_cases hIK : I = K
    · subst hIK
      by_cases hj : I.1.card = j
      · rw [ite_eq_left rfl, ite_eq_left hj, Finset.sum_eq_single I]
        · rw [ite_eq_left ⟨rfl, rfl⟩]
          congr 1; ext e
          simp [Ribbon.bdEdges_eq, Ribbon.abEdges_eq, mem_edgesInside, crossEdges_eq]
        · intro S _ hSI
          rw [ite_eq_right (fun h : I.1 = S.1 ∧ I.1 = S.1 ↦ hSI (Subtype.ext h.1.symm))]
        · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)).elim
      · rw [ite_eq_left rfl, ite_eq_right hj]
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hSj := (Finset.mem_filter.mp hS).2
        rw [ite_eq_right (fun h : I.1 = S.1 ∧ I.1 = S.1 ↦ hj (h.1.symm ▸ hSj))]
    · rw [ite_eq_right hIK]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      rw [ite_eq_right (fun h : I.1 = S.1 ∧ K.1 = S.1 ↦ hIK (Subtype.ext (h.1.trans h.2.symm)))]
  -- Collapse `S_nt` into permutation orbits:
  let orbits : Finset (Finset (AugRibbon n)) := S_nt.image fun R ↦ (AugShape.ofRibbon R).ribbons n
  have horb_ne : ∀ O ∈ orbits, O.Nonempty := fun O hO ↦ by
    obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hO; exact ⟨R, AugShape.mem_ofRibbon_ribbons R⟩
  let rep : {O // O ∈ orbits} → AugRibbon n := fun O ↦ AugShape.orbitRep O.1 (horb_ne O.1 O.2)
  let shp : {O // O ∈ orbits} → AugShape := fun O ↦ AugShape.ofRibbon (rep O)
  have hS_perm : ∀ (σ : Equiv.Perm (Fin n)) (R : AugRibbon n), R ∈ S_nt → R.mapPerm σ ∈ S_nt := by
    intro σ R hR
    obtain ⟨hRm, hRnt⟩ := Finset.mem_filter.mp hR
    refine Finset.mem_filter.mpr ⟨(mem_augLeftSet_mapPerm σ R).mpr hRm, fun htriv ↦ hRnt ?_⟩
    have hcomp : σ.toEmbedding.trans σ⁻¹.toEmbedding = Function.Embedding.refl _ := by ext x; simp
    have hVA : R.V = R.A := by
      simpa [Finset.map_map, hcomp] using
        congrArg (fun S : Finset (Fin n) ↦ S.map σ⁻¹.toEmbedding) htriv.1
    have hVB : R.V = R.B := by
      simpa [Finset.map_map, hcomp] using
        congrArg (fun S : Finset (Fin n) ↦ S.map σ⁻¹.toEmbedding) htriv.2.1
    have hE0 : R.E = 0 := by
      have h3 : (R.E.map (permEdgeEmb σ)).card = 0 := by
        have he : R.E.map (permEdgeEmb σ) = 0 := htriv.2.2; rw [he]; simp
      rw [Multiset.card_map] at h3; exact Multiset.card_eq_zero.mp h3
    exact ⟨hVA, hVB, hE0⟩
  have horb_sub : ∀ O ∈ orbits, O ⊆ S_nt := fun O hO R hR ↦ by
    obtain ⟨R₀, hR₀, rfl⟩ := Finset.mem_image.mp hO
    rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₀) (AugShape.canonEmbed R₀),
      AugShape.ofRibbon_embed] at hR
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
    exact hS_perm σ R₀ hR₀
  have hrep_mem : ∀ O : {O // O ∈ orbits}, rep O ∈ S_nt := fun O ↦
    horb_sub O.1 O.2 (AugShape.orbitRep_mem (horb_ne O.1 O.2))
  have hshp_ribbons : ∀ O : {O // O ∈ orbits}, (shp O).ribbons n = O.1 := fun O ↦ by
    obtain ⟨R₀, _, hEq⟩ := Finset.mem_image.mp O.2
    have hm : rep O ∈ (AugShape.ofRibbon R₀).ribbons n := hEq ▸ AugShape.orbitRep_mem _
    rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₀) (AugShape.canonEmbed R₀),
      AugShape.ofRibbon_embed] at hm
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
    exact ((AugShape.ofRibbon_ribbons_eq_iff R₀ _).mpr ⟨σ, hσ⟩).symm.trans hEq
  have hshp_props : ∀ O : {O // O ∈ orbits},
      (shp O).IsPermissibleShape d ∧ (shp O).v ≤ D_V ∧ 1 ≤ (shp O).nonABVerts.card ∧
        (∀ R ∈ (shp O).ribbons n, R.IsPermissible) := fun O ↦ by
    obtain ⟨hRm, hRnt⟩ := Finset.mem_filter.mp (hrep_mem O)
    obtain ⟨L₀, hL₀, hEqL⟩ := Finset.mem_image.mp hRm
    have hL₀L := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).2
    have hL₀sk := (Finset.mem_filter.mp hL₀).2
    have hRperm : (rep O).IsPermissible := hEqL ▸ augLeftOfMid_isPermissible hL₀L hL₀sk
    have hVle : (rep O).V.card ≤ D_V := hEqL ▸
      (mem_properRibbonsLe.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.2.2
    have hperm_all : ∀ R ∈ (shp O).ribbons n, R.IsPermissible := fun R hR ↦ by
      rw [hshp_ribbons O] at hR
      obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (horb_sub O.1 O.2 hR)).1
      exact augLeftOfMid_isPermissible (Finset.mem_filter.mp (Finset.mem_filter.mp hL₁).1).2
        (Finset.mem_filter.mp hL₁).2
    refine ⟨by dsimp only [shp]; rw [← hEqL]; exact ofRibbon_isPermissibleShape_of_left hL₀,
      (ofRibbon_map_fields (rep O)).1.symm ▸ hVle, ?_, hperm_all⟩
    rw [ofRibbon_nonABVerts_card]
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
      hRperm.2.2.2.1 e (hRperm.2.1 (mem_edgesInside.mpr fun v hv ↦ hVA ▸ (rep O).hE e he v hv)) he
    exact hRnt ⟨hVA, hVB, hE0⟩
  have hshp_inj : Function.Injective shp := fun O₁ O₂ hEq ↦ Subtype.ext <| by
    rw [← hshp_ribbons O₁, ← hshp_ribbons O₂, hEq]
  have hsum_inv : ∀ sub : Finset {O // O ∈ orbits},
      ∑ O ∈ sub, (cDense D_V (shp O))⁻¹ ≤ 1 / 2 := fun sub ↦ by
    calc ∑ O ∈ sub, (cDense D_V (shp O))⁻¹
        ≤ ∑ O ∈ orbits.attach, (cDense D_V (shp O))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun O _ ↦ Finset.mem_attach _ O)
            fun O _ _ ↦ inv_nonneg.mpr (cDense_pos D_V _).le
      _ = ∑ α ∈ orbits.attach.image shp, (cDense D_V α)⁻¹ :=
          (Finset.sum_image (f := fun α ↦ (cDense D_V α)⁻¹) (fun a _ b _ h ↦ hshp_inj h)).symm
      _ ≤ 1 / 2 := sum_inv_cDense_le_half (d := d) (D_V := D_V) (orbits.attach.image shp)
          (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact (hshp_props O).1)
          (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact (hshp_props O).2.1)
          (fun α hα ↦ by obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hα; exact (hshp_props O).2.2.1)
          (fun α hα β hβ hiso ↦ by
            obtain ⟨O₁, _, rfl⟩ := Finset.mem_image.mp hα
            obtain ⟨O₂, _, rfl⟩ := Finset.mem_image.mp hβ
            by_contra hne
            have horb_ne : (shp O₁).ribbons n ≠ (shp O₂).ribbons n := fun h ↦
              hne (congrArg shp (Subtype.ext (by rw [← hshp_ribbons O₁, ← hshp_ribbons O₂, h])))
            exact ofRibbon_noniso_of_orbit_ne horb_ne hiso)
  -- Decompose `L = ∑_{j=0}^d L_j` with `L_j = π_j + ∑_{O : |V|=j} M_orb O` and `L Lᵀ = ∑ L_j L_jᵀ`:
  let M_orb : {O // O ∈ orbits} → (NonDiagEdge n → Bool) →
      Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun O ω ↦
    (stdWeight k p (rep O) / (Fintype.card (shp O).autGroup : ℝ)) • (shp O).subGraphMatrix n d p ω
  let L_j : ℕ → (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun j ω ↦
    indepProjMatrixCard n d j ω +
      ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = j), M_orb O ω
  have hL_orth : ∀ ω : NonDiagEdge n → Bool,
      augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ =
        ∑ j ∈ Finset.range (d + 1), L_j j ω * (L_j j ω)ᵀ := fun ω ↦ by
    have hL_sum : augLeftSumMatrix n d D_V k p ω = ∑ j ∈ Finset.range (d + 1), L_j j ω := by
      rw [hL_eq ω]
      have hdisj : Disjoint S_triv S_nt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hunion : S_triv ∪ S_nt = augLeftSet n d D_V := by
        ext R; simp only [S_triv, S_nt, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hunion, Finset.sum_union hdisj]
      have htriv_fib : ∑ R ∈ S_triv, stdWeight k p R • R.subMatrix d p ω =
          ∑ j ∈ Finset.range (d + 1), indepProjMatrixCard n d j ω := by
        have hmaps : ∀ R ∈ S_triv, R.B.card ∈ Finset.range (d + 1) := fun R hR ↦ by
          obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR).1
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_properRibbonsLe.mp
            (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).1).2.2.1)
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        exact Finset.sum_congr rfl fun j _ ↦ htriv_card j ω
      have hnt_orb : ∑ R ∈ S_nt, stdWeight k p R • R.subMatrix d p ω =
          ∑ O ∈ orbits.attach, M_orb O ω := by
        have hdisj_o : Set.PairwiseDisjoint (orbits : Set (Finset (AugRibbon n))) id := by
          intro O₁ hO₁ O₂ hO₂ hne
          obtain ⟨R₁, _, rfl⟩ := Finset.mem_image.mp hO₁
          obtain ⟨R₂, _, rfl⟩ := Finset.mem_image.mp hO₂
          refine Finset.disjoint_left.mpr fun R h1 h2 ↦ hne ?_
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₁) (AugShape.canonEmbed R₁),
            AugShape.ofRibbon_embed] at h1
          rw [AugShape.ribbons_eq_perm_orbit (AugShape.ofRibbon R₂) (AugShape.canonEmbed R₂),
            AugShape.ofRibbon_embed] at h2
          obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨σ₂, _, hEq⟩ := Finset.mem_image.mp h2
          refine (AugShape.ofRibbon_ribbons_eq_iff R₁ R₂).mpr ⟨σ₂⁻¹ * σ₁, ?_⟩
          rw [AugRibbon.mapPerm_mul, ← hEq, ← AugRibbon.mapPerm_mul, inv_mul_cancel,
            AugRibbon.mapPerm_one]
        have hunion_o : orbits.biUnion id = S_nt := by
          ext R; simp only [Finset.mem_biUnion, id_eq]
          exact ⟨fun ⟨O, hO, hR⟩ ↦ horb_sub O hO hR,
            fun hR ↦ ⟨_, Finset.mem_image_of_mem _ hR, AugShape.mem_ofRibbon_ribbons R⟩⟩
        rw [← hunion_o, Finset.sum_biUnion hdisj_o, ← Finset.sum_attach orbits]
        refine Finset.sum_congr rfl fun O _ ↦ ?_
        have hwt_const : ∀ R ∈ O.1, stdWeight k p R = stdWeight k p (rep O) := fun R hR ↦ by
          rw [← hshp_ribbons O,
            AugShape.ribbons_eq_perm_orbit (shp O) (AugShape.canonEmbed (rep O)),
            AugShape.ofRibbon_embed] at hR
          obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hR
          exact stdWeight_mapPerm σ k p (rep O)
        have hsumR : ∑ R ∈ O.1, stdWeight k p R • R.subMatrix d p ω =
            stdWeight k p (rep O) • ∑ R ∈ (shp O).ribbons n, R.subMatrix d p ω := by
          rw [hshp_ribbons O, Finset.smul_sum]
          exact Finset.sum_congr rfl fun R hR ↦ by rw [hwt_const R hR]
        change ∑ R ∈ O.1, stdWeight k p R • R.subMatrix d p ω = _
        dsimp only [M_orb]
        rw [hsumR, (shp O).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω, smul_smul]
        have haut : (0 : ℝ) < (Fintype.card (shp O).autGroup : ℝ) := by
          exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : (shp O).autGroup)⟩
        congr 1; exact (div_mul_cancel₀ _ haut.ne').symm
      have hnt_fib : ∑ O ∈ orbits.attach, M_orb O ω =
          ∑ j ∈ Finset.range (d + 1),
            ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = j), M_orb O ω :=
        (Finset.sum_fiberwise_of_maps_to (fun O _ ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hshp_props O).1.2.2.1)) _).symm
      rw [htriv_fib, hnt_orb, hnt_fib, ← Finset.sum_add_distrib]
    have hL_j_col : ∀ j I K, L_j j ω I K ≠ 0 → K.1.card = j := fun j I K hne ↦ by
      by_contra hKj
      apply hne
      dsimp only [L_j]
      rw [Matrix.add_apply, Matrix.sum_apply]
      have h1 : indepProjMatrixCard n d j ω I K = 0 := by
        simp only [indepProjMatrixCard_eq_diagonal, Matrix.diagonal, Matrix.of_apply]
        split_ifs with hIK hIj
        · exact (hKj (hIK ▸ hIj)).elim
        · rfl
        · rfl
      have h2 : ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = j), M_orb O ω I K = 0 := by
        refine Finset.sum_eq_zero fun O hO ↦ ?_
        have hOj := (Finset.mem_filter.mp hO).2
        dsimp only [M_orb]
        rw [Matrix.smul_apply, (shp O).subGraphMatrix_eq_card_aut_smul_sum_ribbons n d p ω,
          Matrix.smul_apply, Matrix.sum_apply, Finset.sum_eq_zero]
        · simp
        · intro R hR
          have hRB : R.B.card = j := by
            obtain ⟨φ, _, rfl⟩ := Finset.mem_image.mp hR
            simp [hOj]
          simp [AugRibbon.subMatrix_apply, show K.1 ≠ R.B from fun h ↦ hKj (h ▸ hRB)]
      rw [h1, h2, add_zero]
    rw [hL_sum, Matrix.transpose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single j₁]
    · intro j₂ _ hne
      ext I K; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      by_cases h1 : L_j j₁ ω I S = 0
      · rw [h1, zero_mul]
      · have h2 : L_j j₂ ω K S = 0 := by
          by_contra hnz; exact hne ((hL_j_col j₂ K S hnz).symm.trans (hL_j_col j₁ I S h1))
        rw [h2, mul_zero]
    · intro h; exact (h hj₁).elim
  -- Deterministic Loewner bound under good-orbit event:
  let bad : {O // O ∈ orbits} → (NonDiagEdge n → Bool) → Prop := fun O ω ↦
    W_L ^ ((((shp O).U.card - (shp O).V.card : ℕ) : ℝ) / 2) / (4 * cDense D_V (shp O)) <
      |stdWeight k p (rep O)| * matOpNorm ((shp O).subGraphMatrix n d p ω) /
        (Fintype.card (shp O).autGroup : ℝ)
  have hgood_loewner : ∀ ω : NonDiagEdge n → Bool, (∀ O ∈ orbits.attach, ¬ bad O ω) →
      LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
        (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ) := fun ω hgood ↦ by
    let w : ℕ → ℝ := fun r ↦ W_L ^ (-(((d - r : ℕ) : ℝ)))
    have hw_pos : ∀ r, 0 < w r := fun r ↦ Real.rpow_pos_of_pos hWL_pos _
    have hw_le1 : ∀ r, w r ≤ 1 := fun r ↦ by
      dsimp only [w]; rw [Real.rpow_neg hWL_pos.le, Real.rpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hWL_ge1)
    have hpsd_sq : ∀ A : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ, (A * Aᵀ).PosSemidef := fun A ↦ by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply,
          Matrix.transpose_apply]; exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _, fun x ↦ ?_⟩
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      exact Finset.sum_nonneg fun l _ ↦ mul_self_nonneg _
    have hpi_mono : ∀ (r : ℕ) {c₁ c₂ : ℝ}, c₁ ≤ c₂ →
        LoewnerLe (c₁ • indepProjMatrixCard n d r ω) (c₂ • indepProjMatrixCard n d r ω) :=
      fun r {c₁ c₂} hle ↦ by
        rw [loewnerLe_iff]
        have hsub : c₂ • indepProjMatrixCard n d r ω - c₁ • indepProjMatrixCard n d r ω =
            (c₂ - c₁) • indepProjMatrixCard n d r ω := by ext I K; simp; ring
        rw [hsub, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by simp [indepProjMatrixCard_eq_diagonal], fun x ↦ ?_⟩
        rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        refine mul_nonneg (sub_nonneg.mpr hle) ?_
        simp only [indepProjMatrixCard_eq_diagonal, Matrix.mulVec_diagonal, dotProduct]
        refine Finset.sum_nonneg fun S _ ↦ ?_
        split_ifs
        · rw [indSetIndicator_eq_ite]; split_ifs <;> nlinarith [mul_self_nonneg (x S)]
        · simp
    have hstepA : LoewnerLe (∑ j ∈ Finset.range (d + 1), w j • (L_j j ω * (L_j j ω)ᵀ))
        (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ) := by
      rw [hL_orth ω]
      refine loewnerLe_sum (Finset.range (d + 1)) fun j _ ↦ ?_
      rw [loewnerLe_iff]
      have hrew : L_j j ω * (L_j j ω)ᵀ - w j • (L_j j ω * (L_j j ω)ᵀ) =
          (1 - w j) • (L_j j ω * (L_j j ω)ᵀ) := by ext I K; simp; ring
      rw [hrew, Matrix.posSemidef_iff_dotProduct_mulVec]
      have hsq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd_sq (L_j j ω)))
      refine ⟨(by
        ext I K; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial]
        exact congrArg ((1 - w j) * ·) (by simpa using congrFun (congrFun hsq.1 I) K)), fun x ↦ ?_⟩
      rw [star_trivial, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (sub_nonneg.mpr (hw_le1 j)) (by simpa using hsq.2 x)
    have hstepB : ∀ j ∈ Finset.range (d + 1),
        LoewnerLe (w j • indepProjMatrixCard n d j ω +
            ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = j),
              w j • (M_orb O ω * (indepProjMatrixCard n d j ω)ᵀ +
                indepProjMatrixCard n d j ω * (M_orb O ω)ᵀ))
          (w j • (L_j j ω * (L_j j ω)ᵀ)) := fun j _ ↦ by
      let R_j := ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = j), M_orb O ω
      have hEq : w j • indepProjMatrixCard n d j ω +
            ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = j),
              w j • (M_orb O ω * (indepProjMatrixCard n d j ω)ᵀ +
                indepProjMatrixCard n d j ω * (M_orb O ω)ᵀ) =
          w j • (indepProjMatrixCard n d j ω +
            (R_j * (indepProjMatrixCard n d j ω)ᵀ + indepProjMatrixCard n d j ω * R_jᵀ)) := by
        rw [smul_add]; congr 1
        dsimp only [R_j]
        rw [Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.smul_sum]
      rw [hEq]
      refine loewnerLe_smul (hw_pos j).le ?_
      rw [loewnerLe_iff]
      have hpi2 : indepProjMatrixCard n d j ω * (indepProjMatrixCard n d j ω)ᵀ =
          indepProjMatrixCard n d j ω := by
        rw [indepProjMatrixCard_transpose, indepProjMatrixCard_mul_self]
      have hdiff : L_j j ω * (L_j j ω)ᵀ -
          (indepProjMatrixCard n d j ω +
            (R_j * (indepProjMatrixCard n d j ω)ᵀ + indepProjMatrixCard n d j ω * R_jᵀ)) =
          R_j * R_jᵀ := by
        change (indepProjMatrixCard n d j ω + R_j) * (indepProjMatrixCard n d j ω + R_j)ᵀ - _ = _
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hpi2]
        ext I K; simp; ring
      rw [hdiff]; exact hpsd_sq R_j
    have hcross : ∀ O ∈ orbits.attach,
        let i := (shp O).U.card
        let j := (shp O).V.card
        let cO := cDense D_V (shp O)
        LoewnerLe (-(w j) • (M_orb O ω * (indepProjMatrixCard n d j ω)ᵀ +
            indepProjMatrixCard n d j ω * (M_orb O ω)ᵀ))
          ((w i / (4 * cO)) • indepProjMatrixCard n d i ω +
            (w j / (4 * cO)) • indepProjMatrixCard n d j ω) := fun O hO ↦ by
      intro i j cO
      have hcO_pos : 0 < cO := cDense_pos D_V (shp O)
      obtain ⟨L₀, hL₀, hEqL⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hrep_mem O)).1
      have hL₀L := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).2
      have hj_le_i : j ≤ i :=
        (ofRibbon_left_sep_ge (R := rep O) (by rw [← hEqL]; exact hL₀L)
          (T := (shp O).V) (fun _ _ b hb w ↦ ⟨b, SimpleGraph.Walk.end_mem_support w, hb⟩)).2
      have hnorm_O : matOpNorm (M_orb O ω) ≤ W_L ^ (((i - j : ℕ) : ℝ) / 2) / (4 * cO) := by
        have hng := not_lt.mp (hgood O hO)
        dsimp only [M_orb]
        rw [matOpNorm_smul, abs_div,
          abs_of_nonneg (a := (Fintype.card (shp O).autGroup : ℝ)) (Nat.cast_nonneg _),
          div_mul_eq_mul_div]
        exact hng
      have hP1M : indepProjMatrixCard n d i ω * M_orb O ω = M_orb O ω := by
        dsimp only [M_orb]
        rw [Matrix.mul_smul, indepProjMatrixCard_mul_subGraphMatrix p (hshp_props O).2.2.2 rfl ω]
      let B_O : ℝ := W_L ^ (((i - j : ℕ) : ℝ) / 2) / (4 * cO)
      have hBO_pos : 0 < B_O := by dsimp only [B_O]; positivity
      let a : ℝ := Real.sqrt (w i / (4 * cO)) / B_O
      let b : ℝ := Real.sqrt (w j / (4 * cO))
      have hab : a * b = w j := by
        dsimp only [a, b, B_O]
        have hprod : Real.sqrt (w i / (4 * cO)) * Real.sqrt (w j / (4 * cO)) =
            Real.sqrt (w i * w j) / (4 * cO) := by
          rw [← Real.sqrt_mul (by positivity),
            show w i / (4 * cO) * (w j / (4 * cO)) = (w i * w j) / (4 * cO) ^ 2 by ring,
            Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
        have hwiwj : Real.sqrt (w i * w j) = w j * W_L ^ (((i - j : ℕ) : ℝ) / 2) := by
          dsimp only [w]
          rw [← Real.rpow_add hWL_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hWL_pos.le,
            ← Real.rpow_add hWL_pos]
          congr 1
          have h1 : ((d - i : ℕ) : ℝ) = (d : ℝ) - (i : ℝ) := Nat.cast_sub (hshp_props O).1.2.1
          have h2 : ((d - j : ℕ) : ℝ) = (d : ℝ) - (j : ℝ) := Nat.cast_sub (hshp_props O).1.2.2.1
          have h3 : ((i - j : ℕ) : ℝ) = (i : ℝ) - (j : ℝ) := Nat.cast_sub hj_le_i
          linarith
        rw [div_mul_eq_mul_div, hprod, hwiwj]
        field_simp [hcO_pos.ne', (Real.rpow_pos_of_pos hWL_pos _).ne']
      have hcr := cross_term_loewnerLe_proj (M := M_orb O ω) (N := indepProjMatrixCard n d j ω)
        (P₁ := indepProjMatrixCard n d i ω) (P₂ := indepProjMatrixCard n d j ω)
        (indepProjMatrixCard_transpose n d i ω) (indepProjMatrixCard_mul_self n d i ω) hP1M
        (indepProjMatrixCard_transpose n d j ω) (indepProjMatrixCard_mul_self n d j ω)
        (indepProjMatrixCard_mul_self n d j ω) (a := a) (b := b)
      rw [hab] at hcr
      refine loewnerLe_trans hcr (loewnerLe_add ?_ ?_)
      · refine hpi_mono i ?_
        have hsq : (a * matOpNorm (M_orb O ω)) ^ 2 ≤ w i / (4 * cO) := by
          have h1 : a * matOpNorm (M_orb O ω) ≤ Real.sqrt (w i / (4 * cO)) := by
            dsimp only [a]; rw [div_mul_eq_mul_div, div_le_iff₀ hBO_pos]
            exact mul_le_mul_of_nonneg_left hnorm_O (Real.sqrt_nonneg _)
          calc (a * matOpNorm (M_orb O ω)) ^ 2 ≤ (Real.sqrt (w i / (4 * cO))) ^ 2 :=
                pow_le_pow_left₀ (mul_nonneg (by dsimp only [a]; positivity) (matOpNorm_nonneg _))
                  h1 2
            _ = w i / (4 * cO) := Real.sq_sqrt (by positivity)
        simpa [mul_pow] using hsq
      · refine hpi_mono j ?_
        have h1 := pow_le_pow_left₀ (matOpNorm_nonneg _)
          (matOpNorm_indepProjMatrixCard_le_one n d j ω) 2
        have h2 : b ^ 2 = w j / (4 * cO) := Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg b]
    have hneg_sum : LoewnerLe
        (∑ O ∈ orbits.attach, -(w (shp O).V.card) •
          (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
            indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ))
        ((1 / 2 : ℝ) • ∑ r ∈ Finset.range (d + 1), w r • indepProjMatrixCard n d r ω) := by
      have hsum1 := loewnerLe_sum orbits.attach hcross
      have hsplit_rhs : ∑ O ∈ orbits.attach,
            ((w (shp O).U.card / (4 * cDense D_V (shp O))) •
                indepProjMatrixCard n d (shp O).U.card ω +
              (w (shp O).V.card / (4 * cDense D_V (shp O))) •
                indepProjMatrixCard n d (shp O).V.card ω) =
          ∑ r ∈ Finset.range (d + 1),
            ((∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).U.card = r),
                  (4 * cDense D_V (shp O))⁻¹) +
                (∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = r),
                  (4 * cDense D_V (shp O))⁻¹)) •
              (w r • indepProjMatrixCard n d r ω) := by
        rw [Finset.sum_add_distrib]
        rw [← Finset.sum_fiberwise_of_maps_to (s := orbits.attach) (t := Finset.range (d + 1))
          (g := fun O ↦ (shp O).U.card)
          (fun O _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hshp_props O).1.2.1))]
        rw [← Finset.sum_fiberwise_of_maps_to (s := orbits.attach) (t := Finset.range (d + 1))
          (g := fun O ↦ (shp O).V.card)
          (fun O _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hshp_props O).1.2.2.1))]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [add_smul, Finset.sum_smul, Finset.sum_smul]
        congr 1
        · refine Finset.sum_congr rfl fun O hO ↦ ?_
          rw [(Finset.mem_filter.mp hO).2, smul_smul, div_eq_mul_inv, mul_comm]
        · refine Finset.sum_congr rfl fun O hO ↦ ?_
          rw [(Finset.mem_filter.mp hO).2, smul_smul, div_eq_mul_inv, mul_comm]
      rw [hsplit_rhs] at hsum1
      refine loewnerLe_trans hsum1 ?_
      rw [Finset.smul_sum]
      refine loewnerLe_sum (Finset.range (d + 1)) fun r _ ↦ ?_
      have hcU : ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).U.card = r),
          (4 * cDense D_V (shp O))⁻¹ ≤ 1 / 8 := by
        have h1 : ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).U.card = r),
              (4 * cDense D_V (shp O))⁻¹ =
            (1 / 4 : ℝ) * ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).U.card = r),
              (cDense D_V (shp O))⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_inv, one_div]
        rw [h1]; linarith [hsum_inv (orbits.attach.filter fun O ↦ (shp O).U.card = r)]
      have hcV : ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = r),
          (4 * cDense D_V (shp O))⁻¹ ≤ 1 / 8 := by
        have h1 : ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = r),
              (4 * cDense D_V (shp O))⁻¹ =
            (1 / 4 : ℝ) * ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = r),
              (cDense D_V (shp O))⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_inv, one_div]
        rw [h1]; linarith [hsum_inv (orbits.attach.filter fun O ↦ (shp O).V.card = r)]
      rw [smul_smul, smul_smul]
      exact hpi_mono r (mul_le_mul_of_nonneg_right (by linarith) (hw_pos r).le)
    have hB_sum := loewnerLe_sum (Finset.range (d + 1)) hstepB
    have hcross_fib : ∑ j ∈ Finset.range (d + 1),
          ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = j),
            w j • (M_orb O ω * (indepProjMatrixCard n d j ω)ᵀ +
              indepProjMatrixCard n d j ω * (M_orb O ω)ᵀ) =
        ∑ O ∈ orbits.attach, w (shp O).V.card •
          (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
            indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ) := by
      have hc : ∑ j ∈ Finset.range (d + 1),
            ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = j),
              w j • (M_orb O ω * (indepProjMatrixCard n d j ω)ᵀ +
                indepProjMatrixCard n d j ω * (M_orb O ω)ᵀ) =
          ∑ j ∈ Finset.range (d + 1),
            ∑ O ∈ orbits.attach.filter (fun O ↦ (shp O).V.card = j),
              w (shp O).V.card • (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
                indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun O hO ↦ by
          rw [(Finset.mem_filter.mp hO).2]
      rw [hc]
      exact Finset.sum_fiberwise_of_maps_to (s := orbits.attach) (t := Finset.range (d + 1))
        (g := fun O ↦ (shp O).V.card)
        (fun O _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hshp_props O).1.2.2.1)) _
    have hhalf_pi : LoewnerLe
        ((1 / 2 : ℝ) • ∑ r ∈ Finset.range (d + 1), w r • indepProjMatrixCard n d r ω)
        (∑ j ∈ Finset.range (d + 1), w j • indepProjMatrixCard n d j ω +
          ∑ O ∈ orbits.attach, w (shp O).V.card •
            (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
              indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ)) := by
      rw [loewnerLe_iff] at hneg_sum ⊢
      have hEq : (∑ j ∈ Finset.range (d + 1), w j • indepProjMatrixCard n d j ω +
            ∑ O ∈ orbits.attach, w (shp O).V.card •
              (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
                indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ)) -
          (1 / 2 : ℝ) • ∑ r ∈ Finset.range (d + 1), w r • indepProjMatrixCard n d r ω =
          (1 / 2 : ℝ) • ∑ r ∈ Finset.range (d + 1), w r • indepProjMatrixCard n d r ω -
            ∑ O ∈ orbits.attach, -(w (shp O).V.card) •
              (M_orb O ω * (indepProjMatrixCard n d (shp O).V.card ω)ᵀ +
                indepProjMatrixCard n d (shp O).V.card ω * (M_orb O ω)ᵀ) := by
        ext I K; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.sum_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]; ring
      rw [hEq]; exact hneg_sum
    have hmin_le : LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
        ((1 / 2 : ℝ) • ∑ r ∈ Finset.range (d + 1), w r • indepProjMatrixCard n d r ω) := by
      rw [indepProjMatrix_eq_sum_card, Finset.smul_sum, Finset.smul_sum]
      refine loewnerLe_sum (Finset.range (d + 1)) fun r hr ↦ ?_
      have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [smul_smul]
      refine hpi_mono r ?_
      have hge : W_L ^ (-(d : ℝ)) ≤ w r := by
        dsimp only [w]
        refine Real.rpow_le_rpow_of_exponent_le hWL_ge1 ?_
        have : ((d - r : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d r
        linarith
      have hnn : 0 ≤ W_L ^ (-(d : ℝ)) := Real.rpow_nonneg hWL_pos.le _
      linarith
    rw [Finset.sum_add_distrib, hcross_fib] at hB_sum
    exact loewnerLe_trans (loewnerLe_trans hmin_le hhalf_pi) (loewnerLe_trans hB_sum hstepA)
  -- Union bound over `O ∈ orbits.attach`:
  by_cases hne : orbits.attach.Nonempty
  · have hbad_lt : ∀ O ∈ orbits.attach,
        Cslib.BitString.bernoulliAverage p (fun ω ↦ if bad O ω then (1 : ℝ) else 0) <
          ε * (cDense D_V (shp O))⁻¹ := fun O _ ↦ by
      set R := rep O
      set α := shp O
      obtain ⟨L₀, hL₀, hEqL⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hrep_mem O)).1
      have hL₀L := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).2
      have hL₀sk := (Finset.mem_filter.mp hL₀).2
      have hRperm : R.IsPermissible := by
        change (rep O).IsPermissible; rw [← hEqL]; exact augLeftOfMid_isPermissible hL₀L hL₀sk
      have hRL : R.toRibbon.IsLeft := by
        have : R.toRibbon = L₀ := by change (rep O).toRibbon = L₀; rw [← hEqL]; rfl
        rw [this]; exact hL₀L
      obtain ⟨hα_perm, hα_v_le, hv1, _⟩ := hshp_props O
      have hα_disj := ofRibbon_disj_F_Q hRperm
      have hα_iso : α.isolatedVerts = ∅ := ofRibbon_isolatedVerts_empty hRperm
      have hU_le_v : α.U.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ α.U
      have hV_le_U : α.V.card ≤ α.U.card :=
        (ofRibbon_left_sep_ge hRL (T := α.V)
          (fun _ _ b hb w ↦ ⟨b, SimpleGraph.Walk.end_mem_support w, hb⟩)).2
      set a : ℕ := α.v - α.U.card
      set Δ : ℕ := α.U.card - α.V.card
      have hw_eq : α.vertexExcess = (a : ℝ) + (Δ : ℝ) / 2 := by
        simp only [AugShape.vertexExcess_eq]
        have haR : (a : ℝ) = (α.v : ℝ) - (α.U.card : ℝ) := Nat.cast_sub hU_le_v
        have hΔR : (Δ : ℝ) = (α.U.card : ℝ) - (α.V.card : ℝ) := Nat.cast_sub hV_le_U
        push_cast; linarith
      have hw_ge_half : (1 / 2 : ℝ) ≤ α.vertexExcess := by
        have : (1 : ℝ) ≤ (α.nonABVerts.card : ℝ) := by exact_mod_cast hv1
        linarith [α.vertexExcess_ge.2]
      have hw_le_q : α.vertexExcess ≤ (q : ℝ) := by
        simp only [AugShape.vertexExcess_eq]
        have h1 : (α.v : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hα_v_le.trans hDV_le_q)
        linarith [show (0 : ℝ) ≤ ((α.U.card + α.V.card : ℕ) : ℝ) / 2 by positivity]
      have hc_pos : 0 < cDense D_V α := cDense_pos D_V α
      have hε'_pos : 0 < ε * (cDense D_V α)⁻¹ := mul_pos hε (inv_pos.mpr hc_pos)
      have hprob := proper_epsilon_norm_bound (n := n) (d := d) (D_SoS := d) (D_V := q)
        hn hd hq hq_log hp0 hp12 hε'_pos α hα_perm.1 hα_disj.1 hα_disj.2 hα_perm.2.1
        hα_perm.2.2.1 ((hα_v_le.trans hDV_le_q).trans (by omega))
      dsimp only at hprob
      set B : ℝ := 2 * (1 / (ε * (cDense D_V α)⁻¹)) ^ (1 / (2 * (q : ℝ))) *
        Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) *
        Finset.sup' α.separators α.separators_nonempty fun T ↦
          (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
            (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
            (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card
      have haut_pos : (0 : ℝ) < (Fintype.card α.autGroup : ℝ) := by
        exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : α.autGroup)⟩
      have hdet : |stdWeight k p R| * B / (Fintype.card α.autGroup : ℝ) ≤
          W_L ^ (((Δ : ℕ) : ℝ) / 2) / (4 * cDense D_V α) := by
        have hstd_nn : 0 ≤ stdWeight k p R := stdWeight_nonneg hp0 hp1 hk R
        rw [abs_of_nonneg hstd_nn, le_div_iff₀ (by positivity)]
        have hm_le : AugRibbon.mFactor p R.toRibbon ≤ M_m ^ (2 * α.vertexExcess) := by
          have h1 := AugRibbon.mFactor_le (D_SoS := d) hp0.le hp1 R.toRibbon
            (by change R.A.card ≤ d; rw [← ofRibbon_U_card R]; exact hα_perm.2.1)
            (by change R.B.card ≤ d; rw [← ofRibbon_V_card R]; exact hα_perm.2.2.1)
          have hnab : ((R.toRibbon.V \ (R.toRibbon.A ∩ R.toRibbon.B)).card : ℝ) ≤
              2 * α.vertexExcess := by
            have h2 : (R.toRibbon.V \ (R.toRibbon.A ∩ R.toRibbon.B)).card = α.nonABVerts.card := by
              rw [ofRibbon_nonABVerts_card]; rfl
            rw [h2]; linarith only [α.vertexExcess_ge.2]
          exact h1.trans ((Real.rpow_le_rpow (by positivity) hMm (Nat.cast_nonneg _)).trans
            (Real.rpow_le_rpow_of_exponent_le hMm_ge1 hnab))
        have haut_le : Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
              (Fintype.card α.autGroup : ℝ) ≤ (d : ℝ) ^ (2 * α.vertexExcess) := by
          have h1 := AugShape.midshape_aut_bound hd hα_perm.hasPermissibleIndicators
            hα_perm.2.1 hα_perm.2.2.1
          have hexp : ((α.nonABVerts.card : ℝ) / 2) + ((Finset.univ \ (α.U ∪ α.V)).card : ℝ) ≤
              2 * α.vertexExcess := by
            linarith only [α.vertexExcess_ge.2, card_interior_le_vertexExcess α]
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le hD_ge1 hexp)
        set P := (2 : ℝ) ^ (2 * D_V + 6)
        have hP_ge1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
        have hP_sq : P ^ 2 = (2 : ℝ) ^ (4 * D_V + 12) := by
          dsimp only [P]; rw [← pow_mul]; congr 1; ring
        have hroot_le : (1 / (ε * (cDense D_V α)⁻¹)) ^ (1 / (2 * (q : ℝ))) ≤
            (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) * P ^ (1 / 2 : ℝ) := by
          have heq : 1 / (ε * (cDense D_V α)⁻¹) = cDense D_V α / ε := by
            field_simp [hε.ne', hc_pos.ne']
          rw [heq]
          have hle1 : cDense D_V α / ε ≤ (2 * ((D_V + 1 : ℕ) : ℝ) / ε) * P ^ α.vertexExcess := by
            calc cDense D_V α / ε
                ≤ (2 * ((D_V + 1 : ℕ) : ℝ) * P ^ α.vertexExcess) / ε :=
                  div_le_div_of_nonneg_right (cDense_le_rpow D_V α) hε.le
              _ = _ := by ring
          calc (cDense D_V α / ε) ^ (1 / (2 * (q : ℝ)))
              ≤ ((2 * ((D_V + 1 : ℕ) : ℝ) / ε) * P ^ α.vertexExcess) ^ (1 / (2 * (q : ℝ))) :=
                Real.rpow_le_rpow (by positivity) hle1 (by positivity)
            _ = (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) *
                  P ^ (α.vertexExcess / (2 * (q : ℝ))) := by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_mul (by positivity), mul_one_div]
            _ ≤ (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) * P ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by
                  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
                  linarith only [hw_le_q])) (by positivity)
        have hsup_le := dense_left_sup_bound hn hq hp0 hp12 hk hsep_cancel hRL hα_iso
        have hcoeff_eq : ribbonCoeff k p R.toRibbon =
            (k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card := by
          simp only [ribbonCoeff_eq]; rw [ofRibbon_vertexExcess, ofRibbon_E_card]; rfl
        set w := α.vertexExcess
        set K_c := 16 * ((D_V + 1 : ℕ) : ℝ) *
          (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ)))
        have hKc_ge1 : (1 : ℝ) ≤ K_c := by
          have h1 : (1 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos D_V
          have h2 : (1 : ℝ) ≤ (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) :=
            Real.one_le_rpow (by rw [one_le_div hε]; linarith only [h1, hε1]) (by positivity)
          dsimp only [K_c]; nlinarith only [h1, h2]
        have hKc_pow : K_c ≤ (K_c ^ 2) ^ w := by
          calc K_c = (K_c ^ 2) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ (K_c ^ 2) ^ w := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hKc_ge1) hw_ge_half
        have hP_half : P ^ (1 / 2 : ℝ) ≤ P ^ w :=
          Real.rpow_le_rpow_of_exponent_le hP_ge1 hw_ge_half
        have hsplit_aΔ : ∀ {x : ℝ}, 0 < x → (x ^ 2) ^ w = (x ^ 2) ^ a * x ^ Δ := fun {x} hx ↦ by
          rw [hw_eq, Real.rpow_add (sq_pos_of_pos hx), Real.rpow_natCast]
          congr 1
          rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le,
            show ((2 : ℕ) : ℝ) * ((Δ : ℝ) / 2) = (Δ : ℝ) by push_cast; ring, Real.rpow_natCast]
        have hA_le : ((K_c ^ 2) ^ a * (M_m ^ 2) ^ a * ((d : ℝ) ^ 2) ^ a * (P ^ 2) ^ a *
            (4 * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a) ≤ 1 := by
          rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, hP_sq]
          refine pow_le_one₀ (by positivity) ?_
          have hKc_le : K_c ^ 2 ≤ (32 * ((D_V + 1 : ℕ) : ℝ) *
              (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ)))) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            dsimp only [K_c]
            have hnn : (0 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) *
                (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) := by positivity
            linarith only [hnn]
          have h1 := mul_le_mul_of_nonneg_right hKc_le (by positivity :
            (0 : ℝ) ≤ M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (q : ℝ)) * (2 : ℝ) ^ (4 * D_V + 12) *
              (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))
          have hrew : K_c ^ 2 * M_m ^ 2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ (4 * D_V + 12) *
              (4 * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) =
            K_c ^ 2 * (M_m ^ 2 * (d : ℝ) ^ 2 * 4 * (5 * (q : ℝ)) * (2 : ℝ) ^ (4 * D_V + 12) *
              (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by ring
          rw [hrew]; exact h1.trans hdecay
        have hΔ_le : (K_c ^ Δ * M_m ^ Δ * (d : ℝ) ^ Δ * P ^ Δ * (2 * Real.sqrt k) ^ Δ) ≤
            W_L ^ (((Δ : ℕ) : ℝ) / 2) := by
          rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
          have hbase_le : K_c * M_m * (d : ℝ) * P * (2 * Real.sqrt k) ≤ Real.sqrt W_L := by
            rw [Real.le_sqrt (by positivity) hWL_pos.le,
              show (K_c * M_m * (d : ℝ) * P * (2 * Real.sqrt k)) ^ 2 =
                (K_c * M_m * (d : ℝ) * P) ^ 2 * 2 ^ 2 * (Real.sqrt k) ^ 2 by ring,
              Real.sq_sqrt hk]
            have h2K : (K_c * M_m * (d : ℝ) * P) ^ 2 * 2 ^ 2 * k ≤
                (64 * ((D_V + 1 : ℕ) : ℝ) *
                  (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) * M_m * (d : ℝ) * P) ^ 2 *
                  k := by
              have hEq : (K_c * M_m * (d : ℝ) * P) ^ 2 * 2 ^ 2 =
                  (32 * ((D_V + 1 : ℕ) : ℝ) *
                    (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) *
                      M_m * (d : ℝ) * P) ^ 2 := by
                dsimp only [K_c]; ring
              rw [hEq]
              refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) hk
              have hnn : (0 : ℝ) ≤ ((D_V + 1 : ℕ) : ℝ) *
                  (2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) * M_m * (d : ℝ) * P := by
                positivity
              linarith only [hnn]
            exact h2K.trans hWL
          calc _ ≤ (Real.sqrt W_L) ^ Δ := pow_le_pow_left₀ (by positivity) hbase_le Δ
            _ = W_L ^ (((Δ : ℕ) : ℝ) / 2) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hWL_pos.le]
                congr 1; ring
        have hLHS_eq : stdWeight k p R * B / (Fintype.card α.autGroup : ℝ) * (4 * cDense D_V α) =
            8 * (1 / (ε * (cDense D_V α)⁻¹)) ^ (1 / (2 * (q : ℝ))) * cDense D_V α *
              AugRibbon.mFactor p R.toRibbon *
              (Real.sqrt ((α.U.card.factorial * α.V.card.factorial : ℕ) : ℝ) /
                (Fintype.card α.autGroup : ℝ)) *
              ((k / (n : ℝ)) ^ α.vertexExcess * (Real.sqrt (p / (1 - p))) ^ α.E.card *
                Finset.sup' α.separators α.separators_nonempty fun T ↦
                  (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                    (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
                    (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) := by
          simp only [stdWeight_eq]; rw [hcoeff_eq]; dsimp only [B]; ring
        rw [hLHS_eq]
        have h8_le : 8 * (1 / (ε * (cDense D_V α)⁻¹)) ^ (1 / (2 * (q : ℝ))) * cDense D_V α ≤
            (K_c ^ 2) ^ w * (P ^ 2) ^ w := by
          have h1 : 8 * (1 / (ε * (cDense D_V α)⁻¹)) ^ (1 / (2 * (q : ℝ))) * cDense D_V α ≤
              K_c * (P ^ (1 / 2 : ℝ) * P ^ w) := by
            calc 8 * (1 / (ε * (cDense D_V α)⁻¹)) ^ (1 / (2 * (q : ℝ))) * cDense D_V α
                ≤ 8 * ((2 * ((D_V + 1 : ℕ) : ℝ) / ε) ^ (1 / (2 * (q : ℝ))) * P ^ (1 / 2 : ℝ)) *
                    (2 * ((D_V + 1 : ℕ) : ℝ) * P ^ w) := by
                  have := cDense_le_rpow D_V α; gcongr
              _ = K_c * (P ^ (1 / 2 : ℝ) * P ^ w) := by dsimp only [K_c]; ring
          have h2 : P ^ (1 / 2 : ℝ) * P ^ w ≤ (P ^ 2) ^ w := by
            calc P ^ (1 / 2 : ℝ) * P ^ w ≤ P ^ w * P ^ w := by gcongr
              _ = (P ^ 2) ^ w := by rw [← Real.mul_rpow (by positivity) (by positivity), sq]
          exact h1.trans (mul_le_mul hKc_pow h2 (by positivity) (by positivity))
        have hMm_sq : M_m ^ (2 * w) = (M_m ^ 2) ^ w := by
          rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; simp
        have hd_sq : (d : ℝ) ^ (2 * w) = ((d : ℝ) ^ 2) ^ w := by
          rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (by positivity)]; simp
        have hm_nn : 0 ≤ AugRibbon.mFactor p R.toRibbon := by
          simp only [AugRibbon.mFactor_eq]; positivity
        have hsup_nn : 0 ≤ (k / (n : ℝ)) ^ α.vertexExcess *
            (Real.sqrt (p / (1 - p))) ^ α.E.card *
            Finset.sup' α.separators α.separators_nonempty fun T ↦
              (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
                (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
                (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card := by
          refine mul_nonneg (by positivity) ?_
          obtain ⟨T₀, hT₀⟩ := α.separators_nonempty
          exact le_trans (by positivity) (Finset.le_sup' (f := fun T ↦
            (n : ℝ) ^ (((α.v - T.card + α.isolatedVerts.card : ℕ) : ℝ) / 2) *
              (4 : ℝ) ^ α.vertexExcess * (5 * (q : ℝ)) ^ (α.sepCombExp T) *
              (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges T).card) hT₀)
        calc _ ≤ ((K_c ^ 2) ^ w * (P ^ 2) ^ w) * M_m ^ (2 * w) * (d : ℝ) ^ (2 * w) *
              ((4 * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a *
                (2 * Real.sqrt k) ^ Δ) := by
              have ha1 := mul_le_mul h8_le hm_le hm_nn (by positivity)
              have ha2 := mul_le_mul ha1 haut_le (by positivity) (by positivity)
              exact mul_le_mul ha2 hsup_le hsup_nn (by positivity)
          _ = ((K_c ^ 2) ^ a * (M_m ^ 2) ^ a * ((d : ℝ) ^ 2) ^ a * (P ^ 2) ^ a *
                (4 * (5 * (q : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ^ a) *
              (K_c ^ Δ * M_m ^ Δ * (d : ℝ) ^ Δ * P ^ Δ * (2 * Real.sqrt k) ^ Δ) := by
              rw [hMm_sq, hd_sq, hsplit_aΔ (by positivity : 0 < K_c),
                hsplit_aΔ (by positivity : 0 < P), hsplit_aΔ (by positivity : 0 < M_m),
                hsplit_aΔ (by positivity : (0 : ℝ) < (d : ℝ))]
              ring
          _ ≤ 1 * W_L ^ (((Δ : ℕ) : ℝ) / 2) := mul_le_mul hA_le hΔ_le (by positivity) (by norm_num)
          _ = W_L ^ (((Δ : ℕ) : ℝ) / 2) := one_mul _
      refine lt_of_le_of_lt ?_ hprob
      refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
      by_cases hbad : bad O ω
      · have hB_lt : B < matOpNorm (α.subGraphMatrix n d p ω) := by
          by_contra hle; push Not at hle
          have h1 : |stdWeight k p R| * matOpNorm (α.subGraphMatrix n d p ω) /
              (Fintype.card α.autGroup : ℝ) ≤ |stdWeight k p R| * B /
              (Fintype.card α.autGroup : ℝ) := by gcongr
          have hbad' : W_L ^ ((((shp O).U.card - (shp O).V.card : ℕ) : ℝ) / 2) /
              (4 * cDense D_V (shp O)) < |stdWeight k p R| *
              matOpNorm (α.subGraphMatrix n d p ω) / (Fintype.card α.autGroup : ℝ) := hbad
          linarith only [h1, hdet, hbad']
        rw [ite_eq_left hbad, ite_eq_left hB_lt]
      · rw [ite_eq_right hbad]; split_ifs <;> norm_num
    have h1 : Cslib.BitString.bernoulliAverage p
          (fun ω ↦ if ¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
              (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ)
            then (1 : ℝ) else 0) ≤
        ∑ O ∈ orbits.attach,
          Cslib.BitString.bernoulliAverage p (fun ω ↦ if bad O ω then (1 : ℝ) else 0) :=
      calc _ ≤ Cslib.BitString.bernoulliAverage p
              (fun ω ↦ @ite ℝ (∃ O ∈ orbits.attach, bad O ω)
                (Classical.propDecidable _) (1 : ℝ) 0) :=
            Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ by
              by_cases h : ¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
                  (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ)
              · have hex : ∃ O ∈ orbits.attach, bad O ω := by
                  by_contra hnone; push Not at hnone; exact h (hgood_loewner ω hnone)
                rw [ite_eq_left h, ite_eq_left hex]
              · rw [ite_eq_right h]; split_ifs <;> norm_num
        _ ≤ ∑ O ∈ orbits.attach, Cslib.BitString.bernoulliAverage p
              (fun ω ↦ @ite ℝ (bad O ω) (Classical.propDecidable _) (1 : ℝ) 0) :=
            bernoulliAverage_exists_le_sum hp0.le hp1.le orbits.attach bad
    have h2 : ∑ O ∈ orbits.attach,
          Cslib.BitString.bernoulliAverage p (fun ω ↦ if bad O ω then (1 : ℝ) else 0) <
        ∑ O ∈ orbits.attach, ε * (cDense D_V (shp O))⁻¹ :=
      Finset.sum_lt_sum_of_nonempty hne hbad_lt
    have h3 : ∑ O ∈ orbits.attach, ε * (cDense D_V (shp O))⁻¹ ≤ ε := by
      rw [← Finset.mul_sum]
      calc ε * ∑ O ∈ orbits.attach, (cDense D_V (shp O))⁻¹ ≤ ε * (1 / 2) :=
            mul_le_mul_of_nonneg_left (hsum_inv orbits.attach) hε.le
        _ ≤ ε := by linarith
    have hlt : Cslib.BitString.bernoulliAverage p
          (fun ω ↦ if ¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
              (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ)
            then (1 : ℝ) else 0) < ε := by linarith
    exact lt_of_eq_of_lt
      (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _)) hlt
  · have hall : ∀ ω, LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
        (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ) := fun ω ↦
      hgood_loewner ω fun O hO ↦ (Finset.not_nonempty_iff_eq_empty.mp hne ▸ hO |>
        Finset.notMem_empty _).elim
    have hfn : (fun ω ↦
        @ite ℝ (¬ LoewnerLe (((1 / 8 : ℝ) * W_L ^ (-(d : ℝ))) • indepProjMatrix n d ω)
            (augLeftSumMatrix n d D_V k p ω * (augLeftSumMatrix n d D_V k p ω)ᵀ))
          (Classical.propDecidable _) (1 : ℝ) 0) = fun _ ↦ (0 : ℝ) := by
      funext ω; exact ite_eq_right (not_not.mpr (hall ω))
    rw [hfn, Cslib.BitString.bernoulliAverage_const]; exact hε

end Papers.arxiv_2111_09250
