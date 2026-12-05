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

public import Papers.arxiv_2111_09250.TruncationEdgeStepCore
public import Papers.arxiv_2111_09250.TruncationEdgeInit
public import Papers.arxiv_2111_09250.TruncationVertBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Edge-Truncation and Full Truncation Error Bounds (`lem:truncation-error`, `psdness.tex` §6.9)

Assembles the depth-`j` edge-truncation Frobenius bounds on top of `TruncationEdgeStepCore`,
combines them with `augTEdgeInitAll_bound` (`TruncationEdgeInit`) to prove
`truncation_error_edges_bound`, and combines vertex and edge truncation errors to prove the full
`truncation_error_bound` (`lem:truncation-error`, `psdness.tex:1270-1277, 1727-2038`).

## Main results

- `truncation_error_edges_bound`: high-probability operator-norm bound on `augTruncErrorEdges`
  with failure probability `< 2 * ε` on locally `7`-sparse graphs.
- `truncation_error_bound`: full `lem:truncation-error` combining vertex and edge truncation
  errors with failure probability `< 4 * ε` on locally `7`-sparse graphs.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-- Helper: `stepWeightL` / `stepWeightR` branch Frobenius bound using a uniform split into
Piece A (`U_ex.V.card + (C/2)*d < U_ex.E.card`) and Piece B (`U_ex.E.card ≤ U_ex.V.card + (C/2)*d`).
-/
private lemma step_branch_frob_bound {n d D_V C j : ℕ} {k p M_m : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 24 ≤ C) (hj : j ≤ 2 * d)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p) (hk : 0 ≤ k)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (h8_cube : (8 * (D_V : ℝ)) ^ 3 * Real.sqrt (2 * p) ≤ 1)
    (hdecay : 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1)
    (isRight : Bool) :
    let S_all := if isRight then validStepItemsR n d D_V C j else validStepItemsL n d D_V C j
    let W := if isRight then stepWeightR n d D_V C k p else stepWeightL n d D_V C k p
    Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
      Matrix.trace ((∑ y ∈ S_all, W y • (stepComp y).subMatrix d p ω) *
        (∑ y ∈ S_all, W y • (stepComp y).subMatrix d p ω)ᵀ)) ≤
      ((Real.sqrt (2 * p)) ^ (C / 4) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d +
      ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d := by
  classical
  intro S_all W
  have hp1 : p < 1 := by linarith
  have hS_sub : S_all ⊆ validStepItemsL n d D_V C j := by
    cases isRight
    · exact Finset.Subset.refl _
    · exact Finset.filter_subset _ _
  have hS_perm : ∀ σ y, stepMapPerm σ y ∈ S_all ↔ y ∈ S_all := fun σ y ↦ by
    cases isRight
    · exact mem_validStepItemsL_mapPerm σ y
    · exact mem_validStepItemsR_mapPerm σ y
  have hW_perm : ∀ σ y, W (stepMapPerm σ y) = W y := fun σ y ↦ by
    cases isRight
    · exact stepWeightL_mapPerm σ k p y
    · exact stepWeightR_mapPerm σ k p y
  let isHigh : StepItem n → Prop := fun y ↦
    match y.2.1.1 with
    | [] => False
    | (G₀, G'₀) :: _ =>
        if isRight then G'₀.V.card + (C / 2) * d < G'₀.E.card
        else G₀.V.card + (C / 2) * d < G₀.E.card
  let S_A := S_all.filter isHigh
  let S_B := S_all.filter (fun y ↦ ¬ isHigh y)
  have hHigh_perm : ∀ σ y, isHigh (stepMapPerm σ y) ↔ isHigh y := fun σ y ↦ by
    cases hps : y.2.1.1 with
    | nil => simp [isHigh, stepMapPerm_eq, ChainItem.mapPerm_eq, hps]
    | cons q rest₀ =>
      rcases q with ⟨G₀, G'₀⟩
      dsimp only [isHigh, stepMapPerm_eq, ChainItem.mapPerm_eq]
      rw [hps]; simp
  have hpart : ∀ ω, ∑ y ∈ S_all, W y • (stepComp y).subMatrix d p ω =
      (∑ y ∈ S_A, W y • (stepComp y).subMatrix d p ω) +
      (∑ y ∈ S_B, W y • (stepComp y).subMatrix d p ω) := fun ω ↦ by
    have hU : S_A ∪ S_B = S_all := by
      ext y; simp only [S_A, S_B, Finset.mem_union, Finset.mem_filter]; tauto
    have hD : Disjoint S_A S_B := Finset.disjoint_left.mpr fun y h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← hU, Finset.sum_union hD]
  have htri2 : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((∑ y ∈ S_all, W y • (stepComp y).subMatrix d p ω) *
          (∑ y ∈ S_all, W y • (stepComp y).subMatrix d p ω)ᵀ)) ≤
      Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((∑ y ∈ S_A, W y • (stepComp y).subMatrix d p ω) *
          (∑ y ∈ S_A, W y • (stepComp y).subMatrix d p ω)ᵀ)) +
      Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((∑ y ∈ S_B, W y • (stepComp y).subMatrix d p ω) *
          (∑ y ∈ S_B, W y • (stepComp y).subMatrix d p ω)ᵀ)) := by
    let M : Fin 2 → (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
      fun b ω ↦ if b = 0 then ∑ y ∈ S_A, W y • (stepComp y).subMatrix d p ω
        else ∑ y ∈ S_B, W y • (stepComp y).subMatrix d p ω
    have hsumM : ∀ ω, ∑ y ∈ S_all, W y • (stepComp y).subMatrix d p ω =
        ∑ b : Fin 2, M b ω := fun ω ↦ by rw [Fin.sum_univ_two, hpart ω]; rfl
    have heqM : (fun ω ↦ Matrix.trace ((∑ y ∈ S_all, W y • (stepComp y).subMatrix d p ω) *
          (∑ y ∈ S_all, W y • (stepComp y).subMatrix d p ω)ᵀ)) =
        (fun ω ↦ Matrix.trace ((∑ b : Fin 2, M b ω) * (∑ b : Fin 2, M b ω)ᵀ)) := by
      funext ω; rw [hsumM ω]
    rw [heqM]
    have hf2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
      (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
      (fun ω ↦ by
        unfold Cslib.BitString.bernoulliWeight
        exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
      Finset.univ M
    rw [Fin.sum_univ_two] at hf2
    exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hf2⟩
  have hGG'_mid : ∀ {y : StepItem n} (hy : y ∈ validStepItemsL n d D_V C j)
      {G₀ G'₀ : Ribbon n} {rest₀ : List (Ribbon n × Ribbon n)},
      y.2.1.1 = (G₀, G'₀) :: rest₀ →
      let Tk := chainRibbon rest₀ y.2.1.2
      augLeftOfMid G₀ ∈ augMidIntSet n d D_V (D_V ^ 2) (leftIntersectVerts G₀ Tk G'₀) ∧
      (augLeftOfMid G₀).IsSparse 10 ∧
      augLeftOfMid G'₀ ∈ augMidIntSet n d D_V (D_V ^ 2) (rightIntersectVerts G₀ Tk G'₀) ∧
      (augLeftOfMid G'₀).IsSparse 10 := by
    intro y hy G₀ G'₀ rest₀ hps Tk
    obtain ⟨_, _, _, _, hch, _, _, _, _⟩ := validStepItemsL_props hy
    obtain ⟨hval, hspAll, _, _⟩ := mem_validChainItems.mp hch
    rw [hps] at hval hspAll
    obtain ⟨_, _, _, hEq', _, hG₀, hG'₀, hmid, _, _, hE1, hE2⟩ := hval
    rcases List.cons.inj hEq' with ⟨hp, hrestEq⟩
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    subst hrestEq
    have hsp := hspAll (G₀, G'₀) List.mem_cons_self
    refine ⟨Finset.mem_image.mpr ⟨G₀, Finset.mem_filter.mpr ⟨hG₀, hmid.2.2.2.2.1, hE1⟩, rfl⟩,
      hsp.1, Finset.mem_image.mpr ⟨G'₀, Finset.mem_filter.mpr ⟨hG'₀, hmid.2.2.2.2.2.1, hE2⟩, rfl⟩,
      hsp.2⟩
  -- Helper: in the `isRight = true` branch (`y ∈ validStepItemsR`), `G₀` has edge cap `C`.
  have hG₀_capC : ∀ {y : StepItem n}, y ∈ validStepItemsR n d D_V C j →
      ∀ {G₀ G'₀ : Ribbon n} {rest₀ : List (Ribbon n × Ribbon n)},
        y.2.1.1 = (G₀, G'₀) :: rest₀ →
        let Tk := chainRibbon rest₀ y.2.1.2
        augLeftOfMid G₀ ∈ augMidIntSet n d D_V C (leftIntersectVerts G₀ Tk G'₀) := by
    intro y hyR G₀ G'₀ rest₀ hps Tk
    have hyL := (Finset.mem_filter.mp hyR).1
    have hE1 : G₀.midEdges.card ≤ G₀.V.card + C * d := by
      have h := (Finset.mem_filter.mp hyR).2; rwa [hps] at h
    obtain ⟨_, _, _, _, hch, _, _, _, _⟩ := validStepItemsL_props hyL
    obtain ⟨hval, _, _, _⟩ := mem_validChainItems.mp hch
    rw [hps] at hval
    obtain ⟨_, _, _, hEq', _, hG₀, _, hmid, _, _, _, _⟩ := hval
    rcases List.cons.inj hEq' with ⟨hp, hrestEq⟩
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    subst hrestEq
    exact Finset.mem_image.mpr ⟨G₀, Finset.mem_filter.mpr ⟨hG₀, hmid.2.2.2.2.1, hE1⟩, rfl⟩
  set BA : ℝ := ((Real.sqrt (2 * p)) ^ (C / 4) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d
  set BB : ℝ := ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d
  -- Piece A bound:
  have hA_bd : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((∑ y ∈ S_A, W y • (stepComp y).subMatrix d p ω) *
          (∑ y ∈ S_A, W y • (stepComp y).subMatrix d p ω)ᵀ)) ≤ BA := by
    refine stepOrbit_frob_bound (C_cf := C + 1) hd hDV (by omega) hp0 hp12 (by positivity) S_A W
      ((Finset.filter_subset _ _).trans hS_sub)
      (fun σ y ↦ by simp only [S_A, Finset.mem_filter, hS_perm σ y, hHigh_perm σ y]) hW_perm ?_
    intro y hyA O_in orb_in hy_orb
    obtain ⟨hyS, hyHi⟩ := Finset.mem_filter.mp hyA
    have hyL := hS_sub hyS
    obtain ⟨_, _, _, _, hch, ⟨G₀, G'₀, rest₀, hps, _⟩, _, _, _⟩ := validStepItemsL_props hyL
    obtain ⟨hval, _, hU, _⟩ := mem_validChainItems.mp hch
    obtain ⟨hG₀m, hG₀sp, hG'₀m, hG'₀sp⟩ := hGG'_mid hyL hps
    have hBA_eq : (1 : ℝ) * (Real.sqrt (2 * p)) ^ ((C / 4) * d) *
        (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4) ^ d = BA := by
      rw [one_mul, pow_mul, ← mul_pow]
    rw [← hBA_eq]
    refine step_single_core hn hd hDV hC hj le_rfl hp0 hp12 hnp_ge1 hk (by norm_num) hMm_ge1
      h8_sqrt h8_cube hdecay hyL O_in orb_in hy_orb ?_ ?_
    · have hnn0 := stdWeight_nonneg hp0 hp1 hk (augLeftOfMid G₀)
      have hnn1 := stdWeight_nonneg hp0 hp1 hk (augLeftOfMid G'₀)
      cases hR : isRight
      · have h1 := midIntExcessCondWeight_abs_le_two (C := C) (k := k) hp0 hp12 h8 hG₀m hG₀sp
        have h2 := midIntStepCondWeight_abs_le_two (k := k) hp0 hp12 h8 hG'₀m hG'₀sp
        rw [abs_of_nonneg hnn0] at h1
        rw [abs_of_nonneg hnn1] at h2
        dsimp only [W]; rw [hR, ite_eq_right Bool.false_ne_true, stepWeightL_cons hps]
        exact step_weight_prod_bound (F_wt := 1) hn hp0 hp12 hk (by norm_num) h8 hMm_ge1 hMm hyL
          hps (by
            rw [abs_mul]
            exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      · have hyR : y ∈ validStepItemsR n d D_V C j := by
          dsimp only [S_all] at hyS; rwa [hR, ite_eq_left rfl] at hyS
        have hG₀mC := hG₀_capC hyR hps
        have h3 := midIntStepCondWeight_abs_le_two (k := k) hp0 hp12 h8 hG₀mC hG₀sp
        have h4 := midIntExcessCondWeight_abs_le_two (C := C) (k := k) hp0 hp12 h8 hG'₀m hG'₀sp
        rw [abs_of_nonneg hnn0] at h3
        rw [abs_of_nonneg hnn1] at h4
        dsimp only [W]; rw [hR, ite_eq_left rfl, stepWeightR_cons hps]
        exact step_weight_prod_bound (F_wt := 1) hn hp0 hp12 hk (by norm_num) h8 hMm_ge1 hMm hyL
          hps (by
            rw [abs_mul]
            exact (mul_le_mul h3 h4 (abs_nonneg _) (by positivity)).trans_eq (by ring))
    · intro E_lin_in hElin_sub
      have hconn := aug_chain_connected hval hU
      have hsp3 := (step_special_factor_props hyL hps).2.2.2
      have hC4_le : (C / 4) * d ≤ (C / 2) * d := Nat.mul_le_mul_right d (by omega)
      cases hR : isRight
      · simp only [isHigh, hps, hR, Bool.false_eq_true, ↓reduceIte] at hyHi
        obtain ⟨hsub, hcard, _⟩ := hsp3 (augLeftOfMid G₀) (by simp)
        have hch_lin := excess_charging_lin (augChainOfSk y.2.1.1 y.2.2).toRibbon hconn
          (V₀ := (augLeftOfMid G₀).V) (E₀ := (augLeftOfMid G₀).toRibbon.edgeSupport) hsub
          (fun e he v hv ↦ (augLeftOfMid G₀).hE e (Multiset.mem_toFinset.mp he) v hv) hElin_sub
        rw [hcard] at hch_lin
        change (augChainOfSk y.2.1.1 y.2.2).V.card +
          (isolatedVertsOfEdgeSet (augChainOfSk y.2.1.1 y.2.2).toRibbon E_lin_in).card +
          (augLeftOfMid G₀).E.card ≤ E_lin_in.card +
          2 * ((augChainOfSk y.2.1.1 y.2.2).toRibbon.edgeSupport \ E_lin_in).card +
          (augLeftOfMid G₀).V.card + (augChainOfSk y.2.1.1 y.2.2).A.card at hch_lin
        have hsub_c := Finset.card_le_card hsub; rw [hcard] at hsub_c
        change (augLeftOfMid G₀).V.card + (C / 2) * d < (augLeftOfMid G₀).E.card at hyHi
        exact ⟨by omega, by omega⟩
      · simp only [isHigh, hps, hR, ↓reduceIte] at hyHi
        obtain ⟨hsub, hcard, _⟩ := hsp3 (augLeftOfMid G'₀).transpose (by simp)
        have hch_lin := excess_charging_lin (augChainOfSk y.2.1.1 y.2.2).toRibbon hconn
          (V₀ := (augLeftOfMid G'₀).transpose.V)
          (E₀ := (augLeftOfMid G'₀).transpose.toRibbon.edgeSupport) hsub
          (fun e he v hv ↦ (augLeftOfMid G'₀).transpose.hE e (Multiset.mem_toFinset.mp he) v hv)
          hElin_sub
        rw [hcard] at hch_lin
        change (augChainOfSk y.2.1.1 y.2.2).V.card +
          (isolatedVertsOfEdgeSet (augChainOfSk y.2.1.1 y.2.2).toRibbon E_lin_in).card +
          (augLeftOfMid G'₀).transpose.E.card ≤ E_lin_in.card +
          2 * ((augChainOfSk y.2.1.1 y.2.2).toRibbon.edgeSupport \ E_lin_in).card +
          (augLeftOfMid G'₀).transpose.V.card + (augChainOfSk y.2.1.1 y.2.2).A.card at hch_lin
        have hsub_c := Finset.card_le_card hsub; rw [hcard] at hsub_c
        change (augLeftOfMid G'₀).transpose.V.card + (C / 2) * d <
          (augLeftOfMid G'₀).transpose.E.card at hyHi
        exact ⟨by omega, by omega⟩
  -- Piece B bound:
  have hB_bd : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace ((∑ y ∈ S_B, W y • (stepComp y).subMatrix d p ω) *
          (∑ y ∈ S_B, W y • (stepComp y).subMatrix d p ω)ᵀ)) ≤ BB := by
    refine stepOrbit_frob_bound (C_cf := C + 1) hd hDV (by omega) hp0 hp12 (by positivity) S_B W
      ((Finset.filter_subset _ _).trans hS_sub)
      (fun σ y ↦ by simp only [S_B, Finset.mem_filter, hS_perm σ y, hHigh_perm σ y]) hW_perm ?_
    intro y hyB O_in orb_in hy_orb
    obtain ⟨hyS, hyLo⟩ := Finset.mem_filter.mp hyB
    have hyL := hS_sub hyS
    obtain ⟨_, _, _, _, hch, ⟨G₀, G'₀, rest₀, hps, _⟩, _, _, _⟩ := validStepItemsL_props hyL
    obtain ⟨hval, _, hU, _⟩ := mem_validChainItems.mp hch
    obtain ⟨hG₀m, hG₀sp, hG'₀m, hG'₀sp⟩ := hGG'_mid hyL hps
    have hBB_eq : (4 * (D_V : ℝ) ^ 4 * p) ^ ((C / 2) * d) * (Real.sqrt (2 * p)) ^ 0 *
        (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4) ^ d = BB := by
      rw [pow_zero, mul_one, pow_mul, ← mul_pow]
    rw [← hBB_eq]
    refine step_single_core hn hd hDV hC hj (Nat.zero_le _) hp0 hp12 hnp_ge1 hk (by positivity)
      hMm_ge1 h8_sqrt h8_cube hdecay hyL O_in orb_in hy_orb ?_ ?_
    · have hnn0 := stdWeight_nonneg hp0 hp1 hk (augLeftOfMid G₀)
      have hnn1 := stdWeight_nonneg hp0 hp1 hk (augLeftOfMid G'₀)
      cases hR : isRight
      · simp only [isHigh, hps, hR, Bool.false_eq_true, ↓reduceIte, not_lt] at hyLo
        have h1 := midIntExcessCondWeight_excess_abs_le (C := C) (k := k) hd (by omega) hp0 hp12
          h8 hG₀m hyLo
        have h2 := midIntStepCondWeight_abs_le_two (k := k) hp0 hp12 h8 hG'₀m hG'₀sp
        rw [abs_of_nonneg hnn0] at h1
        rw [abs_of_nonneg hnn1] at h2
        dsimp only [W]; rw [hR, ite_eq_right Bool.false_ne_true, stepWeightL_cons hps]
        exact step_weight_prod_bound (F_wt := (4 * (D_V : ℝ) ^ 4 * p) ^ ((C / 2) * d))
          hn hp0 hp12 hk (by positivity) h8 hMm_ge1 hMm hyL hps (by
            rw [abs_mul]
            exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      · simp only [isHigh, hps, hR, ↓reduceIte, not_lt] at hyLo
        have hyR : y ∈ validStepItemsR n d D_V C j := by
          dsimp only [S_all] at hyS; rwa [hR, ite_eq_left rfl] at hyS
        have hG₀mC := hG₀_capC hyR hps
        have h3 := midIntStepCondWeight_abs_le_two (k := k) hp0 hp12 h8 hG₀mC hG₀sp
        have h4 := midIntExcessCondWeight_excess_abs_le (C := C) (k := k) hd (by omega) hp0 hp12
          h8 hG'₀m hyLo
        rw [abs_of_nonneg hnn0] at h3
        rw [abs_of_nonneg hnn1] at h4
        dsimp only [W]; rw [hR, ite_eq_left rfl, stepWeightR_cons hps]
        exact step_weight_prod_bound (F_wt := (4 * (D_V : ℝ) ^ 4 * p) ^ ((C / 2) * d))
          hn hp0 hp12 hk (by positivity) h8 hMm_ge1 hMm hyL hps (by
            rw [abs_mul]
            exact (mul_le_mul h3 h4 (abs_nonneg _) (by positivity)).trans_eq (by ring))
    · intro E_lin_in hElin_sub
      have hconn := aug_chain_connected hval hU
      have hch_lin := excess_charging_lin (augChainOfSk y.2.1.1 y.2.2).toRibbon hconn
        (V₀ := ∅) (E₀ := ∅) (Finset.empty_subset _) (fun _ h ↦ (Finset.notMem_empty _ h).elim)
        hElin_sub
      simp only [Finset.card_empty, add_zero] at hch_lin
      change (augChainOfSk y.2.1.1 y.2.2).V.card +
        (isolatedVertsOfEdgeSet (augChainOfSk y.2.1.1 y.2.2).toRibbon E_lin_in).card ≤
        E_lin_in.card +
        2 * ((augChainOfSk y.2.1.1 y.2.2).toRibbon.edgeSupport \ E_lin_in).card +
        (augChainOfSk y.2.1.1 y.2.2).A.card at hch_lin
      exact ⟨Nat.zero_le _, by omega⟩
  exact htri2.trans (add_le_add hA_bd hB_bd)

/-- **High-probability operator-norm bound for `augTruncErrorEdges`** (`psdness.tex:1914-2038`):
on locally `7`-sparse graphs (`24 ≤ C`), `matOpNorm (augTruncErrorEdges n d D_V C k p ω)` exceeds
the explicit exponential-in-`C * d` threshold with probability strictly less than `2 * ε`. -/
theorem truncation_error_edges_bound {n d D_V C : ℕ} {k p ε M_m : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hC : 24 ≤ C)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (h8_cube : (8 * (D_V : ℝ)) ^ 3 * Real.sqrt (2 * p) ≤ 1)
    (hdecay_C : 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        @ite ℝ (IsLocallySparse D_V 7 ω ∧
            (2 / ε) * (((8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (C / 4) *
                (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d +
              ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
                (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d) +
            (2 * ((2 * d + 1 : ℕ) : ℝ) / ε) *
              (((Real.sqrt (2 * p)) ^ (C / 4) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d +
               ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
                 (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d) <
              matOpNorm (augTruncErrorEdges n d D_V C k p ω))
          (Classical.propDecidable _) (1 : ℝ) 0) < 2 * ε := by
  classical
  have hp1 : p < 1 := by linarith
  set T_init : ℝ := (2 / ε) * (((8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (C / 4) *
      (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d +
    ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
      (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d)
  set BA_step : ℝ := ((Real.sqrt (2 * p)) ^ (C / 4) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d
  set BB_step : ℝ :=
    ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d
  set T_step : ℝ := (2 * ((2 * d + 1 : ℕ) : ℝ) / ε) * (BA_step + BB_step)
  have hT_init_nn : 0 ≤ T_init := by positivity
  have hT_step_nn : 0 ≤ T_step := by positivity
  by_cases hC_le : C ≤ D_V ^ 2
  · have hdecay_init : M_m ^ 2 * cBase d C * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1 := by
      have hBc : cBase d C ≤ cBase d (C + 1) := cBase_mono_C (by omega)
      have h1 : (1 : ℝ) ≤ 2 ^ 90 * (d : ℝ) ^ 11 := by
        have : (1 : ℝ) ≤ (d : ℝ) ^ 11 := one_le_pow₀ (by exact_mod_cast hd)
        nlinarith
      have hBc_nn : 0 ≤ cBase d C := le_trans (by norm_num) (cBase_ge_one hd (by omega))
      calc M_m ^ 2 * cBase d C * (3 * (D_V : ℝ)) * (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))
          = 1 * (M_m ^ 2 * cBase d C * (3 * (D_V : ℝ)) *
              (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := (one_mul _).symm
        _ ≤ (2 ^ 90 * (d : ℝ) ^ 11) * (M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
              (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) := by gcongr
        _ = 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
              (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by ring
        _ ≤ 1 := hdecay_C
    have hinit : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if IsLocallySparse D_V 7 ω ∧ T_init < matOpNorm (augTEdgeInitAll n d D_V C k p ω)
        then (1 : ℝ) else 0) < ε :=
      lt_of_eq_of_lt
        (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _))
        (augTEdgeInitAll_bound hn hd hDV hC hp0 hp12 hnp_ge1 hk hε h8 hMm_ge1 hMm h8_sqrt
          hdecay_init)
    let S_step : (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun ω ↦
      ∑ j ∈ Finset.range (2 * d + 1), ((-1 : ℝ) ^ (j + 1)) •
        (sparseAugTEdgeStepL n d D_V C j k p ω + sparseAugTEdgeStepR n d D_V C j k p ω)
    have hfrob_step : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace (S_step ω * (S_step ω)ᵀ)) ≤
        2 * ((2 * d + 1 : ℕ) : ℝ) * (BA_step + BB_step) := by
      let Mj : ℕ → (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun j ω ↦
        ((-1 : ℝ) ^ (j + 1)) •
          (sparseAugTEdgeStepL n d D_V C j k p ω + sparseAugTEdgeStepR n d D_V C j k p ω)
      have hf2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
        (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
        (fun ω ↦ by
          unfold Cslib.BitString.bernoulliWeight
          exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
        (Finset.range (2 * d + 1)) Mj
      have hsq : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (S_step ω * (S_step ω)ᵀ)) ≤
          ∑ j ∈ Finset.range (2 * d + 1), Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
            Matrix.trace (Mj j ω * (Mj j ω)ᵀ)) :=
        Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _, hf2⟩
      refine hsq.trans ?_
      calc ∑ j ∈ Finset.range (2 * d + 1), Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
              Matrix.trace (Mj j ω * (Mj j ω)ᵀ))
          ≤ ∑ _j ∈ Finset.range (2 * d + 1), (2 * (BA_step + BB_step)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hsign : ∀ ω, Matrix.trace (Mj j ω * (Mj j ω)ᵀ) =
                Matrix.trace ((sparseAugTEdgeStepL n d D_V C j k p ω +
                    sparseAugTEdgeStepR n d D_V C j k p ω) *
                  (sparseAugTEdgeStepL n d D_V C j k p ω +
                    sparseAugTEdgeStepR n d D_V C j k p ω)ᵀ) := fun ω ↦ by
              dsimp only [Mj]
              simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.trace_smul, smul_eq_mul]
              have : ((-1 : ℝ) ^ (j + 1)) * ((-1 : ℝ) ^ (j + 1)) = 1 := by
                rw [← mul_pow]; norm_num
              calc _ = (((-1 : ℝ) ^ (j + 1)) * ((-1 : ℝ) ^ (j + 1))) * _ := by ring
                _ = _ := by rw [this, one_mul]
            simp_rw [hsign]
            let M2 : Fin 2 → (NonDiagEdge n → Bool) → Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
              fun b ω ↦ if b = 0 then sparseAugTEdgeStepL n d D_V C j k p ω
                else sparseAugTEdgeStepR n d D_V C j k p ω
            have hadd : ∀ ω, sparseAugTEdgeStepL n d D_V C j k p ω +
                sparseAugTEdgeStepR n d D_V C j k p ω = ∑ b : Fin 2, M2 b ω := fun ω ↦ by
              rw [Fin.sum_univ_two]; rfl
            simp_rw [hadd]
            have hf2' := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
              (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
              (fun ω ↦ by
                unfold Cslib.BitString.bernoulliWeight
                exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
              Finset.univ M2
            rw [Fin.sum_univ_two] at hf2'
            have htri2' : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
                  Matrix.trace ((∑ b : Fin 2, M2 b ω) * (∑ b : Fin 2, M2 b ω)ᵀ)) ≤
                Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
                  Matrix.trace (sparseAugTEdgeStepL n d D_V C j k p ω *
                    (sparseAugTEdgeStepL n d D_V C j k p ω)ᵀ)) +
                Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
                  Matrix.trace (sparseAugTEdgeStepR n d D_V C j k p ω *
                    (sparseAugTEdgeStepR n d D_V C j k p ω)ᵀ)) :=
              Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hf2'⟩
            have hL_bd : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
                  Matrix.trace (sparseAugTEdgeStepL n d D_V C j k p ω *
                    (sparseAugTEdgeStepL n d D_V C j k p ω)ᵀ)) ≤ BA_step + BB_step :=
              step_branch_frob_bound hn hd hDV hC hj_le hp0 hp12 hnp_ge1 hk h8
                hMm_ge1 hMm h8_sqrt h8_cube hdecay_C false
            have hR_bd : Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
                  Matrix.trace (sparseAugTEdgeStepR n d D_V C j k p ω *
                    (sparseAugTEdgeStepR n d D_V C j k p ω)ᵀ)) ≤ BA_step + BB_step :=
              step_branch_frob_bound hn hd hDV hC hj_le hp0 hp12 hnp_ge1 hk h8
                hMm_ge1 hMm h8_sqrt h8_cube hdecay_C true
            linarith
        _ = 2 * ((2 * d + 1 : ℕ) : ℝ) * (BA_step + BB_step) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hB_pos : 0 < 2 * ((2 * d + 1 : ℕ) : ℝ) * (BA_step + BB_step) := by
      have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have : (0 : ℝ) < (D_V : ℝ) := by exact_mod_cast hDV
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have : (0 : ℝ) < ((2 * d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * d)
      positivity
    have hstep := frob_markov_lt hp0 hp1 hB_pos hε hfrob_step
    have hT_eq : (1 / ε) * (2 * ((2 * d + 1 : ℕ) : ℝ) * (BA_step + BB_step)) = T_step := by
      dsimp only [T_step]; ring
    rw [hT_eq] at hstep
    have hor : Cslib.BitString.bernoulliAverage p (fun ω ↦
          if IsLocallySparse D_V 7 ω ∧
              T_init + T_step < matOpNorm (augTruncErrorEdges n d D_V C k p ω)
          then (1 : ℝ) else 0) ≤
        Cslib.BitString.bernoulliAverage p (fun ω ↦
          if IsLocallySparse D_V 7 ω ∧ T_init < matOpNorm (augTEdgeInitAll n d D_V C k p ω)
          then (1 : ℝ) else 0) +
        Cslib.BitString.bernoulliAverage p (fun ω ↦
          if T_step < matOpNorm (S_step ω) then (1 : ℝ) else 0) := by
      rw [← Cslib.BitString.bernoulliAverage_add]
      refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
      by_cases h1 : IsLocallySparse D_V 7 ω ∧ T_init < matOpNorm (augTEdgeInitAll n d D_V C k p ω)
      · split_ifs <;> norm_num
      · by_cases h2 : T_step < matOpNorm (S_step ω)
        · split_ifs <;> norm_num
        · have hnot : ¬ (IsLocallySparse D_V 7 ω ∧
              T_init + T_step < matOpNorm (augTruncErrorEdges n d D_V C k p ω)) := by
            rintro ⟨hsp, hgt⟩
            have h1' : matOpNorm (augTEdgeInitAll n d D_V C k p ω) ≤ T_init := by
              by_contra hlt; push Not at hlt; exact h1 ⟨hsp, hlt⟩
            have h2' : matOpNorm (S_step ω) ≤ T_step := not_lt.mp h2
            have hsum_eq : ∑ j ∈ Finset.range (2 * d + 1),
                  ((-1 : ℝ) ^ (j + 1)) • augTEdgeStep n d D_V C j k p ω = S_step ω := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [augTEdgeStep_eq_sparse hd hC_le hp0 hp1 hsp]
            have htri : matOpNorm (augTruncErrorEdges n d D_V C k p ω) ≤
                matOpNorm (augTEdgeInitAll n d D_V C k p ω) + matOpNorm (S_step ω) := by
              simp only [augTruncErrorEdges_eq]; rw [hsum_eq]; exact matOpNorm_add_le _ _
            linarith
          rw [ite_eq_right hnot, ite_eq_right h1, ite_eq_right h2, add_zero]
    exact lt_of_eq_of_lt (by congr 1; funext ω; simp) (lt_of_le_of_lt hor (by linarith))
  · have hzero : ∀ ω, augTruncErrorEdges n d D_V C k p ω = 0 := fun ω ↦
      augTruncErrorEdges_eq_zero_of_large_C (by nlinarith : D_V ^ 2 ≤ C * d) k p ω
    have havg0 : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if IsLocallySparse D_V 7 ω ∧
            T_init + T_step < matOpNorm (augTruncErrorEdges n d D_V C k p ω)
        then (1 : ℝ) else 0) = 0 := by
      have hfn : (fun ω ↦ if IsLocallySparse D_V 7 ω ∧
            T_init + T_step < matOpNorm (augTruncErrorEdges n d D_V C k p ω)
          then (1 : ℝ) else 0) = fun _ ↦ (0 : ℝ) := by
        funext ω
        have hnot : ¬ (IsLocallySparse D_V 7 ω ∧
            T_init + T_step < matOpNorm (augTruncErrorEdges n d D_V C k p ω)) := by
          rw [hzero ω, matOpNorm_zero]; rintro ⟨_, hgt⟩; linarith
        exact ite_eq_right hnot
      rw [hfn, Cslib.BitString.bernoulliAverage_const]
    exact lt_of_eq_of_lt (by congr 1; funext ω; simp) (havg0.trans_lt (by linarith))

/-- **Full Truncation Error Bound (`lem:truncation-error`, `psdness.tex:1270-1277, 1727-2038`)**:
combines `truncation_error_verts_bound` and `truncation_error_edges_bound`: on locally `7`-sparse
graphs, the operator norm of `augTruncErrorVerts + augTruncErrorEdges` exceeds the explicit
sum `T_vert + T_edge` with probability strictly less than `4 * ε`. -/
theorem truncation_error_bound {n d D_V C : ℕ} {k p ε B_v M_m : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hd_le : 2 * d ≤ D_V) (hC : 24 ≤ C)
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hk : 0 ≤ k) (hε : 0 < ε) (hε1 : ε ≤ 1) (hBv_ge1 : 1 ≤ B_v)
    (h8 : 8 * (D_V : ℝ) ^ 4 * p ≤ 1)
    (hMm_ge1 : 1 ≤ M_m) (hMm : ((1 - p)⁻¹) ^ (2 * d : ℝ) ≤ M_m)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (h8_cube : (8 * (D_V : ℝ)) ^ 3 * Real.sqrt (2 * p) ≤ 1)
    (hdecay_L : B_v * (80 ^ 2 * (M_m ^ 2 * 2 * Real.sqrt ((2 * d : ℕ) : ℝ) * cBase d C *
        (k * Real.sqrt ((n : ℝ) * p) / (n : ℝ)))) ≤ 1)
    (hdecay_C : B_v * (2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    let T_vert :=
      (1 / ε) * (B_v ^ (-(D_V : ℝ)) *
        (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d) +
      B_v ^ (-(D_V : ℝ)) * (64 * (d : ℝ) * (((D_V + 1 : ℕ) : ℝ)) ^ 4 / ε ^ 3) *
        (2 * B_v * (n : ℝ)) ^ (3 * d)
    let T_edge :=
      (2 / ε) * (((8 * (D_V : ℝ) * Real.sqrt (2 * p)) ^ (C / 4) *
          (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d +
        ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) *
          (2 ^ 30 * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4)) ^ d) +
      (2 * ((2 * d + 1 : ℕ) : ℝ) / ε) *
        (((Real.sqrt (2 * p)) ^ (C / 4) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d +
         ((4 * (D_V : ℝ) ^ 4 * p) ^ (C / 2) * (2 ^ 80 * (d : ℝ) ^ 12 * (n : ℝ) ^ 4)) ^ d)
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        @ite ℝ (IsLocallySparse D_V 7 ω ∧
            T_vert + T_edge <
              matOpNorm (augTruncErrorVerts n d D_V C k p ω +
                augTruncErrorEdges n d D_V C k p ω))
          (Classical.propDecidable _) (1 : ℝ) 0) < 4 * ε := by
  classical
  intro T_vert T_edge
  have hp1 : p < 1 := by linarith
  have hdecay_C' : 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
      (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ≤ 1 := by
    have hnn : 0 ≤ 2 ^ 90 * (d : ℝ) ^ 11 * M_m ^ 2 * cBase d (C + 1) * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) := by
      have : 0 ≤ cBase d (C + 1) := le_trans (by norm_num) (cBase_ge_one hd (by omega))
      positivity
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ B_v * _ := mul_le_mul_of_nonneg_right hBv_ge1 hnn
      _ ≤ 1 := hdecay_C
  have hv : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if IsLocallySparse D_V 7 ω ∧
          T_vert < matOpNorm (augTruncErrorVerts n d D_V C k p ω)
      then (1 : ℝ) else 0) < 2 * ε :=
    lt_of_eq_of_lt
      (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _))
      (truncation_error_verts_bound hn hd hDV (by omega : d ≤ D_V) (by omega) hp0 hp12 hnp_ge1
        hk hε hε1 hBv_ge1 h8 hMm_ge1 hMm h8_sqrt hdecay_L hdecay_C)
  have he : Cslib.BitString.bernoulliAverage p (fun ω ↦
      if IsLocallySparse D_V 7 ω ∧
          T_edge < matOpNorm (augTruncErrorEdges n d D_V C k p ω)
      then (1 : ℝ) else 0) < 2 * ε :=
    lt_of_eq_of_lt
      (by congr 1; funext ω; exact congrArg (fun d ↦ @ite ℝ _ d 1 0) (Subsingleton.elim _ _))
      (truncation_error_edges_bound hn hd hDV hC hp0 hp12 hnp_ge1 hk hε h8 hMm_ge1 hMm
        h8_sqrt h8_cube hdecay_C')
  have hor : Cslib.BitString.bernoulliAverage p (fun ω ↦
        if IsLocallySparse D_V 7 ω ∧
            T_vert + T_edge <
              matOpNorm (augTruncErrorVerts n d D_V C k p ω +
                augTruncErrorEdges n d D_V C k p ω)
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if IsLocallySparse D_V 7 ω ∧
            T_vert < matOpNorm (augTruncErrorVerts n d D_V C k p ω)
        then (1 : ℝ) else 0) +
      Cslib.BitString.bernoulliAverage p (fun ω ↦
        if IsLocallySparse D_V 7 ω ∧
            T_edge < matOpNorm (augTruncErrorEdges n d D_V C k p ω)
        then (1 : ℝ) else 0) := by
    rw [← Cslib.BitString.bernoulliAverage_add]
    refine Cslib.BitString.bernoulliAverage_mono hp0.le hp1.le fun ω ↦ ?_
    by_cases h1 : IsLocallySparse D_V 7 ω ∧ T_vert < matOpNorm (augTruncErrorVerts n d D_V C k p ω)
    · split_ifs <;> norm_num
    · by_cases h2 : IsLocallySparse D_V 7 ω ∧
          T_edge < matOpNorm (augTruncErrorEdges n d D_V C k p ω)
      · split_ifs <;> norm_num
      · have hnot : ¬ (IsLocallySparse D_V 7 ω ∧
            T_vert + T_edge < matOpNorm (augTruncErrorVerts n d D_V C k p ω +
              augTruncErrorEdges n d D_V C k p ω)) := by
          rintro ⟨hsp, hgt⟩
          have h1' : matOpNorm (augTruncErrorVerts n d D_V C k p ω) ≤ T_vert := by
            by_contra hlt; push Not at hlt; exact h1 ⟨hsp, hlt⟩
          have h2' : matOpNorm (augTruncErrorEdges n d D_V C k p ω) ≤ T_edge := by
            by_contra hlt; push Not at hlt; exact h2 ⟨hsp, hlt⟩
          have htri := matOpNorm_add_le (augTruncErrorVerts n d D_V C k p ω)
            (augTruncErrorEdges n d D_V C k p ω)
          linarith
        rw [ite_eq_right hnot, ite_eq_right h1, ite_eq_right h2, add_zero]
  exact lt_of_eq_of_lt (by congr 1; funext ω; simp) (lt_of_le_of_lt hor (by linarith))

end Papers.arxiv_2111_09250
