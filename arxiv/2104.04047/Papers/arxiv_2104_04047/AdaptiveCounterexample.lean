module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.AdaptiveCounterexampleHelpers

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Theorem 3.1 Boundary Counterexample ($m = 4$)

This module proves `Papers.arxiv_2104_04047.thm3_literal_counterexample_m4`, showing that
Theorem 3.1 (``, `main.tex:387–391`) fails literally
without uniform signal separation `1 + c ≤ ρ_{k, S}` ($c > 0$): at $m = 4$, $M_k = k + 10000$,
$n_k = M_k^2$, $N_k = M_k^4$, $W_{k, i} \equiv 1 / 2$, $\delta_4 = 0$, and $\rho_{k, S} = 1 +
1 / n_k$, all literal hypotheses of Theorem 3.1 hold for every $\epsilon \in (0, 1)$, yet under
`plantedMeasure` with $S_0 = [n_k]$, $\mathbb{P}_{S_0}(\widehat{T}_{n_k} \ge 1 + \epsilon / 3) \to
0$, so `maxTypeIIError → 1` (`testRisk → 1`) and `IsAsymptoticallyPowerful` fails.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

section AdaptiveTheorem3Counterexample

private structure CounterexampleM4Ctx where
  M : ℕ → ℕ
  n : ℕ → ℕ
  N : ℕ → ℕ
  hM_eq : ∀ k, M k = k + 10000
  hn_eq : ∀ k, n k = (M k) ^ 2
  hN_eq : ∀ k, N k = (M k) ^ 4
  W : ∀ k, Fin (N k) → unitInterval
  hW_eq : ∀ k (i : Fin (N k)), (W k i : ℝ) = 1 / 2
  ρ : ∀ k, Finset (Fin (N k)) → ℝ
  hρ_eq : ∀ k S, ρ k S = 1 + 1 / (n k : ℝ)
  S₀ : ∀ k, Finset (Fin (N k))
  hS₀_card : ∀ k, (S₀ k).card = n k

private lemma ctx_M10000 (c : CounterexampleM4Ctx) (k : ℕ) : 10000 ≤ c.M k := by
  rw [c.hM_eq]; omega

private lemma ctx_M_rge (c : CounterexampleM4Ctx) (k : ℕ) : (10000 : ℝ) ≤ (c.M k : ℝ) := by
  exact_mod_cast ctx_M10000 c k

private lemma ctx_M_pos (c : CounterexampleM4Ctx) (k : ℕ) : (0 : ℝ) < (c.M k : ℝ) := by
  linarith only [ctx_M_rge c k]

private lemma ctx_n_cast (c : CounterexampleM4Ctx) (k : ℕ) : (c.n k : ℝ) = (c.M k : ℝ) ^ 2 := by
  rw [c.hn_eq]; push_cast; ring

private lemma ctx_N_cast (c : CounterexampleM4Ctx) (k : ℕ) : (c.N k : ℝ) = (c.M k : ℝ) ^ 4 := by
  rw [c.hN_eq]; push_cast; ring

private lemma ctx_n_pos (c : CounterexampleM4Ctx) (k : ℕ) : (0 : ℝ) < (c.n k : ℝ) := by
  rw [ctx_n_cast]; exact pow_pos (ctx_M_pos c k) 2

private lemma ctx_N_pos (c : CounterexampleM4Ctx) (k : ℕ) : (0 : ℝ) < (c.N k : ℝ) := by
  rw [ctx_N_cast]; exact pow_pos (ctx_M_pos c k) 4

private lemma ctx_n_ge (c : CounterexampleM4Ctx) (k : ℕ) : 10 ^ 8 ≤ c.n k := by
  rw [c.hn_eq]; have hM := ctx_M10000 c k; nlinarith only [hM]

private lemma ctx_4n_le_N (c : CounterexampleM4Ctx) (k : ℕ) : 4 * c.n k ≤ c.N k := by
  have hM := ctx_M10000 c k
  have h4 : 4 ≤ (c.M k) ^ 2 := by nlinarith only [hM]
  rw [c.hn_eq, c.hN_eq]
  calc 4 * (c.M k) ^ 2 ≤ (c.M k) ^ 2 * (c.M k) ^ 2 := Nat.mul_le_mul_right _ h4
    _ = (c.M k) ^ 4 := by ring

private lemma ctx_2n_le_N (c : CounterexampleM4Ctx) (k : ℕ) : 2 * c.n k ≤ c.N k := by
  have := ctx_4n_le_N c k; omega

private lemma ctx_n_lt_N (c : CounterexampleM4Ctx) (k : ℕ) : 4 ≤ c.n k ∧ c.n k < c.N k := by
  have h1 := ctx_n_ge c k; have h2 := ctx_4n_le_N c k; exact ⟨by omega, by omega⟩

private lemma ctx_M_top (c : CounterexampleM4Ctx) : Tendsto c.M atTop atTop := by
  have hEq : c.M = fun k ↦ k + 10000 := funext c.hM_eq
  rw [hEq]; exact tendsto_add_atTop_nat 10000

private lemma ctx_noN (c : CounterexampleM4Ctx) :
    Tendsto (fun k ↦ (c.n k : ℝ) / (c.N k : ℝ)) atTop (nhds 0) := by
  have hEq : (fun k ↦ (c.n k : ℝ) / (c.N k : ℝ)) = fun k ↦ 1 / (c.M k : ℝ) ^ 2 := by
    ext k; rw [ctx_n_cast, ctx_N_cast]; field_simp [(ctx_M_pos c k).ne']
  rw [hEq]
  exact tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp (ctx_M_top c)))

private lemma ctx_wMin_eq (c : CounterexampleM4Ctx) (k : ℕ) : wMin (c.W k) = 1 / 2 := by
  have hN0 : 0 < c.N k := by have := (ctx_n_lt_N c k).2; omega
  refine le_antisymm ((wMin_le (c.W k) (⟨0, hN0⟩ : Fin (c.N k))).trans_eq (c.hW_eq k _)) ?_
  rw [wMin_def]
  refine le_csInf ⟨(c.W k (⟨0, hN0⟩ : Fin (c.N k)) : ℝ), ⟨0, hN0⟩, rfl⟩ ?_
  rintro _ ⟨i, rfl⟩; exact le_of_eq (c.hW_eq k i).symm

private lemma ctx_wMax_eq (c : CounterexampleM4Ctx) (k : ℕ) : wMax (c.W k) = 1 / 2 := by
  have hN0 : 0 < c.N k := by have := (ctx_n_lt_N c k).2; omega
  refine le_antisymm ?_ ((le_wMax (c.W k) (⟨0, hN0⟩ : Fin (c.N k))).trans' (c.hW_eq k _).ge)
  rw [wMax_def]
  refine csSup_le ⟨(c.W k (⟨0, hN0⟩ : Fin (c.N k)) : ℝ), ⟨0, hN0⟩, rfl⟩ ?_
  rintro _ ⟨i, rfl⟩; exact le_of_eq (c.hW_eq k i)

private lemma ctx_rho (c : CounterexampleM4Ctx) (k : ℕ) (S : Finset (Fin (c.N k))) :
    1 < c.ρ k S ∧ ∀ e ∈ subHyperedges 4 S, c.ρ k S * (rankOneProb (m := 4) (c.W k) e : ℝ) ≤ 1 := by
  refine ⟨by rw [c.hρ_eq]; linarith only [div_pos zero_lt_one (ctx_n_pos c k)], fun e _ ↦ ?_⟩
  rw [coe_rankOneProb, Finset.prod_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.prod_const,
    card_coe_hyperedge, c.hρ_eq]
  have hn1 : (1 : ℝ) ≤ (c.n k : ℝ) := by exact_mod_cast (by have := ctx_n_ge c k; omega : 1 ≤ c.n k)
  have hle2 : 1 + 1 / (c.n k : ℝ) ≤ 2 := by
    linarith only [div_le_one_of_le₀ hn1 (ctx_n_pos c k).le]
  nlinarith only [hle2]

private lemma ctx_exp_eval (c : CounterexampleM4Ctx) (k : ℕ) (D : Finset (Fin (c.N k))) :
    nullExpectedEdges (rankOneProb (m := 4) (c.W k)) D = (D.card.choose 4 : ℝ) / 16 := by
  rw [nullExpectedEdges_def]
  have hterm : ∀ e ∈ subHyperedges 4 D, (rankOneProb (m := 4) (c.W k) e : ℝ) = 1 / 16 := by
    intro e _
    rw [coe_rankOneProb, Finset.prod_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.prod_const,
      card_coe_hyperedge]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_subHyperedges, nsmul_eq_mul]; ring

private lemma ctx_plantedProb_le (c : CounterexampleM4Ctx) (k : ℕ) (e : Hyperedge 4 (c.N k)) :
    (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ) ≤
      c.ρ k (c.S₀ k) * (rankOneProb (m := 4) (c.W k) e : ℝ) := by
  have hρ := ctx_rho c k (c.S₀ k)
  by_cases heS : (e : Finset (Fin (c.N k))) ⊆ c.S₀ k
  · rw [coe_plantedProb_of_subset _ _ _ heS (by linarith only [hρ.1])
      (hρ.2 e (mem_subHyperedges_iff.mpr heS))]
  · rw [coe_plantedProb_of_not_subset _ _ _ heS]
    exact le_mul_of_one_le_left (unitInterval.nonneg _) hρ.1.le

private lemma ctx_plantedProb_ge (c : CounterexampleM4Ctx) (k : ℕ) (e : Hyperedge 4 (c.N k)) :
    (rankOneProb (m := 4) (c.W k) e : ℝ) ≤
      (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ) := by
  have hρ := ctx_rho c k (c.S₀ k)
  by_cases heS : (e : Finset (Fin (c.N k))) ⊆ c.S₀ k
  · rw [coe_plantedProb_of_subset _ _ _ heS (by linarith only [hρ.1])
      (hρ.2 e (mem_subHyperedges_iff.mpr heS))]
    exact le_mul_of_one_le_left (unitInterval.nonneg _) hρ.1.le
  · rw [coe_plantedProb_of_not_subset _ _ _ heS]

private lemma ctx_choose_N_ge (c : CounterexampleM4Ctx) (k : ℕ) :
    (c.N k : ℝ) ^ 4 / 48 ≤ ((c.N k).choose 4 : ℝ) := by
  have hMr := ctx_M_rge c k
  have hN4 : 4 ≤ c.N k := (ctx_n_lt_N c k).1.trans (ctx_n_lt_N c k).2.le
  have h1 : (1 / 2 : ℝ) ≤ 1 - 6 / (c.N k : ℝ) := by
    have hN12 : (12 : ℝ) ≤ (c.N k : ℝ) := by
      rw [ctx_N_cast]; exact (by norm_num : (12 : ℝ) ≤ 10000).trans
        (hMr.trans (le_self_pow₀ (by linarith only [hMr]) (by decide : 4 ≠ 0)))
    have h6 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by norm_num) hN12
    linarith only [h6]
  have hN_nn : (0 : ℝ) ≤ (c.N k : ℝ) ^ 4 / 24 :=
    div_nonneg (pow_nonneg (ctx_N_pos c k).le 4) (by norm_num)
  have h2 := (mul_le_mul_of_nonneg_left h1 hN_nn).trans (choose_4_bounds_m4 hN4).1
  linarith only [h2]

private lemma ctx_E_univ_bounds (c : CounterexampleM4Ctx) (k : ℕ) :
    nullExpectedEdges (rankOneProb (m := 4) (c.W k)) Finset.univ ≤
      nullExpectedEdges (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)))
        Finset.univ ∧
    nullExpectedEdges (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)))
        Finset.univ ≤
      (1 + 1 / (c.M k : ℝ) ^ 4) *
        nullExpectedEdges (rankOneProb (m := 4) (c.W k)) Finset.univ := by
  let p := rankOneProb (m := 4) (c.W k)
  refine ⟨?_, ?_⟩
  · rw [nullExpectedEdges_def, nullExpectedEdges_def]
    exact Finset.sum_le_sum fun e _ ↦ ctx_plantedProb_ge c k e
  · rw [nullExpectedEdges_def, nullExpectedEdges_def]
    have hρ := ctx_rho c k (c.S₀ k)
    have hsum_diff :
        ∑ e ∈ subHyperedges 4 (Finset.univ : Finset (Fin (c.N k))),
          (plantedProb p (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ) =
        ∑ e ∈ subHyperedges 4 (Finset.univ : Finset (Fin (c.N k))), (p e : ℝ) +
        ∑ e ∈ subHyperedges 4 (c.S₀ k), ((c.ρ k (c.S₀ k) - 1) * (p e : ℝ)) := by
      have hsub_s : subHyperedges 4 (c.S₀ k) ⊆
          subHyperedges 4 (Finset.univ : Finset (Fin (c.N k))) :=
        fun e _ ↦ mem_subHyperedges_iff.mpr (Finset.subset_univ _)
      rw [← Finset.sum_sdiff hsub_s, ← Finset.sum_sdiff hsub_s]
      have hrest :
          ∑ e ∈ subHyperedges 4 (Finset.univ : Finset (Fin (c.N k))) \ subHyperedges 4 (c.S₀ k),
            (plantedProb p (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ) =
          ∑ e ∈ subHyperedges 4 (Finset.univ : Finset (Fin (c.N k))) \ subHyperedges 4 (c.S₀ k),
            (p e : ℝ) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hnotS : ¬(e : Finset (Fin (c.N k))) ⊆ c.S₀ k := fun hsub ↦
          (Finset.mem_sdiff.mp he).2 (mem_subHyperedges_iff.mpr hsub)
        exact coe_plantedProb_of_not_subset p (c.S₀ k) (c.ρ k (c.S₀ k)) hnotS
      have hS :
          ∑ e ∈ subHyperedges 4 (c.S₀ k), (plantedProb p (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ) =
          ∑ e ∈ subHyperedges 4 (c.S₀ k), (p e : ℝ) +
          ∑ e ∈ subHyperedges 4 (c.S₀ k), ((c.ρ k (c.S₀ k) - 1) * (p e : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [coe_plantedProb_of_subset _ _ _ (mem_subHyperedges_iff.mp he)
          (by linarith only [hρ.1]) (hρ.2 e he)]
        ring
      rw [hrest, hS]; ring
    rw [hsum_diff]
    have hS_bd : ∑ e ∈ subHyperedges 4 (c.S₀ k), ((c.ρ k (c.S₀ k) - 1) * (p e : ℝ)) ≤
        (1 / (c.M k : ℝ) ^ 4) *
          ∑ e ∈ subHyperedges 4 (Finset.univ : Finset (Fin (c.N k))), (p e : ℝ) := by
      have hS_le : ∑ e ∈ subHyperedges 4 (c.S₀ k), ((c.ρ k (c.S₀ k) - 1) * (p e : ℝ)) =
          (1 / (c.M k : ℝ) ^ 2) * (((c.n k).choose 4 : ℝ) / 16) := by
        have h1 : c.ρ k (c.S₀ k) - 1 = 1 / (c.M k : ℝ) ^ 2 := by
          rw [c.hρ_eq, ctx_n_cast]; ring
        rw [← Finset.mul_sum, h1, ← nullExpectedEdges_def, ctx_exp_eval, c.hS₀_card]
      have hMk := ctx_M_pos c k; have hMr := ctx_M_rge c k
      have hn_le_ch : ((c.n k).choose 4 : ℝ) ≤ (c.M k : ℝ) ^ 8 / 24 := by
        have h1 := (choose_4_bounds_m4 (ctx_n_lt_N c k).1).2
        rwa [ctx_n_cast, show ((c.M k : ℝ) ^ 2) ^ 4 = (c.M k : ℝ) ^ 8 by ring] at h1
      have hN_ge_ch : (c.M k : ℝ) ^ 16 / 48 ≤ ((c.N k).choose 4 : ℝ) := by
        have h2 := ctx_choose_N_ge c k
        rw [ctx_N_cast] at h2
        linarith only [h2, show ((c.M k : ℝ) ^ 4) ^ 4 / 48 = (c.M k : ℝ) ^ 16 / 48 by ring]
      have hV_eq : ∑ e ∈ subHyperedges 4 (Finset.univ : Finset (Fin (c.N k))), (p e : ℝ) =
          ((c.N k).choose 4 : ℝ) / 16 := by
        rw [← nullExpectedEdges_def, ctx_exp_eval, Finset.card_univ, Fintype.card_fin]
      rw [hS_le, hV_eq]
      have hM2_nn : (0 : ℝ) ≤ 1 / (c.M k : ℝ) ^ 2 := div_nonneg zero_le_one (pow_nonneg hMk.le 2)
      have hM4_nn : (0 : ℝ) ≤ 1 / (c.M k : ℝ) ^ 4 := div_nonneg zero_le_one (pow_nonneg hMk.le 4)
      have hleft :
          (1 / (c.M k : ℝ) ^ 2) * (((c.n k).choose 4 : ℝ) / 16) ≤ (c.M k : ℝ) ^ 6 / 384 := by
        calc (1 / (c.M k : ℝ) ^ 2) * (((c.n k).choose 4 : ℝ) / 16)
            ≤ (1 / (c.M k : ℝ) ^ 2) * (((c.M k : ℝ) ^ 8 / 24) / 16) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn_le_ch (by norm_num)) hM2_nn
          _ = (c.M k : ℝ) ^ 6 / 384 := by field_simp [hMk.ne']; ring
      have hright : (c.M k : ℝ) ^ 12 / 768 ≤
          (1 / (c.M k : ℝ) ^ 4) * (((c.N k).choose 4 : ℝ) / 16) := by
        calc (c.M k : ℝ) ^ 12 / 768
            = (1 / (c.M k : ℝ) ^ 4) * (((c.M k : ℝ) ^ 16 / 48) / 16) := by
              field_simp [hMk.ne']; ring
          _ ≤ (1 / (c.M k : ℝ) ^ 4) * (((c.N k).choose 4 : ℝ) / 16) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN_ge_ch (by norm_num)) hM4_nn
      have hM6_le_M12 : (c.M k : ℝ) ^ 6 / 384 ≤ (c.M k : ℝ) ^ 12 / 768 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        have hM6 : (2 : ℝ) ≤ (c.M k : ℝ) ^ 6 := by
          calc (2 : ℝ) ≤ 10000 := by norm_num
            _ ≤ (c.M k : ℝ) := hMr
            _ ≤ (c.M k : ℝ) ^ 6 := le_self_pow₀ (by linarith only [hMr]) (by decide : 6 ≠ 0)
        calc (c.M k : ℝ) ^ 6 * 768 = (c.M k : ℝ) ^ 6 * (2 * 384) := by ring
          _ ≤ (c.M k : ℝ) ^ 6 * ((c.M k : ℝ) ^ 6 * 384) := by nlinarith only [pow_pos hMk 6, hM6]
          _ = (c.M k : ℝ) ^ 12 * 384 := by ring
      exact hleft.trans (hM6_le_M12.trans hright)
    linarith only [hS_bd]

private lemma ctx_E_cut_bounds (c : CounterexampleM4Ctx) (k : ℕ) (D : Finset (Fin (c.N k))) :
    nullExpectedOddCut (rankOneProb (m := 4) (c.W k)) D ≤
      ∑ e ∈ oddCutHyperedges 4 D,
        (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ) ∧
    ∑ e ∈ oddCutHyperedges 4 D,
        (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ) ≤
      (1 + 1 / (c.M k : ℝ) ^ 2) * nullExpectedOddCut (rankOneProb (m := 4) (c.W k)) D := by
  refine ⟨?_, ?_⟩
  · rw [nullExpectedOddCut_def]; exact Finset.sum_le_sum fun e _ ↦ ctx_plantedProb_ge c k e
  · rw [nullExpectedOddCut_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    calc (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ)
        ≤ c.ρ k (c.S₀ k) * (rankOneProb (m := 4) (c.W k) e : ℝ) := ctx_plantedProb_le c k e
      _ = (1 + 1 / (c.M k : ℝ) ^ 2) * (rankOneProb (m := 4) (c.W k) e : ℝ) := by
          rw [c.hρ_eq, ctx_n_cast]

private lemma ctx_exp_cut_bounds (c : CounterexampleM4Ctx) (k : ℕ) (D : Finset (Fin (c.N k)))
    (hD4 : 4 ≤ D.card) (hDn : D.card ≤ c.n k) :
    (4 * (D.card : ℝ) * ((c.N k - D.card : ℕ) : ℝ) ^ 3 / 24) *
      (1 - 16 / ((c.N k - D.card : ℕ) : ℝ)) * (1 / 16 : ℝ) ≤
      nullExpectedOddCut (rankOneProb (m := 4) (c.W k)) D ∧
    nullExpectedOddCut (rankOneProb (m := 4) (c.W k)) D ≤
      idealOddCutWeightSum 4 (c.W k) D := by
  have h2n := ctx_2n_le_N c k
  exact nullExpectedOddCut_const_half_m4 (c.W k) (c.hW_eq k) hD4 (by omega)

private lemma ctx_muV_pos (c : CounterexampleM4Ctx) (k : ℕ) :
    0 < nullExpectedEdges (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)))
      Finset.univ := by
  refine lt_of_lt_of_le ?_ (ctx_E_univ_bounds c k).1
  have hN4 : 4 ≤ c.N k := (ctx_n_lt_N c k).1.trans (ctx_n_lt_N c k).2.le
  rw [ctx_exp_eval, Finset.card_univ, Fintype.card_fin]
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos hN4)) (by norm_num)

private lemma ctx_muC_pos (c : CounterexampleM4Ctx) (k : ℕ) (D : Finset (Fin (c.N k)))
    (hD4 : 4 ≤ D.card) (hDn : D.card ≤ c.n k) :
    0 < ∑ e ∈ oddCutHyperedges 4 D,
      (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ) := by
  refine lt_of_lt_of_le ?_ (ctx_E_cut_bounds c k D).1
  have hDc_ge : (c.N k : ℝ) / 2 ≤ ((c.N k - D.card : ℕ) : ℝ) := by
    rw [Nat.cast_sub (hDn.trans (ctx_n_lt_N c k).2.le)]
    have hDn_r : (D.card : ℝ) ≤ (c.n k : ℝ) := Nat.cast_le.mpr hDn
    have hnN2 : 2 * (c.n k : ℝ) ≤ (c.N k : ℝ) := by exact_mod_cast ctx_2n_le_N c k
    linarith only [hDn_r, hnN2]
  have h16 : (1 / 2 : ℝ) ≤ 1 - 16 / ((c.N k - D.card : ℕ) : ℝ) := by
    have hMr := ctx_M_rge c k
    have hN_ge : (64 : ℝ) ≤ (c.N k : ℝ) := by
      rw [ctx_N_cast]; exact (by norm_num : (64 : ℝ) ≤ 10000).trans
        (hMr.trans (le_self_pow₀ (by linarith only [hMr]) (by decide : 4 ≠ 0)))
    have hDc32 : (32 : ℝ) ≤ ((c.N k - D.card : ℕ) : ℝ) := by linarith only [hDc_ge, hN_ge]
    have hd16 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) (by norm_num) hDc32
    linarith only [hd16]
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDc_pos : (0 : ℝ) < ((c.N k - D.card : ℕ) : ℝ) := by
    have hNp := ctx_N_pos c k; linarith only [hDc_ge, hNp]
  have hterm_pos : 0 < (4 * (D.card : ℝ) * ((c.N k - D.card : ℕ) : ℝ) ^ 3 / 24) *
      (1 - 16 / ((c.N k - D.card : ℕ) : ℝ)) * (1 / 16 : ℝ) := by
    have h1 : 0 < 4 * (D.card : ℝ) * ((c.N k - D.card : ℕ) : ℝ) ^ 3 / 24 :=
      div_pos (mul_pos (mul_pos (by norm_num) hD_pos) (pow_pos hDc_pos 3)) (by norm_num)
    exact mul_pos (mul_pos h1 (by linarith only [h16])) (by norm_num)
  exact hterm_pos.trans_le (ctx_exp_cut_bounds c k D hD4 hDn).1

private lemma ctx_bad1_tendsto (c : CounterexampleM4Ctx) :
    Filter.Tendsto
      (fun k ↦ (plantedMeasure (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k))).real
        {ω | |subEdgeCount Finset.univ ω /
          nullExpectedEdges (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)))
            Finset.univ - 1| > 1 / (128 * (c.n k : ℝ))})
      Filter.atTop (nhds 0) := by
  have hbound : ∀ k,
      (plantedMeasure (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k))).real
        {ω | |subEdgeCount Finset.univ ω /
          nullExpectedEdges (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)))
            Finset.univ - 1| > 1 / (128 * (c.n k : ℝ))} ≤
        2 * Real.exp (-(1 / 4096 : ℝ) * (c.M k : ℝ) ^ 4) := by
    intro k
    have hMk := ctx_M_pos c k; have hMr := ctx_M_rge c k; have hn_pos := ctx_n_pos c k
    let μV := nullExpectedEdges
      (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k))) Finset.univ
    have hμV : 0 < μV := ctx_muV_pos c k
    let δV : ℝ := 1 / (128 * (c.n k : ℝ))
    have hδV0 : 0 < δV := div_pos zero_lt_one (mul_pos (by norm_num) hn_pos)
    have hδV1 : δV < 1 := by
      dsimp [δV]; rw [div_lt_one (mul_pos (by norm_num) hn_pos), ctx_n_cast]; nlinarith only [hMr]
    have hμV_eq : ∑ e ∈ subHyperedges 4 (Finset.univ : Finset (Fin (c.N k))),
        (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ) = μV := by
      simp only [μV, nullExpectedEdges_def]
    have hch := plantedMeasure_real_abs_sum_div_sub_one_gt_le
      (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k))
      (subHyperedges 4 Finset.univ) hμV_eq hμV hδV0 hδV1
    simp_rw [← subEdgeCount_def] at hch
    have hμV_ge : (c.M k : ℝ) ^ 16 / 768 ≤ μV := by
      refine le_trans ?_ (ctx_E_univ_bounds c k).1
      rw [ctx_exp_eval, Finset.card_univ, Fintype.card_fin]
      have h2 := ctx_choose_N_ge c k
      rw [ctx_N_cast] at h2
      linarith only [h2, show ((c.M k : ℝ) ^ 4) ^ 4 / 48 / 16 = (c.M k : ℝ) ^ 16 / 768 by ring]
    have hkl_pos_ge : δV ^ 2 / 3 ≤ klRate δV := by
      have h1 := bernstein_rate_le_klRate hδV0.le
      have hden : 2 * (1 + δV / 3) ≤ 3 := by linarith only [hδV1]
      exact (div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos (by norm_num) (by linarith only [hδV0])) hden).trans h1
    have hkl_neg_ge : δV ^ 2 / 3 ≤ klRate (-δV) :=
      (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)).trans
        (sq_div_two_le_klRate_neg hδV0.le hδV1)
    have hprod : (1 / 4096 : ℝ) * (c.M k : ℝ) ^ 4 ≤ μV * min (klRate δV) (klRate (-δV)) := by
      have hδsq : δV ^ 2 / 3 = 1 / (49152 * (c.M k : ℝ) ^ 4) := by
        dsimp [δV]; rw [ctx_n_cast]; ring
      have hmin_kl : 1 / (49152 * (c.M k : ℝ) ^ 4) ≤ min (klRate δV) (klRate (-δV)) :=
        hδsq ▸ le_min hkl_pos_ge hkl_neg_ge
      have hmin_nn : 0 ≤ 1 / (49152 * (c.M k : ℝ) ^ 4) :=
        div_nonneg zero_le_one (mul_nonneg (by norm_num) (pow_nonneg hMk.le 4))
      have h1 := mul_le_mul hμV_ge hmin_kl hmin_nn hμV.le
      have halg : ((c.M k : ℝ) ^ 16 / 768) * (1 / (49152 * (c.M k : ℝ) ^ 4)) =
          (c.M k : ℝ) ^ 12 / 37748736 := by field_simp [hMk.ne']; ring
      have h2 : (1 / 4096 : ℝ) * (c.M k : ℝ) ^ 4 ≤ (c.M k : ℝ) ^ 12 / 37748736 := by
        rw [le_div_iff₀ (by norm_num)]
        have hM8' : (9216 : ℝ) ≤ (c.M k : ℝ) ^ 8 :=
          (by norm_num : (9216 : ℝ) ≤ 10000).trans
            (hMr.trans (le_self_pow₀ (by linarith only [hMr]) (by decide : 8 ≠ 0)))
        calc (1 / 4096 : ℝ) * (c.M k : ℝ) ^ 4 * 37748736 = 9216 * (c.M k : ℝ) ^ 4 := by ring
          _ ≤ (c.M k : ℝ) ^ 8 * (c.M k : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right hM8' (pow_nonneg hMk.le 4)
          _ = (c.M k : ℝ) ^ 12 := by ring
      exact h2.trans (halg ▸ h1)
    have h1 : Real.exp (-μV * klRate δV) ≤ Real.exp (-(1 / 4096 : ℝ) * (c.M k : ℝ) ^ 4) := by
      refine Real.exp_le_exp.mpr ?_
      have hmn := mul_le_mul_of_nonneg_left (min_le_left (klRate δV) (klRate (-δV))) hμV.le
      linarith only [hprod, hmn]
    have h2 : Real.exp (-μV * klRate (-δV)) ≤ Real.exp (-(1 / 4096 : ℝ) * (c.M k : ℝ) ^ 4) := by
      refine Real.exp_le_exp.mpr ?_
      have hmn := mul_le_mul_of_nonneg_left (min_le_right (klRate δV) (klRate (-δV))) hμV.le
      linarith only [hprod, hmn]
    exact hch.trans (by linarith only [h1, h2])
  have hexp_tend :
      Filter.Tendsto (fun k ↦ 2 * Real.exp (-(1 / 4096 : ℝ) * (c.M k : ℝ) ^ 4))
        Filter.atTop (nhds 0) := by
    have hpow : Tendsto (fun k ↦ (c.M k : ℝ) ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp (ctx_M_top c))
    have hneg : Tendsto (fun k ↦ -(1 / 4096 : ℝ) * (c.M k : ℝ) ^ 4) atTop atBot := by
      have h1 : Tendsto (fun k ↦ -((1 / 4096 : ℝ) * (c.M k : ℝ) ^ 4)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4096))
      simpa only [neg_mul] using h1
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hbound hexp_tend

private lemma ctx_bad2_tendsto (c : CounterexampleM4Ctx) :
    Filter.Tendsto
      (fun k ↦ (plantedMeasure (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k))).real
        {ω | ∃ D : Finset (Fin (c.N k)), 4 ≤ D.card ∧ D.card ≤ c.n k ∧
          |oddCutEdgeCount D ω /
            (∑ e ∈ oddCutHyperedges 4 D,
              (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ)) - 1| >
            1 / (128 * (c.n k : ℝ))})
      Filter.atTop (nhds 0) := by
  let P_S := fun k ↦ plantedMeasure (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k))
  let μC := fun k (D : Finset (Fin (c.N k))) ↦
    ∑ e ∈ oddCutHyperedges 4 D,
      (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ)
  let qC : ℕ → ℝ := fun k ↦ Real.exp 1 * (c.N k : ℝ) * Real.exp (-(c.M k : ℝ) ^ 2)
  have hqC_tend : Tendsto qC Filter.atTop (nhds 0) := by
    have hle : ∀ k, qC k ≤ Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (c.M k : ℝ) ^ 2) := fun k ↦ by
      have hMk := ctx_M_pos c k; have hMr := ctx_M_rge c k
      have hN_le_exp : (c.N k : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * (c.M k : ℝ) ^ 2) := by
        have hM4 : (c.M k : ℝ) ^ 4 ≤ Real.exp (c.M k : ℝ) ^ 4 :=
          pow_le_pow_left₀ hMk.le (by linarith only [Real.add_one_le_exp (c.M k : ℝ)]) 4
        rw [← Real.exp_nat_mul] at hM4
        have hexp_le : (4 : ℝ) * (c.M k : ℝ) ≤ (1 / 2 : ℝ) * (c.M k : ℝ) ^ 2 := by
          nlinarith only [hMr]
        rw [ctx_N_cast]
        exact hM4.trans (Real.exp_le_exp.mpr hexp_le)
      calc qC k = Real.exp 1 * ((c.N k : ℝ) * Real.exp (-(c.M k : ℝ) ^ 2)) := by dsimp [qC]; ring
        _ ≤ Real.exp 1 * (Real.exp ((1 / 2 : ℝ) * (c.M k : ℝ) ^ 2) *
              Real.exp (-(c.M k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN_le_exp
              (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (c.M k : ℝ) ^ 2) := by
            rw [← Real.exp_add]; congr 2; ring
    have hpow : Tendsto (fun k ↦ (c.M k : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp (ctx_M_top c))
    have hneg : Tendsto (fun k ↦ -(1 / 2 : ℝ) * (c.M k : ℝ) ^ 2) atTop atBot := by
      have h1 : Tendsto (fun k ↦ -((1 / 2 : ℝ) * (c.M k : ℝ) ^ 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      simpa only [neg_mul] using h1
    have hlim : Tendsto (fun k ↦ Real.exp 1 * Real.exp (-(1 / 2 : ℝ) * (c.M k : ℝ) ^ 2))
        atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (Real.exp 1)
    exact squeeze_zero (fun k ↦ mul_nonneg (mul_nonneg (Real.exp_pos 1).le
      (ctx_N_pos c k).le) (Real.exp_pos _).le) hle hlim
  have hsum_tend : Tendsto (fun k ↦ 2 * ((qC k) ^ 4 / (1 - qC k))) atTop (nhds 0) := by
    have h1 : Tendsto (fun k ↦ (qC k) ^ 4) atTop (nhds 0) := by simpa using hqC_tend.pow 4
    have h2 : Tendsto (fun k ↦ 1 - qC k) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hqC_tend
    simpa using (h1.div h2 one_ne_zero).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_tend
  filter_upwards [hqC_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    k hq_half
  have hMk := ctx_M_pos c k; have hMr := ctx_M_rge c k; have hn_pos := ctx_n_pos c k
  have hsub_u :
      {ω : HypergraphSample 4 (c.N k) | ∃ D : Finset (Fin (c.N k)), 4 ≤ D.card ∧ D.card ≤ c.n k ∧
        |oddCutEdgeCount D ω / μC k D - 1| > 1 / (128 * (c.n k : ℝ))} ⊆
      ⋃ j ∈ Finset.Icc 4 (c.n k),
        ⋃ D ∈ (Finset.univ : Finset (Fin (c.N k))).powersetCard j,
          {ω | |oddCutEdgeCount D ω / μC k D - 1| > 1 / (128 * (c.n k : ℝ))} := by
    intro ω ⟨D, hD4, hDn, hbad⟩
    exact Set.mem_iUnion.mpr ⟨D.card, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hD4, hDn⟩,
      Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, rfl⟩, hbad⟩⟩⟩⟩
  calc (P_S k).real {ω | ∃ D : Finset (Fin (c.N k)), 4 ≤ D.card ∧ D.card ≤ c.n k ∧
          |oddCutEdgeCount D ω / μC k D - 1| > 1 / (128 * (c.n k : ℝ))}
      ≤ (P_S k).real
          (⋃ j ∈ Finset.Icc 4 (c.n k),
            ⋃ D ∈ (Finset.univ : Finset (Fin (c.N k))).powersetCard j,
              {ω | |oddCutEdgeCount D ω / μC k D - 1| > 1 / (128 * (c.n k : ℝ))}) :=
        measureReal_mono hsub_u (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.Icc 4 (c.n k),
          ∑ D ∈ (Finset.univ : Finset (Fin (c.N k))).powersetCard j,
            (P_S k).real {ω | |oddCutEdgeCount D ω / μC k D - 1| > 1 / (128 * (c.n k : ℝ))} :=
        (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.Icc 4 (c.n k),
          ∑ _D ∈ (Finset.univ : Finset (Fin (c.N k))).powersetCard j,
            2 * Real.exp (-(j : ℝ) * (c.M k : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun D hD ↦ ?_
        rcases Finset.mem_Icc.mp hj with ⟨hj4, hjn⟩
        have hDj : D.card = j := (Finset.mem_powersetCard.mp hD).2
        have hD4 : 4 ≤ D.card := hDj ▸ hj4
        have hDn : D.card ≤ c.n k := hDj ▸ hjn
        let δC : ℝ := 1 / (128 * (c.n k : ℝ))
        have hδC0 : 0 < δC := div_pos zero_lt_one (mul_pos (by norm_num) hn_pos)
        have hδC1 : δC < 1 := by
          dsimp [δC]; rw [div_lt_one (mul_pos (by norm_num) hn_pos), ctx_n_cast]
          nlinarith only [hMr]
        have hch := plantedMeasure_real_abs_sum_div_sub_one_gt_le
          (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k))
          (oddCutHyperedges 4 D) rfl (ctx_muC_pos c k D hD4 hDn) hδC0 hδC1
        simp_rw [← oddCutEdgeCount_def] at hch
        have hμC_ge : (D.card : ℝ) * (c.M k : ℝ) ^ 12 / 1536 ≤ μC k D := by
          refine le_trans ?_ (ctx_E_cut_bounds c k D).1
          have hDc_ge : (c.N k : ℝ) / 2 ≤ ((c.N k - D.card : ℕ) : ℝ) := by
            rw [Nat.cast_sub (hDn.trans (ctx_n_lt_N c k).2.le)]
            have hDn_r : (D.card : ℝ) ≤ (c.n k : ℝ) := Nat.cast_le.mpr hDn
            have hnN2 : 2 * (c.n k : ℝ) ≤ (c.N k : ℝ) := by exact_mod_cast ctx_2n_le_N c k
            linarith only [hDn_r, hnN2]
          have h16 : (1 / 2 : ℝ) ≤ 1 - 16 / ((c.N k - D.card : ℕ) : ℝ) := by
            have hN_ge : (64 : ℝ) ≤ (c.N k : ℝ) := by
              rw [ctx_N_cast]; exact (by norm_num : (64 : ℝ) ≤ 10000).trans
                (hMr.trans (le_self_pow₀ (by linarith only [hMr]) (by decide : 4 ≠ 0)))
            have hDc32 : (32 : ℝ) ≤ ((c.N k - D.card : ℕ) : ℝ) := by linarith only [hDc_ge, hN_ge]
            have hd16 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16)
              (by norm_num) hDc32
            linarith only [hd16]
          have hpow3 : (c.M k : ℝ) ^ 12 / 8 ≤ ((c.N k - D.card : ℕ) : ℝ) ^ 3 := by
            have h1 : (c.M k : ℝ) ^ 4 / 2 ≤ ((c.N k - D.card : ℕ) : ℝ) := by
              rw [← ctx_N_cast]; exact hDc_ge
            have h2 := pow_le_pow_left₀ (div_nonneg (pow_nonneg hMk.le 4) (by norm_num)) h1 3
            linarith only [h2, show ((c.M k : ℝ) ^ 4 / 2) ^ 3 = (c.M k : ℝ) ^ 12 / 8 by ring]
          have hD_nn : 0 ≤ (D.card : ℝ) := Nat.cast_nonneg _
          have hDc_nn : 0 ≤ ((c.N k - D.card : ℕ) : ℝ) := Nat.cast_nonneg _
          calc (D.card : ℝ) * (c.M k : ℝ) ^ 12 / 1536
              = (4 * (D.card : ℝ) * ((c.M k : ℝ) ^ 12 / 8) / 24) * (1 / 2) * (1 / 16) := by ring
            _ ≤ (4 * (D.card : ℝ) * ((c.N k - D.card : ℕ) : ℝ) ^ 3 / 24) *
                  (1 - 16 / ((c.N k - D.card : ℕ) : ℝ)) * (1 / 16 : ℝ) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ h16 (by norm_num) ?_) (by norm_num)
                · exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow3 (mul_nonneg (by norm_num) hD_nn)) (by norm_num)
                · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD_nn)
                    (pow_nonneg hDc_nn 3)) (by norm_num)
            _ ≤ nullExpectedOddCut (rankOneProb (m := 4) (c.W k)) D :=
                (ctx_exp_cut_bounds c k D hD4 hDn).1
        have hkl_pos_ge : δC ^ 2 / 3 ≤ klRate δC := by
          have h1 := bernstein_rate_le_klRate hδC0.le
          have hden : 2 * (1 + δC / 3) ≤ 3 := by linarith only [hδC1]
          exact (div_le_div_of_nonneg_left (sq_nonneg _)
            (mul_pos (by norm_num) (by linarith only [hδC0])) hden).trans h1
        have hkl_neg_ge : δC ^ 2 / 3 ≤ klRate (-δC) :=
          (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by norm_num)).trans
            (sq_div_two_le_klRate_neg hδC0.le hδC1)
        have hprod : (j : ℝ) * (c.M k : ℝ) ^ 2 ≤ μC k D * min (klRate δC) (klRate (-δC)) := by
          have hδsq : δC ^ 2 / 3 = 1 / (49152 * (c.M k : ℝ) ^ 4) := by
            dsimp [δC]; rw [ctx_n_cast]; ring
          have hmin_kl : 1 / (49152 * (c.M k : ℝ) ^ 4) ≤ min (klRate δC) (klRate (-δC)) :=
            hδsq ▸ le_min hkl_pos_ge hkl_neg_ge
          have hmin_nn : 0 ≤ 1 / (49152 * (c.M k : ℝ) ^ 4) :=
            div_nonneg zero_le_one (mul_nonneg (by norm_num) (pow_nonneg hMk.le 4))
          have h1 := mul_le_mul hμC_ge hmin_kl hmin_nn (ctx_muC_pos c k D hD4 hDn).le
          have halg : ((D.card : ℝ) * (c.M k : ℝ) ^ 12 / 1536) *
              (1 / (49152 * (c.M k : ℝ) ^ 4)) = (j : ℝ) * (c.M k : ℝ) ^ 8 / 75497472 := by
            rw [hDj]; field_simp [hMk.ne']; ring
          have hM6_ge : (75497472 : ℝ) ≤ (c.M k : ℝ) ^ 6 := by
            have hM2 : (100000000 : ℝ) ≤ (c.M k : ℝ) ^ 2 := by nlinarith only [hMr]
            calc (75497472 : ℝ) ≤ 100000000 := by norm_num
              _ ≤ (c.M k : ℝ) ^ 2 := hM2
              _ ≤ (c.M k : ℝ) ^ 6 := by
                  have h1M : (1 : ℝ) ≤ (c.M k : ℝ) ^ 2 := by nlinarith only [hMr]
                  calc (c.M k : ℝ) ^ 2 = (c.M k : ℝ) ^ 2 * 1 := by ring
                    _ ≤ (c.M k : ℝ) ^ 2 * (c.M k : ℝ) ^ 4 :=
                        mul_le_mul_of_nonneg_left
                          (one_le_pow₀ (by linarith only [hMr])) (sq_nonneg _)
                    _ = (c.M k : ℝ) ^ 6 := by ring
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          have h2 : (j : ℝ) * (c.M k : ℝ) ^ 2 ≤ (j : ℝ) * (c.M k : ℝ) ^ 8 / 75497472 := by
            rw [le_div_iff₀ (by norm_num)]
            calc (j : ℝ) * (c.M k : ℝ) ^ 2 * 75497472
                ≤ (j : ℝ) * (c.M k : ℝ) ^ 2 * (c.M k : ℝ) ^ 6 :=
                  mul_le_mul_of_nonneg_left hM6_ge (mul_nonneg hj_nn (pow_nonneg hMk.le 2))
              _ = (j : ℝ) * (c.M k : ℝ) ^ 8 := by ring
          exact h2.trans (halg ▸ h1)
        have hμC_nn := (ctx_muC_pos c k D hD4 hDn).le
        have h1 : Real.exp (-μC k D * klRate δC) ≤ Real.exp (-(j : ℝ) * (c.M k : ℝ) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hmn := mul_le_mul_of_nonneg_left (min_le_left (klRate δC) (klRate (-δC))) hμC_nn
          linarith only [hprod, hmn]
        have h2 :
            Real.exp (-μC k D * klRate (-δC)) ≤ Real.exp (-(j : ℝ) * (c.M k : ℝ) ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hmn := mul_le_mul_of_nonneg_left (min_le_right (klRate δC) (klRate (-δC))) hμC_nn
          linarith only [hprod, hmn]
        exact hch.trans (by linarith only [h1, h2])
    _ = 2 * ∑ j ∈ Finset.Icc 4 (c.n k),
          ((c.N k).choose j : ℝ) * Real.exp (-(j : ℝ) * (c.M k : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]; ring
    _ ≤ 2 * ∑ j ∈ Finset.Icc 4 (c.n k), (qC k) ^ j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by norm_num)
        have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
        have hch := choose_le_mul_exp_div_pow (c.N k) hj1
        have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hN_exp_nn : (0 : ℝ) ≤ (c.N k : ℝ) * Real.exp 1 :=
          mul_nonneg (ctx_N_pos c k).le (Real.exp_pos 1).le
        have hdiv1 : ((c.N k : ℝ) * Real.exp 1 / (j : ℝ)) ^ j ≤
            ((c.N k : ℝ) * Real.exp 1) ^ j :=
          pow_le_pow_left₀ (div_nonneg hN_exp_nn (zero_le_one.trans hj_ge1))
            (div_le_self hN_exp_nn hj_ge1) j
        have hexp_j :
            Real.exp (-(j : ℝ) * (c.M k : ℝ) ^ 2) = (Real.exp (-(c.M k : ℝ) ^ 2)) ^ j := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        calc ((c.N k).choose j : ℝ) * Real.exp (-(j : ℝ) * (c.M k : ℝ) ^ 2)
            ≤ ((c.N k : ℝ) * Real.exp 1) ^ j * (Real.exp (-(c.M k : ℝ) ^ 2)) ^ j :=
              mul_le_mul (hch.trans hdiv1) (hexp_j.le) (Real.exp_pos _).le
                (pow_nonneg hN_exp_nn j)
          _ = (qC k) ^ j := by rw [← mul_pow]; dsimp [qC]; congr 1; ring
    _ ≤ 2 * ((qC k) ^ 4 / (1 - qC k)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Icc_le_of_lt_one (mul_nonneg (mul_nonneg
          (Real.exp_pos 1).le (ctx_N_pos c k).le) (Real.exp_pos _).le)
          (by linarith only [hq_half])) (by norm_num)

private lemma ctx_good_det (c : CounterexampleM4Ctx) (k : ℕ) (ω : HypergraphSample 4 (c.N k))
    (hV_ok : |subEdgeCount Finset.univ ω /
      nullExpectedEdges (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)))
        Finset.univ - 1| ≤ 1 / (128 * (c.n k : ℝ)))
    (hC_ok : ∀ D : Finset (Fin (c.N k)), 4 ≤ D.card → D.card ≤ c.n k →
      |oddCutEdgeCount D ω /
        (∑ e ∈ oddCutHyperedges 4 D,
          (plantedProb (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ)) - 1| ≤
        1 / (128 * (c.n k : ℝ)))
    (D : Finset (Fin (c.N k))) (hD4 : 4 ≤ D.card) (hDn : D.card ≤ c.n k) :
    c.ρ k (c.S₀ k) * nullExpectedEdges (rankOneProb (m := 4) (c.W k)) D ≤
      regAdaptiveEdgeEstimator D ω := by
  have hMk := ctx_M_pos c k; have hMr := ctx_M_rge c k; have hn_pos := ctx_n_pos c k
  have hN_pos := ctx_N_pos c k
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
  let p := rankOneProb (m := 4) (c.W k)
  let μV := nullExpectedEdges (plantedProb p (c.S₀ k) (c.ρ k (c.S₀ k))) Finset.univ
  let μC := fun D : Finset (Fin (c.N k)) ↦
    ∑ e ∈ oddCutHyperedges 4 D, (plantedProb p (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ)
  have hμV : 0 < μV := ctx_muV_pos c k
  have hμC : 0 < μC D := ctx_muC_pos c k D hD4 hDn
  let x0 : ℝ := (weightSum (c.W k) Finset.univ) ^ 4 / (24 : ℝ)
  let y0 : ℝ := idealOddCutWeightSum 4 (c.W k) D
  have hx0_eq : x0 = (c.N k : ℝ) ^ 4 / 384 := by
    dsimp [x0]
    rw [weightSum_def, Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hx0_pos : 0 < x0 := by rw [hx0_eq]; exact div_pos (pow_pos hN_pos 4) (by norm_num)
  have hWD_le : weightSum (c.W k) D ≤ weightSum (c.W k) Dᶜ := by
    have h1 : weightSum (c.W k) D = (D.card : ℝ) / 2 := by
      rw [weightSum_def, Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.sum_const,
        nsmul_eq_mul]; ring
    have h2 : weightSum (c.W k) Dᶜ = ((c.N k - D.card : ℕ) : ℝ) / 2 := by
      rw [weightSum_def, Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.sum_const,
        Finset.card_compl, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [h1, h2]
    have h2n := ctx_2n_le_N c k
    have hDN_le : D.card ≤ c.N k - D.card := by omega
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hDN_le) (by norm_num)
  have hideal := adaptiveRootDiff_ideal_eq_weightSum_pow_div_factorial (m := 4)
    (by decide) (c.W k) hWD_le
  have hfact4 : (4 : ℕ).factorial = 24 := by decide
  have hWD4 : (weightSum (c.W k) D) ^ 4 / (24 : ℝ) = (D.card : ℝ) ^ 4 / 384 := by
    rw [weightSum_def, Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.sum_const,
      nsmul_eq_mul]; ring
  have hideal' :
      (1 / (2 : ℝ) ^ 4) * (x0 ^ (1 / (4 : ℝ)) - (x0 - 2 * y0) ^ (1 / (4 : ℝ))) ^ 4 =
        (D.card : ℝ) ^ 4 / 384 := by
    simpa [x0, y0, hfact4, hWD4] using hideal
  have h2y0_lt : 2 * y0 < x0 := by
    have hD2 : 2 * D.card ≤ c.N k := by have := ctx_2n_le_N c k; omega
    have h1 : weightSum (c.W k) Dᶜ - weightSum (c.W k) D =
        ((c.N k - 2 * D.card : ℕ) : ℝ) / 2 := by
      rw [weightSum_def, weightSum_def, Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i),
        Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.sum_const, Finset.sum_const,
        Finset.card_compl, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      rw [Nat.cast_sub hD2, Nat.cast_sub (by omega : D.card ≤ c.N k)]; push_cast; ring
    have hpos_diff : 0 < (weightSum (c.W k) Dᶜ - weightSum (c.W k) D) ^ 4 / 24 := by
      rw [h1]
      have h2N : 0 < ((c.N k - 2 * D.card : ℕ) : ℝ) := by
        have h4n := ctx_4n_le_N c k; exact_mod_cast (by omega : 0 < c.N k - 2 * D.card)
      exact div_pos (pow_pos (div_pos h2N (by norm_num)) 4) (by norm_num)
    have hbinom := sub_pow_eq_add_pow_sub_two_mul_odd_sum (by decide : 1 ≤ 4)
      (weightSum (c.W k) Dᶜ) (weightSum (c.W k) D)
    have hadd : weightSum (c.W k) Dᶜ + weightSum (c.W k) D = weightSum (c.W k) Finset.univ := by
      rw [add_comm, weightSum_def, weightSum_def, weightSum_def]
      exact Finset.sum_add_sum_compl D (fun i ↦ (c.W k i : ℝ))
    have hsub_id : x0 - 2 * y0 = (weightSum (c.W k) Dᶜ - weightSum (c.W k) D) ^ 4 / 24 := by
      dsimp [x0, y0]; rw [idealOddCutWeightSum_def, hfact4, ← hadd]; linarith only [hbinom]
    linarith only [hsub_id, hpos_diff]
  have hx_upp : subEdgeCount Finset.univ ω ≤ (1 + 1 / (64 * (c.n k : ℝ))) * x0 := by
    have hV_le : subEdgeCount Finset.univ ω ≤ (1 + 1 / (128 * (c.n k : ℝ))) * μV :=
      (div_le_iff₀ hμV).mp (by linarith only [(abs_le.mp hV_ok).2])
    have hμV_le : μV ≤ (1 + 1 / (c.M k : ℝ) ^ 4) * x0 := by
      refine (ctx_E_univ_bounds c k).2.trans (mul_le_mul_of_nonneg_left ?_
        (add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg hMk.le 4))))
      rw [ctx_exp_eval, Finset.card_univ, Fintype.card_fin, hx0_eq]
      have hch4 := (choose_4_bounds_m4 ((ctx_n_lt_N c k).1.trans (ctx_n_lt_N c k).2.le)).2
      linarith only [hch4]
    have hprod : (1 + 1 / (128 * (c.n k : ℝ))) * (1 + 1 / (c.M k : ℝ) ^ 4) ≤
        1 + 1 / (64 * (c.n k : ℝ)) := by
      rw [ctx_n_cast]
      have h1 : (1 / (128 * (c.M k : ℝ) ^ 2)) * (1 / (c.M k : ℝ) ^ 4) ≤
          1 / (256 * (c.M k : ℝ) ^ 2) := by
        rw [one_div_mul_one_div]
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) (pow_pos hMk 2)) ?_
        have hM4 : (2 : ℝ) ≤ (c.M k : ℝ) ^ 4 :=
          (by norm_num : (2 : ℝ) ≤ 10000).trans
            (hMr.trans (le_self_pow₀ (by linarith only [hMr]) (by decide : 4 ≠ 0)))
        calc 256 * (c.M k : ℝ) ^ 2 = (128 * (c.M k : ℝ) ^ 2) * 2 := by ring
          _ ≤ (128 * (c.M k : ℝ) ^ 2) * (c.M k : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_left hM4 (mul_nonneg (by norm_num) (pow_nonneg hMk.le 2))
      have h2 : 1 / (c.M k : ℝ) ^ 4 ≤ 1 / (256 * (c.M k : ℝ) ^ 2) := by
        refine div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) (pow_pos hMk 2)) ?_
        have hM2 : (256 : ℝ) ≤ (c.M k : ℝ) ^ 2 := by nlinarith only [hMr]
        calc 256 * (c.M k : ℝ) ^ 2 ≤ (c.M k : ℝ) ^ 2 * (c.M k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
          _ = (c.M k : ℝ) ^ 4 := by ring
      have hid : (1 + 1 / (128 * (c.M k : ℝ) ^ 2)) * (1 + 1 / (c.M k : ℝ) ^ 4) =
          1 + 1 / (128 * (c.M k : ℝ) ^ 2) + 1 / (c.M k : ℝ) ^ 4 +
            (1 / (128 * (c.M k : ℝ) ^ 2)) * (1 / (c.M k : ℝ) ^ 4) := by ring
      have hid2 : 1 + 1 / (64 * (c.M k : ℝ) ^ 2) =
          1 + 1 / (128 * (c.M k : ℝ) ^ 2) + 1 / (256 * (c.M k : ℝ) ^ 2) +
            1 / (256 * (c.M k : ℝ) ^ 2) := by
        field_simp [hMk.ne']; ring
      linarith only [h1, h2, hid, hid2]
    have h128_nn : 0 ≤ 1 + 1 / (128 * (c.n k : ℝ)) :=
      add_nonneg zero_le_one (div_nonneg zero_le_one (mul_nonneg (by norm_num) hn_pos.le))
    calc subEdgeCount Finset.univ ω
        ≤ (1 + 1 / (128 * (c.n k : ℝ))) * ((1 + 1 / (c.M k : ℝ) ^ 4) * x0) :=
          hV_le.trans (mul_le_mul_of_nonneg_left hμV_le h128_nn)
      _ ≤ (1 + 1 / (64 * (c.n k : ℝ))) * x0 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hprod hx0_pos.le
  have hy_low : (1 - 1 / (64 * (c.n k : ℝ))) * y0 ≤ oddCutEdgeCount D ω := by
    have hC_ge : (1 - 1 / (128 * (c.n k : ℝ))) * μC D ≤ oddCutEdgeCount D ω :=
      (le_div_iff₀ hμC).mp (by linarith only [(abs_le.mp (hC_ok D hD4 hDn)).1])
    have hwMin_k : wMin (c.W k) = 1 / 2 := ctx_wMin_eq c k
    have hwMax_k : wMax (c.W k) = 1 / 2 := ctx_wMax_eq c k
    have hWD_half : weightSum (c.W k) D ≤ (1 / 2) * weightSum (c.W k) Finset.univ := by
      have h1 : weightSum (c.W k) D = (D.card : ℝ) / 2 := by
        rw [weightSum_def, Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.sum_const,
          nsmul_eq_mul]; ring
      have h2 : weightSum (c.W k) Finset.univ = (c.N k : ℝ) / 2 := by
        rw [weightSum_def, Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [h1, h2]
      have h2n := ctx_2n_le_N c k
      have hDN2_r : 2 * (D.card : ℝ) ≤ (c.N k : ℝ) := by
        exact_mod_cast (by omega : 2 * D.card ≤ c.N k)
      linarith only [hDN2_r]
    have hideal_sub := idealOddCutWeightSum_sub_nullExpectedOddCut_le (m := 4) (by decide)
      (c.W k) (by rw [hwMin_k]; norm_num) (ctx_n_lt_N c k) (ctx_2n_le_N c k)
      (by omega : 1 ≤ D.card) hWD_half
    have herr_le : (4 : ℝ) ^ 3 * (2 : ℝ) ^ (4 - 1) *
        (2 * ((1 / (c.N k : ℝ)) * (wMax (c.W k) / wMin (c.W k))) +
          (∑ i ∈ D, (c.W k i : ℝ) ^ 2) / (weightSum (c.W k) Finset.univ) ^ 2) ≤
        1 / (256 * (c.n k : ℝ)) := by
      rw [hwMax_k, hwMin_k, div_self (by norm_num)]
      have hWsum_sq : ∑ i ∈ D, (c.W k i : ℝ) ^ 2 = (D.card : ℝ) / 4 := by
        rw [Finset.sum_congr rfl (fun i _ ↦ by rw [c.hW_eq k i]), Finset.sum_const,
          nsmul_eq_mul]; ring
      have hWV_sq : (weightSum (c.W k) Finset.univ) ^ 2 = (c.N k : ℝ) ^ 2 / 4 := by
        rw [weightSum_def, Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hWsum_sq, hWV_sq]
      have h1 : 2 * ((1 / (c.N k : ℝ)) * 1) = 2 / (c.M k : ℝ) ^ 4 := by rw [ctx_N_cast]; ring
      have h2 : (D.card : ℝ) / 4 / ((c.N k : ℝ) ^ 2 / 4) ≤ 1 / (c.M k : ℝ) ^ 6 := by
        rw [show (D.card : ℝ) / 4 / ((c.N k : ℝ) ^ 2 / 4) = (D.card : ℝ) / (c.N k : ℝ) ^ 2 by ring]
        calc (D.card : ℝ) / (c.N k : ℝ) ^ 2 ≤ (c.n k : ℝ) / (c.N k : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hDn) (sq_nonneg _)
          _ = 1 / (c.M k : ℝ) ^ 6 := by rw [ctx_n_cast, ctx_N_cast]; field_simp [hMk.ne']
      have hM6 : 1 / (c.M k : ℝ) ^ 6 ≤ 1 / (c.M k : ℝ) ^ 4 := by
        refine div_le_div_of_nonneg_left zero_le_one (pow_pos hMk 4) ?_
        have h1M : (1 : ℝ) ≤ (c.M k : ℝ) := by linarith only [hMr]
        have hM2 : (1 : ℝ) ≤ (c.M k : ℝ) ^ 2 := one_le_pow₀ h1M
        calc (c.M k : ℝ) ^ 4 = (c.M k : ℝ) ^ 4 * 1 := by ring
          _ ≤ (c.M k : ℝ) ^ 4 * (c.M k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hM2 (pow_nonneg hMk.le 4)
          _ = (c.M k : ℝ) ^ 6 := by ring
      have h4 : 1536 / (c.M k : ℝ) ^ 4 ≤ 1 / (256 * (c.M k : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (pow_pos hMk 4) (mul_pos (by norm_num) (pow_pos hMk 2))]
        have hM2 : (393216 : ℝ) ≤ (c.M k : ℝ) ^ 2 := by nlinarith only [hMr]
        calc (1536 : ℝ) * (256 * (c.M k : ℝ) ^ 2) = 393216 * (c.M k : ℝ) ^ 2 := by ring
          _ ≤ (c.M k : ℝ) ^ 2 * (c.M k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
          _ = (c.M k : ℝ) ^ 4 := by ring
          _ = 1 * (c.M k : ℝ) ^ 4 := (one_mul _).symm
      rw [ctx_n_cast]
      have hpow3 : (4 : ℝ) ^ 3 * (2 : ℝ) ^ (4 - 1) = 512 := by norm_num
      rw [hpow3, h1]
      have hid3 : 512 * (2 / (c.M k : ℝ) ^ 4 + 1 / (c.M k : ℝ) ^ 4) =
          1536 / (c.M k : ℝ) ^ 4 := by ring
      nlinarith only [h2, hM6, h4, hid3]
    have hy0_low : (1 - 1 / (256 * (c.n k : ℝ))) * y0 ≤ nullExpectedOddCut p D := by
      have hcoef : 1 - 1 / (256 * (c.n k : ℝ)) ≤
          1 - (4 : ℝ) ^ 3 * (2 : ℝ) ^ (4 - 1) *
            (2 * ((1 / (c.N k : ℝ)) * (wMax (c.W k) / wMin (c.W k))) +
              (∑ i ∈ D, (c.W k i : ℝ) ^ 2) / (weightSum (c.W k) Finset.univ) ^ 2) :=
        by linarith only [herr_le]
      exact (mul_le_mul_of_nonneg_right hcoef (idealOddCutWeightSum_nonneg 4 (c.W k) D)).trans
        hideal_sub
    have hprod : 1 - 1 / (64 * (c.n k : ℝ)) ≤
        (1 - 1 / (128 * (c.n k : ℝ))) * (1 - 1 / (256 * (c.n k : ℝ))) := by
      have hnn : 0 ≤ 1 / (32768 * (c.n k : ℝ) ^ 2) :=
        div_nonneg zero_le_one (mul_nonneg (by norm_num) (pow_nonneg hn_pos.le 2))
      have hid1 : (1 - 1 / (128 * (c.n k : ℝ))) * (1 - 1 / (256 * (c.n k : ℝ))) =
          1 - (3 / 256) / (c.n k : ℝ) + 1 / (32768 * (c.n k : ℝ) ^ 2) := by
        field_simp [hn_pos.ne']; ring
      have hid2 : 1 - 1 / (64 * (c.n k : ℝ)) = 1 - (4 / 256) / (c.n k : ℝ) := by ring
      have hpos_div : (3 / 256 : ℝ) / (c.n k : ℝ) ≤ (4 / 256) / (c.n k : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hn_pos.le
      linarith only [hnn, hid1, hid2, hpos_div]
    have h1_128 : 0 ≤ 1 - 1 / (128 * (c.n k : ℝ)) := by
      have : 1 / (128 * (c.n k : ℝ)) ≤ 1 := by
        rw [div_le_one (mul_pos (by norm_num) hn_pos), ctx_n_cast]; nlinarith only [hMr]
      linarith only [this]
    calc (1 - 1 / (64 * (c.n k : ℝ))) * y0
        ≤ (1 - 1 / (128 * (c.n k : ℝ))) * ((1 - 1 / (256 * (c.n k : ℝ))) * y0) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hprod (idealOddCutWeightSum_nonneg 4 _ _)
      _ ≤ (1 - 1 / (128 * (c.n k : ℝ))) * nullExpectedOddCut p D :=
          mul_le_mul_of_nonneg_left hy0_low h1_128
      _ ≤ (1 - 1 / (128 * (c.n k : ℝ))) * μC D :=
          mul_le_mul_of_nonneg_left (ctx_E_cut_bounds c k D).1 h1_128
      _ ≤ oddCutEdgeCount D ω := hC_ge
  let α := (1 - 1 / (64 * (c.n k : ℝ)))
  let β := (1 + 1 / (64 * (c.n k : ℝ)))
  have hα0 : 0 ≤ α := by
    dsimp [α]
    have : 1 / (64 * (c.n k : ℝ)) ≤ 1 := by
      rw [div_le_one (mul_pos (by norm_num) hn_pos), ctx_n_cast]; nlinarith only [hMr]
    linarith only [this]
  have hα1 : α ≤ 1 := by
    dsimp [α]
    have hnn : 0 ≤ 1 / (64 * (c.n k : ℝ)) :=
      div_nonneg zero_le_one (mul_nonneg (by norm_num) hn_pos.le)
    linarith only [hnn]
  have hβ1 : 1 ≤ β := by
    dsimp [β]
    have hnn : 0 ≤ 1 / (64 * (c.n k : ℝ)) :=
      div_nonneg zero_le_one (mul_nonneg (by norm_num) hn_pos.le)
    linarith only [hnn]
  have hy0_upp : y0 ≤ 4 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384 := by
    have hbinom := sub_pow_eq_add_pow_sub_two_mul_odd_sum (by decide : 1 ≤ 4)
      (weightSum (c.W k) Dᶜ) (weightSum (c.W k) D)
    have hadd : weightSum (c.W k) Dᶜ + weightSum (c.W k) D = weightSum (c.W k) Finset.univ := by
      rw [add_comm, weightSum_def, weightSum_def, weightSum_def]
      exact Finset.sum_add_sum_compl D (fun i ↦ (c.W k i : ℝ))
    have h1 : weightSum (c.W k) Dᶜ - weightSum (c.W k) D =
        weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D := by linarith only [hadd]
    have hsub_id : 2 * y0 =
        ((weightSum (c.W k) Finset.univ) ^ 4 -
          (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 4) / 24 := by
      dsimp [y0]; rw [idealOddCutWeightSum_def, hfact4]
      rw [h1, hadd] at hbinom
      linarith only [hbinom]
    have hW_V : weightSum (c.W k) Finset.univ = (c.N k : ℝ) / 2 := by
      rw [weightSum_def, Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hW_D : weightSum (c.W k) D = (D.card : ℝ) / 2 := by
      rw [weightSum_def, Finset.sum_congr rfl (fun i _ ↦ c.hW_eq k i), Finset.sum_const,
        nsmul_eq_mul]; ring
    have hwdiff_nn : 0 ≤ weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D := by
      rw [hW_V, hW_D]
      have h2n := ctx_2n_le_N c k
      have hDN2_r : 2 * (D.card : ℝ) ≤ (c.N k : ℝ) := by
        exact_mod_cast (by omega : 2 * D.card ≤ c.N k)
      linarith only [hDN2_r]
    have hid : (weightSum (c.W k) Finset.univ) ^ 4 -
        (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 4 =
        (2 * weightSum (c.W k) D) *
          ((weightSum (c.W k) Finset.univ) ^ 3 +
           (weightSum (c.W k) Finset.univ) ^ 2 *
             (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) +
           (weightSum (c.W k) Finset.univ) *
             (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 2 +
           (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 3) := by ring
    have hleV : weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D ≤
        weightSum (c.W k) Finset.univ := by linarith only [weightSum_nonneg (c.W k) D]
    have hdiff_le : (weightSum (c.W k) Finset.univ) ^ 4 -
        (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 4 ≤
        8 * (weightSum (c.W k) Finset.univ) ^ 3 * (weightSum (c.W k) D) := by
      have hnnV : 0 ≤ weightSum (c.W k) Finset.univ := weightSum_nonneg _ _
      have h2 : (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 2 ≤
          (weightSum (c.W k) Finset.univ) ^ 2 := pow_le_pow_left₀ hwdiff_nn hleV 2
      have h3 : (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 3 ≤
          (weightSum (c.W k) Finset.univ) ^ 3 := pow_le_pow_left₀ hwdiff_nn hleV 3
      have ht1 : (weightSum (c.W k) Finset.univ) ^ 2 *
          (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ≤
          (weightSum (c.W k) Finset.univ) ^ 3 := by
        calc (weightSum (c.W k) Finset.univ) ^ 2 *
              (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D)
            ≤ (weightSum (c.W k) Finset.univ) ^ 2 * weightSum (c.W k) Finset.univ :=
              mul_le_mul_of_nonneg_left hleV (sq_nonneg _)
          _ = (weightSum (c.W k) Finset.univ) ^ 3 := by ring
      have ht2 : weightSum (c.W k) Finset.univ *
          (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 2 ≤
          (weightSum (c.W k) Finset.univ) ^ 3 := by
        calc weightSum (c.W k) Finset.univ *
              (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 2
            ≤ weightSum (c.W k) Finset.univ * (weightSum (c.W k) Finset.univ) ^ 2 :=
              mul_le_mul_of_nonneg_left h2 hnnV
          _ = (weightSum (c.W k) Finset.univ) ^ 3 := by ring
      have hsum_le :
          (weightSum (c.W k) Finset.univ) ^ 3 +
            (weightSum (c.W k) Finset.univ) ^ 2 *
              (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) +
            (weightSum (c.W k) Finset.univ) *
              (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 2 +
            (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 3 ≤
            4 * (weightSum (c.W k) Finset.univ) ^ 3 := by linarith only [ht1, ht2, h3]
      calc (weightSum (c.W k) Finset.univ) ^ 4 -
            (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 4
          = (2 * weightSum (c.W k) D) *
              ((weightSum (c.W k) Finset.univ) ^ 3 +
               (weightSum (c.W k) Finset.univ) ^ 2 *
                 (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) +
               (weightSum (c.W k) Finset.univ) *
                 (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 2 +
               (weightSum (c.W k) Finset.univ - 2 * weightSum (c.W k) D) ^ 3) := hid
        _ ≤ (2 * weightSum (c.W k) D) * (4 * (weightSum (c.W k) Finset.univ) ^ 3) :=
            mul_le_mul_of_nonneg_left hsum_le (by linarith only [weightSum_nonneg (c.W k) D])
        _ = 8 * (weightSum (c.W k) Finset.univ) ^ 3 * (weightSum (c.W k) D) := by ring
    have hr : 8 * (weightSum (c.W k) Finset.univ) ^ 3 * (weightSum (c.W k) D) / 48 =
        4 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384 := by rw [hW_V, hW_D]; ring
    linarith only [hsub_id, hdiff_le, hr]
  have h2y0_x0_upp : 2 * y0 / x0 ≤ 8 * (c.n k : ℝ) / (c.N k : ℝ) := by
    have h1 : 2 * y0 ≤ (8 * (c.n k : ℝ) / (c.N k : ℝ)) * x0 := by
      calc 2 * y0 ≤ 2 * (4 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384) := by linarith only [hy0_upp]
        _ = (8 * (D.card : ℝ) / (c.N k : ℝ)) * x0 := by
            rw [hx0_eq]; field_simp [hN_pos.ne']; ring
        _ ≤ (8 * (c.n k : ℝ) / (c.N k : ℝ)) * x0 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hDn) (by norm_num))
              hN_pos.le) hx0_pos.le
    exact (div_le_iff₀ hx0_pos).mpr h1
  have h2y0_le_half : 2 * y0 / x0 ≤ 1 / 2 := by
    refine h2y0_x0_upp.trans ?_
    rw [ctx_n_cast, ctx_N_cast, div_le_iff₀ (pow_pos hMk 4)]
    have hM2 : (16 : ℝ) ≤ (c.M k : ℝ) ^ 2 := by nlinarith only [hMr]
    calc 8 * (c.M k : ℝ) ^ 2 = (c.M k : ℝ) ^ 2 * 8 := by ring
      _ ≤ (c.M k : ℝ) ^ 2 * ((1 / 2 : ℝ) * (c.M k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hM2]) (sq_nonneg _)
      _ = (1 / 2 : ℝ) * (c.M k : ℝ) ^ 4 := by ring
  have hcoef_ge : 1 - 1 / (8 * (c.n k : ℝ)) ≤ 1 - (1 - α / β) / (1 - 2 * y0 / x0) := by
    have h1 : 1 - α / β = (2 / (64 * (c.n k : ℝ))) / (1 + 1 / (64 * (c.n k : ℝ))) := by
      dsimp [α, β]; field_simp; ring
    have hβ_pos : 0 < 1 + 1 / (64 * (c.n k : ℝ)) :=
      add_pos zero_lt_one (div_pos zero_lt_one (mul_pos (by norm_num) hn_pos))
    have h2 : 1 - α / β ≤ 1 / (32 * (c.n k : ℝ)) := by
      rw [h1, div_le_iff₀ hβ_pos]
      have hid1 : 2 / (64 * (c.n k : ℝ)) = 1 / (32 * (c.n k : ℝ)) := by ring
      have hpos : 0 ≤ 1 / (32 * (c.n k : ℝ)) * (1 / (64 * (c.n k : ℝ))) :=
        mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) hn_pos.le))
          (div_nonneg zero_le_one (mul_nonneg (by norm_num) hn_pos.le))
      linarith only [hid1, hpos]
    have h3 : (1 - α / β) / (1 - 2 * y0 / x0) ≤ (1 / (32 * (c.n k : ℝ))) / (1 / 2) := by
      have h3_num : (1 - α / β) / (1 - 2 * y0 / x0) ≤
          (1 / (32 * (c.n k : ℝ))) / (1 - 2 * y0 / x0) :=
        div_le_div_of_nonneg_right h2 (by linarith only [h2y0_le_half])
      refine h3_num.trans (div_le_div_of_nonneg_left ?_ (by norm_num)
        (by linarith only [h2y0_le_half]))
      exact div_nonneg zero_le_one (mul_nonneg (by norm_num) hn_pos.le)
    have hid2 : (1 / (32 * (c.n k : ℝ))) / (1 / 2 : ℝ) = 1 / (16 * (c.n k : ℝ)) := by ring
    have hdiv2 : 1 / (16 * (c.n k : ℝ)) ≤ 1 / (8 * (c.n k : ℝ)) :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) hn_pos)
        (by linarith only [hn_pos])
    linarith only [h3, hid2, hdiv2]
  have hcoef_nn : 0 ≤ 1 - (1 - α / β) / (1 - 2 * y0 / x0) := by
    have h1 : 1 / (8 * (c.n k : ℝ)) ≤ 1 := by
      rw [div_le_one (mul_pos (by norm_num) hn_pos), ctx_n_cast]; nlinarith only [hMr]
    linarith only [h1, hcoef_ge]
  have h2yx : 2 * oddCutEdgeCount D ω ≤ subEdgeCount Finset.univ ω := by
    have hC_upp : oddCutEdgeCount D ω ≤ (1 + 1 / (128 * (c.n k : ℝ))) * μC D :=
      (div_le_iff₀ hμC).mp (by linarith only [(abs_le.mp (hC_ok D hD4 hDn)).2])
    have hV_low : (1 - 1 / (128 * (c.n k : ℝ))) * μV ≤ subEdgeCount Finset.univ ω :=
      (le_div_iff₀ hμV).mp (by linarith only [(abs_le.mp hV_ok).1])
    have hμC_upp : μC D ≤ 8 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384 := by
      have h11 : 1 + 1 / (c.M k : ℝ) ^ 2 ≤ 2 := by
        have : 1 / (c.M k : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos hMk 2)]; nlinarith only [hMr]
        linarith only [this]
      have hM2_nn : 0 ≤ 1 + 1 / (c.M k : ℝ) ^ 2 :=
        add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg hMk.le 2))
      have h2 := (ctx_E_cut_bounds c k D).2.trans
        (mul_le_mul_of_nonneg_left (ctx_exp_cut_bounds c k D hD4 hDn).2 hM2_nn)
      have h3 : (1 + 1 / (c.M k : ℝ) ^ 2) * y0 ≤ (1 + 1 / (c.M k : ℝ) ^ 2) *
          (4 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384) :=
        mul_le_mul_of_nonneg_left hy0_upp hM2_nn
      have h4 : (1 + 1 / (c.M k : ℝ) ^ 2) * (4 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384) ≤
          2 * (4 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384) := by
        refine mul_le_mul_of_nonneg_right h11 ?_
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD_pos.le) (pow_nonneg hN_pos.le 3))
          (by norm_num)
      calc μC D ≤ (1 + 1 / (c.M k : ℝ) ^ 2) * y0 := h2
        _ ≤ 2 * (4 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384) := h3.trans h4
        _ = 8 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384 := by ring
    have hμV_ge : (c.N k : ℝ) ^ 4 / 768 ≤ μV := by
      refine le_trans ?_ (ctx_E_univ_bounds c k).1
      rw [ctx_exp_eval, Finset.card_univ, Fintype.card_fin]
      linarith only [ctx_choose_N_ge c k]
    have h4_le' : 2 * ((1 + 1 / (128 * (c.n k : ℝ))) *
          (8 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384)) ≤
        (1 - 1 / (128 * (c.n k : ℝ))) * ((c.N k : ℝ) ^ 4 / 768) := by
      have hDn_N : (D.card : ℝ) ≤ (c.N k : ℝ) / 1000 := by
        have h1' : (D.card : ℝ) ≤ (c.n k : ℝ) := Nat.cast_le.mpr hDn
        have h2' : (c.n k : ℝ) * 1000 ≤ (c.N k : ℝ) := by
          rw [ctx_n_cast, ctx_N_cast]
          have hM2 : (1000 : ℝ) ≤ (c.M k : ℝ) ^ 2 := by nlinarith only [hMr]
          calc (c.M k : ℝ) ^ 2 * 1000 ≤ (c.M k : ℝ) ^ 2 * (c.M k : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hM2 (sq_nonneg _)
            _ = (c.M k : ℝ) ^ 4 := by ring
        linarith only [h1', h2']
      have h1 : 1 + 1 / (128 * (c.n k : ℝ)) ≤ 2 := by
        have : 1 / (128 * (c.n k : ℝ)) ≤ 1 := by
          rw [div_le_one (mul_pos (by norm_num) hn_pos), ctx_n_cast]; nlinarith only [hMr]
        linarith only [this]
      have h2 : (1 / 2 : ℝ) ≤ 1 - 1 / (128 * (c.n k : ℝ)) := by
        have : 1 / (128 * (c.n k : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (mul_pos (by norm_num) hn_pos) (by norm_num), ctx_n_cast]
          nlinarith only [hMr]
        linarith only [this]
      have hN3_nn : 0 ≤ (c.N k : ℝ) ^ 3 := pow_nonneg hN_pos.le 3
      have hN4_nn : 0 ≤ (c.N k : ℝ) ^ 4 := pow_nonneg hN_pos.le 4
      have hcut_nn : 0 ≤ 8 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD_pos.le) hN3_nn) (by norm_num)
      calc 2 * ((1 + 1 / (128 * (c.n k : ℝ))) * (8 * (D.card : ℝ) * (c.N k : ℝ) ^ 3 / 384))
          ≤ 2 * (2 * (8 * ((c.N k : ℝ) / 1000) * (c.N k : ℝ) ^ 3 / 384)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul h1 ?_ hcut_nn (by norm_num)) (by norm_num)
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hDn_N (by norm_num)) hN3_nn) (by norm_num)
        _ = (c.N k : ℝ) ^ 4 / 12000 := by ring
        _ ≤ (1 / 2 : ℝ) * ((c.N k : ℝ) ^ 4 / 768) := by linarith only [hN4_nn]
        _ ≤ (1 - 1 / (128 * (c.n k : ℝ))) * ((c.N k : ℝ) ^ 4 / 768) :=
            mul_le_mul_of_nonneg_right h2 (div_nonneg hN4_nn (by norm_num))
    have h128_p : 0 ≤ 1 + 1 / (128 * (c.n k : ℝ)) :=
      add_nonneg zero_le_one (div_nonneg zero_le_one (mul_nonneg (by norm_num) hn_pos.le))
    have h128_m : 0 ≤ 1 - 1 / (128 * (c.n k : ℝ)) := by
      have : 1 / (128 * (c.n k : ℝ)) ≤ 1 := by
        rw [div_le_one (mul_pos (by norm_num) hn_pos), ctx_n_cast]; nlinarith only [hMr]
      linarith only [this]
    have hC_step := mul_le_mul_of_nonneg_left
      (hC_upp.trans (mul_le_mul_of_nonneg_left hμC_upp h128_p)) (by norm_num : (0 : ℝ) ≤ 2)
    have hV_step := mul_le_mul_of_nonneg_left hμV_ge h128_m
    exact hC_step.trans (h4_le'.trans (hV_step.trans hV_low))
  have hroot := adaptiveRootDiff_ge_of_ideal_close (m := 4) (by decide)
    hα0 hα1 hβ1 (idealOddCutWeightSum_nonneg 4 (c.W k) D) h2y0_lt hx_upp hy_low h2yx hcoef_nn
  have hpow_m : 1 - 1 / (2 * (c.n k : ℝ)) ≤ (1 - (1 - α / β) / (1 - 2 * y0 / x0)) ^ 4 := by
    have hn_ge_10000 : (10000 : ℝ) ≤ (c.n k : ℝ) := by
      rw [ctx_n_cast]; nlinarith only [hMr]
    have h4_le := pow_fourth_lower_bound_m4 hn_ge_10000
    exact h4_le.trans (pow_le_pow_left₀ (by
      have : 1 / (8 * (c.n k : ℝ)) ≤ 1 := by
        rw [div_le_one (mul_pos (by norm_num) hn_pos), ctx_n_cast]; nlinarith only [hMr]
      linarith only [this]) hcoef_ge 4)
  have hch_exact_upp : ((D.card.choose 4 : ℝ) / 16) ≤
      ((D.card : ℝ) ^ 4 / 384) * (1 - 3 / (D.card : ℝ)) :=
    choose_4_exact_upp_m4 hD4
  have hfin_ineq : c.ρ k (c.S₀ k) * nullExpectedEdges p D ≤
      (1 - 1 / (2 * (c.n k : ℝ))) * ((D.card : ℝ) ^ 4 / 384) := by
    rw [ctx_exp_eval, c.hρ_eq]
    have h3_ge : 1 - 3 / (D.card : ℝ) ≤ 1 - 3 / (c.n k : ℝ) := by
      refine sub_le_sub_left ?_ 1
      exact div_le_div_of_nonneg_left (by norm_num) hD_pos (Nat.cast_le.mpr hDn)
    have hD4_nn : 0 ≤ (D.card : ℝ) ^ 4 / 384 := div_nonneg (pow_nonneg hD_pos.le 4) (by norm_num)
    have hch_n : ((D.card.choose 4 : ℝ) / 16) ≤
        ((D.card : ℝ) ^ 4 / 384) * (1 - 3 / (c.n k : ℝ)) :=
      hch_exact_upp.trans (mul_le_mul_of_nonneg_left h3_ge hD4_nn)
    have hprod_n : (1 + 1 / (c.n k : ℝ)) * (1 - 3 / (c.n k : ℝ)) ≤ 1 - 1 / (2 * (c.n k : ℝ)) := by
      have hid : (1 + 1 / (c.n k : ℝ)) * (1 - 3 / (c.n k : ℝ)) =
          1 - 2 / (c.n k : ℝ) - 3 / (c.n k : ℝ) ^ 2 := by
        field_simp [hn_pos.ne']; ring
      have h32 : 1 / (2 * (c.n k : ℝ)) ≤ 2 / (c.n k : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos (by norm_num) hn_pos) hn_pos]; linarith only [hn_pos]
      have hnn3 : 0 ≤ 3 / (c.n k : ℝ) ^ 2 := div_nonneg (by norm_num) (pow_nonneg hn_pos.le 2)
      linarith only [hid, h32, hnn3]
    have hρ_nn : 0 ≤ 1 + 1 / (c.n k : ℝ) :=
      add_nonneg zero_le_one (div_nonneg zero_le_one hn_pos.le)
    calc (1 + 1 / (c.n k : ℝ)) * ((D.card.choose 4 : ℝ) / 16)
        ≤ (1 + 1 / (c.n k : ℝ)) * (((D.card : ℝ) ^ 4 / 384) * (1 - 3 / (c.n k : ℝ))) :=
          mul_le_mul_of_nonneg_left hch_n hρ_nn
      _ = ((1 + 1 / (c.n k : ℝ)) * (1 - 3 / (c.n k : ℝ))) * ((D.card : ℝ) ^ 4 / 384) := by ring
      _ ≤ (1 - 1 / (2 * (c.n k : ℝ))) * ((D.card : ℝ) ^ 4 / 384) :=
          mul_le_mul_of_nonneg_right hprod_n hD4_nn
  have hest_ge : (1 - 1 / (2 * (c.n k : ℝ))) * ((D.card : ℝ) ^ 4 / 384) ≤
      adaptiveEdgeEstimator D ω := by
    rw [← hideal', adaptiveEdgeEstimator_def]
    have hid_nn : 0 ≤ (1 / (2 : ℝ) ^ 4) *
        (x0 ^ (1 / (4 : ℝ)) - (x0 - 2 * y0) ^ (1 / (4 : ℝ))) ^ 4 := by
      rw [hideal']; exact div_nonneg (pow_nonneg hD_pos.le 4) (by norm_num)
    exact (mul_le_mul_of_nonneg_right hpow_m hid_nn).trans hroot
  exact hfin_ineq.trans (hest_ge.trans (adaptiveEdgeEstimator_le_regAdaptiveEdgeEstimator D ω))

private lemma ctx_bad3_tendsto (c : CounterexampleM4Ctx) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun k ↦ (plantedMeasure (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k))).real
        {ω | ∃ D : Finset (Fin (c.N k)), 4 ≤ D.card ∧ D.card ≤ c.n k ∧
          (1 + ε / 3) * ((D.card : ℝ) * Real.log ((c.N k : ℝ) / (D.card : ℝ))) ≤
            (c.ρ k (c.S₀ k) * nullExpectedEdges (rankOneProb (m := 4) (c.W k)) D) *
              klRate (max (subEdgeCount D ω /
                (c.ρ k (c.S₀ k) * nullExpectedEdges (rankOneProb (m := 4) (c.W k)) D) - 1) 0)})
      Filter.atTop (nhds 0) := by
  let p := fun k ↦ rankOneProb (m := 4) (c.W k)
  let P_S := fun k ↦ plantedMeasure (p k) (c.S₀ k) (c.ρ k (c.S₀ k))
  let qE : ℕ → ℝ := fun k ↦ Real.exp 1 * ((c.n k : ℝ) / (c.N k : ℝ)) ^ (ε / 3)
  have hnoN := ctx_noN c
  have hqE_tend : Tendsto qE Filter.atTop (nhds 0) := by
    have hr : Tendsto (fun k ↦ ((c.n k : ℝ) / (c.N k : ℝ)) ^ (ε / 3)) atTop (nhds 0) := by
      simpa [Real.zero_rpow (by linarith only [hε.1] : ε / 3 ≠ 0)] using
        hnoN.rpow_const (Or.inr (by linarith only [hε.1] : 0 ≤ ε / 3))
    simpa [qE] using hr.const_mul (Real.exp 1)
  have hsum_tend : Tendsto (fun k ↦ (qE k) ^ 4 / (1 - qE k)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k ↦ (qE k) ^ 4) atTop (nhds 0) := by simpa using hqE_tend.pow 4
    have h2 : Tendsto (fun k ↦ 1 - qE k) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hqE_tend
    have h3 := h1.div h2 one_ne_zero
    rwa [zero_div] at h3
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_tend
  filter_upwards [hqE_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    k hq_half
  have hN_pos := ctx_N_pos c k; have hn_pos := ctx_n_pos c k
  have hsub_u :
      {ω : HypergraphSample 4 (c.N k) | ∃ D : Finset (Fin (c.N k)), 4 ≤ D.card ∧ D.card ≤ c.n k ∧
        (1 + ε / 3) * ((D.card : ℝ) * Real.log ((c.N k : ℝ) / (D.card : ℝ))) ≤
          (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) *
            klRate (max (subEdgeCount D ω /
              (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) - 1) 0)} ⊆
      ⋃ j ∈ Finset.Icc 4 (c.n k),
        ⋃ D ∈ (Finset.univ : Finset (Fin (c.N k))).powersetCard j,
          {ω | (1 + ε / 3) * ((j : ℝ) * Real.log ((c.N k : ℝ) / (j : ℝ))) ≤
            (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) *
              klRate (max (subEdgeCount D ω /
                (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) - 1) 0)} := by
    intro ω ⟨D, hD4, hDn, hbad⟩
    exact Set.mem_iUnion.mpr ⟨D.card, Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hD4, hDn⟩,
      Set.mem_iUnion.mpr ⟨D, Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, rfl⟩, hbad⟩⟩⟩⟩
  have hqE_nn : 0 ≤ qE k := mul_nonneg (Real.exp_pos 1).le
    (Real.rpow_nonneg (div_nonneg hn_pos.le hN_pos.le) _)
  calc (P_S k).real {ω | ∃ D : Finset (Fin (c.N k)), 4 ≤ D.card ∧ D.card ≤ c.n k ∧
          (1 + ε / 3) * ((D.card : ℝ) * Real.log ((c.N k : ℝ) / (D.card : ℝ))) ≤
            (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) *
              klRate (max (subEdgeCount D ω /
                (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) - 1) 0)}
      ≤ (P_S k).real
          (⋃ j ∈ Finset.Icc 4 (c.n k),
            ⋃ D ∈ (Finset.univ : Finset (Fin (c.N k))).powersetCard j,
              {ω | (1 + ε / 3) * ((j : ℝ) * Real.log ((c.N k : ℝ) / (j : ℝ))) ≤
                (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) *
                  klRate (max (subEdgeCount D ω /
                    (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) - 1) 0)}) :=
        measureReal_mono hsub_u (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.Icc 4 (c.n k),
          ∑ D ∈ (Finset.univ : Finset (Fin (c.N k))).powersetCard j,
            (P_S k).real
              {ω | (1 + ε / 3) * ((j : ℝ) * Real.log ((c.N k : ℝ) / (j : ℝ))) ≤
                (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) *
                  klRate (max (subEdgeCount D ω /
                    (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) - 1) 0)} :=
        (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ Finset.Icc 4 (c.n k),
          ∑ _D ∈ (Finset.univ : Finset (Fin (c.N k))).powersetCard j,
            Real.exp (-(1 + ε / 3) * (j : ℝ) * Real.log ((c.N k : ℝ) / (j : ℝ))) := by
        refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun D hD ↦ ?_
        rcases Finset.mem_Icc.mp hj with ⟨hj4, hjn⟩
        have hDj : D.card = j := (Finset.mem_powersetCard.mp hD).2
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        have hjN : j < c.N k := hjn.trans_lt (ctx_n_lt_N c k).2
        have hlog_pos : 0 < Real.log ((c.N k : ℝ) / (j : ℝ)) :=
          Real.log_pos ((one_lt_div hj_pos).mpr (by exact_mod_cast hjN))
        let target : ℝ := (1 + ε / 3) * ((j : ℝ) * Real.log ((c.N k : ℝ) / (j : ℝ)))
        have htarget_pos : 0 < target :=
          mul_pos (by linarith only [hε.1]) (mul_pos hj_pos hlog_pos)
        let μD : ℝ := nullExpectedEdges (plantedProb (p k) (c.S₀ k) (c.ρ k (c.S₀ k))) D
        let μ_top : ℝ := c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D
        have hμ_le_top : μD ≤ μ_top := by
          dsimp [μD, μ_top]; rw [nullExpectedEdges_def, nullExpectedEdges_def, Finset.mul_sum]
          exact Finset.sum_le_sum fun e _ ↦ ctx_plantedProb_le c k e
        have hμD_pos : 0 < μD := by
          have h1 : nullExpectedEdges (p k) D ≤ μD := by
            dsimp [μD]; rw [nullExpectedEdges_def, nullExpectedEdges_def]
            exact Finset.sum_le_sum fun e _ ↦ ctx_plantedProb_ge c k e
          refine lt_of_lt_of_le ?_ h1
          rw [ctx_exp_eval, hDj]
          exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos hj4)) (by norm_num)
        have hsub_cher :
            {ω : HypergraphSample 4 (c.N k) | target ≤ μ_top *
              klRate (max (subEdgeCount D ω / μ_top - 1) 0)} ⊆
            {ω | target ≤ μD * klRate (max (subEdgeCount D ω / μD - 1) 0)} :=
          fun ω hω ↦ hω.trans (antitoneOn_mul_klRate_posPart_div_sub_one
            (subEdgeCount_nonneg D ω) hμD_pos hμ_le_top)
        rcases existsUnique_nonneg_klRate_eq (div_nonneg htarget_pos.le hμD_pos.le) with
          ⟨u₀, ⟨hu₀_nn, hu₀_eq⟩, _⟩
        have hsub_u0 :
            {ω : HypergraphSample 4 (c.N k) | target ≤ μD *
              klRate (max (subEdgeCount D ω / μD - 1) 0)} ⊆
            {ω | (1 + u₀) * μD ≤ subEdgeCount D ω} := by
          intro ω hω
          have hkl1 : klRate u₀ ≤ klRate (max (subEdgeCount D ω / μD - 1) 0) := by
            rw [hu₀_eq, div_le_iff₀ hμD_pos, mul_comm]; exact hω
          have hkl2 : u₀ ≤ max (subEdgeCount D ω / μD - 1) 0 := by
            by_contra hlt; push Not at hlt
            linarith only [hkl1, strictMonoOn_klRate_Ici (le_max_right _ _) hu₀_nn hlt]
          have hu₀_pos : 0 < u₀ := by
            rcases hu₀_nn.eq_or_lt with rfl | hgt
            · rw [klRate_zero] at hu₀_eq; linarith only [hu₀_eq, div_pos htarget_pos hμD_pos]
            · exact hgt
          have hkl3 : u₀ ≤ subEdgeCount D ω / μD - 1 := by
            rcases le_max_iff.mp hkl2 with hle | hle
            · exact hle
            · linarith only [hle, hu₀_pos]
          exact (le_div_iff₀ hμD_pos).mp (by linarith only [hkl3])
        have hcher := (measureReal_mono (hsub_cher.trans hsub_u0) (measure_ne_top _ _)).trans
          (plantedMeasure_real_subEdgeCount_ge_one_add_mul_le_exp_klRate
            (p k) (c.S₀ k) (c.ρ k (c.S₀ k)) D hu₀_nn)
        refine hcher.trans (Real.exp_le_exp.mpr ?_)
        have hprod_eq : μD * klRate u₀ = target := by rw [hu₀_eq]; field_simp [hμD_pos.ne']
        dsimp only [μD, target] at hprod_eq; linarith only [hprod_eq]
    _ ≤ ∑ j ∈ Finset.Icc 4 (c.n k), (qE k) ^ j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rcases Finset.mem_Icc.mp hj with ⟨_, hjn⟩
        have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]
        have hchoose := choose_le_mul_exp_div_pow (c.N k) hj1
        have hjN : j < c.N k := hjn.trans_lt (ctx_n_lt_N c k).2
        have hNj_pos : 0 < (c.N k : ℝ) / (j : ℝ) := div_pos hN_pos hj_pos
        have hexp_pow :
            Real.exp (-(1 + ε / 3) * (j : ℝ) * Real.log ((c.N k : ℝ) / (j : ℝ))) =
              (Real.exp (-(1 + ε / 3) * Real.log ((c.N k : ℝ) / (j : ℝ)))) ^ j := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have hbase_eq :
            ((c.N k : ℝ) * Real.exp 1 / (j : ℝ)) *
                Real.exp (-(1 + ε / 3) * Real.log ((c.N k : ℝ) / (j : ℝ))) =
              Real.exp 1 * ((j : ℝ) / (c.N k : ℝ)) ^ (ε / 3) := by
          have hsplit :
              -(1 + ε / 3) * Real.log ((c.N k : ℝ) / (j : ℝ)) =
                -Real.log ((c.N k : ℝ) / (j : ℝ)) +
                  (-(ε / 3)) * Real.log ((c.N k : ℝ) / (j : ℝ)) := by ring
          rw [hsplit, Real.exp_add, Real.exp_neg, Real.exp_log hNj_pos]
          have hlog_inv : Real.log ((j : ℝ) / (c.N k : ℝ)) = -Real.log ((c.N k : ℝ) / (j : ℝ)) := by
            rw [← inv_div, Real.log_inv]
          have hrpow : Real.exp (-(ε / 3) * Real.log ((c.N k : ℝ) / (j : ℝ))) =
              ((j : ℝ) / (c.N k : ℝ)) ^ (ε / 3) := by
            rw [Real.rpow_def_of_pos (div_pos hj_pos hN_pos), hlog_inv]; congr 1; ring
          rw [hrpow]; field_simp [hj_pos.ne', hN_pos.ne']
        have hjn_div : (j : ℝ) / (c.N k : ℝ) ≤ (c.n k : ℝ) / (c.N k : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hjn) hN_pos.le
        have hrpow_le : ((j : ℝ) / (c.N k : ℝ)) ^ (ε / 3) ≤ ((c.n k : ℝ) / (c.N k : ℝ)) ^ (ε / 3) :=
          Real.rpow_le_rpow (div_nonneg hj_pos.le hN_pos.le) hjn_div (by linarith only [hε.1])
        have hbase_nn : 0 ≤ Real.exp 1 * ((j : ℝ) / (c.N k : ℝ)) ^ (ε / 3) :=
          mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg (div_nonneg hj_pos.le hN_pos.le) _)
        calc ((c.N k).choose j : ℝ) *
                Real.exp (-(1 + ε / 3) * (j : ℝ) * Real.log ((c.N k : ℝ) / (j : ℝ)))
            ≤ ((c.N k : ℝ) * Real.exp 1 / (j : ℝ)) ^ j *
                (Real.exp (-(1 + ε / 3) * Real.log ((c.N k : ℝ) / (j : ℝ)))) ^ j := by
                rw [hexp_pow]
                exact mul_le_mul_of_nonneg_right hchoose (pow_nonneg (Real.exp_pos _).le j)
          _ = (((c.N k : ℝ) * Real.exp 1 / (j : ℝ)) *
                Real.exp (-(1 + ε / 3) * Real.log ((c.N k : ℝ) / (j : ℝ)))) ^ j := by rw [← mul_pow]
          _ = (Real.exp 1 * ((j : ℝ) / (c.N k : ℝ)) ^ (ε / 3)) ^ j := by rw [hbase_eq]
          _ ≤ (qE k) ^ j :=
              pow_le_pow_left₀ hbase_nn
                (mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos 1).le) j
    _ ≤ (qE k) ^ 4 / (1 - qE k) :=
        geom_sum_Icc_le_of_lt_one hqE_nn (by linarith only [hq_half])

private lemma counterexample_m4_planted_fail (c : CounterexampleM4Ctx) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Filter.Tendsto
        (fun k ↦ (plantedMeasure (rankOneProb (m := 4) (c.W k)) (c.S₀ k) (c.ρ k (c.S₀ k))).real
          {ω | adaptiveScanTest (c.n k) (1 + ε / 3) ω = 1})
        Filter.atTop (nhds 0) := by
  classical
  intro ε hε
  let p := fun k ↦ rankOneProb (m := 4) (c.W k)
  let P_S := fun k ↦ plantedMeasure (p k) (c.S₀ k) (c.ρ k (c.S₀ k))
  let μV := fun k ↦ nullExpectedEdges (plantedProb (p k) (c.S₀ k) (c.ρ k (c.S₀ k))) Finset.univ
  let μC := fun k (D : Finset (Fin (c.N k))) ↦
    ∑ e ∈ oddCutHyperedges 4 D, (plantedProb (p k) (c.S₀ k) (c.ρ k (c.S₀ k)) e : ℝ)
  have htot_tend : Filter.Tendsto (fun k ↦
      (P_S k).real {ω | |subEdgeCount Finset.univ ω / μV k - 1| > 1 / (128 * (c.n k : ℝ))} +
      (P_S k).real {ω | ∃ D : Finset (Fin (c.N k)), 4 ≤ D.card ∧ D.card ≤ c.n k ∧
        |oddCutEdgeCount D ω / μC k D - 1| > 1 / (128 * (c.n k : ℝ))} +
      (P_S k).real {ω | ∃ D : Finset (Fin (c.N k)), 4 ≤ D.card ∧ D.card ≤ c.n k ∧
        (1 + ε / 3) * ((D.card : ℝ) * Real.log ((c.N k : ℝ) / (D.card : ℝ))) ≤
          (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) *
            klRate (max (subEdgeCount D ω /
              (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) - 1) 0)})
      Filter.atTop (nhds 0) := by
    have h := ((ctx_bad1_tendsto c).add (ctx_bad2_tendsto c)).add (ctx_bad3_tendsto c hε)
    rwa [add_zero, add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun k ↦ ?_) htot_tend
  have hsub_all :
      {ω : HypergraphSample 4 (c.N k) | adaptiveScanTest (c.n k) (1 + ε / 3) ω = 1} ⊆
        ({ω | |subEdgeCount Finset.univ ω / μV k - 1| > 1 / (128 * (c.n k : ℝ))} ∪
         {ω | ∃ D : Finset (Fin (c.N k)), 4 ≤ D.card ∧ D.card ≤ c.n k ∧
           |oddCutEdgeCount D ω / μC k D - 1| > 1 / (128 * (c.n k : ℝ))}) ∪
        {ω | ∃ D : Finset (Fin (c.N k)), 4 ≤ D.card ∧ D.card ≤ c.n k ∧
          (1 + ε / 3) * ((D.card : ℝ) * Real.log ((c.N k : ℝ) / (D.card : ℝ))) ≤
            (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) *
              klRate (max (subEdgeCount D ω /
                (c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D) - 1) 0)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, adaptiveScanTest_eq_one_iff] at hω
    rcases exists_card_le_and_adaptiveSubsetScanStat_eq_adaptiveScanStat (c.n k) ω with
      ⟨D, hDn, hDeq⟩
    rw [← hDeq] at hω
    have hD4 : 4 ≤ D.card := by
      by_contra hlt; push Not at hlt
      rw [adaptiveSubsetScanStat_eq_zero_of_card_lt hlt] at hω; linarith only [hε.1, hω]
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and,
      not_le] at hnot
    rcases hnot with ⟨⟨hV_ok, hC_ok⟩, hE_ok⟩
    have hreg := ctx_good_det c k ω hV_ok hC_ok D hD4 hDn
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hDN : D.card < c.N k := hDn.trans_lt (ctx_n_lt_N c k).2
    have hden_pos : 0 < (D.card : ℝ) * Real.log ((c.N k : ℝ) / (D.card : ℝ)) :=
      mul_pos hD_pos (Real.log_pos ((one_lt_div hD_pos).mpr (by exact_mod_cast hDN)))
    have hμ_pos : 0 < c.ρ k (c.S₀ k) * nullExpectedEdges (p k) D := by
      rw [ctx_exp_eval]
      exact mul_pos (by
        rw [c.hρ_eq]; exact add_pos zero_lt_one (div_pos zero_lt_one (ctx_n_pos c k)))
        (div_pos (Nat.cast_pos.mpr (Nat.choose_pos hD4)) (by norm_num))
    have hpers := antitoneOn_mul_klRate_posPart_div_sub_one (subEdgeCount_nonneg D ω) hμ_pos hreg
    rw [adaptiveSubsetScanStat_def, le_div_iff₀ hden_pos] at hω
    linarith only [hE_ok D hD4 hDn, hω.trans hpers]
  exact (measureReal_mono hsub_all (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

/-- **Counterexample refuting literal Theorem 3.1 (`main.tex:387–391`) without uniform signal
separation**: at $m = 4$, $M_k = k + 10000$, $n_k = M_k^2$, $N_k = M_k^4$, $W_{k, i} \equiv 1 / 2$,
$\delta_4 = 0$, and $\rho_{k, S} = 1 + 1 / n_k$, all literal hypotheses of Theorem 3.1 hold
for every $k \ge 0$ and every $\epsilon \in (0, 1)$, yet $\widehat{p}_{D, 4}$ overshoots
$\rho_{k, S} \mathbb{E}_0[A_D]$ by its $+6 / |D|$ diagonal bias so
$\mathbb{P}_{S_0}(\widehat{T}_{n_k} \ge 1 + \epsilon / 3) \to 0$, minimax/planted risk tends
to $1$, and `IsAsymptoticallyPowerful` fails for every $\epsilon \in (0, 1)$. -/
theorem thm3_literal_counterexample_m4 :
    ∃ (N n : ℕ → ℕ) (W : ∀ k, Fin (N k) → unitInterval) (δm : ℝ)
      (ρ : ∀ k, Finset (Fin (N k)) → ℝ),
      (∀ k, 4 ≤ n k ∧ n k < N k) ∧
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) Filter.atTop (nhds 0) ∧
      RankOneHeterogeneityCond (m := 4) W n δm ∧
      (∀ k (S : Finset (Fin (N k))), S.card = n k →
        1 < ρ k S ∧
        ∀ e ∈ subHyperedges 4 S, ρ k S * (rankOneProb (m := 4) (W k) e : ℝ) ≤ 1) ∧
      Filter.Tendsto (fun k ↦ sInf ((fun S ↦ ρ k S *
        nullExpectedEdges (rankOneProb (m := 4) (W k))
          (optimalSignalSubset (rankOneProb (m := 4) (W k)) S)) ''
        {S : Finset (Fin (N k)) | S.card = n k})) Filter.atTop Filter.atTop ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (∀ k (S : Finset (Fin (N k))), S.card = n k →
          1 + ε ≤ maxSubsetSignalRatio (rankOneProb (m := 4) (W k)) S * klRate (ρ k S - 1)) ∧
        (∃ S₀ : ∀ k, Finset (Fin (N k)), (∀ k, (S₀ k).card = n k) ∧
          Filter.Tendsto
            (fun k ↦ (plantedMeasure (rankOneProb (m := 4) (W k)) (S₀ k) (ρ k (S₀ k))).real
              {ω | adaptiveScanTest (n k) (1 + ε / 3) ω = 1})
            Filter.atTop (nhds 0)) ∧
        ¬IsAsymptoticallyPowerful (fun k ↦ rankOneProb (m := 4) (W k)) n ρ
          (fun k ↦ adaptiveScanTest (n k) (1 + ε / 3))) := by
  let M : ℕ → ℕ := fun k ↦ k + 10000
  let n : ℕ → ℕ := fun k ↦ (M k) ^ 2
  let N : ℕ → ℕ := fun k ↦ (M k) ^ 4
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let W : ∀ k, Fin (N k) → unitInterval := fun _ _ ↦ half
  let ρ : ∀ k, Finset (Fin (N k)) → ℝ := fun k _ ↦ 1 + 1 / (n k : ℝ)
  let S₀ : ∀ k, Finset (Fin (N k)) := fun k ↦
    (Finset.range (n k)).attach.map
      ⟨fun i ↦ ⟨i.1, (Finset.mem_range.mp i.2).trans (by
        have hM10 : 10000 ≤ M k := by dsimp [M]; omega
        have hnN4 : 4 * n k ≤ N k := by
          have h4 : 4 ≤ (M k) ^ 2 := by nlinarith only [hM10]
          dsimp [n, N]
          calc 4 * (M k) ^ 2 ≤ (M k) ^ 2 * (M k) ^ 2 := Nat.mul_le_mul_right _ h4
            _ = (M k) ^ 4 := by ring
        have hn10 : 1 ≤ n k := by dsimp [n]; nlinarith only [hM10]
        omega)⟩, fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩
  have hS₀_card : ∀ k, (S₀ k).card = n k := fun k ↦ by
    dsimp only [S₀]; rw [Finset.card_map, Finset.card_attach, Finset.card_range]
  let ctx : CounterexampleM4Ctx :=
    ⟨M, n, N, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, W, fun _ _ ↦ rfl, ρ, fun _ _ ↦ rfl,
      S₀, hS₀_card⟩
  have hn_lt_N := ctx_n_lt_N ctx
  have hn_top : Tendsto n atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (ctx_M_top ctx)
  have hnoN := ctx_noN ctx
  have hRank1 : RankOneHeterogeneityCond (m := 4) W n 0 := by
    rw [rankOneHeterogeneityCond_def]
    have hEv4 : Even 4 := by decide
    refine ⟨by simp [hEv4], Eventually.of_forall fun k ↦ by
      change 0 < wMin (ctx.W k); rw [ctx_wMin_eq ctx k]; norm_num, ?_⟩
    have hbound : Tendsto (fun k ↦ 1 / (M k : ℝ) ^ (8 / 5 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 5)).comp
          (tendsto_natCast_atTop_atTop.comp (ctx_M_top ctx)))
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by
      change 0 ≤ (wMax (ctx.W k) / wMin (ctx.W k)) ^ 4 / _
      rw [ctx_wMin_eq ctx k, ctx_wMax_eq ctx k]; positivity) ?_ hbound
    refine Eventually.of_forall fun k ↦ ?_
    have hMk := ctx_M_pos ctx k; have hMr := ctx_M_rge ctx k
    change (wMax (ctx.W k) / wMin (ctx.W k)) ^ 4 /
        min ((ctx.n k : ℝ) ^ (((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) + 1)))
          (wMin (ctx.W k) ^ 4 * ((ctx.N k : ℝ) / (ctx.n k : ℝ)) ^ (((4 : ℕ) : ℝ) - 1 - 0)) ≤ _
    rw [ctx_wMin_eq ctx k, ctx_wMax_eq ctx k, div_self (by norm_num), one_pow,
      ctx_n_cast ctx k, ctx_N_cast ctx k]
    have hNn : (M k : ℝ) ^ 4 / (M k : ℝ) ^ 2 = (M k : ℝ) ^ 2 := by
      field_simp [hMk.ne']
    rw [hNn]
    have hpow1 : ((ctx.M k : ℝ) ^ 2) ^ (((4 : ℕ) : ℝ) / (((4 : ℕ) : ℝ) + 1)) =
        (ctx.M k : ℝ) ^ (8 / 5 : ℝ) := by
      rw [← Real.rpow_natCast (ctx.M k : ℝ) 2, ← Real.rpow_mul hMk.le]; norm_num
    have hpow2 : (1 / 2 : ℝ) ^ 4 * ((ctx.M k : ℝ) ^ 2) ^ (((4 : ℕ) : ℝ) - 1 - 0) =
        (ctx.M k : ℝ) ^ 6 / 16 := by
      rw [show (((4 : ℕ) : ℝ) - 1 - 0 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hpow1, hpow2]
    have hmin :
        (ctx.M k : ℝ) ^ (8 / 5 : ℝ) ≤
          min ((ctx.M k : ℝ) ^ (8 / 5 : ℝ)) ((ctx.M k : ℝ) ^ 6 / 16) := by
      refine le_min le_rfl ?_
      have h1 : (ctx.M k : ℝ) ^ (8 / 5 : ℝ) ≤ (ctx.M k : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (ctx.M k : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hMr]) (by norm_num)
      have h2 : (ctx.M k : ℝ) ^ 2 ≤ (ctx.M k : ℝ) ^ 6 / 16 := by
        rw [le_div_iff₀ (by norm_num)]
        have hM4 : (16 : ℝ) ≤ (ctx.M k : ℝ) ^ 4 :=
          (by norm_num : (16 : ℝ) ≤ 10000).trans
            (hMr.trans (le_self_pow₀ (by linarith only [hMr]) (by decide : 4 ≠ 0)))
        calc (ctx.M k : ℝ) ^ 2 * 16 = 16 * (ctx.M k : ℝ) ^ 2 := by ring
          _ ≤ (ctx.M k : ℝ) ^ 4 * (ctx.M k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hM4 (sq_nonneg _)
          _ = (ctx.M k : ℝ) ^ 6 := by ring
      exact h1.trans h2
    exact div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hMk _) hmin
  have hρ : ∀ k (S : Finset (Fin (N k))), S.card = n k →
      1 < ρ k S ∧ ∀ e ∈ subHyperedges 4 S, ρ k S * (rankOneProb (m := 4) (W k) e : ℝ) ≤ 1 :=
    fun k S _ ↦ ctx_rho ctx k S
  rcases counterexample_m4_signal_and_cond3 with ⟨hSignal, hCond3_all⟩
  have hSignal' : Filter.Tendsto (fun k ↦ sInf ((fun S ↦ ρ k S *
      nullExpectedEdges (rankOneProb (m := 4) (W k))
        (optimalSignalSubset (rankOneProb (m := 4) (W k)) S)) ''
      {S : Finset (Fin (N k)) | S.card = n k})) Filter.atTop Filter.atTop := by
    convert hSignal using 2
  have hCond3' : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k (S : Finset (Fin (N k))), S.card = n k →
        1 + ε ≤ maxSubsetSignalRatio (rankOneProb (m := 4) (W k)) S * klRate (ρ k S - 1) := by
    intro ε hε k S hS
    convert hCond3_all ε hε k S hS
  have hPlanted_fail := counterexample_m4_planted_fail ctx
  refine ⟨N, n, W, 0, ρ, hn_lt_N, hn_top, hnoN, hRank1, hρ, hSignal', fun ε hε ↦
    ⟨hCond3' ε hε, ⟨S₀, hS₀_card, hPlanted_fail ε hε⟩, fun hpow ↦ ?_⟩⟩
  rw [isAsymptoticallyPowerful_iff] at hpow
  have hlim_zero : Tendsto (fun k ↦ (nullMeasure (rankOneProb (m := 4) (W k))).real
      {ω : HypergraphSample 4 (N k) | adaptiveScanTest (n k) (1 + ε / 3) ω = 1}) atTop (nhds 0) :=
    rank1_nullMeasure_adaptiveScanStat_ge_tendsto_zero (by decide) W hn_lt_N hn_top hnoN
      hRank1 hε.1
  have hmax_tend : Tendsto (fun k ↦ maxTypeIIError (rankOneProb (m := 4) (W k)) (n k) (ρ k)
      (adaptiveScanTest (n k) (1 + ε / 3))) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k ↦ 1 - (plantedMeasure (rankOneProb (m := 4) (W k)) (S₀ k) (ρ k (S₀ k))).real
        {ω : HypergraphSample 4 (N k) | adaptiveScanTest (n k) (1 + ε / 3) ω = 1})
      (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds ?_
      (fun k ↦ maxTypeIIError_le_one _ _ _ _)
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hPlanted_fail ε hε)
    · intro k
      dsimp only
      have hdisj : {ω : HypergraphSample 4 (N k) | adaptiveScanTest (n k) (1 + ε / 3) ω = 0} =
          {ω : HypergraphSample 4 (N k) | adaptiveScanTest (n k) (1 + ε / 3) ω = 1}ᶜ := by
        ext ω; simp [adaptiveScanTest_def]
      rw [← probReal_compl_eq_one_sub MeasurableSet.of_discrete, ← hdisj]
      exact le_maxTypeIIError (rankOneProb (m := 4) (W k)) (ρ k)
        (adaptiveScanTest (n k) (1 + ε / 3)) (hS₀_card k)
  have hrisk : Tendsto (fun k ↦ testRisk (rankOneProb (m := 4) (W k)) (n k) (ρ k)
      (adaptiveScanTest (n k) (1 + ε / 3))) atTop (nhds 1) := by
    simpa only [testRisk_def, zero_add] using hlim_zero.add hmax_tend
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique hpow hrisk
  norm_num at heq

end AdaptiveTheorem3Counterexample

end Papers.arxiv_2104_04047
